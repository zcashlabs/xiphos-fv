module

public import Xiphos.QROM.LiveCapstone
public import Xiphos.QROM.ResidualReductions
public import Xiphos.QROM.ImplicitHqActiveTest
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Active Legacy Live-Theorem Instance, Table-Gap Analysis, and `q_ss = 1` Boundary

Exercises `honest_live_qrom_ind_cca2_u12_prob_le` on a concrete active instance with positive
`H_FO` and `H_ss` query counts, a complete duplicate-free message list, and proved candidate
multiplicity `matchCap = 1`, analyzes forced `εTable13` gaps, and closes the `q_ss = 1`
boundary of `ReducedLiveHop12Witness.hUnpub`.

## Contents

1. **Canonical `msgEnum`-independent simulator spec and `matchCap = 1` multiplicity.**
   `liveSimOracleFull_eq_canonicalSpec` and `liveSimOracleFull_complete_indep` show that when
   each published key has at most one matching message under `hFO`, `liveSimOracleFull` over any
   complete `msgEnum : List T.Msg` agrees with the declarative, `Fintype.elems`-independent
   `liveSimCanonicalSpec`. Adding `msgEnum.Nodup` fixes `msgEnum.length = Fintype.card T.Msg` and
   avoids redundant duplicate scans. `simCandSsSet_card_le_one_of_msg_unique` and
   `activeCfg_hMatchCap` establish `matchCap = 1` unconditionally on `activeCfg` even under `rho`
   collisions.
2. **Active `q_FO = 1, q_ss = 1, qD = 1` instance of `honest_live_qrom_ind_cca2_u12_prob_le`.**
   Reuses `activeCfg`, `activeBridge`, and `activeAdv` (`∀ i, activeAdv.qRO i = 1`, `M = 2`,
   `m = 32`, `qD = 1`, `γ = 32`) with complete duplicate-free `activeMsgEnum` and `matchCap = 1`
   to prove `1 / 32 < |LHS| ≤ RHS < 1 / 4` directly (`honest_live_qrom_active_instance`), with
   exact `εTable32 = 0`, exact `εTable13 = 0` for `b = false`, and exact
   `εTable13 = ((2 ^ 32 - 1) ^ 2 / 2 ^ 64) * (1 / 2 ^ 24)` for `b = true`.
3. **Forced `εTable13 > 0` on `q_FO = 1, q_ss = 0, qD = 1`.** Extends `c2GapTypes m` with an
   adversary `c2GapQd1Adv m` querying `H_pk`, `H_FO`, and one ignored decapsulation query.
   `c2GapQd1_forced_εTable13_lb` proves that **every** `LiveHop12Witness` inhabitant satisfies
   `1 - (2 ^ m)⁻¹ - unpubDivError 1 0 1 1 (2 ^ m) (2 ^ m) γ ≤ εTable13` (strictly positive for
   `m ≥ 4, γ ≥ 4`), and `c2GapQd1_exact_table_witness` attains
   `εTable13 = εTable32 = 1 - (2 ^ m)⁻¹`.
4. **Zero-projector `q_ss = 1` inhabitant of `ReducedLiveHop12Witness`.** Defines
   `r0SsKdfZeroProjAdv` (same schedule `[.H_ct, .H_ss, .H_KDF]` and unitaries as `r0SsKdfAdv`,
   zero output projector) and proves `reducedLiveHop12_q0_qss1_zeroProj_witness_exists`,
   confirming that `reducedLiveHop12_q0_qss1_isEmpty` refutes universal discharge at `q_ss = 1`
   rather than every individual `q_ss = 1` adversary.

## Scope and honest caveats

* The Wave 11–12 `ImplicitHq` stack bypasses `LiveHop12Witness`, `msgEnum`, `matchCap`, and
  `εTable13` / `εTable32` entirely by running the implicit-rejection hybrid directly. In
  contrast, `honest_live_qrom_ind_cca2_u12_prob_le` carries the positive-query premise
  `0 < A.qRO .H_FO + A.qRO .H_ss` (so the zero-query witnesses
  `reducedLiveHop12_q0_witness_exists` and `reducedLiveHop12_q1_witness_exists` do not feed it).
* In `activeLiveHop12Witness`, `kdfAlg` is witness-chosen (the open field of `LiveHop12Witness`
  not yet compiled from `A`): it ignores its `H_KDF` oracle response and reproduces
  `probHonestGame1NoColl` directly, while `intRealDecap` omits the DFR check, producing the
  exact nonzero `εTable13` at `b = true`. As in `ImplicitHqActiveTest`, `activeAdv`'s random-oracle
  answers are inert to acceptance and its signal flows through the `dq.ctX = ct*` tweak-forgery
  channel (control: `activeNoDecapAdv` collapses `|LHS|` to `0`).
* Without per-key message uniqueness, `matchDbMsg?` returns the first matching message in
  `msgEnum`, so two permutations of a complete list can disagree on colliding PKE ciphertexts
  (see `colliding_pke_simCandSsSet_ge_two`).
* `c2GapQd1Adv` uses `q_pk = 1` (since `H_FO` is keyed by `pkh* = H_pk(pk*)`); it refutes a
  universal zero-gap theorem on `q_FO = 1, q_ss = 0, qD = 1` rather than claiming `εTable13 > 0`
  for `q_pk = 0` adversaries. Its `1 / 4 ≤ εTable13` lower bound applies to the separate
  `c2GapQd1Cfg 4` toy instance; no upper bound on `εTable13` or `εTable32` is proved for real
  configurations, and the legacy `LiveHop12Witness` route is not promoted.
* `activeAdv`'s sole decapsulation query reuses `ct*`, so `liveSimOracleFull` exits at its first
  guard for any `msgEnum` (including `msgEnum := []`; the active theorem separately asserts
  `activeMsgEnum ≠ []`, so `Nodup`, completeness, and `2 ^ 32` length are not exercised by that
  query). `liveSimOracleFull_complete_indep` requires completeness and per-key message uniqueness
  `huniq`, unused by the active instance.
* `reducedLiveHop12_q0_qss1_zeroProj_witness_exists` uses `outProjOf := 0`, so every conjunct
  reduces to `0 = 0`; it refutes universal unsatisfiability at `q_ss = 1`, not a nonzero-gap
  instance.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Section 1: Canonical `msgEnum`-independent spec and `matchCap = 1` multiplicity -/

section MsgEnumAndMultiplicity

variable {T : XiphosTypes} {M m : ℕ}

/-- Stage-1 candidate-match predicate evaluated by `simDecapU12FromDB` on a total `hFO` table. -/
def simStage1Match (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) (q : DecapQuery T) (j : Fin M) (msg : T.Msg)
    (pt : T.Plaintext) : Prop :=
  let O := cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
  let rBits := hFO (msg, O .H_pk (pubKeys j))
  cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys j) msg = q.ctX ∧
    cfg.alg.aeadDecrypt
      (O .H_KDF (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX)))
      q.aeadCt = some pt ∧
    cfg.alg.extractDiv pt = cfg.diversifiers j

/-- Canonical keys-first lookup over `js : List (Fin M)` using existential choice over `T.Msg`
rather than a supplied `msgEnum` list or `Fintype.elems`. -/
noncomputable def findCanonicalAux? (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) (q : DecapQuery T) :
    List (Fin M) → Option (Fin M × T.Msg × T.Plaintext)
  | [] => none
  | j :: rest =>
    open Classical in
    if h : ∃ msg : T.Msg, ∃ pt : T.Plaintext,
        simStage1Match cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q j msg pt then
      let msg := Classical.choose h
      let pt := Classical.choose (Classical.choose_spec h)
      some (j, msg, pt)
    else findCanonicalAux? cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q rest

/-- Declarative, `msgEnum`- and `Fintype.elems`-independent specification of `liveSimOracleFull`
in canonical keys-first order (`List.finRange M`). -/
noncomputable def liveSimCanonicalSpec (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = ctStar then .botStage1
  else
    match findCanonicalAux? cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q (List.finRange M) with
    | none => .botStage1
    | some (_, _, pt) =>
      match cfg.alg.checkNote cfg.ivkC q.epk pt with
      | none => .botStage2
      | some n => .note n

/-- Uniqueness of `simStage1Match` at a fixed key `j` under per-key encryption uniqueness. -/
private theorem simStage1Match_unique_of_enc_unique
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) (q : DecapQuery T) (j : Fin M)
    (huniq : ∀ msg₁ msg₂ : T.Msg,
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₁, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₁ = q.ctX →
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₂, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₂ = q.ctX →
      msg₁ = msg₂)
    {msg₁ msg₂ : T.Msg} {pt₁ pt₂ : T.Plaintext}
    (h₁ : simStage1Match cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q j msg₁ pt₁)
    (h₂ : simStage1Match cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q j msg₂ pt₂) :
    msg₁ = msg₂ ∧ pt₁ = pt₂ := by
  have hm : msg₁ = msg₂ := huniq msg₁ msg₂ h₁.1 h₂.1
  subst hm
  refine ⟨rfl, ?_⟩
  exact Option.some.inj (h₁.2.1.symm.trans h₂.2.1)

/-- For any complete `msgEnum` and unique per-key encryption match, `matchDbMsg?` equals the
declarative existential branch for key `j`, independent of list order and duplicates. -/
private theorem matchDbMsg_eq_canonical_of_complete
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) (msgEnum : List T.Msg) (q : DecapQuery T) (j : Fin M)
    (hcomp : ∀ msg : T.Msg, msg ∈ msgEnum)
    (huniq : ∀ msg₁ msg₂ : T.Msg,
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₁, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₁ = q.ctX →
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₂, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₂ = q.ctX →
      msg₁ = msg₂) :
    matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
      (fun j' => (cfg.diversifiers j', pubKeys j')) cfg.ivkC
      (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
      (fun x => some (hFO x)) q j msgEnum =
    open Classical in
    if h : ∃ msg : T.Msg, ∃ pt : T.Plaintext,
        simStage1Match cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q j msg pt then
      some (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else none := by
  classical
  cases hm : matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
      (fun j' => (cfg.diversifiers j', pubKeys j')) cfg.ivkC
      (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
      (fun x => some (hFO x)) q j msgEnum with
  | some mp =>
    obtain ⟨_, rBits, hr, hct, haead, hdiv⟩ := matchDbMsg_some hm
    have hr' : rBits = hFO (mp.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) :=
      Option.some.inj hr |>.symm
    subst hr'
    have hmatch : simStage1Match cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q j mp.1 mp.2 :=
      ⟨hct, haead, hdiv⟩
    have hex : ∃ msg : T.Msg, ∃ pt : T.Plaintext,
        simStage1Match cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q j msg pt :=
      ⟨mp.1, mp.2, hmatch⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨h1, h2⟩ := simStage1Match_unique_of_enc_unique cfg pubKeys hDiv hCt hSs hFb hPk
      hFO hKdf q j huniq hmatch hspec
    exact congrArg some (Prod.ext h1 h2)
  | none =>
    have hnex : ¬ ∃ msg : T.Msg, ∃ pt : T.Plaintext,
        simStage1Match cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q j msg pt := by
      rintro ⟨msg, pt, hct, haead, hdiv⟩
      exact matchDbMsg_none hm msg (hcomp msg) _ pt rfl hct haead hdiv
    rw [dite_eq_right hnex]

/-- **Canonical `msgEnum`-independent simulator theorem.** For any complete `msgEnum : List T.Msg`
(such as any complete duplicate-free enumeration, which has length `Fintype.card T.Msg`), when
each published key `pubKeys j` has at most one message encrypting to `q.ctX` under `hFO`,
`liveSimOracleFull` equals the declarative, `Fintype.elems`-independent `liveSimCanonicalSpec`. -/
theorem liveSimOracleFull_eq_canonicalSpec (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) (msgEnum : List T.Msg) (q : DecapQuery T)
    (hcomp : ∀ msg : T.Msg, msg ∈ msgEnum)
    (huniq : ∀ (j : Fin M) (msg₁ msg₂ : T.Msg),
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₁, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₁ = q.ctX →
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₂, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₂ = q.ctX →
      msg₁ = msg₂) :
    liveSimOracleFull cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum q =
      liveSimCanonicalSpec cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf q := by
  let _ : DecidableEq T.Ct := T.decEqCt
  unfold liveSimOracleFull liveSimCanonicalSpec
  by_cases hct : q.ctX = ctStar
  · simp [hct]
  · simp only [hct, ↓reduceIte, simDecapU12FromDB]
    have haux : ∀ js : List (Fin M),
        findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', pubKeys j')) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q msgEnum js =
        findCanonicalAux? cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf q js := fun js => by
      induction js with
      | nil => rfl
      | cons j rest ih =>
        classical
        simp only [findDbCandidateAux?, findCanonicalAux?,
          matchDbMsg_eq_canonical_of_complete cfg pubKeys hDiv hCt hSs hFb hPk hFO hKdf
            msgEnum q j hcomp (huniq j), ih]
        split_ifs <;> rfl
    change (match findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', pubKeys j')) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q msgEnum (List.finRange M) with
        | none => U12Outcome.botStage1
        | some (_, _, pt) =>
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => U12Outcome.botStage2 | some n => U12Outcome.note n) = _
    rw [haux (List.finRange M)]

/-- Any two complete message lists (for example, any duplicate-free permutation of
`Fintype.elems.toList`) induce identical `liveSimOracleFull` outputs under per-key encryption
uniqueness. -/
theorem liveSimOracleFull_complete_indep (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) (msgEnum₁ msgEnum₂ : List T.Msg) (q : DecapQuery T)
    (hcomp₁ : ∀ msg : T.Msg, msg ∈ msgEnum₁) (hcomp₂ : ∀ msg : T.Msg, msg ∈ msgEnum₂)
    (huniq : ∀ (j : Fin M) (msg₁ msg₂ : T.Msg),
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₁, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₁ = q.ctX →
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₂, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))))
        (pubKeys j) msg₂ = q.ctX →
      msg₁ = msg₂) :
    liveSimOracleFull cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum₁ q =
      liveSimOracleFull cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum₂ q := by
  rw [liveSimOracleFull_eq_canonicalSpec cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf
      msgEnum₁ q hcomp₁ huniq,
    liveSimOracleFull_eq_canonicalSpec cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf
      msgEnum₂ q hcomp₂ huniq]

/-- Whenever every pair of `(j₁, msg₁)` and `(j₂, msg₂)` encrypting to `q.ctX` under `hFO` agrees
on `msg`, `simCandSsSet` has cardinality at most `1` for every `msgEnum` (even with key collisions
and without `pkHashNoColl`). -/
theorem simCandSsSet_card_le_one_of_msg_unique (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (msgEnum : List T.Msg) (q : DecapQuery T)
    (huniq : ∀ (j₁ j₂ : Fin M) (msg₁ msg₂ : T.Msg),
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₁, cfg.codec.toPkHashEquiv (hPk (pubKeys j₁)))))
        (pubKeys j₁) msg₁ = q.ctX →
      cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (hFO (msg₂, cfg.codec.toPkHashEquiv (hPk (pubKeys j₂)))))
        (pubKeys j₂) msg₂ = q.ctX →
      msg₁ = msg₂) :
    (simCandSsSet cfg pubKeys hCt hSs hPk hFO msgEnum q).card ≤ 1 := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  refine Finset.card_le_one.mpr fun ss₁ h₁ ss₂ h₂ => ?_
  simp only [simCandSsSet, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap] at h₁ h₂
  obtain ⟨j₁, _, msg₁, _, hif₁⟩ := h₁
  obtain ⟨j₂, _, msg₂, _, hif₂⟩ := h₂
  split_ifs at hif₁ with he₁
  · split_ifs at hif₂ with he₂
    have hm : msg₁ = msg₂ := huniq j₁ j₂ msg₁ msg₂ he₁ he₂
    have hs₁ := Option.some.inj hif₁
    have hs₂ := Option.some.inj hif₂
    rw [← hs₁, ← hs₂, hm]

/-- Complete duplicate-free enumeration of all `2 ^ 32` messages in `activeTypes.Msg`. -/
noncomputable def activeMsgEnum : List activeTypes.Msg :=
  (Finset.univ : Finset (BitVec 32)).toList

/-- Every message in `activeTypes.Msg` occurs in `activeMsgEnum`. -/
theorem activeMsgEnum_complete : ∀ msg : activeTypes.Msg, msg ∈ activeMsgEnum :=
  fun msg => Finset.mem_toList.mpr (Finset.mem_univ msg)

/-- `activeMsgEnum` contains no duplicate messages. -/
theorem activeMsgEnum_nodup : activeMsgEnum.Nodup :=
  Finset.nodup_toList _

/-- `activeMsgEnum` is nonempty. -/
theorem activeMsgEnum_nonempty : activeMsgEnum ≠ [] := fun h => by
  have hm := activeMsgEnum_complete (0#32)
  rw [h] at hm
  cases hm

/-- `activeMsgEnum` has exact length `2 ^ 32 = Fintype.card activeTypes.Msg`. -/
theorem activeMsgEnum_length : activeMsgEnum.length = 2 ^ 32 := by
  simp [activeMsgEnum, card_bitVec]

/-- For a single secret `s`, `activeAlg.pkeEncrypt` uniquely determines `msg` across all seeds
`rho` and randomness `r` (even when `rho₁ = rho₂`). -/
theorem activeAlg_pkeEncrypt_unique_msg (s rho₁ rho₂ r₁ r₂ msg₁ msg₂ : BitVec 32)
    (h : activeAlg.pkeEncrypt r₁ (activeAlg.derivePk s rho₁) msg₁ =
      activeAlg.pkeEncrypt r₂ (activeAlg.derivePk s rho₂) msg₂) :
    msg₁ = msg₂ := by
  have hrho : rho₁ = rho₂ := congrArg Prod.fst h
  subst hrho
  have hr' : rho₁ ^^^ r₁ = rho₁ ^^^ r₂ := congrArg (fun x => x.2.1) h
  have hr : r₁ = r₂ := by simpa [BitVec.xor_assoc] using congrArg (rho₁ ^^^ ·) hr'
  subst hr
  have hm' : (s ^^^ rho₁) ^^^ r₁ ^^^ msg₁ = (s ^^^ rho₁) ^^^ r₁ ^^^ msg₂ :=
    congrArg (fun x => x.2.2) h
  simpa [BitVec.xor_assoc] using congrArg ((s ^^^ rho₁) ^^^ r₁ ^^^ ·) hm'

/-- Unconditional `matchCap = 1` proof satisfying `honest_live_qrom_ind_cca2_u12_prob_le`'s
`hMatchCap` premise on `activeCfg` for every `msgEnum` (including `activeMsgEnum`), even when
published seeds collide (`¬ pkHashNoColl`). -/
theorem activeCfg_hMatchCap (msgEnum : List activeTypes.Msg) :
    ∀ (smp : HonestSample activeTypes 32) (hCt : activeTypes.Ct → BitVec 32)
      (hPk : activeTypes.Pk → BitVec 32) (hFO : LiveFoTbl activeTypes 32)
      (q : DecapQuery activeTypes), q.ctX ≠ smp.challengeCt activeCfg →
      (simCandSsSet activeCfg (fun j => (smp.pubKeys activeCfg j).2)
        hCt smp.hSs hPk hFO msgEnum q).card ≤ 1 :=
  fun smp hCt hPk hFO q _ =>
    simCandSsSet_card_le_one_of_msg_unique activeCfg (fun j => (smp.pubKeys activeCfg j).2)
      hCt smp.hSs hPk hFO msgEnum q fun j₁ j₂ msg₁ msg₂ h₁ h₂ =>
        activeAlg_pkeEncrypt_unique_msg smp.secretVec
          (smp.rhoOf (activeCfg.diversifiers j₁)) (smp.rhoOf (activeCfg.diversifiers j₂))
          _ _ msg₁ msg₂ (h₁.trans h₂.symm)

end MsgEnumAndMultiplicity

/-! ## Section 2: Active `q_FO = 1, q_ss = 1, qD = 1` instance of the live capstone -/

section ActiveLiveCapstone

/-- Symbolic cardinality of `BitVec 32`. -/
private theorem live_card_bv32 : Fintype.card (BitVec 32) = 2 ^ 32 := by
  rw [card_bitVec]

/-- Count of `BitVec 32` values strictly below `2 ^ k` (`k ≤ 32`). -/
private theorem live_card_bv32_lt_pow {k : ℕ} (hk : k ≤ 32) :
    (Finset.univ.filter fun x : BitVec 32 => x.toNat < 2 ^ k).card = 2 ^ k := by
  have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  refine (Finset.card_bij (fun x _ => x.toNat) ?_ ?_ ?_).trans (Finset.card_range (2 ^ k))
  · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro _ _ _ _ heq; exact BitVec.eq_of_toNat_eq heq
  · intro n hn
    have hlt : n < 2 ^ k := Finset.mem_range.mp hn
    have hlt32 : n < 2 ^ 32 := lt_of_lt_of_le hlt hle
    refine ⟨BitVec.ofNat 32 n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
    exact hlt

/-- Count of `r : BitVec 32` with `(r ^^^ s).toNat < 2 ^ k` (`k ≤ 32`). -/
private theorem live_card_bv32_xor_lt_pow {k : ℕ} (hk : k ≤ 32) (s : BitVec 32) :
    (Finset.univ.filter fun r : BitVec 32 => (r ^^^ s).toNat < 2 ^ k).card = 2 ^ k := by
  refine (Finset.card_bij (fun r _ => r ^^^ s) ?_ ?_ ?_).trans (live_card_bv32_lt_pow hk)
  · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  · intro r₁ _ r₂ _ heq
    simpa [BitVec.xor_assoc] using congrArg (· ^^^ s) heq
  · intro x hx
    exact ⟨x ^^^ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [BitVec.xor_assoc] using (Finset.mem_filter.mp hx).2⟩, by simp [BitVec.xor_assoc]⟩

/-- Count of `k : BitVec 32` whose low `16` bits are strictly below `2 ^ 12`. -/
private theorem live_card_bv32_low16_lt_pow12 :
    (Finset.univ.filter fun k : BitVec 32 => (k.extractLsb' 0 16).toNat < 2 ^ 12).card =
      2 ^ 28 := by
  have h16pos : 0 < 2 ^ 16 := by norm_num
  have hmul : 2 ^ 16 * 2 ^ 16 = 2 ^ 32 := by rw [← Nat.pow_add]
  have hcard_prod : Fintype.card (BitVec 12 × BitVec 16) = 2 ^ 28 := by
    rw [Fintype.card_prod, card_bitVec, card_bitVec, ← Nat.pow_add]
  rw [← Fintype.card_subtype, ← hcard_prod]
  refine Fintype.card_congr
    { toFun := fun ⟨k, _⟩ =>
        (BitVec.ofNat 12 (k.toNat % 2 ^ 16), BitVec.ofNat 16 (k.toNat / 2 ^ 16))
      invFun := fun ⟨lo, hi⟩ =>
        ⟨BitVec.ofNat 32 (lo.toNat + hi.toNat * 2 ^ 16), by
          have hlo : lo.toNat < 2 ^ 12 := lo.isLt
          have hhi : hi.toNat < 2 ^ 16 := hi.isLt
          have hlo16 : lo.toNat < 2 ^ 16 := lt_trans hlo (by norm_num)
          have hlt32 : lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 32 := by
            calc lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 16 + hi.toNat * 2 ^ 16 :=
                  Nat.add_lt_add_right hlo16 _
              _ = (hi.toNat + 1) * 2 ^ 16 := by ring
              _ ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_right _ hhi
              _ = 2 ^ 32 := hmul
          rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
            Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo16]
          exact hlo⟩
      left_inv := fun ⟨k, hk⟩ => by
        have hm1 : k.toNat % 2 ^ 16 < 2 ^ 12 := by
          rwa [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at hk
        have hd1 : k.toNat / 2 ^ 16 < 2 ^ 16 := Nat.div_lt_of_lt_mul (hmul.symm ▸ k.isLt)
        apply Subtype.ext; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hd1]
        rw [show k.toNat % 2 ^ 16 + k.toNat / 2 ^ 16 * 2 ^ 16 = k.toNat by
          rw [mul_comm, add_comm]; exact Nat.div_add_mod k.toNat (2 ^ 16),
          Nat.mod_eq_of_lt k.isLt]
      right_inv := fun ⟨lo, hi⟩ => by
        have hlo : lo.toNat < 2 ^ 12 := lo.isLt
        have hhi : hi.toNat < 2 ^ 16 := hi.isLt
        have hlo16 : lo.toNat < 2 ^ 16 := lt_trans hlo (by norm_num)
        have hlt32 : lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 32 := by
          calc lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 16 + hi.toNat * 2 ^ 16 :=
                Nat.add_lt_add_right hlo16 _
            _ = (hi.toNat + 1) * 2 ^ 16 := by ring
            _ ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_right _ hhi
            _ = 2 ^ 32 := hmul
        apply Prod.ext <;> apply BitVec.eq_of_toNat_eq
        · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo16, Nat.mod_eq_of_lt hlo]
        · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
            Nat.add_mul_div_right _ _ h16pos, Nat.div_eq_of_lt hlo16, zero_add,
            Nat.mod_eq_of_lt hhi] }

/-- Decryption formula for `activeAlg` on an honestly encrypted ciphertext. -/
private theorem live_activeAlg_pkeDecrypt_encrypt (s rho r msg : BitVec 32) :
    activeAlg.pkeDecrypt s (activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg) =
      if (r ^^^ s).toNat < 2 ^ 12 then msg ^^^ 1#32 else msg := by
  have hr : (rho ^^^ r) ^^^ rho = r := by
    rw [BitVec.xor_comm rho r, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hm : ((s ^^^ rho) ^^^ r ^^^ msg) ^^^ (rho ^^^ r) ^^^ s = msg := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases s.getLsbD i <;> cases rho.getLsbD i <;> cases r.getLsbD i <;> cases msg.getLsbD i <;>
      rfl
  simp only [activeAlg, hr, hm]

/-- `activeAlg.pkeEncrypt` determines randomness `r` from the ciphertext for fixed `(s, rho)`. -/
private theorem live_activeAlg_pkeEncrypt_inj_r (s rho msg r₁ r₂ : BitVec 32)
    (h : activeAlg.pkeEncrypt r₁ (activeAlg.derivePk s rho) msg =
      activeAlg.pkeEncrypt r₂ (activeAlg.derivePk s rho) msg) : r₁ = r₂ := by
  have e : rho ^^^ r₁ = rho ^^^ r₂ := congrArg (fun x => x.2.1) h
  simpa [BitVec.xor_assoc] using congrArg (rho ^^^ ·) e

/-- Fraction of functions `f : α → β` with `f a₁ ≠ f a₂` when `a₁ ≠ a₂`. -/
private theorem avg_eval_two_ne {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β] {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    (∑ f : α → β, if f a₁ ≠ f a₂ then (1 : ℝ) else 0) / (Fintype.card (α → β) : ℝ) =
      ((Fintype.card β : ℝ) - 1) / (Fintype.card β : ℝ) := by
  have heq : {f : α → β // f a₁ = f a₂} ≃ ({a : α // a ≠ a₂} → β) :=
    { toFun := fun f a => f.1 a.1
      invFun := fun g =>
        ⟨fun a => if h : a = a₂ then g ⟨a₁, hne⟩ else g ⟨a, h⟩, by simp [hne]⟩
      left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun a => by
        by_cases h : a = a₂
        · subst h; simp [hf]
        · simp [h])
      right_inv := fun g => funext fun ⟨a, ha⟩ => by simp [ha] }
  have hsub_eq : (Finset.univ.filter fun f : α → β => f a₁ = f a₂).card =
      Fintype.card ({a : α // a ≠ a₂} → β) := by
    rw [← Fintype.card_subtype]; exact Fintype.card_congr heq
  have htot : Fintype.card (α → β) =
      Fintype.card β * Fintype.card ({a : α // a ≠ a₂} → β) := by
    have hsplit : Fintype.card α = Fintype.card {a : α // a ≠ a₂} + 1 := by
      have hc : Fintype.card {a : α // a ≠ a₂} = Fintype.card α - 1 := by
        simp [ne_eq, Fintype.card_unique]
      have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₂⟩
      omega
    simp only [Fintype.card_fun, hsplit, pow_succ, mul_comm]
  have hne_card : (Finset.univ.filter fun f : α → β => f a₁ ≠ f a₂).card +
      (Finset.univ.filter fun f : α → β => f a₁ = f a₂).card = Fintype.card (α → β) := by
    simpa [not_not, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (α → β)))
        (p := fun f : α → β => f a₁ ≠ f a₂)
  have hb_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : (0 : ℝ) < (Fintype.card ({a : α // a ≠ a₂} → β) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ f : α → β, if f a₁ ≠ f a₂ then (1 : ℝ) else 0) =
      ((Fintype.card β : ℝ) - 1) * (Fintype.card ({a : α // a ≠ a₂} → β) : ℝ) := by
    rw [Finset.sum_boole]
    have hnat : ((Finset.univ.filter fun f : α → β => f a₁ ≠ f a₂).card : ℝ) +
        (Fintype.card ({a : α // a ≠ a₂} → β) : ℝ) =
        (Fintype.card β : ℝ) * (Fintype.card ({a : α // a ≠ a₂} → β) : ℝ) := by
      have h1 : (Finset.univ.filter fun f : α → β => f a₁ ≠ f a₂).card +
          Fintype.card ({a : α // a ≠ a₂} → β) =
          Fintype.card β * Fintype.card ({a : α // a ≠ a₂} → β) := by
        calc (Finset.univ.filter fun f : α → β => f a₁ ≠ f a₂).card +
              Fintype.card ({a : α // a ≠ a₂} → β)
            = (Finset.univ.filter fun f : α → β => f a₁ ≠ f a₂).card +
              (Finset.univ.filter fun f : α → β => f a₁ = f a₂).card := by rw [hsub_eq]
          _ = Fintype.card (α → β) := hne_card
          _ = Fintype.card β * Fintype.card ({a : α // a ≠ a₂} → β) := htot
      exact_mod_cast h1
    linarith
  rw [hsum, htot, Nat.cast_mul]
  field_simp [hb_pos.ne', hr_pos.ne']

/-- Exact acceptance probability of `activeAdv` under `honestDecapOracle` for any sample with
`pkHashNoColl`: `0` when `b = false`, and `1` iff non-DFR and `(k*).low16 < 2 ^ 12` when
`b = true`. -/
private theorem active_game1_pt_eq (smp : HonestSample activeTypes 32) (b : Bool)
    (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
    (hFO : LiveFoTbl activeTypes 32) :
    interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
      (smp.honestGame1Tables activeCfg hCt hPk hFO)
      (fun _ => honestDecapOracle activeCfg smp b hCt hPk hFO) =
    if b = true ∧ ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
        (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then 1 else 0 := by
  rw [activeAdv_interactiveProb_eq]
  unfold honestDecapOracle decapU12Oracle decapU12With
  have hne : activeQuery (honestView activeCfg smp b) ≠ smp.challengeQuery activeCfg b :=
    activeQuery_ne_challenge (honestView activeCfg smp b)
  change (if (if activeQuery (honestView activeCfg smp b) = smp.challengeQuery activeCfg b
        then U12Outcome.botStage1 else _) = U12Outcome.note 1#1 then (1 : ℝ) else 0) = _
  rw [ite_eq_right hne]
  have hct_eq : (activeQuery (honestView activeCfg smp b)).ctX = smp.challengeCt activeCfg := rfl
  have hdec_msg : activeAlg.pkeDecrypt smp.secretVec (smp.challengeCt activeCfg) =
      if (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 then smp.mStar ^^^ 1#32 else smp.mStar :=
    live_activeAlg_pkeDecrypt_encrypt smp.secretVec (smp.rhoOf 0#2) smp.rStarBits smp.mStar
  by_cases hdfr : (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12
  · simp only [hdfr, not_true_eq_false, false_and, and_false, ↓reduceIte]
    have hfail : ∀ (k : BitVec 32) (pt : activeTypes.Plaintext),
        (activeAlg.aeadDecrypt k (activeQuery (honestView activeCfg smp b)).aeadCt = some pt) →
        activeAlg.extractDiv pt = 0#2 := fun k pt hpt => by
      simp only [activeAlg, activeQuery, activeTweak, honestView, HonestSample.challengeQuery,
        HonestSample.challengeAeadCt, HonestQromConfig.challengePt, activeCfg] at hpt ⊢
      cases b <;> split_ifs at hpt <;> cases hpt <;> rfl
    have hne_ct : ∀ r' : BitVec 32,
        smp.challengeCt activeCfg ≠
          activeAlg.pkeEncrypt r' (activeAlg.derivePk smp.secretVec (smp.rhoOf 0#2))
            (smp.mStar ^^^ 1#32) := fun r' heq => by
      have hr : smp.rStarBits = r' := by
        have e : smp.rhoOf 0#2 ^^^ smp.rStarBits = smp.rhoOf 0#2 ^^^ r' :=
          congrArg (fun x => x.2.1) heq
        simpa [BitVec.xor_assoc] using congrArg (smp.rhoOf 0#2 ^^^ ·) e
      subst hr
      have hm : (smp.secretVec ^^^ smp.rhoOf 0#2) ^^^ smp.rStarBits ^^^ smp.mStar =
          (smp.secretVec ^^^ smp.rhoOf 0#2) ^^^ smp.rStarBits ^^^ (smp.mStar ^^^ 1#32) :=
        congrArg (fun x => x.2.2) heq
      have h0 : (0#32 : BitVec 32) = 1#32 := by
        let p := (smp.secretVec ^^^ smp.rhoOf 0#2) ^^^ smp.rStarBits ^^^ smp.mStar
        have h1 : p ^^^ p = 0#32 := BitVec.xor_self (x := p)
        have h2 : p ^^^ ((smp.secretVec ^^^ smp.rhoOf 0#2) ^^^ smp.rStarBits ^^^
            (smp.mStar ^^^ 1#32)) = 1#32 := by
          rw [← BitVec.xor_assoc _ smp.mStar 1#32]
          change p ^^^ (p ^^^ 1#32) = 1#32
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_comm 0#32, BitVec.xor_zero]
        have hm' : p = (smp.secretVec ^^^ smp.rhoOf 0#2) ^^^ smp.rStarBits ^^^
            (smp.mStar ^^^ 1#32) := hm
        rw [← h1, ← h2]
        exact congrArg (p ^^^ ·) hm'
      exact absurd h0 (by decide)
    have hdec_m : activeAlg.pkeDecrypt smp.secretVec
        (activeQuery (honestView activeCfg smp b)).ctX = smp.mStar ^^^ 1#32 := by
      rw [hct_eq, hdec_msg, ite_eq_left hdfr]
    trans (0 : ℝ)
    · refine ite_eq_right fun h => ?_
      split at h
      · cases h
      · rename_i pt hopt
        have hd : activeAlg.extractDiv pt = 0#2 := hfail _ pt hopt
        rw [show activeCfg.alg.pkeDecrypt smp.secretVec
              (activeQuery (honestView activeCfg smp b)).ctX = smp.mStar ^^^ 1#32 from hdec_m,
          show activeCfg.alg.extractDiv pt = 0#2 from hd,
          hct_eq,
          show activeCfg.alg.pkeEncrypt = activeAlg.pkeEncrypt from rfl,
          show activeCfg.alg.derivePk = activeAlg.derivePk from rfl,
          ite_eq_right (hne_ct _)] at h
        cases h
    · rfl
  · have hdec_m : activeAlg.pkeDecrypt smp.secretVec
        (activeQuery (honestView activeCfg smp b)).ctX = smp.mStar := by
      rw [hct_eq, hdec_msg, ite_eq_right hdfr]
    have hss : activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_ss
        (smp.mStar, activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_ct
          (smp.challengeCt activeCfg)) = smp.ssStarBits :=
      smp.programHSs_self activeCfg hCt
    have hkdf : activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_KDF
        (activeCfg.alg.kaAgree activeCfg.ivkC activeCfg.epkStar, activeCfg.epkStar,
          smp.ssStarBits) = smp.kStarBits :=
      smp.programHKdf_self activeCfg
    have hfo : activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_FO
        (smp.mStar, activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_pk
          (activeAlg.derivePk smp.secretVec (smp.rhoOf 0#2))) = smp.rStarBits :=
      smp.programHFO_self activeCfg hPk hFO
    have hep : (activeQuery (honestView activeCfg smp b)).epk = activeCfg.epkStar := rfl
    have hpt_eq : (activeCfg.challengePt b).1 = 0#2 := by cases b <;> rfl
    have hpt_snd : (activeCfg.challengePt b).2 = if b then 1#1 else 0#1 := by cases b <;> rfl
    have haead : activeAlg.aeadDecrypt smp.kStarBits
        (activeQuery (honestView activeCfg smp b)).aeadCt =
        if (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then
          some (activeCfg.challengePt b) else none := by
      unfold activeAlg activeQuery activeTweak honestView HonestSample.challengeQuery
        HonestSample.challengeAeadCt HonestSample.kStar activeCfg
      dsimp only [Equiv.refl_apply, Bool.not_false, Bool.not_true, Bool.false_or]
      by_cases hk : (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12
      · rw [ite_eq_left ⟨rfl, Or.inr hk⟩, ite_eq_left hk]
        cases b
        · refine congrArg some (Prod.ext rfl ?_)
          dsimp only [activeAlg]
          rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        · refine congrArg some (Prod.ext rfl ?_)
          dsimp only [activeAlg]
          rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      · rw [ite_eq_right (by rintro ⟨_, h⟩; cases h with | inl h => cases h | inr h => exact hk h),
          ite_eq_right hk]
    simp only [hct_eq, hep]
    rw [show activeCfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt activeCfg) = smp.mStar
      from hdec_m, hss, hkdf]
    rw [show activeCfg.alg.aeadDecrypt smp.kStarBits
        (activeQuery (honestView activeCfg smp b)).aeadCt =
        activeAlg.aeadDecrypt smp.kStarBits
          (activeQuery (honestView activeCfg smp b)).aeadCt from rfl, haead]
    by_cases hk : (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12
    · rw [ite_eq_left hk]
      have hfo' : activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_FO
          (smp.mStar, activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_pk
            (activeAlg.derivePk smp.secretVec (smp.rhoOf 0#2))) = smp.rStarBits :=
        smp.programHFO_self activeCfg hPk hFO
      have hct_self : smp.challengeCt activeCfg =
          activeAlg.pkeEncrypt smp.rStarBits
            (activeAlg.derivePk smp.secretVec (smp.rhoOf 0#2)) smp.mStar := rfl
      cases b
      · dsimp only
        have hct_ok : smp.challengeCt activeCfg =
            activeCfg.alg.pkeEncrypt
              (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_FO
                (smp.mStar, activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)
                  .H_pk (activeCfg.alg.derivePk smp.secretVec
                    (smp.rhoOf (activeCfg.alg.extractDiv (activeCfg.challengePt false))))))
              (activeCfg.alg.derivePk smp.secretVec
                (smp.rhoOf (activeCfg.alg.extractDiv (activeCfg.challengePt false))))
              smp.mStar := by
          have hdiv0 : activeCfg.alg.extractDiv (activeCfg.challengePt false) = 0#2 := rfl
          rw [hdiv0, show activeCfg.alg.derivePk = activeAlg.derivePk from rfl, hfo']
          exact hct_self
        simp only [hct_ok, ↓reduceIte]
        rw [ite_eq_right (fun h => by cases h), ite_eq_right (fun h => by cases h.1)]
      · dsimp only
        have hct_ok : smp.challengeCt activeCfg =
            activeCfg.alg.pkeEncrypt
              (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO) .H_FO
                (smp.mStar, activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)
                  .H_pk (activeCfg.alg.derivePk smp.secretVec
                    (smp.rhoOf (activeCfg.alg.extractDiv (activeCfg.challengePt true))))))
              (activeCfg.alg.derivePk smp.secretVec
                (smp.rhoOf (activeCfg.alg.extractDiv (activeCfg.challengePt true))))
              smp.mStar := by
          have hdiv1 : activeCfg.alg.extractDiv (activeCfg.challengePt true) = 0#2 := rfl
          rw [hdiv1, show activeCfg.alg.derivePk = activeAlg.derivePk from rfl, hfo']
          exact hct_self
        simp only [hct_ok, ↓reduceIte]
        change (if U12Outcome.note 1#1 = U12Outcome.note 1#1 then (1 : ℝ) else 0) = _
        rw [ite_eq_left rfl, ite_eq_left ⟨trivial, hdfr, hk⟩]
    · rw [ite_eq_right hk]; dsimp only
      rw [ite_eq_right (fun h => by cases h), ite_eq_right (fun h => hk h.2.2)]

/-- For `b = false`, `probHonestGame1NoColl activeCfg activeAdv false = 0` identically. -/
theorem active_probHonestGame1NoColl_false_eq_zero :
    probHonestGame1NoColl activeCfg activeAdv false = 0 := by
  unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
  have hz : ∀ smp hCt hPk hFO,
      (if pkHashNoColl activeCfg smp hPk then
        interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp false))
          (smp.honestGame1Tables activeCfg hCt hPk hFO)
          (fun _ => honestDecapOracle activeCfg smp false hCt hPk hFO)
      else 0) = 0 := fun smp hCt hPk hFO => by
    rw [active_game1_pt_eq]; simp
  simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]

/-- Exact value of `probHonestGame1NoColl activeCfg activeAdv true`:
`((2 ^ 32 - 1) ^ 2 / 2 ^ 64) * ((2 ^ 20 - 1) / 2 ^ 20) * (1 / 16)`. -/
theorem active_probHonestGame1NoColl_true_eq :
    probHonestGame1NoColl activeCfg activeAdv true =
      ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * ((2 ^ 20 - 1 : ℝ) / 2 ^ 20) * (1 / 16) := by
  unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
  have hstep : ∀ smp : HonestSample activeTypes 32,
      ((∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
          ∑ hFO : LiveFoTbl activeTypes 32,
          if pkHashNoColl activeCfg smp hPk then
            interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp true))
              (smp.honestGame1Tables activeCfg hCt hPk hFO)
              (fun _ => honestDecapOracle activeCfg smp true hCt hPk hFO)
          else 0) /
        ((Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
          ((Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) *
            (Fintype.card (LiveFoTbl activeTypes 32) : ℝ)))) =
      (if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
      (if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 then (1 : ℝ) else 0) *
      (if (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) := fun smp => by
    have hpt : ∀ (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
        (hFO : LiveFoTbl activeTypes 32),
        interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp true))
          (smp.honestGame1Tables activeCfg hCt hPk hFO)
          (fun _ => honestDecapOracle activeCfg smp true hCt hPk hFO) =
        if true = true ∧ ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
            (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then 1 else 0 :=
      fun hCt hPk hFO => active_game1_pt_eq smp true hCt hPk hFO
    simp_rw [hpt]
    have hsimp_b : ∀ (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
        (hFO : LiveFoTbl activeTypes 32),
        (if pkHashNoColl activeCfg smp hPk then
          if true = true ∧ ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
              (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
        else 0) =
        if pkHashNoColl activeCfg smp hPk then
          if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
              (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
        else 0 := fun _ _ _ => by simp
    have hdiv_step : ∀ (f₁ f₂ : (activeTypes.Ct → BitVec 32) → (activeTypes.Pk → BitVec 32) →
        LiveFoTbl activeTypes 32 → ℝ) (d : ℝ),
        (∀ hCt hPk hFO, f₁ hCt hPk hFO = f₂ hCt hPk hFO) →
        (∑ hCt, ∑ hPk, ∑ hFO, f₁ hCt hPk hFO) / d =
        (∑ hCt, ∑ hPk, ∑ hFO, f₂ hCt hPk hFO) / d := fun _ _ _ h =>
      congrArg (· / _) (Finset.sum_congr rfl fun hCt _ => Finset.sum_congr rfl fun hPk _ =>
        Finset.sum_congr rfl fun hFO _ => h hCt hPk hFO)
    refine (hdiv_step _
      (fun _ hPk _ => if pkHashNoColl activeCfg smp hPk then
        if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
            (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
        else 0)
      _ fun _ hPk _ => by
        by_cases hp : pkHashNoColl activeCfg smp hPk
        · simp only [hp, ↓reduceIte, true_and]
        · simp only [hp, ↓reduceIte]).trans ?_
    have hpk_avg : (∑ hPk : activeTypes.Pk → BitVec 32,
          if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0) /
          (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) =
        if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0 := by
      by_cases hrho : smp.rhoOf 0#2 ≠ smp.rhoOf 1#2
      · rw [ite_eq_left hrho]
        have hpk_ne : (smp.pubKeys activeCfg ⟨0, by decide⟩).2 ≠
            (smp.pubKeys activeCfg ⟨1, by decide⟩).2 := fun heq =>
          hrho (congrArg Prod.snd heq)
        have hiff : ∀ hPk : activeTypes.Pk → BitVec 32,
            pkHashNoColl activeCfg smp hPk ↔
              hPk (smp.pubKeys activeCfg ⟨0, by decide⟩).2 ≠
                hPk (smp.pubKeys activeCfg ⟨1, by decide⟩).2 := fun hPk => by
          constructor
          · intro hinj heq; exact absurd (hinj heq) (by decide)
          · intro hne i j hij
            fin_cases i <;> fin_cases j
            · rfl
            · exact absurd hij hne
            · exact absurd hij.symm hne
            · rfl
        simp_rw [hiff]
        rw [avg_eval_two_ne hpk_ne, live_card_bv32]; norm_num
      · push Not at hrho
        rw [ite_eq_right (not_not.mpr hrho)]
        have hnone : ∀ hPk : activeTypes.Pk → BitVec 32, ¬ pkHashNoColl activeCfg smp hPk :=
          fun hPk hinj => by
            have hpk_eq : (smp.pubKeys activeCfg ⟨0, by decide⟩).2 =
                (smp.pubKeys activeCfg ⟨1, by decide⟩).2 := by
              simp [HonestSample.pubKeys, activeCfg, activeAlg, hrho]
            exact absurd (hinj (congrArg hPk hpk_eq)) (by decide)
        simp_rw [ite_eq_right (hnone _), Finset.sum_const_zero, zero_div]
    have hct_pos : (0 : ℝ) < (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfo_pos : (0 : ℝ) < (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hpk_pos : (0 : ℝ) < (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    by_cases hcond : ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
        (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12
    · rw [ite_eq_left hcond.1, ite_eq_left hcond.2, mul_one, mul_one]
      have hs : ∀ (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
          (hFO : LiveFoTbl activeTypes 32),
          (if pkHashNoColl activeCfg smp hPk then
            if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
                (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
          else 0) = if pkHashNoColl activeCfg smp hPk then 1 else 0 := fun _ _ _ => by
        rw [ite_eq_left hcond]
      have hfo_sum : ∀ (hPk : activeTypes.Pk → BitVec 32),
          (∑ _hFO : LiveFoTbl activeTypes 32,
            if pkHashNoColl activeCfg smp hPk then
              if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
                  (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
            else 0) =
          (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
            if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0 := fun hPk => by
        rw [Finset.sum_congr rfl fun x _ => hs (fun _ => 0#32) hPk x,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hct_sum :
          (∑ _hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
            ∑ _hFO : LiveFoTbl activeTypes 32,
              if pkHashNoColl activeCfg smp hPk then
                if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
                    (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
              else 0) =
          (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
            ((Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
              (∑ hPk : activeTypes.Pk → BitVec 32,
                if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0)) := by
        rw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun hPk _ => hfo_sum hPk,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hct_sum, ← hpk_avg]
      set cCt : ℝ := (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ)
      set cPk : ℝ := (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ)
      set cFo : ℝ := (Fintype.card (LiveFoTbl activeTypes 32) : ℝ)
      have hcCt : cCt ≠ 0 := hct_pos.ne'
      have hcPk : cPk ≠ 0 := hpk_pos.ne'
      have hcFo : cFo ≠ 0 := hfo_pos.ne'
      rw [show cCt * (cPk * cFo) = cCt * (cFo * cPk) by ring,
        mul_div_mul_left _ _ hcCt, mul_div_mul_left _ _ hcFo]
    · have hs : ∀ (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
          (hFO : LiveFoTbl activeTypes 32),
          (if pkHashNoColl activeCfg smp hPk then
            if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
                (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
          else 0) = 0 := fun _ _ _ => by rw [ite_eq_right hcond, ite_self]
      rw [Finset.sum_eq_zero fun hCt _ => Finset.sum_eq_zero fun hPk _ =>
        Finset.sum_eq_zero fun hFO _ => hs hCt hPk hFO, zero_div]
      by_cases hd : ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12
      · have hk : ¬ (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 := fun h => hcond ⟨hd, h⟩
        rw [ite_eq_right hk, mul_zero]
      · rw [ite_eq_right hd, mul_zero, zero_mul]
  let g (smp : HonestSample activeTypes 32) : ℝ :=
    (if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
    (if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 then (1 : ℝ) else 0) *
    (if (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0)
  have htsum_eq :
      (∑' smp : HonestSample activeTypes 32, (honestSampleDist activeCfg smp).toReal *
        ((∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
          ∑ hFO : LiveFoTbl activeTypes 32,
            if pkHashNoColl activeCfg smp hPk then
              interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp true))
                (smp.honestGame1Tables activeCfg hCt hPk hFO)
                (fun _ => honestDecapOracle activeCfg smp true hCt hPk hFO)
            else 0) /
          ((Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
            (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) *
            (Fintype.card (LiveFoTbl activeTypes 32) : ℝ)))) =
      ∑' smp : HonestSample activeTypes 32, (honestSampleDist activeCfg smp).toReal * g smp :=
    tsum_congr fun smp => congrArg ((honestSampleDist activeCfg smp).toReal * ·)
      (by rw [mul_assoc]; exact hstep smp)
  have hdrop : ∀ {α : Type} [Fintype α] [Nonempty α] (x : PMF Bool),
      (uniform α).bind (fun _ => x) = x := fun x => by
    ext u; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul]
  have hg_mem : ∀ smp, 0 ≤ g smp ∧ g smp ≤ 1 := fun smp => by
    dsimp only [g]
    have h1 : 0 ≤ (if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) ∧
        (if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have h2 : 0 ≤ (if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 then (1 : ℝ) else 0) ∧
        (if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have h3 : 0 ≤ (if (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) ∧
        (if (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3.1,
      (mul_le_mul_of_nonneg_right (mul_le_mul h1.2 h2.2 h2.1 zero_le_one) h3.1).trans
        (by linarith [h3.2])⟩
  have htsum : ∑' smp, (honestSampleDist activeCfg smp).toReal * g smp =
      (((honestSampleDist activeCfg).bind fun smp =>
        bernoulliPMF (g smp) (hg_mem smp).1 (hg_mem smp).2) true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun smp => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ smp))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    exact tsum_congr fun smp => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
  refine htsum_eq.trans ?_
  rw [htsum]
  have hrho_avg : (∑ rhoOf : BitVec 2 → BitVec 32,
      if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) /
      (Fintype.card (BitVec 2 → BitVec 32) : ℝ) = (2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64 := by
    have hmul : (∑ rhoOf : BitVec 2 → BitVec 32,
        if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) =
        ((2 ^ 32 - 1 : ℝ) / 2 ^ 32) *
          (∑ rhoOf : BitVec 2 → BitVec 32, if rhoOf 0#2 ≠ rhoOf 1#2 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hmul, mul_div_assoc, avg_eval_two_ne (by decide : (0#2 : BitVec 2) ≠ 1#2), live_card_bv32]
    norm_num
  have hr_avg : ∀ s : BitVec 32,
      (∑ r : BitVec 32, if ¬ (r ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) /
      (Fintype.card (BitVec 32) : ℝ) = (2 ^ 20 - 1 : ℝ) / 2 ^ 20 := fun s => by
    rw [Finset.sum_boole, live_card_bv32]
    have hadd : (Finset.univ.filter fun r : BitVec 32 => (r ^^^ s).toNat < 2 ^ 12).card +
        (Finset.univ.filter fun r : BitVec 32 => ¬ (r ^^^ s).toNat < 2 ^ 12).card =
        Fintype.card (BitVec 32) :=
      Finset.card_filter_add_card_filter_not _
    rw [live_card_bv32_xor_lt_pow (by decide) s, live_card_bv32] at hadd
    have hc : ((Finset.univ.filter fun r : BitVec 32 => ¬ (r ^^^ s).toNat < 2 ^ 12).card : ℝ) =
        (2 ^ 32 : ℝ) - (2 ^ 12 : ℝ) := by
      have h' : ((2 ^ 12 : ℕ) : ℝ) +
          ((Finset.univ.filter fun r : BitVec 32 => ¬ (r ^^^ s).toNat < 2 ^ 12).card : ℝ) =
          ((2 ^ 32 : ℕ) : ℝ) := by exact_mod_cast hadd
      have h2_12 : ((2 ^ 12 : ℕ) : ℝ) = (2 ^ 12 : ℝ) := by norm_num
      have h2_32 : ((2 ^ 32 : ℕ) : ℝ) = (2 ^ 32 : ℝ) := by norm_num
      rw [h2_12, h2_32] at h'
      linarith
    rw [hc]; norm_num only [one_div]
  have hk_avg :
      (∑ k : BitVec 32, if (k.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) /
      (Fintype.card (BitVec 32) : ℝ) = (1 : ℝ) / 16 := by
    rw [Finset.sum_boole, live_card_bv32_low16_lt_pow12, live_card_bv32]; norm_num
  have hber : ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ)
      (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1),
      (((uniform α).bind fun a => bernoulliPMF (f a) (hf a).1 (hf a).2) true).toReal =
      (∑ a : α, f a) / (Fintype.card α : ℝ) := fun f hf => by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      bernoulliPMF_true_toReal, ← Finset.mul_sum, inv_mul_eq_div]
  have hber_mul : ∀ {α : Type} [Fintype α] [Nonempty α] (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1)
      (f : α → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1),
      (((uniform α).bind fun a =>
        bernoulliPMF (c * f a) (mul_nonneg hc.1 (hf a).1)
          ((mul_le_mul hc.2 (hf a).2 (hf a).1 zero_le_one).trans_eq (one_mul 1))) true).toReal =
      c * ((∑ a : α, f a) / (Fintype.card α : ℝ)) := fun c hc f hf => by
    rw [hber (fun a => c * f a) (fun a => ⟨mul_nonneg hc.1 (hf a).1,
      (mul_le_mul hc.2 (hf a).2 (hf a).1 zero_le_one).trans_eq (one_mul 1)⟩),
      ← Finset.mul_sum, mul_div_assoc]
  unfold honestSampleDist
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, g]
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  have hinner_s : ∀ s : BitVec 32,
      (((uniform (BitVec 2 → BitVec 32)).bind fun rhoOf =>
        (uniform (BitVec 32)).bind fun rBits =>
        (uniform (BitVec 32)).bind fun kBits =>
          bernoulliPMF
            ((if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
              (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) *
              (if (kBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0))
            (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
      ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * ((2 ^ 20 - 1 : ℝ) / 2 ^ 20) * (1 / 16) := fun s => by
    have hber_map : ∀ {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (H : β → ℝ)
        (hH : ∀ y, 0 ≤ H y ∧ H y ≤ 1),
        ((((uniform α).map f).bind fun y => bernoulliPMF (H y) (hH y).1 (hH y).2) true).toReal =
        (∑ a : α, H (f a)) / (Fintype.card α : ℝ) := fun f H hH => by
      rw [PMF.bind_map]; exact hber (fun a => H (f a)) (fun a => hH (f a))
    have hstep_k : ∀ (rhoOf : BitVec 2 → BitVec 32) (rBits : BitVec 32),
        let c1 := if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0
        let c2 := if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0
        (((uniform (BitVec 32)).bind fun kBits =>
          bernoulliPMF (c1 * c2 * if (kBits.extractLsb' 0 16).toNat < 2 ^ 12 then 1 else 0)
            (by dsimp [c1, c2]; split_ifs <;> norm_num)
            (by dsimp [c1, c2]; split_ifs <;> norm_num)) true).toReal =
        (c1 * c2) * (1 / 16) := fun rhoOf rBits => by
      dsimp only
      have hc : 0 ≤ (if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
          (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) ∧
          (if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
          (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      rw [hber_mul _ hc _ (fun _ => by split_ifs <;> norm_num), hk_avg]
    have hto_r : ∀ (rhoOf : BitVec 2 → BitVec 32),
        (((uniform (BitVec 32)).bind fun rBits =>
          (uniform (BitVec 32)).bind fun kBits =>
            bernoulliPMF
              ((if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
                (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) *
                (if (kBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0))
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            true).toReal =
        (if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
          ((2 ^ 20 - 1 : ℝ) / 2 ^ 20) * (1 / 16) := fun rhoOf => by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      simp_rw [ENNReal.toReal_mul, hstep_k rhoOf, uniform_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← Finset.mul_sum, inv_mul_eq_div]
      rw [show (∑ r : BitVec 32,
            (if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
            (if ¬ (r ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) * (1 / 16)) =
          ((if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) * (1 / 16)) *
            (∑ r : BitVec 32, if ¬ (r ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
      rw [mul_div_assoc, hr_avg s]; ring
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    simp only [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div]
    rw [← Finset.sum_div, Finset.sum_congr rfl fun rhoOf _ => hto_r rhoOf]
    rw [show (∑ rhoOf : BitVec 2 → BitVec 32,
          (if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
          ((2 ^ 20 - 1 : ℝ) / 2 ^ 20) * (1 / 16)) =
        ((2 ^ 20 - 1 : ℝ) / 2 ^ 20 * (1 / 16)) *
          (∑ rhoOf : BitVec 2 → BitVec 32,
            if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
    rw [mul_div_assoc, hrho_avg]; ring
  simp only [ENNReal.toReal_mul]
  rw [Finset.sum_congr rfl fun s _ => by
    have hp : (((uniform (BitVec 2 → BitVec 32)).bind fun a =>
        (uniform (BitVec 32)).bind fun _ =>
        (uniform (BitVec 32)).bind fun a_2 =>
        (uniform (BitVec 32)).bind fun _ =>
        (uniform (BitVec 32)).bind fun a_4 =>
        (uniform (BitVec 32 × BitVec 2 → BitVec 32)).bind fun _ =>
        (uniform (BitVec 32 × BitVec 32 → BitVec 32)).bind fun _ =>
        (uniform (BitVec 32 × BitVec 32 → BitVec 32)).bind fun _ =>
        (uniform (BitVec 1 × BitVec 1 × BitVec 32 → BitVec 32)).bind fun _ =>
          bernoulliPMF
            ((if a 0#2 ≠ a 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
              (if ¬ (a_2 ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) *
              (if (a_4.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0))
            (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
        ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * ((2 ^ 20 - 1 : ℝ) / 2 ^ 20) * (1 / 16) := by
      simp_rw [PMF.bind_const]; exact hinner_s s
    exact congrArg ((activeCfg.secretDist s).toReal * ·) hp, ← Finset.sum_mul]
  have hsum1 : (∑ s : BitVec 32, (activeCfg.secretDist s).toReal) = 1 := by
    rw [← ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.coe_le_one _ _),
      show (∑ s : BitVec 32, activeCfg.secretDist s) =
        ∑' s : BitVec 32, activeCfg.secretDist s from (tsum_fintype _).symm,
      activeCfg.secretDist.tsum_coe, ENNReal.toReal_one]
  rw [hsum1, one_mul]

/-- `liveSimOracleFull` always rejects `activeQuery pv`. -/
private theorem active_liveSimOracleFull_activeQuery (pv : PublicView activeTypes 2)
    (hDiv : LiveDivTbl activeTypes 32) (hCt : activeTypes.Ct → BitVec 32)
    (hSs : LiveSsTbl activeTypes 32) (hFb : LiveFbTbl activeTypes 32)
    (hPk : activeTypes.Pk → BitVec 32) (hFO : LiveFoTbl activeTypes 32)
    (hKdf : LiveKdfTbl activeTypes 32) (msgEnum : List activeTypes.Msg) :
    liveSimOracleFull activeCfg pv.pubKeys pv.challenge.ctX hDiv hCt hSs hFb hPk hFO hKdf
      msgEnum (activeQuery pv) = U12Outcome.botStage1 := by
  simp [liveSimOracleFull, activeQuery]

/-- Exact Game 2 (collision-free) acceptance probability for `activeAdv`: `0`. -/
theorem active_probHonestGame2NoColl_eq_zero (b : Bool) :
    probHonestGame2NoColl activeCfg activeAdv activeMsgEnum b = 0 := by
  unfold probHonestGame2NoColl honestFullAvg honestSampleAvg avgCtPkFo
  have hz : ∀ smp hCt hPk hFO,
      (if pkHashNoColl activeCfg smp hPk then
        interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
          (smp.honestGame1Tables activeCfg hCt hPk hFO)
          (fun _ => liveSimOracleFull activeCfg (fun j => (smp.pubKeys activeCfg j).2)
            (smp.challengeCt activeCfg) smp.hDiv hCt (smp.programHSs activeCfg hCt) smp.hFb hPk
            (smp.programHFO activeCfg hPk hFO) (smp.programHKdf activeCfg) activeMsgEnum)
      else 0) = 0 := fun smp hCt hPk hFO => by
    rw [activeAdv_interactiveProb_eq]
    have hbot := active_liveSimOracleFull_activeQuery (honestView activeCfg smp b)
      smp.hDiv hCt (smp.programHSs activeCfg hCt) smp.hFb hPk
      (smp.programHFO activeCfg hPk hFO) (smp.programHKdf activeCfg) activeMsgEnum
    change (if pkHashNoColl activeCfg smp hPk then
        if liveSimOracleFull activeCfg (honestView activeCfg smp b).pubKeys
            (honestView activeCfg smp b).challenge.ctX smp.hDiv hCt
            (smp.programHSs activeCfg hCt) smp.hFb hPk (smp.programHFO activeCfg hPk hFO)
            (smp.programHKdf activeCfg) activeMsgEnum
            (activeQuery (honestView activeCfg smp b)) = U12Outcome.note 1#1
        then (1 : ℝ) else 0 else 0) = 0
    rw [hbot]; simp
  simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]

/-- `liveSimBernoulli` for `activeAdv` is identically `PMF.pure false`. -/
private theorem active_liveSimBernoulli_eq_pure_false (pk : Fin 2 → activeTypes.Pk)
    (ctStar : activeTypes.Ct) (cEnc : activeTypes.AeadCt)
    (hDiv : LiveDivTbl activeTypes 32) (hSs : LiveSsTbl activeTypes 32)
    (hFb : LiveFbTbl activeTypes 32) (hKdf : LiveKdfTbl activeTypes 32) :
    liveSimBernoulli activeCfg activeAdv activeMsgEnum pk ctStar cEnc hDiv hSs hFb hKdf =
      PMF.pure false := by
  unfold liveSimBernoulli
  have hzero : avgCtPkFo (fun hCt hPk hFO =>
      interactiveProb
        (activeAdv.toInteractiveQAlg ⟨activeCfg.diversifiers, pk, activeCfg.ivkC,
          ⟨activeCfg.epkStar, cEnc, ctStar⟩⟩)
        (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
        (fun _ => liveSimOracleFull activeCfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf
          activeMsgEnum)) = 0 := by
    unfold avgCtPkFo
    have hz : ∀ hCt hPk hFO,
        interactiveProb
          (activeAdv.toInteractiveQAlg ⟨activeCfg.diversifiers, pk, activeCfg.ivkC,
            ⟨activeCfg.epkStar, cEnc, ctStar⟩⟩)
          (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
          (fun _ => liveSimOracleFull activeCfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf
            activeMsgEnum) = 0 := fun hCt hPk hFO => by
      rw [activeAdv_interactiveProb_eq]
      have hbot := active_liveSimOracleFull_activeQuery
        ⟨activeCfg.diversifiers, pk, activeCfg.ivkC, ⟨activeCfg.epkStar, cEnc, ctStar⟩⟩
        hDiv hCt hSs hFb hPk hFO hKdf activeMsgEnum
      change (if liveSimOracleFull activeCfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf activeMsgEnum
          (activeQuery ⟨activeCfg.diversifiers, pk, activeCfg.ivkC,
            ⟨activeCfg.epkStar, cEnc, ctStar⟩⟩) = U12Outcome.note 1#1 then (1 : ℝ) else 0) = 0
      rw [hbot]; simp
    simp_rw [hz, Finset.sum_const_zero, zero_div]
  ext u
  have hcoe : ∀ (f : Bool → ENNReal) (h : HasSum f 1) (x : Bool),
      (⟨f, h⟩ : { g : Bool → ENNReal // HasSum g 1 }).val x = f x := fun _ _ _ => rfl
  simp only [bernoulliPMF, hzero, sub_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero]
  cases u
  · change (⟨fun b => if b = true then (0 : ENNReal) else 1, _⟩ :
      { g : Bool → ENNReal // HasSum g 1 }).val false = (PMF.pure false) false
    rw [hcoe, PMF.pure_apply]; simp
  · change (⟨fun b => if b = true then (0 : ENNReal) else 1, _⟩ :
      { g : Bool → ENNReal // HasSum g 1 }).val true = (PMF.pure false) true
    rw [hcoe, PMF.pure_apply]; simp

/-- `liveSampleRun` for `activeAdv` is identically `PMF.pure false`. -/
private theorem active_liveSampleRun_eq_pure_false (b : Bool) (pk : Fin 2 → activeTypes.Pk)
    (ctStar : activeTypes.Ct) :
    liveSampleRun activeCfg activeAdv activeMsgEnum b pk ctStar = PMF.pure false := by
  simp [liveSampleRun, liveBind4Tables, active_liveSimBernoulli_eq_pure_false, PMF.bind_const]

/-- `samplerDistAdvantage` vanishes for `activeBridge` and `activeAdv` on the live theorem. -/
theorem active_live_sampler_eq_zero (b : Bool) :
    (samplerDistAdvantage activeBridge.genSecret activeBridge.pke.encSecretDist
      (liveGame3GenSecretDist activeCfg activeBridge.pke activeBridge.genMat
        activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal = 0 := by
  simp [samplerDistAdvantage, activeBridge, PMF.map_id, pmfDist]

/-- Key-replacement `M`-block MLWR advantage vanishes for `activeAdv` on the live theorem. -/
theorem active_live_mlwrKeys_eq_zero (b : Bool) :
    (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).keyCfg 2
      (liveGame34KeysDist activeCfg activeBridge.pke activeBridge.genMat
        activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal = 0 := by
  have hrun : ∀ inst,
      (liveGame34KeysDist activeCfg activeBridge.pke activeBridge.genMat
        activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b).run inst =
      PMF.pure false := fun inst => by
    simp [liveGame34KeysDist, active_liveSampleRun_eq_pure_false, PMF.bind_const]
  simp [mlwrAdvantage, hrun, pmfDist]

/-- Ciphertext-replacement `1`-block MLWR advantage vanishes for `activeAdv` on the live
theorem. -/
theorem active_live_mlwrCt_eq_zero (b : Bool) :
    (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).encMlwrConfig 1
      (liveGame34CtDist activeCfg activeBridge.pke activeBridge.genMat
        activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal = 0 := by
  have hrun : ∀ ctInst,
      (liveGame34CtDist activeCfg activeBridge.pke activeBridge.genMat
        activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b).run ctInst =
      PMF.pure false := fun ctInst => by
    simp [liveGame34CtDist, active_liveSampleRun_eq_pure_false, PMF.bind_const]
  simp [mlwrAdvantage, hrun, pmfDist]

/-- AEAD IND-CPA advantage vanishes for `liveAeadIndCpaAdv` on `activeAdv`. -/
theorem active_live_aeadIndCpa_eq_zero :
    (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
      (liveAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt
        activeAdv activeMsgEnum)).toReal = 0 := by
  have hgame : ∀ b : Bool,
      aeadIndCpaGame ⟨activeCfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt
          activeAdv activeMsgEnum) b = PMF.pure false := fun b => by
    simp [aeadIndCpaGame, liveAeadIndCpaAdv, liveBind4Tables,
      active_liveSimBernoulli_eq_pure_false, PMF.bind_const]
  simp [aeadIndCpaAdvantage, hgame, pmfDist]

/-- Per-context Game-1 (collision-free) acceptance probability for `activeAdv`, averaged over the
`ss` fiber. -/
noncomputable def activeCtxG1Prob (b : Bool)
    (ctx : HonestCtxNoSs activeTypes 32) : ℝ :=
  if pkHashNoColl activeCfg (ctx.withSs 0#32) ctx.hPk ∧ b = true ∧
      ¬ (ctx.rStarBits ^^^ ctx.secretVec).toNat < 2 ^ 12 ∧
      (ctx.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12
  then 1 else 0

/-- Constant-amplitude 1-query `H_KDF` algorithm witnessing `LiveHop12Witness.kdfAlg` on
`activeAdv` (ignores the `H_KDF` oracle response; see module docstring scope caveat). -/
noncomputable def activeKdfAlg (b : Bool) (ctx : HonestCtxNoSs activeTypes 32) :
    LiveKdfQAlg activeTypes 32 1 Bool :=
  let p := activeCtxG1Prob b ctx
  let x0 : LiveKdfDom activeTypes := (0#1, 0#1, 0#32)
  { initState :=
      if p = 1 then QState.basis (x0, 0#32, true) else QState.basis (x0, 0#32, false)
    initState_norm := by split_ifs <;> exact QState.norm_basis _
    step := fun _ => LinearMap.id
    step_unitary := fun _ => IsUnitary.id }

/-- Measurement projector for `activeKdfAlg` selecting `Bool = true`. -/
noncomputable def activeKdfProj (_ctx : HonestCtxNoSs activeTypes 32) :
    QState (LiveKdfDom activeTypes × BitVec 32 × Bool) →ₗ[ℂ]
      QState (LiveKdfDom activeTypes × BitVec 32 × Bool) :=
  coordProj {s | s.2.2 = true}

/-- Exact `measProb` of `activeKdfAlg` on any `H_KDF` table equals `activeCtxG1Prob b ctx`. -/
private theorem activeKdfAlg_measProb_eq (b : Bool) (ctx : HonestCtxNoSs activeTypes 32)
    (H : LiveKdfTbl activeTypes 32) :
    measProb (activeKdfProj ctx) (runQAlgBitVec (activeKdfAlg b ctx) H) =
      activeCtxG1Prob b ctx := by
  let x0 : LiveKdfDom activeTypes := (0#1, 0#1, 0#32)
  unfold activeKdfAlg activeKdfProj runQAlgBitVec runQAlgWith
  have hstep : ∀ w : Bool,
      bitVecXorOracle H (QState.basis (x0, 0#32, w)) = QState.basis (x0, H x0, w) := fun w => by
    ext ⟨x, y, z⟩
    simp only [bitVecXorOracle_apply, QState.basis, PiLp.single_apply, Prod.mk.injEq]
    by_cases hx : x = x0 <;> by_cases hz : z = w <;> simp only [hx, hz, true_and, false_and,
      ↓reduceIte, and_true, and_false]
    · have hiff : y ^^^ H x0 = 0#32 ↔ y = H x0 :=
        ⟨fun h => by simpa [BitVec.xor_assoc] using congrArg (· ^^^ H x0) h,
          fun h => by simp [h]⟩
      by_cases hy : y = H x0 <;> simp [hy, hiff]
  by_cases hp : activeCtxG1Prob b ctx = 1
  · suffices h1 : measProb (coordProj {s : LiveKdfDom activeTypes × BitVec 32 × Bool |
        s.2.2 = true}) (runQAlgBitVec (activeKdfAlg b ctx) H) = 1 by
      exact h1.trans hp.symm
    have hinit : (activeKdfAlg b ctx).initState = QState.basis (x0, 0#32, true) := by
      dsimp only [activeKdfAlg]; exact ite_eq_left hp
    have hrun : runQAlgBitVec (activeKdfAlg b ctx) H = QState.basis (x0, H x0, true) := by
      change bitVecXorOracle H (activeKdfAlg b ctx).initState = _
      rw [hinit]; exact hstep true
    rw [hrun]
    have hpr : coordProj {s : LiveKdfDom activeTypes × BitVec 32 × Bool | s.2.2 = true}
        (QState.basis (x0, H x0, true)) = QState.basis (x0, H x0, true) := by
      ext s; by_cases hs : s = (x0, H x0, true) <;> simp [coordProj_apply, QState.basis, hs]
    rw [measProb, hpr, QState.norm_basis, one_pow]
  · have hp0 : activeCtxG1Prob b ctx = 0 := by
      dsimp only [activeCtxG1Prob] at hp ⊢; split_ifs at hp ⊢ <;> [exact absurd rfl hp; rfl]
    suffices h0 : measProb (coordProj {s : LiveKdfDom activeTypes × BitVec 32 × Bool |
        s.2.2 = true}) (runQAlgBitVec (activeKdfAlg b ctx) H) = 0 by
      exact h0.trans hp0.symm
    have hinit : (activeKdfAlg b ctx).initState = QState.basis (x0, 0#32, false) := by
      dsimp only [activeKdfAlg]; exact ite_eq_right hp
    have hrun : runQAlgBitVec (activeKdfAlg b ctx) H = QState.basis (x0, H x0, false) := by
      change bitVecXorOracle H (activeKdfAlg b ctx).initState = _
      rw [hinit]; exact hstep false
    rw [hrun]
    have hpr : coordProj {s : LiveKdfDom activeTypes × BitVec 32 × Bool | s.2.2 = true}
        (QState.basis (x0, H x0, false)) = 0 := by
      ext s; by_cases hs : s = (x0, H x0, false) <;> simp [coordProj_apply, QState.basis, hs]
    rw [measProb, hpr, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]

/-- Exact `probNoUnpub` value induced by `activeKdfAlg` equals `probHonestGame1NoColl`. -/
theorem activeKdfAlg_avg_eq_game1NoColl (b : Bool) :
    (∑' ctx : HonestCtxNoSs activeTypes 32, (honestCtxNoSsDist activeCfg ctx).toReal *
      ((∑ ss : activeTypes.SharedSecret, measProb (activeKdfProj ctx)
        (runQAlgBitVec (activeKdfAlg b ctx)
          ((ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss)).programHKdf activeCfg))) /
        (@Fintype.card activeTypes.SharedSecret activeTypes.fintypeSharedSecret : ℝ))) =
    probHonestGame1NoColl activeCfg activeAdv b := by
  let _ : Fintype activeTypes.SharedSecret := activeTypes.fintypeSharedSecret
  let _ : Nonempty activeTypes.SharedSecret := activeTypes.nonemptySharedSecret
  let F (smp : HonestSample activeTypes 32) (hCt : activeTypes.Ct → BitVec 32)
      (hPk : activeTypes.Pk → BitVec 32) (hFO : LiveFoTbl activeTypes 32) : ℝ :=
    if pkHashNoColl activeCfg smp hPk then
      interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
        (smp.honestGame1Tables activeCfg hCt hPk hFO)
        (fun _ => honestDecapOracle activeCfg smp b hCt hPk hFO)
    else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by
      dsimp only [F]; split_ifs
      · exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
      · exact ⟨le_rfl, zero_le_one⟩
  rw [show probHonestGame1NoColl activeCfg activeAdv b = honestFullAvg activeCfg F from rfl,
    honestFullAvg_eq_bind_bernoulli activeCfg F hF (honestCtxNoSsDist activeCfg)
      (fun ctx => (uniform activeTypes.SharedSecret).map fun ss =>
        (ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoSs_bind activeCfg)]
  refine tsum_congr fun ctx => congrArg ((honestCtxNoSsDist activeCfg ctx).toReal * ·) ?_
  have hmap : (((uniform activeTypes.SharedSecret).map fun ss =>
        (ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)).bind
      fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
        (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) =
      (uniform activeTypes.SharedSecret).bind fun ss =>
        bernoulliPMF (F (ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss))
          ctx.hCt ctx.hPk ctx.hFO) (hF _ _ _ _).1 (hF _ _ _ _).2 :=
    PMF.bind_map _ _ _
  rw [hmap, pmfBind_bernoulli_true_toReal _ _ (fun ss => hF _ _ _ _)]
  have hterm : ∀ ss : activeTypes.SharedSecret,
      measProb (activeKdfProj ctx)
        (runQAlgBitVec (activeKdfAlg b ctx)
          ((ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss)).programHKdf activeCfg)) =
      F (ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO :=
    fun ss => by
      rw [activeKdfAlg_measProb_eq]
      dsimp only [F, activeCtxG1Prob]
      by_cases hnc : pkHashNoColl activeCfg (ctx.withSs 0#32) ctx.hPk
      · have hnc' : pkHashNoColl activeCfg
            (ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss)) ctx.hPk := hnc
        rw [ite_eq_left hnc', active_game1_pt_eq]
        change (if pkHashNoColl activeCfg (ctx.withSs 0#32) ctx.hPk ∧
              b = true ∧ ¬ (ctx.rStarBits ^^^ ctx.secretVec).toNat < 2 ^ 12 ∧
              (ctx.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) =
            if b = true ∧ ¬ (ctx.rStarBits ^^^ ctx.secretVec).toNat < 2 ^ 12 ∧
              (ctx.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0
        by_cases hc : b = true ∧ ¬ (ctx.rStarBits ^^^ ctx.secretVec).toNat < 2 ^ 12 ∧
            (ctx.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12
        · rw [ite_eq_left ⟨hnc, hc⟩, ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc]
      · have hnc' : ¬ pkHashNoColl activeCfg
            (ctx.withSs (activeCfg.codec.toSharedSecretEquiv.symm ss)) ctx.hPk := hnc
        rw [ite_eq_right hnc', ite_eq_right (fun h => hnc h.1)]
  simp_rw [hterm, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, inv_mul_eq_div]

/-- Same-`epk` real decryption oracle used in `activeLiveHop12Witness`: decrypts valid
same-`epk` forgeries under `kStar` and rejects everything else with `.botStage1`. -/
noncomputable def activeIntRealDecap (b : Bool) (ctx : HonestCtxNoK activeTypes 32)
    (kStar : activeTypes.AeadKey) (q : DecapQuery activeTypes) : U12Outcome activeTypes.Note :=
  let smp := ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)
  let qStar : DecapQuery activeTypes :=
    ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
      smp.challengeCt activeCfg⟩
  if isSameEpkForgery qStar q then
    match activeCfg.alg.aeadDecrypt kStar q.aeadCt with
    | some pt => .note pt.2
    | none => .botStage1
  else .botStage1

/-- Exact `probSameStart` for `activeIntRealDecap`: `0` when `b = false`, and
`((2 ^ 32 - 1) ^ 2 / 2 ^ 64) * (1 / 16)` when `b = true`. -/
theorem active_probSameStart_eq (b : Bool) :
    (∑' ctx : HonestCtxNoK activeTypes 32, (honestCtxNoKDist activeCfg ctx).toReal *
      ((∑ kStar : activeTypes.AeadKey,
        let smp := ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)
        let qStar : DecapQuery activeTypes :=
          ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
            smp.challengeCt activeCfg⟩
        let pv : PublicView activeTypes 2 :=
          ⟨activeCfg.diversifiers, fun j => (smp.pubKeys activeCfg j).2, activeCfg.ivkC, qStar⟩
        if pkHashNoColl activeCfg smp ctx.hPk then
          interactiveProb (activeAdv.toInteractiveQAlg pv)
            (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => activeIntRealDecap b ctx kStar)
        else 0) / (@Fintype.card activeTypes.AeadKey activeTypes.fintypeAeadKey : ℝ))) =
    if b then ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 16) else 0 := by
  let _ : Fintype activeTypes.AeadKey := activeTypes.fintypeAeadKey
  let _ : Nonempty activeTypes.AeadKey := activeTypes.nonemptyAeadKey
  let F (smp : HonestSample activeTypes 32) (_ : activeTypes.Ct → BitVec 32)
      (hPk : activeTypes.Pk → BitVec 32) (_ : LiveFoTbl activeTypes 32) : ℝ :=
    if pkHashNoColl activeCfg smp hPk ∧ b = true ∧
        (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  have hlhs :
      (∑' ctx : HonestCtxNoK activeTypes 32, (honestCtxNoKDist activeCfg ctx).toReal *
        ((∑ kStar : activeTypes.AeadKey,
          let smp := ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery activeTypes :=
            ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
              smp.challengeCt activeCfg⟩
          let pv : PublicView activeTypes 2 :=
            ⟨activeCfg.diversifiers, fun j => (smp.pubKeys activeCfg j).2, activeCfg.ivkC, qStar⟩
          if pkHashNoColl activeCfg smp ctx.hPk then
            interactiveProb (activeAdv.toInteractiveQAlg pv)
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => activeIntRealDecap b ctx kStar)
          else 0) / (@Fintype.card activeTypes.AeadKey activeTypes.fintypeAeadKey : ℝ))) =
      honestFullAvg activeCfg F := by
    rw [honestFullAvg_eq_bind_bernoulli activeCfg F hF (honestCtxNoKDist activeCfg)
      (fun ctx => (uniform activeTypes.AeadKey).map fun kStar =>
        (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoK_bind activeCfg)]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKDist activeCfg ctx).toReal * ·) ?_
    have hmap : (((uniform activeTypes.AeadKey).map fun kStar =>
          (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar),
            ctx.hCt, ctx.hPk, ctx.hFO)).bind
        fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) =
        (uniform activeTypes.AeadKey).bind fun kStar =>
          bernoulliPMF (F (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar))
            ctx.hCt ctx.hPk ctx.hFO)
            (hF (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)) ctx.hCt ctx.hPk ctx.hFO).1
            (hF (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar))
              ctx.hCt ctx.hPk ctx.hFO).2 :=
      PMF.bind_map _ _ _
    rw [hmap, pmfBind_bernoulli_true_toReal _ _
      (fun kStar => hF (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar))
        ctx.hCt ctx.hPk ctx.hFO)]
    have hunif : ∀ kStar : activeTypes.AeadKey,
        ((uniform activeTypes.AeadKey) kStar).toReal =
          (@Fintype.card activeTypes.AeadKey activeTypes.fintypeAeadKey : ℝ)⁻¹ := fun _ => by
      rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hunif, ← Finset.mul_sum, inv_mul_eq_div]
    have hsum_eq :
        (∑ kStar : activeTypes.AeadKey,
          let smp := ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery activeTypes :=
            ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
              smp.challengeCt activeCfg⟩
          let pv : PublicView activeTypes 2 :=
            ⟨activeCfg.diversifiers, fun j => (smp.pubKeys activeCfg j).2, activeCfg.ivkC, qStar⟩
          if pkHashNoColl activeCfg smp ctx.hPk then
            interactiveProb (activeAdv.toInteractiveQAlg pv)
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => activeIntRealDecap b ctx kStar)
          else 0) =
        ∑ kStar : activeTypes.AeadKey,
          F (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar))
            ctx.hCt ctx.hPk ctx.hFO := by
      refine Finset.sum_congr rfl fun kStar _ => ?_
      dsimp only [F]
      by_cases hnc : pkHashNoColl activeCfg
          (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)) ctx.hPk
      · rw [ite_eq_left hnc, activeAdv_interactiveProb_eq]
        unfold activeIntRealDecap
        have hsame : isSameEpkForgery
            ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
              (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt activeCfg⟩
            (activeQuery ⟨activeCfg.diversifiers,
              fun j => ((ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)).pubKeys
                activeCfg j).2,
              activeCfg.ivkC,
              ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
                (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt activeCfg⟩⟩) :=
          ⟨rfl, rfl, by
            intro h; have ht := congrArg (fun x => x.2.2.2) h
            simp [activeQuery, activeTweak] at ht⟩
        rw [ite_eq_left hsame]
        have haead : activeCfg.alg.aeadDecrypt kStar
            (activeTweak (activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b))) =
            if (kStar.extractLsb' 0 16).toNat < 2 ^ 12 then
              some (activeCfg.challengePt b) else none := by
          dsimp only [activeCfg, activeAlg, activeTweak]
          by_cases hk : (kStar.extractLsb' 0 16).toNat < 2 ^ 12
          · rw [ite_eq_left ⟨rfl, Or.inr hk⟩, ite_eq_left hk]
            cases b
            · refine congrArg some (Prod.ext rfl ?_)
              rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
            · refine congrArg some (Prod.ext rfl ?_)
              rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
          · rw [ite_eq_right (by
                rintro ⟨_, h⟩; cases h with | inl h => cases h | inr h => exact hk h),
              ite_eq_right hk]
        change (if (match activeCfg.alg.aeadDecrypt kStar
              (activeTweak (activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b))) with
            | some pt => U12Outcome.note pt.2 | none => .botStage1) = .note 1#1
            then (1 : ℝ) else 0) = _
        rw [haead]
        by_cases hk : (kStar.extractLsb' 0 16).toNat < 2 ^ 12
        · rw [ite_eq_left hk]
          cases b
          · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte,
              activeCfg, HonestQromConfig.challengePt]
            exact ite_eq_right (fun h => by cases h)
          · change (if U12Outcome.note 1#1 = U12Outcome.note 1#1 then (1 : ℝ) else 0) = _
            rw [ite_eq_left rfl, ite_eq_left ⟨hnc, rfl, hk⟩]
        · rw [ite_eq_right hk, ite_eq_right (fun h => by cases h),
            ite_eq_right (fun h => hk h.2.2)]
      · rw [ite_eq_right hnc, ite_eq_right (fun h => hnc h.1)]
    exact congrArg (· / (@Fintype.card activeTypes.AeadKey activeTypes.fintypeAeadKey : ℝ))
      hsum_eq
  rw [hlhs]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold honestFullAvg honestSampleAvg avgCtPkFo
    have hz : ∀ (smp : HonestSample activeTypes 32) (hCt : activeTypes.Ct → BitVec 32)
        (hPk : activeTypes.Pk → BitVec 32) (hFO : LiveFoTbl activeTypes 32),
        F smp hCt hPk hFO = 0 := fun _ _ _ _ => by simp [F]
    simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]
  · simp only [↓reduceIte]
    unfold honestFullAvg honestSampleAvg avgCtPkFo
    have hstep : ∀ smp : HonestSample activeTypes 32,
        ((∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
            ∑ hFO : LiveFoTbl activeTypes 32, F smp hCt hPk hFO) /
          ((Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
            ((Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) *
              (Fintype.card (LiveFoTbl activeTypes 32) : ℝ)))) =
        (if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
        (if (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) := fun smp => by
      dsimp only [F]
      have hct_pos : (0 : ℝ) < (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hfo_pos : (0 : ℝ) < (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hpk_pos : (0 : ℝ) < (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      by_cases hk : (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12
      · rw [ite_eq_left hk, mul_one]
        have hpk_avg : (∑ hPk : activeTypes.Pk → BitVec 32,
              if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0) /
              (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) =
            if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0 := by
          by_cases hrho : smp.rhoOf 0#2 ≠ smp.rhoOf 1#2
          · rw [ite_eq_left hrho]
            have hpk_ne : (smp.pubKeys activeCfg ⟨0, by decide⟩).2 ≠
                (smp.pubKeys activeCfg ⟨1, by decide⟩).2 := fun heq =>
              hrho (congrArg Prod.snd heq)
            have hiff : ∀ hPk : activeTypes.Pk → BitVec 32,
                pkHashNoColl activeCfg smp hPk ↔
                  hPk (smp.pubKeys activeCfg ⟨0, by decide⟩).2 ≠
                    hPk (smp.pubKeys activeCfg ⟨1, by decide⟩).2 := fun hPk => by
              constructor
              · intro hinj heq; exact absurd (hinj heq) (by decide)
              · intro hne i j hij
                fin_cases i <;> fin_cases j
                · rfl
                · exact absurd hij hne
                · exact absurd hij.symm hne
                · rfl
            simp_rw [hiff]
            rw [avg_eval_two_ne hpk_ne, live_card_bv32]; norm_num
          · push Not at hrho
            rw [ite_eq_right (not_not.mpr hrho)]
            have hnone : ∀ hPk : activeTypes.Pk → BitVec 32, ¬ pkHashNoColl activeCfg smp hPk :=
              fun hPk hinj => by
                have hpk_eq : (smp.pubKeys activeCfg ⟨0, by decide⟩).2 =
                    (smp.pubKeys activeCfg ⟨1, by decide⟩).2 := by
                  simp [HonestSample.pubKeys, activeCfg, activeAlg, hrho]
                exact absurd (hinj (congrArg hPk hpk_eq)) (by decide)
            simp_rw [ite_eq_right (hnone _), Finset.sum_const_zero, zero_div]
        have hs' : ∀ (hPk : activeTypes.Pk → BitVec 32),
            (if pkHashNoColl activeCfg smp hPk ∧ true = true ∧
                (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) =
            if pkHashNoColl activeCfg smp hPk then 1 else 0 := fun hPk => by
          by_cases h : pkHashNoColl activeCfg smp hPk
          · rw [ite_eq_left ⟨h, rfl, hk⟩, ite_eq_left h]
          · rw [ite_eq_right (fun hx => h hx.1), ite_eq_right h]
        have hsum_fo_eq : ∀ (hPk : activeTypes.Pk → BitVec 32),
            (∑ _hFO : LiveFoTbl activeTypes 32,
              if pkHashNoColl activeCfg smp hPk ∧ true = true ∧
                  (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) =
            (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
              if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0 := fun hPk => by
          rw [hs' hPk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpk_sum_eq :
            (∑ _hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
              ∑ _hFO : LiveFoTbl activeTypes 32,
                if pkHashNoColl activeCfg smp hPk ∧ true = true ∧
                    (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) =
            (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
              (∑ hPk : activeTypes.Pk → BitVec 32,
                (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
                  if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0) := by
          trans (∑ _hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
              (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
                if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun hPk _ => hsum_fo_eq hPk
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show (∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
              ∑ hFO : LiveFoTbl activeTypes 32, F smp hCt hPk hFO) =
            (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
              (∑ hPk : activeTypes.Pk → BitVec 32,
                (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
                  if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0) from hpk_sum_eq]
        rw [show (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
            (∑ hPk : activeTypes.Pk → BitVec 32,
              (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
                if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0) =
            (Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
              (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) *
              (∑ hPk : activeTypes.Pk → BitVec 32,
                if pkHashNoColl activeCfg smp hPk then (1 : ℝ) else 0) by
          rw [← Finset.mul_sum]; ring, ← hpk_avg]
        field_simp [hct_pos.ne', hpk_pos.ne', hfo_pos.ne']
      · rw [ite_eq_right hk, mul_zero]
        have hs0 : ∀ (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
            (hFO : LiveFoTbl activeTypes 32), F smp hCt hPk hFO = 0 := fun _ _ _ => by
          dsimp only [F]; exact ite_eq_right (fun h => hk h.2.2)
        have hz_sum : (∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
            ∑ hFO : LiveFoTbl activeTypes 32, F smp hCt hPk hFO) = 0 :=
          Finset.sum_eq_zero fun hCt _ => Finset.sum_eq_zero fun hPk _ =>
            Finset.sum_eq_zero fun hFO _ => hs0 hCt hPk hFO
        rw [hz_sum, zero_div]
    let g (smp : HonestSample activeTypes 32) : ℝ :=
      (if smp.rhoOf 0#2 ≠ smp.rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
      (if (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0)
    have htsum_eq :
        (∑' smp : HonestSample activeTypes 32, (honestSampleDist activeCfg smp).toReal *
          ((∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
            ∑ hFO : LiveFoTbl activeTypes 32, F smp hCt hPk hFO) /
            ((Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
              (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) *
              (Fintype.card (LiveFoTbl activeTypes 32) : ℝ)))) =
        ∑' smp : HonestSample activeTypes 32, (honestSampleDist activeCfg smp).toReal * g smp :=
      tsum_congr fun smp => congrArg ((honestSampleDist activeCfg smp).toReal * ·)
        (by rw [mul_assoc]; exact hstep smp)
    have hdrop : ∀ {α : Type} [Fintype α] [Nonempty α] (x : PMF Bool),
        (uniform α).bind (fun _ => x) = x := fun x => by
      ext u; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul]
    have hg_mem : ∀ smp, 0 ≤ g smp ∧ g smp ≤ 1 := fun _ => by
      dsimp only [g]; split_ifs <;> norm_num
    refine htsum_eq.trans ?_
    rw [show (∑' smp, (honestSampleDist activeCfg smp).toReal * g smp) =
        (((honestSampleDist activeCfg).bind fun smp =>
          bernoulliPMF (g smp) (hg_mem smp).1 (hg_mem smp).2) true).toReal by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun smp => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ smp))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact tsum_congr fun smp => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]]
    have hrho_avg : (∑ rhoOf : BitVec 2 → BitVec 32,
        if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) /
        (Fintype.card (BitVec 2 → BitVec 32) : ℝ) = (2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64 := by
      have hmul : (∑ rhoOf : BitVec 2 → BitVec 32,
          if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) =
          ((2 ^ 32 - 1 : ℝ) / 2 ^ 32) *
            (∑ rhoOf : BitVec 2 → BitVec 32, if rhoOf 0#2 ≠ rhoOf 1#2 then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hmul, mul_div_assoc, avg_eval_two_ne (by decide : (0#2 : BitVec 2) ≠ 1#2), live_card_bv32]
      push_cast; norm_num
    have hk_avg :
        (∑ k : BitVec 32, if (k.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) /
        (Fintype.card (BitVec 32) : ℝ) = (1 : ℝ) / 16 := by
      rw [Finset.sum_boole, live_card_bv32_low16_lt_pow12, live_card_bv32]; norm_num
    unfold honestSampleDist
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, g]
    have hinner : (((uniform (BitVec 2 → BitVec 32)).bind fun rhoOf =>
        (uniform (BitVec 32)).bind fun kBits =>
          bernoulliPMF
            ((if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
              (if (kBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0))
            (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
        ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 16) := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      have hrow : ∀ rhoOf : BitVec 2 → BitVec 32,
          (((uniform (BitVec 32)).bind fun kBits =>
            bernoulliPMF
              ((if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
                (if (kBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0))
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
          (if rhoOf 0#2 ≠ rhoOf 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) * (1 / 16) :=
        fun rhoOf => by
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
        simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          bernoulliPMF_true_toReal, ← Finset.mul_sum, inv_mul_eq_div]
        rw [mul_div_assoc, hk_avg]
      simp_rw [ENNReal.toReal_mul, hrow, uniform_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← Finset.mul_sum, inv_mul_eq_div]
      rw [← Finset.sum_mul, mul_div_right_comm, hrho_avg]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    simp only [ENNReal.toReal_mul]
    rw [Finset.sum_congr rfl fun s _ => by
      have hp : (((uniform (BitVec 2 → BitVec 32)).bind fun a =>
          (uniform (BitVec 32)).bind fun _ =>
          (uniform (BitVec 32)).bind fun _ =>
          (uniform (BitVec 32)).bind fun _ =>
          (uniform (BitVec 32)).bind fun a_4 =>
          (uniform (BitVec 32 × BitVec 2 → BitVec 32)).bind fun _ =>
          (uniform (BitVec 32 × BitVec 32 → BitVec 32)).bind fun _ =>
          (uniform (BitVec 32 × BitVec 32 → BitVec 32)).bind fun _ =>
          (uniform (BitVec 1 × BitVec 1 × BitVec 32 → BitVec 32)).bind fun _ =>
            bernoulliPMF
              ((if a 0#2 ≠ a 1#2 then (2 ^ 32 - 1 : ℝ) / 2 ^ 32 else 0) *
                (if (a_4.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0))
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
          ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 16) := by
        simp_rw [PMF.bind_const]; exact hinner
      exact congrArg ((activeCfg.secretDist s).toReal * ·) hp, ← Finset.sum_mul]
    have hsum1 : (∑ s : BitVec 32, (activeCfg.secretDist s).toReal) = 1 := by
      rw [← ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
        (PMF.coe_le_one _ _),
        show (∑ s : BitVec 32, activeCfg.secretDist s) = ∑' s : BitVec 32, activeCfg.secretDist s
          from (tsum_fintype _).symm,
        activeCfg.secretDist.tsum_coe, ENNReal.toReal_one]
    rw [hsum1, one_mul]

/-- Concrete `LiveHop12Witness` on `activeCfg` / `activeAdv` / `activeMsgEnum` (`M = 2`,
`m = 32`, `qD = 1`, `γ = 32`, `∀ i, activeAdv.qRO i = 1`).
Note: `kdfAlg` is witness-chosen (ignores its `H_KDF` response) and `intRealDecap` omits the DFR
check, giving exact `εTable32 = 0`, exact `εTable13 = 0` at `b = false`, and exact
`εTable13 = ((2 ^ 32 - 1) ^ 2 / 2 ^ 64) * (1 / 2 ^ 24)` at `b = true`. -/
noncomputable def activeLiveHop12Witness (b : Bool) :
    LiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
      (State_ffp := Bool) (Z_int := Bool) (γ := 32) activeCfg activeAdv activeMsgEnum b where
  probNoUnpub := probHonestGame1NoColl activeCfg activeAdv b
  probKdfGuard := probHonestGame1NoColl activeCfg activeAdv b
  probSameStart := if b then ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 16) else 0
  εTable13 := if b then ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 2 ^ 24) else 0
  hεTable13 := by split_ifs <;> norm_num
  hTable13 := by
    cases b
    · simp [active_probHonestGame1NoColl_false_eq_zero]
    · simp only [↓reduceIte, active_probHonestGame1NoColl_true_eq]
      rw [show ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * ((2 ^ 20 - 1 : ℝ) / 2 ^ 20) * (1 / 16) -
            ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 16) =
            -(((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 2 ^ 24)) by ring,
        abs_neg, abs_of_nonneg (by norm_num)]
  probSameGuard := 0
  probGuarded := 0
  probExtracted := 0
  probFfpEnd := 0
  εTable32 := 0
  hεTable32 := le_rfl
  hTable32 := by simp [active_probHonestGame2NoColl_eq_zero]
  pDiv := 0
  pPkFiber := 0
  pRhoColl := 0
  pPkhColl := 0
  pSpread := 0
  hUnpubEq := by simp
  hUnpubDiv := by positivity
  hUnpubPkFiber := by positivity
  hUnpubColl := by rw [add_zero]; positivity
  hUnpubSpread := by positivity
  kdfAlg := activeKdfAlg b
  kdfProj := activeKdfProj
  kdfProj_isProj := fun _ => coordProj_isProj _
  hKdfStart := (activeKdfAlg_avg_eq_game1NoColl b).symm
  hKdfEnd := by
    rw [← activeKdfAlg_avg_eq_game1NoColl b]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoSsDist activeCfg ctx).toReal * ·) ?_
    let _ : Fintype activeTypes.SharedSecret := activeTypes.fintypeSharedSecret
    simp_rw [activeKdfAlg_measProb_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card (BitVec 32) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [mul_div_cancel_left₀ (activeCtxG1Prob b ctx) hpos.ne']
    exact (activeKdfAlg_measProb_eq b ctx ctx.hKdf).symm
  intOtherDecap := fun _ _ => .botStage1
  intRealDecap := activeIntRealDecap b
  hSameAgree := fun ctx kStar q hnb => by
    unfold activeIntRealDecap guardSameEpkOracle
    by_cases hf : isSameEpkForgery
        ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
          (ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt activeCfg⟩ q
    · rw [ite_eq_left hf, ite_eq_left hf]
      cases hd : activeCfg.alg.aeadDecrypt kStar q.aeadCt with
      | none => rfl
      | some pt => exact absurd ⟨hf, by simp [hd]⟩ hnb
    · rw [ite_eq_right hf, ite_eq_right hf]
  hSameStart := (active_probSameStart_eq b).symm
  hSameEnd := by
    symm
    have hz : ∀ (ctx : HonestCtxNoK activeTypes 32) (kStar : activeTypes.AeadKey),
        (let smp := ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)
         let qStar : DecapQuery activeTypes :=
           ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
             smp.challengeCt activeCfg⟩
         let pv : PublicView activeTypes 2 :=
           ⟨activeCfg.diversifiers, fun j => (smp.pubKeys activeCfg j).2, activeCfg.ivkC, qStar⟩
         if pkHashNoColl activeCfg smp ctx.hPk then
           interactiveProb (activeAdv.toInteractiveQAlg pv)
             (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
             (fun _ => guardSameEpkOracle qStar (fun _ => U12Outcome.botStage1))
         else 0) = 0 := fun ctx kStar => by
      dsimp only
      let smp := ctx.withK (activeCfg.codec.toAeadKeyEquiv.symm kStar)
      let qStar : DecapQuery activeTypes :=
        ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
          smp.challengeCt activeCfg⟩
      let pv : PublicView activeTypes 2 :=
        ⟨activeCfg.diversifiers, fun j => (smp.pubKeys activeCfg j).2, activeCfg.ivkC, qStar⟩
      split_ifs
      · rw [activeAdv_interactiveProb_eq]
        unfold guardSameEpkOracle
        by_cases h1 : isSameEpkForgery qStar (activeQuery pv)
        · rw [ite_eq_left h1]; simp
        · rw [ite_eq_right h1]; simp
      · rfl
    simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]
  εFresh := (1 : ℝ) / 2 ^ 16
  hFresh := active_hfresh
  diffOtherDecap := fun _ _ => U12Outcome.botStage1
  diffRealDecap := fun _ _ _ _ => U12Outcome.botStage1
  hDiffAgree := fun _ _ _ _ _ => by unfold guardDiffEpkOracle; split_ifs <;> rfl
  hDiffStart := by
    symm
    have hz : ∀ (ctx : HonestCtxNoSsKdf activeTypes 32) (ss : activeTypes.SharedSecret)
        (hKdf : LiveKdfTbl activeTypes 32),
        (let smp := ctx.withSsKdf (activeCfg.codec.toSharedSecretEquiv.symm ss) hKdf
         if pkHashNoColl activeCfg smp ctx.hPk then
           interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
             (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
             (fun _ => fun _ => U12Outcome.botStage1)
         else 0) = 0 := fun ctx ss hKdf => by
      dsimp only; split_ifs
      · rw [activeAdv_interactiveProb_eq]; simp
      · rfl
    simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]
  hDiffEnd := by
    symm
    have hz : ∀ (ctx : HonestCtxNoSsKdf activeTypes 32) (ss : activeTypes.SharedSecret)
        (hKdf : LiveKdfTbl activeTypes 32),
        (let smp := ctx.withSsKdf (activeCfg.codec.toSharedSecretEquiv.symm ss) hKdf
         if pkHashNoColl activeCfg smp ctx.hPk then
           interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
             (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
             (fun _ => guardDiffEpkOracle (honestView activeCfg smp b).challenge
               (fun _ => U12Outcome.botStage1))
         else 0) = 0 := fun ctx ss hKdf => by
      dsimp only
      let smp := ctx.withSsKdf (activeCfg.codec.toSharedSecretEquiv.symm ss) hKdf
      split_ifs
      · rw [activeAdv_interactiveProb_eq]
        unfold guardDiffEpkOracle
        by_cases h1 : isDiffEpkForgery (honestView activeCfg smp b).challenge
            (activeQuery (honestView activeCfg smp b))
        · rw [ite_eq_left h1]; simp
        · rw [ite_eq_right h1]; simp
      · rfl
    simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]
  extSpecs := fun _ =>
    { preSteps := []
      valReal := LinearMap.id
      valDiag := LinearMap.id
      candFn := fun _ => none }
  extFinalSteps := []
  extProj := LinearMap.id
  extInit := 0
  extInit_norm := by simp
  extValid :=
    { hp_nn := by positivity
      hM := ⟨rfl, fun _ _ => rfl⟩
      hM_comm := fun _ _ => rfl
      hpre_u := fun _ => IsUnitary.id
      hreal_u := fun _ => IsUnitary.id
      hdiag_u := fun _ => IsUnitary.id
      hfinal_u := IsUnitary.id
      hval_diff := fun _ _ => by simp
      htwo := fun _ _ _ => Or.inl (fun _ _ => rfl)
      hpre_valid := fun _ _ _ => trivial
      hdiag_comm := fun _ _ _ _ => rfl
      hfinal_valid := fun _ => trivial }
  extQFO := fun _ => by simp [suffixFOSince, suffixStepsFOQueryCount]
  hExtStart := by simp [hybridDiag, runHybrid, runHybridRange, runSuffixSteps, measProb]
  hExtEnd := by simp [hybridRecord, runHybrid, runHybridRange, runSuffixSteps, measProb]
  ffpChain :=
    { init := 0
      init_norm_le := by simp
      preStep := fun _ => LinearMap.id
      R_X := fun _ => LinearMap.id
      R_S := fun _ => LinearMap.id
      postFinal := LinearMap.id
      outProj := coordProj {true}
      failPre := fun _ => 0
      failPost := fun _ => 0
      outProj_isProj := coordProj_isProj _
      failPre_isProj := fun _ => ⟨by ext ψ x; simp, fun _ _ => by simp⟩
      failPost_isProj := fun _ => ⟨by ext ψ x; simp, fun _ _ => by simp⟩
      preStep_contr := fun _ => IsContraction.id
      R_X_contr := fun _ => IsContraction.id
      R_S_contr := fun _ => IsContraction.id
      postFinal_contr := IsContraction.id
      outProj_comm_failPost := fun _ _ => by simp
      postFinal_comm_failPost := fun _ _ => by simp
      preStep_comm_failPost := fun _ _ _ _ => by simp
      R_X_comm_failPost := fun _ _ _ _ => by simp
      failPost_R_X := fun _ _ => by simp
      failPost_R_S := fun _ _ => by simp
      round_agree := fun _ _ => by simp }
  ffpInit := fun _ => 0
  ffpInit_norm := fun _ => by simp
  ffpPreStep := fun _ _ => LinearMap.id
  ffpPreStep_contr := fun _ _ => IsContraction.id
  ffpRS := fun _ _ => LinearMap.id
  ffpRS_contr := fun _ _ => IsContraction.id
  ffpLastState := fun _ => 0
  ffpLastState_norm := fun _ => by simp
  ffpReadCand := fun _ => none
  δStar := 0
  hδStar := le_rfl
  ffpLink :=
    { stop_round_eq := fun i => by
        fin_cases i
        change mFfpNgStopProbAt (canonicalMFfpNgGameOfCfg activeCfg).toGame _ _ ⟨0, by decide⟩ =
          measProb _ _
        unfold mFfpNgStopProbAt FinDist.expect
        have hzero : ∀ ps : (Fin 2 → activeTypes.Pk) ×
              (activeTypes.SecretVec × (Fin 2 → activeTypes.Seed)),
            ∀ ψ : QState Bool,
            mFfpNgCheckProj (canonicalMFfpNgGameOfCfg activeCfg).toGame
              (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
      stop_last_eq := by
        unfold mFfpNgStopProbAt FinDist.expect
        have hzero : ∀ ps : (Fin 2 → activeTypes.Pk) ×
              (activeTypes.SecretVec × (Fin 2 → activeTypes.Seed)),
            ∀ ψ : QState Bool,
            mFfpNgCheckProj (canonicalMFfpNgGameOfCfg activeCfg).toGame
              (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero] }
  δInd := 0
  hFfpInd := by
    unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
    have hzero : ∀ ps : (Fin 2 → activeTypes.Pk) ×
          (activeTypes.SecretVec × (Fin 2 → activeTypes.Seed)),
        ∀ ψ : QState Bool,
        mFfpNgCheckProj (canonicalMFfpNgGameOfCfg activeCfg).toGame
          (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
      ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
    rw [Fin.sum_univ_two]
    simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
  hFfpStart := by
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    simp [measProb]
  hFfpEnd := by
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    simp [RecordedHybridChain.simStateBeforeAux, measProb]

/-- Exact `εTable13` values of `activeLiveHop12Witness`: `0` for `b = false` and
`((2 ^ 32 - 1) ^ 2 / 2 ^ 64) * (1 / 2 ^ 24)` for `b = true`, with `εTable32 = 0` for both bits. -/
theorem activeLiveHop12Witness_table_gaps :
    (activeLiveHop12Witness false).εTable13 = 0 ∧
    (activeLiveHop12Witness true).εTable13 = ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 2 ^ 24) ∧
    (activeLiveHop12Witness false).εTable32 = 0 ∧
    (activeLiveHop12Witness true).εTable32 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `activeAdv`'s single-query branch state concentrates on `fun _ => activeQuery pv`. -/
private theorem active_branchStateAux_eq_zero_of_ne (pv : PublicView activeTypes 2)
    (tbl : LiveTables activeTypes 32)
    (O : Fin 1 → DecapQuery activeTypes → U12Outcome activeTypes.Note)
    (qs : Fin 1 → DecapQuery activeTypes) (hne : qs ≠ fun _ => activeQuery pv) :
    branchStateAux (activeAdv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs = 0 := by
  have hq : qs (Fin.last 0) ≠ activeQuery pv := fun h =>
    hne (funext fun i => by fin_cases i; exact h)
  have hproj : coordProj {s | (activeAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
      qs (Fin.last 0)}
      (branchStateAux (activeAdv.toInteractiveQAlg pv) tbl O 0 (by decide)
        (fun k => qs k.castSucc)) = 0 := by
    ext s
    rw [coordProj_apply, PiLp.zero_apply]
    change (if activeQuery pv = qs (Fin.last 0) then _ else 0) = 0
    exact ite_eq_right hq.symm
  change runBlockOp tbl [] _
    (coordProj {s | (activeAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
      qs (Fin.last 0)}
      (branchStateAux (activeAdv.toInteractiveQAlg pv) tbl O 0 (by decide)
        (fun k => qs k.castSucc))) = 0
  rw [hproj, map_zero]

/-- `transcriptHitProb` for `activeAdv` is bounded by the indicator of `P (activeQuery pv)`. -/
private theorem active_transcriptHitProb_le (pv : PublicView activeTypes 2)
    (tbl : LiveTables activeTypes 32)
    (O : Fin 1 → DecapQuery activeTypes → U12Outcome activeTypes.Note)
    (P : DecapQuery activeTypes → Prop) [DecidablePred P] :
    transcriptHitProb (activeAdv.toInteractiveQAlg pv) tbl O P ≤
      if P (activeQuery pv) then 1 else 0 := by
  unfold transcriptHitProb
  rw [Finset.sum_eq_single (fun _ => activeQuery pv)]
  · by_cases hp : P (activeQuery pv)
    · rw [ite_eq_left ⟨⟨0, by decide⟩, hp⟩, ite_eq_left hp]
      have hsum := sum_norm_sq_branchStateAux (activeAdv.toInteractiveQAlg pv) tbl O 1 (le_refl 1)
      let f : (Fin 1 → DecapQuery activeTypes) → ℝ := fun qs =>
        ‖branchStateAux (activeAdv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs‖ ^ 2
      let q0 : Fin 1 → DecapQuery activeTypes := fun _ => activeQuery pv
      exact (Finset.single_le_sum (f := f) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ q0)).trans_eq hsum
    · rw [ite_eq_right (by rintro ⟨_, h⟩; exact hp h), ite_eq_right hp]
  · intro qs _ hne
    rw [active_branchStateAux_eq_zero_of_ne pv tbl O qs hne, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- AEAD INT-CTXT advantage of `(activeLiveHop12Witness b).intCtxtAdv` is at most `1 / 16`. -/
theorem active_live_intCtxt_le (b : Bool) :
    (aeadIntCtxtAdvantage activeCfg.alg (activeCfg.challengePt b)
      (activeLiveHop12Witness b).intCtxtAdv).toReal ≤ (1 : ℝ) / 16 := by
  let _ : Fintype activeTypes.AeadKey := activeTypes.fintypeAeadKey
  let _ : Nonempty activeTypes.AeadKey := activeTypes.nonemptyAeadKey
  change (aeadIntCtxtAdvantage activeCfg.alg (activeCfg.challengePt b)
    (qromSampledIntCtxtAdversary activeCfg (honestCtxNoKDist activeCfg)
      (fun ctx j => ((ctx.withK 0#32).pubKeys activeCfg j).2)
      (fun ctx => (ctx.withK 0#32).challengeCt activeCfg)
      (fun ctx => (ctx.withK 0#32).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
      (fun _ _ => .botStage1) activeAdv)).toReal ≤ 1 / 16
  rw [qromSampledIntCtxtAdversary_win_prob_eq]
  have hctx : ∀ ctx : HonestCtxNoK activeTypes 32,
      ((∑ kStar : activeTypes.AeadKey,
        let qStar : DecapQuery activeTypes :=
          ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
            (ctx.withK 0#32).challengeCt activeCfg⟩
        let pv : PublicView activeTypes 2 :=
          ⟨activeCfg.diversifiers, fun j => ((ctx.withK 0#32).pubKeys activeCfg j).2,
            activeCfg.ivkC, qStar⟩
        transcriptHitProb (activeAdv.toInteractiveQAlg pv)
          ((ctx.withK 0#32).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => guardSameEpkOracle qStar (fun _ => .botStage1))
          (fun q => isSameEpkForgery qStar q ∧ (activeCfg.alg.aeadDecrypt kStar q.aeadCt).isSome)) /
        (@Fintype.card activeTypes.AeadKey activeTypes.fintypeAeadKey : ℝ)) ≤ 1 / 16 :=
    fun ctx => by
    have hpt : ∀ kStar : activeTypes.AeadKey,
        (let qStar : DecapQuery activeTypes :=
          ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
            (ctx.withK 0#32).challengeCt activeCfg⟩
         let pv : PublicView activeTypes 2 :=
           ⟨activeCfg.diversifiers, fun j => ((ctx.withK 0#32).pubKeys activeCfg j).2,
             activeCfg.ivkC, qStar⟩
         transcriptHitProb (activeAdv.toInteractiveQAlg pv)
           ((ctx.withK 0#32).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
           (fun _ => guardSameEpkOracle qStar (fun _ => .botStage1))
           (fun q => isSameEpkForgery qStar q ∧
             (activeCfg.alg.aeadDecrypt kStar q.aeadCt).isSome)) ≤
        if (kStar.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0 := fun kStar => by
      refine (active_transcriptHitProb_le _ _ _ _).trans ?_
      by_cases hk : (kStar.extractLsb' 0 16).toNat < 2 ^ 12
      · rw [ite_eq_left hk]; split_ifs <;> norm_num
      · rw [ite_eq_right hk]
        have hnone : ¬ (activeCfg.alg.aeadDecrypt kStar
            (activeTweak (activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b)))).isSome := by
          dsimp only [activeCfg, activeAlg, activeTweak]
          rw [ite_eq_right (fun h => hk (h.2.resolve_left (by decide)))]
          simp
        simp [activeQuery, hnone]
    have hpos : (0 : ℝ) < Fintype.card (BitVec 32) := Nat.cast_pos.mpr Fintype.card_pos
    calc _ ≤ (∑ kStar : BitVec 32,
          if (kStar.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) /
          (Fintype.card (BitVec 32) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun kStar _ => hpt kStar) hpos.le
      _ = 1 / 16 := by
          rw [Finset.sum_boole, live_card_bv32_low16_lt_pow12, live_card_bv32]; norm_num
  have hP1 : ∑' ctx : HonestCtxNoK activeTypes 32,
      (honestCtxNoKDist activeCfg ctx).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun ctx => ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.coe_le_one _ ctx), (honestCtxNoKDist activeCfg).tsum_coe, ENNReal.toReal_one]
  have hsumm : Summable fun ctx : HonestCtxNoK activeTypes 32 =>
      (honestCtxNoKDist activeCfg ctx).toReal *
      ((∑ kStar : activeTypes.AeadKey,
        let qStar : DecapQuery activeTypes :=
          ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b),
            (ctx.withK 0#32).challengeCt activeCfg⟩
        let pv : PublicView activeTypes 2 :=
          ⟨activeCfg.diversifiers, fun j => ((ctx.withK 0#32).pubKeys activeCfg j).2,
            activeCfg.ivkC, qStar⟩
        transcriptHitProb (activeAdv.toInteractiveQAlg pv)
          ((ctx.withK 0#32).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => guardSameEpkOracle qStar (fun _ => .botStage1))
          (fun q => isSameEpkForgery qStar q ∧ (activeCfg.alg.aeadDecrypt kStar q.aeadCt).isSome)) /
        (@Fintype.card activeTypes.AeadKey activeTypes.fintypeAeadKey : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity) (Nat.cast_nonneg _)))
      (fun ctx => mul_le_mul_of_nonneg_left (hctx ctx) ENNReal.toReal_nonneg)
      ((ENNReal.summable_toReal (by
        rw [(honestCtxNoKDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)
  exact (hsumm.tsum_le_tsum (fun ctx => mul_le_mul_of_nonneg_left (hctx ctx) ENNReal.toReal_nonneg)
    ((ENNReal.summable_toReal (by
      rw [(honestCtxNoKDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)).trans_eq
    (by rw [tsum_mul_right, hP1, one_mul])

/-- `honestCtCollProb` for `activeAdv` is at most `1 / 2 ^ 32`. -/
theorem active_live_ctColl_le (b : Bool) :
    honestCtCollProb activeCfg activeAdv activeMsgEnum b ≤ (1 : ℝ) / 2 ^ 32 := by
  unfold honestCtCollProb honestFullAvg honestSampleAvg avgCtPkFo
  have hrow : ∀ smp : HonestSample activeTypes 32,
      (∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
        ∑ hFO : LiveFoTbl activeTypes 32,
        transcriptHitProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
          (smp.honestGame1Tables activeCfg hCt hPk hFO)
          (fun _ => liveSimOracleFull activeCfg (fun j => (smp.pubKeys activeCfg j).2)
            (smp.challengeCt activeCfg) smp.hDiv hCt smp.hSs smp.hFb hPk hFO
            (smp.programHKdf activeCfg) activeMsgEnum)
          (fun q => (q.ctX ≠ smp.challengeCt activeCfg ∧
              hCt q.ctX = hCt (smp.challengeCt activeCfg)) ∨
            activeCfg.alg.pkeEncrypt
              (activeCfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey activeCfg hPk)))
              (smp.challengePk activeCfg) smp.mStar = q.ctX)) /
      ((Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
        ((Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) *
          (Fintype.card (LiveFoTbl activeTypes 32) : ℝ))) ≤ (1 : ℝ) / 2 ^ 32 := fun smp => by
    have hfo_le : ∀ (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32),
        (∑ hFO : LiveFoTbl activeTypes 32,
          transcriptHitProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
            (smp.honestGame1Tables activeCfg hCt hPk hFO)
            (fun _ => liveSimOracleFull activeCfg (fun j => (smp.pubKeys activeCfg j).2)
              (smp.challengeCt activeCfg) smp.hDiv hCt smp.hSs smp.hFb hPk hFO
              (smp.programHKdf activeCfg) activeMsgEnum)
            (fun q => (q.ctX ≠ smp.challengeCt activeCfg ∧
                hCt q.ctX = hCt (smp.challengeCt activeCfg)) ∨
              activeCfg.alg.pkeEncrypt
                (activeCfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey activeCfg hPk)))
                (smp.challengePk activeCfg) smp.mStar = q.ctX)) /
        (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) ≤ (1 : ℝ) / 2 ^ 32 := fun hCt hPk => by
      have hpos : (0 : ℝ) < Fintype.card (LiveFoTbl activeTypes 32) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hpt : ∀ hFO : LiveFoTbl activeTypes 32,
          transcriptHitProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
            (smp.honestGame1Tables activeCfg hCt hPk hFO)
            (fun _ => liveSimOracleFull activeCfg (fun j => (smp.pubKeys activeCfg j).2)
              (smp.challengeCt activeCfg) smp.hDiv hCt smp.hSs smp.hFb hPk hFO
              (smp.programHKdf activeCfg) activeMsgEnum)
            (fun q => (q.ctX ≠ smp.challengeCt activeCfg ∧
                hCt q.ctX = hCt (smp.challengeCt activeCfg)) ∨
              activeCfg.alg.pkeEncrypt
                (activeCfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey activeCfg hPk)))
                (smp.challengePk activeCfg) smp.mStar = q.ctX) ≤
          if hFO (smp.challengeFoKey activeCfg hPk) = smp.rStarBits then (1 : ℝ) else 0 :=
        fun hFO => (active_transcriptHitProb_le _ _ _ _).trans <| by
          have hct_eq : (activeQuery (honestView activeCfg smp b)).ctX =
              smp.challengeCt activeCfg := rfl
          have hiff :
              ((activeQuery (honestView activeCfg smp b)).ctX ≠ smp.challengeCt activeCfg ∧
                hCt (activeQuery (honestView activeCfg smp b)).ctX =
                  hCt (smp.challengeCt activeCfg)) ∨
              activeCfg.alg.pkeEncrypt
                (activeCfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey activeCfg hPk)))
                (smp.challengePk activeCfg) smp.mStar =
                (activeQuery (honestView activeCfg smp b)).ctX ↔
              hFO (smp.challengeFoKey activeCfg hPk) = smp.rStarBits := by
            rw [hct_eq]
            simp only [ne_eq, not_true_eq_false, false_and, false_or]
            constructor
            · exact fun h => live_activeAlg_pkeEncrypt_inj_r smp.secretVec (smp.rhoOf 0#2)
                smp.mStar _ _ h
            · intro h; rw [h]; rfl
          by_cases h : hFO (smp.challengeFoKey activeCfg hPk) = smp.rStarBits
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      calc _ ≤ (∑ hFO : LiveFoTbl activeTypes 32,
            if hFO (smp.challengeFoKey activeCfg hPk) = smp.rStarBits then (1 : ℝ) else 0) /
            (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun hFO _ => hpt hFO) hpos.le
        _ = (1 : ℝ) / 2 ^ 32 := by
            rw [avg_comp_regular_eq
              (eval_at_isRegularMap (β := BitVec 32) (smp.challengeFoKey activeCfg hPk))
              (fun v : BitVec 32 => if v = smp.rStarBits then (1 : ℝ) else 0)]
            rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), live_card_bv32]
            norm_num
    have hct_pos : (0 : ℝ) < Fintype.card (activeTypes.Ct → BitVec 32) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hpk_pos : (0 : ℝ) < Fintype.card (activeTypes.Pk → BitVec 32) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hfo_pos : (0 : ℝ) < Fintype.card (LiveFoTbl activeTypes 32) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum_fo : ∀ hCt hPk,
        (∑ hFO : LiveFoTbl activeTypes 32,
          transcriptHitProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
            (smp.honestGame1Tables activeCfg hCt hPk hFO)
            (fun _ => liveSimOracleFull activeCfg (fun j => (smp.pubKeys activeCfg j).2)
              (smp.challengeCt activeCfg) smp.hDiv hCt smp.hSs smp.hFb hPk hFO
              (smp.programHKdf activeCfg) activeMsgEnum)
            (fun q => (q.ctX ≠ smp.challengeCt activeCfg ∧
                hCt q.ctX = hCt (smp.challengeCt activeCfg)) ∨
              activeCfg.alg.pkeEncrypt
                (activeCfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey activeCfg hPk)))
                (smp.challengePk activeCfg) smp.mStar = q.ctX)) ≤
        (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) * ((1 : ℝ) / 2 ^ 32) := fun hCt hPk => by
      have h := hfo_le hCt hPk
      rw [div_le_iff₀ hfo_pos] at h
      linarith
    calc _ ≤ (∑ _hCt : activeTypes.Ct → BitVec 32, ∑ _hPk : activeTypes.Pk → BitVec 32,
            (Fintype.card (LiveFoTbl activeTypes 32) : ℝ) * ((1 : ℝ) / 2 ^ 32)) /
          ((Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
            ((Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) *
              (Fintype.card (LiveFoTbl activeTypes 32) : ℝ))) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ => hsum_fo hCt hPk)
            (by positivity)
      _ = (1 : ℝ) / 2 ^ 32 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hct_pos.ne', hpk_pos.ne', hfo_pos.ne']
  have hP1 : ∑' smp : HonestSample activeTypes 32,
      (honestSampleDist activeCfg smp).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun smp => ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.coe_le_one _ smp), (honestSampleDist activeCfg).tsum_coe, ENNReal.toReal_one]
  have hsumm : Summable fun smp : HonestSample activeTypes 32 =>
      (honestSampleDist activeCfg smp).toReal *
      ((∑ hCt : activeTypes.Ct → BitVec 32, ∑ hPk : activeTypes.Pk → BitVec 32,
        ∑ hFO : LiveFoTbl activeTypes 32,
        transcriptHitProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp b))
          (smp.honestGame1Tables activeCfg hCt hPk hFO)
          (fun _ => liveSimOracleFull activeCfg (fun j => (smp.pubKeys activeCfg j).2)
            (smp.challengeCt activeCfg) smp.hDiv hCt smp.hSs smp.hFb hPk hFO
            (smp.programHKdf activeCfg) activeMsgEnum)
          (fun q => (q.ctX ≠ smp.challengeCt activeCfg ∧
              hCt q.ctX = hCt (smp.challengeCt activeCfg)) ∨
            activeCfg.alg.pkeEncrypt
              (activeCfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey activeCfg hPk)))
              (smp.challengePk activeCfg) smp.mStar = q.ctX)) /
      ((Fintype.card (activeTypes.Ct → BitVec 32) : ℝ) *
        (Fintype.card (activeTypes.Pk → BitVec 32) : ℝ) *
        (Fintype.card (LiveFoTbl activeTypes 32) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> positivity) (by positivity)))
      (fun smp => mul_le_mul_of_nonneg_left (by rw [mul_assoc]; exact hrow smp)
        ENNReal.toReal_nonneg)
      ((ENNReal.summable_toReal (by
        rw [(honestSampleDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)
  exact (hsumm.tsum_le_tsum
    (fun smp => mul_le_mul_of_nonneg_left (by rw [mul_assoc]; exact hrow smp)
      ENNReal.toReal_nonneg)
    ((ENNReal.summable_toReal (by
      rw [(honestSampleDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)).trans_eq
    (by rw [tsum_mul_right, hP1, one_mul])

/-- First and second routed target steps (`H_ss`, then `H_FO`) of `projectToTwoOracles` for
`activeAdv`, proved generically over `pv`, `H_rest`, and `x₁₀` so `whnf` never unfolds
`activeBridge` or `mkLiveTables`. -/
private theorem active_ow_steps_eq (pv : PublicView activeTypes 2)
    (O_dec : Fin 1 → DecapQuery activeTypes → U12Outcome activeTypes.Note)
    (H_rest : OtherTables2 XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO .H_ss)
    (x₁₀ : xiphosQDom activeTypes .H_FO) :
    let S_ow := TwoOracleState (xiphosQDom activeTypes) (fun _ => 32) Unit
      (DecapQuery activeTypes) 1 32 XiphosOracleId.H_FO XiphosOracleId.H_ss
    let rSS := routeOracleTo (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
      (W := Unit) (Q := DecapQuery activeTypes) (qD := 1)
      XiphosOracleId.H_FO XiphosOracleId.H_ss XiphosOracleId.H_ss rfl x₁₀ Sum.inr
    let rFO := routeOracleTo (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
      (W := Unit) (Q := DecapQuery activeTypes) (qD := 1)
      XiphosOracleId.H_FO XiphosOracleId.H_ss XiphosOracleId.H_FO rfl x₁₀ Sum.inl
    let uDiv : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
      (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
        XiphosOracleId.H_div (H_rest ⟨.H_div, by decide, by decide⟩)))
    let uCt : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
      (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
        XiphosOracleId.H_ct (H_rest ⟨.H_ct, by decide, by decide⟩)))
    let uFb : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
      (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
        XiphosOracleId.H_fb (H_rest ⟨.H_fb, by decide, by decide⟩)))
    let uPk : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
      (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
        XiphosOracleId.H_pk (H_rest ⟨.H_pk, by decide, by decide⟩)))
    let P := projectToTwoOracles (activeAdv.toInteractiveQAlg pv)
      (by decide : XiphosOracleId.H_FO ≠ .H_ss) rfl rfl x₁₀ H_rest O_dec
    (∀ h0 : 0 < totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_FO +
        totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_ss + 1,
      P.step ⟨0, h0⟩ = rSS.comp (uCt.comp uDiv)) ∧
    (∀ h1 : 1 < totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_FO +
        totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_ss + 1,
      P.step ⟨1, h1⟩ = rFO.comp (uPk.comp (uFb.comp rSS))) := by
  intro S_ow rSS rFO uDiv uCt uFb uPk P
  have hlid : (liftRight2 (LinearMap.id :
      QState (PurifiedReg (xiphosQDom activeTypes) (fun _ => 32) Unit
        (DecapQuery activeTypes) 1) →ₗ[ℂ] _)) = (LinearMap.id : QState S_ow →ₗ[ℂ] _) := by
    ext ψ t; rfl
  have hcb : ∀ (r : Fin 2) (k : Fin (((activeAdv.toInteractiveQAlg pv).sched r).length + 1)),
      ctrlBlockUnitary (activeAdv.toInteractiveQAlg pv) O_dec r k = LinearMap.id := fun r k => by
    unfold ctrlBlockUnitary
    ext ψ t
    rw [ctrlFiberOp_apply, LinearMap.id_apply]
    cases readPrefix? (Nat.le_of_lt_succ r.isLt) t.2 <;>
      simp [activeAdv, InteractiveXiphosQAdv.toInteractiveQAlg, LinearMap.id_apply]
  let R := twoOracleRouter (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
    (W := Unit) (Q := DecapQuery activeTypes) (qD := 1)
    (by decide : XiphosOracleId.H_FO ≠ .H_ss) rfl rfl x₁₀ H_rest
    (fun _ => 0#32) (fun _ => 0#32)
  have hs_div : R.stepOf .H_div = [.fixedU uDiv] := by simp [R, twoOracleRouter, uDiv]
  have hs_ct : R.stepOf .H_ct = [.fixedU uCt] := by simp [R, twoOracleRouter, uCt]
  have hs_ss : R.stepOf .H_ss = [.fixedU rSS, .targetOracle, .fixedU rSS] := by
    simp [R, twoOracleRouter, rSS]
  have hs_fb : R.stepOf .H_fb = [.fixedU uFb] := by simp [R, twoOracleRouter, uFb]
  have hs_pk : R.stepOf .H_pk = [.fixedU uPk] := by simp [R, twoOracleRouter, uPk]
  have hs_fo : R.stepOf .H_FO = [.fixedU rFO, .targetOracle, .fixedU rFO] := by
    simp [R, twoOracleRouter, rFO]
  have hRlift : R.lift LinearMap.id = LinearMap.id := hlid
  have hlist : compileRoutedAux (activeAdv.toInteractiveQAlg pv) O_dec R 1 (le_refl 1) =
      [.fixedU LinearMap.id, .fixedU uDiv, .fixedU LinearMap.id, .fixedU uCt,
       .fixedU LinearMap.id, .fixedU rSS, .targetOracle, .fixedU rSS,
       .fixedU LinearMap.id, .fixedU uFb, .fixedU LinearMap.id, .fixedU uPk,
       .fixedU LinearMap.id, .fixedU rFO, .targetOracle, .fixedU rFO] ++
      ([.fixedU LinearMap.id] ++ R.stepOf .H_KDF ++ [.fixedU LinearMap.id,
        .fixedU (R.lift (recordQueryUnitary
          ((activeAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩) ⟨0, by decide⟩)),
        .fixedU LinearMap.id]) := by
    have hblk1 : compileBlockRouted (activeAdv.toInteractiveQAlg pv) O_dec R ⟨1, by decide⟩ =
        [.fixedU LinearMap.id] := by
      unfold compileBlockRouted
      have haux1 : ∀ (n : ℕ)
          (hn : n ≤ ((activeAdv.toInteractiveQAlg pv).sched ⟨1, by decide⟩).length),
          n = 0 →
            compileBlockRoutedAux (activeAdv.toInteractiveQAlg pv) O_dec R ⟨1, by decide⟩ n hn =
              [.fixedU LinearMap.id] := by
        rintro _ hn rfl
        simp only [compileBlockRoutedAux, hcb, hRlift]
      exact haux1 _ (le_refl _) rfl
    have hblk0 : compileBlockRouted (activeAdv.toInteractiveQAlg pv) O_dec R ⟨0, by decide⟩ =
        [.fixedU LinearMap.id, .fixedU uDiv, .fixedU LinearMap.id, .fixedU uCt,
         .fixedU LinearMap.id, .fixedU rSS, .targetOracle, .fixedU rSS,
         .fixedU LinearMap.id, .fixedU uFb, .fixedU LinearMap.id, .fixedU uPk,
         .fixedU LinearMap.id, .fixedU rFO, .targetOracle, .fixedU rFO,
         .fixedU LinearMap.id] ++ R.stepOf .H_KDF ++ [.fixedU LinearMap.id] := by
      unfold compileBlockRouted
      have hlen : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length = 7 := rfl
      have haux : ∀ (n : ℕ)
          (hn : n ≤ ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length),
          n = 7 →
            compileBlockRoutedAux (activeAdv.toInteractiveQAlg pv) O_dec R ⟨0, by decide⟩ n hn =
              [.fixedU LinearMap.id, .fixedU uDiv, .fixedU LinearMap.id, .fixedU uCt,
               .fixedU LinearMap.id, .fixedU rSS, .targetOracle, .fixedU rSS,
               .fixedU LinearMap.id, .fixedU uFb, .fixedU LinearMap.id, .fixedU uPk,
               .fixedU LinearMap.id, .fixedU rFO, .targetOracle, .fixedU rFO,
               .fixedU LinearMap.id] ++ R.stepOf .H_KDF ++ [.fixedU LinearMap.id] := by
        rintro _ hn rfl
        have hidx : ∀ (k : ℕ)
            (hk : k < ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length),
            ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[k]'hk =
              match k with
              | 0 => .H_div | 1 => .H_ct | 2 => .H_ss | 3 => .H_fb
              | 4 => .H_pk | 5 => .H_FO | _ => .H_KDF := fun k hk => by
          have hk7 : k < 7 := hlen ▸ hk
          interval_cases k <;> rfl
        have e0 : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[0]'(by omega) = .H_div :=
          hidx 0 (by omega)
        have e1 : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[1]'(by omega) = .H_ct :=
          hidx 1 (by omega)
        have e2 : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[2]'(by omega) = .H_ss :=
          hidx 2 (by omega)
        have e3 : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[3]'(by omega) = .H_fb :=
          hidx 3 (by omega)
        have e4 : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[4]'(by omega) = .H_pk :=
          hidx 4 (by omega)
        have e5 : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[5]'(by omega) = .H_FO :=
          hidx 5 (by omega)
        have e6 : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[6]'(by omega) = .H_KDF :=
          hidx 6 (by omega)
        simp only [compileBlockRoutedAux, e0, e1, e2, e3, e4, e5, e6,
          hs_div, hs_ct, hs_ss, hs_fb, hs_pk, hs_fo, hcb, hRlift,
          List.cons_append, List.nil_append]
      exact haux _ (le_refl _) hlen
    rw [compileRoutedAux, compileRoutedAux, hblk0, hblk1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hfu_eq : ∀ (L₁ L₂ : List (FlatStep S_ow)) (hL : L₁ = L₂) (k : ℕ)
      (hk₁ : k < countTarget L₁ + 1) (hk₂ : k < countTarget L₂ + 1),
      foldUnitaries L₁ ⟨k, hk₁⟩ = foldUnitaries L₂ ⟨k, hk₂⟩ := fun _ _ hL _ _ _ => by
    subst hL; rfl
  let L_rhs : List (FlatStep S_ow) :=
    [.fixedU LinearMap.id, .fixedU uDiv, .fixedU LinearMap.id, .fixedU uCt,
     .fixedU LinearMap.id, .fixedU rSS, .targetOracle, .fixedU rSS,
     .fixedU LinearMap.id, .fixedU uFb, .fixedU LinearMap.id, .fixedU uPk,
     .fixedU LinearMap.id, .fixedU rFO, .targetOracle, .fixedU rFO] ++
    ([.fixedU LinearMap.id] ++ R.stepOf .H_KDF ++ [.fixedU LinearMap.id,
      .fixedU (R.lift (recordQueryUnitary
        ((activeAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩) ⟨0, by decide⟩)),
      .fixedU LinearMap.id])
  have hcast_eq : ∀ (k : Fin (totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_FO +
      totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_ss + 1))
      (hk₂ : k.val < countTarget L_rhs + 1),
      P.step k = foldUnitaries L_rhs ⟨k.val, hk₂⟩ := fun k hk₂ => by
    dsimp only [P, projectToTwoOracles]
    exact hfu_eq _ L_rhs hlist k.val _ hk₂
  constructor
  · intro h0
    rw [hcast_eq ⟨0, h0⟩ (Nat.zero_lt_succ _)]
    simp only [L_rhs, List.cons_append, List.nil_append, foldUnitaries, ↓reduceIte, ↓reduceDIte,
      LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_assoc]
  · intro h1
    have hlt1 : 1 < countTarget L_rhs + 1 := by
      dsimp only [L_rhs]; simp only [List.cons_append, List.nil_append, countTarget]; omega
    rw [hcast_eq ⟨1, h1⟩ hlt1]
    simp only [L_rhs, List.cons_append, List.nil_append, foldUnitaries,
      one_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.sub_self,
      LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_assoc]

/-- A 2-query `QAlg` whose first and second query registers are supported outside a predicate `S`
has zero `sumFindProbBitVec`. -/
private theorem twoStep_sumFindProbBitVec_zero {α : Type} [Fintype α] [DecidableEq α]
    {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
    (A : QAlg α (BitVec m) P 2) (H : α → BitVec m) (S : Set α) [DecidablePred (· ∈ S)]
    (h0 : ∀ t, A.step ⟨0, by decide⟩ A.initState t ≠ 0 → t.1 ∉ S)
    (h1 : ∀ t, A.step ⟨1, by decide⟩
      (bitVecXorOracle H (A.step ⟨0, by decide⟩ A.initState)) t ≠ 0 → t.1 ∉ S) :
    sumFindProbBitVec A H S = 0 := by
  have hproj_zero : ∀ ψ : QState (α × BitVec m × P),
      (∀ t, ψ t ≠ 0 → t.1 ∉ S) → queryProj S ψ = 0 := fun ψ hψ => by
    ext t
    change (if t.1 ∈ S then ψ t else 0) = 0
    split_ifs with ht
    · by_contra hne; exact hψ t hne ht
    · rfl
  unfold sumFindProbBitVec sumFindProbWith
  refine Finset.sum_eq_zero fun k _ => ?_
  fin_cases k
  · have hq0 : queryProj S (stateBeforeQueryWith A (bitVecXorOracle H) ⟨0, by decide⟩) = 0 :=
      hproj_zero _ h0
    change ‖queryProj S (stateBeforeQueryWith A (bitVecXorOracle H) ⟨0, by decide⟩)‖ ^ 2 = 0
    rw [hq0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  · have hq1 : queryProj S (stateBeforeQueryWith A (bitVecXorOracle H) ⟨1, by decide⟩) = 0 :=
      hproj_zero _ h1
    change ‖queryProj S (stateBeforeQueryWith A (bitVecXorOracle H) ⟨1, by decide⟩)‖ ^ 2 = 0
    rw [hq1, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]

/-- A `QAlg` cast along `hq : q = 2` has zero `sumFindProbBitVec` when its two routed query
states are supported outside `S`. -/
private theorem sumFindProbBitVec_zero_of_eq_two {α : Type} [Fintype α] [DecidableEq α]
    {P : Type} [Fintype P] [DecidableEq P] {m q : ℕ}
    (hq : q = 2) (A : QAlg α (BitVec m) P q) (H : α → BitVec m) (S : Set α)
    [DecidablePred (· ∈ S)]
    (h0 : ∀ t, A.step ⟨0, by omega⟩ A.initState t ≠ 0 → t.1 ∉ S)
    (h1 : ∀ t, A.step ⟨1, by omega⟩
      (bitVecXorOracle H (A.step ⟨0, by omega⟩ A.initState)) t ≠ 0 → t.1 ∉ S) :
    sumFindProbBitVec A H S = 0 := by
  subst hq
  exact twoStep_sumFindProbBitVec_zero A H S h0 h1

/-- Support propagation helper for `activeAdv`'s second target query: if `ψ` is supported on
query register `Sum.inr (0#32, 0#32)` with `.H_ss` and `.H_FO` registers at `(0#32, 0#32)`, then
after applying the target oracle, unrouting `.H_ss`, applying `.H_fb` and `.H_pk`, and routing
`.H_FO`, the resulting state is supported on `Sum.inl (0#32, 0#32)`. -/
private theorem active_step1_supp_prop
    (H_rest : OtherTables2 XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO .H_ss)
    (x₁₀ : activeTypes.Msg × activeTypes.PkHash)
    (hFO : activeTypes.Msg × activeTypes.PkHash → BitVec 32)
    (hSs : activeTypes.Msg × activeTypes.CtHash → BitVec 32)
    (ψ : QState (TwoOracleState (xiphosQDom activeTypes) (fun _ => 32) Unit
      (DecapQuery activeTypes) 1 32 .H_FO .H_ss))
    (hψ : ∀ s, ψ s ≠ 0 →
      s.1 = Sum.inr (0#32, 0#32) ∧
      (s.2.2.1.1 .H_ss).1 = (0#32, 0#32) ∧
      (s.2.2.1.1 .H_FO).1 = (0#32, 0#32)) :
    ∀ t,
      routeOracleTo (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
        (W := Unit) (Q := DecapQuery activeTypes) (qD := 1)
        .H_FO .H_ss .H_FO rfl x₁₀ Sum.inl
        (liftRight2 (liftLeft (multiXorOracle (dom := xiphosQDom activeTypes)
          (outBits := fun _ => 32) .H_pk (H_rest ⟨.H_pk, by decide, by decide⟩)))
          (liftRight2 (liftLeft (multiXorOracle (dom := xiphosQDom activeTypes)
            (outBits := fun _ => 32) .H_fb (H_rest ⟨.H_fb, by decide, by decide⟩)))
            (routeOracleTo (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
              (W := Unit) (Q := DecapQuery activeTypes) (qD := 1)
              .H_FO .H_ss .H_ss rfl x₁₀ Sum.inr
              (bitVecXorOracle (Sum.elim hFO hSs) ψ)))) t ≠ 0 →
      t.1 = Sum.inl (0#32, 0#32) := by
  intro ⟨a, y, ⟨reg, w⟩, rc⟩ ht
  change ψ _ ≠ 0 at ht
  have hp := hψ _ ht
  have hfo_eq : (reg .H_FO).1 = (0#32, 0#32) := by
    simpa only [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_ss),
      Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_fb),
      Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_pk),
      Function.update_self] using hp.2.2
  have hss_eq : (reg .H_ss).1 = (0#32, 0#32) := by
    simpa only [Function.update_self,
      Function.update_of_ne (by decide : XiphosOracleId.H_ss ≠ .H_fb),
      Function.update_of_ne (by decide : XiphosOracleId.H_ss ≠ .H_pk),
      Function.update_of_ne (by decide : XiphosOracleId.H_ss ≠ .H_FO)] using hp.2.1
  have hsw : swapVal (Sum.inl x₁₀) (Sum.inr (reg .H_ss).1)
      (swapVal (Sum.inl x₁₀) (Sum.inl (reg .H_FO).1) a) = Sum.inr (0#32, 0#32) := by
    simpa only [Function.update_self,
      Function.update_of_ne (by decide : XiphosOracleId.H_ss ≠ .H_fb),
      Function.update_of_ne (by decide : XiphosOracleId.H_ss ≠ .H_pk),
      Function.update_of_ne (by decide : XiphosOracleId.H_ss ≠ .H_FO)] using hp.1
  rw [hss_eq] at hsw
  have h1 := congrArg (swapVal (Sum.inl x₁₀) (Sum.inr (0#32, 0#32))) hsw
  rw [swapVal_involutive, swapVal_right, hfo_eq] at h1
  have h2 := congrArg (swapVal (Sum.inl x₁₀) (Sum.inl (0#32, 0#32))) h1
  rw [swapVal_involutive, swapVal_left] at h2
  exact h2

/-- Support invariant for `activeAdv`: on any instance with `mStar ≠ 0#32`, the projected
two-oracle algorithm `projectToTwoOracles (activeAdv.toInteractiveQAlg pv)` never queries
`.H_FO` or `.H_ss` at message `mStar`. -/
private theorem active_twoOracle_sumFindProb_zero (pv : PublicView activeTypes 2)
    (O_dec : Fin 1 → DecapQuery activeTypes → U12Outcome activeTypes.Note)
    (H_rest : OtherTables2 XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO .H_ss)
    (x₁₀ : activeTypes.Msg × activeTypes.PkHash)
    (hFO : activeTypes.Msg × activeTypes.PkHash → BitVec 32)
    (hSs : activeTypes.Msg × activeTypes.CtHash → BitVec 32)
    (mStar : activeTypes.Msg) (hm : mStar ≠ 0#32) :
    sumFindProbBitVec (projectToTwoOracles (activeAdv.toInteractiveQAlg pv)
      (by decide : XiphosOracleId.H_FO ≠ .H_ss) rfl rfl x₁₀ H_rest O_dec)
      (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar} = 0 := by
  let _ : Fintype activeTypes.Seed := activeTypes.fintypeSeed
  let _ : Nonempty activeTypes.Seed := activeTypes.nonemptySeed
  let _ : Fintype activeTypes.Msg := activeTypes.fintypeMsg
  let _ : Nonempty activeTypes.Msg := activeTypes.nonemptyMsg
  let _ : Fintype activeTypes.PkHash := activeTypes.fintypePkHash
  let _ : Nonempty activeTypes.PkHash := activeTypes.nonemptyPkHash
  let _ : Fintype activeTypes.CtHash := activeTypes.fintypeCtHash
  let _ : Fintype activeTypes.SharedSecret := activeTypes.fintypeSharedSecret
  let _ : DecidableEq activeTypes.Msg := activeTypes.decEqMsg
  let S_ow := TwoOracleState (xiphosQDom activeTypes) (fun _ => 32) Unit
    (DecapQuery activeTypes) 1 32 XiphosOracleId.H_FO XiphosOracleId.H_ss
  let rSS : QState S_ow →ₗ[ℂ] QState S_ow := routeOracleTo
    (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
    (W := Unit) (Q := DecapQuery activeTypes) (qD := 1)
    XiphosOracleId.H_FO XiphosOracleId.H_ss XiphosOracleId.H_ss rfl x₁₀ Sum.inr
  let rFO : QState S_ow →ₗ[ℂ] QState S_ow := routeOracleTo
    (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
    (W := Unit) (Q := DecapQuery activeTypes) (qD := 1)
    XiphosOracleId.H_FO XiphosOracleId.H_ss XiphosOracleId.H_FO rfl x₁₀ Sum.inl
  let uDiv : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
    (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
      XiphosOracleId.H_div (H_rest ⟨.H_div, by decide, by decide⟩)))
  let uCt : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
    (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
      XiphosOracleId.H_ct (H_rest ⟨.H_ct, by decide, by decide⟩)))
  let uFb : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
    (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
      XiphosOracleId.H_fb (H_rest ⟨.H_fb, by decide, by decide⟩)))
  let uPk : QState S_ow →ₗ[ℂ] QState S_ow := liftRight2 (liftLeft
    (multiXorOracle (dom := xiphosQDom activeTypes) (outBits := fun _ => 32)
      XiphosOracleId.H_pk (H_rest ⟨.H_pk, by decide, by decide⟩)))
  let P := projectToTwoOracles (activeAdv.toInteractiveQAlg pv)
    (by decide : XiphosOracleId.H_FO ≠ .H_ss) rfl rfl x₁₀ H_rest O_dec
  obtain ⟨hstep0', hstep1'⟩ := active_ow_steps_eq pv O_dec H_rest x₁₀
  have hq : totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_FO +
      totalQueryCount (activeAdv.toInteractiveQAlg pv).sched .H_ss = 2 := by
    change activeAdv.qRO .H_FO + activeAdv.qRO .H_ss = 2
    rw [activeAdv_qRO_eq_one .H_FO, activeAdv_qRO_eq_one .H_ss]
  have hstep0 : P.step ⟨0, by omega⟩ = rSS.comp (uCt.comp uDiv) := hstep0' (by omega)
  have hstep1 : P.step ⟨1, by omega⟩ = rFO.comp (uPk.comp (uFb.comp rSS)) := hstep1' (by omega)
  have hinit : ∀ t, P.initState t ≠ 0 →
      t.1 = Sum.inl x₁₀ ∧ t.2.1 = 0#32 ∧
      (t.2.2.1.1 .H_ss).1 = (0#32, 0#32) ∧ (t.2.2.1.1 .H_FO).1 = (0#32, 0#32) := by
    intro ⟨a, y, ⟨reg, w⟩, rc⟩ ht
    simp only [P, projectToTwoOracles, ancillaEmbed, purifiedInit,
      LinearMap.coe_mk, AddHom.coe_mk, activeAdv, InteractiveXiphosQAdv.toInteractiveQAlg,
      QState.basis, PiLp.single_apply, WithLp.ofLp_toLp] at ht
    split_ifs at ht with h1 h2 h3
    · have hr1 := h1.1; have hr2 := h1.2
      have hreg : reg = activeZeroReg.1 := congrArg Prod.fst h3
      subst hr1 hr2 hreg
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl ht
    · exact absurd rfl ht
    · exact absurd rfl ht
  have hsupp_lift : ∀ (j : XiphosOracleId) (H : xiphosQDom activeTypes j → BitVec 32)
      (ψ : QState S_ow),
      (∀ t, ψ t ≠ 0 →
        t.1 = Sum.inl x₁₀ ∧ t.2.1 = 0#32 ∧
        (t.2.2.1.1 .H_ss).1 = (0#32, 0#32) ∧ (t.2.2.1.1 .H_FO).1 = (0#32, 0#32)) →
      ∀ t, liftRight2 (liftLeft (multiXorOracle j H)) ψ t ≠ 0 →
        t.1 = Sum.inl x₁₀ ∧ t.2.1 = 0#32 ∧
        (t.2.2.1.1 .H_ss).1 = (0#32, 0#32) ∧ (t.2.2.1.1 .H_FO).1 = (0#32, 0#32) := by
    intro j H ψ hψ ⟨a, y, ⟨reg, w⟩, rc⟩ ht
    have hp := hψ (a, y,
      (Function.update reg j ((reg j).1, (reg j).2 ^^^ H (reg j).1), w), rc) ht
    refine ⟨hp.1, hp.2.1, ?_, ?_⟩
    · by_cases h : j = .H_ss
      · subst h; simpa using hp.2.2.1
      · simpa [Function.update_of_ne (Ne.symm h)] using hp.2.2.1
    · by_cases h : j = .H_FO
      · subst h; simpa using hp.2.2.2
      · simpa [Function.update_of_ne (Ne.symm h)] using hp.2.2.2
  have hst0_eq : ∀ t, (P.step ⟨0, by omega⟩ P.initState) t ≠ 0 →
      t.1 = Sum.inr (0#32, 0#32) ∧
      (t.2.2.1.1 .H_ss).1 = (0#32, 0#32) ∧
      (t.2.2.1.1 .H_FO).1 = (0#32, 0#32) := by
    intro t ht
    have hbef := hsupp_lift .H_ct (H_rest ⟨.H_ct, by decide, by decide⟩) _
      (hsupp_lift .H_div (H_rest ⟨.H_div, by decide, by decide⟩) P.initState hinit)
    rw [hstep0] at ht
    change rSS (uCt (uDiv P.initState)) t ≠ 0 at ht
    rcases t with ⟨a, y, ⟨reg, w⟩, rc⟩
    have hp := hbef (swapVal (Sum.inl x₁₀) (Sum.inr (reg .H_ss).1) a, (reg .H_ss).2,
      (Function.update reg .H_ss ((reg .H_ss).1, y), w), rc) ht
    have hss_eq : (reg .H_ss).1 = (0#32, 0#32) := by
      simpa only [Function.update_self] using hp.2.2.1
    have hfo_eq : (reg .H_FO).1 = (0#32, 0#32) := by
      simpa only [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_ss)] using
        hp.2.2.2
    have hinv := congrArg (swapVal (Sum.inl x₁₀) (Sum.inr (reg .H_ss).1)) hp.1
    rw [swapVal_involutive, swapVal_left, hss_eq] at hinv
    exact ⟨hinv, hss_eq, hfo_eq⟩
  have hst1_eq : ∀ t, (P.step ⟨1, by omega⟩
      (bitVecXorOracle (Sum.elim hFO hSs) (P.step ⟨0, by omega⟩ P.initState))) t ≠ 0 →
      t.1 = Sum.inl (0#32, 0#32) := fun t ht => by
    rw [hstep1] at ht
    exact active_step1_supp_prop H_rest x₁₀ hFO hSs (P.step ⟨0, by omega⟩ P.initState)
      hst0_eq t ht
  exact sumFindProbBitVec_zero_of_eq_two hq P (Sum.elim hFO hSs)
    {q | Sum.elim Prod.fst Prod.fst q = mStar}
    (show ∀ t, (P.step ⟨0, by omega⟩ P.initState) t ≠ 0 →
        t.1 ∉ {q | Sum.elim Prod.fst Prod.fst q = mStar} from
      fun t ht hmem => hm (by rw [(hst0_eq t ht).1] at hmem; exact hmem.symm))
    (show ∀ t, (P.step ⟨1, by omega⟩
        (bitVecXorOracle (Sum.elim hFO hSs) (P.step ⟨0, by omega⟩ P.initState))) t ≠ 0 →
        t.1 ∉ {q | Sum.elim Prod.fst Prod.fst q = mStar} from
      fun t ht hmem => hm (by rw [hst1_eq t ht] at hmem; exact hmem.symm))

/-- `liveOwStepBound` for `activeAdv` is at most `4 / 2 ^ 32` (since `activeAdv` only queries
`.H_FO` and `.H_ss` at message `0#32`). -/
theorem active_live_owStep_le (b : Bool) :
    liveOwStepBound activeCfg activeBridge activeAdv activeMsgEnum b ≤ (4 : ℝ) / 2 ^ 32 := by
  let _ : Fintype activeTypes.Seed := activeTypes.fintypeSeed
  let _ : Nonempty activeTypes.Seed := activeTypes.nonemptySeed
  let _ : Fintype activeTypes.Msg := activeTypes.fintypeMsg
  let _ : Nonempty activeTypes.Msg := activeTypes.nonemptyMsg
  let _ : Fintype activeTypes.PkHash := activeTypes.fintypePkHash
  let _ : Nonempty activeTypes.PkHash := activeTypes.nonemptyPkHash
  let _ : Fintype activeTypes.CtHash := activeTypes.fintypeCtHash
  let _ : Fintype activeTypes.SharedSecret := activeTypes.fintypeSharedSecret
  let _ : DecidableEq activeTypes.Msg := activeTypes.decEqMsg
  let x₁₀ : activeTypes.Msg × activeTypes.PkHash :=
    (Classical.arbitrary activeTypes.Msg, Classical.arbitrary activeTypes.PkHash)
  have hsum_le : ∀ x : LiveOwSample activeTypes (BitVec 32) 2 32,
      (let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
       2 * Real.sqrt (((activeAdv.qRO .H_FO + activeAdv.qRO .H_ss : ℕ) : ℝ) *
         sumFindProbBitVec (liveOwProj activeCfg activeBridge.encodePk activeBridge.encodeCt
           activeAdv activeMsgEnum b inst
           (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
             (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)
           ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
         (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar})) ≤
      if x.2.1 = 0#32 then (4 : ℝ) else 0 := by
    rintro ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩
    dsimp only
    have hq : activeAdv.qRO .H_FO + activeAdv.qRO .H_ss = 2 := by
      rw [activeAdv_qRO_eq_one .H_FO, activeAdv_qRO_eq_one .H_ss]
    set Aow := liveOwProj activeCfg activeBridge.encodePk activeBridge.encodeCt
      activeAdv activeMsgEnum b inst
      (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
        (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)
      ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf
    by_cases hm : mStar = 0#32
    · rw [ite_eq_left hm]
      have hsf_le : sumFindProbBitVec Aow (Sum.elim hFO hSs)
          {q | Sum.elim Prod.fst Prod.fst q = mStar} ≤ 2 := by
        unfold sumFindProbBitVec sumFindProbWith
        have hle1 : ∀ k : Fin (activeAdv.qRO .H_FO + activeAdv.qRO .H_ss),
            ‖queryProj {q | Sum.elim Prod.fst Prod.fst q = mStar}
              (stateBeforeQueryBitVec Aow (Sum.elim hFO hSs) k.castSucc)‖ ^ 2 ≤ 1 := fun k => by
          have hn := norm_stateBeforeQueryBitVec Aow (Sum.elim hFO hSs) k.castSucc
          have hp := (queryProj_isProj
            {q : (activeTypes.Msg × activeTypes.PkHash) ⊕ (activeTypes.Msg × activeTypes.CtHash) |
              Sum.elim Prod.fst Prod.fst q = mStar}).norm_le
            (stateBeforeQueryBitVec Aow (Sum.elim hFO hSs) k.castSucc)
          rw [hn] at hp; nlinarith [norm_nonneg (queryProj
            {q | Sum.elim Prod.fst Prod.fst q = mStar}
            (stateBeforeQueryBitVec Aow (Sum.elim hFO hSs) k.castSucc))]
        calc _ ≤ ∑ _k : Fin (activeAdv.qRO .H_FO + activeAdv.qRO .H_ss), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => hle1 k
          _ = 2 := by simp [hq]
      have hsq : ((activeAdv.qRO .H_FO + activeAdv.qRO .H_ss : ℕ) : ℝ) *
          sumFindProbBitVec Aow (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar} ≤
          4 := by
        have hqR : ((activeAdv.qRO .H_FO + activeAdv.qRO .H_ss : ℕ) : ℝ) = 2 := by
          exact_mod_cast hq
        nlinarith [hsf_le, hqR]
      calc 2 * Real.sqrt _ ≤ 2 * Real.sqrt 4 :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by norm_num)
        _ = 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · rw [ite_eq_right hm]
      -- When `mStar ≠ 0#32`, both routed target queries of `activeAdv` carry message `0#32`.
      have hzero_sf : sumFindProbBitVec Aow (Sum.elim hFO hSs)
          {q | Sum.elim Prod.fst Prod.fst q = mStar} = 0 := by
        let pk := fun j => activeBridge.encodePk (inst.1 j) (inst.2 j)
        let ctRaw := activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
          (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar
        let ctStar := activeBridge.encodeCt ctRaw
        let kdfProg : LiveKdfTbl activeTypes 32 :=
          programAt (activeCfg.alg.kaAgree activeCfg.ivkC activeCfg.epkStar, activeCfg.epkStar,
            activeCfg.codec.toSharedSecretEquiv ssStarBits) kStarBits hKdf
        let pv : PublicView activeTypes 2 :=
          ⟨activeCfg.diversifiers, pk, activeCfg.ivkC,
            ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt
              (activeCfg.codec.toAeadKeyEquiv kStarBits) (activeCfg.challengePt b), ctStar⟩⟩
        let H_rest := dropOracle2 (mkLiveTables hDiv hCt hSs hFb hPk hFO kdfProg)
          XiphosOracleId.H_FO XiphosOracleId.H_ss
        exact active_twoOracle_sumFindProb_zero pv
          (fun _ => liveSimOracleFull activeCfg pk ctStar hDiv hCt hSs hFb hPk hFO kdfProg
            activeMsgEnum)
          H_rest x₁₀ hFO hSs mStar hm
      rw [hzero_sf, mul_zero, Real.sqrt_zero, mul_zero]
  unfold liveOwStepBound
  have hsumm_lhs : Summable fun x => (liveOwDist activeCfg activeBridge x).toReal *
      (let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
       2 * Real.sqrt (((activeAdv.qRO .H_FO + activeAdv.qRO .H_ss : ℕ) : ℝ) *
         sumFindProbBitVec (liveOwProj activeCfg activeBridge.encodePk activeBridge.encodeCt
           activeAdv activeMsgEnum b inst
           (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
             (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)
           ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
         (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar})) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      (fun x => mul_le_mul_of_nonneg_left ((hsum_le x).trans (by split_ifs <;> norm_num))
        ENNReal.toReal_nonneg)
      ((ENNReal.summable_toReal (by
        rw [(liveOwDist activeCfg activeBridge).tsum_coe]; exact ENNReal.one_ne_top)).mul_right 4)
  have hsumm_rhs : Summable fun x : LiveOwSample activeTypes (BitVec 32) 2 32 =>
      (liveOwDist activeCfg activeBridge x).toReal * (if x.2.1 = 0#32 then (4 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg)
      ((ENNReal.summable_toReal (by
        rw [(liveOwDist activeCfg activeBridge).tsum_coe]; exact ENNReal.one_ne_top)).mul_right 4)
  refine (hsumm_lhs.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (hsum_le x)
    ENNReal.toReal_nonneg) hsumm_rhs).trans_eq ?_
  let ber (m : BitVec 32) : PMF Bool :=
    bernoulliPMF (if m = 0#32 then (1 : ℝ) else 0)
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have htsum_ber : (∑' x : LiveOwSample activeTypes (BitVec 32) 2 32,
      (liveOwDist activeCfg activeBridge x).toReal * (if x.2.1 = 0#32 then (4 : ℝ) else 0)) =
      4 * (((liveOwDist activeCfg activeBridge).bind fun x => ber x.2.1) true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun x => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ x))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)), ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul]; dsimp only [ber]; rw [bernoulliPMF_true_toReal]; split_ifs <;> ring
  rw [htsum_ber]
  have hbind_eq : (liveOwDist activeCfg activeBridge).bind (fun x => ber x.2.1) =
      (uniform (BitVec 32)).bind ber := by
    unfold liveOwDist liveBind7Tables
    simp only [PMF.bind_bind, PMF.pure_bind]
    simp_rw [PMF.bind_const]
  rw [hbind_eq]
  have hm_avg : (((uniform (BitVec 32)).bind ber) true).toReal = (1 : ℝ) / 2 ^ 32 := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ber, bernoulliPMF_true_toReal, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), live_card_bv32]
    norm_num
  rw [hm_avg]; norm_num

/-- Per-bit upper bound on `liveQromPerBitBound` for the active `activeLiveHop12Witness` instance:
strictly below `1 / 8`. -/
private theorem active_live_perBit_lt_one_div_8 (b : Bool) :
    liveQromPerBitBound (γ := 32) activeCfg activeAdv.qRO (activeCfg.challengePt b)
      (activeLiveHop12Witness b).intCtxtAdv (activeLiveHop12Witness b).εFresh
      (activeLiveHop12Witness b).ffpGame.toGame (activeLiveHop12Witness b).ffpAdv
      (activeLiveHop12Witness b).δInd (activeLiveHop12Witness b).εTable13
      (activeLiveHop12Witness b).εTable32
      (honestCtCollProb activeCfg activeAdv activeMsgEnum b)
      (liveOwStepBound activeCfg activeBridge activeAdv activeMsgEnum b)
      1
      (samplerDistAdvantage activeBridge.genSecret activeBridge.pke.encSecretDist
        (liveGame3GenSecretDist activeCfg activeBridge.pke activeBridge.genMat
          activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal
      (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).keyCfg 2
        (liveGame34KeysDist activeCfg activeBridge.pke activeBridge.genMat
          activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal
      (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).encMlwrConfig 1
        (liveGame34CtDist activeCfg activeBridge.pke activeBridge.genMat
          activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal <
      1 / 8 := by
  unfold liveQromPerBitBound liveHop12Bound unpubDivError
  rw [activeAdv_qRO_eq_one .H_div, activeAdv_qRO_eq_one .H_fb, activeAdv_qRO_eq_one .H_pk,
    activeAdv_qRO_eq_one .H_FO, activeAdv_qRO_eq_one .H_KDF,
    active_live_sampler_eq_zero, active_live_mlwrKeys_eq_zero, active_live_mlwrCt_eq_zero,
    show gammaSpreadError 1 1 32 = 72 * ((2 : ℝ) ^ 16)⁻¹ + 4 * ((2 : ℝ) ^ 32)⁻¹ by
      rw [show (32 : ℕ) = 2 * 16 by norm_num, gammaSpreadError_even]; norm_num,
    show Real.sqrt ((2 : ℝ) ^ 32) = (2 : ℝ) ^ 16 by
      rw [show (32 : ℕ) = 2 * 16 by norm_num, sqrt_two_pow_two_mul]]
  have hε13 : (activeLiveHop12Witness b).εTable13 ≤ 1 / 2 ^ 24 := by
    obtain ⟨h13f, h13t, _, _⟩ := activeLiveHop12Witness_table_gaps
    cases b
    · rw [h13f]; norm_num
    · rw [h13t]; norm_num
  have hε32 : (activeLiveHop12Witness b).εTable32 = 0 := by
    obtain ⟨_, _, h32f, h32t⟩ := activeLiveHop12Witness_table_gaps
    cases b <;> assumption
  have hεf : (activeLiveHop12Witness b).εFresh = (1 : ℝ) / 2 ^ 16 := by cases b <;> rfl
  have hδ : (activeLiveHop12Witness b).δInd = 0 := by cases b <;> rfl
  have hffp : mFfpNgBitGuessAdv (activeLiveHop12Witness b).ffpGame.toGame
      (activeLiveHop12Witness b).ffpAdv = 0 := by
    rw [mFfpNgBitGuessAdv_eq_half_dist]
    have hproj_zero : ∀ ps : (Fin 2 → activeTypes.Pk) ×
          (activeTypes.SecretVec × (Fin 2 → activeTypes.Seed)),
        mFfpNgCheckProj (canonicalMFfpNgGameOfCfg activeCfg).toGame
          (fun _ => none) ps.1 ps.2 = 0 := fun _ =>
      LinearMap.ext fun (ψ : QState Bool) => by
        ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
    have hread : (activeLiveHop12Witness b).ffpAdv.readCandidate = fun _ => none := by
      cases b <;> rfl
    have hgame : (activeLiveHop12Witness b).ffpGame.toGame =
        (canonicalMFfpNgGameOfCfg activeCfg).toGame := by
      cases b <;> rfl
    have hcorr : mFfpNgGameCorrProb (activeLiveHop12Witness b).ffpGame.toGame
        (activeLiveHop12Witness b).ffpAdv = 0 := by
      rw [hgame]
      unfold mFfpNgGameCorrProb mFfpNgStopProbAt FinDist.expect
      refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun ps _ => ?_))
      dsimp only
      rw [hread, hproj_zero]; simp [measProb]
    have hind : mFfpNgGameIndProb (activeLiveHop12Witness b).ffpGame.toGame
        (activeLiveHop12Witness b).ffpAdv = 0 := by
      rw [hgame]
      unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
      refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun ps _ => ?_))
      dsimp only
      rw [hread, hproj_zero]; simp [measProb]
    unfold mFfpNgDistAdv
    rw [hcorr, hind]; norm_num
  have hint' : (aeadIntCtxtAdvantage activeCfg.alg (activeCfg.challengePt b)
      (activeLiveHop12Witness b).intCtxtAdv).toReal ≤ 1 / 16 :=
    active_live_intCtxt_le b
  have hct' : honestCtCollProb activeCfg activeAdv activeMsgEnum b ≤ 1 / 2 ^ 32 :=
    active_live_ctColl_le b
  have how' : liveOwStepBound activeCfg activeBridge activeAdv activeMsgEnum b ≤ 4 / 2 ^ 32 :=
    active_live_owStep_le b
  rw [hε32, hεf, hδ, hffp]
  have hcard : ((Fintype.card activeTypes.Msg : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by
    rw [show Fintype.card activeTypes.Msg = 2 ^ 32 from live_card_bv32]; norm_num
  have hsqrt : Real.sqrt (((2 ^ 32 : ℕ) : ℝ)) = 65536 := by
    rw [show (((2 ^ 32 : ℕ) : ℝ)) = (65536 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast
  have hsqrt' : Real.sqrt (4294967296 : ℝ) = 65536 := by
    rw [show (4294967296 : ℝ) = 65536 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt']
  have h2_32 : (2 : ℝ) ^ 32 = 4294967296 := by norm_num
  have h2_24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
  have h2_16 : (2 : ℝ) ^ 16 = 65536 := by norm_num
  linarith [hint', hct', how', hε13, hcard, hsqrt, h2_32, h2_24, h2_16]

/-- **Active `q_FO = 1, q_ss = 1, qD = 1` instance of `honest_live_qrom_ind_cca2_u12_prob_le`.**
Directly invokes the legacy live theorem on `activeCfg`, `activeBridge`, `activeAdv`, complete
duplicate-free `activeMsgEnum`, `matchCap = 1` (`activeCfg_hMatchCap`), and
`activeLiveHop12Witness`, proving `1 / 32 < |LHS| ≤ RHS < 1 / 4`, exact `εTable13` / `εTable32`
values, and mutation control `|LHS_noDecap| = 0`. See module docstring for honest caveats about
the witness-chosen `kdfAlg` and inert RO answers. -/
theorem honest_live_qrom_active_instance :
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := 32) activeCfg activeAdv.qRO (activeCfg.challengePt b)
        (activeLiveHop12Witness b).intCtxtAdv (activeLiveHop12Witness b).εFresh
        (activeLiveHop12Witness b).ffpGame.toGame (activeLiveHop12Witness b).ffpAdv
        (activeLiveHop12Witness b).δInd (activeLiveHop12Witness b).εTable13
        (activeLiveHop12Witness b).εTable32
        (honestCtCollProb activeCfg activeAdv activeMsgEnum b)
        (liveOwStepBound activeCfg activeBridge activeAdv activeMsgEnum b)
        1
        (samplerDistAdvantage activeBridge.genSecret activeBridge.pke.encSecretDist
          (liveGame3GenSecretDist activeCfg activeBridge.pke activeBridge.genMat
            activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal
        (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).keyCfg 2
          (liveGame34KeysDist activeCfg activeBridge.pke activeBridge.genMat
            activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal
        (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).encMlwrConfig 1
          (liveGame34CtDist activeCfg activeBridge.pke activeBridge.genMat
            activeBridge.encodePk activeBridge.encodeCt activeAdv activeMsgEnum b)).toReal
    (0 < activeAdv.qRO .H_FO + activeAdv.qRO .H_ss) ∧
    (∀ i : XiphosOracleId, activeAdv.qRO i = 1) ∧
    (activeMsgEnum ≠ [] ∧ activeMsgEnum.Nodup ∧
      ∀ msg : activeTypes.Msg, msg ∈ activeMsgEnum) ∧
    (activeLiveHop12Witness false).εTable13 = 0 ∧
    (activeLiveHop12Witness true).εTable13 = ((2 ^ 32 - 1 : ℝ) ^ 2 / 2 ^ 64) * (1 / 2 ^ 24) ∧
    (activeLiveHop12Witness false).εTable32 = 0 ∧
    (activeLiveHop12Witness true).εTable32 = 0 ∧
    |probHonestGame0 activeCfg activeNoDecapAdv false -
      probHonestGame0 activeCfg activeNoDecapAdv true| = 0 ∧
    (1 : ℝ) / 32 <
      |probHonestGame0 activeCfg activeAdv false - probHonestGame0 activeCfg activeAdv true| ∧
    |probHonestGame0 activeCfg activeAdv false - probHonestGame0 activeCfg activeAdv true| ≤
      perBit false + perBit true +
        (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
          (liveAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt
            activeAdv activeMsgEnum)).toReal ∧
    perBit false + perBit true +
        (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
          (liveAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt
            activeAdv activeMsgEnum)).toReal < 1 / 4 := by
  intro perBit
  have hqPos : 0 < activeAdv.qRO .H_FO + activeAdv.qRO .H_ss := by
    rw [activeAdv_qRO_eq_one .H_FO, activeAdv_qRO_eq_one .H_ss]; decide
  have hcap := honest_live_qrom_ind_cca2_u12_prob_le activeCfg activeBridge activeAdv activeMsgEnum
    hqPos 1 (activeCfg_hMatchCap activeMsgEnum) activeLiveHop12Witness
  have hlt : perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt
          activeAdv activeMsgEnum)).toReal < 1 / 4 := by
    rw [active_live_aeadIndCpa_eq_zero]
    linarith [active_live_perBit_lt_one_div_8 false, active_live_perBit_lt_one_div_8 true]
  exact ⟨hqPos, activeAdv_qRO_eq_one,
    ⟨activeMsgEnum_nonempty, activeMsgEnum_nodup, activeMsgEnum_complete⟩,
    rfl, rfl, rfl, rfl,
    activeNoDecapAdv_lhs_eq_zero, active_lhs_gt_one_div_32, hcap, hlt⟩

end ActiveLiveCapstone

/-! ## Section 3: Forced `εTable13 > 0` on `q_FO = 1, q_ss = 0, qD = 1` -/

section ForcedTableGap

/-- Algorithm on `c2GapTypes m` whose ciphertext directly exposes `(msg, r)` (modeling an
unbounded adversary recovering `(m*, r*)` offline before querying `H_pk` and `H_FO`). -/
def c2GapQd1Alg (m : ℕ) : XiphosAlg (c2GapTypes m) where
  derivePk _ rho := rho
  pkSeed := id
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt r _ msg := (msg, r)
  pkeDecrypt _ ct := ct.1
  kaAgree _ _ := ()
  aeadEncrypt _ _ := ()
  aeadDecrypt _ _ := some ()
  extractDiv _ := ()
  checkNote _ _ _ := some ()
  zeroDiv := ()

/-- Single-key (`M = 1`) honest configuration on `c2GapTypes m`. -/
noncomputable def c2GapQd1Cfg (m : ℕ) : HonestQromConfig (c2GapTypes m) 1 m where
  alg := c2GapQd1Alg m
  codec :=
    { toSeedEquiv := Equiv.refl _
      toCtHashEquiv := Equiv.refl _
      toSharedSecretEquiv := Equiv.refl _
      toPkHashEquiv := Equiv.refl _
      toFoRandEquiv := Equiv.refl _
      toAeadKeyEquiv := Equiv.refl _ }
  secretDist := uniform Unit
  diversifiers _ := ()
  diversifiers_injective := fun i j _ => Fin.ext (by omega)
  challengeIdx := ⟨0, Nat.one_pos⟩
  ivkC := ()
  epkStar := ()
  pt0 := ()
  pt1 := ()

/-- Initial oracle register for `c2GapQd1Adv m`. -/
def c2GapQd1InitReg (m : ℕ) (pv : PublicView (c2GapTypes m) 1) :
    (i : XiphosOracleId) → xiphosQDom (c2GapTypes m) i × BitVec m
  | .H_div => ((0#m, ()), 0#m)
  | .H_ct => ((0#m, 0#m), 0#m)
  | .H_ss => ((0#m, 0#m), 0#m)
  | .H_fb => ((0#m, 0#m), 0#m)
  | .H_pk => (pv.pubKeys ⟨0, Nat.one_pos⟩, 0#m)
  | .H_FO => ((pv.challenge.ctX.1, 0#m), 0#m)
  | .H_KDF => (((), (), 0#m), 0#m)

/-- Involution routing `H_pk`'s output into `H_FO`'s second input coordinate. -/
def c2GapQd1Swap (m : ℕ) :
    MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit →
    MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit :=
  fun ⟨reg, w⟩ =>
    let pkOut : BitVec m := (reg .H_pk).2
    let foIn : BitVec m × BitVec m := (reg .H_FO).1
    let foOut : BitVec m := (reg .H_FO).2
    let reg1 := Function.update reg .H_pk ((reg .H_pk).1, foIn.2)
    let reg2 := Function.update reg1 .H_FO ((foIn.1, pkOut), foOut)
    (reg2, w)

/-- `c2GapQd1Swap m` is an involution. -/
private theorem c2GapQd1Swap_invol (m : ℕ) : Function.Involutive (c2GapQd1Swap m) := by
  intro ⟨reg, w⟩
  refine Prod.ext (funext fun i => ?_) rfl
  cases i <;> simp [c2GapQd1Swap]

/-- `involUnitary (c2GapQd1Swap m)` is unitary. -/
private theorem c2GapQd1Swap_unitary (m : ℕ) : IsUnitary (involUnitary (c2GapQd1Swap m)) :=
  fun _ _ => by
    simp only [PiLp.inner_apply, involUnitary_apply]
    exact Fintype.sum_equiv (c2GapQd1Swap_invol m).toPerm _ _ fun _ => rfl

/-- `q_FO = 1, q_pk = 1, q_ss = 0, q_div = 0, q_fb = 0, q_KDF = 0, qD = 1` adversary that queries
`pkh := H_pk pk*`, queries `r := H_FO (m*, pkh)`, issues one ignored decryption query, and accepts
iff `r = r*`. -/
noncomputable def c2GapQd1Adv (m : ℕ) : InteractiveXiphosQAdv (c2GapTypes m) 1 m 1 Unit where
  sched
    | ⟨0, _⟩ => [.H_pk, .H_FO]
    | ⟨1, _⟩ => []
  initStateOf pv := QState.basis (c2GapQd1InitReg m pv, ())
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ r _ k :=
    if r.val = 0 ∧ k.val = 1 then involUnitary (c2GapQd1Swap m) else LinearMap.id
  blockUnitariesOf_unitary _ r _ k := by
    by_cases h : r.val = 0 ∧ k.val = 1
    · simp only [h]; exact c2GapQd1Swap_unitary m
    · simp only [h]; exact IsUnitary.id
  queryExtractOf pv _ _ := pv.challenge
  outProjOf pv _ := coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2}
  outProjOf_isProj _ _ := coordProj_isProj _

/-- Exact query profile of `c2GapQd1Adv m`: `q_FO = 1, q_pk = 1`, all other five ROs equal `0`. -/
theorem c2GapQd1Adv_qRO (m : ℕ) :
    (c2GapQd1Adv m).qRO .H_FO = 1 ∧ (c2GapQd1Adv m).qRO .H_pk = 1 ∧
    (c2GapQd1Adv m).qRO .H_ss = 0 ∧ (c2GapQd1Adv m).qRO .H_div = 0 ∧
    (c2GapQd1Adv m).qRO .H_fb = 0 ∧ (c2GapQd1Adv m).qRO .H_ct = 0 ∧
    (c2GapQd1Adv m).qRO .H_KDF = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact acceptance probability of `c2GapQd1Adv m` for any table family `tbl` and any decryption
oracle `O`. -/
theorem c2GapQd1Adv_interactiveProb_eq (m : ℕ) (pv : PublicView (c2GapTypes m) 1)
    (tbl : LiveTables (c2GapTypes m) m)
    (O : Fin 1 → DecapQuery (c2GapTypes m) → U12Outcome (c2GapTypes m).Note) :
    interactiveProb ((c2GapQd1Adv m).toInteractiveQAlg pv) tbl O =
      if tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk (pv.pubKeys ⟨0, Nat.one_pos⟩)) =
          pv.challenge.ctX.2 then 1 else 0 := by
  let pk0 := pv.pubKeys ⟨0, Nat.one_pos⟩
  let s1 : MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit :=
    (Function.update (c2GapQd1InitReg m pv) .H_pk (pk0, tbl .H_pk pk0), ())
  let s2 := c2GapQd1Swap m s1
  let s3 : MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit :=
    (Function.update s2.1 .H_FO ((pv.challenge.ctX.1, tbl .H_pk pk0),
      tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk pk0)), ())
  have hbasis_inv : ∀ {α : Type} [DecidableEq α] {f : α → α} (hf : Function.Involutive f)
      (x : α), involUnitary f (QState.basis x) = QState.basis (f x) := fun {α _ f} hf x => by
    ext y; change (QState.basis x) (f y) = (QState.basis (f x)) y
    simp only [QState.basis, PiLp.single_apply]
    have hiff : f y = x ↔ y = f x := ⟨fun h => by rw [← h, hf], fun h => by rw [h, hf]⟩
    by_cases h : y = f x <;> simp [h, hiff, hf x]
  have hxor_invol : ∀ (i : XiphosOracleId) (H : xiphosQDom (c2GapTypes m) i → BitVec m),
      Function.Involutive (fun t : MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit =>
        (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H (t.1 i).1), t.2)) := by
    intro i H ⟨reg, w⟩; refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = i
    · subst hj; simp [BitVec.xor_assoc]
    · simp [hj]
  have hqs_unique : ∀ qs : Fin 1 → DecapQuery (c2GapTypes m), qs ≠ (fun _ => pv.challenge) →
      branchStateAux ((c2GapQd1Adv m).toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs = 0 := by
    intro qs hne
    have hq : qs (Fin.last 0) ≠ pv.challenge := fun h =>
      hne (funext fun i => by fin_cases i; exact h)
    have hpr : coordProj {s | ((c2GapQd1Adv m).toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
        qs (Fin.last 0)}
        (branchStateAux ((c2GapQd1Adv m).toInteractiveQAlg pv) tbl O 0 (by decide)
          (fun k => qs k.castSucc)) = 0 := by
      ext s; simp only [c2GapQd1Adv, InteractiveXiphosQAdv.toInteractiveQAlg,
        PiLp.zero_apply]
      change (if pv.challenge = qs (Fin.last 0) then _ else 0) = 0
      rw [ite_eq_right hq.symm]
    change runBlockOp tbl [] _
      (coordProj {s | ((c2GapQd1Adv m).toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
        qs (Fin.last 0)}
        (branchStateAux ((c2GapQd1Adv m).toInteractiveQAlg pv) tbl O 0 (by decide)
          (fun k => qs k.castSucc))) = 0
    rw [hpr, map_zero]
  have hstate : branchStateAux ((c2GapQd1Adv m).toInteractiveQAlg pv) tbl O 1 (le_refl 1)
      (fun _ => pv.challenge) = QState.basis s3 := by
    have hb0 : branchStateAux ((c2GapQd1Adv m).toInteractiveQAlg pv) tbl O 0 (by decide)
        (fun k => (fun _ : Fin 1 => pv.challenge) k.castSucc) = QState.basis s3 := by
      change multiXorOracle .H_FO (tbl .H_FO)
        (involUnitary (c2GapQd1Swap m) (multiXorOracle .H_pk (tbl .H_pk)
          (QState.basis (c2GapQd1InitReg m pv, ())))) = QState.basis s3
      unfold multiXorOracle
      rw [hbasis_inv (hxor_invol .H_pk (tbl .H_pk)), hbasis_inv (c2GapQd1Swap_invol m),
        hbasis_inv (hxor_invol .H_FO (tbl .H_FO))]
      congr 1; refine Prod.ext (funext fun i => ?_) rfl
      cases i <;> simp [s3, s2, s1, c2GapQd1Swap, c2GapQd1InitReg, pk0]
    have hpr : coordProj {s | ((c2GapQd1Adv m).toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
        pv.challenge} (QState.basis s3) = QState.basis s3 := by
      ext t; simp [coordProj_apply, c2GapQd1Adv, InteractiveXiphosQAdv.toInteractiveQAlg]
    change runBlockOp tbl [] (fun _ => LinearMap.id)
      (coordProj {s | ((c2GapQd1Adv m).toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
        pv.challenge}
        (branchStateAux ((c2GapQd1Adv m).toInteractiveQAlg pv) tbl O 0 (by decide)
          (fun k => (fun _ : Fin 1 => pv.challenge) k.castSucc))) = QState.basis s3
    rw [hb0, hpr]; rfl
  unfold interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single (fun _ => pv.challenge)]
  · rw [hstate]
    change measProb (coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2}) (QState.basis s3) = _
    have hs3_fo : (s3.1 .H_FO).2 = tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk pk0) := by
      simp [s3]
    by_cases hcond : tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk pk0) = pv.challenge.ctX.2
    · rw [ite_eq_left hcond]
      have hpr : coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2} (QState.basis s3) =
          QState.basis s3 := by
        ext t; by_cases ht : t = s3
        · subst ht; simp [QState.basis, hs3_fo, hcond]
        · simp [QState.basis, ht]
      rw [measProb, hpr, QState.norm_basis, one_pow]
    · rw [ite_eq_right hcond]
      have hpr : coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2} (QState.basis s3) = 0 := by
        ext t; by_cases ht : t = s3
        · subst ht; simp [QState.basis, hs3_fo, hcond]
        · simp [QState.basis, ht]
      rw [measProb, hpr, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  · intro qs _ hne; rw [hqs_unique qs hne, measProb, map_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `probHonestGame1NoColl` equals `1` for `c2GapQd1Adv m` (programmed `H_FO` returns `r*`). -/
theorem c2GapQd1_probHonestGame1NoColl_eq_one (m : ℕ) (b : Bool) :
    probHonestGame1NoColl (c2GapQd1Cfg m) (c2GapQd1Adv m) b = 1 := by
  unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
  have hnc : ∀ (smp : HonestSample (c2GapTypes m) m) (hPk : BitVec m → BitVec m),
      pkHashNoColl (c2GapQd1Cfg m) smp hPk := fun _ _ i j _ => Fin.ext (by omega)
  have hpt : ∀ smp hCt hPk hFO,
      (if pkHashNoColl (c2GapQd1Cfg m) smp hPk then
        interactiveProb ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
          (smp.honestGame1Tables (c2GapQd1Cfg m) hCt hPk hFO)
          (fun _ => honestDecapOracle (c2GapQd1Cfg m) smp b hCt hPk hFO)
      else 0) = (1 : ℝ) := fun smp hCt hPk hFO => by
    rw [ite_eq_left (hnc smp hPk), c2GapQd1Adv_interactiveProb_eq]
    change (if smp.programHFO (c2GapQd1Cfg m) hPk hFO
        (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then (1 : ℝ) else 0) = 1
    rw [show (smp.mStar, hPk (smp.rhoOf ())) = smp.challengeFoKey (c2GapQd1Cfg m) hPk from rfl,
      smp.programHFO_self (c2GapQd1Cfg m) hPk hFO, ite_eq_left rfl]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hP1 : ∑' smp : HonestSample (c2GapTypes m) m,
      (honestSampleDist (c2GapQd1Cfg m) smp).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun smp => ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.coe_le_one _ smp), (honestSampleDist (c2GapQd1Cfg m)).tsum_coe, ENNReal.toReal_one]
  have hpos : (0 : ℝ) < (Fintype.card ((c2GapTypes m).Ct → BitVec m) : ℝ) *
      (Fintype.card ((c2GapTypes m).Pk → BitVec m) : ℝ) *
      (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) := by positivity
  simp_rw [show ∀ a b c : ℝ, a * (b * c) = a * b * c from fun _ _ _ => by ring,
    div_self hpos.ne', mul_one, hP1]

/-- `probHonestGame2NoColl` equals `1` for `c2GapQd1Adv m` (Game 2 also uses programmed `H_FO`). -/
theorem c2GapQd1_probHonestGame2NoColl_eq_one (m : ℕ) (msgEnum : List (c2GapTypes m).Msg)
    (b : Bool) :
    probHonestGame2NoColl (c2GapQd1Cfg m) (c2GapQd1Adv m) msgEnum b = 1 := by
  unfold probHonestGame2NoColl honestFullAvg honestSampleAvg avgCtPkFo
  have hnc : ∀ (smp : HonestSample (c2GapTypes m) m) (hPk : BitVec m → BitVec m),
      pkHashNoColl (c2GapQd1Cfg m) smp hPk := fun _ _ i j _ => Fin.ext (by omega)
  have hpt : ∀ smp hCt hPk hFO,
      (if pkHashNoColl (c2GapQd1Cfg m) smp hPk then
        interactiveProb ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
          (smp.honestGame1Tables (c2GapQd1Cfg m) hCt hPk hFO)
          (fun _ => liveSimOracleFull (c2GapQd1Cfg m)
            (fun j => (smp.pubKeys (c2GapQd1Cfg m) j).2) (smp.challengeCt (c2GapQd1Cfg m))
            smp.hDiv hCt (smp.programHSs (c2GapQd1Cfg m) hCt) smp.hFb hPk
            (smp.programHFO (c2GapQd1Cfg m) hPk hFO) (smp.programHKdf (c2GapQd1Cfg m)) msgEnum)
      else 0) = (1 : ℝ) := fun smp hCt hPk hFO => by
    rw [ite_eq_left (hnc smp hPk), c2GapQd1Adv_interactiveProb_eq]
    change (if smp.programHFO (c2GapQd1Cfg m) hPk hFO
        (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then (1 : ℝ) else 0) = 1
    rw [show (smp.mStar, hPk (smp.rhoOf ())) = smp.challengeFoKey (c2GapQd1Cfg m) hPk from rfl,
      smp.programHFO_self (c2GapQd1Cfg m) hPk hFO, ite_eq_left rfl]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hP1 : ∑' smp : HonestSample (c2GapTypes m) m,
      (honestSampleDist (c2GapQd1Cfg m) smp).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun smp => ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.coe_le_one _ smp), (honestSampleDist (c2GapQd1Cfg m)).tsum_coe, ENNReal.toReal_one]
  have hpos : (0 : ℝ) < (Fintype.card ((c2GapTypes m).Ct → BitVec m) : ℝ) *
      (Fintype.card ((c2GapTypes m).Pk → BitVec m) : ℝ) *
      (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) := by positivity
  simp_rw [show ∀ a b c : ℝ, a * (b * c) = a * b * c from fun _ _ _ => by ring,
    div_self hpos.ne', mul_one, hP1]

/-- Exact `honestGame3Tables` acceptance probability of `c2GapQd1Adv m` equals `(2 ^ m : ℝ)⁻¹`
for every choice of `intRealDecap`. -/
theorem c2GapQd1_probSameStart_eq (m : ℕ) (b : Bool)
    (intRealDecap : HonestCtxNoK (c2GapTypes m) m → (c2GapTypes m).AeadKey →
      DecapQuery (c2GapTypes m) → U12Outcome (c2GapTypes m).Note) :
    (∑' ctx : HonestCtxNoK (c2GapTypes m) m, (honestCtxNoKDist (c2GapQd1Cfg m) ctx).toReal *
      ((∑ kStar : (c2GapTypes m).AeadKey,
        let smp := ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar)
        let qStar : DecapQuery (c2GapTypes m) :=
          ⟨(c2GapQd1Cfg m).epkStar,
            (c2GapQd1Cfg m).alg.aeadEncrypt kStar ((c2GapQd1Cfg m).challengePt b),
            smp.challengeCt (c2GapQd1Cfg m)⟩
        let pv : PublicView (c2GapTypes m) 1 :=
          ⟨(c2GapQd1Cfg m).diversifiers, fun j => (smp.pubKeys (c2GapQd1Cfg m) j).2,
            (c2GapQd1Cfg m).ivkC, qStar⟩
        if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
          interactiveProb ((c2GapQd1Adv m).toInteractiveQAlg pv)
            (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => intRealDecap ctx kStar)
        else 0) / (Fintype.card (c2GapTypes m).AeadKey : ℝ))) = (2 ^ m : ℝ)⁻¹ := by
  let F (smp : HonestSample (c2GapTypes m) m) (_ : (c2GapTypes m).Ct → BitVec m)
      (hPk : BitVec m → BitVec m) (hFO : LiveFoTbl (c2GapTypes m) m) : ℝ :=
    if hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  have hnc : ∀ (smp : HonestSample (c2GapTypes m) m) (hPk : BitVec m → BitVec m),
      pkHashNoColl (c2GapQd1Cfg m) smp hPk := fun _ _ i j _ => Fin.ext (by omega)
  have hrew : (∑' ctx : HonestCtxNoK (c2GapTypes m) m,
        (honestCtxNoKDist (c2GapQd1Cfg m) ctx).toReal *
        ((∑ kStar : BitVec m,
          let smp := ctx.withK kStar
          let qStar : DecapQuery (c2GapTypes m) := ⟨(), (), (smp.mStar, smp.rStarBits)⟩
          let pv : PublicView (c2GapTypes m) 1 := ⟨fun _ => (), fun _ => smp.rhoOf (), (), qStar⟩
          if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
            interactiveProb ((c2GapQd1Adv m).toInteractiveQAlg pv)
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO) (fun _ => intRealDecap ctx kStar)
          else 0) / (Fintype.card (BitVec m) : ℝ))) =
      honestFullAvg (c2GapQd1Cfg m) F := by
    rw [honestFullAvg_eq_bind_bernoulli (c2GapQd1Cfg m) F hF (honestCtxNoKDist (c2GapQd1Cfg m))
      (fun ctx => (uniform (c2GapTypes m).AeadKey).map fun kStar =>
        (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoK_bind (c2GapQd1Cfg m))]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKDist (c2GapQd1Cfg m) ctx).toReal * ·) ?_
    have hmap : (((uniform (c2GapTypes m).AeadKey).map fun kStar =>
          (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar),
            ctx.hCt, ctx.hPk, ctx.hFO)).bind
        fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) =
        (uniform (c2GapTypes m).AeadKey).bind fun kStar =>
          bernoulliPMF (F (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
            ctx.hCt ctx.hPk ctx.hFO)
            (hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
              ctx.hCt ctx.hPk ctx.hFO).1
            (hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
              ctx.hCt ctx.hPk ctx.hFO).2 :=
      PMF.bind_map _ _ _
    rw [hmap, pmfBind_bernoulli_true_toReal _ _
      (fun kStar => hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
        ctx.hCt ctx.hPk ctx.hFO)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun kStar _ => ?_)
    rw [ite_eq_left (hnc _ _), c2GapQd1Adv_interactiveProb_eq]; rfl
  change (∑' ctx : HonestCtxNoK (c2GapTypes m) m,
      (honestCtxNoKDist (c2GapQd1Cfg m) ctx).toReal *
      ((∑ kStar : BitVec m,
        let smp := ctx.withK kStar
        let qStar : DecapQuery (c2GapTypes m) := ⟨(), (), (smp.mStar, smp.rStarBits)⟩
        let pv : PublicView (c2GapTypes m) 1 := ⟨fun _ => (), fun _ => smp.rhoOf (), (), qStar⟩
        if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
          interactiveProb ((c2GapQd1Adv m).toInteractiveQAlg pv)
            (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO) (fun _ => intRealDecap ctx kStar)
        else 0) / (Fintype.card (BitVec m) : ℝ))) = _
  rw [hrew]
  unfold honestFullAvg honestSampleAvg
  have havg : ∀ smp : HonestSample (c2GapTypes m) m, avgCtPkFo (F smp) = (2 ^ m : ℝ)⁻¹ := by
    intro smp; unfold avgCtPkFo
    have hsum_fo : ∀ hPk : BitVec m → BitVec m,
        (∑ hFO : LiveFoTbl (c2GapTypes m) m,
          if hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then (1 : ℝ) else 0) =
        (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) * (2 ^ m : ℝ)⁻¹ := fun hPk => by
      have h := avg_comp_regular_eq
        (eval_at_isRegularMap (β := BitVec m) (smp.mStar, hPk (smp.rhoOf ())))
        (fun v : BitVec m => if v = smp.rStarBits then (1 : ℝ) else 0)
      have hpos : (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [show (∑ v : BitVec m, if v = smp.rStarBits then (1 : ℝ) else 0) /
          (Fintype.card (BitVec m) : ℝ) = (2 ^ m : ℝ)⁻¹ by
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), card_bitVec]; norm_num] at h
      rw [div_eq_iff hpos] at h; linarith
    dsimp only [F]
    simp_rw [hsum_fo, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card ((c2GapTypes m).Ct → BitVec m) : ℝ) *
        (Fintype.card (BitVec m → BitVec m) : ℝ) *
        (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) := by positivity
    field_simp [hpos.ne']
  have hP1 : ∑' smp : HonestSample (c2GapTypes m) m,
      (honestSampleDist (c2GapQd1Cfg m) smp).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun smp => ne_top_of_le_ne_top ENNReal.one_ne_top
      (PMF.coe_le_one _ smp), (honestSampleDist (c2GapQd1Cfg m)).tsum_coe, ENNReal.toReal_one]
  exact (tsum_congr fun smp => congrArg _ (havg smp)).trans (by rw [tsum_mul_right, hP1, one_mul])

/-- **Forced lower bound on `εTable13` for `q_FO = 1, q_ss = 0, qD = 1`.** For **every**
`LiveHop12Witness` inhabitant on `c2GapQd1Cfg m` and `c2GapQd1Adv m`, `εTable13` must absorb the
Game-1 programmed vs Game-3 unprogrammed gap minus `unpubDivError`. -/
theorem c2GapQd1_forced_εTable13_lb
    {m γ : ℕ} {X_ext Z_ext α_ext State_ffp Z_int : Type}
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype State_ffp] [Fintype Z_int]
    (msgEnum : List (c2GapTypes m).Msg) (b : Bool)
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ)
      (c2GapQd1Cfg m) (c2GapQd1Adv m) msgEnum b) :
    1 - (2 ^ m : ℝ)⁻¹ - unpubDivError 1 0 1 1 (2 ^ m) (2 ^ m) γ ≤ W12.εTable13 := by
  let _ : Fintype (c2GapTypes m).SharedSecret := (c2GapTypes m).fintypeSharedSecret
  let _ : DecidableEq (c2GapTypes m).SharedSecret := (c2GapTypes m).decEqSharedSecret
  let _ : Nonempty (c2GapTypes m).SharedSecret := (c2GapTypes m).nonemptySharedSecret
  have hUnpub := W12.hUnpubEq.trans (unpub_div_total_prob_le (M := 1) (qD := 1)
    (N_seed := 2 ^ m) (N_h := 2 ^ m)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubDiv)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubPkFiber)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubColl) W12.hUnpubSpread)
  have hKdf : |W12.probNoUnpub - W12.probKdfGuard| ≤ 0 := by
    rw [W12.hKdfStart, W12.hKdfEnd]
    refine (kdf_hidden_fiber_sampled_prob_le (honestCtxNoSsDist (c2GapQd1Cfg m))
      W12.kdfAlg
      (fun ctx ss => (ctx.withSs ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss)).programHKdf
        (c2GapQd1Cfg m))
      (fun ctx => ctx.hKdf) W12.kdfProj W12.kdfProj_isProj fun ctx ss t ht =>
        programAt_ne (fun heq => ht (by
          have := congrArg (fun x : LiveKdfDom (c2GapTypes m) => x.2.2) heq
          simpa [HonestSample.challengeKdfKey, HonestSample.ssStar, HonestCtxNoSs.withSs] using
            this)) _ _).trans_eq ?_
    have hqKdf : (c2GapQd1Adv m).qRO .H_KDF = 0 := rfl
    simp [hqKdf]
  have hG1 := c2GapQd1_probHonestGame1NoColl_eq_one m b
  have hS3 : W12.probSameStart = (2 ^ m : ℝ)⁻¹ :=
    W12.hSameStart.trans (c2GapQd1_probSameStart_eq m b W12.intRealDecap)
  have hq : (c2GapQd1Adv m).qRO .H_div = 0 ∧ (c2GapQd1Adv m).qRO .H_pk = 1 := ⟨rfl, rfl⟩
  have hT13 : |W12.probKdfGuard - (2 ^ m : ℝ)⁻¹| ≤ W12.εTable13 := by
    rw [← hS3]; exact W12.hTable13
  rw [hG1] at hUnpub
  rw [hq.1, hq.2] at hUnpub
  have hKdfEq : W12.probNoUnpub = W12.probKdfGuard :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hKdf)
  rw [hKdfEq] at hUnpub
  have htri := abs_sub_le (1 : ℝ) W12.probKdfGuard (2 ^ m : ℝ)⁻¹
  have hpos : 0 ≤ (1 : ℝ) - (2 ^ m : ℝ)⁻¹ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have : (2 ^ m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast this)
    linarith
  rw [abs_of_nonneg hpos] at htri
  linarith

/-- Lower-bound corollary: for `m = 4, γ = 4`, every `LiveHop12Witness` on `c2GapQd1Cfg 4`
and `c2GapQd1Adv 4` has `1 / 4 ≤ W12.εTable13` (no zero-gap theorem exists on
`q_FO = 1, q_ss = 0, qD = 1`). -/
theorem c2GapQd1_εTable13_pos_m4
    {X_ext Z_ext α_ext State_ffp Z_int : Type}
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype State_ffp] [Fintype Z_int]
    (msgEnum : List (c2GapTypes 4).Msg) (b : Bool)
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int) (γ := 4)
      (c2GapQd1Cfg 4) (c2GapQd1Adv 4) msgEnum b) :
    (1 : ℝ) / 4 ≤ W12.εTable13 := by
  have hlb := c2GapQd1_forced_εTable13_lb msgEnum b W12
  have hu : unpubDivError 1 0 1 1 (2 ^ 4) (2 ^ 4) 4 = 11 / 16 := by
    unfold unpubDivError
    rw [show ((2 ^ 4 : ℕ) : ℝ) = (16 : ℝ) by norm_num,
      show Real.sqrt (16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    norm_num
  rw [hu] at hlb
  norm_num at hlb
  linarith

/-- Exact `LiveHop12Witness` on `c2GapQd1Cfg m` / `c2GapQd1Adv m` attaining
`εTable13 = 1 - (2 ^ m : ℝ)⁻¹` and `εTable32 = 1 - (2 ^ m : ℝ)⁻¹`. -/
noncomputable def c2GapQd1Witness (m : ℕ) (msgEnum : List (c2GapTypes m).Msg) (b : Bool) :
    LiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
      (State_ffp := Bool) (Z_int := Unit) (γ := m)
      (c2GapQd1Cfg m) (c2GapQd1Adv m) msgEnum b where
  probNoUnpub := 1
  probKdfGuard := 1
  probSameStart := (2 ^ m : ℝ)⁻¹
  εTable13 := 1 - (2 ^ m : ℝ)⁻¹
  hεTable13 := by
    have h1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by decide)
    linarith [inv_le_one_of_one_le₀ h1]
  hTable13 := by
    have h1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by decide)
    have hnn : 0 ≤ 1 - (2 ^ m : ℝ)⁻¹ := by linarith [inv_le_one_of_one_le₀ h1]
    rw [abs_of_nonneg hnn]
  probSameGuard := (2 ^ m : ℝ)⁻¹
  probGuarded := (2 ^ m : ℝ)⁻¹
  probExtracted := (2 ^ m : ℝ)⁻¹
  probFfpEnd := (2 ^ m : ℝ)⁻¹
  εTable32 := 1 - (2 ^ m : ℝ)⁻¹
  hεTable32 := by
    have h1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by decide)
    linarith [inv_le_one_of_one_le₀ h1]
  hTable32 := by
    rw [c2GapQd1_probHonestGame2NoColl_eq_one, abs_sub_comm]
    have h1 : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by decide)
    have hnn : 0 ≤ 1 - (2 ^ m : ℝ)⁻¹ := by linarith [inv_le_one_of_one_le₀ h1]
    rw [abs_of_nonneg hnn]
  pDiv := 0
  pPkFiber := 0
  pRhoColl := 0
  pPkhColl := 0
  pSpread := 0
  hUnpubEq := by simp [c2GapQd1_probHonestGame1NoColl_eq_one]
  hUnpubDiv := by positivity
  hUnpubPkFiber := by positivity
  hUnpubColl := by rw [add_zero]; positivity
  hUnpubSpread := by positivity
  kdfAlg := fun _ => QAlg.trivial ((), (), 0#m) 0#m () 0
  kdfProj := fun _ => LinearMap.id
  kdfProj_isProj := fun _ => ⟨rfl, fun _ _ => rfl⟩
  hKdfStart := by
    let _ : Fintype (c2GapTypes m).SharedSecret := (c2GapTypes m).fintypeSharedSecret
    have hP1 : ∑' ctx : HonestCtxNoSs (c2GapTypes m) m,
        (honestCtxNoSsDist (c2GapQd1Cfg m) ctx).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun ctx => ne_top_of_le_ne_top ENNReal.one_ne_top
        (PMF.coe_le_one _ ctx), (honestCtxNoSsDist (c2GapQd1Cfg m)).tsum_coe, ENNReal.toReal_one]
    have hpos : (0 : ℝ) < (Fintype.card (BitVec m) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have h1 : ∀ (H : LiveKdfTbl (c2GapTypes m) m),
        measProb (LinearMap.id : QState (LiveKdfDom (c2GapTypes m) × BitVec m × Unit) →ₗ[ℂ] _)
          (runQAlgBitVec (QAlg.trivial ((), (), 0#m) 0#m () 0) H) = 1 := fun H => by
      rw [measProb, LinearMap.id_apply, norm_runQAlgBitVec, one_pow]
    refine Eq.symm ((tsum_congr fun ctx => ?_).trans hP1)
    have hsum : (∑ ss : (c2GapTypes m).SharedSecret,
          measProb (LinearMap.id : QState (LiveKdfDom (c2GapTypes m) × BitVec m × Unit) →ₗ[ℂ] _)
            (runQAlgBitVec (QAlg.trivial ((), (), 0#m) 0#m () 0)
              ((ctx.withSs ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss)).programHKdf
                (c2GapQd1Cfg m)))) = (Fintype.card (c2GapTypes m).SharedSecret : ℝ) := by
      calc _ = ∑ _ss : (c2GapTypes m).SharedSecret, (1 : ℝ) :=
            Finset.sum_congr rfl fun _ _ => h1 _
        _ = (Fintype.card (c2GapTypes m).SharedSecret : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact (congrArg (fun x => (honestCtxNoSsDist (c2GapQd1Cfg m) ctx).toReal *
      (x / (Fintype.card (c2GapTypes m).SharedSecret : ℝ))) hsum).trans
      (by rw [div_self hpos.ne', mul_one])
  hKdfEnd := by
    have hP1 : ∑' ctx : HonestCtxNoSs (c2GapTypes m) m,
        (honestCtxNoSsDist (c2GapQd1Cfg m) ctx).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun ctx => ne_top_of_le_ne_top ENNReal.one_ne_top
        (PMF.coe_le_one _ ctx), (honestCtxNoSsDist (c2GapQd1Cfg m)).tsum_coe, ENNReal.toReal_one]
    have h1 : ∀ (H : LiveKdfTbl (c2GapTypes m) m),
        measProb (LinearMap.id : QState (LiveKdfDom (c2GapTypes m) × BitVec m × Unit) →ₗ[ℂ] _)
          (runQAlgBitVec (QAlg.trivial ((), (), 0#m) 0#m () 0) H) = 1 := fun H => by
      rw [measProb, LinearMap.id_apply, norm_runQAlgBitVec, one_pow]
    refine Eq.symm ((tsum_congr fun ctx => ?_).trans hP1)
    change (honestCtxNoSsDist (c2GapQd1Cfg m) ctx).toReal *
      measProb (LinearMap.id : QState (LiveKdfDom (c2GapTypes m) × BitVec m × Unit) →ₗ[ℂ] _)
        (runQAlgBitVec (QAlg.trivial ((), (), 0#m) 0#m () 0) ctx.hKdf) =
      (honestCtxNoSsDist (c2GapQd1Cfg m) ctx).toReal
    rw [h1 ctx.hKdf, mul_one]
  intOtherDecap := fun _ _ => .botStage1
  intRealDecap := fun _ _ _ => .botStage1
  hSameAgree := fun _ _ _ _ => by unfold guardSameEpkOracle; split_ifs <;> rfl
  hSameStart := (c2GapQd1_probSameStart_eq m b (fun _ _ _ => .botStage1)).symm
  hSameEnd := (c2GapQd1_probSameStart_eq m b (fun _ _ _ => .botStage1)).symm
  εFresh := 1
  hFresh := fun _ => (aeadFreshAcceptProb_mem_Icc _ _).2
  diffOtherDecap := fun _ _ => U12Outcome.botStage1
  diffRealDecap := fun _ _ _ _ => U12Outcome.botStage1
  hDiffAgree := fun _ _ _ _ _ => by unfold guardDiffEpkOracle; split_ifs <;> rfl
  hDiffStart := by
    let _ : Fintype (c2GapTypes m).SharedSecret := (c2GapTypes m).fintypeSharedSecret
    let _ : Nonempty (c2GapTypes m).SharedSecret := (c2GapTypes m).nonemptySharedSecret
    let _ : Fintype (c2GapTypes m).AeadKey := (c2GapTypes m).fintypeAeadKey
    let _ : Nonempty (c2GapTypes m).AeadKey := (c2GapTypes m).nonemptyAeadKey
    let F (smp : HonestSample (c2GapTypes m) m) (_ : (c2GapTypes m).Ct → BitVec m)
        (hPk : BitVec m → BitVec m) (hFO : LiveFoTbl (c2GapTypes m) m) : ℝ :=
      if hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    have hnc : ∀ (smp : HonestSample (c2GapTypes m) m) (hPk : BitVec m → BitVec m),
        pkHashNoColl (c2GapQd1Cfg m) smp hPk := fun _ _ i j _ => Fin.ext (by omega)
    have hrhs : (∑' ctx : HonestCtxNoSsKdf (c2GapTypes m) m,
          (honestCtxNoSsKdfDist (c2GapQd1Cfg m) ctx).toReal *
          ((∑ ss : (c2GapTypes m).SharedSecret, ∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
            let smp := ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf
            if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
              interactiveProb
                ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
                (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO) (fun _ _ => .botStage1)
            else 0) /
          ((Fintype.card (c2GapTypes m).SharedSecret : ℝ) *
            (Fintype.card (LiveKdfTbl (c2GapTypes m) m) : ℝ)))) =
        honestFullAvg (c2GapQd1Cfg m) F := by
      rw [honestFullAvg_eq_bind_bernoulli (c2GapQd1Cfg m) F hF
        (honestCtxNoSsKdfDist (c2GapQd1Cfg m))
        (fun ctx => (uniform (c2GapTypes m).SharedSecret).bind fun ss =>
          (uniform (LiveKdfTbl (c2GapTypes m) m)).map fun hKdf =>
            (ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf,
              ctx.hCt, ctx.hPk, ctx.hFO))
        (honestFullDist_eq_ctxNoSsKdf_bind (c2GapQd1Cfg m))]
      refine tsum_congr fun ctx =>
        congrArg ((honestCtxNoSsKdfDist (c2GapQd1Cfg m) ctx).toReal * ·) ?_
      rw [PMF.bind_bind]
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      have hss_row : ∀ ss : (c2GapTypes m).SharedSecret,
          ((uniform (c2GapTypes m).SharedSecret) ss *
            (((uniform (LiveKdfTbl (c2GapTypes m) m)).map fun hKdf =>
              (ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf,
                ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
              bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
                (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
          (Fintype.card (c2GapTypes m).SharedSecret : ℝ)⁻¹ *
            ((∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
              let smp := ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf
              if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
                interactiveProb
                  ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
                  (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO) (fun _ _ => .botStage1)
              else 0) / (Fintype.card (LiveKdfTbl (c2GapTypes m) m) : ℝ)) := fun ss => by
        rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          PMF.map, PMF.bind_bind]
        simp_rw [Function.comp_apply, PMF.pure_bind]
        rw [pmfBind_bernoulli_true_toReal _ _ (fun hKdf => hF _ ctx.hCt ctx.hPk ctx.hFO)]
        simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, inv_mul_eq_div]
        have hsum_k : (∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
            F (ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf)
              ctx.hCt ctx.hPk ctx.hFO) =
            ∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
              let smp := ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf
              if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
                interactiveProb
                  ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
                  (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                  (fun _ _ => .botStage1)
              else 0 := Finset.sum_congr rfl fun hKdf _ => by
          rw [ite_eq_left (hnc _ _), c2GapQd1Adv_interactiveProb_eq]; rfl
        rw [hsum_k]
      simp_rw [hss_row, ← Finset.mul_sum, ← Finset.sum_div, inv_mul_eq_div, div_div, mul_comm]
    rw [hrhs, ← c2GapQd1_probSameStart_eq m b (fun _ _ _ => .botStage1)]
    rw [honestFullAvg_eq_bind_bernoulli (c2GapQd1Cfg m) F hF (honestCtxNoKDist (c2GapQd1Cfg m))
      (fun ctx => (uniform (c2GapTypes m).AeadKey).map fun kStar =>
        (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoK_bind (c2GapQd1Cfg m))]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKDist (c2GapQd1Cfg m) ctx).toReal * ·) ?_
    have hmap : (((uniform (c2GapTypes m).AeadKey).map fun kStar =>
          (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar),
            ctx.hCt, ctx.hPk, ctx.hFO)).bind
        fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) =
        (uniform (c2GapTypes m).AeadKey).bind fun kStar =>
          bernoulliPMF (F (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
            ctx.hCt ctx.hPk ctx.hFO)
            (hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
              ctx.hCt ctx.hPk ctx.hFO).1
            (hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
              ctx.hCt ctx.hPk ctx.hFO).2 :=
      PMF.bind_map _ _ _
    rw [hmap, pmfBind_bernoulli_true_toReal _ _
      (fun kStar => hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
        ctx.hCt ctx.hPk ctx.hFO)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun kStar _ => ?_)
    rw [ite_eq_left (hnc _ _), c2GapQd1Adv_interactiveProb_eq]; rfl
  hDiffEnd := by
    let _ : Fintype (c2GapTypes m).SharedSecret := (c2GapTypes m).fintypeSharedSecret
    let _ : Nonempty (c2GapTypes m).SharedSecret := (c2GapTypes m).nonemptySharedSecret
    let _ : Fintype (c2GapTypes m).AeadKey := (c2GapTypes m).fintypeAeadKey
    let _ : Nonempty (c2GapTypes m).AeadKey := (c2GapTypes m).nonemptyAeadKey
    let F (smp : HonestSample (c2GapTypes m) m) (_ : (c2GapTypes m).Ct → BitVec m)
        (hPk : BitVec m → BitVec m) (hFO : LiveFoTbl (c2GapTypes m) m) : ℝ :=
      if hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    have hnc : ∀ (smp : HonestSample (c2GapTypes m) m) (hPk : BitVec m → BitVec m),
        pkHashNoColl (c2GapQd1Cfg m) smp hPk := fun _ _ i j _ => Fin.ext (by omega)
    have hrhs : (∑' ctx : HonestCtxNoSsKdf (c2GapTypes m) m,
          (honestCtxNoSsKdfDist (c2GapQd1Cfg m) ctx).toReal *
          ((∑ ss : (c2GapTypes m).SharedSecret, ∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
            let smp := ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf
            if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
              interactiveProb
                ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
                (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                (fun _ => guardDiffEpkOracle (honestView (c2GapQd1Cfg m) smp b).challenge
                  (fun _ => .botStage1))
            else 0) /
          ((Fintype.card (c2GapTypes m).SharedSecret : ℝ) *
            (Fintype.card (LiveKdfTbl (c2GapTypes m) m) : ℝ)))) =
        honestFullAvg (c2GapQd1Cfg m) F := by
      rw [honestFullAvg_eq_bind_bernoulli (c2GapQd1Cfg m) F hF
        (honestCtxNoSsKdfDist (c2GapQd1Cfg m))
        (fun ctx => (uniform (c2GapTypes m).SharedSecret).bind fun ss =>
          (uniform (LiveKdfTbl (c2GapTypes m) m)).map fun hKdf =>
            (ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf,
              ctx.hCt, ctx.hPk, ctx.hFO))
        (honestFullDist_eq_ctxNoSsKdf_bind (c2GapQd1Cfg m))]
      refine tsum_congr fun ctx =>
        congrArg ((honestCtxNoSsKdfDist (c2GapQd1Cfg m) ctx).toReal * ·) ?_
      rw [PMF.bind_bind]
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      have hss_row : ∀ ss : (c2GapTypes m).SharedSecret,
          ((uniform (c2GapTypes m).SharedSecret) ss *
            (((uniform (LiveKdfTbl (c2GapTypes m) m)).map fun hKdf =>
              (ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf,
                ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
              bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
                (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
          (Fintype.card (c2GapTypes m).SharedSecret : ℝ)⁻¹ *
            ((∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
              let smp := ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf
              if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
                interactiveProb
                  ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
                  (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                  (fun _ => guardDiffEpkOracle (honestView (c2GapQd1Cfg m) smp b).challenge
                    (fun _ => .botStage1))
              else 0) / (Fintype.card (LiveKdfTbl (c2GapTypes m) m) : ℝ)) := fun ss => by
        rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          PMF.map, PMF.bind_bind]
        simp_rw [Function.comp_apply, PMF.pure_bind]
        rw [pmfBind_bernoulli_true_toReal _ _ (fun hKdf => hF _ ctx.hCt ctx.hPk ctx.hFO)]
        simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, inv_mul_eq_div]
        have hsum_k : (∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
            F (ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf)
              ctx.hCt ctx.hPk ctx.hFO) =
            ∑ hKdf : LiveKdfTbl (c2GapTypes m) m,
              let smp := ctx.withSsKdf ((c2GapQd1Cfg m).codec.toSharedSecretEquiv.symm ss) hKdf
              if pkHashNoColl (c2GapQd1Cfg m) smp ctx.hPk then
                interactiveProb
                  ((c2GapQd1Adv m).toInteractiveQAlg (honestView (c2GapQd1Cfg m) smp b))
                  (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                  (fun _ => guardDiffEpkOracle (honestView (c2GapQd1Cfg m) smp b).challenge
                    (fun _ => .botStage1))
              else 0 := Finset.sum_congr rfl fun hKdf _ => by
          rw [ite_eq_left (hnc _ _), c2GapQd1Adv_interactiveProb_eq]; rfl
        rw [hsum_k]
      simp_rw [hss_row, ← Finset.mul_sum, ← Finset.sum_div, inv_mul_eq_div, div_div, mul_comm]
    rw [hrhs, ← c2GapQd1_probSameStart_eq m b (fun _ _ _ => .botStage1)]
    rw [honestFullAvg_eq_bind_bernoulli (c2GapQd1Cfg m) F hF (honestCtxNoKDist (c2GapQd1Cfg m))
      (fun ctx => (uniform (c2GapTypes m).AeadKey).map fun kStar =>
        (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoK_bind (c2GapQd1Cfg m))]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKDist (c2GapQd1Cfg m) ctx).toReal * ·) ?_
    have hmap : (((uniform (c2GapTypes m).AeadKey).map fun kStar =>
          (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar),
            ctx.hCt, ctx.hPk, ctx.hFO)).bind
        fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) =
        (uniform (c2GapTypes m).AeadKey).bind fun kStar =>
          bernoulliPMF (F (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
            ctx.hCt ctx.hPk ctx.hFO)
            (hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
              ctx.hCt ctx.hPk ctx.hFO).1
            (hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
              ctx.hCt ctx.hPk ctx.hFO).2 :=
      PMF.bind_map _ _ _
    rw [hmap, pmfBind_bernoulli_true_toReal _ _
      (fun kStar => hF (ctx.withK ((c2GapQd1Cfg m).codec.toAeadKeyEquiv.symm kStar))
        ctx.hCt ctx.hPk ctx.hFO)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun kStar _ => ?_)
    rw [ite_eq_left (hnc _ _), c2GapQd1Adv_interactiveProb_eq]; rfl
  extSpecs := fun _ =>
    { preSteps := []
      valReal := LinearMap.id
      valDiag := LinearMap.id
      candFn := fun _ => none }
  extFinalSteps := []
  extProj := LinearMap.id
  extInit := (Real.sqrt ((2 ^ m : ℝ)⁻¹) : ℂ) •
    @QState.basis (Unit × BitVec m × (Unit × PrivateRecord Unit 1) × DB Unit m)
      (Classical.decEq _) ((), 0#m, ((), fun _ => none), fun _ => none)
  extInit_norm := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      @QState.norm_basis (Unit × BitVec m × (Unit × PrivateRecord Unit 1) × DB Unit m) _
        (Classical.decEq _), mul_one]
    exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast Nat.one_le_pow m 2 (by decide)))
  extValid :=
    { hp_nn := by positivity
      hM := ⟨rfl, fun _ _ => rfl⟩
      hM_comm := fun _ _ => rfl
      hpre_u := fun _ => IsUnitary.id
      hreal_u := fun _ => IsUnitary.id
      hdiag_u := fun _ => IsUnitary.id
      hfinal_u := IsUnitary.id
      hval_diff := fun _ _ => by simp
      htwo := fun _ _ _ => Or.inl (fun _ _ => rfl)
      hpre_valid := fun _ _ _ => trivial
      hdiag_comm := fun _ _ _ _ => rfl
      hfinal_valid := fun _ => trivial }
  extQFO := fun _ => by simp [suffixFOSince, suffixStepsFOQueryCount]
  hExtStart := by
    have hnorm : ‖(Real.sqrt ((2 ^ m : ℝ)⁻¹) : ℂ) •
        @QState.basis (Unit × BitVec m × (Unit × PrivateRecord Unit 1) × DB Unit m)
          (Classical.decEq _) ((), 0#m, ((), fun _ => none), fun _ => none)‖ ^ 2 =
        (2 ^ m : ℝ)⁻¹ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        @QState.norm_basis (Unit × BitVec m × (Unit × PrivateRecord Unit 1) × DB Unit m) _
          (Classical.decEq _), mul_one, Real.sq_sqrt (by positivity)]
    simpa [hybridDiag, runHybrid, runHybridRange, runSuffixSteps, measProb] using hnorm.symm
  hExtEnd := by
    have hnorm : ‖(Real.sqrt ((2 ^ m : ℝ)⁻¹) : ℂ) •
        @QState.basis (Unit × BitVec m × (Unit × PrivateRecord Unit 1) × DB Unit m)
          (Classical.decEq _) ((), 0#m, ((), fun _ => none), fun _ => none)‖ ^ 2 =
        (2 ^ m : ℝ)⁻¹ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        @QState.norm_basis (Unit × BitVec m × (Unit × PrivateRecord Unit 1) × DB Unit m) _
          (Classical.decEq _), mul_one, Real.sq_sqrt (by positivity)]
    unfold hybridRecord runHybrid runHybridRange runSuffixSteps
    simp only [show (0 : ℕ) < 1 by decide, LinearMap.id_apply, measProb]
    have hu := (candRecordOp_isUnitary (X := Unit) (Z := Unit) (α := Unit) (m := m) (qD := 1)
      ⟨0, by decide⟩ (fun _ => none)).norm_eq
    change (2 ^ m : ℝ)⁻¹ =
      ‖candRecordOp ⟨0, by decide⟩ (fun _ => none)
        ((Real.sqrt ((2 ^ m : ℝ)⁻¹) : ℂ) •
          @QState.basis (Unit × BitVec m × (Unit × PrivateRecord Unit 1) × DB Unit m)
            (Classical.decEq _) ((), 0#m, ((), fun _ => none), fun _ => none))‖ ^ 2
    rw [hu]
    exact hnorm.symm
  ffpChain :=
    let p : ℝ := (2 ^ m : ℝ)⁻¹
    let hp0 : 0 ≤ p := by positivity
    let hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow m 2 (by decide))
    { init := (Real.sqrt p : ℂ) • QState.basis true +
        (Real.sqrt (1 - p) : ℂ) • QState.basis false
      init_norm_le := by
        have hsq : ‖(Real.sqrt p : ℂ) • QState.basis true +
            (Real.sqrt (1 - p) : ℂ) • QState.basis false‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          simp [QState.basis, Real.sq_sqrt hp0, Real.sq_sqrt (by linarith : 0 ≤ 1 - p)]
        nlinarith [norm_nonneg ((Real.sqrt p : ℂ) • QState.basis true +
          (Real.sqrt (1 - p) : ℂ) • QState.basis false)]
      preStep := fun _ => LinearMap.id
      R_X := fun _ => LinearMap.id
      R_S := fun _ => LinearMap.id
      postFinal := LinearMap.id
      outProj := coordProj {true}
      failPre := fun _ => 0
      failPost := fun _ => 0
      outProj_isProj := coordProj_isProj _
      failPre_isProj := fun _ => ⟨by ext ψ x; simp, fun _ _ => by simp⟩
      failPost_isProj := fun _ => ⟨by ext ψ x; simp, fun _ _ => by simp⟩
      preStep_contr := fun _ => IsContraction.id
      R_X_contr := fun _ => IsContraction.id
      R_S_contr := fun _ => IsContraction.id
      postFinal_contr := IsContraction.id
      outProj_comm_failPost := fun _ _ => by simp
      postFinal_comm_failPost := fun _ _ => by simp
      preStep_comm_failPost := fun _ _ _ _ => by simp
      R_X_comm_failPost := fun _ _ _ _ => by simp
      failPost_R_X := fun _ _ => by simp
      failPost_R_S := fun _ _ => by simp
      round_agree := fun _ _ => by simp }
  ffpInit := fun _ => 0
  ffpInit_norm := fun _ => by simp
  ffpPreStep := fun _ _ => LinearMap.id
  ffpPreStep_contr := fun _ _ => IsContraction.id
  ffpRS := fun _ _ => LinearMap.id
  ffpRS_contr := fun _ _ => IsContraction.id
  ffpLastState := fun _ => 0
  ffpLastState_norm := fun _ => by simp
  ffpReadCand := fun _ => none
  δStar := 0
  hδStar := le_rfl
  ffpLink :=
    { stop_round_eq := fun i => by
        fin_cases i
        change mFfpNgStopProbAt (canonicalMFfpNgGameOfCfg (c2GapQd1Cfg m)).toGame _ _
          ⟨0, by decide⟩ = measProb _ _
        unfold mFfpNgStopProbAt FinDist.expect
        have hzero : ∀ ps : (Fin 1 → (c2GapTypes m).Pk) ×
              ((c2GapTypes m).SecretVec × (Fin 1 → (c2GapTypes m).Seed)),
            ∀ ψ : QState Bool,
            mFfpNgCheckProj (canonicalMFfpNgGameOfCfg (c2GapQd1Cfg m)).toGame
              (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
      stop_last_eq := by
        unfold mFfpNgStopProbAt FinDist.expect
        have hzero : ∀ ps : (Fin 1 → (c2GapTypes m).Pk) ×
              ((c2GapTypes m).SecretVec × (Fin 1 → (c2GapTypes m).Seed)),
            ∀ ψ : QState Bool,
            mFfpNgCheckProj (canonicalMFfpNgGameOfCfg (c2GapQd1Cfg m)).toGame
              (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero] }
  δInd := 0
  hFfpInd := by
    unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
    have hzero : ∀ ps : (Fin 1 → (c2GapTypes m).Pk) ×
          ((c2GapTypes m).SecretVec × (Fin 1 → (c2GapTypes m).Seed)),
        ∀ ψ : QState Bool,
        mFfpNgCheckProj (canonicalMFfpNgGameOfCfg (c2GapQd1Cfg m)).toGame
          (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
      ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
    rw [Fin.sum_univ_two]
    simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
  hFfpStart := by
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    simp only [Fin.val_zero, measProb]
    rw [dite_eq_left (show (0 : ℕ) < 1 by decide)]
    rw [RecordedHybridChain.realTailFrom]
    rw [dite_eq_right (show ¬ (0 + 1 : ℕ) < 1 by decide)]
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hsq : ‖coordProj {true}
        ((Real.sqrt ((2 ^ m : ℝ)⁻¹) : ℂ) • QState.basis true +
          (Real.sqrt (1 - (2 ^ m : ℝ)⁻¹) : ℂ) • QState.basis false)‖ ^ 2 = (2 ^ m : ℝ)⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp [coordProj_apply, QState.basis]
    exact hsq.symm
  hFfpEnd := by
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, LinearMap.id_apply, measProb]
    have hsq : ‖coordProj {true}
        ((Real.sqrt ((2 ^ m : ℝ)⁻¹) : ℂ) • QState.basis true +
          (Real.sqrt (1 - (2 ^ m : ℝ)⁻¹) : ℂ) • QState.basis false)‖ ^ 2 = (2 ^ m : ℝ)⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp [coordProj_apply, QState.basis]
    exact hsq.symm

/-- Exact witness values for `c2GapQd1Witness m`: `εTable13 = εTable32 = 1 - (2 ^ m : ℝ)⁻¹`. -/
theorem c2GapQd1_exact_table_witness (m : ℕ) (msgEnum : List (c2GapTypes m).Msg) (b : Bool) :
    (c2GapQd1Witness m msgEnum b).εTable13 = 1 - (2 ^ m : ℝ)⁻¹ ∧
    (c2GapQd1Witness m msgEnum b).εTable32 = 1 - (2 ^ m : ℝ)⁻¹ :=
  ⟨rfl, rfl⟩

end ForcedTableGap

/-! ## Section 4: Zero-projector `q_ss = 1` inhabitant of `ReducedLiveHop12Witness` -/

section Qss1Boundary

/-- Same query schedule (`[.H_ct, .H_ss, .H_KDF]`, so `q_ss = 1`) and unitaries as `r0SsKdfAdv`,
with output projector set to `0`. -/
noncomputable def r0SsKdfZeroProjAdv : InteractiveXiphosQAdv r0Types 1 1 0 Unit where
  sched := r0SsKdfAdv.sched
  initStateOf := r0SsKdfAdv.initStateOf
  initStateOf_norm := r0SsKdfAdv.initStateOf_norm
  blockUnitariesOf := r0SsKdfAdv.blockUnitariesOf
  blockUnitariesOf_unitary := r0SsKdfAdv.blockUnitariesOf_unitary
  queryExtractOf := r0SsKdfAdv.queryExtractOf
  outProjOf _ _ := 0
  outProjOf_isProj _ _ := ⟨by ext _ _; simp, fun _ _ => by simp⟩

/-- `r0SsKdfZeroProjAdv` has `q_ss = 1`, `q_div = 0`, and `q_pk = 0`. -/
theorem r0SsKdfZeroProjAdv_qRO :
    r0SsKdfZeroProjAdv.qRO .H_ss = 1 ∧
    r0SsKdfZeroProjAdv.qRO .H_div = 0 ∧
    r0SsKdfZeroProjAdv.qRO .H_pk = 0 :=
  ⟨r0SsKdfAdv_qRO_ss, r0SsKdfAdv_qRO_div, r0SsKdfAdv_qRO_pk⟩

/-- `interactiveProb` of `r0SsKdfZeroProjAdv` vanishes identically. -/
private theorem r0SsKdfZeroProjAdv_interactiveProb_eq_zero (pv : PublicView r0Types 1)
    (tbl : LiveTables r0Types 1) (O : Fin 0 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    interactiveProb (r0SsKdfZeroProjAdv.toInteractiveQAlg pv) tbl O = 0 := by
  unfold interactiveProb
  simp [measProb, r0SsKdfZeroProjAdv, InteractiveXiphosQAdv.toInteractiveQAlg]

/-- `probHonestGame1NoColl` vanishes for `r0SsKdfZeroProjAdv`. -/
private theorem r0SsKdfZeroProj_game1NoColl_eq_zero (b : Bool) :
    probHonestGame1NoColl r0M1Config r0SsKdfZeroProjAdv b = 0 := by
  unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
  have hz : ∀ smp hCt hPk hFO,
      (if pkHashNoColl r0M1Config smp hPk then
        interactiveProb (r0SsKdfZeroProjAdv.toInteractiveQAlg (honestView r0M1Config smp b))
          (smp.honestGame1Tables r0M1Config hCt hPk hFO)
          (fun _ => honestDecapOracle r0M1Config smp b hCt hPk hFO)
      else 0) = 0 := fun _ _ _ _ => by
    rw [r0SsKdfZeroProjAdv_interactiveProb_eq_zero, ite_self]
  simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]

/-- `probHonestGame2NoColl` vanishes for `r0SsKdfZeroProjAdv`. -/
private theorem r0SsKdfZeroProj_game2NoColl_eq_zero (msgEnum : List r0Types.Msg) (b : Bool) :
    probHonestGame2NoColl r0M1Config r0SsKdfZeroProjAdv msgEnum b = 0 := by
  unfold probHonestGame2NoColl honestFullAvg honestSampleAvg avgCtPkFo
  have hz : ∀ smp hCt hPk hFO,
      (if pkHashNoColl r0M1Config smp hPk then
        interactiveProb (r0SsKdfZeroProjAdv.toInteractiveQAlg (honestView r0M1Config smp b))
          (smp.honestGame1Tables r0M1Config hCt hPk hFO)
          (fun _ => liveSimOracleFull r0M1Config (fun j => (smp.pubKeys r0M1Config j).2)
            (smp.challengeCt r0M1Config) smp.hDiv hCt (smp.programHSs r0M1Config hCt) smp.hFb hPk
            (smp.programHFO r0M1Config hPk hFO) (smp.programHKdf r0M1Config) msgEnum)
      else 0) = 0 := fun _ _ _ _ => by
    rw [r0SsKdfZeroProjAdv_interactiveProb_eq_zero, ite_self]
  simp_rw [hz, Finset.sum_const_zero, zero_div, mul_zero, tsum_zero]

/-- `canonicalKdfProj` measurement probability vanishes identically for `r0SsKdfZeroProjAdv`. -/
private theorem r0SsKdfZeroProj_kdf_measProb_eq_zero (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf r0Types 1 → DecapQuery r0Types → U12Outcome r0Types.Note)
    (ctx : HonestCtxNoSs r0Types 1) (H : LiveKdfTbl r0Types 1) :
    measProb (canonicalKdfProj r0M1Config r0SsKdfZeroProjAdv b nonChalDecap ctx)
      (runQAlgBitVec (canonicalKdfAlg r0M1Config r0SsKdfZeroProjAdv b nonChalDecap ctx) H) = 0 := by
  unfold canonicalKdfProj canonicalKdfAlg
  split_ifs
  · exact (measProb_projectToSingleOracle_eq_interactiveProb
      (r0SsKdfZeroProjAdv.toInteractiveQAlg (honestView r0M1Config (ctx.withSs 0#1) b)) .H_KDF
      _ _ H).trans (r0SsKdfZeroProjAdv_interactiveProb_eq_zero _ _ _)
  · simp [measProb]

/-- Complete `ReducedLiveHop12Witness` inhabitant at `q_ss = 1, qD = 0` on `r0M1Config` /
`r0SsKdfZeroProjAdv`, with zero `hUnpub`, `εTable13`, and `εTable32` gaps. -/
noncomputable def r0SsKdfZeroProjWitness (msgEnum : List r0Types.Msg) (b : Bool) :
    ReducedLiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
      (State_ffp := Bool) (γ := 1) r0M1Config r0SsKdfZeroProjAdv msgEnum b where
  nonChalDecap := fun _ _ => .botStage1
  hUnpub := by
    rw [r0SsKdfZeroProj_game1NoColl_eq_zero]
    unfold reducedProbNoUnpub
    simp_rw [r0SsKdfZeroProj_kdf_measProb_eq_zero, Finset.sum_const_zero, zero_div, mul_zero,
      tsum_zero, sub_self, abs_zero]
    exact unpubDivError_nonneg _ _ _ _ _ _ _
  εFresh := 1
  hFresh := fun _ => (aeadFreshAcceptProb_mem_Icc _ _).2
  extSpecs := Fin.elim0
  extFinalSteps := []
  extProj := LinearMap.id
  extInit := 0
  extInit_norm := by simp
  extValid :=
    { hp_nn := by positivity
      hM := ⟨rfl, fun _ _ => rfl⟩
      hM_comm := fun r => Fin.elim0 r
      hpre_u := fun r => Fin.elim0 r
      hreal_u := fun r => Fin.elim0 r
      hdiag_u := fun r => Fin.elim0 r
      hfinal_u := IsUnitary.id
      hval_diff := fun r => Fin.elim0 r
      htwo := fun r => Fin.elim0 r
      hpre_valid := fun k => Fin.elim0 k
      hdiag_comm := fun k => Fin.elim0 k
      hfinal_valid := fun k => Fin.elim0 k }
  extQFO := fun k => Fin.elim0 k
  hExtStart := by
    unfold reducedProbGuarded
    refine ((tsum_congr fun ctx => ?_).trans tsum_zero).trans ?_
    · have hs : (∑ ss : r0Types.SharedSecret, ∑ hKdf : LiveKdfTbl r0Types 1,
          let smp := ctx.withSsKdf (r0M1Config.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl r0M1Config smp ctx.hPk then
            interactiveProb (r0SsKdfZeroProjAdv.toInteractiveQAlg (honestView r0M1Config smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => guardDiffEpkOracle (honestView r0M1Config smp b).challenge
                (canonicalDiffOtherDecap r0M1Config (fun _ _ => .botStage1) ctx))
          else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          dsimp only; rw [r0SsKdfZeroProjAdv_interactiveProb_eq_zero, ite_self]
      rw [hs, zero_div, mul_zero]
    · simp [hybridDiag, runHybrid, runHybridRange, runSuffixSteps, measProb]
  ffpChain :=
    { init := 0
      init_norm_le := by simp
      preStep := Fin.elim0
      R_X := Fin.elim0
      R_S := Fin.elim0
      postFinal := LinearMap.id
      outProj := coordProj {true}
      failPre := Fin.elim0
      failPost := Fin.elim0
      outProj_isProj := coordProj_isProj _
      failPre_isProj := fun i => Fin.elim0 i
      failPost_isProj := fun i => Fin.elim0 i
      preStep_contr := fun i => Fin.elim0 i
      R_X_contr := fun i => Fin.elim0 i
      R_S_contr := fun i => Fin.elim0 i
      postFinal_contr := IsContraction.id
      outProj_comm_failPost := fun i => Fin.elim0 i
      postFinal_comm_failPost := fun i => Fin.elim0 i
      preStep_comm_failPost := fun i => Fin.elim0 i
      R_X_comm_failPost := fun i => Fin.elim0 i
      failPost_R_X := fun i => Fin.elim0 i
      failPost_R_S := fun i => Fin.elim0 i
      round_agree := fun i => Fin.elim0 i }
  ffpInit := fun _ => 0
  ffpInit_norm := fun _ => by simp
  ffpPreStep := fun _ => Fin.elim0
  ffpPreStep_contr := fun _ i => Fin.elim0 i
  ffpRS := fun _ => Fin.elim0
  ffpRS_contr := fun _ i => Fin.elim0 i
  ffpLastState := fun _ => 0
  ffpLastState_norm := fun _ => by simp
  ffpReadCand := fun _ => none
  δStar := 0
  hδStar := le_rfl
  ffpLink :=
    { stop_round_eq := fun i => Fin.elim0 i
      stop_last_eq := by
        unfold mFfpNgStopProbAt FinDist.expect
        refine Finset.sum_eq_zero fun ps _ => ?_
        dsimp only [mkSecretFreeMFfpNgAdv]
        rw [dite_eq_right (show ¬ (Fin.last 0).val < 0 by decide)]
        have h0 : measProb (mFfpNgCheckProj (canonicalMFfpNgGameOfCfg r0M1Config).toGame
            (fun _ => none) ps.1 ps.2) (0 : QState Bool) = 0 := by
          simp [measProb]
        rw [h0, mul_zero] }
  δInd := 0
  hFfpInd := by
    unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
    rw [Fin.sum_univ_one]
    refine le_of_eq (div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun ps _ => ?_)))
    dsimp only [mkSecretFreeMFfpNgAdv]
    rw [dite_eq_right (show ¬ (0 : Fin 1).val < 0 by decide)]
    rw [show measProb _ (0 : QState Bool) = 0 by simp [measProb], mul_zero]
  hFfpStart := by
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    simp [hybridRecord, runHybrid, runHybridRange, runSuffixSteps, measProb]

/-- **Exact boundary of `ReducedLiveHop12Witness.hUnpub` at `q_ss = 1`.** Exhibits a complete
`ReducedLiveHop12Witness` inhabitant on `r0M1Config` / `r0SsKdfZeroProjAdv` (`q_ss = 1, qD = 0`,
`γ = 1`) with `hUnpub` gap `0`, `εTable13 = 0`, and `εTable32 = 0`, showing that
`reducedLiveHop12_q0_qss1_isEmpty` does not refute all `q_ss = 1` adversaries. -/
theorem reducedLiveHop12_q0_qss1_zeroProj_witness_exists
    (msgEnum : List r0Types.Msg) (b : Bool) :
    ∃ R : ReducedLiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
        (State_ffp := Bool) (γ := 1) r0M1Config r0SsKdfZeroProjAdv msgEnum b,
      r0SsKdfZeroProjAdv.qRO .H_ss = 1 ∧
      |probHonestGame1NoColl r0M1Config r0SsKdfZeroProjAdv b -
        reducedProbNoUnpub r0M1Config r0SsKdfZeroProjAdv b R.nonChalDecap| = 0 ∧
      unpubDivError 1 (r0SsKdfZeroProjAdv.qRO .H_div) (r0SsKdfZeroProjAdv.qRO .H_pk)
        0 (2 ^ 1) (2 ^ 1) 1 = 0 ∧
      R.εTable13 = 0 ∧
      R.εTable32 = 0 := by
  refine ⟨r0SsKdfZeroProjWitness msgEnum b, r0SsKdfAdv_qRO_ss, ?_, ?_, ?_, ?_⟩
  · rw [r0SsKdfZeroProj_game1NoColl_eq_zero]
    unfold reducedProbNoUnpub
    simp_rw [r0SsKdfZeroProj_kdf_measProb_eq_zero, Finset.sum_const_zero, zero_div, mul_zero,
      tsum_zero, sub_self, abs_zero]
  · change unpubDivError 1 (r0SsKdfAdv.qRO .H_div) (r0SsKdfAdv.qRO .H_pk) 0 (2 ^ 1) (2 ^ 1) 1 = 0
    rw [r0SsKdfAdv_qRO_div, r0SsKdfAdv_qRO_pk]
    unfold unpubDivError; norm_num
  · unfold ReducedLiveHop12Witness.εTable13 reducedProbKdfGuard reducedProbSameStart
    have hz1 : (∑' ctx : HonestCtxNoSs r0Types 1,
        (honestCtxNoSsDist r0M1Config ctx).toReal *
          measProb (canonicalKdfProj r0M1Config r0SsKdfZeroProjAdv b
            (r0SsKdfZeroProjWitness msgEnum b).nonChalDecap ctx)
            (runQAlgBitVec (canonicalKdfAlg r0M1Config r0SsKdfZeroProjAdv b
              (r0SsKdfZeroProjWitness msgEnum b).nonChalDecap ctx) ctx.hKdf)) = 0 :=
      (tsum_congr fun ctx => by rw [r0SsKdfZeroProj_kdf_measProb_eq_zero, mul_zero]).trans tsum_zero
    have hz2 : (∑' ctx : HonestCtxNoK r0Types 1,
        (honestCtxNoKDist r0M1Config ctx).toReal *
          ((∑ kStar : r0Types.AeadKey,
            have smp := ctx.withK (r0M1Config.codec.toAeadKeyEquiv.symm kStar)
            have qStar : DecapQuery r0Types :=
              ⟨r0M1Config.epkStar, r0M1Config.alg.aeadEncrypt kStar (r0M1Config.challengePt b),
                smp.challengeCt r0M1Config⟩
            have pv : PublicView r0Types 1 :=
              ⟨r0M1Config.diversifiers, fun j => (smp.pubKeys r0M1Config j).2,
                r0M1Config.ivkC, qStar⟩
            if pkHashNoColl r0M1Config smp ctx.hPk then
              interactiveProb (r0SsKdfZeroProjAdv.toInteractiveQAlg pv)
                (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                (fun _ => canonicalIntRealDecap r0M1Config b
                  (canonicalIntOtherDecap r0M1Config b
                    (r0SsKdfZeroProjWitness msgEnum b).nonChalDecap) ctx kStar)
            else 0) / (Fintype.card r0Types.AeadKey : ℝ))) = 0 := by
      refine (tsum_congr fun ctx => ?_).trans tsum_zero
      have hs : (∑ kStar : r0Types.AeadKey,
          have smp := ctx.withK (r0M1Config.codec.toAeadKeyEquiv.symm kStar)
          have qStar : DecapQuery r0Types :=
            ⟨r0M1Config.epkStar, r0M1Config.alg.aeadEncrypt kStar (r0M1Config.challengePt b),
              smp.challengeCt r0M1Config⟩
          have pv : PublicView r0Types 1 :=
            ⟨r0M1Config.diversifiers, fun j => (smp.pubKeys r0M1Config j).2,
              r0M1Config.ivkC, qStar⟩
          if pkHashNoColl r0M1Config smp ctx.hPk then
            interactiveProb (r0SsKdfZeroProjAdv.toInteractiveQAlg pv)
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => canonicalIntRealDecap r0M1Config b
                (canonicalIntOtherDecap r0M1Config b
                  (r0SsKdfZeroProjWitness msgEnum b).nonChalDecap) ctx kStar)
          else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by
          dsimp only; rw [r0SsKdfZeroProjAdv_interactiveProb_eq_zero, ite_self]
      rw [hs, zero_div, mul_zero]
    rw [hz1, hz2]
    norm_num
  · unfold ReducedLiveHop12Witness.εTable32
    rw [r0SsKdfZeroProj_game2NoColl_eq_zero]
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    rw [dite_eq_right (show ¬ (Fin.last 0).val < 0 by decide)]
    change |measProb (coordProj {true}) (0 : QState Bool) - 0| = 0
    simp [measProb]

end Qss1Boundary

end Xiphos.QROM
