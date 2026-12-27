module

public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model

@[expose] public section

/-!
# Game 0 → Game 1: Decoupling diversified and fallback matrix seeds

This module formalizes the **Game 0 → Game 1** hop of the `M`-diversifier IND-CCA2 + U-12
reduction for Xiphos (`docs/draft-str4d-xiphos.md`).

In Game 0, diversified matrix seeds are derived as `rho_d = H_div(mat_seed, d)` and implicit
rejection fallback seeds as `dummy_mat_seed = H_fb(z, cth)`. In Game 1, both secret-keyed slices
are replaced with independent uniform seeds `rhoIndep : T.Div → T.Seed` and
`fbIndep : T.CtHash → T.Seed` decoupled from the public random oracles `H_div` and `H_fb`.

## Reduction form and what is proven

We follow the breaks-as-computed-data discipline:

* `Game01Break`: non-fabricable break data certifying an explicit query to `H_div` carrying the
  secret `matSeed`, or an explicit query to `H_fb` carrying the secret `z`, inside the run's query
  list. No witness can inhabit `Game01Break` on an empty query list (`Game01Break.not_nil`).
* `game01Reduction`: a computable plain `def` (pin-ready for `assert_computable +choice`, with
  `Classical.choice` entering only via erased `XiphosTypes` fields) that extracts a `Game01Break`
  whenever a fixed-table run distinguishes the Game 0 patched tables (`patchTables`) from Game 1
  tables `O`.
* `runRandom_identical_until_bad_le`: general identical-until-bad coupling for
  `MultiOracleComp.runRandom` over any two initial logs agreeing outside a bad key set `K`.
* `game01_bad_prob_le` and `game01_hop_prob_le`: over uniform independent `(matSeed, z)` and
  random oracles, an adversary with budget `q` hits `Game01Break` — and hence distinguishes Game 0
  from Game 1 — with probability at most `(q .H_div + q .H_fb) / Fintype.card T.Seed`.
* `game01_hop_prob_le_256`: specialization to 256-bit seeds (`Fintype.card T.Seed = 2 ^ 256`) and
  `q .H_div, q .H_fb ≤ qH`, giving the concrete bound `2 * qH / 2 ^ 256`.
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle
open scoped ENNReal

/-! ## Patched oracle tables for fixed-table coupling -/

/-- Patch oracle tables `O` on the secret-keyed slices `H_div(matSeed, ·)` and `H_fb(z, ·)` to
return `rhoIndep` and `fbIndep`, leaving every other query unchanged. -/
def patchTables {T : XiphosTypes} (O : (xiphosOracleSpec T).Tables) (matSeed z : T.Seed)
    (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed) :
    (xiphosOracleSpec T).Tables
  | .H_div, (ms, d) => if ms = matSeed then rhoIndep d else O .H_div (ms, d)
  | .H_fb, (z', cth) => if z' = z then fbIndep cth else O .H_fb (z', cth)
  | .H_ct, ct => O .H_ct ct
  | .H_ss, x => O .H_ss x
  | .H_pk, pk => O .H_pk pk
  | .H_FO, x => O .H_FO x
  | .H_KDF, x => O .H_KDF x

/-- On the secret `matSeed`, `patchTables` returns the independent diversified seed `rhoIndep d`. -/
@[simp] theorem patchTables_H_div_self {T : XiphosTypes} (O : (xiphosOracleSpec T).Tables)
    (matSeed z : T.Seed) (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed) (d : T.Div) :
    patchTables O matSeed z rhoIndep fbIndep .H_div (matSeed, d) = rhoIndep d := by
  dsimp only [patchTables]
  exact ite_eq_left rfl

/-- On the secret `z`, `patchTables` returns the independent fallback seed `fbIndep cth`. -/
@[simp] theorem patchTables_H_fb_self {T : XiphosTypes} (O : (xiphosOracleSpec T).Tables)
    (matSeed z : T.Seed) (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (cth : T.CtHash) :
    patchTables O matSeed z rhoIndep fbIndep .H_fb (z, cth) = fbIndep cth := by
  dsimp only [patchTables]
  exact ite_eq_left rfl

/-- Under `patchTables`, the Game 0 public view coincides identically with the Game 1 public view
built from `rhoIndep`. -/
theorem game0_publicView_patchTables {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (O : (xiphosOracleSpec T).Tables) (st : Game0State T M)
    (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed) :
    st.publicView alg (patchTables O st.matSeed st.fallbackSecret rhoIndep fbIndep) =
      { diversifiers := st.diversifiers
        pubKeys := fun j => alg.derivePk st.secretVec (rhoIndep (st.diversifiers j))
        ivkC := st.ivkC
        challenge := st.challenge } := by
  simp [Game0State.publicView, patchTables_H_div_self]

/-- Under `patchTables`, Game 0 `decapU12With` agrees identically with Game 1 `decapU12With` on
unpatched tables `O`, because `H_ct`, `H_ss`, `H_KDF`, `H_pk`, and `H_FO` are unchanged while
`H_div(matSeed, ·)` evaluates to `rhoIndep`. -/
theorem game0_decapU12_patchTables {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (matSeed z : T.Seed) (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T) :
    decapU12With alg s
        (fun d => patchTables O matSeed z rhoIndep fbIndep .H_div (matSeed, d))
        ivkC (patchTables O matSeed z rhoIndep fbIndep) q =
      decapU12With alg s rhoIndep ivkC O q := by
  simp [decapU12With, patchTables]

/-! ## Non-fabricable break data and computable reduction -/

/-- Explicit preimage-hit break certifying that a run queried either `H_div` with the secret
`matSeed` or `H_fb` with the secret `z`. Membership in `queries` prevents standalone fabrication
without an actual matching query. -/
inductive Game01Break (T : XiphosTypes) (matSeed z : T.Seed)
    (queries : List (xiphosOracleSpec T).Query) where
  /-- An `H_div` query in `queries` carried the secret `matSeed`. -/
  | divSeedHit (d : T.Div) (mem : ⟨.H_div, (matSeed, d)⟩ ∈ queries)
  /-- An `H_fb` query in `queries` carried the secret `z`. -/
  | fbSeedHit (cth : T.CtHash) (mem : ⟨.H_fb, (z, cth)⟩ ∈ queries)

/-- A `Game01Break` among `queries` lifts to any larger query list containing `queries`. -/
def Game01Break.mono {T : XiphosTypes} {matSeed z : T.Seed}
    {queries queries' : List (xiphosOracleSpec T).Query}
    (b : Game01Break T matSeed z queries) (h : queries ⊆ queries') :
    Game01Break T matSeed z queries' :=
  match b with
  | .divSeedHit d mem => .divSeedHit d (h mem)
  | .fbSeedHit cth mem => .fbSeedHit cth (h mem)

/-- Non-fabricability sanity check: no witness inhabits `Game01Break` on an empty query list. -/
theorem Game01Break.not_nil (T : XiphosTypes) (matSeed z : T.Seed) :
    IsEmpty (Game01Break T matSeed z []) :=
  ⟨fun b => by cases b with | divSeedHit _ h => cases h | fbSeedHit _ h => cases h⟩

/-- **Game 0 → Game 1 computable reduction.** Given any computation `A` whose fixed-table output
under the Game 0 patched tables differs from its output under unpatched Game 1 tables `O`,
computably extracts a `Game01Break` from `A.queries O`. -/
def game01Reduction {T : XiphosTypes} {α : Type}
    (A : MultiOracleComp (xiphosOracleSpec T) α)
    (O : (xiphosOracleSpec T).Tables)
    (matSeed z : T.Seed)
    (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (hne : A.runTables (patchTables O matSeed z rhoIndep fbIndep) ≠ A.runTables O) :
    Game01Break T matSeed z (A.queries O) :=
  match A, hne with
  | .pure _, hne => absurd rfl hne
  | .query .H_div (ms, d) k, hne =>
    if hms : ms = matSeed then
      .divSeedHit d (by subst hms; exact List.mem_cons_self)
    else
      let hne' : (k (O .H_div (ms, d))).runTables (patchTables O matSeed z rhoIndep fbIndep) ≠
          (k (O .H_div (ms, d))).runTables O := by
        simpa [MultiOracleComp.runTables, patchTables, hms] using hne
      (game01Reduction (k (O .H_div (ms, d))) O matSeed z rhoIndep fbIndep hne').mono
        (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_fb (z', cth) k, hne =>
    if hz : z' = z then
      .fbSeedHit cth (by subst hz; exact List.mem_cons_self)
    else
      let hne' : (k (O .H_fb (z', cth))).runTables (patchTables O matSeed z rhoIndep fbIndep) ≠
          (k (O .H_fb (z', cth))).runTables O := by
        simpa [MultiOracleComp.runTables, patchTables, hz] using hne
      (game01Reduction (k (O .H_fb (z', cth))) O matSeed z rhoIndep fbIndep hne').mono
        (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_ct ct k, hne =>
    let hne' : (k (O .H_ct ct)).runTables (patchTables O matSeed z rhoIndep fbIndep) ≠
        (k (O .H_ct ct)).runTables O := by
      simpa [MultiOracleComp.runTables, patchTables] using hne
    (game01Reduction (k (O .H_ct ct)) O matSeed z rhoIndep fbIndep hne').mono
      (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_ss x k, hne =>
    let hne' : (k (O .H_ss x)).runTables (patchTables O matSeed z rhoIndep fbIndep) ≠
        (k (O .H_ss x)).runTables O := by
      simpa [MultiOracleComp.runTables, patchTables] using hne
    (game01Reduction (k (O .H_ss x)) O matSeed z rhoIndep fbIndep hne').mono
      (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_pk pk k, hne =>
    let hne' : (k (O .H_pk pk)).runTables (patchTables O matSeed z rhoIndep fbIndep) ≠
        (k (O .H_pk pk)).runTables O := by
      simpa [MultiOracleComp.runTables, patchTables] using hne
    (game01Reduction (k (O .H_pk pk)) O matSeed z rhoIndep fbIndep hne').mono
      (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_FO x k, hne =>
    let hne' : (k (O .H_FO x)).runTables (patchTables O matSeed z rhoIndep fbIndep) ≠
        (k (O .H_FO x)).runTables O := by
      simpa [MultiOracleComp.runTables, patchTables] using hne
    (game01Reduction (k (O .H_FO x)) O matSeed z rhoIndep fbIndep hne').mono
      (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_KDF x k, hne =>
    let hne' : (k (O .H_KDF x)).runTables (patchTables O matSeed z rhoIndep fbIndep) ≠
        (k (O .H_KDF x)).runTables O := by
      simpa [MultiOracleComp.runTables, patchTables] using hne
    (game01Reduction (k (O .H_KDF x)) O matSeed z rhoIndep fbIndep hne').mono
      (List.subset_cons_of_subset _ (List.Subset.refl _))

/-- Contrapositive of `game01Reduction`: when no `Game01Break` occurs in `A.queries O`, the
patched Game 0 run and unpatched Game 1 run produce identical results. -/
theorem game01_eq_of_no_break {T : XiphosTypes} {α : Type}
    (A : MultiOracleComp (xiphosOracleSpec T) α)
    (O : (xiphosOracleSpec T).Tables)
    (matSeed z : T.Seed)
    (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (hno : IsEmpty (Game01Break T matSeed z (A.queries O))) :
    A.runTables (patchTables O matSeed z rhoIndep fbIndep) = A.runTables O := by
  by_contra hne
  exact hno.false (game01Reduction A O matSeed z rhoIndep fbIndep hne)

/-! ## General `runRandom` log bounds and identical-until-bad coupling -/

section RunRandomHelpers

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α : Type*}

/-- Every key already in `log` remains in the final log of any outcome in `(A.runRandom log).support`. -/
theorem runRandom_log_subset {A : MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) : log ⊆ log' := by
  induction A generalizing log with
  | pure b =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact List.Subset.refl _
  | query i t k ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · exact ih _ h
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact (List.cons_subset.mp (ih r hr)).2

/-- A run with budget `q` increases `log.count j` by at most `q j` for every oracle `j`. -/
theorem runRandom_log_count_le {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q)
    {log log' : spec.Log} {a : α} (h : (a, log') ∈ (A.runRandom log).support) (j : ι) :
    log'.count j ≤ log.count j + q j := by
  induction hq generalizing log with
  | pure b q =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact Nat.le_add_right _ _
  | @query i t k q _ ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · have hle := ih _ h
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; omega
      · rwa [Function.update_of_ne hj]
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hle := ih r hr
      simp only [OracleSpec.Log.count, List.countP_cons] at hle ⊢
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, decide_true, ↓reduceIte] at hle ⊢; omega
      · have hne : i ≠ j := hj.symm
        simp only [Function.update_of_ne hj, hne, decide_false, Bool.false_eq_true, ↓reduceIte,
          add_zero] at hle ⊢
        exact hle

/-- Every outer-measure value of a `PMF` is at most `1`. -/
private theorem pmf_toOuterMeasure_le_one {β : Type*} (p : PMF β) (s : Set β) :
    p.toOuterMeasure s ≤ 1 :=
  (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le

/-- **Identical-until-bad coupling for `runRandom` (both directions).** If `log₀` and `log₁` agree
on every query outside `K`, then the probabilities of any event `E` under `A.runRandom log₀` and
`A.runRandom log₁` differ by at most the probability that `A.runRandom log₁` queries some key in
`K`. -/
theorem runRandom_identical_until_bad_le {A : MultiOracleComp spec α}
    {K : Set spec.Query} {log₀ log₁ : spec.Log}
    (hagree : ∀ x, x ∉ K → log₀.dlookup x = log₁.dlookup x) (E : Set α) :
    (A.runRandom log₀).toOuterMeasure {y | y.1 ∈ E} ≤
        (A.runRandom log₁).toOuterMeasure {y | y.1 ∈ E} +
        (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
    (A.runRandom log₁).toOuterMeasure {y | y.1 ∈ E} ≤
        (A.runRandom log₀).toOuterMeasure {y | y.1 ∈ E} +
        (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction A generalizing log₀ log₁ with
  | pure a =>
    simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right le_rfl, le_add_right le_rfl⟩
  | query i t k ih =>
    by_cases hK : (⟨i, t⟩ : spec.Query) ∈ K
    · -- Querying a key in `K` places it in the final log of `runRandom log₁` with probability `1`.
      have hone : ((MultiOracleComp.query i t k).runRandom log₁).toOuterMeasure
          {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff]
        rintro ⟨a, log'⟩ hsupp
        refine ⟨⟨i, t⟩, hK, ?_⟩
        rw [MultiOracleComp.runRandom] at hsupp
        split at hsupp
        · rename_i r hr
          exact List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hr))
        · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
          exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
      rw [hone]
      exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
        (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
    · -- Outside `K`, both logs agree on `⟨i, t⟩`, so both branches take the same transition.
      have hlook := hagree ⟨i, t⟩ hK
      simp only [MultiOracleComp.runRandom]
      rw [hlook]
      cases h : log₁.dlookup ⟨i, t⟩ with
      | some r => exact ih r hagree
      | none =>
        have hagree' (r : spec.range i) : ∀ x, x ∉ K →
            (⟨⟨i, t⟩, r⟩ :: log₀).dlookup x = (⟨⟨i, t⟩, r⟩ :: log₁).dlookup x := by
          intro x hx
          by_cases hxt : x = ⟨i, t⟩
          · subst hxt; simp
          · simp [List.dlookup, hagree x hx]
        have hstep (r : spec.range i) := ih r (hagree' r)
        set U := uniform (spec.range i)
        constructor
        · calc (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₀)).toOuterMeasure {y | y.1 ∈ E}
              = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₀)).toOuterMeasure {y | y.1 ∈ E} :=
                PMF.toOuterMeasure_bind_apply ..
            _ ≤ ∑' r, (U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure {y | y.1 ∈ E} +
                U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
                  {y | ∃ x ∈ K, x ∈ y.2.keys}) := by
                refine ENNReal.tsum_le_tsum fun r => ?_
                rw [← mul_add]
                have h1 := (hstep r).1
                gcongr
            _ = (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure {y | y.1 ∈ E} +
                (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
                  {y | ∃ x ∈ K, x ∈ y.2.keys} := by
                rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_bind_apply,
                  ← PMF.toOuterMeasure_bind_apply]
        · calc (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure {y | y.1 ∈ E}
              = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure {y | y.1 ∈ E} :=
                PMF.toOuterMeasure_bind_apply ..
            _ ≤ ∑' r, (U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₀)).toOuterMeasure {y | y.1 ∈ E} +
                U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
                  {y | ∃ x ∈ K, x ∈ y.2.keys}) := by
                refine ENNReal.tsum_le_tsum fun r => ?_
                rw [← mul_add]
                have h2 := (hstep r).2
                gcongr
            _ = (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₀)).toOuterMeasure {y | y.1 ∈ E} +
                (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
                  {y | ∃ x ∈ K, x ∈ y.2.keys} := by
                rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_bind_apply,
                  ← PMF.toOuterMeasure_bind_apply]

end RunRandomHelpers

/-! ## Probabilistic Game 0 → Game 1 bounds -/

/-- The secret-keyed oracle queries where Game 0 and Game 1 differ: any `H_div` query carrying
`matSeed` or any `H_fb` query carrying `z`. -/
def Game01BadKeys (T : XiphosTypes) (matSeed z : T.Seed) : Set (xiphosOracleSpec T).Query :=
  {x | (∃ d, x = ⟨.H_div, (matSeed, d)⟩) ∨ (∃ cth, x = ⟨.H_fb, (z, cth)⟩)}

/-- Predicate asserting that `log` contains a query in `Game01BadKeys T matSeed z`. -/
def HasGame01Hit {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) (matSeed z : T.Seed) : Prop :=
  ∃ x ∈ Game01BadKeys T matSeed z, x ∈ log.keys

/-- Distinct `matSeed` values appearing in `H_div` queries of `log` number at most `log.count .H_div`. -/
theorem ncard_divSeeds_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({ms : T.Seed | ∃ d, ⟨.H_div, (ms, d)⟩ ∈ log.keys}).ncard ≤ log.count .H_div := by
  induction log with
  | nil => simp [OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    simp only [OracleSpec.Log.count, List.countP_cons, List.keys_cons, List.mem_cons]
    cases j with
    | H_div =>
      obtain ⟨ms₀, d₀⟩ := x
      simp only [decide_true, ↓reduceIte]
      have hsub : {ms : T.Seed | ∃ d, (⟨.H_div, (ms, d)⟩ : (xiphosOracleSpec T).Query) =
            ⟨.H_div, (ms₀, d₀)⟩ ∨ ⟨.H_div, (ms, d)⟩ ∈ log.keys} ⊆
          insert ms₀ {ms : T.Seed | ∃ d, ⟨.H_div, (ms, d)⟩ ∈ log.keys} := by
        rintro ms ⟨d, h | h⟩
        · cases h; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨d, h⟩
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ih 1))
    | H_ct | H_ss | H_fb | H_pk | H_FO | H_KDF =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      refine (Set.ncard_le_ncard ?_).trans ih
      rintro ms ⟨d, h | h⟩
      · cases h
      · exact ⟨d, h⟩

/-- Distinct `z` values appearing in `H_fb` queries of `log` number at most `log.count .H_fb`. -/
theorem ncard_fbSeeds_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({z : T.Seed | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ log.keys}).ncard ≤ log.count .H_fb := by
  induction log with
  | nil => simp [OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    simp only [OracleSpec.Log.count, List.countP_cons, List.keys_cons, List.mem_cons]
    cases j with
    | H_fb =>
      obtain ⟨z₀, cth₀⟩ := x
      simp only [decide_true, ↓reduceIte]
      have hsub : {z : T.Seed | ∃ cth, (⟨.H_fb, (z, cth)⟩ : (xiphosOracleSpec T).Query) =
            ⟨.H_fb, (z₀, cth₀)⟩ ∨ ⟨.H_fb, (z, cth)⟩ ∈ log.keys} ⊆
          insert z₀ {z : T.Seed | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ log.keys} := by
        rintro z ⟨cth, h | h⟩
        · cases h; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨cth, h⟩
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ih 1))
    | H_div | H_ct | H_ss | H_pk | H_FO | H_KDF =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      refine (Set.ncard_le_ncard ?_).trans ih
      rintro z ⟨cth, h | h⟩
      · cases h
      · exact ⟨cth, h⟩

/-- For any fixed query log `log`, uniform independent `(matSeed, z)` hits `log` with probability
at most `(log.count .H_div + log.count .H_fb) / Fintype.card T.Seed`. -/
theorem game01_hit_of_log_prob_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ((uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z => PMF.pure (matSeed, z)).toOuterMeasure
      {p | HasGame01Hit log p.1 p.2} ≤
    (log.count .H_div + log.count .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
  let Sdiv : Set T.Seed := {ms | ∃ d, ⟨.H_div, (ms, d)⟩ ∈ log.keys}
  let Sfb : Set T.Seed := {z | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ log.keys}
  have hsub : {p : T.Seed × T.Seed | HasGame01Hit log p.1 p.2} ⊆
      {p | p.1 ∈ Sdiv} ∪ {p | p.2 ∈ Sfb} := by
    rintro ⟨ms, z⟩ ⟨x, (⟨d, rfl⟩ | ⟨cth, rfl⟩), hmem⟩
    · exact Or.inl ⟨d, hmem⟩
    · exact Or.inr ⟨cth, hmem⟩
  let P := (uniform T.Seed).bind fun matSeed =>
    (uniform T.Seed).bind fun z => PMF.pure (matSeed, z)
  have hP1 : P.toOuterMeasure {p | p.1 ∈ Sdiv} = (uniform T.Seed).toOuterMeasure Sdiv := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ms => ?_
    rw [PMF.toOuterMeasure_bind_apply]
    by_cases hms : ms ∈ Sdiv
    · have hinner : ∀ z : T.Seed, (PMF.pure (ms, z)).toOuterMeasure {p | p.1 ∈ Sdiv} = 1 :=
        fun z => by rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (show (ms, z) ∈ {p | p.1 ∈ Sdiv} from hms)]
      simp_rw [hinner, mul_one, (uniform T.Seed).tsum_coe, mul_one, Set.indicator_of_mem hms]
    · have hinner : ∀ z : T.Seed, (PMF.pure (ms, z)).toOuterMeasure {p | p.1 ∈ Sdiv} = 0 :=
        fun z => by rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (show (ms, z) ∉ {p | p.1 ∈ Sdiv} from hms)]
      simp_rw [hinner, mul_zero, tsum_zero, mul_zero, Set.indicator_of_notMem hms]
  have hP2 : P.toOuterMeasure {p | p.2 ∈ Sfb} = (uniform T.Seed).toOuterMeasure Sfb := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hinner (ms : T.Seed) :
        ((uniform T.Seed).bind fun z => PMF.pure (ms, z)).toOuterMeasure {p | p.2 ∈ Sfb} =
          (uniform T.Seed).toOuterMeasure Sfb := by
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun z => ?_
      by_cases hz : z ∈ Sfb
      · rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (show (ms, z) ∈ {p | p.2 ∈ Sfb} from hz),
          mul_one, Set.indicator_of_mem hz]
      · rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (show (ms, z) ∉ {p | p.2 ∈ Sfb} from hz),
          mul_zero, Set.indicator_of_notMem hz]
    simp_rw [hinner, ENNReal.tsum_mul_right, (uniform T.Seed).tsum_coe, one_mul]
  calc P.toOuterMeasure {p | HasGame01Hit log p.1 p.2}
      ≤ P.toOuterMeasure ({p | p.1 ∈ Sdiv} ∪ {p | p.2 ∈ Sfb}) :=
        P.toOuterMeasure.mono hsub
    _ ≤ P.toOuterMeasure {p | p.1 ∈ Sdiv} + P.toOuterMeasure {p | p.2 ∈ Sfb} :=
        MeasureTheory.measure_union_le _ _
    _ = (uniform T.Seed).toOuterMeasure Sdiv + (uniform T.Seed).toOuterMeasure Sfb := by
        rw [hP1, hP2]
    _ = (Sdiv.ncard : ℝ≥0∞) / Fintype.card T.Seed + (Sfb.ncard : ℝ≥0∞) / Fintype.card T.Seed := by
        rw [uniform_apply_set, uniform_apply_set]
    _ = ((Sdiv.ncard : ℝ≥0∞) + (Sfb.ncard : ℝ≥0∞)) / Fintype.card T.Seed := by
        rw [ENNReal.add_div]
    _ ≤ (log.count .H_div + log.count .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
        gcongr
        · exact_mod_cast ncard_divSeeds_le log
        · exact_mod_cast ncard_fbSeeds_le log

/-- **Game 0 → Game 1 bad-event bound.** For any Game 1 computation `A` with query budget `q`, the
probability over random oracles and independent uniform `(matSeed, z)` that `A` queries `H_div` at
`matSeed` or `H_fb` at `z` is at most `(q .H_div + q .H_fb) / Fintype.card T.Seed`. -/
theorem game01_bad_prob_le {T : XiphosTypes} {α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : A.QueryBound q) :
    ((A.runRandom []).bind fun y =>
      (uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z => PMF.pure (y, matSeed, z)).toOuterMeasure
      {w | HasGame01Hit w.1.2 w.2.1 w.2.2} ≤
    (q .H_div + q .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
  let B : ℝ≥0∞ := (q .H_div + q .H_fb : ℝ≥0∞) / Fintype.card T.Seed
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' y, (A.runRandom []) y *
        ((uniform T.Seed).bind fun matSeed =>
          (uniform T.Seed).bind fun z => PMF.pure (y, matSeed, z)).toOuterMeasure
          {w | HasGame01Hit w.1.2 w.2.1 w.2.2}
      ≤ ∑' y, (A.runRandom []) y * B := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        by_cases hy : y ∈ (A.runRandom []).support
        · have hdiv : y.2.count .H_div ≤ q .H_div := by
            simpa [OracleSpec.Log.count] using runRandom_log_count_le hq hy .H_div
          have hfb : y.2.count .H_fb ≤ q .H_fb := by
            simpa [OracleSpec.Log.count] using runRandom_log_count_le hq hy .H_fb
          have hmap : ((uniform T.Seed).bind fun matSeed =>
              (uniform T.Seed).bind fun z => PMF.pure (y, matSeed, z)).toOuterMeasure
              {w | HasGame01Hit w.1.2 w.2.1 w.2.2} =
            ((uniform T.Seed).bind fun matSeed =>
              (uniform T.Seed).bind fun z => PMF.pure (matSeed, z)).toOuterMeasure
              {p | HasGame01Hit y.2 p.1 p.2} := by
            simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
            rfl
          rw [hmap]
          have hbound : ((uniform T.Seed).bind fun matSeed =>
              (uniform T.Seed).bind fun z => PMF.pure (matSeed, z)).toOuterMeasure
              {p | HasGame01Hit y.2 p.1 p.2} ≤ B :=
            (game01_hit_of_log_prob_le y.2).trans (by dsimp only [B]; gcongr)
          gcongr
        · have hzero : (A.runRandom []) y = 0 := by
            simpa [PMF.mem_support_iff] using hy
          simp [hzero]
    _ = B := by rw [ENNReal.tsum_mul_right, (A.runRandom []).tsum_coe, one_mul]

/-- **Game 0 → Game 1 distinguishing bound.** Let `initLog matSeed z` be any pre-populated Game 0
oracle log containing only secret-keyed entries inside `Game01BadKeys T matSeed z` (for example,
`H_div(matSeed, d_j) ↦ rho_j` for `j : Fin M` and `H_fb(z, cth) ↦ fb_cth`). Then for any
computation `A` with budget `q` and any event `E`, the Game 0 and Game 1 probabilities of `E`
differ by at most `(q .H_div + q .H_fb) / Fintype.card T.Seed` in both directions. -/
theorem game01_hop_prob_le {T : XiphosTypes} {α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : A.QueryBound q)
    (initLog : T.Seed → T.Seed → (xiphosOracleSpec T).Log)
    (hinit : ∀ matSeed z x, x ∉ Game01BadKeys T matSeed z → (initLog matSeed z).dlookup x = none)
    (E : Set α) :
    ((uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z => A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E} ≤
      (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} +
        (q .H_div + q .H_fb : ℝ≥0∞) / Fintype.card T.Seed ∧
    (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} ≤
      ((uniform T.Seed).bind fun matSeed =>
        (uniform T.Seed).bind fun z => A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E} +
        (q .H_div + q .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
  -- Helper: average the Game 1 bad-event probability over uniform `(matSeed, z)`.
  have hbad :
      ∑' matSeed, (uniform T.Seed) matSeed *
        ∑' z, (uniform T.Seed) z *
          (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 matSeed z} ≤
      (q .H_div + q .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
    have hswap :
        (∑' matSeed, (uniform T.Seed) matSeed *
          ∑' z, (uniform T.Seed) z *
            (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 matSeed z}) =
        ((A.runRandom []).bind fun y =>
          (uniform T.Seed).bind fun matSeed =>
          (uniform T.Seed).bind fun z => PMF.pure (y, matSeed, z)).toOuterMeasure
          {w | HasGame01Hit w.1.2 w.2.1 w.2.2} := by
      calc (∑' matSeed, (uniform T.Seed) matSeed *
              ∑' z, (uniform T.Seed) z *
                (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 matSeed z})
          = ∑' matSeed, ∑' z, ∑' y,
              (uniform T.Seed) matSeed * ((uniform T.Seed) z *
                {y | HasGame01Hit y.2 matSeed z}.indicator (A.runRandom []) y) := by
            refine tsum_congr fun matSeed => ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun z => ?_
            rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        _ = ∑' matSeed, ∑' y, ∑' z,
              (uniform T.Seed) matSeed * ((uniform T.Seed) z *
                {y | HasGame01Hit y.2 matSeed z}.indicator (A.runRandom []) y) := by
            refine tsum_congr fun matSeed => ENNReal.tsum_comm
        _ = ∑' y, ∑' matSeed, ∑' z,
              (uniform T.Seed) matSeed * ((uniform T.Seed) z *
                {y | HasGame01Hit y.2 matSeed z}.indicator (A.runRandom []) y) :=
            ENNReal.tsum_comm
        _ = ((A.runRandom []).bind fun y =>
              (uniform T.Seed).bind fun matSeed =>
              (uniform T.Seed).bind fun z => PMF.pure (y, matSeed, z)).toOuterMeasure
              {w | HasGame01Hit w.1.2 w.2.1 w.2.2} := by
            simp_rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
            refine tsum_congr fun y => ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun matSeed => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun z => ?_
            by_cases h : HasGame01Hit y.2 matSeed z
            · rw [Set.indicator_of_mem (show y ∈ {y | HasGame01Hit y.2 matSeed z} from h),
                ite_eq_left (show (y, matSeed, z) ∈ {w | HasGame01Hit w.1.2 w.2.1 w.2.2} from h)]
              ring
            · rw [Set.indicator_of_notMem (show y ∉ {y | HasGame01Hit y.2 matSeed z} from h),
                ite_eq_right (show (y, matSeed, z) ∉ {w | HasGame01Hit w.1.2 w.2.1 w.2.2} from h)]
              simp
    rw [hswap]
    exact game01_bad_prob_le hq
  have hstep (matSeed z : T.Seed) :=
    runRandom_identical_until_bad_le (A := A) (K := Game01BadKeys T matSeed z)
      (log₀ := initLog matSeed z) (log₁ := [])
      (fun x hx => by simp [hinit matSeed z x hx]) E
  constructor
  · calc ((uniform T.Seed).bind fun matSeed =>
          (uniform T.Seed).bind fun z => A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E}
        = ∑' matSeed, (uniform T.Seed) matSeed *
            ∑' z, (uniform T.Seed) z * (A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E} := by
          simp_rw [PMF.toOuterMeasure_bind_apply]
      _ ≤ ∑' matSeed, (uniform T.Seed) matSeed *
            ∑' z, (uniform T.Seed) z *
              ((A.runRandom []).toOuterMeasure {y | y.1 ∈ E} +
                (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 matSeed z}) := by
          refine ENNReal.tsum_le_tsum fun matSeed => ?_
          gcongr with z
          exact (hstep matSeed z).1
      _ = (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} +
            ∑' matSeed, (uniform T.Seed) matSeed *
              ∑' z, (uniform T.Seed) z *
                (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 matSeed z} := by
          simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
            (uniform T.Seed).tsum_coe, one_mul, mul_add, ENNReal.tsum_add,
            ENNReal.tsum_mul_right, (uniform T.Seed).tsum_coe, one_mul]
      _ ≤ _ := by gcongr
  · calc (A.runRandom []).toOuterMeasure {y | y.1 ∈ E}
        = ∑' matSeed, (uniform T.Seed) matSeed *
            ∑' z, (uniform T.Seed) z * (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} := by
          simp_rw [ENNReal.tsum_mul_right, (uniform T.Seed).tsum_coe, one_mul]
      _ ≤ ∑' matSeed, (uniform T.Seed) matSeed *
            ∑' z, (uniform T.Seed) z *
              ((A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E} +
                (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 matSeed z}) := by
          refine ENNReal.tsum_le_tsum fun matSeed => ?_
          gcongr with z
          exact (hstep matSeed z).2
      _ = ((uniform T.Seed).bind fun matSeed =>
            (uniform T.Seed).bind fun z => A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E} +
          ∑' matSeed, (uniform T.Seed) matSeed *
            ∑' z, (uniform T.Seed) z *
              (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 matSeed z} := by
          simp_rw [mul_add, ENNReal.tsum_add, mul_add, ENNReal.tsum_add,
            PMF.toOuterMeasure_bind_apply]
      _ ≤ _ := by gcongr

/-- **Game 0 → Game 1 concrete 256-bit bound.** Specializes `game01_hop_prob_le` when
`Fintype.card T.Seed = 2 ^ 256` and `q .H_div, q .H_fb ≤ qH`, giving the distinguishing bound
`2 * qH / 2 ^ 256`. -/
theorem game01_hop_prob_le_256 {T : XiphosTypes} {α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ} {qH : ℕ}
    (hq : A.QueryBound q) (hdiv : q .H_div ≤ qH) (hfb : q .H_fb ≤ qH)
    (hcard : Fintype.card T.Seed = 2 ^ 256)
    (initLog : T.Seed → T.Seed → (xiphosOracleSpec T).Log)
    (hinit : ∀ matSeed z x, x ∉ Game01BadKeys T matSeed z → (initLog matSeed z).dlookup x = none)
    (E : Set α) :
    ((uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z => A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E} ≤
      (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} +
        (2 * (qH : ℝ≥0∞)) / ((2 : ℝ≥0∞) ^ 256) ∧
    (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} ≤
      ((uniform T.Seed).bind fun matSeed =>
        (uniform T.Seed).bind fun z => A.runRandom (initLog matSeed z)).toOuterMeasure {y | y.1 ∈ E} +
        (2 * (qH : ℝ≥0∞)) / ((2 : ℝ≥0∞) ^ 256) := by
  have hle : (q .H_div + q .H_fb : ℝ≥0∞) / Fintype.card T.Seed ≤
      (2 * (qH : ℝ≥0∞)) / ((2 : ℝ≥0∞) ^ 256) := by
    have hden : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
      rw [hcard]; norm_cast
    rw [hden, two_mul]
    gcongr
  have h := game01_hop_prob_le hq initLog hinit E
  exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

end Xiphos.Security
