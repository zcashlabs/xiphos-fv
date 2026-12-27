module

public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model

@[expose] public section

/-!
# Game 0 → Game 1: Decoupling diversified and fallback matrix seeds

Decouples the secret-keyed slices `H_div(mat_seed, ·)` and `H_fb(z, ·)` into independent uniform
seed tables `rhoIndep` and `fbIndep`. Follows breaks-as-computed-data:

* `Game01Break` certifies an explicit `H_div` query carrying `matSeed` or `H_fb` query carrying
  `z` inside `queries` (empty query lists are uninhabited by `Game01Break.not_nil`).
* `game01Reduction` extracts a `Game01Break` whenever a fixed-table run distinguishes
  `patchTables` from unpatched tables `O`.
* `game01_hop_prob_le` and `game01_hop_prob_le_256` bound the Game 0 ↔ Game 1 distinguishing gap
  via `runRandom_identical_until_bad_le` (`Model.lean`).
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle
open scoped ENNReal

/-! ## Patched oracle tables for fixed-table coupling -/

/-- Patch oracle tables `O` on `H_div(matSeed, ·)` and `H_fb(z, ·)` to return `rhoIndep` and
`fbIndep`, leaving every other query unchanged. -/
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

/-- On `matSeed`, `patchTables` returns `rhoIndep d`. -/
@[simp] theorem patchTables_H_div_self {T : XiphosTypes} (O : (xiphosOracleSpec T).Tables)
    (matSeed z : T.Seed) (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed) (d : T.Div) :
    patchTables O matSeed z rhoIndep fbIndep .H_div (matSeed, d) = rhoIndep d :=
  ite_eq_left rfl

/-- On `z`, `patchTables` returns `fbIndep cth`. -/
@[simp] theorem patchTables_H_fb_self {T : XiphosTypes} (O : (xiphosOracleSpec T).Tables)
    (matSeed z : T.Seed) (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (cth : T.CtHash) :
    patchTables O matSeed z rhoIndep fbIndep .H_fb (z, cth) = fbIndep cth :=
  ite_eq_left rfl

/-- Under `patchTables`, the Game 0 public view coincides with the Game 1 view built from `rhoIndep`. -/
theorem game0_publicView_patchTables {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (O : (xiphosOracleSpec T).Tables) (st : Game0State T M)
    (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed) :
    st.publicView alg (patchTables O st.matSeed st.fallbackSecret rhoIndep fbIndep) =
      { diversifiers := st.diversifiers
        pubKeys := fun j => alg.derivePk st.secretVec (rhoIndep (st.diversifiers j))
        ivkC := st.ivkC
        challenge := st.challenge } := by
  simp [Game0State.publicView, patchTables_H_div_self]

/-- Under `patchTables`, Game 0 `decapU12With` agrees identically with Game 1 `decapU12With` on `O`. -/
theorem game0_decapU12_patchTables {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (matSeed z : T.Seed) (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T) :
    decapU12With alg s
        (fun d => patchTables O matSeed z rhoIndep fbIndep .H_div (matSeed, d))
        ivkC (patchTables O matSeed z rhoIndep fbIndep) q =
      decapU12With alg s rhoIndep ivkC O q := by
  simp [decapU12With, patchTables]

/-! ## Non-fabricable break data and computable reduction -/

/-- Explicit preimage-hit break certifying a query to `H_div` carrying `matSeed` or `H_fb` carrying `z`. -/
inductive Game01Break (T : XiphosTypes) (matSeed z : T.Seed)
    (queries : List (xiphosOracleSpec T).Query) where
  /-- An `H_div` query in `queries` carried the secret `matSeed`. -/
  | divSeedHit (d : T.Div) (mem : ⟨.H_div, (matSeed, d)⟩ ∈ queries)
  /-- An `H_fb` query in `queries` carried the secret `z`. -/
  | fbSeedHit (cth : T.CtHash) (mem : ⟨.H_fb, (z, cth)⟩ ∈ queries)

/-- Lift a `Game01Break` to any superset query list. -/
def Game01Break.mono {T : XiphosTypes} {matSeed z : T.Seed}
    {queries queries' : List (xiphosOracleSpec T).Query}
    (b : Game01Break T matSeed z queries) (h : queries ⊆ queries') :
    Game01Break T matSeed z queries' :=
  match b with
  | .divSeedHit d mem => .divSeedHit d (h mem)
  | .fbSeedHit cth mem => .fbSeedHit cth (h mem)

/-- Non-fabricability: no witness inhabits `Game01Break` on an empty query list. -/
theorem Game01Break.not_nil (T : XiphosTypes) (matSeed z : T.Seed) :
    IsEmpty (Game01Break T matSeed z []) :=
  ⟨fun b => by cases b with | divSeedHit _ h => cases h | fbSeedHit _ h => cases h⟩

/-- **Game 0 → Game 1 computable reduction.** Extracts a `Game01Break` from `A.queries O` whenever
`A.runTables` differs on patched Game 0 tables vs unpatched Game 1 tables `O`. -/
def game01Reduction {T : XiphosTypes} {α : Type}
    (A : MultiOracleComp (xiphosOracleSpec T) α)
    (O : (xiphosOracleSpec T).Tables) (matSeed z : T.Seed)
    (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (hne : A.runTables (patchTables O matSeed z rhoIndep fbIndep) ≠ A.runTables O) :
    Game01Break T matSeed z (A.queries O) :=
  match A, hne with
  | .pure _, hne => absurd rfl hne
  | .query .H_div (ms, d) k, hne =>
    if hms : ms = matSeed then .divSeedHit d (by subst hms; exact List.mem_cons_self)
    else (game01Reduction (k (O .H_div (ms, d))) O matSeed z rhoIndep fbIndep
      (by simpa [MultiOracleComp.runTables, patchTables, hms] using hne)).mono
      (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_fb (z', cth) k, hne =>
    if hz : z' = z then .fbSeedHit cth (by subst hz; exact List.mem_cons_self)
    else (game01Reduction (k (O .H_fb (z', cth))) O matSeed z rhoIndep fbIndep
      (by simpa [MultiOracleComp.runTables, patchTables, hz] using hne)).mono
      (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_ct x k, hne => (game01Reduction (k (O .H_ct x)) O matSeed z rhoIndep fbIndep
      (by simpa [MultiOracleComp.runTables, patchTables] using hne)).mono (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_ss x k, hne => (game01Reduction (k (O .H_ss x)) O matSeed z rhoIndep fbIndep
      (by simpa [MultiOracleComp.runTables, patchTables] using hne)).mono (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_pk x k, hne => (game01Reduction (k (O .H_pk x)) O matSeed z rhoIndep fbIndep
      (by simpa [MultiOracleComp.runTables, patchTables] using hne)).mono (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_FO x k, hne => (game01Reduction (k (O .H_FO x)) O matSeed z rhoIndep fbIndep
      (by simpa [MultiOracleComp.runTables, patchTables] using hne)).mono (List.subset_cons_of_subset _ (List.Subset.refl _))
  | .query .H_KDF x k, hne => (game01Reduction (k (O .H_KDF x)) O matSeed z rhoIndep fbIndep
      (by simpa [MultiOracleComp.runTables, patchTables] using hne)).mono (List.subset_cons_of_subset _ (List.Subset.refl _))

/-- Contrapositive of `game01Reduction`: absent a `Game01Break`, patched Game 0 and Game 1 agree. -/
theorem game01_eq_of_no_break {T : XiphosTypes} {α : Type}
    (A : MultiOracleComp (xiphosOracleSpec T) α)
    (O : (xiphosOracleSpec T).Tables) (matSeed z : T.Seed)
    (rhoIndep : T.Div → T.Seed) (fbIndep : T.CtHash → T.Seed)
    (hno : IsEmpty (Game01Break T matSeed z (A.queries O))) :
    A.runTables (patchTables O matSeed z rhoIndep fbIndep) = A.runTables O := by
  by_contra hne
  exact hno.false (game01Reduction A O matSeed z rhoIndep fbIndep hne)

/-! ## Probabilistic Game 0 → Game 1 bounds -/

/-- Secret-keyed oracle queries where Game 0 and Game 1 differ: `H_div(matSeed, ·)` or `H_fb(z, ·)`. -/
def Game01BadKeys (T : XiphosTypes) (matSeed z : T.Seed) : Set (xiphosOracleSpec T).Query :=
  {x | (∃ d, x = ⟨.H_div, (matSeed, d)⟩) ∨ (∃ cth, x = ⟨.H_fb, (z, cth)⟩)}

/-- Predicate asserting that `log` contains a query in `Game01BadKeys T matSeed z`. -/
def HasGame01Hit {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) (matSeed z : T.Seed) : Prop :=
  ∃ x ∈ Game01BadKeys T matSeed z, x ∈ log.keys

/-- Distinct `matSeed` values in `H_div` queries of `log` number at most `log.count .H_div`. -/
theorem ncard_divSeeds_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({ms : T.Seed | ∃ d, ⟨.H_div, (ms, d)⟩ ∈ log.keys}).ncard ≤ log.count .H_div := by
  refine (Set.ncard_le_ncard ?_).trans (ncard_log_proj_le log .H_div Prod.fst)
  rintro ms ⟨d, hm⟩; exact ⟨(ms, d), hm, rfl⟩

/-- Distinct `z` values in `H_fb` queries of `log` number at most `log.count .H_fb`. -/
theorem ncard_fbSeeds_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({z : T.Seed | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ log.keys}).ncard ≤ log.count .H_fb := by
  refine (Set.ncard_le_ncard ?_).trans (ncard_log_proj_le log .H_fb Prod.fst)
  rintro z ⟨cth, hm⟩; exact ⟨(z, cth), hm, rfl⟩

/-- For any fixed `log`, uniform independent `(matSeed, z)` hits `log` with probability at most
`(log.count .H_div + log.count .H_fb) / Fintype.card T.Seed`. -/
theorem game01_hit_of_log_prob_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ((uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z => PMF.pure (matSeed, z)).toOuterMeasure
      {p | HasGame01Hit log p.1 p.2} ≤
    (log.count .H_div + log.count .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
  let Sdiv : Set T.Seed := {ms | ∃ d, ⟨.H_div, (ms, d)⟩ ∈ log.keys}
  let Sfb : Set T.Seed := {z | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ log.keys}
  let P := (uniform T.Seed).bind fun ms => (uniform T.Seed).bind fun z => PMF.pure (ms, z)
  have hP1 : P.toOuterMeasure {p | p.1 ∈ Sdiv} = (uniform T.Seed).toOuterMeasure Sdiv := by
    rw [show P = (uniform T.Seed).bind fun ms => (uniform T.Seed).bind fun z => PMF.pure (ms, z) from rfl]
    simp_rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun ms => ?_
    by_cases h : ms ∈ Sdiv
    · simp only [h, Set.mem_ofPred_eq, ↓reduceIte, mul_one, Set.indicator_of_mem]
      rw [(uniform T.Seed).tsum_coe, mul_one]
    · simp [h]
  have hP2 : P.toOuterMeasure {p | p.2 ∈ Sfb} = (uniform T.Seed).toOuterMeasure Sfb := by
    rw [show P = (uniform T.Seed).bind fun ms => (uniform T.Seed).bind fun z => PMF.pure (ms, z) from rfl]
    simp_rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
    have hinner (ms : T.Seed) :
        ∑' z, uniform T.Seed z *
          (@ite ℝ≥0∞ ((ms, z) ∈ {p : T.Seed × T.Seed | p.2 ∈ Sfb}) (Classical.propDecidable _) 1 0) =
          (uniform T.Seed).toOuterMeasure Sfb := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun z => by
        by_cases h : z ∈ Sfb
        · rw [ite_eq_left (show (ms, z) ∈ {p : T.Seed × T.Seed | p.2 ∈ Sfb} from h),
            mul_one, Set.indicator_of_mem h]
        · rw [ite_eq_right (show (ms, z) ∉ {p : T.Seed × T.Seed | p.2 ∈ Sfb} from h),
            mul_zero, Set.indicator_of_notMem h]
    calc _ = ∑' ms, (uniform T.Seed) ms * (uniform T.Seed).toOuterMeasure Sfb :=
          tsum_congr fun ms => congrArg ((uniform T.Seed) ms * ·) (hinner ms)
      _ = _ := pmf_tsum_mul_const _ _
  calc P.toOuterMeasure {p | HasGame01Hit log p.1 p.2}
      ≤ P.toOuterMeasure ({p | p.1 ∈ Sdiv} ∪ {p | p.2 ∈ Sfb}) :=
        P.toOuterMeasure.mono fun ⟨ms, z⟩ ⟨_, h, hm⟩ =>
          h.elim (fun ⟨d, hd⟩ => Or.inl ⟨d, hd ▸ hm⟩) (fun ⟨c, hc⟩ => Or.inr ⟨c, hc ▸ hm⟩)
    _ ≤ P.toOuterMeasure {p | p.1 ∈ Sdiv} + P.toOuterMeasure {p | p.2 ∈ Sfb} :=
        pmf_toOuterMeasure_union_le ..
    _ = ((Sdiv.ncard : ℝ≥0∞) + (Sfb.ncard : ℝ≥0∞)) / Fintype.card T.Seed := by
        rw [hP1, hP2, uniform_apply_set, uniform_apply_set, ENNReal.add_div]
    _ ≤ (log.count .H_div + log.count .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
        gcongr
        · exact_mod_cast ncard_divSeeds_le log
        · exact_mod_cast ncard_fbSeeds_le log

/-- **Game 0 → Game 1 bad-event bound.** Over random oracles and uniform `(matSeed, z)`, a budget-`q`
run hits `Game01BadKeys` with probability at most `(q .H_div + q .H_fb) / Fintype.card T.Seed`. -/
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
  calc ∑' y, (A.runRandom []) y * _
      ≤ ∑' y, (A.runRandom []) y * B := ENNReal.tsum_le_tsum fun y => by
        by_cases hy : y ∈ (A.runRandom []).support
        · have hdiv : y.2.count .H_div ≤ q .H_div := by
            simpa [OracleSpec.Log.count] using runRandom_log_count_le hq hy .H_div
          have hfb : y.2.count .H_fb ≤ q .H_fb := by
            simpa [OracleSpec.Log.count] using runRandom_log_count_le hq hy .H_fb
          have hbound : ((uniform T.Seed).bind fun ms =>
              (uniform T.Seed).bind fun z => PMF.pure (ms, z)).toOuterMeasure
              {p | HasGame01Hit y.2 p.1 p.2} ≤ B :=
            (game01_hit_of_log_prob_le y.2).trans (by dsimp only [B]; gcongr)
          have hmap : ((uniform T.Seed).bind fun ms =>
              (uniform T.Seed).bind fun z => PMF.pure (y, ms, z)).toOuterMeasure
              {w | HasGame01Hit w.1.2 w.2.1 w.2.2} =
            ((uniform T.Seed).bind fun ms =>
              (uniform T.Seed).bind fun z => PMF.pure (ms, z)).toOuterMeasure
              {p | HasGame01Hit y.2 p.1 p.2} := by
            simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]; rfl
          rw [hmap]; exact mul_le_mul_right hbound _
        · have hz : (A.runRandom []) y = 0 := by
            by_contra hne; exact hy (by rwa [PMF.mem_support_iff])
          simp [hz]
    _ = B := pmf_tsum_mul_const _ B

/-- **Game 0 → Game 1 distinguishing bound** (both directions) for any secret-keyed initial log
`initLog matSeed z` supported inside `Game01BadKeys T matSeed z`. -/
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
  have hbad :
      ∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
          (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 ms z} ≤
      (q .H_div + q .H_fb : ℝ≥0∞) / Fintype.card T.Seed := by
    have hswap :
        (∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
            (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 ms z}) =
        ((A.runRandom []).bind fun y =>
          (uniform T.Seed).bind fun ms =>
          (uniform T.Seed).bind fun z => PMF.pure (y, ms, z)).toOuterMeasure
          {w | HasGame01Hit w.1.2 w.2.1 w.2.2} := by
      simp_rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply,
        PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      trans ∑' ms, ∑' y, ∑' z, (uniform T.Seed) ms * ((uniform T.Seed) z *
          {y | HasGame01Hit y.2 ms z}.indicator (A.runRandom []) y)
      · exact tsum_congr fun _ => ENNReal.tsum_comm
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun y => tsum_congr fun ms => tsum_congr fun z => ?_
      by_cases h : HasGame01Hit y.2 ms z
      · simp [h]; ring
      · simp [h]
    exact hswap.le.trans (game01_bad_prob_le hq)
  have hstep (ms z : T.Seed) :=
    runRandom_identical_until_bad_le (A := A) (K := Game01BadKeys T ms z)
      (log₀ := initLog ms z) (log₁ := []) (fun x hx => by simp [hinit ms z x hx]) E
  constructor
  · simp_rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
            (A.runRandom (initLog ms z)).toOuterMeasure {y | y.1 ∈ E}
        ≤ ∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
            ((A.runRandom []).toOuterMeasure {y | y.1 ∈ E} +
              (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 ms z}) :=
          ENNReal.tsum_le_tsum fun ms => mul_le_mul_right
            (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (hstep ms z).1 _) _
      _ = (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} +
            ∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
              (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 ms z} := by
          simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, mul_add, ENNReal.tsum_add,
            pmf_tsum_mul_const]
      _ ≤ _ := by gcongr
  · calc (A.runRandom []).toOuterMeasure {y | y.1 ∈ E}
        = ∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
            (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} := by
          rw [pmf_tsum_mul_const, pmf_tsum_mul_const]
      _ ≤ ∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
            ((A.runRandom (initLog ms z)).toOuterMeasure {y | y.1 ∈ E} +
              (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 ms z}) :=
          ENNReal.tsum_le_tsum fun ms => mul_le_mul_right
            (ENNReal.tsum_le_tsum fun z => mul_le_mul_right (hstep ms z).2 _) _
      _ = ((uniform T.Seed).bind fun ms =>
            (uniform T.Seed).bind fun z => A.runRandom (initLog ms z)).toOuterMeasure {y | y.1 ∈ E} +
          ∑' ms, (uniform T.Seed) ms * ∑' z, (uniform T.Seed) z *
            (A.runRandom []).toOuterMeasure {y | HasGame01Hit y.2 ms z} := by
          simp_rw [mul_add, ENNReal.tsum_add, mul_add, ENNReal.tsum_add,
            PMF.toOuterMeasure_bind_apply]
      _ ≤ _ := by gcongr

/-- **Game 0 → Game 1 concrete 256-bit bound** (`2 * qH / 2 ^ 256`). -/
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
    have hden : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hcard]; norm_cast
    rw [hden, two_mul]; gcongr
  have h := game01_hop_prob_le hq initLog hinit E
  exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

end Xiphos.Security
