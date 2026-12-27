module

public import Mathlib.Tactic.NormNum
public import Xiphos.Params
public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model
public import Xiphos.Security.Game01
public import Xiphos.Security.Game12
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234

@[expose] public section

/-!
# Unified Classical-ROM IND-CCA2 + Berik U-12 Reduction

This module closes the cross-hop adversary wiring boundary by driving all five games
(`unifiedGame0Dist` through `unifiedGame4Dist`) with a **single adaptive `UnifiedCcaAdversary`**
operating over the seven domain-separated random oracles (`xiphosOracleSpec T`) and the
three-outcome `O_Dec^{U12}` decryption oracle (`botStage1 | botStage2 | note`), while exposing the
classical incoming viewing key `ivk_c` in `PublicView T M`.

## Computable adapters

* `initLog01`, `toGame01Comp`: wire `UnifiedCcaAdversary` into `Game01.game01_hop_prob_le`.
* `toGame12Adversary`, `guardCtStar`, `guardCtStarCollect`, `guardCtStarTrack`,
  `detectDirectChalHit`, `decapU12Game1SuffixSkipChalFo`, `decapU12Game1CompSkipChalFo`,
  `compileCcaGame1SkipChalFo`: wire the same adversary into `Game12.game12_hop_prob_le`
  (`u12_zero_s_leakage_prob_le`) and isolate challenge-ciphertext decryption queries.
* `queryPubPkhFin`, `toGame2Comp`, `toGame2Adversary`, `toGuardedGame2Adversary`: wire the same
  adversary into `Game234.game23_hop_prob_le`, `Game234.game34_hop_prob_le`,
  `Game234.game4_aead_indCpa_prob_le`, `Game234.game24_combined_prob_le`, and
  `Game234.game24_indCpa_tight_prob_le`.

## Proof route (one unified adversary `A`)

1. **Game 0 → Game 1** (`unified_game01_hop_prob_le`, *proven*): decouples `H_div(mat_seed, ·)`
   and `H_fb(z, ·)` via `Game01.game01_hop_prob_le` on `toGame01Comp`.
2. **Game 1 → Game 2 / Game 3** (`unified_game13_hop_prob_le`, `unified_game12_hop_prob_le`,
   *proven*): isolates challenge-ciphertext decryption queries via AEAD INT-CTXT
   (`aeadIntCtxtAdvantage`) and `ε_aead`, decouples `(r*, ss*, k*)` from `(H_FO, H_ss, H_KDF)`,
   and replaces real `O_Dec^{U12}` with the secret-free simulator `compileCcaGame2` via
   `Game12.game12_hop_prob_le` (`u12_zero_s_leakage_prob_le`) and `MLWR.mKey_listOwCpa_prob_le`.
3. **Game 2 → Game 3 → Game 4** (`unified_game23_hop_prob_le`, `unified_game34_hop_prob_le`,
   *proven*): wires `toGame2Adversary` into `Game234` for one-shot tight `M`-block + `1`-block
   Decision-MLWR (zero factor-of-`M` hybrid loss) and AEAD IND-CPA.
4. **End-to-end single-adversary theorems** (`unified_game04_hop_prob_le`,
   `xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos_unified_rom_ind_cca2_u12_tight_prob_le`,
   `xiphos_unified_rom_guess_prob_le`, *proven*): chain all five games by `pmfDist_triangle` for
   one `UnifiedCcaAdversary A`, specialized to deployed literals in
   `xiphos768_unified_rom_capstone` and `xiphos1024_unified_rom_capstone`.

## Residual assumptions and scope

All bounds are classical-ROM reductions parameterized explicitly by Multi-Sample Decision-MLWR
(`mlwrAdvantage` at `M` blocks and `1` block), one-time AEAD IND-CPA (`aeadIndCpaAdvantage`),
one-ciphertext AEAD INT-CTXT (`aeadIntCtxtAdvantage`), unqueried-key AEAD integrity (`ε_aead`),
Kopis honest DFR (`δ_DFR`), and Kopis ciphertext spreadness (`γ`). Full hybrid CCA2 with
`dq.ctX = ct*` mathematically requires AEAD INT-CTXT (a malleable IND-CPA cipher fails Game 1 →
Game 2 on `(epk*, c', ct*)`). Superposition QROM semantics remain outside the classical
`MultiOracleComp` kernel.
-/

namespace Xiphos.Security

open Finset Xiphos Xiphos.Oracle
open scoped ENNReal

/-! ## General `PMF`, `runRandom`, and birthday utilities -/

/-- Convert a two-sided `toOuterMeasure` bound on `{y | y.1 ∈ {true}}` into a `pmfDist` bound on
`.map Prod.fst`. -/
private theorem pmfDist_le_of_outerMeasure' {β : Type*} (p q : PMF (Bool × β)) {ε : ℝ≥0∞}
    (h1 : p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
      q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} + ε)
    (h2 : q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
      p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} + ε) :
    pmfDist (p.map Prod.fst) (q.map Prod.fst) ≤ ε := by
  have hp : p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} = (p.map Prod.fst) true := by
    have hmap := PMF.toOuterMeasure_map_apply Prod.fst p ({true} : Set Bool)
    have hsing : (p.map Prod.fst).toOuterMeasure ({true} : Set Bool) = (p.map Prod.fst) true := by
      simp
    exact hmap.symm.trans hsing
  have hq : q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} = (q.map Prod.fst) true := by
    have hmap := PMF.toOuterMeasure_map_apply Prod.fst q ({true} : Set Bool)
    have hsing : (q.map Prod.fst).toOuterMeasure ({true} : Set Bool) = (q.map Prod.fst) true := by
      simp
    exact hmap.symm.trans hsing
  rw [hp, hq] at h1 h2
  exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)

/-- Every outer-measure value of a `PMF` is at most `1`. -/
private theorem unified_pmf_le_one {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 :=
  (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le

/-- Pointwise lifting of `pmfDist` across a bind with a bad-domain subset `B`: outside `B` the
inner distributions differ by at most `ε`, while `B` contributes at most `μ.toOuterMeasure B`. -/
private theorem pmfDist_bind_split_le {α : Type*} (μ : PMF α) (f g : α → PMF Bool)
    (B : Set α) {ε : ℝ≥0∞} (hgood : ∀ a, a ∉ B → pmfDist (f a) (g a) ≤ ε) :
    pmfDist (μ.bind f) (μ.bind g) ≤ μ.toOuterMeasure B + ε := by
  classical
  refine (pmfDist_bind_le μ f g
    (fun a => if a ∈ B then 1 else ε) (fun a => by
      split_ifs with ha
      · exact pmfDist_le_one _ _
      · exact hgood a ha)).trans ?_
  calc ∑' a, μ a * (if a ∈ B then 1 else ε)
      ≤ ∑' a, (B.indicator μ a + μ a * ε) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ B
        · simp [ha]
        · simp [ha]
    _ = μ.toOuterMeasure B + ε := by
        rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right,
          μ.tsum_coe, one_mul]

/-- Birthday bound for injectivity of a uniform `M`-tuple over a finite nonempty type `α`: a
uniform draw `f : Fin M → α` fails to be injective with probability at most `C(M, 2) / |α|`. -/
theorem uniform_not_injective_le {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (uniform (Fin M → α)).toOuterMeasure {f | ¬ Function.Injective f} ≤
      ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α := by
  induction M with
  | zero =>
    have hemp : ({f : Fin 0 → α | ¬ Function.Injective f}) = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro i; exact Fin.elim0 i
    rw [hemp]
    simp
  | succ m ih =>
    have hsplit := uniform_fin_succ_split (M := m) (α := α)
    have hsub : {f : Fin (m + 1) → α | ¬ Function.Injective f} ⊆
        (fun f => (Fin.init f, f (Fin.last m))) ⁻¹'
          ({p : (Fin m → α) × α | ¬ Function.Injective p.1} ∪
           {p : (Fin m → α) × α | p.2 ∈ Set.range p.1}) := by
      intro f hf
      by_cases hinit : Function.Injective (Fin.init f)
      · right
        by_contra hmem
        apply hf
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
          exfalso; exact hmem ⟨j', hij.symm⟩
        · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
          · exfalso; exact hmem ⟨i', hij⟩
          · exact congrArg Fin.castSucc (hinit hij)
      · left; exact hinit
    have hmap : ((uniform (Fin (m + 1) → α)).map
          (fun f => (Fin.init f, f (Fin.last m)))).toOuterMeasure
        ({p : (Fin m → α) × α | ¬ Function.Injective p.1} ∪
         {p : (Fin m → α) × α | p.2 ∈ Set.range p.1}) ≤
        ((m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α + (m : ℝ≥0∞) / Fintype.card α := by
      rw [hsplit]
      refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)
      · rw [PMF.toOuterMeasure_bind_apply]
        have h1 : ∑' g, (uniform (Fin m → α)) g *
            ((uniform α).map fun x => (g, x)).toOuterMeasure
              {p : (Fin m → α) × α | ¬ Function.Injective p.1} =
            (uniform (Fin m → α)).toOuterMeasure {g | ¬ Function.Injective g} := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun g => ?_
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hg : ¬ Function.Injective g
          · have huniv : ((fun x => (g, x)) ⁻¹'
                {p : (Fin m → α) × α | ¬ Function.Injective p.1}) = Set.univ := by
              ext x; simp [hg]
            rw [huniv, Set.indicator_of_mem (show g ∈ {g | ¬ Function.Injective g} from hg),
              (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _), mul_one]
          · have hemp : ((fun x => (g, x)) ⁻¹'
                {p : (Fin m → α) × α | ¬ Function.Injective p.1}) = ∅ := by
              ext x; simp [hg]
            rw [hemp, Set.indicator_of_notMem (show g ∉ {g | ¬ Function.Injective g} from hg)]
            simp
        rw [h1]
        exact ih
      · rw [PMF.toOuterMeasure_bind_apply]
        calc ∑' g, (uniform (Fin m → α)) g *
              ((uniform α).map fun x => (g, x)).toOuterMeasure
                {p : (Fin m → α) × α | p.2 ∈ Set.range p.1}
            ≤ ∑' g, (uniform (Fin m → α)) g * ((m : ℝ≥0∞) / Fintype.card α) := by
              refine ENNReal.tsum_le_tsum fun g => ?_
              rw [PMF.toOuterMeasure_map_apply]
              have hpre : ((fun x => (g, x)) ⁻¹'
                  {p : (Fin m → α) × α | p.2 ∈ Set.range p.1}) = Set.range g := rfl
              rw [hpre, uniform_apply_set]
              have hcard : (Set.range g).ncard ≤ m := by
                classical
                have h1 : Set.range g = (Finset.univ.image g : Set α) := by
                  ext x; simp
                rw [h1, Set.ncard_coe_finset]
                exact Finset.card_image_le.trans (by simp)
              gcongr
          _ = (m : ℝ≥0∞) / Fintype.card α := by
              rw [ENNReal.tsum_mul_right, (uniform (Fin m → α)).tsum_coe, one_mul]
    calc (uniform (Fin (m + 1) → α)).toOuterMeasure {f | ¬ Function.Injective f}
        ≤ (uniform (Fin (m + 1) → α)).toOuterMeasure
            ((fun f => (Fin.init f, f (Fin.last m))) ⁻¹'
              ({p : (Fin m → α) × α | ¬ Function.Injective p.1} ∪
               {p : (Fin m → α) × α | p.2 ∈ Set.range p.1})) :=
          (uniform (Fin (m + 1) → α)).toOuterMeasure.mono hsub
      _ = ((uniform (Fin (m + 1) → α)).map
            (fun f => (Fin.init f, f (Fin.last m)))).toOuterMeasure _ :=
          (PMF.toOuterMeasure_map_apply ..).symm
      _ ≤ ((m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α + (m : ℝ≥0∞) / Fintype.card α := hmap
      _ = (((m + 1).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α := by
          rw [← ENNReal.add_div, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          simp [Nat.cast_add]

section RunRandomExtras

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι] [Fintype ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α : Type*}

omit [Fintype ι] in
/-- Identical-until-bad coupling on newly queried keys `Q`: if `log₀` and `log₁` agree outside `K`
and neither initially contains any key in `Q`, then the probability that `A.runRandom log₀` queries
a key in `Q` is bounded by the probability that `A.runRandom log₁` queries `Q` or `K`. -/
theorem runRandom_identical_until_bad_keys_le {A : MultiOracleComp spec α}
    {K Q : Set spec.Query} {log₀ log₁ : spec.Log}
    (hagree : ∀ x, x ∉ K → log₀.dlookup x = log₁.dlookup x)
    (hQ0 : ∀ x ∈ Q, x ∉ log₀.keys) (hQ1 : ∀ x ∈ Q, x ∉ log₁.keys) :
    (A.runRandom log₀).toOuterMeasure {y | ∃ x ∈ Q, x ∈ y.2.keys} ≤
      (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ Q, x ∈ y.2.keys} +
      (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction A generalizing log₀ log₁ with
  | pure a =>
    have hnot : (a, log₀) ∉ {y : α × spec.Log | ∃ x ∈ Q, x ∈ y.2.keys} := by
      rintro ⟨x, hx, hmem⟩
      exact hQ0 x hx hmem
    rw [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot]
    exact zero_le
  | query i t k ih =>
    by_cases hK : (⟨i, t⟩ : spec.Query) ∈ K
    · have hone : ((MultiOracleComp.query i t k).runRandom log₁).toOuterMeasure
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
      exact (unified_pmf_le_one _ _).trans le_add_self
    · by_cases hQ : (⟨i, t⟩ : spec.Query) ∈ Q
      · have hone : ((MultiOracleComp.query i t k).runRandom log₁).toOuterMeasure
            {y | ∃ x ∈ Q, x ∈ y.2.keys} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨a, log'⟩ hsupp
          refine ⟨⟨i, t⟩, hQ, ?_⟩
          rw [MultiOracleComp.runRandom] at hsupp
          split at hsupp
          · rename_i r hr
            exact List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hr))
          · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
            exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
        rw [hone]
        exact (unified_pmf_le_one _ _).trans (le_add_right le_rfl)
      · have hlook := hagree ⟨i, t⟩ hK
        simp only [MultiOracleComp.runRandom]
        rw [hlook]
        cases h : log₁.dlookup ⟨i, t⟩ with
        | some r => exact ih r hagree hQ0 hQ1
        | none =>
          have hagree' (r : spec.range i) : ∀ x, x ∉ K →
              (⟨⟨i, t⟩, r⟩ :: log₀).dlookup x = (⟨⟨i, t⟩, r⟩ :: log₁).dlookup x := by
            intro x hx
            by_cases hxt : x = ⟨i, t⟩
            · subst hxt; simp
            · simp [List.dlookup, hagree x hx]
          have hQ0' (r : spec.range i) : ∀ x ∈ Q, x ∉ (⟨⟨i, t⟩, r⟩ :: log₀).keys := by
            intro x hx hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hQ hx
            · exact hQ0 x hx hmem'
          have hQ1' (r : spec.range i) : ∀ x ∈ Q, x ∉ (⟨⟨i, t⟩, r⟩ :: log₁).keys := by
            intro x hx hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hQ hx
            · exact hQ1 x hx hmem'
          set U := uniform (spec.range i)
          calc (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₀)).toOuterMeasure
                {y | ∃ x ∈ Q, x ∈ y.2.keys}
              = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₀)).toOuterMeasure
                  {y | ∃ x ∈ Q, x ∈ y.2.keys} := PMF.toOuterMeasure_bind_apply ..
            _ ≤ ∑' r, (U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
                    {y | ∃ x ∈ Q, x ∈ y.2.keys} +
                  U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
                    {y | ∃ x ∈ K, x ∈ y.2.keys}) := by
                refine ENNReal.tsum_le_tsum fun r => ?_
                rw [← mul_add]
                have hs := ih r (hagree' r) (hQ0' r) (hQ1' r)
                gcongr
            _ = _ := by
                rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_bind_apply,
                  ← PMF.toOuterMeasure_bind_apply]

/-- Birthday collision bound from a duplicate-free initial log `log` containing no collision of
oracle `i`: running a computation with budget `q` from `log` produces a collision of oracle `i`
with probability at most `(log.count i + q i).choose 2 / |spec.range i|`. -/
theorem runRandom_collision_prob_le_of_init {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (i : ι) {log : spec.Log} (hnodup : log.NodupKeys)
    (hno : ¬ log.HasCollision i) :
    (A.runRandom log).toOuterMeasure {y | y.2.HasCollision i} ≤
      ((log.count i + q i).choose 2 : ℝ≥0∞) / Fintype.card (spec.range i) := by
  let bad : (l : spec.Log) → (x : spec.Query) → Set (spec.range x.1) :=
    fun l x => {r | ∃ h : x.1 = i, (h ▸ r) ∈ l.answers i}
  let ε : ι → ℕ → ℝ≥0∞ := fun j n => if j = i then (n : ℝ≥0∞) / Fintype.card (spec.range j) else 0
  have hbad (l : spec.Log) (x : spec.Query) :
      (uniform (spec.range x.1)).toOuterMeasure (bad l x) ≤ ε x.1 (l.count x.1) := by
    obtain ⟨j, t⟩ := x
    by_cases hj : j = i
    · subst hj
      have hset : bad l ⟨j, t⟩ = l.answers j := Set.ext fun r => by simp [bad]
      rw [hset, uniform_apply_set]
      simp only [ε, ↓reduceIte]
      gcongr
      exact_mod_cast l.ncard_answers_le j
    · simp [bad, ε, hj]
  have hlogNo : ¬ log.Hits bad := by
    intro hhit
    apply hno
    clear hno
    induction log with
    | nil => cases hhit
    | cons e rest ih =>
      obtain ⟨⟨j, x⟩, r⟩ := e
      obtain ⟨hnotmem, hndRest⟩ := List.nodupKeys_cons.mp hnodup
      rcases hhit with ⟨hj, y, hy⟩ | hrest
      · subst hj
        have hxy : x ≠ y := by
          rintro rfl
          exact hnotmem (List.mem_keys_of_mem hy)
        exact ⟨x, y, r, hxy, List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
      · obtain ⟨x', y', r', hne, hx', hy'⟩ := ih hndRest hrest
        exact ⟨x', y', r', hne, List.mem_cons_of_mem _ hx', List.mem_cons_of_mem _ hy'⟩
  have hhits (l : spec.Log) (h : l.HasCollision i) : l.Hits bad := by
    induction l with
    | nil => obtain ⟨_, _, _, _, hx, _⟩ := h; cases hx
    | cons e rest ih =>
      obtain ⟨x, y, r, hne, hx, hy⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with h' | hy'
      · cases h'; exact absurd rfl hne
      · exact Or.inl ⟨rfl, y, hy'⟩
      · subst h'; exact Or.inl ⟨rfl, x, hx'⟩
      · exact Or.inr (ih ⟨x, y, r, hne, hx', hy'⟩)
  calc (A.runRandom log).toOuterMeasure {y | y.2.HasCollision i}
      ≤ (A.runRandom log).toOuterMeasure {y | y.2.Hits bad} :=
        (A.runRandom log).toOuterMeasure.mono fun y hy => hhits y.2 hy
    _ ≤ ∑ j, ∑ n ∈ range (q j), ε j (log.count j + n) :=
        MultiOracleComp.hits_prob_le hbad hq hlogNo
    _ = ∑ n ∈ range (q i), ((log.count i + n : ℕ) : ℝ≥0∞) / Fintype.card (spec.range i) := by
        simp [ε, sum_ite_irrel]
    _ ≤ ((log.count i + q i).choose 2 : ℝ≥0∞) / Fintype.card (spec.range i) := by
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul, ← Nat.cast_sum]
        gcongr
        exact_mod_cast (show ∑ n ∈ range (q i), (log.count i + n) ≤ (log.count i + q i).choose 2 by
          have hsum : ∑ n ∈ range (log.count i + q i), n = (log.count i + q i).choose 2 := by
            rw [sum_range_id, Nat.choose_two_right]
          rw [← hsum, sum_range_add]
          exact Nat.le_add_left _ _)

/-- Target-hit bound for a single oracle `i`: starting from a log containing no `i` entries, a
computation with budget `q` receives a fixed target value `target` from oracle `i` with
probability at most `q i / |spec.range i|`. -/
theorem runRandom_single_target_hit_prob_le {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (i : ι) (target : spec.range i) {log : spec.Log}
    (hzero : ∀ t, ⟨⟨i, t⟩, target⟩ ∉ log) :
    (A.runRandom log).toOuterMeasure {y | ∃ t, ⟨⟨i, t⟩, target⟩ ∈ y.2} ≤
      (q i : ℝ≥0∞) / Fintype.card (spec.range i) := by
  let bad : (l : spec.Log) → (x : spec.Query) → Set (spec.range x.1) :=
    fun _ x => {r | ∃ h : x.1 = i, (h ▸ r) = target}
  let ε : ι → ℕ → ℝ≥0∞ := fun j _ => if j = i then (1 : ℝ≥0∞) / Fintype.card (spec.range j) else 0
  have hbad (l : spec.Log) (x : spec.Query) :
      (uniform (spec.range x.1)).toOuterMeasure (bad l x) ≤ ε x.1 (l.count x.1) := by
    obtain ⟨j, t⟩ := x
    by_cases hj : j = i
    · subst hj
      have hset : bad l ⟨j, t⟩ = {target} := Set.ext fun r => by simp [bad]
      rw [hset, uniform_apply_set]
      simp [ε]
    · simp [bad, ε, hj]
  have hlogNo : ¬ log.Hits bad := by
    induction log with
    | nil => exact id
    | cons e rest ih =>
      obtain ⟨⟨j, x⟩, r⟩ := e
      rintro (⟨hj, hr⟩ | hrest)
      · subst hj; subst hr
        exact hzero x List.mem_cons_self
      · exact ih (fun t ht => hzero t (List.mem_cons_of_mem _ ht)) hrest
  have hhits (l : spec.Log) (h : ∃ t, ⟨⟨i, t⟩, target⟩ ∈ l) : l.Hits bad := by
    induction l with
    | nil => obtain ⟨_, ht⟩ := h; cases ht
    | cons e rest ih =>
      obtain ⟨t, ht⟩ := h
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (ih ⟨t, ht'⟩)
  calc (A.runRandom log).toOuterMeasure {y | ∃ t, ⟨⟨i, t⟩, target⟩ ∈ y.2}
      ≤ (A.runRandom log).toOuterMeasure {y | y.2.Hits bad} :=
        (A.runRandom log).toOuterMeasure.mono fun y hy => hhits y.2 hy
    _ ≤ ∑ j, ∑ n ∈ range (q j), ε j (log.count j + n) :=
        MultiOracleComp.hits_prob_le hbad hq hlogNo
    _ = (q i : ℝ≥0∞) / Fintype.card (spec.range i) := by
        simp [ε, sum_ite_irrel, div_eq_mul_inv]

end RunRandomExtras

/-! ## Unified configuration, single adversary, and AEAD INT-CTXT -/

/-- Unified configuration tying `Game234Config` (`MLWR` / `Game234`) to `XiphosAlg` (`Model` /
`Game01` / `Game12`) over `Secret = T.SecretVec` and `Matrix = T.Seed`. -/
structure UnifiedConfig (T : XiphosTypes) (Sample CtU CtMask CtTag : Type) (M : ℕ) where
  /-- Underlying `Game234Config` for the `M`-diversifier MLWR PKE and enclosing AEAD. -/
  cfg : Game234Config T T.SecretVec T.Seed Sample CtU CtMask CtTag M
  /-- The PKE encryption randomness distribution matches the uniform ROM output of `H_FO`. -/
  encSecretDist_eq : cfg.pke.encSecretDist = uniform T.FoRand
  /-- Encoding a real MLWR public key `(rho, roundProd rho s)` equals `alg.derivePk s rho`. -/
  encodePk_roundProd : ∀ (s : T.SecretVec) (rho : T.Seed),
    cfg.encodePk rho (cfg.pke.keyCfg.roundProd rho s) = cfg.alg.derivePk s rho
  /-- Encoding a real MLWR PKE ciphertext equals `alg.pkeEncrypt r (alg.derivePk s rho) m`. -/
  encodeCt_encrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
    cfg.encodeCt (cfg.pke.encrypt rho (cfg.pke.keyCfg.roundProd rho s) r m) =
      cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) m
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}` are pairwise distinct. -/
  diversifiers_injective : Function.Injective cfg.diversifiers

/-- A single adaptive IND-CCA2 + Berik U-12 adversary receiving the full `PublicView T M`
(`M` diversified public keys, classical `ivk_c`, and challenge `(epk*, C_enc*, ct_X*)`) and
making adaptive queries to all seven random oracles (`xiphosOracleSpec T`) and the 3-outcome
decryption oracle `O_Dec^{U12}` (`botStage1 | botStage2 | note`). -/
structure UnifiedCcaAdversary (T : XiphosTypes) (M : ℕ) where
  /-- Adaptive adversary computation given `PublicView T M`, returning a distinguishing bit. -/
  run : PublicView T M → CcaAdversary T Bool
  /-- Per-oracle direct random-oracle query budget. -/
  qRO : XiphosOracleId → ℕ
  /-- `O_Dec^{U12}` decryption-oracle query budget. -/
  qD : ℕ
  /-- Query budget certificate valid on every `PublicView T M`. -/
  queryBound : ∀ view, CcaQueryBound (run view) qRO qD

/-- A `q`-attempt one-ciphertext AEAD ciphertext-integrity (INT-CTXT) adversary: given one
challenge encryption `c* = aeadEncrypt k* pt` under a fresh uniform key `k*`, outputs at most
`maxQueries` candidate forgery ciphertexts. -/
structure AeadIntCtxtAdversary (AeadCt : Type*) where
  /-- Randomized forgery generator given the challenge AEAD ciphertext `c*`. -/
  forge : AeadCt → PMF (List AeadCt)
  /-- Upper bound on the number of forgery attempts returned. -/
  maxQueries : ℕ
  /-- Every returned list has length at most `maxQueries`. -/
  forge_len_le : ∀ cStar L, L ∈ (forge cStar).support → L.length ≤ maxQueries

/-- One-ciphertext AEAD INT-CTXT advantage of `B` on plaintext `pt`: the probability over a fresh
uniform key `k*` that `B` produces some ciphertext `c' ≠ aeadEncrypt k* pt` validly decrypting
under `k*`. Required for full hybrid IND-CCA2 when `dq.ctX = ct*` queries are permitted. -/
noncomputable def aeadIntCtxtAdvantage {T : XiphosTypes} (alg : XiphosAlg T)
    (pt : T.Plaintext) (B : AeadIntCtxtAdversary T.AeadCt) : ℝ≥0∞ :=
  ((uniform T.AeadKey).bind fun kStar =>
    let cStar := alg.aeadEncrypt kStar pt
    (B.forge cStar).map fun L =>
      decide (∃ c' ∈ L, c' ≠ cStar ∧ (alg.aeadDecrypt kStar c').isSome)) true

/-- AEAD INT-CTXT advantage is at most `1`. -/
theorem aeadIntCtxtAdvantage_le_one {T : XiphosTypes} (alg : XiphosAlg T)
    (pt : T.Plaintext) (B : AeadIntCtxtAdversary T.AeadCt) :
    aeadIntCtxtAdvantage alg pt B ≤ 1 :=
  PMF.coe_le_one _ true

/-! ## Computable adapters wiring one `UnifiedCcaAdversary` across all five games -/

/-- Build the Game 0 secret-keyed initial oracle log programming `H_div(matSeed, d_j) ↦ rho_j` for
all `j : Fin M`. Every entry lies inside `Game01BadKeys T matSeed z`. -/
def initLog01 {T : XiphosTypes} {M : ℕ} (diversifiers : Fin M → T.Div) (rho : Fin M → T.Seed)
    (matSeed _z : T.Seed) : (xiphosOracleSpec T).Log :=
  (List.finRange M).map fun j => ⟨⟨.H_div, (matSeed, diversifiers j)⟩, rho j⟩

/-- Outside `Game01BadKeys T matSeed z`, `initLog01` returns `none`. -/
theorem initLog01_outside_badKeys {T : XiphosTypes} {M : ℕ} (diversifiers : Fin M → T.Div)
    (rho : Fin M → T.Seed) (matSeed z : T.Seed) (x : (xiphosOracleSpec T).Query)
    (hx : x ∉ Game01BadKeys T matSeed z) :
    (initLog01 diversifiers rho matSeed z).dlookup x = none := by
  rw [List.dlookup_eq_none]
  intro hmem
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  apply hx
  left
  exact ⟨diversifiers j, hxe.symm⟩

/-- Per-oracle query budget for `toGame01Comp` derived from `(qRO, qD)`. -/
def game01Budget (qRO : XiphosOracleId → ℕ) (qD : ℕ) : XiphosOracleId → ℕ
  | .H_div => qRO .H_div + qD
  | .H_ct  => 1 + qRO .H_ct + qD
  | .H_ss  => 1 + qRO .H_ss + qD
  | .H_fb  => qRO .H_fb
  | .H_pk  => 1 + qRO .H_pk + qD
  | .H_FO  => 1 + qRO .H_FO + qD
  | .H_KDF => 1 + qRO .H_KDF + qD

/-- Per-oracle query budget for `compileCcaGame1` derived from `(qRO, qD)`. -/
def ccaGame1Budget (qRO : XiphosOracleId → ℕ) (qD : ℕ) : XiphosOracleId → ℕ
  | .H_div => qRO .H_div + qD
  | .H_ct  => qRO .H_ct + qD
  | .H_ss  => qRO .H_ss + qD
  | .H_fb  => qRO .H_fb
  | .H_pk  => qRO .H_pk + qD
  | .H_FO  => qRO .H_FO + qD
  | .H_KDF => qRO .H_KDF + qD

/-- Per-oracle query budget for `toGame2Adversary` (`queryPubPkhFin` + `compileCcaGame2`). -/
def game2Budget (M : ℕ) (qRO : XiphosOracleId → ℕ) (qD : ℕ) : XiphosOracleId → ℕ
  | .H_div => qRO .H_div
  | .H_ct  => qRO .H_ct + qD
  | .H_ss  => qRO .H_ss + qD
  | .H_fb  => qRO .H_fb
  | .H_pk  => M + qRO .H_pk
  | .H_FO  => qRO .H_FO
  | .H_KDF => qRO .H_KDF + qD

/-- Single-query budget for `decapU12Game1Comp`: at most 1 query to each oracle except `H_fb` (0). -/
def decap1UnitBudget : XiphosOracleId → ℕ
  | .H_fb => 0
  | _ => 1

/-- Single-query budget for `simDecapU12Comp`: at most 1 query to `H_ct`, `H_ss`, `H_KDF`, and 0
to `H_div`, `H_fb`, `H_pk`, `H_FO`. -/
def simDecapUnitBudget : XiphosOracleId → ℕ
  | .H_ct | .H_ss | .H_KDF => 1
  | _ => 0

/-- `decapU12Game1Suffix` makes at most 1 query to `H_div`, `H_pk`, and `H_FO`. -/
theorem decapU12Game1Suffix_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) (m : T.Msg) (pt : T.Plaintext) :
    (decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).QueryBound
      (fun i => match i with | .H_div | .H_pk | .H_FO => 1 | _ => 0) := by
  dsimp only [decapU12Game1Suffix]
  cases findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
  | some jh =>
    refine (MultiOracleComp.QueryBound.query fun pkhJ =>
      MultiOracleComp.QueryBound.query fun rPrime =>
        by split_ifs
           · cases alg.checkNote ivkC q.epk pt <;>
               exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)
           · exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)).mono fun j => ?_
    cases j <;> simp [Function.update]
  | none =>
    refine (MultiOracleComp.QueryBound.query fun rhoD =>
      MultiOracleComp.QueryBound.query fun pkhD =>
        MultiOracleComp.QueryBound.query fun rPrime =>
          by split_ifs
             · cases alg.checkNote ivkC q.epk pt <;>
                 exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)
             · exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)).mono fun j => ?_
    cases j <;> simp [Function.update]

/-- `decapU12Game1Comp` satisfies `QueryBound decap1UnitBudget`. -/
theorem decapU12Game1Comp_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    (decapU12Game1Comp alg s pubKeys unpubSeed ivkC q).QueryBound decap1UnitBudget := by
  dsimp only [decapU12Game1Comp]
  let qsuf : XiphosOracleId → ℕ := fun i => match i with | .H_div | .H_pk | .H_FO => 1 | _ => 0
  refine (MultiOracleComp.QueryBound.query fun cth =>
    MultiOracleComp.QueryBound.query fun ssX =>
      MultiOracleComp.QueryBound.query (q := qsuf) fun kEnc => ?_).mono fun j => ?_
  · cases alg.aeadDecrypt kEnc q.aeadCt with
    | none => exact MultiOracleComp.QueryBound.pure _ qsuf
    | some pt => exact decapU12Game1Suffix_queryBound alg s pubKeys unpubSeed ivkC q _ pt
  · cases j <;> simp [Function.update, decap1UnitBudget, qsuf]

/-- `compileCcaGame1` satisfies `QueryBound (ccaGame1Budget qRO qD)` whenever `A` satisfies
`CcaQueryBound A qRO qD`. -/
theorem compileCcaGame1_queryBound {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) :
    (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).QueryBound
      (ccaGame1Budget qRO qD) := by
  induction hq with
  | pure a qRO qD => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i t k qRO qD _ ih =>
    refine (MultiOracleComp.QueryBound.query fun r => ih r).mono fun j => ?_
    cases i <;> cases j <;> simp [Function.update, ccaGame1Budget]
  | @decQuery dq k qRO qD _ ih =>
    dsimp only [compileCcaGame1]
    split_ifs
    · refine (ih .botStage1).mono fun j => ?_
      cases j <;> simp [ccaGame1Budget]
    · refine ((decapU12Game1Comp_queryBound alg s pubKeys unpubSeed ivkC dq).bind ih).mono fun j => ?_
      cases j <;> simp [decap1UnitBudget, ccaGame1Budget] <;> omega

/-- Computable Game 0 → Game 1 adapter wiring `UnifiedCcaAdversary A` into
`Game01.game01_hop_prob_le`. Performs the five challenge RO evaluations (`H_pk`, `H_FO`, `H_ct`,
`H_ss`, `H_KDF`) and runs `compileCcaGame1` on `A.run view`. -/
def toGame01Comp {T : XiphosTypes} {Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (s : T.SecretVec) (rho : Fin M → T.Seed) (unpubSeed : T.Seed)
    (mStar : T.Msg) (b : Bool) (A : UnifiedCcaAdversary T M) :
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
  compileCcaGame1 cfg.alg s pubKeys unpubSeed cfg.ivkC view.challenge (A.run view)

/-- `toGame01Comp` satisfies `QueryBound (game01Budget A.qRO A.qD)`. -/
theorem toGame01Comp_queryBound {T : XiphosTypes} {Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (s : T.SecretVec) (rho : Fin M → T.Seed) (unpubSeed : T.Seed)
    (mStar : T.Msg) (b : Bool) (A : UnifiedCcaAdversary T M) :
    (toGame01Comp ucfg s rho unpubSeed mStar b A).QueryBound (game01Budget A.qRO A.qD) := by
  dsimp only [toGame01Comp]
  refine (MultiOracleComp.QueryBound.query fun pkhStar =>
    MultiOracleComp.QueryBound.query fun rStar =>
    MultiOracleComp.QueryBound.query fun cthStar =>
    MultiOracleComp.QueryBound.query fun ssStar =>
    MultiOracleComp.QueryBound.query fun kStar =>
      compileCcaGame1_queryBound _ _ _ _ _ _ (A.queryBound _)).mono fun j => ?_
  cases j <;> simp [Function.update, game01Budget, ccaGame1Budget]

/-- Computable Game 1 → Game 2 adapter extracting the `CcaAdversary` fed to
`Game12.game12_hop_prob_le` / `u12_zero_s_leakage_prob_le`. -/
def toGame12Adversary {T : XiphosTypes} {M : ℕ}
    (A : UnifiedCcaAdversary T M) (view : PublicView T M) : CcaAdversary T Bool :=
  A.run view

/-- `toGame12Adversary` inherits `A`'s exact `CcaQueryBound`. -/
theorem toGame12Adversary_queryBound {T : XiphosTypes} {M : ℕ}
    (A : UnifiedCcaAdversary T M) (view : PublicView T M) :
    CcaQueryBound (toGame12Adversary A view) A.qRO A.qD :=
  A.queryBound view

/-- Computably query `H_pk` on `pks 0, ..., pks (m - 1)` to build `pubPkh : Fin m → T.PkHash`
with zero `Classical.choice` or default value. -/
def queryPubPkhFin {T : XiphosTypes} :
    ∀ (m : ℕ), (Fin m → T.Pk) → MultiOracleComp (xiphosOracleSpec T) (Fin m → T.PkHash)
  | 0, _ => .pure Fin.elim0
  | m + 1, pks =>
    .query .H_pk (pks (Fin.last m)) fun pkhLast =>
      (queryPubPkhFin m (Fin.init pks)) >>= fun pkhInit =>
        .pure (Fin.snoc pkhInit pkhLast)

/-- `queryPubPkhFin m pks` makes `m` queries to `.H_pk` and `0` to every other oracle. -/
theorem queryPubPkhFin_queryBound {T : XiphosTypes} :
    ∀ (m : ℕ) (pks : Fin m → T.Pk),
      (queryPubPkhFin m pks).QueryBound (fun i => if i = .H_pk then m else 0)
  | 0, _ => MultiOracleComp.QueryBound.pure _ _
  | m + 1, pks => by
    dsimp only [queryPubPkhFin]
    refine (MultiOracleComp.QueryBound.query fun (pkhLast : T.PkHash) =>
      (queryPubPkhFin_queryBound m (Fin.init pks)).bind fun pkhInit =>
        MultiOracleComp.QueryBound.pure (α := Fin (m + 1) → T.PkHash)
          (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) (fun _ => 0)).mono fun j => ?_
    cases j <;> simp [Function.update]

/-- `simDecapU12Comp` satisfies `QueryBound simDecapUnitBudget`. -/
theorem simDecapU12Comp_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (q : DecapQuery T) :
    (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog q).QueryBound simDecapUnitBudget := by
  dsimp only [simDecapU12Comp]
  cases findRecordedFo? alg pubKeys pubPkh q.ctX advFoLog with
  | none => exact MultiOracleComp.QueryBound.pure _ _
  | some p =>
    refine (MultiOracleComp.QueryBound.query fun cth =>
      MultiOracleComp.QueryBound.query fun ssX =>
        MultiOracleComp.QueryBound.query (q := fun _ => 0) fun kEnc => ?_).mono fun j => ?_
    · cases alg.aeadDecrypt kEnc q.aeadCt with
      | none => exact MultiOracleComp.QueryBound.pure _ _
      | some pt =>
        dsimp only
        split_ifs
        · cases alg.checkNote ivkC q.epk pt <;> exact MultiOracleComp.QueryBound.pure _ _
        · exact MultiOracleComp.QueryBound.pure _ _
    · cases j <;> simp [Function.update, simDecapUnitBudget]

/-- `compileCcaGame2` makes at most `qRO .H_ct + qD`, `qRO .H_ss + qD`, `qRO .H_KDF + qD` queries
to `H_ct, H_ss, H_KDF` and at most `qRO` to `H_div, H_fb, H_pk, H_FO`. -/
theorem compileCcaGame2_queryBound {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    (compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).QueryBound
      (game2Budget 0 qRO qD) := by
  induction hq generalizing advFoLog with
  | pure a qRO qD => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i t k qRO qD _ ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      refine (MultiOracleComp.QueryBound.query fun r => ih r ((m, pkh, r) :: advFoLog)).mono fun j => ?_
      cases j <;> simp [Function.update, game2Budget]
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      all_goals
        refine (MultiOracleComp.QueryBound.query fun r => ih r advFoLog).mono fun j => ?_
        cases j <;> simp [Function.update, game2Budget]
  | @decQuery dq k qRO qD _ ih =>
    dsimp only [compileCcaGame2]
    split_ifs
    · refine (ih .botStage1 advFoLog).mono fun j => ?_
      cases j <;> simp [game2Budget]
    · refine ((simDecapU12Comp_queryBound alg pubKeys pubPkh ivkC advFoLog dq).bind
        (fun out => ih out advFoLog)).mono fun j => ?_
      cases j <;> simp [simDecapUnitBudget, game2Budget] <;> omega

/-- Computable Game 2 computation wiring `UnifiedCcaAdversary A` into `Game234`: first queries
`H_pk` on all `M` published keys to build `pubPkh`, then executes `compileCcaGame2` (zero access
to `s`). -/
def toGame2Comp {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (A : UnifiedCcaAdversary T M) (view : PublicView T M) :
    MultiOracleComp (xiphosOracleSpec T) Bool :=
  queryPubPkhFin M view.pubKeys >>= fun pubPkh =>
    compileCcaGame2 alg (fun j => (view.diversifiers j, view.pubKeys j)) pubPkh
      view.ivkC view.challenge (A.run view) []

/-- `toGame2Comp` satisfies `QueryBound (game2Budget M A.qRO A.qD)`. -/
theorem toGame2Comp_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (A : UnifiedCcaAdversary T M) (view : PublicView T M) :
    (toGame2Comp alg A view).QueryBound (game2Budget M A.qRO A.qD) := by
  dsimp only [toGame2Comp]
  refine ((queryPubPkhFin_queryBound M view.pubKeys).bind fun pubPkh =>
    compileCcaGame2_queryBound alg _ pubPkh view.ivkC view.challenge (A.queryBound view) []).mono
    fun j => ?_
  cases j <;> simp [game2Budget]

/-- Computable Game 2 → Game 3 → Game 4 adapter producing a `Game2Adversary T M` from a single
`UnifiedCcaAdversary T M`. -/
def toGame2Adversary {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (A : UnifiedCcaAdversary T M) : Game2Adversary T M where
  run := toGame2Comp alg A
  q := game2Budget M A.qRO A.qD
  queryBound := toGame2Comp_queryBound alg A

/-! ## Challenge-ciphertext guard, forgery collector, and direct-hit detector -/

/-- Computable wrapper answering every decryption query with `dq.ctX = challenge.ctX` directly
with `.botStage1`. -/
def guardCtStar {T : XiphosTypes} {α : Type} (challenge : DecapQuery T) :
    CcaAdversary T α → CcaAdversary T α
  | .pure a => .pure a
  | .roQuery i t k => .roQuery i t fun r => guardCtStar challenge (k r)
  | .decQuery dq k =>
    if dq.ctX = challenge.ctX then guardCtStar challenge (k .botStage1)
    else .decQuery dq fun out => guardCtStar challenge (k out)

/-- `guardCtStar` preserves `CcaQueryBound`. -/
theorem guardCtStar_queryBound {T : XiphosTypes} {α : Type} (challenge : DecapQuery T)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) :
    CcaQueryBound (guardCtStar challenge A) qRO qD := by
  induction hq with
  | pure a qRO qD => exact CcaQueryBound.pure a qRO qD
  | roQuery _ ih => exact CcaQueryBound.roQuery ih
  | decQuery _ ih =>
    dsimp only [guardCtStar]
    split_ifs
    · exact (ih .botStage1).mono (fun _ => le_rfl) (Nat.le_succ _)
    · exact CcaQueryBound.decQuery ih

/-- Computable wrapper identical to `guardCtStar` that also records every `dq.aeadCt` submitted
with `dq.ctX = challenge.ctX ∧ dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt`, used by
the one-ciphertext AEAD INT-CTXT reduction. -/
def guardCtStarCollect {T : XiphosTypes} (challenge : DecapQuery T) :
    CcaAdversary T Bool → List T.AeadCt → CcaAdversary T (Bool × List T.AeadCt)
  | .pure b, acc => .pure (b, acc)
  | .roQuery i t k, acc => .roQuery i t fun r => guardCtStarCollect challenge (k r) acc
  | .decQuery dq k, acc =>
    if dq.ctX = challenge.ctX then
      let acc' :=
        if dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt then dq.aeadCt :: acc else acc
      guardCtStarCollect challenge (k .botStage1) acc'
    else
      .decQuery dq fun out => guardCtStarCollect challenge (k out) acc

/-- `guardCtStarCollect` preserves `CcaQueryBound`. -/
theorem guardCtStarCollect_queryBound {T : XiphosTypes} (challenge : DecapQuery T)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (acc : List T.AeadCt) :
    CcaQueryBound (guardCtStarCollect challenge A acc) qRO qD := by
  induction hq generalizing acc with
  | pure a qRO qD => exact CcaQueryBound.pure _ qRO qD
  | roQuery _ ih => exact CcaQueryBound.roQuery fun r => ih r acc
  | @decQuery dq k qRO qD _ ih =>
    dsimp only [guardCtStarCollect]
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte]
      exact (ih .botStage1 _).mono (fun _ => le_rfl) (Nat.le_succ _)
    · simp only [hct, ↓reduceIte]
      exact CcaQueryBound.decQuery fun out => ih out acc

/-- Computable `UnifiedCcaAdversary` obtained by guarding `dq.ctX = view.challenge.ctX` on every
`view`. -/
def toGuardedUnifiedAdversary {T : XiphosTypes} {M : ℕ}
    (A : UnifiedCcaAdversary T M) : UnifiedCcaAdversary T M where
  run := fun view => guardCtStar view.challenge (A.run view)
  qRO := A.qRO
  qD := A.qD
  queryBound := fun view => guardCtStar_queryBound view.challenge (A.queryBound view)

/-- Computable Game 2 adversary for the guarded adversary `toGuardedUnifiedAdversary A`. -/
def toGuardedGame2Adversary {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (A : UnifiedCcaAdversary T M) : Game2Adversary T M :=
  toGame2Adversary alg (toGuardedUnifiedAdversary A)

/-- Computable wrapper returning `true` iff the wrapped `CcaAdversary` directly issues an
`.roQuery .H_FO (mStar, _)` or `.roQuery .H_ss (mStar, _)`. Independent of `pkhStar` and `cthStar`
so it commutes cleanly past fresh `pubLog` draws. -/
def detectDirectChalHit {T : XiphosTypes} {α : Type} (mStar : T.Msg) :
    CcaAdversary T α → Bool → CcaAdversary T Bool
  | .pure _, hit => .pure hit
  | .roQuery .H_FO (m, pkh) k, hit =>
    .roQuery .H_FO (m, pkh) fun r =>
      detectDirectChalHit mStar (k r) (hit || decide (m = mStar))
  | .roQuery .H_ss (m, cth) k, hit =>
    .roQuery .H_ss (m, cth) fun ss =>
      detectDirectChalHit mStar (k ss) (hit || decide (m = mStar))
  | .roQuery i t k, hit =>
    .roQuery i t fun r => detectDirectChalHit mStar (k r) hit
  | .decQuery dq k, hit =>
    .decQuery dq fun out => detectDirectChalHit mStar (k out) hit

/-- `detectDirectChalHit` preserves `CcaQueryBound`. -/
theorem detectDirectChalHit_queryBound {T : XiphosTypes} {α : Type} (mStar : T.Msg)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (hit : Bool) :
    CcaQueryBound (detectDirectChalHit mStar A hit) qRO qD := by
  induction hq generalizing hit with
  | pure a qRO qD => exact CcaQueryBound.pure hit qRO qD
  | @roQuery i t k qRO qD _ ih =>
    cases i with
    | H_FO => exact CcaQueryBound.roQuery fun r => ih r _
    | H_ss => exact CcaQueryBound.roQuery fun ss => ih ss _
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals exact CcaQueryBound.roQuery fun r => ih r hit
  | decQuery _ ih => exact CcaQueryBound.decQuery fun out => ih out hit

/-! ## The five unified games (all driven by one `UnifiedCcaAdversary A`) -/

section UnifiedGames

variable {T : XiphosTypes} {Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

/-- **Unified Game 0** (real `M`-diversifier Xiphos IND-CCA2 + Berik U-12 game): `matSeed` and
`z` are secret uniform seeds with `H_div(matSeed, d_j) = rho_j`, the challenge tuple is generated
via the five random oracles (`H_pk`, `H_FO`, `H_ct`, `H_ss`, `H_KDF`), and `O_Dec^{U12}` runs
with the real shared Xiphos secret vector `s`. -/
noncomputable def unifiedGame0Dist
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Seed).bind fun unpubSeed =>
        (uniform T.Msg).bind fun mStar =>
          ((uniform T.Seed).bind fun matSeed =>
            (uniform T.Seed).bind fun z =>
              (toGame01Comp ucfg s rho unpubSeed mStar b A).runRandom
                (initLog01 ucfg.cfg.diversifiers rho matSeed z)).map Prod.fst

/-- **Unified Game 1** (decoupled matrix seeds `rho_j`): identical to `unifiedGame0Dist`, except
`H_div(matSeed, ·)` and `H_fb(z, ·)` are decoupled from `rho_j` (initial log `[]`). -/
noncomputable def unifiedGame1Dist
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Seed).bind fun unpubSeed =>
        (uniform T.Msg).bind fun mStar =>
          ((toGame01Comp ucfg s rho unpubSeed mStar b A).runRandom []).map Prod.fst

/-- **Unified Game 2** (secret-free `O_Dec^{U12}` simulator): `game2Dist` driven by
`toGame2Adversary ucfg.cfg.alg A` (zero access to `s`). -/
noncomputable def unifiedGame2Dist
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  game2Dist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

/-- **Unified Game 3** (challenge ROs `H_FO`, `H_ss`, `H_KDF` decoupled): `game3Dist` driven by
`toGame2Adversary ucfg.cfg.alg A`. -/
noncomputable def unifiedGame3Dist
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  game3Dist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

/-- **Unified Game 4** (uniform `M` keys, uniform `ct*_X`, and independent AEAD key `k*`):
`game4Dist` driven by `toGame2Adversary ucfg.cfg.alg A`. -/
noncomputable def unifiedGame4Dist
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  game4Dist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

/-! ## Hop 0 → 1, Hop 2 → 3, and Hop 3 → 4 (direct wiring) -/

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- **Unified Game 0 → Game 1 hop (`unified_game01_hop_prob_le`).** Directly wires
`toGame01Comp` into `Game01.game01_hop_prob_le`, decoupling `H_div(matSeed, d_j)` and `H_fb(z, ·)`
with error at most `(A.qRO .H_div + A.qD + A.qRO .H_fb) / |Seed|`. -/
theorem unified_game01_hop_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame1Dist ucfg A b) ≤
      ((A.qRO .H_div + A.qD + A.qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed := by
  unfold unifiedGame0Dist unifiedGame1Dist
  let B : ℝ≥0∞ := ((A.qRO .H_div + A.qD + A.qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed
  refine (pmfDist_bind_le _ _ _ (fun _ => B) fun s =>
    (pmfDist_bind_le _ _ _ (fun _ => B) fun rho =>
      (pmfDist_bind_le _ _ _ (fun _ => B) fun unpubSeed =>
        (pmfDist_bind_le _ _ _ (fun _ => B) fun mStar => ?_).trans
          (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
        (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
      (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
    (by simp only [pmf_tsum_mul_const]; exact le_rfl)
  have h := game01_hop_prob_le (toGame01Comp_queryBound ucfg s rho unpubSeed mStar b A)
    (initLog01 ucfg.cfg.diversifiers rho)
    (initLog01_outside_badKeys ucfg.cfg.diversifiers rho) ({true} : Set Bool)
  have hdist := pmfDist_le_of_outerMeasure' _ _ h.1 h.2
  simpa [B, game01Budget, Nat.cast_add, add_assoc] using hdist

/-- **Unified Game 2 → Game 3 hop (`unified_game23_hop_prob_le`).** Directly wires
`toGame2Adversary` into `Game234.game23_hop_prob_le` and `MLWR.mKey_listOwCpa_prob_le` (zero
factor-of-`M` hybrid loss). -/
theorem unified_game23_hop_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame2Dist ucfg A b) (unifiedGame3Dist ucfg A b) ≤
      mlwrAdvantage ucfg.cfg.pke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.pke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.pke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret := by
  let A2 := toGame2Adversary ucfg.cfg.alg A
  have h23 := game23_hop_prob_le ucfg.cfg A2 b
  have how := mKey_listOwCpa_prob_le ucfg.cfg.pke (game23OwCpaAdversary ucfg.cfg A2 b)
  refine h23.trans ((add_le_add_left how _).trans ?_)
  simp [A2, toGame2Adversary, game2Budget, game23OwCpaAdversary, add_assoc]

/-- **Unified Game 3 → Game 4 hop (`unified_game34_hop_prob_le`).** Directly wires
`toGame2Adversary` into `Game234.game34_hop_prob_le` (one-shot `M`-block + `1`-block MLWR). -/
theorem unified_game34_hop_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame3Dist ucfg A b) (unifiedGame4Dist ucfg A b) ≤
      mlwrAdvantage ucfg.cfg.pke.keyCfg M
        (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
      mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
        (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) :=
  game34_hop_prob_le ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

/-- Pre-populated `H_pk` log for `pks : Fin m → T.Pk` and `pkhs : Fin m → T.PkHash`. Definitionally
equal to `setupPubPkLog (fun j => (d j, pks j)) pkhs`. -/
def pkLog {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk) (pkhs : Fin m → T.PkHash) :
    (xiphosOracleSpec T).Log :=
  (List.finRange m).map fun j => ⟨⟨.H_pk, pks j⟩, pkhs j⟩

/-- `pkLog` has no duplicate keys whenever `pks` is injective. -/
private theorem pkLog_nodupKeys {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (hinj : Function.Injective pks) :
    (pkLog pks pkhs).NodupKeys := by
  rw [List.NodupKeys, pkLog, List.keys, List.map_map]
  refine List.Nodup.map ?_ (List.nodup_finRange m)
  intro j₁ j₂ heq
  exact hinj (eq_of_heq (Sigma.mk.inj heq).2)

/-- Lookup in `pkLog` for a key `pks j` returns `some (pkhs j)` when `pks` is injective. -/
private theorem pkLog_dlookup_self {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (hinj : Function.Injective pks) (j : Fin m) :
    (pkLog pks pkhs).dlookup ⟨.H_pk, pks j⟩ = some (pkhs j) :=
  Option.mem_def.mp (List.mem_dlookup (pkLog_nodupKeys pks pkhs hinj)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

/-- Lookup in `pkLog` for any query not of the form `⟨.H_pk, pks j⟩` returns `none`. -/
private theorem pkLog_dlookup_none {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (x : (xiphosOracleSpec T).Query)
    (hx : ∀ j : Fin m, x ≠ ⟨.H_pk, pks j⟩) :
    (pkLog pks pkhs).dlookup x = none := by
  rw [List.dlookup_eq_none]
  intro hmem
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  exact hx j hxe.symm

/-- `dlookup` on an appended log checks the prefix first, falling back to the suffix on `none`. -/
private theorem dlookup_append_eq {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] (l₁ l₂ : spec.Log) (x : spec.Query) :
    (l₁ ++ l₂).dlookup x = match l₁.dlookup x with | some r => some r | none => l₂.dlookup x := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k, v⟩ := e
    by_cases hxk : x = k
    · subst hxk; simp [List.dlookup_cons_eq]
    · have hkx : k ≠ x := Ne.symm hxk
      simp only [List.cons_append, List.dlookup, hkx, ↓reduceDIte]
      exact ih

/-- Running `queryPubPkhFin m pks >>= cont` from any log disjoint from `{⟨.H_pk, pks j⟩}` equals
sampling `pubPkh ← uniform (Fin m → T.PkHash)` and running `cont pubPkh` from
`pkLog pks pubPkh ++ log`. -/
theorem queryPubPkhFin_runRandom_bind_eq {T : XiphosTypes} :
    ∀ (m : ℕ) (pks : Fin m → T.Pk) (_hinj : Function.Injective pks)
      (log : (xiphosOracleSpec T).Log)
      (_hdisj : ∀ j : Fin m, log.dlookup ⟨.H_pk, pks j⟩ = none)
      (cont : (Fin m → T.PkHash) → MultiOracleComp (xiphosOracleSpec T) Bool),
      (((queryPubPkhFin m pks >>= cont).runRandom log).map Prod.fst) =
        (uniform (Fin m → T.PkHash)).bind fun pubPkh =>
          ((cont pubPkh).runRandom (pkLog pks pubPkh ++ log)).map Prod.fst
  | 0, pks, _, log, _, cont => by
    have huniq : ∀ f : Fin 0 → T.PkHash, f = Fin.elim0 := fun f => funext fun i => Fin.elim0 i
    ext b
    rw [PMF.bind_apply, tsum_fintype]
    have hsum : ∑ pubPkh : Fin 0 → T.PkHash,
        (uniform (Fin 0 → T.PkHash)) pubPkh *
          (((cont pubPkh).runRandom (pkLog pks pubPkh ++ log)).map Prod.fst) b =
        (((cont Fin.elim0).runRandom (pkLog pks Fin.elim0 ++ log)).map Prod.fst) b := by
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [uniform_apply]
      · intro f _ hf; exact absurd (huniq f) hf
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    rfl
  | m + 1, pks, hinj, log, hdisj, cont => by
    have hinjInit : Function.Injective (Fin.init pks) := fun i j hij =>
      Fin.castSucc_injective m (hinj hij)
    have hbind : (queryPubPkhFin (m + 1) pks >>= cont) =
        .query .H_pk (pks (Fin.last m)) fun pkhLast =>
          (queryPubPkhFin m (Fin.init pks)) >>= fun pkhInit =>
            cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) := by
      dsimp only [queryPubPkhFin, Bind.bind, MultiOracleComp.bind]
      congr 1; funext pkhLast
      have hassoc : ∀ (c : MultiOracleComp (xiphosOracleSpec T) (Fin m → T.PkHash))
          (f : (Fin m → T.PkHash) → Fin (m + 1) → T.PkHash)
          (g : (Fin (m + 1) → T.PkHash) → MultiOracleComp (xiphosOracleSpec T) Bool),
          (c.bind fun x => MultiOracleComp.pure (f x)).bind g = c.bind fun x => g (f x) := by
        intro c f g
        induction c with
        | pure a => rfl
        | query i t k ih =>
          dsimp only [MultiOracleComp.bind]
          congr 1; funext r; exact ih r
      exact hassoc _ _ _
    rw [hbind]
    simp only [MultiOracleComp.runRandom, hdisj (Fin.last m), PMF.map_bind]
    have hstep (pkhLast : T.PkHash) :
        (((queryPubPkhFin m (Fin.init pks) >>= fun pkhInit =>
            cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast)).runRandom
            (⟨⟨.H_pk, pks (Fin.last m)⟩, pkhLast⟩ :: log)).map Prod.fst) =
        (uniform (Fin m → T.PkHash)).bind fun pkhInit =>
          ((cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast)).runRandom
            (pkLog pks (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) ++ log)).map Prod.fst := by
      have hdisj' : ∀ j : Fin m,
          (⟨⟨.H_pk, pks (Fin.last m)⟩, pkhLast⟩ :: log).dlookup ⟨.H_pk, Fin.init pks j⟩ = none := by
        intro j
        have hne : (⟨.H_pk, Fin.init pks j⟩ : (xiphosOracleSpec T).Query) ≠
            ⟨.H_pk, pks (Fin.last m)⟩ := by
          intro h
          have heq := eq_of_heq (Sigma.mk.inj h).2
          exact (Fin.castSucc_lt_last j).ne (hinj heq)
        simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]
        exact hdisj j.castSucc
      rw [queryPubPkhFin_runRandom_bind_eq m (Fin.init pks) hinjInit _ hdisj']
      refine congrArg ((uniform (Fin m → T.PkHash)).bind ·) (funext fun pkhInit => ?_)
      refine runRandom_fst_congr _ fun x => ?_
      rw [dlookup_append_eq (spec := xiphosOracleSpec T),
        dlookup_append_eq (spec := xiphosOracleSpec T)]
      by_cases hlast : x = ⟨.H_pk, pks (Fin.last m)⟩
      · subst hlast
        have hnotInit : ∀ j : Fin m, (⟨.H_pk, pks (Fin.last m)⟩ : (xiphosOracleSpec T).Query) ≠
            ⟨.H_pk, Fin.init pks j⟩ := by
          intro j h
          exact (Fin.castSucc_lt_last j).ne (hinj (eq_of_heq (Sigma.mk.inj h).2).symm)
        rw [pkLog_dlookup_none _ _ _ hnotInit, List.dlookup_cons_eq,
          pkLog_dlookup_self pks _ hinj (Fin.last m)]
        simp [Fin.snoc_last]
      · by_cases hex : ∃ j : Fin m, x = ⟨.H_pk, Fin.init pks j⟩
        · obtain ⟨j, rfl⟩ := hex
          rw [pkLog_dlookup_self (Fin.init pks) pkhInit hinjInit j]
          have hself := pkLog_dlookup_self pks
            (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) hinj j.castSucc
          rw [show Fin.init pks j = pks j.castSucc from rfl, hself]
          simp [Fin.snoc_castSucc]
        · have hnotInit : ∀ j : Fin m, x ≠ ⟨.H_pk, Fin.init pks j⟩ := fun j h => hex ⟨j, h⟩
          have hnotAll : ∀ j : Fin (m + 1), x ≠ ⟨.H_pk, pks j⟩ := by
            intro j
            exact Fin.lastCases hlast (fun j' => hnotInit j') j
          rw [pkLog_dlookup_none _ _ _ hnotInit, pkLog_dlookup_none _ _ _ hnotAll]
          simp only [List.dlookup, Ne.symm hlast, ↓reduceDIte]
    simp_rw [hstep]
    rw [PMF.bind_comm]
    have hsplit := uniform_fin_succ_split (M := m) (α := T.PkHash)
    have hsnoc :
        ((uniform (Fin m → T.PkHash)).bind fun pkhInit =>
          (uniform T.PkHash).bind fun pkhLast =>
            ((cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast)).runRandom
              (pkLog pks (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) ++ log)).map Prod.fst) =
        (((uniform (Fin m → T.PkHash)).bind fun pkhInit =>
          (uniform T.PkHash).map fun pkhLast => (pkhInit, pkhLast)).bind fun p =>
            ((cont (Fin.snoc (α := fun _ => T.PkHash) p.1 p.2)).runRandom
              (pkLog pks (Fin.snoc (α := fun _ => T.PkHash) p.1 p.2) ++ log)).map Prod.fst) := by
      simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hsnoc, ← hsplit, PMF.bind_map]
    refine congrArg ((uniform (Fin (m + 1) → T.PkHash)).bind ·) (funext fun pubPkh => ?_)
    have heq : Fin.snoc (α := fun _ => T.PkHash) (Fin.init pubPkh) (pubPkh (Fin.last m)) = pubPkh := by
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, Fin.init]
    dsimp only [Function.comp_def]
    rw [heq]

/-- **Unified Game 1 equals `compileCcaGame1` on `game2Log`.** Running `toGame01Comp` from `[]`
samples `(pkhStar, rStar, cthStar, ssStar, kStar)` uniformly and builds a log lookup-equivalent to
`ucfg.cfg.game2Log`. -/
theorem unifiedGame1Dist_eq_game2Log {T : XiphosTypes} {Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    unifiedGame1Dist ucfg A b =
      ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          let inst : MLWRInstance T.Seed Sample M :=
            (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
          (uniform T.Msg).bind fun mStar =>
            ucfg.cfg.pke.encSecretDist.bind fun rStar =>
              let ctRaw := ucfg.cfg.pke.encrypt (inst.1 ucfg.cfg.challengeIdx)
                (inst.2 ucfg.cfg.challengeIdx) rStar mStar
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.SharedSecret).bind fun ssStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      (uniform T.Seed).bind fun unpubSeed =>
                        let view := ucfg.cfg.toPublicView inst ctRaw
                          (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                        let pubKeys : Fin M → T.Div × T.Pk :=
                          fun j => (ucfg.cfg.diversifiers j, view.pubKeys j)
                        let log := ucfg.cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
                        ((compileCcaGame1 ucfg.cfg.alg s pubKeys unpubSeed ucfg.cfg.ivkC
                          view.challenge (A.run view)).runRandom log).map Prod.fst := by
  unfold unifiedGame1Dist
  refine congrArg (ucfg.cfg.pke.keyCfg.secretDist.bind ·) (funext fun s => ?_)
  refine congrArg ((uniform (Fin M → T.Seed)).bind ·) (funext fun rho => ?_)
  rw [PMF.bind_comm (uniform T.Seed) (uniform T.Msg)]
  refine congrArg ((uniform T.Msg).bind ·) (funext fun mStar => ?_)
  rw [ucfg.encSecretDist_eq]
  have hinner (unpubSeed : T.Seed) :
      ((toGame01Comp ucfg s rho unpubSeed mStar b A).runRandom []).map Prod.fst =
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.FoRand).bind fun rStar =>
            let inst : MLWRInstance T.Seed Sample M :=
              (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
            let ctRaw := ucfg.cfg.pke.encrypt (inst.1 ucfg.cfg.challengeIdx)
              (inst.2 ucfg.cfg.challengeIdx) rStar mStar
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.SharedSecret).bind fun ssStar =>
                (uniform T.AeadKey).bind fun kStar =>
                  let view := ucfg.cfg.toPublicView inst ctRaw
                    (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                  let pubKeys : Fin M → T.Div × T.Pk :=
                    fun j => (ucfg.cfg.diversifiers j, view.pubKeys j)
                  let log := ucfg.cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
                  ((compileCcaGame1 ucfg.cfg.alg s pubKeys unpubSeed ucfg.cfg.ivkC
                    view.challenge (A.run view)).runRandom log).map Prod.fst := by
    simp only [toGame01Comp, MultiOracleComp.runRandom, List.dlookup, PMF.map_bind,
      Sigma.mk.injEq, reduceCtorEq, false_and, ↓reduceDIte]
    refine congrArg ((uniform T.PkHash).bind ·) (funext fun pkhStar => ?_)
    refine congrArg ((uniform T.FoRand).bind ·) (funext fun rStar => ?_)
    refine congrArg ((uniform T.CtHash).bind ·) (funext fun cthStar => ?_)
    refine congrArg ((uniform T.SharedSecret).bind ·) (funext fun ssStar => ?_)
    refine congrArg ((uniform T.AeadKey).bind ·) (funext fun kStar => ?_)
    refine runRandom_fst_congr _ fun x => ?_
    have hpkEq : ucfg.cfg.encodePk (rho ucfg.cfg.challengeIdx)
        (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) =
        ucfg.cfg.alg.derivePk s (rho ucfg.cfg.challengeIdx) :=
      ucfg.encodePk_roundProd s (rho ucfg.cfg.challengeIdx)
    obtain ⟨i, t⟩ := x
    cases i with
    | H_pk =>
      simp only [Game234Config.game2Log, Game234Config.game25Log, Game234Config.pubLog]
      rw [hpkEq]
      by_cases ht : ucfg.cfg.alg.derivePk s (rho ucfg.cfg.challengeIdx) = t
      · subst ht
        simp [List.dlookup]
      · simp [List.dlookup, ht]
    | H_div | H_ct | H_ss | H_fb | H_FO | H_KDF =>
      all_goals
        simp [Game234Config.game2Log, Game234Config.game25Log, Game234Config.pubLog,
          List.dlookup, hpkEq]
  simp_rw [hinner]
  rw [PMF.bind_comm (uniform T.Seed) (uniform T.PkHash)]
  have hcommR :
      ((uniform T.PkHash).bind fun pkhStar =>
        (uniform T.Seed).bind fun unpubSeed =>
          (uniform T.FoRand).bind fun rStar =>
            let inst : MLWRInstance T.Seed Sample M :=
              (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
            let ctRaw := ucfg.cfg.pke.encrypt (inst.1 ucfg.cfg.challengeIdx)
              (inst.2 ucfg.cfg.challengeIdx) rStar mStar
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.SharedSecret).bind fun ssStar =>
                (uniform T.AeadKey).bind fun kStar =>
                  let view := ucfg.cfg.toPublicView inst ctRaw
                    (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                  let pubKeys : Fin M → T.Div × T.Pk :=
                    fun j => (ucfg.cfg.diversifiers j, view.pubKeys j)
                  let log := ucfg.cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
                  ((compileCcaGame1 ucfg.cfg.alg s pubKeys unpubSeed ucfg.cfg.ivkC
                    view.challenge (A.run view)).runRandom log).map Prod.fst) =
      ((uniform T.FoRand).bind fun rStar =>
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.Seed).bind fun unpubSeed =>
            let inst : MLWRInstance T.Seed Sample M :=
              (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
            let ctRaw := ucfg.cfg.pke.encrypt (inst.1 ucfg.cfg.challengeIdx)
              (inst.2 ucfg.cfg.challengeIdx) rStar mStar
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.SharedSecret).bind fun ssStar =>
                (uniform T.AeadKey).bind fun kStar =>
                  let view := ucfg.cfg.toPublicView inst ctRaw
                    (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                  let pubKeys : Fin M → T.Div × T.Pk :=
                    fun j => (ucfg.cfg.diversifiers j, view.pubKeys j)
                  let log := ucfg.cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
                  ((compileCcaGame1 ucfg.cfg.alg s pubKeys unpubSeed ucfg.cfg.ivkC
                    view.challenge (A.run view)).runRandom log).map Prod.fst) := by
    calc _ = ((uniform T.PkHash).bind fun pkhStar =>
              (uniform T.FoRand).bind fun rStar =>
                (uniform T.Seed).bind fun unpubSeed => _) :=
          congrArg ((uniform T.PkHash).bind ·) (funext fun pkhStar =>
            PMF.bind_comm (uniform T.Seed) (uniform T.FoRand) _)
      _ = _ := PMF.bind_comm (uniform T.PkHash) (uniform T.FoRand) _
  rw [hcommR]
  refine congrArg ((uniform T.FoRand).bind ·) (funext fun rStar => ?_)
  refine congrArg ((uniform T.PkHash).bind ·) (funext fun pkhStar => ?_)
  rw [PMF.bind_comm (uniform T.Seed) (uniform T.CtHash)]
  refine congrArg ((uniform T.CtHash).bind ·) (funext fun cthStar => ?_)
  rw [PMF.bind_comm (uniform T.Seed) (uniform T.SharedSecret)]
  refine congrArg ((uniform T.SharedSecret).bind ·) (funext fun ssStar => ?_)
  exact PMF.bind_comm (uniform T.Seed) (uniform T.AeadKey) _

/-! ## Challenge-FO-skipping Game 1 compiler and deterministic hit characterization -/

/-- Variant of `decapU12Game1Suffix` that immediately returns `.botStage1` if `m = mStar` and the
recovered published diversifier is `challengeIdx`, without querying `H_FO`. On `game2Log`, this is
identically equal to `decapU12Game1Suffix` for every query `q` with `q.ctX ≠ ctStar`. -/
def decapU12Game1SuffixSkipChalFo {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challengeIdx : Fin M) (mStar : T.Msg)
    (q : DecapQuery T) (m : T.Msg) (pt : T.Plaintext) :
    MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
  let d := alg.extractDiv pt
  match findPublishedDiv? pubKeys d (List.finRange M) with
  | some ⟨j, _⟩ =>
    let pkJ := (pubKeys j).2
    .query .H_pk pkJ fun pkhJ =>
    if m = mStar ∧ j = challengeIdx then .pure .botStage1
    else
      .query .H_FO (m, pkhJ) fun rPrime =>
      if q.ctX = alg.pkeEncrypt rPrime pkJ m then
        match alg.checkNote ivkC q.epk pt with
        | none => .pure .botStage2
        | some n => .pure (.note n)
      else
        .pure .botStage1
  | none =>
    .query .H_div (unpubSeed, d) fun rhoD =>
    let pkD := alg.derivePk s rhoD
    .query .H_pk pkD fun pkhD =>
    .query .H_FO (m, pkhD) fun rPrime =>
    if q.ctX = alg.pkeEncrypt rPrime pkD m then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure .botStage2
      | some n => .pure (.note n)
    else
      .pure .botStage1

/-- Variant of `decapU12Game1Comp` using `decapU12Game1SuffixSkipChalFo`. -/
def decapU12Game1CompSkipChalFo {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challengeIdx : Fin M) (mStar : T.Msg) (q : DecapQuery T) :
    MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
  let m := alg.pkeDecrypt s q.ctX
  let ecdhSS := alg.kaAgree ivkC q.epk
  .query .H_ct q.ctX fun cth =>
  .query .H_ss (m, cth) fun ssX =>
  .query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
  match alg.aeadDecrypt kEnc q.aeadCt with
  | none => .pure .botStage1
  | some pt => decapU12Game1SuffixSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar q m pt

/-- Compile a `CcaAdversary` against `decapU12Game1CompSkipChalFo`. -/
def compileCcaGame1SkipChalFo {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg) :
    CcaAdversary T α → MultiOracleComp (xiphosOracleSpec T) α
  | .pure a => .pure a
  | .roQuery i t k => .query i t fun r =>
      compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar (k r)
  | .decQuery dq k =>
    if dq = challenge then
      compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (k .botStage1)
    else
      (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq) >>= fun out =>
        compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar (k out)

/-- `decapU12Game1SuffixSkipChalFo` makes at most 1 query to `H_div`, `H_pk`, and `H_FO`. -/
theorem decapU12Game1SuffixSkipChalFo_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challengeIdx : Fin M) (mStar : T.Msg)
    (q : DecapQuery T) (m : T.Msg) (pt : T.Plaintext) :
    (decapU12Game1SuffixSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar q m pt).QueryBound
      (fun i => match i with | .H_div | .H_pk | .H_FO => 1 | _ => 0) := by
  dsimp only [decapU12Game1SuffixSkipChalFo]
  cases findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
  | some jh =>
    refine (MultiOracleComp.QueryBound.query (q := fun i => if i = .H_FO then 1 else 0)
      fun pkhJ => ?_).mono fun j => ?_
    · split_ifs
      · exact MultiOracleComp.QueryBound.pure _ _
      · refine (MultiOracleComp.QueryBound.query (q := fun _ => 0) fun rPrime => ?_).mono fun j => ?_
        · split_ifs
          · cases alg.checkNote ivkC q.epk pt <;>
              exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)
          · exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)
        · cases j <;> simp [Function.update]
    · cases j <;> simp [Function.update]
  | none =>
    refine (MultiOracleComp.QueryBound.query fun rhoD =>
      MultiOracleComp.QueryBound.query fun pkhD =>
        MultiOracleComp.QueryBound.query fun rPrime =>
          by split_ifs
             · cases alg.checkNote ivkC q.epk pt <;>
                 exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)
             · exact MultiOracleComp.QueryBound.pure _ (fun _ => 0)).mono fun j => ?_
    cases j <;> simp [Function.update]

/-- `decapU12Game1CompSkipChalFo` satisfies `QueryBound decap1UnitBudget`. -/
theorem decapU12Game1CompSkipChalFo_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challengeIdx : Fin M) (mStar : T.Msg) (q : DecapQuery T) :
    (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar q).QueryBound
      decap1UnitBudget := by
  dsimp only [decapU12Game1CompSkipChalFo]
  let qsuf : XiphosOracleId → ℕ := fun i => match i with | .H_div | .H_pk | .H_FO => 1 | _ => 0
  refine (MultiOracleComp.QueryBound.query fun cth =>
    MultiOracleComp.QueryBound.query fun ssX =>
      MultiOracleComp.QueryBound.query (q := qsuf) fun kEnc => ?_).mono fun j => ?_
  · cases alg.aeadDecrypt kEnc q.aeadCt with
    | none => exact MultiOracleComp.QueryBound.pure _ qsuf
    | some pt =>
      exact decapU12Game1SuffixSkipChalFo_queryBound alg s pubKeys unpubSeed ivkC challengeIdx
        mStar q _ pt
  · cases j <;> simp [Function.update, decap1UnitBudget, qsuf]

/-- `compileCcaGame1SkipChalFo` satisfies `QueryBound (ccaGame1Budget qRO qD)`. -/
theorem compileCcaGame1SkipChalFo_queryBound {T : XiphosTypes} {M : ℕ} {α : Type}
    (alg : XiphosAlg T) (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) :
    (compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar A).QueryBound
      (ccaGame1Budget qRO qD) := by
  induction hq with
  | pure a qRO qD => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i t k qRO qD _ ih =>
    refine (MultiOracleComp.QueryBound.query fun r => ih r).mono fun j => ?_
    cases i <;> cases j <;> simp [Function.update, ccaGame1Budget]
  | @decQuery dq k qRO qD _ ih =>
    dsimp only [compileCcaGame1SkipChalFo]
    split_ifs
    · refine (ih .botStage1).mono fun j => ?_
      cases j <;> simp [ccaGame1Budget]
    · refine ((decapU12Game1CompSkipChalFo_queryBound alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq).bind ih).mono fun j => ?_
      cases j <;> simp [decap1UnitBudget, ccaGame1Budget] <;> omega

/-- On any log already containing `H_pk(pk*) = pkh*` and `H_FO(m*, pkh*) = r*`, and for any query
`q` with `q.ctX ≠ alg.pkeEncrypt r* pk* m*`, `decapU12Game1Comp` and `decapU12Game1CompSkipChalFo`
produce the exact same `runRandom` distribution (including the output log!). -/
theorem decapU12Game1Comp_eq_skipChalFo_on_game2Log {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challengeIdx : Fin M) (mStar : T.Msg) (pkhStar : T.PkHash)
    (rStar : T.FoRand) (q : DecapQuery T)
    (hneCt : q.ctX ≠ alg.pkeEncrypt rStar (pubKeys challengeIdx).2 mStar)
    (log : (xiphosOracleSpec T).Log)
    (hpk : log.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar)
    (hfo : log.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar) :
    (decapU12Game1Comp alg s pubKeys unpubSeed ivkC q).runRandom log =
      (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar q).runRandom log := by
  have hsuf (m : T.Msg) (pt : T.Plaintext) (l : (xiphosOracleSpec T).Log)
      (hpk' : l.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar)
      (hfo' : l.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar) :
      (decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom l =
        (decapU12Game1SuffixSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar q m pt).runRandom l := by
    dsimp only [decapU12Game1Suffix, decapU12Game1SuffixSkipChalFo]
    cases findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
    | none => rfl
    | some jh =>
      obtain ⟨j, _⟩ := jh
      by_cases hcond : m = mStar ∧ j = challengeIdx
      · obtain ⟨rfl, rfl⟩ := hcond
        simp [MultiOracleComp.runRandom, hpk', hfo', hneCt]
      · simp only [ite_eq_right hcond]
        rfl
  have hstep (i : XiphosOracleId) (hni : i ≠ .H_pk ∧ i ≠ .H_FO)
      (t : (xiphosOracleSpec T).domain i)
      (k₁ k₂ : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note))
      (l : (xiphosOracleSpec T).Log)
      (hpk' : l.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar)
      (hfo' : l.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar)
      (hk : ∀ r l', l'.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar →
        l'.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar →
        (k₁ r).runRandom l' = (k₂ r).runRandom l') :
      ((MultiOracleComp.query i t k₁).runRandom l) =
        ((MultiOracleComp.query i t k₂).runRandom l) := by
    simp only [MultiOracleComp.runRandom]
    cases l.dlookup ⟨i, t⟩ with
    | some r => exact hk r l hpk' hfo'
    | none =>
      refine congrArg ((uniform _).bind ·) (funext fun r => ?_)
      have hne1 : (⟨.H_pk, (pubKeys challengeIdx).2⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
        intro h; cases h; exact hni.1 rfl
      have hne2 : (⟨.H_FO, (mStar, pkhStar)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
        intro h; cases h; exact hni.2 rfl
      exact hk r _ (by rw [List.dlookup_cons_ne _ _ hne1, hpk'])
        (by rw [List.dlookup_cons_ne _ _ hne2, hfo'])
  dsimp only [decapU12Game1Comp, decapU12Game1CompSkipChalFo]
  refine hstep .H_ct ⟨by decide, by decide⟩ _ _ _ log hpk hfo fun cth l1 hpk1 hfo1 => ?_
  refine hstep .H_ss ⟨by decide, by decide⟩ _ _ _ l1 hpk1 hfo1 fun ssX l2 hpk2 hfo2 => ?_
  refine hstep .H_KDF ⟨by decide, by decide⟩ _ _ _ l2 hpk2 hfo2 fun kEnc l3 hpk3 hfo3 => ?_
  cases alg.aeadDecrypt kEnc q.aeadCt with
  | none => rfl
  | some pt => exact hsuf _ pt l3 hpk3 hfo3

/-- Guarded adversary `guardCtStarCollect` collects at most `qD` forgery candidates on every
support outcome. -/
theorem guardCtStarCollect_len_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) {acc : List T.AeadCt} {log log' : (xiphosOracleSpec T).Log}
    {out : Bool} {L : List T.AeadCt}
    (h : ((out, L), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarCollect challenge A acc)).runRandom log).support) :
    L.length ≤ acc.length + qD := by
  induction hq generalizing acc log with
  | pure b _ _ =>
    simp only [guardCtStarCollect, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    obtain ⟨h1, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    obtain ⟨-, rfl⟩ := Prod.mk.inj h1
    exact Nat.le_add_right _ _
  | @roQuery i t k qRO qD _ ih =>
    simp only [guardCtStarCollect, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    split at h
    · exact ih _ h
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih r hr
  | @decQuery dq k qRO qD _ ih =>
    simp only [guardCtStarCollect] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      have hle := ih .botStage1 h
      by_cases hep : dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt
      · rw [ite_eq_left hep] at hle; simp only [List.length_cons] at hle; omega
      · rw [ite_eq_right hep] at hle; omega
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo] at h
      have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hne, ↓reduceIte] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at h
      obtain ⟨⟨dout, l1⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hle := ih dout h2
      omega

/-! ## Piece A: Isolating `dq.ctX = ct*` queries via AEAD INT-CTXT and `ε_aead` -/

/-- Predicate asserting that a candidate forgery list `L` contains a valid AEAD ciphertext
`c' ≠ cStar` decrypting under `kStar`. -/
def HasForgeHit {T : XiphosTypes} (alg : XiphosAlg T) (kStar : T.AeadKey) (cStar : T.AeadCt)
    (L : List T.AeadCt) : Prop :=
  ∃ c' ∈ L, c' ≠ cStar ∧ (alg.aeadDecrypt kStar c').isSome

/-- Predicate asserting that `log` contains an `H_KDF` query carrying `ssStar` at some
`(ec, ep) ≠ (ecdhSS, epkStar)`. -/
def HasOtherKdfSsHit {T : XiphosTypes} (ecdhSS : T.ClassicalSS) (epkStar : T.Epk)
    (ssStar : T.SharedSecret) (log : (xiphosOracleSpec T).Log) : Prop :=
  ∃ ec ep, (ec, ep) ≠ (ecdhSS, epkStar) ∧ ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ log.keys

/-- Computable tracking wrapper combining `guardCtStar`, `guardCtStarCollect`, and
`detectDirectChalHit`: answers `dq.ctX = challenge.ctX` with `.botStage1`, collects every
`dq.aeadCt` with `dq.ctX = challenge.ctX ∧ dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt`,
and sets `hit = true` whenever `A` directly queries `.H_FO (mStar, _)` or `.H_ss (mStar, _)`. -/
def guardCtStarTrack {T : XiphosTypes} (challenge : DecapQuery T) (mStar : T.Msg) :
    CcaAdversary T Bool → List T.AeadCt → Bool →
      CcaAdversary T (Bool × List T.AeadCt × Bool)
  | .pure b, acc, hit => .pure (b, acc, hit)
  | .roQuery .H_FO (m, pkh) k, acc, hit =>
    .roQuery .H_FO (m, pkh) fun r =>
      guardCtStarTrack challenge mStar (k r) acc (hit || decide (m = mStar))
  | .roQuery .H_ss (m, cth) k, acc, hit =>
    .roQuery .H_ss (m, cth) fun ss =>
      guardCtStarTrack challenge mStar (k ss) acc (hit || decide (m = mStar))
  | .roQuery i t k, acc, hit =>
    .roQuery i t fun r => guardCtStarTrack challenge mStar (k r) acc hit
  | .decQuery dq k, acc, hit =>
    if dq.ctX = challenge.ctX then
      let acc' :=
        if dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt then dq.aeadCt :: acc else acc
      guardCtStarTrack challenge mStar (k .botStage1) acc' hit
    else
      .decQuery dq fun out => guardCtStarTrack challenge mStar (k out) acc hit

/-- `guardCtStarTrack` preserves `CcaQueryBound`. -/
theorem guardCtStarTrack_queryBound {T : XiphosTypes} (challenge : DecapQuery T) (mStar : T.Msg)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (acc : List T.AeadCt) (hit : Bool) :
    CcaQueryBound (guardCtStarTrack challenge mStar A acc hit) qRO qD := by
  induction hq generalizing acc hit with
  | pure a qRO qD => exact CcaQueryBound.pure _ qRO qD
  | @roQuery i t k qRO qD _ ih =>
    cases i with
    | H_FO => exact CcaQueryBound.roQuery fun r => ih r acc _
    | H_ss => exact CcaQueryBound.roQuery fun ss => ih ss acc _
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals exact CcaQueryBound.roQuery fun r => ih r acc hit
  | @decQuery dq k qRO qD _ ih =>
    dsimp only [guardCtStarTrack]
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte]
      exact (ih .botStage1 _ hit).mono (fun _ => le_rfl) (Nat.le_succ _)
    · simp only [hct, ↓reduceIte]
      exact CcaQueryBound.decQuery fun out => ih out acc hit

/-- Every element already in `acc` remains in the forgery list returned by `guardCtStarTrack`. -/
private theorem guardCtStarTrack_acc_subset {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    (A : CcaAdversary T Bool) {acc L : List T.AeadCt} {hit hit' out : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar A acc hit)).runRandom log).support) :
    acc ⊆ L := by
  induction A generalizing acc hit log with
  | pure b =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    obtain ⟨h1, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    obtain ⟨-, h2⟩ := Prod.mk.inj h1
    obtain ⟨rfl, -⟩ := Prod.mk.inj h2
    exact List.Subset.refl _
  | roQuery i t k ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
      split at h
      · exact ih _ h
      · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
      split at h
      · exact ih _ h
      · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals
        simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
        split at h
        · exact ih _ h
        · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
  | decQuery dq k ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      have hsub := ih .botStage1 h
      by_cases hep : dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt
      · rw [ite_eq_left hep] at hsub
        exact List.Subset.trans (List.subset_cons_self _ _) hsub
      · rw [ite_eq_right hep] at hsub
        exact hsub
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo] at h
      have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hne, ↓reduceIte] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at h
      obtain ⟨⟨dout, l1⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih dout h2

/-- Helper: preserving `dlookup` for a key already in `log` across any `runRandom` transition. -/
private theorem dlookup_of_runRandom_support {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
    [∀ i, Nonempty (spec.range i)] {α : Type*} {C : MultiOracleComp spec α}
    {log log' : spec.Log} {a : α} (h : (a, log') ∈ (C.runRandom log).support)
    {k : spec.Query} {v : spec.range k.1} (hl : log.dlookup k = some v) :
    log'.dlookup k = some v := by
  induction C generalizing log with
  | pure b =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact hl
  | query i t fn ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · exact ih _ h hl
    · rename_i hnone
      obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hne : k ≠ ⟨i, t⟩ := by
        rintro rfl; rw [hnone] at hl; cases hl
      refine ih r hr ?_
      simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]
      exact hl

/-- **Piece A (`guardCtStar_game1_fixed_le`).** On any `log` containing the five challenge entries
and assuming `alg.pkeDecrypt s challenge.ctX = mStar` (no DFR on `ct*`), replacing
`compileCcaGame1 ... A` with `compileCcaGame1SkipChalFo ... (guardCtStarTrack ... A acc hit)`
changes the probability of any event `E : Set Bool` by at most:
`Pr[HasForgeHit] + Pr[HasOtherKdfSsHit] + qD * ε_aead` (both directions), measured on the guarded
run!

Stepped through in the body. -/
theorem guardCtStar_game1_fixed_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M)
    (mStar : T.Msg) (pkhStar : T.PkHash) (rStar : T.FoRand) (cthStar : T.CtHash)
    (ssStar : T.SharedSecret) (kStar : T.AeadKey) {ε_aead : ℝ≥0∞}
    (hAead : ∀ c : T.AeadCt,
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (hdec : alg.pkeDecrypt s challenge.ctX = mStar)
    (hctEq : challenge.ctX = alg.pkeEncrypt rStar (pubKeys challengeIdx).2 mStar)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD)
    {acc : List T.AeadCt} {hit : Bool} {log : (xiphosOracleSpec T).Log}
    (hpk : log.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar)
    (hfo : log.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar)
    (hct : log.dlookup ⟨.H_ct, challenge.ctX⟩ = some cthStar)
    (hss : log.dlookup ⟨.H_ss, (mStar, cthStar)⟩ = some ssStar)
    (hkdf : log.dlookup ⟨.H_KDF, (alg.kaAgree ivkC challenge.epk, challenge.epk, ssStar)⟩ = some kStar)
    (hnoKdf : ¬ HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar log)
    (E : Set Bool) :
    let P1 := (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom log
    let P2 := (compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
      (guardCtStarTrack challenge mStar A acc hit)).runRandom log
    let BadF := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
      HasForgeHit alg kStar challenge.aeadCt y.1.2.1}
    let BadK := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
      HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2}
    P1.toOuterMeasure {y | y.1 ∈ E} ≤
      P2.toOuterMeasure {y | y.1.1 ∈ E} + P2.toOuterMeasure BadF +
        P2.toOuterMeasure BadK + (qD : ℝ≥0∞) * ε_aead ∧
    P2.toOuterMeasure {y | y.1.1 ∈ E} ≤
      P1.toOuterMeasure {y | y.1 ∈ E} + P2.toOuterMeasure BadF +
        P2.toOuterMeasure BadK + (qD : ℝ≥0∞) * ε_aead := by
  induction hq generalizing acc hit log with
  | pure b qRO qD =>
    simp only [guardCtStarTrack, compileCcaGame1, compileCcaGame1SkipChalFo,
      MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right (le_add_right (le_add_right le_rfl)),
      le_add_right (le_add_right (le_add_right le_rfl))⟩
  | @roQuery i t k qRO qD _ ih =>
    have hroStep (hit' : (xiphosOracleSpec T).range i → Bool)
        (hcomp2 : compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
          (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit) =
          .query i t fun r => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
            challengeIdx mStar (guardCtStarTrack challenge mStar (k r) acc (hit' r))) :
        let P1 := (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (.roQuery i t k)).runRandom log
        let P2 := (compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
          (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit)).runRandom log
        let BadF := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
          HasForgeHit alg kStar challenge.aeadCt y.1.2.1}
        let BadK := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
          HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2}
        P1.toOuterMeasure {y | y.1 ∈ E} ≤
          P2.toOuterMeasure {y | y.1.1 ∈ E} + P2.toOuterMeasure BadF +
            P2.toOuterMeasure BadK + (qD : ℝ≥0∞) * ε_aead ∧
        P2.toOuterMeasure {y | y.1.1 ∈ E} ≤
          P1.toOuterMeasure {y | y.1 ∈ E} + P2.toOuterMeasure BadF +
            P2.toOuterMeasure BadK + (qD : ℝ≥0∞) * ε_aead := by
      intro P1 P2 BadF BadK
      by_cases hbadK : ∃ ec ep, (ec, ep) ≠ (alg.kaAgree ivkC challenge.epk, challenge.epk) ∧
          (⟨i, t⟩ : (xiphosOracleSpec T).Query) = ⟨.H_KDF, (ec, ep, ssStar)⟩
      · obtain ⟨ec, ep, hne, hqEq⟩ := hbadK
        have hone : P2.toOuterMeasure BadK = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨a, log'⟩ hsupp
          refine ⟨ec, ep, hne, ?_⟩
          simp only [P2, hcomp2, MultiOracleComp.runRandom] at hsupp
          split at hsupp
          · rename_i r hr
            rw [← hqEq]
            exact List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hr))
          · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
            rw [← hqEq]
            exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
        rw [hone]
        exact ⟨((unified_pmf_le_one P1 _).trans le_add_self).trans (le_add_right le_rfl),
          ((unified_pmf_le_one P2 _).trans le_add_self).trans (le_add_right le_rfl)⟩
      · simp only [P1, P2, compileCcaGame1, hcomp2, MultiOracleComp.runRandom]
        cases hlook : log.dlookup ⟨i, t⟩ with
        | some r => exact ih r hpk hfo hct hss hkdf hnoKdf
        | none =>
          have hstep (r : (xiphosOracleSpec T).range i) := by
            have hne1 : (⟨.H_pk, (pubKeys challengeIdx).2⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
              rintro h; rw [← h, hpk] at hlook; cases hlook
            have hne2 : (⟨.H_FO, (mStar, pkhStar)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
              rintro h; rw [← h, hfo] at hlook; cases hlook
            have hne3 : (⟨.H_ct, challenge.ctX⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
              rintro h; rw [← h, hct] at hlook; cases hlook
            have hne4 : (⟨.H_ss, (mStar, cthStar)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
              rintro h; rw [← h, hss] at hlook; cases hlook
            have hne5 : (⟨.H_KDF, (alg.kaAgree ivkC challenge.epk, challenge.epk, ssStar)⟩ :
                (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
              rintro h; rw [← h, hkdf] at hlook; cases hlook
            exact ih r (acc := acc) (hit := hit' r) (log := ⟨⟨i, t⟩, r⟩ :: log)
              (by simp only [List.dlookup, Ne.symm hne1, ↓reduceDIte]; exact hpk)
              (by simp only [List.dlookup, Ne.symm hne2, ↓reduceDIte]; exact hfo)
              (by simp only [List.dlookup, Ne.symm hne3, ↓reduceDIte]; exact hct)
              (by simp only [List.dlookup, Ne.symm hne4, ↓reduceDIte]; exact hss)
              (by simp only [List.dlookup, Ne.symm hne5, ↓reduceDIte]; exact hkdf)
              (by
                rintro ⟨ec, ep, hne, hmem⟩
                rcases List.mem_cons.mp hmem with heq | hmem'
                · exact hbadK ⟨ec, ep, hne, heq.symm⟩
                · exact hnoKdf ⟨ec, ep, hne, hmem'⟩)
          set U := uniform ((xiphosOracleSpec T).range i)
          constructor
          · rw [PMF.toOuterMeasure_bind_apply]
            calc ∑' r, U r * _
                ≤ ∑' r, U r * (_ + _ + _ + (qD : ℝ≥0∞) * ε_aead) := by
                  refine ENNReal.tsum_le_tsum fun r => ?_
                  have h := (hstep r).1; gcongr
              _ = _ := by
                  simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, U.tsum_coe, one_mul,
                    PMF.toOuterMeasure_bind_apply]
                  rfl
          · rw [PMF.toOuterMeasure_bind_apply]
            calc ∑' r, U r * _
                ≤ ∑' r, U r * (_ + _ + _ + (qD : ℝ≥0∞) * ε_aead) := by
                  refine ENNReal.tsum_le_tsum fun r => ?_
                  have h := (hstep r).2; gcongr
              _ = _ := by
                  simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, U.tsum_coe, one_mul,
                    PMF.toOuterMeasure_bind_apply]
                  rfl
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      exact hroStep (fun _ => hit || decide (m = mStar)) rfl
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      exact hroStep (fun _ => hit || decide (m = mStar)) rfl
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals exact hroStep (fun _ => hit) rfl
  | @decQuery dq k qRO qD _ ih =>
    have hcastD : ((qD + 1 : ℕ) : ℝ≥0∞) * ε_aead = (qD : ℝ≥0∞) * ε_aead + ε_aead := by
      push_cast; ring
    by_cases hch : dq = challenge
    · rw [hch]
      simp only [guardCtStarTrack, compileCcaGame1, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
      have h := ih .botStage1 (acc := acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf
      rw [hcastD]
      exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
        h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
    · by_cases hctQ : dq.ctX = challenge.ctX
      · simp only [compileCcaGame1, hch, ↓reduceIte, guardCtStarTrack, hctQ]
        by_cases hep : dq.epk = challenge.epk
        · have haeadNe : dq.aeadCt ≠ challenge.aeadCt := by
            intro hEq
            apply hch
            cases dq; cases challenge; simp_all
          have hcond : dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt := ⟨hep, haeadNe⟩
          rw [ite_eq_left hcond]
          cases haeadDec : alg.aeadDecrypt kStar dq.aeadCt with
          | none =>
            have hdecapPure :
                ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                    compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom log) =
                  ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k .botStage1)).runRandom log) := by
              rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq)]
              have hstep : (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log =
                  PMF.pure (.botStage1, log) := by
                simp only [decapU12Game1Comp, hctQ, hdec, hep, MultiOracleComp.runRandom,
                  hct, hss, hkdf, haeadDec]
              rw [hstep, PMF.pure_bind]
            rw [hdecapPure]
            have h := ih .botStage1 (acc := dq.aeadCt :: acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf
            rw [hcastD]
            exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
              h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
          | some pt =>
            have hone :
                ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                  (guardCtStarTrack challenge mStar (k .botStage1)
                    (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                  {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} = 1 := by
              rw [PMF.toOuterMeasure_apply_eq_one_iff]
              rintro ⟨⟨out, L, hit'⟩, log'⟩ hsupp
              have hsub := guardCtStarTrack_acc_subset alg s pubKeys unpubSeed ivkC challenge
                challengeIdx mStar (k .botStage1) hsupp
              exact ⟨dq.aeadCt, hsub List.mem_cons_self, haeadNe, by simp [haeadDec]⟩
            rw [hone]
            exact ⟨((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right (le_add_right le_rfl)),
              ((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right (le_add_right le_rfl))⟩
        · have hcond : ¬ (dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt) := fun h => hep h.1
          rw [ite_eq_right hcond]
          have hdiff := runRandom_bind_diff_le
            (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq) .botStage1
            (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)) log E
          have hkdfNone : log.dlookup ⟨.H_KDF, (alg.kaAgree ivkC dq.epk, dq.epk, ssStar)⟩ = none := by
            rw [List.dlookup_eq_none]
            intro hmem
            apply hnoKdf
            refine ⟨alg.kaAgree ivkC dq.epk, dq.epk, ?_, hmem⟩
            intro heq; exact hep (Prod.mk.inj heq).2
          have hbadDec :
              ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).toOuterMeasure
                {y | y.1 ≠ .botStage1} ≤ ε_aead := by
            simp only [decapU12Game1Comp, hctQ, hdec, MultiOracleComp.runRandom,
              hct, hss, hkdfNone]
            rw [PMF.toOuterMeasure_bind_apply]
            calc ∑' kEnc, (uniform T.AeadKey) kEnc *
                  ((match alg.aeadDecrypt kEnc dq.aeadCt with
                    | none => MultiOracleComp.pure U12Outcome.botStage1
                    | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq mStar pt).runRandom
                    (⟨⟨.H_KDF, (alg.kaAgree ivkC dq.epk, dq.epk, ssStar)⟩, kEnc⟩ :: log)).toOuterMeasure
                    {y | y.1 ≠ U12Outcome.botStage1}
                ≤ ∑' kEnc, {k : T.AeadKey | (alg.aeadDecrypt k dq.aeadCt).isSome}.indicator
                    (uniform T.AeadKey) kEnc := by
                  refine ENNReal.tsum_le_tsum fun kEnc => ?_
                  cases ha : alg.aeadDecrypt kEnc dq.aeadCt with
                  | none =>
                    simp [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
                  | some pt =>
                    rw [Set.indicator_of_mem (show kEnc ∈ {k | (alg.aeadDecrypt k dq.aeadCt).isSome} by
                      simp [ha])]
                    calc (uniform T.AeadKey) kEnc * _ ≤ (uniform T.AeadKey) kEnc * 1 := by
                          gcongr; exact unified_pmf_le_one _ _
                      _ = (uniform T.AeadKey) kEnc := mul_one _
              _ = (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k dq.aeadCt).isSome} :=
                  (PMF.toOuterMeasure_apply ..).symm
              _ ≤ ε_aead := hAead dq.aeadCt
          have hih := ih .botStage1 (acc := acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf
          rw [hcastD]
          constructor
          · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k .botStage1)).runRandom
                  log).toOuterMeasure {y | y.1 ∈ E} +
                ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).toOuterMeasure
                  {y | y.1 ≠ .botStage1} := hdiff.1
              _ ≤ (_ + _ + _ + (qD : ℝ≥0∞) * ε_aead) + ε_aead := by
                  have h1 := hih.1; gcongr
              _ = _ := by ac_rfl
          · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k .botStage1)).runRandom
                  log).toOuterMeasure {y | y.1 ∈ E} + _ + _ + (qD : ℝ≥0∞) * ε_aead := hih.2
              _ ≤ (((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                    compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom
                    log).toOuterMeasure {y | y.1 ∈ E} + ε_aead) + _ + _ + (qD : ℝ≥0∞) * ε_aead := by
                  have h2 : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                      (k .botStage1)).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
                    ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                      compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom
                      log).toOuterMeasure {y | y.1 ∈ E} + ε_aead :=
                    hdiff.2.trans (by gcongr)
                  gcongr
              _ = _ := by ac_rfl
      · simp only [compileCcaGame1, hch, ↓reduceIte, guardCtStarTrack, hctQ,
          compileCcaGame1SkipChalFo]
        have hprefixEq : (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log =
            (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq).runRandom log :=
          decapU12Game1Comp_eq_skipChalFo_on_game2Log alg s pubKeys unpubSeed ivkC challengeIdx
            mStar pkhStar rStar dq (by rwa [← hctEq]) log hpk hfo
        rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq),
          runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq),
          hprefixEq]
        set pref := (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq).runRandom log
        have hcont (y : U12Outcome T.Note × (xiphosOracleSpec T).Log) (hy : y ∈ pref.support) :
            ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k y.1)).runRandom y.2).toOuterMeasure
                {z | z.1 ∈ E} ≤
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                {z | z.1.1 ∈ E} +
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                {z | HasForgeHit alg kStar challenge.aeadCt z.1.2.1} +
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                {z | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar z.2} +
              ((qD + 1 : ℕ) : ℝ≥0∞) * ε_aead ∧
            ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
              (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                {z | z.1.1 ∈ E} ≤
              ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k y.1)).runRandom y.2).toOuterMeasure
                {z | z.1 ∈ E} +
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                {z | HasForgeHit alg kStar challenge.aeadCt z.1.2.1} +
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                {z | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar z.2} +
              ((qD + 1 : ℕ) : ℝ≥0∞) * ε_aead := by
          by_cases hk1 : HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2
          · obtain ⟨ec, ep, hne, hmem⟩ := hk1
            have hone :
                ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                  (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                  {z | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar z.2} = 1 := by
              rw [PMF.toOuterMeasure_apply_eq_one_iff]
              rintro ⟨a, log'⟩ hsupp
              exact ⟨ec, ep, hne, List.mem_keys.mpr (by
                obtain ⟨v, hv⟩ := List.mem_keys.mp hmem
                exact ⟨v, runRandom_log_subset hsupp hv⟩)⟩
            rw [hone]
            exact ⟨((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right le_rfl),
              ((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right le_rfl)⟩
          · have h := ih y.1 (acc := acc) (hit := hit)
              (dlookup_of_runRandom_support hy hpk) (dlookup_of_runRandom_support hy hfo)
              (dlookup_of_runRandom_support hy hct) (dlookup_of_runRandom_support hy hss)
              (dlookup_of_runRandom_support hy hkdf) hk1
            rw [hcastD]
            exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
              h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
        constructor
        · rw [PMF.toOuterMeasure_bind_apply]
          calc ∑' y, pref y * _
              ≤ ∑' y, pref y * (_ + _ + _ + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_aead) := by
                refine ENNReal.tsum_le_tsum fun y => ?_
                by_cases hy : y ∈ pref.support
                · have h := (hcont y hy).1; gcongr
                · have hz : pref y = 0 := by simpa [PMF.mem_support_iff] using hy
                  simp [hz]
            _ = _ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, pref.tsum_coe, one_mul,
                  PMF.toOuterMeasure_bind_apply]
        · rw [PMF.toOuterMeasure_bind_apply]
          calc ∑' y, pref y * _
              ≤ ∑' y, pref y * (_ + _ + _ + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_aead) := by
                refine ENNReal.tsum_le_tsum fun y => ?_
                by_cases hy : y ∈ pref.support
                · have h := (hcont y hy).2; gcongr
                · have hz : pref y = 0 := by simpa [PMF.mem_support_iff] using hy
                  simp [hz]
            _ = _ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, pref.tsum_coe, one_mul,
                  PMF.toOuterMeasure_bind_apply]

/-! ## Piece B: Deterministic hit characterization and `SkipChalFo ↔ Game1` on `pubLog` -/

/-- Once `hit = true`, `guardCtStarTrack` returns `hit' = true` under `compileCcaGame1SkipChalFo`. -/
private theorem guardCtStarTrack_skipChalFo_hit_true {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    (A : CcaAdversary T Bool) {acc L : List T.AeadCt} {out hit' : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar A acc true)).runRandom log).support) :
    hit' = true := by
  induction A generalizing acc log with
  | pure b =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    obtain ⟨h1, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact (Prod.mk.inj (Prod.mk.inj h1).2).2
  | roQuery i t k ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStarTrack, Bool.true_or, compileCcaGame1SkipChalFo,
        MultiOracleComp.runRandom] at h
      split at h
      · exact ih _ h
      · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      simp only [guardCtStarTrack, Bool.true_or, compileCcaGame1SkipChalFo,
        MultiOracleComp.runRandom] at h
      split at h
      · exact ih _ h
      · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals
        simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
        split at h
        · exact ih _ h
        · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
  | decQuery dq k ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      exact ih .botStage1 h
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo] at h
      have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hne, ↓reduceIte] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at h
      obtain ⟨⟨dout, l1⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih dout h2

/-- Once `hit = true`, `guardCtStarTrack` returns `hit' = true` under `compileCcaGame1`. -/
private theorem guardCtStarTrack_game1_hit_true {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (mStar : T.Msg)
    (A : CcaAdversary T Bool) {acc L : List T.AeadCt} {out hit' : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
        (guardCtStarTrack challenge mStar A acc true)).runRandom log).support) :
    hit' = true := by
  induction A generalizing acc log with
  | pure b =>
    simp only [guardCtStarTrack, compileCcaGame1, MultiOracleComp.runRandom] at h
    obtain ⟨h1, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact (Prod.mk.inj (Prod.mk.inj h1).2).2
  | roQuery i t k ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStarTrack, Bool.true_or, compileCcaGame1, MultiOracleComp.runRandom] at h
      split at h
      · exact ih _ h
      · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      simp only [guardCtStarTrack, Bool.true_or, compileCcaGame1, MultiOracleComp.runRandom] at h
      split at h
      · exact ih _ h
      · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals
        simp only [guardCtStarTrack, compileCcaGame1, MultiOracleComp.runRandom] at h
        split at h
        · exact ih _ h
        · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h; exact ih r hr
  | decQuery dq k ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      exact ih .botStage1 h
    · simp only [hct, ↓reduceIte, compileCcaGame1] at h
      have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hne, ↓reduceIte] at h
      rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq)] at h
      obtain ⟨⟨dout, l1⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih dout h2

/-- Helper: stepping a single `.query i t k` in `runRandom` support extracts the sampled answer `r`
and the intermediate log `l1` containing `⟨⟨i, t⟩, r⟩`. -/
private theorem runRandom_query_step {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
    [∀ i, Nonempty (spec.range i)] {α : Type*} {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ ((MultiOracleComp.query i t k).runRandom log).support) :
    ∃ r l1, (a, log') ∈ ((k r).runRandom l1).support ∧
      ⟨⟨i, t⟩, r⟩ ∈ l1 ∧ log ⊆ l1 ∧ (∀ e ∈ l1, e ∈ log ∨ e = ⟨⟨i, t⟩, r⟩) := by
  rw [MultiOracleComp.runRandom] at h
  cases hlook : log.dlookup ⟨i, t⟩ with
  | some r =>
    rw [hlook] at h; dsimp only at h
    exact ⟨r, log, h, List.of_mem_dlookup hlook, List.Subset.refl _, fun _ he => Or.inl he⟩
  | none =>
    rw [hlook] at h; dsimp only at h
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ⟨r, ⟨⟨i, t⟩, r⟩ :: log, hr, List.mem_cons_self,
      List.subset_cons_self _ _, fun _ he => (List.mem_cons.mp he).symm⟩

/-- Monotonicity of `HasCollision` under log inclusion. -/
private theorem hasCollision_mono {ι : Type*} {spec : OracleSpec ι} {i : ι}
    {l₁ l₂ : spec.Log} (hsub : l₁ ⊆ l₂) (h : l₁.HasCollision i) : l₂.HasCollision i := by
  obtain ⟨x, y, r, hne, hx, hy⟩ := h
  exact ⟨x, y, r, hne, hsub hx, hsub hy⟩

/-- **Deterministic single-decryption hit characterization for `decapU12Game1CompSkipChalFo`.**
For any query `dq` with `dq.ctX ≠ challenge.ctX`, if `decapU12Game1CompSkipChalFo` inserts
`⟨.H_FO, (mStar, pkhStar)⟩` or `⟨.H_ss, (mStar, cthStar)⟩` into `log`, then the resulting log
exhibits either an `H_ct` collision, an `H_pk` collision, or an `H_div` output hitting
`rho challengeIdx`. -/
private theorem decapU12Game1CompSkipChalFo_chalMsgHit_cases {T : XiphosTypes} {M : ℕ}
    (alg : XiphosAlg T) (s : T.SecretVec) (rho : Fin M → T.Seed)
    (hinjRho : Function.Injective rho) (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rho j))
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (challengeIdx : Fin M) (mStar : T.Msg) (pkhStar : T.PkHash) (cthStar : T.CtHash)
    (dq : DecapQuery T) (hneCt : dq.ctX ≠ challenge.ctX)
    {log log1 : (xiphosOracleSpec T).Log} {out : U12Outcome T.Note}
    (hmemPk : ⟨⟨.H_pk, (pubKeys challengeIdx).2⟩, pkhStar⟩ ∈ log)
    (hmemCt : ⟨⟨.H_ct, challenge.ctX⟩, cthStar⟩ ∈ log)
    (hnoFo : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ log.keys)
    (hnoSs : ⟨.H_ss, (mStar, cthStar)⟩ ∉ log.keys)
    (hsupp : (out, log1) ∈
      ((decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq).runRandom
        log).support)
    (hhit : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ log1.keys ∨ ⟨.H_ss, (mStar, cthStar)⟩ ∈ log1.keys) :
    log1.HasCollision .H_ct ∨ log1.HasCollision .H_pk ∨
      ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ log1 := by
  dsimp only [decapU12Game1CompSkipChalFo] at hsupp
  obtain ⟨cth, l1, h1, hctMem, hsub1, hnew1⟩ := runRandom_query_step hsupp
  obtain ⟨ssX, l2, h2, hssMem, hsub2, hnew2⟩ := runRandom_query_step h1
  obtain ⟨kEnc, l3, h3, hkdfMem, hsub3, hnew3⟩ := runRandom_query_step h2
  have hsub123 : log ⊆ l3 := List.Subset.trans hsub1 (List.Subset.trans hsub2 hsub3)
  have hsub3log1 : l3 ⊆ log1 := runRandom_log_subset h3
  have hmemCt1 : ⟨⟨.H_ct, challenge.ctX⟩, cthStar⟩ ∈ log1 := hsub3log1 (hsub123 hmemCt)
  have hmemPk1 : ⟨⟨.H_pk, (pubKeys challengeIdx).2⟩, pkhStar⟩ ∈ log1 := hsub3log1 (hsub123 hmemPk)
  have hctMem1 : ⟨⟨.H_ct, dq.ctX⟩, cth⟩ ∈ log1 := hsub3log1 (hsub3 (hsub2 hctMem))
  -- Check if `cth = cthStar` (immediate `H_ct` collision!).
  by_cases hctCol : cth = cthStar
  · subst hctCol
    exact Or.inl ⟨dq.ctX, challenge.ctX, cth, hneCt, hctMem1, hmemCt1⟩
  -- Otherwise, `l3` still has neither `⟨.H_FO, (mStar, pkhStar)⟩` nor `⟨.H_ss, (mStar, cthStar)⟩`.
  have hno3 : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ l3.keys ∧ ⟨.H_ss, (mStar, cthStar)⟩ ∉ l3.keys := by
    have hnotIn (q : (xiphosOracleSpec T).Query)
        (h0 : q ∉ log.keys) (hq1 : q ≠ ⟨.H_ct, dq.ctX⟩)
        (hq2 : q ≠ ⟨.H_ss, (alg.pkeDecrypt s dq.ctX, cth)⟩)
        (hq3 : q ≠ ⟨.H_KDF, (alg.kaAgree ivkC dq.epk, dq.epk, ssX)⟩) : q ∉ l3.keys := by
      intro hm
      obtain ⟨v, hv⟩ := List.mem_keys.mp hm
      rcases hnew3 _ hv with hv2 | hEq3
      · rcases hnew2 _ hv2 with hv1 | hEq2
        · rcases hnew1 _ hv1 with hv0 | hEq1
          · exact h0 (List.mem_keys_of_mem hv0)
          · exact hq1 (congrArg Sigma.fst hEq1)
        · exact hq2 (congrArg Sigma.fst hEq2)
      · exact hq3 (congrArg Sigma.fst hEq3)
    refine ⟨hnotIn _ hnoFo (by intro h; cases h) (by intro h; cases h) (by intro h; cases h),
      hnotIn _ hnoSs (by intro h; cases h)
        (by intro h; cases h; exact hctCol rfl) (by intro h; cases h)⟩
  cases haead : alg.aeadDecrypt kEnc dq.aeadCt with
  | none =>
    rw [haead] at h3; dsimp only at h3
    simp only [MultiOracleComp.runRandom] at h3
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)
    rcases hhit with hfo | hss
    · exact absurd hfo hno3.1
    · exact absurd hss hno3.2
  | some pt =>
    rw [haead] at h3; dsimp only [decapU12Game1SuffixSkipChalFo] at h3
    cases hfind : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
    | some jh =>
      obtain ⟨j, _⟩ := jh
      rw [hfind] at h3; dsimp only at h3
      obtain ⟨pkhJ, l4, h4, hpkJMem, hsub4, hnew4⟩ := runRandom_query_step h3
      have hno4 : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ l4.keys ∧ ⟨.H_ss, (mStar, cthStar)⟩ ∉ l4.keys := by
        constructor <;> (
          intro hm; obtain ⟨v, hv⟩ := List.mem_keys.mp hm
          rcases hnew4 _ hv with hv3 | heq
          · first | exact hno3.1 (List.mem_keys_of_mem hv3) | exact hno3.2 (List.mem_keys_of_mem hv3)
          · cases heq)
      by_cases hskip : alg.pkeDecrypt s dq.ctX = mStar ∧ j = challengeIdx
      · rw [ite_eq_left hskip] at h4
        simp only [MultiOracleComp.runRandom] at h4
        obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h4)
        rcases hhit with hfo | hss
        · exact absurd hfo hno4.1
        · exact absurd hss hno4.2
      · rw [ite_eq_right hskip] at h4
        obtain ⟨rPrime, l5, h5, hfoMem, hsub5, hnew5⟩ := runRandom_query_step h4
        have hl5eq : log1 = l5 := by
          split_ifs at h5
          · cases hcn : alg.checkNote ivkC dq.epk pt with
            | none =>
              rw [hcn] at h5; dsimp only [MultiOracleComp.runRandom] at h5
              exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h5)).2
            | some n =>
              rw [hcn] at h5; dsimp only [MultiOracleComp.runRandom] at h5
              exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h5)).2
          · simp only [MultiOracleComp.runRandom] at h5
            exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h5)).2
        subst hl5eq
        rcases hhit with hfo | hss
        · obtain ⟨v, hv⟩ := List.mem_keys.mp hfo
          rcases hnew5 _ hv with hv4 | heq
          · exact absurd (List.mem_keys_of_mem hv4) hno4.1
          · have hpair : (alg.pkeDecrypt s dq.ctX, pkhJ) = (mStar, pkhStar) :=
              eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm
            obtain ⟨hmEq, hpkhEq⟩ := Prod.mk.inj hpair
            have hjNe : j ≠ challengeIdx := fun hjEq => hskip ⟨hmEq, hjEq⟩
            have hpkNe : (pubKeys j).2 ≠ (pubKeys challengeIdx).2 := by
              intro hpkEq
              apply hjNe
              apply hinjRho
              have h1' := congrArg alg.pkSeed hpkEq
              rw [hpub j, hpub challengeIdx, alg.pkSeed_derivePk, alg.pkSeed_derivePk] at h1'
              exact h1'
            refine Or.inr (Or.inl ⟨(pubKeys j).2, (pubKeys challengeIdx).2, pkhStar, hpkNe, ?_, hmemPk1⟩)
            rw [← hpkhEq]
            exact hsub5 hpkJMem
        · obtain ⟨v, hv⟩ := List.mem_keys.mp hss
          rcases hnew5 _ hv with hv4 | heq
          · exact absurd (List.mem_keys_of_mem hv4) hno4.2
          · cases heq
    | none =>
      rw [hfind] at h3; dsimp only at h3
      obtain ⟨rhoD, l4, h4, hdivMem, hsub4, hnew4⟩ := runRandom_query_step h3
      obtain ⟨pkhD, l5, h5, hpkDMem, hsub5, hnew5⟩ := runRandom_query_step h4
      obtain ⟨rPrime, l6, h6, hfoMem, hsub6, hnew6⟩ := runRandom_query_step h5
      have hl6eq : log1 = l6 := by
        split_ifs at h6
        · cases hcn : alg.checkNote ivkC dq.epk pt with
          | none =>
            rw [hcn] at h6; dsimp only [MultiOracleComp.runRandom] at h6
            exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h6)).2
          | some n =>
            rw [hcn] at h6; dsimp only [MultiOracleComp.runRandom] at h6
            exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h6)).2
        · simp only [MultiOracleComp.runRandom] at h6
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h6)).2
      subst hl6eq
      have hno5 : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ l5.keys ∧ ⟨.H_ss, (mStar, cthStar)⟩ ∉ l5.keys := by
        constructor <;> (
          intro hm; obtain ⟨v, hv⟩ := List.mem_keys.mp hm
          rcases hnew5 _ hv with hv4 | heq5
          · rcases hnew4 _ hv4 with hv3 | heq4
            · first | exact hno3.1 (List.mem_keys_of_mem hv3) | exact hno3.2 (List.mem_keys_of_mem hv3)
            · cases heq4
          · cases heq5)
      rcases hhit with hfo | hss
      · obtain ⟨v, hv⟩ := List.mem_keys.mp hfo
        rcases hnew6 _ hv with hv5 | heq
        · exact absurd (List.mem_keys_of_mem hv5) hno5.1
        · have hpair : (alg.pkeDecrypt s dq.ctX, pkhD) = (mStar, pkhStar) :=
            eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm
          have hpkhEq : pkhD = pkhStar := (Prod.mk.inj hpair).2
          by_cases hpkEq : alg.derivePk s rhoD = (pubKeys challengeIdx).2
          · have hrhoEq : rhoD = rho challengeIdx := by
              have hseed := congrArg alg.pkSeed hpkEq
              rw [hpub challengeIdx, alg.pkSeed_derivePk, alg.pkSeed_derivePk] at hseed
              exact hseed
            refine Or.inr (Or.inr ⟨(unpubSeed, alg.extractDiv pt), ?_⟩)
            rw [← hrhoEq]
            exact hsub6 (hsub5 hdivMem)
          · refine Or.inr (Or.inl ⟨alg.derivePk s rhoD, (pubKeys challengeIdx).2, pkhStar, hpkEq, ?_, hmemPk1⟩)
            rw [← hpkhEq]
            exact hsub6 hpkDMem
      · obtain ⟨v, hv⟩ := List.mem_keys.mp hss
        rcases hnew6 _ hv with hv5 | heq
        · exact absurd (List.mem_keys_of_mem hv5) hno5.2
        · cases heq

/-- **Piece B1 (`guardCtStarTrack_skipChalFo_chalMsgHit_cases`).** On any run of
`compileCcaGame1SkipChalFo ... (guardCtStarTrack challenge mStar A acc hit)` starting from a log
containing `H_pk(pk*) ↦ pkh*` and `H_ct(ct*) ↦ cth*` (and initially clean of `S_msg`), logging
`⟨.H_FO, (mStar, pkhStar)⟩` or `⟨.H_ss, (mStar, cthStar)⟩` implies either `hit' = true` (direct
adversary query), an `H_ct` collision, an `H_pk` collision, or an `H_div` hit on
`rho challengeIdx`. -/
theorem guardCtStarTrack_skipChalFo_chalMsgHit_cases {T : XiphosTypes} {M : ℕ}
    (alg : XiphosAlg T) (s : T.SecretVec) (rho : Fin M → T.Seed)
    (hinjRho : Function.Injective rho) (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rho j))
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (challengeIdx : Fin M) (mStar : T.Msg) (pkhStar : T.PkHash) (cthStar : T.CtHash)
    (A : CcaAdversary T Bool) {acc L : List T.AeadCt} {hit hit' out : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (hmemPk : ⟨⟨.H_pk, (pubKeys challengeIdx).2⟩, pkhStar⟩ ∈ log)
    (hmemCt : ⟨⟨.H_ct, challenge.ctX⟩, cthStar⟩ ∈ log)
    (hclean : hit = false →
      ⟨.H_FO, (mStar, pkhStar)⟩ ∉ log.keys ∧ ⟨.H_ss, (mStar, cthStar)⟩ ∉ log.keys)
    (hsupp : ((out, L, hit'), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar A acc hit)).runRandom log).support)
    (hhit : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ log'.keys ∨ ⟨.H_ss, (mStar, cthStar)⟩ ∈ log'.keys) :
    hit' = true ∨ log'.HasCollision .H_ct ∨ log'.HasCollision .H_pk ∨
      ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ log' := by
  induction A generalizing acc hit log with
  | pure b =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at hsupp
    obtain ⟨h1, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsupp)
    have hhitEq : hit' = hit := (Prod.mk.inj (Prod.mk.inj h1).2).2
    subst hhitEq
    cases hit' with
    | true => exact Or.inl rfl
    | false =>
      obtain ⟨hnoFo, hnoSs⟩ := hclean rfl
      rcases hhit with hfo | hss
      · exact absurd hfo hnoFo
      · exact absurd hss hnoSs
  | roQuery i t k ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStarTrack, compileCcaGame1SkipChalFo] at hsupp
      obtain ⟨r, l1, h1, -, hsub1, hnew1⟩ := runRandom_query_step hsupp
      by_cases hm : m = mStar
      · subst hm
        simp only [decide_true, Bool.or_true] at h1
        exact Or.inl (guardCtStarTrack_skipChalFo_hit_true alg s pubKeys unpubSeed ivkC challenge
          challengeIdx m (k r) h1)
      · refine ih r (hsub1 hmemPk) (hsub1 hmemCt) (fun hfalse => ?_) h1
        have hhitF : hit = false := by
          cases hit
          · rfl
          · simp at hfalse
        obtain ⟨hnoFo, hnoSs⟩ := hclean hhitF
        constructor
        · intro hmem; obtain ⟨v, hv⟩ := List.mem_keys.mp hmem
          rcases hnew1 _ hv with hv0 | heq
          · exact hnoFo (List.mem_keys_of_mem hv0)
          · have hpair : (m, pkh) = (mStar, pkhStar) :=
              eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm
            exact hm (Prod.mk.inj hpair).1
        · intro hmem; obtain ⟨v, hv⟩ := List.mem_keys.mp hmem
          rcases hnew1 _ hv with hv0 | heq
          · exact hnoSs (List.mem_keys_of_mem hv0)
          · cases heq
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      simp only [guardCtStarTrack, compileCcaGame1SkipChalFo] at hsupp
      obtain ⟨r, l1, h1, -, hsub1, hnew1⟩ := runRandom_query_step hsupp
      by_cases hm : m = mStar
      · subst hm
        simp only [decide_true, Bool.or_true] at h1
        exact Or.inl (guardCtStarTrack_skipChalFo_hit_true alg s pubKeys unpubSeed ivkC challenge
          challengeIdx m (k r) h1)
      · refine ih r (hsub1 hmemPk) (hsub1 hmemCt) (fun hfalse => ?_) h1
        have hhitF : hit = false := by
          cases hit
          · rfl
          · simp at hfalse
        obtain ⟨hnoFo, hnoSs⟩ := hclean hhitF
        constructor
        · intro hmem; obtain ⟨v, hv⟩ := List.mem_keys.mp hmem
          rcases hnew1 _ hv with hv0 | heq
          · exact hnoFo (List.mem_keys_of_mem hv0)
          · cases heq
        · intro hmem; obtain ⟨v, hv⟩ := List.mem_keys.mp hmem
          rcases hnew1 _ hv with hv0 | heq
          · exact hnoSs (List.mem_keys_of_mem hv0)
          · have hpair : (m, cth) = (mStar, cthStar) :=
              eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm
            exact hm (Prod.mk.inj hpair).1
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals
        simp only [guardCtStarTrack, compileCcaGame1SkipChalFo] at hsupp
        obtain ⟨r, l1, h1, -, hsub1, hnew1⟩ := runRandom_query_step hsupp
        refine ih r (hsub1 hmemPk) (hsub1 hmemCt) (fun hfalse => ?_) h1
        obtain ⟨hnoFo, hnoSs⟩ := hclean hfalse
        constructor <;> (
          intro hmem; obtain ⟨v, hv⟩ := List.mem_keys.mp hmem
          rcases hnew1 _ hv with hv0 | heq
          · first | exact hnoFo (List.mem_keys_of_mem hv0) | exact hnoSs (List.mem_keys_of_mem hv0)
          · cases heq)
  | decQuery dq k ih =>
    simp only [guardCtStarTrack] at hsupp
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at hsupp
      exact ih .botStage1 hmemPk hmemCt hclean hsupp
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo] at hsupp
      have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hne, ↓reduceIte] at hsupp
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at hsupp
      obtain ⟨⟨dout, l1⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
      have hsub1 : log ⊆ l1 := runRandom_log_subset h1
      have hsub2 : l1 ⊆ log' := runRandom_log_subset h2
      cases hit with
      | true =>
        exact Or.inl (guardCtStarTrack_skipChalFo_hit_true alg s pubKeys unpubSeed ivkC challenge
          challengeIdx mStar (k dout) h2)
      | false =>
        by_cases h1hit : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ l1.keys ∨ ⟨.H_ss, (mStar, cthStar)⟩ ∈ l1.keys
        · obtain ⟨hnoFo, hnoSs⟩ := hclean rfl
          rcases decapU12Game1CompSkipChalFo_chalMsgHit_cases alg s rho hinjRho pubKeys hpub
              unpubSeed ivkC challenge challengeIdx mStar pkhStar cthStar dq hct
              hmemPk hmemCt hnoFo hnoSs h1 h1hit with hcolCt | hcolPk | ⟨t, ht⟩
          · exact Or.inr (Or.inl (hasCollision_mono hsub2 hcolCt))
          · exact Or.inr (Or.inr (Or.inl (hasCollision_mono hsub2 hcolPk)))
          · exact Or.inr (Or.inr (Or.inr ⟨t, hsub2 ht⟩))
        · push Not at h1hit
          exact ih dout (hsub1 hmemPk) (hsub1 hmemCt) (fun _ => h1hit) h2

/-- **Piece B2 (`skipChalFo_vs_game1_on_pubLog_le`).** On any `log` containing
`H_pk(pk*) ↦ pkh*` and NO `H_FO(m*, pkh*)` entry, replacing `compileCcaGame1SkipChalFo` with
unmodified `compileCcaGame1` on `guardCtStarTrack` changes any `.1`-event `E` by at most
`Pr[Preal sets hit = true] + Pr[Pskip hits H_pk collision or H_div = rho j*] + 2 * qD * γ`
(both directions). Zero circularity: `Preal(hit)` is bridged via `Game12` + `MLWR`, and
`Pskip(BadLog)` is bounded unconditionally by `runRandom_collision_prob_le_of_init` and
`runRandom_single_target_hit_prob_le`. -/
theorem skipChalFo_vs_game1_on_pubLog_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (rho : Fin M → T.Seed) (hinjRho : Function.Injective rho)
    (pubKeys : Fin M → T.Div × T.Pk) (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rho j))
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (challengeIdx : Fin M) (mStar : T.Msg) (pkhStar : T.PkHash) {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD)
    {acc : List T.AeadCt} {hit : Bool} {log : (xiphosOracleSpec T).Log}
    (hpk : log.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar)
    (hfoNone : log.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none)
    (E : Set (Bool × List T.AeadCt × Bool)) :
    let Pskip := (compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
      (guardCtStarTrack challenge mStar A acc hit)).runRandom log
    let Preal := (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (guardCtStarTrack challenge mStar A acc hit)).runRandom log
    let BadLog := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
      y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ y.2}
    Pskip.toOuterMeasure {y | y.1 ∈ E} ≤
      Preal.toOuterMeasure {y | y.1 ∈ E} + Preal.toOuterMeasure {y | y.1.2.2 = true} +
        Pskip.toOuterMeasure BadLog + (qD : ℝ≥0∞) * (2 * γ) ∧
    Preal.toOuterMeasure {y | y.1 ∈ E} ≤
      Pskip.toOuterMeasure {y | y.1 ∈ E} + Preal.toOuterMeasure {y | y.1.2.2 = true} +
        Pskip.toOuterMeasure BadLog + (qD : ℝ≥0∞) * (2 * γ) := by
  induction hq generalizing acc hit log with
  | pure b qRO qD =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, compileCcaGame1,
      MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right (le_add_right (le_add_right le_rfl)),
      le_add_right (le_add_right (le_add_right le_rfl))⟩
  | @roQuery i t k qRO qD _ ih =>
    have hroNonFo (hit' : (xiphosOracleSpec T).range i → Bool)
        (hneKey : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_FO, (mStar, pkhStar)⟩)
        (hcomp1 : compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
          (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit) =
          .query i t fun r => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
            challengeIdx mStar (guardCtStarTrack challenge mStar (k r) acc (hit' r)))
        (hcomp2 : compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
          (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit) =
          .query i t fun r => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
            (guardCtStarTrack challenge mStar (k r) acc (hit' r))) :
        let Pskip := (compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
          (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit)).runRandom log
        let Preal := (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
          (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit)).runRandom log
        let BadLog := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
          y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ y.2}
        Pskip.toOuterMeasure {y | y.1 ∈ E} ≤
          Preal.toOuterMeasure {y | y.1 ∈ E} + Preal.toOuterMeasure {y | y.1.2.2 = true} +
            Pskip.toOuterMeasure BadLog + (qD : ℝ≥0∞) * (2 * γ) ∧
        Preal.toOuterMeasure {y | y.1 ∈ E} ≤
          Pskip.toOuterMeasure {y | y.1 ∈ E} + Preal.toOuterMeasure {y | y.1.2.2 = true} +
            Pskip.toOuterMeasure BadLog + (qD : ℝ≥0∞) * (2 * γ) := by
      intro Pskip Preal BadLog
      simp only [Pskip, Preal, hcomp1, hcomp2, MultiOracleComp.runRandom]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r => exact ih r (acc := acc) (hit := hit' r) hpk hfoNone
      | none =>
        have hstep (r : (xiphosOracleSpec T).range i) := by
          have hnePk : (⟨.H_pk, (pubKeys challengeIdx).2⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
            rintro h; rw [← h, hpk] at hlook; cases hlook
          exact ih r (acc := acc) (hit := hit' r) (log := ⟨⟨i, t⟩, r⟩ :: log)
            (by simp only [List.dlookup, Ne.symm hnePk, ↓reduceDIte]; exact hpk)
            (by simp only [List.dlookup, hneKey, ↓reduceDIte]; exact hfoNone)
        set U := uniform ((xiphosOracleSpec T).range i)
        constructor
        · rw [PMF.toOuterMeasure_bind_apply]
          calc ∑' r, U r * _
              ≤ ∑' r, U r * (_ + _ + _ + (qD : ℝ≥0∞) * (2 * γ)) := by
                refine ENNReal.tsum_le_tsum fun r => ?_
                have h := (hstep r).1; gcongr
            _ = _ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, U.tsum_coe, one_mul,
                  PMF.toOuterMeasure_bind_apply]
                rfl
        · rw [PMF.toOuterMeasure_bind_apply]
          calc ∑' r, U r * _
              ≤ ∑' r, U r * (_ + _ + _ + (qD : ℝ≥0∞) * (2 * γ)) := by
                refine ENNReal.tsum_le_tsum fun r => ?_
                have h := (hstep r).2; gcongr
            _ = _ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, U.tsum_coe, one_mul,
                  PMF.toOuterMeasure_bind_apply]
                rfl
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      by_cases hm : m = mStar
      · subst hm
        have hone : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
            (guardCtStarTrack challenge m (.roQuery .H_FO (m, pkh) k) acc hit)).runRandom
              log).toOuterMeasure {y | y.1.2.2 = true} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨⟨out, L, hit'⟩, log'⟩ hsupp
          simp only [guardCtStarTrack, decide_true, Bool.or_true, compileCcaGame1] at hsupp
          obtain ⟨r, l1, h1, -, -, -⟩ := runRandom_query_step hsupp
          exact guardCtStarTrack_game1_hit_true alg s pubKeys unpubSeed ivkC challenge m (k r) h1
        dsimp only
        rw [hone]
        exact ⟨((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right (le_add_right le_rfl)),
          ((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right (le_add_right le_rfl))⟩
      · exact hroNonFo (fun _ => hit || decide (m = mStar))
          (by intro h; have h1 := eq_of_heq (Sigma.mk.inj h).2; exact hm (Prod.mk.inj h1).1) rfl rfl
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      exact hroNonFo (fun _ => hit || decide (m = mStar)) (by intro h; cases h) rfl rfl
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals exact hroNonFo (fun _ => hit) (by intro h; cases h) rfl rfl
  | @decQuery dq k qRO qD _ ih =>
    have hcastD : ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) = (qD : ℝ≥0∞) * (2 * γ) + (γ + γ) := by
      push_cast; ring
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [guardCtStarTrack, hct, ↓reduceIte]
      have h := ih .botStage1
        (acc := if dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt then dq.aeadCt :: acc else acc)
        (hit := hit) hpk hfoNone
      rw [hcastD]
      exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
        h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
    · have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [guardCtStarTrack, hct, ↓reduceIte, compileCcaGame1SkipChalFo, compileCcaGame1, hne]
      let m := alg.pkeDecrypt s dq.ctX
      let ecdhSS := alg.kaAgree ivkC dq.epk
      let pref : MultiOracleComp (xiphosOracleSpec T) T.AeadKey :=
        .query .H_ct dq.ctX fun cth =>
        .query .H_ss (m, cth) fun ssX =>
        .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc => .pure kEnc
      let contSkip : T.AeadKey → MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
        fun kEnc =>
          (match alg.aeadDecrypt kEnc dq.aeadCt with
          | none => .pure .botStage1
          | some pt => decapU12Game1SuffixSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq m pt) >>=
            fun out => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
              (guardCtStarTrack challenge mStar (k out) acc hit)
      let contReal : T.AeadKey → MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
        fun kEnc =>
          (match alg.aeadDecrypt kEnc dq.aeadCt with
          | none => .pure .botStage1
          | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m pt) >>=
            fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
              (guardCtStarTrack challenge mStar (k out) acc hit)
      have heq1 : (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq >>=
          fun out => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
            (guardCtStarTrack challenge mStar (k out) acc hit)) = (pref >>= contSkip) := by
        simp only [decapU12Game1CompSkipChalFo, pref, contSkip, m, ecdhSS, Bind.bind,
          MultiOracleComp.bind]
      have heq2 : (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>=
          fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
            (guardCtStarTrack challenge mStar (k out) acc hit)) = (pref >>= contReal) := by
        simp only [decapU12Game1Comp, pref, contReal, m, ecdhSS, Bind.bind, MultiOracleComp.bind]
        rfl
      rw [heq1, heq2, runRandom_bind pref contSkip, runRandom_bind pref contReal]
      have hprefPres (kEnc : T.AeadKey) (l1 : (xiphosOracleSpec T).Log)
          (hs : (kEnc, l1) ∈ (pref.runRandom log).support) :
          l1.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar ∧
          l1.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none := by
        refine ⟨dlookup_of_runRandom_support hs hpk, ?_⟩
        obtain ⟨_, la, ha, -, -, hna⟩ := runRandom_query_step hs
        obtain ⟨_, lb, hb, -, -, hnb⟩ := runRandom_query_step ha
        obtain ⟨_, lc, hc, -, -, hnc⟩ := runRandom_query_step hb
        simp only [MultiOracleComp.runRandom] at hc
        obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)
        rw [List.dlookup_eq_none]
        intro hmem
        obtain ⟨v, hv⟩ := List.mem_keys.mp hmem
        rcases hnc _ hv with hvb | heqc
        · rcases hnb _ hvb with hva | heqb
          · rcases hna _ hva with hv0 | heqa
            · exact List.dlookup_eq_none.mp hfoNone (List.mem_keys_of_mem hv0)
            · cases heqa
          · cases heqb
        · cases heqc
      -- Helper lifting any shared suffix `suf` whose new `H_FO(m*, pkh*)` query forces `BadLog`.
      have hsharedSuf (l1 : (xiphosOracleSpec T).Log)
          (hpk1 : l1.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar)
          (suf : MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note))
          (hsufBad : ∀ dout l2, (dout, l2) ∈ (suf.runRandom l1).support →
            l2.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ ≠ none →
            l2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ l2) :
          let P1 := ((suf >>= fun out => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC
            challenge challengeIdx mStar (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1)
          let P2 := ((suf >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
            (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1)
          let BadLog := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
            y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ y.2}
          P1.toOuterMeasure {y | y.1 ∈ E} ≤
            P2.toOuterMeasure {y | y.1 ∈ E} + P2.toOuterMeasure {y | y.1.2.2 = true} +
              P1.toOuterMeasure BadLog + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) ∧
          P2.toOuterMeasure {y | y.1 ∈ E} ≤
            P1.toOuterMeasure {y | y.1 ∈ E} + P2.toOuterMeasure {y | y.1.2.2 = true} +
              P1.toOuterMeasure BadLog + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) := by
        intro P1 P2 BadLog
        have hstep (y : U12Outcome T.Note × (xiphosOracleSpec T).Log) (hy : y ∈ (suf.runRandom l1).support) :
            ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
              (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} ≤
              ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
              ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure {z | z.1.2.2 = true} +
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure BadLog +
              ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) ∧
            ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
              (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} ≤
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
              ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure {z | z.1.2.2 = true} +
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure BadLog +
              ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) := by
          by_cases hfo2 : y.2.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none
          · have h := ih y.1 (acc := acc) (hit := hit) (dlookup_of_runRandom_support hy hpk1) hfo2
            rw [hcastD]
            exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
              h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
          · have hbad2 := hsufBad y.1 y.2 hy hfo2
            have hone :
                ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                  (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom y.2).toOuterMeasure
                  BadLog = 1 := by
              rw [PMF.toOuterMeasure_apply_eq_one_iff]
              rintro ⟨a, log'⟩ hsupp
              have hsub := runRandom_log_subset hsupp
              rcases hbad2 with hcol | ⟨t, ht⟩
              · exact Or.inl (hasCollision_mono hsub hcol)
              · exact Or.inr ⟨t, hsub ht⟩
            rw [hone]
            exact ⟨((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right le_rfl),
              ((unified_pmf_le_one _ _).trans le_add_self).trans (le_add_right le_rfl)⟩
        constructor
        · simp only [P1, P2, runRandom_bind suf, PMF.toOuterMeasure_bind_apply]
          calc ∑' y, (suf.runRandom l1) y * _
              ≤ ∑' y, (suf.runRandom l1) y * (_ + _ + _ + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ)) := by
                refine ENNReal.tsum_le_tsum fun y => ?_
                by_cases hy : y ∈ (suf.runRandom l1).support
                · have h := (hstep y hy).1; gcongr
                · have hz : (suf.runRandom l1) y = 0 := by simpa [PMF.mem_support_iff] using hy
                  simp [hz]
            _ = _ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                  (suf.runRandom l1).tsum_coe, one_mul]
        · simp only [P1, P2, runRandom_bind suf, PMF.toOuterMeasure_bind_apply]
          calc ∑' y, (suf.runRandom l1) y * _
              ≤ ∑' y, (suf.runRandom l1) y * (_ + _ + _ + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ)) := by
                refine ENNReal.tsum_le_tsum fun y => ?_
                by_cases hy : y ∈ (suf.runRandom l1).support
                · have h := (hstep y hy).2; gcongr
                · have hz : (suf.runRandom l1) y = 0 := by simpa [PMF.mem_support_iff] using hy
                  simp [hz]
            _ = _ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                  (suf.runRandom l1).tsum_coe, one_mul]
      have hcont (kEnc : T.AeadKey) (l1 : (xiphosOracleSpec T).Log)
          (hs : (kEnc, l1) ∈ (pref.runRandom log).support) :
          let BadLog := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
            y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ y.2}
          ((contSkip kEnc).runRandom l1).toOuterMeasure {y | y.1 ∈ E} ≤
            ((contReal kEnc).runRandom l1).toOuterMeasure {y | y.1 ∈ E} +
            ((contReal kEnc).runRandom l1).toOuterMeasure {y | y.1.2.2 = true} +
            ((contSkip kEnc).runRandom l1).toOuterMeasure BadLog +
            ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) ∧
          ((contReal kEnc).runRandom l1).toOuterMeasure {y | y.1 ∈ E} ≤
            ((contSkip kEnc).runRandom l1).toOuterMeasure {y | y.1 ∈ E} +
            ((contReal kEnc).runRandom l1).toOuterMeasure {y | y.1.2.2 = true} +
            ((contSkip kEnc).runRandom l1).toOuterMeasure BadLog +
            ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) := by
        intro BadLog
        obtain ⟨hpk1, hfo1⟩ := hprefPres kEnc l1 hs
        have hmemPk1 : ⟨⟨.H_pk, (pubKeys challengeIdx).2⟩, pkhStar⟩ ∈ l1 := List.of_mem_dlookup hpk1
        dsimp only [contSkip, contReal]
        cases hdec : alg.aeadDecrypt kEnc dq.aeadCt with
        | none =>
          dsimp only [Bind.bind, MultiOracleComp.bind]
          have h := ih .botStage1 (acc := acc) (hit := hit) hpk1 hfo1
          rw [hcastD]
          exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
            h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
        | some pt =>
          dsimp only [decapU12Game1SuffixSkipChalFo, decapU12Game1Suffix]
          cases hfind : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
          | some jh =>
            obtain ⟨j, _⟩ := jh
            dsimp only
            by_cases hcond : m = mStar ∧ j = challengeIdx
            · obtain ⟨hmEq, rfl⟩ := hcond
              simp only [hmEq, and_self, ↓reduceIte]
              have hresCase (res : U12Outcome T.Note) :
                  let Bfo : MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
                    .query .H_FO (mStar, pkhStar) fun rPrime =>
                      if dq.ctX = alg.pkeEncrypt rPrime (pubKeys j).2 mStar then .pure res
                      else .pure .botStage1
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                      (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                      {y | y.1 ∈ E} ≤
                    ((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                        (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                        {y | y.1 ∈ E} +
                      ((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                        (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                        {y | y.1.2.2 = true} +
                      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                        (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                        BadLog + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) ∧
                  ((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                      (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                      {y | y.1 ∈ E} ≤
                    ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                        (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                        {y | y.1 ∈ E} +
                      ((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                        (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                        {y | y.1.2.2 = true} +
                      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                        (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                        BadLog + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) := by
                intro Bfo
                have hBfoBad : (Bfo.runRandom l1).toOuterMeasure {y | y.1 ≠ U12Outcome.botStage1} ≤ γ := by
                  simp only [Bfo, MultiOracleComp.runRandom, hfo1]
                  rw [PMF.toOuterMeasure_bind_apply]
                  calc ∑' rPrime, (uniform T.FoRand) rPrime * _
                      ≤ ∑' rPrime, {r | alg.pkeEncrypt r (pubKeys j).2 mStar = dq.ctX}.indicator
                          (uniform T.FoRand) rPrime := by
                        refine ENNReal.tsum_le_tsum fun rPrime => ?_
                        by_cases hr : alg.pkeEncrypt rPrime (pubKeys j).2 mStar = dq.ctX
                        · rw [Set.indicator_of_mem (show rPrime ∈ {r | alg.pkeEncrypt r (pubKeys j).2 mStar = dq.ctX} from hr)]
                          calc (uniform T.FoRand) rPrime * _ ≤ (uniform T.FoRand) rPrime * 1 := by
                                gcongr; exact unified_pmf_le_one _ _
                            _ = (uniform T.FoRand) rPrime := mul_one _
                        · rw [ite_eq_right (Ne.symm hr)]
                          simp [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
                    _ = (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r (pubKeys j).2 mStar = dq.ctX} :=
                        (PMF.toOuterMeasure_apply ..).symm
                    _ ≤ γ := hSpread (pubKeys j).2 mStar dq.ctX
                have hdiffE := runRandom_bind_diff_le Bfo .botStage1
                  (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                    (guardCtStarTrack challenge mStar (k out) acc hit)) l1 E
                have hdiffHit := runRandom_bind_diff_le Bfo .botStage1
                  (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                    (guardCtStarTrack challenge mStar (k out) acc hit)) l1 {p | p.2.2 = true}
                have hih := ih .botStage1 (acc := acc) (hit := hit) hpk1 hfo1
                rw [hcastD]
                constructor
                · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          {y | y.1 ∈ E} +
                        ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          {y | y.1.2.2 = true} +
                        ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          BadLog + (qD : ℝ≥0∞) * (2 * γ) := hih.1
                    _ ≤ ((((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                            (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                            {y | y.1 ∈ E} + γ) +
                          (((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                            (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                            {y | y.1.2.2 = true} + γ)) +
                        ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          BadLog + (qD : ℝ≥0∞) * (2 * γ) := by
                        have he2 : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                            (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                            {y | y.1 ∈ E} ≤ _ + γ := hdiffE.2.trans (by gcongr)
                        have hh2 : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                            (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                            {y | y.1.2.2 = true} ≤
                            ((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                              (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                              {y | y.1.2.2 = true} + γ :=
                          (show _ ≤ _ + (Bfo.runRandom l1).toOuterMeasure _ from hdiffHit.2).trans
                            (add_le_add le_rfl hBfoBad)
                        gcongr
                    _ = _ := by ac_rfl
                · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          {y | y.1 ∈ E} + γ := hdiffE.1.trans (by gcongr)
                    _ ≤ (((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          {y | y.1 ∈ E} +
                        ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          {y | y.1.2.2 = true} +
                        ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          BadLog + (qD : ℝ≥0∞) * (2 * γ)) + γ := by
                        have h2 := hih.2; gcongr
                    _ ≤ (((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          {y | y.1 ∈ E} +
                        (((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                            (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                            {y | y.1.2.2 = true} + γ) +
                        ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
                          (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                          BadLog + (qD : ℝ≥0∞) * (2 * γ)) + γ := by
                        have hh2 : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                            (guardCtStarTrack challenge mStar (k .botStage1) acc hit)).runRandom l1).toOuterMeasure
                            {y | y.1.2.2 = true} ≤
                            ((Bfo >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                              (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1).toOuterMeasure
                              {y | y.1.2.2 = true} + γ :=
                          (show _ ≤ _ + (Bfo.runRandom l1).toOuterMeasure _ from hdiffHit.2).trans
                            (add_le_add le_rfl hBfoBad)
                        gcongr
                    _ = _ := by ac_rfl
              cases alg.checkNote ivkC dq.epk pt with
              | none =>
                simpa only [Bind.bind, MultiOracleComp.bind, MultiOracleComp.runRandom, hpk1] using
                  hresCase .botStage2
              | some n =>
                simpa only [Bind.bind, MultiOracleComp.bind, MultiOracleComp.runRandom, hpk1] using
                  hresCase (.note n)
            · simp only [ite_eq_right hcond]
              refine hsharedSuf l1 hpk1 _ fun dout l2 h2 hneFo => ?_
              obtain ⟨pkhJ, la, ha, hpkJMem, hsubA, hnewA⟩ := runRandom_query_step h2
              obtain ⟨rPrime, lb, hb, -, hsubB, hnewB⟩ := runRandom_query_step ha
              have hl2eq : l2 = lb := by
                split_ifs at hb
                · cases hcn : alg.checkNote ivkC dq.epk pt with
                  | none =>
                    rw [hcn] at hb; dsimp only [MultiOracleComp.runRandom] at hb
                    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hb)).2
                  | some n =>
                    rw [hcn] at hb; dsimp only [MultiOracleComp.runRandom] at hb
                    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hb)).2
                · simp only [MultiOracleComp.runRandom] at hb
                  exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hb)).2
              rw [hl2eq] at hneFo ⊢
              have hfoMem : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ lb.keys := by
                by_contra hnot; exact hneFo (List.dlookup_eq_none.mpr hnot)
              obtain ⟨v, hv⟩ := List.mem_keys.mp hfoMem
              rcases hnewB _ hv with hva | heq
              · rcases hnewA _ hva with hv1 | heqA
                · exact absurd (List.mem_keys_of_mem hv1) (List.dlookup_eq_none.mp hfo1)
                · cases heqA
              · have hpair : (m, pkhJ) = (mStar, pkhStar) :=
                  eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm
                obtain ⟨hmEq, hpkhEq⟩ := Prod.mk.inj hpair
                have hjNe : j ≠ challengeIdx := fun hjEq => hcond ⟨hmEq, hjEq⟩
                have hpkNe : (pubKeys j).2 ≠ (pubKeys challengeIdx).2 := by
                  intro hpkEq
                  apply hjNe; apply hinjRho
                  have hseed := congrArg alg.pkSeed hpkEq
                  rw [hpub j, hpub challengeIdx, alg.pkSeed_derivePk, alg.pkSeed_derivePk] at hseed
                  exact hseed
                refine Or.inl ⟨(pubKeys j).2, (pubKeys challengeIdx).2, pkhStar, hpkNe, ?_,
                  hsubB (hsubA hmemPk1)⟩
                rw [← hpkhEq]
                exact hsubB hpkJMem
          | none =>
            refine hsharedSuf l1 hpk1 _ fun dout l2 h2 hneFo => ?_
            obtain ⟨rhoD, la, ha, hdivMem, hsubA, hnewA⟩ := runRandom_query_step h2
            obtain ⟨pkhD, lb, hb, hpkDMem, hsubB, hnewB⟩ := runRandom_query_step ha
            obtain ⟨rPrime, lc, hc, -, hsubC, hnewC⟩ := runRandom_query_step hb
            have hl2eq : l2 = lc := by
              split_ifs at hc
              · cases hcn : alg.checkNote ivkC dq.epk pt with
                | none =>
                  rw [hcn] at hc; dsimp only [MultiOracleComp.runRandom] at hc
                  exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2
                | some n =>
                  rw [hcn] at hc; dsimp only [MultiOracleComp.runRandom] at hc
                  exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2
              · simp only [MultiOracleComp.runRandom] at hc
                exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2
            rw [hl2eq] at hneFo ⊢
            have hfoMem : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ lc.keys := by
              by_contra hnot; exact hneFo (List.dlookup_eq_none.mpr hnot)
            obtain ⟨v, hv⟩ := List.mem_keys.mp hfoMem
            rcases hnewC _ hv with hvb | heq
            · rcases hnewB _ hvb with hva | heqB
              · rcases hnewA _ hva with hv1 | heqA
                · exact absurd (List.mem_keys_of_mem hv1) (List.dlookup_eq_none.mp hfo1)
                · cases heqA
              · cases heqB
            · have hpair : (m, pkhD) = (mStar, pkhStar) :=
                eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm
              have hpkhEq : pkhD = pkhStar := (Prod.mk.inj hpair).2
              by_cases hpkEq : alg.derivePk s rhoD = (pubKeys challengeIdx).2
              · have hrhoEq : rhoD = rho challengeIdx := by
                  have hseed := congrArg alg.pkSeed hpkEq
                  rw [hpub challengeIdx, alg.pkSeed_derivePk, alg.pkSeed_derivePk] at hseed
                  exact hseed
                refine Or.inr ⟨(unpubSeed, alg.extractDiv pt), ?_⟩
                rw [← hrhoEq]
                exact hsubC (hsubB hdivMem)
              · refine Or.inl ⟨alg.derivePk s rhoD, (pubKeys challengeIdx).2, pkhStar, hpkEq, ?_,
                  hsubC (hsubB (hsubA hmemPk1))⟩
                rw [← hpkhEq]
                exact hsubC hpkDMem
      constructor
      · rw [PMF.toOuterMeasure_bind_apply]
        calc ∑' y, (pref.runRandom log) y *
              ((contSkip y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E}
            ≤ ∑' y, (pref.runRandom log) y *
              (((contReal y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
               ((contReal y.1).runRandom y.2).toOuterMeasure {z | z.1.2.2 = true} +
               ((contSkip y.1).runRandom y.2).toOuterMeasure
                 {z | z.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ z.2} +
               ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ)) := by
              refine ENNReal.tsum_le_tsum fun ⟨kEnc, l1⟩ => ?_
              by_cases hs : (kEnc, l1) ∈ (pref.runRandom log).support
              · gcongr; exact (hcont kEnc l1 hs).1
              · have hz : (pref.runRandom log) (kEnc, l1) = 0 := by
                  simpa [PMF.mem_support_iff] using hs
                simp [hz]
          _ = _ := by
              simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                (pref.runRandom log).tsum_coe, one_mul, PMF.toOuterMeasure_bind_apply]
      · rw [PMF.toOuterMeasure_bind_apply]
        calc ∑' y, (pref.runRandom log) y *
              ((contReal y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E}
            ≤ ∑' y, (pref.runRandom log) y *
              (((contSkip y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
               ((contReal y.1).runRandom y.2).toOuterMeasure {z | z.1.2.2 = true} +
               ((contSkip y.1).runRandom y.2).toOuterMeasure
                 {z | z.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ z.2} +
               ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ)) := by
              refine ENNReal.tsum_le_tsum fun ⟨kEnc, l1⟩ => ?_
              by_cases hs : (kEnc, l1) ∈ (pref.runRandom log).support
              · gcongr; exact (hcont kEnc l1 hs).2
              · have hz : (pref.runRandom log) (kEnc, l1) = 0 := by
                  simpa [PMF.mem_support_iff] using hs
                simp [hz]
          _ = _ := by
              simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                (pref.runRandom log).tsum_coe, one_mul, PMF.toOuterMeasure_bind_apply]

/-! ## Piece C & Piece D: Projections, `Game12` wiring on `pubLog`, and guarded Game 3 -/

/-- Projecting `.1` from `guardCtStarTrack` under `compileCcaGame1` equals running `guardCtStar`. -/
theorem guardCtStarTrack_fst_map_eq {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (mStar : T.Msg)
    (A : CcaAdversary T Bool) (acc : List T.AeadCt) (hit : Bool)
    (log : (xiphosOracleSpec T).Log) :
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (guardCtStarTrack challenge mStar A acc hit)).runRandom log).map (fun y => y.1.1) =
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (guardCtStar challenge A)).runRandom log).map Prod.fst := by
  induction A generalizing acc hit log with
  | pure b =>
    simp [guardCtStarTrack, guardCtStar, compileCcaGame1, MultiOracleComp.runRandom, PMF.map,
      PMF.pure_bind]
  | roQuery i t k ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStarTrack, guardCtStar, compileCcaGame1, MultiOracleComp.runRandom]
      cases log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r => exact ih r acc _ log
      | none =>
        simp only [PMF.map_bind]
        exact congrArg ((uniform T.FoRand).bind ·) (funext fun r => ih r acc _ _)
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      simp only [guardCtStarTrack, guardCtStar, compileCcaGame1, MultiOracleComp.runRandom]
      cases log.dlookup ⟨.H_ss, (m, cth)⟩ with
      | some r => exact ih r acc _ log
      | none =>
        simp only [PMF.map_bind]
        exact congrArg ((uniform T.SharedSecret).bind ·) (funext fun r => ih r acc _ _)
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals
        simp only [guardCtStarTrack, guardCtStar, compileCcaGame1, MultiOracleComp.runRandom]
        cases log.dlookup ⟨_, t⟩ with
        | some r => exact ih r acc hit log
        | none =>
          simp only [PMF.map_bind]
          exact congrArg ((uniform _).bind ·) (funext fun r => ih r acc hit _)
  | decQuery dq k ih =>
    simp only [guardCtStarTrack, guardCtStar]
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte]
      exact ih .botStage1 _ hit log
    · have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hct, ↓reduceIte, compileCcaGame1, hne]
      rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq),
        runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq)]
      simp only [PMF.map_bind]
      exact congrArg (((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).bind ·)
        (funext fun y => ih y.1 acc hit y.2)

/-- Projecting `.2.2` (`hit`) from `guardCtStarTrack` under `compileCcaGame1` equals running
`detectDirectChalHit mStar (guardCtStar challenge A) hit`. -/
theorem guardCtStarTrack_hit_map_eq {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (mStar : T.Msg)
    (A : CcaAdversary T Bool) (acc : List T.AeadCt) (hit : Bool)
    (log : (xiphosOracleSpec T).Log) :
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (guardCtStarTrack challenge mStar A acc hit)).runRandom log).map (fun y => y.1.2.2) =
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (detectDirectChalHit mStar (guardCtStar challenge A) hit)).runRandom log).map Prod.fst := by
  induction A generalizing acc hit log with
  | pure b =>
    simp [guardCtStarTrack, guardCtStar, detectDirectChalHit, compileCcaGame1,
      MultiOracleComp.runRandom, PMF.map, PMF.pure_bind]
  | roQuery i t k ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStarTrack, guardCtStar, detectDirectChalHit, compileCcaGame1,
        MultiOracleComp.runRandom]
      cases log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r => exact ih r acc _ log
      | none =>
        simp only [PMF.map_bind]
        exact congrArg ((uniform T.FoRand).bind ·) (funext fun r => ih r acc _ _)
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      simp only [guardCtStarTrack, guardCtStar, detectDirectChalHit, compileCcaGame1,
        MultiOracleComp.runRandom]
      cases log.dlookup ⟨.H_ss, (m, cth)⟩ with
      | some r => exact ih r acc _ log
      | none =>
        simp only [PMF.map_bind]
        exact congrArg ((uniform T.SharedSecret).bind ·) (funext fun r => ih r acc _ _)
    | H_div | H_ct | H_fb | H_pk | H_KDF =>
      all_goals
        simp only [guardCtStarTrack, guardCtStar, detectDirectChalHit, compileCcaGame1,
          MultiOracleComp.runRandom]
        cases log.dlookup ⟨_, t⟩ with
        | some r => exact ih r acc hit log
        | none =>
          simp only [PMF.map_bind]
          exact congrArg ((uniform _).bind ·) (funext fun r => ih r acc hit _)
  | decQuery dq k ih =>
    simp only [guardCtStarTrack, guardCtStar]
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte]
      exact ih .botStage1 _ hit log
    · have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hct, ↓reduceIte, detectDirectChalHit, compileCcaGame1, hne]
      rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq),
        runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq)]
      simp only [PMF.map_bind]
      exact congrArg (((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).bind ·)
        (funext fun y => ih y.1 acc hit y.2)

/-- Dropping unused `pkhStar` and `cthStar` from `pubLog` leaves any `MultiOracleComp` output
distribution identical to starting from `[]`. -/
theorem pubLog_runRandom_fst_eq_nil {T : XiphosTypes} (pkStar : T.Pk) (ctStar : T.Ct)
    (C : MultiOracleComp (xiphosOracleSpec T) Bool) :
    ((uniform T.PkHash).bind fun pkhStar =>
      (uniform T.CtHash).bind fun cthStar =>
        (C.runRandom [⟨⟨.H_pk, pkStar⟩, pkhStar⟩, ⟨⟨.H_ct, ctStar⟩, cthStar⟩]).map Prod.fst) =
      (C.runRandom []).map Prod.fst := by
  rw [PMF.bind_comm (uniform T.PkHash) (uniform T.CtHash)]
  have h1 (cthStar : T.CtHash) :
      ((uniform T.PkHash).bind fun pkhStar =>
        (C.runRandom [⟨⟨.H_pk, pkStar⟩, pkhStar⟩, ⟨⟨.H_ct, ctStar⟩, cthStar⟩]).map Prod.fst) =
      (C.runRandom [⟨⟨.H_ct, ctStar⟩, cthStar⟩]).map Prod.fst :=
    runRandom_fst_bind_fresh_eq C (x := ⟨.H_pk, pkStar⟩) (by simp [List.dlookup])
  simp_rw [h1]
  exact runRandom_fst_bind_fresh_eq C (x := ⟨.H_ct, ctStar⟩) rfl

/-- **Piece C (`game1Dec_pubLog_to_game3_le`).** Directly wires **`Game12.game12_hop_prob_le`**
(`u12_zero_s_leakage_prob_le`) into any `CcaAdversary` running on `pubLog`: for any injective
published keys, replacing real `O_Dec^{U12}` (`compileCcaGame1`) with the secret-free simulator
(`queryPubPkhFin >>= compileCcaGame2`) changes the Boolean output distribution by at most the
`Game12` bound plus `C(M, 2) / |PkHash|` (for distinct published key hashes). -/
theorem game1Dec_pubLog_to_game3_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk)
    (hinjPk : Function.Injective fun j => (pubKeys j).2)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (pkStar : T.Pk)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {B : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound B qRO qD) :
    let initPub := fun (pkhStar : T.PkHash) (cthStar : T.CtHash) =>
      ([⟨⟨.H_pk, pkStar⟩, pkhStar⟩, ⟨⟨.H_ct, challenge.ctX⟩, cthStar⟩] : (xiphosOracleSpec T).Log)
    pmfDist
      ((uniform T.PkHash).bind fun pkhStar =>
        (uniform T.CtHash).bind fun cthStar =>
          (uniform T.Seed).bind fun unpubSeed =>
            ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B).runRandom
              (initPub pkhStar cthStar)).map Prod.fst)
      ((uniform T.PkHash).bind fun pkhStar =>
        (uniform T.CtHash).bind fun cthStar =>
          ((queryPubPkhFin M (fun j => (pubKeys j).2) >>= fun pubPkh =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge B []).runRandom
              (initPub pkhStar cthStar)).map Prod.fst) ≤
      ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash +
      ((qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (qD : ℝ≥0∞) * (ε_aead +
          ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
          ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)) := by
  intro initPub
  -- Rewrite LHS to `uniform (Fin M → T.PkHash)` + `setupPubPkLog`.
  have hLHS :
      ((uniform T.PkHash).bind fun pkhStar =>
        (uniform T.CtHash).bind fun cthStar =>
          (uniform T.Seed).bind fun unpubSeed =>
            ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B).runRandom
              (initPub pkhStar cthStar)).map Prod.fst) =
      ((uniform (Fin M → T.PkHash)).bind fun pubPkh =>
        (uniform T.Seed).bind fun unpubSeed =>
          ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B).runRandom
            (setupPubPkLog pubKeys pubPkh)).map Prod.fst) := by
    have hcomm :
        ((uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.Seed).bind fun unpubSeed =>
              ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B).runRandom
                (initPub pkhStar cthStar)).map Prod.fst) =
        ((uniform T.Seed).bind fun unpubSeed =>
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).bind fun cthStar =>
              ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B).runRandom
                (initPub pkhStar cthStar)).map Prod.fst) := by
      calc _ = ((uniform T.PkHash).bind fun pkhStar =>
                (uniform T.Seed).bind fun unpubSeed =>
                  (uniform T.CtHash).bind fun cthStar => _) :=
            congrArg ((uniform T.PkHash).bind ·) (funext fun pkhStar =>
              PMF.bind_comm (uniform T.CtHash) (uniform T.Seed) _)
        _ = _ := PMF.bind_comm (uniform T.PkHash) (uniform T.Seed) _
    rw [hcomm]
    dsimp only [initPub]
    simp_rw [pubLog_runRandom_fst_eq_nil pkStar challenge.ctX]
    rw [PMF.bind_comm (uniform (Fin M → T.PkHash)) (uniform T.Seed)]
    refine congrArg ((uniform T.Seed).bind ·) (funext fun unpubSeed => ?_)
    have hq := queryPubPkhFin_runRandom_bind_eq M (fun j => (pubKeys j).2) hinjPk []
      (fun _ => rfl) (fun _ => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B)
    rw [runRandom_bind_const_fst_eq (spec := xiphosOracleSpec T)] at hq
    simpa only [pkLog, setupPubPkLog, List.append_nil] using hq
  -- Rewrite RHS to `uniform (Fin M → T.PkHash)` + `setupPubPkLog`.
  have hRHS :
      ((uniform T.PkHash).bind fun pkhStar =>
        (uniform T.CtHash).bind fun cthStar =>
          ((queryPubPkhFin M (fun j => (pubKeys j).2) >>= fun pubPkh =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge B []).runRandom
              (initPub pkhStar cthStar)).map Prod.fst) =
      ((uniform (Fin M → T.PkHash)).bind fun pubPkh =>
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge B []).runRandom
          (setupPubPkLog pubKeys pubPkh)).map Prod.fst) := by
    dsimp only [initPub]
    rw [pubLog_runRandom_fst_eq_nil pkStar challenge.ctX]
    have hq := queryPubPkhFin_runRandom_bind_eq M (fun j => (pubKeys j).2) hinjPk []
      (fun _ => rfl) (fun pubPkh => compileCcaGame2 alg pubKeys pubPkh ivkC challenge B [])
    simpa only [pkLog, setupPubPkLog, List.append_nil] using hq
  rw [hLHS, hRHS]
  -- Split on `Function.Injective pubPkh` and apply `Game12.u12_zero_s_leakage_prob_le`.
  refine (pmfDist_bind_split_le (uniform (Fin M → T.PkHash)) _ _
    {pubPkh | ¬ Function.Injective pubPkh} fun pubPkh hinjPkh => ?_).trans
    (add_le_add_left (uniform_not_injective_le (M := M) (α := T.PkHash)) _)
  have hinjPkh' : Function.Injective pubPkh := not_not.mp hinjPkh
  have h12 := u12_zero_s_leakage_prob_le alg s pubKeys pubPkh hinjPk hinjPkh' ivkC challenge
    hDFR hSpread hAead hq ({true} : Set Bool)
  have hdist := pmfDist_le_of_outerMeasure' _ _ h12.1 h12.2
  rwa [PMF.map_bind] at hdist

/-- Predicate asserting that `advFoLog` contains no entry encrypting under any published key to
`ctStar`. -/
def NoFoMatchCt {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ctStar : T.Ct)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) : Prop :=
  ∀ (j : Fin M) (m : T.Msg) (r : T.FoRand),
    (m, pubPkh j, r) ∈ advFoLog → alg.pkeEncrypt r (pubKeys j).2 m ≠ ctStar

/-- **Piece D (`game3_guarded_to_unguarded_fixed_le`).** Under the secret-free Game 2 simulator
`compileCcaGame2`, guarding `dq.ctX = challenge.ctX` changes the output distribution by at most
`qRO .H_FO * γ`, because `simDecapU12Comp` accepts `dq.ctX = challenge.ctX` only if some `H_FO`
query encrypts to `challenge.ctX`. -/
theorem game3_guarded_to_unguarded_fixed_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinjPkh : Function.Injective pubPkh) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log : (xiphosOracleSpec T).Log}
    (hsyncFo : FoLogSynced advFoLog log)
    (hnoMatch : NoFoMatchCt alg pubKeys pubPkh challenge.ctX advFoLog) :
    pmfDist
      (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
        (guardCtStar challenge A) advFoLog).runRandom log).map Prod.fst)
      (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log).map Prod.fst) ≤
      (qRO .H_FO : ℝ≥0∞) * γ := by
  induction hq generalizing advFoLog log with
  | pure b qRO qD =>
    simp [guardCtStar, compileCcaGame2, pmfDist_self]
  | @roQuery i t k qRO qD _ ih =>
    have hstep (i0 : XiphosOracleId) (hne0 : XiphosOracleId.H_FO ≠ i0)
        (t0 : (xiphosOracleSpec T).domain i0)
        (k0 : (xiphosOracleSpec T).range i0 → CcaAdversary T Bool)
        (hcomp1 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (guardCtStar challenge (.roQuery i0 t0 k0)) advFoLog =
            .query i0 t0 (fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (guardCtStar challenge (k0 r)) advFoLog))
        (hcomp2 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (.roQuery i0 t0 k0) advFoLog =
            .query i0 t0 (fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (k0 r) advFoLog))
        (ih0 : ∀ r {advFoLog log}, FoLogSynced advFoLog log →
          NoFoMatchCt alg pubKeys pubPkh challenge.ctX advFoLog →
          pmfDist (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (guardCtStar challenge (k0 r)) advFoLog).runRandom log).map Prod.fst)
            (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k0 r) advFoLog).runRandom
              log).map Prod.fst) ≤ (qRO .H_FO : ℝ≥0∞) * γ) :
        pmfDist (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (guardCtStar challenge (.roQuery i0 t0 k0)) advFoLog).runRandom log).map Prod.fst)
          (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (.roQuery i0 t0 k0) advFoLog).runRandom log).map Prod.fst) ≤
          (Function.update qRO i0 (qRO i0 + 1) .H_FO : ℝ≥0∞) * γ := by
      rw [hcomp1, hcomp2]
      simp only [MultiOracleComp.runRandom, Function.update_of_ne hne0]
      cases hlook : log.dlookup ⟨i0, t0⟩ with
      | some r => exact ih0 r hsyncFo hnoMatch
      | none =>
        simp only [PMF.map_bind]
        refine (pmfDist_bind_le (uniform _) _ _ (fun _ => (qRO .H_FO : ℝ≥0∞) * γ) fun r => ?_).trans
          (by simp only [pmf_tsum_mul_const]; exact le_rfl)
        refine ih0 r (advFoLog := advFoLog) (log := ⟨⟨i0, t0⟩, r⟩ :: log) ?_ hnoMatch
        exact ⟨fun m' pkh' r' hm => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm),
          fun m' pkh' r' hl => hsyncFo.2 m' pkh' r' (by
            have hne : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i0, t0⟩ := by
              intro h; exact hne0 (Sigma.mk.inj h).1
            simp only [List.dlookup, Ne.symm hne, ↓reduceDIte] at hl; exact hl)⟩
    cases i with
    | H_div => exact hstep .H_div (by decide) t k rfl rfl ih
    | H_ct => exact hstep .H_ct (by decide) t k rfl rfl ih
    | H_ss => exact hstep .H_ss (by decide) t k rfl rfl ih
    | H_fb => exact hstep .H_fb (by decide) t k rfl rfl ih
    | H_pk => exact hstep .H_pk (by decide) t k rfl rfl ih
    | H_KDF => exact hstep .H_KDF (by decide) t k rfl rfl ih
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStar, compileCcaGame2, MultiOracleComp.runRandom, Function.update_self]
      cases hlook : log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r =>
        have hmem : (m, pkh, r) ∈ advFoLog := hsyncFo.2 m pkh r hlook
        have hsync' : FoLogSynced ((m, pkh, r) :: advFoLog) log :=
          ⟨fun m' pkh' r' hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; exact List.of_mem_dlookup hlook
            · exact hsyncFo.1 m' pkh' r' hm',
           fun m' pkh' r' hl => List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
        have hno' : NoFoMatchCt alg pubKeys pubPkh challenge.ctX ((m, pkh, r) :: advFoLog) := by
          intro j m' r' hm
          rcases List.mem_cons.mp hm with heq | hm'
          · have h1 : m' = m ∧ pubPkh j = pkh ∧ r' = r := by simpa using heq
            rw [h1.1, h1.2.2]; exact hnoMatch j m r (by rwa [h1.2.1])
          · exact hnoMatch j m' r' hm'
        refine (ih r hsync' hno').trans ?_
        have hle : (qRO .H_FO : ℝ≥0∞) ≤ ((qRO .H_FO + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.le_succ _
        gcongr
      | none =>
        simp only [PMF.map_bind]
        let B : Set T.FoRand :=
          {r | ∃ j : Fin M, pubPkh j = pkh ∧ alg.pkeEncrypt r (pubKeys j).2 m = challenge.ctX}
        have hB : (uniform T.FoRand).toOuterMeasure B ≤ γ := by
          by_cases hex : ∃ j : Fin M, pubPkh j = pkh
          · obtain ⟨j₀, hj₀⟩ := hex
            have hsub : B ⊆ {r | alg.pkeEncrypt r (pubKeys j₀).2 m = challenge.ctX} := by
              rintro r ⟨j, hj, hct⟩
              have hjeq : j = j₀ := hinjPkh (hj.trans hj₀.symm)
              rwa [← hjeq]
            exact ((uniform T.FoRand).toOuterMeasure.mono hsub).trans
              (hSpread (pubKeys j₀).2 m challenge.ctX)
          · have hemp : B = ∅ := by
              ext r; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨j, hj, -⟩; exact hex ⟨j, hj⟩
            rw [hemp]; simp
        refine (pmfDist_bind_split_le (uniform T.FoRand) _ _ B
          (ε := (qRO .H_FO : ℝ≥0∞) * γ) fun r hr => ?_).trans ?_
        · refine ih r (advFoLog := (m, pkh, r) :: advFoLog)
            (log := ⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log) ?_ ?_
          · exact ⟨fun m' pkh' r' hm => by
              rcases List.mem_cons.mp hm with heq | hm'
              · cases heq; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm'),
             fun m' pkh' r' hl => by
              by_cases heq : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) = ⟨.H_FO, (m, pkh)⟩
              · cases heq
                rw [List.dlookup_cons_eq] at hl
                have hr' : r = r' := Option.some.inj hl
                subst hr'; exact List.mem_cons_self
              · simp only [List.dlookup, Ne.symm heq, ↓reduceDIte] at hl
                exact List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
          · intro j m' r' hm
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq
              intro hct; exact hr ⟨j, rfl, hct⟩
            · exact hnoMatch j m' r' hm'
        · calc (uniform T.FoRand).toOuterMeasure B + (qRO .H_FO : ℝ≥0∞) * γ
              ≤ γ + (qRO .H_FO : ℝ≥0∞) * γ := by gcongr
            _ = ((qRO .H_FO + 1 : ℕ) : ℝ≥0∞) * γ := by push_cast; ring
  | @decQuery dq k qRO qD _ ih =>
    by_cases hch : dq = challenge
    · rw [hch]
      simp only [guardCtStar, compileCcaGame2, ↓reduceIte]
      exact ih .botStage1 hsyncFo hnoMatch
    · by_cases hct : dq.ctX = challenge.ctX
      · -- `simDecapU12Comp` immediately returns `.pure .botStage1` because `NoFoMatchCt` holds!
        have hfindNone : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog = none := by
          cases hf : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog with
          | none => rfl
          | some jm =>
            obtain ⟨j, m⟩ := jm
            obtain ⟨r, hmem, henc⟩ := findRecordedFo_some hf
            exact absurd (henc.trans hct) (hnoMatch j m r hmem)
        have hsimPure : simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq = .pure .botStage1 := by
          simp [simDecapU12Comp, hfindNone]
        simp only [guardCtStar, hct, ↓reduceIte, compileCcaGame2, hch, hsimPure]
        exact ih .botStage1 hsyncFo hnoMatch
      · simp only [guardCtStar, hct, ↓reduceIte, compileCcaGame2, hch]
        rw [runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq),
          runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq),
          PMF.map_bind, PMF.map_bind]
        set pref := (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq).runRandom log
        classical
        refine (pmfDist_bind_le pref _ _
          (fun y => if y ∈ pref.support then (qRO .H_FO : ℝ≥0∞) * γ else 1)
          fun y => ?_).trans ?_
        · by_cases hy : y ∈ pref.support
          · rw [ite_eq_left hy]
            -- `simDecapU12Comp` never queries `H_FO`, so `FoLogSynced` is preserved!
            have hsync1 : FoLogSynced advFoLog y.2 := by
              refine ⟨fun m' pkh' r' hm => runRandom_log_subset hy (hsyncFo.1 m' pkh' r' hm), ?_⟩
              intro m' pkh' r' hl
              have hnotNew : ∀ e ∈ y.2, e.1.1 = .H_FO → e ∈ log := by
                have hsim := hy
                dsimp only [pref, simDecapU12Comp] at hsim
                cases hfo : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog with
                | none =>
                  rw [hfo] at hsim; dsimp only [MultiOracleComp.runRandom] at hsim
                  obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsim)
                  exact fun _ he _ => he
                | some p =>
                  rw [hfo] at hsim; dsimp only at hsim
                  obtain ⟨_, l1, h1, -, -, hn1⟩ := runRandom_query_step hsim
                  obtain ⟨_, l2, h2, -, -, hn2⟩ := runRandom_query_step h1
                  obtain ⟨kEnc, l3, h3, -, -, hn3⟩ := runRandom_query_step h2
                  have hy2 : y.2 = l3 := by
                    cases ha : alg.aeadDecrypt kEnc dq.aeadCt with
                    | none =>
                      rw [ha] at h3; dsimp only [MultiOracleComp.runRandom] at h3
                      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
                    | some pt =>
                      rw [ha] at h3; dsimp only at h3
                      split_ifs at h3
                      · cases hcn : alg.checkNote ivkC dq.epk pt with
                        | none =>
                          rw [hcn] at h3; dsimp only [MultiOracleComp.runRandom] at h3
                          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
                        | some n =>
                          rw [hcn] at h3; dsimp only [MultiOracleComp.runRandom] at h3
                          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
                      · simp only [MultiOracleComp.runRandom] at h3
                        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
                  rw [hy2]
                  intro e he hi
                  rcases hn3 e he with he2 | rfl
                  · rcases hn2 e he2 with he1 | rfl
                    · rcases hn1 e he1 with he0 | rfl
                      · exact he0
                      · cases hi
                    · cases hi
                  · cases hi
              have hmem0 : ⟨⟨.H_FO, (m', pkh')⟩, r'⟩ ∈ log :=
                hnotNew _ (List.of_mem_dlookup hl) rfl
              cases h0 : log.dlookup ⟨.H_FO, (m', pkh')⟩ with
              | none => exact absurd (List.mem_keys_of_mem hmem0) (List.dlookup_eq_none.mp h0)
              | some r0 =>
                have hr0 : r0 = r' := Option.some.inj ((dlookup_of_runRandom_support hy h0).symm.trans hl)
                subst hr0
                exact hsyncFo.2 m' pkh' r0 h0
            exact ih y.1 hsync1 hnoMatch
          · rw [ite_eq_right hy]
            exact pmfDist_le_one _ _
        · calc ∑' y, pref y * (if y ∈ pref.support then (qRO .H_FO : ℝ≥0∞) * γ else 1)
              ≤ ∑' y, pref y * ((qRO .H_FO : ℝ≥0∞) * γ) := by
                refine ENNReal.tsum_le_tsum fun y => ?_
                by_cases hy : y ∈ pref.support
                · rw [ite_eq_left hy]
                · have hz : pref y = 0 := by simpa [PMF.mem_support_iff] using hy
                  simp [hz]
            _ = (qRO .H_FO : ℝ≥0∞) * γ := pmf_tsum_mul_const pref _

/-! ## Auxiliary reductions and Hop 1 → 3 / Hop 1 → 2 assembly -/

/-- `guardCtStarTrack` collects at most `acc.length + qD` forgery candidates on every support
outcome under `compileCcaGame1SkipChalFo`. -/
theorem guardCtStarTrack_len_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) {acc : List T.AeadCt} {hit hit' out : Bool}
    {log log' : (xiphosOracleSpec T).Log} {L : List T.AeadCt}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar A acc hit)).runRandom log).support) :
    L.length ≤ acc.length + qD := by
  induction hq generalizing acc hit log with
  | pure b _ _ =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    obtain ⟨h1, -⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    obtain ⟨-, h2⟩ := Prod.mk.inj h1
    obtain ⟨rfl, -⟩ := Prod.mk.inj h2
    exact Nat.le_add_right _ _
  | @roQuery i t k qRO qD _ ih =>
    have hro (i0 : XiphosOracleId) (t0 : (xiphosOracleSpec T).domain i0)
        (k0 : (xiphosOracleSpec T).range i0 → CcaAdversary T Bool)
        (hit'0 : (xiphosOracleSpec T).range i0 → Bool)
        (ih0 : ∀ r {acc hit log},
          ((out, L, hit'), log') ∈
            ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
              (guardCtStarTrack challenge mStar (k0 r) acc hit)).runRandom log).support →
            L.length ≤ acc.length + qD)
        (h0 : ((out, L, hit'), log') ∈
          ((MultiOracleComp.query i0 t0 fun r =>
              compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
                (guardCtStarTrack challenge mStar (k0 r) acc (hit'0 r))).runRandom log).support) :
        L.length ≤ acc.length + qD := by
      simp only [MultiOracleComp.runRandom] at h0
      split at h0
      · exact ih0 _ h0
      · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
        exact ih0 r hr
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      exact hro .H_FO (m, pkh) k (fun _ => hit || decide (m = mStar)) ih h
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      exact hro .H_ss (m, cth) k (fun _ => hit || decide (m = mStar)) ih h
    | H_div => exact hro .H_div t k (fun _ => hit) ih h
    | H_ct => exact hro .H_ct t k (fun _ => hit) ih h
    | H_fb => exact hro .H_fb t k (fun _ => hit) ih h
    | H_pk => exact hro .H_pk t k (fun _ => hit) ih h
    | H_KDF => exact hro .H_KDF t k (fun _ => hit) ih h
  | @decQuery dq k qRO qD _ ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      have hle := ih .botStage1 h
      by_cases hep : dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt
      · rw [ite_eq_left hep] at hle; simp only [List.length_cons] at hle; omega
      · rw [ite_eq_right hep] at hle; omega
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo] at h
      have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [hne, ↓reduceIte] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at h
      obtain ⟨⟨dout, l1⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hle := ih dout h2
      omega

/-- Identical-until-bad bound for a log-key event `F` disjoint from the differing key set `K`:
if `log₀` and `log₁` agree on all lookups outside `K`, `log₁` contains no keys in `K`, and
neither `log₀` nor `log₁` contains any key in `F`, then the probability of querying some key in
`F` under `log₀` is at most the probability under `log₁` plus the probability of querying `K`
under `log₁`. -/
theorem runRandom_identical_until_bad_keyEvent_le {ι : Type*} {spec : OracleSpec ι}
    [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
    [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type*}
    (A : MultiOracleComp spec α) (K F : Set spec.Query)
    {log₀ log₁ : spec.Log}
    (hagree : ∀ x, x ∉ K → log₀.dlookup x = log₁.dlookup x)
    (hK1 : ∀ x ∈ K, x ∉ log₁.keys)
    (hF0 : ∀ x ∈ F, x ∉ log₀.keys)
    (hF1 : ∀ x ∈ F, x ∉ log₁.keys)
    (_hdisj : ∀ x, x ∈ F → x ∉ K) :
    (A.runRandom log₀).toOuterMeasure {y | ∃ x ∈ F, x ∈ y.2.keys} ≤
      (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ F, x ∈ y.2.keys} +
      (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction A generalizing log₀ log₁ with
  | pure a =>
    have hzero : ((MultiOracleComp.pure a : MultiOracleComp spec α).runRandom log₀).toOuterMeasure
        {y | ∃ x ∈ F, x ∈ y.2.keys} = 0 := by
      simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
      exact ite_eq_right (by rintro ⟨x, hxF, hxL⟩; exact hF0 x hxF hxL)
    rw [hzero]; exact zero_le
  | query i t k ih =>
    by_cases hK : (⟨i, t⟩ : spec.Query) ∈ K
    · have hone : ((MultiOracleComp.query i t k).runRandom log₁).toOuterMeasure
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
      exact (unified_pmf_le_one _ _).trans le_add_self
    · have hlook := hagree ⟨i, t⟩ hK
      simp only [MultiOracleComp.runRandom]
      rw [hlook]
      cases h : log₁.dlookup ⟨i, t⟩ with
      | some r => exact ih r hagree hK1 hF0 hF1
      | none =>
        by_cases hF : (⟨i, t⟩ : spec.Query) ∈ F
        · have hone : ((uniform (spec.range i)).bind fun r =>
              (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
              {y | ∃ x ∈ F, x ∈ y.2.keys} = 1 := by
            rw [PMF.toOuterMeasure_apply_eq_one_iff]
            rintro ⟨a, log'⟩ hsupp
            obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
            exact ⟨⟨i, t⟩, hF, List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)⟩
          rw [hone]
          exact (unified_pmf_le_one _ _).trans (le_add_right le_rfl)
        · have hagree' (r : spec.range i) : ∀ x, x ∉ K →
              (⟨⟨i, t⟩, r⟩ :: log₀).dlookup x = (⟨⟨i, t⟩, r⟩ :: log₁).dlookup x := by
            intro x hx
            by_cases hxt : x = ⟨i, t⟩
            · subst hxt; simp [List.dlookup_cons_eq]
            · simp only [List.dlookup, Ne.symm hxt, ↓reduceDIte]
              exact hagree x hx
          have hK1' (r : spec.range i) : ∀ x ∈ K, x ∉ (⟨⟨i, t⟩, r⟩ :: log₁).keys := by
            intro x hx hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hK hx
            · exact hK1 x hx hmem'
          have hF0' (r : spec.range i) : ∀ x ∈ F, x ∉ (⟨⟨i, t⟩, r⟩ :: log₀).keys := by
            intro x hx hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hF hx
            · exact hF0 x hx hmem'
          have hF1' (r : spec.range i) : ∀ x ∈ F, x ∉ (⟨⟨i, t⟩, r⟩ :: log₁).keys := by
            intro x hx hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact hF hx
            · exact hF1 x hx hmem'
          rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
            PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun r => ?_
          rw [← mul_add]
          exact mul_le_mul_right (ih r (hagree' r) (hK1' r) (hF0' r) (hF1' r)) _

/-- Averaging over a fresh uniform `ssStar : T.SharedSecret` unused by `C` and `log` (with
`log.count .H_KDF = 0`), the probability that `C.runRandom log` makes any `H_KDF` query carrying
`ssStar` is at most `q .H_KDF / |SharedSecret|`. -/
theorem runRandom_anyKdfSsHit_prob_le {T : XiphosTypes} {α : Type}
    (C : MultiOracleComp (xiphosOracleSpec T) α) {q : XiphosOracleId → ℕ}
    (hq : C.QueryBound q) (log : (xiphosOracleSpec T).Log) (h0 : log.count .H_KDF = 0) :
    ∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
      (C.runRandom log).toOuterMeasure
        {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} ≤
      (q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
  have hrewrite (ssStar : T.SharedSecret) :
      (C.runRandom log).toOuterMeasure
        {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} =
      ∑' y, (C.runRandom log) y *
        ({ss | ss ∈ game23ExtractKdfSeeds y.2.keys}.indicator (fun _ => (1 : ℝ≥0∞)) ssStar) := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun y => ?_
    have hiff : (∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys) ↔
        ssStar ∈ game23ExtractKdfSeeds y.2.keys := by
      rw [game23ExtractKdfSeeds, List.mem_filterMap]
      constructor
      · rintro ⟨ec, ep, hmem⟩
        exact ⟨⟨.H_KDF, (ec, ep, ssStar)⟩, hmem, rfl⟩
      · rintro ⟨⟨i, t⟩, hmem, hsome⟩
        cases i with
        | H_KDF =>
          obtain ⟨ec, ep, ss⟩ := t
          simp only [Option.some.injEq] at hsome
          subst hsome
          exact ⟨ec, ep, hmem⟩
        | H_div | H_ct | H_ss | H_fb | H_pk | H_FO => simp at hsome
    by_cases hp : ssStar ∈ game23ExtractKdfSeeds y.2.keys
    · rw [Set.indicator_of_mem (show y ∈ {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} from
          hiff.mpr hp),
        Set.indicator_of_mem (show ssStar ∈ {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} from hp),
        mul_one]
    · rw [Set.indicator_of_notMem (show y ∉ {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} from
          fun h => hp (hiff.mp h)),
        Set.indicator_of_notMem (show ssStar ∉ {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} from hp),
        mul_zero]
  simp_rw [hrewrite, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc ∑' y, ∑' ssStar : T.SharedSecret,
        (uniform T.SharedSecret) ssStar *
          ((C.runRandom log) y *
            ({ss | ss ∈ game23ExtractKdfSeeds y.2.keys}.indicator (fun _ => (1 : ℝ≥0∞)) ssStar))
      = ∑' y, (C.runRandom log) y *
          (uniform T.SharedSecret).toOuterMeasure {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} := by
        refine tsum_congr fun y => ?_
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun ssStar => ?_
        by_cases hp : ssStar ∈ game23ExtractKdfSeeds y.2.keys
        · rw [Set.indicator_of_mem (show ssStar ∈ {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} from hp),
            Set.indicator_of_mem (show ssStar ∈ {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} from hp),
            mul_one, mul_comm]
        · rw [Set.indicator_of_notMem (show ssStar ∉ {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} from hp),
            Set.indicator_of_notMem (show ssStar ∉ {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} from hp),
            mul_zero, mul_zero]
    _ ≤ ∑' y, (C.runRandom log) y * ((q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        by_cases hy : y ∈ (C.runRandom log).support
        · have hcnt := log_count_le_of_mem_support_runRandom hq hy .H_KDF
          rw [h0, zero_add] at hcnt
          have hlen : (game23ExtractKdfSeeds y.2.keys).length ≤ q .H_KDF :=
            (game23ExtractKdfSeeds_length_le y.2).trans hcnt
          have hmem : (uniform T.SharedSecret).toOuterMeasure
              {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} ≤
              ((game23ExtractKdfSeeds y.2.keys).length : ℝ≥0∞) / Fintype.card T.SharedSecret := by
            have hmap := PMF.toOuterMeasure_map_apply
              (fun a : T.SharedSecret => decide (a ∈ game23ExtractKdfSeeds y.2.keys))
              (uniform T.SharedSecret) ({true} : Set Bool)
            have hsing : ((uniform T.SharedSecret).map fun a =>
                decide (a ∈ game23ExtractKdfSeeds y.2.keys)).toOuterMeasure ({true} : Set Bool) =
                ((uniform T.SharedSecret).map fun a =>
                  decide (a ∈ game23ExtractKdfSeeds y.2.keys)) true := by simp
            have hset : (fun a : T.SharedSecret => decide (a ∈ game23ExtractKdfSeeds y.2.keys)) ⁻¹'
                ({true} : Set Bool) = {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} := by
              ext ss; simp
            rw [← hset, ← hmap, hsing]
            exact uniform_mem_list_le (game23ExtractKdfSeeds y.2.keys)
          have hle : (uniform T.SharedSecret).toOuterMeasure
              {ss | ss ∈ game23ExtractKdfSeeds y.2.keys} ≤
              (q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret :=
            hmem.trans (by gcongr)
          gcongr
        · have hz : (C.runRandom log) y = 0 := by simpa [PMF.mem_support_iff] using hy
          simp [hz]
    _ = (q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := pmf_tsum_mul_const _ _

/-- Under the secret-free Game 2 simulator `compileCcaGame2`, the probability that
`detectDirectChalHit mStar B false` outputs `true` is bounded by the probability that running `B`
itself leaves `mStar ∈ game23ExtractMessages log'.keys`. -/
theorem detectDirectChalHit_game2_le_extract {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (mStar : T.Msg)
    (B : CcaAdversary T Bool) (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (log : (xiphosOracleSpec T).Log) :
    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
      (detectDirectChalHit mStar B false) advFoLog).runRandom log).toOuterMeasure
        {y | y.1 = true} ≤
    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge B advFoLog).runRandom log).toOuterMeasure
        {y | mStar ∈ game23ExtractMessages y.2.keys} := by
  induction B generalizing advFoLog log with
  | pure b =>
    simp [detectDirectChalHit, compileCcaGame2, MultiOracleComp.runRandom,
      PMF.toOuterMeasure_pure_apply]
  | roQuery i t k ih =>
    have hnon (i0 : XiphosOracleId) (t0 : (xiphosOracleSpec T).domain i0)
        (k0 : (xiphosOracleSpec T).range i0 → CcaAdversary T Bool)
        (hcomp1 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (detectDirectChalHit mStar (.roQuery i0 t0 k0) false) advFoLog =
            .query i0 t0 (fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (detectDirectChalHit mStar (k0 r) false) advFoLog))
        (hcomp2 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i0 t0 k0) advFoLog =
            .query i0 t0 (fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (k0 r) advFoLog))
        (ih0 : ∀ r advFoLog log,
          ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (detectDirectChalHit mStar (k0 r) false) advFoLog).runRandom log).toOuterMeasure
              {y | y.1 = true} ≤
          ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k0 r) advFoLog).runRandom log).toOuterMeasure
              {y | mStar ∈ game23ExtractMessages y.2.keys}) :
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
          (detectDirectChalHit mStar (.roQuery i0 t0 k0) false) advFoLog).runRandom log).toOuterMeasure
            {y | y.1 = true} ≤
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
          (.roQuery i0 t0 k0) advFoLog).runRandom log).toOuterMeasure
            {y | mStar ∈ game23ExtractMessages y.2.keys} := by
      rw [hcomp1, hcomp2]
      simp only [MultiOracleComp.runRandom]
      cases log.dlookup ⟨i0, t0⟩ with
      | some r => exact ih0 r advFoLog log
      | none =>
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
        exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih0 r advFoLog _) _
    cases i with
    | H_div => exact hnon .H_div t k rfl rfl ih
    | H_ct => exact hnon .H_ct t k rfl rfl ih
    | H_fb => exact hnon .H_fb t k rfl rfl ih
    | H_pk => exact hnon .H_pk t k rfl rfl ih
    | H_KDF => exact hnon .H_KDF t k rfl rfl ih
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      by_cases hm : m = mStar
      · subst hm
        have hone :
            ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (.roQuery .H_FO (m, pkh) k) advFoLog).runRandom log).toOuterMeasure
              {y | m ∈ game23ExtractMessages y.2.keys} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨a, log'⟩ hsupp
          have hmem : ⟨.H_FO, (m, pkh)⟩ ∈ log'.keys := by
            simp only [compileCcaGame2, MultiOracleComp.runRandom] at hsupp
            split at hsupp
            · rename_i r hr
              exact List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hr))
            · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
              exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
          show m ∈ game23ExtractMessages log'.keys
          dsimp only [game23ExtractMessages]; rw [List.mem_filterMap]
          exact ⟨⟨.H_FO, (m, pkh)⟩, hmem, rfl⟩
        rw [hone]; exact unified_pmf_le_one _ _
      · simp only [detectDirectChalHit, decide_eq_false hm, Bool.false_or, compileCcaGame2,
          MultiOracleComp.runRandom]
        cases log.dlookup ⟨.H_FO, (m, pkh)⟩ with
        | some r => exact ih r ((m, pkh, r) :: advFoLog) log
        | none =>
          rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
          exact ENNReal.tsum_le_tsum fun r =>
            mul_le_mul_right (ih r ((m, pkh, r) :: advFoLog) _) _
    | H_ss =>
      obtain ⟨m, cth⟩ := t
      by_cases hm : m = mStar
      · subst hm
        have hone :
            ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (.roQuery .H_ss (m, cth) k) advFoLog).runRandom log).toOuterMeasure
              {y | m ∈ game23ExtractMessages y.2.keys} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨a, log'⟩ hsupp
          have hmem : ⟨.H_ss, (m, cth)⟩ ∈ log'.keys := by
            simp only [compileCcaGame2, MultiOracleComp.runRandom] at hsupp
            split at hsupp
            · rename_i r hr
              exact List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hr))
            · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
              exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
          show m ∈ game23ExtractMessages log'.keys
          dsimp only [game23ExtractMessages]; rw [List.mem_filterMap]
          exact ⟨⟨.H_ss, (m, cth)⟩, hmem, rfl⟩
        rw [hone]; exact unified_pmf_le_one _ _
      · simp only [detectDirectChalHit, decide_eq_false hm, Bool.false_or, compileCcaGame2,
          MultiOracleComp.runRandom]
        cases log.dlookup ⟨.H_ss, (m, cth)⟩ with
        | some r => exact ih r advFoLog log
        | none =>
          rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
          exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r advFoLog _) _
  | decQuery dq k ih =>
    simp only [detectDirectChalHit, compileCcaGame2]
    split_ifs
    · exact ih .botStage1 advFoLog log
    · rw [runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq),
        runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq),
        PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (ih y.1 advFoLog y.2) _

/-- Explicit `A.qD`-attempt one-ciphertext AEAD INT-CTXT adversary extracted from a single
`UnifiedCcaAdversary A`: given `cStar`, samples the independent PKE/ROM challenge state
`(s, rho, m*, r*, pkh*, cth*, unpubSeed)`, runs `compileCcaGame1SkipChalFo` on `pubLog` with
`guardCtStarTrack`, and returns the collected `dq.aeadCt` forgery candidates. -/
noncomputable def unifiedIntCtxtAdversary
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) : AeadIntCtxtAdversary T.AeadCt where
  forge cStar :=
    ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform (Fin M → T.Seed)).bind fun rho =>
        let inst : MLWRInstance T.Seed Sample M :=
          (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
        (uniform T.Msg).bind fun mStar =>
          ucfg.cfg.pke.encSecretDist.bind fun rStar =>
            let ctRaw := ucfg.cfg.pke.encrypt (inst.1 ucfg.cfg.challengeIdx)
              (inst.2 ucfg.cfg.challengeIdx) rStar mStar
            (uniform T.PkHash).bind fun pkhStar =>
              (uniform T.CtHash).bind fun cthStar =>
                (uniform T.Seed).bind fun unpubSeed =>
                  let view := ucfg.cfg.toPublicView inst ctRaw cStar
                  let pubKeys : Fin M → T.Div × T.Pk :=
                    fun j => (ucfg.cfg.diversifiers j, view.pubKeys j)
                  let log := ucfg.cfg.pubLog inst ctRaw pkhStar cthStar
                  ((compileCcaGame1SkipChalFo ucfg.cfg.alg s pubKeys unpubSeed ucfg.cfg.ivkC
                    view.challenge ucfg.cfg.challengeIdx mStar
                    (guardCtStarTrack view.challenge mStar (A.run view) [] false)).runRandom
                      log).map fun y => y.1.2.1
  maxQueries := A.qD
  forge_len_le := by
    intro cStar L hL
    obtain ⟨s, -, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨rho, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    obtain ⟨mStar, -, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    obtain ⟨rStar, -, h4⟩ := (PMF.mem_support_bind_iff _ _ _).mp h3
    obtain ⟨pkhStar, -, h5⟩ := (PMF.mem_support_bind_iff _ _ _).mp h4
    obtain ⟨cthStar, -, h6⟩ := (PMF.mem_support_bind_iff _ _ _).mp h5
    obtain ⟨unpubSeed, -, h7⟩ := (PMF.mem_support_bind_iff _ _ _).mp h6
    obtain ⟨⟨⟨out, L', hit'⟩, log'⟩, hsupp, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp h7
    dsimp only at hEq; subst hEq
    have hle := guardCtStarTrack_len_le _ _ _ _ _ _ _ _ (A.queryBound _) hsupp
    simpa only [List.length_nil, zero_add] using hle

/-- Explicit `M`-key list-OW-CPA adversary extracted from the guarded `toGuardedGame2Adversary`
running on `pubLog` (with at most `A.qRO .H_FO + A.qRO .H_ss + A.qD` candidate guesses, zero
factor-of-`M` loss via `MLWR.mKey_listOwCpa_prob_le`). -/
noncomputable def unifiedGuardOwCpaAdversary
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    MKeyListOwCpaAdversary T.Seed Sample CtU CtTag T.Msg M where
  challengeIdx := ucfg.cfg.challengeIdx
  guess inst ctRaw :=
    (uniform T.PkHash).bind fun pkhStar =>
      (uniform T.CtHash).bind fun cthStar =>
        (uniform T.AeadKey).bind fun kStar =>
          let view := ucfg.cfg.toPublicView inst ctRaw
            (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
          let log := ucfg.cfg.pubLog inst ctRaw pkhStar cthStar
          (((toGuardedGame2Adversary ucfg.cfg.alg A).run view).runRandom log).map fun y =>
            game23ExtractMessages y.2.keys
  maxGuesses := A.qRO .H_FO + A.qRO .H_ss + A.qD
  guess_len_le := by
    intro inst ctRaw L hL
    obtain ⟨pkhStar, -, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨cthStar, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    obtain ⟨kStar, -, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    obtain ⟨⟨out, log'⟩, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h3
    set view := ucfg.cfg.toPublicView inst ctRaw
      (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
    set log0 := ucfg.cfg.pubLog inst ctRaw pkhStar cthStar
    have hFO := log_count_le_of_mem_support_runRandom
      ((toGuardedGame2Adversary ucfg.cfg.alg A).queryBound view) hsupp .H_FO
    have hSS := log_count_le_of_mem_support_runRandom
      ((toGuardedGame2Adversary ucfg.cfg.alg A).queryBound view) hsupp .H_ss
    have h0FO : log0.count .H_FO = 0 := by
      simp [log0, Game234Config.pubLog, OracleSpec.Log.count]
    have h0SS : log0.count .H_ss = 0 := by
      simp [log0, Game234Config.pubLog, OracleSpec.Log.count]
    rw [h0FO, zero_add] at hFO
    rw [h0SS, zero_add] at hSS
    have hsum : log'.count .H_FO + log'.count .H_ss ≤ A.qRO .H_FO + A.qRO .H_ss + A.qD := by
      simp only [toGuardedGame2Adversary, toGuardedUnifiedAdversary, toGame2Adversary,
        game2Budget] at hFO hSS
      omega
    exact (game23ExtractMessages_length_le log').trans hsum

/-- Finite subadditivity of `PMF.toOuterMeasure`. -/
private theorem pmf_toOuterMeasure_union_le {α : Type*} (P : PMF α) (S U : Set α) :
    P.toOuterMeasure (S ∪ U) ≤ P.toOuterMeasure S + P.toOuterMeasure U := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hS : x ∈ S <;> by_cases hU : x ∈ U <;> simp [hS, hU]

/-- Relating `P.toOuterMeasure {y | f y = true}` directly to `(P.map f) true`. -/
private theorem pmf_toOuterMeasure_eq_map_true {γ : Type*} (P : PMF γ) (f : γ → Bool) :
    P.toOuterMeasure {y | f y = true} = (P.map f) true := by
  have hm := PMF.toOuterMeasure_map_apply f P ({true} : Set Bool)
  have hset : f ⁻¹' ({true} : Set Bool) = {y | f y = true} := by ext y; simp
  rw [hset] at hm
  simpa using hm.symm

/-- Split a `pmfDist` bind bound on a bad set `B` with a per-point good bound `h x`. -/
private theorem pmfDist_bind_split_sum_le {α : Type*} (P : PMF α) (f g : α → PMF Bool)
    (B : Set α) (h : α → ℝ≥0∞)
    (hgood : ∀ x, x ∉ B → pmfDist (f x) (g x) ≤ h x) :
    pmfDist (P.bind f) (P.bind g) ≤ P.toOuterMeasure B + ∑' x, P x * h x := by
  classical
  refine (pmfDist_bind_le P f g (fun x => if x ∈ B then 1 else h x) fun x => by
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]; exact pmfDist_le_one _ _
    · rw [ite_eq_right hx]; exact hgood x hx).trans ?_
  calc ∑' x, P x * (if x ∈ B then 1 else h x)
      ≤ ∑' x, (B.indicator P x + P x * h x) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ B
        · rw [ite_eq_left hx, mul_one, Set.indicator_of_mem hx]; exact le_add_right le_rfl
        · rw [ite_eq_right hx, Set.indicator_of_notMem hx, zero_add]
    _ = P.toOuterMeasure B + ∑' x, P x * h x := by
        rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]

/-- Bundled outer sample for Hop 1 → 3 (`s, rho, mStar, rStar, pkhStar, cthStar, kStar,
unpubSeed`). -/
private structure UnifiedState (T : XiphosTypes) (M : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  s : T.SecretVec
  /-- `M` decoupled matrix seeds `rho_0, ..., rho_{M-1}`. -/
  rho : Fin M → T.Seed
  /-- Challenge plaintext message `m*`. -/
  mStar : T.Msg
  /-- Challenge FO encryption randomness `r*`. -/
  rStar : T.FoRand
  /-- Challenge public-key hash `pkh*`. -/
  pkhStar : T.PkHash
  /-- Challenge ciphertext hash `cth*`. -/
  cthStar : T.CtHash
  /-- Challenge AEAD key `k*`. -/
  kStar : T.AeadKey
  /-- Unpublished-diversifier fallback seed `unpubSeed`. -/
  unpubSeed : T.Seed

/-- Outer sampling distribution over `UnifiedState T M` (independent of `ssStar`). -/
private noncomputable def unifiedStateDist
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M) : PMF (UnifiedState T M) :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Msg).bind fun mStar =>
        ucfg.cfg.pke.encSecretDist.bind fun rStar =>
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.Seed).map fun unpubSeed =>
                  ⟨s, rho, mStar, rStar, pkhStar, cthStar, kStar, unpubSeed⟩

/-- Real MLWR instance derived from a `UnifiedState`. -/
private def UnifiedState.inst (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : MLWRInstance T.Seed Sample M :=
  (x.rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (x.rho j) x.s)

/-- Raw challenge PKE ciphertext derived from a `UnifiedState`. -/
private def UnifiedState.ctRaw (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : CtU × CtTag :=
  ucfg.cfg.pke.encrypt (x.rho ucfg.cfg.challengeIdx)
    (ucfg.cfg.pke.keyCfg.roundProd (x.rho ucfg.cfg.challengeIdx) x.s) x.rStar x.mStar

/-- Public view derived from a `UnifiedState` and challenge bit `b`. -/
private def UnifiedState.view (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) : PublicView T M :=
  ucfg.cfg.toPublicView (x.inst ucfg) (x.ctRaw ucfg)
    (ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b))

/-- Published `(div, pk)` table derived from a `UnifiedState` and challenge bit `b`. -/
private def UnifiedState.pubKeys (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) : Fin M → T.Div × T.Pk :=
  fun j => (ucfg.cfg.diversifiers j, (x.view ucfg b).pubKeys j)

/-- Game 3 public log `pubLog` for a `UnifiedState`. -/
private def UnifiedState.logPub (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.pubLog (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar

/-- Game 2.5 log `game25Log` for a `UnifiedState` and `ssStar`. -/
private def UnifiedState.log25 (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) (ssStar : T.SharedSecret) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.game25Log (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar ssStar x.kStar

/-- Game 2 log `game2Log` for a `UnifiedState` and `ssStar`. -/
private def UnifiedState.log2 (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) (ssStar : T.SharedSecret) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.game2Log (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar x.mStar x.rStar ssStar x.kStar

/-- Challenge message-query key set `{H_FO(m*, pkh*), H_ss(m*, cth*)}`. -/
private def UnifiedState.Kmsg (x : UnifiedState T M) : Set (xiphosOracleSpec T).Query :=
  {⟨.H_FO, (x.mStar, x.pkhStar)⟩, ⟨.H_ss, (x.mStar, x.cthStar)⟩}

/-- Challenge KDF-query key singleton `{H_KDF(ecdhSS*, epk*, ss*)}`. -/
private def UnifiedState.Kkdf (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (ssStar : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
  {⟨.H_KDF, (ucfg.cfg.challengeEcdhSS, ucfg.cfg.epkStar, ssStar)⟩}

/-- Tracked skip-challenge-FO computation for `UnifiedState`. -/
private def UnifiedState.trComp (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) (x : UnifiedState T M) :
    MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
  let v := x.view ucfg b
  compileCcaGame1SkipChalFo ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
    v.challenge ucfg.cfg.challengeIdx x.mStar (guardCtStarTrack v.challenge x.mStar (A.run v) [] false)

/-- Tracked unmodified-Game-1 computation for `UnifiedState`. -/
private def UnifiedState.reComp (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) (x : UnifiedState T M) :
    MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
  let v := x.view ucfg b
  compileCcaGame1 ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
    v.challenge (guardCtStarTrack v.challenge x.mStar (A.run v) [] false)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- `pubKeys` second projection matches `alg.derivePk x.s (x.rho j)`. -/
private theorem UnifiedState.pubKeys_snd_eq (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) (j : Fin M) :
    (x.pubKeys ucfg b j).2 = ucfg.cfg.alg.derivePk x.s (x.rho j) :=
  ucfg.encodePk_roundProd x.s (x.rho j)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Challenge ciphertext equals `alg.pkeEncrypt x.rStar pk* x.mStar`. -/
private theorem UnifiedState.ctX_eq (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) :
    (x.view ucfg b).challenge.ctX =
      ucfg.cfg.alg.pkeEncrypt x.rStar (x.pubKeys ucfg b ucfg.cfg.challengeIdx).2 x.mStar := by
  rw [x.pubKeys_snd_eq]
  exact ucfg.encodeCt_encrypt x.s (x.rho ucfg.cfg.challengeIdx) x.rStar x.mStar

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Probability that `x.rho` is non-injective under `unifiedStateDist` is at most `C(M, 2) / |Seed|`. -/
private theorem unifiedStateDist_badRho_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M) :
    (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed := by
  have hmapEq : (unifiedStateDist ucfg).map UnifiedState.rho = uniform (Fin M → T.Seed) := by
    dsimp only [unifiedStateDist]
    simp [PMF.map, PMF.bind_bind, PMF.bind_pure, PMF.bind_const]
  have houter : (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} =
      (uniform (Fin M → T.Seed)).toOuterMeasure {rho | ¬ Function.Injective rho} := by
    rw [← hmapEq, PMF.toOuterMeasure_map_apply]; rfl
  rw [houter]
  exact uniform_not_injective_le (M := M) (α := T.Seed)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Probability that the challenge ciphertext fails to decrypt to `x.mStar` under `unifiedStateDist`
is at most `δ_DFR`. -/
private theorem unifiedStateDist_badDfr_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M) {δ_DFR : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR) :
    (unifiedStateDist ucfg).toOuterMeasure
      {x | ucfg.cfg.alg.pkeDecrypt x.s
        (ucfg.cfg.alg.pkeEncrypt x.rStar (ucfg.cfg.alg.derivePk x.s (x.rho ucfg.cfg.challengeIdx))
          x.mStar) ≠ x.mStar} ≤ δ_DFR := by
  let proj (x : UnifiedState T M) := (x.s, x.rho, x.mStar, x.rStar)
  have hmapEq : (unifiedStateDist ucfg).map proj =
      ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            (uniform T.FoRand).map fun rStar => (s, rho, mStar, rStar) := by
    dsimp only [unifiedStateDist, proj]
    rw [ucfg.encSecretDist_eq]
    simp [PMF.map, PMF.bind_bind, PMF.bind_const, Function.comp_def]
  have houter : (unifiedStateDist ucfg).toOuterMeasure
      {x | ucfg.cfg.alg.pkeDecrypt x.s
        (ucfg.cfg.alg.pkeEncrypt x.rStar (ucfg.cfg.alg.derivePk x.s (x.rho ucfg.cfg.challengeIdx))
          x.mStar) ≠ x.mStar} =
      ((unifiedStateDist ucfg).map proj).toOuterMeasure
        {p | ucfg.cfg.alg.pkeDecrypt p.1
          (ucfg.cfg.alg.pkeEncrypt p.2.2.2
            (ucfg.cfg.alg.derivePk p.1 (p.2.1 ucfg.cfg.challengeIdx)) p.2.2.1) ≠ p.2.2.1} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [houter, hmapEq]
  simp only [PMF.toOuterMeasure_bind_apply]
  calc ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
        ∑' rho, (uniform (Fin M → T.Seed)) rho *
          ∑' mStar, (uniform T.Msg) mStar *
            ((uniform T.FoRand).map fun rStar => (s, rho, mStar, rStar)).toOuterMeasure _
      ≤ ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
          ∑' rho, (uniform (Fin M → T.Seed)) rho *
            ∑' mStar, (uniform T.Msg) mStar * δ_DFR := by
        refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
        refine ENNReal.tsum_le_tsum fun rho => mul_le_mul_right ?_ _
        refine ENNReal.tsum_le_tsum fun mStar => mul_le_mul_right ?_ _
        rw [PMF.toOuterMeasure_map_apply]
        exact hDFR s (rho ucfg.cfg.challengeIdx) mStar
    _ = δ_DFR := by simp only [pmf_tsum_mul_const]

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Average probability of any `H_KDF(_, _, ssStar)` query under `trComp` on `pubLog` is at most
`(A.qRO .H_KDF + A.qD) / |SharedSecret|`. -/
private theorem unified_prAnyKdfPub_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} ≤
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret := by
  calc _ ≤ ∑' x, (unifiedStateDist ucfg) x *
          (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hqb : (x.trComp ucfg A b).QueryBound (ccaGame1Budget A.qRO A.qD) :=
          compileCcaGame1SkipChalFo_queryBound _ _ _ _ _ _ _ _
            (guardCtStarTrack_queryBound _ _ (A.queryBound _) [] false)
        have h0 : (x.logPub ucfg).count .H_KDF = 0 := by
          simp [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count]
        have hle := runRandom_anyKdfSsHit_prob_le _ hqb _ h0
        simp only [ccaGame1Budget] at hle
        exact mul_le_mul_right hle _
    _ = ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret :=
        pmf_tsum_mul_const _ _

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Exact equality between average `HasForgeHit` on `pubLog` and `aeadIntCtxtAdvantage` of
`unifiedIntCtxtAdversary`. -/
private theorem unified_prForgePub_eq
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | HasForgeHit ucfg.cfg.alg x.kStar
          (ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b)) y.1.2.1} =
      aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) := by
  have hpt (x : UnifiedState T M) :
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | HasForgeHit ucfg.cfg.alg x.kStar
          (ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b)) y.1.2.1} =
      (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y =>
        decide (∃ c' ∈ y.1.2.1,
          c' ≠ ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b) ∧
          (ucfg.cfg.alg.aeadDecrypt x.kStar c').isSome)) true := by
    let f : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log → Bool := fun y =>
      decide (∃ c' ∈ y.1.2.1,
        c' ≠ ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b) ∧
        (ucfg.cfg.alg.aeadDecrypt x.kStar c').isSome)
    have hmap := PMF.toOuterMeasure_map_apply f
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)) ({true} : Set Bool)
    have hsing : (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map f).toOuterMeasure
        ({true} : Set Bool) = (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map f) true := by
      simp
    rw [← hsing, hmap]
    congr 1; ext y; simp [f, HasForgeHit]
  simp_rw [hpt]
  change ((unifiedStateDist ucfg).bind fun x =>
    ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y =>
      decide (∃ c' ∈ y.1.2.1,
        c' ≠ ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b) ∧
        (ucfg.cfg.alg.aeadDecrypt x.kStar c').isSome)) true =
    aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A)
  let F (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (pkhStar : T.PkHash) (cthStar : T.CtHash) (kStar : T.AeadKey) : PMF Bool :=
    (uniform T.Seed).bind fun unpubSeed =>
      let x : UnifiedState T M := ⟨s, rho, mStar, rStar, pkhStar, cthStar, kStar, unpubSeed⟩
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y =>
        decide (∃ c' ∈ y.1.2.1,
          c' ≠ ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b) ∧
          (ucfg.cfg.alg.aeadDecrypt kStar c').isSome)
  have hLHS :
      ((unifiedStateDist ucfg).bind fun x =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y =>
          decide (∃ c' ∈ y.1.2.1,
            c' ≠ ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b) ∧
            (ucfg.cfg.alg.aeadDecrypt x.kStar c').isSome)) =
      ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            ucfg.cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.AeadKey).bind fun kStar => F s rho mStar rStar pkhStar cthStar kStar := by
    dsimp only [unifiedStateDist, F]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hRHS :
      ((uniform T.AeadKey).bind fun kStar =>
        ((unifiedIntCtxtAdversary ucfg A).forge
            (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))).map fun L =>
          decide (∃ c' ∈ L, c' ≠ ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b) ∧
            (ucfg.cfg.alg.aeadDecrypt kStar c').isSome)) =
      (uniform T.AeadKey).bind fun kStar =>
        ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
          (uniform (Fin M → T.Seed)).bind fun rho =>
            (uniform T.Msg).bind fun mStar =>
              ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar => F s rho mStar rStar pkhStar cthStar kStar := by
    dsimp only [unifiedIntCtxtAdversary, F, UnifiedState.trComp, UnifiedState.logPub,
      UnifiedState.pubKeys, UnifiedState.view, UnifiedState.inst, UnifiedState.ctRaw]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  have hcomm :
      (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            ucfg.cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.AeadKey).bind fun kStar => F s rho mStar rStar pkhStar cthStar kStar) =
      ((uniform T.AeadKey).bind fun kStar =>
        ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
          (uniform (Fin M → T.Seed)).bind fun rho =>
            (uniform T.Msg).bind fun mStar =>
              ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar => F s rho mStar rStar pkhStar cthStar kStar) := by
    calc _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
              (uniform (Fin M → T.Seed)).bind fun rho =>
                (uniform T.Msg).bind fun mStar =>
                  ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                    (uniform T.PkHash).bind fun pkhStar =>
                      (uniform T.AeadKey).bind fun kStar =>
                        (uniform T.CtHash).bind fun cthStar => F s rho mStar rStar pkhStar cthStar kStar) :=
          congrArg _ (funext fun s => congrArg _ (funext fun rho => congrArg _ (funext fun mStar =>
            congrArg _ (funext fun rStar => congrArg _ (funext fun pkhStar =>
              PMF.bind_comm (uniform T.CtHash) (uniform T.AeadKey) _)))))
      _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
            (uniform (Fin M → T.Seed)).bind fun rho =>
              (uniform T.Msg).bind fun mStar =>
                ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                  (uniform T.AeadKey).bind fun kStar =>
                    (uniform T.PkHash).bind fun pkhStar =>
                      (uniform T.CtHash).bind fun cthStar => F s rho mStar rStar pkhStar cthStar kStar) :=
          congrArg _ (funext fun s => congrArg _ (funext fun rho => congrArg _ (funext fun mStar =>
            congrArg _ (funext fun rStar => PMF.bind_comm (uniform T.PkHash) (uniform T.AeadKey) _))))
      _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
            (uniform (Fin M → T.Seed)).bind fun rho =>
              (uniform T.Msg).bind fun mStar =>
                (uniform T.AeadKey).bind fun kStar =>
                  ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                    (uniform T.PkHash).bind fun pkhStar =>
                      (uniform T.CtHash).bind fun cthStar => F s rho mStar rStar pkhStar cthStar kStar) :=
          congrArg _ (funext fun s => congrArg _ (funext fun rho => congrArg _ (funext fun mStar =>
            PMF.bind_comm ucfg.cfg.pke.encSecretDist (uniform T.AeadKey) _)))
      _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
            (uniform (Fin M → T.Seed)).bind fun rho =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.Msg).bind fun mStar =>
                  ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                    (uniform T.PkHash).bind fun pkhStar =>
                      (uniform T.CtHash).bind fun cthStar => F s rho mStar rStar pkhStar cthStar kStar) :=
          congrArg _ (funext fun s => congrArg _ (funext fun rho =>
            PMF.bind_comm (uniform T.Msg) (uniform T.AeadKey) _))
      _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
            (uniform T.AeadKey).bind fun kStar =>
              (uniform (Fin M → T.Seed)).bind fun rho =>
                (uniform T.Msg).bind fun mStar =>
                  ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                    (uniform T.PkHash).bind fun pkhStar =>
                      (uniform T.CtHash).bind fun cthStar => F s rho mStar rStar pkhStar cthStar kStar) :=
          congrArg _ (funext fun s => PMF.bind_comm (uniform (Fin M → T.Seed)) (uniform T.AeadKey) _)
      _ = _ := PMF.bind_comm ucfg.cfg.pke.keyCfg.secretDist (uniform T.AeadKey) _
  rw [hLHS, hcomm, ← hRHS]; rfl

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Average probability of `H_pk` collision or `H_div` hit on `rho challengeIdx` under `trComp`
on `pubLog`. -/
private theorem unified_prBadLogPub_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} ≤
      ((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
      ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed := by
  calc _ ≤ ∑' x, (unifiedStateDist ucfg) x *
          (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
           ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        have hqb : (x.trComp ucfg A b).QueryBound (ccaGame1Budget A.qRO A.qD) :=
          compileCcaGame1SkipChalFo_queryBound _ _ _ _ _ _ _ _
            (guardCtStarTrack_queryBound _ _ (A.queryBound _) [] false)
        have hnodup : (x.logPub ucfg).NodupKeys := by
          simp [UnifiedState.logPub, Game234Config.pubLog, List.NodupKeys, List.keys]
        have hnoColPk : ¬ (x.logPub ucfg).HasCollision .H_pk := by
          rintro ⟨x1, x2, r, hne, h1, h2⟩
          simp only [UnifiedState.logPub, Game234Config.pubLog, List.mem_cons, List.not_mem_nil,
            or_false] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hne ((eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h1).1).2).trans
              (eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h2).1).2).symm)
          · exact absurd (Sigma.mk.inj (Sigma.mk.inj h2).1).1 (by decide)
          · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
          · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
        have hcntPk : (x.logPub ucfg).count .H_pk = 1 := by
          simp [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count]
        have hcolPk := runRandom_collision_prob_le_of_init hqb .H_pk hnodup hnoColPk
        rw [hcntPk] at hcolPk
        simp only [ccaGame1Budget] at hcolPk
        rw [← add_assoc] at hcolPk
        have hzeroDiv : ∀ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∉ x.logPub ucfg := by
          intro t hm
          simp only [UnifiedState.logPub, Game234Config.pubLog, List.mem_cons, List.not_mem_nil,
            or_false] at hm
          rcases hm with h1 | h2
          · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
          · exact absurd (Sigma.mk.inj (Sigma.mk.inj h2).1).1 (by decide)
        have hdiv := runRandom_single_target_hit_prob_le hqb .H_div
          (x.rho ucfg.cfg.challengeIdx) hzeroDiv
        simp only [ccaGame1Budget] at hdiv
        have hunion :
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} ≤
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | y.2.HasCollision .H_pk} +
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} :=
          pmf_toOuterMeasure_union_le ((x.trComp ucfg A b).runRandom (x.logPub ucfg)) _ _
        exact mul_le_mul_right (hunion.trans (add_le_add hcolPk hdiv)) _
    _ = _ := pmf_tsum_mul_const _ _

/-- Average probability of `hit = true` under `reComp` on `pubLog`, bounded via Piece C
(`game1Dec_pubLog_to_game3_le`) and `MLWR.mKey_listOwCpa_prob_le` on
`unifiedGuardOwCpaAdversary`. -/
private theorem unified_prHitRe_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      ((A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (A.qD : ℝ≥0∞) * (ε_aead +
          ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
          ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)) +
      (mlwrAdvantage ucfg.cfg.pke.keyCfg M
          (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
        ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) := by
  let cfg := ucfg.cfg
  let alg := cfg.alg
  let mkView (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (kStar : T.AeadKey) : PublicView T M :=
    cfg.toPublicView (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
      (cfg.pke.encrypt (rho cfg.challengeIdx)
        (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar)
      (alg.aeadEncrypt kStar (cfg.challengePt b))
  let mkPubKeys (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (kStar : T.AeadKey) : Fin M → T.Div × T.Pk :=
    fun j => (cfg.diversifiers j, (mkView s rho mStar rStar kStar).pubKeys j)
  let mkLog (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (pkhStar : T.PkHash) (cthStar : T.CtHash) :=
    cfg.pubLog (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
      (cfg.pke.encrypt (rho cfg.challengeIdx)
        (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar) pkhStar cthStar
  let D_hit_re : PMF Bool :=
    cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform (Fin M → T.Seed)).bind fun rho =>
        (uniform T.Msg).bind fun mStar =>
          cfg.pke.encSecretDist.bind fun rStar =>
            (uniform T.AeadKey).bind fun kStar =>
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.Seed).bind fun unpubSeed =>
                    let v := mkView s rho mStar rStar kStar
                    ((compileCcaGame1 alg s (mkPubKeys s rho mStar rStar kStar) unpubSeed cfg.ivkC
                      v.challenge (detectDirectChalHit mStar (guardCtStar v.challenge (A.run v))
                        false)).runRandom (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst
  let D_hit_g3 : PMF Bool :=
    cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform (Fin M → T.Seed)).bind fun rho =>
        (uniform T.Msg).bind fun mStar =>
          cfg.pke.encSecretDist.bind fun rStar =>
            (uniform T.AeadKey).bind fun kStar =>
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  let v := mkView s rho mStar rStar kStar
                  let pk := mkPubKeys s rho mStar rStar kStar
                  ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
                    compileCcaGame2 alg pk pubPkh cfg.ivkC v.challenge
                      (detectDirectChalHit mStar (guardCtStar v.challenge (A.run v)) false) []).runRandom
                    (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst
  have hEqRe :
      (∑' x, (unifiedStateDist ucfg) x *
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) =
      D_hit_re true := by
    have hpt (x : UnifiedState T M) :
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} =
        (((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.2.2) true := by
      have hm := PMF.toOuterMeasure_map_apply
        (fun y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log => y.1.2.2)
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)) ({true} : Set Bool)
      have hset : (fun y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log => y.1.2.2) ⁻¹'
          ({true} : Set Bool) = {y | y.1.2.2 = true} := by ext y; simp
      rw [hset] at hm
      simpa using hm.symm
    simp_rw [hpt]
    change ((unifiedStateDist ucfg).bind fun x =>
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.2.2) true = D_hit_re true
    congr 1
    dsimp only [unifiedStateDist, D_hit_re, UnifiedState.reComp, UnifiedState.logPub,
      UnifiedState.view, UnifiedState.pubKeys, UnifiedState.inst, UnifiedState.ctRaw,
      mkView, mkPubKeys, mkLog]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun s => congrArg _ (funext fun rho =>
      congrArg _ (funext fun mStar => congrArg _ (funext fun rStar => ?_))))
    calc _ = ((uniform T.PkHash).bind fun pkhStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.CtHash).bind fun cthStar => _) :=
          congrArg _ (funext fun pkhStar => PMF.bind_comm (uniform T.CtHash) (uniform T.AeadKey) _)
      _ = ((uniform T.AeadKey).bind fun kStar =>
            (uniform T.PkHash).bind fun pkhStar =>
              (uniform T.CtHash).bind fun cthStar => _) :=
          PMF.bind_comm (uniform T.PkHash) (uniform T.AeadKey) _
      _ = _ := congrArg _ (funext fun kStar => congrArg _ (funext fun pkhStar =>
          congrArg _ (funext fun cthStar => congrArg _ (funext fun unpubSeed =>
            guardCtStarTrack_hit_map_eq alg s _ unpubSeed cfg.ivkC _ mStar _ [] false _))))
  let u12 : ℝ≥0∞ :=
    (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
    (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
    (A.qD : ℝ≥0∞) * (ε_aead +
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
      ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
  have hDistHit : pmfDist D_hit_re D_hit_g3 ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12 := by
    dsimp only [D_hit_re, D_hit_g3]
    refine (pmfDist_bind_le _ _ _ (fun _ =>
        (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12)
      fun s => ?_).trans (by simp only [pmf_tsum_mul_const]; exact le_rfl)
    refine (pmfDist_bind_split_le (uniform (Fin M → T.Seed)) _ _
      {rho | ¬ Function.Injective rho} (ε := (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12)
      fun rho hrho => ?_).trans
      (by
        have h1 := uniform_not_injective_le (M := M) (α := T.Seed)
        calc (uniform (Fin M → T.Seed)).toOuterMeasure {rho | ¬ Function.Injective rho} +
              ((M.choose 2 : ℕ) / Fintype.card T.PkHash + u12)
            ≤ (M.choose 2 : ℕ) / Fintype.card T.Seed +
              ((M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) := add_le_add h1 le_rfl
          _ = _ := by ac_rfl)
    have hinjRho : Function.Injective rho := not_not.mp hrho
    refine (pmfDist_bind_le _ _ _ (fun _ =>
        (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) fun mStar =>
      (pmfDist_bind_le _ _ _ (fun _ =>
        (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) fun rStar =>
        (pmfDist_bind_le _ _ _ (fun _ =>
          (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) fun kStar => ?_).trans
          (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
        (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
      (by simp only [pmf_tsum_mul_const]; exact le_rfl)
    have hinjPk : Function.Injective fun j => (mkPubKeys s rho mStar rStar kStar j).2 := by
      intro j₁ j₂ h
      dsimp only [mkPubKeys, mkView, Game234Config.toPublicView] at h
      rw [ucfg.encodePk_roundProd, ucfg.encodePk_roundProd] at h
      exact hinjRho (hderivePkInj s h)
    have hDFRs : ∀ (j : Fin M) (m : T.Msg),
        (uniform T.FoRand).toOuterMeasure
          {r | alg.pkeDecrypt s
            (alg.pkeEncrypt r (mkPubKeys s rho mStar rStar kStar j).2 m) ≠ m} ≤ δ_DFR := by
      intro j m
      dsimp only [mkPubKeys, mkView, Game234Config.toPublicView]
      rw [ucfg.encodePk_roundProd]
      exact hDFR s (rho j) m
    exact game1Dec_pubLog_to_game3_le alg s (mkPubKeys s rho mStar rStar kStar) hinjPk cfg.ivkC
      (mkView s rho mStar rStar kStar).challenge
      (cfg.encodePk (rho cfg.challengeIdx) (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s))
      hDFRs hSpread hAead
      (detectDirectChalHit_queryBound mStar (guardCtStar_queryBound _ (A.queryBound _)) false)
  have hG3HitOw : D_hit_g3 true ≤
      mlwrAdvantage cfg.pke.keyCfg M
        (mKeyKeysDistinguisher cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage cfg.pke.encMlwrConfig 1
        (mKeyCtDistinguisher cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
    have hleGame : D_hit_g3 true ≤
        (mKeyListOwCpaGame cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) true := by
      have hcommD : D_hit_g3 =
          cfg.pke.keyCfg.secretDist.bind fun s =>
            (uniform (Fin M → T.Seed)).bind fun rho =>
              (uniform T.Msg).bind fun mStar =>
                cfg.pke.encSecretDist.bind fun rStar =>
                  (uniform T.PkHash).bind fun pkhStar =>
                    (uniform T.CtHash).bind fun cthStar =>
                      (uniform T.AeadKey).bind fun kStar =>
                        let v := mkView s rho mStar rStar kStar
                        let pk := mkPubKeys s rho mStar rStar kStar
                        ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
                          compileCcaGame2 alg pk pubPkh cfg.ivkC v.challenge
                            (detectDirectChalHit mStar (guardCtStar v.challenge (A.run v)) false)
                              []).runRandom (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst := by
        dsimp only [D_hit_g3]
        refine congrArg _ (funext fun s => congrArg _ (funext fun rho =>
          congrArg _ (funext fun mStar => congrArg _ (funext fun rStar => ?_))))
        calc _ = ((uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.AeadKey).bind fun kStar =>
                    (uniform T.CtHash).bind fun cthStar => _) :=
              PMF.bind_comm (uniform T.AeadKey) (uniform T.PkHash) _
          _ = _ := congrArg _ (funext fun pkhStar =>
              PMF.bind_comm (uniform T.AeadKey) (uniform T.CtHash) _)
      rw [hcommD]
      dsimp only [mKeyListOwCpaGame, mlwrRealDist, unifiedGuardOwCpaAdversary]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.bind_apply]
      refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
      refine ENNReal.tsum_le_tsum fun rho => mul_le_mul_right ?_ _
      refine ENNReal.tsum_le_tsum fun mStar => mul_le_mul_right ?_ _
      refine ENNReal.tsum_le_tsum fun rStar => mul_le_mul_right ?_ _
      refine ENNReal.tsum_le_tsum fun pkhStar => mul_le_mul_right ?_ _
      refine ENNReal.tsum_le_tsum fun cthStar => mul_le_mul_right ?_ _
      refine ENNReal.tsum_le_tsum fun kStar => mul_le_mul_right ?_ _
      set v := mkView s rho mStar rStar kStar
      set pk := mkPubKeys s rho mStar rStar kStar
      set l0 := mkLog s rho mStar rStar pkhStar cthStar
      have hL :
          (((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
            compileCcaGame2 alg pk pubPkh cfg.ivkC v.challenge
              (detectDirectChalHit mStar (guardCtStar v.challenge (A.run v)) false) []).runRandom
            l0).map Prod.fst) true =
          ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
            compileCcaGame2 alg pk pubPkh cfg.ivkC v.challenge
              (detectDirectChalHit mStar (guardCtStar v.challenge (A.run v)) false) []).runRandom
            l0).toOuterMeasure {y | y.1 = true} := by
        have hm := PMF.toOuterMeasure_map_apply Prod.fst
          ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
            compileCcaGame2 alg pk pubPkh cfg.ivkC v.challenge
              (detectDirectChalHit mStar (guardCtStar v.challenge (A.run v)) false) []).runRandom l0)
          ({true} : Set Bool)
        have hset : (Prod.fst : Bool × (xiphosOracleSpec T).Log → Bool) ⁻¹' ({true} : Set Bool) =
            {y | y.1 = true} := by ext y; simp
        rw [hset] at hm
        simpa using hm
      have hR :
          ((((toGuardedGame2Adversary ucfg.cfg.alg A).run v).runRandom l0).map
            fun y => decide (mStar ∈ game23ExtractMessages y.2.keys)) true =
          (((toGuardedGame2Adversary ucfg.cfg.alg A).run v).runRandom l0).toOuterMeasure
            {y | mStar ∈ game23ExtractMessages y.2.keys} := by
        have hm := PMF.toOuterMeasure_map_apply
          (fun y : Bool × (xiphosOracleSpec T).Log => decide (mStar ∈ game23ExtractMessages y.2.keys))
          (((toGuardedGame2Adversary ucfg.cfg.alg A).run v).runRandom l0) ({true} : Set Bool)
        have hset : (fun y : Bool × (xiphosOracleSpec T).Log =>
            decide (mStar ∈ game23ExtractMessages y.2.keys)) ⁻¹' ({true} : Set Bool) =
            {y | mStar ∈ game23ExtractMessages y.2.keys} := by ext y; simp
        rw [hset] at hm
        simpa using hm
      have hGoalEq :
          (PMF.map (fun y => decide (mStar ∈ game23ExtractMessages y.2.keys))
            (((toGuardedGame2Adversary ucfg.cfg.alg A).run v).runRandom l0)) true =
          (PMF.map (fun L => decide (mStar ∈ L))
            (PMF.map (fun y => game23ExtractMessages y.2.keys)
              (((toGuardedGame2Adversary ucfg.cfg.alg A).run v).runRandom l0))) true := by
        simp [PMF.map_comp, Function.comp_def]
      rw [hL, ← hGoalEq, hR]
      dsimp only [toGuardedGame2Adversary, toGuardedUnifiedAdversary, toGame2Adversary, toGame2Comp,
        alg, cfg]
      rw [runRandom_bind (queryPubPkhFin M (fun j => (pk j).2)),
        runRandom_bind (queryPubPkhFin M (fun j => (pk j).2)),
        PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      exact ENNReal.tsum_le_tsum fun ⟨pubPkh, l1⟩ =>
        mul_le_mul_right (detectDirectChalHit_game2_le_extract ucfg.cfg.alg pk pubPkh ucfg.cfg.ivkC
          v.challenge mStar (guardCtStar v.challenge (A.run v)) [] l1) _
    exact hleGame.trans (by
      simpa only [unifiedGuardOwCpaAdversary] using
        mKey_listOwCpa_prob_le ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b))
  rw [hEqRe]
  have hle : D_hit_re true ≤ D_hit_g3 true + pmfDist D_hit_re D_hit_g3 :=
    tsub_le_iff_left.mp (le_max_left _ _)
  exact hle.trans (by
    calc D_hit_g3 true + pmfDist D_hit_re D_hit_g3
        ≤ _ + ((M.choose 2 : ℕ) / Fintype.card T.Seed +
            (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) := add_le_add hG3HitOw hDistHit
      _ = _ := by dsimp only [u12, cfg]; ac_rfl)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Average probability of hitting `Kmsg` under `trComp` on `pubLog`, via Piece B1, Piece B2,
and `H_ct` collision bound. -/
private theorem unified_prKmsgPub_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      2 * (∑' x, (unifiedStateDist ucfg) x *
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
      2 * (∑' x, (unifiedStateDist ucfg) x *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2}) +
      2 * ((A.qD : ℝ≥0∞) * γ) +
      ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash := by
  have hstep (x : UnifiedState T M) (hinjRho : Function.Injective x.rho) :
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ≤
        2 * ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
        2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
        2 * ((A.qD : ℝ≥0∞) * γ) +
        ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash := by
    let P := (x.trComp ucfg A b).runRandom (x.logPub ucfg)
    have hmemPk : ⟨⟨.H_pk, (x.pubKeys ucfg b ucfg.cfg.challengeIdx).2⟩, x.pkhStar⟩ ∈ x.logPub ucfg := by
      simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.pubKeys, UnifiedState.view,
        Game234Config.toPublicView, UnifiedState.inst]
    have hmemCt : ⟨⟨.H_ct, (x.view ucfg b).challenge.ctX⟩, x.cthStar⟩ ∈ x.logPub ucfg := by
      simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.view, Game234Config.toPublicView]
    have hclean : false = false →
        ⟨.H_FO, (x.mStar, x.pkhStar)⟩ ∉ (x.logPub ucfg).keys ∧
        ⟨.H_ss, (x.mStar, x.cthStar)⟩ ∉ (x.logPub ucfg).keys := by
      intro _; simp [UnifiedState.logPub, Game234Config.pubLog, List.keys]
    have hsub : {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
        ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ∩ P.support ⊆
        {y | y.1.2.2 = true} ∪ {y | y.2.HasCollision .H_ct} ∪
          {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} := by
      rintro ⟨⟨out, L, hit'⟩, log'⟩ ⟨⟨q, hq, hqm⟩, hsupp⟩
      have hhit : ⟨.H_FO, (x.mStar, x.pkhStar)⟩ ∈ log'.keys ∨
          ⟨.H_ss, (x.mStar, x.cthStar)⟩ ∈ log'.keys := by
        rcases hq with rfl | rfl
        · exact Or.inl hqm
        · exact Or.inr hqm
      have hcases := guardCtStarTrack_skipChalFo_chalMsgHit_cases ucfg.cfg.alg x.s x.rho hinjRho
        (x.pubKeys ucfg b) (x.pubKeys_snd_eq ucfg b) x.unpubSeed ucfg.cfg.ivkC
        (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar x.pkhStar x.cthStar
        (A.run (x.view ucfg b)) hmemPk hmemCt hclean hsupp hhit
      rcases hcases with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    have hsuppEq : P.toOuterMeasure {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} =
        P.toOuterMeasure ({y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ∩ P.support) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun y => ?_
      by_cases hy : y ∈ P.support
      · by_cases hS : y ∈ {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}
        · have hmem : y ∈ {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ∩ P.support := ⟨hS, hy⟩
          rw [Set.indicator_of_mem hS, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem (fun h => hS h.1)]
      · have hz : P y = 0 := by simpa [PMF.mem_support_iff] using hy
        simp [hz]
    have hsplit : P.toOuterMeasure {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ≤
        P.toOuterMeasure {y | y.1.2.2 = true} +
        P.toOuterMeasure {y | y.2.HasCollision .H_ct} +
        P.toOuterMeasure
          {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} := by
      rw [hsuppEq]
      exact (P.toOuterMeasure.mono hsub).trans
        ((pmf_toOuterMeasure_union_le P _ _).trans
          (add_le_add (pmf_toOuterMeasure_union_le P _ _) le_rfl))
    have hpkLook : (x.logPub ucfg).dlookup ⟨.H_pk, (x.pubKeys ucfg b ucfg.cfg.challengeIdx).2⟩ =
        some x.pkhStar := by
      simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.pubKeys, UnifiedState.view,
        Game234Config.toPublicView, UnifiedState.inst]
    have hfoNone : (x.logPub ucfg).dlookup ⟨.H_FO, (x.mStar, x.pkhStar)⟩ = none := by
      simp [UnifiedState.logPub, Game234Config.pubLog, List.dlookup]
    have hb2 := (skipChalFo_vs_game1_on_pubLog_le ucfg.cfg.alg x.s x.rho hinjRho
      (x.pubKeys ucfg b) (x.pubKeys_snd_eq ucfg b) x.unpubSeed ucfg.cfg.ivkC
      (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar x.pkhStar hSpread
      (A.queryBound (x.view ucfg b)) (E := {o | o.2.2 = true}) (acc := []) (hit := false)
      hpkLook hfoNone).1
    have hqb : (x.trComp ucfg A b).QueryBound (ccaGame1Budget A.qRO A.qD) :=
      compileCcaGame1SkipChalFo_queryBound _ _ _ _ _ _ _ _
        (guardCtStarTrack_queryBound _ _ (A.queryBound _) [] false)
    have hnodup : (x.logPub ucfg).NodupKeys := by
      simp [UnifiedState.logPub, Game234Config.pubLog, List.NodupKeys, List.keys]
    have hnoColCt : ¬ (x.logPub ucfg).HasCollision .H_ct := by
      rintro ⟨x1, x2, r, hne, h1, h2⟩
      simp only [UnifiedState.logPub, Game234Config.pubLog, List.mem_cons, List.not_mem_nil,
        or_false] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
      · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
      · exact absurd (Sigma.mk.inj (Sigma.mk.inj h2).1).1 (by decide)
      · exact hne ((eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h1).1).2).trans
          (eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h2).1).2).symm)
    have hcntCt : (x.logPub ucfg).count .H_ct = 1 := by
      simp [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count]
    have hcolCt := runRandom_collision_prob_le_of_init hqb .H_ct hnodup hnoColCt
    rw [hcntCt] at hcolCt
    simp only [ccaGame1Budget] at hcolCt
    rw [← add_assoc] at hcolCt
    have hb2' : P.toOuterMeasure {y | y.1.2.2 = true} ≤
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
        P.toOuterMeasure
          {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
        (A.qD : ℝ≥0∞) * (2 * γ) := hb2
    calc P.toOuterMeasure {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}
        ≤ _ := hsplit
      _ ≤ (((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
            ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
            P.toOuterMeasure
              {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
            (A.qD : ℝ≥0∞) * (2 * γ)) +
          ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash +
          P.toOuterMeasure
            {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} :=
          add_le_add (add_le_add hb2' hcolCt) le_rfl
      _ = _ := by ring
  calc ∑' x, (unifiedStateDist ucfg) x *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}
      ≤ ∑' x, ({x : UnifiedState T M | ¬ Function.Injective x.rho}.indicator (unifiedStateDist ucfg) x +
          (unifiedStateDist ucfg) x *
            (2 * ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
             2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
               {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
             2 * ((A.qD : ℝ≥0∞) * γ) +
             ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash)) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hrho : Function.Injective x.rho
        · rw [Set.indicator_of_notMem (show x ∉ {x : UnifiedState T M | ¬ Function.Injective x.rho}
              from not_not.mpr hrho), zero_add]
          exact mul_le_mul_right (hstep x hrho) _
        · rw [Set.indicator_of_mem (show x ∈ {x : UnifiedState T M | ¬ Function.Injective x.rho}
              from hrho)]
          exact ((mul_le_mul_right (unified_pmf_le_one _ _) _).trans (by rw [mul_one])).trans
            (le_add_right le_rfl)
    _ = (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} +
          (2 * (∑' x, (unifiedStateDist ucfg) x *
              ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
           2 * (∑' x, (unifiedStateDist ucfg) x *
              ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2}) +
           2 * ((A.qD : ℝ≥0∞) * γ) +
           ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) := by
        rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]
        congr 1
        simp_rw [mul_add, ENNReal.tsum_add, ← mul_assoc, mul_comm ((unifiedStateDist ucfg) _) 2,
          mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          (unifiedStateDist ucfg).tsum_coe, one_mul]
    _ ≤ _ := by
        calc (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} + _
            ≤ (M.choose 2 : ℕ) / Fintype.card T.Seed + _ :=
              add_le_add (unifiedStateDist_badRho_le ucfg) le_rfl
          _ = _ := by ac_rfl

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Combined Hops 1–3: moves `unifiedGame1Dist` (`game2Log`) to tracked `trComp` on `pubLog`. -/
private theorem unified_hop123_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    {δ_DFR ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame1Dist ucfg A b)
      ((unifiedStateDist ucfg).bind fun x =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) ≤
      δ_DFR +
      aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
      3 * (∑' x, (unifiedStateDist ucfg) x *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}) +
      7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
      (A.qD : ℝ≥0∞) * ε_aead := by
  let cfg := ucfg.cfg
  let alg := cfg.alg
  let μ := unifiedStateDist ucfg
  let G1_tr_g2 : PMF Bool :=
    μ.bind fun x => (uniform T.SharedSecret).bind fun ssStar =>
      ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1
  let G1_tr_g25 : PMF Bool :=
    μ.bind fun x => (uniform T.SharedSecret).bind fun ssStar =>
      ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1
  let G1_tr_pub : PMF Bool :=
    μ.bind fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1
  let prKmsg : ℝ≥0∞ :=
    ∑' x, μ x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
      {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}
  let prForge : ℝ≥0∞ :=
    ∑' x, μ x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
      {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1}
  let prAnyKdf : ℝ≥0∞ :=
    ∑' x, μ x * ∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}
  let Fother (ssStar : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
    {q | ∃ ec ep, (ec, ep) ≠ (cfg.challengeEcdhSS, cfg.epkStar) ∧ q = ⟨.H_KDF, (ec, ep, ssStar)⟩}
  have hagree2_25 (x : UnifiedState T M) (ssStar : T.SharedSecret) :
      ∀ q, q ∉ x.Kmsg → (x.log2 ucfg ssStar).dlookup q = (x.log25 ucfg ssStar).dlookup q := by
    intro q hq
    have h1 : q ≠ ⟨.H_FO, (x.mStar, x.pkhStar)⟩ := fun h => hq (Or.inl h)
    have h2 : q ≠ ⟨.H_ss, (x.mStar, x.cthStar)⟩ := fun h => hq (Or.inr h)
    simp [UnifiedState.log2, UnifiedState.log25, Game234Config.game2Log, List.dlookup,
      Ne.symm h1, Ne.symm h2]
  have hKmsgNot25 (x : UnifiedState T M) (ssStar : T.SharedSecret) :
      ∀ q ∈ x.Kmsg, q ∉ (x.log25 ucfg ssStar).keys := by
    intro q hq; rcases hq with rfl | rfl <;>
      simp [UnifiedState.log25, Game234Config.game25Log, Game234Config.pubLog, List.keys]
  have hagree25_pub (x : UnifiedState T M) (ssStar : T.SharedSecret) :
      ∀ q, q ∉ UnifiedState.Kkdf ucfg ssStar →
        (x.log25 ucfg ssStar).dlookup q = (x.logPub ucfg).dlookup q := by
    intro q hq
    have h1 : q ≠ ⟨.H_KDF, (ucfg.cfg.challengeEcdhSS, ucfg.cfg.epkStar, ssStar)⟩ := hq
    simp [UnifiedState.log25, UnifiedState.logPub, Game234Config.game25Log, List.dlookup, Ne.symm h1]
  have hKkdfNotPub (x : UnifiedState T M) (ssStar : T.SharedSecret) :
      ∀ q ∈ UnifiedState.Kkdf ucfg ssStar, q ∉ (x.logPub ucfg).keys := by
    intro q hq; rcases hq with rfl
    simp [UnifiedState.logPub, Game234Config.pubLog, List.keys]
  have hKmsg25_le (x : UnifiedState T M) (ssStar : T.SharedSecret) :
      ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ≤
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} := by
    have h := runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b)
      (UnifiedState.Kkdf ucfg ssStar) x.Kmsg
      (hagree25_pub x ssStar) (hKkdfNotPub x ssStar) (hKmsgNot25 x ssStar)
      (by intro q hq; rcases hq with rfl | rfl <;>
            simp [UnifiedState.logPub, Game234Config.pubLog, List.keys])
      (by intro q hq hk; rcases hq with rfl | rfl <;> cases hk)
    refine h.trans (add_le_add le_rfl (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono ?_))
    rintro y ⟨q, rfl, hqm⟩; exact ⟨cfg.challengeEcdhSS, cfg.epkStar, hqm⟩
  have hHop1 : pmfDist (unifiedGame1Dist ucfg A b) G1_tr_g2 ≤
      δ_DFR + prForge + 2 * prKmsg + 5 * prAnyKdf + (A.qD : ℝ≥0∞) * ε_aead := by
    have hG1Eq : unifiedGame1Dist ucfg A b =
        μ.bind fun x => (uniform T.SharedSecret).bind fun ssStar =>
          let v := x.view ucfg b
          ((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC v.challenge
            (A.run v)).runRandom (x.log2 ucfg ssStar)).map Prod.fst := by
      rw [unifiedGame1Dist_eq_game2Log]
      dsimp only [μ, unifiedStateDist, UnifiedState.log2, UnifiedState.view, UnifiedState.pubKeys,
        UnifiedState.inst, UnifiedState.ctRaw]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun s => congrArg _ (funext fun rho =>
        congrArg _ (funext fun mStar => congrArg _ (funext fun rStar =>
          congrArg _ (funext fun pkhStar => congrArg _ (funext fun cthStar => ?_))))))
      calc _ = ((uniform T.AeadKey).bind fun kStar =>
                (uniform T.SharedSecret).bind fun ssStar =>
                  (uniform T.Seed).bind fun unpubSeed => _) :=
            PMF.bind_comm (uniform T.SharedSecret) (uniform T.AeadKey) _
        _ = _ := congrArg _ (funext fun kStar =>
            PMF.bind_comm (uniform T.SharedSecret) (uniform T.Seed) _)
    rw [hG1Eq]
    let BadDfr : Set (UnifiedState T M) :=
      {x | alg.pkeDecrypt x.s
        (alg.pkeEncrypt x.rStar (alg.derivePk x.s (x.rho cfg.challengeIdx)) x.mStar) ≠ x.mStar}
    refine (pmfDist_bind_split_sum_le μ _ _ BadDfr
      (fun x =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1} +
        2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
        5 * (∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}) +
        (A.qD : ℝ≥0∞) * ε_aead)
      fun x hx => ?_).trans ?_
    · have hdec0 : alg.pkeDecrypt x.s
          (alg.pkeEncrypt x.rStar (alg.derivePk x.s (x.rho cfg.challengeIdx)) x.mStar) = x.mStar :=
        not_not.mp hx
      have hctS := x.ctX_eq ucfg b
      have hdec : alg.pkeDecrypt x.s (x.view ucfg b).challenge.ctX = x.mStar := by
        rw [hctS, x.pubKeys_snd_eq]; exact hdec0
      refine (pmfDist_bind_le (uniform T.SharedSecret) _ _
        (fun ssStar =>
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1} +
          2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
          5 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} +
          (A.qD : ℝ≥0∞) * ε_aead)
        fun ssStar => ?_).trans ?_
      · have hka : alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk = cfg.challengeEcdhSS := rfl
        have hpk2 : (x.log2 ucfg ssStar).dlookup ⟨.H_pk, (x.pubKeys ucfg b ucfg.cfg.challengeIdx).2⟩ =
            some x.pkhStar := by
          simp [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
            Game234Config.pubLog, UnifiedState.pubKeys, UnifiedState.view,
            Game234Config.toPublicView, UnifiedState.inst]
        have hfo2 : (x.log2 ucfg ssStar).dlookup ⟨.H_FO, (x.mStar, x.pkhStar)⟩ = some x.rStar := by
          simp [UnifiedState.log2, Game234Config.game2Log]
        have hct2 : (x.log2 ucfg ssStar).dlookup ⟨.H_ct, (x.view ucfg b).challenge.ctX⟩ =
            some x.cthStar := by
          simp [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
            Game234Config.pubLog, UnifiedState.view, Game234Config.toPublicView, List.dlookup]
        have hss2 : (x.log2 ucfg ssStar).dlookup ⟨.H_ss, (x.mStar, x.cthStar)⟩ = some ssStar := by
          simp [UnifiedState.log2, Game234Config.game2Log, List.dlookup]
        have hkdf2 : (x.log2 ucfg ssStar).dlookup
            ⟨.H_KDF, (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk,
              (x.view ucfg b).challenge.epk, ssStar)⟩ = some x.kStar := by
          simp [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
            UnifiedState.view, Game234Config.toPublicView, Game234Config.challengeEcdhSS,
            alg, cfg, List.dlookup]
        have hnoKdf2 : ¬ HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
            (x.view ucfg b).challenge.epk ssStar (x.log2 ucfg ssStar) := by
          rintro ⟨ec, ep, hne, hmem⟩
          simp only [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
            Game234Config.pubLog, List.keys, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | h2 | h3 | h4 | h5
          · cases h1
          · cases h2
          · have hEq := eq_of_heq (Sigma.mk.inj h3).2
            apply hne
            exact Prod.ext ((Prod.mk.inj hEq).1.trans hka.symm)
              (Prod.mk.inj (Prod.mk.inj hEq).2).1
          · cases h4
          · cases h5
        have hA := guardCtStar_game1_fixed_le alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
          (x.view ucfg b).challenge cfg.challengeIdx x.mStar x.pkhStar x.rStar x.cthStar ssStar
          x.kStar hAead hdec hctS (A.queryBound (x.view ucfg b)) (E := ({true} : Set Bool))
          (acc := []) (hit := false) hpk2 hfo2 hct2 hss2 hkdf2 hnoKdf2
        have hdistA : pmfDist
            (((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
              (x.view ucfg b).challenge (A.run (x.view ucfg b))).runRandom
              (x.log2 ucfg ssStar)).map Prod.fst)
            (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1) ≤
            ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
              {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} +
            ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
              {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
                (x.view ucfg b).challenge.epk ssStar y.2} +
            (A.qD : ℝ≥0∞) * ε_aead := by
          have hp1 := pmf_toOuterMeasure_eq_map_true
            ((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
              (x.view ucfg b).challenge (A.run (x.view ucfg b))).runRandom (x.log2 ucfg ssStar))
            Prod.fst
          have hp2 := pmf_toOuterMeasure_eq_map_true
            ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)) (fun y => y.1.1)
          have h1 := hA.1; have h2 := hA.2
          dsimp only [UnifiedState.trComp, alg, cfg] at hp2 ⊢
          have h1' : (((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
                (x.view ucfg b).challenge (A.run (x.view ucfg b))).runRandom
                (x.log2 ucfg ssStar)).map Prod.fst) true ≤
              (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1) true +
              (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
                  {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} +
                ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
                  {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
                    (x.view ucfg b).challenge.epk ssStar y.2} +
                (A.qD : ℝ≥0∞) * ε_aead) := by
            dsimp only [UnifiedState.trComp, alg, cfg]
            rw [← hp1, ← hp2]
            simpa only [Set.mem_singleton_iff, add_assoc] using h1
          have h2' : (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1) true ≤
              (((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
                (x.view ucfg b).challenge (A.run (x.view ucfg b))).runRandom
                (x.log2 ucfg ssStar)).map Prod.fst) true +
              (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
                  {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} +
                ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
                  {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
                    (x.view ucfg b).challenge.epk ssStar y.2} +
                (A.qD : ℝ≥0∞) * ε_aead) := by
            dsimp only [UnifiedState.trComp, alg, cfg]
            rw [← hp1, ← hp2]
            simpa only [Set.mem_singleton_iff, add_assoc] using h2
          exact max_le (tsub_le_iff_left.mpr h1') (tsub_le_iff_left.mpr h2')
        have hKkdfSub :
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ q ∈ UnifiedState.Kkdf ucfg ssStar, q ∈ y.2.keys} ≤
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} :=
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono fun y ⟨q, hq, hm⟩ => by
            rcases hq with rfl; exact ⟨cfg.challengeEcdhSS, cfg.epkStar, hm⟩
        have hF_g2_25 := (runRandom_identical_until_bad_le (A := x.trComp ucfg A b)
          (hagree2_25 x ssStar)
          {o | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt o.2.1}).1
        have hF_25_pub := (runRandom_identical_until_bad_le (A := x.trComp ucfg A b)
          (hagree25_pub x ssStar)
          {o | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt o.2.1}).1
        have hF_le :
            ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
              {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} ≤
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1} +
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
            2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} := by
          calc _ ≤ _ + _ := hF_g2_25
            _ ≤ (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1} +
                  ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}) +
                (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
                  ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}) :=
                add_le_add (hF_25_pub.trans (add_le_add le_rfl hKkdfSub)) (hKmsg25_le x ssStar)
            _ = _ := by ring
        have hFotherNot2 : ∀ q ∈ Fother ssStar, q ∉ (x.log2 ucfg ssStar).keys := by
          rintro q ⟨ec, ep, hne, rfl⟩ hmem
          exact hnoKdf2 ⟨ec, ep, by rwa [hka], hmem⟩
        have hFotherNot25 : ∀ q ∈ Fother ssStar, q ∉ (x.log25 ucfg ssStar).keys := by
          rintro q ⟨ec, ep, hne, rfl⟩ hmem
          exact hFotherNot2 ⟨.H_KDF, (ec, ep, ssStar)⟩ ⟨ec, ep, hne, rfl⟩
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
        have hFotherNotPub : ∀ q ∈ Fother ssStar, q ∉ (x.logPub ucfg).keys := by
          rintro q ⟨ec, ep, hne, rfl⟩ hmem
          exact hFotherNot25 ⟨.H_KDF, (ec, ep, ssStar)⟩ ⟨ec, ep, hne, rfl⟩
            (List.mem_cons_of_mem _ hmem)
        have hK_g2_25 := runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b)
          x.Kmsg (Fother ssStar) (hagree2_25 x ssStar) (hKmsgNot25 x ssStar)
          hFotherNot2 hFotherNot25 (by rintro q ⟨ec, ep, _, rfl⟩ (h | h) <;> cases h)
        have hK_25_pub := runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b)
          (UnifiedState.Kkdf ucfg ssStar) (Fother ssStar) (hagree25_pub x ssStar)
          (hKkdfNotPub x ssStar) hFotherNot25 hFotherNotPub
          (by rintro q ⟨ec, ep, hne, rfl⟩ hk
              have hEq := eq_of_heq (Sigma.mk.inj hk).2
              exact hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1))
        have hFotherSub :
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ q ∈ Fother ssStar, q ∈ y.2.keys} ≤
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} :=
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono
            (by rintro y ⟨q, ⟨ec, ep, _, rfl⟩, hm⟩; exact ⟨ec, ep, hm⟩)
        have hK_le :
            ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).toOuterMeasure
              {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
                (x.view ucfg b).challenge.epk ssStar y.2} ≤
            ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
            3 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
              {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} := by
          have hset : {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
              HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
                (x.view ucfg b).challenge.epk ssStar y.2} =
              {y | ∃ q ∈ Fother ssStar, q ∈ y.2.keys} := by
            ext y; constructor
            · rintro ⟨ec, ep, hne, hm⟩
              exact ⟨⟨.H_KDF, (ec, ep, ssStar)⟩, ⟨ec, ep, by rwa [← hka], rfl⟩, hm⟩
            · rintro ⟨q, ⟨ec, ep, hne, rfl⟩, hm⟩
              exact ⟨ec, ep, by rwa [hka], hm⟩
          rw [hset]
          calc _ ≤ _ + _ := hK_g2_25
            _ ≤ (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} +
                  ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}) +
                (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
                  ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
                    {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}) :=
                add_le_add (hK_25_pub.trans (add_le_add hFotherSub hKkdfSub)) (hKmsg25_le x ssStar)
            _ = _ := by ring
        calc pmfDist _ _ ≤ _ := hdistA
          _ ≤ (_ + _ + 2 * _) + (_ + 3 * _) + (A.qD : ℝ≥0∞) * ε_aead :=
              add_le_add (add_le_add hF_le hK_le) le_rfl
          _ = _ := by ring
      · simp_rw [mul_add, ENNReal.tsum_add, ← mul_assoc, mul_comm ((uniform T.SharedSecret) _) 5,
          mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          (uniform T.SharedSecret).tsum_coe, one_mul]
        exact le_rfl
    · simp_rw [mul_add, ENNReal.tsum_add, ← mul_assoc, mul_comm (μ _) 2, mul_comm (μ _) 5,
        mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      calc μ.toOuterMeasure BadDfr + (prForge + 2 * prKmsg + 5 * prAnyKdf + (A.qD : ℝ≥0∞) * ε_aead)
          ≤ δ_DFR + (prForge + 2 * prKmsg + 5 * prAnyKdf + (A.qD : ℝ≥0∞) * ε_aead) :=
            add_le_add (unifiedStateDist_badDfr_le ucfg hDFR) le_rfl
        _ = _ := by ac_rfl
  have hHop2 : pmfDist G1_tr_g2 G1_tr_g25 ≤ prKmsg + prAnyKdf := by
    refine (pmfDist_bind_le μ _ _
      (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
        ∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys})
      fun x => ?_).trans (by simp_rw [mul_add, ENNReal.tsum_add]; exact le_rfl)
    refine (pmfDist_bind_le (uniform T.SharedSecret) _ _
      (fun ssStar =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys})
      fun ssStar => ?_).trans
      (by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
            (uniform T.SharedSecret).tsum_coe, one_mul]; exact le_rfl)
    have h := runRandom_identical_until_bad_le (A := x.trComp ucfg A b)
      (hagree2_25 x ssStar) {o | o.1 = true}
    have hdist : pmfDist (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1)
        (((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1) ≤
        ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} := by
      have hp1 := pmf_toOuterMeasure_eq_map_true
        ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)) (fun y => y.1.1)
      have hp2 := pmf_toOuterMeasure_eq_map_true
        ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)) (fun y => y.1.1)
      have h1 : (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1) true ≤
          (((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1) true +
          ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).toOuterMeasure
            {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} := by
        rw [← hp1, ← hp2]; exact h.1
      have h2 : (((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1) true ≤
          (((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1) true +
          ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).toOuterMeasure
            {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} := by
        rw [← hp1, ← hp2]; exact h.2
      exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)
    exact hdist.trans (hKmsg25_le x ssStar)
  have hHop3 : pmfDist G1_tr_g25 G1_tr_pub ≤ prAnyKdf := by
    have hEqPub : G1_tr_pub =
        μ.bind fun x => (uniform T.SharedSecret).bind fun _ =>
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1 :=
      congrArg (μ.bind ·) (funext fun x => (PMF.bind_const _ _).symm)
    rw [hEqPub]
    refine (pmfDist_bind_le μ _ _
      (fun x => ∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys})
      fun x => ?_).trans le_rfl
    refine pmfDist_bind_le (uniform T.SharedSecret) _ _
      (fun ssStar => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys})
      fun ssStar => ?_
    have h := runRandom_identical_until_bad_le (A := x.trComp ucfg A b)
      (hagree25_pub x ssStar) {o | o.1 = true}
    have hdist : pmfDist (((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1)
        (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) ≤
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ UnifiedState.Kkdf ucfg ssStar, q ∈ y.2.keys} := by
      have hp1 := pmf_toOuterMeasure_eq_map_true
        ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)) (fun y => y.1.1)
      have hp2 := pmf_toOuterMeasure_eq_map_true
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)) (fun y => y.1.1)
      have h1 : (((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1) true ≤
          (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) true +
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ UnifiedState.Kkdf ucfg ssStar, q ∈ y.2.keys} := by
        rw [← hp1, ← hp2]; exact h.1
      have h2 : (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) true ≤
          (((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1) true +
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ UnifiedState.Kkdf ucfg ssStar, q ∈ y.2.keys} := by
        rw [← hp1, ← hp2]; exact h.2
      exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)
    exact hdist.trans (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono
      fun y ⟨q, hq, hm⟩ => by rcases hq with rfl; exact ⟨cfg.challengeEcdhSS, cfg.epkStar, hm⟩)
  calc pmfDist (unifiedGame1Dist ucfg A b) G1_tr_pub
      ≤ pmfDist (unifiedGame1Dist ucfg A b) G1_tr_g2 + pmfDist G1_tr_g2 G1_tr_pub :=
        pmfDist_triangle _ _ _
    _ ≤ pmfDist (unifiedGame1Dist ucfg A b) G1_tr_g2 +
        (pmfDist G1_tr_g2 G1_tr_g25 + pmfDist G1_tr_g25 G1_tr_pub) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ ≤ (δ_DFR + prForge + 2 * prKmsg + 5 * prAnyKdf + (A.qD : ℝ≥0∞) * ε_aead) +
        ((prKmsg + prAnyKdf) + prAnyKdf) :=
        add_le_add hHop1 (add_le_add hHop2 hHop3)
    _ = δ_DFR + prForge + 3 * prKmsg + 7 * prAnyKdf + (A.qD : ℝ≥0∞) * ε_aead := by ring
    _ ≤ _ := by
        have hf : prForge =
            aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) :=
          unified_prForgePub_eq ucfg A b
        have hk : prAnyKdf ≤
            ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret :=
          unified_prAnyKdfPub_le ucfg A b
        rw [hf]; gcongr

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Hop 4: switches `trComp` (`compileCcaGame1SkipChalFo`) to `reComp` (`compileCcaGame1`) on
`pubLog` via Piece B2 (`skipChalFo_vs_game1_on_pubLog_le`). -/
private theorem unified_hop4_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist
      ((unifiedStateDist ucfg).bind fun x =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1)
      ((unifiedStateDist ucfg).bind fun x =>
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      (∑' x, (unifiedStateDist ucfg) x *
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
      (∑' x, (unifiedStateDist ucfg) x *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2}) +
      2 * ((A.qD : ℝ≥0∞) * γ) := by
  refine (pmfDist_bind_split_sum_le (unifiedStateDist ucfg) _ _
    {x | ¬ Function.Injective x.rho}
    (fun x =>
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
      2 * ((A.qD : ℝ≥0∞) * γ))
    fun x hx => ?_).trans ?_
  · have hinjRho : Function.Injective x.rho := not_not.mp hx
    have hpkLook : (x.logPub ucfg).dlookup ⟨.H_pk, (x.pubKeys ucfg b ucfg.cfg.challengeIdx).2⟩ =
        some x.pkhStar := by
      simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.pubKeys, UnifiedState.view,
        Game234Config.toPublicView, UnifiedState.inst]
    have hfoNone : (x.logPub ucfg).dlookup ⟨.H_FO, (x.mStar, x.pkhStar)⟩ = none := by
      simp [UnifiedState.logPub, Game234Config.pubLog, List.dlookup]
    have hb2 := skipChalFo_vs_game1_on_pubLog_le ucfg.cfg.alg x.s x.rho hinjRho
      (x.pubKeys ucfg b) (x.pubKeys_snd_eq ucfg b) x.unpubSeed ucfg.cfg.ivkC
      (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar x.pkhStar hSpread
      (A.queryBound (x.view ucfg b)) (E := {o | o.1 = true}) (acc := []) (hit := false)
      hpkLook hfoNone
    have hp1 := pmf_toOuterMeasure_eq_map_true
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)) (fun y => y.1.1)
    have hp2 := pmf_toOuterMeasure_eq_map_true
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)) (fun y => y.1.1)
    have hmul : (A.qD : ℝ≥0∞) * (2 * γ) = 2 * ((A.qD : ℝ≥0∞) * γ) := by ring
    have h1 : (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) true ≤
        (((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) true +
        (((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
          2 * ((A.qD : ℝ≥0∞) * γ)) := by
      rw [← hp1, ← hp2]
      dsimp only [UnifiedState.trComp, UnifiedState.reComp]
      simpa only [Set.mem_ofPred_eq, hmul, add_assoc] using hb2.1
    have h2 : (((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) true ≤
        (((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) true +
        (((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
          2 * ((A.qD : ℝ≥0∞) * γ)) := by
      rw [← hp1, ← hp2]
      dsimp only [UnifiedState.trComp, UnifiedState.reComp]
      simpa only [Set.mem_ofPred_eq, hmul, add_assoc] using hb2.2
    exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)
  · simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
      (unifiedStateDist ucfg).tsum_coe, one_mul]
    calc (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} + _
        ≤ (M.choose 2 : ℕ) / Fintype.card T.Seed + _ :=
          add_le_add (unifiedStateDist_badRho_le ucfg) le_rfl
      _ = _ := by ac_rfl

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Hop 5: switches `reComp` on `pubLog` to guarded Game 3 (`toGuardedGame2Adversary`) via
Piece C (`game1Dec_pubLog_to_game3_le` / `Game12.u12_zero_s_leakage_prob_le`). -/
private theorem unified_hop5_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist
      ((unifiedStateDist ucfg).bind fun x =>
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1)
      (game3Dist ucfg.cfg (toGuardedGame2Adversary ucfg.cfg.alg A) b) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      ((A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (A.qD : ℝ≥0∞) * (ε_aead +
          ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
          ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)) := by
  let cfg := ucfg.cfg
  let alg := cfg.alg
  let mkView (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (kStar : T.AeadKey) : PublicView T M :=
    cfg.toPublicView (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
      (cfg.pke.encrypt (rho cfg.challengeIdx)
        (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar)
      (alg.aeadEncrypt kStar (cfg.challengePt b))
  let mkPubKeys (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (kStar : T.AeadKey) : Fin M → T.Div × T.Pk :=
    fun j => (cfg.diversifiers j, (mkView s rho mStar rStar kStar).pubKeys j)
  let mkLog (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (pkhStar : T.PkHash) (cthStar : T.CtHash) :=
    cfg.pubLog (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
      (cfg.pke.encrypt (rho cfg.challengeIdx)
        (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar) pkhStar cthStar
  have hEqRe :
      ((unifiedStateDist ucfg).bind fun x =>
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) =
      cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.Seed).bind fun unpubSeed =>
                      let v := mkView s rho mStar rStar kStar
                      ((compileCcaGame1 alg s (mkPubKeys s rho mStar rStar kStar) unpubSeed cfg.ivkC
                        v.challenge (guardCtStar v.challenge (A.run v))).runRandom
                        (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst := by
    dsimp only [unifiedStateDist, UnifiedState.reComp, UnifiedState.logPub, UnifiedState.view,
      UnifiedState.pubKeys, UnifiedState.inst, UnifiedState.ctRaw, mkView, mkPubKeys, mkLog]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun s => congrArg _ (funext fun rho =>
      congrArg _ (funext fun mStar => congrArg _ (funext fun rStar => ?_))))
    calc _ = ((uniform T.PkHash).bind fun pkhStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.CtHash).bind fun cthStar => _) :=
          congrArg _ (funext fun pkhStar => PMF.bind_comm (uniform T.CtHash) (uniform T.AeadKey) _)
      _ = ((uniform T.AeadKey).bind fun kStar =>
            (uniform T.PkHash).bind fun pkhStar =>
              (uniform T.CtHash).bind fun cthStar => _) :=
          PMF.bind_comm (uniform T.PkHash) (uniform T.AeadKey) _
      _ = _ := congrArg _ (funext fun kStar => congrArg _ (funext fun pkhStar =>
          congrArg _ (funext fun cthStar => congrArg _ (funext fun unpubSeed =>
            guardCtStarTrack_fst_map_eq alg s _ unpubSeed cfg.ivkC _ mStar _ [] false _))))
  have hEqG3g :
      game3Dist cfg (toGuardedGame2Adversary alg A) b =
      cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    let v := mkView s rho mStar rStar kStar
                    let pk := mkPubKeys s rho mStar rStar kStar
                    ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
                      compileCcaGame2 alg pk pubPkh cfg.ivkC v.challenge
                        (guardCtStar v.challenge (A.run v)) []).runRandom
                      (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst := by
    dsimp only [game3Dist, mlwrRealDist, toGuardedGame2Adversary, toGuardedUnifiedAdversary,
      toGame2Adversary, toGame2Comp, mkView, mkPubKeys, mkLog]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun s => congrArg _ (funext fun rho =>
      congrArg _ (funext fun mStar => congrArg _ (funext fun rStar => ?_))))
    calc _ = ((uniform T.PkHash).bind fun pkhStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.CtHash).bind fun cthStar => _) :=
          congrArg _ (funext fun pkhStar => PMF.bind_comm (uniform T.CtHash) (uniform T.AeadKey) _)
      _ = _ := PMF.bind_comm (uniform T.PkHash) (uniform T.AeadKey) _
  let u12 : ℝ≥0∞ :=
    (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
    (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
    (A.qD : ℝ≥0∞) * (ε_aead +
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
      ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
  rw [hEqRe, hEqG3g]
  refine (pmfDist_bind_le _ _ _ (fun _ =>
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12)
    fun s => ?_).trans (by simp only [pmf_tsum_mul_const]; exact le_rfl)
  refine (pmfDist_bind_split_le (uniform (Fin M → T.Seed)) _ _
    {rho | ¬ Function.Injective rho} (ε := (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12)
    fun rho hrho => ?_).trans
    (by
      have h1 := uniform_not_injective_le (M := M) (α := T.Seed)
      calc (uniform (Fin M → T.Seed)).toOuterMeasure {rho | ¬ Function.Injective rho} +
            ((M.choose 2 : ℕ) / Fintype.card T.PkHash + u12)
          ≤ (M.choose 2 : ℕ) / Fintype.card T.Seed +
            ((M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) := add_le_add h1 le_rfl
        _ = _ := by ac_rfl)
  have hinjRho : Function.Injective rho := not_not.mp hrho
  refine (pmfDist_bind_le _ _ _ (fun _ =>
      (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) fun mStar =>
    (pmfDist_bind_le _ _ _ (fun _ =>
      (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) fun rStar =>
      (pmfDist_bind_le _ _ _ (fun _ =>
        (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) fun kStar => ?_).trans
        (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
      (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
    (by simp only [pmf_tsum_mul_const]; exact le_rfl)
  have hinjPk : Function.Injective fun j => (mkPubKeys s rho mStar rStar kStar j).2 := by
    intro j₁ j₂ h
    dsimp only [mkPubKeys, mkView, Game234Config.toPublicView] at h
    rw [ucfg.encodePk_roundProd, ucfg.encodePk_roundProd] at h
    exact hinjRho (hderivePkInj s h)
  have hDFRs : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s
          (alg.pkeEncrypt r (mkPubKeys s rho mStar rStar kStar j).2 m) ≠ m} ≤ δ_DFR := by
    intro j m
    dsimp only [mkPubKeys, mkView, Game234Config.toPublicView]
    rw [ucfg.encodePk_roundProd]
    exact hDFR s (rho j) m
  exact game1Dec_pubLog_to_game3_le alg s (mkPubKeys s rho mStar rStar kStar) hinjPk cfg.ivkC
    (mkView s rho mStar rStar kStar).challenge
    (cfg.encodePk (rho cfg.challengeIdx) (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s))
    hDFRs hSpread hAead (guardCtStar_queryBound _ (A.queryBound _))

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Hop 6: removes the `dq.ctX = ct*` guard under Game 3 via Piece D
(`game3_guarded_to_unguarded_fixed_le`). -/
private theorem unified_hop6_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (game3Dist ucfg.cfg (toGuardedGame2Adversary ucfg.cfg.alg A) b)
      (unifiedGame3Dist ucfg A b) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      (A.qRO .H_FO : ℝ≥0∞) * γ := by
  let cfg := ucfg.cfg
  let alg := cfg.alg
  let mkView (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (kStar : T.AeadKey) : PublicView T M :=
    cfg.toPublicView (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
      (cfg.pke.encrypt (rho cfg.challengeIdx)
        (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar)
      (alg.aeadEncrypt kStar (cfg.challengePt b))
  let mkPubKeys (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (kStar : T.AeadKey) : Fin M → T.Div × T.Pk :=
    fun j => (cfg.diversifiers j, (mkView s rho mStar rStar kStar).pubKeys j)
  let mkLog (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
      (pkhStar : T.PkHash) (cthStar : T.CtHash) :=
    cfg.pubLog (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
      (cfg.pke.encrypt (rho cfg.challengeIdx)
        (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar) pkhStar cthStar
  have hSwap (B : Game2Adversary T M) :
      game3Dist cfg B b =
      cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    ((B.run (mkView s rho mStar rStar kStar)).runRandom
                      (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst := by
    dsimp only [game3Dist, mlwrRealDist, mkView, mkLog]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun s => congrArg _ (funext fun rho =>
      congrArg _ (funext fun mStar => congrArg _ (funext fun rStar => ?_))))
    calc _ = ((uniform T.PkHash).bind fun pkhStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.CtHash).bind fun cthStar => _) :=
          congrArg _ (funext fun pkhStar => PMF.bind_comm (uniform T.CtHash) (uniform T.AeadKey) _)
      _ = _ := PMF.bind_comm (uniform T.PkHash) (uniform T.AeadKey) _
  change pmfDist (game3Dist cfg (toGuardedGame2Adversary alg A) b)
    (game3Dist cfg (toGame2Adversary alg A) b) ≤ _
  rw [hSwap, hSwap]
  refine (pmfDist_bind_le _ _ _ (fun _ =>
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      (M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ) fun s => ?_).trans
    (by simp only [pmf_tsum_mul_const]; exact le_rfl)
  refine (pmfDist_bind_split_le (uniform (Fin M → T.Seed)) _ _
    {rho | ¬ Function.Injective rho}
    (ε := (M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ)
    fun rho hrho => ?_).trans
    (by
      have h1 := uniform_not_injective_le (M := M) (α := T.Seed)
      calc (uniform (Fin M → T.Seed)).toOuterMeasure {rho | ¬ Function.Injective rho} +
            ((M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ)
          ≤ (M.choose 2 : ℕ) / Fintype.card T.Seed +
            ((M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ) :=
            add_le_add h1 le_rfl
        _ = _ := by ac_rfl)
  have hinjRho : Function.Injective rho := not_not.mp hrho
  refine (pmfDist_bind_le _ _ _ (fun _ =>
      (M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ) fun mStar =>
    (pmfDist_bind_le _ _ _ (fun _ =>
      (M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ) fun rStar =>
      (pmfDist_bind_le _ _ _ (fun _ =>
        (M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ) fun kStar => ?_).trans
        (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
      (by simp only [pmf_tsum_mul_const]; exact le_rfl)).trans
    (by simp only [pmf_tsum_mul_const]; exact le_rfl)
  have hinjPk : Function.Injective fun j => (mkPubKeys s rho mStar rStar kStar j).2 := by
    intro j₁ j₂ h
    dsimp only [mkPubKeys, mkView, Game234Config.toPublicView] at h
    rw [ucfg.encodePk_roundProd, ucfg.encodePk_roundProd] at h
    exact hinjRho (hderivePkInj s h)
  dsimp only [mkLog, Game234Config.pubLog, toGuardedGame2Adversary, toGuardedUnifiedAdversary,
    toGame2Adversary, toGame2Comp]
  rw [pubLog_runRandom_fst_eq_nil
    (cfg.encodePk (rho cfg.challengeIdx) (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s))
    (cfg.encodeCt (cfg.pke.encrypt (rho cfg.challengeIdx)
      (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar)),
    pubLog_runRandom_fst_eq_nil
    (cfg.encodePk (rho cfg.challengeIdx) (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s))
    (cfg.encodeCt (cfg.pke.encrypt (rho cfg.challengeIdx)
      (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar))]
  rw [queryPubPkhFin_runRandom_bind_eq M (fun j => (mkPubKeys s rho mStar rStar kStar j).2)
      hinjPk [] (fun _ => rfl),
    queryPubPkhFin_runRandom_bind_eq M (fun j => (mkPubKeys s rho mStar rStar kStar j).2)
      hinjPk [] (fun _ => rfl)]
  refine (pmfDist_bind_split_le (uniform (Fin M → T.PkHash)) _ _
    {pubPkh | ¬ Function.Injective pubPkh} (ε := (A.qRO .H_FO : ℝ≥0∞) * γ)
    fun pubPkh hpubPkh => ?_).trans
    (add_le_add (uniform_not_injective_le (M := M) (α := T.PkHash)) le_rfl)
  have hinjPkh : Function.Injective pubPkh := not_not.mp hpubPkh
  have hsync0 : FoLogSynced [] (pkLog (fun j => (mkPubKeys s rho mStar rStar kStar j).2) pubPkh ++ []) := by
    refine ⟨(fun _ _ _ hm => by cases hm), fun m' pkh' r' hl => ?_⟩
    rw [List.append_nil, pkLog_dlookup_none _ _ _ (fun _ h => by cases h)] at hl
    cases hl
  exact game3_guarded_to_unguarded_fixed_le alg (mkPubKeys s rho mStar rStar kStar) pubPkh hinjPkh
    cfg.ivkC (mkView s rho mStar rStar kStar).challenge hSpread
    (A.queryBound (mkView s rho mStar rStar kStar)) hsync0 (fun _ _ _ hm => by cases hm)

/-- **Unified Game 1 → Game 3 hop (`unified_game13_hop_prob_le`).** Directly connects
`unifiedGame1Dist ucfg A b` (real secret-key `O_Dec^{U12}` on `game2Log`) to
`unifiedGame3Dist ucfg A b` (secret-free `compileCcaGame2` on `pubLog`) for the **same single**
`UnifiedCcaAdversary A`, composing Pieces A, B1, B2, C (`Game12.u12_zero_s_leakage_prob_le`), and
D (`game3_guarded_to_unguarded_fixed_le`) with `MLWR.mKey_listOwCpa_prob_le` and
`aeadIntCtxtAdvantage`. -/
theorem unified_game13_hop_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    let owCpa : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.pke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
    pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b) ≤
      δ_DFR +
      aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
      (A.qD : ℝ≥0∞) * ε_aead +
      8 * u12 +
      7 * owCpa +
      7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
      7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
        ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
      3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
      8 * ((A.qD : ℝ≥0∞) * γ) +
      (A.qRO .H_FO : ℝ≥0∞) * γ +
      13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
      9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by
  intro u12 owCpa
  let G1_tr_pub : PMF Bool :=
    (unifiedStateDist ucfg).bind fun x =>
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1
  let G1_re_pub : PMF Bool :=
    (unifiedStateDist ucfg).bind fun x =>
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1
  let G3_g : PMF Bool := game3Dist ucfg.cfg (toGuardedGame2Adversary ucfg.cfg.alg A) b
  let prHitRe : ℝ≥0∞ :=
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}
  let prBadLog : ℝ≥0∞ :=
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2}
  let prKmsg : ℝ≥0∞ :=
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}
  have h123 := unified_hop123_le ucfg hDFR hAead A b
  have h4 := unified_hop4_le ucfg hSpread A b
  have h5 := unified_hop5_le ucfg hderivePkInj hDFR hSpread hAead A b
  have h6 := unified_hop6_le ucfg hderivePkInj hSpread A b
  have hKmsg := unified_prKmsgPub_le ucfg hSpread A b
  have hHitRe := unified_prHitRe_le ucfg hderivePkInj hDFR hSpread hAead A b
  have hBadLog := unified_prBadLogPub_le ucfg A b
  calc pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b)
      ≤ pmfDist (unifiedGame1Dist ucfg A b) G1_tr_pub +
        pmfDist G1_tr_pub (unifiedGame3Dist ucfg A b) := pmfDist_triangle _ _ _
    _ ≤ pmfDist (unifiedGame1Dist ucfg A b) G1_tr_pub +
        (pmfDist G1_tr_pub G1_re_pub + pmfDist G1_re_pub (unifiedGame3Dist ucfg A b)) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ ≤ pmfDist (unifiedGame1Dist ucfg A b) G1_tr_pub +
        (pmfDist G1_tr_pub G1_re_pub +
          (pmfDist G1_re_pub G3_g + pmfDist G3_g (unifiedGame3Dist ucfg A b))) :=
        add_le_add le_rfl (add_le_add le_rfl (pmfDist_triangle _ _ _))
    _ ≤ (δ_DFR +
          aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
          3 * prKmsg +
          7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
          (A.qD : ℝ≥0∞) * ε_aead) +
        (((M.choose 2 : ℕ) / Fintype.card T.Seed + prHitRe + prBadLog + 2 * ((A.qD : ℝ≥0∞) * γ)) +
          (((M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12) +
            ((M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash +
              (A.qRO .H_FO : ℝ≥0∞) * γ))) :=
        add_le_add h123 (add_le_add h4 (add_le_add h5 h6))
    _ = δ_DFR +
        aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
        (A.qD : ℝ≥0∞) * ε_aead + u12 +
        3 * prKmsg + prHitRe + prBadLog +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        2 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
        3 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by ring
    _ ≤ δ_DFR +
        aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
        (A.qD : ℝ≥0∞) * ε_aead + u12 +
        3 * ((M.choose 2 : ℕ) / Fintype.card T.Seed + 2 * prHitRe + 2 * prBadLog +
          2 * ((A.qD : ℝ≥0∞) * γ) +
          ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        prHitRe + prBadLog +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        2 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
        3 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by gcongr
    _ = δ_DFR +
        aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
        (A.qD : ℝ≥0∞) * ε_aead + u12 +
        7 * prHitRe + 7 * prBadLog +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
        6 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by ring
    _ ≤ δ_DFR +
        aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
        (A.qD : ℝ≥0∞) * ε_aead + u12 +
        7 * ((M.choose 2 : ℕ) / Fintype.card T.Seed +
          (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12 + owCpa) +
        7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
          ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
        6 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by gcongr
    _ = _ := by ring

/-- **Unified Game 1 → Game 2 hop (`unified_game12_hop_prob_le`).** Directly connects
`unifiedGame1Dist ucfg A b` to `unifiedGame2Dist ucfg A b` for the **same single**
`UnifiedCcaAdversary A`, factoring through `unifiedGame3Dist` via `pmfDist_triangle`,
`unified_game13_hop_prob_le`, and `unified_game23_hop_prob_le`. -/
theorem unified_game12_hop_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    let owCpaGuard : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.pke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
    let owCpaG2 : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.pke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.pke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.pke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
    pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame2Dist ucfg A b) ≤
      δ_DFR +
      aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
      (A.qD : ℝ≥0∞) * ε_aead +
      8 * u12 +
      7 * owCpaGuard +
      owCpaG2 +
      8 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
      7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
        ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
      3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
      8 * ((A.qD : ℝ≥0∞) * γ) +
      (A.qRO .H_FO : ℝ≥0∞) * γ +
      13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
      9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by
  intro u12 owCpaGuard owCpaG2
  have h13 := unified_game13_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A b
  have h23 := unified_game23_hop_prob_le ucfg A b
  have hsymm : pmfDist (unifiedGame3Dist ucfg A b) (unifiedGame2Dist ucfg A b) =
      pmfDist (unifiedGame2Dist ucfg A b) (unifiedGame3Dist ucfg A b) := by
    simp only [pmfDist, max_comm]
  calc pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame2Dist ucfg A b)
      ≤ pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b) +
        pmfDist (unifiedGame3Dist ucfg A b) (unifiedGame2Dist ucfg A b) :=
        pmfDist_triangle _ _ _
    _ = pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b) +
        pmfDist (unifiedGame2Dist ucfg A b) (unifiedGame3Dist ucfg A b) := by rw [hsymm]
    _ ≤ _ + (owCpaG2 + ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) :=
        add_le_add h13 (by simpa only [owCpaG2, add_assoc] using h23)
    _ = _ := by ring

/-! ## End-to-end single-adversary Game 0 → 1 → 2 → 3 → 4 theorems -/

/-- **Unified Game 0 → Game 4 hop (`unified_game04_hop_prob_le`).** Chains a single
`UnifiedCcaAdversary A` from `unifiedGame0Dist ucfg A b` to `unifiedGame4Dist ucfg A b` via one
`pmfDist` triangle inequality (`Game 0 → Game 1 → Game 3 → Game 4`, also passing through Game 2
via `unified_game12_hop_prob_le` and `unified_game23_hop_prob_le`). -/
theorem unified_game04_hop_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    let owCpa : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.pke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
    pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame4Dist ucfg A b) ≤
      ((A.qRO .H_div + A.qD + A.qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      (δ_DFR +
        aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
        (A.qD : ℝ≥0∞) * ε_aead +
        8 * u12 +
        7 * owCpa +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
          ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A.qD : ℝ≥0∞) * γ) +
        (A.qRO .H_FO : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) +
      (mlwrAdvantage ucfg.cfg.pke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) := by
  intro u12 owCpa
  have h01 := unified_game01_hop_prob_le ucfg A b
  have h13 := unified_game13_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A b
  have h34 := unified_game34_hop_prob_le ucfg A b
  calc pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame4Dist ucfg A b)
      ≤ pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame1Dist ucfg A b) +
        pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame4Dist ucfg A b) :=
        pmfDist_triangle _ _ _
    _ ≤ pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame1Dist ucfg A b) +
        (pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b) +
          pmfDist (unifiedGame3Dist ucfg A b) (unifiedGame4Dist ucfg A b)) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ = (pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame1Dist ucfg A b) +
          pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b)) +
        pmfDist (unifiedGame3Dist ucfg A b) (unifiedGame4Dist ucfg A b) := by ac_rfl
    _ ≤ _ := add_le_add (add_le_add h01 h13) h34

/-- **End-to-end Unified Classical-ROM IND-CCA2 + Berik U-12 Theorem (through Game 4).**
For ONE single adaptive `UnifiedCcaAdversary A` holding classical `ivk_c` and querying all seven
random oracles and the 3-outcome `O_Dec^{U12}` oracle (`botStage1 | botStage2 | note`), chains
`unifiedGame0Dist ucfg A false → unifiedGame4Dist ucfg A false → unifiedGame4Dist ucfg A true →
unifiedGame0Dist ucfg A true` via a single `pmfDist` triangle inequality (zero un-wired
multi-adversary bundling, zero factor-of-`M` MLWR hybrid loss).

Residual assumptions (explicit terms): one-shot `M`-block and `1`-block Decision-MLWR, AEAD
IND-CPA (`game4AeadAdversary`), one-ciphertext AEAD INT-CTXT (`unifiedIntCtxtAdversary`,
`A.qD` attempts), unqueried random-key AEAD integrity `ε_aead`, PKE honest DFR `δ_DFR`, PKE
ciphertext spreadness `γ`, and injectivity of `alg.derivePk s`. Classical ROM only. -/
theorem xiphos_unified_rom_ind_cca2_u12_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      7 * (mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true))) +
      (mlwrAdvantage ucfg.cfg.pke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.pke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      2 * (((A.qRO .H_div + A.qD + A.qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        δ_DFR +
        (A.qD : ℝ≥0∞) * ε_aead +
        8 * u12 +
        7 * (((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
          ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A.qD : ℝ≥0∞) * γ) +
        (A.qRO .H_FO : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) := by
  intro u12
  have h04f := unified_game04_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A false
  have h04t := unified_game04_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A true
  have h4 : pmfDist (unifiedGame4Dist ucfg A false) (unifiedGame4Dist ucfg A true) ≤
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) :=
    game4_aead_indCpa_prob_le ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)
  have hsymm : pmfDist (unifiedGame4Dist ucfg A true) (unifiedGame0Dist ucfg A true) =
      pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame4Dist ucfg A true) := by
    simp only [pmfDist, max_comm]
  calc pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true)
      ≤ pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame4Dist ucfg A false) +
        pmfDist (unifiedGame4Dist ucfg A false) (unifiedGame0Dist ucfg A true) :=
        pmfDist_triangle _ _ _
    _ ≤ pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame4Dist ucfg A false) +
        (pmfDist (unifiedGame4Dist ucfg A false) (unifiedGame4Dist ucfg A true) +
          pmfDist (unifiedGame4Dist ucfg A true) (unifiedGame0Dist ucfg A true)) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ = pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame4Dist ucfg A false) +
        pmfDist (unifiedGame4Dist ucfg A false) (unifiedGame4Dist ucfg A true) +
        pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame4Dist ucfg A true) := by
        rw [hsymm]; ac_rfl
    _ ≤ _ + _ + _ := add_le_add (add_le_add h04f h4) h04t
    _ = _ := by
        simp only [Game234Config.challengePt, Bool.false_eq_true, ↓reduceIte]
        dsimp only [u12]
        ring

/-- **Tight End-to-End Unified Classical-ROM IND-CCA2 + Berik U-12 Theorem (through Game 3).**
Directly invokes AEAD IND-CPA at Game 3 (`Game234.game3Dist_eq_aeadIndCpaGame` via
`game3AeadAdversary`), saving the Game 3 → Game 4 `game34KeysDist` / `game34CtDist` MLWR
distinguisher terms while keeping the same single `UnifiedCcaAdversary A` end-to-end. -/
theorem xiphos_unified_rom_ind_cca2_u12_tight_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      7 * (mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true))) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game3AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      2 * (((A.qRO .H_div + A.qD + A.qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        δ_DFR +
        (A.qD : ℝ≥0∞) * ε_aead +
        8 * u12 +
        7 * (((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
          ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A.qD : ℝ≥0∞) * γ) +
        (A.qRO .H_FO : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) := by
  intro u12
  have h01f := unified_game01_hop_prob_le ucfg A false
  have h13f := unified_game13_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A false
  have h01t := unified_game01_hop_prob_le ucfg A true
  have h13t := unified_game13_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A true
  have h3 : pmfDist (unifiedGame3Dist ucfg A false) (unifiedGame3Dist ucfg A true) ≤
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game3AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) := by
    unfold unifiedGame3Dist
    rw [game3Dist_eq_aeadIndCpaGame, game3Dist_eq_aeadIndCpaGame]
    exact le_rfl
  have h03f : pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame3Dist ucfg A false) ≤ _ :=
    (pmfDist_triangle _ (unifiedGame1Dist ucfg A false) _).trans (add_le_add h01f h13f)
  have h03t : pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame3Dist ucfg A true) ≤ _ :=
    (pmfDist_triangle _ (unifiedGame1Dist ucfg A true) _).trans (add_le_add h01t h13t)
  have hsymm : pmfDist (unifiedGame3Dist ucfg A true) (unifiedGame0Dist ucfg A true) =
      pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame3Dist ucfg A true) := by
    simp only [pmfDist, max_comm]
  calc pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true)
      ≤ pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame3Dist ucfg A false) +
        pmfDist (unifiedGame3Dist ucfg A false) (unifiedGame0Dist ucfg A true) :=
        pmfDist_triangle _ _ _
    _ ≤ pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame3Dist ucfg A false) +
        (pmfDist (unifiedGame3Dist ucfg A false) (unifiedGame3Dist ucfg A true) +
          pmfDist (unifiedGame3Dist ucfg A true) (unifiedGame0Dist ucfg A true)) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ = pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame3Dist ucfg A false) +
        pmfDist (unifiedGame3Dist ucfg A false) (unifiedGame3Dist ucfg A true) +
        pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame3Dist ucfg A true) := by
        rw [hsymm]; ac_rfl
    _ ≤ _ + _ + _ := add_le_add (add_le_add h03f h3) h03t
    _ = _ := by
        simp only [Game234Config.challengePt, Bool.false_eq_true, ↓reduceIte]
        dsimp only [u12]
        ring

/-- Lifting `guessBit_le_half_add_half_pmfDist` to `guessBitGame (d : Bool → PMF Bool)`. -/
private theorem guessBitGame_le_half_add_half_pmfDist (d : Bool → PMF Bool) :
    (guessBitGame d) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * pmfDist (d false) (d true) := by
  have heq : guessBitGame d = (uniform Bool).bind fun b =>
      (if b then d true else d false).map fun b' => decide (b' = b) := by
    unfold guessBitGame
    refine congrArg ((uniform Bool).bind ·) (funext fun b => ?_)
    cases b <;> rfl
  rw [heq]
  exact guessBit_le_half_add_half_pmfDist (d false) (d true)

/-- **Unified bit-guessing IND-CCA2 + U-12 advantage (`xiphos_unified_rom_guess_prob_le`).**
Bounds `Pr[Game0(A) = b] ≤ 1/2 + 1/2 * (unified Game 0 → 4 distinguishing bound)` for a single
`UnifiedCcaAdversary A` via `guessBit_le_half_add_half_pmfDist` and
`xiphos_unified_rom_ind_cca2_u12_prob_le`. -/
theorem xiphos_unified_rom_guess_prob_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    (guessBitGame (unifiedGame0Dist ucfg A)) true ≤
      (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ *
        (7 * (mlwrAdvantage ucfg.cfg.pke.keyCfg M
              (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
            mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
              (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
            mlwrAdvantage ucfg.cfg.pke.keyCfg M
              (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true)) +
            mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
              (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true))) +
        (mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
          mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
        aeadIndCpaAdvantage ucfg.cfg.aeadScheme
          (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
        (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
          aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
        2 * (((A.qRO .H_div + A.qD + A.qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          δ_DFR +
          (A.qD : ℝ≥0∞) * ε_aead +
          8 * u12 +
          7 * (((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
          7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
          7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
            ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
          3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
          8 * ((A.qD : ℝ≥0∞) * γ) +
          (A.qRO .H_FO : ℝ≥0∞) * γ +
          13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
          9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash))) := by
  intro u12
  exact (guessBitGame_le_half_add_half_pmfDist (unifiedGame0Dist ucfg A)).trans
    (add_le_add le_rfl (mul_le_mul_right
      (xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hderivePkInj hDFR hSpread hAead A) _))

/-! ## Concrete deployed-literal capstones (`Xiphos-768` and `Xiphos-1024`) -/

/-- Bridge equation: `M = 10^6` Xiphos-768 diversified public keys expose `768,000,000` scalar
LWR samples sharing one secret vector `s`. -/
theorem xiphos768_unified_samples_eq :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 := rfl

/-- Bridge equation: `M = 10^6` Xiphos-1024 diversified public keys expose `1,024,000,000` scalar
LWR samples sharing one secret vector `s`. -/
theorem xiphos1024_unified_samples_eq :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 := rfl

/-- Lift an exact natural-number power-of-two inequality `a * 2 ^ k ≤ 2 ^ m` to
`(a : ℝ≥0∞) / 2 ^ m ≤ (2 ^ k)⁻¹`. -/
private theorem unified_ennreal_div_le_inv_pow {a m k : ℕ} (h : a * 2 ^ k ≤ 2 ^ m) :
    (a : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ m) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have h2m_ne0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := by positivity
  have h2m_top : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h2k_ne0 : ((2 : ℝ≥0∞) ^ k) ≠ 0 := by positivity
  have h2k_top : ((2 : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.div_le_iff_le_mul (Or.inl h2m_ne0) (Or.inl h2m_top)]
  have hcast : (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k) ≤ (2 : ℝ≥0∞) ^ m := by exact_mod_cast h
  calc (a : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * ((a : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) := by
        rw [mul_comm (a : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel h2k_ne0 h2k_top, one_mul]
    _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ m) := by gcongr

/-- Numerical evaluation helper for the unified classical-ROM + DFR error total. -/
private theorem unified_rom_plus_dfr_le {qH qD M dfrExp outExp : ℕ}
    (hdfr : 2 * (1 + 8 * qH) * 2 ^ (outExp + 1) ≤ 2 ^ dfrExp)
    (hrom : (76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + M) +
      20 * ((1 + qH + qD) * (qH + qD) / 2) + 44 * (M * (M - 1) / 2)) * 2 ^ (outExp + 1) ≤ 2 ^ 256) :
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
      ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + M) +
        20 * (1 + qH + qD).choose 2 + 44 * M.choose 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
    ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
  have hc1 : (1 + qH + qD).choose 2 = (1 + qH + qD) * (qH + qD) / 2 := by
    rw [Nat.choose_two_right]; congr 2; omega
  have hc2 : M.choose 2 = M * (M - 1) / 2 := Nat.choose_two_right M
  rw [hc1, hc2]
  have hterm1 : 2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ := by
    have hdiv := unified_ennreal_div_le_inv_pow (a := 2 * (1 + 8 * qH)) (m := dfrExp)
      (k := outExp + 1) hdfr
    simpa [div_eq_mul_inv, Nat.cast_mul] using hdiv
  have hterm2 := unified_ennreal_div_le_inv_pow hrom
  have hhalf : ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ =
      ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hpne0 : ((2 : ℝ≥0∞) ^ outExp) ≠ 0 := by positivity
    have hptop : ((2 : ℝ≥0∞) ^ outExp) ≠ ⊤ := ENNReal.pow_ne_top h2top
    rw [pow_succ, ENNReal.mul_inv (Or.inl hpne0) (Or.inl hptop), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  exact (add_le_add hterm1 hterm2).trans (le_of_eq hhalf)

/-- Monotonicity helper collapsing the 256-bit ROM + DFR + `ε_aead` + `γ` terms of
`xiphos_unified_rom_ind_cca2_u12_prob_le` under uniform query caps `(qRO ≤ qH, A.qD ≤ qD)`. -/
private theorem unified_tail_mono {T : XiphosTypes} {M qH qD : ℕ}
    {qRO : XiphosOracleId → ℕ} {qD' : ℕ} {δ γ ε_aead : ℝ≥0∞}
    (hqRO : ∀ i, qRO i ≤ qH) (hqD : qD' ≤ qD)
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256) :
    let u12 : ℝ≥0∞ :=
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (qRO .H_FO : ℝ≥0∞) * δ +
      (qD' : ℝ≥0∞) * (ε_aead +
        ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    2 * (((qRO .H_div + qD' + qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      δ +
      (qD' : ℝ≥0∞) * ε_aead +
      8 * u12 +
      7 * (((qRO .H_FO + qRO .H_ss + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
      7 * (((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
      7 * (((1 + qRO .H_pk + qD').choose 2 : ℕ) / Fintype.card T.PkHash +
        ((qRO .H_div + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
      3 * (((1 + qRO .H_ct + qD').choose 2 : ℕ) / Fintype.card T.CtHash) +
      8 * ((qD' : ℝ≥0∞) * γ) +
      (qRO .H_FO : ℝ≥0∞) * γ +
      13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
      9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) ≤
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * δ +
      ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + M) +
        20 * (1 + qH + qD).choose 2 + 44 * M.choose 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      18 * (qD : ℝ≥0∞) * ε_aead +
      (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ := by
  intro u12
  have hS : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSeed]; norm_cast
  have hM : (Fintype.card T.Msg : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hMsg]; norm_cast
  have hK : (Fintype.card T.SharedSecret : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSS]; norm_cast
  have hP : (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hPkh]; norm_cast
  have hC : (Fintype.card T.CtHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hCth]; norm_cast
  dsimp only [u12]
  rw [hS, hM, hK, hP, hC]
  have hdiv : qRO .H_div ≤ qH := hqRO .H_div
  have hct : qRO .H_ct ≤ qH := hqRO .H_ct
  have hss : qRO .H_ss ≤ qH := hqRO .H_ss
  have hfb : qRO .H_fb ≤ qH := hqRO .H_fb
  have hpk : qRO .H_pk ≤ qH := hqRO .H_pk
  have hfo : qRO .H_FO ≤ qH := hqRO .H_FO
  have hkdf : qRO .H_KDF ≤ qH := hqRO .H_KDF
  have hchPk : (1 + qRO .H_pk + qD').choose 2 ≤ (1 + qH + qD).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hchCt : (1 + qRO .H_ct + qD').choose 2 ≤ (1 + qH + qD).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have h1 : qRO .H_div + qD' + qRO .H_fb ≤ 2 * qH + qD := by omega
  have h2 : qRO .H_FO + qRO .H_ss + qD' ≤ 2 * qH + qD := by omega
  have h3 : qRO .H_KDF + qD' ≤ qH + qD := by omega
  have h4 : qRO .H_div + qD' ≤ qH + qD := by omega
  have h5 : (qRO .H_KDF + qD') + (M + qRO .H_pk) + qRO .H_FO ≤ 3 * qH + qD + M := by omega
  have hu12Div :
      ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    gcongr
    exact_mod_cast h5
  have hinner :
      ε_aead + ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ ≤
      ε_aead + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ := by
    calc ε_aead + ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
          ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
          (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ
        = ε_aead + (((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
            ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
            (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) + γ := by ac_rfl
      _ ≤ _ := by gcongr
  calc 2 * (((qRO .H_div + qD' + qRO .H_fb : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        δ + (qD' : ℝ≥0∞) * ε_aead +
        8 * ((qRO .H_div : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + (qRO .H_FO : ℝ≥0∞) * δ +
          (qD' : ℝ≥0∞) * (ε_aead + ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
            ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
            (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ)) +
        7 * (((qRO .H_FO + qRO .H_ss + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((1 + qRO .H_pk + qD').choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256) +
          ((qRO .H_div + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        3 * (((1 + qRO .H_ct + qD').choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) +
        8 * ((qD' : ℝ≥0∞) * γ) + (qRO .H_FO : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) +
        9 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)))
      ≤ 2 * (((2 * qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        δ + (qD : ℝ≥0∞) * ε_aead +
        8 * ((qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + (qH : ℝ≥0∞) * δ +
          (qD : ℝ≥0∞) * (ε_aead + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ)) +
        7 * (((2 * qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((1 + qH + qD).choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256) +
          ((qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        3 * (((1 + qH + qD).choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) +
        8 * ((qD : ℝ≥0∞) * γ) + (qH : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) +
        9 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256))) := by
        gcongr
    _ = 2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * δ +
        ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + M) +
          20 * (1 + qH + qD).choose 2 + 44 * M.choose 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        18 * (qD : ℝ≥0∞) * ε_aead +
        (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ := by
        simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring

/-- **Xiphos-768 Unified Classical-ROM IND-CCA2 + Berik U-12 Capstone (`M = 10^6`).**
Closes the cross-hop multi-adversary bundling boundary at deployed Xiphos-768 literals (`M = 10^6`,
`768,000,000` scalar LWR samples via `xiphos768_unified_samples_eq`, 256-bit oracle ranges
`2^256`, Kopis-768 honest DFR `δ_768 = 2⁻¹³⁶`, classical `ivk_c` exposed) for **ONE single**
`UnifiedCcaAdversary T (10 ^ 6)`:

1. `mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000`;
2. End-to-end single-adversary `pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true)`
   bound chaining Games `0 → 1 → 2 → 3 → 4` with zero factor-of-`10^6` MLWR hybrid loss;
3. End-to-end bit-guessing bound `(guessBitGame (unifiedGame0Dist ucfg A)) true ≤ 2⁻¹ + 2⁻¹ * (...)`;
4. Concrete deployed evaluations of the unified ROM + DFR error total:
   - at `(qH = 2^48, qD = 2^32, M = 10^6)`: `≤ 2⁻⁸²`;
   - at `(qH = 2^64, qD = 2^40, M = 10^6)`: `≤ 2⁻⁶⁶`.

Residual assumptions: Multi-Sample Decision-MLWR at `10^6` blocks (`768,000,000` samples) and `1`
block, AEAD IND-CPA, one-ciphertext AEAD INT-CTXT (`A.qD` attempts), unqueried AEAD integrity
`ε_aead`, Kopis-768 DFR `2⁻¹³⁶`, ciphertext spreadness `γ`, and injectivity of `alg.derivePk s`.
Classical ROM only (superposition QROM is formalized separately). -/
theorem xiphos768_unified_rom_capstone
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag (10 ^ 6))
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256)
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        ((2 : ℝ≥0∞) ^ 136)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ :=
      7 * (mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true))) +
      (mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      (2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + 10 ^ 6) +
          20 * (1 + qH + qD).choose 2 + 44 * (10 ^ 6).choose 2 : ℕ) : ℝ≥0∞) /
            ((2 : ℝ≥0∞) ^ 256) +
        18 * (qD : ℝ≥0∞) * ε_aead +
        (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ)
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          ((76 * 2 ^ 48 + 44 * 2 ^ 32 + 16 * 2 ^ 32 * (3 * 2 ^ 48 + 2 ^ 32 + 10 ^ 6) +
            20 * (1 + 2 ^ 48 + 2 ^ 32).choose 2 + 44 * (10 ^ 6).choose 2 : ℕ) : ℝ≥0∞) /
              ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 82)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          ((76 * 2 ^ 64 + 44 * 2 ^ 40 + 16 * 2 ^ 40 * (3 * 2 ^ 64 + 2 ^ 40 + 10 ^ 6) +
            20 * (1 + 2 ^ 64 + 2 ^ 40).choose 2 + 44 * (10 ^ 6).choose 2 : ℕ) : ℝ≥0∞) /
              ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 66)⁻¹) := by
  intro totalBound
  have hmain : pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound := by
    have h := xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hderivePkInj hDFR hSpread hAead A
    have hmono := unified_tail_mono (T := T) (M := 10 ^ 6) (qH := qH) (qD := qD)
      (δ := ((2 : ℝ≥0∞) ^ 136)⁻¹) (γ := γ) (ε_aead := ε_aead) hqRO hqD hSeed hMsg hSS hPkh hCth
    exact h.trans (add_le_add le_rfl hmono)
  refine ⟨xiphos768_unified_samples_eq, hmain,
    (guessBitGame_le_half_add_half_pmfDist (unifiedGame0Dist ucfg A)).trans
      (add_le_add le_rfl (mul_le_mul_right hmain _)),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

/-- **Xiphos-1024 Unified Classical-ROM IND-CCA2 + Berik U-12 Capstone (`M = 10^6`).**
Specializes the single-adversary end-to-end Game `0 → 1 → 2 → 3 → 4` theorem to deployed
Xiphos-1024 literals (`M = 10^6`, `1,024,000,000` scalar LWR samples via
`xiphos1024_unified_samples_eq`, 256-bit oracle ranges `2^256`, Kopis-1024 honest DFR
`δ_1024 = 2⁻¹⁶⁵`, classical `ivk_c` exposed) for **ONE single** `UnifiedCcaAdversary T (10 ^ 6)`:

1. `mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000`;
2. End-to-end single-adversary `pmfDist` bound with zero factor-of-`10^6` MLWR hybrid loss;
3. End-to-end bit-guessing bound `(guessBitGame (unifiedGame0Dist ucfg A)) true ≤ 2⁻¹ + 2⁻¹ * (...)`;
4. Concrete deployed evaluations of the unified ROM + DFR error total:
   - at `(qH = 2^48, qD = 2^32, M = 10^6)`: `≤ 2⁻¹¹¹`;
   - at `(qH = 2^64, qD = 2^40, M = 10^6)`: `≤ 2⁻⁹⁵`.

Same residual assumptions and classical-ROM scope as `xiphos768_unified_rom_capstone`. -/
theorem xiphos1024_unified_rom_capstone
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag (10 ^ 6))
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256)
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        ((2 : ℝ≥0∞) ^ 165)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ :=
      7 * (mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A true))) +
      (mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.pke.keyCfg (10 ^ 6)
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      (2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + 10 ^ 6) +
          20 * (1 + qH + qD).choose 2 + 44 * (10 ^ 6).choose 2 : ℕ) : ℝ≥0∞) /
            ((2 : ℝ≥0∞) ^ 256) +
        18 * (qD : ℝ≥0∞) * ε_aead +
        (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ)
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          ((76 * 2 ^ 48 + 44 * 2 ^ 32 + 16 * 2 ^ 32 * (3 * 2 ^ 48 + 2 ^ 32 + 10 ^ 6) +
            20 * (1 + 2 ^ 48 + 2 ^ 32).choose 2 + 44 * (10 ^ 6).choose 2 : ℕ) : ℝ≥0∞) /
              ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 111)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          ((76 * 2 ^ 64 + 44 * 2 ^ 40 + 16 * 2 ^ 40 * (3 * 2 ^ 64 + 2 ^ 40 + 10 ^ 6) +
            20 * (1 + 2 ^ 64 + 2 ^ 40).choose 2 + 44 * (10 ^ 6).choose 2 : ℕ) : ℝ≥0∞) /
              ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 95)⁻¹) := by
  intro totalBound
  have hmain : pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound := by
    have h := xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hderivePkInj hDFR hSpread hAead A
    have hmono := unified_tail_mono (T := T) (M := 10 ^ 6) (qH := qH) (qD := qD)
      (δ := ((2 : ℝ≥0∞) ^ 165)⁻¹) (γ := γ) (ε_aead := ε_aead) hqRO hqD hSeed hMsg hSS hPkh hCth
    exact h.trans (add_le_add le_rfl hmono)
  refine ⟨xiphos1024_unified_samples_eq, hmain,
    (guessBitGame_le_half_add_half_pmfDist (unifiedGame0Dist ucfg A)).trans
      (add_le_add le_rfl (mul_le_mul_right hmain _)),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

end UnifiedGames

end Xiphos.Security
