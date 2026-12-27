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

private theorem two_dirs_of_bad_eq_one {a b c d e : ℝ≥0∞}
    (ha : a ≤ 1) (hb : b ≤ 1) (hbad : c = 1 ∨ d = 1) :
    a ≤ b + c + d + e ∧ b ≤ a + c + d + e := by
  rcases hbad with rfl | rfl
  · exact ⟨((ha.trans le_add_self).trans (le_add_right le_rfl)).trans (le_add_right le_rfl),
           ((hb.trans le_add_self).trans (le_add_right le_rfl)).trans (le_add_right le_rfl)⟩
  · exact ⟨((ha.trans (le_add_self)).trans (le_add_right le_rfl)),
           ((hb.trans (le_add_self)).trans (le_add_right le_rfl))⟩

private theorem two_dirs_bind_le {α β₁ β₂ : Type*} (P : PMF α)
    (f : α → PMF β₁) (g h1 h2 : α → PMF β₂)
    (Ef : Set β₁) (Eg Eh1 Eh2 : Set β₂) (c : ℝ≥0∞)
    (hstep : ∀ a ∈ P.support,
      (f a).toOuterMeasure Ef ≤ (g a).toOuterMeasure Eg + (h1 a).toOuterMeasure Eh1 +
        (h2 a).toOuterMeasure Eh2 + c ∧
      (g a).toOuterMeasure Eg ≤ (f a).toOuterMeasure Ef + (h1 a).toOuterMeasure Eh1 +
        (h2 a).toOuterMeasure Eh2 + c) :
    (P.bind f).toOuterMeasure Ef ≤ (P.bind g).toOuterMeasure Eg + (P.bind h1).toOuterMeasure Eh1 +
      (P.bind h2).toOuterMeasure Eh2 + c ∧
    (P.bind g).toOuterMeasure Eg ≤ (P.bind f).toOuterMeasure Ef + (P.bind h1).toOuterMeasure Eh1 +
      (P.bind h2).toOuterMeasure Eh2 + c := by
  have dir (u : α → PMF β₁) (v : α → PMF β₂) (Eu : Set β₁) (Ev : Set β₂)
      (h : ∀ a ∈ P.support, (u a).toOuterMeasure Eu ≤ (v a).toOuterMeasure Ev +
        (h1 a).toOuterMeasure Eh1 + (h2 a).toOuterMeasure Eh2 + c) :
      (P.bind u).toOuterMeasure Eu ≤ (P.bind v).toOuterMeasure Ev +
        (P.bind h1).toOuterMeasure Eh1 + (P.bind h2).toOuterMeasure Eh2 + c := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine (ENNReal.tsum_le_tsum fun a => by
      by_cases ha : a ∈ P.support
      · exact mul_le_mul_right (h a ha) _
      · have hz : P a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [hz]).trans_eq ?_
    simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]
  exact ⟨dir f g Ef Eg fun a ha => (hstep a ha).1,
    let dir' (u : α → PMF β₂) (v : α → PMF β₁) (Eu : Set β₂) (Ev : Set β₁)
        (h : ∀ a ∈ P.support, (u a).toOuterMeasure Eu ≤ (v a).toOuterMeasure Ev +
          (h1 a).toOuterMeasure Eh1 + (h2 a).toOuterMeasure Eh2 + c) :
        (P.bind u).toOuterMeasure Eu ≤ (P.bind v).toOuterMeasure Ev +
          (P.bind h1).toOuterMeasure Eh1 + (P.bind h2).toOuterMeasure Eh2 + c := by
      rw [PMF.toOuterMeasure_bind_apply]
      refine (ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ P.support
        · exact mul_le_mul_right (h a ha) _
        · have hz : P a = 0 := by simpa [PMF.mem_support_iff] using ha
          simp [hz]).trans_eq ?_
      simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]
    dir' g f Eg Ef fun a ha => (hstep a ha).2⟩

private theorem swap_pkh_cth_aead {T : XiphosTypes} {β : Type*}
    (f : T.AeadKey → T.PkHash → T.CtHash → PMF β) :
    ((uniform T.PkHash).bind fun pkh =>
      (uniform T.CtHash).bind fun cth =>
        (uniform T.AeadKey).bind fun k => f k pkh cth) =
    ((uniform T.AeadKey).bind fun k =>
      (uniform T.PkHash).bind fun pkh =>
        (uniform T.CtHash).bind fun cth => f k pkh cth) :=
  (congrArg ((uniform T.PkHash).bind ·) (funext fun _ => PMF.bind_comm _ _ _)).trans
    (PMF.bind_comm _ _ _)

private theorem pure_if_checkNote_log_eq {T : XiphosTypes} (alg : XiphosAlg T)
    (ivkC : T.ClassicalIvk) (epk : T.Epk) (pt : T.Plaintext) (p : Prop) [Decidable p]
    {dout : U12Outcome T.Note} {log log' : (xiphosOracleSpec T).Log}
    (h : (dout, log') ∈
      ((if p then match alg.checkNote ivkC epk pt with
          | none => MultiOracleComp.pure U12Outcome.botStage2
          | some n => MultiOracleComp.pure (U12Outcome.note n)
        else MultiOracleComp.pure U12Outcome.botStage1).runRandom log).support) :
    log' = log := by
  split_ifs at h
  · cases hcn : alg.checkNote ivkC epk pt <;> rw [hcn] at h <;>
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2
  · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2

private theorem pmf_toOuterMeasure_eq_map_bool {γ : Type*} (P : PMF γ) (f : γ → Bool) :
    P.toOuterMeasure {y | f y = true} = (P.map f) true :=
  pmf_toOuterMeasure_eq_map_true P f

private theorem pmfDist_map_fst1_le {β γ : Type*} (p q : PMF ((Bool × β) × γ)) {ε : ℝ≥0∞}
    (h1 : p.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} ≤
      q.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} + ε)
    (h2 : q.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} ≤
      p.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} + ε) :
    pmfDist (p.map fun y => y.1.1) (q.map fun y => y.1.1) ≤ ε := by
  have hp := pmf_toOuterMeasure_eq_map_true p (fun y => y.1.1)
  have hq := pmf_toOuterMeasure_eq_map_true q (fun y => y.1.1)
  change p.toOuterMeasure {y | y.1.1 = true} ≤ q.toOuterMeasure {y | y.1.1 = true} + ε at h1
  change q.toOuterMeasure {y | y.1.1 = true} ≤ p.toOuterMeasure {y | y.1.1 = true} + ε at h2
  rw [hp, hq] at h1 h2
  exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)

private theorem pmfDist_bind_split_le {α : Type*} (μ : PMF α) (f g : α → PMF Bool)
    (B : Set α) {ε : ℝ≥0∞} (hgood : ∀ a, a ∉ B → pmfDist (f a) (g a) ≤ ε) :
    pmfDist (μ.bind f) (μ.bind g) ≤ μ.toOuterMeasure B + ε :=
  (pmfDist_bind_split_sum_le μ f g B (fun _ => ε) fun a _ ha => hgood a ha).trans
    (by rw [pmf_tsum_mul_const])

private theorem pmfDist_bind_const_le {α : Type*} (μ : PMF α) (f g : α → PMF Bool) {ε : ℝ≥0∞}
    (h : ∀ a, pmfDist (f a) (g a) ≤ ε) :
    pmfDist (μ.bind f) (μ.bind g) ≤ ε :=
  (pmfDist_bind_le μ f g (fun _ => ε) h).trans (by rw [pmf_tsum_mul_const])

private theorem pmf_toOuterMeasure_inter_support {α : Type*} (P : PMF α) (S : Set α) :
    P.toOuterMeasure S = P.toOuterMeasure (S ∩ P.support) := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ P.support
  · by_cases hS : y ∈ S <;> simp [hS, hy]
  · simp [show P y = 0 by simpa [PMF.mem_support_iff] using hy]

/-- Birthday bound for injectivity of a uniform `M`-tuple over a finite nonempty type `α`: a
uniform draw `f : Fin M → α` fails to be injective with probability at most `C(M, 2) / |α|`. -/
theorem uniform_not_injective_le {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (uniform (Fin M → α)).toOuterMeasure {f | ¬ Function.Injective f} ≤
      ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α := by
  induction M with
  | zero =>
    have : {f : Fin 0 → α | ¬ Function.Injective f} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hf => hf fun i => Fin.elim0 i
    simp [this]
  | succ m ih =>
    have hsub : {f : Fin (m + 1) → α | ¬ Function.Injective f} ⊆
        (fun f => (Fin.init f, f (Fin.last m))) ⁻¹'
          ({p : (Fin m → α) × α | ¬ Function.Injective p.1} ∪
           {p : (Fin m → α) × α | p.2 ∈ Set.range p.1}) := by
      intro f hf
      by_cases hinit : Function.Injective (Fin.init f)
      · right; by_contra hmem; apply hf; intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · exact Fin.lastCases (fun _ => rfl) (fun j' hij => (hmem ⟨j', hij.symm⟩).elim) j
        · exact Fin.lastCases (fun hij => (hmem ⟨i', hij⟩).elim)
            (fun j' hij => congrArg Fin.castSucc (hinit hij)) j
      · exact Or.inl hinit
    calc (uniform (Fin (m + 1) → α)).toOuterMeasure {f | ¬ Function.Injective f}
        ≤ ((uniform (Fin (m + 1) → α)).map
            (fun f => (Fin.init f, f (Fin.last m)))).toOuterMeasure _ := by
          rw [PMF.toOuterMeasure_map_apply]
          exact (uniform (Fin (m + 1) → α)).toOuterMeasure.mono hsub
      _ ≤ ((m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α + (m : ℝ≥0∞) / Fintype.card α := by
          rw [uniform_fin_succ_split (M := m) (α := α)]
          refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)
          · rw [PMF.toOuterMeasure_bind_apply]
            have h1 : ∑' g, (uniform (Fin m → α)) g *
                ((uniform α).map fun x => (g, x)).toOuterMeasure
                  {p : (Fin m → α) × α | ¬ Function.Injective p.1} =
                (uniform (Fin m → α)).toOuterMeasure {g | ¬ Function.Injective g} := by
              rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun g => ?_
              rw [PMF.toOuterMeasure_map_apply]
              by_cases hg : ¬ Function.Injective g
              · simp [hg, show (fun x : α => (g, x)) ⁻¹'
                    {p : (Fin m → α) × α | ¬ Function.Injective p.1} = Set.univ by ext; simp [hg],
                  (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
              · simp [hg, show (fun x : α => (g, x)) ⁻¹'
                    {p : (Fin m → α) × α | ¬ Function.Injective p.1} = ∅ by ext; simp [hg]]
            exact h1.le.trans ih
          · rw [PMF.toOuterMeasure_bind_apply]
            have hle : ∑' g, (uniform (Fin m → α)) g *
                ((uniform α).map fun x => (g, x)).toOuterMeasure
                  {p : (Fin m → α) × α | p.2 ∈ Set.range p.1} ≤
                ∑' g, (uniform (Fin m → α)) g * ((m : ℝ≥0∞) / Fintype.card α) :=
              ENNReal.tsum_le_tsum fun g => by
                rw [PMF.toOuterMeasure_map_apply]
                change (uniform (Fin m → α)) g * (uniform α).toOuterMeasure (Set.range g) ≤ _
                rw [uniform_apply_set]
                have hcard : (Set.range g).ncard ≤ m := by
                  classical
                  rw [show Set.range g = (Finset.univ.image g : Set α) by ext; simp,
                    Set.ncard_coe_finset]
                  exact Finset.card_image_le.trans (by simp)
                gcongr
            exact hle.trans_eq (pmf_tsum_mul_const _ _)
      _ = (((m + 1).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α := by
          rw [← ENNReal.add_div, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          simp [Nat.cast_add]

section RunRandomExtras

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι] [Fintype ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α : Type*}

omit [Fintype ι] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
private theorem dlookup_append_eq (l₁ l₂ : spec.Log) (x : spec.Query) :
    (l₁ ++ l₂).dlookup x = match l₁.dlookup x with | some r => some r | none => l₂.dlookup x := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k, v⟩ := e
    by_cases hxk : x = k
    · subst hxk; simp [List.dlookup_cons_eq]
    · simp only [List.cons_append, List.dlookup, Ne.symm hxk, ↓reduceDIte]; exact ih

omit [Fintype ι] in
private theorem runRandom_query_step {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ ((MultiOracleComp.query i t k).runRandom log).support) :
    ∃ r l1, (a, log') ∈ ((k r).runRandom l1).support ∧
      ⟨⟨i, t⟩, r⟩ ∈ l1 ∧ log ⊆ l1 ∧ (∀ e ∈ l1, e ∈ log ∨ e = ⟨⟨i, t⟩, r⟩) := by
  rw [MultiOracleComp.runRandom] at h
  cases hlook : log.dlookup ⟨i, t⟩ with
  | some r =>
    rw [hlook] at h
    exact ⟨r, log, h, List.of_mem_dlookup hlook, List.Subset.refl _, fun _ he => Or.inl he⟩
  | none =>
    rw [hlook] at h
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ⟨r, ⟨⟨i, t⟩, r⟩ :: log, hr, List.mem_cons_self,
      List.subset_cons_self _ _, fun _ he => (List.mem_cons.mp he).symm⟩

omit [Fintype ι] in
private theorem dlookup_of_runRandom_support {C : MultiOracleComp spec α}
    {log log' : spec.Log} {a : α} (h : (a, log') ∈ (C.runRandom log).support)
    {k : spec.Query} {v : spec.range k.1} (hl : log.dlookup k = some v) :
    log'.dlookup k = some v := by
  induction C generalizing log with
  | pure _ => exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2 ▸ hl
  | query i t fn ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · exact ih _ h hl
    · rename_i hnone
      obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hne : k ≠ ⟨i, t⟩ := by rintro rfl; rw [hnone] at hl; cases hl
      exact ih r hr (by simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]; exact hl)

omit [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
private theorem hasCollision_mono {i : ι} {l₁ l₂ : spec.Log}
    (hsub : l₁ ⊆ l₂) (h : l₁.HasCollision i) : l₂.HasCollision i :=
  let ⟨x, y, r, hne, hx, hy⟩ := h; ⟨x, y, r, hne, hsub hx, hsub hy⟩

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
    have hnot : (a, log₀) ∉ {y : α × spec.Log | ∃ x ∈ Q, x ∈ y.2.keys} :=
      fun ⟨x, hx, hm⟩ => hQ0 x hx hm
    rw [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot]
    exact zero_le
  | query i t k ih =>
    have hmem_one (S : Set spec.Query) (hS : (⟨i, t⟩ : spec.Query) ∈ S) :
        ((MultiOracleComp.query i t k).runRandom log₁).toOuterMeasure
          {y | ∃ x ∈ S, x ∈ y.2.keys} = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]
      rintro ⟨a, log'⟩ hsupp
      obtain ⟨r, l1, h1, hrm, hsub, -⟩ := runRandom_query_step hsupp
      exact ⟨⟨i, t⟩, hS, List.mem_keys_of_mem (runRandom_log_subset h1 hrm)⟩
    by_cases hK : (⟨i, t⟩ : spec.Query) ∈ K
    · rw [hmem_one K hK]; exact (pmf_toOuterMeasure_le_one _ _).trans le_add_self
    · by_cases hQ : (⟨i, t⟩ : spec.Query) ∈ Q
      · rw [hmem_one Q hQ]; exact (pmf_toOuterMeasure_le_one _ _).trans (le_add_right le_rfl)
      · simp only [MultiOracleComp.runRandom]; rw [hagree ⟨i, t⟩ hK]
        cases log₁.dlookup ⟨i, t⟩ with
        | some r => exact ih r hagree hQ0 hQ1
        | none =>
          rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
            PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun r => ?_
          rw [← mul_add]
          refine mul_le_mul_right (ih r (fun x hx => ?_) ?_ ?_) _
          · by_cases hxt : x = ⟨i, t⟩
            · subst hxt; simp
            · simp [List.dlookup, hagree x hx]
          · intro x hx hm; exact (List.mem_cons.mp hm).elim (fun h => hQ (by simpa [h] using hx)) (hQ0 x hx)
          · intro x hx hm; exact (List.mem_cons.mp hm).elim (fun h => hQ (by simpa [h] using hx)) (hQ1 x hx)

/-- Birthday collision bound from a duplicate-free initial log `log` containing no collision of
oracle `i`: running a computation with budget `q` from `log` produces a collision of oracle `i`
with probability at most `(log.count i + q i).choose 2 / |spec.range i|`. -/
theorem runRandom_collision_prob_le_of_init {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (i : ι) {log : spec.Log} (hnodup : log.NodupKeys)
    (hno : ¬ log.HasCollision i) :
    (A.runRandom log).toOuterMeasure {y | y.2.HasCollision i} ≤
      ((log.count i + q i).choose 2 : ℝ≥0∞) / Fintype.card (spec.range i) := by
  let bad : spec.Log → (x : spec.Query) → Set (spec.range x.1) :=
    fun l x => {r | ∃ h : x.1 = i, (h ▸ r) ∈ l.answers i}
  let ε : ι → ℕ → ℝ≥0∞ := fun j n => if j = i then (n : ℝ≥0∞) / Fintype.card (spec.range j) else 0
  have hbad (l : spec.Log) (x : spec.Query) :
      (uniform (spec.range x.1)).toOuterMeasure (bad l x) ≤ ε x.1 (l.count x.1) := by
    obtain ⟨j, t⟩ := x
    by_cases hj : j = i
    · subst hj
      rw [show bad l ⟨j, t⟩ = l.answers j by ext; simp [bad], uniform_apply_set]
      simp only [ε, ↓reduceIte]; gcongr; exact_mod_cast l.ncard_answers_le j
    · simp [bad, ε, hj]
  have hlogNo : ¬ log.Hits bad := by
    intro hhit; apply hno; clear hno
    induction log with
    | nil => cases hhit
    | cons e rest ih =>
      obtain ⟨⟨j, x⟩, r⟩ := e
      obtain ⟨hnotmem, hndRest⟩ := List.nodupKeys_cons.mp hnodup
      rcases hhit with ⟨hj, y, hy⟩ | hrest
      · subst hj
        exact ⟨x, y, r, fun h => hnotmem (h ▸ List.mem_keys_of_mem hy),
          List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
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
        simp_rw [div_eq_mul_inv]; rw [← sum_mul, ← Nat.cast_sum]; gcongr
        exact_mod_cast (by
          rw [← (by rw [sum_range_id, Nat.choose_two_right] :
                ∑ n ∈ range (log.count i + q i), n = (log.count i + q i).choose 2),
            sum_range_add]
          exact Nat.le_add_left _ _)

/-- Target-hit bound for a single oracle `i`: starting from a log containing no `i` entries, a
computation with budget `q` receives a fixed target value `target` from oracle `i` with
probability at most `q i / |spec.range i|`. -/
theorem runRandom_single_target_hit_prob_le {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (i : ι) (target : spec.range i) {log : spec.Log}
    (hzero : ∀ t, ⟨⟨i, t⟩, target⟩ ∉ log) :
    (A.runRandom log).toOuterMeasure {y | ∃ t, ⟨⟨i, t⟩, target⟩ ∈ y.2} ≤
      (q i : ℝ≥0∞) / Fintype.card (spec.range i) := by
  let bad : spec.Log → (x : spec.Query) → Set (spec.range x.1) :=
    fun _ x => {r | ∃ h : x.1 = i, (h ▸ r) = target}
  let ε : ι → ℕ → ℝ≥0∞ := fun j _ => if j = i then (1 : ℝ≥0∞) / Fintype.card (spec.range j) else 0
  have hbad (l : spec.Log) (x : spec.Query) :
      (uniform (spec.range x.1)).toOuterMeasure (bad l x) ≤ ε x.1 (l.count x.1) := by
    obtain ⟨j, t⟩ := x
    by_cases hj : j = i
    · subst hj; rw [show bad l ⟨j, t⟩ = {target} by ext; simp [bad], uniform_apply_set]; simp [ε]
    · simp [bad, ε, hj]
  have hlogNo : ¬ log.Hits bad := by
    induction log with
    | nil => exact id
    | cons e rest ih =>
      obtain ⟨⟨j, x⟩, r⟩ := e
      rintro (⟨hj, hr⟩ | hrest)
      · subst hj; subst hr; exact hzero x List.mem_cons_self
      · exact ih (fun t ht => hzero t (List.mem_cons_of_mem _ ht)) hrest
  have hhits (l : spec.Log) (h : ∃ t, ⟨⟨i, t⟩, target⟩ ∈ l) : l.Hits bad := by
    induction l with
    | nil => obtain ⟨_, ht⟩ := h; cases ht
    | cons e rest ih =>
      obtain ⟨t, ht⟩ := h
      exact (List.mem_cons.mp ht).elim (fun h => by subst h; exact Or.inl ⟨rfl, rfl⟩)
        (fun ht' => Or.inr (ih ⟨t, ht'⟩))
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
  exact hx (Or.inl ⟨diversifiers j, hxe.symm⟩)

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

private theorem pure_checkNote_qb {T : XiphosTypes} (alg : XiphosAlg T)
    (ivkC : T.ClassicalIvk) (epk : T.Epk) (pt : T.Plaintext) (p : Prop) [Decidable p] :
    (if p then match alg.checkNote ivkC epk pt with
        | none => MultiOracleComp.pure (spec := xiphosOracleSpec T) U12Outcome.botStage2
        | some n => MultiOracleComp.pure (spec := xiphosOracleSpec T) (U12Outcome.note n)
      else MultiOracleComp.pure (spec := xiphosOracleSpec T) U12Outcome.botStage1).QueryBound
      (fun _ => 0) := by
  split_ifs
  · cases alg.checkNote ivkC epk pt <;> exact MultiOracleComp.QueryBound.pure _ _
  · exact MultiOracleComp.QueryBound.pure _ _

/-- `decapU12Game1Suffix` makes at most 1 query to `H_div`, `H_pk`, and `H_FO`. -/
theorem decapU12Game1Suffix_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) (m : T.Msg) (pt : T.Plaintext) :
    (decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).QueryBound
      (fun i => match i with | .H_div | .H_pk | .H_FO => 1 | _ => 0) := by
  dsimp only [decapU12Game1Suffix]
  cases findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
  | some _ =>
    refine (MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ => pure_checkNote_qb alg ivkC q.epk pt _).mono
      fun j => by cases j <;> simp [Function.update]
  | none =>
    refine (MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ =>
        MultiOracleComp.QueryBound.query fun _ => pure_checkNote_qb alg ivkC q.epk pt _).mono
      fun j => by cases j <;> simp [Function.update]

/-- `decapU12Game1Comp` satisfies `QueryBound decap1UnitBudget`. -/
theorem decapU12Game1Comp_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    (decapU12Game1Comp alg s pubKeys unpubSeed ivkC q).QueryBound decap1UnitBudget := by
  dsimp only [decapU12Game1Comp]
  let qsuf : XiphosOracleId → ℕ := fun i => match i with | .H_div | .H_pk | .H_FO => 1 | _ => 0
  refine (MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query (q := qsuf) fun kEnc => by
        cases alg.aeadDecrypt kEnc q.aeadCt with
        | none => exact MultiOracleComp.QueryBound.pure _ qsuf
        | some pt => exact decapU12Game1Suffix_queryBound alg s pubKeys unpubSeed ivkC q _ pt).mono
    fun j => by cases j <;> simp [Function.update, decap1UnitBudget, qsuf]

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
  | pure a _ _ => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i _ _ _ _ _ ih =>
    exact (MultiOracleComp.QueryBound.query ih).mono fun j => by
      cases i <;> cases j <;> simp [Function.update, ccaGame1Budget]
  | @decQuery dq _ _ _ _ ih =>
    dsimp only [compileCcaGame1]
    split_ifs
    · exact (ih .botStage1).mono fun j => by cases j <;> simp [ccaGame1Budget]
    · exact ((decapU12Game1Comp_queryBound alg s pubKeys unpubSeed ivkC dq).bind ih).mono
        fun j => by cases j <;> simp [decap1UnitBudget, ccaGame1Budget] <;> omega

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
  refine (MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
      compileCcaGame1_queryBound _ _ _ _ _ _ (A.queryBound _)).mono fun j => by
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
          (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) (fun _ => 0)).mono
      fun j => by cases j <;> simp [Function.update]

/-- `simDecapU12Comp` satisfies `QueryBound simDecapUnitBudget`. -/
theorem simDecapU12Comp_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (q : DecapQuery T) :
    (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog q).QueryBound simDecapUnitBudget := by
  dsimp only [simDecapU12Comp]
  cases findRecordedFo? alg pubKeys pubPkh q.ctX advFoLog with
  | none => exact MultiOracleComp.QueryBound.pure _ _
  | some _ =>
    refine (MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query (q := fun _ => 0) fun kEnc => by
        cases alg.aeadDecrypt kEnc q.aeadCt with
        | none => exact MultiOracleComp.QueryBound.pure _ _
        | some pt => exact pure_checkNote_qb alg ivkC q.epk pt _).mono
      fun j => by cases j <;> simp [Function.update, simDecapUnitBudget]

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
  | pure a _ _ => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i t _ _ _ _ ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      exact (MultiOracleComp.QueryBound.query fun r => ih r ((m, pkh, r) :: advFoLog)).mono
        fun j => by cases j <;> simp [Function.update, game2Budget]
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact (MultiOracleComp.QueryBound.query fun r => ih r advFoLog).mono
        fun j => by cases j <;> simp [Function.update, game2Budget]
  | @decQuery dq _ _ _ _ ih =>
    dsimp only [compileCcaGame2]
    split_ifs
    · exact (ih .botStage1 advFoLog).mono fun j => by cases j <;> simp [game2Budget]
    · exact ((simDecapU12Comp_queryBound alg pubKeys pubPkh ivkC advFoLog dq).bind
        fun out => ih out advFoLog).mono
        fun j => by cases j <;> simp [simDecapUnitBudget, game2Budget] <;> omega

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
  exact ((queryPubPkhFin_queryBound M view.pubKeys).bind fun pubPkh =>
    compileCcaGame2_queryBound alg _ pubPkh view.ivkC view.challenge (A.queryBound view) []).mono
    fun j => by cases j <;> simp [game2Budget]

/-- Computable Game 2 → Game 3 → Game 4 adapter producing a `Game2Adversary T M` from a single
`UnifiedCcaAdversary T M`. -/
def toGame2Adversary {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (A : UnifiedCcaAdversary T M) : Game2Adversary T M where
  run := toGame2Comp alg A
  q := game2Budget M A.qRO A.qD
  queryBound := toGame2Comp_queryBound alg A

/-! ## Challenge-ciphertext guard, forgery collector, and direct-hit detector -/

/-- Update the direct challenge-message hit bit on a single random-oracle query `(i, t)`. -/
private def chalHitUpdate {T : XiphosTypes} (mStar : T.Msg) (i : XiphosOracleId)
    (t : (xiphosOracleSpec T).domain i) (hit : Bool) : Bool :=
  match i, t with
  | .H_FO, (m, _) => hit || decide (m = mStar)
  | .H_ss, (m, _) => hit || decide (m = mStar)
  | _, _ => hit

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
  | pure _ qRO qD => exact CcaQueryBound.pure _ qRO qD
  | roQuery _ ih => exact CcaQueryBound.roQuery fun r => ih r acc
  | @decQuery dq _ _ _ _ ih =>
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

private theorem detectDirectChalHit_roQuery {T : XiphosTypes} {α : Type} (mStar : T.Msg)
    (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
    (k : (xiphosOracleSpec T).range i → CcaAdversary T α) (hit : Bool) :
    detectDirectChalHit mStar (.roQuery i t k) hit =
      .roQuery i t fun r => detectDirectChalHit mStar (k r) (chalHitUpdate mStar i t hit) := by
  cases i <;> rfl

/-- `detectDirectChalHit` preserves `CcaQueryBound`. -/
theorem detectDirectChalHit_queryBound {T : XiphosTypes} {α : Type} (mStar : T.Msg)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (hit : Bool) :
    CcaQueryBound (detectDirectChalHit mStar A hit) qRO qD := by
  induction hq generalizing hit with
  | pure _ qRO qD => exact CcaQueryBound.pure hit qRO qD
  | @roQuery i t k _ _ _ ih =>
    rw [detectDirectChalHit_roQuery]
    exact CcaQueryBound.roQuery fun r => ih r (chalHitUpdate mStar i t hit)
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
  refine pmfDist_bind_const_le _ _ _ fun s =>
    pmfDist_bind_const_le _ _ _ fun rho =>
      pmfDist_bind_const_le _ _ _ fun unpubSeed =>
        pmfDist_bind_const_le _ _ _ fun mStar => ?_
  have h := game01_hop_prob_le (toGame01Comp_queryBound ucfg s rho unpubSeed mStar b A)
    (initLog01 ucfg.cfg.diversifiers rho)
    (initLog01_outside_badKeys ucfg.cfg.diversifiers rho) ({true} : Set Bool)
  simpa [game01Budget, Nat.cast_add, add_assoc] using pmfDist_le_of_outerMeasure' _ _ h.1 h.2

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
  refine (game23_hop_prob_le ucfg.cfg A2 b).trans
    ((add_le_add_left (mKey_listOwCpa_prob_le ucfg.cfg.pke (game23OwCpaAdversary ucfg.cfg A2 b))
      _).trans ?_)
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

private theorem pkLog_nodupKeys {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (hinj : Function.Injective pks) :
    (pkLog pks pkhs).NodupKeys := by
  rw [List.NodupKeys, pkLog, List.keys, List.map_map]
  exact List.Nodup.map (fun _ _ h => hinj (eq_of_heq (Sigma.mk.inj h).2)) (List.nodup_finRange m)

private theorem pkLog_dlookup_self {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (hinj : Function.Injective pks) (j : Fin m) :
    (pkLog pks pkhs).dlookup ⟨.H_pk, pks j⟩ = some (pkhs j) :=
  Option.mem_def.mp (List.mem_dlookup (pkLog_nodupKeys pks pkhs hinj)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

private theorem pkLog_dlookup_none {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (x : (xiphosOracleSpec T).Query)
    (hx : ∀ j : Fin m, x ≠ ⟨.H_pk, pks j⟩) :
    (pkLog pks pkhs).dlookup x = none := by
  rw [List.dlookup_eq_none]
  rintro hmem
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  exact hx j hxe.symm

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
    ext b; rw [PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [uniform_apply]; rfl
    · intro f _ hf; exact absurd (funext fun i => Fin.elim0 i) hf
    · intro h; exact absurd (Finset.mem_univ _) h
  | m + 1, pks, hinj, log, hdisj, cont => by
    have hinjInit : Function.Injective (Fin.init pks) := fun _ _ h => Fin.castSucc_injective m (hinj h)
    have hbind : (queryPubPkhFin (m + 1) pks >>= cont) =
        .query .H_pk (pks (Fin.last m)) fun pkhLast =>
          queryPubPkhFin m (Fin.init pks) >>= fun pkhInit =>
            cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) := by
      dsimp only [queryPubPkhFin, Bind.bind, MultiOracleComp.bind]
      congr 1; funext pkhLast
      have hassoc : ∀ (c : MultiOracleComp (xiphosOracleSpec T) (Fin m → T.PkHash))
          (f : (Fin m → T.PkHash) → Fin (m + 1) → T.PkHash)
          (g : (Fin (m + 1) → T.PkHash) → MultiOracleComp (xiphosOracleSpec T) Bool),
          (c.bind fun x => MultiOracleComp.pure (f x)).bind g = c.bind fun x => g (f x) := by
        intro c f g; induction c with
        | pure _ => rfl
        | query _ _ _ ih => dsimp only [MultiOracleComp.bind]; congr 1; funext r; exact ih r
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
            ⟨.H_pk, pks (Fin.last m)⟩ := fun h =>
          (Fin.castSucc_lt_last j).ne (hinj (eq_of_heq (Sigma.mk.inj h).2))
        simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]; exact hdisj j.castSucc
      rw [queryPubPkhFin_runRandom_bind_eq m (Fin.init pks) hinjInit _ hdisj']
      refine congrArg ((uniform (Fin m → T.PkHash)).bind ·) (funext fun pkhInit =>
        runRandom_fst_congr _ fun x => ?_)
      rw [dlookup_append_eq (l₁ := pkLog _ _), dlookup_append_eq (l₁ := pkLog _ _)]
      by_cases hlast : x = ⟨.H_pk, pks (Fin.last m)⟩
      · subst hlast
        have hnotInit : ∀ j : Fin m, (⟨.H_pk, pks (Fin.last m)⟩ : (xiphosOracleSpec T).Query) ≠
            ⟨.H_pk, Fin.init pks j⟩ := fun j h =>
          (Fin.castSucc_lt_last j).ne (hinj (eq_of_heq (Sigma.mk.inj h).2).symm)
        rw [pkLog_dlookup_none _ _ _ hnotInit, List.dlookup_cons_eq,
          pkLog_dlookup_self pks _ hinj (Fin.last m)]
        simp [Fin.snoc_last]
      · by_cases hex : ∃ j : Fin m, x = ⟨.H_pk, Fin.init pks j⟩
        · obtain ⟨j, rfl⟩ := hex
          rw [pkLog_dlookup_self (Fin.init pks) pkhInit hinjInit j,
            show Fin.init pks j = pks j.castSucc from rfl,
            pkLog_dlookup_self pks (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) hinj j.castSucc]
          simp [Fin.snoc_castSucc]
        · have hnotInit : ∀ j : Fin m, x ≠ ⟨.H_pk, Fin.init pks j⟩ := fun j h => hex ⟨j, h⟩
          rw [pkLog_dlookup_none _ _ _ hnotInit,
            pkLog_dlookup_none _ _ _ (fun j => Fin.lastCases hlast hnotInit j)]
          simp only [List.dlookup, Ne.symm hlast, ↓reduceDIte]
    simp_rw [hstep]
    rw [PMF.bind_comm]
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
    rw [hsnoc, ← uniform_fin_succ_split (M := m) (α := T.PkHash), PMF.bind_map]
    refine congrArg ((uniform (Fin (m + 1) → T.PkHash)).bind ·) (funext fun pubPkh => ?_)
    have heq : Fin.snoc (α := fun _ => T.PkHash) (Fin.init pubPkh) (pubPkh (Fin.last m)) = pubPkh :=
      funext fun j => Fin.lastCases (by simp [Fin.snoc_last]) (by intro _; simp [Fin.snoc_castSucc, Fin.init]) j
    dsimp only [Function.comp_def]; rw [heq]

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
  refine congrArg _ (funext fun s => congrArg _ (funext fun rho => ?_))
  rw [PMF.bind_comm (uniform T.Seed) (uniform T.Msg)]
  refine congrArg _ (funext fun mStar => ?_)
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
    refine congrArg _ (funext fun pkhStar => congrArg _ (funext fun rStar =>
      congrArg _ (funext fun cthStar => congrArg _ (funext fun ssStar =>
        congrArg _ (funext fun kStar => runRandom_fst_congr _ fun ⟨i, t⟩ => ?_)))))
    have hpkEq := ucfg.encodePk_roundProd s (rho ucfg.cfg.challengeIdx)
    cases i with
    | H_pk =>
      simp only [Game234Config.game2Log, Game234Config.game25Log, Game234Config.pubLog]
      rw [hpkEq]
      by_cases ht : ucfg.cfg.alg.derivePk s (rho ucfg.cfg.challengeIdx) = t
      · subst ht; simp [List.dlookup]
      · simp [List.dlookup, ht]
    | H_div | H_ct | H_ss | H_fb | H_FO | H_KDF =>
      simp [Game234Config.game2Log, Game234Config.game25Log, Game234Config.pubLog,
        List.dlookup, hpkEq]
  simp_rw [hinner]
  rw [PMF.bind_comm (uniform T.Seed) (uniform T.PkHash)]
  calc ((uniform T.PkHash).bind fun _ => (uniform T.Seed).bind fun _ => (uniform T.FoRand).bind fun _ => _)
      = ((uniform T.PkHash).bind fun _ => (uniform T.FoRand).bind fun _ => (uniform T.Seed).bind fun _ => _) :=
        congrArg _ (funext fun _ => PMF.bind_comm (uniform T.Seed) (uniform T.FoRand) _)
    _ = ((uniform T.FoRand).bind fun _ => (uniform T.PkHash).bind fun _ => (uniform T.Seed).bind fun _ => _) :=
        PMF.bind_comm (uniform T.PkHash) (uniform T.FoRand) _
    _ = _ :=
        congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          (PMF.bind_comm (uniform T.Seed) (uniform T.CtHash) _).trans
            (congrArg _ (funext fun _ =>
              (PMF.bind_comm (uniform T.Seed) (uniform T.SharedSecret) _).trans
                (congrArg _ (funext fun _ => PMF.bind_comm (uniform T.Seed) (uniform T.AeadKey) _))))))

/-! ## Challenge-FO-skipping Game 1 compiler and shared hit characterization -/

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
  | some _ =>
    refine (MultiOracleComp.QueryBound.query (q := fun i => if i = .H_FO then 1 else 0)
      fun _ => by
        split_ifs
        · exact MultiOracleComp.QueryBound.pure _ _
        · exact (MultiOracleComp.QueryBound.query (q := fun _ => 0)
            fun _ => pure_checkNote_qb alg ivkC q.epk pt _).mono
            fun j => by cases j <;> simp [Function.update]).mono
      fun j => by cases j <;> simp [Function.update]
  | none =>
    refine (MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ => pure_checkNote_qb alg ivkC q.epk pt _).mono
      fun j => by cases j <;> simp [Function.update]

/-- `decapU12Game1CompSkipChalFo` satisfies `QueryBound decap1UnitBudget`. -/
theorem decapU12Game1CompSkipChalFo_queryBound {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challengeIdx : Fin M) (mStar : T.Msg) (q : DecapQuery T) :
    (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar q).QueryBound
      decap1UnitBudget := by
  dsimp only [decapU12Game1CompSkipChalFo]
  let qsuf : XiphosOracleId → ℕ := fun i => match i with | .H_div | .H_pk | .H_FO => 1 | _ => 0
  refine (MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query (q := qsuf) fun kEnc => by
      cases alg.aeadDecrypt kEnc q.aeadCt with
      | none => exact MultiOracleComp.QueryBound.pure _ qsuf
      | some pt => exact decapU12Game1SuffixSkipChalFo_queryBound _ _ _ _ _ _ _ _ _ pt).mono
    fun j => by cases j <;> simp [Function.update, decap1UnitBudget, qsuf]

/-- `compileCcaGame1SkipChalFo` satisfies `QueryBound (ccaGame1Budget qRO qD)`. -/
theorem compileCcaGame1SkipChalFo_queryBound {T : XiphosTypes} {M : ℕ} {α : Type}
    (alg : XiphosAlg T) (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) :
    (compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar A).QueryBound
      (ccaGame1Budget qRO qD) := by
  induction hq with
  | pure a _ _ => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i _ _ _ _ _ ih =>
    exact (MultiOracleComp.QueryBound.query ih).mono fun j => by
      cases i <;> cases j <;> simp [Function.update, ccaGame1Budget]
  | @decQuery dq _ _ _ _ ih =>
    dsimp only [compileCcaGame1SkipChalFo]
    split_ifs
    · exact (ih .botStage1).mono fun j => by cases j <;> simp [ccaGame1Budget]
    · exact ((decapU12Game1CompSkipChalFo_queryBound alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq).bind ih).mono
        fun j => by cases j <;> simp [decap1UnitBudget, ccaGame1Budget] <;> omega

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
  have hstep (i : XiphosOracleId) (hni : i ≠ .H_pk ∧ i ≠ .H_FO)
      (t : (xiphosOracleSpec T).domain i)
      (k₁ k₂ : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note))
      (l : (xiphosOracleSpec T).Log)
      (hpk' : l.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar)
      (hfo' : l.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar)
      (hk : ∀ r l', l'.dlookup ⟨.H_pk, (pubKeys challengeIdx).2⟩ = some pkhStar →
        l'.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar →
        (k₁ r).runRandom l' = (k₂ r).runRandom l') :
      (MultiOracleComp.query i t k₁).runRandom l = (MultiOracleComp.query i t k₂).runRandom l := by
    simp only [MultiOracleComp.runRandom]
    cases l.dlookup ⟨i, t⟩ with
    | some r => exact hk r l hpk' hfo'
    | none =>
      refine congrArg ((uniform _).bind ·) (funext fun r => hk r _ ?_ ?_)
      · rw [List.dlookup_cons_ne _ _ (by intro h; cases h; exact hni.1 rfl), hpk']
      · rw [List.dlookup_cons_ne _ _ (by intro h; cases h; exact hni.2 rfl), hfo']
  dsimp only [decapU12Game1Comp, decapU12Game1CompSkipChalFo]
  refine hstep .H_ct ⟨by decide, by decide⟩ _ _ _ log hpk hfo fun _ l1 hpk1 hfo1 =>
    hstep .H_ss ⟨by decide, by decide⟩ _ _ _ l1 hpk1 hfo1 fun _ l2 hpk2 hfo2 =>
      hstep .H_KDF ⟨by decide, by decide⟩ _ _ _ l2 hpk2 hfo2 fun kEnc l3 hpk3 hfo3 => ?_
  cases alg.aeadDecrypt kEnc q.aeadCt with
  | none => rfl
  | some pt =>
    dsimp only [decapU12Game1Suffix, decapU12Game1SuffixSkipChalFo]
    cases findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
    | none => rfl
    | some jh =>
      obtain ⟨j, _⟩ := jh
      by_cases hcond : alg.pkeDecrypt s q.ctX = mStar ∧ j = challengeIdx
      · obtain ⟨hm, rfl⟩ := hcond
        simp [hm, MultiOracleComp.runRandom, hpk3, hfo3, hneCt]
      · simp only [ite_eq_right hcond]; rfl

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
  | pure _ _ _ =>
    simp only [guardCtStarCollect, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    have := (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).1).2
    subst this; exact Nat.le_add_right _ _
  | roQuery _ ih =>
    simp only [guardCtStarCollect, compileCcaGame1SkipChalFo] at h
    obtain ⟨r, _, hr, _, _, _⟩ := runRandom_query_step h
    exact ih r hr
  | @decQuery dq _ _ _ _ ih =>
    simp only [guardCtStarCollect] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      have hle := ih .botStage1 h
      split_ifs at hle <;> simp_all <;> omega
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo,
        show dq ≠ challenge from fun heq => hct (congrArg DecapQuery.ctX heq)] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at h
      obtain ⟨⟨dout, _⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hle := ih dout h2; omega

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

private theorem guardCtStarTrack_roQuery {T : XiphosTypes} (challenge : DecapQuery T)
    (mStar : T.Msg) (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
    (k : (xiphosOracleSpec T).range i → CcaAdversary T Bool) (acc : List T.AeadCt) (hit : Bool) :
    guardCtStarTrack challenge mStar (.roQuery i t k) acc hit =
      .roQuery i t fun r =>
        guardCtStarTrack challenge mStar (k r) acc (chalHitUpdate mStar i t hit) := by
  cases i <;> rfl

/-- `guardCtStarTrack` preserves `CcaQueryBound`. -/
theorem guardCtStarTrack_queryBound {T : XiphosTypes} (challenge : DecapQuery T) (mStar : T.Msg)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (acc : List T.AeadCt) (hit : Bool) :
    CcaQueryBound (guardCtStarTrack challenge mStar A acc hit) qRO qD := by
  induction hq generalizing acc hit with
  | pure _ qRO qD => exact CcaQueryBound.pure _ qRO qD
  | @roQuery i t _ _ _ _ ih =>
    rw [guardCtStarTrack_roQuery]
    exact CcaQueryBound.roQuery fun r => ih r acc (chalHitUpdate mStar i t hit)
  | @decQuery dq _ _ _ _ ih =>
    dsimp only [guardCtStarTrack]
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte]
      exact (ih .botStage1 _ hit).mono (fun _ => le_rfl) (Nat.le_succ _)
    · simp only [hct, ↓reduceIte]
      exact CcaQueryBound.decQuery fun out => ih out acc hit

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
  | pure _ =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    have := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).1).2).1
    subst this; exact List.Subset.refl _
  | roQuery i t k ih =>
    rw [guardCtStarTrack_roQuery, compileCcaGame1SkipChalFo] at h
    obtain ⟨r, _, hr, _, _, _⟩ := runRandom_query_step h
    exact ih r hr
  | decQuery dq _ ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      have hsub := ih .botStage1 h
      split_ifs at hsub
      · exact List.Subset.trans (List.subset_cons_self _ _) hsub
      · exact hsub
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo,
        show dq ≠ challenge from fun heq => hct (congrArg DecapQuery.ctX heq)] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at h
      obtain ⟨⟨dout, _⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih dout h2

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
  | pure _ _ _ =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    have := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).1).2).1
    subst this; exact Nat.le_add_right _ _
  | roQuery _ ih =>
    rw [guardCtStarTrack_roQuery, compileCcaGame1SkipChalFo] at h
    obtain ⟨r, _, hr, _, _, _⟩ := runRandom_query_step h
    exact ih r hr
  | @decQuery dq _ _ _ _ ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      have hle := ih .botStage1 h
      split_ifs at hle <;> simp_all <;> omega
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo,
        show dq ≠ challenge from fun heq => hct (congrArg DecapQuery.ctX heq)] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at h
      obtain ⟨⟨dout, _⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hle := ih dout h2; omega

/-- Helper bounding `Pr[k ← U; aeadDecrypt k c isSome] ≤ ε_aead` over a decryption suffix. -/
private theorem aead_randomKey_bad_le {T : XiphosTypes} (alg : XiphosAlg T)
    (c : T.AeadCt) {ε_aead : ℝ≥0∞}
    (hAead : (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (cont : T.AeadKey → T.Plaintext → MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note))
    (log : (xiphosOracleSpec T).Log) (q : (xiphosOracleSpec T).domain .H_KDF) :
    ((uniform T.AeadKey).bind fun kEnc =>
      ((match alg.aeadDecrypt kEnc c with
        | none => MultiOracleComp.pure U12Outcome.botStage1
        | some pt => cont kEnc pt).runRandom (⟨⟨.H_KDF, q⟩, kEnc⟩ :: log))).toOuterMeasure
      {y | y.1 ≠ U12Outcome.botStage1} ≤ ε_aead := by
  rw [PMF.toOuterMeasure_bind_apply]
  refine (ENNReal.tsum_le_tsum fun kEnc => ?_).trans
    ((PMF.toOuterMeasure_apply ..).symm.le.trans hAead)
  cases ha : alg.aeadDecrypt kEnc c with
  | none => simp [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
  | some pt =>
    rw [Set.indicator_of_mem (show kEnc ∈ {k | (alg.aeadDecrypt k c).isSome} by simp [ha])]
    calc (uniform T.AeadKey) kEnc * _ ≤ (uniform T.AeadKey) kEnc * 1 := by
          gcongr; exact pmf_toOuterMeasure_le_one _ _
      _ = (uniform T.AeadKey) kEnc := mul_one _

/-- **Piece A (`guardCtStar_game1_fixed_le`).** On any `log` containing the five challenge entries
and assuming `alg.pkeDecrypt s challenge.ctX = mStar` (no DFR on `ct*`), replacing
`compileCcaGame1 ... A` with `compileCcaGame1SkipChalFo ... (guardCtStarTrack ... A acc hit)`
changes the probability of any event `E : Set Bool` by at most:
`Pr[HasForgeHit] + Pr[HasOtherKdfSsHit] + qD * ε_aead` (both directions), measured on the guarded
run! -/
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
  | pure _ _ _ =>
    simp only [guardCtStarTrack, compileCcaGame1, compileCcaGame1SkipChalFo,
      MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right (le_add_right (le_add_right le_rfl)),
      le_add_right (le_add_right (le_add_right le_rfl))⟩
  | @roQuery i t k _ _ _ ih =>
    have hcomp2 : compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit) =
        .query i t fun r => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
          challengeIdx mStar (guardCtStarTrack challenge mStar (k r) acc (chalHitUpdate mStar i t hit)) := by
      rw [guardCtStarTrack_roQuery]; rfl
    by_cases hbadK : ∃ ec ep, (ec, ep) ≠ (alg.kaAgree ivkC challenge.epk, challenge.epk) ∧
        (⟨i, t⟩ : (xiphosOracleSpec T).Query) = ⟨.H_KDF, (ec, ep, ssStar)⟩
    · obtain ⟨ec, ep, hne, hqEq⟩ := hbadK
      have hone : ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx
          mStar (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit)).runRandom
          log).toOuterMeasure
          {y | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2} = 1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff]
        rintro ⟨_, log'⟩ hsupp
        rw [hcomp2] at hsupp
        obtain ⟨r0, _, h1, hrm, _, _⟩ := runRandom_query_step hsupp
        have hmemLog : ⟨i, t⟩ ∈ log'.keys := List.mem_keys_of_mem (runRandom_log_subset h1 hrm)
        exact ⟨ec, ep, hne, hqEq ▸ hmemLog⟩
      exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _) (pmf_toOuterMeasure_le_one _ _)
        (Or.inr hone)
    · rw [hcomp2]; simp only [compileCcaGame1, MultiOracleComp.runRandom]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r => exact ih r hpk hfo hct hss hkdf hnoKdf
      | none =>
        refine two_dirs_bind_le (uniform _) _ _ _ _ _ _ _ _ _ fun r _ => ?_
        have hpres {k : (xiphosOracleSpec T).Query} {v : (xiphosOracleSpec T).range k.1}
            (hk : log.dlookup k = some v) : (⟨⟨i, t⟩, r⟩ :: log).dlookup k = some v := by
          have hne : k ≠ ⟨i, t⟩ := by rintro rfl; rw [hk] at hlook; cases hlook
          simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]; exact hk
        exact ih r (hpres hpk) (hpres hfo) (hpres hct) (hpres hss) (hpres hkdf)
          fun ⟨ec, ep, hne, hm⟩ =>
            (List.mem_cons.mp hm).elim (fun h => hbadK ⟨ec, ep, hne, h.symm⟩)
              (fun h => hnoKdf ⟨ec, ep, hne, h⟩)
  | @decQuery dq k _ qD _ ih =>
    have hcastD : ((qD + 1 : ℕ) : ℝ≥0∞) * ε_aead = (qD : ℝ≥0∞) * ε_aead + ε_aead := by
      push_cast; ring
    by_cases hch : dq = challenge
    · rw [hch]; simp only [guardCtStarTrack, compileCcaGame1, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
      have h := ih .botStage1 (acc := acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf; rw [hcastD]
      exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
        h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
    · by_cases hctQ : dq.ctX = challenge.ctX
      · simp only [compileCcaGame1, hch, ↓reduceIte, guardCtStarTrack, hctQ]
        by_cases hep : dq.epk = challenge.epk
        · have haeadNe : dq.aeadCt ≠ challenge.aeadCt := fun hEq => hch (by cases dq; cases challenge; simp_all)
          have hcondTrue : (dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt) = True := by
            simp [hep, haeadNe]
          simp only [hcondTrue, ite_eq_left trivial]
          cases haeadDec : alg.aeadDecrypt kStar dq.aeadCt with
          | none =>
            have hdecapPure : (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log =
                PMF.pure (.botStage1, log) := by
              simp only [decapU12Game1Comp, hctQ, hep, hdec, MultiOracleComp.runRandom,
                hct, hss, hkdf, haeadDec]
            rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq), hdecapPure,
              PMF.pure_bind]
            have h := ih .botStage1 (acc := dq.aeadCt :: acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf; rw [hcastD]
            exact ⟨h.1.trans (add_le_add le_rfl (le_add_right le_rfl)),
              h.2.trans (add_le_add le_rfl (le_add_right le_rfl))⟩
          | some _ =>
            have hone : ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                  (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} = 1 := by
              rw [PMF.toOuterMeasure_apply_eq_one_iff]
              rintro ⟨⟨_, L, _⟩, _⟩ hsupp
              exact ⟨dq.aeadCt, guardCtStarTrack_acc_subset alg s pubKeys unpubSeed ivkC challenge
                challengeIdx mStar (k .botStage1) hsupp List.mem_cons_self, haeadNe, by simp [haeadDec]⟩
            have hle1 : ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom log).toOuterMeasure
                {y | y.1 ∈ E} ≤ 1 :=
              pmf_toOuterMeasure_le_one _ _
            have hle2 : ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                  (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure {y | y.1.1 ∈ E} ≤ 1 :=
              pmf_toOuterMeasure_le_one _ _
            have h1 := calc
              ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                  compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom log).toOuterMeasure
                  {y | y.1 ∈ E}
                  ≤ 1 := hle1
              _ = ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} := hone.symm
              _ ≤ ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure {y | y.1.1 ∈ E} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} := le_add_self
              _ ≤ ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure {y | y.1.1 ∈ E} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2} :=
                le_add_right le_rfl
              _ ≤ ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure {y | y.1.1 ∈ E} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2} +
                  ((qD : ℝ≥0∞) * ε_aead + ε_aead) := le_add_right le_rfl
            have h2 := calc
              ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                  challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                    (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure {y | y.1.1 ∈ E}
                  ≤ 1 := hle2
              _ = ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} := hone.symm
              _ ≤ ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                    compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom log).toOuterMeasure
                    {y | y.1 ∈ E} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} := le_add_self
              _ ≤ ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                    compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom log).toOuterMeasure
                    {y | y.1 ∈ E} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2} :=
                le_add_right le_rfl
              _ ≤ ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                    compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom log).toOuterMeasure
                    {y | y.1 ∈ E} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasForgeHit alg kStar challenge.aeadCt y.1.2.1} +
                  ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                    challengeIdx mStar (guardCtStarTrack challenge mStar (k .botStage1)
                      (dq.aeadCt :: acc) hit)).runRandom log).toOuterMeasure
                    {y | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2} +
                  ((qD : ℝ≥0∞) * ε_aead + ε_aead) := le_add_right le_rfl
            rw [hcastD]; exact ⟨h1, h2⟩
        · simp only [hep, false_and, ↓reduceIte]
          have hdiff := runRandom_bind_diff_le
            (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq) .botStage1
            (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)) log E
          have hkdfNone : log.dlookup ⟨.H_KDF, (alg.kaAgree ivkC dq.epk, dq.epk, ssStar)⟩ = none :=
            List.dlookup_eq_none.mpr fun hm => hnoKdf ⟨alg.kaAgree ivkC dq.epk, dq.epk,
              fun heq => hep (Prod.mk.inj heq).2, hm⟩
          have hbadDec : ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).toOuterMeasure
              {y | y.1 ≠ .botStage1} ≤ ε_aead := by
            simp only [decapU12Game1Comp, hctQ, hdec, MultiOracleComp.runRandom, hct, hss, hkdfNone]
            exact aead_randomKey_bad_le alg dq.aeadCt (hAead dq.aeadCt) _ log _
          have hih := ih .botStage1 (acc := acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf
          rw [hcastD]
          exact ⟨(hdiff.1.trans (add_le_add hih.1 hbadDec)).trans_eq (by ac_rfl),
            (hih.2.trans (add_le_add (add_le_add (add_le_add
              (hdiff.2.trans (add_le_add le_rfl hbadDec)) le_rfl) le_rfl) le_rfl)).trans_eq (by ac_rfl)⟩
      · simp only [compileCcaGame1, hch, ↓reduceIte, guardCtStarTrack, hctQ,
          compileCcaGame1SkipChalFo]
        rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq),
          runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
            mStar dq),
          decapU12Game1Comp_eq_skipChalFo_on_game2Log alg s pubKeys unpubSeed ivkC challengeIdx
            mStar pkhStar rStar dq (by rwa [← hctEq]) log hpk hfo]
        refine two_dirs_bind_le _ _ _ _ _ _ _ _ _ _ fun y hy => ?_
        by_cases hk1 : HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2
        · obtain ⟨ec, ep, hne, hm⟩ := hk1
          have hone : ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
              challengeIdx mStar (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom
              y.2).toOuterMeasure
              {z | HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar z.2} = 1 := by
            rw [PMF.toOuterMeasure_apply_eq_one_iff]
            rintro ⟨_, _⟩ hsupp
            obtain ⟨v, hv⟩ := List.mem_keys.mp hm
            exact ⟨ec, ep, hne, List.mem_keys_of_mem (runRandom_log_subset hsupp hv)⟩
          exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _)
            (pmf_toOuterMeasure_le_one _ _) (Or.inr hone)
        · have h := ih y.1 (acc := acc) (hit := hit) (dlookup_of_runRandom_support hy hpk)
            (dlookup_of_runRandom_support hy hfo) (dlookup_of_runRandom_support hy hct)
            (dlookup_of_runRandom_support hy hss) (dlookup_of_runRandom_support hy hkdf) hk1
          rw [hcastD]
          exact ⟨h.1.trans (add_le_add le_rfl (le_add_right le_rfl)),
            h.2.trans (add_le_add le_rfl (le_add_right le_rfl))⟩

/-! ## Piece B: Shared suffix characterization and `SkipChalFo ↔ Game1` on `pubLog` -/

private theorem guardCtStarTrack_hit_true_gen {T : XiphosTypes}
    (comp : ∀ {β}, CcaAdversary T β → MultiOracleComp (xiphosOracleSpec T) β)
    (hPure : ∀ {β} (b : β), comp (.pure b) = .pure b)
    (hRo : ∀ {β} i t (k : _ → CcaAdversary T β), comp (.roQuery i t k) = .query i t fun r => comp (k r))
    (hDec : ∀ {β} dq (k : U12Outcome T.Note → CcaAdversary T β) (log : (xiphosOracleSpec T).Log)
      (out : β) (log' : (xiphosOracleSpec T).Log),
      (out, log') ∈ ((comp (.decQuery dq k)).runRandom log).support →
      ∃ dout l1, (out, log') ∈ ((comp (k dout)).runRandom l1).support)
    (challenge : DecapQuery T) (mStar : T.Msg)
    (A : CcaAdversary T Bool) {acc L : List T.AeadCt} {out hit' : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((comp (guardCtStarTrack challenge mStar A acc true)).runRandom log).support) :
    hit' = true := by
  induction A generalizing acc log with
  | pure _ =>
    simp only [guardCtStarTrack, hPure, MultiOracleComp.runRandom] at h
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).1).2).2
  | roQuery i t _ ih =>
    rw [guardCtStarTrack_roQuery, hRo] at h
    have htrue : chalHitUpdate mStar i t true = true := by cases i <;> simp [chalHitUpdate]
    rw [htrue] at h
    obtain ⟨r, _, h1, _, _, _⟩ := runRandom_query_step h
    exact ih r h1
  | decQuery dq _ ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h; exact ih .botStage1 h
    · simp only [hct, ↓reduceIte] at h
      obtain ⟨dout, _, h2⟩ := hDec dq _ log _ _ h
      exact ih dout h2

private theorem guardCtStarTrack_skipChalFo_hit_true {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    (A : CcaAdversary T Bool) {acc L : List T.AeadCt} {out hit' : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar A acc true)).runRandom log).support) :
    hit' = true :=
  guardCtStarTrack_hit_true_gen
    (fun X => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar X)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun dq _ log _ _ h => by
      simp only [compileCcaGame1SkipChalFo] at h
      by_cases hc : dq = challenge
      · simp only [hc, ↓reduceIte] at h; exact ⟨.botStage1, log, h⟩
      · simp only [hc, ↓reduceIte] at h
        rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
          mStar dq)] at h
        obtain ⟨⟨dout, l1⟩, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        exact ⟨dout, l1, h2⟩)
    challenge mStar A h

private theorem guardCtStarTrack_game1_hit_true {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (mStar : T.Msg)
    (A : CcaAdversary T Bool) {acc L : List T.AeadCt} {out hit' : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
        (guardCtStarTrack challenge mStar A acc true)).runRandom log).support) :
    hit' = true :=
  guardCtStarTrack_hit_true_gen
    (fun X => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge X)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun dq _ log _ _ h => by
      simp only [compileCcaGame1] at h
      by_cases hc : dq = challenge
      · simp only [hc, ↓reduceIte] at h; exact ⟨.botStage1, log, h⟩
      · simp only [hc, ↓reduceIte] at h
        rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq)] at h
        obtain ⟨⟨dout, l1⟩, _, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        exact ⟨dout, l1, h2⟩)
    challenge mStar A h

/-- Shared deterministic suffix lemma: if `decapU12Game1SuffixSkipChalFo` introduces a fresh
`H_FO(mStar, pkhStar)` entry (from a log containing `H_pk(pk*) ↦ pkh*` and no `H_FO(mStar, pkh*)`)
or an `H_ss(mStar, cthStar)` entry (when absent), the output log exhibits an `H_pk` collision or
an `H_div` hit on `rho challengeIdx`. Used by both `decapU12Game1CompSkipChalFo_chalMsgHit_cases`
and `skipChalFo_vs_game1_on_pubLog_le`. -/
private theorem suffixSkipChalFo_newFo_forces_badLog {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (rho : Fin M → T.Seed) (hinjRho : Function.Injective rho)
    (pubKeys : Fin M → T.Div × T.Pk) (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rho j))
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (challengeIdx : Fin M)
    (mStar : T.Msg) (pkhStar : T.PkHash) (dq : DecapQuery T) (m : T.Msg) (pt : T.Plaintext)
    {l0 l1 : (xiphosOracleSpec T).Log} {out : U12Outcome T.Note}
    (hmemPk : ⟨⟨.H_pk, (pubKeys challengeIdx).2⟩, pkhStar⟩ ∈ l0)
    (hnoFo : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ l0.keys)
    (hsupp : (out, l1) ∈
      ((decapU12Game1SuffixSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq m pt).runRandom
        l0).support)
    (hnewFo : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ l1.keys) :
    l1.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ l1 := by
  dsimp only [decapU12Game1SuffixSkipChalFo] at hsupp
  cases hfind : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
  | some jh =>
    obtain ⟨j, _⟩ := jh
    rw [hfind] at hsupp; dsimp only at hsupp
    obtain ⟨pkhJ, la, ha, hpkJMem, hsubA, hnewA⟩ := runRandom_query_step hsupp
    have hnoA : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ la.keys := fun hm => by
      obtain ⟨v, hv⟩ := List.mem_keys.mp hm
      exact (hnewA _ hv).elim (fun h => hnoFo (List.mem_keys_of_mem h)) (fun h => by cases h)
    by_cases hskip : m = mStar ∧ j = challengeIdx
    · rw [ite_eq_left hskip] at ha
      simp only [MultiOracleComp.runRandom] at ha
      have hl := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp ha)).2
      exact absurd (hl ▸ hnewFo) hnoA
    · rw [ite_eq_right hskip] at ha
      obtain ⟨_, lb, hb, -, hsubB, hnewB⟩ := runRandom_query_step ha
      have hlb : l1 = lb := pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hb
      subst hlb
      obtain ⟨v, hv⟩ := List.mem_keys.mp hnewFo
      rcases hnewB _ hv with hva | heq
      · exact absurd (List.mem_keys_of_mem hva) hnoA
      · obtain ⟨hmEq, hpkhEq⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm)
        have hpkNe : (pubKeys j).2 ≠ (pubKeys challengeIdx).2 := fun hpkEq =>
          hskip ⟨hmEq, hinjRho (by simpa [hpub, alg.pkSeed_derivePk] using congrArg alg.pkSeed hpkEq)⟩
        exact Or.inl ⟨(pubKeys j).2, (pubKeys challengeIdx).2, pkhStar, hpkNe,
          hpkhEq ▸ hsubB hpkJMem, hsubB (hsubA hmemPk)⟩
  | none =>
    rw [hfind] at hsupp; dsimp only at hsupp
    obtain ⟨rhoD, la, ha, hdivMem, hsubA, hnewA⟩ := runRandom_query_step hsupp
    obtain ⟨pkhD, lb, hb, hpkDMem, hsubB, hnewB⟩ := runRandom_query_step ha
    obtain ⟨_, lc, hc, -, hsubC, hnewC⟩ := runRandom_query_step hb
    have hlc : l1 = lc := pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hc
    subst hlc
    have hnoB : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ lb.keys := fun hm => by
      obtain ⟨v, hv⟩ := List.mem_keys.mp hm
      rcases hnewB _ hv with hva | heqB
      · exact (hnewA _ hva).elim (fun h => hnoFo (List.mem_keys_of_mem h)) (fun h => by cases h)
      · cases heqB
    obtain ⟨v, hv⟩ := List.mem_keys.mp hnewFo
    rcases hnewC _ hv with hvb | heq
    · exact absurd (List.mem_keys_of_mem hvb) hnoB
    · have hpkhEq : pkhD = pkhStar :=
        (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst heq)).2.symm)).2
      by_cases hpkEq : alg.derivePk s rhoD = (pubKeys challengeIdx).2
      · have hrhoEq : rhoD = rho challengeIdx := by
          simpa [hpub, alg.pkSeed_derivePk] using congrArg alg.pkSeed hpkEq
        exact Or.inr ⟨(unpubSeed, alg.extractDiv pt), hrhoEq ▸ hsubC (hsubB hdivMem)⟩
      · exact Or.inl ⟨alg.derivePk s rhoD, (pubKeys challengeIdx).2, pkhStar, hpkEq,
          hpkhEq ▸ hsubC hpkDMem, hsubC (hsubB (hsubA hmemPk))⟩

/-- Same characterization for `H_ss(mStar, cthStar)`: `decapU12Game1SuffixSkipChalFo` never logs
any `H_ss` entry. -/
private theorem suffixSkipChalFo_preserves_not_mem_ss {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challengeIdx : Fin M) (mStar : T.Msg) (cthStar : T.CtHash)
    (dq : DecapQuery T) (m : T.Msg) (pt : T.Plaintext)
    {l0 l1 : (xiphosOracleSpec T).Log} {out : U12Outcome T.Note}
    (hnoSs : ⟨.H_ss, (mStar, cthStar)⟩ ∉ l0.keys)
    (hsupp : (out, l1) ∈
      ((decapU12Game1SuffixSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq m pt).runRandom
        l0).support) :
    ⟨.H_ss, (mStar, cthStar)⟩ ∉ l1.keys := by
  dsimp only [decapU12Game1SuffixSkipChalFo] at hsupp
  cases hfind : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
  | some _ =>
    rw [hfind] at hsupp; dsimp only at hsupp
    obtain ⟨_, la, ha, -, -, hnewA⟩ := runRandom_query_step hsupp
    have hnoA : ⟨.H_ss, (mStar, cthStar)⟩ ∉ la.keys := fun hm => by
      obtain ⟨v, hv⟩ := List.mem_keys.mp hm
      exact (hnewA _ hv).elim (fun h => hnoSs (List.mem_keys_of_mem h)) (fun h => by cases h)
    split_ifs at ha
    · simp only [MultiOracleComp.runRandom] at ha
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp ha)).2 ▸ hnoA
    · obtain ⟨_, lb, hb, -, -, hnewB⟩ := runRandom_query_step ha
      rw [pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hb]
      intro hm; obtain ⟨v, hv⟩ := List.mem_keys.mp hm
      exact (hnewB _ hv).elim (fun h => hnoA (List.mem_keys_of_mem h)) (fun h => by cases h)
  | none =>
    rw [hfind] at hsupp; dsimp only at hsupp
    obtain ⟨_, la, ha, -, -, hnewA⟩ := runRandom_query_step hsupp
    obtain ⟨_, lb, hb, -, -, hnewB⟩ := runRandom_query_step ha
    obtain ⟨_, lc, hc, -, -, hnewC⟩ := runRandom_query_step hb
    rw [pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hc]
    intro hm; obtain ⟨v, hv⟩ := List.mem_keys.mp hm
    rcases hnewC _ hv with hvb | h <;> try cases h
    rcases hnewB _ hvb with hva | h <;> try cases h
    exact (hnewA _ hva).elim (fun h => hnoSs (List.mem_keys_of_mem h)) (fun h => by cases h)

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
  obtain ⟨_, l2, h2, -, hsub2, hnew2⟩ := runRandom_query_step h1
  obtain ⟨kEnc, l3, h3, -, hsub3, hnew3⟩ := runRandom_query_step h2
  have hsub123 : log ⊆ l3 := List.Subset.trans hsub1 (List.Subset.trans hsub2 hsub3)
  by_cases hctCol : cth = cthStar
  · subst hctCol
    have hs := runRandom_log_subset h3
    exact Or.inl ⟨dq.ctX, challenge.ctX, cth, hneCt, hs (hsub3 (hsub2 hctMem)), hs (hsub123 hmemCt)⟩
  have hnotIn (q : (xiphosOracleSpec T).Query) (h0 : q ∉ log.keys)
      (h1' : q ≠ ⟨.H_ct, dq.ctX⟩)
      (h2' : q ≠ ⟨.H_ss, (alg.pkeDecrypt s dq.ctX, cth)⟩)
      (h3' : ∀ ec ep ss, q ≠ ⟨.H_KDF, (ec, ep, ss)⟩) : q ∉ l3.keys := by
    intro hm; obtain ⟨v, hv⟩ := List.mem_keys.mp hm
    rcases hnew3 _ hv with hv2 | h3eq
    · rcases hnew2 _ hv2 with hv1 | h2eq
      · rcases hnew1 _ hv1 with hv0 | h1eq
        · exact h0 (List.mem_keys_of_mem hv0)
        · exact h1' (congrArg Sigma.fst h1eq)
      · exact h2' (congrArg Sigma.fst h2eq)
    · exact h3' _ _ _ (congrArg Sigma.fst h3eq)
  have hnoFo3 : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ l3.keys :=
    hnotIn _ hnoFo (by intro h; cases h) (by intro h; cases h) (by intro _ _ _ h; cases h)
  have hnoSs3 : ⟨.H_ss, (mStar, cthStar)⟩ ∉ l3.keys :=
    hnotIn _ hnoSs (by intro h; cases h) (by intro h; cases h; exact hctCol rfl)
      (by intro _ _ _ h; cases h)
  cases haead : alg.aeadDecrypt kEnc dq.aeadCt with
  | none =>
    rw [haead] at h3; simp only [MultiOracleComp.runRandom] at h3
    have := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
    subst this; exact hhit.elim (fun h => absurd h hnoFo3) (fun h => absurd h hnoSs3)
  | some pt =>
    rw [haead] at h3
    exact hhit.elim
      (fun hfo => Or.inr (suffixSkipChalFo_newFo_forces_badLog alg s rho hinjRho pubKeys hpub
        unpubSeed ivkC challengeIdx mStar pkhStar dq _ pt (hsub123 hmemPk) hnoFo3 h3 hfo))
      (fun hss => absurd hss (suffixSkipChalFo_preserves_not_mem_ss alg s pubKeys unpubSeed ivkC
        challengeIdx mStar cthStar dq _ pt hnoSs3 h3))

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
  | pure _ =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at hsupp
    obtain ⟨h1, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsupp)
    have hhitEq : hit' = hit := (Prod.mk.inj (Prod.mk.inj h1).2).2
    subst hhitEq; cases hit'
    · exact hhit.elim (fun h => absurd h (hclean rfl).1) (fun h => absurd h (hclean rfl).2)
    · exact Or.inl rfl
  | roQuery i t _ ih =>
    rw [guardCtStarTrack_roQuery, compileCcaGame1SkipChalFo] at hsupp
    obtain ⟨r, l1, h1, -, hsub1, hnew1⟩ := runRandom_query_step hsupp
    by_cases hup : chalHitUpdate mStar i t hit = true
    · rw [hup] at h1
      exact Or.inl (guardCtStarTrack_skipChalFo_hit_true alg s pubKeys unpubSeed ivkC challenge
        challengeIdx mStar _ h1)
    · refine ih r (hsub1 hmemPk) (hsub1 hmemCt) (fun _ => ?_) h1
      have hhitF : hit = false := by
        cases hit
        · rfl
        · exact absurd (by cases i <;> simp [chalHitUpdate]) hup
      have hno := hclean hhitF
      have hnotMsg (q : (xiphosOracleSpec T).Query) (hq0 : q ∉ log.keys)
          (hneq : q ≠ ⟨i, t⟩) : q ∉ l1.keys := fun hm => by
        obtain ⟨v, hv⟩ := List.mem_keys.mp hm
        exact (hnew1 _ hv).elim (fun h => hq0 (List.mem_keys_of_mem h))
          (fun h => hneq (congrArg Sigma.fst h))
      refine ⟨hnotMsg _ hno.1 fun heq => ?_, hnotMsg _ hno.2 fun heq => ?_⟩
      · cases i with
        | H_FO =>
          obtain ⟨m, _⟩ := t
          exact hup (by simp [chalHitUpdate, (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1.symm])
        | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF => cases heq
      · cases i with
        | H_ss =>
          obtain ⟨m, _⟩ := t
          exact hup (by simp [chalHitUpdate, (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1.symm])
        | H_div | H_ct | H_FO | H_fb | H_pk | H_KDF => cases heq
  | decQuery dq _ ih =>
    simp only [guardCtStarTrack] at hsupp
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at hsupp
      exact ih .botStage1 hmemPk hmemCt hclean hsupp
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo,
        show dq ≠ challenge from fun heq => hct (congrArg DecapQuery.ctX heq)] at hsupp
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx
        mStar dq)] at hsupp
      obtain ⟨⟨dout, l1⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
      cases hit with
      | true =>
        exact Or.inl (guardCtStarTrack_skipChalFo_hit_true alg s pubKeys unpubSeed ivkC challenge
          challengeIdx mStar _ h2)
      | false =>
        by_cases h1hit : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ l1.keys ∨ ⟨.H_ss, (mStar, cthStar)⟩ ∈ l1.keys
        · rcases decapU12Game1CompSkipChalFo_chalMsgHit_cases alg s rho hinjRho pubKeys hpub
              unpubSeed ivkC challenge challengeIdx mStar pkhStar cthStar dq hct
              hmemPk hmemCt (hclean rfl).1 (hclean rfl).2 h1 h1hit with h1' | h2' | ⟨t, ht⟩
          · exact Or.inr (Or.inl (hasCollision_mono (runRandom_log_subset h2) h1'))
          · exact Or.inr (Or.inr (Or.inl (hasCollision_mono (runRandom_log_subset h2) h2')))
          · exact Or.inr (Or.inr (Or.inr ⟨t, runRandom_log_subset h2 ht⟩))
        · push Not at h1hit
          exact ih dout (runRandom_log_subset h1 hmemPk) (runRandom_log_subset h1 hmemCt)
            (fun _ => h1hit) h2

/-- **Piece B2 (`skipChalFo_vs_game1_on_pubLog_le`).** On any `log` containing
`H_pk(pk*) ↦ pkh*` and NO `H_FO(m*, pkh*)` entry, replacing `compileCcaGame1SkipChalFo` with
unmodified `compileCcaGame1` on `guardCtStarTrack` changes any `.1`-event `E` by at most
`Pr[Preal sets hit = true] + Pr[Pskip hits H_pk collision or H_div = rho j*] + 2 * qD * γ`
(both directions). -/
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
  | pure _ _ _ =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, compileCcaGame1,
      MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right (le_add_right (le_add_right le_rfl)),
      le_add_right (le_add_right (le_add_right le_rfl))⟩
  | @roQuery i t k _ _ _ ih =>
    by_cases hfoM : ∃ pkh, (⟨i, t⟩ : (xiphosOracleSpec T).Query) = ⟨.H_FO, (mStar, pkh)⟩
    · obtain ⟨pkh, hEq⟩ := hfoM
      have hup : chalHitUpdate mStar i t hit = true := by
        cases i with
        | H_FO =>
          obtain ⟨m, _⟩ := t
          simp [chalHitUpdate, (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hEq).2)).1]
        | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF => cases hEq
      have hone : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
          (guardCtStarTrack challenge mStar (.roQuery i t k) acc hit)).runRandom
          log).toOuterMeasure {y | y.1.2.2 = true} = 1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff]
        rintro ⟨⟨_, _, _⟩, _⟩ hsupp
        rw [guardCtStarTrack_roQuery, hup] at hsupp
        obtain ⟨r, _, h1, _, _, _⟩ := runRandom_query_step hsupp
        exact guardCtStarTrack_game1_hit_true alg s pubKeys unpubSeed ivkC challenge mStar (k r) h1
      exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _) (pmf_toOuterMeasure_le_one _ _)
        (Or.inl hone)
    · have hneKey : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_FO, (mStar, pkhStar)⟩ :=
        fun h => hfoM ⟨pkhStar, h⟩
      rw [guardCtStarTrack_roQuery, compileCcaGame1SkipChalFo, compileCcaGame1]
      simp only [MultiOracleComp.runRandom]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r => exact ih r hpk hfoNone
      | none =>
        refine two_dirs_bind_le (uniform _) _ _ _ _ _ _ _ _ _ fun r _ => ?_
        have hnePk : (⟨.H_pk, (pubKeys challengeIdx).2⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
          rintro h; rw [← h, hpk] at hlook; cases hlook
        exact ih r (by simp only [List.dlookup, Ne.symm hnePk, ↓reduceDIte]; exact hpk)
          (by simp only [List.dlookup, hneKey, ↓reduceDIte]; exact hfoNone)
  | @decQuery dq k _ qD _ ih =>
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
      let pref : MultiOracleComp (xiphosOracleSpec T) T.AeadKey :=
        .query .H_ct dq.ctX fun cth =>
        .query .H_ss (m, cth) fun ssX =>
        .query .H_KDF (alg.kaAgree ivkC dq.epk, dq.epk, ssX) fun kEnc => .pure kEnc
      have hL : (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq >>=
          fun out => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
            (guardCtStarTrack challenge mStar (k out) acc hit)) =
          (pref >>= fun kEnc => (match alg.aeadDecrypt kEnc dq.aeadCt with
            | none => .pure .botStage1
            | some pt => decapU12Game1SuffixSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq m pt) >>=
            fun out => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
              (guardCtStarTrack challenge mStar (k out) acc hit)) := rfl
      have hR : (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>=
          fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
            (guardCtStarTrack challenge mStar (k out) acc hit)) =
          (pref >>= fun kEnc => (match alg.aeadDecrypt kEnc dq.aeadCt with
            | none => .pure .botStage1
            | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m pt) >>=
            fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
              (guardCtStarTrack challenge mStar (k out) acc hit)) := rfl
      rw [hL, hR, runRandom_bind pref, runRandom_bind pref]
      refine two_dirs_bind_le (pref.runRandom log) _ _ _ _ _ _ _ _ _ fun ⟨kEnc, l1⟩ hs => ?_
      have hpk1 := dlookup_of_runRandom_support hs hpk
      have hfo1 : l1.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none := by
        obtain ⟨_, _, ha, -, -, hna⟩ := runRandom_query_step hs
        obtain ⟨_, _, hb, -, -, hnb⟩ := runRandom_query_step ha
        obtain ⟨_, _, hc, -, -, hnc⟩ := runRandom_query_step hb
        have hlc := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2
        rw [hlc, List.dlookup_eq_none]
        intro hm; obtain ⟨v, hv⟩ := List.mem_keys.mp hm
        rcases hnc _ hv with hvb | h <;> try cases h
        rcases hnb _ hvb with hva | h <;> try cases h
        exact (hna _ hva).elim (fun h0 => List.dlookup_eq_none.mp hfoNone (List.mem_keys_of_mem h0))
          (fun h => by cases h)
      cases alg.aeadDecrypt kEnc dq.aeadCt with
      | none =>
        have h := ih .botStage1 (acc := acc) (hit := hit) hpk1 hfo1; rw [hcastD]
        exact ⟨h.1.trans (by rw [← add_assoc]; exact le_add_right le_rfl),
          h.2.trans (by rw [← add_assoc]; exact le_add_right le_rfl)⟩
      | some pt =>
        -- Case split on whether the suffix skips `H_FO(m*, pkh*)` vs shares the exact same suffix.
        have hshared (suf : MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note))
            (hbadS : ∀ dout l2, (dout, l2) ∈ (suf.runRandom l1).support →
              ⟨.H_FO, (mStar, pkhStar)⟩ ∈ l2.keys →
              l2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ l2) :
            let P1 := (suf >>= fun out => compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC
              challenge challengeIdx mStar (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1
            let P2 := (suf >>= fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
              (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom l1
            let BadLog := {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
              y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ y.2}
            P1.toOuterMeasure {y | y.1 ∈ E} ≤
              P2.toOuterMeasure {y | y.1 ∈ E} + P2.toOuterMeasure {y | y.1.2.2 = true} +
                P1.toOuterMeasure BadLog + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) ∧
            P2.toOuterMeasure {y | y.1 ∈ E} ≤
              P1.toOuterMeasure {y | y.1 ∈ E} + P2.toOuterMeasure {y | y.1.2.2 = true} +
                P1.toOuterMeasure BadLog + ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) := by
          dsimp only; rw [runRandom_bind suf, runRandom_bind suf]
          refine two_dirs_bind_le (suf.runRandom l1) _ _ _ _ _ _ _ _ _ fun y hy => ?_
          by_cases hfo2 : y.2.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none
          · have h := ih y.1 (acc := acc) (hit := hit) (dlookup_of_runRandom_support hy hpk1) hfo2
            rw [hcastD]
            exact ⟨h.1.trans (by rw [← add_assoc]; exact le_add_right le_rfl),
              h.2.trans (by rw [← add_assoc]; exact le_add_right le_rfl)⟩
          · have hfoMem : ⟨.H_FO, (mStar, pkhStar)⟩ ∈ y.2.keys := by
              by_contra hnot; exact hfo2 (List.dlookup_eq_none.mpr hnot)
            have hbad2 := hbadS y.1 y.2 hy hfoMem
            have hone : ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge
                challengeIdx mStar (guardCtStarTrack challenge mStar (k y.1) acc hit)).runRandom
                y.2).toOuterMeasure
                {z | z.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, rho challengeIdx⟩ ∈ z.2} = 1 := by
              rw [PMF.toOuterMeasure_apply_eq_one_iff]
              rintro ⟨_, _⟩ hsupp
              exact hbad2.imp (hasCollision_mono (runRandom_log_subset hsupp))
                fun ⟨t, ht⟩ => ⟨t, runRandom_log_subset hsupp ht⟩
            exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _)
              (pmf_toOuterMeasure_le_one _ _) (Or.inr hone)
        have hnoFo1 : ⟨.H_FO, (mStar, pkhStar)⟩ ∉ l1.keys := List.dlookup_eq_none.mp hfo1
        have hmemPk1 : ⟨⟨.H_pk, (pubKeys challengeIdx).2⟩, pkhStar⟩ ∈ l1 := List.of_mem_dlookup hpk1
        dsimp only [decapU12Game1SuffixSkipChalFo, decapU12Game1Suffix]
        cases hfind : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
        | none =>
          exact hshared _ fun _ _ hy hfoM =>
            suffixSkipChalFo_newFo_forces_badLog alg s rho hinjRho pubKeys hpub unpubSeed ivkC
              challengeIdx mStar pkhStar dq m pt hmemPk1 hnoFo1
              (by simpa [decapU12Game1SuffixSkipChalFo, hfind] using hy) hfoM
        | some jh =>
          obtain ⟨j, _⟩ := jh
          by_cases hcond : m = mStar ∧ j = challengeIdx
          · obtain ⟨hmEq, rfl⟩ := hcond
            simp only [hmEq, and_self, ↓reduceIte, Bind.bind, MultiOracleComp.bind,
              MultiOracleComp.runRandom, hpk1]
            let res : U12Outcome T.Note :=
              match alg.checkNote ivkC dq.epk pt with | none => .botStage2 | some n => .note n
            let Bfo : MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
              .query .H_FO (mStar, pkhStar) fun rPrime =>
                if dq.ctX = alg.pkeEncrypt rPrime (pubKeys j).2 mStar then .pure res
                else .pure .botStage1
            have hBfoBad : (Bfo.runRandom l1).toOuterMeasure {y | y.1 ≠ U12Outcome.botStage1} ≤ γ := by
              simp only [Bfo, MultiOracleComp.runRandom, hfo1]
              rw [PMF.toOuterMeasure_bind_apply]
              refine (ENNReal.tsum_le_tsum fun rPrime => ?_).trans
                ((PMF.toOuterMeasure_apply ..).symm.le.trans (hSpread (pubKeys j).2 mStar dq.ctX))
              by_cases hr : alg.pkeEncrypt rPrime (pubKeys j).2 mStar = dq.ctX
              · rw [Set.indicator_of_mem (show rPrime ∈ {r | alg.pkeEncrypt r (pubKeys j).2 mStar = dq.ctX} from hr)]
                exact (mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _)
              · rw [ite_eq_right (Ne.symm hr)]
                simp [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
            have hdiffE := runRandom_bind_diff_le Bfo .botStage1
              (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                (guardCtStarTrack challenge mStar (k out) acc hit)) l1 E
            have hdiffH := runRandom_bind_diff_le Bfo .botStage1
              (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                (guardCtStarTrack challenge mStar (k out) acc hit)) l1 {p | p.2.2 = true}
            have hih := ih .botStage1 (acc := acc) (hit := hit) hpk1 hfo1
            have hE1 : _ ≤ _ := hdiffE.1.trans (add_le_add le_rfl hBfoBad)
            have hE2 := hdiffE.2.trans (add_le_add le_rfl hBfoBad)
            have hH2 := hdiffH.2.trans (add_le_add le_rfl hBfoBad)
            simp only [Bfo, res, Bind.bind, MultiOracleComp.bind, MultiOracleComp.runRandom, hfo1,
              Set.mem_ofPred_eq] at hih hE1 hE2 hH2 ⊢
            let Pbfo := (uniform T.FoRand).bind fun r =>
              ((if dq.ctX = alg.pkeEncrypt r (pubKeys j).2 mStar then
                  match alg.checkNote ivkC dq.epk pt with
                  | none => MultiOracleComp.pure U12Outcome.botStage2
                  | some n => MultiOracleComp.pure (U12Outcome.note n)
                else MultiOracleComp.pure U12Outcome.botStage1).bind fun out =>
                compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                  (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom
                (⟨⟨.H_FO, (mStar, pkhStar)⟩, r⟩ :: l1)
            let Pbot := (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
              (guardCtStarTrack challenge mStar (k U12Outcome.botStage1) acc hit)).runRandom l1
            let Pskip := (compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge j mStar
              (guardCtStarTrack challenge mStar (k U12Outcome.botStage1) acc hit)).runRandom l1
            have hmatch (r : T.FoRand) :
                (if dq.ctX = alg.pkeEncrypt r (pubKeys j).2 mStar then
                  match alg.checkNote ivkC dq.epk pt with
                  | none => MultiOracleComp.pure (spec := xiphosOracleSpec T) U12Outcome.botStage2
                  | some n => MultiOracleComp.pure (U12Outcome.note n)
                else MultiOracleComp.pure U12Outcome.botStage1) =
                (if dq.ctX = alg.pkeEncrypt r (pubKeys j).2 mStar then
                  MultiOracleComp.pure (match alg.checkNote ivkC dq.epk pt with
                    | none => U12Outcome.botStage2 | some n => U12Outcome.note n)
                else MultiOracleComp.pure U12Outcome.botStage1) := by
              cases alg.checkNote ivkC dq.epk pt <;> rfl
            have hPbfoEq : Pbfo = (uniform T.FoRand).bind fun r =>
                ((if dq.ctX = alg.pkeEncrypt r (pubKeys j).2 mStar then
                    MultiOracleComp.pure (match alg.checkNote ivkC dq.epk pt with
                      | none => U12Outcome.botStage2 | some n => U12Outcome.note n)
                  else MultiOracleComp.pure U12Outcome.botStage1).bind fun out =>
                  compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                    (guardCtStarTrack challenge mStar (k out) acc hit)).runRandom
                  (⟨⟨.H_FO, (mStar, pkhStar)⟩, r⟩ :: l1) :=
              congrArg (PMF.bind (uniform T.FoRand)) (funext fun r => by rw [hmatch r])
            have e1 : Pbfo.toOuterMeasure {y | y.1 ∈ E} ≤ Pbot.toOuterMeasure {y | y.1 ∈ E} + γ := by
              rw [hPbfoEq]; exact hE1
            have e2 : Pbot.toOuterMeasure {y | y.1 ∈ E} ≤ Pbfo.toOuterMeasure {y | y.1 ∈ E} + γ := by
              rw [hPbfoEq]; exact hE2
            have h2 : Pbot.toOuterMeasure {y | y.1.2.2 = true} ≤ Pbfo.toOuterMeasure {y | y.1.2.2 = true} + γ := by
              rw [hPbfoEq]; exact hH2
            rw [hcastD]
            change Pskip.toOuterMeasure {y | y.1 ∈ E} ≤
                Pbfo.toOuterMeasure {y | y.1 ∈ E} + Pbfo.toOuterMeasure {y | y.1.2.2 = true} +
                  Pskip.toOuterMeasure _ + ((qD : ℝ≥0∞) * (2 * γ) + (γ + γ)) ∧
              Pbfo.toOuterMeasure {y | y.1 ∈ E} ≤
                Pskip.toOuterMeasure {y | y.1 ∈ E} + Pbfo.toOuterMeasure {y | y.1.2.2 = true} +
                  Pskip.toOuterMeasure _ + ((qD : ℝ≥0∞) * (2 * γ) + (γ + γ))
            exact ⟨(hih.1.trans (add_le_add (add_le_add (add_le_add e2 h2) le_rfl) le_rfl)).trans_eq (by ring),
              (e1.trans (add_le_add (hih.2.trans (add_le_add (add_le_add (add_le_add le_rfl h2) le_rfl) le_rfl)) le_rfl)).trans_eq (by ring)⟩
          · simp only [ite_eq_right hcond]
            exact hshared _ fun _ _ hy hfoM =>
              suffixSkipChalFo_newFo_forces_badLog alg s rho hinjRho pubKeys hpub unpubSeed ivkC
                challengeIdx mStar pkhStar dq m pt hmemPk1 hnoFo1
                (by simpa [decapU12Game1SuffixSkipChalFo, hfind, hcond] using hy) hfoM

/-! ## Piece C & Piece D: Projections, `Game12` wiring on `pubLog`, and guarded Game 3 -/

private theorem guardCtStarTrack_proj_map_eq {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (mStar : T.Msg)
    (A : CcaAdversary T Bool) (acc : List T.AeadCt) (hit : Bool)
    (log : (xiphosOracleSpec T).Log)
    (proj : Bool × List T.AeadCt × Bool → Bool)
    (wrap : CcaAdversary T Bool → Bool → CcaAdversary T Bool)
    (hpure : ∀ b L hit, compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (wrap (.pure b) hit) =
      .pure (proj (b, L, hit)))
    (hro : ∀ i t k hit, wrap (.roQuery i t k) hit =
      .roQuery i t fun r => wrap (k r) (chalHitUpdate mStar i t hit))
    (hdec : ∀ dq k hit, wrap (.decQuery dq k) hit =
      .decQuery dq fun out => wrap (k out) hit) :
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (guardCtStarTrack challenge mStar A acc hit)).runRandom log).map (fun y => proj y.1) =
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (wrap (guardCtStar challenge A) hit)).runRandom log).map Prod.fst := by
  induction A generalizing acc hit log with
  | pure b =>
    simp only [guardCtStarTrack, guardCtStar, compileCcaGame1, hpure b acc hit,
      MultiOracleComp.runRandom, pmf_map_pure]
  | roQuery i t _ ih =>
    rw [guardCtStarTrack_roQuery, guardCtStar, hro]
    simp only [compileCcaGame1, MultiOracleComp.runRandom]
    cases log.dlookup ⟨i, t⟩ with
    | some r => exact ih r acc _ log
    | none =>
      simp only [PMF.map_bind]
      exact congrArg ((uniform _).bind ·) (funext fun r => ih r acc _ _)
  | decQuery dq _ ih =>
    simp only [guardCtStarTrack, guardCtStar]
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte]; exact ih .botStage1 _ hit log
    · simp only [hct, ↓reduceIte, hdec, compileCcaGame1,
        show dq ≠ challenge from fun heq => hct (congrArg DecapQuery.ctX heq)]
      rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq),
        runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq)]
      simp only [PMF.map_bind]
      exact congrArg (((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).bind ·)
        (funext fun y => ih y.1 acc hit y.2)

/-- Projecting `.1` from `guardCtStarTrack` under `compileCcaGame1` equals running `guardCtStar`. -/
theorem guardCtStarTrack_fst_map_eq {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (mStar : T.Msg)
    (A : CcaAdversary T Bool) (acc : List T.AeadCt) (hit : Bool)
    (log : (xiphosOracleSpec T).Log) :
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (guardCtStarTrack challenge mStar A acc hit)).runRandom log).map (fun y => y.1.1) =
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
      (guardCtStar challenge A)).runRandom log).map Prod.fst :=
  guardCtStarTrack_proj_map_eq alg s pubKeys unpubSeed ivkC challenge mStar A acc hit log
    Prod.fst (fun X _ => X) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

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
      (detectDirectChalHit mStar (guardCtStar challenge A) hit)).runRandom log).map Prod.fst :=
  guardCtStarTrack_proj_map_eq alg s pubKeys unpubSeed ivkC challenge mStar A acc hit log
    (fun p => p.2.2) (detectDirectChalHit mStar) (fun _ _ _ => rfl)
    (fun i t k h => detectDirectChalHit_roQuery mStar i t k h) (fun _ _ _ => rfl)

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

/-- **Piece C (`game1Dec_pubLog_to_game3_le`).** Directly wires `Game12.u12_zero_s_leakage_prob_le`
into any `CcaAdversary` running on `pubLog`: for any injective published keys, replacing real
`O_Dec^{U12}` (`compileCcaGame1`) with the secret-free simulator
(`queryPubPkhFin >>= compileCcaGame2`) changes the Boolean output distribution by at most the
`Game12` bound plus `C(M, 2) / |PkHash|`. -/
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
    calc _ = ((uniform T.Seed).bind fun unpubSeed => (uniform T.PkHash).bind fun pkhStar =>
              (uniform T.CtHash).bind fun cthStar =>
                ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B).runRandom
                  (initPub pkhStar cthStar)).map Prod.fst) :=
          (congrArg _ (funext fun _ => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)
      _ = ((uniform T.Seed).bind fun unpubSeed =>
            ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B).runRandom []).map Prod.fst) := by
          simp_rw [initPub, pubLog_runRandom_fst_eq_nil pkStar challenge.ctX]
      _ = _ := by
          rw [PMF.bind_comm (uniform (Fin M → T.PkHash)) (uniform T.Seed)]
          refine congrArg _ (funext fun unpubSeed => ?_)
          have hq := queryPubPkhFin_runRandom_bind_eq M (fun j => (pubKeys j).2) hinjPk []
            (fun _ => rfl) (fun _ => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge B)
          rw [runRandom_bind_const_fst_eq (spec := xiphosOracleSpec T)] at hq
          simpa only [pkLog, setupPubPkLog, List.append_nil] using hq
  have hRHS :
      ((uniform T.PkHash).bind fun pkhStar =>
        (uniform T.CtHash).bind fun cthStar =>
          ((queryPubPkhFin M (fun j => (pubKeys j).2) >>= fun pubPkh =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge B []).runRandom
              (initPub pkhStar cthStar)).map Prod.fst) =
      ((uniform (Fin M → T.PkHash)).bind fun pubPkh =>
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge B []).runRandom
          (setupPubPkLog pubKeys pubPkh)).map Prod.fst) := by
    dsimp only [initPub]; rw [pubLog_runRandom_fst_eq_nil pkStar challenge.ctX]
    simpa only [pkLog, setupPubPkLog, List.append_nil] using
      queryPubPkhFin_runRandom_bind_eq M (fun j => (pubKeys j).2) hinjPk [] (fun _ => rfl)
        (fun pubPkh => compileCcaGame2 alg pubKeys pubPkh ivkC challenge B [])
  rw [hLHS, hRHS]
  refine (pmfDist_bind_split_le (uniform (Fin M → T.PkHash)) _ _
    {pubPkh | ¬ Function.Injective pubPkh} fun pubPkh hinjPkh => ?_).trans
    (add_le_add_left (uniform_not_injective_le (M := M) (α := T.PkHash)) _)
  have h12 := u12_zero_s_leakage_prob_le alg s pubKeys pubPkh hinjPk (not_not.mp hinjPkh)
    ivkC challenge hDFR hSpread hAead hq ({true} : Set Bool)
  have hdist := pmfDist_le_of_outerMeasure' _ _ h12.1 h12.2
  rwa [PMF.map_bind] at hdist

/-- Predicate asserting that `advFoLog` contains no entry encrypting under any published key to
`ctStar`. -/
def NoFoMatchCt {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ctStar : T.Ct)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) : Prop :=
  ∀ (j : Fin M) (m : T.Msg) (r : T.FoRand),
    (m, pubPkh j, r) ∈ advFoLog → alg.pkeEncrypt r (pubKeys j).2 m ≠ ctStar

/-- `simDecapU12Comp` never appends an `H_FO` entry to the oracle log. -/
private theorem simDecapU12Comp_preserves_H_FO {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ivkC : T.ClassicalIvk)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) (dq : DecapQuery T)
    {log : (xiphosOracleSpec T).Log} {y : U12Outcome T.Note × (xiphosOracleSpec T).Log}
    (hy : y ∈ ((simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq).runRandom log).support)
    (hsyncFo : FoLogSynced advFoLog log) : FoLogSynced advFoLog y.2 := by
  refine ⟨fun m' pkh' r' hm => runRandom_log_subset hy (hsyncFo.1 m' pkh' r' hm),
    fun m' pkh' r' hl => ?_⟩
  have hmem0 : ⟨⟨.H_FO, (m', pkh')⟩, r'⟩ ∈ log := by
    have hsim := hy; dsimp only [simDecapU12Comp] at hsim
    cases hfo : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog with
    | none =>
      rw [hfo] at hsim; simp only [MultiOracleComp.runRandom] at hsim
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsim)).2 ▸ List.of_mem_dlookup hl
    | some _ =>
      rw [hfo] at hsim; dsimp only at hsim
      obtain ⟨_, l1, h1, -, -, hn1⟩ := runRandom_query_step hsim
      obtain ⟨_, l2, h2, -, -, hn2⟩ := runRandom_query_step h1
      obtain ⟨kEnc, l3, h3, -, -, hn3⟩ := runRandom_query_step h2
      have hy2 : y.2 = l3 := by
        cases ha : alg.aeadDecrypt kEnc dq.aeadCt with
        | none =>
          rw [ha] at h3; exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
        | some pt =>
          rw [ha] at h3; exact pure_if_checkNote_log_eq alg ivkC dq.epk pt _ h3
      have he := List.of_mem_dlookup (hy2 ▸ hl)
      rcases hn3 _ he with he2 | h <;> try cases h
      rcases hn2 _ he2 with he1 | h <;> try cases h
      exact (hn1 _ he1).elim id fun h => by cases h
  cases h0 : log.dlookup ⟨.H_FO, (m', pkh')⟩ with
  | none => exact absurd (List.mem_keys_of_mem hmem0) (List.dlookup_eq_none.mp h0)
  | some r0 =>
    have hr0 := Option.some.inj ((dlookup_of_runRandom_support hy h0).symm.trans hl)
    subst hr0; exact hsyncFo.2 m' pkh' r0 h0

/-- **Piece D (`game3_guarded_to_unguarded_fixed_le`).** Under the secret-free Game 2 simulator
`compileCcaGame2`, guarding `dq.ctX = challenge.ctX` changes the output distribution by at most
`qRO .H_FO * γ`. -/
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
  | pure _ _ _ => simp [guardCtStar, compileCcaGame2, pmfDist_self]
  | @roQuery i t k qRO _ _ ih =>
    have hnonFo (i0 : XiphosOracleId) (hne0 : XiphosOracleId.H_FO ≠ i0)
        (t0 : (xiphosOracleSpec T).domain i0)
        (k0 : (xiphosOracleSpec T).range i0 → CcaAdversary T Bool)
        (ih0 : ∀ r {advFoLog log}, FoLogSynced advFoLog log →
          NoFoMatchCt alg pubKeys pubPkh challenge.ctX advFoLog →
          pmfDist (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (guardCtStar challenge (k0 r)) advFoLog).runRandom log).map Prod.fst)
            (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k0 r) advFoLog).runRandom
              log).map Prod.fst) ≤ (qRO .H_FO : ℝ≥0∞) * γ)
        (hc1 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (guardCtStar challenge (.roQuery i0 t0 k0)) advFoLog =
          .query i0 t0 fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (guardCtStar challenge (k0 r)) advFoLog)
        (hc2 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i0 t0 k0) advFoLog =
          .query i0 t0 fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k0 r) advFoLog) :
        pmfDist (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (guardCtStar challenge (.roQuery i0 t0 k0)) advFoLog).runRandom log).map Prod.fst)
          (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (.roQuery i0 t0 k0) advFoLog).runRandom log).map Prod.fst) ≤
          (Function.update qRO i0 (qRO i0 + 1) .H_FO : ℝ≥0∞) * γ := by
      rw [hc1, hc2]; simp only [MultiOracleComp.runRandom, Function.update_of_ne hne0]
      cases log.dlookup ⟨i0, t0⟩ with
      | some r => exact ih0 r hsyncFo hnoMatch
      | none =>
        simp only [PMF.map_bind]
        refine pmfDist_bind_const_le _ _ _ fun r => ih0 r
          ⟨fun m' pkh' r' hm => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm),
            fun m' pkh' r' hl => hsyncFo.2 m' pkh' r' (by
              have hne : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i0, t0⟩ :=
                fun h => hne0 (Sigma.mk.inj h).1
              simp only [List.dlookup, Ne.symm hne, ↓reduceDIte] at hl; exact hl)⟩ hnoMatch
    cases i with
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF => exact hnonFo _ (by decide) t k ih rfl rfl
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStar, compileCcaGame2, MultiOracleComp.runRandom, Function.update_self]
      cases hlook : log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r =>
        have hsync' : FoLogSynced ((m, pkh, r) :: advFoLog) log :=
          ⟨fun m' pkh' r' hm => (List.mem_cons.mp hm).elim
              (fun h => by cases h; exact List.of_mem_dlookup hlook) (hsyncFo.1 m' pkh' r'),
            fun m' pkh' r' hl => List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
        have hno' : NoFoMatchCt alg pubKeys pubPkh challenge.ctX ((m, pkh, r) :: advFoLog) :=
          fun j m' r' hm => (List.mem_cons.mp hm).elim
            (fun h => by
              have h1 : m' = m ∧ pubPkh j = pkh ∧ r' = r := by simpa using h
              rw [h1.1, h1.2.2]; exact hnoMatch j m r (h1.2.1 ▸ hsyncFo.2 m pkh r hlook))
            (hnoMatch j m' r')
        refine (ih r hsync' hno').trans ?_; gcongr; exact_mod_cast Nat.le_succ _
      | none =>
        simp only [PMF.map_bind]
        let B : Set T.FoRand :=
          {r | ∃ j : Fin M, pubPkh j = pkh ∧ alg.pkeEncrypt r (pubKeys j).2 m = challenge.ctX}
        have hB : (uniform T.FoRand).toOuterMeasure B ≤ γ := by
          by_cases hex : ∃ j : Fin M, pubPkh j = pkh
          · obtain ⟨j₀, hj₀⟩ := hex
            have hsub : B ⊆ {r | alg.pkeEncrypt r (pubKeys j₀).2 m = challenge.ctX} :=
              fun r ⟨j, hj, hct⟩ => by rwa [← hinjPkh (hj.trans hj₀.symm)]
            exact ((uniform T.FoRand).toOuterMeasure.mono hsub).trans
              (hSpread (pubKeys j₀).2 m challenge.ctX)
          · simp [show B = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ => hex ⟨j, hj⟩]
        refine (pmfDist_bind_split_le (uniform T.FoRand) _ _ B (ε := (qRO .H_FO : ℝ≥0∞) * γ)
          fun r hr => ih r
            ⟨fun m' pkh' r' hm => (List.mem_cons.mp hm).elim (fun h => by cases h; exact List.mem_cons_self)
                (fun hm' => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm')),
              fun m' pkh' r' hl => by
                by_cases heq : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) = ⟨.H_FO, (m, pkh)⟩
                · cases heq; rw [List.dlookup_cons_eq] at hl
                  rw [Option.some.inj hl]; exact List.mem_cons_self
                · simp only [List.dlookup, Ne.symm heq, ↓reduceDIte] at hl
                  exact List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
            fun j m' r' hm => (List.mem_cons.mp hm).elim
              (fun h hct => by cases h; exact hr ⟨j, rfl, hct⟩)
              (hnoMatch j m' r')).trans ?_
        calc (uniform T.FoRand).toOuterMeasure B + (qRO .H_FO : ℝ≥0∞) * γ
            ≤ γ + (qRO .H_FO : ℝ≥0∞) * γ := by gcongr
          _ = ((qRO .H_FO + 1 : ℕ) : ℝ≥0∞) * γ := by push_cast; ring
  | @decQuery dq _ _ _ _ ih =>
    by_cases hch : dq = challenge
    · rw [hch]; simp only [guardCtStar, compileCcaGame2, ↓reduceIte]
      exact ih .botStage1 hsyncFo hnoMatch
    · by_cases hct : dq.ctX = challenge.ctX
      · have hfindNone : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog = none := by
          cases hf : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog with
          | none => rfl
          | some jm =>
            obtain ⟨j, m⟩ := jm
            obtain ⟨r, hm, henc⟩ := findRecordedFo_some hf
            exact absurd (henc.trans hct) (hnoMatch j m r hm)
        simp only [guardCtStar, hct, ↓reduceIte, compileCcaGame2, hch,
          show simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq = .pure .botStage1 by
            simp [simDecapU12Comp, hfindNone]]
        exact ih .botStage1 hsyncFo hnoMatch
      · simp only [guardCtStar, hct, ↓reduceIte, compileCcaGame2, hch]
        rw [runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq),
          runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq),
          PMF.map_bind, PMF.map_bind]
        refine (pmfDist_bind_le' ((simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq).runRandom log)
          _ _ (fun _ => _) fun y hy =>
            ih y.1 (simDecapU12Comp_preserves_H_FO alg pubKeys pubPkh ivkC advFoLog dq hy hsyncFo)
              hnoMatch).trans (by rw [pmf_tsum_mul_const])

/-! ## Auxiliary reductions and Hop 1 → 3 / Hop 1 → 2 assembly -/

/-- Identical-until-bad bound for a log-key event `F` disjoint from `K`. Corollary of
`runRandom_identical_until_bad_keys_le`. -/
theorem runRandom_identical_until_bad_keyEvent_le {ι : Type*} {spec : OracleSpec ι}
    [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
    [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type*}
    (A : MultiOracleComp spec α) (K F : Set spec.Query)
    {log₀ log₁ : spec.Log}
    (hagree : ∀ x, x ∉ K → log₀.dlookup x = log₁.dlookup x)
    (_hK1 : ∀ x ∈ K, x ∉ log₁.keys)
    (hF0 : ∀ x ∈ F, x ∉ log₀.keys)
    (hF1 : ∀ x ∈ F, x ∉ log₁.keys)
    (_hdisj : ∀ x, x ∈ F → x ∉ K) :
    (A.runRandom log₀).toOuterMeasure {y | ∃ x ∈ F, x ∈ y.2.keys} ≤
      (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ F, x ∈ y.2.keys} +
      (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} :=
  runRandom_identical_until_bad_keys_le hagree hF0 hF1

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
  have hiff (y : α × (xiphosOracleSpec T).Log) (ssStar : T.SharedSecret) :
      (∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys) ↔
        ssStar ∈ game23ExtractKdfSeeds y.2.keys := by
    rw [game23ExtractKdfSeeds, List.mem_filterMap]
    constructor
    · rintro ⟨ec, ep, hm⟩; exact ⟨⟨.H_KDF, (ec, ep, ssStar)⟩, hm, rfl⟩
    · rintro ⟨⟨i, t⟩, hm, hs⟩
      cases i <;> simp at hs
      obtain ⟨ec, ep, _⟩ := t; cases hs; exact ⟨ec, ep, hm⟩
  have hswap :
      (∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
        (C.runRandom log).toOuterMeasure {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}) =
      ∑' y, (C.runRandom log) y *
        ((uniform T.SharedSecret).map fun a => decide (a ∈ game23ExtractKdfSeeds y.2.keys)) true := by
    simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun ssStar => ?_
    by_cases hp : ssStar ∈ game23ExtractKdfSeeds y.2.keys
    · simp [Set.indicator_of_mem (show y ∈ {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}
        from (hiff y ssStar).mpr hp), hp, mul_comm]
    · simp [Set.indicator_of_notMem (show y ∉ {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys}
        from fun h => hp ((hiff y ssStar).mp h)), hp]
  rw [hswap]
  have hle : ∑' y, (C.runRandom log) y *
      ((uniform T.SharedSecret).map fun a => decide (a ∈ game23ExtractKdfSeeds y.2.keys)) true ≤
      ∑' y, (C.runRandom log) y * ((q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret) :=
    ENNReal.tsum_le_tsum fun y => by
      by_cases hy : y ∈ (C.runRandom log).support
      · have hcnt := log_count_le_of_mem_support_runRandom hq hy .H_KDF
        rw [h0, zero_add] at hcnt
        exact mul_le_mul_right ((uniform_mem_list_le _).trans
          (ENNReal.div_le_div_right (by exact_mod_cast (game23ExtractKdfSeeds_length_le y.2).trans hcnt) _)) _
      · simp [show (C.runRandom log) y = 0 by simpa [PMF.mem_support_iff] using hy]
  exact hle.trans_eq (pmf_tsum_mul_const _ _)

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
  | pure _ =>
    simp [detectDirectChalHit, compileCcaGame2, MultiOracleComp.runRandom,
      PMF.toOuterMeasure_pure_apply]
  | roQuery i t k ih =>
    by_cases hup : chalHitUpdate mStar i t false = true
    · have hone : ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i t k)
          advFoLog).runRandom log).toOuterMeasure
          {y | mStar ∈ game23ExtractMessages y.2.keys} = 1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff]
        rintro ⟨_, log'⟩ hsupp
        cases i with
        | H_FO =>
          obtain ⟨m, pkh⟩ := t
          simp only [compileCcaGame2] at hsupp
          obtain ⟨_, _, h1, hrm, _, _⟩ := runRandom_query_step hsupp
          have hmem := List.mem_keys_of_mem (runRandom_log_subset h1 hrm)
          simp only [chalHitUpdate, Bool.false_or, decide_eq_true_eq] at hup
          subst hup; simp only [game23ExtractMessages, List.mem_filterMap]
          exact ⟨⟨.H_FO, (m, pkh)⟩, hmem, rfl⟩
        | H_ss =>
          obtain ⟨m, cth⟩ := t
          simp only [compileCcaGame2] at hsupp
          obtain ⟨_, _, h1, hrm, _, _⟩ := runRandom_query_step hsupp
          have hmem := List.mem_keys_of_mem (runRandom_log_subset h1 hrm)
          simp only [chalHitUpdate, Bool.false_or, decide_eq_true_eq] at hup
          subst hup; simp only [game23ExtractMessages, List.mem_filterMap]
          exact ⟨⟨.H_ss, (m, cth)⟩, hmem, rfl⟩
        | H_div | H_ct | H_fb | H_pk | H_KDF => simp [chalHitUpdate] at hup
      rw [hone]; exact pmf_toOuterMeasure_le_one _ _
    · have hf : chalHitUpdate mStar i t false = false := Bool.eq_false_iff.mpr hup
      rw [detectDirectChalHit_roQuery, hf]
      have step (adv' : (xiphosOracleSpec T).range i → List (T.Msg × T.PkHash × T.FoRand))
          (h1 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (.roQuery i t fun r => detectDirectChalHit mStar (k r) false) advFoLog =
            .query i t fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge
              (detectDirectChalHit mStar (k r) false) (adv' r))
          (h2 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i t k) advFoLog =
            .query i t fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k r) (adv' r)) :
          ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (.roQuery i t fun r => detectDirectChalHit mStar (k r) false) advFoLog).runRandom log).toOuterMeasure
              {y | y.1 = true} ≤
          ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i t k) advFoLog).runRandom log).toOuterMeasure
              {y | mStar ∈ game23ExtractMessages y.2.keys} := by
        rw [h1, h2]; simp only [MultiOracleComp.runRandom]
        cases log.dlookup ⟨i, t⟩ with
        | some r => exact ih r (adv' r) log
        | none =>
          rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
          exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r (adv' r) _) _
      cases i <;> first | exact step (fun _ => advFoLog) rfl rfl |
        (obtain ⟨m, pkh⟩ := t; exact step (fun r => (m, pkh, r) :: advFoLog) rfl rfl)
  | decQuery dq _ ih =>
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
    obtain ⟨_, -, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨_, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    obtain ⟨_, -, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    obtain ⟨_, -, h4⟩ := (PMF.mem_support_bind_iff _ _ _).mp h3
    obtain ⟨_, -, h5⟩ := (PMF.mem_support_bind_iff _ _ _).mp h4
    obtain ⟨_, -, h6⟩ := (PMF.mem_support_bind_iff _ _ _).mp h5
    obtain ⟨_, -, h7⟩ := (PMF.mem_support_bind_iff _ _ _).mp h6
    obtain ⟨_, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h7
    simpa only [List.length_nil, zero_add] using
      guardCtStarTrack_len_le _ _ _ _ _ _ _ _ (A.queryBound _) hsupp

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
    obtain ⟨⟨_, log'⟩, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h3
    set view := ucfg.cfg.toPublicView inst ctRaw
      (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
    have hFO := log_count_le_of_mem_support_runRandom
      ((toGuardedGame2Adversary ucfg.cfg.alg A).queryBound view) hsupp .H_FO
    have hSS := log_count_le_of_mem_support_runRandom
      ((toGuardedGame2Adversary ucfg.cfg.alg A).queryBound view) hsupp .H_ss
    have h0FO : (ucfg.cfg.pubLog inst ctRaw pkhStar cthStar).count .H_FO = 0 := by
      simp [Game234Config.pubLog, OracleSpec.Log.count]
    have h0SS : (ucfg.cfg.pubLog inst ctRaw pkhStar cthStar).count .H_ss = 0 := by
      simp [Game234Config.pubLog, OracleSpec.Log.count]
    rw [h0FO, zero_add] at hFO; rw [h0SS, zero_add] at hSS
    simp only [toGuardedGame2Adversary, toGuardedUnifiedAdversary, toGame2Adversary, game2Budget]
      at hFO hSS
    exact (game23ExtractMessages_length_le log').trans (by omega)

/-- Bundled outer sample for Hop 1 → 3 (`s, rho, mStar, rStar, pkhStar, cthStar, kStar,
unpubSeed`). -/
private structure UnifiedState (T : XiphosTypes) (M : ℕ) where
  s : T.SecretVec
  rho : Fin M → T.Seed
  mStar : T.Msg
  rStar : T.FoRand
  pkhStar : T.PkHash
  cthStar : T.CtHash
  kStar : T.AeadKey
  unpubSeed : T.Seed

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

private def UnifiedState.inst (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : MLWRInstance T.Seed Sample M :=
  (x.rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (x.rho j) x.s)

private def UnifiedState.ctRaw (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : CtU × CtTag :=
  ucfg.cfg.pke.encrypt (x.rho ucfg.cfg.challengeIdx)
    (ucfg.cfg.pke.keyCfg.roundProd (x.rho ucfg.cfg.challengeIdx) x.s) x.rStar x.mStar

private def UnifiedState.view (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) : PublicView T M :=
  ucfg.cfg.toPublicView (x.inst ucfg) (x.ctRaw ucfg)
    (ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b))

private def UnifiedState.pubKeys (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) : Fin M → T.Div × T.Pk :=
  fun j => (ucfg.cfg.diversifiers j, (x.view ucfg b).pubKeys j)

private def UnifiedState.logPub (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.pubLog (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar

private def UnifiedState.log25 (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) (ssStar : T.SharedSecret) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.game25Log (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar ssStar x.kStar

private def UnifiedState.log2 (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) (ssStar : T.SharedSecret) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.game2Log (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar x.mStar x.rStar ssStar x.kStar

private def UnifiedState.Kmsg (x : UnifiedState T M) : Set (xiphosOracleSpec T).Query :=
  {⟨.H_FO, (x.mStar, x.pkhStar)⟩, ⟨.H_ss, (x.mStar, x.cthStar)⟩}

private def UnifiedState.Kkdf (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (ssStar : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
  {⟨.H_KDF, (ucfg.cfg.challengeEcdhSS, ucfg.cfg.epkStar, ssStar)⟩}

private def UnifiedState.trComp (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) (x : UnifiedState T M) :
    MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
  let v := x.view ucfg b
  compileCcaGame1SkipChalFo ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
    v.challenge ucfg.cfg.challengeIdx x.mStar (guardCtStarTrack v.challenge x.mStar (A.run v) [] false)

private def UnifiedState.reComp (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) (x : UnifiedState T M) :
    MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
  let v := x.view ucfg b
  compileCcaGame1 ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
    v.challenge (guardCtStarTrack v.challenge x.mStar (A.run v) [] false)

private noncomputable abbrev u12Err {T : XiphosTypes} (M : ℕ) (qRO : XiphosOracleId → ℕ) (qD : ℕ)
    (δ_DFR γ ε_aead : ℝ≥0∞) : ℝ≥0∞ :=
  (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
  (qRO .H_FO : ℝ≥0∞) * δ_DFR +
  (qD : ℝ≥0∞) * (ε_aead +
    ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
    ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
    (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
private theorem UnifiedState.pubKeys_snd_eq (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) (j : Fin M) :
    (x.pubKeys ucfg b j).2 = ucfg.cfg.alg.derivePk x.s (x.rho j) :=
  ucfg.encodePk_roundProd x.s (x.rho j)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
private theorem UnifiedState.ctX_eq (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) :
    (x.view ucfg b).challenge.ctX =
      ucfg.cfg.alg.pkeEncrypt x.rStar (x.pubKeys ucfg b ucfg.cfg.challengeIdx).2 x.mStar := by
  rw [x.pubKeys_snd_eq]
  exact ucfg.encodeCt_encrypt x.s (x.rho ucfg.cfg.challengeIdx) x.rStar x.mStar

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
private theorem unifiedStateDist_badRho_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M) :
    (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed := by
  have hmapEq : (unifiedStateDist ucfg).map UnifiedState.rho = uniform (Fin M → T.Seed) := by
    dsimp only [unifiedStateDist]
    simp [PMF.map, PMF.bind_bind, PMF.bind_pure, PMF.bind_const]
  rw [show (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} =
      (uniform (Fin M → T.Seed)).toOuterMeasure {rho | ¬ Function.Injective rho} by
    rw [← hmapEq, PMF.toOuterMeasure_map_apply]; rfl]
  exact uniform_not_injective_le (M := M) (α := T.Seed)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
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
    dsimp only [unifiedStateDist, proj]; rw [ucfg.encSecretDist_eq]
    simp [PMF.map, PMF.bind_bind, PMF.bind_const, Function.comp_def]
  rw [show (unifiedStateDist ucfg).toOuterMeasure
        {x | ucfg.cfg.alg.pkeDecrypt x.s
          (ucfg.cfg.alg.pkeEncrypt x.rStar (ucfg.cfg.alg.derivePk x.s (x.rho ucfg.cfg.challengeIdx))
            x.mStar) ≠ x.mStar} =
      ((unifiedStateDist ucfg).map proj).toOuterMeasure
        {p | ucfg.cfg.alg.pkeDecrypt p.1
          (ucfg.cfg.alg.pkeEncrypt p.2.2.2
            (ucfg.cfg.alg.derivePk p.1 (p.2.1 ucfg.cfg.challengeIdx)) p.2.2.1) ≠ p.2.2.1} by
    rw [PMF.toOuterMeasure_map_apply]; rfl, hmapEq]
  simp only [PMF.toOuterMeasure_bind_apply]
  refine (ENNReal.tsum_le_tsum fun s => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun rho => mul_le_mul_right
      (ENNReal.tsum_le_tsum fun mStar => mul_le_mul_right
        (by simpa [PMF.toOuterMeasure_map_apply] using hDFR s (rho ucfg.cfg.challengeIdx) mStar) _) _) _).trans_eq ?_
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Shared Game 1 → Game 3 outer-bind reduction over `unifiedStateDist` for any wrapper
`wrap` preserving `CcaQueryBound` (used by both `unified_prHitRe_le` and `unified_hop5_le`). -/
private theorem unified_pubLog_game1_to_game3_le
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
    (A : UnifiedCcaAdversary T M) (b : Bool)
    (wrap : T.Msg → DecapQuery T → CcaAdversary T Bool → CcaAdversary T Bool)
    (hwrapQB : ∀ mStar ch X {qRO qD}, CcaQueryBound X qRO qD → CcaQueryBound (wrap mStar ch X) qRO qD) :
    let mkView (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
        (kStar : T.AeadKey) : PublicView T M :=
      ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
        (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
          (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
        (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
    let mkPk (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
        (kStar : T.AeadKey) : Fin M → T.Div × T.Pk :=
      fun j => (ucfg.cfg.diversifiers j, (mkView s rho mStar rStar kStar).pubKeys j)
    let mkLog (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) (rStar : T.FoRand)
        (pkhStar : T.PkHash) (cthStar : T.CtHash) :=
      ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
        (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
          (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar) pkhStar cthStar
    pmfDist
      (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            ucfg.cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.Seed).bind fun unpubSeed =>
                      let v := mkView s rho mStar rStar kStar
                      ((compileCcaGame1 ucfg.cfg.alg s (mkPk s rho mStar rStar kStar) unpubSeed
                        ucfg.cfg.ivkC v.challenge (wrap mStar v.challenge (A.run v))).runRandom
                        (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst)
      (ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            ucfg.cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    let v := mkView s rho mStar rStar kStar
                    let pk := mkPk s rho mStar rStar kStar
                    ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
                      compileCcaGame2 ucfg.cfg.alg pk pubPkh ucfg.cfg.ivkC v.challenge
                        (wrap mStar v.challenge (A.run v)) []).runRandom
                      (mkLog s rho mStar rStar pkhStar cthStar)).map Prod.fst) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead := by
  intro mkView mkPk mkLog
  let u12 := u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead
  refine pmfDist_bind_const_le _ _ _ fun s => ?_
  refine (pmfDist_bind_split_le (uniform (Fin M → T.Seed)) _ _
    {rho | ¬ Function.Injective rho} (ε := (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12)
    fun rho hrho => ?_).trans
    ((add_le_add (uniform_not_injective_le (M := M) (α := T.Seed)) le_rfl).trans_eq
      (by dsimp only [u12]; ac_rfl))
  have hinjRho : Function.Injective rho := not_not.mp hrho
  refine pmfDist_bind_const_le _ _ _ fun mStar =>
    pmfDist_bind_const_le _ _ _ fun rStar =>
    pmfDist_bind_const_le _ _ _ fun kStar => ?_
  have hinjPk : Function.Injective fun j => (mkPk s rho mStar rStar kStar j).2 := by
    intro j₁ j₂ h
    dsimp only [mkPk, mkView, Game234Config.toPublicView] at h
    rw [ucfg.encodePk_roundProd, ucfg.encodePk_roundProd] at h
    exact hinjRho (hderivePkInj s h)
  have hDFRs : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s
          (ucfg.cfg.alg.pkeEncrypt r (mkPk s rho mStar rStar kStar j).2 m) ≠ m} ≤ δ_DFR := by
    intro j m; dsimp only [mkPk, mkView, Game234Config.toPublicView]
    rw [ucfg.encodePk_roundProd]; exact hDFR s (rho j) m
  exact game1Dec_pubLog_to_game3_le ucfg.cfg.alg s (mkPk s rho mStar rStar kStar) hinjPk
    ucfg.cfg.ivkC (mkView s rho mStar rStar kStar).challenge
    (ucfg.cfg.encodePk (rho ucfg.cfg.challengeIdx)
      (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s))
    hDFRs hSpread hAead (hwrapQB mStar _ _ (A.queryBound _))

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
private theorem unified_prAnyKdfPub_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} ≤
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret :=
  (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (by
    have hqb : (x.trComp ucfg A b).QueryBound (ccaGame1Budget A.qRO A.qD) :=
      compileCcaGame1SkipChalFo_queryBound ucfg.cfg.alg x.s (x.pubKeys ucfg b)
        x.unpubSeed ucfg.cfg.ivkC (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar
        (guardCtStarTrack_queryBound _ _ (A.queryBound _) [] false)
    simpa only [ccaGame1Budget] using runRandom_anyKdfSsHit_prob_le (x.trComp ucfg A b) hqb
      (x.logPub ucfg) (by simp [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count])) _).trans_eq
    (pmf_tsum_mul_const _ _)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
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
    simpa [HasForgeHit] using pmf_toOuterMeasure_eq_map_bool
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)) fun y =>
        decide (∃ c' ∈ y.1.2.1, c' ≠ ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b) ∧
          (ucfg.cfg.alg.aeadDecrypt x.kStar c').isSome)
  simp_rw [hpt]
  change ((unifiedStateDist ucfg).bind _) true = aeadIntCtxtAdvantage _ _ _
  congr 1
  dsimp only [unifiedStateDist, unifiedIntCtxtAdversary, UnifiedState.trComp, UnifiedState.logPub,
    UnifiedState.pubKeys, UnifiedState.view, UnifiedState.inst, UnifiedState.ctRaw]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  calc _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun _ =>
            (uniform (Fin M → T.Seed)).bind fun _ =>
              (uniform T.Msg).bind fun _ =>
                ucfg.cfg.pke.encSecretDist.bind fun _ =>
                  (uniform T.AeadKey).bind fun _ =>
                    (uniform T.PkHash).bind fun _ =>
                      (uniform T.CtHash).bind fun _ => _) := by
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg _ (funext fun _ => congrArg _ (funext fun _ => swap_pkh_cth_aead _))))
    _ = _ := by
        calc _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun _ =>
                  (uniform (Fin M → T.Seed)).bind fun _ =>
                    (uniform T.Msg).bind fun _ =>
                      (uniform T.AeadKey).bind fun _ =>
                        ucfg.cfg.pke.encSecretDist.bind fun _ => _) :=
              congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
                congrArg _ (funext fun _ => PMF.bind_comm _ _ _)))
          _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun _ =>
                (uniform (Fin M → T.Seed)).bind fun _ =>
                  (uniform T.AeadKey).bind fun _ =>
                    (uniform T.Msg).bind fun _ => _) :=
              congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.bind_comm _ _ _))
          _ = (ucfg.cfg.pke.keyCfg.secretDist.bind fun _ =>
                (uniform T.AeadKey).bind fun _ =>
                  (uniform (Fin M → T.Seed)).bind fun _ => _) :=
              congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
          _ = _ := PMF.bind_comm _ _ _

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
private theorem pubLog_noCol {T : XiphosTypes} (pk : T.Pk) (pkh : T.PkHash)
    (ct : T.Ct) (cth : T.CtHash) (i : XiphosOracleId) (hi : i = .H_pk ∨ i = .H_ct) :
    ¬ OracleSpec.Log.HasCollision
        ([⟨⟨.H_pk, pk⟩, pkh⟩, ⟨⟨.H_ct, ct⟩, cth⟩] : (xiphosOracleSpec T).Log) i := by
  rintro ⟨x1, x2, r, hne, h1, h2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases hi with rfl | rfl
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hne ((eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h1).1).2).trans
        (eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h2).1).2).symm)
    · exact absurd (Sigma.mk.inj (Sigma.mk.inj h2).1).1 (by decide)
    · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
    · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
    · exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
    · exact absurd (Sigma.mk.inj (Sigma.mk.inj h2).1).1 (by decide)
    · exact hne ((eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h1).1).2).trans
        (eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h2).1).2).symm)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
private theorem unified_prBadLogPub_le
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} ≤
      ((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
      ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed :=
  (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (by
    have hqb : (x.trComp ucfg A b).QueryBound (ccaGame1Budget A.qRO A.qD) :=
      compileCcaGame1SkipChalFo_queryBound ucfg.cfg.alg x.s (x.pubKeys ucfg b)
        x.unpubSeed ucfg.cfg.ivkC (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar
        (guardCtStarTrack_queryBound _ _ (A.queryBound _) [] false)
    have hnodup : (x.logPub ucfg).NodupKeys := by
      simp [UnifiedState.logPub, Game234Config.pubLog, List.NodupKeys, List.keys]
    have hcolPk := runRandom_collision_prob_le_of_init hqb .H_pk hnodup
      (pubLog_noCol _ _ _ _ .H_pk (Or.inl rfl))
    simp only [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count, List.countP_cons,
      List.countP_nil, reduceCtorEq, decide_false, decide_true, zero_add, ccaGame1Budget] at hcolPk
    rw [← add_assoc] at hcolPk
    have hdiv := runRandom_single_target_hit_prob_le (log := x.logPub ucfg) hqb .H_div
      (x.rho ucfg.cfg.challengeIdx) fun t hm => by
        rw [UnifiedState.logPub, Game234Config.pubLog] at hm
        rcases List.mem_cons.mp hm with h1 | hm
        · have := congrArg (fun e => e.1.1) h1; simp at this
        · rcases List.mem_cons.mp hm with h2 | hm
          · have := congrArg (fun e => e.1.1) h2; simp at this
          · cases hm
    simp only [ccaGame1Budget] at hdiv
    exact (pmf_toOuterMeasure_union_le _ _ _).trans (add_le_add hcolPk hdiv)) _).trans_eq
    (pmf_tsum_mul_const _ _)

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
      u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead +
      (mlwrAdvantage ucfg.cfg.pke.keyCfg M
          (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
        ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) := by
  let wrap (mStar : T.Msg) (ch : DecapQuery T) (X : CcaAdversary T Bool) :=
    detectDirectChalHit mStar (guardCtStar ch X) false
  let D_hit_re : PMF Bool :=
    ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform (Fin M → T.Seed)).bind fun rho =>
        (uniform T.Msg).bind fun mStar =>
          ucfg.cfg.pke.encSecretDist.bind fun rStar =>
            (uniform T.AeadKey).bind fun kStar =>
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.Seed).bind fun unpubSeed =>
                    let v := ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                      (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                        (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                      (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                    let pk : Fin M → T.Div × T.Pk := fun j => (ucfg.cfg.diversifiers j, v.pubKeys j)
                    ((compileCcaGame1 ucfg.cfg.alg s pk unpubSeed ucfg.cfg.ivkC v.challenge
                      (wrap mStar v.challenge (A.run v))).runRandom
                      (ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                        (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                          (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                        pkhStar cthStar)).map Prod.fst
  let D_hit_g3 : PMF Bool :=
    ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform (Fin M → T.Seed)).bind fun rho =>
        (uniform T.Msg).bind fun mStar =>
          ucfg.cfg.pke.encSecretDist.bind fun rStar =>
            (uniform T.AeadKey).bind fun kStar =>
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  let v := ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                    (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                      (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                    (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                  let pk : Fin M → T.Div × T.Pk := fun j => (ucfg.cfg.diversifiers j, v.pubKeys j)
                  ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
                    compileCcaGame2 ucfg.cfg.alg pk pubPkh ucfg.cfg.ivkC v.challenge
                      (wrap mStar v.challenge (A.run v)) []).runRandom
                    (ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                      (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                        (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                      pkhStar cthStar)).map Prod.fst
  have hEqRe : (∑' x, (unifiedStateDist ucfg) x *
        ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) =
      D_hit_re true := by
    simp_rw [fun x : UnifiedState T M =>
      pmf_toOuterMeasure_eq_map_bool ((x.reComp ucfg A b).runRandom (x.logPub ucfg)) (fun y => y.1.2.2)]
    change ((unifiedStateDist ucfg).bind _) true = D_hit_re true
    congr 1; dsimp only [unifiedStateDist, D_hit_re, UnifiedState.reComp, UnifiedState.logPub,
      UnifiedState.view, UnifiedState.pubKeys, UnifiedState.inst, UnifiedState.ctRaw, wrap]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext s; congr 1; funext rho; congr 1; funext mStar; congr 1; funext rStar
    rw [swap_pkh_cth_aead]
    congr 1; funext kStar; congr 1; funext pkhStar; congr 1; funext cthStar; congr 1; funext unpubSeed
    exact guardCtStarTrack_hit_map_eq _ _ _ _ _ _ _ _ [] false _
  have hDistHit : pmfDist D_hit_re D_hit_g3 ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead :=
    unified_pubLog_game1_to_game3_le ucfg hderivePkInj hDFR hSpread hAead A b wrap
      fun mStar _ _ _ _ hq => detectDirectChalHit_queryBound mStar (guardCtStar_queryBound _ hq) false
  have hG3HitOw : D_hit_g3 true ≤
      mlwrAdvantage ucfg.cfg.pke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
    have hleGame : D_hit_g3 true ≤
        (mKeyListOwCpaGame ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b)) true := by
      have hcommD : D_hit_g3 =
          ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
            (uniform (Fin M → T.Seed)).bind fun rho =>
              (uniform T.Msg).bind fun mStar =>
                ucfg.cfg.pke.encSecretDist.bind fun rStar =>
                  (uniform T.PkHash).bind fun pkhStar =>
                    (uniform T.CtHash).bind fun cthStar =>
                      (uniform T.AeadKey).bind fun kStar =>
                        let v := ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                          (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                            (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                          (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                        let pk : Fin M → T.Div × T.Pk := fun j => (ucfg.cfg.diversifiers j, v.pubKeys j)
                        ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
                          compileCcaGame2 ucfg.cfg.alg pk pubPkh ucfg.cfg.ivkC v.challenge
                            (wrap mStar v.challenge (A.run v)) []).runRandom
                          (ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                            (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                              (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                            pkhStar cthStar)).map Prod.fst := by
        dsimp only [D_hit_g3]
        congr 1; funext s; congr 1; funext rho; congr 1; funext mStar; congr 1; funext rStar
        refine (PMF.bind_comm (uniform T.AeadKey) (uniform T.PkHash) _).trans ?_
        congr 1; funext pkhStar
        exact PMF.bind_comm (uniform T.AeadKey) (uniform T.CtHash) _
      rw [hcommD]; dsimp only [mKeyListOwCpaGame, mlwrRealDist, unifiedGuardOwCpaAdversary]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.bind_apply]
      refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right
        (ENNReal.tsum_le_tsum fun rho => mul_le_mul_right
          (ENNReal.tsum_le_tsum fun mStar => mul_le_mul_right
            (ENNReal.tsum_le_tsum fun rStar => mul_le_mul_right
              (ENNReal.tsum_le_tsum fun pkhStar => mul_le_mul_right
                (ENNReal.tsum_le_tsum fun cthStar => mul_le_mul_right
                  (ENNReal.tsum_le_tsum fun kStar => mul_le_mul_right ?_ _) _) _) _) _) _) _
      rw [← pmf_toOuterMeasure_eq_map_bool]
      let v0 := ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
        (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
          (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
        (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
      let pk0 : Fin M → T.Div × T.Pk := fun j => (ucfg.cfg.diversifiers j, v0.pubKeys j)
      let l0 := ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
        (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
          (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
        pkhStar cthStar
      let P0 := ((toGuardedGame2Adversary ucfg.cfg.alg A).run v0).runRandom l0
      have hR : (PMF.map (fun L => decide (mStar ∈ L)) (PMF.map (fun y => game23ExtractMessages y.2.keys) P0)) true =
          P0.toOuterMeasure {y | mStar ∈ game23ExtractMessages y.2.keys} := by
        rw [PMF.map_comp]
        simpa [Function.comp_def, decide_eq_true_eq] using
          (pmf_toOuterMeasure_eq_map_bool P0
            (fun y => decide (mStar ∈ game23ExtractMessages y.2.keys))).symm
      change _ ≤ (PMF.map (fun L => decide (mStar ∈ L))
        (PMF.map (fun y => game23ExtractMessages y.2.keys) P0)) true
      rw [hR]
      dsimp only [P0, toGuardedGame2Adversary, toGuardedUnifiedAdversary, toGame2Adversary, toGame2Comp, wrap]
      rw [runRandom_bind (queryPubPkhFin M (fun j => (pk0 j).2)),
        runRandom_bind (queryPubPkhFin M (fun j => (pk0 j).2)),
        PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      exact ENNReal.tsum_le_tsum fun ⟨pubPkh, l1⟩ =>
        mul_le_mul_right (detectDirectChalHit_game2_le_extract ucfg.cfg.alg pk0 pubPkh ucfg.cfg.ivkC
          v0.challenge mStar (guardCtStar v0.challenge (A.run v0)) [] l1) _
    exact hleGame.trans (mKey_listOwCpa_prob_le ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A b))
  rw [hEqRe]
  exact (tsub_le_iff_left.mp (le_max_left _ _)).trans
    ((add_le_add hG3HitOw hDistHit).trans_eq (by ac_rfl))

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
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
    have hsplit : P.toOuterMeasure {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ≤
        P.toOuterMeasure {y | y.1.2.2 = true} +
        P.toOuterMeasure {y | y.2.HasCollision .H_ct} +
        P.toOuterMeasure {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} := by
      rw [pmf_toOuterMeasure_inter_support P]
      refine (P.toOuterMeasure.mono ?_).trans
        ((pmf_toOuterMeasure_union_le P _ _).trans
          (add_le_add (pmf_toOuterMeasure_union_le P _ _) le_rfl))
      rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨q, hq, hqm⟩, hsupp⟩
      rcases guardCtStarTrack_skipChalFo_chalMsgHit_cases ucfg.cfg.alg x.s x.rho hinjRho
          (x.pubKeys ucfg b) (x.pubKeys_snd_eq ucfg b) x.unpubSeed ucfg.cfg.ivkC
          (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar x.pkhStar x.cthStar
          (A.run (x.view ucfg b))
          (by simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.pubKeys,
                UnifiedState.view, Game234Config.toPublicView, UnifiedState.inst])
          (by simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.view,
                Game234Config.toPublicView])
          (fun _ => by simp [UnifiedState.logPub, Game234Config.pubLog, List.keys])
          hsupp (hq.elim (fun h => Or.inl (h ▸ hqm)) (fun h => Or.inr (h ▸ hqm)))
        with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    have hb2 := (skipChalFo_vs_game1_on_pubLog_le ucfg.cfg.alg x.s x.rho hinjRho
      (x.pubKeys ucfg b) (x.pubKeys_snd_eq ucfg b) x.unpubSeed ucfg.cfg.ivkC
      (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar x.pkhStar hSpread
      (A.queryBound (x.view ucfg b)) (acc := []) (hit := false) (log := x.logPub ucfg)
      (by simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.pubKeys,
            UnifiedState.view, Game234Config.toPublicView, UnifiedState.inst])
      (by simp [UnifiedState.logPub, Game234Config.pubLog, List.dlookup])
      {o | o.2.2 = true}).1
    have hqb : (x.trComp ucfg A b).QueryBound (ccaGame1Budget A.qRO A.qD) :=
      compileCcaGame1SkipChalFo_queryBound ucfg.cfg.alg x.s (x.pubKeys ucfg b)
        x.unpubSeed ucfg.cfg.ivkC (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar
        (guardCtStarTrack_queryBound _ _ (A.queryBound _) [] false)
    have hcolCt : ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | y.2.HasCollision .H_ct} ≤
        ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash := by
      have h := runRandom_collision_prob_le_of_init (log := x.logPub ucfg) hqb .H_ct
        (by simp [UnifiedState.logPub, Game234Config.pubLog, List.NodupKeys, List.keys])
        (by simp only [UnifiedState.logPub, Game234Config.pubLog]; exact pubLog_noCol _ _ _ _ .H_ct (Or.inr rfl))
      simp only [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count, List.countP_cons,
        List.countP_nil, reduceCtorEq, decide_false, decide_true, ↓reduceIte, zero_add, add_zero,
        ccaGame1Budget] at h
      exact h.trans_eq (by rw [← add_assoc])
    exact (hsplit.trans (add_le_add (add_le_add hb2 hcolCt) le_rfl)).trans_eq
      (by simp only [P, UnifiedState.trComp, UnifiedState.reComp, Set.mem_ofPred_eq]; ring)
  calc _ ≤ ∑' x, ({x : UnifiedState T M | ¬ Function.Injective x.rho}.indicator (unifiedStateDist ucfg) x +
          (unifiedStateDist ucfg) x *
            (2 * ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
             2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
               {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
             2 * ((A.qD : ℝ≥0∞) * γ) +
             ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash)) :=
        ENNReal.tsum_le_tsum fun x => by
          by_cases hrho : Function.Injective x.rho
          · rw [Set.indicator_of_notMem (by simp [hrho]), zero_add]
            exact mul_le_mul_right (hstep x hrho) _
          · rw [Set.indicator_of_mem (show x ∈ {x : UnifiedState T M | ¬ Function.Injective x.rho} from hrho)]
            exact ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _)).trans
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
  let cfg := ucfg.cfg; let alg := cfg.alg; let μ := unifiedStateDist ucfg
  let G1_tr_g2 : PMF Bool := μ.bind fun x => (uniform T.SharedSecret).bind fun ssStar =>
    ((x.trComp ucfg A b).runRandom (x.log2 ucfg ssStar)).map fun y => y.1.1
  let G1_tr_g25 : PMF Bool := μ.bind fun x => (uniform T.SharedSecret).bind fun ssStar =>
    ((x.trComp ucfg A b).runRandom (x.log25 ucfg ssStar)).map fun y => y.1.1
  let G1_tr_pub : PMF Bool := μ.bind fun x =>
    ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1
  let Fother (ssStar : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
    {q | ∃ ec ep, (ec, ep) ≠ (cfg.challengeEcdhSS, cfg.epkStar) ∧ q = ⟨.H_KDF, (ec, ep, ssStar)⟩}
  have hagree2_25 (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q, q ∉ x.Kmsg → (x.log2 ucfg ss).dlookup q = (x.log25 ucfg ss).dlookup q :=
    fun _ hq => by
      simp [UnifiedState.log2, UnifiedState.log25, Game234Config.game2Log, List.dlookup,
        Ne.symm (fun h => hq (Or.inl h)), Ne.symm (fun h => hq (Or.inr h))]
  have hagree25_pub (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q, q ∉ UnifiedState.Kkdf ucfg ss → (x.log25 ucfg ss).dlookup q = (x.logPub ucfg).dlookup q :=
    fun _ hq => by
      simp [UnifiedState.log25, UnifiedState.logPub, Game234Config.game25Log, List.dlookup,
        Ne.symm hq]
  have hKmsgNot25 (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q ∈ x.Kmsg, q ∉ (x.log25 ucfg ss).keys :=
    fun _ hq => by rcases hq with rfl | rfl <;>
      simp [UnifiedState.log25, Game234Config.game25Log, Game234Config.pubLog, List.keys]
  have hKkdfNotPub (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q ∈ UnifiedState.Kkdf ucfg ss, q ∉ (x.logPub ucfg).keys :=
    fun _ hq => by rcases hq with rfl; simp [UnifiedState.logPub, Game234Config.pubLog, List.keys]
  have hKkdfSub (x : UnifiedState T M) (ss : T.SharedSecret) :
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ UnifiedState.Kkdf ucfg ss, q ∈ y.2.keys} ≤
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys} :=
    ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono
      fun _ ⟨_, hq, hm⟩ => by rcases hq with rfl; exact ⟨cfg.challengeEcdhSS, cfg.epkStar, hm⟩
  have hKmsg25_le (x : UnifiedState T M) (ss : T.SharedSecret) :=
    (runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b) (UnifiedState.Kkdf ucfg ss) x.Kmsg
      (hagree25_pub x ss) (hKkdfNotPub x ss) (hKmsgNot25 x ss)
      (fun _ hq => by rcases hq with rfl | rfl <;> simp [UnifiedState.logPub, Game234Config.pubLog, List.keys])
      (fun _ hq hk => by rcases hq with rfl | rfl <;> cases hk)).trans
      (add_le_add le_rfl (hKkdfSub x ss))
  have hHop1 : pmfDist (unifiedGame1Dist ucfg A b) G1_tr_g2 ≤
      δ_DFR +
      (∑' x, μ x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1}) +
      2 * (∑' x, μ x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}) +
      5 * (∑' x, μ x * ∑' ss : T.SharedSecret, (uniform T.SharedSecret) ss *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys}) +
      (A.qD : ℝ≥0∞) * ε_aead := by
    have hG1Eq : unifiedGame1Dist ucfg A b =
        μ.bind fun x => (uniform T.SharedSecret).bind fun ss =>
          let v := x.view ucfg b
          ((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC v.challenge
            (A.run v)).runRandom (x.log2 ucfg ss)).map Prod.fst := by
      rw [unifiedGame1Dist_eq_game2Log]
      dsimp only [μ, unifiedStateDist, UnifiedState.log2, UnifiedState.view, UnifiedState.pubKeys,
        UnifiedState.inst, UnifiedState.ctRaw]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun _ => PMF.bind_comm _ _ _))))))))
    rw [hG1Eq]
    refine (pmfDist_bind_split_sum_le μ _ _
      {x | alg.pkeDecrypt x.s (alg.pkeEncrypt x.rStar (alg.derivePk x.s (x.rho cfg.challengeIdx)) x.mStar) ≠ x.mStar}
      (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1} +
        2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
        5 * (∑' ss : T.SharedSecret, (uniform T.SharedSecret) ss *
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys}) +
        (A.qD : ℝ≥0∞) * ε_aead) fun x _ hx => ?_).trans ?_
    · have hctS := x.ctX_eq ucfg b
      have hdec : alg.pkeDecrypt x.s (x.view ucfg b).challenge.ctX = x.mStar := by
        rw [hctS, x.pubKeys_snd_eq]; exact not_not.mp hx
      refine (pmfDist_bind_le (uniform T.SharedSecret) _ _
        (fun ss => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1} +
          2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
          5 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys} +
          (A.qD : ℝ≥0∞) * ε_aead) fun ss => ?_).trans_eq (by
          simp_rw [mul_add, ENNReal.tsum_add, ← mul_assoc, mul_comm ((uniform T.SharedSecret) _) 5,
            mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
            (uniform T.SharedSecret).tsum_coe, one_mul])
      have hka : alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk = cfg.challengeEcdhSS := rfl
      have hnoKdf2 : ¬ HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
          (x.view ucfg b).challenge.epk ss (x.log2 ucfg ss) := by
        rintro ⟨ec, ep, hne, hm⟩
        simp only [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
          Game234Config.pubLog, List.keys, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h
        · cases h
        · cases h
        · have hEq := eq_of_heq (Sigma.mk.inj h).2
          exact hne (Prod.ext ((Prod.mk.inj hEq).1.trans hka.symm) (Prod.mk.inj (Prod.mk.inj hEq).2).1)
        · cases h
        · cases h
      have hA := guardCtStar_game1_fixed_le alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
        (x.view ucfg b).challenge cfg.challengeIdx x.mStar x.pkhStar x.rStar x.cthStar ss
        x.kStar hAead hdec hctS (A.queryBound (x.view ucfg b)) (E := ({true} : Set Bool))
        (acc := []) (hit := false) (log := x.log2 ucfg ss)
        (by simp [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
              Game234Config.pubLog, UnifiedState.pubKeys, UnifiedState.view,
              Game234Config.toPublicView, UnifiedState.inst, cfg, List.dlookup])
        (by simp [UnifiedState.log2, Game234Config.game2Log])
        (by simp [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
              Game234Config.pubLog, UnifiedState.view, Game234Config.toPublicView, List.dlookup])
        (by simp [UnifiedState.log2, Game234Config.game2Log, List.dlookup])
        (by simp [UnifiedState.log2, Game234Config.game2Log, Game234Config.game25Log,
              UnifiedState.view, Game234Config.toPublicView, Game234Config.challengeEcdhSS,
              alg, cfg, List.dlookup])
        hnoKdf2
      have hdistA : pmfDist
          (((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
            (x.view ucfg b).challenge (A.run (x.view ucfg b))).runRandom
            (x.log2 ucfg ss)).map Prod.fst)
          (((x.trComp ucfg A b).runRandom (x.log2 ucfg ss)).map fun y => y.1.1) ≤
          ((x.trComp ucfg A b).runRandom (x.log2 ucfg ss)).toOuterMeasure
            {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} +
          ((x.trComp ucfg A b).runRandom (x.log2 ucfg ss)).toOuterMeasure
            {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
              (x.view ucfg b).challenge.epk ss y.2} +
          (A.qD : ℝ≥0∞) * ε_aead := by
        have hp1 := pmf_toOuterMeasure_eq_map_true
          ((compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
            (x.view ucfg b).challenge (A.run (x.view ucfg b))).runRandom (x.log2 ucfg ss)) Prod.fst
        have hp2 := pmf_toOuterMeasure_eq_map_true
          ((x.trComp ucfg A b).runRandom (x.log2 ucfg ss)) (fun y => y.1.1)
        exact max_le
          (tsub_le_iff_left.mpr (by rw [← hp1, ← hp2]; simpa [UnifiedState.trComp, add_assoc] using hA.1))
          (tsub_le_iff_left.mpr (by rw [← hp1, ← hp2]; simpa [UnifiedState.trComp, add_assoc] using hA.2))
      have hF_le :
          ((x.trComp ucfg A b).runRandom (x.log2 ucfg ss)).toOuterMeasure
            {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} ≤
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} +
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
          2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys} :=
        ((runRandom_identical_until_bad_le (A := x.trComp ucfg A b) (hagree2_25 x ss)
          {o | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt o.2.1}).1.trans
          (add_le_add
            (((runRandom_identical_until_bad_le (A := x.trComp ucfg A b) (hagree25_pub x ss)
              {o | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt o.2.1}).1).trans
              (add_le_add le_rfl (hKkdfSub x ss)))
            (hKmsg25_le x ss))).trans_eq (by simp only [Set.mem_ofPred_eq]; ring)
      have hFotherNot2 : ∀ q ∈ Fother ss, q ∉ (x.log2 ucfg ss).keys :=
        fun _ ⟨ec, ep, hne, h⟩ hm => by subst h; exact hnoKdf2 ⟨ec, ep, by rwa [hka], hm⟩
      have hFotherNot25 : ∀ q ∈ Fother ss, q ∉ (x.log25 ucfg ss).keys :=
        fun q hq hm => hFotherNot2 q hq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have hFotherSub :
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ Fother ss, q ∈ y.2.keys} ≤
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys} :=
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono
          fun _ ⟨_, ⟨ec, ep, _, rfl⟩, hm⟩ => ⟨ec, ep, hm⟩
      have hK_le :
          ((x.trComp ucfg A b).runRandom (x.log2 ucfg ss)).toOuterMeasure
            {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
              (x.view ucfg b).challenge.epk ss y.2} ≤
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} +
          3 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys} := by
        rw [show {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
            HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
              (x.view ucfg b).challenge.epk ss y.2} = {y | ∃ q ∈ Fother ss, q ∈ y.2.keys} by
          ext; exact ⟨fun ⟨ec, ep, hne, hm⟩ => ⟨_, ⟨ec, ep, by rwa [← hka], rfl⟩, hm⟩,
            fun ⟨_, ⟨ec, ep, hne, rfl⟩, hm⟩ => ⟨ec, ep, by rwa [hka], hm⟩⟩]
        exact ((runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b) x.Kmsg (Fother ss)
          (hagree2_25 x ss) (hKmsgNot25 x ss) hFotherNot2 hFotherNot25
          (by rintro _ ⟨_, _, _, rfl⟩ (h | h) <;> cases h)).trans
          (add_le_add
            ((runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b)
              (UnifiedState.Kkdf ucfg ss) (Fother ss) (hagree25_pub x ss) (hKkdfNotPub x ss)
              hFotherNot25 (fun q hq hm => hFotherNot25 q hq (List.mem_cons_of_mem _ hm))
              (by rintro _ ⟨_, _, hne, rfl⟩ hk
                  have hEq := eq_of_heq (Sigma.mk.inj hk).2
                  exact hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1))).trans
              (add_le_add hFotherSub (hKkdfSub x ss)))
            (hKmsg25_le x ss))).trans_eq (by ring)
      exact (hdistA.trans (add_le_add (add_le_add hF_le hK_le) le_rfl)).trans_eq (by
        simp only [UnifiedState.view, Game234Config.toPublicView]; ring)
    · simp_rw [mul_add, ENNReal.tsum_add, ← mul_assoc, mul_comm (μ _) 2, mul_comm (μ _) 5,
        mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      exact (add_le_add (unifiedStateDist_badDfr_le ucfg hDFR) le_rfl).trans_eq (by
        simp_rw [mul_comm (μ _)]; ring)
  have hHop2 : pmfDist G1_tr_g2 G1_tr_g25 ≤
      (∑' x, μ x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}) +
      (∑' x, μ x * ∑' ss : T.SharedSecret, (uniform T.SharedSecret) ss *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys}) :=
    (pmfDist_bind_le μ _ _ _ fun x =>
      (pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun ss => by
        have h := runRandom_identical_until_bad_le (A := x.trComp ucfg A b)
          (hagree2_25 x ss) {o | o.1 = true}
        exact (pmfDist_map_fst1_le _ _ h.1 h.2).trans (hKmsg25_le x ss)).trans_eq
        (by simp_rw [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right,
          (uniform T.SharedSecret).tsum_coe, one_mul])).trans_eq
      (by simp_rw [mul_add]; exact ENNReal.tsum_add)
  have hHop3 : pmfDist G1_tr_g25 G1_tr_pub ≤
      ∑' x, μ x * ∑' ss : T.SharedSecret, (uniform T.SharedSecret) ss *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys} := by
    rw [show G1_tr_pub = μ.bind fun x => (uniform T.SharedSecret).bind fun _ =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1 from by
      dsimp only [G1_tr_pub]; congr 1; funext x; exact (PMF.bind_const _ _).symm]
    exact pmfDist_bind_le μ _ _ _ fun x =>
      pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun ss => by
        have h := runRandom_identical_until_bad_le (A := x.trComp ucfg A b)
          (hagree25_pub x ss) {o | o.1 = true}
        exact (pmfDist_map_fst1_le _ _ h.1 h.2).trans (hKkdfSub x ss)
  refine ((pmfDist_triangle _ G1_tr_g2 _).trans
    (add_le_add hHop1 ((pmfDist_triangle _ G1_tr_g25 _).trans (add_le_add hHop2 hHop3)))).trans ?_
  calc _ = δ_DFR +
        (∑' x, μ x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1}) +
        3 * (∑' x, μ x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}) +
        7 * (∑' x, μ x * ∑' ss : T.SharedSecret, (uniform T.SharedSecret) ss *
          ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys}) +
        (A.qD : ℝ≥0∞) * ε_aead := by ring
    _ ≤ _ := by
        rw [unified_prForgePub_eq ucfg A b]
        have hk := unified_prAnyKdfPub_le ucfg A b
        gcongr

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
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
  refine (pmfDist_bind_split_sum_le (unifiedStateDist ucfg) _ _ {x | ¬ Function.Injective x.rho}
    (fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2} +
      2 * ((A.qD : ℝ≥0∞) * γ)) fun x _ hx => ?_).trans ?_
  · have hb2 := skipChalFo_vs_game1_on_pubLog_le ucfg.cfg.alg x.s x.rho (not_not.mp hx)
      (x.pubKeys ucfg b) (x.pubKeys_snd_eq ucfg b) x.unpubSeed ucfg.cfg.ivkC
      (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar x.pkhStar hSpread
      (A.queryBound (x.view ucfg b)) (E := {o | o.1 = true}) (acc := []) (hit := false)
      (log := x.logPub ucfg)
      (by simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.pubKeys, UnifiedState.view,
            Game234Config.toPublicView, UnifiedState.inst])
      (by simp [UnifiedState.logPub, Game234Config.pubLog, List.dlookup])
    have hmul : (A.qD : ℝ≥0∞) * (2 * γ) = 2 * ((A.qD : ℝ≥0∞) * γ) := by ring
    exact pmfDist_map_fst1_le _ _
      (by simpa [UnifiedState.trComp, UnifiedState.reComp, hmul, add_assoc] using hb2.1)
      (by simpa [UnifiedState.trComp, UnifiedState.reComp, hmul, add_assoc] using hb2.2)
  · simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
      (unifiedStateDist ucfg).tsum_coe, one_mul]
    exact (add_le_add (unifiedStateDist_badRho_le ucfg) le_rfl).trans_eq (by ac_rfl)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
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
      u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead := by
  have hEqRe : ((unifiedStateDist ucfg).bind fun x =>
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) =
      ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            ucfg.cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.Seed).bind fun unpubSeed =>
                      let v := ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                        (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                          (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                        (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                      let pk : Fin M → T.Div × T.Pk := fun j => (ucfg.cfg.diversifiers j, v.pubKeys j)
                      ((compileCcaGame1 ucfg.cfg.alg s pk unpubSeed ucfg.cfg.ivkC v.challenge
                        (guardCtStar v.challenge (A.run v))).runRandom
                        (ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                          (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                            (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                          pkhStar cthStar)).map Prod.fst := by
    dsimp only [unifiedStateDist, UnifiedState.reComp, UnifiedState.logPub, UnifiedState.view,
      UnifiedState.pubKeys, UnifiedState.inst, UnifiedState.ctRaw]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))
    rw [swap_pkh_cth_aead]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        guardCtStarTrack_fst_map_eq _ _ _ _ _ _ _ _ [] false _))))
  have hEqG3g : game3Dist ucfg.cfg (toGuardedGame2Adversary ucfg.cfg.alg A) b =
      ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            ucfg.cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    let v := ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                      (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                        (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                      (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
                    let pk : Fin M → T.Div × T.Pk := fun j => (ucfg.cfg.diversifiers j, v.pubKeys j)
                    ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
                      compileCcaGame2 ucfg.cfg.alg pk pubPkh ucfg.cfg.ivkC v.challenge
                        (guardCtStar v.challenge (A.run v)) []).runRandom
                      (ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.pke.keyCfg.roundProd (rho j) s)
                        (ucfg.cfg.pke.encrypt (rho ucfg.cfg.challengeIdx)
                          (ucfg.cfg.pke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) rStar mStar)
                        pkhStar cthStar)).map Prod.fst := by
    dsimp only [game3Dist, mlwrRealDist, toGuardedGame2Adversary, toGuardedUnifiedAdversary,
      toGame2Adversary, toGame2Comp]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ => swap_pkh_cth_aead _))))
  rw [hEqRe, hEqG3g]
  exact unified_pubLog_game1_to_game3_le ucfg hderivePkInj hDFR hSpread hAead A b
    (fun _ ch X => guardCtStar ch X) (fun _ _ _ _ _ hq => guardCtStar_queryBound _ hq)

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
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
  have hSwap (B : Game2Adversary T M) :
      game3Dist cfg B b =
      cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.Msg).bind fun mStar =>
            cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    let v := cfg.toPublicView (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
                      (cfg.pke.encrypt (rho cfg.challengeIdx)
                        (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar)
                      (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                    ((B.run v).runRandom
                      (cfg.pubLog (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
                        (cfg.pke.encrypt (rho cfg.challengeIdx)
                          (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar)
                        pkhStar cthStar)).map Prod.fst := by
    dsimp only [game3Dist, mlwrRealDist]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ => swap_pkh_cth_aead _))))
  change pmfDist (game3Dist cfg (toGuardedGame2Adversary cfg.alg A) b)
    (game3Dist cfg (toGame2Adversary cfg.alg A) b) ≤ _
  rw [hSwap, hSwap]
  refine pmfDist_bind_const_le _ _ _ fun s => ?_
  refine (pmfDist_bind_split_le (uniform (Fin M → T.Seed)) _ _ {rho | ¬ Function.Injective rho}
    (ε := (M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ)
    fun rho hrho => ?_).trans
    ((add_le_add (uniform_not_injective_le (M := M) (α := T.Seed)) le_rfl).trans_eq (by ac_rfl))
  have hinjRho : Function.Injective rho := not_not.mp hrho
  refine pmfDist_bind_const_le _ _ _ fun mStar =>
    pmfDist_bind_const_le _ _ _ fun rStar =>
    pmfDist_bind_const_le _ _ _ fun kStar => ?_
  let v := cfg.toPublicView (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
    (cfg.pke.encrypt (rho cfg.challengeIdx)
      (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar)
    (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
  have hinjPk : Function.Injective v.pubKeys := by
    intro j₁ j₂ h; dsimp only [v, Game234Config.toPublicView] at h
    rw [ucfg.encodePk_roundProd, ucfg.encodePk_roundProd] at h
    exact hinjRho (hderivePkInj s h)
  dsimp only [Game234Config.pubLog, toGuardedGame2Adversary, toGuardedUnifiedAdversary,
    toGame2Adversary, toGame2Comp]
  rw [pubLog_runRandom_fst_eq_nil, pubLog_runRandom_fst_eq_nil,
    queryPubPkhFin_runRandom_bind_eq M v.pubKeys hinjPk [] (fun _ => rfl),
    queryPubPkhFin_runRandom_bind_eq M v.pubKeys hinjPk [] (fun _ => rfl)]
  refine (pmfDist_bind_split_le (uniform (Fin M → T.PkHash)) _ _
    {pubPkh | ¬ Function.Injective pubPkh} (ε := (A.qRO .H_FO : ℝ≥0∞) * γ)
    fun pubPkh hpubPkh => ?_).trans
    (add_le_add (uniform_not_injective_le (M := M) (α := T.PkHash)) le_rfl)
  have hsync0 : FoLogSynced [] (pkLog v.pubKeys pubPkh ++ []) :=
    ⟨(fun _ _ _ hm => by cases hm), fun _ _ _ hl => by
      rw [List.append_nil, pkLog_dlookup_none _ _ _ (fun _ h => by cases h)] at hl; cases hl⟩
  exact game3_guarded_to_unguarded_fixed_le cfg.alg (fun j => (v.diversifiers j, v.pubKeys j))
    pubPkh (not_not.mp hpubPkh) cfg.ivkC v.challenge hSpread (A.queryBound v) hsync0
    fun _ _ _ hm => by cases hm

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
  have h123 := unified_hop123_le ucfg hDFR hAead A b
  have h4 := unified_hop4_le ucfg hSpread A b
  have h5 := unified_hop5_le ucfg hderivePkInj hDFR hSpread hAead A b
  have h6 := unified_hop6_le ucfg hderivePkInj hSpread A b
  have hKmsg := unified_prKmsgPub_le ucfg hSpread A b
  have hHitRe := unified_prHitRe_le ucfg hderivePkInj hDFR hSpread hAead A b
  have hBadLog := unified_prBadLogPub_le ucfg A b
  have htri := (pmfDist_triangle (unifiedGame1Dist ucfg A b) _ (unifiedGame3Dist ucfg A b)).trans
    (add_le_add h123 ((pmfDist_triangle _ _ _).trans
      (add_le_add h4 ((pmfDist_triangle _ _ _).trans (add_le_add h5 h6)))))
  have h123' := h123.trans (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_right hKmsg 3)) le_rfl) le_rfl)
  dsimp only [u12Err, u12] at h5 hHitRe ⊢
  calc pmfDist (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b)
      ≤ _ := (pmfDist_triangle (unifiedGame1Dist ucfg A b) _ (unifiedGame3Dist ucfg A b)).trans
        (add_le_add h123' ((pmfDist_triangle _ _ _).trans
          (add_le_add h4 ((pmfDist_triangle _ _ _).trans (add_le_add h5 h6)))))
    _ = δ_DFR + aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
          (A.qD : ℝ≥0∞) * ε_aead + u12 +
          7 * (∑' x, (unifiedStateDist ucfg) x * ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
          7 * (∑' x, (unifiedStateDist ucfg) x * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2}) +
          7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
          3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
          8 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
          6 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
          2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by ring
    _ ≤ δ_DFR + aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
          (A.qD : ℝ≥0∞) * ε_aead + u12 +
          7 * ((M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12 + owCpa) +
          7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
            ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
          7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
          3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
          8 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
          6 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
          2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by
        gcongr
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
  refine (pmfDist_triangle _ (unifiedGame3Dist ucfg A b) _).trans ?_
  rw [hsymm]
  exact (add_le_add h13 h23).trans_eq (by dsimp only [u12, owCpaGuard, owCpaG2]; ring)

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
  exact ((pmfDist_triangle _ (unifiedGame1Dist ucfg A b) _).trans
    (add_le_add (unified_game01_hop_prob_le ucfg A b)
      ((pmfDist_triangle _ (unifiedGame3Dist ucfg A b) _).trans
        (add_le_add (unified_game13_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A b)
          (unified_game34_hop_prob_le ucfg A b))))).trans_eq (by dsimp only [u12, owCpa]; ring)

/-- **End-to-end Unified Classical-ROM IND-CCA2 + Berik U-12 Theorem (through Game 4).**
For ONE single adaptive `UnifiedCcaAdversary A` holding classical `ivk_c` and querying all seven
random oracles and the 3-outcome `O_Dec^{U12}` oracle (`botStage1 | botStage2 | note`), chains
`unifiedGame0Dist ucfg A false → unifiedGame4Dist ucfg A false → unifiedGame4Dist ucfg A true →
unifiedGame0Dist ucfg A true` via a single `pmfDist` triangle inequality (zero un-wired
multi-adversary bundling, zero factor-of-`M` MLWR hybrid loss). Classical ROM only. -/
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
  have h4 := game4_aead_indCpa_prob_le ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)
  have hsymm : pmfDist (unifiedGame4Dist ucfg A true) (unifiedGame0Dist ucfg A true) =
      pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame4Dist ucfg A true) := by
    simp only [pmfDist, max_comm]
  exact ((pmfDist_triangle _ (unifiedGame4Dist ucfg A false) _).trans
    (add_le_add h04f ((pmfDist_triangle _ (unifiedGame4Dist ucfg A true) _).trans
      (add_le_add h4 (hsymm ▸ h04t))))).trans_eq
    (by simp only [Game234Config.challengePt, Bool.false_eq_true, ↓reduceIte]; dsimp only [u12]; ring)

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
  have h03 (b : Bool) := (pmfDist_triangle (unifiedGame0Dist ucfg A b)
    (unifiedGame1Dist ucfg A b) (unifiedGame3Dist ucfg A b)).trans
    (add_le_add (unified_game01_hop_prob_le ucfg A b)
      (unified_game13_hop_prob_le ucfg hderivePkInj hDFR hSpread hAead A b))
  have h3 : pmfDist (unifiedGame3Dist ucfg A false) (unifiedGame3Dist ucfg A true) ≤
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game3AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) := by
    unfold unifiedGame3Dist
    rw [game3Dist_eq_aeadIndCpaGame, game3Dist_eq_aeadIndCpaGame]
    exact le_rfl
  have hsymm : pmfDist (unifiedGame3Dist ucfg A true) (unifiedGame0Dist ucfg A true) =
      pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame3Dist ucfg A true) := by
    simp only [pmfDist, max_comm]
  exact ((pmfDist_triangle _ (unifiedGame3Dist ucfg A false) _).trans
    (add_le_add (h03 false) ((pmfDist_triangle _ (unifiedGame3Dist ucfg A true) _).trans
      (add_le_add h3 (hsymm ▸ h03 true))))).trans_eq
    (by simp only [Game234Config.challengePt, Bool.false_eq_true, ↓reduceIte]; dsimp only [u12]; ring)

/-- **Unified bit-guessing IND-CCA2 + Berik U-12 bound.** Converts
`xiphos_unified_rom_ind_cca2_u12_prob_le` into the `1/2 + 1/2 · Adv` guessing-game bound for the
same single `UnifiedCcaAdversary A`. -/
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
  have heq : (guessBitGame (unifiedGame0Dist ucfg A)) true =
      ((uniform Bool).bind fun b =>
        (if b then unifiedGame0Dist ucfg A true else unifiedGame0Dist ucfg A false).map
          fun b' => decide (b' = b)) true := by
    dsimp only [guessBitGame]; congr 2; funext b; cases b <;> rfl
  rw [heq]
  exact (guessBit_le_half_add_half_pmfDist (unifiedGame0Dist ucfg A false)
      (unifiedGame0Dist ucfg A true)).trans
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

private theorem unified_ennreal_div_le_inv_pow {a m k : ℕ} (h : a * 2 ^ k ≤ 2 ^ m) :
    (a : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ m) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
  have hcast : (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k) ≤ (2 : ℝ≥0∞) ^ m := by exact_mod_cast h
  calc (a : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * ((a : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) := by
        rw [mul_comm (a : ℝ≥0∞), ← mul_assoc,
          ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
    _ ≤ _ := by gcongr

private theorem unified_rom_plus_dfr_le {qH qD M dfrExp outExp : ℕ}
    (hdfr : 2 * (1 + 8 * qH) * 2 ^ (outExp + 1) ≤ 2 ^ dfrExp)
    (hrom : (76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + M) +
      20 * ((1 + qH + qD) * (qH + qD) / 2) + 44 * (M * (M - 1) / 2)) * 2 ^ (outExp + 1) ≤ 2 ^ 256) :
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
      ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + M) +
        20 * (1 + qH + qD).choose 2 + 44 * M.choose 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
    ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
  rw [show (1 + qH + qD).choose 2 = (1 + qH + qD) * (qH + qD) / 2 by
        rw [Nat.choose_two_right]; congr 2; omega, Nat.choose_two_right M]
  have hterm1 : 2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ := by
    have hdiv := unified_ennreal_div_le_inv_pow (a := 2 * (1 + 8 * qH)) (m := dfrExp)
      (k := outExp + 1) hdfr
    simpa [div_eq_mul_inv, Nat.cast_mul] using hdiv
  refine (add_le_add hterm1 (unified_ennreal_div_le_inv_pow hrom)).trans_eq ?_
  rw [pow_succ, ENNReal.mul_inv (Or.inl (by positivity))
      (Or.inl (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))),
    ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

private theorem unified_tail_mono {T : XiphosTypes} {M qH qD : ℕ}
    {qRO : XiphosOracleId → ℕ} {qD' : ℕ} {δ γ ε_aead : ℝ≥0∞}
    (hqRO : ∀ i, qRO i ≤ qH) (hqD : qD' ≤ qD)
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256) :
    2 * (((qRO .H_div + qD' + qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      δ + (qD' : ℝ≥0∞) * ε_aead + 8 * u12Err (T := T) M qRO qD' δ γ ε_aead +
      7 * (((qRO .H_FO + qRO .H_ss + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
      7 * (((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
      7 * (((1 + qRO .H_pk + qD').choose 2 : ℕ) / Fintype.card T.PkHash +
        ((qRO .H_div + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
      3 * (((1 + qRO .H_ct + qD').choose 2 : ℕ) / Fintype.card T.CtHash) +
      8 * ((qD' : ℝ≥0∞) * γ) + (qRO .H_FO : ℝ≥0∞) * γ +
      13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
      9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) ≤
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * δ +
      ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + M) +
        20 * (1 + qH + qD).choose 2 + 44 * M.choose 2 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      18 * (qD : ℝ≥0∞) * ε_aead + (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ := by
  have hS : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSeed]; norm_cast
  have hM : (Fintype.card T.Msg : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hMsg]; norm_cast
  have hK : (Fintype.card T.SharedSecret : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSS]; norm_cast
  have hP : (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hPkh]; norm_cast
  have hC : (Fintype.card T.CtHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hCth]; norm_cast
  dsimp only [u12Err]; rw [hS, hM, hK, hP, hC]
  have h1 := hqRO .H_div; have h2 := hqRO .H_ct; have h3 := hqRO .H_ss; have h4 := hqRO .H_fb
  have h5 := hqRO .H_pk; have h6 := hqRO .H_FO; have h7 := hqRO .H_KDF
  have hchPk := Nat.choose_le_choose 2 (show 1 + qRO .H_pk + qD' ≤ 1 + qH + qD by omega)
  have hchCt := Nat.choose_le_choose 2 (show 1 + qRO .H_ct + qD' ≤ 1 + qH + qD by omega)
  have hsum1 : qRO .H_div + qD' + qRO .H_fb ≤ 2 * qH + qD := by omega
  have hsum2 : qRO .H_FO + qRO .H_ss + qD' ≤ 2 * qH + qD := by omega
  have hsum3 : qRO .H_KDF + qD' ≤ qH + qD := by omega
  have hsum4 : qRO .H_div + qD' ≤ qH + qD := by omega
  have hinner :
      ε_aead + ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ ≤
      ε_aead + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ :=
    (show _ = ε_aead + (((qRO .H_KDF + qD') + (M + qRO .H_pk) + qRO .H_FO : ℕ) : ℝ≥0∞) /
        ((2 : ℝ≥0∞) ^ 256) + γ by simp only [Nat.cast_add, ENNReal.add_div]; ac_rfl).le.trans
      (add_le_add_left (add_le_add_right (ENNReal.div_le_div_right (by
        exact_mod_cast (by omega : (qRO .H_KDF + qD') + (M + qRO .H_pk) + qRO .H_FO ≤
          3 * qH + qD + M)) _) _) _)
  refine (show _ ≤ 2 * (((2 * qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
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
        9 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256))) by gcongr).trans_eq ?_
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = inv
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

private theorem unified_rom_capstone_of
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag (10 ^ 6))
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256)
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤
        ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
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
      (2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
        ((76 * qH + 44 * qD + 16 * qD * (3 * qH + qD + 10 ^ 6) +
          20 * (1 + qH + qD).choose 2 + 44 * (10 ^ 6).choose 2 : ℕ) : ℝ≥0∞) /
            ((2 : ℝ≥0∞) ^ 256) +
        18 * (qD : ℝ≥0∞) * ε_aead +
        (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound := by
  have hmain := (xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hderivePkInj hDFR hSpread hAead A).trans
    (add_le_add le_rfl (unified_tail_mono hqRO hqD hSeed hMsg hSS hPkh hCth))
  have heq : (guessBitGame (unifiedGame0Dist ucfg A)) true =
      ((uniform Bool).bind fun b =>
        (if b then unifiedGame0Dist ucfg A true else unifiedGame0Dist ucfg A false).map
          fun b' => decide (b' = b)) true := by
    dsimp only [guessBitGame]; congr 2; funext b; cases b <;> rfl
  exact ⟨hmain, by
    rw [heq]
    exact (guessBit_le_half_add_half_pmfDist _ _).trans
      (add_le_add le_rfl (mul_le_mul_right hmain _))⟩

/-- **Xiphos-768 Unified Classical-ROM IND-CCA2 + Berik U-12 Capstone (`M = 10^6`).**
Single-adversary end-to-end Game `0 → 1 → 2 → 3 → 4` theorem at Xiphos-768 literals (`768,000,000`
samples, `2^256`, `δ_768 = 2⁻¹³⁶`, classical `ivk_c` exposed), with zero factor-of-`10^6` MLWR
hybrid loss and concrete ROM + DFR totals `≤ 2⁻⁸²` at `(2^48, 2^32)` and `≤ 2⁻⁶⁶` at `(2^64, 2^40)`.
Classical ROM only. -/
theorem xiphos768_unified_rom_capstone
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag (10 ^ 6))
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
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
        ((2 : ℝ≥0∞) ^ 66)⁻¹) :=
  let hb := unified_rom_capstone_of ucfg hderivePkInj hSeed hMsg hSS hPkh hCth hDFR hSpread hAead A hqRO hqD
  ⟨xiphos768_unified_samples_eq, hb.1, hb.2,
    unified_rom_plus_dfr_le (by norm_num) (by norm_num),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

/-- **Xiphos-1024 Unified Classical-ROM IND-CCA2 + Berik U-12 Capstone (`M = 10^6`).**
Specializes `unified_rom_capstone_of` to Xiphos-1024 literals (`1,024,000,000` samples, `2^256`,
`δ_1024 = 2⁻¹⁶⁵`, classical `ivk_c` exposed), with concrete ROM + DFR totals `≤ 2⁻¹¹¹` at
`(2^48, 2^32)` and `≤ 2⁻⁹⁵` at `(2^64, 2^40)`. Classical ROM only. -/
theorem xiphos1024_unified_rom_capstone
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag (10 ^ 6))
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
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
        ((2 : ℝ≥0∞) ^ 95)⁻¹) :=
  let hb := unified_rom_capstone_of ucfg hderivePkInj hSeed hMsg hSS hPkh hCth hDFR hSpread hAead A hqRO hqD
  ⟨xiphos1024_unified_samples_eq, hb.1, hb.2,
    unified_rom_plus_dfr_le (by norm_num) (by norm_num),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

end UnifiedGames

end Xiphos.Security
