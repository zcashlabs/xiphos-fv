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
# Unified Classical-ROM Selective Hybrid Confidentiality + Experimental U-12 Reduction

This module closes the cross-hop adversary wiring boundary by driving all five games
(`unifiedGame0Dist` through `unifiedGame4Dist`) with a **single post-challenge adaptive
`UnifiedCcaAdversary`**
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

* **Selective challenge scope:** challenge plaintexts `(pt0, pt1)`, challenge diversifier index
  `challengeIdx`, and classical ephemeral public key `epkStar` are fixed in `ucfg.cfg` before the
  adversary receives the public view (not adaptively chosen by `A`).
* **Independent key sampling vs deployed `H_kg`:** `unifiedGame0Dist` samples `s ← secretDist`,
  `matSeed ← uniform`, and `z ← uniform` independently rather than invoking deployed `H_kg(sk)`
  expansion (see `Xiphos.Kopis.Bridge.kopis_idealHkg_to_modelKeyDist_le` for the idealized-`H_kg`
  bridge; pseudorandomness of deterministic `H_kg` remains an explicit residual assumption).
* **Seed-visible MLWR:** `mlwrAdvantage ucfg.cfg.seededPke.keyCfg` exposes raw matrix seeds `rho_j`
  to the distinguisher (`seededMlwrAdvantage`), which is distinct from matrix-only Decision-MLWR.
* **Other residual terms:** `samplerDistAdvantage` (`genSecret` vs `encSecretDist`), one-time
  AEAD IND-CPA (`aeadIndCpaAdvantage`), one-ciphertext AEAD INT-CTXT (`aeadIntCtxtAdvantage`),
  unqueried-key AEAD integrity (`ε_aead`), key-averaged multi-key DFR (`𝔼[pkeMaxKeyDfr] ≤ δ_DFR` —
  external assumption, not derived from `Kopis.DFR`'s single-key fixed-message bound), and
  ciphertext spreadness (`γ`). Selective hybrid confidentiality with `dq.ctX = ct*` mathematically
  requires AEAD INT-CTXT (a malleable IND-CPA cipher fails Game 1 → Game 2 on `(epk*, c', ct*)`).
  Superposition
  QROM semantics remain outside the classical `MultiOracleComp` kernel.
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
  · exact ⟨(ha.trans le_add_self).trans (le_add_right le_rfl),
           (hb.trans le_add_self).trans (le_add_right le_rfl)⟩

private theorem one_dir_bind_le {α β₁ β₂ β₃ : Type*} (P : PMF α)
    (u : α → PMF β₁) (v : α → PMF β₂) (h1 h2 : α → PMF β₃)
    (Eu : Set β₁) (Ev : Set β₂) (Eh1 Eh2 : Set β₃) (c : ℝ≥0∞)
    (h : ∀ a ∈ P.support, (u a).toOuterMeasure Eu ≤ (v a).toOuterMeasure Ev +
      (h1 a).toOuterMeasure Eh1 + (h2 a).toOuterMeasure Eh2 + c) :
    (P.bind u).toOuterMeasure Eu ≤ (P.bind v).toOuterMeasure Ev +
      (P.bind h1).toOuterMeasure Eh1 + (P.bind h2).toOuterMeasure Eh2 + c := by
  rw [PMF.toOuterMeasure_bind_apply]
  refine (ENNReal.tsum_le_tsum fun a => by
    by_cases ha : a ∈ P.support
    · exact mul_le_mul_right (h a ha) _
    · simp [show P a = 0 by simpa [PMF.mem_support_iff] using ha]).trans_eq ?_
  simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]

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
      (P.bind h2).toOuterMeasure Eh2 + c :=
  ⟨one_dir_bind_le P f g h1 h2 Ef Eg Eh1 Eh2 c fun a ha => (hstep a ha).1,
   one_dir_bind_le P g f h1 h2 Eg Ef Eh1 Eh2 c fun a ha => (hstep a ha).2⟩

private theorem pmf_tsum_mul_const_mul {α : Type*} (P : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∑' a, P a * (c * f a) = c * ∑' a, P a * f a := by
  simp_rw [← mul_assoc, mul_comm (P _) c, mul_assoc, ENNReal.tsum_mul_left]

private theorem bind_sink2 {α β γ δ : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : α → β → γ → PMF δ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
    (q.bind fun b => r.bind fun c => p.bind fun a => f a b c) :=
  (PMF.bind_comm p q _).trans (congrArg _ (funext fun _ => PMF.bind_comm p r _))

private theorem bind_sink3 {α β γ δ ε : Type*} (p : PMF α) (q : PMF β) (r : PMF γ) (s : PMF δ)
    (f : α → β → γ → δ → PMF ε) :
    (p.bind fun a => q.bind fun b => r.bind fun c => s.bind fun d => f a b c d) =
    (q.bind fun b => r.bind fun c => s.bind fun d => p.bind fun a => f a b c d) :=
  (bind_sink2 p q r _).trans (congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => PMF.bind_comm p s _)))

private theorem swap_pkh_cth_aead {T : XiphosTypes} {β : Type*}
    (f : T.AeadKey → T.PkHash → T.CtHash → PMF β) :
    ((uniform T.PkHash).bind fun pkh => (uniform T.CtHash).bind fun cth =>
      (uniform T.AeadKey).bind fun k => f k pkh cth) =
    ((uniform T.AeadKey).bind fun k => (uniform T.PkHash).bind fun pkh =>
      (uniform T.CtHash).bind fun cth => f k pkh cth) :=
  (congrArg _ (funext fun _ => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)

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

private theorem pmfDist_map_bool_le {α β : Type*} (p : PMF α) (q : PMF β)
    (f : α → Bool) (g : β → Bool) {ε : ℝ≥0∞}
    (h1 : p.toOuterMeasure {y | f y = true} ≤ q.toOuterMeasure {y | g y = true} + ε)
    (h2 : q.toOuterMeasure {y | g y = true} ≤ p.toOuterMeasure {y | f y = true} + ε) :
    pmfDist (p.map f) (q.map g) ≤ ε := by
  rw [pmf_toOuterMeasure_eq_map_true p f, pmf_toOuterMeasure_eq_map_true q g] at h1 h2
  exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)

private theorem pmfDist_map_fst1_le {β γ : Type*} (p q : PMF ((Bool × β) × γ)) {ε : ℝ≥0∞}
    (h1 : p.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} ≤
      q.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} + ε)
    (h2 : q.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} ≤
      p.toOuterMeasure {y | y.1.1 ∈ ({true} : Set Bool)} + ε) :
    pmfDist (p.map fun y => y.1.1) (q.map fun y => y.1.1) ≤ ε :=
  pmfDist_map_bool_le p q (fun y => y.1.1) (fun y => y.1.1) h1 h2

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
    rw [show {f : Fin 0 → α | ¬ Function.Injective f} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hf => hf fun i => Fin.elim0 i]
    simp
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
        ≤ ((uniform (Fin (m + 1) → α)).map (fun f => (Fin.init f, f (Fin.last m)))).toOuterMeasure _ := by
          rw [PMF.toOuterMeasure_map_apply]; exact (uniform _).toOuterMeasure.mono hsub
      _ ≤ ((m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card α + (m : ℝ≥0∞) / Fintype.card α := by
          rw [uniform_fin_succ_split (M := m) (α := α)]
          refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)
          · rw [PMF.toOuterMeasure_bind_apply]
            refine (tsum_congr fun g => ?_).le.trans ((PMF.toOuterMeasure_apply ..).symm.le.trans ih)
            rw [PMF.toOuterMeasure_map_apply]
            by_cases hg : ¬ Function.Injective g
            · simp [hg, show (fun x : α => (g, x)) ⁻¹' {p | ¬ Function.Injective p.1} = Set.univ by ext; simp [hg],
                (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
            · simp [hg, show (fun x : α => (g, x)) ⁻¹' {p | ¬ Function.Injective p.1} = ∅ by ext; simp [hg]]
          · rw [PMF.toOuterMeasure_bind_apply]
            refine (ENNReal.tsum_le_tsum (g := fun g => (uniform (Fin m → α)) g *
              ((m : ℝ≥0∞) / Fintype.card α)) fun g => ?_).trans_eq (pmf_tsum_mul_const _ _)
            rw [PMF.toOuterMeasure_map_apply]
            change (uniform (Fin m → α)) g * (uniform α).toOuterMeasure (Set.range g) ≤ _
            rw [uniform_apply_set]
            have hcard : (Set.range g).ncard ≤ m := by
              classical
              rw [show Set.range g = (Finset.univ.image g : Set α) by ext; simp, Set.ncard_coe_finset]
              exact Finset.card_image_le.trans (by simp)
            gcongr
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

omit [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
private theorem not_mem_keys_step {l0 l1 : spec.Log} {i : ι} {t : spec.domain i}
    {r : spec.range i} {q : spec.Query} (hq0 : q ∉ l0.keys) (hneq : q ≠ ⟨i, t⟩)
    (hnew : ∀ e ∈ l1, e ∈ l0 ∨ e = ⟨⟨i, t⟩, r⟩) : q ∉ l1.keys := fun hm =>
  let ⟨_, hv⟩ := List.mem_keys.mp hm
  (hnew _ hv).elim (fun h => hq0 (List.mem_keys_of_mem h)) (fun h => hneq (congrArg Sigma.fst h))

omit [Fintype ι] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
private theorem dlookup_cons_of_some {log : spec.Log} {i : ι} {t : spec.domain i}
    {r : spec.range i} {q : spec.Query} {v : spec.range q.1}
    (hlook : log.dlookup ⟨i, t⟩ = none) (hq : log.dlookup q = some v) :
    (⟨⟨i, t⟩, r⟩ :: log).dlookup q = some v := by
  have hne : q ≠ ⟨i, t⟩ := by rintro rfl; rw [hq] at hlook; cases hlook
  simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]; exact hq

omit [Fintype ι] in
private theorem runRandom_prefix3_step {i₁ i₂ i₃ : ι}
    {t₁ : spec.domain i₁} {t₂ : spec.range i₁ → spec.domain i₂}
    {t₃ : spec.range i₁ → spec.range i₂ → spec.domain i₃}
    {k : spec.range i₁ → spec.range i₂ → spec.range i₃ → MultiOracleComp spec α}
    {l0 lf : spec.Log} {a : α}
    (h : (a, lf) ∈ ((MultiOracleComp.query i₁ t₁ fun r₁ =>
      MultiOracleComp.query i₂ (t₂ r₁) fun r₂ =>
      MultiOracleComp.query i₃ (t₃ r₁ r₂) fun r₃ => k r₁ r₂ r₃).runRandom l0).support) :
    ∃ r₁ r₂ r₃ l3, (a, lf) ∈ ((k r₁ r₂ r₃).runRandom l3).support ∧ l0 ⊆ l3 ∧
      (∀ q, q ∉ l0.keys → q ≠ ⟨i₁, t₁⟩ → q ≠ ⟨i₂, t₂ r₁⟩ → q ≠ ⟨i₃, t₃ r₁ r₂⟩ → q ∉ l3.keys) ∧
      (∀ e ∈ l3, e ∈ l0 ∨ e = ⟨⟨i₁, t₁⟩, r₁⟩ ∨ e = ⟨⟨i₂, t₂ r₁⟩, r₂⟩ ∨
        e = ⟨⟨i₃, t₃ r₁ r₂⟩, r₃⟩) := by
  obtain ⟨r₁, l1, h1, -, hs1, hn1⟩ := runRandom_query_step h
  obtain ⟨r₂, l2, h2, -, hs2, hn2⟩ := runRandom_query_step h1
  obtain ⟨r₃, l3, h3, -, hs3, hn3⟩ := runRandom_query_step h2
  refine ⟨r₁, r₂, r₃, l3, h3, List.Subset.trans hs1 (List.Subset.trans hs2 hs3),
    fun _ h0 hne1 hne2 hne3 =>
      not_mem_keys_step (not_mem_keys_step (not_mem_keys_step h0 hne1 hn1) hne2 hn2) hne3 hn3,
    fun e he => ?_⟩
  rcases hn3 e he with he2 | rfl
  · rcases hn2 e he2 with he1 | rfl
    · exact (hn1 e he1).imp id Or.inl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

omit [Fintype ι] in
private theorem mem_keys_of_runRandom_mem {C : MultiOracleComp spec α}
    {log log' : spec.Log} {a : α} {x : spec.Query}
    (h : (a, log') ∈ (C.runRandom log).support) (hx : x ∈ log.keys) : x ∈ log'.keys :=
  let ⟨_, hv⟩ := List.mem_keys.mp hx; List.mem_keys_of_mem (runRandom_log_subset h hv)

/-- Single-oracle specialization of `MultiOracleComp.hits_prob_le`. -/
private theorem runRandom_hits_single_oracle_le {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (i : ι) (bad : spec.Log → (x : spec.Query) → Set (spec.range x.1))
    (εi : ℕ → ℝ≥0∞) {log : spec.Log} {P : spec.Log → Prop}
    (hbad : ∀ l x, (uniform (spec.range x.1)).toOuterMeasure (bad l x) ≤
      if x.1 = i then εi (l.count x.1) else 0)
    (hlogNo : ¬ log.Hits bad) (himp : ∀ l, P l → l.Hits bad) :
    (A.runRandom log).toOuterMeasure {y | P y.2} ≤ ∑ n ∈ range (q i), εi (log.count i + n) := by
  let ε : ι → ℕ → ℝ≥0∞ := fun j n => if j = i then εi n else 0
  calc (A.runRandom log).toOuterMeasure {y | P y.2}
      ≤ (A.runRandom log).toOuterMeasure {y | y.2.Hits bad} :=
        (A.runRandom log).toOuterMeasure.mono fun y hy => himp y.2 hy
    _ ≤ ∑ j, ∑ n ∈ range (q j), ε j (log.count j + n) :=
        MultiOracleComp.hits_prob_le hbad hq hlogNo
    _ = ∑ n ∈ range (q i), εi (log.count i + n) := by simp [ε, sum_ite_irrel]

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
    rw [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show (a, log₀) ∉ {y : α × spec.Log | ∃ x ∈ Q, x ∈ y.2.keys} from
        fun ⟨x, hx, hm⟩ => hQ0 x hx hm)]
    exact zero_le
  | query i t k ih =>
    have hmem_one (S : Set spec.Query) (hS : (⟨i, t⟩ : spec.Query) ∈ S) :
        ((MultiOracleComp.query i t k).runRandom log₁).toOuterMeasure
          {y | ∃ x ∈ S, x ∈ y.2.keys} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hsupp =>
        let ⟨_, _, h1, hrm, _, _⟩ := runRandom_query_step hsupp
        ⟨⟨i, t⟩, hS, List.mem_keys_of_mem (runRandom_log_subset h1 hrm)⟩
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
          exact mul_le_mul_right (ih r
            (fun x hx => by by_cases h : x = ⟨i, t⟩ <;> [subst h; simp [List.dlookup, hagree x hx]]; simp)
            (fun x hx hm => (List.mem_cons.mp hm).elim (fun h => hQ (by simpa [h] using hx)) (hQ0 x hx))
            (fun x hx hm => (List.mem_cons.mp hm).elim (fun h => hQ (by simpa [h] using hx)) (hQ1 x hx))) _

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
  have hlogNo : ¬ log.Hits bad := by
    intro hhit; apply hno; clear hno
    induction log with
    | nil => cases hhit
    | cons e rest ih =>
      obtain ⟨⟨j, x⟩, r⟩ := e
      obtain ⟨hnotmem, hndRest⟩ := List.nodupKeys_cons.mp hnodup
      rcases hhit with ⟨hj, y, hy⟩ | hrest
      · subst hj; exact ⟨x, y, r, fun h => hnotmem (h ▸ List.mem_keys_of_mem hy),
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
  refine (runRandom_hits_single_oracle_le hq i bad
    (fun n => (n : ℝ≥0∞) / Fintype.card (spec.range i))
    (fun l ⟨j, t⟩ => by
      by_cases hj : j = i
      · subst hj; rw [show bad l ⟨j, t⟩ = l.answers j by ext; simp [bad], uniform_apply_set]
        simp only [↓reduceIte]; gcongr; exact_mod_cast l.ncard_answers_le j
      · simp [bad, hj])
    hlogNo hhits).trans ?_
  simp_rw [div_eq_mul_inv]; rw [← sum_mul, ← Nat.cast_sum]; gcongr
  exact_mod_cast (by
    rw [← (by rw [sum_range_id, Nat.choose_two_right] :
          ∑ n ∈ range (log.count i + q i), n = (log.count i + q i).choose 2), sum_range_add]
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
  refine (runRandom_hits_single_oracle_le hq i bad
    (fun _ => (1 : ℝ≥0∞) / Fintype.card (spec.range i))
    (fun l ⟨j, t⟩ => by
      by_cases hj : j = i
      · subst hj; rw [show bad l ⟨j, t⟩ = {target} by ext; simp [bad], uniform_apply_set]; simp
      · simp [bad, hj])
    hlogNo hhits).trans_eq ?_
  simp [div_eq_mul_inv]

end RunRandomExtras

/-! ## Unified configuration, single adversary, and AEAD INT-CTXT -/

/-- Unified configuration tying `Game234Config` (`MLWR` / `Game234`) to `XiphosAlg` (`Model` /
`Game01` / `Game12`) with decoupled `EncSecret` and `Matrix` via `cfg.genMat : T.Seed → Matrix`
and `cfg.genSecret : T.FoRand → EncSecret` (Option 2: zero `invGenMat` or `genMat_injective`). -/
structure UnifiedConfig (T : XiphosTypes) (EncSecret Matrix Sample CtU CtMask CtTag : Type)
    (M : ℕ) where
  /-- Underlying `Game234Config` for the `M`-diversifier MLWR PKE and enclosing AEAD. -/
  cfg : Game234Config T T.SecretVec EncSecret Matrix Sample CtU CtMask CtTag M
  /-- Encoding a seeded MLWR public key `(rho, roundProd (genMat rho) s)` equals `alg.derivePk s rho`. -/
  encodePk_roundProd : ∀ (s : T.SecretVec) (rho : T.Seed),
    cfg.encodePk rho (cfg.pke.keyCfg.roundProd (cfg.genMat rho) s) = cfg.alg.derivePk s rho
  /-- Encoding a seeded MLWR PKE ciphertext equals `alg.pkeEncrypt r (alg.derivePk s rho) m`. -/
  encodeCt_encrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
    cfg.encodeCt (cfg.pke.encrypt (cfg.genMat rho) (cfg.pke.keyCfg.roundProd (cfg.genMat rho) s)
      (cfg.genSecret r) m) = cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) m
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}` are pairwise distinct. -/
  diversifiers_injective : Function.Injective cfg.diversifiers

/-- A single selective hybrid confidentiality + experimental U-12 adversary receiving the full
`PublicView T M` (`M` diversified public keys, classical `ivk_c`, and pre-fixed challenge
`(epk*, C_enc*, ct_X*)`) and making adaptive post-challenge queries to all seven random oracles
(`xiphosOracleSpec T`) and the 3-outcome decryption oracle `O_Dec^{U12}` over projected triples. -/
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
under `k*`. Needed for selective hybrid confidentiality when `dq.ctX = ct*` queries are allowed. -/
noncomputable def aeadIntCtxtAdvantage {T : XiphosTypes} (alg : XiphosAlg T)
    (pt : T.Plaintext) (B : AeadIntCtxtAdversary T.AeadCt) : ℝ≥0∞ :=
  ((uniform T.AeadKey).bind fun kStar =>
    let cStar := alg.aeadEncrypt kStar pt
    (B.forge cStar).map fun L =>
      decide (∃ c' ∈ L, c' ≠ cStar ∧ (alg.aeadDecrypt kStar c').isSome)) true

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

/-- Computably query `H_div(matSeed, divs 0), ..., H_div(matSeed, divs (m - 1))` to derive the
`m` diversified matrix seeds `rho : Fin m → T.Seed` in real single-`matSeed` Game 0. -/
def queryDivSeedsFin {T : XiphosTypes} (matSeed : T.Seed) :
    ∀ (m : ℕ), (Fin m → T.Div) → MultiOracleComp (xiphosOracleSpec T) (Fin m → T.Seed)
  | 0, _ => .pure Fin.elim0
  | m + 1, divs =>
    .query .H_div (matSeed, divs (Fin.last m)) fun rhoLast =>
      (queryDivSeedsFin matSeed m (Fin.init divs)) >>= fun rhoInit =>
        .pure (Fin.snoc rhoInit rhoLast)

/-- Computable real single-`matSeed` Game 0 computation: derives all `M` diversified matrix seeds
via `H_div(matSeed, d_j)`, evaluates the five challenge ROs (`H_pk`, `H_FO`, `H_ct`, `H_ss`,
`H_KDF`), and runs `compileCcaGame0` (`Model.decapU12Game0Comp`), which queries `H_div(matSeed, d)`
for both published and unpublished diversifiers and genuinely queries `H_fb(z, cth)` plus dummy
`(H_div, H_pk, H_FO)` on AEAD failure. -/
def toGame0Comp {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (s : T.SecretVec) (matSeed z : T.Seed) (mStar : T.Msg) (b : Bool)
    (A : UnifiedCcaAdversary T M) : MultiOracleComp (xiphosOracleSpec T) Bool :=
  let cfg := ucfg.cfg
  queryDivSeedsFin matSeed M cfg.diversifiers >>= fun rho =>
  let inst : MLWRInstance T.Seed Sample M :=
    (rho, fun j => cfg.seededPke.keyCfg.roundProd (rho j) s)
  let pkStar := cfg.alg.derivePk s (rho cfg.challengeIdx)
  .query .H_pk pkStar fun pkhStar =>
  .query .H_FO (mStar, pkhStar) fun rStar =>
  let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
    (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
  let ctStar := cfg.encodeCt ctRaw
  .query .H_ct ctStar fun cthStar =>
  .query .H_ss (mStar, cthStar) fun ssStar =>
  .query .H_KDF (cfg.challengeEcdhSS, cfg.epkStar, ssStar) fun kStar =>
  let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
  compileCcaGame0 cfg.alg s matSeed z cfg.ivkC view.challenge (A.run view)

/-- Computable Game 1 computation wiring `UnifiedCcaAdversary A`: performs the five challenge RO
evaluations (`H_pk`, `H_FO`, `H_ct`, `H_ss`, `H_KDF`) and runs `compileCcaGame1` on `A.run view`. -/
def toGame01Comp {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (s : T.SecretVec) (rho : Fin M → T.Seed) (unpubSeed : T.Seed)
    (mStar : T.Msg) (b : Bool) (A : UnifiedCcaAdversary T M) :
    MultiOracleComp (xiphosOracleSpec T) Bool :=
  let cfg := ucfg.cfg
  let inst : MLWRInstance T.Seed Sample M :=
    (rho, fun j => cfg.seededPke.keyCfg.roundProd (rho j) s)
  let pkStar := cfg.alg.derivePk s (rho cfg.challengeIdx)
  .query .H_pk pkStar fun pkhStar =>
  .query .H_FO (mStar, pkhStar) fun rStar =>
  let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
    (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
  let ctStar := cfg.encodeCt ctRaw
  .query .H_ct ctStar fun cthStar =>
  .query .H_ss (mStar, cthStar) fun ssStar =>
  .query .H_KDF (cfg.challengeEcdhSS, cfg.epkStar, ssStar) fun kStar =>
  let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
  let pubKeys : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers j, view.pubKeys j)
  compileCcaGame1 cfg.alg s pubKeys unpubSeed cfg.ivkC view.challenge (A.run view)

/-- `toGame01Comp` satisfies `QueryBound (game01Budget A.qRO A.qD)`. -/
theorem toGame01Comp_queryBound {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    {M : ℕ} (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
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

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

/-- **Real single-`matSeed` Unified Game 0** (`M`-diversifier selective hybrid confidentiality +
experimental Berik U-12):
starts from the empty random-oracle log `[]`, samples `s`, a single `matSeed`, a single `z`, and
`mStar` independently (idealizing deployed `H_kg(sk)` expansion — see `Xiphos.Kopis.Bridge`),
fixes selective challenge parameters `(pt0, pt1, challengeIdx, epkStar)` in `ucfg.cfg`, derives
all `M` diversified matrix seeds via `H_div(matSeed, d_j)`, evaluates the five challenge ROs, and
runs `Model.decapU12Game0Comp` (`compileCcaGame0`), which queries `H_div(matSeed, d)` on both
published and unpublished diversifiers and genuinely queries `H_fb(z, cth)` plus dummy
`(H_div, H_pk, H_FO)` on AEAD failure. -/
noncomputable def unifiedGame0Dist
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z =>
        (uniform T.Msg).bind fun mStar =>
          ((toGame0Comp ucfg s matSeed z mStar b A).runRandom []).map Prod.fst

/-- **Unified Game 1** (decoupled matrix seeds `rho_j`, `unpubSeed`, and no `H_fb`/dummy queries):
`compileCcaGame1` running from `[]` after sampling independent `rho_j`, `unpubSeed`, and `mStar`. -/
noncomputable def unifiedGame1Dist
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Seed).bind fun unpubSeed =>
        (uniform T.Msg).bind fun mStar =>
          ((toGame01Comp ucfg s rho unpubSeed mStar b A).runRandom []).map Prod.fst

/-- **Unified Game 2** (secret-free `O_Dec^{U12}` simulator): `game2Dist` driven by
`toGame2Adversary ucfg.cfg.alg A` (zero access to `s`). -/
noncomputable def unifiedGame2Dist
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  game2Dist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

/-- **Unified Game 3** (challenge ROs `H_FO`, `H_ss`, `H_KDF` decoupled): `game3Dist` driven by
`toGame2Adversary ucfg.cfg.alg A`. -/
noncomputable def unifiedGame3Dist
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  game3Dist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

/-- **Unified Game 4** (uniform `M` keys, uniform `ct*_X`, and independent AEAD key `k*`):
`game4Dist` driven by `toGame2Adversary ucfg.cfg.alg A`. -/
noncomputable def unifiedGame4Dist
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  game4Dist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

/-! ## Lazy-ROM single-`matSeed` Game 0 → Game 1 decoupling -/

/-- Exact error budget of the lazy-ROM single-`matSeed` Game 0 → Game 1 decoupling hop
(secret `matSeed`/`z` hits plus fresh dummy-fallback seed/rho/pkh collision hits). -/
noncomputable def game01FullErr {T : XiphosTypes} (qRO : XiphosOracleId → ℕ) (qD : ℕ) : ℝ≥0∞ :=
  let bDiv := qRO .H_div + qD
  let bFb := qRO .H_fb
  let bPk := 1 + qRO .H_pk + qD
  let bFo := 1 + qRO .H_FO + qD
  ((qRO .H_div + bFb + qD * (1 + 3 * bDiv + 3 * bPk) : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
  ((qD * (3 * bFo) : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash

/-- Running `queryDivSeedsFin matSeed m divs >>= cont` from `[]` equals sampling
`rho ← uniform (Fin m → T.Seed)` and running `cont rho` from `initLog01 divs rho matSeed z`. -/
private theorem queryDivSeedsFin_runRandom_bind_eq {T : XiphosTypes} (matSeed z : T.Seed) :
    ∀ (m : ℕ) (divs : Fin m → T.Div) (_hinj : Function.Injective divs)
      (log : (xiphosOracleSpec T).Log)
      (_hdisj : ∀ j : Fin m, log.dlookup ⟨.H_div, (matSeed, divs j)⟩ = none)
      (cont : (Fin m → T.Seed) → MultiOracleComp (xiphosOracleSpec T) Bool),
      (((queryDivSeedsFin matSeed m divs >>= cont).runRandom log).map Prod.fst) =
        (uniform (Fin m → T.Seed)).bind fun rho =>
          ((cont rho).runRandom (initLog01 divs rho matSeed z ++ log)).map Prod.fst
  | 0, _, _, _, _, cont => by
    ext b; rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single Fin.elim0]
    · simp [uniform_apply, initLog01]; rfl
    · intro f _ hf; exact absurd (funext fun i => Fin.elim0 i) hf
    · intro h; exact absurd (Finset.mem_univ _) h
  | m + 1, divs, hinj, log, hdisj, cont => by
    have hinjInit : Function.Injective (Fin.init divs) :=
      fun _ _ h => Fin.castSucc_injective m (hinj h)
    have hnd (rho : Fin (m + 1) → T.Seed) :
        (initLog01 divs rho matSeed z).NodupKeys := by
      rw [List.NodupKeys, initLog01, List.keys, List.map_map]
      exact (List.nodup_finRange (m + 1)).map fun _ _ h =>
        hinj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hndInit (rhoInit : Fin m → T.Seed) :
        (initLog01 (Fin.init divs) rhoInit matSeed z).NodupKeys := by
      rw [List.NodupKeys, initLog01, List.keys, List.map_map]
      exact (List.nodup_finRange m).map fun _ _ h =>
        hinjInit (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hbind : (queryDivSeedsFin matSeed (m + 1) divs >>= cont) =
        .query .H_div (matSeed, divs (Fin.last m)) fun rhoLast =>
          queryDivSeedsFin matSeed m (Fin.init divs) >>= fun rhoInit =>
            cont (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast) := by
      dsimp only [queryDivSeedsFin, Bind.bind, MultiOracleComp.bind]; congr 1; funext rhoLast
      have hassoc : ∀ (c : MultiOracleComp (xiphosOracleSpec T) (Fin m → T.Seed))
          (f : (Fin m → T.Seed) → Fin (m + 1) → T.Seed)
          (g : (Fin (m + 1) → T.Seed) → MultiOracleComp (xiphosOracleSpec T) Bool),
          (c.bind fun x => MultiOracleComp.pure (f x)).bind g = c.bind fun x => g (f x) := by
        intro c f g; induction c with
        | pure _ => rfl
        | query _ _ _ ih => dsimp only [MultiOracleComp.bind]; congr 1; funext r; exact ih r
      exact hassoc _ _ _
    rw [hbind]; simp only [MultiOracleComp.runRandom, hdisj (Fin.last m), PMF.map_bind]
    have hstep (rhoLast : T.Seed) :
        (((queryDivSeedsFin matSeed m (Fin.init divs) >>= fun rhoInit =>
            cont (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast)).runRandom
            (⟨⟨.H_div, (matSeed, divs (Fin.last m))⟩, rhoLast⟩ :: log)).map Prod.fst) =
        (uniform (Fin m → T.Seed)).bind fun rhoInit =>
          ((cont (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast)).runRandom
            (initLog01 divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast) matSeed z ++ log)).map
              Prod.fst := by
      have hdisj' : ∀ j : Fin m,
          (⟨⟨.H_div, (matSeed, divs (Fin.last m))⟩, rhoLast⟩ :: log).dlookup
            ⟨.H_div, (matSeed, Fin.init divs j)⟩ = none := fun j => by
        have hne : (⟨.H_div, (matSeed, Fin.init divs j)⟩ : (xiphosOracleSpec T).Query) ≠
            ⟨.H_div, (matSeed, divs (Fin.last m))⟩ := fun h =>
          (Fin.castSucc_lt_last j).ne (hinj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
        simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]; exact hdisj j.castSucc
      rw [queryDivSeedsFin_runRandom_bind_eq matSeed z m (Fin.init divs) hinjInit _ hdisj']
      refine congrArg _ (funext fun rhoInit => runRandom_fst_congr _ fun x => ?_)
      rw [dlookup_append_eq (l₁ := initLog01 _ _ _ _), dlookup_append_eq (l₁ := initLog01 _ _ _ _)]
      by_cases hlast : x = ⟨.H_div, (matSeed, divs (Fin.last m))⟩
      · subst hlast
        have hnotInit : (initLog01 (Fin.init divs) rhoInit matSeed z).dlookup
            ⟨.H_div, (matSeed, divs (Fin.last m))⟩ = none := by
          rw [List.dlookup_eq_none]; intro hm
          obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
          exact (Fin.castSucc_lt_last j).ne
            (hinj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hxe).2)).2)
        rw [hnotInit, List.dlookup_cons_eq,
          show (initLog01 divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast) matSeed z).dlookup
              ⟨.H_div, (matSeed, divs (Fin.last m))⟩ =
              some (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast (Fin.last m)) from
            dlookup_of_mem_nodup (hnd _) (List.mem_map.mpr ⟨Fin.last m, List.mem_finRange _, rfl⟩)]
        simp [Fin.snoc_last]
      · by_cases hex : ∃ j : Fin m, x = ⟨.H_div, (matSeed, Fin.init divs j)⟩
        · obtain ⟨j, rfl⟩ := hex
          have h1 : (initLog01 (Fin.init divs) rhoInit matSeed z).dlookup
              ⟨.H_div, (matSeed, Fin.init divs j)⟩ = some (rhoInit j) :=
            dlookup_of_mem_nodup (hndInit _) (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
          have h2 : (initLog01 divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast) matSeed z).dlookup
              ⟨.H_div, (matSeed, Fin.init divs j)⟩ =
              some (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast j.castSucc) :=
            dlookup_of_mem_nodup (hnd _) (List.mem_map.mpr ⟨j.castSucc, List.mem_finRange _, rfl⟩)
          rw [h1, h2]; simp [Fin.snoc_castSucc]
        · have hnot0 : (initLog01 (Fin.init divs) rhoInit matSeed z).dlookup x = none := by
            rw [List.dlookup_eq_none]; intro hm
            obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
            exact hex ⟨j, hxe.symm⟩
          have hnot1 : (initLog01 divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast)
              matSeed z).dlookup x = none := by
            rw [List.dlookup_eq_none]; intro hm
            obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
            exact Fin.lastCases (fun h => hlast h) (fun j' h => hex ⟨j', h⟩) j hxe.symm
          rw [hnot0, hnot1]; simp only [List.dlookup, Ne.symm hlast, ↓reduceDIte]
    simp_rw [hstep]; rw [PMF.bind_comm]
    have hsnoc : ((uniform (Fin m → T.Seed)).bind fun rhoInit =>
          (uniform T.Seed).bind fun rhoLast =>
            ((cont (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast)).runRandom
              (initLog01 divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast) matSeed z ++ log)).map
                Prod.fst) =
        (((uniform (Fin m → T.Seed)).bind fun rhoInit =>
          (uniform T.Seed).map fun rhoLast => (rhoInit, rhoLast)).bind fun p =>
            ((cont (Fin.snoc (α := fun _ => T.Seed) p.1 p.2)).runRandom
              (initLog01 divs (Fin.snoc (α := fun _ => T.Seed) p.1 p.2) matSeed z ++ log)).map
                Prod.fst) := by
      simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hsnoc, ← uniform_fin_succ_split (M := m) (α := T.Seed), PMF.bind_map]
    refine congrArg _ (funext fun rho => ?_)
    have heq : Fin.snoc (α := fun _ => T.Seed) (Fin.init rho) (rho (Fin.last m)) = rho :=
      funext fun j => Fin.lastCases (by simp [Fin.snoc_last])
        (fun _ => by simp [Fin.snoc_castSucc, Fin.init]) j
    dsimp only [Function.comp_def]; rw [heq]

private theorem count_cons_eq {T : XiphosTypes} (i j : XiphosOracleId)
    (t : (xiphosOracleSpec T).domain j) (r : (xiphosOracleSpec T).range j)
    (log : (xiphosOracleSpec T).Log) :
    OracleSpec.Log.count (⟨⟨j, t⟩, r⟩ :: log) i = OracleSpec.Log.count log i + if j = i then 1 else 0 := by
  simp only [OracleSpec.Log.count, List.countP_cons]; by_cases h : j = i <;> simp [h]

private def nonMsDivCount {T : XiphosTypes} (matSeed : T.Seed) (log : (xiphosOracleSpec T).Log) : ℕ :=
  log.countP fun e => match e.1 with
    | ⟨.H_div, (ms, _)⟩ => decide (ms ≠ matSeed)
    | _ => false

private theorem nonMsDivCount_cons_le {T : XiphosTypes} (matSeed : T.Seed)
    (j : XiphosOracleId) (t : (xiphosOracleSpec T).domain j) (r : (xiphosOracleSpec T).range j)
    (log : (xiphosOracleSpec T).Log) :
    nonMsDivCount matSeed (⟨⟨j, t⟩, r⟩ :: log) ≤
      nonMsDivCount matSeed log + if j = .H_div then 1 else 0 := by
  simp only [nonMsDivCount, List.countP_cons]
  cases j with
  | H_div => by_cases h : t.1 ≠ matSeed <;> simp [h]
  | _ => simp

private theorem nonMsDivCount_cons_nondiv {T : XiphosTypes} (matSeed : T.Seed)
    {j : XiphosOracleId} (hj : j ≠ .H_div) (t : (xiphosOracleSpec T).domain j)
    (r : (xiphosOracleSpec T).range j) (log : (xiphosOracleSpec T).Log) :
    nonMsDivCount matSeed (⟨⟨j, t⟩, r⟩ :: log) = nonMsDivCount matSeed log := by
  cases j <;> simp [nonMsDivCount] at hj ⊢

private theorem ncard_nonMsDivSeeds_le {T : XiphosTypes} (matSeed : T.Seed)
    (log : (xiphosOracleSpec T).Log) :
    ({dms : T.Seed | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ log.keys} : Set T.Seed).ncard ≤
      nonMsDivCount matSeed log := by
  induction log with
  | nil => simp [nonMsDivCount, List.keys]
  | cons hd tl ih =>
    rcases hd with ⟨⟨j, t⟩, r⟩
    cases j with
    | H_div =>
      by_cases hne : t.1 ≠ matSeed
      · have hsub : {dms : T.Seed | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ (⟨⟨.H_div, t⟩, r⟩ :: tl).keys} ⊆
            insert t.1 {dms | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ tl.keys} := by
          rintro dms ⟨hdm, d, hm⟩
          simp only [List.keys, List.map_cons, List.mem_cons] at hm
          rcases hm with e | hm'
          · exact Or.inl (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1
          · exact Or.inr ⟨hdm, d, hm'⟩
        refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
        have hstep : nonMsDivCount matSeed (⟨⟨.H_div, t⟩, r⟩ :: tl) = nonMsDivCount matSeed tl + 1 := by
          simp [nonMsDivCount, hne]
        omega
      · have heq : {dms : T.Seed | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ (⟨⟨.H_div, t⟩, r⟩ :: tl).keys} =
            {dms | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ tl.keys} := by
          ext dms; constructor
          · rintro ⟨hdm, d, hm⟩
            simp only [List.keys, List.map_cons, List.mem_cons] at hm
            rcases hm with e | hm'
            · exact (hne ((Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1 ▸ hdm)).elim
            · exact ⟨hdm, d, hm'⟩
          · rintro ⟨hdm, d, hm⟩; exact ⟨hdm, d, List.mem_cons_of_mem _ hm⟩
        rw [heq]; simpa [nonMsDivCount, List.countP_cons, hne] using ih
    | _ =>
      have heq : {dms : T.Seed | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ (⟨⟨_, t⟩, r⟩ :: tl).keys} =
          {dms | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ tl.keys} := by
        ext dms; constructor
        · rintro ⟨hdm, d, hm⟩
          simp only [List.keys, List.map_cons, List.mem_cons] at hm
          exact ⟨hdm, d, hm.resolve_left (by intro e; cases e)⟩
        · rintro ⟨hdm, d, hm⟩; exact ⟨hdm, d, List.mem_cons_of_mem _ hm⟩
      rw [heq]; simpa [nonMsDivCount, List.countP_cons] using ih

private def Game01BadKeysFull {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T) (s : T.SecretVec)
    (divs : Fin M → T.Div) (matSeed z : T.Seed)
    (dummySeeds dummyRhos : List T.Seed) (dummyPkhs : List T.PkHash) :
    Set (xiphosOracleSpec T).Query :=
  {x | (∃ j : Fin M, x = ⟨.H_div, (matSeed, divs j)⟩) ∨
       (∃ cth, x = ⟨.H_fb, (z, cth)⟩) ∨
       (∃ d, ∃ ms ∈ dummySeeds, x = ⟨.H_div, (ms, d)⟩) ∨
       (∃ rho ∈ dummyRhos, x = ⟨.H_pk, alg.derivePk s rho⟩) ∨
       (∃ m, ∃ pkh ∈ dummyPkhs, x = ⟨.H_FO, (m, pkh)⟩)}

private structure Game01Rel {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T) (s : T.SecretVec)
    (divs : Fin M → T.Div) (rho : Fin M → T.Seed) (matSeed z : T.Seed)
    (dummySeeds dummyRhos : List T.Seed) (dummyPkhs : List T.PkHash)
    (log0 log1 : (xiphosOracleSpec T).Log) : Prop where
  agree : ∀ x, x ∉ Game01BadKeysFull alg s divs matSeed z dummySeeds dummyRhos dummyPkhs →
    log0.dlookup x = log1.dlookup x
  pubDiv : ∀ j : Fin M, log0.dlookup ⟨.H_div, (matSeed, divs j)⟩ = some (rho j)
  fbDummy : ∀ cth dms, log0.dlookup ⟨.H_fb, (z, cth)⟩ = some dms → dms ∈ dummySeeds
  dummyDivRho : ∀ dms ∈ dummySeeds, ∀ rhoD,
    log0.dlookup ⟨.H_div, (dms, alg.zeroDiv)⟩ = some rhoD → rhoD ∈ dummyRhos
  dummyRhoPkh : ∀ rhoD ∈ dummyRhos, ∀ pkhD,
    log0.dlookup ⟨.H_pk, alg.derivePk s rhoD⟩ = some pkhD → pkhD ∈ dummyPkhs

private theorem Game01BadKeysFull.mono {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {divs : Fin M → T.Div} {matSeed z : T.Seed}
    {ds ds' dr dr' : List T.Seed} {dp dp' : List T.PkHash}
    (hds : ds ⊆ ds') (hdr : dr ⊆ dr') (hdp : dp ⊆ dp') :
    Game01BadKeysFull alg s divs matSeed z ds dr dp ⊆
      Game01BadKeysFull alg s divs matSeed z ds' dr' dp' := by
  rintro x (h | h | ⟨d, ms, hm, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨m, p, hp, rfl⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨d, ms, hds hm, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hdr hr, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, p, hdp hp, rfl⟩)))

private theorem Game01Rel.cons_both {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T} {s : T.SecretVec}
    {divs : Fin M → T.Div} {rho : Fin M → T.Seed} {matSeed z : T.Seed}
    {ds dr : List T.Seed} {dp : List T.PkHash} {log0 log1 : (xiphosOracleSpec T).Log}
    (h : Game01Rel alg s divs rho matSeed z ds dr dp log0 log1)
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i} {r : (xiphosOracleSpec T).range i}
    (hnot : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∉ Game01BadKeysFull alg s divs matSeed z ds dr dp) :
    Game01Rel alg s divs rho matSeed z ds dr dp
      (⟨⟨i, t⟩, r⟩ :: log0) (⟨⟨i, t⟩, r⟩ :: log1) where
  agree x hx := by
    by_cases hxt : x = ⟨i, t⟩
    · subst hxt; simp
    · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, h.agree x hx]
  pubDiv j := by
    have hne : (⟨.H_div, (matSeed, divs j)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ :=
      fun e => hnot (e ▸ Or.inl ⟨j, rfl⟩)
    rw [dlookup_cons_ne' hne]; exact h.pubDiv j
  fbDummy cth dms hl :=
    h.fbDummy cth dms (by
      have hne : (⟨.H_fb, (z, cth)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ :=
        fun e => hnot (e ▸ Or.inr (Or.inl ⟨cth, rfl⟩))
      rwa [dlookup_cons_ne' hne] at hl)
  dummyDivRho dms hms rhoD hl :=
    h.dummyDivRho dms hms rhoD (by
      have hne : (⟨.H_div, (dms, alg.zeroDiv)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ :=
        fun e => hnot (e ▸ Or.inr (Or.inr (Or.inl ⟨alg.zeroDiv, dms, hms, rfl⟩)))
      rwa [dlookup_cons_ne' hne] at hl)
  dummyRhoPkh rhoD hr pkhD hl :=
    h.dummyRhoPkh rhoD hr pkhD (by
      have hne : (⟨.H_pk, alg.derivePk s rhoD⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ :=
        fun e => hnot (e ▸ Or.inr (Or.inr (Or.inr (Or.inl ⟨rhoD, hr, rfl⟩))))
      rwa [dlookup_cons_ne' hne] at hl)

private theorem Game01Rel.cons_fb_fresh {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {divs : Fin M → T.Div} {rho : Fin M → T.Seed}
    {matSeed z : T.Seed} {ds dr : List T.Seed} {dp : List T.PkHash}
    {log0 log1 : (xiphosOracleSpec T).Log}
    (h : Game01Rel alg s divs rho matSeed z ds dr dp log0 log1)
    {cth : T.CtHash} {dms : T.Seed}
    (hnot0 : ∀ d, ⟨.H_div, (dms, d)⟩ ∉ log0.keys) :
    Game01Rel alg s divs rho matSeed z (dms :: ds) dr dp
      (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: log0) log1 where
  agree x hx := by
    have hne : x ≠ ⟨.H_fb, (z, cth)⟩ := fun e => hx (e ▸ Or.inr (Or.inl ⟨cth, rfl⟩))
    rw [dlookup_cons_ne' hne]
    exact h.agree x fun hm => hx (Game01BadKeysFull.mono (List.subset_cons_self _ _)
      (List.Subset.refl _) (List.Subset.refl _) hm)
  pubDiv j := by
    have hne : (⟨.H_div, (matSeed, divs j)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_fb, (z, cth)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne]; exact h.pubDiv j
  fbDummy cth' dms' hl := by
    by_cases hc : cth' = cth
    · subst hc; rw [List.dlookup_cons_eq] at hl; cases hl; exact List.mem_cons_self
    · have hne : (⟨.H_fb, (z, cth')⟩ : (xiphosOracleSpec T).Query) ≠
          ⟨.H_fb, (z, cth)⟩ := fun e => hc (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2
      rw [dlookup_cons_ne' hne] at hl; exact .tail _ (h.fbDummy cth' dms' hl)
  dummyDivRho dms' hms rhoD hl := by
    have hne : (⟨.H_div, (dms', alg.zeroDiv)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_fb, (z, cth)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl
    rcases List.mem_cons.mp hms with rfl | hms'
    · exact absurd (List.mem_keys_of_mem (List.of_mem_dlookup hl)) (hnot0 alg.zeroDiv)
    · exact h.dummyDivRho dms' hms' rhoD hl
  dummyRhoPkh rhoD hr pkhD hl := by
    have hne : (⟨.H_pk, alg.derivePk s rhoD⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_fb, (z, cth)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl; exact h.dummyRhoPkh rhoD hr pkhD hl

private theorem Game01Rel.cons_dummyDiv {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {divs : Fin M → T.Div} {rho : Fin M → T.Seed}
    {matSeed z : T.Seed} {ds dr : List T.Seed} {dp : List T.PkHash}
    {log0 log1 : (xiphosOracleSpec T).Log}
    (h : Game01Rel alg s divs rho matSeed z ds dr dp log0 log1)
    {dms : T.Seed} (hdms : dms ∈ ds) (hms_ne : dms ≠ matSeed)
    {rhoD : T.Seed} (hnot0 : ⟨.H_pk, alg.derivePk s rhoD⟩ ∉ log0.keys) :
    Game01Rel alg s divs rho matSeed z ds (rhoD :: dr) dp
      (⟨⟨.H_div, (dms, alg.zeroDiv)⟩, rhoD⟩ :: log0) log1 where
  agree x hx := by
    have hne : x ≠ ⟨.H_div, (dms, alg.zeroDiv)⟩ :=
      fun e => hx (e ▸ Or.inr (Or.inr (Or.inl ⟨alg.zeroDiv, dms, hdms, rfl⟩)))
    rw [dlookup_cons_ne' hne]
    exact h.agree x fun hm => hx (Game01BadKeysFull.mono (List.Subset.refl _)
      (List.subset_cons_self _ _) (List.Subset.refl _) hm)
  pubDiv j := by
    have hne : (⟨.H_div, (matSeed, divs j)⟩ : (xiphosOracleSpec T).Query) ≠
        ⟨.H_div, (dms, alg.zeroDiv)⟩ :=
      fun e => hms_ne (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1.symm
    rw [dlookup_cons_ne' hne]; exact h.pubDiv j
  fbDummy cth dms' hl := h.fbDummy cth dms' (by
    have hne : (⟨.H_fb, (z, cth)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (dms, alg.zeroDiv)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl; exact hl)
  dummyDivRho dms' hms' rhoD' hl := by
    by_cases he : dms' = dms
    · subst he; rw [List.dlookup_cons_eq] at hl; cases hl; exact List.mem_cons_self
    · have hne : (⟨.H_div, (dms', alg.zeroDiv)⟩ : (xiphosOracleSpec T).Query) ≠
          ⟨.H_div, (dms, alg.zeroDiv)⟩ := fun e => he (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1
      rw [dlookup_cons_ne' hne] at hl; exact .tail _ (h.dummyDivRho dms' hms' rhoD' hl)
  dummyRhoPkh rhoD' hr pkhD hl := by
    have hne : (⟨.H_pk, alg.derivePk s rhoD'⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (dms, alg.zeroDiv)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact absurd (List.mem_keys_of_mem (List.of_mem_dlookup hl)) hnot0
    · exact h.dummyRhoPkh rhoD' hr' pkhD hl

private theorem Game01Rel.cons_dummyPk {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {divs : Fin M → T.Div} {rho : Fin M → T.Seed}
    {matSeed z : T.Seed} {ds dr : List T.Seed} {dp : List T.PkHash}
    {log0 log1 : (xiphosOracleSpec T).Log}
    (h : Game01Rel alg s divs rho matSeed z ds dr dp log0 log1)
    {rhoD : T.Seed} (hrho : rhoD ∈ dr) {pkhD : T.PkHash} :
    Game01Rel alg s divs rho matSeed z ds dr (pkhD :: dp)
      (⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ :: log0) log1 where
  agree x hx := by
    have hne : x ≠ ⟨.H_pk, alg.derivePk s rhoD⟩ :=
      fun e => hx (e ▸ Or.inr (Or.inr (Or.inr (Or.inl ⟨rhoD, hrho, rfl⟩))))
    rw [dlookup_cons_ne' hne]
    exact h.agree x fun hm => hx (Game01BadKeysFull.mono (List.Subset.refl _)
      (List.Subset.refl _) (List.subset_cons_self _ _) hm)
  pubDiv j := by
    have hne : (⟨.H_div, (matSeed, divs j)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_pk, alg.derivePk s rhoD⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne]; exact h.pubDiv j
  fbDummy cth dms hl := h.fbDummy cth dms (by
    have hne : (⟨.H_fb, (z, cth)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_pk, alg.derivePk s rhoD⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl; exact hl)
  dummyDivRho dms hms rhoD' hl := h.dummyDivRho dms hms rhoD' (by
    have hne : (⟨.H_div, (dms, alg.zeroDiv)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_pk, alg.derivePk s rhoD⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl; exact hl)
  dummyRhoPkh rhoD' hr' pkhD' hl := by
    by_cases he : rhoD' = rhoD
    · subst he; rw [List.dlookup_cons_eq] at hl; cases hl; exact List.mem_cons_self
    · have hne : (⟨.H_pk, alg.derivePk s rhoD'⟩ : (xiphosOracleSpec T).Query) ≠
          ⟨.H_pk, alg.derivePk s rhoD⟩ := fun e =>
        he (alg.derivePk_injective s (eq_of_heq (Sigma.mk.inj e).2))
      rw [dlookup_cons_ne' hne] at hl; exact .tail _ (h.dummyRhoPkh rhoD' hr' pkhD' hl)

private theorem Game01Rel.cons_dummyFo {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {divs : Fin M → T.Div} {rho : Fin M → T.Seed}
    {matSeed z : T.Seed} {ds dr : List T.Seed} {dp : List T.PkHash}
    {log0 log1 : (xiphosOracleSpec T).Log}
    (h : Game01Rel alg s divs rho matSeed z ds dr dp log0 log1)
    {m : T.Msg} {pkhD : T.PkHash} (hpkh : pkhD ∈ dp) (rPrime : T.FoRand) :
    Game01Rel alg s divs rho matSeed z ds dr dp
      (⟨⟨.H_FO, (m, pkhD)⟩, rPrime⟩ :: log0) log1 where
  agree x hx := by
    have hne : x ≠ ⟨.H_FO, (m, pkhD)⟩ :=
      fun e => hx (e ▸ Or.inr (Or.inr (Or.inr (Or.inr ⟨m, pkhD, hpkh, rfl⟩))))
    rw [dlookup_cons_ne' hne]; exact h.agree x hx
  pubDiv j := by
    have hne : (⟨.H_div, (matSeed, divs j)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_FO, (m, pkhD)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne]; exact h.pubDiv j
  fbDummy cth dms hl := h.fbDummy cth dms (by
    have hne : (⟨.H_fb, (z, cth)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_FO, (m, pkhD)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl; exact hl)
  dummyDivRho dms hms rhoD hl := h.dummyDivRho dms hms rhoD (by
    have hne : (⟨.H_div, (dms, alg.zeroDiv)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_FO, (m, pkhD)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl; exact hl)
  dummyRhoPkh rhoD hr pkhD' hl := h.dummyRhoPkh rhoD hr pkhD' (by
    have hne : (⟨.H_pk, alg.derivePk s rhoD⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_FO, (m, pkhD)⟩ :=
      fun e => by cases e
    rw [dlookup_cons_ne' hne] at hl; exact hl)

private theorem runRandom_query_hit_key_eq_one {T : XiphosTypes}
    {K : Set (xiphosOracleSpec T).Query} {log1 : (xiphosOracleSpec T).Log}
    {Q : MultiOracleComp (xiphosOracleSpec T) Bool} {x : (xiphosOracleSpec T).Query}
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool}
    (hQ : Q = .query i t k) (hx : x = ⟨i, t⟩) (hK : x ∈ K) :
    (Q.runRandom log1).toOuterMeasure {y | ∃ w ∈ K, w ∈ y.2.keys} = 1 := by
  subst hQ; subst hx
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  rintro ⟨_, _⟩ hsupp
  obtain ⟨_, _, h1, hrm, _, _⟩ := runRandom_query_step hsupp
  exact ⟨⟨i, t⟩, hK, List.mem_keys_of_mem (runRandom_log_subset h1 hrm)⟩

/-- Core inductive coupling between real single-`matSeed` `compileCcaGame0` (with `H_div(matSeed, d)`
on all diversifiers and `H_fb(z, cth)` + dummy `(H_div, H_pk, H_FO)` on AEAD failure) and decoupled
`compileCcaGame1` (`pubKeys` + α-renamed `unpubSeed := matSeed`). -/
private theorem compileCcaGame0_vs_game1_ind {T : XiphosTypes} {M : ℕ}
    (alg : XiphosAlg T) (s : T.SecretVec) (divs : Fin M → T.Div)
    (rho : Fin M → T.Seed) (matSeed z : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {bDiv bPk bFo : ℕ} {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD)
    {ds dr : List T.Seed} {dp : List T.PkHash}
    (hms_not : matSeed ∉ ds) (hds_ne : ∀ dms ∈ ds, dms ≠ matSeed)
    {log0 log1 : (xiphosOracleSpec T).Log}
    (hrel : Game01Rel alg s divs rho matSeed z ds dr dp log0 log1)
    (hd0 : nonMsDivCount matSeed log0 + qRO .H_div + qD ≤ bDiv)
    (hd1 : log1.count .H_div + qRO .H_div + qD ≤ bDiv)
    (hp0 : log0.count .H_pk + qRO .H_pk + qD ≤ bPk)
    (hp1 : log1.count .H_pk + qRO .H_pk + qD ≤ bPk)
    (hf0 : log0.count .H_FO + qRO .H_FO + qD ≤ bFo)
    (hf1 : log1.count .H_FO + qRO .H_FO + qD ≤ bFo) :
    let pubKeys : Fin M → T.Div × T.Pk := fun j => (divs j, alg.derivePk s (rho j))
    let K := Game01BadKeysFull alg s divs matSeed z ds dr dp
    let p0 := (compileCcaGame0 alg s matSeed z ivkC challenge A).runRandom log0
    let p1 := (compileCcaGame1 alg s pubKeys matSeed ivkC challenge A).runRandom log1
    let ε_d : ℝ≥0∞ :=
      ((2 * bDiv + 2 * bPk + 1 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      ((2 * bFo : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash
    let ε_d_adv : ℝ≥0∞ :=
      ((bDiv + bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      (bFo : ℝ≥0∞) / Fintype.card T.PkHash
    p0.toOuterMeasure {y | y.1 = true} ≤
      p1.toOuterMeasure {y | y.1 = true} + p1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
        (qD : ℝ≥0∞) * (ε_d + ε_d_adv) ∧
    p1.toOuterMeasure {y | y.1 = true} ≤
      p0.toOuterMeasure {y | y.1 = true} + p1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
        (qD : ℝ≥0∞) * (ε_d + ε_d_adv) := by
  intro pubKeys K p0 p1 ε_d ε_d_adv
  let ε_step : ℝ≥0∞ := ε_d + ε_d_adv
  dsimp only [p0, p1]
  induction hq generalizing ds dr dp log0 log1 with
  | pure a qRO qD =>
    simp only [compileCcaGame0, compileCcaGame1, MultiOracleComp.runRandom,
      PMF.toOuterMeasure_pure_apply]
    constructor
    · exact le_self_add.trans le_self_add
    · exact le_self_add.trans le_self_add
  | @roQuery i t k qRO qD _ ih =>
    by_cases hK : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∈ K
    · have hone := runRandom_query_hit_key_eq_one (log1 := log1)
        (Q := compileCcaGame1 alg s pubKeys matSeed ivkC challenge (.roQuery i t k))
        rfl rfl hK
      have h1_le := pmf_toOuterMeasure_le_one
        ((compileCcaGame0 alg s matSeed z ivkC challenge (.roQuery i t k)).runRandom log0) {y | y.1 = true}
      have h2_le := pmf_toOuterMeasure_le_one
        ((compileCcaGame1 alg s pubKeys matSeed ivkC challenge (.roQuery i t k)).runRandom log1) {y | y.1 = true}
      rw [hone]
      exact ⟨(h1_le.trans le_add_self).trans le_self_add,
        (h2_le.trans le_add_self).trans le_self_add⟩
    · simp only [compileCcaGame0, compileCcaGame1, MultiOracleComp.runRandom, hrel.agree ⟨i, t⟩ hK]
      have hbd_step (i' : XiphosOracleId) (c0 : ℕ) (B : ℕ)
          (h : c0 + Function.update qRO i (qRO i + 1) i' + qD ≤ B) :
          (c0 + if i = i' then 1 else 0) + qRO i' + qD ≤ B := by
        rcases eq_or_ne i i' with rfl | hne
        · rw [Function.update_self] at h; rw [ite_eq_left rfl]; omega
        · rw [Function.update_of_ne hne.symm] at h; rw [ite_eq_right hne]; omega
      have hbd_le (i' : XiphosOracleId) : qRO i' ≤ Function.update qRO i (qRO i + 1) i' := by
        rcases eq_or_ne i i' with rfl | hne
        · rw [Function.update_self]; omega
        · rw [Function.update_of_ne hne.symm]
      cases hlk1 : log1.dlookup ⟨i, t⟩ with
      | some r =>
        exact ih r hms_not hds_ne hrel
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hbd_le .H_div) _) _) hd0)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hbd_le .H_div) _) _) hd1)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hbd_le .H_pk) _) _) hp0)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hbd_le .H_pk) _) _) hp1)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hbd_le .H_FO) _) _) hf0)
          (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hbd_le .H_FO) _) _) hf1)
      | none =>
        have hstep (r : (xiphosOracleSpec T).range i) := ih r hms_not hds_ne (hrel.cons_both hK (r := r))
          (le_trans (Nat.add_le_add_right (Nat.add_le_add_right (nonMsDivCount_cons_le matSeed i t r log0) _) _)
            (hbd_step .H_div (nonMsDivCount matSeed log0) bDiv hd0))
          (by rw [count_cons_eq]; exact hbd_step .H_div (log1.count .H_div) bDiv hd1)
          (by rw [count_cons_eq]; exact hbd_step .H_pk (log0.count .H_pk) bPk hp0)
          (by rw [count_cons_eq]; exact hbd_step .H_pk (log1.count .H_pk) bPk hp1)
          (by rw [count_cons_eq]; exact hbd_step .H_FO (log0.count .H_FO) bFo hf0)
          (by rw [count_cons_eq]; exact hbd_step .H_FO (log1.count .H_FO) bFo hf1)
        have hbm0 := PMF.toOuterMeasure_bind_apply (uniform ((xiphosOracleSpec T).range i))
          (fun r => (compileCcaGame0 alg s matSeed z ivkC challenge (k r)).runRandom (⟨⟨i, t⟩, r⟩ :: log0))
          {y | y.1 = true}
        have hbm1 := PMF.toOuterMeasure_bind_apply (uniform ((xiphosOracleSpec T).range i))
          (fun r => (compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k r)).runRandom (⟨⟨i, t⟩, r⟩ :: log1))
          {y | y.1 = true}
        have hbmK := PMF.toOuterMeasure_bind_apply (uniform ((xiphosOracleSpec T).range i))
          (fun r => (compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k r)).runRandom (⟨⟨i, t⟩, r⟩ :: log1))
          {y | ∃ x ∈ K, x ∈ y.2.keys}
        change ((uniform _).bind _).toOuterMeasure _ ≤ _ + _ + _ ∧ _
        rw [hbm0, hbm1, hbmK]
        have hlift (f g : (xiphosOracleSpec T).range i → ℝ≥0∞)
            (hfg : ∀ r, f r ≤ g r + ((compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k r)).runRandom
              (⟨⟨i, t⟩, r⟩ :: log1)).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step) :
            ∑' r, (uniform ((xiphosOracleSpec T).range i)) r * f r ≤
              ∑' r, (uniform ((xiphosOracleSpec T).range i)) r * g r +
              ∑' r, (uniform ((xiphosOracleSpec T).range i)) r *
                ((compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k r)).runRandom
                  (⟨⟨i, t⟩, r⟩ :: log1)).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
              (qD : ℝ≥0∞) * ε_step := by
          refine (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hfg r) _).trans_eq ?_
          simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
        exact ⟨hlift _ _ fun r => (hstep r).1, hlift _ _ fun r => (hstep r).2⟩
  | @decQuery dq k qRO qD h_k ih =>
    have hqD_succ : ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step = (qD : ℝ≥0∞) * ε_step + ε_step := by
      push_cast; ring
    have hdiv_avg_le {β : Type} (Q : PMF (β × (xiphosOracleSpec T).Log))
        (hcnt : ∀ y ∈ Q.support, y.2.count .H_div ≤ bDiv) :
        ∑' dms : T.Seed, (uniform T.Seed) dms *
          Q.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys} ≤
        (bDiv : ℝ≥0∞) / Fintype.card T.Seed := by
      calc _ = ∑' y, Q y * (uniform T.Seed).toOuterMeasure
              {dms | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys} := by
            simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]; refine tsum_congr fun y => tsum_congr fun dms => ?_
            classical
            rw [Set.indicator_apply, Set.indicator_apply]
            by_cases h : ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys <;>
              simp [Set.mem_ofPred_eq, h, mul_comm]
        _ ≤ ∑' y, Q y * ((bDiv : ℝ≥0∞) / Fintype.card T.Seed) :=
            ENNReal.tsum_le_tsum fun y => by
              by_cases hy : y ∈ Q.support
              · exact mul_le_mul_right (by
                  rw [uniform_apply_set]; gcongr
                  exact_mod_cast (ncard_divSeeds_le y.2).trans (hcnt y hy)) _
              · simp [show Q y = 0 by simpa [PMF.mem_support_iff] using hy]
        _ = _ := pmf_tsum_mul_const _ _
    have hpk_avg_le {β : Type} (Q : PMF (β × (xiphosOracleSpec T).Log))
        (hcnt : ∀ y ∈ Q.support, y.2.count .H_pk ≤ bPk) :
        ∑' rhoD : T.Seed, (uniform T.Seed) rhoD *
          Q.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys} ≤
        (bPk : ℝ≥0∞) / Fintype.card T.Seed := by
      calc _ = ∑' y, Q y * (uniform T.Seed).toOuterMeasure
              {rhoD | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys} := by
            simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]; refine tsum_congr fun y => tsum_congr fun rhoD => ?_
            classical
            rw [Set.indicator_apply, Set.indicator_apply]
            by_cases h : ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys <;>
              simp [Set.mem_ofPred_eq, h, mul_comm]
        _ ≤ ∑' y, Q y * ((bPk : ℝ≥0∞) / Fintype.card T.Seed) :=
            ENNReal.tsum_le_tsum fun y => by
              by_cases hy : y ∈ Q.support
              · exact mul_le_mul_right (by
                  rw [uniform_apply_set]; gcongr
                  exact_mod_cast (ncard_pkSeeds_le alg s y.2).trans (hcnt y hy)) _
              · simp [show Q y = 0 by simpa [PMF.mem_support_iff] using hy]
        _ = _ := pmf_tsum_mul_const _ _
    have hfo_avg_le {β : Type} (Q : PMF (β × (xiphosOracleSpec T).Log))
        (hcnt : ∀ y ∈ Q.support, y.2.count .H_FO ≤ bFo) :
        ∑' pkhD : T.PkHash, (uniform T.PkHash) pkhD *
          Q.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys} ≤
        (bFo : ℝ≥0∞) / Fintype.card T.PkHash := by
      calc _ = ∑' y, Q y * (uniform T.PkHash).toOuterMeasure
              {pkhD | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys} := by
            simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]; refine tsum_congr fun y => tsum_congr fun pkhD => ?_
            classical
            rw [Set.indicator_apply, Set.indicator_apply]
            by_cases h : ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys <;>
              simp [Set.mem_ofPred_eq, h, mul_comm]
        _ ≤ ∑' y, Q y * ((bFo : ℝ≥0∞) / Fintype.card T.PkHash) :=
            ENNReal.tsum_le_tsum fun y => by
              by_cases hy : y ∈ Q.support
              · exact mul_le_mul_right (by
                  rw [uniform_apply_set]; gcongr
                  exact_mod_cast (ncard_foPkhs_le y.2).trans (hcnt y hy)) _
              · simp [show Q y = 0 by simpa [PMF.mem_support_iff] using hy]
        _ = _ := pmf_tsum_mul_const _ _
    have hsplit_add {α : Type} [Fintype α] [Nonempty α] (p : PMF (Bool × (xiphosOracleSpec T).Log))
        (q : PMF (Bool × (xiphosOracleSpec T).Log))
        (f : α → PMF (Bool × (xiphosOracleSpec T).Log))
        (B : Set α) (S : α → Set (xiphosOracleSpec T).Query)
        {εB εS : ℝ≥0∞}
        (hB : (uniform α).toOuterMeasure B ≤ εB)
        (hS : ∑' a, (uniform α) a * q.toOuterMeasure {y | ∃ x ∈ S a, x ∈ y.2.keys} ≤ εS)
        (hdir : ∀ a, a ∉ B →
          (f a).toOuterMeasure {y | y.1 = true} ≤
            q.toOuterMeasure {y | y.1 = true} +
            q.toOuterMeasure {y | ∃ x ∈ K ∪ S a, x ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step)
        (hdir_sym : ∀ a, a ∉ B →
          q.toOuterMeasure {y | y.1 = true} ≤
            (f a).toOuterMeasure {y | y.1 = true} +
            q.toOuterMeasure {y | ∃ x ∈ K ∪ S a, x ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step)
        (hpeq : p = (uniform α).bind f) :
        p.toOuterMeasure {y | y.1 = true} ≤
          q.toOuterMeasure {y | y.1 = true} + q.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
            ((qD : ℝ≥0∞) * ε_step + (εB + εS)) ∧
        q.toOuterMeasure {y | y.1 = true} ≤
          p.toOuterMeasure {y | y.1 = true} + q.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
            ((qD : ℝ≥0∞) * ε_step + (εB + εS)) := by
      have hunion (a : α) :
          q.toOuterMeasure {y | ∃ x ∈ K ∪ S a, x ∈ y.2.keys} ≤
          q.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
          q.toOuterMeasure {y | ∃ x ∈ S a, x ∈ y.2.keys} :=
        (q.toOuterMeasure.mono (fun (y : Bool × (xiphosOracleSpec T).Log) hy => by
          obtain ⟨x, hx, hm⟩ := hy
          exact hx.elim (fun h => Or.inl ⟨x, h, hm⟩) (fun h => Or.inr ⟨x, h, hm⟩))).trans
          (pmf_toOuterMeasure_union_le ..)
      rw [hpeq, PMF.toOuterMeasure_bind_apply]
      have hB_meas : ∑' a, B.indicator (uniform α) a = (uniform α).toOuterMeasure B :=
        (PMF.toOuterMeasure_apply ..).symm
      constructor
      · calc ∑' a, (uniform α) a * (f a).toOuterMeasure {y | y.1 = true}
            ≤ ∑' a, (B.indicator (uniform α) a + (uniform α) a *
                (q.toOuterMeasure {y | y.1 = true} + q.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                 q.toOuterMeasure {y | ∃ x ∈ S a, x ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step)) :=
              ENNReal.tsum_le_tsum fun a => by
                by_cases ha : a ∈ B
                · rw [Set.indicator_of_mem ha]
                  exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _))
                · rw [Set.indicator_of_notMem ha, zero_add]
                  exact mul_le_mul_right ((hdir a ha).trans ((add_le_add_left (add_le_add_right (hunion a) _) _).trans_eq (by ac_rfl))) _
          _ = (uniform α).toOuterMeasure B +
                (q.toOuterMeasure {y | y.1 = true} + q.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                 (∑' a, (uniform α) a * q.toOuterMeasure {y | ∃ x ∈ S a, x ∈ y.2.keys}) +
                 (qD : ℝ≥0∞) * ε_step) := by
              rw [ENNReal.tsum_add, hB_meas]; congr 1
              simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
          _ ≤ _ := (add_le_add hB (add_le_add_left (add_le_add_right hS _) _)).trans_eq (by ac_rfl)
      · have hrev : q.toOuterMeasure {y | y.1 = true} ≤
            ∑' a, (B.indicator (uniform α) a + (uniform α) a *
              ((f a).toOuterMeasure {y | y.1 = true} + q.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
               q.toOuterMeasure {y | ∃ x ∈ S a, x ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step)) := by
          rw [← pmf_tsum_mul_const (uniform α) (q.toOuterMeasure {y | y.1 = true})]
          refine ENNReal.tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ B
          · rw [Set.indicator_of_mem ha]
            exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _))
          · rw [Set.indicator_of_notMem ha, zero_add]
            exact mul_le_mul_right ((hdir_sym a ha).trans ((add_le_add_left (add_le_add_right (hunion a) _) _).trans_eq (by ac_rfl))) _
        exact hrev.trans ((by
          rw [ENNReal.tsum_add, hB_meas]; congr 1
          simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const] : _ =
          (uniform α).toOuterMeasure B +
            ((∑' a, (uniform α) a * (f a).toOuterMeasure {y | y.1 = true}) +
             q.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
             (∑' a, (uniform α) a * q.toOuterMeasure {y | ∃ x ∈ S a, x ∈ y.2.keys}) +
             (qD : ℝ≥0∞) * ε_step)).trans_le
          ((add_le_add hB (add_le_add_left (add_le_add_right hS _) _)).trans_eq (by ac_rfl)))
    dsimp only [compileCcaGame0, compileCcaGame1]
    by_cases hch : dq = challenge
    · rw [ite_eq_left hch, ite_eq_left hch]
      have hsub := ih .botStage1 hms_not hds_ne hrel
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hqD_succ]
      exact ⟨hsub.1.trans (add_le_add_right le_self_add _),
        hsub.2.trans (add_le_add_right le_self_add _)⟩
    · rw [ite_eq_right hch, ite_eq_right hch]
      let m := alg.pkeDecrypt s dq.ctX
      let ecdhSS := alg.kaAgree ivkC dq.epk
      have hshared {l0 l1 : (xiphosOracleSpec T).Log}
          (hr : Game01Rel alg s divs rho matSeed z ds dr dp l0 l1)
          (f0 : T.CtHash → T.SharedSecret → T.AeadKey → MultiOracleComp (xiphosOracleSpec T) Bool)
          (f1 : T.CtHash → T.SharedSecret → T.AeadKey → MultiOracleComp (xiphosOracleSpec T) Bool)
          (hstep : ∀ cth ssX kEnc l0' l1',
            Game01Rel alg s divs rho matSeed z ds dr dp l0' l1' →
            nonMsDivCount matSeed l0' = nonMsDivCount matSeed l0 ∧ l1'.count .H_div = l1.count .H_div →
            l0'.count .H_pk = l0.count .H_pk → l1'.count .H_pk = l1.count .H_pk →
            l0'.count .H_FO = l0.count .H_FO → l1'.count .H_FO = l1.count .H_FO →
            let p0' := (f0 cth ssX kEnc).runRandom l0'
            let p1' := (f1 cth ssX kEnc).runRandom l1'
            p0'.toOuterMeasure {y | y.1 = true} ≤
              p1'.toOuterMeasure {y | y.1 = true} +
              p1'.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step ∧
            p1'.toOuterMeasure {y | y.1 = true} ≤
              p0'.toOuterMeasure {y | y.1 = true} +
              p1'.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step) :
          let p0' := (MultiOracleComp.query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX => .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
              f0 cth ssX kEnc).runRandom l0
          let p1' := (MultiOracleComp.query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX => .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
              f1 cth ssX kEnc).runRandom l1
          p0'.toOuterMeasure {y | y.1 = true} ≤
            p1'.toOuterMeasure {y | y.1 = true} +
            p1'.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step ∧
          p1'.toOuterMeasure {y | y.1 = true} ≤
            p0'.toOuterMeasure {y | y.1 = true} +
            p1'.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step := by
        have hlift1 {i : XiphosOracleId} (hi : i ≠ .H_div ∧ i ≠ .H_fb ∧ i ≠ .H_pk ∧ i ≠ .H_FO)
            (t : (xiphosOracleSpec T).domain i)
            (g0 g1 : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool)
            {a0 a1 : (xiphosOracleSpec T).Log}
            (hra : Game01Rel alg s divs rho matSeed z ds dr dp a0 a1)
            (hs : ∀ r a0' a1', Game01Rel alg s divs rho matSeed z ds dr dp a0' a1' →
              nonMsDivCount matSeed a0' = nonMsDivCount matSeed a0 ∧ a1'.count .H_div = a1.count .H_div →
              a0'.count .H_pk = a0.count .H_pk → a1'.count .H_pk = a1.count .H_pk →
              a0'.count .H_FO = a0.count .H_FO → a1'.count .H_FO = a1.count .H_FO →
              ((g0 r).runRandom a0').toOuterMeasure {y | y.1 = true} ≤
                ((g1 r).runRandom a1').toOuterMeasure {y | y.1 = true} +
                ((g1 r).runRandom a1').toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step ∧
              ((g1 r).runRandom a1').toOuterMeasure {y | y.1 = true} ≤
                ((g0 r).runRandom a0').toOuterMeasure {y | y.1 = true} +
                ((g1 r).runRandom a1').toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step) :
            ((MultiOracleComp.query i t g0).runRandom a0).toOuterMeasure {y | y.1 = true} ≤
              ((MultiOracleComp.query i t g1).runRandom a1).toOuterMeasure {y | y.1 = true} +
              ((MultiOracleComp.query i t g1).runRandom a1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
              ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step ∧
            ((MultiOracleComp.query i t g1).runRandom a1).toOuterMeasure {y | y.1 = true} ≤
              ((MultiOracleComp.query i t g0).runRandom a0).toOuterMeasure {y | y.1 = true} +
              ((MultiOracleComp.query i t g1).runRandom a1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
              ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step := by
          have hnotK : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∉ K := by
            rintro (⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩)
            · exact hi.1 (Sigma.mk.inj e).1
            · exact hi.2.1 (Sigma.mk.inj e).1
            · exact hi.1 (Sigma.mk.inj e).1
            · exact hi.2.2.1 (Sigma.mk.inj e).1
            · exact hi.2.2.2 (Sigma.mk.inj e).1
          rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T),
            MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]
          dsimp only
          rw [hra.agree ⟨i, t⟩ hnotK]
          cases a1.dlookup ⟨i, t⟩ with
          | some r => exact hs r a0 a1 hra ⟨rfl, rfl⟩ rfl rfl rfl rfl
          | none =>
            have hsr (r : (xiphosOracleSpec T).range i) := hs r _ _ (hra.cons_both (r := r) hnotK)
              ⟨nonMsDivCount_cons_nondiv matSeed hi.1 t r a0, by rw [count_cons_eq, ite_eq_right hi.1, add_zero]⟩
              (by rw [count_cons_eq, ite_eq_right hi.2.2.1, add_zero])
              (by rw [count_cons_eq, ite_eq_right hi.2.2.1, add_zero])
              (by rw [count_cons_eq, ite_eq_right hi.2.2.2, add_zero])
              (by rw [count_cons_eq, ite_eq_right hi.2.2.2, add_zero])
            simp_rw [PMF.toOuterMeasure_bind_apply]
            have hsum (u v : (xiphosOracleSpec T).range i → ℝ≥0∞)
                (huv : ∀ r, u r ≤ v r + ((g1 r).runRandom (⟨⟨i, t⟩, r⟩ :: a1)).toOuterMeasure
                  {y | ∃ x ∈ K, x ∈ y.2.keys} + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step) :
                ∑' r, (uniform _) r * u r ≤ ∑' r, (uniform _) r * v r +
                  ∑' r, (uniform _) r * ((g1 r).runRandom (⟨⟨i, t⟩, r⟩ :: a1)).toOuterMeasure
                    {y | ∃ x ∈ K, x ∈ y.2.keys} + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_step :=
              (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (huv r) _).trans_eq
                (by simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const])
            exact ⟨hsum _ _ fun r => (hsr r).1, hsum _ _ fun r => (hsr r).2⟩
        exact hlift1 (i := .H_ct) ⟨by decide, by decide, by decide, by decide⟩ dq.ctX
          (fun cth => .query .H_ss (m, cth) fun ssX => .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc => f0 cth ssX kEnc)
          (fun cth => .query .H_ss (m, cth) fun ssX => .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc => f1 cth ssX kEnc)
          hr fun cth l0a l1a ha hc0 hp0' hp1' hf0' hf1' =>
          hlift1 (i := .H_ss) ⟨by decide, by decide, by decide, by decide⟩ (m, cth)
            (fun ssX => .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc => f0 cth ssX kEnc)
            (fun ssX => .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc => f1 cth ssX kEnc)
            ha fun ssX l0b l1b hb hc0b hp0b hp1b hf0b hf1b =>
            hlift1 (i := .H_KDF) ⟨by decide, by decide, by decide, by decide⟩ (ecdhSS, dq.epk, ssX)
              (f0 cth ssX) (f1 cth ssX) hb
              fun kEnc l0c l1c hc hc0c hp0c hp1c hf0c hf1c =>
              hstep cth ssX kEnc l0c l1c hc
                ⟨hc0c.1.trans (hc0b.1.trans hc0.1), hc0c.2.trans (hc0b.2.trans hc0.2)⟩
                (hp0c.trans (hp0b.trans hp0')) (hp1c.trans (hp1b.trans hp1'))
                (hf0c.trans (hf0b.trans hf0')) (hf1c.trans (hf1b.trans hf1'))
      have hcomm0 :
          (decapU12Game0Comp alg s matSeed z ivkC dq >>= fun out =>
            compileCcaGame0 alg s matSeed z ivkC challenge (k out)) =
          (.query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX =>
            .query .H_fb (z, cth) fun dummyMatSeed =>
            .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
            let pt? := alg.aeadDecrypt kEnc dq.aeadCt
            let (selMatSeed, selD) := match pt? with
              | some pt => (matSeed, alg.extractDiv pt)
              | none => (dummyMatSeed, alg.zeroDiv)
            .query .H_div (selMatSeed, selD) fun rhoD =>
            let pkD := alg.derivePk s rhoD
            .query .H_pk pkD fun pkhD =>
            .query .H_FO (m, pkhD) fun rPrime =>
            let ctPrime := alg.pkeEncrypt rPrime pkD m
            match pt? with
            | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)
            | some pt =>
              if dq.ctX = ctPrime then
                match alg.checkNote ivkC dq.epk pt with
                | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage2)
                | some n => compileCcaGame0 alg s matSeed z ivkC challenge (k (.note n))
              else compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)) := by
        dsimp only [decapU12Game0Comp, Bind.bind, MultiOracleComp.bind, m, ecdhSS]
        congr 1; funext cth; congr 1; funext ssX; congr 1; funext dms; congr 1; funext kEnc
        congr 1; funext rhoD; congr 1; funext pkhD; congr 1; funext rPrime
        cases alg.aeadDecrypt kEnc dq.aeadCt with
        | none => rfl
        | some pt =>
          dsimp only; split_ifs
          · cases alg.checkNote ivkC dq.epk pt <;> rfl
          · rfl
      have hcomm1 :
          (decapU12Game1Comp alg s pubKeys matSeed ivkC dq >>= fun out =>
            compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k out)) =
          (.query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX =>
            .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
            match alg.aeadDecrypt kEnc dq.aeadCt with
            | none => compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage1)
            | some pt =>
              decapU12Game1Suffix alg s pubKeys matSeed ivkC dq m pt >>= fun out =>
                compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k out)) := by
        dsimp only [decapU12Game1Comp, Bind.bind, MultiOracleComp.bind, m, ecdhSS]
        congr 1; funext cth; congr 1; funext ssX; congr 1; funext kEnc
        cases alg.aeadDecrypt kEnc dq.aeadCt <;> rfl
      have hswapFbKdf (cth : T.CtHash) (ssX : T.SharedSecret) (l0 : (xiphosOracleSpec T).Log)
          (body : T.Seed → T.AeadKey → MultiOracleComp (xiphosOracleSpec T) Bool) :
          ((MultiOracleComp.query .H_fb (z, cth) fun dms =>
            .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc => body dms kEnc).runRandom l0).map Prod.fst =
          ((MultiOracleComp.query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
            .query .H_fb (z, cth) fun dms => body dms kEnc).runRandom l0).map Prod.fst := by
        have hne : (⟨.H_fb, (z, cth)⟩ : (xiphosOracleSpec T).Query) ≠
            ⟨.H_KDF, (ecdhSS, dq.epk, ssX)⟩ := by intro e; cases e
        simp only [MultiOracleComp.runRandom]
        cases hfb : l0.dlookup ⟨.H_fb, (z, cth)⟩ <;> cases hk : l0.dlookup ⟨.H_KDF, (ecdhSS, dq.epk, ssX)⟩
        · simp only [PMF.map_bind, dlookup_cons_ne' hne, dlookup_cons_ne' hne.symm, hfb, hk]
          have hsw (a : T.Seed) (b : T.AeadKey) :
              ((body a b).runRandom (⟨⟨.H_KDF, (ecdhSS, dq.epk, ssX)⟩, b⟩ ::
                ⟨⟨.H_fb, (z, cth)⟩, a⟩ :: l0)).map Prod.fst =
              ((body a b).runRandom (⟨⟨.H_fb, (z, cth)⟩, a⟩ ::
                ⟨⟨.H_KDF, (ecdhSS, dq.epk, ssX)⟩, b⟩ :: l0)).map Prod.fst :=
            runRandom_fst_congr _ fun x => by
              by_cases h1 : x = ⟨.H_KDF, (ecdhSS, dq.epk, ssX)⟩
              · subst h1; simp [dlookup_cons_ne' hne.symm]
              · by_cases h2 : x = ⟨.H_fb, (z, cth)⟩
                · subst h2; simp [dlookup_cons_ne' hne]
                · simp [dlookup_cons_ne' h1, dlookup_cons_ne' h2]
          simp_rw [hsw]; exact PMF.bind_comm _ _ _
        · rename_i kEnc
          simp [dlookup_cons_ne' hne.symm, hk]
        · rename_i dms
          simp [dlookup_cons_ne' hne, hfb]
        · simp
      have hLhsEq :
          ((decapU12Game0Comp alg s matSeed z ivkC dq >>= fun out =>
            compileCcaGame0 alg s matSeed z ivkC challenge (k out)).runRandom log0).map Prod.fst =
          ((MultiOracleComp.query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX =>
            .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
            .query .H_fb (z, cth) fun dummyMatSeed =>
            let pt? := alg.aeadDecrypt kEnc dq.aeadCt
            let (selMatSeed, selD) := match pt? with
              | some pt => (matSeed, alg.extractDiv pt)
              | none => (dummyMatSeed, alg.zeroDiv)
            .query .H_div (selMatSeed, selD) fun rhoD =>
            let pkD := alg.derivePk s rhoD
            .query .H_pk pkD fun pkhD =>
            .query .H_FO (m, pkhD) fun rPrime =>
            let ctPrime := alg.pkeEncrypt rPrime pkD m
            match pt? with
            | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)
            | some pt =>
              if dq.ctX = ctPrime then
                match alg.checkNote ivkC dq.epk pt with
                | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage2)
                | some n => compileCcaGame0 alg s matSeed z ivkC challenge (k (.note n))
              else compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom log0).map Prod.fst := by
        rw [hcomm0]
        have hlift {i : XiphosOracleId} (t : (xiphosOracleSpec T).domain i)
            (g0 g1 : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool)
            (l : (xiphosOracleSpec T).Log)
            (h : ∀ r l', ((g0 r).runRandom l').map Prod.fst = ((g1 r).runRandom l').map Prod.fst) :
            ((MultiOracleComp.query i t g0).runRandom l).map Prod.fst =
            ((MultiOracleComp.query i t g1).runRandom l).map Prod.fst := by
          simp only [MultiOracleComp.runRandom]
          cases l.dlookup ⟨i, t⟩ with
          | some r => exact h r l
          | none => simp only [PMF.map_bind]; exact congrArg _ (funext fun r => h r _)
        exact hlift _ _ _ _ fun cth _ => hlift _ _ _ _ fun ssX l2 => hswapFbKdf cth ssX l2 _
      have hconv (p : PMF (Bool × (xiphosOracleSpec T).Log)) :
          p.toOuterMeasure {y | y.1 = true} = (p.map Prod.fst) true :=
        pmf_toOuterMeasure_eq_map_true p Prod.fst
      rw [hconv, hLhsEq, ← hconv, hcomm1]
      refine hshared hrel _ _ fun cth ssX kEnc l0' l1' hr' ⟨hd0', hd1'⟩ hp0' hp1' hf0' hf1' => ?_
      cases hdec : alg.aeadDecrypt kEnc dq.aeadCt with
      | some pt =>
        dsimp only
        let d := alg.extractDiv pt
        have hdropFb : ∀ (l : (xiphosOracleSpec T).Log) (dr' : List T.Seed) (dp' : List T.PkHash)
            (dms : T.Seed) (ds' : List T.Seed),
            Game01Rel alg s divs rho matSeed z ds' dr' dp' l l1' →
            (matSeed ∉ ds') → (∀ dms' ∈ ds', dms' ≠ matSeed) →
            nonMsDivCount matSeed l = nonMsDivCount matSeed l0' → l.count .H_pk = l0'.count .H_pk →
            l.count .H_FO = l0'.count .H_FO →
            let p0'' := (MultiOracleComp.query .H_div (matSeed, d) fun rhoD =>
              .query .H_pk (alg.derivePk s rhoD) fun pkhD =>
              .query .H_FO (m, pkhD) fun rPrime =>
              if dq.ctX = alg.pkeEncrypt rPrime (alg.derivePk s rhoD) m then
                match alg.checkNote ivkC dq.epk pt with
                | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage2)
                | some n => compileCcaGame0 alg s matSeed z ivkC challenge (k (.note n))
              else compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom l
            let p1'' := (decapU12Game1Suffix alg s pubKeys matSeed ivkC dq m pt >>= fun out =>
              compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k out)).runRandom l1'
            p0''.toOuterMeasure {y | y.1 = true} ≤
              p1''.toOuterMeasure {y | y.1 = true} +
              p1''.toOuterMeasure {y | ∃ x ∈ Game01BadKeysFull alg s divs matSeed z ds' dr' dp', x ∈ y.2.keys} +
              (qD : ℝ≥0∞) * ε_step ∧
            p1''.toOuterMeasure {y | y.1 = true} ≤
              p0''.toOuterMeasure {y | y.1 = true} +
              p1''.toOuterMeasure {y | ∃ x ∈ Game01BadKeysFull alg s divs matSeed z ds' dr' dp', x ∈ y.2.keys} +
              (qD : ℝ≥0∞) * ε_step := by
          intro l dr' dp' _ ds' hrl hms_not' hds_ne' cld clp clf
          let K' := Game01BadKeysFull alg s divs matSeed z ds' dr' dp'
          have htail (rhoD : T.Seed) (la lb : (xiphosOracleSpec T).Log)
              (hrab : Game01Rel alg s divs rho matSeed z ds' dr' dp' la lb)
              (cd0 : nonMsDivCount matSeed la ≤ nonMsDivCount matSeed log0 + 1)
              (cd1 : lb.count .H_div ≤ log1.count .H_div + 1)
              (cp0 : la.count .H_pk = log0.count .H_pk) (cp1 : lb.count .H_pk = log1.count .H_pk)
              (cf0 : la.count .H_FO = log0.count .H_FO) (cf1 : lb.count .H_FO = log1.count .H_FO) :
              let pkD := alg.derivePk s rhoD
              let cont0 : MultiOracleComp (xiphosOracleSpec T) Bool :=
                .query .H_pk pkD fun pkhD => .query .H_FO (m, pkhD) fun rPrime =>
                if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                  match alg.checkNote ivkC dq.epk pt with
                  | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage2)
                  | some n => compileCcaGame0 alg s matSeed z ivkC challenge (k (.note n))
                else compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)
              let cont1 : MultiOracleComp (xiphosOracleSpec T) Bool :=
                .query .H_pk pkD fun pkhD => .query .H_FO (m, pkhD) fun rPrime =>
                if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                  match alg.checkNote ivkC dq.epk pt with
                  | none => compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage2)
                  | some n => compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k (.note n))
                else compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage1)
              (cont0.runRandom la).toOuterMeasure {y | y.1 = true} ≤
                (cont1.runRandom lb).toOuterMeasure {y | y.1 = true} +
                (cont1.runRandom lb).toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                (qD : ℝ≥0∞) * ε_step ∧
              (cont1.runRandom lb).toOuterMeasure {y | y.1 = true} ≤
                (cont0.runRandom la).toOuterMeasure {y | y.1 = true} +
                (cont1.runRandom lb).toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                (qD : ℝ≥0∞) * ε_step := by
            intro pkD cont0 cont1
            have hstep_fo (pkhD : T.PkHash) (la1 lb1 : (xiphosOracleSpec T).Log)
                (h1 : Game01Rel alg s divs rho matSeed z ds' dr' dp' la1 lb1)
                (cp0' : la1.count .H_pk ≤ log0.count .H_pk + 1)
                (cp1' : lb1.count .H_pk ≤ log1.count .H_pk + 1)
                (cd0' : nonMsDivCount matSeed la1 ≤ nonMsDivCount matSeed log0 + 1)
                (cd1' : lb1.count .H_div ≤ log1.count .H_div + 1)
                (cf0' : la1.count .H_FO = log0.count .H_FO)
                (cf1' : lb1.count .H_FO = log1.count .H_FO) :
                let f0' := fun rPrime =>
                  if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                    match alg.checkNote ivkC dq.epk pt with
                    | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage2)
                    | some n => compileCcaGame0 alg s matSeed z ivkC challenge (k (.note n))
                  else compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)
                let f1' := fun rPrime =>
                  if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                    match alg.checkNote ivkC dq.epk pt with
                    | none => compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage2)
                    | some n => compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k (.note n))
                  else compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage1)
                ((MultiOracleComp.query .H_FO (m, pkhD) f0').runRandom la1).toOuterMeasure {y | y.1 = true} ≤
                  ((MultiOracleComp.query .H_FO (m, pkhD) f1').runRandom lb1).toOuterMeasure {y | y.1 = true} +
                  ((MultiOracleComp.query .H_FO (m, pkhD) f1').runRandom lb1).toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                  (qD : ℝ≥0∞) * ε_step ∧
                ((MultiOracleComp.query .H_FO (m, pkhD) f1').runRandom lb1).toOuterMeasure {y | y.1 = true} ≤
                  ((MultiOracleComp.query .H_FO (m, pkhD) f0').runRandom la1).toOuterMeasure {y | y.1 = true} +
                  ((MultiOracleComp.query .H_FO (m, pkhD) f1').runRandom lb1).toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                  (qD : ℝ≥0∞) * ε_step := by
              intro f0' f1'
              by_cases hKfo : (⟨.H_FO, (m, pkhD)⟩ : (xiphosOracleSpec T).Query) ∈ K'
              · have hone := runRandom_query_hit_key_eq_one (Q := .query .H_FO (m, pkhD) f1') (log1 := lb1) (K := K') rfl rfl hKfo
                rw [hone]
                exact ⟨((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl),
                  ((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl)⟩
              · have hih_out (out : U12Outcome T.Note) (la2 lb2 : (xiphosOracleSpec T).Log)
                    (h2 : Game01Rel alg s divs rho matSeed z ds' dr' dp' la2 lb2)
                    (hd0'' : nonMsDivCount matSeed la2 ≤ nonMsDivCount matSeed log0 + 1)
                    (hd1'' : lb2.count .H_div ≤ log1.count .H_div + 1)
                    (hp0'' : la2.count .H_pk ≤ log0.count .H_pk + 1)
                    (hp1'' : lb2.count .H_pk ≤ log1.count .H_pk + 1)
                    (hf0'' : la2.count .H_FO ≤ log0.count .H_FO + 1)
                    (hf1'' : lb2.count .H_FO ≤ log1.count .H_FO + 1) :=
                  ih out hms_not' hds_ne' h2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                have hbranch (rPrime : T.FoRand) (la2 lb2 : (xiphosOracleSpec T).Log)
                    (h2 : Game01Rel alg s divs rho matSeed z ds' dr' dp' la2 lb2)
                    (hd0'' : nonMsDivCount matSeed la2 ≤ nonMsDivCount matSeed log0 + 1)
                    (hd1'' : lb2.count .H_div ≤ log1.count .H_div + 1)
                    (hp0'' : la2.count .H_pk ≤ log0.count .H_pk + 1)
                    (hp1'' : lb2.count .H_pk ≤ log1.count .H_pk + 1)
                    (hf0'' : la2.count .H_FO ≤ log0.count .H_FO + 1)
                    (hf1'' : lb2.count .H_FO ≤ log1.count .H_FO + 1) :
                    ((f0' rPrime).runRandom la2).toOuterMeasure {y | y.1 = true} ≤
                      ((f1' rPrime).runRandom lb2).toOuterMeasure {y | y.1 = true} +
                      ((f1' rPrime).runRandom lb2).toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                      (qD : ℝ≥0∞) * ε_step ∧
                    ((f1' rPrime).runRandom lb2).toOuterMeasure {y | y.1 = true} ≤
                      ((f0' rPrime).runRandom la2).toOuterMeasure {y | y.1 = true} +
                      ((f1' rPrime).runRandom lb2).toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                      (qD : ℝ≥0∞) * ε_step := by
                  dsimp only [f0', f1']; split_ifs
                  · cases alg.checkNote ivkC dq.epk pt <;>
                      exact hih_out _ la2 lb2 h2 hd0'' hd1'' hp0'' hp1'' hf0'' hf1''
                  · exact hih_out .botStage1 la2 lb2 h2 hd0'' hd1'' hp0'' hp1'' hf0'' hf1''
                simp only [MultiOracleComp.runRandom, h1.agree ⟨.H_FO, (m, pkhD)⟩ hKfo]
                cases lb1.dlookup ⟨.H_FO, (m, pkhD)⟩ with
                | some r => exact hbranch r la1 lb1 h1 cd0' cd1' cp0' cp1' (by omega) (by omega)
                | none =>
                  have hs (r : T.FoRand) := hbranch r _ _ (h1.cons_both (r := r) hKfo)
                    (by rw [nonMsDivCount_cons_nondiv matSeed (by decide)]; exact cd0')
                    (by rw [count_cons_eq]; simpa using cd1')
                    (by rw [count_cons_eq]; simpa using cp0')
                    (by rw [count_cons_eq]; simpa using cp1')
                    (by rw [count_cons_eq]; simp; omega)
                    (by rw [count_cons_eq]; simp; omega)
                  simp_rw [PMF.toOuterMeasure_bind_apply]
                  have hlift (u v : T.FoRand → ℝ≥0∞)
                      (huv : ∀ r, u r ≤ v r + ((f1' r).runRandom (⟨⟨.H_FO, (m, pkhD)⟩, r⟩ :: lb1)).toOuterMeasure
                        {y | ∃ x ∈ K', x ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step) :
                      ∑' r, (uniform T.FoRand) r * u r ≤ ∑' r, (uniform T.FoRand) r * v r +
                        ∑' r, (uniform T.FoRand) r * ((f1' r).runRandom (⟨⟨.H_FO, (m, pkhD)⟩, r⟩ :: lb1)).toOuterMeasure
                          {y | ∃ x ∈ K', x ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step :=
                    (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (huv r) _).trans_eq
                      (by simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const])
                  exact ⟨hlift _ _ fun r => (hs r).1, hlift _ _ fun r => (hs r).2⟩
            by_cases hKpk : (⟨.H_pk, pkD⟩ : (xiphosOracleSpec T).Query) ∈ K'
            · have hone := runRandom_query_hit_key_eq_one (Q := cont1) (log1 := lb) (K := K') rfl rfl hKpk
              rw [hone]
              exact ⟨((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl),
                ((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl)⟩
            · dsimp only [cont0, cont1]
              rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T),
                MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]
              dsimp only
              rw [hrab.agree ⟨.H_pk, pkD⟩ hKpk]
              cases lb.dlookup ⟨.H_pk, pkD⟩ with
              | some pkhD =>
                exact hstep_fo pkhD la lb hrab (by omega) (by omega) cd0 cd1 cf0 cf1
              | none =>
                have hs (pkhD : T.PkHash) := hstep_fo pkhD _ _ (hrab.cons_both (r := pkhD) hKpk)
                  (by rw [count_cons_eq]; simp; omega) (by rw [count_cons_eq]; simp; omega)
                  (by rw [nonMsDivCount_cons_nondiv matSeed (by decide)]; exact cd0) (by rw [count_cons_eq]; simpa using cd1)
                  (by rw [count_cons_eq]; simpa using cf0) (by rw [count_cons_eq]; simpa using cf1)
                simp_rw [PMF.toOuterMeasure_bind_apply]
                have hlift (u v w : T.PkHash → ℝ≥0∞)
                    (huv : ∀ r, u r ≤ v r + w r + (qD : ℝ≥0∞) * ε_step) :
                    ∑' r, (uniform T.PkHash) r * u r ≤ ∑' r, (uniform T.PkHash) r * v r +
                      ∑' r, (uniform T.PkHash) r * w r + (qD : ℝ≥0∞) * ε_step :=
                  (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (huv r) _).trans_eq
                    (by simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const])
                exact ⟨hlift _ _ _ fun r => (hs r).1, hlift _ _ _ fun r => (hs r).2⟩
          cases hcn : alg.checkNote ivkC dq.epk pt with
          | none =>
            have hbind_n (pkD : T.Pk) :
                ∀ {dP : ∀ rPrime, Decidable (dq.ctX = alg.pkeEncrypt rPrime pkD m)},
                (MultiOracleComp.query (spec := xiphosOracleSpec T) .H_pk pkD fun pkhD =>
                  .query .H_FO (m, pkhD) fun rPrime =>
                  (@ite _ (dq.ctX = alg.pkeEncrypt rPrime pkD m) (dP rPrime)
                    (MultiOracleComp.pure U12Outcome.botStage2)
                    (MultiOracleComp.pure U12Outcome.botStage1)).bind
                    (fun out => compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k out))) =
                (.query .H_pk pkD fun pkhD =>
                  .query .H_FO (m, pkhD) fun rPrime =>
                  if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                    compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage2)
                  else compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage1)) := by
              intro dP; congr 1; funext pkhD; congr 1; funext rPrime
              by_cases hc : dq.ctX = alg.pkeEncrypt rPrime pkD m
              · simp only [hc, ↓reduceIte]; rfl
              · simp only [hc, ↓reduceIte]; rfl
            dsimp only [decapU12Game1Suffix, d]
            simp only [hcn]
            cases hf : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
            | some jh =>
              obtain ⟨j, hj⟩ := jh
              have hpub_div' : l.dlookup ⟨.H_div, (matSeed, alg.extractDiv pt)⟩ = some (rho j) := by
                rw [show alg.extractDiv pt = divs j from hj.symm]; exact hrl.pubDiv j
              rw [runRandom_query_some (spec := xiphosOracleSpec T) hpub_div']
              dsimp only [Bind.bind, MultiOracleComp.bind]
              rw [show (pubKeys j).2 = alg.derivePk s (rho j) from rfl, hbind_n (alg.derivePk s (rho j))]
              simpa only [hcn] using
                htail (rho j) l l1' hrl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            | none =>
              have hd_ne : ∀ j : Fin M, divs j ≠ alg.extractDiv pt :=
                fun j he => findPublishedDiv_none hf j (List.mem_finRange j) he
              have hnotK : (⟨.H_div, (matSeed, alg.extractDiv pt)⟩ : (xiphosOracleSpec T).Query) ∉ K' := by
                rintro (⟨j, e⟩ | ⟨_, e⟩ | ⟨_, ms', hm', e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩)
                · exact hd_ne j (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2.symm
                · cases e
                · exact hms_not' ((Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1 ▸ hm')
                · cases e
                · cases e
              dsimp only [Bind.bind, MultiOracleComp.bind]
              rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T),
                MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]
              dsimp only
              rw [hrl.agree ⟨.H_div, (matSeed, alg.extractDiv pt)⟩ hnotK]
              cases l1'.dlookup ⟨.H_div, (matSeed, alg.extractDiv pt)⟩ with
              | some rhoD =>
                dsimp only; rw [hbind_n (alg.derivePk s rhoD)]
                simpa only [hcn] using
                  htail rhoD l l1' hrl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              | none =>
                have hs (rhoD : T.Seed) := htail rhoD _ _ (hrl.cons_both (r := rhoD) hnotK)
                  (by have := nonMsDivCount_cons_le matSeed .H_div (matSeed, alg.extractDiv pt) rhoD l; simp at this; omega)
                  (by rw [count_cons_eq]; simp; omega)
                  (by rw [count_cons_eq]; simpa using clp.trans hp0')
                  (by rw [count_cons_eq]; simpa using hp1')
                  (by rw [count_cons_eq]; simpa using clf.trans hf0')
                  (by rw [count_cons_eq]; simpa using hf1')
                simp_rw [PMF.toOuterMeasure_bind_apply]
                have hlift (u v w : T.Seed → ℝ≥0∞)
                    (huv : ∀ r, u r ≤ v r + w r + (qD : ℝ≥0∞) * ε_step) :
                    ∑' r, (uniform T.Seed) r * u r ≤ ∑' r, (uniform T.Seed) r * v r +
                      ∑' r, (uniform T.Seed) r * w r + (qD : ℝ≥0∞) * ε_step :=
                  (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (huv r) _).trans_eq
                    (by simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const])
                exact ⟨hlift _ _ _ fun r => by rw [hbind_n (alg.derivePk s r)]; simpa only [hcn] using (hs r).1,
                  hlift _ _ _ fun r => by rw [hbind_n (alg.derivePk s r)]; simpa only [hcn] using (hs r).2⟩
          | some n =>
            have hbind_s (pkD : T.Pk) :
                ∀ {dP : ∀ rPrime, Decidable (dq.ctX = alg.pkeEncrypt rPrime pkD m)},
                (MultiOracleComp.query (spec := xiphosOracleSpec T) .H_pk pkD fun pkhD =>
                  .query .H_FO (m, pkhD) fun rPrime =>
                  (@ite _ (dq.ctX = alg.pkeEncrypt rPrime pkD m) (dP rPrime)
                    (MultiOracleComp.pure (U12Outcome.note n))
                    (MultiOracleComp.pure U12Outcome.botStage1)).bind
                    (fun out => compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k out))) =
                (.query .H_pk pkD fun pkhD =>
                  .query .H_FO (m, pkhD) fun rPrime =>
                  if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                    compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k (.note n))
                  else compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage1)) := by
              intro dP; congr 1; funext pkhD; congr 1; funext rPrime
              by_cases hc : dq.ctX = alg.pkeEncrypt rPrime pkD m
              · simp only [hc, ↓reduceIte]; rfl
              · simp only [hc, ↓reduceIte]; rfl
            dsimp only [decapU12Game1Suffix, d]
            simp only [hcn]
            cases hf : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
            | some jh =>
              obtain ⟨j, hj⟩ := jh
              have hpub_div' : l.dlookup ⟨.H_div, (matSeed, alg.extractDiv pt)⟩ = some (rho j) := by
                rw [show alg.extractDiv pt = divs j from hj.symm]; exact hrl.pubDiv j
              rw [runRandom_query_some (spec := xiphosOracleSpec T) hpub_div']
              dsimp only [Bind.bind, MultiOracleComp.bind]
              rw [show (pubKeys j).2 = alg.derivePk s (rho j) from rfl, hbind_s (alg.derivePk s (rho j))]
              simpa only [hcn] using
                htail (rho j) l l1' hrl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            | none =>
              have hd_ne : ∀ j : Fin M, divs j ≠ alg.extractDiv pt :=
                fun j he => findPublishedDiv_none hf j (List.mem_finRange j) he
              have hnotK : (⟨.H_div, (matSeed, alg.extractDiv pt)⟩ : (xiphosOracleSpec T).Query) ∉ K' := by
                rintro (⟨j, e⟩ | ⟨_, e⟩ | ⟨_, ms', hm', e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩)
                · exact hd_ne j (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2.symm
                · cases e
                · exact hms_not' ((Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1 ▸ hm')
                · cases e
                · cases e
              dsimp only [Bind.bind, MultiOracleComp.bind]
              rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T),
                MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]
              dsimp only
              rw [hrl.agree ⟨.H_div, (matSeed, alg.extractDiv pt)⟩ hnotK]
              cases l1'.dlookup ⟨.H_div, (matSeed, alg.extractDiv pt)⟩ with
              | some rhoD =>
                dsimp only; rw [hbind_s (alg.derivePk s rhoD)]
                simpa only [hcn] using
                  htail rhoD l l1' hrl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              | none =>
                have hs (rhoD : T.Seed) := htail rhoD _ _ (hrl.cons_both (r := rhoD) hnotK)
                  (by have := nonMsDivCount_cons_le matSeed .H_div (matSeed, alg.extractDiv pt) rhoD l; simp at this; omega)
                  (by rw [count_cons_eq]; simp; omega)
                  (by rw [count_cons_eq]; simpa using clp.trans hp0')
                  (by rw [count_cons_eq]; simpa using hp1')
                  (by rw [count_cons_eq]; simpa using clf.trans hf0')
                  (by rw [count_cons_eq]; simpa using hf1')
                simp_rw [PMF.toOuterMeasure_bind_apply]
                have hlift (u v w : T.Seed → ℝ≥0∞)
                    (huv : ∀ r, u r ≤ v r + w r + (qD : ℝ≥0∞) * ε_step) :
                    ∑' r, (uniform T.Seed) r * u r ≤ ∑' r, (uniform T.Seed) r * v r +
                      ∑' r, (uniform T.Seed) r * w r + (qD : ℝ≥0∞) * ε_step :=
                  (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (huv r) _).trans_eq
                    (by simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const])
                exact ⟨hlift _ _ _ fun r => by rw [hbind_s (alg.derivePk s r)]; simpa only [hcn] using (hs r).1,
                  hlift _ _ _ fun r => by rw [hbind_s (alg.derivePk s r)]; simpa only [hcn] using (hs r).2⟩
        rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]; dsimp only
        cases hfb : l0'.dlookup ⟨.H_fb, (z, cth)⟩ with
        | some dms =>
          have h := hdropFb l0' dr dp dms ds hr' hms_not hds_ne rfl rfl rfl
          simp only [hqD_succ, ← add_assoc]
          exact ⟨h.1.trans le_self_add, h.2.trans le_self_add⟩
        | none =>
          have hqb1 : (decapU12Game1Suffix alg s pubKeys matSeed ivkC dq m pt >>= fun out =>
                compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k out)).QueryBound
                (fun i => match i with
                  | .H_div => ccaGame1Budget qRO qD .H_div + 1
                  | .H_pk => ccaGame1Budget qRO qD .H_pk + 1
                  | .H_FO => ccaGame1Budget qRO qD .H_FO + 1
                  | j => ccaGame1Budget qRO qD j) :=
            ((decapU12Game1Suffix_queryBound alg s pubKeys matSeed ivkC dq m pt).bind fun out =>
              compileCcaGame1_queryBound alg s pubKeys matSeed ivkC challenge (h_k out)).mono
              fun j => by cases j <;> simp [ccaGame1Budget] <;> omega
          let B_dms : Set T.Seed :=
            {dms | dms = matSeed ∨ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ l0'.keys}
          have hBdms : (uniform T.Seed).toOuterMeasure B_dms ≤
              ((1 + bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed := by
            have hB_eq : B_dms = {dms | dms = matSeed} ∪
                {dms | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ l0'.keys} := by
              ext dms; by_cases h : dms = matSeed <;> simp [B_dms, h]
            rw [hB_eq]
            refine (pmf_toOuterMeasure_union_le _ _ _).trans ?_
            have h1 : (uniform T.Seed).toOuterMeasure {dms : T.Seed | dms = matSeed} =
                (1 : ℝ≥0∞) / Fintype.card T.Seed := by
              rw [show {dms : T.Seed | dms = matSeed} = {matSeed} by ext; simp, uniform_apply_set,
                Set.ncard_singleton, Nat.cast_one]
            have h2 : (uniform T.Seed).toOuterMeasure {dms | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ l0'.keys} ≤
                (bDiv : ℝ≥0∞) / Fintype.card T.Seed := by
              rw [uniform_apply_set]; gcongr; exact_mod_cast (ncard_nonMsDivSeeds_le matSeed l0').trans (by omega)
            exact (add_le_add h1.le h2).trans_eq (by simp only [Nat.cast_add, Nat.cast_one, ENNReal.add_div])
          let Q1 := (decapU12Game1Suffix alg s pubKeys matSeed ivkC dq m pt >>= fun out =>
            compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k out)).runRandom l1'
          have hQ1_avg := hdiv_avg_le Q1 fun y hy => by
            have hcnt := runRandom_log_count_le hqb1 hy .H_div
            simp only [ccaGame1Budget] at hcnt; omega
          have hsub_dms (dms : T.Seed) (hdms : dms ∉ B_dms) :
              ((MultiOracleComp.query .H_div (matSeed, alg.extractDiv pt) fun rhoD =>
                  let pkD := alg.derivePk s rhoD
                  .query .H_pk pkD fun pkhD => .query .H_FO (m, pkhD) fun rPrime =>
                  if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                    match alg.checkNote ivkC dq.epk pt with
                    | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage2)
                    | some n => compileCcaGame0 alg s matSeed z ivkC challenge (k (.note n))
                  else compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom
                (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0')).toOuterMeasure {y | y.1 = true} ≤
                Q1.toOuterMeasure {y | y.1 = true} +
                Q1.toOuterMeasure {y | ∃ x ∈ K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩}, x ∈ y.2.keys} +
                (qD : ℝ≥0∞) * ε_step ∧
              Q1.toOuterMeasure {y | y.1 = true} ≤
                ((MultiOracleComp.query .H_div (matSeed, alg.extractDiv pt) fun rhoD =>
                  let pkD := alg.derivePk s rhoD
                  .query .H_pk pkD fun pkhD => .query .H_FO (m, pkhD) fun rPrime =>
                  if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                    match alg.checkNote ivkC dq.epk pt with
                    | none => compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage2)
                    | some n => compileCcaGame0 alg s matSeed z ivkC challenge (k (.note n))
                  else compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom
                (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0')).toOuterMeasure {y | y.1 = true} +
                Q1.toOuterMeasure {y | ∃ x ∈ K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩}, x ∈ y.2.keys} +
                (qD : ℝ≥0∞) * ε_step := by
            have hne_ms : dms ≠ matSeed := fun h => hdms (Or.inl h)
            have hnot0 : ∀ d, ⟨.H_div, (dms, d)⟩ ∉ l0'.keys := fun d hm => hdms (Or.inr ⟨d, hm⟩)
            have h := hdropFb (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0') dr dp dms (dms :: ds)
              (hr'.cons_fb_fresh hnot0)
              (fun hm => (List.mem_cons.mp hm).elim (fun e => hne_ms e.symm) hms_not)
              (fun d' hd' => (List.mem_cons.mp hd').elim (fun e => e ▸ hne_ms) (hds_ne d'))
              (by rw [nonMsDivCount_cons_nondiv matSeed (by decide)]) (by rw [count_cons_eq]; simp) (by rw [count_cons_eq]; simp)
            have hKsub : Game01BadKeysFull alg s divs matSeed z (dms :: ds) dr dp ⊆
                K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩} := by
              rintro x (h | h | ⟨d, ms, hm, rfl⟩ | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr (Or.inl h))
              · rcases List.mem_cons.mp hm with rfl | hm'
                · exact Or.inr ⟨d, rfl⟩
                · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d, ms, hm', rfl⟩)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
            have hmono : Q1.toOuterMeasure
                  {y | ∃ x ∈ Game01BadKeysFull alg s divs matSeed z (dms :: ds) dr dp, x ∈ y.2.keys} ≤
                Q1.toOuterMeasure
                  {y | ∃ x ∈ K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩}, x ∈ y.2.keys} :=
              Q1.toOuterMeasure.mono fun _ ⟨x, hx, hm⟩ => ⟨x, hKsub hx, hm⟩
            exact ⟨h.1.trans (add_le_add (add_le_add le_rfl hmono) le_rfl),
              h.2.trans (add_le_add (add_le_add le_rfl hmono) le_rfl)⟩
          have hQ1_avg' :
              ∑' dms : T.Seed, (uniform T.Seed) dms *
                Q1.toOuterMeasure {y | ∃ x ∈ ({x : (xiphosOracleSpec T).Query | ∃ d, x = ⟨.H_div, (dms, d)⟩}), x ∈ y.2.keys} ≤
              (bDiv : ℝ≥0∞) / Fintype.card T.Seed := by
            have hset (dms : T.Seed) :
                {y : Bool × (xiphosOracleSpec T).Log |
                  ∃ x ∈ ({x : (xiphosOracleSpec T).Query | ∃ d, x = ⟨.H_div, (dms, d)⟩}), x ∈ y.2.keys} =
                {y : Bool × (xiphosOracleSpec T).Log | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys} := by
              ext y; constructor
              · rintro ⟨_, ⟨d, rfl⟩, hm⟩; exact ⟨d, hm⟩
              · rintro ⟨d, hm⟩; exact ⟨⟨.H_div, (dms, d)⟩, ⟨d, rfl⟩, hm⟩
            simp_rw [hset]; exact hQ1_avg
          have hres := hsplit_add _ Q1 _ B_dms (fun dms => {x | ∃ d, x = ⟨.H_div, (dms, d)⟩})
            hBdms hQ1_avg' (fun dms hd => (hsub_dms dms hd).1) (fun dms hd => (hsub_dms dms hd).2)
            rfl
          have hε : ((1 + bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
              (bDiv : ℝ≥0∞) / Fintype.card T.Seed ≤ ε_step := by
            dsimp only [ε_step, ε_d, ε_d_adv]
            calc _ = ((2 * bDiv + 1 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed := by
                  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]; ring
              _ ≤ ((2 * bDiv + 2 * bPk + 1 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed :=
                  ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
              _ ≤ _ := (le_add_right le_rfl).trans (le_add_right le_rfl)
          rw [hqD_succ]
          exact ⟨hres.1.trans (add_le_add le_rfl (add_le_add le_rfl hε)),
            hres.2.trans (add_le_add le_rfl (add_le_add le_rfl hε))⟩
      | none =>
        dsimp only
        let Q1 := (compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage1)).runRandom l1'
        have hqb1 : (compileCcaGame1 alg s pubKeys matSeed ivkC challenge (k .botStage1)).QueryBound
            (ccaGame1Budget qRO qD) :=
          compileCcaGame1_queryBound alg s pubKeys matSeed ivkC challenge (h_k .botStage1)
        have hQ1_div := hdiv_avg_le Q1 fun y hy => by
          have := runRandom_log_count_le hqb1 hy .H_div; simp [ccaGame1Budget] at this; omega
        have hQ1_pk := hpk_avg_le Q1 fun y hy => by
          have := runRandom_log_count_le hqb1 hy .H_pk; simp [ccaGame1Budget] at this; omega
        have hQ1_fo := hfo_avg_le Q1 fun y hy => by
          have := runRandom_log_count_le hqb1 hy .H_FO; simp [ccaGame1Budget] at this; omega
        let dummyTail (dms : T.Seed) : MultiOracleComp (xiphosOracleSpec T) Bool :=
          .query .H_div (dms, alg.zeroDiv) fun rhoD =>
          .query .H_pk (alg.derivePk s rhoD) fun pkhD =>
          .query .H_FO (m, pkhD) fun _ =>
          compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)
        have hfo_d (la : (xiphosOracleSpec T).Log) (ds' dr' : List T.Seed) (dp' : List T.PkHash)
            (pkhD : T.PkHash) (hpkh : pkhD ∈ dp')
            (hra : Game01Rel alg s divs rho matSeed z ds' dr' dp' la l1')
            (hms_not' : matSeed ∉ ds') (hds_ne' : ∀ dms' ∈ ds', dms' ≠ matSeed)
            (cda : nonMsDivCount matSeed la ≤ nonMsDivCount matSeed log0 + 1)
            (cpa : la.count .H_pk ≤ log0.count .H_pk + 1)
            (cfa : la.count .H_FO ≤ log0.count .H_FO) :
            let K' := Game01BadKeysFull alg s divs matSeed z ds' dr' dp'
            let p0' := (MultiOracleComp.query .H_FO (m, pkhD) fun _ =>
              compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom la
            p0'.toOuterMeasure {y | y.1 = true} ≤
              Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                (qD : ℝ≥0∞) * ε_step ∧
            Q1.toOuterMeasure {y | y.1 = true} ≤
              p0'.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                (qD : ℝ≥0∞) * ε_step := by
          intro K' p0'
          dsimp only [p0']; rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]; dsimp only
          cases la.dlookup ⟨.H_FO, (m, pkhD)⟩ with
          | some _ =>
            exact ih .botStage1 hms_not' hds_ne' hra (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          | none =>
            have hs (r : T.FoRand) :=
              ih .botStage1 hms_not' hds_ne' (hra.cons_dummyFo hpkh (m := m) r)
                (by rw [nonMsDivCount_cons_nondiv matSeed (by decide)]; omega) (by omega)
                (by rw [count_cons_eq]; simp; omega) (by omega)
                (by rw [count_cons_eq]; simp; omega) (by omega)
            rw [PMF.toOuterMeasure_bind_apply]
            constructor
            · exact (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hs r).1 _).trans_eq (by
                simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]; dsimp only [ε_step]; ring)
            · rw [← pmf_tsum_mul_const (uniform T.FoRand) (Q1.toOuterMeasure {y | y.1 = true})]
              exact (ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hs r).2 _).trans_eq (by
                simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]; dsimp only [ε_step]; ring)
        have hpk_d (la : (xiphosOracleSpec T).Log) (ds' dr' : List T.Seed) (dp' : List T.PkHash)
            (rhoD : T.Seed) (hrho : rhoD ∈ dr')
            (hra : Game01Rel alg s divs rho matSeed z ds' dr' dp' la l1')
            (hms_not' : matSeed ∉ ds') (hds_ne' : ∀ dms' ∈ ds', dms' ≠ matSeed)
            (cda : nonMsDivCount matSeed la ≤ nonMsDivCount matSeed log0 + 1)
            (cpa : la.count .H_pk ≤ log0.count .H_pk)
            (cfa : la.count .H_FO ≤ log0.count .H_FO) :
            let K' := Game01BadKeysFull alg s divs matSeed z ds' dr' dp'
            let p0' := (MultiOracleComp.query .H_pk (alg.derivePk s rhoD) fun pkhD =>
              .query .H_FO (m, pkhD) fun _ =>
              compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom la
            p0'.toOuterMeasure {y | y.1 = true} ≤
              Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                ((qD : ℝ≥0∞) * ε_step + ((bFo : ℝ≥0∞) / Fintype.card T.PkHash)) ∧
            Q1.toOuterMeasure {y | y.1 = true} ≤
              p0'.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                ((qD : ℝ≥0∞) * ε_step + ((bFo : ℝ≥0∞) / Fintype.card T.PkHash)) := by
          intro K' p0'
          dsimp only [p0']; rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]; dsimp only
          cases hlook : la.dlookup ⟨.H_pk, alg.derivePk s rhoD⟩ with
          | some pkhD =>
            have h := hfo_d la ds' dr' dp' pkhD (hra.dummyRhoPkh rhoD hrho pkhD hlook)
              hra hms_not' hds_ne' cda (by omega) cfa
            exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
              h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
          | none =>
            have hs (pkhD : T.PkHash) := hfo_d (⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ :: la)
              ds' dr' (pkhD :: dp') pkhD List.mem_cons_self (hra.cons_dummyPk hrho) hms_not' hds_ne'
              (by rw [nonMsDivCount_cons_nondiv matSeed (by decide)]; omega) (by rw [count_cons_eq]; simp; omega)
              (by rw [count_cons_eq]; simp; omega)
            have hKsub (pkhD : T.PkHash) :
                Game01BadKeysFull alg s divs matSeed z ds' dr' (pkhD :: dp') ⊆
                K' ∪ {x | ∃ m', x = ⟨.H_FO, (m', pkhD)⟩} := by
              rintro x (h | h | h | h | ⟨m', p', hp', rfl⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr (Or.inl h))
              · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · rcases List.mem_cons.mp hp' with rfl | hp''
                · exact Or.inr ⟨m', rfl⟩
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨m', p', hp'', rfl⟩))))
            have hunion (pkhD : T.PkHash) :
                Q1.toOuterMeasure {y | ∃ x ∈ Game01BadKeysFull alg s divs matSeed z ds' dr' (pkhD :: dp'), x ∈ y.2.keys} ≤
                Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                Q1.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys} :=
              (Q1.toOuterMeasure.mono fun (y : Bool × (xiphosOracleSpec T).Log) (hy : ∃ x ∈ _, x ∈ y.2.keys) =>
                let ⟨x, hx, hm⟩ := hy
                (hKsub pkhD hx).elim (fun h => Or.inl ⟨x, h, hm⟩) (fun ⟨m', e⟩ => Or.inr ⟨m', e ▸ hm⟩)).trans
                (pmf_toOuterMeasure_union_le ..)
            rw [PMF.toOuterMeasure_bind_apply]
            constructor
            · calc _ ≤ ∑' pkhD, (uniform T.PkHash) pkhD *
                      (Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       Q1.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step) :=
                    ENNReal.tsum_le_tsum fun pkhD => mul_le_mul_right ((hs pkhD).1.trans (by
                      have := hunion pkhD
                      calc _ ≤ Q1.toOuterMeasure {y | y.1 = true} +
                            (Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                             Q1.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys}) +
                            (qD : ℝ≥0∞) * ε_step := add_le_add (add_le_add le_rfl this) le_rfl
                        _ = _ := by ring)) _
                _ = Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                      ((qD : ℝ≥0∞) * ε_step + ∑' pkhD, (uniform T.PkHash) pkhD *
                        Q1.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys}) := by
                    simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]; ring
                _ ≤ _ := by gcongr
            · calc Q1.toOuterMeasure {y | y.1 = true}
                  = ∑' pkhD, (uniform T.PkHash) pkhD * Q1.toOuterMeasure {y | y.1 = true} :=
                    (pmf_tsum_mul_const _ _).symm
                _ ≤ ∑' pkhD, (uniform T.PkHash) pkhD *
                      (((MultiOracleComp.query .H_FO (m, pkhD) fun _ =>
                          compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom
                          (⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ :: la)).toOuterMeasure {y | y.1 = true} +
                       Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       Q1.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys} + (qD : ℝ≥0∞) * ε_step) :=
                    ENNReal.tsum_le_tsum fun pkhD => mul_le_mul_right ((hs pkhD).2.trans (by
                      have := hunion pkhD
                      calc _ ≤ _ + (Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                             Q1.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys}) +
                            (qD : ℝ≥0∞) * ε_step := add_le_add (add_le_add le_rfl this) le_rfl
                        _ = _ := by ring)) _
                _ = (∑' pkhD, (uniform T.PkHash) pkhD *
                      ((MultiOracleComp.query .H_FO (m, pkhD) fun _ =>
                          compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom
                          (⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ :: la)).toOuterMeasure {y | y.1 = true}) +
                      Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                      ((qD : ℝ≥0∞) * ε_step + ∑' pkhD, (uniform T.PkHash) pkhD *
                        Q1.toOuterMeasure {y | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ y.2.keys}) := by
                    simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]; ring
                _ ≤ _ := by gcongr
        have hdiv_d (la : (xiphosOracleSpec T).Log) (ds' dr' : List T.Seed) (dp' : List T.PkHash)
            (dms : T.Seed) (hdms : dms ∈ ds')
            (hra : Game01Rel alg s divs rho matSeed z ds' dr' dp' la l1')
            (hms_not' : matSeed ∉ ds') (hds_ne' : ∀ dms' ∈ ds', dms' ≠ matSeed)
            (cda : nonMsDivCount matSeed la ≤ nonMsDivCount matSeed log0)
            (cpa : la.count .H_pk ≤ log0.count .H_pk)
            (cfa : la.count .H_FO ≤ log0.count .H_FO) :
            let K' := Game01BadKeysFull alg s divs matSeed z ds' dr' dp'
            let p0' := (dummyTail dms).runRandom la
            let ε_pk_fo : ℝ≥0∞ :=
              ((2 * bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + (bFo : ℝ≥0∞) / Fintype.card T.PkHash
            p0'.toOuterMeasure {y | y.1 = true} ≤
              Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                ((qD : ℝ≥0∞) * ε_step + ε_pk_fo) ∧
            Q1.toOuterMeasure {y | y.1 = true} ≤
              p0'.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                ((qD : ℝ≥0∞) * ε_step + ε_pk_fo) := by
          intro K' p0' ε_pk_fo
          dsimp only [p0', dummyTail]; rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]; dsimp only
          cases hlook : la.dlookup ⟨.H_div, (dms, alg.zeroDiv)⟩ with
          | some rhoD =>
            have h := hpk_d la ds' dr' dp' rhoD (hra.dummyDivRho dms hdms rhoD hlook)
              hra hms_not' hds_ne' (by omega) cpa cfa
            have hle : (bFo : ℝ≥0∞) / Fintype.card T.PkHash ≤ ε_pk_fo := le_add_self
            exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
          | none =>
            let B_rho : Set T.Seed := {rhoD | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ la.keys}
            have hBrho : (uniform T.Seed).toOuterMeasure B_rho ≤
                (bPk : ℝ≥0∞) / Fintype.card T.Seed := by
              rw [uniform_apply_set]; gcongr; exact_mod_cast (ncard_pkSeeds_le alg s la).trans (by omega)
            have hs (rhoD : T.Seed) (hr : rhoD ∉ B_rho) :=
              hpk_d (⟨⟨.H_div, (dms, alg.zeroDiv)⟩, rhoD⟩ :: la) ds' (rhoD :: dr') dp' rhoD
                List.mem_cons_self (hra.cons_dummyDiv hdms (hds_ne' dms hdms) hr) hms_not' hds_ne'
                (by have := nonMsDivCount_cons_le matSeed .H_div (dms, alg.zeroDiv) rhoD la; simp at this; omega)
                (by rw [count_cons_eq]; simp; omega)
                (by rw [count_cons_eq]; simp; omega)
            have hKsub (rhoD : T.Seed) :
                Game01BadKeysFull alg s divs matSeed z ds' (rhoD :: dr') dp' ⊆
                K' ∪ {x | x = ⟨.H_pk, alg.derivePk s rhoD⟩} := by
              rintro x (h | h | h | ⟨r, hr, rfl⟩ | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr (Or.inl h))
              · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
              · rcases List.mem_cons.mp hr with rfl | hr'
                · exact Or.inr rfl
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr', rfl⟩))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
            have hunion (rhoD : T.Seed) :
                Q1.toOuterMeasure {y | ∃ x ∈ Game01BadKeysFull alg s divs matSeed z ds' (rhoD :: dr') dp', x ∈ y.2.keys} ≤
                Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                Q1.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys} :=
              (Q1.toOuterMeasure.mono fun (y : Bool × (xiphosOracleSpec T).Log) (hy : ∃ x ∈ _, x ∈ y.2.keys) =>
                let ⟨x, hx, hm⟩ := hy
                (hKsub rhoD hx).elim (fun h => Or.inl ⟨x, h, hm⟩) (fun e => Or.inr (e ▸ hm))).trans
                (pmf_toOuterMeasure_union_le ..)
            have hsum_eq : (bPk : ℝ≥0∞) / Fintype.card T.Seed + (bPk : ℝ≥0∞) / Fintype.card T.Seed +
                (bFo : ℝ≥0∞) / Fintype.card T.PkHash = ε_pk_fo := by
              dsimp only [ε_pk_fo]; simp only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]; ring
            rw [PMF.toOuterMeasure_bind_apply]
            constructor
            · calc _ ≤ ∑' rhoD, (B_rho.indicator (uniform T.Seed) rhoD + (uniform T.Seed) rhoD *
                      (Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       Q1.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys} +
                       ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash))) :=
                    ENNReal.tsum_le_tsum fun rhoD => by
                      by_cases hr : rhoD ∈ B_rho
                      · rw [Set.indicator_of_mem hr]
                        exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _))
                      · rw [Set.indicator_of_notMem hr, zero_add]
                        exact mul_le_mul_right ((hs rhoD hr).1.trans (by
                          have := hunion rhoD
                          calc _ ≤ Q1.toOuterMeasure {y | y.1 = true} +
                                (Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                                 Q1.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys}) +
                                ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash) :=
                                add_le_add (add_le_add le_rfl this) le_rfl
                            _ = _ := by ring)) _
                _ = (uniform T.Seed).toOuterMeasure B_rho +
                      (Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       (∑' rhoD, (uniform T.Seed) rhoD * Q1.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys}) +
                       ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash)) := by
                    rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]; congr 1
                    simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
                _ ≤ _ := by rw [← hsum_eq]; calc _ ≤ (bPk : ℝ≥0∞) / Fintype.card T.Seed +
                      (Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       (bPk : ℝ≥0∞) / Fintype.card T.Seed +
                       ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash)) := by gcongr
                    _ = _ := by ring
            · calc Q1.toOuterMeasure {y | y.1 = true}
                  = ∑' rhoD, (uniform T.Seed) rhoD * Q1.toOuterMeasure {y | y.1 = true} :=
                    (pmf_tsum_mul_const _ _).symm
                _ ≤ ∑' rhoD, (B_rho.indicator (uniform T.Seed) rhoD + (uniform T.Seed) rhoD *
                      (((MultiOracleComp.query .H_pk (alg.derivePk s rhoD) fun pkhD =>
                          .query .H_FO (m, pkhD) fun _ =>
                          compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom
                          (⟨⟨.H_div, (dms, alg.zeroDiv)⟩, rhoD⟩ :: la)).toOuterMeasure {y | y.1 = true} +
                       Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       Q1.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys} +
                       ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash))) :=
                    ENNReal.tsum_le_tsum fun rhoD => by
                      by_cases hr : rhoD ∈ B_rho
                      · rw [Set.indicator_of_mem hr]
                        exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _))
                      · rw [Set.indicator_of_notMem hr, zero_add]
                        exact mul_le_mul_right ((hs rhoD hr).2.trans (by
                          have := hunion rhoD
                          calc _ ≤ _ + (Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                                 Q1.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys}) +
                                ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash) :=
                                add_le_add (add_le_add le_rfl this) le_rfl
                            _ = _ := by ring)) _
                _ = (uniform T.Seed).toOuterMeasure B_rho +
                      ((∑' rhoD, (uniform T.Seed) rhoD *
                          ((MultiOracleComp.query .H_pk (alg.derivePk s rhoD) fun pkhD =>
                            .query .H_FO (m, pkhD) fun _ =>
                            compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom
                            (⟨⟨.H_div, (dms, alg.zeroDiv)⟩, rhoD⟩ :: la)).toOuterMeasure {y | y.1 = true}) +
                       Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       (∑' rhoD, (uniform T.Seed) rhoD * Q1.toOuterMeasure {y | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ y.2.keys}) +
                       ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash)) := by
                    rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]; congr 1
                    simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
                _ ≤ _ := by rw [← hsum_eq]; calc _ ≤ (bPk : ℝ≥0∞) / Fintype.card T.Seed +
                      ((∑' rhoD, (uniform T.Seed) rhoD *
                          ((MultiOracleComp.query .H_pk (alg.derivePk s rhoD) fun pkhD =>
                            .query .H_FO (m, pkhD) fun _ =>
                            compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)).runRandom
                            (⟨⟨.H_div, (dms, alg.zeroDiv)⟩, rhoD⟩ :: la)).toOuterMeasure {y | y.1 = true}) +
                       Q1.toOuterMeasure {y | ∃ x ∈ K', x ∈ y.2.keys} +
                       (bPk : ℝ≥0∞) / Fintype.card T.Seed +
                       ((qD : ℝ≥0∞) * ε_step + (bFo : ℝ≥0∞) / Fintype.card T.PkHash)) := by gcongr
                    _ = _ := by ring
        change ((MultiOracleComp.query .H_fb (z, cth) dummyTail).runRandom l0').toOuterMeasure _ ≤ _ ∧ _
        rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]; dsimp only
        have hε_le : ((1 + 2 * bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
            (((2 * bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + (bFo : ℝ≥0∞) / Fintype.card T.PkHash) ≤
            ε_step := by
          dsimp only [ε_step, ε_d, ε_d_adv]
          calc _ = ((2 * bDiv + 2 * bPk + 1 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                (bFo : ℝ≥0∞) / Fintype.card T.PkHash := by
                simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ENNReal.add_div]; ring
            _ ≤ (((2 * bDiv + 2 * bPk + 1 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                ((2 * bFo : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash) +
                (((bDiv + bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                 (bFo : ℝ≥0∞) / Fintype.card T.PkHash) := by
                refine (add_le_add_right (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega : bFo ≤ 2 * bFo)) _) _).trans ?_
                exact le_add_right le_rfl
        cases hfb : l0'.dlookup ⟨.H_fb, (z, cth)⟩ with
        | some dms =>
          have h := hdiv_d l0' ds dr dp dms (hr'.fbDummy cth dms hfb) hr' hms_not hds_ne
            (by omega) (by omega) (by omega)
          rw [hqD_succ]
          have hle : ((2 * bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
              (bFo : ℝ≥0∞) / Fintype.card T.PkHash ≤ ε_step :=
            le_trans le_add_self hε_le
          exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
        | none =>
          let B_dms : Set T.Seed := {dms | dms = matSeed ∨ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ l0'.keys}
          have hBdms : (uniform T.Seed).toOuterMeasure B_dms ≤
              ((1 + bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed := by
            have hB_eq : B_dms = {dms | dms = matSeed} ∪
                {dms | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ l0'.keys} := by
              ext dms; by_cases h : dms = matSeed <;> simp [B_dms, h]
            rw [hB_eq]
            refine (pmf_toOuterMeasure_union_le _ _ _).trans ?_
            have h1 : (uniform T.Seed).toOuterMeasure {dms : T.Seed | dms = matSeed} =
                (1 : ℝ≥0∞) / Fintype.card T.Seed := by
              rw [show {dms : T.Seed | dms = matSeed} = {matSeed} by ext; simp, uniform_apply_set,
                Set.ncard_singleton, Nat.cast_one]
            have h2 : (uniform T.Seed).toOuterMeasure {dms | dms ≠ matSeed ∧ ∃ d, ⟨.H_div, (dms, d)⟩ ∈ l0'.keys} ≤
                (bDiv : ℝ≥0∞) / Fintype.card T.Seed := by
              rw [uniform_apply_set]; gcongr; exact_mod_cast (ncard_nonMsDivSeeds_le matSeed l0').trans (by omega)
            exact (add_le_add h1.le h2).trans_eq (by simp only [Nat.cast_add, Nat.cast_one, ENNReal.add_div])
          have hsub_dms (dms : T.Seed) (hdms : dms ∉ B_dms) :
              (dummyTail dms |>.runRandom (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0')).toOuterMeasure {y | y.1 = true} ≤
                Q1.toOuterMeasure {y | y.1 = true} +
                Q1.toOuterMeasure {y | ∃ x ∈ K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩}, x ∈ y.2.keys} +
                ((qD : ℝ≥0∞) * ε_step + (((2 * bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + (bFo : ℝ≥0∞) / Fintype.card T.PkHash)) ∧
              Q1.toOuterMeasure {y | y.1 = true} ≤
                (dummyTail dms |>.runRandom (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0')).toOuterMeasure {y | y.1 = true} +
                Q1.toOuterMeasure {y | ∃ x ∈ K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩}, x ∈ y.2.keys} +
                ((qD : ℝ≥0∞) * ε_step + (((2 * bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + (bFo : ℝ≥0∞) / Fintype.card T.PkHash)) := by
            have hne_ms : dms ≠ matSeed := fun h => hdms (Or.inl h)
            have hnot0 : ∀ d, ⟨.H_div, (dms, d)⟩ ∉ l0'.keys := fun d hm => hdms (Or.inr ⟨d, hm⟩)
            have h := hdiv_d (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0') (dms :: ds) dr dp dms
              List.mem_cons_self (hr'.cons_fb_fresh hnot0)
              (fun hm => (List.mem_cons.mp hm).elim (fun e => hne_ms e.symm) hms_not)
              (fun d' hd' => (List.mem_cons.mp hd').elim (fun e => e ▸ hne_ms) (hds_ne d'))
              (by rw [nonMsDivCount_cons_nondiv matSeed (by decide)]; omega) (by rw [count_cons_eq]; simp; omega)
              (by rw [count_cons_eq]; simp; omega)
            have hKsub : Game01BadKeysFull alg s divs matSeed z (dms :: ds) dr dp ⊆
                K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩} := by
              rintro x (h | h | ⟨d, ms, hm, rfl⟩ | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr (Or.inl h))
              · rcases List.mem_cons.mp hm with rfl | hm'
                · exact Or.inr ⟨d, rfl⟩
                · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d, ms, hm', rfl⟩)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
            have hmono : Q1.toOuterMeasure
                  {y | ∃ x ∈ Game01BadKeysFull alg s divs matSeed z (dms :: ds) dr dp, x ∈ y.2.keys} ≤
                Q1.toOuterMeasure
                  {y | ∃ x ∈ K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩}, x ∈ y.2.keys} :=
              Q1.toOuterMeasure.mono fun _ ⟨x, hx, hm⟩ => ⟨x, hKsub hx, hm⟩
            exact ⟨h.1.trans (add_le_add (add_le_add le_rfl hmono) le_rfl),
              h.2.trans (add_le_add (add_le_add le_rfl hmono) le_rfl)⟩
          let ε_pk_fo : ℝ≥0∞ := ((2 * bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + (bFo : ℝ≥0∞) / Fintype.card T.PkHash
          have hset_div (dms : T.Seed) :
              Q1.toOuterMeasure {y | ∃ x ∈ K ∪ {x | ∃ d, x = ⟨.H_div, (dms, d)⟩}, x ∈ y.2.keys} ≤
              Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
              Q1.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys} := by
            refine (Q1.toOuterMeasure.mono fun y hy => ?_).trans (pmf_toOuterMeasure_union_le ..)
            rcases hy with ⟨x, hx | ⟨d, rfl⟩, hm⟩
            · exact Or.inl ⟨x, hx, hm⟩
            · exact Or.inr ⟨d, hm⟩
          have hunion_d (dms : T.Seed) := hset_div dms
          have hsum_err : ((1 + bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
              (bDiv : ℝ≥0∞) / Fintype.card T.Seed + ε_pk_fo =
              ((1 + 2 * bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + ε_pk_fo := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]; ring
          rw [hqD_succ, PMF.toOuterMeasure_bind_apply]
          constructor
          · calc _ ≤ ∑' dms, (B_dms.indicator (uniform T.Seed) dms + (uniform T.Seed) dms *
                    (Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                     Q1.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys} +
                     ((qD : ℝ≥0∞) * ε_step + ε_pk_fo))) :=
                  ENNReal.tsum_le_tsum fun dms => by
                    by_cases hd : dms ∈ B_dms
                    · rw [Set.indicator_of_mem hd]
                      exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _))
                    · rw [Set.indicator_of_notMem hd, zero_add]
                      exact mul_le_mul_right ((hsub_dms dms hd).1.trans (by
                        have := hunion_d dms
                        calc _ ≤ Q1.toOuterMeasure {y | y.1 = true} +
                              (Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                               Q1.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys}) +
                              ((qD : ℝ≥0∞) * ε_step + ε_pk_fo) := add_le_add (add_le_add le_rfl this) le_rfl
                          _ = _ := by ring)) _
              _ = (uniform T.Seed).toOuterMeasure B_dms +
                    (Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                     (∑' dms, (uniform T.Seed) dms * Q1.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys}) +
                     ((qD : ℝ≥0∞) * ε_step + ε_pk_fo)) := by
                  rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]; congr 1
                  simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
              _ ≤ ((1 + bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                    (Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                     (bDiv : ℝ≥0∞) / Fintype.card T.Seed + ((qD : ℝ≥0∞) * ε_step + ε_pk_fo)) := by gcongr
              _ = Q1.toOuterMeasure {y | y.1 = true} + Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                    ((qD : ℝ≥0∞) * ε_step + (((1 + 2 * bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + ε_pk_fo)) := by
                  rw [← hsum_err]; ring
              _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl hε_le)
          · calc Q1.toOuterMeasure {y | y.1 = true}
                = ∑' dms, (uniform T.Seed) dms * Q1.toOuterMeasure {y | y.1 = true} :=
                  (pmf_tsum_mul_const _ _).symm
              _ ≤ ∑' dms, (B_dms.indicator (uniform T.Seed) dms + (uniform T.Seed) dms *
                    (((dummyTail dms).runRandom (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0')).toOuterMeasure {y | y.1 = true} +
                     Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                     Q1.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys} +
                     ((qD : ℝ≥0∞) * ε_step + ε_pk_fo))) :=
                  ENNReal.tsum_le_tsum fun dms => by
                    by_cases hd : dms ∈ B_dms
                    · rw [Set.indicator_of_mem hd]
                      exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _))
                    · rw [Set.indicator_of_notMem hd, zero_add]
                      exact mul_le_mul_right ((hsub_dms dms hd).2.trans (by
                        have := hunion_d dms
                        calc _ ≤ _ + (Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                               Q1.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys}) +
                              ((qD : ℝ≥0∞) * ε_step + ε_pk_fo) := add_le_add (add_le_add le_rfl this) le_rfl
                          _ = _ := by ring)) _
              _ = (uniform T.Seed).toOuterMeasure B_dms +
                    ((∑' dms, (uniform T.Seed) dms *
                        ((dummyTail dms).runRandom (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0')).toOuterMeasure {y | y.1 = true}) +
                     Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                     (∑' dms, (uniform T.Seed) dms * Q1.toOuterMeasure {y | ∃ d, ⟨.H_div, (dms, d)⟩ ∈ y.2.keys}) +
                     ((qD : ℝ≥0∞) * ε_step + ε_pk_fo)) := by
                  rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]; congr 1
                  simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
              _ ≤ ((1 + bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                    ((∑' dms, (uniform T.Seed) dms *
                        ((dummyTail dms).runRandom (⟨⟨.H_fb, (z, cth)⟩, dms⟩ :: l0')).toOuterMeasure {y | y.1 = true}) +
                     Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                     (bDiv : ℝ≥0∞) / Fintype.card T.Seed + ((qD : ℝ≥0∞) * ε_step + ε_pk_fo)) := by gcongr
              _ = _ + Q1.toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} +
                    ((qD : ℝ≥0∞) * ε_step + (((1 + 2 * bDiv : ℕ) : ℝ≥0∞) / Fintype.card T.Seed + ε_pk_fo)) := by
                  rw [← hsum_err]; ring
              _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl hε_le)

/-- Logs with identical `dlookup` maps induce identical key-event probabilities under `runRandom`. -/
private theorem runRandom_keys_congr {T : XiphosTypes} {α : Type}
    (c : MultiOracleComp (xiphosOracleSpec T) α)
    {l₁ l₂ : (xiphosOracleSpec T).Log}
    (hlk : ∀ x, l₁.dlookup x = l₂.dlookup x)
    (S : Set (xiphosOracleSpec T).Query) :
    (c.runRandom l₁).toOuterMeasure {y | ∃ x ∈ S, x ∈ y.2.keys} =
      (c.runRandom l₂).toOuterMeasure {y | ∃ x ∈ S, x ∈ y.2.keys} := by
  induction c generalizing l₁ l₂ with
  | pure a =>
    simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    have hiff : (∃ x ∈ S, x ∈ l₁.keys) ↔ (∃ x ∈ S, x ∈ l₂.keys) :=
      exists_congr fun x => and_congr_right fun _ => by
        have hmem_iff (l : (xiphosOracleSpec T).Log) : x ∈ l.keys ↔ (l.dlookup x).isSome := by
          cases h : l.dlookup x with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
            exact List.dlookup_eq_none.mp h
          | some v =>
            simp only [Option.isSome_some, iff_true]
            exact List.mem_keys_of_mem (List.of_mem_dlookup h)
        rw [hmem_iff l₁, hmem_iff l₂, hlk x]
    by_cases h : ∃ x ∈ S, x ∈ l₁.keys
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  | query i t k ih =>
    simp only [MultiOracleComp.runRandom, hlk ⟨i, t⟩]
    cases l₂.dlookup ⟨i, t⟩ with
    | some r => exact ih r hlk
    | none =>
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun r => congrArg _ (ih r fun x => ?_)
      by_cases hx : x = ⟨i, t⟩
      · subst hx; simp [List.dlookup_cons_eq]
      · rw [dlookup_cons_ne' hx, dlookup_cons_ne' hx, hlk x]

/-- Prepend `ms`-keyed `H_div` entries from a hidden unpublished-diversifier map `uLog` onto `log`. -/
private def unpubOverlay {T : XiphosTypes} (ms : T.Seed) (uLog : List (T.Div × T.Seed)) :
    (xiphosOracleSpec T).Log :=
  uLog.map fun p => ⟨⟨.H_div, (ms, p.1)⟩, p.2⟩

private theorem unpubOverlay_dlookup_ne_ms {T : XiphosTypes} {ms : T.Seed}
    {uLog : List (T.Div × T.Seed)} {x : (xiphosOracleSpec T).Query}
    (hx : ∀ d, x ≠ ⟨.H_div, (ms, d)⟩) :
    (unpubOverlay ms uLog).dlookup x = none := by
  rw [List.dlookup_eq_none]; intro hm
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
  exact hx p.1 hxe.symm

private theorem unpubOverlay_dlookup_div {T : XiphosTypes} (ms : T.Seed)
    (uLog : List (T.Div × T.Seed)) (d : T.Div) :
    (unpubOverlay ms uLog).dlookup ⟨.H_div, (ms, d)⟩ = uLog.lookup d := by
  induction uLog with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨d', r'⟩ := p
    by_cases h : d = d'
    · subst h; simp [unpubOverlay, List.dlookup_cons_eq, List.lookup]
    · have hne : (⟨.H_div, (ms, d)⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (ms, d')⟩ :=
        fun e => h (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2
      rw [unpubOverlay, List.map_cons, dlookup_cons_ne' (spec := xiphosOracleSpec T) hne,
        List.lookup_cons, beq_false_of_ne h]
      exact ih

/-- **Exact adaptive `H_div(ms, divs j)` hit bound for `compileCcaGame1`.**
Because `decapU12Game1Suffix` only ever queries `H_div(ms, d)` on unpublished diversifiers
`d ≠ divs j`, the probability over uniform `ms` that `compileCcaGame1` ever adds a published entry
`⟨.H_div, (ms, divs j)⟩` to its log is at most `qRO .H_div / |Seed|`. -/
private theorem compileCcaGame1_pubDiv_hit_le {T : XiphosTypes} {M : ℕ}
    (alg : XiphosAlg T) (s : T.SecretVec) (divs : Fin M → T.Div)
    (pubKeys : Fin M → T.Div × T.Pk) (hdiv : ∀ j, (pubKeys j).1 = divs j)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (S : Finset T.Seed)
    (uLog : List (T.Div × T.Seed))
    (hu_unpub : ∀ j, ∀ r, (divs j, r) ∉ uLog)
    (log : (xiphosOracleSpec T).Log)
    (hlog : ∀ ms ∉ S, ∀ d, ⟨.H_div, (ms, d)⟩ ∉ log.keys) :
    ∑' ms : T.Seed,
      (if ms ∈ S then 0 else
        (uniform T.Seed) ms *
          ((compileCcaGame1 alg s pubKeys ms ivkC challenge A).runRandom
            (unpubOverlay ms uLog ++ log)).toOuterMeasure
            {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) ≤
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
  have hpush (ms : T.Seed) (u : List (T.Div × T.Seed)) (l : (xiphosOracleSpec T).Log)
      (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
      (r : (xiphosOracleSpec T).range i)
      (hnot : ∀ d, (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (ms, d)⟩)
      (c : MultiOracleComp (xiphosOracleSpec T) Bool) :
      (c.runRandom (⟨⟨i, t⟩, r⟩ :: (unpubOverlay ms u ++ l))).toOuterMeasure
        {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys} =
      (c.runRandom (unpubOverlay ms u ++ (⟨⟨i, t⟩, r⟩ :: l))).toOuterMeasure
        {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys} := by
    have hset : {y : Bool × (xiphosOracleSpec T).Log | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys} =
        {y | ∃ x ∈ {x : (xiphosOracleSpec T).Query | ∃ j : Fin M, x = ⟨.H_div, (ms, divs j)⟩}, x ∈ y.2.keys} := by
      ext; exact ⟨fun ⟨j, hm⟩ => ⟨_, ⟨j, rfl⟩, hm⟩, fun ⟨_, ⟨j, rfl⟩, hm⟩ => ⟨j, hm⟩⟩
    rw [hset]
    refine runRandom_keys_congr c (fun x => ?_) _
    by_cases hx : x = ⟨i, t⟩
    · subst hx
      rw [List.dlookup_cons_eq, dlookup_append_eq (spec := xiphosOracleSpec T),
        unpubOverlay_dlookup_ne_ms hnot, List.dlookup_cons_eq]
    · rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) hx,
        dlookup_append_eq (spec := xiphosOracleSpec T),
        dlookup_append_eq (spec := xiphosOracleSpec T),
        dlookup_cons_ne' (spec := xiphosOracleSpec T) hx]
  induction hq generalizing S uLog log with
  | pure a qRO qD =>
    refine (ENNReal.tsum_le_tsum (g := fun _ => (0 : ℝ≥0∞)) fun ms => ?_).trans (by simp)
    by_cases hS : ms ∈ S
    · simp [hS]
    · simp only [hS, ↓reduceIte, compileCcaGame1, MultiOracleComp.runRandom,
        PMF.toOuterMeasure_pure_apply]
      have hno : ¬ ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ (unpubOverlay ms uLog ++ log).keys := by
        rintro ⟨j, hm⟩
        have hm' : ⟨.H_div, (ms, divs j)⟩ ∈ (unpubOverlay ms uLog).keys ∨
            ⟨.H_div, (ms, divs j)⟩ ∈ log.keys := by
          rw [List.keys, List.map_append, List.mem_append] at hm; exact hm
        rcases hm' with h1 | h2
        · rw [unpubOverlay, List.keys, List.map_map] at h1
          obtain ⟨⟨d, r⟩, hmem, heq⟩ := List.mem_map.mp h1
          have hd : d = divs j := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          exact hu_unpub j r (hd ▸ hmem)
        · exact hlog ms hS (divs j) h2
      dsimp only [Set.mem_ofPred_eq]; rw [ite_eq_right hno, mul_zero]
  | @roQuery i t k qRO qD _ ih =>
    have hother (S' : Finset T.Seed) (hS_sub : S ⊆ S')
        (hnot : ∀ ms ∉ S', ∀ d, (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (ms, d)⟩) :
        ∑' ms : T.Seed,
          (if ms ∈ S' then 0 else
            (uniform T.Seed) ms *
              ((compileCcaGame1 alg s pubKeys ms ivkC challenge (.roQuery i t k)).runRandom
                (unpubOverlay ms uLog ++ log)).toOuterMeasure
                {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) ≤
          (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
      have hlk (ms : T.Seed) (hS : ms ∉ S') :
          (unpubOverlay ms uLog ++ log).dlookup ⟨i, t⟩ = log.dlookup ⟨i, t⟩ := by
        rw [dlookup_append_eq (spec := xiphosOracleSpec T), unpubOverlay_dlookup_ne_ms (hnot ms hS)]
      have hlog' : ∀ ms ∉ S', ∀ d, ⟨.H_div, (ms, d)⟩ ∉ log.keys :=
        fun ms hS => hlog ms (fun hm => hS (hS_sub hm))
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r =>
        refine (ENNReal.tsum_le_tsum fun ms => ?_).trans (ih r S' uLog hu_unpub log hlog')
        by_cases hS : ms ∈ S'
        · simp [hS]
        · simp only [hS, ↓reduceIte, compileCcaGame1, MultiOracleComp.runRandom, hlk ms hS, hlook]
          exact le_rfl
      | none =>
        have hstep (r : (xiphosOracleSpec T).range i) :=
          ih r S' uLog hu_unpub (⟨⟨i, t⟩, r⟩ :: log) fun ms hS d hm => by
            rw [List.keys_cons, List.mem_cons] at hm
            rcases hm with heq | hm'
            · exact hnot ms hS d heq.symm
            · exact hlog' ms hS d hm'
        calc _ = ∑' ms : T.Seed, ∑' r, (uniform ((xiphosOracleSpec T).range i)) r *
                (if ms ∈ S' then 0 else (uniform T.Seed) ms *
                  ((compileCcaGame1 alg s pubKeys ms ivkC challenge (k r)).runRandom
                    (unpubOverlay ms uLog ++ (⟨⟨i, t⟩, r⟩ :: log))).toOuterMeasure
                    {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) := by
              refine tsum_congr fun ms => ?_
              by_cases hS : ms ∈ S'
              · simp [hS]
              · simp only [hS, ↓reduceIte, compileCcaGame1, MultiOracleComp.runRandom, hlk ms hS,
                  hlook, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
                refine tsum_congr fun r => ?_
                rw [hpush ms uLog log i t r (hnot ms hS)]; ring
          _ = ∑' r, (uniform ((xiphosOracleSpec T).range i)) r *
                ∑' ms : T.Seed, (if ms ∈ S' then 0 else (uniform T.Seed) ms *
                  ((compileCcaGame1 alg s pubKeys ms ivkC challenge (k r)).runRandom
                    (unpubOverlay ms uLog ++ (⟨⟨i, t⟩, r⟩ :: log))).toOuterMeasure
                    {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) := by
              rw [ENNReal.tsum_comm]; exact tsum_congr fun _ => ENNReal.tsum_mul_left
          _ ≤ ∑' r, (uniform ((xiphosOracleSpec T).range i)) r *
                ((qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed) :=
              ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hstep r) _
          _ = _ := pmf_tsum_mul_const _ _
    cases i with
    | H_div =>
      obtain ⟨ms', d⟩ := t
      rw [Function.update_self]
      by_cases hms' : ms' ∈ S
      · refine (hother S (Finset.Subset.refl _) fun ms hS _ e => hS ?_).trans (by
          gcongr; exact_mod_cast Nat.le_succ _)
        have : ms' = ms := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1
        rwa [← this]
      · calc _ ≤ (uniform T.Seed) ms' +
              ∑' ms : T.Seed, (if ms ∈ insert ms' S then 0 else (uniform T.Seed) ms *
                ((compileCcaGame1 alg s pubKeys ms ivkC challenge (.roQuery .H_div (ms', d) k)).runRandom
                  (unpubOverlay ms uLog ++ log)).toOuterMeasure
                  {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) := by
              have hsplit (f : T.Seed → ℝ≥0∞) :
                  ∑' ms, f ms ≤ f ms' + ∑' ms, (if ms = ms' then 0 else f ms) := by
                rw [ENNReal.tsum_eq_add_tsum_ite ms']
                refine add_le_add_right (ENNReal.tsum_le_tsum fun ms => ?_) _
                by_cases h : ms = ms' <;> simp [h]
              refine (hsplit _).trans (add_le_add ?_ (ENNReal.tsum_le_tsum fun ms => ?_))
              · simp only [hms', ↓reduceIte]
                exact (mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _)
              · by_cases heq : ms = ms'
                · subst heq; simp
                · by_cases hS : ms ∈ S <;> simp [heq, hS]
          _ ≤ (1 : ℝ≥0∞) / Fintype.card T.Seed + (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed :=
              add_le_add (by simp [uniform_apply, one_div])
                (hother (insert ms' S) (Finset.subset_insert ms' S) fun ms hS _ e =>
                  hS (by
                    have : ms' = ms := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).1
                    simp [this]))
          _ = ((qRO .H_div + 1 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed := by
              simp only [Nat.cast_add, Nat.cast_one, ENNReal.add_div, add_comm]
    | H_ct | H_ss | H_fb | H_pk | H_FO | H_KDF =>
      rw [Function.update_of_ne (by decide)]
      exact hother S (Finset.Subset.refl _) (fun _ _ _ e => by cases e)
  | @decQuery dq k qRO qD _ ih =>
    simp only [compileCcaGame1]
    by_cases hch : dq = challenge
    · simp only [hch, ↓reduceIte]
      exact ih .botStage1 S uLog hu_unpub log hlog
    · simp only [hch, ↓reduceIte]
      let m := alg.pkeDecrypt s dq.ctX
      let ecdhSS := alg.kaAgree ivkC dq.epk
      -- Lift across any non-`H_div` oracle query
      have hlift_nondiv {i : XiphosOracleId} (hi : i ≠ .H_div)
          (t : (xiphosOracleSpec T).domain i)
          (g : T.Seed → (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool)
          (u : List (T.Div × T.Seed)) (hu : ∀ j r, (divs j, r) ∉ u)
          (l : (xiphosOracleSpec T).Log) (hl : ∀ ms ∉ S, ∀ d, ⟨.H_div, (ms, d)⟩ ∉ l.keys)
          (hcont : ∀ r l', (∀ ms ∉ S, ∀ d, ⟨.H_div, (ms, d)⟩ ∉ l'.keys) →
            ∑' ms : T.Seed, (if ms ∈ S then 0 else (uniform T.Seed) ms *
              ((g ms r).runRandom (unpubOverlay ms u ++ l')).toOuterMeasure
              {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) ≤
            (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed) :
          ∑' ms : T.Seed, (if ms ∈ S then 0 else (uniform T.Seed) ms *
            ((MultiOracleComp.query i t (g ms)).runRandom (unpubOverlay ms u ++ l)).toOuterMeasure
            {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) ≤
          (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
        have hnot : ∀ ms d, (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (ms, d)⟩ :=
          fun _ _ e => hi (Sigma.mk.inj e).1
        have hlk (ms : T.Seed) : (unpubOverlay ms u ++ l).dlookup ⟨i, t⟩ = l.dlookup ⟨i, t⟩ := by
          rw [dlookup_append_eq (spec := xiphosOracleSpec T), unpubOverlay_dlookup_ne_ms (hnot ms)]
        cases hlook : l.dlookup ⟨i, t⟩ with
        | some r =>
          refine (ENNReal.tsum_le_tsum fun ms => ?_).trans (hcont r l hl)
          by_cases hS : ms ∈ S
          · simp [hS]
          · simp only [hS, ↓reduceIte, MultiOracleComp.runRandom, hlk ms, hlook]; exact le_rfl
        | none =>
          calc _ = ∑' ms : T.Seed, ∑' r, (uniform ((xiphosOracleSpec T).range i)) r *
                  (if ms ∈ S then 0 else (uniform T.Seed) ms *
                    ((g ms r).runRandom (unpubOverlay ms u ++ (⟨⟨i, t⟩, r⟩ :: l))).toOuterMeasure
                    {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) := by
                refine tsum_congr fun ms => ?_
                by_cases hS : ms ∈ S
                · simp [hS]
                · simp only [hS, ↓reduceIte, MultiOracleComp.runRandom, hlk ms, hlook,
                    PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
                  refine tsum_congr fun r => ?_
                  rw [hpush ms u l i t r (hnot ms)]; ring
            _ = ∑' r, (uniform ((xiphosOracleSpec T).range i)) r *
                  ∑' ms : T.Seed, (if ms ∈ S then 0 else (uniform T.Seed) ms *
                    ((g ms r).runRandom (unpubOverlay ms u ++ (⟨⟨i, t⟩, r⟩ :: l))).toOuterMeasure
                    {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) := by
                rw [ENNReal.tsum_comm]; exact tsum_congr fun _ => ENNReal.tsum_mul_left
            _ ≤ ∑' r, (uniform ((xiphosOracleSpec T).range i)) r *
                  ((qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed) :=
                ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hcont r _ fun ms hS d hm => by
                  rw [List.keys_cons, List.mem_cons] at hm
                  rcases hm with heq | hm'
                  · exact hnot ms d heq.symm
                  · exact hl ms hS d hm') _
            _ = _ := pmf_tsum_mul_const _ _
      have hcomm1 (ms : T.Seed) :
          (decapU12Game1Comp alg s pubKeys ms ivkC dq >>= fun out =>
            compileCcaGame1 alg s pubKeys ms ivkC challenge (k out)) =
          (.query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX =>
            .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
            match alg.aeadDecrypt kEnc dq.aeadCt with
            | none => compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage1)
            | some pt =>
              decapU12Game1Suffix alg s pubKeys ms ivkC dq m pt >>= fun out =>
                compileCcaGame1 alg s pubKeys ms ivkC challenge (k out)) := by
        dsimp only [decapU12Game1Comp, Bind.bind, MultiOracleComp.bind, m, ecdhSS]
        congr 1; funext cth; congr 1; funext ssX; congr 1; funext kEnc
        cases alg.aeadDecrypt kEnc dq.aeadCt <;> rfl
      simp_rw [hcomm1]
      let gKdf (ms : T.Seed) (kEnc : T.AeadKey) : MultiOracleComp (xiphosOracleSpec T) Bool :=
        match alg.aeadDecrypt kEnc dq.aeadCt with
        | none => compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage1)
        | some pt =>
          decapU12Game1Suffix alg s pubKeys ms ivkC dq m pt >>= fun out =>
            compileCcaGame1 alg s pubKeys ms ivkC challenge (k out)
      let gSs (ms : T.Seed) (ssX : T.SharedSecret) : MultiOracleComp (xiphosOracleSpec T) Bool :=
        .query .H_KDF (ecdhSS, dq.epk, ssX) (gKdf ms)
      let gCt (ms : T.Seed) (cth : T.CtHash) : MultiOracleComp (xiphosOracleSpec T) Bool :=
        .query .H_ss (m, cth) (gSs ms)
      refine hlift_nondiv (i := .H_ct) (by decide) dq.ctX gCt uLog hu_unpub log hlog
        fun cth l1 hl1 =>
          hlift_nondiv (i := .H_ss) (by decide) (m, cth) gSs uLog hu_unpub l1 hl1
            fun ssX l2 hl2 =>
              hlift_nondiv (i := .H_KDF) (by decide) (ecdhSS, dq.epk, ssX) gKdf uLog hu_unpub l2 hl2
                fun kEnc l3 hl3 => ?_
      dsimp only [gKdf]
      cases alg.aeadDecrypt kEnc dq.aeadCt with
      | none => exact ih .botStage1 S uLog hu_unpub l3 hl3
      | some pt =>
        dsimp only [decapU12Game1Suffix]
        have htail (pkD : T.Pk) (u' : List (T.Div × T.Seed)) (hu' : ∀ j r, (divs j, r) ∉ u') :=
          hlift_nondiv (i := .H_pk) (by decide) pkD
            (fun ms pkhD => .query .H_FO (m, pkhD) fun rPrime =>
              if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                match alg.checkNote ivkC dq.epk pt with
                | none => compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage2)
                | some n => compileCcaGame1 alg s pubKeys ms ivkC challenge (k (.note n))
              else compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage1))
            u' hu' l3 hl3 fun pkhD l4 hl4 =>
            hlift_nondiv (i := .H_FO) (by decide) (m, pkhD)
              (fun ms rPrime =>
                if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                  match alg.checkNote ivkC dq.epk pt with
                  | none => compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage2)
                  | some n => compileCcaGame1 alg s pubKeys ms ivkC challenge (k (.note n))
                else compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage1))
              u' hu' l4 hl4 fun rPrime l5 hl5 => by
              dsimp only
              split_ifs
              · cases alg.checkNote ivkC dq.epk pt <;> exact ih _ S u' hu' l5 hl5
              · exact ih .botStage1 S u' hu' l5 hl5
        have htail_bind (ms : T.Seed) (pkD : T.Pk) :
            ((MultiOracleComp.query .H_pk pkD fun pkhD =>
              .query .H_FO (m, pkhD) fun rPrime =>
              if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                match alg.checkNote ivkC dq.epk pt with
                | none => MultiOracleComp.pure U12Outcome.botStage2
                | some n => MultiOracleComp.pure (U12Outcome.note n)
              else MultiOracleComp.pure U12Outcome.botStage1) >>= fun out =>
              compileCcaGame1 alg s pubKeys ms ivkC challenge (k out)) =
            (MultiOracleComp.query .H_pk pkD fun pkhD =>
              .query .H_FO (m, pkhD) fun rPrime =>
              if dq.ctX = alg.pkeEncrypt rPrime pkD m then
                match alg.checkNote ivkC dq.epk pt with
                | none => compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage2)
                | some n => compileCcaGame1 alg s pubKeys ms ivkC challenge (k (.note n))
              else compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage1)) := by
          dsimp only [Bind.bind, MultiOracleComp.bind]
          congr 1; funext pkhD; congr 1; funext rPrime
          split_ifs
          · cases alg.checkNote ivkC dq.epk pt <;> rfl
          · rfl
        cases hf : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
        | some jh =>
          refine (ENNReal.tsum_le_tsum fun ms => ?_).trans (htail (pubKeys jh.1).2 uLog hu_unpub)
          by_cases hS : ms ∈ S
          · simp [hS]
          · simp only [hS, ↓reduceIte]
            exact le_of_eq (congrArg ((uniform T.Seed) ms * ·)
              (congrArg (fun c : MultiOracleComp (xiphosOracleSpec T) Bool =>
                (c.runRandom (unpubOverlay ms uLog ++ l3)).toOuterMeasure
                  {y : Bool × (xiphosOracleSpec T).Log |
                    ∃ j : Fin M, (⟨.H_div, (ms, divs j)⟩ : (xiphosOracleSpec T).Query) ∈ y.2.keys})
                (htail_bind ms (pubKeys jh.1).2)))
        | none =>
          have hd_ne : ∀ j : Fin M, divs j ≠ alg.extractDiv pt := fun j he =>
            findPublishedDiv_none hf j (List.mem_finRange j) (by rw [hdiv j]; exact he)
          have hlk_div (ms : T.Seed) (hS : ms ∉ S) :
              (unpubOverlay ms uLog ++ l3).dlookup ⟨.H_div, (ms, alg.extractDiv pt)⟩ =
              uLog.lookup (alg.extractDiv pt) := by
            rw [dlookup_append_eq (spec := xiphosOracleSpec T), unpubOverlay_dlookup_div,
              List.dlookup_eq_none.mpr (hl3 ms hS (alg.extractDiv pt))]
            cases uLog.lookup (alg.extractDiv pt) <;> rfl
          cases hlook : uLog.lookup (alg.extractDiv pt) with
          | some rhoD =>
            refine (ENNReal.tsum_le_tsum fun ms => ?_).trans (htail (alg.derivePk s rhoD) uLog hu_unpub)
            by_cases hS : ms ∈ S
            · simp [hS]
            · simp only [hS, ↓reduceIte, Bind.bind, MultiOracleComp.bind]
              rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]; dsimp only
              rw [hlk_div ms hS, hlook]
              exact le_of_eq (congrArg ((uniform T.Seed) ms * ·)
                (congrArg (fun c : MultiOracleComp (xiphosOracleSpec T) Bool =>
                  (c.runRandom (unpubOverlay ms uLog ++ l3)).toOuterMeasure
                    {y : Bool × (xiphosOracleSpec T).Log |
                      ∃ j : Fin M, (⟨.H_div, (ms, divs j)⟩ : (xiphosOracleSpec T).Query) ∈ y.2.keys})
                  (htail_bind ms (alg.derivePk s rhoD))))
          | none =>
            have hhu (rhoD : T.Seed) : ∀ j r, (divs j, r) ∉ (alg.extractDiv pt, rhoD) :: uLog :=
              fun j r hm => (List.mem_cons.mp hm).elim
                (fun e => hd_ne j (Prod.mk.inj e).1) (hu_unpub j r)
            let tailComp (ms : T.Seed) (rhoD : T.Seed) : MultiOracleComp (xiphosOracleSpec T) Bool :=
              .query .H_pk (alg.derivePk s rhoD) fun pkhD =>
              .query .H_FO (m, pkhD) fun rPrime =>
              if dq.ctX = alg.pkeEncrypt rPrime (alg.derivePk s rhoD) m then
                match alg.checkNote ivkC dq.epk pt with
                | none => compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage2)
                | some n => compileCcaGame1 alg s pubKeys ms ivkC challenge (k (.note n))
              else compileCcaGame1 alg s pubKeys ms ivkC challenge (k .botStage1)
            calc _ = ∑' ms : T.Seed, ∑' rhoD, (uniform T.Seed) rhoD *
                    (if ms ∈ S then 0 else (uniform T.Seed) ms *
                      ((tailComp ms rhoD).runRandom
                        (unpubOverlay ms ((alg.extractDiv pt, rhoD) :: uLog) ++ l3)).toOuterMeasure
                        {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) := by
                  refine tsum_congr fun ms => ?_
                  by_cases hS : ms ∈ S
                  · simp [hS]
                  · simp only [hS, ↓reduceIte, Bind.bind, MultiOracleComp.bind]
                    rw [MultiOracleComp.runRandom.eq_def (spec := xiphosOracleSpec T)]; dsimp only
                    rw [hlk_div ms hS, hlook, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_mul_left]
                    refine tsum_congr fun rhoD => ?_
                    have hrun :
                        ((MultiOracleComp.query XiphosOracleId.H_pk (alg.derivePk s rhoD)
                            (fun pkhD => MultiOracleComp.query XiphosOracleId.H_FO (m, pkhD)
                              fun rPrime =>
                                if dq.ctX = alg.pkeEncrypt rPrime (alg.derivePk s rhoD) m then
                                  match alg.checkNote ivkC dq.epk pt with
                                  | none => MultiOracleComp.pure U12Outcome.botStage2
                                  | some n => MultiOracleComp.pure (U12Outcome.note n)
                                else MultiOracleComp.pure U12Outcome.botStage1) >>=
                          fun out => compileCcaGame1 alg s pubKeys ms ivkC challenge (k out)).runRandom
                          (⟨⟨.H_div, (ms, alg.extractDiv pt)⟩, rhoD⟩ :: (unpubOverlay ms uLog ++ l3))) =
                        (tailComp ms rhoD).runRandom
                          (unpubOverlay ms ((alg.extractDiv pt, rhoD) :: uLog) ++ l3) :=
                      congrArg (fun c : MultiOracleComp (xiphosOracleSpec T) Bool =>
                        c.runRandom (unpubOverlay ms ((alg.extractDiv pt, rhoD) :: uLog) ++ l3))
                        (htail_bind ms (alg.derivePk s rhoD))
                    exact (mul_left_comm _ _ _).trans
                      (congrArg ((uniform T.Seed) rhoD * ·)
                        (congrArg ((uniform T.Seed) ms * ·)
                          (congrArg (fun p : PMF (Bool × (xiphosOracleSpec T).Log) =>
                            p.toOuterMeasure {y : Bool × (xiphosOracleSpec T).Log |
                              ∃ j : Fin M, (⟨.H_div, (ms, divs j)⟩ : (xiphosOracleSpec T).Query) ∈ y.2.keys}) hrun)))
              _ = ∑' rhoD, (uniform T.Seed) rhoD *
                    ∑' ms : T.Seed, (if ms ∈ S then 0 else (uniform T.Seed) ms *
                      ((tailComp ms rhoD).runRandom
                        (unpubOverlay ms ((alg.extractDiv pt, rhoD) :: uLog) ++ l3)).toOuterMeasure
                        {y | ∃ j : Fin M, ⟨.H_div, (ms, divs j)⟩ ∈ y.2.keys}) := by
                  rw [ENNReal.tsum_comm]; exact tsum_congr fun _ => ENNReal.tsum_mul_left
              _ ≤ ∑' rhoD, (uniform T.Seed) rhoD *
                    ((qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed) :=
                  ENNReal.tsum_le_tsum fun rhoD =>
                    mul_le_mul_right (htail (alg.derivePk s rhoD) _ (hhu rhoD)) _
              _ = _ := pmf_tsum_mul_const _ _

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- **Unified Game 0 → Game 1 hop (`unified_game01_hop_prob_le`).** Genuine lazy-ROM decoupling
of real single-`matSeed` Game 0 (`unifiedGame0Dist`, running `toGame0Comp` + `compileCcaGame0`
with `H_div(matSeed, d)` on both published and unpublished diversifiers and `H_fb(z, cth)` + dummy
`(H_div, H_pk, H_FO)` on AEAD failure) into Game 1 (`unifiedGame1Dist`, running `compileCcaGame1`). -/
theorem unified_game01_hop_prob_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame1Dist ucfg A b) ≤
      game01FullErr (T := T) A.qRO A.qD := by
  let cfg := ucfg.cfg; let alg := cfg.alg
  let bDiv := A.qRO .H_div + A.qD
  let bFb := A.qRO .H_fb
  let bPk := 1 + A.qRO .H_pk + A.qD
  let bFo := 1 + A.qRO .H_FO + A.qD
  have hGame0Rew (s : T.SecretVec) (matSeed z : T.Seed) (mStar : T.Msg) :
      ((toGame0Comp ucfg s matSeed z mStar b A).runRandom []).map Prod.fst =
      (uniform (Fin M → T.Seed)).bind fun rho =>
        let inst : MLWRInstance T.Seed Sample M :=
          (rho, fun j => cfg.seededPke.keyCfg.roundProd (rho j) s)
        let pkStar := alg.derivePk s (rho cfg.challengeIdx)
        ((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
          .query .H_FO (mStar, pkhStar) fun rStar =>
          let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
            (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
          let ctStar := cfg.encodeCt ctRaw
          .query .H_ct ctStar fun cthStar =>
          .query .H_ss (mStar, cthStar) fun ssStar =>
          .query .H_KDF (cfg.challengeEcdhSS, cfg.epkStar, ssStar) fun kStar =>
          let view := cfg.toPublicView inst ctRaw (alg.aeadEncrypt kStar (cfg.challengePt b))
          compileCcaGame0 alg s matSeed z cfg.ivkC view.challenge (A.run view)).runRandom
            (initLog01 cfg.diversifiers rho matSeed z)).map Prod.fst := by
    simpa only [toGame0Comp, List.append_nil] using
      queryDivSeedsFin_runRandom_bind_eq matSeed z M cfg.diversifiers
        ucfg.diversifiers_injective [] (fun _ => rfl) _
  have hinner (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) :
      pmfDist
        ((uniform T.Seed).bind fun matSeed => (uniform T.Seed).bind fun z =>
          let inst : MLWRInstance T.Seed Sample M :=
            (rho, fun j => cfg.seededPke.keyCfg.roundProd (rho j) s)
          let pkStar := alg.derivePk s (rho cfg.challengeIdx)
          ((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
            .query .H_FO (mStar, pkhStar) fun rStar =>
            let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
              (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
            let ctStar := cfg.encodeCt ctRaw
            .query .H_ct ctStar fun cthStar =>
            .query .H_ss (mStar, cthStar) fun ssStar =>
            .query .H_KDF (cfg.challengeEcdhSS, cfg.epkStar, ssStar) fun kStar =>
            let view := cfg.toPublicView inst ctRaw (alg.aeadEncrypt kStar (cfg.challengePt b))
            compileCcaGame0 alg s matSeed z cfg.ivkC view.challenge (A.run view)).runRandom
              (initLog01 cfg.diversifiers rho matSeed z)).map Prod.fst)
        ((uniform T.Seed).bind fun unpubSeed =>
          ((toGame01Comp ucfg s rho unpubSeed mStar b A).runRandom []).map Prod.fst) ≤
      game01FullErr (T := T) A.qRO A.qD := by
    let inst : MLWRInstance T.Seed Sample M :=
      (rho, fun j => cfg.seededPke.keyCfg.roundProd (rho j) s)
    let pkStar := alg.derivePk s (rho cfg.challengeIdx)
    let chalBody (pkhStar : T.PkHash) (rStar : T.FoRand) (cthStar : T.CtHash)
        (ssStar : T.SharedSecret) (kStar : T.AeadKey) : (xiphosOracleSpec T).Log :=
      let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
        (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
      cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
    let viewOf (rStar : T.FoRand) (kStar : T.AeadKey) : PublicView T M :=
      let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
        (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
      cfg.toPublicView inst ctRaw (alg.aeadEncrypt kStar (cfg.challengePt b))
    let pubKeys : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers j, alg.derivePk s (rho j))
    have hpk_eq (j : Fin M) (rStar : T.FoRand) (kStar : T.AeadKey) :
        (viewOf rStar kStar).pubKeys j = (pubKeys j).2 :=
      ucfg.encodePk_roundProd s (rho j)
    have hrew0 (matSeed z : T.Seed) :
        ((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
          .query .H_FO (mStar, pkhStar) fun rStar =>
          let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
            (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
          let ctStar := cfg.encodeCt ctRaw
          .query .H_ct ctStar fun cthStar =>
          .query .H_ss (mStar, cthStar) fun ssStar =>
          .query .H_KDF (cfg.challengeEcdhSS, cfg.epkStar, ssStar) fun kStar =>
          let view := cfg.toPublicView inst ctRaw (alg.aeadEncrypt kStar (cfg.challengePt b))
          compileCcaGame0 alg s matSeed z cfg.ivkC view.challenge (A.run view)).runRandom
            (initLog01 cfg.diversifiers rho matSeed z)).map Prod.fst =
        (uniform T.PkHash).bind fun pkhStar => (uniform T.FoRand).bind fun rStar =>
          (uniform T.CtHash).bind fun cthStar => (uniform T.SharedSecret).bind fun ssStar =>
            (uniform T.AeadKey).bind fun kStar =>
              ((compileCcaGame0 alg s matSeed z cfg.ivkC (viewOf rStar kStar).challenge
                (A.run (viewOf rStar kStar))).runRandom
                (initLog01 cfg.diversifiers rho matSeed z ++
                  chalBody pkhStar rStar cthStar ssStar kStar)).map Prod.fst := by
      have hnot_div {i : XiphosOracleId} (hi : i ≠ .H_div) (t : (xiphosOracleSpec T).domain i) :
          (initLog01 cfg.diversifiers rho matSeed z).dlookup ⟨i, t⟩ = none := by
        rw [List.dlookup_eq_none]; intro hm
        obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
        exact hi (Sigma.mk.inj hxe).1.symm
      have hne_q {i₁ i₂ : XiphosOracleId} {t₁ : (xiphosOracleSpec T).domain i₁}
          {t₂ : (xiphosOracleSpec T).domain i₂} (hi : i₁ ≠ i₂) :
          (⟨i₁, t₁⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i₂, t₂⟩ :=
        fun e => hi (Sigma.mk.inj e).1
      have hstep_q {i : XiphosOracleId} (t : (xiphosOracleSpec T).domain i)
          (g : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool)
          (l : (xiphosOracleSpec T).Log) (hl : l.dlookup ⟨i, t⟩ = none) :
          ((MultiOracleComp.query i t g).runRandom l).map Prod.fst =
          (uniform ((xiphosOracleSpec T).range i)).bind fun r =>
            ((g r).runRandom (⟨⟨i, t⟩, r⟩ :: l)).map Prod.fst := by
        simp only [MultiOracleComp.runRandom, hl, PMF.map_bind]
      rw [hstep_q _ _ _ (hnot_div (i := .H_pk) (by decide) _)]
      refine congrArg _ (funext fun pkhStar => ?_)
      rw [hstep_q _ _ _ (by rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide))]; exact hnot_div (i := .H_FO) (by decide) _)]
      refine congrArg _ (funext fun rStar => ?_)
      rw [hstep_q _ _ _ (by
        rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide)),
          dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide))]
        exact hnot_div (i := .H_ct) (by decide) _)]
      refine congrArg _ (funext fun cthStar => ?_)
      rw [hstep_q _ _ _ (by
        rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide)),
          dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide)),
          dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide))]
        exact hnot_div (i := .H_ss) (by decide) _)]
      refine congrArg _ (funext fun ssStar => ?_)
      rw [hstep_q _ _ _ (by
        rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide)),
          dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide)),
          dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide)),
          dlookup_cons_ne' (spec := xiphosOracleSpec T) (hne_q (by decide))]
        exact hnot_div (i := .H_KDF) (by decide) _)]
      refine congrArg _ (funext fun kStar => runRandom_fst_congr _ fun x => ?_)
      rw [dlookup_append_eq (spec := xiphosOracleSpec T)]
      have hpk_star := ucfg.encodePk_roundProd s (rho cfg.challengeIdx)
      cases h : (initLog01 cfg.diversifiers rho matSeed z).dlookup x with
      | some v =>
        obtain ⟨j, -, hxe⟩ := List.mem_map.mp (List.of_mem_dlookup h)
        cases x with
        | mk i t =>
          have : i = .H_div := (Sigma.mk.inj (Sigma.mk.inj hxe).1).1.symm
          subst this
          simp [List.dlookup, h]
      | none =>
        have hpk_star' : cfg.encodePk (rho cfg.challengeIdx)
            (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) = pkStar := hpk_star
        cases x with
        | mk i t =>
          cases i <;> simp [chalBody, Game234Config.game2Log, Game234Config.game25Log,
            Game234Config.pubLog, List.dlookup, h, hpk_star', pkStar, inst] ;
            (try by_cases h' : alg.derivePk s (rho cfg.challengeIdx) = t <;>
              simp [h', eqRec_eq_cast])
    have hrew1 (matSeed : T.Seed) :
        ((toGame01Comp ucfg s rho matSeed mStar b A).runRandom []).map Prod.fst =
        (uniform T.PkHash).bind fun pkhStar => (uniform T.FoRand).bind fun rStar =>
          (uniform T.CtHash).bind fun cthStar => (uniform T.SharedSecret).bind fun ssStar =>
            (uniform T.AeadKey).bind fun kStar =>
              ((compileCcaGame1 alg s pubKeys matSeed cfg.ivkC (viewOf rStar kStar).challenge
                (A.run (viewOf rStar kStar))).runRandom
                (chalBody pkhStar rStar cthStar ssStar kStar)).map Prod.fst := by
      simp only [toGame01Comp, MultiOracleComp.runRandom, List.dlookup, PMF.map_bind,
        Sigma.mk.injEq, reduceCtorEq, false_and, ↓reduceDIte]
      refine congrArg _ (funext fun pkhStar => congrArg _ (funext fun rStar =>
        congrArg _ (funext fun cthStar => congrArg _ (funext fun ssStar =>
          congrArg _ (funext fun kStar => ?_)))))
      have hpk_fun : (fun j => (cfg.diversifiers j, (viewOf rStar kStar).pubKeys j)) = pubKeys :=
        funext fun j => Prod.ext rfl (hpk_eq j rStar kStar)
      rw [hpk_fun]
      exact runRandom_fst_congr _ fun ⟨i, t⟩ => by
        have hpk_star : cfg.encodePk (rho cfg.challengeIdx)
            (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) =
            cfg.alg.derivePk s (rho cfg.challengeIdx) :=
          ucfg.encodePk_roundProd s (rho cfg.challengeIdx)
        cases i with
        | H_pk =>
          simp only [chalBody, Game234Config.game2Log, Game234Config.game25Log,
            Game234Config.pubLog, List.dlookup, Sigma.mk.injEq, reduceCtorEq, false_and, ↓reduceDIte,
            true_and, heq_eq_eq, hpk_star, inst, cfg]
          by_cases h' : ucfg.cfg.alg.derivePk s (rho ucfg.cfg.challengeIdx) = t
          · simp [h', eqRec_eq_cast]
          · simp [h']
        | _ =>
          simp [chalBody, Game234Config.game2Log, Game234Config.game25Log,
            Game234Config.pubLog, List.dlookup, hpk_star, inst, cfg]
    rw [congrArg (PMF.bind (uniform T.Seed)) (funext fun matSeed =>
          congrArg (PMF.bind (uniform T.Seed)) (funext fun z => hrew0 matSeed z)),
        congrArg (PMF.bind (uniform T.Seed)) (funext fun matSeed => hrew1 matSeed)]
    simp_rw [bind_sink2 (uniform T.Seed) (uniform T.PkHash) (uniform T.FoRand)]
    simp_rw [bind_sink2 (uniform T.Seed) (uniform T.CtHash) (uniform T.SharedSecret)]
    simp_rw [PMF.bind_comm (uniform T.Seed) (uniform T.AeadKey)]
    refine pmfDist_bind_const_le _ _ _ fun pkhStar =>
      pmfDist_bind_const_le _ _ _ fun rStar =>
      pmfDist_bind_const_le _ _ _ fun cthStar =>
      pmfDist_bind_const_le _ _ _ fun ssStar =>
      pmfDist_bind_const_le _ _ _ fun kStar => ?_
    let v := viewOf rStar kStar
    let log1 := chalBody pkhStar rStar cthStar ssStar kStar
    have hlog1_div : ∀ ms : T.Seed, ∀ d : T.Div, ⟨.H_div, (ms, d)⟩ ∉ log1.keys := fun _ _ hm => by
      simp [log1, chalBody, Game234Config.game2Log, Game234Config.game25Log,
        Game234Config.pubLog, List.keys] at hm
    have hlog1_cnt (i : XiphosOracleId) :
        log1.count i = match i with
          | .H_pk => 1 | .H_FO => 1 | .H_ct => 1 | .H_ss => 1 | .H_KDF => 1 | _ => 0 := by
      cases i <;> simp [log1, chalBody, Game234Config.game2Log, Game234Config.game25Log,
        Game234Config.pubLog, OracleSpec.Log.count]
    have hpad1 :
        ((uniform T.Seed).bind fun matSeed =>
          ((compileCcaGame1 alg s pubKeys matSeed cfg.ivkC v.challenge (A.run v)).runRandom
            log1).map Prod.fst) =
        (uniform T.Seed).bind fun matSeed => (uniform T.Seed).bind fun _ =>
          ((compileCcaGame1 alg s pubKeys matSeed cfg.ivkC v.challenge (A.run v)).runRandom
            log1).map Prod.fst :=
      congrArg _ (funext fun _ => (PMF.bind_const _ _).symm)
    rw [hpad1]
    have hnd (matSeed z : T.Seed) : (initLog01 cfg.diversifiers rho matSeed z).NodupKeys := by
      rw [List.NodupKeys, initLog01, List.keys, List.map_map]
      exact (List.nodup_finRange M).map fun _ _ h =>
        ucfg.diversifiers_injective (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have hrel0 (matSeed z : T.Seed) :
        Game01Rel alg s cfg.diversifiers rho matSeed z [] [] []
          (initLog01 cfg.diversifiers rho matSeed z ++ log1) log1 :=
      { agree := fun x hx => by
          rw [dlookup_append_eq (spec := xiphosOracleSpec T)]
          have hnot : (initLog01 cfg.diversifiers rho matSeed z).dlookup x = none := by
            rw [List.dlookup_eq_none]; intro hm
            obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
            exact hx (Or.inl ⟨j, hxe.symm⟩)
          rw [hnot]
        pubDiv := fun j => by
          rw [dlookup_append_eq (spec := xiphosOracleSpec T),
            dlookup_of_mem_nodup (spec := xiphosOracleSpec T) (hnd matSeed z)
              (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)]
        fbDummy := fun cth dms hl => by
          rw [dlookup_append_eq (spec := xiphosOracleSpec T)] at hl
          have hnot : (initLog01 cfg.diversifiers rho matSeed z).dlookup ⟨.H_fb, (z, cth)⟩ = none := by
            rw [List.dlookup_eq_none]; intro hm
            obtain ⟨e, he, hxe⟩ := List.mem_map.mp hm
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
            cases hxe
          rw [hnot] at hl
          simp [log1, chalBody, Game234Config.game2Log, Game234Config.game25Log,
            Game234Config.pubLog, List.dlookup] at hl
        dummyDivRho := fun _ h => by cases h
        dummyRhoPkh := fun _ h => by cases h }
    have hnonMs0 (matSeed z : T.Seed) :
        nonMsDivCount matSeed (initLog01 cfg.diversifiers rho matSeed z ++ log1) = 0 := by
      simp [nonMsDivCount, List.countP_append, initLog01, log1, chalBody,
        Game234Config.game2Log, Game234Config.game25Log, Game234Config.pubLog]
    have hcnt0 (matSeed z : T.Seed) (i : XiphosOracleId) :
        (initLog01 cfg.diversifiers rho matSeed z ++ log1).count i =
        match i with
        | .H_div => (initLog01 cfg.diversifiers rho matSeed z).count .H_div
        | .H_pk => 1 | .H_FO => 1 | .H_ct => 1 | .H_ss => 1 | .H_KDF => 1 | .H_fb => 0 := by
      have hc : (initLog01 cfg.diversifiers rho matSeed z ++ log1).count i =
          (initLog01 cfg.diversifiers rho matSeed z).count i + log1.count i := by
        simp [OracleSpec.Log.count, List.countP_append]
      rw [hc, hlog1_cnt i]
      cases i <;> simp [initLog01, OracleSpec.Log.count]
    have hpt (matSeed z : T.Seed) :=
      compileCcaGame0_vs_game1_ind alg s cfg.diversifiers rho matSeed z cfg.ivkC v.challenge
        (bDiv := bDiv) (bPk := bPk) (bFo := bFo) (A.queryBound v)
        (by simp) (by simp) (hrel0 matSeed z)
        (by rw [hnonMs0]; simp [bDiv])
        (by rw [hlog1_cnt]; simp [bDiv])
        (by rw [hcnt0])
        (by rw [hlog1_cnt])
        (by rw [hcnt0])
        (by rw [hlog1_cnt])
    let Q1 (matSeed : T.Seed) :=
      (compileCcaGame1 alg s pubKeys matSeed cfg.ivkC v.challenge (A.run v)).runRandom log1
    have hK_split (matSeed z : T.Seed) :
        (Q1 matSeed).toOuterMeasure
          {y | ∃ x ∈ Game01BadKeysFull alg s cfg.diversifiers matSeed z [] [] [], x ∈ y.2.keys} ≤
        (Q1 matSeed).toOuterMeasure {y | ∃ j : Fin M, ⟨.H_div, (matSeed, cfg.diversifiers j)⟩ ∈ y.2.keys} +
        (Q1 matSeed).toOuterMeasure {y | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ y.2.keys} :=
      ((Q1 matSeed).toOuterMeasure.mono fun (y : Bool × (xiphosOracleSpec T).Log)
          (hy : ∃ x ∈ Game01BadKeysFull alg s cfg.diversifiers matSeed z [] [] [], x ∈ y.2.keys) => by
        obtain ⟨x, hx, hm⟩ := hy
        rcases hx with ⟨j, rfl⟩ | ⟨cth, rfl⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
        · exact Or.inl ⟨j, hm⟩
        · exact Or.inr ⟨cth, hm⟩
        · cases h
        · cases h
        · cases h).trans (pmf_toOuterMeasure_union_le ..)
    have hdiv_hit :
        ∑' matSeed : T.Seed, (uniform T.Seed) matSeed *
          (Q1 matSeed).toOuterMeasure {y | ∃ j : Fin M, ⟨.H_div, (matSeed, cfg.diversifiers j)⟩ ∈ y.2.keys} ≤
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
      have h := compileCcaGame1_pubDiv_hit_le alg s cfg.diversifiers pubKeys (fun _ => rfl)
        cfg.ivkC v.challenge (A.queryBound v) ∅ [] (by simp) log1 (fun ms _ d => hlog1_div ms d)
      simpa [unpubOverlay, Q1] using h
    have hfb_hit (matSeed : T.Seed) :
        ∑' z : T.Seed, (uniform T.Seed) z *
          (Q1 matSeed).toOuterMeasure {y | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ y.2.keys} ≤
        (bFb : ℝ≥0∞) / Fintype.card T.Seed := by
      have hqb1 := compileCcaGame1_queryBound alg s pubKeys matSeed cfg.ivkC v.challenge (A.queryBound v)
      calc _ = ∑' y, Q1 matSeed y * (uniform T.Seed).toOuterMeasure
              {z | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ y.2.keys} := by
            simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]; refine tsum_congr fun y => tsum_congr fun z => ?_
            classical
            by_cases h : ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ y.2.keys
            · rw [Set.indicator_apply, Set.indicator_apply]
              dsimp only [Set.mem_ofPred_eq]; rw [ite_eq_left h, ite_eq_left h]; ring
            · rw [Set.indicator_apply, Set.indicator_apply]
              dsimp only [Set.mem_ofPred_eq]; rw [ite_eq_right h, ite_eq_right h]; ring
        _ ≤ ∑' y, Q1 matSeed y * ((bFb : ℝ≥0∞) / Fintype.card T.Seed) :=
            ENNReal.tsum_le_tsum fun y => by
              by_cases hy : y ∈ (Q1 matSeed).support
              · exact mul_le_mul_right (by
                  have hcnt := runRandom_log_count_le hqb1 hy .H_fb
                  rw [hlog1_cnt .H_fb] at hcnt
                  rw [uniform_apply_set]; gcongr
                  exact_mod_cast (ncard_fbSeeds_le y.2).trans (by simpa [ccaGame1Budget, bFb] using hcnt)) _
              · simp [show Q1 matSeed y = 0 by simpa [PMF.mem_support_iff] using hy]
        _ = _ := pmf_tsum_mul_const _ _
    let ε_d_tot : ℝ≥0∞ :=
      ((A.qD : ℝ≥0∞) *
        ((((2 * bDiv + 2 * bPk + 1 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          ((2 * bFo : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash) +
         (((bDiv + bPk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          (bFo : ℝ≥0∞) / Fintype.card T.PkHash)))
    have hsum_err :
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed + (bFb : ℝ≥0∞) / Fintype.card T.Seed + ε_d_tot =
        game01FullErr (T := T) A.qRO A.qD := by
      dsimp only [ε_d_tot, game01FullErr, bDiv, bFb, bPk, bFo]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, div_eq_mul_inv]
      ring
    refine (pmfDist_bind_le (uniform T.Seed) _ _
      (fun matSeed =>
        (Q1 matSeed).toOuterMeasure {y | ∃ j : Fin M, ⟨.H_div, (matSeed, cfg.diversifiers j)⟩ ∈ y.2.keys} +
        (bFb : ℝ≥0∞) / Fintype.card T.Seed + ε_d_tot) fun matSeed => ?_).trans ?_
    · refine (pmfDist_bind_le (uniform T.Seed) _ _
        (fun z =>
          (Q1 matSeed).toOuterMeasure {y | ∃ j : Fin M, ⟨.H_div, (matSeed, cfg.diversifiers j)⟩ ∈ y.2.keys} +
          (Q1 matSeed).toOuterMeasure {y | ∃ cth, ⟨.H_fb, (z, cth)⟩ ∈ y.2.keys} + ε_d_tot)
        fun z => ?_).trans ?_
      · exact pmfDist_map_bool_le _ _ Prod.fst Prod.fst
          ((hpt matSeed z).1.trans (by
            calc _ ≤ _ + (_ + _) + ε_d_tot := add_le_add (add_le_add le_rfl (hK_split matSeed z)) le_rfl
              _ = _ := by ring))
          ((hpt matSeed z).2.trans (by
            calc _ ≤ _ + (_ + _) + ε_d_tot := add_le_add (add_le_add le_rfl (hK_split matSeed z)) le_rfl
              _ = _ := by ring))
      · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
        have := hfb_hit matSeed; gcongr
    · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
      rw [← hsum_err]; gcongr
  unfold unifiedGame0Dist unifiedGame1Dist
  simp_rw [hGame0Rew]
  refine pmfDist_bind_const_le _ _ _ fun s => ?_
  simp_rw [PMF.bind_comm (uniform T.Msg) (uniform (Fin M → T.Seed))]
  simp_rw [PMF.bind_comm (uniform T.Seed) (uniform (Fin M → T.Seed))]
  refine pmfDist_bind_const_le _ _ _ fun rho => ?_
  simp_rw [PMF.bind_comm (uniform T.Seed) (uniform T.Msg)]
  exact pmfDist_bind_const_le _ _ _ fun mStar => hinner s rho mStar

/-- **Unified Game 2 → Game 3 hop (`unified_game23_hop_prob_le`).** Directly wires
`toGame2Adversary` into `Game234.game23_hop_prob_le` and `MLWR.mKey_listOwCpa_prob_le` (zero
factor-of-`M` hybrid loss), charging explicit `genSecret` XOF distinguishing advantage. -/
theorem unified_game23_hop_prob_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame2Dist ucfg A b) (unifiedGame3Dist ucfg A b) ≤
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (game23GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret := by
  let A2 := toGame2Adversary ucfg.cfg.alg A
  refine (game23_hop_prob_le ucfg.cfg A2 b).trans
    ((add_le_add_left (add_le_add_left
      (mKey_listOwCpa_prob_le ucfg.cfg.seededPke (game23OwCpaAdversary ucfg.cfg A2 b)) _) _).trans ?_)
  simp only [A2, toGame2Adversary, game2Budget, game23OwCpaAdversary]
  exact le_of_eq (by ac_rfl)

/-- **Unified Game 3 → Game 4 hop (`unified_game34_hop_prob_le`).** Directly wires
`toGame2Adversary` into `Game234.game34_hop_prob_le` (`genSecret` XOF + one-shot `M`-block +
`1`-block seeded MLWR). -/
theorem unified_game34_hop_prob_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame3Dist ucfg A b) (unifiedGame4Dist ucfg A b) ≤
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) :=
  game34_hop_prob_le ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b

end UnifiedGames

section UnifiedInternals

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}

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
  | 0, _, _, _, _, cont => by
    ext b; rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single Fin.elim0]
    · simp [uniform_apply]; rfl
    · intro f _ hf; exact absurd (funext fun i => Fin.elim0 i) hf
    · intro h; exact absurd (Finset.mem_univ _) h
  | m + 1, pks, hinj, log, hdisj, cont => by
    have hinjInit : Function.Injective (Fin.init pks) := fun _ _ h => Fin.castSucc_injective m (hinj h)
    have hbind : (queryPubPkhFin (m + 1) pks >>= cont) =
        .query .H_pk (pks (Fin.last m)) fun pkhLast =>
          queryPubPkhFin m (Fin.init pks) >>= fun pkhInit =>
            cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) := by
      dsimp only [queryPubPkhFin, Bind.bind, MultiOracleComp.bind]; congr 1; funext pkhLast
      have hassoc : ∀ (c : MultiOracleComp (xiphosOracleSpec T) (Fin m → T.PkHash))
          (f : (Fin m → T.PkHash) → Fin (m + 1) → T.PkHash)
          (g : (Fin (m + 1) → T.PkHash) → MultiOracleComp (xiphosOracleSpec T) Bool),
          (c.bind fun x => MultiOracleComp.pure (f x)).bind g = c.bind fun x => g (f x) := by
        intro c f g; induction c with
        | pure _ => rfl
        | query _ _ _ ih => dsimp only [MultiOracleComp.bind]; congr 1; funext r; exact ih r
      exact hassoc _ _ _
    rw [hbind]; simp only [MultiOracleComp.runRandom, hdisj (Fin.last m), PMF.map_bind]
    have hstep (pkhLast : T.PkHash) :
        (((queryPubPkhFin m (Fin.init pks) >>= fun pkhInit =>
            cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast)).runRandom
            (⟨⟨.H_pk, pks (Fin.last m)⟩, pkhLast⟩ :: log)).map Prod.fst) =
        (uniform (Fin m → T.PkHash)).bind fun pkhInit =>
          ((cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast)).runRandom
            (pkLog pks (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) ++ log)).map Prod.fst := by
      have hdisj' : ∀ j : Fin m,
          (⟨⟨.H_pk, pks (Fin.last m)⟩, pkhLast⟩ :: log).dlookup ⟨.H_pk, Fin.init pks j⟩ = none :=
        fun j => by
          have hne : (⟨.H_pk, Fin.init pks j⟩ : (xiphosOracleSpec T).Query) ≠
              ⟨.H_pk, pks (Fin.last m)⟩ := fun h =>
            (Fin.castSucc_lt_last j).ne (hinj (eq_of_heq (Sigma.mk.inj h).2))
          simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]; exact hdisj j.castSucc
      rw [queryPubPkhFin_runRandom_bind_eq m (Fin.init pks) hinjInit _ hdisj']
      refine congrArg _ (funext fun pkhInit => runRandom_fst_congr _ fun x => ?_)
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
    simp_rw [hstep]; rw [PMF.bind_comm]
    have hsnoc : ((uniform (Fin m → T.PkHash)).bind fun pkhInit =>
          (uniform T.PkHash).bind fun pkhLast =>
            ((cont (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast)).runRandom
              (pkLog pks (Fin.snoc (α := fun _ => T.PkHash) pkhInit pkhLast) ++ log)).map Prod.fst) =
        (((uniform (Fin m → T.PkHash)).bind fun pkhInit =>
          (uniform T.PkHash).map fun pkhLast => (pkhInit, pkhLast)).bind fun p =>
            ((cont (Fin.snoc (α := fun _ => T.PkHash) p.1 p.2)).runRandom
              (pkLog pks (Fin.snoc (α := fun _ => T.PkHash) p.1 p.2) ++ log)).map Prod.fst) := by
      simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hsnoc, ← uniform_fin_succ_split (M := m) (α := T.PkHash), PMF.bind_map]
    refine congrArg _ (funext fun pubPkh => ?_)
    have heq : Fin.snoc (α := fun _ => T.PkHash) (Fin.init pubPkh) (pubPkh (Fin.last m)) = pubPkh :=
      funext fun j => Fin.lastCases (by simp [Fin.snoc_last]) (fun _ => by simp [Fin.snoc_castSucc, Fin.init]) j
    dsimp only [Function.comp_def]; rw [heq]

/-- **Unified Game 1 equals `compileCcaGame1` on `game2Log`.** Running `toGame01Comp` from `[]`
samples `(pkhStar, rStar, cthStar, ssStar, kStar)` uniformly and builds a log lookup-equivalent to
`ucfg.cfg.game2Log`. -/
theorem unifiedGame1Dist_eq_game2Log {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    unifiedGame1Dist ucfg A b =
      ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform (Fin M → T.Seed)).bind fun rho =>
          let inst : MLWRInstance T.Seed Sample M :=
            (rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
          (uniform T.Msg).bind fun mStar =>
            (uniform T.FoRand).bind fun rStar =>
              let ctRaw := ucfg.cfg.seededPke.encrypt (inst.1 ucfg.cfg.challengeIdx)
                (inst.2 ucfg.cfg.challengeIdx) (ucfg.cfg.genSecret rStar) mStar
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
  have hinner (unpubSeed : T.Seed) :
      ((toGame01Comp ucfg s rho unpubSeed mStar b A).runRandom []).map Prod.fst =
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.FoRand).bind fun rStar =>
            let inst : MLWRInstance T.Seed Sample M :=
              (rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
            let ctRaw := ucfg.cfg.seededPke.encrypt (inst.1 ucfg.cfg.challengeIdx)
              (inst.2 ucfg.cfg.challengeIdx) (ucfg.cfg.genSecret rStar) mStar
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
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        congrArg _ (funext fun _ => runRandom_fst_congr _ fun ⟨i, t⟩ => ?_)))))
    have hpkEq : ucfg.cfg.encodePk (rho ucfg.cfg.challengeIdx)
        (ucfg.cfg.seededPke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s) =
        ucfg.cfg.alg.derivePk s (rho ucfg.cfg.challengeIdx) :=
      ucfg.encodePk_roundProd s (rho ucfg.cfg.challengeIdx)
    cases i with
    | H_pk =>
      simp only [Game234Config.game2Log, Game234Config.game25Log, Game234Config.pubLog]
      rw [hpkEq]
      by_cases ht : ucfg.cfg.alg.derivePk s (rho ucfg.cfg.challengeIdx) = t
      · subst ht; simp [List.dlookup]
      · simp [List.dlookup, ht]
    | _ =>
      simp [Game234Config.game2Log, Game234Config.game25Log, Game234Config.pubLog,
        List.dlookup, hpkEq]
  simp_rw [hinner]
  refine (bind_sink2 (uniform T.Seed) (uniform T.PkHash) (uniform T.FoRand) _).trans ?_
  rw [PMF.bind_comm (uniform T.PkHash) (uniform T.FoRand)]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => bind_sink3 _ _ _ _ _))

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

/-- `guardCtStarTrack` extends `acc` by at most `qD` elements on every support outcome. -/
private theorem guardCtStarTrack_spec {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) {acc L : List T.AeadCt} {hit hit' out : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar A acc hit)).runRandom log).support) :
    acc ⊆ L ∧ L.length ≤ acc.length + qD := by
  induction hq generalizing acc hit log with
  | pure _ _ _ =>
    simp only [guardCtStarTrack, compileCcaGame1SkipChalFo, MultiOracleComp.runRandom] at h
    exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).1).2).1 ▸
      ⟨List.Subset.refl _, Nat.le_add_right _ _⟩
  | roQuery _ ih =>
    rw [guardCtStarTrack_roQuery, compileCcaGame1SkipChalFo] at h
    exact ih _ (runRandom_query_step h).choose_spec.choose_spec.1
  | @decQuery dq _ _ _ _ ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h
      obtain ⟨hsub, hle⟩ := ih .botStage1 h
      split_ifs at hsub hle
      · exact ⟨List.Subset.trans (List.subset_cons_self _ _) hsub, by simp_all; omega⟩
      · exact ⟨hsub, by omega⟩
    · simp only [hct, ↓reduceIte, compileCcaGame1SkipChalFo,
        show dq ≠ challenge from fun heq => hct (congrArg DecapQuery.ctX heq)] at h
      rw [runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq)] at h
      obtain ⟨⟨dout, _⟩, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨hsub, hle⟩ := ih dout h2; exact ⟨hsub, by omega⟩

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
    L.length ≤ acc.length + qD :=
  (guardCtStarTrack_spec alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar hq h).2

private theorem guardCtStarTrack_acc_subset {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (challengeIdx : Fin M) (mStar : T.Msg)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) {acc L : List T.AeadCt} {hit hit' out : Bool}
    {log log' : (xiphosOracleSpec T).Log}
    (h : ((out, L, hit'), log') ∈
      ((compileCcaGame1SkipChalFo alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar
        (guardCtStarTrack challenge mStar A acc hit)).runRandom log).support) :
    acc ⊆ L :=
  (guardCtStarTrack_spec alg s pubKeys unpubSeed ivkC challenge challengeIdx mStar hq h).1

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
  refine (ENNReal.tsum_le_tsum fun kEnc => ?_).trans ((PMF.toOuterMeasure_apply ..).symm.le.trans hAead)
  cases ha : alg.aeadDecrypt kEnc c with
  | none => simp [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
  | some pt =>
    rw [Set.indicator_of_mem (show kEnc ∈ {k | (alg.aeadDecrypt k c).isSome} by simp [ha])]
    exact (mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _)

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
      exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _) (pmf_toOuterMeasure_le_one _ _)
        (Or.inr ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, log'⟩ hsupp => by
          rw [hcomp2] at hsupp
          obtain ⟨_, _, h1, hrm, _, _⟩ := runRandom_query_step hsupp
          exact ⟨ec, ep, hne, hqEq ▸ List.mem_keys_of_mem (runRandom_log_subset h1 hrm)⟩))
    · rw [hcomp2]; simp only [compileCcaGame1, MultiOracleComp.runRandom]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r => exact ih r hpk hfo hct hss hkdf hnoKdf
      | none =>
        refine two_dirs_bind_le (uniform _) _ _ _ _ _ _ _ _ _ fun r _ => ?_
        have hpres {q : (xiphosOracleSpec T).Query} {v : (xiphosOracleSpec T).range q.1}
            (hq : log.dlookup q = some v) : (⟨⟨i, t⟩, r⟩ :: log).dlookup q = some v :=
          dlookup_cons_of_some hlook hq
        exact ih r (hpres hpk) (hpres hfo) (hpres hct) (hpres hss) (hpres hkdf)
          fun ⟨ec, ep, hne, hm⟩ => (List.mem_cons.mp hm).elim
            (fun h => hbadK ⟨ec, ep, hne, h.symm⟩) (fun h => hnoKdf ⟨ec, ep, hne, h⟩)
  | @decQuery dq k _ qD hk' ih =>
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
          simp only [hep, haeadNe, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          cases haeadDec : alg.aeadDecrypt kStar dq.aeadCt with
          | none =>
            rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq),
              show (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log =
                PMF.pure (.botStage1, log) by
                simp only [decapU12Game1Comp, hctQ, hep, hdec, MultiOracleComp.runRandom,
                  hct, hss, hkdf, haeadDec],
              PMF.pure_bind]
            have h := ih .botStage1 (acc := dq.aeadCt :: acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf
            rw [hcastD]
            exact ⟨h.1.trans (add_le_add le_rfl (le_add_right le_rfl)),
              h.2.trans (add_le_add le_rfl (le_add_right le_rfl))⟩
          | some _ =>
            exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _) (pmf_toOuterMeasure_le_one _ _)
              (Or.inl ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨⟨_, _, _⟩, _⟩ hsupp =>
                ⟨dq.aeadCt, guardCtStarTrack_acc_subset alg s pubKeys unpubSeed ivkC challenge
                  challengeIdx mStar (hk' .botStage1) hsupp List.mem_cons_self,
                  haeadNe, by simp [haeadDec]⟩))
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
          have hih := ih .botStage1 (acc := acc) (hit := hit) hpk hfo hct hss hkdf hnoKdf; rw [hcastD]
          exact ⟨(hdiff.1.trans (add_le_add hih.1 hbadDec)).trans_eq (by ac_rfl),
            (hih.2.trans (add_le_add (add_le_add (add_le_add
              (hdiff.2.trans (add_le_add le_rfl hbadDec)) le_rfl) le_rfl) le_rfl)).trans_eq (by ac_rfl)⟩
      · simp only [compileCcaGame1, hch, ↓reduceIte, guardCtStarTrack, hctQ,
          compileCcaGame1SkipChalFo]
        rw [runRandom_bind (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq),
          runRandom_bind (decapU12Game1CompSkipChalFo alg s pubKeys unpubSeed ivkC challengeIdx mStar dq),
          decapU12Game1Comp_eq_skipChalFo_on_game2Log alg s pubKeys unpubSeed ivkC challengeIdx
            mStar pkhStar rStar dq (by rwa [← hctEq]) log hpk hfo]
        refine two_dirs_bind_le _ _ _ _ _ _ _ _ _ _ fun y hy => ?_
        by_cases hk1 : HasOtherKdfSsHit (alg.kaAgree ivkC challenge.epk) challenge.epk ssStar y.2
        · obtain ⟨ec, ep, hne, hm⟩ := hk1
          exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _) (pmf_toOuterMeasure_le_one _ _)
            (Or.inr ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hsupp =>
              ⟨ec, ep, hne, mem_keys_of_runRandom_mem hsupp hm⟩))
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
    rw [guardCtStarTrack_roQuery, hRo, show chalHitUpdate mStar i t true = true by cases i <;> simp [chalHitUpdate]] at h
    exact ih _ (runRandom_query_step h).choose_spec.choose_spec.1
  | decQuery dq _ ih =>
    simp only [guardCtStarTrack] at h
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [hct, ↓reduceIte] at h; exact ih .botStage1 h
    · simp only [hct, ↓reduceIte] at h
      obtain ⟨dout, _, h2⟩ := hDec dq _ log _ _ h; exact ih dout h2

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
    have hnoA := not_mem_keys_step hnoFo (by intro h; cases h) hnewA
    by_cases hskip : m = mStar ∧ j = challengeIdx
    · rw [ite_eq_left hskip] at ha; simp only [MultiOracleComp.runRandom] at ha
      exact absurd ((Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp ha)).2 ▸ hnewFo) hnoA
    · rw [ite_eq_right hskip] at ha
      obtain ⟨_, lb, hb, -, hsubB, hnewB⟩ := runRandom_query_step ha
      have hlb := pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hb; subst hlb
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
    have hlc := pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hc; subst hlc
    have hnoB := not_mem_keys_step (not_mem_keys_step hnoFo (by intro h; cases h) hnewA)
      (by intro h; cases h) hnewB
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
    have hnoA := not_mem_keys_step hnoSs (by intro h; cases h) hnewA
    split_ifs at ha
    · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp ha)).2 ▸ hnoA
    · obtain ⟨_, lb, hb, -, -, hnewB⟩ := runRandom_query_step ha
      rw [pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hb]
      exact not_mem_keys_step hnoA (by intro h; cases h) hnewB
  | none =>
    rw [hfind] at hsupp; dsimp only at hsupp
    obtain ⟨_, _, _, lc, hc, -, hnotC, -⟩ := runRandom_prefix3_step hsupp
    rw [pure_if_checkNote_log_eq alg ivkC dq.epk pt _ hc]
    exact hnotC _ hnoSs (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)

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
  · subst hctCol; have hs := runRandom_log_subset h3
    exact Or.inl ⟨dq.ctX, challenge.ctX, cth, hneCt, hs (hsub3 (hsub2 hctMem)), hs (hsub123 hmemCt)⟩
  have hnoFo3 := not_mem_keys_step (not_mem_keys_step (not_mem_keys_step hnoFo
    (by intro h; cases h) hnew1) (by intro h; cases h) hnew2) (by intro h; cases h) hnew3
  have hnoSs3 := not_mem_keys_step (not_mem_keys_step (not_mem_keys_step hnoSs
    (by intro h; cases h) hnew1) (by intro h; cases h; exact hctCol rfl) hnew2)
    (by intro h; cases h) hnew3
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
      have hhitF : hit = false := by cases hit <;> [rfl; exact absurd (by cases i <;> simp [chalHitUpdate]) hup]
      have hno := hclean hhitF
      refine ⟨not_mem_keys_step hno.1 (fun heq => by
          cases i with
          | H_FO => obtain ⟨m, _⟩ := t; exact hup (by simp [chalHitUpdate, (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1.symm])
          | _ => cases heq) hnew1,
        not_mem_keys_step hno.2 (fun heq => by
          cases i with
          | H_ss => obtain ⟨m, _⟩ := t; exact hup (by simp [chalHitUpdate, (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1.symm])
          | _ => cases heq) hnew1⟩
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

private theorem guardCtStarTrack_bfo_step_le {ps pb p0 hb h0 bad q g : ℝ≥0∞}
    (i1 : ps ≤ p0 + h0 + bad + q) (i2 : p0 ≤ ps + h0 + bad + q)
    (f1 : pb ≤ p0 + g) (f2 : p0 ≤ pb + g) (fh : h0 ≤ hb + g) :
    ps ≤ pb + hb + bad + (q + (g + g)) ∧ pb ≤ ps + hb + bad + (q + (g + g)) :=
  ⟨(i1.trans (add_le_add (add_le_add (add_le_add f2 fh) le_rfl) le_rfl)).trans_eq (by ring),
   (f1.trans (add_le_add (i2.trans (add_le_add (add_le_add (add_le_add le_rfl fh) le_rfl) le_rfl)) le_rfl)).trans_eq (by ring)⟩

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
        exact ih r (dlookup_cons_of_some hlook hpk)
          (by simp only [List.dlookup, hneKey, ↓reduceDIte]; exact hfoNone)
  | @decQuery dq k _ qD _ ih =>
    have hcastD : ((qD + 1 : ℕ) : ℝ≥0∞) * (2 * γ) = (qD : ℝ≥0∞) * (2 * γ) + (γ + γ) := by
      push_cast; ring
    by_cases hct : dq.ctX = challenge.ctX
    · simp only [guardCtStarTrack, hct, ↓reduceIte]
      have h := ih .botStage1
        (acc := if dq.epk = challenge.epk ∧ dq.aeadCt ≠ challenge.aeadCt then dq.aeadCt :: acc else acc)
        (hit := hit) hpk hfoNone; rw [hcastD]
      exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
        h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
    · have hne : dq ≠ challenge := fun heq => hct (congrArg DecapQuery.ctX heq)
      simp only [guardCtStarTrack, hct, ↓reduceIte, compileCcaGame1SkipChalFo, compileCcaGame1, hne]
      let m := alg.pkeDecrypt s dq.ctX
      let pref : MultiOracleComp (xiphosOracleSpec T) T.AeadKey :=
        .query .H_ct dq.ctX fun cth =>
        .query .H_ss (m, cth) fun ssX =>
        .query .H_KDF (alg.kaAgree ivkC dq.epk, dq.epk, ssX) .pure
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
        obtain ⟨_, _, _, _, hc, -, hnot, -⟩ := runRandom_prefix3_step hs
        rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hc)).2, List.dlookup_eq_none]
        exact hnot _ (List.dlookup_eq_none.mp hfoNone) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h)
      cases alg.aeadDecrypt kEnc dq.aeadCt with
      | none =>
        have h := ih .botStage1 (acc := acc) (hit := hit) hpk1 hfo1; rw [hcastD]
        exact ⟨h.1.trans (by rw [← add_assoc]; exact le_add_right le_rfl),
          h.2.trans (by rw [← add_assoc]; exact le_add_right le_rfl)⟩
      | some pt =>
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
          · have hbad2 := hbadS y.1 y.2 hy (by by_contra hnot; exact hfo2 (List.dlookup_eq_none.mpr hnot))
            exact two_dirs_of_bad_eq_one (pmf_toOuterMeasure_le_one _ _) (pmf_toOuterMeasure_le_one _ _)
              (Or.inr ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hsupp =>
                hbad2.imp (hasCollision_mono (runRandom_log_subset hsupp))
                  fun ⟨t, ht⟩ => ⟨t, runRandom_log_subset hsupp ht⟩))
        have hnoFo1 := List.dlookup_eq_none.mp hfo1
        have hmemPk1 := List.of_mem_dlookup hpk1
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
            let Bfo : MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
              .query .H_FO (mStar, pkhStar) fun rPrime =>
                if dq.ctX = alg.pkeEncrypt rPrime (pubKeys j).2 mStar then
                  match alg.checkNote ivkC dq.epk pt with
                  | none => .pure .botStage2 | some n => .pure (.note n)
                else .pure .botStage1
            have hBfoBad : (Bfo.runRandom l1).toOuterMeasure {y | y.1 ≠ U12Outcome.botStage1} ≤ γ := by
              simp only [Bfo, MultiOracleComp.runRandom, hfo1]; rw [PMF.toOuterMeasure_bind_apply]
              refine (ENNReal.tsum_le_tsum fun rPrime => ?_).trans
                ((PMF.toOuterMeasure_apply ..).symm.le.trans (hSpread (pubKeys j).2 mStar dq.ctX))
              by_cases hr : alg.pkeEncrypt rPrime (pubKeys j).2 mStar = dq.ctX
              · rw [Set.indicator_of_mem (show rPrime ∈ {r | alg.pkeEncrypt r (pubKeys j).2 mStar = dq.ctX} from hr)]
                exact (mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _)
              · rw [ite_eq_right (Ne.symm hr)]
                simp [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
            have hdiff := runRandom_bind_diff_le Bfo .botStage1
              (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                (guardCtStarTrack challenge mStar (k out) acc hit)) l1
            have e1 := (hdiff E).1.trans (add_le_add le_rfl hBfoBad)
            have e2 := (hdiff E).2.trans (add_le_add le_rfl hBfoBad)
            have h2 := (hdiff {p | p.2.2 = true}).2.trans (add_le_add le_rfl hBfoBad)
            have hih := ih .botStage1 (acc := acc) (hit := hit) hpk1 hfo1
            simp only [Bfo, Bind.bind, MultiOracleComp.bind, MultiOracleComp.runRandom, hfo1,
              Set.mem_ofPred_eq] at hih e1 e2 h2 ⊢
            rw [hcastD]; exact guardCtStarTrack_bfo_step_le hih.1 hih.2 e1 e2 h2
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
      obtain ⟨_, _, kEnc, l3, h3, -, -, hfrom⟩ := runRandom_prefix3_step hsim
      have hy2 : y.2 = l3 := by
        cases ha : alg.aeadDecrypt kEnc dq.aeadCt with
        | none => rw [ha] at h3; exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
        | some pt => rw [ha] at h3; exact pure_if_checkNote_log_eq alg ivkC dq.epk pt _ h3
      rcases hfrom _ (List.of_mem_dlookup (hy2 ▸ hl)) with h | h | h | h
      · exact h
      · cases h
      · cases h
      · cases h
  cases h0 : log.dlookup ⟨.H_FO, (m', pkh')⟩ with
  | none => exact absurd (List.mem_keys_of_mem hmem0) (List.dlookup_eq_none.mp h0)
  | some r0 =>
    exact (Option.some.inj ((dlookup_of_runRandom_support hy h0).symm.trans hl)) ▸ hsyncFo.2 m' pkh' r0 h0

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
    cases i with
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      simp only [guardCtStar, compileCcaGame2, MultiOracleComp.runRandom]
      rw [Function.update_of_ne (by decide)]
      cases log.dlookup ⟨_, t⟩ with
      | some r => exact ih r hsyncFo hnoMatch
      | none =>
        simp only [PMF.map_bind]
        refine pmfDist_bind_const_le _ _ _ fun r => ih r
          ⟨fun m' pkh' r' hm => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm),
            fun m' pkh' r' hl => hsyncFo.2 m' pkh' r' (by
              have hne : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) ≠ ⟨_, t⟩ :=
                fun h => absurd (Sigma.mk.inj h).1 (by decide)
              simp only [List.dlookup, Ne.symm hne, ↓reduceDIte] at hl; exact hl)⟩ hnoMatch
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [guardCtStar, compileCcaGame2, MultiOracleComp.runRandom, Function.update_self]
      cases hlook : log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r =>
        refine (ih r
          ⟨fun m' pkh' r' hm => (List.mem_cons.mp hm).elim
              (fun h => by cases h; exact List.of_mem_dlookup hlook) (hsyncFo.1 m' pkh' r'),
            fun m' pkh' r' hl => List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
          fun j m' r' hm => (List.mem_cons.mp hm).elim
            (fun h => by
              have h1 : m' = m ∧ pubPkh j = pkh ∧ r' = r := by simpa using h
              rw [h1.1, h1.2.2]; exact hnoMatch j m r (h1.2.1 ▸ hsyncFo.2 m pkh r hlook))
            (hnoMatch j m' r')).trans ?_; gcongr; exact_mod_cast Nat.le_succ _
      | none =>
        simp only [PMF.map_bind]
        let B : Set T.FoRand :=
          {r | ∃ j : Fin M, pubPkh j = pkh ∧ alg.pkeEncrypt r (pubKeys j).2 m = challenge.ctX}
        have hB : (uniform T.FoRand).toOuterMeasure B ≤ γ := by
          by_cases hex : ∃ j : Fin M, pubPkh j = pkh
          · obtain ⟨j₀, hj₀⟩ := hex
            exact ((uniform T.FoRand).toOuterMeasure.mono
              (s₁ := B) (s₂ := {r | alg.pkeEncrypt r (pubKeys j₀).2 m = challenge.ctX})
              fun r ⟨j, hj, hct⟩ => by
                rwa [← hinjPkh (hj.trans hj₀.symm)]).trans (hSpread (pubKeys j₀).2 m challenge.ctX)
          · have hB0 : B = ∅ := Set.eq_empty_of_forall_notMem fun r hr => by
              obtain ⟨j, hj, _⟩ := hr; exact hex ⟨j, hj⟩
            rw [hB0]; simp
        refine (pmfDist_bind_split_le (uniform T.FoRand) _ _ B (ε := (qRO .H_FO : ℝ≥0∞) * γ)
          fun r hr => ih r
            ⟨fun m' pkh' r' hm => (List.mem_cons.mp hm).elim (fun h => by cases h; exact List.mem_cons_self)
                (fun hm' => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm')),
              fun m' pkh' r' hl => by
                by_cases heq : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) = ⟨.H_FO, (m, pkh)⟩
                · cases heq; rw [List.dlookup_cons_eq] at hl; rw [Option.some.inj hl]; exact List.mem_cons_self
                · simp only [List.dlookup, Ne.symm heq, ↓reduceDIte] at hl
                  exact List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
            fun j m' r' hm => (List.mem_cons.mp hm).elim
              (fun h hct => by
                have h1 : m' = m ∧ pubPkh j = pkh ∧ r' = r := by simpa using h
                rw [h1.1, h1.2.2] at hct; exact hr ⟨j, h1.2.1, hct⟩)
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
    · refine (pmf_toOuterMeasure_le_one _ _).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_).symm
      rintro ⟨_, _⟩ hsupp
      cases i with
      | H_FO | H_ss =>
        obtain ⟨m, _⟩ := t; simp only [compileCcaGame2] at hsupp
        obtain ⟨_, _, h1, hrm, _, _⟩ := runRandom_query_step hsupp
        simp only [chalHitUpdate, Bool.false_or, decide_eq_true_eq] at hup; subst hup
        exact List.mem_filterMap.mpr ⟨_, List.mem_keys_of_mem (runRandom_log_subset h1 hrm), rfl⟩
      | _ => simp [chalHitUpdate] at hup
    · rw [detectDirectChalHit_roQuery, Bool.eq_false_iff.mpr hup]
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
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) : AeadIntCtxtAdversary T.AeadCt where
  forge cStar :=
    ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform (Fin M → T.Seed)).bind fun rho =>
        let inst : MLWRInstance T.Seed Sample M :=
          (rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
        (uniform T.Msg).bind fun mStar =>
          (uniform T.FoRand).bind fun rStar =>
            let ctRaw := ucfg.cfg.seededPke.encrypt (inst.1 ucfg.cfg.challengeIdx)
              (inst.2 ucfg.cfg.challengeIdx) (ucfg.cfg.genSecret rStar) mStar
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
    iterate 7 obtain ⟨_, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨_, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
    simpa only [List.length_nil, zero_add] using
      guardCtStarTrack_len_le _ _ _ _ _ _ _ _ (A.queryBound _) hsupp

/-- Explicit `M`-key list-OW-CPA adversary extracted from the guarded `toGuardedGame2Adversary`
running on `pubLog` (with at most `A.qRO .H_FO + A.qRO .H_ss + A.qD` candidate guesses, zero
factor-of-`M` loss via `MLWR.mKey_listOwCpa_prob_le`). -/
noncomputable def unifiedGuardOwCpaAdversary
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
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
    obtain ⟨pkhStar, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨cthStar, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨kStar, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨⟨_, log'⟩, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
    have hcnt (i : XiphosOracleId) := log_count_le_of_mem_support_runRandom
      ((toGuardedGame2Adversary ucfg.cfg.alg A).queryBound _) hsupp i
    have hFO := hcnt .H_FO; have hSS := hcnt .H_ss
    have h0 (i : XiphosOracleId) (hi : i = .H_FO ∨ i = .H_ss) :
        (ucfg.cfg.pubLog inst ctRaw pkhStar cthStar).count i = 0 := by
      rcases hi with rfl | rfl <;> simp [Game234Config.pubLog, OracleSpec.Log.count]
    rw [h0 .H_FO (Or.inl rfl), zero_add] at hFO; rw [h0 .H_ss (Or.inr rfl), zero_add] at hSS
    simp only [toGuardedGame2Adversary, toGuardedUnifiedAdversary, toGame2Adversary, game2Budget] at hFO hSS
    exact (game23ExtractMessages_length_le log').trans (by omega)

/-- XOF `genSecret` distinguisher for the guarded OW-CPA hop in `unified_prHitRe_le`: separates
`(uniform T.FoRand).map ucfg.cfg.genSecret` from `ucfg.cfg.pke.encSecretDist`. -/
noncomputable def unifiedGuardGenSecretDist
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) : EncSecret → PMF Bool :=
  fun s' =>
    (mlwrRealDist ucfg.cfg.seededPke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        let ctRaw := ucfg.cfg.seededPke.encrypt (inst.1 ucfg.cfg.challengeIdx)
          (inst.2 ucfg.cfg.challengeIdx) s' mStar
        ((unifiedGuardOwCpaAdversary ucfg A b).guess inst ctRaw).map fun L => decide (mStar ∈ L)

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
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M) : PMF (UnifiedState T M) :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (uniform T.Seed).map fun unpubSeed =>
                  ⟨s, rho, mStar, rStar, pkhStar, cthStar, kStar, unpubSeed⟩

private def UnifiedState.inst (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : MLWRInstance T.Seed Sample M :=
  (x.rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (x.rho j) x.s)

private def UnifiedState.ctRaw (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : CtU × CtTag :=
  ucfg.cfg.seededPke.encrypt (x.rho ucfg.cfg.challengeIdx)
    (ucfg.cfg.seededPke.keyCfg.roundProd (x.rho ucfg.cfg.challengeIdx) x.s)
    (ucfg.cfg.genSecret x.rStar) x.mStar

private def UnifiedState.view (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) : PublicView T M :=
  ucfg.cfg.toPublicView (x.inst ucfg) (x.ctRaw ucfg)
    (ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b))

private def UnifiedState.pubKeys (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) : Fin M → T.Div × T.Pk :=
  fun j => (ucfg.cfg.diversifiers j, (x.view ucfg b).pubKeys j)

private def UnifiedState.logPub (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.pubLog (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar

private def UnifiedState.log25 (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) (ssStar : T.SharedSecret) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.game25Log (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar ssStar x.kStar

private def UnifiedState.log2 (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) (ssStar : T.SharedSecret) : (xiphosOracleSpec T).Log :=
  ucfg.cfg.game2Log (x.inst ucfg) (x.ctRaw ucfg) x.pkhStar x.cthStar x.mStar x.rStar ssStar x.kStar

private def UnifiedState.Kmsg (x : UnifiedState T M) : Set (xiphosOracleSpec T).Query :=
  {⟨.H_FO, (x.mStar, x.pkhStar)⟩, ⟨.H_ss, (x.mStar, x.cthStar)⟩}

private def UnifiedState.Kkdf (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (ssStar : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
  {⟨.H_KDF, (ucfg.cfg.challengeEcdhSS, ucfg.cfg.epkStar, ssStar)⟩}

private def UnifiedState.trComp (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) (x : UnifiedState T M) :
    MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
  let v := x.view ucfg b
  compileCcaGame1SkipChalFo ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
    v.challenge ucfg.cfg.challengeIdx x.mStar (guardCtStarTrack v.challenge x.mStar (A.run v) [] false)

private def UnifiedState.reComp (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) (x : UnifiedState T M) :
    MultiOracleComp (xiphosOracleSpec T) (Bool × List T.AeadCt × Bool) :=
  let v := x.view ucfg b
  compileCcaGame1 ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
    v.challenge (guardCtStarTrack v.challenge x.mStar (A.run v) [] false)

private abbrev UnifiedState.badLogSet
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : Set ((Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log) :=
  {y | y.2.HasCollision .H_pk ∨ ∃ t, ⟨⟨.H_div, t⟩, x.rho ucfg.cfg.challengeIdx⟩ ∈ y.2}

private noncomputable abbrev u12Err {T : XiphosTypes} (M : ℕ) (qRO : XiphosOracleId → ℕ) (qD : ℕ)
    (δ_DFR γ ε_aead : ℝ≥0∞) : ℝ≥0∞ :=
  (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed + (qRO .H_FO : ℝ≥0∞) * δ_DFR +
  (qD : ℝ≥0∞) * (ε_aead + ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
    ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
    (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)

private noncomputable abbrev expState
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (f : UnifiedState T M → ℝ≥0∞) : ℝ≥0∞ := ∑' x, (unifiedStateDist ucfg) x * f x

private theorem UnifiedState.trComp_queryBound
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) (x : UnifiedState T M) :
    (x.trComp ucfg A b).QueryBound (ccaGame1Budget A.qRO A.qD) :=
  compileCcaGame1SkipChalFo_queryBound ucfg.cfg.alg x.s (x.pubKeys ucfg b)
    x.unpubSeed ucfg.cfg.ivkC (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar
    (guardCtStarTrack_queryBound _ _ (A.queryBound _) [] false)

private theorem UnifiedState.logPub_nodupKeys
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (x : UnifiedState T M) : (x.logPub ucfg).NodupKeys := by
  simp [UnifiedState.logPub, Game234Config.pubLog, List.NodupKeys, List.keys]

private theorem UnifiedState.pubKeys_snd_eq
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) (j : Fin M) :
    (x.pubKeys ucfg b j).2 = ucfg.cfg.alg.derivePk x.s (x.rho j) :=
  ucfg.encodePk_roundProd x.s (x.rho j)

private theorem UnifiedState.ctX_eq
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (b : Bool) (x : UnifiedState T M) :
    (x.view ucfg b).challenge.ctX =
      ucfg.cfg.alg.pkeEncrypt x.rStar (x.pubKeys ucfg b ucfg.cfg.challengeIdx).2 x.mStar := by
  rw [x.pubKeys_snd_eq]; exact ucfg.encodeCt_encrypt x.s (x.rho ucfg.cfg.challengeIdx) x.rStar x.mStar

private theorem unifiedStateDist_badRho_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M) :
    (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed := by
  have hmapEq : (unifiedStateDist ucfg).map UnifiedState.rho = uniform (Fin M → T.Seed) := by
    simp [unifiedStateDist, PMF.map, PMF.bind_bind, PMF.bind_pure, PMF.bind_const]
  rw [show (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} =
      (uniform (Fin M → T.Seed)).toOuterMeasure {rho | ¬ Function.Injective rho} by
    rw [← hmapEq, PMF.toOuterMeasure_map_apply]; rfl]
  exact uniform_not_injective_le (M := M) (α := T.Seed)

private theorem unifiedStateDist_badDfr_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR) :
    (unifiedStateDist ucfg).toOuterMeasure
      {x | ucfg.cfg.alg.pkeDecrypt x.s
        (ucfg.cfg.alg.pkeEncrypt x.rStar (ucfg.cfg.alg.derivePk x.s (x.rho ucfg.cfg.challengeIdx))
          x.mStar) ≠ x.mStar} ≤ δ_DFR := by
  let proj (x : UnifiedState T M) := (x.s, x.rho, x.mStar, x.rStar)
  have hmapEq : (unifiedStateDist ucfg).map proj =
      ucfg.cfg.pke.keyCfg.secretDist.bind fun s => (uniform (Fin M → T.Seed)).bind fun rho =>
        (uniform T.Msg).bind fun mStar => (uniform T.FoRand).map fun rStar => (s, rho, mStar, rStar) := by
    dsimp only [unifiedStateDist, proj]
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
  have hper (s : T.SecretVec) (rho : Fin M → T.Seed) (mStar : T.Msg) :
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s
          (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s (rho ucfg.cfg.challengeIdx)) mStar) ≠
          mStar} ≤
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) :=
    pke_fail_prob_le_maxKeyDfr ucfg.cfg.alg s
      (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j)))
      ucfg.cfg.challengeIdx mStar
  refine (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (ENNReal.tsum_le_tsum fun rho =>
    mul_le_mul_right ((ENNReal.tsum_le_tsum fun mStar => mul_le_mul_right (by
      rw [PMF.toOuterMeasure_map_apply]; exact hper s rho mStar) _).trans_eq
      (pmf_tsum_mul_const _ _)) _) _).trans hDFR

private theorem unified_stateDist_swap_bind {β : Type*}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (f : UnifiedState T M → PMF β) :
    (unifiedStateDist ucfg).bind f =
    ucfg.cfg.pke.keyCfg.secretDist.bind fun s => (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar => (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar => (uniform T.Seed).bind fun unpubSeed =>
            f ⟨s, rho, mStar, rStar, pkhStar, cthStar, kStar, unpubSeed⟩ := by
  dsimp only [unifiedStateDist]; simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => congrArg _ (funext fun _ => swap_pkh_cth_aead _))))

private theorem game3Dist_eq_stateBind
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : Game2Adversary T M) (b : Bool) :
    game3Dist ucfg.cfg B b = (unifiedStateDist ucfg).bind fun x =>
      ((B.run (x.view ucfg b)).runRandom (x.logPub ucfg)).map Prod.fst := by
  rw [unified_stateDist_swap_bind]
  dsimp only [game3Dist, mlwrRealDist, UnifiedState.view, UnifiedState.logPub,
    UnifiedState.inst, UnifiedState.ctRaw]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => congrArg _ (funext fun _ => swap_pkh_cth_aead _))))

private theorem unified_pubLog_game1_to_game3_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ c, (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool)
    (wrap : T.Msg → DecapQuery T → CcaAdversary T Bool → CcaAdversary T Bool)
    (hwrapQB : ∀ mStar ch X {qRO qD}, CcaQueryBound X qRO qD → CcaQueryBound (wrap mStar ch X) qRO qD) :
    pmfDist
      ((unifiedStateDist ucfg).bind fun x => let v := x.view ucfg b
        ((compileCcaGame1 ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
          v.challenge (wrap x.mStar v.challenge (A.run v))).runRandom (x.logPub ucfg)).map Prod.fst)
      ((unifiedStateDist ucfg).bind fun x => let v := x.view ucfg b; let pk := x.pubKeys ucfg b
        ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
          compileCcaGame2 ucfg.cfg.alg pk pubPkh ucfg.cfg.ivkC v.challenge
            (wrap x.mStar v.challenge (A.run v)) []).runRandom (x.logPub ucfg)).map Prod.fst) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead := by
  let u12Base : ℝ≥0∞ :=
    (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
    (A.qD : ℝ≥0∞) * (ε_aead + ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
      ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
  rw [unified_stateDist_swap_bind, unified_stateDist_swap_bind]
  dsimp only [UnifiedState.view, UnifiedState.pubKeys, UnifiedState.logPub,
    UnifiedState.inst, UnifiedState.ctRaw]
  refine (pmfDist_bind_le' _ _ _ (fun s =>
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12Base +
      (A.qRO .H_FO : ℝ≥0∞) * ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))))
    fun s _ => ?_).trans ?_
  · refine (pmfDist_bind_split_sum_le (uniform (Fin M → T.Seed)) _ _
      {rho | ¬ Function.Injective rho}
      (fun rho => (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12Base +
        (A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))))
      fun rho _ hrho =>
        pmfDist_bind_const_le _ _ _ fun mStar =>
          pmfDist_bind_const_le _ _ _ fun rStar =>
            pmfDist_bind_const_le _ _ _ fun kStar => by
              have hinjPk : Function.Injective fun j =>
                  (ucfg.cfg.diversifiers j,
                    ucfg.cfg.encodePk (rho j) (ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)).2 := by
                intro j₁ j₂ h; dsimp only at h
                have h1 := ucfg.encodePk_roundProd s (rho j₁)
                have h2 := ucfg.encodePk_roundProd s (rho j₂)
                change ucfg.cfg.encodePk (rho j₁) (ucfg.cfg.pke.keyCfg.roundProd (ucfg.cfg.genMat (rho j₁)) s) =
                  ucfg.cfg.encodePk (rho j₂) (ucfg.cfg.pke.keyCfg.roundProd (ucfg.cfg.genMat (rho j₂)) s) at h
                rw [h1, h2] at h
                exact not_not.mp hrho (ucfg.cfg.alg.derivePk_injective s h)
              let inst := (rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
              let ctRaw := ucfg.cfg.seededPke.encrypt (rho ucfg.cfg.challengeIdx)
                (ucfg.cfg.seededPke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s)
                (ucfg.cfg.genSecret rStar) mStar
              let v := ucfg.cfg.toPublicView inst ctRaw
                (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b))
              let pks : Fin M → T.Div × T.Pk := fun j => (ucfg.cfg.diversifiers j, v.pubKeys j)
              have hdrop :
                  ((uniform T.PkHash).bind fun pkhStar => (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.Seed).bind fun _ =>
                      ((queryPubPkhFin M (fun j => (pks j).2) >>= fun pubPkh =>
                        compileCcaGame2 ucfg.cfg.alg pks pubPkh ucfg.cfg.ivkC v.challenge
                          (wrap mStar v.challenge (A.run v)) []).runRandom
                        (ucfg.cfg.pubLog inst ctRaw pkhStar cthStar)).map Prod.fst) =
                  ((uniform T.PkHash).bind fun pkhStar => (uniform T.CtHash).bind fun cthStar =>
                    ((queryPubPkhFin M (fun j => (pks j).2) >>= fun pubPkh =>
                      compileCcaGame2 ucfg.cfg.alg pks pubPkh ucfg.cfg.ivkC v.challenge
                        (wrap mStar v.challenge (A.run v)) []).runRandom
                      (ucfg.cfg.pubLog inst ctRaw pkhStar cthStar)).map Prod.fst) :=
                congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.bind_const _ _))
              refine (le_of_eq (congrArg (pmfDist _) hdrop)).trans ?_
              have hpks_eq : pks = fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j)) :=
                funext fun j => Prod.ext rfl (ucfg.encodePk_roundProd s (rho j))
              refine (game1Dec_pubLog_to_game3_le ucfg.cfg.alg s pks hinjPk ucfg.cfg.ivkC _ _
                (fun j m => by
                  rw [hpks_eq]
                  exact pke_fail_prob_le_maxKeyDfr ucfg.cfg.alg s
                    (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) j m)
                hSpread hAead (hwrapQB mStar _ _ (A.queryBound _))).trans_eq ?_
              dsimp only [u12Base]; ac_rfl).trans ?_
    simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const_mul, pmf_tsum_mul_const]
    exact (add_le_add (uniform_not_injective_le (M := M) (α := T.Seed)) le_rfl).trans_eq (by ac_rfl)
  · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const_mul, pmf_tsum_mul_const]
    exact (add_le_add le_rfl (mul_le_mul_right hDFR _)).trans_eq
      (by dsimp only [u12Err, u12Base]; ac_rfl)

private theorem unified_prAnyKdfPub_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    ∑' x, (unifiedStateDist ucfg) x *
      ∑' ssStar : T.SharedSecret, (uniform T.SharedSecret) ssStar *
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ssStar)⟩ ∈ y.2.keys} ≤
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret :=
  (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (by
    simpa only [ccaGame1Budget] using runRandom_anyKdfSsHit_prob_le (x.trComp ucfg A b)
      (x.trComp_queryBound ucfg A b) (x.logPub ucfg)
      (by simp [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count])) _).trans_eq
    (pmf_tsum_mul_const _ _)

private theorem unified_prForgePub_eq
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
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
    simpa [HasForgeHit] using pmf_toOuterMeasure_eq_map_true
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)) fun y =>
        decide (∃ c' ∈ y.1.2.1, c' ≠ ucfg.cfg.alg.aeadEncrypt x.kStar (ucfg.cfg.challengePt b) ∧
          (ucfg.cfg.alg.aeadDecrypt x.kStar c').isSome)
  simp_rw [hpt]; change ((unifiedStateDist ucfg).bind _) true = aeadIntCtxtAdvantage _ _ _
  congr 1; rw [unified_stateDist_swap_bind]
  dsimp only [unifiedIntCtxtAdversary, UnifiedState.trComp, UnifiedState.logPub,
    UnifiedState.pubKeys, UnifiedState.view, UnifiedState.inst, UnifiedState.ctRaw]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact (congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => PMF.bind_comm _ _ _)))).trans
    ((congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.bind_comm _ _ _))).trans
      ((congrArg _ (funext fun _ => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)))

private theorem pubLog_noCol {T : XiphosTypes} (pk : T.Pk) (pkh : T.PkHash)
    (ct : T.Ct) (cth : T.CtHash) (i : XiphosOracleId) (hi : i = .H_pk ∨ i = .H_ct) :
    ¬ OracleSpec.Log.HasCollision
        ([⟨⟨.H_pk, pk⟩, pkh⟩, ⟨⟨.H_ct, ct⟩, cth⟩] : (xiphosOracleSpec T).Log) i := by
  rintro ⟨x1, x2, r, hne, h1, h2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases hi with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first
      | exact absurd (Sigma.mk.inj (Sigma.mk.inj h1).1).1 (by decide)
      | exact absurd (Sigma.mk.inj (Sigma.mk.inj h2).1).1 (by decide)
      | exact hne ((eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h1).1).2).trans
          (eq_of_heq (Sigma.mk.inj (Sigma.mk.inj h2).1).2).symm)

private theorem unified_prBadLogPub_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    expState ucfg (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg)) ≤
      ((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
      ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed :=
  (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (by
    have hcolPk := runRandom_collision_prob_le_of_init (x.trComp_queryBound ucfg A b) .H_pk
      (x.logPub_nodupKeys ucfg) (pubLog_noCol _ _ _ _ .H_pk (Or.inl rfl))
    simp only [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count, List.countP_cons,
      List.countP_nil, reduceCtorEq, decide_false, decide_true, zero_add, ccaGame1Budget] at hcolPk
    rw [← add_assoc] at hcolPk
    have hdiv := runRandom_single_target_hit_prob_le (log := x.logPub ucfg)
      (x.trComp_queryBound ucfg A b) .H_div (x.rho ucfg.cfg.challengeIdx) fun _ hm => by
        simp [UnifiedState.logPub, Game234Config.pubLog] at hm
    simp only [ccaGame1Budget] at hdiv
    exact (pmf_toOuterMeasure_union_le _ _ _).trans (add_le_add hcolPk hdiv)) _).trans_eq
    (pmf_tsum_mul_const _ _)

private theorem unified_prHitRe_le
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ c, (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    expState ucfg (fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead +
      (mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
          (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (unifiedGuardGenSecretDist ucfg A b) +
        ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) := by
  let wrap (mStar : T.Msg) (ch : DecapQuery T) (X : CcaAdversary T Bool) :=
    detectDirectChalHit mStar (guardCtStar ch X) false
  let D_hit_re : PMF Bool := (unifiedStateDist ucfg).bind fun x => let v := x.view ucfg b
    ((compileCcaGame1 ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC v.challenge
      (wrap x.mStar v.challenge (A.run v))).runRandom (x.logPub ucfg)).map Prod.fst
  let D_hit_g3 : PMF Bool := (unifiedStateDist ucfg).bind fun x =>
    let v := x.view ucfg b; let pk := x.pubKeys ucfg b
    ((queryPubPkhFin M (fun j => (pk j).2) >>= fun pubPkh =>
      compileCcaGame2 ucfg.cfg.alg pk pubPkh ucfg.cfg.ivkC v.challenge
        (wrap x.mStar v.challenge (A.run v)) []).runRandom (x.logPub ucfg)).map Prod.fst
  have hEqRe : expState ucfg (fun x =>
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) =
      D_hit_re true := by
    dsimp only [expState]
    simp_rw [fun x : UnifiedState T M =>
      pmf_toOuterMeasure_eq_map_true ((x.reComp ucfg A b).runRandom (x.logPub ucfg)) (fun y => y.1.2.2)]
    change ((unifiedStateDist ucfg).bind _) true = D_hit_re true
    congr 1; exact congrArg _ (funext fun _ => guardCtStarTrack_hit_map_eq _ _ _ _ _ _ _ _ [] false _)
  have hDistHit := unified_pubLog_game1_to_game3_le ucfg hDFR hSpread hAead A b wrap
    fun mStar _ _ _ _ hq => detectDirectChalHit_queryBound mStar (guardCtStar_queryBound _ hq) false
  have hG3HitOw : D_hit_g3 true ≤
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A b) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
    have hSeededGame :
        (((uniform T.FoRand).map ucfg.cfg.genSecret).bind (unifiedGuardGenSecretDist ucfg A b)) true =
        ((unifiedStateDist ucfg).bind fun x =>
          (((toGuardedGame2Adversary ucfg.cfg.alg A).run (x.view ucfg b)).runRandom (x.logPub ucfg)).map
            fun y => decide (x.mStar ∈ game23ExtractMessages y.2.keys)) true := by
      rw [unified_stateDist_swap_bind]
      unfold unifiedGuardGenSecretDist mlwrRealDist unifiedGuardOwCpaAdversary
      dsimp only [UnifiedState.view, UnifiedState.logPub, UnifiedState.inst, UnifiedState.ctRaw]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine congrArg (fun p : PMF Bool => p true) ?_
      rw [PMF.bind_comm (uniform T.FoRand) ucfg.cfg.seededPke.keyCfg.secretDist]
      exact congrArg _ (funext fun s =>
        (PMF.bind_comm (uniform T.FoRand) (uniform (Fin M → T.Seed)) _).trans
          (congrArg _ (funext fun rho =>
            (PMF.bind_comm (uniform T.FoRand) (uniform T.Msg) _).trans
              (congrArg _ (funext fun mStar => congrArg _ (funext fun rStar => by
                let g : T.AeadKey → T.PkHash → T.CtHash → PMF Bool := fun kStar pkhStar cthStar =>
                  (((toGuardedGame2Adversary ucfg.cfg.alg A).run
                    (ucfg.cfg.toPublicView (rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
                      (ucfg.cfg.seededPke.encrypt (rho ucfg.cfg.challengeIdx)
                        (ucfg.cfg.seededPke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s)
                        (ucfg.cfg.genSecret rStar) mStar)
                      (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b)))).runRandom
                    (ucfg.cfg.pubLog (rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
                      (ucfg.cfg.seededPke.encrypt (rho ucfg.cfg.challengeIdx)
                        (ucfg.cfg.seededPke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s)
                        (ucfg.cfg.genSecret rStar) mStar) pkhStar cthStar)).map
                    fun y => decide (mStar ∈ game23ExtractMessages y.2.keys)
                simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
                change (uniform T.PkHash).bind (fun pkhStar => (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.AeadKey).bind fun kStar => g kStar pkhStar cthStar) =
                  (uniform T.AeadKey).bind (fun kStar => (uniform T.PkHash).bind fun pkhStar =>
                    (uniform T.CtHash).bind fun cthStar =>
                      (uniform T.Seed).bind fun _ => g kStar pkhStar cthStar)
                simp_rw [PMF.bind_const]
                exact swap_pkh_cth_aead g))))))
    have hTargetEq :
        ucfg.cfg.pke.encSecretDist.bind (unifiedGuardGenSecretDist ucfg A b) =
        mKeyListOwCpaGame ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b) := by
      unfold mKeyListOwCpaGame unifiedGuardGenSecretDist
      change ucfg.cfg.pke.encSecretDist.bind (fun s' =>
        (mlwrRealDist ucfg.cfg.seededPke.keyCfg M).bind fun inst =>
          (uniform T.Msg).bind fun mStar =>
            ((unifiedGuardOwCpaAdversary ucfg A b).guess inst
              (ucfg.cfg.seededPke.encrypt (inst.1 ucfg.cfg.challengeIdx)
                (inst.2 ucfg.cfg.challengeIdx) s' mStar)).map fun L => decide (mStar ∈ L)) = _
      rw [PMF.bind_comm ucfg.cfg.pke.encSecretDist (mlwrRealDist _ M)]
      exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
    have hGenHop :
        (((uniform T.FoRand).map ucfg.cfg.genSecret).bind (unifiedGuardGenSecretDist ucfg A b)) true ≤
        (mKeyListOwCpaGame ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) true +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (unifiedGuardGenSecretDist ucfg A b) := by
      simpa only [hTargetEq, samplerDistAdvantage] using
        le_add_pmfDist
          (((uniform T.FoRand).map ucfg.cfg.genSecret).bind (unifiedGuardGenSecretDist ucfg A b))
          (ucfg.cfg.pke.encSecretDist.bind (unifiedGuardGenSecretDist ucfg A b))
    refine ((?_ : D_hit_g3 true ≤ _).trans (hGenHop.trans
      (add_le_add_left (mKey_listOwCpa_prob_le ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) _))).trans_eq
      (by simp only [unifiedGuardOwCpaAdversary]; ac_rfl)
    rw [hSeededGame]; dsimp only [D_hit_g3, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right ?_ _
    rw [← pmf_toOuterMeasure_eq_map_true, ← pmf_toOuterMeasure_eq_map_true]
    dsimp only [toGuardedGame2Adversary, toGuardedUnifiedAdversary, toGame2Adversary, toGame2Comp,
      wrap, Set.mem_ofPred_eq]; simp only [decide_eq_true_eq]
    rw [runRandom_bind (queryPubPkhFin M fun j => (x.pubKeys ucfg b j).2),
      runRandom_bind (queryPubPkhFin M (x.view ucfg b).pubKeys),
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    exact ENNReal.tsum_le_tsum fun ⟨pubPkh, l1⟩ =>
      mul_le_mul_right (detectDirectChalHit_game2_le_extract ucfg.cfg.alg (x.pubKeys ucfg b)
        pubPkh ucfg.cfg.ivkC (x.view ucfg b).challenge x.mStar
        (guardCtStar (x.view ucfg b).challenge (A.run (x.view ucfg b))) [] l1) _
  rw [hEqRe]
  exact (tsub_le_iff_left.mp (le_max_left _ _)).trans ((add_le_add hG3HitOw hDistHit).trans_eq (by ac_rfl))

private theorem unified_prKmsgPub_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M) {γ : ℝ≥0∞}
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    expState ucfg (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      2 * expState ucfg (fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
      2 * expState ucfg (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg)) +
      2 * ((A.qD : ℝ≥0∞) * γ) + ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash := by
  have hstep (x : UnifiedState T M) (hinjRho : Function.Injective x.rho) :
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ≤
        2 * ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
        2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg) +
        2 * ((A.qD : ℝ≥0∞) * γ) + ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash := by
    let P := (x.trComp ucfg A b).runRandom (x.logPub ucfg)
    have hsplit : P.toOuterMeasure {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys} ≤
        P.toOuterMeasure {y | y.1.2.2 = true} + P.toOuterMeasure {y | y.2.HasCollision .H_ct} +
        P.toOuterMeasure (x.badLogSet ucfg) := by
      rw [pmf_toOuterMeasure_inter_support P]
      refine (P.toOuterMeasure.mono ?_).trans
        ((pmf_toOuterMeasure_union_le P _ _).trans (add_le_add (pmf_toOuterMeasure_union_le P _ _) le_rfl))
      rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨q, hq, hqm⟩, hsupp⟩
      rcases guardCtStarTrack_skipChalFo_chalMsgHit_cases ucfg.cfg.alg x.s x.rho hinjRho
          (x.pubKeys ucfg b) (x.pubKeys_snd_eq ucfg b) x.unpubSeed ucfg.cfg.ivkC
          (x.view ucfg b).challenge ucfg.cfg.challengeIdx x.mStar x.pkhStar x.cthStar
          (A.run (x.view ucfg b))
          (by simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.pubKeys,
                UnifiedState.view, Game234Config.toPublicView, UnifiedState.inst])
          (by simp [UnifiedState.logPub, Game234Config.pubLog, UnifiedState.view, Game234Config.toPublicView])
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
      (by simp [UnifiedState.logPub, Game234Config.pubLog, List.dlookup]) {o | o.2.2 = true}).1
    have hcolCt : P.toOuterMeasure {y | y.2.HasCollision .H_ct} ≤
        ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash := by
      have h := runRandom_collision_prob_le_of_init (log := x.logPub ucfg)
        (x.trComp_queryBound ucfg A b) .H_ct (x.logPub_nodupKeys ucfg)
        (by simp only [UnifiedState.logPub, Game234Config.pubLog]; exact pubLog_noCol _ _ _ _ .H_ct (Or.inr rfl))
      simp only [UnifiedState.logPub, Game234Config.pubLog, OracleSpec.Log.count, List.countP_cons,
        List.countP_nil, reduceCtorEq, decide_false, decide_true, ↓reduceIte, zero_add, add_zero,
        ccaGame1Budget] at h
      exact h.trans_eq (by rw [← add_assoc])
    exact (hsplit.trans (add_le_add (add_le_add hb2 hcolCt) le_rfl)).trans_eq
      (by simp only [P, UnifiedState.trComp, UnifiedState.reComp, UnifiedState.badLogSet, Set.mem_ofPred_eq]; ring)
  calc _ ≤ ∑' x, ({x : UnifiedState T M | ¬ Function.Injective x.rho}.indicator (unifiedStateDist ucfg) x +
          (unifiedStateDist ucfg) x *
            (2 * ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
             2 * ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg) +
             2 * ((A.qD : ℝ≥0∞) * γ) + ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash)) :=
        ENNReal.tsum_le_tsum fun x => by
          by_cases hrho : Function.Injective x.rho
          · rw [Set.indicator_of_notMem (by simp [hrho]), zero_add]; exact mul_le_mul_right (hstep x hrho) _
          · rw [Set.indicator_of_mem (show x ∈ {x : UnifiedState T M | ¬ Function.Injective x.rho} from hrho)]
            exact ((mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _).trans_eq (mul_one _)).trans
              (le_add_right le_rfl)
    _ = (unifiedStateDist ucfg).toOuterMeasure {x | ¬ Function.Injective x.rho} +
          (2 * expState ucfg (fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
           2 * expState ucfg (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg)) +
           2 * ((A.qD : ℝ≥0∞) * γ) + ((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) := by
        rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]; congr 1
        simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const_mul, pmf_tsum_mul_const]
    _ ≤ _ := (add_le_add (unifiedStateDist_badRho_le ucfg) le_rfl).trans_eq (by ac_rfl)

private theorem unified_hop123_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hAead : ∀ c, (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (unifiedGame1Dist ucfg A b)
      ((unifiedStateDist ucfg).bind fun x =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) ≤
      δ_DFR + aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
      3 * expState ucfg (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
          {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}) +
      7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
      (A.qD : ℝ≥0∞) * ε_aead := by
  let cfg := ucfg.cfg; let alg := cfg.alg; let μ := unifiedStateDist ucfg
  let pF (x : UnifiedState T M) := ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
    {y | HasForgeHit alg x.kStar (alg.aeadEncrypt x.kStar (cfg.challengePt b)) y.1.2.1}
  let pM (x : UnifiedState T M) := ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
    {y | ∃ q ∈ x.Kmsg, q ∈ y.2.keys}
  let pK (x : UnifiedState T M) (ss : T.SharedSecret) :=
    ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
      {y | ∃ ec ep, ⟨.H_KDF, (ec, ep, ss)⟩ ∈ y.2.keys}
  let G1_tr_g2 : PMF Bool := μ.bind fun x => (uniform T.SharedSecret).bind fun ss =>
    ((x.trComp ucfg A b).runRandom (x.log2 ucfg ss)).map fun y => y.1.1
  let G1_tr_g25 : PMF Bool := μ.bind fun x => (uniform T.SharedSecret).bind fun ss =>
    ((x.trComp ucfg A b).runRandom (x.log25 ucfg ss)).map fun y => y.1.1
  let G1_tr_pub : PMF Bool := μ.bind fun x =>
    ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1
  let Fother (ss : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
    {q | ∃ ec ep, (ec, ep) ≠ (cfg.challengeEcdhSS, cfg.epkStar) ∧ q = ⟨.H_KDF, (ec, ep, ss)⟩}
  have hagree2_25 (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q, q ∉ x.Kmsg → (x.log2 ucfg ss).dlookup q = (x.log25 ucfg ss).dlookup q := fun _ hq => by
    simp [UnifiedState.log2, UnifiedState.log25, Game234Config.game2Log, List.dlookup,
      Ne.symm (fun h => hq (Or.inl h)), Ne.symm (fun h => hq (Or.inr h))]
  have hagree25_pub (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q, q ∉ UnifiedState.Kkdf ucfg ss → (x.log25 ucfg ss).dlookup q = (x.logPub ucfg).dlookup q :=
    fun _ hq => by simp [UnifiedState.log25, UnifiedState.logPub, Game234Config.game25Log, List.dlookup, Ne.symm hq]
  have hKmsgNot25 (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q ∈ x.Kmsg, q ∉ (x.log25 ucfg ss).keys := fun _ hq => by
    rcases hq with rfl | rfl <;> simp [UnifiedState.log25, Game234Config.game25Log, Game234Config.pubLog, List.keys]
  have hKkdfNotPub (x : UnifiedState T M) (ss : T.SharedSecret) :
      ∀ q ∈ UnifiedState.Kkdf ucfg ss, q ∉ (x.logPub ucfg).keys := fun _ hq => by
    rcases hq with rfl; simp [UnifiedState.logPub, Game234Config.pubLog, List.keys]
  have hKkdfSub (x : UnifiedState T M) (ss : T.SharedSecret) :
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
        {y | ∃ q ∈ UnifiedState.Kkdf ucfg ss, q ∈ y.2.keys} ≤ pK x ss :=
    ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono
      fun _ ⟨_, hq, hm⟩ => by rcases hq with rfl; exact ⟨cfg.challengeEcdhSS, cfg.epkStar, hm⟩
  have hKmsg25_le (x : UnifiedState T M) (ss : T.SharedSecret) :=
    (runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b) (UnifiedState.Kkdf ucfg ss) x.Kmsg
      (hagree25_pub x ss) (hKkdfNotPub x ss) (hKmsgNot25 x ss)
      (fun _ hq => by rcases hq with rfl | rfl <;> simp [UnifiedState.logPub, Game234Config.pubLog, List.keys])
      (fun _ hq hk => by rcases hq with rfl | rfl <;> cases hk)).trans
      (add_le_add le_rfl (hKkdfSub x ss))
  have hHop1 : pmfDist (unifiedGame1Dist ucfg A b) G1_tr_g2 ≤
      δ_DFR + expState ucfg pF + 2 * expState ucfg pM +
      5 * expState ucfg (fun x => ∑' ss, (uniform T.SharedSecret) ss * pK x ss) +
      (A.qD : ℝ≥0∞) * ε_aead := by
    have hG1Eq : unifiedGame1Dist ucfg A b =
        μ.bind fun x => (uniform T.SharedSecret).bind fun ss => let v := x.view ucfg b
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
      (fun x => pF x + 2 * pM x + 5 * (∑' ss, (uniform T.SharedSecret) ss * pK x ss) +
        (A.qD : ℝ≥0∞) * ε_aead) fun x _ hx => ?_).trans ?_
    · have hctS := x.ctX_eq ucfg b
      have hdec : alg.pkeDecrypt x.s (x.view ucfg b).challenge.ctX = x.mStar := by
        rw [hctS, x.pubKeys_snd_eq]; exact not_not.mp hx
      refine (pmfDist_bind_le (uniform T.SharedSecret) _ _
        (fun ss => pF x + 2 * pM x + 5 * pK x ss + (A.qD : ℝ≥0∞) * ε_aead) fun ss => ?_).trans_eq
        (by simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const_mul, pmf_tsum_mul_const])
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
      let p1 := (compileCcaGame1 alg x.s (x.pubKeys ucfg b) x.unpubSeed cfg.ivkC
        (x.view ucfg b).challenge (A.run (x.view ucfg b))).runRandom (x.log2 ucfg ss)
      let p2 := (x.trComp ucfg A b).runRandom (x.log2 ucfg ss)
      have ha1 := hA.1; have ha2 := hA.2
      change p1.toOuterMeasure {y | y.1 = true} ≤ p2.toOuterMeasure {y | y.1.1 = true} + _ + _ + _ at ha1
      change p2.toOuterMeasure {y | y.1.1 = true} ≤ p1.toOuterMeasure {y | y.1 = true} + _ + _ + _ at ha2
      have hdistA' : pmfDist (p1.map Prod.fst) (p2.map fun y => y.1.1) ≤
          p2.toOuterMeasure {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} +
          p2.toOuterMeasure {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
            (x.view ucfg b).challenge.epk ss y.2} + (A.qD : ℝ≥0∞) * ε_aead :=
        pmfDist_map_bool_le p1 p2 Prod.fst (fun y => y.1.1)
          (by simpa only [p1, p2, UnifiedState.trComp, Set.mem_singleton_iff, add_assoc] using hA.1)
          (by simpa only [p1, p2, UnifiedState.trComp, Set.mem_singleton_iff, add_assoc] using hA.2)
      have hF_le : p2.toOuterMeasure
            {y | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt y.1.2.1} ≤
          pF x + pM x + 2 * pK x ss :=
        ((runRandom_identical_until_bad_le (A := x.trComp ucfg A b) (hagree2_25 x ss)
          {o | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt o.2.1}).1.trans
          (add_le_add (((runRandom_identical_until_bad_le (A := x.trComp ucfg A b) (hagree25_pub x ss)
              {o | HasForgeHit alg x.kStar (x.view ucfg b).challenge.aeadCt o.2.1}).1).trans
              (add_le_add le_rfl (hKkdfSub x ss))) (hKmsg25_le x ss))).trans_eq
          (by simp only [pF, pM, pK, UnifiedState.view, Game234Config.toPublicView, Set.mem_ofPred_eq]; ring)
      have hFotherNot2 : ∀ q ∈ Fother ss, q ∉ (x.log2 ucfg ss).keys :=
        fun _ ⟨ec, ep, hne, h⟩ hm => by subst h; exact hnoKdf2 ⟨ec, ep, by rwa [hka], hm⟩
      have hFotherNot25 : ∀ q ∈ Fother ss, q ∉ (x.log25 ucfg ss).keys :=
        fun q hq hm => hFotherNot2 q hq (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have hFotherSub : ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure
            {y | ∃ q ∈ Fother ss, q ∈ y.2.keys} ≤ pK x ss :=
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure.mono
          fun _ ⟨_, ⟨ec, ep, _, rfl⟩, hm⟩ => ⟨ec, ep, hm⟩
      have hK_le : p2.toOuterMeasure
            {y | HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
              (x.view ucfg b).challenge.epk ss y.2} ≤ pM x + 3 * pK x ss := by
        rw [show {y : (Bool × List T.AeadCt × Bool) × (xiphosOracleSpec T).Log |
            HasOtherKdfSsHit (alg.kaAgree cfg.ivkC (x.view ucfg b).challenge.epk)
              (x.view ucfg b).challenge.epk ss y.2} = {y | ∃ q ∈ Fother ss, q ∈ y.2.keys} by
          ext; exact ⟨fun ⟨ec, ep, hne, hm⟩ => ⟨_, ⟨ec, ep, by rwa [← hka], rfl⟩, hm⟩,
            fun ⟨_, ⟨ec, ep, hne, rfl⟩, hm⟩ => ⟨ec, ep, by rwa [hka], hm⟩⟩]
        exact ((runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b) x.Kmsg (Fother ss)
          (hagree2_25 x ss) (hKmsgNot25 x ss) hFotherNot2 hFotherNot25
          (by rintro _ ⟨_, _, _, rfl⟩ (h | h) <;> cases h)).trans
          (add_le_add ((runRandom_identical_until_bad_keyEvent_le (x.trComp ucfg A b)
              (UnifiedState.Kkdf ucfg ss) (Fother ss) (hagree25_pub x ss) (hKkdfNotPub x ss)
              hFotherNot25 (fun q hq hm => hFotherNot25 q hq (List.mem_cons_of_mem _ hm))
              (by rintro _ ⟨_, _, hne, rfl⟩ hk
                  have hEq := eq_of_heq (Sigma.mk.inj hk).2
                  exact hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1))).trans
              (add_le_add hFotherSub (hKkdfSub x ss))) (hKmsg25_le x ss))).trans_eq (by ring)
      exact (hdistA'.trans (add_le_add (add_le_add hF_le hK_le) le_rfl)).trans_eq (by ring)
    · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const_mul, pmf_tsum_mul_const]
      exact (add_le_add (unifiedStateDist_badDfr_le ucfg hDFR) le_rfl).trans_eq (by
        dsimp only [expState, μ]; ring)
  have hHop2 : pmfDist G1_tr_g2 G1_tr_g25 ≤
      expState ucfg pM + expState ucfg (fun x => ∑' ss, (uniform T.SharedSecret) ss * pK x ss) :=
    (pmfDist_bind_le μ _ _ (fun x => pM x + ∑' ss, (uniform T.SharedSecret) ss * pK x ss) fun x =>
      (pmfDist_bind_le (uniform T.SharedSecret) _ _ (fun ss => pM x + pK x ss) fun ss => by
        have h := runRandom_identical_until_bad_le (A := x.trComp ucfg A b) (hagree2_25 x ss) {o | o.1 = true}
        exact (pmfDist_map_fst1_le _ _ h.1 h.2).trans (hKmsg25_le x ss)).trans_eq
        (by simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const])).trans_eq
      (by simp_rw [mul_add, ENNReal.tsum_add]; rfl)
  have hHop3 : pmfDist G1_tr_g25 G1_tr_pub ≤
      expState ucfg (fun x => ∑' ss, (uniform T.SharedSecret) ss * pK x ss) := by
    rw [show G1_tr_pub = μ.bind fun x => (uniform T.SharedSecret).bind fun _ =>
        ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1 from
      congrArg (μ.bind ·) (funext fun _ => (PMF.bind_const _ _).symm)]
    exact pmfDist_bind_le μ _ _ _ fun x => pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun ss => by
      have h := runRandom_identical_until_bad_le (A := x.trComp ucfg A b) (hagree25_pub x ss) {o | o.1 = true}
      exact (pmfDist_map_fst1_le _ _ h.1 h.2).trans (hKkdfSub x ss)
  refine ((pmfDist_triangle _ G1_tr_g2 _).trans
    (add_le_add hHop1 ((pmfDist_triangle _ G1_tr_g25 _).trans (add_le_add hHop2 hHop3)))).trans ?_
  calc _ = δ_DFR + expState ucfg pF + 3 * expState ucfg pM +
        7 * expState ucfg (fun x => ∑' ss, (uniform T.SharedSecret) ss * pK x ss) +
        (A.qD : ℝ≥0∞) * ε_aead := by ring
    _ ≤ _ := by
        have hf : expState ucfg pF = aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b)
            (unifiedIntCtxtAdversary ucfg A) := unified_prForgePub_eq ucfg A b
        have hk := unified_prAnyKdfPub_le ucfg A b
        rw [hf]; gcongr

private theorem unified_hop4_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M) {γ : ℝ≥0∞}
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist
      ((unifiedStateDist ucfg).bind fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1)
      ((unifiedStateDist ucfg).bind fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed +
      expState ucfg (fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
      expState ucfg (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg)) +
      2 * ((A.qD : ℝ≥0∞) * γ) := by
  refine (pmfDist_bind_split_sum_le (unifiedStateDist ucfg) _ _ {x | ¬ Function.Injective x.rho}
    (fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true} +
      ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg) +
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
      (by simpa [UnifiedState.trComp, UnifiedState.reComp, UnifiedState.badLogSet, hmul, add_assoc] using hb2.1)
      (by simpa [UnifiedState.trComp, UnifiedState.reComp, UnifiedState.badLogSet, hmul, add_assoc] using hb2.2)
  · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
    exact (add_le_add (unifiedStateDist_badRho_le ucfg) le_rfl).trans_eq (by
      dsimp only [expState]; simp_rw [mul_comm ((unifiedStateDist ucfg) _)]; ac_rfl)

private theorem unified_hop5_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ c, (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist
      ((unifiedStateDist ucfg).bind fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1)
      (game3Dist ucfg.cfg (toGuardedGame2Adversary ucfg.cfg.alg A) b) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      u12Err (T := T) M A.qRO A.qD δ_DFR γ ε_aead := by
  have hEqRe : ((unifiedStateDist ucfg).bind fun x =>
      ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).map fun y => y.1.1) =
      (unifiedStateDist ucfg).bind fun x => let v := x.view ucfg b
        ((compileCcaGame1 ucfg.cfg.alg x.s (x.pubKeys ucfg b) x.unpubSeed ucfg.cfg.ivkC
          v.challenge (guardCtStar v.challenge (A.run v))).runRandom (x.logPub ucfg)).map Prod.fst :=
    congrArg _ (funext fun _ => guardCtStarTrack_fst_map_eq _ _ _ _ _ _ _ _ [] false _)
  rw [hEqRe, game3Dist_eq_stateBind]
  exact unified_pubLog_game1_to_game3_le ucfg hDFR hSpread hAead A b
    (fun _ ch X => guardCtStar ch X) (fun _ _ _ _ _ hq => guardCtStar_queryBound _ hq)

private theorem unified_hop6_le
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {γ : ℝ≥0∞}
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : UnifiedCcaAdversary T M) (b : Bool) :
    pmfDist (game3Dist ucfg.cfg (toGuardedGame2Adversary ucfg.cfg.alg A) b)
      (unifiedGame3Dist ucfg A b) ≤
      (M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash +
      (A.qRO .H_FO : ℝ≥0∞) * γ := by
  let cfg := ucfg.cfg
  change pmfDist (game3Dist cfg (toGuardedGame2Adversary cfg.alg A) b)
    (game3Dist cfg (toGame2Adversary cfg.alg A) b) ≤ _
  rw [game3Dist_eq_stateBind, game3Dist_eq_stateBind, unified_stateDist_swap_bind,
    unified_stateDist_swap_bind]
  dsimp only [UnifiedState.view, UnifiedState.logPub, UnifiedState.inst, UnifiedState.ctRaw]
  simp_rw [PMF.bind_const]
  refine pmfDist_bind_const_le _ _ _ fun s =>
    (pmfDist_bind_split_le (uniform (Fin M → T.Seed)) _ _ {rho | ¬ Function.Injective rho}
      (ε := (M.choose 2 : ℕ) / Fintype.card T.PkHash + (A.qRO .H_FO : ℝ≥0∞) * γ) fun rho hrho =>
        pmfDist_bind_const_le _ _ _ fun mStar => pmfDist_bind_const_le _ _ _ fun rStar =>
        pmfDist_bind_const_le _ _ _ fun kStar => by
          let v := cfg.toPublicView (rho, fun j => cfg.seededPke.keyCfg.roundProd (rho j) s)
            (cfg.seededPke.encrypt (rho cfg.challengeIdx)
              (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar)
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
          have hinjPk : Function.Injective v.pubKeys := by
            intro j₁ j₂ h; dsimp only [v, Game234Config.toPublicView] at h
            have h1 := ucfg.encodePk_roundProd s (rho j₁)
            have h2 := ucfg.encodePk_roundProd s (rho j₂)
            change cfg.encodePk (rho j₁) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho j₁)) s) =
              cfg.encodePk (rho j₂) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho j₂)) s) at h
            rw [h1, h2] at h
            exact not_not.mp hrho (cfg.alg.derivePk_injective s h)
          dsimp only [Game234Config.pubLog, toGuardedGame2Adversary, toGuardedUnifiedAdversary,
            toGame2Adversary, toGame2Comp]
          rw [pubLog_runRandom_fst_eq_nil, pubLog_runRandom_fst_eq_nil,
            queryPubPkhFin_runRandom_bind_eq M v.pubKeys hinjPk [] (fun _ => rfl),
            queryPubPkhFin_runRandom_bind_eq M v.pubKeys hinjPk [] (fun _ => rfl)]
          refine (pmfDist_bind_split_le (uniform (Fin M → T.PkHash)) _ _
            {pubPkh | ¬ Function.Injective pubPkh} (ε := (A.qRO .H_FO : ℝ≥0∞) * γ)
            fun pubPkh hpubPkh =>
              game3_guarded_to_unguarded_fixed_le cfg.alg (fun j => (v.diversifiers j, v.pubKeys j))
                pubPkh (not_not.mp hpubPkh) cfg.ivkC v.challenge hSpread (A.queryBound v)
                ⟨(fun _ _ _ hm => by cases hm), fun _ _ _ hl => by
                  rw [List.append_nil, pkLog_dlookup_none _ _ _ (fun _ h => by cases h)] at hl; cases hl⟩
                fun _ _ _ hm => by cases hm).trans
            (add_le_add (uniform_not_injective_le (M := M) (α := T.PkHash)) le_rfl)).trans
      ((add_le_add (uniform_not_injective_le (M := M) (α := T.Seed)) le_rfl).trans_eq (by ac_rfl))

section UnifiedChain

variable [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
  (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
  {δ_DFR γ ε_aead : ℝ≥0∞}
  (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
    ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
      pkeMaxKeyDfr ucfg.cfg.alg s
        (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
  (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
    (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
  (hAead : ∀ (c : T.AeadCt),
    (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)

include ucfg hDFR hSpread hAead

/-- **Unified Game 1 → Game 3 hop (`unified_game13_hop_prob_le`).** Directly connects
`unifiedGame1Dist ucfg A b` (real secret-key `O_Dec^{U12}` on `game2Log`) to
`unifiedGame3Dist ucfg A b` (secret-free `compileCcaGame2` on `pubLog`) for the single
`UnifiedCcaAdversary A`, using key-averaged HHK17 δ-correctness (`pkeMaxKeyDfr`), seeded MLWR
(`ucfg.cfg.seededPke`), explicit `genSecret` XOF distinguishing advantage, and
`aeadIntCtxtAdvantage`. -/
theorem unified_game13_hop_prob_le (A : UnifiedCcaAdversary T M) (b : Bool) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    let owCpa : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A b) +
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
  have h123 := (unified_hop123_le ucfg hDFR hAead A b).trans (add_le_add (add_le_add
    (add_le_add le_rfl (mul_le_mul_right (unified_prKmsgPub_le ucfg hSpread A b) 3)) le_rfl) le_rfl)
  have h4 := unified_hop4_le ucfg hSpread A b
  have h5 := unified_hop5_le ucfg hDFR hSpread hAead A b
  have h6 := unified_hop6_le ucfg hSpread A b
  have hHitRe := unified_prHitRe_le ucfg hDFR hSpread hAead A b
  have hBadLog := unified_prBadLogPub_le ucfg A b
  dsimp only [u12Err, u12] at h5 hHitRe ⊢
  refine ((pmfDist_triangle (unifiedGame1Dist ucfg A b) _ (unifiedGame3Dist ucfg A b)).trans
    (add_le_add h123 ((pmfDist_triangle _ _ _).trans
      (add_le_add h4 ((pmfDist_triangle _ _ _).trans (add_le_add h5 h6)))))).trans ?_
  calc _ = δ_DFR + aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
        (A.qD : ℝ≥0∞) * ε_aead + u12 +
        7 * expState ucfg (fun x => ((x.reComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure {y | y.1.2.2 = true}) +
        7 * expState ucfg (fun x => ((x.trComp ucfg A b).runRandom (x.logPub ucfg)).toOuterMeasure (x.badLogSet ucfg)) +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
        6 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash) := by ring
    _ ≤ _ := (by gcongr : _ ≤ δ_DFR +
        aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
        (A.qD : ℝ≥0∞) * ε_aead + u12 +
        7 * ((M.choose 2 : ℕ) / Fintype.card T.Seed + (M.choose 2 : ℕ) / Fintype.card T.PkHash + u12 + owCpa) +
        7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
          ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A.qD : ℝ≥0∞) * γ) + (A.qRO .H_FO : ℝ≥0∞) * γ +
        6 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        2 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)).trans_eq (by ring)

/-- **Unified Game 1 → Game 2 hop (`unified_game12_hop_prob_le`).** Directly connects
`unifiedGame1Dist ucfg A b` to `unifiedGame2Dist ucfg A b` for the single
`UnifiedCcaAdversary A`, factoring through `unifiedGame3Dist` via `pmfDist_triangle`,
`unified_game13_hop_prob_le`, and `unified_game23_hop_prob_le`. -/
theorem unified_game12_hop_prob_le (A : UnifiedCcaAdversary T M) (b : Bool) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    let owCpaGuard : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A b) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
    let owCpaG2 : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke
          (game23OwCpaAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (game23GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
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
  have h13 := unified_game13_hop_prob_le ucfg hDFR hSpread hAead A b
  have h23 := unified_game23_hop_prob_le ucfg A b
  have hsymm : pmfDist (unifiedGame3Dist ucfg A b) (unifiedGame2Dist ucfg A b) =
      pmfDist (unifiedGame2Dist ucfg A b) (unifiedGame3Dist ucfg A b) := by
    simp only [pmfDist, max_comm]
  refine (pmfDist_triangle _ (unifiedGame3Dist ucfg A b) _).trans ?_
  rw [hsymm]
  exact (add_le_add h13 h23).trans_eq (by dsimp only [u12, owCpaGuard, owCpaG2]; ring)

/-! ## End-to-end single-adversary Game 0 → 1 → 2 → 3 → 4 theorems -/

/-- **Unified Game 0 → Game 4 hop (`unified_game04_hop_prob_le`).** Chains a single
`UnifiedCcaAdversary A` from real single-`matSeed` `unifiedGame0Dist ucfg A b` to
`unifiedGame4Dist ucfg A b` via `unified_game01_hop_prob_le`, `unified_game13_hop_prob_le`, and
`unified_game34_hop_prob_le`. Challenge values `(pt0, pt1, challengeIdx, epkStar)` are fixed in
`ucfg` (selective challenge scope). -/
theorem unified_game04_hop_prob_le (A : UnifiedCcaAdversary T M) (b : Bool) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    let owCpa : ℝ≥0∞ :=
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A b) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
    pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame4Dist ucfg A b) ≤
      game01FullErr (T := T) A.qRO A.qD +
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
      (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b)) := by
  intro u12 owCpa
  exact ((pmfDist_triangle _ (unifiedGame1Dist ucfg A b) _).trans
    (add_le_add (unified_game01_hop_prob_le ucfg A b)
      ((pmfDist_triangle _ (unifiedGame3Dist ucfg A b) _).trans
        (add_le_add (unified_game13_hop_prob_le ucfg hDFR hSpread hAead A b)
          (unified_game34_hop_prob_le ucfg A b))))).trans_eq (by dsimp only [u12, owCpa]; ring)

/-- **End-to-end Classical-ROM Selective Hybrid Confidentiality + U-12 (through Game 4).**
For one `UnifiedCcaAdversary A` holding classical `ivk_c` and making adaptive post-challenge
queries to all seven random oracles and the projected 3-outcome `O_Dec^{U12}` oracle
(`botStage1 | botStage2 | note`), chains real single-`matSeed` `unifiedGame0Dist ucfg A false`
through `unifiedGame4Dist` to `unifiedGame0Dist ucfg A true` using key-averaged HHK17
`pkeMaxKeyDfr`, seeded `M`-block + `1`-block Decision-MLWR (`ucfg.cfg.seededPke`), and explicit
`genSecret` XOF distinguishing terms. Selective challenge scope: `pt0, pt1, challengeIdx, epkStar`
are fixed in `ucfg.cfg` (no adaptive Phase 1, standalone KEM, or ciphertext anonymity). Classical
ROM only. -/
theorem xiphos_unified_rom_ind_cca2_u12_prob_le (A : UnifiedCcaAdversary T M) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A false) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A true)) +
      (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      2 * (game01FullErr (T := T) A.qRO A.qD +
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
  have h04f := unified_game04_hop_prob_le ucfg hDFR hSpread hAead A false
  have h04t := unified_game04_hop_prob_le ucfg hDFR hSpread hAead A true
  have h4 := game4_aead_indCpa_prob_le ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)
  have hsymm : pmfDist (unifiedGame4Dist ucfg A true) (unifiedGame0Dist ucfg A true) =
      pmfDist (unifiedGame0Dist ucfg A true) (unifiedGame4Dist ucfg A true) := by
    simp only [pmfDist, max_comm]
  exact ((pmfDist_triangle _ (unifiedGame4Dist ucfg A false) _).trans
    (add_le_add h04f ((pmfDist_triangle _ (unifiedGame4Dist ucfg A true) _).trans
      (add_le_add h4 (hsymm ▸ h04t))))).trans_eq
    (by simp only [Game234Config.challengePt, Bool.false_eq_true, ↓reduceIte]; dsimp only [u12]; ring)

/-- **Tight End-to-End Classical-ROM Selective Hybrid Confidentiality + U-12 (through Game 3).**
Invokes AEAD IND-CPA at Game 3 (`game3Dist_eq_aeadIndCpaGame` via `game3AeadAdversary`), saving
the Game 3 → Game 4 `game34KeysDist` / `game34CtDist` / `game34GenSecretDist` terms. Selective
challenge scope: `pt0, pt1, challengeIdx, epkStar` are fixed in `ucfg.cfg`. Classical ROM only. -/
theorem xiphos_unified_rom_ind_cca2_u12_tight_prob_le (A : UnifiedCcaAdversary T M) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A false) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game3AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      2 * (game01FullErr (T := T) A.qRO A.qD +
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
      (unified_game13_hop_prob_le ucfg hDFR hSpread hAead A b))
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

/-- **Unified bit-guessing selective hybrid confidentiality + U-12 bound.** Converts
`xiphos_unified_rom_ind_cca2_u12_prob_le` into the `1/2 + 1/2 · Adv` guessing-game bound for the
same single `UnifiedCcaAdversary A`. Selective challenge scope (`pt0, pt1, challengeIdx, epkStar`
fixed in `ucfg.cfg`). -/
theorem xiphos_unified_rom_guess_prob_le (A : UnifiedCcaAdversary T M) :
    let u12 : ℝ≥0∞ :=
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qD : ℝ≥0∞) * (ε_aead +
        ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    (guessBitGame (unifiedGame0Dist ucfg A)) true ≤
      (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ *
        (7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
              (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
            mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
              (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
            samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
              (unifiedGuardGenSecretDist ucfg A false) +
            mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
              (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
            mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
              (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
            samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
              (unifiedGuardGenSecretDist ucfg A true)) +
        (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
        aeadIndCpaAdvantage ucfg.cfg.aeadScheme
          (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
        (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
          aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
        2 * (game01FullErr (T := T) A.qRO A.qD +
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
      (xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hDFR hSpread hAead A) _))

end UnifiedChain

/-! ## Generic deployed-literal capstones (`Xiphos-768` and `Xiphos-1024`) -/

section UnifiedCapstones

variable [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]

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

/-- Exact combined ROM + DFR tail numerator of `xiphos_unified_rom_ind_cca2_u12_prob_le`
at uniform per-oracle cap `qH`, decryption cap `qD`, and `M` diversified keys. -/
def unifiedRomTailNum (qH qD M : ℕ) : ℕ :=
  76 * qH + 56 * qD + 16 * qD * (3 * qH + qD + M) + 18 * qD * (qH + qD) +
    20 * (1 + qH + qD).choose 2 + 44 * M.choose 2

theorem unified_rom_plus_dfr_le {qH qD M dfrExp outExp : ℕ}
    (hdfr : 2 * (1 + 8 * qH) * 2 ^ (outExp + 1) ≤ 2 ^ dfrExp)
    (hrom : (76 * qH + 56 * qD + 16 * qD * (3 * qH + qD + M) + 18 * qD * (qH + qD) +
      20 * ((1 + qH + qD) * (qH + qD) / 2) + 44 * (M * (M - 1) / 2)) * 2 ^ (outExp + 1) ≤ 2 ^ 256) :
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
      (unifiedRomTailNum qH qD M : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
    ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
  dsimp only [unifiedRomTailNum]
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

private theorem game01FullErr_mono {T : XiphosTypes} {qH qD : ℕ}
    {qRO : XiphosOracleId → ℕ} {qD' : ℕ}
    (hqRO : ∀ i, qRO i ≤ qH) (hqD : qD' ≤ qD)
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256) :
    game01FullErr (T := T) qRO qD' ≤
      ((2 * qH + 7 * qD + 9 * qD * (qH + qD) : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
  have hS : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hSeed
  have hP : (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hPkh
  dsimp only [game01FullErr]; rw [hS, hP, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have h1 := hqRO .H_div; have h2 := hqRO .H_fb; have h3 := hqRO .H_pk; have h4 := hqRO .H_FO
  have hnat : qRO .H_div + qRO .H_fb + qD' * (1 + 3 * (qRO .H_div + qD') + 3 * (1 + qRO .H_pk + qD')) +
      qD' * (3 * (1 + qRO .H_FO + qD')) ≤ 2 * qH + 7 * qD + 9 * qD * (qH + qD) := by
    have hmul1 : qD' * (1 + 3 * (qRO .H_div + qD') + 3 * (1 + qRO .H_pk + qD')) ≤
        qD * (4 + 6 * (qH + qD)) :=
      Nat.mul_le_mul hqD (by omega)
    have hmul2 : qD' * (3 * (1 + qRO .H_FO + qD')) ≤ qD * (3 + 3 * (qH + qD)) :=
      Nat.mul_le_mul hqD (by omega)
    linarith
  exact_mod_cast hnat

private theorem unified_tail_mono {T : XiphosTypes} {M qH qD : ℕ}
    {qRO : XiphosOracleId → ℕ} {qD' : ℕ} {δ γ ε_aead : ℝ≥0∞}
    (hqRO : ∀ i, qRO i ≤ qH) (hqD : qD' ≤ qD)
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256) :
    2 * (game01FullErr (T := T) qRO qD' +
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
      (unifiedRomTailNum qH qD M : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      18 * (qD : ℝ≥0∞) * ε_aead + (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ := by
  have hS : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hSeed
  have hM : (Fintype.card T.Msg : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hMsg
  have hK : (Fintype.card T.SharedSecret : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hSS
  have hP : (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hPkh
  have hC : (Fintype.card T.CtHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hCth
  have h01 := game01FullErr_mono hqRO hqD hSeed hPkh
  dsimp only [u12Err, unifiedRomTailNum]; rw [hS, hM, hK, hP, hC]
  have h1 := hqRO .H_div; have h2 := hqRO .H_ct; have h3 := hqRO .H_ss; have h4 := hqRO .H_fb
  have h5 := hqRO .H_pk; have h6 := hqRO .H_FO; have h7 := hqRO .H_KDF
  have hchPk := Nat.choose_le_choose 2 (show 1 + qRO .H_pk + qD' ≤ 1 + qH + qD by omega)
  have hchCt := Nat.choose_le_choose 2 (show 1 + qRO .H_ct + qD' ≤ 1 + qH + qD by omega)
  have hsum2 : qRO .H_FO + qRO .H_ss + qD' ≤ 2 * qH + qD := by omega
  have hsum3 : qRO .H_KDF + qD' ≤ qH + qD := by omega
  have hsum4 : qRO .H_div + qD' ≤ qH + qD := by omega
  have hinner : ε_aead + ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ ≤
      ε_aead + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ :=
    (show _ = ε_aead + (((qRO .H_KDF + qD') + (M + qRO .H_pk) + qRO .H_FO : ℕ) : ℝ≥0∞) /
        ((2 : ℝ≥0∞) ^ 256) + γ by simp only [Nat.cast_add, ENNReal.add_div]; ac_rfl).le.trans
      (add_le_add_left (add_le_add_right (ENNReal.div_le_div_right (by
        exact_mod_cast (by omega : (qRO .H_KDF + qD') + (M + qRO .H_pk) + qRO .H_FO ≤
          3 * qH + qD + M)) _) _) _)
  refine (show _ ≤ 2 * (((2 * qH + 7 * qD + 9 * qD * (qH + qD) : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        δ + (qD : ℝ≥0∞) * ε_aead +
        8 * ((qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + (qH : ℝ≥0∞) * δ +
          (qD : ℝ≥0∞) * (ε_aead + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ)) +
        7 * (((2 * qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((1 + qH + qD).choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256) + ((qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        3 * (((1 + qH + qD).choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) +
        8 * ((qD : ℝ≥0∞) * γ) + (qH : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) + 9 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256))) by gcongr).trans_eq ?_
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = inv
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

noncomputable abbrev unifiedCapTotal
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    (A : UnifiedCcaAdversary T (10 ^ 6)) (qH qD dfrExp : ℕ) (γ ε_aead : ℝ≥0∞) : ℝ≥0∞ :=
  7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A false) +
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A true)) +
  (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
      (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
    mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6) (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
    mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1 (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
    samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
      (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
    mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6) (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
    mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1 (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
  aeadIndCpaAdvantage ucfg.cfg.aeadScheme (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
  (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
    aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
  (2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
    (unifiedRomTailNum qH qD (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
    18 * (qD : ℝ≥0∞) * ε_aead + (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ)

/-- Generic capstone helper specializing `xiphos_unified_rom_ind_cca2_u12_prob_le` to `M = 10^6`,
256-bit oracle ranges, and key-averaged DFR `2 ^ (-dfrExp)`. Selective challenge scope:
`pt0, pt1, challengeIdx, epkStar` are fixed in `ucfg.cfg`. -/
theorem unified_rom_capstone_of
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256)
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ c, (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
        unifiedCapTotal ucfg A qH qD dfrExp γ ε_aead ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤
        (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * unifiedCapTotal ucfg A qH qD dfrExp γ ε_aead := by
  have hmain := (xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hDFR hSpread hAead A).trans
    (add_le_add le_rfl (unified_tail_mono hqRO hqD hSeed hMsg hSS hPkh hCth))
  have heq : (guessBitGame (unifiedGame0Dist ucfg A)) true =
      ((uniform Bool).bind fun b =>
        (if b then unifiedGame0Dist ucfg A true else unifiedGame0Dist ucfg A false).map
          fun b' => decide (b' = b)) true := by
    dsimp only [guessBitGame]; congr 2; funext b; cases b <;> rfl
  exact ⟨hmain, by
    rw [heq]; exact (guessBit_le_half_add_half_pmfDist _ _).trans (add_le_add le_rfl (mul_le_mul_right hmain _))⟩

/-- **Abstract Xiphos-768 Classical-ROM Selective Hybrid Confidentiality + U-12 (`M = 10^6`).**
Polymorphic over any `UnifiedConfig` satisfying Xiphos-768 literals (`768,000,000` samples,
`2^256`, external unproved key-averaged target `δ_768 = 2⁻¹³⁶`, classical `ivk_c` exposed).
The final two conjuncts (`≤ 2⁻⁸²` at `(2^48, 2^32)` and `≤ 2⁻⁶⁶` at `(2^64, 2^40)`) are
**config-independent arithmetic evaluations of the ROM + DFR terms alone**, excluding spreadness
(`γ`), AEAD (`ε_aead`, IND-CPA, INT-CTXT), `genSecret`, and seed-visible MLWR terms.
Selective challenge scope: `pt0, pt1, challengeIdx, epkStar` are fixed in `ucfg.cfg`.
See `Xiphos.Capstones` for the concrete Kopis-768 specialization. Classical ROM only. -/
theorem xiphos768_unified_rom_capstone
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256)
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 136)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ := unifiedCapTotal ucfg A qH qD 136 γ ε_aead
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          (unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 82)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          (unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 66)⁻¹) :=
  let hb := unified_rom_capstone_of ucfg hSeed hMsg hSS hPkh hCth hDFR hSpread hAead A hqRO hqD
  ⟨xiphos768_unified_samples_eq, hb.1, hb.2,
    unified_rom_plus_dfr_le (by norm_num) (by norm_num),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

/-- **Abstract Xiphos-1024 Classical-ROM Selective Hybrid Confidentiality + U-12 (`M = 10^6`).**
Specializes `unified_rom_capstone_of` to Xiphos-1024 literals (`1,024,000,000` samples, `2^256`,
external unproved key-averaged target `δ_1024 = 2⁻¹⁶⁵`, classical `ivk_c` exposed).
The final two conjuncts (`≤ 2⁻¹¹¹` at `(2^48, 2^32)` and `≤ 2⁻⁹⁵` at `(2^64, 2^40)`) are
**config-independent arithmetic evaluations of the ROM + DFR terms alone**, excluding spreadness
(`γ`), AEAD (`ε_aead`, IND-CPA, INT-CTXT), `genSecret`, and seed-visible MLWR terms.
Selective challenge scope: `pt0, pt1, challengeIdx, epkStar` are fixed in `ucfg.cfg`.
See `Xiphos.Capstones` for the concrete Kopis-1024 specialization. Classical ROM only. -/
theorem xiphos1024_unified_rom_capstone
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256)
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 165)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ := unifiedCapTotal ucfg A qH qD 165 γ ε_aead
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          (unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 111)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          (unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 95)⁻¹) :=
  let hb := unified_rom_capstone_of ucfg hSeed hMsg hSS hPkh hCth hDFR hSpread hAead A hqRO hqD
  ⟨xiphos1024_unified_samples_eq, hb.1, hb.2,
    unified_rom_plus_dfr_le (by norm_num) (by norm_num),
    unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

end UnifiedCapstones

end UnifiedInternals

end Xiphos.Security
