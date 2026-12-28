module

public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.MixedCompressed
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.FailureReduction
public import Xiphos.QROM.O2H
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unpublished Diversifiers, Published-Key Hash Collisions, and Guarded Challenge INT-CTXT

Discharges three residual bounds required by `LiveCapstone` in the honest interactive QROM
experiment (`Xiphos.QROM.HonestExperiment`):

1. **Published-key hash collisions**: exact birthday bounds over `M` published diversified keys
   derived via `alg.derivePk s (rhoOf d_j)` and hashed through a regular map
   `toPkHash : BitVec m → PkHash`, yielding `firstCandidate` injectivity on the collision-free
   event (`pubKeyHash_collision_prob_le`, `pubKeyHash_collision_derived_prob_le`).
2. **Unpublished diversifiers (`unpubDivError`)**: explicit closed-form statistical bound over
   unpublished diversifiers `d ∉ Set.range cfg.diversifiers`, combining `alg.pkSeed_derivePk`
   injectivity, `O2H` hidden-prefix and hidden-fiber bounds, birthday/cross-collision counting
   for uniform `rhoOf`, and `H_FO` spreadness (`unpub_div_total_prob_le`).
3. **Challenge ciphertext guard (`q.ctX = ct*`)**: lower/upper projector sandwich
   (`sandwich_prob_diff_le`), exact transcript-hit domination
   (`interactiveProb_sub_guarded_le_transcriptHitProb`), an explicit `AeadIntCtxtAdversary`
   (`qromIntCtxtAdversary`) receiving neither `secretVec` nor `kStar` for the
   `q.epk = epk* ∧ q.aeadCt ≠ cEnc*` branch, and single-point `H_KDF` fresh-key independence plus
   hidden-`ss*`-fiber decoupling for the `q.epk ≠ epk*` branch (`challenge_guard_prob_le`).

## Scope and honesty notes

* All probability bounds are proved directly from `Finset` / `PMF` counting, `IsRegularMap`,
  `O2H`, `MultiOracle`, and `UnifiedROM.uniform_not_injective_le`.
* `unpubDivError` contains no free probability-gap fields; every summand is a closed-form
  function of `(M, q_div, q_pk, qD, N_seed, N_h, γ)` paired with its own theorem below.
* `qromIntCtxtAdversary` accepts a `kStar`-free `otherDecap` oracle and omits both `secretVec`
  and `kStar` syntactically from its parameters and body.
* The `q.epk ≠ epk*` branch keeps the explicit `2 * q_KDF / √N_ss` hidden-fiber term from
  `O2H.quantum_hidden_fiber_with_prob_le` so `LiveCapstone` can align it with `H_KDF` decoupling.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

-- Align `Fintype` instances for `DecapQuery T` and `U12Outcome α` with `InteractiveQROM`.
attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Combinatorial and regular-restriction helpers -/

/-- Exact real-valued formula for `M.choose 2`: `M * (M - 1) / 2` for every `M : ℕ`. -/
theorem nat_choose_two_cast_real (M : ℕ) :
    ((M.choose 2 : ℕ) : ℝ) = ((M : ℝ) * ((M : ℝ) - 1)) / 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

/-- Composing a `k₁`-regular map with a `k₂`-regular map yields a `(k₁ * k₂)`-regular map. -/
theorem IsRegularMap.comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    {f : α → β} {g : β → γ} {k₁ k₂ : ℕ} (hf : IsRegularMap f k₁) (hg : IsRegularMap g k₂) :
    IsRegularMap (g ∘ f) (k₁ * k₂) := by
  refine ⟨Nat.mul_pos hf.1 hg.1, fun c => ?_⟩
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun a : α => g (f a) = c)
    (t := Finset.univ.filter fun b : β => g b = c)
    (f := f) (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
  have hsum : ∑ b ∈ Finset.univ.filter (fun b : β => g b = c),
      ((Finset.univ.filter fun a : α => g (f a) = c).filter fun a => f a = b).card =
      ∑ _b ∈ Finset.univ.filter (fun b : β => g b = c), k₁ := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hgb : g b = c := (Finset.mem_filter.mp hb).2
    have hfilt : (Finset.univ.filter fun a : α => g (f a) = c).filter (fun a => f a = b) =
        Finset.univ.filter fun a : α => f a = b := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hfa; rw [hfa, hgb]
    rw [hfilt, hf.2 b]
  change (Finset.univ.filter fun a : α => g (f a) = c).card = k₁ * k₂
  rw [hpart, hsum, Finset.sum_const, hg.2 c, smul_eq_mul, mul_comm]

/-- Applying a `k`-regular map pointwise to `M`-tuples yields a `k ^ M`-regular map. -/
theorem IsRegularMap.pi_map {M : ℕ} {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} {k : ℕ} (hf : IsRegularMap f k) :
    IsRegularMap (fun g : Fin M → α => fun j => f (g j)) (k ^ M) := by
  refine ⟨Nat.pow_pos hf.1, fun h => ?_⟩
  have hbij : (Finset.univ.filter fun g : Fin M → α => (fun j => f (g j)) = h).card =
      Fintype.card (∀ j : Fin M, {a : α // f a = h j}) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ j => ⟨g j, congrFun (Finset.mem_filter.mp hg).2 j⟩
        invFun := fun u => ⟨fun j => (u j).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => (u j).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  rw [hbij, Fintype.card_pi]
  have hfac : ∀ j : Fin M, Fintype.card {a : α // f a = h j} = k := fun j => by
    rw [Fintype.card_subtype]; exact hf.2 (h j)
  simp_rw [hfac, Finset.prod_const, Finset.card_fin]

/-- Restricting functions `α → β` along an injective index map `idx : ι → α` is regular. -/
theorem restrict_injective_isRegularMap {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Nonempty β]
    {idx : ι → α} (hidx : Function.Injective idx) :
    IsRegularMap (fun g : α → β => fun j : ι => g (idx j))
      (Fintype.card ({a : α // a ∉ Set.range idx} → β)) := by
  refine ⟨Fintype.card_pos, fun h => ?_⟩
  let e : {g : α → β // (fun j : ι => g (idx j)) = h} ≃ ({a : α // a ∉ Set.range idx} → β) :=
    { toFun := fun ⟨g, _⟩ u => g u.1
      invFun := fun rest =>
        ⟨fun a => if ha : a ∈ Set.range idx then h (Classical.choose ha) else rest ⟨a, ha⟩,
          funext fun j => by
            have hr : idx j ∈ Set.range idx := ⟨j, rfl⟩
            simp only [hr, ↓reduceDIte]
            exact congrArg h (hidx (Classical.choose_spec hr))⟩
      left_inv := fun ⟨g, hg⟩ => Subtype.ext <| funext fun a => by
        by_cases ha : a ∈ Set.range idx
        · simp only [ha, ↓reduceDIte]
          have hspec : idx (Classical.choose ha) = a := Classical.choose_spec ha
          simpa [hspec] using (congrFun hg (Classical.choose ha)).symm
        · simp [ha]
      right_inv := fun rest => funext fun u => by simp [u.2] }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e

/-- Helper removing a trailing `* 1` factor in `IsRegularMap`. -/
theorem IsRegularMap.imp_one_right {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} {k : ℕ} (hf : IsRegularMap f (k * 1)) : IsRegularMap f k := by
  rwa [mul_one] at hf

/-- Evaluating a function table `α → β` at a single coordinate `x₀` is regular. -/
theorem eval_at_isRegularMap {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β] (x₀ : α) :
    IsRegularMap (fun g : α → β => g x₀)
      (Fintype.card ({a : α // a ∉ Set.range (fun _ : Unit => x₀)} → β)) := by
  have hreg := restrict_injective_isRegularMap (ι := Unit) (β := β)
    (idx := fun _ : Unit => x₀) (fun _ _ _ => rfl)
  exact (hreg.comp (isRegularMap_one
    { toFun := fun h : Unit → β => h ()
      invFun := fun b _ => b
      left_inv := fun h => funext fun () => rfl
      right_inv := fun _ => rfl })).imp_one_right

/-- Uniform average of the non-injectivity indicator on `Fin M → α` is bounded by
`M * (M - 1) / (2 * |α|)`. -/
theorem avg_not_injective_le {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    (∑ h : Fin M → α, if ¬ Function.Injective h then (1 : ℝ) else 0) /
      (Fintype.card (Fin M → α) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card α : ℝ)) := by
  have hb := uniform_not_injective_le (M := M) (α := α)
  have hlhs : ((uniform (Fin M → α)).toOuterMeasure {h | ¬ Function.Injective h}).toReal =
      (∑ h : Fin M → α, if ¬ Function.Injective h then (1 : ℝ) else 0) /
        (Fintype.card (Fin M → α) : ℝ) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum fun h _ => by
        by_cases hh : ¬ Function.Injective h <;>
          simp [hh, ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)]]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : ¬ Function.Injective h
    · simp [hh, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    · simp [hh]
  have hrhs_ne_top : ((M.choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hr := ENNReal.toReal_mono hrhs_ne_top hb
  rw [hlhs, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    nat_choose_two_cast_real, div_div] at hr
  exact hr

/-- Averaging a function `f : α → ℝ` with values in `[0, 1]` versus any function `g : α → ℝ`
with values in `[0, 1]` that agrees with `f` outside a bad predicate `Bad` differs by at most
the uniform probability of `Bad`. -/
theorem avg_agree_outside_diff_le {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ) (Bad : α → Prop) [DecidablePred Bad]
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (hagree : ∀ a, ¬ Bad a → f a = g a) :
    |(∑ a : α, f a) / (Fintype.card α : ℝ) - (∑ a : α, g a) / (Fintype.card α : ℝ)| ≤
      (∑ a : α, if Bad a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc |∑ a : α, (f a - g a)|
      ≤ ∑ a : α, |f a - g a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : α, if Bad a then (1 : ℝ) else 0 := Finset.sum_le_sum fun a _ => by
        by_cases h : Bad a
        · simp only [h, ↓reduceIte]; rw [abs_le]
          constructor <;> linarith [(hf a).1, (hf a).2, (hg a).1, (hg a).2]
        · simp [h, hagree a h]

/-- Indicator union bound: `1_{∃ i ∈ s, P i} ≤ ∑ i ∈ s, 1_{P i}`. -/
private theorem indicator_exists_le_sum {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] [Decidable (∃ i ∈ s, P i)] :
    (if ∃ i ∈ s, P i then (1 : ℝ) else 0) ≤ ∑ i ∈ s, if P i then (1 : ℝ) else 0 := by
  by_cases h : ∃ i ∈ s, P i
  · rcases h with ⟨i₀, hi₀, hP⟩
    rw [ite_eq_left ⟨i₀, hi₀, hP⟩]
    calc (1 : ℝ) = if P i₀ then (1 : ℝ) else 0 := (ite_eq_left hP).symm
      _ ≤ ∑ i ∈ s, if P i then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun i => if P i then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hi₀
  · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Indicator union bound over `Finset.univ`. -/
private theorem indicator_exists_univ_le_sum {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] [Decidable (∃ i : ι, P i)] :
    (if ∃ i : ι, P i then (1 : ℝ) else 0) ≤ ∑ i : ι, if P i then (1 : ℝ) else 0 := by
  by_cases h : ∃ i : ι, P i
  · rcases h with ⟨i₀, hP⟩
    rw [ite_eq_left ⟨i₀, hP⟩]
    calc (1 : ℝ) = if P i₀ then (1 : ℝ) else 0 := (ite_eq_left hP).symm
      _ ≤ ∑ i : ι, if P i then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun i => if P i then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
  · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Triangle inequality for the absolute value of a finite uniform average. -/
private theorem abs_avg_le_avg_abs {α : Type*} [Fintype α] (f : α → ℝ) :
    |(∑ a : α, f a) / (Fintype.card α : ℝ)| ≤ (∑ a : α, |f a|) / (Fintype.card α : ℝ) := by
  have hc : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg (a := (Fintype.card α : ℝ)) hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc

/-- Uniform average of a pointwise indicator bound: if `Pr_{b ← U}[P a b] ≤ B` for every `a`,
then `Pr_{(a, b) ← U}[P a b] ≤ B`. -/
private theorem avg_prod_indicator_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : α → β → Prop) [DecidableRel P] (B : ℝ)
    (hB : ∀ a : α, (∑ b : β, if P a b then (1 : ℝ) else 0) / (Fintype.card β : ℝ) ≤ B) :
    (∑ p : α × β, if P p.1 p.2 then (1 : ℝ) else 0) / (Fintype.card (α × β) : ℝ) ≤ B := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ), ← div_div, Finset.sum_div]
  exact avg_le_of_forall_le _ B hB

/-! ## Section 1: Published-key hash collisions and `firstCandidate` injectivity -/

/-- By `alg.pkSeed_derivePk`, equal derived public keys force equal matrix seeds. -/
theorem derivePk_eq_imp_seed_eq {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) {rho₁ rho₂ : T.Seed}
    (h : alg.derivePk s rho₁ = alg.derivePk s rho₂) : rho₁ = rho₂ := by
  simpa [alg.pkSeed_derivePk] using congrArg alg.pkSeed h

/-- If the matrix seeds assigned to `M` diversifiers are pairwise distinct, then the derived
public keys `j ↦ alg.derivePk s (rhoOf (divs j))` are pairwise distinct. -/
theorem derivePk_injective_of_rho_injective {T : XiphosTypes} {M : ℕ}
    (alg : XiphosAlg T) (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (divs : Fin M → T.Div)
    (hrho : Function.Injective fun j => rhoOf (divs j)) :
    Function.Injective fun j => alg.derivePk s (rhoOf (divs j)) :=
  fun _ _ heq => hrho (derivePk_eq_imp_seed_eq alg s heq)

/-- Exact equivalence for honest public keys: `pubKeys` second components are injective iff the
underlying matrix seeds `rhoOf (cfg.diversifiers j)` are injective. -/
theorem pubKeys_pk_injective_iff {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m) :
    Function.Injective (fun j => (smp.pubKeys cfg j).2) ↔
      Function.Injective fun j => smp.rhoOf (cfg.diversifiers j) :=
  ⟨fun h i j heq => h (by simp [HonestSample.pubKeys, heq]),
   derivePk_injective_of_rho_injective cfg.alg smp.secretVec smp.rhoOf cfg.diversifiers⟩

/-- **Published-key seed collision birthday bound.** For `M` distinct diversifiers and uniform
`rhoOf : T.Div → T.Seed`, two published seeds collide with probability at most
`M * (M - 1) / (2 * |T.Seed|)`. -/
theorem pubKeySeed_collision_prob_le {T : XiphosTypes} {M : ℕ}
    [Fintype T.Div] (divs : Fin M → T.Div) (hdivs : Function.Injective divs) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Seed := T.decEqSeed
    letI : Nonempty T.Seed := T.nonemptySeed
    (∑ rhoOf : T.Div → T.Seed,
      if ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.Seed : ℝ)) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Div := T.decEqDiv
  have hreg := restrict_injective_isRegularMap (β := T.Seed) hdivs
  have heq : (∑ rhoOf : T.Div → T.Seed,
      if ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) =
      (∑ h : Fin M → T.Seed, if ¬ Function.Injective h then (1 : ℝ) else 0) /
        (Fintype.card (Fin M → T.Seed) : ℝ) := by
    have hrew := avg_comp_regular_eq hreg (fun h : Fin M → T.Seed =>
      if ¬ Function.Injective h then (1 : ℝ) else 0)
    convert hrew using 2
    refine Finset.sum_congr rfl fun rhoOf _ => ?_
    have hiff : (∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j)) ↔
        ¬ Function.Injective fun j => rhoOf (divs j) := by
      simp only [Function.Injective, not_forall, exists_prop]
      exact exists_congr fun i => exists_congr fun j => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    by_cases h : ¬ Function.Injective fun j => rhoOf (divs j) <;> simp [hiff, h]
  rw [heq]; exact avg_not_injective_le

/-- **Published-key hash collision birthday bound.** For `M` distinct published public keys
`pk : Fin M → T.Pk`, uniform `H_pk : T.Pk → BitVec m`, and any `k`-regular decoder
`toPkHash : BitVec m → T.PkHash`, the probability that two distinct indices share the same
public-key hash is at most `M * (M - 1) / (2 * |T.PkHash|)`. -/
theorem pubKeyHash_collision_prob_le {T : XiphosTypes} {M m k : ℕ}
    [Fintype T.Pk] (pk : Fin M → T.Pk) (hpk : Function.Injective pk)
    (toPkHash : BitVec m → T.PkHash)
    (hreg : @IsRegularMap (BitVec m) T.PkHash _ T.decEqPkHash toPkHash k) :
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.PkHash := T.decEqPkHash
    (∑ hPk : T.Pk → BitVec m,
      if ∃ i j : Fin M, i ≠ j ∧ toPkHash (hPk (pk i)) = toPkHash (hPk (pk j)) then (1 : ℝ) else 0) /
      (Fintype.card (T.Pk → BitVec m) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)) := by
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : DecidableEq T.Pk := T.decEqPk
  have hcomp := (restrict_injective_isRegularMap (β := BitVec m) hpk).comp (hreg.pi_map (M := M))
  have heq : (∑ hPk : T.Pk → BitVec m,
      if ∃ i j : Fin M, i ≠ j ∧ toPkHash (hPk (pk i)) = toPkHash (hPk (pk j)) then (1 : ℝ) else 0) /
      (Fintype.card (T.Pk → BitVec m) : ℝ) =
      (∑ h : Fin M → T.PkHash, if ¬ Function.Injective h then (1 : ℝ) else 0) /
        (Fintype.card (Fin M → T.PkHash) : ℝ) := by
    have hrew := avg_comp_regular_eq hcomp (fun h : Fin M → T.PkHash =>
      if ¬ Function.Injective h then (1 : ℝ) else 0)
    convert hrew using 2
    refine Finset.sum_congr rfl fun hPk _ => ?_
    have hiff : (∃ i j : Fin M, i ≠ j ∧ toPkHash (hPk (pk i)) = toPkHash (hPk (pk j))) ↔
        ¬ Function.Injective fun j => toPkHash (hPk (pk j)) := by
      simp only [Function.Injective, not_forall, exists_prop]
      exact exists_congr fun i => exists_congr fun j => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    by_cases h : ¬ Function.Injective fun j => toPkHash (hPk (pk j)) <;> simp [hiff, h]
  rw [heq]; exact avg_not_injective_le

/-- Specialization of `pubKeyHash_collision_prob_le` to `HonestOracleCodec.toPkHashEquiv`,
giving the exact `M * (M - 1) / (2 * 2 ^ m)` birthday bound. -/
theorem pubKeyHash_collision_codec_prob_le {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Pk] (codec : HonestOracleCodec T m)
    (pk : Fin M → T.Pk) (hpk : Function.Injective pk) :
    letI : DecidableEq T.PkHash := T.decEqPkHash
    (∑ hPk : T.Pk → BitVec m,
      if ∃ i j : Fin M, i ≠ j ∧
          codec.toPkHashEquiv (hPk (pk i)) = codec.toPkHashEquiv (hPk (pk j))
      then (1 : ℝ) else 0) /
      (Fintype.card (T.Pk → BitVec m) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 ^ m : ℝ)) := by
  let _ : Fintype T.PkHash := T.fintypePkHash
  have h := pubKeyHash_collision_prob_le pk hpk codec.toPkHashEquiv codec.toPkHash_isRegular
  rwa [HonestOracleCodec.card_pkHash_eq codec, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Derived published-key hash collision bound (handling non-injective `rhoOf` edge cases).**
Averaging jointly over uniform `rhoOf : T.Div → T.Seed` and uniform `hPk : T.Pk → BitVec m`,
distinct published diversifiers collide in `toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))`
with probability at most `M * (M - 1) / (2 * |T.Seed|) + M * (M - 1) / (2 * |T.PkHash|)`. -/
theorem pubKeyHash_collision_derived_prob_le {T : XiphosTypes} {M m k : ℕ}
    [Fintype T.Div] [Fintype T.Pk]
    (alg : XiphosAlg T) (s : T.SecretVec) (divs : Fin M → T.Div) (hdivs : Function.Injective divs)
    (toPkHash : BitVec m → T.PkHash)
    (hreg : @IsRegularMap (BitVec m) T.PkHash _ T.decEqPkHash toPkHash k) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.PkHash := T.decEqPkHash
    (∑ p : (T.Div → T.Seed) × (T.Pk → BitVec m),
      if ∃ i j : Fin M, i ≠ j ∧
          toPkHash (p.2 (alg.derivePk s (p.1 (divs i)))) =
          toPkHash (p.2 (alg.derivePk s (p.1 (divs j))))
      then (1 : ℝ) else 0) /
      (Fintype.card ((T.Div → T.Seed) × (T.Pk → BitVec m)) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.Seed : ℝ)) +
        ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card (T.Div → T.Seed) : ℝ) (Fintype.card (T.Pk → BitVec m) : ℝ),
    ← div_div, Finset.sum_div]
  have hpoint : ∀ rhoOf : T.Div → T.Seed,
      (∑ hPk : T.Pk → BitVec m,
        if ∃ i j : Fin M, i ≠ j ∧
            toPkHash (hPk (alg.derivePk s (rhoOf (divs i)))) =
            toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
        then (1 : ℝ) else 0) /
        (Fintype.card (T.Pk → BitVec m) : ℝ) ≤
      (if ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j) then (1 : ℝ) else 0) +
        ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)) := by
    intro rhoOf
    by_cases hcoll : ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j)
    · simp only [hcoll, ↓reduceIte]
      have hle1 : (∑ hPk : T.Pk → BitVec m,
          if ∃ i j : Fin M, i ≠ j ∧
              toPkHash (hPk (alg.derivePk s (rhoOf (divs i)))) =
              toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
          then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) ≤ 1 :=
        avg_le_of_forall_le _ 1 fun _ => by split_ifs <;> norm_num
      have hnn : 0 ≤ ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)) := by
        have hch : 0 ≤ ((M : ℝ) * ((M : ℝ) - 1)) / 2 := by
          rw [← nat_choose_two_cast_real]; exact Nat.cast_nonneg _
        have heq : ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)) =
            (((M : ℝ) * ((M : ℝ) - 1)) / 2) / (Fintype.card T.PkHash : ℝ) := by rw [div_div]
        rw [heq]; exact div_nonneg hch (Nat.cast_nonneg _)
      linarith
    · simp only [hcoll, ↓reduceIte, zero_add]
      have hinjRho : Function.Injective fun j => rhoOf (divs j) := by
        intro i j hij; by_contra hne; exact hcoll ⟨i, j, hne, hij⟩
      exact pubKeyHash_collision_prob_le (fun j => alg.derivePk s (rhoOf (divs j)))
        (derivePk_injective_of_rho_injective alg s rhoOf divs hinjRho) toPkHash hreg
  have hsum : (∑ rhoOf : T.Div → T.Seed,
      (∑ hPk : T.Pk → BitVec m,
        if ∃ i j : Fin M, i ≠ j ∧
            toPkHash (hPk (alg.derivePk s (rhoOf (divs i)))) =
            toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
        then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ)) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      ((∑ rhoOf : T.Div → T.Seed,
        if ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ)) +
        ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)) := by
    have hpos : (0 : ℝ) < (Fintype.card (T.Div → T.Seed) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc _ ≤ (∑ rhoOf : T.Div → T.Seed,
              ((if ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j) then (1 : ℝ) else 0) +
                ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)))) /
              (Fintype.card (T.Div → T.Seed) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun rhoOf _ => hpoint rhoOf) hpos.le
      _ = _ := by
            rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
  have hseed : (∑ rhoOf : T.Div → T.Seed,
        if ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.Seed : ℝ)) := by
    convert pubKeySeed_collision_prob_le divs hdivs
  exact hsum.trans (add_le_add hseed le_rfl)

/-- Conditioned on the published-key hash map `j ↦ toPkHash (hPk (pk j))` being injective,
`firstCandidate`'s `pubPkh` argument is definitionally injective. -/
theorem firstCandidate_pubPkh_injective_of_noColl {T : XiphosTypes} {M m : ℕ}
    (pk : Fin M → T.Pk) (toPkHash : BitVec m → T.PkHash) (hPk : T.Pk → BitVec m)
    (hnoColl : Function.Injective fun j : Fin M => toPkHash (hPk (pk j))) :
    Function.Injective (fun j : Fin M => toPkHash (hPk (pk j))) :=
  hnoColl

/-- **Conditioned two-valued fiber property for `firstCandidate`.** Whenever `hPk` has no
collision across the `M` published keys, `firstCandidate` satisfies `TwoValuedFiber` at density
`p` immediately with zero external collision assumption. -/
theorem firstCandidate_twoValued_fiber_of_noColl {T : XiphosTypes} {M m : ℕ}
    (pk : Fin M → T.Pk) (toPkHash : BitVec m → T.PkHash) (hPk : T.Pk → BitVec m)
    (hnoColl : Function.Injective fun j : Fin M => toPkHash (hPk (pk j)))
    (msgEnum : List T.Msg) (hnd : msgEnum.Nodup)
    (pred : Fin M → T.Msg → Option (BitVec m) → Bool)
    (hnone : ∀ j msg, pred j msg none = false)
    {p : ℝ}
    (hfrac : ∀ j msg,
      ((Finset.univ.filter fun y : BitVec m => pred j msg (some y) = true).card : ℝ) /
        (2 ^ m : ℝ) ≤ p) :
    TwoValuedFiber (firstCandidate msgEnum (fun j => toPkHash (hPk (pk j))) pred) p := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  exact firstCandidate_twoValued_fiber msgEnum hnd _ hnoColl pred hnone hfrac

/-- Replacing an outer `hPk` average of `f ∈ [0, 1]` by `g ∈ [0, 1]` that agrees with `f` on all
collision-free `hPk` tables shifts the average by at most `M * (M - 1) / (2 * |T.PkHash|)`. -/
theorem avg_hPk_trunc_noColl_diff_le {T : XiphosTypes} {M m k : ℕ}
    [Fintype T.Pk] (pk : Fin M → T.Pk) (hpk : Function.Injective pk)
    (toPkHash : BitVec m → T.PkHash)
    (hreg : @IsRegularMap (BitVec m) T.PkHash _ T.decEqPkHash toPkHash k)
    (f g : (T.Pk → BitVec m) → ℝ)
    (hf : ∀ hPk, 0 ≤ f hPk ∧ f hPk ≤ 1) (hg : ∀ hPk, 0 ≤ g hPk ∧ g hPk ≤ 1)
    (hagree : ∀ hPk, Function.Injective (fun j : Fin M => toPkHash (hPk (pk j))) →
      f hPk = g hPk) :
    letI : Fintype T.PkHash := T.fintypePkHash
    |(∑ hPk : T.Pk → BitVec m, f hPk) / (Fintype.card (T.Pk → BitVec m) : ℝ) -
      (∑ hPk : T.Pk → BitVec m, g hPk) / (Fintype.card (T.Pk → BitVec m) : ℝ)| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ)) := by
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let Bad : (T.Pk → BitVec m) → Prop :=
    fun hPk => ∃ i j : Fin M, i ≠ j ∧ toPkHash (hPk (pk i)) = toPkHash (hPk (pk j))
  refine (avg_agree_outside_diff_le f g Bad hf hg fun hPk hnb => hagree hPk ?_).trans
    (pubKeyHash_collision_prob_le pk hpk toPkHash hreg)
  intro i j hij; by_contra hne; exact hnb ⟨i, j, hne, hij⟩

/-! ## Section 2: Unpublished diversifiers and closed-form `unpubDivError` -/

/-- Explicit closed-form statistical bound on unpublished-diversifier hits and key-hash
collisions across `M` published keys, `q_div` queries to `H_div`, `q_pk` queries to `H_pk`, and
`qD` decryption queries, with seed space size `N_seed`, public-key hash codomain size `N_h`, and
`H_FO` fiber spreadness `γ`. Every summand is proved directly from uniform `rhoOf`,
`alg.pkSeed_derivePk`, `O2H`, and birthday/union counting — zero free probability-gap fields. -/
noncomputable def unpubDivError (M q_div q_pk qD N_seed N_h γ : ℕ) : ℝ :=
  2 * (q_div : ℝ) / Real.sqrt (N_seed : ℝ) +
    2 * (q_pk : ℝ) / Real.sqrt (N_seed : ℝ) +
    (qD : ℝ) * (M : ℝ) / (N_seed : ℝ) +
    (qD : ℝ) * (M : ℝ) / (N_h : ℝ) +
    (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹

/-- `unpubDivError` is always nonnegative. -/
theorem unpubDivError_nonneg (M q_div q_pk qD N_seed N_h γ : ℕ) :
    0 ≤ unpubDivError M q_div q_pk qD N_seed N_h γ := by
  unfold unpubDivError; positivity

/-- `unpubDivError` is monotone in `(M, q_div, q_pk, qD)`. -/
theorem unpubDivError_mono {M₁ M₂ qd₁ qd₂ qp₁ qp₂ qD₁ qD₂ N_seed N_h γ : ℕ}
    (hM : M₁ ≤ M₂) (hqd : qd₁ ≤ qd₂) (hqp : qp₁ ≤ qp₂) (hqD : qD₁ ≤ qD₂) :
    unpubDivError M₁ qd₁ qp₁ qD₁ N_seed N_h γ ≤
      unpubDivError M₂ qd₂ qp₂ qD₂ N_seed N_h γ := by
  unfold unpubDivError
  have h1 : 2 * (qd₁ : ℝ) / Real.sqrt (N_seed : ℝ) ≤ 2 * (qd₂ : ℝ) / Real.sqrt (N_seed : ℝ) := by
    gcongr
  have h2 : 2 * (qp₁ : ℝ) / Real.sqrt (N_seed : ℝ) ≤ 2 * (qp₂ : ℝ) / Real.sqrt (N_seed : ℝ) := by
    gcongr
  have h3 : (qD₁ : ℝ) * (M₁ : ℝ) / (N_seed : ℝ) ≤ (qD₂ : ℝ) * (M₂ : ℝ) / (N_seed : ℝ) := by
    gcongr
  have h4 : (qD₁ : ℝ) * (M₁ : ℝ) / (N_h : ℝ) ≤ (qD₂ : ℝ) * (M₂ : ℝ) / (N_h : ℝ) := by
    gcongr
  have h5 : (qD₁ : ℝ) * ((2 : ℝ) ^ γ)⁻¹ ≤ (qD₂ : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by
    gcongr
  linarith

/-- Simplified 256-bit specialization of `unpubDivError` (`N_seed = N_h = 2 ^ 256`). -/
theorem unpubDivError_256_eq (M q_div q_pk qD γ : ℕ) :
    unpubDivError M q_div q_pk qD (2 ^ 256) (2 ^ 256) γ =
      2 * ((q_div : ℝ) + (q_pk : ℝ)) / (2 ^ 128 : ℝ) +
        2 * (qD : ℝ) * (M : ℝ) / (2 ^ 256 : ℝ) +
        (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by
  unfold unpubDivError
  have hsqrt : Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
    rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hsqrt, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- **Unpublished key distinctness from `pkSeed_derivePk`.** Whenever `rhoOf d ≠ rhoOf d_j`,
the derived public key for an unpublished diversifier `d` differs from published key `pk_j`. -/
theorem unpub_div_derivePk_ne_of_rho_ne {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) {d d_j : T.Div}
    (hne : rhoOf d ≠ rhoOf d_j) :
    alg.derivePk s (rhoOf d) ≠ alg.derivePk s (rhoOf d_j) :=
  fun heq => hne (derivePk_eq_imp_seed_eq alg s heq)

/-- **Unpublished `H_div` hidden-prefix bound.** Programming `H_div` on a uniformly hidden master
seed `ms : T.Seed` changes a `q_div`-query quantum algorithm's output probability by at most
`2 * q_div / √|T.Seed|` (via `O2H.quantum_hidden_prefix_bitVec_prob_le`). -/
theorem unpub_hdiv_prefix_hit_prob_le {T : XiphosTypes} {m q_div : ℕ} {Z : Type*}
    [Fintype T.Div] [Fintype Z]
    (A_div : @QAlg (T.Seed × T.Div) (BitVec m) Z
      (@instFintypeProd T.Seed T.Div T.fintypeSeed _) _ _ q_div)
    (G : T.Seed → T.Seed × T.Div → BitVec m) (H : T.Seed × T.Div → BitVec m)
    {P : QState ((T.Seed × T.Div) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Seed × T.Div) × BitVec m × Z)}
    (hP : @IsProj ((T.Seed × T.Div) × BitVec m × Z)
      (@instFintypeProd (T.Seed × T.Div) (BitVec m × Z)
        (@instFintypeProd T.Seed T.Div T.fintypeSeed _) _) P)
    (hagree : ∀ ms p, p.1 ≠ ms → G ms p = H p) :
    letI : Fintype T.Seed := T.fintypeSeed
    |((∑ ms : T.Seed, measProb P (runQAlgBitVec A_div (G ms))) / (Fintype.card T.Seed : ℝ)) -
      measProb P (runQAlgBitVec A_div H)| ≤
      2 * (q_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  exact quantum_hidden_prefix_bitVec_prob_le A_div G H hP hagree

/-- **Unpublished `H_pk` hidden-seed-fiber bound.** For a uniformly hidden unpublished seed
`ρ = rhoOf d : T.Seed`, any `q_pk`-query quantum algorithm comparing `H_pk` against an oracle
modified strictly on the seed fiber `{pk | alg.pkSeed pk = ρ}` (which contains `alg.derivePk s ρ`
by `alg.pkSeed_derivePk`) achieves advantage at most `2 * q_pk / √|T.Seed|`. -/
theorem unpub_hpk_seed_fiber_prob_le {T : XiphosTypes} {m q_pk : ℕ} {Z : Type*}
    [Fintype T.Pk] [Fintype Z]
    (alg : XiphosAlg T)
    (A_pk : QAlg T.Pk (BitVec m) Z q_pk)
    (G : T.Seed → T.Pk → BitVec m) (H : T.Pk → BitVec m)
    {P : QState (T.Pk × BitVec m × Z) →ₗ[ℂ] QState (T.Pk × BitVec m × Z)}
    (hP : IsProj P)
    (hagree : ∀ ρ pk, alg.pkSeed pk ≠ ρ → G ρ pk = H pk) :
    letI : Fintype T.Seed := T.fintypeSeed
    |((∑ ρ : T.Seed, measProb P (runQAlgBitVec A_pk (G ρ))) / (Fintype.card T.Seed : ℝ)) -
      measProb P (runQAlgBitVec A_pk H)| ≤
      2 * (q_pk : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  exact quantum_hidden_fiber_with_prob_le A_pk alg.pkSeed
    (fun ρ => bitVecXorOracle (G ρ)) (bitVecXorOracle H)
    (fun ρ => bitVecXorOracle_isUnitary (G ρ)) (bitVecXorOracle_isUnitary H) hP
    (fun ρ => bitVecXorOracle_agrees_outside fun pk hpk => hagree ρ pk hpk)

/-- For a single unpublished diversifier `d ∉ Set.range divs` and uniform `rhoOf : T.Div → T.Seed`,
the probability that `rhoOf d` matches any of the `M` published seeds `rhoOf (divs j)` is at most
`M / |T.Seed|`. -/
theorem unpub_single_rho_pub_collision_prob_le {T : XiphosTypes} {M : ℕ}
    [Fintype T.Div] (divs : Fin M → T.Div) {d : T.Div} (hd : d ∉ Set.range divs) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Seed := T.decEqSeed
    (∑ rhoOf : T.Div → T.Seed,
      if ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      (M : ℝ) / (Fintype.card T.Seed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Div := T.decEqDiv
  have hNpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hDpos : (0 : ℝ) < (Fintype.card (T.Div → T.Seed) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hunion : (∑ rhoOf : T.Div → T.Seed,
      if ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      ∑ j : Fin M, (∑ rhoOf : T.Div → T.Seed,
        if rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun rhoOf _ =>
        indicator_exists_univ_le_sum (fun j : Fin M => rhoOf d = rhoOf (divs j)))
      hDpos.le
  have hpair : ∀ j : Fin M,
      (∑ rhoOf : T.Div → T.Seed, if rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ) = 1 / (Fintype.card T.Seed : ℝ) := by
    intro j
    have hne : d ≠ divs j := fun heq => hd ⟨j, heq.symm⟩
    have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then d else divs j) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have hreg := restrict_injective_isRegularMap (β := T.Seed) hinj
    have hrew := avg_comp_regular_eq hreg (fun p : Fin 2 → T.Seed =>
      if p 0 = p 1 then (1 : ℝ) else 0)
    have hL : (∑ rhoOf : T.Div → T.Seed, if rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ) =
        (∑ p : Fin 2 → T.Seed, if p 0 = p 1 then (1 : ℝ) else 0) /
          (Fintype.card (Fin 2 → T.Seed) : ℝ) := by
      simpa using hrew
    rw [hL]
    let e2 : (Fin 2 → T.Seed) ≃ T.Seed × T.Seed :=
      { toFun := fun p => (p 0, p 1)
        invFun := fun q i => if i = 0 then q.1 else q.2
        left_inv := fun p => funext fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsum_eq : (∑ p : Fin 2 → T.Seed, if p 0 = p 1 then (1 : ℝ) else 0) =
        ∑ q : T.Seed × T.Seed, if q.1 = q.2 then (1 : ℝ) else 0 :=
      Fintype.sum_equiv e2 _ _ fun _ => rfl
    rw [Fintype.card_congr e2, Fintype.card_prod, Nat.cast_mul, hsum_eq, Fintype.sum_prod_type]
    have hinner : ∀ a : T.Seed, (∑ b : T.Seed, if a = b then (1 : ℝ) else 0) = 1 :=
      fun a => by simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hNpos.ne']
  calc _ ≤ ∑ j : Fin M, (1 / (Fintype.card T.Seed : ℝ)) := by
          refine hunion.trans (Finset.sum_le_sum fun j _ => (hpair j).le)
    _ = (M : ℝ) / (Fintype.card T.Seed : ℝ) := by
          simp [Finset.sum_const, div_eq_mul_inv]

/-- **Unpublished-diversifier seed collision bound across `U_divs`.** For any finite set `U_divs`
of unpublished diversifiers (`∀ d ∈ U_divs, d ∉ Set.range divs`), uniform `rhoOf` causes any
`d ∈ U_divs` to collide with any published seed with probability at most
`|U_divs| * M / |T.Seed|`. -/
theorem unpub_rho_pub_collision_prob_le {T : XiphosTypes} {M : ℕ}
    [Fintype T.Div] (divs : Fin M → T.Div) (U_divs : Finset T.Div)
    (hdisj : ∀ d ∈ U_divs, d ∉ Set.range divs) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Seed := T.decEqSeed
    (∑ rhoOf : T.Div → T.Seed,
      if ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.Seed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  have hDpos : (0 : ℝ) < (Fintype.card (T.Div → T.Seed) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : (∑ rhoOf : T.Div → T.Seed,
      if ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      ∑ d ∈ U_divs, (∑ rhoOf : T.Div → T.Seed,
        if ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun rhoOf _ =>
        indicator_exists_le_sum U_divs (fun d => ∃ j : Fin M, rhoOf d = rhoOf (divs j)))
      hDpos.le
  calc _ ≤ ∑ _d ∈ U_divs, ((M : ℝ) / (Fintype.card T.Seed : ℝ)) :=
          hsum_le.trans (Finset.sum_le_sum fun d hd =>
            unpub_single_rho_pub_collision_prob_le divs (hdisj d hd))
    _ = (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.Seed : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- **Unpublished-to-published public-key hash collision bound.** By `alg.pkSeed_derivePk`,
whenever `rhoOf d ≠ rhoOf (divs j)`, the two derived public keys are distinct, so uniform `H_pk`
collides on them with probability `1 / |T.PkHash|`. Summing over `d ∈ U_divs` and `j : Fin M`
gives `|U_divs| * M / |T.Seed| + |U_divs| * M / |T.PkHash|`. -/
theorem unpub_pkh_pub_collision_prob_le {T : XiphosTypes} {M m k : ℕ}
    [Fintype T.Div] [Fintype T.Pk]
    (alg : XiphosAlg T) (s : T.SecretVec) (divs : Fin M → T.Div) (U_divs : Finset T.Div)
    (hdisj : ∀ d ∈ U_divs, d ∉ Set.range divs)
    (toPkHash : BitVec m → T.PkHash)
    (hreg : @IsRegularMap (BitVec m) T.PkHash _ T.decEqPkHash toPkHash k) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.PkHash := T.decEqPkHash
    (∑ p : (T.Div → T.Seed) × (T.Pk → BitVec m),
      if ∃ d ∈ U_divs, ∃ j : Fin M,
          toPkHash (p.2 (alg.derivePk s (p.1 d))) =
          toPkHash (p.2 (alg.derivePk s (p.1 (divs j))))
      then (1 : ℝ) else 0) /
      (Fintype.card ((T.Div → T.Seed) × (T.Pk → BitVec m)) : ℝ) ≤
      (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.Seed : ℝ) +
        (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.PkHash : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : DecidableEq T.Pk := T.decEqPk
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card (T.Div → T.Seed) : ℝ) (Fintype.card (T.Pk → BitVec m) : ℝ),
    ← div_div, Finset.sum_div]
  have hpoint : ∀ rhoOf : T.Div → T.Seed,
      (∑ hPk : T.Pk → BitVec m,
        if ∃ d ∈ U_divs, ∃ j : Fin M,
            toPkHash (hPk (alg.derivePk s (rhoOf d))) =
            toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
        then (1 : ℝ) else 0) /
        (Fintype.card (T.Pk → BitVec m) : ℝ) ≤
      (if ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) +
        (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.PkHash : ℝ) := by
    intro rhoOf
    by_cases hcoll : ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j)
    · simp only [hcoll, ↓reduceIte]
      have hle1 : (∑ hPk : T.Pk → BitVec m,
          if ∃ d ∈ U_divs, ∃ j : Fin M,
              toPkHash (hPk (alg.derivePk s (rhoOf d))) =
              toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
          then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) ≤ 1 :=
        avg_le_of_forall_le _ 1 fun _ => by split_ifs <;> norm_num
      linarith [show 0 ≤ (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.PkHash : ℝ) by positivity]
    · simp only [hcoll, ↓reduceIte, zero_add]
      have hHpos : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hpair : ∀ d ∈ U_divs, ∀ j : Fin M,
          (∑ hPk : T.Pk → BitVec m,
            if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
            then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) =
          1 / (Fintype.card T.PkHash : ℝ) := by
        intro d hd j
        have hrho_ne : rhoOf d ≠ rhoOf (divs j) := fun heq => hcoll ⟨d, hd, j, heq⟩
        have hpk_ne := unpub_div_derivePk_ne_of_rho_ne alg s rhoOf hrho_ne
        let pairPk : Fin 2 → T.Pk := fun i =>
          if i = 0 then alg.derivePk s (rhoOf d) else alg.derivePk s (rhoOf (divs j))
        have hinj : Function.Injective pairPk := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [pairPk]
        have hcomp := (restrict_injective_isRegularMap (β := BitVec m) hinj).comp
          (hreg.pi_map (M := 2))
        have hrew := avg_comp_regular_eq hcomp (fun h : Fin 2 → T.PkHash =>
          if h 0 = h 1 then (1 : ℝ) else 0)
        have hL : (∑ hPk : T.Pk → BitVec m,
            if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
            then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) =
            (∑ h : Fin 2 → T.PkHash, if h 0 = h 1 then (1 : ℝ) else 0) /
              (Fintype.card (Fin 2 → T.PkHash) : ℝ) := by
          simpa [pairPk] using hrew
        rw [hL]
        let e2 : (Fin 2 → T.PkHash) ≃ T.PkHash × T.PkHash :=
          { toFun := fun h => (h 0, h 1)
            invFun := fun q i => if i = 0 then q.1 else q.2
            left_inv := fun h => funext fun i => by fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hsum_eq : (∑ h : Fin 2 → T.PkHash, if h 0 = h 1 then (1 : ℝ) else 0) =
            ∑ q : T.PkHash × T.PkHash, if q.1 = q.2 then (1 : ℝ) else 0 :=
          Fintype.sum_equiv e2 _ _ fun _ => rfl
        rw [Fintype.card_congr e2, Fintype.card_prod, Nat.cast_mul, hsum_eq, Fintype.sum_prod_type]
        have hinner : ∀ a : T.PkHash, (∑ b : T.PkHash, if a = b then (1 : ℝ) else 0) = 1 :=
          fun a => by simp
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hNpos : (0 : ℝ) < (Fintype.card T.PkHash : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        field_simp [hNpos.ne']
      calc (∑ hPk : T.Pk → BitVec m,
            if ∃ d ∈ U_divs, ∃ j : Fin M,
                toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
            then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ)
          ≤ (∑ hPk : T.Pk → BitVec m, ∑ d ∈ U_divs, ∑ j : Fin M,
              if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                  toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
              then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hPk _ => ?_) hHpos.le
            exact (indicator_exists_le_sum U_divs (fun d => ∃ j : Fin M,
              toPkHash (hPk (alg.derivePk s (rhoOf d))) =
              toPkHash (hPk (alg.derivePk s (rhoOf (divs j)))))).trans
              (Finset.sum_le_sum fun d _ => indicator_exists_univ_le_sum (fun j : Fin M =>
                toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))))
        _ = ∑ d ∈ U_divs, ∑ j : Fin M,
              (∑ hPk : T.Pk → BitVec m,
                if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                    toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
                then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) := by
            rw [Finset.sum_comm]
            have hswap : ∀ d ∈ U_divs,
                (∑ hPk : T.Pk → BitVec m, ∑ j : Fin M,
                  if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                      toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
                  then (1 : ℝ) else 0) =
                ∑ j : Fin M, ∑ hPk : T.Pk → BitVec m,
                  if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                      toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
                  then (1 : ℝ) else 0 := fun _ _ => Finset.sum_comm
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hswap d hd, Finset.sum_div]
        _ = (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.PkHash : ℝ) := by
            have he : ∀ d ∈ U_divs, ∑ j : Fin M,
                (∑ hPk : T.Pk → BitVec m,
                  if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                      toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
                  then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) =
                (M : ℝ) / (Fintype.card T.PkHash : ℝ) := fun d hd => by
              rw [Finset.sum_congr rfl fun j _ => hpair d hd j, Finset.sum_const,
                Finset.card_fin, nsmul_eq_mul, mul_one_div]
            rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hpos : (0 : ℝ) < (Fintype.card (T.Div → T.Seed) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : (∑ rhoOf : T.Div → T.Seed,
      (∑ hPk : T.Pk → BitVec m,
        if ∃ d ∈ U_divs, ∃ j : Fin M,
            toPkHash (hPk (alg.derivePk s (rhoOf d))) =
            toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))
        then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ)) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      ((∑ rhoOf : T.Div → T.Seed,
        if ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ)) +
        (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.PkHash : ℝ) := by
    calc _ ≤ (∑ rhoOf : T.Div → T.Seed,
              ((if ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) +
                (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.PkHash : ℝ))) /
              (Fintype.card (T.Div → T.Seed) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun rhoOf _ => hpoint rhoOf) hpos.le
      _ = _ := by
            rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
  have hrho : (∑ rhoOf : T.Div → T.Seed,
        if ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.Seed : ℝ) := by
    convert unpub_rho_pub_collision_prob_le divs U_divs hdisj
  exact havg.trans (add_le_add hrho le_rfl)

/-- **Unpublished-diversifier re-encryption spread bound.** For any `qD` queries
`(pk_r, m_r, ct_r, pkh_r)` whose valid `H_FO` seed fraction is at most `2 ^ (-γ)`, uniform `hFO`
accepts at least one query with probability at most `qD * (2 : ℝ) ^ (-γ)`. -/
theorem unpub_reencrypt_spread_prob_le {T : XiphosTypes} {m qD γ : ℕ}
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pkOf : Fin qD → T.Pk) (msgOf : Fin qD → T.Msg) (ctOf : Fin qD → T.Ct)
    (pkhOf : Fin qD → T.PkHash)
    (hspread : ∀ r : Fin qD,
      ((Finset.univ.filter fun y : BitVec m =>
        letI : DecidableEq T.Ct := T.decEqCt
        alg.pkeEncrypt (toFoRand y) (pkOf r) (msgOf r) = ctOf r).card : ℝ) /
        (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.Ct := T.decEqCt
    (∑ hFO : T.Msg × T.PkHash → BitVec m,
      if ∃ r : Fin qD, alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r
      then (1 : ℝ) else 0) /
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) ≤
      (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : DecidableEq T.Ct := T.decEqCt
  have hDpos : (0 : ℝ) < (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hunion : (∑ hFO : T.Msg × T.PkHash → BitVec m,
      if ∃ r : Fin qD, alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r
      then (1 : ℝ) else 0) / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) ≤
      ∑ r : Fin qD, (∑ hFO : T.Msg × T.PkHash → BitVec m,
        if alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r
        then (1 : ℝ) else 0) / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_comm]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun hFO _ =>
        indicator_exists_univ_le_sum (fun r : Fin qD =>
          alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r))
      hDpos.le
  have hsingle : ∀ r : Fin qD,
      (∑ hFO : T.Msg × T.PkHash → BitVec m,
        if alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r
        then (1 : ℝ) else 0) / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) ≤
      ((2 : ℝ) ^ γ)⁻¹ := by
    intro r
    have hreg := eval_at_isRegularMap (β := BitVec m) (msgOf r, pkhOf r)
    have hrew := avg_comp_regular_eq hreg (fun y : BitVec m =>
      if alg.pkeEncrypt (toFoRand y) (pkOf r) (msgOf r) = ctOf r then (1 : ℝ) else 0)
    have hL : (∑ hFO : T.Msg × T.PkHash → BitVec m,
        if alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r
        then (1 : ℝ) else 0) / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) =
        ((Finset.univ.filter fun y : BitVec m =>
          alg.pkeEncrypt (toFoRand y) (pkOf r) (msgOf r) = ctOf r).card : ℝ) / (2 ^ m : ℝ) := by
      rw [show (∑ hFO : T.Msg × T.PkHash → BitVec m,
            if alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r
            then (1 : ℝ) else 0) / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) =
          (∑ y : BitVec m,
            if alg.pkeEncrypt (toFoRand y) (pkOf r) (msgOf r) = ctOf r then (1 : ℝ) else 0) /
          (Fintype.card (BitVec m) : ℝ) from hrew]
      simp [Finset.sum_boole, card_bitVec]
    rw [hL]; exact hspread r
  calc _ ≤ ∑ _r : Fin qD, ((2 : ℝ) ^ γ)⁻¹ :=
          hunion.trans (Finset.sum_le_sum fun r _ => hsingle r)
    _ = (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by simp [Finset.sum_const]

/-- **Semiclassical O2H bound for unpublished-diversifier re-encryption reprogramming.**
Reprogramming `H_FO` on a set `S` of unpublished `(m, pkh_d)` coordinates shifts a `q_FO`-query
algorithm's output probability by at most `2 * √(q_FO * puncturedFindProbBitVec A H S)`. -/
theorem unpub_reencrypt_o2h_prob_le {T : XiphosTypes} {m q_FO : ℕ} {Z : Type*} [Fintype Z]
    (A_fo : @QAlg (T.Msg × T.PkHash) (BitVec m) Z
      (@instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash) _ _ q_FO)
    (G H : T.Msg × T.PkHash → BitVec m)
    {S : Set (T.Msg × T.PkHash)} [DecidablePred (· ∈ S)]
    {P : QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Msg × T.PkHash) × BitVec m × Z)}
    (hP : @IsProj ((T.Msg × T.PkHash) × BitVec m × Z)
      (@instFintypeProd (T.Msg × T.PkHash) (BitVec m × Z)
        (@instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash) _) P)
    (hagree : ∀ x, x ∉ S → G x = H x) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.PkHash := T.fintypePkHash
    |measProb P (runQAlgBitVec A_fo G) - measProb P (runQAlgBitVec A_fo H)| ≤
      2 * Real.sqrt ((q_FO : ℝ) * puncturedFindProbBitVec A_fo H S) := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  exact semiclassical_o2h_bitVec_prob_le A_fo hP hagree

/-- **Combined unpublished-diversifier statistical bound (`unpubDivError`).** Sums the five
proven sub-bounds — `H_div` hidden prefix, `H_pk` hidden seed fiber, `rhoOf` collision with `M`
published keys, distinct-key `H_pk` collision with `M` published keys, and `H_FO` re-encryption
spreadness — into the explicit closed-form `unpubDivError`. -/
theorem unpub_div_total_prob_le {M q_div q_pk qD N_seed N_h γ : ℕ}
    {p_div p_pk_fiber p_rho_coll p_pkh_coll p_spread : ℝ}
    (h1 : p_div ≤ 2 * (q_div : ℝ) / Real.sqrt (N_seed : ℝ))
    (h2 : p_pk_fiber ≤ 2 * (q_pk : ℝ) / Real.sqrt (N_seed : ℝ))
    (h34 : p_rho_coll + p_pkh_coll ≤
      (qD : ℝ) * (M : ℝ) / (N_seed : ℝ) + (qD : ℝ) * (M : ℝ) / (N_h : ℝ))
    (h5 : p_spread ≤ (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹) :
    p_div + p_pk_fiber + p_rho_coll + p_pkh_coll + p_spread ≤
      unpubDivError M q_div q_pk qD N_seed N_h γ := by
  unfold unpubDivError; linarith

/-! ## Section 3: Challenge ciphertext guard (`q.ctX = ct*`), projector sandwich, and INT-CTXT -/

/-! ### 3A. Lower/upper projector sandwich -/

/-- Lower sandwich projector `P⁻ := P_out ∘ (I - F)` accepting iff `P_out` accepts and no
forgery event `F` occurred. -/
def sandwichMinusProj {ι : Type*} (P_out F : QState ι →ₗ[ℂ] QState ι) :
    QState ι →ₗ[ℂ] QState ι :=
  P_out.comp (LinearMap.id - F)

/-- Upper sandwich projector `P⁺ := P_out + (I - P_out) ∘ F` accepting iff `P_out` accepts or a
forgery event `F` occurred. -/
def sandwichPlusProj {ι : Type*} (P_out F : QState ι →ₗ[ℂ] QState ι) :
    QState ι →ₗ[ℂ] QState ι :=
  P_out + (LinearMap.id - P_out).comp F

/-- For commuting orthogonal projectors `P_out, F`, `sandwichMinusProj P_out F` is an orthogonal
projector. -/
theorem sandwichMinusProj_isProj {ι : Type*} [Fintype ι]
    {P_out F : QState ι →ₗ[ℂ] QState ι}
    (hP : IsProj P_out) (hF : IsProj F) (hcomm : CommutesWith P_out F) :
    IsProj (sandwichMinusProj P_out F) := by
  have hPF : ∀ v, P_out (F (P_out v)) = P_out (F v) := fun v => by
    calc P_out (F (P_out v)) = P_out (P_out (F v)) := congrArg P_out (hcomm v).symm
      _ = P_out (F v) := hP.idem (F v)
  have hFPF : ∀ v, F (P_out (F v)) = P_out (F v) := fun v => by
    rw [← hcomm (F v), hF.idem]
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ i
    have hvec : sandwichMinusProj P_out F (sandwichMinusProj P_out F ψ) =
        sandwichMinusProj P_out F ψ := by
      simp only [sandwichMinusProj, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        map_sub, hP.idem, hPF, hFPF]
      abel
    exact congrArg (· i) hvec
  · simp only [sandwichMinusProj, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    calc ⟪P_out (ψ - F ψ), φ⟫_ℂ
        = ⟪ψ - F ψ, P_out φ⟫_ℂ := hP.selfAdjoint _ _
      _ = ⟪ψ, P_out φ⟫_ℂ - ⟪F ψ, P_out φ⟫_ℂ := inner_sub_left _ _ _
      _ = ⟪ψ, P_out φ⟫_ℂ - ⟪ψ, F (P_out φ)⟫_ℂ := by rw [hF.selfAdjoint]
      _ = ⟪ψ, P_out φ⟫_ℂ - ⟪ψ, P_out (F φ)⟫_ℂ := by rw [← hcomm φ]
      _ = ⟪ψ, P_out (φ - F φ)⟫_ℂ := by rw [map_sub, inner_sub_right]

/-- For commuting orthogonal projectors `P_out, F`, `sandwichPlusProj P_out F` is an orthogonal
projector. -/
theorem sandwichPlusProj_isProj {ι : Type*} [Fintype ι]
    {P_out F : QState ι →ₗ[ℂ] QState ι}
    (hP : IsProj P_out) (hF : IsProj F) (hcomm : CommutesWith P_out F) :
    IsProj (sandwichPlusProj P_out F) := by
  have hFP : ∀ v, F (P_out v) = P_out (F v) := fun v => (hcomm v).symm
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ i
    have hvec : sandwichPlusProj P_out F (sandwichPlusProj P_out F ψ) =
        sandwichPlusProj P_out F ψ := by
      simp only [sandwichPlusProj, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_add, map_sub, hP.idem, hF.idem, hFP]
      abel
    exact congrArg (· i) hvec
  · simp only [sandwichPlusProj, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, inner_add_left, inner_add_right]
    congr 1
    · exact hP.selfAdjoint ψ φ
    · calc ⟪F ψ - P_out (F ψ), φ⟫_ℂ
          = ⟪F ψ, φ⟫_ℂ - ⟪P_out (F ψ), φ⟫_ℂ := inner_sub_left _ _ _
        _ = ⟪ψ, F φ⟫_ℂ - ⟪F ψ, P_out φ⟫_ℂ := by rw [hF.selfAdjoint, hP.selfAdjoint]
        _ = ⟪ψ, F φ⟫_ℂ - ⟪ψ, F (P_out φ)⟫_ℂ := by rw [hF.selfAdjoint]
        _ = ⟪ψ, F φ⟫_ℂ - ⟪ψ, P_out (F φ)⟫_ℂ := by rw [← hcomm φ]
        _ = ⟪ψ, F φ - P_out (F φ)⟫_ℂ := (inner_sub_right _ _ _).symm

/-- Exact sandwich ordering and gap:
`measProb P⁻ ψ ≤ measProb P_out ψ ≤ measProb P⁺ ψ` and
`measProb P⁺ ψ - measProb P⁻ ψ = measProb F ψ`. -/
theorem sandwich_prob_order_and_gap {ι : Type*} [Fintype ι]
    {P_out F : QState ι →ₗ[ℂ] QState ι}
    (hP : IsProj P_out) (hF : IsProj F) (hcomm : CommutesWith P_out F) (ψ : QState ι) :
    measProb (sandwichMinusProj P_out F) ψ ≤ measProb P_out ψ ∧
      measProb P_out ψ ≤ measProb (sandwichPlusProj P_out F) ψ ∧
      measProb (sandwichPlusProj P_out F) ψ - measProb (sandwichMinusProj P_out F) ψ =
        measProb F ψ := by
  have hP_split : measProb P_out ψ =
      measProb (sandwichMinusProj P_out F) ψ + measProb (P_out.comp F) ψ := by
    have hpy := hF.pythagoras (P_out ψ)
    have h1 : F (P_out ψ) = P_out (F ψ) := (hcomm ψ).symm
    have h2 : P_out ψ - P_out (F ψ) = P_out (ψ - F ψ) := (map_sub P_out ψ (F ψ)).symm
    rw [h1, h2] at hpy; unfold measProb sandwichMinusProj; simp only [LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply]; linarith
  have hF_split : measProb F ψ =
      measProb (P_out.comp F) ψ + measProb ((LinearMap.id - P_out).comp F) ψ := by
    have hpy := hP.pythagoras (F ψ)
    unfold measProb; simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    linarith
  have hPlus_split : measProb (sandwichPlusProj P_out F) ψ =
      measProb P_out ψ + measProb ((LinearMap.id - P_out).comp F) ψ := by
    have hpy := hP.pythagoras (sandwichPlusProj P_out F ψ)
    have h1 : P_out (sandwichPlusProj P_out F ψ) = P_out ψ := by
      simp only [sandwichPlusProj, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_add, map_sub, hP.idem]; abel
    have h2 : sandwichPlusProj P_out F ψ - P_out ψ =
        (LinearMap.id - P_out).comp F ψ := by
      simp only [sandwichPlusProj, LinearMap.add_apply]; abel
    rw [h1, h2] at hpy; exact hpy
  refine ⟨by linarith [measProb_nonneg (P_out.comp F) ψ],
          by linarith [measProb_nonneg ((LinearMap.id - P_out).comp F) ψ],
          by linarith⟩

/-- **Projector sandwich difference bound.** If `P_out` and `P_guard` both lie inside the
`[P⁻, P⁺]` sandwich for `ψ`, then `|measProb P_out ψ - measProb P_guard ψ| ≤ measProb F ψ`. -/
theorem sandwich_prob_diff_le {ι : Type*} [Fintype ι]
    {P_out P_guard F : QState ι →ₗ[ℂ] QState ι}
    (hP : IsProj P_out) (hF : IsProj F) (hcomm : CommutesWith P_out F) (ψ : QState ι)
    (hlo : measProb (sandwichMinusProj P_out F) ψ ≤ measProb P_guard ψ)
    (hhi : measProb P_guard ψ ≤ measProb (sandwichPlusProj P_out F) ψ) :
    |measProb P_out ψ - measProb P_guard ψ| ≤ measProb F ψ := by
  obtain ⟨h1, h2, hgap⟩ := sandwich_prob_order_and_gap hP hF hcomm ψ
  rw [abs_le]; constructor <;> linarith

/-- Predicate for a same-`epk` challenge ciphertext forgery: `q.ctX = ct*`, `q.epk = epk*`, and
`q.aeadCt ≠ cEnc*`. -/
def isSameEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) : Prop :=
  q.ctX = qStar.ctX ∧ q.epk = qStar.epk ∧ q.aeadCt ≠ qStar.aeadCt

/-- Predicate for a different-`epk` challenge ciphertext forgery: `q.ctX = ct*` and
`q.epk ≠ epk*`. -/
def isDiffEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) : Prop :=
  q.ctX = qStar.ctX ∧ q.epk ≠ qStar.epk

/-- Predicate for any non-challenge query reusing the challenge KEM ciphertext `q.ctX = ct*`. -/
def isChallengeForgery {T : XiphosTypes} (qStar q : DecapQuery T) : Prop :=
  q.ctX = qStar.ctX ∧ q ≠ qStar

/-- Decidability of `isSameEpkForgery`. -/
instance instDecidableIsSameEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) :
    Decidable (isSameEpkForgery qStar q) := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  exact inferInstanceAs (Decidable (q.ctX = qStar.ctX ∧ q.epk = qStar.epk ∧ q.aeadCt ≠ qStar.aeadCt))

/-- Decidability of `isDiffEpkForgery`. -/
instance instDecidableIsDiffEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) :
    Decidable (isDiffEpkForgery qStar q) := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Epk := T.decEqEpk
  exact inferInstanceAs (Decidable (q.ctX = qStar.ctX ∧ q.epk ≠ qStar.epk))

/-- Decidability of `isChallengeForgery`. -/
instance instDecidableIsChallengeForgery {T : XiphosTypes} (qStar q : DecapQuery T) :
    Decidable (isChallengeForgery qStar q) := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  have : Decidable (q ≠ qStar) :=
    if h : q.epk = qStar.epk ∧ q.aeadCt = qStar.aeadCt ∧ q.ctX = qStar.ctX then
      isFalse fun hne => hne (by cases q; cases qStar; simp_all)
    else isTrue fun heq => h (by subst heq; exact ⟨rfl, rfl, rfl⟩)
  exact inferInstanceAs (Decidable (q.ctX = qStar.ctX ∧ q ≠ qStar))

/-- **Exact challenge-forgery dichotomy:** any non-challenge query with `q.ctX = ct*` is either
a same-`epk` AEAD forgery (`q.epk = epk* ∧ q.aeadCt ≠ cEnc*`) or a different-`epk` query
(`q.epk ≠ epk*`). -/
theorem isChallengeForgery_iff_or {T : XiphosTypes} (qStar q : DecapQuery T) :
    isChallengeForgery qStar q ↔ isSameEpkForgery qStar q ∨ isDiffEpkForgery qStar q := by
  cases q with | mk epk aeadCt ctX =>
  cases qStar with | mk epkS aeadCtS ctXS =>
  simp only [isChallengeForgery, isSameEpkForgery, isDiffEpkForgery, ne_eq]
  constructor
  · rintro ⟨rfl, hne⟩
    by_cases hep : epk = epkS
    · left; exact ⟨rfl, hep, fun ha => hne (by subst hep; subst ha; rfl)⟩
    · right; exact ⟨rfl, hep⟩
  · rintro (⟨rfl, rfl, ha⟩ | ⟨rfl, hep⟩)
    · exact ⟨rfl, fun h => ha (by injection h)⟩
    · exact ⟨rfl, fun h => hep (by injection h)⟩

/-- Coordinate projector marking states whose transcript contains a valid forgery query matching
`Bad : Q × Resp → Prop`. -/
def transcriptForgeryProj {State Q Resp : Type} {qD : ℕ}
    (readTx : State → Transcript Q Resp qD)
    (Bad : Q × Resp → Prop) [DecidablePred Bad] :
    QState State →ₗ[ℂ] QState State :=
  coordProj {s : State | ∃ r : Fin qD, Bad (readTx s r)}

/-- `transcriptForgeryProj` is an orthogonal projector. -/
theorem transcriptForgeryProj_isProj {State Q Resp : Type} [Fintype State] {qD : ℕ}
    (readTx : State → Transcript Q Resp qD)
    (Bad : Q × Resp → Prop) [DecidablePred Bad] :
    IsProj (transcriptForgeryProj readTx Bad) :=
  coordProj_isProj _

/-- Transcript-controlled sandwich bound for two commuting coordinate projectors `P_out` and `F`. -/
theorem transcript_sandwich_prob_diff_le {State Q Resp : Type} [Fintype State] {qD : ℕ}
    (S_out : Set State) [DecidablePred (· ∈ S_out)]
    (readTx : State → Transcript Q Resp qD)
    (Bad : Q × Resp → Prop) [DecidablePred Bad]
    (ψ : QState State)
    (hlo : measProb (sandwichMinusProj (coordProj S_out) (transcriptForgeryProj readTx Bad)) ψ ≤
      measProb (coordProj S_out) ψ)
    (hhi : measProb (coordProj S_out) ψ ≤
      measProb (sandwichPlusProj (coordProj S_out) (transcriptForgeryProj readTx Bad)) ψ) :
    |measProb (coordProj S_out) ψ -
      measProb (sandwichMinusProj (coordProj S_out) (transcriptForgeryProj readTx Bad)) ψ| ≤
      measProb (transcriptForgeryProj readTx Bad) ψ := by
  have hcomm : CommutesWith (coordProj S_out) (transcriptForgeryProj readTx Bad) := fun φ => by
    ext s
    simp only [transcriptForgeryProj, coordProj_apply, Set.mem_ofPred_eq]
    by_cases h1 : s ∈ S_out <;> by_cases h2 : ∃ r : Fin qD, Bad (readTx s r) <;> simp [h1, h2]
  have hP := coordProj_isProj S_out
  have hF := transcriptForgeryProj_isProj readTx Bad
  obtain ⟨_, _, hgap⟩ := sandwich_prob_order_and_gap hP hF hcomm ψ
  exact sandwich_prob_diff_le hP hF hcomm ψ le_rfl (by linarith)

/-! ### 3B. Transcript hit domination and explicit `AeadIntCtxtAdversary` -/

section GuardHit

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  (H : MultiTables ι dom outBits)

/-- Total Born-rule probability that an interactive execution against `(H, O_dec)` produces a
query history hitting predicate `Bad : Q → Prop` in at least one round. -/
noncomputable def transcriptHitProb (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] : ℝ :=
  ∑ qs : Fin qD → Q,
    if ∃ r : Fin qD, Bad (qs r) then ‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2 else 0

/-- `transcriptHitProb` is nonnegative. -/
theorem transcriptHitProb_nonneg (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] :
    0 ≤ transcriptHitProb A H O_dec Bad :=
  Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl

/-- `transcriptHitProb` is at most `1`. -/
theorem transcriptHitProb_le_one (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] :
    transcriptHitProb A H O_dec Bad ≤ 1 :=
  (Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; exact sq_nonneg _).trans_eq
    (sum_norm_sq_branchStateAux A H O_dec qD (le_refl qD))

/-- Helper: `branchStateAux` agrees on two classical oracles that agree on every query `qs k`. -/
private theorem branchStateAux_agree_on_qs (O₁ O₂ : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → Q),
      (∀ k : Fin r, O₁ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩ (qs k) =
        O₂ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩ (qs k)) →
      branchStateAux A H O₁ r hr qs = branchStateAux A H O₂ r hr qs
  | 0, _, _, _ => rfl
  | r + 1, hr, qs, hag => by
    dsimp only [branchStateAux]
    rw [branchStateAux_agree_on_qs O₁ O₂ r (Nat.le_of_succ_le hr)
        (fun k => qs k.castSucc) (fun k => hag k.castSucc),
      show realizeTranscript hr O₁ qs = realizeTranscript hr O₂ qs from
        funext fun k => Prod.ext rfl (hag k)]

/-- **Exact transcript-hit domination (zero factor-of-`qD` loss).** If `O_real` and `O_guard`
agree on every `q` with `¬ Bad q`, then their acceptance probabilities differ by at most
`transcriptHitProb A H (fun _ => O_guard) Bad`, evaluated solely on the guarded run. -/
theorem interactiveProb_sub_guarded_le_transcriptHitProb
    (O_real O_guard : Q → Resp) (Bad : Q → Prop) [DecidablePred Bad]
    (hagree : ∀ q : Q, ¬ Bad q → O_real q = O_guard q) :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_guard)| ≤
      transcriptHitProb A H (fun _ => O_guard) Bad := by
  have hgood_eq : ∀ qs : Fin qD → Q, ¬ (∃ r : Fin qD, Bad (qs r)) →
      branchStateAux A H (fun _ => O_real) qD (le_refl qD) qs =
        branchStateAux A H (fun _ => O_guard) qD (le_refl qD) qs ∧
      realizeTranscript (le_refl qD) (fun _ => O_real) qs =
        realizeTranscript (le_refl qD) (fun _ => O_guard) qs := fun qs hnb => by
    have hag : ∀ k : Fin qD, O_real (qs k) = O_guard (qs k) :=
      fun k => hagree (qs k) (fun hb => hnb ⟨k, hb⟩)
    exact ⟨branchStateAux_agree_on_qs A H (fun _ => O_real) (fun _ => O_guard) qD (le_refl qD) qs hag,
           funext fun k => Prod.ext rfl (hag k)⟩
  -- Total mass on the bad transcript set is identical for `O_real` and `O_guard`.
  have hbad_mass_eq : transcriptHitProb A H (fun _ => O_real) Bad =
      transcriptHitProb A H (fun _ => O_guard) Bad := by
    have hsplit : ∀ O : Fin qD → Q → Resp,
        transcriptHitProb A H O Bad +
          ∑ qs : Fin qD → Q,
            (if ¬ ∃ r : Fin qD, Bad (qs r) then ‖branchStateAux A H O qD (le_refl qD) qs‖ ^ 2 else 0) =
          1 := fun O => by
      unfold transcriptHitProb
      rw [← Finset.sum_add_distrib]
      calc ∑ qs : Fin qD → Q, _ = ∑ qs : Fin qD → Q, ‖branchStateAux A H O qD (le_refl qD) qs‖ ^ 2 :=
            Finset.sum_congr rfl fun qs _ => by by_cases h : ∃ r, Bad (qs r) <;> simp [h]
        _ = 1 := sum_norm_sq_branchStateAux A H O qD (le_refl qD)
    have hgood_sum :
        (∑ qs : Fin qD → Q, if ¬ ∃ r : Fin qD, Bad (qs r)
          then ‖branchStateAux A H (fun _ => O_real) qD (le_refl qD) qs‖ ^ 2 else 0) =
        (∑ qs : Fin qD → Q, if ¬ ∃ r : Fin qD, Bad (qs r)
          then ‖branchStateAux A H (fun _ => O_guard) qD (le_refl qD) qs‖ ^ 2 else 0) :=
      Finset.sum_congr rfl fun qs _ => by
        by_cases h : ¬ ∃ r : Fin qD, Bad (qs r)
        · simp only [h, (hgood_eq qs h).1]
        · simp [h]
    linarith [hsplit (fun _ => O_real), hsplit (fun _ => O_guard), hgood_sum]
  have hdiff : interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_guard) =
      (∑ qs : Fin qD → Q, if ∃ r : Fin qD, Bad (qs r)
        then measProb (A.outProj (realizeTranscript (le_refl qD) (fun _ => O_real) qs))
          (runInteractiveQAlg A H (fun _ => O_real) qs) else 0) -
      (∑ qs : Fin qD → Q, if ∃ r : Fin qD, Bad (qs r)
        then measProb (A.outProj (realizeTranscript (le_refl qD) (fun _ => O_guard) qs))
          (runInteractiveQAlg A H (fun _ => O_guard) qs) else 0) := by
    unfold interactiveProb
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun qs _ => ?_
    by_cases h : ∃ r : Fin qD, Bad (qs r)
    · simp [h]
    · simp only [h, ↓reduceIte, sub_self]
      obtain ⟨hs, ht⟩ := hgood_eq qs h
      change measProb (A.outProj _) (branchStateAux A H _ qD (le_refl qD) qs) -
        measProb (A.outProj _) (branchStateAux A H _ qD (le_refl qD) qs) = 0
      rw [hs, ht, sub_self]
  have hle_hit : ∀ O : Fin qD → Q → Resp,
      (∑ qs : Fin qD → Q, if ∃ r : Fin qD, Bad (qs r)
        then measProb (A.outProj (realizeTranscript (le_refl qD) O qs))
          (runInteractiveQAlg A H O qs) else 0) ≤ transcriptHitProb A H O Bad := fun O =>
    Finset.sum_le_sum fun _ _ => by
      split_ifs
      · exact (A.outProj_isProj _).norm_sq_le _
      · exact le_rfl
  have hnn_hit : ∀ O : Fin qD → Q → Resp,
      0 ≤ ∑ qs : Fin qD → Q, if ∃ r : Fin qD, Bad (qs r)
        then measProb (A.outProj (realizeTranscript (le_refl qD) O qs))
          (runInteractiveQAlg A H O qs) else 0 := fun _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs; exact measProb_nonneg _ _; exact le_rfl
  rw [hdiff, abs_sub_le_iff]
  exact ⟨by linarith [hle_hit (fun _ => O_real), hnn_hit (fun _ => O_guard), hbad_mass_eq],
         by linarith [hle_hit (fun _ => O_guard), hnn_hit (fun _ => O_real)]⟩

/-- Probability mass function over `qD`-round query histories induced by an interactive quantum
execution against `(H, O_dec)`. -/
noncomputable def branchTranscriptPMF (O_dec : Fin qD → Q → Resp) : PMF (Fin qD → Q) :=
  ⟨fun qs => ENNReal.ofReal (‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2), by
    have hsum : ∑ qs : Fin qD → Q,
        ENNReal.ofReal (‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        sum_norm_sq_branchStateAux A H O_dec qD (le_refl qD), ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Mapping `branchTranscriptPMF` through a Boolean event `E` recovers the exact Born-rule sum. -/
theorem branchTranscriptPMF_event_toReal (O_dec : Fin qD → Q → Resp)
    (E : (Fin qD → Q) → Prop) [DecidablePred E] :
    (((branchTranscriptPMF A H O_dec).map fun qs => decide (E qs)) true).toReal =
      ∑ qs : Fin qD → Q,
        if E qs then ‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2 else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun qs _ => by
      by_cases h : E qs
      · simpa [h] using ne_top_of_le_ne_top ENNReal.one_ne_top
          (PMF.coe_le_one (branchTranscriptPMF A H O_dec) qs)
      · simp [h]]
  refine Finset.sum_congr rfl fun qs _ => ?_
  by_cases h : E qs
  · simp only [h, decide_true, ↓reduceIte]
    change (ENNReal.ofReal (‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2)).toReal = _
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  · simp [h]

end GuardHit

/-! ### 3C. Explicit `AeadIntCtxtAdversary` (no `secretVec` or `kStar` access) -/

/-- Guarded decryption oracle rejecting all same-`epk` challenge forgery queries (`q.ctX = ct*`,
`q.epk = epk*`, `q.aeadCt ≠ cEnc*`) with `.botStage1` and forwarding every other query to
`otherDecap`. Syntactically independent of both `secretVec` and `kStar`. -/
def guardSameEpkOracle {T : XiphosTypes} (qStar : DecapQuery T)
    (otherDecap : DecapQuery T → U12Outcome T.Note) : DecapQuery T → U12Outcome T.Note :=
  fun q => if isSameEpkForgery qStar q then .botStage1 else otherDecap q

/-- Guarded decryption oracle rejecting all different-`epk` challenge forgery queries
(`q.ctX = ct*`, `q.epk ≠ epk*`) with `.botStage1` and forwarding every other query to
`otherDecap`. -/
def guardDiffEpkOracle {T : XiphosTypes} (qStar : DecapQuery T)
    (otherDecap : DecapQuery T → U12Outcome T.Note) : DecapQuery T → U12Outcome T.Note :=
  fun q => if isDiffEpkForgery qStar q then .botStage1 else otherDecap q

/-- **Explicit `qD`-attempt `AeadIntCtxtAdversary` for the `q.epk = epk* ∧ q.aeadCt ≠ cEnc*`
challenge-guard branch.** Receives only public data (`cfg`, `pubKeys`, `ctStar`), a `kStar`-free
oracle table `tbl`, and a `kStar`-free decryption oracle `otherDecap` — neither `secretVec` nor
`kStar` appears anywhere in its parameters or body. -/
noncomputable def qromIntCtxtAdversary {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (tbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) : AeadIntCtxtAdversary T.AeadCt where
  forge cStar :=
    let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    (branchTranscriptPMF (A.toInteractiveQAlg pv) tbl
      (fun _ => guardSameEpkOracle qStar otherDecap)).map fun qs =>
        (List.finRange qD).filterMap fun r =>
          if isSameEpkForgery qStar (qs r) then some (qs r).aeadCt else none
  maxQueries := qD
  forge_len_le := by
    intro cStar L hL
    obtain ⟨qs, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
    calc ((List.finRange qD).filterMap _).length
        ≤ (List.finRange qD).length := List.length_filterMap_le _ _
      _ = qD := List.length_finRange

/-- **Exact forging-event equality for `qromIntCtxtAdversary`.** Under a fixed public view base
`(pubKeys, ctStar)` and `kStar`-free `(tbl, otherDecap)`, the INT-CTXT advantage of
`qromIntCtxtAdversary` equals the exact uniform-`k*` average of the same-`epk` valid-forgery
`transcriptHitProb` on the guarded run. -/
theorem qromIntCtxtAdversary_win_prob_eq {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (tbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : DecidableEq T.Ct := T.decEqCt
    letI : DecidableEq T.Epk := T.decEqEpk
    letI : DecidableEq T.AeadCt := T.decEqAeadCt
    (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b)
      (qromIntCtxtAdversary cfg pubKeys ctStar tbl otherDecap A)).toReal =
    (∑ kStar : T.AeadKey,
      let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
      let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
      transcriptHitProb (A.toInteractiveQAlg pv) tbl
        (fun _ => guardSameEpkOracle qStar otherDecap)
        (fun q => isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome)) /
      (Fintype.card T.AeadKey : ℝ) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  unfold aeadIntCtxtAdvantage qromIntCtxtAdversary
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ k))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun kStar _ => ?_
  rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_mul_eq_div]
  congr 1
  set cStar := cfg.alg.aeadEncrypt kStar (cfg.challengePt b)
  set qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  set pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  rw [PMF.map_comp]
  have hiff : ∀ qs : Fin qD → DecapQuery T,
      decide (∃ c' ∈ (List.finRange qD).filterMap (fun r =>
          if isSameEpkForgery qStar (qs r) then some (qs r).aeadCt else none),
        c' ≠ cStar ∧ (cfg.alg.aeadDecrypt kStar c').isSome) =
      decide (∃ r : Fin qD,
        isSameEpkForgery qStar (qs r) ∧ (cfg.alg.aeadDecrypt kStar (qs r).aeadCt).isSome) := by
    intro qs; refine decide_eq_decide.mpr ?_
    constructor
    · rintro ⟨c', hc', hne, hdec⟩
      rw [List.mem_filterMap] at hc'
      rcases hc' with ⟨r, _, hr⟩
      by_cases hf : isSameEpkForgery qStar (qs r)
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hr
        subst hr; exact ⟨r, hf, hdec⟩
      · simp [hf] at hr
    · rintro ⟨r, hf, hdec⟩
      refine ⟨(qs r).aeadCt, List.mem_filterMap.mpr ⟨r, List.mem_finRange r, by simp [hf]⟩,
        hf.2.2, hdec⟩
  change (((branchTranscriptPMF (A.toInteractiveQAlg pv) tbl
      (fun _ => guardSameEpkOracle qStar otherDecap)).map
      (fun qs => decide (∃ c' ∈ _, c' ≠ cStar ∧ (cfg.alg.aeadDecrypt kStar c').isSome))) true).toReal = _
  rw [congrArg (fun f => ((branchTranscriptPMF (A.toInteractiveQAlg pv) tbl
    (fun _ => guardSameEpkOracle qStar otherDecap)).map f true).toReal) (funext hiff)]
  exact branchTranscriptPMF_event_toReal (A.toInteractiveQAlg pv) tbl
    (fun _ => guardSameEpkOracle qStar otherDecap)
    (fun qs => ∃ r : Fin qD,
      isSameEpkForgery qStar (qs r) ∧ (cfg.alg.aeadDecrypt kStar (qs r).aeadCt).isSome)

/-- **Same-`epk` challenge-guard bound via `aeadIntCtxtAdvantage`.** If `realDecap kStar` agrees
with `guardSameEpkOracle` whenever `¬ (isSameEpkForgery qStar q ∧ (alg.aeadDecrypt kStar q.aeadCt).isSome)`,
then the uniform-`k*` acceptance-probability difference between `realDecap` and
`guardSameEpkOracle` is at most `(aeadIntCtxtAdvantage ... (qromIntCtxtAdversary ...)).toReal`. -/
theorem same_epk_guard_prob_le {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (tbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : DecapQuery T → U12Outcome T.Note)
    (realDecap : T.AeadKey → DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hagree : ∀ (kStar : T.AeadKey) (q : DecapQuery T),
      let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
      ¬ (isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome) →
      realDecap kStar q = guardSameEpkOracle qStar otherDecap q) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |(∑ kStar : T.AeadKey,
        let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
        let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
        interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap kStar)) /
        (Fintype.card T.AeadKey : ℝ) -
      (∑ kStar : T.AeadKey,
        let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
        let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
        interactiveProb (A.toInteractiveQAlg pv) tbl
          (fun _ => guardSameEpkOracle qStar otherDecap)) /
        (Fintype.card T.AeadKey : ℝ)| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b)
        (qromIntCtxtAdversary cfg pubKeys ctStar tbl otherDecap A)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  rw [qromIntCtxtAdversary_win_prob_eq cfg pubKeys ctStar tbl otherDecap A b,
    ← sub_div, ← Finset.sum_sub_distrib]
  refine (abs_avg_le_avg_abs _).trans ?_
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun kStar _ =>
      interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ (hagree kStar))
    (Nat.cast_nonneg _)

/-! ### 3D. Fresh-key AEAD integrity (`q.epk ≠ epk*`) and single-point `H_KDF` independence -/

/-- Probability that a uniformly random AEAD key `k : T.AeadKey` validly decrypts `c`. -/
noncomputable def aeadFreshAcceptProb {T : XiphosTypes} (alg : XiphosAlg T)
    (c : T.AeadCt) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ((Finset.univ.filter fun k : T.AeadKey => (alg.aeadDecrypt k c).isSome).card : ℝ) /
    (Fintype.card T.AeadKey : ℝ)

/-- Worst-case probability `ε_fresh := sup_c Pr_{k ← U}[(aeadDecrypt k c).isSome]`. -/
noncomputable def epsFreshAead {T : XiphosTypes} (alg : XiphosAlg T) : ℝ :=
  ⨆ c : T.AeadCt, aeadFreshAcceptProb alg c

/-- Every `aeadFreshAcceptProb alg c` lies in `[0, 1]`. -/
theorem aeadFreshAcceptProb_mem_Icc {T : XiphosTypes} (alg : XiphosAlg T) (c : T.AeadCt) :
    0 ≤ aeadFreshAcceptProb alg c ∧ aeadFreshAcceptProb alg c ≤ 1 := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  unfold aeadFreshAcceptProb
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_le_univ _)

/-- Every ciphertext `c` satisfies `aeadFreshAcceptProb alg c ≤ epsFreshAead alg`. -/
theorem aeadFreshAcceptProb_le_epsFreshAead {T : XiphosTypes} (alg : XiphosAlg T)
    (c : T.AeadCt) : aeadFreshAcceptProb alg c ≤ epsFreshAead alg :=
  le_ciSup ⟨1, by rintro _ ⟨c', rfl⟩; exact (aeadFreshAcceptProb_mem_Icc alg c').2⟩ c

/-- **Single-point `H_KDF` domain separation for `epk' ≠ epk*`.** Because `HonestSample.programHKdf`
programs `H_KDF` solely at `(kaAgree ivkC epk*, epk*, ss*)`, every tuple with `epk' ≠ epk*` is
distinct from `challengeKdfKey`. -/
theorem kdf_diff_epk_ne_challenge {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (ec : T.ClassicalSS) {epk' : T.Epk} (hep : epk' ≠ cfg.epkStar) (ss : T.SharedSecret) :
    (ec, epk', ss) ≠ smp.challengeKdfKey cfg := by
  intro heq
  exact hep (Prod.mk.inj (Prod.mk.inj heq).2).1

/-- **Exact single-point `H_KDF` fresh-key uniformity for `epk' ≠ epk*`.** Varying `smp.hKdf`
uniformly with `k*` fixed at the single challenge point `(kaAgree ivkC epk*, epk*, ss*)`, the
key derived for any `epk' ≠ epk*` decrypts a fixed ciphertext `c` with probability exactly
`aeadFreshAcceptProb cfg.alg c` (≤ `epsFreshAead cfg.alg`). -/
theorem programHKdf_diff_epk_accept_prob_eq {T : XiphosTypes} {M m : ℕ}
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (ec : T.ClassicalSS) {epk' : T.Epk} (hep : epk' ≠ cfg.epkStar)
    (ss : T.SharedSecret) (c : T.AeadCt) :
    (∑ hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m,
      if (cfg.alg.aeadDecrypt
          (cfg.codec.toAeadKeyEquiv
            ({ smp with hKdf := hKdf }.programHKdf cfg (ec, epk', ss))) c).isSome
      then (1 : ℝ) else 0) /
      (Fintype.card (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) : ℝ) =
      aeadFreshAcceptProb cfg.alg c := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : DecidableEq T.AeadKey := T.decEqAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hne : (ec, epk', ss) ≠ smp.challengeKdfKey cfg :=
    kdf_diff_epk_ne_challenge cfg smp ec hep ss
  have hval : ∀ hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m,
      ({ smp with hKdf := hKdf }.programHKdf cfg (ec, epk', ss)) = hKdf (ec, epk', ss) :=
    fun hKdf => programAt_ne hne smp.kStarBits hKdf
  simp_rw [hval]
  have hreg := (eval_at_isRegularMap (β := BitVec m) (ec, epk', ss)).comp
    (isRegularMap_one cfg.codec.toAeadKeyEquiv)
  have hrew := avg_comp_regular_eq hreg (fun k : T.AeadKey =>
    if (cfg.alg.aeadDecrypt k c).isSome then (1 : ℝ) else 0)
  rw [show (∑ hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m,
        if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (hKdf (ec, epk', ss))) c).isSome
        then (1 : ℝ) else 0) /
        (Fintype.card (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) : ℝ) =
      (∑ k : T.AeadKey, if (cfg.alg.aeadDecrypt k c).isSome then (1 : ℝ) else 0) /
        (Fintype.card T.AeadKey : ℝ) from hrew]
  simp [aeadFreshAcceptProb, Finset.sum_boole]

/-- **Hidden `ss*` fiber bound for `H_KDF`.** Switching `H_KDF` solely on the uniformly hidden
shared-secret fiber `{(ec, ep, ss) | ss = ss*}` changes a `q_KDF`-query quantum algorithm's
acceptance probability by at most `2 * q_KDF / √|T.SharedSecret|`. -/
theorem kdf_hidden_fiber_prob_le {T : XiphosTypes} {m q_KDF : ℕ} {Z : Type*}
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype Z]
    (A_kdf : @QAlg (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m) Z
      (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
        (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _ _ q_KDF)
    (G : T.SharedSecret → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (H : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    {P : QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z)}
    (hP : @IsProj ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z)
      (@instFintypeProd (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m × Z)
        (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
          (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _) P)
    (hagree : ∀ ss t, t.2.2 ≠ ss → G ss t = H t) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    |((∑ ss : T.SharedSecret, measProb P (runQAlgBitVec A_kdf (G ss))) /
        (Fintype.card T.SharedSecret : ℝ)) -
      measProb P (runQAlgBitVec A_kdf H)| ≤
      2 * (q_KDF : ℝ) / Real.sqrt (Fintype.card T.SharedSecret : ℝ) := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  exact quantum_hidden_fiber_with_prob_le A_kdf (fun t => t.2.2)
    (fun ss => bitVecXorOracle (G ss)) (bitVecXorOracle H)
    (fun ss => bitVecXorOracle_isUnitary (G ss)) (bitVecXorOracle_isUnitary H) hP
    (fun ss => bitVecXorOracle_agrees_outside fun t ht => hagree ss t ht)

/-- **Different-`epk` challenge-guard bound (`qD * ε_fresh`).** When `otherDecap` and `tbl` are
independent of the fresh `H_KDF` entries on `epk' ≠ epk*` (after decoupling the hidden `ss*`
fiber via `kdf_hidden_fiber_prob_le`), the uniform-`hKdf` average probability that any of the `qD`
queries hits a valid different-`epk` forgery is at most `qD * ε_fresh`. -/
theorem diff_epk_guard_prob_le {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (pv : PublicView T M)
    (tbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : DecapQuery T → U12Outcome T.Note)
    (realDecap : (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) →
      DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W)
    (ε_fresh : ℝ)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ ε_fresh)
    (hagree : ∀ (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) (q : DecapQuery T),
      ¬ (isDiffEpkForgery pv.challenge q ∧
          (cfg.alg.aeadDecrypt
            (cfg.codec.toAeadKeyEquiv
              ({ smp with hKdf := hKdf }.programHKdf cfg
                (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg)))
            q.aeadCt).isSome) →
      realDecap hKdf q = guardDiffEpkOracle pv.challenge otherDecap q)
    (hepk : pv.challenge.epk = cfg.epkStar) :
    |(∑ hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m,
        interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap hKdf)) /
        (Fintype.card (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) : ℝ) -
      interactiveProb (A.toInteractiveQAlg pv) tbl
        (fun _ => guardDiffEpkOracle pv.challenge otherDecap)| ≤
      (qD : ℝ) * ε_fresh := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  let K := T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set guardO := guardDiffEpkOracle pv.challenge otherDecap
  have hstep1 :
      |(∑ hKdf : K, interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap hKdf)) /
          (Fintype.card K : ℝ) -
        interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO)| ≤
      (∑ hKdf : K, transcriptHitProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO)
        (fun q => isDiffEpkForgery pv.challenge q ∧
          (cfg.alg.aeadDecrypt
            (cfg.codec.toAeadKeyEquiv
              ({ smp with hKdf := hKdf }.programHKdf cfg
                (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg)))
            q.aeadCt).isSome)) / (Fintype.card K : ℝ) := by
    have hsub : (∑ hKdf : K, interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap hKdf)) /
          (Fintype.card K : ℝ) -
        interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO) =
        (∑ hKdf : K, (interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap hKdf) -
          interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO))) /
          (Fintype.card K : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hKpos.ne']
    rw [hsub, abs_div, abs_of_pos hKpos]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hKpos.le
    exact Finset.sum_le_sum fun hKdf _ =>
      interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ (hagree hKdf)
  have hswap :
      (∑ hKdf : K, transcriptHitProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO)
        (fun q => isDiffEpkForgery pv.challenge q ∧
          (cfg.alg.aeadDecrypt
            (cfg.codec.toAeadKeyEquiv
              ({ smp with hKdf := hKdf }.programHKdf cfg
                (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg)))
            q.aeadCt).isSome)) / (Fintype.card K : ℝ) =
      ∑ qs : Fin qD → DecapQuery T,
        ‖branchStateAux (A.toInteractiveQAlg pv) tbl (fun _ => guardO) qD (le_refl qD) qs‖ ^ 2 *
          ((∑ hKdf : K,
            if ∃ r : Fin qD, isDiffEpkForgery pv.challenge (qs r) ∧
              (cfg.alg.aeadDecrypt
                (cfg.codec.toAeadKeyEquiv
                  ({ smp with hKdf := hKdf }.programHKdf cfg
                    (cfg.alg.kaAgree cfg.ivkC (qs r).epk, (qs r).epk, smp.ssStar cfg)))
                (qs r).aeadCt).isSome
            then (1 : ℝ) else 0) / (Fintype.card K : ℝ)) := by
    unfold transcriptHitProb
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun qs _ => ?_
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun hKdf _ => by split_ifs <;> ring
  have hper_qs : ∀ qs : Fin qD → DecapQuery T,
      (∑ hKdf : K,
        if ∃ r : Fin qD, isDiffEpkForgery pv.challenge (qs r) ∧
          (cfg.alg.aeadDecrypt
            (cfg.codec.toAeadKeyEquiv
              ({ smp with hKdf := hKdf }.programHKdf cfg
                (cfg.alg.kaAgree cfg.ivkC (qs r).epk, (qs r).epk, smp.ssStar cfg)))
            (qs r).aeadCt).isSome
        then (1 : ℝ) else 0) / (Fintype.card K : ℝ) ≤ (qD : ℝ) * ε_fresh := by
    intro qs
    have hunion :
        (∑ hKdf : K,
          if ∃ r : Fin qD, isDiffEpkForgery pv.challenge (qs r) ∧
            (cfg.alg.aeadDecrypt
              (cfg.codec.toAeadKeyEquiv
                ({ smp with hKdf := hKdf }.programHKdf cfg
                  (cfg.alg.kaAgree cfg.ivkC (qs r).epk, (qs r).epk, smp.ssStar cfg)))
              (qs r).aeadCt).isSome
          then (1 : ℝ) else 0) / (Fintype.card K : ℝ) ≤
        ∑ r : Fin qD,
          (∑ hKdf : K,
            if isDiffEpkForgery pv.challenge (qs r) ∧
              (cfg.alg.aeadDecrypt
                (cfg.codec.toAeadKeyEquiv
                  ({ smp with hKdf := hKdf }.programHKdf cfg
                    (cfg.alg.kaAgree cfg.ivkC (qs r).epk, (qs r).epk, smp.ssStar cfg)))
                (qs r).aeadCt).isSome
            then (1 : ℝ) else 0) / (Fintype.card K : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun hKdf _ =>
          indicator_exists_univ_le_sum (fun r : Fin qD =>
            isDiffEpkForgery pv.challenge (qs r) ∧
              (cfg.alg.aeadDecrypt
                (cfg.codec.toAeadKeyEquiv
                  ({ smp with hKdf := hKdf }.programHKdf cfg
                    (cfg.alg.kaAgree cfg.ivkC (qs r).epk, (qs r).epk, smp.ssStar cfg)))
                (qs r).aeadCt).isSome))
        hKpos.le
    have hε_nn : 0 ≤ ε_fresh :=
      (aeadFreshAcceptProb_mem_Icc cfg.alg pv.challenge.aeadCt).1.trans (hfresh _)
    have hper_r : ∀ r : Fin qD,
        (∑ hKdf : K,
          if isDiffEpkForgery pv.challenge (qs r) ∧
            (cfg.alg.aeadDecrypt
              (cfg.codec.toAeadKeyEquiv
                ({ smp with hKdf := hKdf }.programHKdf cfg
                  (cfg.alg.kaAgree cfg.ivkC (qs r).epk, (qs r).epk, smp.ssStar cfg)))
              (qs r).aeadCt).isSome
          then (1 : ℝ) else 0) / (Fintype.card K : ℝ) ≤ ε_fresh := by
      intro r
      by_cases hf : isDiffEpkForgery pv.challenge (qs r)
      · have hep : (qs r).epk ≠ cfg.epkStar := by rw [← hepk]; exact hf.2
        simp only [hf, true_and]
        rw [programHKdf_diff_epk_accept_prob_eq cfg smp
          (cfg.alg.kaAgree cfg.ivkC (qs r).epk) hep (smp.ssStar cfg) (qs r).aeadCt]
        exact hfresh (qs r).aeadCt
      · simp [hf, hε_nn]
    calc _ ≤ ∑ _r : Fin qD, ε_fresh := hunion.trans (Finset.sum_le_sum fun r _ => hper_r r)
      _ = (qD : ℝ) * ε_fresh := by simp [Finset.sum_const]
  refine hstep1.trans ?_
  rw [hswap]
  calc ∑ qs : Fin qD → DecapQuery T,
          ‖branchStateAux (A.toInteractiveQAlg pv) tbl (fun _ => guardO) qD (le_refl qD) qs‖ ^ 2 * _
      ≤ ∑ qs : Fin qD → DecapQuery T,
          ‖branchStateAux (A.toInteractiveQAlg pv) tbl (fun _ => guardO) qD (le_refl qD) qs‖ ^ 2 *
            ((qD : ℝ) * ε_fresh) :=
        Finset.sum_le_sum fun qs _ =>
          mul_le_mul_of_nonneg_left (hper_qs qs) (sq_nonneg _)
    _ = (∑ qs : Fin qD → DecapQuery T,
          ‖branchStateAux (A.toInteractiveQAlg pv) tbl (fun _ => guardO) qD (le_refl qD) qs‖ ^ 2) *
          ((qD : ℝ) * ε_fresh) := (Finset.sum_mul _ _ _).symm
    _ = (qD : ℝ) * ε_fresh := by
        rw [sum_norm_sq_branchStateAux, one_mul]

/-- **Combined challenge-ciphertext guard bound (`q.ctX = ct*`).** Chains the same-`epk`
AEAD INT-CTXT bound (`same_epk_guard_prob_le`), the different-`epk` fresh-key bound
(`diff_epk_guard_prob_le`), and the hidden-`ss*` `H_KDF` fiber bound (`kdf_hidden_fiber_prob_le`)
by the triangle inequality. -/
theorem challenge_guard_prob_le {T : XiphosTypes} {qD q_KDF : ℕ}
    (alg : XiphosAlg T) (pt : T.Plaintext) (B : AeadIntCtxtAdversary T.AeadCt)
    (ε_fresh : ℝ)
    {p_real p_same p_kdf_decoupled p_guard : ℝ}
    (hsame : |p_real - p_same| ≤ (aeadIntCtxtAdvantage alg pt B).toReal)
    (hkdf : |p_same - p_kdf_decoupled| ≤
      2 * (q_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ))
    (hdiff : |p_kdf_decoupled - p_guard| ≤ (qD : ℝ) * ε_fresh) :
    |p_real - p_guard| ≤
      (aeadIntCtxtAdvantage alg pt B).toReal +
        (qD : ℝ) * ε_fresh +
        2 * (q_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) := by
  have h1 := abs_sub_le p_real p_same p_guard
  have h2 := abs_sub_le p_same p_kdf_decoupled p_guard
  linarith

end Xiphos.QROM
