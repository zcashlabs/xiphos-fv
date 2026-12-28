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

1. **Published-key hash collisions**: exact birthday bounds over `M` published keys derived via
   `alg.derivePk s (rhoOf d_j)` and hashed through a regular map `toPkHash`, giving
   `firstCandidate` injectivity on the collision-free event (`pubKeyHash_collision*_prob_le`).
2. **Unpublished diversifiers (`unpubDivError`)**: closed-form statistical bound over
   `d ∉ Set.range cfg.diversifiers`, combining `alg.pkSeed_derivePk`, `O2H` hidden-prefix/fiber
   bounds, birthday/cross-collision counting, and `H_FO` spreadness (`unpub_div_total_prob_le`).
3. **Challenge ciphertext guard (`q.ctX = ct*`)**: projector sandwich (`sandwich_prob_diff_le`),
   exact transcript-hit domination (`interactiveProb_sub_guarded_le_transcriptHitProb`), explicit
   secret-free and `kStar`-free `qromIntCtxtAdversary`, and `q.epk ≠ epk*` fresh-key independence
   plus hidden-`ss*` fiber decoupling (`challenge_guard_prob_le`).

All bounds are proved directly from `Finset`/`PMF` counting, `IsRegularMap`, `O2H`, `MultiOracle`,
and `UnifiedROM.uniform_not_injective_le`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Combinatorial, averaging, and regular-restriction helpers -/

/-- Exact real-valued formula for `M.choose 2`: `M * (M - 1) / 2`. -/
theorem nat_choose_two_cast_real (M : ℕ) :
    ((M.choose 2 : ℕ) : ℝ) = ((M : ℝ) * ((M : ℝ) - 1)) / 2 := by
  induction M with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]; ring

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
      ∑ _b ∈ Finset.univ.filter (fun b : β => g b = c), k₁ :=
    Finset.sum_congr rfl fun b hb => by
      have hfilt : (Finset.univ.filter fun a : α => g (f a) = c).filter (fun a => f a = b) =
          Finset.univ.filter fun a : α => f a = b := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hfa; rw [hfa, (Finset.mem_filter.mp hb).2]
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
    exact Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ j => ⟨g j, congrFun (Finset.mem_filter.mp hg).2 j⟩
        invFun := fun u => ⟨fun j => (u j).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j => (u j).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  rw [hbij, Fintype.card_pi]
  simp_rw [show ∀ j : Fin M, Fintype.card {a : α // f a = h j} = k from fun j => by
    rw [Fintype.card_subtype]; exact hf.2 (h j), Finset.prod_const, Finset.card_fin]

/-- Restricting functions `α → β` along an injective map `idx : ι → α` is regular. -/
theorem restrict_injective_isRegularMap {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Nonempty β]
    {idx : ι → α} (hidx : Function.Injective idx) :
    IsRegularMap (fun g : α → β => fun j : ι => g (idx j))
      (Fintype.card ({a : α // a ∉ Set.range idx} → β)) := by
  refine ⟨Fintype.card_pos, fun h => ?_⟩
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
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

/-- Evaluating a table `α → β` at a single coordinate `x₀` is regular. -/
theorem eval_at_isRegularMap {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β] (x₀ : α) :
    IsRegularMap (fun g : α → β => g x₀)
      (Fintype.card ({a : α // a ∉ Set.range (fun _ : Unit => x₀)} → β)) := by
  have h := (restrict_injective_isRegularMap (ι := Unit) (β := β)
    (idx := fun _ : Unit => x₀) (fun _ _ _ => rfl)).comp (isRegularMap_one
      { toFun := fun h : Unit → β => h ()
        invFun := fun b _ => b
        left_inv := fun h => funext fun () => rfl
        right_inv := fun _ => rfl })
  rwa [mul_one] at h

/-- Uniform probability that `f : Fin M → α` is not injective is at most `M * (M - 1) / (2 * |α|)`. -/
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
          simp [hh, ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)],
      Finset.sum_div]
    exact Finset.sum_congr rfl fun h _ => by
      by_cases hh : ¬ Function.Injective h <;>
        simp [hh, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hr := ENNReal.toReal_mono
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hb
  rw [hlhs, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    nat_choose_two_cast_real, div_div] at hr
  exact hr

/-- Averaging two `[0, 1]`-valued functions agreeing outside `Bad` differs by at most `Pr[Bad]`. -/
theorem avg_agree_outside_diff_le {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ) (Bad : α → Prop) [DecidablePred Bad]
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (hagree : ∀ a, ¬ Bad a → f a = g a) :
    |(∑ a : α, f a) / (Fintype.card α : ℝ) - (∑ a : α, g a) / (Fintype.card α : ℝ)| ≤
      (∑ a : α, if Bad a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => ?_)) hpos.le
  by_cases h : Bad a
  · simp only [h, ↓reduceIte]; exact abs_le.mpr ⟨by linarith [(hf a).1, (hg a).2],
      by linarith [(hf a).2, (hg a).1]⟩
  · simp [h, hagree a h]

/-- Indicator union bound over any finite set `s`. -/
private theorem indicator_exists_le_sum {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] [Decidable (∃ i ∈ s, P i)] :
    (if ∃ i ∈ s, P i then (1 : ℝ) else 0) ≤ ∑ i ∈ s, if P i then (1 : ℝ) else 0 := by
  by_cases h : ∃ i ∈ s, P i
  · rcases h with ⟨i₀, hi₀, hP⟩
    rw [ite_eq_left ⟨i₀, hi₀, hP⟩]
    exact (ite_eq_left hP).symm.trans_le
      (Finset.single_le_sum (f := fun i => if P i then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hi₀)
  · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Uniform-average union bound over a `Finset s`. -/
private theorem avg_exists_le_sum_avg {α ι : Type*} [Fintype α] (s : Finset ι)
    (P : α → ι → Prop) [∀ a, DecidablePred (P a)] [∀ a, Decidable (∃ i ∈ s, P a i)] :
    (∑ a : α, if ∃ i ∈ s, P a i then (1 : ℝ) else 0) / (Fintype.card α : ℝ) ≤
      ∑ i ∈ s, (∑ a : α, if P a i then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  rw [← Finset.sum_div, Finset.sum_comm]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ => indicator_exists_le_sum s (P a)) (Nat.cast_nonneg _)

/-- Uniform-average union bound over a `Fintype ι`. -/
private theorem avg_exists_univ_le_sum_avg {α ι : Type*} [Fintype α] [Fintype ι]
    (P : α → ι → Prop) [∀ a, DecidablePred (P a)] [∀ a, Decidable (∃ i : ι, P a i)] :
    (∑ a : α, if ∃ i : ι, P a i then (1 : ℝ) else 0) / (Fintype.card α : ℝ) ≤
      ∑ i : ι, (∑ a : α, if P a i then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  simpa [Finset.mem_univ] using avg_exists_le_sum_avg (α := α) Finset.univ P

/-- Uniform probability that two coordinates of `p : Fin 2 → α` coincide equals `1 / |α|`. -/
private theorem avg_fin2_eq_eq {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    (∑ p : Fin 2 → α, if p 0 = p 1 then (1 : ℝ) else 0) / (Fintype.card (Fin 2 → α) : ℝ) =
      1 / (Fintype.card α : ℝ) := by
  let e2 : (Fin 2 → α) ≃ α × α :=
    { toFun := fun p => (p 0, p 1)
      invFun := fun q i => if i = 0 then q.1 else q.2
      left_inv := fun p => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum : (∑ p : Fin 2 → α, if p 0 = p 1 then (1 : ℝ) else 0) =
      ∑ q : α × α, if q.1 = q.2 then (1 : ℝ) else 0 := Fintype.sum_equiv e2 _ _ fun _ => rfl
  rw [Fintype.card_congr e2, Fintype.card_prod, Nat.cast_mul, hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp [(Nat.cast_pos.mpr (Fintype.card_pos (α := α))).ne']

/-- Joint-average conditioning: if `∀ a, avg_b f a b ≤ 1_{Bad a} + B`, then
`avg_{(a,b)} f a b ≤ avg_a 1_{Bad a} + B`. -/
private theorem avg_prod_cond_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (f : α → β → ℝ) (Bad : α → Prop) [DecidablePred Bad] (B : ℝ)
    (hpt : ∀ a : α, (∑ b : β, f a b) / (Fintype.card β : ℝ) ≤
      (if Bad a then (1 : ℝ) else 0) + B) :
    (∑ p : α × β, f p.1 p.2) / (Fintype.card (α × β) : ℝ) ≤
      (∑ a : α, if Bad a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) + B := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card α : ℝ) (Fintype.card β : ℝ), ← div_div, Finset.sum_div]
  calc _ ≤ (∑ a : α, ((if Bad a then (1 : ℝ) else 0) + B)) / (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpt a) hpos.le
    _ = _ := by rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

/-- Birthday bound via a `k`-regular composition with injective restriction. -/
private theorem avg_regular_collision_le {α β γ : Type*} {M k : ℕ}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Nonempty β] [Nonempty γ]
    {idx : Fin M → α} (hidx : Function.Injective idx)
    {toOut : β → γ} (hreg : IsRegularMap toOut k) :
    (∑ g : α → β, if ∃ i j : Fin M, i ≠ j ∧ toOut (g (idx i)) = toOut (g (idx j))
      then (1 : ℝ) else 0) / (Fintype.card (α → β) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card γ : ℝ)) := by
  have hcomp := (restrict_injective_isRegularMap (β := β) hidx).comp (hreg.pi_map (M := M))
  have hrew := avg_comp_regular_eq hcomp (fun h : Fin M → γ =>
    if ¬ Function.Injective h then (1 : ℝ) else 0)
  have heq : (∑ g : α → β, if ∃ i j : Fin M, i ≠ j ∧ toOut (g (idx i)) = toOut (g (idx j))
      then (1 : ℝ) else 0) / (Fintype.card (α → β) : ℝ) =
      (∑ h : Fin M → γ, if ¬ Function.Injective h then (1 : ℝ) else 0) /
        (Fintype.card (Fin M → γ) : ℝ) := by
    convert hrew using 2
    refine Finset.sum_congr rfl fun g _ => ?_
    have hiff : (∃ i j : Fin M, i ≠ j ∧ toOut (g (idx i)) = toOut (g (idx j))) ↔
        ¬ Function.Injective fun j => toOut (g (idx j)) := by
      simp only [Function.Injective, not_forall, exists_prop]
      exact exists_congr fun i => exists_congr fun j =>
        ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    by_cases h : ¬ Function.Injective fun j => toOut (g (idx j)) <;> simp [hiff, h]
  rw [heq]; exact avg_not_injective_le

/-- Triangle inequality for the absolute value of a finite uniform average. -/
private theorem abs_avg_le_avg_abs {α : Type*} [Fintype α] (f : α → ℝ) :
    |(∑ a : α, f a) / (Fintype.card α : ℝ)| ≤ (∑ a : α, |f a|) / (Fintype.card α : ℝ) := by
  have hc : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc

/-! ## Section 1: Published-key hash collisions and `firstCandidate` injectivity -/

/-- By `alg.pkSeed_derivePk`, equal derived public keys force equal matrix seeds. -/
theorem derivePk_eq_imp_seed_eq {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) {rho₁ rho₂ : T.Seed}
    (h : alg.derivePk s rho₁ = alg.derivePk s rho₂) : rho₁ = rho₂ := by
  simpa [alg.pkSeed_derivePk] using congrArg alg.pkSeed h

/-- Distinct matrix seeds yield distinct derived public keys. -/
theorem derivePk_injective_of_rho_injective {T : XiphosTypes} {M : ℕ}
    (alg : XiphosAlg T) (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (divs : Fin M → T.Div)
    (hrho : Function.Injective fun j => rhoOf (divs j)) :
    Function.Injective fun j => alg.derivePk s (rhoOf (divs j)) :=
  fun _ _ heq => hrho (derivePk_eq_imp_seed_eq alg s heq)

/-- **Published-key seed collision birthday bound:** at most `M * (M - 1) / (2 * |T.Seed|)`. -/
theorem pubKeySeed_collision_prob_le {T : XiphosTypes} {M : ℕ}
    [Fintype T.Div] (divs : Fin M → T.Div) (hdivs : Function.Injective divs) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Seed := T.decEqSeed
    letI : Nonempty T.Seed := T.nonemptySeed
    (∑ rhoOf : T.Div → T.Seed,
      if ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.Seed : ℝ)) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed; let _ : DecidableEq T.Div := T.decEqDiv
  exact avg_regular_collision_le hdivs (isRegularMap_one (Equiv.refl T.Seed))

/-- **Published-key hash collision birthday bound:** at most `M * (M - 1) / (2 * |T.PkHash|)`. -/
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
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : Nonempty T.PkHash := T.nonemptyPkHash; let _ : DecidableEq T.Pk := T.decEqPk
  exact avg_regular_collision_le hpk hreg

/-- Specialization of `pubKeyHash_collision_prob_le` to `HonestOracleCodec.toPkHashEquiv`. -/
theorem pubKeyHash_collision_codec_prob_le {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Pk] (codec : HonestOracleCodec T m)
    (pk : Fin M → T.Pk) (hpk : Function.Injective pk) :
    letI : DecidableEq T.PkHash := T.decEqPkHash
    (∑ hPk : T.Pk → BitVec m,
      if ∃ i j : Fin M, i ≠ j ∧
          codec.toPkHashEquiv (hPk (pk i)) = codec.toPkHashEquiv (hPk (pk j))
      then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ) ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 * (2 ^ m : ℝ)) := by
  let _ : Fintype T.PkHash := T.fintypePkHash
  have h := pubKeyHash_collision_prob_le pk hpk codec.toPkHashEquiv codec.toPkHash_isRegular
  rwa [HonestOracleCodec.card_pkHash_eq codec, Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Derived published-key hash collision bound** averaging jointly over `(rhoOf, hPk)`. -/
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
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : DecidableEq T.PkHash := T.decEqPkHash
  refine (avg_prod_cond_le
    (fun (rhoOf : T.Div → T.Seed) (hPk : T.Pk → BitVec m) => if ∃ i j : Fin M, i ≠ j ∧
        toPkHash (hPk (alg.derivePk s (rhoOf (divs i)))) =
        toPkHash (hPk (alg.derivePk s (rhoOf (divs j)))) then (1 : ℝ) else 0)
    (fun (rhoOf : T.Div → T.Seed) => ∃ i j : Fin M, i ≠ j ∧ rhoOf (divs i) = rhoOf (divs j))
    (((M : ℝ) * ((M : ℝ) - 1)) / (2 * (Fintype.card T.PkHash : ℝ))) ?_).trans
    (add_le_add (by convert pubKeySeed_collision_prob_le divs hdivs) le_rfl)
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
      rw [← div_div, ← nat_choose_two_cast_real]; positivity
    linarith
  · simp only [hcoll, ↓reduceIte, zero_add]
    exact pubKeyHash_collision_prob_le (fun j => alg.derivePk s (rhoOf (divs j)))
      (derivePk_injective_of_rho_injective alg s rhoOf divs
        fun i j hij => by by_contra hne; exact hcoll ⟨i, j, hne, hij⟩) toPkHash hreg

/-- **Conditioned two-valued fiber property for `firstCandidate`** when `hPk` is collision-free. -/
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
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  exact firstCandidate_twoValued_fiber msgEnum hnd _ hnoColl pred hnone hfrac

/-- Truncating an `hPk` average to collision-free tables shifts it by at most `M(M-1)/(2|PkHash|)`. -/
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
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : DecidableEq T.PkHash := T.decEqPkHash
  exact (avg_agree_outside_diff_le f g
    (fun hPk => ∃ i j : Fin M, i ≠ j ∧ toPkHash (hPk (pk i)) = toPkHash (hPk (pk j))) hf hg
    fun hPk hnb => hagree hPk fun i j hij => by by_contra hne; exact hnb ⟨i, j, hne, hij⟩).trans
    (pubKeyHash_collision_prob_le pk hpk toPkHash hreg)

/-! ## Section 2: Unpublished diversifiers and closed-form `unpubDivError` -/

/-- Closed-form statistical bound on unpublished-diversifier hits and key-hash collisions across
`M` published keys, `q_div` `H_div` queries, `q_pk` `H_pk` queries, and `qD` decryption queries. -/
noncomputable def unpubDivError (M q_div q_pk qD N_seed N_h γ : ℕ) : ℝ :=
  2 * (q_div : ℝ) / Real.sqrt (N_seed : ℝ) +
    2 * (q_pk : ℝ) / Real.sqrt (N_seed : ℝ) +
    (qD : ℝ) * (M : ℝ) / (N_seed : ℝ) +
    (qD : ℝ) * (M : ℝ) / (N_h : ℝ) +
    (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹

/-- `unpubDivError` is nonnegative. -/
theorem unpubDivError_nonneg (M q_div q_pk qD N_seed N_h γ : ℕ) :
    0 ≤ unpubDivError M q_div q_pk qD N_seed N_h γ := by
  unfold unpubDivError; positivity

/-- **Unpublished `H_div` hidden-prefix bound:** at most `2 * q_div / √|T.Seed|`. -/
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
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  exact quantum_hidden_prefix_bitVec_prob_le A_div G H hP hagree

/-- **Unpublished `H_pk` hidden-seed-fiber bound:** at most `2 * q_pk / √|T.Seed|`. -/
theorem unpub_hpk_seed_fiber_prob_le {T : XiphosTypes} {m q_pk : ℕ} {Z : Type*}
    [Fintype T.Pk] [Fintype Z]
    (alg : XiphosAlg T) (A_pk : QAlg T.Pk (BitVec m) Z q_pk)
    (G : T.Seed → T.Pk → BitVec m) (H : T.Pk → BitVec m)
    {P : QState (T.Pk × BitVec m × Z) →ₗ[ℂ] QState (T.Pk × BitVec m × Z)}
    (hP : IsProj P)
    (hagree : ∀ ρ pk, alg.pkSeed pk ≠ ρ → G ρ pk = H pk) :
    letI : Fintype T.Seed := T.fintypeSeed
    |((∑ ρ : T.Seed, measProb P (runQAlgBitVec A_pk (G ρ))) / (Fintype.card T.Seed : ℝ)) -
      measProb P (runQAlgBitVec A_pk H)| ≤
      2 * (q_pk : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  exact quantum_hidden_fiber_with_prob_le A_pk alg.pkSeed
    (fun ρ => bitVecXorOracle (G ρ)) (bitVecXorOracle H)
    (fun ρ => bitVecXorOracle_isUnitary (G ρ)) (bitVecXorOracle_isUnitary H) hP
    (fun ρ => bitVecXorOracle_agrees_outside fun pk hpk => hagree ρ pk hpk)

/-- For an unpublished `d ∉ Set.range divs`, `rhoOf d` hits any published seed with prob `≤ M/|Seed|`. -/
theorem unpub_single_rho_pub_collision_prob_le {T : XiphosTypes} {M : ℕ}
    [Fintype T.Div] (divs : Fin M → T.Div) {d : T.Div} (hd : d ∉ Set.range divs) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Seed := T.decEqSeed
    (∑ rhoOf : T.Div → T.Seed,
      if ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤ (M : ℝ) / (Fintype.card T.Seed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed; let _ : DecidableEq T.Div := T.decEqDiv
  refine (avg_exists_univ_le_sum_avg fun (rhoOf : T.Div → T.Seed) (j : Fin M) =>
    rhoOf d = rhoOf (divs j)).trans ?_
  have hpair : ∀ j : Fin M,
      (∑ rhoOf : T.Div → T.Seed, if rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
        (Fintype.card (T.Div → T.Seed) : ℝ) = 1 / (Fintype.card T.Seed : ℝ) := fun j => by
    have hinj : Function.Injective (fun i : Fin 2 => if i = 0 then d else divs j) := by
      have hne : d ≠ divs j := fun heq => hd ⟨j, heq.symm⟩
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    have hrew := avg_comp_regular_eq (restrict_injective_isRegularMap (β := T.Seed) hinj)
      (fun p : Fin 2 → T.Seed => if p 0 = p 1 then (1 : ℝ) else 0)
    rw [show (∑ rhoOf : T.Div → T.Seed, if rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
          (Fintype.card (T.Div → T.Seed) : ℝ) =
        (∑ p : Fin 2 → T.Seed, if p 0 = p 1 then (1 : ℝ) else 0) /
          (Fintype.card (Fin 2 → T.Seed) : ℝ) by simpa using hrew]
    exact avg_fin2_eq_eq
  rw [Finset.sum_congr rfl fun j _ => hpair j, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one_div]

/-- **Unpublished-diversifier seed collision bound across `U_divs`:** `≤ |U_divs| * M / |T.Seed|`. -/
theorem unpub_rho_pub_collision_prob_le {T : XiphosTypes} {M : ℕ}
    [Fintype T.Div] (divs : Fin M → T.Div) (U_divs : Finset T.Div)
    (hdisj : ∀ d ∈ U_divs, d ∉ Set.range divs) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Seed := T.decEqSeed
    (∑ rhoOf : T.Div → T.Seed,
      if ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j) then (1 : ℝ) else 0) /
      (Fintype.card (T.Div → T.Seed) : ℝ) ≤
      (U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.Seed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  refine (avg_exists_le_sum_avg U_divs
    (fun (rhoOf : T.Div → T.Seed) d => ∃ j : Fin M, rhoOf d = rhoOf (divs j))).trans ?_
  exact (Finset.sum_le_sum fun d hd =>
    unpub_single_rho_pub_collision_prob_le divs (hdisj d hd)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc])

/-- **Unpublished-to-published public-key hash collision bound:**
`≤ |U_divs| * M / |T.Seed| + |U_divs| * M / |T.PkHash|`. -/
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
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : Nonempty T.PkHash := T.nonemptyPkHash; let _ : DecidableEq T.Pk := T.decEqPk
  refine (avg_prod_cond_le
    (fun (rhoOf : T.Div → T.Seed) (hPk : T.Pk → BitVec m) => if ∃ d ∈ U_divs, ∃ j : Fin M,
        toPkHash (hPk (alg.derivePk s (rhoOf d))) =
        toPkHash (hPk (alg.derivePk s (rhoOf (divs j)))) then (1 : ℝ) else 0)
    (fun (rhoOf : T.Div → T.Seed) => ∃ d ∈ U_divs, ∃ j : Fin M, rhoOf d = rhoOf (divs j))
    ((U_divs.card : ℝ) * (M : ℝ) / (Fintype.card T.PkHash : ℝ)) ?_).trans
    (add_le_add (by convert unpub_rho_pub_collision_prob_le divs U_divs hdisj) le_rfl)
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
    refine (avg_exists_le_sum_avg U_divs (fun (hPk : T.Pk → BitVec m) d => ∃ j : Fin M,
      toPkHash (hPk (alg.derivePk s (rhoOf d))) =
      toPkHash (hPk (alg.derivePk s (rhoOf (divs j)))))).trans ?_
    have hrow : ∀ d ∈ U_divs,
        (∑ hPk : T.Pk → BitVec m, if ∃ j : Fin M,
          toPkHash (hPk (alg.derivePk s (rhoOf d))) =
          toPkHash (hPk (alg.derivePk s (rhoOf (divs j)))) then (1 : ℝ) else 0) /
          (Fintype.card (T.Pk → BitVec m) : ℝ) ≤ (M : ℝ) / (Fintype.card T.PkHash : ℝ) := by
      intro d hd
      refine (avg_exists_univ_le_sum_avg fun (hPk : T.Pk → BitVec m) (j : Fin M) =>
        toPkHash (hPk (alg.derivePk s (rhoOf d))) =
        toPkHash (hPk (alg.derivePk s (rhoOf (divs j))))).trans ?_
      have hpair : ∀ j : Fin M,
          (∑ hPk : T.Pk → BitVec m,
            if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                toPkHash (hPk (alg.derivePk s (rhoOf (divs j)))) then (1 : ℝ) else 0) /
            (Fintype.card (T.Pk → BitVec m) : ℝ) = 1 / (Fintype.card T.PkHash : ℝ) := fun j => by
        have hpk_ne : alg.derivePk s (rhoOf d) ≠ alg.derivePk s (rhoOf (divs j)) :=
          fun heq => hcoll ⟨d, hd, j, derivePk_eq_imp_seed_eq alg s heq⟩
        have hinj : Function.Injective (fun i : Fin 2 =>
            if i = 0 then alg.derivePk s (rhoOf d) else alg.derivePk s (rhoOf (divs j))) := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        have hcomp := (restrict_injective_isRegularMap (β := BitVec m) hinj).comp
          (hreg.pi_map (M := 2))
        have hrew := avg_comp_regular_eq hcomp (fun h : Fin 2 → T.PkHash =>
          if h 0 = h 1 then (1 : ℝ) else 0)
        rw [show (∑ hPk : T.Pk → BitVec m,
              if toPkHash (hPk (alg.derivePk s (rhoOf d))) =
                  toPkHash (hPk (alg.derivePk s (rhoOf (divs j)))) then (1 : ℝ) else 0) /
              (Fintype.card (T.Pk → BitVec m) : ℝ) =
            (∑ h : Fin 2 → T.PkHash, if h 0 = h 1 then (1 : ℝ) else 0) /
              (Fintype.card (Fin 2 → T.PkHash) : ℝ) by simpa using hrew]
        exact avg_fin2_eq_eq
      rw [Finset.sum_congr rfl fun j _ => hpair j, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one_div]
    exact (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc])

/-- **Unpublished-diversifier re-encryption spread bound:** at most `qD * (2 : ℝ) ^ (-γ)`. -/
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
      then (1 : ℝ) else 0) / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) ≤
      (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : DecidableEq T.Ct := T.decEqCt
  refine (avg_exists_univ_le_sum_avg fun (hFO : T.Msg × T.PkHash → BitVec m) (r : Fin qD) =>
    alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r).trans ?_
  calc ∑ r : Fin qD, _
      ≤ ∑ _r : Fin qD, ((2 : ℝ) ^ γ)⁻¹ := Finset.sum_le_sum fun r _ => by
        have hrew := avg_comp_regular_eq (eval_at_isRegularMap (β := BitVec m) (msgOf r, pkhOf r))
          (fun y : BitVec m =>
            if alg.pkeEncrypt (toFoRand y) (pkOf r) (msgOf r) = ctOf r then (1 : ℝ) else 0)
        rw [show (∑ hFO : T.Msg × T.PkHash → BitVec m,
              if alg.pkeEncrypt (toFoRand (hFO (msgOf r, pkhOf r))) (pkOf r) (msgOf r) = ctOf r
              then (1 : ℝ) else 0) / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) =
            (∑ y : BitVec m,
              if alg.pkeEncrypt (toFoRand y) (pkOf r) (msgOf r) = ctOf r then (1 : ℝ) else 0) /
            (Fintype.card (BitVec m) : ℝ) from hrew]
        simpa [Finset.sum_boole, card_bitVec] using hspread r
    _ = (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by simp [Finset.sum_const]

/-- **Semiclassical O2H bound for unpublished-diversifier `H_FO` reprogramming.** -/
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
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  exact semiclassical_o2h_bitVec_prob_le A_fo hP hagree

/-- **Combined unpublished-diversifier statistical bound (`unpubDivError`).** -/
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

/-! ## Section 3: Challenge ciphertext guard (`q.ctX = ct*`), sandwich, and INT-CTXT -/

/-- Lower sandwich projector `P⁻ := P_out ∘ (I - F)`. -/
def sandwichMinusProj {ι : Type*} (P_out F : QState ι →ₗ[ℂ] QState ι) :
    QState ι →ₗ[ℂ] QState ι := P_out.comp (LinearMap.id - F)

/-- Upper sandwich projector `P⁺ := P_out + (I - P_out) ∘ F`. -/
def sandwichPlusProj {ι : Type*} (P_out F : QState ι →ₗ[ℂ] QState ι) :
    QState ι →ₗ[ℂ] QState ι := P_out + (LinearMap.id - P_out).comp F

/-- Exact sandwich ordering and gap: `P⁻ ≤ P_out ≤ P⁺` and `P⁺ - P⁻ = F`. -/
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
    rw [(hcomm ψ).symm, ← map_sub] at hpy
    unfold measProb sandwichMinusProj; simp only [LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply]; linarith
  have hF_split : measProb F ψ =
      measProb (P_out.comp F) ψ + measProb ((LinearMap.id - P_out).comp F) ψ :=
    hP.pythagoras (F ψ)
  have hPlus_split : measProb (sandwichPlusProj P_out F) ψ =
      measProb P_out ψ + measProb ((LinearMap.id - P_out).comp F) ψ := by
    have hpy := hP.pythagoras (sandwichPlusProj P_out F ψ)
    have h1 : P_out (sandwichPlusProj P_out F ψ) = P_out ψ := by
      simp only [sandwichPlusProj, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_add, map_sub, hP.idem]; abel
    have h2 : sandwichPlusProj P_out F ψ - P_out ψ = (LinearMap.id - P_out).comp F ψ := by
      simp only [sandwichPlusProj, LinearMap.add_apply]; abel
    rw [h1, h2] at hpy; exact hpy
  exact ⟨by linarith [measProb_nonneg (P_out.comp F) ψ],
         by linarith [measProb_nonneg ((LinearMap.id - P_out).comp F) ψ], by linarith⟩

/-- **Projector sandwich difference bound:** `|measProb P_out ψ - measProb P_guard ψ| ≤ measProb F ψ`. -/
theorem sandwich_prob_diff_le {ι : Type*} [Fintype ι]
    {P_out P_guard F : QState ι →ₗ[ℂ] QState ι}
    (hP : IsProj P_out) (hF : IsProj F) (hcomm : CommutesWith P_out F) (ψ : QState ι)
    (hlo : measProb (sandwichMinusProj P_out F) ψ ≤ measProb P_guard ψ)
    (hhi : measProb P_guard ψ ≤ measProb (sandwichPlusProj P_out F) ψ) :
    |measProb P_out ψ - measProb P_guard ψ| ≤ measProb F ψ := by
  obtain ⟨h1, h2, hgap⟩ := sandwich_prob_order_and_gap hP hF hcomm ψ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Same-`epk` challenge ciphertext forgery predicate. -/
def isSameEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) : Prop :=
  q.ctX = qStar.ctX ∧ q.epk = qStar.epk ∧ q.aeadCt ≠ qStar.aeadCt

/-- Different-`epk` challenge ciphertext forgery predicate. -/
def isDiffEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) : Prop :=
  q.ctX = qStar.ctX ∧ q.epk ≠ qStar.epk

/-- Decidability of `isSameEpkForgery`. -/
instance instDecidableIsSameEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) :
    Decidable (isSameEpkForgery qStar q) := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  exact inferInstanceAs (Decidable (q.ctX = qStar.ctX ∧ q.epk = qStar.epk ∧ q.aeadCt ≠ qStar.aeadCt))

/-- Decidability of `isDiffEpkForgery`. -/
instance instDecidableIsDiffEpkForgery {T : XiphosTypes} (qStar q : DecapQuery T) :
    Decidable (isDiffEpkForgery qStar q) := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  exact inferInstanceAs (Decidable (q.ctX = qStar.ctX ∧ q.epk ≠ qStar.epk))

/-- Coordinate projector marking transcripts hitting `Bad`. -/
def transcriptForgeryProj {State Q Resp : Type} {qD : ℕ}
    (readTx : State → Transcript Q Resp qD) (Bad : Q × Resp → Prop) [DecidablePred Bad] :
    QState State →ₗ[ℂ] QState State :=
  coordProj {s : State | ∃ r : Fin qD, Bad (readTx s r)}

/-- Transcript-controlled sandwich bound for `coordProj S_out` and `transcriptForgeryProj`. -/
theorem transcript_sandwich_prob_diff_le {State Q Resp : Type} [Fintype State] {qD : ℕ}
    (S_out : Set State) [DecidablePred (· ∈ S_out)]
    (readTx : State → Transcript Q Resp qD) (Bad : Q × Resp → Prop) [DecidablePred Bad]
    (ψ : QState State)
    (_hlo : measProb (sandwichMinusProj (coordProj S_out) (transcriptForgeryProj readTx Bad)) ψ ≤
      measProb (coordProj S_out) ψ)
    (_hhi : measProb (coordProj S_out) ψ ≤
      measProb (sandwichPlusProj (coordProj S_out) (transcriptForgeryProj readTx Bad)) ψ) :
    |measProb (coordProj S_out) ψ -
      measProb (sandwichMinusProj (coordProj S_out) (transcriptForgeryProj readTx Bad)) ψ| ≤
      measProb (transcriptForgeryProj readTx Bad) ψ := by
  have hcomm : CommutesWith (coordProj S_out) (transcriptForgeryProj readTx Bad) := fun φ => by
    ext s; simp only [transcriptForgeryProj, coordProj_apply, Set.mem_ofPred_eq]
    by_cases h1 : s ∈ S_out <;> by_cases h2 : ∃ r : Fin qD, Bad (readTx s r) <;> simp [h1, h2]
  have hP := coordProj_isProj S_out
  have hF := coordProj_isProj {s : State | ∃ r : Fin qD, Bad (readTx s r)}
  obtain ⟨_, _, hgap⟩ := sandwich_prob_order_and_gap hP hF hcomm ψ
  exact sandwich_prob_diff_le hP hF hcomm ψ le_rfl (by linarith)

/-! ### Transcript hit domination and explicit secret-free `AeadIntCtxtAdversary` -/

section GuardHit

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD) (H : MultiTables ι dom outBits)

/-- Total Born-rule probability of hitting `Bad` in at least one round. -/
noncomputable def transcriptHitProb (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] : ℝ :=
  ∑ qs : Fin qD → Q,
    if ∃ r : Fin qD, Bad (qs r) then ‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2 else 0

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

/-- **Exact transcript-hit domination (zero factor-of-`qD` loss).** -/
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
    exact ⟨branchStateAux_agree_on_qs A H _ _ qD (le_refl qD) qs hag,
           funext fun k => Prod.ext rfl (hag k)⟩
  have hbad_mass_eq : transcriptHitProb A H (fun _ => O_real) Bad =
      transcriptHitProb A H (fun _ => O_guard) Bad := by
    have hsplit : ∀ O : Fin qD → Q → Resp,
        transcriptHitProb A H O Bad + ∑ qs : Fin qD → Q,
          (if ¬ ∃ r : Fin qD, Bad (qs r) then ‖branchStateAux A H O qD (le_refl qD) qs‖ ^ 2 else 0) = 1 :=
      fun O => by
        unfold transcriptHitProb; rw [← Finset.sum_add_distrib]
        calc _ = ∑ qs : Fin qD → Q, ‖branchStateAux A H O qD (le_refl qD) qs‖ ^ 2 :=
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
    unfold interactiveProb; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun qs _ => ?_
    by_cases h : ∃ r : Fin qD, Bad (qs r)
    · simp [h]
    · simp only [h, ↓reduceIte, sub_self]; obtain ⟨hs, ht⟩ := hgood_eq qs h
      change measProb (A.outProj _) (branchStateAux A H _ qD (le_refl qD) qs) -
        measProb (A.outProj _) (branchStateAux A H _ qD (le_refl qD) qs) = 0
      rw [hs, ht, sub_self]
  have hle_hit : ∀ O : Fin qD → Q → Resp,
      (∑ qs : Fin qD → Q, if ∃ r : Fin qD, Bad (qs r)
        then measProb (A.outProj (realizeTranscript (le_refl qD) O qs))
          (runInteractiveQAlg A H O qs) else 0) ≤ transcriptHitProb A H O Bad := fun O =>
    Finset.sum_le_sum fun _ _ => by
      split_ifs; exact (A.outProj_isProj _).norm_sq_le _; exact le_rfl
  have hnn_hit : ∀ O : Fin qD → Q → Resp,
      0 ≤ ∑ qs : Fin qD → Q, if ∃ r : Fin qD, Bad (qs r)
        then measProb (A.outProj (realizeTranscript (le_refl qD) O qs))
          (runInteractiveQAlg A H O qs) else 0 := fun _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs; exact measProb_nonneg _ _; exact le_rfl
  rw [hdiff, abs_sub_le_iff]
  exact ⟨by linarith [hle_hit (fun _ => O_real), hnn_hit (fun _ => O_guard), hbad_mass_eq],
         by linarith [hle_hit (fun _ => O_guard), hnn_hit (fun _ => O_real)]⟩

/-- `PMF` over `qD`-round query histories induced by an interactive quantum execution. -/
noncomputable def branchTranscriptPMF (O_dec : Fin qD → Q → Resp) : PMF (Fin qD → Q) :=
  ⟨fun qs => ENNReal.ofReal (‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2), by
    have hsum : ∑ qs : Fin qD → Q,
        ENNReal.ofReal (‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        sum_norm_sq_branchStateAux A H O_dec qD (le_refl qD), ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Mapping `branchTranscriptPMF` through a Boolean event recovers its Born-rule sum. -/
theorem branchTranscriptPMF_event_toReal (O_dec : Fin qD → Q → Resp)
    (E : (Fin qD → Q) → Prop) [DecidablePred E] :
    (((branchTranscriptPMF A H O_dec).map fun qs => decide (E qs)) true).toReal =
      ∑ qs : Fin qD → Q,
        if E qs then ‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2 else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun qs _ => by
    by_cases h : E qs
    · simpa [h] using ne_top_of_le_ne_top ENNReal.one_ne_top
        (PMF.coe_le_one (branchTranscriptPMF A H O_dec) qs)
    · simp [h]]
  exact Finset.sum_congr rfl fun qs _ => by
    by_cases h : E qs
    · simp only [h, decide_true, ↓reduceIte]
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    · simp [h]

end GuardHit

/-- Guarded oracle rejecting same-`epk` challenge forgeries with `.botStage1`. -/
def guardSameEpkOracle {T : XiphosTypes} (qStar : DecapQuery T)
    (otherDecap : DecapQuery T → U12Outcome T.Note) : DecapQuery T → U12Outcome T.Note :=
  fun q => if isSameEpkForgery qStar q then .botStage1 else otherDecap q

/-- Guarded oracle rejecting different-`epk` challenge forgeries with `.botStage1`. -/
def guardDiffEpkOracle {T : XiphosTypes} (qStar : DecapQuery T)
    (otherDecap : DecapQuery T → U12Outcome T.Note) : DecapQuery T → U12Outcome T.Note :=
  fun q => if isDiffEpkForgery qStar q then .botStage1 else otherDecap q

/-- Probability that a uniformly random AEAD key validly decrypts `c`. -/
noncomputable def aeadFreshAcceptProb {T : XiphosTypes} (alg : XiphosAlg T)
    (c : T.AeadCt) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ((Finset.univ.filter fun k : T.AeadKey => (alg.aeadDecrypt k c).isSome).card : ℝ) /
    (Fintype.card T.AeadKey : ℝ)

/-- Every `aeadFreshAcceptProb alg c` lies in `[0, 1]`. -/
theorem aeadFreshAcceptProb_mem_Icc {T : XiphosTypes} (alg : XiphosAlg T) (c : T.AeadCt) :
    0 ≤ aeadFreshAcceptProb alg c ∧ aeadFreshAcceptProb alg c ≤ 1 := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  unfold aeadFreshAcceptProb
  exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    (Nat.cast_le.mpr (Finset.card_le_univ _))⟩

/-- **Hidden `ss*` fiber bound for `H_KDF`:** at most `2 * q_KDF / √|T.SharedSecret|`. -/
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

section GuardAdversaries

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- **Explicit `qD`-attempt `AeadIntCtxtAdversary`** for the `q.epk = epk* ∧ q.aeadCt ≠ cEnc*`
branch. Syntactically omits both `secretVec` and `kStar`. -/
noncomputable def qromIntCtxtAdversary
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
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
  forge_len_le := fun _ _ hL => by
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

/-- **Exact forging-event equality for `qromIntCtxtAdversary`.** -/
theorem qromIntCtxtAdversary_win_prob_eq
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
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
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  unfold aeadIntCtxtAdvantage qromIntCtxtAdversary
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ k))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)), Finset.sum_div]
  refine Finset.sum_congr rfl fun kStar _ => ?_
  rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  set cStar := cfg.alg.aeadEncrypt kStar (cfg.challengePt b)
  set qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  set pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  have hiff : ∀ qs : Fin qD → DecapQuery T,
      decide (∃ c' ∈ (List.finRange qD).filterMap (fun r =>
          if isSameEpkForgery qStar (qs r) then some (qs r).aeadCt else none),
        c' ≠ cStar ∧ (cfg.alg.aeadDecrypt kStar c').isSome) =
      decide (∃ r : Fin qD,
        isSameEpkForgery qStar (qs r) ∧ (cfg.alg.aeadDecrypt kStar (qs r).aeadCt).isSome) :=
    fun qs => decide_eq_decide.mpr
      ⟨by rintro ⟨c', hc', _, hdec⟩; rcases List.mem_filterMap.mp hc' with ⟨r, _, hr⟩
          by_cases hf : isSameEpkForgery qStar (qs r)
          · simp only [hf, ↓reduceIte, Option.some.injEq] at hr; exact ⟨r, hf, hr ▸ hdec⟩
          · simp [hf] at hr,
       by rintro ⟨r, hf, hdec⟩
          exact ⟨(qs r).aeadCt, List.mem_filterMap.mpr ⟨r, List.mem_finRange r, by simp [hf]⟩,
            hf.2.2, hdec⟩⟩
  rw [PMF.map_comp, show ((fun L => decide (∃ c' ∈ L, c' ≠ cStar ∧
        (cfg.alg.aeadDecrypt kStar c').isSome)) ∘ fun qs : Fin qD → DecapQuery T =>
        (List.finRange qD).filterMap fun r =>
          if isSameEpkForgery qStar (qs r) then some (qs r).aeadCt else none) =
      fun qs => decide (∃ r : Fin qD,
        isSameEpkForgery qStar (qs r) ∧ (cfg.alg.aeadDecrypt kStar (qs r).aeadCt).isSome) from
      funext hiff]
  exact branchTranscriptPMF_event_toReal _ _ _ _

/-- **Same-`epk` challenge-guard bound via `aeadIntCtxtAdvantage`.** -/
theorem same_epk_guard_prob_le
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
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
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  rw [qromIntCtxtAdversary_win_prob_eq cfg pubKeys ctStar tbl otherDecap A b,
    ← sub_div, ← Finset.sum_sub_distrib]
  exact (abs_avg_le_avg_abs _).trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun kStar _ =>
      interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ (hagree kStar))
    (Nat.cast_nonneg _))

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- Single-point `H_KDF` fresh-key uniformity for `epk' ≠ epk*`. -/
private theorem programHKdf_diff_epk_accept_prob_eq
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
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : DecidableEq T.AeadKey := T.decEqAeadKey
  have hne : (ec, epk', ss) ≠ smp.challengeKdfKey cfg :=
    fun heq => hep (Prod.mk.inj (Prod.mk.inj heq).2).1
  have hval : ∀ hKdf, ({ smp with hKdf := hKdf }.programHKdf cfg (ec, epk', ss)) =
      hKdf (ec, epk', ss) := fun hKdf => programAt_ne hne smp.kStarBits hKdf
  simp_rw [hval]
  have hrew := avg_comp_regular_eq
    ((eval_at_isRegularMap (β := BitVec m) (ec, epk', ss)).comp
      (isRegularMap_one cfg.codec.toAeadKeyEquiv))
    (fun k : T.AeadKey => if (cfg.alg.aeadDecrypt k c).isSome then (1 : ℝ) else 0)
  rw [show (∑ hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m,
        if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (hKdf (ec, epk', ss))) c).isSome
        then (1 : ℝ) else 0) /
        (Fintype.card (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) : ℝ) =
      (∑ k : T.AeadKey, if (cfg.alg.aeadDecrypt k c).isSome then (1 : ℝ) else 0) /
        (Fintype.card T.AeadKey : ℝ) from hrew]
  simp [aeadFreshAcceptProb, Finset.sum_boole]

/-- **Different-`epk` challenge-guard bound (`qD * ε_fresh`).** -/
theorem diff_epk_guard_prob_le
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m) (pv : PublicView T M)
    (tbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : DecapQuery T → U12Outcome T.Note)
    (realDecap : (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) →
      DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) (ε_fresh : ℝ)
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
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  let K := T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  let forged (hKdf : K) (q : DecapQuery T) : Prop :=
    isDiffEpkForgery pv.challenge q ∧
      (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        ({ smp with hKdf := hKdf }.programHKdf cfg
          (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg))) q.aeadCt).isSome
  set guardO := guardDiffEpkOracle pv.challenge otherDecap
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hstep1 :
      |(∑ hKdf : K, interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap hKdf)) /
          (Fintype.card K : ℝ) -
        interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO)| ≤
      (∑ hKdf : K, transcriptHitProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO) (forged hKdf)) /
        (Fintype.card K : ℝ) := by
    rw [show (∑ hKdf : K, interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap hKdf)) /
          (Fintype.card K : ℝ) - interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO) =
        (∑ hKdf : K, (interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => realDecap hKdf) -
          interactiveProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO))) / (Fintype.card K : ℝ) by
        rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hKpos.ne']]
    exact (abs_avg_le_avg_abs _).trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun hKdf _ =>
        interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ (hagree hKdf)) hKpos.le)
  have hε_nn : 0 ≤ ε_fresh :=
    (aeadFreshAcceptProb_mem_Icc cfg.alg pv.challenge.aeadCt).1.trans (hfresh _)
  have hper_qs : ∀ qs : Fin qD → DecapQuery T,
      (∑ hKdf : K, if ∃ r : Fin qD, forged hKdf (qs r) then (1 : ℝ) else 0) /
        (Fintype.card K : ℝ) ≤ (qD : ℝ) * ε_fresh := fun qs => by
    refine (avg_exists_univ_le_sum_avg fun hKdf (r : Fin qD) => forged hKdf (qs r)).trans ?_
    calc ∑ r : Fin qD, _
        ≤ ∑ _r : Fin qD, ε_fresh := Finset.sum_le_sum fun r _ => by
          by_cases hf : isDiffEpkForgery pv.challenge (qs r)
          · simp only [forged, hf, true_and]
            rw [programHKdf_diff_epk_accept_prob_eq cfg smp
              (cfg.alg.kaAgree cfg.ivkC (qs r).epk) (hepk ▸ hf.2) (smp.ssStar cfg) (qs r).aeadCt]
            exact hfresh (qs r).aeadCt
          · simp [forged, hf, hε_nn]
      _ = (qD : ℝ) * ε_fresh := by simp [Finset.sum_const]
  refine hstep1.trans ?_
  calc (∑ hKdf : K, transcriptHitProb (A.toInteractiveQAlg pv) tbl (fun _ => guardO) (forged hKdf)) /
          (Fintype.card K : ℝ)
      = ∑ qs : Fin qD → DecapQuery T,
          ‖branchStateAux (A.toInteractiveQAlg pv) tbl (fun _ => guardO) qD (le_refl qD) qs‖ ^ 2 *
            ((∑ hKdf : K, if ∃ r : Fin qD, forged hKdf (qs r) then (1 : ℝ) else 0) /
              (Fintype.card K : ℝ)) := by
        unfold transcriptHitProb; rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun qs _ => ?_
        rw [mul_div_assoc', Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun hKdf _ => by split_ifs <;> ring
    _ ≤ ∑ qs : Fin qD → DecapQuery T,
          ‖branchStateAux (A.toInteractiveQAlg pv) tbl (fun _ => guardO) qD (le_refl qD) qs‖ ^ 2 *
            ((qD : ℝ) * ε_fresh) :=
        Finset.sum_le_sum fun qs _ => mul_le_mul_of_nonneg_left (hper_qs qs) (sq_nonneg _)
    _ = (qD : ℝ) * ε_fresh := by
        rw [← Finset.sum_mul, sum_norm_sq_branchStateAux, one_mul]

end GuardAdversaries

/-- **Combined challenge-ciphertext guard bound (`q.ctX = ct*`).** -/
theorem challenge_guard_prob_le {T : XiphosTypes} {qD q_KDF : ℕ}
    (alg : XiphosAlg T) (pt : T.Plaintext) (B : AeadIntCtxtAdversary T.AeadCt)
    (ε_fresh : ℝ) {p_real p_same p_kdf_decoupled p_guard : ℝ}
    (hsame : |p_real - p_same| ≤ (aeadIntCtxtAdvantage alg pt B).toReal)
    (hkdf : |p_same - p_kdf_decoupled| ≤
      2 * (q_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ))
    (hdiff : |p_kdf_decoupled - p_guard| ≤ (qD : ℝ) * ε_fresh) :
    |p_real - p_guard| ≤
      (aeadIntCtxtAdvantage alg pt B).toReal +
        (qD : ℝ) * ε_fresh +
        2 * (q_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) := by
  linarith [abs_sub_le p_real p_same p_guard, abs_sub_le p_same p_kdf_decoupled p_guard]

/-! ## Section 4: Sampled (non-collapsed) outer-expectation guard and fiber bounds (CF-01) -/

/-- Family-projector variant of `quantum_hidden_fiber_with_prob_le`: bounds the average
`|measProb (P a) (run O_G a) - measProb (P a) (run O_H)|` even when `P` depends on `a`. -/
theorem quantum_hidden_fiber_with_prob_family_le {X Y Z α : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype α] [DecidableEq α] [Nonempty α]
    {q : ℕ} (A : QAlg X Y Z q) (extract : X → α)
    (O_G : α → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)))
    (O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (P : α → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)))
    (hG : ∀ a, IsUnitary (O_G a)) (hH : IsUnitary O_H) (hP : ∀ a, IsProj (P a))
    (hagree : ∀ a φ, O_G a (queryProjCompl {x | extract x = a} φ) =
      O_H (queryProjCompl {x | extract x = a} φ)) :
    (∑ a : α, |measProb (P a) (runQAlgWith A (O_G a)) - measProb (P a) (runQAlgWith A O_H)|) /
      (Fintype.card α : ℝ) ≤ 2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  calc _ ≤ (∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖) / (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
          abs_measProb_sub_le_of_norm_eq (hP a)
            (by rw [norm_runQAlgWith A (hG a), norm_runQAlgWith A hH])
            (by rw [norm_runQAlgWith A (hG a)])) hcard_pos.le
    _ ≤ _ := quantum_hidden_fiber_with_norm_le A extract O_G O_H hG hH hagree

private theorem abs_pmf_tsum_sub_le_ui {α : Type*} (μ : PMF α) (F G : α → ℝ) (B : ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1)
    (hdiff : ∀ a, |F a - G a| ≤ B) :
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

private theorem abs_pmf_tsum_sub_le_pt {α : Type*} (μ : PMF α) (F G D : α → ℝ)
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

section SampledGuards

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- **Sampled (non-collapsed) `AeadIntCtxtAdversary`:** samples the full outer context `ctx ← μ`
inside `forge`, constructs `(pubKeys ctx, ctStar ctx, tbl ctx, otherDecap ctx)`, and runs
`branchTranscriptPMF`. Syntactically omits both `kStar` and any fixed-view collapse. -/
noncomputable def qromSampledIntCtxtAdversary {Ctx : Type*}
    (cfg : HonestQromConfig T M m) (μ : PMF Ctx)
    (pubKeys : Ctx → Fin M → T.Pk) (ctStar : Ctx → T.Ct)
    (tbl : Ctx → MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : Ctx → DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) : AeadIntCtxtAdversary T.AeadCt where
  forge cStar := μ.bind fun ctx =>
    let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar ctx⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
    (branchTranscriptPMF (A.toInteractiveQAlg pv) (tbl ctx)
      (fun _ => guardSameEpkOracle qStar (otherDecap ctx))).map fun qs =>
        (List.finRange qD).filterMap fun r =>
          if isSameEpkForgery qStar (qs r) then some (qs r).aeadCt else none
  maxQueries := qD
  forge_len_le := fun _ _ hL => by
    obtain ⟨_, _, hL'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL'
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

/-- **Exact forging-event equality for `qromSampledIntCtxtAdversary`** over the full outer
expectation `μ × uniform T.AeadKey`. -/
theorem qromSampledIntCtxtAdversary_win_prob_eq {Ctx : Type*}
    (cfg : HonestQromConfig T M m) (μ : PMF Ctx)
    (pubKeys : Ctx → Fin M → T.Pk) (ctStar : Ctx → T.Ct)
    (tbl : Ctx → MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : Ctx → DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : DecidableEq T.Ct := T.decEqCt
    letI : DecidableEq T.Epk := T.decEqEpk
    letI : DecidableEq T.AeadCt := T.decEqAeadCt
    (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b)
      (qromSampledIntCtxtAdversary cfg μ pubKeys ctStar tbl otherDecap A)).toReal =
    ∑' ctx : Ctx, (μ ctx).toReal *
      ((∑ kStar : T.AeadKey,
        let qStar : DecapQuery T :=
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
        let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
        transcriptHitProb (A.toInteractiveQAlg pv) (tbl ctx)
          (fun _ => guardSameEpkOracle qStar (otherDecap ctx))
          (fun q => isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome)) /
        (Fintype.card T.AeadKey : ℝ)) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  unfold aeadIntCtxtAdvantage qromSampledIntCtxtAdversary
  have hswap : ((uniform T.AeadKey).bind fun kStar =>
      (μ.bind fun ctx =>
        let qStar : DecapQuery T :=
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
        let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
        (branchTranscriptPMF (A.toInteractiveQAlg pv) (tbl ctx)
          (fun _ => guardSameEpkOracle qStar (otherDecap ctx))).map fun qs =>
            (List.finRange qD).filterMap fun r =>
              if isSameEpkForgery qStar (qs r) then some (qs r).aeadCt else none).map fun L =>
        decide (∃ c' ∈ L, c' ≠ cfg.alg.aeadEncrypt kStar (cfg.challengePt b) ∧
          (cfg.alg.aeadDecrypt kStar c').isSome)) =
    μ.bind fun ctx => (uniform T.AeadKey).bind fun kStar =>
      let cStar := cfg.alg.aeadEncrypt kStar (cfg.challengePt b)
      let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar ctx⟩
      let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
      (branchTranscriptPMF (A.toInteractiveQAlg pv) (tbl ctx)
        (fun _ => guardSameEpkOracle qStar (otherDecap ctx))).map fun qs =>
          decide (∃ r : Fin qD,
            isSameEpkForgery qStar (qs r) ∧ (cfg.alg.aeadDecrypt kStar (qs r).aeadCt).isSome) := by
    simp only [PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg (μ.bind ·) (funext fun ctx =>
      congrArg ((uniform T.AeadKey).bind ·) (funext fun kStar => ?_))
    rw [PMF.map_comp]; congr 1; funext qs
    set cStar := cfg.alg.aeadEncrypt kStar (cfg.challengePt b)
    set qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar ctx⟩
    exact decide_eq_decide.mpr
      ⟨by rintro ⟨c', hc', _, hdec⟩; rcases List.mem_filterMap.mp hc' with ⟨r, _, hr⟩
          by_cases hf : isSameEpkForgery qStar (qs r)
          · simp only [hf, ↓reduceIte, Option.some.injEq] at hr; exact ⟨r, hf, hr ▸ hdec⟩
          · simp [hf] at hr,
       by rintro ⟨r, hf, hdec⟩
          exact ⟨(qs r).aeadCt, List.mem_filterMap.mpr ⟨r, List.mem_finRange r, by simp [hf]⟩,
            hf.2.2, hdec⟩⟩
  rw [hswap, PMF.bind_apply, ENNReal.tsum_toReal_eq fun ctx => ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ ctx))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  refine tsum_congr fun ctx => ?_
  rw [ENNReal.toReal_mul]; congr 1
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ k))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)), Finset.sum_div]
  refine Finset.sum_congr rfl fun kStar _ => ?_
  rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1; exact branchTranscriptPMF_event_toReal _ _ _ _

/-- **Sampled (non-collapsed) same-`epk` challenge-guard bound** integrated over `μ × uniform T.AeadKey`. -/
theorem same_epk_guard_sampled_prob_le {Ctx : Type*}
    (cfg : HonestQromConfig T M m) (μ : PMF Ctx)
    (pubKeys : Ctx → Fin M → T.Pk) (ctStar : Ctx → T.Ct)
    (tbl : Ctx → MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : Ctx → DecapQuery T → U12Outcome T.Note)
    (realDecap : Ctx → T.AeadKey → DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hagree : ∀ (ctx : Ctx) (kStar : T.AeadKey) (q : DecapQuery T),
      let qStar : DecapQuery T :=
        ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
      ¬ (isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome) →
      realDecap ctx kStar q = guardSameEpkOracle qStar (otherDecap ctx) q) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |(∑' ctx : Ctx, (μ ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
          let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
          interactiveProb (A.toInteractiveQAlg pv) (tbl ctx) (fun _ => realDecap ctx kStar)) /
          (Fintype.card T.AeadKey : ℝ))) -
      (∑' ctx : Ctx, (μ ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
          let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
          interactiveProb (A.toInteractiveQAlg pv) (tbl ctx)
            (fun _ => guardSameEpkOracle qStar (otherDecap ctx))) /
          (Fintype.card T.AeadKey : ℝ)))| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b)
        (qromSampledIntCtxtAdversary cfg μ pubKeys ctStar tbl otherDecap A)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  rw [qromSampledIntCtxtAdversary_win_prob_eq cfg μ pubKeys ctStar tbl otherDecap A b]
  refine abs_pmf_tsum_sub_le_pt μ _ _ _
    (fun _ => ⟨div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _)
      (Nat.cast_nonneg _), avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _⟩)
    (fun _ => ⟨div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _)
      (Nat.cast_nonneg _), avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _⟩)
    (fun ctx => ⟨div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Nat.cast_nonneg _),
      avg_le_of_forall_le _ 1 fun kStar => by
        unfold transcriptHitProb
        exact (Finset.sum_le_sum fun qs _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]).trans_eq
          (sum_norm_sq_branchStateAux _ _ _ _ _)⟩)
    fun ctx => ?_
  rw [← sub_div, ← Finset.sum_sub_distrib]
  exact (abs_avg_le_avg_abs _).trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun kStar _ =>
      interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ (hagree ctx kStar))
    (Nat.cast_nonneg _))

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- **Sampled (non-collapsed) hidden-`ss*` fiber bound for `H_KDF`** integrated over `μ`. -/
theorem kdf_hidden_fiber_sampled_prob_le {Ctx : Type*} {Z : Ctx → Type*} [∀ c, Fintype (Z c)]
    {q_KDF : ℕ} (μ : PMF Ctx)
    (A_kdf : ∀ c, @QAlg (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m) (Z c)
      (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
        (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _ _ q_KDF)
    (G : ∀ _c, T.SharedSecret → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (H : Ctx → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (P : ∀ c, QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z c) →ₗ[ℂ]
      QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z c))
    (hP : ∀ c, @IsProj ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z c)
      (@instFintypeProd (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m × Z c)
        (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
          (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _) (P c))
    (hagree : ∀ c ss t, t.2.2 ≠ ss → G c ss t = H c t) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    |(∑' c : Ctx, (μ c).toReal *
        ((∑ ss : T.SharedSecret, measProb (P c) (runQAlgBitVec (A_kdf c) (G c ss))) /
          (Fintype.card T.SharedSecret : ℝ))) -
      (∑' c : Ctx, (μ c).toReal * measProb (P c) (runQAlgBitVec (A_kdf c) (H c)))| ≤
      2 * (q_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  refine abs_pmf_tsum_sub_le_ui μ _ _ _
    (fun c => ⟨div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _),
      avg_le_of_forall_le _ 1 fun ss => measProb_le_one (hP c)
        (norm_runQAlgBitVec (A_kdf c) (G c ss)).le⟩)
    (fun c => ⟨measProb_nonneg _ _, measProb_le_one (hP c)
      (norm_runQAlgBitVec (A_kdf c) (H c)).le⟩)
    fun c => kdf_hidden_fiber_prob_le (A_kdf c) (G c) (H c) (hP c) (hagree c)

/-- **Sampled (non-collapsed) different-`epk` challenge-guard bound** integrated over `μ`. -/
theorem diff_epk_guard_sampled_prob_le {Ctx : Type*}
    (cfg : HonestQromConfig T M m) (μ : PMF Ctx)
    (smp : Ctx → HonestSample T m) (pv : Ctx → PublicView T M)
    (tbl : Ctx → MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : Ctx → DecapQuery T → U12Outcome T.Note)
    (realDecap : Ctx → (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) →
      DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) (ε_fresh : ℝ)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ ε_fresh)
    (hagree : ∀ (ctx : Ctx) (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
      (q : DecapQuery T),
      ¬ (isDiffEpkForgery (pv ctx).challenge q ∧
          (cfg.alg.aeadDecrypt
            (cfg.codec.toAeadKeyEquiv
              ({ smp ctx with hKdf := hKdf }.programHKdf cfg
                (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, (smp ctx).ssStar cfg)))
            q.aeadCt).isSome) →
      realDecap ctx hKdf q = guardDiffEpkOracle (pv ctx).challenge (otherDecap ctx) q)
    (hepk : ∀ ctx, (pv ctx).challenge.epk = cfg.epkStar) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    |(∑' ctx : Ctx, (μ ctx).toReal *
        ((∑ hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m,
          interactiveProb (A.toInteractiveQAlg (pv ctx)) (tbl ctx) (fun _ => realDecap ctx hKdf)) /
          (Fintype.card (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) : ℝ))) -
      (∑' ctx : Ctx, (μ ctx).toReal *
        interactiveProb (A.toInteractiveQAlg (pv ctx)) (tbl ctx)
          (fun _ => guardDiffEpkOracle (pv ctx).challenge (otherDecap ctx)))| ≤
      (qD : ℝ) * ε_fresh := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  exact abs_pmf_tsum_sub_le_ui μ _ _ _
    (fun _ => ⟨div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _)
      (Nat.cast_nonneg _), avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _⟩)
    (fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    fun ctx => diff_epk_guard_prob_le cfg (smp ctx) (pv ctx) (tbl ctx) (otherDecap ctx)
      (realDecap ctx) A ε_fresh hfresh (hagree ctx) (hepk ctx)

end SampledGuards

end Xiphos.QROM
