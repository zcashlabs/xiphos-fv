module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Xiphos.QROM.InteractiveQROM
public import Xiphos.Security.Unlinkability

@[expose] public section

/-!
# Draft-Faithful 3-Key Distinct-Label Unlinkability Wrapper

Wraps the wire public-key `(ρ, b)` classical-ROM and interactive 7-oracle QROM unlinkability
bounds from `Xiphos.Security.Unlinkability` and `Xiphos.QROM.InteractiveQROM` to match the 3-key
game in `docs/draft-str4d-xiphos.md` (lines 39–43): three pairwise-distinct diversifier labels
`(d0, d1, d2)`, three labelled public-key pairs `((d0, pk0), (d1, pk1), (d2, pk2))`, uniform
averaging over all distinct label triples, and an exact bridge between independent wallet secrets
and conditioned distinct wallet secrets `s0 ≠ s1`.

## Endpoints

* `DistinctTripleDivs`, `DraftThreeKeyView`, `draftThreeKeyView`: pairwise-distinct label triple
  and labelled 3-key wire public-key view.
* `draft_helper_admits_equal_d0_d1`, `distinctTripleDivs_rejects_equal_d0_d1`,
  `equal_d0_d1_same_seed_forces_equal_wire_seed`, `repeated_challenge_label_distinguishes`:
  separation between the legacy `draftUnlinkabilityDiversifiers` helper (which permits `d0 = d1`)
  and `DistinctTripleDivs`.
* `distinct_wallets_prob_le_of_indep`, `distinct_wallets_cond_prob_le`,
  `distinct_wallets_uniform_pmfDist_le`, `distinct_full_keys_pmfDist_le`: exact identities and
  bounds bridging independent draws `(s0, s1)` to conditioned distinct draws `s0 ≠ s1`.
* `draft_three_key_unlinkability_fixed_prob_le`, `draft_three_key_unlinkability_indep_prob_le`,
  `draft_three_key_unlinkability_distinct_prob_le`,
  `draft_three_key_unlinkability_distinct_uniform_cond_prob_le`: classical-ROM 3-key bounds.
* `draft_three_key_qrom_unlinkability_fixed_prob_le`,
  `draft_three_key_qrom_unlinkability_fixed_raw_prob_le`,
  `draft_three_key_qrom_unlinkability_indep_prob_le`,
  `draft_three_key_qrom_unlinkability_distinct_prob_le`: interactive 7-oracle QROM 3-key bounds.

## Scope and honest caveats

* **Inherited QROM table and schedule limits:** all QROM wrappers inherit the `InteractiveQROM`
  model directly. Equal master seeds `ms0 = ms1` are scored as `0` in `probQromGuessNoColl` (or
  resolved by wallet-`0` priority in `probQromGuessRaw`), non-`H_div` tables and unprogrammed
  `H_div` rows are fixed to `baseTables` (no full shared-table collision game), and the oracle
  schedule `sched` is fixed before the diversifier triple and public-key view are sampled.
* **Distinct secret vectors vs full secret keys:** `distinctPairDist cfg.secretDist` conditions
  on `s0 ≠ s1`, which implies `(s0, ms0) ≠ (s1, ms1)` unconditionally. Conditioning only on full
  key distinctness `(s0, ms0) ≠ (s1, ms1)` incurs the smaller collision gap
  `collProb cfg.secretDist * |T.Seed|⁻¹` (`distinct_full_keys_pmfDist_le`).
* **Equal-label nuance:** when `ms0 ≠ ms1`, setting `d0 = d1` with `d2 ≠ d0` still yields
  distinct `H_div` inputs `(ms0, d0) ≠ (ms1, d0)`. Equal `d0 = d1` forces equal wire seeds
  `rho0 = rho1` when `ms0 = ms1` (`equal_d0_d1_same_seed_forces_equal_wire_seed`), and violates
  the draft's requirement that all three labels be distinct.
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle Xiphos.QROM
open scoped ENNReal

/-! ## Pairwise-distinct diversifier triples and labelled 3-key view -/

/-- Three pairwise-distinct diversifier labels `(d0, d1, d2)` matching the draft's 3-key
unlinkability requirement (`d0 ≠ d1`, `d0 ≠ d2`, and `d1 ≠ d2`). -/
@[ext]
structure DistinctTripleDivs (Div : Type*) where
  /-- Diversifier label paired with wallet `0`'s published public key. -/
  d0 : Div
  /-- Diversifier label paired with wallet `1`'s published public key. -/
  d1 : Div
  /-- Diversifier label paired with the challenge public key. -/
  d2 : Div
  /-- Wallet `0` and wallet `1` carry distinct diversifier labels. -/
  d0_ne_d1 : d0 ≠ d1
  /-- The challenge diversifier differs from wallet `0`'s diversifier. -/
  d0_ne_d2 : d0 ≠ d2
  /-- The challenge diversifier differs from wallet `1`'s diversifier. -/
  d1_ne_d2 : d1 ≠ d2

/-- Equivalence between `DistinctTripleDivs Div` and the subtype of pairwise-distinct ordered
triples in `Div × Div × Div`. -/
def distinctTripleDivsEquiv (Div : Type*) :
    DistinctTripleDivs Div ≃ {p : Div × Div × Div // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
    where
  toFun t := ⟨(t.d0, t.d1, t.d2), t.d0_ne_d1, t.d0_ne_d2, t.d1_ne_d2⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv t := by cases t; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl

/-- Decidable equality on `DistinctTripleDivs Div` induced by `DecidableEq Div`. -/
instance instDecidableEqDistinctTripleDivs {Div : Type*} [DecidableEq Div] :
    DecidableEq (DistinctTripleDivs Div) :=
  Equiv.decidableEq (distinctTripleDivsEquiv Div)

/-- Finite enumeration of `DistinctTripleDivs Div` via `distinctTripleDivsEquiv`. -/
noncomputable instance instFintypeDistinctTripleDivs {Div : Type*}
    [Fintype Div] [DecidableEq Div] : Fintype (DistinctTripleDivs Div) :=
  Fintype.ofEquiv _ (distinctTripleDivsEquiv Div).symm

/-- Embed a pairwise-distinct triple into `UnlinkabilityDiversifiers Div 1` (forgetting only
`d0 ≠ d1`, which the legacy `M = 1` helper does not record). -/
def DistinctTripleDivs.toUnlinkabilityDiversifiers {Div : Type*}
    (t : DistinctTripleDivs Div) : UnlinkabilityDiversifiers Div 1 :=
  draftUnlinkabilityDiversifiers t.d0 t.d1 t.d2 t.d0_ne_d2.symm t.d1_ne_d2.symm

/-- Any type with at least three elements admits a `DistinctTripleDivs`. -/
theorem distinctTripleDivs_nonempty_of_three_le_card {Div : Type*}
    [Fintype Div] [DecidableEq Div] (h : 3 ≤ Fintype.card Div) :
    Nonempty (DistinctTripleDivs Div) := by
  have h1 : 1 < (Finset.univ : Finset Div).card := by simpa using lt_of_lt_of_le (by decide) h
  obtain ⟨d0, _, d1, _, h01⟩ := Finset.one_lt_card.mp h1
  have hcard_erase : 0 < ((Finset.univ.erase d0).erase d1).card := by
    have hd1_mem : d1 ∈ Finset.univ.erase d0 :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ d1⟩
    rw [Finset.card_erase_of_mem hd1_mem, Finset.card_erase_of_mem (Finset.mem_univ d0),
      Finset.card_univ]
    omega
  obtain ⟨d2, hd2⟩ := Finset.card_pos.mp hcard_erase
  have h12 : d2 ≠ d1 := (Finset.mem_erase.mp hd2).1
  have h02 : d2 ≠ d0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd2).2).1
  exact ⟨⟨d0, d1, d2, h01, h02.symm, h12.symm⟩⟩

/-- For any root matrix seed `ms`, a `DistinctTripleDivs` yields three pairwise-distinct
`H_div` inputs `(ms, d0)`, `(ms, d1)`, and `(ms, d2)`. -/
theorem distinct_labels_same_seed_keeps_queries_distinct {Seed Div : Type*}
    (t : DistinctTripleDivs Div) (ms : Seed) :
    (ms, t.d0) ≠ (ms, t.d1) ∧ (ms, t.d0) ≠ (ms, t.d2) ∧ (ms, t.d1) ≠ (ms, t.d2) :=
  ⟨fun h => t.d0_ne_d1 (Prod.mk.inj h).2,
   fun h => t.d0_ne_d2 (Prod.mk.inj h).2,
   fun h => t.d1_ne_d2 (Prod.mk.inj h).2⟩

/-- Labelled 3-key unlinkability view containing three `(diversifier, public key)` pairs:
wallet `0`, wallet `1`, and the challenge pair. -/
abbrev DraftThreeKeyView (Div Matrix Sample : Type*) :=
  (Div × (Matrix × Sample)) × (Div × (Matrix × Sample)) × (Div × (Matrix × Sample))

/-- Attach pairwise-distinct diversifier labels `t` to an `M = 1` `UnlinkabilityView`. -/
def draftThreeKeyView {Div Matrix Sample : Type*}
    (t : DistinctTripleDivs Div) (v : UnlinkabilityView Matrix Sample 1) :
    DraftThreeKeyView Div Matrix Sample :=
  ((t.d0, (v.1.1 0, v.1.2 0)),
   (t.d1, (v.2.1.1 0, v.2.1.2 0)),
   (t.d2, v.2.2))

/-- The three diversifier labels carried by `draftThreeKeyView` are always pairwise distinct. -/
theorem draftThreeKeyView_labels_distinct {Div Matrix Sample : Type*}
    (t : DistinctTripleDivs Div) (v : UnlinkabilityView Matrix Sample 1) :
    let view := draftThreeKeyView t v
    view.1.1 ≠ view.2.1.1 ∧ view.1.1 ≠ view.2.2.1 ∧ view.2.1.1 ≠ view.2.2.1 :=
  ⟨t.d0_ne_d1, t.d0_ne_d2, t.d1_ne_d2⟩

/-! ## Equal-label separation witness and `Fin 3` non-vacuity -/

/-- The legacy `draftUnlinkabilityDiversifiers` helper admits `d0 = d1` on `Fin 3`. -/
theorem draft_helper_admits_equal_d0_d1 :
    ∃ u : UnlinkabilityDiversifiers (Fin 3) 1, u.d0 0 = u.d1 0 :=
  ⟨draftUnlinkabilityDiversifiers (0 : Fin 3) 0 1 (by decide) (by decide), rfl⟩

/-- No `DistinctTripleDivs` allows equal first and second diversifiers `d0 = d1`. -/
theorem distinctTripleDivs_rejects_equal_d0_d1 {Div : Type*} (d : Div) :
    ¬ ∃ t : DistinctTripleDivs Div, t.d0 = d ∧ t.d1 = d := by
  rintro ⟨t, h0, h1⟩
  exact t.d0_ne_d1 (h0.trans h1.symm)

/-- Concrete non-vacuity witness on `Fin 3`: `(0, 1, 2)` inhabits `DistinctTripleDivs (Fin 3)`. -/
def fin3DistinctTriple : DistinctTripleDivs (Fin 3) :=
  ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- `DistinctTripleDivs (Fin 3)` is nonempty. -/
theorem distinctTripleDivs_fin3_nonempty : Nonempty (DistinctTripleDivs (Fin 3)) :=
  ⟨fin3DistinctTriple⟩

/-- `DistinctTripleDivs (Fin 3)` contains exactly the `6` permutations of `{0, 1, 2}`. -/
theorem distinctTripleDivs_fin3_card : Fintype.card (DistinctTripleDivs (Fin 3)) = 6 := by
  classical
  rw [Fintype.card_congr (distinctTripleDivsEquiv (Fin 3))]
  decide

/-- Strictness on `Fin 3`: `(0, 0, 1)` satisfies `draftUnlinkabilityDiversifiers`'s side
conditions while failing `DistinctTripleDivs`. -/
theorem draft_helper_strictly_weaker_than_distinct :
    ∃ d0 d1 d2 : Fin 3, d2 ≠ d0 ∧ d2 ≠ d1 ∧
      ¬ ∃ t : DistinctTripleDivs (Fin 3), t.d0 = d0 ∧ t.d1 = d1 ∧ t.d2 = d2 := by
  refine ⟨0, 0, 1, by decide, by decide, ?_⟩
  rintro ⟨t, h0, h1, _⟩
  exact t.d0_ne_d1 (h0.trans h1.symm)

/-- Querying a repeated diversifier `d` under the same root seed `ms` through the shared lazy
random oracle `H_div` forces both derived wire seeds to agree with probability `1`. -/
theorem equal_d0_d1_same_seed_forces_equal_wire_seed {T : XiphosTypes}
    (ms : T.Seed) (d : T.Div) :
    ((queryDivTuple ms 1 (fun _ => d) >>= fun rho0 =>
      queryDivTuple ms 1 (fun _ => d) >>= fun rho1 =>
        .pure (decide (rho0 0 = rho1 0))).runRandom []).map Prod.fst = PMF.pure true := by
  have hq :
      (queryDivTuple ms 1 (fun _ => d) >>= fun rho0 =>
        queryDivTuple ms 1 (fun _ => d) >>= fun rho1 =>
          .pure (decide (rho0 0 = rho1 0))) =
      MultiOracleComp.query (spec := xiphosOracleSpec T) .H_div (ms, d) fun r0 =>
        MultiOracleComp.query .H_div (ms, d) fun r1 => .pure (decide (r0 = r1)) := rfl
  rw [hq, runRandom_query_none (spec := xiphosOracleSpec T) (h := List.dlookup_nil _),
    PMF.map_bind]
  have hinner (r0 : T.Seed) :
      ((MultiOracleComp.query (spec := xiphosOracleSpec T) .H_div (ms, d) fun r1 =>
          .pure (decide (r0 = r1))).runRandom
        [⟨⟨.H_div, (ms, d)⟩, r0⟩]).map Prod.fst = PMF.pure true := by
    rw [runRandom_query_some (spec := xiphosOracleSpec T) (r := r0)
      (h := by simp [List.dlookup])]
    simp [MultiOracleComp.runRandom, pmf_map_pure]
  simp_rw [hinner]
  exact PMF.bind_const (uniform T.Seed) (PMF.pure true)

/-- Trivial distinguisher testing whether the challenge public key differs from wallet `0`'s
public key (wins immediately when challenge label `d2` repeats `d0`). -/
def labelReuseAttack {Div Seed Sample : Type*} [DecidableEq Seed] [DecidableEq Sample]
    (v : DraftThreeKeyView Div Seed Sample) : Bool :=
  decide (v.2.2.2 ≠ v.1.2)

/-- **Challenge-label reuse attack.** When `d2 = d0`, `labelReuseAttack` outputs `false` on
wallet `0`'s challenge key and `true` on wallet `1`'s challenge key whenever `pk1AtD0 ≠ pk0`. -/
theorem repeated_challenge_label_distinguishes {Div Seed Sample : Type*}
    [DecidableEq Seed] [DecidableEq Sample]
    (d0 d1 : Div) (pk0 pk1 pk1AtD0 : Seed × Sample) (hne : pk1AtD0 ≠ pk0) :
    labelReuseAttack ((d0, pk0), (d1, pk1), (d0, pk0)) = false ∧
    labelReuseAttack ((d0, pk0), (d1, pk1), (d0, pk1AtD0)) = true :=
  ⟨by simp [labelReuseAttack], by simp [labelReuseAttack, hne]⟩

/-- Label-reading dummy adversary on `Fin 3` witnessing that `draftThreeKeyView` preserves the
diversifier label instead of erasing it. -/
def firstLabelIsZeroAdv {Seed Sample : Type*}
    (v : DraftThreeKeyView (Fin 3) Seed Sample) : Bool :=
  decide (v.1.1 = 0)

/-- `firstLabelIsZeroAdv` distinguishes distinct triples whose first label is `0` from those
whose first label is `1`. -/
theorem draftThreeKeyView_preserves_labels {Seed Sample : Type*} (pk : Seed × Sample) :
    let t0 : DistinctTripleDivs (Fin 3) := ⟨0, 1, 2, by decide, by decide, by decide⟩
    let t1 : DistinctTripleDivs (Fin 3) := ⟨1, 0, 2, by decide, by decide, by decide⟩
    firstLabelIsZeroAdv (draftThreeKeyView t0 ((fun _ => pk.1, fun _ => pk.2),
      (fun _ => pk.1, fun _ => pk.2), pk)) = true ∧
    firstLabelIsZeroAdv (draftThreeKeyView t1 ((fun _ => pk.1, fun _ => pk.2),
      (fun _ => pk.1, fun _ => pk.2), pk)) = false := by
  simp [firstLabelIsZeroAdv, draftThreeKeyView]

/-! ## Independent vs. distinct wallet secrets bridge -/

/-- Collision probability `∑' a, μ a * μ a` of two independent draws from `μ`. -/
noncomputable def collProb {α : Type*} (μ : PMF α) : ℝ≥0∞ :=
  ∑' a, μ a * μ a

/-- Every `PMF` has collision probability at most `1`. -/
theorem collProb_le_one {α : Type*} (μ : PMF α) : collProb μ ≤ 1 := by
  calc ∑' a, μ a * μ a
      ≤ ∑' a, μ a * 1 :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul_right (PMF.coe_le_one μ a) (μ a)
    _ = 1 := by simpa only [mul_one] using μ.tsum_coe

/-- The collision probability of a uniform distribution on a nonempty finite type is
`|α|⁻¹`. -/
theorem collProb_uniform {α : Type*} [Fintype α] [Nonempty α] :
    collProb (uniform α) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have hne0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnet : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [collProb, tsum_fintype, uniform_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnet, one_mul]

/-- Helper: independent product `PMF` evaluated at `(a, b)` equals `μ a * ν b`. -/
private theorem prodPMF_apply {α β : Type*} (μ : PMF α) (ν : PMF β) (p : α × β) :
    (μ.bind fun a => ν.map fun b => (a, b)) p = μ p.1 * ν p.2 := by
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp
    · intro b hb
      have : p ≠ (p.1, b) := fun h => hb (congrArg Prod.snd h).symm
      simp [this]
  · intro a ha
    rw [PMF.map_apply]
    have hzero : (∑' b : β, @ite ℝ≥0∞ (p = (a, b)) (Classical.propDecidable _) (ν b) 0) = 0 := by
      have hpt : ∀ b : β,
          @ite ℝ≥0∞ (p = (a, b)) (Classical.propDecidable _) (ν b) 0 = 0 := fun b =>
        ite_eq_right fun h => ha (congrArg Prod.fst h).symm
      rw [tsum_congr hpt, tsum_zero]
    rw [hzero, mul_zero]

/-- Collision probability factorizes across independent product distributions. -/
theorem collProb_prod {α β : Type*} (μ : PMF α) (ν : PMF β) :
    collProb (μ.bind fun a => ν.map fun b => (a, b)) = collProb μ * collProb ν := by
  simp only [collProb, prodPMF_apply]
  rw [ENNReal.tsum_prod']
  calc ∑' a : α, ∑' b : β, μ a * ν b * (μ a * ν b)
      = ∑' a : α, (μ a * μ a) * ∑' b : β, ν b * ν b := by
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => by ring
    _ = (∑' a : α, μ a * μ a) * ∑' b : β, ν b * ν b := ENNReal.tsum_mul_right

/-- Helper: `∑' p : α × α, μ p.1 * μ p.2 = 1` for any `PMF μ`. -/
private theorem tsum_pair_mul_eq_one {α : Type*} (μ : PMF α) :
    ∑' p : α × α, μ p.1 * μ p.2 = 1 := by
  rw [ENNReal.tsum_prod']
  calc ∑' a : α, ∑' b : α, μ a * μ b
      = ∑' a : α, μ a * ∑' b : α, μ b := tsum_congr fun _ => ENNReal.tsum_mul_left
    _ = 1 := by simp only [μ.tsum_coe, mul_one]

/-- Helper: splitting a double `ENNReal` sum into diagonal and off-diagonal parts. -/
private theorem tsum_pair_eq_offDiag_add_diag {α : Type*} [DecidableEq α]
    (f : α → α → ℝ≥0∞) :
    ∑' p : α × α, f p.1 p.2 =
      (∑' p : α × α, if p.1 = p.2 then 0 else f p.1 p.2) + ∑' a : α, f a a := by
  have hdiag : ∑' p : α × α, (if p.1 = p.2 then f p.1 p.2 else 0) = ∑' a : α, f a a := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single a]
    · simp
    · intro b hb; simp [Ne.symm hb]
  rw [← hdiag, ← ENNReal.tsum_add]
  refine tsum_congr fun p => by by_cases h : p.1 = p.2 <;> simp [h]

/-- Whenever `μ` puts positive mass on two distinct elements, `collProb μ < 1`. -/
theorem collProb_lt_one_of_exists_ne {α : Type*} [DecidableEq α] {μ : PMF α}
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) :
    collProb μ < 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have hsplit := tsum_pair_eq_offDiag_add_diag (fun x y => μ x * μ y)
  rw [tsum_pair_mul_eq_one μ] at hsplit
  have hoff_pos : 0 < ∑' p : α × α, (if p.1 = p.2 then 0 else μ p.1 * μ p.2) := by
    have hterm : 0 < (if (a, b).1 = (a, b).2 then (0 : ℝ≥0∞) else μ a * μ b) := by
      simp only [hab, ↓reduceIte]
      exact ENNReal.mul_pos ha hb
    exact lt_of_lt_of_le hterm
      (ENNReal.le_tsum (f := fun p : α × α => if p.1 = p.2 then 0 else μ p.1 * μ p.2) (a, b))
  have hdiag_ne_top : collProb μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (collProb_le_one μ)
  have hadd : (∑' p : α × α, if p.1 = p.2 then 0 else μ p.1 * μ p.2) + collProb μ = 1 :=
    hsplit.symm
  exact lt_of_lt_of_eq (by
    calc collProb μ = 0 + collProb μ := (zero_add _).symm
      _ < (∑' p : α × α, if p.1 = p.2 then 0 else μ p.1 * μ p.2) + collProb μ :=
          ENNReal.add_lt_add_right hdiag_ne_top hoff_pos) hadd

/-- Two independent draws from `uniform α` admit distinct elements whenever `2 ≤ |α|`. -/
theorem exists_ne_uniform_support {α : Type*} [Fintype α] [Nonempty α]
    (h : 2 ≤ Fintype.card α) :
    ∃ a b : α, a ∈ (uniform α).support ∧ b ∈ (uniform α).support ∧ a ≠ b := by
  have hlt : 1 < (Finset.univ : Finset α).card := by simpa using lt_of_lt_of_le (by decide) h
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hlt
  have hmem (x : α) : x ∈ (uniform α).support := by
    rw [PMF.mem_support_iff, uniform_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact ⟨a, b, hmem a, hmem b, hab⟩

/-- Off-diagonal mass of `μ × μ` sums to `1` after dividing by `1 - collProb μ`. -/
theorem distinctPairDist_hasSum {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) :
    HasSum (fun p : α × α => if p.1 = p.2 then 0 else μ p.1 * μ p.2 / (1 - collProb μ)) 1 := by
  have hlt : collProb μ < 1 := collProb_lt_one_of_exists_ne h
  have hq_net : collProb μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (collProb_le_one μ)
  have hden_ne0 : 1 - collProb μ ≠ 0 := (tsub_pos_of_lt hlt).ne'
  have hden_net : 1 - collProb μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hoff : ∑' p : α × α, (if p.1 = p.2 then 0 else μ p.1 * μ p.2) = 1 - collProb μ := by
    have hsplit := tsum_pair_eq_offDiag_add_diag (fun x y => μ x * μ y)
    rw [tsum_pair_mul_eq_one μ] at hsplit
    exact ENNReal.eq_sub_of_add_eq hq_net hsplit.symm
  have hsum : ∑' p : α × α,
      (if p.1 = p.2 then 0 else μ p.1 * μ p.2 / (1 - collProb μ)) = 1 := by
    have hrew (p : α × α) :
        (if p.1 = p.2 then (0 : ℝ≥0∞) else μ p.1 * μ p.2 / (1 - collProb μ)) =
          (if p.1 = p.2 then 0 else μ p.1 * μ p.2) * (1 - collProb μ)⁻¹ := by
      by_cases hp : p.1 = p.2 <;> simp [hp, div_eq_mul_inv]
    rw [tsum_congr hrew, ENNReal.tsum_mul_right, hoff, ENNReal.mul_inv_cancel hden_ne0 hden_net]
  have hs := (ENNReal.summable (f := fun p : α × α =>
    if p.1 = p.2 then 0 else μ p.1 * μ p.2 / (1 - collProb μ))).hasSum
  rwa [hsum] at hs

/-- Distribution of `(a, b) ← μ × μ` conditioned on `a ≠ b`. -/
noncomputable def distinctPairDist {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) : PMF (α × α) :=
  ⟨fun p => if p.1 = p.2 then 0 else μ p.1 * μ p.2 / (1 - collProb μ),
    distinctPairDist_hasSum μ h⟩

/-- Point-mass formula for `distinctPairDist`. -/
@[simp] theorem distinctPairDist_apply {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) (p : α × α) :
    distinctPairDist μ h p = if p.1 = p.2 then 0 else μ p.1 * μ p.2 / (1 - collProb μ) := rfl

/-- Every pair drawn from `distinctPairDist μ h` satisfies `p.1 ≠ p.2`. -/
theorem distinctPairDist_support_ne {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) {p : α × α}
    (hp : p ∈ (distinctPairDist μ h).support) : p.1 ≠ p.2 := by
  intro heq
  rw [PMF.mem_support_iff, distinctPairDist_apply, ite_eq_left heq] at hp
  exact hp rfl

/-- Run `game` on two independent draws `(a, b) ← μ × μ`. -/
noncomputable def indepPairGame {α : Type*} (μ : PMF α) (game : α → α → PMF Bool) : PMF Bool :=
  μ.bind fun a => μ.bind fun b => game a b

/-- Run `game` on two draws `(a, b) ← μ × μ` conditioned on `a ≠ b`. -/
noncomputable def distinctPairGame {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b)
    (game : α → α → PMF Bool) : PMF Bool :=
  (distinctPairDist μ h).bind fun p => game p.1 p.2

/-- Exact decomposition relating independent draws and distinct draws:
`Pr[indep] = (1 - collProb μ) * Pr[distinct] + ∑' a, μ a * μ a * game a a true`. -/
theorem indepPairGame_true_eq_distinct_add_diag {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) (game : α → α → PMF Bool) :
    (indepPairGame μ game) true =
      (1 - collProb μ) * (distinctPairGame μ h game) true +
        ∑' a : α, μ a * μ a * game a a true := by
  have hlt : collProb μ < 1 := collProb_lt_one_of_exists_ne h
  have hden_ne0 : 1 - collProb μ ≠ 0 := (tsub_pos_of_lt hlt).ne'
  have hden_net : 1 - collProb μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hind : (indepPairGame μ game) true = ∑' p : α × α, μ p.1 * μ p.2 * game p.1 p.2 true := by
    simp only [indepPairGame, PMF.bind_apply, ENNReal.tsum_prod']
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun b => by ring
  have hdist : (1 - collProb μ) * (distinctPairGame μ h game) true =
      ∑' p : α × α, if p.1 = p.2 then 0 else μ p.1 * μ p.2 * game p.1 p.2 true := by
    rw [show (1 - collProb μ) * (distinctPairGame μ h game) true =
        (1 - collProb μ) * ∑' p : α × α, distinctPairDist μ h p * game p.1 p.2 true by
      simp [distinctPairGame, PMF.bind_apply], ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    simp only [distinctPairDist_apply]
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      rw [← mul_assoc, div_eq_mul_inv, mul_comm (μ p.1 * μ p.2), ← mul_assoc,
        ENNReal.mul_inv_cancel hden_ne0 hden_net, one_mul]
  rw [hind, hdist, tsum_pair_eq_offDiag_add_diag (fun a b => μ a * μ b * game a b true)]

/-- Exact conditional-probability identity:
`Pr[distinct] = (Pr[indep] - ∑' a, μ a * μ a * game a a true) / (1 - collProb μ)`. -/
theorem distinctPairGame_true_eq_sub_div {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) (game : α → α → PMF Bool) :
    (distinctPairGame μ h game) true =
      ((indepPairGame μ game) true - ∑' a : α, μ a * μ a * game a a true) / (1 - collProb μ) := by
  have hlt : collProb μ < 1 := collProb_lt_one_of_exists_ne h
  have hden_ne0 : 1 - collProb μ ≠ 0 := (tsub_pos_of_lt hlt).ne'
  have hden_net : 1 - collProb μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hdiag_le : ∑' a : α, μ a * μ a * game a a true ≤ collProb μ := by
    calc ∑' a : α, μ a * μ a * game a a true
        ≤ ∑' a : α, μ a * μ a * 1 :=
          ENNReal.tsum_le_tsum fun a => mul_le_mul_right (PMF.coe_le_one (game a a) true) _
      _ = collProb μ := by simp only [mul_one]; rfl
  have hdiag_net : ∑' a : α, μ a * μ a * game a a true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hdiag_le.trans (collProb_le_one μ))
  have hsub := ENNReal.eq_sub_of_add_eq hdiag_net
    (indepPairGame_true_eq_distinct_add_diag μ h game).symm
  rw [← hsub, mul_comm, ENNReal.mul_div_cancel_right hden_ne0 hden_net]

/-- **Exact conditional wallet-distinctness bound.** Conditioning `(s0, s1) ← μ × μ` on `s0 ≠ s1`
multiplies any event probability by at most `(1 - collProb μ)⁻¹`. -/
theorem distinct_wallets_cond_prob_le {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) (game : α → α → PMF Bool) :
    (distinctPairGame μ h game) true ≤ (indepPairGame μ game) true / (1 - collProb μ) := by
  rw [distinctPairGame_true_eq_sub_div μ h game]
  exact ENNReal.div_le_div_right tsub_le_self _

/-- **Independent-to-distinct wallet TV bridge.** The distinguishing gap between independent
`(s0, s1) ← μ × μ` and conditioned distinct `(s0, s1) | s0 ≠ s1` is at most `collProb μ`. -/
theorem distinct_wallets_prob_le_of_indep {α : Type*} [DecidableEq α] (μ : PMF α)
    (h : ∃ a b, a ∈ μ.support ∧ b ∈ μ.support ∧ a ≠ b) (game : α → α → PMF Bool) :
    pmfDist (indepPairGame μ game) (distinctPairGame μ h game) ≤ collProb μ := by
  have heq := indepPairGame_true_eq_distinct_add_diag μ h game
  have hdiag_le : ∑' a : α, μ a * μ a * game a a true ≤ collProb μ := by
    calc ∑' a : α, μ a * μ a * game a a true
        ≤ ∑' a : α, μ a * μ a * 1 :=
          ENNReal.tsum_le_tsum fun a => mul_le_mul_right (PMF.coe_le_one (game a a) true) _
      _ = collProb μ := by simp only [mul_one]; rfl
  have hdir1 : (indepPairGame μ game) true - (distinctPairGame μ h game) true ≤ collProb μ := by
    refine tsub_le_iff_left.mpr ?_
    calc (indepPairGame μ game) true
        = (1 - collProb μ) * (distinctPairGame μ h game) true +
            ∑' a : α, μ a * μ a * game a a true := heq
      _ ≤ 1 * (distinctPairGame μ h game) true + collProb μ :=
          add_le_add (mul_le_mul_left tsub_le_self _) hdiag_le
      _ = (distinctPairGame μ h game) true + collProb μ := by rw [one_mul]
  have hdir2 : (distinctPairGame μ h game) true - (indepPairGame μ game) true ≤ collProb μ := by
    refine tsub_le_iff_left.mpr ?_
    have hsplit : (distinctPairGame μ h game) true =
        (1 - collProb μ) * (distinctPairGame μ h game) true +
          collProb μ * (distinctPairGame μ h game) true := by
      rw [← add_mul, tsub_add_cancel_of_le (collProb_le_one μ), one_mul]
    calc (distinctPairGame μ h game) true
        = (1 - collProb μ) * (distinctPairGame μ h game) true +
            collProb μ * (distinctPairGame μ h game) true := hsplit
      _ ≤ (indepPairGame μ game) true + collProb μ * 1 :=
          add_le_add (heq ▸ le_self_add)
            (mul_le_mul_right (PMF.coe_le_one (distinctPairGame μ h game) true) _)
      _ = (indepPairGame μ game) true + collProb μ := by rw [mul_one]
  exact max_le hdir1 hdir2

/-- Uniform specialization of `distinct_wallets_prob_le_of_indep`: for `μ = uniform α` with
`2 ≤ |α|`, independent and distinct pairs differ by at most `|α|⁻¹`. -/
theorem distinct_wallets_uniform_pmfDist_le {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (h : 2 ≤ Fintype.card α) (game : α → α → PMF Bool) :
    pmfDist (indepPairGame (uniform α) game)
      (distinctPairGame (uniform α) (exists_ne_uniform_support h) game) ≤
      (Fintype.card α : ℝ≥0∞)⁻¹ :=
  (distinct_wallets_prob_le_of_indep (uniform α) (exists_ne_uniform_support h) game).trans_eq
    collProb_uniform

/-- Uniform specialization of `distinct_wallets_cond_prob_le`: for `μ = uniform α` with
`2 ≤ |α|`, `Pr[distinct] ≤ Pr[indep] / (1 - |α|⁻¹)`. -/
theorem distinct_wallets_uniform_cond_prob_le {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (h : 2 ≤ Fintype.card α) (game : α → α → PMF Bool) :
    (distinctPairGame (uniform α) (exists_ne_uniform_support h) game) true ≤
      (indepPairGame (uniform α) game) true / (1 - (Fintype.card α : ℝ≥0∞)⁻¹) := by
  simpa only [collProb_uniform] using
    distinct_wallets_cond_prob_le (uniform α) (exists_ne_uniform_support h) game

/-- Full-key distinctness corollary: conditioning on `(s0, ms0) ≠ (s1, ms1)` for independent
`(s, ms) ← secretDist × uniform Seed` shifts any event probability by at most
`collProb secretDist * |Seed|⁻¹`. -/
theorem distinct_full_keys_pmfDist_le {Secret Seed : Type*} [DecidableEq Secret]
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed]
    (secretDist : PMF Secret)
    (h : ∃ p q, p ∈ (secretDist.bind fun s => (uniform Seed).map fun ms => (s, ms)).support ∧
      q ∈ (secretDist.bind fun s => (uniform Seed).map fun ms => (s, ms)).support ∧ p ≠ q)
    (game : (Secret × Seed) → (Secret × Seed) → PMF Bool) :
    let keyDist := secretDist.bind fun s => (uniform Seed).map fun ms => (s, ms)
    pmfDist (indepPairGame keyDist game) (distinctPairGame keyDist h game) ≤
      collProb secretDist * (Fintype.card Seed : ℝ≥0∞)⁻¹ := by
  intro keyDist
  refine (distinct_wallets_prob_le_of_indep keyDist h game).trans_eq ?_
  rw [collProb_prod, collProb_uniform]

/-! ## Draft 3-key classical-ROM unlinkability wrapper -/

/-- Adaptive classical-ROM adversary receiving the draft's three labelled `(diversifier, (ρ, b))`
public-key pairs (`DraftThreeKeyView T.Div T.Seed Sample`). -/
structure DraftThreeKeyRomAdversary (T : XiphosTypes) (Sample : Type*) where
  /-- Computation producing a guess bit from the labelled 3-key view and oracle access. -/
  run : DraftThreeKeyView T.Div T.Seed Sample → MultiOracleComp (xiphosOracleSpec T) Bool
  /-- Per-oracle query budget valid on every view. -/
  q : XiphosOracleId → ℕ
  /-- Query budget certificate. -/
  queryBound : ∀ view, (run view).QueryBound q

/-- Specialize a `DraftThreeKeyRomAdversary` to a fixed distinct diversifier triple `t`. -/
def DraftThreeKeyRomAdversary.fixDivs {T : XiphosTypes} {Sample : Type*}
    (A : DraftThreeKeyRomAdversary T Sample) (t : DistinctTripleDivs T.Div) :
    AdaptiveSeededUnlinkabilityAdversary T Sample 1 where
  run view := A.run (draftThreeKeyView t view)
  q := A.q
  queryBound view := A.queryBound (draftThreeKeyView t view)

/-- Wrap a `DraftThreeKeyRomAdversary` into a plain `M = 1` unlinkability adversary that samples
the distinct diversifier triple uniformly and runs `A` against a fresh lazy random-oracle log. -/
noncomputable def DraftThreeKeyRomAdversary.toAvgPlain {T : XiphosTypes} {Sample : Type*}
    [Fintype T.Div] [DecidableEq T.Div] [Nonempty (DistinctTripleDivs T.Div)]
    (A : DraftThreeKeyRomAdversary T Sample) : UnlinkabilityAdversary T.Seed Sample 1 where
  run view := (uniform (DistinctTripleDivs T.Div)).bind fun t =>
    ((A.run (draftThreeKeyView t view)).runRandom []).map Prod.fst

/-- Inner draft 3-key classical-ROM game for fixed wallet secrets `(s0, s1)` and distinct label
triple `t`, matching `unlinkRomSeededTrueGuessGame` verbatim. -/
noncomputable def draftThreeKeyPairGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*}
    (t : DistinctTripleDivs T.Div)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : DraftThreeKeyRomAdversary T Sample) (s0 s1 : Secret) : PMF Bool :=
  (uniform Bool).bind fun b =>
    (uniform T.Seed).bind fun ms0 =>
      (uniform T.Seed).bind fun ms1 =>
        let comp : MultiOracleComp (xiphosOracleSpec T) Bool :=
          queryDivTuple ms0 1 t.toUnlinkabilityDiversifiers.d0 >>= fun rho0 =>
          queryDivTuple ms1 1 t.toUnlinkabilityDiversifiers.d1 >>= fun rho1 =>
          .query .H_div (if b then ms1 else ms0, t.d2) fun rhoStar =>
            A.run (draftThreeKeyView t
              (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)) >>=
              fun b' => .pure (decide (b' = b))
        (comp.runRandom []).map Prod.fst

/-- Draft 3-key classical-ROM game for a fixed pairwise-distinct diversifier triple `t`. -/
noncomputable def draftThreeKeyTrueGuessGameFixed {T : XiphosTypes}
    {Secret Matrix Sample : Type*}
    (t : DistinctTripleDivs T.Div)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : DraftThreeKeyRomAdversary T Sample) : PMF Bool :=
  unlinkRomSeededTrueGuessGame t.toUnlinkabilityDiversifiers cfg genMat (A.fixDivs t)

/-- Draft 3-key classical-ROM game averaged uniformly over all pairwise-distinct diversifier
triples with independent wallet secrets `(s0, s1) ← cfg.secretDist × cfg.secretDist`. -/
noncomputable def draftThreeKeyTrueGuessGameAvg {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype T.Div] [DecidableEq T.Div]
    [Nonempty (DistinctTripleDivs T.Div)]
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : DraftThreeKeyRomAdversary T Sample) : PMF Bool :=
  (uniform (DistinctTripleDivs T.Div)).bind fun t =>
    draftThreeKeyTrueGuessGameFixed t cfg genMat A

/-- Draft 3-key classical-ROM game averaged uniformly over all pairwise-distinct diversifier
triples and conditioned on distinct wallet secrets `s0 ≠ s1`. -/
noncomputable def draftThreeKeyTrueGuessGameDistinct {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [DecidableEq Secret] [Fintype T.Div] [DecidableEq T.Div]
    [Nonempty (DistinctTripleDivs T.Div)]
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (hne : ∃ s0 s1, s0 ∈ cfg.secretDist.support ∧ s1 ∈ cfg.secretDist.support ∧ s0 ≠ s1)
    (A : DraftThreeKeyRomAdversary T Sample) : PMF Bool :=
  distinctPairGame cfg.secretDist hne fun s0 s1 =>
    (uniform (DistinctTripleDivs T.Div)).bind fun t =>
      draftThreeKeyPairGame t cfg genMat A s0 s1

/-- **Fixed-triple draft 3-key classical-ROM unlinkability.** Specializes
`adaptive_seeded_unlinkability_prob_le` to any pairwise-distinct diversifier triple `t` with
labelled view `draftThreeKeyView t`. -/
theorem draft_three_key_unlinkability_fixed_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Sample] [Nonempty Sample]
    (t : DistinctTripleDivs T.Div)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : DraftThreeKeyRomAdversary T Sample) :
    (draftThreeKeyTrueGuessGameFixed t cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage (cfg.ofSeeded genMat) 2
        (unlinkDist0 (cfg.ofSeeded genMat) 1 (A.fixDivs t).toPlain) +
      mlwrAdvantage (cfg.ofSeeded genMat) 2
        (unlinkDist1 T.Seed Sample 1 (A.fixDivs t).toPlain) +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed :=
  adaptive_seeded_unlinkability_prob_le t.toUnlinkabilityDiversifiers cfg genMat (A.fixDivs t)

/-- Helper: re-order `draftThreeKeyTrueGuessGameAvg` into `indepPairGame` over `(s0, s1)`. -/
private theorem draftThreeKeyTrueGuessGameAvg_eq_indepPairGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype T.Div] [DecidableEq T.Div]
    [Nonempty (DistinctTripleDivs T.Div)]
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : DraftThreeKeyRomAdversary T Sample) :
    draftThreeKeyTrueGuessGameAvg cfg genMat A =
      indepPairGame cfg.secretDist fun s0 s1 =>
        (uniform (DistinctTripleDivs T.Div)).bind fun t =>
          draftThreeKeyPairGame t cfg genMat A s0 s1 := by
  unfold draftThreeKeyTrueGuessGameAvg draftThreeKeyTrueGuessGameFixed
    unlinkRomSeededTrueGuessGame indepPairGame
  rw [PMF.bind_comm]
  refine congrArg (cfg.secretDist.bind ·) (funext fun s0 => ?_)
  rw [PMF.bind_comm]
  rfl

/-- Helper: push a constant additive term out of a `PMF.bind` expectation at `true`. -/
private theorem pmf_bind_true_add_const {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑' a, μ a * (f a + c)) = (∑' a, μ a * f a) + c := by
  simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- **Draft 3-key classical-ROM unlinkability (uniform distinct labels, independent wallets).**
Averages over all pairwise-distinct `(d0, d1, d2)` triples with one shared averaged MLWR
distinguisher `A.toAvgPlain` (no triangle-inequality loss across triples) and independent wallet
secrets `(s0, s1) ← cfg.secretDist × cfg.secretDist`. -/
theorem draft_three_key_unlinkability_indep_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype T.Div] [DecidableEq T.Div]
    [Nonempty (DistinctTripleDivs T.Div)] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : DraftThreeKeyRomAdversary T Sample) :
    (draftThreeKeyTrueGuessGameAvg cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage (cfg.ofSeeded genMat) 2
        (unlinkDist0 (cfg.ofSeeded genMat) 1 A.toAvgPlain) +
      mlwrAdvantage (cfg.ofSeeded genMat) 2
        (unlinkDist1 T.Seed Sample 1 A.toAvgPlain) +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
  let B : ℝ≥0∞ := (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed
  have hdec : (draftThreeKeyTrueGuessGameAvg cfg genMat A) true ≤
      ((uniform (DistinctTripleDivs T.Div)).bind fun t =>
        unlinkRomSeededDecoupledGuessGame cfg genMat (A.fixDivs t)) true + B := by
    have hsingle (t : DistinctTripleDivs T.Div) :
        (draftThreeKeyTrueGuessGameFixed t cfg genMat A) true ≤
          (unlinkRomSeededDecoupledGuessGame cfg genMat (A.fixDivs t)) true + B := by
      have hrew_dec :
          unlinkRomSeededDecoupledGuessGame cfg genMat (A.fixDivs t) =
          cfg.secretDist.bind fun s0 =>
            cfg.secretDist.bind fun s1 =>
              (uniform Bool).bind fun b =>
                (uniform (Fin 1 → T.Seed)).bind fun rho0 =>
                  (uniform (Fin 1 → T.Seed)).bind fun rho1 =>
                    (uniform T.Seed).bind fun rhoStar =>
                      ((A.run (draftThreeKeyView t
                        (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b))).runRandom []).map
                        fun y => decide (y.1 = b) := by
        unfold unlinkRomSeededDecoupledGuessGame mlwrRealDist
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, MLWRConfig.ofSeeded,
          DraftThreeKeyRomAdversary.fixDivs]
        refine congrArg (cfg.secretDist.bind ·) (funext fun s0 => ?_)
        rw [PMF.bind_comm]
        refine congrArg (cfg.secretDist.bind ·) (funext fun s1 => ?_)
        conv_lhs => arg 2; ext r0; rw [PMF.bind_comm]
        rw [PMF.bind_comm]
        refine congrArg ((uniform Bool).bind ·) (funext fun b => ?_)
        have hfactor (g : (Fin 1 → T.Seed) → (Fin 1 → T.Seed) → T.Seed → PMF Bool) :
            ((uniform (Fin 2 → T.Seed)).bind fun r0 =>
              (uniform (Fin 2 → T.Seed)).bind fun r1 =>
                g (Fin.init r0) (Fin.init r1) (if b then r1 (Fin.last 1) else r0 (Fin.last 1))) =
            (uniform (Fin 1 → T.Seed)).bind fun rho0 =>
              (uniform (Fin 1 → T.Seed)).bind fun rho1 =>
                (uniform T.Seed).bind fun rhoStar => g rho0 rho1 rhoStar := by
          cases b
          · have h0 := congrArg (·.bind fun p0 : (Fin 1 → T.Seed) × T.Seed =>
                (uniform (Fin 2 → T.Seed)).bind fun r1 => g p0.1 (Fin.init r1) p0.2)
              (uniform_fin_succ_split (M := 1) (α := T.Seed))
            simp only [PMF.bind_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte,
              PMF.bind_bind] at h0 ⊢
            rw [h0]
            refine congrArg ((uniform (Fin 1 → T.Seed)).bind ·) (funext fun rho0 => ?_)
            rw [PMF.bind_comm]
            have h1 := congrArg (·.bind fun rho1 =>
                (uniform T.Seed).bind fun rhoStar => g rho0 rho1 rhoStar)
              (uniform_fin_init (M := 1) (α := T.Seed))
            simpa only [PMF.bind_map, Function.comp_def] using h1
          · have h0 := congrArg (·.bind fun rho0 =>
                (uniform (Fin 2 → T.Seed)).bind fun r1 =>
                  g rho0 (Fin.init r1) (r1 (Fin.last 1)))
              (uniform_fin_init (M := 1) (α := T.Seed))
            simp only [PMF.bind_map, Function.comp_def, ↓reduceIte] at h0 ⊢
            rw [h0]
            refine congrArg ((uniform (Fin 1 → T.Seed)).bind ·) (funext fun rho0 => ?_)
            have h1 := congrArg (·.bind fun p1 : (Fin 1 → T.Seed) × T.Seed => g rho0 p1.1 p1.2)
              (uniform_fin_succ_split (M := 1) (α := T.Seed))
            simpa only [PMF.bind_map, Function.comp_def, PMF.bind_bind] using h1
        refine (hfactor fun rho0 rho1 rhoStar =>
          ((A.run (draftThreeKeyView t
            (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b))).runRandom []).map
            fun y => decide (y.1 = b)).symm ▸ ?_
        congr 1; funext r0; congr 1; funext r1; cases b <;> rfl
      unfold draftThreeKeyTrueGuessGameFixed unlinkRomSeededTrueGuessGame
      rw [hrew_dec]
      simp_rw [PMF.bind_apply]
      calc ∑' s0, cfg.secretDist s0 * ∑' s1, cfg.secretDist s1 * ∑' b, (uniform Bool) b * _
          ≤ ∑' s0, cfg.secretDist s0 * ∑' s1, cfg.secretDist s1 * ∑' b, (uniform Bool) b *
              (((uniform (Fin 1 → T.Seed)).bind fun rho0 =>
                (uniform (Fin 1 → T.Seed)).bind fun rho1 =>
                  (uniform T.Seed).bind fun rhoStar =>
                    ((A.run (draftThreeKeyView t
                      (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b))).runRandom []).map
                      fun y => decide (y.1 = b)) true + B) :=
            ENNReal.tsum_le_tsum fun s0 => mul_le_mul_right
              (ENNReal.tsum_le_tsum fun s1 => mul_le_mul_right
                (ENNReal.tsum_le_tsum fun b => mul_le_mul_right
                  (unlink_seeded_true_decouple_prob_le t.toUnlinkabilityDiversifiers
                    cfg genMat (A.fixDivs t) s0 s1 b) _) _) _
        _ = _ := by simp_rw [PMF.bind_apply, pmf_bind_true_add_const]
    simp_rw [PMF.bind_apply]
    exact (ENNReal.tsum_le_tsum fun t => mul_le_mul_right (hsingle t) _).trans_eq
      (pmf_bind_true_add_const _ _ _)
  have hEq : ((uniform (DistinctTripleDivs T.Div)).bind fun t =>
      unlinkRomSeededDecoupledGuessGame cfg genMat (A.fixDivs t)) =
      unlinkGuessGame (cfg.ofSeeded genMat) 1 A.toAvgPlain := by
    unfold unlinkRomSeededDecoupledGuessGame unlinkGuessGame
    rw [PMF.bind_comm]
    refine congrArg ((mlwrRealDist (cfg.ofSeeded genMat) 2).bind ·) (funext fun inst0 => ?_)
    rw [PMF.bind_comm]
    refine congrArg ((mlwrRealDist (cfg.ofSeeded genMat) 2).bind ·) (funext fun inst1 => ?_)
    rw [PMF.bind_comm]
    refine congrArg ((uniform Bool).bind ·) (funext fun b => ?_)
    simp [DraftThreeKeyRomAdversary.toAvgPlain, DraftThreeKeyRomAdversary.fixDivs,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hbase : (unlinkGuessGame (cfg.ofSeeded genMat) 1 A.toAvgPlain) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage (cfg.ofSeeded genMat) 2 (unlinkDist0 (cfg.ofSeeded genMat) 1 A.toAvgPlain) +
      mlwrAdvantage (cfg.ofSeeded genMat) 2 (unlinkDist1 T.Seed Sample 1 A.toAvgPlain) :=
    diversified_pk_unlinkability_prob_le (cfg.ofSeeded genMat) 1 A.toAvgPlain
  exact hdec.trans (by rw [hEq]; exact add_le_add_left hbase _)

/-- **Draft 3-key classical-ROM unlinkability (uniform distinct labels, distinct wallets).**
Combines `draft_three_key_unlinkability_indep_prob_le` with `distinct_wallets_prob_le_of_indep`,
charging `collProb cfg.secretDist` to condition on `s0 ≠ s1`. -/
theorem draft_three_key_unlinkability_distinct_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [DecidableEq Secret] [Fintype T.Div] [DecidableEq T.Div]
    [Nonempty (DistinctTripleDivs T.Div)] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (hne : ∃ s0 s1, s0 ∈ cfg.secretDist.support ∧ s1 ∈ cfg.secretDist.support ∧ s0 ≠ s1)
    (A : DraftThreeKeyRomAdversary T Sample) :
    (draftThreeKeyTrueGuessGameDistinct cfg genMat hne A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      collProb cfg.secretDist +
      mlwrAdvantage (cfg.ofSeeded genMat) 2
        (unlinkDist0 (cfg.ofSeeded genMat) 1 A.toAvgPlain) +
      mlwrAdvantage (cfg.ofSeeded genMat) 2
        (unlinkDist1 T.Seed Sample 1 A.toAvgPlain) +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
  let g (s0 s1 : Secret) : PMF Bool :=
    (uniform (DistinctTripleDivs T.Div)).bind fun t => draftThreeKeyPairGame t cfg genMat A s0 s1
  have hbridge : (distinctPairGame cfg.secretDist hne g) true ≤
      (indepPairGame cfg.secretDist g) true + collProb cfg.secretDist :=
    le_add_pmfDist_symm (indepPairGame cfg.secretDist g) (distinctPairGame cfg.secretDist hne g)
      |>.trans (add_le_add_right (distinct_wallets_prob_le_of_indep cfg.secretDist hne g) _)
  rw [← draftThreeKeyTrueGuessGameAvg_eq_indepPairGame cfg genMat A] at hbridge
  refine hbridge.trans ?_
  calc (draftThreeKeyTrueGuessGameAvg cfg genMat A) true + collProb cfg.secretDist
      ≤ ((2 : ℝ≥0∞)⁻¹ +
          mlwrAdvantage (cfg.ofSeeded genMat) 2
            (unlinkDist0 (cfg.ofSeeded genMat) 1 A.toAvgPlain) +
          mlwrAdvantage (cfg.ofSeeded genMat) 2
            (unlinkDist1 T.Seed Sample 1 A.toAvgPlain) +
          (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed) +
        collProb cfg.secretDist :=
          add_le_add_left (draft_three_key_unlinkability_indep_prob_le cfg genMat A) _
    _ = _ := by ac_rfl

/-- **Multiplicative conditional bound for uniform distinct wallet secrets.** When
`cfg.secretDist = uniform Secret` with `2 ≤ |Secret|`, divides the independent-wallet bound by
`1 - |Secret|⁻¹` instead of adding `|Secret|⁻¹`. -/
theorem draft_three_key_unlinkability_distinct_uniform_cond_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Secret] [DecidableEq Secret] [Nonempty Secret]
    [Fintype T.Div] [DecidableEq T.Div] [Nonempty (DistinctTripleDivs T.Div)]
    [Fintype Sample] [Nonempty Sample]
    (hcard : 2 ≤ Fintype.card Secret)
    (cfg : MLWRConfig Secret Matrix Sample) (hsec : cfg.secretDist = uniform Secret)
    (genMat : T.Seed → Matrix)
    (A : DraftThreeKeyRomAdversary T Sample) :
    (draftThreeKeyTrueGuessGameDistinct cfg genMat
        (hsec.symm ▸ exists_ne_uniform_support hcard) A) true ≤
      ((2 : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (cfg.ofSeeded genMat) 2
          (unlinkDist0 (cfg.ofSeeded genMat) 1 A.toAvgPlain) +
        mlwrAdvantage (cfg.ofSeeded genMat) 2
          (unlinkDist1 T.Seed Sample 1 A.toAvgPlain) +
        (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed) /
      (1 - (Fintype.card Secret : ℝ≥0∞)⁻¹) := by
  have hne : ∃ s0 s1, s0 ∈ cfg.secretDist.support ∧ s1 ∈ cfg.secretDist.support ∧ s0 ≠ s1 :=
    hsec.symm ▸ exists_ne_uniform_support hcard
  calc (draftThreeKeyTrueGuessGameDistinct cfg genMat hne A) true
      ≤ (draftThreeKeyTrueGuessGameAvg cfg genMat A) true / (1 - collProb cfg.secretDist) := by
        rw [draftThreeKeyTrueGuessGameAvg_eq_indepPairGame]
        exact distinct_wallets_cond_prob_le cfg.secretDist hne _
    _ = (draftThreeKeyTrueGuessGameAvg cfg genMat A) true /
          (1 - (Fintype.card Secret : ℝ≥0∞)⁻¹) := by rw [hsec, collProb_uniform]
    _ ≤ _ := ENNReal.div_le_div_right (draft_three_key_unlinkability_indep_prob_le cfg genMat A) _

/-! ## Draft 3-key interactive 7-oracle QROM unlinkability wrapper -/

/-- Environment for the draft 3-key wire-PK `(ρ, b)` interactive 7-oracle QROM game (diversifier
labels are supplied separately via `toEnv t`). Inherits the `InteractiveQROM` fixed `baseTables`
model: non-`H_div` tables and unprogrammed `H_div` rows do not change across games. -/
structure DraftThreeKeyQEnv (T : XiphosTypes) (Secret Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (m : ℕ) where
  /-- Base MLWR configuration for diversified keys. -/
  cfg : MLWRConfig Secret Matrix Sample
  /-- Matrix expansion map `genMat : T.Seed → Matrix`. -/
  genMat : T.Seed → Matrix
  /-- Equivalence decoding `H_div` bit-vector outputs to `T.Seed`. -/
  toSeedEquiv : BitVec m ≃ T.Seed
  /-- Fixed base multi-oracle tables (non-`H_div` tables and unprogrammed `H_div` rows). -/
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

/-- Specialize `DraftThreeKeyQEnv` to a fixed distinct diversifier triple `t`. -/
def DraftThreeKeyQEnv.toEnv {T : XiphosTypes} {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {m : ℕ}
    (E : DraftThreeKeyQEnv T Secret Matrix Sample m) (t : DistinctTripleDivs T.Div) :
    InteractiveSeededUnlinkEnv T Secret Matrix Sample 1 m where
  cfg := E.cfg
  divs := t.toUnlinkabilityDiversifiers
  genMat := E.genMat
  toSeedEquiv := E.toSeedEquiv
  baseTables := E.baseTables

/-- Interactive 7-oracle quantum unlinkability adversary (`qD = 0`) receiving the draft's labelled
3-key view `DraftThreeKeyView T.Div T.Seed Sample`. Its oracle schedule `sched` is fixed before
the diversifier triple and public-key view. -/
structure DraftThreeKeyQAdv (T : XiphosTypes) (Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (m : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Oracle query schedule fixed before the diversifier triple and public keys. -/
  sched : Fin 1 → List XiphosOracleId
  /-- Initial quantum state conditioned on the labelled 3-key view. -/
  initStateOf : DraftThreeKeyView T.Div T.Seed Sample →
    QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ view, ‖initStateOf view‖ = 1
  /-- Block transition unitaries conditioned on the labelled view and transcript. -/
  blockUnitariesOf : DraftThreeKeyView T.Div T.Seed Sample → (r : Fin 1) →
    Transcript Unit Unit r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ view r τ k, IsUnitary (blockUnitariesOf view r τ k)
  /-- Final output projector conditioned on the labelled view and transcript. -/
  outProjOf : DraftThreeKeyView T.Div T.Seed Sample → Transcript Unit Unit 0 →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ view τ, IsProj (outProjOf view τ)

/-- Specialize a `DraftThreeKeyQAdv` to a fixed distinct diversifier triple `t`. -/
def DraftThreeKeyQAdv.fixDivs {T : XiphosTypes} {Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : DraftThreeKeyQAdv T Sample m W) (t : DistinctTripleDivs T.Div) :
    InteractiveSeededUnlinkQAdv T Sample 1 m W where
  sched := A.sched
  initStateOf view := A.initStateOf (draftThreeKeyView t view)
  initStateOf_norm view := A.initStateOf_norm (draftThreeKeyView t view)
  blockUnitariesOf view := A.blockUnitariesOf (draftThreeKeyView t view)
  blockUnitariesOf_unitary view := A.blockUnitariesOf_unitary (draftThreeKeyView t view)
  outProjOf view := A.outProjOf (draftThreeKeyView t view)
  outProjOf_isProj view := A.outProjOf_isProj (draftThreeKeyView t view)

section DraftQromAssembly

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [DecidableEq T.Div]
  [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype Secret]
  {m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : DraftThreeKeyQEnv T Secret Matrix Sample m)
  (A : DraftThreeKeyQAdv T Sample m W)

/-- Seeded MLWR unlinkability adversary extracted from `DraftThreeKeyQAdv` by sampling the
distinct diversifier triple uniformly before invoking `A` against `E.baseTables`. -/
noncomputable def draftThreeKeyQromAvgMlwrAdv [Nonempty (DistinctTripleDivs T.Div)] :
    UnlinkabilityAdversary T.Seed Sample 1 where
  run view := (uniform (DistinctTripleDivs T.Div)).bind fun t =>
    (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t)).run view

/-- Conditional inner QROM guessing probability (`ms0 = ms1` scored as `0`) for fixed distinct
triple `t` and fixed wallet secrets `(s0, s1)`. -/
noncomputable def draftThreeKeyQromInnerProb (t : DistinctTripleDivs T.Div) (s0 s1 : Secret) : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
    ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
      ∑ b : Bool, (uniform Bool b).toReal *
        (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
          if ms0 = ms1 then (0 : ℝ)
          else (A.fixDivs t).guessCorrectProb
            (mergeTables .H_div (dropOracle E.baseTables .H_div)
              ((E.toEnv t).oracle01 ms1 ms0 rho1 rho0))
            ((E.toEnv t).viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
          (Fintype.card T.Seed : ℝ)

/-- Helper: convex combination under a finite `PMF` stays inside `[0, 1]`. -/
private theorem pmf_sum_mem_Icc {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ ∑ a : α, (μ a).toReal * f a ∧ ∑ a : α, (μ a).toReal * f a ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf a).1, ?_⟩
  calc ∑ a : α, (μ a).toReal * f a
      ≤ ∑ a : α, (μ a).toReal * 1 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a).2 ENNReal.toReal_nonneg
    _ = 1 := by simp only [mul_one]; exact pmf_sum_toReal_eq_one μ

omit [Fintype Secret] in
/-- `draftThreeKeyQromInnerProb` lies in `[0, 1]`. -/
theorem draftThreeKeyQromInnerProb_mem_Icc (t : DistinctTripleDivs T.Div) (s0 s1 : Secret) :
    0 ≤ draftThreeKeyQromInnerProb E A t s0 s1 ∧ draftThreeKeyQromInnerProb E A t s0 s1 ≤ 1 := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  have hpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg_mem (rho0 rho1 : T.Div → T.Seed) (b : Bool) :
      0 ≤ (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
        if ms0 = ms1 then (0 : ℝ)
        else (A.fixDivs t).guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div)
            ((E.toEnv t).oracle01 ms1 ms0 rho1 rho0))
          ((E.toEnv t).viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ) ∧
      (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
        if ms0 = ms1 then (0 : ℝ)
        else (A.fixDivs t).guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div)
            ((E.toEnv t).oracle01 ms1 ms0 rho1 rho0))
          ((E.toEnv t).viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ) ≤ 1 := by
    have hms (ms1 : T.Seed) :
        0 ≤ (∑ ms0 : T.Seed,
          if ms0 = ms1 then (0 : ℝ)
          else (A.fixDivs t).guessCorrectProb
            (mergeTables .H_div (dropOracle E.baseTables .H_div)
              ((E.toEnv t).oracle01 ms1 ms0 rho1 rho0))
            ((E.toEnv t).viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ) ∧
        (∑ ms0 : T.Seed,
          if ms0 = ms1 then (0 : ℝ)
          else (A.fixDivs t).guessCorrectProb
            (mergeTables .H_div (dropOracle E.baseTables .H_div)
              ((E.toEnv t).oracle01 ms1 ms0 rho1 rho0))
            ((E.toEnv t).viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ) ≤ 1 := by
      constructor
      · refine div_nonneg (Finset.sum_nonneg fun ms0 _ => ?_) hpos.le
        split_ifs
        · exact le_refl 0
        · exact ((A.fixDivs t).guessCorrectProb_mem_Icc _ _ _).1
      · rw [div_le_one hpos]
        calc ∑ ms0 : T.Seed, _ ≤ ∑ _ms0 : T.Seed, (1 : ℝ) := Finset.sum_le_sum fun ms0 _ => by
              split_ifs
              · norm_num
              · exact ((A.fixDivs t).guessCorrectProb_mem_Icc _ _ _).2
          _ = (Fintype.card T.Seed : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun ms1 _ => (hms ms1).1) hpos.le
    · rw [div_le_one hpos]
      calc ∑ ms1 : T.Seed, _ ≤ ∑ _ms1 : T.Seed, (1 : ℝ) :=
            Finset.sum_le_sum fun ms1 _ => (hms ms1).2
        _ = (Fintype.card T.Seed : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  unfold draftThreeKeyQromInnerProb
  simp_rw [mul_div_assoc]
  exact pmf_sum_mem_Icc (uniform (T.Div → T.Seed)) _ fun rho0 =>
    pmf_sum_mem_Icc (uniform (T.Div → T.Seed)) _ fun rho1 =>
      pmf_sum_mem_Icc (uniform Bool) _ fun b => havg_mem rho0 rho1 b

/-- Draft 3-key QROM guessing probability (`ms0 = ms1` scored as `0`) averaged uniformly over
all pairwise-distinct diversifier triples, with independent wallet secrets. -/
noncomputable def draftThreeKeyQromProbNoCollAvg [Nonempty (DistinctTripleDivs T.Div)] : ℝ :=
  ∑ t : DistinctTripleDivs T.Div,
    (uniform (DistinctTripleDivs T.Div) t).toReal *
      (E.toEnv t).probQromGuessNoColl (A.fixDivs t)

/-- Draft 3-key QROM guessing probability (`ms0 = ms1` scored as `0`) averaged uniformly over
all pairwise-distinct diversifier triples, conditioned on distinct wallet secrets `s0 ≠ s1`. -/
noncomputable def draftThreeKeyQromProbNoCollDistinct [DecidableEq Secret]
    [Nonempty (DistinctTripleDivs T.Div)]
    (hne : ∃ s0 s1, s0 ∈ E.cfg.secretDist.support ∧ s1 ∈ E.cfg.secretDist.support ∧ s0 ≠ s1) : ℝ :=
  ∑ p : Secret × Secret,
    (distinctPairDist E.cfg.secretDist hne p).toReal *
      ∑ t : DistinctTripleDivs T.Div,
        (uniform (DistinctTripleDivs T.Div) t).toReal *
          draftThreeKeyQromInnerProb E A t p.1 p.2

/-- **Fixed-triple draft 3-key QROM unlinkability (`probQromGuessNoColl`).** Wraps
`xiphos_interactive_qrom_seeded_unlinkability_prob_le` on a pairwise-distinct triple `t`.
Inherits `InteractiveQROM` limits: equal master seeds `ms0 = ms1` are scored as `0`, non-`H_div`
tables and unprogrammed `H_div` rows are fixed to `E.baseTables`, and `A.sched` is fixed before
the label triple and public-key view. -/
theorem draft_three_key_qrom_unlinkability_fixed_prob_le (t : DistinctTripleDivs T.Div) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    (E.toEnv t).probQromGuessNoColl (A.fixDivs t) ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) 1
            (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t)))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist1 T.Seed Sample 1
            (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t)))).toReal :=
  xiphos_interactive_qrom_seeded_unlinkability_prob_le (E.toEnv t) (A.fixDivs t)

/-- **Fixed-triple draft 3-key QROM unlinkability (`probQromGuessRaw`, no `ms0 = ms1` cutoff).**
Wraps `xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le` on a pairwise-distinct triple `t`.
Wallet `0` takes priority on `ms0 = ms1`, non-`H_div` tables and unprogrammed `H_div` rows are
fixed to `E.baseTables`, and `A.sched` is fixed before the label triple and view. -/
theorem draft_three_key_qrom_unlinkability_fixed_raw_prob_le (t : DistinctTripleDivs T.Div) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    (E.toEnv t).probQromGuessRaw (A.fixDivs t) ≤
      (1 / 2 : ℝ) +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) 1
            (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t)))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist1 T.Seed Sample 1
            (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t)))).toReal :=
  xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le (E.toEnv t) (A.fixDivs t)

/-- **Draft 3-key QROM unlinkability (uniform distinct labels, independent wallets).** Averages
`probQromGuessNoColl` over all pairwise-distinct `(d0, d1, d2)` triples with a single averaged
MLWR adversary `draftThreeKeyQromAvgMlwrAdv E A`. Inherits `InteractiveQROM` limits: equal master
seeds `ms0 = ms1` are scored as `0`, non-`H_div` tables and unprogrammed `H_div` rows are fixed to
`E.baseTables`, and `A.sched` is fixed before the label triple and view. -/
theorem draft_three_key_qrom_unlinkability_indep_prob_le
    [Nonempty (DistinctTripleDivs T.Div)] :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    draftThreeKeyQromProbNoCollAvg E A ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) 1 (draftThreeKeyQromAvgMlwrAdv E A))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist1 T.Seed Sample 1 (draftThreeKeyQromAvgMlwrAdv E A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  let err : ℝ := (Fintype.card T.Seed : ℝ)⁻¹ +
    4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ)
  have hsingle (t : DistinctTripleDivs T.Div) :
      (E.toEnv t).probQromGuessNoColl (A.fixDivs t) ≤
        (E.toEnv t).probDecoupledGuess (A.fixDivs t) + err := by
    have hc := le_abs_self
      ((E.toEnv t).probQromGuessNoColl (A.fixDivs t) - (E.toEnv t).probQromGuessRaw (A.fixDivs t))
    have hcoll :
        |(E.toEnv t).probQromGuessNoColl (A.fixDivs t) -
          (E.toEnv t).probQromGuessRaw (A.fixDivs t)| ≤ (Fintype.card T.Seed : ℝ)⁻¹ :=
      unlink_seeded_coll_step_le (E.toEnv t) (A.fixDivs t) (by norm_num)
    have h0 := le_abs_self
      ((E.toEnv t).probQromGuessRaw (A.fixDivs t) - (E.toEnv t).probMidGuess (A.fixDivs t))
    have h1 := le_abs_self
      ((E.toEnv t).probMidGuess (A.fixDivs t) - (E.toEnv t).probDecoupledGuess (A.fixDivs t))
    have hs0 := unlink_seeded_step0_le (E.toEnv t) (A.fixDivs t)
    have hs1 := unlink_seeded_step1_le (E.toEnv t) (A.fixDivs t)
    have hsum :
        2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) =
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by ring
    have hsched : (A.fixDivs t).sched = A.sched := rfl
    rw [hsched] at hs0 hs1
    dsimp only [err]
    linarith
  have hdec_avg :
      ∑ t : DistinctTripleDivs T.Div,
        (uniform (DistinctTripleDivs T.Div) t).toReal *
          (E.toEnv t).probDecoupledGuess (A.fixDivs t) =
      ((unlinkGuessGame (E.cfg.ofSeeded E.genMat) 1
        (draftThreeKeyQromAvgMlwrAdv E A)) true).toReal := by
    have hgame :
        (uniform (DistinctTripleDivs T.Div)).bind (fun t =>
          unlinkGuessGame (E.cfg.ofSeeded E.genMat) 1
            (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t))) =
        unlinkGuessGame (E.cfg.ofSeeded E.genMat) 1 (draftThreeKeyQromAvgMlwrAdv E A) := by
      unfold unlinkGuessGame
      rw [PMF.bind_comm]
      refine congrArg ((mlwrRealDist (E.cfg.ofSeeded E.genMat) 2).bind ·) (funext fun inst0 => ?_)
      rw [PMF.bind_comm]
      refine congrArg ((mlwrRealDist (E.cfg.ofSeeded E.genMat) 2).bind ·) (funext fun inst1 => ?_)
      rw [PMF.bind_comm]
      refine congrArg ((uniform Bool).bind ·) (funext fun b => ?_)
      simp [draftThreeKeyQromAvgMlwrAdv, PMF.map_bind]
    have hbind :
        (((uniform (DistinctTripleDivs T.Div)).bind fun t =>
          unlinkGuessGame (E.cfg.ofSeeded E.genMat) 1
            (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t))) true).toReal =
        ∑ t : DistinctTripleDivs T.Div,
          (uniform (DistinctTripleDivs T.Div) t).toReal *
            ((unlinkGuessGame (E.cfg.ofSeeded E.genMat) 1
              (unlinkSeededMlwrAdv (E.toEnv t) (A.fixDivs t))) true).toReal := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun t _ =>
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ t))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
    rw [← hgame, hbind]
    exact Finset.sum_congr rfl fun t _ =>
      congrArg _ (probDecoupledGuessSeeded_eq_mlwr_game (E.toEnv t) (A.fixDivs t))
  have havg : draftThreeKeyQromProbNoCollAvg E A ≤
      (∑ t : DistinctTripleDivs T.Div,
        (uniform (DistinctTripleDivs T.Div) t).toReal *
          (E.toEnv t).probDecoupledGuess (A.fixDivs t)) + err := by
    calc draftThreeKeyQromProbNoCollAvg E A
        ≤ ∑ t : DistinctTripleDivs T.Div,
            (uniform (DistinctTripleDivs T.Div) t).toReal *
              ((E.toEnv t).probDecoupledGuess (A.fixDivs t) + err) :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (hsingle t) ENNReal.toReal_nonneg
      _ = (∑ t : DistinctTripleDivs T.Div,
            (uniform (DistinctTripleDivs T.Div) t).toReal *
              (E.toEnv t).probDecoupledGuess (A.fixDivs t)) +
          (∑ t : DistinctTripleDivs T.Div,
            (uniform (DistinctTripleDivs T.Div) t).toReal) * err := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = _ := by rw [pmf_sum_toReal_eq_one, one_mul]
  have hmlwr := unlinkGuessGame_toReal_le (E.cfg.ofSeeded E.genMat) 1
    (draftThreeKeyQromAvgMlwrAdv E A)
  rw [hdec_avg] at havg
  dsimp only [err] at havg
  linarith

/-- **Draft 3-key QROM unlinkability (uniform distinct labels, distinct wallets).** Combines
`draft_three_key_qrom_unlinkability_indep_prob_le` with `distinct_wallets_prob_le_of_indep`,
adding `(collProb E.cfg.secretDist).toReal` to condition on `s0 ≠ s1`. Inherits the same
`InteractiveQROM` caveats (`ms0 = ms1` scored as `0`, fixed `baseTables`, fixed `sched`). -/
theorem draft_three_key_qrom_unlinkability_distinct_prob_le
    [DecidableEq Secret] [Nonempty (DistinctTripleDivs T.Div)]
    (hne : ∃ s0 s1, s0 ∈ E.cfg.secretDist.support ∧ s1 ∈ E.cfg.secretDist.support ∧ s0 ≠ s1) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    draftThreeKeyQromProbNoCollDistinct E A hne ≤
      (1 / 2 : ℝ) +
        (collProb E.cfg.secretDist).toReal +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) 1 (draftThreeKeyQromAvgMlwrAdv E A))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) 2
          (unlinkDist1 T.Seed Sample 1 (draftThreeKeyQromAvgMlwrAdv E A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  let f (s0 s1 : Secret) : ℝ :=
    ∑ t : DistinctTripleDivs T.Div,
      (uniform (DistinctTripleDivs T.Div) t).toReal *
        draftThreeKeyQromInnerProb E A t s0 s1
  have hf (s0 s1 : Secret) : 0 ≤ f s0 s1 ∧ f s0 s1 ≤ 1 :=
    pmf_sum_mem_Icc (uniform (DistinctTripleDivs T.Div)) _ fun t =>
      draftThreeKeyQromInnerProb_mem_Icc E A t s0 s1
  let game (s0 s1 : Secret) : PMF Bool := bernoulliPMF (f s0 s1) (hf s0 s1).1 (hf s0 s1).2
  have hdist_eq :
      ((distinctPairGame E.cfg.secretDist hne game) true).toReal =
      draftThreeKeyQromProbNoCollDistinct E A hne := by
    exact pmfBind_bernoulli_true_toReal (distinctPairDist E.cfg.secretDist hne)
      (fun p => f p.1 p.2) (fun p => hf p.1 p.2)
  have hindep_eq :
      ((indepPairGame E.cfg.secretDist game) true).toReal =
      draftThreeKeyQromProbNoCollAvg E A := by
    have h1 : ((indepPairGame E.cfg.secretDist game) true).toReal =
        ∑ s0 : Secret, (E.cfg.secretDist s0).toReal *
          ∑ s1 : Secret, (E.cfg.secretDist s1).toReal * f s0 s1 := by
      unfold indepPairGame
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun s0 _ =>
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ s0))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact Finset.sum_congr rfl fun s0 _ => by
        rw [ENNReal.toReal_mul, pmfBind_bernoulli_true_toReal E.cfg.secretDist (f s0) (hf s0)]
    rw [h1]
    unfold draftThreeKeyQromProbNoCollAvg InteractiveSeededUnlinkEnv.probQromGuessNoColl
      InteractiveSeededUnlinkEnv.probQromGuessWithBad InteractiveSeededUnlinkEnv.expectParams
    simp_rw [f, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun t _ => ?_
    simp_rw [draftThreeKeyQromInnerProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rho0 _ => Finset.sum_congr rfl fun rho1 _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    simp only [mul_div_assoc]
    dsimp only [DraftThreeKeyQEnv.toEnv]
    ring
  have hbridge_enn :
      (distinctPairGame E.cfg.secretDist hne game) true ≤
      (indepPairGame E.cfg.secretDist game) true + collProb E.cfg.secretDist :=
    (le_add_pmfDist_symm (indepPairGame E.cfg.secretDist game)
      (distinctPairGame E.cfg.secretDist hne game)).trans
      (add_le_add_right (distinct_wallets_prob_le_of_indep E.cfg.secretDist hne game) _)
  have hcoll_net : collProb E.cfg.secretDist ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (collProb_le_one E.cfg.secretDist)
  have hind_net : (indepPairGame E.cfg.secretDist game) true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)
  have hbridge : draftThreeKeyQromProbNoCollDistinct E A hne ≤
      draftThreeKeyQromProbNoCollAvg E A + (collProb E.cfg.secretDist).toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hind_net, hcoll_net⟩) hbridge_enn
    rw [ENNReal.toReal_add hind_net hcoll_net, hdist_eq, hindep_eq] at htr
    exact htr
  linarith [draft_three_key_qrom_unlinkability_indep_prob_le E A]

end DraftQromAssembly

end Xiphos.Security
