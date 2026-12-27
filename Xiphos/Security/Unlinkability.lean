module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Xiphos.Oracle.Random
public import Xiphos.Security.MLWR

@[expose] public section

/-!
# Diversified Public-Key Unlinkability

This module formalizes Diversified Public-Key Unlinkability from `docs/draft-str4d-xiphos.md`
(Terminology: Unlinkability) and generalizes it to an adversary observing up to `M` diversified
public keys from each of two independent secret keys `sk_0` and `sk_1`, plus one challenge
diversified public key `pk*` derived from `sk_b` for a fresh diversifier `d* ∉ {d_0, d_1}`.

## Game and preconditions

* `UnlinkabilityDiversifiers Div M` records the `M` distinct diversifiers for `sk_0`, `M`
  distinct diversifiers for `sk_1`, and the challenge diversifier `d*` distinct from all of
  them. `draftUnlinkabilityDiversifiers` specializes to `M = 1` (the draft's 3-key game).
* **F-01 precondition (`mat_seed` secrecy):** Xiphos derives each diversified matrix seed as
  `ρ_d = H_div(mat_seed || d)` and expands `A_d = GenMat(ρ_d)`. Modeling the public matrices
  `(A_{0,1}, ..., A_{0,M}, A_{1,1}, ..., A_{1,M}, A*)` as independent uniform draws rests on
  `mat_seed_0` and `mat_seed_1` remaining secret and unqueried at `H_div`. Reusing a Xiphos
  secret key as a Kopis secret key leaks `mat_seed` in the Kopis public key (Finding F-01);
  `f01LinkabilityAttack` and `f01_leaked_matSeed_links_keys` formalize this exact break.

## Proof route

1. **Asymmetric-to-symmetric equivalence** (`unlinkRealView_false_eq_asymmetric` and
   `unlinkRealView_true_eq_asymmetric`, *proven*): generating `(M + 1)` samples from `sk_0`
   and `M` from `sk_1` when `b = false` (or `M` and `M + 1` when `b = true`) has the exact
   same distribution as generating `(M + 1)` samples from each secret key and exposing the
   unused `(M + 1)`-th sample only for `sk_b`.
2. **Two one-shot Decision-MLWR hops** (*proven* in `diversified_pk_unlinkability_prob_le`):
   replace all `(M + 1)` public keys of `sk_0` with uniform in one `(M + 1)`-block MLWR hop,
   and all `(M + 1)` public keys of `sk_1` with uniform in one `(M + 1)`-block MLWR hop
   (zero factor-of-`M` hybrid loss).
3. **Information-theoretic independence** (`unlinkIdealView_false_eq_true`, *proven*): in the
   uniform ideal game, the views for `b = false` and `b = true` are equal as `PMF`s, so the
   ideal distinguishing advantage is `0` and the ideal bit-guessing probability is `2⁻¹`.

## Residual assumptions

`diversified_pk_unlinkability_prob_le` reduces unlinkability to two `(M + 1)`-block
Multi-Sample Decision-MLWR instances, conditional on `mat_seed` secrecy and uniform `GenMat`
outputs on fresh matrix seeds.
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle
open scoped ENNReal

/-! ## Diversifier distinctness and unlinkability view -/

/-- Valid diversifier tuple for the `M`-key unlinkability game: `M` distinct diversifiers for
`sk_0`, `M` distinct diversifiers for `sk_1`, and a challenge diversifier `dStar` distinct from
every previously issued diversifier. -/
structure UnlinkabilityDiversifiers (Div : Type*) (M : ℕ) where
  /-- Diversifiers issued under secret key `sk_0`. -/
  d0 : Fin M → Div
  /-- Diversifiers issued under secret key `sk_1`. -/
  d1 : Fin M → Div
  /-- Challenge diversifier issued under `sk_b`. -/
  dStar : Div
  /-- Diversifiers for `sk_0` are pairwise distinct. -/
  d0_injective : Function.Injective d0
  /-- Diversifiers for `sk_1` are pairwise distinct. -/
  d1_injective : Function.Injective d1
  /-- Challenge diversifier is distinct from all diversifiers of `sk_0`. -/
  dStar_ne_d0 : ∀ j : Fin M, dStar ≠ d0 j
  /-- Challenge diversifier is distinct from all diversifiers of `sk_1`. -/
  dStar_ne_d1 : ∀ j : Fin M, dStar ≠ d1 j

/-- Specialize `UnlinkabilityDiversifiers` to the exact 3-key unlinkability definition in
`docs/draft-str4d-xiphos.md` (`M = 1`): one pair `(d0, pk0)` from `sk_0`, one pair `(d1, pk1)`
from `sk_1`, and challenge `(dStar, pkStar)` from `sk_b` with `dStar ∉ {d0, d1}`. -/
def draftUnlinkabilityDiversifiers {Div : Type*} (d0 d1 dStar : Div)
    (h0 : dStar ≠ d0) (h1 : dStar ≠ d1) : UnlinkabilityDiversifiers Div 1 where
  d0 := fun _ => d0
  d1 := fun _ => d1
  dStar := dStar
  d0_injective := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  d1_injective := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  dStar_ne_d0 := fun _ => h0
  dStar_ne_d1 := fun _ => h1

/-- Adversary's view in the `M`-key unlinkability game: `M` diversified public keys from `sk_0`,
`M` diversified public keys from `sk_1`, and one challenge public key `(A*, b*)` from `sk_b`. -/
abbrev UnlinkabilityView (Matrix Sample : Type*) (M : ℕ) :=
  MLWRInstance Matrix Sample M × MLWRInstance Matrix Sample M × (Matrix × Sample)

/-- Assemble the adversary's unlinkability view from two `(M + 1)`-block MLWR instances and
challenge bit `b`: the first `M` blocks of each instance are the published keys, and the last
block of `inst0` (when `b = false`) or `inst1` (when `b = true`) is the challenge key. -/
def unlinkViewFromPair {Matrix Sample : Type*} {M : ℕ}
    (inst0 inst1 : MLWRInstance Matrix Sample (M + 1)) (b : Bool) :
    UnlinkabilityView Matrix Sample M :=
  ((Fin.init inst0.1, Fin.init inst0.2),
   (Fin.init inst1.1, Fin.init inst1.2),
   if b then (inst1.1 (Fin.last M), inst1.2 (Fin.last M))
   else (inst0.1 (Fin.last M), inst0.2 (Fin.last M)))

/-- A (possibly randomized) adversary in the `M`-key unlinkability game outputting a guess bit. -/
structure UnlinkabilityAdversary (Matrix Sample : Type*) (M : ℕ) where
  /-- Outputs a guess for which secret key (`false` for `sk_0`, `true` for `sk_1`) derived the
  challenge public key. -/
  run : UnlinkabilityView Matrix Sample M → PMF Bool

/-! ## Real and ideal unlinkability distributions -/

/-- The real `M`-key unlinkability view distribution for fixed challenge bit `b`, assuming
secret `mat_seed_0, mat_seed_1` yield independent uniform matrices on distinct diversifiers. -/
noncomputable def unlinkRealView {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (b : Bool) : PMF (UnlinkabilityView Matrix Sample M) :=
  (mlwrRealDist cfg (M + 1)).bind fun inst0 =>
    (mlwrRealDist cfg (M + 1)).map fun inst1 =>
      unlinkViewFromPair inst0 inst1 b

/-- When `b = false`, `unlinkRealView` has the exact same distribution as sampling `M + 1` keys
from `sk_0` and only `M` keys from `sk_1` (the literal asymmetric game). -/
theorem unlinkRealView_false_eq_asymmetric {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) :
    unlinkRealView cfg M false =
      ((mlwrRealDist cfg (M + 1)).bind fun inst0 =>
        (mlwrRealDist cfg M).map fun inst1 =>
          ((Fin.init inst0.1, Fin.init inst0.2), inst1,
           (inst0.1 (Fin.last M), inst0.2 (Fin.last M)))) := by
  simp only [unlinkRealView, unlinkViewFromPair, Bool.false_eq_true, ↓reduceIte]
  refine congrArg ((mlwrRealDist cfg (M + 1)).bind ·) (funext fun inst0 => ?_)
  rw [← mlwrRealDist_init cfg M, PMF.map_comp]
  rfl

/-- When `b = true`, `unlinkRealView` has the exact same distribution as sampling only `M` keys
from `sk_0` and `M + 1` keys from `sk_1` (the literal asymmetric game). -/
theorem unlinkRealView_true_eq_asymmetric {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) :
    unlinkRealView cfg M true =
      ((mlwrRealDist cfg M).bind fun inst0 =>
        (mlwrRealDist cfg (M + 1)).map fun inst1 =>
          (inst0, (Fin.init inst1.1, Fin.init inst1.2),
           (inst1.1 (Fin.last M), inst1.2 (Fin.last M)))) := by
  simp only [unlinkRealView, unlinkViewFromPair, ↓reduceIte]
  rw [← mlwrRealDist_init cfg M, PMF.bind_map]
  rfl

/-- The uniform ideal unlinkability view distribution for fixed challenge bit `b`, where all
public keys of both `sk_0` and `sk_1` are independent uniform draws. -/
noncomputable def unlinkIdealView (Matrix Sample : Type*)
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M : ℕ) (b : Bool) :
    PMF (UnlinkabilityView Matrix Sample M) :=
  (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
    (mlwrUniformDist Matrix Sample (M + 1)).map fun inst1 =>
      unlinkViewFromPair inst0 inst1 b

/-- Splitting a uniform `(M + 1)`-block MLWR instance into its first `M` blocks and its final
block yields independent uniform draws. -/
theorem mlwrUniformDist_split_last (Matrix Sample : Type*)
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M : ℕ) :
    (mlwrUniformDist Matrix Sample (M + 1)).map
        (fun inst => ((Fin.init inst.1, Fin.init inst.2),
                      (inst.1 (Fin.last M), inst.2 (Fin.last M)))) =
      ((mlwrUniformDist Matrix Sample M).bind fun pref =>
        (uniform (Matrix × Sample)).map fun last => (pref, last)) := by
  simp only [mlwrUniformDist, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_bind]
  -- Rewrite both `Fin (M + 1) → Matrix` and `Fin (M + 1) → Sample` via `uniform_fin_succ_split`.
  have hM :
      ((uniform (Fin (M + 1) → Matrix)).bind fun A =>
        (uniform (Fin (M + 1) → Sample)).map fun u =>
          ((Fin.init A, Fin.init u), (A (Fin.last M), u (Fin.last M)))) =
      ((uniform (Fin M → Matrix)).bind fun A0 =>
        (uniform Matrix).bind fun aLast =>
          (uniform (Fin M → Sample)).bind fun u0 =>
            (uniform Sample).map fun uLast =>
              ((A0, u0), (aLast, uLast))) := by
    have hsplitA := uniform_fin_succ_split (M := M) (α := Matrix)
    have hsplitU := uniform_fin_succ_split (M := M) (α := Sample)
    have h1 :
        ((uniform (Fin (M + 1) → Matrix)).bind fun A =>
          (uniform (Fin (M + 1) → Sample)).map fun u =>
            ((Fin.init A, Fin.init u), (A (Fin.last M), u (Fin.last M)))) =
        (((uniform (Fin (M + 1) → Matrix)).map fun A => (Fin.init A, A (Fin.last M))).bind
          fun pairA =>
            ((uniform (Fin (M + 1) → Sample)).map fun u => (Fin.init u, u (Fin.last M))).map
              fun pairU => ((pairA.1, pairU.1), (pairA.2, pairU.2))) := by
      simp [PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [h1, hsplitA, hsplitU]
    simp [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hM]
  -- Commute `aLast` past `u0` and combine `(aLast, uLast)` via `uniform_prod_eq`.
  rw [← uniform_prod_eq (α := Matrix) (β := Sample)]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg ((uniform (Fin M → Matrix)).bind ·) (funext fun A0 => ?_)
  exact PMF.bind_comm (uniform Matrix) (uniform (Fin M → Sample)) _

/-- Mapping a constant function over any `PMF` produces `PMF.pure`. -/
theorem pmf_map_const {α β : Type*} (μ : PMF α) (c : β) : μ.map (fun _ => c) = PMF.pure c := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hy : y = c
  · subst hy
    simp only [↓reduceIte]
    exact μ.tsum_coe
  · simp [hy]

/-- In the uniform ideal unlinkability game, both `b = false` and `b = true` produce the exact
same triple of independent uniform components. -/
theorem unlinkIdealView_eq_uniform_triple (Matrix Sample : Type*)
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M : ℕ) (b : Bool) :
    unlinkIdealView Matrix Sample M b =
      ((mlwrUniformDist Matrix Sample M).bind fun p0 =>
        (mlwrUniformDist Matrix Sample M).bind fun p1 =>
          (uniform (Matrix × Sample)).map fun star => (p0, p1, star)) := by
  cases b
  · -- `b = false`: challenge comes from `inst0`'s last block; `inst1`'s last block is dropped.
    have h1 :
        unlinkIdealView Matrix Sample M false =
          ((mlwrUniformDist Matrix Sample (M + 1)).map
              (fun inst => ((Fin.init inst.1, Fin.init inst.2),
                            (inst.1 (Fin.last M), inst.2 (Fin.last M))))).bind fun s0 =>
            ((mlwrUniformDist Matrix Sample (M + 1)).map
              (fun inst => ((Fin.init inst.1, Fin.init inst.2),
                            (inst.1 (Fin.last M), inst.2 (Fin.last M))))).map fun s1 =>
              (s0.1, s1.1, s0.2) := by
      simp [unlinkIdealView, unlinkViewFromPair, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [h1, mlwrUniformDist_split_last]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun p0 => ?_)
    rw [PMF.bind_comm (uniform (Matrix × Sample)) (mlwrUniformDist Matrix Sample M)]
    refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun p1 => ?_)
    refine congrArg ((uniform (Matrix × Sample)).bind ·) (funext fun star => ?_)
    exact pmf_map_const (uniform (Matrix × Sample)) (p0, p1, star)
  · -- `b = true`: challenge comes from `inst1`'s last block; `inst0`'s last block is dropped.
    have h1 :
        unlinkIdealView Matrix Sample M true =
          ((mlwrUniformDist Matrix Sample (M + 1)).map
              (fun inst => ((Fin.init inst.1, Fin.init inst.2),
                            (inst.1 (Fin.last M), inst.2 (Fin.last M))))).bind fun s0 =>
            ((mlwrUniformDist Matrix Sample (M + 1)).map
              (fun inst => ((Fin.init inst.1, Fin.init inst.2),
                            (inst.1 (Fin.last M), inst.2 (Fin.last M))))).map fun s1 =>
              (s0.1, s1.1, s1.2) := by
      simp [unlinkIdealView, unlinkViewFromPair, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [h1, mlwrUniformDist_split_last]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun p0 => ?_)
    have hdrop :
        ((uniform (Matrix × Sample)).bind fun _ =>
          (mlwrUniformDist Matrix Sample M).bind fun p1 =>
            (uniform (Matrix × Sample)).map fun star => (p0, p1, star)) =
        ((mlwrUniformDist Matrix Sample M).bind fun p1 =>
          (uniform (Matrix × Sample)).map fun star => (p0, p1, star)) := by
      ext v
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform (Matrix × Sample)).tsum_coe, one_mul]
    exact hdrop

/-- **Information-theoretic independence in the uniform ideal game.** Once all public keys are
uniform, the adversary's views for `b = false` and `b = true` are identically distributed. -/
theorem unlinkIdealView_false_eq_true (Matrix Sample : Type*)
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M : ℕ) :
    unlinkIdealView Matrix Sample M false = unlinkIdealView Matrix Sample M true := by
  rw [unlinkIdealView_eq_uniform_triple Matrix Sample M false,
      unlinkIdealView_eq_uniform_triple Matrix Sample M true]

/-- In the uniform ideal game, every adversary has distinguishing advantage exactly `0`. -/
theorem unlinkIdealAdvantage_eq_zero {Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (A : UnlinkabilityAdversary Matrix Sample M) :
    pmfDist ((unlinkIdealView Matrix Sample M false).bind A.run)
      ((unlinkIdealView Matrix Sample M true).bind A.run) = 0 := by
  rw [unlinkIdealView_false_eq_true, pmfDist_self]

/-! ## Bit-guessing unlinkability game and two one-shot MLWR reductions -/

/-- The `M`-key bit-guessing unlinkability game: sample independent `sk_0` and `sk_1` key
tuples, sample a uniform challenge bit `b`, and output `true` iff `A` guesses `b`. -/
noncomputable def unlinkGuessGame {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) : PMF Bool :=
  (mlwrRealDist cfg (M + 1)).bind fun inst0 =>
    (mlwrRealDist cfg (M + 1)).bind fun inst1 =>
      (uniform Bool).bind fun b =>
        (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)

/-- The uniform ideal bit-guessing game where both secret keys' public keys are replaced by
independent uniform values. -/
noncomputable def unlinkIdealGuessGame (Matrix Sample : Type*)
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) : PMF Bool :=
  (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
    (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst1 =>
      (uniform Bool).bind fun b =>
        (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)

/-- Computable fixed-coin reduction core for Hop 1 (`sk_0`): given fixed `inst1`, bit `b`,
and a deterministic unlinkability adversary `adv`, embed the `(M + 1)`-block MLWR challenge
`inst0` as `sk_0`'s keys and return `true` iff `adv` guesses `b`. -/
def unlinkDist0Core {Matrix Sample : Type*} {M : ℕ}
    (inst1 : MLWRInstance Matrix Sample (M + 1)) (b : Bool)
    (adv : UnlinkabilityView Matrix Sample M → Bool)
    (inst0 : MLWRInstance Matrix Sample (M + 1)) : Bool :=
  decide (adv (unlinkViewFromPair inst0 inst1 b) = b)

/-- Computable fixed-coin reduction core for Hop 2 (`sk_1`): given fixed uniform `inst0`,
bit `b`, and a deterministic unlinkability adversary `adv`, embed the `(M + 1)`-block MLWR
challenge `inst1` as `sk_1`'s keys and return `true` iff `adv` guesses `b`. -/
def unlinkDist1Core {Matrix Sample : Type*} {M : ℕ}
    (inst0 : MLWRInstance Matrix Sample (M + 1)) (b : Bool)
    (adv : UnlinkabilityView Matrix Sample M → Bool)
    (inst1 : MLWRInstance Matrix Sample (M + 1)) : Bool :=
  decide (adv (unlinkViewFromPair inst0 inst1 b) = b)

/-- One-shot `(M + 1)`-block Decision-MLWR distinguisher for replacing all public keys of `sk_0`
with uniform simultaneously (Hop 1). -/
noncomputable def unlinkDist0 {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    MLWRDistinguisher Matrix Sample (M + 1) where
  run := fun inst0 =>
    (mlwrRealDist cfg (M + 1)).bind fun inst1 =>
      (uniform Bool).bind fun b =>
        (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)

/-- One-shot `(M + 1)`-block Decision-MLWR distinguisher for replacing all public keys of `sk_1`
with uniform simultaneously after `sk_0` is already uniform (Hop 2). -/
noncomputable def unlinkDist1 (Matrix Sample : Type*)
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    MLWRDistinguisher Matrix Sample (M + 1) where
  run := fun inst1 =>
    (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
      (uniform Bool).bind fun b =>
        (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)

/-- In the uniform ideal bit-guessing game, every adversary guesses `b` with probability
exactly `2⁻¹`. -/
theorem unlinkIdealGuessGame_true_eq_half {Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (A : UnlinkabilityAdversary Matrix Sample M) :
    (unlinkIdealGuessGame Matrix Sample M A) true = (2 : ℝ≥0∞)⁻¹ := by
  have hgame :
      unlinkIdealGuessGame Matrix Sample M A =
        (uniform Bool).bind fun b =>
          ((unlinkIdealView Matrix Sample M false).bind A.run).map fun b' => decide (b' = b) := by
    have h1 :
        unlinkIdealGuessGame Matrix Sample M A =
          (uniform Bool).bind fun b =>
            (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
              (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst1 =>
                (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b) := by
      unfold unlinkIdealGuessGame
      calc ((mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
              (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst1 =>
                (uniform Bool).bind fun b =>
                  (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b))
          = ((mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
              (uniform Bool).bind fun b =>
                (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst1 =>
                  (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)) := by
              refine congrArg ((mlwrUniformDist Matrix Sample (M + 1)).bind ·) (funext fun inst0 => ?_)
              exact PMF.bind_comm (mlwrUniformDist Matrix Sample (M + 1)) (uniform Bool) _
        _ = ((uniform Bool).bind fun b =>
              (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
                (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst1 =>
                  (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)) :=
              PMF.bind_comm (mlwrUniformDist Matrix Sample (M + 1)) (uniform Bool) _
    rw [h1]
    refine congrArg ((uniform Bool).bind ·) (funext fun b => ?_)
    have hview :
        ((mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
          (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst1 =>
            (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)) =
        ((unlinkIdealView Matrix Sample M b).bind A.run).map fun b' => decide (b' = b) := by
      simp [unlinkIdealView, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
    rw [hview]
    cases b
    · rfl
    · rw [unlinkIdealView_false_eq_true]
  rw [hgame]
  set p := (unlinkIdealView Matrix Sample M false).bind A.run
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have htrue : (p.map fun b' => decide (b' = true)) true = p true := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp
  have hfalse : (p.map fun b' => decide (b' = false)) true = p false := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp
  rw [htrue, hfalse, uniform_apply, uniform_apply, Fintype.card_bool, Nat.cast_ofNat,
    ← mul_add]
  have hsum : p true + p false = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at h
  rw [hsum, mul_one]

/-- **Diversified public-key unlinkability via two one-shot Decision-MLWR hops.** Under the
precondition that `mat_seed_0` and `mat_seed_1` remain secret (discharged in the ROM when
Xiphos keys are not reused as Kopis keys; see F-01 below), any adversary seeing `M` diversified
public keys from `sk_0`, `M` from `sk_1`, and one challenge key from `sk_b` guesses `b` with
probability at most `2⁻¹` plus two `(M + 1)`-block Decision-MLWR advantages — one per secret
key, with zero factor-of-`M` hybrid loss.

Stepped through in the body. -/
theorem diversified_pk_unlinkability_prob_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    (unlinkGuessGame cfg M A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) +
      mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A) := by
  -- Hop 1: Replace all `(M + 1)` public keys of `sk_0` with uniform in one MLWR hop.
  have hHop1 :
      (unlinkGuessGame cfg M A) true ≤
        ((mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist0 cfg M A).run) true +
        mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) :=
    mlwr_oneshot_replace_keys_prob_le cfg (M + 1) (unlinkDist0 cfg M A)
  -- Commute the uniform `inst0` draw and the real `inst1` draw to expose Hop 2.
  have hSwap :
      (mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist0 cfg M A).run =
        (mlwrRealDist cfg (M + 1)).bind (unlinkDist1 Matrix Sample M A).run :=
    PMF.bind_comm (mlwrUniformDist Matrix Sample (M + 1)) (mlwrRealDist cfg (M + 1)) _
  -- Hop 2: Replace all `(M + 1)` public keys of `sk_1` with uniform in one MLWR hop.
  have hHop2 :
      ((mlwrRealDist cfg (M + 1)).bind (unlinkDist1 Matrix Sample M A).run) true ≤
        ((mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist1 Matrix Sample M A).run) true +
        mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A) :=
    mlwr_oneshot_replace_keys_prob_le cfg (M + 1) (unlinkDist1 Matrix Sample M A)
  -- Identify the post-Hop-2 game with `unlinkIdealGuessGame` (by commuting the two uniform draws).
  have hIdeal :
      (mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist1 Matrix Sample M A).run =
        unlinkIdealGuessGame Matrix Sample M A :=
    PMF.bind_comm (mlwrUniformDist Matrix Sample (M + 1))
      (mlwrUniformDist Matrix Sample (M + 1)) _
  -- Combine Hop 1, Hop 2, and exact `2⁻¹` ideal probability.
  calc (unlinkGuessGame cfg M A) true
      ≤ ((mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist0 cfg M A).run) true +
          mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) := hHop1
    _ = ((mlwrRealDist cfg (M + 1)).bind (unlinkDist1 Matrix Sample M A).run) true +
          mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) := by rw [hSwap]
    _ ≤ (((mlwrUniformDist Matrix Sample (M + 1)).bind
            (unlinkDist1 Matrix Sample M A).run) true +
          mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A)) +
          mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) := by gcongr
    _ = (unlinkIdealGuessGame Matrix Sample M A) true +
          mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A) +
          mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) := by rw [hIdeal]
    _ = (2 : ℝ≥0∞)⁻¹ +
          mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) +
          mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A) := by
        rw [unlinkIdealGuessGame_true_eq_half]
        ac_rfl

/-- **Draft 3-key unlinkability (`M = 1`).** Specializes `diversified_pk_unlinkability_prob_le`
to the exact 3-key game in `docs/draft-str4d-xiphos.md` (one key from `sk_0`, one from `sk_1`,
and one challenge key from `sk_b`), reducing to two `2`-block Decision-MLWR instances. -/
theorem draft_3key_unlinkability_prob_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample)
    (A : UnlinkabilityAdversary Matrix Sample 1) :
    (unlinkGuessGame cfg 1 A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage cfg 2 (unlinkDist0 cfg 1 A) +
      mlwrAdvantage cfg 2 (unlinkDist1 Matrix Sample 1 A) :=
  diversified_pk_unlinkability_prob_le cfg 1 A

/-! ## Finding F-01: necessity of `mat_seed` secrecy -/

/-- Computable 1-query linkability distinguisher exploiting Finding F-01: if `mat_seed_0` is
leaked (for example via a Kopis public key reusing the Xiphos secret key `sk_0`), recomputing
`ρ_{0, d*} = hDiv matSeed0 dStar` and comparing with the challenge seed `rhoStar` immediately
identifies `sk_0` (`false`) vs `sk_1` (`true`). -/
def f01LinkabilityAttack {Seed Div : Type*} [DecidableEq Seed]
    (hDiv : Seed → Div → Seed) (matSeed0 : Seed) (dStar : Div) (rhoStar : Seed) : Bool :=
  decide (rhoStar ≠ hDiv matSeed0 dStar)

/-- **F-01 counterexample: leaking `mat_seed_0` breaks unlinkability completely.** Whenever
`hDiv matSeed0 dStar ≠ hDiv matSeed1 dStar`, `f01LinkabilityAttack` returns `false` on `sk_0`'s
challenge key and `true` on `sk_1`'s challenge key with probability `1`. -/
theorem f01_leaked_matSeed_links_keys {Seed Div : Type*} [DecidableEq Seed]
    (hDiv : Seed → Div → Seed) (matSeed0 matSeed1 : Seed) (dStar : Div)
    (hne : hDiv matSeed1 dStar ≠ hDiv matSeed0 dStar) :
    f01LinkabilityAttack hDiv matSeed0 dStar (hDiv matSeed0 dStar) = false ∧
    f01LinkabilityAttack hDiv matSeed0 dStar (hDiv matSeed1 dStar) = true := by
  constructor
  · simp [f01LinkabilityAttack]
  · simp [f01LinkabilityAttack, hne]

/-- Probability that an adversary making `q` fixed `H_div` seed guesses hits either of two
independent secret matrix seeds `mat_seed_0, mat_seed_1 ← uniform Seed` is at most
`2 * q / |Seed|`. This quantifies the ROM cost of the `mat_seed` secrecy precondition in
`diversified_pk_unlinkability_prob_le`. -/
theorem unlinkability_matSeed_hit_prob_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    [DecidableEq Seed] (queriedSeeds : List Seed) :
    ((uniform Seed).bind fun ms0 =>
      (uniform Seed).map fun ms1 =>
        decide (ms0 ∈ queriedSeeds ∨ ms1 ∈ queriedSeeds)) true ≤
      2 * (queriedSeeds.length : ℝ≥0∞) / Fintype.card Seed := by
  have hsub :
      ((uniform Seed).bind fun ms0 =>
        (uniform Seed).map fun ms1 =>
          decide (ms0 ∈ queriedSeeds ∨ ms1 ∈ queriedSeeds)) true ≤
      ((uniform Seed).map fun ms0 => decide (ms0 ∈ queriedSeeds)) true +
      ((uniform Seed).map fun ms1 => decide (ms1 ∈ queriedSeeds)) true := by
    rw [PMF.bind_apply]
    have hstep (ms0 : Seed) :
        uniform Seed ms0 *
          ((uniform Seed).map fun ms1 =>
            decide (ms0 ∈ queriedSeeds ∨ ms1 ∈ queriedSeeds)) true ≤
        (if true = decide (ms0 ∈ queriedSeeds) then uniform Seed ms0 else 0) +
        uniform Seed ms0 *
          ((uniform Seed).map fun ms1 => decide (ms1 ∈ queriedSeeds)) true := by
      by_cases h0 : ms0 ∈ queriedSeeds
      · simp only [h0, true_or, decide_true, ↓reduceIte]
        have hle : ((uniform Seed).map fun _ => true) true ≤ 1 := PMF.coe_le_one _ _
        calc uniform Seed ms0 * ((uniform Seed).map fun _ => true) true
            ≤ uniform Seed ms0 * 1 := by gcongr
          _ = uniform Seed ms0 := mul_one _
          _ ≤ uniform Seed ms0 + _ := le_self_add
      · simp only [h0, false_or, decide_false, Bool.true_eq_false, ↓reduceIte, zero_add]
        exact le_rfl
    calc ∑' ms0, uniform Seed ms0 *
            ((uniform Seed).map fun ms1 =>
              decide (ms0 ∈ queriedSeeds ∨ ms1 ∈ queriedSeeds)) true
        ≤ ∑' ms0, ((if true = decide (ms0 ∈ queriedSeeds) then uniform Seed ms0 else 0) +
            uniform Seed ms0 *
              ((uniform Seed).map fun ms1 => decide (ms1 ∈ queriedSeeds)) true) :=
          ENNReal.tsum_le_tsum hstep
      _ = (∑' ms0, if true = decide (ms0 ∈ queriedSeeds) then uniform Seed ms0 else 0) +
            (∑' ms0, uniform Seed ms0) *
              ((uniform Seed).map fun ms1 => decide (ms1 ∈ queriedSeeds)) true := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      _ = ((uniform Seed).map fun ms0 => decide (ms0 ∈ queriedSeeds)) true +
            ((uniform Seed).map fun ms1 => decide (ms1 ∈ queriedSeeds)) true := by
          rw [(uniform Seed).tsum_coe, one_mul, PMF.map_apply]
          congr 1
          refine tsum_congr fun a => ?_
          by_cases ha : a ∈ queriedSeeds <;> simp [ha]
  calc _ ≤ ((uniform Seed).map fun ms0 => decide (ms0 ∈ queriedSeeds)) true +
            ((uniform Seed).map fun ms1 => decide (ms1 ∈ queriedSeeds)) true := hsub
    _ ≤ (queriedSeeds.length : ℝ≥0∞) / Fintype.card Seed +
          (queriedSeeds.length : ℝ≥0∞) / Fintype.card Seed :=
        add_le_add (uniform_mem_list_le queriedSeeds) (uniform_mem_list_le queriedSeeds)
    _ = 2 * (queriedSeeds.length : ℝ≥0∞) / Fintype.card Seed := by
        rw [two_mul, ENNReal.add_div]

end Xiphos.Security
