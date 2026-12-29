module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model
public import Xiphos.Security.Game01
public import Xiphos.Security.MLWR

@[expose] public section

/-!
# Diversified Public-Key Unlinkability

Formalizes `M`-key Diversified Public-Key Unlinkability (and the `M = 1` 3-key draft game):
two secret keys `sk_0, sk_1` publish `M` diversified public keys each, plus one challenge key
`pk*` from `sk_b` for a fresh diversifier `d*`. Conditional on `mat_seed` secrecy (Finding F-01;
broken by `f01_leaked_matSeed_links_keys`), `diversified_pk_unlinkability_prob_le` reduces
unlinkability to two one-shot `(M + 1)`-block Decision-MLWR hops with zero factor-of-`M` loss.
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
`M` diversified public keys from `sk_1`, and one challenge public key `(A*, b*)` from `sk_b`.

**Wire-PK note (CF-06 / CF-10):** When instantiated with `Matrix = T.Seed`, this is the
transmitted wire public-key view `(ρ, b)` (matching `Kopis/Bridge.lean`'s `kopisEncodePk`). When
instantiated with an expanded matrix type `Matrix`, it models the strictly weaker *matrix-only*
view `(genMat ρ, b)` that hides `ρ` (see `const_genMat_hides_seed_from_matrix_view`). Use
`AdaptiveSeededUnlinkabilityAdversary` / `adaptive_seeded_unlinkability_prob_le` for the wire-PK
`(ρ, b)` classical-ROM theorem. -/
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
  have h1 :
      ((uniform (Fin (M + 1) → Matrix)).bind fun A =>
        (uniform (Fin (M + 1) → Sample)).map fun u =>
          ((Fin.init A, Fin.init u), (A (Fin.last M), u (Fin.last M)))) =
      (((uniform (Fin (M + 1) → Matrix)).map fun A => (Fin.init A, A (Fin.last M))).bind
        fun pairA => ((uniform (Fin (M + 1) → Sample)).map fun u => (Fin.init u, u (Fin.last M))).map
          fun pairU => ((pairA.1, pairU.1), (pairA.2, pairU.2))) := by
    simp [PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [h1, uniform_fin_succ_split (M := M) (α := Matrix),
      uniform_fin_succ_split (M := M) (α := Sample), ← uniform_prod_eq (α := Matrix) (β := Sample)]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1; funext A0
  exact PMF.bind_comm (uniform Matrix) (uniform (Fin M → Sample)) _

/-- In the uniform ideal unlinkability game, both challenge bits yield the same triple of
independent uniform components. -/
theorem unlinkIdealView_eq_uniform_triple (Matrix Sample : Type*)
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M : ℕ) (b : Bool) :
    unlinkIdealView Matrix Sample M b =
      ((mlwrUniformDist Matrix Sample M).bind fun p0 =>
        (mlwrUniformDist Matrix Sample M).bind fun p1 =>
          (uniform (Matrix × Sample)).map fun star => (p0, p1, star)) := by
  have hfactor (sel : (MLWRInstance Matrix Sample M × (Matrix × Sample)) →
      (MLWRInstance Matrix Sample M × (Matrix × Sample)) → UnlinkabilityView Matrix Sample M) :
      ((mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
        (mlwrUniformDist Matrix Sample (M + 1)).map fun inst1 =>
          sel ((Fin.init inst0.1, Fin.init inst0.2), (inst0.1 (Fin.last M), inst0.2 (Fin.last M)))
              ((Fin.init inst1.1, Fin.init inst1.2), (inst1.1 (Fin.last M), inst1.2 (Fin.last M)))) =
      ((mlwrUniformDist Matrix Sample M).bind fun p0 =>
        (uniform (Matrix × Sample)).bind fun s0 =>
          (mlwrUniformDist Matrix Sample M).bind fun p1 =>
            (uniform (Matrix × Sample)).map fun s1 => sel (p0, s0) (p1, s1)) := by
    have h1 :
        ((mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
          (mlwrUniformDist Matrix Sample (M + 1)).map fun inst1 =>
            sel ((Fin.init inst0.1, Fin.init inst0.2), (inst0.1 (Fin.last M), inst0.2 (Fin.last M)))
                ((Fin.init inst1.1, Fin.init inst1.2), (inst1.1 (Fin.last M), inst1.2 (Fin.last M)))) =
        ((mlwrUniformDist Matrix Sample (M + 1)).map fun inst =>
          ((Fin.init inst.1, Fin.init inst.2), (inst.1 (Fin.last M), inst.2 (Fin.last M)))).bind
        fun x0 => ((mlwrUniformDist Matrix Sample (M + 1)).map fun inst =>
          ((Fin.init inst.1, Fin.init inst.2), (inst.1 (Fin.last M), inst.2 (Fin.last M)))).map
        fun x1 => sel x0 x1 := by simp [PMF.bind_map, PMF.map_comp, Function.comp_def]
    rw [h1, mlwrUniformDist_split_last]
    simp [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  cases b
  · refine (hfactor fun x0 x1 => (x0.1, x1.1, x0.2)).trans ?_
    congr 1; funext p0
    rw [PMF.bind_comm (uniform (Matrix × Sample)) (mlwrUniformDist Matrix Sample M)]
    congr 1; funext p1; congr 1; funext star
    ext v; rw [PMF.map_apply, Function.comp_apply, PMF.pure_apply]
    by_cases hv : v = (p0, p1, star)
    · subst hv; simp only [↓reduceIte]; exact (uniform (Matrix × Sample)).tsum_coe
    · simp [hv]
  · refine (hfactor fun x0 x1 => (x0.1, x1.1, x1.2)).trans ?_
    congr 1; funext p0; dsimp only; exact PMF.bind_const _ _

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

/-- In the uniform ideal bit-guessing game, every adversary guesses `b` with probability `2⁻¹`. -/
theorem unlinkIdealGuessGame_true_eq_half {Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (A : UnlinkabilityAdversary Matrix Sample M) :
    (unlinkIdealGuessGame Matrix Sample M A) true = (2 : ℝ≥0∞)⁻¹ := by
  have hgame :
      unlinkIdealGuessGame Matrix Sample M A =
        (uniform Bool).bind fun b =>
          ((unlinkIdealView Matrix Sample M false).bind A.run).map fun b' => decide (b' = b) := by
    unfold unlinkIdealGuessGame
    simp_rw [PMF.bind_comm (mlwrUniformDist Matrix Sample (M + 1)) (uniform Bool)]
    congr 1; funext b
    rw [show ((mlwrUniformDist Matrix Sample (M + 1)).bind fun inst0 =>
          (mlwrUniformDist Matrix Sample (M + 1)).bind fun inst1 =>
            (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)) =
        ((unlinkIdealView Matrix Sample M b).bind A.run).map fun b' => decide (b' = b) by
      simp [unlinkIdealView, PMF.bind_bind, PMF.bind_map, PMF.map_bind]]
    cases b <;> [rfl; rw [unlinkIdealView_false_eq_true]]
  rw [hgame]; set p := (unlinkIdealView Matrix Sample M false).bind A.run
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hmap (b : Bool) : (p.map fun b' => decide (b' = b)) true = p b := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; cases b <;> simp
  rw [hmap true, hmap false, uniform_apply, uniform_apply, Fintype.card_bool, Nat.cast_ofNat,
    ← mul_add, show p true + p false = 1 by
      have h := p.tsum_coe; rwa [tsum_fintype, Fintype.sum_bool] at h, mul_one]

/-- **Diversified public-key unlinkability via two one-shot Decision-MLWR hops.** Conditional on
`mat_seed_0` and `mat_seed_1` secrecy (see Finding F-01), any adversary guesses `b` with
probability at most `2⁻¹` plus two `(M + 1)`-block Decision-MLWR advantages (zero factor-of-`M`
loss). -/
theorem diversified_pk_unlinkability_prob_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    (unlinkGuessGame cfg M A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) +
      mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A) := by
  have hHop1 := mlwr_oneshot_replace_keys_prob_le cfg (M + 1) (unlinkDist0 cfg M A)
  have hHop2 := mlwr_oneshot_replace_keys_prob_le cfg (M + 1) (unlinkDist1 Matrix Sample M A)
  refine hHop1.trans ?_
  rw [show (mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist0 cfg M A).run =
      (mlwrRealDist cfg (M + 1)).bind (unlinkDist1 Matrix Sample M A).run from
    PMF.bind_comm _ _ _]
  refine (add_le_add_left hHop2 _).trans_eq ?_
  rw [show (mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist1 Matrix Sample M A).run =
      unlinkIdealGuessGame Matrix Sample M A from PMF.bind_comm _ _ _,
    unlinkIdealGuessGame_true_eq_half]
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
    calc ∑' ms0, uniform Seed ms0 *
            ((uniform Seed).map fun ms1 => decide (ms0 ∈ queriedSeeds ∨ ms1 ∈ queriedSeeds)) true
        ≤ ∑' ms0, ((if true = decide (ms0 ∈ queriedSeeds) then uniform Seed ms0 else 0) +
            uniform Seed ms0 *
              ((uniform Seed).map fun ms1 => decide (ms1 ∈ queriedSeeds)) true) := by
          refine ENNReal.tsum_le_tsum fun ms0 => ?_
          by_cases h0 : ms0 ∈ queriedSeeds
          · simp only [h0, true_or, decide_true, ↓reduceIte]
            have hle : ((uniform Seed).map fun _ => true) true ≤ 1 := PMF.coe_le_one _ _
            exact le_add_right (by simpa using mul_le_mul_right hle (uniform Seed ms0))
          · simp [h0]
      _ = _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, (uniform Seed).tsum_coe, one_mul,
            PMF.map_apply]
          congr 1; exact tsum_congr fun a => by by_cases ha : a ∈ queriedSeeds <;> simp [ha]
  calc _ ≤ (queriedSeeds.length : ℝ≥0∞) / Fintype.card Seed +
            (queriedSeeds.length : ℝ≥0∞) / Fintype.card Seed :=
        hsub.trans (add_le_add (uniform_mem_list_le queriedSeeds) (uniform_mem_list_le queriedSeeds))
    _ = 2 * (queriedSeeds.length : ℝ≥0∞) / Fintype.card Seed := by
        rw [two_mul, ENNReal.add_div]

/-! ## Adaptive classical-ROM unlinkability with `UnlinkabilityDiversifiers` -/

/-- An adaptive adversary in the classical-ROM `M`-key unlinkability game: receives
`UnlinkabilityView Matrix Sample M` and makes at most `q i` adaptive queries to random oracle `i`. -/
structure AdaptiveUnlinkabilityAdversary (T : XiphosTypes) (Matrix Sample : Type*) (M : ℕ) where
  /-- Computation producing the adversary's guess bit from `view` and oracle access. -/
  run : UnlinkabilityView Matrix Sample M → MultiOracleComp (xiphosOracleSpec T) Bool
  /-- Per-oracle query budget valid on every view. -/
  q : XiphosOracleId → ℕ
  /-- Query budget certificate. -/
  queryBound : ∀ view, (run view).QueryBound q

/-- Wrap an adaptive ROM unlinkability adversary into a plain `UnlinkabilityAdversary` by running
it against fresh lazy random oracles (starting from the empty log `[]`). -/
noncomputable def AdaptiveUnlinkabilityAdversary.toPlain {T : XiphosTypes}
    {Matrix Sample : Type*} {M : ℕ}
    (A : AdaptiveUnlinkabilityAdversary T Matrix Sample M) :
    UnlinkabilityAdversary Matrix Sample M where
  run := fun view => ((A.run view).runRandom []).map Prod.fst

/-- Secret-keyed `H_div` oracle query set for two root matrix seeds `(ms0, ms1)`. -/
def unlinkBadKeys (T : XiphosTypes) (ms0 ms1 : T.Seed) : Set (xiphosOracleSpec T).Query :=
  {x | (∃ d, x = ⟨.H_div, (ms0, d)⟩) ∨ (∃ d, x = ⟨.H_div, (ms1, d)⟩)}

/-- Initial `H_div` log pre-programming `(ms0, divs.d0 j) ↦ rho0 j`, `(ms1, divs.d1 j) ↦ rho1 j`,
and `(if b then ms1 else ms0, divs.dStar) ↦ rhoStar` so `view`'s matrices match `H_div` verbatim. -/
def unlinkDivInitLog {T : XiphosTypes} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (ms0 ms1 : T.Seed) (rho0 rho1 : Fin M → T.Seed) (rhoStar : T.Seed) (b : Bool) :
    (xiphosOracleSpec T).Log :=
  ⟨⟨.H_div, (if b then ms1 else ms0, divs.dStar)⟩, rhoStar⟩ ::
    (((List.finRange M).map fun j => ⟨⟨.H_div, (ms0, divs.d0 j)⟩, rho0 j⟩) ++
     ((List.finRange M).map fun j => ⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩))

/-- Whenever `ms0 ≠ ms1`, all `2M + 1` pre-programmed `H_div` keys in `unlinkDivInitLog` are
pairwise distinct (zero shadowing). -/
theorem unlinkDivInitLog_nodupKeys {T : XiphosTypes} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    {ms0 ms1 : T.Seed} (hms : ms0 ≠ ms1)
    (rho0 rho1 : Fin M → T.Seed) (rhoStar : T.Seed) (b : Bool) :
    (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b).NodupKeys := by
  have hdisj01 : ∀ k ∈ ((List.finRange M).map fun j =>
        (⟨⟨.H_div, (ms0, divs.d0 j)⟩, rho0 j⟩ : Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1)).keys,
      k ∉ ((List.finRange M).map fun j =>
        (⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩ : Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1)).keys := by
    intro k hk0 hk1
    rw [List.keys, List.map_map] at hk0 hk1
    obtain ⟨j0, -, hj0⟩ := List.mem_map.mp hk0
    obtain ⟨j1, -, hj1⟩ := List.mem_map.mp hk1
    have hEq := hj0.trans hj1.symm
    exact hms (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hEq).2)).1
  have hnd0 : (((List.finRange M).map fun j =>
        (⟨⟨.H_div, (ms0, divs.d0 j)⟩, rho0 j⟩ : Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1))).keys.Nodup := by
    rw [List.keys, List.map_map]
    exact (List.nodup_finRange M).map fun j₁ j₂ h =>
      divs.d0_injective (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have hnd1 : (((List.finRange M).map fun j =>
        (⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩ : Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1))).keys.Nodup := by
    rw [List.keys, List.map_map]
    exact (List.nodup_finRange M).map fun j₁ j₂ h =>
      divs.d1_injective (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  refine List.nodupKeys_cons.mpr ⟨?_, ?_⟩
  · rw [List.keys_append, List.mem_append, not_or]
    constructor
    · intro hm; rw [List.keys, List.map_map] at hm
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hm
      exact divs.dStar_ne_d0 j (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hj).2)).2.symm
    · intro hm; rw [List.keys, List.map_map] at hm
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hm
      exact divs.dStar_ne_d1 j (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hj).2)).2.symm
  · change ((((List.finRange M).map fun j =>
        (⟨⟨.H_div, (ms0, divs.d0 j)⟩, rho0 j⟩ : Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1)) ++
      ((List.finRange M).map fun j =>
        (⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩ : Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1)))).keys.Nodup
    rw [List.keys_append]
    exact List.nodup_append.mpr ⟨hnd0, hnd1, fun k hk0 k' hk1 hkk => hdisj01 k hk0 (hkk ▸ hk1)⟩

/-- When `ms0 ≠ ms1`, `unlinkDivInitLog` returns the exact pre-programmed seeds `rho0 j`, `rho1 j`,
and `rhoStar` for every wallet and challenge diversifier. -/
theorem unlinkDivInitLog_dlookup_eq {T : XiphosTypes} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    {ms0 ms1 : T.Seed} (hms : ms0 ≠ ms1)
    (rho0 rho1 : Fin M → T.Seed) (rhoStar : T.Seed) (b : Bool) :
    let log := unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b
    (∀ j : Fin M, log.dlookup ⟨.H_div, (ms0, divs.d0 j)⟩ = some (rho0 j)) ∧
    (∀ j : Fin M, log.dlookup ⟨.H_div, (ms1, divs.d1 j)⟩ = some (rho1 j)) ∧
    log.dlookup ⟨.H_div, (if b then ms1 else ms0, divs.dStar)⟩ = some rhoStar := by
  have hnd := unlinkDivInitLog_nodupKeys divs hms rho0 rho1 rhoStar b
  refine ⟨fun j => dlookup_of_mem_nodup hnd ?_, fun j => dlookup_of_mem_nodup hnd ?_,
    dlookup_of_mem_nodup hnd List.mem_cons_self⟩
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

/-- Outside `unlinkBadKeys T ms0 ms1`, `unlinkDivInitLog` returns `none`. -/
theorem unlinkDivInitLog_outside_badKeys {T : XiphosTypes} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (ms0 ms1 : T.Seed) (rho0 rho1 : Fin M → T.Seed) (rhoStar : T.Seed) (b : Bool)
    (x : (xiphosOracleSpec T).Query) (hx : x ∉ unlinkBadKeys T ms0 ms1) :
    (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b).dlookup x = none := by
  rw [List.dlookup_eq_none]
  intro hmem
  simp only [unlinkDivInitLog, List.keys_cons, List.keys_append, List.mem_cons,
    List.mem_append] at hmem
  rcases hmem with rfl | h0 | h1
  · cases b <;> exact hx (by simp [unlinkBadKeys])
  · rw [List.keys, List.map_map] at h0
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h0
    exact hx (Or.inl ⟨divs.d0 j, rfl⟩)
  · rw [List.keys, List.map_map] at h1
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h1
    exact hx (Or.inr ⟨divs.d1 j, rfl⟩)

/-- Assemble a *matrix-only* `UnlinkabilityView` from two `(M + 1)`-block seeded MLWR instances
and bit `b`, expanding each seed `rho` through `genMat` (hiding `rho` itself; cf.
`const_genMat_hides_seed_from_matrix_view`). -/
def unlinkViewFromSeededPair {Seed Matrix Sample : Type*} {M : ℕ}
    (genMat : Seed → Matrix)
    (inst0 inst1 : MLWRInstance Seed Sample (M + 1)) (b : Bool) :
    UnlinkabilityView Matrix Sample M :=
  unlinkViewFromPair
    (fun j => genMat (inst0.1 j), inst0.2)
    (fun j => genMat (inst1.1 j), inst1.2) b

/-- **CF-06 / CF-10 separation lemma (constant `genMat`).** When `genMat` is constant
(`∀ ρ, genMat ρ = m₀`), the matrix-only view `unlinkViewFromSeededPair` erases all seed
information (mapping distinct challenge seeds `r₀ ≠ r₁` with identical `Sample` vectors to the
exact same view), whereas the wire public-key view `unlinkViewFromPair` exposes the challenge
seed directly and distinguishes them. -/
theorem const_genMat_hides_seed_from_matrix_view {Seed Matrix Sample : Type*} {M : ℕ}
    (m₀ : Matrix) (r₀ r₁ : Seed) (hr : r₀ ≠ r₁) (u : Fin (M + 1) → Sample) (b : Bool) :
    let instA : MLWRInstance Seed Sample (M + 1) := (fun _ => r₀, u)
    let instB : MLWRInstance Seed Sample (M + 1) := (fun _ => r₁, u)
    unlinkViewFromSeededPair (fun _ => m₀) instA instA b =
      unlinkViewFromSeededPair (fun _ => m₀) instB instB b ∧
    unlinkViewFromPair instA instA b ≠ unlinkViewFromPair instB instB b := by
  refine ⟨by cases b <;> rfl, fun h => hr ?_⟩
  have hstar := congrArg (fun v => v.2.2.1) h
  cases b <;> simpa [unlinkViewFromPair] using hstar

/-- **Real adaptive classical-ROM `M`-key unlinkability game.** Samples independent `s0, s1`,
independent root seeds `ms0, ms1 ← uniform T.Seed`, independent `(M + 1)`-block seed tuples
`inst0, inst1`, and bit `b`; pre-programs `H_div` at `(ms0, divs.d0 j)`, `(ms1, divs.d1 j)`, and
`(ms_b, divs.dStar)` to match `view`'s matrices `genMat (rho)`. -/
noncomputable def unlinkRomRealGuessGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix] {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveUnlinkabilityAdversary T Matrix Sample M) : PMF Bool :=
  (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst0 =>
    (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst1 =>
      (uniform Bool).bind fun b =>
        let rho0 := Fin.init inst0.1
        let rho1 := Fin.init inst1.1
        let rhoStar := if b then inst1.1 (Fin.last M) else inst0.1 (Fin.last M)
        let view := unlinkViewFromSeededPair genMat inst0 inst1 b
        (uniform T.Seed).bind fun ms0 =>
          (uniform T.Seed).bind fun ms1 =>
            (((A.run view).runRandom
              (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b)).map fun y =>
                decide (y.1 = b))

/-- **Decoupled adaptive classical-ROM `M`-key unlinkability game.** Identical to
`unlinkRomRealGuessGame`, except `H_div(ms0, ·)` and `H_div(ms1, ·)` are decoupled from `view`
(the adversary runs against the empty lazy random-oracle log `[]`). -/
noncomputable def unlinkRomDecoupledGuessGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix] {M : ℕ}
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveUnlinkabilityAdversary T Matrix Sample M) : PMF Bool :=
  (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst0 =>
    (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst1 =>
      (uniform Bool).bind fun b =>
        let view := unlinkViewFromSeededPair genMat inst0 inst1 b
        (((A.run view).runRandom []).map fun y => decide (y.1 = b))

/-- **Adaptive `H_div` prefix-hit decoupling bound (with `ms0 = ms1` collision).** Over uniform
independent `(ms0, ms1)`, decoupling `unlinkDivInitLog` from `A.run view` shifts the guessing
probability by at most `(2 * A.q .H_div + 1) / Fintype.card T.Seed` (charging `2 * q_div / |Seed|`
for adaptive `H_div` prefix hits and `1 / |Seed|` for the `ms0 = ms1` collision). -/
theorem unlink_rom_decouple_prob_le {T : XiphosTypes}
    {Matrix Sample : Type*} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (rho0 rho1 : Fin M → T.Seed) (rhoStar : T.Seed)
    (view : UnlinkabilityView Matrix Sample M) (b : Bool)
    (A : AdaptiveUnlinkabilityAdversary T Matrix Sample M) :
    ((uniform T.Seed).bind fun ms0 =>
      (uniform T.Seed).bind fun ms1 =>
        ((A.run view).runRandom
          (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b)).map fun y =>
            decide (y.1 = b)) true ≤
      (((A.run view).runRandom []).map fun y => decide (y.1 = b)) true +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
  let E : Set Bool := {x | x = b}
  let P := (uniform T.Seed).bind fun ms0 =>
    (uniform T.Seed).bind fun ms1 => PMF.pure (ms0, ms1)
  have hconv (p : PMF (Bool × (xiphosOracleSpec T).Log)) :
      (p.map fun y => decide (y.1 = b)) true = p.toOuterMeasure {y | y.1 ∈ E} := by
    rw [← pmf_toOuterMeasure_eq_map_true p (fun y => decide (y.1 = b))]
    congr 1; ext y; simp [E]
  have hbad_log (log : (xiphosOracleSpec T).Log) :
      P.toOuterMeasure {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ log.keys} ≤
      (2 * (log.count .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
    let Sdiv : Set T.Seed := {ms | ∃ d, ⟨.H_div, (ms, d)⟩ ∈ log.keys}
    have hEq : P.toOuterMeasure {p | p.1 = p.2} = (Fintype.card T.Seed : ℝ≥0∞)⁻¹ := by
      rw [show P = (uniform T.Seed).bind fun ms0 =>
          (uniform T.Seed).bind fun ms1 => PMF.pure (ms0, ms1) from rfl]
      simp_rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
      have hinner (ms0 : T.Seed) :
          ∑' ms1, (uniform T.Seed) ms1 *
            (@ite ℝ≥0∞ ((ms0, ms1) ∈ {p : T.Seed × T.Seed | p.1 = p.2})
              (Classical.propDecidable _) 1 0) = (Fintype.card T.Seed : ℝ≥0∞)⁻¹ := by
        rw [tsum_eq_single ms0]
        · simp [uniform_apply]
        · intro ms1 hne; simp [Ne.symm hne]
      exact (tsum_congr fun ms0 => congrArg ((uniform T.Seed) ms0 * ·) (hinner ms0)).trans
        (pmf_tsum_mul_const _ _)
    have h1 : P.toOuterMeasure {p | p.1 ∈ Sdiv} = (uniform T.Seed).toOuterMeasure Sdiv := by
      simp_rw [P, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun ms0 => by
        by_cases h : ms0 ∈ Sdiv
        · simp only [h, Set.mem_ofPred_eq, ↓reduceIte, mul_one, Set.indicator_of_mem]
          rw [(uniform T.Seed).tsum_coe, mul_one]
        · simp [h]
    have h2 : P.toOuterMeasure {p | p.2 ∈ Sdiv} = (uniform T.Seed).toOuterMeasure Sdiv := by
      simp_rw [P, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
      have hinner (ms0 : T.Seed) :
          ∑' ms1, (uniform T.Seed) ms1 *
            (@ite ℝ≥0∞ ((ms0, ms1) ∈ {p : T.Seed × T.Seed | p.2 ∈ Sdiv})
              (Classical.propDecidable _) 1 0) = (uniform T.Seed).toOuterMeasure Sdiv := by
        rw [PMF.toOuterMeasure_apply]
        exact tsum_congr fun ms1 => by by_cases h : ms1 ∈ Sdiv <;> simp [h]
      exact (tsum_congr fun ms0 => congrArg ((uniform T.Seed) ms0 * ·) (hinner ms0)).trans
        (pmf_tsum_mul_const _ _)
    calc P.toOuterMeasure _
        ≤ P.toOuterMeasure ({p | p.1 = p.2} ∪ ({p | p.1 ∈ Sdiv} ∪ {p | p.2 ∈ Sdiv})) :=
          P.toOuterMeasure.mono fun ⟨ms0, ms1⟩ h => h.elim Or.inl fun ⟨_, hK, hm⟩ =>
            Or.inr (hK.elim (fun ⟨d, hd⟩ => Or.inl ⟨d, hd ▸ hm⟩) (fun ⟨d, hd⟩ => Or.inr ⟨d, hd ▸ hm⟩))
      _ ≤ P.toOuterMeasure {p | p.1 = p.2} +
          (P.toOuterMeasure {p | p.1 ∈ Sdiv} + P.toOuterMeasure {p | p.2 ∈ Sdiv}) :=
          (pmf_toOuterMeasure_union_le ..).trans (add_le_add_right (pmf_toOuterMeasure_union_le ..) _)
      _ = (Fintype.card T.Seed : ℝ≥0∞)⁻¹ +
          2 * (Sdiv.ncard : ℝ≥0∞) / Fintype.card T.Seed := by
          rw [hEq, h1, h2, uniform_apply_set, ← ENNReal.add_div, ← two_mul]
      _ ≤ (2 * (log.count .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
          rw [show (Fintype.card T.Seed : ℝ≥0∞)⁻¹ = 1 / Fintype.card T.Seed by rw [one_div],
            add_comm, ← ENNReal.add_div]
          gcongr; exact_mod_cast ncard_divSeeds_le log
  have hbad :
      ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
        ((A.run view).runRandom []).toOuterMeasure
          {y | ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys} ≤
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
    let Q := (A.run view).runRandom []
    calc _ ≤ ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
            Q.toOuterMeasure {y | ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys} :=
          ENNReal.tsum_le_tsum fun ms0 => mul_le_mul_right (ENNReal.tsum_le_tsum fun ms1 =>
            mul_le_mul_right (Q.toOuterMeasure.mono fun _ hy => Or.inr hy) _) _
      _ = ∑' y, Q y * P.toOuterMeasure
            {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys} := by
          simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          trans ∑' ms0, ∑' y, ∑' ms1, (uniform T.Seed) ms0 * ((uniform T.Seed) ms1 *
              {y | ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys}.indicator Q y)
          · exact tsum_congr fun _ => ENNReal.tsum_comm
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun y => ?_
          rw [show (∑' i : T.Seed × T.Seed,
                Q y * {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys}.indicator P i) =
              Q y * P.toOuterMeasure {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys} by
            rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]]
          rw [show P.toOuterMeasure {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys} =
              ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
                (@ite ℝ≥0∞ (ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys)
                  (Classical.propDecidable _) 1 0) by
            simp only [P, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]; rfl]
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun ms0 => ?_
          rw [← mul_assoc, mul_comm (Q y) ((uniform T.Seed) ms0), mul_assoc,
            ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ms1 => ?_
          classical
          by_cases h : ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys
          · rw [Set.indicator_apply, ite_eq_left h]; dsimp only [Set.mem_ofPred_eq]; rw [ite_eq_left h]; ring
          · rw [Set.indicator_apply, ite_eq_right h]; dsimp only [Set.mem_ofPred_eq]; rw [ite_eq_right h]; ring
      _ ≤ ∑' y, Q y * ((2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed) :=
          ENNReal.tsum_le_tsum fun y => by
            by_cases hy : y ∈ Q.support
            · have hcnt : y.2.count .H_div ≤ A.q .H_div := by
                simpa [OracleSpec.Log.count] using
                  runRandom_log_count_le (A.queryBound view) hy .H_div
              exact mul_le_mul_right ((hbad_log y.2).trans (by gcongr)) _
            · simp [show Q y = 0 by simpa [PMF.mem_support_iff] using hy]
      _ = _ := pmf_tsum_mul_const _ _
  have hstep (ms0 ms1 : T.Seed) :=
    (runRandom_identical_until_bad_le (A := A.run view) (K := unlinkBadKeys T ms0 ms1)
      (log₀ := unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b) (log₁ := [])
      (fun x hx => by simp [unlinkDivInitLog_outside_badKeys divs ms0 ms1 rho0 rho1 rhoStar b x hx])
      E).1
  rw [PMF.bind_apply, hconv]
  simp_rw [PMF.bind_apply, hconv]
  calc ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
          ((A.run view).runRandom (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b)).toOuterMeasure
            {y | y.1 ∈ E}
      ≤ ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
          (((A.run view).runRandom []).toOuterMeasure {y | y.1 ∈ E} +
           ((A.run view).runRandom []).toOuterMeasure
             {y | ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys}) :=
        ENNReal.tsum_le_tsum fun ms0 => mul_le_mul_right
          (ENNReal.tsum_le_tsum fun ms1 => mul_le_mul_right (hstep ms0 ms1) _) _
    _ = ((A.run view).runRandom []).toOuterMeasure {y | y.1 ∈ E} +
        ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
          ((A.run view).runRandom []).toOuterMeasure
            {y | ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys} := by
        simp_rw [mul_add, ENNReal.tsum_add]
        simp_rw [pmf_tsum_mul_const, mul_add]
        rw [ENNReal.tsum_add, pmf_tsum_mul_const]
    _ ≤ _ := add_le_add_right hbad _

/-- **Adaptive classical-ROM `M`-key unlinkability (seeded MLWR form).** Reduces the real
`H_div`-programmed adaptive unlinkability game directly to two one-shot `(M + 1)`-block seeded
Decision-MLWR advantages (zero factor-of-`M` loss) plus the adaptive `H_div` prefix-hit and
`ms0 = ms1` collision bound `(2 * A.q .H_div + 1) / Fintype.card T.Seed`. -/
theorem adaptive_unlinkability_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveUnlinkabilityAdversary T Matrix Sample M) :
    let Aseed : UnlinkabilityAdversary T.Seed Sample M :=
      ⟨fun view => A.toPlain.run ((fun j => genMat (view.1.1 j), view.1.2),
        (fun j => genMat (view.2.1.1 j), view.2.1.2), (genMat view.2.2.1, view.2.2.2))⟩
    (unlinkRomRealGuessGame divs cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist0 (cfg.ofSeeded genMat) M Aseed) +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist1 T.Seed Sample M Aseed) +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
  intro Aseed
  have hDec : (unlinkRomRealGuessGame divs cfg genMat A) true ≤
      (unlinkRomDecoupledGuessGame cfg genMat A) true +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
    unfold unlinkRomRealGuessGame unlinkRomDecoupledGuessGame
    simp_rw [PMF.bind_apply]
    let B : ℝ≥0∞ := (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed
    let f (inst0 inst1 : MLWRInstance T.Seed Sample (M + 1)) (b : Bool) : ℝ≥0∞ :=
      (((A.run (unlinkViewFromSeededPair genMat inst0 inst1 b)).runRandom []).map
        fun y => decide (y.1 = b)) true
    have hstep_all (inst0 inst1 : MLWRInstance T.Seed Sample (M + 1)) (b : Bool) :
        ((uniform T.Seed).bind fun ms0 => (uniform T.Seed).bind fun ms1 =>
          ((A.run (unlinkViewFromSeededPair genMat inst0 inst1 b)).runRandom
            (unlinkDivInitLog divs ms0 ms1 (Fin.init inst0.1) (Fin.init inst1.1)
              (if b then inst1.1 (Fin.last M) else inst0.1 (Fin.last M)) b)).map
            fun y => decide (y.1 = b)) true ≤ f inst0 inst1 b + B :=
      unlink_rom_decouple_prob_le divs (Fin.init inst0.1) (Fin.init inst1.1)
        (if b then inst1.1 (Fin.last M) else inst0.1 (Fin.last M))
        (unlinkViewFromSeededPair genMat inst0 inst1 b) b A
    have havg3 :
        ∑' inst0, (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)) inst0 *
          ∑' inst1, (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)) inst1 *
            ∑' b, (uniform Bool) b * (f inst0 inst1 b + B) =
        ∑' inst0, (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)) inst0 *
          ∑' inst1, (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)) inst1 *
            ∑' b, (uniform Bool) b * f inst0 inst1 b + B := by
      have h1 (inst0 inst1) : ∑' b, (uniform Bool) b * (f inst0 inst1 b + B) =
          (∑' b, (uniform Bool) b * f inst0 inst1 b) + B := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, pmf_tsum_mul_const]
      simp_rw [h1]
      have h2 (inst0) : ∑' inst1, (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)) inst1 *
            ((∑' b, (uniform Bool) b * f inst0 inst1 b) + B) =
          (∑' inst1, (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)) inst1 *
            ∑' b, (uniform Bool) b * f inst0 inst1 b) + B := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, pmf_tsum_mul_const]
      simp_rw [h2, mul_add]
      rw [ENNReal.tsum_add, pmf_tsum_mul_const]
    exact (ENNReal.tsum_le_tsum fun inst0 => mul_le_mul_right
      (ENNReal.tsum_le_tsum fun inst1 => mul_le_mul_right
        (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (hstep_all inst0 inst1 b) _) _) _).trans_eq havg3
  have hEq : unlinkRomDecoupledGuessGame cfg genMat A =
      unlinkGuessGame (cfg.ofSeeded genMat) M Aseed := by
    unfold unlinkRomDecoupledGuessGame unlinkGuessGame
    refine congrArg _ (funext fun inst0 => congrArg _ (funext fun inst1 =>
      congrArg _ (funext fun b => ?_)))
    have hv : unlinkViewFromSeededPair genMat inst0 inst1 b =
        ((fun j => genMat ((unlinkViewFromPair inst0 inst1 b).1.1 j),
          (unlinkViewFromPair inst0 inst1 b).1.2),
         (fun j => genMat ((unlinkViewFromPair inst0 inst1 b).2.1.1 j),
          (unlinkViewFromPair inst0 inst1 b).2.1.2),
         (genMat (unlinkViewFromPair inst0 inst1 b).2.2.1,
          (unlinkViewFromPair inst0 inst1 b).2.2.2)) := by
      cases b <;> rfl
    simp only [Aseed, AdaptiveUnlinkabilityAdversary.toPlain, hv, PMF.map_comp, Function.comp_def]
  have hbase_step : (unlinkRomDecoupledGuessGame cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist0 (cfg.ofSeeded genMat) M Aseed) +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist1 T.Seed Sample M Aseed) := by
    rw [hEq]; exact diversified_pk_unlinkability_prob_le (cfg.ofSeeded genMat) M Aseed
  exact hDec.trans (add_le_add_left hbase_step _)

/-- **Adaptive classical-ROM `M`-key unlinkability (matrix-uniform MLWR + `ε_genMat` form).**
Composes `adaptive_unlinkability_prob_le` with `mlwrAdvantage_ofSeeded_le` on both `(M + 1)`-block
MLWR hops, leaving standard matrix-uniform `(M + 1)`-block Decision-MLWR advantages, explicit
`genMatDistAdvantage` XOF terms, and the adaptive `H_div` + `ms0 = ms1` bound.

**Honesty note (CF-06 / CF-10):** This theorem applies to the *matrix-only* view `(genMat ρ, b)`
which hides `ρ` behind `genMat`. For the transmitted wire public-key view `(ρ, b)` (matching
`kopisEncodePk`), use `adaptive_seeded_unlinkability_prob_le`, which reduces to seeded
Decision-MLWR (`cfg.ofSeeded genMat`). -/
theorem adaptive_unlinkability_matrix_mlwr_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveUnlinkabilityAdversary T Matrix Sample M) :
    let D0mat : MLWRDistinguisher Matrix Sample (M + 1) :=
      ⟨fun inst0 => (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst1 =>
        (uniform Bool).bind fun b =>
          (A.toPlain.run (unlinkViewFromPair inst0
            (fun j => genMat (inst1.1 j), inst1.2) b)).map fun b' => decide (b' = b)⟩
    let D1mat : MLWRDistinguisher Matrix Sample (M + 1) :=
      ⟨fun inst1 => (mlwrUniformDist T.Seed Sample (M + 1)).bind fun inst0 =>
        (uniform Bool).bind fun b =>
          (A.toPlain.run (unlinkViewFromPair
            (fun j => genMat (inst0.1 j), inst0.2) inst1 b)).map fun b' => decide (b' = b)⟩
    (unlinkRomRealGuessGame divs cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage cfg (M + 1) D0mat +
      mlwrAdvantage cfg (M + 1) D1mat +
      (genMatDistAdvantage (M + 1) genMat (fun A0 => cfg.secretDist.bind fun s =>
        D0mat.run (A0, fun j => cfg.roundProd (A0 j) s)) +
       genMatDistAdvantage (M + 1) genMat (fun A0 => (uniform (Fin (M + 1) → Sample)).bind fun u =>
        D0mat.run (A0, u)) +
       genMatDistAdvantage (M + 1) genMat (fun A1 => cfg.secretDist.bind fun s =>
        D1mat.run (A1, fun j => cfg.roundProd (A1 j) s)) +
       genMatDistAdvantage (M + 1) genMat (fun A1 => (uniform (Fin (M + 1) → Sample)).bind fun u =>
        D1mat.run (A1, u))) +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
  intro D0mat D1mat
  have h0 := mlwrAdvantage_ofSeeded_le cfg genMat (M + 1) D0mat
  have h1 := mlwrAdvantage_ofSeeded_le cfg genMat (M + 1) D1mat
  have hbase := adaptive_unlinkability_prob_le divs cfg genMat A
  have hd0 :
      (⟨fun inst0 => D0mat.run (fun j => genMat (inst0.1 j), inst0.2)⟩ :
        MLWRDistinguisher T.Seed Sample (M + 1)) =
      unlinkDist0 (cfg.ofSeeded genMat) M
        ⟨fun view => A.toPlain.run ((fun j => genMat (view.1.1 j), view.1.2),
          (fun j => genMat (view.2.1.1 j), view.2.1.2), (genMat view.2.2.1, view.2.2.2))⟩ := by
    simp only [unlinkDist0, D0mat]
    congr 1; funext inst0; congr 1; funext inst1; congr 1; funext b; cases b <;> rfl
  have hd1 :
      (⟨fun inst1 => D1mat.run (fun j => genMat (inst1.1 j), inst1.2)⟩ :
        MLWRDistinguisher T.Seed Sample (M + 1)) =
      unlinkDist1 T.Seed Sample M
        ⟨fun view => A.toPlain.run ((fun j => genMat (view.1.1 j), view.1.2),
          (fun j => genMat (view.2.1.1 j), view.2.1.2), (genMat view.2.2.1, view.2.2.2))⟩ := by
    simp only [unlinkDist1, D1mat]
    congr 1; funext inst1; congr 1; funext inst0; congr 1; funext b; cases b <;> rfl
  refine hbase.trans ?_
  rw [← hd0, ← hd1]
  have hsum :
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
          ⟨fun inst0 => D0mat.run (fun j => genMat (inst0.1 j), inst0.2)⟩ +
        mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
          ⟨fun inst1 => D1mat.run (fun j => genMat (inst1.1 j), inst1.2)⟩ ≤
      mlwrAdvantage cfg (M + 1) D0mat + mlwrAdvantage cfg (M + 1) D1mat +
      (genMatDistAdvantage (M + 1) genMat (fun A0 => cfg.secretDist.bind fun s =>
        D0mat.run (A0, fun j => cfg.roundProd (A0 j) s)) +
       genMatDistAdvantage (M + 1) genMat (fun A0 => (uniform (Fin (M + 1) → Sample)).bind fun u =>
        D0mat.run (A0, u)) +
       genMatDistAdvantage (M + 1) genMat (fun A1 => cfg.secretDist.bind fun s =>
        D1mat.run (A1, fun j => cfg.roundProd (A1 j) s)) +
       genMatDistAdvantage (M + 1) genMat (fun A1 => (uniform (Fin (M + 1) → Sample)).bind fun u =>
        D1mat.run (A1, u))) := by
    exact (add_le_add h0 h1).trans_eq (by ac_rfl)
  calc (2 : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
          ⟨fun inst0 => D0mat.run (fun j => genMat (inst0.1 j), inst0.2)⟩ +
        mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
          ⟨fun inst1 => D1mat.run (fun j => genMat (inst1.1 j), inst1.2)⟩ +
        (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed
      = (2 : ℝ≥0∞)⁻¹ +
        (mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
          ⟨fun inst0 => D0mat.run (fun j => genMat (inst0.1 j), inst0.2)⟩ +
         mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
          ⟨fun inst1 => D1mat.run (fun j => genMat (inst1.1 j), inst1.2)⟩) +
        (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by ac_rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹ +
        (mlwrAdvantage cfg (M + 1) D0mat + mlwrAdvantage cfg (M + 1) D1mat +
         (genMatDistAdvantage (M + 1) genMat (fun A0 => cfg.secretDist.bind fun s =>
           D0mat.run (A0, fun j => cfg.roundProd (A0 j) s)) +
          genMatDistAdvantage (M + 1) genMat (fun A0 => (uniform (Fin (M + 1) → Sample)).bind fun u =>
           D0mat.run (A0, u)) +
          genMatDistAdvantage (M + 1) genMat (fun A1 => cfg.secretDist.bind fun s =>
           D1mat.run (A1, fun j => cfg.roundProd (A1 j) s)) +
          genMatDistAdvantage (M + 1) genMat (fun A1 => (uniform (Fin (M + 1) → Sample)).bind fun u =>
           D1mat.run (A1, u)))) +
        (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by gcongr
    _ = _ := by ac_rfl

/-! ## Wire public-key `(ρ, b)` adaptive classical-ROM unlinkability (`H_div`-first, CF-06/CF-10) -/

/-- Adaptive adversary in the classical-ROM `M`-key unlinkability game receiving the transmitted
wire public-key view `UnlinkabilityView T.Seed Sample M` (pairs `(ρ, b)`, matching
`kopisEncodePk`). -/
structure AdaptiveSeededUnlinkabilityAdversary (T : XiphosTypes) (Sample : Type*) (M : ℕ) where
  /-- Computation producing the adversary's guess bit from wire-PK `view` and oracle access. -/
  run : UnlinkabilityView T.Seed Sample M → MultiOracleComp (xiphosOracleSpec T) Bool
  /-- Per-oracle query budget valid on every view. -/
  q : XiphosOracleId → ℕ
  /-- Query budget certificate. -/
  queryBound : ∀ view, (run view).QueryBound q

/-- Wrap an `AdaptiveSeededUnlinkabilityAdversary` into a plain `UnlinkabilityAdversary` running
against fresh lazy random oracles starting from `[]`. -/
noncomputable def AdaptiveSeededUnlinkabilityAdversary.toPlain {T : XiphosTypes}
    {Sample : Type*} {M : ℕ} (A : AdaptiveSeededUnlinkabilityAdversary T Sample M) :
    UnlinkabilityAdversary T.Seed Sample M where
  run view := ((A.run view).runRandom []).map Prod.fst

/-- Query `H_div(ms, d j)` sequentially for `j = 0, ..., k - 1`, returning `Fin k → T.Seed`.
When evaluated from a shared lazy random-oracle log, repeated `(ms, d)` queries automatically
return identical seeds (correctly modeling the `ms0 = ms1` collision event). -/
def queryDivTuple {T : XiphosTypes} (ms : T.Seed) :
    (k : ℕ) → (Fin k → T.Div) → MultiOracleComp (xiphosOracleSpec T) (Fin k → T.Seed)
  | 0, _ => .pure Fin.elim0
  | k + 1, d =>
    queryDivTuple ms k (Fin.init d) >>= fun pref =>
      .query .H_div (ms, d (Fin.last k)) fun r =>
        .pure (Fin.snoc pref r)

/-- Exact eager/lazy equivalence for `queryDivTuple` on fresh injective `(ms, d j)` keys: the
output distribution equals sampling `rho ← uniform (Fin k → T.Seed)` and running `f rho` from any
log `target rho` agreeing with `(ms, d j) ↦ rho j` and matching `log` elsewhere. -/
theorem runRandom_queryDivTuple_fst_eq {T : XiphosTypes} {α : Type} (ms : T.Seed) :
    ∀ (k : ℕ) (d : Fin k → T.Div) (_hd : Function.Injective d)
      (log : (xiphosOracleSpec T).Log)
      (_hfresh : ∀ j : Fin k, log.dlookup ⟨.H_div, (ms, d j)⟩ = none)
      (f : (Fin k → T.Seed) → MultiOracleComp (xiphosOracleSpec T) α)
      (target : (Fin k → T.Seed) → (xiphosOracleSpec T).Log)
      (_ht_in : ∀ rho j, (target rho).dlookup ⟨.H_div, (ms, d j)⟩ = some (rho j))
      (_ht_out : ∀ rho x, (∀ j, x ≠ ⟨.H_div, (ms, d j)⟩) →
        (target rho).dlookup x = log.dlookup x),
      ((queryDivTuple ms k d >>= f).runRandom log).map Prod.fst =
        ((uniform (Fin k → T.Seed)).bind fun rho => (f rho).runRandom (target rho)).map Prod.fst
  | 0, d, _, log, _, f, target, _, ht_out => by
    have hcard : Fintype.card (Fin 0 → T.Seed) = 1 := by simp
    have hcongr : ((f Fin.elim0).runRandom log).map Prod.fst =
        ((f Fin.elim0).runRandom (target Fin.elim0)).map Prod.fst :=
      runRandom_fst_congr _ fun x => (ht_out Fin.elim0 x (fun j => Fin.elim0 j)).symm
    have huniq (rho : Fin 0 → T.Seed) : rho = Fin.elim0 := funext fun j => Fin.elim0 j
    simp only [queryDivTuple, Bind.bind, MultiOracleComp.bind]
    rw [hcongr, PMF.map_bind]
    ext a
    rw [PMF.bind_apply, tsum_eq_single Fin.elim0]
    · simp only [uniform_apply, hcard, Nat.cast_one, inv_one, one_mul]
    · intro rho hne; exact absurd (huniq rho) hne
  | k + 1, d, hd, log, hfresh, f, target, ht_in, ht_out => by
    have hd_init : Function.Injective (Fin.init d) := fun i j h => by
      have := hd (by simpa [Fin.init] using h)
      exact Fin.castSucc_injective k this
    have hfresh_init : ∀ j : Fin k, log.dlookup ⟨.H_div, (ms, Fin.init d j)⟩ = none :=
      fun j => hfresh j.castSucc
    let extLog (pref : Fin k → T.Seed) : (xiphosOracleSpec T).Log :=
      ((List.finRange k).map fun j => ⟨⟨.H_div, (ms, Fin.init d j)⟩, pref j⟩) ++ log
    have hnd_pref (pref : Fin k → T.Seed) :
        (((List.finRange k).map fun j =>
          (⟨⟨.H_div, (ms, Fin.init d j)⟩, pref j⟩ :
            Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1))).NodupKeys := by
      change (((List.finRange k).map fun j =>
        (⟨⟨.H_div, (ms, Fin.init d j)⟩, pref j⟩ :
          Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1))).keys.Nodup
      rw [List.keys, List.map_map]
      exact (List.nodup_finRange k).map fun i j h =>
        hd_init (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    have h_ext_in (pref : Fin k → T.Seed) (j : Fin k) :
        (extLog pref).dlookup ⟨.H_div, (ms, Fin.init d j)⟩ = some (pref j) := by
      have hmem : (⟨⟨.H_div, (ms, Fin.init d j)⟩, pref j⟩ :
          Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1) ∈
          (List.finRange k).map fun i => ⟨⟨.H_div, (ms, Fin.init d i)⟩, pref i⟩ :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      dsimp only [extLog]; rw [List.dlookup_append]
      rw [dlookup_of_mem_nodup (hnd_pref pref) hmem]; rfl
    have h_ext_out (pref : Fin k → T.Seed) (x : (xiphosOracleSpec T).Query)
        (hx : ∀ j : Fin k, x ≠ ⟨.H_div, (ms, Fin.init d j)⟩) :
        (extLog pref).dlookup x = log.dlookup x := by
      have hnone : (((List.finRange k).map fun i =>
          (⟨⟨.H_div, (ms, Fin.init d i)⟩, pref i⟩ :
            Σ y : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range y.1))).dlookup x = none := by
        rw [List.dlookup_eq_none]
        intro hmem; rw [List.keys, List.map_map] at hmem
        obtain ⟨j, -, hj⟩ := List.mem_map.mp hmem
        exact hx j hj.symm
      dsimp only [extLog]; rw [List.dlookup_append, hnone]; rfl
    have hlast_ne : ∀ j : Fin k,
        (⟨.H_div, (ms, d (Fin.last k))⟩ : (xiphosOracleSpec T).Query) ≠
          ⟨.H_div, (ms, Fin.init d j)⟩ := fun j heq => by
      have hdeq : d (Fin.last k) = d j.castSucc :=
        (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
      exact Fin.castSucc_ne_last j (hd hdeq).symm
    have hassoc : (queryDivTuple ms (k + 1) d >>= f) =
        (queryDivTuple ms k (Fin.init d) >>= fun pref =>
          .query .H_div (ms, d (Fin.last k)) fun r => f (Fin.snoc pref r)) := by
      change (MultiOracleComp.bind (MultiOracleComp.bind (queryDivTuple ms k (Fin.init d)) fun pref =>
          .query .H_div (ms, d (Fin.last k)) fun r => .pure (Fin.snoc pref r)) f) = _
      have hba : ∀ {α β γ : Type} (c : MultiOracleComp (xiphosOracleSpec T) α)
          (g : α → MultiOracleComp (xiphosOracleSpec T) β)
          (h : β → MultiOracleComp (xiphosOracleSpec T) γ),
          MultiOracleComp.bind (MultiOracleComp.bind c g) h =
            MultiOracleComp.bind c (fun a => MultiOracleComp.bind (g a) h) := by
        intro α β γ c g h
        induction c with
        | pure a => rfl
        | query i t k ih => simp only [MultiOracleComp.bind]; congr 1; funext r; exact ih r
      rw [hba]; rfl
    rw [hassoc]
    rw [runRandom_queryDivTuple_fst_eq ms k (Fin.init d) hd_init log hfresh_init
      (fun pref => .query .H_div (ms, d (Fin.last k)) fun r => f (Fin.snoc pref r))
      extLog h_ext_in h_ext_out]
    have hstep (pref : Fin k → T.Seed) :
        ((MultiOracleComp.query .H_div (ms, d (Fin.last k)) fun r => f (Fin.snoc pref r)).runRandom
          (extLog pref)).map Prod.fst =
        ((uniform T.Seed).bind fun r => (f (Fin.snoc pref r)).runRandom (target (Fin.snoc pref r))).map
          Prod.fst := by
      have hnone : (extLog pref).dlookup ⟨.H_div, (ms, d (Fin.last k))⟩ = none := by
        rw [h_ext_out pref _ hlast_ne]; exact hfresh (Fin.last k)
      rw [runRandom_query_none (spec := xiphosOracleSpec T) (h := hnone), PMF.map_bind, PMF.map_bind]
      refine congrArg ((uniform T.Seed).bind ·) (funext fun r => runRandom_fst_congr _ fun x => ?_)
      by_cases hxlast : x = ⟨.H_div, (ms, d (Fin.last k))⟩
      · subst hxlast
        simp [ht_in (Fin.snoc pref r) (Fin.last k), Fin.snoc_last]
      · rw [dlookup_cons_ne' hxlast]
        by_cases hxinit : ∃ j : Fin k, x = ⟨.H_div, (ms, Fin.init d j)⟩
        · obtain ⟨j, rfl⟩ := hxinit
          rw [h_ext_in pref j]
          exact ((ht_in (Fin.snoc pref r) j.castSucc).trans (congrArg some (Fin.snoc_castSucc ..))).symm
        · push Not at hxinit
          rw [h_ext_out pref x hxinit, ht_out (Fin.snoc pref r) x fun j =>
            Fin.lastCases hxlast hxinit j]
    simp only [PMF.map_bind]
    have hrew := congrArg ((uniform (Fin k → T.Seed)).bind ·) (funext hstep)
    simp only [PMF.map_bind] at hrew
    rw [hrew]
    have hsplit := congrArg (·.bind fun p : (Fin k → T.Seed) × T.Seed =>
        ((f (Fin.snoc p.1 p.2)).runRandom (target (Fin.snoc p.1 p.2))).map Prod.fst)
      (uniform_fin_succ_split (M := k) (α := T.Seed))
    simp only [PMF.bind_map, Function.comp_def, Fin.snoc_init_self, PMF.bind_bind] at hsplit
    exact hsplit.symm

/-- Build a wire public-key `UnlinkabilityView T.Seed Sample M` directly from `(s0, s1)`,
`(rho0, rho1, rhoStar)`, and challenge bit `b`. -/
def seededViewOfRhos {Secret Seed Matrix Sample : Type*} {M : ℕ}
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : Seed → Matrix)
    (s0 s1 : Secret) (rho0 rho1 : Fin M → Seed) (rhoStar : Seed) (b : Bool) :
    UnlinkabilityView Seed Sample M :=
  ((rho0, fun j => cfg.roundProd (genMat (rho0 j)) s0),
   (rho1, fun j => cfg.roundProd (genMat (rho1 j)) s1),
   (rhoStar, cfg.roundProd (genMat rhoStar) (if b then s1 else s0)))

/-- **True `H_div`-first adaptive classical-ROM `M`-key unlinkability game (wire PK `(ρ, b)`).**
Samples `s0, s1`, `b`, and root seeds `ms0, ms1 ← uniform T.Seed`, then derives `rho0`, `rho1`,
and `rhoStar` directly by querying the shared lazy random oracle `H_div` from the empty log `[]`.
In particular, when `ms0 = ms1` and `divs.d0 j = divs.d1 k`, `rho0 j = rho1 k` agrees verbatim
(resolving the equal-root collision gap in Astra HIGH-7). -/
noncomputable def unlinkRomSeededTrueGuessGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveSeededUnlinkabilityAdversary T Sample M) : PMF Bool :=
  cfg.secretDist.bind fun s0 =>
    cfg.secretDist.bind fun s1 =>
      (uniform Bool).bind fun b =>
        (uniform T.Seed).bind fun ms0 =>
          (uniform T.Seed).bind fun ms1 =>
            let comp : MultiOracleComp (xiphosOracleSpec T) Bool :=
              queryDivTuple ms0 M divs.d0 >>= fun rho0 =>
              queryDivTuple ms1 M divs.d1 >>= fun rho1 =>
              .query .H_div (if b then ms1 else ms0, divs.dStar) fun rhoStar =>
                A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b) >>=
                  fun b' => .pure (decide (b' = b))
            (comp.runRandom []).map Prod.fst

/-- **Pre-programmed `(ρ, b)` adaptive classical-ROM unlinkability game** (independent `inst0`,
`inst1`, pre-programmed `unlinkDivInitLog`). Agrees identically with
`unlinkRomSeededTrueGuessGame` whenever `ms0 ≠ ms1` (`unlink_seeded_true_to_decoupled_prob_le`). -/
noncomputable def unlinkRomSeededRealGuessGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveSeededUnlinkabilityAdversary T Sample M) : PMF Bool :=
  (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst0 =>
    (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst1 =>
      (uniform Bool).bind fun b =>
        let rho0 := Fin.init inst0.1
        let rho1 := Fin.init inst1.1
        let rhoStar := if b then inst1.1 (Fin.last M) else inst0.1 (Fin.last M)
        let view := unlinkViewFromPair inst0 inst1 b
        (uniform T.Seed).bind fun ms0 =>
          (uniform T.Seed).bind fun ms1 =>
            (((A.run view).runRandom
              (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b)).map fun y =>
                decide (y.1 = b))

/-- **Decoupled wire-PK `(ρ, b)` classical-ROM unlinkability game** (adversary runs against the
empty lazy random-oracle log `[]`). -/
noncomputable def unlinkRomSeededDecoupledGuessGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*} {M : ℕ}
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveSeededUnlinkabilityAdversary T Sample M) : PMF Bool :=
  (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst0 =>
    (mlwrRealDist (cfg.ofSeeded genMat) (M + 1)).bind fun inst1 =>
      (uniform Bool).bind fun b =>
        (((A.run (unlinkViewFromPair inst0 inst1 b)).runRandom []).map fun y => decide (y.1 = b))

/-- Exact equality between the `H_div`-first `queryDivTuple` execution and the pre-programmed
`unlinkDivInitLog` execution whenever `ms0 ≠ ms1`. -/
theorem unlinkRomSeededTrue_inner_eq_initLog {T : XiphosTypes}
    {Secret Matrix Sample : Type*} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveSeededUnlinkabilityAdversary T Sample M)
    (s0 s1 : Secret) (b : Bool) {ms0 ms1 : T.Seed} (hms : ms0 ≠ ms1) :
    ((queryDivTuple ms0 M divs.d0 >>= fun rho0 =>
      queryDivTuple ms1 M divs.d1 >>= fun rho1 =>
      .query .H_div (if b then ms1 else ms0, divs.dStar) fun rhoStar =>
        A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b) >>=
          fun b' => .pure (decide (b' = b))).runRandom []).map Prod.fst =
    (uniform (Fin M → T.Seed)).bind fun rho0 =>
      (uniform (Fin M → T.Seed)).bind fun rho1 =>
        (uniform T.Seed).bind fun rhoStar =>
          ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)).runRandom
            (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b)).map fun y => decide (y.1 = b) := by
  let log0 (rho0 : Fin M → T.Seed) : (xiphosOracleSpec T).Log :=
    (List.finRange M).map fun j => ⟨⟨.H_div, (ms0, divs.d0 j)⟩, rho0 j⟩
  have hnd0 (rho0 : Fin M → T.Seed) : (log0 rho0).NodupKeys := by
    change (log0 rho0).keys.Nodup; rw [List.keys, List.map_map]
    exact (List.nodup_finRange M).map fun i j h =>
      divs.d0_injective (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have hlog0_in (rho0 : Fin M → T.Seed) (j : Fin M) :
      (log0 rho0).dlookup ⟨.H_div, (ms0, divs.d0 j)⟩ = some (rho0 j) :=
    dlookup_of_mem_nodup (hnd0 rho0) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have hlog0_out (rho0 : Fin M → T.Seed) (x : (xiphosOracleSpec T).Query)
      (hx : ∀ j, x ≠ ⟨.H_div, (ms0, divs.d0 j)⟩) :
      (log0 rho0).dlookup x = ([] : (xiphosOracleSpec T).Log).dlookup x := by
    rw [List.dlookup_nil, List.dlookup_eq_none]
    intro hmem; rw [List.keys, List.map_map] at hmem
    obtain ⟨j, -, hj⟩ := List.mem_map.mp hmem
    exact hx j hj.symm
  rw [runRandom_queryDivTuple_fst_eq ms0 M divs.d0 divs.d0_injective []
    (fun _ => List.dlookup_nil _) _ log0 hlog0_in hlog0_out]
  simp only [PMF.map_bind]
  refine congrArg ((uniform (Fin M → T.Seed)).bind ·) (funext fun rho0 => ?_)
  let log1 (rho1 : Fin M → T.Seed) : (xiphosOracleSpec T).Log :=
    ((List.finRange M).map fun j => ⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩) ++ log0 rho0
  have hnd1_part (rho1 : Fin M → T.Seed) :
      (((List.finRange M).map fun j =>
        (⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩ :
          Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1))).NodupKeys := by
    change (((List.finRange M).map fun j =>
      (⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩ :
        Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1))).keys.Nodup
    rw [List.keys, List.map_map]
    exact (List.nodup_finRange M).map fun i j h =>
      divs.d1_injective (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have hms1_fresh (j : Fin M) : (log0 rho0).dlookup ⟨.H_div, (ms1, divs.d1 j)⟩ = none := by
    rw [hlog0_out rho0 _ fun k heq => hms.symm (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).1]
    exact List.dlookup_nil _
  have hlog1_in (rho1 : Fin M → T.Seed) (j : Fin M) :
      (log1 rho1).dlookup ⟨.H_div, (ms1, divs.d1 j)⟩ = some (rho1 j) := by
    have hmem : (⟨⟨.H_div, (ms1, divs.d1 j)⟩, rho1 j⟩ :
        Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1) ∈
        (List.finRange M).map fun i => ⟨⟨.H_div, (ms1, divs.d1 i)⟩, rho1 i⟩ :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    dsimp only [log1]; rw [List.dlookup_append]
    rw [dlookup_of_mem_nodup (hnd1_part rho1) hmem]; rfl
  have hlog1_out (rho1 : Fin M → T.Seed) (x : (xiphosOracleSpec T).Query)
      (hx : ∀ j, x ≠ ⟨.H_div, (ms1, divs.d1 j)⟩) :
      (log1 rho1).dlookup x = (log0 rho0).dlookup x := by
    have hnone : (((List.finRange M).map fun i =>
        (⟨⟨.H_div, (ms1, divs.d1 i)⟩, rho1 i⟩ :
          Σ y : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range y.1))).dlookup x = none := by
      rw [List.dlookup_eq_none]
      intro hmem; rw [List.keys, List.map_map] at hmem
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hmem
      exact hx j hj.symm
    dsimp only [log1]; rw [List.dlookup_append, hnone]; rfl
  rw [runRandom_queryDivTuple_fst_eq ms1 M divs.d1 divs.d1_injective (log0 rho0)
    hms1_fresh _ log1 hlog1_in hlog1_out]
  simp only [PMF.map_bind]
  refine congrArg ((uniform (Fin M → T.Seed)).bind ·) (funext fun rho1 => ?_)
  have hstar_fresh : (log1 rho1).dlookup ⟨.H_div, (if b then ms1 else ms0, divs.dStar)⟩ = none := by
    have hne1 : ∀ j : Fin M,
        (⟨.H_div, (if b then ms1 else ms0, divs.dStar)⟩ : (xiphosOracleSpec T).Query) ≠
          ⟨.H_div, (ms1, divs.d1 j)⟩ := fun j heq =>
      divs.dStar_ne_d1 j (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
    have hne0 : ∀ j : Fin M,
        (⟨.H_div, (if b then ms1 else ms0, divs.dStar)⟩ : (xiphosOracleSpec T).Query) ≠
          ⟨.H_div, (ms0, divs.d0 j)⟩ := fun j heq =>
      divs.dStar_ne_d0 j (Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
    rw [hlog1_out rho1 _ hne1, hlog0_out rho0 _ hne0]
    exact List.dlookup_nil _
  rw [runRandom_query_none (spec := xiphosOracleSpec T) (h := hstar_fresh), PMF.map_bind]
  refine congrArg ((uniform T.Seed).bind ·) (funext fun rhoStar => ?_)
  have hcongr :
      ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b) >>=
        fun b' => .pure (decide (b' = b))).runRandom
          (⟨⟨.H_div, (if b then ms1 else ms0, divs.dStar)⟩, rhoStar⟩ :: log1 rho1)).map Prod.fst =
      ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b) >>=
        fun b' => .pure (decide (b' = b))).runRandom
          (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b)).map Prod.fst := by
    refine runRandom_fst_congr _ fun x => ?_
    have ⟨hd0, hd1, hdS⟩ := unlinkDivInitLog_dlookup_eq divs hms rho0 rho1 rhoStar b
    by_cases hxS : x = ⟨.H_div, (if b then ms1 else ms0, divs.dStar)⟩
    · subst hxS; simp [hdS]
    · rw [dlookup_cons_ne' hxS]
      by_cases hx1 : ∃ j, x = ⟨.H_div, (ms1, divs.d1 j)⟩
      · obtain ⟨j, rfl⟩ := hx1; rw [hlog1_in rho1 j, hd1 j]
      · push Not at hx1; rw [hlog1_out rho1 x hx1]
        by_cases hx0 : ∃ j, x = ⟨.H_div, (ms0, divs.d0 j)⟩
        · obtain ⟨j, rfl⟩ := hx0; rw [hlog0_in rho0 j, hd0 j]
        · push Not at hx0
          rw [hlog0_out rho0 x hx0, List.dlookup_nil]
          have hnotBad : x ∉ unlinkBadKeys T ms0 ms1 ∨
              (x ∈ unlinkBadKeys T ms0 ms1 ∧
                (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b).dlookup x = none) := by
            by_cases hmem : x ∈ unlinkBadKeys T ms0 ms1
            · right; refine ⟨hmem, (List.dlookup_eq_none).mpr ?_⟩
              intro hk
              simp only [unlinkDivInitLog, List.keys_cons, List.keys_append, List.mem_cons,
                List.mem_append] at hk
              rcases hk with hEq | hL | hR
              · exact hxS hEq
              · rw [List.keys, List.map_map] at hL
                obtain ⟨j, -, hj⟩ := List.mem_map.mp hL; exact hx0 j hj.symm
              · rw [List.keys, List.map_map] at hR
                obtain ⟨j, -, hj⟩ := List.mem_map.mp hR; exact hx1 j hj.symm
            · exact Or.inl hmem
          rcases hnotBad with hn | ⟨_, hnone⟩
          · exact (unlinkDivInitLog_outside_badKeys divs ms0 ms1 rho0 rho1 rhoStar b x hn).symm
          · exact hnone.symm
  have hbind_runRandom (comp : MultiOracleComp (xiphosOracleSpec T) Bool)
      (log : (xiphosOracleSpec T).Log) :
      ((comp >>= fun b' => .pure (decide (b' = b))).runRandom log).map Prod.fst =
        (comp.runRandom log).map fun y => decide (y.1 = b) := by
    rw [runRandom_bind (spec := xiphosOracleSpec T), PMF.map_bind]
    simp only [MultiOracleComp.runRandom, pmf_map_pure]
    rfl
  simpa only [hbind_runRandom] using hcongr

/-- Helper: swap summation over a `PMF.bind`. -/
private theorem pmf_tsum_bind_mul {α β : Type*} (μ : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' b, (μ.bind k) b * f b = ∑' a, μ a * ∑' b, k a b * f b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

/-- **Adaptive `H_div` prefix-hit decoupling bound for the true `H_div`-first game.** Explicitly
bounds the `ms0 = ms1` equal-root collision event (probability `1 / |T.Seed|`) together with
adaptive `H_div` prefix hits (`2 * A.q .H_div / |T.Seed|`). -/
theorem unlink_seeded_true_decouple_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveSeededUnlinkabilityAdversary T Sample M)
    (s0 s1 : Secret) (b : Bool) :
    ((uniform T.Seed).bind fun ms0 => (uniform T.Seed).bind fun ms1 =>
      ((queryDivTuple ms0 M divs.d0 >>= fun rho0 =>
        queryDivTuple ms1 M divs.d1 >>= fun rho1 =>
        .query .H_div (if b then ms1 else ms0, divs.dStar) fun rhoStar =>
          A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b) >>=
            fun b' => .pure (decide (b' = b))).runRandom []).map Prod.fst) true ≤
    ((uniform (Fin M → T.Seed)).bind fun rho0 =>
      (uniform (Fin M → T.Seed)).bind fun rho1 =>
        (uniform T.Seed).bind fun rhoStar =>
          ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)).runRandom []).map
            fun y => decide (y.1 = b)) true +
    (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
  let P := (uniform T.Seed).bind fun ms0 =>
    (uniform T.Seed).bind fun ms1 => PMF.pure (ms0, ms1)
  let R := (uniform (Fin M → T.Seed)).bind fun rho0 =>
    (uniform (Fin M → T.Seed)).bind fun rho1 =>
      (uniform T.Seed).bind fun rhoStar => PMF.pure (rho0, rho1, rhoStar)
  let base (r : (Fin M → T.Seed) × (Fin M → T.Seed) × T.Seed) : ℝ≥0∞ :=
    (((A.run (seededViewOfRhos cfg genMat s0 s1 r.1 r.2.1 r.2.2 b)).runRandom []).map
      fun y => decide (y.1 = b)) true
  let badLog (ms0 ms1 : T.Seed) (r : (Fin M → T.Seed) × (Fin M → T.Seed) × T.Seed) : ℝ≥0∞ :=
    ((A.run (seededViewOfRhos cfg genMat s0 s1 r.1 r.2.1 r.2.2 b)).runRandom []).toOuterMeasure
      {y | ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys}
  have hR_sum (f : (Fin M → T.Seed) × (Fin M → T.Seed) × T.Seed → ℝ≥0∞) :
      ∑' r, R r * f r =
        ∑' rho0, (uniform (Fin M → T.Seed)) rho0 *
          ∑' rho1, (uniform (Fin M → T.Seed)) rho1 *
            ∑' rhoStar, (uniform T.Seed) rhoStar * f (rho0, rho1, rhoStar) := by
    dsimp only [R]
    rw [pmf_tsum_bind_mul]; refine tsum_congr fun rho0 => congrArg _ ?_
    rw [pmf_tsum_bind_mul]; refine tsum_congr fun rho1 => congrArg _ ?_
    rw [pmf_tsum_bind_mul]; refine tsum_congr fun rhoStar => congrArg _ ?_
    rw [tsum_eq_single (rho0, rho1, rhoStar)]
    · simp
    · intro x hx; simp [PMF.pure_apply, hx]
  have hbad_single (r : (Fin M → T.Seed) × (Fin M → T.Seed) × T.Seed) :
      ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 * badLog ms0 ms1 r ≤
        (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
    let view := seededViewOfRhos cfg genMat s0 s1 r.1 r.2.1 r.2.2 b
    let Q := (A.run view).runRandom []
    have hbad_log (log : (xiphosOracleSpec T).Log) :
        P.toOuterMeasure {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ log.keys} ≤
        (2 * (log.count .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
      let Sdiv : Set T.Seed := {ms | ∃ d, ⟨.H_div, (ms, d)⟩ ∈ log.keys}
      have hEq : P.toOuterMeasure {p | p.1 = p.2} = (Fintype.card T.Seed : ℝ≥0∞)⁻¹ := by
        simp_rw [P, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
        have hinner (ms0 : T.Seed) :
            ∑' ms1, (uniform T.Seed) ms1 *
              (@ite ℝ≥0∞ ((ms0, ms1) ∈ {p : T.Seed × T.Seed | p.1 = p.2})
                (Classical.propDecidable _) 1 0) = (Fintype.card T.Seed : ℝ≥0∞)⁻¹ := by
          rw [tsum_eq_single ms0]
          · simp [uniform_apply]
          · intro ms1 hne; simp [Ne.symm hne]
        exact (tsum_congr fun ms0 => congrArg ((uniform T.Seed) ms0 * ·) (hinner ms0)).trans
          (pmf_tsum_mul_const _ _)
      have h1 : P.toOuterMeasure {p | p.1 ∈ Sdiv} = (uniform T.Seed).toOuterMeasure Sdiv := by
        simp_rw [P, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
        rw [PMF.toOuterMeasure_apply]
        exact tsum_congr fun ms0 => by
          by_cases h : ms0 ∈ Sdiv
          · simp only [h, Set.mem_ofPred_eq, ↓reduceIte, mul_one, Set.indicator_of_mem]
            rw [(uniform T.Seed).tsum_coe, mul_one]
          · simp [h]
      have h2 : P.toOuterMeasure {p | p.2 ∈ Sdiv} = (uniform T.Seed).toOuterMeasure Sdiv := by
        simp_rw [P, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
        have hinner (ms0 : T.Seed) :
            ∑' ms1, (uniform T.Seed) ms1 *
              (@ite ℝ≥0∞ ((ms0, ms1) ∈ {p : T.Seed × T.Seed | p.2 ∈ Sdiv})
                (Classical.propDecidable _) 1 0) = (uniform T.Seed).toOuterMeasure Sdiv := by
          rw [PMF.toOuterMeasure_apply]
          exact tsum_congr fun ms1 => by by_cases h : ms1 ∈ Sdiv <;> simp [h]
        exact (tsum_congr fun ms0 => congrArg ((uniform T.Seed) ms0 * ·) (hinner ms0)).trans
          (pmf_tsum_mul_const _ _)
      calc P.toOuterMeasure _
          ≤ P.toOuterMeasure ({p | p.1 = p.2} ∪ ({p | p.1 ∈ Sdiv} ∪ {p | p.2 ∈ Sdiv})) :=
            P.toOuterMeasure.mono fun ⟨ms0, ms1⟩ h => h.elim Or.inl fun ⟨_, hK, hm⟩ =>
              Or.inr (hK.elim (fun ⟨d, hd⟩ => Or.inl ⟨d, hd ▸ hm⟩) (fun ⟨d, hd⟩ => Or.inr ⟨d, hd ▸ hm⟩))
        _ ≤ P.toOuterMeasure {p | p.1 = p.2} +
            (P.toOuterMeasure {p | p.1 ∈ Sdiv} + P.toOuterMeasure {p | p.2 ∈ Sdiv}) :=
            (pmf_toOuterMeasure_union_le ..).trans (add_le_add_right (pmf_toOuterMeasure_union_le ..) _)
        _ = (Fintype.card T.Seed : ℝ≥0∞)⁻¹ +
            2 * (Sdiv.ncard : ℝ≥0∞) / Fintype.card T.Seed := by
            rw [hEq, h1, h2, uniform_apply_set, ← ENNReal.add_div, ← two_mul]
        _ ≤ (2 * (log.count .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
            rw [show (Fintype.card T.Seed : ℝ≥0∞)⁻¹ = 1 / Fintype.card T.Seed by rw [one_div],
              add_comm, ← ENNReal.add_div]
            gcongr; exact_mod_cast ncard_divSeeds_le log
    calc ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 * badLog ms0 ms1 r
        = ∑' y, Q y * P.toOuterMeasure
            {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys} := by
          simp_rw [badLog, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          trans ∑' ms0, ∑' y, ∑' ms1, (uniform T.Seed) ms0 * ((uniform T.Seed) ms1 *
              {y | ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys}.indicator Q y)
          · exact tsum_congr fun _ => ENNReal.tsum_comm
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun y => ?_
          rw [show (∑' i : T.Seed × T.Seed,
                Q y * {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys}.indicator P i) =
              Q y * P.toOuterMeasure {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys} by
            rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]]
          rw [show P.toOuterMeasure {p | p.1 = p.2 ∨ ∃ x ∈ unlinkBadKeys T p.1 p.2, x ∈ y.2.keys} =
              ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
                (@ite ℝ≥0∞ (ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys)
                  (Classical.propDecidable _) 1 0) by
            simp only [P, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]; rfl]
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun ms0 => ?_
          rw [← mul_assoc, mul_comm (Q y) ((uniform T.Seed) ms0), mul_assoc,
            ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ms1 => ?_
          classical
          by_cases h : ms0 = ms1 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms1, x ∈ y.2.keys
          · rw [Set.indicator_apply, ite_eq_left h]; dsimp only [Set.mem_ofPred_eq]; rw [ite_eq_left h]; ring
          · rw [Set.indicator_apply, ite_eq_right h]; dsimp only [Set.mem_ofPred_eq]; rw [ite_eq_right h]; ring
      _ ≤ ∑' y, Q y * ((2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed) :=
          ENNReal.tsum_le_tsum fun y => by
            by_cases hy : y ∈ Q.support
            · have hcnt : y.2.count .H_div ≤ A.q .H_div := by
                simpa [OracleSpec.Log.count] using
                  runRandom_log_count_le (A.queryBound view) hy .H_div
              exact mul_le_mul_right ((hbad_log y.2).trans (by gcongr)) _
            · simp [show Q y = 0 by simpa [PMF.mem_support_iff] using hy]
      _ = _ := pmf_tsum_mul_const _ _
  have hpoint (ms0 ms1 : T.Seed) :
      (((queryDivTuple ms0 M divs.d0 >>= fun rho0 =>
          queryDivTuple ms1 M divs.d1 >>= fun rho1 =>
          .query .H_div (if b then ms1 else ms0, divs.dStar) fun rhoStar =>
            A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b) >>=
              fun b' => .pure (decide (b' = b))).runRandom []).map Prod.fst) true ≤
      ∑' r, R r * (base r + badLog ms0 ms1 r) := by
    by_cases hms : ms0 = ms1
    · subst hms
      calc _ ≤ 1 := PMF.coe_le_one _ _
        _ = ∑' r, R r * 1 := by simp_rw [mul_one]; exact R.tsum_coe.symm
        _ ≤ ∑' r, R r * (base r + badLog ms0 ms0 r) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul_right (by
            have h1 : badLog ms0 ms0 r = 1 := by
              have hu : ({y : Bool × (xiphosOracleSpec T).Log |
                  ms0 = ms0 ∨ ∃ x ∈ unlinkBadKeys T ms0 ms0, x ∈ y.2.keys}) = Set.univ := by
                ext y; simp
              dsimp only [badLog]; rw [hu, PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
            rw [h1]; exact le_add_self) _
    · rw [unlinkRomSeededTrue_inner_eq_initLog divs cfg genMat A s0 s1 b hms]
      simp_rw [PMF.bind_apply]
      have hconv (p : PMF (Bool × (xiphosOracleSpec T).Log)) :
          (p.map fun y => decide (y.1 = b)) true = p.toOuterMeasure {y | y.1 ∈ ({b} : Set Bool)} := by
        rw [← pmf_toOuterMeasure_eq_map_true p (fun y => decide (y.1 = b))]
        congr 1; ext y; simp
      have hstep (rho0 rho1 : Fin M → T.Seed) (rhoStar : T.Seed) :
          ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)).runRandom
            (unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b) |>.map
              fun y => decide (y.1 = b)) true ≤
          base (rho0, rho1, rhoStar) + badLog ms0 ms1 (rho0, rho1, rhoStar) := by
        rw [hconv]
        refine (runRandom_identical_until_bad_le
          (A := A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b))
          (K := unlinkBadKeys T ms0 ms1)
          (log₀ := unlinkDivInitLog divs ms0 ms1 rho0 rho1 rhoStar b) (log₁ := [])
          (fun x hx => by
            simp [unlinkDivInitLog_outside_badKeys divs ms0 ms1 rho0 rho1 rhoStar b x hx])
          {b}).1.trans ?_
        rw [← hconv]
        exact add_le_add_right
          (((A.run _).runRandom []).toOuterMeasure.mono fun _ hy => Or.inr hy) _
      calc ∑' rho0, (uniform (Fin M → T.Seed)) rho0 *
              ∑' rho1, (uniform (Fin M → T.Seed)) rho1 *
                ∑' rhoStar, (uniform T.Seed) rhoStar * _
          ≤ ∑' rho0, (uniform (Fin M → T.Seed)) rho0 *
              ∑' rho1, (uniform (Fin M → T.Seed)) rho1 *
                ∑' rhoStar, (uniform T.Seed) rhoStar *
                  (base (rho0, rho1, rhoStar) + badLog ms0 ms1 (rho0, rho1, rhoStar)) :=
            ENNReal.tsum_le_tsum fun rho0 => mul_le_mul_right
              (ENNReal.tsum_le_tsum fun rho1 => mul_le_mul_right
                (ENNReal.tsum_le_tsum fun rhoStar => mul_le_mul_right
                  (hstep rho0 rho1 rhoStar) _) _) _
        _ = ∑' r, R r * (base r + badLog ms0 ms1 r) :=
            (hR_sum fun r => base r + badLog ms0 ms1 r).symm
  rw [PMF.bind_apply]
  simp_rw [PMF.bind_apply]
  calc ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 * _
      ≤ ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 *
          ∑' r, R r * (base r + badLog ms0 ms1 r) :=
        ENNReal.tsum_le_tsum fun ms0 => mul_le_mul_right
          (ENNReal.tsum_le_tsum fun ms1 => mul_le_mul_right (hpoint ms0 ms1) _) _
    _ = ∑' r, R r * (base r +
          ∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 * badLog ms0 ms1 r) := by
        have hrew (ms0 ms1 : T.Seed) :
            ∑' r, R r * (base r + badLog ms0 ms1 r) =
              (∑' r, R r * base r) + ∑' r, R r * badLog ms0 ms1 r := by
          simp_rw [mul_add]; exact ENNReal.tsum_add
        simp_rw [hrew, mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
        simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
        trans (∑' r, R r * base r) + ∑' r, R r *
            (∑' ms0, (uniform T.Seed) ms0 * ∑' ms1, (uniform T.Seed) ms1 * badLog ms0 ms1 r)
        · congr 1
          simp_rw [← ENNReal.tsum_mul_left]
          trans ∑' ms0, ∑' r, ∑' ms1,
              (uniform T.Seed) ms0 * ((uniform T.Seed) ms1 * (R r * badLog ms0 ms1 r))
          · exact tsum_congr fun _ => ENNReal.tsum_comm
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun r => tsum_congr fun ms0 => tsum_congr fun ms1 => by ring
        · rfl
    _ ≤ ∑' r, R r * (base r + (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed) :=
        ENNReal.tsum_le_tsum fun r => mul_le_mul_right (add_le_add_right (hbad_single r) _) _
    _ = (∑' r, R r * base r) + (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
        simp_rw [mul_add]; rw [ENNReal.tsum_add, pmf_tsum_mul_const]
    _ = _ := by
        congr 1; exact hR_sum base

/-- **Wire public-key `(ρ, b)` adaptive classical-ROM `M`-key unlinkability theorem (CF-06/CF-10).**
In the true `H_div`-first game `unlinkRomSeededTrueGuessGame`, the adversary receives the exact
transmitted public-key pairs `(ρ, b)` (matching `kopisEncodePk`), equal-root collisions `ms0 = ms1`
are handled faithfully via the shared lazy random oracle and bounded by `1 / |T.Seed|`, and the
advantage reduces to two one-shot `(M + 1)`-block **seeded** Decision-MLWR advantages over
`cfg.ofSeeded genMat` (the exact hardness assumption when `ρ` is public on the wire) plus
`(2 * A.q .H_div + 1) / |T.Seed|`. -/
theorem adaptive_seeded_unlinkability_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveSeededUnlinkabilityAdversary T Sample M) :
    (unlinkRomSeededTrueGuessGame divs cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist0 (cfg.ofSeeded genMat) M A.toPlain) +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist1 T.Seed Sample M A.toPlain) +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed := by
  let B : ℝ≥0∞ := (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed
  have hdec : (unlinkRomSeededTrueGuessGame divs cfg genMat A) true ≤
      (unlinkRomSeededDecoupledGuessGame cfg genMat A) true + B := by
    have hrew_dec :
        unlinkRomSeededDecoupledGuessGame cfg genMat A =
        cfg.secretDist.bind fun s0 =>
          cfg.secretDist.bind fun s1 =>
            (uniform Bool).bind fun b =>
              (uniform (Fin M → T.Seed)).bind fun rho0 =>
                (uniform (Fin M → T.Seed)).bind fun rho1 =>
                  (uniform T.Seed).bind fun rhoStar =>
                    ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)).runRandom []).map
                      fun y => decide (y.1 = b) := by
      unfold unlinkRomSeededDecoupledGuessGame mlwrRealDist
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, MLWRConfig.ofSeeded]
      refine congrArg (cfg.secretDist.bind ·) (funext fun s0 => ?_)
      rw [PMF.bind_comm]
      refine congrArg (cfg.secretDist.bind ·) (funext fun s1 => ?_)
      conv_lhs => arg 2; ext r0; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine congrArg ((uniform Bool).bind ·) (funext fun b => ?_)
      have hfactor : ∀ (g : (Fin M → T.Seed) → (Fin M → T.Seed) → T.Seed → PMF Bool),
          ((uniform (Fin (M + 1) → T.Seed)).bind fun r0 =>
            (uniform (Fin (M + 1) → T.Seed)).bind fun r1 =>
              g (Fin.init r0) (Fin.init r1) (if b then r1 (Fin.last M) else r0 (Fin.last M))) =
          (uniform (Fin M → T.Seed)).bind fun rho0 =>
            (uniform (Fin M → T.Seed)).bind fun rho1 =>
              (uniform T.Seed).bind fun rhoStar => g rho0 rho1 rhoStar := by
        intro g
        cases b
        · have h0 := congrArg (·.bind fun p0 : (Fin M → T.Seed) × T.Seed =>
              (uniform (Fin (M + 1) → T.Seed)).bind fun r1 => g p0.1 (Fin.init r1) p0.2)
            (uniform_fin_succ_split (M := M) (α := T.Seed))
          simp only [PMF.bind_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte,
            PMF.bind_bind] at h0 ⊢
          rw [h0]
          refine congrArg ((uniform (Fin M → T.Seed)).bind ·) (funext fun rho0 => ?_)
          rw [PMF.bind_comm]
          have h1 := congrArg (·.bind fun rho1 =>
              (uniform T.Seed).bind fun rhoStar => g rho0 rho1 rhoStar)
            (uniform_fin_init (M := M) (α := T.Seed))
          simpa only [PMF.bind_map, Function.comp_def] using h1
        · have h0 := congrArg (·.bind fun rho0 =>
              (uniform (Fin (M + 1) → T.Seed)).bind fun r1 =>
                g rho0 (Fin.init r1) (r1 (Fin.last M)))
            (uniform_fin_init (M := M) (α := T.Seed))
          simp only [PMF.bind_map, Function.comp_def, ↓reduceIte] at h0 ⊢
          rw [h0]
          refine congrArg ((uniform (Fin M → T.Seed)).bind ·) (funext fun rho0 => ?_)
          have h1 := congrArg (·.bind fun p1 : (Fin M → T.Seed) × T.Seed => g rho0 p1.1 p1.2)
            (uniform_fin_succ_split (M := M) (α := T.Seed))
          simpa only [PMF.bind_map, Function.comp_def, PMF.bind_bind] using h1
      refine (hfactor fun rho0 rho1 rhoStar =>
        ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)).runRandom []).map
          fun y => decide (y.1 = b)).symm ▸ ?_
      congr 1; funext r0; congr 1; funext r1; cases b <;> rfl
    unfold unlinkRomSeededTrueGuessGame
    rw [hrew_dec]
    simp_rw [PMF.bind_apply]
    have havg3 :
        ∑' s0, cfg.secretDist s0 * ∑' s1, cfg.secretDist s1 * ∑' b, (uniform Bool) b *
          (((uniform (Fin M → T.Seed)).bind fun rho0 =>
            (uniform (Fin M → T.Seed)).bind fun rho1 =>
              (uniform T.Seed).bind fun rhoStar =>
                ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)).runRandom []).map
                  fun y => decide (y.1 = b)) true + B) =
        ∑' s0, cfg.secretDist s0 * ∑' s1, cfg.secretDist s1 * ∑' b, (uniform Bool) b *
          ((uniform (Fin M → T.Seed)).bind fun rho0 =>
            (uniform (Fin M → T.Seed)).bind fun rho1 =>
              (uniform T.Seed).bind fun rhoStar =>
                ((A.run (seededViewOfRhos cfg genMat s0 s1 rho0 rho1 rhoStar b)).runRandom []).map
                  fun y => decide (y.1 = b)) true + B := by
      simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
      simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
      simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
    exact (ENNReal.tsum_le_tsum fun s0 => mul_le_mul_right
      (ENNReal.tsum_le_tsum fun s1 => mul_le_mul_right
        (ENNReal.tsum_le_tsum fun b => mul_le_mul_right
          (unlink_seeded_true_decouple_prob_le divs cfg genMat A s0 s1 b) _) _) _).trans_eq havg3
  have hEq : unlinkRomSeededDecoupledGuessGame cfg genMat A =
      unlinkGuessGame (cfg.ofSeeded genMat) M A.toPlain := by
    unfold unlinkRomSeededDecoupledGuessGame unlinkGuessGame
    refine congrArg _ (funext fun inst0 => congrArg _ (funext fun inst1 =>
      congrArg _ (funext fun b => ?_)))
    simp [AdaptiveSeededUnlinkabilityAdversary.toPlain, PMF.map_comp, Function.comp_def]
  have hbase : (unlinkRomSeededDecoupledGuessGame cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist0 (cfg.ofSeeded genMat) M A.toPlain) +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1) (unlinkDist1 T.Seed Sample M A.toPlain) := by
    rw [hEq]; exact diversified_pk_unlinkability_prob_le (cfg.ofSeeded genMat) M A.toPlain
  exact hdec.trans (add_le_add_left hbase _)

end Xiphos.Security
