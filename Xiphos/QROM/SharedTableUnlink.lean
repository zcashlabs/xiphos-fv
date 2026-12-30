module

public import Xiphos.QROM.InteractiveQROM

@[expose] public section

/-!
# Shared-Table QROM Unlinkability with Collisions and Table Averaging

Models wire public-key `(ρ, b)` interactive 7-oracle QROM diversified public-key unlinkability
using a single uniformly sampled table family `tables : XiphosOracleTable T m` across all seven
oracles, including on equal master seeds `ms0 = ms1`.

## Endpoints

* `SharedTableUnlinkEnv.probQromGuessSharedTable`: true shared-table guessing probability where
  both wallets read `rho_i d = toSeedEquiv (tables .H_div (ms_i, d))` and collisions `ms0 = ms1`
  are scored normally rather than discarded as `0`.
* `probQromGuessSharedTableFixedBase_le`: fixed-`baseTables` bound dominating the shared-table
  collision behavior by `probQromGuessWithBad A 1` and reusing `unlink_seeded_coll_step_le` and
  `xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le` once each (keeping coefficient `1`
  on `(Fintype.card T.Seed : ℝ)⁻¹`).
* `xiphos_shared_table_qrom_unlinkability_avg_prob_le`: uniform average over all seven tables
  `baseTables`, retaining the exact averaged seeded Decision-MLWR terms (no silent supremum).
* `xiphos_shared_table_qrom_unlinkability_exists_worst_base_le`: finite-maximum corollary naming
  a single worst-case fixed table `baseTables`.
* `xiphos_shared_table_qrom_unlinkability_prob_le`: single-reduction theorem moving the uniform
  table draw inside `unlinkSharedTableMlwrAdv` before applying `unlinkGuessGame_toReal_le`.
* `SharedTableWitness`: concrete `Seed = Div = Bool` witness showing wallet agreement on
  `ms0 = ms1` (unlike `oracle01`), positive diagonal mass `1 / 4`, and `probQromGuessNoColl <
  probQromGuessSharedTable`.

## Proof route

1. Split `XiphosOracleTable T m` into the programmed `H_div` row(s) and the remaining entries so
   averaging `oracle01` over `(baseTables, rho0, rho1)` equals averaging uniformly over `tables`
   for both `ms0 ≠ ms1` and `ms0 = ms1` (*proven*, `probQromGuessSharedTable_eq_avg_fixedBase`).
2. Dominate each fixed-base term by `probQromGuessWithBad A 1` because `guessCorrectProb ≤ 1` on
   `ms0 = ms1` and matches `oracle01` on `ms0 ≠ ms1` (*proven*,
   `probQromGuessSharedTableFixedBase_le_withBad_one`).
3. Apply `unlink_seeded_coll_step_le` and the raw seeded bound once per `baseTables`, then average
   uniformly (*proven*, `xiphos_shared_table_qrom_unlinkability_avg_prob_le`), or pull the uniform
   table draw into `unlinkSharedTableMlwrAdv` before invoking `unlinkGuessGame_toReal_le`
   (*proven*, `xiphos_shared_table_qrom_unlinkability_prob_le`).

## Assumptions and cost notes

* The query-count-only `InteractiveSeededUnlinkQAdv` interface fixes the oracle schedule `sched`
  before the public view and does not charge classical table-simulation time.
* In `xiphos_shared_table_qrom_unlinkability_avg_prob_le`, each fixed-`baseTables` distinguisher
  hard-codes a full 7-oracle table `baseTables` and runs `A` once; the averaged advantage cannot
  be collapsed into a single uniform-table distinguisher via the triangle inequality because the
  sign of `real - uniform` can vary with `baseTables`.
* In `xiphos_shared_table_qrom_unlinkability_prob_le`, the single reduction
  `unlinkSharedTableMlwrAdv` avoids non-uniform table fixing by sampling a full random 7-oracle
  table internally (domain-size work; classical lazy sampling collapses quantum superpositions,
  so polynomial-time quantum simulation requires `2q`-wise independent polynomials or
  compressed-oracle tables), and still runs `A` once.
* Seeded Decision-MLWR hardness over `E.cfg.ofSeeded E.genMat` remains a residual assumption.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security

/-! ## Shared-table unlinkability experiment -/

/-- Full 7-oracle bit-vector random-oracle table family for Xiphos with `m`-bit outputs. -/
abbrev XiphosOracleTable (T : XiphosTypes) (m : ℕ) :=
  MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

/-- Environment for the shared-table wire public-key `(ρ, b)` interactive 7-oracle QROM
unlinkability game, with no fixed `baseTables` field. -/
structure SharedTableUnlinkEnv (T : XiphosTypes) (Secret Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M m : ℕ) where
  /-- Base MLWR configuration for diversified public keys. -/
  cfg : MLWRConfig Secret Matrix Sample
  /-- Valid diversifier tuple (`d0`, `d1`, and fresh `dStar`). -/
  divs : UnlinkabilityDiversifiers T.Div M
  /-- Matrix expansion map `genMat : T.Seed → Matrix`. -/
  genMat : T.Seed → Matrix
  /-- Equivalence decoding `H_div` bit-vector outputs to `T.Seed`. -/
  toSeedEquiv : BitVec m ≃ T.Seed

/-- Finite-table resampling identity: replacing the second coordinate of a uniform pair with an
independent uniform draw preserves the average over `R × H`. -/
private theorem avg_replace_snd {R H : Type*} [Fintype R] [Fintype H] [Nonempty R] [Nonempty H]
    (f : R × H → ℝ) :
    (∑ p : R × H, ∑ h : H, f (p.1, h) / (Fintype.card H : ℝ)) /
      (Fintype.card (R × H) : ℝ) =
    (∑ p : R × H, f p) / (Fintype.card (R × H) : ℝ) := by
  have hpos : (Fintype.card H : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  refine congrArg (· / (Fintype.card (R × H) : ℝ)) ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  exact mul_div_cancel₀ _ hpos

section SharedTableAssembly

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [DecidableEq T.Div]
  [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype Secret]
  {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : SharedTableUnlinkEnv T Secret Matrix Sample M m)
  (A : InteractiveSeededUnlinkQAdv T Sample M m W)

/-- Instantiate a fixed-table `InteractiveSeededUnlinkEnv` from `E` and `baseTables`. -/
def SharedTableUnlinkEnv.withBase (baseTables : XiphosOracleTable T m) :
    InteractiveSeededUnlinkEnv T Secret Matrix Sample M m where
  cfg := E.cfg
  divs := E.divs
  genMat := E.genMat
  toSeedEquiv := E.toSeedEquiv
  baseTables := baseTables

/-- Diversified matrix-seed map induced by row `ms` of the shared `H_div` table. -/
def SharedTableUnlinkEnv.rhoOfTable (tables : XiphosOracleTable T m) (ms : T.Seed) :
    T.Div → T.Seed :=
  fun d => E.toSeedEquiv (tables .H_div (ms, d))

omit [DecidableEq T.Div] [Fintype Secret] in
/-- On equal master seeds `ms0 = ms1`, both wallets derive the exact same diversified seed map
from a shared table. -/
theorem SharedTableUnlinkEnv.rhoOfTable_eq_on_collision
    (tables : XiphosOracleTable T m) {ms0 ms1 : T.Seed} (heq : ms0 = ms1) :
    E.rhoOfTable tables ms0 = E.rhoOfTable tables ms1 := by
  subst heq; rfl

/-- Build the wire public-key `(ρ, b)` view for master seeds `ms0, ms1` directly from one shared
7-oracle table `tables`. -/
def SharedTableUnlinkEnv.viewOfTable (s0 s1 : Secret) (tables : XiphosOracleTable T m)
    (ms0 ms1 : T.Seed) (b : Bool) : UnlinkabilityView T.Seed Sample M :=
  unlinkViewFromPair
    (fun j => E.rhoOfTable tables ms0 (divVec0 E.divs j),
      fun j => E.cfg.roundProd (E.genMat (E.rhoOfTable tables ms0 (divVec0 E.divs j))) s0)
    (fun j => E.rhoOfTable tables ms1 (divVec1 E.divs j),
      fun j => E.cfg.roundProd (E.genMat (E.rhoOfTable tables ms1 (divVec1 E.divs j))) s1)
    b

omit [DecidableEq T.Div] [Fintype Secret] in
/-- `viewOfTable` agrees definitionally with `(E.withBase baseTables).viewOfRho` applied to the
two rows read from `tables`. -/
theorem SharedTableUnlinkEnv.viewOfTable_eq_viewOfRho (baseTables tables : XiphosOracleTable T m)
    (s0 s1 : Secret) (ms0 ms1 : T.Seed) (b : Bool) :
    E.viewOfTable s0 s1 tables ms0 ms1 b =
      (E.withBase baseTables).viewOfRho s0 s1
        (E.rhoOfTable tables ms0) (E.rhoOfTable tables ms1) b := rfl

/-- True shared-table wire-PK `(ρ, b)` interactive 7-oracle QROM unlinkability guessing
probability. Samples a single `tables` uniformly across all seven oracles, derives both wallets'
seeds from `tables .H_div`, and scores `ms0 = ms1` normally without discarding collisions. -/
noncomputable def SharedTableUnlinkEnv.probQromGuessSharedTable : ℝ :=
  letI := T.fintypeSeed; letI := T.nonemptySeed
  ∑ s0 : Secret, (E.cfg.secretDist s0).toReal *
    ∑ s1 : Secret, (E.cfg.secretDist s1).toReal *
      ∑ b : Bool, (uniform Bool b).toReal *
        (∑ tables : XiphosOracleTable T m,
          (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
            A.guessCorrectProb tables (E.viewOfTable s0 s1 tables ms0 ms1 b) b) /
              (Fintype.card T.Seed : ℝ)) /
            (Fintype.card T.Seed : ℝ)) /
          (Fintype.card (XiphosOracleTable T m) : ℝ)

/-- Off-diagonal (`ms0 ≠ ms1`) contribution to `probQromGuessSharedTable`. -/
noncomputable def SharedTableUnlinkEnv.probQromGuessSharedTableOffDiag : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed; letI := T.nonemptySeed
  ∑ s0 : Secret, (E.cfg.secretDist s0).toReal *
    ∑ s1 : Secret, (E.cfg.secretDist s1).toReal *
      ∑ b : Bool, (uniform Bool b).toReal *
        (∑ tables : XiphosOracleTable T m,
          (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
            if ms0 = ms1 then (0 : ℝ)
            else A.guessCorrectProb tables (E.viewOfTable s0 s1 tables ms0 ms1 b) b) /
              (Fintype.card T.Seed : ℝ)) /
            (Fintype.card T.Seed : ℝ)) /
          (Fintype.card (XiphosOracleTable T m) : ℝ)

/-- Diagonal (`ms0 = ms1`) contribution to `probQromGuessSharedTable`. -/
noncomputable def SharedTableUnlinkEnv.probQromGuessSharedTableDiag : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed; letI := T.nonemptySeed
  ∑ s0 : Secret, (E.cfg.secretDist s0).toReal *
    ∑ s1 : Secret, (E.cfg.secretDist s1).toReal *
      ∑ b : Bool, (uniform Bool b).toReal *
        (∑ tables : XiphosOracleTable T m,
          (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
            if ms0 = ms1
            then A.guessCorrectProb tables (E.viewOfTable s0 s1 tables ms0 ms1 b) b
            else 0) /
              (Fintype.card T.Seed : ℝ)) /
            (Fintype.card T.Seed : ℝ)) /
          (Fintype.card (XiphosOracleTable T m) : ℝ)

omit [DecidableEq T.Div] in
/-- `probQromGuessSharedTable` decomposes exactly into its off-diagonal (`ms0 ≠ ms1`) and
diagonal (`ms0 = ms1`) contributions. -/
theorem SharedTableUnlinkEnv.probQromGuessSharedTable_eq_offDiag_add_diag :
    E.probQromGuessSharedTable A =
      E.probQromGuessSharedTableOffDiag A + E.probQromGuessSharedTableDiag A := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  unfold probQromGuessSharedTable probQromGuessSharedTableOffDiag probQromGuessSharedTableDiag
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s0 _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((E.cfg.secretDist s0).toReal * ·) (Finset.sum_congr rfl fun s1 _ => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((E.cfg.secretDist s1).toReal * ·) (Finset.sum_congr rfl fun b _ => ?_)
  rw [← add_div, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (congrArg ((uniform Bool b).toReal * ·)
    (Finset.sum_congr rfl fun tables _ => ?_))
  rw [← add_div, ← Finset.sum_add_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ms1 _ => ?_)
  rw [← add_div, ← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun ms0 _ => by split_ifs <;> ring)

/-- Fixed-`baseTables` shared-table guessing probability: programs `ms0` and `ms1` via
`oracle01` (wallet `0` taking priority on `ms0 = ms1`) and derives both wallets' view seeds from
that same programmed table `H` even on equality. -/
noncomputable def SharedTableUnlinkEnv.probQromGuessSharedTableFixedBase
    (baseTables : XiphosOracleTable T m) : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  (E.withBase baseTables).expectParams fun s0 s1 rho0 rho1 b =>
    (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
      let H := mergeTables .H_div (dropOracle baseTables .H_div)
        ((E.withBase baseTables).oracle01 ms1 ms0 rho1 rho0)
      A.guessCorrectProb H (E.viewOfTable s0 s1 H ms0 ms1 b) b) /
        (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)

/-- Programmed 7-oracle table obtained by updating `baseTables` on `H_div` via `oracle01`. -/
private def programTable01 (baseTables : XiphosOracleTable T m)
    (ms1 ms0 : T.Seed) (rho1 rho0 : T.Div → T.Seed) : XiphosOracleTable T m :=
  mergeTables .H_div (dropOracle baseTables .H_div)
    ((E.withBase baseTables).oracle01 ms1 ms0 rho1 rho0)

/-- Split a full 7-oracle table into everything outside one `H_div` row `ms0` and that row. -/
private def tableSplit1 (ms0 : T.Seed) :
    XiphosOracleTable T m ≃
      (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_div ×
        ({ms : T.Seed // ms ≠ ms0} → T.Div → BitVec m)) ×
      (T.Div → BitVec m) := by
  letI := T.decEqSeed
  exact
    (tablesSplitEquiv (xiphosQDom T) (fun _ => m) .H_div).trans
      ((Equiv.prodCongr (Equiv.refl _)
          ((Equiv.curry T.Seed T.Div (BitVec m)).trans
            (Equiv.piEquivPiSubtypeProd (fun ms : T.Seed => ms = ms0)
              (fun _ => T.Div → BitVec m)))).trans
        { toFun := fun p => ((p.1, p.2.2), p.2.1 ⟨ms0, rfl⟩)
          invFun := fun q => (q.1.1, (fun _ => q.2, q.1.2))
          left_inv := fun ⟨_, f, _⟩ => Prod.ext rfl (Prod.ext (funext fun ⟨_, h⟩ => by
            subst h; rfl) rfl)
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl })

/-- Split a full 7-oracle table into everything outside two distinct `H_div` rows `(ms0, ms1)` and
the pair of those two rows. -/
private def tableSplit2 {ms0 ms1 : T.Seed} (hne : ms0 ≠ ms1) :
    XiphosOracleTable T m ≃
      (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_div ×
        ({ms : T.Seed // ms ≠ ms0 ∧ ms ≠ ms1} → T.Div → BitVec m)) ×
      ((T.Div → BitVec m) × (T.Div → BitVec m)) := by
  letI := T.decEqSeed
  let e1 := tableSplit1 (T := T) (m := m) ms0
  let p1 : {ms : T.Seed // ms ≠ ms0} := ⟨ms1, hne.symm⟩
  let eRow : ({ms : T.Seed // ms ≠ ms0} → T.Div → BitVec m) ≃
      ({ms : T.Seed // ms ≠ ms0 ∧ ms ≠ ms1} → T.Div → BitVec m) × (T.Div → BitVec m) :=
    (Equiv.piEquivPiSubtypeProd (fun x : {ms : T.Seed // ms ≠ ms0} => x = p1)
      (fun _ => T.Div → BitVec m)).trans
      { toFun := fun q => (fun x => q.2 ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩,
          q.1 ⟨p1, rfl⟩)
        invFun := fun r => (fun _ => r.2,
          fun x => r.1 ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩)
        left_inv := fun ⟨f, _⟩ => Prod.ext (funext fun ⟨_, h⟩ => by subst h; rfl) rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  exact e1.trans
    { toFun := fun t => ((t.1.1, (eRow t.1.2).1), (t.2, (eRow t.1.2).2))
      invFun := fun u => ((u.1.1, eRow.symm (u.1.2, u.2.2)), u.2.1)
      left_inv := fun ⟨⟨_, g⟩, _⟩ => Prod.ext (Prod.ext rfl (eRow.symm_apply_apply g)) rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp }

omit [Fintype Secret] in
/-- Averaging `programTable01` over uniform `(baseTables, rho0, rho1)` yields the exact uniform
average over all 7-oracle tables `tables`, on both `ms0 ≠ ms1` and `ms0 = ms1`. -/
private theorem avg_program01_eq_avg_tables (ms1 ms0 : T.Seed)
    (F : XiphosOracleTable T m → ℝ) :
    letI := T.fintypeSeed; letI := T.nonemptySeed
    (∑ baseTables : XiphosOracleTable T m,
      ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
        ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
          F (programTable01 E baseTables ms1 ms0 rho1 rho0)) /
      (Fintype.card (XiphosOracleTable T m) : ℝ) =
    (∑ tables : XiphosOracleTable T m, F tables) /
      (Fintype.card (XiphosOracleTable T m) : ℝ) := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  let eRow : (T.Div → T.Seed) ≃ (T.Div → BitVec m) :=
    Equiv.arrowCongr (Equiv.refl T.Div) E.toSeedEquiv.symm
  have hunif (rho : T.Div → T.Seed) :
      (uniform (T.Div → T.Seed) rho).toReal = (Fintype.card (T.Div → BitVec m) : ℝ)⁻¹ := by
    rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_congr eRow]
  by_cases heq : ms0 = ms1
  · subst heq
    let e := tableSplit1 (T := T) (m := m) ms0
    have hprog (base : XiphosOracleTable T m) (rho0 rho1 : T.Div → T.Seed) :
        programTable01 E base ms0 ms0 rho1 rho0 = e.symm ((e base).1, eRow rho0) := by
      apply e.injective; rw [e.apply_symm_apply]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · funext ⟨j, hj⟩
        simp [e, tableSplit1, programTable01, tablesSplitEquiv, dropOracle_mergeTables, dropOracle]
      · funext ⟨ms, hms⟩; funext d
        simp [e, tableSplit1, programTable01, tablesSplitEquiv, SharedTableUnlinkEnv.withBase,
          InteractiveSeededUnlinkEnv.oracle01, InteractiveSeededUnlinkEnv.oracle1, hms]
      · funext d
        simp [e, tableSplit1, programTable01, tablesSplitEquiv, SharedTableUnlinkEnv.withBase,
          InteractiveSeededUnlinkEnv.oracle01, eRow]
    have hcollapse : ∀ base : XiphosOracleTable T m,
        ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
          ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
            F (programTable01 E base ms0 ms0 rho1 rho0) =
        ∑ h : T.Div → BitVec m, F (e.symm ((e base).1, h)) /
          (Fintype.card (T.Div → BitVec m) : ℝ) := fun base => by
      simp_rw [hprog base, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul, hunif,
        show ∀ x y : ℝ, x⁻¹ * y = y / x from fun x y => by rw [div_eq_inv_mul]]
      exact Fintype.sum_equiv eRow _ _ fun _ => rfl
    simp_rw [hcollapse]
    rw [Fintype.card_congr e]
    have hlhs : (∑ base : XiphosOracleTable T m,
          ∑ h : T.Div → BitVec m, F (e.symm ((e base).1, h)) /
            (Fintype.card (T.Div → BitVec m) : ℝ)) =
        ∑ p : (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_div ×
            ({ms : T.Seed // ms ≠ ms0} → T.Div → BitVec m)) × (T.Div → BitVec m),
          ∑ h : T.Div → BitVec m, F (e.symm (p.1, h)) /
            (Fintype.card (T.Div → BitVec m) : ℝ) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    have hrhs : (∑ tables : XiphosOracleTable T m, F tables) = ∑ p, F (e.symm p) :=
      Fintype.sum_equiv e _ _ fun _ => by simp
    rw [hlhs, hrhs]
    exact avg_replace_snd (fun p => F (e.symm p))
  · let e := tableSplit2 (T := T) (m := m) heq
    have hprog (base : XiphosOracleTable T m) (rho0 rho1 : T.Div → T.Seed) :
        programTable01 E base ms1 ms0 rho1 rho0 = e.symm ((e base).1, (eRow rho0, eRow rho1)) := by
      apply e.injective; rw [e.apply_symm_apply]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · funext ⟨j, hj⟩
        simp [e, tableSplit2, tableSplit1, programTable01, tablesSplitEquiv,
          dropOracle_mergeTables, dropOracle]
      · funext ⟨ms, h0, h1⟩; funext d
        simp [e, tableSplit2, tableSplit1, programTable01, tablesSplitEquiv,
          SharedTableUnlinkEnv.withBase, InteractiveSeededUnlinkEnv.oracle01,
          InteractiveSeededUnlinkEnv.oracle1, h0, h1]
      · funext d
        simp [e, tableSplit2, tableSplit1, programTable01, tablesSplitEquiv,
          SharedTableUnlinkEnv.withBase, InteractiveSeededUnlinkEnv.oracle01, eRow]
      · funext d
        simp [e, tableSplit2, tableSplit1, programTable01, tablesSplitEquiv,
          SharedTableUnlinkEnv.withBase, InteractiveSeededUnlinkEnv.oracle01,
          InteractiveSeededUnlinkEnv.oracle1, Ne.symm heq, eRow]
    let ePair : ((T.Div → T.Seed) × (T.Div → T.Seed)) ≃
        ((T.Div → BitVec m) × (T.Div → BitVec m)) := Equiv.prodCongr eRow eRow
    have hcollapse : ∀ base : XiphosOracleTable T m,
        ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
          ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
            F (programTable01 E base ms1 ms0 rho1 rho0) =
        ∑ h : (T.Div → BitVec m) × (T.Div → BitVec m), F (e.symm ((e base).1, h)) /
          (Fintype.card ((T.Div → BitVec m) × (T.Div → BitVec m)) : ℝ) := fun base => by
      simp_rw [hprog base, hunif, Finset.mul_sum, ← mul_assoc, ← mul_inv,
        show (Fintype.card (T.Div → BitVec m) : ℝ) * (Fintype.card (T.Div → BitVec m) : ℝ) =
          (Fintype.card ((T.Div → BitVec m) × (T.Div → BitVec m)) : ℝ) by
            rw [Fintype.card_prod, Nat.cast_mul],
        show ∀ x y : ℝ, x⁻¹ * y = y / x from fun x y => by rw [div_eq_inv_mul]]
      trans ∑ p : (T.Div → T.Seed) × (T.Div → T.Seed),
          F (e.symm ((e base).1, (eRow p.1, eRow p.2))) /
            (Fintype.card ((T.Div → BitVec m) × (T.Div → BitVec m)) : ℝ)
      · exact (Fintype.sum_prod_type fun p : (T.Div → T.Seed) × (T.Div → T.Seed) =>
          F (e.symm ((e base).1, (eRow p.1, eRow p.2))) /
            (Fintype.card ((T.Div → BitVec m) × (T.Div → BitVec m)) : ℝ)).symm
      · exact Fintype.sum_equiv ePair _ _ fun _ => rfl
    simp_rw [hcollapse]
    rw [Fintype.card_congr e]
    have hlhs : (∑ base : XiphosOracleTable T m,
          ∑ h : (T.Div → BitVec m) × (T.Div → BitVec m), F (e.symm ((e base).1, h)) /
            (Fintype.card ((T.Div → BitVec m) × (T.Div → BitVec m)) : ℝ)) =
        ∑ p : (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_div ×
            ({ms : T.Seed // ms ≠ ms0 ∧ ms ≠ ms1} → T.Div → BitVec m)) ×
            ((T.Div → BitVec m) × (T.Div → BitVec m)),
          ∑ h : (T.Div → BitVec m) × (T.Div → BitVec m), F (e.symm (p.1, h)) /
            (Fintype.card ((T.Div → BitVec m) × (T.Div → BitVec m)) : ℝ) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    have hrhs : (∑ tables : XiphosOracleTable T m, F tables) = ∑ p, F (e.symm p) :=
      Fintype.sum_equiv e _ _ fun _ => by simp
    rw [hlhs, hrhs]
    exact avg_replace_snd (fun p => F (e.symm p))

/-- Exact averaging identity: the uniform average of `probQromGuessSharedTableFixedBase` over all
seven tables `baseTables` equals the true shared-table probability `probQromGuessSharedTable`. -/
theorem probQromGuessSharedTable_eq_avg_fixedBase :
    E.probQromGuessSharedTable A =
      (∑ baseTables : XiphosOracleTable T m, E.probQromGuessSharedTableFixedBase A baseTables) /
        (Fintype.card (XiphosOracleTable T m) : ℝ) := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  unfold SharedTableUnlinkEnv.probQromGuessSharedTable
    SharedTableUnlinkEnv.probQromGuessSharedTableFixedBase
    InteractiveSeededUnlinkEnv.expectParams
  have hcfg (base : XiphosOracleTable T m) : (E.withBase base).cfg = E.cfg := rfl
  have hprog_def (base : XiphosOracleTable T m) (ms1 ms0 : T.Seed) (rho1 rho0 : T.Div → T.Seed) :
      mergeTables .H_div (dropOracle base .H_div) ((E.withBase base).oracle01 ms1 ms0 rho1 rho0) =
        programTable01 E base ms1 ms0 rho1 rho0 := rfl
  simp_rw [hcfg, hprog_def]
  have hswap (base : XiphosOracleTable T m) (s0 s1 : Secret) :
      ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
        ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
          ∑ b : Bool, (uniform Bool b).toReal *
            ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
              A.guessCorrectProb (programTable01 E base ms1 ms0 rho1 rho0)
                (E.viewOfTable s0 s1 (programTable01 E base ms1 ms0 rho1 rho0) ms0 ms1 b) b) /
              (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) =
      ∑ b : Bool, (uniform Bool b).toReal *
        ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
          ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
            ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
              A.guessCorrectProb (programTable01 E base ms1 ms0 rho1 rho0)
                (E.viewOfTable s0 s1 (programTable01 E base ms1 ms0 rho1 rho0) ms0 ms1 b) b) /
          (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) := by
    let g (rho0 rho1 : T.Div → T.Seed) (b : Bool) (ms1 ms0 : T.Seed) : ℝ :=
      (uniform (T.Div → T.Seed) rho0).toReal * ((uniform (T.Div → T.Seed) rho1).toReal *
        ((uniform Bool b).toReal *
          (A.guessCorrectProb (programTable01 E base ms1 ms0 rho1 rho0)
            (E.viewOfTable s0 s1 (programTable01 E base ms1 ms0 rho1 rho0) ms0 ms1 b) b /
            (Fintype.card T.Seed : ℝ) / (Fintype.card T.Seed : ℝ))))
    have hlhs :
        ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
          ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
            ∑ b : Bool, (uniform Bool b).toReal *
              ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
                A.guessCorrectProb (programTable01 E base ms1 ms0 rho1 rho0)
                  (E.viewOfTable s0 s1 (programTable01 E base ms1 ms0 rho1 rho0) ms0 ms1 b) b) /
                (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) =
        ∑ rho0, ∑ rho1, ∑ b, ∑ ms1, ∑ ms0, g rho0 rho1 b ms1 ms0 := by
      refine Finset.sum_congr rfl fun rho0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rho1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.sum_div, Finset.mul_sum]; rfl
    have hrhs :
        ∑ b : Bool, (uniform Bool b).toReal *
          ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
            ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
              ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
                A.guessCorrectProb (programTable01 E base ms1 ms0 rho1 rho0)
                  (E.viewOfTable s0 s1 (programTable01 E base ms1 ms0 rho1 rho0) ms0 ms1 b) b) /
            (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) =
        ∑ b, ∑ ms1, ∑ ms0, ∑ rho0, ∑ rho1, g rho0 rho1 b ms1 ms0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ms1 _ => Finset.sum_congr rfl fun ms0 _ =>
        Finset.sum_congr rfl fun rho0 _ => ?_
      rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun rho1 _ => by dsimp only [g]; ring
    rw [hlhs, hrhs]
    conv_lhs => arg 2; ext rho0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    conv_lhs => arg 2; ext rho0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ms1 _ => ?_
    conv_lhs => arg 2; ext rho0; rw [Finset.sum_comm]
    exact Finset.sum_comm
  symm
  simp_rw [hswap]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun s0 _ => ?_
  have h1 :
      (∑ base : XiphosOracleTable T m, (E.cfg.secretDist s0).toReal *
          ∑ s1 : Secret, (E.cfg.secretDist s1).toReal *
            ∑ b : Bool, (uniform Bool b).toReal *
              ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
                ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
                  ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
                    A.guessCorrectProb (programTable01 E base ms1 ms0 rho1 rho0)
                      (E.viewOfTable s0 s1 (programTable01 E base ms1 ms0 rho1 rho0) ms0 ms1 b) b) /
                (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ))) /
        (Fintype.card (XiphosOracleTable T m) : ℝ) =
      (E.cfg.secretDist s0).toReal *
        ∑ s1 : Secret, (E.cfg.secretDist s1).toReal *
          ∑ b : Bool, (uniform Bool b).toReal *
            ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
              (∑ base : XiphosOracleTable T m,
                ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
                  ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
                    A.guessCorrectProb (programTable01 E base ms1 ms0 rho1 rho0)
                      (E.viewOfTable s0 s1 (programTable01 E base ms1 ms0 rho1 rho0) ms0 ms1 b) b) /
                (Fintype.card (XiphosOracleTable T m) : ℝ)) /
              (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) := by
    rw [← Finset.mul_sum, mul_div_assoc]
    refine congrArg ((E.cfg.secretDist s0).toReal * ·) ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    refine congrArg ((E.cfg.secretDist s1).toReal * ·) ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    refine congrArg ((uniform Bool b).toReal * ·) ?_
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ms1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ms0 _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [h1]
  refine congrArg ((E.cfg.secretDist s0).toReal * ·) (Finset.sum_congr rfl fun s1 _ =>
    congrArg ((E.cfg.secretDist s1).toReal * ·) (Finset.sum_congr rfl fun b _ => ?_))
  rw [mul_div_assoc]
  refine congrArg ((uniform Bool b).toReal * ·) ?_
  trans (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
        (∑ tables : XiphosOracleTable T m,
          A.guessCorrectProb tables (E.viewOfTable s0 s1 tables ms0 ms1 b) b) /
          (Fintype.card (XiphosOracleTable T m) : ℝ)) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)
  · refine congrArg (· / (Fintype.card T.Seed : ℝ)) (Finset.sum_congr rfl fun ms1 _ =>
      congrArg (· / (Fintype.card T.Seed : ℝ)) (Finset.sum_congr rfl fun ms0 _ => ?_))
    exact avg_program01_eq_avg_tables E ms1 ms0
      (fun tables => A.guessCorrectProb tables (E.viewOfTable s0 s1 tables ms0 ms1 b) b)
  · simp_rw [Finset.sum_div]
    conv_lhs => arg 2; ext ms1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun tables _ => Finset.sum_congr rfl fun ms1 _ =>
      Finset.sum_congr rfl fun ms0 _ => by ring

omit [DecidableEq T.Div] [Fintype Secret] in
/-- Pointwise inner bound: when `ms0 ≠ ms1`, reading both wallets from `programTable01` matches
`(rho0, rho1)` verbatim; when `ms0 = ms1`, `guessCorrectProb ≤ 1`. -/
private theorem sharedTable_term_le_withBad_one (baseTables : XiphosOracleTable T m)
    (s0 s1 : Secret) (rho0 rho1 : T.Div → T.Seed) (b : Bool) (ms1 ms0 : T.Seed) :
    let H := programTable01 E baseTables ms1 ms0 rho1 rho0
    A.guessCorrectProb H (E.viewOfTable s0 s1 H ms0 ms1 b) b ≤
      letI := T.decEqSeed
      if ms0 = ms1 then (1 : ℝ)
      else A.guessCorrectProb H ((E.withBase baseTables).viewOfRho s0 s1 rho0 rho1 b) b := by
  let _ := T.decEqSeed
  intro H
  split_ifs with h
  · exact (A.guessCorrectProb_mem_Icc H (E.viewOfTable s0 s1 H ms0 ms1 b) b).2
  · have hr0 : E.rhoOfTable H ms0 = rho0 := funext fun d => by
      have hc := (E.withBase baseTables).oracle01_consistent_0 ms1 ms0 rho1 rho0 d
      change E.toSeedEquiv ((E.withBase baseTables).oracle01 ms1 ms0 rho1 rho0 (ms0, d)) =
        rho0 d at hc
      simpa [SharedTableUnlinkEnv.rhoOfTable, H, programTable01, mergeTables_self] using hc
    have hr1 : E.rhoOfTable H ms1 = rho1 := funext fun d => by
      have hc := (E.withBase baseTables).oracle01_consistent_1 ms1 ms0 rho1 rho0 (Ne.symm h) d
      change E.toSeedEquiv ((E.withBase baseTables).oracle01 ms1 ms0 rho1 rho0 (ms1, d)) =
        rho1 d at hc
      simpa [SharedTableUnlinkEnv.rhoOfTable, H, programTable01, mergeTables_self] using hc
    rw [E.viewOfTable_eq_viewOfRho baseTables H s0 s1 ms0 ms1 b, hr0, hr1]

/-- For every fixed `baseTables`, `probQromGuessSharedTableFixedBase` is dominated by
`(E.withBase baseTables).probQromGuessWithBad A 1`. -/
theorem probQromGuessSharedTableFixedBase_le_withBad_one (baseTables : XiphosOracleTable T m) :
    E.probQromGuessSharedTableFixedBase A baseTables ≤
      (E.withBase baseTables).probQromGuessWithBad A 1 := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  unfold SharedTableUnlinkEnv.probQromGuessSharedTableFixedBase
    InteractiveSeededUnlinkEnv.probQromGuessWithBad
    InteractiveSeededUnlinkEnv.expectParams
  refine Finset.sum_le_sum fun s0 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun s1 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun rho0 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun rho1 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hpos : (0 : ℝ) ≤ (Fintype.card T.Seed : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun ms1 _ => div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ms0 _ =>
        sharedTable_term_le_withBad_one E A baseTables s0 s1 rho0 rho1 b ms1 ms0)
      hpos)
    hpos

/-- For every fixed `baseTables`, `probQromGuessSharedTableFixedBase` exceeds
`probQromGuessNoColl` by at most `|T.Seed|⁻¹`. -/
theorem probQromGuessSharedTableFixedBase_le_noColl_add (baseTables : XiphosOracleTable T m) :
    letI : Fintype T.Seed := T.fintypeSeed
    E.probQromGuessSharedTableFixedBase A baseTables ≤
      (E.withBase baseTables).probQromGuessNoColl A + (Fintype.card T.Seed : ℝ)⁻¹ := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  have h1 := probQromGuessSharedTableFixedBase_le_withBad_one E A baseTables
  have hpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff : (E.withBase baseTables).probQromGuessWithBad A 1 -
      (E.withBase baseTables).probQromGuessNoColl A = (Fintype.card T.Seed : ℝ)⁻¹ := by
    have hconst : (Fintype.card T.Seed : ℝ)⁻¹ =
        (E.withBase baseTables).expectParams fun _ _ _ _ _ => (Fintype.card T.Seed : ℝ)⁻¹ := by
      unfold InteractiveSeededUnlinkEnv.expectParams
      simp_rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
    rw [hconst]
    unfold InteractiveSeededUnlinkEnv.probQromGuessNoColl
    unfold InteractiveSeededUnlinkEnv.probQromGuessWithBad
      InteractiveSeededUnlinkEnv.expectParams
    dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s0 _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun s1 _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun rho0 _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun rho1 _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    rw [← mul_sub]
    refine congrArg _ ?_
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have hdiag : (∑ ms1 : T.Seed,
        ((∑ ms0 : T.Seed, if ms0 = ms1 then (1 : ℝ)
            else A.guessCorrectProb
              (mergeTables .H_div (dropOracle (E.withBase baseTables).baseTables .H_div)
                ((E.withBase baseTables).oracle01 ms1 ms0 rho1 rho0))
              ((E.withBase baseTables).viewOfRho s0 s1 rho0 rho1 b) b) /
            (Fintype.card T.Seed : ℝ) -
          (∑ ms0 : T.Seed, if ms0 = ms1 then (0 : ℝ)
            else A.guessCorrectProb
              (mergeTables .H_div (dropOracle (E.withBase baseTables).baseTables .H_div)
                ((E.withBase baseTables).oracle01 ms1 ms0 rho1 rho0))
              ((E.withBase baseTables).viewOfRho s0 s1 rho0 rho1 b) b) /
            (Fintype.card T.Seed : ℝ))) =
        ∑ _ms1 : T.Seed, (1 : ℝ) / (Fintype.card T.Seed : ℝ) := by
      refine Finset.sum_congr rfl fun ms1 _ => ?_
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single ms1]
      · simp
      · intro ms0 _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ ms1) h
    rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne',
      one_div]
  linarith

/-- **Fixed-base shared-table QROM unlinkability bound.** Dominates the shared-table collision
probability by `probQromGuessWithBad A 1`, then applies `unlink_seeded_coll_step_le` and
`xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le` once each so the collision term keeps
coefficient `1`. -/
theorem probQromGuessSharedTableFixedBase_le (baseTables : XiphosOracleTable T m) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probQromGuessSharedTableFixedBase A baseTables ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
            (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist1 T.Seed Sample M
            (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have hdom := probQromGuessSharedTableFixedBase_le_withBad_one E A baseTables
  have hcoll := le_abs_self
    ((E.withBase baseTables).probQromGuessWithBad A 1 -
      (E.withBase baseTables).probQromGuessRaw A)
  have hcoll_le : |(E.withBase baseTables).probQromGuessWithBad A 1 -
      (E.withBase baseTables).probQromGuessRaw A| ≤ (Fintype.card T.Seed : ℝ)⁻¹ :=
    unlink_seeded_coll_step_le (E.withBase baseTables) A (by norm_num)
  have hraw := xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le (E.withBase baseTables) A
  have hraw' : (E.withBase baseTables).probQromGuessRaw A ≤
      (1 / 2 : ℝ) +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
            (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist1 T.Seed Sample M
            (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal := hraw
  linarith

/-- **Shared-table QROM unlinkability (table-averaged fixed-base reductions).** Averages
`probQromGuessSharedTableFixedBase_le` uniformly over all seven tables `baseTables`, displaying
the exact average of the two seeded Decision-MLWR advantages with no silent supremum. Cost note:
each summand hard-codes its own `baseTables` (see the module docstring). -/
theorem xiphos_shared_table_qrom_unlinkability_avg_prob_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probQromGuessSharedTable A ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (∑ baseTables : XiphosOracleTable T m,
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
            (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
              (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal) /
          (Fintype.card (XiphosOracleTable T m) : ℝ) +
        (∑ baseTables : XiphosOracleTable T m,
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
            (unlinkDist1 T.Seed Sample M
              (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal) /
          (Fintype.card (XiphosOracleTable T m) : ℝ) := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have hne : Nonempty (XiphosOracleTable T m) := ⟨fun _ _ => 0#m⟩
  have hpos : (Fintype.card (XiphosOracleTable T m) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [probQromGuessSharedTable_eq_avg_fixedBase E A]
  have havg := avg_le_of_forall_le
    (fun baseTables : XiphosOracleTable T m =>
      E.probQromGuessSharedTableFixedBase A baseTables -
        ((mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
            (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
              (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
            (unlinkDist1 T.Seed Sample M
              (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal))
    ((1 / 2 : ℝ) + (Fintype.card T.Seed : ℝ)⁻¹ +
      4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ))
    (fun baseTables => by linarith [probQromGuessSharedTableFixedBase_le E A baseTables])
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_add_distrib, add_div] at havg
  linarith

/-- Finite-maximum corollary: some single fixed `baseTables` dominates the table-averaged bound
in `xiphos_shared_table_qrom_unlinkability_avg_prob_le`. This witness is non-uniform in
`baseTables` (see the module docstring). -/
theorem xiphos_shared_table_qrom_unlinkability_exists_worst_base_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    ∃ baseTables : XiphosOracleTable T m,
      E.probQromGuessSharedTable A ≤
        (1 / 2 : ℝ) +
          (Fintype.card T.Seed : ℝ)⁻¹ +
          4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
            (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
              (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
            (unlinkDist1 T.Seed Sample M
              (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have hne : Nonempty (XiphosOracleTable T m) := ⟨fun _ _ => 0#m⟩
  obtain ⟨baseStar, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun baseTables : XiphosOracleTable T m =>
      (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
        (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
          (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal +
      (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
        (unlinkDist1 T.Seed Sample M
          (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal)
    Finset.univ_nonempty
  refine ⟨baseStar, ?_⟩
  have havg := xiphos_shared_table_qrom_unlinkability_avg_prob_le E A
  have hsum := avg_le_of_forall_le
    (fun baseTables : XiphosOracleTable T m =>
      (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
        (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
          (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal +
      (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
        (unlinkDist1 T.Seed Sample M
          (unlinkSeededMlwrAdv (E.withBase baseTables) A))).toReal)
    ((mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
        (unlinkDist0 (E.cfg.ofSeeded E.genMat) M
          (unlinkSeededMlwrAdv (E.withBase baseStar) A))).toReal +
      (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
        (unlinkDist1 T.Seed Sample M
          (unlinkSeededMlwrAdv (E.withBase baseStar) A))).toReal)
    (fun b => hmax b (Finset.mem_univ b))
  rw [Finset.sum_add_distrib, add_div] at hsum
  linarith

/-- Single uniform-table MLWR unlinkability adversary extracted from `A`: samples a fresh
7-oracle table family `tables` uniformly and executes `A` against `tables` on `view`. -/
noncomputable def unlinkSharedTableMlwrAdv : UnlinkabilityAdversary T.Seed Sample M where
  run view :=
    haveI : Nonempty (XiphosOracleTable T m) := ⟨fun _ _ => 0#m⟩
    (uniform (XiphosOracleTable T m)).bind fun tables =>
      (unlinkSeededMlwrAdv (E.withBase tables) A).run view

/-- **Shared-table QROM unlinkability (single uniform-table reduction).**
Bounds the true shared-table guessing probability `probQromGuessSharedTable` (with `ms0 = ms1`
scored normally, not discarded) by `1 / 2 + |T.Seed|⁻¹ + 4 * qDiv / √|T.Seed|` plus the two
`(M + 1)`-block seeded Decision-MLWR advantages of the single adversary
`unlinkSharedTableMlwrAdv E A`, avoiding non-uniform table fixing (cost note: sampling a full
random table is domain-size work; quantum-safe poly-time simulation requires `2q`-wise
independent polynomials or compressed-oracle tables; see the module docstring). -/
theorem xiphos_shared_table_qrom_unlinkability_prob_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probQromGuessSharedTable A ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) M (unlinkSharedTableMlwrAdv E A))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist1 T.Seed Sample M (unlinkSharedTableMlwrAdv E A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have hne : Nonempty (XiphosOracleTable T m) := ⟨fun _ _ => 0#m⟩
  -- Pull the uniform table draw outside `unlinkGuessGame` to match the fixed-base average.
  have hgame_avg :
      ((unlinkGuessGame (E.cfg.ofSeeded E.genMat) M (unlinkSharedTableMlwrAdv E A)) true).toReal =
      (∑ tables : XiphosOracleTable T m,
        (E.withBase tables).probDecoupledGuess A) /
        (Fintype.card (XiphosOracleTable T m) : ℝ) := by
    have hcomm :
        unlinkGuessGame (E.cfg.ofSeeded E.genMat) M (unlinkSharedTableMlwrAdv E A) =
        (uniform (XiphosOracleTable T m)).bind fun tables =>
          unlinkGuessGame (E.cfg.ofSeeded E.genMat) M
            (unlinkSeededMlwrAdv (E.withBase tables) A) := by
      unfold unlinkGuessGame unlinkSharedTableMlwrAdv
      simp only [PMF.map_bind]
      conv_lhs =>
        arg 2; ext i0; arg 2; ext i1; rw [PMF.bind_comm]
      conv_lhs =>
        arg 2; ext i0; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
    rw [hcomm, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun t _ =>
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ t))
          (pmf_apply_ne_top _ true)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun tables _ => ?_
    have hdec : (E.withBase tables).probDecoupledGuess A =
        ((unlinkGuessGame (E.cfg.ofSeeded E.genMat) M
          (unlinkSeededMlwrAdv (E.withBase tables) A)) true).toReal :=
      probDecoupledGuessSeeded_eq_mlwr_game (E.withBase tables) A
    rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← hdec, div_eq_inv_mul]
  -- Bound each fixed-base term through `withBad 1`, `raw`, `mid`, and `decoupled`.
  have hfixed (baseTables : XiphosOracleTable T m) :
      E.probQromGuessSharedTableFixedBase A baseTables -
        (E.withBase baseTables).probDecoupledGuess A ≤
      (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
    have hdom := probQromGuessSharedTableFixedBase_le_withBad_one E A baseTables
    have hcoll := le_abs_self
      ((E.withBase baseTables).probQromGuessWithBad A 1 -
        (E.withBase baseTables).probQromGuessRaw A)
    have hcoll_le : |(E.withBase baseTables).probQromGuessWithBad A 1 -
        (E.withBase baseTables).probQromGuessRaw A| ≤ (Fintype.card T.Seed : ℝ)⁻¹ :=
      unlink_seeded_coll_step_le (E.withBase baseTables) A (by norm_num)
    have h0 := le_abs_self
      ((E.withBase baseTables).probQromGuessRaw A - (E.withBase baseTables).probMidGuess A)
    have h1 := le_abs_self
      ((E.withBase baseTables).probMidGuess A - (E.withBase baseTables).probDecoupledGuess A)
    have hsum : 2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) =
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by ring
    linarith [unlink_seeded_step0_le (E.withBase baseTables) A,
      unlink_seeded_step1_le (E.withBase baseTables) A]
  have havg := avg_le_of_forall_le
    (fun baseTables : XiphosOracleTable T m =>
      E.probQromGuessSharedTableFixedBase A baseTables -
        (E.withBase baseTables).probDecoupledGuess A)
    ((Fintype.card T.Seed : ℝ)⁻¹ +
      4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ))
    hfixed
  rw [Finset.sum_sub_distrib, sub_div, ← probQromGuessSharedTable_eq_avg_fixedBase E A,
    ← hgame_avg] at havg
  linarith [unlinkGuessGame_toReal_le (E.cfg.ofSeeded E.genMat) M (unlinkSharedTableMlwrAdv E A)]

end SharedTableAssembly

/-! ## Concrete non-vacuity witness -/

section SharedTableWitness

/-- Equivalence between `BitVec 1` and `Bool` for the minimal witness instantiation. -/
def bitVec1EquivBool : BitVec 1 ≃ Bool where
  toFun x := x.getLsbD 0
  invFun b := if b then 1#1 else 0#1
  left_inv x := by
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    cases h : x.toNat with
    | zero =>
      have : x = 0#1 := BitVec.eq_of_toNat_eq h
      subst this; rfl
    | succ n =>
      have hn : n = 0 := by omega
      subst hn
      have : x = 1#1 := BitVec.eq_of_toNat_eq h
      subst this; rfl
  right_inv b := by cases b <;> rfl

/-- Minimal `Bool`-carrier `XiphosTypes` instance (`|Seed| = 2`, `|Div| = 2`). -/
abbrev witnessTypes : XiphosTypes where
  Seed := Bool
  Div := Bool
  Msg := Bool
  CtHash := Bool
  PkHash := Bool
  SharedSecret := Bool
  FoRand := Bool
  Pk := Bool
  Ct := Bool
  ClassicalIvk := Bool
  ClassicalSS := Bool
  Epk := Bool
  AeadKey := Bool
  AeadCt := Bool
  Plaintext := Bool
  Note := Bool
  SecretVec := Bool
  decEqSeed := inferInstance
  decEqDiv := inferInstance
  decEqMsg := inferInstance
  decEqCtHash := inferInstance
  decEqPkHash := inferInstance
  decEqSharedSecret := inferInstance
  decEqFoRand := inferInstance
  decEqPk := inferInstance
  decEqCt := inferInstance
  decEqClassicalSS := inferInstance
  decEqEpk := inferInstance
  decEqAeadKey := inferInstance
  decEqAeadCt := inferInstance
  decEqNote := inferInstance
  fintypeSeed := inferInstance
  fintypeMsg := inferInstance
  fintypeCtHash := inferInstance
  fintypePkHash := inferInstance
  fintypeSharedSecret := inferInstance
  fintypeFoRand := inferInstance
  fintypeAeadKey := inferInstance
  nonemptySeed := inferInstance
  nonemptyMsg := inferInstance
  nonemptyCtHash := inferInstance
  nonemptyPkHash := inferInstance
  nonemptySharedSecret := inferInstance
  nonemptyFoRand := inferInstance
  nonemptyAeadKey := inferInstance

/-- Witness diversifier tuple (`d0 = d1 = false`, `dStar = true`). -/
def witnessDivs : UnlinkabilityDiversifiers witnessTypes.Div 1 :=
  draftUnlinkabilityDiversifiers false false true (by intro h; cases h) (by intro h; cases h)

/-- Witness shared-table environment (`Seed = Div = Matrix = Sample = Bool`, `M = 1`, `m = 1`). -/
noncomputable def witnessEnv : SharedTableUnlinkEnv witnessTypes Bool Bool Bool 1 1 where
  cfg := ⟨uniform Bool, xor⟩
  divs := witnessDivs
  genMat := id
  toSeedEquiv := bitVec1EquivBool

/-- Zero-query witness adversary that always outputs `false` (accepting projector `0`). -/
noncomputable def alwaysGuessZeroAdv :
    InteractiveSeededUnlinkQAdv witnessTypes Bool 1 1 Unit where
  sched _ := []
  initStateOf _ := QState.basis (fun
    | .H_div => ((false, false), 0#1)
    | .H_ct => (false, 0#1)
    | .H_ss => ((false, false), 0#1)
    | .H_fb => ((false, false), 0#1)
    | .H_pk => (false, 0#1)
    | .H_FO => ((false, false), 0#1)
    | .H_KDF => ((false, (false, false)), 0#1), ())
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  outProjOf _ _ := 0
  outProjOf_isProj _ _ := ⟨by simp, fun _ _ => by simp⟩

/-- `alwaysGuessZeroAdv` always guesses `false`, scoring `1` on `b = false` and `0` on
`b = true`. -/
private theorem alwaysGuessZeroAdv_guessCorrectProb
    (H : XiphosOracleTable witnessTypes 1)
    (view : UnlinkabilityView witnessTypes.Seed Bool 1) (b : Bool) :
    alwaysGuessZeroAdv.guessCorrectProb H view b = if b then 0 else 1 := by
  have hp : interactiveProb (alwaysGuessZeroAdv.toInteractiveQAlg view) H
      (fun k => Fin.elim0 k) = 0 := by
    unfold interactiveProb measProb alwaysGuessZeroAdv InteractiveUnlinkQAdv.toInteractiveQAlg
    simp
  unfold InteractiveUnlinkQAdv.guessCorrectProb
  rw [hp]; cases b <;> norm_num

/-- **Collision-consistency witness.** On `ms0 = ms1 = false`, the shared-table view yields
identical wallet-0 and wallet-1 public-key seed tuples (and identical `rhoOfTable` values on every
diversifier), whereas `oracle01` disagrees with wallet `1` when `rho0 ≠ rho1`. -/
theorem witness_collision_shared_vs_oracle01 (baseTables tables : XiphosOracleTable witnessTypes 1)
    (s0 s1 : Bool) (b : Bool) :
    let rho0 : witnessTypes.Div → witnessTypes.Seed := fun _ => false
    let rho1 : witnessTypes.Div → witnessTypes.Seed := fun _ => true
    let view := witnessEnv.viewOfTable s0 s1 tables false false b
    witnessEnv.rhoOfTable tables false = witnessEnv.rhoOfTable tables false ∧
      view.1.1 = view.2.1.1 ∧
      witnessEnv.toSeedEquiv
        ((witnessEnv.withBase baseTables).oracle01 false false rho1 rho0 (false, false)) ≠
        rho1 false := by
  refine ⟨rfl, ?_, ?_⟩
  · funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj; rfl
  · simp [SharedTableUnlinkEnv.withBase, InteractiveSeededUnlinkEnv.oracle01,
      witnessEnv, bitVec1EquivBool]

/-- **Non-discarded diagonal witness.** For `alwaysGuessZeroAdv` on `witnessEnv`, the `ms0 = ms1`
diagonal contributes exact positive mass `1 / 4`, total shared-table success is `1 / 2`, and
`probQromGuessNoColl` is strictly smaller (`1 / 4 < 1 / 2`). -/
theorem witness_diag_pos_and_strictly_gt_noColl
    (baseTables : XiphosOracleTable witnessTypes 1) :
    witnessEnv.probQromGuessSharedTableDiag alwaysGuessZeroAdv = (1 / 4 : ℝ) ∧
      witnessEnv.probQromGuessSharedTable alwaysGuessZeroAdv = (1 / 2 : ℝ) ∧
      (witnessEnv.withBase baseTables).probQromGuessNoColl alwaysGuessZeroAdv = (1 / 4 : ℝ) ∧
      (witnessEnv.withBase baseTables).probQromGuessNoColl alwaysGuessZeroAdv <
        witnessEnv.probQromGuessSharedTable alwaysGuessZeroAdv := by
  have hcardSeed : Fintype.card witnessTypes.Seed = 2 := by
    change Fintype.card Bool = 2; simp
  have hcardTblPos : (0 : ℝ) < (Fintype.card (XiphosOracleTable witnessTypes 1) : ℝ) := by
    have : Nonempty (XiphosOracleTable witnessTypes 1) := ⟨fun _ _ => 0#1⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hgp (H : XiphosOracleTable witnessTypes 1)
      (view : UnlinkabilityView witnessTypes.Seed Bool 1) (b : Bool) :
      InteractiveUnlinkQAdv.guessCorrectProb alwaysGuessZeroAdv H view b =
        if b then 0 else 1 :=
    alwaysGuessZeroAdv_guessCorrectProb H view b
  have hdiag : witnessEnv.probQromGuessSharedTableDiag alwaysGuessZeroAdv = (1 / 4 : ℝ) := by
    unfold SharedTableUnlinkEnv.probQromGuessSharedTableDiag
    simp_rw [hgp]
    have hinner (b : Bool) :
        (∑ _tables : XiphosOracleTable witnessTypes 1,
          (∑ ms1 : Bool, (∑ ms0 : Bool,
            if ms0 = ms1 then (if b then (0 : ℝ) else 1) else 0) / (2 : ℝ)) / (2 : ℝ)) /
          (Fintype.card (XiphosOracleTable witnessTypes 1) : ℝ) =
        if b then 0 else (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcardTblPos.ne']
      cases b <;> simp
    have hstep (s0 s1 : Bool) :
        ∑ b : Bool, (uniform Bool b).toReal *
          ((∑ _tables : XiphosOracleTable witnessTypes 1,
            (∑ ms1 : witnessTypes.Seed, (∑ ms0 : witnessTypes.Seed,
              if ms0 = ms1 then (if b then (0 : ℝ) else 1) else 0) /
                (Fintype.card witnessTypes.Seed : ℝ)) /
              (Fintype.card witnessTypes.Seed : ℝ)) /
            (Fintype.card (XiphosOracleTable witnessTypes 1) : ℝ)) = (1 / 4 : ℝ) := by
      rw [show (∑ b : Bool, (uniform Bool b).toReal * _) =
          ∑ b : Bool, (uniform Bool b).toReal * (if b then (0 : ℝ) else 1 / 2) from
        Finset.sum_congr rfl fun b _ => congrArg ((uniform Bool b).toReal * ·) (by
          rw [hcardSeed]; simpa only [Nat.cast_ofNat] using hinner b)]
      rw [Fintype.sum_bool]
      simp [uniform_apply, ENNReal.toReal_inv]; norm_num
    trans ∑ s0 : Bool, (witnessEnv.cfg.secretDist s0).toReal *
        ∑ s1 : Bool, (witnessEnv.cfg.secretDist s1).toReal * (1 / 4 : ℝ)
    · exact Finset.sum_congr rfl fun s0 _ => congrArg _ (Finset.sum_congr rfl fun s1 _ =>
        congrArg _ (by simpa only [mul_div_assoc] using hstep s0 s1))
    simp_rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  have hoff : witnessEnv.probQromGuessSharedTableOffDiag alwaysGuessZeroAdv = (1 / 4 : ℝ) := by
    unfold SharedTableUnlinkEnv.probQromGuessSharedTableOffDiag
    simp_rw [hgp]
    have hinner (b : Bool) :
        (∑ _tables : XiphosOracleTable witnessTypes 1,
          (∑ ms1 : Bool, (∑ ms0 : Bool,
            if ms0 = ms1 then (0 : ℝ) else (if b then (0 : ℝ) else 1)) / (2 : ℝ)) / (2 : ℝ)) /
          (Fintype.card (XiphosOracleTable witnessTypes 1) : ℝ) =
        if b then 0 else (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcardTblPos.ne']
      cases b <;> simp
    have hstep (s0 s1 : Bool) :
        ∑ b : Bool, (uniform Bool b).toReal *
          ((∑ _tables : XiphosOracleTable witnessTypes 1,
            (∑ ms1 : witnessTypes.Seed, (∑ ms0 : witnessTypes.Seed,
              if ms0 = ms1 then (0 : ℝ) else (if b then (0 : ℝ) else 1)) /
                (Fintype.card witnessTypes.Seed : ℝ)) /
              (Fintype.card witnessTypes.Seed : ℝ)) /
            (Fintype.card (XiphosOracleTable witnessTypes 1) : ℝ)) = (1 / 4 : ℝ) := by
      rw [show (∑ b : Bool, (uniform Bool b).toReal * _) =
          ∑ b : Bool, (uniform Bool b).toReal * (if b then (0 : ℝ) else 1 / 2) from
        Finset.sum_congr rfl fun b _ => congrArg ((uniform Bool b).toReal * ·) (by
          rw [hcardSeed]; simpa only [Nat.cast_ofNat] using hinner b)]
      rw [Fintype.sum_bool]
      simp [uniform_apply, ENNReal.toReal_inv]; norm_num
    trans ∑ s0 : Bool, (witnessEnv.cfg.secretDist s0).toReal *
        ∑ s1 : Bool, (witnessEnv.cfg.secretDist s1).toReal * (1 / 4 : ℝ)
    · exact Finset.sum_congr rfl fun s0 _ => congrArg _ (Finset.sum_congr rfl fun s1 _ =>
        congrArg _ (by simpa only [mul_div_assoc] using hstep s0 s1))
    simp_rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  have htot : witnessEnv.probQromGuessSharedTable alwaysGuessZeroAdv = (1 / 2 : ℝ) := by
    rw [witnessEnv.probQromGuessSharedTable_eq_offDiag_add_diag alwaysGuessZeroAdv, hoff, hdiag]
    norm_num
  have hnocoll : (witnessEnv.withBase baseTables).probQromGuessNoColl alwaysGuessZeroAdv =
      (1 / 4 : ℝ) := by
    unfold InteractiveSeededUnlinkEnv.probQromGuessNoColl
      InteractiveSeededUnlinkEnv.probQromGuessWithBad
      InteractiveSeededUnlinkEnv.expectParams
    simp_rw [hgp]
    have hinner (b : Bool) :
        (∑ ms1 : Bool, (∑ ms0 : Bool,
          if ms0 = ms1 then (0 : ℝ) else (if b then (0 : ℝ) else 1)) / (2 : ℝ)) / (2 : ℝ) =
        if b then 0 else (1 / 2 : ℝ) := by
      cases b <;> simp
    have hb : ∑ b : Bool, (uniform Bool b).toReal *
        ((∑ ms1 : witnessTypes.Seed, (∑ ms0 : witnessTypes.Seed,
          if ms0 = ms1 then (0 : ℝ) else (if b then (0 : ℝ) else 1)) /
            (Fintype.card witnessTypes.Seed : ℝ)) /
          (Fintype.card witnessTypes.Seed : ℝ)) = (1 / 4 : ℝ) := by
      rw [show (∑ b : Bool, (uniform Bool b).toReal * _) =
          ∑ b : Bool, (uniform Bool b).toReal * (if b then (0 : ℝ) else 1 / 2) from
        Finset.sum_congr rfl fun b _ => congrArg ((uniform Bool b).toReal * ·) (by
          rw [hcardSeed]; simpa only [Nat.cast_ofNat] using hinner b)]
      rw [Fintype.sum_bool]
      simp [uniform_apply, ENNReal.toReal_inv]; norm_num
    simp_rw [hb, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  exact ⟨hdiag, htot, hnocoll, by linarith⟩

end SharedTableWitness

end Xiphos.QROM
