module

public import Mathlib.Tactic.NormNum
public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model
public import Xiphos.Security.Game01
public import Xiphos.Security.Game12
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Stateful Adaptive Phase 1 and Standalone Real-or-Random KEM Security

This module complements `Xiphos.Security.UnifiedROM` in three directions:

* **Stateful adaptive Phase 1 (`AdaptivePhase1CcaAdversary`, `adaptivePhase1Game0Dist`).**
  Phase 1 receives `PreChallengeView T M` (i.e., `PublicView T M` without the not-yet-created
  challenge), makes adaptive queries to all seven random oracles in `xiphosOracleSpec T` and to
  `O_Dec^{U12}` with no challenge exclusion, carries arbitrary state `St`, and outputs
  `(pt0, pt1, challengeIdx, epkStar)`. Challenge generation and Phase 2 then continue from `St`
  on the same oracle log, excluding `dq = challenge` in Phase 2, with budgets `q₁ + q₂ ≤ q`.
* **Standalone real-or-random KEM (`KemRorConfig`, `KemRorAdversary`, `kemRorRealDist`,
  `kemRorRandDist`, `kemRorAdvantage`).** Fixes `diversifiers` and `challengeIdx` selectively,
  mirroring `Xiphos.Spec.XiphosEncap` by manual alignment (this module does not import
  `Xiphos.Spec`): hands out `(ct*, K_b)` with `K_0 = H_ss(m*, H_ct(ct*))` and
  `K_1 ← uniform T.SharedSecret`, together with all seven random oracles and an
  explicit-rejection `O_Dec^{KEM}(d, ct)` oracle excluding `(d, ct) = (d_{j*}, ct*)`.
* **Concrete non-vacuity witness (`adaptiveWitnessAdversary`).** Demonstrates that Phase 1
  genuinely inspects both `PreChallengeView` and an oracle reply to select all four components
  of `ChallengeChoice` and that Phase 2 genuinely depends on the carried state `St`.

## Proof route

1. **Adaptive-to-selective reduction** (`adaptivePhase1_to_selective_prob_le`, *proven*):
   guesses `g : ChallengeChoice T M`, commutes challenge generation ahead of Phase 1 (charging
   `phase1CommErr` for Phase 1 hitting `m*`, `ct*`, `ss*`, or `dq.ctX = ct*`), and sums the
   per-guess selective distinguishing gaps (`adaptivePhase1_ind_cca2_u12_prob_le` chains into
   `UnifiedROM.xiphos_unified_rom_ind_cca2_u12_prob_le`).
2. **Standalone KEM RoR-CCA2** (`kemRor_cca2_advantage_le`, *proven*): folds real single-`matSeed`
   `H_div` decoupling and secret-free `O_Dec^{KEM}` simulation into `kem12_fixed_seed_aux`,
   then decouples `(r*, ss*)` via `Game234.runRandom_reprogram_dist_le` and
   `MLWR.mKey_listOwCpa_prob_le` (zero factor-of-`M` loss) with no AEAD assumptions.
3. **Standalone KEM RoR-CPA** (`kemRorCpa_advantage_le`, *proven*): specialization for `qD = 0`
   dropping `hDFR`, `hSpread`, and key-collision birthday terms.

## Residual assumptions and scope

* **Guessing loss:** `adaptivePhase1_ind_cca2_u12_prob_le` incurs the explicit factor
  `M * |Plaintext|^2 * |Epk|` when bounding the sum over `ChallengeChoice T M` by a uniform
  selective bound (plaintexts have type `T.Plaintext`, not `T.Msg`). At Zcash plaintext sizes
  this factor is vacuous; it proves a structural reduction to `UnifiedROM`, not tight adaptive
  security.
* **`pkh_d` omitted from `H_ss` and `H_KDF`:** matching `Xiphos.Spec.XiphosEncap`, `K_0` is
  `H_ss(m*, H_ct(ct*))` without `pkh_d`, and the hybrid layer feeds `H_KDF(ecdh_ss, epk, ss_X)`
  without `pkh_d`. Key binding in `kemRor_cca2_advantage_le` comes indirectly through `H_FO` and
  `H_ct` rather than direct `pkh_d` inclusion in `H_ss` or `H_KDF`.
* **Explicit-rejection `O_Dec^{KEM}` vs closure-based `XiphosDecap`:** draft `XiphosDecap`
  delegates diversifier extraction and accept/reject to the enclosing AEAD closure and uses
  `H_fb(z, cth)` only for `dummy_mat_seed`. `decapKemGame0Comp` models standalone explicit
  rejection (`Option T.SharedSecret`) rather than an implicit-rejection KEM key.
* **Unproved residual assumptions:** seed-visible Multi-Sample Decision-MLWR (`seededPke`),
  `genSecret` XOF pseudorandomness (`samplerDistAdvantage`), key-averaged multi-key DFR
  (`𝔼[pkeMaxKeyDfr] ≤ δ_DFR` in `kemRor_cca2_advantage_le`), ciphertext spreadness (`γ`),
  independent key sampling `(s, matSeed, z)` instead of `H_kg(sk)`, and classical ROM rather
  than superposition QROM. `adaptivePhase1_ind_cca2_u12_prob_le` additionally inherits the
  residual AEAD terms of `UnifiedROM.xiphos_unified_rom_ind_cca2_u12_prob_le`.
-/

namespace Xiphos.Security

open Finset Xiphos Xiphos.Oracle
open scoped ENNReal

/-! ## Shared `PMF`, oracle-log, and prefix helpers -/

/-- Upper bound on `pmfDist` after marginalizing out a finite first component `α`: the gap of
the marginals is at most the sum of the gaps of the indicator-filtered events. -/
private theorem pmfDist_map_snd_le_sum {α : Type*} [Fintype α] [DecidableEq α]
    (p q : PMF (α × Bool)) :
    pmfDist (p.map Prod.snd) (q.map Prod.snd) ≤
      ∑ a : α, pmfDist
        (p.map fun y => decide (y.1 = a) && y.2)
        (q.map fun y => decide (y.1 = a) && y.2) := by
  have hmarg (r : PMF (α × Bool)) :
      (r.map Prod.snd) true = ∑ a : α, (r.map fun y => decide (y.1 = a) && y.2) true := by
    rw [← pmf_toOuterMeasure_eq_map_true, PMF.toOuterMeasure_apply, tsum_fintype,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← pmf_toOuterMeasure_eq_map_true, PMF.toOuterMeasure_apply, tsum_fintype,
      Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [Set.indicator]
    · intro a' _ hne; simp [Set.indicator, hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hdir (r₁ r₂ : PMF (α × Bool))
      (hstep : ∀ a, (r₁.map fun y => decide (y.1 = a) && y.2) true ≤
        (r₂.map fun y => decide (y.1 = a) && y.2) true +
        pmfDist (p.map fun y => decide (y.1 = a) && y.2)
          (q.map fun y => decide (y.1 = a) && y.2)) :
      (r₁.map Prod.snd) true - (r₂.map Prod.snd) true ≤
        ∑ a : α, pmfDist (p.map fun y => decide (y.1 = a) && y.2)
          (q.map fun y => decide (y.1 = a) && y.2) := by
    rw [tsub_le_iff_left, hmarg r₁, hmarg r₂, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => hstep a
  exact max_le
    (hdir p q fun a => le_add_pmfDist _ _)
    (hdir q p fun a => le_add_pmfDist_symm _ _)

/-- Lookup in a concatenated oracle log checks the prefix `l₁` before falling back to `l₂`. -/
private theorem dlookup_append_eq' {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] (l₁ l₂ : spec.Log) (x : spec.Query) :
    (l₁ ++ l₂).dlookup x = match l₁.dlookup x with | some r => some r | none => l₂.dlookup x := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k, v⟩ := e
    by_cases hxk : x = k
    · subst hxk; simp [List.dlookup_cons_eq]
    · simp only [List.cons_append, List.dlookup, Ne.symm hxk, ↓reduceDIte]; exact ih

/-- Specialized `dlookup` skip lemma using `xiphosOracleSpec`'s default `DecidableEq`. -/
private theorem xdlookup_cons_ne {T : XiphosTypes} {a b : (xiphosOracleSpec T).Query}
    {v : (xiphosOracleSpec T).range b.1} {l : (xiphosOracleSpec T).Log} (h : a ≠ b) :
    (⟨b, v⟩ :: l).dlookup a = l.dlookup a := by
  simp [List.dlookup, h.symm]

/-- Specialized cached-query unfolding using `xiphosOracleSpec`'s default `DecidableEq`. -/
private theorem xrunRandom_query_some {T : XiphosTypes} {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {log : (xiphosOracleSpec T).Log} {r : (xiphosOracleSpec T).range i}
    (h : log.dlookup ⟨i, t⟩ = some r) :
    (MultiOracleComp.query i t k).runRandom log = (k r).runRandom log := by
  simp only [MultiOracleComp.runRandom, h]

/-- Specialized uncached-query unfolding using `xiphosOracleSpec`'s default `DecidableEq`. -/
private theorem xrunRandom_query_none {T : XiphosTypes} {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {log : (xiphosOracleSpec T).Log} (h : log.dlookup ⟨i, t⟩ = none) :
    (MultiOracleComp.query i t k).runRandom log =
      (uniform ((xiphosOracleSpec T).range i)).bind fun r =>
        (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log) := by
  simp only [MultiOracleComp.runRandom, h]

/-- Single-step support inversion for `MultiOracleComp.runRandom` on a `query` node. -/
private theorem runRandom_query_step' {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
    [∀ i, Nonempty (spec.range i)] {α : Type*} {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ ((MultiOracleComp.query i t k).runRandom log).support) :
    ∃ r l₁, (a, log') ∈ ((k r).runRandom l₁).support ∧
      ⟨⟨i, t⟩, r⟩ ∈ l₁ ∧ log ⊆ l₁ ∧ (∀ e ∈ l₁, e ∈ log ∨ e = ⟨⟨i, t⟩, r⟩) := by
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

/-- `initLog01` has pairwise distinct keys whenever `diversifiers` is injective. -/
private theorem initLog01_nodupKeys {T : XiphosTypes} {M : ℕ} (diversifiers : Fin M → T.Div)
    (rho : Fin M → T.Seed) (matSeed z : T.Seed) (hinj : Function.Injective diversifiers) :
    (initLog01 diversifiers rho matSeed z).NodupKeys := by
  rw [List.NodupKeys, initLog01, List.keys, List.map_map]
  exact (List.nodup_finRange M).map fun _ _ h =>
    hinj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2

/-- `initLog01` maps `H_div(matSeed, diversifiers j)` to `rho j` when `diversifiers` is
injective. -/
private theorem initLog01_dlookup_self {T : XiphosTypes} {M : ℕ} (diversifiers : Fin M → T.Div)
    (rho : Fin M → T.Seed) (matSeed z : T.Seed) (hinj : Function.Injective diversifiers)
    (j : Fin M) :
    (initLog01 diversifiers rho matSeed z).dlookup ⟨.H_div, (matSeed, diversifiers j)⟩ =
      some (rho j) :=
  Option.mem_def.mp (List.mem_dlookup (initLog01_nodupKeys diversifiers rho matSeed z hinj)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

/-- `initLog01` returns `none` on any key other than `H_div(matSeed, diversifiers j)`. -/
private theorem initLog01_dlookup_none {T : XiphosTypes} {M : ℕ} (diversifiers : Fin M → T.Div)
    (rho : Fin M → T.Seed) (matSeed z : T.Seed) (x : (xiphosOracleSpec T).Query)
    (hx : ∀ j : Fin M, x ≠ ⟨.H_div, (matSeed, diversifiers j)⟩) :
    (initLog01 diversifiers rho matSeed z).dlookup x = none := by
  rw [List.dlookup_eq_none]
  intro hmem
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  exact hx j hxe.symm

/-- `initLog01` contributes zero entries to every oracle other than `H_div`. -/
private theorem initLog01_count_ne_div {T : XiphosTypes} {M : ℕ} (diversifiers : Fin M → T.Div)
    (rho : Fin M → T.Seed) (matSeed z : T.Seed) {i : XiphosOracleId} (hi : i ≠ .H_div) :
    (initLog01 diversifiers rho matSeed z).count i = 0 := by
  simp only [initLog01, OracleSpec.Log.count, List.countP_map, List.countP_eq_zero]
  intro _ _; simp [hi.symm]

/-- `pkLog` has pairwise distinct keys whenever `pks` is injective. -/
private theorem pkLog_nodupKeys' {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (hinj : Function.Injective pks) :
    (pkLog pks pkhs).NodupKeys := by
  rw [List.NodupKeys, pkLog, List.keys, List.map_map]
  exact (List.nodup_finRange m).map fun _ _ h => hinj (eq_of_heq (Sigma.mk.inj h).2)

/-- `pkLog` maps `H_pk (pks j)` to `pkhs j` when `pks` is injective. -/
private theorem pkLog_dlookup_self' {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (hinj : Function.Injective pks) (j : Fin m) :
    (pkLog pks pkhs).dlookup ⟨.H_pk, pks j⟩ = some (pkhs j) :=
  Option.mem_def.mp (List.mem_dlookup (pkLog_nodupKeys' pks pkhs hinj)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

/-- `pkLog` returns `none` on any key other than `H_pk (pks j)`. -/
private theorem pkLog_dlookup_none' {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (x : (xiphosOracleSpec T).Query)
    (hx : ∀ j : Fin m, x ≠ ⟨.H_pk, pks j⟩) :
    (pkLog pks pkhs).dlookup x = none := by
  rw [List.dlookup_eq_none]
  intro hmem
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  exact hx j hxe.symm

/-- `pkLog` has count `m` on `H_pk` and `0` on every other oracle. -/
private theorem pkLog_count' {T : XiphosTypes} {m : ℕ} (pks : Fin m → T.Pk)
    (pkhs : Fin m → T.PkHash) (i : XiphosOracleId) :
    (pkLog pks pkhs).count i = if i = .H_pk then m else 0 := by
  by_cases hi : i = .H_pk
  · subst hi; simp [pkLog, OracleSpec.Log.count, List.countP_map, Function.comp_def]
  · simp only [hi, ↓reduceIte, pkLog, OracleSpec.Log.count, List.countP_map, List.countP_eq_zero]
    intro _ _; simp [Ne.symm hi]

/-- Running `queryDivSeedsFin matSeed m divs >>= cont` from a log disjoint from
`H_div(matSeed, divs j)` equals sampling `rho ← uniform (Fin m → T.Seed)` and running
`cont rho` from `initLog01 divs rho matSeed z ++ log`. -/
private theorem queryDivSeedsFin_bind_eq {T : XiphosTypes} (matSeed z : T.Seed) :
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
            (initLog01 divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast) matSeed z ++
              log)).map Prod.fst := by
      have hdisj' : ∀ j : Fin m,
          (⟨⟨.H_div, (matSeed, divs (Fin.last m))⟩, rhoLast⟩ :: log).dlookup
            ⟨.H_div, (matSeed, Fin.init divs j)⟩ = none := fun j => by
        have hne : (⟨.H_div, (matSeed, Fin.init divs j)⟩ : (xiphosOracleSpec T).Query) ≠
            ⟨.H_div, (matSeed, divs (Fin.last m))⟩ := fun h =>
          (Fin.castSucc_lt_last j).ne (hinj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
        simp only [List.dlookup, Ne.symm hne, ↓reduceDIte]; exact hdisj j.castSucc
      rw [queryDivSeedsFin_bind_eq matSeed z m (Fin.init divs) hinjInit _ hdisj']
      refine congrArg _ (funext fun rhoInit => runRandom_fst_congr _ fun x => ?_)
      rw [dlookup_append_eq' (l₁ := initLog01 _ _ _ _),
        dlookup_append_eq' (l₁ := initLog01 _ _ _ _)]
      by_cases hlast : x = ⟨.H_div, (matSeed, divs (Fin.last m))⟩
      · subst hlast
        have hnone := initLog01_dlookup_none (Fin.init divs) rhoInit matSeed z
          ⟨.H_div, (matSeed, divs (Fin.last m))⟩ fun j h =>
            (Fin.castSucc_lt_last j).ne (hinj (Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2).symm
        rw [hnone, initLog01_dlookup_self divs _ matSeed z hinj (Fin.last m)]
        simp [Fin.snoc_last]
      · by_cases hsome : ∃ j : Fin m, x = ⟨.H_div, (matSeed, Fin.init divs j)⟩
        · obtain ⟨j, rfl⟩ := hsome
          rw [initLog01_dlookup_self (Fin.init divs) rhoInit matSeed z hinjInit j]
          have hs := initLog01_dlookup_self divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast)
            matSeed z hinj j.castSucc
          rw [Fin.snoc_castSucc] at hs
          dsimp only [Fin.init]
          rw [hs]
        · push Not at hsome
          have h1 := initLog01_dlookup_none (Fin.init divs) rhoInit matSeed z x hsome
          have h2 := initLog01_dlookup_none divs (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast)
            matSeed z x fun j => Fin.lastCases hlast hsome j
          rw [h1, h2]; simp only [List.dlookup, Ne.symm hlast, ↓reduceDIte]
    simp_rw [hstep]
    rw [PMF.bind_comm]
    have hsplit : (uniform (Fin (m + 1) → T.Seed)).map
        (fun f => (Fin.init f, f (Fin.last m))) =
        (uniform (Fin m → T.Seed)).bind fun g =>
          (uniform T.Seed).map fun x => (g, x) :=
      uniform_fin_succ_split (M := m) (α := T.Seed)
    let F : (Fin (m + 1) → T.Seed) → PMF Bool := fun rho =>
      ((cont rho).runRandom (initLog01 divs rho matSeed z ++ log)).map Prod.fst
    calc ((uniform (Fin m → T.Seed)).bind fun rhoInit =>
            (uniform T.Seed).bind fun rhoLast =>
              F (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast))
        = (((uniform (Fin m → T.Seed)).bind fun rhoInit =>
              (uniform T.Seed).map fun rhoLast => (rhoInit, rhoLast)).bind fun p =>
            F (Fin.snoc (α := fun _ => T.Seed) p.1 p.2)) := by
          rw [PMF.bind_bind]
          refine congrArg _ (funext fun rhoInit => ?_)
          rw [PMF.bind_map]; rfl
      _ = _ := by
          rw [← hsplit, PMF.bind_map]
          refine congrArg _ (funext fun rho => ?_)
          change F (Fin.snoc (Fin.init rho) (rho (Fin.last m))) = F rho
          rw [Fin.snoc_init_self]

/-- Lift a pointwise `TwoSided` bound across a `PMF.bind`. -/
private theorem bind_two_dirs_le {α β₁ β₂ : Type*} (P : PMF α)
    (f : α → PMF β₁) (g h : α → PMF β₂)
    (Ef : Set β₁) (Eg Eh : Set β₂) (c : ℝ≥0∞)
    (hstep : ∀ a ∈ P.support,
      (f a).toOuterMeasure Ef ≤ (g a).toOuterMeasure Eg + (h a).toOuterMeasure Eh + c ∧
      (g a).toOuterMeasure Eg ≤ (f a).toOuterMeasure Ef + (h a).toOuterMeasure Eh + c) :
    (P.bind f).toOuterMeasure Ef ≤ (P.bind g).toOuterMeasure Eg + (P.bind h).toOuterMeasure Eh + c ∧
    (P.bind g).toOuterMeasure Eg ≤
      (P.bind f).toOuterMeasure Ef + (P.bind h).toOuterMeasure Eh + c :=
  let hone (u : α → PMF β₁) (v w : α → PMF β₂) (Eu : Set β₁) (Ev Ew : Set β₂)
      (hs : ∀ a ∈ P.support,
        (u a).toOuterMeasure Eu ≤ (v a).toOuterMeasure Ev + (w a).toOuterMeasure Ew + c) :
      (P.bind u).toOuterMeasure Eu ≤
        (P.bind v).toOuterMeasure Ev + (P.bind w).toOuterMeasure Ew + c := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine (ENNReal.tsum_le_tsum fun a => by
      by_cases ha : a ∈ P.support
      · exact mul_le_mul_right (hs a ha) _
      · simp [show P a = 0 by simpa [PMF.mem_support_iff] using ha]).trans_eq ?_
    simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]
  ⟨hone f g h Ef Eg Eh fun a ha => (hstep a ha).1,
   by
     rw [PMF.toOuterMeasure_bind_apply]
     refine (ENNReal.tsum_le_tsum fun a => by
       by_cases ha : a ∈ P.support
       · exact mul_le_mul_right (hstep a ha).2 _
       · simp [show P a = 0 by simpa [PMF.mem_support_iff] using ha]).trans_eq ?_
     simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]⟩

/-- Bound a `uniform` bind with two-sided error by charging `1` on a bad set `B` of measure `≤ δ`
and using `hgood` outside `B`. -/
private theorem uniform_bind_two_dirs_split_le {α β : Type*} [Fintype α] [Nonempty α]
    (f g h : α → PMF β) (E H : Set β) (B : Set α) {δ c : ℝ≥0∞}
    (hB : (uniform α).toOuterMeasure B ≤ δ)
    (hgood : ∀ a, a ∉ B →
      (f a).toOuterMeasure E ≤ (g a).toOuterMeasure E + (h a).toOuterMeasure H + c ∧
      (g a).toOuterMeasure E ≤ (f a).toOuterMeasure E + (h a).toOuterMeasure H + c) :
    ((uniform α).bind f).toOuterMeasure E ≤
      ((uniform α).bind g).toOuterMeasure E + ((uniform α).bind h).toOuterMeasure H + (δ + c) ∧
    ((uniform α).bind g).toOuterMeasure E ≤
      ((uniform α).bind f).toOuterMeasure E + ((uniform α).bind h).toOuterMeasure H + (δ + c) :=
  let hone (p q : α → PMF β)
      (hpq : ∀ a, a ∉ B →
        (p a).toOuterMeasure E ≤ (q a).toOuterMeasure E + (h a).toOuterMeasure H + c) :
      ((uniform α).bind p).toOuterMeasure E ≤
        ((uniform α).bind q).toOuterMeasure E + ((uniform α).bind h).toOuterMeasure H +
          (δ + c) := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' a, (uniform α) a * (p a).toOuterMeasure E
        ≤ ∑' a, (B.indicator (uniform α) a +
            (uniform α) a * ((q a).toOuterMeasure E + (h a).toOuterMeasure H + c)) :=
          ENNReal.tsum_le_tsum fun a => by
            by_cases ha : a ∈ B
            · rw [Set.indicator_of_mem ha]
              exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one (p a) E) _).trans_eq
                (mul_one _))
            · rw [Set.indicator_of_notMem ha, zero_add]; exact mul_le_mul_right (hpq a ha) _
      _ = (uniform α).toOuterMeasure B + (((uniform α).bind q).toOuterMeasure E +
            ((uniform α).bind h).toOuterMeasure H + c) := by
          simp_rw [ENNReal.tsum_add, mul_add, ENNReal.tsum_add, ← PMF.toOuterMeasure_apply,
            pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]
      _ ≤ _ := (add_le_add_left hB _).trans_eq (by ac_rfl)
  ⟨hone f g fun a ha => (hgood a ha).1, hone g f fun a ha => (hgood a ha).2⟩

/-- Pointwise `pmfDist` bound lifted across a `PMF.bind` with a constant error `ε`. -/
private theorem pmfDist_bind_const_le' {α : Type*} (μ : PMF α) (f g : α → PMF Bool) {ε : ℝ≥0∞}
    (h : ∀ a, pmfDist (f a) (g a) ≤ ε) :
    pmfDist (μ.bind f) (μ.bind g) ≤ ε :=
  (pmfDist_bind_le μ f g (fun _ => ε) h).trans (by rw [pmf_tsum_mul_const])

/-- Convert a two-sided outer-measure bound on `{y | f y = true}` into a `pmfDist` bound. -/
private theorem pmfDist_map_bool_le' {α β : Type*} (p : PMF α) (q : PMF β)
    (f : α → Bool) (g : β → Bool) {ε : ℝ≥0∞}
    (h1 : p.toOuterMeasure {y | f y = true} ≤ q.toOuterMeasure {y | g y = true} + ε)
    (h2 : q.toOuterMeasure {y | g y = true} ≤ p.toOuterMeasure {y | f y = true} + ε) :
    pmfDist (p.map f) (q.map g) ≤ ε := by
  rw [pmf_toOuterMeasure_eq_map_true p f, pmf_toOuterMeasure_eq_map_true q g] at h1 h2
  exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)

/-- Replace `pref >>= cont` by `cont b0` inside a two-sided `pmfDist` / bad-event bound using
`runRandom_bind_diff_le`. -/
private theorem two_dirs_bind_diff_le {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
    [∀ i, Nonempty (spec.range i)] {γ δ : Type}
    (pref : MultiOracleComp spec γ) (b0 : γ) (cont : γ → MultiOracleComp spec δ)
    (comp2 : MultiOracleComp spec δ) (log : spec.Log) (E : Set δ) (H : Set (δ × spec.Log))
    {ε c : ℝ≥0∞}
    (hbad : (pref.runRandom log).toOuterMeasure {y | y.1 ≠ b0} ≤ ε)
    (hih : ((cont b0).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
        (comp2.runRandom log).toOuterMeasure {y | y.1 ∈ E} +
          (comp2.runRandom log).toOuterMeasure H +
          c ∧
      (comp2.runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
        ((cont b0).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
          (comp2.runRandom log).toOuterMeasure H + c) :
    ((pref >>= cont).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
      (comp2.runRandom log).toOuterMeasure {y | y.1 ∈ E} + (comp2.runRandom log).toOuterMeasure H +
        (c + ε) ∧
    (comp2.runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
      ((pref >>= cont).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
        (comp2.runRandom log).toOuterMeasure H + (c + ε) := by
  have hd := runRandom_bind_diff_le pref b0 cont log E
  exact ⟨(hd.1.trans (add_le_add_right hbad _)).trans
      ((add_le_add_left hih.1 _).trans_eq (by ac_rfl)),
    (hih.2.trans (add_le_add_left (add_le_add_left (hd.2.trans (add_le_add_right hbad _)) _)
      _)).trans_eq
      (by ac_rfl)⟩

/-- Sequential composition of `CcaAdversary` computations. -/
def ccaBind {T : XiphosTypes} {α β : Type} (c : CcaAdversary T α)
    (f : α → CcaAdversary T β) : CcaAdversary T β :=
  match c with
  | .pure a => f a
  | .roQuery i t k => .roQuery i t fun r => ccaBind (k r) f
  | .decQuery q k => .decQuery q fun out => ccaBind (k out) f

/-- `ccaBind` adds the random-oracle and decryption query budgets of both phases. -/
theorem ccaBind_queryBound {T : XiphosTypes} {α β : Type} {c : CcaAdversary T α}
    {f : α → CcaAdversary T β} {qRO₁ qRO₂ : XiphosOracleId → ℕ} {qD₁ qD₂ : ℕ}
    (hc : CcaQueryBound c qRO₁ qD₁) (hf : ∀ a, CcaQueryBound (f a) qRO₂ qD₂) :
    CcaQueryBound (ccaBind c f) (fun i => qRO₁ i + qRO₂ i) (qD₁ + qD₂) := by
  induction hc with
  | pure a qRO qD => exact (hf a).mono (fun j => Nat.le_add_left _ _) (Nat.le_add_left _ _)
  | @roQuery i t k qRO qD _ ih =>
    have hupd : (fun j => Function.update qRO i (qRO i + 1) j + qRO₂ j) =
        Function.update (fun j => qRO j + qRO₂ j) i (qRO i + qRO₂ i + 1) := by
      funext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    rw [hupd]; exact CcaQueryBound.roQuery ih
  | @decQuery q k qRO qD _ ih =>
    rw [show qD + 1 + qD₂ = (qD + qD₂) + 1 by omega]
    exact CcaQueryBound.decQuery ih

/-! ## Stateful adaptive Phase 1 classical-ROM experiment -/

/-- Pre-challenge public view handed to Phase 1 before any challenge ciphertext exists:
the `M` target diversifiers, diversified public keys, and classical incoming viewing key `ivk_c`. -/
structure PreChallengeView (T : XiphosTypes) (M : ℕ) where
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- The `M` diversified Xiphos public keys `pk_{d_0}, ..., pk_{d_{M-1}}`. -/
  pubKeys : Fin M → T.Pk
  /-- Classical incoming viewing key `ivk_c`, explicitly exposed to the adversary. -/
  ivkC : T.ClassicalIvk

/-- Project a post-challenge `PublicView T M` down to its `PreChallengeView T M`. -/
def PublicView.toPreChallenge {T : XiphosTypes} {M : ℕ} (view : PublicView T M) :
    PreChallengeView T M where
  diversifiers := view.diversifiers
  pubKeys := view.pubKeys
  ivkC := view.ivkC

/-- The four challenge parameters chosen adaptively by Phase 1. -/
structure ChallengeChoice (T : XiphosTypes) (M : ℕ) where
  /-- Challenge plaintext for `b = false`. -/
  pt0 : T.Plaintext
  /-- Challenge plaintext for `b = true`. -/
  pt1 : T.Plaintext
  /-- Challenge diversifier index `j*`. -/
  challengeIdx : Fin M
  /-- Challenge classical ephemeral public key `epk*`. -/
  epkStar : T.Epk

instance (T : XiphosTypes) (M : ℕ) [DecidableEq T.Plaintext] :
    DecidableEq (ChallengeChoice T M) :=
  fun ⟨p0, p1, i, e⟩ ⟨p0', p1', i', e'⟩ =>
    if h1 : p0 = p0' then
      if h2 : p1 = p1' then
        if h3 : i = i' then
          if h4 : e = e' then isTrue (by subst h1 h2 h3 h4; rfl)
          else isFalse fun h => h4 (by cases h; rfl)
        else isFalse fun h => h3 (by cases h; rfl)
      else isFalse fun h => h2 (by cases h; rfl)
    else isFalse fun h => h1 (by cases h; rfl)

/-- Equivalence identifying `ChallengeChoice T M` with
`T.Plaintext × T.Plaintext × Fin M × T.Epk`. -/
def challengeChoiceEquiv (T : XiphosTypes) (M : ℕ) :
    ChallengeChoice T M ≃ T.Plaintext × T.Plaintext × Fin M × T.Epk where
  toFun g := (g.pt0, g.pt1, g.challengeIdx, g.epkStar)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

instance (T : XiphosTypes) (M : ℕ) [Fintype T.Plaintext] [Fintype T.Epk] :
    Fintype (ChallengeChoice T M) :=
  Fintype.ofEquiv _ (challengeChoiceEquiv T M).symm

/-- Exact cardinality of the Phase 1 choice space: `M * |Plaintext|^2 * |Epk|`. -/
theorem card_challengeChoice (T : XiphosTypes) (M : ℕ) [Fintype T.Plaintext] [Fintype T.Epk] :
    Fintype.card (ChallengeChoice T M) =
      M * Fintype.card T.Plaintext ^ 2 * Fintype.card T.Epk := by
  rw [Fintype.card_congr (challengeChoiceEquiv T M)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Replace the selective challenge fields `(pt0, pt1, challengeIdx, epkStar)` in `ucfg` by `g`. -/
def UnifiedConfig.withChoice {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (g : ChallengeChoice T M) :
    UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M where
  cfg := { ucfg.cfg with
    pt0 := g.pt0
    pt1 := g.pt1
    challengeIdx := g.challengeIdx
    epkStar := g.epkStar }
  encodePk_roundProd := ucfg.encodePk_roundProd
  encodeCt_encrypt := ucfg.encodeCt_encrypt
  diversifiers_injective := ucfg.diversifiers_injective

/-- Phase 1 return value carrying the chosen challenge tuple and arbitrary adversary state `St`. -/
structure Phase1Output (T : XiphosTypes) (M : ℕ) (St : Type) where
  /-- Adaptively chosen `(pt0, pt1, challengeIdx, epkStar)`. -/
  choice : ChallengeChoice T M
  /-- Arbitrary state carried from Phase 1 into Phase 2. -/
  st : St

/-- A stateful two-phase adaptive IND-CCA2 + U-12 adversary: Phase 1 receives
`PreChallengeView T M`, queries all seven random oracles and unguarded `O_Dec^{U12}`, outputs
`(choice, st)`, and Phase 2 continues from `st` and the challenge on the same oracle log with
combined budgets `q₁ + q₂ ≤ q`. -/
structure AdaptivePhase1CcaAdversary (T : XiphosTypes) (M : ℕ) where
  /-- State type carried from Phase 1 to Phase 2. -/
  St : Type
  /-- Phase 1 computation before the challenge exists. -/
  phase1 : PreChallengeView T M → CcaAdversary T (Phase1Output T M St)
  /-- Phase 2 computation receiving saved state `St` and the challenge ciphertext. -/
  phase2 : St → DecapQuery T → CcaAdversary T Bool
  /-- Per-oracle Phase 1 random-oracle query budget. -/
  qRO₁ : XiphosOracleId → ℕ
  /-- Phase 1 `O_Dec^{U12}` query budget. -/
  qD₁ : ℕ
  /-- Per-oracle Phase 2 random-oracle query budget. -/
  qRO₂ : XiphosOracleId → ℕ
  /-- Phase 2 `O_Dec^{U12}` query budget. -/
  qD₂ : ℕ
  /-- Total per-oracle random-oracle budget. -/
  qRO : XiphosOracleId → ℕ
  /-- Total `O_Dec^{U12}` budget. -/
  qD : ℕ
  /-- Phase 1 and Phase 2 random-oracle budgets sum within `qRO`. -/
  hBudgetRO : ∀ i, qRO₁ i + qRO₂ i ≤ qRO i
  /-- Phase 1 and Phase 2 decryption budgets sum within `qD`. -/
  hBudgetD : qD₁ + qD₂ ≤ qD
  /-- Phase 1 query-budget certificate on every pre-challenge view. -/
  phase1_queryBound : ∀ preView, CcaQueryBound (phase1 preView) qRO₁ qD₁
  /-- Phase 2 query-budget certificate on every saved state and challenge. -/
  phase2_queryBound : ∀ st ch, CcaQueryBound (phase2 st ch) qRO₂ qD₂

/-- Compile Phase 1 against real single-`matSeed` `O_Dec^{U12}` (`decapU12Game0Comp`) with no
challenge exclusion, since no challenge exists during Phase 1. -/
def compileCcaGame0NoChal {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) :
    CcaAdversary T α → MultiOracleComp (xiphosOracleSpec T) α
  | .pure a => .pure a
  | .roQuery i t k => .query i t fun r => compileCcaGame0NoChal alg s matSeed z ivkC (k r)
  | .decQuery dq k =>
      decapU12Game0Comp alg s matSeed z ivkC dq >>= fun out =>
        compileCcaGame0NoChal alg s matSeed z ivkC (k out)

/-- `compileCcaGame0` distributes over `ccaBind`. -/
private theorem compileCcaGame0_ccaBind {T : XiphosTypes} {α β : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (ch : DecapQuery T)
    (c : CcaAdversary T α) (f : α → CcaAdversary T β) :
    compileCcaGame0 alg s matSeed z ivkC ch (ccaBind c f) =
      compileCcaGame0 alg s matSeed z ivkC ch c >>= fun a =>
        compileCcaGame0 alg s matSeed z ivkC ch (f a) := by
  induction c with
  | pure _ => rfl
  | roQuery i t k ih =>
    dsimp only [ccaBind, compileCcaGame0, Bind.bind, MultiOracleComp.bind]
    congr 1; funext r; exact ih r
  | decQuery dq k ih =>
    dsimp only [ccaBind, compileCcaGame0]
    split_ifs
    · exact ih .botStage1
    · change (decapU12Game0Comp alg s matSeed z ivkC dq).bind
          (fun out => compileCcaGame0 alg s matSeed z ivkC ch (ccaBind (k out) f)) =
        ((decapU12Game0Comp alg s matSeed z ivkC dq).bind
          (fun out => compileCcaGame0 alg s matSeed z ivkC ch (k out))).bind
          (fun a => compileCcaGame0 alg s matSeed z ivkC ch (f a))
      have hassoc : ∀ {γ δ : Type} (u : MultiOracleComp (xiphosOracleSpec T) γ)
          (v : γ → MultiOracleComp (xiphosOracleSpec T) α)
          (w : α → MultiOracleComp (xiphosOracleSpec T) δ),
          u.bind (fun x => (v x).bind w) = (u.bind v).bind w := by
        intro _ _ u v w; induction u with
        | pure _ => rfl
        | query _ _ _ ihu =>
          dsimp only [MultiOracleComp.bind]; congr 1; funext r; exact ihu r
      rw [← hassoc]; congr 1; funext out; exact ih out

/-- `decapU12Game0Comp` satisfies `QueryBound` of at most `1` query to each of the 7 oracles. -/
private theorem decapU12Game0Comp_queryBound {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (dq : DecapQuery T) :
    (decapU12Game0Comp alg s matSeed z ivkC dq).QueryBound (fun _ => 1) := by
  dsimp only [decapU12Game0Comp]
  refine (MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query (q := fun _ => 0) fun _ => by
      cases alg.aeadDecrypt _ dq.aeadCt with
      | none => exact MultiOracleComp.QueryBound.pure (spec := xiphosOracleSpec T) _ _
      | some pt =>
        dsimp only
        split
        · cases alg.checkNote ivkC dq.epk pt <;>
            exact MultiOracleComp.QueryBound.pure (spec := xiphosOracleSpec T) _ _
        · exact MultiOracleComp.QueryBound.pure (spec := xiphosOracleSpec T) _ _).mono
    fun j => by cases j <;> simp [Function.update]

/-- `compileCcaGame0NoChal` increases every oracle's query count by at most `qRO i + qD`. -/
private theorem compileCcaGame0NoChal_queryBound {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk)
    {c : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound c qRO qD) :
    (compileCcaGame0NoChal alg s matSeed z ivkC c).QueryBound (fun i => qRO i + qD) := by
  induction hq with
  | pure a _ _ => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i _ _ _ _ _ ih =>
    exact (MultiOracleComp.QueryBound.query ih).mono fun j => by
      cases i <;> cases j <;> simp [Function.update]
  | @decQuery dq _ _ _ _ ih =>
    exact ((decapU12Game0Comp_queryBound alg s matSeed z ivkC dq).bind ih).mono
      fun j => by omega

/-- Full real single-`matSeed` adaptive Game 0 computation: derives `rho` via `H_div(matSeed, ·)`,
runs unguarded Phase 1 on `PreChallengeView T M`, generates the challenge for Phase 1's output
`(pt0, pt1, challengeIdx, epkStar)` on the same oracle log, and continues into guarded Phase 2. -/
def adaptivePhase1Game0Comp {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (s : T.SecretVec) (matSeed z : T.Seed) (mStar : T.Msg) (b : Bool)
    (A : AdaptivePhase1CcaAdversary T M) : MultiOracleComp (xiphosOracleSpec T) Bool :=
  let cfg := ucfg.cfg
  queryDivSeedsFin matSeed M cfg.diversifiers >>= fun rho =>
  let preView : PreChallengeView T M :=
    { diversifiers := cfg.diversifiers
      pubKeys := fun j => cfg.encodePk (rho j) (cfg.seededPke.keyCfg.roundProd (rho j) s)
      ivkC := cfg.ivkC }
  compileCcaGame0NoChal cfg.alg s matSeed z cfg.ivkC (A.phase1 preView) >>= fun out =>
  let g := out.choice
  let pkStar := cfg.alg.derivePk s (rho g.challengeIdx)
  .query .H_pk pkStar fun pkhStar =>
  .query .H_FO (mStar, pkhStar) fun rStar =>
  let ctRaw := cfg.seededPke.encrypt (rho g.challengeIdx)
    (cfg.seededPke.keyCfg.roundProd (rho g.challengeIdx) s) (cfg.genSecret rStar) mStar
  let ctStar := cfg.encodeCt ctRaw
  .query .H_ct ctStar fun cthStar =>
  .query .H_ss (mStar, cthStar) fun ssStar =>
  let ecdhSS := cfg.alg.kaAgree cfg.ivkC g.epkStar
  .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
  let pt := if b then g.pt1 else g.pt0
  let ch : DecapQuery T := ⟨g.epkStar, cfg.alg.aeadEncrypt kStar pt, ctStar⟩
  compileCcaGame0 cfg.alg s matSeed z cfg.ivkC ch (A.phase2 out.st ch)

/-- **Real single-`matSeed` stateful adaptive Phase 1 Game 0 distribution.** Samples `s`,
`matSeed`, `z`, and `mStar` independently (idealizing `H_kg(sk)`), then executes
`adaptivePhase1Game0Comp` from the empty random-oracle log `[]`. -/
noncomputable def adaptivePhase1Game0Dist {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : AdaptivePhase1CcaAdversary T M) (b : Bool) : PMF Bool :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z =>
        (uniform T.Msg).bind fun mStar =>
          ((adaptivePhase1Game0Comp ucfg s matSeed z mStar b A).runRandom []).map Prod.fst

/-- Selective guessing adversary for a fixed `g : ChallengeChoice T M`: runs Phase 1 on
`view.toPreChallenge`, runs Phase 2 if Phase 1 chooses `g`, and otherwise returns `false`. -/
def toSelectiveAdversary {T : XiphosTypes} {M : ℕ} [DecidableEq T.Plaintext]
    (A : AdaptivePhase1CcaAdversary T M) (g : ChallengeChoice T M) :
    UnifiedCcaAdversary T M where
  run view :=
    ccaBind (A.phase1 view.toPreChallenge) fun out =>
      if out.choice = g then A.phase2 out.st view.challenge else .pure false
  qRO := A.qRO
  qD := A.qD
  queryBound view :=
    (ccaBind_queryBound (A.phase1_queryBound view.toPreChallenge) fun out => by
      split_ifs
      · exact A.phase2_queryBound out.st view.challenge
      · exact CcaQueryBound.pure false A.qRO₂ A.qD₂).mono A.hBudgetRO A.hBudgetD

/-- Error term for commuting challenge generation `(H_FO, H_ct, H_ss, H_KDF)` ahead of Phase 1
and guarding `dq = challenge` during Phase 1 (discharged via `H_ct`). -/
noncomputable def phase1CommErr {T : XiphosTypes} (qRO₁ : XiphosOracleId → ℕ) (qD₁ : ℕ)
    (γ : ℝ≥0∞) : ℝ≥0∞ :=
  ((qRO₁ .H_FO + qRO₁ .H_ss + 2 * qD₁ : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
  ((qRO₁ .H_ct + qD₁ : ℕ) : ℝ≥0∞) * γ +
  ((qRO₁ .H_KDF + qD₁ : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret

/-- The four challenge-dependent random-oracle keys inserted after Phase 1. -/
private def chalBadKeys {T : XiphosTypes} (pkhStar : T.PkHash) (ctStar : T.Ct)
    (ecdhSS : T.ClassicalSS) (epkStar : T.Epk) (mStar : T.Msg) (cthStar : T.CtHash)
    (ssStar : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
  {⟨.H_FO, (mStar, pkhStar)⟩, ⟨.H_ct, ctStar⟩, ⟨.H_ss, (mStar, cthStar)⟩,
   ⟨.H_KDF, (ecdhSS, epkStar, ssStar)⟩}

/-- The four-entry challenge oracle log appended after Phase 1 (or prepended before Phase 1). -/
private def chalLog {T : XiphosTypes} (pkhStar : T.PkHash) (ctStar : T.Ct)
    (ecdhSS : T.ClassicalSS) (epkStar : T.Epk) (mStar : T.Msg) (rStar : T.FoRand)
    (cthStar : T.CtHash) (ssStar : T.SharedSecret) (kStar : T.AeadKey) :
    (xiphosOracleSpec T).Log :=
  [⟨⟨.H_KDF, (ecdhSS, epkStar, ssStar)⟩, kStar⟩,
   ⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩,
   ⟨⟨.H_ct, ctStar⟩, cthStar⟩,
   ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩]

/-- Commuting a dummy query `x` from before `A` to after `A` preserves any continuation `f` that
depends on the final oracle log only through `dlookup`. -/
private theorem runRandom_comm_dummy_query {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
    [∀ i, Nonempty (spec.range i)] {α β : Type*}
    (A : MultiOracleComp spec α) (x : spec.Query)
    (f : α → spec.Log → PMF β)
    (hf : ∀ a l₁ l₂, (∀ q, l₁.dlookup q = l₂.dlookup q) → f a l₁ = f a l₂)
    (log : spec.Log) :
    ((MultiOracleComp.query x.1 x.2 fun _ => A).runRandom log).bind (fun y => f y.1 y.2) =
    ((A >>= fun a => MultiOracleComp.query x.1 x.2 fun _ => .pure a).runRandom log).bind
      (fun y => f y.1 y.2) := by
  induction A generalizing log with
  | pure _ => rfl
  | query i t k ih =>
    simp only [Bind.bind, MultiOracleComp.bind]
    by_cases hxt : (⟨i, t⟩ : spec.Query) = x
    · subst hxt
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r =>
        conv_lhs => rw [runRandom_query_some hlook, runRandom_query_some hlook]
        conv_rhs => rw [runRandom_query_some hlook]
        have hstep := ih r log
        dsimp only at hstep
        rwa [runRandom_query_some hlook] at hstep
      | none =>
        conv_lhs => rw [runRandom_query_none hlook]
        conv_rhs => rw [runRandom_query_none hlook]
        rw [PMF.bind_bind, PMF.bind_bind]
        refine congrArg _ (funext fun r => ?_)
        have hstep := ih r (⟨⟨i, t⟩, r⟩ :: log)
        have hself : (⟨⟨i, t⟩, r⟩ :: log).dlookup ⟨i, t⟩ = some r := by simp
        conv_lhs at hstep => rw [runRandom_query_some hself]
        conv_lhs => rw [runRandom_query_some hself]
        dsimp only [Bind.bind, MultiOracleComp.bind] at hstep ⊢
        exact hstep
    · cases hlx : log.dlookup x with
      | some rx =>
        cases hlt : log.dlookup ⟨i, t⟩ with
        | some rt =>
          conv_lhs => rw [runRandom_query_some hlx, runRandom_query_some hlt]
          conv_rhs => rw [runRandom_query_some hlt]
          have hstep := ih rt log
          rwa [runRandom_query_some hlx] at hstep
        | none =>
          conv_lhs => rw [runRandom_query_some hlx, runRandom_query_none hlt]
          conv_rhs => rw [runRandom_query_none hlt]
          rw [PMF.bind_bind, PMF.bind_bind]
          refine congrArg _ (funext fun rt => ?_)
          have hstep := ih rt (⟨⟨i, t⟩, rt⟩ :: log)
          rwa [runRandom_query_some (by rw [dlookup_cons_ne' (Ne.symm hxt), hlx])] at hstep
      | none =>
        cases hlt : log.dlookup ⟨i, t⟩ with
        | some rt =>
          have hstep := ih rt log
          conv_lhs at hstep => rw [runRandom_query_none hlx, PMF.bind_bind]
          conv_lhs =>
            rw [runRandom_query_none hlx, PMF.bind_bind]
            arg 2; ext rx; arg 1
            rw [runRandom_query_some (by rw [dlookup_cons_ne' hxt, hlt])]
          conv_rhs => rw [runRandom_query_some hlt]
          dsimp only [Bind.bind, MultiOracleComp.bind] at hstep ⊢
          exact hstep
        | none =>
          have hswap (rx : spec.range x.1) (rt : spec.range i) :
              (((k rt).runRandom (⟨⟨i, t⟩, rt⟩ :: ⟨x, rx⟩ :: log)).bind fun y => f y.1 y.2) =
              (((k rt).runRandom (⟨x, rx⟩ :: ⟨⟨i, t⟩, rt⟩ :: log)).bind fun y => f y.1 y.2) := by
            have hcongr : ∀ {C : MultiOracleComp spec α} {l₁ l₂ : spec.Log},
                (∀ q, l₁.dlookup q = l₂.dlookup q) →
                (C.runRandom l₁).bind (fun y => f y.1 y.2) =
                (C.runRandom l₂).bind (fun y => f y.1 y.2) := by
              intro C; induction C with
              | pure a =>
                intro l₁ l₂ hq; simp only [MultiOracleComp.runRandom, PMF.pure_bind]
                exact hf a l₁ l₂ hq
              | query j u g ihg =>
                intro l₁ l₂ hq; simp only [MultiOracleComp.runRandom, hq ⟨j, u⟩]
                cases l₂.dlookup ⟨j, u⟩ with
                | some r => exact ihg r hq
                | none =>
                  rw [PMF.bind_bind, PMF.bind_bind]
                  refine congrArg _ (funext fun r => ihg r fun q => ?_)
                  by_cases hqj : q = ⟨j, u⟩
                  · subst hqj; simp
                  · rw [dlookup_cons_ne' hqj, dlookup_cons_ne' hqj, hq q]
            exact hcongr fun q => by
              by_cases hq1 : q = ⟨i, t⟩
              · subst hq1; simp [dlookup_cons_ne' hxt]
              · by_cases hq2 : q = x
                · subst hq2; simp [dlookup_cons_ne' (Ne.symm hxt)]
                · simp [dlookup_cons_ne' hq1, dlookup_cons_ne' hq2]
          rw [runRandom_query_none hlx, runRandom_query_none hlt, PMF.bind_bind, PMF.bind_bind]
          trans ((uniform (spec.range x.1)).bind fun rx => (uniform (spec.range i)).bind fun rt =>
              ((k rt).runRandom (⟨⟨i, t⟩, rt⟩ :: ⟨x, rx⟩ :: log)).bind fun y => f y.1 y.2)
          · refine congrArg _ (funext fun rx => ?_)
            rw [runRandom_query_none (by rw [dlookup_cons_ne' hxt, hlt]), PMF.bind_bind]
          · rw [PMF.bind_comm]
            refine congrArg _ (funext fun rt => ?_)
            have hstep := ih rt (⟨⟨i, t⟩, rt⟩ :: log)
            rw [runRandom_query_none (by rw [dlookup_cons_ne' (Ne.symm hxt), hlx]),
              PMF.bind_bind] at hstep
            exact (congrArg _ (funext fun rx => hswap rx rt)).trans hstep

/-- Two-log identical-until-bad coupling for a `MultiOracleComp` with arbitrary continuations:
if `logA` and `logB` agree outside `K` and `logB` carries fixed values on `K`, then running
`B >>= contA` from `logA` and `B >>= contB` from `logB` differs by at most `Pr_{logA}[B queries K]`
plus the expectation of `err` on runs that avoid `K`. -/
private theorem runRandom_couple_cont_le {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
    [∀ i, Nonempty (spec.range i)] {α : Type*}
    (B : MultiOracleComp spec α) (K : Set spec.Query)
    (valOf : ∀ x : spec.Query, spec.range x.1)
    (contA contB : α → spec.Log → PMF Bool) (err : α → spec.Log → ℝ≥0∞)
    (logA logB : spec.Log)
    (hagree : ∀ x, x ∉ K → logA.dlookup x = logB.dlookup x)
    (hfixed : ∀ x ∈ K, logB.dlookup x = some (valOf x))
    (hcont : ∀ a lA lB, (∀ x, x ∉ K → lA.dlookup x = lB.dlookup x) →
      (∀ x ∈ K, lB.dlookup x = some (valOf x)) →
      (∀ x ∈ K, x ∉ lA.keys) → pmfDist (contA a lA) (contB a lB) ≤ err a lA)
    (hK0 : ∀ x ∈ K, x ∉ logA.keys) :
    pmfDist ((B.runRandom logA).bind fun y => contA y.1 y.2)
      ((B.runRandom logB).bind fun y => contB y.1 y.2) ≤
      ∑' y, (B.runRandom logA) y *
        (letI := Classical.propDecidable; if ∃ x ∈ K, x ∈ y.2.keys then 1 else err y.1 y.2) := by
  classical
  induction B generalizing logA logB with
  | pure a =>
    simp only [MultiOracleComp.runRandom, PMF.pure_bind]
    rw [tsum_eq_single (a, logA) fun y hy => by simp [PMF.pure_apply_of_ne _ _ hy]]
    have hnone : ¬ ∃ x ∈ K, x ∈ logA.keys := fun ⟨x, hx, hm⟩ => hK0 x hx hm
    rw [ite_eq_right hnone, PMF.pure_apply_self, one_mul]
    exact hcont a logA logB hagree hfixed hK0
  | query i t k ih =>
    by_cases hK : (⟨i, t⟩ : spec.Query) ∈ K
    · refine (pmfDist_le_one _ _).trans ?_
      have hone : ∀ y ∈ ((MultiOracleComp.query i t k).runRandom logA).support,
          (if ∃ x ∈ K, x ∈ y.2.keys then (1 : ℝ≥0∞) else err y.1 y.2) = 1 := fun y hs => by
        obtain ⟨_, _, h1, hm, _, _⟩ := runRandom_query_step' hs
        exact ite_eq_left ⟨⟨i, t⟩, hK, List.mem_keys_of_mem (runRandom_log_subset h1 hm)⟩
      calc (1 : ℝ≥0∞) = ∑' y, ((MultiOracleComp.query i t k).runRandom logA) y * 1 := by
            simp [PMF.tsum_coe]
        _ ≤ _ := le_of_eq (tsum_congr fun y => by
            by_cases hy : y ∈ ((MultiOracleComp.query i t k).runRandom logA).support
            · rw [hone y hy]
            · simp [show ((MultiOracleComp.query i t k).runRandom logA) y = 0 by
                simpa [PMF.mem_support_iff] using hy])
    · simp only [MultiOracleComp.runRandom, hagree ⟨i, t⟩ hK]
      cases hlook : logB.dlookup ⟨i, t⟩ with
      | some r => exact ih r logA logB hagree hfixed hK0
      | none =>
        simp only [PMF.bind_bind]
        refine (pmfDist_bind_le (uniform (spec.range i)) _ _
          (fun r => ∑' y, ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: logA)) y *
            (if ∃ x ∈ K, x ∈ y.2.keys then 1 else err y.1 y.2)) fun r =>
            ih r _ _
              (fun x hx => by
                by_cases hxt : x = ⟨i, t⟩
                · subst hxt; simp
                · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, hagree x hx])
              (fun x hx => by
                have hne : x ≠ ⟨i, t⟩ := fun h => hK (h ▸ hx)
                rw [dlookup_cons_ne' hne]; exact hfixed x hx)
              (fun x hx hm => (List.mem_cons.mp hm).elim
                (fun h => hK (by simpa [h] using hx)) (hK0 x hx))).trans_eq ?_
        simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
        rw [ENNReal.tsum_comm]

/-- Phase 1 coupling between unguarded `compileCcaGame0NoChal` on `logA` (without `K`) and
challenge-guarded `compileCcaGame0 ... ch` on `logB` (agreeing outside `K` and fixed to `valOf` on
`K`), charging `Pr_{logA}[Phase 1 queries K]`. Any Phase 1 call to `dq.ctX = ch.ctX` queries
`.H_ct ch.ctX ∈ K` and triggers the bad event immediately. -/
private theorem commute_phase1_game0_le {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (ch : DecapQuery T)
    (K : Set (xiphosOracleSpec T).Query)
    (valOf : ∀ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1)
    (hctMem : (⟨.H_ct, ch.ctX⟩ : (xiphosOracleSpec T).Query) ∈ K)
    (c : CcaAdversary T α) (contA contB : α → (xiphosOracleSpec T).Log → PMF Bool)
    (logA logB : (xiphosOracleSpec T).Log)
    (hagree : ∀ x, x ∉ K → logA.dlookup x = logB.dlookup x)
    (hfixed : ∀ x ∈ K, logB.dlookup x = some (valOf x))
    (hcont : ∀ a lA lB, (∀ x, x ∉ K → lA.dlookup x = lB.dlookup x) →
      (∀ x ∈ K, lB.dlookup x = some (valOf x)) →
      (∀ x ∈ K, x ∉ lA.keys) → contA a lA = contB a lB)
    (hK0 : ∀ x ∈ K, x ∉ logA.keys) :
    pmfDist (((compileCcaGame0NoChal alg s matSeed z ivkC c).runRandom logA).bind
        fun y => contA y.1 y.2)
      (((compileCcaGame0 alg s matSeed z ivkC ch c).runRandom logB).bind
        fun y => contB y.1 y.2) ≤
      ((compileCcaGame0NoChal alg s matSeed z ivkC c).runRandom logA).toOuterMeasure
        {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction c generalizing logA logB with
  | pure a =>
    simp only [compileCcaGame0NoChal, compileCcaGame0, MultiOracleComp.runRandom, PMF.pure_bind]
    rw [hcont a logA logB hagree hfixed hK0, pmfDist_self]; exact zero_le
  | roQuery i t k ih =>
    dsimp only [compileCcaGame0NoChal, compileCcaGame0]
    by_cases hK : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∈ K
    · have hone : ((MultiOracleComp.query i t fun r =>
          compileCcaGame0NoChal alg s matSeed z ivkC (k r)).runRandom logA).toOuterMeasure
          {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hs =>
          let ⟨_, _, h1, hm, _, _⟩ := runRandom_query_step' hs
          ⟨⟨i, t⟩, hK, List.mem_keys_of_mem (runRandom_log_subset h1 hm)⟩
      rw [hone]; exact pmfDist_le_one _ _
    · simp only [MultiOracleComp.runRandom, hagree ⟨i, t⟩ hK]
      cases logB.dlookup ⟨i, t⟩ with
      | some r => exact ih r logA logB hagree hfixed hK0
      | none =>
        simp only [PMF.bind_bind]
        refine (pmfDist_bind_le (uniform ((xiphosOracleSpec T).range i)) _ _
          (fun r => ((compileCcaGame0NoChal alg s matSeed z ivkC (k r)).runRandom
            (⟨⟨i, t⟩, r⟩ :: logA)).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys}) fun r =>
            ih r _ _
              (fun x hx => by
                by_cases hxt : x = ⟨i, t⟩
                · subst hxt; simp
                · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, hagree x hx])
              (fun x hx => by
                have hne : x ≠ ⟨i, t⟩ := fun h => hK (h ▸ hx)
                rw [dlookup_cons_ne' hne]; exact hfixed x hx)
              (fun x hx hm => (List.mem_cons.mp hm).elim
                (fun h => hK (by simpa [h] using hx)) (hK0 x hx))).trans_eq ?_
        rw [PMF.toOuterMeasure_bind_apply]
  | decQuery dq k ih =>
    dsimp only [compileCcaGame0NoChal, compileCcaGame0]
    by_cases hch : dq = ch
    · have hone : (((decapU12Game0Comp alg s matSeed z ivkC dq >>= fun out =>
          compileCcaGame0NoChal alg s matSeed z ivkC (k out)).runRandom logA)).toOuterMeasure
          {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 := by
        rw [hch]
        refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hs => ?_
        dsimp only [decapU12Game0Comp, Bind.bind, MultiOracleComp.bind] at hs
        obtain ⟨_, _, h1, hm, _, _⟩ := runRandom_query_step' hs
        exact ⟨⟨.H_ct, ch.ctX⟩, hctMem, List.mem_keys_of_mem (runRandom_log_subset h1 hm)⟩
      rw [hone]; exact pmfDist_le_one _ _
    · rw [ite_eq_right hch, runRandom_bind (spec := xiphosOracleSpec T),
        runRandom_bind (spec := xiphosOracleSpec T), PMF.bind_bind, PMF.bind_bind]
      let B := decapU12Game0Comp alg s matSeed z ivkC dq
      refine (runRandom_couple_cont_le B K valOf
        (fun out l => ((compileCcaGame0NoChal alg s matSeed z ivkC (k out)).runRandom l).bind
          fun w => contA w.1 w.2)
        (fun out l => ((compileCcaGame0 alg s matSeed z ivkC ch (k out)).runRandom l).bind
          fun w => contB w.1 w.2)
        (fun out l => ((compileCcaGame0NoChal alg s matSeed z ivkC (k out)).runRandom
          l).toOuterMeasure
          {w | ∃ x ∈ K, x ∈ w.2.keys})
        logA logB hagree hfixed
        (fun out lA lB hag hfx hK => ih out lA lB hag hfx hK) hK0).trans ?_
      rw [PMF.toOuterMeasure_bind_apply]
      refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
      dsimp only
      split_ifs with hhit
      · obtain ⟨x, hxK, hxm⟩ := hhit
        obtain ⟨_, hv⟩ := List.mem_keys.mp hxm
        refine le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hs => ?_).symm
        exact ⟨x, hxK, List.mem_keys_of_mem (runRandom_log_subset hs hv)⟩
      · exact le_rfl

/-- Probability that a fixed Phase 1 log `log` hits `chalBadKeys` under uniform independent
`(mStar, rStar, cthStar, ssStar)` is bounded by `phase1CommErr` (using `hSpread` on `ct*`). -/
private theorem chalBadKeys_uniform_prob_le {T : XiphosTypes} (alg : XiphosAlg T)
    (_ : T.SecretVec) (pkStar : T.Pk) (pkhStar : T.PkHash) (ecdhSS : T.ClassicalSS)
    (epkStar : T.Epk) (l : (xiphosOracleSpec T).Log) {γ : ℝ≥0∞}
    (hSpread : ∀ pk m' ct,
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ) :
    ((uniform T.Msg).bind fun mStar =>
      (uniform T.FoRand).bind fun rStar =>
        (uniform T.CtHash).bind fun cthStar =>
          (uniform T.SharedSecret).map fun ssStar =>
            letI := Classical.propDecidable
            decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar) ecdhSS
              epkStar mStar cthStar ssStar, x ∈ l.keys)) true ≤
      (l.count .H_FO : ℝ≥0∞) / Fintype.card T.Msg +
      (l.count .H_ss : ℝ≥0∞) / Fintype.card T.Msg +
      (l.count .H_ct : ℝ≥0∞) * γ +
      (l.count .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
  classical
  have hmem (i : XiphosOracleId) (β : Type) (f : (xiphosOracleSpec T).domain i → β)
      [Fintype β] [Nonempty β] :
      (uniform β).toOuterMeasure {b | ∃ t, ⟨i, t⟩ ∈ l.keys ∧ f t = b} ≤
        (l.count i : ℝ≥0∞) / Fintype.card β := by
    rw [uniform_apply_set]; gcongr; exact_mod_cast ncard_log_proj_le l i f
  have hct (mStar : T.Msg) :
      (uniform T.FoRand).toOuterMeasure
        {r | (⟨.H_ct, alg.pkeEncrypt r pkStar mStar⟩ : (xiphosOracleSpec T).Query) ∈ l.keys} ≤
        (l.count .H_ct : ℝ≥0∞) * γ := by
    let ctList : List T.Ct := l.keys.filterMap fun q =>
      match q with | ⟨.H_ct, ct⟩ => some ct | _ => none
    let S : Set T.Ct := {ct | (⟨.H_ct, ct⟩ : (xiphosOracleSpec T).Query) ∈ l.keys}
    have hS_eq : S = ctList.toFinset := by
      ext ct; simp only [S, ctList, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
        List.mem_filterMap]
      exact ⟨fun h => ⟨⟨.H_ct, ct⟩, h, rfl⟩,
        fun ⟨q, hq, hmatch⟩ => by
          cases q with | mk i t => cases i <;> simp at hmatch; subst hmatch; exact hq⟩
    have hfin : S.Finite := by rw [hS_eq]; exact Finset.finite_toSet _
    have hcard : S.ncard ≤ l.count .H_ct := by
      have h1 := ncard_log_proj_le l .H_ct (fun ct => ct)
      refine (Set.ncard_le_ncard ?_ ?_).trans h1
      · intro ct hct; exact ⟨ct, hct, rfl⟩
      · change ({b | ∃ t, ⟨.H_ct, t⟩ ∈ l.keys ∧ t = b} : Set T.Ct).Finite
        have heq : {b | ∃ t, ⟨.H_ct, t⟩ ∈ l.keys ∧ t = b} = S := by
          ext b; simp [S]
        rwa [heq]
    have hsub : {r : T.FoRand | alg.pkeEncrypt r pkStar mStar ∈ S} =
        ⋃ ct ∈ hfin.toFinset, {r : T.FoRand | alg.pkeEncrypt r pkStar mStar = ct} := by
      ext r; simp [hfin.mem_toFinset]
    change (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pkStar mStar ∈ S} ≤ _
    rw [hsub]
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ct _ => hSpread pkStar mStar ct).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard' : hfin.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card S hfin).symm
    rw [hcard']; gcongr
  rw [PMF.bind_apply]
  classical
  have hbound : ∑' mStar, (uniform T.Msg) mStar *
      ((uniform T.FoRand).bind fun rStar =>
        (uniform T.CtHash).bind fun cthStar =>
          (uniform T.SharedSecret).map fun ssStar =>
            decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar) ecdhSS
              epkStar mStar cthStar ssStar, x ∈ l.keys)) true ≤
      (uniform T.Msg).toOuterMeasure {m | ∃ t, ⟨.H_FO, t⟩ ∈ l.keys ∧ t.1 = m} +
      (uniform T.Msg).toOuterMeasure {m | ∃ t, ⟨.H_ss, t⟩ ∈ l.keys ∧ t.1 = m} +
      (l.count .H_ct : ℝ≥0∞) * γ +
      (uniform T.SharedSecret).toOuterMeasure {ss | ∃ t, ⟨.H_KDF, t⟩ ∈ l.keys ∧ t.2.2 = ss} := by
    let E_FO : Set T.Msg := {m | ∃ t, ⟨.H_FO, t⟩ ∈ l.keys ∧ t.1 = m}
    let E_ss : Set T.Msg := {m | ∃ t, ⟨.H_ss, t⟩ ∈ l.keys ∧ t.1 = m}
    let E_kdf : Set T.SharedSecret := {ss | ∃ t, ⟨.H_KDF, t⟩ ∈ l.keys ∧ t.2.2 = ss}
    refine (ENNReal.tsum_le_tsum (g := fun mStar =>
      (uniform T.Msg) mStar *
        (E_FO.indicator (fun _ => 1) mStar + E_ss.indicator (fun _ => 1) mStar +
         (l.count .H_ct : ℝ≥0∞) * γ + (uniform T.SharedSecret).toOuterMeasure E_kdf))
      fun mStar => ?_).trans_eq ?_
    · by_cases hFO : mStar ∈ E_FO
      · calc _ ≤ (uniform T.Msg) mStar * 1 := mul_le_mul_right (PMF.coe_le_one _ true) _
          _ ≤ (uniform T.Msg) mStar *
                (E_FO.indicator (fun _ => 1) mStar + E_ss.indicator (fun _ => 1) mStar +
                 (l.count .H_ct : ℝ≥0∞) * γ + (uniform T.SharedSecret).toOuterMeasure E_kdf) := by
              rw [Set.indicator_of_mem hFO]; gcongr
              exact le_add_right (le_add_right (le_add_right le_rfl))
      · by_cases hss : mStar ∈ E_ss
        · calc _ ≤ (uniform T.Msg) mStar * 1 := mul_le_mul_right (PMF.coe_le_one _ true) _
            _ ≤ (uniform T.Msg) mStar *
                  (E_FO.indicator (fun _ => 1) mStar + E_ss.indicator (fun _ => 1) mStar +
                   (l.count .H_ct : ℝ≥0∞) * γ + (uniform T.SharedSecret).toOuterMeasure E_kdf) := by
                rw [Set.indicator_of_mem hss]; gcongr
                exact (le_add_self).trans (le_add_right (le_add_right le_rfl))
        · refine mul_le_mul_right ?_ _
          rw [Set.indicator_of_notMem hFO, Set.indicator_of_notMem hss, zero_add, zero_add]
          let E_ct : Set T.FoRand :=
            {r | (⟨.H_ct, alg.pkeEncrypt r pkStar mStar⟩ : (xiphosOracleSpec T).Query) ∈ l.keys}
          rw [PMF.bind_apply]
          refine (ENNReal.tsum_le_tsum (g := fun rStar =>
            E_ct.indicator (uniform T.FoRand) rStar +
              (uniform T.FoRand) rStar * (uniform T.SharedSecret).toOuterMeasure E_kdf)
            fun rStar => ?_).trans ?_
          · by_cases hctr : rStar ∈ E_ct
            · calc _ ≤ (uniform T.FoRand) rStar * 1 :=
                      mul_le_mul_right (PMF.coe_le_one _ true) _
                _ ≤ E_ct.indicator (uniform T.FoRand) rStar +
                      (uniform T.FoRand) rStar * (uniform T.SharedSecret).toOuterMeasure E_kdf := by
                    rw [Set.indicator_of_mem hctr]; simp
            · refine (mul_le_mul_right ?_ _).trans (le_add_self)
              rw [PMF.bind_apply]
              refine (ENNReal.tsum_le_tsum fun cthStar => mul_le_mul_right ?_ _).trans_eq
                (pmf_tsum_mul_const _ _)
              rw [← pmf_toOuterMeasure_eq_map_true]
              refine (uniform T.SharedSecret).toOuterMeasure.mono fun ssStar hs => ?_
              rcases (decide_eq_true_iff.mp hs) with ⟨x, hx, hxm⟩
              rcases hx with rfl | rfl | rfl | rfl
              · exact absurd ⟨(mStar, pkhStar), hxm, rfl⟩ hFO
              · exact absurd hxm hctr
              · exact absurd ⟨(mStar, cthStar), hxm, rfl⟩ hss
              · exact ⟨(ecdhSS, epkStar, ssStar), hxm, rfl⟩
          · rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, pmf_tsum_mul_const]
            exact add_le_add_left (hct mStar) _
    · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
      have hInd (E : Set T.Msg) :
          ∑' m, (uniform T.Msg) m * E.indicator (fun _ => (1 : ℝ≥0∞)) m =
            (uniform T.Msg).toOuterMeasure E := by
        rw [PMF.toOuterMeasure_apply]
        exact tsum_congr fun m => by by_cases hm : m ∈ E <;> simp [Set.indicator, hm]
      rw [hInd E_FO, hInd E_ss]
  exact hbound.trans (add_le_add (add_le_add (add_le_add
    (hmem .H_FO T.Msg Prod.fst) (hmem .H_ss T.Msg Prod.fst)) le_rfl)
    (hmem .H_KDF T.SharedSecret fun t => t.2.2))

/-- Lookup inside `chalLog` returns the exact programmed value for each of the four distinct
challenge oracle identifiers. -/
private theorem chalLog_dlookup {T : XiphosTypes} (pkhStar : T.PkHash) (ctStar : T.Ct)
    (ecdhSS : T.ClassicalSS) (epkStar : T.Epk) (mStar : T.Msg) (rStar : T.FoRand)
    (cthStar : T.CtHash) (ssStar : T.SharedSecret) (kStar : T.AeadKey) :
    let L := chalLog pkhStar ctStar ecdhSS epkStar mStar rStar cthStar ssStar kStar
    L.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = some rStar ∧
    L.dlookup ⟨.H_ct, ctStar⟩ = some cthStar ∧
    L.dlookup ⟨.H_ss, (mStar, cthStar)⟩ = some ssStar ∧
    L.dlookup ⟨.H_KDF, (ecdhSS, epkStar, ssStar)⟩ = some kStar ∧
    ∀ x, x ∉ chalBadKeys pkhStar ctStar ecdhSS epkStar mStar cthStar ssStar →
      L.dlookup x = none := by
  refine ⟨by simp [chalLog], by simp [chalLog], by simp [chalLog], by simp [chalLog], ?_⟩
  intro x hx
  simp only [chalLog, List.dlookup]
  have h1 : x ≠ ⟨.H_KDF, (ecdhSS, epkStar, ssStar)⟩ := fun h => hx (by simp [chalBadKeys, h])
  have h2 : x ≠ ⟨.H_ss, (mStar, cthStar)⟩ := fun h => hx (by simp [chalBadKeys, h])
  have h3 : x ≠ ⟨.H_ct, ctStar⟩ := fun h => hx (by simp [chalBadKeys, h])
  have h4 : x ≠ ⟨.H_FO, (mStar, pkhStar)⟩ := fun h => hx (by simp [chalBadKeys, h])
  simp [h1.symm, h2.symm, h3.symm, h4.symm]

/-- Helper relating a post-Phase-1 4-query challenge tail on `l₁` to uniform sampling of
`(rStar, cthStar, ssStar, kStar)` followed by prepending `chalLog`, losing at most the
probability that `chalBadKeys` intersects `l₁.keys`. -/
private theorem chalTail_vs_uniform_le {T : XiphosTypes} (alg : XiphosAlg T)
    (_ : T.SecretVec) (pkStar : T.Pk) (pkhStar : T.PkHash) (ecdhSS : T.ClassicalSS)
    (epkStar : T.Epk) (mStar : T.Msg) (l₁ : (xiphosOracleSpec T).Log)
    (cont : T.FoRand → T.CtHash → T.SharedSecret → T.AeadKey →
      (xiphosOracleSpec T).Log → PMF Bool) :
    pmfDist
      (((MultiOracleComp.query .H_FO (mStar, pkhStar) fun rStar =>
          .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
          .query .H_ss (mStar, cthStar) fun ssStar =>
          .query .H_KDF (ecdhSS, epkStar, ssStar) fun kStar =>
          .pure (rStar, cthStar, ssStar, kStar)).runRandom l₁).bind fun y =>
        cont y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2)
      ((uniform T.FoRand).bind fun rStar =>
        (uniform T.CtHash).bind fun cthStar =>
          (uniform T.SharedSecret).bind fun ssStar =>
            (uniform T.AeadKey).bind fun kStar =>
              cont rStar cthStar ssStar kStar
                (chalLog pkhStar (alg.pkeEncrypt rStar pkStar mStar) ecdhSS epkStar mStar
                  rStar cthStar ssStar kStar ++ l₁)) ≤
      ((uniform T.FoRand).bind fun rStar =>
        (uniform T.CtHash).bind fun cthStar =>
          (uniform T.SharedSecret).map fun ssStar =>
            letI := Classical.propDecidable
            decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar) ecdhSS
              epkStar mStar cthStar ssStar, x ∈ l₁.keys)) true := by
  have hmapTrue (rStar : T.FoRand) (cthStar : T.CtHash)
      (hconst : ∀ ssStar : T.SharedSecret,
        ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar) ecdhSS
          epkStar mStar cthStar ssStar, x ∈ l₁.keys) :
      ((uniform T.SharedSecret).map fun ssStar =>
        letI := Classical.propDecidable
        decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
          ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys)) true = 1 := by
    rw [PMF.map_apply]
    convert PMF.tsum_coe (uniform T.SharedSecret) using 1
    refine tsum_congr fun ssStar => ?_
    have hd : (letI := Classical.propDecidable
      decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
        ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys)) = true :=
      letI := Classical.propDecidable; decide_eq_true (hconst ssStar)
    simp only [hd, ↓reduceIte]
  by_cases hFO : (⟨.H_FO, (mStar, pkhStar)⟩ : (xiphosOracleSpec T).Query) ∈ l₁.keys
  · refine (pmfDist_le_one _ _).trans ?_
    rw [PMF.bind_apply]
    have h1 : ∀ rStar, ((uniform T.CtHash).bind fun cthStar =>
        (uniform T.SharedSecret).map fun ssStar =>
          letI := Classical.propDecidable
          decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
            ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys)) true = 1 := fun rStar => by
      rw [PMF.bind_apply]
      have hc : ∀ cthStar, (uniform T.CtHash) cthStar *
          ((uniform T.SharedSecret).map fun ssStar =>
            letI := Classical.propDecidable
            decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
              ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys)) true =
          (uniform T.CtHash) cthStar := fun cthStar => by
        rw [hmapTrue rStar cthStar (fun _ => ⟨_, by simp [chalBadKeys], hFO⟩), mul_one]
      exact (tsum_congr hc).trans (PMF.tsum_coe _)
    have hr : ∀ rStar, (uniform T.FoRand) rStar *
        ((uniform T.CtHash).bind fun cthStar =>
          (uniform T.SharedSecret).map fun ssStar =>
            letI := Classical.propDecidable
            decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
              ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys)) true =
        (uniform T.FoRand) rStar := fun rStar => by rw [h1 rStar, mul_one]
    exact ((tsum_congr hr).trans (PMF.tsum_coe _)).ge
  · have hFOnone : l₁.dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none :=
      List.dlookup_eq_none.mpr hFO
    rw [xrunRandom_query_none hFOnone, PMF.bind_bind]
    refine (pmfDist_bind_le (uniform T.FoRand) _ _ _ fun rStar => ?_).trans_eq
      (by rw [PMF.bind_apply])
    by_cases hct : (⟨.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩ :
        (xiphosOracleSpec T).Query) ∈ l₁.keys
    · refine (pmfDist_le_one _ _).trans ?_
      rw [PMF.bind_apply]
      have hc : ∀ cthStar, (uniform T.CtHash) cthStar *
          ((uniform T.SharedSecret).map fun ssStar =>
            letI := Classical.propDecidable
            decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
              ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys)) true =
          (uniform T.CtHash) cthStar := fun cthStar => by
        rw [hmapTrue rStar cthStar (fun _ => ⟨_, by simp [chalBadKeys], hct⟩), mul_one]
      exact ((tsum_congr hc).trans (PMF.tsum_coe _)).ge
    · have hctnone : (⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ :: l₁).dlookup
          ⟨.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩ = none := by
        rw [xdlookup_cons_ne (by intro h; cases h)]; exact List.dlookup_eq_none.mpr hct
      rw [xrunRandom_query_none hctnone, PMF.bind_bind]
      refine (pmfDist_bind_le (uniform T.CtHash) _ _ _ fun cthStar => ?_).trans_eq
        (by rw [PMF.bind_apply])
      by_cases hss : (⟨.H_ss, (mStar, cthStar)⟩ : (xiphosOracleSpec T).Query) ∈ l₁.keys
      · refine (pmfDist_le_one _ _).trans
          (hmapTrue rStar cthStar (fun _ => ⟨_, by simp [chalBadKeys], hss⟩)).ge
      · have hssnone : (⟨⟨.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩, cthStar⟩ ::
            ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ :: l₁).dlookup ⟨.H_ss, (mStar, cthStar)⟩ = none := by
          rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h)]
          exact List.dlookup_eq_none.mpr hss
        rw [xrunRandom_query_none hssnone, PMF.bind_bind]
        refine (pmfDist_bind_le (uniform T.SharedSecret) _ _
          (fun ssStar =>
            letI := Classical.propDecidable
            if ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
                ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys then 1 else 0)
          fun ssStar => ?_).trans_eq
          (by
            rw [PMF.map_apply]
            refine tsum_congr fun ssStar => ?_
            let := Classical.propDecidable
            have hd : decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
                ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys) = true ↔
                ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
                  ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys := decide_eq_true_iff
            by_cases h : ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
                ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys
            · rw [ite_eq_left h, mul_one, ite_eq_left (hd.mpr h).symm]
            · rw [ite_eq_right h, mul_zero, ite_eq_right (fun he => h (hd.mp he.symm))])
        by_cases hkdf : (⟨.H_KDF, (ecdhSS, epkStar, ssStar)⟩ :
            (xiphosOracleSpec T).Query) ∈ l₁.keys
        · refine (pmfDist_le_one _ _).trans_eq ?_
          exact (ite_eq_left (show ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkStar mStar)
            ecdhSS epkStar mStar cthStar ssStar, x ∈ l₁.keys from
            ⟨_, by simp [chalBadKeys], hkdf⟩)).symm
        · have hkdfnone : (⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩ ::
              ⟨⟨.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩, cthStar⟩ ::
              ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ :: l₁).dlookup
              ⟨.H_KDF, (ecdhSS, epkStar, ssStar)⟩ = none := by
            rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h),
              xdlookup_cons_ne (by intro h; cases h)]
            exact List.dlookup_eq_none.mpr hkdf
          rw [xrunRandom_query_none hkdfnone, PMF.bind_bind]
          simp only [MultiOracleComp.runRandom, PMF.pure_bind, chalLog, List.cons_append,
            List.nil_append]
          change pmfDist _ _ ≤ _; rw [pmfDist_self]; exact zero_le

/-- **Adaptive-to-selective reduction (Game 0).** For any stateful `AdaptivePhase1CcaAdversary A`,
its distinguishing gap in real single-`matSeed` `adaptivePhase1Game0Dist` is bounded by the sum
over all `g : ChallengeChoice T M` of the selective distinguishing gaps of
`toSelectiveAdversary A g` in `unifiedGame0Dist (ucfg.withChoice g)`, plus
`2 * (1 + |ChallengeChoice T M|) * phase1CommErr`. -/
theorem adaptivePhase1_to_selective_prob_le {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    [Fintype T.Plaintext] [Nonempty T.Plaintext] [DecidableEq T.Plaintext]
    [Fintype T.Epk] [Nonempty T.Epk]
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {γ : ℝ≥0∞}
    (hSpread : ∀ pk m' ct,
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : AdaptivePhase1CcaAdversary T M) :
    pmfDist (adaptivePhase1Game0Dist ucfg A false) (adaptivePhase1Game0Dist ucfg A true) ≤
      (∑ g : ChallengeChoice T M,
        pmfDist (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) false)
          (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) true)) +
      2 * ((1 + Fintype.card (ChallengeChoice T M) : ℕ) : ℝ≥0∞) *
        phase1CommErr (T := T) A.qRO₁ A.qD₁ γ := by
  classical
  let cfg := ucfg.cfg; let alg := cfg.alg
  let preViewOf (s : T.SecretVec) (rho : Fin M → T.Seed) : PreChallengeView T M :=
    { diversifiers := cfg.diversifiers
      pubKeys := fun j => cfg.encodePk (rho j) (cfg.seededPke.keyCfg.roundProd (rho j) s)
      ivkC := cfg.ivkC }
  let phase2Of (s : T.SecretVec) (matSeed z : T.Seed) (rho : Fin M → T.Seed)
      (mStar : T.Msg) (b : Bool) (g : ChallengeChoice T M) (st : A.St)
      (rStar : T.FoRand) (cthStar : T.CtHash) (ssStar : T.SharedSecret) (kStar : T.AeadKey)
      (log : (xiphosOracleSpec T).Log) : PMF Bool :=
    let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho g.challengeIdx)) mStar
    let ch : DecapQuery T :=
      ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0), ctStar⟩
    ((compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 st ch)).runRandom log).map Prod.fst
  let adaptPair (b : Bool) : PMF (ChallengeChoice T M × Bool) :=
    cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform T.Seed).bind fun matSeed =>
        (uniform T.Seed).bind fun z =>
          (uniform (Fin M → T.Seed)).bind fun rho =>
            let log0 := initLog01 cfg.diversifiers rho matSeed z
            let P1 := compileCcaGame0NoChal alg s matSeed z cfg.ivkC (A.phase1 (preViewOf s rho))
            (P1.runRandom log0).bind fun y =>
              let g := y.1.choice
              let pkStar := alg.derivePk s (rho g.challengeIdx)
              let ecdhSS := alg.kaAgree cfg.ivkC g.epkStar
              (uniform T.Msg).bind fun mStar =>
                ((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
                  .query .H_FO (mStar, pkhStar) fun rStar =>
                  let ctStar := alg.pkeEncrypt rStar pkStar mStar
                  .query .H_ct ctStar fun cthStar =>
                  .query .H_ss (mStar, cthStar) fun ssStar =>
                  .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
                  let ch : DecapQuery T :=
                    ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0), ctStar⟩
                  compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)).runRandom
                    y.2).map fun w => (g, w.1)
  have hAdaptEq (b : Bool) : adaptivePhase1Game0Dist ucfg A b = (adaptPair b).map Prod.snd := by
    dsimp only [adaptivePhase1Game0Dist, adaptPair]
    simp_rw [PMF.map_bind]
    refine congrArg _ (funext fun s => congrArg _ (funext fun matSeed =>
      congrArg _ (funext fun z => ?_)))
    have hq := queryDivSeedsFin_bind_eq matSeed z M cfg.diversifiers ucfg.diversifiers_injective
      [] (fun _ => rfl)
    calc ((uniform T.Msg).bind fun mStar =>
            PMF.map Prod.fst ((adaptivePhase1Game0Comp ucfg s matSeed z mStar b A).runRandom []))
        = (uniform T.Msg).bind fun mStar =>
            (uniform (Fin M → T.Seed)).bind fun rho =>
              ((compileCcaGame0NoChal alg s matSeed z cfg.ivkC
                (A.phase1 (preViewOf s rho))).runRandom
                  (initLog01 cfg.diversifiers rho matSeed z)).bind fun y =>
                ((MultiOracleComp.query .H_pk (alg.derivePk s (rho y.1.choice.challengeIdx))
                  fun pkhStar =>
                  .query .H_FO (mStar, pkhStar) fun rStar =>
                  let ctStar := alg.pkeEncrypt rStar
                    (alg.derivePk s (rho y.1.choice.challengeIdx)) mStar
                  .query .H_ct ctStar fun cthStar =>
                  .query .H_ss (mStar, cthStar) fun ssStar =>
                  .query .H_KDF (alg.kaAgree cfg.ivkC y.1.choice.epkStar,
                    y.1.choice.epkStar, ssStar) fun kStar =>
                  let ch : DecapQuery T :=
                    ⟨y.1.choice.epkStar, alg.aeadEncrypt kStar
                      (if b then y.1.choice.pt1 else y.1.choice.pt0), ctStar⟩
                  compileCcaGame0 alg s matSeed z cfg.ivkC ch
                    (A.phase2 y.1.st ch)).runRandom y.2).map Prod.fst := by
          refine congrArg _ (funext fun mStar => ?_)
          rw [adaptivePhase1Game0Comp, hq]
          simp_rw [List.append_nil, runRandom_bind, PMF.map_bind]
          refine congrArg _ (funext fun rho => congrArg _ (funext fun y => ?_))
          have hct : ∀ rStar,
              cfg.encodeCt (cfg.seededPke.encrypt (rho y.1.choice.challengeIdx)
                (cfg.seededPke.keyCfg.roundProd (rho y.1.choice.challengeIdx) s)
                (cfg.genSecret rStar) mStar) =
              alg.pkeEncrypt rStar (alg.derivePk s (rho y.1.choice.challengeIdx)) mStar :=
            fun rStar => ucfg.encodeCt_encrypt s (rho y.1.choice.challengeIdx) rStar mStar
          dsimp only [cfg, alg] at hct ⊢
          simp_rw [hct]
      _ = _ := by
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun rho => ?_)
          rw [PMF.bind_comm]
          exact congrArg _ (funext fun y => congrArg _ (funext fun mStar => by
            simp only [PMF.map_comp, Function.comp_def]))
  let insertPair (b : Bool) : PMF (ChallengeChoice T M × Bool) :=
    cfg.pke.keyCfg.secretDist.bind fun s =>
      (uniform T.Seed).bind fun matSeed =>
        (uniform T.Seed).bind fun z =>
          (uniform (Fin M → T.Seed)).bind fun rho =>
            let log0 := initLog01 cfg.diversifiers rho matSeed z
            let P1 := compileCcaGame0NoChal alg s matSeed z cfg.ivkC (A.phase1 (preViewOf s rho))
            (P1.runRandom log0).bind fun y =>
              let g := y.1.choice
              let pkStar := alg.derivePk s (rho g.challengeIdx)
              let ecdhSS := alg.kaAgree cfg.ivkC g.epkStar
              ((MultiOracleComp.query .H_pk pkStar .pure).runRandom y.2).bind fun wp =>
                (uniform T.Msg).bind fun mStar =>
                  (uniform T.FoRand).bind fun rStar =>
                    (uniform T.CtHash).bind fun cthStar =>
                      (uniform T.SharedSecret).bind fun ssStar =>
                        (uniform T.AeadKey).bind fun kStar =>
                          let ctStar := alg.pkeEncrypt rStar pkStar mStar
                          let log' := chalLog wp.1 ctStar ecdhSS g.epkStar mStar rStar
                            cthStar ssStar kStar ++ wp.2
                          (phase2Of s matSeed z rho mStar b g y.1.st rStar cthStar ssStar kStar
                            log').map fun out => (g, out)
  -- Helper: count bound on any log obtained from Phase 1 plus one `H_pk` query.
  have hP1Bad (s : T.SecretVec) (matSeed z : T.Seed) (rho : Fin M → T.Seed)
      (g : ChallengeChoice T M) (pkhStar : T.PkHash)
      (y : Phase1Output T M A.St × (xiphosOracleSpec T).Log)
      (hy : y ∈ ((compileCcaGame0NoChal alg s matSeed z cfg.ivkC
        (A.phase1 (preViewOf s rho))).runRandom
          (initLog01 cfg.diversifiers rho matSeed z)).support)
      (l : (xiphosOracleSpec T).Log)
      (hcntEq : ∀ i, i ≠ .H_pk → l.count i = y.2.count i) :
      ((uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.SharedSecret).map fun ssStar =>
              decide (∃ x ∈ chalBadKeys pkhStar
                (alg.pkeEncrypt rStar (alg.derivePk s (rho g.challengeIdx)) mStar)
                (alg.kaAgree cfg.ivkC g.epkStar) g.epkStar
                mStar cthStar ssStar, x ∈ l.keys)) true ≤
        phase1CommErr (T := T) A.qRO₁ A.qD₁ γ := by
    have hqb := compileCcaGame0NoChal_queryBound alg s matSeed z cfg.ivkC
      (A.phase1_queryBound (preViewOf s rho))
    have hcnt (i : XiphosOracleId) (hdiv : i ≠ .H_div) (hpk : i ≠ .H_pk) :
        l.count i ≤ A.qRO₁ i + A.qD₁ := by
      rw [hcntEq i hpk]
      have := runRandom_log_count_le hqb hy i
      rw [initLog01_count_ne_div _ _ _ _ hdiv, zero_add] at this
      exact this
    refine (chalBadKeys_uniform_prob_le alg s _ _ _ _ l hSpread).trans ?_
    have hFO := hcnt .H_FO (by decide) (by decide)
    have hss := hcnt .H_ss (by decide) (by decide)
    have hct := hcnt .H_ct (by decide) (by decide)
    have hkdf := hcnt .H_KDF (by decide) (by decide)
    dsimp only [phase1CommErr]
    rw [show (l.count .H_FO : ℝ≥0∞) / Fintype.card T.Msg +
          (l.count .H_ss : ℝ≥0∞) / Fintype.card T.Msg =
          ((l.count .H_FO + l.count .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg by
        rw [Nat.cast_add, ENNReal.add_div]]
    rw [show A.qRO₁ .H_FO + A.qRO₁ .H_ss + 2 * A.qD₁ =
      (A.qRO₁ .H_FO + A.qD₁) + (A.qRO₁ .H_ss + A.qD₁) by omega]
    gcongr
  -- Compare `adaptPair b` to `insertPair b` (error `phase1CommErr`, no `|G|` factor).
  have hAdaptInsert (b : Bool) :
      pmfDist ((adaptPair b).map Prod.snd) ((insertPair b).map Prod.snd) ≤
        phase1CommErr (T := T) A.qRO₁ A.qD₁ γ := by
    simp only [adaptPair, insertPair, PMF.map_bind]
    refine pmfDist_bind_const_le' _ _ _ fun s =>
      pmfDist_bind_const_le' _ _ _ fun matSeed =>
      pmfDist_bind_const_le' _ _ _ fun z =>
      pmfDist_bind_const_le' _ _ _ fun rho => ?_
    refine (pmfDist_bind_le' _ _ _ (fun _ => phase1CommErr (T := T) A.qRO₁ A.qD₁ γ)
      fun y hy => ?_).trans (by rw [pmf_tsum_mul_const])
    let g := y.1.choice
    let pkStar := alg.derivePk s (rho g.challengeIdx)
    let ecdhSS := alg.kaAgree cfg.ivkC g.epkStar
    have hpkStep :
        ((uniform T.Msg).bind fun mStar =>
          (((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
            .query .H_FO (mStar, pkhStar) fun rStar =>
            .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
            .query .H_ss (mStar, cthStar) fun ssStar =>
            .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
            let ch : DecapQuery T :=
              ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0),
                alg.pkeEncrypt rStar pkStar mStar⟩
            compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)).runRandom
              y.2).map Prod.fst)) =
        ((MultiOracleComp.query .H_pk pkStar .pure).runRandom y.2).bind fun wp =>
          (uniform T.Msg).bind fun mStar =>
            (((MultiOracleComp.query .H_FO (mStar, wp.1) fun rStar =>
              .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
              .query .H_ss (mStar, cthStar) fun ssStar =>
              .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
              .pure (rStar, cthStar, ssStar, kStar)).runRandom wp.2).bind fun w =>
              phase2Of s matSeed z rho mStar b g y.1.st w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2) := by
      have hrew (mStar : T.Msg) :
          (((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
            .query .H_FO (mStar, pkhStar) fun rStar =>
            .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
            .query .H_ss (mStar, cthStar) fun ssStar =>
            .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
            let ch : DecapQuery T :=
              ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0),
                alg.pkeEncrypt rStar pkStar mStar⟩
            compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)).runRandom
              y.2).map Prod.fst) =
          ((MultiOracleComp.query .H_pk pkStar .pure).runRandom y.2).bind fun wp =>
            (((MultiOracleComp.query .H_FO (mStar, wp.1) fun rStar =>
              .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
              .query .H_ss (mStar, cthStar) fun ssStar =>
              .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
              .pure (rStar, cthStar, ssStar, kStar)).runRandom wp.2).bind fun w =>
              phase2Of s matSeed z rho mStar b g y.1.st w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2) := by
        cases hlook : y.2.dlookup ⟨.H_pk, pkStar⟩ with
        | some pkh =>
          rw [xrunRandom_query_some hlook, xrunRandom_query_some hlook]
          have hcomp :
              (MultiOracleComp.query .H_FO (mStar, pkh) fun rStar =>
                .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
                .query .H_ss (mStar, cthStar) fun ssStar =>
                .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
                let ch : DecapQuery T :=
                  ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0),
                    alg.pkeEncrypt rStar pkStar mStar⟩
                compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)) =
              ((MultiOracleComp.query .H_FO (mStar, pkh) fun rStar =>
                .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
                .query .H_ss (mStar, cthStar) fun ssStar =>
                .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
                .pure (rStar, cthStar, ssStar, kStar)) >>= fun w =>
                let ch : DecapQuery T :=
                  ⟨g.epkStar, alg.aeadEncrypt w.2.2.2 (if b then g.pt1 else g.pt0),
                    alg.pkeEncrypt w.1 pkStar mStar⟩
                compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)) := rfl
          rw [hcomp, runRandom_bind, PMF.map_bind]
          change _ = ((PMF.pure (pkh, y.2)).bind _)
          rw [PMF.pure_bind]
        | none =>
          rw [xrunRandom_query_none hlook, xrunRandom_query_none hlook, PMF.map_bind, PMF.bind_bind]
          refine congrArg _ (funext fun pkh => ?_)
          have hcomp :
              (MultiOracleComp.query .H_FO (mStar, pkh) fun rStar =>
                .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
                .query .H_ss (mStar, cthStar) fun ssStar =>
                .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
                let ch : DecapQuery T :=
                  ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0),
                    alg.pkeEncrypt rStar pkStar mStar⟩
                compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)) =
              ((MultiOracleComp.query .H_FO (mStar, pkh) fun rStar =>
                .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
                .query .H_ss (mStar, cthStar) fun ssStar =>
                .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
                .pure (rStar, cthStar, ssStar, kStar)) >>= fun w =>
                let ch : DecapQuery T :=
                  ⟨g.epkStar, alg.aeadEncrypt w.2.2.2 (if b then g.pt1 else g.pt0),
                    alg.pkeEncrypt w.1 pkStar mStar⟩
                compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)) := rfl
          rw [hcomp, runRandom_bind, PMF.map_bind]
          change _ = ((PMF.pure (pkh, ⟨⟨.H_pk, pkStar⟩, pkh⟩ :: y.2)).bind _)
          rw [PMF.pure_bind]
      simp_rw [hrew]; exact PMF.bind_comm _ _ _
    have hmapL :
        (uniform T.Msg).bind (fun mStar =>
          ((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
            .query .H_FO (mStar, pkhStar) fun rStar =>
            let ctStar := alg.pkeEncrypt rStar pkStar mStar
            .query .H_ct ctStar fun cthStar =>
            .query .H_ss (mStar, cthStar) fun ssStar =>
            .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
            let ch : DecapQuery T :=
              ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0), ctStar⟩
            compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)).runRandom
              y.2).map fun w => w.1) = _ := hpkStep
    simp_rw [PMF.map_comp]
    have hEqL :
        ((uniform T.Msg).bind fun mStar =>
          ((MultiOracleComp.query .H_pk pkStar fun pkhStar =>
            .query .H_FO (mStar, pkhStar) fun rStar =>
            .query .H_ct (alg.pkeEncrypt rStar pkStar mStar) fun cthStar =>
            .query .H_ss (mStar, cthStar) fun ssStar =>
            .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
            let ch : DecapQuery T :=
              ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0),
                alg.pkeEncrypt rStar pkStar mStar⟩
            compileCcaGame0 alg s matSeed z cfg.ivkC ch (A.phase2 y.1.st ch)).runRandom
              y.2).map (Prod.snd ∘ fun w => (g, w.1))) = _ := hmapL
    rw [hEqL]
    change pmfDist _ ((MultiOracleComp.query .H_pk pkStar .pure).runRandom y.2 |>.bind fun wp =>
      (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.SharedSecret).bind fun ssStar =>
              (uniform T.AeadKey).bind fun kStar =>
                (phase2Of s matSeed z rho mStar b g y.1.st rStar cthStar ssStar kStar
                  (chalLog wp.1 (alg.pkeEncrypt rStar pkStar mStar) ecdhSS g.epkStar
                    mStar rStar cthStar ssStar kStar ++ wp.2)).map id) ≤ _
    simp_rw [PMF.map_id]
    refine (pmfDist_bind_le' ((MultiOracleComp.query .H_pk pkStar .pure).runRandom y.2) _ _
      (fun _ => phase1CommErr (T := T) A.qRO₁ A.qD₁ γ) fun wp hwp => ?_).trans
      (by rw [pmf_tsum_mul_const])
    have hcntEq : ∀ i, i ≠ .H_pk → wp.2.count i = y.2.count i := fun i hi => by
      obtain ⟨_, l₁, h1, -, _, hnew⟩ := runRandom_query_step' hwp
      have hl1 := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h1) |>.2
      subst hl1
      cases hlook : y.2.dlookup ⟨.H_pk, pkStar⟩ with
      | some r =>
        rw [runRandom_query_some hlook, MultiOracleComp.runRandom, PMF.mem_support_pure_iff] at hwp
        rw [(Prod.mk.inj hwp).2]
      | none =>
        rw [runRandom_query_none (spec := xiphosOracleSpec T) hlook,
          PMF.mem_support_bind_iff] at hwp
        obtain ⟨r, -, hr⟩ := hwp
        rw [MultiOracleComp.runRandom, PMF.mem_support_pure_iff] at hr
        rw [(Prod.mk.inj hr).2]
        simp [OracleSpec.Log.count, hi.symm]
    refine (pmfDist_bind_le (uniform T.Msg) _ _
      (fun mStar => ((uniform T.FoRand).bind fun rStar =>
        (uniform T.CtHash).bind fun cthStar =>
          (uniform T.SharedSecret).map fun ssStar =>
            letI := Classical.propDecidable
            decide (∃ x ∈ chalBadKeys wp.1 (alg.pkeEncrypt rStar pkStar mStar) ecdhSS
              g.epkStar mStar cthStar ssStar, x ∈ wp.2.keys)) true)
      fun mStar =>
      chalTail_vs_uniform_le alg s pkStar wp.1 ecdhSS g.epkStar mStar wp.2
        (fun rStar cthStar ssStar kStar l =>
          phase2Of s matSeed z rho mStar b g y.1.st rStar cthStar ssStar kStar l)).trans ?_
    rw [← PMF.bind_apply]
    exact hP1Bad s matSeed z rho g wp.1 y hy wp.2 hcntEq
  -- Per-guess comparison between `insertPair b` filtered to `g` and `toSelectiveAdversary`.
  have hInsertSel (b : Bool) (g : ChallengeChoice T M) :
      pmfDist ((insertPair b).map fun y => decide (y.1 = g) && y.2)
        (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) b) ≤
        phase1CommErr (T := T) A.qRO₁ A.qD₁ γ := by
    let uc := ucfg.withChoice g
    let pkStar (s : T.SecretVec) (rho : Fin M → T.Seed) := alg.derivePk s (rho g.challengeIdx)
    let ecdhSS := alg.kaAgree cfg.ivkC g.epkStar
    have hSelEq : unifiedGame0Dist uc (toSelectiveAdversary A g) b =
        cfg.pke.keyCfg.secretDist.bind fun s =>
          (uniform T.Seed).bind fun matSeed =>
            (uniform T.Seed).bind fun z =>
              (uniform (Fin M → T.Seed)).bind fun rho =>
                let log0 := initLog01 cfg.diversifiers rho matSeed z
                let pkS := pkStar s rho
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.Msg).bind fun mStar =>
                    (uniform T.FoRand).bind fun rStar =>
                      (uniform T.CtHash).bind fun cthStar =>
                        (uniform T.SharedSecret).bind fun ssStar =>
                          (uniform T.AeadKey).bind fun kStar =>
                            let ctStar := alg.pkeEncrypt rStar pkS mStar
                            let ch : DecapQuery T :=
                              ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0),
                                ctStar⟩
                            let logB := chalLog pkhStar ctStar ecdhSS g.epkStar mStar rStar
                              cthStar ssStar kStar ++ (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)
                            ((compileCcaGame0 alg s matSeed z cfg.ivkC ch
                              (A.phase1 (preViewOf s rho))).runRandom logB).bind fun y =>
                                if y.1.choice = g then
                                  ((compileCcaGame0 alg s matSeed z cfg.ivkC ch
                                    (A.phase2 y.1.st ch)).runRandom y.2).map Prod.fst
                                else PMF.pure false := by
      dsimp only [unifiedGame0Dist, toGame0Comp, toSelectiveAdversary]
      refine congrArg _ (funext fun s => congrArg _ (funext fun matSeed =>
        congrArg _ (funext fun z => ?_)))
      rw [PMF.bind_comm]
      have hq := queryDivSeedsFin_bind_eq matSeed z M cfg.diversifiers ucfg.diversifiers_injective
        [] (fun _ => rfl)
      have hstep (mStar : T.Msg) :
          (((queryDivSeedsFin matSeed M cfg.diversifiers >>= fun rho =>
              MultiOracleComp.query .H_pk (alg.derivePk s (rho g.challengeIdx)) fun pkhStar =>
              .query .H_FO (mStar, pkhStar) fun rStar =>
              .query .H_ct (cfg.encodeCt (cfg.seededPke.encrypt (rho g.challengeIdx)
                (cfg.seededPke.keyCfg.roundProd (rho g.challengeIdx) s)
                (cfg.genSecret rStar) mStar)) fun cthStar =>
              .query .H_ss (mStar, cthStar) fun ssStar =>
              .query .H_KDF (ecdhSS, g.epkStar, ssStar) fun kStar =>
              let ch : DecapQuery T :=
                ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0),
                  cfg.encodeCt (cfg.seededPke.encrypt (rho g.challengeIdx)
                    (cfg.seededPke.keyCfg.roundProd (rho g.challengeIdx) s)
                    (cfg.genSecret rStar) mStar)⟩
              compileCcaGame0 alg s matSeed z cfg.ivkC ch
                (ccaBind (A.phase1 (preViewOf s rho)) fun y =>
                  if y.choice = g then A.phase2 y.st ch else .pure false)).runRandom []).map
                Prod.fst) =
          (uniform (Fin M → T.Seed)).bind fun rho =>
            (uniform T.PkHash).bind fun pkhStar =>
              (uniform T.FoRand).bind fun rStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.SharedSecret).bind fun ssStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      let ctStar := alg.pkeEncrypt rStar (pkStar s rho) mStar
                      let ch : DecapQuery T :=
                        ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0), ctStar⟩
                      let logB := chalLog pkhStar ctStar ecdhSS g.epkStar mStar rStar
                        cthStar ssStar kStar ++
                          (⟨⟨.H_pk, pkStar s rho⟩, pkhStar⟩ ::
                            initLog01 cfg.diversifiers rho matSeed z)
                      ((compileCcaGame0 alg s matSeed z cfg.ivkC ch
                        (A.phase1 (preViewOf s rho))).runRandom logB).bind fun y =>
                          if y.1.choice = g then
                            ((compileCcaGame0 alg s matSeed z cfg.ivkC ch
                              (A.phase2 y.1.st ch)).runRandom y.2).map Prod.fst
                          else PMF.pure false := by
        rw [hq]; simp_rw [List.append_nil]
        refine congrArg _ (funext fun rho => ?_)
        have hnonePk : (initLog01 cfg.diversifiers rho matSeed z).dlookup
            ⟨.H_pk, pkStar s rho⟩ = none :=
          initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none hnonePk, PMF.map_bind]
        refine congrArg _ (funext fun pkhStar => ?_)
        have hnoneFO : (⟨⟨.H_pk, pkStar s rho⟩, pkhStar⟩ ::
            initLog01 cfg.diversifiers rho matSeed z).dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none := by
          rw [dlookup_cons_ne' (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none hnoneFO, PMF.map_bind]
        refine congrArg _ (funext fun rStar => ?_)
        have hct : cfg.encodeCt (cfg.seededPke.encrypt (rho g.challengeIdx)
            (cfg.seededPke.keyCfg.roundProd (rho g.challengeIdx) s)
            (cfg.genSecret rStar) mStar) = alg.pkeEncrypt rStar (pkStar s rho) mStar :=
          ucfg.encodeCt_encrypt s (rho g.challengeIdx) rStar mStar
        simp_rw [hct]
        let ctStar := alg.pkeEncrypt rStar (pkStar s rho) mStar
        have hnoneCt : (⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
            ⟨⟨.H_pk, pkStar s rho⟩, pkhStar⟩ ::
            initLog01 cfg.diversifiers rho matSeed z).dlookup ⟨.H_ct, ctStar⟩ = none := by
          rw [dlookup_cons_ne' (by intro h; cases h), dlookup_cons_ne' (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none hnoneCt, PMF.map_bind]
        refine congrArg _ (funext fun cthStar => ?_)
        have hnoneSS : (⟨⟨.H_ct, ctStar⟩, cthStar⟩ :: ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
            ⟨⟨.H_pk, pkStar s rho⟩, pkhStar⟩ ::
            initLog01 cfg.diversifiers rho matSeed z).dlookup ⟨.H_ss, (mStar, cthStar)⟩ = none := by
          rw [dlookup_cons_ne' (by intro h; cases h), dlookup_cons_ne' (by intro h; cases h),
            dlookup_cons_ne' (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none hnoneSS, PMF.map_bind]
        refine congrArg _ (funext fun ssStar => ?_)
        have hnoneKdf : (⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩ ::
            ⟨⟨.H_ct, ctStar⟩, cthStar⟩ :: ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
            ⟨⟨.H_pk, pkStar s rho⟩, pkhStar⟩ ::
            initLog01 cfg.diversifiers rho matSeed z).dlookup
              ⟨.H_KDF, (ecdhSS, g.epkStar, ssStar)⟩ = none := by
          rw [dlookup_cons_ne' (by intro h; cases h), dlookup_cons_ne' (by intro h; cases h),
            dlookup_cons_ne' (by intro h; cases h), dlookup_cons_ne' (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none hnoneKdf, PMF.map_bind]
        refine congrArg _ (funext fun kStar => ?_)
        rw [compileCcaGame0_ccaBind, runRandom_bind, PMF.map_bind]
        refine congrArg _ (funext fun y => ?_)
        split_ifs <;> first | rfl | exact pmf_map_pure _ _
      refine (congrArg (PMF.bind (uniform T.Msg)) (funext hstep)).trans ?_
      rw [PMF.bind_comm (uniform T.Msg) (uniform (Fin M → T.Seed))]
      conv_lhs =>
        arg 2; ext rho; rw [PMF.bind_comm (uniform T.Msg) (uniform T.PkHash)]
      exact PMF.bind_comm (uniform (Fin M → T.Seed)) (uniform T.PkHash) _
    rw [hSelEq]
    dsimp only [insertPair]
    simp_rw [PMF.map_bind]
    refine pmfDist_bind_const_le' _ _ _ fun s =>
      pmfDist_bind_const_le' _ _ _ fun matSeed =>
      pmfDist_bind_const_le' _ _ _ fun z =>
      pmfDist_bind_const_le' _ _ _ fun rho => ?_
    let log0 := initLog01 cfg.diversifiers rho matSeed z
    let pkS := pkStar s rho
    let P1 := compileCcaGame0NoChal alg s matSeed z cfg.ivkC (A.phase1 (preViewOf s rho))
    let fCont (y1 : Phase1Output T M A.St) (l : (xiphosOracleSpec T).Log) : PMF Bool :=
      if y1.choice = g then
        (uniform T.Msg).bind fun mStar =>
          (uniform T.FoRand).bind fun rStar =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.SharedSecret).bind fun ssStar =>
                (uniform T.AeadKey).bind fun kStar =>
                  phase2Of s matSeed z rho mStar b g y1.st rStar cthStar ssStar kStar
                    (chalLog (match l.dlookup ⟨.H_pk, pkS⟩ with
                      | some p => p
                      | none => Classical.arbitrary T.PkHash)
                      (alg.pkeEncrypt rStar pkS mStar) ecdhSS g.epkStar mStar rStar cthStar
                      ssStar kStar ++ l)
      else PMF.pure false
    have hpullPkh :
        (P1.runRandom log0).bind (fun y =>
          ((MultiOracleComp.query .H_pk (alg.derivePk s (rho y.1.choice.challengeIdx))
            .pure).runRandom y.2).bind fun wp =>
            (uniform T.Msg).bind fun mStar =>
              (uniform T.FoRand).bind fun rStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.SharedSecret).bind fun ssStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      ((phase2Of s matSeed z rho mStar b y.1.choice y.1.st rStar cthStar ssStar
                        kStar (chalLog wp.1 (alg.pkeEncrypt rStar
                          (alg.derivePk s (rho y.1.choice.challengeIdx)) mStar)
                          (alg.kaAgree cfg.ivkC y.1.choice.epkStar) y.1.choice.epkStar
                          mStar rStar cthStar ssStar kStar ++ wp.2)).map
                          fun out => (y.1.choice, out)).map
                        fun p => decide (p.1 = g) && p.2) =
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.Msg).bind fun mStar =>
            (uniform T.FoRand).bind fun rStar =>
              (uniform T.CtHash).bind fun cthStar =>
                (uniform T.SharedSecret).bind fun ssStar =>
                  (uniform T.AeadKey).bind fun kStar =>
                    (P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)).bind fun y =>
                      if y.1.choice = g then
                        phase2Of s matSeed z rho mStar b g y.1.st rStar cthStar ssStar kStar
                          (chalLog pkhStar (alg.pkeEncrypt rStar pkS mStar) ecdhSS g.epkStar
                            mStar rStar cthStar ssStar kStar ++ y.2)
                      else PMF.pure false := by
      have hsimp :
          (P1.runRandom log0).bind (fun y =>
            ((MultiOracleComp.query .H_pk (alg.derivePk s (rho y.1.choice.challengeIdx))
              .pure).runRandom y.2).bind fun wp =>
              (uniform T.Msg).bind fun mStar =>
                (uniform T.FoRand).bind fun rStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.SharedSecret).bind fun ssStar =>
                      (uniform T.AeadKey).bind fun kStar =>
                        ((phase2Of s matSeed z rho mStar b y.1.choice y.1.st rStar cthStar ssStar
                          kStar (chalLog wp.1 (alg.pkeEncrypt rStar
                            (alg.derivePk s (rho y.1.choice.challengeIdx)) mStar)
                            (alg.kaAgree cfg.ivkC y.1.choice.epkStar) y.1.choice.epkStar
                            mStar rStar cthStar ssStar kStar ++ wp.2)).map
                            fun out => (y.1.choice, out)).map
                          fun p => decide (p.1 = g) && p.2) =
          ((P1 >>= fun y1 => MultiOracleComp.query .H_pk pkS fun _ => .pure y1).runRandom
            log0).bind (fun y => fCont y.1 y.2) := by
        rw [runRandom_bind, PMF.bind_bind]
        refine congrArg _ (funext fun y => ?_)
        have hstep :
            ((MultiOracleComp.query .H_pk pkS fun _ => .pure y.1).runRandom y.2) =
            ((MultiOracleComp.query .H_pk pkS .pure).runRandom y.2).map fun wp => (y.1, wp.2) := by
          cases h0 : y.2.dlookup ⟨.H_pk, pkS⟩ with
          | some r => simp [MultiOracleComp.runRandom, h0, pmf_map_pure]
          | none => simp [MultiOracleComp.runRandom, h0, PMF.map_bind, pmf_map_pure]
        rw [hstep, PMF.bind_map]
        by_cases hch : y.1.choice = g
        · rw [hch]
          simp only [fCont, hch, ↓reduceIte, PMF.map_comp, Function.comp_def,
            decide_true, Bool.true_and]
          cases h0 : y.2.dlookup ⟨.H_pk, pkS⟩ with
          | some r =>
            rw [xrunRandom_query_some h0]
            have hpl : (MultiOracleComp.pure (spec := xiphosOracleSpec T) r).runRandom y.2 =
                PMF.pure (r, y.2) := rfl
            rw [hpl, PMF.pure_bind, PMF.pure_bind]
            dsimp only [pkS, pkStar, ecdhSS]; rw [h0]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _
              (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))))
            change PMF.map id _ = _; exact PMF.map_id _
          | none =>
            rw [xrunRandom_query_none h0, PMF.bind_bind]
            rw [PMF.bind_bind]
            refine congrArg _ (funext fun r => ?_)
            have hpl : (MultiOracleComp.pure (spec := xiphosOracleSpec T) r).runRandom
                (⟨⟨.H_pk, pkS⟩, r⟩ :: y.2) = PMF.pure (r, ⟨⟨.H_pk, pkS⟩, r⟩ :: y.2) := rfl
            rw [hpl, PMF.pure_bind, PMF.pure_bind]
            dsimp only [pkS, pkStar, ecdhSS]; rw [List.dlookup_cons_eq]
            refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _
              (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))))
            change PMF.map id _ = _; exact PMF.map_id _
        · simp only [hch, ↓reduceIte, fCont, PMF.map_comp, Function.comp_def,
            decide_false, Bool.false_and]
          have hmf : ∀ (p : PMF Bool), p.map (fun _ => false) = PMF.pure false := fun p => by
            ext out; cases out
            · rw [PMF.map_apply, PMF.pure_apply]; simp only [↓reduceIte]
              exact PMF.tsum_coe p
            · simp [PMF.map_apply, PMF.pure_apply]
          simp only [hmf, PMF.bind_const]
      rw [hsimp, ← runRandom_comm_dummy_query P1 ⟨.H_pk, pkS⟩ fCont (fun a l₁ l₂ hq => by
        dsimp only [fCont]; split_ifs
        · refine congrArg _ (funext fun mStar => congrArg _ (funext fun rStar =>
            congrArg _ (funext fun cthStar => congrArg _ (funext fun ssStar =>
              congrArg _ (funext fun kStar => ?_)))))
          rw [hq ⟨.H_pk, pkS⟩]
          refine runRandom_fst_congr _ fun x => ?_
          rw [dlookup_append_eq', dlookup_append_eq']
          cases (chalLog _ _ _ _ _ _ _ _ _).dlookup x
          · exact hq x
          · rfl
        · rfl) log0]
      have hnonePk : log0.dlookup ⟨.H_pk, pkS⟩ = none :=
        initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
      rw [runRandom_query_none hnonePk, PMF.bind_bind]
      refine congrArg _ (funext fun pkhStar => ?_)
      have hfix (y : Phase1Output T M A.St × (xiphosOracleSpec T).Log)
          (hy : y ∈ (P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)).support) :
          y.2.dlookup ⟨.H_pk, pkS⟩ = some pkhStar := by
        have hmem : ⟨⟨.H_pk, pkS⟩, pkhStar⟩ ∈ y.2 :=
          runRandom_log_subset hy List.mem_cons_self
        have hnodup : ∀ {C : MultiOracleComp (xiphosOracleSpec T) (Phase1Output T M A.St)}
            {l l' : (xiphosOracleSpec T).Log} {a : Phase1Output T M A.St},
            l.NodupKeys → (a, l') ∈ (C.runRandom l).support → l'.NodupKeys := by
          intro C l l' a hnd hs
          induction C generalizing l with
          | pure _ => exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs)).2 ▸ hnd
          | query i t k ihc =>
            rw [MultiOracleComp.runRandom] at hs; split at hs
            · exact ihc _ hnd hs
            · rename_i hn
              obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
              exact ihc r (List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hn, hnd⟩) hr
        have hnd0 : (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0).NodupKeys :=
          List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnonePk,
            initLog01_nodupKeys _ _ _ _ ucfg.diversifiers_injective⟩
        exact dlookup_of_mem_nodup (hnodup hnd0 hy) hmem
      calc (P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)).bind (fun y => fCont y.1 y.2)
          = (P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)).bind (fun y =>
              (uniform T.Msg).bind fun mStar =>
                (uniform T.FoRand).bind fun rStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.SharedSecret).bind fun ssStar =>
                      (uniform T.AeadKey).bind fun kStar =>
                        if y.1.choice = g then
                          phase2Of s matSeed z rho mStar b g y.1.st rStar cthStar ssStar kStar
                            (chalLog pkhStar (alg.pkeEncrypt rStar pkS mStar) ecdhSS g.epkStar
                              mStar rStar cthStar ssStar kStar ++ y.2)
                        else PMF.pure false) := by
            ext out; simp only [PMF.bind_apply]
            refine tsum_congr fun y => ?_
            by_cases hy : y ∈ (P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)).support
            · congr 1; dsimp only [fCont]; rw [hfix y hy]
              by_cases hch : y.1.choice = g
              · simp [hch]
              · simp only [hch, ↓reduceIte]
                have hbc : ∀ {α β : Type} (p : PMF α) (q : PMF β), p.bind (fun _ => q) = q :=
                  fun p q => by
                    ext out; simp only [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe,
                      one_mul]
                exact congrFun (congrArg DFunLike.coe
                  (by rw [hbc, hbc, hbc, hbc, hbc] :
                    ((uniform T.Msg).bind fun _ => (uniform T.FoRand).bind fun _ =>
                      (uniform T.CtHash).bind fun _ => (uniform T.SharedSecret).bind fun _ =>
                        (uniform T.AeadKey).bind fun _ => PMF.pure false) = PMF.pure false)).symm
                  out
            · simp [show (P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)) y = 0 by
                simpa [PMF.mem_support_iff] using hy]
        _ = _ := by
            rw [PMF.bind_comm]; refine congrArg _ (funext fun mStar => ?_)
            rw [PMF.bind_comm]; refine congrArg _ (funext fun rStar => ?_)
            rw [PMF.bind_comm]; refine congrArg _ (funext fun cthStar => ?_)
            rw [PMF.bind_comm]; refine congrArg _ (funext fun ssStar => ?_)
            exact PMF.bind_comm _ _ _
    rw [hpullPkh]
    change pmfDist _ _ ≤ _
    refine (pmfDist_bind_const_le' (uniform T.PkHash) _ _ fun pkhStar =>
      (pmfDist_bind_le (uniform T.Msg) _ _
        (fun mStar => ∑' rStar, (uniform T.FoRand) rStar *
          ∑' cthStar, (uniform T.CtHash) cthStar *
            ∑' ssStar, (uniform T.SharedSecret) ssStar *
              (P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)).toOuterMeasure
                {y | ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkS mStar) ecdhSS g.epkStar
                  mStar cthStar ssStar, x ∈ y.2.keys}) fun mStar =>
        pmfDist_bind_le (uniform T.FoRand) _ _ _ fun rStar =>
        pmfDist_bind_le (uniform T.CtHash) _ _ _ fun cthStar =>
        pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun ssStar =>
        pmfDist_bind_const_le' (uniform T.AeadKey) _ _ fun kStar => ?_).trans ?_)
    · let ctStar := alg.pkeEncrypt rStar pkS mStar
      let ch : DecapQuery T :=
        ⟨g.epkStar, alg.aeadEncrypt kStar (if b then g.pt1 else g.pt0), ctStar⟩
      let K := chalBadKeys pkhStar ctStar ecdhSS g.epkStar mStar cthStar ssStar
      let valOf : ∀ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1 := fun x =>
        match x with
        | ⟨.H_FO, _⟩ => rStar
        | ⟨.H_ct, _⟩ => cthStar
        | ⟨.H_ss, _⟩ => ssStar
        | ⟨.H_KDF, _⟩ => kStar
        | ⟨.H_pk, _⟩ => Classical.arbitrary T.PkHash
        | ⟨.H_div, _⟩ => Classical.arbitrary T.Seed
        | ⟨.H_fb, _⟩ => Classical.arbitrary T.Seed
      let logA := ⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0
      let logB := chalLog pkhStar ctStar ecdhSS g.epkStar mStar rStar cthStar ssStar kStar ++ logA
      have ⟨hFO, hCt, hSS, hKdf, hOut⟩ :=
        chalLog_dlookup pkhStar ctStar ecdhSS g.epkStar mStar rStar cthStar ssStar kStar
      exact commute_phase1_game0_le alg s matSeed z cfg.ivkC ch K valOf
        (by simp [K, chalBadKeys, ch]) (A.phase1 (preViewOf s rho))
        (fun out lA => if out.choice = g then
            phase2Of s matSeed z rho mStar b g out.st rStar cthStar ssStar kStar
              (chalLog pkhStar ctStar ecdhSS g.epkStar mStar rStar cthStar ssStar kStar ++ lA)
          else PMF.pure false)
        (fun out lB => if out.choice = g then
            phase2Of s matSeed z rho mStar b g out.st rStar cthStar ssStar kStar lB
          else PMF.pure false)
        logA logB
        (fun x hx => by rw [dlookup_append_eq', hOut x hx])
        (fun x hx => by
          rw [dlookup_append_eq']
          rcases hx with rfl | rfl | rfl | rfl
          · rw [hFO]
          · rw [hCt]
          · rw [hSS]
          · rw [hKdf])
        (fun out lA lB hag hfx _ => by
          split_ifs
          · refine runRandom_fst_congr _ fun x => ?_
            rw [dlookup_append_eq']
            by_cases hx : x ∈ K
            · rw [hfx x hx]
              rcases hx with rfl | rfl | rfl | rfl
              · rw [hFO]
              · rw [hCt]
              · rw [hSS]
              · rw [hKdf]
            · rw [hOut x hx, hag x hx]
          · rfl)
        (fun x hx hm => by
          have hlog0 : x ∉ log0.keys := fun hm0 => by
            obtain ⟨_, hv⟩ := List.mem_keys.mp hm0
            obtain ⟨e, he, hxe⟩ := List.mem_map.mp hv
            have : x.1 = .H_div := by cases hxe; rfl
            rcases hx with rfl | rfl | rfl | rfl <;> cases this
          rcases List.mem_cons.mp hm with hpk | hm0
          · rcases hx with rfl | rfl | rfl | rfl <;> cases hpk
          · exact hlog0 hm0)
    · -- Swap `P1.runRandom` outside the uniform `(mStar, rStar, cthStar, ssStar)` expectation.
      let P1A := P1.runRandom (⟨⟨.H_pk, pkS⟩, pkhStar⟩ :: log0)
      have hcomm :
          ∑' mStar, (uniform T.Msg) mStar * ∑' rStar, (uniform T.FoRand) rStar *
            ∑' cthStar, (uniform T.CtHash) cthStar * ∑' ssStar, (uniform T.SharedSecret) ssStar *
              P1A.toOuterMeasure {y | ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkS mStar)
                ecdhSS g.epkStar mStar cthStar ssStar, x ∈ y.2.keys} =
          ∑' y, P1A y * ((uniform T.Msg).bind fun mStar =>
            (uniform T.FoRand).bind fun rStar =>
              (uniform T.CtHash).bind fun cthStar =>
                (uniform T.SharedSecret).map fun ssStar =>
                  decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkS mStar)
                    ecdhSS g.epkStar mStar cthStar ssStar, x ∈ y.2.keys)) true := by
        simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, PMF.bind_apply,
          ← pmf_toOuterMeasure_eq_map_true, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        trans ∑' mStar, ∑' rStar, ∑' cthStar, ∑' ssStar, ∑' y,
            (uniform T.Msg) mStar * ((uniform T.FoRand) rStar *
              ((uniform T.CtHash) cthStar * ((uniform T.SharedSecret) ssStar *
                {y | ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkS mStar)
                  ecdhSS g.epkStar mStar cthStar ssStar, x ∈ y.2.keys}.indicator P1A y)))
        · exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ =>
            tsum_congr fun _ => rfl
        · -- Move `∑' y` to the outside by four `ENNReal.tsum_comm` steps.
          have hswap1 : ∀ {α β γ δ ε : Type} (f : α → β → γ → δ → ε → ℝ≥0∞),
              (∑' a, ∑' b, ∑' c, ∑' d, ∑' e, f a b c d e) =
              ∑' e, ∑' a, ∑' b, ∑' c, ∑' d, f a b c d e := fun f => by
            trans ∑' a, ∑' b, ∑' c, ∑' e, ∑' d, f a b c d e
            · exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
            trans ∑' a, ∑' b, ∑' e, ∑' c, ∑' d, f a b c d e
            · exact tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
            trans ∑' a, ∑' e, ∑' b, ∑' c, ∑' d, f a b c d e
            · exact tsum_congr fun _ => ENNReal.tsum_comm
            exact ENNReal.tsum_comm
          rw [hswap1]
          refine tsum_congr fun y => tsum_congr fun mStar => tsum_congr fun rStar =>
            tsum_congr fun cthStar => tsum_congr fun ssStar => ?_
          let := Classical.propDecidable
          have hiff : decide (∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkS mStar)
              ecdhSS g.epkStar mStar cthStar ssStar, x ∈ y.2.keys) = true ↔
              ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkS mStar)
                ecdhSS g.epkStar mStar cthStar ssStar, x ∈ y.2.keys := decide_eq_true_iff
          simp only [Set.indicator, Set.mem_ofPred_eq]
          by_cases hm : ∃ x ∈ chalBadKeys pkhStar (alg.pkeEncrypt rStar pkS mStar)
              ecdhSS g.epkStar mStar cthStar ssStar, x ∈ y.2.keys
          · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]; ring
          · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hiff.mp h))]; simp
      rw [hcomm]
      refine (ENNReal.tsum_le_tsum (g := fun y => P1A y * phase1CommErr (T := T) A.qRO₁ A.qD₁ γ)
        fun y => ?_).trans_eq (pmf_tsum_mul_const P1A _)
      by_cases hy : y ∈ P1A.support
      · refine mul_le_mul_right ((chalBadKeys_uniform_prob_le alg s _ _ _ _ y.2 hSpread).trans ?_) _
        have hqb := compileCcaGame0NoChal_queryBound alg s matSeed z cfg.ivkC
          (A.phase1_queryBound (preViewOf s rho))
        have hcnt (i : XiphosOracleId) (hdiv : i ≠ .H_div) (hpk : i ≠ .H_pk) :
            y.2.count i ≤ A.qRO₁ i + A.qD₁ := by
          have := runRandom_log_count_le hqb hy i
          simp only [OracleSpec.Log.count, List.countP_cons, hpk.symm, decide_false,
            Bool.false_eq_true, ↓reduceIte, add_zero] at this
          have h0 := initLog01_count_ne_div cfg.diversifiers rho matSeed z hdiv
          dsimp only [log0, OracleSpec.Log.count] at this h0
          rw [h0, zero_add] at this
          exact this
        dsimp only [phase1CommErr]
        rw [show (y.2.count .H_FO : ℝ≥0∞) / Fintype.card T.Msg +
              (y.2.count .H_ss : ℝ≥0∞) / Fintype.card T.Msg =
              ((y.2.count .H_FO + y.2.count .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg by
            rw [Nat.cast_add, ENNReal.add_div]]
        have hFO := hcnt .H_FO (by decide) (by decide)
        have hSS := hcnt .H_ss (by decide) (by decide)
        have hCt := hcnt .H_ct (by decide) (by decide)
        have hKdf := hcnt .H_KDF (by decide) (by decide)
        refine add_le_add (add_le_add (ENNReal.div_le_div_right ?_ _)
          (mul_le_mul ?_ le_rfl (zero_le) (zero_le))) (ENNReal.div_le_div_right ?_ _)
        · exact_mod_cast (by omega : y.2.count .H_FO + y.2.count .H_ss ≤
            A.qRO₁ .H_FO + A.qRO₁ .H_ss + 2 * A.qD₁)
        · exact_mod_cast hCt
        · exact_mod_cast hKdf
      · simp [show P1A y = 0 by simpa [PMF.mem_support_iff] using hy]
  -- Combine Steps 1 and 2 with `pmfDist_map_snd_le_sum` and `pmfDist_triangle`.
  rw [hAdaptEq false, hAdaptEq true]
  have h1 := pmfDist_triangle ((adaptPair false).map Prod.snd) ((insertPair false).map Prod.snd)
    ((adaptPair true).map Prod.snd)
  have h2 := pmfDist_triangle ((insertPair false).map Prod.snd) ((insertPair true).map Prod.snd)
    ((adaptPair true).map Prod.snd)
  rw [pmfDist_symm ((insertPair true).map Prod.snd) ((adaptPair true).map Prod.snd)] at h2
  refine (h1.trans (add_le_add (hAdaptInsert false)
    (h2.trans (add_le_add (pmfDist_map_snd_le_sum (insertPair false) (insertPair true))
      (hAdaptInsert true))))).trans ?_
  have hsum :
      ∑ g : ChallengeChoice T M,
        pmfDist ((insertPair false).map fun y => decide (y.1 = g) && y.2)
          ((insertPair true).map fun y => decide (y.1 = g) && y.2) ≤
      (∑ g : ChallengeChoice T M,
        pmfDist (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) false)
          (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) true)) +
      2 * (Fintype.card (ChallengeChoice T M) : ℝ≥0∞) *
        phase1CommErr (T := T) A.qRO₁ A.qD₁ γ := by
    refine (Finset.sum_le_sum
      (g := fun g : ChallengeChoice T M =>
        pmfDist (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) false)
          (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) true) +
        (phase1CommErr (T := T) A.qRO₁ A.qD₁ γ + phase1CommErr (T := T) A.qRO₁ A.qD₁ γ))
      fun g _ => ?_).trans_eq ?_
    · have ha := pmfDist_triangle
        ((insertPair false).map fun y => decide (y.1 = g) && y.2)
        (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) false)
        ((insertPair true).map fun y => decide (y.1 = g) && y.2)
      have hb := pmfDist_triangle
        (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) false)
        (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) true)
        ((insertPair true).map fun y => decide (y.1 = g) && y.2)
      rw [pmfDist_symm (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) true)] at hb
      exact (ha.trans (add_le_add (hInsertSel false g)
        (hb.trans (add_le_add le_rfl (hInsertSel true g))))).trans_eq (by ac_rfl)
    · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
  exact (add_le_add le_rfl (add_le_add hsum le_rfl)).trans_eq (by push_cast; ring)

/-- **End-to-end stateful adaptive Phase 1 IND-CCA2 + U-12 bound.** Bounds the distinguishing gap
in `adaptivePhase1Game0Dist` by `M * |Plaintext|^2 * |Epk|` times any uniform upper bound `B` on
the selective `UnifiedROM.xiphos_unified_rom_ind_cca2_u12_prob_le` terms over all
`g : ChallengeChoice T M`, plus the Phase 1 commuting error. -/
theorem adaptivePhase1_ind_cca2_u12_prob_le {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    [Fintype T.Plaintext] [Nonempty T.Plaintext] [DecidableEq T.Plaintext]
    [Fintype T.Epk] [Nonempty T.Epk]
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead B : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ pk m' ct,
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ c,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : AdaptivePhase1CcaAdversary T M)
    (hSelBound : ∀ g : ChallengeChoice T M,
      let u12 : ℝ≥0∞ :=
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (A.qD : ℝ≥0∞) * (ε_aead +
          ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
          ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
      let uc := ucfg.withChoice g
      let As := toSelectiveAdversary A g
      7 * (mlwrAdvantage uc.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher uc.cfg.seededPke (unifiedGuardOwCpaAdversary uc As false)) +
          mlwrAdvantage uc.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher uc.cfg.seededPke (unifiedGuardOwCpaAdversary uc As false)) +
          samplerDistAdvantage uc.cfg.genSecret uc.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist uc As false) +
          mlwrAdvantage uc.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher uc.cfg.seededPke (unifiedGuardOwCpaAdversary uc As true)) +
          mlwrAdvantage uc.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher uc.cfg.seededPke (unifiedGuardOwCpaAdversary uc As true)) +
          samplerDistAdvantage uc.cfg.genSecret uc.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist uc As true)) +
      (samplerDistAdvantage uc.cfg.genSecret uc.cfg.pke.encSecretDist
          (game34GenSecretDist uc.cfg (toGame2Adversary uc.cfg.alg As) false) +
        mlwrAdvantage uc.cfg.seededPke.keyCfg M
          (game34KeysDist uc.cfg (toGame2Adversary uc.cfg.alg As) false) +
        mlwrAdvantage uc.cfg.seededPke.encMlwrConfig 1
          (game34CtDist uc.cfg (toGame2Adversary uc.cfg.alg As) false) +
        samplerDistAdvantage uc.cfg.genSecret uc.cfg.pke.encSecretDist
          (game34GenSecretDist uc.cfg (toGame2Adversary uc.cfg.alg As) true) +
        mlwrAdvantage uc.cfg.seededPke.keyCfg M
          (game34KeysDist uc.cfg (toGame2Adversary uc.cfg.alg As) true) +
        mlwrAdvantage uc.cfg.seededPke.encMlwrConfig 1
          (game34CtDist uc.cfg (toGame2Adversary uc.cfg.alg As) true)) +
      aeadIndCpaAdvantage uc.cfg.aeadScheme
        (game4AeadAdversary uc.cfg (toGame2Adversary uc.cfg.alg As)) +
      (aeadIntCtxtAdvantage uc.cfg.alg g.pt0 (unifiedIntCtxtAdversary uc As) +
        aeadIntCtxtAdvantage uc.cfg.alg g.pt1 (unifiedIntCtxtAdversary uc As)) +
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
        9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) ≤ B) :
    pmfDist (adaptivePhase1Game0Dist ucfg A false) (adaptivePhase1Game0Dist ucfg A true) ≤
      ((M * Fintype.card T.Plaintext ^ 2 * Fintype.card T.Epk : ℕ) : ℝ≥0∞) * B +
      2 * ((1 + M * Fintype.card T.Plaintext ^ 2 * Fintype.card T.Epk : ℕ) : ℝ≥0∞) *
        phase1CommErr (T := T) A.qRO₁ A.qD₁ γ := by
  refine (adaptivePhase1_to_selective_prob_le ucfg hSpread A).trans ?_
  rw [card_challengeChoice]
  refine add_le_add ?_ le_rfl
  calc ∑ g : ChallengeChoice T M,
        pmfDist (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) false)
          (unifiedGame0Dist (ucfg.withChoice g) (toSelectiveAdversary A g) true)
      ≤ ∑ _g : ChallengeChoice T M, B :=
        Finset.sum_le_sum fun g _ =>
          (xiphos_unified_rom_ind_cca2_u12_prob_le (ucfg.withChoice g) hDFR hSpread hAead
            (toSelectiveAdversary A g)).trans (hSelBound g)
    _ = ((M * Fintype.card T.Plaintext ^ 2 * Fintype.card T.Epk : ℕ) : ℝ≥0∞) * B := by
        rw [Finset.sum_const, Finset.card_univ, card_challengeChoice, nsmul_eq_mul]

/-! ## Standalone real-or-random KEM experiment -/

/-- Configuration for the standalone multi-diversifier Xiphos KEM real-or-random experiment (no
AEAD, classical `ivk_c`, or U-12 note layer). -/
structure KemRorConfig (T : XiphosTypes) (EncSecret Matrix Sample CtU CtMask CtTag : Type)
    (M : ℕ) where
  /-- Deterministic Xiphos operations (only `derivePk`, `pkSeed`, `pkeEncrypt`, `pkeDecrypt` are
  used by the standalone KEM). -/
  alg : XiphosAlg T
  /-- Underlying `M`-key MLWR PKE scheme with decoupled `EncSecret` and `Matrix`. -/
  pke : MKeyPkeScheme T.SecretVec EncSecret Matrix Sample CtU CtMask CtTag T.Msg
  /-- Deterministic XOF expanding a matrix seed `rho` into a matrix. -/
  genMat : T.Seed → Matrix
  /-- Deterministic XOF expanding FO randomness `r` into an encryption secret. -/
  genSecret : T.FoRand → EncSecret
  /-- Encode a `(rho, b)` pair as a diversified public key `pk_d`. -/
  encodePk : T.Seed → Sample → T.Pk
  /-- Encode a raw PKE ciphertext as `ct_X`. -/
  encodeCt : CtU × CtTag → T.Ct
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- Challenge diversifier index `j*`. -/
  challengeIdx : Fin M
  /-- Encoding a seeded MLWR public key matches `alg.derivePk`. -/
  encodePk_roundProd : ∀ (s : T.SecretVec) (rho : T.Seed),
    encodePk rho (pke.keyCfg.roundProd (genMat rho) s) = alg.derivePk s rho
  /-- Encoding a seeded MLWR ciphertext matches `alg.pkeEncrypt`. -/
  encodeCt_encrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
    encodeCt (pke.encrypt (genMat rho) (pke.keyCfg.roundProd (genMat rho) s) (genSecret r) m) =
      alg.pkeEncrypt r (alg.derivePk s rho) m
  /-- The `M` target diversifiers are pairwise distinct. -/
  diversifiers_injective : Function.Injective diversifiers

/-- Seed-indexed view of `kcfg.pke`. -/
def KemRorConfig.seededPke {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    {M : ℕ} (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M) :
    MKeyPkeScheme T.SecretVec EncSecret T.Seed Sample CtU CtMask CtTag T.Msg :=
  kcfg.pke.ofSeeded kcfg.genMat

/-- Challenge view handed to the standalone KEM adversary: diversifiers, public keys, challenge
ciphertext `ct*`, and real-or-random shared secret `K_b` (`H_ss(m*, H_ct(ct*))` or uniform). -/
structure KemRorView (T : XiphosTypes) (M : ℕ) where
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- The `M` diversified public keys `pk_{d_0}, ..., pk_{d_{M-1}}`. -/
  pubKeys : Fin M → T.Pk
  /-- Challenge KEM ciphertext `ct*`. -/
  challengeCt : T.Ct
  /-- Real (`H_ss(m*, H_ct(ct*))`) or independent uniform shared secret `K_b`. -/
  challengeKey : T.SharedSecret

/-- Query to the standalone explicit-rejection KEM decapsulation oracle `O_Dec^{KEM}`. -/
structure KemDecapQuery (T : XiphosTypes) where
  /-- Target diversifier `d`. -/
  div : T.Div
  /-- Candidate KEM ciphertext `ct`. -/
  ct : T.Ct

instance (T : XiphosTypes) : DecidableEq (KemDecapQuery T) :=
  fun ⟨d₁, c₁⟩ ⟨d₂, c₂⟩ =>
    if h1 : d₁ = d₂ then
      if h2 : c₁ = c₂ then isTrue (by subst h1 h2; rfl)
      else isFalse fun h => h2 (by cases h; rfl)
    else isFalse fun h => h1 (by cases h; rfl)

/-- Adaptive standalone KEM adversary with direct access to all seven random oracles in
`xiphosOracleSpec T` and to explicit-rejection `O_Dec^{KEM}`. -/
inductive KemCcaAdversary (T : XiphosTypes) (α : Type) where
  /-- Terminate and return a final output. -/
  | pure (a : α)
  /-- Query random oracle `i` directly at `t`. -/
  | roQuery (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
      (k : (xiphosOracleSpec T).range i → KemCcaAdversary T α)
  /-- Query `O_Dec^{KEM}` at `(d, ct)`. -/
  | decQuery (q : KemDecapQuery T) (k : Option T.SharedSecret → KemCcaAdversary T α)

/-- Query-budget certificate for a `KemCcaAdversary`. -/
inductive KemCcaQueryBound {T : XiphosTypes} {α : Type} :
    KemCcaAdversary T α → (XiphosOracleId → ℕ) → ℕ → Prop
  | pure (a : α) (qRO : XiphosOracleId → ℕ) (qD : ℕ) :
      KemCcaQueryBound (.pure a) qRO qD
  | roQuery {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
      {k : (xiphosOracleSpec T).range i → KemCcaAdversary T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ r, KemCcaQueryBound (k r) qRO qD) :
      KemCcaQueryBound (.roQuery i t k) (Function.update qRO i (qRO i + 1)) qD
  | decQuery {q : KemDecapQuery T} {k : Option T.SharedSecret → KemCcaAdversary T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ out, KemCcaQueryBound (k out) qRO qD) :
      KemCcaQueryBound (.decQuery q k) qRO (qD + 1)

/-- Standalone real-or-random KEM adversary given `KemRorView T M` with fixed query budgets. -/
structure KemRorAdversary (T : XiphosTypes) (M : ℕ) where
  /-- Adaptive adversary computation given `KemRorView T M`. -/
  run : KemRorView T M → KemCcaAdversary T Bool
  /-- Per-oracle direct random-oracle query budget. -/
  qRO : XiphosOracleId → ℕ
  /-- `O_Dec^{KEM}` query budget. -/
  qD : ℕ
  /-- Query-budget certificate valid on every `KemRorView T M`. -/
  queryBound : ∀ view, KemCcaQueryBound (run view) qRO qD

/-- Real single-`matSeed` standalone explicit-rejection KEM decapsulation computation for `(d, ct)`:
re-encrypts `m = pkeDecrypt s ct` under `derivePk s (H_div(matSeed, d))` and returns
`some (H_ss(m, H_ct(ct)))` iff FO re-encryption reproduces `ct`. Omits `pkh_d` from `H_ss`, matching
`Xiphos.Spec.XiphosEncap`. -/
def decapKemGame0Comp {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec) (matSeed : T.Seed)
    (q : KemDecapQuery T) : MultiOracleComp (xiphosOracleSpec T) (Option T.SharedSecret) :=
  let m := alg.pkeDecrypt s q.ct
  .query .H_div (matSeed, q.div) fun rhoD =>
  let pkD := alg.derivePk s rhoD
  .query .H_pk pkD fun pkhD =>
  .query .H_FO (m, pkhD) fun rPrime =>
  if q.ct = alg.pkeEncrypt rPrime pkD m then
    .query .H_ct q.ct fun cth =>
    .query .H_ss (m, cth) fun ss =>
    .pure (some ss)
  else
    .pure none

/-- Compile a `KemCcaAdversary` against real single-`matSeed` `O_Dec^{KEM}`, excluding only the
challenge pair `(d_{j*}, ct*)` so cross-diversifier queries `(d, ct*)` for `d ≠ d_{j*}` remain
allowed. -/
def compileKemGame0 {T : XiphosTypes} {α : Type} (alg : XiphosAlg T) (s : T.SecretVec)
    (matSeed : T.Seed) (challenge : KemDecapQuery T) :
    KemCcaAdversary T α → MultiOracleComp (xiphosOracleSpec T) α
  | .pure a => .pure a
  | .roQuery i t k => .query i t fun r => compileKemGame0 alg s matSeed challenge (k r)
  | .decQuery dq k =>
    if dq = challenge then
      compileKemGame0 alg s matSeed challenge (k none)
    else
      decapKemGame0Comp alg s matSeed dq >>= fun out =>
        compileKemGame0 alg s matSeed challenge (k out)

/-- Build `KemRorView T M` from a seeded MLWR instance, challenge ciphertext, and shared secret. -/
def KemRorConfig.toView {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance T.Seed Sample M) (ctStar : T.Ct) (key : T.SharedSecret) :
    KemRorView T M where
  diversifiers := kcfg.diversifiers
  pubKeys := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
  challengeCt := ctStar
  challengeKey := key

/-- Real-encapsulation standalone KEM computation: derives `rho` via `H_div(matSeed, d_j)`,
evaluates `H_pk`, `H_FO`, `H_ct`, and `H_ss(m*, H_ct(ct*))` (omitting `pkh_d` from `H_ss`), and
runs `compileKemGame0` with `K_0 = ss*` or independent `kRand` when `useReal = false`. -/
def kemRorGame0Comp {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (s : T.SecretVec) (matSeed : T.Seed) (mStar : T.Msg) (kRand : T.SharedSecret)
    (useReal : Bool) (A : KemRorAdversary T M) : MultiOracleComp (xiphosOracleSpec T) Bool :=
  queryDivSeedsFin matSeed M kcfg.diversifiers >>= fun rho =>
  let inst : MLWRInstance T.Seed Sample M :=
    (rho, fun j => kcfg.seededPke.keyCfg.roundProd (rho j) s)
  let pkStar := kcfg.alg.derivePk s (rho kcfg.challengeIdx)
  .query .H_pk pkStar fun pkhStar =>
  .query .H_FO (mStar, pkhStar) fun rStar =>
  let ctRaw := kcfg.seededPke.encrypt (rho kcfg.challengeIdx)
    (kcfg.seededPke.keyCfg.roundProd (rho kcfg.challengeIdx) s) (kcfg.genSecret rStar) mStar
  let ctStar := kcfg.encodeCt ctRaw
  .query .H_ct ctStar fun cthStar =>
  .query .H_ss (mStar, cthStar) fun ssStar =>
  let key := if useReal then ssStar else kRand
  let view := kcfg.toView inst ctStar key
  compileKemGame0 kcfg.alg s matSeed ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩ (A.run view)

section KemRorGames

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

/-- **Standalone KEM real distribution (`K_0 = H_ss(m*, H_ct(ct*))`).** -/
noncomputable def kemRorRealDist
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) : PMF Bool :=
  kcfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform T.Seed).bind fun matSeed =>
      (uniform T.Msg).bind fun mStar =>
        (uniform T.SharedSecret).bind fun kRand =>
          ((kemRorGame0Comp kcfg s matSeed mStar kRand true A).runRandom []).map Prod.fst

/-- **Standalone KEM random distribution (`K_1 ← uniform T.SharedSecret`).** -/
noncomputable def kemRorRandDist
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) : PMF Bool :=
  kcfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform T.Seed).bind fun matSeed =>
      (uniform T.Msg).bind fun mStar =>
        (uniform T.SharedSecret).bind fun kRand =>
          ((kemRorGame0Comp kcfg s matSeed mStar kRand false A).runRandom []).map Prod.fst

/-- **Standalone KEM real-or-random distinguishing advantage.** -/
noncomputable def kemRorAdvantage
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) : ℝ≥0∞ :=
  pmfDist (kemRorRealDist kcfg A) (kemRorRandDist kcfg A)

end KemRorGames

/-- Search `advFoLog` for a recorded `H_FO(m, pubPkh j) = r'` matching `(q.div, q.ct)`. -/
def findRecordedKemFo? {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (q : KemDecapQuery T) :
    List (T.Msg × T.PkHash × T.FoRand) → Option T.Msg
  | [] => none
  | (m, pkh, r) :: rest =>
    match findPublishedDiv? pubKeys q.div (List.finRange M) with
    | some j =>
      if pubPkh j.1 = pkh ∧ q.ct = alg.pkeEncrypt r (pubKeys j.1).2 m then some m
      else findRecordedKemFo? alg pubKeys pubPkh q rest
    | none => none

/-- Secret-free standalone KEM decapsulation simulator using only recorded `H_FO` queries. -/
def simKemDecapComp {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) (q : KemDecapQuery T) :
    MultiOracleComp (xiphosOracleSpec T) (Option T.SharedSecret) :=
  match findRecordedKemFo? alg pubKeys pubPkh q advFoLog with
  | none => .pure none
  | some m =>
    .query .H_ct q.ct fun cth =>
    .query .H_ss (m, cth) fun ss =>
    .pure (some ss)

/-- Compile a `KemCcaAdversary` against the secret-free simulator `simKemDecapComp`. -/
def compileKemGame2 {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (challenge : KemDecapQuery T) :
    KemCcaAdversary T α → List (T.Msg × T.PkHash × T.FoRand) →
      MultiOracleComp (xiphosOracleSpec T) α
  | .pure a, _ => .pure a
  | .roQuery .H_FO (m, pkh) k, advFoLog =>
    .query .H_FO (m, pkh) fun r =>
      compileKemGame2 alg pubKeys pubPkh challenge (k r) ((m, pkh, r) :: advFoLog)
  | .roQuery i t k, advFoLog =>
    .query i t fun r => compileKemGame2 alg pubKeys pubPkh challenge (k r) advFoLog
  | .decQuery dq k, advFoLog =>
    if dq = challenge then
      compileKemGame2 alg pubKeys pubPkh challenge (k none) advFoLog
    else
      simKemDecapComp alg pubKeys pubPkh advFoLog dq >>= fun out =>
        compileKemGame2 alg pubKeys pubPkh challenge (k out) advFoLog

/-- Query budget for `compileKemGame2`: `H_ct` and `H_ss` gain at most `qD`; all other oracles
keep their direct budget `qRO`. -/
def kemGame2Budget (qRO : XiphosOracleId → ℕ) (qD : ℕ) : XiphosOracleId → ℕ
  | .H_ct => qRO .H_ct + qD
  | .H_ss => qRO .H_ss + qD
  | i => qRO i

/-- `compileKemGame2` satisfies `QueryBound (kemGame2Budget qRO qD)`. -/
theorem compileKemGame2_queryBound {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (challenge : KemDecapQuery T)
    {A : KemCcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : KemCcaQueryBound A qRO qD) (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    (compileKemGame2 alg pubKeys pubPkh challenge A advFoLog).QueryBound
      (kemGame2Budget qRO qD) := by
  induction hq generalizing advFoLog with
  | pure a _ _ => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i _ _ _ _ _ ih =>
    cases i <;>
      exact (MultiOracleComp.QueryBound.query fun r => ih r _).mono fun j => by
        cases j <;> simp [Function.update, kemGame2Budget]
  | @decQuery dq _ _ _ _ ih =>
    dsimp only [compileKemGame2]
    split_ifs
    · exact (ih none advFoLog).mono fun j => by cases j <;> simp [kemGame2Budget]
    · have hsim : (simKemDecapComp alg pubKeys pubPkh advFoLog dq).QueryBound
          (fun i => match i with | .H_ct | .H_ss => 1 | _ => 0) := by
        dsimp only [simKemDecapComp]
        cases findRecordedKemFo? alg pubKeys pubPkh dq advFoLog with
        | none => exact MultiOracleComp.QueryBound.pure _ _
        | some _ =>
          refine (MultiOracleComp.QueryBound.query fun _ =>
            MultiOracleComp.QueryBound.query fun _ =>
              MultiOracleComp.QueryBound.pure _ (fun _ => 0)).mono fun j => by
            cases j <;> simp [Function.update]
      exact (hsim.bind fun out => ih out advFoLog).mono fun j => by
        cases j <;> simp [kemGame2Budget] <;> omega

/-- `findPublishedDiv?` returns `some ⟨j, rfl⟩` when `pubKeys j` has diversifier `d`. -/
private theorem findPublishedDiv_some_of_mem {T : XiphosTypes} {M : ℕ}
    (pubKeys : Fin M → T.Div × T.Pk) (hinj : Function.Injective fun j => (pubKeys j).1)
    (j : Fin M) :
    findPublishedDiv? pubKeys (pubKeys j).1 (List.finRange M) = some ⟨j, rfl⟩ := by
  have hmem : ∀ (l : List (Fin M)),
      (∀ i ∈ l, (pubKeys i).1 = (pubKeys j).1 → i = j) →
      j ∈ l → findPublishedDiv? pubKeys (pubKeys j).1 l = some ⟨j, rfl⟩ := by
    intro l huniq hj
    induction l with
    | nil => cases hj
    | cons a rest ih =>
      dsimp only [findPublishedDiv?]
      split_ifs with heq
      · exact congrArg some (Subtype.ext (huniq a List.mem_cons_self heq))
      · exact ih (fun i hi => huniq i (List.mem_cons_of_mem _ hi))
          ((List.mem_cons.mp hj).resolve_left fun h => heq (by rw [h]))
  exact hmem (List.finRange M) (fun i _ h => hinj h) (List.mem_finRange j)

/-- `findRecordedKemFo?` soundness: a returned message `m` witnesses an entry `(m, pubPkh j, r)`
in `advFoLog` matching `q.div = (pubKeys j).1` and `q.ct = pkeEncrypt r (pubKeys j).2 m`. -/
private theorem findRecordedKemFo_some {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (q : KemDecapQuery T)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {m : T.Msg}
    (h : findRecordedKemFo? alg pubKeys pubPkh q advFoLog = some m) :
    ∃ (j : {i : Fin M // (pubKeys i).1 = q.div}) (r : T.FoRand),
      findPublishedDiv? pubKeys q.div (List.finRange M) = some j ∧
      (m, pubPkh j.1, r) ∈ advFoLog ∧ q.ct = alg.pkeEncrypt r (pubKeys j.1).2 m := by
  induction advFoLog with
  | nil => cases h
  | cons e rest ih =>
    obtain ⟨m', pkh', r'⟩ := e
    dsimp only [findRecordedKemFo?] at h
    cases hf : findPublishedDiv? pubKeys q.div (List.finRange M) with
    | none => rw [hf] at h; cases h
    | some j =>
      rw [hf] at h; dsimp only at h
      by_cases hc : pubPkh j.1 = pkh' ∧ q.ct = alg.pkeEncrypt r' (pubKeys j.1).2 m'
      · rw [ite_eq_left hc] at h; cases h
        exact ⟨j, r', rfl, hc.1 ▸ List.mem_cons_self, hc.2⟩
      · rw [ite_eq_right hc] at h
        obtain ⟨j', r, hf', hm', hct'⟩ := ih h
        rw [hf] at hf'; cases hf'
        exact ⟨j, r, rfl, List.mem_cons_of_mem _ hm', hct'⟩

/-- `findRecordedKemFo?` completeness: if `q` matches `(m, pubPkh j, r) ∈ advFoLog`, then
`findRecordedKemFo?` returns `some _`. -/
private theorem findRecordedKemFo_none {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (q : KemDecapQuery T)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    (h : findRecordedKemFo? alg pubKeys pubPkh q advFoLog = none)
    {j : {i : Fin M // (pubKeys i).1 = q.div}}
    (hf : findPublishedDiv? pubKeys q.div (List.finRange M) = some j)
    {m : T.Msg} {r : T.FoRand} (hm : (m, pubPkh j.1, r) ∈ advFoLog) :
    q.ct ≠ alg.pkeEncrypt r (pubKeys j.1).2 m := by
  induction advFoLog with
  | nil => cases hm
  | cons e rest ih =>
    obtain ⟨m', pkh', r'⟩ := e
    dsimp only [findRecordedKemFo?] at h; rw [hf] at h; dsimp only at h
    by_cases hc : pubPkh j.1 = pkh' ∧ q.ct = alg.pkeEncrypt r' (pubKeys j.1).2 m'
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h
      rcases List.mem_cons.mp hm with heq | hrest
      · cases heq; intro hct; exact hc ⟨rfl, hct⟩
      · exact ih h hrest

/-- Predicate asserting `log` contains an `H_div(unpubSeed, _)` query. -/
private def HasUnpubDivHit {T : XiphosTypes} (unpubSeed : T.Seed)
    (log : (xiphosOracleSpec T).Log) : Prop :=
  ∃ d : T.Div, ⟨.H_div, (unpubSeed, d)⟩ ∈ log.keys

/-- Invariant maintained by `kem12_fixed_seed_aux` relating the real log `log0` (containing
`initLog01`) and the simulator log `log2` (without `initLog01`). -/
private structure Kem12Inv {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (unpubSeed : T.Seed)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (log0 log2 : (xiphosOracleSpec T).Log) : Prop where
  agree : ∀ x, (∀ j : Fin M, x ≠ ⟨.H_div, (unpubSeed, (pubKeys j).1)⟩) →
    log0.dlookup x = log2.dlookup x
  pubDiv : ∀ j : Fin M,
    log0.dlookup ⟨.H_div, (unpubSeed, (pubKeys j).1)⟩ = some (alg.pkSeed (pubKeys j).2)
  pkEq : ∀ j : Fin M, alg.derivePk s (alg.pkSeed (pubKeys j).2) = (pubKeys j).2
  pubPk : ∀ j : Fin M, log2.dlookup ⟨.H_pk, (pubKeys j).2⟩ = some (pubPkh j)
  noDiv : ∀ d : T.Div, log2.dlookup ⟨.H_div, (unpubSeed, d)⟩ = none
  syncFo : ∀ m pkh r, (m, pkh, r) ∈ advFoLog ↔ log2.dlookup ⟨.H_FO, (m, pkh)⟩ = some r
  noDfr : ∀ m pkh r, (m, pkh, r) ∈ advFoLog → ∀ j : Fin M, pubPkh j = pkh →
    alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) = m

/-- Push a fresh non-`H_div`/non-`H_pk`/non-`H_FO` entry `(x, r)` onto both logs in `Kem12Inv`. -/
private theorem Kem12Inv.cons_other {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {unpubSeed : T.Seed} {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    {log0 log2 : (xiphosOracleSpec T).Log}
    (hinv : Kem12Inv alg s pubKeys pubPkh unpubSeed advFoLog log0 log2)
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i} {r : (xiphosOracleSpec T).range i}
    (hdiv : i ≠ .H_div) (hpk : i ≠ .H_pk) (hfo : i ≠ .H_FO) :
    Kem12Inv alg s pubKeys pubPkh unpubSeed advFoLog
      (⟨⟨i, t⟩, r⟩ :: log0) (⟨⟨i, t⟩, r⟩ :: log2) where
  agree x hx := by
    by_cases hxe : x = ⟨i, t⟩
    · subst hxe; simp
    · rw [dlookup_cons_ne' hxe, dlookup_cons_ne' hxe, hinv.agree x hx]
  pubDiv j := by
    rw [dlookup_cons_ne' (spec := xiphosOracleSpec T)
      (fun h => hdiv (congrArg Sigma.fst h).symm)]; exact hinv.pubDiv j
  pkEq := hinv.pkEq
  pubPk j := by
    rw [dlookup_cons_ne' (spec := xiphosOracleSpec T)
      (fun h => hpk (congrArg Sigma.fst h).symm)]; exact hinv.pubPk j
  noDiv d := by
    rw [dlookup_cons_ne' (spec := xiphosOracleSpec T)
      (fun h => hdiv (congrArg Sigma.fst h).symm)]; exact hinv.noDiv d
  syncFo m pkh r' := by
    rw [dlookup_cons_ne' (spec := xiphosOracleSpec T)
      (fun h => hfo (congrArg Sigma.fst h).symm)]; exact hinv.syncFo m pkh r'
  noDfr := hinv.noDfr

/-- Step `kem12_fixed_seed_aux` through a single shared query `i ∈ {.H_ct, .H_ss}` on both logs. -/
private theorem kem12_shared_query_step {T : XiphosTypes} {M : ℕ} {α : Type} {alg : XiphosAlg T}
    {s : T.SecretVec} {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {unpubSeed : T.Seed} {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    {log0 log2 : (xiphosOracleSpec T).Log}
    (hinv : Kem12Inv alg s pubKeys pubPkh unpubSeed advFoLog log0 log2)
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
    (hdiv : i ≠ .H_div) (hpk : i ≠ .H_pk) (hfo : i ≠ .H_FO)
    (k0 k2 : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α)
    (E : Set α) {c : ℝ≥0∞}
    (hstep : ∀ r l0 l2, Kem12Inv alg s pubKeys pubPkh unpubSeed advFoLog l0 l2 →
      l0.count .H_pk = log0.count .H_pk → l0.count .H_FO = log0.count .H_FO →
      ((k0 r).runRandom l0).toOuterMeasure {y | y.1 ∈ E} ≤
        ((k2 r).runRandom l2).toOuterMeasure {y | y.1 ∈ E} +
        ((k2 r).runRandom l2).toOuterMeasure {y | HasUnpubDivHit unpubSeed y.2} + c ∧
      ((k2 r).runRandom l2).toOuterMeasure {y | y.1 ∈ E} ≤
        ((k0 r).runRandom l0).toOuterMeasure {y | y.1 ∈ E} +
        ((k2 r).runRandom l2).toOuterMeasure {y | HasUnpubDivHit unpubSeed y.2} + c) :
    ((MultiOracleComp.query i t k0).runRandom log0).toOuterMeasure {y | y.1 ∈ E} ≤
      ((MultiOracleComp.query i t k2).runRandom log2).toOuterMeasure {y | y.1 ∈ E} +
      ((MultiOracleComp.query i t k2).runRandom log2).toOuterMeasure
        {y | HasUnpubDivHit unpubSeed y.2} + c ∧
    ((MultiOracleComp.query i t k2).runRandom log2).toOuterMeasure {y | y.1 ∈ E} ≤
      ((MultiOracleComp.query i t k0).runRandom log0).toOuterMeasure {y | y.1 ∈ E} +
      ((MultiOracleComp.query i t k2).runRandom log2).toOuterMeasure
        {y | HasUnpubDivHit unpubSeed y.2} + c := by
  have hnotPub : ∀ j : Fin M, (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠
      ⟨.H_div, (unpubSeed, (pubKeys j).1)⟩ := fun j h => hdiv (congrArg Sigma.fst h)
  have heqLook : log0.dlookup ⟨i, t⟩ = log2.dlookup ⟨i, t⟩ := hinv.agree ⟨i, t⟩ hnotPub
  cases hlook : log2.dlookup ⟨i, t⟩ with
  | some r =>
    rw [xrunRandom_query_some (heqLook.trans hlook), xrunRandom_query_some hlook]
    exact hstep r log0 log2 hinv rfl rfl
  | none =>
    rw [xrunRandom_query_none (heqLook.trans hlook), xrunRandom_query_none hlook]
    exact bind_two_dirs_le _ _ _ _ _ _ _ _ fun r _ =>
      hstep r (⟨⟨i, t⟩, r⟩ :: log0) (⟨⟨i, t⟩, r⟩ :: log2) (hinv.cons_other hdiv hpk hfo)
        (by simp [OracleSpec.Log.count, hpk])
        (by simp [OracleSpec.Log.count, hfo])

/-- Per-decapsulation bad-event bound for an unpublished diversifier in `decapKemGame0Comp`. -/
private theorem kem_unpub_bad_le {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (unpubSeed : T.Seed) (q : KemDecapQuery T) (log0 : (xiphosOracleSpec T).Log) {γ : ℝ≥0∞}
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hnoDiv : log0.dlookup ⟨.H_div, (unpubSeed, q.div)⟩ = none) :
    ((decapKemGame0Comp alg s unpubSeed q).runRandom log0).toOuterMeasure
        {y | y.1 ≠ none} ≤
      (log0.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed +
      (log0.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ := by
  let m := alg.pkeDecrypt s q.ct
  dsimp only [decapKemGame0Comp]
  rw [runRandom_query_none (spec := xiphosOracleSpec T) hnoDiv, PMF.toOuterMeasure_bind_apply]
  let BPk : Set T.Seed := {rho | ∃ t, ⟨.H_pk, t⟩ ∈ log0.keys ∧ alg.pkSeed t = rho}
  have hBPk : (uniform T.Seed).toOuterMeasure BPk ≤
      (log0.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed := by
    rw [uniform_apply_set]; gcongr; exact_mod_cast ncard_log_proj_le log0 .H_pk alg.pkSeed
  refine (ENNReal.tsum_le_tsum (g := fun rhoD =>
    BPk.indicator (uniform T.Seed) rhoD +
      (uniform T.Seed) rhoD * ((log0.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ))
    fun rhoD => ?_).trans ?_
  · by_cases hr : rhoD ∈ BPk
    · calc _ ≤ (uniform T.Seed) rhoD * 1 :=
              mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _
        _ ≤ BPk.indicator (uniform T.Seed) rhoD +
              (uniform T.Seed) rhoD * ((log0.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ) := by
            rw [Set.indicator_of_mem hr]; simp
    · have hpkNone : (⟨⟨.H_div, (unpubSeed, q.div)⟩, rhoD⟩ :: log0).dlookup
          ⟨.H_pk, alg.derivePk s rhoD⟩ = none := by
        rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h),
          List.dlookup_eq_none]
        intro hm; exact hr ⟨alg.derivePk s rhoD, hm, alg.pkSeed_derivePk s rhoD⟩
      refine (mul_le_mul_right ?_ _).trans (le_add_self)
      rw [xrunRandom_query_none hpkNone, PMF.toOuterMeasure_bind_apply]
      let BFO : Set T.PkHash := {pkh | ∃ t, ⟨.H_FO, t⟩ ∈ log0.keys ∧ t.2 = pkh}
      have hBFO : (uniform T.PkHash).toOuterMeasure BFO ≤
          (log0.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash := by
        rw [uniform_apply_set]; gcongr; exact_mod_cast ncard_log_proj_le log0 .H_FO Prod.snd
      refine (ENNReal.tsum_le_tsum (g := fun pkhD =>
        BFO.indicator (uniform T.PkHash) pkhD + (uniform T.PkHash) pkhD * γ)
        fun pkhD => ?_).trans ?_
      · by_cases hp : pkhD ∈ BFO
        · calc _ ≤ (uniform T.PkHash) pkhD * 1 :=
                  mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _
            _ ≤ BFO.indicator (uniform T.PkHash) pkhD + (uniform T.PkHash) pkhD * γ := by
                rw [Set.indicator_of_mem hp]; simp
        · have hfoNone : (⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ ::
              ⟨⟨.H_div, (unpubSeed, q.div)⟩, rhoD⟩ :: log0).dlookup
              ⟨.H_FO, (m, pkhD)⟩ = none := by
            rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h),
              List.dlookup_eq_none]
            intro hm; exact hp ⟨(m, pkhD), hm, rfl⟩
          refine (mul_le_mul_right ?_ _).trans (le_add_self)
          rw [xrunRandom_query_none hfoNone, PMF.toOuterMeasure_bind_apply]
          refine (ENNReal.tsum_le_tsum (g := fun rPrime =>
            ({r | alg.pkeEncrypt r (alg.derivePk s rhoD) m = q.ct} : Set T.FoRand).indicator
              (uniform T.FoRand) rPrime) fun rPrime => ?_).trans ?_
          · by_cases hct : q.ct = alg.pkeEncrypt rPrime (alg.derivePk s rhoD) m
            · calc _ ≤ (uniform T.FoRand) rPrime * 1 :=
                      mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _
                _ = ({r | alg.pkeEncrypt r (alg.derivePk s rhoD) m = q.ct} : Set T.FoRand).indicator
                      (uniform T.FoRand) rPrime := by
                    simp [Set.indicator, hct.symm]
            · rw [ite_eq_right hct]
              have hz : ((MultiOracleComp.pure (spec := xiphosOracleSpec T)
                  (none : Option T.SharedSecret)).runRandom
                  (⟨⟨.H_FO, (m, pkhD)⟩, rPrime⟩ :: ⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ ::
                    ⟨⟨.H_div, (unpubSeed, q.div)⟩, rhoD⟩ :: log0)).toOuterMeasure
                  {y | y.1 ≠ none} = 0 := by
                have hp : (MultiOracleComp.pure (spec := xiphosOracleSpec T)
                    (none : Option T.SharedSecret)).runRandom
                    (⟨⟨.H_FO, (m, pkhD)⟩, rPrime⟩ :: ⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ ::
                      ⟨⟨.H_div, (unpubSeed, q.div)⟩, rhoD⟩ :: log0) =
                    PMF.pure (none, ⟨⟨.H_FO, (m, pkhD)⟩, rPrime⟩ ::
                      ⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ ::
                      ⟨⟨.H_div, (unpubSeed, q.div)⟩, rhoD⟩ :: log0) := rfl
                rw [hp, PMF.toOuterMeasure_pure_apply]
                simp
              rw [hz, mul_zero]; exact zero_le
          · rw [← PMF.toOuterMeasure_apply]
            exact hSpread (alg.derivePk s rhoD) m q.ct
      · rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, pmf_tsum_mul_const]
        exact add_le_add_left hBFO _
  · rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, pmf_tsum_mul_const]
    exact (add_le_add_left hBPk _).trans_eq (by ac_rfl)

/-- Two-step `H_ct` followed by `H_ss` shared query lift used by `kem12_fixed_seed_aux` on a
recorded ciphertext hit (keeps the outer induction term shallow). -/
private theorem kem12_ct_ss_step {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (unpubSeed : T.Seed) (ct : T.Ct) (m : T.Msg)
    (k0 k2 : T.SharedSecret → MultiOracleComp (xiphosOracleSpec T) α)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log0 log2 : (xiphosOracleSpec T).Log}
    (hinv : Kem12Inv alg s pubKeys pubPkh unpubSeed advFoLog log0 log2)
    (E : Set α) {c : ℝ≥0∞}
    (hih : ∀ ss l0 l2, Kem12Inv alg s pubKeys pubPkh unpubSeed advFoLog l0 l2 →
      l0.count .H_pk = log0.count .H_pk → l0.count .H_FO = log0.count .H_FO →
      ((k0 ss).runRandom l0).toOuterMeasure {y | y.1 ∈ E} ≤
        ((k2 ss).runRandom l2).toOuterMeasure {y | y.1 ∈ E} +
        ((k2 ss).runRandom l2).toOuterMeasure {y | HasUnpubDivHit unpubSeed y.2} + c ∧
      ((k2 ss).runRandom l2).toOuterMeasure {y | y.1 ∈ E} ≤
        ((k0 ss).runRandom l0).toOuterMeasure {y | y.1 ∈ E} +
        ((k2 ss).runRandom l2).toOuterMeasure {y | HasUnpubDivHit unpubSeed y.2} + c) :
    ((MultiOracleComp.query .H_ct ct fun cth => .query .H_ss (m, cth) k0).runRandom
        log0).toOuterMeasure {y | y.1 ∈ E} ≤
      ((MultiOracleComp.query .H_ct ct fun cth => .query .H_ss (m, cth) k2).runRandom
        log2).toOuterMeasure {y | y.1 ∈ E} +
      ((MultiOracleComp.query .H_ct ct fun cth => .query .H_ss (m, cth) k2).runRandom
        log2).toOuterMeasure {y | HasUnpubDivHit unpubSeed y.2} + c ∧
    ((MultiOracleComp.query .H_ct ct fun cth => .query .H_ss (m, cth) k2).runRandom
        log2).toOuterMeasure {y | y.1 ∈ E} ≤
      ((MultiOracleComp.query .H_ct ct fun cth => .query .H_ss (m, cth) k0).runRandom
        log0).toOuterMeasure {y | y.1 ∈ E} +
      ((MultiOracleComp.query .H_ct ct fun cth => .query .H_ss (m, cth) k2).runRandom
        log2).toOuterMeasure {y | HasUnpubDivHit unpubSeed y.2} + c :=
  kem12_shared_query_step (i := .H_ct) (t := ct) hinv (by decide) (by decide) (by decide)
    (fun cth => .query .H_ss (m, cth) k0) (fun cth => .query .H_ss (m, cth) k2) E
    (c := c) fun cth _ _ hinv1 hcp1 hcf1 =>
      kem12_shared_query_step (i := .H_ss) (t := (m, cth)) hinv1 (by decide) (by decide)
        (by decide) k0 k2 E (c := c)
        fun ss l0' l2' hinv2 hcp2 hcf2 =>
          hih ss l0' l2' hinv2 (hcp2.trans hcp1) (hcf2.trans hcf1)

/-- Combined lazy-ROM `H_div(unpubSeed, ·)` decoupling and `O_Dec^{KEM}` simulation for a fixed
`unpubSeed`: bridges real single-`matSeed` `compileKemGame0` on `log0` to secret-free
`compileKemGame2` on `log2`. -/
private theorem kem12_fixed_seed_aux {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (_ : Function.Injective fun j => (pubKeys j).1) (hinjPkh : Function.Injective pubPkh)
    (unpubSeed : T.Seed) (challenge : KemDecapQuery T) {γ : ℝ≥0∞}
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    {bPk bFO : ℕ} {A : KemCcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : KemCcaQueryBound A qRO qD) {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    {log0 log2 : (xiphosOracleSpec T).Log}
    (hinv : Kem12Inv alg s pubKeys pubPkh unpubSeed advFoLog log0 log2)
    (hbPk : log0.count .H_pk + qRO .H_pk ≤ bPk) (hbFO : log0.count .H_FO + qRO .H_FO ≤ bFO)
    (E : Set α) :
    let δ := pkeMaxKeyDfr alg s pubKeys
    let εDec := (bPk : ℝ≥0∞) / Fintype.card T.Seed + (bFO : ℝ≥0∞) / Fintype.card T.PkHash + γ
    ((compileKemGame0 alg s unpubSeed challenge A).runRandom log0).toOuterMeasure {y | y.1 ∈ E} ≤
      ((compileKemGame2 alg pubKeys pubPkh challenge A advFoLog).runRandom log2).toOuterMeasure
        {y | y.1 ∈ E} +
      ((compileKemGame2 alg pubKeys pubPkh challenge A advFoLog).runRandom log2).toOuterMeasure
        {y | HasUnpubDivHit unpubSeed y.2} +
      ((qRO .H_FO : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec) ∧
    ((compileKemGame2 alg pubKeys pubPkh challenge A advFoLog).runRandom log2).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((compileKemGame0 alg s unpubSeed challenge A).runRandom log0).toOuterMeasure {y | y.1 ∈ E} +
      ((compileKemGame2 alg pubKeys pubPkh challenge A advFoLog).runRandom log2).toOuterMeasure
        {y | HasUnpubDivHit unpubSeed y.2} +
      ((qRO .H_FO : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec) := by
  intro δ εDec
  induction hq generalizing advFoLog log0 log2 with
  | pure a qRO qD =>
    simp only [compileKemGame0, compileKemGame2, MultiOracleComp.runRandom,
      PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right (le_add_right le_rfl), le_add_right (le_add_right le_rfl)⟩
  | @roQuery i t k qRO qD _ ih =>
    by_cases hdiv : ∃ d : T.Div, (⟨i, t⟩ : (xiphosOracleSpec T).Query) = ⟨.H_div, (unpubSeed, d)⟩
    · obtain ⟨d, hd⟩ := hdiv
      have hi : i = .H_div := congrArg Sigma.fst hd
      subst hi
      have ht : t = (unpubSeed, d) := eq_of_heq (Sigma.mk.inj hd).2
      subst ht
      have hone : ((compileKemGame2 alg pubKeys pubPkh challenge
          (.roQuery .H_div (unpubSeed, d) k) advFoLog).runRandom log2).toOuterMeasure
          {y | HasUnpubDivHit unpubSeed y.2} = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hs =>
          let ⟨_, _, h1, hm, _, _⟩ := runRandom_query_step' hs
          ⟨d, List.mem_keys_of_mem (runRandom_log_subset h1 hm)⟩
      dsimp only [compileKemGame2] at hone ⊢
      rw [hone]
      exact ⟨((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl),
        ((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl)⟩
    · push Not at hdiv
      have hnotPub : ∀ j : Fin M,
          (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (unpubSeed, (pubKeys j).1)⟩ :=
        fun j => hdiv (pubKeys j).1
      cases i with
      | H_FO =>
        obtain ⟨m, pkh⟩ := t
        rw [Function.update_self]
        dsimp only [compileKemGame0, compileKemGame2]
        cases hlook : log2.dlookup ⟨.H_FO, (m, pkh)⟩ with
        | some r =>
          rw [xrunRandom_query_some ((hinv.agree ⟨.H_FO, (m, pkh)⟩ hnotPub).trans hlook),
            xrunRandom_query_some hlook]
          have hmem : (m, pkh, r) ∈ advFoLog := (hinv.syncFo m pkh r).mpr hlook
          have hinv' : Kem12Inv alg s pubKeys pubPkh unpubSeed ((m, pkh, r) :: advFoLog)
              log0 log2 :=
            { agree := hinv.agree, pubDiv := hinv.pubDiv, pkEq := hinv.pkEq,
              pubPk := hinv.pubPk, noDiv := hinv.noDiv
              syncFo := fun m' pkh' r' => by
                rw [List.mem_cons]
                exact ⟨fun h => h.elim (fun he => by cases he; exact hlook)
                  (hinv.syncFo m' pkh' r').mp, fun h => Or.inr ((hinv.syncFo m' pkh' r').mpr h)⟩
              noDfr := fun m' pkh' r' hm' => by
                rcases List.mem_cons.mp hm' with he | hr
                · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he; exact hinv.noDfr _ _ _ hmem
                · exact hinv.noDfr m' pkh' r' hr }
          have hres := ih r hinv'
            (by simpa [Function.update] using hbPk)
            (by simp only [Function.update_self] at hbFO; omega)
          have hle : (qRO .H_FO : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec ≤
              ((qRO .H_FO + 1 : ℕ) : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec := by
            push_cast; rw [add_mul, one_mul]
            exact add_le_add (le_add_right le_rfl) le_rfl
          exact ⟨hres.1.trans (add_le_add le_rfl hle), hres.2.trans (add_le_add le_rfl hle)⟩
        | none =>
          rw [xrunRandom_query_none ((hinv.agree ⟨.H_FO, (m, pkh)⟩ hnotPub).trans hlook),
            xrunRandom_query_none hlook]
          let B : Set T.FoRand :=
            {r | ∃ j : Fin M, pubPkh j = pkh ∧
              alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m}
          have hB : (uniform T.FoRand).toOuterMeasure B ≤ δ := by
            by_cases hex : ∃ j : Fin M, pubPkh j = pkh
            · obtain ⟨j₀, hj₀⟩ := hex
              refine ((uniform T.FoRand).toOuterMeasure.mono ?_).trans
                (pke_fail_prob_le_maxKeyDfr alg s pubKeys j₀ m)
              rintro r ⟨j, hj, hf⟩; rwa [← hinjPkh (hj.trans hj₀.symm)]
            · have : B = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ => hex ⟨j, hj⟩
              rw [this]; simp
          refine (uniform_bind_two_dirs_split_le
            (fun r => (compileKemGame0 alg s unpubSeed challenge (k r)).runRandom
              (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log0))
            (fun r => (compileKemGame2 alg pubKeys pubPkh challenge (k r)
              ((m, pkh, r) :: advFoLog)).runRandom (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log2))
            (fun r => (compileKemGame2 alg pubKeys pubPkh challenge (k r)
              ((m, pkh, r) :: advFoLog)).runRandom (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log2))
            {y : α × (xiphosOracleSpec T).Log | y.1 ∈ E}
            {y : α × (xiphosOracleSpec T).Log | HasUnpubDivHit unpubSeed y.2} B hB
            (c := (qRO .H_FO : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec) fun r hr => ?_).imp
              (fun h => h.trans_eq (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl))
              (fun h => h.trans_eq (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl))
          have hinv' : Kem12Inv alg s pubKeys pubPkh unpubSeed ((m, pkh, r) :: advFoLog)
              (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log0) (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log2) :=
              { agree := fun x hx => by
                  by_cases hxe : x = ⟨.H_FO, (m, pkh)⟩
                  · subst hxe; simp
                  · rw [xdlookup_cons_ne hxe, xdlookup_cons_ne hxe, hinv.agree x hx]
                pubDiv := fun j => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.pubDiv j
                pkEq := hinv.pkEq
                pubPk := fun j => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.pubPk j
                noDiv := fun d => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.noDiv d
                syncFo := fun m' pkh' r' => by
                  by_cases hxe : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) =
                      ⟨.H_FO, (m, pkh)⟩
                  · have ⟨hm, hp⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hxe).2)
                    subst hm hp; simp only [List.dlookup_cons_eq, Option.some.injEq, List.mem_cons]
                    exact ⟨fun h => h.elim (fun he => by cases he; rfl)
                        (fun hm' => by
                          have := (hinv.syncFo m' pkh' r').mp hm'; rw [hlook] at this; cases this),
                      fun h => Or.inl (by subst h; rfl)⟩
                  · rw [xdlookup_cons_ne hxe, List.mem_cons]
                    exact ⟨fun h => h.elim (fun he => by cases he; exact absurd rfl hxe)
                      (hinv.syncFo m' pkh' r').mp, fun h => Or.inr ((hinv.syncFo m' pkh' r').mpr h)⟩
                noDfr := fun m' pkh' r' hm' j hj => by
                  rcases List.mem_cons.mp hm' with he | hrest
                  · cases he; by_contra hne; exact hr ⟨j, hj, hne⟩
                  · exact hinv.noDfr m' pkh' r' hrest j hj }
          have hPk' :
              OracleSpec.Log.count (spec := xiphosOracleSpec T)
                (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log0) .H_pk + qRO .H_pk ≤ bPk := by
            change List.countP _ (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log0) + qRO .H_pk ≤ bPk
            rw [List.countP_cons]
            simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [Function.update_of_ne (by decide : XiphosOracleId.H_pk ≠ .H_FO)] at hbPk
            exact hbPk
          have hFO' :
              OracleSpec.Log.count (spec := xiphosOracleSpec T)
                (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log0) .H_FO + qRO .H_FO ≤ bFO := by
            change List.countP _ (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log0) + qRO .H_FO ≤ bFO
            rw [List.countP_cons]; simp only [decide_true, ↓reduceIte]
            change List.countP _ log0 + _ ≤ bFO at hbFO
            simp only [Function.update_self] at hbFO; omega
          exact ih r hinv' hPk' hFO'
      | H_div =>
        rw [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_div)]
        dsimp only [compileKemGame0, compileKemGame2]
        cases hlook : log2.dlookup ⟨.H_div, t⟩ with
        | some r =>
          rw [xrunRandom_query_some ((hinv.agree ⟨.H_div, t⟩ hnotPub).trans hlook),
            xrunRandom_query_some hlook]
          exact ih r hinv
            (by simpa [Function.update] using hbPk) (by simpa [Function.update] using hbFO)
        | none =>
          rw [xrunRandom_query_none ((hinv.agree ⟨.H_div, t⟩ hnotPub).trans hlook),
            xrunRandom_query_none hlook]
          refine bind_two_dirs_le _ _ _ _ _ _ _ _ fun r _ =>
            ih r
              { agree := fun x hx => by
                  by_cases hxe : x = ⟨.H_div, t⟩
                  · subst hxe; simp
                  · rw [xdlookup_cons_ne hxe, xdlookup_cons_ne hxe, hinv.agree x hx]
                pubDiv := fun j => by
                  rw [xdlookup_cons_ne (Ne.symm (hnotPub j))]; exact hinv.pubDiv j
                pkEq := hinv.pkEq
                pubPk := fun j => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.pubPk j
                noDiv := fun d => by
                  rw [xdlookup_cons_ne (fun h => hdiv d h.symm)]; exact hinv.noDiv d
                syncFo := fun m' pkh' r' => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.syncFo m' pkh' r'
                noDfr := hinv.noDfr }
              (by simpa [OracleSpec.Log.count, List.countP_cons, Function.update] using hbPk)
              (by simpa [OracleSpec.Log.count, List.countP_cons, Function.update] using hbFO)
      | H_pk =>
        rw [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_pk)]
        dsimp only [compileKemGame0, compileKemGame2]
        cases hlook : log2.dlookup ⟨.H_pk, t⟩ with
        | some r =>
          rw [xrunRandom_query_some ((hinv.agree ⟨.H_pk, t⟩ hnotPub).trans hlook),
            xrunRandom_query_some hlook]
          exact ih r hinv
            (by simp only [Function.update_self] at hbPk; omega)
            (by simpa [Function.update] using hbFO)
        | none =>
          rw [xrunRandom_query_none ((hinv.agree ⟨.H_pk, t⟩ hnotPub).trans hlook),
            xrunRandom_query_none hlook]
          refine bind_two_dirs_le _ _ _ _ _ _ _ _ fun r _ =>
            ih r
              { agree := fun x hx => by
                  by_cases hxe : x = ⟨.H_pk, t⟩
                  · subst hxe; simp
                  · rw [xdlookup_cons_ne hxe, xdlookup_cons_ne hxe, hinv.agree x hx]
                pubDiv := fun j => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.pubDiv j
                pkEq := hinv.pkEq
                pubPk := fun j => by
                  rw [xdlookup_cons_ne (by
                    intro h; have heq := hinv.pubPk j
                    have ht := eq_of_heq (Sigma.mk.inj h).2; subst ht
                    rw [hlook] at heq; cases heq)]
                  exact hinv.pubPk j
                noDiv := fun d => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.noDiv d
                syncFo := fun m' pkh' r' => by
                  rw [xdlookup_cons_ne (by intro h; cases h)]; exact hinv.syncFo m' pkh' r'
                noDfr := hinv.noDfr }
              (by
                rw [OracleSpec.Log.count, List.countP_cons]; simp only [decide_true, ↓reduceIte]
                simp only [OracleSpec.Log.count] at hbPk
                simp only [Function.update_self] at hbPk; omega)
              (by simpa [OracleSpec.Log.count, List.countP_cons, Function.update] using hbFO)
      | H_ct =>
        rw [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_ct)]
        exact kem12_shared_query_step hinv (by decide) (by decide) (by decide) _ _ E
          fun r l0 l2 hinv' hcp hcf => ih r hinv'
            (by rw [hcp]; simpa [Function.update] using hbPk)
            (by rw [hcf]; simpa [Function.update] using hbFO)
      | H_ss =>
        rw [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_ss)]
        exact kem12_shared_query_step hinv (by decide) (by decide) (by decide) _ _ E
          fun r l0 l2 hinv' hcp hcf => ih r hinv'
            (by rw [hcp]; simpa [Function.update] using hbPk)
            (by rw [hcf]; simpa [Function.update] using hbFO)
      | H_fb =>
        rw [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_fb)]
        exact kem12_shared_query_step hinv (by decide) (by decide) (by decide) _ _ E
          fun r l0 l2 hinv' hcp hcf => ih r hinv'
            (by rw [hcp]; simpa [Function.update] using hbPk)
            (by rw [hcf]; simpa [Function.update] using hbFO)
      | H_KDF =>
        rw [Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_KDF)]
        exact kem12_shared_query_step hinv (by decide) (by decide) (by decide) _ _ E
          fun r l0 l2 hinv' hcp hcf => ih r hinv'
            (by rw [hcp]; simpa [Function.update] using hbPk)
            (by rw [hcf]; simpa [Function.update] using hbFO)
  | @decQuery dq k qRO qD _ ih =>
    dsimp only [compileKemGame0, compileKemGame2]
    split_ifs
    · have hle : (qRO .H_FO : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec ≤
          (qRO .H_FO : ℝ≥0∞) * δ + ((qD + 1 : ℕ) : ℝ≥0∞) * εDec := by
        push_cast; rw [add_mul, one_mul]
        exact add_le_add_right (le_add_right le_rfl) _
      exact (ih none hinv hbPk hbFO).imp
        (fun h => h.trans (add_le_add_right hle _))
        (fun h => h.trans (add_le_add_right hle _))
    · cases hf : findPublishedDiv? pubKeys dq.div (List.finRange M) with
      | none =>
        have hsimNone : findRecordedKemFo? alg pubKeys pubPkh dq advFoLog = none := by
          cases advFoLog with
          | nil => rfl
          | cons e rest => dsimp only [findRecordedKemFo?]; rw [hf]
        have hnoDiv0 : log0.dlookup ⟨.H_div, (unpubSeed, dq.div)⟩ = none := by
          rw [hinv.agree ⟨.H_div, (unpubSeed, dq.div)⟩ fun j he => by
            have hd := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj he).2)).2
            have hmem : ∀ l, dq.div ∈ l.map (fun i => (pubKeys i).1) →
                (findPublishedDiv? pubKeys dq.div l).isSome := by
              intro l hl; induction l with
              | nil => cases hl
              | cons a rs ihl =>
                dsimp only [findPublishedDiv?]
                split_ifs with ha
                · rfl
                · exact ihl ((List.mem_cons.mp hl).resolve_left fun h => ha h.symm)
            have := hmem (List.finRange M) (List.mem_map.mpr ⟨j, List.mem_finRange j, hd.symm⟩)
            rw [hf] at this; cases this]
          exact hinv.noDiv dq.div
        have hbad : ((decapKemGame0Comp alg s unpubSeed dq).runRandom log0).toOuterMeasure
            {y | y.1 ≠ none} ≤ εDec := by
          refine (kem_unpub_bad_le alg s unpubSeed dq log0 hSpread hnoDiv0).trans ?_
          dsimp only [εDec]
          exact add_le_add (add_le_add
            (ENNReal.div_le_div_right (by exact_mod_cast (show log0.count .H_pk ≤ bPk by omega)) _)
            (ENNReal.div_le_div_right (by exact_mod_cast (show log0.count .H_FO ≤ bFO by omega)) _))
            le_rfl
        rw [show simKemDecapComp alg pubKeys pubPkh advFoLog dq = .pure none by
          simp [simKemDecapComp, hsimNone]]
        have hd := runRandom_bind_diff_le (decapKemGame0Comp alg s unpubSeed dq) none
          (fun out => compileKemGame0 alg s unpubSeed challenge (k out)) log0 E
        have hih := ih none hinv hbPk hbFO
        exact ⟨(hd.1.trans (add_le_add le_rfl hbad)).trans
            ((add_le_add hih.1 le_rfl).trans_eq
              (by
                dsimp only [Bind.bind, MultiOracleComp.bind]
                rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl)),
          (hih.2.trans (add_le_add (add_le_add (hd.2.trans (add_le_add le_rfl hbad)) le_rfl)
            le_rfl)).trans_eq
              (by
                dsimp only [Bind.bind, MultiOracleComp.bind]
                rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl)⟩
      | some jSub =>
        let j := jSub.1
        have hdivJ : (pubKeys j).1 = dq.div := jSub.2
        let m := alg.pkeDecrypt s dq.ct
        have hdivLook : log0.dlookup ⟨.H_div, (unpubSeed, dq.div)⟩ =
            some (alg.pkSeed (pubKeys j).2) := by
          rw [← hdivJ]; exact hinv.pubDiv j
        have hpkLook : log0.dlookup ⟨.H_pk, (pubKeys j).2⟩ = some (pubPkh j) := by
          rw [hinv.agree ⟨.H_pk, (pubKeys j).2⟩ (by intro _ h; cases h)]; exact hinv.pubPk j
        have hfoEq : log0.dlookup ⟨.H_FO, (m, pubPkh j)⟩ = log2.dlookup ⟨.H_FO, (m, pubPkh j)⟩ :=
          hinv.agree ⟨.H_FO, (m, pubPkh j)⟩ (by intro _ h; cases h)
        have hrew0 :
            (decapKemGame0Comp alg s unpubSeed dq >>= fun out =>
              compileKemGame0 alg s unpubSeed challenge (k out)).runRandom log0 =
            ((MultiOracleComp.query .H_FO (m, pubPkh j) fun rPrime =>
              if dq.ct = alg.pkeEncrypt rPrime (pubKeys j).2 m then
                .query .H_ct dq.ct fun cth =>
                .query .H_ss (m, cth) fun ss =>
                compileKemGame0 alg s unpubSeed challenge (k (some ss))
              else
                compileKemGame0 alg s unpubSeed challenge (k none)).runRandom log0) := by
          dsimp only [decapKemGame0Comp, Bind.bind, MultiOracleComp.bind]
          rw [xrunRandom_query_some hdivLook, hinv.pkEq j, xrunRandom_query_some hpkLook]
          congr 2; funext rPrime; split_ifs <;> rfl
        rw [hrew0]
        cases hfo : log2.dlookup ⟨.H_FO, (m, pubPkh j)⟩ with
        | some r =>
          have hmem : (m, pubPkh j, r) ∈ advFoLog := (hinv.syncFo m (pubPkh j) r).mpr hfo
          rw [xrunRandom_query_some (hfoEq.trans hfo)]
          by_cases hct : dq.ct = alg.pkeEncrypt r (pubKeys j).2 m
          · rw [ite_eq_left hct]
            cases hrec : findRecordedKemFo? alg pubKeys pubPkh dq advFoLog with
            | none =>
              exact absurd hct (findRecordedKemFo_none alg pubKeys pubPkh dq hrec hf hmem)
            | some m' =>
              obtain ⟨j', r', hf', hm', hct'⟩ :=
                findRecordedKemFo_some alg pubKeys pubPkh dq hrec
              rw [hf] at hf'; cases hf'
              have hmEq : m' = m := by
                have hdfr := hinv.noDfr m' (pubPkh j) r' hm' j rfl
                rw [← hct'] at hdfr; exact hdfr.symm
              subst hmEq
              dsimp only [simKemDecapComp]; rw [hrec]
              dsimp only [Bind.bind, MultiOracleComp.bind]
              let c := (qRO .H_FO : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec
              have hres := kem12_ct_ss_step alg s pubKeys pubPkh unpubSeed dq.ct m
                (fun ss => compileKemGame0 alg s unpubSeed challenge (k (some ss)))
                (fun ss => compileKemGame2 alg pubKeys pubPkh challenge (k (some ss)) advFoLog)
                hinv E (c := c) fun ss _ _ hinv2 hcp hcf =>
                  ih (some ss) hinv2 (hcp.symm ▸ hbPk) (hcf.symm ▸ hbFO)
              have hle : c ≤ (qRO .H_FO : ℝ≥0∞) * δ + ((qD + 1 : ℕ) : ℝ≥0∞) * εDec := by
                dsimp only [c]; push_cast; rw [add_mul, one_mul]
                exact add_le_add le_rfl (le_add_right le_rfl)
              exact ⟨hres.1.trans (add_le_add le_rfl hle), hres.2.trans (add_le_add le_rfl hle)⟩
          · rw [ite_eq_right hct]
            have hrec : findRecordedKemFo? alg pubKeys pubPkh dq advFoLog = none := by
              by_contra hne
              cases hr : findRecordedKemFo? alg pubKeys pubPkh dq advFoLog with
              | none => exact hne hr
              | some m' =>
                obtain ⟨j', r', hf', hm', hct'⟩ :=
                  findRecordedKemFo_some alg pubKeys pubPkh dq hr
                rw [hf] at hf'; cases hf'
                have hmEq : m' = m := by
                  have hdfr := hinv.noDfr m' (pubPkh j) r' hm' j rfl
                  rw [← hct'] at hdfr; exact hdfr.symm
                subst hmEq
                have hrEq : r' = r :=
                  Option.some.inj (by rw [← (hinv.syncFo m (pubPkh j) r').mp hm', hfo])
                subst hrEq; exact hct hct'
            dsimp only [simKemDecapComp]; rw [hrec]
            have hle : (qRO .H_FO : ℝ≥0∞) * δ + (qD : ℝ≥0∞) * εDec ≤
                (qRO .H_FO : ℝ≥0∞) * δ + ((qD + 1 : ℕ) : ℝ≥0∞) * εDec := by
              push_cast; rw [add_mul, one_mul]
              exact add_le_add le_rfl (le_add_right le_rfl)
            exact (ih none hinv hbPk hbFO).imp
              (fun h => h.trans (add_le_add le_rfl hle))
              (fun h => h.trans (add_le_add le_rfl hle))
        | none =>
          have hrec : findRecordedKemFo? alg pubKeys pubPkh dq advFoLog = none := by
            by_contra hne
            cases hr : findRecordedKemFo? alg pubKeys pubPkh dq advFoLog with
            | none => exact hne hr
            | some m' =>
              obtain ⟨j', r', hf', hm', hct'⟩ :=
                findRecordedKemFo_some alg pubKeys pubPkh dq hr
              rw [hf] at hf'; cases hf'
              have hmEq : m' = m := by
                have hdfr := hinv.noDfr m' (pubPkh j) r' hm' j rfl
                rw [← hct'] at hdfr; exact hdfr.symm
              subst hmEq
              have := (hinv.syncFo m (pubPkh j) r').mp hm'; rw [hfo] at this; cases this
          dsimp only [simKemDecapComp]; rw [hrec]
          let pref : MultiOracleComp (xiphosOracleSpec T) (Option T.SharedSecret) :=
            .query .H_FO (m, pubPkh j) fun rPrime =>
              if dq.ct = alg.pkeEncrypt rPrime (pubKeys j).2 m then
                .query .H_ct dq.ct fun cth =>
                .query .H_ss (m, cth) fun ss => .pure (some ss)
              else .pure none
          have hrewPref :
              (MultiOracleComp.query .H_FO (m, pubPkh j) fun rPrime =>
                if dq.ct = alg.pkeEncrypt rPrime (pubKeys j).2 m then
                  .query .H_ct dq.ct fun cth =>
                  .query .H_ss (m, cth) fun ss =>
                  compileKemGame0 alg s unpubSeed challenge (k (some ss))
                else
                  compileKemGame0 alg s unpubSeed challenge (k none)) =
              (pref >>= fun out => compileKemGame0 alg s unpubSeed challenge (k out)) := by
            dsimp only [pref, Bind.bind, MultiOracleComp.bind]
            congr 1; funext rPrime; split_ifs <;> rfl
          have hbad : (pref.runRandom log0).toOuterMeasure {y | y.1 ≠ none} ≤ εDec := by
            refine le_trans ?_ (by dsimp only [εDec]; exact le_add_self : γ ≤ εDec)
            dsimp only [pref]
            rw [runRandom_query_none (spec := xiphosOracleSpec T) (hfoEq.trans hfo),
              PMF.toOuterMeasure_bind_apply]
            refine (ENNReal.tsum_le_tsum fun rPrime => ?_).trans
              (by rw [← PMF.toOuterMeasure_apply]; exact hSpread (pubKeys j).2 m dq.ct)
            by_cases hct : dq.ct = alg.pkeEncrypt rPrime (pubKeys j).2 m
            · calc _ ≤ (uniform T.FoRand) rPrime * 1 :=
                      mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) _
                _ = ({r | alg.pkeEncrypt r (pubKeys j).2 m = dq.ct} : Set T.FoRand).indicator
                      (uniform T.FoRand) rPrime := by simp [Set.indicator, hct.symm]
            · rw [ite_eq_right hct]
              have hz : ((MultiOracleComp.pure (spec := xiphosOracleSpec T)
                  (none : Option T.SharedSecret)).runRandom
                  (⟨⟨.H_FO, (m, pubPkh j)⟩, rPrime⟩ :: log0)).toOuterMeasure
                  {y | y.1 ≠ none} = 0 := by
                have hp : (MultiOracleComp.pure (spec := xiphosOracleSpec T)
                    (none : Option T.SharedSecret)).runRandom
                    (⟨⟨.H_FO, (m, pubPkh j)⟩, rPrime⟩ :: log0) =
                    PMF.pure (none, ⟨⟨.H_FO, (m, pubPkh j)⟩, rPrime⟩ :: log0) := rfl
                rw [hp, PMF.toOuterMeasure_pure_apply]
                simp
              rw [hz, mul_zero]; exact zero_le
          rw [hrewPref]
          have hconst := runRandom_bind_diff_le pref none
            (fun out => compileKemGame0 alg s unpubSeed challenge (k out)) log0 E
          have hih := ih none hinv hbPk hbFO
          exact ⟨(hconst.1.trans (add_le_add le_rfl hbad)).trans
              ((add_le_add hih.1 le_rfl).trans_eq
                (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl)),
            (hih.2.trans (add_le_add (add_le_add (hconst.2.trans
              (add_le_add le_rfl hbad)) le_rfl) le_rfl)).trans_eq
                (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl)⟩

/-- Shared public initial log for the standalone KEM games: `pkLog` for all `M` public keys
plus `H_ct(ct*) ↦ cth*`. -/
def kemPubLog {T : XiphosTypes} {M : ℕ} (pks : Fin M → T.Pk)
    (pubPkh : Fin M → T.PkHash) (ctStar : T.Ct) (cthStar : T.CtHash) :
    (xiphosOracleSpec T).Log :=
  ⟨⟨.H_ct, ctStar⟩, cthStar⟩ :: pkLog pks pubPkh

/-- `kemPubLog` plus the real challenge bindings `H_FO(m*, pkh*) ↦ r*` and
`H_ss(m*, cth*) ↦ ss*`. -/
def kemChalLog {T : XiphosTypes} {M : ℕ} (pks : Fin M → T.Pk)
    (pubPkh : Fin M → T.PkHash) (jStar : Fin M) (ctStar : T.Ct) (cthStar : T.CtHash)
    (mStar : T.Msg) (rStar : T.FoRand) (ssStar : T.SharedSecret) :
    (xiphosOracleSpec T).Log :=
  ⟨⟨.H_FO, (mStar, pubPkh jStar)⟩, rStar⟩ ::
    ⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩ ::
      kemPubLog pks pubPkh ctStar cthStar

/-- Removing an unmatchable initial entry `(m*, pubPkh j*, r*)` from `advFoLog` leaves
`findRecordedKemFo?` unchanged on any query `q ≠ (d_{j*}, ct*)` when `pubPkh` is injective. -/
private theorem findRecordedKemFo_drop_chal {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinjPkh : Function.Injective pubPkh) (jStar : Fin M) (mStar : T.Msg) (rStar : T.FoRand)
    (q : KemDecapQuery T)
    (hq : q ≠ ⟨(pubKeys jStar).1, alg.pkeEncrypt rStar (pubKeys jStar).2 mStar⟩)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    findRecordedKemFo? alg pubKeys pubPkh q (advFoLog ++ [(mStar, pubPkh jStar, rStar)]) =
      findRecordedKemFo? alg pubKeys pubPkh q advFoLog := by
  induction advFoLog with
  | nil =>
    dsimp only [List.nil_append, findRecordedKemFo?]
    cases hf : findPublishedDiv? pubKeys q.div (List.finRange M) with
    | none => rfl
    | some j =>
      dsimp only
      rw [ite_eq_right]; rintro ⟨hpkh, hct⟩
      have hj : j.1 = jStar := hinjPkh hpkh
      have hdiv : (pubKeys jStar).1 = q.div := hj ▸ j.2
      rw [hj] at hct
      exact hq (by cases q; dsimp only at hdiv hct; subst hdiv hct; rfl)
  | cons e rest ih =>
    obtain ⟨m', pkh', r'⟩ := e
    dsimp only [List.cons_append, findRecordedKemFo?]
    cases findPublishedDiv? pubKeys q.div (List.finRange M) with
    | none => rfl
    | some j =>
      dsimp only
      by_cases hc : pubPkh j.1 = pkh' ∧ q.ct = alg.pkeEncrypt r' (pubKeys j.1).2 m'
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc]; exact ih

/-- Replacing `advFoLog ++ [(m*, pubPkh j*, r*)]` by `advFoLog` leaves `compileKemGame2`
unchanged on every execution path because the challenge pair `(d_{j*}, ct*)` is excluded. -/
private theorem compileKemGame2_drop_chal {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinjPkh : Function.Injective pubPkh) (jStar : Fin M) (mStar : T.Msg) (rStar : T.FoRand)
    (A : KemCcaAdversary T α) (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    let ch : KemDecapQuery T := ⟨(pubKeys jStar).1, alg.pkeEncrypt rStar (pubKeys jStar).2 mStar⟩
    compileKemGame2 alg pubKeys pubPkh ch A (advFoLog ++ [(mStar, pubPkh jStar, rStar)]) =
      compileKemGame2 alg pubKeys pubPkh ch A advFoLog := by
  intro ch
  induction A generalizing advFoLog with
  | pure _ => rfl
  | roQuery i t k ih =>
    cases i with
    | H_FO =>
      dsimp only [compileKemGame2]
      congr 1; funext r; exact ih r ((t.1, t.2, r) :: advFoLog)
    | _ =>
      dsimp only [compileKemGame2]
      congr 1; funext r; exact ih r advFoLog
  | decQuery dq k ih =>
    dsimp only [compileKemGame2]
    split_ifs with hch
    · exact ih none advFoLog
    · dsimp only [simKemDecapComp]
      rw [findRecordedKemFo_drop_chal alg pubKeys pubPkh hinjPkh jStar mStar rStar dq hch advFoLog]
      cases findRecordedKemFo? alg pubKeys pubPkh dq advFoLog with
      | none => exact ih none advFoLog
      | some _ =>
        dsimp only [Bind.bind, MultiOracleComp.bind]
        exact congrArg _ (funext fun _ => congrArg _ (funext fun ss => ih (some ss) advFoLog))

/-- Extract the `T.Msg` values queried to `H_FO` or `H_ss` inside a query list. -/
def kemExtractMessages {T : XiphosTypes} (keys : List (xiphosOracleSpec T).Query) :
    List T.Msg :=
  game23ExtractMessages keys

/-- `kemExtractMessages` has length at most `log.count .H_FO + log.count .H_ss`. -/
private theorem kemExtractMessages_len_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    (kemExtractMessages log.keys).length ≤ log.count .H_FO + log.count .H_ss :=
  game23ExtractMessages_length_le log

/-- `M`-key list-OW-CPA adversary extracted from a `KemRorAdversary` for the standalone KEM
decoupling hop (zero factor-of-`M` loss via `MLWR.mKey_listOwCpa_prob_le`). -/
noncomputable def kemRorOwCpaAdversary {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) :
    MKeyListOwCpaAdversary T.Seed Sample CtU CtTag T.Msg M where
  challengeIdx := kcfg.challengeIdx
  guess inst ctRaw :=
    let ctStar := kcfg.encodeCt ctRaw
    (uniform (Fin M → T.PkHash)).bind fun pubPkh =>
      (uniform T.CtHash).bind fun cthStar =>
        (uniform T.SharedSecret).bind fun key =>
          let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
          let pubKeys : Fin M → T.Div × T.Pk := fun j => (kcfg.diversifiers j, pks j)
          let view := kcfg.toView inst ctStar key
          let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
          ((compileKemGame2 kcfg.alg pubKeys pubPkh ch (A.run view) []).runRandom
            (kemPubLog pks pubPkh ctStar cthStar)).map fun y => kemExtractMessages y.2.keys
  maxGuesses := A.qRO .H_FO + A.qRO .H_ss + A.qD
  guess_len_le := by
    intro inst ctRaw L hL
    obtain ⟨pubPkh, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨cthStar, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨key, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨⟨_, log'⟩, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
    have hqb := compileKemGame2_queryBound kcfg.alg
      (fun j => (kcfg.diversifiers j, kcfg.encodePk (inst.1 j) (inst.2 j))) pubPkh
      ⟨kcfg.diversifiers kcfg.challengeIdx, kcfg.encodeCt ctRaw⟩
      (A.queryBound (kcfg.toView inst (kcfg.encodeCt ctRaw) key)) []
    have hFO := runRandom_log_count_le hqb hsupp .H_FO
    have hSS := runRandom_log_count_le hqb hsupp .H_ss
    have h0FO : (kemPubLog (fun j => kcfg.encodePk (inst.1 j) (inst.2 j)) pubPkh
        (kcfg.encodeCt ctRaw) cthStar).count .H_FO = 0 := by
      simp [kemPubLog, OracleSpec.Log.count, pkLog, List.countP_map]
    have h0SS : (kemPubLog (fun j => kcfg.encodePk (inst.1 j) (inst.2 j)) pubPkh
        (kcfg.encodeCt ctRaw) cthStar).count .H_ss = 0 := by
      simp [kemPubLog, OracleSpec.Log.count, pkLog, List.countP_map]
    rw [h0FO, zero_add] at hFO; rw [h0SS, zero_add] at hSS
    simp only [kemGame2Budget] at hFO hSS
    exact (kemExtractMessages_len_le log').trans (by omega)

/-- XOF `genSecret` distinguisher for the standalone KEM decoupling hop: separates
`(uniform T.FoRand).map kcfg.genSecret` from `kcfg.pke.encSecretDist`. -/
noncomputable def kemRorGenSecretDist {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) : EncSecret → PMF Bool :=
  fun s' =>
    (mlwrRealDist kcfg.seededPke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        let ctRaw := kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx)
          s' mStar
        ((kemRorOwCpaAdversary kcfg A).guess inst ctRaw).map fun L => decide (mStar ∈ L)

/-- Intermediate secret-free standalone KEM Game 2 distribution with `H_FO(m*, pkh*)` and
`H_ss(m*, cth*)` bound (`useBound = true`) or unbound (`useBound = false`), and `challengeKey`
equal to `ssStar` (`useReal = true`) or independent uniform `kRand` (`useReal = false`). -/
private noncomputable def kemRorGame2Dist {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) (useReal useBound : Bool) : PMF Bool :=
  kcfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
          (uniform (Fin M → T.PkHash)).bind fun pubPkh =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.SharedSecret).bind fun ssStar =>
                (uniform T.SharedSecret).bind fun kRand =>
                  let inst : MLWRInstance T.Seed Sample M :=
                    (rho, fun j => kcfg.seededPke.keyCfg.roundProd (rho j) s)
                  let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
                  let pubKeys : Fin M → T.Div × T.Pk := fun j => (kcfg.diversifiers j, pks j)
                  let ctStar := kcfg.alg.pkeEncrypt rStar
                    (kcfg.alg.derivePk s (rho kcfg.challengeIdx)) mStar
                  let key := if useReal then ssStar else kRand
                  let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                  let log := if useBound then
                      kemChalLog pks pubPkh kcfg.challengeIdx ctStar cthStar mStar rStar ssStar
                    else kemPubLog pks pubPkh ctStar cthStar
                  ((compileKemGame2 kcfg.alg pubKeys pubPkh ch (A.run (kcfg.toView inst ctStar key))
                    []).runRandom log).map Prod.fst

/-- Average over uniform `u : T.Seed` of the probability that a log-producing PMF `μ` with
`H_div`-count bounded by `q` contains any `H_div(u, _)` query is at most `q / |T.Seed|`. -/
private theorem unpubDivHit_avg_le {T : XiphosTypes} {α : Type}
    (μ : PMF (α × (xiphosOracleSpec T).Log)) (q : ℕ)
    (hcnt : ∀ y ∈ μ.support, y.2.count .H_div ≤ q) :
    ∑' u, (uniform T.Seed) u * μ.toOuterMeasure {y | HasUnpubDivHit u y.2} ≤
      (q : ℝ≥0∞) / Fintype.card T.Seed := by
  let := Classical.propDecidable
  calc ∑' u, (uniform T.Seed) u * μ.toOuterMeasure {y | HasUnpubDivHit u y.2}
      = ∑' y, μ y * (uniform T.Seed).toOuterMeasure {u | HasUnpubDivHit u y.2} := by
        simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun y => tsum_congr fun u => ?_
        by_cases h : HasUnpubDivHit u y.2 <;> simp [Set.indicator, h, mul_comm]
    _ ≤ ∑' y, μ y * ((q : ℝ≥0∞) / Fintype.card T.Seed) :=
        ENNReal.tsum_le_tsum fun y => by
          by_cases hy : y ∈ μ.support
          · refine mul_le_mul_right ?_ _
            rw [uniform_apply_set]; gcongr
            exact_mod_cast (by
              have h1 := @ncard_log_proj_le _ (xiphosOracleSpec T) instDecidableEqXiphosOracleId
                _ y.2 .H_div Prod.fst
              have heq : {u : T.Seed | HasUnpubDivHit u y.2} =
                  {b : T.Seed | ∃ t : (xiphosOracleSpec T).domain .H_div,
                    ⟨.H_div, t⟩ ∈ y.2.keys ∧ t.1 = b} := by
                ext u; exact ⟨fun ⟨d, hd⟩ => ⟨(u, d), hd, rfl⟩,
                  fun ⟨⟨u', d⟩, hd, hu⟩ => ⟨d, hu ▸ hd⟩⟩
              rw [heq]; exact h1.trans (hcnt y hy) : {u | HasUnpubDivHit u y.2}.ncard ≤ q)
          · simp [show μ y = 0 by simpa [PMF.mem_support_iff] using hy]
    _ = _ := pmf_tsum_mul_const _ _

/-- Standalone KEM Game 0 → Game 2 reduction (for both `useReal = true` and `useReal = false`). -/
private theorem kemRor_game0_to_game2_prob_le {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ : ℝ≥0∞}
    (hDFR : ∑' s, kcfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr kcfg.alg s
          (fun j => (kcfg.diversifiers j, kcfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ pk m' ct,
      (uniform T.FoRand).toOuterMeasure {r | kcfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : KemRorAdversary T M) (useReal : Bool) :
    pmfDist (if useReal then kemRorRealDist kcfg A else kemRorRandDist kcfg A)
      (kemRorGame2Dist kcfg A useReal true) ≤
      (1 + A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ) +
      ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash := by
  let alg := kcfg.alg
  let tail : ℝ≥0∞ :=
    (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
    (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ)
  -- Express real and random Game 0 distributions uniformly over `(s, unpubSeed, mStar, kRand)`.
  have hG0 :
      (if useReal then kemRorRealDist kcfg A else kemRorRandDist kcfg A) =
      kcfg.pke.keyCfg.secretDist.bind fun s =>
        (uniform T.Seed).bind fun unpubSeed =>
          (uniform T.Msg).bind fun mStar =>
            (uniform T.SharedSecret).bind fun kRand =>
              ((kemRorGame0Comp kcfg s unpubSeed mStar kRand useReal A).runRandom []).map
                Prod.fst := by
    cases useReal <;> rfl
  rw [hG0]
  -- Pull `(s, rho, mStar, rStar, pubPkh, cthStar, ssStar, kRand)` into matching shape.
  have hRew (s : T.SecretVec) (unpubSeed : T.Seed) (mStar : T.Msg) (kRand : T.SharedSecret) :
      ((kemRorGame0Comp kcfg s unpubSeed mStar kRand useReal A).runRandom []).map Prod.fst =
      (uniform (Fin M → T.Seed)).bind fun rho =>
        let inst : MLWRInstance T.Seed Sample M :=
          (rho, fun j => kcfg.seededPke.keyCfg.roundProd (rho j) s)
        let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
        let logD := initLog01 kcfg.diversifiers rho unpubSeed unpubSeed
        (((queryPubPkhFin M pks >>= fun _ =>
          .query .H_pk (alg.derivePk s (rho kcfg.challengeIdx)) fun pkhStar =>
          .query .H_FO (mStar, pkhStar) fun rStar =>
          let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
          .query .H_ct ctStar fun cthStar =>
          .query .H_ss (mStar, cthStar) fun ssStar =>
          let key := if useReal then ssStar else kRand
          compileKemGame0 alg s unpubSeed ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
            (A.run (kcfg.toView inst ctStar key))).runRandom logD).map Prod.fst) := by
    dsimp only [kemRorGame0Comp]
    rw [queryDivSeedsFin_bind_eq unpubSeed unpubSeed M kcfg.diversifiers
      kcfg.diversifiers_injective [] (fun _ => rfl)]
    refine congrArg _ (funext fun rho => ?_)
    rw [List.append_nil, ← runRandom_bind_const_fst_eq (queryPubPkhFin M _)]
    have hct : ∀ rStar,
        kcfg.encodeCt (kcfg.seededPke.encrypt (rho kcfg.challengeIdx)
          (kcfg.seededPke.keyCfg.roundProd (rho kcfg.challengeIdx) s)
          (kcfg.genSecret rStar) mStar) =
        alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar :=
      fun rStar => kcfg.encodeCt_encrypt s (rho kcfg.challengeIdx) rStar mStar
    simp_rw [hct]; rfl
  simp_rw [hRew]
  -- Bound pointwise for fixed `(s, rho)` outside `¬ Injective rho` and `¬ Injective pubPkh`.
  have hpt (s : T.SecretVec) (rho : Fin M → T.Seed) (hrho : Function.Injective rho)
      (mStar : T.Msg) (rStar : T.FoRand) (pubPkh : Fin M → T.PkHash)
      (hpubPkh : Function.Injective pubPkh) (cthStar : T.CtHash)
      (ssStar : T.SharedSecret) (kRand : T.SharedSecret)
      (hdfrStar : alg.pkeDecrypt s
        (alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar) = mStar) :
      let inst : MLWRInstance T.Seed Sample M :=
        (rho, fun j => kcfg.seededPke.keyCfg.roundProd (rho j) s)
      let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
      let pubKeys : Fin M → T.Div × T.Pk := fun j => (kcfg.diversifiers j, pks j)
      let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
      let key := if useReal then ssStar else kRand
      let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
      let log2 := kemChalLog pks pubPkh kcfg.challengeIdx ctStar cthStar mStar rStar ssStar
      pmfDist
        ((uniform T.Seed).bind fun unpubSeed =>
          ((compileKemGame0 alg s unpubSeed ch (A.run (kcfg.toView inst ctStar key))).runRandom
            (log2 ++ initLog01 kcfg.diversifiers rho unpubSeed unpubSeed)).map Prod.fst)
        (((compileKemGame2 alg pubKeys pubPkh ch (A.run (kcfg.toView inst ctStar key)) []).runRandom
          log2).map Prod.fst) ≤
        (A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys + tail := by
    intro inst pks pubKeys ctStar key ch log2
    have hpkS : ∀ j : Fin M, pks j = alg.derivePk s (rho j) :=
      fun j => kcfg.encodePk_roundProd s (rho j)
    have hinjPk : Function.Injective pks := fun j₁ j₂ h => by
      rw [hpkS j₁, hpkS j₂] at h; exact hrho (alg.derivePk_injective s h)
    let P2 := (compileKemGame2 alg pubKeys pubPkh ch (A.run (kcfg.toView inst ctStar key))
      []).runRandom log2
    have hDrop := compileKemGame2_drop_chal alg pubKeys pubPkh hpubPkh kcfg.challengeIdx mStar rStar
      (A.run (kcfg.toView inst ctStar key)) []
    dsimp only [List.nil_append] at hDrop
    have hchEq : (⟨(pubKeys kcfg.challengeIdx).1,
        alg.pkeEncrypt rStar (pubKeys kcfg.challengeIdx).2 mStar⟩ : KemDecapQuery T) = ch := by
      simp [ch, pubKeys, hpkS, ctStar, alg]
    rw [hchEq] at hDrop
    have hdivAvg : ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasUnpubDivHit u y.2} ≤
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed :=
      unpubDivHit_avg_le P2 (A.qRO .H_div) fun y hy => by
        have hle := runRandom_log_count_le
          (compileKemGame2_queryBound alg pubKeys pubPkh ch (A.queryBound _) []) hy .H_div
        have h0 : log2.count .H_div = 0 := by
          simp [log2, kemChalLog, kemPubLog, OracleSpec.Log.count, pkLog, List.countP_map]
        rw [h0, zero_add] at hle
        simpa [kemGame2Budget] using hle
    have hstep (u : T.Seed) :
        ((compileKemGame0 alg s u ch (A.run (kcfg.toView inst ctStar key))).runRandom
          (log2 ++ initLog01 kcfg.diversifiers rho u u)).toOuterMeasure {y | y.1 = true} ≤
        P2.toOuterMeasure {y | y.1 = true} + P2.toOuterMeasure {y | HasUnpubDivHit u y.2} +
          ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys +
            (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
              ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ)) ∧
        P2.toOuterMeasure {y | y.1 = true} ≤
        ((compileKemGame0 alg s u ch (A.run (kcfg.toView inst ctStar key))).runRandom
          (log2 ++ initLog01 kcfg.diversifiers rho u u)).toOuterMeasure {y | y.1 = true} +
          P2.toOuterMeasure {y | HasUnpubDivHit u y.2} +
          ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys +
            (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
              ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ)) := by
      have hinv0 : Kem12Inv alg s pubKeys pubPkh u [(mStar, pubPkh kcfg.challengeIdx, rStar)]
          (log2 ++ initLog01 kcfg.diversifiers rho u u) log2 :=
        { agree := fun x hx => by
            rw [dlookup_append_eq' (l₁ := log2)]
            cases h2 : log2.dlookup x with
            | some _ => rfl
            | none => exact initLog01_dlookup_none _ _ _ _ x hx
          pubDiv := fun j => by
            rw [dlookup_append_eq' (l₁ := log2)]
            have hnone2 : log2.dlookup ⟨.H_div, (u, kcfg.diversifiers j)⟩ = none := by
              simp only [log2, kemChalLog, kemPubLog]
              rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h),
                xdlookup_cons_ne (by intro h; cases h)]
              exact pkLog_dlookup_none' pks pubPkh _ fun _ h => by cases h
            rw [hnone2, initLog01_dlookup_self _ _ _ _ kcfg.diversifiers_injective j]
            simp [pubKeys, hpkS, alg.pkSeed_derivePk]
          pkEq := fun j => by simp [pubKeys, hpkS, alg.pkSeed_derivePk]
          pubPk := fun j => by
            simp only [log2, kemChalLog, kemPubLog]
            rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h),
              xdlookup_cons_ne (by intro h; cases h)]
            exact pkLog_dlookup_self' pks pubPkh hinjPk j
          noDiv := fun d => by
            simp only [log2, kemChalLog, kemPubLog]
            rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h),
              xdlookup_cons_ne (by intro h; cases h)]
            exact pkLog_dlookup_none' pks pubPkh _ fun _ h => by cases h
          syncFo := fun m pkh r => by
            simp only [List.mem_singleton, Prod.mk.injEq, log2, kemChalLog, kemPubLog]
            by_cases hxe : (⟨.H_FO, (m, pkh)⟩ : (xiphosOracleSpec T).Query) =
                ⟨.H_FO, (mStar, pubPkh kcfg.challengeIdx)⟩
            · have ⟨hm, hp⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hxe).2)
              subst hm hp; simp [List.dlookup_cons_eq, eq_comm]
            · rw [xdlookup_cons_ne hxe, xdlookup_cons_ne (by intro h; cases h),
                xdlookup_cons_ne (by intro h; cases h),
                pkLog_dlookup_none' pks pubPkh _ fun _ h => by cases h]
              simp only [reduceCtorEq, iff_false]
              rintro ⟨rfl, rfl, -⟩; exact hxe rfl
          noDfr := fun m pkh r hm j hj => by
            simp only [List.mem_singleton, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl, rfl⟩ := hm
            have hjEq : j = kcfg.challengeIdx := hpubPkh hj
            subst hjEq; simpa [pubKeys, hpkS] using hdfrStar }
      have hres := kem12_fixed_seed_aux alg s pubKeys pubPkh kcfg.diversifiers_injective hpubPkh
        u ch hSpread (bPk := M + A.qRO .H_pk) (bFO := 1 + A.qRO .H_FO)
        (A.queryBound (kcfg.toView inst ctStar key)) hinv0
        (by
          simp only [OracleSpec.Log.count, List.countP_append]
          have h1 : log2.count .H_pk = M := by
            simp only [log2, kemChalLog, kemPubLog, OracleSpec.Log.count, List.countP_cons,
              reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            have := pkLog_count' pks pubPkh .H_pk
            simpa [OracleSpec.Log.count] using this
          have h2 : (initLog01 kcfg.diversifiers rho u u).count .H_pk = 0 :=
            initLog01_count_ne_div _ _ _ _ (by decide)
          simp only [OracleSpec.Log.count] at h1 h2; omega)
        (by
          simp only [OracleSpec.Log.count, List.countP_append]
          have h1 : log2.count .H_FO = 1 := by
            simp [log2, kemChalLog, kemPubLog, OracleSpec.Log.count, pkLog, List.countP_map]
          have h2 : (initLog01 kcfg.diversifiers rho u u).count .H_FO = 0 :=
            initLog01_count_ne_div _ _ _ _ (by decide)
          simp only [OracleSpec.Log.count] at h1 h2; omega)
        ({true} : Set Bool)
      rw [hDrop] at hres
      exact hres
    have hdir1 :
        ((uniform T.Seed).bind fun u =>
          ((compileKemGame0 alg s u ch (A.run (kcfg.toView inst ctStar key))).runRandom
            (log2 ++ initLog01 kcfg.diversifiers rho u u)).map Prod.fst) true ≤
        P2.toOuterMeasure {y | y.1 = true} +
          ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys + tail) := by
      rw [PMF.bind_apply]
      calc ∑' u, (uniform T.Seed) u *
              (((compileKemGame0 alg s u ch (A.run (kcfg.toView inst ctStar key))).runRandom
                (log2 ++ initLog01 kcfg.diversifiers rho u u)).map Prod.fst) true
          ≤ ∑' u, (uniform T.Seed) u *
              (P2.toOuterMeasure {y | y.1 = true} + P2.toOuterMeasure {y | HasUnpubDivHit u y.2} +
                ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys +
                  (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                    ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ))) :=
            ENNReal.tsum_le_tsum fun u => mul_le_mul_right
              (by simpa [pmf_toOuterMeasure_eq_map_true] using (hstep u).1) _
        _ = P2.toOuterMeasure {y | y.1 = true} +
              (∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasUnpubDivHit u y.2}) +
              ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys +
                (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                  ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ)) := by
            simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
        _ ≤ _ := (add_le_add (add_le_add le_rfl hdivAvg) le_rfl).trans_eq
            (by dsimp only [tail]; ac_rfl)
    have hdir2 :
        P2.toOuterMeasure {y | y.1 = true} ≤
        ((uniform T.Seed).bind fun u =>
          ((compileKemGame0 alg s u ch (A.run (kcfg.toView inst ctStar key))).runRandom
            (log2 ++ initLog01 kcfg.diversifiers rho u u)).map Prod.fst) true +
          ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys + tail) := by
      calc P2.toOuterMeasure {y | y.1 = true}
          = ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | y.1 = true} :=
            (pmf_tsum_mul_const _ _).symm
        _ ≤ ∑' u, (uniform T.Seed) u *
              ((((compileKemGame0 alg s u ch (A.run (kcfg.toView inst ctStar key))).runRandom
                (log2 ++ initLog01 kcfg.diversifiers rho u u)).map Prod.fst) true +
               P2.toOuterMeasure {y | HasUnpubDivHit u y.2} +
               ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys +
                 (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                   ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ))) :=
            ENNReal.tsum_le_tsum fun u => mul_le_mul_right
              (by simpa [pmf_toOuterMeasure_eq_map_true] using (hstep u).2) _
        _ = ((((uniform T.Seed).bind fun u =>
                ((compileKemGame0 alg s u ch (A.run (kcfg.toView inst ctStar key))).runRandom
                  (log2 ++ initLog01 kcfg.diversifiers rho u u)).map Prod.fst) true) +
              (∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasUnpubDivHit u y.2}) +
              ((A.qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys +
                (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                  ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ))) := by
            rw [PMF.bind_apply]; simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
        _ ≤ _ := (add_le_add (add_le_add le_rfl hdivAvg) le_rfl).trans_eq (by
            dsimp only [tail]; ac_rfl)
    have hmap2 : (P2.map Prod.fst) true = P2.toOuterMeasure {y | y.1 = true} :=
      (pmf_toOuterMeasure_eq_map_true P2 Prod.fst).symm
    exact max_le
      (tsub_le_iff_left.mpr (by rw [hmap2]; exact hdir1))
      (tsub_le_iff_left.mpr (by rw [hmap2]; exact hdir2))
  -- Integrate `hpt` over `(s, rho, mStar, rStar, pubPkh, cthStar, ssStar, kRand)` using `hDFR`.
  have hBadDfr :
      (∑' s, kcfg.pke.keyCfg.secretDist s *
        ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
          ((1 + A.qRO .H_FO : ℝ≥0∞) *
            pkeMaxKeyDfr alg s (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j))))) ≤
      (1 + A.qRO .H_FO : ℝ≥0∞) * δ_DFR := by
    calc _ = (1 + A.qRO .H_FO : ℝ≥0∞) *
            ∑' s, kcfg.pke.keyCfg.secretDist s *
              ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
                pkeMaxKeyDfr alg s (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j))) := by
          simp_rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun s => tsum_congr fun rho => by ac_rfl
      _ ≤ _ := mul_le_mul_right hDFR _
  refine (pmfDist_bind_le' kcfg.pke.keyCfg.secretDist _ _
    (fun s => ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
      ((1 + A.qRO .H_FO : ℝ≥0∞) *
        pkeMaxKeyDfr alg s (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j)))) +
      tail + ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash) ?_).trans ?_
  · intro s _
    have hswap : ∀ {α β γ δ ε : Type} (p1 : PMF α) (p2 : PMF β) (p3 : PMF γ) (p4 : PMF δ)
        (f : α → β → γ → δ → PMF ε),
        (p1.bind fun a => p2.bind fun b => p3.bind fun c => p4.bind fun d => f a b c d) =
        (p4.bind fun d => p1.bind fun a => p2.bind fun b => p3.bind fun c => f a b c d) := by
      intro α β γ δ ε p1 p2 p3 p4 f
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [PMF.bind_comm]
      conv_lhs =>
        arg 2; ext a; rw [PMF.bind_comm]
      exact PMF.bind_comm _ _ _
    rw [hswap]
    refine (pmfDist_bind_split_sum_le (uniform (Fin M → T.Seed)) _ _
      {rho | ¬ Function.Injective rho}
      (fun rho => (1 + A.qRO .H_FO : ℝ≥0∞) *
          pkeMaxKeyDfr alg s (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j))) +
        tail + ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash) ?_).trans ?_
    · intro rho _ hrho
      have hinjRho : Function.Injective rho := not_not.mp hrho
      let inst : MLWRInstance T.Seed Sample M :=
        (rho, fun j => kcfg.seededPke.keyCfg.roundProd (rho j) s)
      let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
      have hpkS : ∀ j, pks j = alg.derivePk s (rho j) :=
        fun j => kcfg.encodePk_roundProd s (rho j)
      have hinjPk : Function.Injective pks := fun j₁ j₂ h => by
        rw [hpkS j₁, hpkS j₂] at h; exact hinjRho (alg.derivePk_injective s h)
      have hunroll (u : T.Seed) (mStar : T.Msg) (kRand : T.SharedSecret) :=
        queryPubPkhFin_runRandom_bind_eq M pks hinjPk
          (initLog01 kcfg.diversifiers rho u u)
          (fun _ => initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h)
          (fun pubPkh =>
            .query .H_pk (alg.derivePk s (rho kcfg.challengeIdx)) fun pkhStar =>
            .query .H_FO (mStar, pkhStar) fun rStar =>
            let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
            .query .H_ct ctStar fun cthStar =>
            .query .H_ss (mStar, cthStar) fun ssStar =>
            let key := if useReal then ssStar else kRand
            compileKemGame0 alg s u ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
              (A.run (kcfg.toView inst ctStar key)))
      rw [show ((uniform T.Seed).bind fun u => (uniform T.Msg).bind fun mStar =>
            (uniform T.SharedSecret).bind fun kRand =>
              (((queryPubPkhFin M pks >>= fun _ =>
                .query .H_pk (alg.derivePk s (rho kcfg.challengeIdx)) fun pkhStar =>
                .query .H_FO (mStar, pkhStar) fun rStar =>
                let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
                .query .H_ct ctStar fun cthStar =>
                .query .H_ss (mStar, cthStar) fun ssStar =>
                let key := if useReal then ssStar else kRand
                compileKemGame0 alg s u ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                  (A.run (kcfg.toView inst ctStar key))).runRandom
                (initLog01 kcfg.diversifiers rho u u)).map Prod.fst)) =
          (uniform T.Seed).bind fun u => (uniform T.Msg).bind fun mStar =>
            (uniform T.SharedSecret).bind fun kRand =>
              (uniform (Fin M → T.PkHash)).bind fun pubPkh =>
                (((MultiOracleComp.query .H_pk (alg.derivePk s (rho kcfg.challengeIdx))
                    fun pkhStar =>
                  .query .H_FO (mStar, pkhStar) fun rStar =>
                  let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
                  .query .H_ct ctStar fun cthStar =>
                  .query .H_ss (mStar, cthStar) fun ssStar =>
                  let key := if useReal then ssStar else kRand
                  compileKemGame0 alg s u ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                    (A.run (kcfg.toView inst ctStar key))).runRandom
                  (pkLog pks pubPkh ++ initLog01 kcfg.diversifiers rho u u)).map Prod.fst) from
        congrArg _ (funext fun u => congrArg _ (funext fun mStar =>
          congrArg _ (funext fun kRand => hunroll u mStar kRand)))]
      have hG0step (u : T.Seed) (mStar : T.Msg) (kRand : T.SharedSecret)
          (pubPkh : Fin M → T.PkHash) :
          let logP := pkLog pks pubPkh ++ initLog01 kcfg.diversifiers rho u u
          (((MultiOracleComp.query .H_pk (alg.derivePk s (rho kcfg.challengeIdx)) fun pkhStar =>
            .query .H_FO (mStar, pkhStar) fun rStar =>
            let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
            .query .H_ct ctStar fun cthStar =>
            .query .H_ss (mStar, cthStar) fun ssStar =>
            let key := if useReal then ssStar else kRand
            compileKemGame0 alg s u ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
              (A.run (kcfg.toView inst ctStar key))).runRandom logP).map Prod.fst) =
          (uniform T.FoRand).bind fun rStar =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.SharedSecret).bind fun ssStar =>
                let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
                let key := if useReal then ssStar else kRand
                ((compileKemGame0 alg s u ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                  (A.run (kcfg.toView inst ctStar key))).runRandom
                  (kemChalLog pks pubPkh kcfg.challengeIdx ctStar cthStar mStar rStar ssStar ++
                    initLog01 kcfg.diversifiers rho u u)).map Prod.fst := by
        intro logP
        have hpkLook : logP.dlookup ⟨.H_pk, alg.derivePk s (rho kcfg.challengeIdx)⟩ =
            some (pubPkh kcfg.challengeIdx) := by
          rw [dlookup_append_eq' (l₁ := pkLog pks pubPkh), ← hpkS kcfg.challengeIdx,
            pkLog_dlookup_self' pks pubPkh hinjPk]
        rw [xrunRandom_query_some hpkLook]
        have hfoNone : logP.dlookup ⟨.H_FO, (mStar, pubPkh kcfg.challengeIdx)⟩ = none := by
          rw [dlookup_append_eq' (l₁ := pkLog pks pubPkh),
            pkLog_dlookup_none' pks pubPkh _ fun _ h => by cases h]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [xrunRandom_query_none hfoNone, PMF.map_bind]
        refine congrArg _ (funext fun rStar => ?_)
        let ctStar := alg.pkeEncrypt rStar (alg.derivePk s (rho kcfg.challengeIdx)) mStar
        have hctNone : (⟨⟨.H_FO, (mStar, pubPkh kcfg.challengeIdx)⟩, rStar⟩ :: logP).dlookup
            ⟨.H_ct, ctStar⟩ = none := by
          rw [xdlookup_cons_ne (by intro h; cases h),
            dlookup_append_eq' (l₁ := pkLog pks pubPkh),
            pkLog_dlookup_none' pks pubPkh _ fun _ h => by cases h]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [xrunRandom_query_none hctNone, PMF.map_bind]
        refine congrArg _ (funext fun cthStar => ?_)
        have hssNone : (⟨⟨.H_ct, ctStar⟩, cthStar⟩ ::
            ⟨⟨.H_FO, (mStar, pubPkh kcfg.challengeIdx)⟩, rStar⟩ :: logP).dlookup
            ⟨.H_ss, (mStar, cthStar)⟩ = none := by
          rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h),
            dlookup_append_eq' (l₁ := pkLog pks pubPkh),
            pkLog_dlookup_none' pks pubPkh _ fun _ h => by cases h]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [xrunRandom_query_none hssNone, PMF.map_bind]
        refine congrArg _ (funext fun ssStar => runRandom_fst_congr _ fun x => ?_)
        simp only [kemChalLog, kemPubLog, logP, List.cons_append, List.dlookup]
        by_cases h1 : x = ⟨.H_FO, (mStar, pubPkh kcfg.challengeIdx)⟩
        · subst h1; simp
        · by_cases h2 : x = ⟨.H_ss, (mStar, cthStar)⟩
          · subst h2; simp
          · by_cases h3 : x = ⟨.H_ct, ctStar⟩
            · subst h3; simp [ctStar]
            · simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, ctStar]
      simp_rw [hG0step]
      have hcomm0 : ∀ {α1 α2 α3 α4 α5 α6 α7 β : Type}
          (p1 : PMF α1) (p2 : PMF α2) (p3 : PMF α3) (p4 : PMF α4)
          (p5 : PMF α5) (p6 : PMF α6) (p7 : PMF α7)
          (f : α1 → α2 → α3 → α4 → α5 → α6 → α7 → PMF β),
          (p1.bind fun u => p2.bind fun m => p3.bind fun k => p4.bind fun pubPkh =>
            p5.bind fun r => p6.bind fun cth => p7.bind fun ss =>
              f u m k pubPkh r cth ss) =
          (p2.bind fun m => p5.bind fun r => p4.bind fun pubPkh => p6.bind fun cth =>
            p7.bind fun ss => p3.bind fun k => p1.bind fun u =>
              f u m k pubPkh r cth ss) := by
        intro α1 α2 α3 α4 α5 α6 α7 β p1 p2 p3 p4 p5 p6 p7 f
        trans (p2.bind fun m => p3.bind fun k => p4.bind fun pubPkh => p5.bind fun r =>
          p6.bind fun cth => p7.bind fun ss => p1.bind fun u => f u m k pubPkh r cth ss)
        · rw [PMF.bind_comm]; refine congrArg _ (funext fun m => ?_)
          rw [PMF.bind_comm]; refine congrArg _ (funext fun k => ?_)
          rw [PMF.bind_comm]; refine congrArg _ (funext fun pubPkh => ?_)
          rw [PMF.bind_comm]; refine congrArg _ (funext fun r => ?_)
          rw [PMF.bind_comm]; refine congrArg _ (funext fun cth => ?_)
          exact PMF.bind_comm _ _ _
        refine congrArg _ (funext fun m => ?_)
        trans (p4.bind fun pubPkh => p5.bind fun r => p6.bind fun cth => p7.bind fun ss =>
          p3.bind fun k => p1.bind fun u => f u m k pubPkh r cth ss)
        · rw [PMF.bind_comm]; refine congrArg _ (funext fun pubPkh => ?_)
          rw [PMF.bind_comm]; refine congrArg _ (funext fun r => ?_)
          rw [PMF.bind_comm]; refine congrArg _ (funext fun cth => ?_)
          exact PMF.bind_comm _ _ _
        rw [PMF.bind_comm]
      rw [hcomm0]
      refine pmfDist_bind_const_le' _ _ _ fun mStar => ?_
      refine (pmfDist_bind_split_sum_le (uniform T.FoRand) _ _
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho kcfg.challengeIdx)) mStar) ≠
          mStar}
        (fun _ => (A.qRO .H_FO : ℝ≥0∞) *
            pkeMaxKeyDfr alg s (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j))) +
          tail + ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash) ?_).trans ?_
      · intro rStar _ hrStar
        refine (pmfDist_bind_split_sum_le (uniform (Fin M → T.PkHash)) _ _
          {pubPkh | ¬ Function.Injective pubPkh}
          (fun _ => (A.qRO .H_FO : ℝ≥0∞) *
            pkeMaxKeyDfr alg s (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j))) +
            tail) ?_).trans ?_
        · intro pubPkh _ hpubPkh
          refine pmfDist_bind_const_le' _ _ _ fun cthStar =>
            pmfDist_bind_const_le' _ _ _ fun ssStar =>
              pmfDist_bind_const_le' _ _ _ fun kRand => ?_
          simp only [↓reduceIte]
          have hp := hpt s rho hinjRho mStar rStar pubPkh (not_not.mp hpubPkh) cthStar ssStar kRand
            (not_not.mp hrStar)
          dsimp only at hp
          exact hp.trans_eq (by
            congr 1; congr 1; congr 1; funext j; exact congrArg _ (hpkS j))
        · rw [pmf_tsum_mul_const]
          exact (add_le_add (uniform_not_injective_le (M := M) (α := T.PkHash)) le_rfl).trans_eq
            (by ac_rfl)
      · rw [pmf_tsum_mul_const]
        have hd : (uniform T.FoRand).toOuterMeasure
            {r | alg.pkeDecrypt s
              (alg.pkeEncrypt r (alg.derivePk s (rho kcfg.challengeIdx)) mStar) ≠
              mStar} ≤
            pkeMaxKeyDfr alg s (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j))) :=
          pke_fail_prob_le_maxKeyDfr alg s
            (fun j => (kcfg.diversifiers j, alg.derivePk s (rho j))) kcfg.challengeIdx mStar
        exact (add_le_add hd le_rfl).trans_eq (by ring)
    · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
      exact (add_le_add (uniform_not_injective_le (M := M) (α := T.Seed)) le_rfl).trans_eq
        (by ac_rfl)
  · simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
    exact (add_le_add (add_le_add (add_le_add hBadDfr le_rfl) le_rfl) le_rfl).trans_eq
      (by dsimp only [tail]; push_cast; ring)

/-- Decouple `H_FO(m*, pkh*)` and `H_ss(m*, cth*)` from `kemRorGame2Dist` via
`Game234.runRandom_reprogram_dist_le` and `MLWR.mKey_listOwCpa_prob_le` (no factor-of-`M` loss). -/
private theorem kemRor_game2_decouple_prob_le {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) (useReal : Bool) :
    pmfDist (kemRorGame2Dist kcfg A useReal true) (kemRorGame2Dist kcfg A useReal false) ≤
      mlwrAdvantage kcfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher kcfg.seededPke (kemRorOwCpaAdversary kcfg A)) +
      mlwrAdvantage kcfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher kcfg.seededPke (kemRorOwCpaAdversary kcfg A)) +
      samplerDistAdvantage kcfg.genSecret kcfg.pke.encSecretDist
        (kemRorGenSecretDist kcfg A) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
  have hreprog : pmfDist (kemRorGame2Dist kcfg A useReal true)
      (kemRorGame2Dist kcfg A useReal false) ≤
      (((uniform T.FoRand).map kcfg.genSecret).bind (kemRorGenSecretDist kcfg A)) true := by
    rw [PMF.bind_map]
    have hrew (u : Bool) : kemRorGame2Dist kcfg A useReal u =
        (mlwrRealDist kcfg.seededPke.keyCfg M).bind fun inst =>
          (uniform T.Msg).bind fun mStar =>
            (uniform T.FoRand).bind fun rStar =>
              (uniform (Fin M → T.PkHash)).bind fun pubPkh =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.SharedSecret).bind fun ssStar =>
                    (uniform T.SharedSecret).bind fun kRand =>
                      let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
                      let ctStar := kcfg.encodeCt (kcfg.seededPke.encrypt
                        (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx)
                        (kcfg.genSecret rStar) mStar)
                      let key := if useReal then ssStar else kRand
                      let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                      let log := if u then
                          kemChalLog pks pubPkh kcfg.challengeIdx ctStar cthStar mStar rStar ssStar
                        else kemPubLog pks pubPkh ctStar cthStar
                      ((compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j)) pubPkh ch
                        (A.run (kcfg.toView inst ctStar key)) []).runRandom log).map Prod.fst := by
      dsimp only [kemRorGame2Dist, mlwrRealDist]
      simp_rw [PMF.bind_bind, PMF.bind_map]
      refine congrArg _ (funext fun s => congrArg _ (funext fun rho => congrArg _ (funext fun m =>
        congrArg _ (funext fun r => ?_))))
      have hct : kcfg.encodeCt (kcfg.seededPke.encrypt (rho kcfg.challengeIdx)
          (kcfg.seededPke.keyCfg.roundProd (rho kcfg.challengeIdx) s)
          (kcfg.genSecret r) m) =
          kcfg.alg.pkeEncrypt r (kcfg.alg.derivePk s (rho kcfg.challengeIdx)) m :=
        kcfg.encodeCt_encrypt s (rho kcfg.challengeIdx) r m
      simp_rw [hct]
    rw [hrew true, hrew false]
    refine (pmfDist_bind_le (mlwrRealDist kcfg.seededPke.keyCfg M) _ _
      (fun inst => ∑' mStar, (uniform T.Msg) mStar * ∑' rStar, (uniform T.FoRand) rStar *
        ∑' pubPkh, (uniform (Fin M → T.PkHash)) pubPkh * ∑' cthStar, (uniform T.CtHash) cthStar *
          ∑' ssStar, (uniform T.SharedSecret) ssStar * ∑' kRand, (uniform T.SharedSecret) kRand *
            let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
            let ctStar := kcfg.encodeCt (kcfg.seededPke.encrypt
              (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)
            let key := if useReal then ssStar else kRand
            let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
            ((compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j)) pubPkh ch
              (A.run (kcfg.toView inst ctStar key)) []).runRandom
              (kemPubLog pks pubPkh ctStar cthStar)).map
              (fun y => decide (mStar ∈ kemExtractMessages y.2.keys)) true)
      fun inst =>
      pmfDist_bind_le (uniform T.Msg) _ _ _ fun mStar =>
      pmfDist_bind_le (uniform T.FoRand) _ _ _ fun rStar =>
      pmfDist_bind_le (uniform (Fin M → T.PkHash)) _ _ _ fun pubPkh =>
      pmfDist_bind_le (uniform T.CtHash) _ _ _ fun cthStar =>
      pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun ssStar =>
      pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun kRand => ?_).trans ?_
    · let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
      let ctStar := kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
        (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)
      let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
      let S : Set (xiphosOracleSpec T).Query :=
        {⟨.H_FO, (mStar, pubPkh kcfg.challengeIdx)⟩, ⟨.H_ss, (mStar, cthStar)⟩}
      refine (runRandom_reprogram_dist_le _ S _ _
        (fun q hq => by
          change (kemChalLog pks pubPkh kcfg.challengeIdx ctStar cthStar mStar rStar ssStar).dlookup
              q = _
          dsimp only [kemChalLog]
          rw [xdlookup_cons_ne (fun h => hq (by simp [S, h])),
            xdlookup_cons_ne (fun h => hq (by simp [S, h]))]
          simp only [Bool.false_eq_true, ↓reduceIte, pks, ctStar])
        (fun e he hS => by
          dsimp only [kemPubLog] at he
          rcases List.mem_cons.mp he with rfl | hpk
          · rcases hS with h | h <;> cases h
          · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hpk
            rcases hS with h | h <;> cases h)).trans ?_
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun y => ?_
      classical
      by_cases hy : y ∈ {w | ∃ e ∈ w.2, e.1 ∈ S}
      · rw [Set.indicator_of_mem hy]
        obtain ⟨e, he, hS⟩ := hy
        have hmem' : mStar ∈ kemExtractMessages y.2.keys :=
          List.mem_filterMap.mpr <| hS.elim
            (fun h => ⟨e.1, List.mem_keys_of_mem he, by rw [h]⟩)
            (fun h => ⟨e.1, List.mem_keys_of_mem he, by rw [h]⟩)
        rw [ite_eq_left (decide_eq_true hmem').symm]
        simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
      · rw [Set.indicator_of_notMem hy]; exact zero_le
    · refine le_of_eq ?_
      dsimp only [kemRorGenSecretDist, kemRorOwCpaAdversary]
      have hdropKey : ∀ (f : T.SharedSecret → ℝ≥0∞),
          (∑' ssStar, (uniform T.SharedSecret) ssStar *
            ∑' kRand, (uniform T.SharedSecret) kRand *
              f (if useReal = true then ssStar else kRand)) =
          ∑' key, (uniform T.SharedSecret) key * f key := fun f => by
        cases useReal
        · simp only [Bool.false_eq_true, ↓reduceIte, pmf_tsum_mul_const]
        · simp only [↓reduceIte, pmf_tsum_mul_const]
      simp only [PMF.bind_apply]
      trans ∑' inst, (mlwrRealDist kcfg.seededPke.keyCfg M) inst *
        ∑' mStar, (uniform T.Msg) mStar *
        ∑' rStar, (uniform T.FoRand) rStar *
        ∑' pubPkh, (uniform (Fin M → T.PkHash)) pubPkh *
        ∑' cthStar, (uniform T.CtHash) cthStar *
        ∑' key, (uniform T.SharedSecret) key *
          (((compileKemGame2 kcfg.alg
            (fun j => (kcfg.diversifiers j, kcfg.encodePk (inst.1 j) (inst.2 j))) pubPkh
            ⟨kcfg.diversifiers kcfg.challengeIdx,
              kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)⟩
            (A.run (kcfg.toView inst
              (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) key)) []).runRandom
            (kemPubLog (fun j => kcfg.encodePk (inst.1 j) (inst.2 j)) pubPkh
              (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) cthStar)).map
            (fun y => decide (mStar ∈ kemExtractMessages y.2.keys)) true)
      · refine tsum_congr fun inst => ?_; congr 1
        refine tsum_congr fun mStar => ?_; congr 1
        refine tsum_congr fun rStar => ?_; congr 1
        refine tsum_congr fun pubPkh => ?_; congr 1
        refine tsum_congr fun cthStar => ?_; congr 1
        exact hdropKey fun key =>
          ((compileKemGame2 kcfg.alg
            (fun j => (kcfg.diversifiers j, kcfg.encodePk (inst.1 j) (inst.2 j))) pubPkh
            ⟨kcfg.diversifiers kcfg.challengeIdx,
              kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)⟩
            (A.run (kcfg.toView inst
              (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) key)) []).runRandom
            (kemPubLog (fun j => kcfg.encodePk (inst.1 j) (inst.2 j)) pubPkh
              (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) cthStar)).map
            (fun y => decide (mStar ∈ kemExtractMessages y.2.keys)) true
      have : ∀ (f : MLWRInstance T.Seed Sample M → T.Msg → T.FoRand → ℝ≥0∞),
          (∑' i, (mlwrRealDist kcfg.seededPke.keyCfg M) i *
            ∑' m, (uniform T.Msg) m * ∑' r, (uniform T.FoRand) r * f i m r) =
          ∑' r, (uniform T.FoRand) r * ∑' i, (mlwrRealDist kcfg.seededPke.keyCfg M) i *
            ∑' m, (uniform T.Msg) m * f i m r := fun f => by
        simp_rw [← ENNReal.tsum_mul_left]
        trans ∑' i, ∑' r, ∑' m, (mlwrRealDist kcfg.seededPke.keyCfg M) i *
            ((uniform T.Msg) m * ((uniform T.FoRand) r * f i m r))
        · exact tsum_congr fun _ => ENNReal.tsum_comm
        · rw [ENNReal.tsum_comm]
          refine tsum_congr fun r => tsum_congr fun i => tsum_congr fun m => by ring
      rw [this]
      refine tsum_congr fun rStar => ?_; congr 1
      refine tsum_congr fun inst => ?_; congr 1
      refine tsum_congr fun mStar => ?_; congr 1
      change _ = (((uniform (Fin M → T.PkHash)).bind _).map _) true
      rw [PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun pubPkh => ?_; congr 1
      rw [PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun cthStar => ?_; congr 1
      rw [PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun key => ?_; congr 1
      symm; exact congrFun (congrArg DFunLike.coe (PMF.map_comp _ _ _)) true
  have hGen := le_add_pmfDist
    (((uniform T.FoRand).map kcfg.genSecret).bind (kemRorGenSecretDist kcfg A))
    (kcfg.pke.encSecretDist.bind (kemRorGenSecretDist kcfg A))
  have hEqOw : (kcfg.pke.encSecretDist.bind (kemRorGenSecretDist kcfg A)) =
      mKeyListOwCpaGame kcfg.seededPke (kemRorOwCpaAdversary kcfg A) := by
    dsimp only [kemRorGenSecretDist, mKeyListOwCpaGame]
    exact (PMF.bind_comm _ _ _).trans
      (congrArg _ (funext fun _ => PMF.bind_comm _ _ _))
  have hOw := mKey_listOwCpa_prob_le kcfg.seededPke (kemRorOwCpaAdversary kcfg A)
  have hOw' : (kcfg.pke.encSecretDist.bind (kemRorGenSecretDist kcfg A)) true ≤
      mlwrAdvantage kcfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher kcfg.seededPke (kemRorOwCpaAdversary kcfg A)) +
      mlwrAdvantage kcfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher kcfg.seededPke (kemRorOwCpaAdversary kcfg A)) +
      ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
    rw [hEqOw]; exact hOw
  exact (hreprog.trans (hGen.trans (add_le_add hOw' le_rfl))).trans_eq
    (by dsimp only [samplerDistAdvantage]; ac_rfl)

/-- **Standalone KEM RoR-CCA2 advantage bound.** For any adaptive `KemRorAdversary A` with access
to all seven random oracles and explicit-rejection `O_Dec^{KEM}` (excluding `(d_{j*}, ct*)`),
relates `kemRorAdvantage` to seeded `M`-block + `1`-block Decision-MLWR, `genSecret` XOF
pseudorandomness, key-averaged multi-key DFR (`δ_DFR`), ciphertext spreadness (`γ`), and explicit
ROM birthday/hit bounds (with zero AEAD assumptions). -/
theorem kemRor_cca2_advantage_le {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ : ℝ≥0∞}
    (hDFR : ∑' s, kcfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr kcfg.alg s
          (fun j => (kcfg.diversifiers j, kcfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ pk m' ct,
      (uniform T.FoRand).toOuterMeasure {r | kcfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (A : KemRorAdversary T M) :
    kemRorAdvantage kcfg A ≤
      2 * (mlwrAdvantage kcfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher kcfg.seededPke (kemRorOwCpaAdversary kcfg A)) +
          mlwrAdvantage kcfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher kcfg.seededPke (kemRorOwCpaAdversary kcfg A)) +
          samplerDistAdvantage kcfg.genSecret kcfg.pke.encSecretDist
            (kemRorGenSecretDist kcfg A) +
          ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
      2 * ((1 + A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (A.qD : ℝ≥0∞) * (((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          ((1 + A.qRO .H_FO : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash + γ) +
        ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        ((M.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash) := by
  have hMid : kemRorGame2Dist kcfg A true false = kemRorGame2Dist kcfg A false false := by
    dsimp only [kemRorGame2Dist]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))))))
    simp [PMF.bind_const]
  have h0 := kemRor_game0_to_game2_prob_le kcfg hDFR hSpread A true
  have h1 := kemRor_game0_to_game2_prob_le kcfg hDFR hSpread A false
  simp only [↓reduceIte, Bool.false_eq_true] at h0 h1
  calc kemRorAdvantage kcfg A
      ≤ pmfDist (kemRorRealDist kcfg A) (kemRorGame2Dist kcfg A true true) +
        pmfDist (kemRorGame2Dist kcfg A true true) (kemRorRandDist kcfg A) :=
        pmfDist_triangle _ _ _
    _ ≤ pmfDist (kemRorRealDist kcfg A) (kemRorGame2Dist kcfg A true true) +
        (pmfDist (kemRorGame2Dist kcfg A true true) (kemRorGame2Dist kcfg A true false) +
          pmfDist (kemRorGame2Dist kcfg A true false) (kemRorRandDist kcfg A)) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ = pmfDist (kemRorRealDist kcfg A) (kemRorGame2Dist kcfg A true true) +
        (pmfDist (kemRorGame2Dist kcfg A true true) (kemRorGame2Dist kcfg A true false) +
          pmfDist (kemRorGame2Dist kcfg A false false) (kemRorRandDist kcfg A)) := by rw [hMid]
    _ ≤ pmfDist (kemRorRealDist kcfg A) (kemRorGame2Dist kcfg A true true) +
        (pmfDist (kemRorGame2Dist kcfg A true true) (kemRorGame2Dist kcfg A true false) +
          (pmfDist (kemRorGame2Dist kcfg A false false) (kemRorGame2Dist kcfg A false true) +
            pmfDist (kemRorGame2Dist kcfg A false true) (kemRorRandDist kcfg A))) :=
        add_le_add le_rfl (add_le_add le_rfl (pmfDist_triangle _ _ _))
    _ = pmfDist (kemRorRealDist kcfg A) (kemRorGame2Dist kcfg A true true) +
        (pmfDist (kemRorGame2Dist kcfg A true true) (kemRorGame2Dist kcfg A true false) +
          (pmfDist (kemRorGame2Dist kcfg A false true) (kemRorGame2Dist kcfg A false false) +
            pmfDist (kemRorRandDist kcfg A) (kemRorGame2Dist kcfg A false true))) :=
        congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl
          (congrArg₂ (· + ·) (pmfDist_symm _ _) (pmfDist_symm _ _)))
    _ ≤ _ := by
        refine (add_le_add h0 (add_le_add (kemRor_game2_decouple_prob_le kcfg A true)
          (add_le_add (kemRor_game2_decouple_prob_le kcfg A false) h1))).trans_eq ?_
        rw [two_mul, two_mul]; ac_rfl

/-- Public initial oracle log for the standalone KEM RoR-CPA experiment (`H_pk(pk*) ↦ pkh*`
and `H_ct(ct*) ↦ cth*`). -/
def kemCpaPubLog {T : XiphosTypes} (pkStar : T.Pk) (pkhStar : T.PkHash)
    (ctStar : T.Ct) (cthStar : T.CtHash) : (xiphosOracleSpec T).Log :=
  [⟨⟨.H_pk, pkStar⟩, pkhStar⟩, ⟨⟨.H_ct, ctStar⟩, cthStar⟩]

/-- `M`-key list-OW-CPA adversary for the standalone KEM RoR-CPA experiment (`qD = 0`), seeding
only `pk*` and `ct*` into the oracle log (no `pubPkh` vector or key-collision assumptions). -/
noncomputable def kemRorCpaOwCpaAdversary {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) (hqD : A.qD = 0) :
    MKeyListOwCpaAdversary T.Seed Sample CtU CtTag T.Msg M where
  challengeIdx := kcfg.challengeIdx
  guess inst ctRaw :=
    let pkStar := kcfg.encodePk (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx)
    let ctStar := kcfg.encodeCt ctRaw
    (uniform T.PkHash).bind fun pkhStar =>
      (uniform T.CtHash).bind fun cthStar =>
        (uniform T.SharedSecret).bind fun key =>
          let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
          let pubKeys : Fin M → T.Div × T.Pk := fun j => (kcfg.diversifiers j, pks j)
          let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
          ((compileKemGame2 kcfg.alg pubKeys (fun _ => pkhStar) ch
            (A.run (kcfg.toView inst ctStar key)) []).runRandom
            (kemCpaPubLog pkStar pkhStar ctStar cthStar)).map fun y => kemExtractMessages y.2.keys
  maxGuesses := A.qRO .H_FO + A.qRO .H_ss
  guess_len_le := by
    intro inst ctRaw L hL
    obtain ⟨pkhStar, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨cthStar, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨key, -, hL⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨⟨_, log'⟩, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
    have hqb := compileKemGame2_queryBound kcfg.alg
      (fun j => (kcfg.diversifiers j, kcfg.encodePk (inst.1 j) (inst.2 j))) (fun _ => pkhStar)
      ⟨kcfg.diversifiers kcfg.challengeIdx, kcfg.encodeCt ctRaw⟩
      (A.queryBound (kcfg.toView inst (kcfg.encodeCt ctRaw) key)) []
    have hFO := runRandom_log_count_le hqb hsupp .H_FO
    have hSS := runRandom_log_count_le hqb hsupp .H_ss
    have h0FO : (kemCpaPubLog (kcfg.encodePk (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx))
        pkhStar (kcfg.encodeCt ctRaw) cthStar).count .H_FO = 0 := by
      simp [kemCpaPubLog, OracleSpec.Log.count]
    have h0SS : (kemCpaPubLog (kcfg.encodePk (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx))
        pkhStar (kcfg.encodeCt ctRaw) cthStar).count .H_ss = 0 := by
      simp [kemCpaPubLog, OracleSpec.Log.count]
    rw [h0FO, zero_add] at hFO; rw [h0SS, zero_add] at hSS
    simp only [kemGame2Budget, hqD, add_zero] at hFO hSS
    exact (kemExtractMessages_len_le log').trans (by omega)

/-- XOF `genSecret` distinguisher for the standalone KEM RoR-CPA experiment (`qD = 0`). -/
noncomputable def kemRorCpaGenSecretDist {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) (hqD : A.qD = 0) : EncSecret → PMF Bool :=
  fun s' =>
    (mlwrRealDist kcfg.seededPke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        let ctRaw := kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx)
          s' mStar
        ((kemRorCpaOwCpaAdversary kcfg A hqD).guess inst ctRaw).map fun L => decide (mStar ∈ L)

/-- **Standalone KEM RoR-CPA advantage bound (`qD = 0`).** Specializes the standalone KEM
experiment to adversaries making zero `O_Dec^{KEM}` queries, dropping `hDFR`, `hSpread`, and
`C(M, 2)` key-collision birthday terms. -/
theorem kemRorCpa_advantage_le {T : XiphosTypes}
    {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (kcfg : KemRorConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : KemRorAdversary T M) (hqD : A.qD = 0) :
    kemRorAdvantage kcfg A ≤
      2 * (mlwrAdvantage kcfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD)) +
          mlwrAdvantage kcfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD)) +
          samplerDistAdvantage kcfg.genSecret kcfg.pke.encSecretDist
            (kemRorCpaGenSecretDist kcfg A hqD) +
          ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
      2 * (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
  let cpaGame2 (useReal useBound : Bool) : PMF Bool :=
    (mlwrRealDist kcfg.seededPke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.SharedSecret).bind fun ssStar =>
                (uniform T.SharedSecret).bind fun kRand =>
                  let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
                  let pkStar := pks kcfg.challengeIdx
                  let ctStar := kcfg.encodeCt (kcfg.seededPke.encrypt
                    (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx)
                    (kcfg.genSecret rStar) mStar)
                  let key := if useReal then ssStar else kRand
                  let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                  let log := if useBound then
                      ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
                        ⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩ ::
                          kemCpaPubLog pkStar pkhStar ctStar cthStar
                    else kemCpaPubLog pkStar pkhStar ctStar cthStar
                  ((compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j))
                    (fun _ => pkhStar) ch (A.run (kcfg.toView inst ctStar key)) []).runRandom
                    log).map Prod.fst
  have hcompEq : ∀ {α : Type} (s : T.SecretVec) (u : T.Seed) (ch : KemDecapQuery T)
      (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
      (c : KemCcaAdversary T α) (qRO : XiphosOracleId → ℕ),
      KemCcaQueryBound c qRO 0 →
      compileKemGame0 kcfg.alg s u ch c = compileKemGame2 kcfg.alg pubKeys pubPkh ch c [] := by
    intro α s u ch pubKeys pubPkh c qRO hq
    have haux : ∀ {c' : KemCcaAdversary T α} {qRO' : XiphosOracleId → ℕ} {qD' : ℕ},
        KemCcaQueryBound c' qRO' qD' → qD' = 0 →
        ∀ l, compileKemGame0 kcfg.alg s u ch c' =
          compileKemGame2 kcfg.alg pubKeys pubPkh ch c' l := by
      intro c' qRO' qD' hq'
      induction hq' with
      | pure _ _ _ => intro _ _; rfl
      | @roQuery i t k _ _ _ ih =>
        intro hd l; cases i with
        | H_FO => exact congrArg _ (funext fun r => ih r hd ((t.1, t.2, r) :: l))
        | _ => exact congrArg _ (funext fun r => ih r hd l)
      | decQuery => intro hd _; cases hd
    exact haux hq rfl []
  have hdivHop (useReal : Bool) :
      pmfDist (if useReal then kemRorRealDist kcfg A else kemRorRandDist kcfg A)
        (cpaGame2 useReal true) ≤
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
    have hG0 : (if useReal then kemRorRealDist kcfg A else kemRorRandDist kcfg A) =
        kcfg.pke.keyCfg.secretDist.bind fun s =>
          (uniform T.Seed).bind fun u =>
            (uniform T.Msg).bind fun mStar =>
              (uniform T.SharedSecret).bind fun kRand =>
                ((kemRorGame0Comp kcfg s u mStar kRand useReal A).runRandom []).map Prod.fst := by
      cases useReal <;> rfl
    rw [hG0]
    dsimp only [cpaGame2, mlwrRealDist]
    simp_rw [PMF.bind_bind, PMF.bind_map]
    refine pmfDist_bind_const_le' _ _ _ fun s => ?_
    have hrew (u : T.Seed) (mStar : T.Msg) (kRand : T.SharedSecret) :
        ((kemRorGame0Comp kcfg s u mStar kRand useReal A).runRandom []).map Prod.fst =
        (uniform (Fin M → T.Seed)).bind fun rho =>
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.FoRand).bind fun rStar =>
              (uniform T.CtHash).bind fun cthStar =>
                (uniform T.SharedSecret).bind fun ssStar =>
                  let inst : MLWRInstance T.Seed Sample M :=
                    (rho, fun j => kcfg.seededPke.keyCfg.roundProd (rho j) s)
                  let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
                  let pkStar := pks kcfg.challengeIdx
                  let ctStar := kcfg.encodeCt (kcfg.seededPke.encrypt
                    (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx)
                    (kcfg.genSecret rStar) mStar)
                  let key := if useReal then ssStar else kRand
                  let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                  let logC := ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
                    ⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩ ::
                      kemCpaPubLog pkStar pkhStar ctStar cthStar
                  ((compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j))
                    (fun _ => pkhStar) ch (A.run (kcfg.toView inst ctStar key)) []).runRandom
                    (logC ++ initLog01 kcfg.diversifiers rho u u)).map Prod.fst := by
      dsimp only [kemRorGame0Comp]
      rw [queryDivSeedsFin_bind_eq u u M kcfg.diversifiers kcfg.diversifiers_injective []
        (fun _ => rfl)]
      refine congrArg _ (funext fun rho => ?_)
      rw [List.append_nil]
      let pkStar := kcfg.alg.derivePk s (rho kcfg.challengeIdx)
      have hpkN : (initLog01 kcfg.diversifiers rho u u).dlookup ⟨.H_pk, pkStar⟩ = none :=
        initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
      rw [xrunRandom_query_none hpkN, PMF.map_bind]
      refine congrArg _ (funext fun pkhStar => ?_)
      have hfoN : (⟨⟨.H_pk, pkStar⟩, pkhStar⟩ ::
          initLog01 kcfg.diversifiers rho u u).dlookup ⟨.H_FO, (mStar, pkhStar)⟩ = none := by
        rw [xdlookup_cons_ne (by intro h; cases h)]
        exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
      rw [xrunRandom_query_none hfoN, PMF.map_bind]
      refine congrArg _ (funext fun rStar => ?_)
      have hctEq : kcfg.encodeCt (kcfg.seededPke.encrypt (rho kcfg.challengeIdx)
          (kcfg.seededPke.keyCfg.roundProd (rho kcfg.challengeIdx) s)
          (kcfg.genSecret rStar) mStar) =
          kcfg.alg.pkeEncrypt rStar (kcfg.alg.derivePk s (rho kcfg.challengeIdx)) mStar :=
        kcfg.encodeCt_encrypt s (rho kcfg.challengeIdx) rStar mStar
      rw [hctEq]
      let ctStar := kcfg.alg.pkeEncrypt rStar pkStar mStar
      have hctN : (⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ :: ⟨⟨.H_pk, pkStar⟩, pkhStar⟩ ::
          initLog01 kcfg.diversifiers rho u u).dlookup ⟨.H_ct, ctStar⟩ = none := by
        rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h)]
        exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
      rw [xrunRandom_query_none hctN, PMF.map_bind]
      refine congrArg _ (funext fun cthStar => ?_)
      have hssN : (⟨⟨.H_ct, ctStar⟩, cthStar⟩ :: ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
          ⟨⟨.H_pk, pkStar⟩, pkhStar⟩ :: initLog01 kcfg.diversifiers rho u u).dlookup
          ⟨.H_ss, (mStar, cthStar)⟩ = none := by
        rw [xdlookup_cons_ne (by intro h; cases h), xdlookup_cons_ne (by intro h; cases h),
          xdlookup_cons_ne (by intro h; cases h)]
        exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
      rw [xrunRandom_query_none hssN, PMF.map_bind]
      refine congrArg _ (funext fun ssStar => ?_)
      rw [hcompEq s u _ _ (fun _ => pkhStar) _ A.qRO (hqD ▸ A.queryBound _)]
      refine runRandom_fst_congr _ fun x => ?_
      have hpkS : kcfg.encodePk (rho kcfg.challengeIdx)
          (kcfg.seededPke.keyCfg.roundProd (rho kcfg.challengeIdx) s) = pkStar :=
        kcfg.encodePk_roundProd s (rho kcfg.challengeIdx)
      cases x with
      | mk i t =>
        cases i with
        | H_ct =>
          by_cases hct : t = ctStar
          · subst hct; simp [kemCpaPubLog, hpkS, pkStar, ctStar, List.dlookup]
          · simp [kemCpaPubLog, hpkS, pkStar, ctStar, List.dlookup, Ne.symm hct]
        | H_pk =>
          by_cases hpk : t = pkStar
          · subst hpk; rw [hpkS]; simp [kemCpaPubLog, List.dlookup]
          · simp [kemCpaPubLog, hpkS, List.dlookup, Ne.symm hpk]
        | H_FO =>
          by_cases hfo : t = (mStar, pkhStar)
          · subst hfo; simp [kemCpaPubLog, List.dlookup]
          · simp [kemCpaPubLog, List.dlookup, hfo, Ne.symm hfo]
        | H_ss =>
          by_cases hss : t = (mStar, cthStar)
          · subst hss; simp [kemCpaPubLog, List.dlookup]
          · simp [kemCpaPubLog, List.dlookup, Ne.symm hss]
        | H_div => simp [kemCpaPubLog, hpkS, List.dlookup]
        | H_fb => simp [kemCpaPubLog, hpkS, List.dlookup]
        | H_KDF => simp [kemCpaPubLog, hpkS, List.dlookup]
    simp_rw [hrew]
    have hreord : ∀ {α1 α2 α3 α4 α5 α6 α7 α8 β : Type}
        (p1 : PMF α1) (p2 : PMF α2) (p3 : PMF α3) (p4 : PMF α4)
        (p5 : PMF α5) (p6 : PMF α6) (p7 : PMF α7) (p8 : PMF α8)
        (f : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → PMF β),
        (p1.bind fun u => p2.bind fun m => p3.bind fun k => p4.bind fun r =>
          p5.bind fun pkh => p6.bind fun fr => p7.bind fun cth => p8.bind fun ss =>
            f u m k r pkh fr cth ss) =
        (p4.bind fun r => p2.bind fun m => p6.bind fun fr => p5.bind fun pkh =>
          p7.bind fun cth => p8.bind fun ss => p3.bind fun k => p1.bind fun u =>
            f u m k r pkh fr cth ss) := by
      intro α1 α2 α3 α4 α5 α6 α7 α8 β p1 p2 p3 p4 p5 p6 p7 p8 f
      have h1 : ∀ (a : α1) (b : α2) (c : α3),
          (p4.bind fun r => p5.bind fun pkh => p6.bind fun fr =>
            p7.bind fun cth => p8.bind fun ss => f a b c r pkh fr cth ss) =
          (p4.bind fun r => p6.bind fun fr => p5.bind fun pkh =>
            p7.bind fun cth => p8.bind fun ss => f a b c r pkh fr cth ss) := fun _ _ _ =>
        congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
      simp_rw [h1]
      trans (p2.bind fun m => p3.bind fun k => p4.bind fun r => p6.bind fun fr =>
        p5.bind fun pkh => p7.bind fun cth => p8.bind fun ss => p1.bind fun u =>
          f u m k r pkh fr cth ss)
      · conv_lhs =>
          arg 2; ext u; arg 2; ext m; arg 2; ext k; arg 2; ext r; arg 2; ext fr
          arg 2; ext pkh; arg 2; ext cth; rw [show (p8.bind _) = _ from rfl]
        rw [PMF.bind_comm]; refine congrArg _ (funext fun m => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun k => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun r => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun fr => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun pkh => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun cth => ?_)
        exact PMF.bind_comm _ _ _
      trans (p2.bind fun m => p4.bind fun r => p6.bind fun fr => p5.bind fun pkh =>
        p7.bind fun cth => p8.bind fun ss => p3.bind fun k => p1.bind fun u =>
          f u m k r pkh fr cth ss)
      · refine congrArg _ (funext fun m => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun r => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun fr => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun pkh => ?_)
        rw [PMF.bind_comm]; refine congrArg _ (funext fun cth => ?_)
        exact PMF.bind_comm _ _ _
      exact PMF.bind_comm _ _ _
    rw [hreord]
    refine pmfDist_bind_const_le' _ _ _ fun rho =>
      pmfDist_bind_const_le' _ _ _ fun mStar =>
      pmfDist_bind_const_le' _ _ _ fun rStar =>
      pmfDist_bind_const_le' _ _ _ fun pkhStar =>
      pmfDist_bind_const_le' _ _ _ fun cthStar =>
      pmfDist_bind_const_le' _ _ _ fun ssStar =>
      pmfDist_bind_const_le' _ _ _ fun kRand => ?_
    let inst : MLWRInstance T.Seed Sample M :=
      (rho, fun j => kcfg.seededPke.keyCfg.roundProd (rho j) s)
    let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
    let ctStar := kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
      (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)
    let key := if useReal then ssStar else kRand
    let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
    let logC := ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
      ⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩ ::
        kemCpaPubLog (pks kcfg.challengeIdx) pkhStar ctStar cthStar
    let P2 := (compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j))
      (fun _ => pkhStar) ch (A.run (kcfg.toView inst ctStar key)) []).runRandom logC
    have hstep (u : T.Seed) := runRandom_identical_until_bad_le
      (A := compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j))
        (fun _ => pkhStar) ch (A.run (kcfg.toView inst ctStar key)) [])
      (K := {x | ∃ d : T.Div, x = ⟨.H_div, (u, d)⟩})
      (log₀ := logC ++ initLog01 kcfg.diversifiers rho u u) (log₁ := logC)
      (fun x hx => by
        rw [dlookup_append_eq' (l₁ := logC)]
        cases logC.dlookup x with
        | some _ => rfl
        | none => exact initLog01_dlookup_none _ _ _ _ x fun j h => hx ⟨kcfg.diversifiers j, h⟩)
      ({true} : Set Bool)
    have hdivAvg : ∑' u, (uniform T.Seed) u *
        P2.toOuterMeasure {y | HasUnpubDivHit u y.2} ≤
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed :=
      unpubDivHit_avg_le P2 (A.qRO .H_div) fun y hy => by
        have hle := runRandom_log_count_le
          (compileKemGame2_queryBound kcfg.alg _ (fun _ => pkhStar) ch
            (A.queryBound _) []) hy .H_div
        have h0 : OracleSpec.Log.count (spec := xiphosOracleSpec T) logC .H_div = 0 := by
          simp only [OracleSpec.Log.count, logC, kemCpaPubLog, List.countP_cons, List.countP_nil,
            reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [h0, zero_add] at hle; simpa [kemGame2Budget] using hle
    rw [show ∀ (p q : PMF Bool), pmfDist p q = pmfDist (p.map id) (q.map id) from
      fun _ _ => by simp only [PMF.map_id]]
    refine pmfDist_map_bool_le' _ _ id id ?_ ?_
    · simp only [PMF.map_id, pmf_toOuterMeasure_eq_map_true, PMF.map_bind]
      rw [PMF.bind_apply]
      simp_rw [← pmf_toOuterMeasure_eq_map_true]
      calc _ ≤ ∑' u, (uniform T.Seed) u *
              (P2.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} +
               P2.toOuterMeasure {y | ∃ x ∈ {q | ∃ d, q = ⟨.H_div, (u, d)⟩}, x ∈ y.2.keys}) :=
            ENNReal.tsum_le_tsum fun u => mul_le_mul_right (hstep u).1 _
        _ = P2.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} +
              ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasUnpubDivHit u y.2} := by
            simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const]
            exact congrArg _ (tsum_congr fun u => congrArg _ (congrArg _
              (by ext y; exact ⟨fun ⟨_, ⟨d, rfl⟩, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨_, ⟨d, rfl⟩, h⟩⟩)))
        _ ≤ _ := add_le_add_right hdivAvg _
    · simp only [PMF.map_id, pmf_toOuterMeasure_eq_map_true, PMF.map_bind]
      rw [PMF.bind_apply]
      simp_rw [← pmf_toOuterMeasure_eq_map_true]
      calc P2.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)}
          = ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} :=
            (pmf_tsum_mul_const _ _).symm
        _ ≤ ∑' u, (uniform T.Seed) u *
              (((compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j))
                  (fun _ => pkhStar) ch (A.run (kcfg.toView inst ctStar key)) []).runRandom
                  (logC ++ initLog01 kcfg.diversifiers rho u u)).toOuterMeasure
                  {y | y.1 ∈ ({true} : Set Bool)} +
               P2.toOuterMeasure {y | ∃ x ∈ {q | ∃ d, q = ⟨.H_div, (u, d)⟩}, x ∈ y.2.keys}) :=
            ENNReal.tsum_le_tsum fun u => mul_le_mul_right (hstep u).2 _
        _ = (∑' u, (uniform T.Seed) u *
              ((compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j))
                  (fun _ => pkhStar) ch (A.run (kcfg.toView inst ctStar key)) []).runRandom
                  (logC ++ initLog01 kcfg.diversifiers rho u u)).toOuterMeasure
                  {y | y.1 ∈ ({true} : Set Bool)}) +
              ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasUnpubDivHit u y.2} := by
            simp_rw [mul_add, ENNReal.tsum_add]
            exact congrArg _ (tsum_congr fun u => congrArg _ (congrArg _
              (by ext y; exact ⟨fun ⟨_, ⟨d, rfl⟩, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨_, ⟨d, rfl⟩, h⟩⟩)))
        _ ≤ _ := add_le_add_right hdivAvg _
  have hdec (useReal : Bool) :
      pmfDist (cpaGame2 useReal true) (cpaGame2 useReal false) ≤
      mlwrAdvantage kcfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD)) +
      mlwrAdvantage kcfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD)) +
      samplerDistAdvantage kcfg.genSecret kcfg.pke.encSecretDist
        (kemRorCpaGenSecretDist kcfg A hqD) +
      ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
    have hreprog : pmfDist (cpaGame2 useReal true) (cpaGame2 useReal false) ≤
        (((uniform T.FoRand).map kcfg.genSecret).bind
          (kemRorCpaGenSecretDist kcfg A hqD)) true := by
      rw [PMF.bind_map]
      refine (pmfDist_bind_le (mlwrRealDist kcfg.seededPke.keyCfg M) _ _
        (fun inst => ∑' mStar, (uniform T.Msg) mStar * ∑' rStar, (uniform T.FoRand) rStar *
          ∑' pkhStar, (uniform T.PkHash) pkhStar * ∑' cthStar, (uniform T.CtHash) cthStar *
            ∑' ssStar, (uniform T.SharedSecret) ssStar *
              ∑' kRand, (uniform T.SharedSecret) kRand *
                let pks : Fin M → T.Pk := fun j => kcfg.encodePk (inst.1 j) (inst.2 j)
                let pkStar := pks kcfg.challengeIdx
                let ctStar := kcfg.encodeCt (kcfg.seededPke.encrypt
                  (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx)
                  (kcfg.genSecret rStar) mStar)
                let key := if useReal then ssStar else kRand
                let ch : KemDecapQuery T := ⟨kcfg.diversifiers kcfg.challengeIdx, ctStar⟩
                ((compileKemGame2 kcfg.alg (fun j => (kcfg.diversifiers j, pks j))
                  (fun _ => pkhStar) ch (A.run (kcfg.toView inst ctStar key)) []).runRandom
                  (kemCpaPubLog pkStar pkhStar ctStar cthStar)).map
                  (fun y => decide (mStar ∈ kemExtractMessages y.2.keys)) true)
        fun inst =>
        pmfDist_bind_le (uniform T.Msg) _ _ _ fun mStar =>
        pmfDist_bind_le (uniform T.FoRand) _ _ _ fun rStar =>
        pmfDist_bind_le (uniform T.PkHash) _ _ _ fun pkhStar =>
        pmfDist_bind_le (uniform T.CtHash) _ _ _ fun cthStar =>
        pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun ssStar =>
        pmfDist_bind_le (uniform T.SharedSecret) _ _ _ fun kRand => ?_).trans ?_
      · let S : Set (xiphosOracleSpec T).Query :=
          {⟨.H_FO, (mStar, pkhStar)⟩, ⟨.H_ss, (mStar, cthStar)⟩}
        refine (runRandom_reprogram_dist_le _ S _ _
          (fun q hq => by
            simp only [↓reduceIte, Bool.false_eq_true]
            rw [xdlookup_cons_ne (fun h => hq (by simp [S, h])),
              xdlookup_cons_ne (fun h => hq (by simp [S, h]))])
          (fun e he hS => by
            dsimp only [kemCpaPubLog] at he
            rcases List.mem_cons.mp he with rfl | h2
            · rcases hS with h | h <;> cases h
            · rcases List.mem_singleton.mp h2 with rfl
              rcases hS with h | h <;> cases h)).trans ?_
        rw [PMF.toOuterMeasure_apply, PMF.map_apply]
        refine ENNReal.tsum_le_tsum fun y => ?_
        classical
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Set.indicator_apply]
        by_cases hy : y ∈ {w | ∃ e ∈ w.2, e.1 ∈ S}
        · rw [ite_eq_left hy]
          obtain ⟨e, he, hS⟩ := hy
          have hmem' : mStar ∈ kemExtractMessages y.2.keys :=
            List.mem_filterMap.mpr <| hS.elim
              (fun h => ⟨e.1, List.mem_keys_of_mem he, by rw [h]⟩)
              (fun h => ⟨e.1, List.mem_keys_of_mem he, by rw [h]⟩)
          rw [ite_eq_left (decide_eq_true hmem').symm]
        · rw [ite_eq_right hy]; exact zero_le
      · refine le_of_eq ?_
        dsimp only [kemRorCpaGenSecretDist, kemRorCpaOwCpaAdversary]
        have hdropKey : ∀ (f : T.SharedSecret → ℝ≥0∞),
            (∑' ssStar, (uniform T.SharedSecret) ssStar *
              ∑' kRand, (uniform T.SharedSecret) kRand *
                f (if useReal = true then ssStar else kRand)) =
            ∑' key, (uniform T.SharedSecret) key * f key := fun f => by
          cases useReal <;> simp only [Bool.false_eq_true, ↓reduceIte, pmf_tsum_mul_const]
        simp only [PMF.bind_apply]
        trans ∑' inst, (mlwrRealDist kcfg.seededPke.keyCfg M) inst *
          ∑' mStar, (uniform T.Msg) mStar *
          ∑' rStar, (uniform T.FoRand) rStar *
          ∑' pkhStar, (uniform T.PkHash) pkhStar *
          ∑' cthStar, (uniform T.CtHash) cthStar *
          ∑' key, (uniform T.SharedSecret) key *
            (((compileKemGame2 kcfg.alg
              (fun j => (kcfg.diversifiers j, kcfg.encodePk (inst.1 j) (inst.2 j)))
              (fun _ => pkhStar)
              ⟨kcfg.diversifiers kcfg.challengeIdx,
                kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                  (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)⟩
              (A.run (kcfg.toView inst
                (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                  (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) key)) []).runRandom
              (kemCpaPubLog (kcfg.encodePk (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx))
                pkhStar
                (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                  (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) cthStar)).map
              (fun y => decide (mStar ∈ kemExtractMessages y.2.keys)) true)
        · refine tsum_congr fun inst => ?_; congr 1
          refine tsum_congr fun mStar => ?_; congr 1
          refine tsum_congr fun rStar => ?_; congr 1
          refine tsum_congr fun pkhStar => ?_; congr 1
          refine tsum_congr fun cthStar => ?_; congr 1
          exact hdropKey fun key =>
            ((compileKemGame2 kcfg.alg
              (fun j => (kcfg.diversifiers j, kcfg.encodePk (inst.1 j) (inst.2 j)))
              (fun _ => pkhStar)
              ⟨kcfg.diversifiers kcfg.challengeIdx,
                kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                  (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)⟩
              (A.run (kcfg.toView inst
                (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                  (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) key)) []).runRandom
              (kemCpaPubLog (kcfg.encodePk (inst.1 kcfg.challengeIdx) (inst.2 kcfg.challengeIdx))
                pkhStar
                (kcfg.encodeCt (kcfg.seededPke.encrypt (inst.1 kcfg.challengeIdx)
                  (inst.2 kcfg.challengeIdx) (kcfg.genSecret rStar) mStar)) cthStar)).map
              (fun y => decide (mStar ∈ kemExtractMessages y.2.keys)) true
        have : ∀ (f : MLWRInstance T.Seed Sample M → T.Msg → T.FoRand → ℝ≥0∞),
            (∑' i, (mlwrRealDist kcfg.seededPke.keyCfg M) i *
              ∑' m, (uniform T.Msg) m * ∑' r, (uniform T.FoRand) r * f i m r) =
            ∑' r, (uniform T.FoRand) r * ∑' i, (mlwrRealDist kcfg.seededPke.keyCfg M) i *
              ∑' m, (uniform T.Msg) m * f i m r := fun f => by
          simp_rw [← ENNReal.tsum_mul_left]
          trans ∑' i, ∑' r, ∑' m, (mlwrRealDist kcfg.seededPke.keyCfg M) i *
              ((uniform T.Msg) m * ((uniform T.FoRand) r * f i m r))
          · exact tsum_congr fun _ => ENNReal.tsum_comm
          · rw [ENNReal.tsum_comm]
            refine tsum_congr fun r => tsum_congr fun i => tsum_congr fun m => by ring
        rw [this]
        refine tsum_congr fun rStar => ?_; congr 1
        refine tsum_congr fun inst => ?_; congr 1
        refine tsum_congr fun mStar => ?_; congr 1
        change _ = (((uniform T.PkHash).bind _).map _) true
        rw [PMF.map_bind, PMF.bind_apply]
        refine tsum_congr fun pkhStar => ?_; congr 1
        rw [PMF.map_bind, PMF.bind_apply]
        refine tsum_congr fun cthStar => ?_; congr 1
        rw [PMF.map_bind, PMF.bind_apply]
        refine tsum_congr fun key => ?_; congr 1
        symm; exact congrFun (congrArg DFunLike.coe (PMF.map_comp _ _ _)) true
    have hGen := le_add_pmfDist
      (((uniform T.FoRand).map kcfg.genSecret).bind (kemRorCpaGenSecretDist kcfg A hqD))
      (kcfg.pke.encSecretDist.bind (kemRorCpaGenSecretDist kcfg A hqD))
    have hEqOw : (kcfg.pke.encSecretDist.bind (kemRorCpaGenSecretDist kcfg A hqD)) =
        mKeyListOwCpaGame kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD) := by
      dsimp only [kemRorCpaGenSecretDist, mKeyListOwCpaGame]
      exact (PMF.bind_comm _ _ _).trans
        (congrArg _ (funext fun _ => PMF.bind_comm _ _ _))
    have hOw := mKey_listOwCpa_prob_le kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD)
    have hOw' : (kcfg.pke.encSecretDist.bind (kemRorCpaGenSecretDist kcfg A hqD)) true ≤
        mlwrAdvantage kcfg.seededPke.keyCfg M
          (mKeyKeysDistinguisher kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD)) +
        mlwrAdvantage kcfg.seededPke.encMlwrConfig 1
          (mKeyCtDistinguisher kcfg.seededPke (kemRorCpaOwCpaAdversary kcfg A hqD)) +
        ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
      rw [hEqOw]; exact hOw
    exact (hreprog.trans (hGen.trans (add_le_add hOw' le_rfl))).trans_eq
      (by dsimp only [samplerDistAdvantage]; ac_rfl)
  have hMid : cpaGame2 true false = cpaGame2 false false := by
    dsimp only [cpaGame2]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))))
    simp [PMF.bind_const]
  have h0 := hdivHop true
  have h1 := hdivHop false
  simp only [↓reduceIte, Bool.false_eq_true] at h0 h1
  calc kemRorAdvantage kcfg A
      ≤ pmfDist (kemRorRealDist kcfg A) (cpaGame2 true true) +
        pmfDist (cpaGame2 true true) (kemRorRandDist kcfg A) := pmfDist_triangle _ _ _
    _ ≤ pmfDist (kemRorRealDist kcfg A) (cpaGame2 true true) +
        (pmfDist (cpaGame2 true true) (cpaGame2 true false) +
          pmfDist (cpaGame2 true false) (kemRorRandDist kcfg A)) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ = pmfDist (kemRorRealDist kcfg A) (cpaGame2 true true) +
        (pmfDist (cpaGame2 true true) (cpaGame2 true false) +
          pmfDist (cpaGame2 false false) (kemRorRandDist kcfg A)) := by rw [hMid]
    _ ≤ pmfDist (kemRorRealDist kcfg A) (cpaGame2 true true) +
        (pmfDist (cpaGame2 true true) (cpaGame2 true false) +
          (pmfDist (cpaGame2 false false) (cpaGame2 false true) +
            pmfDist (cpaGame2 false true) (kemRorRandDist kcfg A))) :=
        add_le_add le_rfl (add_le_add le_rfl (pmfDist_triangle _ _ _))
    _ = pmfDist (kemRorRealDist kcfg A) (cpaGame2 true true) +
        (pmfDist (cpaGame2 true true) (cpaGame2 true false) +
          (pmfDist (cpaGame2 false true) (cpaGame2 false false) +
            pmfDist (kemRorRandDist kcfg A) (cpaGame2 false true))) :=
        congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl
          (congrArg₂ (· + ·) (pmfDist_symm _ _) (pmfDist_symm _ _)))
    _ ≤ _ := by
        refine (add_le_add h0 (add_le_add (hdec true) (add_le_add (hdec false) h1))).trans_eq ?_
        rw [show 2 * (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed =
          (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
          (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed by rw [two_mul, ENNReal.add_div],
          two_mul]
        ac_rfl

/-! ## Concrete non-vacuity witness for stateful adaptive Phase 1 -/

/-- Minimal finite `XiphosTypes` bundle over `Bool` used for the adaptive Phase 1 witness. -/
def adaptiveWitnessTypes : XiphosTypes where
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

/-- Deterministic algorithm bundle over `adaptiveWitnessTypes` whose `derivePk` embeds the seed
verbatim. -/
def adaptiveWitnessAlg : XiphosAlg adaptiveWitnessTypes where
  derivePk _ rho := rho
  pkSeed pk := pk
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt _ _ m := m
  pkeDecrypt _ ct := ct
  kaAgree _ epk := epk
  aeadEncrypt _ pt := pt
  aeadDecrypt _ ct := some ct
  extractDiv pt := pt
  checkNote _ _ pt := some pt
  zeroDiv := false

/-- Concrete non-constant stateful adaptive Phase 1 adversary over `adaptiveWitnessTypes` (`M = 2`):
Phase 1 queries `H_pk (preView.pubKeys 0)` and uses the oracle answer to pick distinct
`(pt0, pt1, challengeIdx, epkStar)` and state `st`; Phase 2 uses `st`, queries `H_ct ch.ctX`, and
queries `O_Dec^{U12}` on the modified ephemeral key `⟨!ch.epk, ch.aeadCt, ch.ctX⟩`. -/
def adaptiveWitnessAdversary : AdaptivePhase1CcaAdversary adaptiveWitnessTypes 2 where
  St := Bool
  phase1 preView :=
    .roQuery .H_pk (preView.pubKeys 0) fun (pkh : Bool) =>
      if pkh then
        .pure ⟨⟨true, false, 1, true⟩, true⟩
      else
        .pure ⟨⟨false, true, 0, false⟩, false⟩
  phase2 st ch :=
    .roQuery .H_ct ch.ctX fun cth =>
      .decQuery ⟨!ch.epk, ch.aeadCt, ch.ctX⟩ fun out =>
        match out with
        | .note n => .pure (xor st (xor cth n))
        | _ => .pure st
  qRO₁
    | .H_pk => 1
    | _ => 0
  qD₁ := 0
  qRO₂
    | .H_ct => 1
    | _ => 0
  qD₂ := 1
  qRO
    | .H_pk => 1
    | .H_ct => 1
    | _ => 0
  qD := 1
  hBudgetRO i := by cases i <;> decide
  hBudgetD := by decide
  phase1_queryBound preView := by
    refine (CcaQueryBound.roQuery (qRO := fun _ => 0) (qD := 0) fun pkh => ?_).mono
      (fun j => by cases j <;> simp [Function.update]) (Nat.le_refl _)
    cases pkh <;> exact CcaQueryBound.pure _ _ _
  phase2_queryBound st ch := by
    refine (CcaQueryBound.roQuery (qRO := fun _ => 0) (qD := 1) fun cth =>
      CcaQueryBound.decQuery (qRO := fun _ => 0) (qD := 0) fun out => by
        cases out <;> exact CcaQueryBound.pure _ _ _).mono
      (fun j => by cases j <;> simp [Function.update]) (Nat.le_refl _)

/-- Fixed oracle table returning `f pk` on `H_pk`, `g ct` on `H_ct`, and `false` elsewhere. -/
def witnessTables (f : Bool → Bool) (g : Bool → Bool) :
    (xiphosOracleSpec adaptiveWitnessTypes).Tables
  | .H_div, _ => false
  | .H_pk, pk => f pk
  | .H_ct, ct => g ct
  | .H_ss, _ => false
  | .H_fb, _ => false
  | .H_FO, _ => false
  | .H_KDF, _ => false

/-- Evaluate Phase 1 of `adaptiveWitnessAdversary` directly against deterministic oracle tables. -/
def runWitnessPhase1 (O : (xiphosOracleSpec adaptiveWitnessTypes).Tables)
    (preView : PreChallengeView adaptiveWitnessTypes 2) :
    Phase1Output adaptiveWitnessTypes 2 Bool :=
  (compileCcaGame0NoChal adaptiveWitnessAlg false false false false
    (adaptiveWitnessAdversary.phase1 preView)).runTables O

/-- **Non-vacuity (oracle dependence):** two oracle tables differing at both Boolean `H_pk`
inputs cause `adaptiveWitnessAdversary.phase1` to output distinct `pt0`, `pt1`, `challengeIdx`,
`epkStar`, and carried state `st`. -/
theorem adaptiveWitness_depends_on_oracle (preView : PreChallengeView adaptiveWitnessTypes 2) :
    let o0 := runWitnessPhase1 (witnessTables (fun _ => false) (fun _ => false)) preView
    let o1 := runWitnessPhase1 (witnessTables (fun _ => true) (fun _ => false)) preView
    o0.choice.pt0 ≠ o1.choice.pt0 ∧
    o0.choice.pt1 ≠ o1.choice.pt1 ∧
    o0.choice.challengeIdx ≠ o1.choice.challengeIdx ∧
    o0.choice.epkStar ≠ o1.choice.epkStar ∧
    o0.st ≠ o1.st := by
  simp [runWitnessPhase1, compileCcaGame0NoChal, adaptiveWitnessAdversary,
    MultiOracleComp.runTables, witnessTables]
  exact ⟨Bool.false_ne_true, Bool.false_ne_true.symm, Bool.false_ne_true⟩

/-- **Non-vacuity (public-view dependence):** under a fixed identity `H_pk` table, two
`PreChallengeView`s differing only at `pubKeys 0` cause `adaptiveWitnessAdversary.phase1` to
output distinct `ChallengeChoice` values. -/
theorem adaptiveWitness_depends_on_pubKey :
    let v0 : PreChallengeView adaptiveWitnessTypes 2 := ⟨fun j => j.val == 1, fun _ => false, false⟩
    let v1 : PreChallengeView adaptiveWitnessTypes 2 :=
      ⟨fun j => j.val == 1, fun j => j.val == 0, false⟩
    let O := witnessTables id (fun _ => false)
    (runWitnessPhase1 O v0).choice ≠ (runWitnessPhase1 O v1).choice := by
  intro v0 v1 O h
  have := congrArg ChallengeChoice.challengeIdx h
  simp [v0, v1, O, runWitnessPhase1, compileCcaGame0NoChal, adaptiveWitnessAdversary,
    MultiOracleComp.runTables, witnessTables] at this

/-- **Non-vacuity (Phase 2 state dependence):** running Phase 2 of `adaptiveWitnessAdversary` on
the same challenge and oracle tables yields distinct output bits for `st = false` vs `st = true`. -/
theorem adaptiveWitness_phase2_depends_on_state (ch : DecapQuery adaptiveWitnessTypes) :
    let O := witnessTables id (fun _ => false)
    (compileCcaGame0 adaptiveWitnessAlg false false false false ch
      (adaptiveWitnessAdversary.phase2 false ch)).runTables O ≠
    (compileCcaGame0 adaptiveWitnessAlg false false false false ch
      (adaptiveWitnessAdversary.phase2 true ch)).runTables O := by
  intro O
  have hne : (⟨!ch.epk, ch.aeadCt, ch.ctX⟩ : DecapQuery adaptiveWitnessTypes) ≠ ch := by
    intro h; cases ch with | mk epk aeadCt ctX =>
      injection h with he; cases epk <;> cases he
  simp [O, compileCcaGame0, hne, decapU12Game0Comp, adaptiveWitnessAlg, adaptiveWitnessAdversary,
    MultiOracleComp.runTables, witnessTables]

end Xiphos.Security
