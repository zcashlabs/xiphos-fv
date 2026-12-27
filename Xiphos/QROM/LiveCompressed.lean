module

public import Xiphos.QROM.MultiCompressed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Live-Database Interactive Compressed-Oracle Execution for Xiphos

Formalizes true live-database interactive execution (`runInteractiveLiveDB`) for a 7-oracle
quantum-classical Xiphos adversary (`InteractiveXiphosQAdv`) whose classical decryption oracle
`O_Dec^{U12}` evaluates against the **live** oracle registers `(H_ct, H_pk, H_FO)` rather than
fixed `E.baseTables`.

## What is here

* **Valid compressed-oracle states & exact unqueried decompression**: `decompSlice12`,
  `decompSlice3`, `decompOtherSlice3`, `ValidCompState`, `stdDecompLocal_of_decomp_none_zero`,
  `norm_sq_subsetProj_stdDecompLocal_of_valid_disj`, `norm_sq_subsetProj_stdDecompLocal_of_disj`,
  `norm_sq_stdDecompLocal_disagree_some`, and `decompAllLift_slice3_dynamic_rel_prob_le`
  (`≤ (Γ_R / 2 ^ m) * ‖ψ‖ ^ 2` for any slice-3 coordinate selected dynamically from `(H₁, H₂, z)`).
* **Tight slice-3 DFMS22 extraction (`suffixFOQueryCount`)**: `countSlice3`,
  `dbSliceRelProj_runFlatComp_comm_of_outside`, `norm_comm_dbSliceRelProj_runFlatComp_le`,
  `interactive_compressed3_slice3_extract_tight_error_bound`, and
  `sum_fo_extract_disturbance_tight_le_gammaSpreadError` (counting **only** `.H_FO` queries).
* **True live-database interactive execution**: `LivePurifiedReg`, `LiveJointState`,
  `stdRecordLiveRespUnitary`, `compRecordLiveRespUnitary`, `runInteractiveLiveStd`,
  `runInteractiveLiveDB`, exact unitary intertwining `decompAllLift_runInteractiveLiveDB`,
  `validCompState_runInteractiveLiveDB`, and exact uniform-average equivalence
  `liveDB_equiv_uniform_interactiveProb`.
* **Ancilla-compiled live `O_Dec^{U12}` and internal collision discharge**: `LiveAncillaReg`,
  `compileLiveDecapRound`, `runInteractiveLiveAncillaDB`, exact equivalence with
  `runInteractiveLiveStd` on the `|0, 0, 0⟩` ancilla subspace, and internal collision bounds
  `live_compressed3_coll1_prob_le` (`≤ 8 * (q_ct + 2 * qD) ^ 3 / 2 ^ m`),
  `live_compressed3_coll2_prob_le` (`≤ 8 * (q_pk + 2 * qD) ^ 3 / 2 ^ m`), and
  `live_compressed3_noColl_proj_prob_le`.
* **Live 5-game Xiphos chain, Game 0 `H_FO(m*, pkh*)` wiring, and 3-case dichotomy**:
  `probGame0Live`, `probMidLive`, `probGame1Live`, `xiphos_game0Live_to_game1Live_prob_le`,
  `game0Live_hfo_decouple_semiclassical_prob_le`, `game0Live_hfo_decouple_hidden_msg_prob_le`,
  `live_decap_vs_sim_trichotomy`, `xiphos_live_unextracted_valid_ct_prob_le`,
  `compressed_mFfpNg_hit_prob_le`, `LiveClosureFoResidual`, and
  `xiphos_live_qrom_ind_cca2_u12_prob_le`.

## Honesty ledger

* **Discharged internally (zero residual hypothesis)**:
  - Live-database unitary intertwining (`decompAllLift_runInteractiveLiveDB`), `ValidCompState`
    preservation, and uniform-average equivalence (`liveDB_equiv_uniform_interactiveProb`).
  - Live Hop 0 → 1 (`xiphos_game0Live_to_game1Live_prob_le`) and Game 0 `H_FO(m*, pkh*)`
    decoupling (`game0Live_hfo_decouple_semiclassical_prob_le`,
    `game0Live_hfo_decouple_hidden_msg_prob_le`).
  - Live joint `(H_ct, H_pk)` collision projection (`xiphos_live_coll_proj_prob_le`), proved
    directly on the ancilla-compiled live `CompDom3` execution with exact query counts
    `A.qRO .H_ct + 2 * qD` and `A.qRO .H_pk + 2 * qD` (accounting for compute+uncompute ancilla
    queries from live `O_Dec^{U12}`).
  - Tight DFMS22 extraction disturbance on the `.H_FO` slice (`suffixFOQueryCount ≤ A.qRO .H_FO`),
    closing the `hq : ∀ r, qSuf r ≤ qFO` hypothesis of
    `sum_fo_extract_disturbance_le_gammaSpreadError`.
  - Exact single-round unqueried-`H_FO` valid-ciphertext bound (`≤ (Γ / 2 ^ m) * ‖ψ‖ ^ 2`,
    tightened from `2 * Γ / 2 ^ m` via `ValidCompState`).
  - Exact 3-case pointwise dichotomy (`live_decap_vs_sim_trichotomy`) reducing any live
    `O_Dec^{U12}(H, q) ≠ simDecapU12FromDB(D_FO, H, q)` disagreement to `(a)` `H_ct`/`H_pk`
    collision, `(b)` `unextractedValidCt` / `unpublishedDivForge`, or `(c)` explicit
    `MFfpNgWitness` + `dbHasRel (liftSliceRel emb3 ffpRel) D`.
  - Compressed-DB `M-FFP-NG` relation-hit bound (`compressed_mFfpNg_hit_prob_le`).
* **Explicit minimal residuals (`LiveClosureFoResidual`)**:
  - `hExtLive`: multi-round adaptive coupling of `probNoCollLive` to `probExtLive` across
    `unextractedValidCt`, `unpublishedDivForge`, `ε_ik`, `γ`-spreadness, and `aeadForge`.
  - `hFfpLive`: multi-round reduction from the compressed-DB `.ffpWitness` event probability
    (already reduced to `dbHasRel ffpRel D`) to standard-basis non-interactive
    `2 * (qD + 1) * mFfpNgAdvantage`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security Xiphos.QROM.Capstones
open scoped InnerProductSpace

-- Reuse `InteractiveQROM`'s local `Fintype` instances so `QState` aligns with `toInteractiveQAlg`.
attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-- An involutive basis permutation induces a unitary operator on `QState α`. -/
private theorem involUnitary_isUnitaryLC {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) : IsUnitary (involUnitary f) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun _ => rfl

/-- Extract a total table `X → BitVec m` from `DB X m`, defaulting `none` entries to `0#m`. -/
def dbToTable {X : Type*} {m : ℕ} (D : DB X m) : X → BitVec m :=
  fun x => (D x).getD (0#m)

/-- On a total database `fun x => some (H x)`, `dbToTable` recovers `H` identically. -/
@[simp] theorem dbToTable_some {X : Type*} {m : ℕ} (H : X → BitVec m) :
    dbToTable (fun x => some (H x)) = H := rfl

/-- Predicate stating that `D : DB X m` is total (`∀ x, (D x).isSome`). -/
def IsTotalDB {X : Type*} {m : ℕ} (D : DB X m) : Prop :=
  ∀ x : X, (D x).isSome

/-- `IsTotalDB D` is decidable when `X` is finite. -/
instance instDecidablePredIsTotalDB {X : Type*} [Fintype X] {m : ℕ} :
    DecidablePred (IsTotalDB (X := X) (m := m)) :=
  fun _ => Fintype.decidableForallFintype

/-- `decompAllLift m` is an involution on `QState (X × BitVec m × Z × DB X m)`. -/
theorem decompAllLift_apply_self {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompAllLift m (decompAllLift m ψ) = ψ := by
  ext ⟨x, y, z, D⟩
  simpa [decompAllLift_apply, decompAll_apply] using
    congrArg (· D) (decompAll_apply_self (X := X) m (WithLp.toLp 2 fun D' => ψ (x, y, z, D')))

/-- `decompAllLift m` is self-adjoint. -/
theorem decompAllLift_selfAdjoint {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ)
    (ψ φ : QState (X × BitVec m × Z × DB X m)) :
    ⟪decompAllLift m ψ, φ⟫_ℂ = ⟪ψ, decompAllLift m φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  simpa [QState.inner_eq_sum, decompAllLift_apply, decompAll_apply] using
    decompAll_selfAdjoint (X := X) m (WithLp.toLp 2 fun D => ψ (x, y, z, D))
      (WithLp.toLp 2 fun D => φ (x, y, z, D))

/-- Coordinate-level decompression operator on a subset of coordinates `S : X → Prop`. -/
noncomputable def decompSubsetLift {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (S : X → Prop) [DecidablePred S] :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    ∑ D' : DB X m,
      (if ∀ x : X, ¬ S x → D' x = t.2.2.2 x then
        ∏ x ∈ Finset.univ.filter S, stdDecompMat m (t.2.2.2 x) (D' x)
       else 0) * ψ (t.1, t.2.1, t.2.2.1, D')
  map_add' ψ φ := by ext ⟨a, b, z, D⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by ext ⟨a, b, z, D⟩; simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate formula for `decompSubsetLift m S`. -/
theorem decompSubsetLift_apply {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (S : X → Prop) [DecidablePred S]
    (ψ : QState (X × BitVec m × Z × DB X m)) (a : X) (b : BitVec m) (z : Z) (D : DB X m) :
    decompSubsetLift m S ψ (a, b, z, D) =
      ∑ D' : DB X m,
        (if ∀ x : X, ¬ S x → D' x = D x then
          ∏ x ∈ Finset.univ.filter S, stdDecompMat m (D x) (D' x)
         else 0) * ψ (a, b, z, D') := rfl

private theorem decompSubset_kernel_symm {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (S : X → Prop) [DecidablePred S] (D₁ D₂ : DB X m) :
    (if ∀ x : X, ¬ S x → D₂ x = D₁ x then
      ∏ x ∈ Finset.univ.filter S, stdDecompMat m (D₁ x) (D₂ x) else 0) =
    (if ∀ x : X, ¬ S x → D₁ x = D₂ x then
      ∏ x ∈ Finset.univ.filter S, stdDecompMat m (D₂ x) (D₁ x) else 0) := by
  have hiff : (∀ x, ¬ S x → D₂ x = D₁ x) ↔ (∀ x, ¬ S x → D₁ x = D₂ x) :=
    ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩
  by_cases h : ∀ x, ¬ S x → D₂ x = D₁ x
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    exact Finset.prod_congr rfl fun x _ => stdDecompMat_symm m _ _
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

private theorem decompSubset_kernel_real {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (S : X → Prop) [DecidablePred S] (D₁ D₂ : DB X m) :
    starRingEnd ℂ (if ∀ x : X, ¬ S x → D₂ x = D₁ x then
      ∏ x ∈ Finset.univ.filter S, stdDecompMat m (D₁ x) (D₂ x) else 0) =
    (if ∀ x : X, ¬ S x → D₂ x = D₁ x then
      ∏ x ∈ Finset.univ.filter S, stdDecompMat m (D₁ x) (D₂ x) else 0) := by
  split_ifs
  · simp [map_prod, star_stdDecompMat]
  · simp

private def dbPartitionEquiv {X : Type*} [DecidableEq X] (m : ℕ)
    (S : X → Prop) [DecidablePred S] :
    DB X m ≃ ({x : X // S x} → Option (BitVec m)) × ({x : X // ¬ S x} → Option (BitVec m)) where
  toFun D := (fun u => D u.1, fun v => D v.1)
  invFun p x := if h : S x then p.1 ⟨x, h⟩ else p.2 ⟨x, h⟩
  left_inv D := funext fun x => by by_cases h : S x <;> simp [h]
  right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun u => by simp [u.2]) (funext fun v => by simp [v.2])

private theorem decompSubsetLift_apply_merge {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (S : X → Prop) [DecidablePred S] (ψ : QState (X × BitVec m × Z × DB X m))
    (a : X) (b : BitVec m) (z : Z)
    (D_in : {x : X // S x} → Option (BitVec m))
    (D_out : {x : X // ¬ S x} → Option (BitVec m)) :
    decompSubsetLift m S ψ (a, b, z, (dbPartitionEquiv m S).symm (D_in, D_out)) =
      ∑ D'_in : {x : X // S x} → Option (BitVec m),
        (∏ u : {x : X // S x}, stdDecompMat m (D_in u) (D'_in u)) *
          ψ (a, b, z, (dbPartitionEquiv m S).symm (D'_in, D_out)) := by
  rw [decompSubsetLift_apply]
  have hre : (∑ D' : DB X m,
      (if ∀ x : X, ¬ S x → D' x = (dbPartitionEquiv m S).symm (D_in, D_out) x then
        ∏ x ∈ Finset.univ.filter S,
          stdDecompMat m ((dbPartitionEquiv m S).symm (D_in, D_out) x) (D' x)
       else 0) * ψ (a, b, z, D')) =
    ∑ p : ({x : X // S x} → Option (BitVec m)) × ({x : X // ¬ S x} → Option (BitVec m)),
      (if ∀ x : X, ¬ S x → (dbPartitionEquiv m S).symm p x =
          (dbPartitionEquiv m S).symm (D_in, D_out) x then
        ∏ x ∈ Finset.univ.filter S,
          stdDecompMat m ((dbPartitionEquiv m S).symm (D_in, D_out) x)
                         ((dbPartitionEquiv m S).symm p x)
       else 0) * ψ (a, b, z, (dbPartitionEquiv m S).symm p) :=
    (Fintype.sum_equiv (dbPartitionEquiv m S).symm _ _ fun _ => rfl).symm
  rw [hre, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun D'_in _ => ?_
  rw [Finset.sum_eq_single D_out]
  · have hcond : ∀ x : X, ¬ S x → (dbPartitionEquiv m S).symm (D'_in, D_out) x =
        (dbPartitionEquiv m S).symm (D_in, D_out) x := fun x hx => by
      simp [dbPartitionEquiv, hx]
    rw [ite_eq_left hcond]; congr 1
    exact Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun x hx => by simp [dbPartitionEquiv, (Finset.mem_filter.mp hx).2])
  · intro D'_out _ hne
    have hnot : ¬ ∀ x : X, ¬ S x → (dbPartitionEquiv m S).symm (D'_in, D'_out) x =
        (dbPartitionEquiv m S).symm (D_in, D_out) x := fun hall =>
      hne (funext fun v => by simpa [dbPartitionEquiv, v.2] using hall v.1 v.2)
    rw [ite_eq_right hnot, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `decompSubsetLift m S` is self-adjoint. -/
theorem decompSubsetLift_selfAdjoint {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (S : X → Prop) [DecidablePred S]
    (ψ φ : QState (X × BitVec m × Z × DB X m)) :
    ⟪decompSubsetLift m S ψ, φ⟫_ℂ = ⟪ψ, decompSubsetLift m S φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z _ => ?_
  simp only [decompSubsetLift_apply, map_sum, map_mul, decompSubset_kernel_real]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D' _ => Finset.sum_congr rfl fun D _ => ?_
  rw [decompSubset_kernel_symm]; ring

/-- `decompSubsetLift` depends only on the extensional predicate `S` (independent of `DecidablePred`). -/
theorem decompSubsetLift_congr {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    {S₁ S₂ : X → Prop} [DecidablePred S₁] [DecidablePred S₂] (h : ∀ x, S₁ x ↔ S₂ x)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompSubsetLift m S₁ ψ = decompSubsetLift m S₂ ψ := by
  ext ⟨a, b, z, D⟩
  simp only [decompSubsetLift_apply]
  refine Finset.sum_congr rfl fun D' _ => congrArg (· * _) ?_
  have hnot : (∀ x, ¬ S₁ x → D' x = D x) ↔ (∀ x, ¬ S₂ x → D' x = D x) :=
    ⟨fun H x hx => H x (mt (h x).mp hx), fun H x hx => H x (mt (h x).mpr hx)⟩
  have hfilt : Finset.univ.filter S₁ = Finset.univ.filter S₂ := by ext x; simp [h x]
  by_cases hc : ∀ x, ¬ S₁ x → D' x = D x
  · rw [ite_eq_left hc, ite_eq_left (hnot.mp hc), hfilt]
  · rw [ite_eq_right hc, ite_eq_right (mt hnot.mpr hc)]

private theorem prod_stdDecompMat_mul_self {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (f g : α → Option (BitVec m)) :
    (∑ h : α → Option (BitVec m),
      (∏ u : α, stdDecompMat m (f u) (h u)) * (∏ u : α, stdDecompMat m (h u) (g u))) =
      if f = g then (1 : ℂ) else 0 := by
  have hprod : ∀ h : α → Option (BitVec m),
      (∏ u : α, stdDecompMat m (f u) (h u)) * (∏ u : α, stdDecompMat m (h u) (g u)) =
        ∏ u : α, (stdDecompMat m (f u) (h u) * stdDecompMat m (h u) (g u)) := fun h =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun u d => stdDecompMat m (f u) d * stdDecompMat m d (g u))]
  have hcell : ∀ u : α, (∑ d : Option (BitVec m),
      stdDecompMat m (f u) d * stdDecompMat m d (g u)) = if f u = g u then (1 : ℂ) else 0 :=
    fun u => stdDecompMat_mul_self m (f u) (g u)
  simp_rw [hcell]
  by_cases heq : f = g
  · subst heq; simp
  · rw [ite_eq_right heq]
    have ⟨u, hu⟩ : ∃ u, f u ≠ g u := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

/-- `decompSubsetLift m S` is involutive. -/
theorem decompSubsetLift_apply_self {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (S : X → Prop) [DecidablePred S] (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompSubsetLift m S (decompSubsetLift m S ψ) = ψ := by
  ext ⟨a, b, z, D⟩
  obtain ⟨⟨D_in, D_out⟩, rfl⟩ := (dbPartitionEquiv m S).symm.surjective D
  let e := dbPartitionEquiv m S
  let f : ({x : X // S x} → Option (BitVec m)) → ℂ :=
    fun D_in' => ψ (a, b, z, e.symm (D_in', D_out))
  have hm : ∀ (g : QState (X × BitVec m × Z × DB X m)) (u : {x : X // S x} → Option (BitVec m)),
      decompSubsetLift m S g (a, b, z, e.symm (u, D_out)) =
        ∑ v : {x : X // S x} → Option (BitVec m),
          (∏ x : {x : X // S x}, stdDecompMat m (u x) (v x)) * g (a, b, z, e.symm (v, D_out)) :=
    fun g u => decompSubsetLift_apply_merge m S g a b z u D_out
  rw [hm (decompSubsetLift m S ψ) D_in]
  have hrw : (∑ v : {x : X // S x} → Option (BitVec m),
        (∏ x : {x : X // S x}, stdDecompMat m (D_in x) (v x)) *
          decompSubsetLift m S ψ (a, b, z, e.symm (v, D_out))) =
      ∑ v : {x : X // S x} → Option (BitVec m),
        (∏ x : {x : X // S x}, stdDecompMat m (D_in x) (v x)) *
          ∑ w : {x : X // S x} → Option (BitVec m),
            (∏ x : {x : X // S x}, stdDecompMat m (v x) (w x)) * f w :=
    Finset.sum_congr rfl fun v _ => congrArg _ (hm ψ v)
  rw [hrw]
  calc ∑ v : {x : X // S x} → Option (BitVec m),
        (∏ x, stdDecompMat m (D_in x) (v x)) * ∑ w, (∏ x, stdDecompMat m (v x) (w x)) * f w
      = ∑ w : {x : X // S x} → Option (BitVec m),
          (∑ v : {x : X // S x} → Option (BitVec m),
            (∏ x, stdDecompMat m (D_in x) (v x)) * (∏ x, stdDecompMat m (v x) (w x))) * f w := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ w : {x : X // S x} → Option (BitVec m), (if D_in = w then (1 : ℂ) else 0) * f w :=
        Finset.sum_congr rfl fun w _ => congrArg (· * f w) (prod_stdDecompMat_mul_self m D_in w)
    _ = f D_in := by
        rw [Finset.sum_eq_single D_in (fun _ _ h => by rw [ite_eq_right h.symm, zero_mul]) (by simp)]
        rw [ite_eq_left rfl, one_mul]

/-- `decompSubsetLift m S` is unitary. -/
theorem decompSubsetLift_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (S : X → Prop) [DecidablePred S] :
    IsUnitary (decompSubsetLift (X := X) (Z := Z) m S) := fun ψ φ => by
  rw [decompSubsetLift_selfAdjoint, decompSubsetLift_apply_self]

/-- **Composition rule for disjoint coordinate subsets.** -/
theorem decompSubsetLift_comp_disjoint {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (S₁ S₂ : X → Prop) [DecidablePred S₁] [DecidablePred S₂]
    (hdisj : ∀ x, ¬ (S₁ x ∧ S₂ x))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompSubsetLift m S₁ (decompSubsetLift m S₂ ψ) =
      decompSubsetLift m (fun x => S₁ x ∨ S₂ x) ψ := by
  ext ⟨a, b, z, D⟩
  simp only [decompSubsetLift_apply]
  have hterm :
      (∑ D' : DB X m, (if ∀ x : X, ¬ S₁ x → D' x = D x then
            ∏ x ∈ Finset.univ.filter S₁, stdDecompMat m (D x) (D' x) else 0) *
          ∑ D'' : DB X m, (if ∀ x : X, ¬ S₂ x → D'' x = D' x then
            ∏ x ∈ Finset.univ.filter S₂, stdDecompMat m (D' x) (D'' x) else 0) *
            ψ (a, b, z, D'')) =
      ∑ D'' : DB X m, (∑ D' : DB X m,
        (if ∀ x : X, ¬ S₁ x → D' x = D x then
          ∏ x ∈ Finset.univ.filter S₁, stdDecompMat m (D x) (D' x) else 0) *
        (if ∀ x : X, ¬ S₂ x → D'' x = D' x then
          ∏ x ∈ Finset.univ.filter S₂, stdDecompMat m (D' x) (D'' x) else 0)) *
        ψ (a, b, z, D'') := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D'' _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun D' _ => by ring
  rw [hterm]
  refine Finset.sum_congr rfl fun D'' _ => congrArg (· * _) ?_
  by_cases hboth : ∀ x, ¬ (S₁ x ∨ S₂ x) → D'' x = D x
  · rw [ite_eq_left hboth]
    let Dmid : DB X m := fun x => if S₁ x then D'' x else D x
    have hfu : Finset.univ.filter (fun x => S₁ x ∨ S₂ x) =
        Finset.univ.filter S₁ ∪ Finset.univ.filter S₂ := by ext x; simp
    have hfd : Disjoint (Finset.univ.filter S₁) (Finset.univ.filter S₂) :=
      Finset.disjoint_filter.mpr fun x _ hs1 hs2 => hdisj x ⟨hs1, hs2⟩
    have h1' : ∀ x, ¬ S₁ x → Dmid x = D x := fun x hx => ite_eq_right hx
    have h2' : ∀ x, ¬ S₂ x → D'' x = Dmid x := fun x hx => by
      by_cases hs1 : S₁ x
      · rw [show Dmid x = D'' x from ite_eq_left hs1]
      · rw [show Dmid x = D x from ite_eq_right hs1]; exact hboth x (not_or.mpr ⟨hs1, hx⟩)
    rw [Finset.sum_eq_single Dmid]
    · rw [ite_eq_left h1', ite_eq_left h2', hfu, Finset.prod_union hfd]
      congr 1
      · exact Finset.prod_congr rfl fun x hx => by
          rw [show Dmid x = D'' x from ite_eq_left (Finset.mem_filter.mp hx).2]
      · exact Finset.prod_congr rfl fun x hx => by
          have hs2 : S₂ x := (Finset.mem_filter.mp hx).2
          have hs1 : ¬ S₁ x := fun h => hdisj x ⟨h, hs2⟩
          rw [show Dmid x = D x from ite_eq_right hs1]
    · intro D' _ hne
      by_cases h1 : ∀ x, ¬ S₁ x → D' x = D x
      · by_cases h2 : ∀ x, ¬ S₂ x → D'' x = D' x
        · exfalso; apply hne; funext x
          by_cases hs1 : S₁ x
          · have hs2 : ¬ S₂ x := fun h => hdisj x ⟨hs1, h⟩
            rw [show Dmid x = D'' x from ite_eq_left hs1]; exact (h2 x hs2).symm
          · rw [show Dmid x = D x from ite_eq_right hs1]; exact h1 x hs1
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hboth]
    refine Finset.sum_eq_zero fun D' _ => ?_
    by_cases h1 : ∀ x, ¬ S₁ x → D' x = D x
    · have hnot2 : ¬ ∀ x, ¬ S₂ x → D'' x = D' x := fun h2 => hboth fun x hx => by
        rw [not_or] at hx; exact (h2 x hx.2).trans (h1 x hx.1)
      rw [ite_eq_right hnot2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `decompSubsetLift m (fun _ => True)` equals `decompAllLift m`. -/
theorem decompSubsetLift_univ_eq {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompSubsetLift m (fun _ => True) ψ = decompAllLift m ψ := by
  ext ⟨a, b, z, D⟩; simp [decompSubsetLift_apply, decompAllLift_apply]

/-! ## Section 1: Valid compressed-oracle states & exact unqueried decompression bounds -/

/-- A compressed-oracle state is **valid** when its standard-basis decompression
`decompAllLift m ψ` is supported exclusively on total databases (`∀ x, (D x).isSome`). -/
def ValidCompState {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (ψ : QState (X × BitVec m × Z × DB X m)) : Prop :=
  ∀ a b z D, ¬ IsTotalDB D → decompAllLift m ψ (a, b, z, D) = 0

/-- `compInitState A` satisfies `ValidCompState`. -/
theorem validCompState_compInitState {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) : ValidCompState (compInitState A) := by
  intro a b z D hntot
  have hinit : decompAllLift m (compInitState A) (a, b, z, D) =
      A.initState (a, b, z) * decompAll m (QState.basis (emptyDB X m)) D := by
    rw [decompAllLift_apply, decompAll_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D' _ => by simp [compInitState, tensorDB_apply]; ring
  rw [hinit, decompAll_emptyDB_apply]
  have hnot : ¬ ∀ x : X, (D x).isSome := hntot
  simp [hnot]

/-- `compO m` preserves `ValidCompState`. -/
theorem validCompState_compO {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : ValidCompState ψ) :
    ValidCompState (compO m ψ) := by
  intro a b z D hntot
  rw [decompAllLift_compO]
  change (match D a with
    | none => decompAllLift m ψ (a, b, z, D)
    | some v => decompAllLift m ψ (a, b ^^^ v, z, D)) = 0
  cases D a <;> exact hψ a _ z D hntot

/-- `liftAdvOp U` preserves `ValidCompState`. -/
theorem validCompState_liftAdvOp {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : ValidCompState ψ) :
    ValidCompState (liftAdvOp U ψ) := by
  intro a b z D hntot
  rw [liftAdvOp_comm_decompAllLift, liftAdvOp_apply,
    show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
      decompAllLift m ψ (s.1, s.2.1, s.2.2, D)) = 0 by
      ext ⟨x', y', z'⟩; exact hψ x' y' z' D hntot, map_zero]
  rfl

/-- Exact single-coordinate decompression identity on valid states: if `stdDecompLocal m φ none = 0`,
then `stdDecompLocal m φ (some y) = φ (some y) + (1 / √(2 ^ m)) * φ none`. -/
theorem stdDecompLocal_of_decomp_none_zero {m : ℕ} {φ : QState (Option (BitVec m))}
    (hnone : stdDecompLocal m φ none = 0) :
    ∀ y : BitVec m, stdDecompLocal m φ (some y) =
      φ (some y) + ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none := by
  have hsum : ∑ y' : BitVec m, φ (some y') = 0 := by
    rw [stdDecompLocal_apply_none] at hnone
    have hc : ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (one_div_pos.mpr (sqrt_two_pow_pos m))
    exact (mul_eq_zero.mp hnone).resolve_left hc
  intro y
  rw [stdDecompLocal_apply_some, hsum]
  ring

/-- **Exact valid-state unqueried relation bound (single coordinate).**
If `stdDecompLocal m φ none = 0` and `φ (some y) = 0` for all `y ∈ T`, then measuring
`subsetProj T` after `stdDecompLocal m` yields probability at most `(|T| / 2 ^ m) * ‖φ‖ ^ 2`. -/
theorem norm_sq_subsetProj_stdDecompLocal_of_valid_disj {m : ℕ} (T : Finset (BitVec m))
    {φ : QState (Option (BitVec m))}
    (hnone : stdDecompLocal m φ none = 0) (hdisj : ∀ y ∈ T, φ (some y) = 0) :
    ‖subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤
      ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  rw [QState.norm_sq_eq, Fintype.sum_option]
  simp only [subsetProj_apply_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, subsetProj_apply_some]
  have hterm : ∀ y : BitVec m,
      ‖if y ∈ T then stdDecompLocal m φ (some y) else 0‖ ^ 2 =
        if y ∈ T then (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2 else 0 := fun y => by
    by_cases hy : y ∈ T
    · simp only [hy, ↓reduceIte]
      rw [stdDecompLocal_of_decomp_none_zero hnone y, hdisj y hy, zero_add, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)),
        div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hnone_le : ‖φ none‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun y : BitVec m => ‖φ (some y)‖ ^ 2)
      fun _ _ => sq_nonneg _]
  calc (T.card : ℝ) * (1 / (2 ^ m : ℝ) * ‖φ none‖ ^ 2)
      = ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2 := by ring
    _ ≤ ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by gcongr

/-- **General unqueried relation bound (single coordinate, no `ValidCompState` required).**
If `φ (some y) = 0` for all `y ∈ T`, then
`‖subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤ 2 * (|T| / 2 ^ m) * ‖φ‖ ^ 2`. -/
theorem norm_sq_subsetProj_stdDecompLocal_of_disj {m : ℕ} (T : Finset (BitVec m))
    {φ : QState (Option (BitVec m))} (hdisj : ∀ y ∈ T, φ (some y) = 0) :
    ‖subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤
      2 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  set c : ℂ := -((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, φ (some y')) +
    ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none
  have hcs : ‖∑ y' : BitVec m, φ (some y')‖ ^ 2 ≤
      (2 ^ m : ℝ) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 := by
    have h1 := norm_sum_le (Finset.univ : Finset (BitVec m)) (fun y' => φ (some y'))
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitVec m)))
      (f := fun y' => ‖φ (some y')‖)
    simp only [Finset.card_univ, card_bitVec, Nat.cast_pow, Nat.cast_ofNat] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hc_sq : ‖c‖ ^ 2 ≤ (2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
    have ht1 : ‖-((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, φ (some y'))‖ ^ 2 ≤
        (1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 := by
      rw [norm_mul, norm_neg, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hpos)]
      calc (1 / (2 ^ m : ℝ)) ^ 2 * ‖∑ y' : BitVec m, φ (some y')‖ ^ 2
          ≤ (1 / (2 ^ m : ℝ)) ^ 2 * ((2 ^ m : ℝ) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2) := by
            gcongr
        _ = (1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 := by
            field_simp [ne_of_gt hpos]
    have ht2 : ‖((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none‖ ^ 2 =
        (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)),
        div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
    have hadd : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v => by
      have := norm_add_le u v
      nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]
    have hns := QState.norm_sq_eq φ
    rw [Fintype.sum_option] at hns
    calc ‖c‖ ^ 2 ≤ 2 * (‖-((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, φ (some y'))‖ ^ 2 +
          ‖((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none‖ ^ 2) := hadd _ _
      _ ≤ 2 * ((1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 +
          (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2) := by linarith
      _ = (2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by rw [hns]; ring
  rw [QState.norm_sq_eq, Fintype.sum_option]
  simp only [subsetProj_apply_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, subsetProj_apply_some]
  have hterm : ∀ y : BitVec m,
      ‖if y ∈ T then stdDecompLocal m φ (some y) else 0‖ ^ 2 =
        if y ∈ T then ‖c‖ ^ 2 else 0 := fun y => by
    by_cases hy : y ∈ T
    · simp only [hy, ↓reduceIte]
      rw [stdDecompLocal_apply_some, hdisj y hy, zero_sub]
      simp [c]
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  calc (T.card : ℝ) * ‖c‖ ^ 2
      ≤ (T.card : ℝ) * ((2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2) := by gcongr
    _ = 2 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by ring

/-- **Decompression consistency for populated entries.** For any single-coordinate state `φ`
supported on `some y`, applying `stdDecompLocal m` leaves `φ` at `some y` except for a squared
norm of at most `2 / 2 ^ m`. -/
theorem norm_sq_stdDecompLocal_disagree_some {m : ℕ} (y : BitVec m)
    {φ : QState (Option (BitVec m))} (hsupp : ∀ d : Option (BitVec m), d ≠ some y → φ d = 0) :
    ‖stdDecompLocal m φ - coordProj {d | d = some y} (stdDecompLocal m φ)‖ ^ 2 ≤
      (2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsum : ∑ y' : BitVec m, φ (some y') = φ (some y) := by
    rw [Finset.sum_eq_single y (fun y' _ hne => hsupp (some y') (by simp [hne])) (by simp)]
  have hnone : φ none = 0 := hsupp none (by simp)
  have hns : ‖φ‖ ^ 2 = ‖φ (some y)‖ ^ 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_option, hnone]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Finset.sum_eq_single y (fun y' _ hne => by rw [hsupp (some y') (by simp [hne])]; simp)
      (by simp)]
  rw [QState.norm_sq_eq, Fintype.sum_option]
  have hd_none : ‖(stdDecompLocal m φ - coordProj {d | d = some y} (stdDecompLocal m φ)) none‖ ^ 2 =
      (1 / (2 ^ m : ℝ)) * ‖φ (some y)‖ ^ 2 := by
    change ‖stdDecompLocal m φ none - 0‖ ^ 2 = _
    rw [sub_zero, stdDecompLocal_apply_none, hsum, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)),
      div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
  have hd_some : ∀ y' : BitVec m,
      ‖(stdDecompLocal m φ - coordProj {d | d = some y} (stdDecompLocal m φ)) (some y')‖ ^ 2 =
        if y' = y then 0 else (1 / (2 ^ m : ℝ)) ^ 2 * ‖φ (some y)‖ ^ 2 := fun y' => by
    rw [PiLp.sub_apply, coordProj_apply]
    by_cases h : y' = y
    · subst h; simp
    · simp only [Set.mem_ofPred_eq, Option.some.injEq, h, ↓reduceIte, sub_zero]
      rw [stdDecompLocal_apply_some, hsum, hnone, hsupp (some y') (by simp [h])]
      simp only [zero_sub, mul_zero, add_zero, norm_neg, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
  rw [hd_none]
  simp_rw [hd_some]
  have hcard : (∑ y' : BitVec m,
      if y' = y then (0 : ℝ) else (1 / (2 ^ m : ℝ)) ^ 2 * ‖φ (some y)‖ ^ 2) =
      ((2 ^ m : ℝ) - 1) * (1 / (2 ^ m : ℝ)) ^ 2 * ‖φ (some y)‖ ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ y)]
    simp only [↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun y' hy' => ite_eq_right (Finset.mem_erase.mp hy').1]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
      card_bitVec, nsmul_eq_mul]
    rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ m)]; push_cast; ring
  rw [hcard, hns]
  have hle : ((2 ^ m : ℝ) - 1) * (1 / (2 ^ m : ℝ)) ^ 2 ≤ 1 / (2 ^ m : ℝ) := by
    calc ((2 ^ m : ℝ) - 1) * (1 / (2 ^ m : ℝ)) ^ 2
        ≤ (2 ^ m : ℝ) * (1 / (2 ^ m : ℝ)) ^ 2 := by nlinarith [sq_nonneg (1 / (2 ^ m : ℝ))]
      _ = 1 / (2 ^ m : ℝ) := by field_simp [ne_of_gt hpos]
  have h2eq : (2 : ℝ) / (2 ^ m : ℝ) = 1 / (2 ^ m : ℝ) + 1 / (2 ^ m : ℝ) := by ring
  rw [h2eq]
  nlinarith [sq_nonneg ‖φ (some y)‖]

/-- **Dynamic unqueried slice-3 extraction bound (EXACT `Γ_R / 2 ^ m`, NO factor of 2).**
For any valid compressed-oracle state `ψ` on `CompDom3 D₁ D₂ D₃` with
`dbSliceRelProj (Sum.inr ∘ Sum.inr) R ψ = 0` and any coordinate selector
`target : (D₁ → BitVec m) → (D₂ → BitVec m) → Z → D₃` independent of slice `3`, the probability
that `decompAllLift m ψ` satisfies `R (target H₁ H₂ z) (H₃ (target H₁ H₂ z))` is at most
`(Γ_R / 2 ^ m) * ‖ψ‖ ^ 2`. -/
theorem decompAllLift_slice3_dynamic_rel_prob_le {D₁ D₂ D₃ Z : Type}
    [Fintype D₁] [DecidableEq D₁] [Fintype D₂] [DecidableEq D₂]
    [Fintype D₃] [DecidableEq D₃] [Fintype Z] {m : ℕ}
    (R : D₃ → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : D₃, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (target : (D₁ → BitVec m) → (D₂ → BitVec m) → Z → D₃)
    {ψ : QState (CompDom3 D₁ D₂ D₃ × BitVec m × Z × DB (CompDom3 D₁ D₂ D₃) m)}
    (hvalid : ValidCompState ψ)
    (hnoRel : dbSliceRelProj (Z := Z) (Sum.inr ∘ Sum.inr) R ψ = 0) :
    let badPred : (CompDom3 D₁ D₂ D₃ × BitVec m × Z × DB (CompDom3 D₁ D₂ D₃) m) → Prop :=
      fun t =>
        let H := dbToTable t.2.2.2
        let x₀ := target (fun x => H (Sum.inl x)) (fun x => H (Sum.inr (Sum.inl x))) t.2.2.1
        R x₀ (H (Sum.inr (Sum.inr x₀)))
    haveI : DecidablePred badPred := fun _ => inferInstance
    measProb (coordProj {t | badPred t}) (decompAllLift m ψ) ≤
      ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
  intro badPred
  let X := CompDom3 D₁ D₂ D₃
  let emb3 : D₃ → X := Sum.inr ∘ Sum.inr
  let isS12 : X → Prop := fun x => match x with | .inl _ => True | .inr (.inl _) => True | _ => False
  let : DecidablePred isS12 := fun x => by cases x with | inl _ => exact isTrue trivial | inr y => cases y with | inl _ => exact isTrue trivial | inr _ => exact isFalse id
  let isS3 : X → Prop := fun x => match x with | .inr (.inr _) => True | _ => False
  let : DecidablePred isS3 := fun x => by cases x with | inl _ => exact isFalse id | inr y => cases y with | inl _ => exact isFalse id | inr _ => exact isTrue trivial
  let ψ12 := decompSubsetLift m isS12 ψ
  let φ := decompAllLift m ψ
  have hfactor : ∀ (x₀ : D₃),
      φ = decompSubsetLift m (fun x => x = emb3 x₀)
            (decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12) := fun x₀ => by
    have hdisj1 : ∀ x : X, ¬ ((x = emb3 x₀) ∧ (isS3 x ∧ x ≠ emb3 x₀)) :=
      fun _ ⟨h1, _, h2⟩ => h2 h1
    have hdisj2 : ∀ x : X, ¬ ((x = emb3 x₀ ∨ (isS3 x ∧ x ≠ emb3 x₀)) ∧ isS12 x) := by
      rintro x ⟨h1 | ⟨h1, _⟩, h2⟩
      · subst h1; exact False.elim h2
      · rcases x with _ | (_ | _) <;> simp [isS3, isS12] at h1 h2
    have hfull : ∀ x : X, ((x = emb3 x₀ ∨ (isS3 x ∧ x ≠ emb3 x₀)) ∨ isS12 x) ↔ True := by
      intro x; constructor
      · intro _; trivial
      · intro _; rcases x with _ | (_ | x₃)
        · exact Or.inr trivial
        · exact Or.inr trivial
        · by_cases hx : (Sum.inr (Sum.inr x₃) : X) = emb3 x₀
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr ⟨trivial, hx⟩)
    rw [decompSubsetLift_comp_disjoint m _ _ hdisj1,
      decompSubsetLift_comp_disjoint m _ _ hdisj2,
      decompSubsetLift_congr m hfull, decompSubsetLift_univ_eq]
  -- `ψ12` still satisfies `dbSliceRelProj emb3 R ψ12 = 0` because `isS12` is disjoint from `emb3`.
  have hnoRel12 : dbSliceRelProj (Z := Z) emb3 R ψ12 = 0 := by
    ext ⟨a, b, z, D⟩
    by_cases hrel : dbHasRel (liftSliceRel emb3 R) D
    · change (if dbHasRel (liftSliceRel emb3 R) D then decompSubsetLift m isS12 ψ (a, b, z, D)
        else 0) = 0
      rw [ite_eq_left hrel, decompSubsetLift_apply]
      refine Finset.sum_eq_zero fun D' _ => ?_
      by_cases hagree : ∀ x, ¬ isS12 x → D' x = D x
      · rcases hrel with ⟨_, y, hy, x₃, rfl, hR⟩
        have hD' : D' (emb3 x₃) = some y := (hagree (emb3 x₃) (by simp [isS12, emb3])).trans hy
        have hrel' : dbHasRel (liftSliceRel emb3 R) D' := ⟨emb3 x₃, y, hD', x₃, rfl, hR⟩
        have h0 := congrArg (· (a, b, z, D')) hnoRel
        change (if dbHasRel (liftSliceRel emb3 R) D' then ψ (a, b, z, D') else 0) = 0 at h0
        simp [ite_eq_left hrel' |>.symm.trans h0]
      · simp [hagree]
    · change (if dbHasRel (liftSliceRel emb3 R) D then _ else 0) = 0; simp [hrel]
  -- `dbTarget` reads only slices 1 and 2 (`isS12`).
  let dbTarget : Z → DB X m → D₃ := fun z D =>
    target (fun x => (D (Sum.inl x)).getD (0#m))
           (fun x => (D (Sum.inr (Sum.inl x))).getD (0#m)) z
  have hdbTarget_indep : ∀ z D₁' D₂', (∀ x, isS12 x → D₁' x = D₂' x) →
      dbTarget z D₁' = dbTarget z D₂' := fun z D₁' D₂' hag => by
    dsimp only [dbTarget]
    have h1 : ∀ x : D₁, D₁' (Sum.inl x) = D₂' (Sum.inl x) := fun x => hag _ trivial
    have h2 : ∀ x : D₂, D₁' (Sum.inr (Sum.inl x)) = D₂' (Sum.inr (Sum.inl x)) :=
      fun x => hag _ trivial
    simp_rw [h1, h2]
  have hpoint : ∀ a b z D,
      (if badPred (a, b, z, D) then ‖φ (a, b, z, D)‖ ^ 2 else 0) =
        ∑ x₀ : D₃,
          if dbTarget z D = x₀ ∧ inSubsetOpt (Finset.univ.filter (R x₀)) (D (emb3 x₀))
          then ‖φ (a, b, z, D)‖ ^ 2 else 0 := fun a b z D => by
    rw [Finset.sum_eq_single (dbTarget z D)]
    · by_cases htot : IsTotalDB D
      · rcases Option.isSome_iff_exists.mp (htot (emb3 (dbTarget z D))) with ⟨y, hy⟩
        have hbp : badPred (a, b, z, D) ↔ R (dbTarget z D) y := by
          change R (dbTarget z D) ((D (emb3 (dbTarget z D))).getD (0#m)) ↔ R (dbTarget z D) y
          rw [hy]; rfl
        have hin : inSubsetOpt (Finset.univ.filter (R (dbTarget z D)))
            (D (emb3 (dbTarget z D))) ↔ R (dbTarget z D) y := by simp [hy, inSubsetOpt]
        simp [hbp, hin]
      · simp [φ, hvalid a b z D htot]
    · intro x₀ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite the LHS sum by swapping `x₀` outward and splitting `D` at `emb3 x₀`.
  unfold measProb; rw [norm_sq_coordProj]
  calc ∑ t : X × BitVec m × Z × DB X m, (if badPred t then ‖φ t‖ ^ 2 else 0)
      = ∑ x₀ : D₃, ∑ a, ∑ b, ∑ z, ∑ D_rest : DBRest X m (emb3 x₀),
          if dbTarget z (dbMerge (emb3 x₀) D_rest none) = x₀ then
            ‖subsetProj (Finset.univ.filter (R x₀))
              (WithLp.toLp 2 fun d => φ (a, b, z, dbMerge (emb3 x₀) D_rest d))‖ ^ 2
          else 0 := by
        rw [Fintype.sum_prod_type]
        calc ∑ a, ∑ p : BitVec m × Z × DB X m, (if badPred (a, p) then ‖φ (a, p)‖ ^ 2 else 0)
            = ∑ a, ∑ b, ∑ z, ∑ D, ∑ x₀ : D₃,
                if dbTarget z D = x₀ ∧ inSubsetOpt (Finset.univ.filter (R x₀)) (D (emb3 x₀))
                then ‖φ (a, b, z, D)‖ ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z _ => ?_
              exact Finset.sum_congr rfl fun D _ => hpoint a b z D
          _ = _ := by
              conv_lhs => arg 2; ext a; arg 2; ext b; arg 2; ext z; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
              rw [← Fintype.sum_equiv (dbSplitEquiv m (emb3 x₀)).symm
                (fun p : DBRest X m (emb3 x₀) × Option (BitVec m) =>
                  if dbTarget z (dbMerge (emb3 x₀) p.1 p.2) = x₀ ∧
                      inSubsetOpt (Finset.univ.filter (R x₀)) (dbMerge (emb3 x₀) p.1 p.2 (emb3 x₀))
                  then ‖φ (a, b, z, dbMerge (emb3 x₀) p.1 p.2)‖ ^ 2 else 0)
                (fun D =>
                  if dbTarget z D = x₀ ∧ inSubsetOpt (Finset.univ.filter (R x₀)) (D (emb3 x₀))
                  then ‖φ (a, b, z, D)‖ ^ 2 else 0)
                (fun _ => rfl), Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun D_rest _ => ?_
              simp_rw [dbMerge_self]
              have hne_s12 : ∀ x, isS12 x → x ≠ emb3 x₀ := by
                intro x hx
                rcases x with _ | (_ | _)
                · intro h; cases h
                · intro h; cases h
                · exact False.elim hx
              by_cases ht : dbTarget z (dbMerge (emb3 x₀) D_rest none) = x₀
              · rw [ite_eq_left ht, QState.norm_sq_eq]
                refine Finset.sum_congr rfl fun d _ => ?_
                have htd : dbTarget z (dbMerge (emb3 x₀) D_rest d) = x₀ :=
                  (hdbTarget_indep z _ _ fun x hx => by
                    have hne := hne_s12 x hx
                    rw [dbMerge_ne hne, dbMerge_ne hne]).trans ht
                change (if dbTarget z (dbMerge (emb3 x₀) D_rest d) = x₀ ∧
                    inSubsetOpt (Finset.univ.filter (R x₀)) d
                  then ‖φ (a, b, z, dbMerge (emb3 x₀) D_rest d)‖ ^ 2 else 0) =
                  ‖if inSubsetOpt (Finset.univ.filter (R x₀)) d
                    then φ (a, b, z, dbMerge (emb3 x₀) D_rest d) else 0‖ ^ 2
                by_cases hd : inSubsetOpt (Finset.univ.filter (R x₀)) d <;> simp [htd, hd]
              · rw [ite_eq_right ht]; exact Finset.sum_eq_zero fun d _ => by
                  have htd : dbTarget z (dbMerge (emb3 x₀) D_rest d) ≠ x₀ := fun h =>
                    ht ((hdbTarget_indep z _ _ fun x hx => by
                      have hne := hne_s12 x hx
                      rw [dbMerge_ne hne, dbMerge_ne hne]).trans h)
                  simp [htd]
    _ ≤ ∑ x₀ : D₃, ∑ a, ∑ b, ∑ z, ∑ D_rest : DBRest X m (emb3 x₀),
          if dbTarget z (dbMerge (emb3 x₀) D_rest none) = x₀ then
            ((Γ_R : ℝ) / (2 ^ m : ℝ)) *
              ‖(WithLp.toLp 2 fun d =>
                decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12
                  (a, b, z, dbMerge (emb3 x₀) D_rest d) : QState (Option (BitVec m)))‖ ^ 2
          else 0 := by
        refine Finset.sum_le_sum fun x₀ _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun z _ =>
            Finset.sum_le_sum fun D_rest _ => ?_
        split_ifs with ht
        · let η := decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12
          let χ : QState (Option (BitVec m)) :=
            WithLp.toLp 2 fun d => η (a, b, z, dbMerge (emb3 x₀) D_rest d)
          have hfib_eq : (WithLp.toLp 2 fun d => φ (a, b, z, dbMerge (emb3 x₀) D_rest d)) =
              stdDecompLocal m χ := by
            ext d
            change φ (a, b, z, dbMerge (emb3 x₀) D_rest d) = _
            rw [hfactor x₀, decompSubsetLift_apply, stdDecompLocal_apply]
            rw [← Fintype.sum_equiv (dbSplitEquiv m (emb3 x₀)).symm
              (fun p : DBRest X m (emb3 x₀) × Option (BitVec m) =>
                (if ∀ x, x ≠ emb3 x₀ → dbMerge (emb3 x₀) p.1 p.2 x =
                    dbMerge (emb3 x₀) D_rest d x then
                  ∏ x ∈ Finset.univ.filter (fun x : X => x = emb3 x₀),
                    stdDecompMat m (dbMerge (emb3 x₀) D_rest d x) (dbMerge (emb3 x₀) p.1 p.2 x)
                 else 0) * η (a, b, z, dbMerge (emb3 x₀) p.1 p.2))
              (fun D' =>
                (if ∀ x, ¬ (x = emb3 x₀) → D' x = dbMerge (emb3 x₀) D_rest d x then
                  ∏ x ∈ Finset.univ.filter (fun x : X => x = emb3 x₀),
                    stdDecompMat m (dbMerge (emb3 x₀) D_rest d x) (D' x)
                 else 0) * η (a, b, z, D'))
              (fun _ => rfl), Fintype.sum_prod_type]
            rw [Finset.sum_eq_single D_rest]
            · refine Finset.sum_congr rfl fun d' _ => ?_
              have hcond : ∀ x, x ≠ emb3 x₀ → dbMerge (emb3 x₀) D_rest d' x =
                  dbMerge (emb3 x₀) D_rest d x := fun x hx => by simp [dbMerge_ne hx]
              rw [ite_eq_left hcond, show Finset.univ.filter (fun x : X => x = emb3 x₀) = {emb3 x₀} by
                ext x; simp, Finset.prod_singleton, dbMerge_self, dbMerge_self]
            · intro D'_rest _ hne
              refine Finset.sum_eq_zero fun d' _ => ?_
              have hnot : ¬ ∀ x, x ≠ emb3 x₀ → dbMerge (emb3 x₀) D'_rest d' x =
                  dbMerge (emb3 x₀) D_rest d x := fun hall =>
                hne (funext fun u => by simpa [dbMerge_ne u.2] using hall u.1 u.2)
              simp [hnot]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hfib_eq]
          have hnone0 : stdDecompLocal m χ none = 0 := by
            rw [← congrArg (· none) hfib_eq]
            exact hvalid a b z (dbMerge (emb3 x₀) D_rest none) fun hall => by
              have := hall (emb3 x₀); simp [dbMerge_self] at this
          have hdisj : ∀ y ∈ Finset.univ.filter (R x₀), χ (some y) = 0 := by
            intro y hy
            have hRy : R x₀ y := (Finset.mem_filter.mp hy).2
            change decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12
              (a, b, z, dbMerge (emb3 x₀) D_rest (some y)) = 0
            rw [decompSubsetLift_apply]
            refine Finset.sum_eq_zero fun D' _ => ?_
            by_cases hag : ∀ x, ¬ (isS3 x ∧ x ≠ emb3 x₀) → D' x = dbMerge (emb3 x₀) D_rest (some y) x
            · have hD' : D' (emb3 x₀) = some y := by
                simpa [dbMerge_self] using hag (emb3 x₀) (fun ⟨_, h⟩ => h rfl)
              have hrel : dbHasRel (liftSliceRel emb3 R) D' := ⟨emb3 x₀, y, hD', x₀, rfl, hRy⟩
              have h0 := congrArg (· (a, b, z, D')) hnoRel12
              change (if dbHasRel (liftSliceRel emb3 R) D' then ψ12 (a, b, z, D') else 0) = 0 at h0
              rw [ite_eq_left hrel] at h0; rw [h0, mul_zero]
            · rw [ite_eq_right hag, zero_mul]
          exact (norm_sq_subsetProj_stdDecompLocal_of_valid_disj
            (Finset.univ.filter (R x₀)) hnone0 hdisj).trans (by
              have : ((Finset.univ.filter (R x₀)).card : ℝ) ≤ (Γ_R : ℝ) :=
                Nat.cast_le.mpr (hΓ x₀)
              gcongr)
        · exact le_rfl
    _ = ((Γ_R : ℝ) / (2 ^ m : ℝ)) *
          ∑ x₀ : D₃, ∑ a, ∑ b, ∑ z, ∑ D,
            if dbTarget z D = x₀ then
              ‖decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12 (a, b, z, D)‖ ^ 2
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        have hne_s12 : ∀ x, isS12 x → x ≠ emb3 x₀ := by
          intro x hx
          rcases x with _ | (_ | _)
          · intro h; cases h
          · intro h; cases h
          · exact False.elim hx
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Fintype.sum_equiv (dbSplitEquiv m (emb3 x₀)).symm
          (fun p : DBRest X m (emb3 x₀) × Option (BitVec m) =>
            if dbTarget z (dbMerge (emb3 x₀) p.1 p.2) = x₀ then
              ‖decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12
                (a, b, z, dbMerge (emb3 x₀) p.1 p.2)‖ ^ 2
            else 0)
          (fun D =>
            if dbTarget z D = x₀ then
              ‖decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12 (a, b, z, D)‖ ^ 2
            else 0)
          (fun _ => rfl), Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D_rest _ => ?_
        split_ifs with ht
        · rw [QState.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          have htd : dbTarget z (dbMerge (emb3 x₀) D_rest d) = x₀ :=
            (hdbTarget_indep z _ _ fun x hx => by
              have hne := hne_s12 x hx
              rw [dbMerge_ne hne, dbMerge_ne hne]).trans ht
          exact congrArg (((Γ_R : ℝ) / (2 ^ m : ℝ)) * ·)
            (by rw [ite_eq_left htd]) |>.symm
        · symm; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun d _ => ?_
          have htd : dbTarget z (dbMerge (emb3 x₀) D_rest d) ≠ x₀ := fun h =>
            ht ((hdbTarget_indep z _ _ fun x hx => by
              have hne := hne_s12 x hx
              rw [dbMerge_ne hne, dbMerge_ne hne]).trans h)
          rw [ite_eq_right htd, mul_zero]
    _ = ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
        congr 1
        have hparseval : ∀ x₀ : D₃,
            ∑ a, ∑ b, ∑ z, ∑ D,
              (if dbTarget z D = x₀ then
                ‖decompSubsetLift m (fun x => isS3 x ∧ x ≠ emb3 x₀) ψ12 (a, b, z, D)‖ ^ 2
               else 0) =
            ∑ a, ∑ b, ∑ z, ∑ D, if dbTarget z D = x₀ then ‖ψ12 (a, b, z, D)‖ ^ 2 else 0 := by
          intro x₀
          let Srest : X → Prop := fun x => isS3 x ∧ x ≠ emb3 x₀
          let P : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
            coordProj {t | dbTarget t.2.2.1 t.2.2.2 = x₀}
          have hcomm : P (decompSubsetLift m Srest ψ12) = decompSubsetLift m Srest (P ψ12) := by
            ext ⟨a, b, z, D⟩
            by_cases ht : dbTarget z D = x₀
            · change (if dbTarget z D = x₀ then decompSubsetLift m Srest ψ12 (a, b, z, D) else 0) = _
              rw [ite_eq_left ht, decompSubsetLift_apply, decompSubsetLift_apply]
              refine Finset.sum_congr rfl fun D' _ => ?_
              by_cases hag : ∀ x, ¬ Srest x → D' x = D x
              · have ht' : dbTarget z D' = x₀ := (hdbTarget_indep z D' D fun x hx =>
                  hag x fun ⟨h3, _⟩ => by rcases x with _ | (_ | _) <;> simp [isS12, isS3] at hx h3).trans ht
                change _ = _ * (if dbTarget z D' = x₀ then ψ12 (a, b, z, D') else 0)
                rw [ite_eq_left ht']
              · simp [hag]
            · change (if dbTarget z D = x₀ then _ else 0) = _
              rw [ite_eq_right ht, decompSubsetLift_apply]; symm
              refine Finset.sum_eq_zero fun D' _ => ?_
              by_cases hag : ∀ x, ¬ Srest x → D' x = D x
              · have ht' : dbTarget z D' ≠ x₀ := fun h => ht <|
                  (hdbTarget_indep z D D' fun x hx =>
                    (hag x fun ⟨h3, _⟩ => by rcases x with _ | (_ | _) <;> simp [isS12, isS3] at hx h3).symm).trans h
                change _ * (if dbTarget z D' = x₀ then ψ12 (a, b, z, D') else 0) = 0
                rw [ite_eq_right ht', mul_zero]
              · simp [hag]
          have hns : ‖P (decompSubsetLift m Srest ψ12)‖ ^ 2 = ‖P ψ12‖ ^ 2 := by
            rw [hcomm, (decompSubsetLift_isUnitary m Srest).norm_sq_eq]
          rw [norm_sq_coordProj, norm_sq_coordProj] at hns
          simp only [Fintype.sum_prod_type] at hns
          exact hns
        simp_rw [hparseval]
        have hswap_all :
            (∑ x₀ : D₃, ∑ a : X, ∑ b : BitVec m, ∑ z : Z, ∑ D : DB X m,
              if dbTarget z D = x₀ then ‖ψ12 (a, b, z, D)‖ ^ 2 else 0) =
            ∑ a : X, ∑ b : BitVec m, ∑ z : Z, ∑ D : DB X m, ∑ x₀ : D₃,
              if dbTarget z D = x₀ then ‖ψ12 (a, b, z, D)‖ ^ 2 else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
        rw [hswap_all]
        have hsum_x0 : ∑ a : X, ∑ b : BitVec m, ∑ z : Z, ∑ D : DB X m, ∑ x₀ : D₃,
            (if dbTarget z D = x₀ then ‖ψ12 (a, b, z, D)‖ ^ 2 else 0) = ‖ψ12‖ ^ 2 := by
          rw [QState.norm_sq_eq]
          rw [Fintype.sum_prod_type (f := fun t : X × BitVec m × Z × DB X m => ‖ψ12 t‖ ^ 2)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type (f := fun t : BitVec m × Z × DB X m => ‖ψ12 (a, t)‖ ^ 2)]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_prod_type (f := fun t : Z × DB X m => ‖ψ12 (a, b, t)‖ ^ 2)]
          refine Finset.sum_congr rfl fun z _ => ?_
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_eq_single (dbTarget z D)
            (fun y _ hne => ite_eq_right (Ne.symm hne))
            (fun h => absurd (Finset.mem_univ _) h)]
          exact ite_eq_left rfl
        rw [hsum_x0, (decompSubsetLift_isUnitary m isS12).norm_sq_eq ψ]

/-! ## Section 2: Tight slice-3 DFMS22 extraction (`suffixFOQueryCount`) -/

section TightSlice3

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
  (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (h3 : outBits i₃ = m)
  (x₁₀ : dom i₁) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃) (O_dec : Fin qD → Q → Resp)

/-- Number of `.H_FO` (i.e., `i₃`) queries strictly after round `start`. -/
def suffixFOQueryCount (start : ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (qD + 1) => start < r.val), (A.sched r).count i₃

/-- `suffixFOQueryCount` never exceeds `totalQueryCount A.sched i₃`. -/
theorem suffixFOQueryCount_le_total (start : ℕ) :
    suffixFOQueryCount A (i₃ := i₃) start ≤ totalQueryCount A.sched i₃ :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

omit [DecidableEq W] [DecidableEq Q] in
/-- Tight slice-3 commutator bound across any routed `stepOf j`:
slice-1 (`i₁`), slice-2 (`i₂`), and outside queries commute **EXACTLY** with `dbSliceRelProj emb3 R`,
and only `i₃` queries contribute `2 * √2 * √(Γ_R / 2 ^ m)`. -/
theorem norm_comm_dbSliceRelProj_threeStep_le
    (R : dom i₃ → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ s : dom i₃, (Finset.univ.filter (R s)).card ≤ Γ_R)
    (j : ι)
    {ψ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m)}
    (hclean : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ (a, b, s, D) = 0) :
    let router := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
      (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂)) (fun _ => 0#(outBits i₃))
    let emb3 : dom i₃ → CompDom3 (dom i₁) (dom i₂) (dom i₃) := Sum.inr ∘ Sum.inr
    let Q_R := dbSliceRelProj (Z := PurifiedReg dom outBits W Q qD) emb3 R
    let ψ' := runFlatComp (m := m) (router.stepOf j) ψ
    (∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ' (a, b, s, D) = 0) ∧
    ‖Q_R ψ' - runFlatComp (m := m) (router.stepOf j) (Q_R ψ)‖ ≤
      if j = i₃ then 2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ else 0 := by
  intro router emb3 Q_R ψ'
  have hQ_R_clean : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → Q_R ψ (a, b, s, D) = 0 :=
    fun a b s D ha => by
      change (if dbHasRel (liftSliceRel emb3 R) D then ψ (a, b, s, D) else 0) = 0
      simp [hclean a b s D ha]
  have hclean_routed : ∀ k (hk : outBits k = m) (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃))
      (φ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
        PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m)),
      (∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φ (a, b, s, D) = 0) →
      ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) →
        runFlatComp (m := m)
          [.fixedU (routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj), .targetOracle,
           .fixedU (routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj)] φ (a, b, s, D) = 0 := by
    intro k hk inj φ hcl a b ⟨⟨reg, w⟩, rc⟩ D ha
    subst hk
    change liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k rfl x₁₀ inj)
      (compO (outBits k) (liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k rfl x₁₀ inj) φ))
      (a, b, ((reg, w), rc), D) = 0
    rw [liftAdvOp_apply]
    set a' := swapVal (Sum.inl x₁₀) (inj (reg k).1) a
    set reg' := Function.update reg k ((reg k).1, b)
    change compOLocal (outBits k) (WithLp.toLp 2 fun p =>
      liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k rfl x₁₀ inj) φ
        (a', p.1, ((reg', w), rc), Function.update D a' p.2)) ((reg k).2, D a') = 0
    have hz : (WithLp.toLp 2 fun p : BitVec (outBits k) × Option (BitVec (outBits k)) =>
        liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k rfl x₁₀ inj) φ
          (a', p.1, ((reg', w), rc), Function.update D a' p.2)) = 0 := by
      ext ⟨y, d⟩
      rw [liftAdvOp_apply]
      change φ (swapVal (Sum.inl x₁₀) (inj (reg' k).1) a', (reg' k).2,
        ((Function.update reg' k ((reg' k).1, y), w), rc), Function.update D a' d) = 0
      rw [show reg' k = ((reg k).1, b) from Function.update_self k _ reg]
      dsimp only [a']; rw [swapVal_involutive]
      exact hcl a b _ _ ha
    rw [hz, map_zero]; rfl
  dsimp only [ψ', router, threeOracleRouter]
  by_cases hj1 : j = i₁
  · have hdisj : ∀ s x, emb3 s ≠ Sum.inl x := fun _ _ => by simp [emb3]
    have hout := routeOracleTo3_queryOutsideSlice i₁ i₂ i₃ i₁ h1 x₁₀ Sum.inl emb3 hdisj ψ hclean
    simp only [hj1, ↓reduceDIte]
    refine ⟨hclean_routed i₁ h1 Sum.inl ψ hclean, ?_⟩
    rw [ite_eq_right h13]
    change ‖Q_R (liftAdvOp _ (compO m (liftAdvOp _ ψ))) -
        liftAdvOp _ (compO m (liftAdvOp _ (Q_R ψ)))‖ ≤ 0
    rw [show Q_R (liftAdvOp _ (compO m (liftAdvOp _ ψ))) =
          liftAdvOp _ (Q_R (compO m (liftAdvOp _ ψ))) from liftAdvOp_comm_dbPropProj _ _ _,
      dbSliceRelProj_compO_comm_of_outside emb3 R hout,
      show Q_R (liftAdvOp _ ψ) = liftAdvOp _ (Q_R ψ) from liftAdvOp_comm_dbPropProj _ _ _,
      sub_self, norm_zero]
  · by_cases hj2 : j = i₂
    · have hdisj : ∀ s x, emb3 s ≠ Sum.inr (Sum.inl x) := fun _ _ => by simp [emb3]
      have hout := routeOracleTo3_queryOutsideSlice i₁ i₂ i₃ i₂ h2 x₁₀ (Sum.inr ∘ Sum.inl) emb3 hdisj ψ hclean
      simp only [hj2, h12.symm, ↓reduceDIte]
      refine ⟨hclean_routed i₂ h2 (Sum.inr ∘ Sum.inl) ψ hclean, ?_⟩
      rw [ite_eq_right h23]
      change ‖Q_R (liftAdvOp _ (compO m (liftAdvOp _ ψ))) -
          liftAdvOp _ (compO m (liftAdvOp _ (Q_R ψ)))‖ ≤ 0
      rw [show Q_R (liftAdvOp _ (compO m (liftAdvOp _ ψ))) =
            liftAdvOp _ (Q_R (compO m (liftAdvOp _ ψ))) from liftAdvOp_comm_dbPropProj _ _ _,
        dbSliceRelProj_compO_comm_of_outside emb3 R hout,
        show Q_R (liftAdvOp _ ψ) = liftAdvOp _ (Q_R ψ) from liftAdvOp_comm_dbPropProj _ _ _,
        sub_self, norm_zero]
    · by_cases hj3 : j = i₃
      · simp only [hj3, h13.symm, h23.symm, ↓reduceDIte, ↓reduceIte]
        refine ⟨hclean_routed i₃ h3 (Sum.inr ∘ Sum.inr) ψ hclean, ?_⟩
        have hrU := liftAdvOp_isUnitary (m := m)
          (routeOracleTo3_isUnitary (W := W) (Q := Q) (qD := qD) i₁ i₂ i₃ i₃ h3 x₁₀ (Sum.inr ∘ Sum.inr))
        change ‖Q_R (liftAdvOp _ (compO m (liftAdvOp _ ψ))) -
            liftAdvOp _ (compO m (liftAdvOp _ (Q_R ψ)))‖ ≤ _
        rw [show Q_R (liftAdvOp _ (compO m (liftAdvOp _ ψ))) =
              liftAdvOp _ (Q_R (compO m (liftAdvOp _ ψ))) from liftAdvOp_comm_dbPropProj _ _ _,
          ← map_sub, hrU.norm_eq,
          show liftAdvOp _ (Q_R ψ) = Q_R (liftAdvOp _ ψ) from (liftAdvOp_comm_dbPropProj _ _ _).symm]
        have hbd := commutator_sliceRel_bound (Sum.inr_injective.comp Sum.inr_injective) R Γ_R hΓ
          (liftAdvOp (routeOracleTo3 i₁ i₂ i₃ i₃ h3 x₁₀ (Sum.inr ∘ Sum.inr)) ψ)
        rwa [hrU.norm_eq] at hbd
      · simp only [hj1, hj2, hj3, ↓reduceDIte, ↓reduceIte]
        refine ⟨fun a b s D ha => by
          change liftAdvOp (liftRight2 (liftLeft (multiXorOracle j (H_rest3 ⟨j, hj1, hj2, hj3⟩)))) ψ
            (a, b, s, D) = 0
          rw [liftAdvOp_apply]
          have hz : (WithLp.toLp 2 fun s' : PurifiedReg dom outBits W Q qD =>
              ψ (a, b, s', D)) = 0 := by ext s'; exact hclean a b s' D ha
          change liftLeft (multiXorOracle j (H_rest3 ⟨j, hj1, hj2, hj3⟩))
            (WithLp.toLp 2 fun s' : PurifiedReg dom outBits W Q qD => ψ (a, b, s', D)) s = 0
          rw [hz, map_zero]; rfl, ?_⟩
        change ‖Q_R (liftAdvOp _ ψ) - liftAdvOp _ (Q_R ψ)‖ ≤ 0
        rw [show Q_R (liftAdvOp _ ψ) = liftAdvOp _ (Q_R ψ) from liftAdvOp_comm_dbPropProj _ _ _,
          sub_self, norm_zero]

/-- **Tight DFMS22 Online Extraction Disturbance on the `.H_FO` slice (`suffixFOQueryCount`).**
Tightens `interactive_compressed3_slice3_extract_error_bound` by using
`dbSliceRelProj_compO_comm_of_outside` so that `H_ct` and `H_pk` queries contribute **zero**
commutator error; only `suffixFOQueryCount A start ≤ totalQueryCount A.sched i₃` is charged! -/
theorem interactive_compressed3_slice3_extract_tight_error_bound
    (start : ℕ) (hstart : start ≤ qD)
    (R : dom i₃ → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ s : dom i₃, (Finset.univ.filter (R s)).card ≤ Γ_R)
    {ψ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m)}
    (hψ : ‖ψ‖ ≤ 1)
    (hclean : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ (a, b, s, D) = 0) :
    let steps := compileSuffix3FromAux A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart
    let U := runFlatComp (m := m) steps
    let P := projectThreeOutProj (m := m) A i₁ i₂ i₃ O_dec
    let Q_R := dbSliceRelProj (Z := PurifiedReg dom outBits W Q qD)
      (Sum.inr ∘ Sum.inr : dom i₃ → CompDom3 (dom i₁) (dom i₂) (dom i₃)) R
    |measProb (liftAdvOp P) (U ψ) -
      (measProb (liftAdvOp P) (U (Q_R ψ)) +
       measProb (liftAdvOp P) (U (ψ - Q_R ψ)))| ≤
      8 * (suffixFOQueryCount A (i₃ := i₃) start : ℝ) *
        Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
  intro steps U P Q_R
  let router := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
    (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂)) (fun _ => 0#(outBits i₃))
  have hunit_flat : ∀ (l : List (FlatStep (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃))),
      (∀ V, FlatStep.fixedU V ∈ l → IsUnitary V) → IsUnitary (runFlatComp (m := m) l) := by
    intro l; induction l with
    | nil => intro _; exact IsUnitary.id
    | cons st rest ih =>
      intro hV; cases st with
      | fixedU V =>
        exact (ih fun W' hW => hV W' (List.mem_cons_of_mem _ hW)).comp
          (liftAdvOp_isUnitary (hV V List.mem_cons_self))
      | targetOracle =>
        exact (ih fun W' hW => hV W' (List.mem_cons_of_mem _ hW)).comp (compO_isUnitary m)
  have hU : IsUnitary U :=
    hunit_flat steps (compileSuffix3FromAux_isUnitary A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart)
  have hclean_liftRight2 : ∀ (V : QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ]
        QState (PurifiedReg dom outBits W Q qD))
      (φ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
        PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m)),
      (∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φ (a, b, s, D) = 0) →
      ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → liftAdvOp (liftRight2 V) φ (a, b, s, D) = 0 := by
    intro V φ hcl a b s D ha; rw [liftAdvOp_apply]
    have hz : (WithLp.toLp 2 fun s' : PurifiedReg dom outBits W Q qD => φ (a, b, s', D)) = 0 := by
      ext s'; exact hcl a b s' D ha
    change V (WithLp.toLp 2 fun s' => φ (a, b, s', D)) s = 0
    rw [hz, map_zero]; rfl
  set c0 : ℝ := 2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))
  have hblk_comm : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length) (φ),
      (∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φ (a, b, s, D) = 0) →
      (∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) →
        runFlatComp (m := m) (compileBlockRoutedAux A O_dec router r n hn) φ (a, b, s, D) = 0) ∧
      ‖Q_R (runFlatComp (m := m) (compileBlockRoutedAux A O_dec router r n hn) φ) -
        runFlatComp (m := m) (compileBlockRoutedAux A O_dec router r n hn) (Q_R φ)‖ ≤
        (((A.sched r).take n).count i₃ : ℝ) * c0 * ‖φ‖ := by
    intro r n; induction n with
    | zero =>
      intro _ φ hcl
      refine ⟨hclean_liftRight2 _ φ hcl, ?_⟩
      change ‖Q_R (liftAdvOp _ φ) - liftAdvOp _ (Q_R φ)‖ ≤ _
      rw [show Q_R (liftAdvOp _ φ) = liftAdvOp _ (Q_R φ) from liftAdvOp_comm_dbPropProj _ _ _,
        sub_self, norm_zero]; simp
    | succ n ih =>
      intro hn φ hcl
      obtain ⟨hcl1, hcm1⟩ := ih (Nat.le_of_succ_le hn) φ hcl
      set φ1 := runFlatComp (m := m) (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) φ
      have hU1 : IsUnitary (runFlatComp (m := m) (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn))) :=
        hunit_flat _ (compileBlockRoutedAux_isUnitary A O_dec router r n (Nat.le_of_succ_le hn))
      obtain ⟨hcl2, hcm2⟩ := norm_comm_dbSliceRelProj_threeStep_le h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 R Γ_R hΓ (A.sched r)[n] hcl1
      set φ2 := runFlatComp (m := m) (router.stepOf (A.sched r)[n]) φ1
      have hU2 : IsUnitary (runFlatComp (m := m) (router.stepOf (A.sched r)[n])) :=
        hunit_flat _ (router.stepOf_unitary _)
      have htake : (A.sched r).take (n + 1) = (A.sched r).take n ++ [(A.sched r)[n]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hn]; rfl
      have hcnt_eq : ((A.sched r).take (n + 1)).count i₃ =
          ((A.sched r).take n).count i₃ + (if (A.sched r)[n] = i₃ then 1 else 0) := by
        rw [htake, List.count_append, List.count_singleton]
        by_cases h : (A.sched r)[n] = i₃ <;> simp [h]
      refine ⟨?_, ?_⟩
      · simp only [compileBlockRoutedAux, runFlatComp_append, LinearMap.comp_apply, runFlatComp,
          LinearMap.id_comp]
        exact hclean_liftRight2 _ φ2 hcl2
      · have hcomm_ctrl : Q_R (liftAdvOp (m := m)
            (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩)) φ2) =
            liftAdvOp (m := m)
              (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩)) (Q_R φ2) :=
          liftAdvOp_comm_dbPropProj (dbHasRel (liftSliceRel (Sum.inr ∘ Sum.inr) R)) _ φ2
        have hstep_rw :
            Q_R (liftAdvOp (m := m) (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩)) φ2) -
            liftAdvOp (m := m) (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
              (runFlatComp (router.stepOf (A.sched r)[n])
                (runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ))) =
            liftAdvOp (m := m) (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
              (Q_R φ2 - runFlatComp (router.stepOf (A.sched r)[n])
                (runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ))) := by
          rw [hcomm_ctrl, map_sub]
        have hnorm_ctrl : ‖liftAdvOp (m := m) (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
              (Q_R φ2 - runFlatComp (router.stepOf (A.sched r)[n])
                (runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ)))‖ =
            ‖Q_R φ2 - runFlatComp (router.stepOf (A.sched r)[n])
                (runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ))‖ :=
          (liftAdvOp_isUnitary (liftRight2_isUnitary (ctrlBlockUnitary_isUnitary A O_dec r _))).norm_eq _
        rw [show runFlatComp (compileBlockRoutedAux A O_dec router r (n + 1) hn) φ =
              liftAdvOp (m := m) (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩)) φ2 by
            simp only [compileBlockRoutedAux, runFlatComp_append, LinearMap.comp_apply, runFlatComp,
              LinearMap.id_comp]; rfl,
          show runFlatComp (compileBlockRoutedAux A O_dec router r (n + 1) hn) (Q_R φ) =
              liftAdvOp (m := m) (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
                (runFlatComp (router.stepOf (A.sched r)[n])
                  (runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ))) by
            simp only [compileBlockRoutedAux, runFlatComp_append, LinearMap.comp_apply, runFlatComp,
              LinearMap.id_comp]; rfl,
          hstep_rw, hnorm_ctrl]
        rw [show Q_R φ2 - runFlatComp (router.stepOf (A.sched r)[n])
              (runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ)) =
            (Q_R (runFlatComp (router.stepOf (A.sched r)[n]) φ1) -
              runFlatComp (router.stepOf (A.sched r)[n]) (Q_R φ1)) +
            runFlatComp (router.stepOf (A.sched r)[n])
              (Q_R φ1 - runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ)) by
          rw [map_sub]; abel]
        have hstep := (norm_add_le _ _).trans (add_le_add hcm2
          ((hU2.norm_eq _).trans_le hcm1))
        rw [hU1.norm_eq] at hstep
        rw [hcnt_eq]
        by_cases h : (A.sched r)[n] = i₃
        · simp only [h, ↓reduceIte, c0] at hstep ⊢
          have hstep' : ‖Q_R (runFlatComp (router.stepOf i₃) φ1) -
                runFlatComp (router.stepOf i₃) (Q_R φ1) +
              runFlatComp (router.stepOf i₃)
                (Q_R φ1 - runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ))‖ ≤
              2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ +
                ↑(List.count i₃ (List.take n (A.sched r))) *
                  (2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) * ‖φ‖ := by
            have hφ2 : φ2 = runFlatComp (router.stepOf i₃) φ1 := by
              change runFlatComp (router.stepOf (A.sched r)[n]) φ1 = _; rw [h]
            rw [hφ2] at hstep; exact hstep
          calc _ ≤ _ := hstep'
            _ = _ := by push_cast; ring
        · simp only [h, ↓reduceIte, add_zero, c0] at hstep ⊢
          have hstep' : ‖Q_R (runFlatComp (router.stepOf (A.sched r)[n]) φ1) -
                runFlatComp (router.stepOf (A.sched r)[n]) (Q_R φ1) +
              runFlatComp (router.stepOf (A.sched r)[n])
                (Q_R φ1 - runFlatComp (compileBlockRoutedAux A O_dec router r n (Nat.le_of_succ_le hn)) (Q_R φ))‖ ≤
              0 + ↑(List.count i₃ (List.take n (A.sched r))) *
                  (2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) * ‖φ‖ := hstep
          simpa only [zero_add] using hstep'
  have hsuf_comm : ∀ (d st : ℕ) (hst : st ≤ qD), qD - st = d → ∀ (φ),
      (∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φ (a, b, s, D) = 0) →
      ‖Q_R (runFlatComp (m := m) (compileSuffix3FromAux A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec st hst) φ) -
        runFlatComp (m := m) (compileSuffix3FromAux A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec st hst) (Q_R φ)‖ ≤
        (suffixFOQueryCount A (i₃ := i₃) st : ℝ) * c0 * ‖φ‖ := by
    intro d; induction d with
    | zero =>
      intro st hst hd φ _
      have hge : ¬ st < qD := by omega
      unfold compileSuffix3FromAux; rw [dite_eq_right hge]
      simp only [runFlatComp, LinearMap.id_apply, sub_self, norm_zero]; positivity
    | succ d ihd =>
      intro st hst hd φ hcl
      have hlt : st < qD := by omega
      unfold compileSuffix3FromAux; rw [dite_eq_left hlt]
      set φr := liftAdvOp (m := m) (liftRight2 (recordQueryUnitary (A.queryExtract ⟨st, hlt⟩) ⟨st, hlt⟩)) φ
      have hUr : IsUnitary (liftAdvOp (m := m) (liftRight2 (recordQueryUnitary (A.queryExtract ⟨st, hlt⟩) ⟨st, hlt⟩))) :=
        liftAdvOp_isUnitary (liftRight2_isUnitary (A := CompDom3 (dom i₁) (dom i₂) (dom i₃))
          (recordQueryUnitary_isUnitary _ _))
      have hclr := hclean_liftRight2 (recordQueryUnitary (A.queryExtract ⟨st, hlt⟩) ⟨st, hlt⟩) φ hcl
      obtain ⟨hclb, hcmb⟩ := hblk_comm ⟨st + 1, Nat.lt_succ_of_le hlt⟩ _ (le_refl _) φr hclr
      set φb := runFlatComp (m := m) (compileBlockRouted A O_dec router ⟨st + 1, Nat.lt_succ_of_le hlt⟩) φr
      have hUb : IsUnitary (runFlatComp (m := m) (compileBlockRouted A O_dec router ⟨st + 1, Nat.lt_succ_of_le hlt⟩)) :=
        hunit_flat _ (compileBlockRoutedAux_isUnitary A O_dec router _ _ _)
      have hih := ihd (st + 1) hlt (by omega) φb hclb
      have hUs : IsUnitary (runFlatComp (m := m)
          (compileSuffix3FromAux A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec (st + 1) hlt)) :=
        hunit_flat _ (compileSuffix3FromAux_isUnitary A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec (st + 1) hlt)
      simp only [runFlatComp_append, LinearMap.comp_apply, runFlatComp, LinearMap.id_comp]
      rw [show Q_R (runFlatComp _ φb) -
            runFlatComp _ (runFlatComp _ (liftAdvOp _ (Q_R φ))) =
          (Q_R (runFlatComp _ φb) - runFlatComp _ (Q_R φb)) +
          runFlatComp _ (Q_R φb - runFlatComp _ (Q_R φr)) by
        rw [show liftAdvOp _ (Q_R φ) = Q_R φr from (liftAdvOp_comm_dbPropProj _ _ _).symm, map_sub]; abel]
      have htot := (norm_add_le _ _).trans (add_le_add hih ((hUs.norm_eq _).trans_le hcmb))
      rw [hUb.norm_eq, hUr.norm_eq, List.take_length] at htot
      have hcnt_split : suffixFOQueryCount A (i₃ := i₃) st =
          (A.sched ⟨st + 1, Nat.lt_succ_of_le hlt⟩).count i₃ +
            suffixFOQueryCount A (i₃ := i₃) (st + 1) := by
        unfold suffixFOQueryCount
        have hpart : Finset.univ.filter (fun r : Fin (qD + 1) => st < r.val) =
            insert ⟨st + 1, Nat.lt_succ_of_le hlt⟩
              (Finset.univ.filter (fun r : Fin (qD + 1) => st + 1 < r.val)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hpart, Finset.sum_insert (by simp)]
      rw [hcnt_split]
      exact (show _ ≤ _ from htot).trans_eq (by push_cast; ring)
  have hΔ_le : ‖Q_R (U ψ) - U (Q_R ψ)‖ ≤ (suffixFOQueryCount A (i₃ := i₃) start : ℝ) * c0 := by
    have := hsuf_comm (qD - start) start hstart rfl ψ hclean
    have hnn : 0 ≤ (suffixFOQueryCount A (i₃ := i₃) start : ℝ) * c0 := by positivity
    nlinarith
  -- Apply the same Cauchy-Schwarz/Pythagoras step as `online_extract_error_bound`.
  have hQR : IsProj Q_R := dbPropProj_isProj _
  have hPl := liftAdvOp_isProj (m := m) (projectThreeOutProj_isProj (m := m) A i₁ i₂ i₃ O_dec)
  set Pl := liftAdvOp (m := m) P
  set u₁ := Pl (Q_R (U ψ)); set u₂ := Pl (U ψ - Q_R (U ψ))
  set v₁ := Pl (U (Q_R ψ)); set v₂ := Pl (U (ψ - Q_R ψ))
  set Δ := ‖Q_R (U ψ) - U (Q_R ψ)‖
  have hu_pyth : ‖Pl (U ψ)‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    have hpy := hQR.pythagoras (Pl (U ψ))
    have hcomm_u : Q_R (Pl (U ψ)) = Pl (Q_R (U ψ)) := liftAdvOp_comm_dbPropProj _ _ _
    rw [hcomm_u, show Pl (U ψ) - u₁ = u₂ by change Pl (U ψ) - Pl (Q_R (U ψ)) = _; rw [← map_sub]] at hpy
    exact hpy
  have hd1 : ‖u₁ - v₁‖ ≤ Δ := by
    change ‖Pl (Q_R (U ψ)) - Pl (U (Q_R ψ))‖ ≤ Δ; rw [← map_sub]; exact hPl.norm_le _
  have hd2 : ‖u₂ - v₂‖ ≤ Δ := by
    change ‖Pl (U ψ - Q_R (U ψ)) - Pl (U (ψ - Q_R ψ))‖ ≤ Δ
    rw [← map_sub, show (U ψ - Q_R (U ψ)) - U (ψ - Q_R ψ) = -(Q_R (U ψ) - U (Q_R ψ)) by
      rw [map_sub]; abel, map_neg, norm_neg]
    exact hPl.norm_le _
  have hsum_le_sqrt2 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≤ 1 → a + b ≤ Real.sqrt 2 :=
    fun {a b} ha hb h => by
      nlinarith [sq_nonneg (a - b), Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum_u : ‖u₁‖ + ‖u₂‖ ≤ Real.sqrt 2 := hsum_le_sqrt2 (norm_nonneg _) (norm_nonneg _) (by
    rw [← hu_pyth]
    have hle : ‖Pl (U ψ)‖ ≤ 1 := (hPl.norm_le (U ψ)).trans (by rw [hU.norm_eq]; exact hψ)
    nlinarith [norm_nonneg (Pl (U ψ))])
  have hsum_v : ‖v₁‖ + ‖v₂‖ ≤ Real.sqrt 2 := hsum_le_sqrt2 (norm_nonneg _) (norm_nonneg _) (by
    have h1 : ‖v₁‖ ^ 2 ≤ ‖Q_R ψ‖ ^ 2 := (hPl.norm_sq_le _).trans_eq (hU.norm_sq_eq _)
    have h2 : ‖v₂‖ ^ 2 ≤ ‖ψ - Q_R ψ‖ ^ 2 := (hPl.norm_sq_le _).trans_eq (hU.norm_sq_eq _)
    nlinarith [hQR.pythagoras ψ, norm_nonneg ψ])
  have hdiff_sq : ∀ x y : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m),
      ‖x - y‖ ≤ Δ → |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (‖x‖ + ‖y‖) * Δ := fun x y hd => by
    have hsum_nn : 0 ≤ ‖x‖ + ‖y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul, abs_of_nonneg hsum_nn]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le x y).trans hd) hsum_nn
  unfold measProb
  calc |‖Pl (U ψ)‖ ^ 2 - (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)|
      = |(‖u₁‖ ^ 2 - ‖v₁‖ ^ 2) + (‖u₂‖ ^ 2 - ‖v₂‖ ^ 2)| := by rw [hu_pyth]; ring_nf
    _ ≤ |‖u₁‖ ^ 2 - ‖v₁‖ ^ 2| + |‖u₂‖ ^ 2 - ‖v₂‖ ^ 2| := abs_add_le _ _
    _ ≤ ((‖u₁‖ + ‖u₂‖) + (‖v₁‖ + ‖v₂‖)) * Δ := by linarith [hdiff_sq u₁ v₁ hd1, hdiff_sq u₂ v₂ hd2]
    _ ≤ (Real.sqrt 2 + Real.sqrt 2) * ((suffixFOQueryCount A (i₃ := i₃) start : ℝ) * c0) :=
        mul_le_mul (add_le_add hsum_u hsum_v) hΔ_le (norm_nonneg _) (by positivity)
    _ = 8 * (suffixFOQueryCount A (i₃ := i₃) start : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        dsimp only [c0]
        calc (Real.sqrt 2 + Real.sqrt 2) *
              ((suffixFOQueryCount A (i₃ := i₃) start : ℝ) *
                (2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))))
            = 4 * (Real.sqrt 2 * Real.sqrt 2) *
                (suffixFOQueryCount A (i₃ := i₃) start : ℝ) *
                Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by ring
          _ = _ := by rw [hsq2]; ring

/-- Summing the tightened per-round slice-3 DFMS22 extraction disturbance across all `qD` rounds
discharges `sum_fo_extract_disturbance_le_gammaSpreadError` with **zero** query-count assumption. -/
theorem sum_fo_extract_disturbance_tight_le_gammaSpreadError {γ : ℕ} :
    ∑ r : Fin qD, 8 * (suffixFOQueryCount A (i₃ := i₃) r.val : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ ≤
      gammaSpreadError qD (totalQueryCount A.sched i₃) γ :=
  sum_fo_extract_disturbance_le_gammaSpreadError
    (fun r : Fin qD => suffixFOQueryCount A (i₃ := i₃) r.val)
    (fun r => suffixFOQueryCount_le_total A r.val)

end TightSlice3

/-! ## Section 3: True live-database interactive execution (`runInteractiveLiveDB`) -/

/-- Purified register storing both the classical query `Q` AND the live oracle response `Resp`
for each of the `qD` adaptive rounds. -/
abbrev LivePurifiedReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ)
    (W Q Resp : Type) (qD : ℕ) :=
  MultiReg dom outBits W × (Fin qD → Option (Q × Resp))

/-- Joint Hilbert-space basis pairing the routed 3-oracle state and `LivePurifiedReg` with the
live oracle database `DB (CompDom3 ...) m`. -/
abbrev LiveJointState {ι : Type} (dom : ι → Type) (outBits : ι → ℕ)
    (W Q Resp : Type) (qD m : ℕ) (i₁ i₂ i₃ : ι) :=
  CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
    LivePurifiedReg dom outBits W Q Resp qD ×
    DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m

/-- Record register holding `some (qs k, rs k)` for `k < r` and `none` for `k ≥ r`. -/
def partialLiveRecord {Q Resp : Type} {qD r : ℕ} (τ : Transcript Q Resp r) :
    Fin qD → Option (Q × Resp) :=
  fun j => if h : j.val < r then some (τ ⟨j.val, h⟩) else none

/-- Read the first `r` `(query, response)` slots when all `k < r` are populated. -/
def readLivePrefix? {Q Resp : Type} {qD r : ℕ} (hr : r ≤ qD)
    (rec : Fin qD → Option (Q × Resp)) : Option (Transcript Q Resp r) :=
  if h : ∀ k : Fin r, (rec ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome then
    some (fun k => Option.get _ (h k))
  else none

/-- Reading the `r`-prefix of `partialLiveRecord τ` recovers `τ`. -/
@[simp] theorem readLivePrefix_partialLiveRecord {Q Resp : Type} {qD r : ℕ} (hr : r ≤ qD)
    (τ : Transcript Q Resp r) :
    readLivePrefix? hr (partialLiveRecord (qD := qD) τ) = some τ := by
  have hsome : ∀ k : Fin r,
      (partialLiveRecord (qD := qD) τ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome :=
    fun k => by simp [partialLiveRecord, k.isLt]
  unfold readLivePrefix?; rw [dite_eq_left hsome]; congr 1; funext k; simp [partialLiveRecord, k.isLt]

section LiveExec

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
  (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (h3 : outBits i₃ = m)
  (x₁₀ : dom i₁) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
  (O_live : (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) → Q → Resp)

/-- Initial state for live-database execution in the compressed DB basis:
`|(inl x₁₀, 0), A.initState, fun _ => none⟩ ⊗ |emptyDB⟩`. -/
noncomputable def liveCompInitState : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  tensorDB
    (ancillaEmbed (Sum.inl x₁₀) (0#m)
      (WithLp.toLp 2 fun p => if p.2 = (fun _ => none) then A.initState p.1 else 0))
    (QState.basis (emptyDB _ m))

/-- Initial state for live-database execution in the standard purified basis. -/
noncomputable def liveStdInitState : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  decompAllLift m (liveCompInitState A x₁₀)

/-- Coordinate formula for `liveStdInitState`. -/
theorem liveStdInitState_apply
    (t : LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :
    liveStdInitState A x₁₀ t =
      (if t.1 = Sum.inl x₁₀ ∧ t.2.1 = 0#m ∧ t.2.2.1.2 = (fun _ => none)
        then A.initState t.2.2.1.1 else 0) *
      (if IsTotalDB t.2.2.2
        then ((1 / Real.sqrt (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) : ℝ) : ℂ)
        else 0) := by
  rcases t with ⟨a, b, ⟨s, rec⟩, D⟩
  unfold liveStdInitState liveCompInitState
  rw [decompAllLift_apply, Finset.sum_eq_single (emptyDB _ m)
    (fun D' _ hne => by simp [tensorDB_apply, QState.basis, EuclideanSpace.single, hne.symm])
    (by simp)]
  have hde := decompAll_emptyDB_apply (X := CompDom3 (dom i₁) (dom i₂) (dom i₃)) m D
  rw [decompAll_apply, Finset.sum_eq_single (emptyDB _ m)
    (fun D' _ hne => by simp [QState.basis, EuclideanSpace.single, hne.symm])
    (by simp)] at hde
  simp only [tensorDB_apply, QState.basis, EuclideanSpace.single, PiLp.single_apply,
    ↓reduceIte, mul_one] at hde ⊢
  rw [hde]; simp only [IsTotalDB, ancillaEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a = Sum.inl x₁₀ <;> by_cases hb : b = 0#m <;> by_cases hr : rec = fun _ => none <;>
    simp_all [mul_comm]

/-- Live classically-controlled block unitary reading `(q_k, resp_k)` directly from the record
register (no fixed `O_dec` needed!). -/
def ctrlLiveBlockUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    QState (LivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
      QState (LivePurifiedReg dom outBits W Q Resp qD) :=
  ctrlFiberOp fun rec =>
    match readLivePrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => LinearMap.id
    | some τ => A.blockUnitaries r τ k

/-- Every `ctrlLiveBlockUnitary` is unitary. -/
theorem ctrlLiveBlockUnitary_isUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    IsUnitary (ctrlLiveBlockUnitary A r k) :=
  ctrlFiberOp_isUnitary fun rec => by
    cases readLivePrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => exact IsUnitary.id
    | some _ => exact A.blockUnitaries_unitary r _ k

/-- Final output projector reading the live transcript from `LivePurifiedReg`. -/
def liveOutProj :
    QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      LivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
      QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
        LivePurifiedReg dom outBits W Q Resp qD) :=
  liftRight2 (ctrlFiberOp fun rec =>
    match readLivePrefix? (le_refl qD) rec with
    | none => 0
    | some τ => A.outProj τ)

/-- `liveOutProj` is an orthogonal projector. -/
theorem liveOutProj_isProj : IsProj (liveOutProj (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) A) :=
  liftRight2_isProj <| ctrlFiberOp_isProj fun rec => by
    cases readLivePrefix? (le_refl qD) rec with
    | none => exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩
    | some _ => exact A.outProj_isProj _

/-- **Standard-basis live classical decryption-round unitary.** Evaluates `O_live (dbToTable D)`
coherently on `q = A.queryExtract r s` and swaps `(none ↔ some (q, resp))` into slot `r`,
acting diagonally on the oracle register `D`. -/
def stdRecordLiveRespUnitary (r : Fin qD) :
    QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  involUnitary fun ⟨a, b, ⟨s, rec⟩, D⟩ =>
    let q := A.queryExtract r s
    let resp := O_live (dbToTable D) q
    (a, b, (s, Function.update rec r (swapVal none (some (q, resp)) (rec r))), D)

/-- `stdRecordLiveRespUnitary` is unitary because it is an involutive basis permutation. -/
theorem stdRecordLiveRespUnitary_isUnitary (r : Fin qD) :
    IsUnitary (stdRecordLiveRespUnitary A O_live r) :=
  involUnitary_isUnitaryLC fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- **Compressed-DB live classical decryption-round unitary.**
Conjugates `stdRecordLiveRespUnitary` into the compressed database basis via `decompAllLift m`. -/
noncomputable def compRecordLiveRespUnitary (r : Fin qD) :
    QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  (decompAllLift m).comp ((stdRecordLiveRespUnitary A O_live r).comp (decompAllLift m))

/-- `compRecordLiveRespUnitary` is unitary. -/
theorem compRecordLiveRespUnitary_isUnitary (r : Fin qD) :
    IsUnitary (compRecordLiveRespUnitary A O_live r) :=
  (decompAllLift_isUnitary m).comp
    ((stdRecordLiveRespUnitary_isUnitary A O_live r).comp (decompAllLift_isUnitary m))

/-- Exact intertwining between `compRecordLiveRespUnitary` and `stdRecordLiveRespUnitary`. -/
theorem decompAllLift_compRecordLiveRespUnitary (r : Fin qD)
    (ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)) :
    decompAllLift m (compRecordLiveRespUnitary A O_live r ψ) =
      stdRecordLiveRespUnitary A O_live r (decompAllLift m ψ) := by
  simp only [compRecordLiveRespUnitary, LinearMap.comp_apply, decompAllLift_apply_self]

/-- Involutive unitary routing oracle `k` into `CompDom3` on `LivePurifiedReg`. -/
def routeLiveOracleTo3 (k : ι) (hk : outBits k = m)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃)) :
    QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      LivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
      QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
        LivePurifiedReg dom outBits W Q Resp qD) :=
  involUnitary fun ⟨a, b, ⟨reg, w⟩, rc⟩ =>
    (swapVal (Sum.inl x₁₀) (inj (reg k).1) a, hk ▸ (reg k).2,
      (Function.update reg k ((reg k).1, hk.symm ▸ b), w), rc)

omit [DecidableEq W] [DecidableEq Q] [DecidableEq Resp] in
/-- `routeLiveOracleTo3` is unitary. -/
theorem routeLiveOracleTo3_isUnitary (k : ι) (hk : outBits k = m)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃)) :
    IsUnitary (routeLiveOracleTo3 (W := W) (Q := Q) (Resp := Resp) (qD := qD) x₁₀ k hk inj) := by
  subst hk
  exact involUnitary_isUnitaryLC fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- One quantum-oracle query step on `LiveJointState` parameterized by oracle operator `O`. -/
def liveOracleStep (O : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)) (j : ι) :
    QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  if hj1 : j = i₁ then
    let rU := liftAdvOp (m := m) (routeLiveOracleTo3 x₁₀ i₁ h1 Sum.inl)
    rU.comp (O.comp rU)
  else if hj2 : j = i₂ then
    let rU := liftAdvOp (m := m) (routeLiveOracleTo3 x₁₀ i₂ h2 (Sum.inr ∘ Sum.inl))
    rU.comp (O.comp rU)
  else if hj3 : j = i₃ then
    let rU := liftAdvOp (m := m) (routeLiveOracleTo3 x₁₀ i₃ h3 (Sum.inr ∘ Sum.inr))
    rU.comp (O.comp rU)
  else
    liftAdvOp (liftRight2 (liftLeft (multiXorOracle j (H_rest3 ⟨j, hj1, hj2, hj3⟩))))

/-- Quantum block `r` evolution operator parameterized by oracle operator `O`. -/
def liveBlockOpAux (O : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)) (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length →
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
        QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)
  | 0, _ => liftAdvOp (liftRight2 (ctrlLiveBlockUnitary A r ⟨0, Nat.zero_lt_succ _⟩))
  | n + 1, hn =>
      (liftAdvOp (liftRight2 (ctrlLiveBlockUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩))).comp
        ((liveOracleStep h1 h2 h3 x₁₀ H_rest3 O (A.sched r)[n]).comp
          (liveBlockOpAux O r n (Nat.le_of_succ_le hn)))

omit [Fintype ι] [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp] in
/-- `liveOracleStep` intertwines `compO m` and `stdO m` via `decompAllLift m`. -/
theorem decompAllLift_liveOracleStep (j : ι)
    (ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)) :
    decompAllLift m (liveOracleStep h1 h2 h3 x₁₀ H_rest3 (compO m) j ψ) =
      liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) j (decompAllLift m ψ) := by
  unfold liveOracleStep
  split_ifs <;>
    simp only [LinearMap.comp_apply, liftAdvOp_comm_decompAllLift, decompAllLift_compO]

/-- `liveBlockOpAux` intertwines `compO m` and `stdO m` via `decompAllLift m`. -/
theorem decompAllLift_liveBlockOpAux (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (ψ),
      decompAllLift m (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (compO m) r n hn ψ) =
        liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n hn (decompAllLift m ψ)
  | 0, _, ψ => by simp [liveBlockOpAux, liftAdvOp_comm_decompAllLift]
  | n + 1, hn, ψ => by
    simp only [liveBlockOpAux, LinearMap.comp_apply, liftAdvOp_comm_decompAllLift,
      decompAllLift_liveOracleStep,
      decompAllLift_liveBlockOpAux r n (Nat.le_of_succ_le hn)]

/-- Live state after `r` classical rounds parameterized by oracle operator `O` and round recorder `recOp`. -/
def liveStateAtAux
    (O : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃))
    (recOp : Fin qD → QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃))
    (init : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)) :
    (r : ℕ) → r ≤ qD → QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)
  | 0, _ => liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 O ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) init
  | r + 1, hr =>
      liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 O ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
        (recOp ⟨r, hr⟩ (liveStateAtAux O recOp init r (Nat.le_of_succ_le hr)))

/-- **True live-database interactive execution in the compressed DB basis (`runInteractiveLiveDB`).** -/
noncomputable def runInteractiveLiveDB :
    QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (compO m) (compRecordLiveRespUnitary A O_live)
    (liveCompInitState A x₁₀) qD (le_refl qD)

/-- **True live-database interactive execution in the standard purified basis (`runInteractiveLiveStd`).** -/
noncomputable def runInteractiveLiveStd :
    QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O_live)
    (liveStdInitState A x₁₀) qD (le_refl qD)

/-- **Exact unitary intertwining between `runInteractiveLiveDB` and `runInteractiveLiveStd`.** -/
theorem decompAllLift_liveStateAtAux : ∀ (r : ℕ) (hr : r ≤ qD),
    decompAllLift m
      (liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (compO m) (compRecordLiveRespUnitary A O_live)
        (liveCompInitState A x₁₀) r hr) =
      liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O_live)
        (liveStdInitState A x₁₀) r hr
  | 0, _ => by
    simp only [liveStateAtAux, decompAllLift_liveBlockOpAux]; rfl
  | r + 1, hr => by
    simp only [liveStateAtAux, decompAllLift_liveBlockOpAux,
      decompAllLift_compRecordLiveRespUnitary,
      decompAllLift_liveStateAtAux r (Nat.le_of_succ_le hr)]

/-- **Exact final-state intertwining:** `decompAllLift m (runInteractiveLiveDB ...) = runInteractiveLiveStd ...`. -/
theorem decompAllLift_runInteractiveLiveDB :
    decompAllLift m (runInteractiveLiveDB A h1 h2 h3 x₁₀ H_rest3 O_live) =
      runInteractiveLiveStd A h1 h2 h3 x₁₀ H_rest3 O_live :=
  decompAllLift_liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 O_live qD (le_refl qD)

include h12 h13 h23 in
omit [Fintype ι] [(j : ι) → Fintype (dom j)] [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp] in
/-- On a fixed total database `D = fun x => some (H x)`, `liveOracleStep (stdO m) j` acts as
`multiXorOracle j (mergeTables3 ... H_1 H_2 H_3 j)` and preserves ancilla cleanliness. -/
private theorem liveOracleStep_std_total
    (H : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m)
    (j : ι) (φ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃))
    (hclean : ∀ a b s, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φ (a, b, s, fun x => some (H x)) = 0) :
    let Hfam := mergeTables3 i₁ i₂ i₃ H_rest3
      (fun x => h1.symm ▸ H (Sum.inl x))
      (fun x => h2.symm ▸ H (Sum.inr (Sum.inl x)))
      (fun x => h3.symm ▸ H (Sum.inr (Sum.inr x)))
    ∀ a b s,
      liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) j φ (a, b, s, fun x => some (H x)) =
        if a = Sum.inl x₁₀ ∧ b = 0#m then
          liftLeft (multiXorOracle j (Hfam j))
            (WithLp.toLp 2 fun s' => φ (Sum.inl x₁₀, 0#m, s', fun x => some (H x))) s
        else 0 := by
  intro Hfam a b ⟨⟨reg, w⟩, rc⟩
  have hroute : ∀ (k : ι) (hk : outBits k = m)
      (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃))
      (Hk : dom k → BitVec (outBits k)) (hm : ∀ x, H (inj x) = hk ▸ Hk x),
      liftAdvOp (m := m) (routeLiveOracleTo3 x₁₀ k hk inj)
        (stdO m (liftAdvOp (m := m) (routeLiveOracleTo3 x₁₀ k hk inj) φ))
        (a, b, ((reg, w), rc), fun x => some (H x)) =
      if a = Sum.inl x₁₀ ∧ b = 0#m then
        liftLeft (multiXorOracle k Hk)
          (WithLp.toLp 2 fun s' => φ (Sum.inl x₁₀, 0#m, s', fun x => some (H x))) ((reg, w), rc)
      else 0 := by
    intro k hk inj Hk hm; subst hk
    rw [liftAdvOp_apply]
    change stdO (outBits k) (liftAdvOp (m := outBits k) (routeLiveOracleTo3 x₁₀ k rfl inj) φ)
      (swapVal (Sum.inl x₁₀) (inj (reg k).1) a, (reg k).2,
        ((Function.update reg k ((reg k).1, b), w), rc), fun x => some (H x)) = _
    change (liftAdvOp (m := outBits k) (routeLiveOracleTo3 x₁₀ k rfl inj) φ)
      (swapVal (Sum.inl x₁₀) (inj (reg k).1) a,
        (reg k).2 ^^^ H (swapVal (Sum.inl x₁₀) (inj (reg k).1) a),
        ((Function.update reg k ((reg k).1, b), w), rc), fun x => some (H x)) = _
    rw [liftAdvOp_apply]
    change φ (swapVal (Sum.inl x₁₀) (inj (Function.update reg k ((reg k).1, b) k).1)
        (swapVal (Sum.inl x₁₀) (inj (reg k).1) a),
        (Function.update reg k ((reg k).1, b) k).2,
        ((Function.update (Function.update reg k ((reg k).1, b)) k
          ((Function.update reg k ((reg k).1, b) k).1,
            (reg k).2 ^^^ H (swapVal (Sum.inl x₁₀) (inj (reg k).1) a)), w), rc),
        fun x => some (H x)) = _
    simp only [Function.update_self, Function.update_idem, swapVal_involutive]
    by_cases h : a = Sum.inl x₁₀ ∧ b = 0#(outBits k)
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, swapVal_left, hm]
      simp [liftLeft_apply, multiXorOracle_apply]
    · rw [ite_eq_right h]; exact hclean a b _ (not_and_or.mp h)
  unfold liveOracleStep
  by_cases hj1 : j = i₁
  · subst hj1; simp only [↓reduceDIte, Hfam, mergeTables3_one]
    exact hroute j h1 Sum.inl _ (fun x => by cases h1; rfl)
  · by_cases hj2 : j = i₂
    · subst hj2; simp only [h12.symm, ↓reduceDIte, Hfam, mergeTables3_two h12]
      exact hroute j h2 (Sum.inr ∘ Sum.inl) _ (fun x => by cases h2; rfl)
    · by_cases hj3 : j = i₃
      · subst hj3; simp only [h13.symm, h23.symm, ↓reduceDIte, Hfam, mergeTables3_three h13 h23]
        exact hroute j h3 (Sum.inr ∘ Sum.inr) _ (fun x => by cases h3; rfl)
      · simp only [hj1, hj2, hj3, ↓reduceDIte, Hfam, mergeTables3_other hj1 hj2 hj3]
        rw [liftAdvOp_apply]
        by_cases h : a = Sum.inl x₁₀ ∧ b = 0#m
        · rcases h with ⟨rfl, rfl⟩; simp [liftRight2]
        · rw [ite_eq_right h]
          change liftLeft (multiXorOracle j (H_rest3 ⟨j, hj1, hj2, hj3⟩))
            (WithLp.toLp 2 fun s' : LivePurifiedReg dom outBits W Q Resp qD =>
              φ (a, b, s', fun x => some (H x))) ((reg, w), rc) = 0
          have hsf : (WithLp.toLp 2 fun s' : LivePurifiedReg dom outBits W Q Resp qD =>
              φ (a, b, s', fun x => some (H x))) = 0 := by
            ext s'; exact hclean a b s' (not_and_or.mp h)
          rw [hsf, map_zero]; rfl

/-- On non-total databases, `liveStateAtAux (stdO m) (stdRecordLiveRespUnitary ...)` vanishes
identically — so `runInteractiveLiveDB` satisfies `ValidCompState`! -/
theorem validCompState_liveStateAtAux : ∀ (r : ℕ) (hr : r ≤ qD),
    ValidCompState
      (liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (compO m) (compRecordLiveRespUnitary A O_live)
        (liveCompInitState A x₁₀) r hr) := by
  have hlift_lr2_zero : ∀ (U : QState (LivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
        QState (LivePurifiedReg dom outBits W Q Resp qD))
      (ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃))
      (D : DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m),
      (∀ a b s, ψ (a, b, s, D) = 0) →
      ∀ a b s, liftAdvOp (m := m) (liftRight2 U) ψ (a, b, s, D) = 0 := fun U ψ D hψ a b s => by
    rw [liftAdvOp_apply]
    change U (WithLp.toLp 2 fun s' => ψ (a, b, s', D)) s = 0
    have hz : (WithLp.toLp 2 fun s' => ψ (a, b, s', D)) = 0 := by ext s'; exact hψ a b s'
    rw [hz, map_zero]; rfl
  have hblk_zero : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length) (φ)
      (D : DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m), (∀ a b s, φ (a, b, s, D) = 0) →
      ∀ a b s, liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n hn φ (a, b, s, D) = 0 := by
    intro r n; induction n with
    | zero =>
      intro _ φ D hz a b s
      exact hlift_lr2_zero _ φ D hz a b s
    | succ n ih =>
      intro hn φ D hz a b s
      have hz1 := ih (Nat.le_of_succ_le hn) φ D hz
      have hstd_zero : ∀ ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃),
          (∀ a' b' s', ψ (a', b', s', D) = 0) →
          ∀ a' b' s', stdO m ψ (a', b', s', D) = 0 := fun ψ hψ a' b' s' => by
        change (match D a' with | none => ψ (a', b', s', D) | some v => ψ (a', b' ^^^ v, s', D)) = 0
        cases D a' <;> exact hψ _ _ _
      have hz2 : ∀ a' b' s',
          liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
            (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ)
            (a', b', s', D) = 0 := by
        intro a' b' s'
        have hlift_zero : ∀ (U : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
              LivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ] _)
            (ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)),
            (∀ x y z, ψ (x, y, z, D) = 0) →
            ∀ x y z, liftAdvOp U ψ (x, y, z, D) = 0 := fun U ψ hψ x y z => by
          rw [liftAdvOp_apply]
          have hzt : (WithLp.toLp 2 fun t : CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
              LivePurifiedReg dom outBits W Q Resp qD => ψ (t.1, t.2.1, t.2.2, D)) = 0 := by
            ext ⟨x', y', z'⟩; exact hψ x' y' z'
          rw [hzt, map_zero]; rfl
        unfold liveOracleStep
        split_ifs
        · exact hlift_zero _ _ (hstd_zero _ (hlift_zero _ _ hz1)) _ _ _
        · exact hlift_zero _ _ (hstd_zero _ (hlift_zero _ _ hz1)) _ _ _
        · exact hlift_zero _ _ (hstd_zero _ (hlift_zero _ _ hz1)) _ _ _
        · exact hlift_lr2_zero _ _ D hz1 _ _ _
      exact hlift_lr2_zero _ _ D hz2 a b s
  intro r; induction r with
  | zero =>
    intro _ a b s D hntot
    rw [decompAllLift_liveStateAtAux]
    exact hblk_zero _ _ _ _ D (fun a' b' s' => by simp [liveStdInitState_apply, hntot]) a b s
  | succ r ih =>
    intro hr a b s D hntot
    rw [decompAllLift_liveStateAtAux]
    refine hblk_zero _ _ _ _ D (fun a' b' s' => ?_) a b s
    rw [← decompAllLift_liveStateAtAux]
    exact ih (Nat.le_of_succ_le hr) _ _ _ D hntot

/-- **The final live compressed-DB state satisfies `ValidCompState`.** -/
theorem validCompState_runInteractiveLiveDB :
    ValidCompState (runInteractiveLiveDB A h1 h2 h3 x₁₀ H_rest3 O_live) :=
  validCompState_liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 O_live qD (le_refl qD)

include h12 h13 h23 in
/-- Fiber correspondence between `liveStateAtAux (stdO m)` on a total database `H` and
`branchStateAux` running `A` against the **live** table `mergeTables3 ... H₁ H₂ H₃` AND the
**live** classical oracle `O_live H`. -/
private theorem liveStateAt_std_fiber
    (H : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) :
    let Hfam := mergeTables3 i₁ i₂ i₃ H_rest3
      (fun x => h1.symm ▸ H (Sum.inl x))
      (fun x => h2.symm ▸ H (Sum.inr (Sum.inl x)))
      (fun x => h3.symm ▸ H (Sum.inr (Sum.inr x)))
    let O_H : Fin qD → Q → Resp := fun _ => O_live H
    let c : ℂ := ((1 / Real.sqrt (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) : ℝ) : ℂ)
    ∀ (r : ℕ) (hr : r ≤ qD),
      let ψr := liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m)
        (stdRecordLiveRespUnitary A O_live) (liveStdInitState A x₁₀) r hr
      (∀ a b s, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψr (a, b, s, fun x => some (H x)) = 0) ∧
      (∀ (qs : Fin r → Q) (s : MultiReg dom outBits W),
        ψr (Sum.inl x₁₀, 0#m, (s, partialLiveRecord (realizeTranscript hr O_H qs)),
            fun x => some (H x)) =
          c * branchStateAux A Hfam O_H r hr qs s) ∧
      (∀ (rec : Fin qD → Option (Q × Resp)),
        (¬ ∃ qs : Fin r → Q, rec = partialLiveRecord (realizeTranscript hr O_H qs)) →
        ∀ s : MultiReg dom outBits W, ψr (Sum.inl x₁₀, 0#m, (s, rec), fun x => some (H x)) = 0) := by
  intro Hfam O_H c
  have hblk_aux : ∀ (r : Fin (qD + 1)) (φ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)),
      (∀ a b s, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φ (a, b, s, fun x => some (H x)) = 0) →
      ∀ (n : ℕ) (hn : n ≤ (A.sched r).length),
        let φn := liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n hn φ
        (∀ a b s, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φn (a, b, s, fun x => some (H x)) = 0) ∧
        (∀ (rec : Fin qD → Option (Q × Resp)) (τ : Transcript Q Resp r.val),
          readLivePrefix? (Nat.le_of_lt_succ r.isLt) rec = some τ →
          ∀ s : MultiReg dom outBits W,
            φn (Sum.inl x₁₀, 0#m, (s, rec), fun x => some (H x)) =
              runBlockOpAux Hfam (A.sched r) (A.blockUnitaries r τ) n hn
                (WithLp.toLp 2 fun s' => φ (Sum.inl x₁₀, 0#m, (s', rec), fun x => some (H x))) s) ∧
        (∀ (rec : Fin qD → Option (Q × Resp)), (∀ s', φ (Sum.inl x₁₀, 0#m, (s', rec), fun x => some (H x)) = 0) →
          ∀ s : MultiReg dom outBits W, φn (Sum.inl x₁₀, 0#m, (s, rec), fun x => some (H x)) = 0) := by
    intro r φ hcl n; induction n with
    | zero =>
      intro _
      refine ⟨fun a b s ha => ?_, fun rec τ hread s => ?_, fun rec hz s => ?_⟩
      · rw [liveBlockOpAux, liftAdvOp_apply]
        change ctrlLiveBlockUnitary A r ⟨0, Nat.zero_lt_succ _⟩
          (WithLp.toLp 2 fun s' => φ (a, b, s', fun x => some (H x))) s = 0
        have hz : (WithLp.toLp 2 fun s' => φ (a, b, s', fun x => some (H x))) = 0 := by
          ext s'; exact hcl a b s' ha
        rw [hz, map_zero]; rfl
      · simp [liveBlockOpAux, liftAdvOp_apply, liftRight2, ctrlLiveBlockUnitary,
          ctrlFiberOp_apply, hread, runBlockOpAux]
      · have hz' : (WithLp.toLp 2 fun s' => φ (Sum.inl x₁₀, 0#m, (s', rec), fun x => some (H x))) = 0 := by
          ext s'; exact hz s'
        simp [liveBlockOpAux, liftAdvOp_apply, liftRight2, ctrlLiveBlockUnitary,
          ctrlFiberOp_apply, hz']
    | succ n ih =>
      intro hn
      obtain ⟨ih_cl, ih_eq, ih_z⟩ := ih (Nat.le_of_succ_le hn)
      have hst := liveOracleStep_std_total h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 H (A.sched r)[n]
        (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ) ih_cl
      refine ⟨fun a b s ha => ?_, fun rec τ hread s => ?_, fun rec hz s => ?_⟩
      · rw [liveBlockOpAux, LinearMap.comp_apply, LinearMap.comp_apply, liftAdvOp_apply]
        change ctrlLiveBlockUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩
          (WithLp.toLp 2 fun s' =>
            liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
              (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ)
              (a, b, s', fun x => some (H x))) s = 0
        have hz : (WithLp.toLp 2 fun s' =>
            liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
              (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ)
              (a, b, s', fun x => some (H x))) = 0 := by
          ext s'; rw [hst a b s']; have : ¬ (a = Sum.inl x₁₀ ∧ b = 0#m) := by
            rcases ha with ha | hb <;> simp [*]
          simp [this]
        rw [hz, map_zero]; rfl
      · simp only [liveBlockOpAux, LinearMap.comp_apply, liftAdvOp_apply, liftRight2,
          LinearMap.coe_mk, AddHom.coe_mk, ctrlLiveBlockUnitary, ctrlFiberOp_apply, hread,
          runBlockOpAux]
        refine congrArg (fun v => A.blockUnitaries r τ ⟨n + 1, Nat.lt_succ_of_le hn⟩ v s) ?_
        ext s'
        rw [hst (Sum.inl x₁₀) (0#m) (s', rec), ite_eq_left ⟨rfl, rfl⟩, liftLeft_apply]
        refine congrArg (fun v => multiXorOracle (A.sched r)[n] (Hfam (A.sched r)[n]) v s') ?_
        ext s''; exact ih_eq rec τ hread s''
      · have hz' : (WithLp.toLp 2 fun s' =>
            liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
              (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ)
              (Sum.inl x₁₀, 0#m, (s', rec), fun x => some (H x))) = 0 := by
          ext s'
          rw [hst (Sum.inl x₁₀) (0#m) (s', rec), ite_eq_left ⟨rfl, rfl⟩, liftLeft_apply]
          have : (WithLp.toLp 2 fun s'' =>
              liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ
                (Sum.inl x₁₀, 0#m, (s'', rec), fun x => some (H x))) = 0 := by
            ext s''; exact ih_z rec hz s''
          rw [this, map_zero]
        change (ctrlFiberOp fun rec' => match readLivePrefix? (Nat.le_of_lt_succ r.isLt) rec' with
            | none => LinearMap.id | some τ => A.blockUnitaries r τ ⟨n + 1, Nat.lt_succ_of_le hn⟩)
          (WithLp.toLp 2 fun s' : LivePurifiedReg dom outBits W Q Resp qD =>
            liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
              (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ)
              (Sum.inl x₁₀, 0#m, s', fun x => some (H x))) (s, rec) = 0
        rw [ctrlFiberOp_apply]
        cases readLivePrefix? (Nat.le_of_lt_succ r.isLt) rec with
        | none => exact congrArg (· s) hz'
        | some τ =>
          change A.blockUnitaries r τ ⟨n + 1, Nat.lt_succ_of_le hn⟩
            (WithLp.toLp 2 fun s' =>
              liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
                (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) φ)
                (Sum.inl x₁₀, 0#m, (s', rec), fun x => some (H x))) s = 0
          rw [hz', map_zero]; rfl
  intro r; induction r with
  | zero =>
    intro hr
    have hcl0 : ∀ a b s, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) →
        liveStdInitState A x₁₀ (a, b, s, fun x => some (H x)) = 0 := fun a b s ha => by
      rw [liveStdInitState_apply]
      have : ¬ (a = Sum.inl x₁₀ ∧ b = 0#m ∧ s.2 = fun _ => none) := by
        rcases ha with ha | hb <;> simp [*]
      simp [this]
    obtain ⟨hc, he, hz⟩ := hblk_aux ⟨0, Nat.zero_lt_succ qD⟩ (liveStdInitState A x₁₀) hcl0 _ (le_refl _)
    refine ⟨hc, fun qs s => ?_, fun rec hnot s => ?_⟩
    · have hτ : realizeTranscript hr O_H qs = Fin.elim0 := funext fun k => Fin.elim0 k
      have hpr : partialLiveRecord (qD := qD) (realizeTranscript hr O_H qs) = fun _ => none :=
        funext fun _ => by simp [partialLiveRecord]
      have hq0 : qs = Fin.elim0 := funext fun k => Fin.elim0 k
      subst hq0
      have hfib : (WithLp.toLp 2 fun s' =>
          liveStdInitState A x₁₀ (Sum.inl x₁₀, 0#m, (s', partialLiveRecord (realizeTranscript hr O_H Fin.elim0)),
            fun x => some (H x))) = c • A.initState := by
        ext s'; simp [liveStdInitState_apply, IsTotalDB, hpr, c, mul_comm]
      have hread := readLivePrefix_partialLiveRecord (qD := qD) (Nat.zero_le qD)
        (realizeTranscript hr O_H Fin.elim0)
      change liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _)
        (liveStdInitState A x₁₀) _ = _
      rw [he _ _ hread s, hfib, map_smul, hτ]; rfl
    · refine hz rec (fun s' => ?_) s
      have hne : rec ≠ fun _ => none := fun h => hnot ⟨Fin.elim0, by
        rw [h]; funext j; simp [partialLiveRecord]⟩
      simp [liveStdInitState_apply, hne]
  | succ r ih =>
    intro hr
    obtain ⟨ih_cl, ih_eq, ih_z⟩ := ih (Nat.le_of_succ_le hr)
    have hrec_cl : ∀ a b s, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) →
        stdRecordLiveRespUnitary A O_live ⟨r, hr⟩
          (liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O_live)
            (liveStdInitState A x₁₀) r (Nat.le_of_succ_le hr))
          (a, b, s, fun x => some (H x)) = 0 := fun a b ⟨s, rec⟩ ha =>
      ih_cl a b _ ha
    obtain ⟨hc, he, hz⟩ := hblk_aux ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ hrec_cl _ (le_refl _)
    refine ⟨hc, fun qs s => ?_, fun rec hnot s => ?_⟩
    · have hread := readLivePrefix_partialLiveRecord (qD := qD) hr (realizeTranscript hr O_H qs)
      change liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
        (stdRecordLiveRespUnitary A O_live ⟨r, hr⟩ _) _ = _
      rw [he _ _ hread s]
      have hfib : (WithLp.toLp 2 fun s' =>
          stdRecordLiveRespUnitary A O_live ⟨r, hr⟩
            (liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O_live)
              (liveStdInitState A x₁₀) r (Nat.le_of_succ_le hr))
            (Sum.inl x₁₀, 0#m, (s', partialLiveRecord (realizeTranscript hr O_H qs)),
              fun x => some (H x))) =
          c • coordProj {s' | A.queryExtract ⟨r, hr⟩ s' = qs (Fin.last r)}
            (branchStateAux A Hfam O_H r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc)) := by
        ext s'
        change liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O_live)
          (liveStdInitState A x₁₀) r (Nat.le_of_succ_le hr)
          (Sum.inl x₁₀, 0#m,
            (s', Function.update (partialLiveRecord (realizeTranscript hr O_H qs)) ⟨r, hr⟩
              (swapVal none (some (A.queryExtract ⟨r, hr⟩ s', O_live (dbToTable fun x => some (H x))
                (A.queryExtract ⟨r, hr⟩ s')))
                (partialLiveRecord (realizeTranscript hr O_H qs) ⟨r, hr⟩))),
            fun x => some (H x)) = _
        rw [dbToTable_some]
        have hslot : partialLiveRecord (qD := qD) (realizeTranscript hr O_H qs) ⟨r, hr⟩ =
            some (qs (Fin.last r), O_live H (qs (Fin.last r))) := by
          simp [partialLiveRecord, realizeTranscript, O_H, Fin.last]
        rw [hslot]
        by_cases hq : A.queryExtract ⟨r, hr⟩ s' = qs (Fin.last r)
        · rw [hq, swapVal_right]
          have hupd : Function.update (partialLiveRecord (qD := qD) (realizeTranscript hr O_H qs))
              ⟨r, hr⟩ none =
              partialLiveRecord (realizeTranscript (Nat.le_of_succ_le hr) O_H (fun k => qs k.castSucc)) := by
            funext j
            by_cases hj : j = ⟨r, hr⟩
            · subst hj; simp [partialLiveRecord]
            · rw [Function.update_of_ne hj]
              have hne : j.val ≠ r := fun e => hj (Fin.ext e)
              by_cases hlt : j.val < r <;>
                simp [partialLiveRecord, hlt, realizeTranscript,
                  show j.val < r + 1 ↔ j.val < r by omega]
          rw [hupd, ih_eq (fun k => qs k.castSucc) s']
          simp [coordProj_apply, hq]
        · have hsw : swapVal none (some (A.queryExtract ⟨r, hr⟩ s',
              O_live H (A.queryExtract ⟨r, hr⟩ s')))
              (some (qs (Fin.last r), O_live H (qs (Fin.last r)))) =
              some (qs (Fin.last r), O_live H (qs (Fin.last r))) :=
            Equiv.swap_apply_of_ne_of_ne (by simp) fun e => hq (congrArg Prod.fst (Option.some.inj e)).symm
          rw [hsw, ← hslot, Function.update_eq_self]
          simp only [PiLp.smul_apply, smul_eq_mul, coordProj_apply, Set.mem_ofPred_eq, hq,
            ↓reduceIte, mul_zero]
          exact ih_z (partialLiveRecord (realizeTranscript hr O_H qs))
            (fun ⟨_, hrec⟩ => by
              have := congrFun hrec ⟨r, hr⟩
              simp [partialLiveRecord] at this) s'
      rw [hfib, map_smul]; rfl
    · refine hz rec (fun s' => ?_) s
      change liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O_live)
        (liveStdInitState A x₁₀) r (Nat.le_of_succ_le hr)
        (Sum.inl x₁₀, 0#m,
          (s', Function.update rec ⟨r, hr⟩
            (swapVal none (some (A.queryExtract ⟨r, hr⟩ s', O_live H (A.queryExtract ⟨r, hr⟩ s')))
              (rec ⟨r, hr⟩))),
          fun x => some (H x)) = 0
      refine ih_z _ (fun ⟨qsPrev, hprev⟩ => ?_) s'
      have hslot : swapVal none (some (A.queryExtract ⟨r, hr⟩ s', O_live H (A.queryExtract ⟨r, hr⟩ s')))
          (rec ⟨r, hr⟩) = none := by
        simpa [partialLiveRecord] using congrFun hprev ⟨r, hr⟩
      have hrec_r : rec ⟨r, hr⟩ = some (A.queryExtract ⟨r, hr⟩ s', O_live H (A.queryExtract ⟨r, hr⟩ s')) := by
        have := congrArg (swapVal none (some (A.queryExtract ⟨r, hr⟩ s', O_live H (A.queryExtract ⟨r, hr⟩ s')))) hslot
        rwa [swapVal_involutive, swapVal_left] at this
      apply hnot
      refine ⟨snocFin qsPrev (A.queryExtract ⟨r, hr⟩ s'), funext fun j => ?_⟩
      by_cases hj : j = ⟨r, hr⟩
      · subst hj; simp [partialLiveRecord, realizeTranscript, O_H, snocFin, hrec_r]
      · have h1 := (Function.update_of_ne hj _ _).symm.trans (congrFun hprev j)
        have hne : j.val ≠ r := fun e => hj (Fin.ext e)
        rw [h1]
        by_cases hlt : j.val < r <;>
          simp [partialLiveRecord, hlt, realizeTranscript, O_H, snocFin,
            show j.val < r + 1 ↔ j.val < r by omega]

include h12 h13 h23 in
/-- **Exact Live-Database Uniform-Average Equivalence.**
Measuring `liftAdvOp liveOutProj` on `runInteractiveLiveDB` (where `O_Dec` coherently evaluates
`O_live` against the **live** oracle register) equals the exact uniform average over all triples
`(H₁, H₂, H₃)` of `interactiveProb` with classical oracle `O_live (pack3 H₁ H₂ H₃)`. -/
theorem liveDB_equiv_uniform_interactiveProb :
    measProb (liftAdvOp (m := m) (liveOutProj (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) A))
        (runInteractiveLiveDB A h1 h2 h3 x₁₀ H_rest3 O_live) =
      (∑ H : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m,
        let Hfam := mergeTables3 i₁ i₂ i₃ H_rest3
          (fun x => h1.symm ▸ H (Sum.inl x))
          (fun x => h2.symm ▸ H (Sum.inr (Sum.inl x)))
          (fun x => h3.symm ▸ H (Sum.inr (Sum.inr x)))
        interactiveProb A Hfam (fun _ => O_live H)) /
      (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) := by
    rw [Fintype.card_fun, card_bitVec]; positivity
  unfold measProb
  rw [← (decompAllLift_isUnitary m).norm_sq_eq, liftAdvOp_comm_decompAllLift,
    decompAllLift_runInteractiveLiveDB, QState.norm_sq_eq]
  set ψstd := runInteractiveLiveStd A h1 h2 h3 x₁₀ H_rest3 O_live
  have houter : ∑ t : LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃,
        ‖liftAdvOp (liveOutProj A) ψstd t‖ ^ 2 =
      ∑ D : DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m,
        ∑ s : CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
            LivePurifiedReg dom outBits W Q Resp qD,
          ‖liftAdvOp (liveOutProj A) ψstd (s.1, s.2.1, s.2.2, D)‖ ^ 2 := by
    let e : LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃ ≃
        DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m ×
          (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
            LivePurifiedReg dom outBits W Q Resp qD) :=
      ⟨fun t => (t.2.2.2, (t.1, t.2.1, t.2.2.1)),
       fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1),
       fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e _ (fun p => ‖liftAdvOp (liveOutProj A) ψstd (p.2.1, p.2.2.1, p.2.2.2, p.1)‖ ^ 2)
      (fun ⟨_, _, _, _⟩ => rfl), Fintype.sum_prod_type]
  rw [houter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsTotalDB (X := CompDom3 (dom i₁) (dom i₂) (dom i₃)) (m := m))]
  have hntot0 : ∑ D ∈ Finset.univ.filter (fun D => ¬ IsTotalDB D),
      ∑ s : CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
          LivePurifiedReg dom outBits W Q Resp qD,
        ‖liftAdvOp (liveOutProj A) ψstd (s.1, s.2.1, s.2.2, D)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun p _ => by
      rcases p with ⟨a, b, s⟩
      have hz : (WithLp.toLp 2 fun t : CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
            LivePurifiedReg dom outBits W Q Resp qD => ψstd (t.1, t.2.1, t.2.2, D)) = 0 := by
        ext ⟨a', b', s'⟩
        have hv := validCompState_runInteractiveLiveDB A h1 h2 h3 x₁₀ H_rest3 O_live
          a' b' s' D (Finset.mem_filter.mp hD).2
        rwa [decompAllLift_runInteractiveLiveDB] at hv
      rw [liftAdvOp_apply, hz, map_zero]
      simp only [PiLp.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  rw [hntot0, add_zero]
  have hbij : ∑ D ∈ Finset.univ.filter (IsTotalDB (X := CompDom3 (dom i₁) (dom i₂) (dom i₃)) (m := m)),
        ∑ s : CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
            LivePurifiedReg dom outBits W Q Resp qD,
          ‖liftAdvOp (liveOutProj A) ψstd (s.1, s.2.1, s.2.2, D)‖ ^ 2 =
      ∑ H : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m,
        ∑ s : CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
            LivePurifiedReg dom outBits W Q Resp qD,
          ‖liftAdvOp (liveOutProj A) ψstd (s.1, s.2.1, s.2.2, fun x => some (H x))‖ ^ 2 :=
    (Finset.sum_bij (fun (H : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) _ =>
      fun x => some (H x))
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩)
    (fun _ _ _ _ h => funext fun x => Option.some.inj (congrFun h x))
    (fun D hD =>
      let ht : ∀ x, (D x).isSome := (Finset.mem_filter.mp hD).2
      ⟨fun x => Option.get (D x) (ht x), Finset.mem_univ _, funext fun x => Option.some_get (ht x)⟩)
    (fun _ _ => rfl)).symm
  rw [hbij, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  obtain ⟨hcl, heq, hz⟩ := liveStateAt_std_fiber A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_live H qD (le_refl qD)
  set Hfam := mergeTables3 i₁ i₂ i₃ H_rest3
    (fun x => h1.symm ▸ H (Sum.inl x))
    (fun x => h2.symm ▸ H (Sum.inr (Sum.inl x)))
    (fun x => h3.symm ▸ H (Sum.inr (Sum.inr x)))
  set O_H : Fin qD → Q → Resp := fun _ => O_live H
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (Sum.inl x₁₀)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0#m)]
    · rw [Fintype.sum_prod_type_right,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun rec : Fin qD → Option (Q × Resp) =>
            ∃ qs : Fin qD → Q, rec = partialLiveRecord (realizeTranscript (le_refl qD) O_H qs))]
      have hbad0 : ∑ rec ∈ Finset.univ.filter (fun rec : Fin qD → Option (Q × Resp) =>
            ¬ ∃ qs : Fin qD → Q, rec = partialLiveRecord (realizeTranscript (le_refl qD) O_H qs)),
          ∑ s : MultiReg dom outBits W,
            ‖liftAdvOp (liveOutProj A) ψstd (Sum.inl x₁₀, 0#m, (s, rec), fun x => some (H x))‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun s _ => by
          have hfib : (WithLp.toLp 2 fun s' =>
              ψstd (Sum.inl x₁₀, 0#m, (s', rec), fun x => some (H x))) = 0 := by
            ext s'; exact hz rec (Finset.mem_filter.mp hrec).2 s'
          rw [liftAdvOp_apply]
          change ‖(ctrlFiberOp fun rec' => match readLivePrefix? (le_refl qD) rec' with
              | none => 0 | some τ => A.outProj τ)
            (WithLp.toLp 2 fun s' : LivePurifiedReg dom outBits W Q Resp qD =>
              ψstd (Sum.inl x₁₀, 0#m, s', fun x => some (H x))) (s, rec)‖ ^ 2 = 0
          rw [ctrlFiberOp_apply]
          cases readLivePrefix? (le_refl qD) rec with
          | none => simp
          | some τ =>
            change ‖A.outProj τ (WithLp.toLp 2 fun s' =>
              ψstd (Sum.inl x₁₀, 0#m, (s', rec), fun x => some (H x))) s‖ ^ 2 = 0
            rw [hfib, map_zero]; simp
      rw [hbad0, add_zero]
      unfold interactiveProb; rw [Finset.sum_div]; symm
      refine Finset.sum_bij (fun qs _ => partialLiveRecord (qD := qD) (realizeTranscript (le_refl qD) O_H qs))
        (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩)
        (fun qs₁ _ qs₂ _ h => funext fun k => by
          have := congrFun h k; simp [partialLiveRecord, realizeTranscript, k.isLt] at this; exact this.1)
        (fun _ hrec => by rcases (Finset.mem_filter.mp hrec).2 with ⟨qs, rfl⟩; exact ⟨qs, Finset.mem_univ _, rfl⟩)
        (fun qs _ => ?_)
      have hfib : (WithLp.toLp 2 fun s' =>
          ψstd (Sum.inl x₁₀, 0#m, (s', partialLiveRecord (realizeTranscript (le_refl qD) O_H qs)),
            fun x => some (H x))) =
          ((1 / Real.sqrt (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) : ℝ) : ℂ) •
            branchStateAux A Hfam O_H qD (le_refl qD) qs := by
        ext s'; exact heq qs s'
      rw [measProb, QState.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      have happ : liftAdvOp (liveOutProj A) ψstd
          (Sum.inl x₁₀, 0#m, (s, partialLiveRecord (realizeTranscript (le_refl qD) O_H qs)),
            fun x => some (H x)) =
          ((1 / Real.sqrt (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) : ℝ) : ℂ) *
            A.outProj (realizeTranscript (le_refl qD) O_H qs)
              (branchStateAux A Hfam O_H qD (le_refl qD) qs) s := by
        rw [liftAdvOp_apply]
        change (ctrlFiberOp fun rec' => match readLivePrefix? (le_refl qD) rec' with
            | none => 0 | some τ => A.outProj τ)
          (WithLp.toLp 2 fun s' : LivePurifiedReg dom outBits W Q Resp qD =>
            ψstd (Sum.inl x₁₀, 0#m, s', fun x => some (H x)))
          (s, partialLiveRecord (realizeTranscript (le_refl qD) O_H qs)) = _
        rw [ctrlFiberOp_apply, readLivePrefix_partialLiveRecord, hfib, map_smul]; rfl
      rw [happ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hcard_pos)),
        div_pow, one_pow, Real.sq_sqrt (le_of_lt hcard_pos), one_div_mul_eq_div]
      rfl
    · intro b _ hne; exact Finset.sum_eq_zero fun ⟨s, rec⟩ _ => by
        rw [liftAdvOp_apply]
        change ‖(ctrlFiberOp fun rec' => match readLivePrefix? (le_refl qD) rec' with
            | none => 0 | some τ => A.outProj τ)
          (WithLp.toLp 2 fun s' : LivePurifiedReg dom outBits W Q Resp qD =>
            ψstd (Sum.inl x₁₀, b, s', fun x => some (H x))) (s, rec)‖ ^ 2 = 0
        have hfib : (WithLp.toLp 2 fun s' => ψstd (Sum.inl x₁₀, b, (s', rec), fun x => some (H x))) = 0 := by
          ext s'; exact hcl (Sum.inl x₁₀) b (s', rec) (Or.inr hne)
        rw [ctrlFiberOp_apply]
        cases readLivePrefix? (le_refl qD) rec with
        | none => simp
        | some τ =>
          change ‖A.outProj τ (WithLp.toLp 2 fun s' =>
            ψstd (Sum.inl x₁₀, b, (s', rec), fun x => some (H x))) s‖ ^ 2 = 0
          rw [hfib, map_zero]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ hne; exact Finset.sum_eq_zero fun ⟨b, s, rec⟩ _ => by
        rw [liftAdvOp_apply]
        change ‖(ctrlFiberOp fun rec' => match readLivePrefix? (le_refl qD) rec' with
            | none => 0 | some τ => A.outProj τ)
          (WithLp.toLp 2 fun s' : LivePurifiedReg dom outBits W Q Resp qD =>
            ψstd (a, b, s', fun x => some (H x))) (s, rec)‖ ^ 2 = 0
        have hfib : (WithLp.toLp 2 fun s' => ψstd (a, b, (s', rec), fun x => some (H x))) = 0 := by
          ext s'; exact hcl a b (s', rec) (Or.inl hne)
        rw [ctrlFiberOp_apply]
        cases readLivePrefix? (le_refl qD) rec with
        | none => simp
        | some τ =>
          change ‖A.outProj τ (WithLp.toLp 2 fun s' =>
            ψstd (a, b, (s', rec), fun x => some (H x))) s‖ ^ 2 = 0
          rw [hfib, map_zero]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

end LiveExec

/-! ## Section 4: Ancilla-compiled live `O_Dec^{U12}` and internal collision discharge -/

/-- Workspace with 3 auxiliary `BitVec m` ancillas `(a_ct, a_pk, a_fo)` used to evaluate live
`O_Dec^{U12}` coherently via `compO m` (2 queries per slice per round: compute + uncompute). -/
abbrev LiveAncillaReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ)
    (W Q Resp : Type) (qD m : ℕ) :=
  (BitVec m × BitVec m × BitVec m) × LivePurifiedReg dom outBits W Q Resp qD

/-- Full joint state space for ancilla-compiled live `O_Dec^{U12}`. -/
abbrev LiveAncillaJoint {ι : Type} (dom : ι → Type) (outBits : ι → ℕ)
    (W Q Resp : Type) (qD m : ℕ) (i₁ i₂ i₃ : ι) :=
  CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
    LiveAncillaReg dom outBits W Q Resp qD m ×
    DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m

/-- Specification of a 3-stage adaptive live oracle (`O_Dec^{U12}`):
1. Query `H_1` at `arg1 q` to get `a₁`.
2. Query `H_2` at `arg2 q a₁` to get `a₂`.
3. Query `H_3` at `arg3 q a₁ a₂` to get `a₃`.
4. Return `eval q a₁ a₂ a₃`. -/
structure ThreeStageLiveOracle (D₁ D₂ D₃ Q Resp : Type) (m : ℕ) where
  arg1 : Q → D₁
  arg2 : Q → BitVec m → D₂
  arg3 : Q → BitVec m → BitVec m → D₃
  eval : Q → BitVec m → BitVec m → BitVec m → Resp

/-- Evaluate a `ThreeStageLiveOracle` on a full `CompDom3` table `H`. -/
def ThreeStageLiveOracle.run {D₁ D₂ D₃ Q Resp : Type} {m : ℕ}
    (O : ThreeStageLiveOracle D₁ D₂ D₃ Q Resp m)
    (H : CompDom3 D₁ D₂ D₃ → BitVec m) (q : Q) : Resp :=
  let a₁ := H (Sum.inl (O.arg1 q))
  let a₂ := H (Sum.inr (Sum.inl (O.arg2 q a₁)))
  let a₃ := H (Sum.inr (Sum.inr (O.arg3 q a₁ a₂)))
  O.eval q a₁ a₂ a₃

/-- Xiphos's exact guarded `decapU12Oracle` expressed as a `ThreeStageLiveOracle` over
`XiphosCompDom3 T` (zero difference from `Xiphos.Security.decapU12Oracle`!). -/
def xiphosThreeStageLiveOracle {T : XiphosTypes} {m : ℕ}
    (alg : XiphosAlg T) (codec : XiphosOracleCodec T m)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T)
    (baseRest : OtherTables3 XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct .H_pk .H_FO) :
    ThreeStageLiveOracle T.Ct T.Pk (T.Msg × T.PkHash) (DecapQuery T) (U12Outcome T.Note) m where
  arg1 q := q.ctX
  arg2 q a₁ :=
    let msg := alg.pkeDecrypt s q.ctX
    let ssX := codec.toSharedSecret (baseRest ⟨.H_ss, by decide, by decide, by decide⟩ (msg, codec.toCtHash a₁))
    let k := codec.toAeadKey (baseRest ⟨.H_KDF, by decide, by decide, by decide⟩ (alg.kaAgree ivkC q.epk, q.epk, ssX))
    match alg.aeadDecrypt k q.aeadCt with
    | none => alg.derivePk s (rhoOf alg.zeroDiv)
    | some pt => alg.derivePk s (rhoOf (alg.extractDiv pt))
  arg3 q _ a₂ := (alg.pkeDecrypt s q.ctX, codec.toPkHash a₂)
  eval q a₁ a₂ a₃ :=
    letI : DecidableEq T.Ct := T.decEqCt
    if q = challenge then .botStage1
    else
      let msg := alg.pkeDecrypt s q.ctX
      let ssX := codec.toSharedSecret (baseRest ⟨.H_ss, by decide, by decide, by decide⟩ (msg, codec.toCtHash a₁))
      let k := codec.toAeadKey (baseRest ⟨.H_KDF, by decide, by decide, by decide⟩ (alg.kaAgree ivkC q.epk, q.epk, ssX))
      match alg.aeadDecrypt k q.aeadCt with
      | none => .botStage1
      | some pt =>
        let pk := alg.derivePk s (rhoOf (alg.extractDiv pt))
        if q.ctX = alg.pkeEncrypt (codec.toFoRand a₃) pk msg then
          match alg.checkNote ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1

/-- Exact agreement: `(xiphosThreeStageLiveOracle ...).run H3 q` equals
`decapU12Oracle alg s rhoOf ivkC challenge (codec.toTables (mergeTables3 ... baseRest ...)) q`. -/
theorem xiphosThreeStageLiveOracle_run_eq {T : XiphosTypes} {m : ℕ}
    (alg : XiphosAlg T) (codec : XiphosOracleCodec T m)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T)
    (baseRest : OtherTables3 XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct .H_pk .H_FO)
    (H3 : XiphosCompDom3 T → BitVec m) (q : DecapQuery T) :
    (xiphosThreeStageLiveOracle alg codec s rhoOf ivkC challenge baseRest).run H3 q =
      decapU12Oracle alg s rhoOf ivkC challenge
        (codec.toTables (mergeTables3 .H_ct .H_pk .H_FO baseRest
          (fun c => H3 (Sum.inl c))
          (fun p => H3 (Sum.inr (Sum.inl p)))
          (fun x => H3 (Sum.inr (Sum.inr x))))) q := by
  unfold xiphosThreeStageLiveOracle ThreeStageLiveOracle.run decapU12Oracle decapU12With
    XiphosOracleCodec.toTables
  by_cases hch : q = challenge
  · simp [hch]
  · dsimp only
    rw [ite_eq_right hch, ite_eq_right hch]
    have h1eq : mergeTables3 XiphosOracleId.H_ct XiphosOracleId.H_pk XiphosOracleId.H_FO baseRest
        (fun c => H3 (Sum.inl c)) (fun p => H3 (Sum.inr (Sum.inl p)))
        (fun x => H3 (Sum.inr (Sum.inr x))) XiphosOracleId.H_ct = fun c => H3 (Sum.inl c) :=
      mergeTables3_one ..
    have h2eq : mergeTables3 XiphosOracleId.H_ct XiphosOracleId.H_pk XiphosOracleId.H_FO baseRest
        (fun c => H3 (Sum.inl c)) (fun p => H3 (Sum.inr (Sum.inl p)))
        (fun x => H3 (Sum.inr (Sum.inr x))) XiphosOracleId.H_pk =
        fun p => H3 (Sum.inr (Sum.inl p)) :=
      mergeTables3_two (by rintro ⟨⟩) ..
    have h3eq : mergeTables3 XiphosOracleId.H_ct XiphosOracleId.H_pk XiphosOracleId.H_FO baseRest
        (fun c => H3 (Sum.inl c)) (fun p => H3 (Sum.inr (Sum.inl p)))
        (fun x => H3 (Sum.inr (Sum.inr x))) XiphosOracleId.H_FO =
        fun x => H3 (Sum.inr (Sum.inr x)) :=
      mergeTables3_three (by rintro ⟨⟩) (by rintro ⟨⟩) ..
    have hsseq : mergeTables3 XiphosOracleId.H_ct XiphosOracleId.H_pk XiphosOracleId.H_FO baseRest
        (fun c => H3 (Sum.inl c)) (fun p => H3 (Sum.inr (Sum.inl p)))
        (fun x => H3 (Sum.inr (Sum.inr x))) XiphosOracleId.H_ss =
        baseRest ⟨XiphosOracleId.H_ss, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩ :=
      mergeTables3_other (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ..
    have hkdfeq : mergeTables3 XiphosOracleId.H_ct XiphosOracleId.H_pk XiphosOracleId.H_FO baseRest
        (fun c => H3 (Sum.inl c)) (fun p => H3 (Sum.inr (Sum.inl p)))
        (fun x => H3 (Sum.inr (Sum.inr x))) XiphosOracleId.H_KDF =
        baseRest ⟨XiphosOracleId.H_KDF, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩ :=
      mergeTables3_other (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩) ..
    rw [h1eq, h2eq, h3eq, hsseq, hkdfeq]
    generalize alg.aeadDecrypt
        (codec.toAeadKey
          (baseRest ⟨.H_KDF, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
            (alg.kaAgree ivkC q.epk, q.epk,
              codec.toSharedSecret
                (baseRest ⟨.H_ss, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
                  (alg.pkeDecrypt s q.ctX, codec.toCtHash (H3 (Sum.inl q.ctX)))))))
        q.aeadCt = res
    cases res with
    | none => rfl
    | some pt =>
      dsimp only
      split_ifs <;> rfl

/-- Generic slice collision invariant for any workspace type `Z`, generalizing `MultiCompressed`. -/
private structure GenSliceCollInv {X Z S : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype S] [DecidableEq S] {m : ℕ} (x₀ : X) (emb : S → X)
    (ψ : QState (X × BitVec m × Z × DB X m)) (cnt kMax : ℕ) : Prop where
  clean : ∀ a b z D, (a ≠ x₀ ∨ b ≠ 0#m) → ψ (a, b, z, D) = 0
  norm_eq : ‖ψ‖ = 1
  supp : dbSliceSupportLe emb cnt ψ
  coll_le : ‖dbSliceCollProj emb ψ‖ ≤
    2 * Real.sqrt 2 * (cnt : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ))

private theorem genSliceCollInv_liftRight2 {X Z S : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype S] [DecidableEq S] {m : ℕ} {x₀ : X} {emb : S → X} {ψ} {cnt kMax : ℕ}
    (hI : GenSliceCollInv (m := m) x₀ emb ψ cnt kMax)
    {U : QState Z →ₗ[ℂ] QState Z} (hU : IsUnitary U) :
    GenSliceCollInv (m := m) x₀ emb (liftAdvOp (liftRight2 U) ψ) cnt kMax where
  clean a b z D ha := by
    rw [liftAdvOp_apply]
    have hz : (WithLp.toLp 2 fun z' => ψ (a, b, z', D)) = 0 := by ext z'; exact hI.clean a b z' D ha
    change U (WithLp.toLp 2 fun z' => ψ (a, b, z', D)) z = 0; rw [hz, map_zero]; rfl
  norm_eq := by rw [(liftAdvOp_isUnitary (liftRight2_isUnitary hU)).norm_eq, hI.norm_eq]
  supp := liftAdvOp_dbSliceSupportLe emb (liftRight2 U) hI.supp
  coll_le := by
    rw [show dbSliceCollProj emb (liftAdvOp (liftRight2 U) ψ) =
        liftAdvOp (liftRight2 U) (dbSliceCollProj emb ψ) from liftAdvOp_comm_dbPropProj _ _ _,
      (liftAdvOp_isUnitary (liftRight2_isUnitary hU)).norm_eq]
    exact hI.coll_le

/-- Involutive unitary routing an ancilla-computed query `arg z : X` and `BitVec m` slot
through the main `(X, BitVec m)` query register (for any `Z` workspace). -/
def routeDynOracle {X Z : Type*} [DecidableEq X] {m : ℕ}
    (x₀ : X) (arg : Z → X) (getA : Z → BitVec m) (setA : Z → BitVec m → Z)
    (_hget : ∀ z b, getA (setA z b) = b)
    (_hset_id : ∀ z, setA z (getA z) = z)
    (_hset_idem : ∀ z b₁ b₂, setA (setA z b₁) b₂ = setA z b₂)
    (_harg : ∀ z b, arg (setA z b) = arg z) :
    QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z) :=
  involUnitary fun ⟨a, b, z⟩ => (swapVal x₀ (arg z) a, getA z, setA z b)

/-- `routeDynOracle` is unitary. -/
theorem routeDynOracle_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m : ℕ} (x₀ : X) (arg : Z → X) (getA : Z → BitVec m) (setA : Z → BitVec m → Z)
    (hget : ∀ z b, getA (setA z b) = b) (hset_id : ∀ z, setA z (getA z) = z)
    (hset_idem : ∀ z b₁ b₂, setA (setA z b₁) b₂ = setA z b₂)
    (harg : ∀ z b, arg (setA z b) = arg z) :
    IsUnitary (routeDynOracle x₀ arg getA setA hget hset_id hset_idem harg) :=
  involUnitary_isUnitaryLC fun ⟨a, b, z⟩ => by
    simp [harg, swapVal_involutive, hget, hset_idem, hset_id]

private theorem genSliceCollInv_routeDyn {X Z S : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype S] [DecidableEq S] {m : ℕ} {x₀ : X} {emb : S → X} (hemb : Function.Injective emb)
    (arg : Z → X) (getA : Z → BitVec m) (setA : Z → BitVec m → Z)
    (hget : ∀ z b, getA (setA z b) = b) (hset_id : ∀ z, setA z (getA z) = z)
    (hset_idem : ∀ z b₁ b₂, setA (setA z b₁) b₂ = setA z b₂)
    (harg : ∀ z b, arg (setA z b) = arg z)
    {ψ : QState (X × BitVec m × Z × DB X m)} {cnt kMax : ℕ}
    (hI : GenSliceCollInv (m := m) x₀ emb ψ cnt kMax) :
    let rU := liftAdvOp (m := m) (routeDynOracle x₀ arg getA setA hget hset_id hset_idem harg)
    let ψ' := rU (compO m (rU ψ))
    ((∀ s z, emb s ≠ arg z) → GenSliceCollInv (m := m) x₀ emb ψ' cnt kMax) ∧
    (cnt < kMax → GenSliceCollInv (m := m) x₀ emb ψ' (cnt + 1) kMax) := by
  intro rU ψ'
  have hrU_u : IsUnitary (routeDynOracle x₀ arg getA setA hget hset_id hset_idem harg) :=
    routeDynOracle_isUnitary x₀ arg getA setA hget hset_id hset_idem harg
  have hL : IsUnitary rU := liftAdvOp_isUnitary hrU_u
  have hnorm : ‖ψ'‖ = 1 := by
    rw [hL.norm_eq, (compO_isUnitary m).norm_eq, hL.norm_eq, hI.norm_eq]
  have hclean' : ∀ a b z D, (a ≠ x₀ ∨ b ≠ 0#m) → ψ' (a, b, z, D) = 0 := by
    intro a b z D ha
    dsimp only [ψ', rU]; rw [liftAdvOp_apply]
    set a' := swapVal x₀ (arg z) a
    set z' := setA z b
    change compOLocal m (WithLp.toLp 2 fun p =>
      liftAdvOp (routeDynOracle x₀ arg getA setA hget hset_id hset_idem harg) ψ
        (a', p.1, z', Function.update D a' p.2)) (getA z, D a') = 0
    have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        liftAdvOp (routeDynOracle x₀ arg getA setA hget hset_id hset_idem harg) ψ
          (a', p.1, z', Function.update D a' p.2)) = 0 := by
      ext ⟨y, d⟩; rw [liftAdvOp_apply]
      change ψ (swapVal x₀ (arg z') a', getA z', setA z' y, Function.update D a' d) = 0
      simp only [z', harg, hget, a', swapVal_involutive]
      exact hI.clean a b _ _ ha
    rw [hz, map_zero]; rfl
  refine ⟨fun hdisj => ?_, fun hlt => ?_⟩
  · have hout : queryOutsideSlice emb (rU ψ) := by
      intro a b z D ⟨s₀, hs₀⟩
      dsimp only [rU]; rw [liftAdvOp_apply]
      change ψ (swapVal x₀ (arg z) a, getA z, setA z b, D) = 0
      refine hI.clean _ _ _ _ (Or.inl fun hEq => ?_)
      have h1 := congrArg (swapVal x₀ (arg z)) hEq
      rw [swapVal_involutive, swapVal_left] at h1
      exact hdisj s₀ z (hs₀.trans h1)
    refine ⟨hclean', hnorm,
      liftAdvOp_dbSliceSupportLe emb _ (compO_dbSliceSupportLe_of_outside emb
        (liftAdvOp_dbSliceSupportLe emb _ hI.supp) hout), ?_⟩
    change ‖dbSliceCollProj emb (rU (compO m (rU ψ)))‖ ≤ _
    rw [show dbSliceCollProj emb (rU (compO m (rU ψ))) = rU (dbSliceCollProj emb (compO m (rU ψ))) from
          liftAdvOp_comm_dbPropProj _ _ _, hL.norm_eq,
      dbSliceCollProj_compO_comm_of_outside emb hout, (compO_isUnitary m).norm_eq,
      show dbSliceCollProj emb (rU ψ) = rU (dbSliceCollProj emb ψ) from
          liftAdvOp_comm_dbPropProj _ _ _, hL.norm_eq]
    exact hI.coll_le
  · refine ⟨hclean', hnorm,
      liftAdvOp_dbSliceSupportLe emb _ (compO_dbSliceSupportLe hemb
        (liftAdvOp_dbSliceSupportLe emb _ hI.supp)), ?_⟩
    set φ := rU ψ
    have hcomm := commutator_sliceCollision_bound hemb
      (liftAdvOp_dbSliceSupportLe emb (routeDynOracle x₀ arg getA setA hget hset_id hset_idem harg) hI.supp)
    rw [hL.norm_eq, hI.norm_eq, mul_one] at hcomm
    have hmono : Real.sqrt ((cnt : ℝ) / (2 ^ m : ℝ)) ≤ Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) := by
      gcongr
    have hcomm' := hcomm.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    change ‖dbSliceCollProj emb (rU (compO m φ))‖ ≤ _
    rw [show dbSliceCollProj emb (rU (compO m φ)) = rU (dbSliceCollProj emb (compO m φ)) from
          liftAdvOp_comm_dbPropProj _ _ _, hL.norm_eq]
    calc ‖dbSliceCollProj emb (compO m φ)‖
        = ‖compO m (dbSliceCollProj emb φ) +
            (dbSliceCollProj emb (compO m φ) - compO m (dbSliceCollProj emb φ))‖ :=
          by congr 1; abel
      _ ≤ ‖compO m (dbSliceCollProj emb φ)‖ +
          ‖dbSliceCollProj emb (compO m φ) - compO m (dbSliceCollProj emb φ)‖ := norm_add_le _ _
      _ = ‖dbSliceCollProj emb ψ‖ +
          ‖dbSliceCollProj emb (compO m φ) - compO m (dbSliceCollProj emb φ)‖ := by
          rw [(compO_isUnitary m).norm_eq,
            show dbSliceCollProj emb φ = rU (dbSliceCollProj emb ψ) from
              liftAdvOp_comm_dbPropProj _ _ _, hL.norm_eq]
      _ ≤ 2 * Real.sqrt 2 * (cnt : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) +
          2 * Real.sqrt 2 * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) := add_le_add hI.coll_le hcomm'
      _ = 2 * Real.sqrt 2 * ((cnt + 1 : ℕ) : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) := by
          push_cast; ring

section LiveAncillaExec

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
  (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (h3 : outBits i₃ = m)
  (x₁₀ : dom i₁) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)

/-- Lift an adversary unitary on `LivePurifiedReg` to `LiveAncillaReg` (leaving `(a₁, a₂, a₃)` fixed). -/
def liftFromLivePurified {Z : Type*}
    (U : QState Z →ₗ[ℂ] QState Z) :
    QState ((BitVec m × BitVec m × BitVec m) × Z) →ₗ[ℂ]
      QState ((BitVec m × BitVec m × BitVec m) × Z) where
  toFun ψ := WithLp.toLp 2 fun ⟨a, z⟩ => U (WithLp.toLp 2 fun z' => ψ (a, z')) z
  map_add' ψ φ := by
    ext ⟨a, z⟩
    change U ((WithLp.toLp 2 fun z' => ψ (a, z')) + (WithLp.toLp 2 fun z' => φ (a, z'))) z = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨a, z⟩
    change U (c • (WithLp.toLp 2 fun z' => ψ (a, z'))) z = _
    rw [map_smul]; rfl

/-- `liftFromLivePurified U` is unitary when `U` is unitary. -/
theorem liftFromLivePurified_isUnitary {Z : Type*} [Fintype Z]
    {U : QState Z →ₗ[ℂ] QState Z} (hU : IsUnitary U) :
    IsUnitary (liftFromLivePurified (m := m) U) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type (f := fun p : (BitVec m × BitVec m × BitVec m) × Z =>
        starRingEnd ℂ (liftFromLivePurified (m := m) U ψ p) * liftFromLivePurified (m := m) U φ p),
      Fintype.sum_prod_type (f := fun p : (BitVec m × BitVec m × BitVec m) × Z =>
        starRingEnd ℂ (ψ p) * φ p)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa [QState.inner_eq_sum, liftFromLivePurified] using
    hU (WithLp.toLp 2 fun z => ψ (a, z)) (WithLp.toLp 2 fun z => φ (a, z))

/-- `liftFromLivePurified P` is an orthogonal projector when `P` is one. -/
theorem liftFromLivePurified_isProj {Z : Type*} [Fintype Z]
    {P : QState Z →ₗ[ℂ] QState Z} (hP : IsProj P) :
    IsProj (liftFromLivePurified (m := m) P) := by
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ ⟨a, z⟩
    change P (P (WithLp.toLp 2 fun z' => ψ (a, z'))) z = _
    rw [hP.idem]; rfl
  · simp only [QState.inner_eq_sum]
    rw [Fintype.sum_prod_type (f := fun p : (BitVec m × BitVec m × BitVec m) × Z =>
          starRingEnd ℂ (liftFromLivePurified (m := m) P ψ p) * φ p),
        Fintype.sum_prod_type (f := fun p : (BitVec m × BitVec m × BitVec m) × Z =>
          starRingEnd ℂ (ψ p) * liftFromLivePurified (m := m) P φ p)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simpa [QState.inner_eq_sum, liftFromLivePurified] using
      hP.selfAdjoint (WithLp.toLp 2 fun z => ψ (a, z)) (WithLp.toLp 2 fun z => φ (a, z))

/-- Quantum oracle step on `LiveAncillaJoint`. -/
def liveAncOracleStep
    (O : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)) (j : ι) :
    QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  if hj1 : j = i₁ then
    let rU := liftAdvOp (m := m) <|
      routeDynOracle (Sum.inl x₁₀)
        (fun z : LiveAncillaReg dom outBits W Q Resp qD m => Sum.inl (z.2.1.1 i₁).1)
        (fun z => h1 ▸ (z.2.1.1 i₁).2)
        (fun z b => (z.1, (Function.update z.2.1.1 i₁ ((z.2.1.1 i₁).1, h1.symm ▸ b), z.2.1.2), z.2.2))
        (fun z b => by cases h1; simp [Function.update_self])
        (fun ⟨_, ⟨reg, w⟩, rc⟩ => by cases h1; simp)
        (fun _ _ _ => by cases h1; simp [Function.update_idem])
        (fun _ _ => by simp [Function.update_self])
    rU.comp (O.comp rU)
  else if hj2 : j = i₂ then
    let rU := liftAdvOp (m := m) <|
      routeDynOracle (Sum.inl x₁₀)
        (fun z : LiveAncillaReg dom outBits W Q Resp qD m => Sum.inr (Sum.inl (z.2.1.1 i₂).1))
        (fun z => h2 ▸ (z.2.1.1 i₂).2)
        (fun z b => (z.1, (Function.update z.2.1.1 i₂ ((z.2.1.1 i₂).1, h2.symm ▸ b), z.2.1.2), z.2.2))
        (fun z b => by cases h2; simp [Function.update_self])
        (fun ⟨_, ⟨reg, w⟩, rc⟩ => by cases h2; simp)
        (fun _ _ _ => by cases h2; simp [Function.update_idem])
        (fun _ _ => by simp [Function.update_self])
    rU.comp (O.comp rU)
  else if hj3 : j = i₃ then
    let rU := liftAdvOp (m := m) <|
      routeDynOracle (Sum.inl x₁₀)
        (fun z : LiveAncillaReg dom outBits W Q Resp qD m => Sum.inr (Sum.inr (z.2.1.1 i₃).1))
        (fun z => h3 ▸ (z.2.1.1 i₃).2)
        (fun z b => (z.1, (Function.update z.2.1.1 i₃ ((z.2.1.1 i₃).1, h3.symm ▸ b), z.2.1.2), z.2.2))
        (fun z b => by cases h3; simp [Function.update_self])
        (fun ⟨_, ⟨reg, w⟩, rc⟩ => by cases h3; simp)
        (fun _ _ _ => by cases h3; simp [Function.update_idem])
        (fun _ _ => by simp [Function.update_self])
    rU.comp (O.comp rU)
  else
    liftAdvOp (liftRight2 (liftFromLivePurified (liftLeft (multiXorOracle j (H_rest3 ⟨j, hj1, hj2, hj3⟩)))))

/-- Quantum block evolution on `LiveAncillaJoint`. -/
def liveAncBlockOpAux
    (O : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)) (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length →
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
        QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)
  | 0, _ => liftAdvOp (liftRight2 (liftFromLivePurified (ctrlLiveBlockUnitary A r ⟨0, Nat.zero_lt_succ _⟩)))
  | n + 1, hn =>
      (liftAdvOp (liftRight2 (liftFromLivePurified (ctrlLiveBlockUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩)))).comp
        ((liveAncOracleStep h1 h2 h3 x₁₀ H_rest3 O (A.sched r)[n]).comp
          (liveAncBlockOpAux O r n (Nat.le_of_succ_le hn)))

variable (O3 : ThreeStageLiveOracle (dom i₁) (dom i₂) (dom i₃) Q Resp m)

/-- Generic round-`r` ancilla router for slice `1`. -/
def liveAncStep1 (r : Fin qD)
    (O : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)) :=
  let rU := liftAdvOp (m := m) <| routeDynOracle (Sum.inl x₁₀)
    (fun z : LiveAncillaReg dom outBits W Q Resp qD m => Sum.inl (O3.arg1 (A.queryExtract r z.2.1)))
    (fun z => z.1.1) (fun z b => ((b, z.1.2.1, z.1.2.2), z.2))
    (fun _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
  rU.comp (O.comp rU)

/-- Generic round-`r` ancilla router for slice `2`. -/
def liveAncStep2 (r : Fin qD)
    (O : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)) :=
  let rU := liftAdvOp (m := m) <| routeDynOracle (Sum.inl x₁₀)
    (fun z : LiveAncillaReg dom outBits W Q Resp qD m =>
      Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r z.2.1) z.1.1)))
    (fun z => z.1.2.1) (fun z b => ((z.1.1, b, z.1.2.2), z.2))
    (fun _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
  rU.comp (O.comp rU)

/-- Generic round-`r` ancilla router for slice `3`. -/
def liveAncStep3 (r : Fin qD)
    (O : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)) :=
  let rU := liftAdvOp (m := m) <| routeDynOracle (Sum.inl x₁₀)
    (fun z : LiveAncillaReg dom outBits W Q Resp qD m =>
      Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r z.2.1) z.1.1 z.1.2.1)))
    (fun z => z.1.2.2) (fun z b => ((z.1.1, z.1.2.1, b), z.2))
    (fun _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
  rU.comp (O.comp rU)

/-- Pure involutive unitary recording `(q, O3.eval q a₁ a₂ a₃)` into slot `r`. -/
def liveAncRecord (r : Fin qD) :
    QState (LiveAncillaReg dom outBits W Q Resp qD m) →ₗ[ℂ]
      QState (LiveAncillaReg dom outBits W Q Resp qD m) :=
  involUnitary fun ⟨⟨a₁, a₂, a₃⟩, s, rec⟩ =>
    let q := A.queryExtract r s
    ((a₁, a₂, a₃), s, Function.update rec r (swapVal none (some (q, O3.eval q a₁ a₂ a₃)) (rec r)))

/-- `liveAncRecord` is unitary. -/
theorem liveAncRecord_isUnitary (r : Fin qD) : IsUnitary (liveAncRecord A O3 r) :=
  involUnitary_isUnitaryLC fun ⟨⟨_, _, _⟩, _, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Full 7-step ancilla-compiled live decryption round:
compute `a₁` (`H_ct`), compute `a₂` (`H_pk`), compute `a₃` (`H_FO`), record `O3.eval`,
uncompute `a₃`, uncompute `a₂`, uncompute `a₁` (total: 2 queries per slice). -/
def liveAncDecapRound (r : Fin qD)
    (O : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)) :=
  let s1 := liveAncStep1 A x₁₀ O3 r O
  let s2 := liveAncStep2 A x₁₀ O3 r O
  let s3 := liveAncStep3 A x₁₀ O3 r O
  let recU := liftAdvOp (m := m) (liftRight2 (liveAncRecord A O3 r))
  s1.comp (s2.comp (s3.comp (recU.comp (s3.comp (s2.comp s1)))))

/-- Embed a `LiveJointState` into `LiveAncillaJoint` by tensoring with ancilla `|0, 0, 0⟩`. -/
def anc3Embed :
    QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) where
  toFun ψ := WithLp.toLp 2 fun ⟨a, b, ⟨anc, z⟩, D⟩ =>
    if anc = (0#m, 0#m, 0#m) then ψ (a, b, z, D) else 0
  map_add' ψ φ := by
    ext ⟨a, b, ⟨anc, z⟩, D⟩
    change (if anc = (0#m, 0#m, 0#m) then ψ (a, b, z, D) + φ (a, b, z, D) else 0) =
      (if anc = (0#m, 0#m, 0#m) then ψ (a, b, z, D) else 0) +
      (if anc = (0#m, 0#m, 0#m) then φ (a, b, z, D) else 0)
    by_cases h : anc = (0#m, 0#m, 0#m) <;> simp [h]
  map_smul' c ψ := by
    ext ⟨a, b, ⟨anc, z⟩, D⟩
    change (if anc = (0#m, 0#m, 0#m) then c * ψ (a, b, z, D) else 0) =
      c * (if anc = (0#m, 0#m, 0#m) then ψ (a, b, z, D) else 0)
    by_cases h : anc = (0#m, 0#m, 0#m) <;> simp [h]

omit [DecidableEq W] [DecidableEq Q] [DecidableEq Resp] in
/-- `anc3Embed` preserves norms. -/
theorem norm_anc3Embed (ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)) :
    ‖anc3Embed ψ‖ = ‖ψ‖ := by
  have hsq : ‖anc3Embed ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type (f := fun p : LiveAncillaReg dom outBits W Q Resp qD m × DB _ m =>
          ‖anc3Embed ψ (a, b, p.1, p.2)‖ ^ 2),
        Fintype.sum_prod_type (f := fun p : (BitVec m × BitVec m × BitVec m) × _ =>
          ∑ D : DB _ m, ‖anc3Embed ψ (a, b, p, D)‖ ^ 2),
        Finset.sum_eq_single (0#m, 0#m, 0#m)]
    · rw [Fintype.sum_prod_type (f := fun y : LivePurifiedReg dom outBits W Q Resp qD × DB _ m =>
            ‖ψ (a, b, y)‖ ^ 2)]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun D _ => ?_
      change (‖if (0#m, 0#m, 0#m) = (0#m, 0#m, 0#m) then ψ (a, b, z, D) else 0‖ ^ 2) = ‖ψ (a, b, z, D)‖ ^ 2
      simp
    · intro anc _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [anc3Embed, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (anc3Embed ψ), norm_nonneg ψ]

omit [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp] in
/-- `decompAllLift m` commutes with `anc3Embed`. -/
theorem decompAllLift_anc3Embed (ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃)) :
    decompAllLift m (anc3Embed ψ) = anc3Embed (decompAllLift m ψ) := by
  ext ⟨a, b, ⟨anc, z⟩, D⟩
  rw [decompAllLift_apply]
  change _ = if anc = (0#m, 0#m, 0#m) then decompAllLift m ψ (a, b, z, D) else 0
  by_cases h : anc = (0#m, 0#m, 0#m)
  · simp [h, anc3Embed, decompAllLift_apply]
  · simp [h, anc3Embed]

/-- Exact action of `liveAncDecapRound (stdO m)` on `anc3Embed ψ` supported on total databases:
matches `anc3Embed (stdRecordLiveRespUnitary A O3.run r ψ)` **identically**! -/
theorem liveAncDecapRound_std_anc3Embed (r : Fin qD)
    (ψ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃))
    (htot : ∀ a b z D, ¬ IsTotalDB D → ψ (a, b, z, D) = 0)
    (hclean : ∀ a b z D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ (a, b, z, D) = 0) :
    liveAncDecapRound A x₁₀ O3 r (stdO m) (anc3Embed ψ) =
      anc3Embed (stdRecordLiveRespUnitary A O3.run r ψ) := by
  ext ⟨a, b, ⟨⟨a₁, a₂, a₃⟩, s, rec⟩, D⟩
  by_cases hD : IsTotalDB D
  · set H : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m := dbToTable D
    have hDsome : D = fun x => some (H x) := funext fun x => by
      rcases Option.isSome_iff_exists.mp (hD x) with ⟨v, hv⟩; simp [H, dbToTable, hv]
    -- Helper: one `liveAncStep` on a total DB simply XORs `H(arg)` into its ancilla slot.
    have hstep1 : ∀ φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃),
        (∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) → φ (a', b', z', D) = 0) →
        ∀ a' b' z', liveAncStep1 A x₁₀ O3 r (stdO m) φ (a', b', z', D) =
          if a' = Sum.inl x₁₀ ∧ b' = 0#m then
            φ (Sum.inl x₁₀, 0#m, ((z'.1.1 ^^^ H (Sum.inl (O3.arg1 (A.queryExtract r z'.2.1))),
              z'.1.2.1, z'.1.2.2), z'.2), D)
          else 0 := by
      intro φ hcl a' b' ⟨⟨b₁, b₂, b₃⟩, s', rec'⟩
      dsimp only [liveAncStep1, LinearMap.comp_apply]
      rw [liftAdvOp_apply]
      change (stdO m (liftAdvOp _ φ))
        (swapVal (Sum.inl x₁₀) (Sum.inl (O3.arg1 (A.queryExtract r s'))) a', b₁,
          ((b', b₂, b₃), s', rec'), D) = _
      change (match D (swapVal (Sum.inl x₁₀) (Sum.inl (O3.arg1 (A.queryExtract r s'))) a') with
        | none => liftAdvOp _ φ (swapVal (Sum.inl x₁₀) (Sum.inl (O3.arg1 (A.queryExtract r s'))) a', b₁,
            ((b', b₂, b₃), s', rec'), D)
        | some v => liftAdvOp _ φ (swapVal (Sum.inl x₁₀) (Sum.inl (O3.arg1 (A.queryExtract r s'))) a',
            b₁ ^^^ v, ((b', b₂, b₃), s', rec'), D)) = _
      rw [hDsome]; dsimp only
      rw [liftAdvOp_apply]
      change φ (swapVal (Sum.inl x₁₀) (Sum.inl (O3.arg1 (A.queryExtract r s')))
          (swapVal (Sum.inl x₁₀) (Sum.inl (O3.arg1 (A.queryExtract r s'))) a'),
          b', ((b₁ ^^^ H (swapVal (Sum.inl x₁₀) (Sum.inl (O3.arg1 (A.queryExtract r s'))) a'),
            b₂, b₃), s', rec'), fun x => some (H x)) = _
      rw [swapVal_involutive, ← hDsome]
      by_cases h : a' = Sum.inl x₁₀ ∧ b' = 0#m
      · rcases h with ⟨rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl⟩, swapVal_left]
      · rw [ite_eq_right h]; exact hcl a' b' _ (not_and_or.mp h)
    have hstep2 : ∀ φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃),
        (∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) → φ (a', b', z', D) = 0) →
        ∀ a' b' z', liveAncStep2 A x₁₀ O3 r (stdO m) φ (a', b', z', D) =
          if a' = Sum.inl x₁₀ ∧ b' = 0#m then
            φ (Sum.inl x₁₀, 0#m, ((z'.1.1,
              z'.1.2.1 ^^^ H (Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r z'.2.1) z'.1.1))),
              z'.1.2.2), z'.2), D)
          else 0 := by
      intro φ hcl a' b' ⟨⟨b₁, b₂, b₃⟩, s', rec'⟩
      dsimp only [liveAncStep2, LinearMap.comp_apply]
      rw [liftAdvOp_apply]
      change (match D (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r s') b₁))) a') with
        | none => liftAdvOp _ φ (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r s') b₁))) a', b₂,
            ((b₁, b', b₃), s', rec'), D)
        | some v => liftAdvOp _ φ (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r s') b₁))) a',
            b₂ ^^^ v, ((b₁, b', b₃), s', rec'), D)) = _
      rw [hDsome]; dsimp only
      rw [liftAdvOp_apply]
      change φ (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r s') b₁)))
          (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r s') b₁))) a'),
          b', ((b₁, b₂ ^^^ H (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r s') b₁))) a'),
            b₃), s', rec'), fun x => some (H x)) = _
      rw [swapVal_involutive, ← hDsome]
      by_cases h : a' = Sum.inl x₁₀ ∧ b' = 0#m
      · rcases h with ⟨rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl⟩, swapVal_left]
      · rw [ite_eq_right h]; exact hcl a' b' _ (not_and_or.mp h)
    have hstep3 : ∀ φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃),
        (∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) → φ (a', b', z', D) = 0) →
        ∀ a' b' z', liveAncStep3 A x₁₀ O3 r (stdO m) φ (a', b', z', D) =
          if a' = Sum.inl x₁₀ ∧ b' = 0#m then
            φ (Sum.inl x₁₀, 0#m, ((z'.1.1, z'.1.2.1,
              z'.1.2.2 ^^^ H (Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r z'.2.1) z'.1.1 z'.1.2.1)))),
              z'.2), D)
          else 0 := by
      intro φ hcl a' b' ⟨⟨b₁, b₂, b₃⟩, s', rec'⟩
      dsimp only [liveAncStep3, LinearMap.comp_apply]
      rw [liftAdvOp_apply]
      change (match D (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r s') b₁ b₂))) a') with
        | none => liftAdvOp _ φ (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r s') b₁ b₂))) a', b₃,
            ((b₁, b₂, b'), s', rec'), D)
        | some v => liftAdvOp _ φ (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r s') b₁ b₂))) a',
            b₃ ^^^ v, ((b₁, b₂, b'), s', rec'), D)) = _
      rw [hDsome]; dsimp only
      rw [liftAdvOp_apply]
      change φ (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r s') b₁ b₂)))
          (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r s') b₁ b₂))) a'),
          b', ((b₁, b₂, b₃ ^^^ H (swapVal (Sum.inl x₁₀) (Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r s') b₁ b₂))) a')),
            s', rec'), fun x => some (H x)) = _
      rw [swapVal_involutive, ← hDsome]
      by_cases h : a' = Sum.inl x₁₀ ∧ b' = 0#m
      · rcases h with ⟨rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl⟩, swapVal_left]
      · rw [ite_eq_right h]; exact hcl a' b' _ (not_and_or.mp h)
    let s1Op := liveAncStep1 A x₁₀ O3 r (stdO m)
    let s2Op := liveAncStep2 A x₁₀ O3 r (stdO m)
    let s3Op := liveAncStep3 A x₁₀ O3 r (stdO m)
    let recOp := liftAdvOp (X := CompDom3 (dom i₁) (dom i₂) (dom i₃)) (m := m) (liftRight2 (liveAncRecord A O3 r))
    have hcl0 : ∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) → anc3Embed ψ (a', b', z', D) = 0 :=
      fun a' b' ⟨anc, z⟩ ha => by
        change (if anc = _ then ψ (a', b', z, D) else 0) = 0; simp [hclean a' b' z D ha]
    have hcl1 : ∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) → s1Op (anc3Embed ψ) (a', b', z', D) = 0 :=
      fun a' b' z' ha => by rw [hstep1 _ hcl0]; rcases ha with ha | hb <;> simp [*]
    have hcl2 : ∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) → s2Op (s1Op (anc3Embed ψ)) (a', b', z', D) = 0 :=
      fun a' b' z' ha => by rw [hstep2 _ hcl1]; rcases ha with ha | hb <;> simp [*]
    have hcl3 : ∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) →
        s3Op (s2Op (s1Op (anc3Embed ψ))) (a', b', z', D) = 0 :=
      fun a' b' z' ha => by rw [hstep3 _ hcl2]; rcases ha with ha | hb <;> simp [*]
    have hcl4 : ∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) →
        recOp (s3Op (s2Op (s1Op (anc3Embed ψ)))) (a', b', z', D) = 0 :=
      fun a' b' z' ha => by
        rw [liftAdvOp_apply]
        have hz : (WithLp.toLp 2 fun z'' => s3Op (s2Op (s1Op (anc3Embed ψ))) (a', b', z'', D)) = 0 := by
          ext z''; exact hcl3 a' b' z'' ha
        change liveAncRecord A O3 r
          (WithLp.toLp 2 fun z'' => s3Op (s2Op (s1Op (anc3Embed ψ))) (a', b', z'', D)) z' = 0
        rw [hz, map_zero]; rfl
    have hcl5 : ∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) →
        s3Op (recOp (s3Op (s2Op (s1Op (anc3Embed ψ))))) (a', b', z', D) = 0 :=
      fun a' b' z' ha => by rw [hstep3 _ hcl4]; rcases ha with ha | hb <;> simp [*]
    have hcl6 : ∀ a' b' z', (a' ≠ Sum.inl x₁₀ ∨ b' ≠ 0#m) →
        s2Op (s3Op (recOp (s3Op (s2Op (s1Op (anc3Embed ψ)))))) (a', b', z', D) = 0 :=
      fun a' b' z' ha => by rw [hstep2 _ hcl5]; rcases ha with ha | hb <;> simp [*]
    change s1Op (s2Op (s3Op (recOp (s3Op (s2Op (s1Op (anc3Embed ψ))))))) _ = _
    rw [hstep1 _ hcl6]
    by_cases h : a = Sum.inl x₁₀ ∧ b = 0#m
    · rcases h with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, hstep2 _ hcl5, ite_eq_left ⟨rfl, rfl⟩, hstep3 _ hcl4,
        ite_eq_left ⟨rfl, rfl⟩]
      change recOp (s3Op (s2Op (s1Op (anc3Embed ψ)))) _ = _
      rw [liftAdvOp_apply, liftRight2]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, liveAncRecord, involUnitary_apply]
      change s3Op (s2Op (s1Op (anc3Embed ψ))) _ = _
      rw [hstep3 _ hcl2, ite_eq_left ⟨rfl, rfl⟩, hstep2 _ hcl1, ite_eq_left ⟨rfl, rfl⟩,
        hstep1 _ hcl0, ite_eq_left ⟨rfl, rfl⟩]
      simp only [anc3Embed, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
      dsimp only [stdRecordLiveRespUnitary, involUnitary_apply, ThreeStageLiveOracle.run, H]
      by_cases ha1 : a₁ = 0#m <;> by_cases ha2 : a₂ = 0#m <;> by_cases ha3 : a₃ = 0#m <;>
        simp only [ha1, ha2, ha3, ↓reduceIte, BitVec.zero_xor, BitVec.xor_zero, BitVec.xor_assoc,
          BitVec.xor_self, and_self, and_false, false_and]
    · rw [ite_eq_right h]
      change 0 = if (a₁, a₂, a₃) = (0#m, 0#m, 0#m) then stdRecordLiveRespUnitary A O3.run r ψ (a, b, (s, rec), D) else 0
      split_ifs
      · symm; exact hclean a b _ D (not_and_or.mp h)
      · rfl
  · -- Non-total database: both sides vanish identically.
    let s1Op := liveAncStep1 A x₁₀ O3 r (stdO m)
    let s2Op := liveAncStep2 A x₁₀ O3 r (stdO m)
    let s3Op := liveAncStep3 A x₁₀ O3 r (stdO m)
    let recOp := liftAdvOp (X := CompDom3 (dom i₁) (dom i₂) (dom i₃)) (m := m) (liftRight2 (liveAncRecord A O3 r))
    have hzero_std : ∀ φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃),
        (∀ a' b' z', φ (a', b', z', D) = 0) →
        ∀ a' b' z', stdO m φ (a', b', z', D) = 0 := fun φ hφ a' b' z' => by
      change (match D a' with | none => φ (a', b', z', D) | some v => φ (a', b' ^^^ v, z', D)) = 0
      cases D a' <;> exact hφ _ _ _
    have hzero_lift : ∀ (U : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
          LiveAncillaReg dom outBits W Q Resp qD m) →ₗ[ℂ] _) φ,
        (∀ a' b' z', φ (a', b', z', D) = 0) →
        ∀ a' b' z', liftAdvOp U φ (a', b', z', D) = 0 := fun U φ hφ a' b' z' => by
      rw [liftAdvOp_apply]
      have hzt : (WithLp.toLp 2 fun t : CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
            LiveAncillaReg dom outBits W Q Resp qD m => φ (t.1, t.2.1, t.2.2, D)) = 0 := by
        ext ⟨a'', b'', z''⟩; exact hφ a'' b'' z''
      rw [hzt, map_zero]; rfl
    have hz0 : ∀ a' b' z', anc3Embed ψ (a', b', z', D) = 0 :=
      fun a' b' ⟨anc, z⟩ => by change (if anc = _ then ψ (a', b', z, D) else 0) = 0; simp [htot a' b' z D hD]
    have hs1 : ∀ (φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)),
        (∀ a' b' z', φ (a', b', z', D) = 0) →
        ∀ a' b' z', s1Op φ (a', b', z', D) = 0 :=
      fun φ hφ => hzero_lift _ _ (hzero_std _ (hzero_lift _ φ hφ))
    have hs2 : ∀ (φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)),
        (∀ a' b' z', φ (a', b', z', D) = 0) →
        ∀ a' b' z', s2Op φ (a', b', z', D) = 0 :=
      fun φ hφ => hzero_lift _ _ (hzero_std _ (hzero_lift _ φ hφ))
    have hs3 : ∀ (φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)),
        (∀ a' b' z', φ (a', b', z', D) = 0) →
        ∀ a' b' z', s3Op φ (a', b', z', D) = 0 :=
      fun φ hφ => hzero_lift _ _ (hzero_std _ (hzero_lift _ φ hφ))
    have hz1 := hs1 _ hz0; have hz2 := hs2 _ hz1; have hz3 := hs3 _ hz2
    have hz4 := hzero_lift (liftRight2 (liveAncRecord A O3 r)) _ hz3
    have hz5 := hs3 _ hz4; have hz6 := hs2 _ hz5
    have hz7 := hs1 _ hz6
    change s1Op (s2Op (s3Op (recOp (s3Op (s2Op (s1Op (anc3Embed ψ))))))) (a, b, ((a₁, a₂, a₃), s, rec), D) = _
    rw [show s1Op (s2Op (s3Op (recOp (s3Op (s2Op (s1Op (anc3Embed ψ))))))) (a, b, ((a₁, a₂, a₃), s, rec), D) = 0
      from hz7 _ _ _]
    change 0 = if (a₁, a₂, a₃) = (0#m, 0#m, 0#m) then stdRecordLiveRespUnitary A O3.run r ψ (a, b, (s, rec), D) else 0
    simp only [stdRecordLiveRespUnitary, involUnitary_apply, htot a b _ D hD, ite_self]

/-- Ancilla-compiled live state after `r` rounds (in `compO m` or `stdO m` basis). -/
def liveAncStateAt
    (O : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃))
    (init : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)) :
    (r : ℕ) → r ≤ qD → QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃)
  | 0, _ => liveAncBlockOpAux A h1 h2 h3 x₁₀ H_rest3 O ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) init
  | r + 1, hr =>
      liveAncBlockOpAux A h1 h2 h3 x₁₀ H_rest3 O ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
        (liveAncDecapRound A x₁₀ O3 ⟨r, hr⟩ O (liveAncStateAt O init r (Nat.le_of_succ_le hr)))

/-- **True live-database interactive execution compiled purely into `compO m` (`runInteractiveLiveAncillaDB`).** -/
noncomputable def runInteractiveLiveAncillaDB :
    QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃) :=
  liveAncStateAt A h1 h2 h3 x₁₀ H_rest3 O3 (compO m) (anc3Embed (liveCompInitState A x₁₀)) qD (le_refl qD)

include h12 h13 h23 in
/-- Exact intertwining: `decompAllLift m` transforms `runInteractiveLiveAncillaDB` identically
into `anc3Embed (runInteractiveLiveStd ...)`. -/
theorem decompAllLift_liveAncStateAt : ∀ (r : ℕ) (hr : r ≤ qD),
    decompAllLift m
      (liveAncStateAt A h1 h2 h3 x₁₀ H_rest3 O3 (compO m)
        (anc3Embed (liveCompInitState A x₁₀)) r hr) =
      anc3Embed (liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m)
        (stdRecordLiveRespUnitary A O3.run) (liveStdInitState A x₁₀) r hr) := by
  have hblk_anc : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length) (ψ),
      decompAllLift m (liveAncBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (compO m) r n hn (anc3Embed ψ)) =
        anc3Embed (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n hn (decompAllLift m ψ)) := by
    intro r n; induction n with
    | zero =>
      intro _ ψ
      rw [liveAncBlockOpAux, liveBlockOpAux, liftAdvOp_comm_decompAllLift, decompAllLift_anc3Embed]
      ext ⟨a, b, ⟨anc, z⟩, D⟩; rw [liftAdvOp_apply]
      by_cases hanc : anc = (0#m, 0#m, 0#m)
      · subst hanc; simp [anc3Embed, liftRight2, liftFromLivePurified, liftAdvOp_apply]
      · have hanc' : anc ≠ (0#m, 0#m, 0#m) := hanc
        change (ctrlLiveBlockUnitary A r ⟨0, Nat.zero_lt_succ _⟩)
            (WithLp.toLp 2 fun z' =>
              (anc3Embed (decompAllLift m ψ)) (a, b, (anc, z'), D)) z =
          (anc3Embed (liftAdvOp (liftRight2 (ctrlLiveBlockUnitary A r ⟨0, Nat.zero_lt_succ _⟩))
            (decompAllLift m ψ))) (a, b, (anc, z), D)
        simp only [anc3Embed, LinearMap.coe_mk, AddHom.coe_mk, hanc', ↓reduceIte]
        rw [show (WithLp.toLp 2 fun _ : LivePurifiedReg dom outBits W Q Resp qD => (0 : ℂ)) = 0 from rfl,
          map_zero]; rfl
    | succ n ih =>
      intro hn ψ
      rw [liveAncBlockOpAux, liveBlockOpAux, LinearMap.comp_apply, LinearMap.comp_apply,
        liftAdvOp_comm_decompAllLift]
      have horc : ∀ φ : QState (LiveAncillaJoint dom outBits W Q Resp qD m i₁ i₂ i₃),
          decompAllLift m (liveAncOracleStep h1 h2 h3 x₁₀ H_rest3 (compO m) (A.sched r)[n] φ) =
            liveAncOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n] (decompAllLift m φ) := by
        intro φ; unfold liveAncOracleStep; split_ifs <;>
          simp only [LinearMap.comp_apply, liftAdvOp_comm_decompAllLift, decompAllLift_compO]
      rw [horc, ih (Nat.le_of_succ_le hn)]
      have hst_anc : ∀ χ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃),
          liveAncOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n] (anc3Embed χ) =
            anc3Embed (liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n] χ) := by
        intro χ; ext ⟨a, b, ⟨anc, z⟩, D⟩
        unfold liveAncOracleStep liveOracleStep
        have hstd_anc : ∀ φ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃),
            stdO m (anc3Embed φ) = anc3Embed (stdO m φ) := by
          intro φ; ext ⟨a', b', ⟨anc', z'⟩, D'⟩
          change (match D' a' with
              | none => anc3Embed φ (a', b', (anc', z'), D')
              | some v => anc3Embed φ (a', b' ^^^ v, (anc', z'), D')) =
            if anc' = (0#m, 0#m, 0#m) then
              match D' a' with
              | none => φ (a', b', z', D')
              | some v => φ (a', b' ^^^ v, z', D')
            else 0
          cases D' a' <;> rfl
        have hroute_anc : ∀
            (arg : LivePurifiedReg dom outBits W Q Resp qD → CompDom3 (dom i₁) (dom i₂) (dom i₃))
            (getA : LivePurifiedReg dom outBits W Q Resp qD → BitVec m)
            (setA : LivePurifiedReg dom outBits W Q Resp qD → BitVec m →
              LivePurifiedReg dom outBits W Q Resp qD)
            (hget : ∀ z b, getA (setA z b) = b) (hset_id : ∀ z, setA z (getA z) = z)
            (hset_idem : ∀ z b₁ b₂, setA (setA z b₁) b₂ = setA z b₂)
            (harg : ∀ z b, arg (setA z b) = arg z),
            let rAnc := liftAdvOp (m := m)
              (routeDynOracle (Sum.inl x₁₀)
                (fun z : LiveAncillaReg dom outBits W Q Resp qD m => arg z.2)
                (fun z => getA z.2) (fun z b => (z.1, setA z.2 b))
                (fun z b => hget z.2 b) (fun ⟨_, z'⟩ => congrArg _ (hset_id z'))
                (fun z b₁ b₂ => congrArg _ (hset_idem z.2 b₁ b₂)) (fun z b => harg z.2 b))
            let rStd := liftAdvOp (m := m)
              (routeDynOracle (Sum.inl x₁₀) arg getA setA hget hset_id hset_idem harg)
            rAnc (stdO m (rAnc (anc3Embed χ))) = anc3Embed (rStd (stdO m (rStd χ))) := by
          intro arg getA setA hget hset_id hset_idem harg rAnc rStd
          have hcomm_r : ∀ φ : QState (LiveJointState dom outBits W Q Resp qD m i₁ i₂ i₃),
              rAnc (anc3Embed φ) = anc3Embed (rStd φ) := by
            intro φ; ext ⟨a', b', ⟨anc', z'⟩, D'⟩; rfl
          rw [hcomm_r, hstd_anc, hcomm_r]
        split_ifs
        · exact congrArg (fun φ => φ (a, b, (anc, z), D))
            (hroute_anc
              (fun z => Sum.inl (z.1.1 i₁).1)
              (fun z => h1 ▸ (z.1.1 i₁).2)
              (fun z b => ((Function.update z.1.1 i₁ ((z.1.1 i₁).1, h1.symm ▸ b), z.1.2), z.2))
              (fun z b => by cases h1; simp [Function.update_self])
              (fun ⟨⟨reg, w⟩, rc⟩ => by cases h1; simp)
              (fun _ _ _ => by cases h1; simp [Function.update_idem])
              (fun _ _ => by simp [Function.update_self]))
        · exact congrArg (fun φ => φ (a, b, (anc, z), D))
            (hroute_anc
              (fun z => Sum.inr (Sum.inl (z.1.1 i₂).1))
              (fun z => h2 ▸ (z.1.1 i₂).2)
              (fun z b => ((Function.update z.1.1 i₂ ((z.1.1 i₂).1, h2.symm ▸ b), z.1.2), z.2))
              (fun z b => by cases h2; simp [Function.update_self])
              (fun ⟨⟨reg, w⟩, rc⟩ => by cases h2; simp)
              (fun _ _ _ => by cases h2; simp [Function.update_idem])
              (fun _ _ => by simp [Function.update_self]))
        · exact congrArg (fun φ => φ (a, b, (anc, z), D))
            (hroute_anc
              (fun z => Sum.inr (Sum.inr (z.1.1 i₃).1))
              (fun z => h3 ▸ (z.1.1 i₃).2)
              (fun z b => ((Function.update z.1.1 i₃ ((z.1.1 i₃).1, h3.symm ▸ b), z.1.2), z.2))
              (fun z b => by cases h3; simp [Function.update_self])
              (fun ⟨⟨reg, w⟩, rc⟩ => by cases h3; simp)
              (fun _ _ _ => by cases h3; simp [Function.update_idem])
              (fun _ _ => by simp [Function.update_self]))
        · by_cases hanc : anc = (0#m, 0#m, 0#m)
          · subst hanc; simp [anc3Embed, liftAdvOp_apply, liftRight2, liftFromLivePurified]
          · simp only [anc3Embed, hanc, liftAdvOp_apply, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
            change liftLeft (multiXorOracle (A.sched r)[n] _)
              (WithLp.toLp 2 fun z' =>
                if anc = (0#m, 0#m, 0#m) then χ (a, b, z', D) else 0) z = 0
            simp only [ite_eq_right hanc]
            rw [show (WithLp.toLp 2 fun _ : LivePurifiedReg dom outBits W Q Resp qD => (0 : ℂ)) = 0 from rfl,
              map_zero]; rfl
      rw [hst_anc]
      ext ⟨a, b, ⟨anc, z⟩, D⟩; rw [liftAdvOp_apply]
      by_cases hanc : anc = (0#m, 0#m, 0#m)
      · subst hanc; simp [anc3Embed, liftRight2, liftFromLivePurified, liftAdvOp_apply]
      · have hanc' : anc ≠ (0#m, 0#m, 0#m) := hanc
        change (ctrlLiveBlockUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩)
            (WithLp.toLp 2 fun z' =>
              (anc3Embed (liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
                (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) (decompAllLift m ψ))))
                (a, b, (anc, z'), D)) z =
          (anc3Embed (liftAdvOp (liftRight2 (ctrlLiveBlockUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
            (liveOracleStep h1 h2 h3 x₁₀ H_rest3 (stdO m) (A.sched r)[n]
              (liveBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) r n (Nat.le_of_succ_le hn) (decompAllLift m ψ)))))
            (a, b, (anc, z), D)
        simp only [anc3Embed, LinearMap.coe_mk, AddHom.coe_mk, hanc', ↓reduceIte]
        rw [show (WithLp.toLp 2 fun _ : LivePurifiedReg dom outBits W Q Resp qD => (0 : ℂ)) = 0 from rfl,
          map_zero]; rfl
  -- Helper: `liveStateAtAux (stdO m)` stays clean (`a = inl x₁₀, b = 0`) on all databases
  -- (by `liveStateAt_std_fiber` on total DBs and `validCompState_liveStateAtAux` on non-total DBs!).
  have hclean_st : ∀ (r : ℕ) (hr : r ≤ qD) a b z D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) →
      liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O3.run)
        (liveStdInitState A x₁₀) r hr (a, b, z, D) = 0 := by
    intro r hr a b z D ha
    by_cases hD : IsTotalDB D
    · have hDsome : D = fun x => some (dbToTable D x) := funext fun x => by
        rcases Option.isSome_iff_exists.mp (hD x) with ⟨v, hv⟩; simp [dbToTable, hv]
      rw [hDsome]
      exact (liveStateAt_std_fiber A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3.run (dbToTable D) r hr).1 a b z ha
    · rw [← decompAllLift_liveStateAtAux]
      exact validCompState_liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 O3.run r hr a b z D hD
  have hdec_round : ∀ (r : Fin qD) φ,
      decompAllLift m (liveAncDecapRound A x₁₀ O3 r (compO m) φ) =
        liveAncDecapRound A x₁₀ O3 r (stdO m) (decompAllLift m φ) := by
    intro r φ; unfold liveAncDecapRound liveAncStep1 liveAncStep2 liveAncStep3
    simp only [LinearMap.comp_apply, liftAdvOp_comm_decompAllLift, decompAllLift_compO]
  intro r; induction r with
  | zero =>
    intro _
    exact hblk_anc ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) (liveCompInitState A x₁₀)
  | succ r ih =>
    intro hr
    have hrec_eq :
        decompAllLift m
          (liveAncDecapRound A x₁₀ O3 ⟨r, hr⟩ (compO m)
            (liveAncStateAt A h1 h2 h3 x₁₀ H_rest3 O3 (compO m)
              (anc3Embed (liveCompInitState A x₁₀)) r (Nat.le_of_succ_le hr))) =
        anc3Embed
          (stdRecordLiveRespUnitary A O3.run ⟨r, hr⟩
            (liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 (stdO m) (stdRecordLiveRespUnitary A O3.run)
              (liveStdInitState A x₁₀) r (Nat.le_of_succ_le hr))) := by
      rw [hdec_round, ih (Nat.le_of_succ_le hr)]
      exact liveAncDecapRound_std_anc3Embed A x₁₀ O3 ⟨r, hr⟩ _
        (fun a b z D hntot => by
          rw [← decompAllLift_liveStateAtAux]
          exact validCompState_liveStateAtAux A h1 h2 h3 x₁₀ H_rest3 O3.run r (Nat.le_of_succ_le hr) a b z D hntot)
        (hclean_st r (Nat.le_of_succ_le hr))
    rw [liveAncStateAt, liveStateAtAux]
    -- Apply `decompAllLift` through `liveAncBlockOpAux` using `anc3Embed` on the inner state.
    have hinv : decompAllLift m
        (liveAncDecapRound A x₁₀ O3 ⟨r, hr⟩ (compO m)
          (liveAncStateAt A h1 h2 h3 x₁₀ H_rest3 O3 (compO m)
            (anc3Embed (liveCompInitState A x₁₀)) r (Nat.le_of_succ_le hr))) =
      anc3Embed _ := hrec_eq
    have hself := congrArg (decompAllLift m) hinv
    rw [decompAllLift_apply_self, decompAllLift_anc3Embed] at hself
    rw [hself]
    exact (hblk_anc ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) _).trans (by
      rw [decompAllLift_apply_self])

include h12 h13 h23 in
/-- **Exact probability equivalence:** measuring `runInteractiveLiveAncillaDB` equals measuring
`runInteractiveLiveDB` (and therefore the exact uniform average of live-oracle `interactiveProb`). -/
theorem measProb_liveAncillaDB_eq_liveDB :
    measProb (liftAdvOp (m := m) (liftRight2 (liftFromLivePurified (ctrlFiberOp fun rec =>
        match readLivePrefix? (le_refl qD) rec with
        | none => 0
        | some τ => A.outProj τ))))
      (runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3) =
    measProb (liftAdvOp (m := m) (liveOutProj (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) A))
      (runInteractiveLiveDB A h1 h2 h3 x₁₀ H_rest3 O3.run) := by
  unfold measProb
  rw [← (decompAllLift_isUnitary m).norm_sq_eq,
    ← (decompAllLift_isUnitary m).norm_sq_eq (ψ := liftAdvOp _ (runInteractiveLiveDB _ _ _ _ _ _ _)),
    liftAdvOp_comm_decompAllLift, liftAdvOp_comm_decompAllLift,
    runInteractiveLiveAncillaDB, decompAllLift_liveAncStateAt A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3,
    decompAllLift_runInteractiveLiveDB]
  have hcomm :
      liftAdvOp (liftRight2 (liftFromLivePurified (ctrlFiberOp fun rec =>
        match readLivePrefix? (le_refl qD) rec with
        | none => 0
        | some τ => A.outProj τ)))
        (anc3Embed (runInteractiveLiveStd A h1 h2 h3 x₁₀ H_rest3 O3.run)) =
      anc3Embed (liftAdvOp (liveOutProj A) (runInteractiveLiveStd A h1 h2 h3 x₁₀ H_rest3 O3.run)) := by
    ext ⟨a, b, ⟨anc, z⟩, D⟩
    by_cases hanc : anc = (0#m, 0#m, 0#m)
    · subst hanc; simp [anc3Embed, liftAdvOp_apply, liftRight2, liftFromLivePurified, liveOutProj]
    · have hanc' : anc ≠ (0#m, 0#m, 0#m) := hanc
      change (ctrlFiberOp fun rec => match readLivePrefix? (le_refl qD) rec with
            | none => 0 | some τ => A.outProj τ)
          (WithLp.toLp 2 fun z' =>
            (anc3Embed (runInteractiveLiveStd A h1 h2 h3 x₁₀ H_rest3 O3.run))
              (a, b, (anc, z'), D)) z =
        (anc3Embed (liftAdvOp (liveOutProj A)
          (runInteractiveLiveStd A h1 h2 h3 x₁₀ H_rest3 O3.run))) (a, b, (anc, z), D)
      simp only [anc3Embed, LinearMap.coe_mk, AddHom.coe_mk, hanc', ↓reduceIte]
      rw [show (WithLp.toLp 2 fun _ : LivePurifiedReg dom outBits W Q Resp qD => (0 : ℂ)) = 0 from rfl,
        map_zero]; rfl
  change ‖liftAdvOp (m := m) (liftRight2 (liftFromLivePurified (ctrlFiberOp fun rec =>
        match readLivePrefix? (le_refl qD) rec with
        | none => 0
        | some τ => A.outProj τ)))
      (anc3Embed (runInteractiveLiveStd A h1 h2 h3 x₁₀ H_rest3 O3.run))‖ ^ 2 = _
  rw [hcomm, norm_anc3Embed]

include h12 h13 h23 in
/-- **Internal slice collision bound for `runInteractiveLiveAncillaDB`!**
Proves that a collision in slice `1` (`H_ct`) or slice `2` (`H_pk`) in the TRUE live compressed-DB
execution (including all `2 * qD` compute+uncompute ancilla queries per slice from live
`O_Dec^{U12}`) has probability at most `8 * (totalQueryCount A.sched target + 2 * qD) ^ 3 / 2 ^ m`. -/
private theorem live_anc_slice_coll_prob_le {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S → CompDom3 (dom i₁) (dom i₂) (dom i₃)) (hemb : Function.Injective emb)
    (target : ι) (htgt : target = i₁ ∨ target = i₂ ∨ target = i₃)
    (hdisj : ∀ j, j ≠ target →
      (j = i₁ → ∀ s x, emb s ≠ Sum.inl x) ∧
      (j = i₂ → ∀ s x, emb s ≠ Sum.inr (Sum.inl x)) ∧
      (j = i₃ → ∀ s x, emb s ≠ Sum.inr (Sum.inr x)))
    (hdisj_anc :
      (target ≠ i₁ → ∀ s x, emb s ≠ Sum.inl x) ∧
      (target ≠ i₂ → ∀ s x, emb s ≠ Sum.inr (Sum.inl x)) ∧
      (target ≠ i₃ → ∀ s x, emb s ≠ Sum.inr (Sum.inr x))) :
    measProb (dbSliceCollProj emb)
        (runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3) ≤
      8 * ((totalQueryCount A.sched target + 2 * qD : ℕ) : ℝ) ^ 3 / (2 ^ m : ℝ) := by
  set kMax := totalQueryCount A.sched target + 2 * qD
  let Inv := fun ψ cnt =>
    GenSliceCollInv (Z := LiveAncillaReg dom outBits W Q Resp qD m) (m := m)
      (Sum.inl x₁₀) emb ψ cnt kMax
  have hstep_anc : ∀ j ψ cnt, Inv ψ cnt → cnt + (if j = target then 1 else 0) ≤ kMax →
      Inv (liveAncOracleStep h1 h2 h3 x₁₀ H_rest3 (compO m) j ψ)
        (cnt + (if j = target then 1 else 0)) := by
    intro j ψ cnt hI hle; unfold liveAncOracleStep
    by_cases hj1 : j = i₁
    · subst hj1; simp only [↓reduceDIte]
      have hs := genSliceCollInv_routeDyn (X := CompDom3 (dom j) (dom i₂) (dom i₃))
        (Z := LiveAncillaReg dom outBits W Q Resp qD m) hemb
        (fun z => Sum.inl (z.2.1.1 j).1)
        (fun z => h1 ▸ (z.2.1.1 j).2)
        (fun z b => (z.1, (Function.update z.2.1.1 j ((z.2.1.1 j).1, h1.symm ▸ b), z.2.1.2), z.2.2))
        (fun z b => by cases h1; simp [Function.update_self])
        (fun ⟨_, ⟨reg, w⟩, rc⟩ => by cases h1; simp)
        (fun _ _ _ => by cases h1; simp [Function.update_idem])
        (fun _ _ => by simp [Function.update_self])
        hI
      by_cases ht : j = target
      · simp only [ht, ↓reduceIte] at hle ⊢; exact hs.2 (by omega)
      · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 fun s _ => (hdisj j ht).1 rfl s _
    · by_cases hj2 : j = i₂
      · subst hj2; simp only [hj1, ↓reduceDIte]
        have hs := genSliceCollInv_routeDyn (X := CompDom3 (dom i₁) (dom j) (dom i₃))
          (Z := LiveAncillaReg dom outBits W Q Resp qD m) hemb
          (fun z => Sum.inr (Sum.inl (z.2.1.1 j).1))
          (fun z => h2 ▸ (z.2.1.1 j).2)
          (fun z b => (z.1, (Function.update z.2.1.1 j ((z.2.1.1 j).1, h2.symm ▸ b), z.2.1.2), z.2.2))
          (fun z b => by cases h2; simp [Function.update_self])
          (fun ⟨_, ⟨reg, w⟩, rc⟩ => by cases h2; simp)
          (fun _ _ _ => by cases h2; simp [Function.update_idem])
          (fun _ _ => by simp [Function.update_self])
          hI
        by_cases ht : j = target
        · simp only [ht, ↓reduceIte] at hle ⊢; exact hs.2 (by omega)
        · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 fun s _ => (hdisj j ht).2.1 rfl s _
      · by_cases hj3 : j = i₃
        · subst hj3; simp only [hj1, hj2, ↓reduceDIte]
          have hs := genSliceCollInv_routeDyn (X := CompDom3 (dom i₁) (dom i₂) (dom j))
            (Z := LiveAncillaReg dom outBits W Q Resp qD m) hemb
            (fun z => Sum.inr (Sum.inr (z.2.1.1 j).1))
            (fun z => h3 ▸ (z.2.1.1 j).2)
            (fun z b => (z.1, (Function.update z.2.1.1 j ((z.2.1.1 j).1, h3.symm ▸ b), z.2.1.2), z.2.2))
            (fun z b => by cases h3; simp [Function.update_self])
            (fun ⟨_, ⟨reg, w⟩, rc⟩ => by cases h3; simp)
            (fun _ _ _ => by cases h3; simp [Function.update_idem])
            (fun _ _ => by simp [Function.update_self])
            hI
          by_cases ht : j = target
          · simp only [ht, ↓reduceIte] at hle ⊢; exact hs.2 (by omega)
          · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 fun s _ => (hdisj j ht).2.2 rfl s _
        · have ht : j ≠ target := by rcases htgt with rfl | rfl | rfl <;> assumption
          simp only [hj1, hj2, hj3, ht, ↓reduceDIte, ↓reduceIte, add_zero]
          exact genSliceCollInv_liftRight2 hI
            (liftFromLivePurified_isUnitary (liftLeft_isUnitary (multiXorOracle_isUnitary _ _)))
  have hblk_anc : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length) ψ cnt, Inv ψ cnt →
      cnt + ((A.sched r).take n).count target ≤ kMax →
      Inv (liveAncBlockOpAux A h1 h2 h3 x₁₀ H_rest3 (compO m) r n hn ψ)
        (cnt + ((A.sched r).take n).count target) := by
    intro r n; induction n with
    | zero =>
      intro _ ψ cnt hI _
      simpa [liveAncBlockOpAux] using genSliceCollInv_liftRight2 hI
        (liftFromLivePurified_isUnitary (ctrlLiveBlockUnitary_isUnitary A r _))
    | succ n ih =>
      intro hn ψ cnt hI hle
      have htake : (A.sched r).take (n + 1) = (A.sched r).take n ++ [(A.sched r)[n]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hn]; rfl
      have hcnt_eq : ((A.sched r).take (n + 1)).count target =
          ((A.sched r).take n).count target + (if (A.sched r)[n] = target then 1 else 0) := by
        rw [htake, List.count_append, List.count_singleton]
        by_cases h : (A.sched r)[n] = target <;> simp [h]
      rw [hcnt_eq] at hle ⊢
      have h1' := ih (Nat.le_of_succ_le hn) ψ cnt hI (by omega)
      have h2' := hstep_anc (A.sched r)[n] _ _ h1' (by omega)
      have h3' := genSliceCollInv_liftRight2 h2'
        (liftFromLivePurified_isUnitary (ctrlLiveBlockUnitary_isUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
      simpa only [liveAncBlockOpAux, LinearMap.comp_apply, add_assoc] using h3'
  have hround_anc : ∀ (r : Fin qD) ψ cnt, Inv ψ cnt → cnt + 2 ≤ kMax →
      Inv (liveAncDecapRound A x₁₀ O3 r (compO m) ψ) (cnt + 2) := by
    intro r ψ cnt hI hle
    have hs1 : ∀ φ c, Inv φ c → (target = i₁ → c + 1 ≤ kMax) →
        Inv (liveAncStep1 A x₁₀ O3 r (compO m) φ) (c + (if target = i₁ then 1 else 0)) := by
      intro φ c hIc hc
      have hs := genSliceCollInv_routeDyn (X := CompDom3 (dom i₁) (dom i₂) (dom i₃))
        (Z := LiveAncillaReg dom outBits W Q Resp qD m) hemb
        (fun z => Sum.inl (O3.arg1 (A.queryExtract r z.2.1)))
        (fun z => z.1.1) (fun z b => ((b, z.1.2.1, z.1.2.2), z.2))
        (fun _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hIc
      by_cases ht : target = i₁
      · simp only [ht, ↓reduceIte]; exact hs.2 (hc ht)
      · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 fun s _ => hdisj_anc.1 ht s _
    have hs2 : ∀ φ c, Inv φ c → (target = i₂ → c + 1 ≤ kMax) →
        Inv (liveAncStep2 A x₁₀ O3 r (compO m) φ) (c + (if target = i₂ then 1 else 0)) := by
      intro φ c hIc hc
      have hs := genSliceCollInv_routeDyn (X := CompDom3 (dom i₁) (dom i₂) (dom i₃))
        (Z := LiveAncillaReg dom outBits W Q Resp qD m) hemb
        (fun z => Sum.inr (Sum.inl (O3.arg2 (A.queryExtract r z.2.1) z.1.1)))
        (fun z => z.1.2.1) (fun z b => ((z.1.1, b, z.1.2.2), z.2))
        (fun _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hIc
      by_cases ht : target = i₂
      · simp only [ht, ↓reduceIte]; exact hs.2 (hc ht)
      · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 fun s _ => hdisj_anc.2.1 ht s _
    have hs3 : ∀ φ c, Inv φ c → (target = i₃ → c + 1 ≤ kMax) →
        Inv (liveAncStep3 A x₁₀ O3 r (compO m) φ) (c + (if target = i₃ then 1 else 0)) := by
      intro φ c hIc hc
      have hs := genSliceCollInv_routeDyn (X := CompDom3 (dom i₁) (dom i₂) (dom i₃))
        (Z := LiveAncillaReg dom outBits W Q Resp qD m) hemb
        (fun z => Sum.inr (Sum.inr (O3.arg3 (A.queryExtract r z.2.1) z.1.1 z.1.2.1)))
        (fun z => z.1.2.2) (fun z b => ((z.1.1, z.1.2.1, b), z.2))
        (fun _ _ => rfl) (fun ⟨⟨_, _, _⟩, _⟩ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hIc
      by_cases ht : target = i₃
      · simp only [ht, ↓reduceIte]; exact hs.2 (hc ht)
      · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 fun s _ => hdisj_anc.2.2 ht s _
    rcases htgt with rfl | rfl | rfl
    · have h_1 := hs1 ψ cnt hI (fun _ => by omega); simp only [↓reduceIte] at h_1
      have h_2 := hs2 _ _ h_1 (fun h => absurd h h12); simp only [h12, ↓reduceIte, add_zero] at h_2
      have h_3 := hs3 _ _ h_2 (fun h => absurd h h13); simp only [h13, ↓reduceIte, add_zero] at h_3
      have h_4 := genSliceCollInv_liftRight2 h_3 (liveAncRecord_isUnitary A O3 r)
      have h_5 := hs3 _ _ h_4 (fun h => absurd h h13); simp only [h13, ↓reduceIte, add_zero] at h_5
      have h_6 := hs2 _ _ h_5 (fun h => absurd h h12); simp only [h12, ↓reduceIte, add_zero] at h_6
      have h_7 := hs1 _ _ h_6 (fun _ => by omega); simp only [↓reduceIte] at h_7
      exact h_7
    · have h_1 := hs1 ψ cnt hI (fun h => absurd h h12.symm); simp only [h12.symm, ↓reduceIte, add_zero] at h_1
      have h_2 := hs2 _ _ h_1 (fun _ => by omega); simp only [↓reduceIte] at h_2
      have h_3 := hs3 _ _ h_2 (fun h => absurd h h23); simp only [h23, ↓reduceIte, add_zero] at h_3
      have h_4 := genSliceCollInv_liftRight2 h_3 (liveAncRecord_isUnitary A O3 r)
      have h_5 := hs3 _ _ h_4 (fun h => absurd h h23); simp only [h23, ↓reduceIte, add_zero] at h_5
      have h_6 := hs2 _ _ h_5 (fun _ => by omega); simp only [↓reduceIte] at h_6
      have h_7 := hs1 _ _ h_6 (fun h => absurd h h12.symm); simp only [h12.symm, ↓reduceIte, add_zero] at h_7
      exact h_7
    · have h_1 := hs1 ψ cnt hI (fun h => absurd h h13.symm); simp only [h13.symm, ↓reduceIte, add_zero] at h_1
      have h_2 := hs2 _ _ h_1 (fun h => absurd h h23.symm); simp only [h23.symm, ↓reduceIte, add_zero] at h_2
      have h_3 := hs3 _ _ h_2 (fun _ => by omega); simp only [↓reduceIte] at h_3
      have h_4 := genSliceCollInv_liftRight2 h_3 (liveAncRecord_isUnitary A O3 r)
      have h_5 := hs3 _ _ h_4 (fun _ => by omega); simp only [↓reduceIte] at h_5
      have h_6 := hs2 _ _ h_5 (fun h => absurd h h23.symm); simp only [h23.symm, ↓reduceIte, add_zero] at h_6
      have h_7 := hs1 _ _ h_6 (fun h => absurd h h13.symm); simp only [h13.symm, ↓reduceIte, add_zero] at h_7
      exact h_7
  have hall : ∀ (r : ℕ) (hr : r ≤ qD) ψ cnt, Inv ψ cnt →
      cnt + (∑ k : Fin (r + 1),
        (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count target) + 2 * r ≤ kMax →
      Inv (liveAncStateAt A h1 h2 h3 x₁₀ H_rest3 O3 (compO m) ψ r hr)
        (cnt + (∑ k : Fin (r + 1),
          (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count target) + 2 * r) := by
    intro r; induction r with
    | zero =>
      intro _ ψ cnt hI hle
      simpa [liveAncStateAt, List.take_length] using
        hblk_anc ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) ψ cnt hI (by simpa [List.take_length] using hle)
    | succ r ih =>
      intro hr ψ cnt hI hle
      have hsum_eq :
          (∑ k : Fin (r + 2),
            (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count target) =
          (∑ k : Fin (r + 1),
            (A.sched ⟨k.val, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.le_of_lt_succ k.isLt) (Nat.le_of_succ_le hr))⟩).count target) +
          (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count target := Fin.sum_univ_castSucc _
      rw [hsum_eq] at hle ⊢
      have h_1 := ih (Nat.le_of_succ_le hr) ψ cnt hI (by omega)
      have h_2 := hround_anc ⟨r, hr⟩ _ _ h_1 (by omega)
      have h_3 := hblk_anc ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) _ _ h_2
        (by rw [List.take_length]; omega)
      simp only [List.take_length] at h_3
      have hidx : (cnt + ∑ k : Fin (r + 1),
            (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) (Nat.le_of_succ_le hr))⟩).count target) +
          2 * r + 2 + (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count target =
        cnt + ((∑ k : Fin (r + 1),
            (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) (Nat.le_of_succ_le hr))⟩).count target) +
          (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count target) + 2 * (r + 1) := by ring
      rw [hidx] at h_3
      exact h_3
  have hinit_norm : ‖anc3Embed (liveCompInitState (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (m := m) A x₁₀)‖ = 1 := by
    rw [norm_anc3Embed]
    unfold liveCompInitState
    rw [norm_tensorDB, QState.norm_basis, mul_one, norm_ancillaEmbed]
    have hsq : ‖(WithLp.toLp 2 fun p : LivePurifiedReg dom outBits W Q Resp qD =>
        if p.2 = (fun _ => none) then A.initState p.1 else 0)‖ ^ 2 = 1 := by
      rw [QState.norm_sq_eq, Fintype.sum_prod_type_right,
        Finset.sum_eq_single (fun _ : Fin qD => (none : Option (Q × Resp)))]
      · simp only [↓reduceIte]; rw [← QState.norm_sq_eq, A.initState_norm, one_pow]
      · intro rec _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (WithLp.toLp 2 fun p : LivePurifiedReg dom outBits W Q Resp qD =>
      if p.2 = (fun _ => none) then A.initState p.1 else 0)]
  have hinit : Inv (anc3Embed (liveCompInitState A x₁₀)) 0 := by
    refine ⟨?_, hinit_norm, ?_, ?_⟩
    · intro a b ⟨anc, z⟩ D ha
      change (if anc = _ then liveCompInitState A x₁₀ (a, b, z, D) else 0) = 0
      unfold liveCompInitState; simp only [tensorDB_apply]
      have : ancillaEmbed (Sum.inl x₁₀) (0#m)
          (WithLp.toLp 2 fun p : LivePurifiedReg dom outBits W Q Resp qD =>
            if p.2 = (fun _ => none) then A.initState p.1 else 0) (a, b, z) = 0 := by
        change (if a = Sum.inl x₁₀ ∧ b = 0#m then _ else 0) = 0
        rcases ha with ha | hb <;> simp [*]
      simp [this]
    · intro a b ⟨anc, z⟩ D hD
      have hne : emptyDB _ m ≠ D := fun h => by subst h; simp at hD
      change (if anc = _ then _ * QState.basis (emptyDB _ m) D else 0) = 0
      simp [QState.basis, EuclideanSpace.single, hne]
    · have hzero : dbSliceCollProj (Z := LiveAncillaReg dom outBits W Q Resp qD m) (m := m) emb
          (anc3Embed (liveCompInitState A x₁₀)) = 0 := by
        ext ⟨a, b, ⟨anc, z⟩, D⟩
        by_cases hD : dbHasSliceCollision emb D
        · have hne : emptyDB _ m ≠ D := fun h => by
            subst h; rcases hD with ⟨_, _, _, _, h1, _⟩; cases h1
          change (if dbHasSliceCollision emb D then
            (if anc = _ then _ * QState.basis (emptyDB _ m) D else 0) else 0) = 0
          simp [hD, QState.basis, EuclideanSpace.single, hne]
        · change (if dbHasSliceCollision emb D then _ else 0) = 0; simp [hD]
      rw [hzero, norm_zero]; positivity
  have hfinal := hall qD (le_refl qD) _ 0 hinit (by simp [kMax, totalQueryCount])
  have hle := hfinal.coll_le
  simp only [zero_add] at hle
  calc measProb (dbSliceCollProj emb) (runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3)
      ≤ (2 * Real.sqrt 2 * (kMax : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 8 * (kMax : ℝ) ^ 3 / (2 ^ m : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring

include h12 h13 h23 in
/-- **Internal slice-1 (`H_ct`) collision bound on the true live compressed-DB execution.** -/
theorem live_compressed3_coll1_prob_le :
    measProb (dbSliceCollProj Sum.inl)
        (runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3) ≤
      8 * ((totalQueryCount A.sched i₁ + 2 * qD : ℕ) : ℝ) ^ 3 / (2 ^ m : ℝ) :=
  live_anc_slice_coll_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3
    Sum.inl Sum.inl_injective i₁ (Or.inl rfl)
    (fun j hj => ⟨fun h => absurd h hj, fun _ _ _ => by simp, fun _ _ _ => by simp⟩)
    ⟨fun h => absurd rfl h, fun _ _ _ => by simp, fun _ _ _ => by simp⟩

include h12 h13 h23 in
/-- **Internal slice-2 (`H_pk`) collision bound on the true live compressed-DB execution.** -/
theorem live_compressed3_coll2_prob_le :
    measProb (dbSliceCollProj (Sum.inr ∘ Sum.inl))
        (runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3) ≤
      8 * ((totalQueryCount A.sched i₂ + 2 * qD : ℕ) : ℝ) ^ 3 / (2 ^ m : ℝ) :=
  live_anc_slice_coll_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3
    (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) i₂ (Or.inr (Or.inl rfl))
    (fun j hj => ⟨fun _ _ _ => by simp, fun h => absurd h hj, fun _ _ _ => by simp⟩)
    ⟨fun _ _ _ => by simp, fun h => absurd rfl h, fun _ _ _ => by simp⟩

include h12 h13 h23 in
/-- **Internal joint `(H_ct, H_pk)` no-collision projection bound on the true live execution.**
Proved with zero extra hypotheses directly on `runInteractiveLiveAncillaDB`. -/
theorem live_compressed3_noColl_proj_prob_le :
    let ψ := runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3
    let P := liftAdvOp (m := m) (liftRight2 (liftFromLivePurified (ctrlFiberOp fun rec =>
      match readLivePrefix? (le_refl qD) rec with
      | none => 0
      | some τ => A.outProj τ)))
    let Q := dbSliceCollOrProj (Z := LiveAncillaReg dom outBits W Q Resp qD m) (m := m)
      (Sum.inl : dom i₁ → CompDom3 (dom i₁) (dom i₂) (dom i₃))
      (Sum.inr ∘ Sum.inl : dom i₂ → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    |measProb P ψ - measProb P (ψ - Q ψ)| ≤
      qromCollBound (totalQueryCount A.sched i₁ + 2 * qD) m +
      qromCollBound (totalQueryCount A.sched i₂ + 2 * qD) m := by
  have hP : IsProj (liftRight2 (liftFromLivePurified (ctrlFiberOp fun rec =>
      match readLivePrefix? (le_refl qD) rec with
      | none => 0
      | some τ => A.outProj τ)) :
      QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
        LiveAncillaReg dom outBits W Q Resp qD m) →ₗ[ℂ] _) :=
    liftRight2_isProj <| liftFromLivePurified_isProj <| ctrlFiberOp_isProj fun rec => by
      cases readLivePrefix? (le_refl qD) rec with
      | none => exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩
      | some _ => exact A.outProj_isProj _
  exact (noColl_or_proj_disturb_le Sum.inl (Sum.inr ∘ Sum.inl) hP _).trans
    (add_le_add
      (live_compressed3_coll1_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3)
      (live_compressed3_coll2_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3))

/-- Measurement probability of a live compressed-DB execution (`runInteractiveLiveAncillaDB`). -/
noncomputable def liveAncMeasProb : ℝ :=
  measProb (liftAdvOp (m := m) (liftRight2 (liftFromLivePurified (ctrlFiberOp fun rec =>
      match readLivePrefix? (le_refl qD) rec with
      | none => 0
      | some τ => A.outProj τ))))
    (runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3)

/-- No-collision measurement probability of a live compressed-DB execution. -/
noncomputable def liveAncNoCollMeasProb : ℝ :=
  let ψ := runInteractiveLiveAncillaDB A h1 h2 h3 x₁₀ H_rest3 O3
  let P := liftAdvOp (m := m) (liftRight2 (liftFromLivePurified (ctrlFiberOp fun rec =>
      match readLivePrefix? (le_refl qD) rec with
      | none => 0
      | some τ => A.outProj τ)))
  let Q := dbSliceCollOrProj (Z := LiveAncillaReg dom outBits W Q Resp qD m) (m := m)
    (Sum.inl : dom i₁ → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    (Sum.inr ∘ Sum.inl : dom i₂ → CompDom3 (dom i₁) (dom i₂) (dom i₃))
  measProb P (ψ - Q ψ)

include h12 h13 h23 in
/-- Exact difference bound between `liveAncMeasProb` and `liveAncNoCollMeasProb`. -/
theorem liveAncMeasProb_sub_noColl_le :
    |liveAncMeasProb A h1 h2 h3 x₁₀ H_rest3 O3 -
      liveAncNoCollMeasProb A h1 h2 h3 x₁₀ H_rest3 O3| ≤
      qromCollBound (totalQueryCount A.sched i₁ + 2 * qD) m +
      qromCollBound (totalQueryCount A.sched i₂ + 2 * qD) m :=
  live_compressed3_noColl_proj_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3

include h12 h13 h23 in
/-- Exact equality: `liveAncMeasProb` equals the uniform average of live-oracle `interactiveProb`. -/
theorem liveAncMeasProb_eq_avg :
    liveAncMeasProb A h1 h2 h3 x₁₀ H_rest3 O3 =
      (∑ H : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m,
        let Hfam := mergeTables3 i₁ i₂ i₃ H_rest3
          (fun x => h1.symm ▸ H (Sum.inl x))
          (fun x => h2.symm ▸ H (Sum.inr (Sum.inl x)))
          (fun x => h3.symm ▸ H (Sum.inr (Sum.inr x)))
        interactiveProb A Hfam (fun _ => O3.run H)) /
      (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) :=
  (measProb_liveAncillaDB_eq_liveDB A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3).trans
    (liveDB_equiv_uniform_interactiveProb A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O3.run)

end LiveAncillaExec

/-! ## Section 5: Live 5-game Xiphos chain, Game 0 `H_FO` wiring, and 3-case dichotomy -/

section LiveXiphos

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
  (A : InteractiveXiphosQAdv T M m qD W)

/-- **True live Game 0 probability:** `O_Dec^{U12}` reads the **live** `(H_ct, H_pk, H_FO)`
tables in every classical decryption round, and `H_div(mat_seed,·)` / `H_fb(z,·)` are coupled. -/
noncomputable def InteractiveXiphosEnv.probGame0Live (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  avgCompDom3 fun H3 =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret, (∑ z : T.Seed, (∑ ms : T.Seed,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        let H := spliceTables3 (E.game0Tables s.2.2 ss ms z) H3
        interactiveProb (A.toInteractiveQAlg pv) H
          (fun _ => decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
            (E.codec.toTables H))) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- **True live Game 1 probability:** `mat_seed` and `z` decoupled; classical `O_Dec^{U12}`
evaluates against the **live** `(H_ct, H_pk, H_FO)` oracle register via
`runInteractiveLiveAncillaDB`! -/
noncomputable def InteractiveXiphosEnv.probGame1Live (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      let H_rest3 := dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO
      let O3 := xiphosThreeStageLiveOracle E.alg E.codec E.secretVec E.rhoIndep E.ivkC
        pv.challenge H_rest3
      liveAncMeasProb (A.toInteractiveQAlg pv)
        rfl rfl rfl pv.challenge.ctX H_rest3 O3) /
    (Fintype.card T.SharedSecret : ℝ))

/-- **Exact equality:** `probGame1Live` (computed in the live compressed-DB basis) equals the
uniform average over `(H_ct, H_pk, H_FO)` of `interactiveProb` with live `O_Dec^{U12}(H)`. -/
theorem probGame1Live_eq_avgCompDom3 (b : Bool) :
    E.probGame1Live A b =
      letI : Fintype T.AeadKey := T.fintypeAeadKey
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      avgCompDom3 fun H3 =>
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss : T.SharedSecret,
            let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
            let H := spliceTables3 (E.game2Tables s.2.2 ss) H3
            interactiveProb (A.toInteractiveQAlg pv) H
              (fun _ => decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
                (E.codec.toTables H))) /
          (Fintype.card T.SharedSecret : ℝ)) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold InteractiveXiphosEnv.probGame1Live avgCompDom3
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpull :
      (∑ H3 : XiphosCompDom3 T → BitVec m, (E.gameRealSampleDist s).toReal *
          ((∑ ss : T.SharedSecret,
            let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
            let H := spliceTables3 (E.game2Tables s.2.2 ss) H3
            interactiveProb (A.toInteractiveQAlg pv) H
              (fun _ => decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
                (E.codec.toTables H))) /
          (Fintype.card T.SharedSecret : ℝ))) /
        (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) =
      (E.gameRealSampleDist s).toReal *
        ((∑ ss : T.SharedSecret,
          (∑ H3 : XiphosCompDom3 T → BitVec m,
            let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
            let H := spliceTables3 (E.game2Tables s.2.2 ss) H3
            interactiveProb (A.toInteractiveQAlg pv) H
              (fun _ => decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
                (E.codec.toTables H))) /
          (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)) /
        (Fintype.card T.SharedSecret : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]; congr 1
    rw [div_right_comm, ← Finset.sum_div, Finset.sum_comm]
  rw [hpull]; congr 2; refine Finset.sum_congr rfl fun ss _ => ?_
  dsimp only
  have heq := liveAncMeasProb_eq_avg
    (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
    xiphos_ct_ne_pk xiphos_ct_ne_fo xiphos_pk_ne_fo
    rfl rfl rfl
    (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))).challenge.ctX
    (dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO)
    (xiphosThreeStageLiveOracle E.alg E.codec E.secretVec E.rhoIndep E.ivkC
      (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))).challenge
      (dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO))
  exact heq.trans (congrArg (· / (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ))
    (Finset.sum_congr rfl fun H3 _ => by
      dsimp only [spliceTables3]
      exact congrArg (interactiveProb
          (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO)
            (fun c => H3 (Sum.inl c)) (fun p => H3 (Sum.inr (Sum.inl p)))
            (fun x => H3 (Sum.inr (Sum.inr x)))))
        (funext fun _ => funext fun q =>
          xiphosThreeStageLiveOracle_run_eq E.alg E.codec E.secretVec E.rhoIndep E.ivkC
            (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))).challenge
            (dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO) H3 q)))

/-- **True live no-collision Game 1 probability:** projects the live compressed-DB state
`runInteractiveLiveAncillaDB` onto the subspace free of collisions in both slice `1` (`H_ct`) and
slice `2` (`H_pk`). -/
noncomputable def InteractiveXiphosEnv.probNoCollLive (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      let H_rest3 := dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO
      let O3 := xiphosThreeStageLiveOracle E.alg E.codec E.secretVec E.rhoIndep E.ivkC
        pv.challenge H_rest3
      liveAncNoCollMeasProb (A.toInteractiveQAlg pv)
        rfl rfl rfl pv.challenge.ctX H_rest3 O3) /
    (Fintype.card T.SharedSecret : ℝ))

/-- **Hop 0 → 1 on true live games (ZERO residual).**
Proves `|probGame0Live - probGame1Live| ≤ 2 * q_div / √|Seed| + 2 * q_fb / √|Seed|` even when
classical `O_Dec^{U12}` reads the **live** `(H_ct, H_pk, H_FO)` registers! -/
theorem xiphos_game0Live_to_game1Live_prob_le (b : Bool) :
    |E.probGame0Live A b - E.probGame1Live A b| ≤
      2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : Nonempty T.PkHash := T.nonemptyPkHash
  have : Nonempty (XiphosCompDom3 T → BitVec m) := ⟨fun _ => 0#m⟩
  rw [probGame1Live_eq_avgCompDom3]
  unfold InteractiveXiphosEnv.probGame0Live avgCompDom3
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine abs_avg_le_of_forall_abs_le _ _ fun H3 => ?_
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let O_of : (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) →
      T.SharedSecret → DecapQuery T → U12Outcome T.Note := fun s ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
      (E.codec.toTables (spliceTables3 (E.game2Tables s.2.2 ss) H3))
  have hO0 : ∀ s ss ms z,
      decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC
        (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))).challenge
        (E.codec.toTables (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)) = O_of s ss := by
    intro s ss ms z; funext q
    simp only [O_of, decapU12Oracle, decapU12With, XiphosOracleCodec.toTables, spliceTables3,
      mergeTables3, dropOracle3, InteractiveXiphosEnv.game0Tables, InteractiveXiphosEnv.game2Tables]
  have hOm : ∀ s ss z,
      decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC
        (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))).challenge
        (E.codec.toTables (spliceTables3 (E.gameMidTables s.2.2 ss z) H3)) = O_of s ss := by
    intro s ss z; funext q
    simp only [O_of, decapU12Oracle, decapU12With, XiphosOracleCodec.toTables, spliceTables3,
      mergeTables3, dropOracle3, InteractiveXiphosEnv.gameMidTables, InteractiveXiphosEnv.game2Tables]
  simp_rw [hO0]
  let fMid := fun s ss z =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.gameMidTables s.2.2 ss z) H3)
      (fun _ => O_of s ss)
  let pMid := ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss, (∑ z, fMid s ss z) / (Fintype.card T.Seed : ℝ)) / (Fintype.card T.SharedSecret : ℝ))
  let f0 := fun s ss z ms =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
      (fun _ => O_of s ss)
  have h1 : |∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss, (∑ z, (∑ ms, f0 s ss z ms) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.SharedSecret : ℝ)) - pMid| ≤
      2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
    have hrearr : (∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, (∑ z, (∑ ms, f0 s ss z ms) / (Fintype.card T.Seed : ℝ)) /
          (Fintype.card T.Seed : ℝ)) / (Fintype.card T.SharedSecret : ℝ))) - pMid =
        ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, (∑ z, (((∑ ms, f0 s ss z ms) / (Fintype.card T.Seed : ℝ)) - fMid s ss z)) /
          (Fintype.card T.Seed : ℝ)) / (Fintype.card T.SharedSecret : ℝ)) := by
      dsimp only [pMid]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
      refine congrArg ((E.gameRealSampleDist s).toReal * ·) (congrArg (· / _) ?_)
      refine Finset.sum_congr rfl fun ss _ => by rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [hrearr]
    obtain ⟨⟨s₀, ss₀, z₀⟩, hmax⟩ := pmf_expect_avg2_exists_max E.gameRealSampleDist
      fun s ss z => ((∑ ms,
        interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3) (fun _ => O_of s ss)) /
        (Fintype.card T.Seed : ℝ)) - fMid s ss z
    refine hmax.trans ?_
    let pv₀ := E.viewOf s₀.1 s₀.2.1 (E.alg.aeadEncrypt s₀.2.2 (if b then E.pt1 else E.pt0))
    let Hrest₀ := dropOracle (spliceTables3 (E.gameMidTables s₀.2.2 ss₀ z₀) H3) .H_div
    have hm := multi_hidden_fiber_lift_prob_le (A.toInteractiveQAlg pv₀) .H_div Prod.fst Hrest₀
      E.divOracleG (E.baseTables .H_div) (fun _ => O_of s₀ ss₀)
      (fun ms p hp => by simp [InteractiveXiphosEnv.divOracleG, hp])
    have heq1 : ∀ ms, mergeTables .H_div Hrest₀ (E.divOracleG ms) =
        spliceTables3 (E.game0Tables s₀.2.2 ss₀ ms z₀) H3 := fun ms => funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.game0Tables, InteractiveXiphosEnv.gameMidTables]
    have heq2 : mergeTables .H_div Hrest₀ (E.baseTables .H_div) =
        spliceTables3 (E.gameMidTables s₀.2.2 ss₀ z₀) H3 := funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.gameMidTables]
    simp_rw [heq1, heq2] at hm; exact hm
  let f2 := fun s ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game2Tables s.2.2 ss) H3)
      (fun _ => O_of s ss)
  have h2 : |pMid - ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss, f2 s ss) / (Fintype.card T.SharedSecret : ℝ))| ≤
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
    have hrearr2 : pMid - ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, f2 s ss) / (Fintype.card T.SharedSecret : ℝ)) =
        ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, (((∑ z, fMid s ss z) / (Fintype.card T.Seed : ℝ)) - f2 s ss)) /
          (Fintype.card T.SharedSecret : ℝ)) := by
      dsimp only [pMid]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hrearr2]
    obtain ⟨⟨s₀, ss₀⟩, hmax⟩ := pmf_expect_avg_exists_max E.gameRealSampleDist
      fun s ss => ((∑ z, fMid s ss z) / (Fintype.card T.Seed : ℝ)) - f2 s ss
    refine hmax.trans ?_
    let pv₀ := E.viewOf s₀.1 s₀.2.1 (E.alg.aeadEncrypt s₀.2.2 (if b then E.pt1 else E.pt0))
    let Hrest₀ := dropOracle (spliceTables3 (E.game2Tables s₀.2.2 ss₀) H3) .H_fb
    have hm := multi_hidden_fiber_lift_prob_le (A.toInteractiveQAlg pv₀) .H_fb Prod.fst Hrest₀
      E.fbOracleG (E.baseTables .H_fb) (fun _ => O_of s₀ ss₀)
      (fun z p hp => by simp [InteractiveXiphosEnv.fbOracleG, hp])
    have heq1 : ∀ z, mergeTables .H_fb Hrest₀ (E.fbOracleG z) =
        spliceTables3 (E.gameMidTables s₀.2.2 ss₀ z) H3 := fun z => funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.gameMidTables, InteractiveXiphosEnv.game2Tables]
    have heq2 : mergeTables .H_fb Hrest₀ (E.baseTables .H_fb) =
        spliceTables3 (E.game2Tables s₀.2.2 ss₀) H3 := funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.game2Tables]
    simp_rw [heq1, heq2] at hm; exact hm
  exact (abs_sub_le _ pMid _).trans (add_le_add h1 h2)

/-- **Game 0 `H_FO(m*, pkh*)` reprogramming identity (live `O_Dec^{U12}`, exact).**
When `H_FO` is uniform and `(m*, pkh*)` is reprogrammed to uniform independent `r*` in BOTH the
quantum `H_FO` oracle AND live classical `O_Dec^{U12}`, the resulting probability equals
`E.probGame0Live A b` identically. -/
theorem probGame0Live_eq_avg_foReprog (b : Bool) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
    (∑ rStar : BitVec m, avgCompDom3 fun H3 =>
      ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss : T.SharedSecret, (∑ z : T.Seed, (∑ ms : T.Seed,
          let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
          let H := spliceTables3Reprog E (E.game0Tables s.2.2 ss ms z) H3 rStar
          interactiveProb (A.toInteractiveQAlg pv) H
            (fun _ => decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
              (E.codec.toTables H))) /
          (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.SharedSecret : ℝ))) /
      (Fintype.card (BitVec m) : ℝ) =
    E.probGame0Live A b := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold InteractiveXiphosEnv.probGame0Live avgCompDom3
  have hswap : ∀ (f : (XiphosCompDom3 T → BitVec m) → BitVec m → ℝ),
      (∑ rStar : BitVec m, (∑ H3 : XiphosCompDom3 T → BitVec m, f H3 rStar) /
          (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)) /
        (Fintype.card (BitVec m) : ℝ) =
      (∑ H3, ∑ rStar, f H3 rStar) /
        ((Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) * (Fintype.card (BitVec m) : ℝ)) := by
    intro f; rw [← Finset.sum_div, div_div, Finset.sum_comm]
  have h1 := avg_spliceTables3Reprog_eq_avgCompDom3 E E.baseTables fun H =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret, (∑ z : T.Seed, (∑ ms : T.Seed,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        let Hs := mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 (E.game0Tables s.2.2 ss ms z) .H_ct .H_pk .H_FO)
          (H .H_ct) (H .H_pk) (H .H_FO)
        interactiveProb (A.toInteractiveQAlg pv) Hs
          (fun _ => decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
            (E.codec.toTables Hs))) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.SharedSecret : ℝ))
  have hlhs : ∀ (s : MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey)
      (ss : T.SharedSecret) (z ms : T.Seed) (rStar : BitVec m) (H3 : XiphosCompDom3 T → BitVec m),
      (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 (E.game0Tables s.2.2 ss ms z) .H_ct .H_pk .H_FO)
        (spliceTables3Reprog E E.baseTables H3 rStar .H_ct)
        (spliceTables3Reprog E E.baseTables H3 rStar .H_pk)
        (spliceTables3Reprog E E.baseTables H3 rStar .H_FO)) =
      spliceTables3Reprog E (E.game0Tables s.2.2 ss ms z) H3 rStar := fun _ _ _ _ _ _ => rfl
  have hrhs : ∀ (s : MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey)
      (ss : T.SharedSecret) (z ms : T.Seed) (H3 : XiphosCompDom3 T → BitVec m),
      (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 (E.game0Tables s.2.2 ss ms z) .H_ct .H_pk .H_FO)
        (spliceTables3 E.baseTables H3 .H_ct)
        (spliceTables3 E.baseTables H3 .H_pk)
        (spliceTables3 E.baseTables H3 .H_FO)) =
      spliceTables3 (E.game0Tables s.2.2 ss ms z) H3 := fun _ _ _ _ _ => rfl
  unfold avgCompDom3 at h1
  simp_rw [hlhs, hrhs] at h1
  exact h1

/-- **Live Game 0 `H_FO(m*, pkh*)` decoupling (semi-classical O2H + live `O_Dec` telescoping).** -/
theorem game0Live_hfo_decouple_semiclassical_prob_le
    (pv : PublicView T M)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (H_base : T.Msg × T.PkHash → BitVec m)
    (mStar : T.Msg) (pkhStar : T.PkHash) (rStar : BitVec m) :
    let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
    let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
    let H_g := mergeTables .H_FO H_rest (foReprog H_base mStar pkhStar rStar)
    let H_h := mergeTables .H_FO H_rest H_base
    let O_g := decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge (E.codec.toTables H_g)
    let O_h := decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge (E.codec.toTables H_h)
    let S : Set (T.Msg × T.PkHash) := {p | p.1 = mStar ∧ p.2 = pkhStar}
    |interactiveProb (A.toInteractiveQAlg pv) H_g (fun _ => O_g) -
      interactiveProb (A.toInteractiveQAlg pv) H_h (fun _ => O_h)| ≤
      2 * Real.sqrt ((A.qRO .H_FO : ℝ) *
        puncturedFindProbBitVec
          (projectToSingleOracle (A.toInteractiveQAlg pv) .H_FO H_rest (fun _ => O_g))
          H_base S) +
      ∑ r : Fin qD,
        roundDisagreeProb (A.toInteractiveQAlg pv) H_h O_g O_h r :=
  game0_hfo_replace_indep_semiclassical_prob_le A pv H_rest H_base mStar pkhStar rStar _ _

/-- **Live Game 0 `H_FO(m*, pkh*)` decoupling for a uniform hidden message `m*`.** -/
theorem game0Live_hfo_decouple_hidden_msg_prob_le
    (pv : PublicView T M)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (H_base : T.Msg × T.PkHash → BitVec m) (pkhStar : T.PkHash) (rStar : BitVec m)
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
    let _ : Fintype T.PkHash := T.fintypePkHash
    |((∑ mStar : T.Msg,
        interactiveProb (A.toInteractiveQAlg pv)
          (mergeTables .H_FO H_rest (foReprog H_base mStar pkhStar rStar)) O_dec) /
      (Fintype.card T.Msg : ℝ)) -
      interactiveProb (A.toInteractiveQAlg pv) (mergeTables .H_FO H_rest H_base) O_dec| ≤
      2 * (A.qRO .H_FO : ℝ) / Real.sqrt (Fintype.card T.Msg : ℝ) :=
  game0_hfo_replace_indep_hidden_msg_prob_le A pv H_rest H_base pkhStar rStar O_dec

/-- **Internal live joint `(H_ct, H_pk)` collision projection bound (`hCollLive` discharged!).**
Bounds `|E.probGame1Live A b - E.probNoCollLive A b|` directly on the true live compressed-DB
execution `runInteractiveLiveAncillaDB`, with exact query budgets `A.qRO .H_ct + 2 * qD` and
`A.qRO .H_pk + 2 * qD`. -/
theorem xiphos_live_coll_proj_prob_le (b : Bool) :
    |E.probGame1Live A b - E.probNoCollLive A b| ≤
      qromCollBound (A.qRO .H_ct + 2 * qD) m +
      qromCollBound (A.qRO .H_pk + 2 * qD) m := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let term : (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) →
      T.SharedSecret → ℝ := fun s ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    let H_rest3 := dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO
    let O3 := xiphosThreeStageLiveOracle E.alg E.codec E.secretVec E.rhoIndep E.ivkC
      pv.challenge H_rest3
    liveAncMeasProb (A.toInteractiveQAlg pv) rfl rfl rfl pv.challenge.ctX H_rest3 O3 -
      liveAncNoCollMeasProb (A.toInteractiveQAlg pv) rfl rfl rfl pv.challenge.ctX H_rest3 O3
  have hdiff : E.probGame1Live A b - E.probNoCollLive A b =
      ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss : T.SharedSecret, term s ss) / (Fintype.card T.SharedSecret : ℝ)) := by
    unfold InteractiveXiphosEnv.probGame1Live InteractiveXiphosEnv.probNoCollLive
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hdiff]
  obtain ⟨⟨s₀, ss₀⟩, hmax⟩ := pmf_expect_avg_exists_max E.gameRealSampleDist term
  exact hmax.trans (liveAncMeasProb_sub_noColl_le (A.toInteractiveQAlg _)
    xiphos_ct_ne_pk xiphos_ct_ne_fo xiphos_pk_ne_fo rfl rfl rfl _ _ _)

omit [Fintype T.Div] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- **Exact single-round unqueried-`H_FO` valid-ciphertext bound for live `O_Dec^{U12}`!**
For any valid compressed-DB state `ψ` whose `H_FO` slice (`Sum.inr ∘ Sum.inr`) contains no entry
satisfying `foEncRel alg codec.toFoRand pubKeys pubPkh q.ctX`, the probability that decompressing
the joint oracle register produces a table `H` where live `O_Dec^{U12}(H, q)` decrypts to a
published key `(pubKeys j).2` and passes FO re-encryption is at most
`(Γ / 2 ^ m) * ‖ψ‖ ^ 2 ≤ (2 : ℝ) ^ (-γ) * ‖ψ‖ ^ 2` (exact factor `1`, no factor of `2`). -/
theorem xiphos_live_unextracted_valid_ct_prob_le {γ : ℕ} {Z : Type} [Fintype Z]
    (alg : XiphosAlg T) (codec : XiphosOracleCodec T m)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (hinjPkh : Function.Injective pubPkh)
    (ivkC : T.ClassicalIvk)
    (baseRest : OtherTables3 XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct .H_pk .H_FO)
    (q : DecapQuery T) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      letI : DecidableEq T.Ct := T.decEqCt
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (codec.toFoRand r) pk msg = c).card ≤ Γ)
    (hγ : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹)
    {ψ : QState (XiphosCompDom3 T × BitVec m × Z × DB (XiphosCompDom3 T) m)}
    (hvalid : ValidCompState ψ)
    (hnoRel :
      letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
      letI : DecidableEq T.Msg := T.decEqMsg; letI : DecidableEq T.PkHash := T.decEqPkHash
      dbSliceRelProj (Z := Z) (Sum.inr ∘ Sum.inr : (T.Msg × T.PkHash) → XiphosCompDom3 T)
        (foEncRel alg codec.toFoRand pubKeys pubPkh q.ctX) ψ = 0) :
    let target : (T.Ct → BitVec m) → (T.Pk → BitVec m) → Z → T.Msg × T.PkHash :=
      fun Hct Hpk _ =>
        let msg := alg.pkeDecrypt s q.ctX
        let ssX := codec.toSharedSecret
          (baseRest ⟨.H_ss, by decide, by decide, by decide⟩ (msg, codec.toCtHash (Hct q.ctX)))
        let k := codec.toAeadKey
          (baseRest ⟨.H_KDF, by decide, by decide, by decide⟩ (alg.kaAgree ivkC q.epk, q.epk, ssX))
        let pk := match alg.aeadDecrypt k q.aeadCt with
          | none => alg.derivePk s (rhoOf alg.zeroDiv)
          | some pt => alg.derivePk s (rhoOf (alg.extractDiv pt))
        (msg, codec.toPkHash (Hpk pk))
    let badPred : (XiphosCompDom3 T × BitVec m × Z × DB (XiphosCompDom3 T) m) → Prop :=
      fun t =>
        let H := dbToTable t.2.2.2
        let x₀ := target (fun x => H (Sum.inl x)) (fun x => H (Sum.inr (Sum.inl x))) t.2.2.1
        foEncRel alg codec.toFoRand pubKeys pubPkh q.ctX x₀ (H (Sum.inr (Sum.inr x₀)))
    haveI : Fintype T.Msg := T.fintypeMsg; haveI : Fintype T.PkHash := T.fintypePkHash
    haveI : DecidableEq T.Msg := T.decEqMsg; haveI : DecidableEq T.PkHash := T.decEqPkHash
    haveI : DecidablePred badPred := fun _ => inferInstance
    measProb (coordProj {t | badPred t}) (decompAllLift m ψ) ≤ ((2 : ℝ) ^ γ)⁻¹ * ‖ψ‖ ^ 2 := by
  intro target badPred
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  have _ := hpub
  have hbase := decompAllLift_slice3_dynamic_rel_prob_le
    (foEncRel alg codec.toFoRand pubKeys pubPkh q.ctX) Γ
    (foEncRel_fiber_card_le alg codec.toFoRand pubKeys pubPkh q.ctX hinjPkh Γ hspread)
    target hvalid hnoRel
  exact hbase.trans (by gcongr)

/-- Failing-plaintext relation on the `H_FO` slice: `(msg, pkh) ↦ rBits` triggers a Kopis PKE
decryption failure under secret `s` for some published key `j` with `pubPkh j = pkh`. -/
def ffpRel (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) :
    (T.Msg × T.PkHash) → BitVec m → Prop :=
  fun x rBits =>
    ∃ j : Fin M, x.2 = pubPkh j ∧
      alg.pkeDecrypt s (alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 x.1) ≠ x.1

/-- Decidability of `ffpRel`. -/
instance instDecidableRelFfpRel (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) :
    DecidableRel (ffpRel alg toFoRand s pubKeys pubPkh) := fun _ _ => by
  letI : DecidableEq T.PkHash := T.decEqPkHash; letI : DecidableEq T.Msg := T.decEqMsg
  exact Fintype.decidableExistsFintype

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- **Exact 3-case live `O_Dec^{U12}` vs `simDecapU12FromDB` trichotomy.**
For any live table `O`, consistent database `D_FO`, and non-challenge query `q`, any disagreement
between real `decapU12Oracle` and `simDecapU12FromDB` falls into:
- **Case (a)**: collision in `H_ct` or `H_pk`;
- **Case (b)**: unextracted valid ciphertext (`unextractedValidCt`) or unpublished diversifier
  (`unpublishedDivForge`);
- **Case (c)**: explicit `MFfpNgWitness` **AND** a `dbHasRel (ffpRel ...)` hit inside `D_FO`! -/
theorem live_decap_vs_sim_trichotomy
    (alg : XiphosAlg T) (codec : XiphosOracleCodec T m)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (D_FO : DB (T.Msg × T.PkHash) m)
    (hcons : ∀ x rBits, D_FO x = some rBits → codec.toFoRand rBits = codec.toTables H .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T)
    (hne : decapU12Oracle alg s rhoOf ivkC challenge (codec.toTables H) q ≠
      (if q = challenge then .botStage1
       else simDecapU12FromDB alg codec.toFoRand pubKeys ivkC (codec.toTables H) D_FO msgs q)) :
    (¬ Function.Injective (codec.toTables H .H_ct) ∨
     ¬ Function.Injective (codec.toTables H .H_pk)) ∨
    (∃ br : QromClosureFoBreak alg s rhoOf pubKeys ivkC (codec.toTables H) D_FO msgs q,
      match br with
      | .unextractedValidCt _ _ _ _ _ _ _ _ => True
      | .unpublishedDivForge _ _ _ _ _ _ _ _ => True
      | .ffpWitness w =>
        dbHasRel (ffpRel alg codec.toFoRand s pubKeys (fun j => codec.toTables H .H_pk (pubKeys j).2))
          D_FO ∧
        w.fails = w.fails) := by
  by_cases hch : q = challenge
  · exact absurd (by simp [decapU12Oracle, hch]) hne
  · let hne' : decapU12With alg s rhoOf ivkC (codec.toTables H) q ≠
        simDecapU12FromDB alg codec.toFoRand pubKeys ivkC (codec.toTables H) D_FO msgs q := by
      simpa [decapU12Oracle, hch] using hne
    right
    refine ⟨closureFoSimReduction alg codec.toFoRand s rhoOf pubKeys hpub ivkC
      (codec.toTables H) D_FO hcons msgs q hne', ?_⟩
    unfold closureFoSimReduction
    dsimp only
    split
    · trivial
    · trivial
    · next w hcand =>
      split at hcand
      · next j mSim ptSim hcand' =>
        cases hcand
        rcases (findDbCandidate_some hcand').2 with ⟨rBits, hd, hct, ha, hdiv⟩
        refine ⟨⟨(mSim, codec.toTables H .H_pk (pubKeys j).2), rBits, hd, j, rfl, ?_⟩, rfl⟩
        rw [hcons _ _ hd]
        rw [hcons _ _ hd] at hct
        intro hrec; apply hne'
        have hm : alg.pkeDecrypt s q.ctX = mSim := by rw [← hct]; exact hrec
        have hpk : alg.derivePk s (rhoOf (alg.extractDiv ptSim)) = (pubKeys j).2 := by
          rw [hdiv, ← hpub j]
        dsimp only [decapU12With, simDecapU12FromDB]
        rw [hcand', hm, ha]; dsimp only; rw [hpk, hct, ite_eq_left rfl]; rfl
      · split at hcand
        · exact False.elim (hne' (by simp [decapU12With, simDecapU12FromDB, *]))
        · split at hcand
          · cases hcand
          · split at hcand
            · split at hcand
              · cases hcand
              · next ptReal haead j hj hdiv hmem rBits hd =>
                exact False.elim (findDbCandidate_none ‹_› j _ rBits ptReal hmem hd
                  (by
                    have hre : alg.pkeEncrypt
                        (codec.toTables H .H_FO (alg.pkeDecrypt s q.ctX,
                          codec.toTables H .H_pk (alg.derivePk s (rhoOf (alg.extractDiv ptReal)))))
                        (alg.derivePk s (rhoOf (alg.extractDiv ptReal))) (alg.pkeDecrypt s q.ctX) = q.ctX := by
                      by_contra hctne; apply hne'
                      simp [decapU12With, simDecapU12FromDB, *, Ne.symm hctne]
                    rw [hcons _ _ hd]
                    simpa only [show (pubKeys j).2 = alg.derivePk s (rhoOf (alg.extractDiv ptReal)) by
                      rw [hpub j, hj]] using hre)
                  haead hj.symm)
            · cases hcand

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- **Compressed-DB `M-FFP-NG` relation-hit probability bound.**
If at most `Γ_ffp` randomness values `rBits : BitVec m` fail decryption per `(msg, pkh)` input,
then after `qFO` queries to `H_FO`, the probability that the compressed database `D_FO` records a
failing plaintext (`dbHasRel (ffpRel ...)`) is at most `8 * qFO ^ 2 * (Γ_ffp / 2 ^ m)`. -/
theorem compressed_mFfpNg_hit_prob_le {qFO : ℕ} {Z : Type} [Fintype Z]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (Γ_ffp : ℕ)
    (hΓ : ∀ x : T.Msg × T.PkHash,
      letI : DecidableEq T.Msg := T.decEqMsg; letI : DecidableEq T.PkHash := T.decEqPkHash
      (Finset.univ.filter (ffpRel alg toFoRand s pubKeys pubPkh x)).card ≤ Γ_ffp)
    (A_fo : @QAlg (T.Msg × T.PkHash) (BitVec m) Z
      (@instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash) (instFintypeBitVec m) _ qFO) :
    letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.Msg := T.decEqMsg; letI : DecidableEq T.PkHash := T.decEqPkHash
    measProb (dbRelProj (ffpRel alg toFoRand s pubKeys pubPkh)) (runCompAlg A_fo) ≤
      8 * (qFO : ℝ) ^ 2 * ((Γ_ffp : ℝ) / (2 ^ m : ℝ)) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  exact dbRel_hit_prob_le A_fo (ffpRel alg toFoRand s pubKeys pubPkh) Γ_ffp hΓ

/-- **Minimal honest residual for the live-database Hop 1 → 2 reduction.**
Compared to `MultiCompressed.CompressedClosureFoResidual`:
- Classical `O_Dec^{U12}` in `probGame0Live` / `probGame1Live` / `probNoCollLive` now reads the
  **live** oracle registers `(H_ct, H_pk, H_FO)` (zero mismatch with fixed `E.baseTables`).
- `hCollLive` is **discharged internally** by `xiphos_live_coll_proj_prob_le` on the
  ancilla-compiled live `CompDom3` execution (query budgets `A.qRO .H_ct + 2 * qD` and
  `A.qRO .H_pk + 2 * qD`).
- `suffixFOQueryCount` (`≤ A.qRO .H_FO`), single-round unqueried-`H_FO` extraction
  (`xiphos_live_unextracted_valid_ct_prob_le`, exact `≤ (2 : ℝ) ^ (-γ) * ‖ψ‖ ^ 2`), and the
  3-case dichotomy (`live_decap_vs_sim_trichotomy`) are all proven internally.
Only the two genuine multi-round adaptive coupling steps remain explicit:
- `hExtLive`: multi-round coupling from `probNoCollLive` to `probExtLive` across
  `unextractedValidCt`, `unpublishedDivForge`, `ε_ik`, `γ`-spreadness, and `aeadForge`.
- `hFfpLive`: multi-round reduction from `.ffpWitness` (already reduced to `dbHasRel ffpRel D`
  by `live_decap_vs_sim_trichotomy`) to standard-basis non-interactive
  `2 * (qD + 1) * mFfpNgAdvantage`. -/
structure LiveClosureFoResidual (Z_ffp : Type) [Fintype Z_ffp]
    (γ : ℕ) (ε_ik aeadForge : ℝ) where
  /-- Intermediate acceptance probability after `D_FO` online extraction. -/
  probExtLive : Bool → ℝ
  /-- Extracted non-interactive `M-FFP-NG` adversary. -/
  ffpAdv : Bool → MFfpNgAdversary T M m Z_ffp (A.qRO .H_FO)
  /-- Minimal residual: multi-round adaptive `unextractedValidCt` / `unpublishedDivForge` / `ε_ik` /
  `γ`-spread / `aeadForge` coupling on the live collision-free `CompDom3` state. -/
  hExtLive : ∀ b,
    |E.probNoCollLive A b - probExtLive b| ≤ ε_ik + gammaSpreadError qD (A.qRO .H_FO) γ + aeadForge
  /-- Minimal residual: multi-round reduction from compressed-DB `.ffpWitness` events to the
  standard-basis non-interactive `mFfpNgAdvantage`. -/
  hFfpLive : ∀ b,
    |probExtLive b - E.probGame2Avg3 A b| ≤
      2 * ((qD : ℝ) + 1) *
        mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
          (ffpAdv b)

/-- **Live-Database Hop 1 → 2 Theorem (Berik U-12 Zero-`s` Leakage, `hCollLive` discharged).** -/
theorem xiphos_live_qrom_u12_zero_s_leakage_prob_le {γ : ℕ}
    {Z_ffp : Type} [Fintype Z_ffp] {ε_ik aeadForge : ℝ}
    (R : LiveClosureFoResidual E A Z_ffp γ ε_ik aeadForge) (b : Bool) :
    |E.probGame1Live A b - E.probGame2Avg3 A b| ≤
      closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct + 2 * qD) (A.qRO .H_pk + 2 * qD) m γ
        (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
          (R.ffpAdv b))
        ε_ik aeadForge := by
  have hColl := xiphos_live_coll_proj_prob_le E A b
  have hExt := R.hExtLive b
  have hFfp := R.hFfpLive b
  unfold closureFoSimBound
  linarith [abs_sub_le (E.probGame1Live A b) (E.probNoCollLive A b) (R.probExtLive b),
    abs_sub_le (E.probGame1Live A b) (R.probExtLive b) (E.probGame2Avg3 A b)]

/-- **Live-Database End-to-End 7-Oracle QROM IND-CCA2 + Berik U-12 Theorem.**
Chains all five games for one `InteractiveXiphosQAdv` with **true live `O_Dec^{U12}(H)`** in
Games 0 and 1, discharging Hop 0 → 1, live `(H_ct, H_pk)` collision exclusion (including the
`2 * qD` ancilla queries per slice), Hops 2 → 3 and 3 → 4, and Game 4 AEAD internally. -/
theorem xiphos_live_qrom_ind_cca2_u12_prob_le {γ : ℕ}
    {Z_ffp : Type} [Fintype Z_ffp] {ε_ik aeadForge : ℝ}
    (R : LiveClosureFoResidual E A Z_ffp γ ε_ik aeadForge) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    |E.probGame0Live A false - E.probGame0Live A true| ≤
      ((2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
          2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
        closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct + 2 * qD) (A.qRO .H_pk + 2 * qD) m γ
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv false)) ε_ik aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A false).owCpaFindProb) +
          2 * (A.qRO .H_KDF : ℝ) /
            Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
        ((mlwrAdvantage E.keyCfg M (buildGame34Avg3Data E A false).keysDist).toReal +
          (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A false).ctDist).toReal)) +
      ((2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
          2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
        closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct + 2 * qD) (A.qRO .H_pk + 2 * qD) m γ
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv true)) ε_ik aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A true).owCpaFindProb) +
          2 * (A.qRO .H_KDF : ℝ) /
            Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
        ((mlwrAdvantage E.keyCfg M (buildGame34Avg3Data E A true).keysDist).toReal +
          (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A true).ctDist).toReal)) +
      (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hbit (b : Bool) :
      |E.probGame0Live A b - E.probGame4Avg3 A b| ≤
        (2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
          2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
        closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct + 2 * qD) (A.qRO .H_pk + 2 * qD) m γ
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv b)) ε_ik aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A b).owCpaFindProb) +
          2 * (A.qRO .H_KDF : ℝ) /
            Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
        ((mlwrAdvantage E.keyCfg M (buildGame34Avg3Data E A b).keysDist).toReal +
          (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A b).ctDist).toReal) := by
    have h01 := xiphos_game0Live_to_game1Live_prob_le E A b
    have h12 := xiphos_live_qrom_u12_zero_s_leakage_prob_le E A R b
    have h23 := qrom_game23_o2h_prob_le (buildGame23Avg3Data E A b)
    rw [(buildGame23Avg3Data_wire E A b).1, (buildGame23Avg3Data_wire E A b).2] at h23
    have h34 := qrom_game34_mlwr_prob_le (buildGame34Avg3Data E A b)
    rw [(buildGame34Avg3Data_wire E A b).1, (buildGame34Avg3Data_wire E A b).2] at h34
    linarith [abs_sub_le (E.probGame0Live A b) (E.probGame1Live A b) (E.probGame2Avg3 A b),
      abs_sub_le (E.probGame2Avg3 A b) (E.probGame3Avg3 A b) (E.probGame4Avg3 A b),
      abs_sub_le (E.probGame0Live A b) (E.probGame2Avg3 A b) (E.probGame4Avg3 A b)]
  have h4 : |E.probGame4Avg3 A false - E.probGame4Avg3 A true| ≤
      (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)).toReal := by
    have := aead_false_sub_true_toReal_le ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)
    rwa [aeadIndCpaGame_buildInteractiveAeadAdvAvg3_eq E A false,
      aeadIndCpaGame_buildInteractiveAeadAdvAvg3_eq E A true] at this
  have ht1 := abs_sub_le (E.probGame0Live A false) (E.probGame4Avg3 A false) (E.probGame4Avg3 A true)
  have ht2 := abs_sub_le (E.probGame0Live A false) (E.probGame4Avg3 A true) (E.probGame0Live A true)
  rw [abs_sub_comm (E.probGame4Avg3 A true) (E.probGame0Live A true)] at ht2
  linarith [hbit false, hbit true]

end LiveXiphos

end Xiphos.QROM
