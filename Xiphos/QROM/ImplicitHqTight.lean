module

public import Xiphos.QROM.ImplicitHq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tightened `q = 2^64` QROM Bounds for Multi-Key Xiphos

Eliminates both `M`-amplified statistical terms that exceed `1` at `q = 2^64, qD = 2^40, M = 10^6`
in `implicitHqGoodCoinsPerBitBound`:

- **Hop `G1c → G1d` (`Qct` collision term):** replaces `hctCompileOracle` (`16 * Qct^3 / 2^m` with
  `Qct = q_ct + 2*(M+1)*q_ss`) by a direct compressed-`H_ct` execution whose `.H_ss` oracle reads
  `D_ct` diagonally, yielding
  `32 * q_ct^3 / 2^m + 288 * qD * (M + 1) / 2^m + 64 * (M + 1) * q_ss^2 / 2^m`.
- **Hop `G1f_diag → G1g_rec` (`goodCoins` DFR term):** removes `decompPubOp` from `.H_ss` via
  `ctHssCleanOp` on `D_ct`, the collision-free contraction `dbNoCollProj`, and the subset-based
  `firstMatch` bound on `D_FO`, then scales all `M` keys simultaneously on `.H_FO` only, yielding
  `48 * q_FO^2 * εDfr` (removing both `M` and `q_ss`).

## Main results
* `norm_decompList_firstMatch_sub_le` — operator-norm perturbation bound
  `‖D_P (W (D_P ψ)) - W ψ‖ ≤ 4 * √(2 * r * ε) * ‖ψ‖` for `r` distinct `firstMatch` slots of
  density at most `ε`.
* `norm_decompListPair_firstMatchXor_sub_le` — Walsh–Hadamard lift to `BitVec m` XOR unitaries.
* `impl_game1c_to_game1d_tight_prob_le` — tightened `G1c → G1d` hop without `2 * (M + 1) * q_ss`
  in the cubic collision term.
* `impl_compDiag_to_compRecorded_tight_prob_le` — tightened `G1f_diag → G1g_rec` hop with
  `48 * q_FO^2 * εDfr`.
* `honest_implicit_hq_tight_ind_cca2_u12_prob_le` — end-to-end IND-CCA2 and Berik U-12 capstone
  using `implicitHqTightPerBitBound` (pays `4 * εBadKey` instead of `3 * εBadKey`).
* `xiphos{768,1024}_implicit_hq_{goodCoins_wave11,tight}_stat_arith`,
  `xiphos{768,1024}_implicit_hq_tight_munion_stat_arith`, and
  `xiphos{768,1024}_implicit_hq_tight_stat_arith_g242` — power-of-two statistical subtotal bounds
  at `γ = 255` and `γ = 242`, across single-key, conditional, and `M`-union DFR values.

## Scope and caveats
The concrete arithmetic theorems are formula evaluations of the statistical subtotal substituting
`εSpreadUnpub := εSpread` and `pkeChallengeDfr ≤ δ`, excluding `8 * εBadKey` (two-bit;
`6 * εBadKey` for Wave 11), `2 * qD * εBadSingle` (when `εSpreadUnpub` carries a bad-matrix tail),
`2 * qD * εFresh`, and computational terms (`2 * (q_FO + q_ss) * √Adv_OW`, sampler, and MLWR terms).
They treat `PublishedKeyDfrBound` as a parameter `δ`: independence across the `M` keys alone
still permits `M * δ`-order `𝔼[max_j X_j]` (`1 - (1 - δ)^M` holds only for independent Bernoulli
indicators of mean `δ`, whereas `pkeKeyDfr` takes values in `[0, 1]`), so independence cannot
establish a better universal guarantee; the Lean union bound itself is sound. Closing the 20-bit
gap between single-key DFRs (`2^-136`/`2^-165`) and `M`-key union-bound marginals
(`2^-116`/`2^-145`) requires sub-exponential tail concentration of the per-key DFR over `(s, ρ_j)`
(or pulling `⨆ j` outside `𝔼`). At `δ = 2^-116`, Kopis-768 exceeds `2^18 > 1` at `q = 2^64`
(max `q = 2^54`).
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped InnerProductSpace
attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Master `firstMatch` decompression perturbation bound -/

section FirstMatchDecomp

variable {X : Type*} {m : ℕ}

private theorem sum_db_split_t {α : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid α]
    (m : ℕ) (x : X) (F : DB X m → α) :
    ∑ D : DB X m, F D =
      ∑ D_rest : DBRest X m x, ∑ d : Option (BitVec m), F (dbMerge x D_rest d) := by
  rw [← Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl, Fintype.sum_prod_type]; rfl

private theorem update_dbMerge_eq [DecidableEq X] (x : X) (Dr : DBRest X m x)
    (d₁ d₂ : Option (BitVec m)) :
    Function.update (dbMerge x Dr d₁) x d₂ = dbMerge x Dr d₂ := by
  funext y; by_cases hy : y = x
  · subst hy; simp
  · simp [hy, dbMerge_ne]

private theorem update_dbMerge_ne [DecidableEq X] {x y : X} (hne : y ≠ x)
    (Dr : DBRest X m x) (d d' : Option (BitVec m)) :
    Function.update (dbMerge x Dr d) y d' = dbMerge x (Function.update Dr ⟨y, hne⟩ d') d := by
  funext z
  by_cases hzx : z = x
  · subst hzx; simp [hne.symm]
  · by_cases hzy : z = y
    · subst hzy; rw [Function.update_self, dbMerge_ne hne, Function.update_self]
    · rw [Function.update_of_ne hzy, dbMerge_ne hzx, dbMerge_ne hzx,
        Function.update_of_ne (show (⟨z, hzx⟩ : {x' : X // x' ≠ x}) ≠ ⟨y, hne⟩ from fun h => hzy (congrArg Subtype.val h))]

private theorem restrict_dbMerge_eq [DecidableEq X] (x : X) (Dr : DBRest X m x)
    (d : Option (BitVec m)) :
    (fun u : {x' : X // x' ≠ x} => dbMerge x Dr d u.1) = Dr :=
  funext fun u => dbMerge_ne u.2 Dr d

/-- Local decompression `stdDecompLocal m` acting on a single database coordinate `x`. -/
noncomputable def decompCoord [DecidableEq X] (m : ℕ) (x : X) :
    QState (DB X m) →ₗ[ℂ] QState (DB X m) where
  toFun ψ := WithLp.toLp 2 fun D =>
    ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' * ψ (Function.update D x d')
  map_add' _ _ := by ext _; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext _; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

/-- Coordinate formula for `decompCoord m x` on a merged database. -/
theorem decompCoord_apply_merge [DecidableEq X] (m : ℕ) (x : X) (ψ : QState (DB X m))
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    decompCoord m x ψ (dbMerge x D_rest d) =
      ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ (dbMerge x D_rest d') := by
  change ∑ d', stdDecompMat m (dbMerge x D_rest d x) d' *
      ψ (Function.update (dbMerge x D_rest d) x d') = _
  simp only [dbMerge_self, update_dbMerge]

/-- `decompCoord m x` is self-adjoint. -/
theorem decompCoord_selfAdjoint [Fintype X] [DecidableEq X] (m : ℕ) (x : X)
    (ψ φ : QState (DB X m)) :
    ⟪decompCoord m x ψ, φ⟫_ℂ = ⟪ψ, decompCoord m x φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  rw [sum_db_split_t m x, sum_db_split_t m x]
  refine Finset.sum_congr rfl fun D_rest _ => ?_
  simp_rw [decompCoord_apply_merge, map_sum, map_mul, star_stdDecompMat, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun d _ => ?_
  rw [stdDecompMat_symm m d d']; ring

/-- `decompCoord m x` is involutive. -/
theorem decompCoord_apply_self [DecidableEq X] (m : ℕ) (x : X) (ψ : QState (DB X m)) :
    decompCoord m x (decompCoord m x ψ) = ψ := by
  ext D
  change ∑ d₁, stdDecompMat m (D x) d₁ *
      (∑ d₂, stdDecompMat m (Function.update D x d₁ x) d₂ *
        ψ (Function.update (Function.update D x d₁) x d₂)) = ψ D
  simp_rw [Function.update_self, Function.update_idem, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ d₂, ∑ d₁, stdDecompMat m (D x) d₁ * (stdDecompMat m d₁ d₂ * ψ (Function.update D x d₂))
      = ∑ d₂, (∑ d₁, stdDecompMat m (D x) d₁ * stdDecompMat m d₁ d₂) *
          ψ (Function.update D x d₂) :=
        Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ d₂, (if D x = d₂ then (1 : ℂ) else 0) * ψ (Function.update D x d₂) :=
        Finset.sum_congr rfl fun d₂ _ => by rw [stdDecompMat_mul_self]
    _ = ψ D := by
        rw [Finset.sum_eq_single (D x) (fun _ _ h => by simp [Ne.symm h]) (by simp)]
        simp [Function.update_eq_self]

/-- `decompCoord m x` is unitary. -/
theorem decompCoord_isUnitary [Fintype X] [DecidableEq X] (m : ℕ) (x : X) :
    IsUnitary (decompCoord (X := X) m x) :=
  fun ψ φ => by rw [decompCoord_selfAdjoint, decompCoord_apply_self]

/-- `decompCoord m x₁` and `decompCoord m x₂` commute for distinct coordinates `x₁ ≠ x₂`. -/
theorem decompCoord_comm [DecidableEq X] (m : ℕ) {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (ψ : QState (DB X m)) :
    decompCoord m x₁ (decompCoord m x₂ ψ) = decompCoord m x₂ (decompCoord m x₁ ψ) := by
  ext D
  change ∑ d₁, stdDecompMat m (D x₁) d₁ *
      ∑ d₂, stdDecompMat m (Function.update D x₁ d₁ x₂) d₂ *
        ψ (Function.update (Function.update D x₁ d₁) x₂ d₂) =
    ∑ d₂, stdDecompMat m (D x₂) d₂ *
      ∑ d₁, stdDecompMat m (Function.update D x₂ d₂ x₁) d₁ *
        ψ (Function.update (Function.update D x₂ d₂) x₁ d₁)
  simp_rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Function.update_comm hne]; ring

/-- Composition of `decompCoord m` over a list of coordinates. -/
noncomputable def decompList [DecidableEq X] (m : ℕ) :
    List X → QState (DB X m) →ₗ[ℂ] QState (DB X m)
  | [] => LinearMap.id
  | x :: xs => (decompCoord m x).comp (decompList m xs)

/-- `decompCoord m x` commutes with `decompList m xs` when `x ∉ xs`. -/
theorem decompCoord_comm_decompList [DecidableEq X] (m : ℕ) {x : X} {xs : List X}
    (hx : x ∉ xs) (ψ : QState (DB X m)) :
    decompCoord m x (decompList m xs ψ) = decompList m xs (decompCoord m x ψ) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hxy : x ≠ y := fun e => hx (e ▸ List.mem_cons_self ..)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change decompCoord m x (decompCoord m y (decompList m ys ψ)) =
      decompCoord m y (decompList m ys (decompCoord m x ψ))
    rw [decompCoord_comm m hxy, ih hxs]

/-- `decompList m xs` is unitary. -/
theorem decompList_isUnitary [Fintype X] [DecidableEq X] (m : ℕ) (xs : List X) :
    IsUnitary (decompList (X := X) m xs) := by
  induction xs with
  | nil => exact IsUnitary.id
  | cons x xs ih => exact (decompCoord_isUnitary m x).comp ih

/-- For duplicate-free `xs`, `decompList m xs` is involutive. -/
theorem decompList_apply_self [DecidableEq X] (m : ℕ) {xs : List X} (hnd : xs.Nodup)
    (ψ : QState (DB X m)) :
    decompList m xs (decompList m xs ψ) = ψ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    change decompCoord m x (decompList m xs (decompCoord m x (decompList m xs ψ))) = ψ
    rw [← decompCoord_comm_decompList m hx, decompCoord_apply_self, ih hxs]

/-- `decompList m xs` applied before `decompList m` over the complement equals `decompAll m`. -/
theorem decompAll_eq_decompList_comp [Fintype X] [DecidableEq X] (m : ℕ)
    {xs : List X} (hnd : xs.Nodup) (ψ : QState (DB X m)) :
    let rest := (Finset.univ \ xs.toFinset).toList
    decompAll m ψ = decompList m rest (decompList m xs ψ) := by
  intro rest
  have hcomp : ∀ (ys : List X) (hys : ys.Nodup) (φ : QState (DB X m)) (D : DB X m),
      decompList m ys φ D =
        ∑ f : {x : X // x ∈ ys} → Option (BitVec m),
          (∏ u : {x : X // x ∈ ys}, stdDecompMat m (D u.1) (f u)) *
            φ (fun x => if hx : x ∈ ys then f ⟨x, hx⟩ else D x) := by
    intro ys; induction ys with
    | nil =>
      intro _ φ D
      have huniq : Unique ({x : X // x ∈ ([] : List X)} → Option (BitVec m)) :=
        { default := fun u => absurd u.2 (by simp)
          uniq := fun _ => funext fun u => absurd u.2 (by simp) }
      have hempty : (Finset.univ : Finset {x : X // x ∈ ([] : List X)}) = ∅ := by
        ext u; exact absurd u.2 (by simp)
      rw [Fintype.sum_unique, hempty, Finset.prod_empty, one_mul]
      simp [decompList]
    | cons y ys ih =>
      intro hys φ D
      have hy : y ∉ ys := (List.nodup_cons.mp hys).1
      have hys' : ys.Nodup := (List.nodup_cons.mp hys).2
      change ∑ d : Option (BitVec m), stdDecompMat m (D y) d *
          decompList m ys φ (Function.update D y d) = _
      simp_rw [ih hys' φ, Finset.mul_sum]
      let e : Option (BitVec m) × ({x : X // x ∈ ys} → Option (BitVec m)) ≃
          ({x : X // x ∈ y :: ys} → Option (BitVec m)) :=
        { toFun := fun p u =>
            if h : u.1 = y then p.1 else p.2 ⟨u.1, (List.mem_cons.mp u.2).resolve_left h⟩
          invFun := fun g => (g ⟨y, List.mem_cons_self ..⟩, fun u => g ⟨u.1, List.mem_cons_of_mem _ u.2⟩)
          left_inv := fun ⟨_, _⟩ => Prod.ext (by simp)
            (funext fun u => by simp [show u.1 ≠ y from fun e => hy (e ▸ u.2)])
          right_inv := fun g => funext fun u => by
            by_cases h : u.1 = y
            · simp only [dite_eq_left h]; exact congrArg g (Subtype.ext h.symm)
            · simp [h] }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun g _ => ?_
      have hprod : (∏ u : {x : X // x ∈ y :: ys}, stdDecompMat m (D u.1) (e (d, g) u)) =
          stdDecompMat m (D y) d * ∏ u : {x : X // x ∈ ys}, stdDecompMat m (D u.1) (g u) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨y, List.mem_cons_self ..⟩ : {x // x ∈ y :: ys}))]
        congr 1
        · simp [e]
        · refine Finset.prod_bij (fun u hu => ⟨u.1, (List.mem_cons.mp u.2).resolve_left
              (fun he => (Finset.mem_erase.mp hu).1 (Subtype.ext he))⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun u _ => ⟨⟨u.1, List.mem_cons_of_mem _ u.2⟩,
              Finset.mem_erase.mpr ⟨fun he => hy (by
                have hv : u.1 = y := congrArg Subtype.val he
                exact hv ▸ u.2), Finset.mem_univ _⟩, rfl⟩)
            (fun u hu => by
              have hne : u.1 ≠ y := fun he => (Finset.mem_erase.mp hu).1 (Subtype.ext he)
              simp [e, hne])
      have hupd : (fun x => if hx : x ∈ ys then g ⟨x, hx⟩ else Function.update D y d x) =
          (fun x => if hx : x ∈ y :: ys then e (d, g) ⟨x, hx⟩ else D x) := by
        funext x; by_cases hxy : x = y
        · subst hxy; simp [hy, e]
        · by_cases hxs : x ∈ ys <;> simp [hxy, hxs, e]
      have hprod2 : (∏ u : {x : X // x ∈ ys}, stdDecompMat m (Function.update D y d u.1) (g u)) =
          ∏ u : {x : X // x ∈ ys}, stdDecompMat m (D u.1) (g u) :=
        Finset.prod_congr rfl fun u _ => by
          have hne : u.1 ≠ y := fun he => hy (he ▸ u.2)
          rw [Function.update_of_ne hne]
      rw [hprod, hprod2, hupd]; ring
  have hmem_iff : ∀ x : X, x ∈ rest ↔ x ∉ xs := fun x => by simp [rest]
  have hnd_r : rest.Nodup := Finset.nodup_toList _
  ext D
  symm
  rw [hcomp rest hnd_r _ D]
  simp_rw [hcomp xs hnd ψ, Finset.mul_sum]
  let e : ({x : X // x ∈ rest} → Option (BitVec m)) × ({x : X // x ∈ xs} → Option (BitVec m)) ≃
      DB X m :=
    { toFun := fun p x =>
        if h : x ∈ xs then p.2 ⟨x, h⟩ else p.1 ⟨x, (hmem_iff x).mpr h⟩
      invFun := fun D' => (fun u => D' u.1, fun u => D' u.1)
      left_inv := fun ⟨_, _⟩ => Prod.ext
        (funext fun u => by simp [(hmem_iff u.1).mp u.2])
        (funext fun u => by simp [u.2])
      right_inv := fun D' => funext fun x => by by_cases h : x ∈ xs <;> simp [h] }
  rw [decompAll_apply, ← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun f₂ _ => ?_
  have harg : (fun x => if hx : x ∈ xs then f₂ ⟨x, hx⟩
      else if hr : x ∈ rest then f₁ ⟨x, hr⟩ else D x) = e (f₁, f₂) := by
    funext x; by_cases h : x ∈ xs <;> simp [h, (hmem_iff x).mpr, e]
  have hprod : (∏ u : {x : X // x ∈ rest}, stdDecompMat m (D u.1) (f₁ u)) *
      (∏ u : {x : X // x ∈ xs}, stdDecompMat m (D u.1) (f₂ u)) =
      ∏ x : X, stdDecompMat m (D x) (e (f₁, f₂) x) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : X => x ∉ xs)]
    congr 1
    · refine Finset.prod_bij (fun u _ => u.1)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff u.1).mp u.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (hmem_iff x).mpr (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => by simp [e, (hmem_iff u.1).mp u.2])
    · refine Finset.prod_bij (fun u _ => u.1)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr u.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, not_not.mp (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => by simp [e, u.2])
  have hprod2 : (∏ u : {x : X // x ∈ xs},
        stdDecompMat m (if hr : u.1 ∈ rest then f₁ ⟨u.1, hr⟩ else D u.1) (f₂ u)) =
      ∏ u : {x : X // x ∈ xs}, stdDecompMat m (D u.1) (f₂ u) :=
    Finset.prod_congr rfl fun u _ => by
      have hnr : u.1 ∉ rest := fun hr => (hmem_iff u.1).mp hr u.2
      simp [hnr]
  rw [harg, hprod2, ← mul_assoc, hprod]

/-- Evaluates a `firstMatch` slot list on a compressed database `D`. -/
def firstMatchVal [DecidableEq X] (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ)
    (D : DB X m) : ℂ :=
  match slots with
  | [] => dflt
  | (x, S, α) :: rest =>
    match D x with
    | some v => if v ∈ S then α else firstMatchVal rest dflt D
    | none => firstMatchVal rest dflt D

/-- `firstMatchVal` does not depend on coordinates outside `slots.map Prod.fst`. -/
theorem firstMatchVal_update_of_not_mem [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ) (D : DB X m)
    {y : X} (hy : y ∉ slots.map Prod.fst) (d : Option (BitVec m)) :
    firstMatchVal slots dflt (Function.update D y d) = firstMatchVal slots dflt D := by
  induction slots with
  | nil => rfl
  | cons t rest ih =>
    have hne : t.1 ≠ y := fun e => hy (e ▸ List.mem_cons_self ..)
    have hrest : y ∉ rest.map Prod.fst := fun h => hy (List.mem_cons_of_mem _ h)
    dsimp only [firstMatchVal]
    rw [Function.update_of_ne hne, ih hrest]

private theorem firstMatchVal_dbMerge_eq [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ)
    {x : X} (hx : x ∉ slots.map Prod.fst) (Dr : DBRest X m x) (d₁ d₂ : Option (BitVec m)) :
    firstMatchVal slots dflt (dbMerge x Dr d₁) = firstMatchVal slots dflt (dbMerge x Dr d₂) := by
  rw [← update_dbMerge_eq x Dr d₂ d₁, firstMatchVal_update_of_not_mem slots dflt _ hx d₁]

/-- Diagonal operator multiplying each `D` amplitude by `firstMatchVal slots dflt D`. -/
def firstMatchDiagOp [DecidableEq X] (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ) :
    QState (DB X m) →ₗ[ℂ] QState (DB X m) where
  toFun ψ := WithLp.toLp 2 fun D => firstMatchVal slots dflt D * ψ D
  map_add' _ _ := by ext _; simp [mul_add]
  map_smul' _ _ := by ext _; simp [mul_left_comm]

/-- `firstMatchDiagOp` commutes with `decompCoord m y` when `y ∉ slots.map Prod.fst`. -/
theorem decompCoord_comm_firstMatchDiagOp [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ)
    {y : X} (hy : y ∉ slots.map Prod.fst) (ψ : QState (DB X m)) :
    decompCoord m y (firstMatchDiagOp slots dflt ψ) =
      firstMatchDiagOp slots dflt (decompCoord m y ψ) := by
  ext D
  change ∑ d', stdDecompMat m (D y) d' *
      (firstMatchVal slots dflt (Function.update D y d') * ψ (Function.update D y d')) =
    firstMatchVal slots dflt D * ∑ d', stdDecompMat m (D y) d' * ψ (Function.update D y d')
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [firstMatchVal_update_of_not_mem slots dflt D hy d']; ring

/-- `firstMatchDiagOp` commutes with `decompList m ys` when `ys` is disjoint from
`slots.map Prod.fst`. -/
theorem decompList_comm_firstMatchDiagOp [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ) {ys : List X}
    (hdisj : ∀ y ∈ ys, y ∉ slots.map Prod.fst) (ψ : QState (DB X m)) :
    decompList m ys (firstMatchDiagOp slots dflt ψ) =
      firstMatchDiagOp slots dflt (decompList m ys ψ) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change decompCoord m y (decompList m ys (firstMatchDiagOp slots dflt ψ)) =
      firstMatchDiagOp slots dflt (decompCoord m y (decompList m ys ψ))
    rw [ih (fun z hz => hdisj z (List.mem_cons_of_mem _ hz)),
      decompCoord_comm_firstMatchDiagOp slots dflt (hdisj y (List.mem_cons_self ..))]

/-- Uniform norm bound on `firstMatchVal`. -/
theorem norm_firstMatchVal_le [DecidableEq X] (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ)
    (hdflt : ‖dflt‖ ≤ 1) (hα : ∀ t ∈ slots, ‖t.2.2‖ ≤ 1) (D : DB X m) :
    ‖firstMatchVal slots dflt D‖ ≤ 1 := by
  induction slots with
  | nil => exact hdflt
  | cons t rest ih =>
    dsimp only [firstMatchVal]
    cases D t.1 with
    | none => exact ih (fun s hs => hα s (List.mem_cons_of_mem _ hs))
    | some v =>
      by_cases hv : v ∈ t.2.1
      · simp only [hv, ↓reduceIte]; exact hα t (List.mem_cons_self ..)
      · simp only [hv, ↓reduceIte]; exact ih (fun s hs => hα s (List.mem_cons_of_mem _ hs))

/-- Norm bound on `firstMatchDiagOp`. -/
theorem norm_firstMatchDiagOp_le [Fintype X] [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ)
    (hdflt : ‖dflt‖ ≤ 1) (hα : ∀ t ∈ slots, ‖t.2.2‖ ≤ 1) (ψ : QState (DB X m)) :
    ‖firstMatchDiagOp slots dflt ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖firstMatchDiagOp slots dflt ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq]
    refine Finset.sum_le_sum fun D _ => ?_
    change ‖firstMatchVal slots dflt D * ψ D‖ ^ 2 ≤ ‖ψ D‖ ^ 2
    rw [norm_mul, mul_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_firstMatchVal_le slots dflt hdflt hα D) 2
    rw [one_pow] at h1
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  nlinarith [norm_nonneg (firstMatchDiagOp slots dflt ψ), norm_nonneg ψ]

/-- Single-slot subset projector on `Option (BitVec m)`. -/
private noncomputable def setOptProj (S : Finset (BitVec m)) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) where
  toFun φ := WithLp.toLp 2 fun d => match d with
    | none => 0
    | some v => if v ∈ S then φ (some v) else 0
  map_add' _ _ := by ext d; cases d <;> simp [ite_add_zero]
  map_smul' _ _ := by ext d; cases d <;> simp [mul_ite]

private theorem setOptProj_isProj (S : Finset (BitVec m)) : IsProj (setOptProj S) := by
  refine ⟨LinearMap.ext fun φ => by ext d; cases d with
      | none => rfl
      | some v => by_cases hv : v ∈ S <;> simp [setOptProj, hv],
    fun φ χ => by
      simp only [QState.inner_eq_sum, Fintype.sum_option, setOptProj, LinearMap.coe_mk,
        AddHom.coe_mk, map_zero, zero_mul, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ S <;> simp [hv]⟩

/-- Single-slot subset projector lifted to coordinate `x` of `DB X m`. -/
private noncomputable def setCoordProj [DecidableEq X] (x : X) (S : Finset (BitVec m)) :
    QState (DB X m) →ₗ[ℂ] QState (DB X m) where
  toFun φ := WithLp.toLp 2 fun D => match D x with
    | none => 0
    | some v => if v ∈ S then φ D else 0
  map_add' φ₁ φ₂ := by
    ext D; change (match D x with | none => 0 | some v => if v ∈ S then φ₁ D + φ₂ D else 0) =
      (match D x with | none => 0 | some v => if v ∈ S then φ₁ D else 0) +
      (match D x with | none => 0 | some v => if v ∈ S then φ₂ D else 0)
    cases D x with | none => simp | some v => by_cases hv : v ∈ S <;> simp [hv]
  map_smul' c φ := by
    ext D; change (match D x with | none => 0 | some v => if v ∈ S then c * φ D else 0) =
      c * (match D x with | none => 0 | some v => if v ∈ S then φ D else 0)
    cases D x with | none => simp | some v => by_cases hv : v ∈ S <;> simp [hv]

/-- `setCoordProj` commutes with `decompCoord m y` for `y ≠ x`. -/
private theorem decompCoord_comm_setCoordProj [DecidableEq X] {x y : X} (hne : y ≠ x)
    (S : Finset (BitVec m)) (ψ : QState (DB X m)) :
    decompCoord m y (setCoordProj x S ψ) = setCoordProj x S (decompCoord m y ψ) := by
  ext D
  change ∑ d', stdDecompMat m (D y) d' *
      (match Function.update D y d' x with | none => 0 | some v => if v ∈ S then ψ (Function.update D y d') else 0) =
    match D x with
    | none => 0
    | some v => if v ∈ S then ∑ d', stdDecompMat m (D y) d' * ψ (Function.update D y d') else 0
  simp_rw [Function.update_of_ne hne.symm]
  cases D x with
  | none => simp
  | some v => by_cases hv : v ∈ S <;> simp [hv]

/-- `setCoordProj` commutes with `decompList m ys` when `x ∉ ys`. -/
private theorem decompList_comm_setCoordProj [DecidableEq X] {x : X} (S : Finset (BitVec m))
    {ys : List X} (hx : x ∉ ys) (ψ : QState (DB X m)) :
    decompList m ys (setCoordProj x S ψ) = setCoordProj x S (decompList m ys ψ) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hne : y ≠ x := fun e => hx (e ▸ List.mem_cons_self ..)
    have hys : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change decompCoord m y (decompList m ys (setCoordProj x S ψ)) =
      setCoordProj x S (decompCoord m y (decompList m ys ψ))
    rw [ih hys, decompCoord_comm_setCoordProj hne]

/-! ### Coordinate-slice helpers for the inductive step -/

private noncomputable def sliceSum [DecidableEq X] (x : X)
    (α : Option (BitVec m) → ℂ) (g : QState (DB X m)) : QState (DB X m) :=
  WithLp.toLp 2 fun D => ∑ d : Option (BitVec m), α d * g (Function.update D x d)

private theorem decompList_slice_congr [DecidableEq X] {x : X} {ys : List X} (hys : x ∉ ys)
    (h₁ h₂ : QState (DB X m)) (d₁ d₂ : Option (BitVec m))
    (hh : ∀ Dr : DBRest X m x, h₁ (dbMerge x Dr d₁) = h₂ (dbMerge x Dr d₂))
    (Dr : DBRest X m x) :
    decompList m ys h₁ (dbMerge x Dr d₁) = decompList m ys h₂ (dbMerge x Dr d₂) := by
  induction ys generalizing Dr with
  | nil => exact hh Dr
  | cons y ys ih =>
    have hne : y ≠ x := fun e => hys (e ▸ List.mem_cons_self ..)
    have hys' : x ∉ ys := fun hm => hys (List.mem_cons_of_mem _ hm)
    change ∑ d', stdDecompMat m (dbMerge x Dr d₁ y) d' *
        decompList m ys h₁ (Function.update (dbMerge x Dr d₁) y d') =
      ∑ d', stdDecompMat m (dbMerge x Dr d₂ y) d' *
        decompList m ys h₂ (Function.update (dbMerge x Dr d₂) y d')
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [dbMerge_ne hne, dbMerge_ne hne, update_dbMerge_ne hne, update_dbMerge_ne hne,
      ih hys' (Function.update Dr ⟨y, hne⟩ d')]

private theorem decompList_sliceSum [DecidableEq X] {x : X} {ys : List X} (hys : x ∉ ys)
    (α : Option (BitVec m) → ℂ) (h : QState (DB X m)) (Dr : DBRest X m x) :
    ∑ d : Option (BitVec m), α d * decompList m ys h (dbMerge x Dr d) =
      decompList m ys (sliceSum x α h) (dbMerge x Dr none) := by
  induction ys generalizing Dr with
  | nil =>
    simp only [decompList, LinearMap.id_apply, sliceSum]
    exact Finset.sum_congr rfl fun d _ => by rw [update_dbMerge]
  | cons y ys ih =>
    have hne : y ≠ x := fun e => hys (e ▸ List.mem_cons_self ..)
    have hys' : x ∉ ys := fun hm => hys (List.mem_cons_of_mem _ hm)
    change ∑ d, α d * ∑ d', stdDecompMat m (dbMerge x Dr d y) d' *
        decompList m ys h (Function.update (dbMerge x Dr d) y d') =
      ∑ d', stdDecompMat m (dbMerge x Dr none y) d' *
        decompList m ys (sliceSum x α h) (Function.update (dbMerge x Dr none) y d')
    simp_rw [dbMerge_ne hne, update_dbMerge_ne hne, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [← ih hys' (Function.update Dr ⟨y, hne⟩ d'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem firstMatch_Y_slice_eq [DecidableEq X]
    (rest : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ) {x : X} (hx : x ∉ rest.map Prod.fst)
    (h₁ h₂ : QState (DB X m)) (d₁ d₂ : Option (BitVec m))
    (hh : ∀ Dr : DBRest X m x, h₁ (dbMerge x Dr d₁) = h₂ (dbMerge x Dr d₂))
    (Dr : DBRest X m x) :
    let D' := decompList m (rest.map Prod.fst)
    let W' := firstMatchDiagOp rest dflt
    let Yop := D'.comp (W'.comp D') - W'
    Yop h₁ (dbMerge x Dr d₁) = Yop h₂ (dbMerge x Dr d₂) := by
  intro D' W' Yop
  have hW : ∀ (g₁ g₂ : QState (DB X m)),
      (∀ Dr', g₁ (dbMerge x Dr' d₁) = g₂ (dbMerge x Dr' d₂)) →
      ∀ Dr', W' g₁ (dbMerge x Dr' d₁) = W' g₂ (dbMerge x Dr' d₂) := fun g₁ g₂ hg Dr' => by
    change firstMatchVal rest dflt (dbMerge x Dr' d₁) * g₁ (dbMerge x Dr' d₁) =
      firstMatchVal rest dflt (dbMerge x Dr' d₂) * g₂ (dbMerge x Dr' d₂)
    rw [firstMatchVal_dbMerge_eq rest dflt hx Dr' d₁ d₂, hg Dr']
  change D' (W' (D' h₁)) (dbMerge x Dr d₁) - W' h₁ (dbMerge x Dr d₁) =
    D' (W' (D' h₂)) (dbMerge x Dr d₂) - W' h₂ (dbMerge x Dr d₂)
  rw [decompList_slice_congr hx _ _ d₁ d₂ (hW _ _ (decompList_slice_congr hx h₁ h₂ d₁ d₂ hh)) Dr,
    hW h₁ h₂ hh Dr]

private theorem firstMatch_Y_sliceSum [DecidableEq X]
    (rest : List (X × Finset (BitVec m) × ℂ)) (dflt : ℂ) {x : X} (hx : x ∉ rest.map Prod.fst)
    (α : Option (BitVec m) → ℂ) (h : QState (DB X m)) (Dr : DBRest X m x) :
    let D' := decompList m (rest.map Prod.fst)
    let W' := firstMatchDiagOp rest dflt
    let Yop := D'.comp (W'.comp D') - W'
    ∑ d : Option (BitVec m), α d * Yop h (dbMerge x Dr d) =
      Yop (sliceSum x α h) (dbMerge x Dr none) := by
  intro D' W' Yop
  have hW_ss : ∀ g : QState (DB X m), sliceSum x α (W' g) = W' (sliceSum x α g) := fun g => by
    ext D; obtain ⟨⟨Dr', d0⟩, rfl⟩ := (dbSplitEquiv m x).symm.surjective D
    change ∑ d, α d * (firstMatchVal rest dflt (Function.update (dbMerge x Dr' d0) x d) *
        g (Function.update (dbMerge x Dr' d0) x d)) =
      firstMatchVal rest dflt (dbMerge x Dr' d0) *
        ∑ d, α d * g (Function.update (dbMerge x Dr' d0) x d)
    simp_rw [update_dbMerge]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [firstMatchVal_dbMerge_eq rest dflt hx Dr' d d0]; ring
  have hD_ss : ∀ g : QState (DB X m), sliceSum x α (D' g) = D' (sliceSum x α g) := fun g => by
    ext D; obtain ⟨⟨Dr', d0⟩, rfl⟩ := (dbSplitEquiv m x).symm.surjective D
    change ∑ d, α d * D' g (Function.update (dbMerge x Dr' d0) x d) =
      D' (sliceSum x α g) (dbMerge x Dr' d0)
    simp_rw [update_dbMerge]
    rw [decompList_sliceSum hx α g Dr']
    exact decompList_slice_congr hx _ _ none d0 (fun Dr'' => by
      change ∑ d, α d * g (Function.update (dbMerge x Dr'' none) x d) =
        ∑ d, α d * g (Function.update (dbMerge x Dr'' d0) x d)
      simp_rw [update_dbMerge]) Dr'
  change ∑ d, α d * (D' (W' (D' h)) (dbMerge x Dr d) - W' h (dbMerge x Dr d)) =
    D' (W' (D' (sliceSum x α h))) (dbMerge x Dr none) - W' (sliceSum x α h) (dbMerge x Dr none)
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [decompList_sliceSum hx α (W' (D' h)) Dr, hW_ss, hD_ss]
  · change ∑ d, α d * (firstMatchVal rest dflt (dbMerge x Dr d) * h (dbMerge x Dr d)) =
      firstMatchVal rest dflt (dbMerge x Dr none) *
        ∑ d, α d * h (Function.update (dbMerge x Dr none) x d)
    simp_rw [update_dbMerge]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [firstMatchVal_dbMerge_eq rest dflt hx Dr d none]; ring

/-! ### Local 2D invariant subspace of `stdDecompLocal` -/

private noncomputable def ketUSet (S : Finset (BitVec m)) : QState (Option (BitVec m)) :=
  WithLp.toLp 2 fun
    | none => 0
    | some v => if v ∈ S then ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) else 0

private theorem stdDecompLocal_subset_decomp (S : Finset (BitVec m))
    (hne : S.Nonempty) (hlt : S.card < 2 ^ m) :
    let N : ℝ := (2 ^ m : ℝ)
    let k : ℝ := (S.card : ℝ)
    let c : ℝ := 1 - k / N
    let s : ℝ := Real.sqrt (1 - c ^ 2)
    let ketU := ketUSet S
    let ketV := stdDecompLocal m ketU
    let ketW := ((1 / s : ℝ) : ℂ) • (ketV - (c : ℂ) • ketU)
    let ketW' := (s : ℂ) • ketU - (c : ℂ) • ketW
    0 < c ∧ c < 1 ∧ 0 < s ∧ s < 1 ∧ c ^ 2 + s ^ 2 = 1 ∧
    s ≤ Real.sqrt (2 * (k / N)) ∧
    ‖ketU‖ = 1 ∧ ‖ketV‖ = 1 ∧ ‖ketW'‖ = 1 ∧ ⟪ketV, ketW'⟫_ℂ = 0 ∧
    (∀ f : QState (Option (BitVec m)),
      ketU = (c : ℂ) • ketV + (s : ℂ) • ketW' ∧
      let P := setOptProj S
      let K := (stdDecompLocal m).comp (P.comp (stdDecompLocal m))
      K f - P f = ⟪ketV, f⟫_ℂ • ketV - ⟪ketU, f⟫_ℂ • ketU ∧
      (∀ (a b : ℂ), let frem := f - a • ketV - b • ketW'
        a = ⟪ketV, f⟫_ℂ → b = ⟪ketW', f⟫_ℂ →
        f - K f = b • ketW' + (frem - P frem) ∧
        ⟪ketV, frem - P frem⟫_ℂ = 0 ∧ ⟪ketW', frem - P frem⟫_ℂ = 0)) := by
  intro N k c s ketU ketV ketW ketW'
  have hN_pos : 0 < N := by positivity
  have hk_pos : 0 < k := Nat.cast_pos.mpr hne.card_pos
  have hk_lt : k < N := by simpa [k, N] using (Nat.cast_lt (α := ℝ).mpr hlt)
  have hc_pos : 0 < c := by dsimp only [c]; linarith [(div_lt_one hN_pos).mpr hk_lt]
  have hc_lt : c < 1 := by dsimp only [c]; linarith [div_pos hk_pos hN_pos]
  have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mc2
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1mc2.le
  have hcs : c ^ 2 + s ^ 2 = 1 := by linarith
  have hs_lt : s < 1 := by nlinarith
  have hs_le : s ≤ Real.sqrt (2 * (k / N)) :=
    Real.sqrt_le_sqrt (by dsimp only [c]; nlinarith [sq_nonneg (k / N)])
  have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsumU : ∑ v : BitVec m, ketU (some v) = ((Real.sqrt k : ℝ) : ℂ) := by
    change ∑ v : BitVec m, (if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [show (S.card : ℂ) = (k : ℂ) from rfl]
    exact_mod_cast (by field_simp [hsk_ne]; exact hsqk.symm : k * (1 / Real.sqrt k) = Real.sqrt k)
  have hketU_norm : ‖ketU‖ = 1 := by
    have hsq : ‖ketU‖ ^ 2 = 1 := by
      rw [QState.norm_sq_eq, Fintype.sum_option]
      simp only [ketU, ketUSet, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      have ht : ∀ v : BitVec m, ‖if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0‖ ^ 2 =
          if v ∈ S then 1 / k else 0 := fun v => by
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceIte, Complex.norm_real]
          rw [Real.norm_of_nonneg (show 0 ≤ 1 / Real.sqrt k by positivity), div_pow, one_pow, hsqk]
        · simp [hv]
      rw [Finset.sum_congr rfl fun v _ => ht v, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      change k * (1 / k) = 1; field_simp [hk_pos.ne']
    nlinarith [norm_nonneg ketU]
  have hketV_norm : ‖ketV‖ = 1 := by
    dsimp only [ketV]; rw [(stdDecompLocal_isUnitary m).norm_eq, hketU_norm]
  have hketV_some : ∀ v : BitVec m, ketV (some v) =
      (if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) - ((Real.sqrt k / N : ℝ) : ℂ) := fun v => by
    dsimp only [ketV]; rw [stdDecompLocal_apply_some, hsumU]
    change (if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) -
        ((1 / N : ℝ) : ℂ) * ((Real.sqrt k : ℝ) : ℂ) + _ * 0 = _
    rw [mul_zero, add_zero, ← Complex.ofReal_mul]; congr 2; ring
  have hUV : ⟪ketU, ketV⟫_ℂ = (c : ℂ) := by
    rw [QState.inner_eq_sum, Fintype.sum_option]
    change starRingEnd ℂ 0 * _ + ∑ v, starRingEnd ℂ (if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
      ketV (some v) = (c : ℂ)
    rw [map_zero, zero_mul, zero_add]
    have ht : ∀ v : BitVec m,
        starRingEnd ℂ (if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) * ketV (some v) =
        if v ∈ S then ((c / k : ℝ) : ℂ) else 0 := fun v => by
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, Complex.conj_ofReal, hketV_some v,
          ← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 1; dsimp only [c]; field_simp [hsk_ne, hN_pos.ne']; nlinarith [hsqk]
      · simp [hv]
    simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [show (S.card : ℂ) = (k : ℂ) from rfl]
    exact_mod_cast (by field_simp [hk_pos.ne'] : k * (c / k) = c)
  have hVU : ⟪ketV, ketU⟫_ℂ = (c : ℂ) := by rw [← inner_conj_symm, hUV, Complex.conj_ofReal]
  have hketW_some_S : ∀ v ∈ S, ketW (some v) = 0 := fun v hv => by
    change ((1 / s : ℝ) : ℂ) * (ketV (some v) - (c : ℂ) * ketU (some v)) = 0
    rw [hketV_some v]
    have hU_v : ketU (some v) = ((1 / Real.sqrt k : ℝ) : ℂ) := by
      simp only [ketU, ketUSet, hv, ↓reduceIte]; rfl
    rw [hU_v, ite_eq_left hv]
    have hz : (1 / Real.sqrt k - Real.sqrt k / N) - c * (1 / Real.sqrt k) = 0 := by
      dsimp only [c]; field_simp [hsk_ne, hN_pos.ne']; nlinarith [hsqk]
    rw [show (((1 / Real.sqrt k : ℝ) : ℂ) - ((Real.sqrt k / N : ℝ) : ℂ)) -
        (c : ℂ) * ((1 / Real.sqrt k : ℝ) : ℂ) = 0 by exact_mod_cast hz, mul_zero]
  have hUW : ⟪ketU, ketW⟫_ℂ = 0 := by
    rw [QState.inner_eq_sum, Fintype.sum_option]
    change starRingEnd ℂ 0 * _ + ∑ v, starRingEnd ℂ (if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
      ketW (some v) = 0
    rw [map_zero, zero_mul, zero_add]
    exact Finset.sum_eq_zero fun v _ => by by_cases hv : v ∈ S <;> simp [hv, hketW_some_S]
  have hWU : ⟪ketW, ketU⟫_ℂ = 0 := by rw [← inner_conj_symm, hUW, map_zero]
  have hketW_norm : ‖ketW‖ = 1 := by
    have hsq : ‖ketW‖ ^ 2 = 1 := by
      have hv_sub : ‖ketV - (c : ℂ) • ketU‖ ^ 2 = s ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), hketV_norm, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, hketU_norm, inner_smul_right, hVU]
        rw [show RCLike.re ((c : ℂ) * (c : ℂ)) = c ^ 2 by
          change ((c : ℂ) * (c : ℂ)).re = c ^ 2
          rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring]
        linarith
      change ‖((1 / s : ℝ) : ℂ) • (ketV - (c : ℂ) • ketU)‖ ^ 2 = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hv_sub]
      field_simp [hs_pos.ne']
    nlinarith [norm_nonneg ketW]
  have hketV_eq : ketV = (c : ℂ) • ketU + (s : ℂ) • ketW := by
    dsimp only [ketW]; rw [smul_smul, show (s : ℂ) * ((1 / s : ℝ) : ℂ) = 1 by
      exact_mod_cast (by field_simp [hs_pos.ne'] : s * (1 / s) = 1), one_smul]; abel
  have hketU_eq : ketU = (c : ℂ) • ketV + (s : ℂ) • ketW' := by
    dsimp only [ketW']; rw [hketV_eq]
    ext d; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcs_c : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    linear_combination (ketU d) * hcs_c.symm
  have hketW'_norm : ‖ketW'‖ = 1 := by
    have hsq : ‖ketW'‖ ^ 2 = 1 := by
      dsimp only [ketW']
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le, Real.norm_of_nonneg hc_pos.le, hketU_norm, hketW_norm,
        inner_smul_left, inner_smul_right, hUW]
      rw [mul_zero, mul_zero, map_zero]; ring_nf; linarith [hcs]
    nlinarith [norm_nonneg ketW']
  have hVW' : ⟪ketV, ketW'⟫_ℂ = 0 := by
    rw [hketV_eq]; dsimp only [ketW']
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hketU_norm, hketW_norm, hUW, hWU, Complex.conj_ofReal]
    push_cast; ring
  have hstd_W : stdDecompLocal m ketW = ketW' := by
    dsimp only [ketW, ketW']
    rw [map_smul, map_sub, map_smul, show stdDecompLocal m ketV = ketU from stdDecompLocal_apply_self m ketU]
    rw [show stdDecompLocal m ketU = ketV from rfl, hketV_eq]
    ext d; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hcs_c : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    rw [show ((1 / s : ℝ) : ℂ) = (s : ℂ)⁻¹ by push_cast; simp]
    field_simp [hsne]
    linear_combination (ketU d) * hcs_c.symm
  have hPU : setOptProj S ketU = ketU := by
    ext d; cases d with
    | none => rfl
    | some v => by_cases hv : v ∈ S <;> simp [setOptProj, ketU, ketUSet, hv]
  have hPW : setOptProj S ketW = 0 := by
    ext d; cases d with
    | none => rfl
    | some v =>
      by_cases hv : v ∈ S
      · simp [setOptProj, hv, hketW_some_S v hv]
      · simp [setOptProj, hv]
  have hstd_fixP : ∀ g : QState (Option (BitVec m)),
      setOptProj S g = g → ⟪ketU, g⟫_ℂ = 0 → stdDecompLocal m g = g := fun g hg h0 => by
    have hgnone : g none = 0 := by rw [← hg]; rfl
    have hgsome : ∀ v, v ∉ S → g (some v) = 0 := fun v hv => by
      rw [← hg]; simp [setOptProj, hv]
    have hsum0 : ∑ v : BitVec m, g (some v) = 0 := by
      have h1 : ⟪ketU, g⟫_ℂ = ((1 / Real.sqrt k : ℝ) : ℂ) * ∑ v : BitVec m, g (some v) := by
        rw [QState.inner_eq_sum, Fintype.sum_option, Finset.mul_sum]
        change starRingEnd ℂ 0 * _ + ∑ v, starRingEnd ℂ (if v ∈ S then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
          g (some v) = _
        rw [map_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ S <;> simp [hv, hgsome]
      rw [h1] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (one_div_pos.mpr (Real.sqrt_pos.mpr hk_pos)).ne')
    ext d; cases d with
    | none => rw [stdDecompLocal_apply_none, hsum0, mul_zero, hgnone]
    | some v => rw [stdDecompLocal_apply_some, hsum0, hgnone]; simp
  have hP_proj := setOptProj_isProj S
  have hstd_presQ : ∀ g : QState (Option (BitVec m)),
      setOptProj S g = 0 → ⟪ketW, g⟫_ℂ = 0 → setOptProj S (stdDecompLocal m g) = 0 := fun g hg h0 => by
    have hUg : ⟪ketU, g⟫_ℂ = 0 := by
      rw [← hPU, hP_proj.selfAdjoint, hg, inner_zero_right]
    have hDg_U : ⟪ketU, stdDecompLocal m g⟫_ℂ = 0 := by
      rw [← stdDecompLocal_selfAdjoint m, show stdDecompLocal m ketU = ketV from rfl,
        hketV_eq, inner_add_left, inner_smul_left, inner_smul_left, hUg, h0]; simp
    have hDg_P : setOptProj S (stdDecompLocal m g) = stdDecompLocal m (setOptProj S (stdDecompLocal m g)) :=
      (hstd_fixP _ (hP_proj.idem _) (by rw [← hP_proj.selfAdjoint, hPU, hDg_U])).symm
    have hiz : ⟪setOptProj S (stdDecompLocal m g), setOptProj S (stdDecompLocal m g)⟫_ℂ = 0 := by
      calc ⟪setOptProj S (stdDecompLocal m g), setOptProj S (stdDecompLocal m g)⟫_ℂ
          = ⟪stdDecompLocal m g, setOptProj S (setOptProj S (stdDecompLocal m g))⟫_ℂ :=
              hP_proj.selfAdjoint _ _
        _ = ⟪stdDecompLocal m g, setOptProj S (stdDecompLocal m g)⟫_ℂ := by rw [hP_proj.idem]
        _ = ⟪stdDecompLocal m g, stdDecompLocal m (setOptProj S (stdDecompLocal m g))⟫_ℂ := by
              rw [← hDg_P]
        _ = ⟪stdDecompLocal m (stdDecompLocal m g), setOptProj S (stdDecompLocal m g)⟫_ℂ :=
              (stdDecompLocal_selfAdjoint m _ _).symm
        _ = ⟪g, setOptProj S (stdDecompLocal m g)⟫_ℂ := by rw [stdDecompLocal_apply_self]
        _ = ⟪setOptProj S g, stdDecompLocal m g⟫_ℂ := (hP_proj.selfAdjoint _ _).symm
        _ = 0 := by rw [hg, inner_zero_left]
    exact inner_self_eq_zero.mp hiz
  refine ⟨hc_pos, hc_lt, hs_pos, hs_lt, hcs, hs_le, hketU_norm, hketV_norm, hketW'_norm, hVW',
    fun f => ?_⟩
  let P := setOptProj S
  let K := (stdDecompLocal m).comp (P.comp (stdDecompLocal m))
  let αU : ℂ := ⟪ketU, f⟫_ℂ
  let βW : ℂ := ⟪ketW, f⟫_ℂ
  let rP : QState (Option (BitVec m)) := P f - αU • ketU
  let rQ : QState (Option (BitVec m)) := (f - P f) - βW • ketW
  have hrP_P : P rP = rP := by dsimp only [rP]; rw [map_sub, hP_proj.idem, map_smul, hPU]
  have hrP_U : ⟪ketU, rP⟫_ℂ = 0 := by
    dsimp only [rP]; rw [inner_sub_right, ← hP_proj.selfAdjoint, hPU,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hketU_norm]; simp [αU]
  have hrQ_P : P rQ = 0 := by
    dsimp only [rQ]; rw [map_sub, map_sub, hP_proj.idem, sub_self, map_smul, hPW, smul_zero, sub_self]
  have hrQ_W : ⟪ketW, rQ⟫_ℂ = 0 := by
    dsimp only [rQ]
    rw [inner_sub_right, inner_sub_right,
      show ⟪ketW, P f⟫_ℂ = 0 by rw [← hP_proj.selfAdjoint, hPW, inner_zero_left],
      sub_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, hketW_norm]; simp [βW]
  have hrQ_U : ⟪ketU, rQ⟫_ℂ = 0 := by rw [← hPU, hP_proj.selfAdjoint, hrQ_P, inner_zero_right]
  have hK_rP : K rP = rP := by
    change stdDecompLocal m (P (stdDecompLocal m rP)) = rP
    rw [hstd_fixP rP hrP_P hrP_U, hrP_P, hstd_fixP rP hrP_P hrP_U]
  have hK_rQ : K rQ = 0 := by
    change stdDecompLocal m (P (stdDecompLocal m rQ)) = 0
    rw [hstd_presQ rQ hrQ_P hrQ_W, map_zero]
  have hK_U : K ketU = (c : ℂ) • ketV := by
    change stdDecompLocal m (P (stdDecompLocal m ketU)) = _
    conv_lhs => rw [show stdDecompLocal m ketU = ketV from rfl, hketV_eq]
    rw [map_add, map_smul, map_smul, hPU, hPW, smul_zero, add_zero, map_smul]
  have hK_W : K ketW = (s : ℂ) • ketV := by
    change stdDecompLocal m (P (stdDecompLocal m ketW)) = _
    rw [hstd_W]; dsimp only [ketW']
    rw [map_sub, map_smul, map_smul, hPU, hPW, smul_zero, sub_zero, map_smul]
  have hf_split : f = αU • ketU + βW • ketW + rP + rQ := by dsimp only [rP, rQ]; abel
  have hVf : ⟪ketV, f⟫_ℂ = αU * (c : ℂ) + βW * (s : ℂ) := by
    conv_lhs => rw [hf_split]
    have hVrP : ⟪ketV, rP⟫_ℂ = 0 := by
      rw [hketV_eq, inner_add_left, inner_smul_left, inner_smul_left, hrP_U,
        show ⟪ketW, rP⟫_ℂ = 0 by rw [← hrP_P, ← hP_proj.selfAdjoint, hPW, inner_zero_left]]; simp
    have hVrQ : ⟪ketV, rQ⟫_ℂ = 0 := by
      rw [hketV_eq, inner_add_left, inner_smul_left, inner_smul_left, hrQ_U, hrQ_W]; simp
    have hVU' : ⟪ketV, ketU⟫_ℂ = (c : ℂ) := hVU
    have hVW'0 : ⟪ketV, ketW⟫_ℂ = (s : ℂ) := by
      rw [hketV_eq, inner_add_left, inner_smul_left, inner_smul_left, hUW,
        inner_self_eq_norm_sq_to_K, hketW_norm]; simp [Complex.conj_ofReal]
    rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      hVU', hVW'0, hVrP, hVrQ]; ring
  have hK_f : K f = ⟪ketV, f⟫_ℂ • ketV + rP := by
    conv_lhs => rw [hf_split]
    rw [map_add, map_add, map_add, map_smul, map_smul, hK_U, hK_W, hK_rP, hK_rQ,
      add_zero, hVf, add_smul, mul_smul, mul_smul]
  refine ⟨hketU_eq, by rw [hK_f, show P f = αU • ketU + rP by dsimp only [rP]; abel]; abel, ?_⟩
  intro a b frem ha hb
  have hspan_eq : a • ketV + b • ketW' = αU • ketU + βW • ketW := by
    have ha' : a = (c : ℂ) * αU + (s : ℂ) * βW := by
      rw [ha, hketV_eq, inner_add_left, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal]
    have hb' : b = (s : ℂ) * αU - (c : ℂ) * βW := by
      rw [hb]; dsimp only [ketW']
      rw [inner_sub_left, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal]
    rw [ha', hb', hketV_eq]; dsimp only [ketW']
    ext d; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcs_c : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    linear_combination (αU * ketU d + βW * ketW d) * hcs_c
  have hrem_eq : frem = rP + rQ := by dsimp only [frem]; rw [sub_sub, hspan_eq, hf_split]; abel_nf
  have hrem_sub : frem - P frem = rQ := by
    rw [hrem_eq, map_add, hrP_P, hrQ_P, add_zero]; abel
  refine ⟨by rw [hrem_sub, hK_f, ← ha]; conv_lhs => rw [hf_split, ← hspan_eq]; abel_nf, ?_, ?_⟩
  · rw [hrem_sub, hketV_eq, inner_add_left, inner_smul_left, inner_smul_left, hrQ_U, hrQ_W]; simp
  · rw [hrem_sub]; dsimp only [ketW']
    rw [inner_sub_left, inner_smul_left, inner_smul_left, hrQ_U, hrQ_W]; simp

/-- Pure algebraic step closing the `C = 4` induction in `norm_decompList_firstMatch_sub_le`. -/
private theorem firstMatch_alg_step {s sMax c Δ rLen a b u1 u2 ov ow y1 : ℝ}
    (hs_pos : 0 < s) (hc_pos : 0 < c) (hc_lt : c < 1) (hs_le : s ≤ sMax)
    (hsMax_nn : 0 ≤ sMax) (hrLen_nn : 0 ≤ rLen) (_hΔ_nn : 0 ≤ Δ)
    (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b) (_hu2_nn : 0 ≤ u2) (hy1_nn : 0 ≤ y1)
    (hsmall : sMax * Real.sqrt rLen ≤ 1 / 2)
    (hΔ_eq : Δ = 4 * sMax * Real.sqrt rLen)
    (hΔ_sq : Δ ^ 2 = 16 * sMax ^ 2 * rLen)
    (hrot_le : u1 ^ 2 + u2 ^ 2 ≤ 4 * (a ^ 2 + b ^ 2))
    (hu2_le : u2 ≤ 2 * c * a + 2 * s * b)
    (hY1 : y1 ≤ Δ * b)
    (hov_sq : ov ^ 2 = s ^ 2 * u1 ^ 2)
    (how_sq : ow ^ 2 ≤ s ^ 2 * u2 ^ 2 + y1 ^ 2 + 2 * s * u2 * y1) :
    ov ^ 2 + ow ^ 2 ≤ 16 * sMax ^ 2 * (rLen + 1) * (a ^ 2 + b ^ 2) := by
  have hsum1 : s ^ 2 * (u1 ^ 2 + u2 ^ 2) ≤ 4 * s ^ 2 * (a ^ 2 + b ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hrot_le (sq_nonneg s)
    linarith
  have hcross : 2 * s * u2 * y1 ≤ 4 * s * Δ * c * a * b + 4 * s ^ 2 * Δ * b ^ 2 := by
    have h1 : u2 * y1 ≤ (2 * c * a + 2 * s * b) * (Δ * b) :=
      mul_le_mul hu2_le hY1 hy1_nn (by positivity)
    have h2 : 2 * s * (u2 * y1) ≤ 2 * s * ((2 * c * a + 2 * s * b) * (Δ * b)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hY1_sq : y1 ^ 2 ≤ Δ ^ 2 * b ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ hy1_nn hY1 2
  have hs_sq_le : s ^ 2 ≤ sMax ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
  have hsc : s * c ≤ sMax :=
    (mul_le_of_le_one_right hs_pos.le hc_lt.le).trans hs_le
  have ht1 : 4 * s ^ 2 * (a ^ 2 + b ^ 2) ≤ sMax ^ 2 * (4 * (a ^ 2 + b ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right hs_sq_le (show 0 ≤ 4 * (a ^ 2 + b ^ 2) by positivity)
    linarith
  have ht2 : Δ ^ 2 * b ^ 2 = sMax ^ 2 * (16 * rLen * b ^ 2) := by rw [hΔ_sq]; ring
  have ht3 : 4 * s * Δ * c * a * b ≤ sMax ^ 2 * (16 * Real.sqrt rLen * a * b) := by
    rw [hΔ_eq]
    have h := mul_le_mul_of_nonneg_right hsc
      (show 0 ≤ 16 * sMax * Real.sqrt rLen * a * b by positivity)
    linarith
  have ht4 : 4 * s ^ 2 * Δ * b ^ 2 ≤ sMax ^ 2 * (16 * (sMax * Real.sqrt rLen) * b ^ 2) := by
    rw [hΔ_eq]
    have h := mul_le_mul_of_nonneg_right hs_sq_le
      (show 0 ≤ 16 * sMax * Real.sqrt rLen * b ^ 2 by positivity)
    linarith
  have hstep1 : ov ^ 2 + ow ^ 2 ≤
      sMax ^ 2 * (4 * (a ^ 2 + b ^ 2) + 16 * rLen * b ^ 2 +
        16 * Real.sqrt rLen * a * b + 16 * (sMax * Real.sqrt rLen) * b ^ 2) := by
    linarith
  have hdisc : 16 * Real.sqrt rLen * a * b ≤ (16 * rLen + 12) * a ^ 2 + 4 * b ^ 2 := by
    have h1 : 0 ≤ (4 * Real.sqrt rLen * a - 2 * b) ^ 2 := sq_nonneg _
    have h2 : (4 * Real.sqrt rLen * a - 2 * b) ^ 2 =
        16 * rLen * a ^ 2 - 16 * Real.sqrt rLen * a * b + 4 * b ^ 2 := by
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hrLen_nn]; ring
    linarith [sq_nonneg a]
  have hsml_b : 16 * (sMax * Real.sqrt rLen) * b ^ 2 ≤ 8 * b ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 16 * b ^ 2 by positivity)
    linarith
  have hstep2 : 4 * (a ^ 2 + b ^ 2) + 16 * rLen * b ^ 2 +
        16 * Real.sqrt rLen * a * b + 16 * (sMax * Real.sqrt rLen) * b ^ 2 ≤
      16 * (rLen + 1) * (a ^ 2 + b ^ 2) := by
    have hra : 0 ≤ 16 * rLen * b ^ 2 := by positivity
    linarith [mul_nonneg hrLen_nn (sq_nonneg a)]
  have hfin := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg sMax)
  linarith

/-- 2D real rotation preserves the sum of squared norms of two complex numbers. -/
private theorem complex_rot_norm_sq {s c : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b : ℂ) :
    ‖(s : ℂ) * a - (c : ℂ) * b‖ ^ 2 + ‖(c : ℂ) * a + (s : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hs : ‖(s : ℂ) * a - (c : ℂ) * b‖ ^ 2 =
      ((s : ℂ) * a - (c : ℂ) * b).re ^ 2 + ((s : ℂ) * a - (c : ℂ) * b).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hc : ‖(c : ℂ) * a + (s : ℂ) * b‖ ^ 2 =
      ((c : ℂ) * a + (s : ℂ) * b).re ^ 2 + ((c : ℂ) * a + (s : ℂ) * b).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hs, hc, ha, hb]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  nlinarith [hcs]

set_option maxHeartbeats 400000 in
/-- **Master `firstMatch` decompression perturbation bound.**
For `slots` with pairwise distinct coordinates, output values of norm `≤ 1`, and subset densities
`S.card / 2^m ≤ ε`, decompressing the slot coordinates around `firstMatchDiagOp` changes any state
by at most `4 * √(2 * slots.length * ε) * ‖ψ‖`. -/
theorem norm_decompList_firstMatch_sub_le [Fintype X] [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × ℂ))
    (hnodup : (slots.map Prod.fst).Nodup)
    (dflt : ℂ) (hdflt : ‖dflt‖ ≤ 1)
    (hα : ∀ t ∈ slots, ‖t.2.2‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ t ∈ slots, (t.2.1.card : ℝ) / (2 ^ m : ℝ) ≤ ε)
    (ψ : QState (DB X m)) :
    let Dp := decompList m (slots.map Prod.fst)
    let W := firstMatchDiagOp slots dflt
    ‖Dp (W (Dp ψ)) - W ψ‖ ≤ 4 * Real.sqrt (2 * (slots.length : ℝ) * ε) * ‖ψ‖ := by
  induction slots generalizing ψ with
  | nil => intro Dp W; simp [Dp, W, decompList]
  | cons t rest ih =>
    rcases t with ⟨x, S, α⟩
    intro Dp W
    have hx_not : x ∉ rest.map Prod.fst := (List.nodup_cons.mp hnodup).1
    have hnd_r : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hα_x : ‖α‖ ≤ 1 := hα (x, S, α) (List.mem_cons_self ..)
    have hα_r : ∀ t' ∈ rest, ‖t'.2.2‖ ≤ 1 := fun t' ht' => hα t' (List.mem_cons_of_mem _ ht')
    have hS_x : (S.card : ℝ) / (2 ^ m : ℝ) ≤ ε := hS (x, S, α) (List.mem_cons_self ..)
    have hS_r : ∀ t' ∈ rest, (t'.2.1.card : ℝ) / (2 ^ m : ℝ) ≤ ε :=
      fun t' ht' => hS t' (List.mem_cons_of_mem _ ht')
    let D_x := decompCoord (X := X) m x
    let D' := decompList (X := X) m (rest.map Prod.fst)
    let W' := firstMatchDiagOp rest dflt
    let P_x := setCoordProj x S
    let Q_x := LinearMap.id - P_x
    let K_x := D_x.comp (P_x.comp D_x)
    let A_x := LinearMap.id - K_x
    let Xop := α • LinearMap.id - W'
    let Yop := D'.comp (W'.comp D') - W'
    have htriv : ‖Dp (W (Dp ψ)) - W ψ‖ ≤ 2 * ‖ψ‖ := by
      have h1 : ‖Dp (W (Dp ψ))‖ ≤ ‖ψ‖ := by
        calc ‖Dp (W (Dp ψ))‖ = ‖W (Dp ψ)‖ := (decompList_isUnitary m _).norm_eq _
          _ ≤ ‖Dp ψ‖ := norm_firstMatchDiagOp_le _ dflt hdflt hα _
          _ = ‖ψ‖ := (decompList_isUnitary m _).norm_eq _
      exact (norm_sub_le _ _).trans (by linarith [norm_firstMatchDiagOp_le _ dflt hdflt hα ψ])
    by_cases hbig : 1 / 4 < 2 * (rest.length : ℝ) * ε ∨ S.card = 2 ^ m
    · have hge : 2 ≤ 4 * Real.sqrt (2 * (((x, S, α) :: rest).length : ℝ) * ε) := by
        have hq : (1 / 4 : ℝ) ≤ 2 * ((rest.length : ℝ) + 1) * ε := by
          rcases hbig with hb | hfull
          · linarith
          · have hε1 : 1 ≤ ε := by
              have : (S.card : ℝ) / (2 ^ m : ℝ) = 1 := by
                rw [hfull]; push_cast; exact div_self (by positivity)
              linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) rest.length]
        have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (2 * ((rest.length : ℝ) + 1) * ε) :=
          (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] :
            (1 / 2 : ℝ) = Real.sqrt (1 / 4)).trans_le (Real.sqrt_le_sqrt hq)
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
      exact htriv.trans (mul_le_mul_of_nonneg_right hge (norm_nonneg ψ))
    push Not at hbig
    by_cases hSe : S = ∅
    · subst hSe
      have hW_eq_r : W = W' := LinearMap.ext fun φ => by
        ext D; change firstMatchVal ((x, ∅, α) :: rest) dflt D * φ D = firstMatchVal rest dflt D * φ D
        dsimp only [firstMatchVal]; cases D x <;> simp
      have hDp_eq : Dp (W (Dp ψ)) - W ψ = D_x (Yop (D_x ψ)) := by
        have h1 : Dp (W (Dp ψ)) = D_x (D' (W' (D' (D_x ψ)))) := by
          have hstep : ∀ φ, Dp φ = D_x (D' φ) := fun _ => rfl
          rw [hstep, hstep, hW_eq_r, decompCoord_comm_decompList m hx_not ψ]
        rw [h1, hW_eq_r]
        dsimp only [Yop]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
        congr 1
        exact (show D_x (W' (D_x ψ)) = W' ψ by
          rw [decompCoord_comm_firstMatchDiagOp rest dflt hx_not (D_x ψ),
            decompCoord_apply_self]).symm
      have hnorm : ‖Dp (W (Dp ψ)) - W ψ‖ ≤ 4 * Real.sqrt (2 * (rest.length : ℝ) * ε) * ‖ψ‖ := by
        rw [hDp_eq, (decompCoord_isUnitary m x).norm_eq]
        have h := ih hnd_r hα_r hS_r (D_x ψ)
        rwa [(decompCoord_isUnitary m x).norm_eq] at h
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (by gcongr; simp only [List.length_cons]; linarith) (norm_nonneg ψ))
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
    have hSlt : S.card < 2 ^ m := lt_of_le_of_ne
      (by rw [← card_bitVec]; exact Finset.card_le_univ S) hbig.2
    -- Operator identity: `Dp ∘ W ∘ Dp - W = (K_x - P_x) ∘ Xop + Yop ∘ A_x`.
    have hW_eq : W = α • P_x + W'.comp Q_x := LinearMap.ext fun φ => by
      ext D
      change firstMatchVal ((x, S, α) :: rest) dflt D * φ D =
        α * (match D x with | none => 0 | some v => if v ∈ S then φ D else 0) +
          firstMatchVal rest dflt D * (φ D - match D x with | none => 0 | some v => if v ∈ S then φ D else 0)
      dsimp only [firstMatchVal]
      cases D x with
      | none => simp
      | some v => by_cases hv : v ∈ S <;> simp [hv]
    have hD'_Px : ∀ φ, D' (P_x φ) = P_x (D' φ) := decompList_comm_setCoordProj S hx_not
    have hD'_Qx : ∀ φ, D' (Q_x φ) = Q_x (D' φ) := fun φ => by
      change D' (φ - P_x φ) = D' φ - P_x (D' φ); rw [map_sub, hD'_Px]
    have hDx_W' : ∀ φ, D_x (W' φ) = W' (D_x φ) := decompCoord_comm_firstMatchDiagOp rest dflt hx_not
    have hDx_D' : ∀ φ, D_x (D' φ) = D' (D_x φ) := decompCoord_comm_decompList m hx_not
    have hAx_eq : ∀ φ, D_x (Q_x (D_x φ)) = A_x φ := fun φ => by
      change D_x (D_x φ - P_x (D_x φ)) = φ - D_x (P_x (D_x φ))
      rw [map_sub, decompCoord_apply_self]
    have hPW' : ∀ φ, W' (P_x φ) = P_x (W' φ) := fun φ => by
      ext D
      change firstMatchVal rest dflt D * (match D x with | none => 0 | some v => if v ∈ S then φ D else 0) =
        match D x with | none => 0 | some v => if v ∈ S then firstMatchVal rest dflt D * φ D else 0
      cases D x with | none => simp | some v => by_cases hv : v ∈ S <;> simp [hv]
    have hdiff_eq : Dp (W (Dp ψ)) - W ψ = (K_x (Xop ψ) - P_x (Xop ψ)) + Yop (A_x ψ) := by
      have h1 : Dp (W (Dp ψ)) = α • K_x ψ + D' (W' (D' (A_x ψ))) := by
        have hstep : ∀ φ, Dp φ = D_x (D' φ) := fun _ => rfl
        have hD'D' : ∀ φ, D' (D' φ) = φ := decompList_apply_self m hnd_r
        rw [hstep, hstep, hDx_D' ψ, hW_eq]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
          map_smul]
        congr 1
        · rw [hD'_Px, hD'D' (D_x ψ)]; rfl
        · rw [hDx_D', hDx_W', ← hD'_Qx (D_x ψ), hDx_D' (Q_x (D_x ψ)), hAx_eq]
      rw [h1, hW_eq]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply, K_x, Xop, Yop, A_x, Q_x,
        map_sub, map_smul, hPW']
      have hKP_W' : W' (D_x (P_x (D_x ψ))) = D_x (P_x (D_x (W' ψ))) := by
        rw [← hDx_W', hPW', hDx_W']
      rw [hKP_W']; abel
    -- Apply the 2D subspace decomposition fiberwise over `D_rest`.
    obtain ⟨hc_pos, hc_lt, hs_pos, _hs_lt, hcs, hs_le, _hU_n, hV_n, hW'_n, hVW', hfib_id⟩ :=
      stdDecompLocal_subset_decomp S hSne hSlt
    set k : ℝ := (S.card : ℝ)
    set c : ℝ := 1 - k / (2 ^ m : ℝ)
    set s : ℝ := Real.sqrt (1 - c ^ 2)
    let ketU := ketUSet S
    let ketV := stdDecompLocal m ketU
    let ketW := ((1 / s : ℝ) : ℂ) • (ketV - (c : ℂ) • ketU)
    let ketW' := (s : ℂ) • ketU - (c : ℂ) • ketW
    -- Reduced operators `Xr`, `Yr` acting on `DBRest X m x`.
    let Xr (χ : QState (DBRest X m x)) : QState (DBRest X m x) :=
      WithLp.toLp 2 fun Dr => (α - firstMatchVal rest dflt (dbMerge x Dr none)) * χ Dr
    let Yr : QState (DBRest X m x) →ₗ[ℂ] QState (DBRest X m x) :=
      { toFun := fun χ => WithLp.toLp 2 fun Dr =>
          Yop (WithLp.toLp 2 fun D => χ (fun u => D u.1)) (dbMerge x Dr none)
        map_add' := fun χ₁ χ₂ => by
          ext Dr
          change Yop (WithLp.toLp 2 (fun D => χ₁ (fun u => D u.1)) +
            WithLp.toLp 2 (fun D => χ₂ (fun u => D u.1))) (dbMerge x Dr none) = _
          rw [map_add]; rfl
        map_smul' := fun r χ => by
          ext Dr
          change Yop (r • WithLp.toLp 2 (fun D => χ (fun u => D u.1))) (dbMerge x Dr none) = _
          rw [map_smul]; rfl }
    have hY_indep : ∀ (φ : QState (DB X m)) (Dr : DBRest X m x) (d : Option (BitVec m)),
        Yop φ (dbMerge x Dr d) = Yr (WithLp.toLp 2 fun Dr' => φ (dbMerge x Dr' d)) Dr :=
      fun φ Dr d =>
        firstMatch_Y_slice_eq rest dflt hx_not φ (WithLp.toLp 2 fun D => φ (dbMerge x (fun u => D u.1) d))
          d none (fun Dr' => by simp [restrict_dbMerge_eq]) Dr
    have hXr_bound : ∀ χ : QState (DBRest X m x), ‖Xr χ‖ ≤ 2 * ‖χ‖ := fun χ => by
      have hsq : ‖Xr χ‖ ^ 2 ≤ (2 * ‖χ‖) ^ 2 := by
        rw [mul_pow, QState.norm_sq_eq, QState.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun Dr _ => ?_
        change ‖(α - firstMatchVal rest dflt (dbMerge x Dr none)) * χ Dr‖ ^ 2 ≤ _
        rw [norm_mul, mul_pow]
        have h2 : ‖α - firstMatchVal rest dflt (dbMerge x Dr none)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by
            linarith [norm_firstMatchVal_le rest dflt hdflt hα_r (dbMerge x Dr none)])
        have h2sq : ‖α - firstMatchVal rest dflt (dbMerge x Dr none)‖ ^ 2 ≤ 4 := by
          nlinarith [h2, norm_nonneg (α - firstMatchVal rest dflt (dbMerge x Dr none))]
        have hgoal : ‖α - firstMatchVal rest dflt (dbMerge x Dr none)‖ ^ 2 * ‖χ Dr‖ ^ 2 ≤
            4 * ‖χ Dr‖ ^ 2 := mul_le_mul_of_nonneg_right h2sq (sq_nonneg ‖χ Dr‖)
        simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hgoal
      exact (sq_le_sq₀ (norm_nonneg (Xr χ)) (by positivity)).mp hsq
    set Δ : ℝ := 4 * Real.sqrt (2 * (rest.length : ℝ) * ε)
    have hΔ_nn : 0 ≤ Δ := by positivity
    have hYr_bound : ∀ χ : QState (DBRest X m x), ‖Yr χ‖ ≤ Δ * ‖χ‖ := fun χ => by
      let φ : QState (DB X m) := WithLp.toLp 2 fun D =>
        if D x = none then χ (fun u => D u.1) else 0
      have hφ_norm : ‖φ‖ = ‖χ‖ := by
        have hsq : ‖φ‖ ^ 2 = ‖χ‖ ^ 2 := by
          rw [QState.norm_sq_eq, QState.norm_sq_eq, sum_db_split_t m x]
          refine Finset.sum_congr rfl fun Dr _ => ?_
          rw [Fintype.sum_option]
          have h0 : ∑ v : BitVec m, ‖φ (dbMerge x Dr (some v))‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun v _ => by simp [φ]
          rw [h0, add_zero]; simp [φ, restrict_dbMerge_eq]
        exact (sq_eq_sq₀ (norm_nonneg φ) (norm_nonneg χ)).mp hsq
      have hYr_le : ‖Yr χ‖ ≤ ‖Yop φ‖ := by
        have hsq : ‖Yr χ‖ ^ 2 ≤ ‖Yop φ‖ ^ 2 := by
          rw [QState.norm_sq_eq, QState.norm_sq_eq, sum_db_split_t m x]
          refine Finset.sum_le_sum fun Dr _ => ?_
          have h1 := hY_indep φ Dr none
          rw [show (WithLp.toLp 2 fun Dr' => φ (dbMerge x Dr' none)) = χ by
            ext Dr'; simp [φ, restrict_dbMerge_eq]] at h1
          rw [← h1]
          exact Finset.single_le_sum (fun d _ => sq_nonneg ‖Yop φ (dbMerge x Dr d)‖)
            (Finset.mem_univ none)
        exact (sq_le_sq₀ (norm_nonneg (Yr χ)) (norm_nonneg (Yop φ))).mp hsq
      exact hYr_le.trans ((ih hnd_r hα_r hS_r φ).trans_eq (by rw [hφ_norm]))
    -- Fiberwise orthogonal decomposition of `ψ`.
    let fib (Dr : DBRest X m x) : QState (Option (BitVec m)) :=
      WithLp.toLp 2 fun d => ψ (dbMerge x Dr d)
    let ψ₀ : QState (DBRest X m x) := WithLp.toLp 2 fun Dr => ⟪ketV, fib Dr⟫_ℂ
    let ψ₁ : QState (DBRest X m x) := WithLp.toLp 2 fun Dr => ⟪ketW', fib Dr⟫_ℂ
    let ρP (Dr : DBRest X m x) : QState (Option (BitVec m)) :=
      setOptProj S (fib Dr - ψ₀ Dr • ketV - ψ₁ Dr • ketW')
    let ρQ (Dr : DBRest X m x) : QState (Option (BitVec m)) :=
      (fib Dr - ψ₀ Dr • ketV - ψ₁ Dr • ketW') - ρP Dr
    have horth_fib : ∀ Dr, ‖fib Dr‖ ^ 2 = ‖ψ₀ Dr‖ ^ 2 + ‖ψ₁ Dr‖ ^ 2 + ‖ρP Dr‖ ^ 2 + ‖ρQ Dr‖ ^ 2 :=
      fun Dr => by
        set frem := fib Dr - ψ₀ Dr • ketV - ψ₁ Dr • ketW'
        have hVf : ⟪ketV, frem⟫_ℂ = 0 := by
          dsimp only [frem]; rw [inner_sub_right, inner_sub_right, inner_smul_right,
            inner_smul_right, inner_self_eq_norm_sq_to_K, hV_n, hVW']; simp [ψ₀]
        have hWf : ⟪ketW', frem⟫_ℂ = 0 := by
          dsimp only [frem]; rw [inner_sub_right, inner_sub_right, inner_smul_right,
            inner_smul_right, inner_self_eq_norm_sq_to_K, hW'_n,
            show ⟪ketW', ketV⟫_ℂ = 0 by rw [← inner_conj_symm, hVW', map_zero]]; simp [ψ₁]
        have h1 : ‖fib Dr‖ ^ 2 = ‖ψ₀ Dr • ketV + ψ₁ Dr • ketW'‖ ^ 2 + ‖frem‖ ^ 2 := by
          conv_lhs => rw [show fib Dr = (ψ₀ Dr • ketV + ψ₁ Dr • ketW') + frem by
            dsimp only [frem]; abel]
          rw [norm_add_sq (𝕜 := ℂ), inner_add_left, inner_smul_left, inner_smul_left, hVf, hWf]
          simp
        have h2 : ‖ψ₀ Dr • ketV + ψ₁ Dr • ketW'‖ ^ 2 = ‖ψ₀ Dr‖ ^ 2 + ‖ψ₁ Dr‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, hVW',
            norm_smul, norm_smul, hV_n, hW'_n]; simp
        have h3 : ‖frem‖ ^ 2 = ‖ρP Dr‖ ^ 2 + ‖ρQ Dr‖ ^ 2 := (setOptProj_isProj S).pythagoras frem
        linarith
    have hnorm_split : ‖ψ‖ ^ 2 = ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 +
        (∑ Dr, ‖ρP Dr‖ ^ 2) + (∑ Dr, ‖ρQ Dr‖ ^ 2) := by
      rw [QState.norm_sq_eq, sum_db_split_t m x]
      have ht : ∀ Dr, ∑ d, ‖ψ (dbMerge x Dr d)‖ ^ 2 = ‖fib Dr‖ ^ 2 :=
        fun Dr => (QState.norm_sq_eq (fib Dr)).symm
      simp_rw [ht, horth_fib, Finset.sum_add_distrib]
      rw [← QState.norm_sq_eq ψ₀, ← QState.norm_sq_eq ψ₁]
    -- Fiberwise action of `Dp (W (Dp ψ)) - W ψ`.
    let outV : QState (DBRest X m x) :=
      ((s ^ 2 : ℝ) : ℂ) • Xr ψ₀ - ((c * s : ℝ) : ℂ) • Xr ψ₁
    let outW : QState (DBRest X m x) :=
      ((-c * s : ℝ) : ℂ) • Xr ψ₀ - ((s ^ 2 : ℝ) : ℂ) • Xr ψ₁ + Yr ψ₁
    have hDx_eq : ∀ (h : QState (DB X m)) (Dr : DBRest X m x) (d : Option (BitVec m)),
        D_x h (dbMerge x Dr d) = stdDecompLocal m (WithLp.toLp 2 fun d' => h (dbMerge x Dr d')) d :=
      fun h Dr d => decompCoord_apply_merge m x h Dr d
    have hPx_eq : ∀ (h : QState (DB X m)) (Dr : DBRest X m x) (d : Option (BitVec m)),
        P_x h (dbMerge x Dr d) = setOptProj S (WithLp.toLp 2 fun d' => h (dbMerge x Dr d')) d :=
      fun h Dr d => by
        change (match dbMerge x Dr d x with | none => 0 | some v => if v ∈ S then h (dbMerge x Dr d) else 0) = _
        rw [dbMerge_self]; cases d <;> rfl
    have hK_local : ∀ (φ : QState (DB X m)) (Dr : DBRest X m x) (d : Option (BitVec m)),
        K_x φ (dbMerge x Dr d) =
          stdDecompLocal m (setOptProj S (stdDecompLocal m
            (WithLp.toLp 2 fun d' => φ (dbMerge x Dr d')))) d := fun φ Dr d => by
      change D_x (P_x (D_x φ)) (dbMerge x Dr d) = _
      rw [hDx_eq]
      exact congrArg (fun u => stdDecompLocal m u d) (by
        ext d'; rw [hPx_eq]
        exact congrArg (fun u => setOptProj S u d') (by ext d''; exact hDx_eq φ Dr d''))
    have hA_local : ∀ (Dr : DBRest X m x) (d : Option (BitVec m)),
        A_x ψ (dbMerge x Dr d) = ψ₁ Dr * ketW' d + ρQ Dr d := fun Dr d => by
      change ψ (dbMerge x Dr d) - K_x ψ (dbMerge x Dr d) = _
      rw [hK_local ψ Dr d]
      exact congrArg (· d) ((hfib_id (fib Dr)).2.2 (ψ₀ Dr) (ψ₁ Dr) rfl rfl).1
    have hres_fib : ∀ Dr : DBRest X m x,
        (WithLp.toLp 2 fun d => (Dp (W (Dp ψ)) - W ψ) (dbMerge x Dr d)) =
          outV Dr • ketV + outW Dr • ketW' +
            WithLp.toLp 2 fun d => Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr := by
      intro Dr; ext d
      rw [hdiff_eq]
      change (K_x (Xop ψ) (dbMerge x Dr d) - P_x (Xop ψ) (dbMerge x Dr d)) +
          Yop (A_x ψ) (dbMerge x Dr d) = _
      rw [hK_local (Xop ψ) Dr d, hPx_eq (Xop ψ) Dr d,
        show stdDecompLocal m (setOptProj S (stdDecompLocal m
            (WithLp.toLp 2 fun d' => Xop ψ (dbMerge x Dr d')))) d -
            setOptProj S (WithLp.toLp 2 fun d' => Xop ψ (dbMerge x Dr d')) d =
          (((stdDecompLocal m).comp ((setOptProj S).comp (stdDecompLocal m)))
            (WithLp.toLp 2 fun d' => Xop ψ (dbMerge x Dr d')) -
           setOptProj S (WithLp.toLp 2 fun d' => Xop ψ (dbMerge x Dr d'))) d from rfl,
        (hfib_id _).2.1, hY_indep (A_x ψ) Dr d]
      have hX_eq : (WithLp.toLp 2 fun d' => Xop ψ (dbMerge x Dr d')) =
          (α - firstMatchVal rest dflt (dbMerge x Dr none)) • fib Dr := by
        ext d'
        change α * ψ (dbMerge x Dr d') - firstMatchVal rest dflt (dbMerge x Dr d') *
            ψ (dbMerge x Dr d') = _
        rw [firstMatchVal_dbMerge_eq rest dflt hx_not Dr d' none]; simp [fib]; ring
      rw [hX_eq, inner_smul_right, inner_smul_right,
        show ⟪ketU, fib Dr⟫_ℂ = (c : ℂ) * ψ₀ Dr + (s : ℂ) * ψ₁ Dr by
          conv_lhs => rw [show ketU = (c : ℂ) • ketV + (s : ℂ) • ketW' from (hfib_id (fib Dr)).1]
          rw [inner_add_left, inner_smul_left, inner_smul_left,
            Complex.conj_ofReal, Complex.conj_ofReal]]
      have hYr_A : Yr (WithLp.toLp 2 fun Dr' => A_x ψ (dbMerge x Dr' d)) Dr =
          Yr ψ₁ Dr * ketW' d + Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr := by
        have harg : (WithLp.toLp 2 fun Dr' => A_x ψ (dbMerge x Dr' d)) =
            ketW' d • ψ₁ + WithLp.toLp 2 fun Dr' => ρQ Dr' d := by
          ext Dr'
          dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hA_local Dr' d]; ring
        rw [harg, map_add, map_smul]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hYr_A]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, outV, outW, Xr]
      rw [show (ketU : QState _) d = (c : ℂ) * ketV d + (s : ℂ) * ketW' d from
        congrArg (· d) (hfib_id (fib Dr)).1]
      have hcs_c : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
      push_cast
      linear_combination ((α - firstMatchVal rest dflt (dbMerge x Dr none)) * (ψ₀ Dr * ketV d)) * hcs_c.symm
    -- Orthogonality of `ketV`, `ketW'` with `Yr ρQ`.
    have horth_Yr : ∀ (ηv : QState (Option (BitVec m))),
        (∀ Dr, ⟪ηv, ρQ Dr⟫_ℂ = 0) →
        ∀ Dr, ⟪ηv, WithLp.toLp 2 fun d => Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr⟫_ℂ = 0 := by
      intro ηv h0 Dr
      let gQ : QState (DB X m) := WithLp.toLp 2 fun D => ρQ (fun u => D u.1) (D x)
      rw [QState.inner_eq_sum]
      have hlhs : ∑ d, starRingEnd ℂ (ηv d) * Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr =
          ∑ d, starRingEnd ℂ (ηv d) * Yop gQ (dbMerge x Dr d) :=
        Finset.sum_congr rfl fun d _ => by
          rw [hY_indep gQ Dr d]
          exact congrArg (fun χ => starRingEnd ℂ (ηv d) * Yr χ Dr) (by
            ext Dr'; simp [gQ, restrict_dbMerge_eq])
      rw [hlhs, firstMatch_Y_sliceSum rest dflt hx_not (fun d => starRingEnd ℂ (ηv d)) gQ Dr]
      have hz : sliceSum x (fun d => starRingEnd ℂ (ηv d)) gQ = 0 := by
        ext D; obtain ⟨⟨Dr', d0⟩, rfl⟩ := (dbSplitEquiv m x).symm.surjective D
        change ∑ d, starRingEnd ℂ (ηv d) * gQ (Function.update (dbMerge x Dr' d0) x d) = 0
        simp_rw [update_dbMerge]
        have heq : ∑ d, starRingEnd ℂ (ηv d) * gQ (dbMerge x Dr' d) = ⟪ηv, ρQ Dr'⟫_ℂ := by
          rw [QState.inner_eq_sum]
          exact Finset.sum_congr rfl fun d _ => by simp [gQ, restrict_dbMerge_eq]
        rw [heq, h0 Dr']
      rw [hz, map_zero]; rfl
    have hnorm_res_sq : ‖Dp (W (Dp ψ)) - W ψ‖ ^ 2 ≤
        ‖outV‖ ^ 2 + ‖outW‖ ^ 2 +
          ∑ d : Option (BitVec m), ‖Yr (WithLp.toLp 2 fun Dr => ρQ Dr d)‖ ^ 2 := by
      rw [QState.norm_sq_eq, sum_db_split_t m x]
      refine le_of_eq ?_
      have hpair : ∀ Dr, ∑ d, ‖(Dp (W (Dp ψ)) - W ψ) (dbMerge x Dr d)‖ ^ 2 =
          ‖outV Dr‖ ^ 2 + ‖outW Dr‖ ^ 2 +
            ∑ d, ‖Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr‖ ^ 2 := fun Dr => by
        rw [← QState.norm_sq_eq (WithLp.toLp 2 fun d => (Dp (W (Dp ψ)) - W ψ) (dbMerge x Dr d)),
          hres_fib Dr]
        set η : QState (Option (BitVec m)) :=
          WithLp.toLp 2 fun d => Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr
        have hVη : ⟪ketV, η⟫_ℂ = 0 :=
          horth_Yr ketV (fun Dr' => ((hfib_id (fib Dr')).2.2 (ψ₀ Dr') (ψ₁ Dr') rfl rfl).2.1) Dr
        have hWη : ⟪ketW', η⟫_ℂ = 0 :=
          horth_Yr ketW' (fun Dr' => ((hfib_id (fib Dr')).2.2 (ψ₀ Dr') (ψ₁ Dr') rfl rfl).2.2) Dr
        have h1 : ‖outV Dr • ketV + outW Dr • ketW' + η‖ ^ 2 =
            ‖outV Dr • ketV + outW Dr • ketW'‖ ^ 2 + ‖η‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), inner_add_left, inner_smul_left, inner_smul_left, hVη, hWη]
          simp
        have h2 : ‖outV Dr • ketV + outW Dr • ketW'‖ ^ 2 = ‖outV Dr‖ ^ 2 + ‖outW Dr‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, hVW',
            norm_smul, norm_smul, hV_n, hW'_n]; simp
        have h3 : ‖η‖ ^ 2 = ∑ d, ‖Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr‖ ^ 2 :=
          QState.norm_sq_eq η
        linarith
      calc ∑ Dr, ∑ d, ‖(Dp (W (Dp ψ)) - W ψ) (dbMerge x Dr d)‖ ^ 2
          = ∑ Dr, (‖outV Dr‖ ^ 2 + ‖outW Dr‖ ^ 2 +
              ∑ d, ‖Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr‖ ^ 2) :=
            Finset.sum_congr rfl fun Dr _ => hpair Dr
        _ = (∑ Dr, ‖outV Dr‖ ^ 2) + (∑ Dr, ‖outW Dr‖ ^ 2) +
              ∑ Dr, ∑ d, ‖Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr‖ ^ 2 := by
            simp only [Finset.sum_add_distrib]
        _ = ‖outV‖ ^ 2 + ‖outW‖ ^ 2 +
              ∑ d, ‖Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d)‖ ^ 2 := by
            have hv := (QState.norm_sq_eq outV).symm
            have hw := (QState.norm_sq_eq outW).symm
            have hq : ∑ Dr, ∑ d, ‖Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d) Dr‖ ^ 2 =
                ∑ d, ‖Yr (WithLp.toLp 2 fun Dr' => ρQ Dr' d)‖ ^ 2 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun d _ => (QState.norm_sq_eq _).symm
            rw [hv, hw, hq]
    -- Algebraic closure with `C = 4`.
    set sMax : ℝ := Real.sqrt (2 * ε)
    have hs_le_max : s ≤ sMax := hs_le.trans (Real.sqrt_le_sqrt (by linarith [hS_x]))
    have hsMax_nn : 0 ≤ sMax := Real.sqrt_nonneg _
    have hsMax_sq : sMax ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
    set rLen : ℝ := (rest.length : ℝ)
    have hrLen_nn : 0 ≤ rLen := Nat.cast_nonneg _
    have hsmall : sMax * Real.sqrt rLen ≤ 1 / 2 := by
      have hsq : (sMax * Real.sqrt rLen) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, hsMax_sq, Real.sq_sqrt hrLen_nn]
        have h1 : 2 * rLen * ε ≤ 1 / 4 := hbig.1
        linarith
      exact (sq_le_sq₀ (mul_nonneg hsMax_nn (Real.sqrt_nonneg rLen)) (by norm_num)).mp hsq
    have hΔ_eq : Δ = 4 * sMax * Real.sqrt rLen := by
      dsimp only [Δ, sMax, rLen]
      rw [show 2 * (rest.length : ℝ) * ε = (2 * ε) * (rest.length : ℝ) by ring,
        Real.sqrt_mul (by linarith)]; ring
    have hΔ_sq : Δ ^ 2 = 16 * sMax ^ 2 * rLen := by
      rw [hΔ_eq, mul_pow, mul_pow, Real.sq_sqrt hrLen_nn]; ring
    have htarget_sq : (4 * Real.sqrt (2 * (((x, S, α) :: rest).length : ℝ) * ε)) ^ 2 =
        16 * sMax ^ 2 * (rLen + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hsMax_sq]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, rLen]; ring
    have hρQ_bound : ∑ d : Option (BitVec m), ‖Yr (WithLp.toLp 2 fun Dr => ρQ Dr d)‖ ^ 2 ≤
        16 * sMax ^ 2 * (rLen + 1) * ∑ Dr, ‖ρQ Dr‖ ^ 2 := by
      calc _ ≤ ∑ d : Option (BitVec m), (Δ * ‖(WithLp.toLp 2 fun Dr => ρQ Dr d : QState _)‖) ^ 2 :=
            Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (norm_nonneg _) (hYr_bound _) 2
        _ = Δ ^ 2 * ∑ d : Option (BitVec m), ∑ Dr, ‖ρQ Dr d‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, QState.norm_sq_eq]
        _ = Δ ^ 2 * ∑ Dr, ‖ρQ Dr‖ ^ 2 := by
            rw [Finset.sum_comm]; congr 1
            exact Finset.sum_congr rfl fun Dr _ => (QState.norm_sq_eq (ρQ Dr)).symm
        _ ≤ 16 * sMax ^ 2 * (rLen + 1) * ∑ Dr, ‖ρQ Dr‖ ^ 2 := by
            rw [hΔ_sq]
            exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg sMax])
              (Finset.sum_nonneg fun Dr _ => sq_nonneg ‖ρQ Dr‖)
    let u₁ : QState (DBRest X m x) := (s : ℂ) • Xr ψ₀ - (c : ℂ) • Xr ψ₁
    let u₂ : QState (DBRest X m x) := (c : ℂ) • Xr ψ₀ + (s : ℂ) • Xr ψ₁
    have hrot : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = ‖Xr ψ₀‖ ^ 2 + ‖Xr ψ₁‖ ^ 2 := by
      simp_rw [QState.norm_sq_eq]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Dr _ => complex_rot_norm_sq hcs (Xr ψ₀ Dr) (Xr ψ₁ Dr)
    have hXr0 : ‖Xr ψ₀‖ ≤ 2 * ‖ψ₀‖ := hXr_bound ψ₀
    have hXr1 : ‖Xr ψ₁‖ ≤ 2 * ‖ψ₁‖ := hXr_bound ψ₁
    have hu2_le : ‖u₂‖ ≤ 2 * c * ‖ψ₀‖ + 2 * s * ‖ψ₁‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, Real.norm_of_nonneg hs_pos.le]
        nlinarith)
    have houtV_eq : outV = (s : ℂ) • u₁ := by
      ext Dr; simp only [outV, u₁, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    have houtW_eq : outW = -((s : ℂ) • u₂) + Yr ψ₁ := by
      ext Dr; simp only [outW, u₂, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    have hVW_bound : ‖outV‖ ^ 2 + ‖outW‖ ^ 2 ≤
        16 * sMax ^ 2 * (rLen + 1) * (‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2) :=
      firstMatch_alg_step hs_pos hc_pos hc_lt hs_le_max hsMax_nn hrLen_nn hΔ_nn
        (norm_nonneg ψ₀) (norm_nonneg ψ₁) (norm_nonneg u₂) (norm_nonneg (Yr ψ₁))
        hsmall hΔ_eq hΔ_sq
        (by
          calc ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = ‖Xr ψ₀‖ ^ 2 + ‖Xr ψ₁‖ ^ 2 := hrot
            _ ≤ (2 * ‖ψ₀‖) ^ 2 + (2 * ‖ψ₁‖) ^ 2 :=
                add_le_add (pow_le_pow_left₀ (norm_nonneg _) hXr0 2)
                  (pow_le_pow_left₀ (norm_nonneg _) hXr1 2)
            _ = 4 * (‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2) := by ring)
        hu2_le (hYr_bound ψ₁)
        (by rw [houtV_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_pow])
        (by rw [houtW_eq]
            have ht : ‖-((s : ℂ) • u₂) + Yr ψ₁‖ ≤ s * ‖u₂‖ + ‖Yr ψ₁‖ :=
              (norm_add_le _ _).trans_eq (by
                rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le])
            have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
            linarith [add_sq (s * ‖u₂‖) ‖Yr ψ₁‖, mul_pow s ‖u₂‖ 2])
    have htotal_sq : ‖Dp (W (Dp ψ)) - W ψ‖ ^ 2 ≤
        (4 * Real.sqrt (2 * (((x, S, α) :: rest).length : ℝ) * ε) * ‖ψ‖) ^ 2 := by
      rw [mul_pow, htarget_sq, hnorm_split]
      have hP_term : 0 ≤ 16 * sMax ^ 2 * (rLen + 1) * ∑ Dr, ‖ρP Dr‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith [hnorm_res_sq, hVW_bound, hρQ_bound, hP_term]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp htotal_sq

/-! ### Walsh–Hadamard lift to `BitVec m` XOR oracles -/

/-- Evaluates a `firstMatch` slot list outputting a `BitVec m` value. -/
def firstMatchVec [DecidableEq X] (slots : List (X × Finset (BitVec m) × BitVec m))
    (dflt : BitVec m) (D : DB X m) : BitVec m :=
  match slots with
  | [] => dflt
  | (x, S, v) :: rest =>
    match D x with
    | some y => if y ∈ S then v else firstMatchVec rest dflt D
    | none => firstMatchVec rest dflt D

/-- `firstMatchVec` does not depend on coordinates outside `slots.map Prod.fst`. -/
theorem firstMatchVec_update_of_not_mem [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × BitVec m)) (dflt : BitVec m) (D : DB X m)
    {y : X} (hy : y ∉ slots.map Prod.fst) (d : Option (BitVec m)) :
    firstMatchVec slots dflt (Function.update D y d) = firstMatchVec slots dflt D := by
  induction slots with
  | nil => rfl
  | cons t rest ih =>
    have hne : t.1 ≠ y := fun e => hy (e ▸ List.mem_cons_self ..)
    have hrest : y ∉ rest.map Prod.fst := fun h => hy (List.mem_cons_of_mem _ h)
    dsimp only [firstMatchVec]
    rw [Function.update_of_ne hne, ih hrest]

/-- Unitary XOR operator controlled by `firstMatchVec slots dflt D` on `BitVec m × DB X m`. -/
def firstMatchXorOp [DecidableEq X] (slots : List (X × Finset (BitVec m) × BitVec m))
    (dflt : BitVec m) :
    QState (BitVec m × DB X m) →ₗ[ℂ] QState (BitVec m × DB X m) :=
  involUnitary fun ⟨y, D⟩ => (y ^^^ firstMatchVec slots dflt D, D)

/-- `firstMatchXorOp` is unitary. -/
theorem firstMatchXorOp_isUnitary [Fintype X] [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × BitVec m)) (dflt : BitVec m) :
    IsUnitary (firstMatchXorOp slots dflt) := fun ψ φ => by
  let e : (BitVec m × DB X m) ≃ (BitVec m × DB X m) :=
    { toFun := fun ⟨y, D⟩ => (y ^^^ firstMatchVec slots dflt D, D)
      invFun := fun ⟨y, D⟩ => (y ^^^ firstMatchVec slots dflt D, D)
      left_inv := fun ⟨y, D⟩ => by simp [BitVec.xor_assoc]
      right_inv := fun ⟨y, D⟩ => by simp [BitVec.xor_assoc] }
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv e _ _ fun ⟨_, _⟩ => rfl

/-- Lift `decompList m xs` to the `DB X m` register of `BitVec m × DB X m`. -/
noncomputable def decompListPair [DecidableEq X] (m : ℕ) (xs : List X) :
    QState (BitVec m × DB X m) →ₗ[ℂ] QState (BitVec m × DB X m) where
  toFun ψ := WithLp.toLp 2 fun p =>
    decompList m xs (WithLp.toLp 2 fun D => ψ (p.1, D)) p.2
  map_add' ψ φ := by
    ext ⟨y, D⟩
    change decompList m xs (WithLp.toLp 2 (fun D' => ψ (y, D')) +
      WithLp.toLp 2 (fun D' => φ (y, D'))) D = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨y, D⟩
    change decompList m xs (c • WithLp.toLp 2 (fun D' => ψ (y, D'))) D = _
    rw [map_smul]; rfl

/-- **Walsh–Hadamard lift of `norm_decompList_firstMatch_sub_le`.**
Decompressing the slot coordinates around `firstMatchXorOp` changes any state on
`BitVec m × DB X m` by at most `4 * √(2 * slots.length * ε) * ‖ψ‖`. -/
theorem norm_decompListPair_firstMatchXor_sub_le [Fintype X] [DecidableEq X]
    (slots : List (X × Finset (BitVec m) × BitVec m))
    (hnodup : (slots.map Prod.fst).Nodup)
    (dflt : BitVec m) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ t ∈ slots, (t.2.1.card : ℝ) / (2 ^ m : ℝ) ≤ ε)
    (ψ : QState (BitVec m × DB X m)) :
    let Dp := decompListPair m (slots.map Prod.fst)
    let Xop := firstMatchXorOp slots dflt
    ‖Dp (Xop (Dp ψ)) - Xop ψ‖ ≤ 4 * Real.sqrt (2 * (slots.length : ℝ) * ε) * ‖ψ‖ := by
  intro Dp Xop
  let whtL : QState (BitVec m × DB X m) →ₗ[ℂ] QState (BitVec m × DB X m) :=
    { toFun := fun φ => WithLp.toLp 2 fun p => wht m (WithLp.toLp 2 fun y => φ (y, p.2)) p.1
      map_add' := fun φ₁ φ₂ => by
        ext ⟨u, D⟩
        change wht m (WithLp.toLp 2 (fun y => φ₁ (y, D)) +
          WithLp.toLp 2 (fun y => φ₂ (y, D))) u = _
        rw [map_add]; rfl
      map_smul' := fun c φ => by
        ext ⟨u, D⟩
        change wht m (c • WithLp.toLp 2 (fun y => φ (y, D))) u = _
        rw [map_smul]; rfl }
  have hwhtL_u : IsUnitary whtL := fun φ₁ φ₂ => by
    simp only [QState.inner_eq_sum]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun D _ => ?_
    simpa [QState.inner_eq_sum, whtL, wht_apply] using
      wht_isUnitary m (WithLp.toLp 2 fun y => φ₁ (y, D)) (WithLp.toLp 2 fun y => φ₂ (y, D))
  have hwhtL_comm_D : ∀ (xs : List X) (φ : QState (BitVec m × DB X m)),
      whtL (decompListPair m xs φ) = decompListPair m xs (whtL φ) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro φ; ext ⟨u, D⟩
      have h1 : whtL (decompListPair m (x :: xs) φ) (u, D) =
          decompCoord m x (WithLp.toLp 2 fun D' => whtL (decompListPair m xs φ) (u, D')) D := by
        change ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ y, (walshSign u y : ℂ) *
            ∑ d', stdDecompMat m (D x) d' * decompListPair m xs φ (y, Function.update D x d') =
          ∑ d', stdDecompMat m (D x) d' * (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
            ∑ y, (walshSign u y : ℂ) * decompListPair m xs φ (y, Function.update D x d'))
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, ih φ]; rfl
  let slotsU (u : BitVec m) : List (X × Finset (BitVec m) × ℂ) :=
    slots.map fun t => (t.1, t.2.1, (walshSign u t.2.2 : ℂ))
  have hfm_eq : ∀ (u : BitVec m) (D : DB X m),
      firstMatchVal (slotsU u) (walshSign u dflt : ℂ) D =
        (walshSign u (firstMatchVec slots dflt D) : ℂ) := by
    intro u D
    have haux : ∀ (ss : List (X × Finset (BitVec m) × BitVec m)),
        firstMatchVal (ss.map fun t => (t.1, t.2.1, (walshSign u t.2.2 : ℂ)))
          (walshSign u dflt : ℂ) D = (walshSign u (firstMatchVec ss dflt D) : ℂ) := by
      intro ss; induction ss with
      | nil => rfl
      | cons t rest ih =>
        rcases t with ⟨x, S, v⟩
        cases hDx : D x with
        | none => simp [firstMatchVal, firstMatchVec, hDx, ih]
        | some y => by_cases hy : y ∈ S <;> simp [firstMatchVal, firstMatchVec, hDx, hy, ih]
    exact haux slots
  have hwhtL_X : ∀ (φ : QState (BitVec m × DB X m)) (u : BitVec m) (D : DB X m),
      whtL (Xop φ) (u, D) =
        firstMatchDiagOp (slotsU u) (walshSign u dflt : ℂ)
          (WithLp.toLp 2 fun D' => whtL φ (u, D')) D := fun φ u D => by
    have h1 := congrArg (· u) (wht_xorShift (firstMatchVec slots dflt D)
      (WithLp.toLp 2 fun y => φ (y, D)))
    have h2 : whtL (Xop φ) (u, D) =
        (walshSign u (firstMatchVec slots dflt D) : ℂ) * whtL φ (u, D) := by
      have hl : wht m (xorShift (firstMatchVec slots dflt D) (WithLp.toLp 2 fun y => φ (y, D))) u =
          whtL (Xop φ) (u, D) := rfl
      rw [← hl, h1, phaseShift_apply, walshSign_symm]
      rfl
    rw [h2, ← hfm_eq u D]; rfl
  have hsq : ‖Dp (Xop (Dp ψ)) - Xop ψ‖ ^ 2 ≤
      (4 * Real.sqrt (2 * (slots.length : ℝ) * ε) * ‖ψ‖) ^ 2 := by
    rw [← hwhtL_u.norm_sq_eq, map_sub, hwhtL_comm_D, QState.norm_sq_eq, Fintype.sum_prod_type]
    have hfib : ∀ u : BitVec m,
        ∑ D : DB X m, ‖(decompListPair m (slots.map Prod.fst) (whtL (Xop (Dp ψ))) -
            whtL (Xop ψ)) (u, D)‖ ^ 2 ≤
          (4 * Real.sqrt (2 * (slots.length : ℝ) * ε)) ^ 2 *
            ∑ D : DB X m, ‖whtL ψ (u, D)‖ ^ 2 := fun u => by
      let ψu : QState (DB X m) := WithLp.toLp 2 fun D => whtL ψ (u, D)
      let Dsu := decompList m ((slotsU u).map Prod.fst)
      let Wu := firstMatchDiagOp (slotsU u) (walshSign u dflt : ℂ)
      have hmap_fst : (slotsU u).map Prod.fst = slots.map Prod.fst := by
        simp [slotsU, List.map_map, Function.comp_def]
      have hlhs : ∑ D : DB X m, ‖(decompListPair m (slots.map Prod.fst) (whtL (Xop (Dp ψ))) -
            whtL (Xop ψ)) (u, D)‖ ^ 2 = ‖Dsu (Wu (Dsu ψu)) - Wu ψu‖ ^ 2 := by
        rw [QState.norm_sq_eq]
        refine Finset.sum_congr rfl fun D _ => ?_
        congr 2
        change decompList m (slots.map Prod.fst)
            (WithLp.toLp 2 fun D' => whtL (Xop (Dp ψ)) (u, D')) D - whtL (Xop ψ) (u, D) =
          decompList m ((slotsU u).map Prod.fst) (Wu (Dsu ψu)) D - Wu ψu D
        rw [hmap_fst, hwhtL_X ψ u D]
        congr 1
        refine congrFun (congrArg WithLp.ofLp (congrArg (decompList m (slots.map Prod.fst)) ?_)) D
        ext D'; rw [hwhtL_X (Dp ψ) u D', hwhtL_comm_D]
        change Wu (WithLp.toLp 2 fun D'' => decompList m (slots.map Prod.fst) ψu D'') D' =
          Wu (decompList m ((slotsU u).map Prod.fst) ψu) D'
        rw [hmap_fst]
      rw [hlhs, ← QState.norm_sq_eq ψu, ← mul_pow]
      have hnd_u : ((slotsU u).map Prod.fst).Nodup := hmap_fst ▸ hnodup
      have hnorm_ws : ∀ v : BitVec m, ‖(walshSign u v : ℂ)‖ ≤ 1 := fun v => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hsq1 : walshSign u v ^ 2 = 1 := by rw [sq]; exact walshSign_mul_self u v
        rw [← sq_abs] at hsq1; nlinarith [abs_nonneg (walshSign u v)]
      have hα_u : ∀ t ∈ slotsU u, ‖t.2.2‖ ≤ 1 := fun t ht => by
        rcases List.mem_map.mp ht with ⟨s, _, rfl⟩; exact hnorm_ws s.2.2
      have hS_u : ∀ t ∈ slotsU u, (t.2.1.card : ℝ) / (2 ^ m : ℝ) ≤ ε := fun t ht => by
        rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩; exact hS s hs
      have hb := norm_decompList_firstMatch_sub_le (slotsU u) hnd_u (walshSign u dflt : ℂ)
        (hnorm_ws dflt) hα_u hε hS_u ψu
      rw [show (slotsU u).length = slots.length by simp [slotsU]] at hb
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    calc _ ≤ ∑ u : BitVec m, (4 * Real.sqrt (2 * (slots.length : ℝ) * ε)) ^ 2 *
            ∑ D : DB X m, ‖whtL ψ (u, D)‖ ^ 2 := Finset.sum_le_sum fun u _ => hfib u
      _ = (4 * Real.sqrt (2 * (slots.length : ℝ) * ε)) ^ 2 * ‖whtL ψ‖ ^ 2 := by
          rw [← Finset.mul_sum]; rw [QState.norm_sq_eq, Fintype.sum_prod_type]
      _ = (4 * Real.sqrt (2 * (slots.length : ℝ) * ε) * ‖ψ‖) ^ 2 := by
          rw [hwhtL_u.norm_sq_eq, mul_pow]; ring
  nlinarith [norm_nonneg (Dp (Xop (Dp ψ)) - Xop ψ),
    show 0 ≤ 4 * Real.sqrt (2 * (slots.length : ℝ) * ε) * ‖ψ‖ by positivity]

end FirstMatchDecomp

/-! ## Tightened `G1c → G1d` hop (direct compressed `D_ct`) -/

section TightHop1cd

/-! ### First-occurrence deduplication and generic collision-free contraction -/

/-- Auxiliary deduplication carrying the already-seen coordinate set `seen`. -/
def dedupFstAux {X : Type*} [DecidableEq X] {α : Type*} (seen : Finset X) :
    List (X × α) → List (X × α)
  | [] => []
  | t :: rest =>
    if t.1 ∈ seen then dedupFstAux seen rest
    else t :: dedupFstAux (insert t.1 seen) rest

/-- Deduplicates `slots` by coordinate key `Prod.fst`, keeping the first occurrence. -/
def dedupFst {X : Type*} [DecidableEq X] {α : Type*} (l : List (X × α)) : List (X × α) :=
  dedupFstAux ∅ l

private theorem dedupFstAux_mem {X : Type*} [DecidableEq X] {α : Type*} (seen : Finset X)
    (l : List (X × α)) {u : X × α} (hu : u ∈ dedupFstAux seen l) :
    u ∈ l ∧ u.1 ∉ seen := by
  induction l generalizing seen with
  | nil => simp [dedupFstAux] at hu
  | cons t rest ih =>
    unfold dedupFstAux at hu
    by_cases ht : t.1 ∈ seen
    · simp only [ht, ↓reduceIte] at hu
      exact ⟨List.mem_cons_of_mem _ (ih seen hu).1, (ih seen hu).2⟩
    · simp only [ht, ↓reduceIte, List.mem_cons] at hu
      rcases hu with rfl | hr
      · exact ⟨List.mem_cons_self .., ht⟩
      · have h := ih (insert t.1 seen) hr
        exact ⟨List.mem_cons_of_mem _ h.1, fun hmem => h.2 (Finset.mem_insert_of_mem hmem)⟩

/-- Every entry kept by `dedupFst` belongs to the input list. -/
theorem dedupFst_mem {X : Type*} [DecidableEq X] {α : Type*} {l : List (X × α)}
    {u : X × α} (hu : u ∈ dedupFst l) : u ∈ l :=
  (dedupFstAux_mem ∅ l hu).1

private theorem dedupFstAux_nodup {X : Type*} [DecidableEq X] {α : Type*} (seen : Finset X)
    (l : List (X × α)) : ((dedupFstAux seen l).map Prod.fst).Nodup := by
  induction l generalizing seen with
  | nil => simp [dedupFstAux]
  | cons t rest ih =>
    unfold dedupFstAux
    by_cases ht : t.1 ∈ seen
    · simp only [ht, ↓reduceIte]; exact ih seen
    · simp only [ht, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih (insert t.1 seen)⟩
      rcases List.mem_map.mp h with ⟨u, hu, heq⟩
      exact (dedupFstAux_mem (insert t.1 seen) rest hu).2 (heq ▸ Finset.mem_insert_self t.1 seen)

/-- `dedupFst` yields duplicate-free coordinates. -/
theorem dedupFst_nodup {X : Type*} [DecidableEq X] {α : Type*} (l : List (X × α)) :
    ((dedupFst l).map Prod.fst).Nodup :=
  dedupFstAux_nodup ∅ l

private theorem dedupFstAux_length_le {X : Type*} [DecidableEq X] {α : Type*} (seen : Finset X)
    (l : List (X × α)) : (dedupFstAux seen l).length ≤ l.length := by
  induction l generalizing seen with
  | nil => simp [dedupFstAux]
  | cons t rest ih =>
    unfold dedupFstAux; simp only [List.length_cons]
    split_ifs
    · exact (ih seen).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih (insert t.1 seen))

/-- `dedupFst` never increases list length. -/
theorem dedupFst_length_le {X : Type*} [DecidableEq X] {α : Type*} (l : List (X × α)) :
    (dedupFst l).length ≤ l.length :=
  dedupFstAux_length_le ∅ l

private theorem firstMatchVec_dedupFstAux {X : Type*} [DecidableEq X] {m : ℕ}
    (seen : Finset X) (l : List (X × Finset (BitVec m) × BitVec m))
    (dflt : BitVec m) (D : DB X m) (S : Finset (BitVec m))
    (hS : ∀ t ∈ l, t.2.1 = S)
    (hseen : ∀ x ∈ seen, match D x with | none => True | some y => y ∉ S) :
    firstMatchVec (dedupFstAux seen l) dflt D = firstMatchVec l dflt D := by
  induction l generalizing seen with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨x, tS, v⟩
    have htS : tS = S := hS (x, tS, v) (List.mem_cons_self ..)
    have hrS : ∀ u ∈ rest, u.2.1 = S := fun u hu => hS u (List.mem_cons_of_mem _ hu)
    subst htS
    unfold dedupFstAux
    by_cases hx : x ∈ seen
    · simp only [hx, ↓reduceIte, ih seen hrS hseen]
      have hmiss := hseen x hx
      cases hDx : D x with
      | none => dsimp only [firstMatchVec]; rw [hDx]
      | some y => rw [hDx] at hmiss; dsimp only [firstMatchVec]; simp [hDx, hmiss]
    · simp only [hx, ↓reduceIte]
      cases hDx : D x with
      | none =>
        dsimp only [firstMatchVec]; rw [hDx]
        exact ih (insert x seen) hrS fun x' hx' => by
          rcases Finset.mem_insert.mp hx' with rfl | hmem
          · simp [hDx]
          · exact hseen x' hmem
      | some y =>
        dsimp only [firstMatchVec]; rw [hDx]
        by_cases hy : y ∈ tS
        · simp [hy]
        · simp only [hy, ↓reduceIte]
          exact ih (insert x seen) hrS fun x' hx' => by
            rcases Finset.mem_insert.mp hx' with rfl | hmem
            · simp [hDx, hy]
            · exact hseen x' hmem

/-- When all slots share the same subset `S`, `dedupFst` preserves `firstMatchVec` identically. -/
theorem firstMatchVec_dedupFst {X : Type*} [DecidableEq X] {m : ℕ}
    (l : List (X × Finset (BitVec m) × BitVec m)) (dflt : BitVec m) (D : DB X m)
    (S : Finset (BitVec m)) (hS : ∀ t ∈ l, t.2.1 = S) :
    firstMatchVec (dedupFst l) dflt D = firstMatchVec l dflt D :=
  firstMatchVec_dedupFstAux ∅ l dflt D S hS (by simp)

/-- **Pair-collision bound from a compressed database collision bound.**
For any state `φ` of norm `≤ 1` with `‖dbCollisionProj φ‖^2 ≤ B`, the probability that
`decompAllLift m φ` exhibits any of `N` pairwise distinct `(c₁ k z, c₂ k z)` collisions is at most
`2 * B + 144 * N / 2^m`. -/
private theorem pair_coll_of_dbColl_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m N : ℕ} (c₁ c₂ : Fin N → Z → X) (φ : QState (X × BitVec m × Z × DB X m))
    {B : ℝ} (hnorm : ‖φ‖ ^ 2 ≤ 1) (hcoll : ‖dbCollisionProj φ‖ ^ 2 ≤ B) :
    let S : Set (X × BitVec m × Z × DB X m) :=
      {p | ∃ k : Fin N, c₁ k p.2.2.1 ≠ c₂ k p.2.2.1 ∧
        ∃ v : BitVec m, p.2.2.2 (c₁ k p.2.2.1) = some v ∧ p.2.2.2 (c₂ k p.2.2.1) = some v}
    letI : DecidablePred (· ∈ S) := fun _ => Classical.propDecidable _
    measProb (coordProj S) (decompAllLift m φ) ≤
      2 * B + 144 * (N : ℝ) / (2 ^ m : ℝ) := by
  intro S
  let PairBad (k : Fin N) (z : Z) (D : DB X m) : Prop :=
    c₁ k z ≠ c₂ k z ∧ ∃ v : BitVec m, D (c₁ k z) = some v ∧ D (c₂ k z) = some v
  let PkSet (k : Fin N) : Set (X × BitVec m × Z × DB X m) := {p | PairBad k p.2.2.1 p.2.2.2}
  let _ : ∀ k, DecidablePred (· ∈ PkSet k) := fun _ _ => Classical.propDecidable _
  set φc := dbCollisionProj φ
  set ψ0 := φ - φc
  have hpy : ‖φ‖ ^ 2 = ‖φc‖ ^ 2 + ‖ψ0‖ ^ 2 :=
    (dbCollisionProj_isProj (X := X) (Z := Z) (m := m)).pythagoras φ
  have hψ0_le : ‖ψ0‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖φc‖]
  have hdeq : decompAllLift m φ = decompAllLift m φc + decompAllLift m ψ0 := by
    rw [← map_add, show φc + ψ0 = φ by simp [ψ0]]
  have htri : ‖coordProj S (decompAllLift m φ)‖ ^ 2 ≤
      2 * ‖coordProj S (decompAllLift m φc)‖ ^ 2 + 2 * ‖coordProj S (decompAllLift m ψ0)‖ ^ 2 := by
    rw [hdeq, map_add]
    have h := norm_add_le (coordProj S (decompAllLift m φc)) (coordProj S (decompAllLift m ψ0))
    have h2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 :=
      fun a b _ _ => by nlinarith [sq_nonneg (a - b)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (h2 _ _ (norm_nonneg _) (norm_nonneg _))
  have hpart1 : ‖coordProj S (decompAllLift m φc)‖ ^ 2 ≤ B :=
    ((coordProj_isProj S).norm_sq_le _).trans <|
      ((decompAllLift_isUnitary m).norm_sq_eq φc).le.trans hcoll
  have hpair : ∀ k : Fin N,
      ‖coordProj (PkSet k) (decompAllLift m ψ0)‖ ^ 2 ≤ 72 / (2 ^ m : ℝ) := fun k => by
    let Act := {a : X × BitVec m × Z // c₁ k a.2.2 ≠ c₂ k a.2.2}
    let ψk : QState (Act × DB X m) :=
      WithLp.toLp 2 fun p => ψ0 (p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.2)
    have hψk_norm : ‖ψk‖ ^ 2 ≤ ‖ψ0‖ ^ 2 := by
      rw [QState.norm_sq_eq, QState.norm_sq_eq, Fintype.sum_prod_type]
      have hrhs : ∑ p : X × BitVec m × Z × DB X m, ‖ψ0 p‖ ^ 2 =
          ∑ a : X × BitVec m × Z, ∑ D : DB X m, ‖ψ0 (a.1, a.2.1, a.2.2, D)‖ ^ 2 := by
        let e : (X × BitVec m × Z × DB X m) ≃ (X × BitVec m × Z) × DB X m :=
          { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
            invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
        exact (Fintype.sum_equiv e _ _ fun ⟨_, _, _, _⟩ => rfl).trans
          (Fintype.sum_prod_type fun q : (X × BitVec m × Z) × DB X m => ‖ψ0 (q.1.1, q.1.2.1, q.1.2.2, q.2)‖ ^ 2)
      rw [hrhs]
      calc ∑ a : Act, ∑ D : DB X m, ‖ψk (a, D)‖ ^ 2
          = ∑ a ∈ Finset.univ.filter (fun a : X × BitVec m × Z => c₁ k a.2.2 ≠ c₂ k a.2.2),
              ∑ D : DB X m, ‖ψ0 (a.1, a.2.1, a.2.2, D)‖ ^ 2 :=
            Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
        _ ≤ ∑ a : X × BitVec m × Z, ∑ D : DB X m, ‖ψ0 (a.1, a.2.1, a.2.2, D)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbound := norm_sq_eq_pair_decompAllOnDB_le (A := Act) (X := X) (m := m)
      (fun a => c₁ k a.1.2.2) (fun a => c₂ k a.1.2.2) (fun a => a.2) ψk
    let PeqSet : Set (Act × DB X m) :=
      {q | ∃ v : BitVec m, q.2 (c₁ k q.1.1.2.2) = some v ∧ q.2 (c₂ k q.1.1.2.2) = some v}
    let _ : DecidablePred (· ∈ PeqSet) := fun _ => Classical.propDecidable _
    have hzero : ‖coordProj PeqSet ψk‖ ^ 2 = 0 := by
      rw [QState.norm_sq_eq]
      refine Finset.sum_eq_zero fun ⟨⟨⟨x, y, z⟩, ha⟩, D⟩ _ => ?_
      rw [coordProj_apply]
      by_cases h : ∃ v : BitVec m, D (c₁ k z) = some v ∧ D (c₂ k z) = some v
      · have hcol : dbHasCollision D := by
          rcases h with ⟨v, h1, h2⟩; exact ⟨c₁ k z, c₂ k z, ha, v, h1, h2⟩
        have hψ0_0 : ψ0 (x, y, z, D) = 0 := by
          change φ (x, y, z, D) - dbCollisionProj φ (x, y, z, D) = 0
          simp [dbCollisionProj, dbPropProj, coordProj_apply, hcol]
        rw [ite_eq_left (show (⟨⟨x, y, z⟩, ha⟩, D) ∈ PeqSet from h)]; simp [ψk, hψ0_0]
      · rw [ite_eq_right (show (⟨⟨x, y, z⟩, ha⟩, D) ∉ PeqSet from h), norm_zero,
            zero_pow (by norm_num : 2 ≠ 0)]
    have hlhs : ‖coordProj (PkSet k) (decompAllLift m ψ0)‖ ^ 2 =
        ‖coordProj PeqSet (decompAllOnDB m ψk)‖ ^ 2 := by
      rw [QState.norm_sq_eq, QState.norm_sq_eq]
      have hl : ∑ p : X × BitVec m × Z × DB X m, ‖coordProj (PkSet k) (decompAllLift m ψ0) p‖ ^ 2 =
          ∑ a : X × BitVec m × Z, ∑ D : DB X m,
            ‖coordProj (PkSet k) (decompAllLift m ψ0) (a.1, a.2.1, a.2.2, D)‖ ^ 2 := by
        let e : (X × BitVec m × Z × DB X m) ≃ (X × BitVec m × Z) × DB X m :=
          { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
            invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
        exact (Fintype.sum_equiv e _ _ fun ⟨_, _, _, _⟩ => rfl).trans
          (Fintype.sum_prod_type fun q : (X × BitVec m × Z) × DB X m =>
            ‖coordProj (PkSet k) (decompAllLift m ψ0) (q.1.1, q.1.2.1, q.1.2.2, q.2)‖ ^ 2)
      rw [hl]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : X × BitVec m × Z => c₁ k a.2.2 ≠ c₂ k a.2.2)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : X × BitVec m × Z => ¬ c₁ k a.2.2 ≠ c₂ k a.2.2),
          ∑ D : DB X m, ‖coordProj (PkSet k) (decompAllLift m ψ0) (a.1, a.2.1, a.2.2, D)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun D _ => by
          have hna := (Finset.mem_filter.mp ha).2
          rw [coordProj_apply,
            ite_eq_right (show (a.1, a.2.1, a.2.2, D) ∉ PkSet k from fun hp => hna hp.1),
            norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨a, ha⟩ _ => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
        (fun a ha => Finset.sum_congr rfl fun D _ => by
          have hna := (Finset.mem_filter.mp ha).2
          have hd : decompAllLift m ψ0 (a.1, a.2.1, a.2.2, D) =
              decompAllOnDB m ψk (⟨a, hna⟩, D) := by
            rw [decompAllLift_apply, decompAllOnDB_apply]
          rw [coordProj_apply, coordProj_apply]
          by_cases he : ∃ v : BitVec m, D (c₁ k a.2.2) = some v ∧ D (c₂ k a.2.2) = some v
          · rw [ite_eq_left (show (a.1, a.2.1, a.2.2, D) ∈ PkSet k from ⟨hna, he⟩),
                ite_eq_left (show (⟨a, hna⟩, D) ∈ PeqSet from he), hd]
          · rw [ite_eq_right (show (a.1, a.2.1, a.2.2, D) ∉ PkSet k from fun hp => he hp.2),
                ite_eq_right (show (⟨a, hna⟩, D) ∉ PeqSet from he)])
    rw [hlhs]
    have hb_eq : ‖coordProj PeqSet (decompAllOnDB m ψk)‖ ^ 2 ≤
        2 * ‖coordProj PeqSet ψk‖ ^ 2 + (72 / (2 ^ m : ℝ)) * ‖ψk‖ ^ 2 := by
      have heq_p : ∀ (ξ : QState (Act × DB X m)) (d₁ d₂ : DecidablePred (· ∈ PeqSet)),
          ‖@coordProj _ PeqSet d₁ ξ‖ ^ 2 = ‖@coordProj _ PeqSet d₂ ξ‖ ^ 2 :=
        fun ξ d₁ d₂ => congrArg (‖·‖ ^ 2) (by
          ext q; rw [coordProj_apply, coordProj_apply]
          by_cases hq : q ∈ PeqSet <;> simp [hq])
      dsimp only at hbound
      exact (heq_p _ _ _).le.trans (hbound.trans (by rw [heq_p _ _ _]))
    calc _ ≤ 2 * 0 + (72 / (2 ^ m : ℝ)) * ‖ψk‖ ^ 2 := by linarith [hb_eq, hzero]
      _ ≤ (72 / (2 ^ m : ℝ)) * 1 := by
          have := mul_le_mul_of_nonneg_left (hψk_norm.trans hψ0_le)
            (by positivity : (0 : ℝ) ≤ 72 / (2 ^ m : ℝ))
          linarith
      _ = 72 / (2 ^ m : ℝ) := mul_one _
  have hpart2 : ‖coordProj S (decompAllLift m ψ0)‖ ^ 2 ≤ 72 * (N : ℝ) / (2 ^ m : ℝ) := by
    have hunion : ‖coordProj S (decompAllLift m ψ0)‖ ^ 2 ≤
        ∑ k : Fin N, ‖coordProj (PkSet k) (decompAllLift m ψ0)‖ ^ 2 := by
      simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [coordProj_apply]
      by_cases hb : ∃ k : Fin N, PairBad k p.2.2.1 p.2.2.2
      · rcases hb with ⟨k₀, hk₀⟩
        have hle := Finset.single_le_sum
          (f := fun k : Fin N => ‖coordProj (PkSet k) (decompAllLift m ψ0) p‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
        rw [ite_eq_left (show p ∈ S from ⟨k₀, hk₀⟩)]
        exact (le_of_eq (by rw [coordProj_apply, ite_eq_left (show p ∈ PkSet k₀ from hk₀)])).trans hle
      · rw [ite_eq_right (show p ∉ S from hb), norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hunion.trans <| (Finset.sum_le_sum fun k _ => hpair k).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  unfold measProb
  have hbound_all : ‖coordProj S (decompAllLift m φ)‖ ^ 2 ≤ 2 * B + 144 * (N : ℝ) / (2 ^ m : ℝ) :=
    (htri.trans (add_le_add (mul_le_mul_of_nonneg_left hpart1 (by norm_num))
      (mul_le_mul_of_nonneg_left hpart2 (by norm_num)))).trans_eq (by ring)
  convert hbound_all

/-- Orthogonal projector onto collision-free compressed databases `I - dbCollisionProj`. -/
def dbNoCollProj {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ} :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  LinearMap.id - dbCollisionProj

/-- `dbNoCollProj` is an orthogonal projector. -/
theorem dbNoCollProj_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ} :
    IsProj (dbNoCollProj (X := X) (Z := Z) (m := m)) := by
  have hp := dbCollisionProj_isProj (X := X) (Z := Z) (m := m)
  refine ⟨LinearMap.ext fun φ => by
      change (φ - dbCollisionProj φ) - dbCollisionProj (φ - dbCollisionProj φ) =
        φ - dbCollisionProj φ
      rw [map_sub, hp.idem, sub_self, sub_zero],
    fun φ ψ => by
      change ⟪φ - dbCollisionProj φ, ψ⟫_ℂ = ⟪φ, ψ - dbCollisionProj ψ⟫_ℂ
      rw [inner_sub_left, inner_sub_right, hp.selfAdjoint]⟩

/-- `dbNoCollProj` is a contraction (`‖dbNoCollProj φ‖ ≤ ‖φ‖`). -/
theorem norm_dbNoCollProj_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (φ : QState (X × BitVec m × Z × DB X m)) : ‖dbNoCollProj φ‖ ≤ ‖φ‖ :=
  (dbNoCollProj_isProj.norm_le φ)

/-- `dbNoCollProj` preserves `dbSupportLe k`. -/
theorem dbNoCollProj_dbSupportLe {X Z : Type*} [Fintype X] [DecidableEq X] {m k : ℕ}
    {φ : QState (X × BitVec m × Z × DB X m)} (hφ : dbSupportLe k φ) :
    dbSupportLe k (dbNoCollProj φ) := fun x y z D hgt => by
  change φ (x, y, z, D) - dbCollisionProj φ (x, y, z, D) = 0
  rw [hφ x y z D hgt]; simp [dbCollisionProj, dbPropProj, coordProj_apply, hφ x y z D hgt]

/-- `dbNoCollProj` annihilates `dbCollisionProj`. -/
theorem dbCollisionProj_dbNoCollProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (φ : QState (X × BitVec m × Z × DB X m)) :
    dbCollisionProj (dbNoCollProj φ) = 0 := by
  change dbCollisionProj (φ - dbCollisionProj φ) = 0
  rw [map_sub, (dbCollisionProj_isProj (X := X) (Z := Z) (m := m)).idem, sub_self]

/-- On a collision-free state supported on databases of size `≤ k`, applying `dbNoCollProj` after
`compO m` disturbs the state by at most `2√2 * √(k / 2^m) * ‖φ‖`. -/
theorem norm_dbNoCollProj_compO_sub_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m k : ℕ} {φ : QState (X × BitVec m × Z × DB X m)}
    (hsupp : dbSupportLe k φ) (hnc : dbCollisionProj φ = 0) :
    ‖dbNoCollProj (compO m φ) - compO m φ‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ := by
  have heq : dbNoCollProj (compO m φ) - compO m φ =
      -(dbCollisionProj (compO m φ) - compO m (dbCollisionProj φ)) := by
    change (compO m φ - dbCollisionProj (compO m φ)) - compO m φ = _
    rw [hnc, map_zero, sub_zero]; abel
  rw [heq, norm_neg]
  exact commutator_collision_bound hsupp

/-- Any operator that leaves the `DB X m` component unchanged commutes with `dbCollisionProj` and
`dbNoCollProj`, and preserves `dbSupportLe k`. -/
private theorem dbFixed_comm {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (U : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
    (hfix : ∀ (P : DB X m → Prop) [DecidablePred P] φ,
      U (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then U φ t else 0) :
    (∀ φ, U (dbCollisionProj φ) = dbCollisionProj (U φ)) ∧
    (∀ φ, U (dbNoCollProj φ) = dbNoCollProj (U φ)) ∧
    (∀ {k : ℕ} {φ}, dbSupportLe k φ → dbSupportLe k (U φ)) := by
  have hc : ∀ φ, U (dbCollisionProj φ) = dbCollisionProj (U φ) := fun φ => by
    exact hfix dbHasCollision φ
  refine ⟨hc, fun φ => by
      change U (φ - dbCollisionProj φ) = U φ - dbCollisionProj (U φ); rw [map_sub, hc],
    fun {k φ} hφ => ?_⟩
  let _ : DecidablePred (fun D : DB X m => k < dbSize D) := fun _ => Classical.propDecidable _
  have h0 : (WithLp.toLp 2 fun t : X × BitVec m × Z × DB X m =>
      if k < dbSize t.2.2.2 then φ t else 0) = 0 := by
    ext ⟨x, y, z, D⟩
    by_cases h : k < dbSize D
    · simp only [h, ↓reduceIte]; exact hφ x y z D h
    · simp only [h, ↓reduceIte]; rfl
  have h1 := hfix (fun D => k < dbSize D) φ
  rw [h0, map_zero] at h1
  intro x y z D hgt
  have := congrArg (fun ξ : QState _ => ξ (x, y, z, D)) h1.symm
  simpa [hgt] using this

/-! ### Generic `D_ct`-purified evolution over an arbitrary `Z` register -/

/-- Generic `D_ct`-purified state evolution over an interactive schedule `sched`, applying
`ctOp` on `.H_ct`, `hssOp` on `.H_ss`, `otherOp j` on the remaining five oracles, `ctrlOp r k`
between oracle calls, and `recOp r` between rounds. -/
def ctBlockOpAux {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m qD : ℕ}
    (sched : Fin (qD + 1) → List XiphosOracleId)
    (ctrlOp : (r : Fin (qD + 1)) → Fin ((sched r).length + 1) →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (otherOp : XiphosOracleId →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (ctOp hssOp :
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (r : Fin (qD + 1)) : (n : ℕ) → n ≤ (sched r).length →
    QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m)
  | 0, _ => ctrlOp r ⟨0, Nat.zero_lt_succ _⟩
  | n + 1, hn =>
    let o := match (sched r)[n] with
      | .H_ct => ctOp
      | .H_ss => hssOp
      | j => otherOp j
    (ctrlOp r ⟨n + 1, Nat.lt_succ_of_le hn⟩).comp
      (o.comp (ctBlockOpAux sched ctrlOp otherOp ctOp hssOp r n (Nat.le_of_succ_le hn)))

/-- Round-by-round generic `D_ct`-purified state recursion. -/
def ctStateAtAux {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m qD : ℕ}
    (sched : Fin (qD + 1) → List XiphosOracleId)
    (ctrlOp : (r : Fin (qD + 1)) → Fin ((sched r).length + 1) →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (otherOp : XiphosOracleId →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (ctOp hssOp :
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (recOp : Fin qD →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (init : QState (Ct × BitVec m × Z × DB Ct m)) :
    (r : ℕ) → r ≤ qD → QState (Ct × BitVec m × Z × DB Ct m)
  | 0, _ => ctBlockOpAux sched ctrlOp otherOp ctOp hssOp ⟨0, Nat.zero_lt_succ qD⟩
      (sched ⟨0, Nat.zero_lt_succ qD⟩).length (le_refl _) init
  | r + 1, hr => ctBlockOpAux sched ctrlOp otherOp ctOp hssOp ⟨r + 1, Nat.lt_succ_of_le hr⟩
      (sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).length (le_refl _)
      (recOp ⟨r, hr⟩ (ctStateAtAux sched ctrlOp otherOp ctOp hssOp recOp init r (Nat.le_of_succ_le hr)))

/-- Helper counting occurrences of `oid` in the first `n` elements of `sched r`. -/
private def prefixCount (sched : List XiphosOracleId) (oid : XiphosOracleId) (n : ℕ) : ℕ :=
  (sched.take n).count oid

private theorem prefixCount_zero (s : List XiphosOracleId) (oid : XiphosOracleId) :
    prefixCount s oid 0 = 0 := rfl

private theorem prefixCount_succ (s : List XiphosOracleId) (oid : XiphosOracleId)
    {n : ℕ} (hn : n < s.length) :
    prefixCount s oid (n + 1) = prefixCount s oid n + if s[n] = oid then 1 else 0 := by
  unfold prefixCount
  rw [List.take_succ_eq_append_getElem hn, List.count_append, List.count_singleton]
  by_cases h : s[n] = oid <;> simp [h]

private theorem prefixCount_length (s : List XiphosOracleId) (oid : XiphosOracleId) :
    prefixCount s oid s.length = s.count oid := by
  unfold prefixCount; simp

/-- Prefix count of `oid` across rounds `0..r-1`. -/
private def roundCount {qD : ℕ} (sched : Fin (qD + 1) → List XiphosOracleId)
    (oid : XiphosOracleId) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (qD + 1) => i.val < r), (sched i).count oid

private theorem roundCount_zero {qD : ℕ} (sched : Fin (qD + 1) → List XiphosOracleId)
    (oid : XiphosOracleId) : roundCount sched oid 0 = 0 := by
  simp [roundCount]

private theorem roundCount_succ {qD : ℕ} (sched : Fin (qD + 1) → List XiphosOracleId)
    (oid : XiphosOracleId) {r : ℕ} (hr : r ≤ qD) :
    roundCount sched oid (r + 1) =
      roundCount sched oid r + (sched ⟨r, Nat.lt_succ_of_le hr⟩).count oid := by
  unfold roundCount
  rw [show Finset.univ.filter (fun i : Fin (qD + 1) => i.val < r + 1) =
      insert ⟨r, Nat.lt_succ_of_le hr⟩ (Finset.univ.filter fun i : Fin (qD + 1) => i.val < r) by
    ext i; simp [Fin.ext_iff]; omega,
    Finset.sum_insert (by simp), add_comm]

private theorem roundCount_last {qD : ℕ} (sched : Fin (qD + 1) → List XiphosOracleId)
    (oid : XiphosOracleId) :
    roundCount sched oid (qD + 1) = totalQueryCount sched oid := by
  unfold roundCount totalQueryCount
  rw [show Finset.univ.filter (fun i : Fin (qD + 1) => i.val < qD + 1) = Finset.univ by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt]

/-- Every contraction along `ctStateAtAux` preserves `‖ψ‖ ≤ 1` when `‖init‖ ≤ 1`. -/
private theorem ctStateAtAux_norm_le {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z]
    {m qD : ℕ} (sched : Fin (qD + 1) → List XiphosOracleId)
    (ctrlOp : (r : Fin (qD + 1)) → Fin ((sched r).length + 1) →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (otherOp : XiphosOracleId →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (ctOp hssOp :
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (recOp : Fin qD →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (hctrl : ∀ r k φ, ‖ctrlOp r k φ‖ ≤ ‖φ‖)
    (hother : ∀ j φ, ‖otherOp j φ‖ ≤ ‖φ‖)
    (hct : ∀ φ, ‖ctOp φ‖ ≤ ‖φ‖) (hhss : ∀ φ, ‖hssOp φ‖ ≤ ‖φ‖)
    (hrec : ∀ r φ, ‖recOp r φ‖ ≤ ‖φ‖) :
    (∀ r n hn ψ, ‖ctBlockOpAux sched ctrlOp otherOp ctOp hssOp r n hn ψ‖ ≤ ‖ψ‖) ∧
    (∀ init r hr, ‖ctStateAtAux sched ctrlOp otherOp ctOp hssOp recOp init r hr‖ ≤ ‖init‖) := by
  have hblk : ∀ r n hn ψ, ‖ctBlockOpAux sched ctrlOp otherOp ctOp hssOp r n hn ψ‖ ≤ ‖ψ‖ := by
    intro r n; induction n with
    | zero => intro _ ψ; exact hctrl r _ ψ
    | succ n ih =>
      intro hn ψ; simp only [ctBlockOpAux, LinearMap.comp_apply]
      refine (hctrl r _ _).trans ?_
      have ho : ∀ φ, ‖(match (sched r)[n] with | .H_ct => ctOp | .H_ss => hssOp | j => otherOp j) φ‖ ≤ ‖φ‖ :=
        fun φ => by cases (sched r)[n] <;> first | exact hct φ | exact hhss φ | exact hother _ φ
      exact (ho _).trans (ih (Nat.le_of_succ_le hn) ψ)
  refine ⟨hblk, fun init r => ?_⟩
  induction r with
  | zero => intro _; exact hblk _ _ _ init
  | succ r ih =>
    intro hr; dsimp only [ctStateAtAux]
    exact (hblk _ _ _ _).trans ((hrec ⟨r, hr⟩ _).trans (ih (Nat.le_of_succ_le hr)))

/-- Norm-distance telescoping for swapping `hssOp` inside `ctStateAtAux`. -/
private theorem ctStateAtAux_swap_hss_norm_le {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct]
    [Fintype Z] {m qD : ℕ} (sched : Fin (qD + 1) → List XiphosOracleId)
    (ctrlOp : (r : Fin (qD + 1)) → Fin ((sched r).length + 1) →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (otherOp : XiphosOracleId →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (ctOp hss₁ hss₂ :
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (recOp : Fin qD →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (hctrl : ∀ r k φ, ‖ctrlOp r k φ‖ ≤ ‖φ‖)
    (hother : ∀ j φ, ‖otherOp j φ‖ ≤ ‖φ‖)
    (hct : ∀ φ, ‖ctOp φ‖ ≤ ‖φ‖) (hh₁ : ∀ φ, ‖hss₁ φ‖ ≤ ‖φ‖) (hh₂ : ∀ φ, ‖hss₂ φ‖ ≤ ‖φ‖)
    (hrec : ∀ r φ, ‖recOp r φ‖ ≤ ‖φ‖)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ φ, ‖hss₁ φ - hss₂ φ‖ ≤ ε * ‖φ‖)
    (init : QState (Ct × BitVec m × Z × DB Ct m)) :
    ‖ctStateAtAux sched ctrlOp otherOp ctOp hss₁ recOp init qD (le_refl qD) -
      ctStateAtAux sched ctrlOp otherOp ctOp hss₂ recOp init qD (le_refl qD)‖ ≤
      (totalQueryCount sched .H_ss : ℝ) * ε * ‖init‖ := by
  have hblk_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctOp hss₁ recOp
    hctrl hother hct hh₁ hrec).1
  have hblk_n2 := (ctStateAtAux_norm_le sched ctrlOp otherOp ctOp hss₂ recOp
    hctrl hother hct hh₂ hrec).1
  have hblk_d : ∀ r n hn ψ₁ ψ₂,
      ‖ctBlockOpAux sched ctrlOp otherOp ctOp hss₁ r n hn ψ₁ -
        ctBlockOpAux sched ctrlOp otherOp ctOp hss₂ r n hn ψ₂‖ ≤
      ‖ψ₁ - ψ₂‖ + (prefixCount (sched r) .H_ss n : ℝ) * ε * ‖ψ₁‖ := by
    intro r n; induction n with
    | zero => intro _ ψ₁ ψ₂; simp only [ctBlockOpAux, prefixCount_zero, Nat.cast_zero, zero_mul, add_zero]
              rw [← map_sub]; exact hctrl r _ _
    | succ n ih =>
      intro hn ψ₁ ψ₂
      simp only [ctBlockOpAux, LinearMap.comp_apply, ← map_sub]
      refine (hctrl r _ _).trans ?_
      set φ₁ := ctBlockOpAux sched ctrlOp otherOp ctOp hss₁ r n (Nat.le_of_succ_le hn) ψ₁
      set φ₂ := ctBlockOpAux sched ctrlOp otherOp ctOp hss₂ r n (Nat.le_of_succ_le hn) ψ₂
      have hih := ih (Nat.le_of_succ_le hn) ψ₁ ψ₂
      rw [prefixCount_succ (sched r) .H_ss hn, Nat.cast_add]
      cases hoid : (sched r)[n] with
      | H_ss =>
        simp only [↓reduceIte, Nat.cast_one]
        calc ‖hss₁ φ₁ - hss₂ φ₂‖
            = ‖(hss₁ φ₁ - hss₂ φ₁) + hss₂ (φ₁ - φ₂)‖ := by rw [map_sub]; congr 1; abel
          _ ≤ ‖hss₁ φ₁ - hss₂ φ₁‖ + ‖hss₂ (φ₁ - φ₂)‖ := norm_add_le _ _
          _ ≤ ε * ‖φ₁‖ + ‖φ₁ - φ₂‖ := add_le_add (hdiff φ₁) (hh₂ _)
          _ ≤ ε * ‖ψ₁‖ + (‖ψ₁ - ψ₂‖ + (prefixCount (sched r) .H_ss n : ℝ) * ε * ‖ψ₁‖) := by
              have h1 : ε * ‖φ₁‖ ≤ ε * ‖ψ₁‖ := mul_le_mul_of_nonneg_left (hblk_n r n _ ψ₁) hε
              linarith
          _ = _ := by ring
      | H_ct =>
        simp only [reduceCtorEq, ↓reduceIte, Nat.cast_zero, add_zero]
        rw [← map_sub]; exact (hct _).trans hih
      | H_div | H_fb | H_pk | H_FO | H_KDF =>
        simp only [reduceCtorEq, ↓reduceIte, Nat.cast_zero, add_zero]
        rw [← map_sub]; exact (hother _ _).trans hih
  have hst_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctOp hss₁ recOp
    hctrl hother hct hh₁ hrec).2
  have hst_d : ∀ r (hr : r ≤ qD),
      ‖ctStateAtAux sched ctrlOp otherOp ctOp hss₁ recOp init r hr -
        ctStateAtAux sched ctrlOp otherOp ctOp hss₂ recOp init r hr‖ ≤
      (roundCount sched .H_ss (r + 1) : ℝ) * ε * ‖init‖ := by
    intro r; induction r with
    | zero =>
      intro _; dsimp only [ctStateAtAux]
      have h := hblk_d ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) init init
      have h0 : ‖init - init‖ = 0 := by rw [sub_self, norm_zero]
      rw [h0, zero_add, prefixCount_length] at h
      rw [roundCount_succ _ _ (Nat.zero_le qD), roundCount_zero, zero_add]
      exact h
    | succ r ih =>
      intro hr; dsimp only [ctStateAtAux]
      have h1 := hblk_d ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
        (recOp ⟨r, hr⟩ (ctStateAtAux sched ctrlOp otherOp ctOp hss₁ recOp init r (Nat.le_of_succ_le hr)))
        (recOp ⟨r, hr⟩ (ctStateAtAux sched ctrlOp otherOp ctOp hss₂ recOp init r (Nat.le_of_succ_le hr)))
      rw [prefixCount_length, ← map_sub] at h1
      have h2 := (hrec ⟨r, hr⟩ _).trans (ih (Nat.le_of_succ_le hr))
      have h3 : ‖recOp ⟨r, hr⟩ (ctStateAtAux sched ctrlOp otherOp ctOp hss₁ recOp init r
            (Nat.le_of_succ_le hr))‖ ≤ ‖init‖ :=
        (hrec ⟨r, hr⟩ _).trans (hst_n init r (Nat.le_of_succ_le hr))
      have hmul := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ ((sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count .H_ss : ℝ) * ε by positivity)
      rw [roundCount_succ _ _ hr, Nat.cast_add]; linarith
  have h := hst_d qD (le_refl qD)
  rwa [roundCount_last] at h

/-- Combined support, collision, and `dbNoCollProj`-insertion bound for any `ctStateAtAux`
whose non-`.H_ct` operators preserve `DB Ct m` and whose `.H_ct` operator is `compO m` (conjugated
by any `DB Ct m`-preserving unitary `route`). -/
private theorem ctStateAtAux_coll_and_noColl_le {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct]
    [Fintype Z] {m qD : ℕ} (sched : Fin (qD + 1) → List XiphosOracleId)
    (ctrlOp : (r : Fin (qD + 1)) → Fin ((sched r).length + 1) →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (otherOp : XiphosOracleId →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (hssOp :
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (recOp : Fin qD →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (hctrl_n : ∀ r k φ, ‖ctrlOp r k φ‖ ≤ ‖φ‖)
    (hother_n : ∀ j φ, ‖otherOp j φ‖ ≤ ‖φ‖)
    (hhss_n : ∀ φ, ‖hssOp φ‖ ≤ ‖φ‖)
    (hrec_n : ∀ r φ, ‖recOp r φ‖ ≤ ‖φ‖)
    (hctrl_fix : ∀ r k (P : DB Ct m → Prop) [DecidablePred P] φ,
      ctrlOp r k (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then ctrlOp r k φ t else 0)
    (hother_fix : ∀ j (P : DB Ct m → Prop) [DecidablePred P] φ,
      otherOp j (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then otherOp j φ t else 0)
    (hhss_fix : ∀ (P : DB Ct m → Prop) [DecidablePred P] φ,
      hssOp (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then hssOp φ t else 0)
    (hrec_fix : ∀ r (P : DB Ct m → Prop) [DecidablePred P] φ,
      recOp r (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then recOp r φ t else 0)
    (route : QState (Ct × BitVec m × Z) →ₗ[ℂ] QState (Ct × BitVec m × Z))
    (hroute : IsUnitary route)
    (init : QState (Ct × BitVec m × Z × DB Ct m))
    (hinit_supp : dbSupportLe 0 init) :
    let qCt := totalQueryCount sched .H_ct
    let rU := liftAdvOp (m := m) route
    let st := ctStateAtAux sched ctrlOp otherOp (rU.comp ((compO m).comp rU)) hssOp recOp init qD (le_refl qD)
    let stNC := ctStateAtAux sched ctrlOp otherOp (rU.comp (dbNoCollProj.comp ((compO m).comp rU))) hssOp recOp
      init qD (le_refl qD)
    ‖dbCollisionProj st‖ ≤ 2 * Real.sqrt 2 * (qCt : ℝ) * Real.sqrt ((qCt : ℝ) / (2 ^ m : ℝ)) * ‖init‖ ∧
    ‖st - stNC‖ ≤ 2 * Real.sqrt 2 * (qCt : ℝ) * Real.sqrt ((qCt : ℝ) / (2 ^ m : ℝ)) * ‖init‖ ∧
    dbCollisionProj stNC = 0 := by
  intro qCt rU st stNC
  let ctU : QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m) :=
    rU.comp ((compO m).comp rU)
  let ctNC : QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m) :=
    rU.comp (dbNoCollProj.comp ((compO m).comp rU))
  have hst_eq : st = ctStateAtAux sched ctrlOp otherOp ctU hssOp recOp init qD (le_refl qD) := rfl
  have hstNC_eq : stNC = ctStateAtAux sched ctrlOp otherOp ctNC hssOp recOp init qD (le_refl qD) := rfl
  rw [hst_eq, hstNC_eq]
  have hrU_n : ∀ φ, ‖rU φ‖ = ‖φ‖ := (liftAdvOp_isUnitary hroute).norm_eq
  have hrU_col : ∀ φ, dbCollisionProj (rU φ) = rU (dbCollisionProj φ) :=
    fun φ => liftAdvOp_comm_dbCollisionProj route φ
  have hrU_nc : ∀ φ, dbCollisionProj φ = 0 → dbCollisionProj (rU φ) = 0 :=
    fun φ h => by rw [hrU_col, h, map_zero]
  have hc_fix := fun r k => dbFixed_comm (ctrlOp r k) (hctrl_fix r k)
  have ho_fix := fun j => dbFixed_comm (otherOp j) (hother_fix j)
  have hs_fix := dbFixed_comm hssOp hhss_fix
  have hr_fix := fun r => dbFixed_comm (recOp r) (hrec_fix r)
  have hct_n : ∀ φ, ‖ctU φ‖ ≤ ‖φ‖ :=
    fun φ => by simp only [ctU, LinearMap.comp_apply, hrU_n, (compO_isUnitary m).norm_eq, le_refl]
  have hctNC_n : ∀ φ, ‖ctNC φ‖ ≤ ‖φ‖ :=
    fun φ => by
      simp only [ctNC, LinearMap.comp_apply, hrU_n]
      exact (norm_dbNoCollProj_le _).trans (by rw [(compO_isUnitary m).norm_eq, hrU_n])
  have hblk_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctU hssOp recOp
    hctrl_n hother_n hct_n hhss_n hrec_n).1
  have hblkNC_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctNC hssOp recOp
    hctrl_n hother_n hctNC_n hhss_n hrec_n).1
  have hstNC_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctNC hssOp recOp
    hctrl_n hother_n hctNC_n hhss_n hrec_n).2
  have hst_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctU hssOp recOp
    hctrl_n hother_n hct_n hhss_n hrec_n).2
  set ε : ℝ := 2 * Real.sqrt 2 * Real.sqrt ((qCt : ℝ) / (2 ^ m : ℝ))
  have hε_nn : 0 ≤ ε := by positivity
  -- Support, collision, and noColl-diff propagation across block `r`, prefix `n`.
  have hblk_inv : ∀ r n hn k ψ ψNC,
      prefixCount (sched r) .H_ct n + k ≤ qCt →
      dbSupportLe k ψ → dbSupportLe k ψNC → dbCollisionProj ψNC = 0 →
      let φ := ctBlockOpAux sched ctrlOp otherOp ctU hssOp r n hn ψ
      let φNC := ctBlockOpAux sched ctrlOp otherOp ctNC hssOp r n hn ψNC
      dbSupportLe (k + prefixCount (sched r) .H_ct n) φ ∧
      dbSupportLe (k + prefixCount (sched r) .H_ct n) φNC ∧
      dbCollisionProj φNC = 0 ∧
      ‖dbCollisionProj φ‖ ≤ ‖dbCollisionProj ψ‖ + (prefixCount (sched r) .H_ct n : ℝ) * ε * ‖ψ‖ ∧
      ‖φ - φNC‖ ≤ ‖ψ - ψNC‖ + (prefixCount (sched r) .H_ct n : ℝ) * ε * ‖ψNC‖ := by
    intro r n; induction n with
    | zero =>
      intro _ k ψ ψNC _ hψ hψNC hnc
      simp only [ctBlockOpAux, prefixCount_zero, add_zero, Nat.cast_zero, zero_mul]
      refine ⟨(hc_fix r _).2.2 hψ, (hc_fix r _).2.2 hψNC,
        by rw [← (hc_fix r _).1, hnc, map_zero],
        by rw [← (hc_fix r _).1]; exact hctrl_n r _ _,
        by rw [← map_sub]; exact hctrl_n r _ _⟩
    | succ n ih =>
      intro hn k ψ ψNC hle hψ hψNC hnc
      have hpc := prefixCount_succ (sched r) .H_ct hn
      have hle_prev : prefixCount (sched r) .H_ct n + k ≤ qCt := by
        rw [hpc] at hle; omega
      obtain ⟨hs1, hs2, hnc', hcol', hdiff'⟩ := ih (Nat.le_of_succ_le hn) k ψ ψNC hle_prev hψ hψNC hnc
      simp only [ctBlockOpAux, LinearMap.comp_apply]
      set φ := ctBlockOpAux sched ctrlOp otherOp ctU hssOp r n (Nat.le_of_succ_le hn) ψ
      set φNC := ctBlockOpAux sched ctrlOp otherOp ctNC hssOp r n (Nat.le_of_succ_le hn) ψNC
      rw [hpc]
      cases hoid : (sched r)[n] with
      | H_ct =>
        simp only [↓reduceIte]
        have hk_le : k + prefixCount (sched r) .H_ct n ≤ qCt := by rw [hpc, hoid] at hle; simp at hle; omega
        have hstep_ε : 2 * Real.sqrt 2 * Real.sqrt (((k + prefixCount (sched r) .H_ct n : ℕ) : ℝ) / (2 ^ m : ℝ)) ≤ ε := by
          dsimp only [ε]; have : ((k + prefixCount (sched r) .H_ct n : ℕ) : ℝ) ≤ qCt := Nat.cast_le.mpr hk_le; gcongr
        have h1_s : dbSupportLe (k + (prefixCount (sched r) .H_ct n + 1))
            (rU (compO m (rU φ))) := by
          have ha := liftAdvOp_dbSupportLe route hs1
          have hb := compO_dbSupportLe ha
          have hc := liftAdvOp_dbSupportLe route hb
          rwa [show k + prefixCount (sched r) .H_ct n + 1 =
            k + (prefixCount (sched r) .H_ct n + 1) by omega] at hc
        have h2_s : dbSupportLe (k + (prefixCount (sched r) .H_ct n + 1))
            (rU (dbNoCollProj (compO m (rU φNC)))) := by
          have ha := liftAdvOp_dbSupportLe route hs2
          have hb := compO_dbSupportLe ha
          have hc := dbNoCollProj_dbSupportLe hb
          have hd := liftAdvOp_dbSupportLe route hc
          rwa [show k + prefixCount (sched r) .H_ct n + 1 =
            k + (prefixCount (sched r) .H_ct n + 1) by omega] at hd
        refine ⟨(hc_fix r _).2.2 h1_s, (hc_fix r _).2.2 h2_s,
          by rw [← (hc_fix r _).1]; dsimp only [ctNC, LinearMap.comp_apply]
             rw [hrU_col, dbCollisionProj_dbNoCollProj, map_zero, map_zero],
          ?_, ?_⟩
        · rw [← (hc_fix r _).1]
          refine (hctrl_n r _ _).trans ?_
          change ‖dbCollisionProj (rU (compO m (rU φ)))‖ ≤ _
          rw [hrU_col, hrU_n]
          have hcom := commutator_collision_bound (liftAdvOp_dbSupportLe route hs1)
          have h1 : ‖dbCollisionProj (compO m (rU φ))‖ ≤ ‖dbCollisionProj φ‖ + ε * ‖φ‖ := by
            have hadd : dbCollisionProj (compO m (rU φ)) =
                compO m (dbCollisionProj (rU φ)) +
                  (dbCollisionProj (compO m (rU φ)) - compO m (dbCollisionProj (rU φ))) := by abel
            have htri := (congrArg (‖·‖) hadd).le.trans (norm_add_le _ _)
            rw [(compO_isUnitary m).norm_eq, hrU_col, hrU_n] at htri
            have hc' := hcom.trans (mul_le_mul_of_nonneg_right hstep_ε (norm_nonneg _))
            rw [hrU_col, hrU_n] at hc'
            exact htri.trans (add_le_add le_rfl hc')
          have h2 : ε * ‖φ‖ ≤ ε * ‖ψ‖ := mul_le_mul_of_nonneg_left (hblk_n r n _ ψ) hε_nn
          exact (h1.trans (add_le_add hcol' h2)).trans_eq (by
            rw [Nat.cast_add, Nat.cast_one]; ring)
        · rw [← map_sub]; refine (hctrl_n r _ _).trans ?_
          have hsub_r : ctU φ - ctNC φNC = rU (compO m (rU φ) - dbNoCollProj (compO m (rU φNC))) := by
            simp only [ctU, ctNC, LinearMap.comp_apply, map_sub]
          rw [hsub_r, hrU_n]
          have hinc := norm_dbNoCollProj_compO_sub_le (liftAdvOp_dbSupportLe route hs2) (hrU_nc φNC hnc')
          have h1 : ‖compO m (rU φ) - dbNoCollProj (compO m (rU φNC))‖ ≤
              ‖φ - φNC‖ + ε * ‖φNC‖ := by
            have hadd : compO m (rU φ) - dbNoCollProj (compO m (rU φNC)) =
                compO m (rU (φ - φNC)) + (compO m (rU φNC) - dbNoCollProj (compO m (rU φNC))) := by
              rw [map_sub, map_sub]; abel
            have htri := (congrArg (‖·‖) hadd).le.trans (norm_add_le _ _)
            rw [(compO_isUnitary m).norm_eq, hrU_n, norm_sub_rev (compO m (rU φNC))] at htri
            have hc' := hinc.trans (mul_le_mul_of_nonneg_right hstep_ε (norm_nonneg _))
            rw [hrU_n] at hc'
            exact htri.trans (add_le_add le_rfl hc')
          have h2 : ε * ‖φNC‖ ≤ ε * ‖ψNC‖ := mul_le_mul_of_nonneg_left (hblkNC_n r n _ ψNC) hε_nn
          exact (h1.trans (add_le_add hdiff' h2)).trans_eq (by
            rw [Nat.cast_add, Nat.cast_one]; ring)
      | H_ss =>
        refine ⟨(hc_fix r _).2.2 (hs_fix.2.2 hs1), (hc_fix r _).2.2 (hs_fix.2.2 hs2),
          by rw [← (hc_fix r _).1, ← hs_fix.1, hnc', map_zero, map_zero],
          by rw [← (hc_fix r _).1, ← hs_fix.1]; exact (hctrl_n r _ _).trans ((hhss_n _).trans hcol'),
          by rw [← map_sub, ← map_sub]; exact (hctrl_n r _ _).trans ((hhss_n _).trans hdiff')⟩
      | H_div | H_fb | H_pk | H_FO | H_KDF =>
        refine ⟨(hc_fix r _).2.2 ((ho_fix _).2.2 hs1), (hc_fix r _).2.2 ((ho_fix _).2.2 hs2),
          by rw [← (hc_fix r _).1, ← (ho_fix _).1, hnc', map_zero, map_zero],
          by rw [← (hc_fix r _).1, ← (ho_fix _).1]; exact (hctrl_n r _ _).trans ((hother_n _ _).trans hcol'),
          by rw [← map_sub, ← map_sub]; exact (hctrl_n r _ _).trans ((hother_n _ _).trans hdiff')⟩
  have hst_inv : ∀ r (hr : r ≤ qD),
      let s := ctStateAtAux sched ctrlOp otherOp ctU hssOp recOp init r hr
      let sNC := ctStateAtAux sched ctrlOp otherOp ctNC hssOp recOp init r hr
      dbSupportLe (roundCount sched .H_ct (r + 1)) s ∧
      dbSupportLe (roundCount sched .H_ct (r + 1)) sNC ∧
      dbCollisionProj sNC = 0 ∧
      ‖dbCollisionProj s‖ ≤ (roundCount sched .H_ct (r + 1) : ℝ) * ε * ‖init‖ ∧
      ‖s - sNC‖ ≤ (roundCount sched .H_ct (r + 1) : ℝ) * ε * ‖init‖ := by
    intro r; induction r with
    | zero =>
      intro _
      have h0_col : ‖dbCollisionProj init‖ = 0 := by
        have hz : dbCollisionProj init = 0 := by
          ext ⟨x, y, z, D⟩
          by_cases hc : dbHasCollision D
          · rcases hc with ⟨x₁, x₂, hne, v, h1, h2⟩
            have hsz : 0 < dbSize D := Finset.card_pos.mpr ⟨x₁, by simp [h1]⟩
            simp [dbCollisionProj, dbPropProj, coordProj_apply, hinit_supp x y z D hsz]
          · simp [dbCollisionProj, dbPropProj, coordProj_apply, hc]
        rw [hz, norm_zero]
      have h0_nc : dbCollisionProj init = 0 := norm_eq_zero.mp h0_col
      have hrc : roundCount sched .H_ct 1 = (sched ⟨0, Nat.zero_lt_succ qD⟩).count .H_ct := by
        rw [roundCount_succ _ _ (Nat.zero_le qD), roundCount_zero, zero_add]
      have hle : prefixCount (sched ⟨0, Nat.zero_lt_succ qD⟩) .H_ct
          (sched ⟨0, Nat.zero_lt_succ qD⟩).length + 0 ≤ qCt := by
        rw [add_zero, prefixCount_length, ← hrc]
        show roundCount sched .H_ct 1 ≤ totalQueryCount sched .H_ct
        rw [← roundCount_last sched .H_ct]
        exact Finset.sum_le_sum_of_subset fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      have h := hblk_inv ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) 0 init init hle hinit_supp hinit_supp h0_nc
      rw [prefixCount_length, zero_add, h0_col, zero_add, sub_self, norm_zero, zero_add] at h
      simpa only [ctStateAtAux, hrc] using h
    | succ r ih =>
      intro hr
      obtain ⟨hs1, hs2, hnc', hcol', hdiff'⟩ := ih (Nat.le_of_succ_le hr)
      have hrc : roundCount sched .H_ct (r + 2) =
          roundCount sched .H_ct (r + 1) + (sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count .H_ct :=
        roundCount_succ _ _ hr
      have hle : prefixCount (sched ⟨r + 1, Nat.lt_succ_of_le hr⟩) .H_ct
            (sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).length +
          roundCount sched .H_ct (r + 1) ≤ qCt := by
        rw [prefixCount_length, add_comm, ← hrc]
        show roundCount sched .H_ct (r + 2) ≤ totalQueryCount sched .H_ct
        rw [← roundCount_last sched .H_ct]
        exact Finset.sum_le_sum_of_subset fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      set sPrev := ctStateAtAux sched ctrlOp otherOp ctU hssOp recOp init r (Nat.le_of_succ_le hr)
      set sPrevNC := ctStateAtAux sched ctrlOp otherOp ctNC hssOp recOp init r (Nat.le_of_succ_le hr)
      have h := hblk_inv ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
        (roundCount sched .H_ct (r + 1)) (recOp ⟨r, hr⟩ sPrev) (recOp ⟨r, hr⟩ sPrevNC) hle
        ((hr_fix ⟨r, hr⟩).2.2 hs1) ((hr_fix ⟨r, hr⟩).2.2 hs2)
        (by rw [← (hr_fix ⟨r, hr⟩).1, hnc', map_zero])
      rw [prefixCount_length] at h
      have hrn : ‖recOp ⟨r, hr⟩ sPrev‖ ≤ ‖init‖ :=
        (hrec_n ⟨r, hr⟩ _).trans (hst_n init r (Nat.le_of_succ_le hr))
      have hrnNC : ‖recOp ⟨r, hr⟩ sPrevNC‖ ≤ ‖init‖ :=
        (hrec_n ⟨r, hr⟩ _).trans (hstNC_n init r (Nat.le_of_succ_le hr))
      have hc_prev : ‖dbCollisionProj (recOp ⟨r, hr⟩ sPrev)‖ ≤
          (roundCount sched .H_ct (r + 1) : ℝ) * ε * ‖init‖ := by
        rw [← (hr_fix ⟨r, hr⟩).1]; exact (hrec_n ⟨r, hr⟩ _).trans hcol'
      have hd_prev : ‖recOp ⟨r, hr⟩ sPrev - recOp ⟨r, hr⟩ sPrevNC‖ ≤
          (roundCount sched .H_ct (r + 1) : ℝ) * ε * ‖init‖ := by
        rw [← map_sub]; exact (hrec_n ⟨r, hr⟩ _).trans hdiff'
      have hc_add := mul_le_mul_of_nonneg_left hrn
        (show 0 ≤ ((sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count .H_ct : ℝ) * ε by positivity)
      have hd_add := mul_le_mul_of_nonneg_left hrnNC
        (show 0 ≤ ((sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count .H_ct : ℝ) * ε by positivity)
      refine ⟨by simpa only [ctStateAtAux, hrc] using h.1,
        by simpa only [ctStateAtAux, hrc] using h.2.1,
        by simpa only [ctStateAtAux] using h.2.2.1,
        by rw [hrc, Nat.cast_add]; dsimp only [ctStateAtAux]; linarith [h.2.2.2.1],
        by rw [hrc, Nat.cast_add]; dsimp only [ctStateAtAux]; linarith [h.2.2.2.2]⟩
  obtain ⟨_, _, hnc, hcol, hdiff⟩ := hst_inv qD (le_refl qD)
  rw [roundCount_last] at hcol hdiff
  have heq_b : (qCt : ℝ) * ε * ‖init‖ =
      2 * Real.sqrt 2 * (qCt : ℝ) * Real.sqrt ((qCt : ℝ) / (2 ^ m : ℝ)) * ‖init‖ := by
    dsimp only [ε]; ring
  exact ⟨hcol.trans_eq heq_b, hdiff.trans_eq heq_b, hnc⟩

/-! ### Generic fiberwise `H_ss` operators on `Ct × BitVec m × Z × DB Ct m` -/

/-- Specification of a `BitVec m` output register `(getY, setY)` and read-only index `getX`
inside an abstract host register `Z` (used for both `PurifiedReg` and `ImplBasis`). -/
structure HssRegAccess (Z Xss : Type*) (m : ℕ) where
  getX : Z → Xss
  getY : Z → BitVec m
  setY : Z → BitVec m → Z
  getX_setY : ∀ z y, getX (setY z y) = getX z
  getY_setY : ∀ z y, getY (setY z y) = y
  setY_getY : ∀ z, setY z (getY z) = z
  setY_setY : ∀ z y₁ y₂, setY (setY z y₁) y₂ = setY z y₂

/-- Fiberwise `firstMatchXorOp` acting on the `.H_ss` output register inside `Z` and reading
`D_ct : DB Ct m` diagonally (leaving `D_ct` unchanged). -/
def ctHssCleanOp {Ct Z Xss : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m : ℕ}
    (acc : HssRegAccess Z Xss m)
    (slots : Z → List (Ct × Finset (BitVec m) × BitVec m))
    (dflt : Z → BitVec m)
    (_hslots_indep : ∀ z y, slots (acc.setY z y) = slots z)
    (_hdflt_indep : ∀ z y, dflt (acc.setY z y) = dflt z) :
    QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m) :=
  involUnitary fun ⟨a, b, z, D⟩ =>
    (a, b, acc.setY z (acc.getY z ^^^ firstMatchVec (slots z) (dflt z) D), D)

/-- `ctHssCleanOp` is unitary (it is an involution permuting basis states). -/
theorem ctHssCleanOp_isUnitary {Ct Z Xss : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m : ℕ}
    (acc : HssRegAccess Z Xss m)
    (slots : Z → List (Ct × Finset (BitVec m) × BitVec m))
    (dflt : Z → BitVec m)
    (hslots_indep : ∀ z y, slots (acc.setY z y) = slots z)
    (hdflt_indep : ∀ z y, dflt (acc.setY z y) = dflt z) :
    IsUnitary (ctHssCleanOp acc slots dflt hslots_indep hdflt_indep) := by
  refine fun ψ φ => ?_
  let f : Ct × BitVec m × Z × DB Ct m → Ct × BitVec m × Z × DB Ct m := fun ⟨a, b, z, D⟩ =>
    (a, b, acc.setY z (acc.getY z ^^^ firstMatchVec (slots z) (dflt z) D), D)
  have hf : ∀ p, f (f p) = p := fun ⟨a, b, z, D⟩ => by
    simp only [f, hslots_indep, hdflt_indep, acc.getY_setY, acc.setY_setY,
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, acc.setY_getY]
  let e : _ ≃ _ := ⟨f, f, hf, hf⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv e _ _ fun p => by
    simp [ctHssCleanOp, involUnitary_apply, e, f]

/-- `ctHssCleanOp` preserves any subspace defined by a predicate on `D_ct`. -/
theorem ctHssCleanOp_fixDB {Ct Z Xss : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m : ℕ}
    (acc : HssRegAccess Z Xss m)
    (slots : Z → List (Ct × Finset (BitVec m) × BitVec m))
    (dflt : Z → BitVec m)
    (hslots_indep : ∀ z y, slots (acc.setY z y) = slots z)
    (hdflt_indep : ∀ z y, dflt (acc.setY z y) = dflt z)
    (P : DB Ct m → Prop) [DecidablePred P]
    (φ : QState (Ct × BitVec m × Z × DB Ct m)) :
    ctHssCleanOp acc slots dflt hslots_indep hdflt_indep
        (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then
        ctHssCleanOp acc slots dflt hslots_indep hdflt_indep φ t else 0 := by
  ext ⟨a, b, z, D⟩; simp [ctHssCleanOp, involUnitary_apply]

/-- Fiberwise `decompList` over `xs z` acting on `D_ct : DB Ct m`, leaving `(a, b, z)` fixed. -/
noncomputable def ctDecompListOp {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m : ℕ}
    (xs : Z → List Ct) :
    QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m) where
  toFun φ := WithLp.toLp 2 fun ⟨a, b, z, D⟩ =>
    decompList m (xs z) (WithLp.toLp 2 fun D' => φ (a, b, z, D')) D
  map_add' φ₁ φ₂ := by
    ext ⟨a, b, z, D⟩
    change decompList m (xs z) (WithLp.toLp 2 (fun D' => φ₁ (a, b, z, D')) +
      WithLp.toLp 2 (fun D' => φ₂ (a, b, z, D'))) D = _
    rw [map_add]; rfl
  map_smul' c φ := by
    ext ⟨a, b, z, D⟩
    change decompList m (xs z) (c • WithLp.toLp 2 (fun D' => φ (a, b, z, D'))) D = _
    rw [map_smul]; rfl

/-- `ctDecompListOp` is unitary (fiberwise composition of unitary `decompList` maps). -/
theorem ctDecompListOp_isUnitary {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m : ℕ}
    (xs : Z → List Ct) : IsUnitary (ctDecompListOp (m := m) xs) := fun φ ψ => by
  simp only [QState.inner_eq_sum]
  have hre : ∀ (f : Ct × BitVec m × Z × DB Ct m → ℂ),
      ∑ p, f p = ∑ a, ∑ b, ∑ z, ∑ D, f (a, b, z, D) := fun f => by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hre, hre]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun z _ => ?_
  simpa only [QState.inner_eq_sum, ctDecompListOp, LinearMap.coe_mk, AddHom.coe_mk] using
    decompList_isUnitary m (xs z) (WithLp.toLp 2 fun D' => φ (a, b, z, D'))
      (WithLp.toLp 2 fun D' => ψ (a, b, z, D'))

/-- Fiberwise compressed `.H_ss` operator `D_P ∘ ctHssCleanOp ∘ D_P` on `D_ct`. -/
noncomputable def ctHssCompOp {Ct Z Xss : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m : ℕ}
    (acc : HssRegAccess Z Xss m)
    (slots : Z → List (Ct × Finset (BitVec m) × BitVec m))
    (dflt : Z → BitVec m)
    (hslots_indep : ∀ z y, slots (acc.setY z y) = slots z)
    (hdflt_indep : ∀ z y, dflt (acc.setY z y) = dflt z) :
    QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m) :=
  let Dp := ctDecompListOp (m := m) (fun z => (slots z).map Prod.fst)
  Dp.comp ((ctHssCleanOp acc slots dflt hslots_indep hdflt_indep).comp Dp)

/-- `ctHssCompOp` is unitary as a composition of unitary operators `D_P ∘ ctHssCleanOp ∘ D_P`. -/
theorem ctHssCompOp_isUnitary {Ct Z Xss : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z] {m : ℕ}
    (acc : HssRegAccess Z Xss m)
    (slots : Z → List (Ct × Finset (BitVec m) × BitVec m))
    (dflt : Z → BitVec m)
    (hslots_indep : ∀ z y, slots (acc.setY z y) = slots z)
    (hdflt_indep : ∀ z y, dflt (acc.setY z y) = dflt z) :
    IsUnitary (ctHssCompOp acc slots dflt hslots_indep hdflt_indep) :=
  (ctDecompListOp_isUnitary _).comp
    ((ctHssCleanOp_isUnitary acc slots dflt hslots_indep hdflt_indep).comp
      (ctDecompListOp_isUnitary _))

/-- Intertwining identity: `decompAllLift m` conjugates `ctHssCompOp` into `ctHssCleanOp`. -/
theorem decompAllLift_ctHssCompOp {Ct Z Xss : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z]
    {m : ℕ} (acc : HssRegAccess Z Xss m)
    (slots : Z → List (Ct × Finset (BitVec m) × BitVec m))
    (dflt : Z → BitVec m)
    (hslots_indep : ∀ z y, slots (acc.setY z y) = slots z)
    (hdflt_indep : ∀ z y, dflt (acc.setY z y) = dflt z)
    (hnodup : ∀ z, ((slots z).map Prod.fst).Nodup)
    (φ : QState (Ct × BitVec m × Z × DB Ct m)) :
    decompAllLift m (ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ) =
      ctHssCleanOp acc slots dflt hslots_indep hdflt_indep (decompAllLift m φ) := by
  ext ⟨a, b, z, D⟩
  let xs := (slots z).map Prod.fst
  let rest := (Finset.univ \ xs.toFinset).toList
  have hdisj : ∀ x ∈ rest, x ∉ xs := fun x hx => by
    have hm := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
    simpa [List.mem_toFinset] using hm
  have hcomp_eq : ∀ ψ : QState (DB Ct m),
      decompAll m ψ = decompList m rest (decompList m xs ψ) :=
    fun ψ => decompAll_eq_decompList_comp m (hnodup z) ψ
  have hclean_rest : ∀ (rs : List Ct) (hrs : ∀ x ∈ rs, x ∉ xs)
      (χ : QState (Ct × BitVec m × Z × DB Ct m)) (z0 : Z) (hsz0 : slots z0 = slots z)
      (hdz0 : dflt z0 = dflt z) (y : BitVec m) (D' : DB Ct m),
      decompList m rs (WithLp.toLp 2 fun D'' =>
        ctHssCleanOp acc slots dflt hslots_indep hdflt_indep χ (a, b, acc.setY z0 y, D'')) D' =
      decompList m rs (WithLp.toLp 2 fun D'' =>
        χ (a, b, acc.setY z0 (y ^^^ firstMatchVec (slots z) (dflt z) D'), D'')) D' := by
    intro rs; induction rs with
    | nil =>
      intro _ χ z0 hsz0 hdz0 y D'
      simp [decompList, ctHssCleanOp, involUnitary_apply, hslots_indep, hdflt_indep,
        hsz0, hdz0, acc.getY_setY, acc.setY_setY]
    | cons x rs ih =>
      intro hrs χ z0 hsz0 hdz0 y D'
      have hx : x ∉ xs := hrs x (List.mem_cons_self ..)
      have hrs' : ∀ u ∈ rs, u ∉ xs := fun u hu => hrs u (List.mem_cons_of_mem _ hu)
      change ∑ d', stdDecompMat m (D' x) d' *
          decompList m rs (WithLp.toLp 2 fun D'' =>
            ctHssCleanOp acc slots dflt hslots_indep hdflt_indep χ (a, b, acc.setY z0 y, D''))
            (Function.update D' x d') =
        ∑ d', stdDecompMat m (D' x) d' *
          decompList m rs (WithLp.toLp 2 fun D'' =>
            χ (a, b, acc.setY z0 (y ^^^ firstMatchVec (slots z) (dflt z) D'), D''))
            (Function.update D' x d')
      refine Finset.sum_congr rfl fun d' _ => congrArg (stdDecompMat m (D' x) d' * ·) ?_
      rw [ih hrs' χ z0 hsz0 hdz0 y (Function.update D' x d'),
        firstMatchVec_update_of_not_mem (slots z) (dflt z) D' hx d']
  let y0 := acc.getY z
  let z0 := acc.setY z 0#m
  have hz_eq : z = acc.setY z0 y0 := by simp [z0, y0, acc.setY_setY, acc.setY_getY]
  have hsz0 : slots z0 = slots z := hslots_indep z 0#m
  have hdz0 : dflt z0 = dflt z := hdflt_indep z 0#m
  have h1 : decompAllLift m (ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ) (a, b, z, D) =
      decompList m rest (decompList m xs (WithLp.toLp 2 fun D' =>
        ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ (a, b, z, D'))) D := by
    rw [decompAllLift_apply]; exact congrArg (· D) (hcomp_eq _)
  have hdp_cancel : decompList m xs (WithLp.toLp 2 fun D' =>
        ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ (a, b, z, D')) =
      WithLp.toLp 2 fun D' =>
        ctHssCleanOp acc slots dflt hslots_indep hdflt_indep (ctDecompListOp (fun z' => (slots z').map Prod.fst) φ)
          (a, b, z, D') := by
    have : (WithLp.toLp 2 fun D' =>
        ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ (a, b, z, D')) =
      decompList m xs (WithLp.toLp 2 fun D' =>
        ctHssCleanOp acc slots dflt hslots_indep hdflt_indep (ctDecompListOp (fun z' => (slots z').map Prod.fst) φ)
          (a, b, z, D')) := rfl
    rw [this, decompList_apply_self m (hnodup z)]
  have h2 : ∀ y : BitVec m,
      decompList m rest (WithLp.toLp 2 fun D'' =>
        ctDecompListOp (fun z' => (slots z').map Prod.fst) φ (a, b, acc.setY z0 y, D'')) D =
      decompAllLift m φ (a, b, acc.setY z0 y, D) := fun y => by
    have hxs_y : (slots (acc.setY z0 y)).map Prod.fst = xs := by
      simp [xs, z0, hslots_indep]
    rw [decompAllLift_apply]
    change decompList m rest _ D = decompAll m (WithLp.toLp 2 fun D''' => φ (a, b, acc.setY z0 y, D''')) D
    rw [hcomp_eq]
    refine congrArg (fun u => decompList m rest u D) ?_
    ext D''
    change decompList m ((slots (acc.setY z0 y)).map Prod.fst)
        (WithLp.toLp 2 fun D''' => φ (a, b, acc.setY z0 y, D''')) D'' = _
    rw [hxs_y]
  have hclean_eq := hclean_rest rest hdisj
    (ctDecompListOp (fun z' => (slots z').map Prod.fst) φ) z0 hsz0 hdz0 y0 D
  rw [h1, hdp_cancel]
  conv_lhs => rw [hz_eq]
  rw [hclean_eq, h2 (y0 ^^^ firstMatchVec (slots z) (dflt z) D)]
  simp only [ctHssCleanOp, involUnitary_apply, z0, y0, acc.setY_setY]

/-- Norm error bound for replacing `ctHssCompOp` with `ctHssCleanOp`, applying
`norm_decompListPair_firstMatchXor_sub_le` fiberwise over `(a, b, z0)`. -/
theorem norm_ctHssCompOp_sub_clean_le {Ct Z Xss : Type*} [Fintype Ct] [DecidableEq Ct] [Fintype Z]
    {m rMax : ℕ} (acc : HssRegAccess Z Xss m)
    (slots : Z → List (Ct × Finset (BitVec m) × BitVec m))
    (dflt : Z → BitVec m)
    (hslots_indep : ∀ z y, slots (acc.setY z y) = slots z)
    (hdflt_indep : ∀ z y, dflt (acc.setY z y) = dflt z)
    (hnodup : ∀ z, ((slots z).map Prod.fst).Nodup)
    (hlen : ∀ z, (slots z).length ≤ rMax)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ z t, t ∈ slots z → (t.2.1.card : ℝ) / (2 ^ m : ℝ) ≤ ε)
    (φ : QState (Ct × BitVec m × Z × DB Ct m)) :
    ‖ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ -
      ctHssCleanOp acc slots dflt hslots_indep hdflt_indep φ‖ ≤
      4 * Real.sqrt (2 * (rMax : ℝ) * ε) * ‖φ‖ := by
  let Z0 := {z : Z // acc.getY z = 0#m}
  let eZ : Z0 × BitVec m ≃ Z :=
    { toFun := fun ⟨z0, y⟩ => acc.setY z0.1 y
      invFun := fun z => (⟨acc.setY z 0#m, acc.getY_setY z 0#m⟩, acc.getY z)
      left_inv := fun ⟨⟨z0, hz0⟩, y⟩ =>
        Prod.ext (Subtype.ext (by simp [acc.setY_setY, acc.setY_getY, ← hz0])) (acc.getY_setY z0 y)
      right_inv := fun z => by simp [acc.setY_setY, acc.setY_getY] }
  have hsq : ‖ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ -
        ctHssCleanOp acc slots dflt hslots_indep hdflt_indep φ‖ ^ 2 ≤
      (4 * Real.sqrt (2 * (rMax : ℝ) * ε) * ‖φ‖) ^ 2 := by
    have hre_r : ∀ (f : Ct × BitVec m × Z × DB Ct m → ℝ),
        ∑ p, f p = ∑ a, ∑ b, ∑ z0 : Z0, ∑ y : BitVec m, ∑ D : DB Ct m,
          f (a, b, eZ (z0, y), D) := fun f => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type, ← Equiv.sum_comp eZ, Fintype.sum_prod_type]
    rw [QState.norm_sq_eq, hre_r]
    have hfib : ∀ a b (z0 : Z0),
        ∑ y : BitVec m, ∑ D : DB Ct m,
            ‖(ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ -
              ctHssCleanOp acc slots dflt hslots_indep hdflt_indep φ) (a, b, eZ (z0, y), D)‖ ^ 2 ≤
          (4 * Real.sqrt (2 * (rMax : ℝ) * ε)) ^ 2 *
            ∑ y : BitVec m, ∑ D : DB Ct m, ‖φ (a, b, eZ (z0, y), D)‖ ^ 2 := fun a b z0 => by
      let ψf : QState (BitVec m × DB Ct m) := WithLp.toLp 2 fun ⟨y, D⟩ => φ (a, b, eZ (z0, y), D)
      let Dp := decompListPair m ((slots z0.1).map Prod.fst)
      let Xop := firstMatchXorOp (slots z0.1) (dflt z0.1)
      have hDp_eq : ∀ (χ : QState (Ct × BitVec m × Z × DB Ct m)) (y : BitVec m) (D : DB Ct m),
          ctDecompListOp (fun z => (slots z).map Prod.fst) χ (a, b, eZ (z0, y), D) =
            Dp (WithLp.toLp 2 fun ⟨y', D'⟩ => χ (a, b, eZ (z0, y'), D')) (y, D) := fun χ y D => by
        change decompList m ((slots (acc.setY z0.1 y)).map Prod.fst)
            (WithLp.toLp 2 fun D' => χ (a, b, acc.setY z0.1 y, D')) D = _
        rw [hslots_indep]; rfl
      have hX_eq : ∀ (χ : QState (Ct × BitVec m × Z × DB Ct m)) (y : BitVec m) (D : DB Ct m),
          ctHssCleanOp acc slots dflt hslots_indep hdflt_indep χ (a, b, eZ (z0, y), D) =
            Xop (WithLp.toLp 2 fun ⟨y', D'⟩ => χ (a, b, eZ (z0, y'), D')) (y, D) := fun χ y D => by
        simp only [ctHssCleanOp, involUnitary_apply, eZ, Equiv.coe_fn_mk,
          hslots_indep, hdflt_indep, acc.getY_setY, acc.setY_setY]; rfl
      have hlhs : ∑ y : BitVec m, ∑ D : DB Ct m,
            ‖(ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ -
              ctHssCleanOp acc slots dflt hslots_indep hdflt_indep φ) (a, b, eZ (z0, y), D)‖ ^ 2 =
          ‖Dp (Xop (Dp ψf)) - Xop ψf‖ ^ 2 := by
        rw [QState.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun D _ => ?_
        congr 2
        rw [show (ctHssCompOp acc slots dflt hslots_indep hdflt_indep φ -
              ctHssCleanOp acc slots dflt hslots_indep hdflt_indep φ) (a, b, eZ (z0, y), D) =
            ctDecompListOp (fun z => (slots z).map Prod.fst)
              (ctHssCleanOp acc slots dflt hslots_indep hdflt_indep
                (ctDecompListOp (fun z => (slots z).map Prod.fst) φ)) (a, b, eZ (z0, y), D) -
              ctHssCleanOp acc slots dflt hslots_indep hdflt_indep φ (a, b, eZ (z0, y), D) from rfl]
        rw [hDp_eq, hX_eq φ y D]
        exact congrArg (· - Xop ψf (y, D)) (congrArg (fun u => Dp u (y, D)) (by
          ext ⟨y', D'⟩; rw [hX_eq _ y' D']
          exact congrArg (fun u => Xop u (y', D')) (by
            ext ⟨y'', D''⟩; exact hDp_eq φ y'' D'')))
      rw [hlhs, ← show ‖ψf‖ ^ 2 = ∑ y, ∑ D, ‖φ (a, b, eZ (z0, y), D)‖ ^ 2 by
        rw [QState.norm_sq_eq, Fintype.sum_prod_type], ← mul_pow]
      have hb := norm_decompListPair_firstMatchXor_sub_le (slots z0.1) (hnodup z0.1) (dflt z0.1)
        hε (fun t ht => hS z0.1 t ht) ψf
      have hlen_le : 4 * Real.sqrt (2 * ((slots z0.1).length : ℝ) * ε) ≤
          4 * Real.sqrt (2 * (rMax : ℝ) * ε) := by
        have : ((slots z0.1).length : ℝ) ≤ (rMax : ℝ) := Nat.cast_le.mpr (hlen z0.1)
        gcongr
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hb.trans (mul_le_mul_of_nonneg_right hlen_le (norm_nonneg ψf))) 2
    calc _ ≤ ∑ a, ∑ b, ∑ z0 : Z0, (4 * Real.sqrt (2 * (rMax : ℝ) * ε)) ^ 2 *
            ∑ y, ∑ D, ‖φ (a, b, eZ (z0, y), D)‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun z0 _ => hfib a b z0
      _ = (4 * Real.sqrt (2 * (rMax : ℝ) * ε)) ^ 2 * ‖φ‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [QState.norm_sq_eq]
          exact congrArg (_ * ·) (hre_r fun p => ‖φ p‖ ^ 2).symm
      _ = (4 * Real.sqrt (2 * (rMax : ℝ) * ε) * ‖φ‖) ^ 2 := (mul_pow _ _ 2).symm
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### Tight `hct_pair_coll_prob_tight_le` and `impl_game1c_to_game1d_tight_prob_le` -/

section TightHctPairColl

variable {T : XiphosTypes} {m qD : ℕ} {W : Type}
  [Fintype T.Ct] [DecidableEq T.Ct] [Fintype T.Div] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand]

/-- `.H_ss` output-register accessor on `PurifiedReg`. -/
private def purifiedHssAccess :
    HssRegAccess (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (T.Msg × T.CtHash) m where
  getX z := (z.1.1 .H_ss).1
  getY z := (z.1.1 .H_ss).2
  setY z y := ((Function.update z.1.1 .H_ss ((z.1.1 .H_ss).1, y), z.1.2), z.2)
  getX_setY _ _ := by simp
  getY_setY _ _ := by simp
  setY_getY z := by
    rcases z with ⟨⟨reg, w⟩, rc⟩
    congr 1; congr 1
    exact funext fun j => by
      by_cases hj : j = .H_ss
      · subst hj; simp
      · simp [hj]
  setY_setY _ _ _ := by simp

/-- Routing involution on `T.Ct × BitVec m × PurifiedReg` swapping `.H_ct` with the front
query/output register. -/
private def purifiedRouteCt (ct0 : T.Ct) :
    QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
    QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) :=
  involUnitary fun ⟨a, b, ((reg, w), rc)⟩ =>
    (swapVal ct0 (reg .H_ct).1 a, (reg .H_ct).2,
      ((Function.update reg .H_ct ((reg .H_ct).1, b), w), rc))

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash]
  [DecidableEq T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed]
  [Fintype T.FoRand] in
private theorem purifiedRouteCt_isUnitary (ct0 : T.Ct) :
    IsUnitary (purifiedRouteCt (T := T) (m := m) (qD := qD) (W := W) ct0) := by
  refine fun ψ φ => ?_
  let f : T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD → _ :=
    fun ⟨a, b, ((reg, w), rc)⟩ =>
      (swapVal ct0 (reg .H_ct).1 a, (reg .H_ct).2,
        ((Function.update reg .H_ct ((reg .H_ct).1, b), w), rc))
  have hf : ∀ p, f (f p) = p := fun ⟨_, _, ⟨⟨_, _⟩, _⟩⟩ => by
    simp [f, Function.update_self, Function.update_idem, swapVal_involutive]
  let e : _ ≃ _ := ⟨f, f, hf, hf⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv e _ _ fun _ => by simp [purifiedRouteCt, involUnitary_apply, e, f]

/-- Standard-basis `DB`-free wrapper lifting `U` on `PurifiedReg` onto
`T.Ct × BitVec m × PurifiedReg × DB T.Ct m`. -/
private def liftPurifiedToCt
    (U : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
      QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)) :
    QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
        DB T.Ct m) →ₗ[ℂ]
    QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
        DB T.Ct m) :=
  liftAdvOp (m := m) (liftRight2 U)

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash]
  [DecidableEq T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed]
  [Fintype T.FoRand] in
private theorem liftPurifiedToCt_isUnitary
    {U : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
      QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)}
    (hU : IsUnitary U) : IsUnitary (liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W) U) :=
  liftAdvOp_isUnitary (liftRight2_isUnitary hU)

omit [Fintype T.Ct] [DecidableEq T.Ct] [Fintype T.Div] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem liftPurifiedToCt_fixDB
    (U : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
      QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD))
    (P : DB T.Ct m → Prop) [DecidablePred P]
    (φ : QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
      DB T.Ct m)) :
    liftPurifiedToCt U (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then liftPurifiedToCt U φ t else 0 := by
  ext ⟨a, b, z, D⟩
  change liftRight2 U (WithLp.toLp 2 fun t => if P D then φ (t.1, t.2.1, t.2.2, D) else 0) (a, b, z) = _
  by_cases hP : P D
  · simp [hP, liftPurifiedToCt, liftAdvOp_apply]
  · simp only [hP, ↓reduceIte]
    change liftRight2 U 0 (a, b, z) = 0; rw [map_zero]; rfl

omit [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem ctBlockOpAux_std_fiber
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (slotsOf : (T.Msg × T.CtHash) → List (T.Ct × Finset (BitVec m) × BitVec m))
    (dfltOf : (T.Msg × T.CtHash) → BitVec m)
    (hCt : T.Ct → BitVec m)
    (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length)
    (φ : QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
      DB T.Ct m))
    (ψ : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD))
    (hφ : ∀ a b z, φ (a, b, z, fun p => some (hCt p)) =
      ((1 / Real.sqrt (Fintype.card (T.Ct → BitVec m) : ℝ) : ℝ) : ℂ) *
        (if a = ct0 ∧ b = 0#m then ψ z else 0)) :
    let acc := purifiedHssAccess (T := T) (m := m) (qD := qD) (W := W)
    let rU := liftAdvOp (m := m) (purifiedRouteCt (T := T) (m := m) (qD := qD) (W := W) ct0)
    let ctrlOp := fun r k => liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W)
      (ctrlBlockUnitary A O_dec r k)
    let otherOp := fun j => liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W)
      (liftLeft (multiXorOracle j (tbl j)))
    let hssClean := ctHssCleanOp acc (fun z => slotsOf (acc.getX z)) (fun z => dfltOf (acc.getX z))
      (fun z y => by simp [acc.getX_setY]) (fun z y => by simp [acc.getX_setY])
    let tblH : LiveTables T m := fun
      | .H_ct => hCt
      | .H_ss => fun x => firstMatchVec (slotsOf x) (dfltOf x) (fun p => some (hCt p))
      | j => tbl j
    ∀ a b z,
      ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean r n hn φ
        (a, b, z, fun p => some (hCt p)) =
      ((1 / Real.sqrt (Fintype.card (T.Ct → BitVec m) : ℝ) : ℝ) : ℂ) *
        (if a = ct0 ∧ b = 0#m then purifiedBlockOpAux A tblH O_dec r n hn ψ z else 0) := by
  intro acc rU ctrlOp otherOp hssClean tblH
  set DH : DB T.Ct m := fun p => some (hCt p)
  set invC : ℂ := ((1 / Real.sqrt (Fintype.card (T.Ct → BitVec m) : ℝ) : ℝ) : ℂ)
  induction n with
  | zero =>
    intro a b z
    change (liftRight2 (ctrlBlockUnitary A O_dec r ⟨0, Nat.zero_lt_succ _⟩)
      (WithLp.toLp 2 fun p => φ (p.1, p.2.1, p.2.2, DH))) (a, b, z) = _
    have heq : (WithLp.toLp 2 fun p : T.Ct × BitVec m × _ => φ (p.1, p.2.1, p.2.2, DH)) =
        WithLp.toLp 2 fun p => (if p.1 = ct0 ∧ p.2.1 = 0#m then invC * ψ p.2.2 else 0) := by
      ext ⟨a', b', z'⟩; rw [hφ]; by_cases h : a' = ct0 ∧ b' = 0#m <;> simp [h]
    rw [heq]
    by_cases h : a = ct0 ∧ b = 0#m
    · rcases h with ⟨ha, hb⟩; subst ha; subst hb
      simp only [and_self, ↓reduceIte]
      have harg : (WithLp.toLp 2 fun p' =>
          if a = a ∧ 0#m = 0#m then invC * ψ p' else 0) = invC • ψ := by
        ext p'; simp
      dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
      rw [harg, map_smul]; rfl
    · simp only [h, ↓reduceIte, mul_zero]
      have h0 : (WithLp.toLp 2 fun z' => if a = ct0 ∧ b = 0#m then invC * ψ z' else 0) = 0 := by
        ext z'; simp [h]
      change ctrlBlockUnitary A O_dec r _ (WithLp.toLp 2 fun z' =>
        if a = ct0 ∧ b = 0#m then invC * ψ z' else 0) z = 0
      rw [h0, map_zero]; rfl
  | succ n ih =>
    intro a b z
    have hih := ih (Nat.le_of_succ_le hn)
    have hstep : ∀ a' b' z',
        ((match (A.sched r)[n] with
          | .H_ct => rU.comp ((stdO m).comp rU)
          | .H_ss => hssClean
          | j => otherOp j)
          (ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean
            r n (Nat.le_of_succ_le hn) φ)) (a', b', z', DH) =
        invC * (if a' = ct0 ∧ b' = 0#m then
          liftLeft (multiXorOracle (A.sched r)[n] (tblH (A.sched r)[n]))
            (purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ) z' else 0) := by
      intro a' b' z'
      cases hoid : (A.sched r)[n] with
      | H_ct =>
        rcases z' with ⟨⟨reg, w⟩, rc⟩
        have hact : ∀ (χ : QState _),
            (rU.comp ((stdO m).comp rU)) χ (a', b', ((reg, w), rc), DH) =
            χ (a', b', ((Function.update reg .H_ct ((reg .H_ct).1,
              (reg .H_ct).2 ^^^ hCt (swapVal ct0 (reg .H_ct).1 a')), w), rc), DH) := fun χ => by
          simp only [LinearMap.comp_apply, rU, liftAdvOp_apply, purifiedRouteCt,
            involUnitary_apply, stdO, LinearMap.coe_mk, AddHom.coe_mk, DH,
            Function.update_self, Function.update_idem, swapVal_involutive]
        rw [hact, hih]
        by_cases h : a' = ct0 ∧ b' = 0#m
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, swapVal_left, liftLeft_apply, tblH]; rfl
        · simp [h]
      | H_ss =>
        rw [show hssClean _ _ = _ from involUnitary_apply _ _ _]
        dsimp only
        rw [hih]
        by_cases h : a' = ct0 ∧ b' = 0#m
        · simp only [h, and_self, ↓reduceIte, tblH]; rfl
        · simp [h]
      | H_div | H_fb | H_pk | H_FO | H_KDF =>
        change liftRight2 (liftLeft (multiXorOracle _ (tbl _)))
          (WithLp.toLp 2 fun p =>
            ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean
              r n (Nat.le_of_succ_le hn) φ (p.1, p.2.1, p.2.2, DH))
          (a', b', z') = _
        have heq : (WithLp.toLp 2 fun p : T.Ct × BitVec m × _ =>
            ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean
              r n (Nat.le_of_succ_le hn) φ (p.1, p.2.1, p.2.2, DH)) =
            WithLp.toLp 2 fun p => if p.1 = ct0 ∧ p.2.1 = 0#m then
              invC * purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ p.2.2 else 0 := by
          ext ⟨a'', b'', z''⟩; rw [hih]; by_cases h : a'' = ct0 ∧ b'' = 0#m <;> simp [h]
        rw [heq]
        by_cases h : a' = ct0 ∧ b' = 0#m
        · rcases h with ⟨ha, hb⟩; subst ha; subst hb
          simp only [and_self, ↓reduceIte]
          have harg : (WithLp.toLp 2 fun p' =>
              if a' = a' ∧ 0#m = 0#m then
                invC * purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ p'
              else 0) = invC • purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ := by
            ext p'; simp
          dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
          rw [harg, map_smul]; rfl
        · simp only [h, ↓reduceIte, mul_zero]
          have h0 : (WithLp.toLp 2 fun z'' =>
              if a' = ct0 ∧ b' = 0#m then
                invC * purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ z''
              else 0) = 0 := by
            ext z''; simp [h]
          dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
          rw [h0, map_zero]; rfl
    simp only [ctBlockOpAux, LinearMap.comp_apply]
    change (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩)
      (WithLp.toLp 2 fun p => ((match (A.sched r)[n] with
          | .H_ct => rU.comp ((stdO m).comp rU)
          | .H_ss => hssClean
          | j => otherOp j)
        (ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean
          r n (Nat.le_of_succ_le hn) φ)) (p.1, p.2.1, p.2.2, DH))) (a, b, z) = _
    have heq : (WithLp.toLp 2 fun p : T.Ct × BitVec m × _ =>
        ((match (A.sched r)[n] with
          | .H_ct => rU.comp ((stdO m).comp rU)
          | .H_ss => hssClean
          | j => otherOp j)
          (ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean
            r n (Nat.le_of_succ_le hn) φ)) (p.1, p.2.1, p.2.2, DH)) =
        WithLp.toLp 2 fun p => if p.1 = ct0 ∧ p.2.1 = 0#m then
          invC * liftLeft (multiXorOracle (A.sched r)[n] (tblH (A.sched r)[n]))
            (purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ) p.2.2 else 0 := by
      ext ⟨a', b', z'⟩; rw [hstep]; by_cases h : a' = ct0 ∧ b' = 0#m <;> simp [h]
    rw [heq]
    by_cases h : a = ct0 ∧ b = 0#m
    · rcases h with ⟨ha, hb⟩; subst ha; subst hb
      simp only [and_self, ↓reduceIte]
      have harg : (WithLp.toLp 2 fun p' =>
          if a = a ∧ 0#m = 0#m then
            invC * liftLeft (multiXorOracle (A.sched r)[n] (tblH (A.sched r)[n]))
              (purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ) p'
          else 0) =
          invC • liftLeft (multiXorOracle (A.sched r)[n] (tblH (A.sched r)[n]))
            (purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ) := by
        ext p'; simp
      dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
      rw [harg, map_smul]; rfl
    · simp only [h, ↓reduceIte, mul_zero]
      have h0 : (WithLp.toLp 2 fun z'' => if a = ct0 ∧ b = 0#m then
          invC * liftLeft (multiXorOracle (A.sched r)[n] (tblH (A.sched r)[n]))
            (purifiedBlockOpAux A tblH O_dec r n (Nat.le_of_succ_le hn) ψ) z'' else 0) = 0 := by
        ext z''; simp [h]
      change ctrlBlockUnitary A O_dec r _ (WithLp.toLp 2 fun z'' =>
        if a = ct0 ∧ b = 0#m then invC * liftLeft _ _ z'' else 0) z = 0
      rw [h0, map_zero]; rfl

omit [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem ctBlockOpAux_std_zero
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (slotsOf : (T.Msg × T.CtHash) → List (T.Ct × Finset (BitVec m) × BitVec m))
    (dfltOf : (T.Msg × T.CtHash) → BitVec m)
    (D : DB T.Ct m) (r' : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r').length)
    (φ : QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
      DB T.Ct m))
    (hφ : ∀ a' b' z', φ (a', b', z', D) = 0) :
    let acc := purifiedHssAccess (T := T) (m := m) (qD := qD) (W := W)
    let rU := liftAdvOp (m := m) (purifiedRouteCt (T := T) (m := m) (qD := qD) (W := W) ct0)
    let ctrlOp := fun r k => liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W)
      (ctrlBlockUnitary A O_dec r k)
    let otherOp := fun j => liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W)
      (liftLeft (multiXorOracle j (tbl j)))
    let hssClean := ctHssCleanOp acc (fun z => slotsOf (acc.getX z)) (fun z => dfltOf (acc.getX z))
      (fun z y => by simp [acc.getX_setY]) (fun z y => by simp [acc.getX_setY])
    ∀ a' b' z',
      ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean r' n hn φ
        (a', b', z', D) = 0 := by
  intro acc rU ctrlOp otherOp hssClean
  have hlr0 : ∀ (U : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
      QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD))
      (χ : QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
        DB T.Ct m)),
      (∀ a' b' z', χ (a', b', z', D) = 0) →
      ∀ a' b' z', liftPurifiedToCt U χ (a', b', z', D) = 0 := by
    intro U χ hχ a' b' z'
    dsimp only [liftPurifiedToCt]; rw [liftAdvOp_apply]
    dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (WithLp.toLp 2 fun p' => χ (a', b', p', D)) = 0 by ext p'; exact hχ _ _ _, map_zero]; rfl
  induction n with
  | zero => exact hlr0 _ φ hφ
  | succ n ih =>
    intro a' b' z'
    have hih := ih (Nat.le_of_succ_le hn)
    have hs0 : ∀ a'' b'' z'', ((match (A.sched r')[n] with
        | .H_ct => rU.comp ((stdO m).comp rU)
        | .H_ss => hssClean
        | j => otherOp j)
        (ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean
          r' n (Nat.le_of_succ_le hn) φ)) (a'', b'', z'', D) = 0 := fun a'' b'' z'' => by
      cases (A.sched r')[n] with
      | H_ct =>
        simp only [LinearMap.comp_apply, rU, liftAdvOp_apply, purifiedRouteCt,
          involUnitary_apply, stdO, LinearMap.coe_mk, AddHom.coe_mk]
        cases D (swapVal ct0 (z''.1.1 .H_ct).1 a'') <;> exact hih _ _ _
      | H_ss => simp only [hssClean, ctHssCleanOp, involUnitary_apply]; exact hih _ _ _
      | H_div | H_fb | H_pk | H_FO | H_KDF => exact hlr0 _ _ hih a'' b'' z''
    exact hlr0 _ _ hs0 a' b' z'

omit [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
/-- **Tightened `hCt` pair-collision bound without `2 * (M + 1) * q_ss` in the cubic term.**
Purifies `hCt` directly as a compressed database `D_ct` and swaps `.H_ss` from decompressing at
most `rMax` distinct `T.Ct` slots to reading `D_ct` diagonally via `norm_ctHssCompOp_sub_clean_le`,
giving `32 * q_ct^3 / 2^m + 288 * N / 2^m + 64 * rMax * q_ss^2 / 2^m`. -/
private theorem hct_pair_coll_prob_tight_le {N rMax : ℕ}
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (slotsOf : (T.Msg × T.CtHash) → List (T.Ct × Finset (BitVec m) × BitVec m))
    (dfltOf : (T.Msg × T.CtHash) → BitVec m)
    (hnodup : ∀ x, ((slotsOf x).map Prod.fst).Nodup)
    (hlen : ∀ x, (slotsOf x).length ≤ rMax)
    (hcard1 : ∀ x t, t ∈ slotsOf x → t.2.1.card ≤ 1)
    (c₁ c₂ : Fin N → (Fin qD → Option (DecapQuery T)) → T.Ct) :
    let tblH (hCt : T.Ct → BitVec m) : LiveTables T m := fun
      | .H_ct => hCt
      | .H_ss => fun x => firstMatchVec (slotsOf x) (dfltOf x) (fun p => some (hCt p))
      | j => tbl j
    let qCt : ℕ := totalQueryCount A.sched .H_ct
    let qSs : ℕ := totalQueryCount A.sched .H_ss
    (∑ hCt : T.Ct → BitVec m,
      ∑ qs : Fin qD → DecapQuery T,
        if ∃ k : Fin N, c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
            hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))
        then ‖branchStateAux A (tblH hCt) O_dec qD (le_refl qD) qs‖ ^ 2
        else 0) / (Fintype.card (T.Ct → BitVec m) : ℝ) ≤
      32 * (qCt : ℝ) ^ 3 / (2 ^ m : ℝ) +
        288 * (N : ℝ) / (2 ^ m : ℝ) +
        64 * (rMax : ℝ) * (qSs : ℝ) ^ 2 / (2 ^ m : ℝ) := by
  intro tblH qCt qSs
  let acc := purifiedHssAccess (T := T) (m := m) (qD := qD) (W := W)
  let rU := liftAdvOp (m := m) (purifiedRouteCt (T := T) (m := m) (qD := qD) (W := W) ct0)
  let ctrlOp := fun r k => liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W)
    (ctrlBlockUnitary A O_dec r k)
  let otherOp := fun j => liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W)
    (liftLeft (multiXorOracle j (tbl j)))
  let recOp := fun r => liftPurifiedToCt (T := T) (m := m) (qD := qD) (W := W)
    (recordQueryUnitary (A.queryExtract r) r)
  let hssComp := ctHssCompOp acc (fun z => slotsOf (acc.getX z)) (fun z => dfltOf (acc.getX z))
    (fun z y => by simp [acc.getX_setY]) (fun z y => by simp [acc.getX_setY])
  let hssClean := ctHssCleanOp acc (fun z => slotsOf (acc.getX z)) (fun z => dfltOf (acc.getX z))
    (fun z y => by simp [acc.getX_setY]) (fun z y => by simp [acc.getX_setY])
  let init0 : QState (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) :=
    WithLp.toLp 2 fun ⟨a, b, z⟩ => if a = ct0 ∧ b = 0#m then purifiedInit A z else 0
  let init := tensorDB init0 (QState.basis (emptyDB T.Ct m))
  have hinit_norm : ‖init‖ = 1 := by
    have h0 : ‖init0‖ = 1 := by
      have hsq : ‖init0‖ ^ 2 = 1 := by
        rw [QState.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single ct0]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single 0#m]
          · simp only [init0, and_self, ↓reduceIte]
            rw [← QState.norm_sq_eq, norm_purifiedInit, one_pow]
          · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [init0, hb]
          · simp
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [init0, ha]
        · simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    rw [norm_tensorDB, h0, show ‖QState.basis (emptyDB T.Ct m)‖ = 1 by
      have hsq : ‖QState.basis (emptyDB T.Ct m)‖ ^ 2 = 1 := by
        rw [QState.norm_sq_eq, Finset.sum_eq_single (emptyDB T.Ct m)]
        · simp [QState.basis]
        · intro _ _ h; simp [QState.basis, h]
        · simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq), mul_one]
  have hinit_supp : dbSupportLe 0 init := fun _ _ _ D hgt => by
    have hne : D ≠ emptyDB T.Ct m := fun e => by subst e; simp [dbSize, emptyDB] at hgt
    simp [init, tensorDB_apply, QState.basis, EuclideanSpace.single, hne.symm]
  let stComp := ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((compO m).comp rU)) hssComp recOp init qD (le_refl qD)
  let stClean := ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((compO m).comp rU)) hssClean recOp init qD (le_refl qD)
  let stStd := ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean recOp init qD (le_refl qD)
  have hctrl_u : ∀ r k, IsUnitary (ctrlOp r k) :=
    fun r k => liftPurifiedToCt_isUnitary (ctrlBlockUnitary_isUnitary A O_dec r k)
  have hother_u : ∀ j, IsUnitary (otherOp j) := fun j =>
    liftPurifiedToCt_isUnitary (liftLeft_isUnitary
      (multiXorOracle_isUnitary (dom := xiphosQDom T) (outBits := fun _ => m) (W := W) j (tbl j)))
  have hrec_u : ∀ r, IsUnitary (recOp r) :=
    fun r => liftPurifiedToCt_isUnitary (recordQueryUnitary_isUnitary (A.queryExtract r) r)
  have hrU_u : IsUnitary rU := liftAdvOp_isUnitary (purifiedRouteCt_isUnitary ct0)
  have hct_u : IsUnitary (rU.comp ((compO m).comp rU)) := hrU_u.comp ((compO_isUnitary m).comp hrU_u)
  have hssComp_u : IsUnitary hssComp := ctHssCompOp_isUnitary acc _ _ _ _
  have hssClean_u : IsUnitary hssClean := ctHssCleanOp_isUnitary acc _ _ _ _
  -- `decompAllLift m` intertwines `stComp` with `stStd` on `decompAllLift m init`.
  have hstd_eq : ∀ r (hr : r ≤ qD),
      decompAllLift m (ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((compO m).comp rU))
        hssComp recOp init r hr) =
      ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
        hssClean recOp (decompAllLift m init) r hr := by
    have hblk : ∀ r n hn ψ,
        decompAllLift m (ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((compO m).comp rU)) hssComp r n hn ψ) =
        ctBlockOpAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU)) hssClean r n hn (decompAllLift m ψ) := by
      intro r n; induction n with
      | zero => intro _ ψ; exact liftAdvOp_comm_decompAllLift _ ψ
      | succ n ih =>
        intro hn ψ
        change decompAllLift m (liftAdvOp _ _) = liftAdvOp _ _
        rw [liftAdvOp_comm_decompAllLift]
        congr 1
        have hstep : ∀ φ,
            decompAllLift m ((match (A.sched r)[n] with
              | .H_ct => rU.comp ((compO m).comp rU)
              | .H_ss => hssComp
              | j => otherOp j) φ) =
            (match (A.sched r)[n] with
              | .H_ct => rU.comp ((stdO m).comp rU)
              | .H_ss => hssClean
              | j => otherOp j) (decompAllLift m φ) := fun φ => by
          cases (A.sched r)[n] with
          | H_ct =>
            dsimp only [LinearMap.comp_apply, rU]
            rw [liftAdvOp_comm_decompAllLift, decompAllLift_compO, liftAdvOp_comm_decompAllLift]
          | H_ss => exact decompAllLift_ctHssCompOp acc _ _ _ _ (fun z => hnodup (acc.getX z)) φ
          | H_div | H_fb | H_pk | H_FO | H_KDF => exact liftAdvOp_comm_decompAllLift _ φ
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        exact (hstep _).trans (congrArg _ (ih (Nat.le_of_succ_le hn) ψ))
    intro r; induction r with
    | zero => intro _; exact hblk _ _ _ init
    | succ r ih =>
      intro hr; dsimp only [ctStateAtAux]
      rw [hblk, show decompAllLift m (recOp ⟨r, hr⟩ _) = recOp ⟨r, hr⟩ (decompAllLift m _) from
        liftAdvOp_comm_decompAllLift _ _, ih (Nat.le_of_succ_le hr)]
  have hrec_ap : ∀ r χ a' b' z' D',
      recOp r χ (a', b', z', D') =
        recordQueryUnitary (A.queryExtract r) r
          (WithLp.toLp 2 fun z'' => χ (a', b', z'', D')) z' := fun _ _ _ _ _ _ => by
    dsimp only [recOp, liftPurifiedToCt]; rw [liftAdvOp_apply]; rfl
  -- On each total fiber `D = some ∘ hCt`, `ctStateAtAux ... (decompAllLift m init)` equals
  -- `(1 / √|H|) * purifiedStateAt A (tblH hCt) O_dec`.
  have hfib_std : ∀ (hCt : T.Ct → BitVec m) (r : ℕ) (hr : r ≤ qD) (a : T.Ct) (b : BitVec m) z,
      ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
        hssClean recOp (decompAllLift m init) r hr (a, b, z, fun p => some (hCt p)) =
      ((1 / Real.sqrt (Fintype.card (T.Ct → BitVec m) : ℝ) : ℝ) : ℂ) *
        (if a = ct0 ∧ b = 0#m then purifiedStateAt A (tblH hCt) O_dec r hr z else 0) := by
    intro hCt
    set DH : DB T.Ct m := fun p => some (hCt p)
    set invC : ℂ := ((1 / Real.sqrt (Fintype.card (T.Ct → BitVec m) : ℝ) : ℝ) : ℂ)
    intro r; induction r with
    | zero =>
      intro _ a b z
      refine ctBlockOpAux_std_fiber A ct0 tbl O_dec slotsOf dfltOf hCt
        ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) (decompAllLift m init) (purifiedInit A)
        (fun a' b' z' => ?_) a b z
      rw [decompAllLift_apply]
      have htot : ∀ p : T.Ct, (DH p).isSome := fun _ => rfl
      change decompAll m (WithLp.toLp 2 fun D' => init (a', b', z', D')) DH = _
      have heq : (WithLp.toLp 2 fun D' => init (a', b', z', D')) =
          (if a' = ct0 ∧ b' = 0#m then purifiedInit A z' else 0) • QState.basis (emptyDB T.Ct m) := by
        ext D'; by_cases h : a' = ct0 ∧ b' = 0#m <;> simp [init, init0, tensorDB_apply, h]
      rw [heq, map_smul, PiLp.smul_apply, smul_eq_mul, decompAll_emptyDB_apply,
        ite_eq_left htot]; ring
    | succ r ih =>
      intro hr a b z
      refine ctBlockOpAux_std_fiber A ct0 tbl O_dec slotsOf dfltOf hCt
        ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
        (recOp ⟨r, hr⟩ (ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
          hssClean recOp (decompAllLift m init) r (Nat.le_of_succ_le hr)))
        (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩
          (purifiedStateAt A (tblH hCt) O_dec r (Nat.le_of_succ_le hr)))
        (fun a' b' z' => ?_) a b z
      have hih := ih (Nat.le_of_succ_le hr)
      rw [hrec_ap]
      have heq : (WithLp.toLp 2 fun z'' =>
          ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
            hssClean recOp (decompAllLift m init) r (Nat.le_of_succ_le hr) (a', b', z'', DH)) =
          if a' = ct0 ∧ b' = 0#m then
            invC • purifiedStateAt A (tblH hCt) O_dec r (Nat.le_of_succ_le hr)
          else 0 := by
        ext z''; rw [hih]; by_cases h : a' = ct0 ∧ b' = 0#m <;> simp [h]
      rw [heq]
      by_cases h : a' = ct0 ∧ b' = 0#m
      · simp only [h, and_self, ↓reduceIte, map_smul]; rfl
      · simp only [h, ↓reduceIte, map_zero, mul_zero]; rfl
  -- Relate the LHS sum to `measProb (coordProj S) (decompAllLift m stComp)`.
  let S : Set (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
      DB T.Ct m) :=
    {p | ∃ k : Fin N, c₁ k p.2.2.1.2 ≠ c₂ k p.2.2.1.2 ∧
      ∃ v : BitVec m, p.2.2.2 (c₁ k p.2.2.1.2) = some v ∧ p.2.2.2 (c₂ k p.2.2.1.2) = some v}
  let _ : DecidablePred (· ∈ S) := fun _ => Classical.propDecidable _
  have hnot_tot_zero : ∀ r (hr : r ≤ qD) a b z D, ¬ (∀ p : T.Ct, (D p).isSome) →
      ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
        hssClean recOp (decompAllLift m init) r hr (a, b, z, D) = 0 := by
    intro r hr a b z D hnt
    induction r generalizing a b z with
    | zero =>
      refine ctBlockOpAux_std_zero A ct0 tbl O_dec slotsOf dfltOf D
        ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) (decompAllLift m init) (fun a' b' z' => ?_) a b z
      rw [decompAllLift_apply]
      change decompAll m (WithLp.toLp 2 fun D' => init (a', b', z', D')) D = 0
      have heq : (WithLp.toLp 2 fun D' => init (a', b', z', D')) =
          (if a' = ct0 ∧ b' = 0#m then purifiedInit A z' else 0) • QState.basis (emptyDB T.Ct m) := by
        ext D'; by_cases h : a' = ct0 ∧ b' = 0#m <;> simp [init, init0, tensorDB_apply, h]
      rw [heq, map_smul, PiLp.smul_apply, smul_eq_mul, decompAll_emptyDB_apply,
        ite_eq_right hnt, mul_zero]
    | succ r ih =>
      refine ctBlockOpAux_std_zero A ct0 tbl O_dec slotsOf dfltOf D
        ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) _ (fun a' b' z' => ?_) a b z
      rw [hrec_ap]
      rw [show (WithLp.toLp 2 fun z'' =>
          ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
            hssClean recOp (decompAllLift m init) r (Nat.le_of_succ_le hr) (a', b', z'', D)) = 0 by
        ext z''; exact ih (Nat.le_of_succ_le hr) _ _ _, map_zero]; rfl
  have hlhs_eq : (∑ hCt : T.Ct → BitVec m,
      ∑ qs : Fin qD → DecapQuery T,
        if ∃ k : Fin N, c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
            hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))
        then ‖branchStateAux A (tblH hCt) O_dec qD (le_refl qD) qs‖ ^ 2
        else 0) / (Fintype.card (T.Ct → BitVec m) : ℝ) =
      measProb (coordProj S) (decompAllLift m stComp) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [hstd_eq qD (le_refl qD), measProb, QState.norm_sq_eq]
    have htot_sum : ∑ p : T.Ct × BitVec m ×
        PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD × DB T.Ct m,
        ‖coordProj S (ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
          hssClean recOp (decompAllLift m init) qD (le_refl qD)) p‖ ^ 2 =
        ∑ hCt : T.Ct → BitVec m, ∑ z : PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD,
          ‖coordProj S (ctStateAtAux A.sched ctrlOp otherOp (rU.comp ((stdO m).comp rU))
            hssClean recOp (decompAllLift m init) qD (le_refl qD)) (ct0, 0#m, z, fun p => some (hCt p))‖ ^ 2 := by
      have hre : ∀ (f : T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
          DB T.Ct m → ℝ),
          ∑ p, f p = ∑ D : DB T.Ct m, ∑ a : T.Ct, ∑ b : BitVec m, ∑ z, f (a, b, z, D) := fun f => by
        let e : (T.Ct × BitVec m × PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
            DB T.Ct m) ≃ DB T.Ct m × (T.Ct × BitVec m ×
            PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) :=
          { toFun := fun p => (p.2.2.2, (p.1, p.2.1, p.2.2.1))
            invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
        have hsum_e := Fintype.sum_equiv e f
          (fun q => f (q.2.1, q.2.2.1, q.2.2.2, q.1)) (fun ⟨_, _, _, _⟩ => rfl)
        rw [hsum_e]
        simp only [Fintype.sum_prod_type]
      rw [hre, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : DB T.Ct m => ∀ p, (D p).isSome)]
      have h0 : ∑ D ∈ Finset.univ.filter (fun D : DB T.Ct m => ¬ ∀ p, (D p).isSome),
          ∑ a, ∑ b, ∑ z, ‖coordProj S _ (a, b, z, D)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun z _ => by
            rw [coordProj_apply]; split_ifs
            · rw [hnot_tot_zero qD (le_refl qD) a b z D (Finset.mem_filter.mp hD).2,
                norm_zero, zero_pow (by decide)]
            · rw [norm_zero, zero_pow (by decide)]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun D hD p => (D p).get ((Finset.mem_filter.mp hD).2 p))
        (fun _ _ => Finset.mem_univ _)
        (fun D₁ hD₁ D₂ hD₂ heq => funext fun p => by
          have := congrFun heq p
          exact (Option.some_get ((Finset.mem_filter.mp hD₁).2 p)).symm.trans
            ((congrArg some this).trans (Option.some_get ((Finset.mem_filter.mp hD₂).2 p))))
        (fun hCt _ => ⟨fun p => some (hCt p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
        (fun D hD => ?_)
      have hD_eq : D = fun p => some ((D p).get ((Finset.mem_filter.mp hD).2 p)) :=
        funext fun p => (Option.some_get ((Finset.mem_filter.mp hD).2 p)).symm
      rw [Finset.sum_eq_single ct0]
      · rw [Finset.sum_eq_single 0#m]
        · exact Finset.sum_congr rfl fun z _ => by conv_lhs => rw [hD_eq]
        · intro b _ hb; exact Finset.sum_eq_zero fun z _ => by
            rw [coordProj_apply]; split_ifs
            · rw [hD_eq, hfib_std _ qD (le_refl qD) ct0 b z, ite_eq_right (fun h => hb h.2),
                mul_zero, norm_zero, zero_pow (by decide)]
            · rw [norm_zero, zero_pow (by decide)]
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun z _ => by
          rw [coordProj_apply]; split_ifs
          · rw [hD_eq, hfib_std _ qD (le_refl qD) a b z, ite_eq_right (fun h => ha h.1),
              mul_zero, norm_zero, zero_pow (by decide)]
          · rw [norm_zero, zero_pow (by decide)]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [htot_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun hCt _ => ?_
    rw [Fintype.sum_prod_type_right,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun rec : Fin qD → Option (DecapQuery T) => ∃ qs, rec = partialRecord qs)]
    have h0 : ∑ rec ∈ Finset.univ.filter (fun rec : Fin qD → Option (DecapQuery T) => ¬ ∃ qs, rec = partialRecord qs),
        ∑ s, ‖coordProj S _ (ct0, 0#m, (s, rec), fun p => some (hCt p))‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun s _ => by
        rw [coordProj_apply]; split_ifs
        · rw [hfib_std hCt qD (le_refl qD) ct0 0#m (s, rec), ite_eq_left ⟨rfl, rfl⟩,
            (purifiedStateAt_eq_branchState A (tblH hCt) O_dec qD (le_refl qD)).2 rec
              (Finset.mem_filter.mp hrec).2 s]; simp
        · simp
    rw [h0, add_zero, Finset.sum_div]
    refine Finset.sum_bij (fun qs _ => partialRecord qs)
      (fun qs _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨qs, rfl⟩⟩)
      (fun qs₁ _ qs₂ _ h => funext fun k => by
        have := congrFun h k; simpa [partialRecord, k.isLt] using this)
      (fun rec hrec => let ⟨qs, hqs⟩ := (Finset.mem_filter.mp hrec).2; ⟨qs, Finset.mem_univ _, hqs.symm⟩)
      (fun qs _ => ?_)
    have hiff : (∃ k : Fin N, c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
          hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))) ↔
        (∃ k : Fin N, c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
          ∃ v : BitVec m, some (hCt (c₁ k (partialRecord qs))) = some v ∧
            some (hCt (c₂ k (partialRecord qs))) = some v) :=
      exists_congr fun _ => and_congr_right fun _ =>
        ⟨fun h => ⟨_, rfl, congrArg some h.symm⟩,
         fun ⟨_, h1, h2⟩ => (Option.some.inj h1).trans (Option.some.inj h2).symm⟩
    by_cases hb : ∃ k : Fin N, c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
        hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))
    · rw [ite_eq_left hb, QState.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [coordProj_apply, ite_eq_left (show _ ∈ S from hiff.mp hb),
        hfib_std hCt qD (le_refl qD) ct0 0#m (s, partialRecord qs), ite_eq_left ⟨rfl, rfl⟩,
        (purifiedStateAt_eq_branchState A (tblH hCt) O_dec qD (le_refl qD)).1 qs s,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        div_pow, one_pow, Real.sq_sqrt hcard_pos.le, one_div_mul_eq_div]
    · rw [ite_eq_right hb, zero_div]
      exact (Finset.sum_eq_zero fun s _ => by
        rw [coordProj_apply, ite_eq_right (show _ ∉ S from fun h => hb (hiff.mpr h))]; simp).symm
  -- Combine `pair_coll_of_dbColl_le`, `ctStateAtAux_coll_and_noColl_le`, and `norm_ctHssCompOp_sub_clean_le`.
  rw [hlhs_eq]
  have hdeq : decompAllLift m stComp =
      decompAllLift m stClean + decompAllLift m (stComp - stClean) := by
    rw [← map_add]; congr 1; abel
  have htri : measProb (coordProj S) (decompAllLift m stComp) ≤
      2 * measProb (coordProj S) (decompAllLift m stClean) + 2 * ‖stComp - stClean‖ ^ 2 := by
    unfold measProb; rw [hdeq, map_add]
    have h1 := norm_add_le (coordProj S (decompAllLift m stClean))
      (coordProj S (decompAllLift m (stComp - stClean)))
    have h2 : ‖coordProj S (decompAllLift m (stComp - stClean))‖ ≤ ‖stComp - stClean‖ :=
      ((coordProj_isProj S).norm_le _).trans_eq ((decompAllLift_isUnitary m).norm_eq _)
    have h3 : (‖coordProj S (decompAllLift m stClean)‖ + ‖stComp - stClean‖) ^ 2 ≤
        2 * ‖coordProj S (decompAllLift m stClean)‖ ^ 2 + 2 * ‖stComp - stClean‖ ^ 2 := by
      nlinarith [sq_nonneg (‖coordProj S (decompAllLift m stClean)‖ - ‖stComp - stClean‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add le_rfl h2)) 2).trans h3
  have hclean_n : ‖stClean‖ ^ 2 ≤ 1 := by
    have h := (ctStateAtAux_norm_le A.sched ctrlOp otherOp (rU.comp ((compO m).comp rU)) hssClean recOp
      (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
      (fun φ => (hct_u.norm_eq φ).le) (fun φ => (hssClean_u.norm_eq φ).le)
      (fun r φ => ((hrec_u r).norm_eq φ).le)).2 init qD (le_refl qD)
    rw [hinit_norm] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)
  have hcoll_clean : ‖dbCollisionProj stClean‖ ^ 2 ≤ 8 * (qCt : ℝ) ^ 3 / (2 ^ m : ℝ) := by
    have hcf : ∀ r k (P : DB T.Ct m → Prop) [DecidablePred P] φ,
        ctrlOp r k (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
          WithLp.toLp 2 fun t => if P t.2.2.2 then ctrlOp r k φ t else 0 :=
      fun r k _ _ φ => liftPurifiedToCt_fixDB (ctrlBlockUnitary A O_dec r k) _ φ
    have hof : ∀ j (P : DB T.Ct m → Prop) [DecidablePred P] φ,
        otherOp j (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
          WithLp.toLp 2 fun t => if P t.2.2.2 then otherOp j φ t else 0 :=
      fun j _ _ φ => liftPurifiedToCt_fixDB (liftLeft (multiXorOracle j (tbl j))) _ φ
    have hsf : ∀ (P : DB T.Ct m → Prop) [DecidablePred P] φ,
        hssClean (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
          WithLp.toLp 2 fun t => if P t.2.2.2 then hssClean φ t else 0 :=
      fun P _ φ => ctHssCleanOp_fixDB acc _ _ _ _ P φ
    have hrf : ∀ r (P : DB T.Ct m → Prop) [DecidablePred P] φ,
        recOp r (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
          WithLp.toLp 2 fun t => if P t.2.2.2 then recOp r φ t else 0 :=
      fun r _ _ φ => liftPurifiedToCt_fixDB (recordQueryUnitary (A.queryExtract r) r) _ φ
    have hc := (ctStateAtAux_coll_and_noColl_le A.sched ctrlOp otherOp hssClean recOp
      (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
      (fun φ => (hssClean_u.norm_eq φ).le) (fun r φ => ((hrec_u r).norm_eq φ).le)
      hcf hof hsf hrf (purifiedRouteCt ct0) (purifiedRouteCt_isUnitary ct0) init hinit_supp).1
    rw [hinit_norm, mul_one] at hc
    calc ‖dbCollisionProj stClean‖ ^ 2
        ≤ (2 * Real.sqrt 2 * (qCt : ℝ) * Real.sqrt ((qCt : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = 8 * (qCt : ℝ) ^ 3 / (2 ^ m : ℝ) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring
  have hpair_clean : measProb (coordProj S) (decompAllLift m stClean) ≤
      2 * (8 * (qCt : ℝ) ^ 3 / (2 ^ m : ℝ)) + 144 * (N : ℝ) / (2 ^ m : ℝ) := by
    convert pair_coll_of_dbColl_le (fun k z => c₁ k z.2) (fun k z => c₂ k z.2)
      stClean hclean_n hcoll_clean
  have hswap : ‖stComp - stClean‖ ^ 2 ≤ 32 * (rMax : ℝ) * (qSs : ℝ) ^ 2 / (2 ^ m : ℝ) := by
    have hd := ctStateAtAux_swap_hss_norm_le A.sched ctrlOp otherOp (rU.comp ((compO m).comp rU))
      hssComp hssClean recOp
      (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
      (fun φ => (hct_u.norm_eq φ).le) (fun φ => (hssComp_u.norm_eq φ).le)
      (fun φ => (hssClean_u.norm_eq φ).le) (fun r φ => ((hrec_u r).norm_eq φ).le)
      (by positivity : 0 ≤ 4 * Real.sqrt (2 * (rMax : ℝ) * (1 / (2 ^ m : ℝ))))
      (fun φ => norm_ctHssCompOp_sub_clean_le acc _ _ _ _
        (fun z => hnodup (acc.getX z)) (fun z => hlen (acc.getX z)) (by positivity)
        (fun z t ht => by
          have hc1 : (t.2.1.card : ℝ) ≤ 1 := by exact_mod_cast hcard1 (acc.getX z) t ht
          exact (div_le_div_of_nonneg_right hc1 (by positivity))) φ)
      init
    rw [hinit_norm, mul_one] at hd
    calc ‖stComp - stClean‖ ^ 2
        ≤ ((qSs : ℝ) * (4 * Real.sqrt (2 * (rMax : ℝ) * (1 / (2 ^ m : ℝ))))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = 32 * (rMax : ℝ) * (qSs : ℝ) ^ 2 / (2 ^ m : ℝ) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hfinal : 2 * measProb (coordProj S) (decompAllLift m stClean) + 2 * ‖stComp - stClean‖ ^ 2 ≤
      32 * (qCt : ℝ) ^ 3 / (2 ^ m : ℝ) +
        288 * (N : ℝ) / (2 ^ m : ℝ) +
        64 * (rMax : ℝ) * (qSs : ℝ) ^ 2 / (2 ^ m : ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_left hpair_clean (by norm_num))
      (mul_le_mul_of_nonneg_left hswap (by norm_num))).trans_eq (by ring)
  exact htri.trans hfinal

end TightHctPairColl

/-- **Tightened Hop G1c → G1d:** switches `ssX` from `programAt (m*, H_ct(ct*)) ss* (hSsOfQ ...)`
to `programAt ct* ss* hQ` by running `A` directly on compressed `D_ct`, eliminating the
`2 * (M + 1) * q_ss` factor from the cubic collision term. -/
theorem impl_game1c_to_game1d_tight_prob_le {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    |probImplG1c cfg A b - probImplG1d cfg A b| ≤
      pkeChallengeDfr cfg +
        32 * (A.qRO .H_ct : ℝ) ^ 3 / (2 ^ m : ℝ) +
        288 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ) +
        64 * ((M + 1 : ℕ) : ℝ) * (A.qRO .H_ss : ℝ) ^ 2 / (2 ^ m : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret; let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Fintype T.FoRand := T.fintypeFoRand
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.CtHash := T.decEqCtHash
  let F1 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ)) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  let F2 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
            (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
            hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  have hF1 : ∀ smp hCt hPk hFO, 0 ≤ F1 smp hCt hPk hFO ∧ F1 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by
      dsimp only [F1]; split_ifs
      · exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (Nat.cast_nonneg _),
          avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hF2 : ∀ smp hCt hPk hFO, 0 ≤ F2 smp hCt hPk hFO ∧ F2 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by
      dsimp only [F2]; split_ifs
      · exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (Nat.cast_nonneg _),
          avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _⟩
      · exact ⟨le_rfl, zero_le_one⟩
  let errCol : ℝ :=
    32 * (A.qRO .H_ct : ℝ) ^ 3 / (2 ^ m : ℝ) +
      288 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ) +
      64 * ((M + 1 : ℕ) : ℝ) * (A.qRO .H_ss : ℝ) ^ 2 / (2 ^ m : ℝ)
  have hper_smp : ∀ (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m),
      |(∑ hCt : T.Ct → BitVec m, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)| ≤
        (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
          errCol := fun smp hPk hFO => by
    have hCtpos : (0 : ℝ) < Fintype.card (T.Ct → BitVec m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    by_cases hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar
    · rw [ite_eq_right (not_not.mpr hcorr), zero_add]
      by_cases hnc : pkHashNoColl cfg smp hPk
      · have hrew : (∑ hCt : T.Ct → BitVec m, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ) =
            (∑ hQ : T.Ct → BitVec m,
              (∑ hCt : T.Ct → BitVec m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
                      (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
                      hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg)))) /
                (Fintype.card (T.Ct → BitVec m) : ℝ)) /
              (Fintype.card (T.Ct → BitVec m) : ℝ) := by
          have hsub : ∀ hCt, F1 smp hCt hPk hFO - F2 smp hCt hPk hFO =
              (∑ hQ, (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                  (implG1cTables cfg smp hCt hPk hFO hQ)
                  (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                  (implG1cTables cfg smp hCt hPk hFO hQ)
                  (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
                    (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
                    hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg)))) /
                (Fintype.card (T.Ct → BitVec m) : ℝ) := fun hCt => by
            dsimp only [F1, F2]
            simp only [hnc, ↓reduceIte]; rw [← sub_div, ← Finset.sum_sub_distrib]
          simp_rw [hsub, ← Finset.sum_div]; rw [Finset.sum_comm]
        rw [hrew]
        refine abs_avg_le_of_forall_abs_le _ errCol fun hQ => ?_
        let hFOe := smp.programHFO cfg hPk hFO
        let pks : Fin M → T.Pk := fun j => (smp.pubKeys cfg j).2
        let ct0 : T.Ct := smp.challengeCt cfg
        let rawSlotsOf (x : T.Msg × T.CtHash) : List (T.Ct × Finset (BitVec m) × BitVec m) :=
          let tgt : Finset (BitVec m) := {cfg.codec.toCtHashEquiv.symm x.2}
          (if x.1 = smp.mStar then [(ct0, tgt, smp.ssStarBits)] else []) ++
          (List.finRange M).filterMap fun j =>
            let ctJ := pubCtAt cfg pks hPk hFOe j x.1
            if cfg.alg.pkeDecrypt smp.secretVec ctJ = x.1 then some (ctJ, tgt, hQ ctJ) else none
        let slotsOf (x : T.Msg × T.CtHash) : List (T.Ct × Finset (BitVec m) × BitVec m) :=
          dedupFst (rawSlotsOf x)
        have hS_raw : ∀ x t, t ∈ rawSlotsOf x → t.2.1 = {cfg.codec.toCtHashEquiv.symm x.2} := by
          intro x t ht
          rcases List.mem_append.mp ht with h1 | h2
          · by_cases hm : x.1 = smp.mStar
            · simp [hm] at h1; subst h1; rfl
            · simp [hm] at h1
          · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
            by_cases hd : cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j x.1) = x.1
            · simp [hd] at hj; subst hj; rfl
            · simp [hd] at hj
        have hnodup : ∀ x, ((slotsOf x).map Prod.fst).Nodup := fun x => dedupFst_nodup _
        have hlen : ∀ x, (slotsOf x).length ≤ M + 1 := fun x => by
          refine (dedupFst_length_le _).trans ?_
          dsimp only [rawSlotsOf]
          rw [List.length_append]
          have h1 : (if x.1 = smp.mStar then [(ct0, ({cfg.codec.toCtHashEquiv.symm x.2} : Finset (BitVec m)),
              smp.ssStarBits)] else []).length ≤ 1 := by split_ifs <;> simp
          have h2 : ((List.finRange M).filterMap fun j =>
              let ctJ := pubCtAt cfg pks hPk hFOe j x.1
              if cfg.alg.pkeDecrypt smp.secretVec ctJ = x.1 then
                some (ctJ, ({cfg.codec.toCtHashEquiv.symm x.2} : Finset (BitVec m)), hQ ctJ)
              else none).length ≤ M := by
            have hfm : ∀ (f : Fin M → Option (T.Ct × Finset (BitVec m) × BitVec m)) (l : List (Fin M)),
                (l.filterMap f).length ≤ l.length := fun f l => by
              induction l with
              | nil => simp
              | cons a rs ih =>
                simp only [List.filterMap_cons, List.length_cons]
                cases f a <;> simp [Nat.le_succ_of_le ih, Nat.succ_le_succ ih]
            exact (hfm _ _).trans_eq List.length_finRange
          exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_comm 1 M)
        have hcard1 : ∀ x t, t ∈ slotsOf x → t.2.1.card ≤ 1 := fun x t ht => by
          rw [hS_raw x t (dedupFst_mem ht), Finset.card_singleton]
        let tbl0 : LiveTables T m := fun
          | .H_div => smp.hDiv | .H_ct => fun _ => 0#m | .H_ss => smp.hSs
          | .H_fb => smp.hFb | .H_pk => hPk | .H_FO => hFOe | .H_KDF => smp.programHKdf cfg
        let O_d := decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
          (programAt ct0 smp.ssStarBits hQ) hPk hFOe (smp.programHKdf cfg)
        let c₁ : Fin (qD * (M + 1)) → (Fin qD → Option (DecapQuery T)) → T.Ct := fun k rec =>
          match rec (finProdFinEquiv.symm k).1 with
          | none => ct0 | some q => q.ctX
        let c₂ : Fin (qD * (M + 1)) → (Fin qD → Option (DecapQuery T)) → T.Ct := fun k rec =>
          match rec (finProdFinEquiv.symm k).1 with
          | none => ct0
          | some q =>
            Fin.cases ct0 (fun j => pubCtAt cfg pks hPk hFOe j (cfg.alg.pkeDecrypt smp.secretVec q.ctX))
              (finProdFinEquiv.symm k).2
        have hfm_list : ∀ (hCt : T.Ct → BitVec m) (msg : T.Msg) (cth : T.CtHash) (js : List (Fin M)),
            firstMatchVec (js.filterMap fun j =>
              let ctJ := pubCtAt cfg pks hPk hFOe j msg
              if cfg.alg.pkeDecrypt smp.secretVec ctJ = msg then
                some (ctJ, ({cfg.codec.toCtHashEquiv.symm cth} : Finset (BitVec m)), hQ ctJ)
              else none) (smp.hSs (msg, cth)) (fun p => some (hCt p)) =
            match js.find? (fun j =>
              decide (cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg ∧
                cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth)) with
            | some j => hQ (pubCtAt cfg pks hPk hFOe j msg)
            | none => smp.hSs (msg, cth) := fun hCt msg cth js => by
          induction js with
          | nil => rfl
          | cons j rest ih =>
            dsimp only [List.filterMap_cons, List.find?_cons]
            by_cases hd : cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg
            · rw [ite_eq_left hd]
              by_cases hc : cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth
              · have hmem : hCt (pubCtAt cfg pks hPk hFOe j msg) ∈
                    ({cfg.codec.toCtHashEquiv.symm cth} : Finset (BitVec m)) := by
                  rw [Finset.mem_singleton, ← hc, Equiv.symm_apply_apply]
                simp [firstMatchVec, hmem, hd, hc]
              · have hnmem : hCt (pubCtAt cfg pks hPk hFOe j msg) ∉
                    ({cfg.codec.toCtHashEquiv.symm cth} : Finset (BitVec m)) := by
                  rw [Finset.mem_singleton]; intro e; exact hc (by rw [e, Equiv.apply_symm_apply])
                simp [firstMatchVec, hnmem, hd, hc, ih]
            · rw [ite_eq_right hd]; simp [hd, ih]
        have htbl_eq : ∀ hCt : T.Ct → BitVec m,
            (fun j => match j with
              | .H_ct => hCt
              | .H_ss => fun x => firstMatchVec (slotsOf x) (smp.hSs x) (fun p => some (hCt p))
              | j => tbl0 j) = implG1cTables cfg smp hCt hPk hFO hQ := fun hCt =>
          funext fun j => by
            cases j with
            | H_ss =>
              funext ⟨msg, cth⟩
              dsimp only [slotsOf]
              rw [firstMatchVec_dedupFst (rawSlotsOf (msg, cth)) (smp.hSs (msg, cth))
                (fun p => some (hCt p)) {cfg.codec.toCtHashEquiv.symm cth} (hS_raw (msg, cth))]
              dsimp only [rawSlotsOf, implG1cTables, programAt, HonestSample.challengeSsKey,
                HonestSample.challengeCth, pks, hFOe, ct0]
              rw [Function.update_apply]
              by_cases hm : msg = smp.mStar
              · rw [ite_eq_left hm, List.singleton_append]
                by_cases hc : cth = cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))
                · simp [firstMatchVec, hm, hc]
                · have hnmem : hCt (smp.challengeCt cfg) ∉
                      ({cfg.codec.toCtHashEquiv.symm cth} : Finset (BitVec m)) := by
                    rw [Finset.mem_singleton]; intro e; exact hc (by rw [e, Equiv.apply_symm_apply])
                  have hne : (msg, cth) ≠ (smp.mStar, cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))) :=
                    fun e => hc (congrArg Prod.snd e)
                  simp only [firstMatchVec, hnmem, ↓reduceIte, hne]
                  rw [hfm_list hCt msg cth (List.finRange M)]
                  change _ = Sum.elim hQ smp.hSs (hSsSlot cfg smp hCt hPk hFOe (msg, cth))
                  dsimp only [hSsSlot, firstGoodPublishedIdx]
                  cases hf : (List.finRange M).find? (fun j =>
                    decide (cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg ∧
                      cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth)) <;>
                    simp [hFOe, pks]
              · have hne : (msg, cth) ≠ (smp.mStar, cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))) :=
                  fun e => hm (congrArg Prod.fst e)
                rw [ite_eq_right hm, List.nil_append, ite_eq_right hne, hfm_list]
                change _ = Sum.elim hQ smp.hSs (hSsSlot cfg smp hCt hPk hFOe (msg, cth))
                dsimp only [hSsSlot, firstGoodPublishedIdx]
                cases hf : (List.finRange M).find? (fun j =>
                  decide (cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg ∧
                    cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth)) <;>
                  simp [hFOe, pks]
            | _ => rfl
        have hagree : ∀ (hCt : T.Ct → BitVec m) (q : DecapQuery T),
            (¬ ∃ slot : Fin (M + 1),
              let p₁ := q.ctX
              let p₂ := Fin.cases ct0 (fun j => pubCtAt cfg pks hPk hFOe j
                (cfg.alg.pkeDecrypt smp.secretVec q.ctX)) slot
              p₁ ≠ p₂ ∧ hCt p₁ = hCt p₂) →
            decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ q = O_d q := fun hCt q hno => by
          dsimp only [decapU12PubG1cOracle, O_d, decapU12ValidHqOracle]
          by_cases hqs : q = smp.challengeQuery cfg b
          · rw [ite_eq_left hqs, ite_eq_left hqs]
          · rw [ite_eq_right hqs, ite_eq_right hqs]
            set msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
            set cth := cfg.codec.toCtHashEquiv (hCt q.ctX)
            have hss_eq_of_hit : (q.ctX = ct0 ∨ ∃ j : Fin M, q.ctX = pubCtAt cfg pks hPk hFOe j msg) →
                implG1cTables cfg smp hCt hPk hFO hQ .H_ss (msg, cth) =
                  programAt ct0 smp.ssStarBits hQ q.ctX := fun hhit => by
              rcases hhit with hcteq | ⟨j, hjeq⟩
              · have hmsg_eq : msg = smp.mStar := by
                  rw [show msg = cfg.alg.pkeDecrypt smp.secretVec q.ctX from rfl, hcteq, hcorr]
                have hcth_eq : cth = cfg.codec.toCtHashEquiv (hCt ct0) := by simp [cth, hcteq]
                dsimp only [implG1cTables, programAt, HonestSample.challengeSsKey, HonestSample.challengeCth]
                rw [Function.update_apply, Function.update_apply,
                  ite_eq_left (Prod.ext hmsg_eq hcth_eq), ite_eq_left hcteq]
              · by_cases hcteq : q.ctX = ct0
                · have hmsg_eq : msg = smp.mStar := by
                    rw [show msg = cfg.alg.pkeDecrypt smp.secretVec q.ctX from rfl, hcteq, hcorr]
                  have hcth_eq : cth = cfg.codec.toCtHashEquiv (hCt ct0) := by simp [cth, hcteq]
                  dsimp only [implG1cTables, programAt, HonestSample.challengeSsKey, HonestSample.challengeCth]
                  rw [Function.update_apply, Function.update_apply,
                    ite_eq_left (Prod.ext hmsg_eq hcth_eq), ite_eq_left hcteq]
                · have hne_key : (msg, cth) ≠ smp.challengeSsKey cfg hCt := fun heq =>
                    hno ⟨0, hcteq, cfg.codec.toCtHashEquiv.injective (congrArg Prod.snd heq)⟩
                  have hdec_j : cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg := by
                    rw [← hjeq]
                  have hcth_j : cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth := by
                    rw [← hjeq]
                  obtain ⟨j₀, hj₀⟩ := firstGoodPublishedIdx_isSome_of_exists cfg smp hCt hPk hFOe hdec_j hcth_j
                  have hsp := firstGoodPublishedIdx_spec cfg smp hCt hPk hFOe hj₀
                  have hqeq : pubCtAt cfg pks hPk hFOe j₀ msg = q.ctX := by
                    by_contra hne
                    exact hno ⟨j₀.succ, Ne.symm hne, (cfg.codec.toCtHashEquiv.injective hsp.2).symm⟩
                  dsimp only [implG1cTables, programAt]
                  rw [Function.update_apply, Function.update_apply, ite_eq_right hne_key,
                    ite_eq_right hcteq, hSsOfQ_of_some cfg smp hCt hPk hFOe smp.hSs hQ hj₀, hqeq]
            by_cases hhit : q.ctX = ct0 ∨ ∃ j : Fin M, q.ctX = pubCtAt cfg pks hPk hFOe j msg
            · have hss := hss_eq_of_hit hhit
              change (match cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                  (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                    cfg.codec.toSharedSecretEquiv (implG1cTables cfg smp hCt hPk hFO hQ .H_ss (msg, cth))))) q.aeadCt with
                | none => U12Outcome.botStage1
                | some pt => match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                  | none => U12Outcome.botStage1
                  | some j => if q.ctX = pubCtAt cfg pks hPk hFOe j msg then
                    match cfg.alg.checkNote cfg.ivkC q.epk pt with
                    | none => U12Outcome.botStage2 | some n => U12Outcome.note n else U12Outcome.botStage1) =
                (match cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                  (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                    cfg.codec.toSharedSecretEquiv (programAt ct0 smp.ssStarBits hQ q.ctX)))) q.aeadCt with
                | none => U12Outcome.botStage1
                | some pt => match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                  | none => U12Outcome.botStage1
                  | some j => if q.ctX = pubCtAt cfg pks hPk hFOe j msg then
                    match cfg.alg.checkNote cfg.ivkC q.epk pt with
                    | none => U12Outcome.botStage2 | some n => U12Outcome.note n else U12Outcome.botStage1)
              rw [hss]
            · have hboth_bot : ∀ (ss : T.SharedSecret),
                  (match cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                    (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt with
                  | none => U12Outcome.botStage1
                  | some pt => match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                    | none => U12Outcome.botStage1
                    | some j => if q.ctX = pubCtAt cfg pks hPk hFOe j msg then
                        match cfg.alg.checkNote cfg.ivkC q.epk pt with
                        | none => U12Outcome.botStage2 | some n => U12Outcome.note n
                      else U12Outcome.botStage1) = U12Outcome.botStage1 := fun ss => by
                cases cfg.alg.aeadDecrypt _ q.aeadCt with
                | none => rfl
                | some pt =>
                  dsimp only
                  cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                  | none => rfl
                  | some j => exact ite_eq_right fun heq => hhit (Or.inr ⟨j, heq⟩)
              exact (hboth_bot _).trans (hboth_bot _).symm
        calc |(∑ hCt : T.Ct → BitVec m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_d))) /
                (Fintype.card (T.Ct → BitVec m) : ℝ)|
            ≤ (∑ hCt : T.Ct → BitVec m,
                |interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_d)|) /
                (Fintype.card (T.Ct → BitVec m) : ℝ) := by
              rw [abs_div, abs_of_pos hCtpos]
              exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hCtpos.le
          _ ≤ (∑ hCt : T.Ct → BitVec m,
                ∑ qs : Fin qD → DecapQuery T,
                  if ∃ k : Fin (qD * (M + 1)),
                      c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
                      hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))
                  then ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_d) qD (le_refl qD) qs‖ ^ 2
                  else 0) / (Fintype.card (T.Ct → BitVec m) : ℝ) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ => ?_) hCtpos.le
              let BadQ (q : DecapQuery T) : Prop := ∃ slot : Fin (M + 1),
                let p₂ := Fin.cases ct0 (fun j => pubCtAt cfg pks hPk hFOe j
                  (cfg.alg.pkeDecrypt smp.secretVec q.ctX)) slot
                q.ctX ≠ p₂ ∧ hCt q.ctX = hCt p₂
              let _ : DecidablePred BadQ := fun _ => Classical.propDecidable _
              refine (interactiveProb_sub_guarded_le_transcriptHitProb
                (A.toInteractiveQAlg (honestView cfg smp b))
                (implG1cTables cfg smp hCt hPk hFO hQ) _ _ BadQ
                (fun q hnb => hagree hCt q hnb)).trans ?_
              unfold transcriptHitProb
              refine Finset.sum_le_sum fun qs _ => ?_
              have hiff : (∃ r : Fin qD, BadQ (qs r)) ↔
                  ∃ k : Fin (qD * (M + 1)),
                    c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
                    hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs)) := by
                constructor
                · rintro ⟨r, slot, hne, heq⟩
                  refine ⟨finProdFinEquiv (r, slot), ?_⟩
                  dsimp only [c₁, c₂]; rw [Equiv.symm_apply_apply]
                  dsimp only [partialRecord]; rw [dite_eq_left r.isLt]; exact ⟨hne, heq⟩
                · rintro ⟨k, hne, heq⟩
                  obtain ⟨⟨r, slot⟩, hk⟩ : ∃ p, finProdFinEquiv.symm k = p := ⟨_, rfl⟩
                  dsimp only [c₁, c₂] at hne heq; rw [hk] at hne heq
                  dsimp only [partialRecord] at hne heq; rw [dite_eq_left r.isLt] at hne heq
                  exact ⟨r, slot, hne, heq⟩
              by_cases hex : ∃ r : Fin qD, BadQ (qs r)
              · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
              · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]
          _ ≤ errCol := by
              have hpc := hct_pair_coll_prob_tight_le (A.toInteractiveQAlg (honestView cfg smp b))
                ct0 tbl0 (fun _ => O_d) slotsOf smp.hSs hnodup hlen hcard1 c₁ c₂
              refine le_trans (le_of_eq (congrArg (· / (Fintype.card (T.Ct → BitVec m) : ℝ))
                (Finset.sum_congr rfl fun hCt _ => by rw [← htbl_eq hCt]))) ?_
              exact hpc
      · simp only [F1, F2, hnc, ↓reduceIte, sub_self, Finset.sum_const_zero, zero_div, abs_zero]
        positivity
    · rw [ite_eq_left hcorr]
      refine (abs_avg_le_of_forall_abs_le (fun hCt => F1 smp hCt hPk hFO - F2 smp hCt hPk hFO) 1
        fun hCt => abs_sub_le_iff.mpr
          ⟨by linarith [(hF1 smp hCt hPk hFO).2, (hF2 smp hCt hPk hFO).1],
           by linarith [(hF2 smp hCt hPk hFO).2, (hF1 smp hCt hPk hFO).1]⟩).trans ?_
      linarith [show (0 : ℝ) ≤ errCol by positivity]
  rw [show probImplG1c cfg A b = honestFullAvg cfg F1 from rfl,
    show probImplG1d cfg A b = honestFullAvg cfg F2 from rfl]
  change |honestSampleAvg cfg (fun smp => avgCtPkFo (F1 smp)) -
      honestSampleAvg cfg (fun smp => avgCtPkFo (F2 smp))| ≤ _
  have hdiff : ∀ smp, |avgCtPkFo (F1 smp) - avgCtPkFo (F2 smp)| ≤
      (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
        errCol := fun smp => by
    have hPkpos : (0 : ℝ) < Fintype.card (T.Pk → BitVec m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    have hFOpos : (0 : ℝ) < Fintype.card (LiveFoTbl T m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    rw [avgCtPkFo_sub]; unfold avgCtPkFo
    rw [show (∑ hCt, ∑ hPk, ∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
          (Fintype.card (LiveFoTbl T m) : ℝ)) =
        (∑ hPk, ∑ hFO, (∑ hCt, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)) /
          ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) by
      simp_rw [← Finset.sum_div, div_div]
      rw [show (Fintype.card (T.Ct → BitVec m) : ℝ) *
            ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) =
          (Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
            (Fintype.card (LiveFoTbl T m) : ℝ) by ring]
      refine congrArg (· / _) ?_
      calc ∑ hCt, ∑ hPk, ∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)
          = ∑ hPk, ∑ hCt, ∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO) := Finset.sum_comm
        _ = ∑ hPk, ∑ hFO, ∑ hCt, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    rw [abs_div, abs_of_pos (mul_pos hPkpos hFOpos)]
    calc _ ≤ (∑ hPk, ∑ hFO, |(∑ hCt, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)|) /
            ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) :=
          div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
      _ ≤ (∑ _hPk : T.Pk → BitVec m, ∑ _hFO : LiveFoTbl T m,
            ((if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
              errCol)) / ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun hPk _ =>
            Finset.sum_le_sum fun hFO _ => hper_smp smp hPk hFO) (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hPkpos.ne', hFOpos.ne']
  have hmem : ∀ (F : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) → LiveFoTbl T m → ℝ),
      (∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1) →
      ∀ smp, 0 ≤ avgCtPkFo (F smp) ∧ avgCtPkFo (F smp) ≤ 1 := fun F hF smp =>
    ⟨by unfold avgCtPkFo; exact div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF _ _ _ _).1) (by positivity),
     (le_abs_self _).trans (abs_avgCtPkFo_le (F smp) 1 fun hCt hPk hFO => by
        rw [abs_of_nonneg (hF smp hCt hPk hFO).1]; exact (hF smp hCt hPk hFO).2)⟩
  have hsumm : ∀ G : HonestSample T m → ℝ, (∀ smp, 0 ≤ G smp ∧ G smp ≤ 1) →
      Summable fun smp => (honestSampleDist cfg smp).toReal * G smp := fun G hG =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun smp => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hG smp).2)
          (honestSampleDist cfg smp)).trans_eq (honestSampleDist cfg).tsum_coe)).congr fun smp => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG smp).1]
  have hsf := hsumm (fun smp =>
    if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0)
    fun _ => by split_ifs <;> norm_num
  have hsc : Summable fun smp => (honestSampleDist cfg smp).toReal * errCol :=
    (ENNReal.summable_toReal (by rw [(honestSampleDist cfg).tsum_coe]; exact ENNReal.one_ne_top)).mul_right errCol
  have hP1 : ∑' smp, (honestSampleDist cfg smp).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun smp =>
      ne_top_of_le_ne_top ENNReal.one_ne_top ((honestSampleDist cfg).coe_le_one smp),
      (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
  have hs1 := hsumm (fun smp => avgCtPkFo (F1 smp)) (hmem F1 hF1)
  have hs2 := hsumm (fun smp => avgCtPkFo (F2 smp)) (hmem F2 hF2)
  unfold honestSampleAvg
  rw [← hs1.tsum_sub hs2]
  calc |∑' smp, ((honestSampleDist cfg smp).toReal * avgCtPkFo (F1 smp) -
          (honestSampleDist cfg smp).toReal * avgCtPkFo (F2 smp))|
      ≤ ∑' smp, |(honestSampleDist cfg smp).toReal * (avgCtPkFo (F1 smp) - avgCtPkFo (F2 smp))| := by
        have h := norm_tsum_le_tsum_norm (hs1.sub hs2).norm
        exact (le_of_eq (Real.norm_eq_abs _).symm).trans (h.trans_eq (tsum_congr fun smp => by
          rw [Real.norm_eq_abs, ← mul_sub]))
    _ = ∑' smp, (honestSampleDist cfg smp).toReal * |avgCtPkFo (F1 smp) - avgCtPkFo (F2 smp)| :=
        tsum_congr fun smp => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑' smp, (honestSampleDist cfg smp).toReal *
          ((if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
            errCol) :=
        Summable.tsum_le_tsum (fun smp => mul_le_mul_of_nonneg_left (hdiff smp) ENNReal.toReal_nonneg)
          (((hs1.sub hs2).congr fun smp => by rw [← mul_sub]).abs.congr fun smp => by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
          (by simpa only [mul_add] using hsf.add hsc)
    _ = pkeChallengeDfr cfg + errCol := by
        simp_rw [mul_add]; rw [hsf.tsum_add hsc, tsum_mul_right, hP1, one_mul]
        unfold pkeChallengeDfr honestSampleAvg
        refine congrArg (· + errCol) (tsum_congr fun smp => rfl)
    _ = pkeChallengeDfr cfg +
          32 * (A.qRO .H_ct : ℝ) ^ 3 / (2 ^ m : ℝ) +
          288 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ) +
          64 * ((M + 1 : ℕ) : ℝ) * (A.qRO .H_ss : ℝ) ^ 2 / (2 ^ m : ℝ) := by
        dsimp only [errCol]; ring

end TightHop1cd

/-! ## Tightened `G1f_diag → G1g_rec` and capstone -/

section TightDiagToRecHelpers

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}

omit [Fintype X] in
private theorem decompListPair_apply_of_mem {xs : List X} (h : xs.Nodup)
    (ψ : QState (BitVec m × DB X m)) :
    decompListPair m xs (decompListPair m xs ψ) = ψ := by
  ext ⟨y, D⟩
  change decompList m xs (WithLp.toLp 2 fun D' =>
    decompListPair m xs ψ (y, D')) D = ψ (y, D)
  have h1 : (WithLp.toLp 2 fun D' => decompListPair m xs ψ (y, D')) =
      decompList m xs (WithLp.toLp 2 fun D' => ψ (y, D')) := rfl
  rw [h1, decompList_apply_self m h]

private theorem decompListPair_isUnitary (xs : List X) :
    IsUnitary (decompListPair (X := X) m xs) := fun φ ψ => by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simpa only [QState.inner_eq_sum, decompListPair, LinearMap.coe_mk, AddHom.coe_mk] using
    decompList_isUnitary m xs (WithLp.toLp 2 fun D => φ (y, D))
      (WithLp.toLp 2 fun D => ψ (y, D))

omit [Fintype X] in
private theorem decompListPair_comm_decompCoord {x : X} {xs : List X} (hx : x ∉ xs)
    (ψ : QState (BitVec m × DB X m)) :
    decompListPair m xs (decompListPair m [x] ψ) =
      decompListPair m [x] (decompListPair m xs ψ) := by
  ext ⟨y, D⟩
  change decompList m xs (decompCoord m x (WithLp.toLp 2 fun D' => ψ (y, D'))) D =
    decompCoord m x (decompList m xs (WithLp.toLp 2 fun D' => ψ (y, D'))) D
  exact congrArg (· D) (decompCoord_comm_decompList m hx _).symm

omit [Fintype X] in
private theorem decompListPair_move_to_front {x : X} {xs : List X} (h : x ∈ xs)
    (ψ : QState (BitVec m × DB X m)) :
    decompListPair m xs ψ =
      decompListPair m [x] (decompListPair m (xs.erase x) ψ) := by
  induction xs with
  | nil => cases h
  | cons a rs ih =>
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      ext ⟨y, D⟩; rfl
    · have hmem : x ∈ rs := (List.mem_cons.mp h).resolve_left (Ne.symm hax)
      rw [show (a :: rs).erase x = a :: rs.erase x by simp [hax]]
      have hstep : ∀ φ : QState (BitVec m × DB X m),
          decompListPair m (a :: rs) φ = decompListPair m [a] (decompListPair m rs φ) :=
        fun _ => by ext ⟨_, _⟩; rfl
      have hstep2 : ∀ φ : QState (BitVec m × DB X m),
          decompListPair m (a :: rs.erase x) φ =
            decompListPair m [a] (decompListPair m (rs.erase x) φ) :=
        fun _ => by ext ⟨_, _⟩; rfl
      rw [hstep, ih hmem, hstep2,
        decompListPair_comm_decompCoord (show a ∉ [x] by simp [hax])]

omit [Fintype X] in
private theorem decompListPair_eq_of_perm {xs₁ xs₂ : List X} (hp : xs₁.Perm xs₂)
    (ψ : QState (BitVec m × DB X m)) :
    decompListPair m xs₁ ψ = decompListPair m xs₂ ψ := by
  induction hp generalizing ψ with
  | nil => rfl
  | cons a _ ih =>
    ext ⟨y, D⟩
    change decompCoord m a (decompList m _ (WithLp.toLp 2 fun D' => ψ (y, D'))) D =
      decompCoord m a (decompList m _ (WithLp.toLp 2 fun D' => ψ (y, D'))) D
    exact congrArg (fun u => decompCoord m a u D) (by
      ext D'; exact congrArg (· (y, D')) (ih ψ))
  | swap a b l =>
    ext ⟨y, D⟩
    have hc : ∀ φ : QState (DB X m),
        decompCoord m b (decompCoord m a φ) = decompCoord m a (decompCoord m b φ) := fun φ => by
      by_cases hab : a = b
      · subst hab; rfl
      · exact decompCoord_comm_decompList m (show b ∉ [a] by simp [Ne.symm hab]) φ
    exact congrArg (· D) (hc (decompList m l (WithLp.toLp 2 fun D' => ψ (y, D'))))
  | trans _ _ ih1 ih2 => exact (ih1 ψ).trans (ih2 ψ)

omit [Fintype X] in
private theorem decompListPair_append (xs ys : List X) (ψ : QState (BitVec m × DB X m)) :
    decompListPair m (xs ++ ys) ψ = decompListPair m xs (decompListPair m ys ψ) := by
  induction xs with
  | nil => ext ⟨y, D⟩; rfl
  | cons a xs ih =>
    ext ⟨y, D⟩
    change decompCoord m a (decompList m (xs ++ ys) (WithLp.toLp 2 fun D' => ψ (y, D'))) D =
      decompCoord m a (decompList m xs (decompList m ys (WithLp.toLp 2 fun D' => ψ (y, D')))) D
    exact congrArg (fun u => decompCoord m a u D) (by
      ext D'; exact congrArg (· (y, D')) ih)

omit [Fintype X] in
private theorem decompListPair_comm_firstMatchXor
    (slots : List (X × Finset (BitVec m) × BitVec m)) (dflt : BitVec m)
    (rs : List X) (hdisj : ∀ x ∈ rs, x ∉ slots.map Prod.fst)
    (ψ : QState (BitVec m × DB X m)) :
    decompListPair m rs (firstMatchXorOp slots dflt ψ) =
      firstMatchXorOp slots dflt (decompListPair m rs ψ) := by
  induction rs with
  | nil => ext ⟨y, D⟩; rfl
  | cons x rs ih =>
    have hx : x ∉ slots.map Prod.fst := hdisj x (List.mem_cons_self ..)
    have hrs : ∀ u ∈ rs, u ∉ slots.map Prod.fst := fun u hu => hdisj u (List.mem_cons_of_mem _ hu)
    ext ⟨y, D⟩
    change ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' *
        decompListPair m rs (firstMatchXorOp slots dflt ψ) (y, Function.update D x d') =
      ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' *
        decompListPair m rs ψ (y ^^^ firstMatchVec slots dflt D, Function.update D x d')
    refine Finset.sum_congr rfl fun d' _ => congrArg (stdDecompMat m (D x) d' * ·) ?_
    rw [ih hrs]
    change decompListPair m rs ψ
        (y ^^^ firstMatchVec slots dflt (Function.update D x d'), Function.update D x d') = _
    rw [firstMatchVec_update_of_not_mem slots dflt D hx d']

/-- Superset version of `norm_decompListPair_firstMatchXor_sub_le`: decompressing any `Nodup`
coordinate list `xs` containing `slots.map Prod.fst` incurs only the error from `slots`. -/
private theorem norm_decompListPair_superset_firstMatchXor_sub_le
    (xs : List X) (hxs : xs.Nodup)
    (slots : List (X × Finset (BitVec m) × BitVec m))
    (hnodup : (slots.map Prod.fst).Nodup)
    (hsub : ∀ x ∈ slots.map Prod.fst, x ∈ xs)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ t ∈ slots, (t.2.1.card : ℝ) / (2 ^ m : ℝ) ≤ ε)
    (dflt : BitVec m) (ψ : QState (BitVec m × DB X m)) :
    ‖decompListPair m xs (firstMatchXorOp slots dflt (decompListPair m xs ψ)) -
      firstMatchXorOp slots dflt ψ‖ ≤
      4 * Real.sqrt (2 * (slots.length : ℝ) * ε) * ‖ψ‖ := by
  let xIn := slots.map Prod.fst
  let xOut := xs.filter fun x => decide (x ∉ xIn)
  have hperm : xs.Perm (xOut ++ xIn) := by
    refine (List.perm_ext_iff_of_nodup hxs ?_).mpr fun x => ?_
    · refine List.nodup_append.mpr ⟨hxs.filter _, hnodup, fun a ha b hb hab => ?_⟩
      subst hab; exact (of_decide_eq_true (List.mem_filter.mp ha).2) hb
    · rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hx; by_cases hi : x ∈ xIn
        · exact Or.inr hi
        · exact Or.inl ⟨hx, hi⟩
      · rintro (⟨hx, _⟩ | hi)
        · exact hx
        · exact hsub x hi
  have hdisj : ∀ x ∈ xOut, x ∉ xIn := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hperm_rev : xs.Perm (xIn ++ xOut) := hperm.trans List.perm_append_comm
  have hD_l : ∀ φ, decompListPair m xs φ = decompListPair m xOut (decompListPair m xIn φ) :=
    fun φ => (decompListPair_eq_of_perm hperm φ).trans (decompListPair_append xOut xIn φ)
  have hD_r : ∀ φ, decompListPair m xs φ = decompListPair m xIn (decompListPair m xOut φ) :=
    fun φ => (decompListPair_eq_of_perm hperm_rev φ).trans (decompListPair_append xIn xOut φ)
  have hDout_inv : ∀ φ, decompListPair m xOut (decompListPair m xOut φ) = φ :=
    fun φ => decompListPair_apply_of_mem (hxs.filter _) φ
  have heq : decompListPair m xs (firstMatchXorOp slots dflt (decompListPair m xs ψ)) -
        firstMatchXorOp slots dflt ψ =
      decompListPair m xOut
        (decompListPair m xIn (firstMatchXorOp slots dflt
            (decompListPair m xIn (decompListPair m xOut ψ))) -
          firstMatchXorOp slots dflt (decompListPair m xOut ψ)) := by
    rw [map_sub, decompListPair_comm_firstMatchXor slots dflt xOut hdisj, hDout_inv,
      ← hD_l, ← hD_r]
  rw [heq, (decompListPair_isUnitary xOut).norm_eq]
  have hb := norm_decompListPair_firstMatchXor_sub_le slots hnodup dflt hε hS
    (decompListPair m xOut ψ)
  rwa [(decompListPair_isUnitary xOut).norm_eq] at hb

end TightDiagToRecHelpers

/-- Collision-free variant of `ctStateAtAux_swap_hss_norm_le`: swaps `hss₁` and `hss₂` assuming
they agree within `ε` only on states with `dbCollisionProj φ = 0`, using the collision-free
`.H_ct` operator `rU ∘ dbNoCollProj ∘ compO m ∘ rU`. -/
private theorem ctStateAtAux_swap_hss_norm_le_of_noColl {Ct Z : Type*} [Fintype Ct] [DecidableEq Ct]
    [Fintype Z] {m qD : ℕ}
    (sched : Fin (qD + 1) → List XiphosOracleId)
    (ctrlOp : (r : Fin (qD + 1)) → Fin ((sched r).length + 1) →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (otherOp : XiphosOracleId →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (hss₁ hss₂ : QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (recOp : Fin qD →
      QState (Ct × BitVec m × Z × DB Ct m) →ₗ[ℂ] QState (Ct × BitVec m × Z × DB Ct m))
    (hctrl_n : ∀ r k φ, ‖ctrlOp r k φ‖ ≤ ‖φ‖)
    (hother_n : ∀ j φ, ‖otherOp j φ‖ ≤ ‖φ‖)
    (hhss₁_n : ∀ φ, ‖hss₁ φ‖ ≤ ‖φ‖)
    (hhss₂_n : ∀ φ, ‖hss₂ φ‖ ≤ ‖φ‖)
    (hrec_n : ∀ r φ, ‖recOp r φ‖ ≤ ‖φ‖)
    (hctrl_col : ∀ r k φ, ctrlOp r k (dbCollisionProj φ) = dbCollisionProj (ctrlOp r k φ))
    (hother_col : ∀ j φ, otherOp j (dbCollisionProj φ) = dbCollisionProj (otherOp j φ))
    (hhss₁_col : ∀ φ, hss₁ (dbCollisionProj φ) = dbCollisionProj (hss₁ φ))
    (hrec_col : ∀ r φ, recOp r (dbCollisionProj φ) = dbCollisionProj (recOp r φ))
    (route : QState (Ct × BitVec m × Z) →ₗ[ℂ] QState (Ct × BitVec m × Z))
    (hroute : IsUnitary route)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ φ, dbCollisionProj φ = 0 → ‖hss₁ φ - hss₂ φ‖ ≤ ε * ‖φ‖)
    (init : QState (Ct × BitVec m × Z × DB Ct m)) (hinit_nc : dbCollisionProj init = 0) :
    let ctNC := (liftAdvOp (m := m) route).comp
      (dbNoCollProj.comp ((compO m).comp (liftAdvOp (m := m) route)))
    ‖ctStateAtAux sched ctrlOp otherOp ctNC hss₁ recOp init qD (le_refl qD) -
      ctStateAtAux sched ctrlOp otherOp ctNC hss₂ recOp init qD (le_refl qD)‖ ≤
      (totalQueryCount sched .H_ss : ℝ) * ε * ‖init‖ := by
  intro ctNC
  let rU := liftAdvOp (m := m) route
  have hct_n : ∀ φ, ‖ctNC φ‖ ≤ ‖φ‖ := fun φ => by
    dsimp only [ctNC, LinearMap.comp_apply]
    rw [(liftAdvOp_isUnitary hroute).norm_eq]
    exact (norm_dbNoCollProj_le _).trans_eq
      (((compO_isUnitary m).norm_eq _).trans ((liftAdvOp_isUnitary hroute).norm_eq _))
  have hct_nc : ∀ φ, dbCollisionProj (ctNC φ) = 0 := fun φ => by
    dsimp only [ctNC, LinearMap.comp_apply]
    rw [liftAdvOp_comm_dbCollisionProj, dbCollisionProj_dbNoCollProj, map_zero]
  have hblk_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctNC hss₁ recOp
    hctrl_n hother_n hct_n hhss₁_n hrec_n).1
  have hst_n := (ctStateAtAux_norm_le sched ctrlOp otherOp ctNC hss₁ recOp
    hctrl_n hother_n hct_n hhss₁_n hrec_n).2
  have hblk_inv : ∀ r n hn ψ₁ ψ₂, dbCollisionProj ψ₁ = 0 →
      dbCollisionProj (ctBlockOpAux sched ctrlOp otherOp ctNC hss₁ r n hn ψ₁) = 0 ∧
      ‖ctBlockOpAux sched ctrlOp otherOp ctNC hss₁ r n hn ψ₁ -
        ctBlockOpAux sched ctrlOp otherOp ctNC hss₂ r n hn ψ₂‖ ≤
        ‖ψ₁ - ψ₂‖ + (prefixCount (sched r) .H_ss n : ℝ) * ε * ‖ψ₁‖ := by
    intro r n; induction n with
    | zero =>
      intro _ ψ₁ ψ₂ hnc
      simp only [ctBlockOpAux, prefixCount_zero, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨by rw [← hctrl_col, hnc, map_zero], by rw [← map_sub]; exact hctrl_n r _ _⟩
    | succ n ih =>
      intro hn ψ₁ ψ₂ hnc
      obtain ⟨hnc', hih⟩ := ih (Nat.le_of_succ_le hn) ψ₁ ψ₂ hnc
      set φ₁ := ctBlockOpAux sched ctrlOp otherOp ctNC hss₁ r n (Nat.le_of_succ_le hn) ψ₁
      set φ₂ := ctBlockOpAux sched ctrlOp otherOp ctNC hss₂ r n (Nat.le_of_succ_le hn) ψ₂
      rw [prefixCount_succ (sched r) .H_ss hn]
      simp only [ctBlockOpAux, LinearMap.comp_apply]
      cases (sched r)[n] with
      | H_ss =>
        refine ⟨by rw [← hctrl_col, ← hhss₁_col, hnc', map_zero, map_zero], ?_⟩
        rw [← map_sub]; refine (hctrl_n r _ _).trans ?_
        have htri : ‖hss₁ φ₁ - hss₂ φ₂‖ ≤ ‖hss₁ φ₁ - hss₂ φ₁‖ + ‖hss₂ (φ₁ - φ₂)‖ := by
          rw [show hss₁ φ₁ - hss₂ φ₂ = (hss₁ φ₁ - hss₂ φ₁) + hss₂ (φ₁ - φ₂) by
            rw [map_sub]; abel]; exact norm_add_le _ _
        have h1 := hdiff φ₁ hnc'
        have h2 := (hhss₂_n (φ₁ - φ₂)).trans hih
        have h3 : ε * ‖φ₁‖ ≤ ε * ‖ψ₁‖ := mul_le_mul_of_nonneg_left (hblk_n r n _ ψ₁) hε
        exact (htri.trans (add_le_add h1 h2)).trans
          (show _ ≤ ‖ψ₁ - ψ₂‖ + ((prefixCount (sched r) .H_ss n + 1 : ℕ) : ℝ) * ε * ‖ψ₁‖ by
            rw [Nat.cast_add, Nat.cast_one]; linarith)
      | H_ct =>
        refine ⟨by rw [← hctrl_col, hct_nc, map_zero], ?_⟩
        rw [← map_sub, ← map_sub]
        exact ((hctrl_n r _ _).trans ((hct_n _).trans hih)).trans_eq (by simp)
      | H_div | H_fb | H_pk | H_FO | H_KDF =>
        refine ⟨by rw [← hctrl_col, ← hother_col, hnc', map_zero, map_zero], ?_⟩
        rw [← map_sub, ← map_sub]
        exact ((hctrl_n r _ _).trans ((hother_n _ _).trans hih)).trans_eq (by simp)
  have hst_inv : ∀ r (hr : r ≤ qD),
      dbCollisionProj (ctStateAtAux sched ctrlOp otherOp ctNC hss₁ recOp init r hr) = 0 ∧
      ‖ctStateAtAux sched ctrlOp otherOp ctNC hss₁ recOp init r hr -
        ctStateAtAux sched ctrlOp otherOp ctNC hss₂ recOp init r hr‖ ≤
        (roundCount sched .H_ss (r + 1) : ℝ) * ε * ‖init‖ := by
    intro r; induction r with
    | zero =>
      intro _
      have h := hblk_inv ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) init init hinit_nc
      rw [prefixCount_length, sub_self, norm_zero, zero_add] at h
      have hrc : roundCount sched .H_ss 1 = (sched ⟨0, Nat.zero_lt_succ qD⟩).count .H_ss := by
        rw [roundCount_succ _ _ (Nat.zero_le qD), roundCount_zero, zero_add]
      simpa only [ctStateAtAux, hrc] using h
    | succ r ih =>
      intro hr
      obtain ⟨hnc', hih⟩ := ih (Nat.le_of_succ_le hr)
      let s1 := ctStateAtAux sched ctrlOp otherOp ctNC hss₁ recOp init r (Nat.le_of_succ_le hr)
      let s2 := ctStateAtAux sched ctrlOp otherOp ctNC hss₂ recOp init r (Nat.le_of_succ_le hr)
      have h := hblk_inv ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
        (recOp ⟨r, hr⟩ s1) (recOp ⟨r, hr⟩ s2) (by rw [← hrec_col, hnc', map_zero])
      rw [prefixCount_length] at h
      have hd : ‖recOp ⟨r, hr⟩ s1 - recOp ⟨r, hr⟩ s2‖ ≤
          (roundCount sched .H_ss (r + 1) : ℝ) * ε * ‖init‖ := by
        rw [← map_sub]; exact (hrec_n ⟨r, hr⟩ _).trans hih
      have hn : ‖recOp ⟨r, hr⟩ s1‖ ≤ ‖init‖ :=
        (hrec_n ⟨r, hr⟩ _).trans (hst_n init r (Nat.le_of_succ_le hr))
      have hrc := roundCount_succ sched .H_ss hr
      refine ⟨h.1, h.2.trans ?_⟩
      have hadd := mul_le_mul_of_nonneg_left hn
        (show 0 ≤ ((sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count .H_ss : ℝ) * ε by positivity)
      rw [hrc, Nat.cast_add]; linarith
  have h := (hst_inv qD (le_refl qD)).2
  rwa [roundCount_last] at h

section TightPolyLocal

private def HasPolyDegT (d : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ t : ℝ, f t = p.eval (t : ℂ)

private theorem HasPolyDegT.zero {d : ℕ} : HasPolyDegT d (fun _ => 0) :=
  ⟨0, by simp, fun _ => by simp⟩

private theorem HasPolyDegT.const (c : ℂ) {d : ℕ} : HasPolyDegT d (fun _ => c) :=
  ⟨Polynomial.C c, by simp, fun _ => by simp⟩

private theorem HasPolyDegT.mono {d₁ d₂ : ℕ} {f : ℝ → ℂ} (h : HasPolyDegT d₁ f) (hle : d₁ ≤ d₂) :
    HasPolyDegT d₂ f :=
  let ⟨p, hp, hev⟩ := h; ⟨p, hp.trans hle, hev⟩

private theorem HasPolyDegT.ofReal_linear (a b : ℝ) :
    HasPolyDegT 1 (fun t => ((a * t + b : ℝ) : ℂ)) :=
  ⟨Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (b : ℂ),
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)),
    fun t => by push_cast; simp⟩

private theorem HasPolyDegT.add {d₁ d₂ : ℕ} {f g : ℝ → ℂ}
    (hf : HasPolyDegT d₁ f) (hg : HasPolyDegT d₂ g) :
    HasPolyDegT (max d₁ d₂) (fun t => f t + g t) :=
  let ⟨pf, hpf, hevf⟩ := hf; let ⟨pg, hpg, hevg⟩ := hg
  ⟨pf + pg, (Polynomial.natDegree_add_le _ _).trans (max_le_max hpf hpg),
    fun t => by simp [hevf t, hevg t]⟩

private theorem HasPolyDegT.sub {d₁ d₂ : ℕ} {f g : ℝ → ℂ}
    (hf : HasPolyDegT d₁ f) (hg : HasPolyDegT d₂ g) :
    HasPolyDegT (max d₁ d₂) (fun t => f t - g t) :=
  let ⟨pf, hpf, hevf⟩ := hf; let ⟨pg, hpg, hevg⟩ := hg
  ⟨pf - pg, (Polynomial.natDegree_sub_le _ _).trans (max_le_max hpf hpg),
    fun t => by simp [hevf t, hevg t]⟩

private theorem HasPolyDegT.mul {d₁ d₂ : ℕ} {f g : ℝ → ℂ}
    (hf : HasPolyDegT d₁ f) (hg : HasPolyDegT d₂ g) :
    HasPolyDegT (d₁ + d₂) (fun t => f t * g t) :=
  let ⟨pf, hpf, hevf⟩ := hf; let ⟨pg, hpg, hevg⟩ := hg
  ⟨pf * pg, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hpf hpg),
    fun t => by simp [hevf t, hevg t]⟩

private theorem HasPolyDegT.const_mul {d : ℕ} (c : ℂ) {f : ℝ → ℂ} (hf : HasPolyDegT d f) :
    HasPolyDegT d (fun t => c * f t) :=
  by simpa only [zero_add] using (HasPolyDegT.const (d := 0) c).mul hf

private theorem HasPolyDegT.sum {ι : Type*} (s : Finset ι) {d : ℕ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, HasPolyDegT d (f i)) :
    HasPolyDegT d (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasPolyDegT.zero (d := d)
  | insert a s ha ih =>
    have h3 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [max_self] at h3
    convert h3 using 1; ext t; exact Finset.sum_insert ha

private theorem HasPolyDegT.conj {d : ℕ} {f : ℝ → ℂ} (hf : HasPolyDegT d f) :
    HasPolyDegT d (fun t => star (f t)) :=
  let ⟨p, hp, hev⟩ := hf
  ⟨p.map (starRingEnd ℂ), Polynomial.natDegree_map_le.trans hp, fun t => by
    change starRingEnd ℂ (f t) = (p.map (starRingEnd ℂ)).eval (t : ℂ)
    rw [hev t, ← Polynomial.eval_map_apply (starRingEnd ℂ) (t : ℂ), Complex.conj_ofReal]⟩

private theorem HasPolyDegT.congr {d : ℕ} {f g : ℝ → ℂ} (h : HasPolyDegT d f)
    (heq : ∀ t, f t = g t) : HasPolyDegT d g :=
  let ⟨p, hp, hev⟩ := h; ⟨p, hp, fun t => (heq t).symm.trans (hev t)⟩

private theorem qstate_expand_t {ι : Type*} [Fintype ι] (ψ : QState ι) :
    letI : DecidableEq ι := Classical.decEq ι
    ψ = ∑ s' : ι, ψ s' • QState.basis s' := by
  let : DecidableEq ι := Classical.decEq ι
  ext s''
  have hsum : (∑ s' : ι, ψ s' • QState.basis s') s'' = ∑ s' : ι, ψ s' * QState.basis s' s'' := by
    change (WithLp.ofLp (∑ s' : ι, ψ s' • QState.basis s')) s'' = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
  rw [hsum, Finset.sum_eq_single s'']
  · simp [QState.basis]
  · intro s' _ hne; simp [QState.basis, hne.symm]
  · simp

private theorem linearMap_apply_eq_sum_t {ι : Type*} [Fintype ι]
    (U : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) (s : ι) :
    letI : DecidableEq ι := Classical.decEq ι
    U ψ s = ∑ s' : ι, U (QState.basis s') s * ψ s' := by
  let : DecidableEq ι := Classical.decEq ι
  conv_lhs => rw [qstate_expand_t ψ]
  rw [map_sum]
  change (WithLp.ofLp (∑ s' : ι, U (ψ s' • QState.basis s'))) s = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [map_smul]; exact mul_comm _ _

private theorem HasPolyDegT.linearMap {ι : Type*} [Fintype ι]
    (U : QState ι →ₗ[ℂ] QState ι) {d : ℕ} {ψ : ℝ → QState ι}
    (hψ : ∀ s, HasPolyDegT d (fun t => ψ t s)) (s : ι) :
    HasPolyDegT d (fun t => U (ψ t) s) :=
  let : DecidableEq ι := Classical.decEq ι
  (HasPolyDegT.sum Finset.univ fun s' _ => (hψ s').const_mul (U (QState.basis s') s)).congr
    fun t => (linearMap_apply_eq_sum_t U (ψ t) s).symm

private theorem continuous_linearMap_apply_t {ι : Type*} [Fintype ι]
    (U : QState ι →ₗ[ℂ] QState ι) {ψ : ℝ → QState ι}
    (hψ : ∀ s, Continuous fun t => ψ t s) (s : ι) :
    Continuous fun t => U (ψ t) s := by
  let : DecidableEq ι := Classical.decEq ι
  have heq : (fun t => U (ψ t) s) = fun t => ∑ s' : ι, U (QState.basis s') s * ψ t s' :=
    funext fun t => linearMap_apply_eq_sum_t U (ψ t) s
  rw [heq]
  exact continuous_finsetSum _ fun s' _ => continuous_const.mul (hψ s')

private theorem HasPolyDegT.realPart_exists_poly {d : ℕ} {f : ℝ → ℂ} (hf : HasPolyDegT d f) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℝ, p.eval t = (f t).re := by
  rcases hf with ⟨q, hq, hev⟩
  let p : Polynomial ℝ := ∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.C (q.coeff i).re * Polynomial.X ^ i
  refine ⟨p, ?_, fun t => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)).trans
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq)
  · rw [hev t, Polynomial.eval_eq_sum_range (p := q), Complex.re_sum]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : ((t : ℂ) ^ i) = ((t ^ i : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private noncomputable def decompMatParamT {m : ℕ} (B : Finset (BitVec m)) (q : ℝ) :
    Option (BitVec m) → Option (BitVec m) → ℂ :=
  let G : Finset (BitVec m) := Finset.univ \ B
  if B.Nonempty ∧ G.Nonempty then
    let v : BitVec m → ℝ := fun y =>
      if y ∈ B then Real.sqrt q / Real.sqrt (B.card : ℝ)
      else Real.sqrt (1 - q) / Real.sqrt (G.card : ℝ)
    fun d₁ d₂ => match d₁, d₂ with
    | none, none => 0
    | none, some y => (v y : ℂ)
    | some y, none => (v y : ℂ)
    | some y₁, some y₂ => (if y₁ = y₂ then (1 : ℂ) else 0) - ((v y₁ * v y₂ : ℝ) : ℂ)
  else stdDecompMat m

private theorem decompMatParamT_symm {m : ℕ} (B : Finset (BitVec m)) (q : ℝ)
    (d₁ d₂ : Option (BitVec m)) :
    decompMatParamT B q d₁ d₂ = decompMatParamT B q d₂ d₁ := by
  unfold decompMatParamT; dsimp only
  split_ifs with h
  · cases d₁ <;> cases d₂ <;> simp [eq_comm, mul_comm]
  · exact stdDecompMat_symm m d₁ d₂

private theorem star_decompMatParamT {m : ℕ} (B : Finset (BitVec m)) (q : ℝ)
    (d₁ d₂ : Option (BitVec m)) :
    starRingEnd ℂ (decompMatParamT B q d₁ d₂) = decompMatParamT B q d₁ d₂ := by
  unfold decompMatParamT; dsimp only
  split_ifs with h
  · cases d₁ <;> cases d₂ <;> simp only [Complex.conj_ofReal, map_zero, map_sub]
    · split_ifs <;> simp
  · exact star_stdDecompMat m d₁ d₂

private theorem decompMatParamT_mul_self {m : ℕ} (B : Finset (BitVec m)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (d₁ d₂ : Option (BitVec m)) :
    ∑ d : Option (BitVec m), decompMatParamT B q d₁ d * decompMatParamT B q d d₂ =
      if d₁ = d₂ then (1 : ℂ) else 0 := by
  unfold decompMatParamT; dsimp only
  by_cases hBG : B.Nonempty ∧ (Finset.univ \ B).Nonempty
  · simp_rw [ite_eq_left hBG]
    set G : Finset (BitVec m) := Finset.univ \ B
    set v : BitVec m → ℝ := fun y =>
      if y ∈ B then Real.sqrt q / Real.sqrt (B.card : ℝ)
      else Real.sqrt (1 - q) / Real.sqrt (G.card : ℝ)
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBG.1.card_pos
    have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hBG.2.card_pos
    have hsum_vsq : ∑ y : BitVec m, ((v y * v y : ℝ) : ℂ) = 1 := by
      have hreal : ∑ y : BitVec m, v y * v y = 1 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ B)]
        have hB : ∑ y ∈ B, v y * v y = q := by
          have : ∀ y ∈ B, v y * v y = q / (B.card : ℝ) := fun y hy => by
            simp only [v, hy, ↓reduceIte]
            rw [div_mul_div_comm, Real.mul_self_sqrt hq0, Real.mul_self_sqrt hBpos.le]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ hBpos.ne']
        have hG : ∑ y ∈ G, v y * v y = 1 - q := by
          have : ∀ y ∈ G, v y * v y = (1 - q) / (G.card : ℝ) := fun y hy => by
            have hnB : y ∉ B := (Finset.mem_sdiff.mp hy).2
            simp only [v, hnB, ↓reduceIte]
            rw [div_mul_div_comm, Real.mul_self_sqrt (sub_nonneg.mpr hq1),
              Real.mul_self_sqrt hGpos.le]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ hGpos.ne']
        change (∑ y ∈ G, v y * v y) + (∑ y ∈ B, v y * v y) = 1
        linarith
      exact_mod_cast hreal
    rw [Fintype.sum_option]
    cases d₁ <;> cases d₂ <;> simp only [mul_zero, zero_mul, zero_add, Option.some.injEq,
      reduceCtorEq, ↓reduceIte]
    · exact (Finset.sum_congr rfl fun y _ => by push_cast; rfl).trans hsum_vsq
    · rename_i y₂
      have : ∀ y : BitVec m,
          (v y : ℂ) * ((if y = y₂ then (1 : ℂ) else 0) - ((v y * v y₂ : ℝ) : ℂ)) =
          (if y = y₂ then (v y₂ : ℂ) else 0) - ((v y * v y : ℝ) : ℂ) * (v y₂ : ℂ) := fun y => by
        by_cases h : y = y₂ <;> simp [h] <;> ring
      rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), ← Finset.sum_mul, hsum_vsq, one_mul, sub_self]
    · rename_i y₁
      have : ∀ y : BitVec m,
          ((if y₁ = y then (1 : ℂ) else 0) - ((v y₁ * v y : ℝ) : ℂ)) * (v y : ℂ) =
          (if y₁ = y then (v y₁ : ℂ) else 0) - (v y₁ : ℂ) * ((v y * v y : ℝ) : ℂ) := fun y => by
        by_cases h : y₁ = y <;> simp [h] <;> ring
      rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_sub_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum, hsum_vsq, mul_one, sub_self]
    · rename_i y₁ y₂
      have : ∀ y : BitVec m,
          ((if y₁ = y then (1 : ℂ) else 0) - ((v y₁ * v y : ℝ) : ℂ)) *
            ((if y = y₂ then (1 : ℂ) else 0) - ((v y * v y₂ : ℝ) : ℂ)) =
          (if y₁ = y then (if y = y₂ then (1 : ℂ) else 0) else 0) -
            (if y₁ = y then ((v y₁ * v y₂ : ℝ) : ℂ) else 0) -
            (if y = y₂ then ((v y₁ * v y₂ : ℝ) : ℂ) else 0) +
            ((v y₁ * v y₂ : ℝ) : ℂ) * ((v y * v y : ℝ) : ℂ) := fun y => by
        by_cases h1 : y₁ = y
        · subst h1; by_cases h2 : y₁ = y₂ <;> simp [h2] <;> ring
        · by_cases h2 : y = y₂
          · subst h2; simp [h1]; ring
          · simp [h1, h2]; ring
      have hmid : (v y₁ : ℂ) * (v y₂ : ℂ) = ((v y₁ * v y₂ : ℝ) : ℂ) := by push_cast; ring
      rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
        ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum, hsum_vsq, mul_one, hmid]
      ring
  · simp_rw [ite_eq_right hBG]; exact stdDecompMat_mul_self m d₁ d₂

private theorem decompMatParamT_eq_std_of_eq_div {m : ℕ} (B : Finset (BitVec m)) :
    decompMatParamT B ((B.card : ℝ) / (2 ^ m : ℝ)) = stdDecompMat m := by
  unfold decompMatParamT; dsimp only
  split_ifs with hBG
  · set G : Finset (BitVec m) := Finset.univ \ B
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBG.1.card_pos
    have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hBG.2.card_pos
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hBG_sum : (G.card : ℝ) + (B.card : ℝ) = (2 ^ m : ℝ) := by
      have : G.card + B.card = Fintype.card (BitVec m) :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
      rw [card_bitVec] at this
      exact_mod_cast this
    have hv_eq : ∀ y : BitVec m,
        (if y ∈ B then Real.sqrt ((B.card : ℝ) / (2 ^ m : ℝ)) / Real.sqrt (B.card : ℝ)
         else Real.sqrt (1 - (B.card : ℝ) / (2 ^ m : ℝ)) / Real.sqrt (G.card : ℝ)) =
        1 / Real.sqrt (2 ^ m : ℝ) := fun y => by
      by_cases hy : y ∈ B
      · rw [ite_eq_left hy, Real.sqrt_div hBpos.le, div_div, mul_comm (Real.sqrt (2 ^ m : ℝ)),
          ← div_div, div_self (Real.sqrt_pos.mpr hBpos).ne']
      · rw [ite_eq_right hy, show 1 - (B.card : ℝ) / (2 ^ m : ℝ) = (G.card : ℝ) / (2 ^ m : ℝ) by
            field_simp [h2pos.ne']; linarith,
          Real.sqrt_div hGpos.le, div_div, mul_comm (Real.sqrt (2 ^ m : ℝ)),
          ← div_div, div_self (Real.sqrt_pos.mpr hGpos).ne']
    ext d₁ d₂
    cases d₁ <;> cases d₂ <;> simp only [stdDecompMat, hv_eq]
    · rename_i y₁ y₂
      congr 1; congr 1
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h2pos.le]
  · rfl

private theorem decompMatParamT_zero_vanish_bad {m : ℕ} (B : Finset (BitVec m))
    (hG : (Finset.univ \ B).Nonempty) {y : BitVec m} (hy : y ∈ B) :
    decompMatParamT B 0 (some y) none = 0 ∧
      ∀ y' : BitVec m, y' ∉ B → decompMatParamT B 0 (some y) (some y') = 0 := by
  have hB : B.Nonempty := ⟨y, hy⟩
  unfold decompMatParamT; dsimp only
  rw [ite_eq_left ⟨hB, hG⟩]
  refine ⟨by simp [hy], fun y' hy' => ?_⟩
  have hne : y ≠ y' := fun e => hy' (e ▸ hy)
  simp [hy, hne]

private theorem decompMatParamT_continuous {m : ℕ} (B : Finset (BitVec m)) {q : ℝ → ℝ}
    (hq : Continuous q) (d₁ d₂ : Option (BitVec m)) :
    Continuous fun t => decompMatParamT B (q t) d₁ d₂ := by
  unfold decompMatParamT; dsimp only
  split_ifs with hBG
  · have hv : ∀ y : BitVec m, Continuous fun t =>
        if y ∈ B then Real.sqrt (q t) / Real.sqrt (B.card : ℝ)
        else Real.sqrt (1 - q t) / Real.sqrt ((Finset.univ \ B).card : ℝ) := fun y => by
      split_ifs
      · exact (Real.continuous_sqrt.comp hq).div_const _
      · exact (Real.continuous_sqrt.comp (continuous_const.sub hq)).div_const _
    cases d₁ <;> cases d₂
    · exact continuous_const
    · exact Complex.continuous_ofReal.comp (hv _)
    · exact Complex.continuous_ofReal.comp (hv _)
    · exact continuous_const.sub (Complex.continuous_ofReal.comp ((hv _).mul (hv _)))
  · exact continuous_const

private noncomputable def scaleFactorCoordT {m : ℕ} (B : Finset (BitVec m)) (q : ℝ)
    (d : Option (BitVec m)) : ℝ :=
  if B.Nonempty ∧ (Finset.univ \ B).Nonempty then
    match d with
    | none => 1
    | some y => if y ∈ B then Real.sqrt q else Real.sqrt (1 - q)
  else 1

private theorem scaleFactorCoordT_pos {m : ℕ} (B : Finset (BitVec m)) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (d : Option (BitVec m)) :
    0 < scaleFactorCoordT B q d := by
  unfold scaleFactorCoordT
  by_cases hBG : B.Nonempty ∧ (Finset.univ \ B).Nonempty
  · rw [ite_eq_left hBG]
    cases d with
    | none => norm_num
    | some y => dsimp only; split_ifs <;> exact Real.sqrt_pos.mpr (by linarith)
  · rw [ite_eq_right hBG]; norm_num

private noncomputable def decompMatPrimedT {m : ℕ} (B : Finset (BitVec m)) (q : ℝ) :
    Option (BitVec m) → Option (BitVec m) → ℂ :=
  let G : Finset (BitVec m) := Finset.univ \ B
  if B.Nonempty ∧ G.Nonempty then
    let a : BitVec m → ℝ := fun y =>
      if y ∈ B then 1 / Real.sqrt (B.card : ℝ) else 1 / Real.sqrt (G.card : ℝ)
    let w : BitVec m → ℝ := fun y => if y ∈ B then q else 1 - q
    fun d₁ d₂ => match d₁, d₂ with
    | none, none => 0
    | none, some y => ((w y * a y : ℝ) : ℂ)
    | some y, none => (a y : ℂ)
    | some y₁, some y₂ => (if y₁ = y₂ then (1 : ℂ) else 0) - ((a y₁ * (w y₂ * a y₂) : ℝ) : ℂ)
  else stdDecompMat m

private noncomputable def decompMatCoprimedT {m : ℕ} (B : Finset (BitVec m)) (q : ℝ)
    (d₁ d₂ : Option (BitVec m)) : ℂ :=
  decompMatPrimedT B q d₂ d₁

private theorem decompMatPrimedT_sim {m : ℕ} (B : Finset (BitVec m)) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (d₁ d₂ : Option (BitVec m)) :
    ((scaleFactorCoordT B q d₁ : ℂ)⁻¹) * decompMatParamT B q d₁ d₂ *
        (scaleFactorCoordT B q d₂ : ℂ) = decompMatPrimedT B q d₁ d₂ := by
  by_cases hBG : B.Nonempty ∧ (Finset.univ \ B).Nonempty
  · have hsc : ∀ d, scaleFactorCoordT B q d = match d with
        | none => 1 | some y => if y ∈ B then Real.sqrt q else Real.sqrt (1 - q) := fun d => by
      unfold scaleFactorCoordT; rw [ite_eq_left hBG]
    have hP : ∀ a b, decompMatParamT B q a b =
        let v := fun y => if y ∈ B then Real.sqrt q / Real.sqrt (B.card : ℝ)
          else Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ)
        match a, b with
        | none, none => 0
        | none, some y => (v y : ℂ)
        | some y, none => (v y : ℂ)
        | some y₁, some y₂ => (if y₁ = y₂ then (1 : ℂ) else 0) - ((v y₁ * v y₂ : ℝ) : ℂ) := fun a b => by
      unfold decompMatParamT; dsimp only; rw [ite_eq_left hBG]
    have hR : ∀ a b, decompMatPrimedT B q a b =
        let aF := fun y => if y ∈ B then 1 / Real.sqrt (B.card : ℝ)
          else 1 / Real.sqrt ((Finset.univ \ B).card : ℝ)
        let wF := fun y => if y ∈ B then q else 1 - q
        match a, b with
        | none, none => 0
        | none, some y => ((wF y * aF y : ℝ) : ℂ)
        | some y, none => (aF y : ℂ)
        | some y₁, some y₂ => (if y₁ = y₂ then (1 : ℂ) else 0) - ((aF y₁ * (wF y₂ * aF y₂) : ℝ) : ℂ) :=
      fun a b => by unfold decompMatPrimedT; dsimp only; rw [ite_eq_left hBG]
    rw [hsc d₁, hsc d₂, hP d₁ d₂, hR d₁ d₂]
    have hsq1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
    have hsq2 : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q :=
      Real.mul_self_sqrt (sub_nonneg.mpr hq1.le)
    have hne1 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    have hne2 : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hq1)).ne'
    cases d₁ <;> cases d₂
    · simp
    · rename_i y
      by_cases hy : y ∈ B <;> simp only [hy, ↓reduceIte, Complex.ofReal_one, inv_one, one_mul]
      · exact_mod_cast (by field_simp [hne1]; nlinarith [hsq1] :
          Real.sqrt q / Real.sqrt (B.card : ℝ) * Real.sqrt q = q * (1 / Real.sqrt (B.card : ℝ)))
      · exact_mod_cast (by field_simp [hne2]; nlinarith [hsq2] :
          Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ) * Real.sqrt (1 - q) =
            (1 - q) * (1 / Real.sqrt ((Finset.univ \ B).card : ℝ)))
    · rename_i y
      by_cases hy : y ∈ B <;> simp only [hy, ↓reduceIte, Complex.ofReal_one, mul_one]
      · exact_mod_cast (by field_simp [hne1] :
          (Real.sqrt q)⁻¹ * (Real.sqrt q / Real.sqrt (B.card : ℝ)) = 1 / Real.sqrt (B.card : ℝ))
      · exact_mod_cast (by field_simp [hne2] :
          (Real.sqrt (1 - q))⁻¹ * (Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ)) =
            1 / Real.sqrt ((Finset.univ \ B).card : ℝ))
    · rename_i y₁ y₂
      by_cases h1 : y₁ ∈ B <;> by_cases h2 : y₂ ∈ B <;> by_cases he : y₁ = y₂ <;>
        simp only [h1, h2, he, ↓reduceIte]
      · exact_mod_cast (by field_simp [hne1]; nlinarith [hsq1] :
          (Real.sqrt q)⁻¹ * (1 - Real.sqrt q / Real.sqrt (B.card : ℝ) * (Real.sqrt q / Real.sqrt (B.card : ℝ))) * Real.sqrt q =
            1 - 1 / Real.sqrt (B.card : ℝ) * (q * (1 / Real.sqrt (B.card : ℝ))))
      · exact_mod_cast (by field_simp [hne1]; nlinarith [hsq1] :
          (Real.sqrt q)⁻¹ * (0 - Real.sqrt q / Real.sqrt (B.card : ℝ) * (Real.sqrt q / Real.sqrt (B.card : ℝ))) * Real.sqrt q =
            0 - 1 / Real.sqrt (B.card : ℝ) * (q * (1 / Real.sqrt (B.card : ℝ))))
      · exact absurd (he ▸ h1) h2
      · exact_mod_cast (by field_simp [hne1, hne2]; linear_combination -Real.sqrt q * hsq2 :
          (Real.sqrt q)⁻¹ * (0 - Real.sqrt q / Real.sqrt (B.card : ℝ) * (Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ))) * Real.sqrt (1 - q) =
            0 - 1 / Real.sqrt (B.card : ℝ) * ((1 - q) * (1 / Real.sqrt ((Finset.univ \ B).card : ℝ))))
      · exact absurd (he ▸ h2) h1
      · exact_mod_cast (by field_simp [hne1, hne2]; linear_combination -Real.sqrt (1 - q) * hsq1 :
          (Real.sqrt (1 - q))⁻¹ * (0 - Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ) * (Real.sqrt q / Real.sqrt (B.card : ℝ))) * Real.sqrt q =
            0 - 1 / Real.sqrt ((Finset.univ \ B).card : ℝ) * (q * (1 / Real.sqrt (B.card : ℝ))))
      · exact_mod_cast (by field_simp [hne2]; nlinarith [hsq2] :
          (Real.sqrt (1 - q))⁻¹ * (1 - Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ) * (Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ))) * Real.sqrt (1 - q) =
            1 - 1 / Real.sqrt ((Finset.univ \ B).card : ℝ) * ((1 - q) * (1 / Real.sqrt ((Finset.univ \ B).card : ℝ))))
      · exact_mod_cast (by field_simp [hne2]; nlinarith [hsq2] :
          (Real.sqrt (1 - q))⁻¹ * (0 - Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ) * (Real.sqrt (1 - q) / Real.sqrt ((Finset.univ \ B).card : ℝ))) * Real.sqrt (1 - q) =
            0 - 1 / Real.sqrt ((Finset.univ \ B).card : ℝ) * ((1 - q) * (1 / Real.sqrt ((Finset.univ \ B).card : ℝ))))
  · have hsc : scaleFactorCoordT B q d₁ = 1 ∧ scaleFactorCoordT B q d₂ = 1 := by
      unfold scaleFactorCoordT; exact ⟨ite_eq_right hBG, ite_eq_right hBG⟩
    have hP : decompMatParamT B q d₁ d₂ = stdDecompMat m d₁ d₂ := by
      unfold decompMatParamT; dsimp only; rw [ite_eq_right hBG]
    have hR : decompMatPrimedT B q d₁ d₂ = stdDecompMat m d₁ d₂ := by
      unfold decompMatPrimedT; dsimp only; rw [ite_eq_right hBG]
    rw [hsc.1, hsc.2, hP, hR]
    simp only [Complex.ofReal_one, inv_one, one_mul, mul_one]

private theorem decompMatCoprimedT_sim {m : ℕ} (B : Finset (BitVec m)) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (d₁ d₂ : Option (BitVec m)) :
    (scaleFactorCoordT B q d₁ : ℂ) * decompMatParamT B q d₁ d₂ *
        ((scaleFactorCoordT B q d₂ : ℂ)⁻¹) = decompMatCoprimedT B q d₁ d₂ := by
  unfold decompMatCoprimedT
  rw [← decompMatPrimedT_sim B hq0 hq1 d₂ d₁, decompMatParamT_symm B q d₁ d₂]
  ring

private theorem decompMatPrimedT_hasPolyDeg_linear {m : ℕ} (B : Finset (BitVec m)) (a b : ℝ)
    (d₁ d₂ : Option (BitVec m)) :
    HasPolyDegT 1 (fun t => decompMatPrimedT B (a * t + b) d₁ d₂) := by
  unfold decompMatPrimedT
  split_ifs with hBG
  · have hw : ∀ y : BitVec m, HasPolyDegT 1 (fun t =>
        ((if y ∈ B then a * t + b else 1 - (a * t + b) : ℝ) : ℂ)) := fun y => by
      by_cases hy : y ∈ B
      · simpa [hy] using HasPolyDegT.ofReal_linear a b
      · convert HasPolyDegT.ofReal_linear (-a) (1 - b) using 1; ext t; simp [hy]; ring
    cases d₁ <;> cases d₂
    · exact HasPolyDegT.zero
    · rename_i y
      convert HasPolyDegT.const_mul
        ((if y ∈ B then 1 / Real.sqrt (B.card : ℝ)
          else 1 / Real.sqrt ((Finset.univ \ B).card : ℝ) : ℝ) : ℂ) (hw y) using 1
      ext t; push_cast; ring
    · exact HasPolyDegT.const _
    · rename_i y₁ y₂
      have hterm := HasPolyDegT.const_mul
        (((if y₁ ∈ B then 1 / Real.sqrt (B.card : ℝ)
           else 1 / Real.sqrt ((Finset.univ \ B).card : ℝ)) *
          (if y₂ ∈ B then 1 / Real.sqrt (B.card : ℝ)
           else 1 / Real.sqrt ((Finset.univ \ B).card : ℝ)) : ℝ) : ℂ) (hw y₂)
      have hs := (HasPolyDegT.const (d := 1) (if y₁ = y₂ then (1 : ℂ) else 0)).sub hterm
      rw [max_self] at hs
      convert hs using 1; ext t; push_cast; ring
  · exact HasPolyDegT.const _

private theorem decompMatCoprimedT_hasPolyDeg_linear {m : ℕ} (B : Finset (BitVec m)) (a b : ℝ)
    (d₁ d₂ : Option (BitVec m)) :
    HasPolyDegT 1 (fun t => decompMatCoprimedT B (a * t + b) d₁ d₂) :=
  decompMatPrimedT_hasPolyDeg_linear B a b d₂ d₁

private noncomputable def dbScaleT {X : Type*} [Fintype X] {m : ℕ}
    (sc : X → Option (BitVec m) → ℝ) (D : DB X m) : ℝ :=
  ∏ x : X, sc x (D x)

private theorem dbScaleT_ne_zero {X : Type*} [Fintype X] {m : ℕ}
    {sc : X → Option (BitVec m) → ℝ} (hsc : ∀ x d, sc x d ≠ 0) (D : DB X m) :
    dbScaleT sc D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun x _ => hsc x (D x)

private theorem dbScaleT_update_mul_inv {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    {sc : X → Option (BitVec m) → ℝ} (hsc : ∀ x d, sc x d ≠ 0) (D : DB X m)
    (x : X) (d' : Option (BitVec m)) :
    (dbScaleT sc D)⁻¹ * dbScaleT sc (Function.update D x d') = (sc x (D x))⁻¹ * sc x d' := by
  have h1 : dbScaleT sc D = sc x (D x) * ∏ y ∈ Finset.univ.erase x, sc y (D y) :=
    (Finset.mul_prod_erase Finset.univ (fun y => sc y (D y)) (Finset.mem_univ x)).symm
  have h2 : dbScaleT sc (Function.update D x d') =
      sc x d' * ∏ y ∈ Finset.univ.erase x, sc y (D y) := by
    unfold dbScaleT
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun y hy => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  have hrest : ∏ y ∈ Finset.univ.erase x, sc y (D y) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ => hsc y (D y)
  rw [h1, h2]; field_simp [hsc x (D x), hrest]

private noncomputable def decompLocalPairMatT {m : ℕ}
    (Mmat : Option (BitVec m) → Option (BitVec m) → ℂ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun p => ∑ d' : Option (BitVec m), Mmat p.2 d' * ψ (p.1, d')
  map_add' _ _ := by ext ⟨_, _⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext ⟨_, _⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem decompLocalPairMatT_apply {m : ℕ}
    (Mmat : Option (BitVec m) → Option (BitVec m) → ℂ)
    (ψ : QState (BitVec m × Option (BitVec m))) (u : BitVec m) (d₁ : Option (BitVec m)) :
    decompLocalPairMatT Mmat ψ (u, d₁) = ∑ d₂ : Option (BitVec m), Mmat d₁ d₂ * ψ (u, d₂) := rfl

private theorem decompLocalPairMatT_eq_std {m : ℕ} :
    decompLocalPairMatT (stdDecompMat m) = decompLocalPair m := by
  ext ψ ⟨y, d⟩; rfl

private theorem decompLocalPairMatT_isUnitary {m : ℕ}
    {Mmat : Option (BitVec m) → Option (BitVec m) → ℂ}
    (hsym : ∀ d₁ d₂, Mmat d₁ d₂ = Mmat d₂ d₁)
    (hstar : ∀ d₁ d₂, starRingEnd ℂ (Mmat d₁ d₂) = Mmat d₁ d₂)
    (hmul : ∀ d₁ d₂, ∑ d, Mmat d₁ d * Mmat d d₂ = if d₁ = d₂ then 1 else 0) :
    IsUnitary (decompLocalPairMatT Mmat) := by
  have hsa : ∀ ψ φ, ⟪decompLocalPairMatT Mmat ψ, φ⟫_ℂ = ⟪ψ, decompLocalPairMatT Mmat φ⟫_ℂ :=
    fun ψ φ => by
      simp only [QState.inner_eq_sum]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      change ∑ d, starRingEnd ℂ (∑ d', Mmat d d' * ψ (y, d')) * φ (y, d) =
        ∑ d', starRingEnd ℂ (ψ (y, d')) * ∑ d, Mmat d' d * φ (y, d)
      simp_rw [map_sum, map_mul, hstar, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun d _ => ?_
      rw [hsym d d']; ring
  have hinv : ∀ ψ, decompLocalPairMatT Mmat (decompLocalPairMatT Mmat ψ) = ψ := fun ψ => by
    ext ⟨y, d₁⟩
    change ∑ d, Mmat d₁ d * ∑ d₂, Mmat d d₂ * ψ (y, d₂) = ψ (y, d₁)
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hmul]
    simp
  intro ψ φ; rw [hsa, hinv]

private noncomputable def compOLocalMatT {m : ℕ}
    (Mmat : Option (BitVec m) → Option (BitVec m) → ℂ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) :=
  (decompLocalPairMatT Mmat).comp ((xorLocal m).comp (decompLocalPairMatT Mmat))

end TightPolyLocal

/-! ### Lifted `ImplBasis × DB T.Ct m` execution and tightened `G1f_diag → G1g_rec` -/

section TightDiagToRec

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [DecidableEq T.PkHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand]

/-- Basis state type lifting `ImplBasis T m qD W` onto a compressed `H_ct` database. -/
private abbrev D2Basis (T : XiphosTypes) (m qD : ℕ) (W : Type) :=
  T.Ct × BitVec m × ImplBasis T m qD W × DB T.Ct m

/-- Quantum state type on `D2Basis T m qD W`. -/
private abbrev D2St (T : XiphosTypes) (m qD : ℕ) (W : Type) := QState (D2Basis T m qD W)

/-- Linear operator type on `D2St T m qD W`. -/
private abbrev D2Op (T : XiphosTypes) (m qD : ℕ) (W : Type) := D2St T m qD W →ₗ[ℂ] D2St T m qD W

/-- `.H_ss` output-register accessor inside `ImplBasis T m qD W`. -/
private def implHssAccess :
    HssRegAccess (ImplBasis T m qD W) (T.Msg × T.CtHash) m where
  getX z := (z.2.2.1.1.1 .H_ss).1
  getY z := (z.2.2.1.1.1 .H_ss).2
  setY z y := (z.1, z.2.1, ((Function.update z.2.2.1.1.1 .H_ss ((z.2.2.1.1.1 .H_ss).1, y),
    z.2.2.1.1.2), z.2.2.1.2), z.2.2.2)
  getX_setY _ _ := by simp
  getY_setY _ _ := by simp
  setY_getY z := by
    rcases z with ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl))
    exact funext fun j => by
      by_cases hj : j = XiphosOracleId.H_ss
      · subst hj; simp
      · simp [hj]
  setY_setY _ _ _ := by simp

/-- Routing involution on `T.Ct × BitVec m × ImplBasis` swapping `.H_ct` with the front
query/output register. -/
private def implRouteCt (ct0 : T.Ct) :
    QState (T.Ct × BitVec m × ImplBasis T m qD W) →ₗ[ℂ]
    QState (T.Ct × BitVec m × ImplBasis T m qD W) :=
  involUnitary fun ⟨a, b, (x, y, ((reg, w), rc), Dfo)⟩ =>
    (swapVal ct0 (reg .H_ct).1 a, (reg .H_ct).2,
      (x, y, ((Function.update reg .H_ct ((reg .H_ct).1, b), w), rc), Dfo))

omit [DecidableEq W] [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand] in
private theorem implRouteCt_isUnitary (ct0 : T.Ct) :
    IsUnitary (implRouteCt (T := T) (m := m) (qD := qD) (W := W) ct0) := by
  refine fun ψ φ => ?_
  let f : T.Ct × BitVec m × ImplBasis T m qD W → _ :=
    fun ⟨a, b, (x, y, ((reg, w), rc), Dfo)⟩ =>
      (swapVal ct0 (reg .H_ct).1 a, (reg .H_ct).2,
        (x, y, ((Function.update reg .H_ct ((reg .H_ct).1, b), w), rc), Dfo))
  have hf : ∀ p, f (f p) = p := fun ⟨_, _, ⟨_, _, ⟨⟨_, _⟩, _⟩, _⟩⟩ => by
    simp [f, Function.update_self, Function.update_idem, swapVal_involutive]
  let e : _ ≃ _ := ⟨f, f, hf, hf⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv e _ _ fun _ => by simp [implRouteCt, involUnitary_apply, e, f]

/-- Lifts an operator `U` on `ImplBasis` to `D2St`, leaving `(a, b, D_ct)` unchanged. -/
private def liftImplToCt (U : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W)) :
    D2Op T m qD W :=
  liftAdvOp (m := m) (liftRight2 U)

omit [DecidableEq W] [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand] in
private theorem liftImplToCt_isUnitary
    {U : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W)}
    (hU : IsUnitary U) : IsUnitary (liftImplToCt (T := T) (m := m) (qD := qD) (W := W) U) :=
  liftAdvOp_isUnitary (liftRight2_isUnitary hU)

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash]
  [DecidableEq T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem liftImplToCt_fixDB
    (U : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W))
    (P : DB T.Ct m → Prop) [DecidablePred P] (φ : D2St T m qD W) :
    liftImplToCt U (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.2 then liftImplToCt U φ t else 0 := by
  ext ⟨a, b, z, D⟩
  dsimp only [liftImplToCt]; rw [liftAdvOp_apply, liftAdvOp_apply]
  dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hP : P D
  · simp [hP]
  · simp only [hP, ↓reduceIte]
    rw [show (WithLp.toLp 2 fun p' => (0 : ℂ)) = 0 from rfl, map_zero]; rfl

omit [Fintype T.Div] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt]
  [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg] [DecidableEq T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash] [DecidableEq T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem liftImplToCt_comm_dbCollisionProj
    (U : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W)) (φ : D2St T m qD W) :
    liftImplToCt U (dbCollisionProj φ) = dbCollisionProj (liftImplToCt U φ) := by
  have h := liftImplToCt_fixDB U dbHasCollision φ
  have hl : dbCollisionProj φ = WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then φ t else 0 := by
    ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
  have hr : dbCollisionProj (liftImplToCt U φ) =
      WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then liftImplToCt U φ t else 0 := by
    ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
  rw [hl, hr]; exact h

omit [Fintype T.Div] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt]
  [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg] [DecidableEq T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash] [DecidableEq T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem liftImplToCt_comm_decompAllLift
    (U : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W)) (φ : D2St T m qD W) :
    decompAllLift m (liftImplToCt U φ) = liftImplToCt U (decompAllLift m φ) :=
  liftAdvOp_comm_decompAllLift _ φ

/-- `D_FO`-scaling diagonal operator lifted onto `D2St`. -/
private noncomputable def dbScaleOpCt
    (sc : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) : D2Op T m qD W where
  toFun φ := WithLp.toLp 2 fun ⟨a, b, z, Dct⟩ => (dbScaleT sc z.2.2.2 : ℂ) * φ (a, b, z, Dct)
  map_add' _ _ := by ext ⟨_, _, _, _⟩; simp [mul_add]
  map_smul' _ _ := by ext ⟨_, _, _, _⟩; simp [mul_left_comm]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [DecidableEq T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [DecidableEq T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem dbScaleOpCt_apply (sc : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ)
    (φ : D2St T m qD W) (t : D2Basis T m qD W) :
    dbScaleOpCt sc φ t = (dbScaleT sc t.2.2.1.2.2.2 : ℂ) * φ t := rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [DecidableEq T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [DecidableEq T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem dbScaleOpCt_inv_comp {sc : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ}
    (hsc : ∀ x d, sc x d ≠ 0) (φ : D2St T m qD W) :
    dbScaleOpCt (fun x d => (sc x d)⁻¹) (dbScaleOpCt sc φ) = φ := by
  ext ⟨a, b, z, Dct⟩
  have hprod : dbScaleT (fun x d => (sc x d)⁻¹) z.2.2.2 = (dbScaleT sc z.2.2.2)⁻¹ := by
    unfold dbScaleT; exact Finset.prod_inv_distrib _
  simp only [dbScaleOpCt_apply, hprod, ← mul_assoc]
  have hne : (dbScaleT sc z.2.2.2 : ℂ) ≠ 0 := by exact_mod_cast dbScaleT_ne_zero hsc z.2.2.2
  rw [Complex.ofReal_inv, inv_mul_cancel₀ hne, one_mul]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [DecidableEq T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [DecidableEq T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem dbScaleOpCt_comp_inv {sc : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ}
    (hsc : ∀ x d, sc x d ≠ 0) (φ : D2St T m qD W) :
    dbScaleOpCt sc (dbScaleOpCt (fun x d => (sc x d)⁻¹) φ) = φ := by
  have := dbScaleOpCt_inv_comp (sc := fun x d => (sc x d)⁻¹) (fun x d => inv_ne_zero (hsc x d)) φ
  simpa only [inv_inv] using this

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [DecidableEq T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [DecidableEq T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem dbScaleOpCt_comp_conj {sc : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ}
    (hsc : ∀ x d, sc x d ≠ 0) {U₁ U₂ V₁ V₂ : D2Op T m qD W}
    (hU : ∀ φ, dbScaleOpCt (fun x d => (sc x d)⁻¹) (U₁ (dbScaleOpCt sc φ)) = U₂ φ)
    (hV : ∀ φ, dbScaleOpCt (fun x d => (sc x d)⁻¹) (V₁ (dbScaleOpCt sc φ)) = V₂ φ)
    (φ : D2St T m qD W) :
    dbScaleOpCt (fun x d => (sc x d)⁻¹) ((U₁.comp V₁) (dbScaleOpCt sc φ)) = (U₂.comp V₂) φ := by
  simp only [LinearMap.comp_apply]
  rw [← dbScaleOpCt_comp_inv hsc (V₁ (dbScaleOpCt sc φ)), hU, hV]

/-- Matrix-parameterized `.H_FO` oracle on `ImplBasis` (local copy of `progCompOMat`). -/
private noncomputable def progCompOMatT
    (mat : (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m) :
    QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W) where
  toFun ψ := WithLp.toLp 2 fun t =>
    if t.1 = xStar then ψ (t.1, t.2.1 ^^^ rStar, t.2.2.1, t.2.2.2)
    else compOLocalMatT (mat t.1) (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (t.1, p.1, t.2.2.1, Function.update t.2.2.2 t.1 p.2)) (t.2.1, t.2.2.2 t.1)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    by_cases hx : x = xStar
    · simp only [hx, ↓reduceIte, PiLp.add_apply]
    · simp only [hx, ↓reduceIte, PiLp.add_apply]
      let f₁ : QState (BitVec m × Option (BitVec m)) :=
        WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)
      let f₂ : QState (BitVec m × Option (BitVec m)) :=
        WithLp.toLp 2 fun p => φ (x, p.1, z, Function.update D x p.2)
      show compOLocalMatT (mat x) (f₁ + f₂) (y, D x) =
        compOLocalMatT (mat x) f₁ (y, D x) + compOLocalMatT (mat x) f₂ (y, D x)
      rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    by_cases hx : x = xStar
    · simp only [hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp only [hx, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      let f₁ : QState (BitVec m × Option (BitVec m)) :=
        WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)
      show compOLocalMatT (mat x) (c • f₁) (y, D x) = c * compOLocalMatT (mat x) f₁ (y, D x)
      rw [map_smul]; rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem progCompOMatT_eq_std (xStar : T.Msg × T.PkHash) (rStar : BitVec m) :
    progCompOMatT (T := T) (m := m) (qD := qD) (W := W) (fun _ => stdDecompMat m) xStar rStar =
      progCompO m xStar rStar := by
  ext ψ ⟨x, y, z, D⟩
  by_cases hx : x = xStar
  · simp [progCompOMatT, progCompO, hx]
  · simp only [progCompOMatT, progCompO, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte,
      compOLocalMatT, compOLocal, decompLocalPairMatT_eq_std]

omit [DecidableEq W] [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand] in
private theorem progCompOMatT_isUnitary
    {mat : (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    (hsym : ∀ x d₁ d₂, mat x d₁ d₂ = mat x d₂ d₁)
    (hstar : ∀ x d₁ d₂, starRingEnd ℂ (mat x d₁ d₂) = mat x d₁ d₂)
    (hmul : ∀ x d₁ d₂, ∑ d, mat x d₁ d * mat x d d₂ = if d₁ = d₂ then 1 else 0)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m) :
    IsUnitary (progCompOMatT (T := T) (m := m) (qD := qD) (W := W) mat xStar rStar) := by
  intro ψ φ
  have hcomp_u : ∀ x, IsUnitary (compOLocalMatT (mat x)) := fun x =>
    (decompLocalPairMatT_isUnitary (hsym x) (hstar x) (hmul x)).comp
      ((xorLocal_isUnitary m).comp (decompLocalPairMatT_isUnitary (hsym x) (hstar x) (hmul x)))
  simp only [QState.inner_eq_sum]
  have hsum_eq : ∀ f : ImplBasis T m qD W → ℂ,
      ∑ t : ImplBasis T m qD W, f t =
        ∑ x : T.Msg × T.PkHash,
          ∑ z : MixedLiveWS (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
            (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD),
          ∑ D_rest : DBRest (T.Msg × T.PkHash) m x,
            ∑ p : BitVec m × Option (BitVec m), f (x, p.1, z, dbMerge x D_rest p.2) := fun f => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (∑ q : BitVec m × _ × DB (T.Msg × T.PkHash) m, f (x, q)) =
        ∑ z, ∑ D, ∑ y, f (x, y, z, D) by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsp : ∑ D : DB (T.Msg × T.PkHash) m, ∑ y : BitVec m, f (x, y, z, D) =
        ∑ D_rest : DBRest (T.Msg × T.PkHash) m x, ∑ d : Option (BitVec m),
          ∑ y : BitVec m, f (x, y, z, dbMerge x D_rest d) := by
      rw [← Equiv.sum_comp (dbSplitEquiv m x).symm, Fintype.sum_prod_type]; rfl
    rw [hsp]; refine Finset.sum_congr rfl fun _ _ => by rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsum_eq, hsum_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun D_rest _ => ?_
  by_cases hx : x = xStar
  · subst hx
    simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
    conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    let e : BitVec m ≃ BitVec m :=
      Function.Involutive.toPerm (fun y => y ^^^ rStar) (fun y => by simp [BitVec.xor_assoc])
    exact Equiv.sum_comp e fun y =>
      starRingEnd ℂ (ψ (x, y, z, dbMerge x D_rest d)) * φ (x, y, z, dbMerge x D_rest d)
  · have hu := hcomp_u x
      (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2))
      (WithLp.toLp 2 fun p => φ (x, p.1, z, dbMerge x D_rest p.2))
    simp only [QState.inner_eq_sum] at hu
    refine (Finset.sum_congr rfl fun p _ => ?_).trans hu
    simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte, dbMerge_self]
    have hupd : ∀ p' : BitVec m × Option (BitVec m),
        Function.update (dbMerge x D_rest p.2) x p'.2 = dbMerge x D_rest p'.2 :=
      fun p' => update_dbMerge_eq x D_rest p.2 p'.2
    simp_rw [hupd]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.CtHash]
  [DecidableEq T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem progCompOMatT_dbScale_conj
    {mat₁ mat₂ : (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    {sc : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ}
    (hsc : ∀ x d, sc x d ≠ 0)
    (hsim : ∀ x d₁ d₂, (sc x d₁ : ℂ)⁻¹ * mat₁ x d₁ d₂ * (sc x d₂ : ℂ) = mat₂ x d₁ d₂)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m) (φ : D2St T m qD W) :
    dbScaleOpCt (fun x d => (sc x d)⁻¹)
      (liftImplToCt (progCompOMatT mat₁ xStar rStar) (dbScaleOpCt sc φ)) =
    liftImplToCt (progCompOMatT mat₂ xStar rStar) φ := by
  have hloc : ∀ x (χ : QState (BitVec m × Option (BitVec m))),
      (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        (sc x p.2 : ℂ)⁻¹ * decompLocalPairMatT (mat₁ x)
          (WithLp.toLp 2 fun q => (sc x q.2 : ℂ) * χ q) p) =
      decompLocalPairMatT (mat₂ x) χ := fun x χ => by
    ext ⟨y, d₁⟩
    change (sc x d₁ : ℂ)⁻¹ * ∑ d₂, mat₁ x d₁ d₂ * ((sc x d₂ : ℂ) * χ (y, d₂)) =
      ∑ d₂, mat₂ x d₁ d₂ * χ (y, d₂)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← hsim x d₁ d₂]; ring
  ext ⟨a, b, ⟨x, y, z, D⟩, Dct⟩
  dsimp only [dbScaleOpCt, liftImplToCt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [liftAdvOp_apply, liftAdvOp_apply]
  dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x = xStar
  · simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte]
    have hprod : dbScaleT (fun x d => (sc x d)⁻¹) D = (dbScaleT sc D)⁻¹ := by
      unfold dbScaleT; exact Finset.prod_inv_distrib _
    have hne : (dbScaleT sc D : ℂ) ≠ 0 := by exact_mod_cast dbScaleT_ne_zero hsc D
    rw [hprod, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte]
    have hfact : ∀ d, dbScaleT sc (Function.update D x d) =
        sc x d * ((sc x (D x))⁻¹ * dbScaleT sc D) := fun d => by
      have h := dbScaleT_update_mul_inv hsc D x d
      have hne : dbScaleT sc D ≠ 0 := dbScaleT_ne_zero hsc D
      have := congrArg (dbScaleT sc D * ·) h
      field_simp [hne, hsc x (D x)] at this ⊢; linarith
    have hinv_D : dbScaleT (fun x d => (sc x d)⁻¹) D = (dbScaleT sc D)⁻¹ := by
      unfold dbScaleT; exact Finset.prod_inv_distrib _
    have hc : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
          (dbScaleT sc (Function.update D x p.2) : ℂ) * φ (a, b, (x, p.1, z, Function.update D x p.2), Dct)) =
        (((sc x (D x))⁻¹ * dbScaleT sc D : ℝ) : ℂ) •
          (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
            (sc x p.2 : ℂ) * φ (a, b, (x, p.1, z, Function.update D x p.2), Dct)) := by
      ext p; simp only [PiLp.smul_apply, smul_eq_mul, hfact p.2]; push_cast; ring
    have hcomp_eq : compOLocalMatT (mat₁ x) (WithLp.toLp 2 fun p =>
          (sc x p.2 : ℂ) * φ (a, b, (x, p.1, z, Function.update D x p.2), Dct)) (y, D x) =
        (sc x (D x) : ℂ) * compOLocalMatT (mat₂ x) (WithLp.toLp 2 fun p =>
          φ (a, b, (x, p.1, z, Function.update D x p.2), Dct)) (y, D x) := by
      have h1 := hloc x (WithLp.toLp 2 fun q => φ (a, b, (x, q.1, z, Function.update D x q.2), Dct))
      have h2 := hloc x (xorLocal m (decompLocalPairMatT (mat₂ x)
        (WithLp.toLp 2 fun q => φ (a, b, (x, q.1, z, Function.update D x q.2), Dct))))
      have hinner : xorLocal m (decompLocalPairMatT (mat₁ x)
            (WithLp.toLp 2 fun q => (sc x q.2 : ℂ) * φ (a, b, (x, q.1, z, Function.update D x q.2), Dct))) =
          WithLp.toLp 2 fun q => (sc x q.2 : ℂ) * xorLocal m (decompLocalPairMatT (mat₂ x)
            (WithLp.toLp 2 fun r => φ (a, b, (x, r.1, z, Function.update D x r.2), Dct))) q := by
        ext ⟨u, d⟩
        have h1' : ∀ u', decompLocalPairMatT (mat₁ x)
              (WithLp.toLp 2 fun q => (sc x q.2 : ℂ) * φ (a, b, (x, q.1, z, Function.update D x q.2), Dct))
              (u', d) =
            (sc x d : ℂ) * decompLocalPairMatT (mat₂ x)
              (WithLp.toLp 2 fun r => φ (a, b, (x, r.1, z, Function.update D x r.2), Dct)) (u', d) := fun u' => by
          have := congrArg (fun f : QState _ => f (u', d)) h1
          have hsne : (sc x d : ℂ) ≠ 0 := by exact_mod_cast hsc x d
          rw [← this, ← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
        cases d with
        | none => exact h1' u
        | some v => exact h1' (u ^^^ v)
      have hsne : (sc x (D x) : ℂ) ≠ 0 := by exact_mod_cast hsc x (D x)
      have h2' := congrArg (fun f : QState _ => f (y, D x)) h2
      dsimp only [compOLocalMatT, LinearMap.comp_apply] at h2' ⊢
      rw [hinner]
      have := congrArg ((sc x (D x) : ℂ) * ·) h2'
      rwa [← mul_assoc, mul_inv_cancel₀ hsne, one_mul] at this
    have hDne : (dbScaleT sc D : ℂ) ≠ 0 := by exact_mod_cast dbScaleT_ne_zero hsc D
    have hsne : (sc x (D x) : ℂ) ≠ 0 := by exact_mod_cast hsc x (D x)
    rw [hinv_D, hc, map_smul, PiLp.smul_apply, smul_eq_mul, hcomp_eq]
    push_cast; field_simp [hDne, hsne]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem progCompOMatT_hasPolyDeg
    {mat : ℝ → (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    (hdeg : ∀ x d₁ d₂, HasPolyDegT 1 (fun t => mat t x d₁ d₂))
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    {dψ : ℕ} {φ : ℝ → D2St T m qD W}
    (hφ : ∀ s, HasPolyDegT dψ (fun t => φ t s)) :
    ∀ s, HasPolyDegT (2 + dψ)
      (fun t => liftImplToCt (progCompOMatT (mat t) xStar rStar) (φ t) s) := by
  rintro ⟨a, b, ⟨x, y, z, D⟩, Dct⟩
  by_cases hx : x = xStar
  · have heq : (fun t => liftImplToCt (progCompOMatT (mat t) xStar rStar) (φ t)
        (a, b, (x, y, z, D), Dct)) = fun t => φ t (a, b, (x, y ^^^ rStar, z, D), Dct) :=
      funext fun t => by
        dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
        dsimp only [liftRight2, progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk]
        simp [hx]
    rw [heq]; exact (hφ _).mono (Nat.le_add_left dψ 2)
  · have hinner : ∀ u d₁, HasPolyDegT (1 + dψ) (fun t =>
        decompLocalPairMatT (mat t x)
          (WithLp.toLp 2 fun q => φ t (a, b, (x, q.1, z, Function.update D x q.2), Dct)) (u, d₁)) :=
      fun u d₁ => HasPolyDegT.sum Finset.univ fun d₂ _ =>
        (hdeg x d₁ d₂).mul (hφ (a, b, (x, u, z, Function.update D x d₂), Dct))
    have hxor : ∀ u d₁, HasPolyDegT (1 + dψ) (fun t =>
        xorLocal m (decompLocalPairMatT (mat t x)
          (WithLp.toLp 2 fun q => φ t (a, b, (x, q.1, z, Function.update D x q.2), Dct))) (u, d₁)) :=
      fun u d₁ => by cases d₁ with | none => exact hinner u none | some v => exact hinner (u ^^^ v) (some v)
    have houter : HasPolyDegT (1 + (1 + dψ)) (fun t =>
        ∑ d₂ : Option (BitVec m), mat t x (D x) d₂ *
          xorLocal m (decompLocalPairMatT (mat t x)
            (WithLp.toLp 2 fun q => φ t (a, b, (x, q.1, z, Function.update D x q.2), Dct))) (y, d₂)) :=
      HasPolyDegT.sum Finset.univ fun d₂ _ => (hdeg x (D x) d₂).mul (hxor y d₂)
    refine (houter.mono (by omega)).congr fun t => ?_
    dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
    change _ = (progCompOMatT (mat t) xStar rStar
      (WithLp.toLp 2 fun p' => φ t (a, b, p', Dct))) (x, y, z, D)
    dsimp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_right hx, compOLocalMatT, LinearMap.comp_apply, decompLocalPairMatT_apply]; rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem progCompOMatT_continuous
    {mat : ℝ → (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    (hcont : ∀ x d₁ d₂, Continuous fun t => mat t x d₁ d₂)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    {φ : ℝ → D2St T m qD W} (hφ : ∀ s, Continuous fun t => φ t s) :
    ∀ s, Continuous fun t => liftImplToCt (progCompOMatT (mat t) xStar rStar) (φ t) s := by
  rintro ⟨a, b, ⟨x, y, z, D⟩, Dct⟩
  by_cases hx : x = xStar
  · have heq : (fun t => liftImplToCt (progCompOMatT (mat t) xStar rStar) (φ t)
        (a, b, (x, y, z, D), Dct)) = fun t => φ t (a, b, (x, y ^^^ rStar, z, D), Dct) :=
      funext fun t => by
        dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
        dsimp only [liftRight2, progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk]
        simp [hx]
    rw [heq]; exact hφ _
  · have hinner : ∀ u d₁, Continuous fun t =>
        decompLocalPairMatT (mat t x)
          (WithLp.toLp 2 fun q => φ t (a, b, (x, q.1, z, Function.update D x q.2), Dct)) (u, d₁) :=
      fun u d₁ => by
        rw [show (fun t => decompLocalPairMatT (mat t x)
            (WithLp.toLp 2 fun q => φ t (a, b, (x, q.1, z, Function.update D x q.2), Dct)) (u, d₁)) =
          fun t => ∑ d₂ : Option (BitVec m), mat t x d₁ d₂ * φ t (a, b, (x, u, z, Function.update D x d₂), Dct)
          from funext fun t => decompLocalPairMatT_apply (mat t x) _ u d₁]
        exact continuous_finsetSum _ fun d₂ _ =>
          (hcont x d₁ d₂).mul (hφ (a, b, (x, u, z, Function.update D x d₂), Dct))
    have hxor : ∀ u d₁, Continuous fun t =>
        xorLocal m (decompLocalPairMatT (mat t x)
          (WithLp.toLp 2 fun q => φ t (a, b, (x, q.1, z, Function.update D x q.2), Dct))) (u, d₁) :=
      fun u d₁ => by cases d₁ with | none => exact hinner u none | some v => exact hinner (u ^^^ v) (some v)
    have heq : (fun t => liftImplToCt (progCompOMatT (mat t) xStar rStar) (φ t)
        (a, b, (x, y, z, D), Dct)) = fun t =>
        ∑ d₂ : Option (BitVec m), mat t x (D x) d₂ *
          xorLocal m (decompLocalPairMatT (mat t x)
            (WithLp.toLp 2 fun q => φ t (a, b, (x, q.1, z, Function.update D x q.2), Dct))) (y, d₂) :=
      funext fun t => by
        dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
        change (progCompOMatT (mat t) xStar rStar
          (WithLp.toLp 2 fun p' => φ t (a, b, p', Dct))) (x, y, z, D) = _
        dsimp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ite_eq_right hx, compOLocalMatT, LinearMap.comp_apply, decompLocalPairMatT_apply]; rfl
    rw [heq]; exact continuous_finsetSum _ fun d₂ _ => (hcont x (D x) d₂).mul (hxor y d₂)

/-- `D_FO`-bad-free invariant on `D2St`. -/
private def dbBadFreeCt (Bad : (T.Msg × T.PkHash) → BitVec m → Prop) (φ : D2St T m qD W) : Prop :=
  ∀ a b x y ws D Dct, (∃ x' v, D x' = some v ∧ Bad x' v) → φ (a, b, (x, y, ws, D), Dct) = 0

/-- `D_FO`-empty-at-`xStar` invariant on `D2St`. -/
private def dbEmptyAtCt (xStar : T.Msg × T.PkHash) (φ : D2St T m qD W) : Prop :=
  ∀ a b x y ws D Dct, (D xStar).isSome → φ (a, b, (x, y, ws, D), Dct) = 0

/-- Lifted `D_ct`-state evolution mirroring `mixedStateAtAux2`, taking explicit `.H_FO` and `.H_ss`
operators on `D2St`. -/
private def ctMixedStateAt (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ctOp foOp hssOp : D2Op T m qD W)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    (init : D2St T m qD W) : (r : ℕ) → r ≤ qD → D2St T m qD W :=
  let ctrlOp : (r : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r).length + 1) → D2Op T m qD W :=
    fun r k => liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r k)))
  let otherOp : XiphosOracleId → D2Op T m qD W := fun j =>
    if hj : j = .H_FO then foOp
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar))
  let _ := cfg
  let recOp : Fin qD → D2Op T m qD W := fun r => liftImplToCt (implRecUnitary A pv resp r)
  let otherOp' : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp (foOp.comp rFo) else otherOp j
  ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp' ctOp hssOp recOp init

omit [Fintype T.Msg] [DecidableEq T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [DecidableEq T.PkHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand] in
/-- Schedules of `A.toInteractiveQAlg pv` match `A.sched` verbatim, so oracle counts coincide. -/
private theorem totalQueryCount_toInteractiveQAlg (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (oid : XiphosOracleId) :
    totalQueryCount (A.toInteractiveQAlg pv).sched oid = A.qRO oid := rfl

/-- Raw ciphertext slot list on `D_ct` for the diagonal real-mode `.H_ss` oracle. -/
private noncomputable def rawSlotsCtReal (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) (Dfo : DB (T.Msg × T.PkHash) m)
    (p : T.Msg × T.CtHash) : List (T.Ct × Finset (BitVec m) × BitVec m) :=
  let tgt : Finset (BitVec m) := {cfg.codec.toCtHashEquiv.symm p.2}
  let xStar := smp.challengeFoKey cfg hPk
  (if p.1 = smp.mStar then [(smp.challengeCt cfg, tgt, smp.ssStarBits)] else []) ++
  (List.finRange M).filterMap fun j =>
    let pkJ := (smp.pubKeys cfg j).2
    let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
    if foKey = xStar then none
    else match Dfo foKey with
    | none => none
    | some rB =>
      let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
      if cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 then some (ctJ, tgt, hQ ctJ) else none

/-- Deduplicated ciphertext slot list on `D_ct` for the diagonal real-mode `.H_ss` oracle. -/
private noncomputable def slotsCtReal (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) (Dfo : DB (T.Msg × T.PkHash) m)
    (p : T.Msg × T.CtHash) : List (T.Ct × Finset (BitVec m) × BitVec m) :=
  dedupFst (rawSlotsCtReal cfg smp hPk hQ Dfo p)

/-- Raw ciphertext slot list on `D_ct` for the secret-free recorded-mode `.H_ss` oracle. -/
private noncomputable def rawSlotsCtRec (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (skipStar? : Option (T.Msg × T.PkHash)) (mStar : T.Msg) (ssStarBits : BitVec m)
    (Dfo : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash) :
    List (T.Ct × Finset (BitVec m) × BitVec m) :=
  let tgt : Finset (BitVec m) := {cfg.codec.toCtHashEquiv.symm p.2}
  (if p.1 = mStar then [(ctStar, tgt, ssStarBits)] else []) ++
  (List.finRange M).filterMap fun j =>
    let pkJ := pubKeys j
    let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
    if some foKey = skipStar? then none
    else match Dfo foKey with
    | none => none
    | some rB =>
      let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
      if ctJ ≠ ctStar then some (ctJ, tgt, hQ ctJ) else none

/-- Deduplicated ciphertext slot list on `D_ct` for the secret-free recorded-mode `.H_ss` oracle. -/
private noncomputable def slotsCtRec (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (skipStar? : Option (T.Msg × T.PkHash)) (mStar : T.Msg) (ssStarBits : BitVec m)
    (Dfo : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash) :
    List (T.Ct × Finset (BitVec m) × BitVec m) :=
  dedupFst (rawSlotsCtRec cfg pubKeys ctStar hPk hQ skipStar? mStar ssStarBits Dfo p)

private theorem length_filterMap_le_t {α β : Type*} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rs ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f a <;> simp [Nat.le_succ_of_le ih, Nat.succ_le_succ ih]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem rawSlotsCtReal_tgt (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) (Dfo : DB (T.Msg × T.PkHash) m)
    (p : T.Msg × T.CtHash) t (ht : t ∈ rawSlotsCtReal cfg smp hPk hQ Dfo p) :
    t.2.1 = {cfg.codec.toCtHashEquiv.symm p.2} := by
  rcases List.mem_append.mp ht with h1 | h2
  · by_cases hm : p.1 = smp.mStar
    · simp [hm] at h1; subst h1; rfl
    · simp [hm] at h1
  · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
    dsimp only at hj
    split_ifs at hj
    cases hD : Dfo _ with
    | none => rw [hD] at hj; cases hj
    | some rB =>
      rw [hD] at hj; dsimp only at hj; split_ifs at hj
      cases hj; rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem rawSlotsCtRec_tgt (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (skipStar? : Option (T.Msg × T.PkHash)) (mStar : T.Msg) (ssStarBits : BitVec m)
    (Dfo : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash) t
    (ht : t ∈ rawSlotsCtRec cfg pubKeys ctStar hPk hQ skipStar? mStar ssStarBits Dfo p) :
    t.2.1 = {cfg.codec.toCtHashEquiv.symm p.2} := by
  rcases List.mem_append.mp ht with h1 | h2
  · by_cases hm : p.1 = mStar
    · simp [hm] at h1; subst h1; rfl
    · simp [hm] at h1
  · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
    dsimp only at hj
    split_ifs at hj
    cases hD : Dfo _ with
    | none => rw [hD] at hj; cases hj
    | some rB =>
      rw [hD] at hj; dsimp only at hj; split_ifs at hj
      cases hj; rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem slotsCtReal_length_le (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) (Dfo : DB (T.Msg × T.PkHash) m)
    (p : T.Msg × T.CtHash) :
    (slotsCtReal cfg smp hPk hQ Dfo p).length ≤ M + 1 := by
  refine (dedupFst_length_le _).trans ?_
  dsimp only [rawSlotsCtReal]; rw [List.length_append]
  have h1 : (if p.1 = smp.mStar then [(smp.challengeCt cfg,
      ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), smp.ssStarBits)] else []).length ≤ 1 := by
    split_ifs <;> simp
  have h2 := (length_filterMap_le_t (fun j =>
    let pkJ := (smp.pubKeys cfg j).2
    let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
    if foKey = smp.challengeFoKey cfg hPk then none
    else match Dfo foKey with
    | none => none
    | some rB =>
      let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
      if cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 then
        some (ctJ, ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), hQ ctJ)
      else none) (List.finRange M)).trans_eq List.length_finRange
  exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_comm 1 M)

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
private theorem slotsCtRec_length_le (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (skipStar? : Option (T.Msg × T.PkHash)) (mStar : T.Msg) (ssStarBits : BitVec m)
    (Dfo : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash) :
    (slotsCtRec cfg pubKeys ctStar hPk hQ skipStar? mStar ssStarBits Dfo p).length ≤ M + 1 := by
  refine (dedupFst_length_le _).trans ?_
  dsimp only [rawSlotsCtRec]; rw [List.length_append]
  have h1 : (if p.1 = mStar then [(ctStar,
      ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), ssStarBits)] else []).length ≤ 1 := by
    split_ifs <;> simp
  have h2 := (length_filterMap_le_t (fun j =>
    let pkJ := pubKeys j
    let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
    if some foKey = skipStar? then none
    else match Dfo foKey with
    | none => none
    | some rB =>
      let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
      if ctJ ≠ ctStar then
        some (ctJ, ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), hQ ctJ)
      else none) (List.finRange M)).trans_eq List.length_finRange
  exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_comm 1 M)

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
/-- Agreement of `firstMatchVec (slotsCtReal ...)` with `ssFnRealOpt` on every total database
`fun p => some (hCt p)`. -/
private theorem firstMatchVec_slotsCtReal_eq_ssFnRealOpt (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hQ : T.Ct → BitVec m) (Dfo : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash) :
    firstMatchVec (slotsCtReal cfg smp hPk hQ Dfo p) (smp.hSs p) (fun c => some (hCt c)) =
      ssFnRealOpt cfg smp hCt hPk hQ Dfo p := by
  rw [slotsCtReal, firstMatchVec_dedupFst _ _ _ {cfg.codec.toCtHashEquiv.symm p.2}
    (rawSlotsCtReal_tgt cfg smp hPk hQ Dfo p)]
  have hfm : ∀ (js : List (Fin M)),
      firstMatchVec (js.filterMap fun j =>
        let pkJ := (smp.pubKeys cfg j).2
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if foKey = smp.challengeFoKey cfg hPk then none
        else match Dfo foKey with
        | none => none
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
          if cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 then
            some (ctJ, ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), hQ ctJ)
          else none) (smp.hSs p) (fun c => some (hCt c)) =
      match js.find? (fun j =>
        let pkJ := (smp.pubKeys cfg j).2
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if foKey = smp.challengeFoKey cfg hPk then false
        else match Dfo foKey with
        | none => false
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
          decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧
            cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) with
      | none => smp.hSs p
      | some j =>
        let pkJ := (smp.pubKeys cfg j).2
        match Dfo (p.1, cfg.codec.toPkHashEquiv (hPk pkJ)) with
        | none => smp.hSs p
        | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1) := by
    intro js; induction js with
    | nil => rfl
    | cons j rest ih =>
      dsimp only [List.filterMap_cons, List.find?_cons]
      by_cases hfo : (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
          smp.challengeFoKey cfg hPk
      · simp [hfo, ih]
      · rw [ite_eq_right hfo, ite_eq_right hfo]
        cases hD : Dfo (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
        | none => simp [ih]
        | some rB =>
          dsimp only
          set ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg j).2 p.1
          by_cases hd : cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1
          · rw [ite_eq_left hd]
            by_cases hc : cfg.codec.toCtHashEquiv (hCt ctJ) = p.2
            · have hmem : hCt ctJ ∈ ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)) := by
                rw [Finset.mem_singleton, ← hc, Equiv.symm_apply_apply]
              have hdec : decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧
                  cfg.codec.toCtHashEquiv (hCt ctJ) = p.2) = true := decide_eq_true ⟨hd, hc⟩
              rw [firstMatchVec]; simp only [hmem, ↓reduceIte, hdec, hD]; rfl
            · have hnmem : hCt ctJ ∉ ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)) := by
                rw [Finset.mem_singleton]; intro e; exact hc (by rw [e, Equiv.apply_symm_apply])
              simp [firstMatchVec, hd, hc, hnmem, ih]
          · rw [ite_eq_right hd]; simp [hd, ih]
  dsimp only [rawSlotsCtReal, ssFnRealOpt, HonestSample.challengeSsKey, HonestSample.challengeCth]
  by_cases hm : p.1 = smp.mStar
  · rw [ite_eq_left hm, List.singleton_append]
    by_cases hc : p.2 = cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))
    · have hp : p = (smp.mStar, cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))) := Prod.ext hm hc
      dsimp only [firstMatchVec]; simp [hp]
    · have hnmem : hCt (smp.challengeCt cfg) ∉
          ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)) := by
        rw [Finset.mem_singleton]; intro e; exact hc (by rw [e, Equiv.apply_symm_apply])
      have hne : p ≠ (smp.mStar, cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))) :=
        fun e => hc (congrArg Prod.snd e)
      dsimp only [firstMatchVec]; simp only [hnmem, ↓reduceIte, hne]
      rw [hfm (List.finRange M), firstGoodPublishedIdxOpt]
      have hf : (List.finRange M).find? (fun j =>
          let pkJ := (smp.pubKeys cfg j).2
          let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
          if foKey = smp.challengeFoKey cfg hPk then false
          else
            match Dfo foKey with
            | none => false
            | some rB =>
              let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
              decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) =
        (List.finRange M).find? (fun j =>
          have pkJ := (smp.pubKeys cfg j).2
          have foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
          if foKey = smp.challengeFoKey cfg hPk then false
          else
            match Dfo foKey with
            | none => false
            | some rB =>
              have ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
              decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) :=
        congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => by dsimp only)
      have hstep := congrArg (fun o : Option (Fin M) => match o with
        | none => smp.hSs p
        | some j =>
          match Dfo (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
          | none => smp.hSs p
          | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg j).2 p.1)) hf
      refine hstep.trans ?_
      congr 1; refine congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => ?_)
      dsimp only; split_ifs <;> try rfl
      cases Dfo _ with
      | none => rfl
      | some rB => exact congrArg (fun d => @decide _ d) (Subsingleton.elim _ _)
  · have hne : p ≠ (smp.mStar, cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))) :=
      fun e => hm (congrArg Prod.fst e)
    rw [ite_eq_right hm, List.nil_append]; simp only [hne, ↓reduceIte]
    rw [hfm (List.finRange M), firstGoodPublishedIdxOpt]
    have hf : (List.finRange M).find? (fun j =>
        let pkJ := (smp.pubKeys cfg j).2
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if foKey = smp.challengeFoKey cfg hPk then false
        else
          match Dfo foKey with
          | none => false
          | some rB =>
            let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
            decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) =
      (List.finRange M).find? (fun j =>
        have pkJ := (smp.pubKeys cfg j).2
        have foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if foKey = smp.challengeFoKey cfg hPk then false
        else
          match Dfo foKey with
          | none => false
          | some rB =>
            have ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
            decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) :=
      congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => by dsimp only)
    have hstep := congrArg (fun o : Option (Fin M) => match o with
      | none => smp.hSs p
      | some j =>
        match Dfo (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
        | none => smp.hSs p
        | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg j).2 p.1)) hf
    refine hstep.trans ?_
    congr 1; refine congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => ?_)
    dsimp only; split_ifs <;> try rfl
    cases Dfo _ with
    | none => rfl
    | some rB => exact congrArg (fun d => @decide _ d) (Subsingleton.elim _ _)

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
/-- Agreement of `firstMatchVec (slotsCtRec ...)` with `ssFnRecOpt` on every total database
`fun p => some (hCt p)`. -/
private theorem firstMatchVec_slotsCtRec_eq_ssFnRecOpt (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (mStar : T.Msg) (ssStarBits : BitVec m) (Dfo : DB (T.Msg × T.PkHash) m)
    (p : T.Msg × T.CtHash) :
    firstMatchVec (slotsCtRec cfg pubKeys ctStar hPk hQ skipStar? mStar ssStarBits Dfo p)
        (hSs p) (fun c => some (hCt c)) =
      ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ skipStar?
        (some ((mStar, cfg.codec.toCtHashEquiv (hCt ctStar)), ssStarBits)) Dfo p := by
  rw [slotsCtRec, firstMatchVec_dedupFst _ _ _ {cfg.codec.toCtHashEquiv.symm p.2}
    (rawSlotsCtRec_tgt cfg pubKeys ctStar hPk hQ skipStar? mStar ssStarBits Dfo p)]
  have hfm : ∀ (js : List (Fin M)),
      firstMatchVec (js.filterMap fun j =>
        let pkJ := pubKeys j
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if some foKey = skipStar? then none
        else match Dfo foKey with
        | none => none
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
          if ctJ ≠ ctStar then
            some (ctJ, ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), hQ ctJ)
          else none) (hSs p) (fun c => some (hCt c)) =
      match js.find? (fun j =>
        let pkJ := pubKeys j
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if some foKey = skipStar? then false
        else match Dfo foKey with
        | none => false
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
          decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) with
      | none => hSs p
      | some j =>
        let pkJ := pubKeys j
        match Dfo (p.1, cfg.codec.toPkHashEquiv (hPk pkJ)) with
        | none => hSs p
        | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1) := by
    intro js; induction js with
    | nil => rfl
    | cons j rest ih =>
      dsimp only [List.filterMap_cons, List.find?_cons]
      by_cases hfo : some (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = skipStar?
      · simp only [hfo, ↓reduceIte]; exact ih
      · rw [ite_eq_right hfo, ite_eq_right hfo]
        cases hD : Dfo (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
        | none => exact ih
        | some rB =>
          dsimp only
          set ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) p.1
          by_cases hd : ctJ ≠ ctStar
          · rw [show (if ctJ ≠ ctStar then some (ctJ, ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), hQ ctJ) else none) =
              some (ctJ, ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)), hQ ctJ) from ite_eq_left hd]
            by_cases hc : cfg.codec.toCtHashEquiv (hCt ctJ) = p.2
            · have hmem : hCt ctJ ∈ ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)) := by
                rw [Finset.mem_singleton, ← hc, Equiv.symm_apply_apply]
              have hdec : decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2) = true :=
                decide_eq_true ⟨hd, hc⟩
              rw [firstMatchVec]; simp only [hmem, ↓reduceIte, hdec, hD]; rfl
            · have hnmem : hCt ctJ ∉ ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)) := by
                rw [Finset.mem_singleton]; intro e; exact hc (by rw [e, Equiv.apply_symm_apply])
              have hdec : decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2) = false :=
                decide_eq_false (fun h => hc h.2)
              rw [firstMatchVec]; dsimp only; simp only [hnmem, ↓reduceIte, hdec]; exact ih
          · rw [ite_eq_right hd]
            have hdec : decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2) = false :=
              decide_eq_false (fun h => hd h.1)
            rw [hdec]; exact ih
  dsimp only [rawSlotsCtRec, ssFnRecOpt]
  by_cases hm : p.1 = mStar
  · rw [ite_eq_left hm, List.singleton_append]
    by_cases hc : p.2 = cfg.codec.toCtHashEquiv (hCt ctStar)
    · have hp : p = (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) := Prod.ext hm hc
      simp [firstMatchVec, hp]
    · have hnmem : hCt ctStar ∉ ({cfg.codec.toCtHashEquiv.symm p.2} : Finset (BitVec m)) := by
        rw [Finset.mem_singleton]; intro e; exact hc (by rw [e, Equiv.apply_symm_apply])
      have hne : p ≠ (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) :=
        fun e => hc (congrArg Prod.snd e)
      dsimp only [firstMatchVec]; simp only [hnmem, ↓reduceIte, hne, decide_false, Bool.false_eq_true]
      rw [hfm (List.finRange M)]
      have hf : (List.finRange M).find? (fun j =>
          let pkJ := pubKeys j
          let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
          if some foKey = skipStar? then false
          else
            match Dfo foKey with
            | none => false
            | some rB =>
              let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
              decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) =
        (List.finRange M).find? (fun j =>
          have pkJ := pubKeys j
          have foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
          if some foKey = skipStar? then false
          else
            match Dfo foKey with
            | none => false
            | some rB =>
              have ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
              decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) :=
        congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => by dsimp only)
      have hstep := congrArg (fun o : Option (Fin M) => match o with
        | none => hSs p
        | some j =>
          match Dfo (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
          | none => hSs p
          | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) p.1)) hf
      refine hstep.trans ?_
      congr 1; refine congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => ?_)
      dsimp only; split_ifs <;> try rfl
      cases Dfo _ with
      | none => rfl
      | some rB => exact congrArg (fun d => @decide _ d) (Subsingleton.elim _ _)
  · have hne : p ≠ (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) :=
      fun e => hm (congrArg Prod.fst e)
    rw [ite_eq_right hm, List.nil_append]; simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hfm (List.finRange M)]
    have hf : (List.finRange M).find? (fun j =>
        let pkJ := pubKeys j
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if some foKey = skipStar? then false
        else
          match Dfo foKey with
          | none => false
          | some rB =>
            let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
            decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) =
      (List.finRange M).find? (fun j =>
        have pkJ := pubKeys j
        have foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if some foKey = skipStar? then false
        else
          match Dfo foKey with
          | none => false
          | some rB =>
            have ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
            decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) :=
      congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => by dsimp only)
    have hstep := congrArg (fun o : Option (Fin M) => match o with
      | none => hSs p
      | some j =>
        match Dfo (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
        | none => hSs p
        | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) p.1)) hf
    refine hstep.trans ?_
    congr 1; refine congrArg (fun f => List.find? f (List.finRange M)) (funext fun j => ?_)
    dsimp only; split_ifs <;> try rfl
    cases Dfo _ with
    | none => rfl
    | some rB => exact congrArg (fun d => @decide _ d) (Subsingleton.elim _ _)

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.Msg] [Fintype T.CtHash] [DecidableEq T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
/-- Exact agreement of `slotsCtReal` and `slotsCtRec` under `firstMatchVec` on every `Bad`-free
`D_FO` and every `D_ct` (even colliding `D_ct`), assuming challenge decryption succeeds. -/
private theorem firstMatchVec_slotsCtReal_eq_rec_of_badFree (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar)
    (Dfo : DB (T.Msg × T.PkHash) m)
    (hnb : ¬ ∃ x v, Dfo x = some v ∧ BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x v)
    (Dct : DB T.Ct m) (p : T.Msg × T.CtHash) :
    firstMatchVec (slotsCtReal cfg smp hPk hQ Dfo p) (smp.hSs p) Dct =
      firstMatchVec (slotsCtRec cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        hPk hQ (some (smp.challengeFoKey cfg hPk)) smp.mStar smp.ssStarBits Dfo p)
        (smp.hSs p) Dct := by
  let tgt : Finset (BitVec m) := {cfg.codec.toCtHashEquiv.symm p.2}
  rw [slotsCtReal, slotsCtRec,
    firstMatchVec_dedupFst _ _ _ tgt (rawSlotsCtReal_tgt cfg smp hPk hQ Dfo p),
    firstMatchVec_dedupFst _ _ _ tgt (rawSlotsCtRec_tgt cfg (fun j => (smp.pubKeys cfg j).2)
      (smp.challengeCt cfg) hPk hQ (some (smp.challengeFoKey cfg hPk)) smp.mStar smp.ssStarBits Dfo p)]
  have hfm_eq : ∀ (js : List (Fin M)),
      (¬ (p.1 = smp.mStar ∧ Dct (smp.challengeCt cfg) = some (cfg.codec.toCtHashEquiv.symm p.2))) →
      firstMatchVec (js.filterMap fun j =>
        let pkJ := (smp.pubKeys cfg j).2
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if foKey = smp.challengeFoKey cfg hPk then none
        else match Dfo foKey with
        | none => none
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
          if cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 then some (ctJ, tgt, hQ ctJ) else none)
        (smp.hSs p) Dct =
      firstMatchVec (js.filterMap fun j =>
        let pkJ := (smp.pubKeys cfg j).2
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if some foKey = some (smp.challengeFoKey cfg hPk) then none
        else match Dfo foKey with
        | none => none
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
          if ctJ ≠ smp.challengeCt cfg then some (ctJ, tgt, hQ ctJ) else none)
        (smp.hSs p) Dct := fun js hnot => by
    induction js with
    | nil => rfl
    | cons j rest ih =>
      dsimp only [List.filterMap_cons]
      by_cases hfo : (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
          smp.challengeFoKey cfg hPk
      · simp [hfo, ih]
      · have hfo' : ¬ some (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
            some (smp.challengeFoKey cfg hPk) := fun e => hfo (Option.some.inj e)
        rw [ite_eq_right hfo, ite_eq_right hfo']
        cases hD : Dfo (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
        | none => exact ih
        | some rB =>
          dsimp only
          set ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg j).2 p.1
          have hdec : cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 := by
            by_contra hne; exact hnb ⟨_, rB, hD, j, rfl, hne⟩
          rw [ite_eq_left hdec]
          by_cases hct : ctJ = smp.challengeCt cfg
          · have hm : p.1 = smp.mStar := by rw [← hdec, hct, hcorr]
            have hne_d : Dct (smp.challengeCt cfg) ≠ some (cfg.codec.toCtHashEquiv.symm p.2) :=
              fun hd => hnot ⟨hm, hd⟩
            rw [ite_eq_right (not_not.mpr hct)]
            dsimp only [firstMatchVec]; rw [hct]
            cases hDc : Dct (smp.challengeCt cfg) with
            | none => exact ih
            | some y =>
              have hy : y ∉ tgt := by
                rw [Finset.mem_singleton]; intro e; exact hne_d (by rw [hDc, e])
              simp only [hy, ↓reduceIte]; exact ih
          · rw [ite_eq_left hct]
            dsimp only [firstMatchVec]
            cases Dct ctJ with
            | none => exact ih
            | some y => by_cases hy : y ∈ tgt <;> simp [hy, ih]
  by_cases hch : p.1 = smp.mStar ∧ Dct (smp.challengeCt cfg) = some (cfg.codec.toCtHashEquiv.symm p.2)
  · simp only [rawSlotsCtReal, rawSlotsCtRec, hch.1, ↓reduceIte, List.singleton_append,
      firstMatchVec, hch.2, Finset.mem_singleton]
  · by_cases hm : p.1 = smp.mStar
    · dsimp only [rawSlotsCtReal, rawSlotsCtRec]
      conv_lhs => rw [ite_eq_left hm, List.singleton_append]
      conv_rhs => rw [ite_eq_left hm, List.singleton_append]
      cases hDc : Dct (smp.challengeCt cfg) with
      | none =>
        rw [firstMatchVec, hDc]; dsimp only
        rw [firstMatchVec, hDc]; dsimp only
        exact hfm_eq (List.finRange M) hch
      | some y =>
        have hy : y ∉ tgt := by
          rw [Finset.mem_singleton]; intro e; exact hch ⟨hm, by rw [hDc, e]⟩
        rw [firstMatchVec, hDc]; dsimp only; rw [ite_eq_right hy]
        rw [firstMatchVec, hDc]; dsimp only; rw [ite_eq_right hy]
        exact hfm_eq (List.finRange M) hch
    · dsimp only [rawSlotsCtReal, rawSlotsCtRec]
      conv_lhs => rw [ite_eq_right hm, List.nil_append]
      conv_rhs => rw [ite_eq_right hm, List.nil_append]
      exact hfm_eq (List.finRange M) hch

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.PkHash] [DecidableEq T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] [Fintype T.FoRand] in
/-- Exact agreement of `decapRespDiag` and `decapRespRec` when `D_FO` is `Bad`-free and empty at
`xStar`. -/
private theorem decapRespDiag_eq_rec_of_badFree (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (qStar : DecapQuery T)
    (ctStarD : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) (Dfo : DB (T.Msg × T.PkHash) m)
    (hempty : Dfo (smp.challengeFoKey cfg hPk) = none)
    (hnb : ¬ ∃ x v, Dfo x = some v ∧ BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x v) :
    decapRespDiag cfg smp qStar ctStarD hQ hPk hKdf q Dfo =
      decapRespRec cfg (fun j => (smp.pubKeys cfg j).2) qStar ctStarD hQ hPk hKdf q Dfo := by
  dsimp only [decapRespDiag, decapRespRec, implicitHqRecordedOracle]
  by_cases hct : q.ctX = qStar.ctX
  · simp [hct]
  · simp only [hct, ↓reduceIte, nonCtStarInfo]
    cases ha : cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
        cfg.codec.toSharedSecretEquiv (hQ q.ctX)))) q.aeadCt with
    | none => rfl
    | some pt =>
      dsimp only
      cases hf : findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => rfl
      | some j =>
        dsimp only
        let pkD := (smp.pubKeys cfg j).2
        let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
        let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkD))
        have hiff : (∃ (msg' : T.Msg) (rBits : BitVec m),
              Dfo (msg', cfg.codec.toPkHashEquiv (hPk pkD)) = some rBits ∧
              cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) pkD msg' = q.ctX) ↔
            (foKey ≠ smp.challengeFoKey cfg hPk ∧ ∃ rB : BitVec m, Dfo foKey = some rB ∧
              q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg) := by
          constructor
          · rintro ⟨msg', rBits, hDr, henc⟩
            have hdec : msg' = msg := by
              by_contra hne
              exact hnb ⟨(msg', cfg.codec.toPkHashEquiv (hPk pkD)), rBits, hDr,
                ⟨j, rfl, fun heq => hne (by
                  change msg' = cfg.alg.pkeDecrypt smp.secretVec q.ctX
                  rw [← henc]; exact heq.symm)⟩⟩
            subst hdec
            refine ⟨?_, rBits, hDr, henc.symm⟩
            intro heq; change (msg, cfg.codec.toPkHashEquiv (hPk pkD)) = _ at heq
            rw [heq, hempty] at hDr; cases hDr
          · rintro ⟨_, rB, hDr, henc⟩; exact ⟨msg, rB, hDr, henc.symm⟩
        by_cases hfo : foKey = smp.challengeFoKey cfg hPk
        · rw [ite_eq_left hfo, ite_eq_right (fun h => (hiff.mp h).1 hfo)]
        · rw [ite_eq_right hfo]
          cases hD : Dfo foKey with
          | none =>
            rw [ite_eq_right (fun h => by obtain ⟨_, rB, hDr, _⟩ := hiff.mp h; rw [hD] at hDr; cases hDr)]
          | some rB =>
            dsimp only
            by_cases he : q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg
            · rw [ite_eq_left he, ite_eq_left (hiff.mpr ⟨hfo, rB, hD, he⟩)]
            · rw [ite_eq_right he, ite_eq_right (fun h => by
                obtain ⟨_, rB', hDr, he'⟩ := hiff.mp h
                rw [hD] at hDr; cases hDr; exact he he')]

/-- Bounding `|measProb P s₁ - measProb P s₂| ≤ 2 * ‖s₁ - s₂‖` for orthogonal projector `P` and
states of norm at most `1`. -/
private theorem abs_measProb_sub_le_two_norm {ι : Type*} [Fintype ι]
    {P : QState ι →ₗ[ℂ] QState ι} (hP : IsProj P)
    {s₁ s₂ : QState ι} (h1 : ‖s₁‖ ≤ 1) (h2 : ‖s₂‖ ≤ 1) :
    |measProb P s₁ - measProb P s₂| ≤ 2 * ‖s₁ - s₂‖ := by
  unfold measProb
  have ha : ‖P s₁‖ ≤ 1 := (hP.norm_le s₁).trans h1
  have hb : ‖P s₂‖ ≤ 1 := (hP.norm_le s₂).trans h2
  have hdiff : |‖P s₁‖ - ‖P s₂‖| ≤ ‖s₁ - s₂‖ :=
    (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact hP.norm_le _)
  calc |‖P s₁‖ ^ 2 - ‖P s₂‖ ^ 2|
      = |(‖P s₁‖ - ‖P s₂‖) * (‖P s₁‖ + ‖P s₂‖)| := by ring_nf
    _ = |‖P s₁‖ - ‖P s₂‖| * (‖P s₁‖ + ‖P s₂‖) := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ ‖s₁ - s₂‖ * 2 :=
        mul_le_mul hdiff (by linarith [ha, hb]) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = 2 * ‖s₁ - s₂‖ := by ring

omit [DecidableEq W] [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand] in
/-- Exact `decompPubOp` perturbation bound when replacing `decompPubOp ∘ ctHssCleanOp ∘ decompPubOp`
by `ctHssCleanOp` on any `D_ct`-collision-free state (`dbCollisionProj φ = 0`). -/
private theorem norm_decompPubOpCt_hssClean_sub_le (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (hPk : T.Pk → BitVec m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m)
    (xStar : T.Msg × T.PkHash) (mStar : T.Msg) (ssStarBits : BitVec m)
    (keepCt : T.Msg → T.Ct → Prop) [∀ msg ct, Decidable (keepCt msg ct)]
    (hkeep_nodup : ∀ j₁ j₂, cfg.codec.toPkHashEquiv (hPk (pubKeys j₁)) =
      cfg.codec.toPkHashEquiv (hPk (pubKeys j₂)) → j₁ = j₂)
    {εSpread : ℝ} (hε : 0 ≤ εSpread)
    (hspread_pk : ∀ (j : Fin M) (msg : T.Msg) (ct : T.Ct),
      ((Finset.univ.filter fun rB : BitVec m =>
        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) msg = ct).card : ℝ) /
        (2 ^ m : ℝ) ≤ εSpread)
    (φ : D2St T m qD W) (hnc_ct : dbCollisionProj φ = 0) :
    let rawSlots (Dfo : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash) :
        List (T.Ct × Finset (BitVec m) × BitVec m) :=
      let tgt : Finset (BitVec m) := {cfg.codec.toCtHashEquiv.symm p.2}
      (if p.1 = mStar then [(ctStar, tgt, ssStarBits)] else []) ++
      (List.finRange M).filterMap fun j =>
        let pkJ := pubKeys j
        let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
        if foKey = xStar then none
        else match Dfo foKey with
        | none => none
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
          if keepCt p.1 ctJ then some (ctJ, tgt, hQ ctJ) else none
    let slots (z : ImplBasis T m qD W) := dedupFst (rawSlots z.2.2.2 (implHssAccess.getX z))
    let dflt (z : ImplBasis T m qD W) := hSs (implHssAccess.getX z)
    let hssClean := ctHssCleanOp implHssAccess slots dflt
      (fun _ _ => rfl) (fun _ _ => rfl)
    let dpCt := liftImplToCt (T := T) (m := m) (qD := qD) (W := W)
      (decompPubOp cfg pubKeys hPk (some xStar))
    ‖dpCt (hssClean (dpCt φ)) - hssClean φ‖ ≤
      4 * Real.sqrt (2 * (M : ℝ) * εSpread) * ‖φ‖ := by
  intro rawSlots slots dflt hssClean dpCt
  let Pref0 := T.Ct × BitVec m × (T.Msg × T.PkHash) × BitVec m ×
    {ws : MixedLiveWS (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
      (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) // (ws.1.1 .H_ss).2 = 0#m} ×
    DB T.Ct m
  let WS := MixedLiveWS (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
    (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
  let setYws (ws : WS) (y : BitVec m) : WS :=
    ((Function.update ws.1.1 .H_ss ((ws.1.1 .H_ss).1, y), ws.1.2), ws.2)
  let e : (Pref0 × (BitVec m × DB (T.Msg × T.PkHash) m)) ≃ D2Basis T m qD W :=
    { toFun := fun ⟨(a, b, x, yF, ws0, Dct), (y, Dfo)⟩ =>
        (a, b, (x, yF, setYws ws0.1 y, Dfo), Dct)
      invFun := fun (a, b, (x, yF, ws, Dfo), Dct) =>
        ((a, b, x, yF, ⟨setYws ws 0#m, by simp [setYws]⟩, Dct), ((ws.1.1 .H_ss).2, Dfo))
      left_inv := fun ⟨⟨_, _, _, _, ⟨ws0, h0⟩, _⟩, ⟨y, _⟩⟩ => by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))))
          (Prod.ext (by simp [setYws]) rfl)
        apply Subtype.ext
        rcases ws0 with ⟨⟨reg, w⟩, rc⟩
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        exact funext fun j => by
          by_cases hj : j = XiphosOracleId.H_ss
          · subst hj; exact Prod.ext (by simp [setYws]) (by simpa [setYws] using h0.symm)
          · simp [setYws, hj]
      right_inv := fun ⟨_, _, ⟨_, _, ⟨⟨reg, w⟩, rc⟩, _⟩, _⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl
          (Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl))) rfl))
        exact funext fun j => by
          by_cases hj : j = XiphosOracleId.H_ss
          · subst hj; simp [setYws]
          · simp [setYws, hj] }
  have hsq : ‖dpCt (hssClean (dpCt φ)) - hssClean φ‖ ^ 2 ≤
      (4 * Real.sqrt (2 * (M : ℝ) * εSpread) * ‖φ‖) ^ 2 := by
    rw [QState.norm_sq_eq, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hfib : ∀ q0 : Pref0,
        ∑ p : BitVec m × DB (T.Msg × T.PkHash) m,
            ‖(dpCt (hssClean (dpCt φ)) - hssClean φ) (e (q0, p))‖ ^ 2 ≤
          (4 * Real.sqrt (2 * (M : ℝ) * εSpread)) ^ 2 *
            ∑ p : BitVec m × DB (T.Msg × T.PkHash) m, ‖φ (e (q0, p))‖ ^ 2 := by
      rintro ⟨a, b, xF, yF, ws0, Dct⟩
      let ψf : QState (BitVec m × DB (T.Msg × T.PkHash) m) :=
        WithLp.toLp 2 fun p => φ (e ((a, b, xF, yF, ws0, Dct), p))
      by_cases hcol : dbHasCollision Dct
      · have hψ0 : ψf = 0 := by
          ext ⟨y, Dfo⟩
          have hz := congrArg (fun χ : D2St T m qD W => χ (e ((a, b, xF, yF, ws0, Dct), (y, Dfo)))) hnc_ct
          change φ (e ((a, b, xF, yF, ws0, Dct), (y, Dfo))) = 0
          simpa [dbCollisionProj, dbPropProj, coordProj_apply, e, hcol] using hz
        have hzero_f : ∀ y Dfo, (dpCt (hssClean (dpCt φ)) - hssClean φ)
            (e ((a, b, xF, yF, ws0, Dct), (y, Dfo))) = 0 := fun y Dfo => by
          have h1 : ∀ (χ : D2St T m qD W), dbCollisionProj χ = 0 →
              ∀ y' Dfo', χ (e ((a, b, xF, yF, ws0, Dct), (y', Dfo'))) = 0 := fun χ hχ y' Dfo' => by
            have := congrArg (fun u : D2St T m qD W => u (e ((a, b, xF, yF, ws0, Dct), (y', Dfo')))) hχ
            simpa [dbCollisionProj, dbPropProj, coordProj_apply, e, hcol] using this
          have hnc_dp : ∀ χ, dbCollisionProj χ = 0 → dbCollisionProj (dpCt χ) = 0 := fun χ hχ => by
            rw [← liftImplToCt_comm_dbCollisionProj, hχ, map_zero]
          have hnc_hs : ∀ χ, dbCollisionProj χ = 0 → dbCollisionProj (hssClean χ) = 0 := fun χ hχ => by
            have hf := ctHssCleanOp_fixDB implHssAccess slots dflt (fun _ _ => rfl) (fun _ _ => rfl)
              dbHasCollision χ
            have hl : dbCollisionProj χ = WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then χ t else 0 := by
              ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
            have hr : dbCollisionProj (hssClean χ) =
                WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then hssClean χ t else 0 := by
              ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
            have hc : dbCollisionProj (hssClean χ) = hssClean (dbCollisionProj χ) := by
              rw [hl, hr]; exact hf.symm
            rw [hc, hχ, map_zero]
          rw [PiLp.sub_apply]
          rw [h1 _ (hnc_dp _ (hnc_hs _ (hnc_dp _ hnc_ct))) y Dfo,
            h1 _ (hnc_hs _ hnc_ct) y Dfo, sub_self]
        rw [Finset.sum_eq_zero fun ⟨y, Dfo⟩ _ => by rw [hzero_f y Dfo]; simp]
        exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · -- `Dct` is collision-free on this fiber.
        let pSs : T.Msg × T.CtHash := (ws0.1.1.1 XiphosOracleId.H_ss).1
        let msg : T.Msg := pSs.1
        let cth : T.CtHash := pSs.2
        let tgt : BitVec m := cfg.codec.toCtHashEquiv.symm cth
        let xs : List (T.Msg × T.PkHash) := (List.finRange M).filterMap fun j =>
          let x := (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))
          if x = xStar then none else some x
        have hxs_nodup : xs.Nodup := by
          have hnd : ∀ (l : List (Fin M)), l.Nodup →
              (l.filterMap fun j =>
                let x := (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))
                if x = xStar then none else some x).Nodup := fun l hl => by
            induction l with
            | nil => simp
            | cons j rs ih =>
              rw [List.nodup_cons] at hl
              dsimp only [List.filterMap_cons]
              split_ifs with h
              · exact ih hl.2
              · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hl.2⟩
                rcases List.mem_filterMap.mp hm with ⟨j', hj', he⟩
                split_ifs at he
                have heq := congrArg Prod.snd (Option.some.inj he)
                exact hl.1 ((hkeep_nodup j' j heq) ▸ hj')
          exact hnd _ (List.nodup_finRange M)
        -- Characterize `dpCt` on this fiber as `decompListPair m xs`.
        have hdp_eq : ∀ (χ : D2St T m qD W) (y : BitVec m) (Dfo : DB (T.Msg × T.PkHash) m),
            dpCt χ (e ((a, b, xF, yF, ws0, Dct), (y, Dfo))) =
              decompListPair m xs (WithLp.toLp 2 fun q => χ (e ((a, b, xF, yF, ws0, Dct), q))) (y, Dfo) := by
          intro χ y Dfo
          have haux : ∀ (js : List (Fin M)) (ψ0 : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m))
              (Dfo : DB (T.Msg × T.PkHash) m),
              decompOptList m (js.map (pubCoordFn cfg pubKeys hPk (some xStar))) ψ0
                ((xF, yF, setYws ws0.1 y), Dfo) =
              decompList m (js.filterMap fun j =>
                let x := (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))
                if x = xStar then none else some x)
                (WithLp.toLp 2 fun D' => ψ0 ((xF, yF, setYws ws0.1 y), D')) Dfo := by
            intro js; induction js with
            | nil => intro _ _; rfl
            | cons j rs ih =>
              intro ψ0 Dfo
              change decompAtDBOpt m (pubCoordFn cfg pubKeys hPk (some xStar) j)
                  (decompOptList m (rs.map (pubCoordFn cfg pubKeys hPk (some xStar))) ψ0)
                  ((xF, yF, setYws ws0.1 y), Dfo) = _
              have hc_val : pubCoordFn cfg pubKeys hPk (some xStar) j (xF, yF, setYws ws0.1 y) =
                  if (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = xStar then none
                  else some (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) := by
                dsimp only [pubCoordFn, setYws, msg, pSs]
                simp only [Function.update_self, Option.some.injEq]
              by_cases hx : (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = xStar
              · simp only [decompAtDBOpt, LinearMap.coe_mk, AddHom.coe_mk,
                  hc_val, hx, ↓reduceIte, List.filterMap_cons]
                exact ih ψ0 Dfo
              · simp only [decompAtDBOpt, LinearMap.coe_mk, AddHom.coe_mk,
                  hc_val, hx, ↓reduceIte, List.filterMap_cons, decompList, decompCoord]
                exact Finset.sum_congr rfl fun d' _ => congrArg _ (ih ψ0 (Function.update Dfo _ d'))
          dsimp only [dpCt, liftImplToCt, decompPubOp, pubCoordList]
          rw [liftAdvOp_apply]; dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
          change decompOptList m _ _ ((xF, yF, setYws ws0.1 y), Dfo) = _
          rw [haux]; rfl
        have hsum_eq : ∑ p : BitVec m × DB (T.Msg × T.PkHash) m,
              ‖(dpCt (hssClean (dpCt φ)) - hssClean φ) (e ((a, b, xF, yF, ws0, Dct), p))‖ ^ 2 =
            ‖decompListPair m xs (WithLp.toLp 2 fun q =>
                hssClean (dpCt φ) (e ((a, b, xF, yF, ws0, Dct), q))) -
              WithLp.toLp 2 fun q => hssClean φ (e ((a, b, xF, yF, ws0, Dct), q))‖ ^ 2 := by
          rw [QState.norm_sq_eq]
          refine Finset.sum_congr rfl fun ⟨y, Dfo⟩ _ => ?_
          congr 2
          change (dpCt (hssClean (dpCt φ)) (e ((a, b, xF, yF, ws0, Dct), (y, Dfo))) -
            hssClean φ (e ((a, b, xF, yF, ws0, Dct), (y, Dfo)))) =
            (decompListPair m xs (WithLp.toLp 2 fun q =>
                hssClean (dpCt φ) (e ((a, b, xF, yF, ws0, Dct), q))) (y, Dfo) -
              hssClean φ (e ((a, b, xF, yF, ws0, Dct), (y, Dfo))))
          rw [hdp_eq]
        -- Build the `D_FO` `firstMatch` representation of `hssClean` on this fixed `Dct` fiber.
        have hmatch_eq : ∃ (foSlots : List ((T.Msg × T.PkHash) × Finset (BitVec m) × BitVec m))
            (d0 : BitVec m),
            (foSlots.map Prod.fst).Nodup ∧
            (∀ x ∈ foSlots.map Prod.fst, x ∈ xs) ∧
            foSlots.length ≤ M ∧
            (∀ t ∈ foSlots, (t.2.1.card : ℝ) / (2 ^ m : ℝ) ≤ εSpread) ∧
            ∀ (χ : D2St T m qD W) (y : BitVec m) (Dfo : DB (T.Msg × T.PkHash) m),
              hssClean χ (e ((a, b, xF, yF, ws0, Dct), (y, Dfo))) =
                firstMatchXorOp foSlots d0
                  (WithLp.toLp 2 fun q => χ (e ((a, b, xF, yF, ws0, Dct), q))) (y, Dfo) := by
          by_cases hch : msg = mStar ∧ Dct ctStar = some tgt
          · refine ⟨[], ssStarBits, List.nodup_nil, by simp, Nat.zero_le M, by simp, fun χ y Dfo => ?_⟩
            have hf : firstMatchVec (slots (xF, yF, setYws ws0.1 y, Dfo))
                (dflt (xF, yF, setYws ws0.1 y, Dfo)) Dct = ssStarBits := by
              have hd_eq : dflt (xF, yF, setYws ws0.1 y, Dfo) = hSs pSs := by
                simp [dflt, implHssAccess, setYws, pSs]
              rw [show slots _ = dedupFst (rawSlots Dfo pSs) by simp [slots, implHssAccess, setYws, pSs],
                hd_eq,
                firstMatchVec_dedupFst _ _ _ {tgt} (by
                  intro t ht; rcases List.mem_append.mp ht with h1 | h2
                  · by_cases hm : pSs.1 = mStar
                    · rw [ite_eq_left hm, List.mem_singleton] at h1; subst h1; rfl
                    · rw [ite_eq_right hm] at h1; cases h1
                  · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
                    dsimp only at hj; split_ifs at hj
                    cases hD : Dfo _ with
                    | none => rw [hD] at hj; cases hj
                    | some rB =>
                      rw [hD] at hj; dsimp only at hj; split_ifs at hj
                      cases hj; rfl)]
              dsimp only [rawSlots, msg] at hch
              dsimp only [rawSlots]; rw [ite_eq_left hch.1, List.singleton_append]
              rw [firstMatchVec, show Dct ctStar = some tgt from hch.2]; dsimp only
              rw [ite_eq_left (Finset.mem_singleton.mpr (by dsimp only [tgt, pSs]))]
            simp only [hssClean, ctHssCleanOp, involUnitary_apply, e, Equiv.coe_fn_mk, hf]
            change χ (a, b, (xF, yF, setYws (setYws ws0.1 y) (y ^^^ ssStarBits), Dfo), Dct) =
              χ (a, b, (xF, yF, setYws ws0.1 (y ^^^ ssStarBits), Dfo), Dct)
            simp [setYws]
          · by_cases hex : ∃ ctTgt : T.Ct, Dct ctTgt = some tgt
            · rcases hex with ⟨ctTgt, hctTgt⟩
              have huniq : ∀ ct', Dct ct' = some tgt → ct' = ctTgt := fun ct' hct' => by
                by_contra hne; exact hcol ⟨ct', ctTgt, hne, tgt, hct', hctTgt⟩
              let foSlots : List ((T.Msg × T.PkHash) × Finset (BitVec m) × BitVec m) :=
                (List.finRange M).filterMap fun j =>
                  let pkJ := pubKeys j
                  let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkJ))
                  if foKey = xStar ∨ ¬ keepCt msg ctTgt then none
                  else some (foKey, Finset.univ.filter fun rB : BitVec m =>
                    cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ msg = ctTgt, hQ ctTgt)
              refine ⟨foSlots, hSs pSs, ?_, ?_, ?_, ?_, fun χ y Dfo => ?_⟩
              · have hnd : ∀ l : List (Fin M), l.Nodup →
                    ((l.filterMap fun j =>
                      let pkJ := pubKeys j
                      let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkJ))
                      if foKey = xStar ∨ ¬ keepCt msg ctTgt then none
                      else some (foKey, Finset.univ.filter fun rB : BitVec m =>
                        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ msg = ctTgt, hQ ctTgt)).map
                      Prod.fst).Nodup := fun l hl => by
                  induction l with
                  | nil => simp
                  | cons j rs ih =>
                    rw [List.nodup_cons] at hl
                    dsimp only [List.filterMap_cons]
                    split_ifs with h
                    · exact ih hl.2
                    · rw [List.map_cons, List.nodup_cons]
                      refine ⟨fun hm => ?_, ih hl.2⟩
                      rcases List.mem_map.mp hm with ⟨t, ht, hfst⟩
                      rcases List.mem_filterMap.mp ht with ⟨j', hj', he⟩
                      split_ifs at he; simp at he; subst he
                      exact hl.1 ((hkeep_nodup j' j (congrArg Prod.snd hfst)) ▸ hj')
                exact hnd _ (List.nodup_finRange M)
              · intro x hx
                rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
                rcases List.mem_filterMap.mp ht with ⟨j, hj, he⟩
                dsimp only at he; split_ifs at he with h
                simp at he; subst he
                refine List.mem_filterMap.mpr ⟨j, hj, ?_⟩
                simp [not_or.mp h |>.1]
              · exact (length_filterMap_le_t _ _).trans_eq List.length_finRange
              · intro t ht
                rcases List.mem_filterMap.mp ht with ⟨j, _, he⟩
                dsimp only at he; split_ifs at he; simp at he; subst he
                exact hspread_pk j msg ctTgt
              · have hf : firstMatchVec (slots (xF, yF, setYws ws0.1 y, Dfo))
                    (dflt (xF, yF, setYws ws0.1 y, Dfo)) Dct =
                    firstMatchVec foSlots (hSs pSs) Dfo := by
                  rw [show slots _ = dedupFst (rawSlots Dfo pSs) by simp [slots, implHssAccess, setYws, pSs],
                    firstMatchVec_dedupFst _ _ _ {tgt} (by
                      intro t ht; rcases List.mem_append.mp ht with h1 | h2
                      · by_cases hm : pSs.1 = mStar
                        · simp [hm] at h1; subst h1; rfl
                        · simp [hm] at h1
                      · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
                        dsimp only at hj; split_ifs at hj
                        cases hD : Dfo _ with
                        | none => rw [hD] at hj; cases hj
                        | some rB =>
                          rw [hD] at hj; dsimp only at hj; split_ifs at hj
                          cases hj; rfl)]
                  have hhead : firstMatchVec (rawSlots Dfo pSs) (hSs pSs) Dct =
                      firstMatchVec ((List.finRange M).filterMap fun j =>
                        let pkJ := pubKeys j
                        let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkJ))
                        if foKey = xStar then none
                        else match Dfo foKey with
                        | none => none
                        | some rB =>
                          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ msg
                          if keepCt msg ctJ then some (ctJ, {tgt}, hQ ctJ) else none)
                        (hSs pSs) Dct := by
                    dsimp only [rawSlots]
                    by_cases hm : msg = mStar
                    · have hm' : pSs.1 = mStar := hm
                      rw [ite_eq_left hm', List.singleton_append]
                      dsimp only [firstMatchVec]
                      cases hDc : Dct ctStar with
                      | none => rfl
                      | some y' =>
                        have hy' : y' ∉ ({tgt} : Finset (BitVec m)) := by
                          rw [Finset.mem_singleton]; intro e; exact hch ⟨hm, by rw [hDc, e]⟩
                        dsimp only; rw [ite_eq_right hy']
                    · have hm' : pSs.1 ≠ mStar := hm
                      rw [ite_eq_right hm', List.nil_append]
                  rw [show dflt (xF, yF, setYws ws0.1 y, Dfo) = hSs pSs by
                    simp [dflt, implHssAccess, setYws, pSs], hhead]
                  have hjs : ∀ js : List (Fin M),
                      firstMatchVec (js.filterMap fun j =>
                        let pkJ := pubKeys j
                        let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkJ))
                        if foKey = xStar then none
                        else match Dfo foKey with
                        | none => none
                        | some rB =>
                          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ msg
                          if keepCt msg ctJ then some (ctJ, {tgt}, hQ ctJ) else none)
                        (hSs pSs) Dct =
                      firstMatchVec (js.filterMap fun j =>
                        let pkJ := pubKeys j
                        let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkJ))
                        if foKey = xStar ∨ ¬ keepCt msg ctTgt then none
                        else some (foKey, Finset.univ.filter fun rB : BitVec m =>
                          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ msg = ctTgt, hQ ctTgt))
                        (hSs pSs) Dfo := fun js => by
                    induction js with
                    | nil => rfl
                    | cons j rs ih =>
                      dsimp only [List.filterMap_cons]
                      by_cases hfo : (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = xStar
                      · simp [hfo, ih]
                      · rw [ite_eq_right hfo]
                        cases hD : Dfo (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
                        | none =>
                          by_cases hk : keepCt msg ctTgt <;> simp [hfo, hk, firstMatchVec, hD, ih]
                        | some rB =>
                          dsimp only
                          set ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) msg
                          by_cases hct_eq : ctJ = ctTgt
                          · rw [hct_eq]
                            by_cases hk : keepCt msg ctTgt
                            · simp [hfo, hk, firstMatchVec, hctTgt, hD, ctJ, hct_eq]
                            · simp [hfo, hk, ih]
                          · have hmiss : ∀ v', Dct ctJ = some v' → v' ≠ tgt :=
                              fun v' hv' e => hct_eq (huniq ctJ (hv'.trans (congrArg some e)))
                            by_cases hk : keepCt msg ctJ
                            · rw [ite_eq_left hk]; dsimp only [firstMatchVec]
                              cases hDj : Dct ctJ with
                              | none =>
                                by_cases hk2 : keepCt msg ctTgt <;>
                                  simp [hfo, hk2, firstMatchVec, hD, ctJ, hct_eq, ih]
                              | some v' =>
                                have hnm : v' ∉ ({tgt} : Finset (BitVec m)) := by
                                  rw [Finset.mem_singleton]; exact hmiss v' hDj
                                dsimp only; simp only [hnm, ↓reduceIte]
                                by_cases hk2 : keepCt msg ctTgt <;>
                                  simp [hfo, hk2, firstMatchVec, hD, ctJ, hct_eq, ih]
                            · rw [ite_eq_right hk]
                              by_cases hk2 : keepCt msg ctTgt <;>
                                simp [hfo, hk2, firstMatchVec, hD, ctJ, hct_eq, ih]
                  exact hjs (List.finRange M)
                simp only [hssClean, ctHssCleanOp, involUnitary_apply, e, Equiv.coe_fn_mk, hf]
                change χ (a, b, (xF, yF, setYws (setYws ws0.1 y)
                    (y ^^^ firstMatchVec foSlots (hSs pSs) Dfo), Dfo), Dct) = _
                simp [setYws, firstMatchXorOp]
            · push Not at hex
              refine ⟨[], hSs pSs, List.nodup_nil, by simp, Nat.zero_le M, by simp, fun χ y Dfo => ?_⟩
              have hf : firstMatchVec (slots (xF, yF, setYws ws0.1 y, Dfo))
                  (dflt (xF, yF, setYws ws0.1 y, Dfo)) Dct = hSs pSs := by
                have hnone : ∀ (l : List (T.Ct × Finset (BitVec m) × BitVec m)),
                    (∀ t ∈ l, t.2.1 = {tgt}) → firstMatchVec l (hSs pSs) Dct = hSs pSs :=
                  fun l hl => by
                    induction l with
                    | nil => rfl
                    | cons t rs ih =>
                      have hS := hl t (List.mem_cons_self ..)
                      dsimp only [firstMatchVec]; rw [hS]
                      cases hDt : Dct t.1 with
                      | none => exact ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
                      | some y' =>
                        have hnm : y' ∉ ({tgt} : Finset (BitVec m)) := by
                          rw [Finset.mem_singleton]; intro e; exact hex t.1 (by rw [hDt, e])
                        simp only [hnm, ↓reduceIte]; exact ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
                refine hnone _ fun t ht => ?_
                have hmem := dedupFst_mem ht
                rcases List.mem_append.mp hmem with h1 | h2
                · simp only [implHssAccess, setYws, Function.update_self] at h1
                  by_cases hm : pSs.1 = mStar
                  · rw [ite_eq_left hm, List.mem_singleton] at h1; subst h1; rfl
                  · rw [ite_eq_right hm] at h1; cases h1
                · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
                  dsimp only at hj; split_ifs at hj
                  cases hD : Dfo _ with
                  | none => rw [hD] at hj; cases hj
                  | some rB =>
                    rw [hD] at hj; dsimp only at hj; split_ifs at hj
                    cases hj; rfl
              simp only [hssClean, ctHssCleanOp, involUnitary_apply, e, Equiv.coe_fn_mk, hf]
              change χ (a, b, (xF, yF, setYws (setYws ws0.1 y) (y ^^^ hSs pSs), Dfo), Dct) = _
              simp [setYws, firstMatchXorOp, firstMatchVec]
        obtain ⟨foSlots, d0, hnd, hsub, hlen, hdens, hX_eq⟩ := hmatch_eq
        rw [hsum_eq]
        have hlhs_f : decompListPair m xs (WithLp.toLp 2 fun q =>
              hssClean (dpCt φ) (e ((a, b, xF, yF, ws0, Dct), q))) -
            WithLp.toLp 2 (fun q => hssClean φ (e ((a, b, xF, yF, ws0, Dct), q))) =
            decompListPair m xs (firstMatchXorOp foSlots d0 (decompListPair m xs ψf)) -
              firstMatchXorOp foSlots d0 ψf := by
          ext ⟨y, Dfo⟩
          rw [PiLp.sub_apply, PiLp.sub_apply]
          change decompListPair m xs _ (y, Dfo) - hssClean φ (e ((a, b, xF, yF, ws0, Dct), (y, Dfo))) = _
          rw [hX_eq φ y Dfo]
          exact congrArg (· - firstMatchXorOp foSlots d0 ψf (y, Dfo))
            (congrArg (fun u => decompListPair m xs u (y, Dfo)) (by
              ext ⟨y', Dfo'⟩; rw [hX_eq (dpCt φ) y' Dfo']
              exact congrArg (fun u => firstMatchXorOp foSlots d0 u (y', Dfo')) (by
                ext ⟨y'', Dfo''⟩; exact hdp_eq φ y'' Dfo'')))
        rw [hlhs_f, ← show ‖ψf‖ ^ 2 = ∑ p, ‖φ (e ((a, b, xF, yF, ws0, Dct), p))‖ ^ 2 from
          (QState.norm_sq_eq ψf), ← mul_pow]
        have hb := norm_decompListPair_superset_firstMatchXor_sub_le xs hxs_nodup foSlots hnd
          hsub hε hdens d0 ψf
        have hlen_le : 4 * Real.sqrt (2 * (foSlots.length : ℝ) * εSpread) ≤
            4 * Real.sqrt (2 * (M : ℝ) * εSpread) := by
          have : (foSlots.length : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hlen
          gcongr
        exact pow_le_pow_left₀ (norm_nonneg _)
          (hb.trans (mul_le_mul_of_nonneg_right hlen_le (norm_nonneg ψf))) 2
    calc ∑ q0 : Pref0, ∑ p, ‖(dpCt (hssClean (dpCt φ)) - hssClean φ) (e (q0, p))‖ ^ 2
        ≤ ∑ q0 : Pref0, (4 * Real.sqrt (2 * (M : ℝ) * εSpread)) ^ 2 *
            ∑ p, ‖φ (e (q0, p))‖ ^ 2 := Finset.sum_le_sum fun q0 _ => hfib q0
      _ = (4 * Real.sqrt (2 * (M : ℝ) * εSpread)) ^ 2 * ‖φ‖ ^ 2 := by
          rw [← Finset.mul_sum, QState.norm_sq_eq, ← Equiv.sum_comp e]
          exact congrArg _ (Fintype.sum_prod_type fun p => ‖φ (e p)‖ ^ 2).symm
      _ = (4 * Real.sqrt (2 * (M : ℝ) * εSpread) * ‖φ‖) ^ 2 := (mul_pow _ _ 2).symm
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

omit [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed]
  [Fintype T.FoRand] in
/-- `ctMixedStateAt` has unit norm whenever `ctOp`, `foOp`, and `hssOp` are unitary. -/
private theorem ctMixedStateAt_norm (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ctOp foOp hssOp : D2Op T m qD W)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    (hct : IsUnitary ctOp) (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp)
    (init : D2St T m qD W) (r : ℕ) (hr : r ≤ qD) :
    ‖ctMixedStateAt cfg A pv xStar H_rest ctOp foOp hssOp resp init r hr‖ = ‖init‖ := by
  let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
      D2Op T m qD W := fun r' k =>
    liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
    .H_FO rfl xStar))
  let otherOp' : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp (foOp.comp rFo)
    else if hj : j = .H_FO then foOp
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  let recOp : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv resp r')
  have hctrl_u : ∀ r' k, IsUnitary (ctrlOp r' k) := fun r' k =>
    liftImplToCt_isUnitary (liftAdvOp_isUnitary (liftRight2_isUnitary
      (mixedCtrlBlockUnitary_isUnitary (A.toInteractiveQAlg pv) r' k)))
  have hrFo_u : IsUnitary rFo :=
    liftImplToCt_isUnitary (liftAdvOp_isUnitary (by
      convert routeTargetMixed_isUnitary (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
        (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
        (iTarget := XiphosOracleId.H_FO) (hi := rfl) (xStar := xStar)))
  have hother_u : ∀ j, IsUnitary (otherOp' j) := fun j => by
    dsimp only [otherOp']; split_ifs with h1
    · exact hrFo_u.comp (hfo.comp hrFo_u)
    · exact liftImplToCt_isUnitary (liftAdvOp_isUnitary (liftRight2_isUnitary
        (liftLeft_isUnitary (multiXorOracle_isUnitary (dom := xiphosQDom T) (outBits := fun _ => m)
          (W := W) j (H_rest ⟨j, h1⟩)))))
  have hrec_u : ∀ r', IsUnitary (recOp r') := fun r' =>
    liftImplToCt_isUnitary (implRecUnitary_isUnitary A pv resp r')
  have hblk : ∀ r' n hn ψ,
      ‖ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp' ctOp hssOp r' n hn ψ‖ = ‖ψ‖ := by
    intro r' n; induction n with
    | zero => intro _ ψ; exact (hctrl_u r' _).norm_eq ψ
    | succ n ih =>
      intro hn ψ; simp only [ctBlockOpAux, LinearMap.comp_apply]
      rw [(hctrl_u r' _).norm_eq]
      have hs : ∀ χ, ‖(match ((A.toInteractiveQAlg pv).sched r')[n] with
          | .H_ct => ctOp | .H_ss => hssOp | j => otherOp' j) χ‖ = ‖χ‖ := fun χ => by
        cases ((A.toInteractiveQAlg pv).sched r')[n] with
        | H_ct => exact hct.norm_eq χ
        | H_ss => exact hhss.norm_eq χ
        | H_div | H_fb | H_pk | H_FO | H_KDF => exact (hother_u _).norm_eq χ
      exact (hs _).trans (ih (Nat.le_of_succ_le hn) ψ)
  dsimp only [ctMixedStateAt]
  induction r with
  | zero => exact hblk ⟨0, Nat.zero_lt_succ qD⟩ _ _ init
  | succ r ih =>
    dsimp only [ctStateAtAux]
    rw [hblk, (hrec_u ⟨r, hr⟩).norm_eq, ih (Nat.le_of_succ_le hr)]

omit [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand] in
/-- `dbScaleOpCt` similarity conjugation of `ctMixedStateAt` when `hssOp` reads `D_FO` diagonally
and `sc x none = 1`. -/
private theorem ctMixedStateAt_dbScale_conj (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ctOp hssOp : D2Op T m qD W)
    (hct_comm : ∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) φ,
      ctOp (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (ctOp φ))
    (hhss_comm : ∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) φ,
      hssOp (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (hssOp φ))
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    {mat₁ mat₂ : (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    {sc : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ}
    (hsc : ∀ x d, sc x d ≠ 0) (hnone : ∀ x, sc x none = 1)
    (hsim : ∀ x d₁ d₂, (sc x d₁ : ℂ)⁻¹ * mat₁ x d₁ d₂ * (sc x d₂ : ℂ) = mat₂ x d₁ d₂)
    (init : D2St T m qD W)
    (hinit_empty : ∀ a b x y ws D Dct, D ≠ emptyDB (T.Msg × T.PkHash) m →
      init (a, b, (x, y, ws, D), Dct) = 0)
    (r : ℕ) (hr : r ≤ qD) :
    dbScaleOpCt (fun x d => (sc x d)⁻¹)
      (ctMixedStateAt cfg A pv xStar H_rest ctOp
        (liftImplToCt (progCompOMatT mat₁ xStar rStar)) hssOp resp init r hr) =
      ctMixedStateAt cfg A pv xStar H_rest ctOp
        (liftImplToCt (progCompOMatT mat₂ xStar rStar)) hssOp resp init r hr := by
  let fo₁ := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompOMatT mat₁ xStar rStar)
  let fo₂ := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompOMatT mat₂ xStar rStar)
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
    .H_FO rfl xStar))
  let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
      D2Op T m qD W := fun r' k =>
    liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
  let otherOp (fo : D2Op T m qD W) : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp (fo.comp rFo)
    else if hj : j = .H_FO then fo
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  let recOp : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv resp r')
  have hcomm_conj : ∀ {U : D2Op T m qD W},
      (∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) (φ : D2St T m qD W),
        U (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (U φ)) →
      ∀ (φ : D2St T m qD W), dbScaleOpCt (fun x d => (sc x d)⁻¹) (U (dbScaleOpCt sc φ)) = U φ :=
    fun hU φ => by rw [hU, dbScaleOpCt_inv_comp hsc]
  have hlift_comm : ∀ (V : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W)),
      (∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) ψ,
        V (WithLp.toLp 2 fun t => (dbScaleT sc' t.2.2.2 : ℂ) * ψ t) =
          WithLp.toLp 2 fun t => (dbScaleT sc' t.2.2.2 : ℂ) * V ψ t) →
      ∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) φ,
        liftImplToCt V (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (liftImplToCt V φ) := fun V hV sc' φ => by
    ext ⟨a, b, z, Dct⟩
    dsimp only [liftImplToCt, dbScaleOpCt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [liftAdvOp_apply, liftAdvOp_apply]
    dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrArg (· z) (hV sc' (WithLp.toLp 2 fun z' => φ (a, b, z', Dct)))
  have hctrl_c : ∀ r' k sc' φ, ctrlOp r' k (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (ctrlOp r' k φ) :=
    fun r' k => hlift_comm _ fun sc' ψ => by
      ext ⟨a1, b1, ws, D⟩
      change (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)
        ((dbScaleT sc' D : ℂ) • WithLp.toLp 2 fun t => ψ (t.1, t.2.1, t.2.2, D))) (a1, b1, ws) = _
      rw [map_smul]; rfl
  have hrFo_c : ∀ sc' φ, rFo (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (rFo φ) :=
    hlift_comm _ fun _ _ => by ext ⟨_, _, ⟨⟨_, _⟩, _⟩, _⟩; rfl
  have hrec_c : ∀ r' sc' φ, recOp r' (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (recOp r' φ) :=
    fun r' => hlift_comm _ fun _ _ => by ext ⟨_, _, ⟨_, _⟩, _⟩; rfl
  have hstep : ∀ (oid : XiphosOracleId) (φ : D2St T m qD W),
      dbScaleOpCt (fun x d => (sc x d)⁻¹)
        ((match oid with | .H_ct => ctOp | .H_ss => hssOp | j => otherOp fo₁ j) (dbScaleOpCt sc φ)) =
      (match oid with | .H_ct => ctOp | .H_ss => hssOp | j => otherOp fo₂ j) φ := fun oid φ => by
    cases oid with
    | H_ct => exact hcomm_conj hct_comm φ
    | H_ss => exact hcomm_conj hhss_comm φ
    | H_FO =>
      exact dbScaleOpCt_comp_conj hsc (hcomm_conj hrFo_c)
        (dbScaleOpCt_comp_conj hsc (progCompOMatT_dbScale_conj hsc hsim xStar rStar)
          (hcomm_conj hrFo_c)) φ
    | H_div | H_fb | H_pk | H_KDF =>
      refine hcomm_conj (hlift_comm _ fun sc' ψ => ?_) φ
      ext ⟨_, _, ⟨⟨_, _⟩, _⟩, _⟩; rfl
  have hblk : ∀ r' n hn φ,
      dbScaleOpCt (fun x d => (sc x d)⁻¹)
        (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₁) ctOp hssOp r' n hn
          (dbScaleOpCt sc φ)) =
      ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₂) ctOp hssOp r' n hn φ := by
    intro r' n; induction n with
    | zero => intro _ φ; exact hcomm_conj (hctrl_c r' ⟨0, Nat.zero_lt_succ _⟩) φ
    | succ n ih =>
      intro hn φ
      exact dbScaleOpCt_comp_conj hsc (hcomm_conj (hctrl_c r' _))
        (dbScaleOpCt_comp_conj hsc (hstep _) (ih (Nat.le_of_succ_le hn))) φ
  have hinit_sc : dbScaleOpCt sc init = init := by
    ext ⟨a, b, ⟨x, y, ws, D⟩, Dct⟩
    rw [dbScaleOpCt_apply]
    by_cases hD : D = emptyDB (T.Msg × T.PkHash) m
    · subst hD; rw [show dbScaleT sc (emptyDB (T.Msg × T.PkHash) m) = 1 from
        Finset.prod_eq_one fun x' _ => hnone x', Complex.ofReal_one, one_mul]
    · rw [hinit_empty a b x y ws D Dct hD, mul_zero]
  have hmain : ∀ r (hr : r ≤ qD),
      dbScaleOpCt (fun x d => (sc x d)⁻¹)
        (ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₁) ctOp hssOp recOp init r hr) =
      ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₂) ctOp hssOp recOp init r hr := by
    intro r; induction r with
    | zero =>
      intro _; dsimp only [ctStateAtAux]
      conv_lhs => rw [← hinit_sc]
      exact hblk ⟨0, Nat.zero_lt_succ qD⟩ _ _ init
    | succ r ih =>
      intro hr; dsimp only [ctStateAtAux]
      have hc := dbScaleOpCt_comp_conj hsc (hblk ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _))
        (hcomm_conj (hrec_c ⟨r, hr⟩))
        (ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₂) ctOp hssOp recOp init r
          (Nat.le_of_succ_le hr))
      simp only [LinearMap.comp_apply] at hc
      conv_lhs at hc => rw [← ih (Nat.le_of_succ_le hr), dbScaleOpCt_comp_inv hsc]
      exact hc
  exact hmain r hr

omit [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed]
  [Fintype T.FoRand] in
/-- Coordinatewise polynomial degree of `ctMixedStateAt` is at most `2 * A.qRO .H_FO` when
`ctOp` and `hssOp` are independent of `t`. -/
private theorem ctMixedStateAt_hasPolyDeg (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ctOp hssOp : D2Op T m qD W)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    {mat : ℝ → (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    (hdeg : ∀ x d₁ d₂, HasPolyDegT 1 (fun t => mat t x d₁ d₂))
    (init : D2St T m qD W) :
    ∀ s, HasPolyDegT (2 * A.qRO .H_FO)
      (fun t => ctMixedStateAt cfg A pv xStar H_rest ctOp
        (liftImplToCt (progCompOMatT (mat t) xStar rStar)) hssOp resp init qD (le_refl qD) s) := by
  let fo := fun t => liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompOMatT (mat t) xStar rStar)
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
    .H_FO rfl xStar))
  let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
      D2Op T m qD W := fun r' k =>
    liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
  let otherOp (t : ℝ) : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp ((fo t).comp rFo)
    else if hj : j = .H_FO then fo t
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  let recOp : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv resp r')
  have hblk : ∀ r' n hn {dψ : ℕ} {φ : ℝ → D2St T m qD W},
      (∀ s, HasPolyDegT dψ (fun t => φ t s)) →
      ∀ s, HasPolyDegT (2 * prefixCount ((A.toInteractiveQAlg pv).sched r') .H_FO n + dψ)
        (fun t => ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp t) ctOp hssOp
          r' n hn (φ t) s) := by
    intro r' n; induction n with
    | zero =>
      intro _ dψ φ hφ s
      simp only [ctBlockOpAux, prefixCount_zero, mul_zero, zero_add]
      exact HasPolyDegT.linearMap _ hφ s
    | succ n ih =>
      intro hn dψ φ hφ s
      have h1 := ih (Nat.le_of_succ_le hn) hφ
      have h2 : ∀ s', HasPolyDegT (2 * (if ((A.toInteractiveQAlg pv).sched r')[n] = .H_FO then 1 else 0) +
          (2 * prefixCount ((A.toInteractiveQAlg pv).sched r') .H_FO n + dψ))
          (fun t => (match ((A.toInteractiveQAlg pv).sched r')[n] with
            | .H_ct => ctOp | .H_ss => hssOp | j => otherOp t j)
            (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp t) ctOp hssOp
              r' n (Nat.le_of_succ_le hn) (φ t)) s') := fun s' => by
        cases hoid : ((A.toInteractiveQAlg pv).sched r')[n] with
        | H_FO =>
          have ha : ∀ s'', HasPolyDegT (2 * prefixCount ((A.toInteractiveQAlg pv).sched r') .H_FO n + dψ)
              (fun t => rFo (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp t) ctOp hssOp
                r' n (Nat.le_of_succ_le hn) (φ t)) s'') := HasPolyDegT.linearMap rFo h1
          have hb := progCompOMatT_hasPolyDeg hdeg xStar rStar ha
          exact (HasPolyDegT.linearMap rFo hb s').mono (by simp only [↓reduceIte]; omega)
        | H_ct => exact (HasPolyDegT.linearMap ctOp h1 s').mono (by simp)
        | H_ss => exact (HasPolyDegT.linearMap hssOp h1 s').mono (by simp)
        | H_div | H_fb | H_pk | H_KDF => exact (HasPolyDegT.linearMap _ h1 s').mono (by simp)
      refine (HasPolyDegT.linearMap (ctrlOp r' ⟨n + 1, Nat.lt_succ_of_le hn⟩) h2 s).mono ?_
      rw [prefixCount_succ ((A.toInteractiveQAlg pv).sched r') .H_FO hn]
      by_cases hfo : ((A.toInteractiveQAlg pv).sched r')[n] = .H_FO <;> (simp [hfo]; try omega)
  have hst : ∀ r (hr : r ≤ qD) s,
      HasPolyDegT (2 * roundCount (A.toInteractiveQAlg pv).sched .H_FO (r + 1))
        (fun t => ctMixedStateAt cfg A pv xStar H_rest ctOp (fo t) hssOp resp init r hr s) := by
    intro r; induction r with
    | zero =>
      intro _ s
      have h := hblk ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) (fun s' => HasPolyDegT.const (d := 0) (init s')) s
      rw [prefixCount_length, add_zero] at h
      have hrc : roundCount (A.toInteractiveQAlg pv).sched .H_FO 1 =
          ((A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩).count .H_FO := by
        rw [roundCount_succ _ _ (Nat.zero_le qD), roundCount_zero, zero_add]
      exact h.mono (by rw [hrc])
    | succ r ih =>
      intro hr s
      have hrec := HasPolyDegT.linearMap (recOp ⟨r, hr⟩) (ih (Nat.le_of_succ_le hr))
      have h := hblk ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) hrec s
      rw [prefixCount_length] at h
      exact h.mono (by rw [roundCount_succ _ _ hr]; omega)
  intro s
  exact (hst qD (le_refl qD) s).mono (by
    rw [roundCount_last, totalQueryCount_toInteractiveQAlg])

omit [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed]
  [Fintype T.FoRand] in
/-- Coordinatewise continuity of `ctMixedStateAt` when `mat` varies continuously in `t`. -/
private theorem ctMixedStateAt_continuous (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ctOp hssOp : D2Op T m qD W)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    {mat : ℝ → (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    (hcont : ∀ x d₁ d₂, Continuous fun t => mat t x d₁ d₂)
    (init : D2St T m qD W) :
    ∀ s, Continuous fun t => ctMixedStateAt cfg A pv xStar H_rest ctOp
      (liftImplToCt (progCompOMatT (mat t) xStar rStar)) hssOp resp init qD (le_refl qD) s := by
  let fo := fun t => liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompOMatT (mat t) xStar rStar)
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
    .H_FO rfl xStar))
  let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
      D2Op T m qD W := fun r' k =>
    liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
  let otherOp (t : ℝ) : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp ((fo t).comp rFo)
    else if hj : j = .H_FO then fo t
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  let recOp : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv resp r')
  have hblk : ∀ r' n hn {φ : ℝ → D2St T m qD W},
      (∀ s, Continuous fun t => φ t s) →
      ∀ s, Continuous fun t => ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp t) ctOp hssOp
        r' n hn (φ t) s := by
    intro r' n; induction n with
    | zero => intro _ _ hφ; exact continuous_linearMap_apply_t _ hφ
    | succ n ih =>
      intro hn φ hφ
      have h1 := ih (Nat.le_of_succ_le hn) hφ
      have h2 : ∀ s', Continuous fun t => (match ((A.toInteractiveQAlg pv).sched r')[n] with
          | .H_ct => ctOp | .H_ss => hssOp | j => otherOp t j)
          (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp t) ctOp hssOp
            r' n (Nat.le_of_succ_le hn) (φ t)) s' := fun s' => by
        cases ((A.toInteractiveQAlg pv).sched r')[n] with
        | H_FO =>
          exact continuous_linearMap_apply_t rFo
            (progCompOMatT_continuous hcont xStar rStar (continuous_linearMap_apply_t rFo h1)) s'
        | H_ct => exact continuous_linearMap_apply_t ctOp h1 s'
        | H_ss => exact continuous_linearMap_apply_t hssOp h1 s'
        | H_div | H_fb | H_pk | H_KDF => exact continuous_linearMap_apply_t _ h1 s'
      exact continuous_linearMap_apply_t (ctrlOp r' ⟨n + 1, Nat.lt_succ_of_le hn⟩) h2
  have hst : ∀ r (hr : r ≤ qD) s,
      Continuous fun t => ctMixedStateAt cfg A pv xStar H_rest ctOp (fo t) hssOp resp init r hr s := by
    intro r; induction r with
    | zero => intro _; exact hblk _ _ _ (fun _ => continuous_const)
    | succ r ih => intro hr; exact hblk _ _ _ (continuous_linearMap_apply_t _ (ih (Nat.le_of_succ_le hr)))
  exact hst qD (le_refl qD)

omit [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed]
  [Fintype T.FoRand] in
/-- Exact equality of diagonal and recorded `noDecomp` states on `D2St` whenever `mat` vanishes on
transitions out of `BadFoEntry` and challenge decryption succeeds. -/
private theorem ctMixedStateAt_diag_eq_rec_of_vanish (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar)
    {mat : (T.Msg × T.PkHash) → Option (BitVec m) → Option (BitVec m) → ℂ}
    (hvan : ∀ x v, BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x v →
      mat x (some v) none = 0 ∧
      ∀ y', ¬ BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x y' →
        mat x (some v) (some y') = 0)
    (ctOp : D2Op T m qD W)
    (hct_e : ∀ φ, dbEmptyAtCt (smp.challengeFoKey cfg hPk) φ →
      dbEmptyAtCt (smp.challengeFoKey cfg hPk) (ctOp φ))
    (hct_b : ∀ φ, dbBadFreeCt (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk) φ →
      dbBadFreeCt (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk) (ctOp φ))
    (init : D2St T m qD W)
    (hinit_e : dbEmptyAtCt (smp.challengeFoKey cfg hPk) init)
    (hinit_b : dbBadFreeCt (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk) init) :
    let pv := honestView cfg smp b
    let xStar := smp.challengeFoKey cfg hPk
    let qStar := smp.challengeQuery cfg b
    let pubKeys := fun j => (smp.pubKeys cfg j).2
    let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
    let H_rest := implOtherTables cfg smp (fun _ => 0#m) hPk hQ
    let hssD := ctHssCleanOp implHssAccess
      (fun z => slotsCtReal cfg smp hPk hQ z.2.2.2 (implHssAccess.getX z))
      (fun z => smp.hSs (implHssAccess.getX z)) (fun z y => by simp [implHssAccess])
      (fun z y => by simp [implHssAccess])
    let hssR := ctHssCleanOp implHssAccess
      (fun z => slotsCtRec cfg pubKeys (smp.challengeCt cfg) hPk hQ (some xStar)
        smp.mStar smp.ssStarBits z.2.2.2 (implHssAccess.getX z))
      (fun z => smp.hSs (implHssAccess.getX z)) (fun z y => by simp [implHssAccess])
      (fun z y => by simp [implHssAccess])
    let respD := decapRespDiag cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg)
    let respR := decapRespRec cfg pubKeys qStar ctStarD hQ hPk (smp.programHKdf cfg)
    ctMixedStateAt cfg A pv xStar H_rest ctOp
        (liftImplToCt (progCompOMatT mat xStar smp.rStarBits)) hssD respD init qD (le_refl qD) =
      ctMixedStateAt cfg A pv xStar H_rest ctOp
        (liftImplToCt (progCompOMatT mat xStar smp.rStarBits)) hssR respR init qD (le_refl qD) := by
  intro pv xStar qStar pubKeys ctStarD H_rest hssD hssR respD respR
  let Bad := BadFoEntry cfg smp.secretVec pubKeys hPk
  let fo := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompOMatT mat xStar smp.rStarBits)
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
    .H_FO rfl xStar))
  let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
      D2Op T m qD W := fun r' k =>
    liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
  let otherOp : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp (fo.comp rFo)
    else if hj : j = .H_FO then fo
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  let recD : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv respD r')
  let recR : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv respR r')
  have hlift_e : ∀ (V : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W)),
      (∀ ψ, dbEmptyAt xStar ψ → dbEmptyAt xStar (V ψ)) →
      ∀ φ, dbEmptyAtCt xStar φ → dbEmptyAtCt xStar (liftImplToCt V φ) := fun V hV φ hφ a b x y ws D Dct hs => by
    dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
    dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
    exact hV _ (fun x' y' ws' D' hs' => hφ a b x' y' ws' D' Dct hs') x y ws D hs
  have hlift_bf : ∀ (V : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W)),
      (∀ (ψ : QState (ImplBasis T m qD W)),
        (∀ x y ws D, (∃ x' v, D x' = some v ∧ Bad x' v) → ψ (x, y, ws, D) = 0) →
        ∀ x y ws D, (∃ x' v, D x' = some v ∧ Bad x' v) → V ψ (x, y, ws, D) = 0) →
      ∀ φ, dbBadFreeCt Bad φ → dbBadFreeCt Bad (liftImplToCt V φ) := fun V hV φ hφ a b x y ws D Dct hB => by
    dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
    dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
    exact hV _ (fun x' y' ws' D' hB' => hφ a b x' y' ws' D' Dct hB') x y ws D hB
  have hctrl_e : ∀ r' k φ, dbEmptyAtCt xStar φ → dbEmptyAtCt xStar (ctrlOp r' k φ) :=
    fun r' k => hlift_e _ fun _ h => dbEmptyAt_liftAdvOp xStar _ h
  have hctrl_b : ∀ r' k φ, dbBadFreeCt Bad φ → dbBadFreeCt Bad (ctrlOp r' k φ) :=
    fun r' k => hlift_bf _ fun ψ hψ x y ws D hB => by
      change (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)
        (WithLp.toLp 2 fun t => ψ (t.1, t.2.1, t.2.2, D))) (x, y, ws) = 0
      rw [show (WithLp.toLp 2 fun t : _ × BitVec m × _ => ψ (t.1, t.2.1, t.2.2, D)) = 0 by
        ext ⟨_, _, _⟩; exact hψ _ _ _ _ hB, map_zero]; rfl
  have hrFo_e : ∀ φ, dbEmptyAtCt xStar φ → dbEmptyAtCt xStar (rFo φ) :=
    hlift_e _ fun _ h => dbEmptyAt_liftAdvOp xStar _ h
  have hrFo_b : ∀ φ, dbBadFreeCt Bad φ → dbBadFreeCt Bad (rFo φ) :=
    hlift_bf _ fun ψ hψ _ _ _ D hB => hψ _ _ _ D hB
  have hfo_e : ∀ φ, dbEmptyAtCt xStar φ → dbEmptyAtCt xStar (fo φ) :=
    hlift_e _ fun ψ hψ x y ws D hs => by
      by_cases hx : x = xStar
      · simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte]
        exact hψ xStar _ ws D hs
      · simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte,
          compOLocalMatT, LinearMap.comp_apply, decompLocalPairMatT_apply]
        have hz : ∀ u d₁, decompLocalPairMatT (mat x)
            (WithLp.toLp 2 fun q => ψ (x, q.1, ws, Function.update D x q.2)) (u, d₁) = 0 :=
          fun u d₁ => by
            rw [decompLocalPairMatT_apply]
            exact Finset.sum_eq_zero fun d₂ _ => by
              change mat x d₁ d₂ * ψ (x, u, ws, Function.update D x d₂) = 0
              rw [hψ x u ws (Function.update D x d₂) (by rwa [Function.update_of_ne (Ne.symm hx)])]
              exact mul_zero _
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        cases d₂ with
        | none => change mat x (D x) none * _ = 0; rw [xorLocal_apply_none, hz, mul_zero]
        | some v => change mat x (D x) (some v) * _ = 0; rw [xorLocal_apply_some, hz, mul_zero]
  have hloc_bad : ∀ x (χ : QState (BitVec m × Option (BitVec m))),
      (∀ u v, Bad x v → χ (u, some v) = 0) →
      ∀ u v, Bad x v → decompLocalPairMatT (mat x) χ (u, some v) = 0 := by
    intro x χ hχ u v hB; rw [decompLocalPairMatT_apply]; refine Finset.sum_eq_zero fun d' _ => ?_
    cases d' with
    | none => rw [(hvan x v hB).1, zero_mul]
    | some y' =>
      by_cases hBy : Bad x y'
      · rw [hχ u y' hBy, mul_zero]
      · rw [(hvan x v hB).2 y' hBy, zero_mul]
  have hfo_b : ∀ φ, dbBadFreeCt Bad φ → dbBadFreeCt Bad (fo φ) :=
    hlift_bf _ fun ψ hψ x y ws D ⟨x', v, hDx', hB⟩ => by
      by_cases hx : x = xStar
      · simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte]
        exact hψ xStar _ ws D ⟨x', v, hDx', hB⟩
      · simp only [progCompOMatT, LinearMap.coe_mk, AddHom.coe_mk, hx, ↓reduceIte,
          compOLocalMatT, LinearMap.comp_apply]
        by_cases hxx : x' = x
        · subst hxx; rw [hDx']
          refine hloc_bad x' _ (fun u v' hBv => ?_) y v hB
          change (decompLocalPairMatT (mat x')
            (WithLp.toLp 2 fun q => ψ (x', q.1, ws, Function.update D x' q.2))) (u ^^^ v', some v') = 0
          exact hloc_bad x' _ (fun u' v'' hBv' =>
            hψ x' u' ws (Function.update D x' (some v'')) ⟨x', v'', by simp, hBv'⟩) (u ^^^ v') v' hBv
        · rw [decompLocalPairMatT_apply]
          have hz : ∀ u d₁, decompLocalPairMatT (mat x)
              (WithLp.toLp 2 fun q => ψ (x, q.1, ws, Function.update D x q.2)) (u, d₁) = 0 :=
            fun u d₁ => by
              rw [decompLocalPairMatT_apply]
              exact Finset.sum_eq_zero fun d₂ _ => by
                change mat x d₁ d₂ * ψ (x, u, ws, Function.update D x d₂) = 0
                rw [hψ x u ws (Function.update D x d₂) ⟨x', v, by rwa [Function.update_of_ne hxx], hB⟩]
                exact mul_zero _
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          cases d₂ with
          | none => change mat x (D x) none * _ = 0; rw [xorLocal_apply_none, hz, mul_zero]
          | some w => change mat x (D x) (some w) * _ = 0; rw [xorLocal_apply_some, hz, mul_zero]
  have hhss_eq : ∀ φ, dbBadFreeCt Bad φ → hssD φ = hssR φ := fun φ hφ => by
    ext ⟨a, b', ⟨x, y, ws, D⟩, Dct⟩
    dsimp only [hssD, hssR, ctHssCleanOp]
    rw [involUnitary_apply, involUnitary_apply]
    by_cases hB : ∃ x' v, D x' = some v ∧ Bad x' v
    · simp only [implHssAccess]
      exact (hφ a b' x y _ D Dct hB).trans (hφ a b' x y _ D Dct hB).symm
    · have hfm := firstMatchVec_slotsCtReal_eq_rec_of_badFree cfg smp hPk hQ hcorr D hB Dct
        (implHssAccess.getX (x, y, ws, D))
      exact congrArg (fun u => φ (a, b', (x, y, ((Function.update ws.1.1 XiphosOracleId.H_ss
        ((ws.1.1 XiphosOracleId.H_ss).1, (ws.1.1 XiphosOracleId.H_ss).2 ^^^ u), ws.1.2), ws.2), D), Dct)) hfm
  have hrec_eq : ∀ r' φ, dbEmptyAtCt xStar φ → dbBadFreeCt Bad φ → recD r' φ = recR r' φ :=
    fun r' φ he hb => by
      ext ⟨a, b', ⟨x, y, ⟨s, rc⟩, D⟩, Dct⟩
      dsimp only [recD, recR, liftImplToCt]
      rw [liftAdvOp_apply, liftAdvOp_apply]
      dsimp only [liftRight2, implRecUnitary, LinearMap.coe_mk, AddHom.coe_mk]
      rw [involUnitary_apply, involUnitary_apply]
      by_cases hB : ∃ x' v, D x' = some v ∧ Bad x' v
      · exact (hb a b' x y _ D Dct hB).trans (hb a b' x y _ D Dct hB).symm
      · by_cases hE : (D xStar).isSome
        · exact (he a b' x y _ D Dct hE).trans (he a b' x y _ D Dct hE).symm
        · have hnone : D xStar = none := Option.not_isSome_iff_eq_none.mp hE
          have hdeq := decapRespDiag_eq_rec_of_badFree cfg smp qStar ctStarD hQ hPk
            (smp.programHKdf cfg) ((A.toInteractiveQAlg pv).queryExtract r' s) D hnone hB
          exact congrArg (fun u => φ (a, b', (x, y, (s, Function.update rc r' (swapVal none (some (
            (A.toInteractiveQAlg pv).queryExtract r' s, u)) (rc r'))), D), Dct)) hdeq
  have hblk_inv : ∀ r' n hn φ, dbEmptyAtCt xStar φ → dbBadFreeCt Bad φ →
      dbEmptyAtCt xStar (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssD r' n hn φ) ∧
      dbBadFreeCt Bad (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssD r' n hn φ) ∧
      ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssD r' n hn φ =
        ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssR r' n hn φ := by
    intro r' n; induction n with
    | zero => intro _ φ he hb; exact ⟨hctrl_e r' _ φ he, hctrl_b r' _ φ hb, rfl⟩
    | succ n ih =>
      intro hn φ he hb
      obtain ⟨he1, hb1, heq1⟩ := ih (Nat.le_of_succ_le hn) φ he hb
      set ψ1 := ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssD r' n (Nat.le_of_succ_le hn) φ
      have hs_inv :
          dbEmptyAtCt xStar ((match ((A.toInteractiveQAlg pv).sched r')[n] with
            | .H_ct => ctOp | .H_ss => hssD | j => otherOp j) ψ1) ∧
          dbBadFreeCt Bad ((match ((A.toInteractiveQAlg pv).sched r')[n] with
            | .H_ct => ctOp | .H_ss => hssD | j => otherOp j) ψ1) ∧
          (match ((A.toInteractiveQAlg pv).sched r')[n] with
            | .H_ct => ctOp | .H_ss => hssD | j => otherOp j) ψ1 =
          (match ((A.toInteractiveQAlg pv).sched r')[n] with
            | .H_ct => ctOp | .H_ss => hssR | j => otherOp j) ψ1 := by
        cases ((A.toInteractiveQAlg pv).sched r')[n] with
        | H_ct => exact ⟨hct_e ψ1 he1, hct_b ψ1 hb1, rfl⟩
        | H_ss =>
          exact ⟨fun a b' x y ws D Dct hs => by
              dsimp only [hssD, ctHssCleanOp]; rw [involUnitary_apply]
              exact he1 a b' x y _ D Dct hs,
            fun a b' x y ws D Dct hB => by
              dsimp only [hssD, ctHssCleanOp]; rw [involUnitary_apply]
              exact hb1 a b' x y _ D Dct hB,
            hhss_eq ψ1 hb1⟩
        | H_FO =>
          exact ⟨hrFo_e _ (hfo_e _ (hrFo_e _ he1)), hrFo_b _ (hfo_b _ (hrFo_b _ hb1)), rfl⟩
        | H_div | H_fb | H_pk | H_KDF =>
          exact ⟨hlift_e _ (fun _ h => dbEmptyAt_liftAdvOp xStar _ h) _ he1,
            hlift_bf _ (fun (ψ : QState (ImplBasis T m qD W)) hψ x y ws D hB => by
              change (liftRight2 (liftLeft (multiXorOracle _ _))
                (WithLp.toLp 2 fun t : _ × BitVec m × _ => ψ (t.1, t.2.1, t.2.2, D))) (x, y, ws) = 0
              rw [show (WithLp.toLp 2 fun t : _ × BitVec m × _ => ψ (t.1, t.2.1, t.2.2, D)) = 0 by
                ext ⟨_, _, _⟩; exact hψ _ _ _ _ hB, map_zero]; rfl) _ hb1, rfl⟩
      obtain ⟨he2, hb2, heq2⟩ := hs_inv
      refine ⟨hctrl_e r' _ _ he2, hctrl_b r' _ _ hb2, ?_⟩
      change ctrlOp r' ⟨n + 1, _⟩ ((match ((A.toInteractiveQAlg pv).sched r')[n] with
          | .H_ct => ctOp | .H_ss => hssD | j => otherOp j) ψ1) =
        ctrlOp r' ⟨n + 1, _⟩ ((match ((A.toInteractiveQAlg pv).sched r')[n] with
          | .H_ct => ctOp | .H_ss => hssR | j => otherOp j)
          (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssR r' n
            (Nat.le_of_succ_le hn) φ))
      rw [heq2, show ψ1 = _ from heq1]
  have hst_inv : ∀ r (hr : r ≤ qD),
      dbEmptyAtCt xStar (ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssD recD init r hr) ∧
      dbBadFreeCt Bad (ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssD recD init r hr) ∧
      ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssD recD init r hr =
        ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssR recR init r hr := by
    intro r; induction r with
    | zero => intro _; exact hblk_inv ⟨0, Nat.zero_lt_succ qD⟩ _ _ init hinit_e hinit_b
    | succ r ih =>
      intro hr
      obtain ⟨he1, hb1, heq1⟩ := ih (Nat.le_of_succ_le hr)
      have hre : dbEmptyAtCt xStar (recD ⟨r, hr⟩ _) := fun a b' x y ⟨_, _⟩ D Dct hs => he1 a b' x y _ D Dct hs
      have hrb : dbBadFreeCt Bad (recD ⟨r, hr⟩ _) := fun a b' x y ⟨_, _⟩ D Dct hB => hb1 a b' x y _ D Dct hB
      obtain ⟨he2, hb2, heq2⟩ := hblk_inv ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) _ hre hrb
      refine ⟨he2, hb2, ?_⟩
      dsimp only [ctStateAtAux]; rw [heq2, hrec_eq ⟨r, hr⟩ _ he1 hb1, heq1]
  exact (hst_inv qD (le_refl qD)).2.2

omit [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
/-- All-keys-at-once polynomial-method hybrid on `noDecomp`: scaling every coordinate `x` by
`t ∈ [0, 1 / εDfr]` simultaneously removes both `M` and `q_ss`, giving
`|measProb M stNoDecompDiag - measProb M stNoDecompRec| ≤ 48 * q_FO^2 * εDfr`. -/
private theorem noDecomp_diag_rec_diff_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar)
    {εDfr : ℝ} (hε_nn : 0 ≤ εDfr)
    (hdfr_pt : ∀ (j : Fin M) (msg : T.Msg),
      ((uniform T.FoRand).toOuterMeasure
        {r : T.FoRand | cfg.alg.pkeDecrypt smp.secretVec
          (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j).2 msg) ≠ msg}).toReal ≤ εDfr)
    (hnc : pkHashNoColl cfg smp hPk)
    (init : D2St T m qD W) (hinit_norm : ‖init‖ = 1)
    (hinit_empty : ∀ a b' x y ws D Dct, D ≠ emptyDB (T.Msg × T.PkHash) m →
      init (a, b', (x, y, ws, D), Dct) = 0)
    (hinit_e : dbEmptyAtCt (smp.challengeFoKey cfg hPk) init) :
    let pv := honestView cfg smp b
    let xStar := smp.challengeFoKey cfg hPk
    let qStar := smp.challengeQuery cfg b
    let pubKeys := fun j => (smp.pubKeys cfg j).2
    let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
    let H_rest := implOtherTables cfg smp (fun _ => 0#m) hPk hQ
    let rCt := liftAdvOp (m := m) (implRouteCt (T := T) (m := m) (qD := qD) (W := W) (smp.challengeCt cfg))
    let ctOp := rCt.comp ((compO m).comp rCt)
    let foStd := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompO m xStar smp.rStarBits)
    let hssD := ctHssCleanOp implHssAccess
      (fun z => slotsCtReal cfg smp hPk hQ z.2.2.2 (implHssAccess.getX z))
      (fun z => smp.hSs (implHssAccess.getX z)) (fun z y => by simp [implHssAccess])
      (fun z y => by simp [implHssAccess])
    let hssR := ctHssCleanOp implHssAccess
      (fun z => slotsCtRec cfg pubKeys (smp.challengeCt cfg) hPk hQ (some xStar)
        smp.mStar smp.ssStarBits z.2.2.2 (implHssAccess.getX z))
      (fun z => smp.hSs (implHssAccess.getX z)) (fun z y => by simp [implHssAccess])
      (fun z y => by simp [implHssAccess])
    let respD := decapRespDiag cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg)
    let respR := decapRespRec cfg pubKeys qStar ctStarD hQ hPk (smp.programHKdf cfg)
    let Mproj := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (implCompOutProj A pv)
    |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD respD init qD (le_refl qD)) -
      measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR respR init qD (le_refl qD))| ≤
      48 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr := by
  intro pv xStar qStar pubKeys ctStarD H_rest rCt ctOp foStd hssD hssR respD respR Mproj
  let _ : ∀ x y, Decidable (BadFoEntry cfg smp.secretVec pubKeys hPk x y) :=
    fun _ _ => Classical.propDecidable _
  let Bad := BadFoEntry cfg smp.secretVec pubKeys hPk
  let B (x : T.Msg × T.PkHash) := Finset.univ.filter (Bad x)
  have hbad_le : ∀ x, ((B x).card : ℝ) / (2 ^ m : ℝ) ≤ εDfr := fun x => by
    have hcard_fo : Fintype.card T.FoRand = 2 ^ m := by
      rw [← Fintype.card_congr cfg.codec.toFoRandEquiv, card_bitVec]
    by_cases hex : ∃ j : Fin M, cfg.codec.toPkHashEquiv (hPk (pubKeys j)) = x.2
    · rcases hex with ⟨j₀, hj₀⟩
      have hsub : (B x).card ≤
          (Finset.univ.filter fun r : T.FoRand =>
            cfg.alg.pkeDecrypt smp.secretVec (cfg.alg.pkeEncrypt r (pubKeys j₀) x.1) ≠ x.1).card := by
        refine Finset.card_le_card_of_injOn cfg.codec.toFoRandEquiv (fun rB hr => ?_)
          (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.injective h)
        rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj, hfail⟩
        have hjeq : j = j₀ := hnc (hj.trans hj₀.symm)
        subst hjeq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩
      have hfail_pmf : ((Finset.univ.filter fun r : T.FoRand =>
            cfg.alg.pkeDecrypt smp.secretVec (cfg.alg.pkeEncrypt r (pubKeys j₀) x.1) ≠ x.1).card : ℝ) /
            (Fintype.card T.FoRand : ℝ) =
          ((uniform T.FoRand).toOuterMeasure
            {r : T.FoRand | cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (pubKeys j₀) x.1) ≠ x.1}).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
            ((Set.indicator_le_self _ _ _).trans (PMF.coe_le_one _ _))]
        have hsum_ind : ∑ r : T.FoRand,
            (Set.indicator {r : T.FoRand | cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (pubKeys j₀) x.1) ≠ x.1} (uniform T.FoRand) r).toReal =
          ∑ r ∈ Finset.univ.filter (fun r : T.FoRand =>
              cfg.alg.pkeDecrypt smp.secretVec (cfg.alg.pkeEncrypt r (pubKeys j₀) x.1) ≠ x.1),
            ((Fintype.card T.FoRand : ℝ)⁻¹) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hm : cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (pubKeys j₀) x.1) ≠ x.1 <;>
            simp [Set.indicator, hm, uniform_apply]
        rw [hsum_ind, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [show (2 ^ m : ℝ) = (Fintype.card T.FoRand : ℝ) by rw [hcard_fo]; norm_cast]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (Nat.cast_nonneg _)).trans
        (hfail_pmf.symm ▸ hdfr_pt j₀ x.1)
    · push Not at hex
      have he : B x = ∅ := by
        ext rB; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨i, hi, _⟩; exact hex i hi
      rw [he, Finset.card_empty, Nat.cast_zero, zero_div]; exact hε_nn
  have hinit_b : dbBadFreeCt Bad init := fun a b' x y ws D Dct ⟨_, _, hDx, _⟩ =>
    hinit_empty a b' x y ws D Dct (fun e => by subst e; simp [emptyDB] at hDx)
  have hct_e : ∀ φ, dbEmptyAtCt xStar φ → dbEmptyAtCt xStar (ctOp φ) := fun φ hφ => by
    have hr_e : ∀ χ, dbEmptyAtCt xStar χ → dbEmptyAtCt xStar (rCt χ) := fun χ hχ a b' x y ws D Dct hs =>
      hχ _ _ x y _ D Dct hs
    have hc_e : ∀ (χ : D2St T m qD W), dbEmptyAtCt xStar χ → dbEmptyAtCt xStar (compO m χ) :=
      fun χ hχ a b' x y ws D Dct hs => by
      change compOLocal m (WithLp.toLp 2 fun p => χ (a, p.1, (x, y, ws, D), Function.update Dct a p.2))
        (b', Dct a) = 0
      rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
          χ (a, p.1, (x, y, ws, D), Function.update Dct a p.2)) = 0 by
        ext ⟨_, _⟩; exact hχ _ _ x y _ D _ hs, map_zero]; rfl
    exact hr_e _ (hc_e _ (hr_e φ hφ))
  have hct_b : ∀ φ, dbBadFreeCt Bad φ → dbBadFreeCt Bad (ctOp φ) := fun φ hφ => by
    have hr_b : ∀ χ, dbBadFreeCt Bad χ → dbBadFreeCt Bad (rCt χ) := fun χ hχ a b' x y ws D Dct hB =>
      hχ _ _ x y _ D Dct hB
    have hc_b : ∀ (χ : D2St T m qD W), dbBadFreeCt Bad χ → dbBadFreeCt Bad (compO m χ) :=
      fun χ hχ a b' x y ws D Dct hB => by
      change compOLocal m (WithLp.toLp 2 fun p => χ (a, p.1, (x, y, ws, D), Function.update Dct a p.2))
        (b', Dct a) = 0
      rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
          χ (a, p.1, (x, y, ws, D), Function.update Dct a p.2)) = 0 by
        ext ⟨_, _⟩; exact hχ _ _ x y _ D _ hB, map_zero]; rfl
    exact hr_b _ (hc_b _ (hr_b φ hφ))
  have hM_proj : IsProj Mproj := by
    have hp := implCompOutProj_isProj A pv
    refine ⟨LinearMap.ext fun φ => ?_, fun φ ψ => ?_⟩
    · ext ⟨a, b', z, Dct⟩
      dsimp only [Mproj, liftImplToCt, LinearMap.comp_apply]
      rw [liftAdvOp_apply, liftAdvOp_apply]
      dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
      change implCompOutProj A pv (implCompOutProj A pv (WithLp.toLp 2 fun z'' => φ (a, b', z'', Dct))) z =
        implCompOutProj A pv (WithLp.toLp 2 fun z'' => φ (a, b', z'', Dct)) z
      exact congrArg (fun u : QState (ImplBasis T m qD W) => u z)
        (hp.idem (WithLp.toLp 2 fun z'' => φ (a, b', z'', Dct)))
    · simp only [QState.inner_eq_sum]
      have hre : ∀ (f : D2Basis T m qD W → ℂ),
          ∑ p, f p = ∑ a, ∑ b', ∑ Dct, ∑ z, f (a, b', z, Dct) := fun f => by
        let e : D2Basis T m qD W ≃ T.Ct × BitVec m × DB T.Ct m × ImplBasis T m qD W :=
          { toFun := fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1)
            invFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        have hsum_e := Fintype.sum_equiv e f
          (fun q => f (q.1, q.2.1, q.2.2.2, q.2.2.1)) (fun ⟨_, _, _, _⟩ => rfl)
        rw [hsum_e]
        simp only [Fintype.sum_prod_type]
      rw [hre, hre]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun Dct _ => ?_
      have hsa := hp.selfAdjoint (WithLp.toLp 2 fun z => φ (a, b', z, Dct))
        (WithLp.toLp 2 fun z => ψ (a, b', z, Dct))
      simp only [QState.inner_eq_sum] at hsa
      convert hsa using 2 with z _ <;>
        (dsimp only [Mproj, liftImplToCt]; rw [liftAdvOp_apply]; rfl)
  have hrCt_u : IsUnitary rCt := liftAdvOp_isUnitary (implRouteCt_isUnitary (smp.challengeCt cfg))
  have hct_u : IsUnitary ctOp := hrCt_u.comp ((compO_isUnitary m).comp hrCt_u)
  have hfoStd_u : IsUnitary foStd := liftImplToCt_isUnitary (progCompO_isUnitary m xStar smp.rStarBits)
  have hhssD_u : IsUnitary hssD := ctHssCleanOp_isUnitary implHssAccess _ _ _ _
  have hhssR_u : IsUnitary hssR := ctHssCleanOp_isUnitary implHssAccess _ _ _ _
  -- Special cases: `εDfr = 0` and `1 ≤ εDfr`.
  by_cases hε0 : εDfr = 0
  · subst hε0
    have hno_bad : ∀ x v, ¬ Bad x v := fun x v hB => by
      have hpos : (0 : ℝ) < ((B x).card : ℝ) / (2 ^ m : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩))
          (by positivity)
      linarith [hbad_le x]
    have heq := ctMixedStateAt_diag_eq_rec_of_vanish cfg A b smp hPk hQ hcorr
      (mat := fun _ => stdDecompMat m) (fun x v hB => absurd hB (hno_bad x v))
      ctOp hct_e hct_b init hinit_e hinit_b
    have hfo_eq : liftImplToCt (T := T) (m := m) (qD := qD) (W := W)
        (progCompOMatT (fun _ => stdDecompMat m) xStar smp.rStarBits) = foStd := by
      change liftImplToCt (progCompOMatT (fun _ => stdDecompMat m) xStar smp.rStarBits) =
        liftImplToCt (progCompO m xStar smp.rStarBits)
      rw [progCompOMatT_eq_std]
    dsimp only at heq; rw [hfo_eq] at heq; rw [heq, sub_self, abs_zero, mul_zero]
  by_cases hε1 : 1 ≤ εDfr
  · by_cases hq0 : A.qRO .H_FO = 0
    · -- With `q_FO = 0`, `D_FO` remains empty (hence `Bad`-free) regardless of `mat`.
      have hvan_empty := ctMixedStateAt_diag_eq_rec_of_vanish cfg A b smp hPk hQ hcorr
        (mat := fun _ _ _ => 0) (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩)
        ctOp hct_e hct_b init hinit_e hinit_b
      have hno_fo : ∀ (fo₁ fo₂ : D2Op T m qD W) (hss : D2Op T m qD W) (resp : _),
          ctMixedStateAt cfg A pv xStar H_rest ctOp fo₁ hss resp init qD (le_refl qD) =
          ctMixedStateAt cfg A pv xStar H_rest ctOp fo₂ hss resp init qD (le_refl qD) := by
        intro fo₁ fo₂ hss resp
        let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
            D2Op T m qD W := fun r' k =>
          liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
        let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
          (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
          .H_FO rfl xStar))
        let otherOp (fo : D2Op T m qD W) : XiphosOracleId → D2Op T m qD W := fun j =>
          if j = .H_FO then rFo.comp (fo.comp rFo)
          else if hj : j = .H_FO then fo
          else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
        let recOp : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv resp r')
        have hblk : ∀ r' n hn ψ, prefixCount ((A.toInteractiveQAlg pv).sched r') .H_FO n = 0 →
            ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₁) ctOp hss r' n hn ψ =
            ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₂) ctOp hss r' n hn ψ := by
          intro r' n; induction n with
          | zero => intro _ _ _; rfl
          | succ n ih =>
            intro hn ψ h0
            rw [prefixCount_succ _ _ hn] at h0
            have hne : ((A.toInteractiveQAlg pv).sched r')[n] ≠ .H_FO := fun he => by
              simp [he] at h0
            have hprev : prefixCount ((A.toInteractiveQAlg pv).sched r') .H_FO n = 0 := by omega
            simp only [ctBlockOpAux, LinearMap.comp_apply, ih (Nat.le_of_succ_le hn) ψ hprev]
            congr 1; cases hoid : ((A.toInteractiveQAlg pv).sched r')[n] with
            | H_FO => exact absurd hoid hne
            | H_ct | H_ss => rfl
            | H_div | H_fb | H_pk | H_KDF => simp [otherOp]
        have hst : ∀ r (hr : r ≤ qD), roundCount (A.toInteractiveQAlg pv).sched .H_FO (r + 1) = 0 →
            ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₁) ctOp hss recOp init r hr =
            ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp (otherOp fo₂) ctOp hss recOp init r hr := by
          intro r; induction r with
          | zero =>
            intro _ h0
            have hrc : ((A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩).count .H_FO = 0 := by
              rwa [roundCount_succ _ _ (Nat.zero_le qD), roundCount_zero, zero_add] at h0
            exact hblk _ _ _ init (by rwa [prefixCount_length])
          | succ r ih =>
            intro hr h0
            rw [roundCount_succ _ _ hr] at h0
            dsimp only [ctStateAtAux]
            rw [ih (Nat.le_of_succ_le hr) (by omega)]
            exact hblk _ _ _ _ (by rw [prefixCount_length]; omega)
        exact hst qD (le_refl qD) (by rw [roundCount_last, totalQueryCount_toInteractiveQAlg, hq0])
      rw [hno_fo foStd _ hssD respD, hno_fo foStd _ hssR respR, hvan_empty, sub_self, abs_zero]
      positivity
    · have hq1 : (1 : ℝ) ≤ (A.qRO .H_FO : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
      have hnd := (ctMixedStateAt_norm cfg A pv xStar H_rest ctOp foStd hssD respD hct_u hfoStd_u hhssD_u init qD (le_refl qD)).trans hinit_norm
      have hnr := (ctMixedStateAt_norm cfg A pv xStar H_rest ctOp foStd hssR respR hct_u hfoStd_u hhssR_u init qD (le_refl qD)).trans hinit_norm
      have h1 := measProb_nonneg Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD respD init qD (le_refl qD))
      have h2 := measProb_le_one hM_proj hnd.le
      have h3 := measProb_nonneg Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR respR init qD (le_refl qD))
      have h4 := measProb_le_one hM_proj hnr.le
      have habs : |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD respD init qD (le_refl qD)) -
          measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR respR init qD (le_refl qD))| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h48 : (1 : ℝ) ≤ 48 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr := by nlinarith [hq1, hε1]
      exact habs.trans h48
  -- Main regime: `0 < εDfr < 1`. Scale all coordinates simultaneously by `t ∈ [0, 1 / εDfr]`.
  have hε_pos : 0 < εDfr := lt_of_le_of_ne hε_nn (Ne.symm hε0)
  have hε_lt1 : εDfr < 1 := lt_of_not_ge hε1
  let matA (t : ℝ) (x : T.Msg × T.PkHash) := decompMatParamT (B x) (t * ((B x).card : ℝ) / (2 ^ m : ℝ))
  let matP (t : ℝ) (x : T.Msg × T.PkHash) := decompMatPrimedT (B x) (t * ((B x).card : ℝ) / (2 ^ m : ℝ))
  let matC (t : ℝ) (x : T.Msg × T.PkHash) := decompMatCoprimedT (B x) (t * ((B x).card : ℝ) / (2 ^ m : ℝ))
  let sc (t : ℝ) (x : T.Msg × T.PkHash) (d : Option (BitVec m)) : ℝ :=
    scaleFactorCoordT (B x) (t * ((B x).card : ℝ) / (2 ^ m : ℝ)) d
  have hstep_side : ∀ (hss : D2Op T m qD W) (hhss_u : IsUnitary hss)
      (hhss_comm : ∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) φ,
        hss (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (hss φ))
      (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note),
      |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp
          (liftImplToCt (progCompOMatT (matA 1) xStar smp.rStarBits)) hss resp init qD (le_refl qD)) -
        measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp
          (liftImplToCt (progCompOMatT (matA 0) xStar smp.rStarBits)) hss resp init qD (le_refl qD))| ≤
      24 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr := by
    intro hss hhss_u hhss_comm resp
    let ψA (t : ℝ) := ctMixedStateAt cfg A pv xStar H_rest ctOp
      (liftImplToCt (progCompOMatT (matA t) xStar smp.rStarBits)) hss resp init qD (le_refl qD)
    let ψP (t : ℝ) := ctMixedStateAt cfg A pv xStar H_rest ctOp
      (liftImplToCt (progCompOMatT (matP t) xStar smp.rStarBits)) hss resp init qD (le_refl qD)
    let ψC (t : ℝ) := ctMixedStateAt cfg A pv xStar H_rest ctOp
      (liftImplToCt (progCompOMatT (matC t) xStar smp.rStarBits)) hss resp init qD (le_refl qD)
    have hq_Icc : ∀ t, 0 ≤ t → t ≤ 1 / εDfr → ∀ x,
        0 ≤ t * ((B x).card : ℝ) / (2 ^ m : ℝ) ∧ t * ((B x).card : ℝ) / (2 ^ m : ℝ) ≤ 1 :=
      fun t ht0 ht1 x => ⟨by positivity, by
        rw [mul_div_assoc]
        calc t * (((B x).card : ℝ) / (2 ^ m : ℝ))
            ≤ (1 / εDfr) * εDfr := mul_le_mul ht1 (hbad_le x) (by positivity) (by positivity)
          _ = 1 := by field_simp [hε_pos.ne']⟩
    have hq_Ioo : ∀ t, 0 < t → t < 1 / εDfr → ∀ x, (B x).Nonempty →
        0 < t * ((B x).card : ℝ) / (2 ^ m : ℝ) ∧ t * ((B x).card : ℝ) / (2 ^ m : ℝ) < 1 :=
      fun t ht0 ht1 x hBne => ⟨div_pos (mul_pos ht0 (Nat.cast_pos.mpr hBne.card_pos)) (by positivity), by
        rw [mul_div_assoc]
        calc t * (((B x).card : ℝ) / (2 ^ m : ℝ))
            ≤ t * εDfr := mul_le_mul_of_nonneg_left (hbad_le x) ht0.le
          _ < (1 / εDfr) * εDfr := mul_lt_mul_of_pos_right ht1 hε_pos
          _ = 1 := by field_simp [hε_pos.ne']⟩
    have hct_sc : ∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) φ,
        ctOp (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (ctOp φ) := fun sc' φ => by
      have hr : ∀ χ, rCt (dbScaleOpCt sc' χ) = dbScaleOpCt sc' (rCt χ) := fun χ => by
        ext ⟨a, b', ⟨x, y, ws, D⟩, Dct⟩
        simp only [rCt, liftAdvOp_apply, implRouteCt, involUnitary_apply, dbScaleOpCt_apply]
      have hc : ∀ (χ : D2St T m qD W), compO m (dbScaleOpCt sc' χ) = dbScaleOpCt sc' (compO m χ) := fun χ => by
        ext ⟨a, b', ⟨x, y, ws, D⟩, Dct⟩
        let v : QState (BitVec m × Option (BitVec m)) :=
          WithLp.toLp 2 fun p => χ (a, p.1, (x, y, ws, D), Function.update Dct a p.2)
        change compOLocal m ((dbScaleT sc' D : ℂ) • v) (b', Dct a) =
          (dbScaleT sc' D : ℂ) * compOLocal m v (b', Dct a)
        exact congrArg (fun u : QState (BitVec m × Option (BitVec m)) => u (b', Dct a))
          ((compOLocal m).map_smul (dbScaleT sc' D : ℂ) v)
      dsimp only [ctOp, LinearMap.comp_apply]; rw [hr, hc, hr]
    have hP_deg := ctMixedStateAt_hasPolyDeg cfg A pv xStar smp.rStarBits H_rest ctOp hss resp
      (fun x d₁ d₂ => by
        have heq : (fun t => matP t x d₁ d₂) =
            fun t => decompMatPrimedT (B x) ((((B x).card : ℝ) / (2 ^ m : ℝ)) * t + 0) d₁ d₂ :=
          funext fun t => by dsimp only [matP]; ring_nf
        rw [heq]; exact decompMatPrimedT_hasPolyDeg_linear (B x) _ 0 d₁ d₂) init
    have hC_deg := ctMixedStateAt_hasPolyDeg cfg A pv xStar smp.rStarBits H_rest ctOp hss resp
      (fun x d₁ d₂ => by
        have heq : (fun t => matC t x d₁ d₂) =
            fun t => decompMatCoprimedT (B x) ((((B x).card : ℝ) / (2 ^ m : ℝ)) * t + 0) d₁ d₂ :=
          funext fun t => by dsimp only [matC]; ring_nf
        rw [heq]; exact decompMatCoprimedT_hasPolyDeg_linear (B x) _ 0 d₁ d₂) init
    have hf_deg : HasPolyDegT (4 * A.qRO .H_FO)
        (fun t => ∑ s : D2Basis T m qD W, star (ψC t s) * Mproj (ψP t) s) :=
      (HasPolyDegT.sum Finset.univ fun s _ =>
        (hC_deg s).conj.mul (HasPolyDegT.linearMap Mproj hP_deg s)).mono (by omega)
    obtain ⟨p, hp_deg, hp_ev⟩ := hf_deg.realPart_exists_poly
    have h_eq_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / εDfr), p.eval t = measProb Mproj (ψA t) := by
      rintro t ⟨ht0, ht1⟩
      have hpos : ∀ x d, 0 < sc t x d := fun x d => by
        by_cases hBne : (B x).Nonempty
        · exact scaleFactorCoordT_pos (B x) (hq_Ioo t ht0 ht1 x hBne).1 (hq_Ioo t ht0 ht1 x hBne).2 d
        · unfold sc scaleFactorCoordT; simp [hBne]
      have hne : ∀ x d, sc t x d ≠ 0 := fun x d => (hpos x d).ne'
      have hnone : ∀ x, sc t x none = 1 := fun x => by
        unfold sc scaleFactorCoordT; split_ifs <;> rfl
      have hsimP : ∀ x d₁ d₂, (sc t x d₁ : ℂ)⁻¹ * matA t x d₁ d₂ * (sc t x d₂ : ℂ) = matP t x d₁ d₂ := by
        intro x d₁ d₂
        by_cases hBne : (B x).Nonempty
        · exact decompMatPrimedT_sim (B x) (hq_Ioo t ht0 ht1 x hBne).1 (hq_Ioo t ht0 ht1 x hBne).2 d₁ d₂
        · unfold sc matA matP scaleFactorCoordT decompMatParamT decompMatPrimedT; simp [hBne]
      have hsimC : ∀ x d₁ d₂,
          (((sc t x d₁)⁻¹ : ℝ) : ℂ)⁻¹ * matA t x d₁ d₂ * (((sc t x d₂)⁻¹ : ℝ) : ℂ) = matC t x d₁ d₂ := by
        intro x d₁ d₂
        by_cases hBne : (B x).Nonempty
        · simpa [Complex.ofReal_inv, inv_inv] using
            decompMatCoprimedT_sim (B x) (hq_Ioo t ht0 ht1 x hBne).1 (hq_Ioo t ht0 ht1 x hBne).2 d₁ d₂
        · unfold sc matA matC scaleFactorCoordT decompMatParamT decompMatCoprimedT decompMatPrimedT
          simp [hBne, stdDecompMat_symm]
      have hψP_eq : ψP t = dbScaleOpCt (fun x d => (sc t x d)⁻¹) (ψA t) :=
        (ctMixedStateAt_dbScale_conj cfg A pv xStar smp.rStarBits H_rest ctOp hss hct_sc hhss_comm
          resp hne hnone hsimP init hinit_empty qD (le_refl qD)).symm
      have hψC_eq : ψC t = dbScaleOpCt (sc t) (ψA t) := by
        have h := ctMixedStateAt_dbScale_conj cfg A pv xStar smp.rStarBits H_rest ctOp hss hct_sc hhss_comm
          resp (sc := fun x d => (sc t x d)⁻¹) (fun x d => inv_ne_zero (hne x d))
          (fun x => by simp [hnone x]) hsimC init hinit_empty qD (le_refl qD)
        simpa only [inv_inv] using h.symm
      have hM_sc : ∀ (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) φ,
          Mproj (dbScaleOpCt sc' φ) = dbScaleOpCt sc' (Mproj φ) := fun sc' φ => by
        ext ⟨a, b', ⟨x, y, ws, D⟩, Dct⟩
        dsimp only [Mproj, liftImplToCt, implCompOutProj, dbScaleOpCt, LinearMap.coe_mk, AddHom.coe_mk]
        rw [liftAdvOp_apply, liftAdvOp_apply]
        dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
        change (liftRight2 (mixedPurifiedOutProj (A.toInteractiveQAlg pv))
          ((dbScaleT sc' D : ℂ) • WithLp.toLp 2 fun t => φ (a, b', (t.1, t.2.1, t.2.2, D), Dct)))
          (x, y, ws) = _
        rw [map_smul]; rfl
      rw [hp_ev t, Complex.re_sum, measProb, norm_sq_eq_re_inner (𝕜 := ℂ),
        hM_proj.selfAdjoint, hM_proj.idem, QState.inner_eq_sum,
        RCLike.re_to_complex, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hψP_eq, hM_sc, hψC_eq, dbScaleOpCt_apply, dbScaleOpCt_apply]
      have hprod : dbScaleT (fun x d => (sc t x d)⁻¹) s.2.2.1.2.2.2 =
          (dbScaleT (sc t) s.2.2.1.2.2.2)⁻¹ := by
        unfold dbScaleT; exact Finset.prod_inv_distrib _
      have hdne : (dbScaleT (sc t) s.2.2.1.2.2.2 : ℂ) ≠ 0 := by
        exact_mod_cast dbScaleT_ne_zero hne s.2.2.1.2.2.2
      rw [hprod, Complex.ofReal_inv, star_mul', RCLike.star_def, Complex.conj_ofReal]
      exact congrArg Complex.re (by field_simp [hdne])
    have hcontA : ∀ s, Continuous fun t => ψA t s :=
      ctMixedStateAt_continuous cfg A pv xStar smp.rStarBits H_rest ctOp hss resp
        (fun x d₁ d₂ => decompMatParamT_continuous (B x)
          ((continuous_id.mul continuous_const).div_const _) d₁ d₂) init
    have hcont_meas : Continuous fun t => measProb Mproj (ψA t) := by
      have heq : (fun t => measProb Mproj (ψA t)) =
          fun t => ∑ s : D2Basis T m qD W, (star (ψA t s) * Mproj (ψA t) s).re :=
        funext fun t => by
          rw [measProb, norm_sq_eq_re_inner (𝕜 := ℂ), hM_proj.selfAdjoint, hM_proj.idem,
            QState.inner_eq_sum]; exact Complex.re_sum _ _
      rw [heq]
      exact continuous_finsetSum _ fun s _ =>
        Complex.continuous_re.comp ((continuous_star.comp (hcontA s)).mul
          (continuous_linearMap_apply_t Mproj hcontA s))
    have hcont_p : Continuous fun t => p.eval t := by
      rw [show (fun t => p.eval t) = fun t => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i
        from funext fun t => Polynomial.eval_eq_sum_range t]
      exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)
    have h_eq_Icc : ∀ t ∈ Set.Icc (0 : ℝ) (1 / εDfr), p.eval t = measProb Mproj (ψA t) :=
      Set.EqOn.of_subset_closure h_eq_Ioo hcont_p.continuousOn hcont_meas.continuousOn
        Set.Ioo_subset_Icc_self (by rw [closure_Ioo (by positivity : (0 : ℝ) ≠ 1 / εDfr)])
    have hbound : ∀ t, 0 ≤ t → t ≤ 1 / εDfr → 0 ≤ p.eval t ∧ p.eval t ≤ 1 := fun t ht0 ht1 => by
      rw [h_eq_Icc t ⟨ht0, ht1⟩]
      have hq := hq_Icc t ht0 ht1
      have hfo_u : IsUnitary (liftImplToCt (T := T) (m := m) (qD := qD) (W := W)
          (progCompOMatT (matA t) xStar smp.rStarBits)) :=
        liftImplToCt_isUnitary (progCompOMatT_isUnitary
          (fun x => decompMatParamT_symm (B x) _) (fun x => star_decompMatParamT (B x) _)
          (fun x => decompMatParamT_mul_self (B x) (hq x).1 (hq x).2) _ _)
      have hnorm := (ctMixedStateAt_norm cfg A pv xStar H_rest ctOp _ hss resp hct_u hfo_u hhss_u
        init qD (le_refl qD)).trans hinit_norm
      exact ⟨measProb_nonneg _ _, measProb_le_one hM_proj hnorm.le⟩
    have hstep := poly_step_bound_of_bounded hp_deg hε_pos hε_lt1.le hbound
    rw [h_eq_Icc 0 ⟨le_rfl, by positivity⟩,
      h_eq_Icc 1 ⟨zero_le_one, (one_le_div hε_pos).mpr hε_lt1.le⟩] at hstep
    have hcast : ((4 * A.qRO .H_FO : ℕ) : ℝ) = 4 * (A.qRO .H_FO : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    exact hstep.trans (le_of_eq (by rw [hcast]; ring))
  have hhss_comm_gen : ∀ (slots : ImplBasis T m qD W → List (T.Ct × Finset (BitVec m) × BitVec m))
      (hi : ∀ z y, slots (implHssAccess.setY z y) = slots z)
      (sc' : (T.Msg × T.PkHash) → Option (BitVec m) → ℝ) φ,
      ctHssCleanOp implHssAccess slots (fun z => smp.hSs (implHssAccess.getX z)) hi (fun z y => by simp [implHssAccess])
        (dbScaleOpCt sc' φ) =
      dbScaleOpCt sc' (ctHssCleanOp implHssAccess slots (fun z => smp.hSs (implHssAccess.getX z))
        hi (fun z y => by simp [implHssAccess]) φ) := fun _ _ _ _ => by
    ext ⟨a, b', z, Dct⟩
    dsimp only [ctHssCleanOp, dbScaleOpCt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [involUnitary_apply, involUnitary_apply]; rfl
  have hmat1_eq : liftImplToCt (T := T) (m := m) (qD := qD) (W := W)
      (progCompOMatT (matA 1) xStar smp.rStarBits) = foStd := by
    have hm : matA 1 = fun _ => stdDecompMat m := funext fun x => by
      dsimp only [matA]; rw [one_mul]; exact decompMatParamT_eq_std_of_eq_div (B x)
    rw [hm]; exact progCompOMatT_eq_std xStar smp.rStarBits ▸ rfl
  have hmid : ctMixedStateAt cfg A pv xStar H_rest ctOp
        (liftImplToCt (progCompOMatT (matA 0) xStar smp.rStarBits)) hssD respD init qD (le_refl qD) =
      ctMixedStateAt cfg A pv xStar H_rest ctOp
        (liftImplToCt (progCompOMatT (matA 0) xStar smp.rStarBits)) hssR respR init qD (le_refl qD) :=
    ctMixedStateAt_diag_eq_rec_of_vanish cfg A b smp hPk hQ hcorr (fun x v hB => by
      dsimp only [matA]; rw [zero_mul, zero_div]
      have hG_ne : (Finset.univ \ B x).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have hc : (B x).card = Fintype.card (BitVec m) := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B x))
          rw [he, Finset.card_empty, zero_add] at this; exact this
        rw [card_bitVec] at hc
        have h := (hbad_le x).trans_lt hε_lt1
        rw [hc] at h; simp [show (2 ^ m : ℝ) ≠ 0 by positivity] at h
      have hv := decompMatParamT_zero_vanish_bad (B x) hG_ne
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
      exact ⟨hv.1, fun y' hy' => hv.2 y' fun hm => hy' (Finset.mem_filter.mp hm).2⟩)
      ctOp hct_e hct_b init hinit_e hinit_b
  have hD := hstep_side hssD hhssD_u (hhss_comm_gen _ _) respD
  have hR := hstep_side hssR hhssR_u (hhss_comm_gen _ _) respR
  rw [hmat1_eq] at hD hR
  calc |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD respD init qD (le_refl qD)) -
          measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR respR init qD (le_refl qD))|
      ≤ |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD respD init qD (le_refl qD)) -
            measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp
              (liftImplToCt (progCompOMatT (matA 0) xStar smp.rStarBits)) hssD respD init qD (le_refl qD))| +
        |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp
              (liftImplToCt (progCompOMatT (matA 0) xStar smp.rStarBits)) hssR respR init qD (le_refl qD)) -
            measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR respR init qD (le_refl qD))| := by
        rw [← hmid]; exact abs_sub_le _ _ _
    _ ≤ 24 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr + 24 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr := by
        rw [abs_sub_comm (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp
          (liftImplToCt (progCompOMatT (matA 0) xStar smp.rStarBits)) hssR respR init qD (le_refl qD)))]
        exact add_le_add hD hR
    _ = 48 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr := by ring

omit [Fintype T.CtHash] [DecidableEq T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Seed] [Fintype T.FoRand] in
/-- **Intertwining `ctMixedStateAt` on `hssCompCt` with the uniform `hCt`-average of
`mixedStateAtAux2`.** Used for both `implCompDiagState` and `implCompRecState`. -/
private theorem ctMixedStateAt_measProb_eq_avg (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (slots : ImplBasis T m qD W → List (T.Ct × Finset (BitVec m) × BitVec m))
    (hslots_indep : ∀ z y, slots (implHssAccess.setY z y) = slots z)
    (hnodup : ∀ z, ((slots z).map Prod.fst).Nodup)
    (ssFnOf : (T.Ct → BitVec m) → DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (hss_eq : ∀ hCt z, firstMatchVec (slots z) (smp.hSs (implHssAccess.getX z)) (fun c => some (hCt c)) =
      ssFnOf hCt z.2.2.2 (implHssAccess.getX z))
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note) :
    let xStar := smp.challengeFoKey cfg hPk
    let pubKeys := fun j => (smp.pubKeys cfg j).2
    let ct0 := smp.challengeCt cfg
    let H_rest := implOtherTables cfg smp (fun _ => 0#m) hPk hQ
    let rCt := liftAdvOp (m := m) (implRouteCt (T := T) (m := m) (qD := qD) (W := W) ct0)
    let ctOp := rCt.comp ((compO m).comp rCt)
    let foStd := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompO m xStar smp.rStarBits)
    let dpCt := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (decompPubOp cfg pubKeys hPk (some xStar))
    let hssCompCt := dpCt.comp ((ctHssCompOp implHssAccess slots
      (fun z => smp.hSs (implHssAccess.getX z)) hslots_indep (fun z y => by simp [implHssAccess])).comp dpCt)
    let init0 : QState (T.Ct × BitVec m × ImplBasis T m qD W) :=
      WithLp.toLp 2 fun ⟨a, b', z⟩ =>
        if a = ct0 ∧ b' = 0#m then mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar z else 0
    let init := tensorDB init0 (QState.basis (emptyDB T.Ct m))
    let Mproj := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (implCompOutProj A pv)
    measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssCompCt resp init qD (le_refl qD)) =
      (∑ hCt : T.Ct → BitVec m,
        measProb (implCompOutProj A pv)
          (mixedStateAtAux2 A pv xStar (implOtherTables cfg smp hCt hPk hQ)
            (progCompO m xStar smp.rStarBits)
            (implCompHssStepOpt cfg pubKeys hPk (some xStar) (ssFnOf hCt))
            (implRecUnitary A pv resp)
            (mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar) qD (le_refl qD))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ) := by
  intro xStar pubKeys ct0 H_rest rCt ctOp foStd dpCt hssCompCt init0 init Mproj
  let hssCleanCt := dpCt.comp ((ctHssCleanOp implHssAccess slots
    (fun z => smp.hSs (implHssAccess.getX z)) hslots_indep (fun _ _ => rfl)).comp dpCt)
  let ctStd := rCt.comp ((stdO m).comp rCt)
  let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
      D2Op T m qD W := fun r' k =>
    liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
    .H_FO rfl xStar))
  let otherOp : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp (foStd.comp rFo)
    else if hj : j = .H_FO then foStd
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  let recOp : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv resp r')
  -- `decompAllLift m` intertwines `hssCompCt` with `hssCleanCt`, and `ctOp` with `ctStd`.
  have hstd_eq : ∀ r (hr : r ≤ qD),
      decompAllLift m (ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssCompCt
        recOp init r hr) =
      ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctStd hssCleanCt
        recOp (decompAllLift m init) r hr := by
    have hblk : ∀ r' n hn ψ,
        decompAllLift m (ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hssCompCt r' n hn ψ) =
        ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctStd hssCleanCt r' n hn (decompAllLift m ψ) := by
      intro r' n; induction n with
      | zero => intro _ ψ; exact liftImplToCt_comm_decompAllLift _ ψ
      | succ n ih =>
        intro hn ψ
        have hs : ∀ φ, decompAllLift m ((match ((A.toInteractiveQAlg pv).sched r')[n] with
            | .H_ct => ctOp | .H_ss => hssCompCt | j => otherOp j) φ) =
          (match ((A.toInteractiveQAlg pv).sched r')[n] with
            | .H_ct => ctStd | .H_ss => hssCleanCt | j => otherOp j) (decompAllLift m φ) := fun φ => by
          cases ((A.toInteractiveQAlg pv).sched r')[n] with
          | H_ct =>
            dsimp only [ctOp, ctStd, rCt, LinearMap.comp_apply]
            rw [liftAdvOp_comm_decompAllLift, decompAllLift_compO, liftAdvOp_comm_decompAllLift]
          | H_ss =>
            dsimp only [hssCompCt, hssCleanCt, dpCt, LinearMap.comp_apply]
            rw [liftImplToCt_comm_decompAllLift,
              decompAllLift_ctHssCompOp implHssAccess slots (fun z => smp.hSs (implHssAccess.getX z))
                hslots_indep (fun z y => by simp [implHssAccess]) hnodup,
              liftImplToCt_comm_decompAllLift]
          | H_FO =>
            simp only [otherOp, ↓reduceIte, LinearMap.comp_apply]
            rw [liftImplToCt_comm_decompAllLift, liftImplToCt_comm_decompAllLift,
              liftImplToCt_comm_decompAllLift]
          | H_div | H_fb | H_pk | H_KDF =>
            dsimp only [otherOp]; simp only [reduceCtorEq, ↓reduceIte, ↓reduceDIte]
            exact liftImplToCt_comm_decompAllLift _ φ
        simp only [ctBlockOpAux, LinearMap.comp_apply]
        rw [liftImplToCt_comm_decompAllLift]
        exact congrArg _ ((hs _).trans (congrArg _ (ih (Nat.le_of_succ_le hn) ψ)))
    intro r; induction r with
    | zero => intro _; exact hblk _ _ _ init
    | succ r ih =>
      intro hr; dsimp only [ctStateAtAux]
      rw [hblk, liftImplToCt_comm_decompAllLift, ih (Nat.le_of_succ_le hr)]
  -- On each total fiber `D = fun c => some (hCt c)`, `stStd` equals `(1 / √|H|) * mixedStateAtAux2`.
  set invC : ℂ := ((1 / Real.sqrt (Fintype.card (T.Ct → BitVec m) : ℝ) : ℝ) : ℂ)
  have hfib_lift : ∀ (U : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W))
      (φ : D2St T m qD W) (ψ : QState (ImplBasis T m qD W)) (D : DB T.Ct m),
      (∀ a b' z, φ (a, b', z, D) = invC * (if a = ct0 ∧ b' = 0#m then ψ z else 0)) →
      ∀ a b' z, liftImplToCt U φ (a, b', z, D) =
        invC * (if a = ct0 ∧ b' = 0#m then U ψ z else 0) := fun U φ ψ D hφ a b' z => by
    dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
    dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
    have heq : (WithLp.toLp 2 fun z' => φ (a, b', z', D)) =
        if a = ct0 ∧ b' = 0#m then invC • ψ else 0 := by
      ext z'; rw [hφ]; by_cases h : a = ct0 ∧ b' = 0#m <;> simp [h]
    rw [heq]; by_cases h : a = ct0 ∧ b' = 0#m <;> simp [h, map_smul, map_zero]
  have hfib_zero_lift : ∀ (U : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W))
      (φ : D2St T m qD W) (D : DB T.Ct m),
      (∀ a b' z, φ (a, b', z, D) = 0) →
      ∀ a b' z, liftImplToCt U φ (a, b', z, D) = 0 := fun U φ D hφ a b' z => by
    dsimp only [liftImplToCt]; rw [liftAdvOp_apply]
    dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show (WithLp.toLp 2 fun z' => φ (a, b', z', D)) = 0 by ext z'; exact hφ _ _ _, map_zero]; rfl
  have hfib_std : ∀ (hCt : T.Ct → BitVec m) (r : ℕ) (hr : r ≤ qD) (a : T.Ct) (b' : BitVec m) z,
      ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctStd hssCleanCt recOp
        (decompAllLift m init) r hr (a, b', z, fun c => some (hCt c)) =
      invC * (if a = ct0 ∧ b' = 0#m then
        mixedStateAtAux2 A pv xStar (implOtherTables cfg smp hCt hPk hQ)
          (progCompO m xStar smp.rStarBits)
          (implCompHssStepOpt cfg pubKeys hPk (some xStar) (ssFnOf hCt))
          (implRecUnitary A pv resp)
          (mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar) r hr z else 0) := by
    intro hCt
    set DH : DB T.Ct m := fun c => some (hCt c)
    let hssH : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W) :=
      implCompHssStepOpt cfg pubKeys hPk (some xStar) (ssFnOf hCt)
    let foH : QState (ImplBasis T m qD W) →ₗ[ℂ] QState (ImplBasis T m qD W) :=
      progCompO m xStar smp.rStarBits
    let HrH := implOtherTables cfg smp hCt hPk hQ
    have hblk : ∀ r' n hn φ ψ,
        (∀ a b' z, φ (a, b', z, DH) = invC * (if a = ct0 ∧ b' = 0#m then ψ z else 0)) →
        ∀ a b' z,
          ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctStd hssCleanCt r' n hn φ
            (a, b', z, DH) =
          invC * (if a = ct0 ∧ b' = 0#m then
            mixedBlockOpAux2 A pv xStar HrH foH hssH r' n hn ψ z else 0) := by
      intro r' n; induction n with
      | zero => intro _ φ ψ hφ; exact hfib_lift _ φ ψ DH hφ
      | succ n ih =>
        intro hn φ ψ hφ
        have hprev := ih (Nat.le_of_succ_le hn) φ ψ hφ
        refine hfib_lift _ _ _ DH (fun a' b' z' => ?_)
        set oid := ((A.toInteractiveQAlg pv).sched r')[n]
        cases hoid : oid with
        | H_ct =>
          rcases z' with ⟨x, y, ⟨⟨reg, w⟩, rc⟩, Dfo⟩
          have hact : ∀ χ : D2St T m qD W,
              ctStd χ (a', b', (x, y, ((reg, w), rc), Dfo), DH) =
              χ (a', b', (x, y, ((Function.update reg .H_ct ((reg .H_ct).1,
                (reg .H_ct).2 ^^^ hCt (swapVal ct0 (reg .H_ct).1 a')), w), rc), Dfo), DH) := fun χ => by
            simp only [ctStd, LinearMap.comp_apply, rCt, liftAdvOp_apply, implRouteCt,
              involUnitary_apply, stdO, LinearMap.coe_mk, AddHom.coe_mk, DH,
              Function.update_self, Function.update_idem, swapVal_involutive]
          dsimp only [LinearMap.comp_apply]; rw [hact, hprev]
          by_cases h : a' = ct0 ∧ b' = 0#m
          · rcases h with ⟨ha, hb⟩; subst ha; subst hb
            simp only [and_self, ↓reduceIte, swapVal_left]
            dsimp only [mixedOracleStep2]
            simp only [reduceCtorEq, ↓reduceDIte, liftRight2,
              multiXorOracle, HrH, implOtherTables,
              dropOracle, implG1cTables]; rfl
          · simp [h]
        | H_ss =>
          have hclean_fib : ∀ χ ψ0,
              (∀ a1 b1 z1, χ (a1, b1, z1, DH) = invC * (if a1 = ct0 ∧ b1 = 0#m then ψ0 z1 else 0)) →
              ∀ a1 b1 z1, ctHssCleanOp implHssAccess slots (fun z => smp.hSs (implHssAccess.getX z))
                hslots_indep (fun z y => by simp [implHssAccess]) χ (a1, b1, z1, DH) =
              invC * (if a1 = ct0 ∧ b1 = 0#m then stdHssXorOpOpt (ssFnOf hCt) ψ0 z1 else 0) :=
            fun χ ψ0 hχ a1 b1 z1 => by
              dsimp only [ctHssCleanOp]; rw [involUnitary_apply]; dsimp only
              rw [hχ]; by_cases h : a1 = ct0 ∧ b1 = 0#m
              · simp only [h, and_self, ↓reduceIte, stdHssXorOpOpt, involUnitary_apply]
                rw [show DH = fun c => some (hCt c) from rfl, hss_eq hCt z1]; rfl
              · simp [h]
          have h1 := hfib_lift (decompPubOp cfg pubKeys hPk (some xStar)) _ _ DH hprev
          have h2 := hclean_fib _ _ h1
          have hs := hfib_lift (decompPubOp cfg pubKeys hPk (some xStar)) _ _ DH h2 a' b' z'
          dsimp only [hssCleanCt, LinearMap.comp_apply] at hs ⊢
          rw [hs]
          simp only [mixedOracleStep2, reduceCtorEq, ↓reduceDIte, ↓reduceIte, hssH,
            implCompHssStepOpt, LinearMap.comp_apply]
        | H_FO =>
          have h1 := hfib_lift (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
            (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
            .H_FO rfl xStar)) _ _ DH hprev
          have h2 := hfib_lift foH _ _ DH h1
          have hs := hfib_lift (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
            (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
            .H_FO rfl xStar)) _ _ DH h2 a' b' z'
          dsimp only [otherOp, LinearMap.comp_apply] at hs ⊢
          simp only [↓reduceIte]
          change rFo (liftImplToCt foH (rFo _)) (a', b', z', DH) = _
          exact hs.trans (by simp only [mixedOracleStep2, ↓reduceDIte, LinearMap.comp_apply, foH])
        | H_div | H_fb | H_pk | H_KDF =>
          simp only [otherOp, reduceCtorEq, ↓reduceIte, ↓reduceDIte]
          refine (hfib_lift _ _ _ DH hprev a' b' z').trans ?_
          simp only [mixedOracleStep2, reduceCtorEq, ↓reduceDIte, ↓reduceIte]; rfl
    intro r; induction r with
    | zero =>
      intro _ a b' z
      refine hblk ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) (decompAllLift m init)
        (mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar) (fun a' b1 z1 => ?_) a b' z
      rw [decompAllLift_apply]
      have htot : ∀ c : T.Ct, (DH c).isSome := fun _ => rfl
      change decompAll m (WithLp.toLp 2 fun D' => init (a', b1, z1, D')) DH = _
      have heq : (WithLp.toLp 2 fun D' => init (a', b1, z1, D')) =
          (if a' = ct0 ∧ b1 = 0#m then mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar z1
            else 0) • QState.basis (emptyDB T.Ct m) := by
        ext D'; by_cases h : a' = ct0 ∧ b1 = 0#m <;> simp [init, init0, tensorDB_apply, h]
      rw [heq, map_smul, PiLp.smul_apply, smul_eq_mul, decompAll_emptyDB_apply, ite_eq_left htot]
      ring
    | succ r ih =>
      intro hr a b' z
      refine hblk ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) _ _
        (hfib_lift _ _ _ DH (ih (Nat.le_of_succ_le hr))) a b' z
  have hnot_tot_zero : ∀ r (hr : r ≤ qD) a b' z D, ¬ (∀ c : T.Ct, (D c).isSome) →
      ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctStd hssCleanCt recOp
        (decompAllLift m init) r hr (a, b', z, D) = 0 := by
    intro r hr a b' z D hnt
    have hblk_z : ∀ r' n hn φ, (∀ a' b1 z1, φ (a', b1, z1, D) = 0) →
        ∀ a' b1 z1, ctBlockOpAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctStd hssCleanCt
          r' n hn φ (a', b1, z1, D) = 0 := by
      intro r' n; induction n with
      | zero => intro _ φ hφ; exact hfib_zero_lift _ φ D hφ
      | succ n ih =>
        intro hn φ hφ
        have hprev := ih (Nat.le_of_succ_le hn) φ hφ
        refine hfib_zero_lift _ _ D (fun a' b1 z1 => ?_)
        cases ((A.toInteractiveQAlg pv).sched r')[n] with
        | H_ct =>
          simp only [ctStd, LinearMap.comp_apply, rCt, liftAdvOp_apply, implRouteCt,
            involUnitary_apply, stdO, LinearMap.coe_mk, AddHom.coe_mk]
          cases D (swapVal ct0 (z1.2.2.1.1.1 .H_ct).1 a') <;> exact hprev _ _ _
        | H_ss =>
          exact hfib_zero_lift _ _ D (fun a2 b2 z2 => by
            dsimp only [LinearMap.comp_apply]
            change involUnitary _ _ _ = 0
            rw [involUnitary_apply]
            exact hfib_zero_lift _ _ D hprev _ _ _) a' b1 z1
        | H_FO =>
          exact hfib_zero_lift _ _ D (hfib_zero_lift _ _ D (hfib_zero_lift _ _ D hprev)) a' b1 z1
        | H_div | H_fb | H_pk | H_KDF =>
          exact hfib_zero_lift _ _ D hprev a' b1 z1
    induction r generalizing a b' z with
    | zero =>
      refine hblk_z ⟨0, Nat.zero_lt_succ qD⟩ _ _ _ (fun a' b1 z1 => ?_) a b' z
      rw [decompAllLift_apply]
      change decompAll m (WithLp.toLp 2 fun D' => init (a', b1, z1, D')) D = 0
      have heq : (WithLp.toLp 2 fun D' => init (a', b1, z1, D')) =
          (if a' = ct0 ∧ b1 = 0#m then mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar z1
            else 0) • QState.basis (emptyDB T.Ct m) := by
        ext D'; by_cases h : a' = ct0 ∧ b1 = 0#m <;> simp [init, init0, tensorDB_apply, h]
      rw [heq, map_smul, PiLp.smul_apply, smul_eq_mul, decompAll_emptyDB_apply,
        ite_eq_right hnt, mul_zero]
    | succ r ih =>
      exact hblk_z ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ _ _
        (hfib_zero_lift _ _ D fun a' b1 z1 => ih (Nat.le_of_succ_le hr) a' b1 z1) a b' z
  -- Evaluate `measProb Mproj` via `decompAllLift m` unitarity.
  have hcard_pos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold measProb
  rw [← (decompAllLift_isUnitary m).norm_eq (Mproj _), liftImplToCt_comm_decompAllLift]
  change ‖Mproj (decompAllLift m (ctStateAtAux _ _ _ _ _ _ _ qD _))‖ ^ 2 = _
  rw [hstd_eq qD (le_refl qD), QState.norm_sq_eq]
  have hre : ∀ (f : D2Basis T m qD W → ℝ),
      ∑ p, f p = ∑ D : DB T.Ct m, ∑ a, ∑ b', ∑ z, f (a, b', z, D) := fun f => by
    let e : D2Basis T m qD W ≃ DB T.Ct m × (T.Ct × BitVec m × ImplBasis T m qD W) :=
      { toFun := fun p => (p.2.2.2, (p.1, p.2.1, p.2.2.1))
        invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
    have hsum_e := Fintype.sum_equiv e f
      (fun q => f (q.2.1, q.2.2.1, q.2.2.2, q.1)) (fun ⟨_, _, _, _⟩ => rfl)
    rw [hsum_e]; simp only [Fintype.sum_prod_type]
  rw [hre, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : DB T.Ct m => ∀ c, (D c).isSome)]
  have h0 : ∑ D ∈ Finset.univ.filter (fun D : DB T.Ct m => ¬ ∀ c, (D c).isSome),
      ∑ a, ∑ b', ∑ z, ‖Mproj _ (a, b', z, D)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun z _ => by
        rw [hfib_zero_lift _ _ D (fun a' b1 z1 => hnot_tot_zero qD (le_refl qD) a' b1 z1 D
          (Finset.mem_filter.mp hD).2) a b' z]; simp
  rw [h0, add_zero, Finset.sum_div]
  refine Finset.sum_bij (fun D hD c => (D c).get ((Finset.mem_filter.mp hD).2 c))
    (fun _ _ => Finset.mem_univ _)
    (fun D₁ hD₁ D₂ hD₂ heq => funext fun c =>
      (Option.some_get ((Finset.mem_filter.mp hD₁).2 c)).symm.trans
        ((congrArg some (congrFun heq c)).trans (Option.some_get ((Finset.mem_filter.mp hD₂).2 c))))
    (fun hCt _ => ⟨fun c => some (hCt c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩)
    (fun D hD => ?_)
  have hD_eq : D = fun c => some ((D c).get ((Finset.mem_filter.mp hD).2 c)) :=
    funext fun c => (Option.some_get ((Finset.mem_filter.mp hD).2 c)).symm
  set hCt : T.Ct → BitVec m := fun c => (D c).get ((Finset.mem_filter.mp hD).2 c)
  conv_lhs => rw [hD_eq]
  rw [Finset.sum_eq_single ct0]
  · rw [Finset.sum_eq_single 0#m]
    · rw [QState.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hfib_lift _ _ _ (fun c => some (hCt c)) (hfib_std hCt qD (le_refl qD)) ct0 0#m z,
        ite_eq_left ⟨rfl, rfl⟩, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, div_pow, one_pow, Real.sq_sqrt hcard_pos.le, one_div_mul_eq_div]
    · intro b' _ hb; exact Finset.sum_eq_zero fun z _ => by
        rw [hfib_lift _ _ _ (fun c => some (hCt c)) (hfib_std hCt qD (le_refl qD)) ct0 b' z]; simp [hb]
    · simp
  · intro a _ ha; exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun z _ => by
      rw [hfib_lift _ _ _ (fun c => some (hCt c)) (hfib_std hCt qD (le_refl qD)) a b' z]; simp [ha]
  · simp

omit [Fintype T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
/-- Pointwise tightened diagonal-to-recorded difference averaged over `hCt` for fixed
`(smp, hPk, hQ)`. -/
private theorem diag_rec_avg_ct_diff_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {admissiblePk : T.Pk → Prop} {εSpread : ℝ}
    (hspread : PublishedKeySpreadBound cfg admissiblePk εSpread)
    (smp : HonestSample T m) (hs : smp.secretVec ∈ cfg.secretDist.support)
    (hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar)
    (hadm : ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2)
    (hPk : T.Pk → BitVec m) (hnc : pkHashNoColl cfg smp hPk) (hQ : T.Ct → BitVec m)
    (hd_top : pkeMaxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg) ≠ ⊤) :
    |(∑ hCt : T.Ct → BitVec m,
        (measProb (implCompOutProj A (honestView cfg smp b))
            (implCompDiagState cfg A b smp hCt hPk hQ) -
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompRecState cfg A b smp hCt hPk hQ))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)| ≤
      48 * (A.qRO .H_FO : ℝ) ^ 2 * (pkeMaxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg)).toReal +
        (16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) +
          16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) +
          16 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ))) := by
  have hεS_nn : 0 ≤ εSpread := hspread.1
  have hcard_fo : Fintype.card T.FoRand = 2 ^ m := by
    rw [← Fintype.card_congr cfg.codec.toFoRandEquiv, card_bitVec]
  let errFix : ℝ :=
    16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) +
      16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) +
      16 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ))
  let Cfo : ℝ := 48 * (A.qRO .H_FO : ℝ) ^ 2
  let dOf (smp' : HonestSample T m) : ℝ := (pkeMaxKeyDfr cfg.alg smp'.secretVec (smp'.pubKeys cfg)).toReal
  let pv := honestView cfg smp b
  let xStar := smp.challengeFoKey cfg hPk
  let qStar := smp.challengeQuery cfg b
  let pubKeys := fun j => (smp.pubKeys cfg j).2
  let ct0 := smp.challengeCt cfg
  let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
  let H_rest := implOtherTables cfg smp (fun _ => 0#m) hPk hQ
  let rCt := liftAdvOp (m := m) (implRouteCt (T := T) (m := m) (qD := qD) (W := W) ct0)
  let ctOp := rCt.comp ((compO m).comp rCt)
  let ctNC := rCt.comp (dbNoCollProj.comp ((compO m).comp rCt))
  let foStd := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (progCompO m xStar smp.rStarBits)
  let dpCt := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (decompPubOp cfg pubKeys hPk (some xStar))
  let slotsD := fun z : ImplBasis T m qD W => slotsCtReal cfg smp hPk hQ z.2.2.2 (implHssAccess.getX z)
  let slotsR := fun z : ImplBasis T m qD W => slotsCtRec cfg pubKeys ct0 hPk hQ (some xStar)
    smp.mStar smp.ssStarBits z.2.2.2 (implHssAccess.getX z)
  let dfltFn := fun z : ImplBasis T m qD W => smp.hSs (implHssAccess.getX z)
  let hssD_nd := ctHssCleanOp implHssAccess slotsD dfltFn (fun z y => by simp [slotsD, implHssAccess])
    (fun z y => by simp [dfltFn, implHssAccess.getX_setY])
  let hssR_nd := ctHssCleanOp implHssAccess slotsR dfltFn (fun z y => by simp [slotsR, implHssAccess])
    (fun z y => by simp [dfltFn, implHssAccess.getX_setY])
  let hssD_cl := dpCt.comp (hssD_nd.comp dpCt)
  let hssR_cl := dpCt.comp (hssR_nd.comp dpCt)
  let hssD_cp := dpCt.comp ((ctHssCompOp implHssAccess slotsD dfltFn
    (fun z y => by simp [slotsD, implHssAccess])
    (fun z y => by simp [dfltFn, implHssAccess.getX_setY])).comp dpCt)
  let hssR_cp := dpCt.comp ((ctHssCompOp implHssAccess slotsR dfltFn
    (fun z y => by simp [slotsR, implHssAccess])
    (fun z y => by simp [dfltFn, implHssAccess.getX_setY])).comp dpCt)
  let respD := decapRespDiag cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg)
  let respR := decapRespRec cfg pubKeys qStar ctStarD hQ hPk (smp.programHKdf cfg)
  let init0 : QState (T.Ct × BitVec m × ImplBasis T m qD W) :=
    WithLp.toLp 2 fun ⟨a, b', z⟩ =>
      if a = ct0 ∧ b' = 0#m then mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar z else 0
  let init := tensorDB init0 (QState.basis (emptyDB T.Ct m))
  let Mproj := liftImplToCt (T := T) (m := m) (qD := qD) (W := W) (implCompOutProj A pv)
  have hinit_norm : ‖init‖ = 1 := by
    have h0 : ‖init0‖ = 1 := by
      have hsq : ‖init0‖ ^ 2 = 1 := by
        rw [QState.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single ct0]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single 0#m]
          · simp only [init0, and_self, ↓reduceIte]
            rw [← QState.norm_sq_eq, norm_mixedInitState_ihq, one_pow]
          · intro b' _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [init0, hb]
          · simp
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [init0, ha]
        · simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    rw [norm_tensorDB, h0, show ‖QState.basis (emptyDB T.Ct m)‖ = 1 by
      have hsq : ‖QState.basis (emptyDB T.Ct m)‖ ^ 2 = 1 := by
        rw [QState.norm_sq_eq, Finset.sum_eq_single (emptyDB T.Ct m)]
        · simp [QState.basis]
        · intro _ _ h; simp [QState.basis, h]
        · simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq), mul_one]
  have hinit_supp : dbSupportLe 0 init := fun _ _ _ D hgt => by
    have hne : D ≠ emptyDB T.Ct m := fun e => by subst e; simp [dbSize, emptyDB] at hgt
    simp [init, tensorDB_apply, QState.basis, EuclideanSpace.single, hne.symm]
  have hinit_nc : dbCollisionProj init = 0 := by
    ext ⟨a, b', z, D⟩
    simp only [dbCollisionProj, dbPropProj, coordProj_apply, Set.mem_ofPred_eq]
    split_ifs with hc
    · have hsz : 1 ≤ dbSize D := by
        rcases hc with ⟨x₁, _, _, v, h1, _⟩
        exact Finset.card_pos.mpr ⟨x₁, by simp [h1]⟩
      exact hinit_supp a b' z D (by omega)
    · rfl
  have hinit_empty : ∀ a b' x y ws D Dct, D ≠ emptyDB (T.Msg × T.PkHash) m →
      init (a, b', (x, y, ws, D), Dct) = 0 := fun a b' x y ws D Dct hD => by
    simp [init, init0, tensorDB_apply, mixedInitState, QState.basis, Ne.symm hD]
  have hinit_e : dbEmptyAtCt xStar init := fun a b' x y ws D Dct hs =>
    hinit_empty a b' x y ws D Dct (fun e => by subst e; simp [emptyDB] at hs)
  -- Rewrite LHS as `measProb Mproj stD_cp - measProb Mproj stR_cp`.
  have hrewD := ctMixedStateAt_measProb_eq_avg cfg A pv smp hPk hQ slotsD
    (fun z y => by dsimp only [slotsD]; simp only [implHssAccess, Function.update_self])
    (fun _ => dedupFst_nodup _) (fun hCt => ssFnRealOpt cfg smp hCt hPk hQ)
    (fun hCt z => firstMatchVec_slotsCtReal_eq_ssFnRealOpt cfg smp hCt hPk hQ z.2.2.2 _) respD
  have hrewR := ctMixedStateAt_measProb_eq_avg cfg A pv smp hPk hQ slotsR
    (fun z y => by simp [slotsR, implHssAccess])
    (fun _ => dedupFst_nodup _)
    (fun hCt => ssFnRecOpt cfg pubKeys ct0 hCt hPk smp.hSs hQ (some xStar)
      (some (smp.challengeSsKey cfg hCt, smp.ssStarBits)))
    (fun hCt z => firstMatchVec_slotsCtRec_eq_ssFnRecOpt cfg pubKeys ct0 hCt hPk smp.hSs hQ
      (some xStar) smp.mStar smp.ssStarBits z.2.2.2 _) respR
  unfold implCompDiagState implCompRecState
  dsimp only at hrewD hrewR ⊢
  rw [Finset.sum_sub_distrib, sub_div, ← hrewD, ← hrewR]
  -- Common operator hypotheses for `ctStateAtAux` perturbation lemmas.
  let ctrlOp : (r' : Fin (qD + 1)) → Fin (((A.toInteractiveQAlg pv).sched r').length + 1) →
      D2Op T m qD W := fun r' k =>
    liftImplToCt (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r' k)))
  let rFo := liftImplToCt (liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T)
    (outBits := fun _ => m) (W := W) (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
    .H_FO rfl xStar))
  let otherOp : XiphosOracleId → D2Op T m qD W := fun j =>
    if j = .H_FO then rFo.comp (foStd.comp rFo)
    else if hj : j = .H_FO then foStd
    else liftImplToCt (liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩)))))
  have hctrl_u : ∀ r' k, IsUnitary (ctrlOp r' k) := fun r' k =>
    liftImplToCt_isUnitary (liftAdvOp_isUnitary (liftRight2_isUnitary
      (mixedCtrlBlockUnitary_isUnitary (A.toInteractiveQAlg pv) r' k)))
  have hrFo_u : IsUnitary rFo :=
    liftImplToCt_isUnitary (liftAdvOp_isUnitary (by
      convert routeTargetMixed_isUnitary (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
        (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)
        (iTarget := XiphosOracleId.H_FO) (hi := rfl) (xStar := xStar)))
  have hrCt_u : IsUnitary rCt := liftAdvOp_isUnitary (implRouteCt_isUnitary ct0)
  have hct_u : IsUnitary ctOp := hrCt_u.comp ((compO_isUnitary m).comp hrCt_u)
  have hctNC_n : ∀ φ, ‖ctNC φ‖ ≤ ‖φ‖ := fun φ => by
    dsimp only [ctNC, LinearMap.comp_apply]; rw [hrCt_u.norm_eq]
    exact (norm_dbNoCollProj_le _).trans_eq (((compO_isUnitary m).norm_eq _).trans (hrCt_u.norm_eq _))
  have hfoStd_u : IsUnitary foStd := liftImplToCt_isUnitary (progCompO_isUnitary m xStar smp.rStarBits)
  have hdopt_u : ∀ (cs : List (ImplPref T m qD W → Option (T.Msg × T.PkHash))),
      IsUnitary (decompOptList m cs) := fun cs => by
    induction cs with
    | nil => exact fun ψ φ => rfl
    | cons c rs ih =>
      refine fun ψ φ => ?_
      have hstep_u : IsUnitary (decompAtDBOpt m c) := fun ψ₁ φ₁ => by
        simp only [QState.inner_eq_sum]
        rw [Fintype.sum_prod_type (f := fun p : ImplPref T m qD W × DB (T.Msg × T.PkHash) m =>
            (starRingEnd ℂ) (decompAtDBOpt m c ψ₁ p) * decompAtDBOpt m c φ₁ p),
          Fintype.sum_prod_type (f := fun p : ImplPref T m qD W × DB (T.Msg × T.PkHash) m =>
            (starRingEnd ℂ) (ψ₁ p) * φ₁ p)]
        refine Finset.sum_congr rfl fun (a : ImplPref T m qD W) _ => ?_
        cases hc : c a with
        | none =>
          exact Finset.sum_congr rfl fun D _ => by
            simp [decompAtDBOpt, hc]
        | some x =>
          simpa [decompAtDBOpt, hc, QState.inner_eq_sum, decompCoord] using
            decompCoord_isUnitary m x (WithLp.toLp 2 fun D => ψ₁ (a, D))
              (WithLp.toLp 2 fun D => φ₁ (a, D))
      exact (hstep_u _ _).trans (ih _ _)
  have hdp_u : IsUnitary dpCt :=
    liftImplToCt_isUnitary fun ψ φ => by
      dsimp only [decompPubOp, liftImplOp, LinearMap.comp_apply]
      rw [equivUnitary_inner, hdopt_u _ _ _, equivUnitary_inner]
  have hother_u : ∀ j, IsUnitary (otherOp j) := fun j => by
    dsimp only [otherOp]; split_ifs with h1
    · exact hrFo_u.comp (hfoStd_u.comp hrFo_u)
    · exact liftImplToCt_isUnitary (liftAdvOp_isUnitary (liftRight2_isUnitary
        (liftLeft_isUnitary (multiXorOracle_isUnitary (dom := xiphosQDom T) (outBits := fun _ => m)
          (W := W) j (H_rest ⟨j, h1⟩)))))
  have hother_fix : ∀ j (P : DB T.Ct m → Prop) [DecidablePred P] φ,
      otherOp j (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
        WithLp.toLp 2 fun t => if P t.2.2.2 then otherOp j φ t else 0 := fun j P _ φ => by
    dsimp only [otherOp]; split_ifs with h1
    · simp only [LinearMap.comp_apply]; rw [liftImplToCt_fixDB, liftImplToCt_fixDB, liftImplToCt_fixDB]
    · exact liftImplToCt_fixDB _ P φ
  have hM_proj : IsProj Mproj := by
    have hp := implCompOutProj_isProj A pv
    refine ⟨LinearMap.ext fun φ => ?_, fun φ ψ => ?_⟩
    · ext ⟨a, b', z, Dct⟩
      dsimp only [Mproj, liftImplToCt, LinearMap.comp_apply]; rw [liftAdvOp_apply, liftAdvOp_apply]
      dsimp only [liftRight2, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg (fun u : QState (ImplBasis T m qD W) => u z)
        (hp.idem (WithLp.toLp 2 fun z'' => φ (a, b', z'', Dct)))
    · simp only [QState.inner_eq_sum]
      have hre : ∀ (f : D2Basis T m qD W → ℂ),
          ∑ p, f p = ∑ a, ∑ b', ∑ Dct, ∑ z, f (a, b', z, Dct) := fun f => by
        let e : D2Basis T m qD W ≃ T.Ct × BitVec m × DB T.Ct m × ImplBasis T m qD W :=
          { toFun := fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1)
            invFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        have hsum_e := Fintype.sum_equiv e f
          (fun q => f (q.1, q.2.1, q.2.2.2, q.2.2.1)) (fun ⟨_, _, _, _⟩ => rfl)
        rw [hsum_e]; simp only [Fintype.sum_prod_type]
      rw [hre, hre]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun Dct _ => ?_
      have hsa := hp.selfAdjoint (WithLp.toLp 2 fun z => φ (a, b', z, Dct))
        (WithLp.toLp 2 fun z => ψ (a, b', z, Dct))
      simp only [QState.inner_eq_sum] at hsa
      convert hsa using 2 with z _
      · dsimp only [Mproj, liftImplToCt]; rw [liftAdvOp_apply]; rfl
      · dsimp only [Mproj, liftImplToCt]; rw [liftAdvOp_apply]; rfl
  have hspread_pk : ∀ (j : Fin M) (msg : T.Msg) (ct : T.Ct),
      ((Finset.univ.filter fun rB : BitVec m =>
        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) msg = ct).card : ℝ) /
        (2 ^ m : ℝ) ≤ εSpread := fun j msg ct => by
    have hc : (Finset.univ.filter fun rB : BitVec m =>
          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) msg = ct).card =
        (Finset.univ.filter fun r : T.FoRand =>
          cfg.alg.pkeEncrypt r (pubKeys j) msg = ct).card :=
      Finset.card_bij (fun rB _ => cfg.codec.toFoRandEquiv rB)
        (fun rB hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.injective h)
        (fun r hr => ⟨cfg.codec.toFoRandEquiv.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
    rw [hc, show (2 ^ m : ℝ) = (Fintype.card T.FoRand : ℝ) by rw [hcard_fo]; norm_cast]
    have hpkj : pubKeys j = cfg.alg.derivePk smp.secretVec (smp.rhoOf (cfg.diversifiers j)) := by
      simp [pubKeys, HonestSample.pubKeys]
    rw [hpkj]
    convert hspread.2 smp.secretVec hs (smp.rhoOf (cfg.diversifiers j)) msg ct (hadm j)
  -- Generic 4-step chain on one side (`diag` or `rec`).
  have hone_side : ∀ (slots : ImplBasis T m qD W → List (T.Ct × Finset (BitVec m) × BitVec m))
      (hslots_i : ∀ z y, slots (implHssAccess.setY z y) = slots z)
      (hnd : ∀ z, ((slots z).map Prod.fst).Nodup)
      (hlen : ∀ z, (slots z).length ≤ M + 1)
      (hcard1 : ∀ z t, t ∈ slots z → t.2.1.card ≤ 1)
      (hnd_diff : ∀ φ, dbCollisionProj φ = 0 →
        ‖dpCt (ctHssCleanOp implHssAccess slots dfltFn hslots_i
            (fun z y => by simp [dfltFn, implHssAccess.getX_setY]) (dpCt φ)) -
          ctHssCleanOp implHssAccess slots dfltFn hslots_i
            (fun z y => by simp [dfltFn, implHssAccess.getX_setY]) φ‖ ≤
        4 * Real.sqrt (2 * (M : ℝ) * εSpread) * ‖φ‖)
      (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note),
      let hss_nd := ctHssCleanOp implHssAccess slots dfltFn hslots_i
        (fun z y => by simp [dfltFn, implHssAccess.getX_setY])
      let hss_cl := dpCt.comp (hss_nd.comp dpCt)
      let hss_cp := dpCt.comp ((ctHssCompOp implHssAccess slots dfltFn hslots_i
        (fun z y => by simp [dfltFn, implHssAccess.getX_setY])).comp dpCt)
      |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hss_cp resp init qD (le_refl qD)) -
        measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hss_nd resp init qD (le_refl qD))| ≤
      8 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) +
        8 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) +
        8 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ)) := by
    intro slots hslots_i hnd hlen hcard1 hnd_diff resp hss_nd hss_cl hss_cp
    let recOp : Fin qD → D2Op T m qD W := fun r' => liftImplToCt (implRecUnitary A pv resp r')
    have hrec_u : ∀ r', IsUnitary (recOp r') := fun r' =>
      liftImplToCt_isUnitary (implRecUnitary_isUnitary A pv resp r')
    have hhnd_u : IsUnitary hss_nd := ctHssCleanOp_isUnitary implHssAccess _ _ _ _
    have hhcl_u : IsUnitary hss_cl := hdp_u.comp (hhnd_u.comp hdp_u)
    have hhcp_u : IsUnitary hss_cp := hdp_u.comp ((ctHssCompOp_isUnitary implHssAccess _ _ _ _).comp hdp_u)
    have hcl_fix : ∀ (P : DB T.Ct m → Prop) [DecidablePred P] φ,
        hss_cl (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
          WithLp.toLp 2 fun t => if P t.2.2.2 then hss_cl φ t else 0 := fun P _ φ => by
      dsimp only [hss_cl, LinearMap.comp_apply]
      rw [liftImplToCt_fixDB, ctHssCleanOp_fixDB, liftImplToCt_fixDB]
    have hnd_fix : ∀ (P : DB T.Ct m → Prop) [DecidablePred P] φ,
        hss_nd (WithLp.toLp 2 fun t => if P t.2.2.2 then φ t else 0) =
          WithLp.toLp 2 fun t => if P t.2.2.2 then hss_nd φ t else 0 := fun P _ φ =>
      ctHssCleanOp_fixDB implHssAccess _ _ _ _ P φ
    let sCp := ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hss_cp recOp init qD (le_refl qD)
    let sCl := ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hss_cl recOp init qD (le_refl qD)
    let sClNC := ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctNC hss_cl recOp init qD (le_refl qD)
    let sNdNC := ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctNC hss_nd recOp init qD (le_refl qD)
    let sNd := ctStateAtAux (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hss_nd recOp init qD (le_refl qD)
    have hnCp : ‖sCp‖ ≤ 1 := by
      have := (ctStateAtAux_norm_le _ ctrlOp otherOp ctOp hss_cp recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        (fun φ => (hct_u.norm_eq φ).le) (fun φ => (hhcp_u.norm_eq φ).le)
        (fun r φ => ((hrec_u r).norm_eq φ).le)).2 init qD (le_refl qD); rwa [hinit_norm] at this
    have hnCl : ‖sCl‖ ≤ 1 := by
      have := (ctStateAtAux_norm_le _ ctrlOp otherOp ctOp hss_cl recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        (fun φ => (hct_u.norm_eq φ).le) (fun φ => (hhcl_u.norm_eq φ).le)
        (fun r φ => ((hrec_u r).norm_eq φ).le)).2 init qD (le_refl qD); rwa [hinit_norm] at this
    have hnClNC : ‖sClNC‖ ≤ 1 := by
      have := (ctStateAtAux_norm_le _ ctrlOp otherOp ctNC hss_cl recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        hctNC_n (fun φ => (hhcl_u.norm_eq φ).le)
        (fun r φ => ((hrec_u r).norm_eq φ).le)).2 init qD (le_refl qD); rwa [hinit_norm] at this
    have hnNdNC : ‖sNdNC‖ ≤ 1 := by
      have := (ctStateAtAux_norm_le _ ctrlOp otherOp ctNC hss_nd recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        hctNC_n (fun φ => (hhnd_u.norm_eq φ).le)
        (fun r φ => ((hrec_u r).norm_eq φ).le)).2 init qD (le_refl qD); rwa [hinit_norm] at this
    have hnNd : ‖sNd‖ ≤ 1 := by
      have := (ctStateAtAux_norm_le _ ctrlOp otherOp ctOp hss_nd recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        (fun φ => (hct_u.norm_eq φ).le) (fun φ => (hhnd_u.norm_eq φ).le)
        (fun r φ => ((hrec_u r).norm_eq φ).le)).2 init qD (le_refl qD); rwa [hinit_norm] at this
    have hd1 : ‖sCp - sCl‖ ≤ (A.qRO .H_ss : ℝ) * (4 * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) * (1 / (2 ^ m : ℝ)))) := by
      have h := ctStateAtAux_swap_hss_norm_le (A.toInteractiveQAlg pv).sched ctrlOp otherOp ctOp hss_cp hss_cl recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        (fun φ => (hct_u.norm_eq φ).le) (fun φ => (hhcp_u.norm_eq φ).le)
        (fun φ => (hhcl_u.norm_eq φ).le) (fun r φ => ((hrec_u r).norm_eq φ).le)
        (show 0 ≤ 4 * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) * (1 / (2 ^ m : ℝ))) by positivity) (fun φ => by
          dsimp only [hss_cp, hss_cl, LinearMap.comp_apply]
          rw [← map_sub, hdp_u.norm_eq]
          have hb := norm_ctHssCompOp_sub_clean_le implHssAccess slots dfltFn hslots_i
            (fun z y => by simp [dfltFn, implHssAccess.getX_setY])
            hnd hlen (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
            (fun z t ht => div_le_div_of_nonneg_right (by exact_mod_cast hcard1 z t ht) (by positivity))
            (dpCt φ)
          exact hb.trans_eq (by rw [hdp_u.norm_eq])) init
      exact h.trans_eq (by rw [hinit_norm, mul_one, totalQueryCount_toInteractiveQAlg])
    have hd2 : ‖sCl - sClNC‖ ≤ 2 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ)) := by
      have h := (ctStateAtAux_coll_and_noColl_le (A.toInteractiveQAlg pv).sched ctrlOp otherOp hss_cl recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        (fun φ => (hhcl_u.norm_eq φ).le) (fun r φ => ((hrec_u r).norm_eq φ).le)
        (fun r k P _ φ => liftImplToCt_fixDB _ P φ) hother_fix hcl_fix
        (fun r P _ φ => liftImplToCt_fixDB _ P φ)
        (implRouteCt ct0) (implRouteCt_isUnitary ct0) init hinit_supp).2.1
      rwa [hinit_norm, mul_one, totalQueryCount_toInteractiveQAlg] at h
    have hd3 : ‖sClNC - sNdNC‖ ≤ (A.qRO .H_ss : ℝ) * (4 * Real.sqrt (2 * (M : ℝ) * εSpread)) := by
      have h := ctStateAtAux_swap_hss_norm_le_of_noColl (A.toInteractiveQAlg pv).sched ctrlOp otherOp
        hss_cl hss_nd recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        (fun φ => (hhcl_u.norm_eq φ).le) (fun φ => (hhnd_u.norm_eq φ).le)
        (fun r φ => ((hrec_u r).norm_eq φ).le)
        (fun r k φ => liftImplToCt_comm_dbCollisionProj _ φ)
        (fun j φ => by
          have hl : dbCollisionProj φ = WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then φ t else 0 := by
            ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
          have hr : dbCollisionProj (otherOp j φ) =
              WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then otherOp j φ t else 0 := by
            ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
          rw [hl, hr]; exact hother_fix j dbHasCollision φ)
        (fun φ => by
          have hl : dbCollisionProj φ = WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then φ t else 0 := by
            ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
          have hr : dbCollisionProj (hss_cl φ) =
              WithLp.toLp 2 fun t => if dbHasCollision t.2.2.2 then hss_cl φ t else 0 := by
            ext t; simp [dbCollisionProj, dbPropProj, coordProj_apply]
          rw [hl, hr]; exact hcl_fix dbHasCollision φ)
        (fun r φ => liftImplToCt_comm_dbCollisionProj _ φ)
        (implRouteCt ct0) (implRouteCt_isUnitary ct0)
        (by positivity) hnd_diff init hinit_nc
      rwa [hinit_norm, mul_one, totalQueryCount_toInteractiveQAlg] at h
    have hd4 : ‖sNd - sNdNC‖ ≤ 2 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ)) := by
      have h := (ctStateAtAux_coll_and_noColl_le (A.toInteractiveQAlg pv).sched ctrlOp otherOp hss_nd recOp
        (fun r k φ => ((hctrl_u r k).norm_eq φ).le) (fun j φ => ((hother_u j).norm_eq φ).le)
        (fun φ => (hhnd_u.norm_eq φ).le) (fun r φ => ((hrec_u r).norm_eq φ).le)
        (fun r k P _ φ => liftImplToCt_fixDB _ P φ) hother_fix hnd_fix
        (fun r P _ φ => liftImplToCt_fixDB _ P φ)
        (implRouteCt ct0) (implRouteCt_isUnitary ct0) init hinit_supp).2.1
      rwa [hinit_norm, mul_one, totalQueryCount_toInteractiveQAlg] at h
    have hp1 := (abs_measProb_sub_le_two_norm hM_proj hnCp hnCl).trans (mul_le_mul_of_nonneg_left hd1 (by norm_num))
    have hp2 := (abs_measProb_sub_le_two_norm hM_proj hnCl hnClNC).trans (mul_le_mul_of_nonneg_left hd2 (by norm_num))
    have hp3 := (abs_measProb_sub_le_two_norm hM_proj hnClNC hnNdNC).trans (mul_le_mul_of_nonneg_left hd3 (by norm_num))
    have hp4 := (abs_measProb_sub_le_two_norm hM_proj hnNd hnNdNC).trans (mul_le_mul_of_nonneg_left hd4 (by norm_num))
    rw [abs_sub_comm (measProb Mproj sNd) (measProb Mproj sNdNC)] at hp4
    have htri : |measProb Mproj sCp - measProb Mproj sNd| ≤
        |measProb Mproj sCp - measProb Mproj sCl| +
        |measProb Mproj sCl - measProb Mproj sClNC| +
        |measProb Mproj sClNC - measProb Mproj sNdNC| +
        |measProb Mproj sNdNC - measProb Mproj sNd| := by
      linarith [abs_sub_le (measProb Mproj sCp) (measProb Mproj sCl) (measProb Mproj sNd),
        abs_sub_le (measProb Mproj sCl) (measProb Mproj sClNC) (measProb Mproj sNd),
        abs_sub_le (measProb Mproj sClNC) (measProb Mproj sNdNC) (measProb Mproj sNd)]
    have heq_s : 2 * ((A.qRO .H_ss : ℝ) * (4 * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) * (1 / (2 ^ m : ℝ))))) =
        8 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) := by
      rw [mul_one_div]; ring
    have heq_s2 : 2 * ((A.qRO .H_ss : ℝ) * (4 * Real.sqrt (2 * (M : ℝ) * εSpread))) =
        8 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) := by ring
    change |measProb Mproj sCp - measProb Mproj sNd| ≤ _
    linarith only [htri, hp1, hp2, hp3, hp4, heq_s, heq_s2]
  have hsideD := hone_side slotsD (fun _ _ => rfl) (fun _ => dedupFst_nodup _)
    (fun z => slotsCtReal_length_le cfg smp hPk hQ z.2.2.2 _)
    (fun z t ht => by rw [rawSlotsCtReal_tgt cfg smp hPk hQ z.2.2.2 _ t (dedupFst_mem ht), Finset.card_singleton])
    (fun φ hnc_ct => norm_decompPubOpCt_hssClean_sub_le cfg pubKeys ct0 hPk smp.hSs hQ xStar
      smp.mStar smp.ssStarBits (fun msg ct => cfg.alg.pkeDecrypt smp.secretVec ct = msg)
      (fun j₁ j₂ he => hnc he) hεS_nn hspread_pk φ hnc_ct) respD
  have hndR : ∀ φ, dbCollisionProj φ = 0 →
      ‖dpCt (ctHssCleanOp implHssAccess slotsR dfltFn (fun z y => by simp [slotsR, implHssAccess])
          (fun z y => by simp [dfltFn, implHssAccess.getX_setY]) (dpCt φ)) -
        ctHssCleanOp implHssAccess slotsR dfltFn (fun z y => by simp [slotsR, implHssAccess])
          (fun z y => by simp [dfltFn, implHssAccess.getX_setY]) φ‖ ≤
      4 * Real.sqrt (2 * (M : ℝ) * εSpread) * ‖φ‖ := fun φ hnc_ct => by
    let slotsR' (z : ImplBasis T m qD W) :=
      dedupFst ((let tgt : Finset (BitVec m) := {cfg.codec.toCtHashEquiv.symm (implHssAccess.getX z).2}
        (if (implHssAccess.getX z).1 = smp.mStar then [(ct0, tgt, smp.ssStarBits)] else []) ++
        (List.finRange M).filterMap fun j =>
          let pkJ := pubKeys j
          let foKey := ((implHssAccess.getX z).1, cfg.codec.toPkHashEquiv (hPk pkJ))
          if foKey = xStar then none
          else match z.2.2.2 foKey with
          | none => none
          | some rB =>
            let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ (implHssAccess.getX z).1
            if ctJ ≠ ct0 then some (ctJ, tgt, hQ ctJ) else none))
    have hslotsR_eq : ∀ z, slotsR z = slotsR' z := fun z => by
      dsimp only [slotsR, slotsR', slotsCtRec, rawSlotsCtRec]
      congr 2; refine List.filterMap_congr fun j _ => ?_
      by_cases h1 : ((implHssAccess.getX z).1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = xStar
      · simp [h1]
      · have h1' : some ((implHssAccess.getX z).1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) ≠ some xStar :=
          fun e => h1 (Option.some.inj e)
        rw [ite_eq_right h1, ite_eq_right h1']
    have hclean_eq : ctHssCleanOp implHssAccess slotsR dfltFn
          (fun z y => by simp [slotsR, implHssAccess])
          (fun z y => by simp [dfltFn, implHssAccess.getX_setY]) =
        ctHssCleanOp implHssAccess slotsR' dfltFn (fun _ _ => rfl) (fun _ _ => rfl) := by
      apply LinearMap.ext; intro χ; ext t
      dsimp only [ctHssCleanOp]; rw [involUnitary_apply, involUnitary_apply, hslotsR_eq]
    rw [hclean_eq]
    exact norm_decompPubOpCt_hssClean_sub_le cfg pubKeys ct0 hPk smp.hSs hQ xStar
      smp.mStar smp.ssStarBits (fun _ ct => ct ≠ ct0)
      (fun j₁ j₂ he => hnc he) hεS_nn hspread_pk φ hnc_ct
  have hsideR := hone_side slotsR (fun _ _ => rfl) (fun _ => dedupFst_nodup _)
    (fun z => slotsCtRec_length_le cfg pubKeys ct0 hPk hQ (some xStar) smp.mStar smp.ssStarBits z.2.2.2 _)
    (fun z t ht => by rw [rawSlotsCtRec_tgt cfg pubKeys ct0 hPk hQ (some xStar) smp.mStar smp.ssStarBits z.2.2.2 _ t (dedupFst_mem ht), Finset.card_singleton])
    hndR respR
  have hmid := noDecomp_diag_rec_diff_le cfg A b smp hPk hQ hcorr ENNReal.toReal_nonneg
    (fun j msg => by
      convert ENNReal.toReal_mono hd_top
        (pke_fail_prob_le_maxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg) j msg))
    hnc init hinit_norm hinit_empty hinit_e
  have htri := abs_sub_le
    (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD_cp respD init qD (le_refl qD)))
    (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD_nd respD init qD (le_refl qD)))
    (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_cp respR init qD (le_refl qD)))
  have htri2 := abs_sub_le
    (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD_nd respD init qD (le_refl qD)))
    (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_nd respR init qD (le_refl qD)))
    (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_cp respR init qD (le_refl qD)))
  rw [abs_sub_comm (measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_nd respR init qD (le_refl qD)))] at htri2
  have ht_sum : |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD_cp respD init qD (le_refl qD)) -
        measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_cp respR init qD (le_refl qD))| ≤
      |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD_cp respD init qD (le_refl qD)) -
        measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD_nd respD init qD (le_refl qD))| +
      |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssD_nd respD init qD (le_refl qD)) -
        measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_nd respR init qD (le_refl qD))| +
      |measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_cp respR init qD (le_refl qD)) -
        measProb Mproj (ctMixedStateAt cfg A pv xStar H_rest ctOp foStd hssR_nd respR init qD (le_refl qD))| :=
    by linarith only [htri, htri2]
  linarith only [ht_sum, hsideD, hsideR, hmid]

omit [Fintype T.CtHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
/-- **Tightened Hop G1f_diag → G1g_recorded (no `M` and no `q_ss` in the DFR term).**
Eliminates `secretVec` from both `.H_ss` and `O_dec` by purifying `hCt` directly as `D_ct`,
switching `.H_ss` to read `D_ct` diagonally, imposing the collision-free contraction `dbNoCollProj`,
removing `decompPubOp` via `norm_decompPubOpCt_hssClean_sub_le`, and running an all-keys-at-once
polynomial hybrid on `.H_FO` only. -/
theorem impl_compDiag_to_compRecorded_tight_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {admissiblePk : T.Pk → Prop} {εSpread εBadKey εDfr : ℝ}
    (hspread : PublishedKeySpreadBound cfg admissiblePk εSpread)
    (hbadKey : badPublishedKeyProb cfg admissiblePk ≤ εBadKey)
    (hdfr : PublishedKeyDfrBound cfg εDfr) :
    |probImplCompDiag cfg A b - probImplCompRecorded cfg A b| ≤
      εBadKey + pkeChallengeDfr cfg +
        48 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr +
        16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) +
        16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) +
        16 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ)) := by
  let _ : DecidablePred admissiblePk := fun _ => Classical.propDecidable _
  have hεS_nn : 0 ≤ εSpread := hspread.1
  have hεD_nn : 0 ≤ εDfr := hdfr.1
  let errFix : ℝ :=
    16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) +
      16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) +
      16 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ))
  let Cfo : ℝ := 48 * (A.qRO .H_FO : ℝ) ^ 2
  let dOf (smp : HonestSample T m) : ℝ := (pkeMaxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg)).toReal
  have hd_top : ∀ smp : HonestSample T m, pkeMaxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg) ≠ ⊤ := fun smp =>
    ne_top_of_le_ne_top ENNReal.one_ne_top <| iSup_le fun j' => iSup_le fun m' => by
      rw [PMF.toOuterMeasure_apply]
      exact (ENNReal.tsum_le_tsum fun r => Set.indicator_le_self _ _ r).trans_eq
        (PMF.tsum_coe (@uniform T.FoRand T.fintypeFoRand T.nonemptyFoRand))
  have hd_le : ∀ smp, dOf smp ≤ 1 := fun smp =>
    (ENNReal.toReal_mono ENNReal.one_ne_top <| iSup_le fun j' => iSup_le fun m' => by
      rw [PMF.toOuterMeasure_apply]
      exact (ENNReal.tsum_le_tsum fun r => Set.indicator_le_self _ _ r).trans_eq
        (PMF.tsum_coe (@uniform T.FoRand T.fintypeFoRand T.nonemptyFoRand))).trans_eq ENNReal.toReal_one
  let G1 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompDiagState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  let G2 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompRecState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  have hper_pk_q := fun smp hs hcorr hadm hPk hnc hQ =>
    diag_rec_avg_ct_diff_le cfg A b hspread smp hs hcorr hadm hPk hnc hQ (hd_top smp)
  -- Average over `(hCt, hPk, hQ)` for each `smp` and then over `honestSampleDist cfg`.
  have hnorm_init : ∀ smp hPk, ‖mixedInitState (m := m) (A.toInteractiveQAlg (honestView cfg smp b))
      .H_FO (smp.challengeFoKey cfg hPk)‖ = 1 := fun smp hPk =>
    norm_mixedInitState_ihq (A.toInteractiveQAlg (honestView cfg smp b)) (smp.challengeFoKey cfg hPk)
  have hP_isProj : ∀ smp, IsProj (implCompOutProj A (honestView cfg smp b)) := fun smp =>
    implCompOutProj_isProj A (honestView cfg smp b)
  have hG1 : ∀ smp, 0 ≤ G1 smp ∧ G1 smp ≤ 1 := fun smp =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)
      · exact le_rfl) (by positivity),
     div_le_one_of_le₀ ((Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ =>
      show (if pkHashNoColl cfg smp hPk then _ else 0) ≤ (1 : ℝ) by
        split_ifs
        · refine div_le_one_of_le₀ ((Finset.sum_le_sum fun hQ _ =>
            measProb_le_one (hP_isProj smp)
              (by rw [implCompDiagState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
                    (implCompHssStepOpt_isUnitary _ _ _ _ _)
                    (fun r => implRecUnitary_isUnitary _ _ _ r), hnorm_init])).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)
        · exact zero_le_one).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)⟩
  have hG2 : ∀ smp, 0 ≤ G2 smp ∧ G2 smp ≤ 1 := fun smp =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)
      · exact le_rfl) (by positivity),
     div_le_one_of_le₀ ((Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ =>
      show (if pkHashNoColl cfg smp hPk then _ else 0) ≤ (1 : ℝ) by
        split_ifs
        · refine div_le_one_of_le₀ ((Finset.sum_le_sum fun hQ _ =>
            measProb_le_one (hP_isProj smp)
              (by rw [implCompRecState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
                    (implCompHssStepOpt_isUnitary _ _ _ _ _)
                    (fun r => implRecUnitary_isUnitary _ _ _ r), hnorm_init])).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)
        · exact zero_le_one).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)⟩
  have hpt : ∀ smp, smp.secretVec ∈ cfg.secretDist.support →
      |G1 smp - G2 smp| ≤
        (if ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2 then (0 : ℝ) else 1) +
        (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
        Cfo * dOf smp + errFix := fun smp hs => by
    by_cases hadm : ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2
    · rw [ite_eq_left hadm, zero_add]
      by_cases hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar
      · rw [ite_eq_right (not_not.mpr hcorr), zero_add]
        have hCtpos : (0 : ℝ) < Fintype.card (T.Ct → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
        have hPkpos : (0 : ℝ) < Fintype.card (T.Pk → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
        dsimp only [G1, G2]; rw [← sub_div, ← Finset.sum_sub_distrib]
        simp_rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_comm, div_mul_eq_div_div, Finset.sum_div]
        have hstep1 : |∑ hPk : T.Pk → BitVec m,
            (∑ hCt : T.Ct → BitVec m,
              ((if pkHashNoColl cfg smp hPk then
                  (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
                    (implCompDiagState cfg A b smp hCt hPk hQ)) /
                  (Fintype.card (T.Ct → BitVec m) : ℝ) else 0) -
               (if pkHashNoColl cfg smp hPk then
                  (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
                    (implCompRecState cfg A b smp hCt hPk hQ)) /
                  (Fintype.card (T.Ct → BitVec m) : ℝ) else 0))) /
              (Fintype.card (T.Ct → BitVec m) : ℝ) / (Fintype.card (T.Pk → BitVec m) : ℝ)| ≤ Cfo * dOf smp + errFix := by
          rw [← Finset.sum_div]
          refine abs_avg_le_of_forall_abs_le _ (Cfo * dOf smp + errFix) fun hPk => ?_
          by_cases hnc : pkHashNoColl cfg smp hPk
          · simp only [hnc, ↓reduceIte]
            simp_rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_div]
            rw [Finset.sum_comm, Finset.sum_div]
            refine abs_avg_le_of_forall_abs_le _ (Cfo * dOf smp + errFix) fun hQ => ?_
            exact hper_pk_q smp hs hcorr hadm hPk hnc hQ
          · simp only [hnc, ↓reduceIte, sub_self, Finset.sum_const_zero, zero_div, abs_zero]
            positivity
        simpa only [Finset.sum_div] using hstep1
      · rw [ite_eq_left hcorr]
        have h1 := hG1 smp; have h2 := hG2 smp
        exact abs_le.mpr ⟨by linarith [show 0 ≤ Cfo * dOf smp + errFix by positivity],
          by linarith [show 0 ≤ Cfo * dOf smp + errFix by positivity]⟩
    · rw [ite_eq_right hadm]
      have h1 := hG1 smp; have h2 := hG2 smp
      have hnn : 0 ≤ (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
          Cfo * dOf smp + errFix := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsumm : ∀ F : HonestSample T m → ℝ, (∀ smp, 0 ≤ F smp ∧ F smp ≤ 1) →
      Summable fun smp => (honestSampleDist cfg smp).toReal * F smp := fun F hF =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun smp => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hF smp).2)
          (honestSampleDist cfg smp)).trans_eq (honestSampleDist cfg).tsum_coe)).congr fun smp => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hF smp).1]
  have hs_bad := hsumm (fun smp => if ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2 then (0 : ℝ) else 1)
    fun _ => by split_ifs <;> norm_num
  have hs_dfr := hsumm (fun smp => if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0)
    fun _ => by split_ifs <;> norm_num
  have hsumm_p : Summable fun smp => (honestSampleDist cfg smp).toReal :=
    ENNReal.summable_toReal (by rw [(honestSampleDist cfg).tsum_coe]; exact ENNReal.one_ne_top)
  have hs_lin : Summable fun smp => (honestSampleDist cfg smp).toReal * (Cfo * dOf smp) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun smp => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (hd_le smp)) ENNReal.toReal_nonneg)
      (hsumm_p.mul_right Cfo)
  have hs_fix : Summable fun smp => (honestSampleDist cfg smp).toReal * errFix :=
    hsumm_p.mul_right errFix
  have hP1 : ∑' smp, (honestSampleDist cfg smp).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun smp =>
      ne_top_of_le_ne_top ENNReal.one_ne_top ((honestSampleDist cfg).coe_le_one smp),
      (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
  have hdiff_s := (hsumm G1 hG1).sub (hsumm G2 hG2)
  have hpt_all : ∀ smp, (honestSampleDist cfg smp).toReal * |G1 smp - G2 smp| ≤
      (honestSampleDist cfg smp).toReal *
        ((if ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2 then (0 : ℝ) else 1) +
         (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
         Cfo * dOf smp + errFix) := fun smp => by
    by_cases h0 : (honestSampleDist cfg smp).toReal = 0
    · simp [h0]
    · have hne0 : honestSampleDist cfg smp ≠ 0 := fun e => h0 (by simp [e])
      have hmem : smp ∈ (honestSampleDist cfg).support := PMF.mem_support_iff _ _ |>.mpr hne0
      have hs : smp.secretVec ∈ cfg.secretDist.support := by
        exact (honestSampleDist_mem_support cfg hmem).1
      exact mul_le_mul_of_nonneg_left (hpt smp hs) ENNReal.toReal_nonneg
  unfold probImplCompDiag probImplCompRecorded honestSampleAvg
  change |(∑' smp, (honestSampleDist cfg smp).toReal * G1 smp) -
      (∑' smp, (honestSampleDist cfg smp).toReal * G2 smp)| ≤ _
  rw [← (hsumm G1 hG1).tsum_sub (hsumm G2 hG2)]
  calc |∑' smp, ((honestSampleDist cfg smp).toReal * G1 smp - (honestSampleDist cfg smp).toReal * G2 smp)|
      ≤ ∑' smp, |(honestSampleDist cfg smp).toReal * (G1 smp - G2 smp)| := by
          have h := norm_tsum_le_tsum_norm hdiff_s.norm
          exact (le_of_eq (Real.norm_eq_abs _).symm).trans (h.trans_eq (tsum_congr fun smp => by
            rw [Real.norm_eq_abs, ← mul_sub]))
    _ = ∑' smp, (honestSampleDist cfg smp).toReal * |G1 smp - G2 smp| :=
          tsum_congr fun smp => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑' smp, (honestSampleDist cfg smp).toReal *
          ((if ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2 then (0 : ℝ) else 1) +
           (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
           Cfo * dOf smp + errFix) :=
          Summable.tsum_le_tsum hpt_all
            ((hdiff_s.congr fun smp => by rw [← mul_sub]).abs.congr fun smp => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
            (by simpa only [mul_add] using ((hs_bad.add hs_dfr).add hs_lin).add hs_fix)
    _ = badPublishedKeyProb cfg admissiblePk + pkeChallengeDfr cfg +
          Cfo * honestSampleAvg cfg dOf + errFix := by
          simp_rw [mul_add]
          rw [((hs_bad.add hs_dfr).add hs_lin).tsum_add hs_fix,
            (hs_bad.add hs_dfr).tsum_add hs_lin, hs_bad.tsum_add hs_dfr,
            tsum_mul_right, hP1, one_mul]
          have hlin_eq : ∑' smp, (honestSampleDist cfg smp).toReal * (Cfo * dOf smp) =
              Cfo * honestSampleAvg cfg dOf := by
            unfold honestSampleAvg; rw [← tsum_mul_left]
            exact tsum_congr fun smp => by ring
          have hb_eq : (∑' smp, (honestSampleDist cfg smp).toReal *
              if ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2 then (0 : ℝ) else 1) =
              badPublishedKeyProb cfg admissiblePk := by
            unfold badPublishedKeyProb honestSampleAvg
            exact tsum_congr fun smp => by
              by_cases h : ∀ j : Fin M, admissiblePk (smp.pubKeys cfg j).2 <;> simp [h]
          have hd_eq : (∑' smp, (honestSampleDist cfg smp).toReal *
              if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) =
              pkeChallengeDfr cfg := by
            unfold pkeChallengeDfr honestSampleAvg
            exact tsum_congr fun smp => by
              by_cases h : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar <;> simp [h]
          rw [hlin_eq, hb_eq, hd_eq]
    _ ≤ εBadKey + pkeChallengeDfr cfg + Cfo * εDfr + errFix :=
          add_le_add (add_le_add (add_le_add hbadKey le_rfl)
            (mul_le_mul_of_nonneg_left hdfr.2 (by positivity))) le_rfl
    _ = _ := by dsimp only [Cfo, errFix]; ring

end TightDiagToRec

section TightCapstone

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]

/-- Tightened per-bit error term for `honest_implicit_hq_tight_ind_cca2_u12_prob_le`, using
`impl_game1c_to_game1d_tight_prob_le` and `impl_compDiag_to_compRecorded_tight_prob_le`. Matches
`implicitHqTightStatSubtotal` term-for-term plus `4 * εBadKey`, `qD * εFresh`, and computational
terms. -/
noncomputable def implicitHqTightPerBitBound (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ) : ℝ :=
  (2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ)) +
    (qD : ℝ) * (2 * (M : ℝ) / (2 ^ m : ℝ) +
      2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) + εSpreadUnpub) +
    (pkeChallengeDfr cfg + 32 * (A.qRO .H_ct : ℝ) ^ 3 / (2 ^ m : ℝ) +
      288 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ) +
      64 * ((M + 1 : ℕ) : ℝ) * (A.qRO .H_ss : ℝ) ^ 2 / (2 ^ m : ℝ)) +
    (εBadKey + pkeChallengeDfr cfg + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread) +
    (εBadKey + (qD : ℝ) * εSpread) +
    (εBadKey + 2 * (qD : ℝ) * Real.sqrt (2 * εSpread)) +
    (εBadKey + pkeChallengeDfr cfg +
      48 * (A.qRO .H_FO : ℝ) ^ 2 * εDfr +
      16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) +
      16 * (A.qRO .H_ss : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) +
      16 * Real.sqrt 2 * (A.qRO .H_ct : ℝ) * Real.sqrt ((A.qRO .H_ct : ℝ) / (2 ^ m : ℝ))) +
    (if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt ((((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
          (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
            ((implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos).guess inst
              (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
                (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal)
    else 0) +
    (2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
      10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
    (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (implIntCtxtAdversary cfg A)).toReal +
    (samplerDistAdvantage br.genSecret br.pke.encSecretDist
      (implGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A b)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg M
      (implGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A b)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
      (implGame34CtDist cfg br.pke br.encodePk br.encodeCt A b)).toReal

/-- **Tightened Implicit-`H_q(ct)` Multi-Key Xiphos IND-CCA2 + Berik U-12 Capstone.**
Replaces the two `M`-amplified statistical hops in `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le`
with `impl_game1c_to_game1d_tight_prob_le` and `impl_compDiag_to_compRecorded_tight_prob_le`
(paying `4 * εBadKey` instead of `3 * εBadKey`), keeping the same game chain and assumptions.
Named assumptions: `hspreadUnpub`, `hspread` (on `admissiblePk`), `hbadKey`, key-averaged `hdfr`,
and `hfresh`. -/
theorem honest_implicit_hq_tight_ind_cca2_u12_prob_le
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    {admissiblePk : T.Pk → Prop}
    {εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg admissiblePk εSpread)
    (hbadKey : badPublishedKeyProb cfg admissiblePk ≤ εBadKey)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqTightPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh +
      implicitHqTightPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : DecidableEq T.CtHash := T.decEqCtHash
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Fintype T.FoRand := T.fintypeFoRand
  let _ : DecidableEq T.Ct := T.decEqCt
  have hbit : ∀ b : Bool,
      |probHonestGame0 cfg A b - probImplG4Mlwr cfg A br.encodePk br.encodeCt b| ≤
        implicitHqTightPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh := fun b => by
    have h0_1a : |probHonestGame0 cfg A b - probImplG1a cfg A b| ≤
        2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
          ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := impl_game0_to_game1a_prob_le cfg A b
    have h1a_1b := impl_game1a_to_game1b_prob_le cfg A b hspreadUnpub
    have h1b_1c : probImplG1b cfg A b = probImplG1c cfg A b := impl_game1b_to_game1c_eq cfg A b
    have h1c_1d := impl_game1c_to_game1d_tight_prob_le cfg A b
    have h1d_1e := impl_game1d_to_game1e_prob_le cfg A b hspread hbadKey
    have h1e_1e' := impl_game1e_to_noXStar_prob_le cfg A b hspread hbadKey
    have h1e'_real := probImplG1eNoXStar_eq_compReal cfg A b
    have hreal_diag := impl_compReal_to_compDiag_prob_le cfg A b hspread hbadKey
    have hdiag_rec := impl_compDiag_to_compRecorded_tight_prob_le cfg A b hspread hbadKey hdfr
    have hrec_2b := impl_compRecorded_to_game2b_ow_le cfg br A b
    have h2b_2d := impl_game2b_to_game2d_prob_le cfg A b hfresh
    have h2d_3 := impl_game2d_to_game3_intCtxt_le cfg A b
    have h3_eq := probImplG3_eq_game3Gen cfg br A b
    have h3_gs := impl_hop3_genSecret_prob_le cfg br.pke br.genMat br.genSecret br.encodePk
      br.encodeCt A b
    have h3_4 := impl_hop34_mlwr_prob_le cfg br.pke br.genMat br.encodePk br.encodeCt A b
    rw [← h1b_1c] at h1c_1d
    rw [← h1e'_real] at hreal_diag
    rw [← h3_eq] at h3_gs
    unfold implicitHqTightPerBitBound
    linarith [
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1a cfg A b) (probImplG1b cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1b cfg A b) (probImplG1d cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1d cfg A b) (probImplG1e cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1e cfg A b) (probImplG1eNoXStar cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1eNoXStar cfg A b) (probImplCompDiag cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplCompDiag cfg A b) (probImplCompRecorded cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplCompRecorded cfg A b) (probImplG2b cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG2b cfg A b) (probImplG2dClean cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG2dClean cfg A b) (probImplG3 cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG3 cfg A b)
        (probImplG3Mlwr cfg br.pke br.genMat br.encodePk br.encodeCt A b),
      abs_sub_le (probHonestGame0 cfg A b)
        (probImplG3Mlwr cfg br.pke br.genMat br.encodePk br.encodeCt A b)
        (probImplG4Mlwr cfg A br.encodePk br.encodeCt b)]
  have h4 : |probImplG4Mlwr cfg A br.encodePk br.encodeCt false -
        probImplG4Mlwr cfg A br.encodePk br.encodeCt true| ≤
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
    rw [← impl_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A false,
      ← impl_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A true]
    exact aead_false_sub_true_toReal_le ⟨cfg.alg.aeadEncrypt⟩ _
  have t2 := abs_sub_le (probHonestGame0 cfg A false)
    (probImplG4Mlwr cfg A br.encodePk br.encodeCt true) (probHonestGame0 cfg A true)
  rw [abs_sub_comm (probImplG4Mlwr cfg A br.encodePk br.encodeCt true)] at t2
  linarith [hbit false, hbit true, h4,
    abs_sub_le (probHonestGame0 cfg A false)
      (probImplG4Mlwr cfg A br.encodePk br.encodeCt false)
      (probImplG4Mlwr cfg A br.encodePk br.encodeCt true)]

end TightCapstone

/-! ## Concrete statistical subtotal arithmetic theorems -/

section StatArith

/-- Wave 11 per-bit statistical subtotal formula of `implicitHqGoodCoinsPerBitBound`, substituting
`εSpreadUnpub := εSpread` (`2^-γ`), `q_FO = q_ss = q_ct = q_pk = q_div = q_fb = q_KDF = q`, and
`pkeChallengeDfr ≤ δ`. Excludes `6 * εBadKey` (two-bit), `2 * qD * εBadSingle` (when `εSpreadUnpub`
carries a bad-matrix tail), `2 * qD * εFresh`, and computational terms. -/
noncomputable def implicitHqGoodCoinsStatSubtotal (M m γ q qD : ℕ) (δ : ℝ) : ℝ :=
  let εSpread : ℝ := 1 / (2 ^ γ : ℝ)
  let Qct : ℕ := q + 2 * (M + 1) * q
  (2 * ((q : ℝ) + (q : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ)) +
    (qD : ℝ) * (2 * (M : ℝ) / (2 ^ m : ℝ) +
      2 * ((q : ℝ) + (q : ℝ)) / Real.sqrt (2 ^ m : ℝ) + εSpread) +
    (δ + 16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) +
      144 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ)) +
    (δ + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread) +
    ((qD : ℝ) * εSpread) +
    (2 * (qD : ℝ) * Real.sqrt (2 * εSpread)) +
    (δ + 48 * (M : ℝ) * ((q + q : ℕ) : ℝ) ^ 2 * δ) +
    (2 * (qD : ℝ) / (2 ^ m : ℝ) + 10 * (q : ℝ) / Real.sqrt (2 ^ m : ℝ))

/-- Tightened per-bit statistical subtotal formula of `implicitHqTightPerBitBound`, substituting
`εSpreadUnpub := εSpread` (`2^-γ`), `q_FO = q_ss = q_ct = q_pk = q_div = q_fb = q_KDF = q`, and
`pkeChallengeDfr ≤ δ`. Excludes `8 * εBadKey` (two-bit), `2 * qD * εBadSingle` (when `εSpreadUnpub`
carries a bad-matrix tail), `2 * qD * εFresh`, and computational terms
(`2 * (q_FO + q_ss) * √Adv_OW`, sampler, and MLWR terms). -/
noncomputable def implicitHqTightStatSubtotal (M m γ q qD : ℕ) (δ : ℝ) : ℝ :=
  let εSpread : ℝ := 1 / (2 ^ γ : ℝ)
  (2 * ((q : ℝ) + (q : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ)) +
    (qD : ℝ) * (2 * (M : ℝ) / (2 ^ m : ℝ) +
      2 * ((q : ℝ) + (q : ℝ)) / Real.sqrt (2 ^ m : ℝ) + εSpread) +
    (δ + 32 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) +
      288 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ) +
      64 * ((M + 1 : ℕ) : ℝ) * (q : ℝ) ^ 2 / (2 ^ m : ℝ)) +
    (δ + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread) +
    ((qD : ℝ) * εSpread) +
    (2 * (qD : ℝ) * Real.sqrt (2 * εSpread)) +
    (δ + 48 * (q : ℝ) ^ 2 * δ +
      16 * (q : ℝ) * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) +
      16 * (q : ℝ) * Real.sqrt (2 * (M : ℝ) * εSpread) +
      16 * Real.sqrt 2 * (q : ℝ) * Real.sqrt ((q : ℝ) / (2 ^ m : ℝ))) +
    (2 * (qD : ℝ) / (2 ^ m : ℝ) + 10 * (q : ℝ) / Real.sqrt (2 ^ m : ℝ))

private lemma sqrt_two_pow_256 : Real.sqrt (2 ^ 256 : ℝ) = (2 ^ 128 : ℝ) := by
  rw [show (2 ^ 256 : ℝ) = (2 ^ 128 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_two_mul_inv_255 : Real.sqrt (2 * (1 / (2 ^ 255 : ℝ))) = 1 / (2 ^ 127 : ℝ) := by
  rw [show 2 * (1 / (2 ^ 255 : ℝ)) = (1 / (2 ^ 127 : ℝ)) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 2) : Real.sqrt a ≤ b :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hb)

private lemma sqrt_two_mul_inv_242_le : Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) ≤ 1 / (2 ^ 120 : ℝ) :=
  sqrt_le_of_sq_le (by norm_num) (by norm_num)

private lemma sqrt_two_mul_M1_256_le :
    Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) ≤ 1 / (2 ^ 117 : ℝ) :=
  sqrt_le_of_sq_le (by norm_num) (by norm_num)

private lemma sqrt_two_mul_M_inv_255_le :
    Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) ≤ 1 / (2 ^ 117 : ℝ) :=
  sqrt_le_of_sq_le (by norm_num) (by norm_num)

private lemma sqrt_two_mul_M_inv_242_le :
    Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) ≤ 1 / (2 ^ 110 : ℝ) :=
  sqrt_le_of_sq_le (by norm_num) (by norm_num)

/-- **Wave 11 Kopis-768 statistical subtotal arithmetic.** Formula evaluation of
`implicitHqGoodCoinsStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 255, δ = 2^-136`: `< 2^-11` at `(2^48, 2^32)` and `> 2^20 > 1` at `(2^64, 2^40)`. -/
theorem xiphos768_implicit_hq_goodCoins_wave11_stat_arith :
    2 * implicitHqGoodCoinsStatSubtotal (10 ^ 6) 256 255 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 136 : ℝ)) <
      1 / (2 ^ 11 : ℝ) ∧
    (2 ^ 20 : ℝ) <
      2 * implicitHqGoodCoinsStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 136 : ℝ)) := by
  unfold implicitHqGoodCoinsStatSubtotal
  simp only [sqrt_two_pow_256, sqrt_two_mul_inv_255]
  constructor <;> norm_num

/-- **Wave 11 Kopis-1024 statistical subtotal arithmetic.** Formula evaluation of
`implicitHqGoodCoinsStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 255, δ = 2^-165`: `< 2^-40` at `(2^48, 2^32)` and `> 2^3 > 1` at `(2^64, 2^40)`. -/
theorem xiphos1024_implicit_hq_goodCoins_wave11_stat_arith :
    2 * implicitHqGoodCoinsStatSubtotal (10 ^ 6) 256 255 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 165 : ℝ)) <
      1 / (2 ^ 40 : ℝ) ∧
    (2 ^ 3 : ℝ) <
      2 * implicitHqGoodCoinsStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 165 : ℝ)) := by
  unfold implicitHqGoodCoinsStatSubtotal
  simp only [sqrt_two_pow_256, sqrt_two_mul_inv_255]
  constructor <;> norm_num

/-- **Tightened Kopis-768 statistical subtotal arithmetic.** Formula evaluation of
`implicitHqTightStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 255`: at `δ = 2^-136`, `< 2^-33` at `(2^48, 2^32)`, `< 2^-1` (`< 1`) at `(2^64, 2^40)`, and
`> 1` at `(2^65, 2^40)`; at conditional single-key `δ = 2^-131`, `< 1` at `(2^62, 2^40)` and `> 1`
at `(2^63, 2^40)` and `(2^64, 2^40)`. -/
theorem xiphos768_implicit_hq_tight_stat_arith :
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 136 : ℝ)) <
      1 / (2 ^ 33 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 136 : ℝ)) <
      1 / (2 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 65) (2 ^ 40) (1 / (2 ^ 136 : ℝ)) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 62) (2 ^ 40) (1 / (2 ^ 131 : ℝ)) <
      (1 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 63) (2 ^ 40) (1 / (2 ^ 131 : ℝ)) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 131 : ℝ)) := by
  have hs_M1 : Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) ≤ 1 / (2 ^ 117 : ℝ) :=
    sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_M : Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) ≤ 1 / (2 ^ 117 : ℝ) :=
    sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_2 : Real.sqrt 2 ≤ 2 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_q48 : Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 104 : ℝ) := by
    rw [show (2 ^ 48 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 104 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q62 : Real.sqrt ((2 ^ 62 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 97 : ℝ) := by
    rw [show (2 ^ 62 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 97 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q64 : Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 96 : ℝ) := by
    rw [show (2 ^ 64 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 96 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h_err : ∀ (q : ℝ), 0 ≤ q →
      16 * q * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * q * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) ≤
      32 * q / (2 ^ 117 : ℝ) := fun q hq => by
    have h1 := mul_le_mul_of_nonneg_left hs_M1 (by linarith : 0 ≤ 16 * q)
    have h2 := mul_le_mul_of_nonneg_left hs_M (by linarith : 0 ≤ 16 * q)
    linarith
  unfold implicitHqTightStatSubtotal
  simp only [sqrt_two_pow_256, sqrt_two_mul_inv_255, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := h_err (2 ^ 48) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 136 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 136 : ℝ)) + 32 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 33 : ℝ))]
  · have he := h_err (2 ^ 64) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ) := by rw [hs_q64]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + 32 * (2 ^ 64 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 64 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 136 : ℝ) + 48 * (2 ^ 64 : ℝ) ^ 2 * (1 / (2 ^ 136 : ℝ)) + 32 * (2 ^ 64 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 64 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 : ℝ))]
  · have hnn : 0 ≤ 16 * (2 ^ 65 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 65 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 65 : ℝ) * Real.sqrt ((2 ^ 65 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have he := h_err (2 ^ 62) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 62 : ℝ) * Real.sqrt ((2 ^ 62 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 62 : ℝ) / (2 ^ 97 : ℝ) := by rw [hs_q62]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 62 : ℝ) + (2 ^ 62 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 62 : ℝ) + (2 ^ 62 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 131 : ℝ) + 32 * (2 ^ 62 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 62 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 131 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 131 : ℝ) + 48 * (2 ^ 62 : ℝ) ^ 2 * (1 / (2 ^ 131 : ℝ)) + 32 * (2 ^ 62 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 62 : ℝ) / (2 ^ 97 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 62 : ℝ) / (2 ^ 128 : ℝ))) < (1 : ℝ))]
  · have hnn : 0 ≤ 16 * (2 ^ 63 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 63 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 63 : ℝ) * Real.sqrt ((2 ^ 63 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have hnn : 0 ≤ 16 * (2 ^ 64 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 64 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith

/-- **Tightened Kopis-1024 statistical subtotal arithmetic.** Formula evaluation of
`implicitHqTightStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 255`: at `δ = 2^-165`, `< 2^-44` at `(2^48, 2^32)`, `< 2^-20` at `(2^64, 2^40)`, `< 1` at
`(2^79, 2^40)`, and `> 1` at `(2^80, 2^40)`; at conditional single-key `δ = 2^-159`, `< 2^-20` at
`(2^64, 2^40)`, `< 1` at `(2^76, 2^40)`, and `> 1` at `(2^77, 2^40)`. -/
theorem xiphos1024_implicit_hq_tight_stat_arith :
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 165 : ℝ)) <
      1 / (2 ^ 44 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 165 : ℝ)) <
      1 / (2 ^ 20 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 79) (2 ^ 40) (1 / (2 ^ 165 : ℝ)) <
      (1 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 80) (2 ^ 40) (1 / (2 ^ 165 : ℝ)) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 159 : ℝ)) <
      1 / (2 ^ 20 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 76) (2 ^ 40) (1 / (2 ^ 159 : ℝ)) <
      (1 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 77) (2 ^ 40) (1 / (2 ^ 159 : ℝ)) := by
  have hs_M1 : Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) ≤ 1 / (2 ^ 117 : ℝ) :=
    sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_M : Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) ≤ 1 / (2 ^ 117 : ℝ) :=
    sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_2 : Real.sqrt 2 ≤ 2 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_q48 : Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 104 : ℝ) := by
    rw [show (2 ^ 48 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 104 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q64 : Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 96 : ℝ) := by
    rw [show (2 ^ 64 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 96 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q76 : Real.sqrt ((2 ^ 76 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 90 : ℝ) := by
    rw [show (2 ^ 76 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 90 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hq79 : Real.sqrt 2 * Real.sqrt ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ)) ≤ 1 / (2 ^ 87 : ℝ) := by
    have hsq : (Real.sqrt 2 * Real.sqrt ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ))) ^ 2 ≤
        (1 / (2 ^ 87 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ)))]
  have h_err : ∀ (q : ℝ), 0 ≤ q →
      16 * q * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * q * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) ≤
      32 * q / (2 ^ 117 : ℝ) := fun q hq => by
    have h1 := mul_le_mul_of_nonneg_left hs_M1 (by linarith : 0 ≤ 16 * q)
    have h2 := mul_le_mul_of_nonneg_left hs_M (by linarith : 0 ≤ 16 * q)
    linarith
  unfold implicitHqTightStatSubtotal
  simp only [sqrt_two_pow_256, sqrt_two_mul_inv_255, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := h_err (2 ^ 48) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 165 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 165 : ℝ)) + 32 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 44 : ℝ))]
  · have he := h_err (2 ^ 64) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ) := by rw [hs_q64]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 32 * (2 ^ 64 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 64 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 165 : ℝ) + 48 * (2 ^ 64 : ℝ) ^ 2 * (1 / (2 ^ 165 : ℝ)) + 32 * (2 ^ 64 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 64 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 20 : ℝ))]
  · have he := h_err (2 ^ 79) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 79 : ℝ) * Real.sqrt ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ)) ≤
        16 * (2 ^ 79 : ℝ) / (2 ^ 87 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq79 (by norm_num : (0 : ℝ) ≤ 16 * (2 ^ 79 : ℝ))
      linarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 79 : ℝ) + (2 ^ 79 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 79 : ℝ) + (2 ^ 79 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 32 * (2 ^ 79 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 79 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 165 : ℝ) + 48 * (2 ^ 79 : ℝ) ^ 2 * (1 / (2 ^ 165 : ℝ)) + 32 * (2 ^ 79 : ℝ) / (2 ^ 117 : ℝ) +
        16 * (2 ^ 79 : ℝ) / (2 ^ 87 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 79 : ℝ) / (2 ^ 128 : ℝ))) < (1 : ℝ))]
  · have hnn : 0 ≤ 16 * (2 ^ 80 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 80 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 80 : ℝ) * Real.sqrt ((2 ^ 80 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have he := h_err (2 ^ 64) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ) := by rw [hs_q64]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 159 : ℝ) + 32 * (2 ^ 64 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 64 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 159 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 159 : ℝ) + 48 * (2 ^ 64 : ℝ) ^ 2 * (1 / (2 ^ 159 : ℝ)) + 32 * (2 ^ 64 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 64 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 20 : ℝ))]
  · have he := h_err (2 ^ 76) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 76 : ℝ) * Real.sqrt ((2 ^ 76 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 76 : ℝ) / (2 ^ 90 : ℝ) := by rw [hs_q76]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 76 : ℝ) + (2 ^ 76 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 76 : ℝ) + (2 ^ 76 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 159 : ℝ) + 32 * (2 ^ 76 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 76 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 159 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 159 : ℝ) + 48 * (2 ^ 76 : ℝ) ^ 2 * (1 / (2 ^ 159 : ℝ)) + 32 * (2 ^ 76 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 76 : ℝ) / (2 ^ 90 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 76 : ℝ) / (2 ^ 128 : ℝ))) < (1 : ℝ))]
  · have hnn : 0 ≤ 16 * (2 ^ 77 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 77 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 77 : ℝ) * Real.sqrt ((2 ^ 77 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith

/-- **Tightened Kopis-768 `M`-union statistical subtotal arithmetic.** Formula evaluation of
`implicitHqTightStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 255, δ = 2^-116`: `< 2^-13` at `(2^48, 2^32)`, `< 2^-1` (`< 1`) at `(2^54, 2^32)` and
`(2^54, 2^40)`, `> 1` at `(2^55, 2^32)` and `(2^55, 2^40)`, and `> 2^18 > 1` at `(2^64, 2^40)`. -/
theorem xiphos768_implicit_hq_tight_munion_stat_arith :
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 116 : ℝ)) <
      1 / (2 ^ 13 : ℝ) ∧
    (2 ^ 18 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 116 : ℝ)) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 54) (2 ^ 32) (1 / (2 ^ 116 : ℝ)) <
      1 / (2 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 54) (2 ^ 40) (1 / (2 ^ 116 : ℝ)) <
      1 / (2 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 55) (2 ^ 32) (1 / (2 ^ 116 : ℝ)) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 55) (2 ^ 40) (1 / (2 ^ 116 : ℝ)) := by
  have hs_2 : Real.sqrt 2 ≤ 2 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_q48 : Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 104 : ℝ) := by
    rw [show (2 ^ 48 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 104 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q54 : Real.sqrt ((2 ^ 54 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 101 : ℝ) := by
    rw [show (2 ^ 54 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 101 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h_err : ∀ (q : ℝ), 0 ≤ q →
      16 * q * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * q * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) ≤
      32 * q / (2 ^ 117 : ℝ) := fun q hq => by
    have h1 := mul_le_mul_of_nonneg_left sqrt_two_mul_M1_256_le (by linarith : 0 ≤ 16 * q)
    have h2 := mul_le_mul_of_nonneg_left sqrt_two_mul_M_inv_255_le (by linarith : 0 ≤ 16 * q)
    linarith
  unfold implicitHqTightStatSubtotal
  simp only [sqrt_two_pow_256, sqrt_two_mul_inv_255, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := h_err (2 ^ 48) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 116 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 116 : ℝ)) + 32 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 13 : ℝ))]
  · have hnn : 0 ≤ 16 * (2 ^ 64 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 64 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have he := h_err (2 ^ 54) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 54 : ℝ) * Real.sqrt ((2 ^ 54 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ) := by rw [hs_q54]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 32 * (2 ^ 54 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 54 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 116 : ℝ) + 48 * (2 ^ 54 : ℝ) ^ 2 * (1 / (2 ^ 116 : ℝ)) + 32 * (2 ^ 54 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 54 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 : ℝ))]
  · have he := h_err (2 ^ 54) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 54 : ℝ) * Real.sqrt ((2 ^ 54 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ) := by rw [hs_q54]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 32 * (2 ^ 54 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 54 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 116 : ℝ) + 48 * (2 ^ 54 : ℝ) ^ 2 * (1 / (2 ^ 116 : ℝ)) + 32 * (2 ^ 54 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 54 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 : ℝ))]
  · have hnn : 0 ≤ 16 * (2 ^ 55 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 55 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 55 : ℝ) * Real.sqrt ((2 ^ 55 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have hnn : 0 ≤ 16 * (2 ^ 55 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 55 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 55 : ℝ) * Real.sqrt ((2 ^ 55 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith

/-- **Tightened Kopis-1024 `M`-union statistical subtotal arithmetic.** Formula evaluation of
`implicitHqTightStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 255, δ = 2^-145`: `< 2^-42` at `(2^48, 2^32)`, `< 2^-10` at `(2^64, 2^40)`, `< 1` at
`(2^69, 2^40)`, and `> 1` at `(2^70, 2^40)`. -/
theorem xiphos1024_implicit_hq_tight_munion_stat_arith :
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 145 : ℝ)) <
      1 / (2 ^ 42 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 145 : ℝ)) <
      1 / (2 ^ 10 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 69) (2 ^ 40) (1 / (2 ^ 145 : ℝ)) <
      (1 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 255 (2 ^ 70) (2 ^ 40) (1 / (2 ^ 145 : ℝ)) := by
  have hs_2 : Real.sqrt 2 ≤ 2 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_q48 : Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 104 : ℝ) := by
    rw [show (2 ^ 48 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 104 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q64 : Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 96 : ℝ) := by
    rw [show (2 ^ 64 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 96 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hq69 : Real.sqrt 2 * Real.sqrt ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ)) ≤ 1 / (2 ^ 92 : ℝ) := by
    have hsq : (Real.sqrt 2 * Real.sqrt ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ))) ^ 2 ≤
        (1 / (2 ^ 92 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ)))]
  have h_err : ∀ (q : ℝ), 0 ≤ q →
      16 * q * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * q * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) ≤
      32 * q / (2 ^ 117 : ℝ) := fun q hq => by
    have h1 := mul_le_mul_of_nonneg_left sqrt_two_mul_M1_256_le (by linarith : 0 ≤ 16 * q)
    have h2 := mul_le_mul_of_nonneg_left sqrt_two_mul_M_inv_255_le (by linarith : 0 ≤ 16 * q)
    linarith
  unfold implicitHqTightStatSubtotal
  simp only [sqrt_two_pow_256, sqrt_two_mul_inv_255, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he := h_err (2 ^ 48) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 145 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 145 : ℝ)) + 32 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 42 : ℝ))]
  · have he := h_err (2 ^ 64) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ) := by rw [hs_q64]; nlinarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 32 * (2 ^ 64 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 64 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 145 : ℝ) + 48 * (2 ^ 64 : ℝ) ^ 2 * (1 / (2 ^ 145 : ℝ)) + 32 * (2 ^ 64 : ℝ) / (2 ^ 117 : ℝ) +
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 64 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 10 : ℝ))]
  · have he := h_err (2 ^ 69) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 69 : ℝ) * Real.sqrt ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ)) ≤
        16 * (2 ^ 69 : ℝ) / (2 ^ 92 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq69 (by norm_num : (0 : ℝ) ≤ 16 * (2 ^ 69 : ℝ))
      linarith
    linarith [he, hq, (by norm_num : 2 * (2 * ((2 ^ 69 : ℝ) + (2 ^ 69 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 69 : ℝ) + (2 ^ 69 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 255 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 32 * (2 ^ 69 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 69 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 255 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) * (1 / (2 ^ 127 : ℝ))) +
      (1 / (2 ^ 145 : ℝ) + 48 * (2 ^ 69 : ℝ) ^ 2 * (1 / (2 ^ 145 : ℝ)) + 32 * (2 ^ 69 : ℝ) / (2 ^ 117 : ℝ) +
        16 * (2 ^ 69 : ℝ) / (2 ^ 92 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 69 : ℝ) / (2 ^ 128 : ℝ))) < (1 : ℝ))]
  · have hnn : 0 ≤ 16 * (2 ^ 70 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 70 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 255 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 70 : ℝ) * Real.sqrt ((2 ^ 70 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith

/-- **Tightened Kopis-768 statistical subtotal arithmetic at `γ = 242`.** Formula evaluation of
`implicitHqTightStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 242` (matching `εSam ≤ 2^-243`): single-key `δ = 2^-136` clears `< 2^-33` at `(2^48, 2^32)`,
`< 2^-1` (`< 1`) at `(2^64, 2^40)`, and exceeds `1` at `(2^65, 2^40)`; `M`-union `δ = 2^-116`
clears `< 2^-13` at `(2^48, 2^32)`, `< 2^-1` at `(2^54, 2^32)` and `(2^54, 2^40)`, and exceeds `1`
at `(2^55, 2^40)` and `2^18` at `(2^64, 2^40)`. -/
theorem xiphos768_implicit_hq_tight_stat_arith_g242 :
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 136 : ℝ)) <
      1 / (2 ^ 33 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 136 : ℝ)) <
      1 / (2 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 65) (2 ^ 40) (1 / (2 ^ 136 : ℝ)) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 116 : ℝ)) <
      1 / (2 ^ 13 : ℝ) ∧
    (2 ^ 18 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 116 : ℝ)) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 54) (2 ^ 32) (1 / (2 ^ 116 : ℝ)) <
      1 / (2 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 54) (2 ^ 40) (1 / (2 ^ 116 : ℝ)) <
      1 / (2 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 55) (2 ^ 40) (1 / (2 ^ 116 : ℝ)) := by
  have hs_2 : Real.sqrt 2 ≤ 2 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_q48 : Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 104 : ℝ) := by
    rw [show (2 ^ 48 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 104 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q54 : Real.sqrt ((2 ^ 54 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 101 : ℝ) := by
    rw [show (2 ^ 54 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 101 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q64 : Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 96 : ℝ) := by
    rw [show (2 ^ 64 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 96 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h_err : ∀ (q : ℝ), 0 ≤ q →
      16 * q * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * q * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) ≤
      16 * q / (2 ^ 117 : ℝ) + 16 * q / (2 ^ 110 : ℝ) := fun q hq => by
    have h1 := mul_le_mul_of_nonneg_left sqrt_two_mul_M1_256_le (by linarith : 0 ≤ 16 * q)
    have h2 := mul_le_mul_of_nonneg_left sqrt_two_mul_M_inv_242_le (by linarith : 0 ≤ 16 * q)
    linarith
  have h_d242 : ∀ (qD : ℝ), 0 ≤ qD →
      2 * qD * Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) ≤ 2 * qD / (2 ^ 120 : ℝ) := fun qD hqD => by
    have h1 := mul_le_mul_of_nonneg_left sqrt_two_mul_inv_242_le (by linarith : 0 ≤ 2 * qD)
    linarith
  unfold implicitHqTightStatSubtotal
  simp only [sqrt_two_pow_256, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := h_err (2 ^ 48) (by norm_num)
    have hd := h_d242 (2 ^ 32) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 136 : ℝ)) +
        16 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 48 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 33 : ℝ))]
  · have he := h_err (2 ^ 64) (by norm_num)
    have hd := h_d242 (2 ^ 40) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ) := by rw [hs_q64]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + 32 * (2 ^ 64 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 64 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 136 : ℝ) + 48 * (2 ^ 64 : ℝ) ^ 2 * (1 / (2 ^ 136 : ℝ)) +
        16 * (2 ^ 64 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 64 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 64 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 : ℝ))]
  · have hnn : 0 ≤ 2 * (2 ^ 40 : ℝ) * Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) +
        16 * (2 ^ 65 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 65 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 65 : ℝ) * Real.sqrt ((2 ^ 65 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have he := h_err (2 ^ 48) (by norm_num)
    have hd := h_d242 (2 ^ 32) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 116 : ℝ)) +
        16 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 48 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 13 : ℝ))]
  · have hnn : 0 ≤ 2 * (2 ^ 40 : ℝ) * Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) +
        16 * (2 ^ 64 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 64 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have he := h_err (2 ^ 54) (by norm_num)
    have hd := h_d242 (2 ^ 32) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 54 : ℝ) * Real.sqrt ((2 ^ 54 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ) := by rw [hs_q54]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 32 * (2 ^ 54 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 54 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 48 * (2 ^ 54 : ℝ) ^ 2 * (1 / (2 ^ 116 : ℝ)) +
        16 * (2 ^ 54 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 54 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 54 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 : ℝ))]
  · have he := h_err (2 ^ 54) (by norm_num)
    have hd := h_d242 (2 ^ 40) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 54 : ℝ) * Real.sqrt ((2 ^ 54 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ) := by rw [hs_q54]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 54 : ℝ) + (2 ^ 54 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 32 * (2 ^ 54 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 54 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 116 : ℝ) + 48 * (2 ^ 54 : ℝ) ^ 2 * (1 / (2 ^ 116 : ℝ)) +
        16 * (2 ^ 54 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 54 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 54 : ℝ) / (2 ^ 101 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 54 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 : ℝ))]
  · have hnn : 0 ≤ 2 * (2 ^ 40 : ℝ) * Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) +
        16 * (2 ^ 55 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 55 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 55 : ℝ) * Real.sqrt ((2 ^ 55 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith

/-- **Tightened Kopis-1024 statistical subtotal arithmetic at `γ = 242`.** Formula evaluation of
`implicitHqTightStatSubtotal` (see its docstring for excluded terms) at `M = 10^6, m = 256,
γ = 242` (matching `εSam ≤ 2^-243`): single-key `δ = 2^-165` clears `< 2^-44` at `(2^48, 2^32)`,
`< 2^-20` at `(2^64, 2^40)`, `< 1` at `(2^79, 2^40)`, and exceeds `1` at `(2^80, 2^40)`; `M`-union
`δ = 2^-145` clears `< 2^-42` at `(2^48, 2^32)`, `< 2^-10` at `(2^64, 2^40)`, `< 1` at
`(2^69, 2^40)`, and exceeds `1` at `(2^70, 2^40)`. -/
theorem xiphos1024_implicit_hq_tight_stat_arith_g242 :
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 165 : ℝ)) <
      1 / (2 ^ 44 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 165 : ℝ)) <
      1 / (2 ^ 20 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 79) (2 ^ 40) (1 / (2 ^ 165 : ℝ)) <
      (1 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 80) (2 ^ 40) (1 / (2 ^ 165 : ℝ)) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 48) (2 ^ 32) (1 / (2 ^ 145 : ℝ)) <
      1 / (2 ^ 42 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 64) (2 ^ 40) (1 / (2 ^ 145 : ℝ)) <
      1 / (2 ^ 10 : ℝ) ∧
    2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 69) (2 ^ 40) (1 / (2 ^ 145 : ℝ)) <
      (1 : ℝ) ∧
    (1 : ℝ) <
      2 * implicitHqTightStatSubtotal (10 ^ 6) 256 242 (2 ^ 70) (2 ^ 40) (1 / (2 ^ 145 : ℝ)) := by
  have hs_2 : Real.sqrt 2 ≤ 2 := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have hs_q48 : Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 104 : ℝ) := by
    rw [show (2 ^ 48 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 104 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_q64 : Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) = 1 / (2 ^ 96 : ℝ) := by
    rw [show (2 ^ 64 : ℝ) / (2 ^ 256 : ℝ) = (1 / (2 ^ 96 : ℝ)) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hq69 : Real.sqrt 2 * Real.sqrt ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ)) ≤ 1 / (2 ^ 92 : ℝ) := by
    have hsq : (Real.sqrt 2 * Real.sqrt ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ))) ^ 2 ≤
        (1 / (2 ^ 92 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ)))]
  have hq79 : Real.sqrt 2 * Real.sqrt ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ)) ≤ 1 / (2 ^ 87 : ℝ) := by
    have hsq : (Real.sqrt 2 * Real.sqrt ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ))) ^ 2 ≤
        (1 / (2 ^ 87 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ)))]
  have h_err : ∀ (q : ℝ), 0 ≤ q →
      16 * q * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * q * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) ≤
      16 * q / (2 ^ 117 : ℝ) + 16 * q / (2 ^ 110 : ℝ) := fun q hq => by
    have h1 := mul_le_mul_of_nonneg_left sqrt_two_mul_M1_256_le (by linarith : 0 ≤ 16 * q)
    have h2 := mul_le_mul_of_nonneg_left sqrt_two_mul_M_inv_242_le (by linarith : 0 ≤ 16 * q)
    linarith
  have h_d242 : ∀ (qD : ℝ), 0 ≤ qD →
      2 * qD * Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) ≤ 2 * qD / (2 ^ 120 : ℝ) := fun qD hqD => by
    have h1 := mul_le_mul_of_nonneg_left sqrt_two_mul_inv_242_le (by linarith : 0 ≤ 2 * qD)
    linarith
  unfold implicitHqTightStatSubtotal
  simp only [sqrt_two_pow_256, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := h_err (2 ^ 48) (by norm_num)
    have hd := h_d242 (2 ^ 32) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 165 : ℝ)) +
        16 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 48 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 44 : ℝ))]
  · have he := h_err (2 ^ 64) (by norm_num)
    have hd := h_d242 (2 ^ 40) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ) := by rw [hs_q64]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 32 * (2 ^ 64 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 64 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 48 * (2 ^ 64 : ℝ) ^ 2 * (1 / (2 ^ 165 : ℝ)) +
        16 * (2 ^ 64 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 64 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 64 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 20 : ℝ))]
  · have he := h_err (2 ^ 79) (by norm_num)
    have hd := h_d242 (2 ^ 40) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 79 : ℝ) * Real.sqrt ((2 ^ 79 : ℝ) / (2 ^ 256 : ℝ)) ≤
        16 * (2 ^ 79 : ℝ) / (2 ^ 87 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq79 (by norm_num : (0 : ℝ) ≤ 16 * (2 ^ 79 : ℝ))
      linarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 79 : ℝ) + (2 ^ 79 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 79 : ℝ) + (2 ^ 79 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 32 * (2 ^ 79 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 79 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 165 : ℝ) + 48 * (2 ^ 79 : ℝ) ^ 2 * (1 / (2 ^ 165 : ℝ)) +
        16 * (2 ^ 79 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 79 : ℝ) / (2 ^ 110 : ℝ) +
        16 * (2 ^ 79 : ℝ) / (2 ^ 87 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 79 : ℝ) / (2 ^ 128 : ℝ))) < (1 : ℝ))]
  · have hnn : 0 ≤ 2 * (2 ^ 40 : ℝ) * Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) +
        16 * (2 ^ 80 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 80 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 80 : ℝ) * Real.sqrt ((2 ^ 80 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith
  · have he := h_err (2 ^ 48) (by norm_num)
    have hd := h_d242 (2 ^ 32) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 48 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ) := by rw [hs_q48]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 32 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 48 : ℝ) + (2 ^ 48 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 32 * (2 ^ 48 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 32 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 48 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 32 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 48 * (2 ^ 48 : ℝ) ^ 2 * (1 / (2 ^ 145 : ℝ)) +
        16 * (2 ^ 48 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 48 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 48 : ℝ) / (2 ^ 104 : ℝ)) +
      (2 * (2 ^ 32 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 48 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 42 : ℝ))]
  · have he := h_err (2 ^ 64) (by norm_num)
    have hd := h_d242 (2 ^ 40) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 64 : ℝ) / (2 ^ 256 : ℝ)) ≤
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ) := by rw [hs_q64]; nlinarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 64 : ℝ) + (2 ^ 64 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 32 * (2 ^ 64 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 64 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 48 * (2 ^ 64 : ℝ) ^ 2 * (1 / (2 ^ 145 : ℝ)) +
        16 * (2 ^ 64 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 64 : ℝ) / (2 ^ 110 : ℝ) +
        32 * (2 ^ 64 : ℝ) / (2 ^ 96 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 64 : ℝ) / (2 ^ 128 : ℝ))) < 1 / (2 ^ 10 : ℝ))]
  · have he := h_err (2 ^ 69) (by norm_num)
    have hd := h_d242 (2 ^ 40) (by norm_num)
    have hq : 16 * Real.sqrt 2 * (2 ^ 69 : ℝ) * Real.sqrt ((2 ^ 69 : ℝ) / (2 ^ 256 : ℝ)) ≤
        16 * (2 ^ 69 : ℝ) / (2 ^ 92 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq69 (by norm_num : (0 : ℝ) ≤ 16 * (2 ^ 69 : ℝ))
      linarith
    linarith [he, hd, hq, (by norm_num : 2 * (2 * ((2 ^ 69 : ℝ) + (2 ^ 69 : ℝ)) / (2 ^ 128 : ℝ) +
      (10 ^ 6 : ℝ) * ((10 ^ 6 : ℝ) - 1) / (2 ^ 256 : ℝ) +
      (2 ^ 40 : ℝ) * (2 * (10 ^ 6 : ℝ) / (2 ^ 256 : ℝ) + 2 * ((2 ^ 69 : ℝ) + (2 ^ 69 : ℝ)) / (2 ^ 128 : ℝ) + 1 / (2 ^ 242 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 32 * (2 ^ 69 : ℝ) ^ 3 / (2 ^ 256 : ℝ) + 288 * ((2 ^ 40 : ℝ) * ((10 ^ 6 : ℝ) + 1)) / (2 ^ 256 : ℝ) +
        64 * ((10 ^ 6 : ℝ) + 1) * (2 ^ 69 : ℝ) ^ 2 / (2 ^ 256 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + ((10 ^ 6 : ℝ) - 1) * (1 / (2 ^ 242 : ℝ)) + (2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      ((2 ^ 40 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 120 : ℝ)) +
      (1 / (2 ^ 145 : ℝ) + 48 * (2 ^ 69 : ℝ) ^ 2 * (1 / (2 ^ 145 : ℝ)) +
        16 * (2 ^ 69 : ℝ) / (2 ^ 117 : ℝ) + 16 * (2 ^ 69 : ℝ) / (2 ^ 110 : ℝ) +
        16 * (2 ^ 69 : ℝ) / (2 ^ 92 : ℝ)) +
      (2 * (2 ^ 40 : ℝ) / (2 ^ 256 : ℝ) + 10 * (2 ^ 69 : ℝ) / (2 ^ 128 : ℝ))) < (1 : ℝ))]
  · have hnn : 0 ≤ 2 * (2 ^ 40 : ℝ) * Real.sqrt (2 * (1 / (2 ^ 242 : ℝ))) +
        16 * (2 ^ 70 : ℝ) * Real.sqrt (2 * ((10 ^ 6 : ℝ) + 1) / (2 ^ 256 : ℝ)) +
        16 * (2 ^ 70 : ℝ) * Real.sqrt (2 * (10 ^ 6 : ℝ) * (1 / (2 ^ 242 : ℝ))) +
        16 * Real.sqrt 2 * (2 ^ 70 : ℝ) * Real.sqrt ((2 ^ 70 : ℝ) / (2 ^ 256 : ℝ)) := by positivity
    norm_num at hnn ⊢; linarith

end StatArith

end Xiphos.QROM
