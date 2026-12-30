module

public import Xiphos.QROM.InteractiveQROM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adaptive-Schedule Interactive QROM Simulation

Compiles adaptive-schedule interactive multi-oracle quantum adversaries — both
quantum-superposition schedules controlled on a selector register `Option ι` (`AdaptiveSchedQAlg`)
and classically-controlled dynamic schedules depending on the public view and transcript
(`ClassSchedQAlg`) — into fixed-schedule `InteractiveQAlg` adversaries with zero simulation error.

## Main results

* **Uniform-superposition no-op (`bitVecXorOracle_uniform_state_eq`,
  `multiXorOracle_uniform_state_eq`)**: preparing a throwaway answer register in the uniform
  superposition `|u_m⟩ = (2^m)^(-1/2) ∑_y |y⟩` makes an uncontrolled bitwise-XOR oracle act as
  exact identity while keeping the ancilla unentangled.
* **Exact fixed-schedule simulation (`adaptiveSched_sim_to_fixedSched_eq`,
  `classSched_sim_to_fixedSched_eq`)**: swapping each unselected oracle's answer register with its
  uniform ancilla turns one fixed round-robin pass over all distinct oracles into one adaptive
  superposition query across heterogeneous domains and output widths.
* **Explicit padding costs (`adaptiveSched_padded_query_counts`,
  `adaptiveSchedXiphos_padded_query_counts`)**: round budget `K r` compiles to `K r` round-robin
  passes, giving `∑ r, K r` calls per oracle and `7 * ∑ r, K r` total calls for Xiphos.
* **Xiphos specializations (`adaptiveSchedXiphos_sim_eq`, `classSchedXiphos_sim_eq`,
  `adaptiveSchedUnlink_seeded_prob_le`, `classSchedUnlink_seeded_prob_le`)**: lifts into
  `InteractiveXiphosQAdv` and `InteractiveUnlinkQAdv` and applies
  `xiphos_interactive_qrom_seeded_unlinkability_prob_le` directly.
* **Non-vacuity witnesses (`transcriptWitnessAdv`, `superposWitnessAdv`, `viewWitnessUnlinkAdv`)**:
  concrete adversaries whose oracle choice depends on the classical transcript (after reading an
  earlier oracle output), quantum superposition across `.H_pk` and `.H_FO`, and the unlinkability
  public view.

## Scope and padding cost

Simulating total round budget `K r` with a fixed schedule incurs `K r` calls per oracle
(`7 * K r` total across Xiphos's seven oracles) rather than separate per-oracle budgets `q_o`. In
`xiphos_interactive_qrom_seeded_unlinkability_prob_le` only `totalQueryCount sched .H_div = K 0`
enters the bound, so the `H_div` query factor is `1×` while total oracle calls are `7×`. This
module does not edit `InteractiveQROM.lean` or `LiveCapstone.lean`; feeding
`AdaptiveSchedXiphosQAdv.toInteractiveXiphosQAdv` into any fixed-schedule theorem replaces every
per-oracle count `q_o` with `∑ r, K r`. The simulator adds an `Option ι` selector register (for
`ClassSchedQAlg`), one backup answer register `(i : ι) → BitVec (outBits i)` initialized in a
product of uniform superpositions, and two controlled-swap involutions per padded oracle call.
-/

namespace Xiphos.QROM

open Finset Xiphos.Security
open scoped InnerProductSpace ENNReal

/-! ## Uniform-superposition eigenstate of bitwise-XOR oracles -/

/-- Normalized uniform superposition `|u_m⟩` over all `m`-bit strings `BitVec m`. -/
noncomputable def uniformBitVecState (m : ℕ) : QState (BitVec m) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (Fintype.card (BitVec m) : ℝ)) : ℂ)⁻¹

/-- Every basis coordinate of `uniformBitVecState m` has the same amplitude. -/
@[simp] theorem uniformBitVecState_apply (m : ℕ) (y : BitVec m) :
    uniformBitVecState m y = ((Real.sqrt (Fintype.card (BitVec m) : ℝ)) : ℂ)⁻¹ := rfl

/-- `uniformBitVecState m` has unit norm for every bit width `m`. -/
theorem norm_uniformBitVecState (m : ℕ) : ‖uniformBitVecState m‖ = 1 := by
  have hpos : (0 : ℝ) < Fintype.card (BitVec m) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0#m⟩)
  have hsq : ‖uniformBitVecState m‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq]
    simp only [uniformBitVecState_apply, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (uniformBitVecState m)]

/-- Tensor an `(x, z)` state with `uniformBitVecState m` on the oracle response register `y`. -/
noncomputable def prodWithUniform {X Z : Type*} (m : ℕ) (φ : QState (X × Z)) :
    QState (X × BitVec m × Z) :=
  WithLp.toLp 2 fun t => φ (t.1, t.2.2) * uniformBitVecState m t.2.1

/-- Evaluation rule for `prodWithUniform m φ` on a basis triple `(x, y, z)`. -/
@[simp] theorem prodWithUniform_apply {X Z : Type*} (m : ℕ) (φ : QState (X × Z))
    (x : X) (y : BitVec m) (z : Z) :
    prodWithUniform m φ (x, y, z) = φ (x, z) * uniformBitVecState m y := rfl

/-- **Uniform-superposition no-op for `bitVecXorOracle`.** Placing the response register in
`uniformBitVecState m` makes any uncontrolled `bitVecXorOracle H` act as exact identity. -/
theorem bitVecXorOracle_uniform_state_eq {X Z : Type*} {m : ℕ}
    (H : X → BitVec m) (φ : QState (X × Z)) :
    bitVecXorOracle H (prodWithUniform m φ) = prodWithUniform m φ := by
  ext ⟨x, y, z⟩
  simp

/-- **Uniform-superposition no-op for `multiXorOracle`.** Any state whose amplitudes are
independent of oracle `i`'s response register `(reg i).2` is fixed by `multiXorOracle i H_i`. -/
theorem multiXorOracle_uniform_state_eq {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) (H_i : dom i → BitVec (outBits i))
    (ψ : QState (MultiReg dom outBits W))
    (hconst : ∀ reg w y, ψ (Function.update reg i ((reg i).1, y), w) = ψ (reg, w)) :
    multiXorOracle i H_i ψ = ψ := by
  ext ⟨reg, w⟩
  exact hconst reg w ((reg i).2 ^^^ H_i (reg i).1)

/-- Workspace for fixed-schedule simulation: original workspace `W`, selector `Option ι`, and one
backup answer register `BitVec (outBits i)` per oracle `i : ι`. -/
abbrev SimW {ι : Type} (outBits : ι → ℕ) (W : Type) :=
  W × Option ι × ((i : ι) → BitVec (outBits i))

/-- Common amplitude of the uniform superposition over all backup answer registers. -/
noncomputable def unifAncillaAmp (ι : Type) [Fintype ι] [DecidableEq ι] (outBits : ι → ℕ) : ℂ :=
  ((Real.sqrt (Fintype.card ((i : ι) → BitVec (outBits i)) : ℝ)) : ℂ)⁻¹

/-- `unifAncillaAmp` factors as the product of single-register uniform amplitudes. -/
theorem unifAncillaAmp_eq_prod (ι : Type) [Fintype ι] [DecidableEq ι] (outBits : ι → ℕ) :
    unifAncillaAmp ι outBits =
      ∏ i : ι, ((Real.sqrt (Fintype.card (BitVec (outBits i)) : ℝ)) : ℂ)⁻¹ := by
  unfold unifAncillaAmp
  have hcard : (Fintype.card ((i : ι) → BitVec (outBits i)) : ℝ) =
      ∏ i : ι, (Fintype.card (BitVec (outBits i)) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  have hsqrt : Real.sqrt (Fintype.card ((i : ι) → BitVec (outBits i)) : ℝ) =
      ∏ i : ι, Real.sqrt (Fintype.card (BitVec (outBits i)) : ℝ) := by
    rw [hcard, Real.sqrt_prod]
    intro i _
    exact Nat.cast_nonneg _
  rw [hsqrt, Complex.ofReal_prod, Finset.prod_inv_distrib]

/-- Isometrically tensor a state on `W × Option ι` with the uniform ancilla over all backup
answer registers. -/
noncomputable def embedWithUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type} :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) where
  toFun ψ := WithLp.toLp 2 fun t => ψ (t.1, (t.2.1, t.2.2.1)) * unifAncillaAmp ι outBits
  map_add' _ _ := by ext _; simp [add_mul]
  map_smul' _ _ := by ext _; simp [mul_assoc]

/-- Coordinatewise evaluation of `embedWithUniform ψ`. -/
@[simp] theorem embedWithUniform_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (ψ : QState (MultiReg dom outBits (W × Option ι)))
    (reg : (i : ι) → dom i × BitVec (outBits i))
    (w : W) (sel : Option ι) (yAnc : (i : ι) → BitVec (outBits i)) :
    embedWithUniform ψ (reg, (w, sel, yAnc)) = ψ (reg, (w, sel)) * unifAncillaAmp ι outBits := rfl

/-- `embedWithUniform ψ` equals `ψ` tensored with independent `uniformBitVecState (outBits i)`
registers. -/
theorem embedWithUniform_eq_prod_uniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (ψ : QState (MultiReg dom outBits (W × Option ι)))
    (reg : (i : ι) → dom i × BitVec (outBits i))
    (w : W) (sel : Option ι) (yAnc : (i : ι) → BitVec (outBits i)) :
    embedWithUniform ψ (reg, (w, sel, yAnc)) =
      ψ (reg, (w, sel)) * ∏ i : ι, uniformBitVecState (outBits i) (yAnc i) := by
  simp [unifAncillaAmp_eq_prod]

/-- Reassociate `MultiReg dom outBits (SimW ...)` to separate the backup answer tuple. -/
def simSplitEquiv {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W : Type) :
    MultiReg dom outBits (SimW (ι := ι) outBits W) ≃
      MultiReg dom outBits (W × Option ι) × ((i : ι) → BitVec (outBits i)) where
  toFun t := ((t.1, (t.2.1, t.2.2.1)), t.2.2.2)
  invFun p := (p.1.1, (p.1.2.1, p.1.2.2, p.2))
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

/-- `embedWithUniform` preserves all inner products (linear isometry). -/
theorem embedWithUniform_inner {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ i, Fintype (dom i)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (ψ φ : QState (MultiReg dom outBits (W × Option ι))) :
    ⟪embedWithUniform ψ, embedWithUniform φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hpos : (0 : ℝ) < Fintype.card ((i : ι) → BitVec (outBits i)) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun i => 0#(outBits i)⟩)
  have hamp : starRingEnd ℂ (unifAncillaAmp ι outBits) * unifAncillaAmp ι outBits =
      ((Fintype.card ((i : ι) → BitVec (outBits i)) : ℂ))⁻¹ := by
    unfold unifAncillaAmp
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
      Complex.ofReal_natCast]
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_equiv (simSplitEquiv dom outBits W) _
      (fun p => starRingEnd ℂ (ψ p.1 * unifAncillaAmp ι outBits) *
        (φ p.1 * unifAncillaAmp ι outBits)) (fun ⟨_, _, _, _⟩ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc ∑ _yAnc : (i : ι) → BitVec (outBits i),
        starRingEnd ℂ (ψ t * unifAncillaAmp ι outBits) * (φ t * unifAncillaAmp ι outBits)
      = ∑ _yAnc : (i : ι) → BitVec (outBits i),
          (starRingEnd ℂ (ψ t) * φ t) *
            ((Fintype.card ((i : ι) → BitVec (outBits i)) : ℂ))⁻¹ :=
        Finset.sum_congr rfl fun _ _ => by rw [map_mul]; rw [← hamp]; ring
    _ = (Fintype.card ((i : ι) → BitVec (outBits i)) : ℂ) *
          ((starRingEnd ℂ (ψ t) * φ t) *
            ((Fintype.card ((i : ι) → BitVec (outBits i)) : ℂ))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = starRingEnd ℂ (ψ t) * φ t := by
        have hne : (Fintype.card ((i : ι) → BitVec (outBits i)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by exact_mod_cast hpos.ne')
        rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]

/-- `embedWithUniform` preserves state norms. -/
theorem embedWithUniform_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ i, Fintype (dom i)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    ‖embedWithUniform ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedWithUniform ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), embedWithUniform_inner]
  nlinarith [norm_nonneg (embedWithUniform ψ), norm_nonneg ψ]

/-! ## Lifted operators, controlled swaps, and superposition-selected oracles -/

/-- `involUnitary` built from an involution preserves all inner products. -/
private theorem involUnitary_isUnitary' {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) : IsUnitary (involUnitary f) := fun _ _ => by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun _ => rfl

/-- Lift an operator on `MultiReg dom outBits (W × Option ι)` to `SimW`, fixing the backup
answer registers. -/
def liftSimOp {ι : Type} {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (U : QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι))) :
    QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) →ₗ[ℂ]
      QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) :=
  conjUnitary (simSplitEquiv dom outBits W).symm (liftLeft U)

/-- Coordinatewise formula for `liftSimOp U`. -/
theorem liftSimOp_apply {ι : Type} {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (U : QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)))
    (ψ : QState (MultiReg dom outBits (SimW (ι := ι) outBits W)))
    (reg : (i : ι) → dom i × BitVec (outBits i))
    (w : W) (sel : Option ι) (yAnc : (i : ι) → BitVec (outBits i)) :
    liftSimOp U ψ (reg, (w, sel, yAnc)) =
      U (WithLp.toLp 2 fun t => ψ (t.1, (t.2.1, t.2.2, yAnc))) (reg, (w, sel)) := rfl

/-- `liftSimOp` preserves unitarity. -/
theorem liftSimOp_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ i, Fintype (dom i)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    {U : QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι))}
    (hU : IsUnitary U) : IsUnitary (liftSimOp U) :=
  conjUnitary_isUnitary _ (liftLeft_isUnitary hU)

/-- `liftSimOp` preserves orthogonal projectors. -/
theorem liftSimOp_isProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ i, Fintype (dom i)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    {P : QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι))}
    (hP : IsProj P) : IsProj (liftSimOp P) :=
  conjUnitary_isProj _ (ctrlFiberOp_isProj fun _ => hP)

/-- `liftSimOp` intertwines with `embedWithUniform`. -/
@[simp] theorem liftSimOp_embedWithUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (U : QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)))
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    liftSimOp U (embedWithUniform ψ) = embedWithUniform (U ψ) := by
  ext ⟨reg, w, sel, yAnc⟩
  rw [liftSimOp_apply, embedWithUniform_apply]
  have hsmul : (WithLp.toLp 2 fun t : MultiReg dom outBits (W × Option ι) =>
      embedWithUniform ψ (t.1, (t.2.1, t.2.2, yAnc))) = unifAncillaAmp ι outBits • ψ := by
    ext ⟨r, w', s'⟩; simp [mul_comm]
  rw [hsmul, map_smul]; simp [mul_comm]

/-- `liftSimOp` preserves Born-rule probabilities on embedded states. -/
theorem measProb_liftSimOp_embedWithUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ i, Fintype (dom i)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (P : QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)))
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    measProb (liftSimOp P) (embedWithUniform ψ) = measProb P ψ := by
  unfold measProb
  rw [liftSimOp_embedWithUniform, embedWithUniform_norm]

/-- Basis involution swapping oracle `i`'s live answer register with backup register `yAnc i`
whenever the selector register is not `some i`. -/
def ctrlSwapYFun {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) (t : MultiReg dom outBits (SimW (ι := ι) outBits W)) :
    MultiReg dom outBits (SimW (ι := ι) outBits W) :=
  if t.2.2.1 = some i then t
  else (Function.update t.1 i ((t.1 i).1, t.2.2.2 i),
        (t.2.1, t.2.2.1, Function.update t.2.2.2 i (t.1 i).2))

/-- `ctrlSwapYFun i` is an involution on every basis state. -/
theorem ctrlSwapYFun_involutive {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} {W : Type} (i : ι) :
    Function.Involutive (ctrlSwapYFun (dom := dom) (outBits := outBits) (W := W) i) := by
  intro ⟨reg, w, sel, yAnc⟩
  by_cases h : sel = some i
  · simp [ctrlSwapYFun, h]
  · simp only [ctrlSwapYFun, h, ↓reduceIte, Function.update_self, Function.update_idem]
    exact Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl (by simp)))

/-- Unitary controlled swap between oracle `i`'s live answer register and its uniform backup. -/
def ctrlSwapY {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) :
    QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) →ₗ[ℂ]
      QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) :=
  involUnitary (ctrlSwapYFun i)

/-- `ctrlSwapY i` is unitary. -/
theorem ctrlSwapY_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W] (i : ι) :
    IsUnitary (ctrlSwapY (dom := dom) (outBits := outBits) (W := W) i) :=
  involUnitary_isUnitary' (ctrlSwapYFun_involutive i)

/-- Basis involution applying `H i` to oracle `i`'s register iff `sel = some i`. -/
def condOracleFun {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) (H : MultiTables ι dom outBits) (t : MultiReg dom outBits (W × Option ι)) :
    MultiReg dom outBits (W × Option ι) :=
  if t.2.2 = some i then (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H i (t.1 i).1), t.2)
  else t

/-- Controlled oracle acting as `multiXorOracle i (H i)` when `sel = some i` and as identity
otherwise. -/
def condOracle {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) (H : MultiTables ι dom outBits) :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)) :=
  involUnitary (condOracleFun i H)

/-- `condOracle i H` is unitary. -/
theorem condOracle_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (i : ι) (H : MultiTables ι dom outBits) :
    IsUnitary (condOracle (W := W) i H) :=
  involUnitary_isUnitary' fun ⟨reg, w, sel⟩ => by
    by_cases h : sel = some i
    · simp [condOracleFun, h, Function.update_self, Function.update_idem, BitVec.xor_assoc]
    · simp [condOracleFun, h]

/-- Single-oracle gadget: sandwiching uncontrolled `multiXorOracle i (H i)` between `ctrlSwapY i`
implements `condOracle i H` on any uniform-ancilla embedded state. -/
theorem ctrlSwapY_multiXorOracle_embedWithUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) (H : MultiTables ι dom outBits)
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    ctrlSwapY i (multiXorOracle i (H i) (ctrlSwapY i (embedWithUniform ψ))) =
      embedWithUniform (condOracle i H ψ) := by
  ext ⟨reg, w, sel, yAnc⟩
  simp only [ctrlSwapY, involUnitary_apply, condOracle, condOracleFun, embedWithUniform_apply]
  by_cases h : sel = some i
  · simp [ctrlSwapYFun, h]
  · simp [ctrlSwapYFun, h, Function.update_self, Function.update_idem]

/-- Basis involution applying `H i` to oracle `i`'s register iff `sel = some i` and `i ∈ L`. -/
def selectXorOracleOnFun {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (L : List ι) (H : MultiTables ι dom outBits) (t : MultiReg dom outBits (W × Option ι)) :
    MultiReg dom outBits (W × Option ι) :=
  match t.2.2 with
  | some i =>
      if i ∈ L then (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H i (t.1 i).1), t.2)
      else t
  | none => t

/-- Adaptive superposition-selected oracle restricted to the oracle names in `L`. -/
def selectXorOracleOn {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (L : List ι) (H : MultiTables ι dom outBits) :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)) :=
  involUnitary (selectXorOracleOnFun L H)

/-- Full adaptive superposition-selected oracle over all `i : ι` (identity when `sel = none`). -/
def selectXorOracle {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)) :=
  involUnitary fun t =>
    match t.2.2 with
    | some i => (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H i (t.1 i).1), t.2)
    | none => t

/-- Evaluation rule for `selectXorOracle H` when `sel = some i`. -/
@[simp] theorem selectXorOracle_apply_some {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (ψ : QState (MultiReg dom outBits (W × Option ι)))
    (reg : (j : ι) → dom j × BitVec (outBits j)) (w : W) (i : ι) :
    selectXorOracle H ψ (reg, (w, some i)) =
      ψ (Function.update reg i ((reg i).1, (reg i).2 ^^^ H i (reg i).1), (w, some i)) := rfl

/-- Evaluation rule for `selectXorOracle H` when `sel = none`. -/
@[simp] theorem selectXorOracle_apply_none {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (ψ : QState (MultiReg dom outBits (W × Option ι)))
    (reg : (j : ι) → dom j × BitVec (outBits j)) (w : W) :
    selectXorOracle H ψ (reg, (w, none)) = ψ (reg, (w, none)) := rfl

/-- `selectXorOracle H` is unitary on `QState (MultiReg dom outBits (W × Option ι))`. -/
theorem selectXorOracle_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (H : MultiTables ι dom outBits) :
    IsUnitary (selectXorOracle (W := W) H) :=
  involUnitary_isUnitary' fun ⟨reg, w, sel⟩ => by
    cases sel with
    | none => rfl
    | some i => simp [Function.update_self, Function.update_idem, BitVec.xor_assoc]

/-- When every `i : ι` appears in `L`, `selectXorOracleOn L H` equals `selectXorOracle H`. -/
theorem selectXorOracleOn_eq_selectXorOracle {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (L : List ι) (hmem : ∀ i : ι, i ∈ L) (H : MultiTables ι dom outBits) :
    selectXorOracleOn (W := W) L H = selectXorOracle H := by
  ext ψ ⟨reg, w, sel⟩
  cases sel with
  | none => rfl
  | some i => simp [selectXorOracleOn, selectXorOracleOnFun, hmem i]

/-- Prepending an oracle `o` not in `rest` composes `condOracle o H` before
`selectXorOracleOn rest H`. -/
private theorem selectXorOracleOn_cons {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    {o : ι} {rest : List ι} (hnot : o ∉ rest) (H : MultiTables ι dom outBits)
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    selectXorOracleOn rest H (condOracle o H ψ) = selectXorOracleOn (o :: rest) H ψ := by
  ext ⟨reg, w, sel⟩
  cases sel with
  | none => simp [selectXorOracleOn, selectXorOracleOnFun, condOracle, condOracleFun]
  | some j =>
    by_cases hjo : j = o
    · subst hjo
      simp [selectXorOracleOn, selectXorOracleOnFun, condOracle, condOracleFun, hnot]
    · by_cases hjr : j ∈ rest
      · simp [selectXorOracleOn, selectXorOracleOnFun, condOracle, condOracleFun, hjo, hjr]
      · simp [selectXorOracleOn, selectXorOracleOnFun, condOracle, condOracleFun, hjo, hjr]

/-! ## Compositional block-unitary builders and round-robin pass compiler -/

section BlockBuilders

variable {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}

/-- Transition sequence for an empty query block carrying a single operator `U₀`. -/
def zeroBlockUnitaries
    (U₀ : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    Fin (([] : List ι).length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :=
  fun _ => U₀

/-- Running an empty block applies its single transition operator `U₀`. -/
@[simp] theorem runBlockOp_nil (H : MultiTables ι dom outBits)
    (U₀ : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    runBlockOp H ([] : List ι) (zeroBlockUnitaries U₀) = U₀ := rfl

/-- Transition sequence for a single-oracle block `[o]` with pre- and post-operators. -/
def singleBlockUnitaries (o : ι)
    (Upre Upost : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    Fin (([o] : List ι).length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :=
  fun k => if k.val = 0 then Upre else Upost

/-- Running a singleton block `[o]` applies `Upre`, then `multiXorOracle o (H o)`, then `Upost`. -/
@[simp] theorem runBlockOp_singleton (H : MultiTables ι dom outBits) (o : ι)
    (Upre Upost : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    runBlockOp H [o] (singleBlockUnitaries o Upre Upost) =
      Upost.comp ((multiXorOracle o (H o)).comp Upre) := rfl

/-- Post-compose `V` onto the final transition operator of a block without changing its schedule. -/
def postComposeLast (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (V : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :=
  fun k => if k.val = L.length then V.comp (U k) else U k

/-- `postComposeLast` preserves unitarity of all block transitions. -/
theorem postComposeLast_isUnitary [Fintype ι] [∀ j, Fintype (dom j)] [Fintype W]
    (L : List ι)
    {U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))}
    {V : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)}
    (hU : ∀ k, IsUnitary (U k)) (hV : IsUnitary V) (k : Fin (L.length + 1)) :
    IsUnitary (postComposeLast L U V k) := by
  unfold postComposeLast; split_ifs
  · exact hV.comp (hU k)
  · exact hU k

/-- Prefixes strictly shorter than `L.length` are unchanged by `postComposeLast`. -/
private theorem runBlockOpAux_postComposeLast_lt (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (V : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    ∀ (n : ℕ) (hn : n < L.length),
      runBlockOpAux H L (postComposeLast L U V) n (Nat.le_of_lt hn) =
        runBlockOpAux H L U n (Nat.le_of_lt hn)
  | 0, hn => by simp [runBlockOpAux, postComposeLast, hn.ne]
  | n + 1, hn => by
    simp only [runBlockOpAux, postComposeLast, hn.ne, ↓reduceIte]
    rw [runBlockOpAux_postComposeLast_lt H L U V n (Nat.lt_of_succ_lt hn)]

/-- Evaluating `postComposeLast` at length `n = L.length` left-composes `V`. -/
private theorem runBlockOpAux_postComposeLast_eq (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (V : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    ∀ (n : ℕ) (hn : n ≤ L.length), n = L.length →
      runBlockOpAux H L (postComposeLast L U V) n hn = V.comp (runBlockOpAux H L U n hn)
  | 0, _, h0 => by
    ext ψ; simp [runBlockOpAux, postComposeLast, h0.symm]
  | m + 1, hm, hsucc => by
    have hlt : m < L.length := Nat.lt_of_succ_le hm
    have hprev := runBlockOpAux_postComposeLast_lt H L U V m hlt
    change (postComposeLast L U V ⟨m + 1, Nat.lt_succ_of_le hm⟩).comp
        ((multiXorOracle L[m] (H L[m])).comp
          (runBlockOpAux H L (postComposeLast L U V) m (Nat.le_of_lt hlt))) =
      V.comp ((U ⟨m + 1, Nat.lt_succ_of_le hm⟩).comp
        ((multiXorOracle L[m] (H L[m])).comp (runBlockOpAux H L U m (Nat.le_of_lt hlt))))
    rw [hprev]
    simp [postComposeLast, hsucc, LinearMap.comp_assoc]

/-- `runBlockOp` with `postComposeLast` composes `V` on the left of the original block operator. -/
theorem runBlockOp_postComposeLast (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (V : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    runBlockOp H L (postComposeLast L U V) = V.comp (runBlockOp H L U) :=
  runBlockOpAux_postComposeLast_eq H L U V L.length (le_refl L.length) rfl

/-- Concatenate two block transition sequences along `L₁ ++ L₂`, merging the boundary unitaries
`U₂ 0 ∘ U₁ (Fin.last L₁.length)`. -/
def concatBlockUnitaries (L₁ L₂ : List ι)
    (U₁ : Fin (L₁.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (U₂ : Fin (L₂.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    Fin ((L₁ ++ L₂).length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :=
  fun k =>
    if h1 : k.val < L₁.length then
      U₁ ⟨k.val, Nat.lt_succ_of_lt h1⟩
    else if h2 : k.val = L₁.length then
      (U₂ ⟨0, Nat.zero_lt_succ _⟩).comp (U₁ ⟨L₁.length, Nat.lt_succ_self _⟩)
    else
      U₂ ⟨k.val - L₁.length, by have := k.isLt; simp only [List.length_append] at this; omega⟩

/-- `concatBlockUnitaries` preserves unitarity whenever both input blocks are unitary. -/
theorem concatBlockUnitaries_isUnitary [Fintype ι] [∀ j, Fintype (dom j)] [Fintype W]
    (L₁ L₂ : List ι)
    {U₁ : Fin (L₁.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))}
    {U₂ : Fin (L₂.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))}
    (hU₁ : ∀ k, IsUnitary (U₁ k)) (hU₂ : ∀ k, IsUnitary (U₂ k))
    (k : Fin ((L₁ ++ L₂).length + 1)) :
    IsUnitary (concatBlockUnitaries L₁ L₂ U₁ U₂ k) := by
  unfold concatBlockUnitaries; split_ifs
  · exact hU₁ _
  · exact (hU₂ _).comp (hU₁ _)
  · exact hU₂ _

/-- Prefixes strictly inside `L₁` are unchanged by `concatBlockUnitaries L₁ L₂ U₁ U₂`. -/
private theorem runBlockOpAux_concat_lt (H : MultiTables ι dom outBits) (L₁ L₂ : List ι)
    (U₁ : Fin (L₁.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (U₂ : Fin (L₂.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    ∀ (n : ℕ) (hn : n < L₁.length),
      runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) n
        (by simp only [List.length_append]; omega) =
      runBlockOpAux H L₁ U₁ n (Nat.le_of_lt hn)
  | 0, hn => by simp [runBlockOpAux, concatBlockUnitaries, hn]
  | n + 1, hn => by
    simp only [runBlockOpAux, concatBlockUnitaries, hn, ↓reduceDIte]
    rw [runBlockOpAux_concat_lt H L₁ L₂ U₁ U₂ n (Nat.lt_of_succ_lt hn),
      List.getElem_append_left (Nat.lt_of_succ_lt hn)]

/-- Helper proving `runBlockOpAux` at length `n = L₁.length` applies `U₂ 0` after `U₁`. -/
private theorem runBlockOpAux_concat_eq_aux (H : MultiTables ι dom outBits) (L₁ L₂ : List ι)
    (U₁ : Fin (L₁.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (U₂ : Fin (L₂.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    ∀ (n : ℕ) (hn : n ≤ L₁.length), n = L₁.length →
      runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) n
        (by simp only [List.length_append]; omega) =
      (U₂ ⟨0, Nat.zero_lt_succ _⟩).comp (runBlockOpAux H L₁ U₁ n hn)
  | 0, _, h0 => by
    simp [runBlockOpAux, concatBlockUnitaries, h0.symm]
  | m + 1, hm, hsucc => by
    have hlt : m < L₁.length := Nat.lt_of_succ_le hm
    have hprev := runBlockOpAux_concat_lt H L₁ L₂ U₁ U₂ m hlt
    have hidx : (L₁ ++ L₂)[m]'(by simp [List.length_append]; omega) = L₁[m]'hlt :=
      List.getElem_append_left hlt
    apply LinearMap.ext; intro ψ
    change (concatBlockUnitaries L₁ L₂ U₁ U₂
        ⟨m + 1, by simp [List.length_append]; omega⟩)
      (multiXorOracle ((L₁ ++ L₂)[m]'(by simp [List.length_append]; omega))
        (H ((L₁ ++ L₂)[m]'(by simp [List.length_append]; omega)))
        (runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) m _ ψ)) =
      (U₂ ⟨0, Nat.zero_lt_succ _⟩)
        ((U₁ ⟨m + 1, Nat.lt_succ_of_le hm⟩)
          (multiXorOracle (L₁[m]'hlt) (H (L₁[m]'hlt))
            (runBlockOpAux H L₁ U₁ m (Nat.le_of_lt hlt) ψ)))
    simp only [concatBlockUnitaries, hsucc, lt_irrefl, ↓reduceDIte, LinearMap.comp_apply]
    rw [hidx, hprev]

/-- At the boundary index `L₁.length`, `concatBlockUnitaries` runs `L₁` then `U₂ 0`. -/
private theorem runBlockOpAux_concat_eq (H : MultiTables ι dom outBits) (L₁ L₂ : List ι)
    (U₁ : Fin (L₁.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (U₂ : Fin (L₂.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) L₁.length
      (by simp only [List.length_append]; omega) =
    (U₂ ⟨0, Nat.zero_lt_succ _⟩).comp (runBlockOp H L₁ U₁) :=
  runBlockOpAux_concat_eq_aux H L₁ L₂ U₁ U₂ L₁.length (le_refl L₁.length) rfl

/-- After index `L₁.length`, `concatBlockUnitaries` executes `m` steps of `L₂` after `L₁`. -/
private theorem runBlockOpAux_concat_add (H : MultiTables ι dom outBits) (L₁ L₂ : List ι)
    (U₁ : Fin (L₁.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (U₂ : Fin (L₂.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    ∀ (m : ℕ) (hm : m ≤ L₂.length),
      runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) (L₁.length + m)
        (by simp only [List.length_append]; omega) =
      (runBlockOpAux H L₂ U₂ m hm).comp (runBlockOp H L₁ U₁)
  | 0, _ => by
    simpa [runBlockOpAux] using runBlockOpAux_concat_eq H L₁ L₂ U₁ U₂
  | m + 1, hm => by
    have hprev := runBlockOpAux_concat_add H L₁ L₂ U₁ U₂ m (Nat.le_of_succ_le hm)
    have hget : (L₁ ++ L₂)[L₁.length + m]'(by simp [List.length_append]; omega) =
        L₂[m]'(Nat.lt_of_succ_le hm) := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    apply LinearMap.ext; intro ψ
    change (concatBlockUnitaries L₁ L₂ U₁ U₂
        ⟨L₁.length + (m + 1), by simp [List.length_append]; omega⟩)
      (multiXorOracle ((L₁ ++ L₂)[L₁.length + m]'(by simp [List.length_append]; omega))
        (H ((L₁ ++ L₂)[L₁.length + m]'(by simp [List.length_append]; omega)))
        (runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) (L₁.length + m)
          (by simp only [List.length_append]; omega) ψ)) =
      (U₂ ⟨m + 1, Nat.lt_succ_of_le hm⟩)
        (multiXorOracle (L₂[m]'(Nat.lt_of_succ_le hm)) (H (L₂[m]'(Nat.lt_of_succ_le hm)))
          (runBlockOpAux H L₂ U₂ m (Nat.le_of_succ_le hm) (runBlockOp H L₁ U₁ ψ)))
    simp only [concatBlockUnitaries,
      show ¬ L₁.length + (m + 1) < L₁.length by omega,
      show L₁.length + (m + 1) ≠ L₁.length by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]
    rw [hget, hprev]; rfl

/-- Running `concatBlockUnitaries` on `L₁ ++ L₂` equals executing block `L₁` then block `L₂`. -/
theorem runBlockOp_append_concat (H : MultiTables ι dom outBits) (L₁ L₂ : List ι)
    (U₁ : Fin (L₁.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (U₂ : Fin (L₂.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    runBlockOp H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) =
      (runBlockOp H L₂ U₂).comp (runBlockOp H L₁ U₁) := by
  have h := runBlockOpAux_concat_add H L₁ L₂ U₁ U₂ L₂.length (le_refl L₂.length)
  unfold runBlockOp
  apply LinearMap.ext; intro ψ
  have h' : runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) (L₁ ++ L₂).length
      (le_refl _) =
      runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) (L₁.length + L₂.length)
        (by simp [List.length_append]) := by
    have : ∀ (a b : ℕ) (ha : a ≤ (L₁ ++ L₂).length) (hb : b ≤ (L₁ ++ L₂).length),
        a = b → runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) a ha =
          runBlockOpAux H (L₁ ++ L₂) (concatBlockUnitaries L₁ L₂ U₁ U₂) b hb := by
      rintro a _ ha hb rfl; rfl
    exact this _ _ _ _ List.length_append
  rw [h', h]
  rfl

/-- Transition sequence implementing one controlled pass over the oracle names in `L`. -/
def passUnitaries : (L : List ι) →
    Fin (L.length + 1) →
      (QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) →ₗ[ℂ]
        QState (MultiReg dom outBits (SimW (ι := ι) outBits W)))
  | [] => zeroBlockUnitaries LinearMap.id
  | o :: rest =>
      concatBlockUnitaries [o] rest
        (singleBlockUnitaries o (ctrlSwapY o) (ctrlSwapY o)) (passUnitaries rest)

/-- Every transition operator in `passUnitaries L` is unitary. -/
theorem passUnitaries_isUnitary [Fintype ι] [∀ j, Fintype (dom j)] [Fintype W] :
    ∀ (L : List ι) (k : Fin (L.length + 1)),
      IsUnitary (passUnitaries (dom := dom) (outBits := outBits) (W := W) L k)
  | [], _ => IsUnitary.id
  | o :: rest, k =>
      concatBlockUnitaries_isUnitary [o] rest
        (fun j => by
          unfold singleBlockUnitaries; split_ifs <;> exact ctrlSwapY_isUnitary o)
        (passUnitaries_isUnitary rest) k

/-- One controlled pass over a duplicate-free list `L` implements `selectXorOracleOn L H` on any
uniform-ancilla embedded state. -/
theorem runBlockOp_passUnitaries_embedWithUniform [Fintype ι]
    (H : MultiTables ι dom outBits) :
    ∀ (L : List ι), L.Nodup →
      ∀ (ψ : QState (MultiReg dom outBits (W × Option ι))),
        runBlockOp H L (passUnitaries L) (embedWithUniform ψ) =
          embedWithUniform (selectXorOracleOn L H ψ)
  | [], _, ψ => by
    ext ⟨reg, w, sel, yAnc⟩
    cases sel <;> simp [passUnitaries, selectXorOracleOn, selectXorOracleOnFun]
  | o :: rest, hnd, ψ => by
    rw [List.nodup_cons] at hnd
    change runBlockOp H ([o] ++ rest)
      (concatBlockUnitaries [o] rest (singleBlockUnitaries o (ctrlSwapY o) (ctrlSwapY o))
        (passUnitaries rest)) (embedWithUniform ψ) = _
    rw [runBlockOp_append_concat, LinearMap.comp_apply, runBlockOp_singleton,
      LinearMap.comp_apply, LinearMap.comp_apply,
      ctrlSwapY_multiXorOracle_embedWithUniform,
      runBlockOp_passUnitaries_embedWithUniform H rest hnd.2,
      selectXorOracleOn_cons hnd.1]

/-- One controlled pass over a complete duplicate-free list `L` implements `selectXorOracle H`
with zero error. -/
theorem runBlockOp_passUnitaries_all_embedWithUniform [Fintype ι]
    (H : MultiTables ι dom outBits) (L : List ι) (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L)
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    runBlockOp H L (passUnitaries L) (embedWithUniform ψ) =
      embedWithUniform (selectXorOracle H ψ) := by
  rw [runBlockOp_passUnitaries_embedWithUniform H L hnd ψ,
    selectXorOracleOn_eq_selectXorOracle L hmem H]

/-- Repeat schedule `L` exactly `k` times in left-to-right concatenation order. -/
def repeatList (L : List ι) : ℕ → List ι
  | 0 => []
  | k + 1 => repeatList L k ++ L

omit [DecidableEq ι] in
/-- Length of `repeatList L k` is `k * L.length`. -/
@[simp] theorem repeatList_length (L : List ι) : ∀ k : ℕ, (repeatList L k).length = k * L.length
  | 0 => by simp [repeatList]
  | k + 1 => by
    simp [repeatList, List.length_append, repeatList_length L k, Nat.succ_mul]

/-- Occurrences of `i` in `repeatList L k` equal `k * L.count i`. -/
@[simp] theorem repeatList_count (L : List ι) (i : ι) :
    ∀ k : ℕ, (repeatList L k).count i = k * L.count i
  | 0 => by simp [repeatList]
  | k + 1 => by
    simp [repeatList, List.count_append, repeatList_count L i k, Nat.succ_mul]

/-- If `L` is duplicate-free and contains `i`, `repeatList L k` queries `i` exactly `k` times. -/
theorem repeatList_count_of_nodup_mem {L : List ι} (hnd : L.Nodup) {i : ι} (hi : i ∈ L) (k : ℕ) :
    (repeatList L k).count i = k := by
  rw [repeatList_count, List.count_eq_one_of_mem hnd hi, mul_one]

/-- Auxiliary evolution of an adaptive-schedule block through `n ≤ K` superposition queries. -/
def runAdaptBlockAux (H : MultiTables ι dom outBits) {K : ℕ}
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι)))) :
    (n : ℕ) → n ≤ K →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι)))
  | 0, _ => U ⟨0, Nat.zero_lt_succ K⟩
  | n + 1, hn =>
      (U ⟨n + 1, Nat.lt_succ_of_le hn⟩).comp
        ((selectXorOracle H).comp (runAdaptBlockAux H U n (Nat.le_of_succ_le hn)))

/-- Unitary evolution operator of a single `K`-slot adaptive-schedule quantum block. -/
def runAdaptBlock (H : MultiTables ι dom outBits) (K : ℕ)
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι)))) :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)) :=
  runAdaptBlockAux H U K (le_refl K)

/-- `runAdaptBlockAux` is unitary whenever every transition operator `U k` is unitary. -/
theorem runAdaptBlockAux_isUnitary [Fintype ι] [∀ j, Fintype (dom j)] [Fintype W]
    (H : MultiTables ι dom outBits) {K : ℕ}
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι))))
    (hU : ∀ k, IsUnitary (U k)) :
    ∀ (n : ℕ) (hn : n ≤ K), IsUnitary (runAdaptBlockAux H U n hn)
  | 0, _ => hU _
  | n + 1, hn => (hU _).comp ((selectXorOracle_isUnitary H).comp
      (runAdaptBlockAux_isUnitary H U hU n (Nat.le_of_succ_le hn)))

/-- `runAdaptBlock` is unitary whenever every transition operator `U k` is unitary. -/
theorem runAdaptBlock_isUnitary [Fintype ι] [∀ j, Fintype (dom j)] [Fintype W]
    (H : MultiTables ι dom outBits) (K : ℕ)
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι))))
    (hU : ∀ k, IsUnitary (U k)) : IsUnitary (runAdaptBlock H K U) :=
  runAdaptBlockAux_isUnitary H U hU K (le_refl K)

/-- Compile the prefix `n ≤ K` of an adaptive block into a fixed-schedule block over
`repeatList L n`. -/
def compileAdaptBlockAux (L : List ι) {K : ℕ}
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι)))) :
    (n : ℕ) → n ≤ K →
      Fin ((repeatList L n).length + 1) →
        (QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) →ₗ[ℂ]
          QState (MultiReg dom outBits (SimW (ι := ι) outBits W)))
  | 0, _ => zeroBlockUnitaries (liftSimOp (U ⟨0, Nat.zero_lt_succ K⟩))
  | n + 1, hn =>
      concatBlockUnitaries (repeatList L n) L
        (compileAdaptBlockAux L U n (Nat.le_of_succ_le hn))
        (postComposeLast L (passUnitaries L) (liftSimOp (U ⟨n + 1, Nat.lt_succ_of_le hn⟩)))

/-- Compile a `K`-slot adaptive-schedule block into a fixed-schedule block over
`repeatList L K`. -/
def compileAdaptBlockUnitaries (L : List ι) (K : ℕ)
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι)))) :
    Fin ((repeatList L K).length + 1) →
      (QState (MultiReg dom outBits (SimW (ι := ι) outBits W)) →ₗ[ℂ]
        QState (MultiReg dom outBits (SimW (ι := ι) outBits W))) :=
  compileAdaptBlockAux L U K (le_refl K)

/-- Every transition operator produced by `compileAdaptBlockAux` is unitary. -/
theorem compileAdaptBlockAux_isUnitary [Fintype ι] [∀ j, Fintype (dom j)] [Fintype W]
    (L : List ι) {K : ℕ}
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι))))
    (hU : ∀ k, IsUnitary (U k)) :
    ∀ (n : ℕ) (hn : n ≤ K) (j : Fin ((repeatList L n).length + 1)),
      IsUnitary (compileAdaptBlockAux L U n hn j)
  | 0, _, _ => liftSimOp_isUnitary (hU _)
  | n + 1, hn, j =>
      concatBlockUnitaries_isUnitary (repeatList L n) L
        (compileAdaptBlockAux_isUnitary L U hU n (Nat.le_of_succ_le hn))
        (postComposeLast_isUnitary L (passUnitaries_isUnitary L) (liftSimOp_isUnitary (hU _))) j

/-- Every transition operator produced by `compileAdaptBlockUnitaries` is unitary. -/
theorem compileAdaptBlockUnitaries_isUnitary [Fintype ι] [∀ j, Fintype (dom j)] [Fintype W]
    (L : List ι) (K : ℕ)
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι))))
    (hU : ∀ k, IsUnitary (U k)) (j : Fin ((repeatList L K).length + 1)) :
    IsUnitary (compileAdaptBlockUnitaries L K U j) :=
  compileAdaptBlockAux_isUnitary L U hU K (le_refl K) j

/-- Compiling prefix `n ≤ K` over `repeatList L n` matches `runAdaptBlockAux` on embedded
states. -/
private theorem runBlockOp_compileAdaptBlockAux_embedWithUniform [Fintype ι]
    (H : MultiTables ι dom outBits) (L : List ι) (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L)
    {K : ℕ}
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι)))) :
    ∀ (n : ℕ) (hn : n ≤ K) (ψ : QState (MultiReg dom outBits (W × Option ι))),
      runBlockOp H (repeatList L n) (compileAdaptBlockAux L U n hn) (embedWithUniform ψ) =
        embedWithUniform (runAdaptBlockAux H U n hn ψ)
  | 0, _, ψ => by
    simp [repeatList, compileAdaptBlockAux, runAdaptBlockAux]
  | n + 1, hn, ψ => by
    change runBlockOp H (repeatList L n ++ L)
      (concatBlockUnitaries (repeatList L n) L
        (compileAdaptBlockAux L U n (Nat.le_of_succ_le hn))
        (postComposeLast L (passUnitaries L) (liftSimOp (U ⟨n + 1, Nat.lt_succ_of_le hn⟩))))
      (embedWithUniform ψ) = _
    rw [runBlockOp_append_concat, LinearMap.comp_apply,
      runBlockOp_compileAdaptBlockAux_embedWithUniform H L hnd hmem U n (Nat.le_of_succ_le hn),
      runBlockOp_postComposeLast, LinearMap.comp_apply,
      runBlockOp_passUnitaries_all_embedWithUniform H L hnd hmem,
      liftSimOp_embedWithUniform]
    rfl

/-- Compiling a `K`-slot adaptive block over `repeatList L K` reproduces `runAdaptBlock` exactly
on every uniform-ancilla embedded state. -/
theorem runBlockOp_compileAdaptBlock_embedWithUniform [Fintype ι]
    (H : MultiTables ι dom outBits) (L : List ι) (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L)
    (K : ℕ)
    (U : Fin (K + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι))))
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    runBlockOp H (repeatList L K) (compileAdaptBlockUnitaries L K U) (embedWithUniform ψ) =
      embedWithUniform (runAdaptBlock H K U ψ) :=
  runBlockOp_compileAdaptBlockAux_embedWithUniform H L hnd hmem U K (le_refl K) ψ

end BlockBuilders

/-! ## Quantum-superposition adaptive-schedule adversaries and exact simulation -/

/-- Interactive multi-oracle quantum-classical adversary that chooses which oracle (or `none`) to
query dynamically in quantum superposition via a workspace selector register `Option ι`, up to
`budget r` queries in block `r`. -/
structure AdaptiveSchedQAlg (ι : Type) [Fintype ι] [DecidableEq ι]
    (dom : ι → Type) [∀ i, Fintype (dom i)] [∀ i, DecidableEq (dom i)]
    (outBits : ι → ℕ) (W Q Resp : Type)
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    (qD : ℕ) where
  /-- Initial quantum state on `MultiReg` paired with workspace `W` and selector `Option ι`. -/
  initState : QState (MultiReg dom outBits (W × Option ι))
  /-- Unit-norm certificate for `initState`. -/
  initState_norm : ‖initState‖ = 1
  /-- Maximum number of adaptive oracle query slots allowed in block `r`. -/
  budget : Fin (qD + 1) → ℕ
  /-- Classically-controlled block unitaries conditioned on prior transcript. -/
  blockUnitaries : (r : Fin (qD + 1)) → Transcript Q Resp r.val →
    Fin (budget r + 1) →
      (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
        QState (MultiReg dom outBits (W × Option ι)))
  /-- Every block transition operator is unitary. -/
  blockUnitaries_unitary : ∀ r τ k, IsUnitary (blockUnitaries r τ k)
  /-- Classical query readout measured after block `r < qD`. -/
  queryExtract : Fin qD → MultiReg dom outBits (W × Option ι) → Q
  /-- Final output projector conditioned on the full transcript. -/
  outProj : Transcript Q Resp qD →
    (QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)))
  /-- Every output projector is orthogonal. -/
  outProj_isProj : ∀ τ, IsProj (outProj τ)

section AdaptiveExec

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : AdaptiveSchedQAlg ι dom outBits W Q Resp qD)
  (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)

/-- Unnormalized post-measurement state of `A` after block `r` on classical query history `qs`. -/
def adaptBranchStateAux :
    (r : ℕ) → (hr : r ≤ qD) → (Fin r → Q) → QState (MultiReg dom outBits (W × Option ι))
  | 0, _, _ => runAdaptBlock H (A.budget ⟨0, Nat.zero_lt_succ qD⟩)
      (A.blockUnitaries ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0) A.initState
  | r + 1, hr, qs => runAdaptBlock H (A.budget ⟨r + 1, Nat.lt_succ_of_le hr⟩)
      (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
      (coordProj {s | A.queryExtract ⟨r, hr⟩ s = qs (Fin.last r)}
        (adaptBranchStateAux r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc)))

/-- Final unnormalized branch state of `A` after all `qD` classical rounds. -/
def runAdaptiveSchedQAlg (qs : Fin qD → Q) : QState (MultiReg dom outBits (W × Option ι)) :=
  adaptBranchStateAux A H O_dec qD (le_refl qD) qs

/-- Unitary evolution preserves the squared norm of each classical-query projection branch. -/
private theorem adaptBranchStateAux_succ_norm_sq {r : ℕ} (hr : r + 1 ≤ qD)
    (qsPrev : Fin r → Q) (qLast : Q) :
    ‖adaptBranchStateAux A H O_dec (r + 1) hr (snocFin qsPrev qLast)‖ ^ 2 =
      ‖coordProj {s | A.queryExtract ⟨r, hr⟩ s = qLast}
        (adaptBranchStateAux A H O_dec r (Nat.le_of_succ_le hr) qsPrev)‖ ^ 2 := by
  dsimp only [adaptBranchStateAux]
  rw [(runAdaptBlock_isUnitary H _ _ (A.blockUnitaries_unitary _ _)).norm_sq_eq]
  rw [show (fun k : Fin r => snocFin qsPrev qLast k.castSucc) = qsPrev from
      funext fun _ => by simp, snocFin_last]

/-- Conservation of total probability mass across all query histories after `r` rounds. -/
theorem sum_norm_sq_adaptBranchStateAux : ∀ (r : ℕ) (hr : r ≤ qD),
    ∑ qs : Fin r → Q, ‖adaptBranchStateAux A H O_dec r hr qs‖ ^ 2 = 1
  | 0, _ => by
    rw [show (Finset.univ : Finset (Fin 0 → Q)) = {Fin.elim0} by
        ext _; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun k => Fin.elim0 k,
      Finset.sum_singleton]
    exact ((runAdaptBlock_isUnitary H _ _ (A.blockUnitaries_unitary _ _)).norm_sq_eq
      A.initState).trans (by rw [A.initState_norm, one_pow])
  | r + 1, hr => by
    rw [Fintype.sum_equiv (finSuccEquiv Q r) _
        (fun p => ‖adaptBranchStateAux A H O_dec (r + 1) hr (snocFin p.1 p.2)‖ ^ 2)
        (fun qs => by simp only [finSuccEquiv, Equiv.coe_fn_mk,
          show snocFin (fun k : Fin r => qs k.castSucc) (qs (Fin.last r)) = qs from
            (finSuccEquiv Q r).left_inv qs]),
      Fintype.sum_prod_type]
    simp_rw [adaptBranchStateAux_succ_norm_sq, sum_norm_sq_coordProj_fiber]
    exact sum_norm_sq_adaptBranchStateAux r (Nat.le_of_succ_le hr)

/-- Total acceptance probability of `A` against `H` and classical oracle `O_dec`. -/
noncomputable def adaptiveSchedProb : ℝ :=
  ∑ qs : Fin qD → Q, measProb (A.outProj (realizeTranscript (le_refl qD) O_dec qs))
    (runAdaptiveSchedQAlg A H O_dec qs)

/-- `adaptiveSchedProb` is always nonnegative. -/
theorem adaptiveSchedProb_nonneg : 0 ≤ adaptiveSchedProb A H O_dec :=
  Finset.sum_nonneg fun _ _ => measProb_nonneg _ _

/-- `adaptiveSchedProb` never exceeds `1`. -/
theorem adaptiveSchedProb_le_one : adaptiveSchedProb A H O_dec ≤ 1 :=
  (Finset.sum_le_sum fun _ _ => (A.outProj_isProj _).norm_sq_le _).trans_eq
    (sum_norm_sq_adaptBranchStateAux A H O_dec qD (le_refl qD))

/-- Compile `A` into a fixed-schedule `InteractiveQAlg` using `A.budget r` round-robin passes over
`L` in block `r`. -/
noncomputable def compileAdaptiveSchedQAlg (L : List ι) :
    InteractiveQAlg ι dom outBits (SimW (ι := ι) outBits W) Q Resp qD where
  initState := embedWithUniform A.initState
  initState_norm := by rw [embedWithUniform_norm, A.initState_norm]
  sched r := repeatList L (A.budget r)
  blockUnitaries r τ := compileAdaptBlockUnitaries L (A.budget r) (A.blockUnitaries r τ)
  blockUnitaries_unitary r τ k :=
    compileAdaptBlockUnitaries_isUnitary L (A.budget r) (A.blockUnitaries r τ)
      (A.blockUnitaries_unitary r τ) k
  queryExtract r s := A.queryExtract r (s.1, (s.2.1, s.2.2.1))
  outProj τ := liftSimOp (A.outProj τ)
  outProj_isProj τ := liftSimOp_isProj (A.outProj_isProj τ)

omit [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)] [Fintype W] [DecidableEq W]
  [Fintype Q] [Fintype Resp] in
/-- Coordinate projection on `(reg, w, sel)` commutes with `embedWithUniform`. -/
private theorem coordProj_embedWithUniform (f : MultiReg dom outBits (W × Option ι) → Q) (q : Q)
    (ψ : QState (MultiReg dom outBits (W × Option ι))) :
    coordProj {s : MultiReg dom outBits (SimW (ι := ι) outBits W) |
        f (s.1, (s.2.1, s.2.2.1)) = q} (embedWithUniform ψ) =
      embedWithUniform (coordProj {t | f t = q} ψ) := by
  ext ⟨reg, w, sel, yAnc⟩
  by_cases h : f (reg, (w, sel)) = q <;> simp [h]

/-- Exact branch-state simulation between `compileAdaptiveSchedQAlg L A` and `A` after `r`
classical rounds. -/
theorem adaptiveSched_branchState_eq (L : List ι) (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L) :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → Q),
      branchStateAux (compileAdaptiveSchedQAlg A L) H O_dec r hr qs =
        embedWithUniform (adaptBranchStateAux A H O_dec r hr qs)
  | 0, _, _ => by
    dsimp only [branchStateAux, compileAdaptiveSchedQAlg, adaptBranchStateAux]
    exact runBlockOp_compileAdaptBlock_embedWithUniform H L hnd hmem _ _ _
  | r + 1, hr, qs => by
    have ih := adaptiveSched_branchState_eq L hnd hmem r (Nat.le_of_succ_le hr)
      (fun k => qs k.castSucc)
    change runBlockOp H (repeatList L (A.budget ⟨r + 1, Nat.lt_succ_of_le hr⟩))
        (compileAdaptBlockUnitaries L (A.budget ⟨r + 1, Nat.lt_succ_of_le hr⟩)
          (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs)))
        (coordProj {s : MultiReg dom outBits (SimW (ι := ι) outBits W) |
            A.queryExtract ⟨r, hr⟩ (s.1, (s.2.1, s.2.2.1)) = qs (Fin.last r)}
          (branchStateAux (compileAdaptiveSchedQAlg A L) H O_dec r (Nat.le_of_succ_le hr)
            (fun k => qs k.castSucc))) =
      embedWithUniform
        (runAdaptBlock H (A.budget ⟨r + 1, Nat.lt_succ_of_le hr⟩)
          (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
          (coordProj {t | A.queryExtract ⟨r, hr⟩ t = qs (Fin.last r)}
            (adaptBranchStateAux A H O_dec r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc))))
    rw [ih, coordProj_embedWithUniform (A.queryExtract ⟨r, hr⟩) (qs (Fin.last r))]
    exact runBlockOp_compileAdaptBlock_embedWithUniform H L hnd hmem _ _ _

/-- **Exact fixed-schedule simulation theorem.** For any complete duplicate-free oracle list `L`,
`compileAdaptiveSchedQAlg A L` achieves the exact same acceptance probability as the adaptive
superposition-schedule adversary `A` with zero error. -/
theorem adaptiveSched_sim_to_fixedSched_eq (L : List ι) (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L) :
    interactiveProb (compileAdaptiveSchedQAlg A L) H O_dec = adaptiveSchedProb A H O_dec := by
  unfold interactiveProb adaptiveSchedProb
  refine Finset.sum_congr rfl fun qs _ => ?_
  dsimp only [runInteractiveQAlg, runAdaptiveSchedQAlg]
  rw [adaptiveSched_branchState_eq A H O_dec L hnd hmem qD (le_refl qD) qs]
  exact measProb_liftSimOp_embedWithUniform _ _

/-- **Explicit padded query counts.** Compiling `A` with complete duplicate-free list `L` makes
`∑ r, A.budget r` queries to every individual oracle `i : ι`, `A.budget r * L.length` queries in
block `r`, and `(∑ r, A.budget r) * L.length` total oracle queries across all blocks. -/
theorem adaptiveSched_padded_query_counts (L : List ι) (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L) :
    (∀ i : ι, totalQueryCount (compileAdaptiveSchedQAlg A L).sched i =
        ∑ r : Fin (qD + 1), A.budget r) ∧
    (∀ r : Fin (qD + 1), ((compileAdaptiveSchedQAlg A L).sched r).length =
        A.budget r * L.length) ∧
    (∑ i : ι, totalQueryCount (compileAdaptiveSchedQAlg A L).sched i =
        (∑ r : Fin (qD + 1), A.budget r) * L.length) := by
  have hper : ∀ i : ι, totalQueryCount (compileAdaptiveSchedQAlg A L).sched i =
      ∑ r : Fin (qD + 1), A.budget r := fun i =>
    Finset.sum_congr rfl fun r _ => repeatList_count_of_nodup_mem hnd (hmem i) (A.budget r)
  have hlen : ∀ r : Fin (qD + 1), ((compileAdaptiveSchedQAlg A L).sched r).length =
      A.budget r * L.length := fun r => repeatList_length L (A.budget r)
  have hcard : Fintype.card ι = L.length := by
    have hfin : L.toFinset = Finset.univ := by ext i; simp [hmem i]
    rw [← Finset.card_univ, ← hfin, List.toFinset_card_of_nodup hnd]
  have htot : ∑ i : ι, totalQueryCount (compileAdaptiveSchedQAlg A L).sched i =
      (∑ r : Fin (qD + 1), A.budget r) * L.length := by
    simp_rw [hper]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact mul_comm _ _
  exact ⟨hper, hlen, htot⟩

end AdaptiveExec

/-! ## Classically-controlled adaptive-schedule adversaries (`ClassSchedQAlg`) -/

/-- Reassociate `MultiReg dom outBits (W × Option ι)` to expose the selector register on the
right. -/
def selSplitEquiv {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W : Type) :
    MultiReg dom outBits (W × Option ι) ≃ MultiReg dom outBits W × Option ι where
  toFun t := ((t.1, t.2.1), t.2.2)
  invFun p := (p.1.1, (p.1.2, p.2))
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Lift an operator on `MultiReg dom outBits W` to `MultiReg dom outBits (W × Option ι)` via
`selSplitEquiv`. -/
def liftSelOp {ι : Type} {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (U : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)) :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)) :=
  conjUnitary (selSplitEquiv dom outBits W).symm (liftLeft U)

/-- `liftSelOp` preserves unitarity. -/
theorem liftSelOp_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    {U : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)}
    (hU : IsUnitary U) : IsUnitary (liftSelOp (ι := ι) U) :=
  conjUnitary_isUnitary _ (liftLeft_isUnitary hU)

/-- `liftSelOp` preserves orthogonal projectors. -/
theorem liftSelOp_isProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    {P : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)}
    (hP : IsProj P) : IsProj (liftSelOp (ι := ι) P) :=
  conjUnitary_isProj _ (ctrlFiberOp_isProj fun _ => hP)

/-- Embed a state on `MultiReg dom outBits W` with its selector register set to `s`. -/
def embedSel {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (s : Option ι) (ψ : QState (MultiReg dom outBits W)) :
    QState (MultiReg dom outBits (W × Option ι)) :=
  WithLp.toLp 2 fun t => if t.2.2 = s then ψ (t.1, t.2.1) else 0

/-- Coordinatewise evaluation of `embedSel s ψ`. -/
@[simp] theorem embedSel_apply {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {W : Type} (s : Option ι) (ψ : QState (MultiReg dom outBits W))
    (reg : (j : ι) → dom j × BitVec (outBits j)) (w : W) (sel : Option ι) :
    embedSel s ψ (reg, (w, sel)) = if sel = s then ψ (reg, w) else 0 := rfl

/-- `embedSel s` preserves state norms. -/
theorem embedSel_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (s : Option ι) (ψ : QState (MultiReg dom outBits W)) :
    ‖embedSel s ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedSel s ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [QState.norm_sq_eq]
    rw [Fintype.sum_equiv (selSplitEquiv dom outBits W) _
        (fun p => ‖if p.2 = s then ψ p.1 else 0‖ ^ 2) (fun ⟨_, _, _⟩ => rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single s]
    · simp
    · intro sel _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ s) h
  nlinarith [norm_nonneg (embedSel s ψ), norm_nonneg ψ]

/-- `liftSelOp` commutes with `embedSel s`. -/
@[simp] theorem liftSelOp_embedSel {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {W : Type} (U : QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
    (s : Option ι) (ψ : QState (MultiReg dom outBits W)) :
    liftSelOp U (embedSel s ψ) = embedSel s (U ψ) := by
  ext ⟨reg, w, sel⟩
  change U (WithLp.toLp 2 fun t => embedSel s ψ (t.1, (t.2, sel))) (reg, w) =
    if sel = s then U ψ (reg, w) else 0
  by_cases h : sel = s
  · simp only [h, ↓reduceIte]
    have heq : (WithLp.toLp 2 fun t : MultiReg dom outBits W =>
        embedSel s ψ (t.1, (t.2, s))) = ψ := by
      ext ⟨_, _⟩; simp
    rw [heq]
  · simp only [h, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun t : MultiReg dom outBits W =>
        embedSel s ψ (t.1, (t.2, sel))) = 0 := by
      ext ⟨_, _⟩; simp [h]
    rw [hzero, map_zero]; rfl

/-- Unitary basis involution swapping selector values `s₁` and `s₂`. -/
def swapSel {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (s₁ s₂ : Option ι) :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)) :=
  involUnitary fun t => (t.1, (t.2.1, Equiv.swap s₁ s₂ t.2.2))

/-- `swapSel s₁ s₂` is unitary. -/
theorem swapSel_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (s₁ s₂ : Option ι) :
    IsUnitary (swapSel (dom := dom) (outBits := outBits) (W := W) s₁ s₂) :=
  involUnitary_isUnitary' fun ⟨_, _, _⟩ => by simp [Equiv.swap_apply_self]

/-- `swapSel s₁ s₂` moves an `embedSel s₁` state cleanly to `embedSel s₂`. -/
@[simp] theorem swapSel_embedSel {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {W : Type} (s₁ s₂ : Option ι) (ψ : QState (MultiReg dom outBits W)) :
    swapSel s₁ s₂ (embedSel s₁ ψ) = embedSel s₂ ψ := by
  ext ⟨reg, w, sel⟩
  simp only [swapSel, involUnitary_apply, embedSel_apply]
  have hiff : Equiv.swap s₁ s₂ sel = s₁ ↔ sel = s₂ := by
    constructor
    · intro h
      have := congrArg (Equiv.swap s₁ s₂) h
      simpa [Equiv.swap_apply_self] using this
    · intro h; rw [h]; exact Equiv.swap_apply_right s₁ s₂
  by_cases h : sel = s₂
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- `selectXorOracle H` acts as `multiXorOracle i (H i)` on `embedSel (some i)`. -/
@[simp] theorem selectXorOracle_embedSel_some {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (i : ι) (ψ : QState (MultiReg dom outBits W)) :
    selectXorOracle H (embedSel (some i) ψ) = embedSel (some i) (multiXorOracle i (H i) ψ) := by
  ext ⟨reg, w, sel⟩
  cases sel with
  | none => rfl
  | some j => by_cases h : j = i <;> [subst h; skip] <;> simp [*]

/-- `selectXorOracle H` acts as identity on `embedSel none`. -/
@[simp] theorem selectXorOracle_embedSel_none {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (ψ : QState (MultiReg dom outBits W)) :
    selectXorOracle H (embedSel none ψ) = embedSel none ψ := by
  ext ⟨reg, w, sel⟩
  cases sel <;> simp

/-- Interactive multi-oracle adversary whose classical oracle schedule `schedOf r τ` may depend
dynamically on the classical transcript `τ` up to total length `budget r` in block `r`. -/
structure ClassSchedQAlg (ι : Type) [Fintype ι] [DecidableEq ι]
    (dom : ι → Type) [∀ i, Fintype (dom i)] [∀ i, DecidableEq (dom i)]
    (outBits : ι → ℕ) (W Q Resp : Type)
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    (qD : ℕ) where
  /-- Initial quantum state before block `0`. -/
  initState : QState (MultiReg dom outBits W)
  /-- Unit-norm certificate for `initState`. -/
  initState_norm : ‖initState‖ = 1
  /-- Maximum number of oracle queries allowed in block `r`. -/
  budget : Fin (qD + 1) → ℕ
  /-- Dynamic oracle schedule chosen from the prior classical transcript `τ`. -/
  schedOf : (r : Fin (qD + 1)) → Transcript Q Resp r.val → List ι
  /-- Every dynamically chosen schedule fits inside `budget r`. -/
  schedOf_len_le : ∀ r τ, (schedOf r τ).length ≤ budget r
  /-- Classically-controlled block unitaries for the chosen schedule `schedOf r τ`. -/
  blockUnitaries : (r : Fin (qD + 1)) → (τ : Transcript Q Resp r.val) →
    Fin ((schedOf r τ).length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  /-- Every block transition operator is unitary. -/
  blockUnitaries_unitary : ∀ r τ k, IsUnitary (blockUnitaries r τ k)
  /-- Classical query readout measured after block `r < qD`. -/
  queryExtract : Fin qD → MultiReg dom outBits W → Q
  /-- Final output projector conditioned on the full transcript. -/
  outProj : Transcript Q Resp qD →
    (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  /-- Every output projector is orthogonal. -/
  outProj_isProj : ∀ τ, IsProj (outProj τ)

/-- Pad a classically-controlled block's unitaries up to budget `K` by toggling the selector
between `none` and `some L[k]` around each real query and leaving it at `none` on padding slots. -/
def padClassBlockUnitaries {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {W : Type} (L : List ι) (K : ℕ)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (k : Fin (K + 1)) :
    QState (MultiReg dom outBits (W × Option ι)) →ₗ[ℂ]
      QState (MultiReg dom outBits (W × Option ι)) :=
  if hk : k.val ≤ L.length then
    let sIn : Option ι := if h0 : 0 < k.val then some (L[k.val - 1]'(by omega)) else none
    let sOut : Option ι := if hlt : k.val < L.length then some (L[k.val]'hlt) else none
    (swapSel none sOut).comp ((liftSelOp (U ⟨k.val, Nat.lt_succ_of_le hk⟩)).comp (swapSel sIn none))
  else LinearMap.id

/-- Every transition operator in `padClassBlockUnitaries` is unitary. -/
theorem padClassBlockUnitaries_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (L : List ι) (K : ℕ)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (hU : ∀ j, IsUnitary (U j)) (k : Fin (K + 1)) :
    IsUnitary (padClassBlockUnitaries L K U k) := by
  unfold padClassBlockUnitaries
  by_cases hk : k.val ≤ L.length
  · simp only [hk, ↓reduceDIte]
    exact (swapSel_isUnitary _ _).comp ((liftSelOp_isUnitary (hU _)).comp (swapSel_isUnitary _ _))
  · simp only [hk, ↓reduceDIte]
    exact IsUnitary.id

/-- Through the first `n ≤ L.length` steps, `padClassBlockUnitaries` matches `runBlockOpAux`
with the selector holding the next oracle `some L[n]` (or `none` at `n = L.length`). -/
private theorem runAdaptBlockAux_padClass_le {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (L : List ι) (K : ℕ) (hlen : L.length ≤ K)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (ψ : QState (MultiReg dom outBits W)) :
    ∀ (n : ℕ) (hn : n ≤ L.length),
      runAdaptBlockAux H (padClassBlockUnitaries L K U) n (Nat.le_trans hn hlen)
        (embedSel none ψ) =
      embedSel (if hlt : n < L.length then some (L[n]'hlt) else none)
        (runBlockOpAux H L U n hn ψ)
  | 0, hn => by
    simp only [runAdaptBlockAux, runBlockOpAux, padClassBlockUnitaries, Nat.zero_le, ↓reduceDIte,
      lt_self_iff_false, LinearMap.comp_apply, swapSel_embedSel, liftSelOp_embedSel]
  | n + 1, hn => by
    have hlt : n < L.length := Nat.lt_of_succ_le hn
    have ih := runAdaptBlockAux_padClass_le H L K hlen U ψ n (Nat.le_of_succ_le hn)
    change (padClassBlockUnitaries L K U ⟨n + 1, Nat.lt_succ_of_le (Nat.le_trans hn hlen)⟩)
      (selectXorOracle H
        (runAdaptBlockAux H (padClassBlockUnitaries L K U) n
          (Nat.le_of_succ_le (Nat.le_trans hn hlen)) (embedSel none ψ))) =
      embedSel (if hlt' : n + 1 < L.length then some (L[n + 1]'hlt') else none)
        ((U ⟨n + 1, Nat.lt_succ_of_le hn⟩)
          (multiXorOracle (L[n]'hlt) (H (L[n]'hlt))
            (runBlockOpAux H L U n (Nat.le_of_succ_le hn) ψ)))
    rw [ih]
    simp only [hlt, ↓reduceDIte, selectXorOracle_embedSel_some, padClassBlockUnitaries, hn,
      Nat.zero_lt_succ, Nat.add_sub_cancel, LinearMap.comp_apply,
      swapSel_embedSel, liftSelOp_embedSel]

/-- Beyond `L.length`, `padClassBlockUnitaries` preserves `embedSel none (runBlockOp H L U ψ)`. -/
private theorem runAdaptBlockAux_padClass_ge_aux {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (L : List ι) (K : ℕ) (hlen : L.length ≤ K)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (ψ : QState (MultiReg dom outBits W)) :
    ∀ (d : ℕ) (hd : L.length + d ≤ K),
      runAdaptBlockAux H (padClassBlockUnitaries L K U) (L.length + d) hd (embedSel none ψ) =
      embedSel none (runBlockOp H L U ψ)
  | 0, _ => by
    simpa [runBlockOp] using
      runAdaptBlockAux_padClass_le H L K hlen U ψ L.length (le_refl L.length)
  | d + 1, hd => by
    have hnotle : ¬ L.length + (d + 1) ≤ L.length := by omega
    have hstep :
        runAdaptBlockAux H (padClassBlockUnitaries L K U) (L.length + (d + 1)) hd
          (embedSel none ψ) =
        (padClassBlockUnitaries L K U ⟨L.length + (d + 1), Nat.lt_succ_of_le hd⟩)
          (selectXorOracle H
            (runAdaptBlockAux H (padClassBlockUnitaries L K U) (L.length + d)
              (Nat.le_of_succ_le hd) (embedSel none ψ))) := rfl
    rw [hstep, runAdaptBlockAux_padClass_ge_aux H L K hlen U ψ d (Nat.le_of_succ_le hd)]
    simp [selectXorOracle_embedSel_none, padClassBlockUnitaries, hnotle]

/-- Executing `padClassBlockUnitaries` for budget `K ≥ L.length` matches `runBlockOp H L U` exactly
and restores the selector register to `none`. -/
theorem runAdaptBlock_padClass_embedSel {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (L : List ι) (K : ℕ) (hlen : L.length ≤ K)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (ψ : QState (MultiReg dom outBits W)) :
    runAdaptBlock H K (padClassBlockUnitaries L K U) (embedSel none ψ) =
      embedSel none (runBlockOp H L U ψ) := by
  have h := runAdaptBlockAux_padClass_ge_aux H L K hlen U ψ (K - L.length) (by omega)
  have heq : ∀ (a b : ℕ) (ha : a ≤ K) (hb : b ≤ K), a = b →
      runAdaptBlockAux H (padClassBlockUnitaries L K U) a ha (embedSel none ψ) =
        runAdaptBlockAux H (padClassBlockUnitaries L K U) b hb (embedSel none ψ) := by
    rintro a _ ha hb rfl; rfl
  exact (heq K (L.length + (K - L.length)) (le_refl K) (by omega) (by omega)).trans h

section ClassExec

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : ClassSchedQAlg ι dom outBits W Q Resp qD)
  (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)

/-- Unnormalized post-measurement state of `ClassSchedQAlg` after block `r` on history `qs`. -/
def classBranchStateAux : (r : ℕ) → (hr : r ≤ qD) → (Fin r → Q) → QState (MultiReg dom outBits W)
  | 0, _, _ => runBlockOp H (A.schedOf ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0)
      (A.blockUnitaries ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0) A.initState
  | r + 1, hr, qs =>
      let τ := realizeTranscript hr O_dec qs
      runBlockOp H (A.schedOf ⟨r + 1, Nat.lt_succ_of_le hr⟩ τ)
        (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ τ)
        (coordProj {s | A.queryExtract ⟨r, hr⟩ s = qs (Fin.last r)}
          (classBranchStateAux r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc)))

/-- Final unnormalized branch state of `ClassSchedQAlg` after all `qD` classical rounds. -/
def runClassSchedQAlg (qs : Fin qD → Q) : QState (MultiReg dom outBits W) :=
  classBranchStateAux A H O_dec qD (le_refl qD) qs

/-- Total acceptance probability of `ClassSchedQAlg` against `H` and classical oracle `O_dec`. -/
noncomputable def classSchedProb : ℝ :=
  ∑ qs : Fin qD → Q, measProb (A.outProj (realizeTranscript (le_refl qD) O_dec qs))
    (runClassSchedQAlg A H O_dec qs)

/-- Embed any classically-controlled dynamic-schedule adversary into `AdaptiveSchedQAlg`. -/
def ClassSchedQAlg.toAdaptiveSchedQAlg : AdaptiveSchedQAlg ι dom outBits W Q Resp qD where
  initState := embedSel none A.initState
  initState_norm := by rw [embedSel_norm, A.initState_norm]
  budget := A.budget
  blockUnitaries r τ := padClassBlockUnitaries (A.schedOf r τ) (A.budget r) (A.blockUnitaries r τ)
  blockUnitaries_unitary r τ k :=
    padClassBlockUnitaries_isUnitary (A.schedOf r τ) (A.budget r) (A.blockUnitaries r τ)
      (A.blockUnitaries_unitary r τ) k
  queryExtract r t := A.queryExtract r (t.1, t.2.1)
  outProj τ := liftSelOp (A.outProj τ)
  outProj_isProj τ := liftSelOp_isProj (A.outProj_isProj τ)

omit [Fintype ι] [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)] [Fintype W] [DecidableEq W]
  [Fintype Q] [Fintype Resp] in
/-- Coordinate projection on `(reg, w)` commutes with `embedSel none`. -/
private theorem coordProj_embedSel (f : MultiReg dom outBits W → Q) (q : Q)
    (ψ : QState (MultiReg dom outBits W)) :
    coordProj {t : MultiReg dom outBits (W × Option ι) | f (t.1, t.2.1) = q} (embedSel none ψ) =
      embedSel none (coordProj {s | f s = q} ψ) := by
  ext ⟨reg, w, sel⟩
  cases sel with
  | some _ => simp
  | none => by_cases h : f (reg, w) = q <;> simp [h]

/-- After `r` rounds, `A.toAdaptiveSchedQAlg` equals `embedSel none` applied to
`classBranchStateAux A`. -/
private theorem classSched_toAdaptive_branchState_eq :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → Q),
      adaptBranchStateAux A.toAdaptiveSchedQAlg H O_dec r hr qs =
        embedSel none (classBranchStateAux A H O_dec r hr qs)
  | 0, _, _ => by
    dsimp only [adaptBranchStateAux, ClassSchedQAlg.toAdaptiveSchedQAlg, classBranchStateAux]
    exact runAdaptBlock_padClass_embedSel H _ _ (A.schedOf_len_le _ _) _ _
  | r + 1, hr, qs => by
    have ih := classSched_toAdaptive_branchState_eq r (Nat.le_of_succ_le hr)
      (fun k => qs k.castSucc)
    change runAdaptBlock H (A.budget ⟨r + 1, Nat.lt_succ_of_le hr⟩)
        (padClassBlockUnitaries
          (A.schedOf ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
          (A.budget ⟨r + 1, Nat.lt_succ_of_le hr⟩)
          (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs)))
        (coordProj {t : MultiReg dom outBits (W × Option ι) |
            A.queryExtract ⟨r, hr⟩ (t.1, t.2.1) = qs (Fin.last r)}
          (adaptBranchStateAux A.toAdaptiveSchedQAlg H O_dec r (Nat.le_of_succ_le hr)
            (fun k => qs k.castSucc))) =
      embedSel none
        (runBlockOp H
          (A.schedOf ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
          (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
          (coordProj {s | A.queryExtract ⟨r, hr⟩ s = qs (Fin.last r)}
            (classBranchStateAux A H O_dec r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc))))
    rw [ih, coordProj_embedSel (A.queryExtract ⟨r, hr⟩) (qs (Fin.last r))]
    exact runAdaptBlock_padClass_embedSel H _ _ (A.schedOf_len_le _ _) _ _

/-- Embedding `ClassSchedQAlg` into `AdaptiveSchedQAlg` preserves acceptance probability exactly. -/
theorem classSched_toAdaptive_prob_eq :
    adaptiveSchedProb A.toAdaptiveSchedQAlg H O_dec = classSchedProb A H O_dec := by
  unfold adaptiveSchedProb classSchedProb
  refine Finset.sum_congr rfl fun qs _ => ?_
  dsimp only [runAdaptiveSchedQAlg, runClassSchedQAlg]
  rw [classSched_toAdaptive_branchState_eq A H O_dec qD (le_refl qD) qs]
  unfold measProb
  dsimp only [ClassSchedQAlg.toAdaptiveSchedQAlg]
  rw [liftSelOp_embedSel, embedSel_norm]

/-- **Exact fixed-schedule simulation for classically-controlled schedules.** Compiling
`A.toAdaptiveSchedQAlg` with any complete duplicate-free list `L` preserves `classSchedProb` with
zero error. -/
theorem classSched_sim_to_fixedSched_eq (L : List ι) (hnd : L.Nodup) (hmem : ∀ i : ι, i ∈ L) :
    interactiveProb (compileAdaptiveSchedQAlg A.toAdaptiveSchedQAlg L) H O_dec =
      classSchedProb A H O_dec := by
  rw [adaptiveSched_sim_to_fixedSched_eq A.toAdaptiveSchedQAlg H O_dec L hnd hmem,
    classSched_toAdaptive_prob_eq A H O_dec]

end ClassExec

/-! ## Xiphos 7-oracle specialization and unlinkability instantiation -/

/-- Local `Fintype` instance for `DecapQuery T` wired to `instFintypeDecapQuery`. -/
local instance instFintypeDecapQueryAdaptive (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

/-- Local `Fintype` instance for `U12Outcome α` wired to `instFintypeU12Outcome`. -/
local instance instFintypeU12OutcomeAdaptive (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-- Fixed canonical ordering of all seven Xiphos random oracles. -/
def allXiphosOracles : List XiphosOracleId :=
  [.H_div, .H_ct, .H_ss, .H_fb, .H_pk, .H_FO, .H_KDF]

/-- `allXiphosOracles` has length `7`. -/
@[simp] theorem allXiphosOracles_length : allXiphosOracles.length = 7 := rfl

/-- `allXiphosOracles` contains no duplicate oracle names. -/
theorem allXiphosOracles_nodup : allXiphosOracles.Nodup := by
  decide

/-- Every Xiphos oracle ID appears in `allXiphosOracles`. -/
theorem mem_allXiphosOracles (i : XiphosOracleId) : i ∈ allXiphosOracles := by
  cases i <;> decide

/-- Adaptive-schedule interactive 7-oracle Xiphos adversary choosing which oracle (or `none`) to
query in quantum superposition up to `budget r` slots per round. -/
structure AdaptiveSchedXiphosQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Maximum adaptive oracle queries per block. -/
  budget : Fin (qD + 1) → ℕ
  /-- Initial quantum state conditioned on `PublicView T M`. -/
  initStateOf : PublicView T M →
    QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId))
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  /-- Classically-controlled block unitaries conditioned on view and transcript. -/
  blockUnitariesOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note) r.val → Fin (budget r + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  /-- Classical query readout measured after block `r < qD`. -/
  queryExtractOf : PublicView T M → Fin qD →
    MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId) → DecapQuery T
  /-- Final output projector conditioned on view and transcript. -/
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ pv τ, IsProj (outProjOf pv τ)

section XiphosSpec

variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Specialize `AdaptiveSchedXiphosQAdv` on a concrete public view into an `AdaptiveSchedQAlg`. -/
def AdaptiveSchedXiphosQAdv.toAdaptiveSchedQAlg
    (A : AdaptiveSchedXiphosQAdv T M m qD W) (pv : PublicView T M) :
    AdaptiveSchedQAlg XiphosOracleId (xiphosQDom T) (fun _ => m)
      W (DecapQuery T) (U12Outcome T.Note) qD where
  initState := A.initStateOf pv
  initState_norm := A.initStateOf_norm pv
  budget := A.budget
  blockUnitaries := A.blockUnitariesOf pv
  blockUnitaries_unitary := A.blockUnitariesOf_unitary pv
  queryExtract := A.queryExtractOf pv
  outProj := A.outProjOf pv
  outProj_isProj := A.outProjOf_isProj pv

/-- Compile `AdaptiveSchedXiphosQAdv` into a fixed-schedule `InteractiveXiphosQAdv` using
`A.budget r` round-robin passes over all seven Xiphos oracles per block. -/
noncomputable def AdaptiveSchedXiphosQAdv.toInteractiveXiphosQAdv
    (A : AdaptiveSchedXiphosQAdv T M m qD W) :
    InteractiveXiphosQAdv T M m qD
      (SimW (ι := XiphosOracleId) (fun _ => m) W) where
  sched r := repeatList allXiphosOracles (A.budget r)
  initStateOf pv := embedWithUniform (A.initStateOf pv)
  initStateOf_norm pv := by rw [embedWithUniform_norm, A.initStateOf_norm pv]
  blockUnitariesOf pv r τ :=
    compileAdaptBlockUnitaries allXiphosOracles (A.budget r) (A.blockUnitariesOf pv r τ)
  blockUnitariesOf_unitary pv r τ k :=
    compileAdaptBlockUnitaries_isUnitary allXiphosOracles (A.budget r)
      (A.blockUnitariesOf pv r τ) (A.blockUnitariesOf_unitary pv r τ) k
  queryExtractOf pv r s := A.queryExtractOf pv r (s.1, (s.2.1, s.2.2.1))
  outProjOf pv τ := liftSimOp (A.outProjOf pv τ)
  outProjOf_isProj pv τ := liftSimOp_isProj (A.outProjOf_isProj pv τ)

/-- Exact simulation equality between `AdaptiveSchedXiphosQAdv` and its compiled fixed-schedule
`InteractiveXiphosQAdv` on every view, oracle table family, and classical oracle. -/
theorem adaptiveSchedXiphos_sim_eq (A : AdaptiveSchedXiphosQAdv T M m qD W)
    (pv : PublicView T M)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    interactiveProb (A.toInteractiveXiphosQAdv.toInteractiveQAlg pv) H O_dec =
      adaptiveSchedProb (A.toAdaptiveSchedQAlg pv) H O_dec :=
  adaptiveSched_sim_to_fixedSched_eq (A.toAdaptiveSchedQAlg pv) H O_dec
    allXiphosOracles allXiphosOracles_nodup mem_allXiphosOracles

/-- Explicit padded query counts for `AdaptiveSchedXiphosQAdv.toInteractiveXiphosQAdv`:
`∑ r, A.budget r` calls per oracle, `7 * A.budget r` calls per block, and `7 * ∑ r, A.budget r`
total oracle calls. -/
theorem adaptiveSchedXiphos_padded_query_counts (A : AdaptiveSchedXiphosQAdv T M m qD W) :
    (∀ i : XiphosOracleId, A.toInteractiveXiphosQAdv.qRO i = ∑ r : Fin (qD + 1), A.budget r) ∧
    (∀ r : Fin (qD + 1), (A.toInteractiveXiphosQAdv.sched r).length = 7 * A.budget r) ∧
    (∑ i : XiphosOracleId, A.toInteractiveXiphosQAdv.qRO i =
      7 * ∑ r : Fin (qD + 1), A.budget r) := by
  have hper : ∀ i : XiphosOracleId,
      A.toInteractiveXiphosQAdv.qRO i = ∑ r : Fin (qD + 1), A.budget r := fun i => by
    unfold InteractiveXiphosQAdv.qRO totalQueryCount AdaptiveSchedXiphosQAdv.toInteractiveXiphosQAdv
    exact Finset.sum_congr rfl fun r _ =>
      repeatList_count_of_nodup_mem allXiphosOracles_nodup (mem_allXiphosOracles i) (A.budget r)
  have hlen : ∀ r : Fin (qD + 1),
      (A.toInteractiveXiphosQAdv.sched r).length = 7 * A.budget r := fun r => by
    change (repeatList allXiphosOracles (A.budget r)).length = 7 * A.budget r
    rw [repeatList_length, allXiphosOracles_length, mul_comm]
  have hcard : Fintype.card XiphosOracleId = 7 := by
    have hfin : allXiphosOracles.toFinset = Finset.univ := by
      ext i; simp [mem_allXiphosOracles i]
    rw [← Finset.card_univ, ← hfin, List.toFinset_card_of_nodup allXiphosOracles_nodup]
    rfl
  refine ⟨hper, hlen, ?_⟩
  simp_rw [hper]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rfl

end XiphosSpec

/-- View- and transcript-dependent classically-scheduled interactive 7-oracle Xiphos adversary. -/
structure ClassSchedXiphosQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Maximum oracle queries allowed per block across all views and transcripts. -/
  budget : Fin (qD + 1) → ℕ
  /-- Dynamic oracle schedule chosen from the public view and prior classical transcript. -/
  schedOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note) r.val → List XiphosOracleId
  /-- Every dynamically chosen schedule fits inside `budget r`. -/
  schedOf_len_le : ∀ pv r τ, (schedOf pv r τ).length ≤ budget r
  /-- Initial quantum state conditioned on `PublicView T M`. -/
  initStateOf : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  /-- Classically-controlled block unitaries conditioned on view and transcript. -/
  blockUnitariesOf : (pv : PublicView T M) → (r : Fin (qD + 1)) →
    (τ : Transcript (DecapQuery T) (U12Outcome T.Note) r.val) → Fin ((schedOf pv r τ).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  /-- Classical query readout measured after block `r < qD`. -/
  queryExtractOf : PublicView T M → Fin qD →
    MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T
  /-- Final output projector conditioned on view and transcript. -/
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ pv τ, IsProj (outProjOf pv τ)

section ClassXiphosSpec

variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Specialize `ClassSchedXiphosQAdv` on a concrete public view into a `ClassSchedQAlg`. -/
def ClassSchedXiphosQAdv.toClassSchedQAlg
    (A : ClassSchedXiphosQAdv T M m qD W) (pv : PublicView T M) :
    ClassSchedQAlg XiphosOracleId (xiphosQDom T) (fun _ => m)
      W (DecapQuery T) (U12Outcome T.Note) qD where
  initState := A.initStateOf pv
  initState_norm := A.initStateOf_norm pv
  budget := A.budget
  schedOf := A.schedOf pv
  schedOf_len_le := A.schedOf_len_le pv
  blockUnitaries := A.blockUnitariesOf pv
  blockUnitaries_unitary := A.blockUnitariesOf_unitary pv
  queryExtract := A.queryExtractOf pv
  outProj := A.outProjOf pv
  outProj_isProj := A.outProjOf_isProj pv

/-- Embed `ClassSchedXiphosQAdv` into `AdaptiveSchedXiphosQAdv`. -/
def ClassSchedXiphosQAdv.toAdaptiveSchedXiphosQAdv
    (A : ClassSchedXiphosQAdv T M m qD W) :
    AdaptiveSchedXiphosQAdv T M m qD W where
  budget := A.budget
  initStateOf pv := embedSel none (A.initStateOf pv)
  initStateOf_norm pv := by rw [embedSel_norm, A.initStateOf_norm pv]
  blockUnitariesOf pv r τ :=
    padClassBlockUnitaries (A.schedOf pv r τ) (A.budget r) (A.blockUnitariesOf pv r τ)
  blockUnitariesOf_unitary pv r τ k :=
    padClassBlockUnitaries_isUnitary (A.schedOf pv r τ) (A.budget r)
      (A.blockUnitariesOf pv r τ) (A.blockUnitariesOf_unitary pv r τ) k
  queryExtractOf pv r t := A.queryExtractOf pv r (t.1, t.2.1)
  outProjOf pv τ := liftSelOp (A.outProjOf pv τ)
  outProjOf_isProj pv τ := liftSelOp_isProj (A.outProjOf_isProj pv τ)

/-- Explicit padded query counts for a compiled `ClassSchedXiphosQAdv`:
`∑ r, A.budget r` calls per oracle, `7 * A.budget r` calls per block, and `7 * ∑ r, A.budget r`
total oracle calls. -/
theorem classSchedXiphos_padded_query_counts (A : ClassSchedXiphosQAdv T M m qD W) :
    let Afix := A.toAdaptiveSchedXiphosQAdv.toInteractiveXiphosQAdv
    (∀ i : XiphosOracleId, Afix.qRO i = ∑ r : Fin (qD + 1), A.budget r) ∧
    (∀ r : Fin (qD + 1), (Afix.sched r).length = 7 * A.budget r) ∧
    (∑ i : XiphosOracleId, Afix.qRO i = 7 * ∑ r : Fin (qD + 1), A.budget r) := by
  simpa [ClassSchedXiphosQAdv.toAdaptiveSchedXiphosQAdv] using
    adaptiveSchedXiphos_padded_query_counts A.toAdaptiveSchedXiphosQAdv

/-- Exact simulation equality from a view- and transcript-dependent `ClassSchedXiphosQAdv` to its
compiled fixed-schedule `InteractiveXiphosQAdv`. -/
theorem classSchedXiphos_sim_eq (A : ClassSchedXiphosQAdv T M m qD W)
    (pv : PublicView T M)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    interactiveProb (A.toAdaptiveSchedXiphosQAdv.toInteractiveXiphosQAdv.toInteractiveQAlg pv)
        H O_dec =
      classSchedProb (A.toClassSchedQAlg pv) H O_dec :=
  classSched_sim_to_fixedSched_eq (A.toClassSchedQAlg pv) H O_dec
    allXiphosOracles allXiphosOracles_nodup mem_allXiphosOracles

end ClassXiphosSpec

/-- Adaptive-schedule unlinkability adversary (`qD = 0`) choosing oracle queries in quantum
superposition up to `budget 0` slots. -/
structure AdaptiveSchedUnlinkQAdv (T : XiphosTypes) (Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (M m : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Maximum adaptive oracle queries in the single block. -/
  budget : Fin 1 → ℕ
  /-- Initial quantum state conditioned on `UnlinkabilityView`. -/
  initStateOf : UnlinkabilityView Matrix Sample M →
    QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId))
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ view, ‖initStateOf view‖ = 1
  /-- Block transition unitaries conditioned on view and empty transcript. -/
  blockUnitariesOf : UnlinkabilityView Matrix Sample M → (r : Fin 1) →
    Transcript Unit Unit r.val → Fin (budget r + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ view r τ k, IsUnitary (blockUnitariesOf view r τ k)
  /-- Final output projector conditioned on view and empty transcript. -/
  outProjOf : UnlinkabilityView Matrix Sample M → Transcript Unit Unit 0 →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) (W × Option XiphosOracleId)))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ view τ, IsProj (outProjOf view τ)

/-- View-dependent classically-scheduled unlinkability adversary (`qD = 0`). -/
structure ClassSchedUnlinkQAdv (T : XiphosTypes) (Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (M m : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Maximum oracle queries allowed across all views. -/
  budget : Fin 1 → ℕ
  /-- Oracle query schedule chosen as a function of the unlinkability view. -/
  schedOf : UnlinkabilityView Matrix Sample M → Fin 1 → List XiphosOracleId
  /-- Every view-selected schedule fits inside `budget r`. -/
  schedOf_len_le : ∀ view r, (schedOf view r).length ≤ budget r
  /-- Initial quantum state conditioned on `UnlinkabilityView`. -/
  initStateOf : UnlinkabilityView Matrix Sample M →
    QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ view, ‖initStateOf view‖ = 1
  /-- Block transition unitaries conditioned on view and empty transcript. -/
  blockUnitariesOf : (view : UnlinkabilityView Matrix Sample M) → (r : Fin 1) →
    Transcript Unit Unit r.val → Fin ((schedOf view r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ view r τ k, IsUnitary (blockUnitariesOf view r τ k)
  /-- Final output projector conditioned on view and empty transcript. -/
  outProjOf : UnlinkabilityView Matrix Sample M → Transcript Unit Unit 0 →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ view τ, IsProj (outProjOf view τ)

section UnlinkSpec

variable {T : XiphosTypes} {Matrix Sample : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Specialize `AdaptiveSchedUnlinkQAdv` on a view into an `AdaptiveSchedQAlg`. -/
def AdaptiveSchedUnlinkQAdv.toAdaptiveSchedQAlg
    (A : AdaptiveSchedUnlinkQAdv T Matrix Sample M m W)
    (view : UnlinkabilityView Matrix Sample M) :
    AdaptiveSchedQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W Unit Unit 0 where
  initState := A.initStateOf view
  initState_norm := A.initStateOf_norm view
  budget := A.budget
  blockUnitaries := A.blockUnitariesOf view
  blockUnitaries_unitary := A.blockUnitariesOf_unitary view
  queryExtract k := Fin.elim0 k
  outProj := A.outProjOf view
  outProj_isProj := A.outProjOf_isProj view

/-- Compile `AdaptiveSchedUnlinkQAdv` into a fixed-schedule `InteractiveUnlinkQAdv`. -/
noncomputable def AdaptiveSchedUnlinkQAdv.toInteractiveUnlinkQAdv
    (A : AdaptiveSchedUnlinkQAdv T Matrix Sample M m W) :
    InteractiveUnlinkQAdv T Matrix Sample M m
      (SimW (ι := XiphosOracleId) (fun _ => m) W) where
  sched r := repeatList allXiphosOracles (A.budget r)
  initStateOf view := embedWithUniform (A.initStateOf view)
  initStateOf_norm view := by rw [embedWithUniform_norm, A.initStateOf_norm view]
  blockUnitariesOf view r τ :=
    compileAdaptBlockUnitaries allXiphosOracles (A.budget r) (A.blockUnitariesOf view r τ)
  blockUnitariesOf_unitary view r τ k :=
    compileAdaptBlockUnitaries_isUnitary allXiphosOracles (A.budget r)
      (A.blockUnitariesOf view r τ) (A.blockUnitariesOf_unitary view r τ) k
  outProjOf view τ := liftSimOp (A.outProjOf view τ)
  outProjOf_isProj view τ := liftSimOp_isProj (A.outProjOf_isProj view τ)

/-- Exact simulation equality on `guessCorrectProb` for `AdaptiveSchedUnlinkQAdv`. -/
theorem adaptiveSchedUnlink_sim_eq
    (A : AdaptiveSchedUnlinkQAdv T Matrix Sample M m W)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
    A.toInteractiveUnlinkQAdv.guessCorrectProb H view b =
      let p := adaptiveSchedProb (A.toAdaptiveSchedQAlg view) H (fun k => Fin.elim0 k)
      if b then p else 1 - p := by
  unfold InteractiveUnlinkQAdv.guessCorrectProb
  rw [show interactiveProb (A.toInteractiveUnlinkQAdv.toInteractiveQAlg view) H
        (fun k => Fin.elim0 k) =
      adaptiveSchedProb (A.toAdaptiveSchedQAlg view) H (fun k => Fin.elim0 k) from
    adaptiveSched_sim_to_fixedSched_eq (A.toAdaptiveSchedQAlg view) H (fun k => Fin.elim0 k)
      allXiphosOracles allXiphosOracles_nodup mem_allXiphosOracles]

/-- Exact padded query count for `AdaptiveSchedUnlinkQAdv.toInteractiveUnlinkQAdv`: each oracle
(in particular `.H_div`) gets `A.budget 0` calls, and total calls across all 7 oracles equal
`7 * A.budget 0`. -/
theorem adaptiveSchedUnlink_padded_query_counts
    (A : AdaptiveSchedUnlinkQAdv T Matrix Sample M m W) :
    (∀ i : XiphosOracleId, totalQueryCount A.toInteractiveUnlinkQAdv.sched i = A.budget 0) ∧
    (∑ i : XiphosOracleId, totalQueryCount A.toInteractiveUnlinkQAdv.sched i = 7 * A.budget 0) := by
  have hper : ∀ i : XiphosOracleId,
      totalQueryCount A.toInteractiveUnlinkQAdv.sched i = A.budget 0 := fun i => by
    unfold totalQueryCount AdaptiveSchedUnlinkQAdv.toInteractiveUnlinkQAdv
    simp [repeatList_count_of_nodup_mem allXiphosOracles_nodup (mem_allXiphosOracles i)]
  refine ⟨hper, ?_⟩
  simp_rw [hper]
  have hcard : Fintype.card XiphosOracleId = 7 := by
    have hfin : allXiphosOracles.toFinset = Finset.univ := by
      ext i; simp [mem_allXiphosOracles i]
    rw [← Finset.card_univ, ← hfin, List.toFinset_card_of_nodup allXiphosOracles_nodup]
    rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rfl

/-- Embed `ClassSchedUnlinkQAdv` into `AdaptiveSchedUnlinkQAdv`. -/
def ClassSchedUnlinkQAdv.toAdaptiveSchedUnlinkQAdv
    (A : ClassSchedUnlinkQAdv T Matrix Sample M m W) :
    AdaptiveSchedUnlinkQAdv T Matrix Sample M m W where
  budget := A.budget
  initStateOf view := embedSel none (A.initStateOf view)
  initStateOf_norm view := by rw [embedSel_norm, A.initStateOf_norm view]
  blockUnitariesOf view r τ :=
    padClassBlockUnitaries (A.schedOf view r) (A.budget r) (A.blockUnitariesOf view r τ)
  blockUnitariesOf_unitary view r τ k :=
    padClassBlockUnitaries_isUnitary (A.schedOf view r) (A.budget r)
      (A.blockUnitariesOf view r τ) (A.blockUnitariesOf_unitary view r τ) k
  outProjOf view τ := liftSelOp (A.outProjOf view τ)
  outProjOf_isProj view τ := liftSelOp_isProj (A.outProjOf_isProj view τ)

/-- Specialize `ClassSchedUnlinkQAdv` on a view into a `ClassSchedQAlg`. -/
def ClassSchedUnlinkQAdv.toClassSchedQAlg
    (A : ClassSchedUnlinkQAdv T Matrix Sample M m W)
    (view : UnlinkabilityView Matrix Sample M) :
    ClassSchedQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W Unit Unit 0 where
  initState := A.initStateOf view
  initState_norm := A.initStateOf_norm view
  budget := A.budget
  schedOf r _ := A.schedOf view r
  schedOf_len_le r _ := A.schedOf_len_le view r
  blockUnitaries := A.blockUnitariesOf view
  blockUnitaries_unitary := A.blockUnitariesOf_unitary view
  queryExtract k := Fin.elim0 k
  outProj := A.outProjOf view
  outProj_isProj := A.outProjOf_isProj view

/-- Exact simulation equality on `guessCorrectProb` for a view-dependent `ClassSchedUnlinkQAdv`. -/
theorem classSchedUnlink_sim_eq
    (A : ClassSchedUnlinkQAdv T Matrix Sample M m W)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
    A.toAdaptiveSchedUnlinkQAdv.toInteractiveUnlinkQAdv.guessCorrectProb H view b =
      let p := classSchedProb (A.toClassSchedQAlg view) H (fun k => Fin.elim0 k)
      if b then p else 1 - p := by
  rw [adaptiveSchedUnlink_sim_eq]
  have hp :
      adaptiveSchedProb (A.toAdaptiveSchedUnlinkQAdv.toAdaptiveSchedQAlg view) H
        (fun k => Fin.elim0 k) =
      classSchedProb (A.toClassSchedQAlg view) H (fun k => Fin.elim0 k) :=
    classSched_toAdaptive_prob_eq (A.toClassSchedQAlg view) H (fun k => Fin.elim0 k)
  dsimp only
  rw [hp]

/-- **Adaptive-schedule wire-PK `(ρ, b)` unlinkability bound.** Applies
`xiphos_interactive_qrom_seeded_unlinkability_prob_le` to the compiled fixed-schedule adversary;
the O2H term uses `A.budget 0` (`1×` the total adaptive slot budget across all seven oracles,
`7×` total padded calls). Inherits `ms0 = ms1` scored as `0` and fixed `baseTables` from
`InteractiveQROM` (see `SharedTableUnlink` for the shared-table extension). -/
theorem adaptiveSchedUnlink_seeded_prob_le {Secret MatrixE : Type}
    [Fintype Secret] [DecidableEq T.Div]
    [Fintype MatrixE] [Nonempty MatrixE] [Fintype Sample] [Nonempty Sample]
    (E : InteractiveSeededUnlinkEnv T Secret MatrixE Sample M m)
    (A : AdaptiveSchedUnlinkQAdv T T.Seed Sample M m W) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    let Afix := A.toInteractiveUnlinkQAdv
    E.probQromGuessNoColl Afix ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (A.budget 0 : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) M (unlinkSeededMlwrAdv E Afix))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist1 T.Seed Sample M (unlinkSeededMlwrAdv E Afix))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have h := xiphos_interactive_qrom_seeded_unlinkability_prob_le E A.toInteractiveUnlinkQAdv
  rwa [(adaptiveSchedUnlink_padded_query_counts A).1 .H_div] at h

/-- **Classically view-dependent wire-PK `(ρ, b)` unlinkability bound.** Inherits `ms0 = ms1`
scored as `0` and fixed `baseTables` from `InteractiveQROM` (see `SharedTableUnlink` for the
shared-table extension). -/
theorem classSchedUnlink_seeded_prob_le {Secret MatrixE : Type}
    [Fintype Secret] [DecidableEq T.Div]
    [Fintype MatrixE] [Nonempty MatrixE] [Fintype Sample] [Nonempty Sample]
    (E : InteractiveSeededUnlinkEnv T Secret MatrixE Sample M m)
    (A : ClassSchedUnlinkQAdv T T.Seed Sample M m W) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    let Afix := A.toAdaptiveSchedUnlinkQAdv.toInteractiveUnlinkQAdv
    E.probQromGuessNoColl Afix ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (A.budget 0 : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) M (unlinkSeededMlwrAdv E Afix))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist1 T.Seed Sample M (unlinkSeededMlwrAdv E Afix))).toReal :=
  by simpa [ClassSchedUnlinkQAdv.toAdaptiveSchedUnlinkQAdv] using
    adaptiveSchedUnlink_seeded_prob_le E A.toAdaptiveSchedUnlinkQAdv

end UnlinkSpec

/-! ## Concrete non-vacuity witnesses -/

/-- Coordinatewise evaluation of a computational basis state `QState.basis x`. -/
private theorem basis_apply {α : Type*} [DecidableEq α] (x y : α) :
    QState.basis x y = if y = x then 1 else 0 := by
  simp [QState.basis]

/-- Minimal finite `XiphosTypes` instance with heterogeneous oracle domains (`Bool`, `Bool × Bool`,
`Bool × (Bool × Bool)`, `Bool × Unit`). -/
abbrev adaptWitnessTypes : XiphosTypes where
  Seed := Bool
  Div := Unit
  Msg := Bool
  CtHash := Bool
  PkHash := Bool
  SharedSecret := Bool
  FoRand := Bool
  Pk := Bool
  Ct := Bool
  ClassicalIvk := Unit
  ClassicalSS := Bool
  Epk := Bool
  AeadKey := Bool
  AeadCt := Unit
  Plaintext := Unit
  Note := Unit
  SecretVec := Unit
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

/-- All-zero default register assignment for `adaptWitnessTypes` with `1`-bit oracle outputs. -/
def witnessZeroReg : (i : XiphosOracleId) → xiphosQDom adaptWitnessTypes i × BitVec 1
  | .H_div => ((false, ()), 0#1)
  | .H_ct => (false, 0#1)
  | .H_ss => ((false, false), 0#1)
  | .H_fb => ((false, false), 0#1)
  | .H_pk => (false, 0#1)
  | .H_FO => ((false, false), 0#1)
  | .H_KDF => ((false, (false, false)), 0#1)

/-- Concrete table family where `.H_pk` and `.H_ss` return `1#1`, `.H_FO` and `.H_KDF` return `0#1`,
and all other oracles return `0#1`. -/
def witnessTables : MultiTables XiphosOracleId (xiphosQDom adaptWitnessTypes) (fun _ => 1)
  | .H_pk, _ => 1#1
  | .H_ss, _ => 1#1
  | _, _ => 0#1

/-- Helper flipping a single oracle register's `1`-bit answer with `1#1` is an involution. -/
private theorem update_xor_one_eq_iff {ι : Type} [DecidableEq ι] {dom : ι → Type}
    (i : ι) (r₁ r₂ : (j : ι) → dom j × BitVec 1) :
    Function.update r₁ i ((r₁ i).1, (r₁ i).2 ^^^ 1#1) = r₂ ↔
      r₁ = Function.update r₂ i ((r₂ i).1, (r₂ i).2 ^^^ 1#1) := by
  constructor
  · intro h
    have h' := congrArg (fun r => Function.update r i ((r i).1, (r i).2 ^^^ 1#1)) h
    simpa [Function.update_self, Function.update_idem, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero] using h'
  · intro h
    subst h
    simp [Function.update_self, Function.update_idem, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]

/-- Concrete transcript-dependent `ClassSchedQAlg` (`qD = 1`, `budget = fun _ => 1`): queries
`.H_pk` in round `0`, sends `(reg .H_pk).2` as its classical query to `O_dec`, then queries `.H_ss`
if `O_dec` returns `false` and `.H_KDF` if `O_dec` returns `true`. -/
noncomputable def transcriptWitnessAdv :
    ClassSchedQAlg XiphosOracleId (xiphosQDom adaptWitnessTypes) (fun _ => 1) Unit Bool Bool 1 where
  initState := QState.basis (witnessZeroReg, ())
  initState_norm := QState.norm_basis _
  budget _ := 1
  schedOf r τ :=
    match r with
    | ⟨0, _⟩ => [.H_pk]
    | ⟨_ + 1, _⟩ => if (τ ⟨0, Nat.zero_lt_succ _⟩).2 then [.H_KDF] else [.H_ss]
  schedOf_len_le r τ := by
    cases r with
    | mk v hv =>
      cases v with
      | zero => simp
      | succ n => dsimp only; split_ifs <;> simp
  blockUnitaries _ _ _ := LinearMap.id
  blockUnitaries_unitary _ _ _ := IsUnitary.id
  queryExtract _ s := (s.1 .H_pk).2 != 0#1
  outProj τ :=
    coordProj {s |
      if (τ ⟨0, Nat.zero_lt_succ _⟩).2 then (s.1 .H_KDF).2 = 1#1 else (s.1 .H_ss).2 = 1#1}
  outProj_isProj _ := coordProj_isProj _

/-- `transcriptWitnessAdv` genuinely changes its round-1 oracle name depending on the transcript. -/
theorem transcriptWitnessAdv_sched_depends_on_transcript :
    transcriptWitnessAdv.schedOf ⟨1, by decide⟩ (fun _ => (true, false)) ≠
      transcriptWitnessAdv.schedOf ⟨1, by decide⟩ (fun _ => (true, true)) := by
  simp [transcriptWitnessAdv]

/-- On `witnessTables`, `transcriptWitnessAdv` accepts with probability `1` when `O_dec` returns
`false` and `0` when `O_dec` returns `true`. -/
private theorem classSchedProb_transcriptWitness (b : Bool) :
    classSchedProb transcriptWitnessAdv witnessTables (fun _ _ => b) =
      if b then 0 else 1 := by
  let regPk := Function.update witnessZeroReg .H_pk ((witnessZeroReg .H_pk).1, 1#1)
  have hregPk_eq :
      Function.update witnessZeroReg XiphosOracleId.H_pk
        ((witnessZeroReg XiphosOracleId.H_pk).1, (witnessZeroReg XiphosOracleId.H_pk).2 ^^^ 1#1) =
      regPk := by
    simp [regPk, witnessZeroReg]
  have h0 : classBranchStateAux transcriptWitnessAdv witnessTables (fun _ _ => b) 0
      (Nat.zero_le 1) Fin.elim0 = QState.basis (regPk, ()) := by
    ext ⟨reg, w⟩
    change (QState.basis (witnessZeroReg, ()))
      (Function.update reg XiphosOracleId.H_pk ((reg XiphosOracleId.H_pk).1,
        (reg XiphosOracleId.H_pk).2 ^^^ 1#1), w) =
      (QState.basis (regPk, ())) (reg, w)
    simp only [basis_apply, Prod.mk.injEq, and_true, update_xor_one_eq_iff, hregPk_eq]
  have h1 : ∀ qs : Fin 1 → Bool,
      runClassSchedQAlg transcriptWitnessAdv witnessTables (fun _ _ => b) qs =
        if qs 0 = true then
          if b then multiXorOracle .H_KDF (witnessTables .H_KDF) (QState.basis (regPk, ()))
          else multiXorOracle .H_ss (witnessTables .H_ss) (QState.basis (regPk, ()))
        else 0 := fun qs => by
    have hprev :
        runBlockOp witnessTables (transcriptWitnessAdv.schedOf ⟨0, by omega⟩ Fin.elim0)
          (transcriptWitnessAdv.blockUnitaries ⟨0, by omega⟩ Fin.elim0)
          transcriptWitnessAdv.initState = QState.basis (regPk, ()) := h0
    dsimp only [runClassSchedQAlg, classBranchStateAux]
    rw [hprev]
    have hproj :
        coordProj {s | transcriptWitnessAdv.queryExtract ⟨0, by omega⟩ s = qs (Fin.last 0)}
          (QState.basis (regPk, ())) =
        if qs 0 = true then QState.basis (regPk, ()) else 0 := by
      ext ⟨reg, w⟩
      have hval : (regPk .H_pk).2 = 1#1 := by simp [regPk]
      by_cases hqs : qs 0 = true
      · simp only [coordProj_apply, Set.mem_ofPred_eq, transcriptWitnessAdv, basis_apply,
          Prod.mk.injEq, and_true, Fin.last, hqs, ↓reduceIte]
        by_cases hr : reg = regPk
        · subst hr; simp [hval, hqs]
        · simp [hr]
      · simp only [coordProj_apply, Set.mem_ofPred_eq, transcriptWitnessAdv, basis_apply,
          Prod.mk.injEq, and_true, Fin.last]
        rw [ite_eq_right hqs]
        by_cases hr : reg = regPk
        · subst hr; simp [hval, hqs]
        · simp [hr]
    rw [hproj]
    by_cases hqs : qs 0 = true
    · simp only [hqs, ↓reduceIte]
      cases b <;>
        simp [transcriptWitnessAdv, realizeTranscript, runBlockOp, runBlockOpAux]
    · simp [hqs]
  unfold classSchedProb
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun q => measProb (transcriptWitnessAdv.outProj
          (realizeTranscript (le_refl 1) (fun _ _ => b) (fun _ => q)))
        (runClassSchedQAlg transcriptWitnessAdv witnessTables (fun _ _ => b) (fun _ => q)))
      (fun qs => by
        congr 1),
    Fintype.sum_bool]
  simp_rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte, measProb, map_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  cases b
  · have hregSs_eq :
        Function.update regPk XiphosOracleId.H_ss
          ((regPk XiphosOracleId.H_ss).1, (regPk XiphosOracleId.H_ss).2 ^^^ 1#1) =
        Function.update regPk XiphosOracleId.H_ss ((regPk XiphosOracleId.H_ss).1, 1#1) := by
      simp [regPk, witnessZeroReg]
    have hstate : multiXorOracle .H_ss (witnessTables .H_ss) (QState.basis (regPk, ())) =
        QState.basis (Function.update regPk .H_ss ((regPk .H_ss).1, 1#1), ()) := by
      ext ⟨reg, w⟩
      change (QState.basis (regPk, ()))
        (Function.update reg XiphosOracleId.H_ss ((reg XiphosOracleId.H_ss).1,
          (reg XiphosOracleId.H_ss).2 ^^^ 1#1), w) =
        (QState.basis (Function.update regPk .H_ss ((regPk .H_ss).1, 1#1), ())) (reg, w)
      simp only [basis_apply, Prod.mk.injEq, and_true, update_xor_one_eq_iff, hregSs_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hstate]
    have hproj :
        transcriptWitnessAdv.outProj
          (realizeTranscript (le_refl 1) (fun _ _ => false) (fun _ => true))
          (QState.basis (Function.update regPk .H_ss ((regPk .H_ss).1, 1#1), ())) =
        QState.basis (Function.update regPk .H_ss ((regPk .H_ss).1, 1#1), ()) := by
      ext ⟨reg, w⟩
      by_cases h : reg = Function.update regPk .H_ss ((regPk .H_ss).1, 1#1)
      · subst h
        simp [transcriptWitnessAdv, realizeTranscript]
      · simp [transcriptWitnessAdv, realizeTranscript, basis_apply, h]
    rw [hproj, QState.norm_basis, one_pow]
  · have hstate : multiXorOracle .H_KDF (witnessTables .H_KDF) (QState.basis (regPk, ())) =
        QState.basis (regPk, ()) := by
      ext ⟨reg, w⟩
      simp [witnessTables]
    simp only [↓reduceIte]
    rw [hstate]
    have hproj :
        transcriptWitnessAdv.outProj
          (realizeTranscript (le_refl 1) (fun _ _ => true) (fun _ => true))
          (QState.basis (regPk, ())) = 0 := by
      ext ⟨reg, w⟩
      by_cases h : reg = regPk
      · subst h
        simp [transcriptWitnessAdv, realizeTranscript, regPk, witnessZeroReg]
      · simp [transcriptWitnessAdv, realizeTranscript, basis_apply, h]
    rw [hproj, norm_zero, zero_pow two_ne_zero]

/-- Non-vacuity check: the compiled fixed-schedule simulator matches `transcriptWitnessAdv`
exactly (probability `1` when `O_dec` returns `false`, `0` when `true`), using `2` calls per
oracle (`14` total). -/
theorem transcriptWitnessAdv_compiled_check :
    let compiled := compileAdaptiveSchedQAlg transcriptWitnessAdv.toAdaptiveSchedQAlg
      allXiphosOracles
    interactiveProb compiled witnessTables (fun _ _ => false) = 1 ∧
    interactiveProb compiled witnessTables (fun _ _ => true) = 0 ∧
    (∀ i : XiphosOracleId, totalQueryCount compiled.sched i = 2) ∧
    (∑ i : XiphosOracleId, totalQueryCount compiled.sched i = 14) := by
  intro compiled
  have hsim := fun b =>
    classSched_sim_to_fixedSched_eq transcriptWitnessAdv witnessTables (fun _ _ => b)
      allXiphosOracles allXiphosOracles_nodup mem_allXiphosOracles
  have hcnt := adaptiveSched_padded_query_counts
    transcriptWitnessAdv.toAdaptiveSchedQAlg allXiphosOracles
    allXiphosOracles_nodup mem_allXiphosOracles
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsim false, classSchedProb_transcriptWitness false]; simp
  · rw [hsim true, classSchedProb_transcriptWitness true]; simp
  · intro i
    simpa [compiled, ClassSchedQAlg.toAdaptiveSchedQAlg, transcriptWitnessAdv] using hcnt.1 i
  · simpa [compiled, ClassSchedQAlg.toAdaptiveSchedQAlg, transcriptWitnessAdv] using hcnt.2.2

/-- Equal superposition over the two heterogeneous-domain selector states `some .H_pk` (domain
`Bool`) and `some .H_FO` (domain `Bool × Bool`). -/
noncomputable def superposWitnessInit :
    QState (MultiReg (xiphosQDom adaptWitnessTypes) (fun _ => 1) (Unit × Option XiphosOracleId)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (QState.basis (witnessZeroReg, ((), some .H_pk)) +
     QState.basis (witnessZeroReg, ((), some .H_FO)))

/-- `superposWitnessInit` has unit norm. -/
theorem norm_superposWitnessInit : ‖superposWitnessInit‖ = 1 := by
  let a := (witnessZeroReg, ((), some XiphosOracleId.H_pk))
  let b := (witnessZeroReg, ((), some XiphosOracleId.H_FO))
  have hne : a ≠ b := by
    intro h
    have := congrArg (fun t => t.2.2) h
    simp [a, b] at this
  have hsq : ‖QState.basis a + QState.basis b‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), QState.norm_basis, QState.norm_basis,
      show ⟪QState.basis a, QState.basis b⟫_ℂ = 0 by
        simp [QState.basis, EuclideanSpace.inner_single_left, hne]]
    norm_num
  have hnorm_sum : ‖QState.basis a + QState.basis b‖ = Real.sqrt 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg (QState.basis a + QState.basis b), Real.sqrt_nonneg 2]
  change ‖((Real.sqrt 2 : ℂ)⁻¹) • (QState.basis a + QState.basis b)‖ = 1
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm_sum]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Concrete `AdaptiveSchedQAlg` querying `.H_pk` and `.H_FO` in equal quantum superposition
(`budget 0 = 1`, `qD = 0`). -/
noncomputable def superposWitnessAdv :
    AdaptiveSchedQAlg XiphosOracleId (xiphosQDom adaptWitnessTypes) (fun _ => 1)
      Unit Unit Unit 0 where
  initState := superposWitnessInit
  initState_norm := norm_superposWitnessInit
  budget _ := 1
  blockUnitaries _ _ _ := LinearMap.id
  blockUnitaries_unitary _ _ _ := IsUnitary.id
  queryExtract k := Fin.elim0 k
  outProj _ :=
    coordProj {t |
      (t.2.2 = some .H_pk ∧ (t.1 .H_pk).2 = 1#1) ∨
      (t.2.2 = some .H_FO ∧ (t.1 .H_FO).2 = 1#1)}
  outProj_isProj _ := coordProj_isProj _

/-- Non-vacuity check: `superposWitnessAdv` places nonzero amplitude on both `.H_pk` and `.H_FO`,
and its compiled fixed-schedule simulator achieves exact acceptance probability `1 / 2` on
`witnessTables` with `1` call per oracle (`7` total). -/
theorem superposWitnessAdv_compiled_check :
    let compiled := compileAdaptiveSchedQAlg superposWitnessAdv allXiphosOracles
    superposWitnessAdv.initState (witnessZeroReg, ((), some .H_pk)) ≠ 0 ∧
    superposWitnessAdv.initState (witnessZeroReg, ((), some .H_FO)) ≠ 0 ∧
    interactiveProb compiled witnessTables (fun k => Fin.elim0 k) = (1 / 2 : ℝ) ∧
    (∀ i : XiphosOracleId, totalQueryCount compiled.sched i = 1) ∧
    (∑ i : XiphosOracleId, totalQueryCount compiled.sched i = 7) := by
  intro compiled
  have hne_pk : superposWitnessAdv.initState (witnessZeroReg, ((), some .H_pk)) ≠ 0 := by
    change (((Real.sqrt 2 : ℂ)⁻¹) *
      (QState.basis (witnessZeroReg, ((), some XiphosOracleId.H_pk))
          (witnessZeroReg, ((), some XiphosOracleId.H_pk)) +
       QState.basis (witnessZeroReg, ((), some XiphosOracleId.H_FO))
          (witnessZeroReg, ((), some XiphosOracleId.H_pk)))) ≠ 0
    have h0 : (witnessZeroReg, ((), some XiphosOracleId.H_pk)) ≠
        (witnessZeroReg, ((), some XiphosOracleId.H_FO)) := by
      intro h; have := congrArg (fun t => t.2.2) h; simp at this
    simp [basis_apply, h0, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hne_fo : superposWitnessAdv.initState (witnessZeroReg, ((), some .H_FO)) ≠ 0 := by
    change (((Real.sqrt 2 : ℂ)⁻¹) *
      (QState.basis (witnessZeroReg, ((), some XiphosOracleId.H_pk))
          (witnessZeroReg, ((), some XiphosOracleId.H_FO)) +
       QState.basis (witnessZeroReg, ((), some XiphosOracleId.H_FO))
          (witnessZeroReg, ((), some XiphosOracleId.H_FO)))) ≠ 0
    have h0 : (witnessZeroReg, ((), some XiphosOracleId.H_FO)) ≠
        (witnessZeroReg, ((), some XiphosOracleId.H_pk)) := by
      intro h; have := congrArg (fun t => t.2.2) h; simp at this
    simp [basis_apply, h0, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  have hprob : adaptiveSchedProb superposWitnessAdv witnessTables (fun k => Fin.elim0 k) =
      (1 / 2 : ℝ) := by
    let regPk := Function.update witnessZeroReg .H_pk ((witnessZeroReg .H_pk).1, 1#1)
    let p1 := (regPk, ((), some XiphosOracleId.H_pk))
    let p2 := (witnessZeroReg, ((), some XiphosOracleId.H_FO))
    have hstate : runAdaptiveSchedQAlg superposWitnessAdv witnessTables
        (fun k => Fin.elim0 k) Fin.elim0 =
        ((Real.sqrt 2 : ℂ)⁻¹) • (QState.basis p1 + QState.basis p2) := by
      ext ⟨reg, w, sel⟩
      change selectXorOracle witnessTables superposWitnessInit (reg, (w, sel)) = _
      cases sel with
      | none =>
        simp [superposWitnessInit, basis_apply, p1, p2]
      | some o =>
        cases o <;>
          simp only [selectXorOracle_apply_some, superposWitnessInit, PiLp.smul_apply,
            PiLp.add_apply, smul_eq_mul, basis_apply, Prod.mk.injEq, Option.some.injEq,
            reduceCtorEq, and_false, and_true, ↓reduceIte, add_zero, zero_add, mul_zero, p1, p2]
        · have hregPk_eq :
              Function.update witnessZeroReg XiphosOracleId.H_pk
                ((witnessZeroReg XiphosOracleId.H_pk).1,
                 (witnessZeroReg XiphosOracleId.H_pk).2 ^^^ 1#1) = regPk := by
            simp [regPk, witnessZeroReg]
          simp only [witnessTables, update_xor_one_eq_iff, hregPk_eq]
        · simp [witnessTables]
    have hproj : superposWitnessAdv.outProj
        (realizeTranscript (le_refl 0) (fun k => Fin.elim0 k) Fin.elim0)
        (((Real.sqrt 2 : ℂ)⁻¹) • (QState.basis p1 + QState.basis p2)) =
        ((Real.sqrt 2 : ℂ)⁻¹) • QState.basis p1 := by
      ext ⟨reg, w, sel⟩
      cases sel with
      | none => simp [superposWitnessAdv, basis_apply, p1, p2]
      | some o =>
        cases o <;>
          simp only [superposWitnessAdv, coordProj_apply, Set.mem_ofPred_eq, PiLp.smul_apply,
            PiLp.add_apply, smul_eq_mul, basis_apply, Prod.mk.injEq, Option.some.injEq,
            reduceCtorEq, and_false, and_true, ↓reduceIte, add_zero, zero_add, mul_zero,
            true_and, false_and, or_false, false_or, p1, p2]
        · by_cases h : reg = regPk
          · subst h; simp [regPk]
          · simp [h]
        · by_cases h : reg = witnessZeroReg
          · subst h; simp [witnessZeroReg]
          · simp [h]
    unfold adaptiveSchedProb
    rw [show (Finset.univ : Finset (Fin 0 → Unit)) = {Fin.elim0} by
        ext _; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun k => Fin.elim0 k,
      Finset.sum_singleton, hstate]
    unfold measProb
    rw [hproj, norm_smul, QState.norm_basis, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsim := adaptiveSched_sim_to_fixedSched_eq superposWitnessAdv witnessTables
    (fun k => Fin.elim0 k) allXiphosOracles allXiphosOracles_nodup mem_allXiphosOracles
  have hcnt := adaptiveSched_padded_query_counts superposWitnessAdv allXiphosOracles
    allXiphosOracles_nodup mem_allXiphosOracles
  exact ⟨hne_pk, hne_fo, hsim.trans hprob,
    fun i => by simpa [compiled, superposWitnessAdv] using hcnt.1 i,
    by simpa [compiled, superposWitnessAdv] using hcnt.2.2⟩

/-- Concrete view-dependent `ClassSchedUnlinkQAdv` (`qD = 0`, `budget = fun _ => 1`): queries
`[.H_div]` when the challenge seed bit `view.2.2.1` is `false` and `[.H_pk]` when `true`. -/
noncomputable def viewWitnessUnlinkAdv :
    ClassSchedUnlinkQAdv adaptWitnessTypes Bool Unit 0 1 Unit where
  budget _ := 1
  schedOf view _ := if view.2.2.1 then [.H_pk] else [.H_div]
  schedOf_len_le view _ := by split_ifs <;> simp
  initStateOf _ := QState.basis (witnessZeroReg, ())
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  outProjOf _ _ := LinearMap.id
  outProjOf_isProj _ _ := ⟨rfl, fun _ _ => rfl⟩

/-- Non-vacuity check: `viewWitnessUnlinkAdv` chooses different schedules across public views,
while its compiled fixed-schedule adversary matches `guessCorrectProb` exactly with `1` call to
`.H_div` and `7` total calls. -/
theorem viewWitnessUnlinkAdv_check :
    let vF : UnlinkabilityView Bool Unit 0 :=
      ((Fin.elim0, Fin.elim0), (Fin.elim0, Fin.elim0), (false, ()))
    let vT : UnlinkabilityView Bool Unit 0 :=
      ((Fin.elim0, Fin.elim0), (Fin.elim0, Fin.elim0), (true, ()))
    let Afix := viewWitnessUnlinkAdv.toAdaptiveSchedUnlinkQAdv.toInteractiveUnlinkQAdv
    viewWitnessUnlinkAdv.schedOf vF 0 ≠ viewWitnessUnlinkAdv.schedOf vT 0 ∧
    Afix.guessCorrectProb witnessTables vF true =
      classSchedProb (viewWitnessUnlinkAdv.toClassSchedQAlg vF) witnessTables
        (fun k => Fin.elim0 k) ∧
    totalQueryCount Afix.sched .H_div = 1 ∧
    (∑ i : XiphosOracleId, totalQueryCount Afix.sched i = 7) := by
  intro vF vT Afix
  have hcnt := adaptiveSchedUnlink_padded_query_counts
    viewWitnessUnlinkAdv.toAdaptiveSchedUnlinkQAdv
  exact ⟨by decide,
    by simpa [Afix] using classSchedUnlink_sim_eq viewWitnessUnlinkAdv witnessTables vF true,
    by simpa [Afix, ClassSchedUnlinkQAdv.toAdaptiveSchedUnlinkQAdv, viewWitnessUnlinkAdv] using
      hcnt.1 .H_div,
    by simpa [Afix, ClassSchedUnlinkQAdv.toAdaptiveSchedUnlinkQAdv, viewWitnessUnlinkAdv] using
      hcnt.2⟩

end Xiphos.QROM
