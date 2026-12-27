module

public import Xiphos.QROM.Oracle
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# One-Way to Hiding (O2H) lemmas in the QROM

This module formalizes standard One-Way to Hiding (Unruh,
<a href="https://eprint.iacr.org/2013/606">Revocable Quantum Timed-Release Encryption</a>,
Theorem 3), semi-classical One-Way to Hiding (Ambainis–Hamburg–Unruh,
<a href="https://eprint.iacr.org/2018/904">Quantum Security Proofs Using Semi-classical
Oracles</a>, Theorem 3), and quantum hidden-point / hidden-prefix search bounds over
finite-dimensional complex Hilbert spaces.

## What is here

* **Hybrid-step telescope** (`qalgWith_diff_norm_le_sum_queryProj`,
  `qalg_diff_norm_le_sum_queryProj`): when two unitary oracles agree outside a subset `S ⊆ X`,
  the output-state distance after `q` queries is at most twice the sum of `‖queryProj S ψ_k‖`
  over the `q` pre-query states `ψ_k`.
* **Standard O2H** (`o2h_dist_prob_le`, `o2h_avg_dist_prob_le`, `o2h_bitVec_dist_prob_le`):
  Cauchy–Schwarz bounds both output-state distance and Born-rule distinguishing advantage by
  `2 * √(q * sumFindProb A H S)` (equivalently `2 * q * √(avgFindProb A H S)`).
* **Semi-Classical O2H** (`puncturedFindProb_eq_sum`, `semiclassical_o2h_norm_le`,
  `semiclassical_o2h_prob_le`, `semiclassical_o2h_punctured_prob_le`): puncturing the oracle with
  `queryProjCompl S` before each query satisfies the telescoping Pythagorean identity
  `1 - ‖runPunctured‖ ^ 2 = ∑ k, ‖queryProj S ψ'_k‖ ^ 2` and yields the tight AHU19 Theorem 3
  bound `2 * √(q * puncturedFindProb A H S)`.
* **Hidden-fiber, hidden-point, and hidden-prefix search** (`quantum_hidden_fiber_with_prob_le`,
  `quantum_hidden_point_prob_le`, `quantum_hidden_prefix_prob_le`, plus 256-bit specializations
  `quantum_hidden_point_256_prob_le` and `quantum_hidden_prefix_256_prob_le`): when a uniformly
  random hidden point or prefix is independent of `H`, distinguishing an oracle reprogrammed on
  that fiber from `H` has advantage at most `2 * q / √N` (`2 * q / 2 ^ 128` for 256-bit secrets).
-/

namespace Xiphos.QROM

/-! ## Cauchy–Schwarz helper for finite nonnegative sums -/

/-- Cauchy–Schwarz inequality in square-root form: for any nonnegative function `f : α → ℝ` on a
finite type `α`, `∑ a, f a ≤ √(|α| * ∑ a, f a ^ 2)`. -/
private theorem sum_le_sqrt_card_mul_sum_sq {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a : α, 0 ≤ f a) :
    ∑ a : α, f a ≤ Real.sqrt ((Fintype.card α : ℝ) * ∑ a : α, f a ^ 2) := by
  have hsum_nn : 0 ≤ ∑ a : α, f a := Finset.sum_nonneg fun a _ => hf a
  have hcs : (∑ a : α, f a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a : α, f a ^ 2 := by
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := f))
  calc
    ∑ a : α, f a = Real.sqrt ((∑ a : α, f a) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((Fintype.card α : ℝ) * ∑ a : α, f a ^ 2) := Real.sqrt_le_sqrt hcs

/-! ## Hybrid-step telescope and Standard O2H -/

/-- Prefix induction form of the hybrid-step telescope: after `n ≤ q` queries, the state
difference between two unitary oracles agreeing outside `S` is at most twice the sum of pre-query
projection norms on `S`. -/
private theorem stateBeforeQueryWith_diff_norm_le_sum {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ∀ (n : ℕ) (hn : n ≤ q),
      ‖stateBeforeQueryWith A O_G ⟨n, Nat.lt_succ_of_le hn⟩ -
        stateBeforeQueryWith A O_H ⟨n, Nat.lt_succ_of_le hn⟩‖ ≤
        2 * ∑ k : Fin n,
          ‖queryProj S (stateBeforeQueryWith A O_H ⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt hn)⟩)‖ := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le q)⟩ : Fin (q + 1)) = 0 := rfl
    rw [h0, stateBeforeQueryWith_zero, stateBeforeQueryWith_zero, sub_self, norm_zero]
    simp
  | succ n ih =>
    intro hn
    let k : Fin q := ⟨n, hn⟩
    have hk_succ : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (q + 1)) = k.succ := rfl
    have hk_cast : (⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ : Fin (q + 1)) = k.castSucc := rfl
    have hstep :
        ‖stateBeforeQueryWith A O_G k.succ - stateBeforeQueryWith A O_H k.succ‖ ≤
          ‖stateBeforeQueryWith A O_G k.castSucc - stateBeforeQueryWith A O_H k.castSucc‖ +
            2 * ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖ := by
      rw [stateBeforeQueryWith_succ, stateBeforeQueryWith_succ, (A.step_unitary k.succ).dist_eq]
      have hsplit :
          O_G (stateBeforeQueryWith A O_G k.castSucc) -
              O_H (stateBeforeQueryWith A O_H k.castSucc) =
            (O_G (stateBeforeQueryWith A O_G k.castSucc) -
                O_G (stateBeforeQueryWith A O_H k.castSucc)) +
              (O_G (stateBeforeQueryWith A O_H k.castSucc) -
                O_H (stateBeforeQueryWith A O_H k.castSucc)) := by abel
      rw [hsplit]
      calc
        ‖(O_G (stateBeforeQueryWith A O_G k.castSucc) -
              O_G (stateBeforeQueryWith A O_H k.castSucc)) +
            (O_G (stateBeforeQueryWith A O_H k.castSucc) -
              O_H (stateBeforeQueryWith A O_H k.castSucc))‖
            ≤ ‖O_G (stateBeforeQueryWith A O_G k.castSucc) -
                O_G (stateBeforeQueryWith A O_H k.castSucc)‖ +
              ‖O_G (stateBeforeQueryWith A O_H k.castSucc) -
                O_H (stateBeforeQueryWith A O_H k.castSucc)‖ := norm_add_le _ _
        _ = ‖stateBeforeQueryWith A O_G k.castSucc -
                stateBeforeQueryWith A O_H k.castSucc‖ +
              ‖O_G (stateBeforeQueryWith A O_H k.castSucc) -
                O_H (stateBeforeQueryWith A O_H k.castSucc)‖ := by rw [hG.dist_eq]
        _ ≤ ‖stateBeforeQueryWith A O_G k.castSucc -
                stateBeforeQueryWith A O_H k.castSucc‖ +
              2 * ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖ :=
            add_le_add (le_refl _) (norm_oracle_sub_le_of_agrees_outside hG hH hagree _)
    have hih := ih (Nat.le_of_succ_le hn)
    rw [hk_cast] at hih
    rw [hk_succ]
    calc
      ‖stateBeforeQueryWith A O_G k.succ - stateBeforeQueryWith A O_H k.succ‖
          ≤ ‖stateBeforeQueryWith A O_G k.castSucc - stateBeforeQueryWith A O_H k.castSucc‖ +
              2 * ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖ := hstep
      _ ≤ 2 * (∑ i : Fin n,
              ‖queryProj S (stateBeforeQueryWith A O_H
                ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hn))⟩)‖) +
            2 * ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖ :=
          add_le_add hih (le_refl _)
      _ = 2 * ∑ i : Fin (n + 1),
            ‖queryProj S (stateBeforeQueryWith A O_H
              ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hn)⟩)‖ := by
          rw [Fin.sum_univ_castSucc, mul_add]
          rfl

/-- **Hybrid-step telescope inequality (general unitary oracles).** If unitary oracles `O_G` and
`O_H` agree outside `S`, then the final output states of `A` differ in norm by at most
`2 * ∑ k : Fin q, ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖`. -/
theorem qalgWith_diff_norm_le_sum_queryProj {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤
      2 * ∑ k : Fin q, ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖ := by
  exact stateBeforeQueryWith_diff_norm_le_sum A hG hH hagree q (le_refl q)

/-- **Hybrid-step telescope inequality for `xorOracle`.** When `G` and `H` agree outside `S`,
`‖runQAlg A G - runQAlg A H‖ ≤ 2 * ∑ k : Fin q, ‖queryProj S (stateBeforeQuery A H k.castSucc)‖`. -/
theorem qalg_diff_norm_le_sum_queryProj {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) {G H : X → Y}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) :
    ‖runQAlg A G - runQAlg A H‖ ≤
      2 * ∑ k : Fin q, ‖queryProj S (stateBeforeQuery A H k.castSucc)‖ :=
  qalgWith_diff_norm_le_sum_queryProj A
    (xorOracle_isUnitary G) (xorOracle_isUnitary H) (xorOracle_agrees_outside hagree)

/-- Hybrid-step telescope inequality for `bitVecXorOracle`. -/
theorem qalgBitVec_diff_norm_le_sum_queryProj {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) {G H : X → BitVec m}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) :
    ‖runQAlgBitVec A G - runQAlgBitVec A H‖ ≤
      2 * ∑ k : Fin q, ‖queryProj S (stateBeforeQueryBitVec A H k.castSucc)‖ :=
  qalgWith_diff_norm_le_sum_queryProj A
    (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H)
    (bitVecXorOracle_agrees_outside hagree)

/-- Total squared query weight on `S` across all `q` queries of `A` against oracle `O`. -/
noncomputable def sumFindProbWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  ∑ k : Fin q, ‖queryProj S (stateBeforeQueryWith A O k.castSucc)‖ ^ 2

/-- Total squared query weight on `S` across all `q` queries of `A` against `xorOracle H`. -/
noncomputable def sumFindProb {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  sumFindProbWith A (xorOracle H) S

/-- Total squared query weight on `S` across all `q` queries of `A` against `bitVecXorOracle H`. -/
noncomputable def sumFindProbBitVec {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  sumFindProbWith A (bitVecXorOracle H) S

/-- Average per-query finding probability `sumFindProb A H S / q`, matching the extraction
probability of measuring a uniformly random query index `k ∈ Fin q`. -/
noncomputable def avgFindProb {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  sumFindProb A H S / (q : ℝ)

/-- `sumFindProbWith` is nonnegative as a sum of squares. -/
theorem sumFindProbWith_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] :
    0 ≤ sumFindProbWith A O S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `sumFindProb` is nonnegative. -/
theorem sumFindProb_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] :
    0 ≤ sumFindProb A H S :=
  sumFindProbWith_nonneg A (xorOracle H) S

/-- `avgFindProb` is nonnegative. -/
theorem avgFindProb_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] :
    0 ≤ avgFindProb A H S :=
  div_nonneg (sumFindProb_nonneg A H S) (Nat.cast_nonneg q)

/-- **Standard O2H norm bound (general unitary oracles).** If unitary oracles `O_G` and `O_H`
agree outside `S`, then `‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤ 2 * √(q * sumFindProbWith)`. -/
theorem o2h_with_norm_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProbWith A O_H S) := by
  have htel := qalgWith_diff_norm_le_sum_queryProj A hG hH hagree
  have hcs := sum_le_sqrt_card_mul_sum_sq
    (fun k : Fin q => ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖)
    (fun _ => norm_nonneg _)
  rw [Fintype.card_fin] at hcs
  exact htel.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))

/-- Standard O2H norm bound for `xorOracle`. -/
theorem o2h_norm_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) {G H : X → Y}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) :
    ‖runQAlg A G - runQAlg A H‖ ≤ 2 * Real.sqrt ((q : ℝ) * sumFindProb A H S) :=
  o2h_with_norm_le A (xorOracle_isUnitary G) (xorOracle_isUnitary H)
    (xorOracle_agrees_outside hagree)

/-- Standard O2H norm bound for `bitVecXorOracle`. -/
theorem o2h_bitVec_norm_le {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) {G H : X → BitVec m}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) :
    ‖runQAlgBitVec A G - runQAlgBitVec A H‖ ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProbBitVec A H S) :=
  o2h_with_norm_le A (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H)
    (bitVecXorOracle_agrees_outside hagree)

/-- **Standard One-Way to Hiding (general unitary oracles).** For any orthogonal measurement
projector `P` and unitary oracles `O_G`, `O_H` agreeing outside `S`, the distinguishing advantage
is at most `2 * √(q * sumFindProbWith A O_H S)`. -/
theorem o2h_with_dist_prob_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H) (hP : IsProj P)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    |measProb P (runQAlgWith A O_G) - measProb P (runQAlgWith A O_H)| ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProbWith A O_H S) := by
  have hnorm_eq : ‖runQAlgWith A O_G‖ = ‖runQAlgWith A O_H‖ := by
    rw [norm_runQAlgWith A hG, norm_runQAlgWith A hH]
  have hnorm_le : ‖runQAlgWith A O_G‖ ≤ 1 := by
    rw [norm_runQAlgWith A hG]
  exact (abs_measProb_sub_le_of_norm_eq hP hnorm_eq hnorm_le).trans
    (o2h_with_norm_le A hG hH hagree)

/-- **Standard One-Way to Hiding (`xorOracle`).** When `G` and `H` agree outside `S`, any
orthogonal projector `P` distinguishes `runQAlg A G` from `runQAlg A H` with advantage at most
`2 * √(q * sumFindProb A H S)`. -/
theorem o2h_dist_prob_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y]
    {q : ℕ} (A : QAlg X Y Z q) {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x : X, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runQAlg A H)| ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProb A H S) :=
  o2h_with_dist_prob_le A (xorOracle_isUnitary G) (xorOracle_isUnitary H) hP
    (xorOracle_agrees_outside hagree)

/-- **Standard One-Way to Hiding in average-extraction form.** Rewriting `sumFindProb` as
`q * avgFindProb` gives `|measProb P (runQAlg A G) - measProb P (runQAlg A H)| ≤ 2 * q * √(avgFindProb A H S)`. -/
theorem o2h_avg_dist_prob_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x : X, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runQAlg A H)| ≤
      2 * (q : ℝ) * Real.sqrt (avgFindProb A H S) := by
  have hbase := o2h_dist_prob_le A hP hagree
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using hbase
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hq_pos
    have hrewrite :
        Real.sqrt ((q : ℝ) * sumFindProb A H S) = (q : ℝ) * Real.sqrt (avgFindProb A H S) := by
      have hmul : (q : ℝ) * sumFindProb A H S = ((q : ℝ) ^ 2) * avgFindProb A H S := by
        dsimp [avgFindProb]
        field_simp [hq_ne]
      rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_nn]
    rw [hrewrite] at hbase
    linarith

/-- Standard One-Way to Hiding specialized to `bitVecXorOracle`. -/
theorem o2h_bitVec_dist_prob_le {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) {G H : X → BitVec m}
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x : X, x ∉ S → G x = H x) :
    |measProb P (runQAlgBitVec A G) - measProb P (runQAlgBitVec A H)| ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProbBitVec A H S) :=
  o2h_with_dist_prob_le A (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H) hP
    (bitVecXorOracle_agrees_outside hagree)

/-! ## Semi-Classical O2H (AHU19 Theorem 3) -/

/-- State of `A` after `k` calls to the semi-classical punctured oracle `O ∘ (I - queryProj S)`. -/
def puncturedStateBeforeQueryWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] (k : Fin (q + 1)) : QState (X × Y × Z) :=
  stateBeforeQueryWith A (O.comp (queryProjCompl S)) k

/-- Final unnormalized state of `A` after `q` calls to the punctured oracle
`O ∘ (I - queryProj S)` (the post-selected "never queried `S`" branch). -/
def runPuncturedWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : QState (X × Y × Z) :=
  runQAlgWith A (O.comp (queryProjCompl S))

/-- Total probability `1 - ‖runPuncturedWith A O S‖ ^ 2` that the semi-classical oracle
`O \ S` detects a query in `S` on at least one of the `q` queries. -/
noncomputable def puncturedFindProbWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  1 - ‖runPuncturedWith A O S‖ ^ 2

/-- State of `A` after `k` punctured queries against `xorOracle H`. -/
def puncturedStateBeforeQuery {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] (k : Fin (q + 1)) : QState (X × Y × Z) :=
  puncturedStateBeforeQueryWith A (xorOracle H) S k

/-- Final punctured state of `A` against `xorOracle H` punctured on `S`. -/
def runPunctured {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] : QState (X × Y × Z) :=
  runPuncturedWith A (xorOracle H) S

/-- Semi-classical finding probability `1 - ‖runPunctured A H S‖ ^ 2` for `xorOracle H`. -/
noncomputable def puncturedFindProb {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  puncturedFindProbWith A (xorOracle H) S

/-- State of `A` after `k` punctured queries against `bitVecXorOracle H`. -/
def puncturedStateBeforeQueryBitVec {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] (k : Fin (q + 1)) : QState (X × BitVec m × Z) :=
  puncturedStateBeforeQueryWith A (bitVecXorOracle H) S k

/-- Final punctured state of `A` against `bitVecXorOracle H` punctured on `S`. -/
def runPuncturedBitVec {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] : QState (X × BitVec m × Z) :=
  runPuncturedWith A (bitVecXorOracle H) S

/-- Semi-classical finding probability `1 - ‖runPuncturedBitVec A H S‖ ^ 2` for
`bitVecXorOracle H`. -/
noncomputable def puncturedFindProbBitVec {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  puncturedFindProbWith A (bitVecXorOracle H) S

/-- Prefix induction for the telescoping Pythagorean norm loss of a punctured execution. -/
private theorem punctured_norm_loss_eq_sum {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q)
    {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hO : IsUnitary O) :
    ∀ (n : ℕ) (hn : n ≤ q),
      1 - ‖puncturedStateBeforeQueryWith A O S ⟨n, Nat.lt_succ_of_le hn⟩‖ ^ 2 =
        ∑ k : Fin n,
          ‖queryProj S (puncturedStateBeforeQueryWith A O S
            ⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt hn)⟩)‖ ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le q)⟩ : Fin (q + 1)) = 0 := rfl
    rw [h0]
    unfold puncturedStateBeforeQueryWith
    rw [stateBeforeQueryWith_zero, (A.step_unitary 0).norm_eq, A.initState_norm]
    simp
  | succ n ih =>
    intro hn
    let k : Fin q := ⟨n, hn⟩
    have hk_succ : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (q + 1)) = k.succ := rfl
    have hk_cast : (⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ : Fin (q + 1)) = k.castSucc := rfl
    have hpy :
        ‖puncturedStateBeforeQueryWith A O S k.castSucc‖ ^ 2 =
          ‖queryProj S (puncturedStateBeforeQueryWith A O S k.castSucc)‖ ^ 2 +
            ‖puncturedStateBeforeQueryWith A O S k.succ‖ ^ 2 := by
      have hstep_norm :
          ‖puncturedStateBeforeQueryWith A O S k.succ‖ ^ 2 =
            ‖puncturedStateBeforeQueryWith A O S k.castSucc -
              queryProj S (puncturedStateBeforeQueryWith A O S k.castSucc)‖ ^ 2 := by
        unfold puncturedStateBeforeQueryWith
        rw [stateBeforeQueryWith_succ, LinearMap.comp_apply,
          (A.step_unitary k.succ).norm_sq_eq, hO.norm_sq_eq]
        rfl
      rw [hstep_norm]
      exact (queryProj_isProj S).pythagoras _
    have hih := ih (Nat.le_of_succ_le hn)
    rw [hk_cast] at hih
    rw [hk_succ, Fin.sum_univ_castSucc]
    have hcast_eq :
        (∑ i : Fin n,
          ‖queryProj S (puncturedStateBeforeQueryWith A O S
            ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hn))⟩)‖ ^ 2) =
          1 - ‖puncturedStateBeforeQueryWith A O S k.castSucc‖ ^ 2 := hih.symm
    have hsum_step :
        (∑ i : Fin n,
          ‖queryProj S (puncturedStateBeforeQueryWith A O S
            ⟨(Fin.castSucc i).val,
              Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Fin.castSucc i).isLt hn)⟩)‖ ^ 2) +
          ‖queryProj S (puncturedStateBeforeQueryWith A O S
            ⟨(Fin.last n).val,
              Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Fin.last n).isLt hn)⟩)‖ ^ 2 =
          (1 - ‖puncturedStateBeforeQueryWith A O S k.castSucc‖ ^ 2) +
            ‖queryProj S (puncturedStateBeforeQueryWith A O S k.castSucc)‖ ^ 2 := by
      exact congrArg (· + ‖queryProj S (puncturedStateBeforeQueryWith A O S k.castSucc)‖ ^ 2)
        hcast_eq
    rw [hsum_step]
    linarith

/-- **Telescoping Pythagoras for the semi-classical oracle.** The total finding probability
`1 - ‖runPuncturedWith A O S‖ ^ 2` equals the sum of squared norms projected onto `S` at each
of the `q` punctured queries. -/
theorem puncturedFindProbWith_eq_sum {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hO : IsUnitary O) :
    puncturedFindProbWith A O S =
      ∑ k : Fin q, ‖queryProj S (puncturedStateBeforeQueryWith A O S k.castSucc)‖ ^ 2 :=
  punctured_norm_loss_eq_sum A hO q (le_refl q)

/-- Telescoping Pythagoras for `puncturedFindProb` (`xorOracle`). -/
theorem puncturedFindProb_eq_sum {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] :
    puncturedFindProb A H S =
      ∑ k : Fin q, ‖queryProj S (puncturedStateBeforeQuery A H S k.castSucc)‖ ^ 2 :=
  puncturedFindProbWith_eq_sum A (xorOracle_isUnitary H)

/-- Telescoping Pythagoras for `puncturedFindProbBitVec` (`bitVecXorOracle`). -/
theorem puncturedFindProbBitVec_eq_sum {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] :
    puncturedFindProbBitVec A H S =
      ∑ k : Fin q, ‖queryProj S (puncturedStateBeforeQueryBitVec A H S k.castSucc)‖ ^ 2 :=
  puncturedFindProbWith_eq_sum A (bitVecXorOracle_isUnitary H)

/-- The semi-classical finding probability `puncturedFindProbWith A O S` is nonnegative. -/
theorem puncturedFindProbWith_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hO : IsUnitary O) :
    0 ≤ puncturedFindProbWith A O S := by
  rw [puncturedFindProbWith_eq_sum A hO]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The semi-classical finding probability `puncturedFindProb A H S` is nonnegative. -/
theorem puncturedFindProb_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] :
    0 ≤ puncturedFindProb A H S :=
  puncturedFindProbWith_nonneg A (xorOracle_isUnitary H)

/-- The semi-classical finding probability `puncturedFindProbBitVec A H S` is nonnegative. -/
theorem puncturedFindProbBitVec_nonneg {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] :
    0 ≤ puncturedFindProbBitVec A H S :=
  puncturedFindProbWith_nonneg A (bitVecXorOracle_isUnitary H)

/-- The semi-classical finding probability is at most `1`. -/
theorem puncturedFindProbWith_le_one {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] :
    puncturedFindProbWith A O S ≤ 1 := by
  dsimp [puncturedFindProbWith]
  linarith [sq_nonneg ‖runPuncturedWith A O S‖]

/-- The semi-classical finding probability `puncturedFindProb A H S` is at most `1`. -/
theorem puncturedFindProb_le_one {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] :
    puncturedFindProb A H S ≤ 1 :=
  puncturedFindProbWith_le_one A (xorOracle H) S

/-- The final punctured state `runPuncturedWith A O S` is sub-normalized (`‖·‖ ≤ 1`). -/
theorem norm_runPuncturedWith_le_one {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hO : IsUnitary O) :
    ‖runPuncturedWith A O S‖ ≤ 1 := by
  have hnn : 0 ≤ 1 - ‖runPuncturedWith A O S‖ ^ 2 := puncturedFindProbWith_nonneg A hO
  have h1 : 0 ≤ ‖runPuncturedWith A O S‖ := norm_nonneg _
  nlinarith

/-- The final punctured state `runPunctured A H S` is sub-normalized (`‖·‖ ≤ 1`). -/
theorem norm_runPunctured_le_one {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y)
    (S : Set X) [DecidablePred (· ∈ S)] :
    ‖runPunctured A H S‖ ≤ 1 :=
  norm_runPuncturedWith_le_one A (xorOracle_isUnitary H)

/-- Prefix induction comparing a real execution against `O_G` with the punctured execution against
`O_H ∘ (I - queryProj S)`. Because `O_G` and `O_H` coincide on `I - queryProj S`, each query step
adds at most `‖queryProj S ψ'_k‖` (without a factor of 2). -/
private theorem stateBeforeQueryWith_sub_punctured_le_sum {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ∀ (n : ℕ) (hn : n ≤ q),
      ‖stateBeforeQueryWith A O_G ⟨n, Nat.lt_succ_of_le hn⟩ -
        puncturedStateBeforeQueryWith A O_H S ⟨n, Nat.lt_succ_of_le hn⟩‖ ≤
        ∑ k : Fin n,
          ‖queryProj S (puncturedStateBeforeQueryWith A O_H S
            ⟨k.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.isLt hn)⟩)‖ := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le q)⟩ : Fin (q + 1)) = 0 := rfl
    rw [h0]
    unfold puncturedStateBeforeQueryWith
    rw [stateBeforeQueryWith_zero, stateBeforeQueryWith_zero, sub_self, norm_zero]
    simp
  | succ n ih =>
    intro hn
    let k : Fin q := ⟨n, hn⟩
    have hk_succ : (⟨n + 1, Nat.lt_succ_of_le hn⟩ : Fin (q + 1)) = k.succ := rfl
    have hk_cast : (⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ : Fin (q + 1)) = k.castSucc := rfl
    have hstep :
        ‖stateBeforeQueryWith A O_G k.succ -
            puncturedStateBeforeQueryWith A O_H S k.succ‖ ≤
          ‖stateBeforeQueryWith A O_G k.castSucc -
              puncturedStateBeforeQueryWith A O_H S k.castSucc‖ +
            ‖queryProj S (puncturedStateBeforeQueryWith A O_H S k.castSucc)‖ := by
      unfold puncturedStateBeforeQueryWith
      rw [stateBeforeQueryWith_succ, stateBeforeQueryWith_succ, LinearMap.comp_apply,
        (A.step_unitary k.succ).dist_eq, ← hagree, hG.dist_eq]
      have hdecomp :
          stateBeforeQueryWith A O_G k.castSucc -
              queryProjCompl S (stateBeforeQueryWith A (O_H.comp (queryProjCompl S)) k.castSucc) =
            (stateBeforeQueryWith A O_G k.castSucc -
                stateBeforeQueryWith A (O_H.comp (queryProjCompl S)) k.castSucc) +
              queryProj S (stateBeforeQueryWith A (O_H.comp (queryProjCompl S)) k.castSucc) := by
        simp only [queryProjCompl, LinearMap.sub_apply, LinearMap.id_apply]
        abel
      rw [hdecomp]
      exact norm_add_le _ _
    have hih := ih (Nat.le_of_succ_le hn)
    rw [hk_cast] at hih
    rw [hk_succ]
    calc
      ‖stateBeforeQueryWith A O_G k.succ - puncturedStateBeforeQueryWith A O_H S k.succ‖
          ≤ ‖stateBeforeQueryWith A O_G k.castSucc -
                puncturedStateBeforeQueryWith A O_H S k.castSucc‖ +
              ‖queryProj S (puncturedStateBeforeQueryWith A O_H S k.castSucc)‖ := hstep
      _ ≤ (∑ i : Fin n,
              ‖queryProj S (puncturedStateBeforeQueryWith A O_H S
                ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hn))⟩)‖) +
            ‖queryProj S (puncturedStateBeforeQueryWith A O_H S k.castSucc)‖ :=
          add_le_add hih (le_refl _)
      _ = ∑ i : Fin (n + 1),
            ‖queryProj S (puncturedStateBeforeQueryWith A O_H S
              ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt hn)⟩)‖ := by
          rw [Fin.sum_univ_castSucc]
          rfl

/-- One-sided punctured distance bound (general unitary oracles):
`‖runQAlgWith A O_G - runPuncturedWith A O_H S‖ ≤ √(q * puncturedFindProbWith A O_H S)`. -/
theorem semiclassical_o2h_with_punctured_norm_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runPuncturedWith A O_H S‖ ≤
      Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) := by
  have htel := stateBeforeQueryWith_sub_punctured_le_sum A hG hagree q (le_refl q)
  have hcs := sum_le_sqrt_card_mul_sum_sq
    (fun k : Fin q => ‖queryProj S (puncturedStateBeforeQueryWith A O_H S k.castSucc)‖)
    (fun _ => norm_nonneg _)
  rw [Fintype.card_fin, ← puncturedFindProbWith_eq_sum A hH] at hcs
  exact htel.trans hcs

/-- **Semi-Classical O2H norm bound (AHU19 Theorem 3, general unitary oracles).** Combining the
one-sided punctured bounds for `O_G` and `O_H` by the triangle inequality gives
`‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤ 2 * √(q * puncturedFindProbWith A O_H S)`. -/
theorem semiclassical_o2h_with_norm_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) := by
  have h1 := semiclassical_o2h_with_punctured_norm_le A hG hH hagree
  have h2 := semiclassical_o2h_with_punctured_norm_le A (S := S) hH hH (fun _ => rfl)
  have hsplit :
      runQAlgWith A O_G - runQAlgWith A O_H =
        (runQAlgWith A O_G - runPuncturedWith A O_H S) -
          (runQAlgWith A O_H - runPuncturedWith A O_H S) := by abel
  rw [hsplit]
  calc
    ‖(runQAlgWith A O_G - runPuncturedWith A O_H S) -
        (runQAlgWith A O_H - runPuncturedWith A O_H S)‖
        ≤ ‖runQAlgWith A O_G - runPuncturedWith A O_H S‖ +
            ‖runQAlgWith A O_H - runPuncturedWith A O_H S‖ := norm_sub_le _ _
    _ ≤ Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) +
          Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) := add_le_add h1 h2
    _ = 2 * Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) := by ring

/-- One-sided punctured norm bound for `xorOracle`:
`‖runQAlg A G - runPunctured A H S‖ ≤ √(q * puncturedFindProb A H S)`. -/
theorem semiclassical_o2h_punctured_norm_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) {G H : X → Y}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) :
    ‖runQAlg A G - runPunctured A H S‖ ≤
      Real.sqrt ((q : ℝ) * puncturedFindProb A H S) :=
  semiclassical_o2h_with_punctured_norm_le A
    (xorOracle_isUnitary G) (xorOracle_isUnitary H) (xorOracle_agrees_outside hagree)

/-- Semi-Classical O2H norm bound for `xorOracle`:
`‖runQAlg A G - runQAlg A H‖ ≤ 2 * √(q * puncturedFindProb A H S)`. -/
theorem semiclassical_o2h_norm_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) {G H : X → Y}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) :
    ‖runQAlg A G - runQAlg A H‖ ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProb A H S) :=
  semiclassical_o2h_with_norm_le A
    (xorOracle_isUnitary G) (xorOracle_isUnitary H) (xorOracle_agrees_outside hagree)

/-- Semi-Classical O2H norm bound for `bitVecXorOracle`. -/
theorem semiclassical_o2h_bitVec_norm_le {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) {G H : X → BitVec m}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) :
    ‖runQAlgBitVec A G - runQAlgBitVec A H‖ ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProbBitVec A H S) :=
  semiclassical_o2h_with_norm_le A
    (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H)
    (bitVecXorOracle_agrees_outside hagree)

/-- **Semi-Classical O2H (AHU19 Theorem 3, general unitary oracles).** For any orthogonal
measurement projector `P` and unitary oracles `O_G`, `O_H` agreeing outside `S`, the
distinguishing advantage is at most `2 * √(q * puncturedFindProbWith A O_H S)`. -/
theorem semiclassical_o2h_with_prob_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q)
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H) (hP : IsProj P)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    |measProb P (runQAlgWith A O_G) - measProb P (runQAlgWith A O_H)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) := by
  have hnorm_eq : ‖runQAlgWith A O_G‖ = ‖runQAlgWith A O_H‖ := by
    rw [norm_runQAlgWith A hG, norm_runQAlgWith A hH]
  have hnorm_le : ‖runQAlgWith A O_G‖ ≤ 1 := by
    rw [norm_runQAlgWith A hG]
  exact (abs_measProb_sub_le_of_norm_eq hP hnorm_eq hnorm_le).trans
    (semiclassical_o2h_with_norm_le A hG hH hagree)

/-- **Semi-Classical O2H (AHU19 Theorem 3, `xorOracle`).** When `G` and `H` agree outside `S`,
any orthogonal projector `P` distinguishes `runQAlg A G` from `runQAlg A H` with advantage at most
`2 * √(q * puncturedFindProb A H S)`. -/
theorem semiclassical_o2h_prob_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x : X, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runQAlg A H)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProb A H S) :=
  semiclassical_o2h_with_prob_le A
    (xorOracle_isUnitary G) (xorOracle_isUnitary H) hP (xorOracle_agrees_outside hagree)

/-- **Semi-Classical O2H against the punctured run (`xorOracle`).** Comparing `runQAlg A G`
directly with the sub-normalized punctured output `runPunctured A H S` gives
`|measProb P (runQAlg A G) - measProb P (runPunctured A H S)| ≤ 2 * √(q * puncturedFindProb A H S)`. -/
theorem semiclassical_o2h_punctured_prob_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x : X, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runPunctured A H S)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProb A H S) := by
  have hG_le : ‖runQAlg A G‖ ≤ 1 := by rw [norm_runQAlg]
  have hP_le : ‖runPunctured A H S‖ ≤ 1 := norm_runPunctured_le_one A H S
  exact (abs_measProb_sub_le hP hG_le hP_le).trans
    (mul_le_mul_of_nonneg_left (semiclassical_o2h_punctured_norm_le A hagree) (by norm_num))

/-- Semi-Classical O2H (AHU19 Theorem 3) specialized to `bitVecXorOracle`. -/
theorem semiclassical_o2h_bitVec_prob_le {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) {G H : X → BitVec m}
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x : X, x ∉ S → G x = H x) :
    |measProb P (runQAlgBitVec A G) - measProb P (runQAlgBitVec A H)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProbBitVec A H S) :=
  semiclassical_o2h_with_prob_le A
    (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H) hP
    (bitVecXorOracle_agrees_outside hagree)

/-! ## Quantum hidden-fiber, hidden-point, and hidden-prefix search bounds -/

/-- **Quantum hidden-fiber state-distance bound (general unitary oracles).** When `O_H` is
independent of a uniformly random secret `a : α` and each `O_G a` agrees with `O_H` outside the
fiber `{x : X | extract x = a}`, the average output-state distance over `a : α` is at most
`2 * q / √(|α|)`. -/
theorem quantum_hidden_fiber_with_norm_le {X Y Z α : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype α] [DecidableEq α] [Nonempty α] {q : ℕ}
    (A : QAlg X Y Z q) (extract : X → α)
    (O_G : α → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)))
    (O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (hG : ∀ a : α, IsUnitary (O_G a)) (hH : IsUnitary O_H)
    (hagree : ∀ (a : α) (φ : QState (X × Y × Z)),
      O_G a (queryProjCompl {x : X | extract x = a} φ) =
        O_H (queryProjCompl {x : X | extract x = a} φ)) :
    (∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖) / (Fintype.card α : ℝ) ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card α : ℝ) := Real.sqrt_pos.mpr hcard_pos
  -- Bound the sum over `a : α` by exchanging sums with `k : Fin q` and applying Cauchy–Schwarz.
  have hsum_le :
      ∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖ ≤
        2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ) := by
    calc
      ∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖
          ≤ ∑ a : α, 2 * ∑ k : Fin q,
              ‖queryProj {x : X | extract x = a} (stateBeforeQueryWith A O_H k.castSucc)‖ := by
            refine Finset.sum_le_sum fun a _ => ?_
            exact qalgWith_diff_norm_le_sum_queryProj A (hG a) hH (hagree a)
      _ = 2 * ∑ k : Fin q, ∑ a : α,
            ‖queryProj {x : X | extract x = a} (stateBeforeQueryWith A O_H k.castSucc)‖ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 * ∑ _k : Fin q, Real.sqrt (Fintype.card α : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Finset.sum_le_sum fun k _ => ?_
            have hcs := sum_le_sqrt_card_mul_sum_sq
              (fun a : α =>
                ‖queryProj {x : X | extract x = a} (stateBeforeQueryWith A O_H k.castSucc)‖)
              (fun _ => norm_nonneg _)
            rw [sum_norm_sq_queryProj_fiber extract, norm_stateBeforeQueryWith A hH] at hcs
            simpa using hcs
      _ = 2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ) := by
            simp [Finset.sum_const, mul_assoc]
  have hdiv :
      (2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ)) / (Fintype.card α : ℝ) =
        2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
    have hsq : Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ) =
        (Fintype.card α : ℝ) := Real.mul_self_sqrt (le_of_lt hcard_pos)
    have hne : Real.sqrt (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    calc
      (2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ)) / (Fintype.card α : ℝ)
          = (2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ)) /
              (Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (Fintype.card α : ℝ)) := by rw [hsq]
      _ = 2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
            rw [mul_div_mul_right _ _ hne]
  calc
    (∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖) / (Fintype.card α : ℝ)
        ≤ (2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ)) / (Fintype.card α : ℝ) :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hcard_pos)
    _ = 2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := hdiv

/-- **Quantum hidden-fiber search bound (general unitary oracles).** Under the hypotheses of
`quantum_hidden_fiber_with_norm_le`, any orthogonal projector `P` distinguishes the uniform
mixture over `O_G a` from `O_H` with advantage at most `2 * q / √(|α|)`. -/
theorem quantum_hidden_fiber_with_prob_le {X Y Z α : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype α] [DecidableEq α] [Nonempty α] {q : ℕ}
    (A : QAlg X Y Z q) (extract : X → α)
    (O_G : α → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)))
    (O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hG : ∀ a : α, IsUnitary (O_G a)) (hH : IsUnitary O_H) (hP : IsProj P)
    (hagree : ∀ (a : α) (φ : QState (X × Y × Z)),
      O_G a (queryProjCompl {x : X | extract x = a} φ) =
        O_H (queryProjCompl {x : X | extract x = a} φ)) :
    |((∑ a : α, measProb P (runQAlgWith A (O_G a))) / (Fintype.card α : ℝ)) -
        measProb P (runQAlgWith A O_H)| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hrewrite :
      ((∑ a : α, measProb P (runQAlgWith A (O_G a))) / (Fintype.card α : ℝ)) -
          measProb P (runQAlgWith A O_H) =
        (∑ a : α, (measProb P (runQAlgWith A (O_G a)) - measProb P (runQAlgWith A O_H))) /
          (Fintype.card α : ℝ) := by
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hcard_ne]
  rw [hrewrite, abs_div, abs_of_pos hcard_pos]
  calc
    |∑ a : α, (measProb P (runQAlgWith A (O_G a)) - measProb P (runQAlgWith A O_H))| /
          (Fintype.card α : ℝ)
        ≤ (∑ a : α, |measProb P (runQAlgWith A (O_G a)) - measProb P (runQAlgWith A O_H)|) /
            (Fintype.card α : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hcard_pos)
    _ ≤ (∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖) / (Fintype.card α : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (le_of_lt hcard_pos)
          have hnorm_eq : ‖runQAlgWith A (O_G a)‖ = ‖runQAlgWith A O_H‖ := by
            rw [norm_runQAlgWith A (hG a), norm_runQAlgWith A hH]
          have hnorm_le : ‖runQAlgWith A (O_G a)‖ ≤ 1 := by
            rw [norm_runQAlgWith A (hG a)]
          exact abs_measProb_sub_le_of_norm_eq hP hnorm_eq hnorm_le
    _ ≤ 2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) :=
          quantum_hidden_fiber_with_norm_le A extract O_G O_H hG hH hagree

/-- Helper reducing a 256-bit square root: `√(2 ^ 256 : ℝ) = 2 ^ 128`. -/
private theorem sqrt_two_pow_256 : Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
  have hsq : ((2 ^ 128 : ℝ)) ^ 2 = ((2 ^ 256 : ℕ) : ℝ) := by norm_num
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Quantum hidden-point state-distance bound (`xorOracle`): when `G x*` agrees with `H` outside
`{x*}`, the average output-state distance over a uniformly random `x* : X` is at most
`2 * q / √(|X|)`. -/
theorem quantum_hidden_point_norm_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [Nonempty X] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) (G : X → X → Y) (H : X → Y)
    (hagree : ∀ (x₀ x : X), x ≠ x₀ → G x₀ x = H x) :
    (∑ x₀ : X, ‖runQAlg A (G x₀) - runQAlg A H‖) / (Fintype.card X : ℝ) ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card X : ℝ) :=
  quantum_hidden_fiber_with_norm_le A (fun x : X => x)
    (fun x₀ => xorOracle (G x₀)) (xorOracle H)
    (fun x₀ => xorOracle_isUnitary (G x₀)) (xorOracle_isUnitary H)
    (fun x₀ => xorOracle_agrees_outside fun x hx => hagree x₀ x hx)

/-- **Quantum hidden-point search bound (`xorOracle`).** When `H` is independent of a uniformly
random hidden point `x* : X` and `G x*` agrees with `H` outside `{x*}`, any orthogonal projector
`P` distinguishes `runQAlg A (G x*)` from `runQAlg A H` with advantage at most `2 * q / √(|X|)`. -/
theorem quantum_hidden_point_prob_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [Nonempty X] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) (G : X → X → Y) (H : X → Y)
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hP : IsProj P) (hagree : ∀ (x₀ x : X), x ≠ x₀ → G x₀ x = H x) :
    |((∑ x₀ : X, measProb P (runQAlg A (G x₀))) / (Fintype.card X : ℝ)) -
        measProb P (runQAlg A H)| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card X : ℝ) :=
  quantum_hidden_fiber_with_prob_le A (fun x : X => x)
    (fun x₀ => xorOracle (G x₀)) (xorOracle H)
    (fun x₀ => xorOracle_isUnitary (G x₀)) (xorOracle_isUnitary H) hP
    (fun x₀ => xorOracle_agrees_outside fun x hx => hagree x₀ x hx)

/-- `quantum_hidden_point_prob_le` specialized to a 256-bit domain (`Fintype.card X = 2 ^ 256`),
yielding the exact bound `2 * q / 2 ^ 128`. -/
theorem quantum_hidden_point_256_prob_le {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [AddCommGroup Y] {q : ℕ}
    (A : QAlg X Y Z q) (G : X → X → Y) (H : X → Y)
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hP : IsProj P) (hcard : Fintype.card X = 2 ^ 256)
    (hagree : ∀ (x₀ x : X), x ≠ x₀ → G x₀ x = H x) :
    |((∑ x₀ : X, measProb P (runQAlg A (G x₀))) / (Fintype.card X : ℝ)) -
        measProb P (runQAlg A H)| ≤
      2 * (q : ℝ) / (2 ^ 128 : ℝ) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  have h := quantum_hidden_point_prob_le A G H hP hagree
  rw [hcard, sqrt_two_pow_256] at h
  simpa [hcard] using h

/-- Quantum hidden-point search bound specialized to `bitVecXorOracle`. -/
theorem quantum_hidden_point_bitVec_prob_le {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] [DecidableEq X] [Nonempty X] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (G : X → X → BitVec m) (H : X → BitVec m)
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)}
    (hP : IsProj P) (hagree : ∀ (x₀ x : X), x ≠ x₀ → G x₀ x = H x) :
    |((∑ x₀ : X, measProb P (runQAlgBitVec A (G x₀))) / (Fintype.card X : ℝ)) -
        measProb P (runQAlgBitVec A H)| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card X : ℝ) :=
  quantum_hidden_fiber_with_prob_le A (fun x : X => x)
    (fun x₀ => bitVecXorOracle (G x₀)) (bitVecXorOracle H)
    (fun x₀ => bitVecXorOracle_isUnitary (G x₀)) (bitVecXorOracle_isUnitary H) hP
    (fun x₀ => bitVecXorOracle_agrees_outside fun x hx => hagree x₀ x hx)

/-- Quantum hidden-prefix state-distance bound on `Seed × Aux` (`xorOracle`): when `G seed`
agrees with `H` on all inputs `(s, a)` with `s ≠ seed`, the average state distance over a
uniformly random `seed : Seed` is at most `2 * q / √(|Seed|)`. -/
theorem quantum_hidden_prefix_norm_le {Seed Aux Y Z : Type*}
    [Fintype Seed] [Fintype Aux] [Fintype Y] [Fintype Z]
    [DecidableEq Seed] [Nonempty Seed] [AddCommGroup Y] {q : ℕ}
    (A : QAlg (Seed × Aux) Y Z q) (G : Seed → Seed × Aux → Y) (H : Seed × Aux → Y)
    (hagree : ∀ (seed : Seed) (p : Seed × Aux), p.1 ≠ seed → G seed p = H p) :
    (∑ seed : Seed, ‖runQAlg A (G seed) - runQAlg A H‖) / (Fintype.card Seed : ℝ) ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
  quantum_hidden_fiber_with_norm_le A Prod.fst
    (fun seed => xorOracle (G seed)) (xorOracle H)
    (fun seed => xorOracle_isUnitary (G seed)) (xorOracle_isUnitary H)
    (fun seed => xorOracle_agrees_outside fun p hp => hagree seed p hp)

/-- **Quantum hidden-prefix search bound (`xorOracle`).** On domain `Seed × Aux`, if `G seed`
agrees with `H` outside `{p | p.1 = seed}`, then any orthogonal projector `P` distinguishes the
uniform mixture over `seed : Seed` from `H` with advantage at most `2 * q / √(|Seed|)`. This
directly bounds QROM Hop 0→1 for `H_div(mat_seed || d)` and `H_fb(z || cth)`. -/
theorem quantum_hidden_prefix_prob_le {Seed Aux Y Z : Type*}
    [Fintype Seed] [Fintype Aux] [Fintype Y] [Fintype Z]
    [DecidableEq Seed] [Nonempty Seed] [AddCommGroup Y] {q : ℕ}
    (A : QAlg (Seed × Aux) Y Z q) (G : Seed → Seed × Aux → Y) (H : Seed × Aux → Y)
    {P : QState ((Seed × Aux) × Y × Z) →ₗ[ℂ] QState ((Seed × Aux) × Y × Z)}
    (hP : IsProj P)
    (hagree : ∀ (seed : Seed) (p : Seed × Aux), p.1 ≠ seed → G seed p = H p) :
    |((∑ seed : Seed, measProb P (runQAlg A (G seed))) / (Fintype.card Seed : ℝ)) -
        measProb P (runQAlg A H)| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
  quantum_hidden_fiber_with_prob_le A Prod.fst
    (fun seed => xorOracle (G seed)) (xorOracle H)
    (fun seed => xorOracle_isUnitary (G seed)) (xorOracle_isUnitary H) hP
    (fun seed => xorOracle_agrees_outside fun p hp => hagree seed p hp)

/-- `quantum_hidden_prefix_prob_le` specialized to a 256-bit seed (`Fintype.card Seed = 2 ^ 256`),
yielding the exact bound `2 * q / 2 ^ 128`. -/
theorem quantum_hidden_prefix_256_prob_le {Seed Aux Y Z : Type*}
    [Fintype Seed] [Fintype Aux] [Fintype Y] [Fintype Z]
    [DecidableEq Seed] [AddCommGroup Y] {q : ℕ}
    (A : QAlg (Seed × Aux) Y Z q) (G : Seed → Seed × Aux → Y) (H : Seed × Aux → Y)
    {P : QState ((Seed × Aux) × Y × Z) →ₗ[ℂ] QState ((Seed × Aux) × Y × Z)}
    (hP : IsProj P) (hcard : Fintype.card Seed = 2 ^ 256)
    (hagree : ∀ (seed : Seed) (p : Seed × Aux), p.1 ≠ seed → G seed p = H p) :
    |((∑ seed : Seed, measProb P (runQAlg A (G seed))) / (Fintype.card Seed : ℝ)) -
        measProb P (runQAlg A H)| ≤
      2 * (q : ℝ) / (2 ^ 128 : ℝ) := by
  have : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  have h := quantum_hidden_prefix_prob_le A G H hP hagree
  rw [hcard, sqrt_two_pow_256] at h
  simpa [hcard] using h

/-- Quantum hidden-prefix search bound specialized to `bitVecXorOracle`. -/
theorem quantum_hidden_prefix_bitVec_prob_le {Seed Aux Z : Type*} {m : ℕ}
    [Fintype Seed] [Fintype Aux] [Fintype (BitVec m)] [Fintype Z]
    [DecidableEq Seed] [Nonempty Seed] {q : ℕ}
    (A : QAlg (Seed × Aux) (BitVec m) Z q) (G : Seed → Seed × Aux → BitVec m)
    (H : Seed × Aux → BitVec m)
    {P : QState ((Seed × Aux) × BitVec m × Z) →ₗ[ℂ] QState ((Seed × Aux) × BitVec m × Z)}
    (hP : IsProj P)
    (hagree : ∀ (seed : Seed) (p : Seed × Aux), p.1 ≠ seed → G seed p = H p) :
    |((∑ seed : Seed, measProb P (runQAlgBitVec A (G seed))) / (Fintype.card Seed : ℝ)) -
        measProb P (runQAlgBitVec A H)| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
  quantum_hidden_fiber_with_prob_le A Prod.fst
    (fun seed => bitVecXorOracle (G seed)) (bitVecXorOracle H)
    (fun seed => bitVecXorOracle_isUnitary (G seed)) (bitVecXorOracle_isUnitary H) hP
    (fun seed => bitVecXorOracle_agrees_outside fun p hp => hagree seed p hp)

end Xiphos.QROM
