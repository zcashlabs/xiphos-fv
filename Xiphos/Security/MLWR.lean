module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Xiphos.Oracle.Random

@[expose] public section

/-!
# Multi-sample Decision-MLWR, AEAD IND-CPA, and M-key OW-CPA

This module defines the computational hardness games used by the Xiphos IND-CCA2 and
diversified-key unlinkability proofs, and proves the one-shot tight `M`-diversifier reduction
for `M`-key OW-CPA.

## Games and advantages

* `MLWRConfig`, `mlwrRealDist`, and `mlwrUniformDist` formalize the `M`-block Multi-Sample
  Decision-MLWR game in which `M` public matrices `A_1, ..., A_M` share one secret vector `s`
  drawn from `secretDist`, yielding `mlwrScalarSamples ℓ n M = ℓ * n * M` scalar LWR samples
  (`768 * M` for Xiphos-768 and `1024 * M` for Xiphos-1024).
* `mlwrAdvantage` measures the distinguishing gap `pmfDist` over `ℝ≥0∞` between the real
  `M`-block distribution and the uniform distribution.
* `AeadScheme`, `AeadIndCpaAdversary`, and `aeadIndCpaAdvantage` formalize nonce-free one-time
  AEAD IND-CPA for the enclosing ciphertext under a fresh uniform key.
* `MKeyPkeScheme`, `MKeyListOwCpaAdversary`, and `MKeyOwCpaAdversary` formalize `M`-key OW-CPA
  (and its `q`-guess list variant used by ROM query extraction in `Game234`).

## Proof route for `M`-key OW-CPA

1. **One-shot key replacement** (`mlwr_oneshot_replace_keys_prob_le`, *proven*): replace all `M`
   diversified public keys `(b_1, ..., b_M)` with independent uniform vectors in one `M`-block
   Decision-MLWR hop, incurring zero factor-of-`M` hybrid loss.
2. **Ciphertext replacement** (*proven* inside `mKey_listOwCpa_prob_le`): replace the challenge
   ciphertext `(u*, w*)` with uniform in one single-secret (`1`-block) Decision-MLWR hop.
3. **Information-theoretic residual** (*proven*): since `maskMsg w m` is bijective in `w`, a
   uniform mask renders the challenge view independent of `m*`, bounding recovery by
   `q / |Msg|` (or `1 / |Msg|` for single-guess OW-CPA).

## Residual assumptions

The bounds in this module are reductions to `mlwrAdvantage` (at `M` blocks for the shared
recipient secret and `1` block for the ephemeral encryption secret). The hardness of
Multi-Sample Decision-MLWR itself is not proved here.
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle
open scoped ENNReal

/-! ## PMF distance and uniform-distribution lemmas -/

/-- The symmetric distinguishing gap `max (μ true - ν true) (ν true - μ true)` between two
Boolean distributions over `ℝ≥0∞`. Since every `PMF` entry is at most `1`, truncated subtraction
is exact on the larger side and avoids `ℝ` conversions when composing with ROM bounds. -/
noncomputable def pmfDist (μ ν : PMF Bool) : ℝ≥0∞ :=
  max (μ true - ν true) (ν true - μ true)

/-- Distinguishing a distribution from itself has advantage zero. -/
theorem pmfDist_self (μ : PMF Bool) : pmfDist μ μ = 0 := by
  simp [pmfDist]

/-- The distinguishing gap is symmetric. -/
theorem pmfDist_symm (μ ν : PMF Bool) : pmfDist μ ν = pmfDist ν μ := by
  simp [pmfDist, max_comm]

/-- The distinguishing gap never exceeds `1`. -/
theorem pmfDist_le_one (μ ν : PMF Bool) : pmfDist μ ν ≤ 1 := by
  refine max_le ?_ ?_
  · exact le_trans tsub_le_self (PMF.coe_le_one μ true)
  · exact le_trans tsub_le_self (PMF.coe_le_one ν true)

/-- Upper bound on `μ true` from `ν true` plus their distinguishing gap. -/
theorem le_add_pmfDist (μ ν : PMF Bool) : μ true ≤ ν true + pmfDist μ ν :=
  le_trans le_add_tsub (add_le_add_right (le_max_left _ _) _)

/-- Upper bound on `ν true` from `μ true` plus their distinguishing gap. -/
theorem le_add_pmfDist_symm (μ ν : PMF Bool) : ν true ≤ μ true + pmfDist μ ν := by
  rw [pmfDist_symm]
  exact le_add_pmfDist ν μ

/-- Triangle inequality for the distinguishing gap across a hybrid distribution `ν`. -/
theorem pmfDist_triangle (μ ν ρ : PMF Bool) : pmfDist μ ρ ≤ pmfDist μ ν + pmfDist ν ρ := by
  have hsub (a b c : ℝ≥0∞) : a - c ≤ (a - b) + (b - c) := by
    rw [tsub_le_iff_right]
    calc a ≤ (a - b) + b := le_tsub_add
      _ ≤ (a - b) + ((b - c) + c) := by gcongr; exact le_tsub_add
      _ = (a - b) + (b - c) + c := (add_assoc _ _ _).symm
  refine max_le ?_ ?_
  · exact (hsub (μ true) (ν true) (ρ true)).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (hsub (ρ true) (ν true) (μ true)).trans
      (by rw [add_comm]; exact add_le_add (le_max_right _ _) (le_max_right _ _))

/-- If every `a` in the support of `μ` satisfies `(f a) true ≤ c`, then `(μ.bind f) true ≤ c`. -/
theorem pmf_bind_true_le {α : Type*} (μ : PMF α) (f : α → PMF Bool) (c : ℝ≥0∞)
    (hf : ∀ a ∈ μ.support, (f a) true ≤ c) : (μ.bind f) true ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, μ a * f a true
      ≤ ∑' a, μ a * c := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : μ a = 0
        · simp [ha]
        · gcongr
          exact hf a (by rwa [PMF.mem_support_iff])
    _ = (∑' a, μ a) * c := ENNReal.tsum_mul_right
    _ = c := by rw [μ.tsum_coe, one_mul]

/-- Pointwise evaluation of `Xiphos.Oracle.uniform` on a finite nonempty type. -/
theorem uniform_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniform]

/-- Pushing the uniform distribution through a bijection preserves uniformity. -/
theorem uniform_map_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β) (hf : Function.Bijective f) : (uniform α).map f = uniform β := by
  ext b
  obtain ⟨a, rfl⟩ := hf.surjective b
  rw [PMF.map_apply, uniform_apply]
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_of_bijective hf
  rw [← hcard, tsum_eq_single a]
  · simp [uniform_apply]
  · intro x hx
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (hf.injective h.symm) hx

/-- Sampling independently from `uniform α` and `uniform β` produces `uniform (α × β)`. -/
theorem uniform_prod_eq {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    ((uniform α).bind fun a => (uniform β).map fun b => (a, b)) = uniform (α × β) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, uniform_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv
    (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [tsum_eq_single a]
  · rw [uniform_apply, PMF.map_apply, tsum_eq_single b]
    · simp [uniform_apply]
    · intro b' hb'
      simp only [Prod.mk.injEq, true_and, ite_eq_right_iff]
      intro h
      exact absurd h.symm hb'
  · intro a' ha'
    have hzero : ((uniform β).map fun b' => (a', b')) (a, b) = 0 := by
      rw [PMF.map_apply]
      refine ENNReal.tsum_eq_zero.mpr fun b' => ?_
      simp [ha'.symm]
    rw [hzero, mul_zero]

/-- Replacing one coordinate of a uniform `Fin M → α` vector with an independent uniform draw
from `α` yields the uniform distribution on `Fin M → α`. -/
theorem uniform_update_eq {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] (j : Fin M) :
    ((uniform (Fin M → α)).bind fun f => (uniform α).map fun x => Function.update f j x) =
      uniform (Fin M → α) := by
  classical
  ext g
  rw [PMF.bind_apply, uniform_apply]
  have hinner (f : Fin M → α) :
      ((uniform α).map fun x => Function.update f j x) g =
        if ∀ k, k ≠ j → f k = g k then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.map_apply]
    by_cases hfg : ∀ k, k ≠ j → f k = g k
    · rw [ite_eq_left hfg, tsum_eq_single (g j)]
      · have hupd : Function.update f j (g j) = g := by
          funext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [Function.update_of_ne hk, hfg k hk]
        simp [hupd, uniform_apply]
      · intro x hx
        have hne : g ≠ Function.update f j x := by
          intro heq
          have := congrFun heq j
          simp at this
          exact hx this.symm
        simp [hne]
    · rw [ite_eq_right hfg]
      refine ENNReal.tsum_eq_zero.mpr fun x => ?_
      have hne : g ≠ Function.update f j x := by
        intro heq
        apply hfg
        intro k hk
        have := congrFun heq k
        simp [Function.update_of_ne hk] at this
        exact this.symm
      simp [hne]
  simp_rw [hinner, uniform_apply]
  rw [tsum_fintype]
  have hsum :
      ∑ f : Fin M → α, (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ *
        (if ∀ k, k ≠ j → f k = g k then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) =
      ∑ a : α, (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    let S : Finset (Fin M → α) := Finset.univ.filter fun f => ∀ k, k ≠ j → f k = g k
    have hrew :
        ∑ f : Fin M → α, (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ *
          (if ∀ k, k ≠ j → f k = g k then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) =
        ∑ _f ∈ S, (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    rw [hrew]
    refine Finset.sum_bij (fun f _ => f j) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro f₁ hf₁ f₂ hf₂ heq
      funext k
      by_cases hk : k = j
      · subst hk; exact heq
      · rw [(Finset.mem_filter.mp hf₁).2 k hk, (Finset.mem_filter.mp hf₂).2 k hk]
    · intro a _
      refine ⟨Function.update g j a, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun k hk => Function.update_of_ne hk a g⟩
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_comm (Fintype.card α : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]

/-- Splitting a uniform `(M + 1)`-tuple into its first `M` entries (`Fin.init`) and its last
entry (`Fin.last M`) produces independent uniform draws. -/
theorem uniform_fin_succ_split {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (uniform (Fin (M + 1) → α)).map (fun f => (Fin.init f, f (Fin.last M))) =
      ((uniform (Fin M → α)).bind fun g => (uniform α).map fun x => (g, x)) := by
  rw [uniform_prod_eq]
  refine uniform_map_bijective (fun f => (Fin.init f, f (Fin.last M))) ⟨?_, ?_⟩
  · intro f₁ f₂ h
    have hinit : Fin.init f₁ = Fin.init f₂ := congrArg Prod.fst h
    have hlast : f₁ (Fin.last M) = f₂ (Fin.last M) := congrArg Prod.snd h
    funext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun hinit j
  · rintro ⟨g, x⟩
    refine ⟨Fin.snoc g x, Prod.ext ?_ (by simp [Fin.snoc_last])⟩
    funext j
    simp [Fin.init_snoc]

/-- Marginalizing `Fin.init` from a uniform `(M + 1)`-tuple produces a uniform `M`-tuple. -/
theorem uniform_fin_init {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (uniform (Fin (M + 1) → α)).map Fin.init = uniform (Fin M → α) := by
  have h : (uniform (Fin (M + 1) → α)).map Fin.init =
      ((uniform (Fin (M + 1) → α)).map (fun f => (Fin.init f, f (Fin.last M)))).map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  rw [h, uniform_fin_succ_split]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (a : Fin M → α) : (uniform α).map (fun _ => a) = PMF.pure a := by
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte]
      exact (uniform α).tsum_coe
    · simp [hb]
  simp_rw [hconst]
  exact PMF.bind_pure _

/-- The probability that a uniform draw from `α` lands in a fixed list `L` is at most
`L.length / |α|`. -/
theorem uniform_mem_list_le {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (L : List α) :
    ((uniform α).map fun a => decide (a ∈ L)) true ≤ (L.length : ℝ≥0∞) / Fintype.card α := by
  rw [PMF.map_apply, tsum_fintype]
  calc _ = ∑ a ∈ Finset.univ.filter (fun a => a ∈ L), (Fintype.card α : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ L <;> simp [ha, uniform_apply]
    _ = ∑ _a ∈ L.toFinset, (Fintype.card α : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a
        simp
    _ = (L.toFinset.card : ℝ≥0∞) / Fintype.card α := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (L.length : ℝ≥0∞) / Fintype.card α := by
        gcongr
        exact_mod_cast List.toFinset_card_le L

/-- The probability that a uniform draw equals a fixed element `x` is `|α|⁻¹`. -/
theorem uniform_eq_apply {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] (x : α) :
    ((uniform α).map fun a => decide (a = x)) true = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [uniform_apply]
  · intro a ha
    simp [ha]

/-! ## Multi-Sample Decision-MLWR -/

/-- Total scalar LWR samples exposed across `M` diversified public keys of module rank `ℓ` and
polynomial degree `n`: `ℓ * n * M`. -/
def mlwrScalarSamples (ℓ n M : ℕ) : ℕ :=
  ℓ * n * M

/-- Xiphos-768 (`ℓ = 3, n = 256`) exposes `768 * M` scalar LWR samples across `M` diversified
public keys sharing one secret vector `s`. -/
theorem mlwrScalarSamples_xiphos768 (M : ℕ) : mlwrScalarSamples 3 256 M = 768 * M := by
  simp [mlwrScalarSamples]

/-- Xiphos-1024 (`ℓ = 4, n = 256`) exposes `1024 * M` scalar LWR samples across `M` diversified
public keys sharing one secret vector `s`. -/
theorem mlwrScalarSamples_xiphos1024 (M : ℕ) : mlwrScalarSamples 4 256 M = 1024 * M := by
  simp [mlwrScalarSamples]

/-- Abstract configuration for a Module-LWR family: a secret distribution `secretDist` and the
deterministic rounding product `roundProd A s` representing `CompressToR10(Aᵀ * s)`. -/
structure MLWRConfig (Secret Matrix Sample : Type*) where
  /-- Distribution from which the single shared secret vector `s` is sampled. -/
  secretDist : PMF Secret
  /-- Rounded matrix-vector product `round(Aᵀ s)` for one matrix block. -/
  roundProd : Matrix → Secret → Sample

/-- An `M`-block Multi-Sample MLWR challenge: `M` public matrices together with `M` rounded
sample vectors. -/
abbrev MLWRInstance (Matrix Sample : Type*) (M : ℕ) :=
  (Fin M → Matrix) × (Fin M → Sample)

/-- The real `M`-block Multi-Sample MLWR distribution: one shared secret `s ← secretDist`
evaluated against `M` independent uniform matrices `A_1, ..., A_M`. -/
noncomputable def mlwrRealDist {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) : PMF (MLWRInstance Matrix Sample M) :=
  cfg.secretDist.bind fun s =>
    (uniform (Fin M → Matrix)).map fun A =>
      (A, fun j => cfg.roundProd (A j) s)

/-- The uniform `M`-block distribution: `M` independent uniform matrices paired with `M`
independent uniform sample vectors. -/
noncomputable def mlwrUniformDist (Matrix Sample : Type*) [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample] (M : ℕ) : PMF (MLWRInstance Matrix Sample M) :=
  (uniform (Fin M → Matrix)).bind fun A =>
    (uniform (Fin M → Sample)).map fun u => (A, u)

/-- The uniform `M`-block MLWR distribution equals `uniform (MLWRInstance Matrix Sample M)`. -/
theorem mlwrUniformDist_eq_uniform (Matrix Sample : Type*) [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample] (M : ℕ) :
    mlwrUniformDist Matrix Sample M = uniform (MLWRInstance Matrix Sample M) :=
  uniform_prod_eq

/-- Restricting a real `(M + 1)`-block MLWR instance to its first `M` blocks produces the real
`M`-block MLWR distribution. -/
theorem mlwrRealDist_init {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) :
    (mlwrRealDist cfg (M + 1)).map (fun inst => (Fin.init inst.1, Fin.init inst.2)) =
      mlwrRealDist cfg M := by
  simp only [mlwrRealDist, PMF.map_bind, PMF.map_comp]
  refine congrArg (cfg.secretDist.bind ·) (funext fun s => ?_)
  have hcomp :
      ((fun inst : MLWRInstance Matrix Sample (M + 1) => (Fin.init inst.1, Fin.init inst.2)) ∘
        fun A => (A, fun j => cfg.roundProd (A j) s)) =
      (fun A : Fin M → Matrix => (A, fun j => cfg.roundProd (A j) s)) ∘ Fin.init := by
    funext A
    rfl
  rw [hcomp, ← PMF.map_comp, uniform_fin_init]

/-- A (possibly randomized) distinguisher for the `M`-block Multi-Sample Decision-MLWR game. -/
structure MLWRDistinguisher (Matrix Sample : Type*) (M : ℕ) where
  /-- Distinguisher execution on an `M`-block instance, returning a decision bit distribution. -/
  run : MLWRInstance Matrix Sample M → PMF Bool

/-- The Decision-MLWR distinguishing advantage of `D` against `M` blocks sharing one secret. -/
noncomputable def mlwrAdvantage {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (D : MLWRDistinguisher Matrix Sample M) : ℝ≥0∞ :=
  pmfDist ((mlwrRealDist cfg M).bind D.run) ((mlwrUniformDist Matrix Sample M).bind D.run)

/-- Decision-MLWR advantage is at most `1`. -/
theorem mlwrAdvantage_le_one {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (D : MLWRDistinguisher Matrix Sample M) : mlwrAdvantage cfg M D ≤ 1 :=
  pmfDist_le_one _ _

/-- A distinguisher whose output ignores the MLWR instance has zero advantage. -/
theorem mlwrAdvantage_const {Secret Matrix Sample : Type*} [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (p : PMF Bool) : mlwrAdvantage cfg M ⟨fun _ => p⟩ = 0 := by
  simp [mlwrAdvantage, pmfDist_self]

/-- **One-shot tight `M`-diversifier key replacement.** Replacing all `M` diversified public
keys `(b_1, ..., b_M)` derived from one shared secret `s` with independent uniform vectors
simultaneously costs one `M`-block Decision-MLWR hop, with zero factor-of-`M` hybrid loss. -/
theorem mlwr_oneshot_replace_keys_prob_le {Secret Matrix Sample : Type*} [Fintype Matrix]
    [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (cfg : MLWRConfig Secret Matrix Sample)
    (M : ℕ) (D : MLWRDistinguisher Matrix Sample M) :
    ((mlwrRealDist cfg M).bind D.run) true ≤
      ((mlwrUniformDist Matrix Sample M).bind D.run) true + mlwrAdvantage cfg M D :=
  le_add_pmfDist _ _

/-! ## AEAD IND-CPA -/

/-- One-time authenticated encryption parameterized by a fresh uniform key (matching Xiphos's
per-note key `k*` with fixed zero nonce). -/
structure AeadScheme (Key Plaintext Ciphertext : Type*) where
  /-- Deterministic encryption under a fresh key. -/
  enc : Key → Plaintext → Ciphertext

/-- A two-stage IND-CPA adversary against `AeadScheme`: `choose` produces two challenge
plaintexts and auxiliary state, and `guess` outputs a distinguishing bit given the challenge
ciphertext. -/
structure AeadIndCpaAdversary (State Plaintext Ciphertext : Type*) where
  /-- Chooses challenge plaintexts `(m0, m1)` together with auxiliary state. -/
  choose : PMF (Plaintext × Plaintext × State)
  /-- Outputs a decision bit from the saved state and challenge ciphertext. -/
  guess : State → Ciphertext → PMF Bool

/-- The one-time AEAD IND-CPA experiment for challenge bit `b`: encrypt `m0` when `b = false`
and `m1` when `b = true` under a fresh uniform key `k`. -/
noncomputable def aeadIndCpaGame {Key State Plaintext Ciphertext : Type*} [Fintype Key]
    [Nonempty Key] (scheme : AeadScheme Key Plaintext Ciphertext)
    (A : AeadIndCpaAdversary State Plaintext Ciphertext) (b : Bool) : PMF Bool :=
  A.choose.bind fun ⟨m0, m1, st⟩ =>
    (uniform Key).bind fun k =>
      A.guess st (scheme.enc k (if b then m1 else m0))

/-- The IND-CPA distinguishing advantage of `A` against `scheme` over `ℝ≥0∞`. -/
noncomputable def aeadIndCpaAdvantage {Key State Plaintext Ciphertext : Type*} [Fintype Key]
    [Nonempty Key] (scheme : AeadScheme Key Plaintext Ciphertext)
    (A : AeadIndCpaAdversary State Plaintext Ciphertext) : ℝ≥0∞ :=
  pmfDist (aeadIndCpaGame scheme A false) (aeadIndCpaGame scheme A true)

/-- AEAD IND-CPA advantage is at most `1`. -/
theorem aeadIndCpaAdvantage_le_one {Key State Plaintext Ciphertext : Type*} [Fintype Key]
    [Nonempty Key] (scheme : AeadScheme Key Plaintext Ciphertext)
    (A : AeadIndCpaAdversary State Plaintext Ciphertext) : aeadIndCpaAdvantage scheme A ≤ 1 :=
  pmfDist_le_one _ _

/-- An AEAD adversary whose `guess` ignores the ciphertext has advantage zero. -/
theorem aeadIndCpaAdvantage_const {Key State Plaintext Ciphertext : Type*} [Fintype Key]
    [Nonempty Key] (scheme : AeadScheme Key Plaintext Ciphertext)
    (choose : PMF (Plaintext × Plaintext × State)) (g : State → PMF Bool) :
    aeadIndCpaAdvantage scheme ⟨choose, fun st _ => g st⟩ = 0 := by
  simp [aeadIndCpaAdvantage, aeadIndCpaGame, pmfDist_self]

/-- Replacing `m0` with `m1` in the AEAD challenge changes the output probability by at most
`aeadIndCpaAdvantage`. -/
theorem aeadIndCpa_game_le {Key State Plaintext Ciphertext : Type*} [Fintype Key] [Nonempty Key]
    (scheme : AeadScheme Key Plaintext Ciphertext)
    (A : AeadIndCpaAdversary State Plaintext Ciphertext) :
    (aeadIndCpaGame scheme A false) true ≤
      (aeadIndCpaGame scheme A true) true + aeadIndCpaAdvantage scheme A :=
  le_add_pmfDist _ _

/-! ## M-Key OW-CPA and one-shot tight MLWR reduction -/

/-- Abstract Kopis/Xiphos-style MLWR PKE over `M` diversified public keys sharing one secret.
Encryption to `(A, b)` samples an ephemeral secret `s'`, computes `u* = encU A s'` and
`w* = encMask b s'`, and masks the message `m` via `maskMsg w* m`. -/
structure MKeyPkeScheme (Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*) where
  /-- Key-generation MLWR configuration for the shared recipient secret `s`. -/
  keyCfg : MLWRConfig Secret Matrix Sample
  /-- Distribution of the ephemeral encryption secret `s'`. -/
  encSecretDist : PMF EncSecret
  /-- First ciphertext component `round_p(A * s')`. -/
  encU : Matrix → EncSecret → CtU
  /-- Unmasked second ciphertext component `round_T(bᵀ * s')`. -/
  encMask : Sample → EncSecret → CtMask
  /-- Message masking map `w* ↦ w* + encode(m)` in `R_T`. -/
  maskMsg : CtMask → Msg → CtTag
  /-- For every message `m`, `maskMsg · m` is a bijection so a uniform mask hides `m`. -/
  maskMsg_bijective : ∀ m : Msg, Function.Bijective (fun w => maskMsg w m)

/-- Single-secret (`1`-block) Decision-MLWR configuration for PKE encryption randomness `s'`:
the public input is the pair `(A, b)` and the rounded output is `(encU A s', encMask b s')`. -/
def MKeyPkeScheme.encMlwrConfig {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg) :
    MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask) where
  secretDist := pke.encSecretDist
  roundProd := fun ⟨A, b⟩ s' => (pke.encU A s', pke.encMask b s')

/-- Deterministic PKE encryption under matrix `A`, public key vector `b`, ephemeral secret `s'`,
and message `m`. -/
def MKeyPkeScheme.encrypt {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (A : Matrix) (b : Sample) (s' : EncSecret) (m : Msg) : CtU × CtTag :=
  (pke.encU A s', pke.maskMsg (pke.encMask b s') m)

/-- A `q`-guess (`List Msg`) `M`-key OW-CPA adversary: given `M` diversified public keys sharing
one secret and one challenge ciphertext encrypted to `pk_{challengeIdx}`, it outputs a list of
at most `maxGuesses` candidate messages. -/
structure MKeyListOwCpaAdversary (Matrix Sample CtU CtTag Msg : Type*) (M : ℕ) where
  /-- Index of the diversified public key targeted by the challenge ciphertext. -/
  challengeIdx : Fin M
  /-- Adversary output distribution over candidate message lists. -/
  guess : MLWRInstance Matrix Sample M → (CtU × CtTag) → PMF (List Msg)
  /-- Upper bound on the number of candidate messages returned on every run. -/
  maxGuesses : ℕ
  /-- Every list in the support of `guess` has length at most `maxGuesses`. -/
  guess_len_le : ∀ inst ct L, L ∈ (guess inst ct).support → L.length ≤ maxGuesses

/-- A standard single-guess `M`-key OW-CPA adversary outputting one message candidate. -/
structure MKeyOwCpaAdversary (Matrix Sample CtU CtTag Msg : Type*) (M : ℕ) where
  /-- Index of the diversified public key targeted by the challenge ciphertext. -/
  challengeIdx : Fin M
  /-- Adversary output distribution over single message guesses. -/
  guess : MLWRInstance Matrix Sample M → (CtU × CtTag) → PMF Msg

/-- Embed a single-guess OW-CPA adversary as a list-OW-CPA adversary with `maxGuesses = 1`. -/
noncomputable def MKeyOwCpaAdversary.toListAdversary
    {Matrix Sample CtU CtTag Msg : Type*} {M : ℕ}
    (A : MKeyOwCpaAdversary Matrix Sample CtU CtTag Msg M) :
    MKeyListOwCpaAdversary Matrix Sample CtU CtTag Msg M where
  challengeIdx := A.challengeIdx
  guess := fun inst ct => (A.guess inst ct).map fun m => [m]
  maxGuesses := 1
  guess_len_le := by
    intro inst ct L hL
    obtain ⟨m, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
    simp

/-- Computable fixed-coin reduction core for the one-shot `M`-block key-replacement hop:
given an `M`-block MLWR instance `inst`, fixed encryption secret `s'`, challenge message `m*`,
encryption function `encrypt`, and a deterministic adversary returning candidate messages, check
whether `m*` is recovered. -/
def mKeyKeysReductionCore {EncSecret Matrix Sample CtU CtTag Msg : Type*}
    [DecidableEq Msg] {M : ℕ}
    (encrypt : Matrix → Sample → EncSecret → Msg → CtU × CtTag)
    (j : Fin M) (s' : EncSecret) (m : Msg)
    (adv : MLWRInstance Matrix Sample M → (CtU × CtTag) → List Msg)
    (inst : MLWRInstance Matrix Sample M) : Bool :=
  decide (m ∈ adv inst (encrypt (inst.1 j) (inst.2 j) s' m))

/-- Computable fixed-coin reduction core for the single-secret (`1`-block) ciphertext hop:
embed a `1`-block MLWR instance into slot `j` of a background key table `bg`, mask `m*` with
the challenge mask, run `adv`, and check whether `m*` is recovered. -/
def mKeyCtReductionCore {Matrix Sample CtU CtMask CtTag Msg : Type*}
    [DecidableEq Msg] {M : ℕ}
    (maskMsg : CtMask → Msg → CtTag) (j : Fin M)
    (bg : MLWRInstance Matrix Sample M) (m : Msg)
    (adv : MLWRInstance Matrix Sample M → (CtU × CtTag) → List Msg)
    (ctInst : MLWRInstance (Matrix × Sample) (CtU × CtMask) 1) : Bool :=
  let inst' : MLWRInstance Matrix Sample M :=
    (Function.update bg.1 j (ctInst.1 0).1, Function.update bg.2 j (ctInst.1 0).2)
  let ct : CtU × CtTag := ((ctInst.2 0).1, maskMsg (ctInst.2 0).2 m)
  decide (m ∈ adv inst' ct)

/-- The real `M`-key list-OW-CPA game: sample `M` diversified keys sharing one secret `s`,
encrypt a fresh uniform `m*` under `pk_{A.challengeIdx}`, and output `true` iff `m*` appears
in `A`'s candidate list. -/
noncomputable def mKeyListOwCpaGame
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (A : MKeyListOwCpaAdversary Matrix Sample CtU CtTag Msg M) : PMF Bool :=
  (mlwrRealDist pke.keyCfg M).bind fun inst =>
    (uniform Msg).bind fun m =>
      pke.encSecretDist.bind fun s' =>
        (A.guess inst (pke.encrypt (inst.1 A.challengeIdx) (inst.2 A.challengeIdx) s' m)).map
          fun L => decide (m ∈ L)

/-- The standard single-guess `M`-key OW-CPA game: output `true` iff `A` outputs `m*`. -/
noncomputable def mKeyOwCpaGame
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (A : MKeyOwCpaAdversary Matrix Sample CtU CtTag Msg M) : PMF Bool :=
  (mlwrRealDist pke.keyCfg M).bind fun inst =>
    (uniform Msg).bind fun m =>
      pke.encSecretDist.bind fun s' =>
        (A.guess inst (pke.encrypt (inst.1 A.challengeIdx) (inst.2 A.challengeIdx) s' m)).map
          fun m' => decide (m = m')

/-- One-shot `M`-block MLWR distinguisher constructed from a list-OW-CPA adversary `A`. -/
noncomputable def mKeyKeysDistinguisher
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (A : MKeyListOwCpaAdversary Matrix Sample CtU CtTag Msg M) :
    MLWRDistinguisher Matrix Sample M where
  run := fun inst =>
    (uniform Msg).bind fun m =>
      pke.encSecretDist.bind fun s' =>
        (A.guess inst (pke.encrypt (inst.1 A.challengeIdx) (inst.2 A.challengeIdx) s' m)).map
          fun L => decide (m ∈ L)

/-- Single-secret (`1`-block) MLWR distinguisher for the challenge ciphertext, constructed from
a list-OW-CPA adversary `A` after all `M` public keys have been replaced by uniform vectors. -/
noncomputable def mKeyCtDistinguisher
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (A : MKeyListOwCpaAdversary Matrix Sample CtU CtTag Msg M) :
    MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1 where
  run := fun ctInst =>
    (mlwrUniformDist Matrix Sample M).bind fun bg =>
      (uniform Msg).bind fun m =>
        let inst' : MLWRInstance Matrix Sample M :=
          (Function.update bg.1 A.challengeIdx (ctInst.1 0).1,
           Function.update bg.2 A.challengeIdx (ctInst.1 0).2)
        let ct : CtU × CtTag := ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 m)
        (A.guess inst' ct).map fun L => decide (m ∈ L)

/-- Evaluating a `1`-entry function type `Fin 1 → α` at `0` maps `uniform (Fin 1 → α)` to
`uniform α`. -/
theorem uniform_fin1_eval0 {α : Type*} [Fintype α] [Nonempty α] :
    (uniform (Fin 1 → α)).map (fun f => f 0) = uniform α := by
  refine uniform_map_bijective (fun (f : Fin 1 → α) => f 0) ⟨?_, ?_⟩
  · intro f₁ f₂ h
    funext i
    rw [Fin.eq_zero i]
    exact h
  · intro a
    exact ⟨fun _ => a, rfl⟩

/-- Substituting a uniform `(Matrix × Sample)` pair into slot `j` of a uniform `M`-block
instance leaves `mlwrUniformDist` unchanged while exposing the slot's value as a separate
variable. -/
theorem mlwrUniformDist_update_pair {Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {M : ℕ} (j : Fin M) :
    ((uniform (Matrix × Sample)).bind fun ab =>
      (mlwrUniformDist Matrix Sample M).map fun bg =>
        (Function.update bg.1 j ab.1, Function.update bg.2 j ab.2)) =
      mlwrUniformDist Matrix Sample M := by
  rw [← uniform_prod_eq]
  simp only [mlwrUniformDist, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  have hswap :
      ((uniform Matrix).bind fun a =>
        (uniform Sample).bind fun b =>
          (uniform (Fin M → Matrix)).bind fun A =>
            (uniform (Fin M → Sample)).map fun u =>
              (Function.update A j a, Function.update u j b)) =
      ((uniform (Fin M → Matrix)).bind fun A =>
        (uniform Matrix).bind fun a =>
          (uniform (Fin M → Sample)).bind fun u =>
            (uniform Sample).map fun b =>
              (Function.update A j a, Function.update u j b)) := by
    calc ((uniform Matrix).bind fun a =>
            (uniform Sample).bind fun b =>
              (uniform (Fin M → Matrix)).bind fun A =>
                (uniform (Fin M → Sample)).map fun u =>
                  (Function.update A j a, Function.update u j b))
        = ((uniform Matrix).bind fun a =>
            (uniform (Fin M → Matrix)).bind fun A =>
              (uniform Sample).bind fun b =>
                (uniform (Fin M → Sample)).map fun u =>
                  (Function.update A j a, Function.update u j b)) := by
            refine congrArg ((uniform Matrix).bind ·) (funext fun a => ?_)
            exact PMF.bind_comm _ _ _
      _ = ((uniform (Fin M → Matrix)).bind fun A =>
            (uniform Matrix).bind fun a =>
              (uniform Sample).bind fun b =>
                (uniform (Fin M → Sample)).map fun u =>
                  (Function.update A j a, Function.update u j b)) :=
            PMF.bind_comm _ _ _
      _ = ((uniform (Fin M → Matrix)).bind fun A =>
            (uniform Matrix).bind fun a =>
              (uniform (Fin M → Sample)).bind fun u =>
                (uniform Sample).map fun b =>
                  (Function.update A j a, Function.update u j b)) := by
            refine congrArg ((uniform (Fin M → Matrix)).bind ·) (funext fun A => ?_)
            refine congrArg ((uniform Matrix).bind ·) (funext fun a => ?_)
            exact PMF.bind_comm _ _ _
  have hA :
      ((uniform (Fin M → Matrix)).bind fun A =>
        (uniform Matrix).bind fun a =>
          (uniform (Fin M → Sample)).bind fun u =>
            (uniform Sample).map fun b =>
              (Function.update A j a, Function.update u j b)) =
      ((uniform (Fin M → Matrix)).bind fun A =>
        (uniform (Fin M → Sample)).map fun u => (A, u)) := by
    have hinner (A' : Fin M → Matrix) :
        ((uniform (Fin M → Sample)).bind fun u =>
          (uniform Sample).map fun b => (A', Function.update u j b)) =
        (uniform (Fin M → Sample)).map fun u => (A', u) := by
      have h1 :
          ((uniform (Fin M → Sample)).bind fun u =>
            (uniform Sample).map fun b => (A', Function.update u j b)) =
          ((uniform (Fin M → Sample)).bind fun u =>
            (uniform Sample).map fun b => Function.update u j b).map (fun u' => (A', u')) := by
        simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [h1, uniform_update_eq j]
    simp_rw [hinner]
    have h2 :
        ((uniform (Fin M → Matrix)).bind fun A =>
          (uniform Matrix).bind fun a =>
            (uniform (Fin M → Sample)).map fun u => (Function.update A j a, u)) =
        ((uniform (Fin M → Matrix)).bind fun A =>
          (uniform Matrix).map fun a => Function.update A j a).bind fun A' =>
            (uniform (Fin M → Sample)).map fun u => (A', u) := by
      simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [h2, uniform_update_eq j]
  exact hswap.trans hA

/-- **One-shot tight `M`-key list-OW-CPA security.** Any adversary making at most `A.maxGuesses`
guesses after seeing `M` diversified public keys sharing one secret `s` and one challenge
ciphertext recovers `m*` with probability at most:
1. one `M`-block Decision-MLWR hop replacing all `M` keys simultaneously (zero factor-of-`M`
   loss), plus
2. one `1`-block Decision-MLWR hop replacing the challenge ciphertext, plus
3. the information-theoretic residual `A.maxGuesses / |Msg|`.

Stepped through in the body. -/
theorem mKey_listOwCpa_prob_le
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (A : MKeyListOwCpaAdversary Matrix Sample CtU CtTag Msg M) :
    (mKeyListOwCpaGame pke A) true ≤
      mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A) +
      mlwrAdvantage pke.encMlwrConfig 1 (mKeyCtDistinguisher pke A) +
      (A.maxGuesses : ℝ≥0∞) / Fintype.card Msg := by
  -- One-shot `M`-block MLWR hop replacing all `M` diversified public keys with uniform.
  have hHop1 :
      (mKeyListOwCpaGame pke A) true ≤
        ((mlwrUniformDist Matrix Sample M).bind (mKeyKeysDistinguisher pke A).run) true +
        mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A) :=
    mlwr_oneshot_replace_keys_prob_le pke.keyCfg M (mKeyKeysDistinguisher pke A)
  -- Identify the uniform-PK game with the real side of the `1`-block ciphertext MLWR hop.
  have hBridge :
      (mlwrUniformDist Matrix Sample M).bind (mKeyKeysDistinguisher pke A).run =
        (mlwrRealDist pke.encMlwrConfig 1).bind (mKeyCtDistinguisher pke A).run := by
    have hct :
        (mlwrRealDist pke.encMlwrConfig 1).bind (mKeyCtDistinguisher pke A).run =
          pke.encSecretDist.bind fun s' =>
            (uniform (Matrix × Sample)).bind fun ab =>
              (mlwrUniformDist Matrix Sample M).bind fun bg =>
                (uniform Msg).bind fun m =>
                  (A.guess
                    (Function.update bg.1 A.challengeIdx ab.1,
                     Function.update bg.2 A.challengeIdx ab.2)
                    (pke.encrypt ab.1 ab.2 s' m)).map fun L => decide (m ∈ L) := by
      simp only [mlwrRealDist, mKeyCtDistinguisher, MKeyPkeScheme.encMlwrConfig,
        MKeyPkeScheme.encrypt, PMF.bind_bind, PMF.bind_map]
      refine congrArg (pke.encSecretDist.bind ·) (funext fun s' => ?_)
      rw [← uniform_fin1_eval0 (α := Matrix × Sample), PMF.bind_map]
      rfl
    rw [hct]
    -- Substitute `ab` into `bg` using `mlwrUniformDist_update_pair`.
    have hsub :
        (pke.encSecretDist.bind fun s' =>
          (uniform (Matrix × Sample)).bind fun ab =>
            (mlwrUniformDist Matrix Sample M).bind fun bg =>
              (uniform Msg).bind fun m =>
                (A.guess
                  (Function.update bg.1 A.challengeIdx ab.1,
                   Function.update bg.2 A.challengeIdx ab.2)
                  (pke.encrypt ab.1 ab.2 s' m)).map fun L => decide (m ∈ L)) =
        (pke.encSecretDist.bind fun s' =>
          (mlwrUniformDist Matrix Sample M).bind fun inst =>
            (uniform Msg).bind fun m =>
              (A.guess inst
                (pke.encrypt (inst.1 A.challengeIdx) (inst.2 A.challengeIdx) s' m)).map
                fun L => decide (m ∈ L)) := by
      refine congrArg (pke.encSecretDist.bind ·) (funext fun s' => ?_)
      have hupd := mlwrUniformDist_update_pair (Matrix := Matrix) (Sample := Sample) A.challengeIdx
      conv_rhs => rw [← hupd]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Function.update_self]
    rw [hsub]
    -- Commute independent draws `inst`, `m`, and `s'`.
    simp only [mKeyKeysDistinguisher]
    calc ((mlwrUniformDist Matrix Sample M).bind fun inst =>
            (uniform Msg).bind fun m =>
              pke.encSecretDist.bind fun s' =>
                (A.guess inst (pke.encrypt (inst.1 A.challengeIdx) (inst.2 A.challengeIdx) s' m)).map
                  fun L => decide (m ∈ L))
        = ((mlwrUniformDist Matrix Sample M).bind fun inst =>
            pke.encSecretDist.bind fun s' =>
              (uniform Msg).bind fun m =>
                (A.guess inst (pke.encrypt (inst.1 A.challengeIdx) (inst.2 A.challengeIdx) s' m)).map
                  fun L => decide (m ∈ L)) := by
            refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun inst => ?_)
            exact PMF.bind_comm (uniform Msg) pke.encSecretDist _
      _ = (pke.encSecretDist.bind fun s' =>
            (mlwrUniformDist Matrix Sample M).bind fun inst =>
              (uniform Msg).bind fun m =>
                (A.guess inst (pke.encrypt (inst.1 A.challengeIdx) (inst.2 A.challengeIdx) s' m)).map
                  fun L => decide (m ∈ L)) :=
            PMF.bind_comm (mlwrUniformDist Matrix Sample M) pke.encSecretDist _
  -- Single-secret (`1`-block) MLWR hop replacing `(u*, w*)` with uniform.
  have hHop2 :
      ((mlwrRealDist pke.encMlwrConfig 1).bind (mKeyCtDistinguisher pke A).run) true ≤
        ((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind
          (mKeyCtDistinguisher pke A).run) true +
        mlwrAdvantage pke.encMlwrConfig 1 (mKeyCtDistinguisher pke A) :=
    le_add_pmfDist _ _
  -- In the ideal uniform-CT game, `maskMsg w* m*` is uniform and independent of `m*`,
  -- so `m*` is independent of `A`'s view and lands in `L` with probability at most `maxGuesses / |Msg|`.
  have hIdeal :
      ((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind
        (mKeyCtDistinguisher pke A).run) true ≤
      (A.maxGuesses : ℝ≥0∞) / Fintype.card Msg := by
    have hrew :
        (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind
          (mKeyCtDistinguisher pke A).run =
        (mlwrUniformDist Matrix Sample M).bind fun inst =>
          (uniform CtU).bind fun u =>
            (uniform CtTag).bind fun v =>
              (A.guess inst (u, v)).bind fun L =>
                (uniform Msg).map fun m => decide (m ∈ L) := by
      -- Unfold only the outer `1`-block `mlwrUniformDist` and collapse the `Fin 1` indices.
      have h1 :
          (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind
            (mKeyCtDistinguisher pke A).run =
          ((uniform (Matrix × Sample)).bind fun ab =>
            (mlwrUniformDist Matrix Sample M).bind fun bg =>
              (uniform Msg).bind fun m =>
                (uniform CtU).bind fun u =>
                  (uniform CtMask).bind fun w =>
                    (A.guess
                      (Function.update bg.1 A.challengeIdx ab.1,
                       Function.update bg.2 A.challengeIdx ab.2)
                      (u, pke.maskMsg w m)).map fun L => decide (m ∈ L)) := by
        conv_lhs => unfold mlwrUniformDist
        simp only [mKeyCtDistinguisher, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rw [← uniform_fin1_eval0 (α := Matrix × Sample), PMF.bind_map]
        refine congrArg ((uniform (Fin 1 → Matrix × Sample)).bind ·) (funext fun f => ?_)
        have hg :
            ((uniform (Fin 1 → CtU × CtMask)).bind fun g =>
              (mlwrUniformDist Matrix Sample M).bind fun bg =>
                (uniform Msg).bind fun m =>
                  (A.guess
                    (Function.update bg.1 A.challengeIdx (f 0).1,
                     Function.update bg.2 A.challengeIdx (f 0).2)
                    ((g 0).1, pke.maskMsg (g 0).2 m)).map fun L => decide (m ∈ L)) =
            ((uniform (CtU × CtMask)).bind fun uw =>
              (mlwrUniformDist Matrix Sample M).bind fun bg =>
                (uniform Msg).bind fun m =>
                  (A.guess
                    (Function.update bg.1 A.challengeIdx (f 0).1,
                     Function.update bg.2 A.challengeIdx (f 0).2)
                    (uw.1, pke.maskMsg uw.2 m)).map fun L => decide (m ∈ L)) := by
          rw [← uniform_fin1_eval0 (α := CtU × CtMask), PMF.bind_map]
          rfl
        change ((uniform (Fin 1 → CtU × CtMask)).bind fun g =>
          (mlwrUniformDist Matrix Sample M).bind fun bg =>
            (uniform Msg).bind fun m =>
              (A.guess
                (Function.update bg.1 A.challengeIdx (f 0).1,
                 Function.update bg.2 A.challengeIdx (f 0).2)
                ((g 0).1, pke.maskMsg (g 0).2 m)).map fun L => decide (m ∈ L)) =
          ((mlwrUniformDist Matrix Sample M).bind fun bg =>
            (uniform Msg).bind fun m =>
              (uniform CtU).bind fun u =>
                (uniform CtMask).bind fun w =>
                  (A.guess
                    (Function.update bg.1 A.challengeIdx (f 0).1,
                     Function.update bg.2 A.challengeIdx (f 0).2)
                    (u, pke.maskMsg w m)).map fun L => decide (m ∈ L))
        rw [hg]
        rw [PMF.bind_comm (uniform (CtU × CtMask)) (mlwrUniformDist Matrix Sample M)]
        refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun bg => ?_)
        rw [PMF.bind_comm (uniform (CtU × CtMask)) (uniform Msg)]
        refine congrArg ((uniform Msg).bind ·) (funext fun m => ?_)
        rw [← uniform_prod_eq, PMF.bind_bind]
        simp [PMF.bind_map, Function.comp_def]
      rw [h1]
      -- Collapse `(ab, bg) ↦ update bg j ab` into `mlwrUniformDist Matrix Sample M`.
      have h2 :
          ((uniform (Matrix × Sample)).bind fun ab =>
            (mlwrUniformDist Matrix Sample M).bind fun bg =>
              (uniform Msg).bind fun m =>
                (uniform CtU).bind fun u =>
                  (uniform CtMask).bind fun w =>
                    (A.guess
                      (Function.update bg.1 A.challengeIdx ab.1,
                       Function.update bg.2 A.challengeIdx ab.2)
                      (u, pke.maskMsg w m)).map fun L => decide (m ∈ L)) =
          ((mlwrUniformDist Matrix Sample M).bind fun inst =>
            (uniform Msg).bind fun m =>
              (uniform CtU).bind fun u =>
                (uniform CtMask).bind fun w =>
                  (A.guess inst (u, pke.maskMsg w m)).map fun L => decide (m ∈ L)) := by
        conv_rhs => rw [← mlwrUniformDist_update_pair (Matrix := Matrix) (Sample := Sample) A.challengeIdx]
        simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [h2]
      refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun inst => ?_)
      -- Use bijectivity of `maskMsg · m` to replace `pke.maskMsg w m` with uniform `v : CtTag`.
      have h3 (m : Msg) (u : CtU) :
          ((uniform CtMask).bind fun w =>
            (A.guess inst (u, pke.maskMsg w m)).map fun L => decide (m ∈ L)) =
          ((uniform CtTag).bind fun v =>
            (A.guess inst (u, v)).map fun L => decide (m ∈ L)) := by
        rw [← uniform_map_bijective (fun w => pke.maskMsg w m) (pke.maskMsg_bijective m),
          PMF.bind_map]
        rfl
      simp_rw [h3]
      -- Now `A.guess inst (u, v)` is independent of `m`, so commute `m` to the innermost bind.
      rw [PMF.bind_comm (uniform Msg) (uniform CtU)]
      refine congrArg ((uniform CtU).bind ·) (funext fun u => ?_)
      rw [PMF.bind_comm (uniform Msg) (uniform CtTag)]
      refine congrArg ((uniform CtTag).bind ·) (funext fun v => ?_)
      simp only [PMF.map]
      exact PMF.bind_comm (uniform Msg) (A.guess inst (u, v)) _
    rw [hrew]
    -- Bound the expectation of `((uniform Msg).map (decide (· ∈ L))) true` by `maxGuesses / |Msg|`.
    refine pmf_bind_true_le _ _ _ fun inst _ =>
      pmf_bind_true_le _ _ _ fun u _ =>
        pmf_bind_true_le _ _ _ fun v _ =>
          pmf_bind_true_le _ _ _ fun L hL => ?_
    exact (uniform_mem_list_le L).trans
      (ENNReal.div_le_div_right (by exact_mod_cast A.guess_len_le inst (u, v) L hL) _)
  -- Combine the key hop, ciphertext hop, and ideal residual bound.
  calc (mKeyListOwCpaGame pke A) true
      ≤ ((mlwrUniformDist Matrix Sample M).bind (mKeyKeysDistinguisher pke A).run) true +
          mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A) := hHop1
    _ = ((mlwrRealDist pke.encMlwrConfig 1).bind (mKeyCtDistinguisher pke A).run) true +
          mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A) := by rw [hBridge]
    _ ≤ (((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind
            (mKeyCtDistinguisher pke A).run) true +
          mlwrAdvantage pke.encMlwrConfig 1 (mKeyCtDistinguisher pke A)) +
          mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A) := by gcongr
    _ ≤ ((A.maxGuesses : ℝ≥0∞) / Fintype.card Msg +
          mlwrAdvantage pke.encMlwrConfig 1 (mKeyCtDistinguisher pke A)) +
          mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A) := by gcongr
    _ = mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A) +
          mlwrAdvantage pke.encMlwrConfig 1 (mKeyCtDistinguisher pke A) +
          (A.maxGuesses : ℝ≥0∞) / Fintype.card Msg := by
        ac_rfl

/-- **One-shot tight `M`-key OW-CPA security.** Specializes `mKey_listOwCpa_prob_le` to a
single-guess adversary (`maxGuesses = 1`), yielding residual `|Msg|⁻¹`. -/
theorem mKey_owCpa_prob_le
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] [Fintype Msg] [Nonempty Msg] [DecidableEq Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (A : MKeyOwCpaAdversary Matrix Sample CtU CtTag Msg M) :
    (mKeyOwCpaGame pke A) true ≤
      mlwrAdvantage pke.keyCfg M (mKeyKeysDistinguisher pke A.toListAdversary) +
      mlwrAdvantage pke.encMlwrConfig 1 (mKeyCtDistinguisher pke A.toListAdversary) +
      (Fintype.card Msg : ℝ≥0∞)⁻¹ := by
  have heq : mKeyOwCpaGame pke A = mKeyListOwCpaGame pke A.toListAdversary := by
    simp only [mKeyOwCpaGame, mKeyListOwCpaGame, MKeyOwCpaAdversary.toListAdversary,
      PMF.map_comp, Function.comp_def, List.mem_singleton]
  rw [heq]
  have h := mKey_listOwCpa_prob_le pke A.toListAdversary
  simpa [MKeyOwCpaAdversary.toListAdversary, div_eq_mul_inv] using h

end Xiphos.Security
