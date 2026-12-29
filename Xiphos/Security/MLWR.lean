module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Xiphos.Oracle.Random

@[expose] public section

/-!
# Multi-sample Decision-MLWR, AEAD IND-CPA, and M-key OW-CPA

Formalizes the `M`-block Multi-Sample Decision-MLWR game (`ℓ * n * M` scalar samples sharing one
secret `s`), nonce-free one-time AEAD IND-CPA, and `M`-key (list-)OW-CPA. Proves the one-shot
tight `M`-key OW-CPA reduction (`mKey_listOwCpa_prob_le`, `mKey_owCpa_prob_le`): one `M`-block
MLWR hop (zero factor-of-`M` loss), one `1`-block ciphertext MLWR hop, and `q / |Msg|`.
Hardness of Multi-Sample Decision-MLWR itself remains a residual assumption.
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

/-- Pointwise lifting of `pmfDist` through an outer `PMF.bind` (support-aware). -/
theorem pmfDist_bind_le' {α : Type*} (μ : PMF α) (f g : α → PMF Bool) (c : α → ℝ≥0∞)
    (h : ∀ a ∈ μ.support, pmfDist (f a) (g a) ≤ c a) :
    pmfDist (μ.bind f) (μ.bind g) ≤ ∑' a, μ a * c a := by
  have hdir (p q : α → PMF Bool) (hpq : ∀ a ∈ μ.support, p a true ≤ q a true + c a) :
      (μ.bind p) true - (μ.bind q) true ≤ ∑' a, μ a * c a := by
    rw [tsub_le_iff_left, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : μ a = 0
    · simp [ha]
    · rw [← mul_add]; exact mul_le_mul_right (hpq a (by rwa [PMF.mem_support_iff])) _
  exact max_le
    (hdir f g fun a ha => (le_add_pmfDist (f a) (g a)).trans (add_le_add_right (h a ha) _))
    (hdir g f fun a ha => (le_add_pmfDist_symm (f a) (g a)).trans (add_le_add_right (h a ha) _))

/-- Pointwise `pmfDist` lifting split into a bad set `B` (charging `1`) and its complement. -/
theorem pmfDist_bind_split_sum_le {α : Type*} (P : PMF α) (f g : α → PMF Bool)
    (B : Set α) (c : α → ℝ≥0∞) (hgood : ∀ a ∈ P.support, a ∉ B → pmfDist (f a) (g a) ≤ c a) :
    pmfDist (P.bind f) (P.bind g) ≤ P.toOuterMeasure B + ∑' a, P a * c a := by
  refine (pmfDist_bind_le' P f g (fun a => B.indicator (fun _ => 1) a + c a) fun a ha => ?_).trans ?_
  · by_cases hB : a ∈ B
    · simp [Set.indicator_of_mem hB, (pmfDist_le_one (f a) (g a)).trans le_self_add]
    · simp [Set.indicator_of_notMem hB, hgood a ha hB]
  · simp_rw [mul_add, ENNReal.tsum_add, PMF.toOuterMeasure_apply]
    refine add_le_add_left (le_of_eq (tsum_congr fun a => ?_)) _
    by_cases hB : a ∈ B <;> simp [hB]

/-- Convert a two-sided `toOuterMeasure` bound on `{y | y.1 ∈ {true}}` into a `pmfDist` bound on
`.map Prod.fst`. -/
theorem pmfDist_le_of_outerMeasure' {β : Type*} (p q : PMF (Bool × β)) {ε : ℝ≥0∞}
    (h1 : p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
      q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} + ε)
    (h2 : q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
      p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} + ε) :
    pmfDist (p.map Prod.fst) (q.map Prod.fst) ≤ ε := by
  have hconv (r : PMF (Bool × β)) :
      r.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} = (r.map Prod.fst) true := by
    have hmap := PMF.toOuterMeasure_map_apply Prod.fst r ({true} : Set Bool)
    have hsing : (r.map Prod.fst).toOuterMeasure ({true} : Set Bool) = (r.map Prod.fst) true := by
      simp
    exact hmap.symm.trans hsing
  rw [hconv p, hconv q] at h1 h2
  exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)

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
from `α` preserves the uniform distribution. -/
theorem uniform_update_eq {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] (j : Fin M) :
    ((uniform (Fin M → α)).bind fun f => (uniform α).map fun x => Function.update f j x) =
      uniform (Fin M → α) := by
  classical
  ext g; rw [PMF.bind_apply, uniform_apply]
  have hinner (f : Fin M → α) :
      ((uniform α).map fun x => Function.update f j x) g =
        if ∀ k, k ≠ j → f k = g k then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.map_apply]
    by_cases hfg : ∀ k, k ≠ j → f k = g k
    · rw [ite_eq_left hfg, tsum_eq_single (g j)]
      · have hupd : Function.update f j (g j) = g := funext fun k =>
          if hk : k = j then hk ▸ by simp else by simp [hk, hfg k hk]
        simp [hupd, uniform_apply]
      · intro x hx
        exact ite_eq_right fun heq => hx (by simpa using (congrFun heq j).symm)
    · rw [ite_eq_right hfg]; refine ENNReal.tsum_eq_zero.mpr fun x => ite_eq_right fun heq => hfg ?_
      intro k hk; simpa [hk] using (congrFun heq k).symm
  simp_rw [hinner, uniform_apply]; rw [tsum_fintype]
  have hsum :
      ∑ f : Fin M → α, (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ *
        (if ∀ k, k ≠ j → f k = g k then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) =
      ∑ _a : α, (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    trans ∑ _f ∈ Finset.univ.filter (fun f : Fin M → α => ∀ k, k ≠ j → f k = g k),
        (Fintype.card (Fin M → α) : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
    · refine Finset.sum_bij (fun f _ => f j) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro f₁ hf₁ f₂ hf₂ heq; funext k
        exact if hk : k = j then hk ▸ heq
          else (Finset.mem_filter.mp hf₁).2 k hk |>.trans ((Finset.mem_filter.mp hf₂).2 k hk).symm
      · intro a _; exact ⟨Function.update g j a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => Function.update_of_ne hk a g⟩,
          by simp⟩
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_comm (Fintype.card α : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]

/-- Splitting a uniform `(M + 1)`-tuple into `Fin.init` and `Fin.last M` yields independent
uniform draws. -/
theorem uniform_fin_succ_split {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (uniform (Fin (M + 1) → α)).map (fun f => (Fin.init f, f (Fin.last M))) =
      ((uniform (Fin M → α)).bind fun g => (uniform α).map fun x => (g, x)) := by
  rw [uniform_prod_eq]
  refine uniform_map_bijective (fun f => (Fin.init f, f (Fin.last M))) ⟨?_, ?_⟩
  · intro f₁ f₂ h; funext i
    exact Fin.lastCases (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i
  · rintro ⟨g, x⟩; exact ⟨Fin.snoc g x, Prod.ext (funext fun j => by simp [Fin.init_snoc]) (by simp)⟩

/-- Marginalizing `Fin.init` from a uniform `(M + 1)`-tuple yields `uniform (Fin M → α)`. -/
theorem uniform_fin_init {M : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (uniform (Fin (M + 1) → α)).map Fin.init = uniform (Fin M → α) := by
  have h : (uniform (Fin (M + 1) → α)).map Fin.init =
      ((uniform (Fin (M + 1) → α)).map (fun f => (Fin.init f, f (Fin.last M)))).map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [h, uniform_fin_succ_split]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (a : Fin M → α) : (uniform α).map (fun _ => a) = PMF.pure a := by
    ext b; rw [PMF.map_apply, PMF.pure_apply]
    by_cases hb : b = a
    · subst hb; simp only [↓reduceIte]; exact (uniform α).tsum_coe
    · simp [hb]
  simp_rw [hconst]; exact PMF.bind_pure _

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

/-! ## XOF/sampler pseudorandomness distinguishing advantages -/

/-- Advantage of distinguisher `D` in separating a seeded sampler `(uniform Seed).map gen` from
a target distribution `targetDist` (used for `GenSecret` vs `cbdSecretPMF`). -/
noncomputable def samplerDistAdvantage {Seed Out : Type*} [Fintype Seed] [Nonempty Seed]
    (gen : Seed → Out) (targetDist : PMF Out) (D : Out → PMF Bool) : ℝ≥0∞ :=
  pmfDist (((uniform Seed).map gen).bind D) (targetDist.bind D)

/-- Advantage of distinguisher `D` in separating `M` matrices expanded from independent uniform
seeds via `genMat` from `M` independent uniform matrices in `Matrix`. -/
noncomputable def genMatDistAdvantage {Seed Matrix : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Matrix] [Nonempty Matrix] (M : ℕ) (genMat : Seed → Matrix)
    (D : (Fin M → Matrix) → PMF Bool) : ℝ≥0∞ :=
  pmfDist (((uniform (Fin M → Seed)).map fun r j => genMat (r j)).bind D)
    ((uniform (Fin M → Matrix)).bind D)

/-- Lift a matrix-indexed `MLWRConfig` to a **seed-visible** `MLWRConfig` via a deterministic XOF
matrix expander `genMat : Seed → Matrix` (matching Kopis's wire format `pk_d = (b_d, rho_d)` with
zero `invGenMat` or `genMat_injective` assumption).

**Assumption distinction (CF-04):** Because `MLWRInstance Seed Sample M = (Fin M → Seed) × (Fin M → Sample)`
exposes the raw seeds `rho_j` directly to the distinguisher, `mlwrAdvantage (cfg.ofSeeded genMat) M D`
is the **seeded** Multi-Sample Decision-MLWR assumption, which is distinct from (and potentially
stronger than) **matrix-only** Multi-Sample Decision-MLWR `mlwrAdvantage cfg M D` where only the
expanded matrices `genMat (rho_j)` are visible. Use `mlwrAdvantage_ofSeeded_le` when a distinguisher
accesses each seed only via `genMat`. -/
def MLWRConfig.ofSeeded {Secret Seed Matrix Sample : Type*}
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : Seed → Matrix) :
    MLWRConfig Secret Seed Sample where
  secretDist := cfg.secretDist
  roundProd := fun rho s => cfg.roundProd (genMat rho) s

/-- Explicit name for **seed-visible** Multi-Sample Decision-MLWR advantage
(`mlwrAdvantage (cfg.ofSeeded genMat) M D`), distinguishing it from matrix-only Decision-MLWR
(`mlwrAdvantage cfg M D`). -/
noncomputable abbrev seededMlwrAdvantage {Secret Seed Matrix Sample : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : Seed → Matrix) (M : ℕ)
    (D : MLWRDistinguisher Seed Sample M) : ℝ≥0∞ :=
  mlwrAdvantage (cfg.ofSeeded genMat) M D

/-- **Seeded-to-matrix MLWR reduction (for matrix-only distinguishers).** Any distinguisher that
inspects each seed `rho_j` only through its expanded matrix `genMat (rho_j)` reduces seed-visible
`M`-block MLWR (`seededMlwrAdvantage` / `MLWRConfig.ofSeeded`) to matrix-only `M`-block MLWR plus
two `genMatDistAdvantage` terms. Does **not** apply to distinguishers that inspect raw seeds `rho_j`
directly. -/
theorem mlwrAdvantage_ofSeeded_le {Secret Seed Matrix Sample : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Matrix] [Nonempty Matrix]
    [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : Seed → Matrix) (M : ℕ)
    (D : MLWRDistinguisher Matrix Sample M) :
    let Dseed : MLWRDistinguisher Seed Sample M :=
      ⟨fun inst => D.run (fun j => genMat (inst.1 j), inst.2)⟩
    mlwrAdvantage (cfg.ofSeeded genMat) M Dseed ≤
      mlwrAdvantage cfg M D +
      genMatDistAdvantage M genMat (fun A => cfg.secretDist.bind fun s =>
        D.run (A, fun j => cfg.roundProd (A j) s)) +
      genMatDistAdvantage M genMat (fun A => (uniform (Fin M → Sample)).bind fun u =>
        D.run (A, u)) := by
  intro Dseed
  have hR : (mlwrRealDist (cfg.ofSeeded genMat) M).bind Dseed.run =
      ((uniform (Fin M → Seed)).map fun r j => genMat (r j)).bind fun A =>
        cfg.secretDist.bind fun s => D.run (A, fun j => cfg.roundProd (A j) s) := by
    simp only [mlwrRealDist, MLWRConfig.ofSeeded, Dseed, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    exact PMF.bind_comm _ _ _
  have hR' : (mlwrRealDist cfg M).bind D.run =
      (uniform (Fin M → Matrix)).bind fun A =>
        cfg.secretDist.bind fun s => D.run (A, fun j => cfg.roundProd (A j) s) := by
    simp only [mlwrRealDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  have hU : (mlwrUniformDist Seed Sample M).bind Dseed.run =
      ((uniform (Fin M → Seed)).map fun r j => genMat (r j)).bind fun A =>
        (uniform (Fin M → Sample)).bind fun u => D.run (A, u) := by
    simp only [mlwrUniformDist, Dseed, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hU' : (mlwrUniformDist Matrix Sample M).bind D.run =
      (uniform (Fin M → Matrix)).bind fun A =>
        (uniform (Fin M → Sample)).bind fun u => D.run (A, u) := by
    simp only [mlwrUniformDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  unfold mlwrAdvantage genMatDistAdvantage
  rw [hR, hR', hU, hU']
  set rS := ((uniform (Fin M → Seed)).map fun r j => genMat (r j)).bind fun A =>
    cfg.secretDist.bind fun s => D.run (A, fun j => cfg.roundProd (A j) s)
  set rM := (uniform (Fin M → Matrix)).bind fun A =>
    cfg.secretDist.bind fun s => D.run (A, fun j => cfg.roundProd (A j) s)
  set uM := (uniform (Fin M → Matrix)).bind fun A =>
    (uniform (Fin M → Sample)).bind fun u => D.run (A, u)
  set uS := ((uniform (Fin M → Seed)).map fun r j => genMat (r j)).bind fun A =>
    (uniform (Fin M → Sample)).bind fun u => D.run (A, u)
  calc pmfDist rS uS
      ≤ pmfDist rS rM + pmfDist rM uS := pmfDist_triangle rS rM uS
    _ ≤ pmfDist rS rM + (pmfDist rM uM + pmfDist uM uS) := by gcongr; exact pmfDist_triangle rM uM uS
    _ = pmfDist rM uM + pmfDist rS rM + pmfDist uS uM := by rw [pmfDist_symm uM uS]; ac_rfl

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

/-- **Seeded `MKeyPkeScheme` lifting.** Lift a matrix-indexed `MKeyPkeScheme` to a seed-indexed
`MKeyPkeScheme` via `genMat : Seed → Matrix`, keeping `encSecretDist` unchanged (so `genSecret`
is charged explicitly via `samplerDistAdvantage`). -/
def MKeyPkeScheme.ofSeeded {Secret EncSecret Seed Matrix Sample CtU CtMask CtTag Msg : Type*}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) :
    MKeyPkeScheme Secret EncSecret Seed Sample CtU CtMask CtTag Msg where
  keyCfg := pke.keyCfg.ofSeeded genMat
  encSecretDist := pke.encSecretDist
  encU rho s' := pke.encU (genMat rho) s'
  encMask := pke.encMask
  maskMsg := pke.maskMsg
  maskMsg_bijective := pke.maskMsg_bijective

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
instance leaves `mlwrUniformDist` unchanged. -/
theorem mlwrUniformDist_update_pair {Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {M : ℕ} (j : Fin M) :
    ((uniform (Matrix × Sample)).bind fun ab =>
      (mlwrUniformDist Matrix Sample M).map fun bg =>
        (Function.update bg.1 j ab.1, Function.update bg.2 j ab.2)) =
      mlwrUniformDist Matrix Sample M := by
  rw [← uniform_prod_eq]
  simp only [mlwrUniformDist, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  trans (uniform (Fin M → Matrix)).bind fun A => (uniform Matrix).bind fun a =>
      (uniform (Fin M → Sample)).bind fun u => (uniform Sample).map fun b =>
        (Function.update A j a, Function.update u j b)
  · trans (uniform Matrix).bind fun a => (uniform (Fin M → Matrix)).bind fun A =>
        (uniform Sample).bind fun b => (uniform (Fin M → Sample)).map fun u =>
          (Function.update A j a, Function.update u j b)
    · congr 1; funext a; exact PMF.bind_comm _ _ _
    · rw [PMF.bind_comm]; congr 1; funext A; congr 1; funext a; exact PMF.bind_comm _ _ _
  · have hS (A : Fin M → Matrix) (a : Matrix) :=
      congrArg (PMF.map fun u' => (Function.update A j a, u')) (uniform_update_eq (α := Sample) j)
    have hM := congrArg (fun μ => μ.bind fun A' => (uniform (Fin M → Sample)).map fun u => (A', u))
      (uniform_update_eq (α := Matrix) j)
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map, Function.comp_def] at hS hM
    simp_rw [hS]; exact hM

/-- Uniform-PK real-ciphertext bridge for the one-shot `M`-key MLWR reduction. -/
theorem mlwr_replace_keys_and_ct_bridge
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg β : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] [Fintype Msg] [Nonempty Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (j : Fin M) (body : MLWRInstance Matrix Sample M → (CtU × CtTag) → Msg → PMF β) :
    ((mlwrUniformDist Matrix Sample M).bind fun inst =>
      (uniform Msg).bind fun m =>
        pke.encSecretDist.bind fun s' =>
          body inst (pke.encrypt (inst.1 j) (inst.2 j) s' m) m) =
    ((mlwrRealDist pke.encMlwrConfig 1).bind fun ctInst =>
      (mlwrUniformDist Matrix Sample M).bind fun bg =>
        (uniform Msg).bind fun m =>
          body (Function.update bg.1 j (ctInst.1 0).1, Function.update bg.2 j (ctInst.1 0).2)
            ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 m) m) := by
  have hrhs :
      ((mlwrRealDist pke.encMlwrConfig 1).bind fun ctInst =>
        (mlwrUniformDist Matrix Sample M).bind fun bg =>
          (uniform Msg).bind fun m =>
            body (Function.update bg.1 j (ctInst.1 0).1, Function.update bg.2 j (ctInst.1 0).2)
              ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 m) m) =
      (pke.encSecretDist.bind fun s' =>
        (mlwrUniformDist Matrix Sample M).bind fun inst =>
          (uniform Msg).bind fun m =>
            body inst (pke.encrypt (inst.1 j) (inst.2 j) s' m) m) := by
    simp only [mlwrRealDist, MKeyPkeScheme.encMlwrConfig, MKeyPkeScheme.encrypt,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext s'
    trans (uniform (Matrix × Sample)).bind fun ab =>
      (mlwrUniformDist Matrix Sample M).bind fun bg =>
        (uniform Msg).bind fun m =>
          body (Function.update bg.1 j ab.1, Function.update bg.2 j ab.2)
            (pke.encU ab.1 s', pke.maskMsg (pke.encMask ab.2 s') m) m
    · rw [← uniform_fin1_eval0 (α := Matrix × Sample), PMF.bind_map]; rfl
    · conv_rhs => rw [← mlwrUniformDist_update_pair (Matrix := Matrix) (Sample := Sample) j]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Function.update_self]
  rw [hrhs]
  trans (mlwrUniformDist Matrix Sample M).bind fun inst => pke.encSecretDist.bind fun s' =>
      (uniform Msg).bind fun m => body inst (pke.encrypt (inst.1 j) (inst.2 j) s' m) m
  · congr 1; funext inst; exact PMF.bind_comm _ _ _
  · exact PMF.bind_comm _ _ _

/-- Ideal-ciphertext simplification for the one-shot `M`-key MLWR reduction: collapsing the
`1`-block uniform ciphertext instance and applying bijectivity of `maskMsg · m` yields an
independent uniform `(inst, (u, v), m)`. -/
theorem mlwr_replace_keys_and_ct_ideal
    {Secret EncSecret Matrix Sample CtU CtMask CtTag Msg β : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] [Fintype Msg] [Nonempty Msg] {M : ℕ}
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (j : Fin M) (body : MLWRInstance Matrix Sample M → (CtU × CtTag) → Msg → PMF β) :
    ((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun ctInst =>
      (mlwrUniformDist Matrix Sample M).bind fun bg =>
        (uniform Msg).bind fun m =>
          body (Function.update bg.1 j (ctInst.1 0).1, Function.update bg.2 j (ctInst.1 0).2)
            ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 m) m) =
    ((mlwrUniformDist Matrix Sample M).bind fun inst =>
      (uniform CtU).bind fun u =>
        (uniform CtTag).bind fun v =>
          (uniform Msg).bind fun m =>
            body inst (u, v) m) := by
  have h1 :
      ((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun ctInst =>
        (mlwrUniformDist Matrix Sample M).bind fun bg =>
          (uniform Msg).bind fun m =>
            body (Function.update bg.1 j (ctInst.1 0).1, Function.update bg.2 j (ctInst.1 0).2)
              ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 m) m) =
      ((uniform (Matrix × Sample)).bind fun ab =>
        (mlwrUniformDist Matrix Sample M).bind fun bg =>
          (uniform Msg).bind fun m =>
            (uniform CtU).bind fun u =>
              (uniform CtMask).bind fun w =>
                body (Function.update bg.1 j ab.1, Function.update bg.2 j ab.2)
                  (u, pke.maskMsg w m) m) := by
    unfold mlwrUniformDist
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [← uniform_fin1_eval0 (α := Matrix × Sample), PMF.bind_map]
    congr 1; funext f
    have hg :
        ((uniform (Fin 1 → CtU × CtMask)).bind fun g =>
          (uniform (Fin M → Matrix)).bind fun A => (uniform (Fin M → Sample)).bind fun u =>
            (uniform Msg).bind fun m =>
              body (Function.update A j (f 0).1, Function.update u j (f 0).2)
                ((g 0).1, pke.maskMsg (g 0).2 m) m) =
        ((uniform (CtU × CtMask)).bind fun uw =>
          (mlwrUniformDist Matrix Sample M).bind fun bg => (uniform Msg).bind fun m =>
            body (Function.update bg.1 j (f 0).1, Function.update bg.2 j (f 0).2)
              (uw.1, pke.maskMsg uw.2 m) m) := by
      rw [← uniform_fin1_eval0 (α := CtU × CtMask), PMF.bind_map]
      simp only [mlwrUniformDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine hg.trans ?_
    rw [PMF.bind_comm (uniform (CtU × CtMask)) (mlwrUniformDist Matrix Sample M)]
    simp only [mlwrUniformDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext bg; congr 1; funext u; rw [PMF.bind_comm]; congr 1; funext m
    rw [← uniform_prod_eq, PMF.bind_bind]; simp [PMF.bind_map, Function.comp_def]
  rw [h1]
  have h2 :
      ((uniform (Matrix × Sample)).bind fun ab =>
        (mlwrUniformDist Matrix Sample M).bind fun bg =>
          (uniform Msg).bind fun m =>
            (uniform CtU).bind fun u =>
              (uniform CtMask).bind fun w =>
                body (Function.update bg.1 j ab.1, Function.update bg.2 j ab.2)
                  (u, pke.maskMsg w m) m) =
      ((mlwrUniformDist Matrix Sample M).bind fun inst =>
        (uniform Msg).bind fun m =>
          (uniform CtU).bind fun u =>
            (uniform CtMask).bind fun w =>
              body inst (u, pke.maskMsg w m) m) := by
    conv_rhs => rw [← mlwrUniformDist_update_pair (Matrix := Matrix) (Sample := Sample) j]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [h2]; congr 1; funext inst
  have h3 (m : Msg) (u : CtU) :
      ((uniform CtMask).bind fun w => body inst (u, pke.maskMsg w m) m) =
      ((uniform CtTag).bind fun v => body inst (u, v) m) := by
    rw [← uniform_map_bijective (fun w => pke.maskMsg w m) (pke.maskMsg_bijective m), PMF.bind_map]
    rfl
  simp_rw [h3]; rw [PMF.bind_comm]; congr 1; funext u; exact PMF.bind_comm _ _ _

/-- **One-shot tight `M`-key list-OW-CPA security.** Any adversary making at most `A.maxGuesses`
guesses recovers `m*` with probability at most one `M`-block MLWR hop, one `1`-block ciphertext
MLWR hop, plus `A.maxGuesses / |Msg|`. -/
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
  let body (inst : MLWRInstance Matrix Sample M) (ct : CtU × CtTag) (m : Msg) : PMF Bool :=
    (A.guess inst ct).map fun L => decide (m ∈ L)
  have hHop1 := mlwr_oneshot_replace_keys_prob_le pke.keyCfg M (mKeyKeysDistinguisher pke A)
  have hBridge := mlwr_replace_keys_and_ct_bridge pke A.challengeIdx body
  have hHop2 := le_add_pmfDist ((mlwrRealDist pke.encMlwrConfig 1).bind (mKeyCtDistinguisher pke A).run)
    ((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind (mKeyCtDistinguisher pke A).run)
  have hIdeal :
      ((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind
        (mKeyCtDistinguisher pke A).run) true ≤
      (A.maxGuesses : ℝ≥0∞) / Fintype.card Msg := by
    have hrew := mlwr_replace_keys_and_ct_ideal pke A.challengeIdx body
    change ((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun ctInst =>
      (mlwrUniformDist Matrix Sample M).bind fun bg =>
        (uniform Msg).bind fun m =>
          body (Function.update bg.1 A.challengeIdx (ctInst.1 0).1,
                Function.update bg.2 A.challengeIdx (ctInst.1 0).2)
            ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 m) m) true ≤ _
    rw [hrew]
    refine pmf_bind_true_le _ _ _ fun inst _ => pmf_bind_true_le _ _ _ fun u _ =>
      pmf_bind_true_le _ _ _ fun v _ => ?_
    change ((uniform Msg).bind fun m => (A.guess inst (u, v)).map fun L => decide (m ∈ L)) true ≤ _
    rw [show ((uniform Msg).bind fun m => (A.guess inst (u, v)).map fun L => decide (m ∈ L)) =
          ((A.guess inst (u, v)).bind fun L => (uniform Msg).map fun m => decide (m ∈ L)) from by
        simp only [PMF.map]; exact PMF.bind_comm _ _ _]
    exact pmf_bind_true_le _ _ _ fun L hL => (uniform_mem_list_le L).trans
      (ENNReal.div_le_div_right (by exact_mod_cast A.guess_len_le inst (u, v) L hL) _)
  refine hHop1.trans ?_
  rw [show (mlwrUniformDist Matrix Sample M).bind (mKeyKeysDistinguisher pke A).run =
      (mlwrRealDist pke.encMlwrConfig 1).bind (mKeyCtDistinguisher pke A).run from hBridge]
  refine (add_le_add_left (hHop2.trans (add_le_add_left hIdeal _)) _).trans_eq ?_
  unfold mlwrAdvantage; ac_rfl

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
