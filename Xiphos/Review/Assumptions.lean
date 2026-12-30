module

public import Xiphos.Review.Primitives
public import Xiphos.Kopis.SpreadBridge
public import Xiphos.Kopis.DFRBridge

@[expose] public section

/-!
# What a sampler or decryption-failure premise asks for

Write A for a matrix, s for the wallet secret and u for the ephemeral secret.
The point tests compare two distributions at one output. A matrix qualifies for the
vector test according to a collision probability under two independent ideal draws.

The tail premise uses a joint law ν. It constrains each noise coordinate separately.
The proofs below change how that premise is written and leave its discharge to the caller.
-/

namespace Xiphos.Review

open Xiphos.Kopis Xiphos.Kopis.SpreadBridge
open scoped ENNReal

/-- A is admissible at τ when the compressed vectors collide with probability at most τ. -/
def admissible (P : XiphosParams) (τ : ℝ≥0∞) (A : MatR (ZMod P.q) P.n P.ℓ) : Prop :=
  ((cbdSecretPMF P).bind fun u => (cbdSecretPMF P).map fun v =>
    decide (compressToR10 P (matVecMul A u) = compressToR10 P (matVecMul A v))) true ≤ τ

example : admissible = admissibleKopisMat := rfl

/-- Dᵥ checks one specified compressed vector c. -/
noncomputable def vectorTest (P : XiphosParams) (A : MatR (ZMod P.q) P.n P.ℓ)
    (c : VecR (ZMod P.p) P.n P.ℓ) (u : VecR (ZMod P.q) P.n P.ℓ) : PMF Bool :=
  PMF.pure (decide (compressToR10 P (matVecMul A u) = c))

example : vectorTest = kopisSpreadVecDist := rfl

/-- Dₑ checks the image of u modulo p directly. It has no matrix input. -/
noncomputable def embeddingTest (P : XiphosParams) (c : VecR (ZMod P.p) P.n P.ℓ)
    (u : VecR (ZMod P.q) P.n P.ℓ) : PMF Bool :=
  PMF.pure (decide (vecMap (castQP P) u = c))

example : embeddingTest = kopisSpreadEmbedDist := rfl

/-- The one-matrix test flags a failed collision threshold. Its cost is unrestricted. -/
noncomputable def badOne (P : XiphosParams) (τ : ℝ≥0∞)
    (A : Fin 1 → MatR (ZMod P.q) P.n P.ℓ) : PMF Bool :=
  letI : Decidable (admissible P τ (A 0)) := Classical.propDecidable _
  PMF.pure (!decide (admissible P τ (A 0)))

example : badOne = kopisBadMatDist := rfl

/-- The M-matrix test flags any failed threshold among the published keys. -/
noncomputable def badAny (P : XiphosParams) (M : ℕ) (τ : ℝ≥0∞)
    (A : Fin M → MatR (ZMod P.q) P.n P.ℓ) : PMF Bool :=
  letI : Decidable (∃ j, ¬ admissible P τ (A j)) := Classical.propDecidable _
  PMF.pure (decide (∃ j, ¬ admissible P τ (A j)))

example : badAny = kopisBadMatMultiDist := rfl

section Tail

variable (P : XiphosParams) {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (A : Ω → MatR (ZMod P.q) P.n P.ℓ) (s u : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P)

/-- For each k, the probability that noise leaves [−q/4, q/4) must be at most ε.
In the composed quantum bounds the message m here is zero. -/
def coefficientTail (ε : ℝ) : Prop :=
  ∀ k : Fin P.n, pmfProb ν (fun ω =>
    kopisNoiseQExceeds P ((pkeNoiseQ P (A ω) (s ω) (u ω) m).coeff k)) ≤ ε

/-- The exact coefficient identity recovers the linear form used in the proof. -/
theorem coefficientTail_iff (ε : ℝ) :
    coefficientTail P ν A s u m ε ↔ KopisCoeffTailBound P ν A s u m ε := by
  unfold coefficientTail
  simp only [pkeNoiseQ_coeff_eq_dfrLinearForm]
  exact ⟨fun h => ⟨h⟩, fun h => h.hmarg⟩

/-- The premise named “independence” uses the ideal tail as the cap.
It asserts only a one-sided comparison of marginals. -/
example :
    coefficientTail P ν A s u m
      (pmfProb (kopisCoeffSamplePMF P) fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ↔
    KopisDfrIndependenceAssumption P ν A s u m := by
  rw [coefficientTail_iff]
  exact ⟨fun h => ⟨h.hmarg⟩, fun h => ⟨h.hmarg⟩⟩

end Tail

end Xiphos.Review
