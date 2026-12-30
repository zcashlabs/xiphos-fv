module

public import Xiphos.QROM.Capstones
public import Xiphos.Review.Primitives

@[expose] public section

/-!
# Which wallet issued the challenge key?

Each wallet publishes M keys. The adversary sees the seed ρ and rounded sample for each
key, including a fresh challenge from wallet b. It wins by guessing b.

## Two experiments

* In the classical game, the challenger and adversary share a random oracle log.
* In the quantum game, the challenger programs two rows of a fixed table. Equal master
  seeds contribute zero to the average. The oracle schedule precedes the public view.

Each bound charges two seed-visible MLWR advantages. The numerical specializations count
samples but still quantify over the environment.
-/

namespace Xiphos.Review.Unlink

open Xiphos.Oracle Xiphos.Security Xiphos.QROM
open scoped ENNReal

/-! ## Public inputs -/

variable {T : XiphosTypes} {M : ℕ}

/-- The two lists of diversifiers d₀ and d₁ may overlap. The challenge d★ must be
fresh for both lists, and each list has distinct entries. -/
def diversifiers {Div : Type*} (d₀ d₁ : Fin M → Div) (dStar : Div)
    (h₀ : Function.Injective d₀) (h₁ : Function.Injective d₁)
    (f₀ : ∀ j, dStar ≠ d₀ j) (f₁ : ∀ j, dStar ≠ d₁ j) : UnlinkabilityDiversifiers Div M :=
  ⟨d₀, d₁, dStar, h₀, h₁, f₀, f₁⟩

example {Div : Type*} (d : UnlinkabilityDiversifiers Div M) :
    diversifiers d.d0 d.d1 d.dStar d.d0_injective d.d1_injective d.dStar_ne_d0 d.dStar_ne_d1 =
      d := rfl

section Advantages

variable {Secret Seed Matrix Sample : Type*}

/-- The view V consists of the first M pairs from each wallet and the last pair from
wallet b. Each pair contains a raw seed and a sample. -/
def view (x y : (Fin (M + 1) → Seed) × (Fin (M + 1) → Sample)) (b : Bool) :
    UnlinkabilityView Seed Sample M :=
  ((Fin.init x.1, Fin.init x.2), (Fin.init y.1, Fin.init y.2),
   if b then (y.1 (Fin.last M), y.2 (Fin.last M)) else (x.1 (Fin.last M), x.2 (Fin.last M)))

example : @view M Seed Sample = @unlinkViewFromPair Seed Sample M := rfl

/-! ## Two seed-visible distinguishing gaps -/

variable [Fintype Seed] [Nonempty Seed] [Fintype Sample] [Nonempty Sample]
  (cfg : MLWRConfig Secret Matrix Sample) (G : Seed → Matrix)
  (B : UnlinkabilityAdversary Seed Sample M)

/-- Real blocks R use a single secret s and independent seeds ρ. G expands each seed. -/
noncomputable def real (n : ℕ) : PMF ((Fin n → Seed) × (Fin n → Sample)) :=
  cfg.secretDist.bind fun s =>
    (uniform (Fin n → Seed)).map fun ρ => (ρ, fun j => cfg.roundProd (G (ρ j)) s)

/-- Uniform blocks U retain the seeds and replace all samples independently. -/
noncomputable def ideal (Seed Sample : Type*) [Fintype Seed] [Nonempty Seed]
    [Fintype Sample] [Nonempty Sample] (n : ℕ) : PMF ((Fin n → Seed) × (Fin n → Sample)) :=
  (uniform (Fin n → Seed)).bind fun ρ =>
    (uniform (Fin n → Sample)).map fun u => (ρ, u)

example (n : ℕ) : real cfg G n = mlwrRealDist (cfg.ofSeeded G) n := rfl
example (n : ℕ) : ideal Seed Sample n = mlwrUniformDist Seed Sample n := rfl

/-- Δ₀ replaces wallet 0 while wallet 1 is real. B guesses from the public view alone. -/
noncomputable def delta₀ : ℝ≥0∞ :=
  seededGap cfg G (M + 1) ⟨fun x =>
    (real cfg G (M + 1)).bind fun y =>
      (uniform Bool).bind fun b => (B.run (view x y b)).map fun guess => decide (guess = b)⟩

/-- Δ₁ replaces wallet 1 after wallet 0 has become uniform. -/
noncomputable def delta₁ : ℝ≥0∞ :=
  seededGap cfg G (M + 1) ⟨fun y =>
    (ideal Seed Sample (M + 1)).bind fun x =>
      (uniform Bool).bind fun b => (B.run (view x y b)).map fun guess => decide (guess = b)⟩

example : delta₀ cfg G B =
    mlwrAdvantage (cfg.ofSeeded G) (M + 1) (unlinkDist0 (cfg.ofSeeded G) M B) := rfl
example : delta₁ cfg G B =
    mlwrAdvantage (cfg.ofSeeded G) (M + 1) (unlinkDist1 Seed Sample M B) := rfl

end Advantages

/-! ## Classical random oracles -/

section Classical

variable {Secret Matrix Sample : Type*}

/-- A can choose its next query after seeing earlier replies. Each oracle budget qᵢ
must hold on every view. -/
def classicalAdversary
    (run : UnlinkabilityView T.Seed Sample M → MultiOracleComp (hashes T) Bool)
    (q : XiphosOracleId → ℕ) (bounded : ∀ v, (run v).QueryBound q) :
    AdaptiveSeededUnlinkabilityAdversary T Sample M :=
  ⟨run, q, bounded⟩

variable (d : UnlinkabilityDiversifiers T.Div M)
  (cfg : MLWRConfig Secret Matrix Sample) (G : T.Seed → Matrix)
  (A : AdaptiveSeededUnlinkabilityAdversary T Sample M)

example : classicalAdversary A.run A.q A.queryBound = A := rfl

/-- In the two MLWR terms, B runs A on an initially empty oracle log. -/
noncomputable def classicalTest : UnlinkabilityAdversary T.Seed Sample M where
  run v := ((A.run v).runRandom []).map Prod.fst

example : classicalTest A = A.toPlain := rfl

/-- The ROM game draws secrets, the wallet bit and master seeds. `queryDivTuple` reads
H_div on each pair of master seed and diversifier. Repeated inputs share a reply. -/
noncomputable def romGame : PMF Bool :=
  cfg.secretDist.bind fun s₀ =>
  cfg.secretDist.bind fun s₁ =>
  (uniform Bool).bind fun b =>
  (uniform T.Seed).bind fun ms₀ =>
  (uniform T.Seed).bind fun ms₁ =>
    let play :=
      queryDivTuple ms₀ M d.d0 >>= fun ρ₀ =>
      queryDivTuple ms₁ M d.d1 >>= fun ρ₁ =>
      .query .H_div (if b then ms₁ else ms₀, d.dStar) fun ρ =>
        A.run ((ρ₀, fun j => cfg.roundProd (G (ρ₀ j)) s₀),
               (ρ₁, fun j => cfg.roundProd (G (ρ₁ j)) s₁),
               (ρ, cfg.roundProd (G ρ) (if b then s₁ else s₀))) >>= fun guess =>
          .pure (decide (guess = b))
    (play.runRandom []).map Prod.fst

example : romGame d cfg G A = unlinkRomSeededTrueGuessGame d cfg G A := rfl

end Classical

/-! ## Quantum random oracles -/

variable {Secret Matrix Sample : Type} {m : ℕ} {W : Type}
  [Fintype T.Div] [DecidableEq T.Div] [Fintype T.Ct] [Fintype T.Pk]
  [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype W] [DecidableEq W]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] [Fintype Secret]

/-- E fixes the key law, diversifiers, expansion G, seed decoding and base tables H.
Decoding is a bijection between m-bit strings and seeds. -/
def environment (cfg : MLWRConfig Secret Matrix Sample) (d : UnlinkabilityDiversifiers T.Div M)
    (G : T.Seed → Matrix) (decode : BitVec m ≃ T.Seed)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)) :
    InteractiveSeededUnlinkEnv T Secret Matrix Sample M m :=
  ⟨cfg, d, G, decode, H⟩

/-- A fixes a single schedule σ. Its state, unitaries and final projector may depend
on the view. No decryption queries occur. -/
def quantumAdversary (σ : Fin 1 → List XiphosOracleId)
    (ψ : UnlinkabilityView T.Seed Sample M → QState (MultiReg (xiphosQDom T) (fun _ => m) W))
    (norm : ∀ v, ‖ψ v‖ = 1)
    (U : UnlinkabilityView T.Seed Sample M → (r : Fin 1) →
      Transcript Unit Unit r.val → Fin ((σ r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W)))
    (unitary : ∀ v r τ k, IsUnitary (U v r τ k))
    (P : UnlinkabilityView T.Seed Sample M → Transcript Unit Unit 0 →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W)))
    (proj : ∀ v τ, IsProj (P v τ)) : InteractiveUnlinkQAdv T T.Seed Sample M m W :=
  ⟨σ, ψ, norm, U, unitary, P, proj⟩

section Quantum

variable (E : InteractiveSeededUnlinkEnv T Secret Matrix Sample M m)
  (A : InteractiveUnlinkQAdv T T.Seed Sample M m W)

example : environment E.cfg E.divs E.genMat E.toSeedEquiv E.baseTables = E := rfl

example : quantumAdversary A.sched A.initStateOf A.initStateOf_norm A.blockUnitariesOf
    A.blockUnitariesOf_unitary A.outProjOf A.outProjOf_isProj = A := rfl

/-- H_div programs each wallet’s row and leaves the other rows fixed. Wallet 0 has
priority when the rows coincide. The score then discards the win. -/
def divOracle (ms₀ ms₁ : T.Seed) (ρ₀ ρ₁ : T.Div → T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  if p.1 = ms₀ then E.toSeedEquiv.symm (ρ₀ p.2)
  else if p.1 = ms₁ then E.toSeedEquiv.symm (ρ₁ p.2)
  else E.baseTables .H_div p

example (ms₀ ms₁ : T.Seed) (ρ₀ ρ₁ : T.Div → T.Seed) :
    divOracle E ms₀ ms₁ ρ₀ ρ₁ = E.oracle01 ms₁ ms₀ ρ₁ ρ₀ := rfl

/-- Score a correct guess only on distinct master seeds. Here p is the probability
that the adversary outputs one. -/
noncomputable def score {Seed : Type} [DecidableEq Seed] (ms₀ ms₁ : Seed)
    (b : Bool) (p : ℝ) : ℝ :=
  if ms₀ = ms₁ then 0 else if b then p else 1 - p

example {Seed : Type} [DecidableEq Seed] (ms : Seed) (b : Bool) (p : ℝ) :
    score ms ms b p = 0 := by simp [score]

/-- The QROM score averages over two independent functions ρ₀ and ρ₁. Equal master
seeds contribute zero and still count in the denominator. -/
noncomputable def qromWin : ℝ :=
  ∑ s₀ : Secret, (E.cfg.secretDist s₀).toReal *
  ∑ s₁ : Secret, (E.cfg.secretDist s₁).toReal *
  ∑ ρ₀ : T.Div → T.Seed, (uniform (T.Div → T.Seed) ρ₀).toReal *
  ∑ ρ₁ : T.Div → T.Seed, (uniform (T.Div → T.Seed) ρ₁).toReal *
  ∑ b : Bool, (uniform Bool b).toReal *
    let x := fun j => ρ₀ ((Fin.snoc E.divs.d0 E.divs.dStar : Fin (M + 1) → T.Div) j)
    let y := fun j => ρ₁ ((Fin.snoc E.divs.d1 E.divs.dStar : Fin (M + 1) → T.Div) j)
    let v := view (x, fun j => E.cfg.roundProd (E.genMat (x j)) s₀)
                  (y, fun j => E.cfg.roundProd (E.genMat (y j)) s₁) b
    (∑ ms₁ : T.Seed, (∑ ms₀ : T.Seed,
      let H := mergeTables .H_div (dropOracle E.baseTables .H_div) (divOracle E ms₀ ms₁ ρ₀ ρ₁)
      let p := interactiveProb (A.toInteractiveQAlg v) H (fun k => Fin.elim0 k)
      score ms₀ ms₁ b p) / (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)

example : qromWin E A = E.probQromGuessNoColl A := rfl

/-- The MLWR tests use A's output distribution on the unchanged base tables. -/
noncomputable def quantumTest : UnlinkabilityAdversary T.Seed Sample M where
  run v := bernoulliPMF
    (interactiveProb (A.toInteractiveQAlg v) E.baseTables (fun k => Fin.elim0 k))
    (interactiveProb_nonneg _ _ _) (interactiveProb_le_one _ _ _)

example : quantumTest E A = unlinkSeededMlwrAdv E A := rfl

end Quantum

end Xiphos.Review.Unlink

namespace Xiphos.TrustedDefs

open Xiphos.Security Xiphos.QROM Xiphos.Review.Unlink
open scoped ENNReal

/-! ## Bounds for the two games -/

/-- **Classical unlinkability.** Only queries to `H_div` enter the additive oracle loss.
The game uses the same log for the two wallets even when their master seeds coincide. -/
theorem adaptive_seeded_unlinkability_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : AdaptiveSeededUnlinkabilityAdversary T Sample M) :
    romGame divs cfg genMat A true ≤
      (2 : ℝ≥0∞)⁻¹ + delta₀ cfg genMat (classicalTest A) + delta₁ cfg genMat (classicalTest A) +
      (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed :=
  Security.adaptive_seeded_unlinkability_prob_le divs cfg genMat A

example : @TrustedDefs.adaptive_seeded_unlinkability_prob_le =
    @Security.adaptive_seeded_unlinkability_prob_le := rfl

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [DecidableEq T.Div] [Fintype T.Ct] [Fintype T.Pk]
  [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype Matrix] [Nonempty Matrix]
  [Fintype Sample] [Nonempty Sample] [Fintype Secret]
  {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- **Quantum unlinkability.** The schedule precedes the view. Equal master seeds
score zero. Outside the two programmed rows of `H_div`, all tables stay fixed. -/
theorem xiphos_interactive_qrom_seeded_unlinkability_prob_le
    (E : InteractiveSeededUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T T.Seed Sample M m W) :
    qromWin E A ≤
      (1 / 2 : ℝ) + (Fintype.card T.Seed : ℝ)⁻¹ +
      4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
      (delta₀ E.cfg E.genMat (quantumTest E A)).toReal +
      (delta₁ E.cfg E.genMat (quantumTest E A)).toReal :=
  QROM.xiphos_interactive_qrom_seeded_unlinkability_prob_le E A

example : @TrustedDefs.xiphos_interactive_qrom_seeded_unlinkability_prob_le =
    @QROM.xiphos_interactive_qrom_seeded_unlinkability_prob_le := rfl

/-! ## One million published keys per wallet

The rank and degree enter the sample counts. Both inequalities still use arbitrary
configuration and matrix expansion fields from E.
-/

variable (E : InteractiveSeededUnlinkEnv T Secret Matrix Sample (10 ^ 6) 256)
  (A : InteractiveUnlinkQAdv T T.Seed Sample (10 ^ 6) 256 W)

/-- **Xiphos-768 quantum unlinkability.** Rank three, degree 256. -/
theorem xiphos768_qrom_unlinkability_capstone (hSeed : Fintype.card T.Seed = 2 ^ 256) :
    Review.P768.ℓ * Review.P768.n * (10 ^ 6 + 1) = 768000768 ∧
    qromWin E A ≤
      (1 / 2 : ℝ) + (2 ^ 256 : ℝ)⁻¹ +
      4 * (totalQueryCount A.sched .H_div : ℝ) / (2 ^ 128 : ℝ) +
      (delta₀ E.cfg E.genMat (quantumTest E A)).toReal +
      (delta₁ E.cfg E.genMat (quantumTest E A)).toReal :=
  QROM.Capstones.xiphos768_qrom_unlinkability_capstone E A hSeed

example : @TrustedDefs.xiphos768_qrom_unlinkability_capstone =
    @QROM.Capstones.xiphos768_qrom_unlinkability_capstone := rfl

/-- **Xiphos-1024 quantum unlinkability.** Rank four, degree 256. -/
theorem xiphos1024_qrom_unlinkability_capstone (hSeed : Fintype.card T.Seed = 2 ^ 256) :
    Review.P1024.ℓ * Review.P1024.n * (10 ^ 6 + 1) = 1024001024 ∧
    qromWin E A ≤
      (1 / 2 : ℝ) + (2 ^ 256 : ℝ)⁻¹ +
      4 * (totalQueryCount A.sched .H_div : ℝ) / (2 ^ 128 : ℝ) +
      (delta₀ E.cfg E.genMat (quantumTest E A)).toReal +
      (delta₁ E.cfg E.genMat (quantumTest E A)).toReal :=
  QROM.Capstones.xiphos1024_qrom_unlinkability_capstone E A hSeed

example : @TrustedDefs.xiphos1024_qrom_unlinkability_capstone =
    @QROM.Capstones.xiphos1024_qrom_unlinkability_capstone := rfl

end Xiphos.TrustedDefs
