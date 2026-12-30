module

public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# What the games sample

Here `T` names the types of messages, keys and ciphertexts. A distribution `μ` gives mass
`μ x` to outcome `x`. Read `μ.bind f` as sampling from `μ` and continuing with experiment `f`.
The equality checks cover the two parameter records, the public view and the games.
-/

namespace Xiphos.Review

open Xiphos.Oracle Xiphos.Security
open scoped ENNReal

/-! ## Parameters and oracle access -/

/-- Kopis-768 has rank 3 and uses 4 bits per coefficient in the message component. -/
def P768 : XiphosParams :=
  { n := 256, ℓ := 3, logQ := 13, logP := 10, logT := 4, μ := 8
    divLen := 11, skSize := 32, pkSize := 992, ctSize := 1088
    hn := by omega, hℓ := by omega, hlogT_pos := by omega
    hlogT_lt_logP := by omega, hlogP_lt_logQ := by omega, hμ_pos := by omega
    hμ_even := ⟨4, rfl⟩, hdiv8_pk := ⟨960, rfl⟩, hdiv8_ct := ⟨128, rfl⟩
    hpkSize := rfl, hctSize := rfl }

example : P768 = xiphos768Params := rfl

/-- Kopis-1024 has rank 4 and uses 6 bits per coefficient in the message component. -/
def P1024 : XiphosParams :=
  { n := 256, ℓ := 4, logQ := 13, logP := 10, logT := 6, μ := 6
    divLen := 11, skSize := 32, pkSize := 1312, ctSize := 1472
    hn := by omega, hℓ := by omega, hlogT_pos := by omega
    hlogT_lt_logP := by omega, hlogP_lt_logQ := by omega, hμ_pos := by omega
    hμ_even := ⟨3, rfl⟩, hdiv8_pk := ⟨1280, rfl⟩, hdiv8_ct := ⟨192, rfl⟩
    hpkSize := rfl, hctSize := rfl }

example : P1024 = xiphos1024Params := rfl

/-- The seven random functions Hᵢ. The FO output here contains only encryption coins. -/
def hashes (T : XiphosTypes) : OracleSpec XiphosOracleId where
  domain
    | .H_div => T.Seed × T.Div
    | .H_ct => T.Ct
    | .H_ss => T.Msg × T.CtHash
    | .H_fb => T.Seed × T.CtHash
    | .H_pk => T.Pk
    | .H_FO => T.Msg × T.PkHash
    | .H_KDF => T.ClassicalSS × T.Epk × T.SharedSecret
  range
    | .H_div => T.Seed
    | .H_ct => T.CtHash
    | .H_ss => T.SharedSecret
    | .H_fb => T.Seed
    | .H_pk => T.PkHash
    | .H_FO => T.FoRand
    | .H_KDF => T.AeadKey

example : hashes = xiphosOracleSpec := rfl

/-- The public view V contains every labelled key, the classical viewing key and the
challenge triple. Its fields contain no independent nullifier or commitment. -/
def view {T : XiphosTypes} {M : ℕ} (labels : Fin M → T.Div) (keys : Fin M → T.Pk)
    (ivk : T.ClassicalIvk) (epk : T.Epk) (enc : T.AeadCt) (ct : T.Ct) : PublicView T M :=
  ⟨labels, keys, ivk, ⟨epk, enc, ct⟩⟩

example {T : XiphosTypes} {M : ℕ} (v : PublicView T M) :
    view v.diversifiers v.pubKeys v.ivkC v.challenge.epk v.challenge.aeadCt v.challenge.ctX = v :=
  rfl

/-! ## Assumptions priced as distinguishing gaps

The bounds charge a particular test D. They do not assert a numerical upper bound on its
advantage or limit its running time. These distributions specify probabilities only.
-/

/-- Δ is the absolute difference of true probabilities. Subtraction here truncates at zero. -/
noncomputable def bitGap (μ ν : PMF Bool) : ℝ≥0∞ :=
  max (μ true - ν true) (ν true - μ true)

example : bitGap = pmfDist := rfl

/-- Sample one secret for all M blocks. D sees the same public inputs in distribution
on both sides of the decision game, paired with rounded products or uniform samples. -/
noncomputable def decisionGap {Secret Input Sample : Type*} [Fintype Input] [Nonempty Input]
    [Fintype Sample] [Nonempty Sample] (C : MLWRConfig Secret Input Sample) (M : ℕ)
    (D : MLWRDistinguisher Input Sample M) : ℝ≥0∞ :=
  let real := C.secretDist.bind fun s =>
    (uniform (Fin M → Input)).map fun x => (x, fun j => C.roundProd (x j) s)
  let ideal := (uniform (Fin M → Input)).bind fun x =>
    (uniform (Fin M → Sample)).map fun u => (x, u)
  bitGap (real.bind D.run) (ideal.bind D.run)

example : @decisionGap = @mlwrAdvantage := rfl

/-- Seed-visible MLWR gives D the seeds ρ themselves. Expansion happens inside the product. -/
noncomputable def seededGap {Secret Seed Matrix Sample : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Sample] [Nonempty Sample]
    (C : MLWRConfig Secret Matrix Sample) (expand : Seed → Matrix) (M : ℕ)
    (D : MLWRDistinguisher Seed Sample M) : ℝ≥0∞ :=
  decisionGap ⟨C.secretDist, fun ρ s => C.roundProd (expand ρ) s⟩ M D

example : @seededGap = @seededMlwrAdvantage := rfl

/-- Δₛ compares the seeded secret sampler with the stipulated ideal law μ. -/
noncomputable def sampleGap {Seed Out : Type*} [Fintype Seed] [Nonempty Seed]
    (gen : Seed → Out) (μ : PMF Out) (D : Out → PMF Bool) : ℝ≥0∞ :=
  bitGap (((uniform Seed).map gen).bind D) (μ.bind D)

example : @sampleGap = @samplerDistAdvantage := rfl

/-- Δₐ compares M expanded matrices with uniform matrices. D receives matrices alone. -/
noncomputable def matrixGap {Seed Matrix : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Matrix] [Nonempty Matrix] (M : ℕ) (expand : Seed → Matrix)
    (D : (Fin M → Matrix) → PMF Bool) : ℝ≥0∞ :=
  bitGap (((uniform (Fin M → Seed)).map fun ρ j => expand (ρ j)).bind D)
    ((uniform (Fin M → Matrix)).bind D)

example : @matrixGap = @genMatDistAdvantage := rfl

/-! ## The two one-time AEAD games -/

/-- IND-CPA compares one encryption of either chosen message under a fresh key. -/
noncomputable def privacy {Key State Message Ciphertext : Type*} [Fintype Key] [Nonempty Key]
    (E : AeadScheme Key Message Ciphertext) (A : AeadIndCpaAdversary State Message Ciphertext) :
    ℝ≥0∞ :=
  let game := fun b : Bool => A.choose.bind fun ⟨m₀, m₁, st⟩ =>
    (uniform Key).bind fun k => A.guess st (E.enc k (if b then m₁ else m₀))
  bitGap (game false) (game true)

example : @privacy = @aeadIndCpaAdvantage := rfl

/-- INT-CTXT scores a fresh valid ciphertext anywhere in the bounded list returned by A. -/
noncomputable def forgery {T : XiphosTypes} (E : XiphosAlg T)
    (m : T.Plaintext) (A : AeadIntCtxtAdversary T.AeadCt) : ℝ≥0∞ :=
  ((uniform T.AeadKey).bind fun k =>
    let challenge := E.aeadEncrypt k m
    (A.forge challenge).map fun L =>
      decide (∃ c ∈ L, c ≠ challenge ∧ (E.aeadDecrypt k c).isSome)) true

example : @forgery = @aeadIntCtxtAdvantage := rfl

end Xiphos.Review
