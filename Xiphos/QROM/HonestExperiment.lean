module

public import Xiphos.QROM.InteractiveQROM
public import Xiphos.Security.UnifiedROM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Honest Interactive QROM Experiment for Diversified Xiphos

Defines the honest `M`-diversifier interactive QROM experiment mirroring
`Xiphos.Security.UnifiedConfig`, with authentic key derivation, single-point `H_KDF` challenge
programming, explicit bijective/regular oracle codecs, and live-table decryption oracles.

## What is here

* **Bijective and regular oracle codecs**: `IsRegularMap`, `HonestOracleCodec`, cardinality and
  uniform-pushforward lemmas ensuring zero unproved defaults or silent uniformity assumptions.
* **Honest configuration and joint sample**: `HonestQromConfig`, `HonestSample`,
  `honestSampleDist`, and `HonestQromConfig.ofUnifiedConfig`.
* **Authentic public view and keys**: `HonestSample.pubKeys` derives
  `pk_j = alg.derivePk s (rhoOf d_j)` so the key-authenticity equation `pubKeys_hpub` holds
  definitionally (fixing key-derivation coupling across all hops).
* **Single-point oracle programming**: `programAt`, `programHDiv`, `programHFb`, `programHFO`,
  `programHSs`, and `programHKdf`, programming `H_KDF` solely at
  `(alg.kaAgree ivkC epk*, epk*, ss*) ↦ k*` and leaving every other point on the `ss*` fiber
  independent and uniformly random.
* **Live decryption oracles and Hop 0 → 1**: `honestView`, `honestDecapOracle`,
  `honestRealDecapOracle`, `probHonestGame0`, `probHonestGameMid`, `probHonestGame1`, and
  `honest_game01_hop_prob_le`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal

-- Align `Fintype` instances for `DecapQuery T` and `U12Outcome α` with `InteractiveQROM`.
attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Regular maps, single-point programming, and averaging helpers -/

/-- A function `f : α → β` between finite types is `k`-regular when `k > 0` and every fiber
`{a | f a = b}` has cardinality exactly `k`. Regular maps push uniform distributions forward
to uniform distributions. -/
def IsRegularMap {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (k : ℕ) : Prop :=
  0 < k ∧ ∀ b : β, (Finset.univ.filter fun a : α => f a = b).card = k

/-- Every equivalence `e : α ≃ β` is `1`-regular. -/
theorem isRegularMap_one {α β : Type*} [Fintype α] [DecidableEq β] (e : α ≃ β) :
    IsRegularMap e 1 := by
  refine ⟨Nat.one_pos, fun b => ?_⟩
  have hfilt : Finset.univ.filter (fun a : α => e a = b) = {e.symm b} := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  rw [hfilt, Finset.card_singleton]

/-- A `k`-regular map satisfies `|α| = k * |β|`. -/
theorem IsRegularMap.card_eq_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} {k : ℕ} (hf : IsRegularMap f k) :
    Fintype.card α = k * Fintype.card β := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β)) (f := f)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  have hsum : ∑ b ∈ (Finset.univ : Finset β), (Finset.univ.filter fun a : α => f a = b).card =
      ∑ _b ∈ (Finset.univ : Finset β), k :=
    Finset.sum_congr rfl fun b _ => hf.2 b
  rw [hpart, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Averaging `g ∘ f` over a finite domain equals averaging `g` over the codomain whenever `f`
is `k`-regular. -/
theorem avg_comp_regular_eq {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β]
    {f : α → β} {k : ℕ} (hf : IsRegularMap f k) (g : β → ℝ) :
    (∑ a : α, g (f a)) / (Fintype.card α : ℝ) = (∑ b : β, g b) / (Fintype.card β : ℝ) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hf.1)
  have hnum : ∑ a : α, g (f a) = (k : ℝ) * ∑ b : β, g b := by
    calc ∑ a : α, g (f a)
        = ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a : α => f a = b), g (f a) :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = ∑ b : β, ∑ _a ∈ Finset.univ.filter (fun a : α => f a = b), g b :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => by
            rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ b : β, (k : ℝ) * g b :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.sum_const, hf.2 b, nsmul_eq_mul]
      _ = (k : ℝ) * ∑ b : β, g b := (Finset.mul_sum _ _ _).symm
  rw [hnum, hf.card_eq_mul, Nat.cast_mul, mul_div_mul_left _ _ hk]

/-- Averaging `g ∘ e` over `α` equals averaging `g` over `β` for any equivalence `e : α ≃ β`. -/
theorem avg_comp_equiv_eq {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β]
    (e : α ≃ β) (g : β → ℝ) :
    (∑ a : α, g (e a)) / (Fintype.card α : ℝ) = (∑ b : β, g b) / (Fintype.card β : ℝ) :=
  avg_comp_regular_eq (isRegularMap_one e) g

/-- Program a table `H : α → β` at a single coordinate `x₀` to return `v`, leaving every other
coordinate unchanged. -/
def programAt {α β : Type*} [DecidableEq α] (x₀ : α) (v : β) (H : α → β) : α → β :=
  Function.update H x₀ v

/-- Evaluating `programAt x₀ v H` at `x₀` returns `v`. -/
@[simp] theorem programAt_self {α β : Type*} [DecidableEq α] (x₀ : α) (v : β) (H : α → β) :
    programAt x₀ v H x₀ = v := by
  simp [programAt]

/-- Evaluating `programAt x₀ v H` at `x ≠ x₀` returns `H x`. -/
@[simp] theorem programAt_ne {α β : Type*} [DecidableEq α] {x₀ x : α} (h : x ≠ x₀)
    (v : β) (H : α → β) : programAt x₀ v H x = H x := by
  simp [programAt, h]

/-- Programming `x₀` twice overwrites the first programmed value. -/
@[simp] theorem programAt_idem {α β : Type*} [DecidableEq α] (x₀ : α) (v₁ v₂ : β) (H : α → β) :
    programAt x₀ v₁ (programAt x₀ v₂ H) = programAt x₀ v₁ H := by
  simp [programAt]

/-- Bijection splitting `α → β` into `{H : α → β // H x₀ = v}` and `β` (the overwritten entry). -/
def tableSplitAt {α β : Type*} [DecidableEq α] (x₀ : α) (v : β) :
    (α → β) ≃ {H : α → β // H x₀ = v} × β where
  toFun H := (⟨programAt x₀ v H, programAt_self x₀ v H⟩, H x₀)
  invFun p := programAt x₀ p.2 p.1.1
  left_inv H := funext fun x => by
    by_cases h : x = x₀
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨⟨H, hH⟩, u⟩ => Prod.ext (Subtype.ext <| funext fun x => by
    by_cases h : x = x₀
    · subst h; simp [hH]
    · simp [h]) (by simp)

/-- Uniformly averaging `f (programAt x₀ v H)` over all tables `H : α → β` equals uniformly
averaging `f H` over tables conditioned on `H x₀ = v`. -/
theorem avg_programAt_eq_avg_conditioned {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [DecidableEq β] (x₀ : α) (v : β) (f : (α → β) → ℝ) :
    (∑ H : α → β, f (programAt x₀ v H)) / (Fintype.card (α → β) : ℝ) =
      (∑ H : {H : α → β // H x₀ = v}, f H.1) /
        (Fintype.card {H : α → β // H x₀ = v} : ℝ) := by
  have hβpos : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (Fintype.card (α → β) : ℝ) =
      (Fintype.card {H : α → β // H x₀ = v} : ℝ) * (Fintype.card β : ℝ) := by
    rw [Fintype.card_congr (tableSplitAt x₀ v), Fintype.card_prod, Nat.cast_mul]
  have hsum : ∑ H : α → β, f (programAt x₀ v H) =
      (Fintype.card β : ℝ) * ∑ H : {H : α → β // H x₀ = v}, f H.1 := by
    rw [show (∑ H : α → β, f (programAt x₀ v H)) =
        ∑ p : {H : α → β // H x₀ = v} × β, f p.1.1 from
        Fintype.sum_equiv (tableSplitAt x₀ v) _ (fun p => f p.1.1) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, hcard, mul_comm (Fintype.card {H : α → β // H x₀ = v} : ℝ) _,
    mul_div_mul_left _ _ hβpos]

/-- Jointly averaging `f (programAt x₀ v H)` uniformly over both `v : β` and `H : α → β` recovers
the unprogrammed uniform average over `H : α → β`. -/
theorem avg_programAt_joint_eq_avg {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [DecidableEq β] (x₀ : α) (f : (α → β) → ℝ) :
    ((∑ v : β, (∑ H : α → β, f (programAt x₀ v H)) / (Fintype.card (α → β) : ℝ)) /
      (Fintype.card β : ℝ)) =
      (∑ H : α → β, f H) / (Fintype.card (α → β) : ℝ) := by
  have hβpos : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.sum_div, div_div, mul_comm]
  have heq : ∑ v : β, ∑ H : α → β, f (programAt x₀ v H) =
      (Fintype.card β : ℝ) * ∑ H : α → β, f H := by
    rw [Finset.sum_comm]
    calc ∑ H : α → β, ∑ v : β, f (programAt x₀ v H)
        = ∑ p : {H : α → β // H x₀ = Classical.arbitrary β} × β,
            ∑ v : β, f (programAt x₀ v p.1.1) := by
          refine Fintype.sum_equiv (tableSplitAt x₀ (Classical.arbitrary β)) _ _ fun H =>
            Finset.sum_congr rfl fun v _ => by
              change f (programAt x₀ v H) = f (programAt x₀ v (programAt x₀ _ H))
              rw [programAt_idem]
      _ = ∑ H' : {H : α → β // H x₀ = Classical.arbitrary β},
            ∑ _u : β, ∑ v : β, f (programAt x₀ v H'.1) := Fintype.sum_prod_type _
      _ = (Fintype.card β : ℝ) *
            ∑ H' : {H : α → β // H x₀ = Classical.arbitrary β},
              ∑ v : β, f (programAt x₀ v H'.1) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      _ = (Fintype.card β : ℝ) * ∑ H : α → β, f H := by
          congr 1
          rw [show (∑ H' : {H : α → β // H x₀ = Classical.arbitrary β},
                ∑ v : β, f (programAt x₀ v H'.1)) =
              ∑ p : {H : α → β // H x₀ = Classical.arbitrary β} × β,
                f ((tableSplitAt x₀ (Classical.arbitrary β)).symm p) from
              (Fintype.sum_prod_type (fun p : {H : α → β // H x₀ = Classical.arbitrary β} × β =>
                f ((tableSplitAt x₀ (Classical.arbitrary β)).symm p))).symm]
          exact Fintype.sum_equiv (tableSplitAt x₀ (Classical.arbitrary β)).symm _ f
            (fun _ => rfl)
  rw [heq, ← div_div, mul_div_cancel_left₀ _ hβpos]

/-! ## Bijective oracle codec (`HonestOracleCodec`) -/

/-- Explicit bijective decoding equivalences between `BitVec m` and every range type of
`xiphosOracleSpec T`. Bijectivity guarantees exact `1`-regularity and exact uniform pushforward
with zero unproved defaults or silent uniformity assumptions. -/
structure HonestOracleCodec (T : XiphosTypes) (m : ℕ) where
  /-- Bijection `BitVec m ≃ T.Seed` for `H_div` and `H_fb`. -/
  toSeedEquiv : BitVec m ≃ T.Seed
  /-- Bijection `BitVec m ≃ T.CtHash` for `H_ct`. -/
  toCtHashEquiv : BitVec m ≃ T.CtHash
  /-- Bijection `BitVec m ≃ T.SharedSecret` for `H_ss`. -/
  toSharedSecretEquiv : BitVec m ≃ T.SharedSecret
  /-- Bijection `BitVec m ≃ T.PkHash` for `H_pk`. -/
  toPkHashEquiv : BitVec m ≃ T.PkHash
  /-- Bijection `BitVec m ≃ T.FoRand` for `H_FO`. -/
  toFoRandEquiv : BitVec m ≃ T.FoRand
  /-- Bijection `BitVec m ≃ T.AeadKey` for `H_KDF`. -/
  toAeadKeyEquiv : BitVec m ≃ T.AeadKey

namespace HonestOracleCodec

variable {T : XiphosTypes} {m : ℕ} (c : HonestOracleCodec T m)

/-- Forget the inverses to obtain a `XiphosOracleCodec T m` for `MultiOracle` / `LiveCompressed`. -/
def toCodec : XiphosOracleCodec T m where
  toSeed := c.toSeedEquiv
  toCtHash := c.toCtHashEquiv
  toSharedSecret := c.toSharedSecretEquiv
  toPkHash := c.toPkHashEquiv
  toFoRand := c.toFoRandEquiv
  toAeadKey := c.toAeadKeyEquiv

/-- Decode a 7-oracle bit-vector table family into `(xiphosOracleSpec T).Tables`. -/
def toTables (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)) :
    (xiphosOracleSpec T).Tables :=
  c.toCodec.toTables H

include c in
/-- Exact cardinality of `T.Seed`. -/
theorem card_seed_eq : @Fintype.card T.Seed T.fintypeSeed = 2 ^ m := by
  let _ : Fintype T.Seed := T.fintypeSeed
  rw [← Fintype.card_congr c.toSeedEquiv, card_bitVec]

include c in
/-- Exact cardinality of `T.CtHash`. -/
theorem card_ctHash_eq : @Fintype.card T.CtHash T.fintypeCtHash = 2 ^ m := by
  let _ : Fintype T.CtHash := T.fintypeCtHash
  rw [← Fintype.card_congr c.toCtHashEquiv, card_bitVec]

include c in
/-- Exact cardinality of `T.SharedSecret`. -/
theorem card_sharedSecret_eq : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ m := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  rw [← Fintype.card_congr c.toSharedSecretEquiv, card_bitVec]

include c in
/-- Exact cardinality of `T.PkHash`. -/
theorem card_pkHash_eq : @Fintype.card T.PkHash T.fintypePkHash = 2 ^ m := by
  let _ : Fintype T.PkHash := T.fintypePkHash
  rw [← Fintype.card_congr c.toPkHashEquiv, card_bitVec]

include c in
/-- Exact cardinality of `T.FoRand`. -/
theorem card_foRand_eq : @Fintype.card T.FoRand T.fintypeFoRand = 2 ^ m := by
  let _ : Fintype T.FoRand := T.fintypeFoRand
  rw [← Fintype.card_congr c.toFoRandEquiv, card_bitVec]

include c in
/-- Exact cardinality of `T.AeadKey`. -/
theorem card_aeadKey_eq : @Fintype.card T.AeadKey T.fintypeAeadKey = 2 ^ m := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  rw [← Fintype.card_congr c.toAeadKeyEquiv, card_bitVec]

/-- `c.toFoRandEquiv` is `1`-regular. -/
theorem toFoRand_isRegular : IsRegularMap c.toFoRandEquiv 1 := by
  let _ : DecidableEq T.FoRand := T.decEqFoRand
  exact isRegularMap_one c.toFoRandEquiv

/-- `c.toPkHashEquiv` is `1`-regular. -/
theorem toPkHash_isRegular : IsRegularMap c.toPkHashEquiv 1 := by
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  exact isRegularMap_one c.toPkHashEquiv

/-- `c.toCtHashEquiv` is `1`-regular. -/
theorem toCtHash_isRegular : IsRegularMap c.toCtHashEquiv 1 := by
  let _ : DecidableEq T.CtHash := T.decEqCtHash
  exact isRegularMap_one c.toCtHashEquiv

/-- Encryption-fiber cardinality is preserved identically across `c.toFoRandEquiv`. -/
theorem foRand_spread_card_eq (alg : XiphosAlg T) (pk : T.Pk) (msg : T.Msg) (ct : T.Ct) :
    (Finset.univ.filter fun rBits : BitVec m =>
        alg.pkeEncrypt (c.toFoRandEquiv rBits) pk msg = ct).card =
      ((@Finset.univ T.FoRand T.fintypeFoRand).filter
        (fun r => alg.pkeEncrypt r pk msg = ct)).card := by
  let _ : Fintype T.FoRand := T.fintypeFoRand
  let _ : DecidableEq T.Ct := T.decEqCt
  refine Finset.card_bij (fun rBits _ => c.toFoRandEquiv rBits) ?_ ?_ ?_
  · intro rBits hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
  · intro _ _ _ _ h; exact c.toFoRandEquiv.injective h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨c.toFoRandEquiv.symm r, by simp [hr], c.toFoRandEquiv.apply_symm_apply r⟩

/-- Encoding a bit-vector table through `c.toPkHashEquiv` preserves injectivity on any subset. -/
theorem pkHash_injective_of_table_injective {ι : Type*} (hPk : T.Pk → BitVec m)
    (pks : ι → T.Pk) (h : Function.Injective fun j => hPk (pks j)) :
    Function.Injective fun j => c.toPkHashEquiv (hPk (pks j)) :=
  c.toPkHashEquiv.injective.comp h

/-- Encoding a bit-vector table through `c.toCtHashEquiv` preserves injectivity on any subset. -/
theorem ctHash_injective_of_table_injective {ι : Type*} (hCt : T.Ct → BitVec m)
    (cts : ι → T.Ct) (h : Function.Injective fun j => hCt (cts j)) :
    Function.Injective fun j => c.toCtHashEquiv (hCt (cts j)) :=
  c.toCtHashEquiv.injective.comp h

end HonestOracleCodec

/-! ## Honest QROM configuration, joint sample, and authentic key derivation -/

/-- Honest configuration for the `M`-diversifier interactive QROM IND-CCA2 + Berik U-12 game,
mirroring `Xiphos.Security.UnifiedConfig`. -/
structure HonestQromConfig (T : XiphosTypes) (M m : ℕ) where
  /-- Deterministic Xiphos cryptographic primitives. -/
  alg : XiphosAlg T
  /-- Explicit bijective codec from `BitVec m` to each oracle range type. -/
  codec : HonestOracleCodec T m
  /-- Secret-vector sampling distribution for `s`. -/
  secretDist : PMF T.SecretVec
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- The `M` target diversifiers are pairwise distinct. -/
  diversifiers_injective : Function.Injective diversifiers
  /-- Challenge diversifier index `j*`. -/
  challengeIdx : Fin M
  /-- Classical incoming viewing key `ivk_c` (exposed publicly to model ECDLP compromise). -/
  ivkC : T.ClassicalIvk
  /-- Challenge classical ephemeral public key `epk*`. -/
  epkStar : T.Epk
  /-- Challenge plaintext for bit `false`. -/
  pt0 : T.Plaintext
  /-- Challenge plaintext for bit `true`. -/
  pt1 : T.Plaintext

/-- Challenge plaintext selected by bit `b`. -/
def HonestQromConfig.challengePt {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (b : Bool) : T.Plaintext :=
  if b then cfg.pt1 else cfg.pt0

/-- Distinct indices yield distinct diversifiers. -/
theorem HonestQromConfig.diversifiers_ne {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) {i j : Fin M} (h : i ≠ j) :
    cfg.diversifiers i ≠ cfg.diversifiers j :=
  fun heq => h (cfg.diversifiers_injective heq)

/-- Build an `HonestQromConfig` directly from a `Xiphos.Security.UnifiedConfig`, an explicit
bijective `HonestOracleCodec`, and the challenge classical parameters. -/
def HonestQromConfig.ofUnifiedConfig {T : XiphosTypes} {Sample CtU CtMask CtTag : Type} {M m : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M) (codec : HonestOracleCodec T m)
    (epkStar : T.Epk) (pt0 pt1 : T.Plaintext) : HonestQromConfig T M m where
  alg := ucfg.cfg.alg
  codec := codec
  secretDist := ucfg.cfg.pke.keyCfg.secretDist
  diversifiers := ucfg.cfg.diversifiers
  diversifiers_injective := ucfg.diversifiers_injective
  challengeIdx := ucfg.cfg.challengeIdx
  ivkC := ucfg.cfg.ivkC
  epkStar := epkStar
  pt0 := pt0
  pt1 := pt1

/-- Jointly sampled secrets, challenge randomness, and auxiliary oracle tables for the honest
interactive QROM experiment. The three compressed/decompressed tables `(hCt, hPk, hFO)` are kept
outside `HonestSample` so partial decompression and averaging over `(hCt, hPk, hFO)` compose
cleanly. -/
structure HonestSample (T : XiphosTypes) (m : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Diversified matrix-seed table `rhoOf : T.Div → T.Seed` (coupled to `H_div` in Game 0,
  independent uniform in Game 1). -/
  rhoOf : T.Div → T.Seed
  /-- Challenge encapsulation randomness / PKE message `m*`. -/
  mStar : T.Msg
  /-- Challenge FO randomness bit-vector `r*`. -/
  rStarBits : BitVec m
  /-- Challenge provisional shared-secret bit-vector `ss*`. -/
  ssStarBits : BitVec m
  /-- Challenge AEAD key bit-vector `k*`. -/
  kStarBits : BitVec m
  /-- Base auxiliary oracle table `H_div`. -/
  hDiv : T.Seed × T.Div → BitVec m
  /-- Base auxiliary oracle table `H_ss`. -/
  hSs : T.Msg × T.CtHash → BitVec m
  /-- Base auxiliary oracle table `H_fb`. -/
  hFb : T.Seed × T.CtHash → BitVec m
  /-- Base auxiliary oracle table `H_KDF`. -/
  hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m

namespace HonestSample

variable {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m) (smp : HonestSample T m)

/-- Decoded challenge FO randomness `r*`. -/
def rStar : T.FoRand := cfg.codec.toFoRandEquiv smp.rStarBits

/-- Decoded challenge provisional shared secret `ss*`. -/
def ssStar : T.SharedSecret := cfg.codec.toSharedSecretEquiv smp.ssStarBits

/-- Decoded challenge AEAD key `k*`. -/
def kStar : T.AeadKey := cfg.codec.toAeadKeyEquiv smp.kStarBits

/-- Authentic diversified public keys `(d_j, alg.derivePk s (rhoOf d_j))`. -/
def pubKeys : Fin M → T.Div × T.Pk :=
  fun j => (cfg.diversifiers j, cfg.alg.derivePk smp.secretVec (smp.rhoOf (cfg.diversifiers j)))

/-- Definitional key authenticity: every published public key satisfies
`pk_j = alg.derivePk s (rhoOf d_j)`. -/
theorem pubKeys_hpub :
    ∀ j : Fin M, (smp.pubKeys cfg j).2 =
      cfg.alg.derivePk smp.secretVec (smp.rhoOf (smp.pubKeys cfg j).1) :=
  fun _ => rfl

/-- Challenge diversified public key `pk_{j*}`. -/
def challengePk : T.Pk := (smp.pubKeys cfg cfg.challengeIdx).2

/-- Authentic challenge KEM ciphertext `ct* = alg.pkeEncrypt r* pk_{j*} m*`. -/
def challengeCt : T.Ct :=
  cfg.alg.pkeEncrypt (smp.rStar cfg) (smp.challengePk cfg) smp.mStar

/-- Challenge AEAD ciphertext `C*_enc = alg.aeadEncrypt k* pt_b`. -/
def challengeAeadCt (b : Bool) : T.AeadCt :=
  cfg.alg.aeadEncrypt (smp.kStar cfg) (cfg.challengePt b)

/-- Full challenge tuple `(epk*, C*_enc, ct*)`. -/
def challengeQuery (b : Bool) : DecapQuery T :=
  ⟨cfg.epkStar, smp.challengeAeadCt cfg b, smp.challengeCt cfg⟩

/-- Challenge public-key hash `h_{j*} = toPkHash (H_pk pk_{j*})`. -/
def challengePkh (hPk : T.Pk → BitVec m) : T.PkHash :=
  cfg.codec.toPkHashEquiv (hPk (smp.challengePk cfg))

/-- Challenge ciphertext hash `cth* = toCtHash (H_ct ct*)`. -/
def challengeCth (hCt : T.Ct → BitVec m) : T.CtHash :=
  cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg))

/-- Challenge `H_FO` domain point `x* = (m*, h_{j*})`. -/
def challengeFoKey (hPk : T.Pk → BitVec m) : T.Msg × T.PkHash :=
  (smp.mStar, smp.challengePkh cfg hPk)

/-- Challenge `H_ss` domain point `(m*, cth*)`. -/
def challengeSsKey (hCt : T.Ct → BitVec m) : T.Msg × T.CtHash :=
  (smp.mStar, smp.challengeCth cfg hCt)

/-- Challenge `H_KDF` domain point `(alg.kaAgree ivkC epk*, epk*, ss*)`. -/
def challengeKdfKey : T.ClassicalSS × T.Epk × T.SharedSecret :=
  (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, smp.ssStar cfg)

/-- Program `H_div` on secret prefix `ms` to return `rhoOf d` (encoded in `BitVec m`). -/
def programHDiv (ms : T.Seed) : T.Seed × T.Div → BitVec m := fun p =>
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = ms then cfg.codec.toSeedEquiv.symm (smp.rhoOf p.2) else smp.hDiv p

/-- Program `H_fb` on secret prefix `z` to return `fbBits`. -/
def programHFb (z : T.Seed) (fbBits : T.CtHash → BitVec m) : T.Seed × T.CtHash → BitVec m := fun p =>
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = z then fbBits p.2 else smp.hFb p

/-- Program `H_FO` at the single challenge point `(m*, h_{j*}) ↦ r*`. -/
def programHFO (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    T.Msg × T.PkHash → BitVec m :=
  programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO

/-- Program `H_ss` at the single challenge point `(m*, cth*) ↦ ss*`. -/
def programHSs (hCt : T.Ct → BitVec m) : T.Msg × T.CtHash → BitVec m :=
  programAt (smp.challengeSsKey cfg hCt) smp.ssStarBits smp.hSs

/-- **Single-point `H_KDF` challenge programming:** programs `H_KDF` exclusively at
`(alg.kaAgree ivkC epk*, epk*, ss*) ↦ k*`, leaving every other entry — including all other
`(ec, ep)` pairs on the same `ss*` fiber — unchanged at `smp.hKdf`. -/
def programHKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m :=
  programAt (smp.challengeKdfKey cfg) smp.kStarBits smp.hKdf

/-- On `ms`, `programHDiv` decodes identically to `smp.rhoOf`. -/
@[simp] theorem programHDiv_decode_self (ms : T.Seed) (d : T.Div) :
    cfg.codec.toSeedEquiv (smp.programHDiv cfg ms (ms, d)) = smp.rhoOf d := by
  let _ : DecidableEq T.Seed := T.decEqSeed
  simp [programHDiv]

/-- Outside prefix `ms`, `programHDiv` agrees with `smp.hDiv`. -/
theorem programHDiv_ne_prefix {ms : T.Seed} {p : T.Seed × T.Div} (hp : p.1 ≠ ms) :
    smp.programHDiv cfg ms p = smp.hDiv p := by
  let _ : DecidableEq T.Seed := T.decEqSeed
  simp [programHDiv, hp]

/-- Outside prefix `z`, `programHFb` agrees with `smp.hFb`. -/
theorem programHFb_ne_prefix {z : T.Seed} (fbBits : T.CtHash → BitVec m)
    {p : T.Seed × T.CtHash} (hp : p.1 ≠ z) :
    smp.programHFb z fbBits p = smp.hFb p := by
  let _ : DecidableEq T.Seed := T.decEqSeed
  simp [programHFb, hp]

/-- At `x* = (m*, h_{j*})`, `programHFO` returns `r*`. -/
@[simp] theorem programHFO_self (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    smp.programHFO cfg hPk hFO (smp.challengeFoKey cfg hPk) = smp.rStarBits :=
  programAt_self _ _ _

/-- Away from `x*`, `programHFO` returns `hFO x`. -/
theorem programHFO_ne (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m)
    {x : T.Msg × T.PkHash} (hx : x ≠ smp.challengeFoKey cfg hPk) :
    smp.programHFO cfg hPk hFO x = hFO x :=
  programAt_ne hx _ _

/-- At `(m*, cth*)`, `programHSs` returns `ss*`. -/
@[simp] theorem programHSs_self (hCt : T.Ct → BitVec m) :
    smp.programHSs cfg hCt (smp.challengeSsKey cfg hCt) = smp.ssStarBits :=
  programAt_self _ _ _

/-- Away from `(m*, cth*)`, `programHSs` returns `smp.hSs x`. -/
theorem programHSs_ne (hCt : T.Ct → BitVec m) {x : T.Msg × T.CtHash}
    (hx : x ≠ smp.challengeSsKey cfg hCt) :
    smp.programHSs cfg hCt x = smp.hSs x :=
  programAt_ne hx _ _

/-- At `(kaAgree ivkC epk*, epk*, ss*)`, `programHKdf` returns `k*`. -/
@[simp] theorem programHKdf_self :
    smp.programHKdf cfg (smp.challengeKdfKey cfg) = smp.kStarBits :=
  programAt_self _ _ _

/-- Away from the single point `(kaAgree ivkC epk*, epk*, ss*)` — including other `(ec, ep)` on
the same `ss*` fiber — `programHKdf` returns `smp.hKdf` unchanged. -/
theorem programHKdf_ne {t : T.ClassicalSS × T.Epk × T.SharedSecret}
    (ht : t ≠ smp.challengeKdfKey cfg) :
    smp.programHKdf cfg t = smp.hKdf t :=
  programAt_ne ht _ _

/-- Full 7-oracle table family for **Honest Game 1** (`rhoOf` decoupled from `H_div`, `fbBits`
decoupled from `H_fb`, and `(r*, ss*, k*)` programmed at their single challenge points). -/
def honestGame1Tables (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv
  | .H_ct  => hCt
  | .H_ss  => smp.programHSs cfg hCt
  | .H_fb  => smp.hFb
  | .H_pk  => hPk
  | .H_FO  => smp.programHFO cfg hPk hFO
  | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for **Honest Game Mid** (`H_div` decoupled, `H_fb(z, ·)` coupled). -/
def honestGameMidTables (z : T.Seed) (fbBits : T.CtHash → BitVec m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv
  | .H_ct  => hCt
  | .H_ss  => smp.programHSs cfg hCt
  | .H_fb  => smp.programHFb z fbBits
  | .H_pk  => hPk
  | .H_FO  => smp.programHFO cfg hPk hFO
  | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for **Honest Game 0** (`H_div(mat_seed, ·)` and `H_fb(z, ·)` both
coupled to `rhoOf` and `fbBits`). -/
def honestGame0Tables (ms z : T.Seed) (fbBits : T.CtHash → BitVec m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.programHDiv cfg ms
  | .H_ct  => hCt
  | .H_ss  => smp.programHSs cfg hCt
  | .H_fb  => smp.programHFb z fbBits
  | .H_pk  => hPk
  | .H_FO  => smp.programHFO cfg hPk hFO
  | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for **Honest Game 2.5** (`(r*, ss*)` decoupled; `k*` still
programmed at the single challenge `H_KDF` point). -/
def honestGame25Tables (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv
  | .H_ct  => hCt
  | .H_ss  => smp.hSs
  | .H_fb  => smp.hFb
  | .H_pk  => hPk
  | .H_FO  => hFO
  | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for **Honest Game 3** (all challenge points decoupled). -/
def honestGame3Tables (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv
  | .H_ct  => hCt
  | .H_ss  => smp.hSs
  | .H_fb  => smp.hFb
  | .H_pk  => hPk
  | .H_FO  => hFO
  | .H_KDF => smp.hKdf

end HonestSample

/-! ## Exact joint sample distribution -/

/-- Joint sampling distribution over `HonestSample T m`: samples `s ← cfg.secretDist`, uniform
`rhoOf`, uniform `(m*, r*, ss*, k*)`, and uniform auxiliary oracle tables `(H_div, H_ss, H_fb,
H_KDF)`. -/
noncomputable def honestSampleDist {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) : PMF (HonestSample T m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  cfg.secretDist.bind fun s =>
    (uniform (T.Div → T.Seed)).bind fun rhoOf =>
      (uniform T.Msg).bind fun mStar =>
        (uniform (BitVec m)).bind fun rBits =>
          (uniform (BitVec m)).bind fun ssBits =>
            (uniform (BitVec m)).bind fun kBits =>
              (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
                (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                  (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                    (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
                      ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩

/-- Every sample `smp` in the support of `honestSampleDist cfg` has `s ∈ cfg.secretDist.support`
and satisfies `pubKeys_hpub`. -/
theorem honestSampleDist_mem_support {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) {smp : HonestSample T m}
    (hsmp : smp ∈ (honestSampleDist cfg).support) :
    smp.secretVec ∈ cfg.secretDist.support ∧
      ∀ j : Fin M, (smp.pubKeys cfg j).2 =
        cfg.alg.derivePk smp.secretVec (smp.rhoOf (smp.pubKeys cfg j).1) := by
  unfold honestSampleDist at hsmp
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hsmp
  rcases hsmp with ⟨s, hs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩
  cases heq
  exact ⟨hs, fun _ => rfl⟩

/-! ## Public view builder and live decryption oracles -/

/-- Exact public view exposed to the adversary: contains **only** `(diversifiers, pubKeys, ivkC,
challengeQuery)`. Secret vector `s`, unqueried `rhoOf` entries, `m*`, `r*`, `ss*`, `k*`,
`mat_seed`, and `z` never appear in the view. -/
def honestView {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (b : Bool) : PublicView T M where
  diversifiers := cfg.diversifiers
  pubKeys := fun j => (smp.pubKeys cfg j).2
  ivkC := cfg.ivkC
  challenge := smp.challengeQuery cfg b

/-- `honestView` depends on `(secretVec, rhoOf, m*, r*, k*)` solely through the public keys and
the challenge tuple. -/
theorem honestView_eq_of_public_eq {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    {smp₁ smp₂ : HonestSample T m} (b : Bool)
    (hpk : ∀ j : Fin M, (smp₁.pubKeys cfg j).2 = (smp₂.pubKeys cfg j).2)
    (hct : smp₁.challengeCt cfg = smp₂.challengeCt cfg)
    (haead : smp₁.challengeAeadCt cfg b = smp₂.challengeAeadCt cfg b) :
    honestView cfg smp₁ b = honestView cfg smp₂ b := by
  unfold honestView HonestSample.challengeQuery
  congr 1
  · exact funext hpk
  · exact congrArg₂ (DecapQuery.mk cfg.epkStar) haead hct

/-- Exact live guarded `O_Dec^{U12}` decryption oracle for **Honest Game 1**, parameterized by
live `(hCt, hPk, hFO)` tables (never frozen base tables). -/
def honestDecapOracle {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (b : Bool)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    DecapQuery T → U12Outcome T.Note :=
  decapU12Oracle cfg.alg smp.secretVec smp.rhoOf cfg.ivkC (smp.challengeQuery cfg b)
    (cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk hFO))

/-- Exact live guarded `O_Dec^{U12}` decryption oracle for **Honest Game 0**, deriving
diversified matrix seeds from `H_div(mat_seed, ·)` inside `honestGame0Tables`. -/
def honestRealDecapOracle {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (b : Bool) (ms z : T.Seed) (fbBits : T.CtHash → BitVec m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    DecapQuery T → U12Outcome T.Note :=
  let tbl := cfg.codec.toTables (smp.honestGame0Tables cfg ms z fbBits hCt hPk hFO)
  decapU12Oracle cfg.alg smp.secretVec (fun d => tbl .H_div (ms, d)) cfg.ivkC
    (smp.challengeQuery cfg b) tbl

/-- `honestDecapOracle` always rejects the challenge query itself with `botStage1`. -/
@[simp] theorem honestDecapOracle_challenge {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m) (b : Bool)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    honestDecapOracle cfg smp b hCt hPk hFO (smp.challengeQuery cfg b) = .botStage1 := by
  simp [honestDecapOracle, decapU12Oracle]

/-- Game 0's `honestRealDecapOracle` agrees identically with Game 1's `honestDecapOracle`
because `O_Dec^{U12}` queries only `H_ct`, `H_ss`, `H_KDF`, `H_pk`, `H_FO`, and `H_div(ms, ·)`. -/
theorem honestRealDecapOracle_eq_honestDecapOracle {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m) (b : Bool)
    (ms z : T.Seed) (fbBits : T.CtHash → BitVec m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    honestRealDecapOracle cfg smp b ms z fbBits hCt hPk hFO =
      honestDecapOracle cfg smp b hCt hPk hFO := by
  funext q
  simp only [honestRealDecapOracle, honestDecapOracle, decapU12Oracle, decapU12With]
  have hrho : ∀ d, cfg.codec.toTables (smp.honestGame0Tables cfg ms z fbBits hCt hPk hFO)
      .H_div (ms, d) = smp.rhoOf d := fun d => smp.programHDiv_decode_self cfg ms d
  simp only [hrho]
  rfl

/-! ## Live Game 0 / Game Mid / Game 1 probabilities and Hop 0 → 1 decoupling -/

/-- Average a real function uniformly over all `(hCt, hPk, hFO)` triples. -/
noncomputable def avgCtPkFo {T : XiphosTypes} {m : ℕ}
    [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) : ℝ :=
  letI : Fintype T.Msg := T.fintypeMsg
  letI : Fintype T.PkHash := T.fintypePkHash
  (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m, ∑ hFO : T.Msg × T.PkHash → BitVec m,
    f hCt hPk hFO) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) *
     (Fintype.card (T.Pk → BitVec m) : ℝ) *
     (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ))

/-- Averaging `avgCtPkFo` preserves an upper bound on `|f|`. -/
theorem abs_avgCtPkFo_le {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) (B : ℝ)
    (hf : ∀ hCt hPk hFO, |f hCt hPk hFO| ≤ B) :
    |avgCtPkFo f| ≤ B := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
      (Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ hCt, ∑ hPk, ∑ hFO, f hCt hPk hFO|
      ≤ ∑ hCt, ∑ hPk, ∑ hFO, |f hCt hPk hFO| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ =>
            Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m,
          ∑ _hFO : T.Msg × T.PkHash → BitVec m, B :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          hf _ _ _
    _ = B * ((Fintype.card (T.Ct → BitVec m) : ℝ) *
          (Fintype.card (T.Pk → BitVec m) : ℝ) *
          (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Subtraction distributes through `avgCtPkFo`. -/
theorem avgCtPkFo_sub {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f g : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) :
    avgCtPkFo f - avgCtPkFo g = avgCtPkFo fun hCt hPk hFO => f hCt hPk hFO - g hCt hPk hFO := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  rw [← sub_div]; congr 1
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]

/-- `avgCtPkFo` of a `[0, 1]`-valued function lies in `[0, 1]`. -/
private theorem avgCtPkFo_mem_Icc {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ)
    (hf : ∀ hCt hPk hFO, 0 ≤ f hCt hPk hFO ∧ f hCt hPk hFO ≤ 1) :
    0 ≤ avgCtPkFo f ∧ avgCtPkFo f ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (hf _ _ _).1) (by positivity), ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
      (Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by positivity
  rw [div_le_one hpos]
  calc _ ≤ ∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m,
        ∑ _hFO : T.Msg × T.PkHash → BitVec m, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        (hf _ _ _).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Average of a `[0, 1]`-valued function over a nonempty finite type lies in `[0, 1]`. -/
private theorem avg_mem_Icc {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (∑ a : α, f a) / (Fintype.card α : ℝ) ∧ (∑ a : α, f a) / (Fintype.card α : ℝ) ≤ 1 :=
  ⟨div_nonneg (Finset.sum_nonneg fun a _ => (hf a).1) (Nat.cast_nonneg _),
   avg_le_of_forall_le f 1 fun a => (hf a).2⟩

/-- Pointwise bound for `∑' x, (μ x).toReal * F x` without requiring `Fintype`. -/
private theorem abs_pmf_tsum_sub_le {α : Type*} (μ : PMF α) (F G : α → ℝ) (B : ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1)
    (hdiff : ∀ a, |F a - G a| ≤ B) :
    |(∑' a, (μ a).toReal * F a) - (∑' a, (μ a).toReal * G a)| ≤ B := by
  have hsum_fn : ∀ (H : α → ℝ), (∀ a, 0 ≤ H a ∧ H a ≤ 1) →
      Summable fun a => (μ a).toReal * H a := fun H hH =>
    (ENNReal.summable_toReal (by
      have hle : ∑' a, μ a * ENNReal.ofReal (H a) ≤ ∑' a, μ a :=
        ENNReal.tsum_le_tsum fun a => by
          calc μ a * ENNReal.ofReal (H a) ≤ μ a * 1 :=
                mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH a).2) _
            _ = μ a := mul_one _
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq μ.tsum_coe))).congr
      fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH a).1]
  have hsumF := hsum_fn F hF
  have hsumG := hsum_fn G hG
  have hsumP : Summable fun a => (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hP1 : ∑' a, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a)),
      μ.tsum_coe, ENNReal.toReal_one]
  have hle1 : (∑' a, (μ a).toReal * F a) - (∑' a, (μ a).toReal * G a) ≤ B := by
    rw [← hsumF.tsum_sub hsumG]
    calc ∑' a, ((μ a).toReal * F a - (μ a).toReal * G a)
        ≤ ∑' a, (μ a).toReal * B :=
          (hsumF.sub hsumG).tsum_le_tsum (fun a => by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hdiff a))
              ENNReal.toReal_nonneg) (hsumP.mul_right B)
      _ = B := by rw [tsum_mul_right, hP1, one_mul]
  have hle2 : (∑' a, (μ a).toReal * G a) - (∑' a, (μ a).toReal * F a) ≤ B := by
    rw [← hsumG.tsum_sub hsumF]
    calc ∑' a, ((μ a).toReal * G a - (μ a).toReal * F a)
        ≤ ∑' a, (μ a).toReal * B :=
          (hsumG.sub hsumF).tsum_le_tsum (fun a => by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff a))
              ENNReal.toReal_nonneg) (hsumP.mul_right B)
      _ = B := by rw [tsum_mul_right, hP1, one_mul]
  exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩

section Hop01

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)

/-- Conditional expectation over `honestSampleDist cfg` for a fixed sample function `F`. -/
noncomputable def honestSampleAvg (F : HonestSample T m → ℝ) : ℝ :=
  ∑' smp : HonestSample T m, ((honestSampleDist cfg smp).toReal) * F smp

/-- **Honest Game 0 acceptance probability:** `H_div(mat_seed, ·)` coupled to `rhoOf`,
`H_fb(z, ·)` coupled to uniform `fbBits`, single-point `(r*, ss*, k*)` programming, and live
`O_Dec^{U12}`. -/
noncomputable def probHonestGame0 : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.CtHash := T.fintypeCtHash
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    (∑ fbBits : T.CtHash → BitVec m,
      (∑ z : T.Seed,
        (∑ ms : T.Seed,
          avgCtPkFo fun hCt hPk hFO =>
            interactiveProb (A.toInteractiveQAlg pv)
              (smp.honestGame0Tables cfg ms z fbBits hCt hPk hFO)
              (fun _ => honestRealDecapOracle cfg smp b ms z fbBits hCt hPk hFO)) /
        (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)) /
    (Fintype.card (T.CtHash → BitVec m) : ℝ)

/-- **Honest Game Mid acceptance probability:** `H_div(mat_seed, ·)` decoupled from `rhoOf`;
`H_fb(z, ·)` still coupled to uniform `fbBits`. -/
noncomputable def probHonestGameMid : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.CtHash := T.fintypeCtHash
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    (∑ fbBits : T.CtHash → BitVec m,
      (∑ z : T.Seed,
        avgCtPkFo fun hCt hPk hFO =>
          interactiveProb (A.toInteractiveQAlg pv)
            (smp.honestGameMidTables cfg z fbBits hCt hPk hFO)
            (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)) /
      (Fintype.card T.Seed : ℝ)) /
    (Fintype.card (T.CtHash → BitVec m) : ℝ)

/-- **Honest Game 1 acceptance probability:** both `H_div(mat_seed, ·)` and `H_fb(z, ·)` decoupled;
single-point `(r*, ss*, k*)` programming and live `O_Dec^{U12}`. -/
noncomputable def probHonestGame1 : ℝ :=
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    avgCtPkFo fun hCt hPk hFO =>
      interactiveProb (A.toInteractiveQAlg pv)
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)

omit [Fintype T.Div] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- Swap a finite average over `α` inside `avgCtPkFo`. -/
private theorem avg_avgCtPkFo_eq {α : Type*} [Fintype α]
    (f : α → (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) :
    (∑ a : α, avgCtPkFo (f a)) / (Fintype.card α : ℝ) =
      avgCtPkFo fun hCt hPk hFO => (∑ a : α, f a hCt hPk hFO) / (Fintype.card α : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  set D : ℝ := (Fintype.card (T.Ct → BitVec m) : ℝ) *
    (Fintype.card (T.Pk → BitVec m) : ℝ) *
    (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)
  have h1 : (∑ a : α, (∑ hCt, ∑ hPk, ∑ hFO, f a hCt hPk hFO) / D) / (Fintype.card α : ℝ) =
      (∑ a : α, ∑ hCt, ∑ hPk, ∑ hFO, f a hCt hPk hFO) / (D * (Fintype.card α : ℝ)) := by
    rw [← Finset.sum_div, div_div]
  have h2 : (∑ hCt, ∑ hPk, ∑ hFO, (∑ a : α, f a hCt hPk hFO) / (Fintype.card α : ℝ)) / D =
      (∑ hCt, ∑ hPk, ∑ hFO, ∑ a : α, f a hCt hPk hFO) / (D * (Fintype.card α : ℝ)) := by
    simp_rw [← Finset.sum_div, div_div, mul_comm (Fintype.card α : ℝ) D]
  rw [h1, h2]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

/-- **Hop 0 → Mid decoupling (`H_div`):** replacing `H_div(mat_seed, ·)` with independent `rhoOf`
shifts the acceptance probability by at most `2 * A.qRO .H_div / √(2 ^ m)`. -/
theorem honest_game0_to_gameMid_prob_le :
    |probHonestGame0 cfg A b - probHonestGameMid cfg A b| ≤
      2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Seed := T.decEqSeed; let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  refine abs_pmf_tsum_sub_le (honestSampleDist cfg) _ _ _
    (fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ =>
      avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    (fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ =>
      avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    fun smp => ?_
  dsimp only
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine abs_avg_le_of_forall_abs_le _ _ fun fbBits => ?_
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine abs_avg_le_of_forall_abs_le _ _ fun z => ?_
  simp_rw [honestRealDecapOracle_eq_honestDecapOracle]
  rw [avg_avgCtPkFo_eq, avgCtPkFo_sub]
  refine abs_avgCtPkFo_le _ _ fun hCt hPk hFO => ?_
  have hlift := multi_hidden_prefix_lift_prob_le (A.toInteractiveQAlg (honestView cfg smp b)) .H_div
    (Seed := T.Seed) (Aux := T.Div) rfl
    (dropOracle (smp.honestGameMidTables cfg z fbBits hCt hPk hFO) .H_div)
    (fun ms => smp.programHDiv cfg ms)
    smp.hDiv
    (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
    (fun _ p hp => smp.programHDiv_ne_prefix cfg hp)
  have hm0 : ∀ ms, mergeTables .H_div
      (dropOracle (smp.honestGameMidTables cfg z fbBits hCt hPk hFO) .H_div)
      (smp.programHDiv cfg ms) = smp.honestGame0Tables cfg ms z fbBits hCt hPk hFO :=
    fun ms => funext fun i => by cases i <;> simp [mergeTables, dropOracle,
      HonestSample.honestGame0Tables, HonestSample.honestGameMidTables]
  have hmm : mergeTables .H_div
      (dropOracle (smp.honestGameMidTables cfg z fbBits hCt hPk hFO) .H_div) smp.hDiv =
      smp.honestGameMidTables cfg z fbBits hCt hPk hFO :=
    funext fun i => by cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGameMidTables]
  simp_rw [hm0, hmm] at hlift
  have hcard : @Fintype.card T.Seed T.fintypeSeed = 2 ^ m := HonestOracleCodec.card_seed_eq cfg.codec
  have hq : totalQueryCount (A.toInteractiveQAlg (honestView cfg smp b)).sched .H_div =
      A.qRO .H_div := rfl
  rw [hcard, hq, Nat.cast_pow, Nat.cast_ofNat] at hlift
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  exact hlift

/-- **Hop Mid → 1 decoupling (`H_fb`):** replacing `H_fb(z, ·)` with independent `fbBits` shifts
the acceptance probability by at most `2 * A.qRO .H_fb / √(2 ^ m)`. -/
theorem honest_gameMid_to_game1_prob_le :
    |probHonestGameMid cfg A b - probHonestGame1 cfg A b| ≤
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Seed := T.decEqSeed; let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  refine abs_pmf_tsum_sub_le (honestSampleDist cfg) _ _ _
    (fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ =>
      avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    (fun _ => avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    fun smp => ?_
  dsimp only
  have hc : (Fintype.card (T.CtHash → BitVec m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [Fintype.card_fun]; exact pow_ne_zero _ Fintype.card_ne_zero)
  have hconst_avg :
      (∑ fbBits : T.CtHash → BitVec m,
        (∑ z : T.Seed, avgCtPkFo fun hCt hPk hFO =>
          interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGameMidTables cfg z fbBits hCt hPk hFO)
            (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)) /
        (Fintype.card T.Seed : ℝ)) /
        (Fintype.card (T.CtHash → BitVec m) : ℝ) -
      avgCtPkFo (fun hCt hPk hFO =>
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (smp.honestGame1Tables cfg hCt hPk hFO)
          (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)) =
      (∑ fbBits : T.CtHash → BitVec m,
        ((∑ z : T.Seed, avgCtPkFo fun hCt hPk hFO =>
          interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGameMidTables cfg z fbBits hCt hPk hFO)
            (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)) /
          (Fintype.card T.Seed : ℝ) -
        avgCtPkFo (fun hCt hPk hFO =>
          interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGame1Tables cfg hCt hPk hFO)
            (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)))) /
        (Fintype.card (T.CtHash → BitVec m) : ℝ) := by
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hc]
  rw [hconst_avg]
  refine abs_avg_le_of_forall_abs_le _ _ fun fbBits => ?_
  rw [avg_avgCtPkFo_eq, avgCtPkFo_sub]
  refine abs_avgCtPkFo_le _ _ fun hCt hPk hFO => ?_
  have hlift := multi_hidden_prefix_lift_prob_le (A.toInteractiveQAlg (honestView cfg smp b)) .H_fb
    (Seed := T.Seed) (Aux := T.CtHash) rfl
    (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_fb)
    (fun z => smp.programHFb z fbBits)
    smp.hFb
    (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
    (fun _ p hp => smp.programHFb_ne_prefix fbBits hp)
  have hmm : ∀ z, mergeTables .H_fb
      (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_fb)
      (smp.programHFb z fbBits) = smp.honestGameMidTables cfg z fbBits hCt hPk hFO :=
    fun z => funext fun i => by cases i <;> simp [mergeTables, dropOracle,
      HonestSample.honestGameMidTables, HonestSample.honestGame1Tables]
  have hm1 : mergeTables .H_fb
      (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_fb) smp.hFb =
      smp.honestGame1Tables cfg hCt hPk hFO :=
    funext fun i => by cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGame1Tables]
  simp_rw [hmm, hm1] at hlift
  have hcard : @Fintype.card T.Seed T.fintypeSeed = 2 ^ m := HonestOracleCodec.card_seed_eq cfg.codec
  have hq : totalQueryCount (A.toInteractiveQAlg (honestView cfg smp b)).sched .H_fb =
      A.qRO .H_fb := rfl
  rw [hcard, hq, Nat.cast_pow, Nat.cast_ofNat] at hlift
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  exact hlift

/-- **Honest Hop 0 → 1 Decoupling Theorem:** jointly decoupling `H_div(mat_seed, ·)` and
`H_fb(z, ·)` into independent uniform tables changes the acceptance probability by at most
`2 * (A.qRO .H_div + A.qRO .H_fb) / √(2 ^ m)`. -/
theorem honest_game01_hop_prob_le :
    |probHonestGame0 cfg A b - probHonestGame1 cfg A b| ≤
      2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) := by
  have h1 := honest_game0_to_gameMid_prob_le cfg A b
  have h2 := honest_gameMid_to_game1_prob_le cfg A b
  have htri : |probHonestGame0 cfg A b - probHonestGame1 cfg A b| ≤
      |probHonestGame0 cfg A b - probHonestGameMid cfg A b| +
        |probHonestGameMid cfg A b - probHonestGame1 cfg A b| := by
    simpa [sub_eq_add_neg, add_assoc] using
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGameMid cfg A b) (probHonestGame1 cfg A b)
  linarith [show 2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ) +
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (2 ^ m : ℝ) =
      2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) by ring]

end Hop01

end Xiphos.QROM
