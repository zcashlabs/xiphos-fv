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
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Regular maps, single-point programming, and averaging helpers -/
section RegularAndProgram

variable {α β : Type*}

/-- `f : α → β` is `k`-regular when `k > 0` and every fiber `{a | f a = b}` has size `k`. -/
def IsRegularMap [Fintype α] [DecidableEq β] (f : α → β) (k : ℕ) : Prop :=
  0 < k ∧ ∀ b : β, (Finset.univ.filter fun a : α => f a = b).card = k

/-- Every equivalence `e : α ≃ β` is `1`-regular. -/
theorem isRegularMap_one [Fintype α] [DecidableEq β] (e : α ≃ β) : IsRegularMap e 1 :=
  ⟨Nat.one_pos, fun b => by
    rw [show Finset.univ.filter (fun a : α => e a = b) = {e.symm b} by
      ext a; simp [Equiv.eq_symm_apply], Finset.card_singleton]⟩

/-- A `k`-regular map satisfies `|α| = k * |β|`. -/
theorem IsRegularMap.card_eq_mul [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} {k : ℕ} (hf : IsRegularMap f k) : Fintype.card α = k * Fintype.card β := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset β)) (f := f) fun _ _ => Finset.mem_univ _
  simp_rw [Finset.card_univ, hf.2] at h; simp [h, mul_comm]

/-- Averaging `g ∘ f` over `α` equals averaging `g` over `β` whenever `f` is `k`-regular. -/
theorem avg_comp_regular_eq [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β]
    {f : α → β} {k : ℕ} (hf : IsRegularMap f k) (g : β → ℝ) :
    (∑ a : α, g (f a)) / (Fintype.card α : ℝ) = (∑ b : β, g b) / (Fintype.card β : ℝ) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hf.1)
  have hnum : ∑ a : α, g (f a) = (k : ℝ) * ∑ b : β, g b := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun (_ : α) _ => Finset.mem_univ (f _)) _]
    trans ∑ b : β, ∑ _a ∈ Finset.univ.filter (fun a : α => f a = b), g b
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ ha => by
        rw [(Finset.mem_filter.mp ha).2]
    · simp_rw [Finset.sum_const, hf.2, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hnum, hf.card_eq_mul, Nat.cast_mul, mul_div_mul_left _ _ hk]

/-- Averaging `g ∘ e` over `α` equals averaging `g` over `β` for any equivalence `e : α ≃ β`. -/
theorem avg_comp_equiv_eq [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β]
    (e : α ≃ β) (g : β → ℝ) :
    (∑ a : α, g (e a)) / (Fintype.card α : ℝ) = (∑ b : β, g b) / (Fintype.card β : ℝ) :=
  avg_comp_regular_eq (isRegularMap_one e) g

/-- Program a table `H : α → β` at a single coordinate `x₀` to return `v`. -/
def programAt [DecidableEq α] (x₀ : α) (v : β) (H : α → β) : α → β :=
  Function.update H x₀ v

/-- Evaluating `programAt x₀ v H` at `x₀` returns `v`. -/
@[simp] theorem programAt_self [DecidableEq α] (x₀ : α) (v : β) (H : α → β) :
    programAt x₀ v H x₀ = v := by simp [programAt]

/-- Evaluating `programAt x₀ v H` at `x ≠ x₀` returns `H x`. -/
@[simp] theorem programAt_ne [DecidableEq α] {x₀ x : α} (h : x ≠ x₀) (v : β) (H : α → β) :
    programAt x₀ v H x = H x := by simp [programAt, h]

/-- Programming `x₀` twice overwrites the first programmed value. -/
@[simp] theorem programAt_idem [DecidableEq α] (x₀ : α) (v₁ v₂ : β) (H : α → β) :
    programAt x₀ v₁ (programAt x₀ v₂ H) = programAt x₀ v₁ H := by simp [programAt]

/-- Bijection splitting `α → β` into `{H : α → β // H x₀ = v}` and the overwritten entry `β`. -/
def tableSplitAt [DecidableEq α] (x₀ : α) (v : β) :
    (α → β) ≃ {H : α → β // H x₀ = v} × β where
  toFun H := (⟨programAt x₀ v H, programAt_self x₀ v H⟩, H x₀)
  invFun p := programAt x₀ p.2 p.1.1
  left_inv H := funext fun x => by by_cases h : x = x₀ <;> simp [h]
  right_inv := fun ⟨⟨H, hH⟩, u⟩ => Prod.ext (Subtype.ext <| funext fun x => by
    by_cases h : x = x₀ <;> simp [h, hH]) (by simp)

/-- Uniformly averaging `f (programAt x₀ v H)` equals averaging `f H` conditioned on `H x₀ = v`. -/
theorem avg_programAt_eq_avg_conditioned [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [DecidableEq β] (x₀ : α) (v : β) (f : (α → β) → ℝ) :
    (∑ H : α → β, f (programAt x₀ v H)) / (Fintype.card (α → β) : ℝ) =
      (∑ H : {H : α → β // H x₀ = v}, f H.1) /
        (Fintype.card {H : α → β // H x₀ = v} : ℝ) := by
  have hβpos : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (∑ H : α → β, f (programAt x₀ v H)) =
        ∑ p : {H : α → β // H x₀ = v} × β, f p.1.1 from
      Fintype.sum_equiv (tableSplitAt x₀ v) _ (fun p => f p.1.1) fun _ => rfl,
    Fintype.sum_prod_type, Fintype.card_congr (tableSplitAt x₀ v), Fintype.card_prod, Nat.cast_mul,
    show (∑ H : {H : α → β // H x₀ = v}, ∑ _u : β, f H.1) =
        (Fintype.card β : ℝ) * ∑ H : {H : α → β // H x₀ = v}, f H.1 by simp [Finset.mul_sum],
    mul_comm (Fintype.card {H : α → β // H x₀ = v} : ℝ) _, mul_div_mul_left _ _ hβpos]

/-- Jointly averaging `f (programAt x₀ v H)` over `(v, H)` recovers the unprogrammed average. -/
theorem avg_programAt_joint_eq_avg [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] [DecidableEq β] (x₀ : α) (f : (α → β) → ℝ) :
    ((∑ v : β, (∑ H : α → β, f (programAt x₀ v H)) / (Fintype.card (α → β) : ℝ)) /
      (Fintype.card β : ℝ)) =
      (∑ H : α → β, f H) / (Fintype.card (α → β) : ℝ) := by
  have hβpos : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set e := tableSplitAt (α := α) x₀ (Classical.arbitrary β)
  rw [← Finset.sum_div, div_div, mul_comm, show ∑ v : β, ∑ H : α → β, f (programAt x₀ v H) =
      (Fintype.card β : ℝ) * ∑ H : α → β, f H by
    rw [Finset.sum_comm, Fintype.sum_equiv e _ (fun p => ∑ v : β, f (programAt x₀ v p.1.1))
        fun H => Finset.sum_congr rfl fun v _ => by
          change f (programAt x₀ v H) = f (programAt x₀ v (programAt x₀ _ H)); rw [programAt_idem],
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    exact congrArg _ <| (Fintype.sum_prod_type (fun p => f (e.symm p))).symm.trans
      (Fintype.sum_equiv e.symm _ f fun _ => rfl),
    ← div_div, mul_div_cancel_left₀ _ hβpos]

end RegularAndProgram

/-! ## Bijective oracle codec (`HonestOracleCodec`) -/

/-- Explicit bijective decoding equivalences between `BitVec m` and every range type of
`xiphosOracleSpec T`. -/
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

/-- Forget the inverses to obtain a `XiphosOracleCodec T m` for `MultiOracle`. -/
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

private theorem card_eq_of_equiv {α : Type*} (ft : Fintype α) (e : BitVec m ≃ α) :
    @Fintype.card α ft = 2 ^ m := by
  let _ : Fintype α := ft; rw [← Fintype.card_congr e, card_bitVec]

include c in
/-- Exact cardinality of `T.Seed`. -/
theorem card_seed_eq : @Fintype.card T.Seed T.fintypeSeed = 2 ^ m :=
  card_eq_of_equiv T.fintypeSeed c.toSeedEquiv

include c in
/-- Exact cardinality of `T.CtHash`. -/
theorem card_ctHash_eq : @Fintype.card T.CtHash T.fintypeCtHash = 2 ^ m :=
  card_eq_of_equiv T.fintypeCtHash c.toCtHashEquiv

include c in
/-- Exact cardinality of `T.SharedSecret`. -/
theorem card_sharedSecret_eq : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ m :=
  card_eq_of_equiv T.fintypeSharedSecret c.toSharedSecretEquiv

include c in
/-- Exact cardinality of `T.PkHash`. -/
theorem card_pkHash_eq : @Fintype.card T.PkHash T.fintypePkHash = 2 ^ m :=
  card_eq_of_equiv T.fintypePkHash c.toPkHashEquiv

include c in
/-- Exact cardinality of `T.FoRand`. -/
theorem card_foRand_eq : @Fintype.card T.FoRand T.fintypeFoRand = 2 ^ m :=
  card_eq_of_equiv T.fintypeFoRand c.toFoRandEquiv

include c in
/-- Exact cardinality of `T.AeadKey`. -/
theorem card_aeadKey_eq : @Fintype.card T.AeadKey T.fintypeAeadKey = 2 ^ m :=
  card_eq_of_equiv T.fintypeAeadKey c.toAeadKeyEquiv

/-- `c.toFoRandEquiv` is `1`-regular. -/
theorem toFoRand_isRegular : IsRegularMap c.toFoRandEquiv 1 :=
  letI : DecidableEq T.FoRand := T.decEqFoRand; isRegularMap_one c.toFoRandEquiv

/-- `c.toPkHashEquiv` is `1`-regular. -/
theorem toPkHash_isRegular : IsRegularMap c.toPkHashEquiv 1 :=
  letI : DecidableEq T.PkHash := T.decEqPkHash; isRegularMap_one c.toPkHashEquiv

/-- `c.toCtHashEquiv` is `1`-regular. -/
theorem toCtHash_isRegular : IsRegularMap c.toCtHashEquiv 1 :=
  letI : DecidableEq T.CtHash := T.decEqCtHash; isRegularMap_one c.toCtHashEquiv

/-- Encryption-fiber cardinality is preserved identically across `c.toFoRandEquiv`. -/
theorem foRand_spread_card_eq (alg : XiphosAlg T) (pk : T.Pk) (msg : T.Msg) (ct : T.Ct) :
    (Finset.univ.filter fun rBits : BitVec m =>
        alg.pkeEncrypt (c.toFoRandEquiv rBits) pk msg = ct).card =
      ((@Finset.univ T.FoRand T.fintypeFoRand).filter
        (fun r => alg.pkeEncrypt r pk msg = ct)).card := by
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : DecidableEq T.Ct := T.decEqCt
  exact Finset.card_bij (fun rBits _ => c.toFoRandEquiv rBits)
    (fun _ hr => by simpa using hr)
    (fun _ _ _ _ h => c.toFoRandEquiv.injective h)
    (fun r hr => ⟨c.toFoRandEquiv.symm r, by simpa using hr, c.toFoRandEquiv.apply_symm_apply r⟩)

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

/-- Honest configuration for the `M`-diversifier interactive QROM IND-CCA2 + Berik U-12 game. -/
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
  /-- Classical incoming viewing key `ivk_c`. -/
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

/-- Build an `HonestQromConfig` from a `Xiphos.Security.UnifiedConfig` and bijective codec. -/
def HonestQromConfig.ofUnifiedConfig
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M m : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (codec : HonestOracleCodec T m)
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
experiment (keeping `(hCt, hPk, hFO)` outside for clean partial decompression and averaging). -/
structure HonestSample (T : XiphosTypes) (m : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Diversified matrix-seed table `rhoOf : T.Div → T.Seed`. -/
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

/-- Definitional key authenticity: `pk_j = alg.derivePk s (rhoOf d_j)`. -/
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

/-- Program `H_KDF` exclusively at `(alg.kaAgree ivkC epk*, epk*, ss*) ↦ k*`. -/
def programHKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m :=
  programAt (smp.challengeKdfKey cfg) smp.kStarBits smp.hKdf

/-- On `ms`, `programHDiv` decodes identically to `smp.rhoOf`. -/
@[simp] theorem programHDiv_decode_self (ms : T.Seed) (d : T.Div) :
    cfg.codec.toSeedEquiv (smp.programHDiv cfg ms (ms, d)) = smp.rhoOf d := by
  let _ : DecidableEq T.Seed := T.decEqSeed; simp [programHDiv]

/-- Outside prefix `ms`, `programHDiv` agrees with `smp.hDiv`. -/
theorem programHDiv_ne_prefix {ms : T.Seed} {p : T.Seed × T.Div} (hp : p.1 ≠ ms) :
    smp.programHDiv cfg ms p = smp.hDiv p := by
  let _ : DecidableEq T.Seed := T.decEqSeed; simp [programHDiv, hp]

/-- Outside prefix `z`, `programHFb` agrees with `smp.hFb`. -/
theorem programHFb_ne_prefix {z : T.Seed} (fbBits : T.CtHash → BitVec m)
    {p : T.Seed × T.CtHash} (hp : p.1 ≠ z) :
    smp.programHFb z fbBits p = smp.hFb p := by
  let _ : DecidableEq T.Seed := T.decEqSeed; simp [programHFb, hp]

/-- At `x* = (m*, h_{j*})`, `programHFO` returns `r*`. -/
@[simp] theorem programHFO_self (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    smp.programHFO cfg hPk hFO (smp.challengeFoKey cfg hPk) = smp.rStarBits :=
  programAt_self _ _ _

/-- Away from `x*`, `programHFO` returns `hFO x`. -/
theorem programHFO_ne (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m)
    {x : T.Msg × T.PkHash} (hx : x ≠ smp.challengeFoKey cfg hPk) :
    smp.programHFO cfg hPk hFO x = hFO x := programAt_ne hx _ _

/-- At `(m*, cth*)`, `programHSs` returns `ss*`. -/
@[simp] theorem programHSs_self (hCt : T.Ct → BitVec m) :
    smp.programHSs cfg hCt (smp.challengeSsKey cfg hCt) = smp.ssStarBits :=
  programAt_self _ _ _

/-- Away from `(m*, cth*)`, `programHSs` returns `smp.hSs x`. -/
theorem programHSs_ne (hCt : T.Ct → BitVec m) {x : T.Msg × T.CtHash}
    (hx : x ≠ smp.challengeSsKey cfg hCt) :
    smp.programHSs cfg hCt x = smp.hSs x := programAt_ne hx _ _

/-- At `(kaAgree ivkC epk*, epk*, ss*)`, `programHKdf` returns `k*`. -/
@[simp] theorem programHKdf_self :
    smp.programHKdf cfg (smp.challengeKdfKey cfg) = smp.kStarBits := programAt_self _ _ _

/-- Away from `(kaAgree ivkC epk*, epk*, ss*)`, `programHKdf` returns `smp.hKdf` unchanged. -/
theorem programHKdf_ne {t : T.ClassicalSS × T.Epk × T.SharedSecret}
    (ht : t ≠ smp.challengeKdfKey cfg) :
    smp.programHKdf cfg t = smp.hKdf t := programAt_ne ht _ _

/-- Full 7-oracle table family for Honest Game 1. -/
def honestGame1Tables (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv | .H_ct => hCt | .H_ss => smp.programHSs cfg hCt
  | .H_fb => smp.hFb | .H_pk => hPk | .H_FO => smp.programHFO cfg hPk hFO
  | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for Honest Game Mid (`H_div` decoupled, `H_fb(z, ·)` coupled). -/
def honestGameMidTables (z : T.Seed) (fbBits : T.CtHash → BitVec m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv | .H_ct => hCt | .H_ss => smp.programHSs cfg hCt
  | .H_fb => smp.programHFb z fbBits | .H_pk => hPk | .H_FO => smp.programHFO cfg hPk hFO
  | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for Honest Game 0 (`H_div(ms, ·)` and `H_fb(z, ·)` coupled). -/
def honestGame0Tables (ms z : T.Seed) (fbBits : T.CtHash → BitVec m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.programHDiv cfg ms | .H_ct => hCt | .H_ss => smp.programHSs cfg hCt
  | .H_fb => smp.programHFb z fbBits | .H_pk => hPk | .H_FO => smp.programHFO cfg hPk hFO
  | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for Honest Game 2.5 (`(r*, ss*)` decoupled; `k*` programmed). -/
def honestGame25Tables (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv | .H_ct => hCt | .H_ss => smp.hSs
  | .H_fb => smp.hFb | .H_pk => hPk | .H_FO => hFO | .H_KDF => smp.programHKdf cfg

/-- Full 7-oracle table family for Honest Game 3 (all challenge points decoupled). -/
def honestGame3Tables (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv | .H_ct => hCt | .H_ss => smp.hSs
  | .H_fb => smp.hFb | .H_pk => hPk | .H_FO => hFO | .H_KDF => smp.hKdf

end HonestSample

/-! ## Exact joint sample distribution -/

/-- Joint sampling distribution over `HonestSample T m`. -/
noncomputable def honestSampleDist {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) : PMF (HonestSample T m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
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

/-- Every sample in `(honestSampleDist cfg).support` has `s ∈ cfg.secretDist.support` and
satisfies `pubKeys_hpub`. -/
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
  cases heq; exact ⟨hs, fun _ => rfl⟩

/-! ## Public view builder and live decryption oracles -/

/-- Exact public view exposed to the adversary: `(diversifiers, pubKeys, ivkC, challengeQuery)`. -/
def honestView {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (b : Bool) : PublicView T M where
  diversifiers := cfg.diversifiers
  pubKeys := fun j => (smp.pubKeys cfg j).2
  ivkC := cfg.ivkC
  challenge := smp.challengeQuery cfg b

/-- `honestView` depends on secrets solely through the published public keys and challenge tuple. -/
theorem honestView_eq_of_public_eq {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    {smp₁ smp₂ : HonestSample T m} (b : Bool)
    (hpk : ∀ j : Fin M, (smp₁.pubKeys cfg j).2 = (smp₂.pubKeys cfg j).2)
    (hct : smp₁.challengeCt cfg = smp₂.challengeCt cfg)
    (haead : smp₁.challengeAeadCt cfg b = smp₂.challengeAeadCt cfg b) :
    honestView cfg smp₁ b = honestView cfg smp₂ b := by
  unfold honestView HonestSample.challengeQuery
  exact congrArg₂ (fun pks ch => PublicView.mk cfg.diversifiers pks cfg.ivkC ch)
    (funext hpk) (congrArg₂ (DecapQuery.mk cfg.epkStar) haead hct)

/-- Live guarded `O_Dec^{U12}` decryption oracle for Honest Game 1. -/
def honestDecapOracle {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (b : Bool)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : T.Msg × T.PkHash → BitVec m) :
    DecapQuery T → U12Outcome T.Note :=
  decapU12Oracle cfg.alg smp.secretVec smp.rhoOf cfg.ivkC (smp.challengeQuery cfg b)
    (cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk hFO))

/-- Live guarded `O_Dec^{U12}` decryption oracle for Honest Game 0. -/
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

/-- Game 0's `honestRealDecapOracle` equals Game 1's `honestDecapOracle` pointwise. -/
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
  simp only [hrho]; rfl

/-! ## Live Game 0 / Game Mid / Game 1 probabilities and Hop 0 → 1 decoupling -/

/-- Average a real function uniformly over all `(hCt, hPk, hFO)` triples. -/
noncomputable def avgCtPkFo {T : XiphosTypes} {m : ℕ}
    [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) : ℝ :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m, ∑ hFO : T.Msg × T.PkHash → BitVec m,
    f hCt hPk hFO) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
     (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ))

/-- Averaging `avgCtPkFo` preserves an upper bound on `|f|`. -/
theorem abs_avgCtPkFo_le {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) (B : ℝ)
    (hf : ∀ hCt hPk hFO, |f hCt hPk hFO| ≤ B) : |avgCtPkFo f| ≤ B := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
      (Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc _ ≤ ∑ hCt, ∑ hPk, ∑ hFO, |f hCt hPk hFO| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ =>
            Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m,
          ∑ _hFO : T.Msg × T.PkHash → BitVec m, B :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          hf _ _ _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Subtraction distributes through `avgCtPkFo`. -/
theorem avgCtPkFo_sub {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f g : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) :
    avgCtPkFo f - avgCtPkFo g = avgCtPkFo fun hCt hPk hFO => f hCt hPk hFO - g hCt hPk hFO := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo; rw [← sub_div]; congr 1
  simp_rw [← Finset.sum_sub_distrib]

private theorem avgCtPkFo_mem_Icc {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ)
    (hf : ∀ hCt hPk hFO, 0 ≤ f hCt hPk hFO ∧ f hCt hPk hFO ≤ 1) :
    0 ≤ avgCtPkFo f ∧ avgCtPkFo f ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  refine ⟨by unfold avgCtPkFo; exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hf _ _ _).1) (by positivity), ?_⟩
  exact (le_abs_self _).trans (abs_avgCtPkFo_le f 1 fun hCt hPk hFO => by
    rw [abs_of_nonneg (hf hCt hPk hFO).1]; exact (hf hCt hPk hFO).2)

private theorem avg_mem_Icc {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (∑ a : α, f a) / (Fintype.card α : ℝ) ∧ (∑ a : α, f a) / (Fintype.card α : ℝ) ≤ 1 :=
  ⟨div_nonneg (Finset.sum_nonneg fun a _ => (hf a).1) (Nat.cast_nonneg _),
   avg_le_of_forall_le f 1 fun a => (hf a).2⟩

private theorem abs_pmf_tsum_sub_le {α : Type*} (μ : PMF α) (F G : α → ℝ) (B : ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1) (hdiff : ∀ a, |F a - G a| ≤ B) :
    |(∑' a, (μ a).toReal * F a) - (∑' a, (μ a).toReal * G a)| ≤ B := by
  have hsum : ∀ H : α → ℝ, (∀ a, 0 ≤ H a ∧ H a ≤ 1) → Summable fun a => (μ a).toReal * H a :=
    fun H hH => (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun a => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH a).2) (μ a)).trans_eq
        μ.tsum_coe)).congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH a).1]
  have hP1 : ∑' a, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (μ.coe_le_one a),
      μ.tsum_coe, ENNReal.toReal_one]
  have hone : ∀ H₁ H₂ : α → ℝ, (∀ a, 0 ≤ H₁ a ∧ H₁ a ≤ 1) → (∀ a, 0 ≤ H₂ a ∧ H₂ a ≤ 1) →
      (∀ a, H₁ a - H₂ a ≤ B) → (∑' a, (μ a).toReal * H₁ a) - (∑' a, (μ a).toReal * H₂ a) ≤ B :=
    fun H₁ H₂ h1 h2 hd => by
      rw [← (hsum H₁ h1).tsum_sub (hsum H₂ h2)]
      exact (((hsum H₁ h1).sub (hsum H₂ h2)).tsum_le_tsum (fun a => by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hd a) ENNReal.toReal_nonneg)
        ((ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)).mul_right B)).trans_eq
        (by rw [tsum_mul_right, hP1, one_mul])
  exact abs_sub_le_iff.mpr ⟨hone F G hF hG fun a => (le_abs_self _).trans (hdiff a),
    hone G F hG hF fun a => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff a)⟩

section Hop01

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)

/-- Conditional expectation over `honestSampleDist cfg` for a fixed sample function `F`. -/
noncomputable def honestSampleAvg (F : HonestSample T m → ℝ) : ℝ :=
  ∑' smp : HonestSample T m, ((honestSampleDist cfg smp).toReal) * F smp

/-- Honest Game 0 acceptance probability. -/
noncomputable def probHonestGame0 : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.CtHash := T.fintypeCtHash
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

/-- Honest Game Mid acceptance probability (`H_div` decoupled, `H_fb(z, ·)` coupled). -/
noncomputable def probHonestGameMid : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.CtHash := T.fintypeCtHash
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

/-- Honest Game 1 acceptance probability (both `H_div` and `H_fb` decoupled). -/
noncomputable def probHonestGame1 : ℝ :=
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    avgCtPkFo fun hCt hPk hFO =>
      interactiveProb (A.toInteractiveQAlg pv)
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)

omit [Fintype T.Div] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
private theorem avg_avgCtPkFo_eq {α : Type*} [Fintype α]
    (f : α → (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ) :
    (∑ a : α, avgCtPkFo (f a)) / (Fintype.card α : ℝ) =
      avgCtPkFo fun hCt hPk hFO => (∑ a : α, f a hCt hPk hFO) / (Fintype.card α : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  simp_rw [← Finset.sum_div, div_div, mul_comm (Fintype.card α : ℝ) _]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem avg_sub_const_eq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    (∑ a : α, f a) / (Fintype.card α : ℝ) - c =
      (∑ a : α, (f a - c)) / (Fintype.card α : ℝ) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]

private theorem honest_hidden_prefix_step_le {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (smp : HonestSample T m) (i : XiphosOracleId) (hdom : xiphosQDom T i = (T.Seed × Aux))
    (baseTbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (progFn : T.Seed → xiphosQDom T i → BitVec m) (plainFn : xiphosQDom T i → BitVec m)
    (hprog : ∀ s p, (hdom ▸ p).1 ≠ s → progFn s p = plainFn p)
    (O : Fin qD → DecapQuery T → U12Outcome T.Note) :
    let _ : Fintype T.Seed := T.fintypeSeed
    |(∑ s : T.Seed, interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (mergeTables i (dropOracle baseTbl i) (progFn s)) O) /
        (Fintype.card T.Seed : ℝ) -
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (mergeTables i (dropOracle baseTbl i) plainFn) O| ≤
      2 * (A.qRO i : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
  dsimp only
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  have hlift := multi_hidden_prefix_lift_prob_le (A.toInteractiveQAlg (honestView cfg smp b)) i
    (Seed := T.Seed) (Aux := Aux) hdom (dropOracle baseTbl i) progFn plainFn O hprog
  have hcard : @Fintype.card T.Seed T.fintypeSeed = 2 ^ m := HonestOracleCodec.card_seed_eq cfg.codec
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hlift ⊢; exact hlift

/-- Hop 0 → Mid decoupling (`H_div`). -/
theorem honest_game0_to_gameMid_prob_le :
    |probHonestGame0 cfg A b - probHonestGameMid cfg A b| ≤
      2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.CtHash := T.fintypeCtHash
  refine abs_pmf_tsum_sub_le (honestSampleDist cfg) _ _ _
    (fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ =>
      avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    (fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ =>
      avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    fun smp => ?_
  dsimp only; rw [← sub_div, ← Finset.sum_sub_distrib]
  refine abs_avg_le_of_forall_abs_le _ _ fun fbBits => ?_
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine abs_avg_le_of_forall_abs_le _ _ fun z => ?_
  simp_rw [honestRealDecapOracle_eq_honestDecapOracle]
  rw [avg_avgCtPkFo_eq, avgCtPkFo_sub]
  refine abs_avgCtPkFo_le _ _ fun hCt hPk hFO => ?_
  have h := honest_hidden_prefix_step_le cfg A b smp .H_div rfl
    (smp.honestGameMidTables cfg z fbBits hCt hPk hFO) (smp.programHDiv cfg) smp.hDiv
    (fun _ p hp => smp.programHDiv_ne_prefix cfg hp) (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
  simpa only [show ∀ ms, mergeTables .H_div
      (dropOracle (smp.honestGameMidTables cfg z fbBits hCt hPk hFO) .H_div) (smp.programHDiv cfg ms) =
      smp.honestGame0Tables cfg ms z fbBits hCt hPk hFO from fun _ => funext fun i => by
        cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGame0Tables,
          HonestSample.honestGameMidTables],
    show mergeTables .H_div (dropOracle (smp.honestGameMidTables cfg z fbBits hCt hPk hFO) .H_div)
      smp.hDiv = smp.honestGameMidTables cfg z fbBits hCt hPk hFO from funext fun i => by
        cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGameMidTables]] using h

/-- Hop Mid → 1 decoupling (`H_fb`). -/
theorem honest_gameMid_to_game1_prob_le :
    |probHonestGameMid cfg A b - probHonestGame1 cfg A b| ≤
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.CtHash := T.fintypeCtHash
  refine abs_pmf_tsum_sub_le (honestSampleDist cfg) _ _ _
    (fun _ => avg_mem_Icc _ fun _ => avg_mem_Icc _ fun _ =>
      avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    (fun _ => avgCtPkFo_mem_Icc _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩)
    fun smp => ?_
  dsimp only; rw [avg_sub_const_eq]
  refine abs_avg_le_of_forall_abs_le _ _ fun fbBits => ?_
  rw [avg_avgCtPkFo_eq, avgCtPkFo_sub]
  refine abs_avgCtPkFo_le _ _ fun hCt hPk hFO => ?_
  have h := honest_hidden_prefix_step_le cfg A b smp .H_fb rfl
    (smp.honestGame1Tables cfg hCt hPk hFO) (fun z => smp.programHFb z fbBits) smp.hFb
    (fun _ p hp => smp.programHFb_ne_prefix fbBits hp) (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
  simpa only [show ∀ z, mergeTables .H_fb
      (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_fb) (smp.programHFb z fbBits) =
      smp.honestGameMidTables cfg z fbBits hCt hPk hFO from fun _ => funext fun i => by
        cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGameMidTables,
          HonestSample.honestGame1Tables],
    show mergeTables .H_fb (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_fb) smp.hFb =
      smp.honestGame1Tables cfg hCt hPk hFO from funext fun i => by
        cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGame1Tables]] using h

/-- Honest Hop 0 → 1 decoupling theorem for `H_div(ms, ·)` and `H_fb(z, ·)`. -/
theorem honest_game01_hop_prob_le :
    |probHonestGame0 cfg A b - probHonestGame1 cfg A b| ≤
      2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) := by
  have h1 := honest_game0_to_gameMid_prob_le cfg A b
  have h2 := honest_gameMid_to_game1_prob_le cfg A b
  have htri := abs_sub_le (probHonestGame0 cfg A b) (probHonestGameMid cfg A b)
    (probHonestGame1 cfg A b)
  linarith [show 2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ) +
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (2 ^ m : ℝ) =
      2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) by ring]

end Hop01

/-! ## Full outer expectation factoring contexts (CF-01, zero point-collapse) -/

/-- Full outer expectation over `honestSampleDist cfg` and uniform `(hCt, hPk, hFO)`. -/
noncomputable def honestFullAvg {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m)
    (F : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) →
      (T.Msg × T.PkHash → BitVec m) → ℝ) : ℝ :=
  honestSampleAvg cfg fun smp => avgCtPkFo fun hCt hPk hFO => F smp hCt hPk hFO

/-- Full outer sample excluding `kStarBits` (enables pulling `uniform T.AeadKey` outside). -/
structure HonestCtxNoK (T : XiphosTypes) (m : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Diversified matrix-seed table `rhoOf : T.Div → T.Seed`. -/
  rhoOf : T.Div → T.Seed
  /-- Challenge encapsulation randomness / PKE message `m*`. -/
  mStar : T.Msg
  /-- Challenge FO randomness bit-vector `r*`. -/
  rStarBits : BitVec m
  /-- Challenge provisional shared-secret bit-vector `ss*`. -/
  ssStarBits : BitVec m
  /-- Base auxiliary oracle table `H_div`. -/
  hDiv : T.Seed × T.Div → BitVec m
  /-- Base auxiliary oracle table `H_ss`. -/
  hSs : T.Msg × T.CtHash → BitVec m
  /-- Base auxiliary oracle table `H_fb`. -/
  hFb : T.Seed × T.CtHash → BitVec m
  /-- Base auxiliary oracle table `H_KDF`. -/
  hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  /-- Decompressed ciphertext-hash oracle table `H_ct`. -/
  hCt : T.Ct → BitVec m
  /-- Decompressed public-key-hash oracle table `H_pk`. -/
  hPk : T.Pk → BitVec m
  /-- Base `H_FO` oracle table. -/
  hFO : T.Msg × T.PkHash → BitVec m

/-- Reinsert `kStarBits` into an `HonestCtxNoK` context to form an `HonestSample`. -/
def HonestCtxNoK.withK {T : XiphosTypes} {m : ℕ} (ctx : HonestCtxNoK T m) (kBits : BitVec m) :
    HonestSample T m :=
  ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, kBits,
   ctx.hDiv, ctx.hSs, ctx.hFb, ctx.hKdf⟩

/-- Full outer sample excluding `ssStarBits` (enables per-sample `H_KDF` hidden-fiber bounds). -/
structure HonestCtxNoSs (T : XiphosTypes) (m : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Diversified matrix-seed table `rhoOf : T.Div → T.Seed`. -/
  rhoOf : T.Div → T.Seed
  /-- Challenge encapsulation randomness / PKE message `m*`. -/
  mStar : T.Msg
  /-- Challenge FO randomness bit-vector `r*`. -/
  rStarBits : BitVec m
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
  /-- Decompressed ciphertext-hash oracle table `H_ct`. -/
  hCt : T.Ct → BitVec m
  /-- Decompressed public-key-hash oracle table `H_pk`. -/
  hPk : T.Pk → BitVec m
  /-- Base `H_FO` oracle table. -/
  hFO : T.Msg × T.PkHash → BitVec m

/-- Reinsert `ssStarBits` into an `HonestCtxNoSs` context to form an `HonestSample`. -/
def HonestCtxNoSs.withSs {T : XiphosTypes} {m : ℕ} (ctx : HonestCtxNoSs T m) (ssBits : BitVec m) :
    HonestSample T m :=
  ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ssBits, ctx.kStarBits,
   ctx.hDiv, ctx.hSs, ctx.hFb, ctx.hKdf⟩

/-- Full outer sample excluding `hKdf` (enables per-sample different-`epk` guard bounds). -/
structure HonestCtxNoKdf (T : XiphosTypes) (m : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Diversified matrix-seed table `rhoOf : T.Div → T.Seed`. -/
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
  /-- Decompressed ciphertext-hash oracle table `H_ct`. -/
  hCt : T.Ct → BitVec m
  /-- Decompressed public-key-hash oracle table `H_pk`. -/
  hPk : T.Pk → BitVec m
  /-- Base `H_FO` oracle table. -/
  hFO : T.Msg × T.PkHash → BitVec m

/-- Reinsert `hKdf` into an `HonestCtxNoKdf` context to form an `HonestSample`. -/
def HonestCtxNoKdf.withKdf {T : XiphosTypes} {m : ℕ} (ctx : HonestCtxNoKdf T m)
    (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) : HonestSample T m :=
  ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
   ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩

/-- Full outer sample excluding both `ssStarBits` and `hKdf` (enables consistent real-`hKdf`
different-`epk` challenge-guard proofs via hidden-`ss*` fiber decoupling). -/
structure HonestCtxNoSsKdf (T : XiphosTypes) (m : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Diversified matrix-seed table `rhoOf : T.Div → T.Seed`. -/
  rhoOf : T.Div → T.Seed
  /-- Challenge encapsulation randomness / PKE message `m*`. -/
  mStar : T.Msg
  /-- Challenge FO randomness bit-vector `r*`. -/
  rStarBits : BitVec m
  /-- Challenge AEAD key bit-vector `k*`. -/
  kStarBits : BitVec m
  /-- Base auxiliary oracle table `H_div`. -/
  hDiv : T.Seed × T.Div → BitVec m
  /-- Base auxiliary oracle table `H_ss`. -/
  hSs : T.Msg × T.CtHash → BitVec m
  /-- Base auxiliary oracle table `H_fb`. -/
  hFb : T.Seed × T.CtHash → BitVec m
  /-- Decompressed ciphertext-hash oracle table `H_ct`. -/
  hCt : T.Ct → BitVec m
  /-- Decompressed public-key-hash oracle table `H_pk`. -/
  hPk : T.Pk → BitVec m
  /-- Base `H_FO` oracle table. -/
  hFO : T.Msg × T.PkHash → BitVec m

/-- Reinsert `ssStarBits` and `hKdf` into an `HonestCtxNoSsKdf` context to form an `HonestSample`. -/
def HonestCtxNoSsKdf.withSsKdf {T : XiphosTypes} {m : ℕ} (ctx : HonestCtxNoSsKdf T m)
    (ssBits : BitVec m) (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) :
    HonestSample T m :=
  ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ssBits, ctx.kStarBits,
   ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩

/-- Joint distribution over `(smp, hCt, hPk, hFO)` matching `honestFullAvg`. -/
noncomputable def honestFullDist {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) :
    PMF (HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) ×
      (T.Msg × T.PkHash → BitVec m)) :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  (honestSampleDist cfg).bind fun smp =>
    (uniform (T.Ct → BitVec m)).bind fun hCt =>
      (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Msg × T.PkHash → BitVec m)).map fun hFO => (smp, hCt, hPk, hFO)

/-- Joint distribution over `HonestCtxNoK T m`. -/
noncomputable def honestCtxNoKDist {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) : PMF (HonestCtxNoK T m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.PkHash := T.fintypePkHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun rBits =>
      (uniform (BitVec m)).bind fun ssBits => (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
        (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
          (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
            (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
              (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
                (uniform (T.Msg × T.PkHash → BitVec m)).map fun hFO =>
                  ⟨s, rhoOf, mStar, rBits, ssBits, hDiv, hSs, hFb, hKdf, hCt, hPk, hFO⟩

/-- Joint distribution over `HonestCtxNoSs T m`. -/
noncomputable def honestCtxNoSsDist {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) : PMF (HonestCtxNoSs T m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.PkHash := T.fintypePkHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun rBits =>
      (uniform (BitVec m)).bind fun kBits => (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
        (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
          (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
            (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
              (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
                (uniform (T.Msg × T.PkHash → BitVec m)).map fun hFO =>
                  ⟨s, rhoOf, mStar, rBits, kBits, hDiv, hSs, hFb, hKdf, hCt, hPk, hFO⟩

/-- Joint distribution over `HonestCtxNoKdf T m`. -/
noncomputable def honestCtxNoKdfDist {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) : PMF (HonestCtxNoKdf T m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.PkHash := T.fintypePkHash
  cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun rBits =>
      (uniform (BitVec m)).bind fun ssBits => (uniform (BitVec m)).bind fun kBits =>
        (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
          (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
            (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
              (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
                (uniform (T.Msg × T.PkHash → BitVec m)).map fun hFO =>
                  ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hCt, hPk, hFO⟩

/-- Joint distribution over `HonestCtxNoSsKdf T m`. -/
noncomputable def honestCtxNoSsKdfDist {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) : PMF (HonestCtxNoSsKdf T m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.PkHash := T.fintypePkHash
  cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun rBits =>
      (uniform (BitVec m)).bind fun kBits => (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
        (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
          (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
            (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
              (uniform (T.Msg × T.PkHash → BitVec m)).map fun hFO =>
                ⟨s, rhoOf, mStar, rBits, kBits, hDiv, hSs, hFb, hCt, hPk, hFO⟩

section FullAvgHelpers

variable {T : XiphosTypes} {M m : ℕ}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.Epk] [Fintype T.ClassicalSS]

/-- `honestFullAvg` agrees with the `PMF` expectation over `honestFullDist`. -/
theorem honestFullAvg_eq_tsum (cfg : HonestQromConfig T M m)
    (F : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) →
      (T.Msg × T.PkHash → BitVec m) → ℝ)
    (hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1) :
    honestFullAvg cfg F =
      ∑' p, (honestFullDist cfg p).toReal * F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  have hber : ∀ (μ : PMF (HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) ×
      (T.Msg × T.PkHash → BitVec m))),
      ((μ.bind fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
      ∑' p, (μ p).toReal * F p.1 p.2.1 p.2.2.1 p.2.2.2 := fun μ => by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ p))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    exact tsum_congr fun p => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
  rw [← hber (honestFullDist cfg)]
  unfold honestFullDist honestFullAvg honestSampleAvg
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun smp => ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ smp))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  refine tsum_congr fun smp => ?_
  rw [ENNReal.toReal_mul]; congr 1
  simp only [PMF.bind_apply]
  have h1 := pmfBind_bernoulli_true_toReal (uniform (T.Ct → BitVec m))
    (fun hCt => (∑ hPk : T.Pk → BitVec m, ∑ hFO : T.Msg × T.PkHash → BitVec m,
      F smp hCt hPk hFO) / ((Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)))
    fun hCt => by
      have hp : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) *
          (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by positivity
      exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        (hF _ _ _ _).1) hp.le, (div_le_one hp).mpr ((Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum fun _ _ => (hF _ _ _ _).2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))⟩
  have heq : (uniform (T.Ct → BitVec m)).bind (fun hCt => (uniform (T.Pk → BitVec m)).bind
      fun hPk => (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
        bernoulliPMF (F smp hCt hPk hFO) (hF smp hCt hPk hFO).1 (hF smp hCt hPk hFO).2) =
    (uniform (T.Ct → BitVec m)).bind fun hCt =>
      bernoulliPMF ((∑ hPk, ∑ hFO, F smp hCt hPk hFO) /
        ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)))
        (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF _ _ _ _).1)
          (by positivity))
        ((div_le_one (by positivity)).mpr ((Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => (hF _ _ _ _).2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))) := by
    refine congrArg ((uniform (T.Ct → BitVec m)).bind ·) (funext fun hCt => ?_)
    have hsum1 : ((uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
          bernoulliPMF (F smp hCt hPk hFO) (hF smp hCt hPk hFO).1 (hF smp hCt hPk hFO).2) true =
      ENNReal.ofReal ((∑ hPk, ∑ hFO, F smp hCt hPk hFO) /
        ((Fintype.card (T.Pk → BitVec m) : ℝ) *
          (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ))) := by
      have hp : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) *
          (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by positivity
      have hr : (((uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
            bernoulliPMF (F smp hCt hPk hFO) (hF smp hCt hPk hFO).1 (hF smp hCt hPk hFO).2)
            true).toReal = (∑ hPk, ∑ hFO, F smp hCt hPk hFO) /
          ((Fintype.card (T.Pk → BitVec m) : ℝ) *
            (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)) := by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
        simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          pmfBind_bernoulli_true_toReal _ _ (fun hFO => hF smp hCt _ hFO),
          uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, inv_mul_eq_div, div_div]
        rw [mul_comm]
      rw [← hr, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
    ext b; cases b
    · have hlhs : ((uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
            bernoulliPMF (F smp hCt hPk hFO) (hF smp hCt hPk hFO).1 (hF smp hCt hPk hFO).2) false =
        1 - ((uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
            bernoulliPMF (F smp hCt hPk hFO) (hF smp hCt hPk hFO).1 (hF smp hCt hPk hFO).2) true := by
        have ht := PMF.tsum_coe ((uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
            bernoulliPMF (F smp hCt hPk hFO) (hF smp hCt hPk hFO).1 (hF smp hCt hPk hFO).2)
        rw [tsum_fintype, Fintype.sum_bool, add_comm] at ht
        exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) ht
      have hnn : 0 ≤ (∑ hPk, ∑ hFO, F smp hCt hPk hFO) /
          ((Fintype.card (T.Pk → BitVec m) : ℝ) *
            (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF _ _ _ _).1)
          (by positivity)
      rw [hlhs, hsum1, bernoulliPMF_apply, ite_eq_right Bool.false_ne_true,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hnn]
    · simpa [bernoulliPMF_apply] using hsum1
  have hrew : (∑' a : T.Ct → BitVec m, (uniform (T.Ct → BitVec m)) a *
      ∑' b : T.Pk → BitVec m, (uniform (T.Pk → BitVec m)) b *
        ∑' c : T.Msg × T.PkHash → BitVec m, (uniform (T.Msg × T.PkHash → BitVec m)) c *
          bernoulliPMF (F smp a b c) (hF smp a b c).1 (hF smp a b c).2 true) =
    ((uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind
      fun hPk => (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
        bernoulliPMF (F smp hCt hPk hFO) (hF smp hCt hPk hFO).1 (hF smp hCt hPk hFO).2) true := by
    simp only [PMF.bind_apply]
  rw [hrew, heq, h1]; unfold avgCtPkFo
  simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, ← Finset.sum_div, inv_mul_eq_div, div_div]; ring_nf

private theorem uniform_bitVec_bind_equiv {β γ : Type*} [Fintype β] [Nonempty β]
    (e : BitVec m ≃ β) (f : BitVec m → PMF γ) :
    (uniform (BitVec m)).bind f = (uniform β).bind fun b => f (e.symm b) := by
  have heq : uniform (BitVec m) = (uniform β).map e.symm := by
    ext x; rw [PMF.map_apply, tsum_eq_single (e x)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, uniform_apply]
      rw [← Fintype.card_congr e]
    · intro b hb; simp [show x ≠ e.symm b from fun h => hb (by rw [h, Equiv.apply_symm_apply])]
  rw [heq, PMF.bind_map]; rfl

/-- Factor `honestFullDist` into `honestCtxNoKDist` and `uniform T.AeadKey`. -/
theorem honestFullDist_eq_ctxNoK_bind (cfg : HonestQromConfig T M m) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    honestFullDist cfg = (honestCtxNoKDist cfg).bind fun ctx =>
      (uniform T.AeadKey).map fun kStar =>
        (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  unfold honestFullDist honestSampleDist honestCtxNoKDist
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (cfg.secretDist.bind ·) (funext fun s =>
    congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
      congrArg ((uniform T.Msg).bind ·) (funext fun mStar =>
        congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits =>
          congrArg ((uniform (BitVec m)).bind ·) (funext fun ssBits => ?_)))))
  rw [uniform_bitVec_bind_equiv cfg.codec.toAeadKeyEquiv]
  conv_lhs =>
    rw [PMF.bind_comm]; arg 2; ext hDiv; rw [PMF.bind_comm]; arg 2; ext hSs
    rw [PMF.bind_comm]; arg 2; ext hFb; rw [PMF.bind_comm]; arg 2; ext hKdf
    rw [PMF.bind_comm]; arg 2; ext hCt; rw [PMF.bind_comm]; arg 2; ext hPk
    rw [PMF.bind_comm]
  rfl

/-- Factor `honestFullDist` into `honestCtxNoSsDist` and `uniform T.SharedSecret`. -/
theorem honestFullDist_eq_ctxNoSs_bind (cfg : HonestQromConfig T M m) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    letI : Nonempty T.SharedSecret := T.nonemptySharedSecret
    honestFullDist cfg = (honestCtxNoSsDist cfg).bind fun ctx =>
      (uniform T.SharedSecret).map fun ss =>
        (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  unfold honestFullDist honestSampleDist honestCtxNoSsDist
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (cfg.secretDist.bind ·) (funext fun s =>
    congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
      congrArg ((uniform T.Msg).bind ·) (funext fun mStar =>
        congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits => ?_))))
  rw [uniform_bitVec_bind_equiv cfg.codec.toSharedSecretEquiv]
  conv_lhs =>
    rw [PMF.bind_comm]; arg 2; ext kBits; rw [PMF.bind_comm]; arg 2; ext hDiv
    rw [PMF.bind_comm]; arg 2; ext hSs; rw [PMF.bind_comm]; arg 2; ext hFb
    rw [PMF.bind_comm]; arg 2; ext hKdf; rw [PMF.bind_comm]; arg 2; ext hCt
    rw [PMF.bind_comm]; arg 2; ext hPk; rw [PMF.bind_comm]
  rfl

/-- Factor `honestFullDist` into `honestCtxNoKdfDist` and uniform `hKdf`. -/
theorem honestFullDist_eq_ctxNoKdf_bind (cfg : HonestQromConfig T M m) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    honestFullDist cfg = (honestCtxNoKdfDist cfg).bind fun ctx =>
      (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
        (ctx.withKdf hKdf, ctx.hCt, ctx.hPk, ctx.hFO) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  unfold honestFullDist honestSampleDist honestCtxNoKdfDist
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (cfg.secretDist.bind ·) (funext fun s =>
    congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
      congrArg ((uniform T.Msg).bind ·) (funext fun mStar =>
        congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits =>
          congrArg ((uniform (BitVec m)).bind ·) (funext fun ssBits =>
            congrArg ((uniform (BitVec m)).bind ·) (funext fun kBits =>
              congrArg ((uniform (T.Seed × T.Div → BitVec m)).bind ·) (funext fun hDiv =>
                congrArg ((uniform (T.Msg × T.CtHash → BitVec m)).bind ·) (funext fun hSs =>
                  congrArg ((uniform (T.Seed × T.CtHash → BitVec m)).bind ·) (funext fun hFb => ?_)))))))))
  conv_lhs =>
    rw [PMF.bind_comm]; arg 2; ext hCt; rw [PMF.bind_comm]; arg 2; ext hPk
    rw [PMF.bind_comm]
  rfl

/-- Factor `honestFullDist` into `honestCtxNoSsKdfDist`, `uniform T.SharedSecret`, and uniform `hKdf`. -/
theorem honestFullDist_eq_ctxNoSsKdf_bind (cfg : HonestQromConfig T M m) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    letI : Nonempty T.SharedSecret := T.nonemptySharedSecret
    honestFullDist cfg = (honestCtxNoSsKdfDist cfg).bind fun ctx =>
      (uniform T.SharedSecret).bind fun ss =>
        (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
          (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf, ctx.hCt, ctx.hPk, ctx.hFO) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  unfold honestFullDist honestSampleDist honestCtxNoSsKdfDist
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (cfg.secretDist.bind ·) (funext fun s =>
    congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
      congrArg ((uniform T.Msg).bind ·) (funext fun mStar =>
        congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits => ?_))))
  rw [uniform_bitVec_bind_equiv cfg.codec.toSharedSecretEquiv]
  -- Move `ss` right past `kBits, hDiv, hSs, hFb, hKdf, hCt, hPk, hFO`? No, move `kBits..hFb` left, then `hCt..hFO` left.
  conv_lhs =>
    rw [PMF.bind_comm]; arg 2; ext kBits; rw [PMF.bind_comm]; arg 2; ext hDiv
    rw [PMF.bind_comm]; arg 2; ext hSs; rw [PMF.bind_comm]; arg 2; ext hFb
  refine congrArg ((uniform (BitVec m)).bind ·) (funext fun kBits =>
    congrArg ((uniform (T.Seed × T.Div → BitVec m)).bind ·) (funext fun hDiv =>
      congrArg ((uniform (T.Msg × T.CtHash → BitVec m)).bind ·) (funext fun hSs =>
        congrArg ((uniform (T.Seed × T.CtHash → BitVec m)).bind ·) (funext fun hFb => ?_))))
  -- LHS is `ss, hKdf, hCt, hPk, hFO`; RHS is `hCt, hPk, hFO, ss, hKdf`
  conv_lhs =>
    arg 2; ext ss; rw [PMF.bind_comm]; arg 2; ext hCt; rw [PMF.bind_comm]
    arg 2; ext hPk; rw [PMF.bind_comm]
  conv_lhs =>
    rw [PMF.bind_comm]; arg 2; ext hCt; rw [PMF.bind_comm]
    arg 2; ext hPk; rw [PMF.bind_comm]
  rfl

/-- `PMF` Bernoulli expectation identity for `honestFullAvg` factored over any `PMF.bind`. -/
theorem honestFullAvg_eq_bind_bernoulli {Ctx : Type*} (cfg : HonestQromConfig T M m)
    (F : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) →
      (T.Msg × T.PkHash → BitVec m) → ℝ)
    (hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1)
    (μ : PMF Ctx)
    (g : Ctx → PMF (HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) ×
      (T.Msg × T.PkHash → BitVec m)))
    (hdist : honestFullDist cfg = μ.bind g) :
    honestFullAvg cfg F =
      ∑' c : Ctx, (μ c).toReal *
        (((g c).bind fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal := by
  rw [honestFullAvg_eq_tsum cfg F hF]
  have h1 : ((honestFullDist cfg).bind fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true =
    (μ.bind fun c => (g c).bind fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true := by
    rw [hdist, PMF.bind_bind]
  have hl : ∑' p, (honestFullDist cfg p).toReal * F p.1 p.2.1 p.2.2.1 p.2.2.2 =
      (((honestFullDist cfg).bind fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
        (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    exact tsum_congr fun p => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
  rw [hl, h1, PMF.bind_apply, ENNReal.tsum_toReal_eq fun c => ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ c))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  exact tsum_congr fun c => ENNReal.toReal_mul

/-- `honestFullAvg` of two `[0, 1]`-valued functions bounded pointwise in difference by `B`
differs by at most `B`. -/
theorem abs_honestFullAvg_sub_le (cfg : HonestQromConfig T M m)
    (F G : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) →
      (T.Msg × T.PkHash → BitVec m) → ℝ) (B : ℝ)
    (hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1)
    (hG : ∀ smp hCt hPk hFO, 0 ≤ G smp hCt hPk hFO ∧ G smp hCt hPk hFO ≤ 1)
    (hdiff : ∀ smp, |avgCtPkFo (F smp) - avgCtPkFo (G smp)| ≤ B) :
    |honestFullAvg cfg F - honestFullAvg cfg G| ≤ B :=
  abs_pmf_tsum_sub_le (honestSampleDist cfg) _ _ B
    (fun smp => avgCtPkFo_mem_Icc _ (hF smp))
    (fun smp => avgCtPkFo_mem_Icc _ (hG smp)) hdiff

/-- `honestFullAvg` of a `[0, 1]`-valued function lies in `[0, 1]`. -/
theorem honestFullAvg_mem_Icc (cfg : HonestQromConfig T M m)
    (F : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) →
      (T.Msg × T.PkHash → BitVec m) → ℝ)
    (hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1) :
    0 ≤ honestFullAvg cfg F ∧ honestFullAvg cfg F ≤ 1 := by
  have h1 : ∀ smp, 0 ≤ avgCtPkFo (F smp) ∧ avgCtPkFo (F smp) ≤ 1 :=
    fun smp => avgCtPkFo_mem_Icc _ (hF smp)
  have hsum : Summable fun smp => (honestSampleDist cfg smp).toReal * avgCtPkFo (F smp) :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun smp => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (h1 smp).2)
          (honestSampleDist cfg smp)).trans_eq (honestSampleDist cfg).tsum_coe)).congr
      fun smp => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h1 smp).1]
  have hP1 : ∑' smp, (honestSampleDist cfg smp).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun smp => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((honestSampleDist cfg).coe_le_one smp), (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
  exact ⟨tsum_nonneg fun smp => mul_nonneg ENNReal.toReal_nonneg (h1 smp).1,
    (hsum.tsum_le_tsum (fun smp => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 smp).2)
      (ENNReal.summable_toReal (by rw [(honestSampleDist cfg).tsum_coe]; exact ENNReal.one_ne_top))).trans_eq
      hP1⟩

end FullAvgHelpers

end Xiphos.QROM
