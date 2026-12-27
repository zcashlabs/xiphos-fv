module

public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random

@[expose] public section

/-!
# Security model for diversified Xiphos and Berik U-12 decryption

This module defines the random-oracle interface, abstract cryptographic algorithms, game states,
and the `O_Dec^{U12}` decryption oracle for the `M`-diversifier IND-CCA2 + U-12 security analysis
of Xiphos (`docs/draft-str4d-xiphos.md` and `ref/xiphos-zcash-prototype/FINDINGS.md`, U-12).

## What is here

* `XiphosOracleId` and `xiphosOracleSpec`: the seven domain-separated random oracles
  (`H_div`, `H_ct`, `H_ss`, `H_fb`, `H_pk`, `H_FO`, `H_KDF`) indexed over `XiphosOracleId`,
  together with `DecidableEq`, `Fintype`, and `Nonempty` instances required by
  `Xiphos.Oracle.MultiOracleComp.runRandom`.
* `XiphosTypes` and `XiphosAlg`: finite type parameters and deterministic cryptographic primitives
  (public-key derivation, Kopis PKE encryption/decryption, classical key agreement, AEAD, and
  U-12 Stage-2 note validation).
* `U12Outcome`, `DecapQuery`, `PublicView`, `Game0State`, and `Game1State`: the 3-outcome U-12
  observable (`botStage1 | botStage2 | note`), the challenge tuple `(epk*, C_enc*, ct_X*)`, and the
  adversary's public view — which explicitly includes the classical incoming viewing key `ivk_c`
  to model post-quantum ECDLP compromise where classical key agreement provides zero secrecy.
* `decapU12With`, `decapU12Oracle`, `decapU12Comp`, and `decapU12Game0Comp`: the `O_Dec^{U12}`
  decryption oracle both on fixed tables and as an explicit `MultiOracleComp`.
* `CcaAdversary` and `CcaQueryBound`: adaptive adversaries making interleaved random-oracle and
  `O_Dec^{U12}` decryption queries under explicit per-oracle and decryption query budgets.
-/

namespace Xiphos.Security

open Xiphos.Oracle

/-! ## Random-oracle family -/

/-- The seven domain-separated random oracles used by Xiphos and hybrid Zcash note encryption. -/
inductive XiphosOracleId where
  /-- Matrix-seed diversification (`DOMSEP_DIVERSIFY = 0x51`): `(mat_seed, d) ↦ rho_d`. -/
  | H_div
  /-- Ciphertext hashing (`DOMSEP_CTHASH = 0x52`): `ct_X ↦ cth`. -/
  | H_ct
  /-- Provisional shared-secret derivation (`DOMSEP_SHAREDSECRET = 0x53`): `(m, cth) ↦ ss_X`. -/
  | H_ss
  /-- Fallback matrix-seed derivation (`DOMSEP_FALLBACK = 0x54`): `(z, cth) ↦ dummy_mat_seed`. -/
  | H_fb
  /-- Public-key hashing (`DOMSEP_PKHASH`): `pk_d ↦ pkh_d`. -/
  | H_pk
  /-- Fujisaki–Okamoto encryption randomness (`DOMSEP_FO`): `(m, pkh_d) ↦ r`. -/
  | H_FO
  /-- Hybrid note KDF (`KDF^{XOrchard}` / `KDF^{XSapling}`): `(ecdh_ss, epk, ss_X) ↦ K^enc`. -/
  | H_KDF
  deriving DecidableEq, Repr

instance : Fintype XiphosOracleId where
  elems := { .H_div, .H_ct, .H_ss, .H_fb, .H_pk, .H_FO, .H_KDF }
  complete := fun x => by cases x <;> simp

/-- `XiphosOracleId` has exactly seven domain-separated oracles. -/
theorem XiphosOracleId.card_eq : Fintype.card XiphosOracleId = 7 := by
  decide

/-! ## Finite type bundle and oracle specification -/

/-- Finite type parameters for a Xiphos + hybrid note encryption instantiation, bundled with the
decidability, finiteness, and nonemptiness instances needed by computable reductions and random
oracle probability bounds. -/
structure XiphosTypes where
  /-- Seed space (`mat_seed`, `z`, `rho_d`, `dummy_mat_seed`, 32 bytes in Xiphos). -/
  Seed : Type
  /-- Diversifier space (`d`, 11 bytes in Zcash). -/
  Div : Type
  /-- Encapsulation randomness / PKE message space (`m`, 32 bytes in Xiphos). -/
  Msg : Type
  /-- Ciphertext hash space (`cth`, 32 bytes in Xiphos). -/
  CtHash : Type
  /-- Public-key hash space (`pkh_d`, 32 bytes in Xiphos). -/
  PkHash : Type
  /-- Xiphos provisional shared-secret space (`ss_X`, 32 bytes in Xiphos). -/
  SharedSecret : Type
  /-- Fujisaki–Okamoto PKE encryption randomness space (`r`, 32 bytes in Xiphos). -/
  FoRand : Type
  /-- Diversified Xiphos public key space (`pk_d`). -/
  Pk : Type
  /-- Xiphos KEM ciphertext space (`ct_X`). -/
  Ct : Type
  /-- Classical incoming viewing key space (`ivk_c`). -/
  ClassicalIvk : Type
  /-- Classical ECDH shared-secret space (`sharedSecret`). -/
  ClassicalSS : Type
  /-- Classical ephemeral public key encoding space (`ephemeralKey`). -/
  Epk : Type
  /-- Enclosing AEAD symmetric key space (`K^enc`, 32 bytes). -/
  AeadKey : Type
  /-- Enclosing AEAD ciphertext space (`C^enc`). -/
  AeadCt : Type
  /-- Decrypted note plaintext space (`P^enc`). -/
  Plaintext : Type
  /-- Validated note output space returned after U-12 Stage 2. -/
  Note : Type
  /-- Shared Xiphos secret vector space (`s : VecR13`). -/
  SecretVec : Type
  decEqSeed : DecidableEq Seed
  decEqDiv : DecidableEq Div
  decEqMsg : DecidableEq Msg
  decEqCtHash : DecidableEq CtHash
  decEqPkHash : DecidableEq PkHash
  decEqSharedSecret : DecidableEq SharedSecret
  decEqFoRand : DecidableEq FoRand
  decEqPk : DecidableEq Pk
  decEqCt : DecidableEq Ct
  decEqClassicalSS : DecidableEq ClassicalSS
  decEqEpk : DecidableEq Epk
  decEqAeadKey : DecidableEq AeadKey
  decEqAeadCt : DecidableEq AeadCt
  decEqNote : DecidableEq Note
  fintypeSeed : Fintype Seed
  fintypeMsg : Fintype Msg
  fintypeCtHash : Fintype CtHash
  fintypePkHash : Fintype PkHash
  fintypeSharedSecret : Fintype SharedSecret
  fintypeFoRand : Fintype FoRand
  fintypeAeadKey : Fintype AeadKey
  nonemptySeed : Nonempty Seed
  nonemptyMsg : Nonempty Msg
  nonemptyCtHash : Nonempty CtHash
  nonemptyPkHash : Nonempty PkHash
  nonemptySharedSecret : Nonempty SharedSecret
  nonemptyFoRand : Nonempty FoRand
  nonemptyAeadKey : Nonempty AeadKey

section TypeInstances

variable {T : XiphosTypes}

instance : DecidableEq T.Seed := T.decEqSeed
instance : DecidableEq T.Div := T.decEqDiv
instance : DecidableEq T.Msg := T.decEqMsg
instance : DecidableEq T.CtHash := T.decEqCtHash
instance : DecidableEq T.PkHash := T.decEqPkHash
instance : DecidableEq T.SharedSecret := T.decEqSharedSecret
instance : DecidableEq T.FoRand := T.decEqFoRand
instance : DecidableEq T.Pk := T.decEqPk
instance : DecidableEq T.Ct := T.decEqCt
instance : DecidableEq T.ClassicalSS := T.decEqClassicalSS
instance : DecidableEq T.Epk := T.decEqEpk
instance : DecidableEq T.AeadKey := T.decEqAeadKey
instance : DecidableEq T.AeadCt := T.decEqAeadCt
instance : DecidableEq T.Note := T.decEqNote

instance : Fintype T.Seed := T.fintypeSeed
instance : Fintype T.Msg := T.fintypeMsg
instance : Fintype T.CtHash := T.fintypeCtHash
instance : Fintype T.PkHash := T.fintypePkHash
instance : Fintype T.SharedSecret := T.fintypeSharedSecret
instance : Fintype T.FoRand := T.fintypeFoRand
instance : Fintype T.AeadKey := T.fintypeAeadKey

instance : Nonempty T.Seed := T.nonemptySeed
instance : Nonempty T.Msg := T.nonemptyMsg
instance : Nonempty T.CtHash := T.nonemptyCtHash
instance : Nonempty T.PkHash := T.nonemptyPkHash
instance : Nonempty T.SharedSecret := T.nonemptySharedSecret
instance : Nonempty T.FoRand := T.nonemptyFoRand
instance : Nonempty T.AeadKey := T.nonemptyAeadKey

end TypeInstances

/-- The indexed random-oracle specification for Xiphos and hybrid Zcash note encryption. -/
abbrev xiphosOracleSpec (T : XiphosTypes) : OracleSpec XiphosOracleId where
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

instance (T : XiphosTypes) : ∀ i : XiphosOracleId, DecidableEq ((xiphosOracleSpec T).domain i)
  | .H_div => inferInstance
  | .H_ct => T.decEqCt
  | .H_ss => inferInstance
  | .H_fb => inferInstance
  | .H_pk => T.decEqPk
  | .H_FO => inferInstance
  | .H_KDF => inferInstance

instance (T : XiphosTypes) : ∀ i : XiphosOracleId, DecidableEq ((xiphosOracleSpec T).range i)
  | .H_div => T.decEqSeed
  | .H_ct => T.decEqCtHash
  | .H_ss => T.decEqSharedSecret
  | .H_fb => T.decEqSeed
  | .H_pk => T.decEqPkHash
  | .H_FO => T.decEqFoRand
  | .H_KDF => T.decEqAeadKey

instance (T : XiphosTypes) : ∀ i : XiphosOracleId, Fintype ((xiphosOracleSpec T).range i)
  | .H_div => T.fintypeSeed
  | .H_ct => T.fintypeCtHash
  | .H_ss => T.fintypeSharedSecret
  | .H_fb => T.fintypeSeed
  | .H_pk => T.fintypePkHash
  | .H_FO => T.fintypeFoRand
  | .H_KDF => T.fintypeAeadKey

instance (T : XiphosTypes) : ∀ i : XiphosOracleId, Nonempty ((xiphosOracleSpec T).range i)
  | .H_div => T.nonemptySeed
  | .H_ct => T.nonemptyCtHash
  | .H_ss => T.nonemptySharedSecret
  | .H_fb => T.nonemptySeed
  | .H_pk => T.nonemptyPkHash
  | .H_FO => T.nonemptyFoRand
  | .H_KDF => T.nonemptyAeadKey

/-! ## Deterministic cryptographic algorithms -/

/-- Deterministic non-ROM operations of Xiphos and hybrid note decryption. -/
structure XiphosAlg (T : XiphosTypes) where
  /-- Derive a diversified public key `pk_d = serialize_vec(10, CompressToR10(A_dᵀ s)) || rho_d`
  from the shared secret vector `s` and diversified matrix seed `rho_d`. -/
  derivePk : T.SecretVec → T.Seed → T.Pk
  /-- Extract the embedded matrix seed `rho_d` from a diversified public key `pk_d`. -/
  pkSeed : T.Pk → T.Seed
  /-- `derivePk` embeds its matrix seed `rho_d` verbatim into `pk_d`. -/
  pkSeed_derivePk : ∀ s rho, pkSeed (derivePk s rho) = rho
  /-- Kopis deterministic PKE encryption `PkeEncrypt(r, pk, m)`. -/
  pkeEncrypt : T.FoRand → T.Pk → T.Msg → T.Ct
  /-- Kopis deterministic PKE decryption `PkeDecrypt(s, ct)`. -/
  pkeDecrypt : T.SecretVec → T.Ct → T.Msg
  /-- Classical key agreement `KA.Agree(ivk_c, epk)`. -/
  kaAgree : T.ClassicalIvk → T.Epk → T.ClassicalSS
  /-- Enclosing authenticated encryption `Sym.Encrypt(K^enc, P^enc)`. -/
  aeadEncrypt : T.AeadKey → T.Plaintext → T.AeadCt
  /-- Enclosing authenticated decryption `Sym.Decrypt(K^enc, C^enc)`. -/
  aeadDecrypt : T.AeadKey → T.AeadCt → Option T.Plaintext
  /-- Read the diversifier `d` from a Stage-1 decrypted note plaintext. -/
  extractDiv : T.Plaintext → T.Div
  /-- U-12 Stage-2 note validation (lead byte, ephemeral key check, note commitment check),
  depending only on classical `ivk_c`, `epk`, and plaintext — never on the Xiphos secret `s`. -/
  checkNote : T.ClassicalIvk → T.Epk → T.Plaintext → Option T.Note
  /-- Fixed all-zero diversifier used on the fallback re-encryption path. -/
  zeroDiv : T.Div

/-! ## U-12 observable, queries, and game states -/

/-- The 3-outcome observable of Berik U-12 deferred-check decryption (`O_Dec^{U12}`). Distinguishing
`botStage1` from `botStage2` models non-constant-time Stage-2 note checks running after Xiphos
validation accepts. -/
inductive U12Outcome (α : Type) where
  /-- Rejected in Stage 1 (AEAD tag check or Xiphos FO re-encryption failed). -/
  | botStage1
  /-- Passed Stage 1 (AEAD and Xiphos FO validation accepted), then rejected in Stage 2 note
  checks. -/
  | botStage2
  /-- Passed both Stage 1 and Stage 2, releasing the validated note. -/
  | note (val : α)
  deriving DecidableEq, Repr

/-- Erase the Stage-1 / Stage-2 rejection distinction to obtain the standard decryption result. -/
def U12Outcome.toOption {α : Type} : U12Outcome α → Option α
  | .botStage1 => none
  | .botStage2 => none
  | .note val => some val

/-- A hybrid note ciphertext tuple `(epk, C_enc, ct_X)`, used both for `O_Dec^{U12}` decryption
queries and for the IND-CCA2 challenge `(epk*, C_enc*, ct_X*)`. -/
structure DecapQuery (T : XiphosTypes) where
  /-- Classical ephemeral public key encoding `epk`. -/
  epk : T.Epk
  /-- Enclosing AEAD ciphertext `C_enc`. -/
  aeadCt : T.AeadCt
  /-- Xiphos KEM ciphertext `ct_X`. -/
  ctX : T.Ct

instance (T : XiphosTypes) : DecidableEq (DecapQuery T) := fun a b =>
  match a, b with
  | ⟨e₁, c₁, x₁⟩, ⟨e₂, c₂, x₂⟩ =>
    if h1 : e₁ = e₂ then
      if h2 : c₁ = c₂ then
        if h3 : x₁ = x₂ then
          isTrue (by subst h1; subst h2; subst h3; rfl)
        else isFalse fun h => h3 (by cases h; rfl)
      else isFalse fun h => h2 (by cases h; rfl)
    else isFalse fun h => h1 (by cases h; rfl)

/-- Public inputs handed to the `M`-diversifier IND-CCA2 + U-12 adversary. Explicitly includes
the classical incoming viewing key `ivk_c` so the model assumes full post-quantum ECDLP
compromise. -/
structure PublicView (T : XiphosTypes) (M : ℕ) where
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- The `M` diversified Xiphos public keys `pk_{d_0}, ..., pk_{d_{M-1}}`. -/
  pubKeys : Fin M → T.Pk
  /-- Classical incoming viewing key `ivk_c`, explicitly exposed to the adversary. -/
  ivkC : T.ClassicalIvk
  /-- The challenge hybrid ciphertext `(epk*, C_enc*, ct_X*)`. -/
  challenge : DecapQuery T

/-- Full state of **Game 0** (real `M`-diversifier Xiphos IND-CCA2 + U-12 game), where diversified
matrix seeds are derived via `H_div(mat_seed, d)` and fallback seeds via `H_fb(z, cth)`. -/
structure Game0State (T : XiphosTypes) (M : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Secret root matrix seed `mat_seed`. -/
  matSeed : T.Seed
  /-- Secret implicit-rejection seed `z`. -/
  fallbackSecret : T.Seed
  /-- Classical incoming viewing key `ivk_c` (also given to the adversary in `PublicView`). -/
  ivkC : T.ClassicalIvk
  /-- The `M` diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- Index of the challenge diversifier `d*`. -/
  challengeIdx : Fin M
  /-- Challenge encapsulation randomness `m*`. -/
  challengeMsg : T.Msg
  /-- Challenge plaintext selection bit `b`. -/
  challengeBit : Bool
  /-- Challenge hybrid ciphertext `(epk*, C_enc*, ct_X*)`. -/
  challenge : DecapQuery T

/-- Extract the adversary's public view from a Game 0 state and oracle tables `O`. -/
def Game0State.publicView {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (O : (xiphosOracleSpec T).Tables) (st : Game0State T M) : PublicView T M where
  diversifiers := st.diversifiers
  pubKeys := fun j => alg.derivePk st.secretVec (O .H_div (st.matSeed, st.diversifiers j))
  ivkC := st.ivkC
  challenge := st.challenge

/-- Full state of **Game 1**, after replacing `H_div(mat_seed, ·)` and `H_fb(z, ·)` with
independent uniform seed tables `rhoIndep` and `fbIndep`. -/
structure Game1State (T : XiphosTypes) (M : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Independent uniform diversified matrix seeds `rho_d` decoupled from `H_div`. -/
  rhoIndep : T.Div → T.Seed
  /-- Independent uniform fallback matrix seeds decoupled from `H_fb`. -/
  fbIndep : T.CtHash → T.Seed
  /-- Classical incoming viewing key `ivk_c` (also given to the adversary in `PublicView`). -/
  ivkC : T.ClassicalIvk
  /-- The `M` diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- Index of the challenge diversifier `d*`. -/
  challengeIdx : Fin M
  /-- Challenge encapsulation randomness `m*`. -/
  challengeMsg : T.Msg
  /-- Challenge plaintext selection bit `b`. -/
  challengeBit : Bool
  /-- Challenge hybrid ciphertext `(epk*, C_enc*, ct_X*)`. -/
  challenge : DecapQuery T

/-- Extract the adversary's public view from a Game 1 state. -/
def Game1State.publicView {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (st : Game1State T M) : PublicView T M where
  diversifiers := st.diversifiers
  pubKeys := fun j => alg.derivePk st.secretVec (st.rhoIndep (st.diversifiers j))
  ivkC := st.ivkC
  challenge := st.challenge

/-! ## The `O_Dec^{U12}` decryption oracle -/

/-- Evaluate `O_Dec^{U12}` on fixed oracle tables `O`, parameterized by the diversified matrix-seed
map `rhoOf : T.Div → T.Seed` (`fun d => O .H_div (matSeed, d)` in Game 0; `rhoIndep` in Game 1).
Returns `botStage1` if Stage-1 AEAD decryption or Xiphos FO re-encryption fails, and otherwise runs
Stage-2 `checkNote` to return `botStage2` or `note val`. -/
def decapU12With {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T) : U12Outcome T.Note :=
  let m := alg.pkeDecrypt s q.ctX
  let cth := O .H_ct q.ctX
  let ssX := O .H_ss (m, cth)
  let ecdhSS := alg.kaAgree ivkC q.epk
  let kEnc := O .H_KDF (ecdhSS, q.epk, ssX)
  match alg.aeadDecrypt kEnc q.aeadCt with
  | none => .botStage1
  | some pt =>
    let d := alg.extractDiv pt
    let pkD := alg.derivePk s (rhoOf d)
    let pkhD := O .H_pk pkD
    let rPrime := O .H_FO (m, pkhD)
    let ctPrime := alg.pkeEncrypt rPrime pkD m
    if q.ctX = ctPrime then
      match alg.checkNote ivkC q.epk pt with
      | none => .botStage2
      | some n => .note n
    else
      .botStage1

/-- Guarded `O_Dec^{U12}` oracle answering all queries `q ≠ challenge` via `decapU12With` and
rejecting the challenge tuple itself with `botStage1`. -/
def decapU12Oracle {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T) : U12Outcome T.Note :=
  if q = challenge then .botStage1 else decapU12With alg s rhoOf ivkC O q

/-- Game 1 `O_Dec^{U12}` decryption computation as a `MultiOracleComp`, making explicit queries to
`H_ct`, `H_ss`, `H_KDF`, and (upon Stage-1 AEAD success) `H_pk` and `H_FO`. -/
def decapU12Comp {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (rhoIndep : T.Div → T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
  let m := alg.pkeDecrypt s q.ctX
  let ecdhSS := alg.kaAgree ivkC q.epk
  .query .H_ct q.ctX fun cth =>
  .query .H_ss (m, cth) fun ssX =>
  .query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
  match alg.aeadDecrypt kEnc q.aeadCt with
  | none => .pure .botStage1
  | some pt =>
    let d := alg.extractDiv pt
    let pkD := alg.derivePk s (rhoIndep d)
    .query .H_pk pkD fun pkhD =>
    .query .H_FO (m, pkhD) fun rPrime =>
    let ctPrime := alg.pkeEncrypt rPrime pkD m
    if q.ctX = ctPrime then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure .botStage2
      | some n => .pure (.note n)
    else
      .pure .botStage1

/-- Running `decapU12Comp` against fixed oracle tables `O` equals `decapU12With`. -/
theorem decapU12Comp_runTables {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (rhoIndep : T.Div → T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T)
    (O : (xiphosOracleSpec T).Tables) :
    (decapU12Comp alg s rhoIndep ivkC q).runTables O =
      decapU12With alg s rhoIndep ivkC O q := by
  simp only [decapU12Comp, decapU12With, MultiOracleComp.runTables]
  cases alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk,
      O .H_ss (alg.pkeDecrypt s q.ctX, O .H_ct q.ctX))) q.aeadCt with
  | none => rfl
  | some pt =>
    simp only [MultiOracleComp.runTables]
    split_ifs <;> [cases alg.checkNote ivkC q.epk pt <;> rfl; rfl]

/-- Full Game 0 `O_Dec^{U12}` computation as a `MultiOracleComp`, mirroring the constant-time
fallback structure of `XiphosDecap` (`docs/draft-str4d-xiphos.md`): `H_fb(z, cth)`, `H_div`,
`H_pk`, and `H_FO` are always queried on both AEAD success and failure paths, while AEAD failure
always outputs `botStage1`. -/
def decapU12Game0Comp {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
  let m := alg.pkeDecrypt s q.ctX
  let ecdhSS := alg.kaAgree ivkC q.epk
  .query .H_ct q.ctX fun cth =>
  .query .H_ss (m, cth) fun ssX =>
  .query .H_fb (z, cth) fun dummyMatSeed =>
  .query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
  let pt? := alg.aeadDecrypt kEnc q.aeadCt
  let (selMatSeed, selD) := match pt? with
    | some pt => (matSeed, alg.extractDiv pt)
    | none => (dummyMatSeed, alg.zeroDiv)
  .query .H_div (selMatSeed, selD) fun rhoD =>
  let pkD := alg.derivePk s rhoD
  .query .H_pk pkD fun pkhD =>
  .query .H_FO (m, pkhD) fun rPrime =>
  let ctPrime := alg.pkeEncrypt rPrime pkD m
  match pt? with
  | none => .pure .botStage1
  | some pt =>
    if q.ctX = ctPrime then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure .botStage2
      | some n => .pure (.note n)
    else
      .pure .botStage1

/-- Running `decapU12Game0Comp` against fixed oracle tables `O` equals `decapU12With` with
`rhoOf := fun d => O .H_div (matSeed, d)`. -/
theorem decapU12Game0Comp_runTables {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T)
    (O : (xiphosOracleSpec T).Tables) :
    (decapU12Game0Comp alg s matSeed z ivkC q).runTables O =
      decapU12With alg s (fun d => O .H_div (matSeed, d)) ivkC O q := by
  simp only [decapU12Game0Comp, decapU12With, MultiOracleComp.runTables]
  cases alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk,
      O .H_ss (alg.pkeDecrypt s q.ctX, O .H_ct q.ctX))) q.aeadCt with
  | none => rfl
  | some pt =>
    dsimp only
    split_ifs <;> [cases alg.checkNote ivkC q.epk pt <;> rfl; rfl]

/-! ## Adaptive IND-CCA2 + U-12 adversaries -/

/-- An adaptive adversary with direct access to the random oracles `xiphosOracleSpec T` and to the
3-outcome `O_Dec^{U12}` decryption oracle. -/
inductive CcaAdversary (T : XiphosTypes) (α : Type) where
  /-- Terminate and return a final output. -/
  | pure (a : α)
  /-- Query random oracle `i` directly at point `t`. -/
  | roQuery (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
      (k : (xiphosOracleSpec T).range i → CcaAdversary T α)
  /-- Query the `O_Dec^{U12}` decryption oracle at `q`. -/
  | decQuery (q : DecapQuery T) (k : U12Outcome T.Note → CcaAdversary T α)

/-- Query budget for an adaptive `CcaAdversary`: at most `qRO i` direct queries to random oracle `i`
and at most `qD` queries to `O_Dec^{U12}`, on every execution path. -/
inductive CcaQueryBound {T : XiphosTypes} {α : Type} :
    CcaAdversary T α → (XiphosOracleId → ℕ) → ℕ → Prop
  | pure (a : α) (qRO : XiphosOracleId → ℕ) (qD : ℕ) :
      CcaQueryBound (.pure a) qRO qD
  | roQuery {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
      {k : (xiphosOracleSpec T).range i → CcaAdversary T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ r, CcaQueryBound (k r) qRO qD) :
      CcaQueryBound (.roQuery i t k) (Function.update qRO i (qRO i + 1)) qD
  | decQuery {q : DecapQuery T} {k : U12Outcome T.Note → CcaAdversary T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ out, CcaQueryBound (k out) qRO qD) :
      CcaQueryBound (.decQuery q k) qRO (qD + 1)

/-- Monotonicity of `CcaQueryBound`: an adversary within budget `(qRO, qD)` is within any larger
budget `(qRO', qD')`. -/
theorem CcaQueryBound.mono {T : XiphosTypes} {α : Type} {A : CcaAdversary T α}
    {qRO qRO' : XiphosOracleId → ℕ} {qD qD' : ℕ}
    (h : CcaQueryBound A qRO qD) (hRO : ∀ j, qRO j ≤ qRO' j) (hD : qD ≤ qD') :
    CcaQueryBound A qRO' qD' := by
  induction h generalizing qRO' qD' with
  | pure a _ _ => exact .pure a qRO' qD'
  | @roQuery i t k qRO qD _ ih =>
    have hi := hRO i
    rw [Function.update_self] at hi
    have hrest (j : XiphosOracleId) : qRO j ≤ Function.update qRO' i (qRO' i - 1) j := by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; omega
      · have hj' := hRO j
        rw [Function.update_of_ne hj] at hj'
        rwa [Function.update_of_ne hj]
    have hstep := CcaQueryBound.roQuery (t := t) fun r => ih r hrest hD
    rwa [Function.update_self, Function.update_idem, Nat.sub_add_cancel (by omega),
      Function.update_eq_self] at hstep
  | @decQuery q k qRO qD _ ih =>
    have hstep := CcaQueryBound.decQuery (q := q) fun out =>
      ih out hRO (show qD ≤ qD' - 1 by omega)
    rwa [Nat.sub_add_cancel (by omega)] at hstep

end Xiphos.Security
