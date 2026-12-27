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

/-! ## Shared `PMF`, query-log, and `runRandom` coupling lemmas -/

section SharedRunRandom

open scoped ENNReal

universe u

/-- Pointwise evaluation of `Xiphos.Oracle.uniform` on a finite nonempty type. -/
theorem uniform_apply' {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniform]

/-- Mapping a function over `PMF.pure`. -/
theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map, PMF.pure_bind]

/-- Mapping a constant function over any `PMF` produces `PMF.pure`. -/
theorem pmf_map_const {α β : Type*} (μ : PMF α) (c : β) : μ.map (fun _ => c) = PMF.pure c := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply]
  by_cases hy : y = c
  · subst hy; simp [μ.tsum_coe]
  · simp [hy]

/-- Expectation of a constant `c` under any `PMF` equals `c`. -/
theorem pmf_tsum_mul_const {α : Type*} (μ : PMF α) (c : ℝ≥0∞) : ∑' a, μ a * c = c := by
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- Every outer-measure value of a `PMF` is at most `1`. -/
theorem pmf_toOuterMeasure_le_one {β : Type*} (p : PMF β) (s : Set β) :
    p.toOuterMeasure s ≤ 1 :=
  (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le

/-- Outer measure of `{y | y.1 ∈ E}` equals the outer measure of `E` under `.map Prod.fst`. -/
theorem pmf_toOuterMeasure_fst_eq {α β : Type*} (p : PMF (α × β)) (E : Set α) :
    p.toOuterMeasure {y | y.1 ∈ E} = (p.map Prod.fst).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_map_apply]; rfl

/-- Outer measure of `{a | f a = true}` equals `(P.map f) true`. -/
theorem pmf_toOuterMeasure_eq_map_true {γ : Type*} (P : PMF γ) (f : γ → Bool) :
    P.toOuterMeasure {a | f a = true} = (P.map f) true := by
  have hmap := PMF.toOuterMeasure_map_apply f P ({true} : Set Bool)
  have hsing : (P.map f).toOuterMeasure ({true} : Set Bool) = (P.map f) true := by simp
  exact hmap.symm.trans hsing

/-- Union bound on `PMF.toOuterMeasure` for two events. -/
theorem pmf_toOuterMeasure_union_le {α : Type*} (P : PMF α) (S U : Set α) :
    P.toOuterMeasure (S ∪ U) ≤ P.toOuterMeasure S + P.toOuterMeasure U :=
  MeasureTheory.measure_union_le S U

/-- Bound a `uniform` bind by splitting on a bad set `B` (charging `1` on `B`). -/
theorem uniform_bind_split_le {α β : Type*} [Fintype α] [Nonempty α]
    (f : α → PMF β) (E : Set β) (B : Set α) {ε_bad ε_good : ℝ≥0∞}
    (hbad : (uniform α).toOuterMeasure B ≤ ε_bad)
    (hgood : ∀ a, a ∉ B → (f a).toOuterMeasure E ≤ ε_good) :
    ((uniform α).bind f).toOuterMeasure E ≤ ε_bad + ε_good := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, (uniform α) a * (f a).toOuterMeasure E
      ≤ ∑' a, (B.indicator (uniform α) a + (uniform α) a * ε_good) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ B
        · rw [Set.indicator_of_mem ha]
          refine le_add_right ?_
          simpa using mul_le_mul_right (pmf_toOuterMeasure_le_one (f a) E) ((uniform α) a)
        · rw [Set.indicator_of_notMem ha, zero_add]
          gcongr
          exact hgood a ha
    _ = (uniform α).toOuterMeasure B + ε_good := by
        rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, pmf_tsum_mul_const]
    _ ≤ ε_bad + ε_good := by gcongr

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)]

/-- `dlookup` skips a cons entry with a distinct key. -/
theorem dlookup_cons_ne' {a b : spec.Query} {v : spec.range b.1} {l : spec.Log}
    (h : a ≠ b) : (⟨b, v⟩ :: l).dlookup a = l.dlookup a := by
  simp [List.dlookup, h.symm]

/-- If `log.NodupKeys` and `⟨k, v⟩ ∈ log`, then `log.dlookup k = some v`. -/
theorem dlookup_of_mem_nodup {log : spec.Log} (hnodup : log.NodupKeys)
    {k : spec.Query} {v : spec.range k.1} (hmem : ⟨k, v⟩ ∈ log) :
    log.dlookup k = some v :=
  Option.mem_def.mp (List.mem_dlookup hnodup hmem)

omit [∀ i, DecidableEq (spec.domain i)] in
/-- Generic query-log cardinality bound: for any oracle `i` and projection `f : spec.domain i → β`,
at most `log.count i` distinct `β`-values appear among queries to `i` in `log`. -/
theorem ncard_log_proj_le {β : Type*} (log : spec.Log) (i : ι) (f : spec.domain i → β) :
    {b : β | ∃ t : spec.domain i, ⟨i, t⟩ ∈ log.keys ∧ f t = b}.ncard ≤ log.count i := by
  suffices h : {b : β | ∃ t : spec.domain i, ⟨i, t⟩ ∈ log.keys ∧ f t = b}.Finite ∧
      {b : β | ∃ t : spec.domain i, ⟨i, t⟩ ∈ log.keys ∧ f t = b}.ncard ≤ log.count i from h.2
  induction log with
  | nil => simp [OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    obtain ⟨hfin, hle⟩ := ih
    simp only [OracleSpec.Log.count, List.countP_cons, List.keys_cons, List.mem_cons]
    by_cases hj : j = i
    · subst hj
      simp only [decide_true, ↓reduceIte]
      have hsub : {b : β | ∃ t, ((⟨j, t⟩ : spec.Query) = ⟨j, x⟩ ∨ ⟨j, t⟩ ∈ log.keys) ∧ f t = b} ⊆
          insert (f x) {b : β | ∃ t, ⟨j, t⟩ ∈ log.keys ∧ f t = b} := by
        rintro b ⟨t, h | hm, hf⟩
        · cases h; subst hf; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨t, hm, hf⟩
      refine ⟨(hfin.insert (f x)).subset hsub, ?_⟩
      exact (Set.ncard_le_ncard hsub (hfin.insert (f x))).trans
        ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hle 1))
    · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hsub : {b : β | ∃ t, ((⟨i, t⟩ : spec.Query) = ⟨j, x⟩ ∨ ⟨i, t⟩ ∈ log.keys) ∧ f t = b} ⊆
          {b : β | ∃ t, ⟨i, t⟩ ∈ log.keys ∧ f t = b} := by
        rintro b ⟨t, h | hm, hf⟩
        · cases h; exact absurd rfl hj
        · exact ⟨t, hm, hf⟩
      exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hle⟩

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- Unfold `runRandom` on a cached query without unfolding the continuation. -/
theorem runRandom_query_some {α : Type u} {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {log : spec.Log} {r : spec.range i}
    (h : log.dlookup ⟨i, t⟩ = some r) :
    (MultiOracleComp.query i t k).runRandom log = (k r).runRandom log := by
  simp only [MultiOracleComp.runRandom, h]

/-- Unfold `runRandom` on an uncached query without unfolding the continuation. -/
theorem runRandom_query_none {α : Type u} {i : ι} {t : spec.domain i}
    {k : spec.range i → MultiOracleComp spec α} {log : spec.Log}
    (h : log.dlookup ⟨i, t⟩ = none) :
    (MultiOracleComp.query i t k).runRandom log =
      (uniform (spec.range i)).bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log) := by
  simp only [MultiOracleComp.runRandom, h]

/-- Every key already in `log` remains in the final log of any outcome in `(A.runRandom log).support`. -/
theorem runRandom_log_subset {α : Type u} {A : MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) : log ⊆ log' := by
  induction A generalizing log with
  | pure b =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact List.Subset.refl _
  | query i t k ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · exact ih _ h
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact (List.cons_subset.mp (ih r hr)).2

/-- A run with budget `q` increases `log.count j` by at most `q j` for every oracle `j`. -/
theorem runRandom_log_count_le {α : Type u} {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) (j : ι) :
    log'.count j ≤ log.count j + q j := by
  induction hq generalizing log with
  | pure b q =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact Nat.le_add_right _ _
  | @query i t k q _ ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · have hle := ih _ h
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; omega
      · rwa [Function.update_of_ne hj]
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hle := ih r hr
      simp only [OracleSpec.Log.count, List.countP_cons] at hle ⊢
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, decide_true, ↓reduceIte] at hle ⊢; omega
      · simp only [Function.update_of_ne hj, hj.symm, decide_false, Bool.false_eq_true,
          ↓reduceIte, add_zero] at hle ⊢
        exact hle

/-- Running `A >>= f` against random oracles equals running `A` first, then `f` from the resulting
log. -/
theorem runRandom_bind {α β : Type u} (A : MultiOracleComp spec α) (f : α → MultiOracleComp spec β)
    (log : spec.Log) :
    (A >>= f).runRandom log = (A.runRandom log).bind fun y => (f y.1).runRandom y.2 := by
  induction A generalizing log with
  | pure a => simp [MultiOracleComp.runRandom, Bind.bind, MultiOracleComp.bind]
  | query i t k ih =>
    simp only [Bind.bind, MultiOracleComp.bind, MultiOracleComp.runRandom]
    split
    · exact ih _ log
    · rw [PMF.bind_bind]
      exact congrArg _ (funext fun r => ih r _)

/-- Two logs with identical `dlookup` maps yield identical output distributions under `runRandom`. -/
theorem runRandom_fst_congr {α : Type u} (A : MultiOracleComp spec α) {log₁ log₂ : spec.Log}
    (h : ∀ x, log₁.dlookup x = log₂.dlookup x) :
    (A.runRandom log₁).map Prod.fst = (A.runRandom log₂).map Prod.fst := by
  induction A generalizing log₁ log₂ with
  | pure a => simp [MultiOracleComp.runRandom, pmf_map_pure]
  | query i t k ih =>
    simp only [MultiOracleComp.runRandom, h ⟨i, t⟩]
    cases log₂.dlookup ⟨i, t⟩ with
    | some r => exact ih r h
    | none =>
      simp only [PMF.map_bind]
      refine congrArg _ (funext fun r => ih r fun x => ?_)
      by_cases hx : x = ⟨i, t⟩
      · subst hx; simp
      · rw [dlookup_cons_ne' hx, dlookup_cons_ne' hx, h x]

/-- **Eager/lazy sampling invariance of `runRandom`.** Pre-sampling a fresh unqueried oracle entry
`(x, r)` with `r ← uniform` into `log` does not change the output distribution of `A.runRandom`. -/
theorem runRandom_fst_bind_fresh_eq {α : Type u} (A : MultiOracleComp spec α)
    {log : spec.Log} {x : spec.Query} (hnone : log.dlookup x = none) :
    ((uniform (spec.range x.1)).bind fun r => (A.runRandom (⟨x, r⟩ :: log)).map Prod.fst) =
      (A.runRandom log).map Prod.fst := by
  induction A generalizing log with
  | pure a =>
    simp only [MultiOracleComp.runRandom, pmf_map_pure]
    exact PMF.bind_const _ _
  | query i t k ih =>
    by_cases hxt : (⟨i, t⟩ : spec.Query) = x
    · subst hxt; simp only [MultiOracleComp.runRandom, hnone, List.dlookup_cons_eq, PMF.map_bind]
    · simp only [MultiOracleComp.runRandom]
      simp_rw [dlookup_cons_ne' hxt]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r' => exact ih r' hnone
      | none =>
        simp only [PMF.map_bind]
        have hswap (r : spec.range x.1) (r' : spec.range i) :
            ((k r').runRandom (⟨⟨i, t⟩, r'⟩ :: ⟨x, r⟩ :: log)).map Prod.fst =
              ((k r').runRandom (⟨x, r⟩ :: ⟨⟨i, t⟩, r'⟩ :: log)).map Prod.fst := by
          refine runRandom_fst_congr (k r') fun y => ?_
          by_cases hy1 : y = ⟨i, t⟩
          · subst hy1; rw [List.dlookup_cons_eq, dlookup_cons_ne' hxt, List.dlookup_cons_eq]
          · by_cases hy2 : y = x
            · subst hy2
              rw [dlookup_cons_ne' (Ne.symm hxt), List.dlookup_cons_eq, List.dlookup_cons_eq]
            · rw [dlookup_cons_ne' hy1, dlookup_cons_ne' hy2,
                dlookup_cons_ne' hy2, dlookup_cons_ne' hy1]
        simp_rw [hswap]
        rw [PMF.bind_comm]
        exact congrArg _ (funext fun r' => ih r' (by rw [dlookup_cons_ne' (Ne.symm hxt), hnone]))

/-- Running a prefix computation `B` whose return value is ignored before `A` does not change the
output distribution of `A` under `runRandom`. -/
theorem runRandom_bind_const_fst_eq {α β : Type u} (B : MultiOracleComp spec β)
    (A : MultiOracleComp spec α) (log : spec.Log) :
    ((B >>= fun _ => A).runRandom log).map Prod.fst = (A.runRandom log).map Prod.fst := by
  induction B generalizing log with
  | pure _ => rfl
  | query i t k ih =>
    simp only [Bind.bind, MultiOracleComp.bind, MultiOracleComp.runRandom]
    cases hlook : log.dlookup ⟨i, t⟩ with
    | some r => exact ih r log
    | none =>
      simp only [PMF.map_bind]
      have hfun : (fun r => PMF.map Prod.fst (((k r).bind fun _ => A).runRandom
            (⟨⟨i, t⟩, r⟩ :: log))) =
          (fun r => PMF.map Prod.fst (A.runRandom (⟨⟨i, t⟩, r⟩ :: log))) :=
        funext fun r => ih r _
      rw [hfun]
      exact runRandom_fst_bind_fresh_eq A hlook

/-- **Sequential coupling lemma for `runRandom` (both directions).** Replacing prefix `B` with
constant output `out₀` before running `K` changes the probability of any event `E` by at most
`(B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀}`. -/
theorem runRandom_bind_diff_le {α β : Type u} (B : MultiOracleComp spec β) (out₀ : β)
    (K : β → MultiOracleComp spec α) (log : spec.Log) (E : Set α) :
    ((B >>= K).runRandom log).toOuterMeasure {z | z.1 ∈ E} ≤
      ((K out₀).runRandom log).toOuterMeasure {z | z.1 ∈ E} +
        (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} ∧
    ((K out₀).runRandom log).toOuterMeasure {z | z.1 ∈ E} ≤
      ((B >>= K).runRandom log).toOuterMeasure {z | z.1 ∈ E} +
        (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
  have hconst : ((B >>= fun _ => K out₀).runRandom log).toOuterMeasure {z | z.1 ∈ E} =
      ((K out₀).runRandom log).toOuterMeasure {z | z.1 ∈ E} := by
    rw [pmf_toOuterMeasure_fst_eq, pmf_toOuterMeasure_fst_eq, runRandom_bind_const_fst_eq]
  have hpair (f g : β × spec.Log → ℝ≥0∞)
      (hfg : ∀ y, y.1 = out₀ → f y = g y) (hf1 : ∀ y, f y ≤ 1) :
      ∀ y, f y ≤ g y + {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y.1 = out₀
    · rw [hfg y hy]; exact le_add_right le_rfl
    · rw [Set.indicator_of_mem (show y ∈ {y : β × spec.Log | y.1 ≠ out₀} from hy)]
      exact (hf1 y).trans le_add_self
  have hind : ∑' y, (B.runRandom log) y *
      {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y =
      (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : y.1 ≠ out₀
    · simp [Set.indicator_of_mem (show y ∈ {y : β × spec.Log | y.1 ≠ out₀} from hy)]
    · simp [Set.indicator_of_notMem (show y ∉ {y : β × spec.Log | y.1 ≠ out₀} from hy)]
  have hdir (f g : β × spec.Log → ℝ≥0∞)
      (hfg : ∀ y, y.1 = out₀ → f y = g y) (hf1 : ∀ y, f y ≤ 1) :
      ∑' y, (B.runRandom log) y * f y ≤
        ∑' y, (B.runRandom log) y * g y + (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
    calc ∑' y, (B.runRandom log) y * f y
        ≤ ∑' y, (B.runRandom log) y *
            (g y + {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y) :=
          ENNReal.tsum_le_tsum fun y => mul_le_mul_right (hpair f g hfg hf1 y) _
      _ = ∑' y, (B.runRandom log) y * g y + (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
          simp_rw [mul_add, ENNReal.tsum_add, hind]
  constructor
  · rw [runRandom_bind, PMF.toOuterMeasure_bind_apply, ← hconst, runRandom_bind,
      PMF.toOuterMeasure_bind_apply]
    exact hdir _ _ (fun y hy => by rw [hy]) (fun _ => pmf_toOuterMeasure_le_one _ _)
  · rw [← hconst, runRandom_bind, PMF.toOuterMeasure_bind_apply, runRandom_bind,
      PMF.toOuterMeasure_bind_apply]
    exact hdir _ _ (fun y hy => by rw [hy]) (fun _ => pmf_toOuterMeasure_le_one _ _)

/-- **Unified identical-until-bad coupling for `runRandom` (both directions).** If `log₀` and `log₁`
agree on every query outside `K`, then for any event `E` on outputs, the probabilities of `E` under
`A.runRandom log₀` and `A.runRandom log₁` differ by at most the probability that `A.runRandom log₁`
queries some key in `K`. -/
theorem runRandom_identical_until_bad_le {α : Type u} {A : MultiOracleComp spec α}
    {K : Set spec.Query} {log₀ log₁ : spec.Log}
    (hagree : ∀ x, x ∉ K → log₀.dlookup x = log₁.dlookup x) (E : Set α) :
    (A.runRandom log₀).toOuterMeasure {y | y.1 ∈ E} ≤
        (A.runRandom log₁).toOuterMeasure {y | y.1 ∈ E} +
        (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
    (A.runRandom log₁).toOuterMeasure {y | y.1 ∈ E} ≤
        (A.runRandom log₀).toOuterMeasure {y | y.1 ∈ E} +
        (A.runRandom log₁).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction A generalizing log₀ log₁ with
  | pure a =>
    simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right le_rfl, le_add_right le_rfl⟩
  | query i t k ih =>
    by_cases hK : (⟨i, t⟩ : spec.Query) ∈ K
    · have hone : ((MultiOracleComp.query i t k).runRandom log₁).toOuterMeasure
          {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff]
        rintro ⟨a, log'⟩ hsupp
        refine ⟨⟨i, t⟩, hK, ?_⟩
        rw [MultiOracleComp.runRandom] at hsupp
        split at hsupp
        · rename_i r hr
          exact List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hr))
        · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
          exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
      rw [hone]
      exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
        (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
    · simp only [MultiOracleComp.runRandom, hagree ⟨i, t⟩ hK]
      cases log₁.dlookup ⟨i, t⟩ with
      | some r => exact ih r hagree
      | none =>
        have hstep (r : spec.range i) := ih r (log₀ := ⟨⟨i, t⟩, r⟩ :: log₀)
          (log₁ := ⟨⟨i, t⟩, r⟩ :: log₁) fun x hx => by
            by_cases hxt : x = ⟨i, t⟩
            · subst hxt; simp
            · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, hagree x hx]
        constructor
        · simp_rw [PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add, ← mul_add]
          exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hstep r).1 _
        · simp_rw [PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add, ← mul_add]
          exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (hstep r).2 _

end SharedRunRandom

end Xiphos.Security
