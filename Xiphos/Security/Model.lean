module

public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Spec
public import Xiphos.U12

@[expose] public section

/-!
# Security model for diversified Xiphos and Berik U-12 decryption

Random-oracle interface, abstract cryptographic primitives, game states, and the `O_Dec^{U12}`
decryption oracle for the `M`-diversifier selective hybrid confidentiality + experimental U-12
analysis of Xiphos (adaptive post-challenge queries; no adaptive Phase 1 or standalone KEM).
`PublicView` explicitly exposes `ivk_c` to model post-quantum ECDLP compromise.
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

/-! ## Finite type bundle and oracle specification -/

/-- Finite type parameters for a Xiphos + hybrid note encryption instantiation. -/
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
  /-- Experimental U-12 Stage-2 note validation (lead byte, ephemeral key check, note commitment
  check), depending only on classical `ivk_c`, `epk`, and plaintext — never on the Xiphos secret
  `s`. Queries are projected `(epk, aeadCt, ctX)` triples with total `kaAgree`: nullifier and
  commitment are captured only by this fixed callback rather than independent per-query inputs,
  and wire-output parsing, pre-Stage-1 malformed rejections, and full replay rules are open. -/
  checkNote : T.ClassicalIvk → T.Epk → T.Plaintext → Option T.Note
  /-- Fixed all-zero diversifier used on the fallback re-encryption path. -/
  zeroDiv : T.Div

/-- `derivePk s` is automatically injective because `pkSeed` recovers `rho` verbatim. -/
theorem XiphosAlg.derivePk_injective {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec) :
    Function.Injective (alg.derivePk s) :=
  fun _ _ h => by simpa [alg.pkSeed_derivePk] using congrArg alg.pkSeed h

/-- Construct a `XiphosAlg T` from a `Xiphos.Spec.XiphosPrimitives` bundle whose KEM carrier types
agree with `T`, paired with the classical hybrid note-encryption operations. -/
def XiphosAlg.ofPrimitives {T : XiphosTypes} (P : Xiphos.Spec.XiphosPrimitives)
    (hSec : P.SecVec = T.SecretVec) (hSeed : P.Seed = T.Seed)
    (hDiv : P.D = T.Div) (hPk : P.Pk = T.Pk) (hCt : P.Ct = T.Ct)
    (hMsg : P.Msg = T.Msg) (hRand : P.PkeRand = T.FoRand)
    (pkSeed : T.Pk → T.Seed)
    (pkSeed_derivePk : ∀ s rho,
      pkSeed (cast hPk (P.derivePkFromRho (cast hSec.symm s) (cast hSeed.symm rho))) = rho)
    (kaAgree : T.ClassicalIvk → T.Epk → T.ClassicalSS)
    (aeadEncrypt : T.AeadKey → T.Plaintext → T.AeadCt)
    (aeadDecrypt : T.AeadKey → T.AeadCt → Option T.Plaintext)
    (extractDiv : T.Plaintext → T.Div)
    (checkNote : T.ClassicalIvk → T.Epk → T.Plaintext → Option T.Note) : XiphosAlg T where
  derivePk s rho := cast hPk (P.derivePkFromRho (cast hSec.symm s) (cast hSeed.symm rho))
  pkSeed := pkSeed
  pkSeed_derivePk := pkSeed_derivePk
  pkeEncrypt r pk m :=
    cast hCt (P.pkeEncrypt (cast hRand.symm r) (cast hPk.symm pk) (cast hMsg.symm m))
  pkeDecrypt s ct := cast hMsg (P.pkeDecrypt (cast hSec.symm s) (cast hCt.symm ct))
  kaAgree := kaAgree
  aeadEncrypt := aeadEncrypt
  aeadDecrypt := aeadDecrypt
  extractDiv := extractDiv
  checkNote := checkNote
  zeroDiv := cast hDiv P.zeroDiv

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

/-- Convert a security-model `U12Outcome` into `Xiphos.U12.U12Outcome`. -/
def U12Outcome.toU12 {α : Type} : U12Outcome α → Xiphos.U12.U12Outcome α
  | .botStage1 => .botStage1
  | .botStage2 => .botStage2
  | .note val => .note val

/-- Projected hybrid note ciphertext triple `(epk, C_enc, ct_X)`, used both for `O_Dec^{U12}`
decryption queries and for the pre-fixed selective challenge `(epk*, C_enc*, ct_X*)`. Omits
wire-level nullifier/commitment inputs, wire parsing, pre-Stage-1 rejection, and full replay. -/
structure DecapQuery (T : XiphosTypes) where
  /-- Classical ephemeral public key encoding `epk`. -/
  epk : T.Epk
  /-- Enclosing AEAD ciphertext `C_enc`. -/
  aeadCt : T.AeadCt
  /-- Xiphos KEM ciphertext `ct_X`. -/
  ctX : T.Ct

instance (T : XiphosTypes) : DecidableEq (DecapQuery T) :=
  fun ⟨e₁, c₁, x₁⟩ ⟨e₂, c₂, x₂⟩ =>
    if h1 : e₁ = e₂ then
      if h2 : c₁ = c₂ then
        if h3 : x₁ = x₂ then isTrue (by subst h1 h2 h3; rfl)
        else isFalse fun h => h3 (by cases h; rfl)
      else isFalse fun h => h2 (by cases h; rfl)
    else isFalse fun h => h1 (by cases h; rfl)

/-- Public inputs handed to the `M`-diversifier selective hybrid confidentiality + experimental
U-12 adversary (adaptive post-challenge queries). Explicitly includes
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

/-- **Spec ↔ Security-model result-equality bridge for experimental U-12.** When
`Xiphos.Spec.XiphosPrimitives` `P` and `Xiphos.U12.NoteLayer P` share `T`'s carrier types and agree
with fixed oracle tables `O` on `(H_div, H_ct, H_ss, H_pk, H_fo, H_KDF)`, `decapU12With` over
`XiphosAlg.ofPrimitives P` returns the same outcome as `DeferredOrderDecap P L` (result equality
only; does not certify dummy execution, constant time, or draft closure order). -/
theorem decapU12With_ofPrimitives_eq_deferredOrderDecap
    {T : XiphosTypes} (P : Xiphos.Spec.XiphosPrimitives) (L : Xiphos.U12.NoteLayer P)
    (hSec : P.SecVec = T.SecretVec) (hSeed : P.Seed = T.Seed)
    (hDiv : P.D = T.Div) (hPk : P.Pk = T.Pk) (hCt : P.Ct = T.Ct)
    (hMsg : P.Msg = T.Msg) (hRand : P.PkeRand = T.FoRand)
    (hCtH : P.CtHash = T.CtHash) (hPkH : P.PkHash = T.PkHash) (hSS : P.K = T.SharedSecret)
    (hPt : L.Plaintext = T.Plaintext) (hNote : L.Note = T.Note)
    (hEncCt : L.EncCt = T.AeadCt) (hSymKey : L.SymKey = T.AeadKey)
    (pkSeed : T.Pk → T.Seed)
    (pkSeed_derivePk : ∀ s rho,
      pkSeed (cast hPk (P.derivePkFromRho (cast hSec.symm s) (cast hSeed.symm rho))) = rho)
    (kaAgree : T.ClassicalIvk → T.Epk → T.ClassicalSS)
    (aeadEncrypt : T.AeadKey → T.Plaintext → T.AeadCt)
    (aeadDecrypt : T.AeadKey → T.AeadCt → Option T.Plaintext)
    (extractDiv : T.Plaintext → T.Div)
    (checkNote : T.ClassicalIvk → T.Epk → T.Plaintext → Option T.Note)
    (O : (xiphosOracleSpec T).Tables) (sk : P.Sk) (ivkC : T.ClassicalIvk) (q : DecapQuery T)
    (hH_div : ∀ ms d, O .H_div (ms, d) =
      cast hSeed (P.H_div (cast hSeed.symm ms) (cast hDiv.symm d)))
    (hH_ct : ∀ ct, O .H_ct ct = cast hCtH (P.H_ct (cast hCt.symm ct)))
    (hH_ss : ∀ m cth, O .H_ss (m, cth) =
      cast hSS (P.H_ss (cast hMsg.symm m) (cast hCtH.symm cth)))
    (hH_pk : ∀ pk, O .H_pk pk = cast hPkH (P.H_pk (cast hPk.symm pk)))
    (hH_fo : ∀ m pkh, O .H_FO (m, pkh) =
      cast hRand (P.H_fo (cast hMsg.symm m) (cast hPkH.symm pkh)).pkeRand)
    (hKdf : ∀ ss, O .H_KDF (kaAgree ivkC q.epk, q.epk, ss) =
      cast hSymKey (L.kdf (cast hSS.symm ss)))
    (hAead : ∀ k c, aeadDecrypt k c =
      (L.aeadDecrypt (cast hSymKey.symm k) (cast hEncCt.symm c)).map (cast hPt))
    (hExtDiv : ∀ pt, extractDiv pt = cast hDiv (L.extractDiv (cast hPt.symm pt)))
    (hCheck : ∀ pt, checkNote ivkC q.epk pt =
      (L.checkNote (cast hPt.symm pt)).map (cast hNote)) :
    let alg := XiphosAlg.ofPrimitives P hSec hSeed hDiv hPk hCt hMsg hRand pkSeed pkSeed_derivePk
      kaAgree aeadEncrypt aeadDecrypt extractDiv checkNote
    let exp := P.expandSk sk
    (decapU12With alg (cast hSec exp.s) (fun d => O .H_div (cast hSeed exp.matSeed, d))
      ivkC O q).toU12 =
      match Xiphos.U12.DeferredOrderDecap P L sk (cast hCt.symm q.ctX) (cast hEncCt.symm q.aeadCt) with
      | .botStage1 => .botStage1
      | .botStage2 => .botStage2
      | .note n => .note (cast hNote n) := by
  rcases P with ⟨Sk, SecVec, Seed, D, Pk, PkHash, Msg, Ct, CtHash, K, FoHead, PkeRand,
    decEqCt, zeroDiv, expandSk, H_div, H_pk, H_fo, H_ct, H_ss, H_fb, derivePkFromRho,
    pkeEncrypt, pkeDecrypt⟩
  rcases L with ⟨Plaintext, Note, EncCt, SymKey, kdf, aeadDecryptL, extractDivL, checkNoteL⟩
  cases T
  dsimp only at hSec hSeed hDiv hPk hCt hMsg hRand hCtH hPkH hSS hPt hNote hEncCt hSymKey
  subst hSec hSeed hDiv hPk hCt hMsg hRand hCtH hPkH hSS hPt hNote hEncCt hSymKey
  have hcast : ∀ {α : Type} (h : α = α) (x : α), cast h x = x := fun _ _ => rfl
  have hmap : ∀ {α : Type} (h : α = α) (o : Option α), o.map (cast h) = o := fun _ o => by
    cases o <;> rfl
  dsimp only [XiphosAlg.ofPrimitives, decapU12With, Xiphos.U12.DeferredOrderDecap,
    Xiphos.U12.DeferredOrderStage1, Xiphos.U12.DeferredOrderStage2,
    Xiphos.Spec.XiphosDecap, Xiphos.Spec.XiphosDecapTrace, Xiphos.Spec.XiphosExpandSecretKey,
    Xiphos.Spec.XiphosDerivePublicKey, Xiphos.U12.deferredStage1Closure]
  rw [hH_ct, hH_ss, hKdf, hAead]
  simp only [hcast, hmap]
  cases aeadDecryptL (kdf (H_ss (pkeDecrypt (expandSk sk).s q.ctX) (H_ct q.ctX))) q.aeadCt with
  | none => simp [U12Outcome.toU12]
  | some pt =>
    dsimp only
    rw [hExtDiv, hH_div, hH_pk, hH_fo]
    simp only [hcast, Xiphos.Spec.ClosureResult.isOk,
      Xiphos.Spec.ClosureResult.diversifierOr, Xiphos.Spec.ctSelect_true,
      Xiphos.Spec.ctAnd_eq_and, Bool.true_and, Xiphos.Spec.ctEq_eq_true_iff]
    by_cases hct : q.ctX =
        pkeEncrypt (H_fo (pkeDecrypt (expandSk sk).s q.ctX)
          (H_pk (derivePkFromRho (expandSk sk).s (H_div (expandSk sk).matSeed (extractDivL pt))))).pkeRand
          (derivePkFromRho (expandSk sk).s (H_div (expandSk sk).matSeed (extractDivL pt)))
          (pkeDecrypt (expandSk sk).s q.ctX)
    · rw [ite_eq_left hct, ite_eq_left hct, hCheck]; simp only [hcast, hmap]
      cases checkNoteL pt <;> simp [U12Outcome.toU12]
    · rw [ite_eq_right hct, ite_eq_right hct]; simp [U12Outcome.toU12]

/-- Guarded `O_Dec^{U12}` oracle answering all queries `q ≠ challenge` via `decapU12With` and
rejecting the challenge tuple itself with `botStage1`. -/
def decapU12Oracle {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T) : U12Outcome T.Note :=
  if q = challenge then .botStage1 else decapU12With alg s rhoOf ivkC O q

/-- Full Game 0 `O_Dec^{U12}` computation as a `MultiOracleComp`, issuing fallback queries to
`H_fb`, `H_div`, `H_pk`, and `H_FO` on both AEAD success and failure paths (model-level query
structure only; does not certify dummy execution or constant time in compiled code). -/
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

/-- **Result-equality linking lemma (CF-04): `decapU12Game0Comp` agrees with `decapU12With`.**
Although `decapU12Game0Comp` queries `H_fb`, `H_div`, `H_pk`, and `H_FO` on failure, the returned
`U12Outcome` equals `decapU12With` on every fixed table (result equality only; not CT evidence). -/
theorem decapU12Game0Comp_runTables_eq_decapU12With {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T) :
    (decapU12Game0Comp alg s matSeed z ivkC q).runTables O =
      decapU12With alg s (fun d => O .H_div (matSeed, d)) ivkC O q := by
  dsimp only [decapU12Game0Comp, decapU12With, MultiOracleComp.runTables]
  cases h : alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk,
      O .H_ss (alg.pkeDecrypt s q.ctX, O .H_ct q.ctX))) q.aeadCt with
  | none => simp only [MultiOracleComp.runTables]
  | some pt =>
    dsimp only
    by_cases hct : q.ctX =
        alg.pkeEncrypt (O .H_FO (alg.pkeDecrypt s q.ctX,
          O .H_pk (alg.derivePk s (O .H_div (matSeed, alg.extractDiv pt)))))
          (alg.derivePk s (O .H_div (matSeed, alg.extractDiv pt))) (alg.pkeDecrypt s q.ctX)
    · rw [ite_eq_left hct, ite_eq_left hct]
      cases alg.checkNote ivkC q.epk pt <;> rfl
    · rw [ite_eq_right hct, ite_eq_right hct]; rfl

/-- **End-to-end Spec ↔ Game 0 result-equality link (CF-04):** running `decapU12Game0Comp` over
`XiphosAlg.ofPrimitives P` on fixed oracle tables `O` agreeing with `(P, L)` returns the same
outcome as `DeferredOrderDecap P L sk` (result equality only; not CT or draft-order evidence). -/
theorem decapU12Game0Comp_ofPrimitives_runTables_eq_deferredOrderDecap
    {T : XiphosTypes} (P : Xiphos.Spec.XiphosPrimitives) (L : Xiphos.U12.NoteLayer P)
    (hSec : P.SecVec = T.SecretVec) (hSeed : P.Seed = T.Seed)
    (hDiv : P.D = T.Div) (hPk : P.Pk = T.Pk) (hCt : P.Ct = T.Ct)
    (hMsg : P.Msg = T.Msg) (hRand : P.PkeRand = T.FoRand)
    (hCtH : P.CtHash = T.CtHash) (hPkH : P.PkHash = T.PkHash) (hSS : P.K = T.SharedSecret)
    (hPt : L.Plaintext = T.Plaintext) (hNote : L.Note = T.Note)
    (hEncCt : L.EncCt = T.AeadCt) (hSymKey : L.SymKey = T.AeadKey)
    (pkSeed : T.Pk → T.Seed)
    (pkSeed_derivePk : ∀ s rho,
      pkSeed (cast hPk (P.derivePkFromRho (cast hSec.symm s) (cast hSeed.symm rho))) = rho)
    (kaAgree : T.ClassicalIvk → T.Epk → T.ClassicalSS)
    (aeadEncrypt : T.AeadKey → T.Plaintext → T.AeadCt)
    (aeadDecrypt : T.AeadKey → T.AeadCt → Option T.Plaintext)
    (extractDiv : T.Plaintext → T.Div)
    (checkNote : T.ClassicalIvk → T.Epk → T.Plaintext → Option T.Note)
    (O : (xiphosOracleSpec T).Tables) (sk : P.Sk) (z : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T)
    (hH_div : ∀ ms d, O .H_div (ms, d) =
      cast hSeed (P.H_div (cast hSeed.symm ms) (cast hDiv.symm d)))
    (hH_ct : ∀ ct, O .H_ct ct = cast hCtH (P.H_ct (cast hCt.symm ct)))
    (hH_ss : ∀ m cth, O .H_ss (m, cth) =
      cast hSS (P.H_ss (cast hMsg.symm m) (cast hCtH.symm cth)))
    (hH_pk : ∀ pk, O .H_pk pk = cast hPkH (P.H_pk (cast hPk.symm pk)))
    (hH_fo : ∀ m pkh, O .H_FO (m, pkh) =
      cast hRand (P.H_fo (cast hMsg.symm m) (cast hPkH.symm pkh)).pkeRand)
    (hKdf : ∀ ss, O .H_KDF (kaAgree ivkC q.epk, q.epk, ss) =
      cast hSymKey (L.kdf (cast hSS.symm ss)))
    (hAead : ∀ k c, aeadDecrypt k c =
      (L.aeadDecrypt (cast hSymKey.symm k) (cast hEncCt.symm c)).map (cast hPt))
    (hExtDiv : ∀ pt, extractDiv pt = cast hDiv (L.extractDiv (cast hPt.symm pt)))
    (hCheck : ∀ pt, checkNote ivkC q.epk pt =
      (L.checkNote (cast hPt.symm pt)).map (cast hNote)) :
    let alg := XiphosAlg.ofPrimitives P hSec hSeed hDiv hPk hCt hMsg hRand pkSeed pkSeed_derivePk
      kaAgree aeadEncrypt aeadDecrypt extractDiv checkNote
    let exp := P.expandSk sk
    ((decapU12Game0Comp alg (cast hSec exp.s) (cast hSeed exp.matSeed) z ivkC q).runTables O).toU12 =
      match Xiphos.U12.DeferredOrderDecap P L sk (cast hCt.symm q.ctX) (cast hEncCt.symm q.aeadCt) with
      | .botStage1 => .botStage1
      | .botStage2 => .botStage2
      | .note n => .note (cast hNote n) := by
  dsimp only
  rw [decapU12Game0Comp_runTables_eq_decapU12With]
  exact decapU12With_ofPrimitives_eq_deferredOrderDecap P L hSec hSeed hDiv hPk hCt hMsg hRand
    hCtH hPkH hSS hPt hNote hEncCt hSymKey pkSeed pkSeed_derivePk kaAgree aeadEncrypt aeadDecrypt
    extractDiv checkNote O sk ivkC q hH_div hH_ct hH_ss hH_pk hH_fo hKdf hAead hExtDiv hCheck

/-! ## Adaptive post-challenge selective hybrid confidentiality + experimental U-12 adversaries -/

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

/-- Compile an adaptive `CcaAdversary` against the **real single-`matSeed` Game 0**
`O_Dec^{U12}` oracle (`decapU12Game0Comp`). -/
def compileCcaGame0 {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) :
    CcaAdversary T α → MultiOracleComp (xiphosOracleSpec T) α
  | .pure a => .pure a
  | .roQuery i t k => .query i t fun r =>
      compileCcaGame0 alg s matSeed z ivkC challenge (k r)
  | .decQuery dq k =>
    if dq = challenge then
      compileCcaGame0 alg s matSeed z ivkC challenge (k .botStage1)
    else
      (decapU12Game0Comp alg s matSeed z ivkC dq) >>= fun out =>
        compileCcaGame0 alg s matSeed z ivkC challenge (k out)

/-- Monotonicity of `CcaQueryBound` with respect to larger oracle and decryption budgets. -/
theorem CcaQueryBound.mono {T : XiphosTypes} {α : Type} {A : CcaAdversary T α}
    {qRO qRO' : XiphosOracleId → ℕ} {qD qD' : ℕ}
    (h : CcaQueryBound A qRO qD) (hRO : ∀ j, qRO j ≤ qRO' j) (hD : qD ≤ qD') :
    CcaQueryBound A qRO' qD' := by
  induction h generalizing qRO' qD' with
  | pure a _ _ => exact .pure a qRO' qD'
  | @roQuery i t k qRO qD _ ih =>
    have hi := hRO i; simp only [Function.update_self] at hi
    have hstep := CcaQueryBound.roQuery (t := t) (qRO := Function.update qRO' i (qRO' i - 1))
      fun r => ih r (fun j => by
        by_cases hj : j = i
        · subst hj; simp; omega
        · simpa [hj] using hRO j) hD
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ qRO' i)] using hstep
  | @decQuery q k qRO qD _ ih =>
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ qD')] using
      CcaQueryBound.decQuery (q := q) (qD := qD' - 1) fun out => ih out hRO (by omega)

/-! ## Shared `PMF`, query-log, and `runRandom` coupling lemmas -/

section SharedRunRandom

open scoped ENNReal

universe u

/-- Mapping a function over `PMF.pure`. -/
theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map, PMF.pure_bind]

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
  change P.toOuterMeasure (f ⁻¹' {true}) = (P.map f) true
  simpa using (PMF.toOuterMeasure_map_apply f P ({true} : Set Bool)).symm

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
      ≤ ∑' a, (B.indicator (uniform α) a + (uniform α) a * ε_good) :=
        ENNReal.tsum_le_tsum fun a => by
          by_cases ha : a ∈ B
          · rw [Set.indicator_of_mem ha]
            exact le_add_right (by simpa using mul_le_mul_right (pmf_toOuterMeasure_le_one (f a) E) ((uniform α) a))
          · rw [Set.indicator_of_notMem ha, zero_add]; exact mul_le_mul_right (hgood a ha) _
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
/-- At most `log.count i` distinct `β`-values appear under `f` among queries to oracle `i`. -/
theorem ncard_log_proj_le {β : Type*} (log : spec.Log) (i : ι) (f : spec.domain i → β) :
    {b : β | ∃ t : spec.domain i, ⟨i, t⟩ ∈ log.keys ∧ f t = b}.ncard ≤ log.count i := by
  let S (l : spec.Log) : Set β := {b | ∃ t, ⟨i, t⟩ ∈ l.keys ∧ f t = b}
  suffices h : (S log).Finite ∧ (S log).ncard ≤ log.count i from h.2
  induction log with
  | nil => simp [S, OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    simp only [OracleSpec.Log.count, List.countP_cons]
    by_cases hj : j = i
    · subst hj
      have hsub : S (⟨⟨j, x⟩, r⟩ :: log) ⊆ insert (f x) (S log) := by
        rintro b ⟨t, hm, hf⟩
        rw [List.keys_cons, List.mem_cons] at hm
        rcases hm with h | h
        · cases h; exact hf ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨t, h, hf⟩
      simp only [decide_true, ↓reduceIte]
      exact ⟨(ih.1.insert _).subset hsub,
        (Set.ncard_le_ncard hsub (ih.1.insert _)).trans
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ih.2 1))⟩
    · have hsub : S (⟨⟨j, x⟩, r⟩ :: log) ⊆ S log := by
        rintro b ⟨t, hm, hf⟩
        rw [List.keys_cons, List.mem_cons] at hm
        rcases hm with h | h
        · cases h; exact absurd rfl hj
        · exact ⟨t, h, hf⟩
      simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨ih.1.subset hsub, (Set.ncard_le_ncard hsub ih.1).trans ih.2⟩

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

/-- **Eager/lazy sampling invariance of `runRandom`.** Pre-sampling a fresh unqueried entry
`(x, r)` with `r ← uniform` into `log` preserves the output distribution of `A.runRandom`. -/
theorem runRandom_fst_bind_fresh_eq {α : Type u} (A : MultiOracleComp spec α)
    {log : spec.Log} {x : spec.Query} (hnone : log.dlookup x = none) :
    ((uniform (spec.range x.1)).bind fun r => (A.runRandom (⟨x, r⟩ :: log)).map Prod.fst) =
      (A.runRandom log).map Prod.fst := by
  induction A generalizing log with
  | pure a => simp [MultiOracleComp.runRandom, pmf_map_pure]
  | query i t k ih =>
    by_cases hxt : (⟨i, t⟩ : spec.Query) = x
    · subst hxt; simp [MultiOracleComp.runRandom, hnone, PMF.map_bind]
    · simp only [MultiOracleComp.runRandom]; simp_rw [dlookup_cons_ne' hxt]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r' => exact ih r' hnone
      | none =>
        simp only [PMF.map_bind]
        have hswap (r : spec.range x.1) (r' : spec.range i) :
            ((k r').runRandom (⟨⟨i, t⟩, r'⟩ :: ⟨x, r⟩ :: log)).map Prod.fst =
              ((k r').runRandom (⟨x, r⟩ :: ⟨⟨i, t⟩, r'⟩ :: log)).map Prod.fst :=
          runRandom_fst_congr (k r') fun y => by
            by_cases hy1 : y = ⟨i, t⟩
            · subst hy1; simp [dlookup_cons_ne' hxt]
            · by_cases hy2 : y = x
              · subst hy2; simp [dlookup_cons_ne' (Ne.symm hxt)]
              · simp [dlookup_cons_ne' hy1, dlookup_cons_ne' hy2]
        simp_rw [hswap]; rw [PMF.bind_comm]
        exact congrArg _ (funext fun r' => ih r' (by rw [dlookup_cons_ne' (Ne.symm hxt), hnone]))

/-- Running a prefix computation `B` whose return value is ignored before `A` preserves `A`'s
output distribution under `runRandom`. -/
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
      change ((uniform (spec.range i)).bind fun r =>
        (((k r).bind fun _ => A).runRandom (⟨⟨i, t⟩, r⟩ :: log)).map Prod.fst) = _
      exact (congrArg ((uniform (spec.range i)).bind ·) (funext fun r => ih r _)).trans
        (runRandom_fst_bind_fresh_eq A hlook)

/-- **Sequential coupling lemma for `runRandom` (both directions).** Replacing prefix `B` with
constant output `out₀` before running `K` shifts any event probability by at most
`Pr[B ≠ out₀]`. -/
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
  have hdir (f g : β × spec.Log → ℝ≥0∞)
      (hfg : ∀ y, y.1 = out₀ → f y = g y) (hf1 : ∀ y, f y ≤ 1) :
      ∑' y, (B.runRandom log) y * f y ≤
        ∑' y, (B.runRandom log) y * g y + (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
    have hind : ∑' y, (B.runRandom log) y *
        {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y =
        (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
      rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun y => by
        by_cases hy : y.1 ≠ out₀ <;> simp [Set.indicator, hy]
    calc ∑' y, (B.runRandom log) y * f y
        ≤ ∑' y, (B.runRandom log) y *
            (g y + {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y) :=
          ENNReal.tsum_le_tsum fun y => mul_le_mul_right (by
            by_cases hy : y.1 = out₀
            · rw [hfg y hy]; exact le_add_right le_rfl
            · rw [Set.indicator_of_mem (show y ∈ {y : β × spec.Log | y.1 ≠ out₀} from hy)]
              exact (hf1 y).trans le_add_self) _
      _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, hind]
  rw [← hconst, runRandom_bind, runRandom_bind, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  exact ⟨hdir _ _ (fun y hy => by rw [hy]) (fun _ => pmf_toOuterMeasure_le_one _ _),
    hdir _ _ (fun y hy => by rw [hy]) (fun _ => pmf_toOuterMeasure_le_one _ _)⟩

/-- **Unified identical-until-bad coupling for `runRandom` (both directions).** If `log₀` and `log₁`
agree outside `K`, then any event probability shifts by at most the probability that
`A.runRandom log₁` queries a key in `K`. -/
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
        rintro ⟨a, log'⟩ hsupp; refine ⟨⟨i, t⟩, hK, ?_⟩
        rw [MultiOracleComp.runRandom] at hsupp; split at hsupp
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
        have hlift (f : spec.range i → ℝ≥0∞) (g : spec.range i → ℝ≥0∞)
            (hfg : ∀ r, f r ≤ g r + ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
              {y | ∃ x ∈ K, x ∈ y.2.keys}) :
            ∑' r, uniform (spec.range i) r * f r ≤
              ∑' r, uniform (spec.range i) r * g r +
              ∑' r, uniform (spec.range i) r *
                ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).toOuterMeasure
                  {y | ∃ x ∈ K, x ∈ y.2.keys} := by
          rw [← ENNReal.tsum_add]; exact ENNReal.tsum_le_tsum fun r =>
            (mul_le_mul_right (hfg r) _).trans_eq (mul_add _ _ _)
        simp_rw [PMF.toOuterMeasure_bind_apply]
        exact ⟨hlift _ _ fun r => (hstep r).1, hlift _ _ fun r => (hstep r).2⟩

end SharedRunRandom

end Xiphos.Security
