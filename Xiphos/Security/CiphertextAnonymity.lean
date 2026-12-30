module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model
public import Xiphos.Security.Game01
public import Xiphos.Security.Game12
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Two-Recipient Ciphertext Anonymity (Classical ROM)

Formalizes the two-recipient ciphertext-anonymity (recipient-hiding) experiment in the classical
random-oracle model for diversified Xiphos paired with hybrid Zcash note encryption, reusing the
single-recipient game hops of `UnifiedROM.lean`, `Game234.lean`, and `MLWR.lean`.

## Experiment and public context

* `TwoRecipientAnonConfig` fixes shared algorithms, `M`-diversifier MLWR PKE, distinct
  diversifier tuples `diversifiers0` and `diversifiers1`, target indices `(challengeIdx0,
  challengeIdx1)`, classical viewing keys `(ivkC0, ivkC1)`, a fixed recipient-independent
  ephemeral public key `epkStar`, and fixed challenge plaintexts `(pt0, pt1)`.
* `TwoRecipientAnonView` explicitly exposes both recipients' published keys **and** both
  classical incoming viewing keys `ivkC0` and `ivkC1` (modeling post-quantum ECDLP compromise,
  matching `PublicView` in `Model.lean`).
* `TwoRecipientAnonAdversary` makes adaptive post-challenge queries to all seven random oracles
  and to both 3-outcome decryption oracles `O_Dec^{U12}(w0, ·)` and `O_Dec^{U12}(w1, ·)`,
  excluding exact replay of the challenge triple on both oracles.
* `twoRecipientAnonGameDist` defines the bit-`b` game (`b = false` encrypts to `w0`; `b = true`
  encrypts to `w1`), `twoRecipientAnonAdvantage` is `pmfDist` between `false` and `true`, and
  `twoRecipientIdealDist` replaces both recipients' keys and `ct*_X` with independent uniform
  samples and both decryption oracles with the secret-free simulator `simDecapU12Comp`.

## Proof route

1. Rewrite `twoRecipientAnonGameDist cfg B false` as `w1Dist.bind` over `unifiedGame0Dist` for
   recipient `w0` with `w1` simulated inside the adversary (`twoRecipientAnonGameDist_false_eq`).
2. Apply `unified_game04_hop_prob_le` to replace `w0`'s keys, `ct*_X`, and `k*` with uniform
   samples and `O_Dec^{U12}(w0, ·)` with `simDecapU12Comp(w0)`.
3. Drop `w1`'s internal `H_FO` queries from `simDecapU12Comp(w0)`'s log unless an `H_div` query
   hits `w0`'s published seeds or `H_pk` collides (`anon_H0_to_clean_le`).
4. Introduce a dummy challenge for `w1` (`anon_clean_to_w1Game0_le`), apply
   `unified_game01_hop_prob_le` and `unified_game13_hop_prob_le` to replace `O_Dec^{U12}(w1, ·)`
   with `simDecapU12Comp(w1)`, and drop the dummy challenge (`anon_w1Game3_to_dualSim_le`).
5. Replace `w1`'s keys with uniform samples in one `M`-block MLWR hop via
   `anon_dualSim_to_ideal_le`, reaching `twoRecipientIdealDist cfg B false`.
6. Bridge `twoRecipientIdealDist` from `pt0` to `pt1` via `aeadIndCpaAdvantage` (zero when
   `pt0 = pt1`), and apply the symmetric reduction to `cfg.swap` for `b = true`
   (`two_recipient_anon_prob_le`, `two_recipient_anon_fixed_pt_prob_le`).

## Scope limits and schematic blockers

* **Malleable AEAD toy attack:** `malleable_aead_breaks_two_recipient_anon` proves advantage at
  least `1/2` on a toy config with tag-ignoring AEAD (`pt0 = pt1`, exact-replay exclusion). Note
  that this toy config is already broken at `qD = 0` via a single `H_KDF` query, so the witness
  does not isolate malleability as the sole cause.
* **Schematic helper (leaked `ss_X*` with exposed `ivkC`):**
  `leaked_ss_and_ivk_breaks_two_recipient_anon` is a standalone Boolean check (no game, adversary,
  or probability bound) showing that given `hcorr0` and `hrej1`, trial decryption separates the
  two derived keys.
* **Schematic helper (distinct fixed `epk` values):** `distinct_epk_breaks_two_recipient_anon`
  proves `pmfDist (pure false) (pure true) = 1` for two fixed unequal values; it does not prove
  necessity of recipient-independent `epkStar` for arbitrary randomized distributions. For real
  Zcash `epk = [esk] DiversifyHash(d)`, freshly uniform `esk` in a prime-order group gives
  identically uniform marginals across `d0` and `d1` even against an ECDLP break; the real gap
  is joint per-encryption `(rseed, esk)` coupling across `epk`, `pt_b`, and Stage-2 `checkNote`.
* **Other residual scope:** `H_ss` and `H_KDF` omit `pkh_d` (matching `Xiphos/Spec.lean`),
  target indices, `epkStar`, and plaintexts are selective (fixed before the view) with a
  single-stage adversary, averaged reductions in `anonSideBound` carry hard-coded values
  (non-uniform per-sample advice), `H_kg` expansion is idealized as independent
  `(s, matSeed, z)`, `pkSeed_encodePk` assumes wire keys carry their matrix seed verbatim, MLWR
  assumptions are seed-visible, `witnessAnonFixedPt_bound_applies` has RHS `≥ 1` on toy types
  (satisfiability only), and QROM security is out of scope.
-/

namespace Xiphos.Security

open Finset Xiphos Xiphos.Oracle
open scoped ENNReal

/-! ## Configuration, public view, and two-recipient adversary -/

/-- Parameter bundle for the two-recipient ciphertext-anonymity experiment over `M` diversified
public keys per recipient. Both recipients share `alg`, `pke`, `genMat`, `genSecret`, `encodePk`,
`encodeCt`, and the fixed recipient-independent `epkStar`. Setting `pt0 = pt1` recovers the
single-message anonymity game; allowing distinct `(pt0, pt1)` covers recipient-specific fields
such as diversifiers embedded in note plaintexts. -/
structure TwoRecipientAnonConfig (T : XiphosTypes)
    (EncSecret Matrix Sample CtU CtMask CtTag : Type) (M : ℕ) where
  /-- Deterministic Xiphos and hybrid note-encryption algorithms. -/
  alg : XiphosAlg T
  /-- Shared `M`-key MLWR PKE scheme with decoupled `EncSecret` and `Matrix`. -/
  pke : MKeyPkeScheme T.SecretVec EncSecret Matrix Sample CtU CtMask CtTag T.Msg
  /-- Deterministic XOF expander from matrix seed to public matrix. -/
  genMat : T.Seed → Matrix
  /-- Deterministic XOF expander from FO randomness to encryption secret. -/
  genSecret : T.FoRand → EncSecret
  /-- Wire encoding of a diversified public key `(rho_j, b_j)`. -/
  encodePk : T.Seed → Sample → T.Pk
  /-- Wire encoding of a raw PKE ciphertext `(u*, v*)`. -/
  encodeCt : CtU × CtTag → T.Ct
  /-- Encoding a rounded product matches `alg.derivePk`. -/
  encodePk_roundProd : ∀ (s : T.SecretVec) (rho : T.Seed),
    encodePk rho (pke.keyCfg.roundProd (genMat rho) s) = alg.derivePk s rho
  /-- Wire-encoded keys embed their matrix seed verbatim for `alg.pkSeed`. -/
  pkSeed_encodePk : ∀ (rho : T.Seed) (b : Sample), alg.pkSeed (encodePk rho b) = rho
  /-- Encoding a seeded MLWR PKE ciphertext matches `alg.pkeEncrypt`. -/
  encodeCt_encrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
    encodeCt (pke.encrypt (genMat rho) (pke.keyCfg.roundProd (genMat rho) s)
      (genSecret r) m) = alg.pkeEncrypt r (alg.derivePk s rho) m
  /-- Target diversifiers published by recipient `w0`. -/
  diversifiers0 : Fin M → T.Div
  /-- Target diversifiers published by recipient `w1`. -/
  diversifiers1 : Fin M → T.Div
  /-- Diversifiers of recipient `w0` are pairwise distinct. -/
  diversifiers0_injective : Function.Injective diversifiers0
  /-- Diversifiers of recipient `w1` are pairwise distinct. -/
  diversifiers1_injective : Function.Injective diversifiers1
  /-- Challenge diversifier index for recipient `w0`. -/
  challengeIdx0 : Fin M
  /-- Challenge diversifier index for recipient `w1`. -/
  challengeIdx1 : Fin M
  /-- Classical incoming viewing key of recipient `w0` (exposed in `TwoRecipientAnonView`). -/
  ivkC0 : T.ClassicalIvk
  /-- Classical incoming viewing key of recipient `w1` (exposed in `TwoRecipientAnonView`). -/
  ivkC1 : T.ClassicalIvk
  /-- Fixed recipient-independent classical ephemeral public key `epk*`. -/
  epkStar : T.Epk
  /-- Challenge plaintext encrypted when `b = false` (recipient `w0`). -/
  pt0 : T.Plaintext
  /-- Challenge plaintext encrypted when `b = true` (recipient `w1`). -/
  pt1 : T.Plaintext

namespace TwoRecipientAnonConfig

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}

/-- Project recipient `w0`'s parameters to a single-recipient `UnifiedConfig`. -/
def toUnifiedConfig0
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M) :
    UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M where
  cfg :=
    { alg := cfg.alg, pke := cfg.pke, genMat := cfg.genMat, genSecret := cfg.genSecret
      encodePk := cfg.encodePk, encodeCt := cfg.encodeCt
      diversifiers := cfg.diversifiers0, challengeIdx := cfg.challengeIdx0
      ivkC := cfg.ivkC0, epkStar := cfg.epkStar, pt0 := cfg.pt0, pt1 := cfg.pt1 }
  encodePk_roundProd := cfg.encodePk_roundProd
  encodeCt_encrypt := cfg.encodeCt_encrypt
  diversifiers_injective := cfg.diversifiers0_injective

/-- Swap recipients `w0` and `w1` (along with `pt0` and `pt1`). -/
def swap (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M) :
    TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M where
  alg := cfg.alg
  pke := cfg.pke
  genMat := cfg.genMat
  genSecret := cfg.genSecret
  encodePk := cfg.encodePk
  encodeCt := cfg.encodeCt
  encodePk_roundProd := cfg.encodePk_roundProd
  pkSeed_encodePk := cfg.pkSeed_encodePk
  encodeCt_encrypt := cfg.encodeCt_encrypt
  diversifiers0 := cfg.diversifiers1
  diversifiers1 := cfg.diversifiers0
  diversifiers0_injective := cfg.diversifiers1_injective
  diversifiers1_injective := cfg.diversifiers0_injective
  challengeIdx0 := cfg.challengeIdx1
  challengeIdx1 := cfg.challengeIdx0
  ivkC0 := cfg.ivkC1
  ivkC1 := cfg.ivkC0
  epkStar := cfg.epkStar
  pt0 := cfg.pt1
  pt1 := cfg.pt0

/-- Project recipient `w1`'s parameters to a single-recipient `UnifiedConfig`. -/
def toUnifiedConfig1
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M) :
    UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M :=
  cfg.swap.toUnifiedConfig0

/-- One-time AEAD encryption scheme extracted from `cfg.alg.aeadEncrypt`. -/
def aeadScheme
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M) :
    AeadScheme T.AeadKey T.Plaintext T.AeadCt where
  enc := cfg.alg.aeadEncrypt

/-- Challenge plaintext selected by bit `b`. -/
def challengePt
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M) (b : Bool) :
    T.Plaintext :=
  if b then cfg.pt1 else cfg.pt0

end TwoRecipientAnonConfig

/-- Public inputs handed to the two-recipient ciphertext-anonymity adversary. Explicitly exposes
both recipients' classical viewing keys `ivkC0` and `ivkC1` (modeling post-quantum ECDLP
compromise). -/
structure TwoRecipientAnonView (T : XiphosTypes) (M : ℕ) where
  /-- Published diversifiers for recipient `w0`. -/
  diversifiers0 : Fin M → T.Div
  /-- Published public keys for recipient `w0`. -/
  pubKeys0 : Fin M → T.Pk
  /-- Classical incoming viewing key `ivkC0`, explicitly exposed. -/
  ivkC0 : T.ClassicalIvk
  /-- Published diversifiers for recipient `w1`. -/
  diversifiers1 : Fin M → T.Div
  /-- Published public keys for recipient `w1`. -/
  pubKeys1 : Fin M → T.Pk
  /-- Classical incoming viewing key `ivkC1`, explicitly exposed. -/
  ivkC1 : T.ClassicalIvk
  /-- Challenge hybrid ciphertext triple `(epk*, C_enc*, ct_X*)` encrypted to `w_b`. -/
  challenge : DecapQuery T

/-- Swap the two recipients in a `TwoRecipientAnonView`. -/
def TwoRecipientAnonView.swap {T : XiphosTypes} {M : ℕ}
    (v : TwoRecipientAnonView T M) : TwoRecipientAnonView T M where
  diversifiers0 := v.diversifiers1
  pubKeys0 := v.pubKeys1
  ivkC0 := v.ivkC1
  diversifiers1 := v.diversifiers0
  pubKeys1 := v.pubKeys0
  ivkC1 := v.ivkC0
  challenge := v.challenge

/-- Adaptive post-challenge adversary tree with access to all seven random oracles and to
`O_Dec^{U12}` for both recipients (`recipient = false` queries `w0`; `true` queries `w1`). -/
inductive TwoRecipientCcaAdversary (T : XiphosTypes) (α : Type) where
  /-- Terminate and return a final output. -/
  | pure (a : α)
  /-- Query random oracle `i` directly at input `t`. -/
  | roQuery (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
      (k : (xiphosOracleSpec T).range i → TwoRecipientCcaAdversary T α)
  /-- Query `O_Dec^{U12}(w0, dq)` when `recipient = false` or `O_Dec^{U12}(w1, dq)` when `true`. -/
  | decQuery (recipient : Bool) (dq : DecapQuery T)
      (k : U12Outcome T.Note → TwoRecipientCcaAdversary T α)

/-- Swap the recipient selector bit on every decryption query of `TwoRecipientCcaAdversary`. -/
def TwoRecipientCcaAdversary.swap {T : XiphosTypes} {α : Type} :
    TwoRecipientCcaAdversary T α → TwoRecipientCcaAdversary T α
  | .pure a => .pure a
  | .roQuery i t k => .roQuery i t fun r => (k r).swap
  | .decQuery r dq k => .decQuery (!r) dq fun out => (k out).swap

/-- Query budget for `TwoRecipientCcaAdversary`: per-oracle direct budget `qRO`, at most `qD0`
queries to `O_Dec^{U12}(w0, ·)`, and at most `qD1` queries to `O_Dec^{U12}(w1, ·)`. -/
inductive TwoRecipientCcaQueryBound {T : XiphosTypes} {α : Type} :
    TwoRecipientCcaAdversary T α → (XiphosOracleId → ℕ) → ℕ → ℕ → Prop
  | pure (a : α) (qRO : XiphosOracleId → ℕ) (qD0 qD1 : ℕ) :
      TwoRecipientCcaQueryBound (.pure a) qRO qD0 qD1
  | roQuery {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
      {k : (xiphosOracleSpec T).range i → TwoRecipientCcaAdversary T α}
      {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
      (h : ∀ r, TwoRecipientCcaQueryBound (k r) qRO qD0 qD1) :
      TwoRecipientCcaQueryBound (.roQuery i t k) (Function.update qRO i (qRO i + 1)) qD0 qD1
  | decQuery0 {dq : DecapQuery T} {k : U12Outcome T.Note → TwoRecipientCcaAdversary T α}
      {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
      (h : ∀ out, TwoRecipientCcaQueryBound (k out) qRO qD0 qD1) :
      TwoRecipientCcaQueryBound (.decQuery false dq k) qRO (qD0 + 1) qD1
  | decQuery1 {dq : DecapQuery T} {k : U12Outcome T.Note → TwoRecipientCcaAdversary T α}
      {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
      (h : ∀ out, TwoRecipientCcaQueryBound (k out) qRO qD0 qD1) :
      TwoRecipientCcaQueryBound (.decQuery true dq k) qRO qD0 (qD1 + 1)

/-- `TwoRecipientCcaAdversary.swap` swaps `qD0` and `qD1` in `TwoRecipientCcaQueryBound`. -/
theorem TwoRecipientCcaQueryBound.swap {T : XiphosTypes} {α : Type}
    {A : TwoRecipientCcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
    (h : TwoRecipientCcaQueryBound A qRO qD0 qD1) :
    TwoRecipientCcaQueryBound A.swap qRO qD1 qD0 := by
  induction h with
  | pure a qRO qD0 qD1 => exact .pure a qRO qD1 qD0
  | roQuery _ ih => exact .roQuery ih
  | decQuery0 _ ih => exact .decQuery1 ih
  | decQuery1 _ ih => exact .decQuery0 ih

/-- Monotonicity of `TwoRecipientCcaQueryBound` with respect to larger query budgets. -/
theorem TwoRecipientCcaQueryBound.mono {T : XiphosTypes} {α : Type}
    {A : TwoRecipientCcaAdversary T α} {qRO qRO' : XiphosOracleId → ℕ} {qD0 qD0' qD1 qD1' : ℕ}
    (h : TwoRecipientCcaQueryBound A qRO qD0 qD1)
    (hRO : ∀ j, qRO j ≤ qRO' j) (h0 : qD0 ≤ qD0') (h1 : qD1 ≤ qD1') :
    TwoRecipientCcaQueryBound A qRO' qD0' qD1' := by
  induction h generalizing qRO' qD0' qD1' with
  | pure a _ _ _ => exact .pure a qRO' qD0' qD1'
  | @roQuery i t _ qRO _ _ _ ih =>
    have hi := hRO i; simp only [Function.update_self] at hi
    have hstep := TwoRecipientCcaQueryBound.roQuery (t := t)
      (qRO := Function.update qRO' i (qRO' i - 1)) fun r =>
        ih r (fun j => by
          by_cases hj : j = i
          · subst hj; simp; omega
          · simpa [hj] using hRO j) h0 h1
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ qRO' i)] using hstep
  | @decQuery0 dq _ _ qD0 _ _ ih =>
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ qD0')] using
      TwoRecipientCcaQueryBound.decQuery0 (dq := dq) (qD0 := qD0' - 1)
        fun out => ih out hRO (by omega) h1
  | @decQuery1 dq _ _ _ qD1 _ ih =>
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ qD1')] using
      TwoRecipientCcaQueryBound.decQuery1 (dq := dq) (qD1 := qD1' - 1)
        fun out => ih out hRO h0 (by omega)

/-- A two-recipient ciphertext-anonymity adversary receiving `TwoRecipientAnonView T M` and
outputting a guess bit for recipient `w0` (`false`) versus `w1` (`true`). -/
structure TwoRecipientAnonAdversary (T : XiphosTypes) (M : ℕ) where
  /-- Adaptive adversary computation given `TwoRecipientAnonView T M`. -/
  run : TwoRecipientAnonView T M → TwoRecipientCcaAdversary T Bool
  /-- Per-oracle direct random-oracle query budget. -/
  qRO : XiphosOracleId → ℕ
  /-- `O_Dec^{U12}(w0, ·)` query budget. -/
  qD0 : ℕ
  /-- `O_Dec^{U12}(w1, ·)` query budget. -/
  qD1 : ℕ
  /-- Query budget certificate valid on every `TwoRecipientAnonView T M`. -/
  queryBound : ∀ view, TwoRecipientCcaQueryBound (run view) qRO qD0 qD1

/-- Swap the two recipients in a `TwoRecipientAnonAdversary`. -/
def TwoRecipientAnonAdversary.swap {T : XiphosTypes} {M : ℕ}
    (B : TwoRecipientAnonAdversary T M) : TwoRecipientAnonAdversary T M where
  run := fun view => (B.run view.swap).swap
  qRO := B.qRO
  qD0 := B.qD1
  qD1 := B.qD0
  queryBound := fun view => (B.queryBound view.swap).swap

/-! ## Dual compilers, real game, and ideal game -/

/-- Recipient wallet secret state `(s, matSeed, z)` bundled for outer sampling. -/
abbrev WalletSecrets (T : XiphosTypes) := T.SecretVec × T.Seed × T.Seed

/-- Compile a `TwoRecipientCcaAdversary` against real Game 0 `O_Dec^{U12}` for both recipients,
rejecting exact replay `dq = challenge` with `.botStage1` on both oracles. -/
def compileDualGame0 {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (w0 w1 : WalletSecrets T) (ivkC0 ivkC1 : T.ClassicalIvk) (challenge : DecapQuery T) :
    TwoRecipientCcaAdversary T α → MultiOracleComp (xiphosOracleSpec T) α
  | .pure a => .pure a
  | .roQuery i t k => .query i t fun r =>
      compileDualGame0 alg w0 w1 ivkC0 ivkC1 challenge (k r)
  | .decQuery false dq k =>
    if dq = challenge then
      compileDualGame0 alg w0 w1 ivkC0 ivkC1 challenge (k .botStage1)
    else
      decapU12Game0Comp alg w0.1 w0.2.1 w0.2.2 ivkC0 dq >>= fun out =>
        compileDualGame0 alg w0 w1 ivkC0 ivkC1 challenge (k out)
  | .decQuery true dq k =>
    if dq = challenge then
      compileDualGame0 alg w0 w1 ivkC0 ivkC1 challenge (k .botStage1)
    else
      decapU12Game0Comp alg w1.1 w1.2.1 w1.2.2 ivkC1 dq >>= fun out =>
        compileDualGame0 alg w0 w1 ivkC0 ivkC1 challenge (k out)

/-- Compile a `TwoRecipientCcaAdversary` with `w0` simulated by secret-free `simDecapU12Comp`
(using only `advFoLog`, `B`'s direct `H_FO` queries) and `w1` still using real Game 0
`decapU12Game0Comp`. -/
def compileDualSimW0Game0W1 {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (w1 : WalletSecrets T) (ivkC1 : T.ClassicalIvk) (challenge : DecapQuery T) :
    TwoRecipientCcaAdversary T α → List (T.Msg × T.PkHash × T.FoRand) →
      MultiOracleComp (xiphosOracleSpec T) α
  | .pure a, _ => .pure a
  | .roQuery .H_FO (m, pkh) k, advFoLog =>
    .query .H_FO (m, pkh) fun r =>
      compileDualSimW0Game0W1 alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge
        (k r) ((m, pkh, r) :: advFoLog)
  | .roQuery i t k, advFoLog =>
    .query i t fun r =>
      compileDualSimW0Game0W1 alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge (k r) advFoLog
  | .decQuery false dq k, advFoLog =>
    if dq = challenge then
      compileDualSimW0Game0W1 alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge (k .botStage1) advFoLog
    else
      simDecapU12Comp alg pubKeys0 pubPkh0 ivkC0 advFoLog dq >>= fun out =>
        compileDualSimW0Game0W1 alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge (k out) advFoLog
  | .decQuery true dq k, advFoLog =>
    if dq = challenge then
      compileDualSimW0Game0W1 alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge (k .botStage1) advFoLog
    else
      decapU12Game0Comp alg w1.1 w1.2.1 w1.2.2 ivkC1 dq >>= fun out =>
        compileDualSimW0Game0W1 alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge (k out) advFoLog

/-- Variant of `compileDualSimW0Game0W1` that additionally answers `dq = dummyChal` on `w1` with
`.botStage1`, matching `compileCcaGame0` inside `unifiedGame0Dist`. -/
def compileDualSimW0Game0W1Guard {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (w1 : WalletSecrets T) (ivkC1 : T.ClassicalIvk) (challenge dummyChal : DecapQuery T) :
    TwoRecipientCcaAdversary T α → List (T.Msg × T.PkHash × T.FoRand) →
      MultiOracleComp (xiphosOracleSpec T) α
  | .pure a, _ => .pure a
  | .roQuery .H_FO (m, pkh) k, advFoLog =>
    .query .H_FO (m, pkh) fun r =>
      compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge dummyChal
        (k r) ((m, pkh, r) :: advFoLog)
  | .roQuery i t k, advFoLog =>
    .query i t fun r =>
      compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge dummyChal
        (k r) advFoLog
  | .decQuery false dq k, advFoLog =>
    if dq = challenge then
      compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge dummyChal
        (k .botStage1) advFoLog
    else
      simDecapU12Comp alg pubKeys0 pubPkh0 ivkC0 advFoLog dq >>= fun out =>
        compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge dummyChal
          (k out) advFoLog
  | .decQuery true dq k, advFoLog =>
    if dq = challenge then
      compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge dummyChal
        (k .botStage1) advFoLog
    else if dq = dummyChal then
      compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge dummyChal
        (k .botStage1) advFoLog
    else
      decapU12Game0Comp alg w1.1 w1.2.1 w1.2.2 ivkC1 dq >>= fun out =>
        compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge dummyChal
          (k out) advFoLog

/-- Compile a `TwoRecipientCcaAdversary` with **both** recipients simulated by secret-free
`simDecapU12Comp`, sharing one `advFoLog` of direct `H_FO` queries (zero access to `s0, s1`). -/
def compileDualSim {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (pubKeys1 : Fin M → T.Div × T.Pk) (pubPkh1 : Fin M → T.PkHash) (ivkC1 : T.ClassicalIvk)
    (challenge : DecapQuery T) :
    TwoRecipientCcaAdversary T α → List (T.Msg × T.PkHash × T.FoRand) →
      MultiOracleComp (xiphosOracleSpec T) α
  | .pure a, _ => .pure a
  | .roQuery .H_FO (m, pkh) k, advFoLog =>
    .query .H_FO (m, pkh) fun r =>
      compileDualSim alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge
        (k r) ((m, pkh, r) :: advFoLog)
  | .roQuery i t k, advFoLog =>
    .query i t fun r =>
      compileDualSim alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge (k r) advFoLog
  | .decQuery false dq k, advFoLog =>
    if dq = challenge then
      compileDualSim alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge
        (k .botStage1) advFoLog
    else
      simDecapU12Comp alg pubKeys0 pubPkh0 ivkC0 advFoLog dq >>= fun out =>
        compileDualSim alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge (k out) advFoLog
  | .decQuery true dq k, advFoLog =>
    if dq = challenge then
      compileDualSim alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge
        (k .botStage1) advFoLog
    else
      simDecapU12Comp alg pubKeys1 pubPkh1 ivkC1 advFoLog dq >>= fun out =>
        compileDualSim alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge (k out) advFoLog

/-- Variant of `compileDualSim` that additionally answers `dq = dummyChal` on `w1` with
`.botStage1`, matching `compileCcaGame2` inside `unifiedGame3Dist`. -/
def compileDualSimGuard {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (pubKeys1 : Fin M → T.Div × T.Pk) (pubPkh1 : Fin M → T.PkHash) (ivkC1 : T.ClassicalIvk)
    (challenge dummyChal : DecapQuery T) :
    TwoRecipientCcaAdversary T α → List (T.Msg × T.PkHash × T.FoRand) →
      MultiOracleComp (xiphosOracleSpec T) α
  | .pure a, _ => .pure a
  | .roQuery .H_FO (m, pkh) k, advFoLog =>
    .query .H_FO (m, pkh) fun r =>
      compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge dummyChal
        (k r) ((m, pkh, r) :: advFoLog)
  | .roQuery i t k, advFoLog =>
    .query i t fun r =>
      compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge dummyChal
        (k r) advFoLog
  | .decQuery false dq k, advFoLog =>
    if dq = challenge then
      compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge dummyChal
        (k .botStage1) advFoLog
    else
      simDecapU12Comp alg pubKeys0 pubPkh0 ivkC0 advFoLog dq >>= fun out =>
        compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge dummyChal
          (k out) advFoLog
  | .decQuery true dq k, advFoLog =>
    if dq = challenge then
      compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge dummyChal
        (k .botStage1) advFoLog
    else if dq = dummyChal then
      compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge dummyChal
        (k .botStage1) advFoLog
    else
      simDecapU12Comp alg pubKeys1 pubPkh1 ivkC1 advFoLog dq >>= fun out =>
        compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge dummyChal
          (k out) advFoLog

/-- Lift a `MultiOracleComp` into a `CcaAdversary` that issues only direct oracle queries. -/
def liftRoToCca {T : XiphosTypes} {α : Type} :
    MultiOracleComp (xiphosOracleSpec T) α → CcaAdversary T α
  | .pure a => .pure a
  | .query i t k => .roQuery i t fun r => liftRoToCca (k r)

/-- Bind helper on `CcaAdversary` used to sequence lifted oracle computations. -/
def anonCcaBind {T : XiphosTypes} {α β : Type} :
    CcaAdversary T α → (α → CcaAdversary T β) → CcaAdversary T β
  | .pure a, f => f a
  | .roQuery i t k, f => .roQuery i t fun r => anonCcaBind (k r) f
  | .decQuery dq k, f => .decQuery dq fun out => anonCcaBind (k out) f

/-- Lift a `MultiOracleComp` into a `CcaAdversary` followed by a continuation. -/
def liftRoBindCca {T : XiphosTypes} {α β : Type} (c : MultiOracleComp (xiphosOracleSpec T) α)
    (f : α → CcaAdversary T β) : CcaAdversary T β :=
  anonCcaBind (liftRoToCca c) f

/-- Per-query budget for `decapU12Game0Comp`: at most `1` query to every oracle. -/
def decap0UnitBudget : XiphosOracleId → ℕ := fun _ => 1

/-- Budget for `toW0UnifiedAdv` fed into `unified_game04_hop_prob_le` on recipient `w0`. -/
def anonW0Budget (M : ℕ) (qRO : XiphosOracleId → ℕ) (qD1 : ℕ) : XiphosOracleId → ℕ
  | .H_div => M + qRO .H_div + qD1
  | i => qRO i + qD1

/-- Budget for `toW1SimW0Adv` fed into `unified_game01_hop_prob_le` and
`unified_game13_hop_prob_le` on recipient `w1`. -/
def anonW1Budget (M : ℕ) (qRO : XiphosOracleId → ℕ) (qD0 : ℕ) : XiphosOracleId → ℕ
  | .H_pk => M + qRO .H_pk
  | .H_ct => qRO .H_ct + qD0
  | .H_ss => qRO .H_ss + qD0
  | .H_KDF => qRO .H_KDF + qD0
  | i => qRO i

/-- Budget for `compileDualSimW0Game0W1` after querying `M` keys of `w0` and `M` seeds of `w1`. -/
def anonCleanBudget (M : ℕ) (qRO : XiphosOracleId → ℕ) (qD0 qD1 : ℕ) : XiphosOracleId → ℕ
  | .H_div => M + qRO .H_div + qD1
  | .H_ct => qRO .H_ct + qD0 + qD1
  | .H_ss => qRO .H_ss + qD0 + qD1
  | .H_KDF => qRO .H_KDF + qD0 + qD1
  | .H_pk => M + qRO .H_pk + qD1
  | .H_FO => qRO .H_FO + qD1
  | .H_fb => qRO .H_fb + qD1

/-- Budget for `compileDualSim` after querying `M` keys of `w0` and `M` keys of `w1`. -/
def anonDualSimBudget (M : ℕ) (qRO : XiphosOracleId → ℕ) (qD0 qD1 : ℕ) : XiphosOracleId → ℕ
  | .H_div => qRO .H_div
  | .H_ct => qRO .H_ct + qD0 + qD1
  | .H_ss => qRO .H_ss + qD0 + qD1
  | .H_KDF => qRO .H_KDF + qD0 + qD1
  | .H_pk => M + M + qRO .H_pk
  | .H_FO => qRO .H_FO
  | .H_fb => qRO .H_fb

/-- `decapU12Game0Comp` satisfies `QueryBound decap0UnitBudget`. -/
theorem decapU12Game0Comp_queryBound {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    (decapU12Game0Comp alg s matSeed z ivkC q).QueryBound decap0UnitBudget := by
  dsimp only [decapU12Game0Comp]
  refine (MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query fun _ =>
    MultiOracleComp.QueryBound.query (q := fun _ => 0) fun _ => by
      cases alg.aeadDecrypt _ _ with
      | none => exact MultiOracleComp.QueryBound.pure _ _
      | some pt =>
        dsimp only
        split_ifs
        · cases alg.checkNote ivkC q.epk pt <;> exact MultiOracleComp.QueryBound.pure _ _
        · exact MultiOracleComp.QueryBound.pure _ _).mono
    fun j => by cases j <;> simp [Function.update, decap0UnitBudget]

/-- `queryDivSeedsFin matSeed m divs` makes `m` queries to `.H_div` and `0` elsewhere. -/
theorem queryDivSeedsFin_queryBound {T : XiphosTypes} (matSeed : T.Seed) :
    ∀ (m : ℕ) (divs : Fin m → T.Div),
      (queryDivSeedsFin matSeed m divs).QueryBound (fun i => if i = .H_div then m else 0)
  | 0, _ => MultiOracleComp.QueryBound.pure _ _
  | m + 1, divs => by
    dsimp only [queryDivSeedsFin]
    refine (MultiOracleComp.QueryBound.query fun (rhoLast : T.Seed) =>
      (queryDivSeedsFin_queryBound matSeed m (Fin.init divs)).bind fun rhoInit =>
        MultiOracleComp.QueryBound.pure (α := Fin (m + 1) → T.Seed)
          (Fin.snoc (α := fun _ => T.Seed) rhoInit rhoLast) (fun _ => 0)).mono
      fun j => by cases j <;> simp [Function.update]

/-- `anonCcaBind` adds the query budgets of its prefix and continuation. -/
theorem anonCcaBind_queryBound {T : XiphosTypes} {α β : Type}
    {A : CcaAdversary T α} {f : α → CcaAdversary T β}
    {q1 q2 : XiphosOracleId → ℕ} {d1 d2 : ℕ}
    (h1 : CcaQueryBound A q1 d1) (h2 : ∀ a, CcaQueryBound (f a) q2 d2) :
    CcaQueryBound (anonCcaBind A f) (fun i => q1 i + q2 i) (d1 + d2) := by
  induction h1 with
  | pure a _ _ => exact (h2 a).mono (fun _ => by simp) (by simp)
  | @roQuery i t _ q1 d1 _ ih =>
    exact (CcaQueryBound.roQuery (t := t) ih).mono
      (fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj])
      (by omega)
  | @decQuery dq _ _ _ _ ih =>
    exact (CcaQueryBound.decQuery (q := dq) ih).mono (fun _ => le_rfl) (by omega)

/-- `liftRoToCca` preserves `QueryBound` with zero decryption queries. -/
theorem liftRoToCca_queryBound {T : XiphosTypes} {α : Type}
    {c : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (h : c.QueryBound q) : CcaQueryBound (liftRoToCca c) q 0 := by
  induction h with
  | pure a q => exact CcaQueryBound.pure a q 0
  | query _ ih => exact CcaQueryBound.roQuery ih

/-- `compileCcaGame0` running `liftRoBindCca c f` equals `c >>= compileCcaGame0 f`. -/
theorem compileCcaGame0_liftRoBind {T : XiphosTypes} {α β : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (c : MultiOracleComp (xiphosOracleSpec T) α) (f : α → CcaAdversary T β) :
    compileCcaGame0 alg s matSeed z ivkC challenge (liftRoBindCca c f) =
      c >>= fun a => compileCcaGame0 alg s matSeed z ivkC challenge (f a) := by
  induction c with
  | pure a => rfl
  | query i t k ih =>
    change MultiOracleComp.query i t
      (fun r => compileCcaGame0 alg s matSeed z ivkC challenge (liftRoBindCca (k r) f)) =
      MultiOracleComp.query i t
      (fun r => k r >>= fun a => compileCcaGame0 alg s matSeed z ivkC challenge (f a))
    exact congrArg _ (funext ih)

/-- `compileCcaGame2` running `liftRoBindCca c f` agrees with `c >>= compileCcaGame2 f`
whenever `c` makes zero `.H_FO` queries. -/
theorem compileCcaGame2_liftRoBind_noFo {T : XiphosTypes} {M : ℕ} {α β : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {c : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : c.QueryBound q) (h0 : q .H_FO = 0)
    (f : α → CcaAdversary T β) (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    compileCcaGame2 alg pubKeys pubPkh ivkC challenge (liftRoBindCca c f) advFoLog =
      c >>= fun a => compileCcaGame2 alg pubKeys pubPkh ivkC challenge (f a) advFoLog := by
  induction hq with
  | pure a _ => rfl
  | @query i t k q _ ih =>
    have hne : i ≠ .H_FO := by rintro rfl; simp at h0
    have hq' : q .H_FO = 0 := by rwa [Function.update_of_ne (Ne.symm hne)] at h0
    cases i with
    | H_FO => exact absurd rfl hne
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact congrArg _ (funext fun r => ih r hq')

/-- `compileDualSimW0Game0W1` obeys `QueryBound (anonCleanBudget 0 qRO qD0 qD1)`. -/
theorem compileDualSimW0Game0W1_queryBound {T : XiphosTypes} {M : ℕ} {α : Type}
    (alg : XiphosAlg T) (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash)
    (ivkC0 : T.ClassicalIvk) (w1 : WalletSecrets T) (ivkC1 : T.ClassicalIvk)
    (challenge : DecapQuery T) {A : TwoRecipientCcaAdversary T α}
    {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
    (hq : TwoRecipientCcaQueryBound A qRO qD0 qD1)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    (compileDualSimW0Game0W1 alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge A advFoLog).QueryBound
      (anonCleanBudget 0 qRO qD0 qD1) := by
  induction hq generalizing advFoLog with
  | pure a _ _ _ => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i t _ _ _ _ _ ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      exact (MultiOracleComp.QueryBound.query fun r => ih r ((m, pkh, r) :: advFoLog)).mono
        fun j => by cases j <;> simp [Function.update, anonCleanBudget]
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact (MultiOracleComp.QueryBound.query fun r => ih r advFoLog).mono
        fun j => by cases j <;> simp [Function.update, anonCleanBudget]
  | @decQuery0 dq _ _ _ _ _ ih =>
    dsimp only [compileDualSimW0Game0W1]
    split_ifs
    · exact (ih .botStage1 advFoLog).mono fun j => by
        cases j <;> simp [anonCleanBudget]
    · exact ((simDecapU12Comp_queryBound alg pubKeys0 pubPkh0 ivkC0 advFoLog dq).bind
        fun out => ih out advFoLog).mono
        fun j => by cases j <;> simp [simDecapUnitBudget, anonCleanBudget] <;> omega
  | @decQuery1 dq _ _ _ _ _ ih =>
    dsimp only [compileDualSimW0Game0W1]
    split_ifs
    · exact (ih .botStage1 advFoLog).mono fun j => by
        cases j <;> simp [anonCleanBudget]
    · exact ((decapU12Game0Comp_queryBound alg w1.1 w1.2.1 w1.2.2 ivkC1 dq).bind
        fun out => ih out advFoLog).mono
        fun j => by cases j <;> simp [decap0UnitBudget, anonCleanBudget] <;> omega

/-- `compileDualSim` obeys `QueryBound (anonDualSimBudget 0 qRO qD0 qD1)`. -/
theorem compileDualSim_queryBound {T : XiphosTypes} {M : ℕ} {α : Type}
    (alg : XiphosAlg T) (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash)
    (ivkC0 : T.ClassicalIvk) (pubKeys1 : Fin M → T.Div × T.Pk) (pubPkh1 : Fin M → T.PkHash)
    (ivkC1 : T.ClassicalIvk) (challenge : DecapQuery T) {A : TwoRecipientCcaAdversary T α}
    {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
    (hq : TwoRecipientCcaQueryBound A qRO qD0 qD1)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    (compileDualSim alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1 challenge A
      advFoLog).QueryBound (anonDualSimBudget 0 qRO qD0 qD1) := by
  induction hq generalizing advFoLog with
  | pure a _ _ _ => exact MultiOracleComp.QueryBound.pure a _
  | @roQuery i t _ _ _ _ _ ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      exact (MultiOracleComp.QueryBound.query fun r => ih r ((m, pkh, r) :: advFoLog)).mono
        fun j => by cases j <;> simp [Function.update, anonDualSimBudget]
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact (MultiOracleComp.QueryBound.query fun r => ih r advFoLog).mono
        fun j => by cases j <;> simp [Function.update, anonDualSimBudget]
  | @decQuery0 dq _ _ _ _ _ ih =>
    dsimp only [compileDualSim]
    split_ifs
    · exact (ih .botStage1 advFoLog).mono fun j => by
        cases j <;> simp [anonDualSimBudget]
    · exact ((simDecapU12Comp_queryBound alg pubKeys0 pubPkh0 ivkC0 advFoLog dq).bind
        fun out => ih out advFoLog).mono
        fun j => by cases j <;> simp [simDecapUnitBudget, anonDualSimBudget] <;> omega
  | @decQuery1 dq _ _ _ _ _ ih =>
    dsimp only [compileDualSim]
    split_ifs
    · exact (ih .botStage1 advFoLog).mono fun j => by
        cases j <;> simp [anonDualSimBudget]
    · exact ((simDecapU12Comp_queryBound alg pubKeys1 pubPkh1 ivkC1 advFoLog dq).bind
        fun out => ih out advFoLog).mono
        fun j => by cases j <;> simp [simDecapUnitBudget, anonDualSimBudget] <;> omega

/-- Real single-`(matSeed0, matSeed1)` two-recipient Game 0 computation. -/
def toDualGame0Comp {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (w0 w1 : WalletSecrets T) (mStar : T.Msg) (b : Bool)
    (B : TwoRecipientAnonAdversary T M) : MultiOracleComp (xiphosOracleSpec T) Bool :=
  queryDivSeedsFin w0.2.1 M cfg.diversifiers0 >>= fun rho0 =>
  queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 =>
  let inst0 : MLWRInstance T.Seed Sample M :=
    (rho0, fun j => cfg.pke.keyCfg.roundProd (cfg.genMat (rho0 j)) w0.1)
  let inst1 : MLWRInstance T.Seed Sample M :=
    (rho1, fun j => cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) w1.1)
  let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (rho0 j) (inst0.2 j)
  let pk1s : Fin M → T.Pk := fun j => cfg.encodePk (rho1 j) (inst1.2 j)
  let pkStar := if b then pk1s cfg.challengeIdx1 else pk0s cfg.challengeIdx0
  .query .H_pk pkStar fun pkhStar =>
  .query .H_FO (mStar, pkhStar) fun rStar =>
  let ctRaw :=
    if b then
      cfg.pke.encrypt (cfg.genMat (rho1 cfg.challengeIdx1)) (inst1.2 cfg.challengeIdx1)
        (cfg.genSecret rStar) mStar
    else
      cfg.pke.encrypt (cfg.genMat (rho0 cfg.challengeIdx0)) (inst0.2 cfg.challengeIdx0)
        (cfg.genSecret rStar) mStar
  let ctStar := cfg.encodeCt ctRaw
  .query .H_ct ctStar fun cthStar =>
  .query .H_ss (mStar, cthStar) fun ssStar =>
  let ecdhSS := cfg.alg.kaAgree (if b then cfg.ivkC1 else cfg.ivkC0) cfg.epkStar
  .query .H_KDF (ecdhSS, cfg.epkStar, ssStar) fun kStar =>
  let view : TwoRecipientAnonView T M :=
    { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
      diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
      challenge := { epk := cfg.epkStar
                     aeadCt := cfg.alg.aeadEncrypt kStar (cfg.challengePt b)
                     ctX := ctStar } }
  compileDualGame0 cfg.alg w0 w1 cfg.ivkC0 cfg.ivkC1 view.challenge (B.run view)

/-- Sampling distribution for one wallet's secret triple `(s, matSeed, z)`. -/
noncomputable def walletSecretsDist {T : XiphosTypes}
    (secretDist : PMF T.SecretVec) : PMF (WalletSecrets T) :=
  secretDist.bind fun s =>
    (uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).map fun z => (s, matSeed, z)

/-- Outer uniform context `(inst0, u, v, kStar)` for recipient `w0` after replacing `w0` via
`unified_game04_hop_prob_le`. -/
noncomputable def anonW0OuterDist {T : XiphosTypes} (Sample CtU CtTag : Type)
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtTag] [Nonempty CtTag] (M : ℕ) :
    PMF (MLWRInstance T.Seed Sample M × CtU × CtTag × T.AeadKey) :=
  (mlwrUniformDist T.Seed Sample M).bind fun inst0 =>
    (uniform CtU).bind fun u =>
      (uniform CtTag).bind fun v =>
        (uniform T.AeadKey).map fun kStar => (inst0, u, v, kStar)

section DualGames

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

/-- **Real two-recipient ciphertext-anonymity Game 0 (`twoRecipientAnonGameDist`).** Samples
independent `(s0, matSeed0, z0)`, `(s1, matSeed1, z1)`, and `mStar`, derives all `2M` public keys
via `H_div`, computes the challenge triple for recipient `w_b`, exposes both recipients' public
keys and classical `ivkC0, ivkC1` in `TwoRecipientAnonView`, and runs `B` with shared access to all
seven random oracles and both `O_Dec^{U12}` oracles (excluding exact replay `dq = challenge`). -/
noncomputable def twoRecipientAnonGameDist
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) (b : Bool) : PMF Bool :=
  (walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w0 =>
    (walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
      (uniform T.Msg).bind fun mStar =>
        ((toDualGame0Comp cfg w0 w1 mStar b B).runRandom []).map Prod.fst

/-- Distinguishing advantage `pmfDist` between recipient `w0` (`false`) and `w1` (`true`). -/
noncomputable def twoRecipientAnonAdvantage
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) : ℝ≥0∞ :=
  pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientAnonGameDist cfg B true)

/-- **Ideal two-recipient anonymity game (`twoRecipientIdealDist`).** Both recipients' `M` public
keys and the raw challenge ciphertext `(u, v)` are independent uniform samples, `k*` is independent
uniform, `challenge.aeadCt = aeadEncrypt k* (challengePt b)`, and both decryption oracles are
simulated by secret-free `simDecapU12Comp` sharing `B`'s direct `H_FO` queries. -/
noncomputable def twoRecipientIdealDist
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) (b : Bool) : PMF Bool :=
  (mlwrUniformDist T.Seed Sample M).bind fun inst0 =>
    (mlwrUniformDist T.Seed Sample M).bind fun inst1 =>
      (uniform CtU).bind fun u =>
        (uniform CtTag).bind fun v =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
              let pk1s : Fin M → T.Pk := fun j => cfg.encodePk (inst1.1 j) (inst1.2 j)
              let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
              let pubKeys1 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers1 j, pk1s j)
              let ctStar := cfg.encodeCt (u, v)
              let chal : DecapQuery T :=
                { epk := cfg.epkStar
                  aeadCt := cfg.alg.aeadEncrypt kStar (cfg.challengePt b)
                  ctX := ctStar }
              let view : TwoRecipientAnonView T M :=
                { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
                  diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
                  challenge := chal }
              let comp :=
                queryPubPkhFin M pk0s >>= fun pubPkh0 =>
                queryPubPkhFin M pk1s >>= fun pubPkh1 =>
                  compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
                    pubKeys1 pubPkh1 cfg.ivkC1 chal (B.run view) []
              (comp.runRandom [⟨⟨.H_ct, ctStar⟩, cthStar⟩]).map Prod.fst

/-- State carried by the AEAD IND-CPA adversary built from `twoRecipientIdealDist`. -/
abbrev IdealAnonAeadState (T : XiphosTypes) (Sample CtU CtTag : Type) (M : ℕ) :=
  MLWRInstance T.Seed Sample M × MLWRInstance T.Seed Sample M × (CtU × CtTag) × T.CtHash

/-- AEAD IND-CPA adversary extracted from `twoRecipientIdealDist`. -/
noncomputable def anonIdealAeadAdversary
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) :
    AeadIndCpaAdversary (IdealAnonAeadState T Sample CtU CtTag M) T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist T.Seed Sample M).bind fun inst0 =>
      (mlwrUniformDist T.Seed Sample M).bind fun inst1 =>
        (uniform CtU).bind fun u =>
          (uniform CtTag).bind fun v =>
            (uniform T.CtHash).map fun cthStar =>
              (cfg.pt0, cfg.pt1, (inst0, inst1, (u, v), cthStar))
  guess := fun ⟨inst0, inst1, ⟨u, v⟩, cthStar⟩ aeadCt =>
    let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
    let pk1s : Fin M → T.Pk := fun j => cfg.encodePk (inst1.1 j) (inst1.2 j)
    let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
    let pubKeys1 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers1 j, pk1s j)
    let ctStar := cfg.encodeCt (u, v)
    let chal : DecapQuery T := { epk := cfg.epkStar, aeadCt := aeadCt, ctX := ctStar }
    let view : TwoRecipientAnonView T M :=
      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
        diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
        challenge := chal }
    let comp :=
      queryPubPkhFin M pk0s >>= fun pubPkh0 =>
      queryPubPkhFin M pk1s >>= fun pubPkh1 =>
        compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
          pubKeys1 pubPkh1 cfg.ivkC1 chal (B.run view) []
    (comp.runRandom [⟨⟨.H_ct, ctStar⟩, cthStar⟩]).map Prod.fst

/-- Exact equality between `twoRecipientIdealDist` and `aeadIndCpaGame` of
`anonIdealAeadAdversary`. -/
theorem twoRecipientIdealDist_eq_aeadIndCpaGame
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) (b : Bool) :
    twoRecipientIdealDist cfg B b =
      aeadIndCpaGame cfg.aeadScheme (anonIdealAeadAdversary cfg B) b := by
  simp [twoRecipientIdealDist, aeadIndCpaGame, anonIdealAeadAdversary,
    TwoRecipientAnonConfig.aeadScheme, TwoRecipientAnonConfig.challengePt,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- When `cfg.pt0 = cfg.pt1`, `twoRecipientIdealDist` is identically distributed for both
challenge bits. -/
theorem twoRecipientIdealDist_eq_of_pt_eq
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) (hpt : cfg.pt0 = cfg.pt1) :
    twoRecipientIdealDist cfg B false = twoRecipientIdealDist cfg B true := by
  simp [twoRecipientIdealDist, TwoRecipientAnonConfig.challengePt, hpt]

/-- Intermediate distribution after cross-recipient `H_FO` pruning: `w0` is uniform and simulated
by `simDecapU12Comp` using only `B`'s direct `H_FO` queries, while `w1` still uses real Game 0
`decapU12Game0Comp`. -/
noncomputable def anonCleanDist
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) : PMF Bool :=
  (anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
    (walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
      let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
      let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
      let chal : DecapQuery T :=
        { epk := cfg.epkStar
          aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0
          ctX := cfg.encodeCt (u, v) }
      let comp :=
        queryPubPkhFin M pk0s >>= fun pubPkh0 =>
        queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 =>
          let pk1s : Fin M → T.Pk := fun j =>
            cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) w1.1)
          let view : TwoRecipientAnonView T M :=
            { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
              diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
              challenge := chal }
          compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1 chal
            (B.run view) []
      (comp.runRandom []).map Prod.fst

/-- Intermediate distribution after removing `w1`'s dummy challenge: `w0` is uniform, `w1` uses
real MLWR keys, and both decryption oracles are simulated by secret-free `simDecapU12Comp`. -/
noncomputable def anonDualSimDist
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) : PMF Bool :=
  (anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
    (mlwrRealDist cfg.toUnifiedConfig1.cfg.seededPke.keyCfg M).bind fun inst1 =>
      let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
      let pk1s : Fin M → T.Pk := fun j => cfg.encodePk (inst1.1 j) (inst1.2 j)
      let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
      let pubKeys1 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers1 j, pk1s j)
      let chal : DecapQuery T :=
        { epk := cfg.epkStar
          aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0
          ctX := cfg.encodeCt (u, v) }
      let view : TwoRecipientAnonView T M :=
        { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
          diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
          challenge := chal }
      let comp :=
        queryPubPkhFin M pk0s >>= fun pubPkh0 =>
        queryPubPkhFin M pk1s >>= fun pubPkh1 =>
          compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
            pubKeys1 pubPkh1 cfg.ivkC1 chal (B.run view) []
      (comp.runRandom []).map Prod.fst

/-- One-shot `M`-block seeded MLWR distinguisher for replacing `w1`'s keys with uniform samples. -/
noncomputable def anonW1KeysDist
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) : MLWRDistinguisher T.Seed Sample M where
  run inst1 :=
    (anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
      let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
      let pk1s : Fin M → T.Pk := fun j => cfg.encodePk (inst1.1 j) (inst1.2 j)
      let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
      let pubKeys1 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers1 j, pk1s j)
      let chal : DecapQuery T :=
        { epk := cfg.epkStar
          aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0
          ctX := cfg.encodeCt (u, v) }
      let view : TwoRecipientAnonView T M :=
        { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
          diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
          challenge := chal }
      let comp :=
        queryPubPkhFin M pk0s >>= fun pubPkh0 =>
        queryPubPkhFin M pk1s >>= fun pubPkh1 =>
          compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
            pubKeys1 pubPkh1 cfg.ivkC1 chal (B.run view) []
      (comp.runRandom []).map Prod.fst

end DualGames

/-! ## Random-oracle commutation, log-hit bounds, and `advFoLog` filtering -/

section Helpers

variable {T : XiphosTypes}

/-- Two distinct-oracle queries commute under `runRandom` after projecting out the return value. -/
private theorem runRandom_fst_query_comm {α : Type}
    {i₁ i₂ : XiphosOracleId} (hne : i₁ ≠ i₂)
    (t₁ : (xiphosOracleSpec T).domain i₁) (t₂ : (xiphosOracleSpec T).domain i₂)
    (k : (xiphosOracleSpec T).range i₁ → (xiphosOracleSpec T).range i₂ →
      MultiOracleComp (xiphosOracleSpec T) α)
    (log : (xiphosOracleSpec T).Log) :
    ((MultiOracleComp.query i₁ t₁ fun r₁ =>
      MultiOracleComp.query i₂ t₂ fun r₂ => k r₁ r₂).runRandom log).map Prod.fst =
    ((MultiOracleComp.query i₂ t₂ fun r₂ =>
      MultiOracleComp.query i₁ t₁ fun r₁ => k r₁ r₂).runRandom log).map Prod.fst := by
  have hneq : (⟨i₁, t₁⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i₂, t₂⟩ :=
    fun h => hne (congrArg Sigma.fst h)
  cases h1 : log.dlookup ⟨i₁, t₁⟩ <;> cases h2 : log.dlookup ⟨i₂, t₂⟩
  · simp only [MultiOracleComp.runRandom, h1, h2, dlookup_cons_ne' hneq,
      dlookup_cons_ne' (Ne.symm hneq), PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r₂ => congrArg _ (funext fun r₁ => ?_))
    exact runRandom_fst_congr (k r₁ r₂) fun x => by
      by_cases hx1 : x = ⟨i₁, t₁⟩
      · subst hx1; simp [dlookup_cons_ne' hneq]
      · by_cases hx2 : x = ⟨i₂, t₂⟩
        · subst hx2; simp [dlookup_cons_ne' (Ne.symm hneq)]
        · simp [dlookup_cons_ne' hx1, dlookup_cons_ne' hx2]
  · simp [MultiOracleComp.runRandom, h1, h2, dlookup_cons_ne' (Ne.symm hneq)]
  · simp [MultiOracleComp.runRandom, h1, h2, dlookup_cons_ne' hneq]
  · simp [MultiOracleComp.runRandom, h1, h2]

/-- A query to `i₀` commutes past any computation making zero queries to `i₀`. -/
private theorem runRandom_fst_query_comm_comp {α β : Type}
    {i₀ : XiphosOracleId} (t₀ : (xiphosOracleSpec T).domain i₀)
    (c : MultiOracleComp (xiphosOracleSpec T) α)
    {q : XiphosOracleId → ℕ} (hq : c.QueryBound q) (h0 : q i₀ = 0)
    (f : (xiphosOracleSpec T).range i₀ → α → MultiOracleComp (xiphosOracleSpec T) β)
    (log : (xiphosOracleSpec T).Log) :
    ((MultiOracleComp.query i₀ t₀ fun r₀ => c >>= f r₀).runRandom log).map Prod.fst =
    ((c >>= fun a => MultiOracleComp.query i₀ t₀ fun r₀ => f r₀ a).runRandom log).map Prod.fst := by
  induction hq generalizing log with
  | pure a _ => rfl
  | @query i t k q _ ih =>
    have hne : i ≠ i₀ := by rintro rfl; simp only [Function.update_self] at h0; omega
    have hqi : q i₀ = 0 := by rwa [Function.update_of_ne (Ne.symm hne)] at h0
    change ((MultiOracleComp.query i₀ t₀ fun r₀ =>
        MultiOracleComp.query i t fun r => k r >>= f r₀).runRandom log).map Prod.fst =
      ((MultiOracleComp.query i t fun r =>
        k r >>= fun a => MultiOracleComp.query i₀ t₀ fun r₀ => f r₀ a).runRandom log).map Prod.fst
    refine (runRandom_fst_query_comm (Ne.symm hne) t₀ t
      (fun r₀ r => k r >>= f r₀) log).trans ?_
    cases hlook : log.dlookup ⟨i, t⟩ with
    | some r =>
      rw [runRandom_query_some hlook, runRandom_query_some hlook]
      exact ih r hqi log
    | none =>
      rw [runRandom_query_none hlook, runRandom_query_none hlook, PMF.map_bind, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r hqi _)

/-- Two computations with disjoint oracle supports commute under `runRandom` on `Prod.fst`. -/
private theorem runRandom_fst_comp_comm {α₁ α₂ β : Type}
    (c₁ : MultiOracleComp (xiphosOracleSpec T) α₁)
    (c₂ : MultiOracleComp (xiphosOracleSpec T) α₂)
    {q₁ q₂ : XiphosOracleId → ℕ}
    (hq₁ : c₁.QueryBound q₁) (hq₂ : c₂.QueryBound q₂)
    (hdisj : ∀ i, q₁ i = 0 ∨ q₂ i = 0)
    (f : α₁ → α₂ → MultiOracleComp (xiphosOracleSpec T) β)
    (log : (xiphosOracleSpec T).Log) :
    ((c₁ >>= fun a₁ => c₂ >>= fun a₂ => f a₁ a₂).runRandom log).map Prod.fst =
    ((c₂ >>= fun a₂ => c₁ >>= fun a₁ => f a₁ a₂).runRandom log).map Prod.fst := by
  induction hq₁ generalizing log with
  | pure a₁ _ => rfl
  | @query i t k q₁ _ ih =>
    have hq₂i : q₂ i = 0 := (hdisj i).resolve_left (by simp)
    have hdisj' : ∀ j, q₁ j = 0 ∨ q₂ j = 0 := fun j =>
      if hj : j = i then Or.inr (hj ▸ hq₂i)
      else by simpa [Function.update_of_ne hj] using hdisj j
    change ((MultiOracleComp.query i t fun r =>
        k r >>= fun a₁ => c₂ >>= fun a₂ => f a₁ a₂).runRandom log).map Prod.fst =
      ((c₂ >>= fun a₂ =>
        MultiOracleComp.query i t fun r => k r >>= fun a₁ => f a₁ a₂).runRandom log).map Prod.fst
    have hstep := runRandom_fst_query_comm_comp t c₂ hq₂ hq₂i
      (fun r a₂ => k r >>= fun a₁ => f a₁ a₂) log
    cases hlook : log.dlookup ⟨i, t⟩ with
    | some r =>
      rw [runRandom_query_some hlook]
      refine (ih r hdisj' log).trans ?_
      have := hstep
      rw [runRandom_query_some hlook] at this
      exact this
    | none =>
      rw [runRandom_query_none hlook, PMF.map_bind]
      trans ((uniform ((xiphosOracleSpec T).range i)).bind fun r =>
        ((c₂ >>= fun a₂ => k r >>= fun a₁ => f a₁ a₂).runRandom (⟨⟨i, t⟩, r⟩ :: log)).map Prod.fst)
      · exact congrArg _ (funext fun r => ih r hdisj' _)
      · rw [← PMF.map_bind, ← runRandom_query_none hlook]
        exact hstep

/-- Two queries to the same oracle commute under `runRandom` after dropping the final log. -/
private theorem runRandom_fst_query_same_comm {α : Type}
    (i : XiphosOracleId) (t₁ t₂ : (xiphosOracleSpec T).domain i)
    (k : (xiphosOracleSpec T).range i → (xiphosOracleSpec T).range i →
      MultiOracleComp (xiphosOracleSpec T) α)
    (log : (xiphosOracleSpec T).Log) :
    ((MultiOracleComp.query i t₁ fun r₁ =>
      MultiOracleComp.query i t₂ fun r₂ => k r₁ r₂).runRandom log).map Prod.fst =
    ((MultiOracleComp.query i t₂ fun r₂ =>
      MultiOracleComp.query i t₁ fun r₁ => k r₁ r₂).runRandom log).map Prod.fst := by
  by_cases ht : t₁ = t₂
  · subst ht
    cases h1 : log.dlookup ⟨i, t₁⟩ with
    | some r => simp [MultiOracleComp.runRandom, h1]
    | none => simp [MultiOracleComp.runRandom, h1]
  · have hneq : (⟨i, t₁⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t₂⟩ :=
      fun h => ht (eq_of_heq (Sigma.mk.inj h).2)
    cases h1 : log.dlookup ⟨i, t₁⟩ <;> cases h2 : log.dlookup ⟨i, t₂⟩
    · simp only [MultiOracleComp.runRandom, h1, h2, dlookup_cons_ne' hneq,
        dlookup_cons_ne' (Ne.symm hneq), PMF.map_bind]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun r₂ => congrArg _ (funext fun r₁ => ?_))
      exact runRandom_fst_congr (k r₁ r₂) fun x => by
        by_cases hx1 : x = ⟨i, t₁⟩
        · subst hx1; simp [dlookup_cons_ne' hneq]
        · by_cases hx2 : x = ⟨i, t₂⟩
          · subst hx2; simp [dlookup_cons_ne' (Ne.symm hneq)]
          · simp [dlookup_cons_ne' hx1, dlookup_cons_ne' hx2]
    · simp [MultiOracleComp.runRandom, h1, h2, dlookup_cons_ne' (Ne.symm hneq)]
    · simp [MultiOracleComp.runRandom, h1, h2, dlookup_cons_ne' hneq]
    · simp [MultiOracleComp.runRandom, h1, h2]

/-- A query to `i` commutes past any computation querying only oracle `i`. -/
private theorem runRandom_fst_query_same_bind_comm {α β : Type}
    (i : XiphosOracleId) (t₀ : (xiphosOracleSpec T).domain i)
    (c : MultiOracleComp (xiphosOracleSpec T) α)
    {q : XiphosOracleId → ℕ} (hq : c.QueryBound q) (honly : ∀ j, j ≠ i → q j = 0)
    (f : (xiphosOracleSpec T).range i → α → MultiOracleComp (xiphosOracleSpec T) β)
    (log : (xiphosOracleSpec T).Log) :
    ((MultiOracleComp.query i t₀ fun r₀ => c >>= f r₀).runRandom log).map Prod.fst =
    ((c >>= fun a => MultiOracleComp.query i t₀ fun r₀ => f r₀ a).runRandom log).map Prod.fst := by
  induction hq generalizing log with
  | pure a _ => rfl
  | @query j t k q _ ih =>
    have hji : j = i := by by_contra hne; have := honly j hne; simp at this
    subst hji
    have honly' : ∀ l, l ≠ j → q l = 0 := fun l hl => by
      simpa [Function.update_of_ne hl] using honly l hl
    change ((MultiOracleComp.query j t₀ fun r₀ =>
        MultiOracleComp.query j t fun r => k r >>= f r₀).runRandom log).map Prod.fst =
      ((MultiOracleComp.query j t fun r =>
        k r >>= fun a => MultiOracleComp.query j t₀ fun r₀ => f r₀ a).runRandom log).map Prod.fst
    refine (runRandom_fst_query_same_comm j t₀ t (fun r₀ r => k r >>= f r₀) log).trans ?_
    cases hlook : log.dlookup ⟨j, t⟩ with
    | some r =>
      rw [runRandom_query_some hlook, runRandom_query_some hlook]
      exact ih r honly' log
    | none =>
      rw [runRandom_query_none hlook, runRandom_query_none hlook, PMF.map_bind, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r honly' _)

/-- Two computations querying only the same oracle `i` commute under `runRandom` on `Prod.fst`. -/
private theorem runRandom_fst_same_oracle_comm {α₁ α₂ β : Type}
    (i : XiphosOracleId)
    (c₁ : MultiOracleComp (xiphosOracleSpec T) α₁)
    (c₂ : MultiOracleComp (xiphosOracleSpec T) α₂)
    {q₁ q₂ : XiphosOracleId → ℕ} (hq₁ : c₁.QueryBound q₁) (hq₂ : c₂.QueryBound q₂)
    (h1 : ∀ j, j ≠ i → q₁ j = 0) (h2 : ∀ j, j ≠ i → q₂ j = 0)
    (f : α₁ → α₂ → MultiOracleComp (xiphosOracleSpec T) β)
    (log : (xiphosOracleSpec T).Log) :
    ((c₁ >>= fun a₁ => c₂ >>= fun a₂ => f a₁ a₂).runRandom log).map Prod.fst =
    ((c₂ >>= fun a₂ => c₁ >>= fun a₁ => f a₁ a₂).runRandom log).map Prod.fst := by
  induction hq₁ generalizing log with
  | pure a₁ _ => rfl
  | @query j t k q₁ _ ih =>
    have hji : j = i := by by_contra hne; have := h1 j hne; simp at this
    subst hji
    have h1' : ∀ l, l ≠ j → q₁ l = 0 := fun l hl => by
      simpa [Function.update_of_ne hl] using h1 l hl
    change ((MultiOracleComp.query j t fun r =>
        k r >>= fun a₁ => c₂ >>= fun a₂ => f a₁ a₂).runRandom log).map Prod.fst =
      ((c₂ >>= fun a₂ =>
        MultiOracleComp.query j t fun r => k r >>= fun a₁ => f a₁ a₂).runRandom log).map Prod.fst
    have hstep := runRandom_fst_query_same_bind_comm j t c₂ hq₂ h2
      (fun r a₂ => k r >>= fun a₁ => f a₁ a₂) log
    cases hlook : log.dlookup ⟨j, t⟩ with
    | some r =>
      rw [runRandom_query_some hlook]
      refine (ih r h1' log).trans ?_
      rw [runRandom_query_some hlook] at hstep
      exact hstep
    | none =>
      rw [runRandom_query_none hlook, PMF.map_bind]
      trans ((uniform ((xiphosOracleSpec T).range j)).bind fun r =>
        ((c₂ >>= fun a₂ => k r >>= fun a₁ => f a₁ a₂).runRandom (⟨⟨j, t⟩, r⟩ :: log)).map Prod.fst)
      · exact congrArg _ (funext fun r => ih r h1' _)
      · rw [← PMF.map_bind, ← runRandom_query_none hlook]
        exact hstep

/-- Two `queryPubPkhFin` batches commute under `runRandom` after projecting out the return value. -/
private theorem runRandom_fst_queryPubPkhFin_comm {α : Type} {m₁ m₂ : ℕ}
    (pks₁ : Fin m₁ → T.Pk) (pks₂ : Fin m₂ → T.Pk)
    (f : (Fin m₁ → T.PkHash) → (Fin m₂ → T.PkHash) → MultiOracleComp (xiphosOracleSpec T) α)
    (log : (xiphosOracleSpec T).Log) :
    ((queryPubPkhFin m₁ pks₁ >>= fun p1 =>
      queryPubPkhFin m₂ pks₂ >>= fun p2 => f p1 p2).runRandom log).map Prod.fst =
    ((queryPubPkhFin m₂ pks₂ >>= fun p2 =>
      queryPubPkhFin m₁ pks₁ >>= fun p1 => f p1 p2).runRandom log).map Prod.fst :=
  runRandom_fst_same_oracle_comm .H_pk _ _
    (queryPubPkhFin_queryBound m₁ pks₁) (queryPubPkhFin_queryBound m₂ pks₂)
    (fun j hj => by simp [hj]) (fun j hj => by simp [hj]) f log

/-- A `queryDivSeedsFin` batch commutes past a `queryPubPkhFin` batch on `Prod.fst`. -/
private theorem runRandom_fst_queryDiv_queryPk_comm {α : Type} {m₁ m₂ : ℕ}
    (ms : T.Seed) (divs : Fin m₁ → T.Div) (pks : Fin m₂ → T.Pk)
    (f : (Fin m₁ → T.Seed) → (Fin m₂ → T.PkHash) → MultiOracleComp (xiphosOracleSpec T) α)
    (log : (xiphosOracleSpec T).Log) :
    ((queryDivSeedsFin ms m₁ divs >>= fun r =>
      queryPubPkhFin m₂ pks >>= fun p => f r p).runRandom log).map Prod.fst =
    ((queryPubPkhFin m₂ pks >>= fun p =>
      queryDivSeedsFin ms m₁ divs >>= fun r => f r p).runRandom log).map Prod.fst :=
  runRandom_fst_comp_comm _ _
    (queryDivSeedsFin_queryBound ms m₁ divs) (queryPubPkhFin_queryBound m₂ pks)
    (fun i => by cases i <;> simp) f log

/-- A `queryDivSeedsFin` batch commutes past any computation making zero `H_div` queries. -/
private theorem runRandom_fst_queryDiv_comm_comp {α β : Type} {m : ℕ}
    (ms : T.Seed) (divs : Fin m → T.Div) (c : MultiOracleComp (xiphosOracleSpec T) α)
    {q : XiphosOracleId → ℕ} (hq : c.QueryBound q) (h0 : q .H_div = 0)
    (f : (Fin m → T.Seed) → α → MultiOracleComp (xiphosOracleSpec T) β)
    (log : (xiphosOracleSpec T).Log) :
    ((queryDivSeedsFin ms m divs >>= fun r => c >>= fun a => f r a).runRandom log).map Prod.fst =
    ((c >>= fun a => queryDivSeedsFin ms m divs >>= fun r => f r a).runRandom log).map Prod.fst :=
  runRandom_fst_comp_comm _ _
    (queryDivSeedsFin_queryBound ms m divs) hq
    (fun i => if hi : i = .H_div then Or.inr (hi ▸ h0) else Or.inl (by simp [hi])) f log

/-- Injective diversifiers make `initLog01`'s keys pairwise distinct. -/
private theorem initLog01_nodupKeys {m : ℕ} (divs : Fin m → T.Div) (rho : Fin m → T.Seed)
    (ms z : T.Seed) (hinj : Function.Injective divs) :
    (initLog01 divs rho ms z).NodupKeys := by
  rw [List.NodupKeys, initLog01, List.keys, List.map_map]
  exact (List.nodup_finRange m).map fun _ _ h =>
    hinj (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2))

/-- Looking up the `j`-th diversifier query in `initLog01` returns `some (rho j)`. -/
private theorem initLog01_dlookup_self {m : ℕ} (divs : Fin m → T.Div) (rho : Fin m → T.Seed)
    (ms z : T.Seed) (hinj : Function.Injective divs) (j : Fin m) :
    (initLog01 divs rho ms z).dlookup ⟨.H_div, (ms, divs j)⟩ = some (rho j) :=
  dlookup_of_mem_nodup (initLog01_nodupKeys divs rho ms z hinj)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

/-- Looking up any query outside `initLog01`'s `H_div` keys returns `none`. -/
private theorem initLog01_dlookup_none {m : ℕ} (divs : Fin m → T.Div) (rho : Fin m → T.Seed)
    (ms z : T.Seed) (x : (xiphosOracleSpec T).Query)
    (hx : ∀ j : Fin m, x ≠ ⟨.H_div, (ms, divs j)⟩) :
    (initLog01 divs rho ms z).dlookup x = none := by
  rw [List.dlookup_eq_none]
  intro hmem
  obtain ⟨e, he, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  exact hx j hxe.symm

/-- Appended-log lookup checks `l₁` first and falls back to `l₂` on `none`. -/
private theorem dlookup_append_eq' (l₁ l₂ : (xiphosOracleSpec T).Log)
    (x : (xiphosOracleSpec T).Query) :
    (l₁ ++ l₂).dlookup x = match l₁.dlookup x with | some r => some r | none => l₂.dlookup x := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k, v⟩ := e
    by_cases hxk : x = k
    · subst hxk; simp [List.dlookup_cons_eq]
    · simp only [List.cons_append, List.dlookup, Ne.symm hxk, ↓reduceDIte]; exact ih

/-- Running `queryDivSeedsFin` on fresh `H_div` keys samples `rho` uniformly and prepends
`initLog01` to the log (ignoring the unused `z` parameter). -/
private theorem queryDivSeedsFin_runRandom_bind_eq' (matSeed z : T.Seed) :
    ∀ (m : ℕ) (divs : Fin m → T.Div) (_hinj : Function.Injective divs)
      (log : (xiphosOracleSpec T).Log)
      (_hdisj : ∀ j : Fin m, log.dlookup ⟨.H_div, (matSeed, divs j)⟩ = none)
      (cont : (Fin m → T.Seed) → MultiOracleComp (xiphosOracleSpec T) Bool),
      (((queryDivSeedsFin matSeed m divs >>= cont).runRandom log).map Prod.fst) =
        (uniform (Fin m → T.Seed)).bind fun rho =>
          ((cont rho).runRandom (initLog01 divs rho matSeed z ++ log)).map Prod.fst
  | 0, _, _, _, _, cont => by
    ext b; rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single Fin.elim0]
    · simp [uniform_apply, initLog01]; rfl
    · intro f _ hf; exact absurd (funext fun i => Fin.elim0 i) hf
    · intro h; exact absurd (Finset.mem_univ _) h
  | m + 1, divs, hinj, log, hdisj, cont => by
    have hinjInit : Function.Injective (Fin.init divs) :=
      fun _ _ h => Fin.castSucc_injective m (hinj h)
    dsimp only [queryDivSeedsFin]
    have hbind : (MultiOracleComp.query .H_div (matSeed, divs (Fin.last m)) fun rhoLast =>
        queryDivSeedsFin matSeed m (Fin.init divs) >>= fun rhoInit =>
          MultiOracleComp.pure (Fin.snoc rhoInit rhoLast)) >>= cont =
      MultiOracleComp.query .H_div (matSeed, divs (Fin.last m)) fun rhoLast =>
        queryDivSeedsFin matSeed m (Fin.init divs) >>= fun rhoInit =>
          cont (Fin.snoc rhoInit rhoLast) := by
      change MultiOracleComp.query .H_div (matSeed, divs (Fin.last m)) (fun rhoLast =>
        MultiOracleComp.bind (queryDivSeedsFin matSeed m (Fin.init divs) >>= fun rhoInit =>
          MultiOracleComp.pure (Fin.snoc rhoInit rhoLast)) cont) = _
      congr 1; funext rhoLast
      have hassoc : ∀ {α β γ : Type} (c : MultiOracleComp (xiphosOracleSpec T) α)
          (f : α → MultiOracleComp (xiphosOracleSpec T) β)
          (g : β → MultiOracleComp (xiphosOracleSpec T) γ),
          MultiOracleComp.bind (MultiOracleComp.bind c f) g =
          MultiOracleComp.bind c (fun a => MultiOracleComp.bind (f a) g) := by
        intro α β γ c f g
        induction c with
        | pure a => rfl
        | query i t k ih => exact congrArg _ (funext ih)
      exact hassoc _ _ _
    rw [hbind]
    rw [runRandom_query_none (spec := xiphosOracleSpec T) (hdisj (Fin.last m)), PMF.map_bind]
    trans (uniform T.Seed).bind fun rhoLast =>
      (uniform (Fin m → T.Seed)).bind fun rhoInit =>
        ((cont (Fin.snoc rhoInit rhoLast)).runRandom
          (initLog01 (Fin.init divs) rhoInit matSeed z ++
            ⟨⟨.H_div, (matSeed, divs (Fin.last m))⟩, rhoLast⟩ :: log)).map Prod.fst
    · refine congrArg _ (funext fun rhoLast => ?_)
      exact queryDivSeedsFin_runRandom_bind_eq' matSeed z m (Fin.init divs) hinjInit
        (⟨⟨.H_div, (matSeed, divs (Fin.last m))⟩, rhoLast⟩ :: log)
        (fun j => by
          have hne : (⟨.H_div, (matSeed, Fin.init divs j)⟩ : (xiphosOracleSpec T).Query) ≠
              ⟨.H_div, (matSeed, divs (Fin.last m))⟩ := fun h =>
            Fin.castSucc_ne_last j (hinj (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)))
          rw [dlookup_cons_ne' hne]; exact hdisj j.castSucc)
        (fun rhoInit => cont (Fin.snoc rhoInit rhoLast))
    · rw [PMF.bind_comm]
      trans ((uniform (Fin (m + 1) → T.Seed)).map
          (fun rho => (Fin.init rho, rho (Fin.last m)))).bind fun p =>
        ((cont (Fin.snoc p.1 p.2)).runRandom
          (initLog01 divs (Fin.snoc p.1 p.2) matSeed z ++ log)).map Prod.fst
      · rw [uniform_fin_succ_split, PMF.bind_bind]
        refine congrArg _ (funext fun rhoInit => ?_)
        simp only [PMF.bind_map, Function.comp_def]
        refine congrArg _ (funext fun rhoLast => runRandom_fst_congr _ fun x => ?_)
        rw [dlookup_append_eq', dlookup_append_eq']
        by_cases hx : ∃ j : Fin (m + 1), x = ⟨.H_div, (matSeed, divs j)⟩
        · obtain ⟨j, rfl⟩ := hx
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · have hne : ∀ k : Fin m,
                (⟨.H_div, (matSeed, divs (Fin.last m))⟩ : (xiphosOracleSpec T).Query) ≠
                  ⟨.H_div, (matSeed, Fin.init divs k)⟩ := fun k h =>
              Fin.castSucc_ne_last k
                (hinj (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2))).symm
            rw [initLog01_dlookup_none _ _ _ _ _ hne,
                initLog01_dlookup_self divs _ _ _ hinj (Fin.last m)]
            simp [Fin.snoc_last]
          · have heq : Fin.init divs j' = divs j'.castSucc := rfl
            rw [← heq, initLog01_dlookup_self (Fin.init divs) _ _ _ hinjInit j',
                heq, initLog01_dlookup_self divs _ _ _ hinj j'.castSucc]
            simp [Fin.snoc_castSucc]
        · push Not at hx
          have hxInit : ∀ k : Fin m, x ≠ ⟨.H_div, (matSeed, Fin.init divs k)⟩ :=
            fun k => hx k.castSucc
          rw [initLog01_dlookup_none _ _ _ _ _ hxInit,
              initLog01_dlookup_none _ _ _ _ _ hx,
              dlookup_cons_ne' (hx (Fin.last m))]
      · rw [PMF.bind_map]
        exact congrArg _ (funext fun rho => by simp only [Function.comp_def, Fin.snoc_init_self])

/-- Computable test checking whether an `H_FO` entry's `pkh` lies in `Set.range pubPkh`. -/
def inPkhRange {T : XiphosTypes} {M : ℕ} (pubPkh : Fin M → T.PkHash) (pkh : T.PkHash) : Bool :=
  (List.finRange M).any fun j => decide (pubPkh j = pkh)

/-- `inPkhRange pubPkh pkh = true` iff `∃ j, pubPkh j = pkh`. -/
theorem inPkhRange_eq_true_iff {T : XiphosTypes} {M : ℕ} (pubPkh : Fin M → T.PkHash)
    (pkh : T.PkHash) : inPkhRange pubPkh pkh = true ↔ ∃ j : Fin M, pubPkh j = pkh := by
  simp [inPkhRange, List.any_eq_true, List.mem_finRange]

/-- Filter an `advFoLog` list to entries whose `pkh` lies in `Set.range pubPkh`. -/
def filterRangePkh {T : XiphosTypes} {M : ℕ} (pubPkh : Fin M → T.PkHash)
    (l : List (T.Msg × T.PkHash × T.FoRand)) : List (T.Msg × T.PkHash × T.FoRand) :=
  l.filter fun e => inPkhRange pubPkh e.2.1

/-- Filtering `advFoLog` to `Set.range pubPkh` does not change `findRecordedFo?`. -/
theorem findRecordedFo_filterRangePkh_eq {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ctX : T.Ct)
    (l : List (T.Msg × T.PkHash × T.FoRand)) :
    findRecordedFo? alg pubKeys pubPkh ctX (filterRangePkh pubPkh l) =
      findRecordedFo? alg pubKeys pubPkh ctX l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨m₀, pkh₀, r₀⟩ := e
    simp only [filterRangePkh, List.filter_cons]
    by_cases h : inPkhRange pubPkh pkh₀ = true
    · simp only [h, ↓reduceIte, findRecordedFo?]
      cases (List.finRange M).find? (fun j =>
          decide (pubPkh j = pkh₀ ∧ alg.pkeEncrypt r₀ (pubKeys j).2 m₀ = ctX)) with
      | some _ => rfl
      | none => exact ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hnone : (List.finRange M).find? (fun j =>
          decide (pubPkh j = pkh₀ ∧ alg.pkeEncrypt r₀ (pubKeys j).2 m₀ = ctX)) = none := by
        rw [List.find?_eq_none]
        intro j _
        simp only [decide_eq_true_eq, not_and]
        intro hj
        exact absurd ((inPkhRange_eq_true_iff pubPkh pkh₀).mpr ⟨j, hj⟩) h
      simp only [findRecordedFo?, hnone]
      exact ih

/-- Filtering `advFoLog` to `Set.range pubPkh` does not change `hasRecordedMatch`. -/
theorem hasRecordedMatch_filterRangePkh_eq {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ctX : T.Ct) (m : T.Msg) (d : T.Div) (l : List (T.Msg × T.PkHash × T.FoRand)) :
    hasRecordedMatch alg pubKeys pubPkh ctX m d (filterRangePkh pubPkh l) =
      hasRecordedMatch alg pubKeys pubPkh ctX m d l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨m', pkh', r'⟩ := e
    simp only [filterRangePkh, List.filter_cons]
    by_cases h : inPkhRange pubPkh pkh' = true
    · simp only [h, ↓reduceIte, hasRecordedMatch]
      cases hfd : findPublishedDiv? pubKeys d (List.finRange M) with
      | none => rfl
      | some j =>
        dsimp only
        by_cases hm : m' = m ∧ pkh' = pubPkh j.1 ∧ alg.pkeEncrypt r' (pubKeys j.1).2 m = ctX
        · simp only [hm, and_self, ↓reduceIte]
        · simp only [hm, ↓reduceIte]; exact ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte, hasRecordedMatch]
      cases hfd : findPublishedDiv? pubKeys d (List.finRange M) with
      | none =>
        exact ih.trans (by cases rest <;> simp [hasRecordedMatch, hfd])
      | some j =>
        dsimp only
        have hne : pkh' ≠ pubPkh j.1 := fun heq =>
          h ((inPkhRange_eq_true_iff pubPkh pkh').mpr ⟨j.1, heq.symm⟩)
        have hnot : ¬ (m' = m ∧ pkh' = pubPkh j.1 ∧ alg.pkeEncrypt r' (pubKeys j.1).2 m = ctX) :=
          fun h' => hne h'.2.1
        simp only [hnot, ↓reduceIte]; exact ih

/-- `simDecapU12Comp` gives identical computations on any two `advFoLog` lists with equal
`filterRangePkh pubPkh`. -/
theorem simDecapU12Comp_congr_filter {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ivkC : T.ClassicalIvk)
    {l₁ l₂ : List (T.Msg × T.PkHash × T.FoRand)} (q : DecapQuery T)
    (h : filterRangePkh pubPkh l₁ = filterRangePkh pubPkh l₂) :
    simDecapU12Comp alg pubKeys pubPkh ivkC l₁ q =
      simDecapU12Comp alg pubKeys pubPkh ivkC l₂ q := by
  have hfind : findRecordedFo? alg pubKeys pubPkh q.ctX l₁ =
      findRecordedFo? alg pubKeys pubPkh q.ctX l₂ := by
    rw [← findRecordedFo_filterRangePkh_eq alg pubKeys pubPkh q.ctX l₁, h,
        findRecordedFo_filterRangePkh_eq]
  have hmatch (m : T.Msg) (d : T.Div) :
      hasRecordedMatch alg pubKeys pubPkh q.ctX m d l₁ =
      hasRecordedMatch alg pubKeys pubPkh q.ctX m d l₂ := by
    rw [← hasRecordedMatch_filterRangePkh_eq alg pubKeys pubPkh q.ctX m d l₁, h,
        hasRecordedMatch_filterRangePkh_eq]
  simp only [simDecapU12Comp, hfind, hmatch]

/-- Probability that a `QueryBound`-limited computation records an oracle `i` answer inside `S`
when the initial log has none, bounded by `q i * |S| / |range i|`. -/
private theorem runRandom_hits_oracle_in_set_le {α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : A.QueryBound q) (i : XiphosOracleId) (S : Set ((xiphosOracleSpec T).range i))
    {log : (xiphosOracleSpec T).Log}
    (hzero : ∀ t r, ⟨⟨i, t⟩, r⟩ ∈ log → r ∉ S) :
    (A.runRandom log).toOuterMeasure
      {y | ∃ (t : (xiphosOracleSpec T).domain i) (r : (xiphosOracleSpec T).range i),
        ⟨⟨i, t⟩, r⟩ ∈ y.2 ∧ r ∈ S} ≤
      (q i : ℝ≥0∞) * (S.ncard : ℝ≥0∞) / Fintype.card ((xiphosOracleSpec T).range i) := by
  let bad : (xiphosOracleSpec T).Log → (x : (xiphosOracleSpec T).Query) →
      Set ((xiphosOracleSpec T).range x.1) :=
    fun _ x => {r | ∃ h : x.1 = i, (h ▸ r) ∈ S}
  let ε : XiphosOracleId → ℕ → ℝ≥0∞ :=
    fun j _ => if j = i then (S.ncard : ℝ≥0∞) / Fintype.card ((xiphosOracleSpec T).range i) else 0
  have hbad (l : (xiphosOracleSpec T).Log) (x : (xiphosOracleSpec T).Query) :
      (uniform ((xiphosOracleSpec T).range x.1)).toOuterMeasure (bad l x) ≤
        ε x.1 (l.count x.1) := by
    rcases x with ⟨j, t⟩
    by_cases hj : j = i
    · subst hj
      rw [show bad l ⟨j, t⟩ = S by ext; simp [bad], uniform_apply_set]
      simp [ε]
    · simp [bad, ε, hj]
  have hlogNo : ¬ log.Hits bad := by
    induction log with
    | nil => exact id
    | cons e rest ih =>
      obtain ⟨⟨j, x⟩, r⟩ := e
      rintro (⟨hj, hr⟩ | hrest)
      · subst hj; exact hzero x r List.mem_cons_self hr
      · exact ih (fun t r' hm => hzero t r' (List.mem_cons_of_mem _ hm)) hrest
  have hhits (l : (xiphosOracleSpec T).Log)
      (h : ∃ (t : (xiphosOracleSpec T).domain i) (r : (xiphosOracleSpec T).range i),
        ⟨⟨i, t⟩, r⟩ ∈ l ∧ r ∈ S) : l.Hits bad := by
    induction l with
    | nil => obtain ⟨_, _, hm, _⟩ := h; cases hm
    | cons e rest ih =>
      obtain ⟨t, r, hm, hr⟩ := h
      exact (List.mem_cons.mp hm).elim (fun h' => by subst h'; exact Or.inl ⟨rfl, hr⟩)
        (fun hm' => Or.inr (ih ⟨t, r, hm', hr⟩))
  calc (A.runRandom log).toOuterMeasure _
      ≤ (A.runRandom log).toOuterMeasure {y | y.2.Hits bad} :=
        (A.runRandom log).toOuterMeasure.mono fun y hy => hhits y.2 hy
    _ ≤ ∑ j, ∑ n ∈ range (q j), ε j (log.count j + n) :=
        MultiOracleComp.hits_prob_le hbad hq hlogNo
    _ = (q i : ℝ≥0∞) * (S.ncard : ℝ≥0∞) / Fintype.card ((xiphosOracleSpec T).range i) := by
        simp [ε, sum_ite_irrel, mul_div_assoc]

/-- Prepending a fresh key `⟨i, t⟩` preserves any existing `some v` lookup in `log`. -/
private theorem dlookup_cons_of_some' {log : (xiphosOracleSpec T).Log}
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i} {r : (xiphosOracleSpec T).range i}
    {q : (xiphosOracleSpec T).Query} {v : (xiphosOracleSpec T).range q.1}
    (hlook : log.dlookup ⟨i, t⟩ = none) (hq : log.dlookup q = some v) :
    (⟨⟨i, t⟩, r⟩ :: log).dlookup q = some v := by
  have hne : q ≠ ⟨i, t⟩ := by rintro rfl; rw [hq] at hlook; cases hlook
  rw [dlookup_cons_ne' hne]; exact hq

/-- `runRandom` preserves `NodupKeys` along every execution in its support. -/
private theorem runRandom_preserves_nodup {α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α}
    {log log' : (xiphosOracleSpec T).Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) (hnd : log.NodupKeys) : log'.NodupKeys := by
  induction A generalizing log with
  | pure _ => exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2 ▸ hnd
  | query i t k ih =>
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r =>
        rw [runRandom_query_some hlook] at h; exact ih r h hnd
      | none =>
        rw [runRandom_query_none hlook] at h
        obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        exact ih r hr (List.nodupKeys_cons.mpr ⟨by rwa [← List.dlookup_eq_none], hnd⟩)

/-- Probability that uniform `rStar` encrypts `mStar` under `pkStar` to an `H_ct` key already
in `log'`, bounded by `(log'.count .H_ct) * γ` via `hSpread`. -/
private theorem runRandom_ct_hits_spread_le (alg : XiphosAlg T)
    (pkStar : T.Pk) {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (log' : (xiphosOracleSpec T).Log) (mStar : T.Msg) :
    (uniform T.FoRand).toOuterMeasure
      {rStar | (⟨.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩ : (xiphosOracleSpec T).Query) ∈
        log'.keys} ≤ (log'.count .H_ct : ℝ≥0∞) * γ := by
  induction log' with
  | nil => simp [OracleSpec.Log.count]
  | cons e rest ih =>
    obtain ⟨⟨i, t⟩, r⟩ := e
    cases i with
    | H_ct =>
      let q0 : (xiphosOracleSpec T).Query := ⟨XiphosOracleId.H_ct, t⟩
      let e0 : Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1 := ⟨q0, r⟩
      have hsub : {rStar : T.FoRand |
          (⟨XiphosOracleId.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩ :
            (xiphosOracleSpec T).Query) ∈ (e0 :: rest).keys} ⊆
          {rStar | alg.pkeEncrypt rStar pkStar mStar = t} ∪
          {rStar | (⟨XiphosOracleId.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩ :
            (xiphosOracleSpec T).Query) ∈ rest.keys} := by
        intro rStar hm
        simp only [e0, q0, List.keys_cons, List.mem_cons] at hm
        exact hm.elim (fun h => Or.inl (eq_of_heq (Sigma.mk.inj h).2)) Or.inr
      have hcnt : OracleSpec.Log.count (e0 :: rest) XiphosOracleId.H_ct =
          OracleSpec.Log.count rest XiphosOracleId.H_ct + 1 := by
        simp [e0, q0, OracleSpec.Log.count]
      calc (uniform T.FoRand).toOuterMeasure _
          ≤ (uniform T.FoRand).toOuterMeasure _ + (uniform T.FoRand).toOuterMeasure _ :=
            ((uniform T.FoRand).toOuterMeasure.mono hsub).trans (pmf_toOuterMeasure_union_le ..)
        _ ≤ γ + (OracleSpec.Log.count rest XiphosOracleId.H_ct : ℝ≥0∞) * γ :=
            add_le_add (hSpread pkStar mStar t) ih
        _ = (OracleSpec.Log.count (e0 :: rest) XiphosOracleId.H_ct : ℝ≥0∞) * γ := by
            rw [hcnt, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    | H_div | H_ss | H_fb | H_pk | H_FO | H_KDF =>
      have hsub : {rStar : T.FoRand |
          (⟨XiphosOracleId.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩ :
            (xiphosOracleSpec T).Query) ∈ (⟨⟨_, t⟩, r⟩ :: rest).keys} ⊆
          {rStar | (⟨XiphosOracleId.H_ct, alg.pkeEncrypt rStar pkStar mStar⟩ :
            (xiphosOracleSpec T).Query) ∈ rest.keys} := by
        intro rStar hm
        simp only [List.keys_cons, List.mem_cons] at hm
        exact hm.elim (fun h => by cases h) id
      exact ((uniform T.FoRand).toOuterMeasure.mono hsub).trans
        (by simpa [OracleSpec.Log.count] using ih)

/-- `HasCollision` is monotone under log inclusion. -/
private theorem hasCollision_mono' {i : XiphosOracleId}
    {l₁ l₂ : (xiphosOracleSpec T).Log} (hsub : l₁ ⊆ l₂) (h : l₁.HasCollision i) :
    l₂.HasCollision i :=
  let ⟨x, y, r, hne, hx, hy⟩ := h; ⟨x, y, r, hne, hsub hx, hsub hy⟩

/-- Single-step support inversion for `runRandom` on a `query` preserving `NodupKeys`. -/
private theorem runRandom_query_step_nodup {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {log log' : (xiphosOracleSpec T).Log} {a : α}
    (hnd : log.NodupKeys)
    (h : (a, log') ∈ ((MultiOracleComp.query i t k).runRandom log).support) :
    ∃ r l1, (a, log') ∈ ((k r).runRandom l1).support ∧
      l1.NodupKeys ∧ l1.dlookup ⟨i, t⟩ = some r ∧
      (⟨⟨i, t⟩, r⟩ : Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1) ∈ l1 ∧
      ((l1 = log ∧ log.dlookup ⟨i, t⟩ = some r) ∨
       (log.dlookup ⟨i, t⟩ = none ∧ l1 = ⟨⟨i, t⟩, r⟩ :: log)) := by
  cases hlook : log.dlookup ⟨i, t⟩ with
  | some r =>
    rw [runRandom_query_some hlook] at h
    exact ⟨r, log, h, hnd, hlook, List.of_mem_dlookup hlook, Or.inl ⟨rfl, rfl⟩⟩
  | none =>
    rw [runRandom_query_none hlook] at h
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    have hnd1 : ((⟨⟨i, t⟩, r⟩ :
        Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1) :: log).NodupKeys :=
      List.nodupKeys_cons.mpr ⟨by rwa [← List.dlookup_eq_none], hnd⟩
    exact ⟨r, ⟨⟨i, t⟩, r⟩ :: log, hr, hnd1, by simp, List.mem_cons_self, Or.inr ⟨rfl, rfl⟩⟩

/-- Querying any key in `K` forces the bad event `∃ x ∈ K, x ∈ log.keys` with probability `1`. -/
private theorem runRandom_query_hit_key_one {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {K : Set (xiphosOracleSpec T).Query} (hK : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∈ K)
    (log : (xiphosOracleSpec T).Log) :
    ((MultiOracleComp.query i t k).runRandom log).toOuterMeasure
      {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨_, _⟩ hsupp => by
    cases hlook : log.dlookup ⟨i, t⟩ with
    | some r =>
      rw [runRandom_query_some hlook] at hsupp
      exact ⟨⟨i, t⟩, hK,
        List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hlook))⟩
    | none =>
      rw [runRandom_query_none hlook] at hsupp
      obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
      exact ⟨⟨i, t⟩, hK, List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)⟩

/-- Identical-until-bad bound for a shared prefix `S` followed by continuations `k0, k1` whose
logs agree outside the forbidden key set `K`. -/
private theorem runRandom_bind_until_bad_le {α β : Type}
    (S : MultiOracleComp (xiphosOracleSpec T) β)
    (k0 k1 : β → MultiOracleComp (xiphosOracleSpec T) α)
    (K : Set (xiphosOracleSpec T).Query)
    {log0 log1 : (xiphosOracleSpec T).Log}
    (hagree : ∀ x, x ∉ K → log0.dlookup x = log1.dlookup x) (E : Set α)
    (hcont : ∀ b l0 l1, (∀ x, x ∉ K → l0.dlookup x = l1.dlookup x) →
      ((k0 b).runRandom l0).toOuterMeasure {y | y.1 ∈ E} ≤
        ((k1 b).runRandom l1).toOuterMeasure {y | y.1 ∈ E} +
          ((k1 b).runRandom l1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
      ((k1 b).runRandom l1).toOuterMeasure {y | y.1 ∈ E} ≤
        ((k0 b).runRandom l0).toOuterMeasure {y | y.1 ∈ E} +
          ((k1 b).runRandom l1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys}) :
    ((S >>= k0).runRandom log0).toOuterMeasure {y | y.1 ∈ E} ≤
      ((S >>= k1).runRandom log1).toOuterMeasure {y | y.1 ∈ E} +
        ((S >>= k1).runRandom log1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
    ((S >>= k1).runRandom log1).toOuterMeasure {y | y.1 ∈ E} ≤
      ((S >>= k0).runRandom log0).toOuterMeasure {y | y.1 ∈ E} +
        ((S >>= k1).runRandom log1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction S generalizing log0 log1 with
  | pure b => exact hcont b log0 log1 hagree
  | query i t k ih =>
    by_cases hK : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∈ K
    · have hone := runRandom_query_hit_key_one (k := fun r => k r >>= k1) hK log1
      exact ⟨by
        refine le_trans (pmf_toOuterMeasure_le_one _ _) ?_
        rw [show ((MultiOracleComp.query i t k >>= k1).runRandom log1).toOuterMeasure
              {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 from hone]
        exact le_add_self, by
        refine le_trans (pmf_toOuterMeasure_le_one _ _) ?_
        rw [show ((MultiOracleComp.query i t k >>= k1).runRandom log1).toOuterMeasure
              {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 from hone]
        exact le_add_self⟩
    · change ((MultiOracleComp.query i t fun r => k r >>= k0).runRandom log0).toOuterMeasure _ ≤ _
        ∧ _ ≤ _
      cases hlook : log1.dlookup ⟨i, t⟩ with
      | some r =>
        have hl0 : log0.dlookup ⟨i, t⟩ = some r := (hagree ⟨i, t⟩ hK).trans hlook
        have h0s : (MultiOracleComp.query i t k >>= k0).runRandom log0 =
            (k r >>= k0).runRandom log0 := runRandom_query_some hl0
        have h1s : (MultiOracleComp.query i t k >>= k1).runRandom log1 =
            (k r >>= k1).runRandom log1 := runRandom_query_some hlook
        have hih := ih r hagree
        rw [← h0s, ← h1s] at hih
        exact hih
      | none =>
        have hl0 : log0.dlookup ⟨i, t⟩ = none := (hagree ⟨i, t⟩ hK).trans hlook
        have h0n : (MultiOracleComp.query i t (fun r => k r >>= k0)).runRandom log0 =
            (uniform ((xiphosOracleSpec T).range i)).bind fun r =>
              (k r >>= k0).runRandom (⟨⟨i, t⟩, r⟩ :: log0) :=
          runRandom_query_none hl0
        have h1n : (MultiOracleComp.query i t (fun r => k r >>= k1)).runRandom log1 =
            (uniform ((xiphosOracleSpec T).range i)).bind fun r =>
              (k r >>= k1).runRandom (⟨⟨i, t⟩, r⟩ :: log1) :=
          runRandom_query_none hlook
        have lift (f g b : (xiphosOracleSpec T).range i → ℝ≥0∞) (h : ∀ r, f r ≤ g r + b r) :
            ∑' r, uniform ((xiphosOracleSpec T).range i) r * f r ≤
              ∑' r, uniform ((xiphosOracleSpec T).range i) r * g r +
              ∑' r, uniform ((xiphosOracleSpec T).range i) r * b r := by
          rw [← ENNReal.tsum_add]
          exact ENNReal.tsum_le_tsum fun r => (mul_le_mul_right (h r) _).trans_eq (mul_add _ _ _)
        have hstep (r : (xiphosOracleSpec T).range i) := ih r
          (log0 := ⟨⟨i, t⟩, r⟩ :: log0) (log1 := ⟨⟨i, t⟩, r⟩ :: log1) fun x hx => by
            by_cases hxt : x = ⟨i, t⟩
            · subst hxt; simp
            · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, hagree x hx]
        have hL := lift
          (fun r => ((k r >>= k0).runRandom (⟨⟨i, t⟩, r⟩ :: log0)).toOuterMeasure {y | y.1 ∈ E})
          (fun r => ((k r >>= k1).runRandom (⟨⟨i, t⟩, r⟩ :: log1)).toOuterMeasure {y | y.1 ∈ E})
          (fun r => ((k r >>= k1).runRandom (⟨⟨i, t⟩, r⟩ :: log1)).toOuterMeasure
            {y | ∃ x ∈ K, x ∈ y.2.keys})
          fun r => (hstep r).1
        have hR := lift
          (fun r => ((k r >>= k1).runRandom (⟨⟨i, t⟩, r⟩ :: log1)).toOuterMeasure {y | y.1 ∈ E})
          (fun r => ((k r >>= k0).runRandom (⟨⟨i, t⟩, r⟩ :: log0)).toOuterMeasure {y | y.1 ∈ E})
          (fun r => ((k r >>= k1).runRandom (⟨⟨i, t⟩, r⟩ :: log1)).toOuterMeasure
            {y | ∃ x ∈ K, x ∈ y.2.keys})
          fun r => (hstep r).2
        have h0' : (MultiOracleComp.query i t k >>= k0).runRandom log0 =
            (uniform ((xiphosOracleSpec T).range i)).bind fun r =>
              (k r >>= k0).runRandom (⟨⟨i, t⟩, r⟩ :: log0) := h0n
        have h1' : (MultiOracleComp.query i t k >>= k1).runRandom log1 =
            (uniform ((xiphosOracleSpec T).range i)).bind fun r =>
              (k r >>= k1).runRandom (⟨⟨i, t⟩, r⟩ :: log1) := h1n
        change ((MultiOracleComp.query i t (fun r => k r >>= k0)).runRandom log0).toOuterMeasure
            {y | y.1 ∈ E} ≤
          ((MultiOracleComp.query i t (fun r => k r >>= k1)).runRandom log1).toOuterMeasure
            {y | y.1 ∈ E} +
          ((MultiOracleComp.query i t (fun r => k r >>= k1)).runRandom log1).toOuterMeasure
            {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
          ((MultiOracleComp.query i t (fun r => k r >>= k1)).runRandom log1).toOuterMeasure
            {y | y.1 ∈ E} ≤
          ((MultiOracleComp.query i t (fun r => k r >>= k0)).runRandom log0).toOuterMeasure
            {y | y.1 ∈ E} +
          ((MultiOracleComp.query i t (fun r => k r >>= k1)).runRandom log1).toOuterMeasure
            {y | ∃ x ∈ K, x ∈ y.2.keys}
        rw [h0n, h1n, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
            PMF.toOuterMeasure_bind_apply]
        exact ⟨hL, hR⟩

/-- Any `some v` lookup already present in `log` persists in every log reached by `runRandom`. -/
private theorem dlookup_of_runRandom_support' {α : Type}
    {C : MultiOracleComp (xiphosOracleSpec T) α}
    {log log' : (xiphosOracleSpec T).Log} {a : α}
    (h : (a, log') ∈ (C.runRandom log).support)
    {k : (xiphosOracleSpec T).Query} {v : (xiphosOracleSpec T).range k.1}
    (hl : log.dlookup k = some v) : log'.dlookup k = some v := by
  induction C generalizing log with
  | pure _ => exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2 ▸ hl
  | query i t fn ih =>
    cases hlook : log.dlookup ⟨i, t⟩ with
    | some r =>
      rw [runRandom_query_some hlook] at h; exact ih r h hl
    | none =>
      rw [runRandom_query_none hlook] at h
      obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      exact ih r hr (dlookup_cons_of_some' hlook hl)

/-- Every support outcome of `queryPubPkhFin` preserves `NodupKeys` and records `pkhs j`. -/
private theorem pkh_of_queryPubPkhFin_support' {m : ℕ} (pks : Fin m → T.Pk)
    (log log' : (xiphosOracleSpec T).Log) (pkhs : Fin m → T.PkHash) (hnd : log.NodupKeys)
    (h : (pkhs, log') ∈ ((queryPubPkhFin m pks).runRandom log).support) :
    log'.NodupKeys ∧ ∀ j : Fin m, log'.dlookup ⟨.H_pk, pks j⟩ = some (pkhs j) := by
  induction m generalizing log log' with
  | zero =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact ⟨hnd, fun j => Fin.elim0 j⟩
  | succ m ih =>
    dsimp only [queryPubPkhFin] at h
    have hstep := runRandom_query_step_nodup hnd h
    obtain ⟨pkhLast, l1, h1, hnd1, hl1, _, _⟩ := hstep
    rw [runRandom_bind (queryPubPkhFin m (Fin.init pks)) _ l1] at h1
    obtain ⟨⟨pkhInit, l2⟩, h2, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    obtain ⟨hpk, hl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)
    subst hpk; subst hl
    obtain ⟨hnd2, hinit⟩ := ih (Fin.init pks) l1 log' pkhInit hnd1 h2
    refine ⟨hnd2, fun j => Fin.lastCases ?_ (fun j' => ?_) j⟩
    · simp only [Fin.snoc_last]; exact dlookup_of_runRandom_support' h2 hl1
    · simp only [Fin.snoc_castSucc]; exact hinit j'

end Helpers

/-! ## Adapters into `UnifiedROM` -/

section Adapters

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}

/-- Convert a `TwoRecipientCcaAdversary` to a single-recipient `CcaAdversary` for `w0`,
answering `w1` decryption queries using real Game 0 `decapU12Game0Comp`. -/
def dualToW0Cca (alg : XiphosAlg T) (w1 : WalletSecrets T) (ivkC1 : T.ClassicalIvk)
    (challenge : DecapQuery T) :
    TwoRecipientCcaAdversary T Bool → CcaAdversary T Bool
  | .pure a => .pure a
  | .roQuery i t k => .roQuery i t fun r => dualToW0Cca alg w1 ivkC1 challenge (k r)
  | .decQuery false dq k =>
      .decQuery dq fun out => dualToW0Cca alg w1 ivkC1 challenge (k out)
  | .decQuery true dq k =>
      if dq = challenge then
        dualToW0Cca alg w1 ivkC1 challenge (k .botStage1)
      else
        liftRoBindCca (decapU12Game0Comp alg w1.1 w1.2.1 w1.2.2 ivkC1 dq) fun out =>
          dualToW0Cca alg w1 ivkC1 challenge (k out)

/-- `dualToW0Cca` satisfies `CcaQueryBound` with `qRO' i = qRO i + qD1` and `qD' = qD0`. -/
theorem dualToW0Cca_queryBound (alg : XiphosAlg T) (w1 : WalletSecrets T)
    (ivkC1 : T.ClassicalIvk) (challenge : DecapQuery T)
    {A : TwoRecipientCcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
    (hq : TwoRecipientCcaQueryBound A qRO qD0 qD1) :
    CcaQueryBound (dualToW0Cca alg w1 ivkC1 challenge A) (fun i => qRO i + qD1) qD0 := by
  induction hq with
  | pure a _ _ _ => exact CcaQueryBound.pure a _ _
  | @roQuery i t _ qRO _ qD1 _ ih =>
    exact (CcaQueryBound.roQuery (t := t) ih).mono
      (fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj])
      le_rfl
  | @decQuery0 dq _ _ _ _ _ ih => exact CcaQueryBound.decQuery ih
  | @decQuery1 dq _ qRO qD0 qD1 _ ih =>
    dsimp only [dualToW0Cca]
    split_ifs
    · exact (ih .botStage1).mono (fun _ => by omega) le_rfl
    · have hlift := liftRoToCca_queryBound
        (decapU12Game0Comp_queryBound alg w1.1 w1.2.1 w1.2.2 ivkC1 dq)
      exact (anonCcaBind_queryBound hlift ih).mono
        (fun j => by simp [decap0UnitBudget]; omega)
        (by simp)

/-- `compileCcaGame0` running `dualToW0Cca` equals `compileDualGame0`. -/
theorem compileCcaGame0_dualToW0Cca_eq (alg : XiphosAlg T) (w0 w1 : WalletSecrets T)
    (ivkC0 ivkC1 : T.ClassicalIvk) (challenge : DecapQuery T)
    (A : TwoRecipientCcaAdversary T Bool) :
    compileCcaGame0 alg w0.1 w0.2.1 w0.2.2 ivkC0 challenge
        (dualToW0Cca alg w1 ivkC1 challenge A) =
      compileDualGame0 alg w0 w1 ivkC0 ivkC1 challenge A := by
  induction A with
  | pure a => rfl
  | roQuery i t k ih => exact congrArg _ (funext ih)
  | decQuery r dq k ih =>
    cases r
    · dsimp only [dualToW0Cca, compileCcaGame0, compileDualGame0]
      split_ifs
      · exact ih .botStage1
      · exact congrArg _ (funext ih)
    · dsimp only [dualToW0Cca, compileDualGame0]
      split_ifs
      · exact ih .botStage1
      · rw [compileCcaGame0_liftRoBind]; exact congrArg _ (funext ih)

/-- Single-recipient `UnifiedCcaAdversary` for `w0` that simulates `w1` using fixed secret triple
`w1` and `H_div(w1.matSeed, ·)`. -/
def toW0UnifiedAdv
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (w1 : WalletSecrets T) (B : TwoRecipientAnonAdversary T M) :
    UnifiedCcaAdversary T M where
  run view0 :=
    liftRoBindCca (queryDivSeedsFin w1.2.1 M cfg.diversifiers1) fun rho1 =>
      let pk1s : Fin M → T.Pk := fun j =>
        cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) w1.1)
      let anonView : TwoRecipientAnonView T M :=
        { diversifiers0 := view0.diversifiers, pubKeys0 := view0.pubKeys, ivkC0 := view0.ivkC
          diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
          challenge := view0.challenge }
      dualToW0Cca cfg.alg w1 cfg.ivkC1 view0.challenge (B.run anonView)
  qRO := anonW0Budget M B.qRO B.qD1
  qD := B.qD0
  queryBound view0 := by
    have h1 := liftRoToCca_queryBound
      (queryDivSeedsFin_queryBound w1.2.1 M cfg.diversifiers1)
    exact (anonCcaBind_queryBound h1 fun rho1 =>
      dualToW0Cca_queryBound cfg.alg w1 cfg.ivkC1 view0.challenge (B.queryBound _)).mono
      (fun j => by cases j <;> (dsimp [anonW0Budget]; omega)) (by simp)

/-- Convert a `TwoRecipientCcaAdversary` to a single-recipient `CcaAdversary` for `w1`,
simulating `w0` via `simDecapU12Comp` (tracking `B`'s direct `H_FO` queries in `advFoLog`) and
forwarding `w1` queries (guarded against `challenge0`). -/
def dualToW1SimW0Cca (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (challenge0 : DecapQuery T) :
    TwoRecipientCcaAdversary T Bool → List (T.Msg × T.PkHash × T.FoRand) → CcaAdversary T Bool
  | .pure a, _ => .pure a
  | .roQuery .H_FO (m, pkh) k, advFoLog =>
      .roQuery .H_FO (m, pkh) fun r =>
        dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 (k r) ((m, pkh, r) :: advFoLog)
  | .roQuery i t k, advFoLog =>
      .roQuery i t fun r =>
        dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 (k r) advFoLog
  | .decQuery false dq k, advFoLog =>
      if dq = challenge0 then
        dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 (k .botStage1) advFoLog
      else
        liftRoBindCca (simDecapU12Comp alg pubKeys0 pubPkh0 ivkC0 advFoLog dq) fun out =>
          dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 (k out) advFoLog
  | .decQuery true dq k, advFoLog =>
      if dq = challenge0 then
        dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 (k .botStage1) advFoLog
      else
        .decQuery dq fun out =>
          dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 (k out) advFoLog

/-- `dualToW1SimW0Cca` satisfies `CcaQueryBound` with `anonW1Budget 0 qRO qD0` and `qD1`. -/
theorem dualToW1SimW0Cca_queryBound (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (challenge0 : DecapQuery T) {A : TwoRecipientCcaAdversary T Bool}
    {qRO : XiphosOracleId → ℕ} {qD0 qD1 : ℕ}
    (hq : TwoRecipientCcaQueryBound A qRO qD0 qD1)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    CcaQueryBound (dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 A advFoLog)
      (anonW1Budget 0 qRO qD0) qD1 := by
  induction hq generalizing advFoLog with
  | pure a _ _ _ => exact CcaQueryBound.pure a _ _
  | @roQuery i t _ _ _ _ _ ih =>
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      exact (CcaQueryBound.roQuery fun r => ih r ((m, pkh, r) :: advFoLog)).mono
        (fun j => by cases j <;> simp [Function.update, anonW1Budget]) le_rfl
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact (CcaQueryBound.roQuery fun r => ih r advFoLog).mono
        (fun j => by cases j <;> simp [Function.update, anonW1Budget]) le_rfl
  | @decQuery0 dq _ _ _ _ _ ih =>
    dsimp only [dualToW1SimW0Cca]
    split_ifs
    · exact (ih .botStage1 advFoLog).mono
        (fun j => by cases j <;> simp [anonW1Budget]) le_rfl
    · have hlift := liftRoToCca_queryBound
        (simDecapU12Comp_queryBound alg pubKeys0 pubPkh0 ivkC0 advFoLog dq)
      exact (anonCcaBind_queryBound hlift fun out => ih out advFoLog).mono
        (fun j => by cases j <;> simp [simDecapUnitBudget, anonW1Budget] <;> omega) (by simp)
  | @decQuery1 dq _ _ _ _ _ ih =>
    dsimp only [dualToW1SimW0Cca]
    split_ifs
    · exact (ih .botStage1 advFoLog).mono (fun _ => le_rfl) (Nat.le_succ _)
    · exact CcaQueryBound.decQuery fun out => ih out advFoLog

/-- `compileCcaGame0` running `dualToW1SimW0Cca` equals `compileDualSimW0Game0W1Guard`. -/
theorem compileCcaGame0_dualToW1SimW0Cca_eq (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (w1 : WalletSecrets T) (ivkC1 : T.ClassicalIvk) (challenge0 dummyChal : DecapQuery T)
    (A : TwoRecipientCcaAdversary T Bool) (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    compileCcaGame0 alg w1.1 w1.2.1 w1.2.2 ivkC1 dummyChal
        (dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 A advFoLog) =
      compileDualSimW0Game0W1Guard alg pubKeys0 pubPkh0 ivkC0 w1 ivkC1 challenge0 dummyChal
        A advFoLog := by
  induction A generalizing advFoLog with
  | pure a => rfl
  | roQuery i t k ih =>
    cases i with
    | H_FO => obtain ⟨m, pkh⟩ := t; exact congrArg _ (funext fun r => ih r _)
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact congrArg _ (funext fun r => ih r _)
  | decQuery r dq k ih =>
    cases r
    · dsimp only [dualToW1SimW0Cca, compileDualSimW0Game0W1Guard]
      split_ifs
      · exact ih .botStage1 _
      · rw [compileCcaGame0_liftRoBind]; exact congrArg _ (funext fun out => ih out _)
    · dsimp only [dualToW1SimW0Cca, compileDualSimW0Game0W1Guard]
      by_cases h0 : dq = challenge0
      · simp [h0, ih .botStage1]
      · simp only [h0, ↓reduceIte, compileCcaGame0]
        split_ifs
        · exact ih .botStage1 _
        · exact congrArg _ (funext fun out => ih out _)

/-- `compileCcaGame2` running `dualToW1SimW0Cca` equals `compileDualSimGuard`. -/
theorem compileCcaGame2_dualToW1SimW0Cca_eq (alg : XiphosAlg T)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash) (ivkC0 : T.ClassicalIvk)
    (pubKeys1 : Fin M → T.Div × T.Pk) (pubPkh1 : Fin M → T.PkHash) (ivkC1 : T.ClassicalIvk)
    (challenge0 dummyChal : DecapQuery T)
    (A : TwoRecipientCcaAdversary T Bool) (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    compileCcaGame2 alg pubKeys1 pubPkh1 ivkC1 dummyChal
        (dualToW1SimW0Cca alg pubKeys0 pubPkh0 ivkC0 challenge0 A advFoLog) advFoLog =
      compileDualSimGuard alg pubKeys0 pubPkh0 ivkC0 pubKeys1 pubPkh1 ivkC1
        challenge0 dummyChal A advFoLog := by
  induction A generalizing advFoLog with
  | pure a => rfl
  | roQuery i t k ih =>
    cases i with
    | H_FO => obtain ⟨m, pkh⟩ := t; exact congrArg _ (funext fun r => ih r _)
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact congrArg _ (funext fun r => ih r _)
  | decQuery r dq k ih =>
    cases r
    · dsimp only [dualToW1SimW0Cca, compileDualSimGuard]
      split_ifs
      · exact ih .botStage1 _
      · rw [compileCcaGame2_liftRoBind_noFo alg pubKeys1 pubPkh1 ivkC1 dummyChal
          (simDecapU12Comp_queryBound alg pubKeys0 pubPkh0 ivkC0 advFoLog dq) rfl]
        exact congrArg _ (funext fun out => ih out _)
    · dsimp only [dualToW1SimW0Cca, compileDualSimGuard]
      by_cases h0 : dq = challenge0
      · simp [h0, ih .botStage1]
      · simp only [h0, ↓reduceIte, compileCcaGame2]
        split_ifs
        · exact ih .botStage1 _
        · exact congrArg _ (funext fun out => ih out _)

/-- Single-recipient `UnifiedCcaAdversary` for `w1` that simulates `w0` using fixed uniform
`inst0`, fixed challenge `challenge0 = (epkStar, aeadEncrypt kStar pt0, encodeCt (u, v))`, and
`simDecapU12Comp`, ignoring `view1.challenge`. -/
def toW1SimW0Adv
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (inst0 : MLWRInstance T.Seed Sample M) (u : CtU) (v : CtTag) (kStar : T.AeadKey)
    (B : TwoRecipientAnonAdversary T M) : UnifiedCcaAdversary T M where
  run view1 :=
    let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
    let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
    let chal0 : DecapQuery T :=
      { epk := cfg.epkStar
        aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0
        ctX := cfg.encodeCt (u, v) }
    let anonView : TwoRecipientAnonView T M :=
      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
        diversifiers1 := view1.diversifiers, pubKeys1 := view1.pubKeys, ivkC1 := view1.ivkC
        challenge := chal0 }
    liftRoBindCca (queryPubPkhFin M pk0s) fun pubPkh0 =>
      dualToW1SimW0Cca cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 chal0 (B.run anonView) []
  qRO := anonW1Budget M B.qRO B.qD0
  qD := B.qD1
  queryBound view1 := by
    let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
    have h1 := liftRoToCca_queryBound (queryPubPkhFin_queryBound M pk0s)
    exact (anonCcaBind_queryBound h1 fun pubPkh0 =>
      dualToW1SimW0Cca_queryBound cfg.alg _ pubPkh0 cfg.ivkC0 _ (B.queryBound _) []).mono
      (fun j => by cases j <;> simp [anonW1Budget]) (by simp)

end Adapters

/-! ## Coupling lemmas for recipient lifting, pruning, dummy challenge, and key replacement -/

section CouplingSteps

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- **Single-recipient lifting (exact equality):** `twoRecipientAnonGameDist cfg B false` equals
sampling `w1` and running `unifiedGame0Dist` for recipient `w0` with `toW0UnifiedAdv cfg w1 B`. -/
theorem twoRecipientAnonGameDist_false_eq
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) :
    twoRecipientAnonGameDist cfg B false =
      (walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
        unifiedGame0Dist cfg.toUnifiedConfig0 (toW0UnifiedAdv cfg w1 B) false := by
  unfold twoRecipientAnonGameDist unifiedGame0Dist
  rw [PMF.bind_comm (walletSecretsDist cfg.pke.keyCfg.secretDist)
    (walletSecretsDist cfg.pke.keyCfg.secretDist)]
  refine congrArg _ (funext fun w1 => ?_)
  simp only [walletSecretsDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext s0; congr 1; funext ms0; congr 1; funext z0; congr 1; funext mStar
  dsimp only [toDualGame0Comp, toGame0Comp, toW0UnifiedAdv, TwoRecipientAnonConfig.toUnifiedConfig0,
    TwoRecipientAnonConfig.challengePt, Game234Config.toPublicView, Game234Config.challengePt,
    Game234Config.challengeEcdhSS, Game234Config.seededPke, MKeyPkeScheme.ofSeeded,
    MLWRConfig.ofSeeded, MKeyPkeScheme.encrypt]
  simp only [Bool.false_eq_true, ↓reduceIte, cfg.encodePk_roundProd]
  rw [runRandom_bind (queryDivSeedsFin ms0 M cfg.diversifiers0) _ [],
      runRandom_bind (queryDivSeedsFin ms0 M cfg.diversifiers0) _ []]
  simp only [PMF.map_bind]
  refine congrArg _ (funext fun ⟨rho0, log0⟩ => ?_)
  dsimp only [Bind.bind, MultiOracleComp.bind]
  let q5 : XiphosOracleId → ℕ := fun
    | .H_pk | .H_FO | .H_ct | .H_ss | .H_KDF => 1
    | _ => 0
  have hqb5 (pkStar : T.Pk) (ctOf : T.FoRand → T.Ct) (ecdhSS : T.ClassicalSS) :
      (MultiOracleComp.query (spec := xiphosOracleSpec T) .H_pk pkStar fun pkhStar =>
       .query .H_FO (mStar, pkhStar) fun rStar =>
       .query .H_ct (ctOf rStar) fun cthStar =>
       .query .H_ss (mStar, cthStar) fun ssStar =>
       .query .H_KDF (ecdhSS, cfg.epkStar, ssStar) fun kStar =>
       .pure (pkhStar, rStar, cthStar, ssStar, kStar)).QueryBound q5 :=
    (MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.query fun _ =>
      MultiOracleComp.QueryBound.pure _ (fun _ => 0)).mono fun j => by
        cases j <;> simp [Function.update, q5]
  let pkStar0 : T.Pk := cfg.alg.derivePk s0 (rho0 cfg.challengeIdx0)
  let ctOf0 : T.FoRand → T.Ct := fun rStar =>
    cfg.encodeCt (cfg.pke.encU (cfg.genMat (rho0 cfg.challengeIdx0)) (cfg.genSecret rStar),
      cfg.pke.maskMsg
        (cfg.pke.encMask (cfg.pke.keyCfg.roundProd (cfg.genMat (rho0 cfg.challengeIdx0)) s0)
          (cfg.genSecret rStar))
        mStar)
  let ecdhSS0 : T.ClassicalSS := cfg.alg.kaAgree cfg.ivkC0 cfg.epkStar
  let f0 : (Fin M → T.Seed) →
      (T.PkHash × T.FoRand × T.CtHash × T.SharedSecret × T.AeadKey) →
      MultiOracleComp (xiphosOracleSpec T) Bool := fun rho1 ⟨_, rStar, _, _, kStar⟩ =>
    let pk0s : Fin M → T.Pk := fun j => cfg.alg.derivePk s0 (rho0 j)
    let pk1s : Fin M → T.Pk := fun j => cfg.alg.derivePk w1.1 (rho1 j)
    let chal : DecapQuery T :=
      { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0, ctX := ctOf0 rStar }
    let anonView : TwoRecipientAnonView T M :=
      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
        diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
        challenge := chal }
    compileDualGame0 cfg.alg (s0, ms0, z0) w1 cfg.ivkC0 cfg.ivkC1 chal (B.run anonView)
  simp only [compileCcaGame0_liftRoBind]
  refine (runRandom_fst_queryDiv_comm_comp w1.2.1 cfg.diversifiers1
    (MultiOracleComp.query .H_pk pkStar0 fun pkhStar =>
     .query .H_FO (mStar, pkhStar) fun rStar =>
     .query .H_ct (ctOf0 rStar) fun cthStar =>
     .query .H_ss (mStar, cthStar) fun ssStar =>
     .query .H_KDF (ecdhSS0, cfg.epkStar, ssStar) fun kStar =>
     .pure (pkhStar, rStar, cthStar, ssStar, kStar))
    (hqb5 pkStar0 ctOf0 ecdhSS0) rfl f0 log0).trans ?_
  dsimp only [Bind.bind, MultiOracleComp.bind, pkStar0, ctOf0, ecdhSS0, f0]
  refine congrArg (PMF.map Prod.fst)
    (congrArg (fun (c : MultiOracleComp (xiphosOracleSpec T) Bool) => c.runRandom log0) ?_)
  congr 1; funext pkhStar; congr 1; funext rStar; congr 1; funext cthStar
  congr 1; funext ssStar; congr 1; funext kStar
  exact congrArg (Bind.bind _) (funext fun rho1 =>
    (compileCcaGame0_dualToW0Cca_eq cfg.alg (s0, ms0, z0) w1 cfg.ivkC0 cfg.ivkC1 _ _).symm)

/-- Good invariant for cross-recipient `H_FO` pruning: no `H_pk` collision and no `H_div` answer
hits `w0`'s published seeds `rho0`. -/
private def CleanCrossOk (rho0 : Fin M → T.Seed) (log : (xiphosOracleSpec T).Log) : Prop :=
  log.NodupKeys ∧ ¬ log.HasCollision .H_pk ∧
    ∀ ms d r, ⟨⟨.H_div, (ms, d)⟩, r⟩ ∈ log → r ∉ Set.range rho0

/-- Bad event negating `CleanCrossOk`: an `H_pk` collision or an `H_div` hit on `rho0`. -/
private def BadCross (rho0 : Fin M → T.Seed) (log : (xiphosOracleSpec T).Log) : Prop :=
  log.HasCollision .H_pk ∨
    ∃ ms d r, ⟨⟨.H_div, (ms, d)⟩, r⟩ ∈ log ∧ r ∈ Set.range rho0

/-- Extending the log with a fresh query outside `H_div` and `H_pk` preserves `CleanCrossOk`. -/
private theorem cleanCrossOk_step_other {rho0 : Fin M → T.Seed}
    {log : (xiphosOracleSpec T).Log} {i : XiphosOracleId}
    (hdiv : i ≠ .H_div) (hpk : i ≠ .H_pk)
    {t : (xiphosOracleSpec T).domain i} {r : (xiphosOracleSpec T).range i}
    (hnone : log.dlookup ⟨i, t⟩ = none) (hok : CleanCrossOk rho0 log) :
    CleanCrossOk rho0 (⟨⟨i, t⟩, r⟩ :: log) := by
  refine ⟨List.nodupKeys_cons.mpr ⟨by rwa [← List.dlookup_eq_none], hok.1⟩, ?_, ?_⟩
  · rintro ⟨x, y, v, hne, hx, hy⟩
    have hx' : (⟨⟨.H_pk, x⟩, v⟩ :
        Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1) ∈ log :=
      (List.mem_cons.mp hx).elim (fun h => absurd (congrArg (fun e => e.1.1) h).symm hpk) id
    have hy' : (⟨⟨.H_pk, y⟩, v⟩ :
        Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1) ∈ log :=
      (List.mem_cons.mp hy).elim (fun h => absurd (congrArg (fun e => e.1.1) h).symm hpk) id
    exact hok.2.1 ⟨x, y, v, hne, hx', hy'⟩
  · intro ms d r' hm
    exact (List.mem_cons.mp hm).elim
      (fun h => absurd (congrArg (fun e => e.1.1) h).symm hdiv) (hok.2.2 ms d r')

/-- When `BadCross` already holds in `l`, both sides are bounded by the opposite event plus the
bad-event probability `1`. -/
private theorem badCross_step_one {rho0 : Fin M → T.Seed} {E : Set Bool}
    {l : (xiphosOracleSpec T).Log} (hb : BadCross rho0 l)
    (c1 c2 : MultiOracleComp (xiphosOracleSpec T) Bool) :
    (c1.runRandom l).toOuterMeasure {y | y.1 ∈ E} ≤
      (c2.runRandom l).toOuterMeasure {y | y.1 ∈ E} +
        (c2.runRandom l).toOuterMeasure {y | BadCross rho0 y.2} ∧
    (c2.runRandom l).toOuterMeasure {y | y.1 ∈ E} ≤
      (c1.runRandom l).toOuterMeasure {y | y.1 ∈ E} +
        (c2.runRandom l).toOuterMeasure {y | BadCross rho0 y.2} := by
  have hone : (c2.runRandom l).toOuterMeasure {y | BadCross rho0 y.2} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun z hz => by
      have hs := runRandom_log_subset hz
      exact hb.elim (fun hc => Or.inl (hasCollision_mono' hs hc))
        (fun ⟨ms, d, r', hm, hr⟩ => Or.inr ⟨ms, d, r', hs hm, hr⟩)
  rw [hone]
  exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
         (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩

/-- Query-step lifting for symmetric two-sided outer-measure bounds up to `BadCross`. -/
private theorem badCross_query_step {rho0 : Fin M → T.Seed} {E : Set Bool}
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
    {k1 k2 : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool}
    {l : (xiphosOracleSpec T).Log}
    (hstep : ∀ r l',
      (⟨⟨i, t⟩, r⟩ : Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1) ∈ l' →
      ((l' = l ∧ l.dlookup ⟨i, t⟩ = some r) ∨
       (l.dlookup ⟨i, t⟩ = none ∧ l' = ⟨⟨i, t⟩, r⟩ :: l)) →
      ((k1 r).runRandom l').toOuterMeasure {y | y.1 ∈ E} ≤
        ((k2 r).runRandom l').toOuterMeasure {y | y.1 ∈ E} +
          ((k2 r).runRandom l').toOuterMeasure {y | BadCross rho0 y.2} ∧
      ((k2 r).runRandom l').toOuterMeasure {y | y.1 ∈ E} ≤
        ((k1 r).runRandom l').toOuterMeasure {y | y.1 ∈ E} +
          ((k2 r).runRandom l').toOuterMeasure {y | BadCross rho0 y.2}) :
    ((MultiOracleComp.query i t k1).runRandom l).toOuterMeasure {y | y.1 ∈ E} ≤
      ((MultiOracleComp.query i t k2).runRandom l).toOuterMeasure {y | y.1 ∈ E} +
        ((MultiOracleComp.query i t k2).runRandom l).toOuterMeasure {y | BadCross rho0 y.2} ∧
    ((MultiOracleComp.query i t k2).runRandom l).toOuterMeasure {y | y.1 ∈ E} ≤
      ((MultiOracleComp.query i t k1).runRandom l).toOuterMeasure {y | y.1 ∈ E} +
        ((MultiOracleComp.query i t k2).runRandom l).toOuterMeasure {y | BadCross rho0 y.2} := by
  cases hl : l.dlookup ⟨i, t⟩ with
  | some r =>
    rw [runRandom_query_some hl, runRandom_query_some hl]
    exact hstep r l (List.of_mem_dlookup hl) (Or.inl ⟨rfl, hl⟩)
  | none =>
    rw [runRandom_query_none hl, runRandom_query_none hl]
    simp_rw [PMF.toOuterMeasure_bind_apply]
    have lift (f g b : (xiphosOracleSpec T).range i → ℝ≥0∞) (h : ∀ r, f r ≤ g r + b r) :
        ∑' r, uniform _ r * f r ≤ ∑' r, uniform _ r * g r + ∑' r, uniform _ r * b r := by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun r => (mul_le_mul_right (h r) _).trans_eq (mul_add _ _ _)
    exact ⟨lift _ _ _ fun r => (hstep r _ List.mem_cons_self (Or.inr ⟨hl, rfl⟩)).1,
           lift _ _ _ fun r => (hstep r _ List.mem_cons_self (Or.inr ⟨hl, rfl⟩)).2⟩

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Identical-until-`BadCross` coupling between `compileCcaGame2` wrapping `dualToW0Cca` and
`compileDualSimW0Game0W1` when `advFoLog0` and `advFoLogB` agree after `filterRangePkh`. -/
private theorem compileCcaGame2_wrap_w1_to_clean_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (inst0 : MLWRInstance T.Seed Sample M) (pubPkh0 : Fin M → T.PkHash)
    (w1 : WalletSecrets T) (challenge : DecapQuery T)
    (A : TwoRecipientCcaAdversary T Bool)
    (advFoLog0 advFoLogB : List (T.Msg × T.PkHash × T.FoRand))
    (log : (xiphosOracleSpec T).Log)
    (hpub0 : ∀ j : Fin M, log.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ =
      some (pubPkh0 j))
    (hagr : filterRangePkh pubPkh0 advFoLog0 = filterRangePkh pubPkh0 advFoLogB)
    (hok : CleanCrossOk inst0.1 log) (E : Set Bool) :
    let pubKeys0 : Fin M → T.Div × T.Pk := fun j =>
      (cfg.diversifiers0 j, cfg.encodePk (inst0.1 j) (inst0.2 j))
    ((compileCcaGame2 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 challenge
        (dualToW0Cca cfg.alg w1 cfg.ivkC1 challenge A) advFoLog0).runRandom log).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
        w1 cfg.ivkC1 challenge A advFoLogB).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
        ((compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
          w1 cfg.ivkC1 challenge A advFoLogB).runRandom log).toOuterMeasure
          {y | BadCross inst0.1 y.2} ∧
    ((compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
        w1 cfg.ivkC1 challenge A advFoLogB).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
      ((compileCcaGame2 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 challenge
        (dualToW0Cca cfg.alg w1 cfg.ivkC1 challenge A) advFoLog0).runRandom log).toOuterMeasure
        {y | y.1 ∈ E} +
        ((compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
          w1 cfg.ivkC1 challenge A advFoLogB).runRandom log).toOuterMeasure
          {y | BadCross inst0.1 y.2} := by
  induction A generalizing advFoLog0 advFoLogB log with
  | pure a => exact ⟨le_add_right le_rfl, le_add_right le_rfl⟩
  | roQuery i t k ih =>
    intro pubKeys0
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      have hagr' (r : T.FoRand) :
          filterRangePkh pubPkh0 ((m, pkh, r) :: advFoLog0) =
            filterRangePkh pubPkh0 ((m, pkh, r) :: advFoLogB) := by
        simp only [filterRangePkh, List.filter_cons]; split_ifs
        · exact congrArg _ hagr
        · exact hagr
      dsimp only [dualToW0Cca, compileCcaGame2, compileDualSimW0Game0W1]
      refine badCross_query_step fun r l1 _ h1 => ?_
      rcases h1 with ⟨rfl, _⟩ | ⟨hn, rfl⟩
      · exact ih r _ _ _ hpub0 (hagr' r) hok
      · exact ih r _ _ _ (fun j => dlookup_cons_of_some' hn (hpub0 j)) (hagr' r)
          (cleanCrossOk_step_other (by decide) (by decide) hn hok)
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      dsimp only [dualToW0Cca, compileCcaGame2, compileDualSimW0Game0W1]
      refine badCross_query_step fun r l1 _ h1 => ?_
      by_cases hb1 : BadCross inst0.1 l1
      · exact badCross_step_one hb1 _ _
      · dsimp only [BadCross] at hb1; push Not at hb1
        rcases h1 with ⟨rfl, _⟩ | ⟨hn, rfl⟩
        · exact ih r _ _ _ hpub0 hagr hok
        · exact ih r _ _ _ (fun j => dlookup_cons_of_some' hn (hpub0 j)) hagr
            ⟨List.nodupKeys_cons.mpr ⟨by rwa [← List.dlookup_eq_none], hok.1⟩, hb1.1, hb1.2⟩
  | decQuery r dq k ih =>
    intro pubKeys0
    cases r
    · dsimp only [dualToW0Cca, compileCcaGame2, compileDualSimW0Game0W1]
      split_ifs
      · exact ih .botStage1 advFoLog0 advFoLogB log hpub0 hagr hok
      · rw [simDecapU12Comp_congr_filter cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 dq hagr,
            runRandom_bind (simDecapU12Comp cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 advFoLogB dq) _ log,
            runRandom_bind (simDecapU12Comp cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 advFoLogB dq) _ log]
        simp_rw [PMF.toOuterMeasure_bind_apply]
        let μs := (simDecapU12Comp cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 advFoLogB dq).runRandom log
        have lift (f g b : U12Outcome T.Note × (xiphosOracleSpec T).Log → ℝ≥0∞)
            (h : ∀ y ∈ μs.support, f y ≤ g y + b y) :
            ∑' y, μs y * f y ≤ ∑' y, μs y * g y + ∑' y, μs y * b y := by
          rw [← ENNReal.tsum_add]
          exact ENNReal.tsum_le_tsum fun y => by
            by_cases hy : y ∈ μs.support
            · exact (mul_le_mul_right (h y hy) _).trans_eq (mul_add _ _ _)
            · simp [show μs y = 0 by simpa [PMF.mem_support_iff] using hy]
        exact ⟨lift _ _ _ fun y hy => by
          by_cases hb : BadCross inst0.1 y.2
          · exact (badCross_step_one hb _ _).1
          · dsimp only [BadCross] at hb; push Not at hb
            exact (ih y.1 advFoLog0 advFoLogB y.2
              (fun j => dlookup_of_runRandom_support' hy (hpub0 j)) hagr
              ⟨runRandom_preserves_nodup hy hok.1, hb.1, hb.2⟩).1,
        lift _ _ _ fun y hy => by
          by_cases hb : BadCross inst0.1 y.2
          · exact (badCross_step_one hb _ _).2
          · dsimp only [BadCross] at hb; push Not at hb
            exact (ih y.1 advFoLog0 advFoLogB y.2
              (fun j => dlookup_of_runRandom_support' hy (hpub0 j)) hagr
              ⟨runRandom_preserves_nodup hy hok.1, hb.1, hb.2⟩).2⟩
    · dsimp only [dualToW0Cca, compileDualSimW0Game0W1]
      split_ifs
      · exact ih .botStage1 advFoLog0 advFoLogB log hpub0 hagr hok
      · have hcomp0 :
            compileCcaGame2 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 challenge
              (liftRoBindCca (decapU12Game0Comp cfg.alg w1.1 w1.2.1 w1.2.2 cfg.ivkC1 dq) fun out =>
                dualToW0Cca cfg.alg w1 cfg.ivkC1 challenge (k out)) advFoLog0 =
            let m := cfg.alg.pkeDecrypt w1.1 dq.ctX
            let ecdhSS := cfg.alg.kaAgree cfg.ivkC1 dq.epk
            .query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX =>
            .query .H_fb (w1.2.2, cth) fun dummyMatSeed =>
            .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
            let pt? := cfg.alg.aeadDecrypt kEnc dq.aeadCt
            let (selMatSeed, selD) := match pt? with
              | some pt => (w1.2.1, cfg.alg.extractDiv pt)
              | none => (dummyMatSeed, cfg.alg.zeroDiv)
            .query .H_div (selMatSeed, selD) fun rhoD =>
            let pkD := cfg.alg.derivePk w1.1 rhoD
            .query .H_pk pkD fun pkhD =>
            .query .H_FO (m, pkhD) fun rPrime =>
            let out := match pt? with
              | none => U12Outcome.botStage1
              | some pt =>
                if dq.ctX = cfg.alg.pkeEncrypt rPrime pkD m then
                  match cfg.alg.checkNote cfg.ivkC1 dq.epk pt with
                  | none => .botStage2
                  | some n => .note n
                else .botStage1
            compileCcaGame2 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 challenge
              (dualToW0Cca cfg.alg w1 cfg.ivkC1 challenge (k out))
              ((m, pkhD, rPrime) :: advFoLog0) := by
          dsimp only [decapU12Game0Comp, liftRoBindCca, liftRoToCca, anonCcaBind, compileCcaGame2]
          congr 1; funext cth; congr 1; funext ssX; congr 1; funext dummyMs
          congr 1; funext kEnc; congr 1; funext rhoD; congr 1; funext pkhD; congr 1; funext rPrime
          cases cfg.alg.aeadDecrypt kEnc dq.aeadCt with
          | none => rfl
          | some pt =>
            dsimp only; split_ifs
            · cases cfg.alg.checkNote cfg.ivkC1 dq.epk pt <;> rfl
            · rfl
        have hcompB :
            (decapU12Game0Comp cfg.alg w1.1 w1.2.1 w1.2.2 cfg.ivkC1 dq >>= fun out =>
              compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1
                challenge (k out) advFoLogB) =
            let m := cfg.alg.pkeDecrypt w1.1 dq.ctX
            let ecdhSS := cfg.alg.kaAgree cfg.ivkC1 dq.epk
            .query .H_ct dq.ctX fun cth =>
            .query .H_ss (m, cth) fun ssX =>
            .query .H_fb (w1.2.2, cth) fun dummyMatSeed =>
            .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc =>
            let pt? := cfg.alg.aeadDecrypt kEnc dq.aeadCt
            let (selMatSeed, selD) := match pt? with
              | some pt => (w1.2.1, cfg.alg.extractDiv pt)
              | none => (dummyMatSeed, cfg.alg.zeroDiv)
            .query .H_div (selMatSeed, selD) fun rhoD =>
            let pkD := cfg.alg.derivePk w1.1 rhoD
            .query .H_pk pkD fun pkhD =>
            .query .H_FO (m, pkhD) fun rPrime =>
            let out := match pt? with
              | none => U12Outcome.botStage1
              | some pt =>
                if dq.ctX = cfg.alg.pkeEncrypt rPrime pkD m then
                  match cfg.alg.checkNote cfg.ivkC1 dq.epk pt with
                  | none => .botStage2
                  | some n => .note n
                else .botStage1
            compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1
              challenge (k out) advFoLogB := by
          dsimp only [decapU12Game0Comp, Bind.bind, MultiOracleComp.bind]
          congr 1; funext cth; congr 1; funext ssX; congr 1; funext dummyMs
          congr 1; funext kEnc; congr 1; funext rhoD; congr 1; funext pkhD; congr 1; funext rPrime
          cases cfg.alg.aeadDecrypt kEnc dq.aeadCt with
          | none => rfl
          | some pt =>
            dsimp only; split_ifs
            · cases cfg.alg.checkNote cfg.ivkC1 dq.epk pt <;> rfl
            · rfl
        rw [hcomp0, hcompB]
        refine badCross_query_step fun cth l1 _ h1 => ?_
        have ⟨hp1, ho1⟩ :
            (∀ j, l1.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ = some (pubPkh0 j)) ∧
              CleanCrossOk inst0.1 l1 :=
          h1.elim (fun ⟨e, _⟩ => e ▸ ⟨hpub0, hok⟩) fun ⟨hn, e⟩ => e ▸
            ⟨fun j => dlookup_cons_of_some' hn (hpub0 j),
             cleanCrossOk_step_other (by decide) (by decide) hn hok⟩
        refine badCross_query_step fun ssX l2 _ h2 => ?_
        have ⟨hp2, ho2⟩ :
            (∀ j, l2.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ = some (pubPkh0 j)) ∧
              CleanCrossOk inst0.1 l2 :=
          h2.elim (fun ⟨e, _⟩ => e ▸ ⟨hp1, ho1⟩) fun ⟨hn, e⟩ => e ▸
            ⟨fun j => dlookup_cons_of_some' hn (hp1 j),
             cleanCrossOk_step_other (by decide) (by decide) hn ho1⟩
        refine badCross_query_step fun dummyMs l3 _ h3 => ?_
        have ⟨hp3, ho3⟩ :
            (∀ j, l3.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ = some (pubPkh0 j)) ∧
              CleanCrossOk inst0.1 l3 :=
          h3.elim (fun ⟨e, _⟩ => e ▸ ⟨hp2, ho2⟩) fun ⟨hn, e⟩ => e ▸
            ⟨fun j => dlookup_cons_of_some' hn (hp2 j),
             cleanCrossOk_step_other (by decide) (by decide) hn ho2⟩
        refine badCross_query_step fun kEnc l4 _ h4 => ?_
        have ⟨hp4, ho4⟩ :
            (∀ j, l4.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ = some (pubPkh0 j)) ∧
              CleanCrossOk inst0.1 l4 :=
          h4.elim (fun ⟨e, _⟩ => e ▸ ⟨hp3, ho3⟩) fun ⟨hn, e⟩ => e ▸
            ⟨fun j => dlookup_cons_of_some' hn (hp3 j),
             cleanCrossOk_step_other (by decide) (by decide) hn ho3⟩
        refine badCross_query_step fun rhoD l5 hmem5 h5 => ?_
        by_cases hb5 : BadCross inst0.1 l5
        · exact badCross_step_one hb5 _ _
        · have ⟨hp5, ho5⟩ :
              (∀ j, l5.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ = some (pubPkh0 j)) ∧
                CleanCrossOk inst0.1 l5 := by
            rcases h5 with ⟨rfl, _⟩ | ⟨hn, rfl⟩
            · exact ⟨hp4, ho4⟩
            · dsimp only [BadCross] at hb5; push Not at hb5
              exact ⟨fun j => dlookup_cons_of_some' hn (hp4 j),
                ⟨List.nodupKeys_cons.mpr ⟨by rwa [← List.dlookup_eq_none], ho4.1⟩, hb5.1, hb5.2⟩⟩
          refine badCross_query_step fun pkhD l6 hmem6 h6 => ?_
          by_cases hb6 : BadCross inst0.1 l6
          · exact badCross_step_one hb6 _ _
          · have ⟨hp6, ho6⟩ :
                (∀ j, l6.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ =
                  some (pubPkh0 j)) ∧ CleanCrossOk inst0.1 l6 := by
              rcases h6 with ⟨rfl, _⟩ | ⟨hn, rfl⟩
              · exact ⟨hp5, ho5⟩
              · dsimp only [BadCross] at hb6; push Not at hb6
                exact ⟨fun j => dlookup_cons_of_some' hn (hp5 j),
                  ⟨List.nodupKeys_cons.mpr ⟨by rwa [← List.dlookup_eq_none], ho5.1⟩, hb6.1, hb6.2⟩⟩
            have hsub56 : l5 ⊆ l6 := by
              rcases h6 with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact List.Subset.refl _
              · exact List.subset_cons_self _ _
            refine badCross_query_step fun rPrime l7 _ h7 => ?_
            have ⟨hp7, ho7⟩ :
                (∀ j, l7.dlookup ⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩ =
                  some (pubPkh0 j)) ∧ CleanCrossOk inst0.1 l7 := by
              rcases h7 with ⟨rfl, _⟩ | ⟨hn, rfl⟩
              · exact ⟨hp6, ho6⟩
              · exact ⟨fun j => dlookup_cons_of_some' hn (hp6 j),
                  cleanCrossOk_step_other (by decide) (by decide) hn ho6⟩
            have hsub67 : l6 ⊆ l7 := by
              rcases h7 with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact List.Subset.refl _
              · exact List.subset_cons_self _ _
            have hpkh_false : inPkhRange pubPkh0 pkhD = false := by
              by_contra hne
              have ht : inPkhRange pubPkh0 pkhD = true := by
                cases hv : inPkhRange pubPkh0 pkhD <;> simp_all
              obtain ⟨j, hj⟩ := (inPkhRange_eq_true_iff pubPkh0 pkhD).mp ht
              have hmem0 : (⟨⟨.H_pk, cfg.encodePk (inst0.1 j) (inst0.2 j)⟩, pkhD⟩ :
                  Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1) ∈ l7 := by
                rw [← hj]; exact List.of_mem_dlookup (hp7 j)
              have hmem1 : (⟨⟨.H_pk, cfg.alg.derivePk w1.1 rhoD⟩, pkhD⟩ :
                  Σ q : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range q.1) ∈ l7 :=
                hsub67 hmem6
              have hpkNe : cfg.encodePk (inst0.1 j) (inst0.2 j) ≠ cfg.alg.derivePk w1.1 rhoD := by
                intro heq
                have := congrArg cfg.alg.pkSeed heq
                rw [cfg.pkSeed_encodePk, cfg.alg.pkSeed_derivePk] at this
                exact ho7.2.2 _ _ rhoD (hsub67 (hsub56 hmem5)) ⟨j, this⟩
              exact ho7.2.1 ⟨cfg.encodePk (inst0.1 j) (inst0.2 j), cfg.alg.derivePk w1.1 rhoD,
                pkhD, hpkNe, hmem0, hmem1⟩
            have hagr7 : filterRangePkh pubPkh0 ((cfg.alg.pkeDecrypt w1.1 dq.ctX, pkhD, rPrime) ::
                advFoLog0) = filterRangePkh pubPkh0 advFoLogB := by
              simp only [filterRangePkh, List.filter_cons, hpkh_false,
                Bool.false_eq_true, ↓reduceIte]
              exact hagr
            exact ih _ _ advFoLogB l7 hp7 hagr7 ho7

omit [Fintype CtMask] [Nonempty CtMask] in
/-- Cross-recipient `H_FO` pruning: drop `w1`'s internal `H_FO` queries from `simDecapU12Comp(w0)`'s
`advFoLog`, charging only `H_pk` collisions and `H_div` hits in `Set.range inst0.1`. -/
theorem anon_H0_to_clean_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) :
    pmfDist
      ((walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
        unifiedGame4Dist cfg.toUnifiedConfig0 (toW0UnifiedAdv cfg w1 B) false)
      (anonCleanDist cfg B) ≤
      ((M + B.qRO .H_pk + B.qD1).choose 2 : ℝ≥0∞) / Fintype.card T.PkHash +
      (((M + B.qRO .H_div + B.qD1) * M : ℕ) : ℝ≥0∞) / Fintype.card T.Seed := by
  have hswap :
      ((walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
        unifiedGame4Dist cfg.toUnifiedConfig0 (toW0UnifiedAdv cfg w1 B) false) =
      (anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
        (walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
          let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
          let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
          let chal : DecapQuery T :=
            { epk := cfg.epkStar
              aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0
              ctX := cfg.encodeCt (u, v) }
          let comp :=
            queryPubPkhFin M pk0s >>= fun pubPkh0 =>
            queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 =>
              let pk1s : Fin M → T.Pk := fun j =>
                cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) w1.1)
              let view : TwoRecipientAnonView T M :=
                { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
                  diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
                  challenge := chal }
              compileCcaGame2 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 chal
                (dualToW0Cca cfg.alg w1 cfg.ivkC1 chal (B.run view)) []
          (comp.runRandom []).map Prod.fst := by
    unfold unifiedGame4Dist game4Dist anonW0OuterDist
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]; congr 1; funext inst0
    rw [PMF.bind_comm]; congr 1; funext u
    rw [PMF.bind_comm]; congr 1; funext v
    rw [PMF.bind_comm (uniform T.AeadKey) (walletSecretsDist cfg.pke.keyCfg.secretDist)]
    congr 1; funext w1
    trans (uniform T.AeadKey).bind fun kStar =>
      (uniform T.PkHash).bind fun pkhStar =>
      (uniform T.CtHash).bind fun cthStar =>
        ((toGame2Comp cfg.alg (toW0UnifiedAdv cfg w1 B)
            (cfg.toUnifiedConfig0.cfg.toPublicView inst0 (u, v)
              (cfg.alg.aeadEncrypt kStar cfg.pt0))).runRandom
          (cfg.toUnifiedConfig0.cfg.pubLog inst0 (u, v) pkhStar cthStar)).map Prod.fst
    · simp only [Game234Config.challengePt, Bool.false_eq_true, ↓reduceIte]
      trans (uniform T.PkHash).bind fun pkhStar =>
        (uniform T.AeadKey).bind fun kStar =>
        (uniform T.CtHash).bind fun cthStar =>
          ((toGame2Comp cfg.alg (toW0UnifiedAdv cfg w1 B)
              (cfg.toUnifiedConfig0.cfg.toPublicView inst0 (u, v)
                (cfg.alg.aeadEncrypt kStar cfg.pt0))).runRandom
            (cfg.toUnifiedConfig0.cfg.pubLog inst0 (u, v) pkhStar cthStar)).map Prod.fst
      · congr 1; funext pkhStar; exact PMF.bind_comm _ _ _
      · rw [PMF.bind_comm (uniform T.PkHash) (uniform T.AeadKey)]
    · congr 1; funext kStar
      dsimp only [Game234Config.pubLog]
      rw [pubLog_runRandom_fst_eq_nil]
      dsimp only [toGame2Comp, toW0UnifiedAdv, Game234Config.toPublicView,
        TwoRecipientAnonConfig.toUnifiedConfig0]
      refine congrArg (PMF.map Prod.fst) ?_
      rw [runRandom_bind (queryPubPkhFin M _) _ [], runRandom_bind (queryPubPkhFin M _) _ []]
      congr 1; funext ⟨pubPkh0, l1⟩
      rw [compileCcaGame2_liftRoBind_noFo cfg.alg _ pubPkh0 cfg.ivkC0 _
        (queryDivSeedsFin_queryBound w1.2.1 M cfg.diversifiers1) (by simp)]
  rw [hswap]; unfold anonCleanDist
  refine (pmfDist_bind_le _ _ _ (fun _ => _) fun ⟨inst0, u, v, kStar⟩ => ?_).trans_eq
    (pmf_tsum_mul_const _ _)
  refine (pmfDist_bind_le _ _ _ (fun _ => _) fun w1 => ?_).trans_eq (pmf_tsum_mul_const _ _)
  let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
  let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
  let chal : DecapQuery T :=
    { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0, ctX := cfg.encodeCt (u, v) }
  let pref := queryPubPkhFin M pk0s >>= fun pubPkh0 =>
    queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 => .pure (pubPkh0, rho1)
  let body0 (p : (Fin M → T.PkHash) × (Fin M → T.Seed)) :=
    let pk1s j := cfg.encodePk (p.2 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (p.2 j)) w1.1)
    let view : TwoRecipientAnonView T M :=
      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
        diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
        challenge := chal }
    compileCcaGame2 cfg.alg pubKeys0 p.1 cfg.ivkC0 chal
      (dualToW0Cca cfg.alg w1 cfg.ivkC1 chal (B.run view)) []
  let bodyB (p : (Fin M → T.PkHash) × (Fin M → T.Seed)) :=
    let pk1s j := cfg.encodePk (p.2 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (p.2 j)) w1.1)
    let view : TwoRecipientAnonView T M :=
      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
        diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
        challenge := chal }
    compileDualSimW0Game0W1 cfg.alg pubKeys0 p.1 cfg.ivkC0 w1 cfg.ivkC1 chal (B.run view) []
  have hcomp0 : (pref >>= body0) =
      (queryPubPkhFin M pk0s >>= fun pubPkh0 =>
       queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 =>
       body0 (pubPkh0, rho1)) := by
    have hassoc {α β γ : Type} (a : MultiOracleComp (xiphosOracleSpec T) α)
        (f : α → MultiOracleComp (xiphosOracleSpec T) β)
        (g : β → MultiOracleComp (xiphosOracleSpec T) γ) :
        ((a >>= f) >>= g) = (a >>= fun x => f x >>= g) := by
      induction a with
      | pure x => rfl
      | query i t k ih => exact congrArg _ (funext ih)
    dsimp only [pref]; rw [hassoc]; congr 1; funext pubPkh0; rw [hassoc]; rfl
  have hcompB : (pref >>= bodyB) =
      (queryPubPkhFin M pk0s >>= fun pubPkh0 =>
       queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 =>
       bodyB (pubPkh0, rho1)) := by
    have hassoc {α β γ : Type} (a : MultiOracleComp (xiphosOracleSpec T) α)
        (f : α → MultiOracleComp (xiphosOracleSpec T) β)
        (g : β → MultiOracleComp (xiphosOracleSpec T) γ) :
        ((a >>= f) >>= g) = (a >>= fun x => f x >>= g) := by
      induction a with
      | pure x => rfl
      | query i t k ih => exact congrArg _ (funext ih)
    dsimp only [pref]; rw [hassoc]; congr 1; funext pubPkh0; rw [hassoc]; rfl
  change pmfDist (((queryPubPkhFin M pk0s >>= fun pubPkh0 =>
      queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 =>
      body0 (pubPkh0, rho1)).runRandom []).map Prod.fst)
    (((queryPubPkhFin M pk0s >>= fun pubPkh0 =>
      queryDivSeedsFin w1.2.1 M cfg.diversifiers1 >>= fun rho1 =>
      bodyB (pubPkh0, rho1)).runRandom []).map Prod.fst) ≤ _
  rw [← hcomp0, ← hcompB]
  have hpair :
      (((pref >>= body0).runRandom []).toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
       ((pref >>= bodyB).runRandom []).toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} +
       ((pref >>= bodyB).runRandom []).toOuterMeasure {y | BadCross inst0.1 y.2}) ∧
      (((pref >>= bodyB).runRandom []).toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
       ((pref >>= body0).runRandom []).toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} +
       ((pref >>= bodyB).runRandom []).toOuterMeasure {y | BadCross inst0.1 y.2}) := by
    rw [runRandom_bind pref body0 [], runRandom_bind pref bodyB []]
    simp_rw [PMF.toOuterMeasure_bind_apply]
    have lift (f g b : ((Fin M → T.PkHash) × (Fin M → T.Seed)) × (xiphosOracleSpec T).Log → ℝ≥0∞)
        (h : ∀ y ∈ (pref.runRandom []).support, f y ≤ g y + b y) :
        ∑' y, (pref.runRandom []) y * f y ≤
          ∑' y, (pref.runRandom []) y * g y + ∑' y, (pref.runRandom []) y * b y := by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun y => by
        by_cases hy : y ∈ (pref.runRandom []).support
        · exact (mul_le_mul_right (h y hy) _).trans_eq (mul_add _ _ _)
        · simp [show (pref.runRandom []) y = 0 by simpa [PMF.mem_support_iff] using hy]
    have hstep (y : ((Fin M → T.PkHash) × (Fin M → T.Seed)) × (xiphosOracleSpec T).Log)
        (hy : y ∈ (pref.runRandom []).support) :
        ((body0 y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ ({true} : Set Bool)} ≤
          ((bodyB y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ ({true} : Set Bool)} +
            ((bodyB y.1).runRandom y.2).toOuterMeasure {z | BadCross inst0.1 z.2} ∧
        ((bodyB y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ ({true} : Set Bool)} ≤
          ((body0 y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ ({true} : Set Bool)} +
            ((bodyB y.1).runRandom y.2).toOuterMeasure {z | BadCross inst0.1 z.2} := by
      by_cases hb : BadCross inst0.1 y.2
      · have hone : ((bodyB y.1).runRandom y.2).toOuterMeasure {z | BadCross inst0.1 z.2} = 1 :=
          (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun z hz => by
            have hs := runRandom_log_subset hz
            exact hb.elim (fun hc => Or.inl (hasCollision_mono' hs hc))
              (fun ⟨ms, d, r', hm, hr⟩ => Or.inr ⟨ms, d, r', hs hm, hr⟩)
        rw [hone]
        exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
               (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
      · dsimp only [BadCross] at hb; push Not at hb
        dsimp only [pref] at hy
        rw [runRandom_bind (queryPubPkhFin M pk0s) _ []] at hy
        obtain ⟨⟨pubPkh0, l1⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
        rw [runRandom_bind (queryDivSeedsFin w1.2.1 M cfg.diversifiers1) _ l1] at h2
        obtain ⟨⟨rho1, l2⟩, h2', h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
        obtain ⟨heq, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hnd1, hp1⟩ := pkh_of_queryPubPkhFin_support' pk0s [] l1 y.1.1
          List.nodupKeys_nil h1
        have hnd2 := runRandom_preserves_nodup h2' hnd1
        have hp2 := fun j => dlookup_of_runRandom_support' h2' (hp1 j)
        exact compileCcaGame2_wrap_w1_to_clean_le cfg inst0 y.1.1 w1 chal _ [] [] y.2
          hp2 rfl ⟨hnd2, hb.1, hb.2⟩ {true}
    exact ⟨lift _ _ _ fun y hy => (hstep y hy).1, lift _ _ _ fun y hy => (hstep y hy).2⟩
  refine (pmfDist_le_of_outerMeasure' _ _ hpair.1 hpair.2).trans ?_
  have hqb : (pref >>= bodyB).QueryBound (anonCleanBudget M B.qRO B.qD0 B.qD1) := by
    rw [hcompB]
    exact ((queryPubPkhFin_queryBound M pk0s).bind fun pubPkh0 =>
      (queryDivSeedsFin_queryBound w1.2.1 M cfg.diversifiers1).bind fun rho1 =>
        compileDualSimW0Game0W1_queryBound cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1 chal
          (B.queryBound _) []).mono fun j => by
      cases j <;> simp [anonCleanBudget, Nat.add_assoc]
  have hunion : ((pref >>= bodyB).runRandom []).toOuterMeasure {y | BadCross inst0.1 y.2} ≤
      ((pref >>= bodyB).runRandom []).toOuterMeasure {y | y.2.HasCollision .H_pk} +
      ((pref >>= bodyB).runRandom []).toOuterMeasure
        {y | ∃ ms d r, ⟨⟨.H_div, (ms, d)⟩, r⟩ ∈ y.2 ∧ r ∈ Set.range inst0.1} :=
    (((pref >>= bodyB).runRandom []).toOuterMeasure.mono fun _ hy => hy).trans
      (pmf_toOuterMeasure_union_le ..)
  refine hunion.trans (add_le_add ?_ ?_)
  · refine (runRandom_collision_prob_le_of_init hqb .H_pk (log := []) List.nodupKeys_nil
      (by rintro ⟨_, _, _, _, hx, _⟩; cases hx)).trans_eq ?_
    simp [anonCleanBudget, OracleSpec.Log.count]
  · have hdiv := runRandom_hits_oracle_in_set_le hqb .H_div (Set.range inst0.1)
      (log := []) (fun _ _ hm => by cases hm)
    have hcard : (Set.range inst0.1).ncard ≤ M := by
      classical
      rw [show Set.range inst0.1 = (Finset.univ.image inst0.1 : Set T.Seed) by ext; simp,
          Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    refine (((pref >>= bodyB).runRandom []).toOuterMeasure.mono
      fun y hy => by
        obtain ⟨ms, d, r, hm, hr⟩ := hy; exact ⟨(ms, d), r, hm, hr⟩).trans (hdiv.trans ?_)
    simp only [anonCleanBudget, xiphosOracleSpec]
    rw [Nat.cast_mul]
    exact ENNReal.div_le_div_right (mul_le_mul_right (Nat.cast_le.mpr hcard) _) _

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Identical-until-`K` coupling between `compileDualSimW0Game0W1Guard` and
`compileDualSimW0Game0W1` when `dummyChal.ctX` is queried only inside `K`. -/
private theorem compileDualSimW0_guard_diff_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash)
    (w1 : WalletSecrets T) (challenge0 dummyChal : DecapQuery T)
    (A : TwoRecipientCcaAdversary T Bool) (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (K : Set (xiphosOracleSpec T).Query) (hct : (⟨.H_ct, dummyChal.ctX⟩ :
      (xiphosOracleSpec T).Query) ∈ K)
    {log0 log1 : (xiphosOracleSpec T).Log}
    (hagree : ∀ x, x ∉ K → log0.dlookup x = log1.dlookup x) (E : Set Bool) :
    let cG := compileDualSimW0Game0W1Guard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1
      challenge0 dummyChal A advFoLog
    let cU := compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1
      challenge0 A advFoLog
    (cG.runRandom log0).toOuterMeasure {y | y.1 ∈ E} ≤
      (cU.runRandom log1).toOuterMeasure {y | y.1 ∈ E} +
        (cU.runRandom log1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
    (cU.runRandom log1).toOuterMeasure {y | y.1 ∈ E} ≤
      (cG.runRandom log0).toOuterMeasure {y | y.1 ∈ E} +
        (cU.runRandom log1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction A generalizing advFoLog log0 log1 with
  | pure a =>
    simp only [compileDualSimW0Game0W1Guard, compileDualSimW0Game0W1,
      MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right le_rfl, le_add_right le_rfl⟩
  | roQuery i t k ih =>
    intro cG cU
    by_cases hK : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∈ K
    · cases i with
      | H_FO =>
        obtain ⟨m, pkh⟩ := t
        have hone := runRandom_query_hit_key_one (k := fun r =>
          compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1
            challenge0 (k r) ((m, pkh, r) :: advFoLog)) hK log1
        dsimp only [cG, cU, compileDualSimW0Game0W1Guard, compileDualSimW0Game0W1]
        rw [hone]
        exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
               (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
      | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
        have hone := runRandom_query_hit_key_one (k := fun r =>
          compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1
            challenge0 (k r) advFoLog) hK log1
        dsimp only [cG, cU, compileDualSimW0Game0W1Guard, compileDualSimW0Game0W1]
        rw [hone]
        exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
               (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
    · have hstep {i' : XiphosOracleId} (t' : (xiphosOracleSpec T).domain i')
          (hK' : (⟨i', t'⟩ : (xiphosOracleSpec T).Query) ∉ K)
          (k0 k1 : (xiphosOracleSpec T).range i' → MultiOracleComp (xiphosOracleSpec T) Bool)
          (hsub : ∀ r l0 l1, (∀ x, x ∉ K → l0.dlookup x = l1.dlookup x) →
            ((k0 r).runRandom l0).toOuterMeasure {y | y.1 ∈ E} ≤
              ((k1 r).runRandom l1).toOuterMeasure {y | y.1 ∈ E} +
                ((k1 r).runRandom l1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
            ((k1 r).runRandom l1).toOuterMeasure {y | y.1 ∈ E} ≤
              ((k0 r).runRandom l0).toOuterMeasure {y | y.1 ∈ E} +
                ((k1 r).runRandom l1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys}) :
          ((MultiOracleComp.query i' t' k0).runRandom log0).toOuterMeasure {y | y.1 ∈ E} ≤
            ((MultiOracleComp.query i' t' k1).runRandom log1).toOuterMeasure {y | y.1 ∈ E} +
              ((MultiOracleComp.query i' t' k1).runRandom log1).toOuterMeasure
                {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
          ((MultiOracleComp.query i' t' k1).runRandom log1).toOuterMeasure {y | y.1 ∈ E} ≤
            ((MultiOracleComp.query i' t' k0).runRandom log0).toOuterMeasure {y | y.1 ∈ E} +
              ((MultiOracleComp.query i' t' k1).runRandom log1).toOuterMeasure
                {y | ∃ x ∈ K, x ∈ y.2.keys} := by
        cases hlk : log1.dlookup ⟨i', t'⟩ with
        | some r =>
          rw [runRandom_query_some ((hagree ⟨i', t'⟩ hK').trans hlk), runRandom_query_some hlk]
          exact hsub r log0 log1 hagree
        | none =>
          rw [runRandom_query_none ((hagree ⟨i', t'⟩ hK').trans hlk), runRandom_query_none hlk]
          simp_rw [PMF.toOuterMeasure_bind_apply]
          have lift (f g b : (xiphosOracleSpec T).range i' → ℝ≥0∞) (h : ∀ r, f r ≤ g r + b r) :
              ∑' r, uniform _ r * f r ≤ ∑' r, uniform _ r * g r + ∑' r, uniform _ r * b r := by
            rw [← ENNReal.tsum_add]
            exact ENNReal.tsum_le_tsum fun r => (mul_le_mul_right (h r) _).trans_eq (mul_add _ _ _)
          have hs r := hsub r (⟨⟨i', t'⟩, r⟩ :: log0) (⟨⟨i', t'⟩, r⟩ :: log1) fun x hx => by
            by_cases hxt : x = ⟨i', t'⟩
            · subst hxt; simp
            · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, hagree x hx]
          exact ⟨lift _ _ _ fun r => (hs r).1, lift _ _ _ fun r => (hs r).2⟩
      cases i with
      | H_FO =>
        obtain ⟨m, pkh⟩ := t
        exact hstep (m, pkh) hK _ _ fun r _ _ ha => ih r _ ha
      | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
        exact hstep t hK _ _ fun r _ _ ha => ih r _ ha
  | decQuery r dq k ih =>
    intro cG cU
    cases r
    · dsimp only [cG, cU, compileDualSimW0Game0W1Guard, compileDualSimW0Game0W1]
      split_ifs
      · exact ih .botStage1 advFoLog hagree
      · exact runRandom_bind_bad_ind
          (simDecapU12Comp cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 advFoLog dq) _ _ K hagree E
          fun out _ _ ha => ih out advFoLog ha
    · dsimp only [cG, cU, compileDualSimW0Game0W1Guard, compileDualSimW0Game0W1]
      by_cases h0 : dq = challenge0
      · simp only [h0, ↓reduceIte]; exact ih .botStage1 advFoLog hagree
      · simp only [h0, ↓reduceIte]
        by_cases hd : dq = dummyChal
        · simp only [hd, ↓reduceIte]
          have hone : ((decapU12Game0Comp cfg.alg w1.1 w1.2.1 w1.2.2 cfg.ivkC1 dummyChal >>=
              fun out => compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 w1 cfg.ivkC1
                challenge0 (k out) advFoLog).runRandom log1).toOuterMeasure
              {y | ∃ x ∈ K, x ∈ y.2.keys} = 1 :=
            runRandom_query_hit_key_one hct log1
          rw [hone]
          exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
                 (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
        · simp only [hd, ↓reduceIte]
          exact runRandom_bind_bad_ind
            (decapU12Game0Comp cfg.alg w1.1 w1.2.1 w1.2.2 cfg.ivkC1 dq) _ _ K hagree E
            fun out _ _ ha => ih out advFoLog ha
  where
    runRandom_bind_bad_ind {β : Type} :=
      @runRandom_bind_until_bad_le T Bool β

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Identical-until-`K` coupling between `compileDualSimGuard` and `compileDualSim` when
`dummyChal.ctX` is queried only inside `K`. -/
private theorem compileDualSim_guard_diff_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (pubKeys0 : Fin M → T.Div × T.Pk) (pubPkh0 : Fin M → T.PkHash)
    (pubKeys1 : Fin M → T.Div × T.Pk) (pubPkh1 : Fin M → T.PkHash)
    (challenge0 dummyChal : DecapQuery T)
    (A : TwoRecipientCcaAdversary T Bool) (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (K : Set (xiphosOracleSpec T).Query) (hct : (⟨.H_ct, dummyChal.ctX⟩ :
      (xiphosOracleSpec T).Query) ∈ K)
    {log0 log1 : (xiphosOracleSpec T).Log}
    (hagree : ∀ x, x ∉ K → log0.dlookup x = log1.dlookup x) (E : Set Bool) :
    let cG := compileDualSimGuard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
      challenge0 dummyChal A advFoLog
    let cU := compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
      challenge0 A advFoLog
    (cG.runRandom log0).toOuterMeasure {y | y.1 ∈ E} ≤
      (cU.runRandom log1).toOuterMeasure {y | y.1 ∈ E} +
        (cU.runRandom log1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} ∧
    (cU.runRandom log1).toOuterMeasure {y | y.1 ∈ E} ≤
      (cG.runRandom log0).toOuterMeasure {y | y.1 ∈ E} +
        (cU.runRandom log1).toOuterMeasure {y | ∃ x ∈ K, x ∈ y.2.keys} := by
  induction A generalizing advFoLog log0 log1 with
  | pure a =>
    simp only [compileDualSimGuard, compileDualSim,
      MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right le_rfl, le_add_right le_rfl⟩
  | roQuery i t k ih =>
    intro cG cU
    by_cases hK : (⟨i, t⟩ : (xiphosOracleSpec T).Query) ∈ K
    · cases i with
      | H_FO =>
        obtain ⟨m, pkh⟩ := t
        have hone := runRandom_query_hit_key_one (k := fun r =>
          compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
            challenge0 (k r) ((m, pkh, r) :: advFoLog)) hK log1
        dsimp only [cG, cU, compileDualSimGuard, compileDualSim]
        rw [hone]
        exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
               (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
      | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
        have hone := runRandom_query_hit_key_one (k := fun r =>
          compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
            challenge0 (k r) advFoLog) hK log1
        dsimp only [cG, cU, compileDualSimGuard, compileDualSim]
        rw [hone]
        exact ⟨(pmf_toOuterMeasure_le_one _ _).trans le_add_self,
               (pmf_toOuterMeasure_le_one _ _).trans le_add_self⟩
    · cases i with
      | H_FO =>
        obtain ⟨m, pkh⟩ := t
        dsimp only [cG, cU, compileDualSimGuard, compileDualSim]
        cases hlk : log1.dlookup ⟨.H_FO, (m, pkh)⟩ with
        | some r =>
          have hl0 : log0.dlookup ⟨.H_FO, (m, pkh)⟩ = some r :=
            (hagree ⟨.H_FO, (m, pkh)⟩ hK).trans hlk
          rw [show (MultiOracleComp.query .H_FO (m, pkh) _).runRandom log0 = _ from
                runRandom_query_some hl0,
              show (MultiOracleComp.query .H_FO (m, pkh) _).runRandom log1 = _ from
                runRandom_query_some hlk]
          exact ih r _ hagree
        | none =>
          have hl0 : log0.dlookup ⟨.H_FO, (m, pkh)⟩ = none :=
            (hagree ⟨.H_FO, (m, pkh)⟩ hK).trans hlk
          rw [show (MultiOracleComp.query .H_FO (m, pkh) _).runRandom log0 = _ from
                runRandom_query_none hl0,
              show (MultiOracleComp.query .H_FO (m, pkh) _).runRandom log1 = _ from
                runRandom_query_none hlk]
          simp_rw [PMF.toOuterMeasure_bind_apply]
          have lift (f g b : T.FoRand → ℝ≥0∞) (h : ∀ r, f r ≤ g r + b r) :
              ∑' r, uniform _ r * f r ≤ ∑' r, uniform _ r * g r + ∑' r, uniform _ r * b r := by
            rw [← ENNReal.tsum_add]
            exact ENNReal.tsum_le_tsum fun r => (mul_le_mul_right (h r) _).trans_eq (mul_add _ _ _)
          have hs r := ih r ((m, pkh, r) :: advFoLog)
            (log0 := ⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log0) (log1 := ⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log1)
            fun x hx => by
              by_cases hxt : x = ⟨.H_FO, (m, pkh)⟩
              · subst hxt; simp
              · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, hagree x hx]
          exact ⟨lift _ _ _ fun r => (hs r).1, lift _ _ _ fun r => (hs r).2⟩
      | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
        dsimp only [cG, cU, compileDualSimGuard, compileDualSim]
        cases hlk : log1.dlookup ⟨_, t⟩ with
        | some r =>
          rw [runRandom_query_some ((hagree ⟨_, t⟩ hK).trans hlk), runRandom_query_some hlk]
          exact ih r _ hagree
        | none =>
          rw [runRandom_query_none ((hagree ⟨_, t⟩ hK).trans hlk), runRandom_query_none hlk]
          simp_rw [PMF.toOuterMeasure_bind_apply]
          have lift {α : Type} (μ : PMF α) (f g b : α → ℝ≥0∞) (h : ∀ r, f r ≤ g r + b r) :
              ∑' r, μ r * f r ≤ ∑' r, μ r * g r + ∑' r, μ r * b r := by
            rw [← ENNReal.tsum_add]
            exact ENNReal.tsum_le_tsum fun r => (mul_le_mul_right (h r) _).trans_eq (mul_add _ _ _)
          have hs r := ih r advFoLog (log0 := ⟨⟨_, t⟩, r⟩ :: log0) (log1 := ⟨⟨_, t⟩, r⟩ :: log1)
            fun x hx => by
              by_cases hxt : x = ⟨_, t⟩
              · subst hxt; simp
              · rw [dlookup_cons_ne' hxt, dlookup_cons_ne' hxt, hagree x hx]
          exact ⟨lift _ _ _ _ fun r => (hs r).1, lift _ _ _ _ fun r => (hs r).2⟩
  | decQuery r dq k ih =>
    intro cG cU
    cases r
    · dsimp only [cG, cU, compileDualSimGuard, compileDualSim]
      split_ifs
      · exact ih .botStage1 advFoLog hagree
      · exact runRandom_bind_until_bad_le
          (simDecapU12Comp cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 advFoLog dq) _ _ K hagree E
          fun out _ _ ha => ih out advFoLog ha
    · dsimp only [cG, cU, compileDualSimGuard, compileDualSim]
      by_cases h0 : dq = challenge0
      · simp only [h0, ↓reduceIte]; exact ih .botStage1 advFoLog hagree
      · simp only [h0, ↓reduceIte]
        by_cases hd : dq = dummyChal
        · simp only [hd, ↓reduceIte]
          dsimp only [simDecapU12Comp]
          cases hrec : findRecordedFo? cfg.alg pubKeys1 pubPkh1 dummyChal.ctX advFoLog with
          | none => exact ih .botStage1 advFoLog hagree
          | some p =>
            rcases p with ⟨j, m⟩
            dsimp only [Bind.bind, MultiOracleComp.bind]
            exact ⟨(pmf_toOuterMeasure_le_one _ _).trans
                (le_of_eq_of_le (runRandom_query_hit_key_one hct log1).symm le_add_self),
              (pmf_toOuterMeasure_le_one _ _).trans
                (le_of_eq_of_le (runRandom_query_hit_key_one hct log1).symm le_add_self)⟩
        · simp only [hd, ↓reduceIte]
          exact runRandom_bind_until_bad_le
            (simDecapU12Comp cfg.alg pubKeys1 pubPkh1 cfg.ivkC1 advFoLog dq) _ _ K hagree E
            fun out _ _ ha => ih out advFoLog ha

omit [Fintype CtMask] [Nonempty CtMask] in
/-- **Dummy-challenge insertion:** introduce a dummy challenge for `w1` to enter
`unifiedGame0Dist` for `w1`. -/
theorem anon_clean_to_w1Game0_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (B : TwoRecipientAnonAdversary T M) :
    pmfDist (anonCleanDist cfg B)
      ((anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
        unifiedGame0Dist cfg.toUnifiedConfig1 (toW1SimW0Adv cfg inst0 u v kStar B) false) ≤
      ((B.qRO .H_FO + B.qD1 + B.qRO .H_ss + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      ((B.qRO .H_KDF + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
      ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ := by
  unfold anonCleanDist unifiedGame0Dist
  refine (pmfDist_bind_le _ _ _ (fun _ => _) fun ⟨inst0, u, v, kStar⟩ => ?_).trans_eq
    (pmf_tsum_mul_const _ _)
  simp only [walletSecretsDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine (pmfDist_bind_le _ _ _ (fun _ => _) fun s1 =>
    (pmfDist_bind_le _ _ _ (fun _ => _) fun ms1 =>
      (pmfDist_bind_le _ _ _ (fun _ => _) fun z1 => ?_).trans_eq
        (pmf_tsum_mul_const _ _)).trans_eq (pmf_tsum_mul_const _ _)).trans_eq
    (pmf_tsum_mul_const _ _)
  let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
  let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
  let chal0 : DecapQuery T :=
    { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0, ctX := cfg.encodeCt (u, v) }
  have hclean_rw :
      ((queryPubPkhFin M pk0s >>= fun pubPkh0 =>
        queryDivSeedsFin ms1 M cfg.diversifiers1 >>= fun rho1 =>
          let pk1s j := cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
          let view : TwoRecipientAnonView T M :=
            { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
              diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
              challenge := chal0 }
          compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1) cfg.ivkC1 chal0
            (B.run view) []).runRandom []).map Prod.fst =
      (uniform (Fin M → T.Seed)).bind fun rho1 =>
        let pk1s j := cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
        let pkStar1 := cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)
        let view : TwoRecipientAnonView T M :=
          { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
            diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
            challenge := chal0 }
        let comp := queryPubPkhFin M pk0s >>= fun pubPkh0 =>
          compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1) cfg.ivkC1 chal0
            (B.run view) []
        (uniform T.PkHash).bind fun pkhStar1 =>
          (comp.runRandom (⟨⟨.H_pk, pkStar1⟩, pkhStar1⟩ ::
            initLog01 cfg.diversifiers1 rho1 ms1 z1)).map Prod.fst := by
    rw [← runRandom_fst_queryDiv_queryPk_comm]
    rw [queryDivSeedsFin_runRandom_bind_eq' ms1 z1 M cfg.diversifiers1
      cfg.diversifiers1_injective [] (fun _ => rfl)]
    refine congrArg _ (funext fun rho1 => ?_)
    rw [List.append_nil]
    exact (runRandom_fst_bind_fresh_eq _
      (x := (⟨XiphosOracleId.H_pk, cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)⟩ :
        (xiphosOracleSpec T).Query))
      (initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h)).symm
  have hg0_rw :
      ((toGame0Comp cfg.toUnifiedConfig1 s1 ms1 z1 · false
          (toW1SimW0Adv cfg inst0 u v kStar B)) ∘ id) = fun mStar1 =>
        toGame0Comp cfg.toUnifiedConfig1 s1 ms1 z1 mStar1 false
          (toW1SimW0Adv cfg inst0 u v kStar B) := rfl
  have hclean_pad :
      ((queryPubPkhFin M pk0s >>= fun pubPkh0 =>
        queryDivSeedsFin ms1 M cfg.diversifiers1 >>= fun rho1 =>
          let pk1s j := cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
          let view : TwoRecipientAnonView T M :=
            { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
              diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
              challenge := chal0 }
          compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1) cfg.ivkC1 chal0
            (B.run view) []).runRandom []).map Prod.fst =
      (uniform (Fin M → T.Seed)).bind fun rho1 =>
        (uniform T.PkHash).bind fun pkhStar1 =>
          (uniform T.Msg).bind fun mStar1 =>
            (uniform T.FoRand).bind fun rStar1 =>
              (uniform T.CtHash).bind fun cthStar1 =>
                (uniform T.SharedSecret).bind fun ssStar1 =>
                  (uniform T.AeadKey).bind fun _ =>
                    let pk1s j := cfg.encodePk (rho1 j)
                      (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
                    let pkStar1 := cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)
                    let view : TwoRecipientAnonView T M :=
                      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
                        diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
                        challenge := chal0 }
                    let comp := queryPubPkhFin M pk0s >>= fun pubPkh0 =>
                      compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1)
                        cfg.ivkC1 chal0 (B.run view) []
                    (comp.runRandom (⟨⟨.H_pk, pkStar1⟩, pkhStar1⟩ ::
                      initLog01 cfg.diversifiers1 rho1 ms1 z1)).map Prod.fst := by
    rw [hclean_rw]
    dsimp only
    refine congrArg _ (funext fun rho1 => congrArg _ (funext fun pkhStar1 => ?_))
    simp only [PMF.bind_const]
  have hg0_expand :
      ((uniform T.Msg).bind fun mStar1 =>
        ((toGame0Comp cfg.toUnifiedConfig1 s1 ms1 z1 mStar1 false
          (toW1SimW0Adv cfg inst0 u v kStar B)).runRandom []).map Prod.fst) =
      (uniform (Fin M → T.Seed)).bind fun rho1 =>
        (uniform T.PkHash).bind fun pkhStar1 =>
          (uniform T.Msg).bind fun mStar1 =>
            (uniform T.FoRand).bind fun rStar1 =>
              (uniform T.CtHash).bind fun cthStar1 =>
                (uniform T.SharedSecret).bind fun ssStar1 =>
                  (uniform T.AeadKey).bind fun kStar1 =>
                    let pk1s j := cfg.encodePk (rho1 j)
                      (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
                    let pkStar1 := cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)
                    let ctStar1 := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1
                    let ecdhSS1 := cfg.alg.kaAgree cfg.ivkC1 cfg.epkStar
                    let dummyChal : DecapQuery T :=
                      { epk := cfg.epkStar
                        aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1
                        ctX := ctStar1 }
                    let view : TwoRecipientAnonView T M :=
                      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
                        diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
                        challenge := chal0 }
                    let compG := queryPubPkhFin M pk0s >>= fun pubPkh0 =>
                      compileDualSimW0Game0W1Guard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1)
                        cfg.ivkC1 chal0 dummyChal (B.run view) []
                    let lG :=
                      ⟨⟨.H_KDF, (ecdhSS1, cfg.epkStar, ssStar1)⟩, kStar1⟩ ::
                      ⟨⟨.H_ss, (mStar1, cthStar1)⟩, ssStar1⟩ ::
                      ⟨⟨.H_ct, ctStar1⟩, cthStar1⟩ ::
                      ⟨⟨.H_FO, (mStar1, pkhStar1)⟩, rStar1⟩ ::
                      ⟨⟨.H_pk, pkStar1⟩, pkhStar1⟩ ::
                      initLog01 cfg.diversifiers1 rho1 ms1 z1
                    (compG.runRandom lG).map Prod.fst := by
    have hrw (mStar1 : T.Msg) :=
      queryDivSeedsFin_runRandom_bind_eq' ms1 z1 M cfg.diversifiers1 cfg.diversifiers1_injective
        [] (fun _ => rfl) (fun rho1 =>
          let pkStar1 := cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)
          let ecdhSS1 := cfg.alg.kaAgree cfg.ivkC1 cfg.epkStar
          .query .H_pk pkStar1 fun pkhStar1 =>
          .query .H_FO (mStar1, pkhStar1) fun rStar1 =>
          let ctStar1 := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1
          .query .H_ct ctStar1 fun cthStar1 =>
          .query .H_ss (mStar1, cthStar1) fun ssStar1 =>
          .query .H_KDF (ecdhSS1, cfg.epkStar, ssStar1) fun kStar1 =>
          let pk1s j := cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
          let dummyChal : DecapQuery T :=
            { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1, ctX := ctStar1 }
          let view : TwoRecipientAnonView T M :=
            { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
              diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
              challenge := chal0 }
          queryPubPkhFin M pk0s >>= fun pubPkh0 =>
            compileDualSimW0Game0W1Guard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1)
              cfg.ivkC1 chal0 dummyChal (B.run view) [])
    have hto (mStar1 : T.Msg) :
        ((toGame0Comp cfg.toUnifiedConfig1 s1 ms1 z1 mStar1 false
          (toW1SimW0Adv cfg inst0 u v kStar B)).runRandom []).map Prod.fst =
        (uniform (Fin M → T.Seed)).bind fun rho1 =>
          (uniform T.PkHash).bind fun pkhStar1 =>
            (uniform T.FoRand).bind fun rStar1 =>
              (uniform T.CtHash).bind fun cthStar1 =>
                (uniform T.SharedSecret).bind fun ssStar1 =>
                  (uniform T.AeadKey).bind fun kStar1 =>
                    let pk1s j := cfg.encodePk (rho1 j)
                      (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
                    let pkStar1 := cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)
                    let ctStar1 := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1
                    let ecdhSS1 := cfg.alg.kaAgree cfg.ivkC1 cfg.epkStar
                    let dummyChal : DecapQuery T :=
                      { epk := cfg.epkStar
                        aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1
                        ctX := ctStar1 }
                    let view : TwoRecipientAnonView T M :=
                      { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
                        diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
                        challenge := chal0 }
                    let compG := queryPubPkhFin M pk0s >>= fun pubPkh0 =>
                      compileDualSimW0Game0W1Guard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1)
                        cfg.ivkC1 chal0 dummyChal (B.run view) []
                    let lG :=
                      ⟨⟨.H_KDF, (ecdhSS1, cfg.epkStar, ssStar1)⟩, kStar1⟩ ::
                      ⟨⟨.H_ss, (mStar1, cthStar1)⟩, ssStar1⟩ ::
                      ⟨⟨.H_ct, ctStar1⟩, cthStar1⟩ ::
                      ⟨⟨.H_FO, (mStar1, pkhStar1)⟩, rStar1⟩ ::
                      ⟨⟨.H_pk, pkStar1⟩, pkhStar1⟩ ::
                      initLog01 cfg.diversifiers1 rho1 ms1 z1
                    (compG.runRandom lG).map Prod.fst := by
      refine Eq.trans ?_ ((hrw mStar1).trans ?_)
      · dsimp only [toGame0Comp, toW1SimW0Adv, TwoRecipientAnonConfig.toUnifiedConfig1,
          TwoRecipientAnonConfig.swap, TwoRecipientAnonConfig.toUnifiedConfig0,
          Game234Config.toPublicView, Game234Config.challengeEcdhSS, Game234Config.seededPke,
          MKeyPkeScheme.ofSeeded, MLWRConfig.ofSeeded, Game234Config.challengePt]
        simp only [Bool.false_eq_true, ↓reduceIte, compileCcaGame0_liftRoBind]
        refine congrArg (PMF.map Prod.fst)
          (congrArg (fun (c : MultiOracleComp (xiphosOracleSpec T) Bool) => c.runRandom []) ?_)
        congr 1; funext rho1; congr 1; funext pkhStar1; congr 1; funext rStar1
        have hct1 : cfg.encodeCt (cfg.pke.encU (cfg.genMat (rho1 cfg.challengeIdx1))
              (cfg.genSecret rStar1),
            cfg.pke.maskMsg (cfg.pke.encMask
              (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 cfg.challengeIdx1)) s1)
              (cfg.genSecret rStar1)) mStar1) =
            cfg.alg.pkeEncrypt rStar1 (cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)) mStar1 :=
          cfg.encodeCt_encrypt s1 (rho1 cfg.challengeIdx1) rStar1 mStar1
        dsimp only [MKeyPkeScheme.encrypt]
        simp only [hct1]
        congr 1; funext cthStar1; congr 1; funext ssStar1; congr 1; funext kStar1
        exact congrArg (Bind.bind _) (funext fun pubPkh0 =>
          compileCcaGame0_dualToW1SimW0Cca_eq cfg.alg pubKeys0 pubPkh0 cfg.ivkC0
            (s1, ms1, z1) cfg.ivkC1 chal0 _ (B.run _) [])
      · refine congrArg _ (funext fun rho1 => ?_)
        rw [List.append_nil]; dsimp only
        have hnPk : (initLog01 cfg.diversifiers1 rho1 ms1 z1).dlookup
            (⟨XiphosOracleId.H_pk, cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)⟩ :
              (xiphosOracleSpec T).Query) = none :=
          initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none (spec := xiphosOracleSpec T) hnPk, PMF.map_bind]
        refine congrArg _ (funext fun pkhStar1 => ?_)
        have hnFo : (⟨⟨.H_pk, cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)⟩, pkhStar1⟩ ::
            initLog01 cfg.diversifiers1 rho1 ms1 z1).dlookup
            ⟨.H_FO, (mStar1, pkhStar1)⟩ = none := by
          rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none (spec := xiphosOracleSpec T) hnFo, PMF.map_bind]
        refine congrArg _ (funext fun rStar1 => ?_)
        have hnCt : (⟨⟨.H_FO, (mStar1, pkhStar1)⟩, rStar1⟩ ::
            ⟨⟨.H_pk, cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)⟩, pkhStar1⟩ ::
            initLog01 cfg.diversifiers1 rho1 ms1 z1).dlookup
            ⟨.H_ct, cfg.alg.pkeEncrypt rStar1 (cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1))
              mStar1⟩ = none := by
          rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h),
              dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none (spec := xiphosOracleSpec T) hnCt, PMF.map_bind]
        refine congrArg _ (funext fun cthStar1 => ?_)
        have hnSs : (⟨⟨.H_ct, cfg.alg.pkeEncrypt rStar1
              (cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)) mStar1⟩, cthStar1⟩ ::
            ⟨⟨.H_FO, (mStar1, pkhStar1)⟩, rStar1⟩ ::
            ⟨⟨.H_pk, cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)⟩, pkhStar1⟩ ::
            initLog01 cfg.diversifiers1 rho1 ms1 z1).dlookup
            ⟨.H_ss, (mStar1, cthStar1)⟩ = none := by
          rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h),
              dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h),
              dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none (spec := xiphosOracleSpec T) hnSs, PMF.map_bind]
        refine congrArg _ (funext fun ssStar1 => ?_)
        have hnKdf : (⟨⟨.H_ss, (mStar1, cthStar1)⟩, ssStar1⟩ ::
            ⟨⟨.H_ct, cfg.alg.pkeEncrypt rStar1
              (cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)) mStar1⟩, cthStar1⟩ ::
            ⟨⟨.H_FO, (mStar1, pkhStar1)⟩, rStar1⟩ ::
            ⟨⟨.H_pk, cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)⟩, pkhStar1⟩ ::
            initLog01 cfg.diversifiers1 rho1 ms1 z1).dlookup
            ⟨.H_KDF, (cfg.alg.kaAgree cfg.ivkC1 cfg.epkStar, cfg.epkStar, ssStar1)⟩ = none := by
          rw [dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h),
              dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h),
              dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h),
              dlookup_cons_ne' (spec := xiphosOracleSpec T) (by intro h; cases h)]
          exact initLog01_dlookup_none _ _ _ _ _ fun _ h => by cases h
        rw [runRandom_query_none (spec := xiphosOracleSpec T) hnKdf, PMF.map_bind]
    simp_rw [hto]
    rw [PMF.bind_comm]; congr 1; funext rho1
    rw [PMF.bind_comm]
  rw [hclean_pad, hg0_expand]
  refine (pmfDist_bind_le _ _ _ (fun _ => _) fun rho1 =>
    (pmfDist_bind_le _ _ _ (fun _ => _) fun pkhStar1 => ?_).trans_eq
      (pmf_tsum_mul_const _ _)).trans_eq (pmf_tsum_mul_const _ _)
  let pk1s j := cfg.encodePk (rho1 j) (cfg.pke.keyCfg.roundProd (cfg.genMat (rho1 j)) s1)
  let pkStar1 := cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)
  let ecdhSS1 := cfg.alg.kaAgree cfg.ivkC1 cfg.epkStar
  let view : TwoRecipientAnonView T M :=
    { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
      diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
      challenge := chal0 }
  let compU := queryPubPkhFin M pk0s >>= fun pubPkh0 =>
    compileDualSimW0Game0W1 cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1)
      cfg.ivkC1 chal0 (B.run view) []
  let lU := ⟨⟨.H_pk, pkStar1⟩, pkhStar1⟩ :: initLog01 cfg.diversifiers1 rho1 ms1 z1
  let μ := compU.runRandom lU
  let Kof (mStar1 : T.Msg) (rStar1 : T.FoRand) (cthStar1 : T.CtHash)
      (ssStar1 : T.SharedSecret) : Set (xiphosOracleSpec T).Query :=
    {⟨.H_FO, (mStar1, pkhStar1)⟩, ⟨.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩,
     ⟨.H_ss, (mStar1, cthStar1)⟩, ⟨.H_KDF, (ecdhSS1, cfg.epkStar, ssStar1)⟩}
  have hpoint (mStar1 : T.Msg) (rStar1 : T.FoRand) (cthStar1 : T.CtHash)
      (ssStar1 : T.SharedSecret) (kStar1 : T.AeadKey) :
      pmfDist (μ.map Prod.fst)
        (((queryPubPkhFin M pk0s >>= fun pubPkh0 =>
          compileDualSimW0Game0W1Guard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1) cfg.ivkC1
            chal0 { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1,
                    ctX := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1 } (B.run view) []).runRandom
          (⟨⟨.H_KDF, (ecdhSS1, cfg.epkStar, ssStar1)⟩, kStar1⟩ ::
           ⟨⟨.H_ss, (mStar1, cthStar1)⟩, ssStar1⟩ ::
           ⟨⟨.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩, cthStar1⟩ ::
           ⟨⟨.H_FO, (mStar1, pkhStar1)⟩, rStar1⟩ :: lU)).map Prod.fst) ≤
        μ.toOuterMeasure {y | ∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys} := by
    have hagree : ∀ x, x ∉ Kof mStar1 rStar1 cthStar1 ssStar1 →
        (⟨⟨.H_KDF, (ecdhSS1, cfg.epkStar, ssStar1)⟩, kStar1⟩ ::
         ⟨⟨.H_ss, (mStar1, cthStar1)⟩, ssStar1⟩ ::
         ⟨⟨.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩, cthStar1⟩ ::
         ⟨⟨.H_FO, (mStar1, pkhStar1)⟩, rStar1⟩ :: lU).dlookup x = lU.dlookup x := by
      intro x hx
      have h1 : x ≠ ⟨.H_KDF, (ecdhSS1, cfg.epkStar, ssStar1)⟩ := fun h => hx (by simp [Kof, h])
      have h2 : x ≠ ⟨.H_ss, (mStar1, cthStar1)⟩ := fun h => hx (by simp [Kof, h])
      have h3 : x ≠ ⟨.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩ :=
        fun h => hx (by simp [Kof, h])
      have h4 : x ≠ ⟨.H_FO, (mStar1, pkhStar1)⟩ := fun h => hx (by simp [Kof, h])
      rw [dlookup_cons_ne' h1, dlookup_cons_ne' h2, dlookup_cons_ne' h3, dlookup_cons_ne' h4]
    have hpair := runRandom_bind_until_bad_le (queryPubPkhFin M pk0s) _ _
      (Kof mStar1 rStar1 cthStar1 ssStar1) hagree {true}
      (fun pubPkh0 _ _ ha => compileDualSimW0_guard_diff_le cfg pubKeys0 pubPkh0 (s1, ms1, z1)
        chal0 { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1,
                ctX := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1 }
        (B.run view) [] _ (by simp [Kof]) ha {true})
    rw [pmfDist_symm]
    exact pmfDist_le_of_outerMeasure' _ _ hpair.1 hpair.2
  refine (pmfDist_bind_le _ _ _ (fun mStar1 =>
    ∑' rStar1, uniform T.FoRand rStar1 *
      ∑' cthStar1, uniform T.CtHash cthStar1 *
        ∑' ssStar1, uniform T.SharedSecret ssStar1 *
          μ.toOuterMeasure {y | ∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys})
    fun mStar1 =>
      pmfDist_bind_le _ _ _ (fun rStar1 =>
        ∑' cthStar1, uniform T.CtHash cthStar1 *
          ∑' ssStar1, uniform T.SharedSecret ssStar1 *
            μ.toOuterMeasure {y | ∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys})
        fun rStar1 =>
          pmfDist_bind_le _ _ _ (fun cthStar1 =>
            ∑' ssStar1, uniform T.SharedSecret ssStar1 *
              μ.toOuterMeasure {y | ∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys})
            fun cthStar1 =>
              pmfDist_bind_le _ _ _ (fun ssStar1 =>
                μ.toOuterMeasure {y | ∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys})
                fun ssStar1 =>
                  (pmfDist_bind_le _ _ _ (fun _ => _) fun kStar1 =>
                    hpoint mStar1 rStar1 cthStar1 ssStar1 kStar1).trans_eq
                    (pmf_tsum_mul_const _ _)).trans ?_
  have hqbU : compU.QueryBound (anonCleanBudget M B.qRO B.qD0 B.qD1) :=
    ((queryPubPkhFin_queryBound M pk0s).bind fun pubPkh0 =>
      compileDualSimW0Game0W1_queryBound cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 (s1, ms1, z1)
        cfg.ivkC1 chal0 (B.queryBound view) []).mono fun j => by
      cases j <;> simp [anonCleanBudget, Nat.add_assoc]
  have hlU_cnt (i : XiphosOracleId) (hi : i = .H_FO ∨ i = .H_ss ∨ i = .H_KDF ∨ i = .H_ct) :
      OracleSpec.Log.count lU i = 0 := by
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp [lU, initLog01, OracleSpec.Log.count, List.countP_map, Function.comp_def]
  -- Swap sums over `(mStar1, rStar1, cthStar1, ssStar1)` inside `μ`.
  have hbound_log (y : Bool × (xiphosOracleSpec T).Log) (hy : y ∈ μ.support) :
      ∑' mStar1, uniform T.Msg mStar1 *
        ∑' rStar1, uniform T.FoRand rStar1 *
          ∑' cthStar1, uniform T.CtHash cthStar1 *
            ∑' ssStar1, uniform T.SharedSecret ssStar1 *
              (@ite ℝ≥0∞ (∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys)
                (Classical.propDecidable _) 1 0) ≤
      ((B.qRO .H_FO + B.qD1 + B.qRO .H_ss + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      ((B.qRO .H_KDF + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
      ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ := by
    have hcnt (i : XiphosOracleId) := runRandom_log_count_le hqbU hy i
    have hFO : y.2.count .H_FO ≤ B.qRO .H_FO + B.qD1 := by
      have := hcnt .H_FO; rw [hlU_cnt .H_FO (Or.inl rfl), zero_add] at this
      simpa [anonCleanBudget] using this
    have hSS : y.2.count .H_ss ≤ B.qRO .H_ss + B.qD0 + B.qD1 := by
      have := hcnt .H_ss; rw [hlU_cnt .H_ss (Or.inr (Or.inl rfl)), zero_add] at this
      simpa [anonCleanBudget] using this
    have hKDF : y.2.count .H_KDF ≤ B.qRO .H_KDF + B.qD0 + B.qD1 := by
      have := hcnt .H_KDF; rw [hlU_cnt .H_KDF (Or.inr (Or.inr (Or.inl rfl))), zero_add] at this
      simpa [anonCleanBudget] using this
    have hCT : y.2.count .H_ct ≤ B.qRO .H_ct + B.qD0 + B.qD1 := by
      have := hcnt .H_ct; rw [hlU_cnt .H_ct (Or.inr (Or.inr (Or.inr rfl))), zero_add] at this
      simpa [anonCleanBudget] using this
    let SFo : Set T.Msg := {m | ⟨.H_FO, (m, pkhStar1)⟩ ∈ y.2.keys}
    let SSs : Set T.Msg := {m | ∃ cth, ⟨.H_ss, (m, cth)⟩ ∈ y.2.keys}
    let SKdf : Set T.SharedSecret := {ss | ⟨.H_KDF, (ecdhSS1, cfg.epkStar, ss)⟩ ∈ y.2.keys}
    have hsplit (mStar1 : T.Msg) (rStar1 : T.FoRand) (cthStar1 : T.CtHash)
        (ssStar1 : T.SharedSecret) :
        (@ite ℝ≥0∞ (∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys)
          (Classical.propDecidable _) 1 0) ≤
        SFo.indicator (fun _ => 1) mStar1 + SSs.indicator (fun _ => 1) mStar1 +
        SKdf.indicator (fun _ => 1) ssStar1 +
        {r | (⟨.H_ct, cfg.alg.pkeEncrypt r pkStar1 mStar1⟩ : (xiphosOracleSpec T).Query) ∈
          y.2.keys}.indicator (fun _ => 1) rStar1 := by
      by_cases h : ∃ x ∈ Kof mStar1 rStar1 cthStar1 ssStar1, x ∈ y.2.keys
      · simp only [h, ↓reduceIte]
        obtain ⟨x, hx, hm⟩ := h
        simp only [Kof, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [Set.indicator_of_mem (show mStar1 ∈ SFo from hm)]
          exact ((le_add_right le_rfl).trans (le_add_right le_rfl)).trans (le_add_right le_rfl)
        · rw [Set.indicator_of_mem (show rStar1 ∈ _ from hm)]; exact le_add_self
        · rw [Set.indicator_of_mem (show mStar1 ∈ SSs from ⟨cthStar1, hm⟩)]
          exact (le_add_self.trans (le_add_right le_rfl)).trans (le_add_right le_rfl)
        · rw [Set.indicator_of_mem (show ssStar1 ∈ SKdf from hm)]
          exact le_add_self.trans (le_add_right le_rfl)
      · simp only [h, ↓reduceIte]; exact zero_le
    refine (ENNReal.tsum_le_tsum fun m => mul_le_mul_right (ENNReal.tsum_le_tsum fun r =>
      mul_le_mul_right (ENNReal.tsum_le_tsum fun c => mul_le_mul_right
        (ENNReal.tsum_le_tsum fun ss => mul_le_mul_right (hsplit m r c ss) _) _) _) _).trans ?_
    simp_rw [mul_add, ENNReal.tsum_add]
    simp_rw [pmf_tsum_mul_const]
    have htoOuter {α : Type} (μ0 : PMF α) (S : Set α) :
        ∑' a, μ0 a * S.indicator (fun _ => (1 : ℝ≥0∞)) a = μ0.toOuterMeasure S := by
      simp only [PMF.toOuterMeasure_apply]
      refine tsum_congr fun a => ?_
      by_cases ha : a ∈ S <;> simp [Set.indicator, ha]
    simp_rw [htoOuter]
    have hcardFo : SFo.ncard ≤ y.2.count .H_FO :=
      (Set.ncard_le_ncard (t := Prod.fst '' {x : T.Msg × T.PkHash |
          (⟨XiphosOracleId.H_FO, x⟩ : (xiphosOracleSpec T).Query) ∈ y.2.keys})
        fun m hm => ⟨(m, pkhStar1), hm, rfl⟩).trans
        (ncard_log_proj_le y.2 .H_FO Prod.fst)
    have hcardSs : SSs.ncard ≤ y.2.count .H_ss :=
      (Set.ncard_le_ncard (t := Prod.fst '' {x : T.Msg × T.CtHash |
          (⟨XiphosOracleId.H_ss, x⟩ : (xiphosOracleSpec T).Query) ∈ y.2.keys})
        fun m (hm : m ∈ SSs) => let ⟨c, hc⟩ := hm; ⟨(m, c), hc, rfl⟩).trans
        (ncard_log_proj_le y.2 .H_ss Prod.fst)
    have hcardKdf : SKdf.ncard ≤ y.2.count .H_KDF :=
      (Set.ncard_le_ncard (t := (fun x : T.ClassicalSS × T.Epk × T.SharedSecret => x.2.2) ''
          {x : T.ClassicalSS × T.Epk × T.SharedSecret |
            (⟨XiphosOracleId.H_KDF, x⟩ : (xiphosOracleSpec T).Query) ∈ y.2.keys})
        fun ss (hm : ss ∈ SKdf) => ⟨(ecdhSS1, cfg.epkStar, ss), hm, rfl⟩).trans
        (ncard_log_proj_le y.2 .H_KDF fun x => x.2.2)
    have h1 : (uniform T.Msg).toOuterMeasure SFo ≤
        ((B.qRO .H_FO + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
      rw [uniform_apply_set]; gcongr; exact_mod_cast hcardFo.trans hFO
    have h2 : (uniform T.Msg).toOuterMeasure SSs ≤
        ((B.qRO .H_ss + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.Msg := by
      rw [uniform_apply_set]; gcongr; exact_mod_cast hcardSs.trans hSS
    have h3 : (uniform T.SharedSecret).toOuterMeasure SKdf ≤
        ((B.qRO .H_KDF + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret := by
      rw [uniform_apply_set]; gcongr; exact_mod_cast hcardKdf.trans hKDF
    have h4 (m : T.Msg) : (uniform T.FoRand).toOuterMeasure
        {r | (⟨.H_ct, cfg.alg.pkeEncrypt r pkStar1 m⟩ : (xiphosOracleSpec T).Query) ∈
          y.2.keys} ≤ ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ :=
      (runRandom_ct_hits_spread_le cfg.alg pkStar1 hSpread y.2 m).trans
        (mul_le_mul_left (by exact_mod_cast hCT) γ)
    have hsumCt : ∑' m, uniform T.Msg m * (uniform T.FoRand).toOuterMeasure
        {r | (⟨.H_ct, cfg.alg.pkeEncrypt r pkStar1 m⟩ : (xiphosOracleSpec T).Query) ∈
          y.2.keys} ≤ ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ :=
      (ENNReal.tsum_le_tsum fun m => mul_le_mul_right (h4 m) (uniform T.Msg m)).trans_eq
        (pmf_tsum_mul_const (uniform T.Msg) (((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ))
    simp only [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, htoOuter]
    refine (add_le_add (add_le_add (add_le_add h1 h2) h3) hsumCt).trans_eq ?_
    rw [← ENNReal.add_div, ← Nat.cast_add]
    have hnat : B.qRO .H_FO + B.qD1 + (B.qRO .H_ss + B.qD0 + B.qD1) =
        B.qRO .H_FO + B.qD1 + B.qRO .H_ss + B.qD0 + B.qD1 := by omega
    rw [hnat]
  calc ∑' m, uniform T.Msg m * ∑' r, uniform T.FoRand r *
        ∑' c, uniform T.CtHash c * ∑' ss, uniform T.SharedSecret ss *
          μ.toOuterMeasure {y | ∃ x ∈ Kof m r c ss, x ∈ y.2.keys}
      = ∑' y, μ y * ∑' m, uniform T.Msg m * ∑' r, uniform T.FoRand r *
          ∑' c, uniform T.CtHash c * ∑' ss, uniform T.SharedSecret ss *
            (@ite ℝ≥0∞ (∃ x ∈ Kof m r c ss, x ∈ y.2.keys) (Classical.propDecidable _) 1 0) := by
        simp_rw [PMF.toOuterMeasure_apply]
        have swap1 (m : T.Msg) (r : T.FoRand) (c : T.CtHash) :
            ∑' ss, uniform T.SharedSecret ss *
              ∑' y, {y | ∃ x ∈ Kof m r c ss, x ∈ y.2.keys}.indicator (⇑μ) y =
            ∑' y, μ y * ∑' ss, uniform T.SharedSecret ss *
              (@ite ℝ≥0∞ (∃ x ∈ Kof m r c ss, x ∈ y.2.keys) (Classical.propDecidable _) 1 0) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun y => tsum_congr fun ss => ?_
          by_cases h : ∃ x ∈ Kof m r c ss, x ∈ y.2.keys <;>
            simp [Set.indicator, h, mul_comm]
        simp_rw [swap1]
        have swap2 (m : T.Msg) (r : T.FoRand) :
            ∑' c, uniform T.CtHash c * ∑' y, μ y *
              ∑' ss, uniform T.SharedSecret ss *
                (@ite ℝ≥0∞ (∃ x ∈ Kof m r c ss, x ∈ y.2.keys) (Classical.propDecidable _) 1 0) =
            ∑' y, μ y * ∑' c, uniform T.CtHash c *
              ∑' ss, uniform T.SharedSecret ss *
                (@ite ℝ≥0∞ (∃ x ∈ Kof m r c ss, x ∈ y.2.keys)
                  (Classical.propDecidable _) 1 0) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun y => tsum_congr fun c => tsum_congr fun _ =>
            mul_left_comm _ _ _
        simp_rw [swap2]
        have swap3 (m : T.Msg) :
            ∑' r, uniform T.FoRand r * ∑' y, μ y *
              ∑' c, uniform T.CtHash c * ∑' ss, uniform T.SharedSecret ss *
                (@ite ℝ≥0∞ (∃ x ∈ Kof m r c ss, x ∈ y.2.keys) (Classical.propDecidable _) 1 0) =
            ∑' y, μ y * ∑' r, uniform T.FoRand r *
              ∑' c, uniform T.CtHash c * ∑' ss, uniform T.SharedSecret ss *
                (@ite ℝ≥0∞ (∃ x ∈ Kof m r c ss, x ∈ y.2.keys)
                  (Classical.propDecidable _) 1 0) := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun y => tsum_congr fun r => tsum_congr fun _ =>
            tsum_congr fun _ => mul_left_comm _ _ _
        simp_rw [swap3, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun y => tsum_congr fun m => tsum_congr fun _ =>
          tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _
    _ ≤ ∑' y, μ y *
          (((B.qRO .H_FO + B.qD1 + B.qRO .H_ss + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
           ((B.qRO .H_KDF + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
           ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ) :=
        ENNReal.tsum_le_tsum fun y => by
          by_cases hy : y ∈ μ.support
          · exact mul_le_mul_right (hbound_log y hy) _
          · simp [show μ y = 0 by simpa [PMF.mem_support_iff] using hy]
    _ = _ := pmf_tsum_mul_const _ _

omit [Fintype CtMask] [Nonempty CtMask] in
/-- Dummy-challenge removal: drop the dummy challenge `ctStar1` from `unifiedGame3Dist` for `w1`
and commute `queryPubPkhFin` calls to reach `anonDualSimDist`. -/
theorem anon_w1Game3_to_dualSim_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (B : TwoRecipientAnonAdversary T M) :
    pmfDist
      ((anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
        unifiedGame3Dist cfg.toUnifiedConfig1 (toW1SimW0Adv cfg inst0 u v kStar B) false)
      (anonDualSimDist cfg B) ≤
      ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ := by
  unfold unifiedGame3Dist game3Dist anonDualSimDist
  refine (pmfDist_bind_le _ _ _ (fun _ => _) fun ⟨inst0, u, v, kStar⟩ => ?_).trans_eq
    (pmf_tsum_mul_const _ _)
  simp only [mlwrRealDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine (pmfDist_bind_le _ _ _ (fun _ => _) fun s1 =>
    (pmfDist_bind_le _ _ _ (fun _ => _) fun rho1 => ?_).trans_eq
      (pmf_tsum_mul_const _ _)).trans_eq (pmf_tsum_mul_const _ _)
  let inst1 : MLWRInstance T.Seed Sample M :=
    (rho1, fun j => cfg.toUnifiedConfig1.cfg.seededPke.keyCfg.roundProd (rho1 j) s1)
  let pk0s : Fin M → T.Pk := fun j => cfg.encodePk (inst0.1 j) (inst0.2 j)
  let pk1s : Fin M → T.Pk := fun j => cfg.encodePk (inst1.1 j) (inst1.2 j)
  let pkStar1 := cfg.alg.derivePk s1 (rho1 cfg.challengeIdx1)
  let pubKeys0 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers0 j, pk0s j)
  let pubKeys1 : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers1 j, pk1s j)
  let chal0 : DecapQuery T :=
    { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar cfg.pt0, ctX := cfg.encodeCt (u, v) }
  let view : TwoRecipientAnonView T M :=
    { diversifiers0 := cfg.diversifiers0, pubKeys0 := pk0s, ivkC0 := cfg.ivkC0
      diversifiers1 := cfg.diversifiers1, pubKeys1 := pk1s, ivkC1 := cfg.ivkC1
      challenge := chal0 }
  let compU :=
    queryPubPkhFin M pk0s >>= fun pubPkh0 =>
    queryPubPkhFin M pk1s >>= fun pubPkh1 =>
      compileDualSim cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
        chal0 (B.run view) []
  let μ := compU.runRandom []
  have hLhs :
      ((uniform T.Msg).bind fun mStar1 =>
        (uniform T.FoRand).bind fun rStar1 =>
          let ctRaw1 := cfg.toUnifiedConfig1.cfg.seededPke.encrypt
            (inst1.1 cfg.challengeIdx1) (inst1.2 cfg.challengeIdx1) (cfg.genSecret rStar1) mStar1
          (uniform T.PkHash).bind fun pkhStar1 =>
            (uniform T.CtHash).bind fun cthStar1 =>
              (uniform T.AeadKey).bind fun kStar1 =>
                ((toGame2Adversary cfg.alg (toW1SimW0Adv cfg inst0 u v kStar B)).run
                  (cfg.toUnifiedConfig1.cfg.toPublicView inst1 ctRaw1
                    (cfg.alg.aeadEncrypt kStar1 cfg.pt1))
                  |>.runRandom (cfg.toUnifiedConfig1.cfg.pubLog inst1 ctRaw1
                    pkhStar1 cthStar1)).map Prod.fst) =
      (uniform T.Msg).bind fun mStar1 =>
        (uniform T.FoRand).bind fun rStar1 =>
          let ctStar1 := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1
          (uniform T.CtHash).bind fun cthStar1 =>
            (uniform T.AeadKey).bind fun kStar1 =>
              let dummyChal : DecapQuery T :=
                { epk := cfg.epkStar
                  aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1
                  ctX := ctStar1 }
              let compG :=
                queryPubPkhFin M pk0s >>= fun pubPkh0 =>
                queryPubPkhFin M pk1s >>= fun pubPkh1 =>
                  compileDualSimGuard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
                    chal0 dummyChal (B.run view) []
              (compG.runRandom [⟨⟨.H_ct, ctStar1⟩, cthStar1⟩]).map Prod.fst := by
    refine congrArg _ (funext fun mStar1 => congrArg _ (funext fun rStar1 => ?_))
    rw [PMF.bind_comm (uniform T.PkHash) (uniform T.CtHash)]
    refine congrArg _ (funext fun cthStar1 => ?_)
    rw [PMF.bind_comm (uniform T.PkHash) (uniform T.AeadKey)]
    refine congrArg _ (funext fun kStar1 => ?_)
    let ctRaw1 := cfg.toUnifiedConfig1.cfg.seededPke.encrypt
      (inst1.1 cfg.challengeIdx1) (inst1.2 cfg.challengeIdx1) (cfg.genSecret rStar1) mStar1
    have hfresh := runRandom_fst_bind_fresh_eq
      ((toGame2Adversary cfg.alg (toW1SimW0Adv cfg inst0 u v kStar B)).run
        (cfg.toUnifiedConfig1.cfg.toPublicView inst1 ctRaw1 (cfg.alg.aeadEncrypt kStar1 cfg.pt1)))
      (x := ⟨XiphosOracleId.H_pk,
        cfg.encodePk (inst1.1 cfg.challengeIdx1) (inst1.2 cfg.challengeIdx1)⟩)
      (log := [⟨⟨XiphosOracleId.H_ct, cfg.encodeCt ctRaw1⟩, cthStar1⟩]) (by simp)
    refine hfresh.trans ?_
    have hctEq : cfg.encodeCt (cfg.toUnifiedConfig1.cfg.seededPke.encrypt
        (inst1.1 cfg.challengeIdx1) (inst1.2 cfg.challengeIdx1) (cfg.genSecret rStar1) mStar1) =
        cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1 :=
      cfg.encodeCt_encrypt s1 (rho1 cfg.challengeIdx1) rStar1 mStar1
    dsimp only [toGame2Adversary, toGame2Comp, toW1SimW0Adv, Game234Config.toPublicView,
      TwoRecipientAnonConfig.toUnifiedConfig1, TwoRecipientAnonConfig.swap,
      TwoRecipientAnonConfig.toUnifiedConfig0]
    rw [hctEq]
    trans ((queryPubPkhFin M pk1s >>= fun pubPkh1 =>
        queryPubPkhFin M pk0s >>= fun pubPkh0 =>
          compileDualSimGuard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
            chal0 { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1,
                    ctX := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1 } (B.run view) []).runRandom
        [⟨⟨.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩, cthStar1⟩]).map Prod.fst
    · refine congrArg (PMF.map Prod.fst) ?_
      rw [runRandom_bind (queryPubPkhFin M pk1s) _ _, runRandom_bind (queryPubPkhFin M pk1s) _ _]
      congr 1; funext ⟨pubPkh1, l1⟩
      rw [compileCcaGame2_liftRoBind_noFo cfg.alg _ pubPkh1 cfg.ivkC1 _
        (queryPubPkhFin_queryBound M pk0s) (by simp)]
      rw [runRandom_bind (queryPubPkhFin M pk0s) _ l1,
          runRandom_bind (queryPubPkhFin M pk0s) _ l1]
      congr 1; funext ⟨pubPkh0, l2⟩
      rw [compileCcaGame2_dualToW1SimW0Cca_eq]
    · exact runRandom_fst_queryPubPkhFin_comm pk1s pk0s _ _
  have hRhs : μ.map Prod.fst =
      (uniform T.Msg).bind fun _ =>
        (uniform T.FoRand).bind fun _ =>
          (uniform T.CtHash).bind fun _ =>
            (uniform T.AeadKey).bind fun _ => μ.map Prod.fst := by
    simp only [PMF.bind_const]
  have hpt (mStar1 : T.Msg) (rStar1 : T.FoRand) (cthStar1 : T.CtHash) (kStar1 : T.AeadKey) :
      pmfDist
        (((queryPubPkhFin M pk0s >>= fun pubPkh0 =>
          queryPubPkhFin M pk1s >>= fun pubPkh1 =>
            compileDualSimGuard cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
              chal0 { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1,
                      ctX := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1 }
              (B.run view) []).runRandom
          [⟨⟨XiphosOracleId.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩, cthStar1⟩]).map
          Prod.fst)
        (μ.map Prod.fst) ≤
      μ.toOuterMeasure
        {y | (⟨XiphosOracleId.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩ :
          (xiphosOracleSpec T).Query) ∈ y.2.keys} := by
    let qCt : (xiphosOracleSpec T).Query :=
      ⟨XiphosOracleId.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩
    let K : Set (xiphosOracleSpec T).Query := {qCt}
    let lCt : (xiphosOracleSpec T).Log := [⟨qCt, cthStar1⟩]
    have hagree : ∀ x, x ∉ K → lCt.dlookup x = ([] : (xiphosOracleSpec T).Log).dlookup x := by
      intro x hx
      have hne : x ≠ qCt := fun h => hx (h ▸ Set.mem_singleton qCt)
      exact dlookup_cons_ne' hne
    have hpair := runRandom_bind_until_bad_le (queryPubPkhFin M pk0s) _ _ K hagree {true}
      fun pubPkh0 _ _ ha => runRandom_bind_until_bad_le (queryPubPkhFin M pk1s) _ _ K ha {true}
        fun pubPkh1 _ _ ha' => compileDualSim_guard_diff_le cfg pubKeys0 pubPkh0 pubKeys1 pubPkh1
          chal0 { epk := cfg.epkStar, aeadCt := cfg.alg.aeadEncrypt kStar1 cfg.pt1,
                  ctX := cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1 }
          (B.run view) [] K (Set.mem_singleton qCt) ha' {true}
    refine (pmfDist_le_of_outerMeasure' _ _ hpair.1 hpair.2).trans_eq ?_
    congr 1; ext y; simp [K, qCt]
  refine (congrArg (fun x => pmfDist x (μ.map Prod.fst)) hLhs).le.trans ?_
  rw [hRhs]
  refine (pmfDist_bind_le _ _ _
    (fun mStar1 => ∑' rStar1, uniform T.FoRand rStar1 *
      μ.toOuterMeasure
        {y | (⟨XiphosOracleId.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩ :
          (xiphosOracleSpec T).Query) ∈ y.2.keys})
    fun mStar1 =>
      pmfDist_bind_le _ _ _
        (fun rStar1 => μ.toOuterMeasure
          {y | (⟨XiphosOracleId.H_ct, cfg.alg.pkeEncrypt rStar1 pkStar1 mStar1⟩ :
            (xiphosOracleSpec T).Query) ∈ y.2.keys})
        fun rStar1 =>
          (pmfDist_bind_le _ _ _ (fun _ => _) fun cthStar1 =>
            (pmfDist_bind_le _ _ _ (fun _ => _) fun kStar1 =>
              hpt mStar1 rStar1 cthStar1 kStar1).trans_eq
              (pmf_tsum_mul_const _ _)).trans_eq
            (pmf_tsum_mul_const _ _)).trans ?_
  have hqb : compU.QueryBound (anonDualSimBudget M B.qRO B.qD0 B.qD1) :=
    ((queryPubPkhFin_queryBound M pk0s).bind fun pubPkh0 =>
      (queryPubPkhFin_queryBound M pk1s).bind fun pubPkh1 =>
        compileDualSim_queryBound cfg.alg pubKeys0 pubPkh0 cfg.ivkC0 pubKeys1 pubPkh1 cfg.ivkC1
          chal0 (B.queryBound view) []).mono fun j => by
      cases j <;> (dsimp [anonDualSimBudget]; omega)
  calc ∑' m, uniform T.Msg m * ∑' r, uniform T.FoRand r *
        μ.toOuterMeasure
          {y | (⟨.H_ct, cfg.alg.pkeEncrypt r pkStar1 m⟩ : (xiphosOracleSpec T).Query) ∈
            y.2.keys}
      = ∑' m, uniform T.Msg m * ∑' y, μ y *
          (uniform T.FoRand).toOuterMeasure
            {r | (⟨.H_ct, cfg.alg.pkeEncrypt r pkStar1 m⟩ : (xiphosOracleSpec T).Query) ∈
              y.2.keys} := by
        refine tsum_congr fun m => congrArg _ ?_
        simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun y => tsum_congr fun r => by
          by_cases h : (⟨.H_ct, cfg.alg.pkeEncrypt r pkStar1 m⟩ :
            (xiphosOracleSpec T).Query) ∈ y.2.keys <;> simp [Set.indicator, h, mul_comm]
    _ ≤ ∑' m, uniform T.Msg m * ∑' y, μ y *
          (((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ) := by
        refine ENNReal.tsum_le_tsum fun m => mul_le_mul_right (ENNReal.tsum_le_tsum fun y => ?_) _
        by_cases hy : y ∈ μ.support
        · have hcnt := runRandom_log_count_le hqb hy .H_ct
          simp only [OracleSpec.Log.count, List.countP_nil, zero_add, anonDualSimBudget] at hcnt
          exact mul_le_mul_right
            ((runRandom_ct_hits_spread_le cfg.alg pkStar1 hSpread y.2 m).trans
              (mul_le_mul_left (by exact_mod_cast hcnt) γ)) _
        · simp [show μ y = 0 by simpa [PMF.mem_support_iff] using hy]
    _ = ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ := by
        simp_rw [pmf_tsum_mul_const]

omit [Fintype CtMask] [Nonempty CtMask] in
/-- Second-recipient MLWR key replacement: replace `w1`'s real MLWR keys with uniform samples in
one `M`-block MLWR hop. -/
theorem anon_dualSim_to_ideal_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) :
    pmfDist (anonDualSimDist cfg B) (twoRecipientIdealDist cfg B false) ≤
      mlwrAdvantage cfg.toUnifiedConfig1.cfg.seededPke.keyCfg M (anonW1KeysDist cfg B) := by
  have hR : anonDualSimDist cfg B =
      (mlwrRealDist cfg.toUnifiedConfig1.cfg.seededPke.keyCfg M).bind (anonW1KeysDist cfg B).run :=
    PMF.bind_comm _ _ _
  have hU : twoRecipientIdealDist cfg B false =
      (mlwrUniformDist T.Seed Sample M).bind (anonW1KeysDist cfg B).run := by
    unfold twoRecipientIdealDist anonW1KeysDist anonW0OuterDist
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, TwoRecipientAnonConfig.challengePt,
      Bool.false_eq_true, ↓reduceIte]
    rw [PMF.bind_comm (mlwrUniformDist T.Seed Sample M) (mlwrUniformDist T.Seed Sample M)]
    congr 1; funext inst1; congr 1; funext inst0; congr 1; funext u; congr 1; funext v
    rw [PMF.bind_comm (uniform T.CtHash) (uniform T.AeadKey)]
    congr 1; funext kStar
    exact runRandom_fst_bind_fresh_eq _
      (x := (⟨XiphosOracleId.H_ct, cfg.encodeCt (u, v)⟩ : (xiphosOracleSpec T).Query)) (by simp)
  rw [hR, hU]
  exact le_rfl

end CouplingSteps

/-! ## Main two-recipient ciphertext-anonymity theorems -/

section MainTheorems

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

/-- Explicit RHS error term of `UnifiedROM.unified_game04_hop_prob_le` for one `UnifiedConfig`
and `UnifiedCcaAdversary`. -/
noncomputable def anonUnified04Err
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (δ_DFR γ ε_aead : ℝ≥0∞) (A : UnifiedCcaAdversary T M) (b : Bool) : ℝ≥0∞ :=
  let u12 : ℝ≥0∞ :=
    (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
    (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
    (A.qD : ℝ≥0∞) * (ε_aead +
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
      ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
  let owCpa : ℝ≥0∞ :=
    mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
      (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
    mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
      (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
    samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
      (unifiedGuardGenSecretDist ucfg A b) +
    ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
  game01FullErr (T := T) A.qRO A.qD +
  (δ_DFR +
    aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
    (A.qD : ℝ≥0∞) * ε_aead +
    8 * u12 +
    7 * owCpa +
    7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
    7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
      ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
    3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
    8 * ((A.qD : ℝ≥0∞) * γ) +
    (A.qRO .H_FO : ℝ≥0∞) * γ +
    13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
    9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) +
  (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
      (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
    mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
      (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b) +
    mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
      (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) b))

/-- Explicit RHS error term of `unified_game01_hop_prob_le` plus `unified_game13_hop_prob_le`
for one `UnifiedConfig` and `UnifiedCcaAdversary`. -/
noncomputable def anonUnified03Err
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (δ_DFR γ ε_aead : ℝ≥0∞) (A : UnifiedCcaAdversary T M) (b : Bool) : ℝ≥0∞ :=
  let u12 : ℝ≥0∞ :=
    (A.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
    (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
    (A.qD : ℝ≥0∞) * (ε_aead +
      ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
      ((M + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
      (A.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
  let owCpa : ℝ≥0∞ :=
    mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
      (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
    mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
      (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A b)) +
    samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
      (unifiedGuardGenSecretDist ucfg A b) +
    ((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg
  game01FullErr (T := T) A.qRO A.qD +
  (δ_DFR +
    aeadIntCtxtAdvantage ucfg.cfg.alg (ucfg.cfg.challengePt b) (unifiedIntCtxtAdversary ucfg A) +
    (A.qD : ℝ≥0∞) * ε_aead +
    8 * u12 +
    7 * owCpa +
    7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
    7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
      ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
    3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
    8 * ((A.qD : ℝ≥0∞) * γ) +
    (A.qRO .H_FO : ℝ≥0∞) * γ +
    13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
    9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash))

/-- Total one-sided error reducing `twoRecipientAnonGameDist cfg B false` to
`twoRecipientIdealDist cfg B false`, combining exact expectations over `w1` (single-recipient
hop) and `(inst0, u, v, kStar)` (`w1` decryption simulation) with cross-recipient pruning,
dummy-challenge insertion and removal, and `w1` key replacement. -/
noncomputable def anonSideBound
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (δ_DFR0 δ_DFR1 γ ε_aead : ℝ≥0∞) (B : TwoRecipientAnonAdversary T M) : ℝ≥0∞ :=
  (∑' w1, walletSecretsDist cfg.pke.keyCfg.secretDist w1 *
    anonUnified04Err cfg.toUnifiedConfig0 δ_DFR0 γ ε_aead (toW0UnifiedAdv cfg w1 B) false) +
  (((M + B.qRO .H_pk + B.qD1).choose 2 : ℝ≥0∞) / Fintype.card T.PkHash +
   (((M + B.qRO .H_div + B.qD1) * M : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
  (((B.qRO .H_FO + B.qD1 + B.qRO .H_ss + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
   ((B.qRO .H_KDF + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
   ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ) +
  (∑' x, anonW0OuterDist (T := T) Sample CtU CtTag M x *
    anonUnified03Err cfg.toUnifiedConfig1 δ_DFR1 γ ε_aead
      (toW1SimW0Adv cfg x.1 x.2.1 x.2.2.1 x.2.2.2 B) false) +
  ((B.qRO .H_ct + B.qD0 + B.qD1 : ℕ) : ℝ≥0∞) * γ +
  mlwrAdvantage cfg.toUnifiedConfig1.cfg.seededPke.keyCfg M (anonW1KeysDist cfg B)

/-- **One-sided recipient-hiding reduction.** Reduces `twoRecipientAnonGameDist cfg B false` to
`twoRecipientIdealDist cfg B false` via single-recipient lifting, cross-recipient pruning,
dummy-challenge insertion and removal, and `w1` key replacement, reusing
`unified_game04_hop_prob_le`, `unified_game01_hop_prob_le`, `unified_game13_hop_prob_le`, and
`anon_dualSim_to_ideal_le`. -/
theorem twoRecipientAnon_side_to_ideal_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR0 δ_DFR1 γ ε_aead : ℝ≥0∞}
    (hDFR0 : ∑' s, cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr cfg.alg s (fun j => (cfg.diversifiers0 j, cfg.alg.derivePk s (rho j))) ≤
      δ_DFR0)
    (hDFR1 : ∑' s, cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr cfg.alg s (fun j => (cfg.diversifiers1 j, cfg.alg.derivePk s (rho j))) ≤
      δ_DFR1)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (B : TwoRecipientAnonAdversary T M) :
    pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientIdealDist cfg B false) ≤
      anonSideBound cfg δ_DFR0 δ_DFR1 γ ε_aead B := by
  have h12 : pmfDist (twoRecipientAnonGameDist cfg B false)
      ((walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
        unifiedGame4Dist cfg.toUnifiedConfig0 (toW0UnifiedAdv cfg w1 B) false) ≤
      ∑' w1, walletSecretsDist cfg.pke.keyCfg.secretDist w1 *
        anonUnified04Err cfg.toUnifiedConfig0 δ_DFR0 γ ε_aead (toW0UnifiedAdv cfg w1 B) false := by
    rw [twoRecipientAnonGameDist_false_eq cfg B]
    exact pmfDist_bind_le _ _ _ _ fun w1 =>
      unified_game04_hop_prob_le cfg.toUnifiedConfig0 hDFR0 hSpread hAead
        (toW0UnifiedAdv cfg w1 B) false
  have h3 := anon_H0_to_clean_le cfg B
  have h4 := anon_clean_to_w1Game0_le cfg hSpread B
  have h5 : pmfDist
      ((anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
        unifiedGame0Dist cfg.toUnifiedConfig1 (toW1SimW0Adv cfg inst0 u v kStar B) false)
      ((anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
        unifiedGame3Dist cfg.toUnifiedConfig1 (toW1SimW0Adv cfg inst0 u v kStar B) false) ≤
      ∑' x, anonW0OuterDist (T := T) Sample CtU CtTag M x *
        anonUnified03Err cfg.toUnifiedConfig1 δ_DFR1 γ ε_aead
          (toW1SimW0Adv cfg x.1 x.2.1 x.2.2.1 x.2.2.2 B) false :=
    pmfDist_bind_le _ _ _ _ fun ⟨inst0, u, v, kStar⟩ =>
      (pmfDist_triangle _ (unifiedGame1Dist cfg.toUnifiedConfig1
        (toW1SimW0Adv cfg inst0 u v kStar B) false) _).trans
        (add_le_add (unified_game01_hop_prob_le cfg.toUnifiedConfig1 _ false)
          (unified_game13_hop_prob_le cfg.toUnifiedConfig1 hDFR1 hSpread hAead _ false))
  have h6 := anon_w1Game3_to_dualSim_le cfg hSpread B
  have h7 := anon_dualSim_to_ideal_le cfg B
  unfold anonSideBound
  calc pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientIdealDist cfg B false)
      ≤ pmfDist (twoRecipientAnonGameDist cfg B false)
          ((walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
            unifiedGame4Dist cfg.toUnifiedConfig0 (toW0UnifiedAdv cfg w1 B) false) +
        pmfDist ((walletSecretsDist cfg.pke.keyCfg.secretDist).bind fun w1 =>
            unifiedGame4Dist cfg.toUnifiedConfig0 (toW0UnifiedAdv cfg w1 B) false)
          (twoRecipientIdealDist cfg B false) := pmfDist_triangle _ _ _
    _ ≤ _ + (pmfDist _ (anonCleanDist cfg B) +
          pmfDist (anonCleanDist cfg B) (twoRecipientIdealDist cfg B false)) :=
        add_le_add h12 (pmfDist_triangle _ _ _)
    _ ≤ _ + (_ + (pmfDist _
            ((anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
              unifiedGame0Dist cfg.toUnifiedConfig1 (toW1SimW0Adv cfg inst0 u v kStar B) false) +
          pmfDist _ (twoRecipientIdealDist cfg B false))) :=
        add_le_add le_rfl (add_le_add h3 (pmfDist_triangle _ _ _))
    _ ≤ _ + (_ + (_ + (pmfDist _
            ((anonW0OuterDist (T := T) Sample CtU CtTag M).bind fun ⟨inst0, u, v, kStar⟩ =>
              unifiedGame3Dist cfg.toUnifiedConfig1 (toW1SimW0Adv cfg inst0 u v kStar B) false) +
          pmfDist _ (twoRecipientIdealDist cfg B false)))) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add h4 (pmfDist_triangle _ _ _)))
    _ ≤ _ + (_ + (_ + (_ + (pmfDist _ (anonDualSimDist cfg B) +
          pmfDist (anonDualSimDist cfg B) (twoRecipientIdealDist cfg B false))))) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
          (add_le_add h5 (pmfDist_triangle _ _ _))))
    _ ≤ _ := by
        refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
          (add_le_add le_rfl (add_le_add h6 h7))))).trans_eq ?_
        simp only [add_assoc]

/-- Two `queryDivSeedsFin` batches commute under `runRandom` after dropping the final log. -/
private theorem runRandom_fst_queryDivSeedsFin_comm {α : Type} {m₁ m₂ : ℕ}
    (ms₁ ms₂ : T.Seed) (d₁ : Fin m₁ → T.Div) (d₂ : Fin m₂ → T.Div)
    (f : (Fin m₁ → T.Seed) → (Fin m₂ → T.Seed) → MultiOracleComp (xiphosOracleSpec T) α)
    (log : (xiphosOracleSpec T).Log) :
    ((queryDivSeedsFin ms₁ m₁ d₁ >>= fun r1 =>
      queryDivSeedsFin ms₂ m₂ d₂ >>= fun r2 => f r1 r2).runRandom log).map Prod.fst =
    ((queryDivSeedsFin ms₂ m₂ d₂ >>= fun r2 =>
      queryDivSeedsFin ms₁ m₁ d₁ >>= fun r1 => f r1 r2).runRandom log).map Prod.fst :=
  runRandom_fst_same_oracle_comm .H_div _ _
    (queryDivSeedsFin_queryBound ms₁ m₁ d₁) (queryDivSeedsFin_queryBound ms₂ m₂ d₂)
    (fun j hj => by simp [hj]) (fun j hj => by simp [hj]) f log

/-- Swapping recipients in `compileDualGame0` agrees with running `A.swap`. -/
private theorem compileDualGame0_swap_eq (alg : XiphosAlg T)
    (w0 w1 : WalletSecrets T) (ivkC0 ivkC1 : T.ClassicalIvk) (chal : DecapQuery T)
    (A : TwoRecipientCcaAdversary T Bool) :
    compileDualGame0 alg w1 w0 ivkC1 ivkC0 chal A.swap =
      compileDualGame0 alg w0 w1 ivkC0 ivkC1 chal A := by
  induction A with
  | pure a => rfl
  | roQuery i t k ih => exact congrArg _ (funext ih)
  | decQuery r dq k ih =>
    cases r <;>
      simp only [TwoRecipientCcaAdversary.swap, Bool.not_false, Bool.not_true,
        compileDualGame0] <;>
      (split_ifs; exact ih .botStage1; exact congrArg _ (funext ih))

/-- Swapping recipients in `compileDualSim` agrees with running `A.swap`. -/
private theorem compileDualSim_swap_eq (alg : XiphosAlg T)
    (pk0 : Fin M → T.Div × T.Pk) (pkh0 : Fin M → T.PkHash) (ivk0 : T.ClassicalIvk)
    (pk1 : Fin M → T.Div × T.Pk) (pkh1 : Fin M → T.PkHash) (ivk1 : T.ClassicalIvk)
    (chal : DecapQuery T) (A : TwoRecipientCcaAdversary T Bool)
    (advFoLog : List (T.Msg × T.PkHash × T.FoRand)) :
    compileDualSim alg pk1 pkh1 ivk1 pk0 pkh0 ivk0 chal A.swap advFoLog =
      compileDualSim alg pk0 pkh0 ivk0 pk1 pkh1 ivk1 chal A advFoLog := by
  induction A generalizing advFoLog with
  | pure a => rfl
  | roQuery i t k ih =>
    cases i with
    | H_FO => obtain ⟨m, pkh⟩ := t; exact congrArg _ (funext fun r => ih r _)
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact congrArg _ (funext fun r => ih r _)
  | decQuery r dq k ih =>
    cases r <;>
      simp only [TwoRecipientCcaAdversary.swap, Bool.not_false, Bool.not_true,
        compileDualSim] <;>
      (split_ifs; exact ih .botStage1 _; exact congrArg _ (funext fun o => ih o _))

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Symmetry of `twoRecipientAnonGameDist`: `b = true` equals `b = false` on swapped config and
adversary. -/
theorem twoRecipientAnonGameDist_true_eq_swap
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) :
    twoRecipientAnonGameDist cfg B true = twoRecipientAnonGameDist cfg.swap B.swap false := by
  unfold twoRecipientAnonGameDist
  rw [PMF.bind_comm (walletSecretsDist cfg.pke.keyCfg.secretDist)
    (walletSecretsDist cfg.pke.keyCfg.secretDist)]
  refine congrArg _ (funext fun w1 => congrArg _ (funext fun w0 => congrArg _ (funext fun m => ?_)))
  dsimp only [toDualGame0Comp, TwoRecipientAnonConfig.swap, TwoRecipientAnonConfig.challengePt,
    TwoRecipientAnonAdversary.swap, TwoRecipientAnonView.swap, Bool.false_eq_true, ↓reduceIte]
  rw [runRandom_fst_queryDivSeedsFin_comm]
  refine congrArg (PMF.map Prod.fst)
    (congrArg (fun (c : MultiOracleComp (xiphosOracleSpec T) Bool) => c.runRandom []) ?_)
  congr 1; funext r0; congr 1; funext r1; congr 1; funext pkh; congr 1; funext r
  congr 1; funext cth; congr 1; funext ss; congr 1; funext k
  exact (compileDualGame0_swap_eq cfg.alg w0 w1 cfg.ivkC0 cfg.ivkC1 _ _).symm

omit [Fintype CtMask] [Nonempty CtMask] in
/-- Symmetry of `twoRecipientIdealDist`: `b = true` equals `b = false` on swapped config and
adversary. -/
theorem twoRecipientIdealDist_true_eq_swap
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (B : TwoRecipientAnonAdversary T M) :
    twoRecipientIdealDist cfg B true = twoRecipientIdealDist cfg.swap B.swap false := by
  unfold twoRecipientIdealDist
  rw [PMF.bind_comm (mlwrUniformDist T.Seed Sample M) (mlwrUniformDist T.Seed Sample M)]
  refine congrArg _ (funext fun inst1 => congrArg _ (funext fun inst0 =>
    congrArg _ (funext fun u => congrArg _ (funext fun v =>
      congrArg _ (funext fun cth => congrArg _ (funext fun k => ?_))))))
  dsimp only [TwoRecipientAnonConfig.swap, TwoRecipientAnonConfig.challengePt,
    TwoRecipientAnonAdversary.swap, TwoRecipientAnonView.swap, Bool.false_eq_true, ↓reduceIte]
  rw [runRandom_fst_queryPubPkhFin_comm]
  refine congrArg (PMF.map Prod.fst)
    (congrArg (fun (c : MultiOracleComp (xiphosOracleSpec T) Bool) =>
      c.runRandom [⟨⟨XiphosOracleId.H_ct, cfg.encodeCt (u, v)⟩, cth⟩]) ?_)
  congr 1; funext p1; congr 1; funext p0
  exact (compileDualSim_swap_eq cfg.alg _ _ cfg.ivkC0 _ _ cfg.ivkC1 _ _ []).symm

/-- **Two-recipient ciphertext anonymity (`two_recipient_anon_prob_le`).** For any adaptive
post-challenge adversary `B` receiving both recipients' published `M` keys and both classical
viewing keys `ivkC0, ivkC1` with access to all seven random oracles and both 3-outcome
`O_Dec^{U12}` oracles (excluding exact replay `dq = challenge`), reduces
`twoRecipientAnonAdvantage cfg B` to the two symmetric one-sided reductions (`anonSideBound`) plus
one-time `aeadIndCpaAdvantage` bridging `pt0` and `pt1` in `twoRecipientIdealDist`. -/
theorem two_recipient_anon_prob_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR0 δ_DFR1 γ ε_aead : ℝ≥0∞}
    (hDFR0 : ∑' s, cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr cfg.alg s (fun j => (cfg.diversifiers0 j, cfg.alg.derivePk s (rho j))) ≤
      δ_DFR0)
    (hDFR1 : ∑' s, cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr cfg.alg s (fun j => (cfg.diversifiers1 j, cfg.alg.derivePk s (rho j))) ≤
      δ_DFR1)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (B : TwoRecipientAnonAdversary T M) :
    twoRecipientAnonAdvantage cfg B ≤
      anonSideBound cfg δ_DFR0 δ_DFR1 γ ε_aead B +
      aeadIndCpaAdvantage cfg.aeadScheme (anonIdealAeadAdversary cfg B) +
      anonSideBound cfg.swap δ_DFR1 δ_DFR0 γ ε_aead B.swap := by
  have h0 := twoRecipientAnon_side_to_ideal_le cfg hDFR0 hDFR1 hSpread hAead B
  have h1 := twoRecipientAnon_side_to_ideal_le cfg.swap hDFR1 hDFR0 hSpread hAead B.swap
  have hmid : pmfDist (twoRecipientIdealDist cfg B false) (twoRecipientIdealDist cfg B true) =
      aeadIndCpaAdvantage cfg.aeadScheme (anonIdealAeadAdversary cfg B) := by
    rw [twoRecipientIdealDist_eq_aeadIndCpaGame, twoRecipientIdealDist_eq_aeadIndCpaGame]; rfl
  unfold twoRecipientAnonAdvantage
  calc pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientAnonGameDist cfg B true)
      ≤ pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientIdealDist cfg B false) +
        pmfDist (twoRecipientIdealDist cfg B false) (twoRecipientAnonGameDist cfg B true) :=
        pmfDist_triangle _ _ _
    _ ≤ pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientIdealDist cfg B false) +
        (pmfDist (twoRecipientIdealDist cfg B false) (twoRecipientIdealDist cfg B true) +
         pmfDist (twoRecipientIdealDist cfg B true) (twoRecipientAnonGameDist cfg B true)) :=
        add_le_add le_rfl (pmfDist_triangle _ _ _)
    _ = pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientIdealDist cfg B false) +
        (aeadIndCpaAdvantage cfg.aeadScheme (anonIdealAeadAdversary cfg B) +
         pmfDist (twoRecipientAnonGameDist cfg.swap B.swap false)
           (twoRecipientIdealDist cfg.swap B.swap false)) := by
        rw [hmid, twoRecipientIdealDist_true_eq_swap, twoRecipientAnonGameDist_true_eq_swap,
            pmfDist_symm (twoRecipientIdealDist cfg.swap B.swap false)]
    _ ≤ anonSideBound cfg δ_DFR0 δ_DFR1 γ ε_aead B +
        (aeadIndCpaAdvantage cfg.aeadScheme (anonIdealAeadAdversary cfg B) +
         anonSideBound cfg.swap δ_DFR1 δ_DFR0 γ ε_aead B.swap) :=
        add_le_add h0 (add_le_add le_rfl h1)
    _ = anonSideBound cfg δ_DFR0 δ_DFR1 γ ε_aead B +
        aeadIndCpaAdvantage cfg.aeadScheme (anonIdealAeadAdversary cfg B) +
        anonSideBound cfg.swap δ_DFR1 δ_DFR0 γ ε_aead B.swap := by ac_rfl

/-- **Fixed-plaintext two-recipient ciphertext anonymity (`two_recipient_anon_fixed_pt_prob_le`).**
When `cfg.pt0 = cfg.pt1`, the AEAD IND-CPA term vanishes identically. -/
theorem two_recipient_anon_fixed_pt_prob_le
    (cfg : TwoRecipientAnonConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (hpt : cfg.pt0 = cfg.pt1)
    {δ_DFR0 δ_DFR1 γ ε_aead : ℝ≥0∞}
    (hDFR0 : ∑' s, cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr cfg.alg s (fun j => (cfg.diversifiers0 j, cfg.alg.derivePk s (rho j))) ≤
      δ_DFR0)
    (hDFR1 : ∑' s, cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr cfg.alg s (fun j => (cfg.diversifiers1 j, cfg.alg.derivePk s (rho j))) ≤
      δ_DFR1)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (B : TwoRecipientAnonAdversary T M) :
    twoRecipientAnonAdvantage cfg B ≤
      anonSideBound cfg δ_DFR0 δ_DFR1 γ ε_aead B +
      anonSideBound cfg.swap δ_DFR1 δ_DFR0 γ ε_aead B.swap := by
  have h0 := twoRecipientAnon_side_to_ideal_le cfg hDFR0 hDFR1 hSpread hAead B
  have h1 := twoRecipientAnon_side_to_ideal_le cfg.swap hDFR1 hDFR0 hSpread hAead B.swap
  have hmid := twoRecipientIdealDist_eq_of_pt_eq cfg B hpt
  unfold twoRecipientAnonAdvantage
  calc pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientAnonGameDist cfg B true)
      ≤ pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientIdealDist cfg B false) +
        pmfDist (twoRecipientIdealDist cfg B false) (twoRecipientAnonGameDist cfg B true) :=
        pmfDist_triangle _ _ _
    _ = pmfDist (twoRecipientAnonGameDist cfg B false) (twoRecipientIdealDist cfg B false) +
        pmfDist (twoRecipientAnonGameDist cfg.swap B.swap false)
          (twoRecipientIdealDist cfg.swap B.swap false) := by
        rw [hmid, twoRecipientIdealDist_true_eq_swap, twoRecipientAnonGameDist_true_eq_swap,
            pmfDist_symm (twoRecipientIdealDist cfg.swap B.swap false)]
    _ ≤ anonSideBound cfg δ_DFR0 δ_DFR1 γ ε_aead B +
        anonSideBound cfg.swap δ_DFR1 δ_DFR0 γ ε_aead B.swap := add_le_add h0 h1

end MainTheorems

/-! ## Toy attack, schematic helper lemmas, and concrete non-vacuity witness -/

section BlockersAndWitness

/-- Finite 1-bit test type bundle used for concrete blocker proofs and non-vacuity witnesses.
`AeadKey := Bool`, `AeadCt := Bool × Bool`, `Plaintext := Bool`, `ClassicalIvk := Bool`. -/
def toyAnonTypes : XiphosTypes where
  Seed := Bool
  Div := Bool
  Msg := Unit
  CtHash := Unit
  PkHash := Unit
  SharedSecret := Unit
  FoRand := Unit
  Pk := Bool × Bool
  Ct := Bool
  ClassicalIvk := Bool
  ClassicalSS := Bool
  Epk := Unit
  AeadKey := Bool
  AeadCt := Bool × Bool
  Plaintext := Bool
  Note := Unit
  SecretVec := Bool
  decEqSeed := inferInstance
  decEqDiv := inferInstance
  decEqMsg := inferInstance
  decEqCtHash := inferInstance
  decEqPkHash := inferInstance
  decEqSharedSecret := inferInstance
  decEqFoRand := inferInstance
  decEqPk := inferInstance
  decEqCt := inferInstance
  decEqClassicalSS := inferInstance
  decEqEpk := inferInstance
  decEqAeadKey := inferInstance
  decEqAeadCt := inferInstance
  decEqNote := inferInstance
  fintypeSeed := inferInstance
  fintypeMsg := inferInstance
  fintypeCtHash := inferInstance
  fintypePkHash := inferInstance
  fintypeSharedSecret := inferInstance
  fintypeFoRand := inferInstance
  fintypeAeadKey := inferInstance
  nonemptySeed := inferInstance
  nonemptyMsg := inferInstance
  nonemptyCtHash := inferInstance
  nonemptyPkHash := inferInstance
  nonemptySharedSecret := inferInstance
  nonemptyFoRand := inferInstance
  nonemptyAeadKey := inferInstance

/-- Helper constructing a `TwoRecipientAnonConfig` over `toyAnonTypes` with `M = 1`, parameterized
by `aeadEncrypt`, `aeadDecrypt`, `pt0`, `pt1`, and `ctOf`. -/
noncomputable def mkToyAnonConfig
    (aeadEnc : Bool → Bool → Bool × Bool)
    (aeadDec : Bool → Bool × Bool → Option Bool)
    (pt0 pt1 : Bool) (ctOf : Bool → Bool) :
    TwoRecipientAnonConfig toyAnonTypes Unit Bool Bool Unit Bool Bool 1 where
  alg :=
    { derivePk := fun s rho => (rho, xor rho s)
      pkSeed := Prod.fst
      pkSeed_derivePk := fun _ _ => rfl
      pkeEncrypt := fun _ pk _ => ctOf pk.2
      pkeDecrypt := fun _ _ => ()
      kaAgree := fun ivk _ => ivk
      aeadEncrypt := aeadEnc
      aeadDecrypt := aeadDec
      extractDiv := fun _ => false
      checkNote := fun _ _ _ => some ()
      zeroDiv := false }
  pke :=
    { keyCfg := { secretDist := uniform Bool, roundProd := fun a s => xor a s }
      encSecretDist := PMF.pure ()
      encU := fun _ _ => ()
      encMask := fun b _ => b
      maskMsg := fun w _ => w
      maskMsg_bijective := fun _ => Function.bijective_id }
  genMat := id
  genSecret := fun _ => ()
  encodePk := fun rho b => (rho, b)
  encodeCt := fun uv => ctOf uv.2
  encodePk_roundProd := fun _ _ => rfl
  pkSeed_encodePk := fun _ _ => rfl
  encodeCt_encrypt := fun _ _ _ _ => rfl
  diversifiers0 := fun _ => false
  diversifiers1 := fun _ => true
  diversifiers0_injective := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  diversifiers1_injective := fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]
  challengeIdx0 := 0
  challengeIdx1 := 0
  ivkC0 := false
  ivkC1 := true
  epkStar := ()
  pt0 := pt0
  pt1 := pt1

/-- Running a query against the empty log samples uniformly and records the answer. -/
private theorem toy_runRandom_query_nil {α : Type} (i : XiphosOracleId)
    (t : (xiphosOracleSpec toyAnonTypes).domain i)
    (k : (xiphosOracleSpec toyAnonTypes).range i →
      MultiOracleComp (xiphosOracleSpec toyAnonTypes) α) :
    (MultiOracleComp.query i t k).runRandom [] =
      (uniform ((xiphosOracleSpec toyAnonTypes).range i)).bind fun r =>
        (k r).runRandom [⟨⟨i, t⟩, r⟩] :=
  runRandom_query_none rfl

/-- Specialization of `runRandom_query_none` to `toyAnonTypes`. -/
private theorem toy_runRandom_query_none {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec toyAnonTypes).domain i}
    {k : (xiphosOracleSpec toyAnonTypes).range i →
      MultiOracleComp (xiphosOracleSpec toyAnonTypes) α}
    {log : (xiphosOracleSpec toyAnonTypes).Log} (h : log.dlookup ⟨i, t⟩ = none) :
    (MultiOracleComp.query i t k).runRandom log =
      (uniform ((xiphosOracleSpec toyAnonTypes).range i)).bind fun r =>
        (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log) :=
  runRandom_query_none h

/-- Specialization of `dlookup_cons_ne'` to `toyAnonTypes`. -/
private theorem toy_dlookup_cons_ne {i j : XiphosOracleId}
    {t : (xiphosOracleSpec toyAnonTypes).domain i}
    {u : (xiphosOracleSpec toyAnonTypes).domain j}
    {r : (xiphosOracleSpec toyAnonTypes).range i}
    {log : (xiphosOracleSpec toyAnonTypes).Log}
    (h : (⟨j, u⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨i, t⟩) :
    (⟨⟨i, t⟩, r⟩ :: log).dlookup ⟨j, u⟩ = log.dlookup ⟨j, u⟩ :=
  dlookup_cons_ne' (spec := xiphosOracleSpec toyAnonTypes) h

/-- Looking up the head entry of a `toyAnonTypes` oracle log returns its recorded value. -/
private theorem toy_dlookup_cons_eq {i : XiphosOracleId}
    {t : (xiphosOracleSpec toyAnonTypes).domain i}
    {r : (xiphosOracleSpec toyAnonTypes).range i}
    {log : (xiphosOracleSpec toyAnonTypes).Log} :
    (⟨⟨i, t⟩, r⟩ :: log).dlookup ⟨i, t⟩ = some r := by
  simp [List.dlookup]

/-- Specialization of `runRandom_query_some` to `toyAnonTypes`. -/
private theorem toy_runRandom_query_some {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec toyAnonTypes).domain i}
    {k : (xiphosOracleSpec toyAnonTypes).range i →
      MultiOracleComp (xiphosOracleSpec toyAnonTypes) α}
    {log : (xiphosOracleSpec toyAnonTypes).Log} {r : (xiphosOracleSpec toyAnonTypes).range i}
    (h : log.dlookup ⟨i, t⟩ = some r) :
    (MultiOracleComp.query i t k).runRandom log = (k r).runRandom log :=
  runRandom_query_some h

/-- **Toy attack (malleable AEAD breaks two-recipient anonymity even with `pt0 = pt1`).**
With `aeadEncrypt k _ = (k, false)` and tag-ignoring `aeadDecrypt k (k', _) = if k = k' then some
false else none`, flipping the second component yields a distinct query `dq ≠ challenge` that
passes `O_Dec^{U12}(w0, dq)` with probability `1` when `b = false` and passes only when
`H_KDF(false, (), ()) = H_KDF(true, (), ())` (probability `1/2`) when `b = true`, giving
`twoRecipientAnonAdvantage ≥ 1/2`. Caveat: this toy config is already broken at `qD = 0` via a
single `H_KDF` query, so malleability is not isolated as the sole cause. -/
theorem malleable_aead_breaks_two_recipient_anon :
    let cfg := mkToyAnonConfig (fun k _ => (k, false))
      (fun k c => if k = c.1 then some false else none) false false (fun _ => false)
    let adv : TwoRecipientAnonAdversary toyAnonTypes 1 :=
      { run := fun view =>
          .decQuery false { view.challenge with aeadCt := (view.challenge.aeadCt.1, true) }
            fun out => .pure (out == .botStage1)
        qRO := fun _ => 0
        qD0 := 1
        qD1 := 0
        queryBound := fun _ => .decQuery0 fun _ => .pure _ _ _ _ }
    (2 : ℝ≥0∞)⁻¹ ≤ twoRecipientAnonAdvantage cfg adv := by
  intro cfg adv
  have hfalse : twoRecipientAnonGameDist cfg adv false true = 0 := by
    have hrun (w0 w1 : WalletSecrets toyAnonTypes) (mStar : Unit) :
        ((toDualGame0Comp cfg w0 w1 mStar false adv).runRandom []).map Prod.fst =
          PMF.pure false := by
      cases mStar
      dsimp only [cfg, adv, toDualGame0Comp, mkToyAnonConfig, TwoRecipientAnonConfig.challengePt,
        compileDualGame0, decapU12Game0Comp, queryDivSeedsFin, Bind.bind, MultiOracleComp.bind]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have stepN {i : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {k : (xiphosOracleSpec toyAnonTypes).range i →
            MultiOracleComp (xiphosOracleSpec toyAnonTypes) Bool}
          {log : (xiphosOracleSpec toyAnonTypes).Log} (h : log.dlookup ⟨i, t⟩ = none) :
          ((MultiOracleComp.query i t k).runRandom log).map Prod.fst =
            (uniform ((xiphosOracleSpec toyAnonTypes).range i)).bind fun r =>
              ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).map Prod.fst := by
        rw [toy_runRandom_query_none h, PMF.map_bind]
      rw [stepN rfl]
      refine (congrArg _ (funext fun r0 => ?_)).trans (PMF.bind_const _ _)
      rw [stepN (i := .H_div) (by
        rw [toy_dlookup_cons_ne (by intro h; exact Bool.false_ne_true.symm (congrArg Prod.snd
          (eq_of_heq (Sigma.mk.inj h).2)))]; rfl)]
      refine (congrArg _ (funext fun r1 => ?_)).trans (PMF.bind_const _ _)
      have hne_id : ∀ {i j : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {u : (xiphosOracleSpec toyAnonTypes).domain j}, i ≠ j →
          (⟨i, t⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨j, u⟩ :=
        fun hij h => hij (congrArg Sigma.fst h)
      have hne_div : ∀ {a b : (xiphosOracleSpec toyAnonTypes).domain .H_div}, a.2 ≠ b.2 →
          (⟨.H_div, a⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨.H_div, b⟩ :=
        fun hab h => hab (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2))
      refine (stepN (i := .H_pk) rfl).trans ?_
      refine (congrArg _ (funext fun pkhStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_FO) rfl).trans ?_
      refine (congrArg _ (funext fun rStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ct) rfl).trans ?_
      refine (congrArg _ (funext fun cthStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ss) rfl).trans ?_
      refine (congrArg _ (funext fun ssStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_KDF) (by
        repeat rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rfl)).trans ?_
      refine (congrArg _ (funext fun kStar => ?_)).trans (PMF.bind_const _ _)
      simp only [show ({ epk := (), aeadCt := (kStar, true), ctX := false } :
            DecapQuery toyAnonTypes) ≠
          { epk := (), aeadCt := (kStar, false), ctX := false } from (by intro h; cases h),
        ↓reduceIte]
      refine (congrArg (PMF.map Prod.fst)
        (toy_runRandom_query_some (i := .H_ct) (r := cthStar) (by
          dsimp only [List.dlookup]
          rw [dite_eq_right (fun h => by cases h),
              dite_eq_right (fun h => by cases h), dite_eq_left rfl]))).trans ?_
      refine (congrArg (PMF.map Prod.fst)
        (toy_runRandom_query_some (i := .H_ss) (r := ssStar) (by
          rw [toy_dlookup_cons_ne (hne_id (by decide)), toy_dlookup_cons_eq]))).trans ?_
      refine (stepN (i := .H_fb) (by
        repeat rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rfl)).trans ?_
      refine (congrArg _ (funext fun dummyMs => ?_)).trans (PMF.bind_const _ _)
      refine (congrArg (PMF.map Prod.fst)
        (toy_runRandom_query_some (i := .H_KDF) (r := kStar) (by
          rw [toy_dlookup_cons_ne (hne_id (by decide)), toy_dlookup_cons_eq]))).trans ?_
      have hfinish (o : Option toyAnonTypes.Plaintext) (ho : o = some false) :
          PMF.map Prod.fst
            ((MultiOracleComp.query (spec := xiphosOracleSpec toyAnonTypes) .H_div
                ((match o with
                  | some _ => (w0.2.1, false)
                  | none => (dummyMs, false)).1,
                 (match o with
                  | some _ => (w0.2.1, false)
                  | none => (dummyMs, false)).2)
                fun r =>
                MultiOracleComp.query .H_pk (r, r ^^ w0.1) fun r =>
                MultiOracleComp.query .H_FO ((), r) fun _ =>
                (match o with
                  | none => MultiOracleComp.pure U12Outcome.botStage1
                  | some _ =>
                    if false = false then MultiOracleComp.pure (U12Outcome.note ())
                    else MultiOracleComp.pure U12Outcome.botStage1).bind fun out =>
                  MultiOracleComp.pure (out == U12Outcome.botStage1)).runRandom
              [⟨⟨.H_fb, (w0.2.2, cthStar)⟩, dummyMs⟩,
               ⟨⟨.H_KDF, (false, (), ssStar)⟩, kStar⟩,
               ⟨⟨.H_ss, (PUnit.unit, cthStar)⟩, ssStar⟩,
               ⟨⟨.H_ct, false⟩, cthStar⟩,
               ⟨⟨.H_FO, (PUnit.unit, pkhStar)⟩, rStar⟩,
               ⟨⟨.H_pk, ((Fin.snoc Fin.elim0 r0 : Fin 1 → Bool) 0,
                 id ((Fin.snoc Fin.elim0 r0 : Fin 1 → Bool) 0) ^^ w0.1)⟩, pkhStar⟩,
               ⟨⟨.H_div, (w1.2.1, true)⟩, r1⟩,
               ⟨⟨.H_div, (w0.2.1, false)⟩, r0⟩]) = PMF.pure false := by
        subst ho
        rw [ite_eq_left (rfl : (false : Bool) = false)]
        dsimp only
        refine (congrArg (PMF.map Prod.fst)
          (toy_runRandom_query_some (i := .H_div) (r := r0) (by
            dsimp only [List.dlookup]
            iterate 6 rw [dite_eq_right (fun h => by cases h)]
            split_ifs with h1 h2
            · exact absurd (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h1).2))
                Bool.false_ne_true.symm
            · rfl
            · exact absurd rfl h2))).trans ?_
        refine (congrArg (PMF.map Prod.fst)
          (toy_runRandom_query_some (i := .H_pk) (r := pkhStar) (by
            dsimp only [List.dlookup]
            iterate 5 rw [dite_eq_right (fun h => by cases h)]
            exact dite_eq_left rfl))).trans ?_
        refine (congrArg (PMF.map Prod.fst)
          (toy_runRandom_query_some (i := .H_FO) (r := rStar) (by
            dsimp only [List.dlookup]
            iterate 4 rw [dite_eq_right (fun h => by cases h)]
            exact dite_eq_left rfl))).trans ?_
        exact PMF.pure_bind _ _
      dsimp only [DecapQuery.aeadCt, TwoRecipientAnonView.challenge]
      convert hfinish (if kStar = kStar then some false else none) (ite_eq_left rfl) using 2
      split_ifs <;> first | rfl | contradiction
    have hdist : twoRecipientAnonGameDist cfg adv false = PMF.pure false := by
      dsimp only [twoRecipientAnonGameDist]
      exact (congrArg _ (funext fun w0 =>
        (congrArg _ (funext fun w1 =>
          (congrArg _ (funext fun mStar => hrun w0 w1 mStar)).trans
            (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
    rw [hdist]; simp
  have htrue : (2 : ℝ≥0∞)⁻¹ ≤ twoRecipientAnonGameDist cfg adv true true := by
    have hrun (w0 w1 : WalletSecrets toyAnonTypes) (mStar : Unit) :
        (((toDualGame0Comp cfg w0 w1 mStar true adv).runRandom []).map Prod.fst) true =
          (2 : ℝ≥0∞)⁻¹ := by
      cases mStar
      dsimp only [cfg, adv, toDualGame0Comp, mkToyAnonConfig, TwoRecipientAnonConfig.challengePt,
        compileDualGame0, decapU12Game0Comp, queryDivSeedsFin, Bind.bind, MultiOracleComp.bind]
      simp only [↓reduceIte]
      have stepN {i : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {k : (xiphosOracleSpec toyAnonTypes).range i →
            MultiOracleComp (xiphosOracleSpec toyAnonTypes) Bool}
          {log : (xiphosOracleSpec toyAnonTypes).Log} (h : log.dlookup ⟨i, t⟩ = none) :
          ((MultiOracleComp.query i t k).runRandom log).map Prod.fst =
            (uniform ((xiphosOracleSpec toyAnonTypes).range i)).bind fun r =>
              ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).map Prod.fst := by
        rw [toy_runRandom_query_none h, PMF.map_bind]
      have hne_id : ∀ {i j : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {u : (xiphosOracleSpec toyAnonTypes).domain j}, i ≠ j →
          (⟨i, t⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨j, u⟩ :=
        fun hij h => hij (congrArg Sigma.fst h)
      have hne_div : ∀ {a b : (xiphosOracleSpec toyAnonTypes).domain .H_div}, a.2 ≠ b.2 →
          (⟨.H_div, a⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨.H_div, b⟩ :=
        fun hab h => hab (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2))
      refine (congrArg (fun p : PMF Bool => p true) ?_).trans
        (show ((uniform Bool).bind fun kStar =>
            (uniform Bool).bind fun kEnc => PMF.pure (decide (kEnc ≠ kStar))) true =
            (2 : ℝ≥0∞)⁻¹ by
          simp only [PMF.bind_apply, PMF.pure_apply, uniform_apply, tsum_fintype,
            Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool]
          simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte,
            not_true_eq_false, decide_false, Bool.true_eq_false, mul_one, mul_zero, add_zero,
            zero_add]
          rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one])
      rw [stepN rfl]
      refine (congrArg _ (funext fun r0 => ?_)).trans (PMF.bind_const _ _)
      rw [stepN (i := .H_div) (by
        rw [toy_dlookup_cons_ne (hne_div Bool.false_ne_true.symm)]; rfl)]
      refine (congrArg _ (funext fun r1 => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_pk) rfl).trans ?_
      refine (congrArg _ (funext fun pkhStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_FO) rfl).trans ?_
      refine (congrArg _ (funext fun rStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ct) rfl).trans ?_
      refine (congrArg _ (funext fun cthStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ss) rfl).trans ?_
      refine (congrArg _ (funext fun ssStar => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_KDF) (by
        repeat rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rfl)).trans ?_
      refine congrArg _ (funext fun kStar => ?_)
      simp only [show ({ epk := (), aeadCt := (kStar, true), ctX := false } :
            DecapQuery toyAnonTypes) ≠
          { epk := (), aeadCt := (kStar, false), ctX := false } from (by intro h; cases h),
        ↓reduceIte]
      refine (congrArg (PMF.map Prod.fst)
        (toy_runRandom_query_some (i := .H_ct) (r := cthStar) (by
          dsimp only [List.dlookup]
          rw [dite_eq_right (fun h => by cases h),
              dite_eq_right (fun h => by cases h), dite_eq_left rfl]))).trans ?_
      refine (congrArg (PMF.map Prod.fst)
        (toy_runRandom_query_some (i := .H_ss) (r := ssStar) (by
          rw [toy_dlookup_cons_ne (hne_id (by decide)), toy_dlookup_cons_eq]))).trans ?_
      refine (stepN (i := .H_fb) (by
        repeat rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rfl)).trans ?_
      refine (congrArg _ (funext fun dummyMs => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_KDF) (by
        rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rw [toy_dlookup_cons_ne (fun h => Bool.false_ne_true
          (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h).2)))]
        repeat rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rfl)).trans ?_
      refine congrArg _ (funext fun kEnc => ?_)
      have hconst_q : ∀ {i : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {k : (xiphosOracleSpec toyAnonTypes).range i →
            MultiOracleComp (xiphosOracleSpec toyAnonTypes) Bool}
          {log : (xiphosOracleSpec toyAnonTypes).Log} {res : Bool},
          (∀ r l, ((k r).runRandom l).map Prod.fst = PMF.pure res) →
          ((MultiOracleComp.query i t k).runRandom log).map Prod.fst = PMF.pure res := by
        intro i t k log res hk
        cases hd : log.dlookup ⟨i, t⟩ with
        | none =>
          rw [toy_runRandom_query_none hd, PMF.map_bind]
          exact (congrArg _ (funext fun r => hk r _)).trans (PMF.bind_const _ _)
        | some r =>
          rw [toy_runRandom_query_some hd]; exact hk r log
      have hfin (o : Option toyAnonTypes.Plaintext) (b : Bool)
          (ho : o = if b then some false else none) :
          PMF.map Prod.fst
            ((MultiOracleComp.query (spec := xiphosOracleSpec toyAnonTypes) .H_div
                ((match o with
                  | some _ => (w0.2.1, false)
                  | none => (dummyMs, false)).1,
                 (match o with
                  | some _ => (w0.2.1, false)
                  | none => (dummyMs, false)).2)
                fun r =>
                MultiOracleComp.query .H_pk (r, r ^^ w0.1) fun r =>
                MultiOracleComp.query .H_FO ((), r) fun _ =>
                (match o with
                  | none => MultiOracleComp.pure U12Outcome.botStage1
                  | some _ =>
                    if false = false then MultiOracleComp.pure (U12Outcome.note ())
                    else MultiOracleComp.pure U12Outcome.botStage1).bind fun out =>
                  MultiOracleComp.pure (out == U12Outcome.botStage1)).runRandom
              [⟨⟨.H_KDF, (false, (), ssStar)⟩, kEnc⟩,
               ⟨⟨.H_fb, (w0.2.2, cthStar)⟩, dummyMs⟩,
               ⟨⟨.H_KDF, (true, (), ssStar)⟩, kStar⟩,
               ⟨⟨.H_ss, (PUnit.unit, cthStar)⟩, ssStar⟩,
               ⟨⟨.H_ct, false⟩, cthStar⟩,
               ⟨⟨.H_FO, (PUnit.unit, pkhStar)⟩, rStar⟩,
               ⟨⟨.H_pk, ((Fin.snoc Fin.elim0 r1 : Fin 1 → Bool) 0,
                 id ((Fin.snoc Fin.elim0 r1 : Fin 1 → Bool) 0) ^^ w1.1)⟩, pkhStar⟩,
               ⟨⟨.H_div, (w1.2.1, true)⟩, r1⟩,
               ⟨⟨.H_div, (w0.2.1, false)⟩, r0⟩]) = PMF.pure (!b) := by
        subst ho
        cases b
        · exact hconst_q fun _ _ => hconst_q fun _ _ => hconst_q fun _ _ => PMF.pure_bind _ _
        · rw [ite_eq_left (rfl : (false : Bool) = false)]
          exact hconst_q fun _ _ => hconst_q fun _ _ => hconst_q fun _ _ => PMF.pure_bind _ _
      by_cases hk : kEnc = kStar
      · dsimp only [DecapQuery.aeadCt, TwoRecipientAnonView.challenge]
        have hd : decide (kEnc ≠ kStar) = !true := by simp [hk]
        refine Eq.trans ?_ (congrArg PMF.pure hd.symm)
        convert hfin (if kEnc = kStar then some false else none) true
          (by split_ifs <;> first | rfl | contradiction) using 2
        split_ifs <;> first | rfl | contradiction
      · dsimp only [DecapQuery.aeadCt, TwoRecipientAnonView.challenge]
        have hd : decide (kEnc ≠ kStar) = !false := by simp [hk]
        refine Eq.trans ?_ (congrArg PMF.pure hd.symm)
        convert hfin (if kEnc = kStar then some false else none) false
          (by split_ifs <;> first | rfl | contradiction) using 2
        split_ifs <;> first | rfl | contradiction
    dsimp only [twoRecipientAnonGameDist]
    simp only [PMF.bind_apply]
    refine le_of_eq ?_
    symm
    calc (∑' w0, walletSecretsDist cfg.pke.keyCfg.secretDist w0 *
            ∑' w1, walletSecretsDist cfg.pke.keyCfg.secretDist w1 *
              ∑' mStar, uniform Unit mStar *
                (((toDualGame0Comp cfg w0 w1 mStar true adv).runRandom []).map Prod.fst) true)
        = ∑' w0, walletSecretsDist cfg.pke.keyCfg.secretDist w0 *
            ∑' w1, walletSecretsDist cfg.pke.keyCfg.secretDist w1 *
              ∑' mStar, uniform Unit mStar * (2 : ℝ≥0∞)⁻¹ := by
                simp_rw [hrun]
      _ = (2 : ℝ≥0∞)⁻¹ := by
                simp_rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  unfold twoRecipientAnonAdvantage pmfDist
  refine le_trans ?_ (le_max_right _ _)
  rw [hfalse, tsub_zero]
  exact htrue

/-- **Schematic helper (exposed `ivkC0, ivkC1` with leaked `ss_X*`).** Standalone Boolean lemma
(outside `twoRecipientAnonGameDist`, with no game, adversary, or probability bound): assuming
`hcorr0` and `hrej1` directly, the trial-decryption expression evaluates to `false` on `pt0`
and `true` on `pt1`. -/
theorem leaked_ss_and_ivk_breaks_two_recipient_anon
    {T : XiphosTypes} (alg : XiphosAlg T) (O : (xiphosOracleSpec T).Tables)
    (ivkC0 ivkC1 : T.ClassicalIvk) (epkStar : T.Epk) (ssStar : T.SharedSecret)
    (pt0 pt1 : T.Plaintext)
    (hcorr0 : (alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC0 epkStar, epkStar, ssStar))
      (alg.aeadEncrypt (O .H_KDF (alg.kaAgree ivkC0 epkStar, epkStar, ssStar)) pt0)).isSome = true)
    (hrej1 : (alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC0 epkStar, epkStar, ssStar))
      (alg.aeadEncrypt (O .H_KDF (alg.kaAgree ivkC1 epkStar, epkStar, ssStar)) pt1)).isSome =
      false) :
    let trial (c : T.AeadCt) : Bool :=
      !(alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC0 epkStar, epkStar, ssStar)) c).isSome
    trial (alg.aeadEncrypt (O .H_KDF (alg.kaAgree ivkC0 epkStar, epkStar, ssStar)) pt0) = false ∧
    trial (alg.aeadEncrypt (O .H_KDF (alg.kaAgree ivkC1 epkStar, epkStar, ssStar)) pt1) = true := by
  simp [hcorr0, hrej1]

/-- **Schematic helper (distinct fixed `epk` values).** Standalone `pmfDist` identity (outside
`twoRecipientAnonGameDist`): comparing two fixed unequal values `epk0 ≠ epk1` against `epk0`
gives distance `1`. Does not apply directly to randomized `epk = [esk] DiversifyHash(d)` with
fresh uniform `esk`, whose marginals coincide for `d0` and `d1` (see the module docstring). -/
theorem distinct_epk_breaks_two_recipient_anon {Epk : Type*} [DecidableEq Epk]
    (epk0 epk1 : Epk) (hne : epk0 ≠ epk1) :
    pmfDist (PMF.pure (decide (epk0 ≠ epk0))) (PMF.pure (decide (epk1 ≠ epk0))) = 1 := by
  simp [pmfDist, hne.symm]

/-- Concrete inhabited non-vacuity configuration with distinct diversifiers, distinct `ivkC0 ≠
ivkC1`, distinct plaintexts `pt0 ≠ pt1`, and key-revealing AEAD `aeadEncrypt k pt = (xor k pt, k)`
(violating AEAD IND-CPA, proving the game distinguishes recipients). -/
noncomputable def witnessAnonConfig :
    TwoRecipientAnonConfig toyAnonTypes Unit Bool Bool Unit Bool Bool 1 :=
  mkToyAnonConfig (fun k pt => (xor k pt, k))
    (fun k c => if k = c.2 then some (xor k c.1) else none) false true id

/-- Non-vacuity: `TwoRecipientAnonConfig` is inhabited by `witnessAnonConfig`. -/
theorem witnessAnonConfig_inhabited :
    Nonempty (TwoRecipientAnonConfig toyAnonTypes Unit Bool Bool Unit Bool Bool 1) :=
  ⟨witnessAnonConfig⟩

/-- Non-vacuity: the two recipients have distinct diversifiers and classical viewing keys. -/
theorem witnessAnon_keys_differ :
    witnessAnonConfig.diversifiers0 ≠ witnessAnonConfig.diversifiers1 ∧
    witnessAnonConfig.ivkC0 ≠ witnessAnonConfig.ivkC1 := by
  constructor
  · intro h; have := congrFun h 0; cases this
  · change false ≠ true; decide

/-- Non-vacuity: `witnessAnonConfig` genuinely distinguishes `b = false` from `b = true` with
advantage `1` (adversary recovers `pt_b = xor c.2 c.1` from `challenge.aeadCt`). -/
theorem witnessAnon_distinguishes_recipients :
    let adv : TwoRecipientAnonAdversary toyAnonTypes 1 :=
      { run := fun view => .pure (xor view.challenge.aeadCt.2 view.challenge.aeadCt.1)
        qRO := fun _ => 0
        qD0 := 0
        qD1 := 0
        queryBound := fun _ => .pure _ _ _ _ }
    twoRecipientAnonAdvantage witnessAnonConfig adv = 1 := by
  intro adv
  have hfalse : twoRecipientAnonGameDist witnessAnonConfig adv false = PMF.pure false := by
    have hrun (w0 w1 : WalletSecrets toyAnonTypes) (mStar : Unit) :
        ((toDualGame0Comp witnessAnonConfig w0 w1 mStar false adv).runRandom []).map Prod.fst =
          PMF.pure false := by
      dsimp only [adv, toDualGame0Comp, witnessAnonConfig, mkToyAnonConfig,
        TwoRecipientAnonConfig.challengePt, compileDualGame0, queryDivSeedsFin,
        Bind.bind, MultiOracleComp.bind]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have stepN {i : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {k : (xiphosOracleSpec toyAnonTypes).range i →
            MultiOracleComp (xiphosOracleSpec toyAnonTypes) Bool}
          {log : (xiphosOracleSpec toyAnonTypes).Log} (h : log.dlookup ⟨i, t⟩ = none) :
          ((MultiOracleComp.query i t k).runRandom log).map Prod.fst =
            (uniform ((xiphosOracleSpec toyAnonTypes).range i)).bind fun r =>
              ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).map Prod.fst := by
        rw [toy_runRandom_query_none h, PMF.map_bind]
      have hne_id : ∀ {i j : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {u : (xiphosOracleSpec toyAnonTypes).domain j}, i ≠ j →
          (⟨i, t⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨j, u⟩ :=
        fun hij h => hij (congrArg Sigma.fst h)
      have hne_div : ∀ {a b : (xiphosOracleSpec toyAnonTypes).domain .H_div}, a.2 ≠ b.2 →
          (⟨.H_div, a⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨.H_div, b⟩ :=
        fun hab h => hab (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2))
      rw [stepN rfl]
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      rw [stepN (i := .H_div) (by
        rw [toy_dlookup_cons_ne (hne_div Bool.false_ne_true.symm)]; rfl)]
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_pk) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_FO) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ct) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ss) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_KDF) (by
        repeat rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rfl)).trans ?_
      refine (congrArg _ (funext fun k => ?_)).trans (PMF.bind_const _ _)
      simp [MultiOracleComp.runRandom, PMF.map, PMF.pure_bind]
      cases k <;> rfl
    dsimp only [twoRecipientAnonGameDist]
    exact (congrArg _ (funext fun w0 =>
      (congrArg _ (funext fun w1 =>
        (congrArg _ (funext fun mStar => hrun w0 w1 mStar)).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  have htrue : twoRecipientAnonGameDist witnessAnonConfig adv true = PMF.pure true := by
    have hrun (w0 w1 : WalletSecrets toyAnonTypes) (mStar : Unit) :
        ((toDualGame0Comp witnessAnonConfig w0 w1 mStar true adv).runRandom []).map Prod.fst =
          PMF.pure true := by
      dsimp only [adv, toDualGame0Comp, witnessAnonConfig, mkToyAnonConfig,
        TwoRecipientAnonConfig.challengePt, compileDualGame0, queryDivSeedsFin,
        Bind.bind, MultiOracleComp.bind]
      simp only [↓reduceIte]
      have stepN {i : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {k : (xiphosOracleSpec toyAnonTypes).range i →
            MultiOracleComp (xiphosOracleSpec toyAnonTypes) Bool}
          {log : (xiphosOracleSpec toyAnonTypes).Log} (h : log.dlookup ⟨i, t⟩ = none) :
          ((MultiOracleComp.query i t k).runRandom log).map Prod.fst =
            (uniform ((xiphosOracleSpec toyAnonTypes).range i)).bind fun r =>
              ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).map Prod.fst := by
        rw [toy_runRandom_query_none h, PMF.map_bind]
      have hne_id : ∀ {i j : XiphosOracleId} {t : (xiphosOracleSpec toyAnonTypes).domain i}
          {u : (xiphosOracleSpec toyAnonTypes).domain j}, i ≠ j →
          (⟨i, t⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨j, u⟩ :=
        fun hij h => hij (congrArg Sigma.fst h)
      have hne_div : ∀ {a b : (xiphosOracleSpec toyAnonTypes).domain .H_div}, a.2 ≠ b.2 →
          (⟨.H_div, a⟩ : (xiphosOracleSpec toyAnonTypes).Query) ≠ ⟨.H_div, b⟩ :=
        fun hab h => hab (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2))
      rw [stepN rfl]
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      rw [stepN (i := .H_div) (by
        rw [toy_dlookup_cons_ne (hne_div Bool.false_ne_true.symm)]; rfl)]
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_pk) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_FO) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ct) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_ss) rfl).trans ?_
      refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
      refine (stepN (i := .H_KDF) (by
        repeat rw [toy_dlookup_cons_ne (hne_id (by decide))]
        rfl)).trans ?_
      refine (congrArg _ (funext fun k => ?_)).trans (PMF.bind_const _ _)
      simp [MultiOracleComp.runRandom, PMF.map, PMF.pure_bind]
      cases k <;> rfl
    dsimp only [twoRecipientAnonGameDist]
    exact (congrArg _ (funext fun w0 =>
      (congrArg _ (funext fun w1 =>
        (congrArg _ (funext fun mStar => hrun w0 w1 mStar)).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  unfold twoRecipientAnonAdvantage pmfDist
  rw [hfalse, htrue]
  simp

/-- Fixed-plaintext variant of `witnessAnonConfig` (`pt0 = pt1 = false`, distinct `ivkC0 ≠ ivkC1`,
distinct diversifiers) instantiating `two_recipient_anon_fixed_pt_prob_le` non-vacuously. -/
noncomputable def witnessAnonFixedPtConfig :
    TwoRecipientAnonConfig toyAnonTypes Unit Bool Bool Unit Bool Bool 1 :=
  mkToyAnonConfig (fun k pt => (xor k pt, k))
    (fun k c => if k = c.2 then some (xor k c.1) else none) false false id

/-- Non-vacuity: `two_recipient_anon_fixed_pt_prob_le` applies directly to
`witnessAnonFixedPtConfig` with all hypotheses explicitly discharged. -/
theorem witnessAnonFixedPt_bound_applies (B : TwoRecipientAnonAdversary toyAnonTypes 1) :
    twoRecipientAnonAdvantage witnessAnonFixedPtConfig B ≤
      anonSideBound witnessAnonFixedPtConfig 0 0 1 1 B +
      anonSideBound witnessAnonFixedPtConfig.swap 0 0 1 1 B.swap := by
  refine two_recipient_anon_fixed_pt_prob_le witnessAnonFixedPtConfig rfl ?_ ?_ ?_ ?_ B
  · simp [pkeMaxKeyDfr, pkeKeyDfr, witnessAnonFixedPtConfig, mkToyAnonConfig, toyAnonTypes]
    have hempty : (uniform Unit).toOuterMeasure ∅ = 0 := by rw [PMF.toOuterMeasure_apply]; simp
    exact ⟨Or.inr fun _ => Or.inr hempty, Or.inr fun _ => Or.inr hempty⟩
  · simp [pkeMaxKeyDfr, pkeKeyDfr, witnessAnonFixedPtConfig, mkToyAnonConfig, toyAnonTypes]
    have hempty : (uniform Unit).toOuterMeasure ∅ = 0 := by rw [PMF.toOuterMeasure_apply]; simp
    exact ⟨Or.inr fun _ => Or.inr hempty, Or.inr fun _ => Or.inr hempty⟩
  · intro _ _ _; exact pmf_toOuterMeasure_le_one _ _
  · intro _; exact pmf_toOuterMeasure_le_one _ _

end BlockersAndWitness

end Xiphos.Security
