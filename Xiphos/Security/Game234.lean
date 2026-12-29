module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model
public import Xiphos.Security.MLWR

@[expose] public section

/-!
# Games 2 → 3 → 4: ROM decoupling, one-shot MLWR, and AEAD IND-CPA

Post-simulator game hops for `M`-diversifier Xiphos + hybrid note encryption after Game 1 → 2
replaces `O_Dec^{U12}` with a secret-free simulator:

* `Game23Break`, `Game23KdfBreak`, and computable extractors (`game23Extractor`,
  `game23KdfExtractor`, `game23ExtractMessages`, `game23ExtractKdfSeeds`).
* `game23_hop_prob_le` (ROM decoupling of `r*`, `ss*`, `k*`), `game34_hop_prob_le` (one-shot
  `M`-block + `1`-block MLWR), `game4_aead_indCpa_prob_le` (AEAD IND-CPA), and combined bounds
  `game24_combined_prob_le`, `game24_indCpa_tight_prob_le`, `game24_guess_prob_le`.

Residual assumptions: Multi-Sample Decision-MLWR and one-time AEAD IND-CPA in the classical ROM.
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle
open scoped ENNReal

/-! ## Computable fixed-table disagreement and Game 2 → 3 extractors -/

/-- A witness that two oracle tables disagree on a query actually made during a fixed-table run
of a computation. Non-fabricable standalone because `mem` requires membership in `queries` and
`ne` requires genuine disagreement at that point. -/
structure TableDisagreement {ι : Type*} {spec : OracleSpec ι}
    (O₁ O₂ : spec.Tables) (queries : List spec.Query) where
  /-- The query at which the two tables differ. -/
  q : spec.Query
  /-- The query occurred in the fixed-table run against `O₁`. -/
  mem : q ∈ queries
  /-- The two tables return different answers at `q`. -/
  ne : O₁ q.1 q.2 ≠ O₂ q.1 q.2

/-- Computably extract the first query in `A.queries O₁` at which `O₁` and `O₂` disagree, given
that `A.runTables O₁ ≠ A.runTables O₂`. -/
def extractDisagreementQuery {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    [∀ i, DecidableEq (spec.range i)]
    (A : MultiOracleComp spec α) (O₁ O₂ : spec.Tables)
    (hne : A.runTables O₁ ≠ A.runTables O₂) :
    TableDisagreement O₁ O₂ (A.queries O₁) :=
  match A with
  | .pure _ => absurd rfl hne
  | .query i t k =>
    if h : O₁ i t = O₂ i t then
      let sub := extractDisagreementQuery (k (O₁ i t)) O₁ O₂ (by
        simp only [MultiOracleComp.runTables] at hne
        rwa [← h] at hne)
      { q := sub.q, mem := List.mem_cons_of_mem _ sub.mem, ne := sub.ne }
    else
      { q := ⟨i, t⟩, mem := List.mem_cons_self, ne := h }

instance (T : XiphosTypes) (i : XiphosOracleId) :
    DecidableEq ((xiphosOracleSpec T).range i) := by
  cases i <;> dsimp only [xiphosOracleSpec] <;> exact inferInstance

/-- Reprogram `O` at the two challenge-message oracle inputs `H_FO(m*, pkh*) ↦ r*` and
`H_ss(m*, cth*) ↦ ss*`, leaving all other points unchanged. -/
def reprogramMsg {T : XiphosTypes} (O : (xiphosOracleSpec T).Tables)
    (mStar : T.Msg) (pkhStar : T.PkHash) (cthStar : T.CtHash)
    (rStar : T.FoRand) (ssStar : T.SharedSecret) : (xiphosOracleSpec T).Tables
  | .H_FO, (m, pkh) => if m = mStar ∧ pkh = pkhStar then rStar else O .H_FO (m, pkh)
  | .H_ss, (m, cth) => if m = mStar ∧ cth = cthStar then ssStar else O .H_ss (m, cth)
  | .H_div, x => O .H_div x
  | .H_ct, x => O .H_ct x
  | .H_fb, x => O .H_fb x
  | .H_pk, x => O .H_pk x
  | .H_KDF, x => O .H_KDF x

/-- Reprogram `O` at the single challenge KDF input `H_KDF(ecdhSS*, epk*, ss*) ↦ k*`, leaving
all other points unchanged. -/
def reprogramKdf {T : XiphosTypes} (O : (xiphosOracleSpec T).Tables)
    (ecdhSS : T.ClassicalSS) (epk : T.Epk) (ssStar : T.SharedSecret) (kStar : T.AeadKey) :
    (xiphosOracleSpec T).Tables
  | .H_KDF, (ec, ep, ss) =>
    if ec = ecdhSS ∧ ep = epk ∧ ss = ssStar then kStar else O .H_KDF (ec, ep, ss)
  | .H_div, x => O .H_div x
  | .H_ct, x => O .H_ct x
  | .H_ss, x => O .H_ss x
  | .H_fb, x => O .H_fb x
  | .H_pk, x => O .H_pk x
  | .H_FO, x => O .H_FO x

/-- Non-fabricable Game 2 → Game 3 message-hit break: the run's query list contains a query to
either `H_FO` at `(m*, pkh*)` or `H_ss` at `(m*, cth*)`. -/
structure Game23Break (T : XiphosTypes) (mStar : T.Msg) (pkhStar : T.PkHash)
    (cthStar : T.CtHash) (queries : List (xiphosOracleSpec T).Query) where
  /-- The oracle on which `m*` was queried (`.H_FO` or `.H_ss`). -/
  oracle : XiphosOracleId
  /-- The extracted message carried by the query. -/
  msg : T.Msg
  /-- The extracted message equals the challenge message `m*`. -/
  eq : msg = mStar
  /-- Proof that the exact challenge-message query appears in `queries`. -/
  hit : (oracle = .H_FO ∧ ⟨.H_FO, (msg, pkhStar)⟩ ∈ queries) ∨
        (oracle = .H_ss ∧ ⟨.H_ss, (msg, cthStar)⟩ ∈ queries)

/-- Non-fabricable Game 2 → Game 3 KDF-hit break: the run's query list contains the exact
`H_KDF` query carrying the decoupled shared secret `ss*`. -/
structure Game23KdfBreak (T : XiphosTypes) (ecdhSS : T.ClassicalSS) (epk : T.Epk)
    (ssStar : T.SharedSecret) (queries : List (xiphosOracleSpec T).Query) where
  /-- The extracted shared secret carried by the `H_KDF` query. -/
  ss : T.SharedSecret
  /-- The extracted shared secret equals the challenge shared secret `ss*`. -/
  eq : ss = ssStar
  /-- Proof that `⟨.H_KDF, (ecdhSS, epk, ss)⟩` appears in `queries`. -/
  mem : ⟨.H_KDF, (ecdhSS, epk, ss)⟩ ∈ queries

/-- **Computable Game 2 → 3 message-query extractor.** Extracts a `Game23Break` when a
fixed-table run distinguishes `O` from `reprogramMsg O mStar pkhStar cthStar rStar ssStar`. -/
def game23Extractor {T : XiphosTypes} {α : Type*}
    (A : MultiOracleComp (xiphosOracleSpec T) α) (O : (xiphosOracleSpec T).Tables)
    (mStar : T.Msg) (pkhStar : T.PkHash) (cthStar : T.CtHash)
    (rStar : T.FoRand) (ssStar : T.SharedSecret)
    (hne : A.runTables O ≠ A.runTables (reprogramMsg O mStar pkhStar cthStar rStar ssStar)) :
    Game23Break T mStar pkhStar cthStar (A.queries O) :=
  let d := extractDisagreementQuery A O (reprogramMsg O mStar pkhStar cthStar rStar ssStar) hne
  match hq : d.q with
  | ⟨.H_FO, (m, pkh)⟩ =>
    if hx : m = mStar ∧ pkh = pkhStar then
      ⟨.H_FO, m, hx.1, Or.inl ⟨rfl, by rw [← hx.2, ← hq]; exact d.mem⟩⟩
    else False.elim (d.ne (by rw [hq]; simp [reprogramMsg, hx]))
  | ⟨.H_ss, (m, cth)⟩ =>
    if hx : m = mStar ∧ cth = cthStar then
      ⟨.H_ss, m, hx.1, Or.inr ⟨rfl, by rw [← hx.2, ← hq]; exact d.mem⟩⟩
    else False.elim (d.ne (by rw [hq]; simp [reprogramMsg, hx]))
  | ⟨.H_div, _⟩ | ⟨.H_ct, _⟩ | ⟨.H_fb, _⟩ | ⟨.H_pk, _⟩ | ⟨.H_KDF, _⟩ =>
    False.elim (d.ne (by rw [hq]; rfl))

/-- **Computable Game 2 → 3 KDF-query extractor.** Extracts a `Game23KdfBreak` when a
fixed-table run distinguishes `O` from `reprogramKdf O ecdhSS epk ssStar kStar`. -/
def game23KdfExtractor {T : XiphosTypes} {α : Type*}
    (A : MultiOracleComp (xiphosOracleSpec T) α) (O : (xiphosOracleSpec T).Tables)
    (ecdhSS : T.ClassicalSS) (epk : T.Epk) (ssStar : T.SharedSecret) (kStar : T.AeadKey)
    (hne : A.runTables O ≠ A.runTables (reprogramKdf O ecdhSS epk ssStar kStar)) :
    Game23KdfBreak T ecdhSS epk ssStar (A.queries O) :=
  let d := extractDisagreementQuery A O (reprogramKdf O ecdhSS epk ssStar kStar) hne
  match hq : d.q with
  | ⟨.H_KDF, (ec, ep, ss)⟩ =>
    if hx : ec = ecdhSS ∧ ep = epk ∧ ss = ssStar then
      ⟨ss, hx.2.2, by rw [← hx.1, ← hx.2.1, ← hq]; exact d.mem⟩
    else False.elim (d.ne (by rw [hq]; simp [reprogramKdf, hx]))
  | ⟨.H_div, _⟩ | ⟨.H_ct, _⟩ | ⟨.H_ss, _⟩ | ⟨.H_fb, _⟩ | ⟨.H_pk, _⟩ | ⟨.H_FO, _⟩ =>
    False.elim (d.ne (by rw [hq]; rfl))

/-- Computably extract every candidate message `m : T.Msg` queried to `H_FO` or `H_ss` from a
list of random-oracle queries. -/
def game23ExtractMessages {T : XiphosTypes}
    (queries : List (xiphosOracleSpec T).Query) : List T.Msg :=
  queries.filterMap fun
    | ⟨.H_FO, (m, _)⟩ => some m
    | ⟨.H_ss, (m, _)⟩ => some m
    | _ => none

/-- Computably extract every candidate shared secret `ss : T.SharedSecret` queried to `H_KDF`
from a list of random-oracle queries. -/
def game23ExtractKdfSeeds {T : XiphosTypes}
    (queries : List (xiphosOracleSpec T).Query) : List T.SharedSecret :=
  queries.filterMap fun
    | ⟨.H_KDF, (_, _, ss)⟩ => some ss
    | _ => none

/-- The number of candidate messages extracted from `log.keys` is at most
`log.count .H_FO + log.count .H_ss`. -/
theorem game23ExtractMessages_length_le {T : XiphosTypes}
    (log : (xiphosOracleSpec T).Log) :
    (game23ExtractMessages log.keys).length ≤ log.count .H_FO + log.count .H_ss := by
  induction log with
  | nil => simp [game23ExtractMessages, OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨i, t⟩, r⟩ := e
    cases i <;> (try rcases t with ⟨_, _⟩) <;>
      simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons, List.length_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, decide_true,
        ↓reduceIte] at ih ⊢ <;> omega

/-- The number of candidate shared secrets extracted from `log.keys` is at most
`log.count .H_KDF`. -/
theorem game23ExtractKdfSeeds_length_le {T : XiphosTypes}
    (log : (xiphosOracleSpec T).Log) :
    (game23ExtractKdfSeeds log.keys).length ≤ log.count .H_KDF := by
  induction log with
  | nil => simp [game23ExtractKdfSeeds, OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨i, t⟩, r⟩ := e
    cases i <;> (try rcases t with ⟨_, _, _⟩) <;>
      simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons, List.length_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, decide_true,
        ↓reduceIte] at ih ⊢ <;> omega

/-! ## Reusable `runRandom` identical-until-bad and log-growth lemmas -/

section RunRandomLemmas

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- A run with budget `q` increases `log.count i` by at most `q i` on every support outcome. -/
theorem log_count_le_of_mem_support_runRandom {α : Type*} {A : MultiOracleComp spec α}
    {q : ι → ℕ} (hq : A.QueryBound q) {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) (i : ι) :
    log'.count i ≤ log.count i + q i :=
  runRandom_log_count_le hq h i

/-- **Identical-until-bad for `runRandom` (reprogramming bound).** Thin `pmfDist` corollary of
`runRandom_identical_until_bad_le` (`Model.lean`). -/
theorem runRandom_reprogram_dist_le (A : MultiOracleComp spec Bool)
    (S : Set spec.Query) (log₁ log₂ : spec.Log)
    (hagree : ∀ q, q ∉ S → log₁.dlookup q = log₂.dlookup q)
    (_hdisj : ∀ e ∈ log₂, e.1 ∉ S) :
    pmfDist ((A.runRandom log₁).map Prod.fst) ((A.runRandom log₂).map Prod.fst) ≤
      (A.runRandom log₂).toOuterMeasure {y | ∃ e ∈ y.2, e.1 ∈ S} := by
  have h := runRandom_identical_until_bad_le (A := A) (K := S) hagree ({true} : Set Bool)
  have hbad : (A.runRandom log₂).toOuterMeasure {y | ∃ x ∈ S, x ∈ y.2.keys} ≤
      (A.runRandom log₂).toOuterMeasure {y | ∃ e ∈ y.2, e.1 ∈ S} :=
    (A.runRandom log₂).toOuterMeasure.mono fun y ⟨x, hx, hm⟩ => by
      obtain ⟨r, hr⟩ := List.exists_of_mem_keys hm
      exact ⟨⟨x, r⟩, hr, hx⟩
  exact (pmfDist_le_of_outerMeasure' _ _ h.1 h.2).trans hbad

end RunRandomLemmas

/-! ## Bit-guessing vs left-or-right advantage helper -/

/-- For any two Boolean distributions `p0` (for `b = false`) and `p1` (for `b = true`), the
probability of guessing a uniform bit `b` is at most `2⁻¹ + 2⁻¹ * pmfDist p0 p1`. -/
theorem guessBit_le_half_add_half_pmfDist (p0 p1 : PMF Bool) :
    ((uniform Bool).bind fun b =>
      (if b then p1 else p0).map fun b' => decide (b' = b)) true ≤
      (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * pmfDist p0 p1 := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have htrue : (p1.map fun b' => decide (b' = true)) true = p1 true := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  have hfalse : (p0.map fun b' => decide (b' = false)) true = p0 false := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
  simp only [↓reduceIte, Bool.false_eq_true, htrue, hfalse, uniform_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  rw [← mul_add, ← mul_one_add]
  refine mul_le_mul_right ?_ _
  have hp0 : p0 true + p0 false = 1 := by
    have h := p0.tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at h
  calc p1 true + p0 false
      ≤ (p0 true + pmfDist p0 p1) + p0 false := by gcongr; exact le_add_pmfDist_symm p0 p1
    _ = (p0 true + p0 false) + pmfDist p0 p1 := by ac_rfl
    _ = 1 + pmfDist p0 p1 := by rw [hp0]

/-- Pointwise lifting of `pmfDist` through an outer `PMF.bind`: if `pmfDist (f a) (g a) ≤ c a`
for every `a`, then `pmfDist (μ.bind f) (μ.bind g) ≤ ∑' a, μ a * c a`. -/
theorem pmfDist_bind_le {α : Type*} (μ : PMF α) (f g : α → PMF Bool) (c : α → ℝ≥0∞)
    (h : ∀ a, pmfDist (f a) (g a) ≤ c a) :
    pmfDist (μ.bind f) (μ.bind g) ≤ ∑' a, μ a * c a :=
  pmfDist_bind_le' μ f g c fun a _ => h a

/-! ## Game 2, Game 2.5, Game 3, and Game 4 definitions -/

/-- Parameter bundle linking `XiphosTypes` / `XiphosAlg` (`Model.lean`) with the `M`-key MLWR
PKE scheme (`MLWR.lean`) for Games 2, 3, and 4. Uses deterministic XOF expanders `genMat : T.Seed → Matrix`
and `genSecret : T.FoRand → EncSecret` so `T.Seed` is decoupled from `Matrix` and `T.FoRand` from
`EncSecret` (matching Kopis's wire format `pk_d = (b_d, rho_d)` with zero `invGenMat` hypothesis). -/
structure Game234Config (T : XiphosTypes) (Secret EncSecret Matrix Sample CtU CtMask CtTag : Type)
    (M : ℕ) where
  /-- Deterministic Xiphos + hybrid note algorithms. -/
  alg : XiphosAlg T
  /-- `M`-key MLWR PKE scheme with decoupled `EncSecret` and `Matrix`. -/
  pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg
  /-- Deterministic XOF sampler expanding a matrix seed `rho : T.Seed` into `A ∈ Matrix`. -/
  genMat : T.Seed → Matrix
  /-- Deterministic XOF sampler expanding an FO randomness seed `r : T.FoRand` into `s' ∈ EncSecret`. -/
  genSecret : T.FoRand → EncSecret
  /-- Encode a seed-vector pair `(rho_j, b_j)` as a diversified public key `pk_j`. -/
  encodePk : T.Seed → Sample → T.Pk
  /-- Encode a raw PKE ciphertext `(u*, v*)` as a Xiphos ciphertext `ct_X`. -/
  encodeCt : CtU × CtTag → T.Ct
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- Challenge diversifier index `j*`. -/
  challengeIdx : Fin M
  /-- Classical incoming viewing key `ivk_c` (given to the adversary in `PublicView`). -/
  ivkC : T.ClassicalIvk
  /-- Challenge classical ephemeral public key `epk*`. -/
  epkStar : T.Epk
  /-- Challenge plaintext for `b = false`. -/
  pt0 : T.Plaintext
  /-- Challenge plaintext for `b = true`. -/
  pt1 : T.Plaintext

namespace Game234Config

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}

/-- Seed-indexed view of `cfg.pke` obtained by expanding each `T.Seed` via `cfg.genMat`. -/
def seededPke (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M) :
    MKeyPkeScheme Secret EncSecret T.Seed Sample CtU CtMask CtTag T.Msg :=
  cfg.pke.ofSeeded cfg.genMat

/-- Assemble the adversary's `PublicView T M` from `M` public keys, challenge `ct*_X`, and
challenge `C*_enc`. -/
def toPublicView (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag) (aeadCt : T.AeadCt) :
    PublicView T M where
  diversifiers := cfg.diversifiers
  pubKeys := fun j => cfg.encodePk (inst.1 j) (inst.2 j)
  ivkC := cfg.ivkC
  challenge := { epk := cfg.epkStar, aeadCt := aeadCt, ctX := cfg.encodeCt ctRaw }

/-- One-time AEAD scheme extracted from `cfg.alg.aeadEncrypt`. -/
def aeadScheme (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M) :
    AeadScheme T.AeadKey T.Plaintext T.AeadCt where
  enc := cfg.alg.aeadEncrypt

/-- Challenge plaintext selected by bit `b`. -/
def challengePt (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M) (b : Bool) :
    T.Plaintext :=
  if b then cfg.pt1 else cfg.pt0

/-- Classical ECDH shared secret for `epk*` and `ivk_c`. -/
def challengeEcdhSS (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M) :
    T.ClassicalSS :=
  cfg.alg.kaAgree cfg.ivkC cfg.epkStar

/-- Shared public initial oracle log recording `H_pk(pk*) = pkh*` and `H_ct(ct*_X) = cth*`. -/
def pubLog (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag)
    (pkhStar : T.PkHash) (cthStar : T.CtHash) : (xiphosOracleSpec T).Log :=
  [⟨⟨.H_pk, cfg.encodePk (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)⟩, pkhStar⟩,
   ⟨⟨.H_ct, cfg.encodeCt ctRaw⟩, cthStar⟩]

/-- Game 2.5 initial log: `pubLog` plus the `H_KDF` binding `(ecdhSS*, epk*, ss*) ↦ k*`, with
`H_FO` and `H_ss` already decoupled from `(m*, r*, ss*)`. -/
def game25Log (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag)
    (pkhStar : T.PkHash) (cthStar : T.CtHash) (ssStar : T.SharedSecret) (kStar : T.AeadKey) :
    (xiphosOracleSpec T).Log :=
  ⟨⟨.H_KDF, (cfg.challengeEcdhSS, cfg.epkStar, ssStar)⟩, kStar⟩ ::
    cfg.pubLog inst ctRaw pkhStar cthStar

/-- Game 2 initial log: `game25Log` plus the real challenge bindings
`H_FO(m*, pkh*) ↦ r*` and `H_ss(m*, cth*) ↦ ss*`. -/
def game2Log (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag)
    (pkhStar : T.PkHash) (cthStar : T.CtHash) (mStar : T.Msg) (rStar : T.FoRand)
    (ssStar : T.SharedSecret) (kStar : T.AeadKey) : (xiphosOracleSpec T).Log :=
  ⟨⟨.H_FO, (mStar, pkhStar)⟩, rStar⟩ ::
    ⟨⟨.H_ss, (mStar, cthStar)⟩, ssStar⟩ ::
      cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar

end Game234Config

/-- An adversary after Game 1 → Game 2: given `PublicView T M`, it executes a
`MultiOracleComp (xiphosOracleSpec T) Bool` within query budget `q`. -/
structure Game2Adversary (T : XiphosTypes) (M : ℕ) where
  /-- Computation producing the adversary's output bit from `PublicView T M`. -/
  run : PublicView T M → MultiOracleComp (xiphosOracleSpec T) Bool
  /-- Per-oracle query budget valid on every `PublicView T M`. -/
  q : XiphosOracleId → ℕ
  /-- Query budget certificate. -/
  queryBound : ∀ view, (run view).QueryBound q

section Games

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

/-- **Game 2** (fixed challenge bit `b`): real `M`-block seeded MLWR keys, real `ct*_X` using
`cfg.genSecret rStar` for uniform `rStar ← uniform T.FoRand`, and random oracles bound to
`H_FO(m*, pkh*) = r*`, `H_ss(m*, cth*) = ss*`, and `H_KDF(ecdhSS*, epk*, ss*) = k*`. -/
noncomputable def game2Dist (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      (uniform T.FoRand).bind fun rStar =>
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
          (cfg.genSecret rStar) mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.SharedSecret).bind fun ssStar =>
              (uniform T.AeadKey).bind fun kStar =>
                let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                let log := cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
                ((A.run view).runRandom log).map Prod.fst

/-- **Game 2.5** (intermediate): `H_FO(m*, pkh*)` and `H_ss(m*, cth*)` decoupled from
`(r*, ss*)`, while `H_KDF(ecdhSS*, epk*, ss*) = k*` remains bound. -/
noncomputable def game25Dist (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      (uniform T.FoRand).bind fun rStar =>
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
          (cfg.genSecret rStar) mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.SharedSecret).bind fun ssStar =>
              (uniform T.AeadKey).bind fun kStar =>
                let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                let log := cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar
                ((A.run view).runRandom log).map Prod.fst

/-- **Game 3** (fixed challenge bit `b`): `r*`, `ss*`, and `k*` are completely decoupled from
`H_FO`, `H_ss`, and `H_KDF`; `C*_enc` is encrypted under independent uniform `k*`, while keys
and `ct*_X` are still real seeded MLWR samples (with `s' = cfg.genSecret rStar`). -/
noncomputable def game3Dist (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      (uniform T.FoRand).bind fun rStar =>
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
          (cfg.genSecret rStar) mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- **Game 4** (fixed challenge bit `b`): all `M` diversified public keys AND `ct*_X` are
completely uniform (independent of `s`, `r*`, and `m*`), and `C*_enc` is encrypted under an
independent uniform key `k*`. -/
noncomputable def game4Dist (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrUniformDist T.Seed Sample M).bind fun inst =>
    (uniform CtU).bind fun u =>
      (uniform CtTag).bind fun v =>
        let ctRaw := (u, v)
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- Bit-guessing wrapper: sample a uniform challenge bit `b` and output `true` iff `game b`
outputs `b`. -/
noncomputable def guessBitGame (game : Bool → PMF Bool) : PMF Bool :=
  (uniform Bool).bind fun b =>
    (game b).map fun b' => decide (b' = b)

/-- `M`-key list-OW-CPA adversary built from `A` for the Game 2 → Game 2.5 hop: given `M`
public keys and challenge `ct*_X`, simulates Game 2.5 with a random `k*` and `ss*` and returns
all messages queried to `H_FO` or `H_ss`. -/
noncomputable def game23OwCpaAdversary
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    MKeyListOwCpaAdversary T.Seed Sample CtU CtTag T.Msg M where
  challengeIdx := cfg.challengeIdx
  guess := fun inst ctRaw =>
    (uniform T.PkHash).bind fun pkhStar =>
      (uniform T.CtHash).bind fun cthStar =>
        (uniform T.SharedSecret).bind fun ssStar =>
          (uniform T.AeadKey).bind fun kStar =>
            let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
            let log := cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar
            ((A.run view).runRandom log).map fun y => game23ExtractMessages y.2.keys
  maxGuesses := A.q .H_FO + A.q .H_ss
  guess_len_le := by
    intro inst ctRaw L hL
    obtain ⟨pkhStar, -, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hL
    obtain ⟨cthStar, -, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    obtain ⟨ssStar, -, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    obtain ⟨kStar, -, h4⟩ := (PMF.mem_support_bind_iff _ _ _).mp h3
    obtain ⟨⟨out, log'⟩, hsupp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h4
    set view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
    set log0 := cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar
    have hFO := log_count_le_of_mem_support_runRandom (A.queryBound view) hsupp .H_FO
    have hSS := log_count_le_of_mem_support_runRandom (A.queryBound view) hsupp .H_ss
    have h0FO : log0.count .H_FO = 0 := by
      simp [log0, Game234Config.game25Log, Game234Config.pubLog, OracleSpec.Log.count]
    have h0SS : log0.count .H_ss = 0 := by
      simp [log0, Game234Config.game25Log, Game234Config.pubLog, OracleSpec.Log.count]
    rw [h0FO, zero_add] at hFO
    rw [h0SS, zero_add] at hSS
    exact (game23ExtractMessages_length_le log').trans (Nat.add_le_add hFO hSS)

/-- XOF `genSecret` distinguisher for the Game 2 → Game 2.5 OW-CPA hop: tests whether the
ephemeral secret `s'` was expanded via `(uniform T.FoRand).map cfg.genSecret` or drawn from
`cfg.pke.encSecretDist`. -/
noncomputable def game23GenSecretDist
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : EncSecret → PMF Bool :=
  fun s' =>
    (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) s' mStar
        ((game23OwCpaAdversary cfg A b).guess inst ctRaw).map fun L => decide (mStar ∈ L)

/-! ## Game 2 → Game 3 theorem -/

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- **Game 2 → Game 3 (ROM decoupling of `r*`, `ss*`, `k*`, and `genSecret` XOF hop).** For each
bit `b`, decoupling `r*`, `ss*`, and `k*` changes the output distribution by at most the `M`-key
list-OW-CPA probability of `game23OwCpaAdversary`, the `genSecret` XOF distinguishing advantage
`samplerDistAdvantage`, plus `q_KDF / |SharedSecret|`. -/
theorem game23_hop_prob_le
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    pmfDist (game2Dist cfg A b) (game3Dist cfg A b) ≤
      (mKeyListOwCpaGame cfg.seededPke (game23OwCpaAdversary cfg A b)) true +
      samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A b) +
      (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
  have hreprog_hit {β : Type} [DecidableEq β] (comp : MultiOracleComp (xiphosOracleSpec T) Bool)
      (S : Set (xiphosOracleSpec T).Query) (log₁ log₂ : (xiphosOracleSpec T).Log)
      (x : β) (extract : List (xiphosOracleSpec T).Query → List β)
      (hagree : ∀ q, q ∉ S → log₁.dlookup q = log₂.dlookup q)
      (hdisj : ∀ e ∈ log₂, e.1 ∉ S)
      (hhit : ∀ e ∈ S, ∀ keys, e ∈ keys → x ∈ extract keys) :
      pmfDist ((comp.runRandom log₁).map Prod.fst) ((comp.runRandom log₂).map Prod.fst) ≤
        ((comp.runRandom log₂).map fun y => decide (x ∈ extract y.2.keys)) true := by
    refine (runRandom_reprogram_dist_le comp S log₁ log₂ hagree hdisj).trans ?_
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun y => ?_
    classical
    rw [Set.indicator_apply]
    split_ifs with hy hmem
    · exact le_rfl
    · obtain ⟨e, he, hS⟩ := hy
      exact absurd (by simp [hhit e.1 hS y.2.keys (List.mem_keys_of_mem he)]) hmem
    · exact zero_le
    · exact le_rfl
  have h2a_seeded :
      pmfDist (game2Dist cfg A b) (game25Dist cfg A b) ≤
        (((uniform T.FoRand).map cfg.genSecret).bind (game23GenSecretDist cfg A b)) true := by
    have hstep (inst : MLWRInstance T.Seed Sample M) (mStar : T.Msg) (rStar : T.FoRand)
        (pkhStar : T.PkHash) (cthStar : T.CtHash) (ssStar : T.SharedSecret) (kStar : T.AeadKey) :
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
          (cfg.genSecret rStar) mStar
        let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
        pmfDist
          (((A.run view).runRandom (cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar)).map Prod.fst)
          (((A.run view).runRandom (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map Prod.fst) ≤
          (((A.run view).runRandom (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map
            fun y => decide (mStar ∈ game23ExtractMessages y.2.keys)) true :=
      hreprog_hit _ {⟨.H_FO, (mStar, pkhStar)⟩, ⟨.H_ss, (mStar, cthStar)⟩} _ _ mStar
        game23ExtractMessages
        (fun q hq => by
          simp only [Game234Config.game2Log]
          rw [List.dlookup_cons_ne _ _ (fun h => hq (by simp [h])),
              List.dlookup_cons_ne _ _ (fun h => hq (by simp [h]))])
        (fun e he hS => by
          simp only [Game234Config.game25Log, Game234Config.pubLog, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> rcases hS with h | h <;> cases h)
        (fun e hS keys hm => List.mem_filterMap.mpr <| hS.elim
          (fun h => ⟨e, hm, by rw [h]⟩) (fun h => ⟨e, hm, by rw [h]⟩))
    have hRhsEq :
        (((uniform T.FoRand).map cfg.genSecret).bind (game23GenSecretDist cfg A b)) =
        (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
          (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
            let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
              (cfg.genSecret rStar) mStar
            ((game23OwCpaAdversary cfg A b).guess inst ctRaw).map fun L => decide (mStar ∈ L) := by
      simp only [game23GenSecretDist, PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm (uniform T.FoRand) (mlwrRealDist cfg.seededPke.keyCfg M)]
      exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
    rw [hRhsEq]
    unfold game2Dist game25Dist game23OwCpaAdversary
    refine (pmfDist_bind_le _ _ _ _ fun inst => pmfDist_bind_le _ _ _ _ fun mStar =>
      pmfDist_bind_le _ _ _ _ fun rStar => pmfDist_bind_le _ _ _ _ fun pkhStar =>
      pmfDist_bind_le _ _ _ _ fun cthStar => pmfDist_bind_le _ _ _ _ fun ssStar =>
      pmfDist_bind_le _ _ _ _ fun kStar => hstep inst mStar rStar pkhStar cthStar ssStar kStar
      ).trans (le_of_eq <| by simp only [PMF.bind_apply, PMF.map_bind, PMF.map_comp, Function.comp_def])
  have h2a_genSecret :
      (((uniform T.FoRand).map cfg.genSecret).bind (game23GenSecretDist cfg A b)) true ≤
        (mKeyListOwCpaGame cfg.seededPke (game23OwCpaAdversary cfg A b)) true +
        samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A b) := by
    have hTargetEq :
        cfg.pke.encSecretDist.bind (game23GenSecretDist cfg A b) =
        mKeyListOwCpaGame cfg.seededPke (game23OwCpaAdversary cfg A b) := by
      unfold mKeyListOwCpaGame game23GenSecretDist
      change cfg.pke.encSecretDist.bind (fun s' =>
        (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
          (uniform T.Msg).bind fun mStar =>
            ((game23OwCpaAdversary cfg A b).guess inst
              (cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) s' mStar)).map
              fun L => decide (mStar ∈ L)) =
        (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
          (uniform T.Msg).bind fun mStar =>
            cfg.pke.encSecretDist.bind fun s' =>
              ((game23OwCpaAdversary cfg A b).guess inst
                (cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) s' mStar)).map
                fun L => decide (mStar ∈ L)
      rw [PMF.bind_comm cfg.pke.encSecretDist (mlwrRealDist cfg.seededPke.keyCfg M)]
      exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
    simpa only [hTargetEq, samplerDistAdvantage] using
      le_add_pmfDist (((uniform T.FoRand).map cfg.genSecret).bind (game23GenSecretDist cfg A b))
        (cfg.pke.encSecretDist.bind (game23GenSecretDist cfg A b))
  have h2a := h2a_seeded.trans h2a_genSecret
  have h2b :
      pmfDist (game25Dist cfg A b) (game3Dist cfg A b) ≤
        (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
    have h25_comm :
        game25Dist cfg A b =
          (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
            (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
              let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
                (cfg.genSecret rStar) mStar
              (uniform T.PkHash).bind fun pkhStar => (uniform T.CtHash).bind fun cthStar =>
                (uniform T.AeadKey).bind fun kStar => (uniform T.SharedSecret).bind fun ssStar =>
                  ((A.run (cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)))).runRandom
                    (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map Prod.fst := by
      unfold game25Dist; simp_rw [PMF.bind_comm (uniform T.SharedSecret) (uniform T.AeadKey)]
    have h3_pad :
        game3Dist cfg A b =
          (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
            (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
              let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
                (cfg.genSecret rStar) mStar
              (uniform T.PkHash).bind fun pkhStar => (uniform T.CtHash).bind fun cthStar =>
                (uniform T.AeadKey).bind fun kStar => (uniform T.SharedSecret).bind fun _ =>
                  ((A.run (cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)))).runRandom
                    (cfg.pubLog inst ctRaw pkhStar cthStar)).map Prod.fst := by
      unfold game3Dist; simp_rw [PMF.bind_const (uniform T.SharedSecret)]
    have hstep (inst : MLWRInstance T.Seed Sample M) (mStar : T.Msg) (rStar : T.FoRand)
        (pkhStar : T.PkHash) (cthStar : T.CtHash) (kStar : T.AeadKey) :
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
          (cfg.genSecret rStar) mStar
        let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
        pmfDist
          ((uniform T.SharedSecret).bind fun ssStar =>
            ((A.run view).runRandom (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map Prod.fst)
          ((uniform T.SharedSecret).bind fun _ =>
            ((A.run view).runRandom (cfg.pubLog inst ctRaw pkhStar cthStar)).map Prod.fst) ≤
          (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
      dsimp only
      set ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
        (cfg.genSecret rStar) mStar
      set view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
      set log3 := cfg.pubLog inst ctRaw pkhStar cthStar
      set μ := (A.run view).runRandom log3
      refine (pmfDist_bind_le (uniform T.SharedSecret) _ _
        (fun ssStar => (μ.map fun y => decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) true)
        fun ssStar => hreprog_hit _ {⟨.H_KDF, (cfg.challengeEcdhSS, cfg.epkStar, ssStar)⟩} _ log3
          ssStar game23ExtractKdfSeeds
          (fun q hq => List.dlookup_cons_ne _ _ (fun h => hq (by simp [h])))
          (fun e he hS => by
            simp only [log3, Game234Config.pubLog, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> cases hS)
          (fun e hS keys hm => List.mem_filterMap.mpr ⟨e, hm, by rw [Set.mem_singleton_iff.mp hS]⟩)
        ).trans ?_
      rw [← PMF.bind_apply,
        show ((uniform T.SharedSecret).bind fun ssStar =>
              μ.map fun y => decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) =
            (μ.bind fun y => (uniform T.SharedSecret).map fun ssStar =>
              decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) from by
          simp only [PMF.map]; exact PMF.bind_comm _ _ _]
      refine pmf_bind_true_le μ _ _ fun ⟨_, log'⟩ hsupp => ?_
      have hcnt := log_count_le_of_mem_support_runRandom (A.queryBound view) hsupp .H_KDF
      rw [show log3.count .H_KDF = 0 by simp [log3, Game234Config.pubLog, OracleSpec.Log.count],
        zero_add] at hcnt
      exact (uniform_mem_list_le _).trans
        (ENNReal.div_le_div_right (by exact_mod_cast (game23ExtractKdfSeeds_length_le log').trans hcnt) _)
    rw [h25_comm, h3_pad]
    exact (pmfDist_bind_le _ _ _ _ fun inst =>
      pmfDist_bind_le _ _ _ _ fun mStar =>
      pmfDist_bind_le _ _ _ _ fun rStar =>
      pmfDist_bind_le _ _ _ _ fun pkhStar =>
      pmfDist_bind_le _ _ _ _ fun cthStar =>
      pmfDist_bind_le _ _ _ _ fun kStar =>
        hstep inst mStar rStar pkhStar cthStar kStar).trans_eq (by simp only [pmf_tsum_mul_const])
  exact (pmfDist_triangle _ (game25Dist cfg A b) _).trans (add_le_add h2a h2b)

/-! ## Game 3 → Game 4 (genSecret XOF + one-shot tight MLWR) and Game 4 → AEAD IND-CPA -/

/-- XOF `genSecret` distinguisher for the Game 3 → Game 4 hop: separates
`(uniform T.FoRand).map cfg.genSecret` from `cfg.pke.encSecretDist`. -/
noncomputable def game34GenSecretDist
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : EncSecret → PMF Bool :=
  fun s' =>
    (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) s' mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- One-shot `M`-block seeded MLWR distinguisher for replacing all `M` diversified public keys
with uniform in Game 3 (fixed bit `b`, zero factor-of-`M` loss). -/
noncomputable def game34KeysDist
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : MLWRDistinguisher T.Seed Sample M where
  run := fun inst =>
    (uniform T.Msg).bind fun mStar =>
      cfg.pke.encSecretDist.bind fun s' =>
        let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) s' mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- Single-secret (`1`-block) seeded MLWR distinguisher for replacing the challenge KEM ciphertext
`ct*_X` with uniform after all `M` public keys are uniform (fixed bit `b`). -/
noncomputable def game34CtDist
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    MLWRDistinguisher (T.Seed × Sample) (CtU × CtMask) 1 where
  run := fun ctInst =>
    (mlwrUniformDist T.Seed Sample M).bind fun bg =>
      (uniform T.Msg).bind fun mStar =>
        let inst' : MLWRInstance T.Seed Sample M :=
          (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1,
           Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2)
        let ctRaw : CtU × CtTag := ((ctInst.2 0).1, cfg.pke.maskMsg (ctInst.2 0).2 mStar)
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst' ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- **Game 3 → Game 4 (`genSecret` XOF hop + one-shot tight MLWR key & ciphertext replacement).**
For each challenge bit `b`, replacing `cfg.genSecret rStar` with `cfg.pke.encSecretDist`, replacing
all `M` diversified public keys simultaneously in one `M`-block MLWR hop (zero factor-of-`M` loss),
and replacing `ct*_X` in one `1`-block MLWR hop transitions Game 3 to Game 4. -/
theorem game34_hop_prob_le
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    pmfDist (game3Dist cfg A b) (game4Dist cfg A b) ≤
      samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game34GenSecretDist cfg A b) +
      mlwrAdvantage cfg.seededPke.keyCfg M (game34KeysDist cfg A b) +
      mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (game34CtDist cfg A b) := by
  let body (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag) (_ : T.Msg) : PMF Bool :=
    (uniform T.PkHash).bind fun pkhStar =>
      (uniform T.CtHash).bind fun cthStar =>
        (uniform T.AeadKey).bind fun kStar =>
          let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
          let log := cfg.pubLog inst ctRaw pkhStar cthStar
          ((A.run view).runRandom log).map Prod.fst
  have hG3Eq : game3Dist cfg A b =
      ((uniform T.FoRand).map cfg.genSecret).bind (game34GenSecretDist cfg A b) := by
    simp only [game3Dist, game34GenSecretDist, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (uniform T.FoRand) (mlwrRealDist cfg.seededPke.keyCfg M)]
    exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  have hG3MidEq : cfg.pke.encSecretDist.bind (game34GenSecretDist cfg A b) =
      (mlwrRealDist cfg.seededPke.keyCfg M).bind (game34KeysDist cfg A b).run := by
    change cfg.pke.encSecretDist.bind (fun s' =>
      (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
          body inst (cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) s' mStar) mStar) =
      (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => cfg.pke.encSecretDist.bind fun s' =>
          body inst (cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) s' mStar) mStar
    rw [PMF.bind_comm cfg.pke.encSecretDist (mlwrRealDist cfg.seededPke.keyCfg M)]
    exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  have hBridge := mlwr_replace_keys_and_ct_bridge cfg.seededPke cfg.challengeIdx body
  have hIdealEq :
      (mlwrUniformDist (T.Seed × Sample) (CtU × CtMask) 1).bind (game34CtDist cfg A b).run =
        game4Dist cfg A b := by
    have h := mlwr_replace_keys_and_ct_ideal cfg.seededPke cfg.challengeIdx body
    change ((mlwrUniformDist (T.Seed × Sample) (CtU × CtMask) 1).bind fun ctInst =>
      (mlwrUniformDist T.Seed Sample M).bind fun bg =>
        (uniform T.Msg).bind fun m =>
          body (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1,
                Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2)
            ((ctInst.2 0).1, cfg.seededPke.maskMsg (ctInst.2 0).2 m) m) = game4Dist cfg A b
    rw [h]; unfold game4Dist
    congr 1; funext inst; congr 1; funext u; congr 1; funext v; ext x
    rw [PMF.bind_apply]
    dsimp only [body]
    rw [ENNReal.tsum_mul_right, (uniform T.Msg).tsum_coe, one_mul]
  refine (pmfDist_triangle _ (cfg.pke.encSecretDist.bind (game34GenSecretDist cfg A b)) _).trans ?_
  rw [show pmfDist (game3Dist cfg A b)
        (cfg.pke.encSecretDist.bind (game34GenSecretDist cfg A b)) =
        samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game34GenSecretDist cfg A b) by
      rw [hG3Eq]; rfl, hG3MidEq]
  refine ((add_le_add_right
    (pmfDist_triangle _ ((mlwrUniformDist T.Seed Sample M).bind (game34KeysDist cfg A b).run) _) _).trans ?_)
  rw [show pmfDist ((mlwrRealDist cfg.seededPke.keyCfg M).bind (game34KeysDist cfg A b).run)
        ((mlwrUniformDist T.Seed Sample M).bind (game34KeysDist cfg A b).run) =
        mlwrAdvantage cfg.seededPke.keyCfg M (game34KeysDist cfg A b) from rfl,
      show (mlwrUniformDist T.Seed Sample M).bind (game34KeysDist cfg A b).run =
        (mlwrRealDist cfg.seededPke.encMlwrConfig 1).bind (game34CtDist cfg A b).run from hBridge,
      ← hIdealEq]
  exact le_of_eq (by unfold mlwrAdvantage; ac_rfl)

/-- State carried by the AEAD IND-CPA adversary built from Game 4: uniform `M`-block keys,
uniform challenge `ct*_X`, and public challenge hashes `(pkh*, cth*)`. -/
abbrev Game4AeadState (T : XiphosTypes) (Sample CtU CtTag : Type) (M : ℕ) :=
  MLWRInstance T.Seed Sample M × (CtU × CtTag) × T.PkHash × T.CtHash

/-- AEAD IND-CPA adversary constructed from Game 4: samples uniform keys, uniform `ct*_X`, and
`(pkh*, cth*)` independently of the AEAD challenge key `k*`, and forwards the challenge
enclosing ciphertext `C*_enc` to `A`. -/
noncomputable def game4AeadAdversary
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    AeadIndCpaAdversary (Game4AeadState T Sample CtU CtTag M) T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist T.Seed Sample M).bind fun inst =>
      (uniform CtU).bind fun u =>
        (uniform CtTag).bind fun v =>
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).map fun cthStar =>
              (cfg.pt0, cfg.pt1, (inst, (u, v), pkhStar, cthStar))
  guess := fun ⟨inst, ctRaw, pkhStar, cthStar⟩ aeadCt =>
    let view := cfg.toPublicView inst ctRaw aeadCt
    let log := cfg.pubLog inst ctRaw pkhStar cthStar
    ((A.run view).runRandom log).map Prod.fst

/-- AEAD IND-CPA adversary constructed directly from Game 3 (without replacing keys and `ct*_X`
with uniform), yielding the tightest confidentiality-only bound. -/
noncomputable def game3AeadAdversary
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    AeadIndCpaAdversary (Game4AeadState T Sample CtU CtTag M) T.Plaintext T.AeadCt where
  choose :=
    (mlwrRealDist cfg.seededPke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
          let ctRaw := cfg.seededPke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)
            (cfg.genSecret rStar) mStar
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).map fun cthStar =>
              (cfg.pt0, cfg.pt1, (inst, ctRaw, pkhStar, cthStar))
  guess := fun ⟨inst, ctRaw, pkhStar, cthStar⟩ aeadCt =>
    let view := cfg.toPublicView inst ctRaw aeadCt
    let log := cfg.pubLog inst ctRaw pkhStar cthStar
    ((A.run view).runRandom log).map Prod.fst

omit [Fintype CtMask] [Nonempty CtMask] in
/-- Exact equality between Game 4 at bit `b` and `aeadIndCpaGame` of `game4AeadAdversary`. -/
theorem game4Dist_eq_aeadIndCpaGame
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    game4Dist cfg A b = aeadIndCpaGame cfg.aeadScheme (game4AeadAdversary cfg A) b := by
  simp [game4Dist, aeadIndCpaGame, game4AeadAdversary, Game234Config.aeadScheme,
    Game234Config.challengePt, PMF.bind_bind, PMF.bind_map, Function.comp_def]

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Exact equality between Game 3 at bit `b` and `aeadIndCpaGame` of `game3AeadAdversary`. -/
theorem game3Dist_eq_aeadIndCpaGame
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    game3Dist cfg A b = aeadIndCpaGame cfg.aeadScheme (game3AeadAdversary cfg A) b := by
  simp [game3Dist, aeadIndCpaGame, game3AeadAdversary, Game234Config.aeadScheme,
    Game234Config.challengePt, PMF.bind_bind, PMF.bind_map, Function.comp_def]

omit [Fintype CtMask] [Nonempty CtMask] in
/-- **Game 4 reduces directly to AEAD IND-CPA.** In Game 4 the distinguishing gap between
`b = false` and `b = true` equals `aeadIndCpaAdvantage` of `game4AeadAdversary`. -/
theorem game4_aead_indCpa_prob_le
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    pmfDist (game4Dist cfg A false) (game4Dist cfg A true) ≤
      aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A) := by
  rw [game4Dist_eq_aeadIndCpaGame, game4Dist_eq_aeadIndCpaGame]
  exact le_rfl

/-! ## Combined Games 2 → 3 → 4 bounds -/

/-- **Combined Games 2 → 3 → 4 (left-or-right distinguishing gap through Game 4).** Composes:
- Game 2 → Game 3 (`game23_hop_prob_le` + `mKey_listOwCpa_prob_le`, zero factor-of-`M` loss,
  plus explicit `genSecret` XOF distinguishing term),
- Game 3 → Game 4 (`game34_hop_prob_le`, `genSecret` XOF term + one-shot `M`-block + `1`-block
  MLWR per challenge bit),
- Game 4 → AEAD IND-CPA (`game4_aead_indCpa_prob_le`),
for both `b = false` and `b = true`. -/
theorem game24_combined_prob_le
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
      (mlwrAdvantage cfg.seededPke.keyCfg M (mKeyKeysDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.seededPke.keyCfg M (mKeyKeysDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A true)) +
       mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A true))) +
      (mlwrAdvantage cfg.seededPke.keyCfg M (game34KeysDist cfg A false) +
       mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (game34CtDist cfg A false) +
       mlwrAdvantage cfg.seededPke.keyCfg M (game34KeysDist cfg A true) +
       mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (game34CtDist cfg A true)) +
      (samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A false) +
       samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A true) +
       samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game34GenSecretDist cfg A false) +
       samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game34GenSecretDist cfg A true)) +
      2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      2 * (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
      aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A) := by
  have h23_0 := (game23_hop_prob_le cfg A false).trans
    (add_le_add_left (add_le_add_left (mKey_listOwCpa_prob_le cfg.seededPke (game23OwCpaAdversary cfg A false)) _) _)
  have h23_1 := (game23_hop_prob_le cfg A true).trans
    (add_le_add_left (add_le_add_left (mKey_listOwCpa_prob_le cfg.seededPke (game23OwCpaAdversary cfg A true)) _) _)
  have h1 := pmfDist_triangle (game2Dist cfg A false) (game3Dist cfg A false) (game2Dist cfg A true)
  have h2 := pmfDist_triangle (game3Dist cfg A false) (game4Dist cfg A false) (game2Dist cfg A true)
  have h3 := pmfDist_triangle (game4Dist cfg A false) (game4Dist cfg A true) (game2Dist cfg A true)
  have h4 := pmfDist_triangle (game4Dist cfg A true) (game3Dist cfg A true) (game2Dist cfg A true)
  rw [pmfDist_symm (game4Dist cfg A true) (game3Dist cfg A true),
      pmfDist_symm (game3Dist cfg A true) (game2Dist cfg A true)] at h4
  have hchain := h1.trans <| add_le_add_right
    (h2.trans <| add_le_add_right (h3.trans <| add_le_add_right h4 _) _) _
  refine hchain.trans ?_
  refine (add_le_add h23_0 (add_le_add (game34_hop_prob_le cfg A false)
    (add_le_add (game4_aead_indCpa_prob_le cfg A)
      (add_le_add (game34_hop_prob_le cfg A true) h23_1)))).trans_eq ?_
  simp only [game23OwCpaAdversary, two_mul, ENNReal.add_div]; ac_rfl

/-- **Tight Games 2 → 3 → AEAD IND-CPA bound.** Since `k*` is already independent uniform in
Game 3, confidentiality of `C*_enc` follows immediately from `game3AeadAdversary` without
paying the extra Game 3 → Game 4 MLWR hops. (Game 4 replaces challenge ciphertext components at
one fixed recipient; two-recipient ciphertext anonymity is an open endpoint.) -/
theorem game24_indCpa_tight_prob_le
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
      (mlwrAdvantage cfg.seededPke.keyCfg M (mKeyKeysDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.seededPke.keyCfg M (mKeyKeysDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A true)) +
       mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A true))) +
      (samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A false) +
       samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A true)) +
      2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      2 * (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
      aeadIndCpaAdvantage cfg.aeadScheme (game3AeadAdversary cfg A) := by
  have h23_0 := (game23_hop_prob_le cfg A false).trans
    (add_le_add_left (add_le_add_left (mKey_listOwCpa_prob_le cfg.seededPke (game23OwCpaAdversary cfg A false)) _) _)
  have h23_1 := (game23_hop_prob_le cfg A true).trans
    (add_le_add_left (add_le_add_left (mKey_listOwCpa_prob_le cfg.seededPke (game23OwCpaAdversary cfg A true)) _) _)
  have h3 : pmfDist (game3Dist cfg A false) (game3Dist cfg A true) =
      aeadIndCpaAdvantage cfg.aeadScheme (game3AeadAdversary cfg A) := by
    rw [game3Dist_eq_aeadIndCpaGame, game3Dist_eq_aeadIndCpaGame]; rfl
  have hchain :
      pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
        pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
        pmfDist (game3Dist cfg A false) (game3Dist cfg A true) +
        pmfDist (game2Dist cfg A true) (game3Dist cfg A true) := by
    have h1 := pmfDist_triangle (game2Dist cfg A false) (game3Dist cfg A false) (game2Dist cfg A true)
    have h2 := pmfDist_triangle (game3Dist cfg A false) (game3Dist cfg A true) (game2Dist cfg A true)
    rw [pmfDist_symm (game3Dist cfg A true) (game2Dist cfg A true)] at h2
    exact h1.trans <| (add_le_add_right h2 _).trans_eq (by ac_rfl)
  refine hchain.trans ?_
  rw [h3]
  refine (add_le_add (add_le_add h23_0 le_rfl) h23_1).trans_eq ?_
  simp only [game23OwCpaAdversary, two_mul, ENNReal.add_div]; ac_rfl

/-- **Bit-guessing corollary for Games 2 → 3 → 4.** Converts `game24_combined_prob_le` into an
upper bound on the adversary's challenge-bit guessing probability in Game 2. -/
theorem game24_guess_prob_le
    (cfg : Game234Config T Secret EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    (guessBitGame (game2Dist cfg A)) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      (2 : ℝ≥0∞)⁻¹ *
        ((mlwrAdvantage cfg.seededPke.keyCfg M (mKeyKeysDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A false)) +
          mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A false)) +
          mlwrAdvantage cfg.seededPke.keyCfg M (mKeyKeysDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A true)) +
          mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.seededPke (game23OwCpaAdversary cfg A true))) +
         (mlwrAdvantage cfg.seededPke.keyCfg M (game34KeysDist cfg A false) +
          mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (game34CtDist cfg A false) +
          mlwrAdvantage cfg.seededPke.keyCfg M (game34KeysDist cfg A true) +
          mlwrAdvantage cfg.seededPke.encMlwrConfig 1 (game34CtDist cfg A true)) +
         (samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A false) +
          samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game23GenSecretDist cfg A true) +
          samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game34GenSecretDist cfg A false) +
          samplerDistAdvantage cfg.genSecret cfg.pke.encSecretDist (game34GenSecretDist cfg A true)) +
         2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
         2 * (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
         aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A)) := by
  have h := guessBit_le_half_add_half_pmfDist (game2Dist cfg A false) (game2Dist cfg A true)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right (game24_combined_prob_le cfg A) _) _)
  simpa [guessBitGame] using h

end Games

end Xiphos.Security
