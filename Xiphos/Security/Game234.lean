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

This module proves the post-simulator game hops for `M`-diversifier Xiphos + hybrid note
encryption (`docs/draft-str4d-xiphos.md` and `docs/draft-str4d-full-pq-privacy.md`),
assuming Game 1 → Game 2 has already replaced `O_Dec^{U12}` with a secret-free simulator so
the adversary is a `MultiOracleComp (xiphosOracleSpec T) Bool` running on `PublicView T M`.

## Break structures and computable extractors

* `TableDisagreement`, `Game23Break`, and `Game23KdfBreak` are non-fabricable break structures:
  every inhabitant carries a query-log membership proof at the secret challenge point (`m*` for
  `H_FO` / `H_ss`, or `ss*` for `H_KDF`).
* `extractDisagreementQuery`, `game23Extractor`, `game23KdfExtractor`, `game23ExtractMessages`,
  and `game23ExtractKdfSeeds` are computable reduction producers (ready for `assert_computable`).

## Proof route

1. **Identical-until-bad on `runRandom`** (`runRandom_reprogram_dist_le`, *proven*): running a
   `MultiOracleComp` from two initial logs that agree outside a secret query set `S` differs in
   output distribution by at most the probability that the clean run hits `S`.
2. **Game 2 → Game 3** (`game23_hop_prob_le`, *proven*): decouples `r* = H_FO(m*, pkh*)` and
   `ss* = H_ss(m*, cth*)` via `M`-key list-OW-CPA (`q_FO + q_ss` guesses extracted from the log)
   and decouples `k* = H_KDF(ecdhSS*, epk*, ss*)` with error at most `q_KDF / |SharedSecret|`.
3. **Game 3 → Game 4** (`game34_hop_prob_le`, *proven*):
   replaces all `M` diversified public keys simultaneously in one `M`-block Decision-MLWR hop
   (zero factor-of-`M` hybrid loss) and replaces `ct*_X` in one `1`-block Decision-MLWR hop,
   leaving `C*_enc = AEAD.Encrypt(k*, pt_b)` under an independent uniform key `k*`.
4. **Game 4 → AEAD IND-CPA** (`game4_aead_indCpa_prob_le`, *proven*): in Game 4 the challenge
   bit `b` enters only through `C*_enc`, reducing directly to `aeadIndCpaAdvantage`.
5. **Combined Games 2 → 3 → 4** (`game24_combined_prob_le`, `game24_indCpa_tight_prob_le`, and
   `game24_guess_prob_le`, *proven*): composes all hops for downstream capstones.

## Residual assumptions

The bounds reduce to Multi-Sample Decision-MLWR (`mlwrAdvantage` at `M` blocks and `1` block)
and one-time AEAD IND-CPA (`aeadIndCpaAdvantage`) in the classical ROM.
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

/-- If two oracle tables agree on every query of `A.runTables O₁`, then `A` returns the same
result against both tables. -/
theorem runTables_eq_of_agree_on_queries {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    (A : MultiOracleComp spec α) (O₁ O₂ : spec.Tables)
    (hagree : ∀ q ∈ A.queries O₁, O₁ q.1 q.2 = O₂ q.1 q.2) :
    A.runTables O₁ = A.runTables O₂ := by
  induction A with
  | pure a => rfl
  | query i t k ih =>
    simp only [MultiOracleComp.runTables]
    have hhead : O₁ i t = O₂ i t := hagree ⟨i, t⟩ List.mem_cons_self
    rw [← hhead]
    exact ih (O₁ i t) fun q hq => hagree q (List.mem_cons_of_mem _ hq)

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

/-- **Computable Game 2 → 3 message-query extractor.** Whenever a fixed-table run distinguishes
`O` from `reprogramMsg O mStar pkhStar cthStar rStar ssStar`, returns an explicit `Game23Break`
witnessing a query carrying `m*` to `H_FO` or `H_ss`. -/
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
      { oracle := .H_FO
        msg := m
        eq := hx.1
        hit := Or.inl ⟨rfl, by rw [← hx.2, ← hq]; exact d.mem⟩ }
    else
      False.elim (d.ne (by rw [hq]; simp [reprogramMsg, hx]))
  | ⟨.H_ss, (m, cth)⟩ =>
    if hx : m = mStar ∧ cth = cthStar then
      { oracle := .H_ss
        msg := m
        eq := hx.1
        hit := Or.inr ⟨rfl, by rw [← hx.2, ← hq]; exact d.mem⟩ }
    else
      False.elim (d.ne (by rw [hq]; simp [reprogramMsg, hx]))
  | ⟨.H_div, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_ct, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_fb, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_pk, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_KDF, _⟩ => False.elim (d.ne (by rw [hq]; rfl))

/-- **Computable Game 2 → 3 KDF-query extractor.** Whenever a fixed-table run distinguishes
`O` from `reprogramKdf O ecdhSS epk ssStar kStar`, returns an explicit `Game23KdfBreak`
witnessing that `H_KDF` was queried at `(ecdhSS, epk, ssStar)`. -/
def game23KdfExtractor {T : XiphosTypes} {α : Type*}
    (A : MultiOracleComp (xiphosOracleSpec T) α) (O : (xiphosOracleSpec T).Tables)
    (ecdhSS : T.ClassicalSS) (epk : T.Epk) (ssStar : T.SharedSecret) (kStar : T.AeadKey)
    (hne : A.runTables O ≠ A.runTables (reprogramKdf O ecdhSS epk ssStar kStar)) :
    Game23KdfBreak T ecdhSS epk ssStar (A.queries O) :=
  let d := extractDisagreementQuery A O (reprogramKdf O ecdhSS epk ssStar kStar) hne
  match hq : d.q with
  | ⟨.H_KDF, (ec, ep, ss)⟩ =>
    if hx : ec = ecdhSS ∧ ep = epk ∧ ss = ssStar then
      { ss := ss
        eq := hx.2.2
        mem := by rw [← hx.1, ← hx.2.1, ← hq]; exact d.mem }
    else
      False.elim (d.ne (by rw [hq]; simp [reprogramKdf, hx]))
  | ⟨.H_div, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_ct, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_ss, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_fb, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_pk, _⟩ => False.elim (d.ne (by rw [hq]; rfl))
  | ⟨.H_FO, _⟩ => False.elim (d.ne (by rw [hq]; rfl))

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

/-- Any `Game23Break` guarantees `mStar` appears in `game23ExtractMessages queries`. -/
theorem mem_game23ExtractMessages_of_break {T : XiphosTypes} {mStar : T.Msg}
    {pkhStar : T.PkHash} {cthStar : T.CtHash} {queries : List (xiphosOracleSpec T).Query}
    (b : Game23Break T mStar pkhStar cthStar queries) :
    mStar ∈ game23ExtractMessages queries := by
  rw [game23ExtractMessages, List.mem_filterMap]
  rcases b.hit with ⟨_, hmem⟩ | ⟨_, hmem⟩
  · exact ⟨⟨.H_FO, (b.msg, pkhStar)⟩, hmem, by simp [b.eq]⟩
  · exact ⟨⟨.H_ss, (b.msg, cthStar)⟩, hmem, by simp [b.eq]⟩

/-- Any `Game23KdfBreak` guarantees `ssStar` appears in `game23ExtractKdfSeeds queries`. -/
theorem mem_game23ExtractKdfSeeds_of_break {T : XiphosTypes} {ecdhSS : T.ClassicalSS}
    {epk : T.Epk} {ssStar : T.SharedSecret} {queries : List (xiphosOracleSpec T).Query}
    (b : Game23KdfBreak T ecdhSS epk ssStar queries) :
    ssStar ∈ game23ExtractKdfSeeds queries := by
  rw [game23ExtractKdfSeeds, List.mem_filterMap]
  exact ⟨⟨.H_KDF, (ecdhSS, epk, b.ss)⟩, b.mem, by simp [b.eq]⟩

/-- The number of candidate messages extracted from `log.keys` is at most
`log.count .H_FO + log.count .H_ss`. -/
theorem game23ExtractMessages_length_le {T : XiphosTypes}
    (log : (xiphosOracleSpec T).Log) :
    (game23ExtractMessages log.keys).length ≤ log.count .H_FO + log.count .H_ss := by
  induction log with
  | nil => simp [game23ExtractMessages, OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨i, t⟩, r⟩ := e
    cases i
    · simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · rcases t with ⟨m, cth⟩
      simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons, List.length_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, decide_true,
        ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · rcases t with ⟨m, pkh⟩
      simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons, List.length_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, decide_true,
        ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractMessages, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega

/-- The number of candidate shared secrets extracted from `log.keys` is at most
`log.count .H_KDF`. -/
theorem game23ExtractKdfSeeds_length_le {T : XiphosTypes}
    (log : (xiphosOracleSpec T).Log) :
    (game23ExtractKdfSeeds log.keys).length ≤ log.count .H_KDF := by
  induction log with
  | nil => simp [game23ExtractKdfSeeds, OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨i, t⟩, r⟩ := e
    cases i
    · simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons,
        OracleSpec.Log.count, List.countP_cons, reduceCtorEq, decide_false, ↓reduceIte] at ih ⊢
      omega
    · rcases t with ⟨ec, ep, ss⟩
      simp only [List.keys_cons, game23ExtractKdfSeeds, List.filterMap_cons, List.length_cons,
        OracleSpec.Log.count, List.countP_cons, decide_true, ↓reduceIte] at ih ⊢
      omega

/-! ## General `runRandom` identical-until-bad and log-growth lemmas -/

section RunRandomLemmas

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- Entries already in the initial log remain in every final log in the support of `runRandom`. -/
theorem mem_log_of_mem_support_runRandom {α : Type*} {A : MultiOracleComp spec α}
    {log log' : spec.Log} {a : α} (h : (a, log') ∈ (A.runRandom log).support) :
    ∀ e ∈ log, e ∈ log' := by
  induction A generalizing log with
  | pure b =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact fun _ he => he
  | query i t k ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · exact ih _ h
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      intro e he
      exact ih r hr e (List.mem_cons_of_mem _ he)

/-- A run with budget `q` increases `log.count i` by at most `q i` on every support outcome. -/
theorem log_count_le_of_mem_support_runRandom {α : Type*} {A : MultiOracleComp spec α}
    {q : ι → ℕ} (hq : A.QueryBound q) {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) (i : ι) :
    log'.count i ≤ log.count i + q i := by
  induction hq generalizing log with
  | pure b q =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact Nat.le_add_right _ _
  | @query j t k q _ ih =>
    rw [MultiOracleComp.runRandom] at h
    split at h
    · have hle := ih _ h
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne hij]; exact hle
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hle := ih r hr
      have hcons : OracleSpec.Log.count (⟨⟨j, t⟩, r⟩ :: log) i =
          log.count i + if j = i then 1 else 0 := by
        simp [OracleSpec.Log.count, List.countP_cons]
      rw [hcons] at hle
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]; simp only [↓reduceIte] at hle; omega
      · rw [Function.update_of_ne hij]
        simp only [hij.symm, ↓reduceIte, add_zero] at hle
        exact hle

/-- **Identical-until-bad for `runRandom` (reprogramming bound).** If two initial logs `log₁`
and `log₂` agree on every query outside a secret set `S`, and `log₂` contains no key in `S`,
then the Boolean output distributions of `A.runRandom log₁` and `A.runRandom log₂` differ by at
most the probability that `A.runRandom log₂` logs a query in `S`. -/
theorem runRandom_reprogram_dist_le (A : MultiOracleComp spec Bool)
    (S : Set spec.Query) (log₁ log₂ : spec.Log)
    (hagree : ∀ q, q ∉ S → log₁.dlookup q = log₂.dlookup q)
    (hdisj : ∀ e ∈ log₂, e.1 ∉ S) :
    pmfDist ((A.runRandom log₁).map Prod.fst) ((A.runRandom log₂).map Prod.fst) ≤
      (A.runRandom log₂).toOuterMeasure {y | ∃ e ∈ y.2, e.1 ∈ S} := by
  induction A generalizing log₁ log₂ with
  | pure b =>
    simp [MultiOracleComp.runRandom, PMF.pure_map, pmfDist_self]
  | query i t k ih =>
    by_cases hS : (⟨i, t⟩ : spec.Query) ∈ S
    · -- `A` queries a point in `S`; since `log₂` has no key in `S`, `runRandom log₂` logs
      -- `⟨i, t⟩` on every branch, so the hit event holds with probability `1`.
      have hnone : log₂.dlookup ⟨i, t⟩ = none :=
        List.dlookup_eq_none.mpr fun hmem => by
          obtain ⟨r, hr⟩ := List.exists_of_mem_keys hmem
          exact hdisj ⟨⟨i, t⟩, r⟩ hr hS
      have hone : (MultiOracleComp.runRandom (.query i t k) log₂).toOuterMeasure
          {y | ∃ e ∈ y.2, e.1 ∈ S} = 1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff]
        rintro ⟨b, log'⟩ hsupp
        rw [MultiOracleComp.runRandom, hnone] at hsupp
        obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
        exact ⟨⟨⟨i, t⟩, r⟩, mem_log_of_mem_support_runRandom hr _ List.mem_cons_self, hS⟩
      rw [hone]
      exact pmfDist_le_one _ _
    · -- `⟨i, t⟩ ∉ S`: both runs see the exact same lookup result.
      have hl : log₁.dlookup ⟨i, t⟩ = log₂.dlookup ⟨i, t⟩ := hagree ⟨i, t⟩ hS
      simp only [MultiOracleComp.runRandom, hl]
      cases hlook : log₂.dlookup ⟨i, t⟩ with
      | some r => exact ih r log₁ log₂ hagree hdisj
      | none =>
        have hagree' (r : spec.range i) :
            ∀ q, q ∉ S →
              (⟨⟨i, t⟩, r⟩ :: log₁).dlookup q = (⟨⟨i, t⟩, r⟩ :: log₂).dlookup q := by
          intro q hq
          by_cases hqt : q = ⟨i, t⟩
          · subst hqt; simp [List.dlookup_cons_eq]
          · rw [List.dlookup_cons_ne _ _ hqt, List.dlookup_cons_ne _ _ hqt]
            exact hagree q hq
        have hdisj' (r : spec.range i) :
            ∀ e ∈ (⟨⟨i, t⟩, r⟩ :: log₂), e.1 ∉ S := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hS
          · exact hdisj e he'
        have hstep (r : spec.range i) := ih r _ _ (hagree' r) (hdisj' r)
        set U := uniform (spec.range i)
        set p₁ : spec.range i → PMF Bool := fun r =>
          ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).map Prod.fst
        set p₂ : spec.range i → PMF Bool := fun r =>
          ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₂)).map Prod.fst
        set bad : spec.range i → ℝ≥0∞ := fun r =>
          ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₂)).toOuterMeasure {y | ∃ e ∈ y.2, e.1 ∈ S}
        have hmap1 : (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₁)).map Prod.fst =
            U.bind p₁ := PMF.map_bind ..
        have hmap2 : (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₂)).map Prod.fst =
            U.bind p₂ := PMF.map_bind ..
        have hbad_eq :
            (U.bind fun r => (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log₂)).toOuterMeasure
              {y | ∃ e ∈ y.2, e.1 ∈ S} = ∑' r, U r * bad r :=
          PMF.toOuterMeasure_bind_apply ..
        rw [hmap1, hmap2, hbad_eq]
        -- Both sides of `pmfDist (U.bind p₁) (U.bind p₂)` are bounded by `∑' r, U r * bad r`.
        refine max_le ?_ ?_
        · rw [tsub_le_iff_left, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun r => ?_
          rw [← mul_add]
          gcongr
          exact (le_add_pmfDist (p₁ r) (p₂ r)).trans (add_le_add_right (hstep r) _)
        · rw [tsub_le_iff_left, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun r => ?_
          rw [← mul_add]
          gcongr
          exact (le_add_pmfDist_symm (p₁ r) (p₂ r)).trans (add_le_add_right (hstep r) _)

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

/-- Expectation of a constant `c` under any `PMF` equals `c`. -/
theorem pmf_tsum_mul_const {α : Type*} (μ : PMF α) (c : ℝ≥0∞) :
    ∑' a, μ a * c = c := by
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

/-- Pointwise lifting of `pmfDist` through an outer `PMF.bind`: if `pmfDist (f a) (g a) ≤ c a`
for every `a`, then `pmfDist (μ.bind f) (μ.bind g) ≤ ∑' a, μ a * c a`. -/
theorem pmfDist_bind_le {α : Type*} (μ : PMF α) (f g : α → PMF Bool) (c : α → ℝ≥0∞)
    (h : ∀ a, pmfDist (f a) (g a) ≤ c a) :
    pmfDist (μ.bind f) (μ.bind g) ≤ ∑' a, μ a * c a := by
  refine max_le ?_ ?_
  · rw [tsub_le_iff_left, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← mul_add]
    gcongr
    exact (le_add_pmfDist (f a) (g a)).trans (add_le_add_right (h a) _)
  · rw [tsub_le_iff_left, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← mul_add]
    gcongr
    exact (le_add_pmfDist_symm (f a) (g a)).trans (add_le_add_right (h a) _)

/-! ## Game 2, Game 2.5, Game 3, and Game 4 definitions -/

/-- Parameter bundle linking `XiphosTypes` / `XiphosAlg` (`Model.lean`) with the `M`-key MLWR
PKE scheme (`MLWR.lean`) for Games 2, 3, and 4. Matching the uniform random-oracle output of
`H_FO` in `game2Dist` requires instantiating `pke.encSecretDist = uniform T.FoRand` (with
`pke.encU` and `pke.encMask` applying `GenSecret` internally to the `T.FoRand` seed). -/
structure Game234Config (T : XiphosTypes) (Secret Matrix Sample CtU CtMask CtTag : Type)
    (M : ℕ) where
  /-- Deterministic Xiphos + hybrid note algorithms. -/
  alg : XiphosAlg T
  /-- `M`-key MLWR PKE scheme with ephemeral secret type `T.FoRand` and message type `T.Msg`. -/
  pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg
  /-- Encode a matrix-vector pair `(A_j, b_j)` as a diversified public key `pk_j`. -/
  encodePk : Matrix → Sample → T.Pk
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

variable {T : XiphosTypes} {Secret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}

/-- Assemble the adversary's `PublicView T M` from `M` public keys, challenge `ct*_X`, and
challenge `C*_enc`. -/
def toPublicView (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance Matrix Sample M) (ctRaw : CtU × CtTag) (aeadCt : T.AeadCt) :
    PublicView T M where
  diversifiers := cfg.diversifiers
  pubKeys := fun j => cfg.encodePk (inst.1 j) (inst.2 j)
  ivkC := cfg.ivkC
  challenge := { epk := cfg.epkStar, aeadCt := aeadCt, ctX := cfg.encodeCt ctRaw }

/-- One-time AEAD scheme extracted from `cfg.alg.aeadEncrypt`. -/
def aeadScheme (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M) :
    AeadScheme T.AeadKey T.Plaintext T.AeadCt where
  enc := cfg.alg.aeadEncrypt

/-- Challenge plaintext selected by bit `b`. -/
def challengePt (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M) (b : Bool) :
    T.Plaintext :=
  if b then cfg.pt1 else cfg.pt0

/-- Classical ECDH shared secret for `epk*` and `ivk_c`. -/
def challengeEcdhSS (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M) :
    T.ClassicalSS :=
  cfg.alg.kaAgree cfg.ivkC cfg.epkStar

/-- Shared public initial oracle log recording `H_pk(pk*) = pkh*` and `H_ct(ct*_X) = cth*`. -/
def pubLog (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance Matrix Sample M) (ctRaw : CtU × CtTag)
    (pkhStar : T.PkHash) (cthStar : T.CtHash) : (xiphosOracleSpec T).Log :=
  [⟨⟨.H_pk, cfg.encodePk (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx)⟩, pkhStar⟩,
   ⟨⟨.H_ct, cfg.encodeCt ctRaw⟩, cthStar⟩]

/-- Game 2.5 initial log: `pubLog` plus the `H_KDF` binding `(ecdhSS*, epk*, ss*) ↦ k*`, with
`H_FO` and `H_ss` already decoupled from `(m*, r*, ss*)`. -/
def game25Log (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance Matrix Sample M) (ctRaw : CtU × CtTag)
    (pkhStar : T.PkHash) (cthStar : T.CtHash) (ssStar : T.SharedSecret) (kStar : T.AeadKey) :
    (xiphosOracleSpec T).Log :=
  ⟨⟨.H_KDF, (cfg.challengeEcdhSS, cfg.epkStar, ssStar)⟩, kStar⟩ ::
    cfg.pubLog inst ctRaw pkhStar cthStar

/-- Game 2 initial log: `game25Log` plus the real challenge bindings
`H_FO(m*, pkh*) ↦ r*` and `H_ss(m*, cth*) ↦ ss*`. -/
def game2Log (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (inst : MLWRInstance Matrix Sample M) (ctRaw : CtU × CtTag)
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

variable {T : XiphosTypes} {Secret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] {M : ℕ}

/-- **Game 2** (fixed challenge bit `b`): real `M`-block MLWR keys, real `ct*_X`, and random
oracles bound to `H_FO(m*, pkh*) = r*`, `H_ss(m*, cth*) = ss*`, and
`H_KDF(ecdhSS*, epk*, ss*) = k*`. Matching the uniform ROM `H_FO` distribution requires
instantiating `cfg.pke.encSecretDist = uniform T.FoRand` (with `encU`/`encMask` expanding `r*`
via `GenSecret` internally). -/
noncomputable def game2Dist (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrRealDist cfg.pke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      cfg.pke.encSecretDist.bind fun rStar =>
        let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.SharedSecret).bind fun ssStar =>
              (uniform T.AeadKey).bind fun kStar =>
                let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                let log := cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
                ((A.run view).runRandom log).map Prod.fst

/-- **Game 2.5** (intermediate): `H_FO(m*, pkh*)` and `H_ss(m*, cth*)` decoupled from
`(r*, ss*)`, while `H_KDF(ecdhSS*, epk*, ss*) = k*` remains bound. -/
noncomputable def game25Dist (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrRealDist cfg.pke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      cfg.pke.encSecretDist.bind fun rStar =>
        let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.SharedSecret).bind fun ssStar =>
              (uniform T.AeadKey).bind fun kStar =>
                let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                let log := cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar
                ((A.run view).runRandom log).map Prod.fst

/-- **Game 3** (fixed challenge bit `b`): `r*`, `ss*`, and `k*` are completely decoupled from
`H_FO`, `H_ss`, and `H_KDF`; `C*_enc` is encrypted under independent uniform `k*`, while keys
and `ct*_X` are still real MLWR samples. -/
noncomputable def game3Dist (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrRealDist cfg.pke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      cfg.pke.encSecretDist.bind fun rStar =>
        let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- **Game 4** (fixed challenge bit `b`): all `M` diversified public keys AND `ct*_X` are
completely uniform (independent of `s`, `r*`, and `m*`), and `C*_enc` is encrypted under an
independent uniform key `k*`. -/
noncomputable def game4Dist (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : PMF Bool :=
  (mlwrUniformDist Matrix Sample M).bind fun inst =>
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
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    MKeyListOwCpaAdversary Matrix Sample CtU CtTag T.Msg M where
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

/-! ## Game 2 → Game 3 theorem -/

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- **Game 2 → Game 3 (ROM decoupling of `r*`, `ss*`, and `k*`).** For each challenge bit `b`,
decoupling `r* = H_FO(m*, pkh*)`, `ss* = H_ss(m*, cth*)`, and `k* = H_KDF(ecdhSS*, epk*, ss*)`
from the random oracles changes the adversary's output distribution by at most:
1. the `M`-key list-OW-CPA probability of `game23OwCpaAdversary` (at most `q_FO + q_ss` guesses,
   with zero factor-of-`M` loss via `mKey_listOwCpa_prob_le`), plus
2. `q_KDF / |SharedSecret|` for hitting the decoupled shared secret `ss*` at `H_KDF`.

Stepped through in the body. -/
theorem game23_hop_prob_le
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    pmfDist (game2Dist cfg A b) (game3Dist cfg A b) ≤
      (mKeyListOwCpaGame cfg.pke (game23OwCpaAdversary cfg A b)) true +
      (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
  -- Sub-hop 2a: Game 2 → Game 2.5 via `runRandom_reprogram_dist_le` on `S_msg`.
  have h2a :
      pmfDist (game2Dist cfg A b) (game25Dist cfg A b) ≤
        (mKeyListOwCpaGame cfg.pke (game23OwCpaAdversary cfg A b)) true := by
    have hstep (inst : MLWRInstance Matrix Sample M) (mStar : T.Msg) (rStar : T.FoRand)
        (pkhStar : T.PkHash) (cthStar : T.CtHash) (ssStar : T.SharedSecret) (kStar : T.AeadKey) :
        let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
        let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
        pmfDist
          (((A.run view).runRandom (cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar)).map Prod.fst)
          (((A.run view).runRandom (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map Prod.fst) ≤
          (((A.run view).runRandom (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map
            fun y => decide (mStar ∈ game23ExtractMessages y.2.keys)) true := by
      dsimp only
      set ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
      set view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
      set log2 := cfg.game2Log inst ctRaw pkhStar cthStar mStar rStar ssStar kStar
      set log25 := cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar
      let S : Set (xiphosOracleSpec T).Query :=
        {⟨.H_FO, (mStar, pkhStar)⟩, ⟨.H_ss, (mStar, cthStar)⟩}
      have hagree : ∀ q, q ∉ S → log2.dlookup q = log25.dlookup q := by
        intro q hq
        have h1 : q ≠ ⟨.H_FO, (mStar, pkhStar)⟩ := fun h => hq (Or.inl h)
        have h2 : q ≠ ⟨.H_ss, (mStar, cthStar)⟩ := fun h => hq (Or.inr h)
        simp only [log2, Game234Config.game2Log]
        rw [List.dlookup_cons_ne _ _ h1, List.dlookup_cons_ne _ _ h2]
      have hdisj : ∀ e ∈ log25, e.1 ∉ S := by
        intro e he hS
        simp only [log25, Game234Config.game25Log, Game234Config.pubLog, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> rcases hS with h | h <;> cases h
      refine (runRandom_reprogram_dist_le (A.run view) S log2 log25 hagree hdisj).trans ?_
      -- Compare `toOuterMeasure` of hitting `S` with `PMF.map (decide (mStar ∈ ...)) true`.
      set μ := (A.run view).runRandom log25
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun y => ?_
      rw [Set.indicator_apply]
      split_ifs with hy hmem
      · exact le_rfl
      · exfalso
        apply hmem
        obtain ⟨e, he, hS⟩ := hy
        have hmem' : mStar ∈ game23ExtractMessages y.2.keys := by
          rw [game23ExtractMessages, List.mem_filterMap]
          rcases hS with h | h
          · exact ⟨⟨.H_FO, (mStar, pkhStar)⟩, h ▸ List.mem_keys_of_mem he, rfl⟩
          · exact ⟨⟨.H_ss, (mStar, cthStar)⟩, h ▸ List.mem_keys_of_mem he, rfl⟩
        simp [hmem']
      · exact zero_le
      · exact le_rfl
    -- Lift `hstep` through all outer independent draws via `pmfDist_bind_le`.
    unfold game2Dist game25Dist mKeyListOwCpaGame game23OwCpaAdversary
    refine (pmfDist_bind_le _ _ _ _ fun inst =>
      pmfDist_bind_le _ _ _ _ fun mStar =>
      pmfDist_bind_le _ _ _ _ fun rStar =>
      pmfDist_bind_le _ _ _ _ fun pkhStar =>
      pmfDist_bind_le _ _ _ _ fun cthStar =>
      pmfDist_bind_le _ _ _ _ fun ssStar =>
      pmfDist_bind_le _ _ _ _ fun kStar =>
        hstep inst mStar rStar pkhStar cthStar ssStar kStar).trans ?_
    simp only [PMF.bind_apply, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact le_rfl
  -- Sub-hop 2b: Game 2.5 → Game 3 via `runRandom_reprogram_dist_le` on `S_kdf`, then bound
  -- hitting uniform independent `ssStar` by `q_KDF / |SharedSecret|`.
  have h2b :
      pmfDist (game25Dist cfg A b) (game3Dist cfg A b) ≤
        (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
    have hstep (inst : MLWRInstance Matrix Sample M) (mStar : T.Msg) (rStar : T.FoRand)
        (pkhStar : T.PkHash) (cthStar : T.CtHash) (kStar : T.AeadKey) :
        let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
        let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
        let log3 := cfg.pubLog inst ctRaw pkhStar cthStar
        pmfDist
          ((uniform T.SharedSecret).bind fun ssStar =>
            ((A.run view).runRandom (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map Prod.fst)
          ((uniform T.SharedSecret).bind fun _ =>
            ((A.run view).runRandom log3).map Prod.fst) ≤
          (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
      dsimp only
      set ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
      set view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
      set log3 := cfg.pubLog inst ctRaw pkhStar cthStar
      set μ := (A.run view).runRandom log3
      have hss (ssStar : T.SharedSecret) :
          pmfDist
            (((A.run view).runRandom (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar)).map Prod.fst)
            (μ.map Prod.fst) ≤
            (μ.map fun y => decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) true := by
        let S : Set (xiphosOracleSpec T).Query :=
          {⟨.H_KDF, (cfg.challengeEcdhSS, cfg.epkStar, ssStar)⟩}
        have hagree : ∀ q, q ∉ S →
            (cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar).dlookup q = log3.dlookup q := by
          intro q hq
          have hne : q ≠ ⟨.H_KDF, (cfg.challengeEcdhSS, cfg.epkStar, ssStar)⟩ := hq
          exact List.dlookup_cons_ne _ _ hne
        have hdisj : ∀ e ∈ log3, e.1 ∉ S := by
          intro e he hS
          simp only [log3, Game234Config.pubLog, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> cases hS
        refine (runRandom_reprogram_dist_le (A.run view) S _ log3 hagree hdisj).trans ?_
        rw [PMF.toOuterMeasure_apply, PMF.map_apply]
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [Set.indicator_apply]
        split_ifs with hy hmem
        · exact le_rfl
        · exfalso
          apply hmem
          obtain ⟨e, he, hS⟩ := hy
          have hEq : e.1 = ⟨.H_KDF, (cfg.challengeEcdhSS, cfg.epkStar, ssStar)⟩ :=
            Set.mem_singleton_iff.mp hS
          have hmem' : ssStar ∈ game23ExtractKdfSeeds y.2.keys := by
            rw [game23ExtractKdfSeeds, List.mem_filterMap]
            exact ⟨⟨.H_KDF, (cfg.challengeEcdhSS, cfg.epkStar, ssStar)⟩,
              hEq ▸ List.mem_keys_of_mem he, rfl⟩
          simp [hmem']
        · exact zero_le
        · exact le_rfl
      refine (pmfDist_bind_le (uniform T.SharedSecret) _ _ _ hss).trans ?_
      -- Commute `ssStar ← uniform T.SharedSecret` inside `μ` and apply `uniform_mem_list_le`.
      have hcomm :
          (∑' ssStar, uniform T.SharedSecret ssStar *
            (μ.map fun y => decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) true) =
          (μ.bind fun y =>
            (uniform T.SharedSecret).map fun ssStar =>
              decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) true := by
        have h1 :
            ((uniform T.SharedSecret).bind fun ssStar =>
              μ.map fun y => decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) =
            (μ.bind fun y =>
              (uniform T.SharedSecret).map fun ssStar =>
                decide (ssStar ∈ game23ExtractKdfSeeds y.2.keys)) := by
          simp only [PMF.map]
          exact PMF.bind_comm (uniform T.SharedSecret) μ _
        rw [← PMF.bind_apply, h1]
      rw [hcomm]
      refine pmf_bind_true_le μ _ _ fun ⟨out, log'⟩ hsupp => ?_
      have hcnt := log_count_le_of_mem_support_runRandom (A.queryBound view) hsupp .H_KDF
      have h0 : log3.count .H_KDF = 0 := by
        simp [log3, Game234Config.pubLog, OracleSpec.Log.count]
      rw [h0, zero_add] at hcnt
      have hlen : (game23ExtractKdfSeeds log'.keys).length ≤ A.q .H_KDF :=
        (game23ExtractKdfSeeds_length_le log').trans hcnt
      exact (uniform_mem_list_le _).trans (ENNReal.div_le_div_right (by exact_mod_cast hlen) _)
    -- Commute `ssStar` past `kStar` inside `game25Dist` and lift `hstep` over all outer draws.
    have h25_comm :
        game25Dist cfg A b =
          (mlwrRealDist cfg.pke.keyCfg M).bind fun inst =>
            (uniform T.Msg).bind fun mStar =>
              cfg.pke.encSecretDist.bind fun rStar =>
                let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      (uniform T.SharedSecret).bind fun ssStar =>
                        let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                        let log := cfg.game25Log inst ctRaw pkhStar cthStar ssStar kStar
                        ((A.run view).runRandom log).map Prod.fst := by
      unfold game25Dist
      refine congrArg ((mlwrRealDist cfg.pke.keyCfg M).bind ·) (funext fun inst => ?_)
      refine congrArg ((uniform T.Msg).bind ·) (funext fun mStar => ?_)
      refine congrArg (cfg.pke.encSecretDist.bind ·) (funext fun rStar => ?_)
      refine congrArg ((uniform T.PkHash).bind ·) (funext fun pkhStar => ?_)
      refine congrArg ((uniform T.CtHash).bind ·) (funext fun cthStar => ?_)
      exact PMF.bind_comm (uniform T.SharedSecret) (uniform T.AeadKey) _
    have h3_pad :
        game3Dist cfg A b =
          (mlwrRealDist cfg.pke.keyCfg M).bind fun inst =>
            (uniform T.Msg).bind fun mStar =>
              cfg.pke.encSecretDist.bind fun rStar =>
                let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      (uniform T.SharedSecret).bind fun _ =>
                        let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                        let log := cfg.pubLog inst ctRaw pkhStar cthStar
                        ((A.run view).runRandom log).map Prod.fst := by
      unfold game3Dist
      refine congrArg ((mlwrRealDist cfg.pke.keyCfg M).bind ·) (funext fun inst => ?_)
      refine congrArg ((uniform T.Msg).bind ·) (funext fun mStar => ?_)
      refine congrArg (cfg.pke.encSecretDist.bind ·) (funext fun rStar => ?_)
      refine congrArg ((uniform T.PkHash).bind ·) (funext fun pkhStar => ?_)
      refine congrArg ((uniform T.CtHash).bind ·) (funext fun cthStar => ?_)
      refine congrArg ((uniform T.AeadKey).bind ·) (funext fun kStar => ?_)
      ext x
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform T.SharedSecret).tsum_coe, one_mul]
    rw [h25_comm, h3_pad]
    refine (pmfDist_bind_le _ _ _ _ fun inst =>
      pmfDist_bind_le _ _ _ _ fun mStar =>
      pmfDist_bind_le _ _ _ _ fun rStar =>
      pmfDist_bind_le _ _ _ _ fun pkhStar =>
      pmfDist_bind_le _ _ _ _ fun cthStar =>
      pmfDist_bind_le _ _ _ _ fun kStar =>
        hstep inst mStar rStar pkhStar cthStar kStar).trans ?_
    simp only [pmf_tsum_mul_const, le_rfl]
  exact (pmfDist_triangle _ (game25Dist cfg A b) _).trans (add_le_add h2a h2b)

/-! ## Game 3 → Game 4 (one-shot tight MLWR) and Game 4 → AEAD IND-CPA -/

/-- One-shot `M`-block MLWR distinguisher for replacing all `M` diversified public keys with
uniform in Game 3 (fixed bit `b`, zero factor-of-`M` loss). -/
noncomputable def game34KeysDist
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) : MLWRDistinguisher Matrix Sample M where
  run := fun inst =>
    (uniform T.Msg).bind fun mStar =>
      cfg.pke.encSecretDist.bind fun rStar =>
        let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- Single-secret (`1`-block) MLWR distinguisher for replacing the challenge KEM ciphertext
`ct*_X` with uniform after all `M` public keys are uniform (fixed bit `b`). -/
noncomputable def game34CtDist
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1 where
  run := fun ctInst =>
    (mlwrUniformDist Matrix Sample M).bind fun bg =>
      (uniform T.Msg).bind fun mStar =>
        let inst' : MLWRInstance Matrix Sample M :=
          (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1,
           Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2)
        let ctRaw : CtU × CtTag := ((ctInst.2 0).1, cfg.pke.maskMsg (ctInst.2 0).2 mStar)
        (uniform T.PkHash).bind fun pkhStar =>
          (uniform T.CtHash).bind fun cthStar =>
            (uniform T.AeadKey).bind fun kStar =>
              let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
              let log := cfg.pubLog inst' ctRaw pkhStar cthStar
              ((A.run view).runRandom log).map Prod.fst

/-- **Game 3 → Game 4 (one-shot tight MLWR key & ciphertext replacement).** For each challenge
bit `b`, replacing all `M` diversified public keys simultaneously in one `M`-block MLWR hop
(zero factor-of-`M` loss) and replacing `ct*_X` in one `1`-block MLWR hop transitions Game 3 to
Game 4.

Stepped through in the body. -/
theorem game34_hop_prob_le
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    pmfDist (game3Dist cfg A b) (game4Dist cfg A b) ≤
      mlwrAdvantage cfg.pke.keyCfg M (game34KeysDist cfg A b) +
      mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A b) := by
  -- One-shot `M`-block MLWR hop replaces all `M` keys simultaneously.
  have hHop1 :
      pmfDist (game3Dist cfg A b)
        ((mlwrUniformDist Matrix Sample M).bind (game34KeysDist cfg A b).run) =
      mlwrAdvantage cfg.pke.keyCfg M (game34KeysDist cfg A b) := rfl
  -- Uniform-PK Game 3 equals the real side of the `1`-block ciphertext MLWR hop.
  have hBridge :
      (mlwrUniformDist Matrix Sample M).bind (game34KeysDist cfg A b).run =
        (mlwrRealDist cfg.pke.encMlwrConfig 1).bind (game34CtDist cfg A b).run := by
    have hct :
        (mlwrRealDist cfg.pke.encMlwrConfig 1).bind (game34CtDist cfg A b).run =
          cfg.pke.encSecretDist.bind fun rStar =>
            (uniform (Matrix × Sample)).bind fun ab =>
              (mlwrUniformDist Matrix Sample M).bind fun bg =>
                (uniform T.Msg).bind fun mStar =>
                  let inst' : MLWRInstance Matrix Sample M :=
                    (Function.update bg.1 cfg.challengeIdx ab.1,
                     Function.update bg.2 cfg.challengeIdx ab.2)
                  let ctRaw := cfg.pke.encrypt ab.1 ab.2 rStar mStar
                  (uniform T.PkHash).bind fun pkhStar =>
                    (uniform T.CtHash).bind fun cthStar =>
                      (uniform T.AeadKey).bind fun kStar =>
                        let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                        let log := cfg.pubLog inst' ctRaw pkhStar cthStar
                        ((A.run view).runRandom log).map Prod.fst := by
      simp only [mlwrRealDist, game34CtDist, MKeyPkeScheme.encMlwrConfig, MKeyPkeScheme.encrypt,
        PMF.bind_bind, PMF.bind_map]
      refine congrArg (cfg.pke.encSecretDist.bind ·) (funext fun rStar => ?_)
      rw [← uniform_fin1_eval0 (α := Matrix × Sample), PMF.bind_map]
      rfl
    rw [hct]
    have hsub :
        (cfg.pke.encSecretDist.bind fun rStar =>
          (uniform (Matrix × Sample)).bind fun ab =>
            (mlwrUniformDist Matrix Sample M).bind fun bg =>
              (uniform T.Msg).bind fun mStar =>
                let inst' : MLWRInstance Matrix Sample M :=
                  (Function.update bg.1 cfg.challengeIdx ab.1,
                   Function.update bg.2 cfg.challengeIdx ab.2)
                let ctRaw := cfg.pke.encrypt ab.1 ab.2 rStar mStar
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                      let log := cfg.pubLog inst' ctRaw pkhStar cthStar
                      ((A.run view).runRandom log).map Prod.fst) =
        (cfg.pke.encSecretDist.bind fun rStar =>
          (mlwrUniformDist Matrix Sample M).bind fun inst =>
            (uniform T.Msg).bind fun mStar =>
              let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
              (uniform T.PkHash).bind fun pkhStar =>
                (uniform T.CtHash).bind fun cthStar =>
                  (uniform T.AeadKey).bind fun kStar =>
                    let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                    let log := cfg.pubLog inst ctRaw pkhStar cthStar
                    ((A.run view).runRandom log).map Prod.fst) := by
      refine congrArg (cfg.pke.encSecretDist.bind ·) (funext fun rStar => ?_)
      have hupd := mlwrUniformDist_update_pair (Matrix := Matrix) (Sample := Sample) cfg.challengeIdx
      conv_rhs => rw [← hupd]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Function.update_self]
    rw [hsub]
    simp only [game34KeysDist]
    calc ((mlwrUniformDist Matrix Sample M).bind fun inst =>
            (uniform T.Msg).bind fun mStar =>
              cfg.pke.encSecretDist.bind fun rStar => _)
        = ((mlwrUniformDist Matrix Sample M).bind fun inst =>
            cfg.pke.encSecretDist.bind fun rStar =>
              (uniform T.Msg).bind fun mStar => _) := by
            refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun inst => ?_)
            exact PMF.bind_comm (uniform T.Msg) cfg.pke.encSecretDist _
      _ = (cfg.pke.encSecretDist.bind fun rStar =>
            (mlwrUniformDist Matrix Sample M).bind fun inst =>
              (uniform T.Msg).bind fun mStar => _) :=
            PMF.bind_comm (mlwrUniformDist Matrix Sample M) cfg.pke.encSecretDist _
  -- Uniform side of `game34CtDist` equals `game4Dist` by bijectivity of `maskMsg`.
  have hIdealEq :
      (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind (game34CtDist cfg A b).run =
        game4Dist cfg A b := by
    have h1 :
        (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind (game34CtDist cfg A b).run =
          ((uniform (Matrix × Sample)).bind fun ab =>
            (mlwrUniformDist Matrix Sample M).bind fun bg =>
              (uniform T.Msg).bind fun mStar =>
                (uniform CtU).bind fun u =>
                  (uniform CtMask).bind fun w =>
                    let inst' : MLWRInstance Matrix Sample M :=
                      (Function.update bg.1 cfg.challengeIdx ab.1,
                       Function.update bg.2 cfg.challengeIdx ab.2)
                    let ctRaw : CtU × CtTag := (u, cfg.pke.maskMsg w mStar)
                    (uniform T.PkHash).bind fun pkhStar =>
                      (uniform T.CtHash).bind fun cthStar =>
                        (uniform T.AeadKey).bind fun kStar =>
                          let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                          let log := cfg.pubLog inst' ctRaw pkhStar cthStar
                          ((A.run view).runRandom log).map Prod.fst) := by
      conv_lhs => unfold mlwrUniformDist
      simp only [game34CtDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [← uniform_fin1_eval0 (α := Matrix × Sample), PMF.bind_map]
      refine congrArg ((uniform (Fin 1 → Matrix × Sample)).bind ·) (funext fun f => ?_)
      have hg :
          ((uniform (Fin 1 → CtU × CtMask)).bind fun g =>
            (mlwrUniformDist Matrix Sample M).bind fun bg =>
              (uniform T.Msg).bind fun mStar =>
                let inst' : MLWRInstance Matrix Sample M :=
                  (Function.update bg.1 cfg.challengeIdx (f 0).1,
                   Function.update bg.2 cfg.challengeIdx (f 0).2)
                let ctRaw : CtU × CtTag := ((g 0).1, cfg.pke.maskMsg (g 0).2 mStar)
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                      let log := cfg.pubLog inst' ctRaw pkhStar cthStar
                      ((A.run view).runRandom log).map Prod.fst) =
          ((uniform (CtU × CtMask)).bind fun uw =>
            (mlwrUniformDist Matrix Sample M).bind fun bg =>
              (uniform T.Msg).bind fun mStar =>
                let inst' : MLWRInstance Matrix Sample M :=
                  (Function.update bg.1 cfg.challengeIdx (f 0).1,
                   Function.update bg.2 cfg.challengeIdx (f 0).2)
                let ctRaw : CtU × CtTag := (uw.1, cfg.pke.maskMsg uw.2 mStar)
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                      let log := cfg.pubLog inst' ctRaw pkhStar cthStar
                      ((A.run view).runRandom log).map Prod.fst) := by
        rw [← uniform_fin1_eval0 (α := CtU × CtMask), PMF.bind_map]
        rfl
      change ((uniform (Fin 1 → CtU × CtMask)).bind fun g =>
        (mlwrUniformDist Matrix Sample M).bind fun bg =>
          (uniform T.Msg).bind fun mStar =>
            let inst' : MLWRInstance Matrix Sample M :=
              (Function.update bg.1 cfg.challengeIdx (f 0).1,
               Function.update bg.2 cfg.challengeIdx (f 0).2)
            let ctRaw : CtU × CtTag := ((g 0).1, cfg.pke.maskMsg (g 0).2 mStar)
            (uniform T.PkHash).bind fun pkhStar =>
              (uniform T.CtHash).bind fun cthStar =>
                (uniform T.AeadKey).bind fun kStar =>
                  let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                  let log := cfg.pubLog inst' ctRaw pkhStar cthStar
                  ((A.run view).runRandom log).map Prod.fst) = _
      rw [hg]
      rw [PMF.bind_comm (uniform (CtU × CtMask)) (mlwrUniformDist Matrix Sample M)]
      refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun bg => ?_)
      rw [PMF.bind_comm (uniform (CtU × CtMask)) (uniform T.Msg)]
      refine congrArg ((uniform T.Msg).bind ·) (funext fun mStar => ?_)
      rw [← uniform_prod_eq, PMF.bind_bind]
      simp [PMF.bind_map, Function.comp_def]
    rw [h1]
    have h2 :
        ((uniform (Matrix × Sample)).bind fun ab =>
          (mlwrUniformDist Matrix Sample M).bind fun bg =>
            (uniform T.Msg).bind fun mStar =>
              (uniform CtU).bind fun u =>
                (uniform CtMask).bind fun w =>
                  let inst' : MLWRInstance Matrix Sample M :=
                    (Function.update bg.1 cfg.challengeIdx ab.1,
                     Function.update bg.2 cfg.challengeIdx ab.2)
                  let ctRaw : CtU × CtTag := (u, cfg.pke.maskMsg w mStar)
                  (uniform T.PkHash).bind fun pkhStar =>
                    (uniform T.CtHash).bind fun cthStar =>
                      (uniform T.AeadKey).bind fun kStar =>
                        let view := cfg.toPublicView inst' ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                        let log := cfg.pubLog inst' ctRaw pkhStar cthStar
                        ((A.run view).runRandom log).map Prod.fst) =
        ((mlwrUniformDist Matrix Sample M).bind fun inst =>
          (uniform T.Msg).bind fun mStar =>
            (uniform CtU).bind fun u =>
              (uniform CtMask).bind fun w =>
                let ctRaw : CtU × CtTag := (u, cfg.pke.maskMsg w mStar)
                (uniform T.PkHash).bind fun pkhStar =>
                  (uniform T.CtHash).bind fun cthStar =>
                    (uniform T.AeadKey).bind fun kStar =>
                      let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                      let log := cfg.pubLog inst ctRaw pkhStar cthStar
                      ((A.run view).runRandom log).map Prod.fst) := by
      conv_rhs => rw [← mlwrUniformDist_update_pair (Matrix := Matrix) (Sample := Sample) cfg.challengeIdx]
      simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [h2]
    unfold game4Dist
    refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun inst => ?_)
    have h3 (mStar : T.Msg) (u : CtU) :
        ((uniform CtMask).bind fun w =>
          let ctRaw : CtU × CtTag := (u, cfg.pke.maskMsg w mStar)
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.AeadKey).bind fun kStar =>
                let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                let log := cfg.pubLog inst ctRaw pkhStar cthStar
                ((A.run view).runRandom log).map Prod.fst) =
        ((uniform CtTag).bind fun v =>
          let ctRaw : CtU × CtTag := (u, v)
          (uniform T.PkHash).bind fun pkhStar =>
            (uniform T.CtHash).bind fun cthStar =>
              (uniform T.AeadKey).bind fun kStar =>
                let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
                let log := cfg.pubLog inst ctRaw pkhStar cthStar
                ((A.run view).runRandom log).map Prod.fst) := by
      rw [← uniform_map_bijective (fun w => cfg.pke.maskMsg w mStar)
        (cfg.pke.maskMsg_bijective mStar), PMF.bind_map]
      rfl
    simp_rw [h3]
    ext x
    rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform T.Msg).tsum_coe, one_mul]
  -- Combine the key hop and ciphertext hop via the triangle inequality.
  refine (pmfDist_triangle _ ((mlwrUniformDist Matrix Sample M).bind (game34KeysDist cfg A b).run) _).trans ?_
  rw [hHop1, hBridge, ← hIdealEq]
  exact le_rfl

/-- State carried by the AEAD IND-CPA adversary built from Game 4: uniform `M`-block keys,
uniform challenge `ct*_X`, and public challenge hashes `(pkh*, cth*)`. -/
abbrev Game4AeadState (T : XiphosTypes) (Matrix Sample CtU CtTag : Type) (M : ℕ) :=
  MLWRInstance Matrix Sample M × (CtU × CtTag) × T.PkHash × T.CtHash

/-- AEAD IND-CPA adversary constructed from Game 4: samples uniform keys, uniform `ct*_X`, and
`(pkh*, cth*)` independently of the AEAD challenge key `k*`, and forwards the challenge
enclosing ciphertext `C*_enc` to `A`. -/
noncomputable def game4AeadAdversary
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    AeadIndCpaAdversary (Game4AeadState T Matrix Sample CtU CtTag M) T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist Matrix Sample M).bind fun inst =>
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
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    AeadIndCpaAdversary (Game4AeadState T Matrix Sample CtU CtTag M) T.Plaintext T.AeadCt where
  choose :=
    (mlwrRealDist cfg.pke.keyCfg M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        cfg.pke.encSecretDist.bind fun rStar =>
          let ctRaw := cfg.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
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
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    game4Dist cfg A b = aeadIndCpaGame cfg.aeadScheme (game4AeadAdversary cfg A) b := by
  simp [game4Dist, aeadIndCpaGame, game4AeadAdversary, Game234Config.aeadScheme,
    Game234Config.challengePt, PMF.bind_bind, PMF.bind_map, Function.comp_def]

omit [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] in
/-- Exact equality between Game 3 at bit `b` and `aeadIndCpaGame` of `game3AeadAdversary`. -/
theorem game3Dist_eq_aeadIndCpaGame
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) (b : Bool) :
    game3Dist cfg A b = aeadIndCpaGame cfg.aeadScheme (game3AeadAdversary cfg A) b := by
  simp [game3Dist, aeadIndCpaGame, game3AeadAdversary, Game234Config.aeadScheme,
    Game234Config.challengePt, PMF.bind_bind, PMF.bind_map, Function.comp_def]

omit [Fintype CtMask] [Nonempty CtMask] in
/-- **Game 4 reduces directly to AEAD IND-CPA.** In Game 4 the distinguishing gap between
`b = false` and `b = true` equals `aeadIndCpaAdvantage` of `game4AeadAdversary`. -/
theorem game4_aead_indCpa_prob_le
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    pmfDist (game4Dist cfg A false) (game4Dist cfg A true) ≤
      aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A) := by
  rw [game4Dist_eq_aeadIndCpaGame, game4Dist_eq_aeadIndCpaGame]
  exact le_rfl

/-! ## Combined Games 2 → 3 → 4 bounds -/

/-- **Combined Games 2 → 3 → 4 (left-or-right distinguishing gap through Game 4).** Composes:
- Game 2 → Game 3 (`game23_hop_prob_le` + `mKey_listOwCpa_prob_le`, zero factor-of-`M` loss),
- Game 3 → Game 4 (`game34_hop_prob_le`, one-shot `M`-block + `1`-block MLWR per challenge bit),
- Game 4 → AEAD IND-CPA (`game4_aead_indCpa_prob_le`),
for both `b = false` and `b = true`.

Stepped through in the body. -/
theorem game24_combined_prob_le
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
      (mlwrAdvantage cfg.pke.keyCfg M (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.keyCfg M (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A true)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A true))) +
      (mlwrAdvantage cfg.pke.keyCfg M (game34KeysDist cfg A false) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A false) +
       mlwrAdvantage cfg.pke.keyCfg M (game34KeysDist cfg A true) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A true)) +
      2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      2 * (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
      aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A) := by
  have h23_0 := (game23_hop_prob_le cfg A false).trans
    (add_le_add_left (mKey_listOwCpa_prob_le cfg.pke (game23OwCpaAdversary cfg A false)) _)
  have h23_1 := (game23_hop_prob_le cfg A true).trans
    (add_le_add_left (mKey_listOwCpa_prob_le cfg.pke (game23OwCpaAdversary cfg A true)) _)
  have h34_0 := game34_hop_prob_le cfg A false
  have h34_1 := game34_hop_prob_le cfg A true
  have h4 := game4_aead_indCpa_prob_le cfg A
  -- Chain `game2 false → game3 false → game4 false → game4 true → game3 true → game2 true`.
  have hchain :
      pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
        pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
        pmfDist (game3Dist cfg A false) (game4Dist cfg A false) +
        pmfDist (game4Dist cfg A false) (game4Dist cfg A true) +
        pmfDist (game3Dist cfg A true) (game4Dist cfg A true) +
        pmfDist (game2Dist cfg A true) (game3Dist cfg A true) := by
    calc pmfDist (game2Dist cfg A false) (game2Dist cfg A true)
        ≤ pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
            pmfDist (game3Dist cfg A false) (game2Dist cfg A true) :=
          pmfDist_triangle ..
      _ ≤ pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
            (pmfDist (game3Dist cfg A false) (game4Dist cfg A false) +
              pmfDist (game4Dist cfg A false) (game2Dist cfg A true)) := by
          gcongr; exact pmfDist_triangle ..
      _ ≤ pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
            (pmfDist (game3Dist cfg A false) (game4Dist cfg A false) +
              (pmfDist (game4Dist cfg A false) (game4Dist cfg A true) +
                pmfDist (game4Dist cfg A true) (game2Dist cfg A true))) := by
          gcongr; exact pmfDist_triangle ..
      _ ≤ pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
            (pmfDist (game3Dist cfg A false) (game4Dist cfg A false) +
              (pmfDist (game4Dist cfg A false) (game4Dist cfg A true) +
                (pmfDist (game4Dist cfg A true) (game3Dist cfg A true) +
                  pmfDist (game3Dist cfg A true) (game2Dist cfg A true)))) := by
          gcongr; exact pmfDist_triangle ..
      _ = _ := by
          rw [pmfDist_symm (game4Dist cfg A true) (game3Dist cfg A true),
              pmfDist_symm (game3Dist cfg A true) (game2Dist cfg A true)]
          ac_rfl
  refine hchain.trans ?_
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add h23_0 h34_0) h4) h34_1) h23_1
  refine hsum.trans ?_
  simp only [game23OwCpaAdversary, two_mul, ENNReal.add_div]
  exact le_of_eq (by ac_rfl)

/-- **Tight Games 2 → 3 → AEAD IND-CPA bound.** Since `k*` is already independent uniform in
Game 3, confidentiality of `C*_enc` follows immediately from `game3AeadAdversary` without
paying the extra Game 3 → Game 4 MLWR hops (which additionally establish ciphertext/key
anonymity in `game24_combined_prob_le`). -/
theorem game24_indCpa_tight_prob_le
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
      (mlwrAdvantage cfg.pke.keyCfg M (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.keyCfg M (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A true)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A true))) +
      2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
      2 * (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
      aeadIndCpaAdvantage cfg.aeadScheme (game3AeadAdversary cfg A) := by
  have h23_0 := (game23_hop_prob_le cfg A false).trans
    (add_le_add_left (mKey_listOwCpa_prob_le cfg.pke (game23OwCpaAdversary cfg A false)) _)
  have h23_1 := (game23_hop_prob_le cfg A true).trans
    (add_le_add_left (mKey_listOwCpa_prob_le cfg.pke (game23OwCpaAdversary cfg A true)) _)
  have h3 : pmfDist (game3Dist cfg A false) (game3Dist cfg A true) =
      aeadIndCpaAdvantage cfg.aeadScheme (game3AeadAdversary cfg A) := by
    rw [game3Dist_eq_aeadIndCpaGame, game3Dist_eq_aeadIndCpaGame]
    rfl
  have hchain :
      pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
        pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
        pmfDist (game3Dist cfg A false) (game3Dist cfg A true) +
        pmfDist (game2Dist cfg A true) (game3Dist cfg A true) := by
    calc pmfDist (game2Dist cfg A false) (game2Dist cfg A true)
        ≤ pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
            pmfDist (game3Dist cfg A false) (game2Dist cfg A true) :=
          pmfDist_triangle ..
      _ ≤ pmfDist (game2Dist cfg A false) (game3Dist cfg A false) +
            (pmfDist (game3Dist cfg A false) (game3Dist cfg A true) +
              pmfDist (game3Dist cfg A true) (game2Dist cfg A true)) := by
          gcongr; exact pmfDist_triangle ..
      _ = _ := by
          rw [pmfDist_symm (game3Dist cfg A true) (game2Dist cfg A true)]
          ac_rfl
  refine hchain.trans ?_
  rw [h3]
  have hsum := add_le_add (add_le_add h23_0 (le_refl (aeadIndCpaAdvantage cfg.aeadScheme (game3AeadAdversary cfg A)))) h23_1
  refine hsum.trans ?_
  simp only [game23OwCpaAdversary, two_mul, ENNReal.add_div]
  exact le_of_eq (by ac_rfl)

/-- **Bit-guessing corollary for Games 2 → 3 → 4.** Converts `game24_combined_prob_le` into an
upper bound on the adversary's challenge-bit guessing probability in Game 2. -/
theorem game24_guess_prob_le
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag M)
    (A : Game2Adversary T M) :
    (guessBitGame (game2Dist cfg A)) true ≤
      (2 : ℝ≥0∞)⁻¹ +
      (2 : ℝ≥0∞)⁻¹ *
        ((mlwrAdvantage cfg.pke.keyCfg M (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
          mlwrAdvantage cfg.pke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
          mlwrAdvantage cfg.pke.keyCfg M (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A true)) +
          mlwrAdvantage cfg.pke.encMlwrConfig 1 (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A true))) +
         (mlwrAdvantage cfg.pke.keyCfg M (game34KeysDist cfg A false) +
          mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A false) +
          mlwrAdvantage cfg.pke.keyCfg M (game34KeysDist cfg A true) +
          mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A true)) +
         2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / Fintype.card T.Msg +
         2 * (A.q .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
         aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A)) := by
  have h := guessBit_le_half_add_half_pmfDist (game2Dist cfg A false) (game2Dist cfg A true)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right (game24_combined_prob_le cfg A) _) _)
  simpa [guessBitGame] using h

end Games

end Xiphos.Security
