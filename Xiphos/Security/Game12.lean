module

public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model
public import Xiphos.Security.Game01

@[expose] public section

/-!
# Game 1 → Game 2 and Theorem 1 (Berik U-12 Zero-`s` Leakage)

This module formalizes the **Game 1 → Game 2** hop of the `M`-diversifier IND-CCA2 + U-12
reduction for Xiphos (`docs/draft-str4d-xiphos.md` and
`ref/xiphos-zcash-prototype/FINDINGS.md`, U-12).

In Game 1, `O_Dec^{U12}` uses the shared Xiphos secret vector `s` to run Kopis PKE decryption and
re-encryption. In Game 2, `O_Dec^{U12}` is replaced by the **secret-free decryption simulator**
`simDecapU12`, which uses only the published diversified keys `pubKeys`, the classical incoming
viewing key `ivk_c`, and the adversary's random-oracle queries — with **zero access to `s`**.

## Reduction form and what is proven

We follow the breaks-as-computed-data discipline:

* `simDecapU12` and `simDecapU12Oracle`: the computable secret-free decryption simulator (its
  signature takes no `T.SecretVec`).
* `Game12Break`: non-fabricable break data covering every possible discrepancy between real
  `O_Dec^{U12}` and `simDecapU12`:
  - `ctCollision` (`Collision O .H_ct queries`),
  - `pkCollision` (`Collision O .H_pk queries`),
  - `unpubBreak` (unpublished diversifier or unqueried `H_FO` hit passing Stage-1 AEAD and FO
    re-encryption),
  - `forgeBreak` (unqueried `H_KDF` or `H_ss` hit passing Stage-1 AEAD and FO re-encryption),
  - `dfrWitness` (honest Kopis PKE decryption failure on an `H_FO` query in `queries`).
* `game12Reduction` and `game12CcaReduction`: computable plain `def`s (pin-ready for
  `assert_computable +choice`, with `Classical.choice` entering only via erased `XiphosTypes`
  fields) extracting a `Game12Break` whenever real `O_Dec^{U12}` and `simDecapU12` disagree on a
  single query or an adaptive `CcaAdversary` run.
* `u12_sim_eq_real_of_no_break` and `u12_cca_sim_eq_real_of_no_break`: deterministic Berik U-12
  simulation equivalence — conditioned on no `Game12Break`, `simDecapU12` reproduces all three
  U-12 outcomes (`botStage1`, `botStage2`, `note`) identically with zero access to `s`, even when
  the adversary holds `ivk_c`.
* `runRandom_bind`, `runRandom_fst_bind_fresh_eq`, `runRandom_bind_const_fst_eq`, and
  `runRandom_bind_diff_le`: eager/lazy sampling invariance and sequential coupling lemmas for
  `MultiOracleComp.runRandom`.
* `game12_ctCollision_prob_le`, `game12_pkCollision_prob_le`, `game12_dfr_prob_le`,
  `game12_hop_prob_le`, and **Theorem 1 (`u12_zero_s_leakage_prob_le`)**: ROM probability bounds
  for Game 1 → Game 2 over fully adaptive `CcaAdversary` executions with budget `(qRO, qD)`,
  proving that U-12's `botStage2` vs `note` distinction leaks zero additional information about
  `s` beyond baseline Kopis honest DFR and negligible ROM/AEAD/spreadness terms.
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle
open scoped ENNReal

/-! ## Computable collision finder -/

/-- Scan a query list for an entry to oracle `i` colliding with `(x, O i x)`. -/
def findCollisionWith? {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, DecidableEq (spec.range i)]
    (O : spec.Tables) (i : ι) (x : spec.domain i) :
    (qs : List spec.Query) → Option { y : spec.domain i // x ≠ y ∧ O i x = O i y ∧ ⟨i, y⟩ ∈ qs }
  | [] => none
  | ⟨j, y⟩ :: rest =>
    if hj : j = i then
      let y' : spec.domain i := hj ▸ y
      if hne : x ≠ y' then
        if heq : O i x = O i y' then
          some ⟨y', hne, heq, by subst hj; exact List.mem_cons_self⟩
        else
          (findCollisionWith? O i x rest).map fun ⟨z, hne', heq', hmem⟩ =>
            ⟨z, hne', heq', List.mem_cons_of_mem _ hmem⟩
      else
        (findCollisionWith? O i x rest).map fun ⟨z, hne', heq', hmem⟩ =>
          ⟨z, hne', heq', List.mem_cons_of_mem _ hmem⟩
    else
      (findCollisionWith? O i x rest).map fun ⟨z, hne', heq', hmem⟩ =>
        ⟨z, hne', heq', List.mem_cons_of_mem _ hmem⟩

/-- Computably find a `Collision O i qs` inside a finite query list, if one exists. -/
def findCollision? {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, DecidableEq (spec.range i)]
    (O : spec.Tables) (i : ι) : (qs : List spec.Query) → Option (Collision O i qs)
  | [] => none
  | ⟨j, x⟩ :: rest =>
    if hj : j = i then
      let x' : spec.domain i := hj ▸ x
      match findCollisionWith? O i x' rest with
      | some ⟨y, hne, heq, hmem⟩ =>
        some ⟨x', y, hne, heq, by subst hj; exact List.mem_cons_self, List.mem_cons_of_mem _ hmem⟩
      | none =>
        (findCollision? O i rest).map fun c =>
          c.mono (List.subset_cons_of_subset _ (List.Subset.refl _))
    else
      (findCollision? O i rest).map fun c =>
        c.mono (List.subset_cons_of_subset _ (List.Subset.refl _))

/-! ## Secret-free decryption simulator (`simDecapU12`) -/

/-- Check whether a specific published key `pubKeys j` and message `m` (whose `H_FO` point is in
`queries`) satisfies both FO re-encryption to `q.ctX` and Stage-1 AEAD decryption recovering
diversifier `(pubKeys j).1`. Takes zero access to `s`. -/
def matchSimKey? {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T)
    (m : T.Msg) (pkh : T.PkHash) : List (Fin M) → Option (Fin M × T.Plaintext)
  | [] => none
  | j :: rest =>
    let (dJ, pkJ) := pubKeys j
    if O .H_pk pkJ = pkh then
      let r := O .H_FO (m, pkh)
      if alg.pkeEncrypt r pkJ m = q.ctX then
        let cth := O .H_ct q.ctX
        let ssX := O .H_ss (m, cth)
        let ecdhSS := alg.kaAgree ivkC q.epk
        let kEnc := O .H_KDF (ecdhSS, q.epk, ssX)
        match alg.aeadDecrypt kEnc q.aeadCt with
        | some pt =>
          if alg.extractDiv pt = dJ then some (j, pt)
          else matchSimKey? alg pubKeys ivkC O q m pkh rest
        | none => matchSimKey? alg pubKeys ivkC O q m pkh rest
      else matchSimKey? alg pubKeys ivkC O q m pkh rest
    else matchSimKey? alg pubKeys ivkC O q m pkh rest

/-- Soundness of `matchSimKey?`: any returned `(j, pt)` witnesses matching `H_pk`, FO
re-encryption, Stage-1 AEAD decryption, and diversifier equality. -/
theorem matchSimKey_some {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {q : DecapQuery T}
    {m : T.Msg} {pkh : T.PkHash} {js : List (Fin M)} {j : Fin M} {pt : T.Plaintext}
    (h : matchSimKey? alg pubKeys ivkC O q m pkh js = some (j, pt)) :
    j ∈ js ∧
    O .H_pk (pubKeys j).2 = pkh ∧
    alg.pkeEncrypt (O .H_FO (m, pkh)) (pubKeys j).2 m = q.ctX ∧
    alg.aeadDecrypt
      (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt = some pt ∧
    alg.extractDiv pt = (pubKeys j).1 := by
  induction js with
  | nil => simp [matchSimKey?] at h
  | cons j₀ rest ih =>
    simp only [matchSimKey?] at h
    by_cases hpkh : O .H_pk (pubKeys j₀).2 = pkh
    · rw [ite_eq_left hpkh] at h
      by_cases hct : alg.pkeEncrypt (O .H_FO (m, pkh)) (pubKeys j₀).2 m = q.ctX
      · rw [ite_eq_left hct] at h
        rcases Option.eq_none_or_eq_some (alg.aeadDecrypt
            (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt) with
            haead | ⟨pt₀, haead⟩
        · rw [haead] at h
          dsimp only at h
          obtain ⟨hmem, h1, h2, h3, h4⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hmem, h1, h2, h3, h4⟩
        · rw [haead] at h
          dsimp only at h
          by_cases hdiv : alg.extractDiv pt₀ = (pubKeys j₀).1
          · rw [ite_eq_left hdiv] at h
            cases h
            exact ⟨List.mem_cons_self, hpkh, hct, haead, hdiv⟩
          · rw [ite_eq_right hdiv] at h
            obtain ⟨hmem, h1, h2, h3, h4⟩ := ih h
            exact ⟨List.mem_cons_of_mem _ hmem, h1, h2, h3, h4⟩
      · rw [ite_eq_right hct] at h
        obtain ⟨hmem, h1, h2, h3, h4⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hmem, h1, h2, h3, h4⟩
    · rw [ite_eq_right hpkh] at h
      obtain ⟨hmem, h1, h2, h3, h4⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, h1, h2, h3, h4⟩

/-- Completeness of `matchSimKey?`: if `matchSimKey?` returns `none`, no `j ∈ js` satisfies the
four Stage-1 matching equations. -/
theorem matchSimKey_none {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {q : DecapQuery T}
    {m : T.Msg} {pkh : T.PkHash} {js : List (Fin M)}
    (h : matchSimKey? alg pubKeys ivkC O q m pkh js = none) :
    ∀ j ∈ js, ∀ pt : T.Plaintext,
      O .H_pk (pubKeys j).2 = pkh →
      alg.pkeEncrypt (O .H_FO (m, pkh)) (pubKeys j).2 m = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt = some pt →
      alg.extractDiv pt = (pubKeys j).1 → False := by
  induction js with
  | nil => intro j hj; cases hj
  | cons j₀ rest ih =>
    intro j hj pt hpkh hct haead hdiv
    simp only [matchSimKey?] at h
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [ite_eq_left hpkh, ite_eq_left hct, haead] at h
      dsimp only at h
      rw [ite_eq_left hdiv] at h
      cases h
    · by_cases h1 : O .H_pk (pubKeys j₀).2 = pkh
      · rw [ite_eq_left h1] at h
        by_cases h2 : alg.pkeEncrypt (O .H_FO (m, pkh)) (pubKeys j₀).2 m = q.ctX
        · rw [ite_eq_left h2] at h
          cases ha : alg.aeadDecrypt
              (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt with
          | none =>
            rw [ha] at h
            exact ih h j hj' pt hpkh hct haead hdiv
          | some pt₀ =>
            rw [ha] at h
            dsimp only at h
            by_cases h3 : alg.extractDiv pt₀ = (pubKeys j₀).1
            · rw [ite_eq_left h3] at h; cases h
            · rw [ite_eq_right h3] at h
              exact ih h j hj' pt hpkh hct haead hdiv
        · rw [ite_eq_right h2] at h
          exact ih h j hj' pt hpkh hct haead hdiv
      · rw [ite_eq_right h1] at h
        exact ih h j hj' pt hpkh hct haead hdiv

/-- Scan `queries` for an `H_FO` entry matching a published key `pubKeys j` and Stage-1 decryption
of `q`. Takes zero access to `s`. -/
def findSimCandidate? {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T) :
    List (xiphosOracleSpec T).Query → Option (Fin M × T.Msg × T.Plaintext)
  | [] => none
  | ⟨.H_FO, (m, pkh)⟩ :: rest =>
    match matchSimKey? alg pubKeys ivkC O q m pkh (List.finRange M) with
    | some (j, pt) => some (j, m, pt)
    | none => findSimCandidate? alg pubKeys ivkC O q rest
  | _ :: rest => findSimCandidate? alg pubKeys ivkC O q rest

/-- Soundness of `findSimCandidate?`: any returned `(j, m, pt)` comes from an explicit `H_FO` query
in `queries` and satisfies all Stage-1 acceptance conditions. -/
theorem findSimCandidate_some {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {q : DecapQuery T}
    {queries : List (xiphosOracleSpec T).Query} {j : Fin M} {m : T.Msg} {pt : T.Plaintext}
    (h : findSimCandidate? alg pubKeys ivkC O q queries = some (j, m, pt)) :
    ⟨.H_FO, (m, O .H_pk (pubKeys j).2)⟩ ∈ queries ∧
    alg.pkeEncrypt (O .H_FO (m, O .H_pk (pubKeys j).2)) (pubKeys j).2 m = q.ctX ∧
    alg.aeadDecrypt
      (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt = some pt ∧
    alg.extractDiv pt = (pubKeys j).1 := by
  induction queries with
  | nil => simp [findSimCandidate?] at h
  | cons entry rest ih =>
    obtain ⟨i, t⟩ := entry
    cases i with
    | H_FO =>
      obtain ⟨m₀, pkh₀⟩ := t
      simp only [findSimCandidate?] at h
      cases hm : matchSimKey? alg pubKeys ivkC O q m₀ pkh₀ (List.finRange M) with
      | some jp =>
        rw [hm] at h
        obtain ⟨j₀, pt₀⟩ := jp
        cases h
        obtain ⟨-, hpkh, hct, haead, hdiv⟩ := matchSimKey_some hm
        refine ⟨?_, ?_, haead, hdiv⟩
        · rw [hpkh]; exact List.mem_cons_self
        · rwa [hpkh]
      | none =>
        rw [hm] at h
        obtain ⟨hmem, hct, haead, hdiv⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hmem, hct, haead, hdiv⟩
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      simp only [findSimCandidate?] at h
      obtain ⟨hmem, hct, haead, hdiv⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, hct, haead, hdiv⟩

/-- Completeness of `findSimCandidate?`: when `findSimCandidate?` returns `none`, no `H_FO` query
in `queries` matches any published key `pubKeys j` on Stage 1. -/
theorem findSimCandidate_none {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {q : DecapQuery T}
    {queries : List (xiphosOracleSpec T).Query}
    (h : findSimCandidate? alg pubKeys ivkC O q queries = none) :
    ∀ (j : Fin M) (m : T.Msg) (pt : T.Plaintext),
      ⟨.H_FO, (m, O .H_pk (pubKeys j).2)⟩ ∈ queries →
      alg.pkeEncrypt (O .H_FO (m, O .H_pk (pubKeys j).2)) (pubKeys j).2 m = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt = some pt →
      alg.extractDiv pt = (pubKeys j).1 → False := by
  induction queries with
  | nil => intro _ _ _ hmem; cases hmem
  | cons entry rest ih =>
    intro j m pt hmem hct haead hdiv
    obtain ⟨i, t⟩ := entry
    cases i with
    | H_FO =>
      obtain ⟨m₀, pkh₀⟩ := t
      simp only [findSimCandidate?] at h
      cases hm : matchSimKey? alg pubKeys ivkC O q m₀ pkh₀ (List.finRange M) with
      | some jp => rw [hm] at h; cases h
      | none =>
        rw [hm] at h
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq
          exact matchSimKey_none hm j (List.mem_finRange j) pt rfl hct haead hdiv
        · exact ih h j m pt hmem' hct haead hdiv
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      simp only [findSimCandidate?] at h
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
      · exact ih h j m pt hmem' hct haead hdiv

/-- **Secret-free decryption simulator `simDecapU12` (Game 2).** Simulates all three U-12 outcomes
(`botStage1`, `botStage2`, `note`) using ONLY `pubKeys`, classical `ivk_c`, and oracle tables on
`queries` — with **zero access to the Xiphos secret vector `s`**. -/
def simDecapU12 {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (queries : List (xiphosOracleSpec T).Query)
    (q : DecapQuery T) : U12Outcome T.Note :=
  match findSimCandidate? alg pubKeys ivkC O q queries with
  | none => .botStage1
  | some (_, _, pt) =>
    match alg.checkNote ivkC q.epk pt with
    | none => .botStage2
    | some n => .note n

/-- Guarded secret-free `O_Dec^{U12}` simulator rejecting the challenge tuple with `botStage1`. -/
def simDecapU12Oracle {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (O : (xiphosOracleSpec T).Tables) (queries : List (xiphosOracleSpec T).Query)
    (q : DecapQuery T) : U12Outcome T.Note :=
  if q = challenge then .botStage1 else simDecapU12 alg pubKeys ivkC O queries q

/-! ## Non-fabricable `Game12Break` and computable reductions -/

/-- Explicit non-fabricable break data certifying a discrepancy between real `O_Dec^{U12}` and the
secret-free simulator `simDecapU12`. Every constructor carries either query-list membership or
concrete Stage-1 acceptance / PKE failure witnesses that cannot be fabricated standalone. -/
inductive Game12Break {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed) (pubKeys : Fin M → T.Div × T.Pk)
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables)
    (queries : List (xiphosOracleSpec T).Query) (q : DecapQuery T) where
  /-- Explicit collision of `H_ct` among `queries`. -/
  | ctCollision (c : Collision O .H_ct queries)
  /-- Explicit collision of `H_pk` among `queries`. -/
  | pkCollision (c : Collision O .H_pk queries)
  /-- Unpublished diversified key encapsulation or unqueried `H_FO` hit: Stage-1 AEAD and FO
  re-encryption succeed on `q`, yet either the recovered diversifier `d` was never published among
  `pubKeys` or `(m, pkh_d)` was never queried to `H_FO`. -/
  | unpubBreak (d : T.Div) (m : T.Msg) (pt : T.Plaintext)
      (hm : m = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt = some pt)
      (hdiv : alg.extractDiv pt = d)
      (hreenc : alg.pkeEncrypt
        (O .H_FO (m, O .H_pk (alg.derivePk s (rhoIndep d))))
        (alg.derivePk s (rhoIndep d)) m = q.ctX)
      (hreason : (∀ j : Fin M, (pubKeys j).1 ≠ d) ∨
        ⟨.H_FO, (m, O .H_pk (alg.derivePk s (rhoIndep d)))⟩ ∉ queries)
  /-- Stage-1 AEAD forgery or unqueried `H_KDF` / `H_ss` hit: Stage-1 AEAD and FO re-encryption
  succeed on `q` even though the derived `H_KDF` or `H_ss` point was not queried in `queries`. -/
  | forgeBreak (d : T.Div) (m : T.Msg) (pt : T.Plaintext)
      (hm : m = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt = some pt)
      (hdiv : alg.extractDiv pt = d)
      (hreenc : alg.pkeEncrypt
        (O .H_FO (m, O .H_pk (alg.derivePk s (rhoIndep d))))
        (alg.derivePk s (rhoIndep d)) m = q.ctX)
      (hunqueried :
        ⟨.H_KDF, (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))⟩ ∉ queries ∨
        ⟨.H_ss, (m, O .H_ct q.ctX)⟩ ∉ queries)
  /-- Honest Kopis PKE decryption failure witness: an `H_FO` query in `queries` for published key
  `pubKeys j` encrypts `m` to `q.ctX`, yet `pkeDecrypt s` fails to recover `m`. -/
  | dfrWitness (j : Fin M) (m : T.Msg)
      (mem_fo : ⟨.H_FO, (m, O .H_pk (pubKeys j).2)⟩ ∈ queries)
      (hct : alg.pkeEncrypt (O .H_FO (m, O .H_pk (pubKeys j).2)) (pubKeys j).2 m = q.ctX)
      (hfail : alg.pkeDecrypt s
        (alg.pkeEncrypt (O .H_FO (m, O .H_pk (pubKeys j).2)) (pubKeys j).2 m) ≠ m)

/-- Computable helper finding an index `j : Fin M` with `(pubKeys j).1 = d`, if one exists. -/
def findPublishedDiv? {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk) (d : T.Div) :
    List (Fin M) → Option { j : Fin M // (pubKeys j).1 = d }
  | [] => none
  | j :: rest =>
    if h : (pubKeys j).1 = d then some ⟨j, h⟩ else findPublishedDiv? pubKeys d rest

/-- If `findPublishedDiv?` returns `none`, then no `j ∈ js` has `(pubKeys j).1 = d`. -/
theorem findPublishedDiv_none {T : XiphosTypes} {M : ℕ} {pubKeys : Fin M → T.Div × T.Pk}
    {d : T.Div} {js : List (Fin M)}
    (h : findPublishedDiv? pubKeys d js = none) :
    ∀ j ∈ js, (pubKeys j).1 ≠ d := by
  induction js with
  | nil => intro j hj; cases hj
  | cons j₀ rest ih =>
    intro j hj
    simp only [findPublishedDiv?] at h
    by_cases heq : (pubKeys j₀).1 = d
    · rw [dite_eq_left heq] at h; cases h
    · rw [dite_eq_right heq] at h
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq
      · exact ih h j hj'

/-- **Game 1 → Game 2 computable reduction.** Whenever real `O_Dec^{U12}` disagrees with the
secret-free simulator `simDecapU12` on a query `q`, computably extracts a concrete `Game12Break`
(pin-ready for `assert_computable +choice`, with choice entering only via erased `XiphosTypes`
fields). -/
def game12Reduction {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoIndep (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables)
    (queries : List (xiphosOracleSpec T).Query) (q : DecapQuery T)
    (hne : decapU12With alg s rhoIndep ivkC O q ≠
      simDecapU12 alg pubKeys ivkC O queries q) :
    Game12Break alg s rhoIndep pubKeys ivkC O queries q :=
  match findCollision? O .H_ct queries with
  | some c => .ctCollision c
  | none =>
    match findCollision? O .H_pk queries with
    | some c => .pkCollision c
    | none =>
      match hcand : findSimCandidate? alg pubKeys ivkC O q queries with
      | some (j, mSim, ptSim) =>
        -- Case 1: simulator found a matching candidate `(j, mSim)`; if `pkeDecrypt s q.ctX = mSim`,
        -- real and simulated outcomes would coincide, so this is a concrete Kopis DFR witness.
        let hinfo := findSimCandidate_some hcand
        let hmem : ⟨.H_FO, (mSim, O .H_pk (pubKeys j).2)⟩ ∈ queries := hinfo.1
        let hct : alg.pkeEncrypt (O .H_FO (mSim, O .H_pk (pubKeys j).2)) (pubKeys j).2 mSim = q.ctX :=
          hinfo.2.1
        let haead := hinfo.2.2.1
        let hdiv := hinfo.2.2.2
        have hfail : alg.pkeDecrypt s
            (alg.pkeEncrypt (O .H_FO (mSim, O .H_pk (pubKeys j).2)) (pubKeys j).2 mSim) ≠ mSim := by
          intro hrec
          apply hne
          have hm : alg.pkeDecrypt s q.ctX = mSim := by rw [← hct]; exact hrec
          have hpk : alg.derivePk s (rhoIndep (alg.extractDiv ptSim)) = (pubKeys j).2 := by
            rw [hdiv, ← hpub j]
          dsimp only [decapU12With, simDecapU12]
          rw [hcand, hm, haead]
          dsimp only
          rw [hpk, hct]
          exact ite_eq_left rfl
        .dfrWitness j mSim hmem hct hfail
      | none =>
        -- Case 2: simulator returned `botStage1`, so real `O_Dec^{U12}` must have passed Stage 1.
        let mReal := alg.pkeDecrypt s q.ctX
        let cth := O .H_ct q.ctX
        let ssReal := O .H_ss (mReal, cth)
        let ecdhSS := alg.kaAgree ivkC q.epk
        let kReal := O .H_KDF (ecdhSS, q.epk, ssReal)
        match haead : alg.aeadDecrypt kReal q.aeadCt with
        | none =>
          False.elim (hne (by simp [decapU12With, simDecapU12, hcand, mReal, cth, ssReal, ecdhSS,
            kReal, haead]))
        | some ptReal =>
          let dReal := alg.extractDiv ptReal
          let pkReal := alg.derivePk s (rhoIndep dReal)
          let pkhReal := O .H_pk pkReal
          have hreenc : alg.pkeEncrypt (O .H_FO (mReal, pkhReal)) pkReal mReal = q.ctX := by
            by_contra hctne
            apply hne
            have hne' : q.ctX ≠ alg.pkeEncrypt (O .H_FO (mReal, pkhReal)) pkReal mReal :=
              Ne.symm hctne
            simp [decapU12With, simDecapU12, hcand, mReal, cth, ssReal, ecdhSS, kReal, haead,
              dReal, pkReal, pkhReal, hne']
          if hKdfMem : (⟨.H_KDF, (ecdhSS, q.epk, ssReal)⟩ : (xiphosOracleSpec T).Query) ∈ queries then
            if hSsMem : (⟨.H_ss, (mReal, cth)⟩ : (xiphosOracleSpec T).Query) ∈ queries then
              if hFoMem : (⟨.H_FO, (mReal, pkhReal)⟩ : (xiphosOracleSpec T).Query) ∈ queries then
                match hpubDiv : findPublishedDiv? pubKeys dReal (List.finRange M) with
                | some ⟨j, hj⟩ =>
                  -- Contradiction: `(j, mReal, ptReal)` satisfies every condition of
                  -- `findSimCandidate?`, refuting `hcand = none`.
                  False.elim <| by
                    have hpkj : (pubKeys j).2 = pkReal := by rw [hpub j, hj]
                    exact findSimCandidate_none hcand j mReal ptReal
                      (by rwa [hpkj]) (by rwa [hpkj]) haead hj.symm
                | none =>
                  .unpubBreak dReal mReal ptReal rfl haead rfl hreenc
                    (Or.inl fun j => findPublishedDiv_none hpubDiv j (List.mem_finRange j))
              else
                .unpubBreak dReal mReal ptReal rfl haead rfl hreenc (Or.inr hFoMem)
            else
              .forgeBreak dReal mReal ptReal rfl haead rfl hreenc (Or.inr hSsMem)
          else
            .forgeBreak dReal mReal ptReal rfl haead rfl hreenc (Or.inl hKdfMem)

/-- **Deterministic Berik U-12 simulation equivalence.** Conditioned on no `Game12Break`, real
`O_Dec^{U12}` and the secret-free simulator `simDecapU12` produce identical 3-outcome U-12
observables (`botStage1`, `botStage2`, and `note`) on `q`, even though `simDecapU12` has zero
access to `s` and the adversary holds `ivk_c`. -/
theorem u12_sim_eq_real_of_no_break {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoIndep (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables)
    (queries : List (xiphosOracleSpec T).Query) (q : DecapQuery T)
    (hno : IsEmpty (Game12Break alg s rhoIndep pubKeys ivkC O queries q)) :
    decapU12With alg s rhoIndep ivkC O q = simDecapU12 alg pubKeys ivkC O queries q := by
  by_contra hne
  exact hno.false (game12Reduction alg s rhoIndep pubKeys hpub ivkC O queries q hne)

/-! ## Adaptive CCA2 fixed-table execution and computable reduction -/

/-- Run an adaptive `CcaAdversary` against fixed oracle tables `O` and the real `O_Dec^{U12}`
decryption oracle. -/
def runCcaRealTables {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T) (O : (xiphosOracleSpec T).Tables) : CcaAdversary T α → α
  | .pure a => a
  | .roQuery i t k => runCcaRealTables alg s rhoIndep ivkC challenge O (k (O i t))
  | .decQuery dq k =>
    let out := decapU12Oracle alg s rhoIndep ivkC challenge O dq
    runCcaRealTables alg s rhoIndep ivkC challenge O (k out)

/-- Run an adaptive `CcaAdversary` against fixed oracle tables `O` and the secret-free simulator
`simDecapU12Oracle`, tracking the adversary's direct RO query list `advQueries` (zero access to
`s`). -/
def runCcaSimTables {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T) (O : (xiphosOracleSpec T).Tables) :
    CcaAdversary T α → List (xiphosOracleSpec T).Query → α
  | .pure a, _ => a
  | .roQuery i t k, advQueries =>
    runCcaSimTables alg pubKeys ivkC challenge O (k (O i t)) (⟨i, t⟩ :: advQueries)
  | .decQuery dq k, advQueries =>
    let out := simDecapU12Oracle alg pubKeys ivkC challenge O advQueries dq
    runCcaSimTables alg pubKeys ivkC challenge O (k out) advQueries

/-- **Adaptive Game 1 → Game 2 computable reduction.** Whenever an adaptive `CcaAdversary`
distinguishes the real `O_Dec^{U12}` oracle from the secret-free simulator `simDecapU12Oracle` on
fixed oracle tables `O`, computably extracts the first decryption query `q`, the adversary's query
prefix `qs`, and a concrete `Game12Break` at `(q, qs)` (pin-ready for `assert_computable +choice`,
with choice entering only via erased `XiphosTypes` fields). -/
def game12CcaReduction {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoIndep (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (O : (xiphosOracleSpec T).Tables)
    (A : CcaAdversary T α) (advQueries : List (xiphosOracleSpec T).Query)
    (hne : runCcaRealTables alg s rhoIndep ivkC challenge O A ≠
      runCcaSimTables alg pubKeys ivkC challenge O A advQueries) :
    Σ (q : DecapQuery T) (qs : List (xiphosOracleSpec T).Query),
      Game12Break alg s rhoIndep pubKeys ivkC O qs q :=
  match A, hne with
  | .pure _, hne => absurd rfl hne
  | .roQuery i t k, hne =>
    game12CcaReduction alg s rhoIndep pubKeys hpub ivkC challenge O (k (O i t))
      (⟨i, t⟩ :: advQueries) hne
  | .decQuery dq k, hne =>
    if hch : dq = challenge then
      have hne' : runCcaRealTables alg s rhoIndep ivkC challenge O (k .botStage1) ≠
          runCcaSimTables alg pubKeys ivkC challenge O (k .botStage1) advQueries := by
        simpa [runCcaRealTables, runCcaSimTables, decapU12Oracle, simDecapU12Oracle, hch] using hne
      game12CcaReduction alg s rhoIndep pubKeys hpub ivkC challenge O (k .botStage1)
        advQueries hne'
    else
      let outReal := decapU12With alg s rhoIndep ivkC O dq
      let outSim := simDecapU12 alg pubKeys ivkC O advQueries dq
      if hout : outReal = outSim then
        have hne' : runCcaRealTables alg s rhoIndep ivkC challenge O (k outReal) ≠
            runCcaSimTables alg pubKeys ivkC challenge O (k outReal) advQueries := by
          simpa [runCcaRealTables, runCcaSimTables, decapU12Oracle, simDecapU12Oracle, hch,
            outReal, outSim, hout] using hne
        game12CcaReduction alg s rhoIndep pubKeys hpub ivkC challenge O (k outReal)
          advQueries hne'
      else
        ⟨dq, advQueries, game12Reduction alg s rhoIndep pubKeys hpub ivkC O advQueries dq hout⟩

/-- Contrapositive of `game12CcaReduction`: if no decryption query and adversary query prefix admits
a `Game12Break`, then an adaptive `CcaAdversary` gets identical outputs from real `O_Dec^{U12}` and
secret-free `simDecapU12Oracle`. -/
theorem u12_cca_sim_eq_real_of_no_break {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoIndep (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) (O : (xiphosOracleSpec T).Tables)
    (A : CcaAdversary T α)
    (hno : ∀ q qs, IsEmpty (Game12Break alg s rhoIndep pubKeys ivkC O qs q)) :
    runCcaRealTables alg s rhoIndep ivkC challenge O A =
      runCcaSimTables alg pubKeys ivkC challenge O A [] := by
  by_contra hne
  obtain ⟨q, qs, b⟩ := game12CcaReduction alg s rhoIndep pubKeys hpub ivkC challenge O A [] hne
  exact (hno q qs).false b

/-! ## Eager/lazy invariance and sequential coupling for `runRandom` -/

section RunRandomInvariance

universe u

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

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
      congr 1
      funext r
      exact ih r _

/-- Helper: mapping a function over `PMF.pure`. -/
private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map, PMF.pure_bind]

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- Helper: `dlookup` skips a cons entry with a distinct key. -/
private theorem dlookup_cons_ne' {a b : spec.Query} {v : spec.range b.1} {l : spec.Log}
    (h : a ≠ b) : (⟨b, v⟩ :: l).dlookup a = l.dlookup a := by
  simp [List.dlookup, h.symm]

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
      congr 1
      funext r
      refine ih r fun x => ?_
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
    · subst hxt
      simp only [MultiOracleComp.runRandom, hnone, List.dlookup_cons_eq, PMF.map_bind]
    · simp only [MultiOracleComp.runRandom]
      have hcons (r : spec.range x.1) :
          (⟨x, r⟩ :: log).dlookup ⟨i, t⟩ = log.dlookup ⟨i, t⟩ :=
        dlookup_cons_ne' hxt
      simp_rw [hcons]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r' => exact ih r' hnone
      | none =>
        simp only [PMF.map_bind]
        have hswap (r : spec.range x.1) (r' : spec.range i) :
            ((k r').runRandom (⟨⟨i, t⟩, r'⟩ :: ⟨x, r⟩ :: log)).map Prod.fst =
              ((k r').runRandom (⟨x, r⟩ :: ⟨⟨i, t⟩, r'⟩ :: log)).map Prod.fst := by
          refine runRandom_fst_congr (k r') fun y => ?_
          by_cases hy1 : y = ⟨i, t⟩
          · subst hy1
            rw [List.dlookup_cons_eq, dlookup_cons_ne' hxt, List.dlookup_cons_eq]
          · by_cases hy2 : y = x
            · subst hy2
              rw [dlookup_cons_ne' (Ne.symm hxt), List.dlookup_cons_eq, List.dlookup_cons_eq]
            · rw [dlookup_cons_ne' hy1, dlookup_cons_ne' hy2,
                dlookup_cons_ne' hy2, dlookup_cons_ne' hy1]
        simp_rw [hswap]
        rw [PMF.bind_comm]
        congr 1
        funext r'
        exact ih r' (by rw [dlookup_cons_ne' (Ne.symm hxt), hnone])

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
          (fun r => PMF.map Prod.fst (A.runRandom (⟨⟨i, t⟩, r⟩ :: log))) := by
        funext r; exact ih r _
      rw [hfun]
      exact runRandom_fst_bind_fresh_eq A hlook

/-- Outer measure of `{y | y.1 ∈ E}` equals the outer measure of `E` under `.map Prod.fst`. -/
private theorem toOuterMeasure_fst_eq {α β : Type*} (p : PMF (α × β)) (E : Set α) :
    p.toOuterMeasure {y | y.1 ∈ E} = (p.map Prod.fst).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- **Sequential coupling lemma for `runRandom` (both directions).** Replacing the prefix `B` with a
constant output `out₀` before running `K` changes the probability of any event `E` by at most the
probability that `B` outputs a value different from `out₀`. Crucially, extra oracle queries made by
`B` are absorbed by eager/lazy invariance (`runRandom_bind_const_fst_eq`). -/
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
    rw [toOuterMeasure_fst_eq, toOuterMeasure_fst_eq, runRandom_bind_const_fst_eq]
  have hle1 (y : β × spec.Log) :
      ((K y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} ≤
        ((K out₀).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
          {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    by_cases hy : y.1 = out₀
    · rw [hy]; exact le_add_right le_rfl
    · rw [Set.indicator_of_mem (show y ∈ {y : β × spec.Log | y.1 ≠ out₀} from hy)]
      have h1 : ((K y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} ≤ 1 :=
        (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
          ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le
      exact h1.trans le_add_self
  have hle2 (y : β × spec.Log) :
      ((K out₀).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} ≤
        ((K y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
          {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    by_cases hy : y.1 = out₀
    · rw [hy]; exact le_add_right le_rfl
    · rw [Set.indicator_of_mem (show y ∈ {y : β × spec.Log | y.1 ≠ out₀} from hy)]
      have h1 : ((K out₀).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} ≤ 1 :=
        (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
          ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le
      exact h1.trans le_add_self
  have hind : ∑' y, (B.runRandom log) y *
      {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y =
      (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : y.1 ≠ out₀
    · rw [Set.indicator_of_mem (show y ∈ {y : β × spec.Log | y.1 ≠ out₀} from hy),
        Set.indicator_of_mem (show y ∈ {y : β × spec.Log | y.1 ≠ out₀} from hy), mul_one]
    · rw [Set.indicator_of_notMem (show y ∉ {y : β × spec.Log | y.1 ≠ out₀} from hy),
        Set.indicator_of_notMem (show y ∉ {y : β × spec.Log | y.1 ≠ out₀} from hy), mul_zero]
  constructor
  · calc ((B >>= K).runRandom log).toOuterMeasure {z | z.1 ∈ E}
        = ∑' y, (B.runRandom log) y * ((K y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} := by
          rw [runRandom_bind, PMF.toOuterMeasure_bind_apply]
      _ ≤ ∑' y, (B.runRandom log) y *
            (((K out₀).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
              {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          have h := hle1 y; gcongr
      _ = ((B >>= fun _ => K out₀).runRandom log).toOuterMeasure {z | z.1 ∈ E} +
            (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
          simp_rw [mul_add, ENNReal.tsum_add, hind]
          rw [runRandom_bind, PMF.toOuterMeasure_bind_apply]
      _ = _ := by rw [hconst]
  · calc ((K out₀).runRandom log).toOuterMeasure {z | z.1 ∈ E}
        = ((B >>= fun _ => K out₀).runRandom log).toOuterMeasure {z | z.1 ∈ E} := hconst.symm
      _ = ∑' y, (B.runRandom log) y * ((K out₀).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} := by
          rw [runRandom_bind, PMF.toOuterMeasure_bind_apply]
      _ ≤ ∑' y, (B.runRandom log) y *
            (((K y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
              {y : β × spec.Log | y.1 ≠ out₀}.indicator (fun _ => (1 : ℝ≥0∞)) y) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          have h := hle2 y; gcongr
      _ = ((B >>= K).runRandom log).toOuterMeasure {z | z.1 ∈ E} +
            (B.runRandom log).toOuterMeasure {y | y.1 ≠ out₀} := by
          simp_rw [mul_add, ENNReal.tsum_add, hind]
          rw [runRandom_bind, PMF.toOuterMeasure_bind_apply]

end RunRandomInvariance

/-! ## Component ROM bounds for `Game12Break` -/

/-- Birthday bound for `H_ct` collisions in a run with budget `q`. -/
theorem game12_ctCollision_prob_le {T : XiphosTypes} {α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | y.2.HasCollision .H_ct} ≤
      (q .H_ct).choose 2 / Fintype.card T.CtHash :=
  MultiOracleComp.collision_prob_le hq .H_ct

/-- Birthday bound for `H_pk` collisions in a run with budget `q`. -/
theorem game12_pkCollision_prob_le {T : XiphosTypes} {α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | y.2.HasCollision .H_pk} ≤
      (q .H_pk).choose 2 / Fintype.card T.PkHash :=
  MultiOracleComp.collision_prob_le hq .H_pk

/-- Predicate asserting that `log` contains an `H_FO` entry `(m, pubPkh j) ↦ r` causing an honest
Kopis PKE decryption failure on published key `pubKeys j`. -/
def HasDfrHit {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (log : (xiphosOracleSpec T).Log) : Prop :=
  ∃ (j : Fin M) (m : T.Msg) (r : T.FoRand),
    ⟨⟨.H_FO, (m, pubPkh j)⟩, r⟩ ∈ log ∧
    alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m

/-- Predicate asserting that `log` contains an `H_div` query carrying the unpublished seed
`unpubSeed`. -/
def HasDivHit {T : XiphosTypes} (unpubSeed : T.Seed) (log : (xiphosOracleSpec T).Log) : Prop :=
  ∃ d : T.Div, ⟨.H_div, (unpubSeed, d)⟩ ∈ log.keys

/-- **Honest Kopis PKE DFR bound in the ROM.** When the `M` published public-key hashes `pubPkh`
are distinct (`Function.Injective pubPkh`) and each published key has honest PKE decryption failure
rate at most `δ_DFR`, a run with budget `q` hits a DFR witness with probability at most
`q .H_FO * δ_DFR` (zero factor-of-`M` loss). -/
theorem game12_dfr_prob_le {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinj : Function.Injective pubPkh) {δ_DFR : ℝ≥0∞}
    (hDFR : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | HasDfrHit alg s pubKeys pubPkh y.2} ≤
      q .H_FO * δ_DFR := by
  let bad : (log : (xiphosOracleSpec T).Log) → (x : (xiphosOracleSpec T).Query) →
      Set ((xiphosOracleSpec T).range x.1) := fun _ x =>
    match x with
    | ⟨.H_FO, (m, pkh)⟩ =>
      {r | ∃ j : Fin M, pubPkh j = pkh ∧
        alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m}
    | ⟨.H_div, _⟩ | ⟨.H_ct, _⟩ | ⟨.H_ss, _⟩ | ⟨.H_fb, _⟩ | ⟨.H_pk, _⟩ | ⟨.H_KDF, _⟩ => ∅
  let ε : XiphosOracleId → ℕ → ℝ≥0∞ := fun i _ => if i = .H_FO then δ_DFR else 0
  have hbad (log : (xiphosOracleSpec T).Log) (x : (xiphosOracleSpec T).Query) :
      (uniform ((xiphosOracleSpec T).range x.1)).toOuterMeasure (bad log x) ≤
        ε x.1 (log.count x.1) := by
    obtain ⟨i, t⟩ := x
    cases i with
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [bad, ε, ↓reduceIte]
      by_cases hex : ∃ j : Fin M, pubPkh j = pkh
      · obtain ⟨j₀, hj₀⟩ := hex
        have hsub : {r : T.FoRand | ∃ j : Fin M, pubPkh j = pkh ∧
            alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ⊆
            {r : T.FoRand | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j₀).2 m) ≠ m} := by
          rintro r ⟨j, hj, hfail⟩
          have hjeq : j = j₀ := hinj (hj.trans hj₀.symm)
          rwa [← hjeq]
        exact ((uniform T.FoRand).toOuterMeasure.mono hsub).trans (hDFR j₀ m)
      · have hemp : {r : T.FoRand | ∃ j : Fin M, pubPkh j = pkh ∧
            alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} = ∅ := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨j, hj, -⟩; exact hex ⟨j, hj⟩
        rw [hemp]
        simp
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      simp [bad, ε]
  have hhits (log : (xiphosOracleSpec T).Log) (h : HasDfrHit alg s pubKeys pubPkh log) :
      log.Hits bad := by
    induction log with
    | nil => obtain ⟨_, _, _, hmem, _⟩ := h; cases hmem
    | cons e log ih =>
      obtain ⟨j, m, r, hmem, hfail⟩ := h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Or.inl ⟨j, rfl, hfail⟩
      · exact Or.inr (ih ⟨j, m, r, hmem', hfail⟩)
  calc (A.runRandom []).toOuterMeasure {y | HasDfrHit alg s pubKeys pubPkh y.2}
      ≤ (A.runRandom []).toOuterMeasure {y | y.2.Hits bad} :=
        (A.runRandom []).toOuterMeasure.mono fun y hy => hhits y.2 hy
    _ ≤ ∑ i, ∑ n ∈ range (q i), ε i (OracleSpec.Log.count ([] : (xiphosOracleSpec T).Log) i + n) :=
        MultiOracleComp.hits_prob_le hbad hq (log := []) id
    _ = q .H_FO * δ_DFR := by
        simp [ε, sum_ite_irrel]

/-- Cardinality of `Seed` values whose derived public key `alg.derivePk s rho` appears in an `H_pk`
query of `log` is at most `log.count .H_pk`, by `alg.pkSeed_derivePk`. -/
theorem ncard_pkSeeds_le {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (log : (xiphosOracleSpec T).Log) :
    ({rho : T.Seed | ⟨.H_pk, alg.derivePk s rho⟩ ∈ log.keys}).ncard ≤ log.count .H_pk := by
  induction log with
  | nil => simp [OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    simp only [OracleSpec.Log.count, List.countP_cons, List.keys_cons, List.mem_cons]
    cases j with
    | H_pk =>
      simp only [decide_true, ↓reduceIte]
      have hsub : {rho : T.Seed | (⟨.H_pk, alg.derivePk s rho⟩ : (xiphosOracleSpec T).Query) =
            ⟨.H_pk, x⟩ ∨ ⟨.H_pk, alg.derivePk s rho⟩ ∈ log.keys} ⊆
          insert (alg.pkSeed x) {rho : T.Seed | ⟨.H_pk, alg.derivePk s rho⟩ ∈ log.keys} := by
        rintro rho (h | h)
        · cases h; rw [alg.pkSeed_derivePk]; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ h
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ih 1))
    | H_div | H_ct | H_ss | H_fb | H_FO | H_KDF =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      refine (Set.ncard_le_ncard ?_).trans ih
      rintro rho (h | h)
      · cases h
      · exact h

/-- Cardinality of `PkHash` values appearing in `H_FO` queries of `log` is at most `log.count .H_FO`. -/
theorem ncard_foPkhs_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({pkh : T.PkHash | ∃ m, ⟨.H_FO, (m, pkh)⟩ ∈ log.keys}).ncard ≤ log.count .H_FO := by
  induction log with
  | nil => simp [OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    simp only [OracleSpec.Log.count, List.countP_cons, List.keys_cons, List.mem_cons]
    cases j with
    | H_FO =>
      obtain ⟨m₀, pkh₀⟩ := x
      simp only [decide_true, ↓reduceIte]
      have hsub : {pkh : T.PkHash | ∃ m, (⟨.H_FO, (m, pkh)⟩ : (xiphosOracleSpec T).Query) =
            ⟨.H_FO, (m₀, pkh₀)⟩ ∨ ⟨.H_FO, (m, pkh)⟩ ∈ log.keys} ⊆
          insert pkh₀ {pkh : T.PkHash | ∃ m, ⟨.H_FO, (m, pkh)⟩ ∈ log.keys} := by
        rintro pkh ⟨m, h | h⟩
        · cases h; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨m, h⟩
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ih 1))
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      refine (Set.ncard_le_ncard ?_).trans ih
      rintro pkh ⟨m, h | h⟩
      · cases h
      · exact ⟨m, h⟩

/-- Cardinality of `SharedSecret` values appearing in `H_KDF` queries of `log` is at most
`log.count .H_KDF`. -/
theorem ncard_kdfSecrets_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({ss : T.SharedSecret | ∃ ecdh epk, ⟨.H_KDF, (ecdh, epk, ss)⟩ ∈ log.keys}).ncard ≤
      log.count .H_KDF := by
  induction log with
  | nil => simp [OracleSpec.Log.count]
  | cons e log ih =>
    obtain ⟨⟨j, x⟩, r⟩ := e
    simp only [OracleSpec.Log.count, List.countP_cons, List.keys_cons, List.mem_cons]
    cases j with
    | H_KDF =>
      obtain ⟨ecdh₀, epk₀, ss₀⟩ := x
      simp only [decide_true, ↓reduceIte]
      have hsub : {ss : T.SharedSecret | ∃ ecdh epk,
            (⟨.H_KDF, (ecdh, epk, ss)⟩ : (xiphosOracleSpec T).Query) =
              ⟨.H_KDF, (ecdh₀, epk₀, ss₀)⟩ ∨ ⟨.H_KDF, (ecdh, epk, ss)⟩ ∈ log.keys} ⊆
          insert ss₀ {ss : T.SharedSecret | ∃ ecdh epk, ⟨.H_KDF, (ecdh, epk, ss)⟩ ∈ log.keys} := by
        rintro ss ⟨ecdh, epk, h | h⟩
        · cases h; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨ecdh, epk, h⟩
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ih 1))
    | H_div | H_ct | H_ss | H_fb | H_pk | H_FO =>
      simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      refine (Set.ncard_le_ncard ?_).trans ih
      rintro ss ⟨ecdh, epk, h | h⟩
      · cases h
      · exact ⟨ecdh, epk, h⟩

/-! ## Game 1 vs Game 2 adaptive `MultiOracleComp` compilers -/

/-- Stage-1 FO re-encryption suffix of Game 1 `O_Dec^{U12}` after AEAD recovers plaintext `pt`:
for published diversifiers `d = (pubKeys j).1` it uses `(pubKeys j).2`; for unpublished `d` it
derives `rho_d ← H_div(unpubSeed, d)` and `pk_d = derivePk s rho_d`. -/
def decapU12Game1Suffix {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) (m : T.Msg) (pt : T.Plaintext) :
    MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
  let d := alg.extractDiv pt
  match findPublishedDiv? pubKeys d (List.finRange M) with
  | some ⟨j, _⟩ =>
    let pkJ := (pubKeys j).2
    .query .H_pk pkJ fun pkhJ =>
    .query .H_FO (m, pkhJ) fun rPrime =>
    if q.ctX = alg.pkeEncrypt rPrime pkJ m then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure .botStage2
      | some n => .pure (.note n)
    else
      .pure .botStage1
  | none =>
    .query .H_div (unpubSeed, d) fun rhoD =>
    let pkD := alg.derivePk s rhoD
    .query .H_pk pkD fun pkhD =>
    .query .H_FO (m, pkhD) fun rPrime =>
    if q.ctX = alg.pkeEncrypt rPrime pkD m then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure .botStage2
      | some n => .pure (.note n)
    else
      .pure .botStage1

/-- Game 1 `O_Dec^{U12}` decryption computation as a `MultiOracleComp`: published diversifiers use
`pubKeys` (derived from independent Game 1 seeds `rho_j`), and unpublished diversifiers query
`H_div(unpubSeed, d)` on the secret `unpubSeed`. -/
def decapU12Game1Comp {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
  let m := alg.pkeDecrypt s q.ctX
  let ecdhSS := alg.kaAgree ivkC q.epk
  .query .H_ct q.ctX fun cth =>
  .query .H_ss (m, cth) fun ssX =>
  .query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
  match alg.aeadDecrypt kEnc q.aeadCt with
  | none => .pure .botStage1
  | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt

/-- Compile an adaptive `CcaAdversary` against Game 1's real `O_Dec^{U12}` oracle. -/
def compileCcaGame1 {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) :
    CcaAdversary T α → MultiOracleComp (xiphosOracleSpec T) α
  | .pure a => .pure a
  | .roQuery i t k => .query i t fun r =>
      compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k r)
  | .decQuery dq k =>
    if dq = challenge then
      compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k .botStage1)
    else
      (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq) >>= fun out =>
        compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)

/-- Find an `H_FO` entry `(m, pubPkh j, r)` in `advFoLog` whose PKE encryption under `(pubKeys j).2`
equals `ctX`. Takes zero access to `s`. -/
def findRecordedFo? {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ctX : T.Ct) :
    List (T.Msg × T.PkHash × T.FoRand) → Option (Fin M × T.Msg)
  | [] => none
  | (m, pkh, r) :: rest =>
    match (List.finRange M).find? (fun j => decide (pubPkh j = pkh ∧
        alg.pkeEncrypt r (pubKeys j).2 m = ctX)) with
    | some j => some (j, m)
    | none => findRecordedFo? alg pubKeys pubPkh ctX rest

/-- Check whether `advFoLog` contains `(m, pubPkh j, r)` matching `d = (pubKeys j).1` and
`alg.pkeEncrypt r (pubKeys j).2 m = ctX`. Takes zero access to `s`. -/
def hasRecordedMatch {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ctX : T.Ct) (m : T.Msg) (d : T.Div) :
    List (T.Msg × T.PkHash × T.FoRand) → Bool
  | [] => false
  | (m', pkh', r') :: rest =>
    match findPublishedDiv? pubKeys d (List.finRange M) with
    | some ⟨j, _⟩ =>
      if m' = m ∧ pkh' = pubPkh j ∧ alg.pkeEncrypt r' (pubKeys j).2 m = ctX then true
      else hasRecordedMatch alg pubKeys pubPkh ctX m d rest
    | none => false

/-- Secret-free Game 2 `O_Dec^{U12}` computation as a `MultiOracleComp` (zero access to `s` or
`unpubSeed`): uses only `pubKeys`, `pubPkh`, `ivk_c`, and the adversary's recorded `H_FO` log
`advFoLog`. -/
def simDecapU12Comp {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (q : DecapQuery T) : MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note) :=
  match findRecordedFo? alg pubKeys pubPkh q.ctX advFoLog with
  | none => .pure .botStage1
  | some (_, m₀) =>
    let ecdhSS := alg.kaAgree ivkC q.epk
    .query .H_ct q.ctX fun cth =>
    .query .H_ss (m₀, cth) fun ssX =>
    .query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
    match alg.aeadDecrypt kEnc q.aeadCt with
    | none => .pure .botStage1
    | some pt =>
      if hasRecordedMatch alg pubKeys pubPkh q.ctX m₀ (alg.extractDiv pt) advFoLog then
        match alg.checkNote ivkC q.epk pt with
        | none => .pure .botStage2
        | some n => .pure (.note n)
      else
        .pure .botStage1

/-- Compile an adaptive `CcaAdversary` against Game 2's secret-free simulator `simDecapU12Comp`
(takes **zero** access to `s` and **zero** access to `unpubSeed`). -/
def compileCcaGame2 {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) :
    CcaAdversary T α → List (T.Msg × T.PkHash × T.FoRand) →
      MultiOracleComp (xiphosOracleSpec T) α
  | .pure a, _ => .pure a
  | .roQuery .H_FO (m, pkh) k, advFoLog =>
    .query .H_FO (m, pkh) fun r =>
      compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k r) ((m, pkh, r) :: advFoLog)
  | .roQuery i t k, advFoLog =>
    .query i t fun r =>
      compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k r) advFoLog
  | .decQuery dq k, advFoLog =>
    if dq = challenge then
      compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k .botStage1) advFoLog
    else
      (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq) >>= fun out =>
        compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog

/-! ## Helper invariants for `advFoLog` and single-query bad-event bounds -/

/-- Consistency invariant between the adversary's recorded `H_FO` list `advFoLog` and the random
oracle log `log`: every entry `(m, pkh, r) ∈ advFoLog` is present in `log`, and every `H_FO`
entry in `log` is also present in `advFoLog` (because `compileCcaGame2` never queries `H_FO`
outside adversary `.roQuery` steps). -/
def FoLogSynced {T : XiphosTypes} (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (log : (xiphosOracleSpec T).Log) : Prop :=
  (∀ m pkh r, (m, pkh, r) ∈ advFoLog → ⟨⟨.H_FO, (m, pkh)⟩, r⟩ ∈ log) ∧
  (∀ m pkh r, log.dlookup ⟨.H_FO, (m, pkh)⟩ = some r → (m, pkh, r) ∈ advFoLog)

/-- Invariant asserting that `log` has all `M` published key hashes pre-populated as `pubPkh`. -/
def PubPkhSynced {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (log : (xiphosOracleSpec T).Log) : Prop :=
  ∀ j : Fin M, log.dlookup ⟨.H_pk, (pubKeys j).2⟩ = some (pubPkh j)

/-- Soundness of `findRecordedFo?`: any returned `(j, m)` comes from an entry in `advFoLog` with
`pkh = pubPkh j` and matching PKE ciphertext. -/
theorem findRecordedFo_some {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash} {ctX : T.Ct}
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {j : Fin M} {m : T.Msg}
    (h : findRecordedFo? alg pubKeys pubPkh ctX advFoLog = some (j, m)) :
    ∃ r : T.FoRand, (m, pubPkh j, r) ∈ advFoLog ∧ alg.pkeEncrypt r (pubKeys j).2 m = ctX := by
  induction advFoLog with
  | nil => simp [findRecordedFo?] at h
  | cons entry rest ih =>
    obtain ⟨m₀, pkh₀, r₀⟩ := entry
    simp only [findRecordedFo?] at h
    cases hf : (List.finRange M).find?
        (fun j => decide (pubPkh j = pkh₀ ∧ alg.pkeEncrypt r₀ (pubKeys j).2 m₀ = ctX)) with
    | some j₀ =>
      rw [hf] at h
      cases h
      have hpred := List.find?_some hf
      simp only [decide_eq_true_eq] at hpred
      exact ⟨r₀, by rw [hpred.1]; exact List.mem_cons_self, hpred.2⟩
    | none =>
      rw [hf] at h
      obtain ⟨r, hmem, hct⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hmem, hct⟩

/-- Completeness of `findRecordedFo?`: if `findRecordedFo?` returns `none`, no entry in `advFoLog`
encrypts under any published key to `ctX`. -/
theorem findRecordedFo_none {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash} {ctX : T.Ct}
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    (h : findRecordedFo? alg pubKeys pubPkh ctX advFoLog = none) :
    ∀ (j : Fin M) (m : T.Msg) (r : T.FoRand),
      (m, pubPkh j, r) ∈ advFoLog → alg.pkeEncrypt r (pubKeys j).2 m ≠ ctX := by
  induction advFoLog with
  | nil => intro _ _ _ hmem; cases hmem
  | cons entry rest ih =>
    intro j m r hmem hct
    obtain ⟨m₀, pkh₀, r₀⟩ := entry
    simp only [findRecordedFo?] at h
    cases hf : (List.finRange M).find?
        (fun j => decide (pubPkh j = pkh₀ ∧ alg.pkeEncrypt r₀ (pubKeys j).2 m₀ = ctX)) with
    | some j₀ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
        have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
        simp only [decide_eq_true_eq, not_and] at hnone
        exact hnone trivial hct
      · exact ih h j m r hmem' hct

/-- Soundness of `hasRecordedMatch`: when `true`, `findPublishedDiv?` finds `j` and `advFoLog`
contains `(m, pubPkh j, r)` with `pkeEncrypt r (pubKeys j).2 m = ctX`. -/
theorem hasRecordedMatch_true {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {ctX : T.Ct} {m : T.Msg} {d : T.Div} {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    (h : hasRecordedMatch alg pubKeys pubPkh ctX m d advFoLog = true) :
    ∃ (j : Fin M) (hj : (pubKeys j).1 = d) (r : T.FoRand),
      findPublishedDiv? pubKeys d (List.finRange M) = some ⟨j, hj⟩ ∧
      (m, pubPkh j, r) ∈ advFoLog ∧
      alg.pkeEncrypt r (pubKeys j).2 m = ctX := by
  induction advFoLog with
  | nil => simp [hasRecordedMatch] at h
  | cons entry rest ih =>
    obtain ⟨m', pkh', r'⟩ := entry
    simp only [hasRecordedMatch] at h
    rcases Option.eq_none_or_eq_some (findPublishedDiv? pubKeys d (List.finRange M)) with
      hf | ⟨⟨j, hj⟩, hf⟩
    · rw [hf] at h; simp at h
    · rw [hf] at h
      dsimp only at h
      by_cases hcond : m' = m ∧ pkh' = pubPkh j ∧ alg.pkeEncrypt r' (pubKeys j).2 m = ctX
      · obtain ⟨rfl, rfl, hct⟩ := hcond
        exact ⟨j, hj, r', hf, List.mem_cons_self, hct⟩
      · rw [ite_eq_right hcond] at h
        obtain ⟨j₁, hj₁, r₁, hf₁, hmem, hct⟩ := ih h
        exact ⟨j₁, hj₁, r₁, hf₁, List.mem_cons_of_mem _ hmem, hct⟩

/-- Completeness of `hasRecordedMatch`: when `false` and `findPublishedDiv?` finds `⟨j, hj⟩`,
no `(m, pubPkh j, r)` in `advFoLog` encrypts to `ctX`. -/
theorem hasRecordedMatch_false {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {ctX : T.Ct} {m : T.Msg} {d : T.Div} {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    (h : hasRecordedMatch alg pubKeys pubPkh ctX m d advFoLog = false)
    {j : Fin M} {hj : (pubKeys j).1 = d}
    (hf : findPublishedDiv? pubKeys d (List.finRange M) = some ⟨j, hj⟩) :
    ∀ r : T.FoRand, (m, pubPkh j, r) ∈ advFoLog → alg.pkeEncrypt r (pubKeys j).2 m ≠ ctX := by
  induction advFoLog with
  | nil => intro _ hmem; cases hmem
  | cons entry rest ih =>
    intro r hmem hct
    obtain ⟨m', pkh', r'⟩ := entry
    simp only [hasRecordedMatch, hf] at h
    by_cases hcond : m' = m ∧ pkh' = pubPkh j ∧ alg.pkeEncrypt r' (pubKeys j).2 m = ctX
    · rw [ite_eq_left hcond] at h; cases h
    · rw [ite_eq_right hcond] at h
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact hcond ⟨rfl, rfl, hct⟩
      · exact ih h r hmem' hct

/-- Helper: if `log.NodupKeys` and `⟨k, v⟩ ∈ log`, then `log.dlookup k = some v`. -/
private theorem dlookup_of_mem_nodup {T : XiphosTypes} {log : (xiphosOracleSpec T).Log}
    (hnodup : log.NodupKeys) {k : (xiphosOracleSpec T).Query}
    {v : (xiphosOracleSpec T).range k.1} (hmem : ⟨k, v⟩ ∈ log) :
    log.dlookup k = some v :=
  Option.mem_def.mp (List.mem_dlookup hnodup hmem)

/-- Helper: every `PMF.toOuterMeasure` value is at most `1`. -/
private theorem pmf_le_one {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 :=
  (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le

/-- Helper: bounding a uniform `bind` by splitting on a bad set `B`. -/
private theorem uniform_bind_split_le {α β : Type*} [Fintype α] [Nonempty α]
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
          have h1 := pmf_le_one (f a) E
          calc (uniform α) a * (f a).toOuterMeasure E ≤ (uniform α) a * 1 := by gcongr
            _ = (uniform α) a := mul_one _
        · rw [Set.indicator_of_notMem ha, zero_add]
          have hg := hgood a ha
          gcongr
    _ = (uniform α).toOuterMeasure B + ε_good := by
        rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right,
          (uniform α).tsum_coe, one_mul]
    _ ≤ ε_bad + ε_good := by gcongr

/-- Helper: unfolding `runRandom` on a single cached query without unfolding the continuation. -/
private theorem runRandom_query_some {T : XiphosTypes} {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {log : (xiphosOracleSpec T).Log} {r : (xiphosOracleSpec T).range i}
    (h : log.dlookup ⟨i, t⟩ = some r) :
    (MultiOracleComp.query i t k).runRandom log = (k r).runRandom log := by
  simp only [MultiOracleComp.runRandom, h]

/-- Helper: unfolding `runRandom` on a single uncached query without unfolding the continuation. -/
private theorem runRandom_query_none {T : XiphosTypes} {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {log : (xiphosOracleSpec T).Log} (h : log.dlookup ⟨i, t⟩ = none) :
    (MultiOracleComp.query i t k).runRandom log =
      (uniform ((xiphosOracleSpec T).range i)).bind fun r =>
        (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log) := by
  simp only [MultiOracleComp.runRandom, h]

/-- **Single-query suffix bound.** Assuming `hasRecordedMatch = false`, `¬ HasDivHit unpubSeed log`,
and synced `log`, the Game 1 FO re-encryption suffix accepts (returns non-`botStage1`) with
probability at most `log.count .H_pk / |Seed| + log.count .H_FO / |PkHash| + γ`. -/
theorem decapU12Game1Suffix_prob_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T)
    (m : T.Msg) (pt : T.Plaintext)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log : (xiphosOracleSpec T).Log}
    {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hsyncFo : FoLogSynced advFoLog log) (hsyncPk : PubPkhSynced pubKeys pubPkh log)
    (hnoDiv : ¬ HasDivHit unpubSeed log)
    (hnoMatch : hasRecordedMatch alg pubKeys pubPkh q.ctX m (alg.extractDiv pt) advFoLog = false) :
    ((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom log).toOuterMeasure
      {y | y.1 ≠ .botStage1} ≤
    (log.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed +
      (log.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ := by
  simp only [decapU12Game1Suffix]
  cases hf : findPublishedDiv? pubKeys (alg.extractDiv pt) (List.finRange M) with
  | some jh =>
    obtain ⟨j, hj⟩ := jh
    simp only [MultiOracleComp.runRandom, hsyncPk j]
    cases hfo : log.dlookup ⟨.H_FO, (m, pubPkh j)⟩ with
    | some rPrime =>
      dsimp only
      have hmem : (m, pubPkh j, rPrime) ∈ advFoLog := hsyncFo.2 m (pubPkh j) rPrime hfo
      have hne : q.ctX ≠ alg.pkeEncrypt rPrime (pubKeys j).2 m :=
        Ne.symm (hasRecordedMatch_false hnoMatch hf rPrime hmem)
      rw [ite_eq_right hne]
      simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply,
        ite_eq_right (show (U12Outcome.botStage1, log) ∉ {y : U12Outcome T.Note × (xiphosOracleSpec T).Log | y.1 ≠ .botStage1} from fun h => h rfl)]
      exact zero_le
    | none =>
      dsimp only
      have hle : ((uniform T.FoRand).bind fun rPrime =>
          (if q.ctX = alg.pkeEncrypt rPrime (pubKeys j).2 m then
            match alg.checkNote ivkC q.epk pt with
            | none => MultiOracleComp.pure U12Outcome.botStage2
            | some n => MultiOracleComp.pure (U12Outcome.note n)
          else MultiOracleComp.pure U12Outcome.botStage1).runRandom
            (⟨⟨.H_FO, (m, pubPkh j)⟩, rPrime⟩ :: log)).toOuterMeasure {y | y.1 ≠ .botStage1} ≤
          γ := by
        have h := uniform_bind_split_le (α := T.FoRand) (ε_good := 0)
          (f := fun rPrime =>
            (if q.ctX = alg.pkeEncrypt rPrime (pubKeys j).2 m then
              match alg.checkNote ivkC q.epk pt with
              | none => MultiOracleComp.pure U12Outcome.botStage2
              | some n => MultiOracleComp.pure (U12Outcome.note n)
            else MultiOracleComp.pure U12Outcome.botStage1).runRandom
              (⟨⟨.H_FO, (m, pubPkh j)⟩, rPrime⟩ :: log))
          {y | y.1 ≠ .botStage1}
          {rPrime | alg.pkeEncrypt rPrime (pubKeys j).2 m = q.ctX}
          (hSpread (pubKeys j).2 m q.ctX)
          (fun rPrime hne => by
            have hne' : q.ctX ≠ alg.pkeEncrypt rPrime (pubKeys j).2 m := Ne.symm hne
            rw [ite_eq_right hne']
            simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply,
              ite_eq_right (show (U12Outcome.botStage1, _) ∉ {y : U12Outcome T.Note × (xiphosOracleSpec T).Log | y.1 ≠ .botStage1} from fun h => h rfl)]
            exact le_rfl)
        simpa only [add_zero] using h
      exact hle.trans le_add_self
  | none =>
    have hdivNone : log.dlookup ⟨.H_div, (unpubSeed, alg.extractDiv pt)⟩ = none := by
      rw [List.dlookup_eq_none]
      intro hmem
      exact hnoDiv ⟨alg.extractDiv pt, hmem⟩
    rw [runRandom_query_none hdivNone]
    dsimp only [xiphosOracleSpec]
    have hbadSeed : (uniform T.Seed).toOuterMeasure
        {rhoD : T.Seed | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ log.keys} ≤
        (log.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed := by
      rw [uniform_apply_set]
      gcongr
      exact_mod_cast ncard_pkSeeds_le alg s log
    rw [add_assoc]
    refine uniform_bind_split_le _
      {y : U12Outcome T.Note × (xiphosOracleSpec T).Log | y.1 ≠ U12Outcome.botStage1}
      {rhoD : T.Seed | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ log.keys}
      (ε_good := (log.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
      hbadSeed fun rhoD hrho => ?_
    set log1 := (⟨⟨.H_div, (unpubSeed, alg.extractDiv pt)⟩, rhoD⟩ :: log)
    have hpkNone : log1.dlookup ⟨.H_pk, alg.derivePk s rhoD⟩ = none := by
      rw [List.dlookup_eq_none]
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
      · exact hrho hmem'
    rw [runRandom_query_none hpkNone]
    dsimp only [xiphosOracleSpec]
    have hbadPkh : (uniform T.PkHash).toOuterMeasure
        {pkhD : T.PkHash | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ log.keys} ≤
        (log.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash := by
      rw [uniform_apply_set]
      gcongr
      exact_mod_cast ncard_foPkhs_le log
    refine uniform_bind_split_le _
      {y : U12Outcome T.Note × (xiphosOracleSpec T).Log | y.1 ≠ U12Outcome.botStage1}
      {pkhD : T.PkHash | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ log.keys} (ε_good := γ)
      hbadPkh fun pkhD hpkh => ?_
    set log2 := (⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ :: log1)
    have hfoNone : log2.dlookup ⟨.H_FO, (m, pkhD)⟩ = none := by
      rw [List.dlookup_eq_none]
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem1
      · cases heq
      · rcases List.mem_cons.mp hmem1 with heq | hmem2
        · cases heq
        · exact hpkh ⟨m, hmem2⟩
    rw [runRandom_query_none hfoNone]
    dsimp only [xiphosOracleSpec]
    have h := uniform_bind_split_le (α := T.FoRand) (ε_good := 0)
      (f := fun rPrime =>
        (if q.ctX = alg.pkeEncrypt rPrime (alg.derivePk s rhoD) m then
          match alg.checkNote ivkC q.epk pt with
          | none => MultiOracleComp.pure U12Outcome.botStage2
          | some n => MultiOracleComp.pure (U12Outcome.note n)
        else MultiOracleComp.pure U12Outcome.botStage1).runRandom
          (⟨⟨.H_FO, (m, pkhD)⟩, rPrime⟩ :: log2))
      {y | y.1 ≠ .botStage1}
      {rPrime | alg.pkeEncrypt rPrime (alg.derivePk s rhoD) m = q.ctX}
      (hSpread (alg.derivePk s rhoD) m q.ctX)
      (fun rPrime hne => by
        have hne' : q.ctX ≠ alg.pkeEncrypt rPrime (alg.derivePk s rhoD) m := Ne.symm hne
        rw [ite_eq_right hne']
        simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply,
          ite_eq_right (show (U12Outcome.botStage1, _) ∉ {y : U12Outcome T.Note × (xiphosOracleSpec T).Log | y.1 ≠ .botStage1} from fun h => h rfl)]
        exact le_rfl)
    simpa only [add_zero] using h

/-- **Single-query unmatched decryption bound.** When `findRecordedFo?` finds no matching `H_FO`
entry in `advFoLog` (so `simDecapU12Comp` immediately returns `botStage1`), Game 1's
`decapU12Game1Comp` returns non-`botStage1` with probability at most
`ε_aead + log.count .H_KDF / |SharedSecret| + log.count .H_pk / |Seed| + log.count .H_FO / |PkHash| + γ`. -/
theorem decapU12Game1Comp_unmatched_prob_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log : (xiphosOracleSpec T).Log}
    {γ ε_aead : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (hsyncFo : FoLogSynced advFoLog log) (hsyncPk : PubPkhSynced pubKeys pubPkh log)
    (hnoDiv : ¬ HasDivHit unpubSeed log)
    (hnoFo : findRecordedFo? alg pubKeys pubPkh q.ctX advFoLog = none) :
    ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC q).runRandom log).toOuterMeasure
      {y | y.1 ≠ .botStage1} ≤
    ε_aead + (log.count .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
      (log.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed +
      (log.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ := by
  let m := alg.pkeDecrypt s q.ctX
  let ecdhSS := alg.kaAgree ivkC q.epk
  let B : ℝ≥0∞ :=
    ε_aead + (log.count .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
      (log.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed +
      (log.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ
  -- Inner helper after `cth` is determined on a log `log1` that differs from `log` at most by one
  -- `.H_ct` entry (preserving `.H_KDF`, `.H_pk`, `.H_FO`, `.H_div` counts and lookups).
  have hafterCt (cth : T.CtHash) (log1 : (xiphosOracleSpec T).Log)
      (hfo1 : FoLogSynced advFoLog log1) (hpk1 : PubPkhSynced pubKeys pubPkh log1)
      (hdiv1 : ¬ HasDivHit unpubSeed log1)
      (hcKdf : log1.count .H_KDF = log.count .H_KDF)
      (hcPk : log1.count .H_pk = log.count .H_pk)
      (hcFo : log1.count .H_FO = log.count .H_FO) :
      ((MultiOracleComp.query .H_ss (m, cth) fun ssX =>
        MultiOracleComp.query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
        match alg.aeadDecrypt kEnc q.aeadCt with
        | none => .pure .botStage1
        | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom log1).toOuterMeasure
          {y | y.1 ≠ .botStage1} ≤ B := by
    -- Helper when `kEnc` is unqueried in `log2`: fresh uniform `kEnc` satisfies `aeadDecrypt` with prob `≤ ε_aead`.
    have hfreshKdf (ssX : T.SharedSecret) (log2 : (xiphosOracleSpec T).Log)
        (hkNone : log2.dlookup ⟨.H_KDF, (ecdhSS, q.epk, ssX)⟩ = none) :
        ((MultiOracleComp.query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
          match alg.aeadDecrypt kEnc q.aeadCt with
          | none => .pure .botStage1
          | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom log2).toOuterMeasure
            {y | y.1 ≠ .botStage1} ≤ ε_aead := by
      simp only [MultiOracleComp.runRandom, hkNone]
      have h := uniform_bind_split_le (α := T.AeadKey) (ε_good := 0)
        (f := fun kEnc =>
          (match alg.aeadDecrypt kEnc q.aeadCt with
          | none => MultiOracleComp.pure U12Outcome.botStage1
          | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom
            (⟨⟨.H_KDF, (ecdhSS, q.epk, ssX)⟩, kEnc⟩ :: log2))
        {y | y.1 ≠ .botStage1}
        {kEnc | (alg.aeadDecrypt kEnc q.aeadCt).isSome}
        (hAead q.aeadCt)
        (fun kEnc hnone => by
          have hdec : alg.aeadDecrypt kEnc q.aeadCt = none := by
            cases h : alg.aeadDecrypt kEnc q.aeadCt with
            | none => rfl
            | some _ => exfalso; exact hnone (by simp [h])
          simp [hdec, MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply])
      simpa only [add_zero] using h
    cases hss : log1.dlookup ⟨.H_ss, (m, cth)⟩ with
    | none =>
      rw [runRandom_query_none hss]
      have hbadSs : (uniform T.SharedSecret).toOuterMeasure
          {ssX : T.SharedSecret | ∃ e p, ⟨.H_KDF, (e, p, ssX)⟩ ∈ log1.keys} ≤
          (log.count .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
        rw [uniform_apply_set, ← hcKdf]
        gcongr
        exact_mod_cast ncard_kdfSecrets_le log1
      have hstep := uniform_bind_split_le (α := T.SharedSecret) (ε_good := ε_aead)
        (f := fun ssX =>
          (MultiOracleComp.query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
            match alg.aeadDecrypt kEnc q.aeadCt with
            | none => .pure .botStage1
            | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom
            (⟨⟨.H_ss, (m, cth)⟩, ssX⟩ :: log1))
        {y | y.1 ≠ .botStage1}
        {ssX : T.SharedSecret | ∃ e p, ⟨.H_KDF, (e, p, ssX)⟩ ∈ log1.keys}
        hbadSs
        (fun ssX hgood => by
          refine hfreshKdf ssX (⟨⟨.H_ss, (m, cth)⟩, ssX⟩ :: log1) ?_
          rw [List.dlookup_eq_none]
          intro hmem
          rcases List.mem_cons.mp hmem with heq | hmem'
          · cases heq
          · exact hgood ⟨ecdhSS, q.epk, hmem'⟩)
      refine hstep.trans ?_
      dsimp only [B]
      rw [add_comm ((log.count .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret) ε_aead]
      exact le_add_right (le_add_right (le_add_right le_rfl))
    | some ssX =>
      rw [runRandom_query_some hss]
      cases hk : log1.dlookup ⟨.H_KDF, (ecdhSS, q.epk, ssX)⟩ with
      | none =>
        refine (hfreshKdf ssX log1 hk).trans ?_
        dsimp only [B]
        exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
      | some kEnc =>
        rw [runRandom_query_some hk]
        cases hdec : alg.aeadDecrypt kEnc q.aeadCt with
        | none =>
          simp only [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply,
            ite_eq_right (show (U12Outcome.botStage1, log1) ∉ {y : U12Outcome T.Note × (xiphosOracleSpec T).Log | y.1 ≠ .botStage1} from fun h => h rfl)]
          exact zero_le
        | some pt =>
          have hnoMatch : hasRecordedMatch alg pubKeys pubPkh q.ctX m (alg.extractDiv pt) advFoLog = false := by
            by_contra htrue
            have htrue' : hasRecordedMatch alg pubKeys pubPkh q.ctX m (alg.extractDiv pt) advFoLog = true := by
              cases hb : hasRecordedMatch alg pubKeys pubPkh q.ctX m (alg.extractDiv pt) advFoLog <;>
                simp_all
            obtain ⟨j, _, r, _, hmem, hct⟩ := hasRecordedMatch_true htrue'
            exact findRecordedFo_none hnoFo j m r hmem hct
          have hsuf := decapU12Game1Suffix_prob_le alg s pubKeys pubPkh unpubSeed ivkC q m pt
            hSpread hfo1 hpk1 hdiv1 hnoMatch
          rw [hcPk, hcFo] at hsuf
          refine hsuf.trans ?_
          dsimp only [B]
          rw [add_assoc (ε_aead + _), add_assoc (ε_aead + _)]
          exact le_add_self
  cases hct : log.dlookup ⟨.H_ct, q.ctX⟩ with
  | some cth =>
    dsimp only [decapU12Game1Comp]
    rw [runRandom_query_some hct]
    exact hafterCt cth log hsyncFo hsyncPk hnoDiv rfl rfl rfl
  | none =>
    dsimp only [decapU12Game1Comp]
    rw [runRandom_query_none hct]
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' cth, (uniform T.CtHash) cth *
          ((MultiOracleComp.query .H_ss (m, cth) fun ssX =>
            MultiOracleComp.query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
            match alg.aeadDecrypt kEnc q.aeadCt with
            | none => .pure .botStage1
            | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom
              (⟨⟨.H_ct, q.ctX⟩, cth⟩ :: log)).toOuterMeasure {y | y.1 ≠ .botStage1}
        ≤ ∑' cth, (uniform T.CtHash) cth * B := by
          refine ENNReal.tsum_le_tsum fun cth => ?_
          have h1 := hafterCt cth (⟨⟨.H_ct, q.ctX⟩, cth⟩ :: log)
            ⟨fun m' pkh' r' hm => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm),
             fun m' pkh' r' hl => hsyncFo.2 m' pkh' r' (by simpa [List.dlookup] using hl)⟩
            (fun j => by simpa [List.dlookup] using hsyncPk j)
            (fun ⟨d, hd⟩ => by
              rcases List.mem_cons.mp hd with heq | hd'
              · cases heq
              · exact hnoDiv ⟨d, hd'⟩)
            (by simp [OracleSpec.Log.count])
            (by simp [OracleSpec.Log.count])
            (by simp [OracleSpec.Log.count])
          gcongr
      _ = B := by rw [ENNReal.tsum_mul_right, (uniform T.CtHash).tsum_coe, one_mul]

/-! ## Inductive Game 1 → Game 2 coupling over adaptive `CcaAdversary` -/

/-- `compileCcaGame2` never queries `H_div` inside `simDecapU12Comp`, so every outcome of
`(compileCcaGame2 ... A advFoLog).runRandom log` increases `log.count .H_div` by at most
`qRO .H_div`. -/
theorem compileCcaGame2_div_count_le {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log log' : (xiphosOracleSpec T).Log} {a : α}
    (h : (a, log') ∈ ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log).support) :
    log'.count .H_div ≤ log.count .H_div + qRO .H_div := by
  -- Helper: `simDecapU12Comp` never queries `H_div`, so it leaves `log.count .H_div` unchanged.
  have hsimDiv (dq : DecapQuery T) (fl : List (T.Msg × T.PkHash × T.FoRand))
      (l l' : (xiphosOracleSpec T).Log) (out : U12Outcome T.Note)
      (hsup : (out, l') ∈ ((simDecapU12Comp alg pubKeys pubPkh ivkC fl dq).runRandom l).support) :
      l'.count .H_div = l.count .H_div := by
    simp only [simDecapU12Comp] at hsup
    cases hf : findRecordedFo? alg pubKeys pubPkh dq.ctX fl with
    | none =>
      rw [hf] at hsup; dsimp only at hsup
      simp only [MultiOracleComp.runRandom] at hsup
      obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
      rfl
    | some p =>
      rw [hf] at hsup; dsimp only at hsup
      have hstep (i : XiphosOracleId) (hi : i ≠ .H_div) (t : (xiphosOracleSpec T).domain i)
          (k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note))
          (l0 : (xiphosOracleSpec T).Log) (h0 : (out, l') ∈ ((MultiOracleComp.query i t k).runRandom l0).support) :
          ∃ r l1, (out, l') ∈ ((k r).runRandom l1).support ∧ l1.count .H_div = l0.count .H_div := by
        simp only [MultiOracleComp.runRandom] at h0
        cases hlook : l0.dlookup ⟨i, t⟩ with
        | some r =>
          rw [hlook] at h0; dsimp only at h0
          exact ⟨r, l0, h0, rfl⟩
        | none =>
          rw [hlook] at h0; dsimp only at h0
          obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
          refine ⟨r, ⟨⟨i, t⟩, r⟩ :: l0, hr, ?_⟩
          simp [OracleSpec.Log.count, hi]
      obtain ⟨_, l1, h1, hc1⟩ := hstep .H_ct (by decide) _ _ l hsup
      obtain ⟨_, l2, h2, hc2⟩ := hstep .H_ss (by decide) _ _ l1 h1
      obtain ⟨kEnc, l3, h3, hc3⟩ := hstep .H_KDF (by decide) _ _ l2 h2
      have hpure : l' = l3 := by
        cases hdec : alg.aeadDecrypt kEnc dq.aeadCt with
        | none =>
          rw [hdec] at h3; dsimp only at h3
          simp only [MultiOracleComp.runRandom] at h3
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
        | some pt =>
          rw [hdec] at h3; dsimp only at h3
          by_cases hm : hasRecordedMatch alg pubKeys pubPkh dq.ctX p.2 (alg.extractDiv pt) fl = true
          · rw [ite_eq_left hm] at h3
            cases hn : alg.checkNote ivkC dq.epk pt with
            | none =>
              rw [hn] at h3; dsimp only at h3
              simp only [MultiOracleComp.runRandom] at h3
              exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
            | some n =>
              rw [hn] at h3; dsimp only at h3
              simp only [MultiOracleComp.runRandom] at h3
              exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
          · rw [ite_eq_right hm] at h3
            simp only [MultiOracleComp.runRandom] at h3
            exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
      rw [hpure, hc3, hc2, hc1]
  induction hq generalizing advFoLog log with
  | pure b _ _ =>
    simp only [compileCcaGame2, MultiOracleComp.runRandom] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact Nat.le_add_right _ _
  | @roQuery i t k qRO qD _ ih =>
    cases i with
    | H_div =>
      simp only [compileCcaGame2, MultiOracleComp.runRandom] at h
      cases hlook : log.dlookup ⟨.H_div, t⟩ with
      | some r =>
        rw [hlook] at h; dsimp only at h
        have hle := ih r h
        rw [Function.update_self]; omega
      | none =>
        rw [hlook] at h; dsimp only at h
        obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        have hle := ih r hr
        have hcnt : OracleSpec.Log.count (⟨⟨XiphosOracleId.H_div, t⟩, r⟩ :: log) .H_div =
            log.count .H_div + 1 := by
          simp [OracleSpec.Log.count]
        rw [hcnt] at hle
        rw [Function.update_self]; omega
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [compileCcaGame2, MultiOracleComp.runRandom] at h
      cases hlook : log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r =>
        rw [hlook] at h; dsimp only at h
        have hle := ih r h
        rwa [Function.update_of_ne (by decide)]
      | none =>
        rw [hlook] at h; dsimp only at h
        obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        have hle := ih r hr
        have hcnt : OracleSpec.Log.count (⟨⟨XiphosOracleId.H_FO, (m, pkh)⟩, r⟩ :: log) .H_div =
            log.count .H_div := by
          simp [OracleSpec.Log.count]
        rw [hcnt] at hle
        rwa [Function.update_of_ne (by decide)]
    | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      all_goals
        simp only [compileCcaGame2, MultiOracleComp.runRandom] at h
        cases hlook : log.dlookup ⟨_, t⟩ with
        | some r =>
          rw [hlook] at h; dsimp only at h
          have hle := ih r h
          rwa [Function.update_of_ne (by decide)]
        | none =>
          rw [hlook] at h; dsimp only at h
          obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
          have hle := ih r hr
          have hcnt : OracleSpec.Log.count (⟨⟨_, t⟩, r⟩ :: log) .H_div = log.count .H_div := by
            simp [OracleSpec.Log.count]
          rw [hcnt] at hle
          rwa [Function.update_of_ne (by decide)]
  | @decQuery dq k qRO qD _ ih =>
    simp only [compileCcaGame2] at h
    by_cases hch : dq = challenge
    · rw [ite_eq_left hch] at h
      exact ih .botStage1 h
    · rw [ite_eq_right hch] at h
      rw [runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq)] at h
      obtain ⟨⟨out, l1⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      have hc := hsimDiv dq advFoLog log l1 out h1
      have hle := ih out h2
      rw [← hc]
      exact hle

/-- Helper handling non-`H_div`, non-`H_FO` `.roQuery` steps inside `game12_fixed_seed_ind`, kept
out-of-line so each of the five remaining oracles elaborates in constant time. -/
private theorem game12_roQuery_other_step {T : XiphosTypes} {M : ℕ} {α : Type}
    (alg : XiphosAlg T) (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T) {δ_DFR ε_dec : ℝ≥0∞} {bKDF bPk bFO : ℕ}
    {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log : (xiphosOracleSpec T).Log}
    (hnodup : log.NodupKeys)
    (hsyncFo : FoLogSynced advFoLog log) (hsyncPk : PubPkhSynced pubKeys pubPkh log)
    (hnoDfr : ¬ HasDfrHit alg s pubKeys pubPkh log) (hnoDiv : ¬ HasDivHit unpubSeed log)
    (E : Set α)
    (j : XiphosOracleId) (hjDiv : j ≠ .H_div) (hjFo : j ≠ .H_FO)
    (tj : (xiphosOracleSpec T).domain j)
    (kj : (xiphosOracleSpec T).range j → CcaAdversary T α)
    (ihj : ∀ r {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log : (xiphosOracleSpec T).Log},
      log.NodupKeys → FoLogSynced advFoLog log → PubPkhSynced pubKeys pubPkh log →
      ¬ HasDfrHit alg s pubKeys pubPkh log → ¬ HasDivHit unpubSeed log →
      log.count .H_KDF + qRO .H_KDF + qD ≤ bKDF →
      log.count .H_pk + qRO .H_pk ≤ bPk →
      log.count .H_FO + qRO .H_FO ≤ bFO →
      ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (kj r)).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (kj r) advFoLog).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (kj r) advFoLog).runRandom log).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
        (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec ∧
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (kj r) advFoLog).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
        ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (kj r)).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (kj r) advFoLog).runRandom log).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
        (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec)
    (hbKDFj : log.count .H_KDF + Function.update qRO j (qRO j + 1) .H_KDF + qD ≤ bKDF)
    (hbPkj : log.count .H_pk + Function.update qRO j (qRO j + 1) .H_pk ≤ bPk)
    (hbFOj : log.count .H_FO + Function.update qRO j (qRO j + 1) .H_FO ≤ bFO)
    (hcomp2j : compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery j tj kj) advFoLog =
      .query j tj fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge (kj r) advFoLog) :
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (.roQuery j tj kj)).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery j tj kj) advFoLog).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery j tj kj) advFoLog).runRandom log).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
      (Function.update qRO j (qRO j + 1) .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec ∧
    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery j tj kj) advFoLog).runRandom log).toOuterMeasure {y | y.1 ∈ E} ≤
      ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (.roQuery j tj kj)).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery j tj kj) advFoLog).runRandom log).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
      (Function.update qRO j (qRO j + 1) .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec := by
  rw [Function.update_of_ne hjFo.symm, compileCcaGame1, hcomp2j]
  simp only [MultiOracleComp.runRandom]
  cases hlook : log.dlookup ⟨j, tj⟩ with
  | some r =>
    refine ihj r hnodup hsyncFo hsyncPk hnoDfr hnoDiv ?_ ?_ ?_
    · rcases eq_or_ne j .H_KDF with rfl | hne
      · rw [Function.update_self] at hbKDFj; omega
      · rw [Function.update_of_ne hne.symm] at hbKDFj; exact hbKDFj
    · rcases eq_or_ne j .H_pk with rfl | hne
      · rw [Function.update_self] at hbPkj; omega
      · rw [Function.update_of_ne hne.symm] at hbPkj; exact hbPkj
    · rw [Function.update_of_ne hjFo.symm] at hbFOj; exact hbFOj
  | none =>
    have hstep (r : (xiphosOracleSpec T).range j) := ihj r
      (advFoLog := advFoLog) (log := ⟨⟨j, tj⟩, r⟩ :: log)
      (List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hlook, hnodup⟩)
      ⟨fun m' pkh' r' hm => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm),
       fun m' pkh' r' hl => hsyncFo.2 m' pkh' r' (by
         have hne : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) ≠ ⟨j, tj⟩ := by
           intro heq; cases heq; exact hjFo rfl
         rwa [dlookup_cons_ne' hne] at hl)⟩
      (fun j' => by
        by_cases hpk : (⟨.H_pk, (pubKeys j').2⟩ : (xiphosOracleSpec T).Query) = ⟨j, tj⟩
        · have h1 := hsyncPk j'; cases hpk; rw [hlook] at h1; cases h1
        · rw [dlookup_cons_ne' hpk]; exact hsyncPk j')
      (fun ⟨j', m', r', hmem, hfail⟩ => by
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq; exact hjFo rfl
        · exact hnoDfr ⟨j', m', r', hmem', hfail⟩)
      (fun ⟨d', hd'⟩ => by
        rcases List.mem_cons.mp hd' with heq | hd''
        · cases heq; exact hjDiv rfl
        · exact hnoDiv ⟨d', hd''⟩)
      (by
        have hcnt : OracleSpec.Log.count (⟨⟨j, tj⟩, r⟩ :: log) .H_KDF =
            log.count .H_KDF + if j = .H_KDF then 1 else 0 := by
          simp [OracleSpec.Log.count, List.countP_cons]
        rw [hcnt]
        rcases eq_or_ne j .H_KDF with rfl | hne
        · rw [Function.update_self] at hbKDFj; split_ifs <;> omega
        · rw [Function.update_of_ne hne.symm] at hbKDFj; split_ifs with h <;> [exact absurd h hne; omega])
      (by
        have hcnt : OracleSpec.Log.count (⟨⟨j, tj⟩, r⟩ :: log) .H_pk =
            log.count .H_pk + if j = .H_pk then 1 else 0 := by
          simp [OracleSpec.Log.count, List.countP_cons]
        rw [hcnt]
        rcases eq_or_ne j .H_pk with rfl | hne
        · rw [Function.update_self] at hbPkj; split_ifs <;> omega
        · rw [Function.update_of_ne hne.symm] at hbPkj; split_ifs with h <;> [exact absurd h hne; omega])
      (by
        have hcnt : OracleSpec.Log.count (⟨⟨j, tj⟩, r⟩ :: log) .H_FO = log.count .H_FO := by
          simp [OracleSpec.Log.count, hjFo]
        rw [hcnt]; rw [Function.update_of_ne hjFo.symm] at hbFOj; exact hbFOj)
    constructor
    · rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' r, (uniform ((xiphosOracleSpec T).range j)) r * _
          ≤ ∑' r, (uniform ((xiphosOracleSpec T).range j)) r *
              (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) := by
            refine ENNReal.tsum_le_tsum fun r => ?_
            have h := (hstep r).1; gcongr
        _ = _ := by
            simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
              (uniform ((xiphosOracleSpec T).range j)).tsum_coe, one_mul,
              PMF.toOuterMeasure_bind_apply]
    · rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' r, (uniform ((xiphosOracleSpec T).range j)) r * _
          ≤ ∑' r, (uniform ((xiphosOracleSpec T).range j)) r *
              (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) := by
            refine ENNReal.tsum_le_tsum fun r => ?_
            have h := (hstep r).2; gcongr
        _ = _ := by
            simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
              (uniform ((xiphosOracleSpec T).range j)).tsum_coe, one_mul,
              PMF.toOuterMeasure_bind_apply]

/-- Core fixed-`unpubSeed` induction coupling Game 1 (`compileCcaGame1`) and secret-free Game 2
(`compileCcaGame2`) across an adaptive `CcaAdversary` with budget `(qRO, qD)` (both directions). -/
theorem game12_fixed_seed_ind {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinj : Function.Injective pubPkh)
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {bKDF bPk bFO : ℕ}
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log : (xiphosOracleSpec T).Log}
    (hnodup : log.NodupKeys)
    (hsyncFo : FoLogSynced advFoLog log) (hsyncPk : PubPkhSynced pubKeys pubPkh log)
    (hnoDfr : ¬ HasDfrHit alg s pubKeys pubPkh log)
    (hnoDiv : ¬ HasDivHit unpubSeed log)
    (hbKDF : log.count .H_KDF + qRO .H_KDF + qD ≤ bKDF)
    (hbPk : log.count .H_pk + qRO .H_pk ≤ bPk)
    (hbFO : log.count .H_FO + qRO .H_FO ≤ bFO)
    (E : Set α) :
    let ε_dec : ℝ≥0∞ :=
      ε_aead + (bKDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
        (bPk : ℝ≥0∞) / Fintype.card T.Seed +
        (bFO : ℝ≥0∞) / Fintype.card T.PkHash + γ
    ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom log).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log).toOuterMeasure
          {y | y.1 ∈ E} +
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log).toOuterMeasure
          {y | HasDivHit unpubSeed y.2} +
        (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec ∧
    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom log).toOuterMeasure
          {y | y.1 ∈ E} +
        ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log).toOuterMeasure
          {y | HasDivHit unpubSeed y.2} +
        (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec := by
  intro ε_dec
  induction hq generalizing advFoLog log with
  | pure a qRO qD =>
    simp only [compileCcaGame1, compileCcaGame2, MultiOracleComp.runRandom,
      PMF.toOuterMeasure_pure_apply]
    exact ⟨le_add_right (le_add_right (le_add_right le_rfl)),
      le_add_right (le_add_right (le_add_right le_rfl))⟩
  | @roQuery i t k qRO qD _ ih =>
    cases i with
    | H_div =>
      obtain ⟨ms, d⟩ := t
      by_cases hms : ms = unpubSeed
      · subst hms
        -- Adversary queried `H_div(unpubSeed, d)` directly: `HasDivHit` holds with probability `1`
        -- on the Game 2 side, discharging both directions immediately.
        have hone : ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (.roQuery .H_div (ms, d) k) advFoLog).runRandom log).toOuterMeasure
            {y | HasDivHit ms y.2} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨a, log'⟩ hsupp
          refine ⟨d, ?_⟩
          simp only [compileCcaGame2, MultiOracleComp.runRandom] at hsupp
          cases hlook : log.dlookup ⟨.H_div, (ms, d)⟩ with
          | some r =>
            rw [hlook] at hsupp; dsimp only at hsupp
            exact List.mem_keys_of_mem (runRandom_log_subset hsupp (List.of_mem_dlookup hlook))
          | none =>
            rw [hlook] at hsupp; dsimp only at hsupp
            obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hsupp
            exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
        rw [hone]
        have h1 := pmf_le_one
          ((compileCcaGame1 alg s pubKeys ms ivkC challenge (.roQuery .H_div (ms, d) k)).runRandom log)
          {y | y.1 ∈ E}
        have h2 := pmf_le_one
          ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery .H_div (ms, d) k) advFoLog).runRandom log)
          {y | y.1 ∈ E}
        exact ⟨(h1.trans le_add_self).trans (le_add_right (le_add_right le_rfl)),
          (h2.trans le_add_self).trans (le_add_right (le_add_right le_rfl))⟩
      · simp only [compileCcaGame1, compileCcaGame2, MultiOracleComp.runRandom,
          Function.update_of_ne (show XiphosOracleId.H_FO ≠ .H_div by decide)]
        have hbKDF' : log.count .H_KDF + qRO .H_KDF + qD ≤ bKDF := by
          simpa [Function.update_of_ne (show XiphosOracleId.H_KDF ≠ .H_div by decide)] using hbKDF
        have hbPk' : log.count .H_pk + qRO .H_pk ≤ bPk := by
          simpa [Function.update_of_ne (show XiphosOracleId.H_pk ≠ .H_div by decide)] using hbPk
        have hbFO' : log.count .H_FO + qRO .H_FO ≤ bFO := by
          simpa [Function.update_of_ne (show XiphosOracleId.H_FO ≠ .H_div by decide)] using hbFO
        cases hlook : log.dlookup ⟨.H_div, (ms, d)⟩ with
        | some r => exact ih r hnodup hsyncFo hsyncPk hnoDfr hnoDiv hbKDF' hbPk' hbFO'
        | none =>
          have hstep (r : T.Seed) := ih r
            (advFoLog := advFoLog)
            (log := ⟨⟨.H_div, (ms, d)⟩, r⟩ :: log)
            (List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hlook, hnodup⟩)
            ⟨fun m' pkh' r' hm => List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm),
             fun m' pkh' r' hl => hsyncFo.2 m' pkh' r' (by simpa [List.dlookup] using hl)⟩
            (fun j => by simpa [List.dlookup] using hsyncPk j)
            (fun ⟨j, m', r', hmem, hfail⟩ => by
              rcases List.mem_cons.mp hmem with heq | hmem'
              · cases heq
              · exact hnoDfr ⟨j, m', r', hmem', hfail⟩)
            (fun ⟨d', hd'⟩ => by
              rcases List.mem_cons.mp hd' with heq | hd''
              · cases heq; exact hms rfl
              · exact hnoDiv ⟨d', hd''⟩)
            (by simpa [OracleSpec.Log.count, List.countP_cons] using hbKDF')
            (by simpa [OracleSpec.Log.count, List.countP_cons] using hbPk')
            (by simpa [OracleSpec.Log.count, List.countP_cons] using hbFO')
          constructor
          · rw [PMF.toOuterMeasure_bind_apply]
            calc ∑' r, (uniform T.Seed) r * _
                ≤ ∑' r, (uniform T.Seed) r * (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) := by
                  refine ENNReal.tsum_le_tsum fun r => ?_
                  have h := (hstep r).1; gcongr
              _ = _ := by
                  simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                    (uniform T.Seed).tsum_coe, one_mul, PMF.toOuterMeasure_bind_apply]
          · rw [PMF.toOuterMeasure_bind_apply]
            calc ∑' r, (uniform T.Seed) r * _
                ≤ ∑' r, (uniform T.Seed) r * (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) := by
                  refine ENNReal.tsum_le_tsum fun r => ?_
                  have h := (hstep r).2; gcongr
              _ = _ := by
                  simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                    (uniform T.Seed).tsum_coe, one_mul, PMF.toOuterMeasure_bind_apply]
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [compileCcaGame1, compileCcaGame2, MultiOracleComp.runRandom,
        Function.update_self]
      have hbKDF' : log.count .H_KDF + qRO .H_KDF + qD ≤ bKDF := by
        simpa [Function.update_of_ne (show XiphosOracleId.H_KDF ≠ .H_FO by decide)] using hbKDF
      have hbPk' : log.count .H_pk + qRO .H_pk ≤ bPk := by
        simpa [Function.update_of_ne (show XiphosOracleId.H_pk ≠ .H_FO by decide)] using hbPk
      have hbFO_add : log.count .H_FO + (qRO .H_FO + 1) ≤ bFO := by
        simpa [Function.update_self] using hbFO
      cases hlook : log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r =>
        have hsyncFo' : FoLogSynced ((m, pkh, r) :: advFoLog) log :=
          ⟨fun m' pkh' r' hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; exact List.of_mem_dlookup hlook
            · exact hsyncFo.1 m' pkh' r' hm',
           fun m' pkh' r' hl => List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
        have h := ih r hnodup hsyncFo' hsyncPk hnoDfr hnoDiv hbKDF' hbPk' (by omega)
        have hcast : ((qRO .H_FO + 1 : ℕ) : ℝ≥0∞) * δ_DFR = (qRO .H_FO : ℝ≥0∞) * δ_DFR + δ_DFR := by
          push_cast; ring
        rw [hcast]
        constructor
        · exact h.1.trans (by
            have hle : (qRO .H_FO : ℝ≥0∞) * δ_DFR ≤ (qRO .H_FO : ℝ≥0∞) * δ_DFR + δ_DFR :=
              le_add_right le_rfl
            gcongr)
        · exact h.2.trans (by
            have hle : (qRO .H_FO : ℝ≥0∞) * δ_DFR ≤ (qRO .H_FO : ℝ≥0∞) * δ_DFR + δ_DFR :=
              le_add_right le_rfl
            gcongr)
      | none =>
        let B_dfr : Set T.FoRand :=
          {r | ∃ j : Fin M, pubPkh j = pkh ∧
            alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m}
        have hbadDfr : (uniform T.FoRand).toOuterMeasure B_dfr ≤ δ_DFR := by
          by_cases hex : ∃ j : Fin M, pubPkh j = pkh
          · obtain ⟨j₀, hj₀⟩ := hex
            have hsub : B_dfr ⊆
                {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j₀).2 m) ≠ m} := by
              rintro r ⟨j, hj, hfail⟩
              have hjeq : j = j₀ := hinj (hj.trans hj₀.symm)
              rwa [← hjeq]
            exact ((uniform T.FoRand).toOuterMeasure.mono hsub).trans (hDFR j₀ m)
          · have hemp : B_dfr = ∅ := by
              ext r; simp only [B_dfr, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨j, hj, -⟩; exact hex ⟨j, hj⟩
            rw [hemp]
            simp
        have hgood (r : T.FoRand) (hr : r ∉ B_dfr) := ih r
          (advFoLog := (m, pkh, r) :: advFoLog)
          (log := ⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log)
          (List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hlook, hnodup⟩)
          ⟨fun m' pkh' r' hm => by
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsyncFo.1 m' pkh' r' hm'),
           fun m' pkh' r' hl => by
            by_cases heq : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) = ⟨.H_FO, (m, pkh)⟩
            · cases heq
              rw [List.dlookup_cons_eq] at hl
              have hr' : r = r' := Option.some.inj hl
              subst hr'; exact List.mem_cons_self
            · rw [dlookup_cons_ne' heq] at hl
              exact List.mem_cons_of_mem _ (hsyncFo.2 m' pkh' r' hl)⟩
          (fun j => by simpa [List.dlookup] using hsyncPk j)
          (fun ⟨j, m', r', hmem, hfail⟩ => by
            rcases List.mem_cons.mp hmem with heq | hmem'
            · cases heq; exact hr ⟨j, rfl, hfail⟩
            · exact hnoDfr ⟨j, m', r', hmem', hfail⟩)
          (fun ⟨d', hd'⟩ => by
            rcases List.mem_cons.mp hd' with heq | hd''
            · cases heq
            · exact hnoDiv ⟨d', hd''⟩)
          (by simpa [OracleSpec.Log.count, List.countP_cons] using hbKDF')
          (by simpa [OracleSpec.Log.count, List.countP_cons] using hbPk')
          (by
            have hcnt : OracleSpec.Log.count (⟨⟨XiphosOracleId.H_FO, (m, pkh)⟩, r⟩ :: log) .H_FO =
                log.count .H_FO + 1 := by
              simp [OracleSpec.Log.count]
            omega)
        have hcast : ((qRO .H_FO + 1 : ℕ) : ℝ≥0∞) * δ_DFR = δ_DFR + (qRO .H_FO : ℝ≥0∞) * δ_DFR := by
          push_cast; ring
        rw [hcast]
        constructor
        · rw [PMF.toOuterMeasure_bind_apply]
          calc ∑' r, (uniform T.FoRand) r * _
              ≤ ∑' r, (B_dfr.indicator (uniform T.FoRand) r +
                  (uniform T.FoRand) r * (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec)) := by
                refine ENNReal.tsum_le_tsum fun r => ?_
                by_cases hr : r ∈ B_dfr
                · rw [Set.indicator_of_mem hr]
                  refine le_add_right ?_
                  have h1 := pmf_le_one ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                    (k r)).runRandom (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log)) {y | y.1 ∈ E}
                  calc (uniform T.FoRand) r * _ ≤ (uniform T.FoRand) r * 1 := by gcongr
                    _ = (uniform T.FoRand) r := mul_one _
                · rw [Set.indicator_of_notMem hr, zero_add]
                  have hg := (hgood r hr).1; gcongr
            _ = (uniform T.FoRand).toOuterMeasure B_dfr +
                  (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery .H_FO (m, pkh) k)
                      advFoLog).runRandom log).toOuterMeasure {y | y.1 ∈ E} +
                    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery .H_FO (m, pkh) k)
                      advFoLog).runRandom log).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
                    (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) := by
                simp only [compileCcaGame2, MultiOracleComp.runRandom, hlook]
                simp_rw [ENNReal.tsum_add, mul_add, ENNReal.tsum_add, ← PMF.toOuterMeasure_apply,
                  ENNReal.tsum_mul_right, (uniform T.FoRand).tsum_coe, one_mul,
                  PMF.toOuterMeasure_bind_apply]
            _ ≤ _ := by
                simp only [compileCcaGame2, MultiOracleComp.runRandom, hlook]
                calc (uniform T.FoRand).toOuterMeasure B_dfr + _
                    ≤ δ_DFR + _ := by gcongr
                  _ = _ := by ac_rfl
        · rw [PMF.toOuterMeasure_bind_apply]
          calc ∑' r, (uniform T.FoRand) r * _
              ≤ ∑' r, (B_dfr.indicator (uniform T.FoRand) r +
                  (uniform T.FoRand) r * (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec)) := by
                refine ENNReal.tsum_le_tsum fun r => ?_
                by_cases hr : r ∈ B_dfr
                · rw [Set.indicator_of_mem hr]
                  refine le_add_right ?_
                  have h1 := pmf_le_one ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
                    (k r) ((m, pkh, r) :: advFoLog)).runRandom (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log)) {y | y.1 ∈ E}
                  calc (uniform T.FoRand) r * _ ≤ (uniform T.FoRand) r * 1 := by gcongr
                    _ = (uniform T.FoRand) r := mul_one _
                · rw [Set.indicator_of_notMem hr, zero_add]
                  have hg := (hgood r hr).2; gcongr
            _ = (uniform T.FoRand).toOuterMeasure B_dfr +
                  (((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (.roQuery .H_FO (m, pkh) k)).runRandom
                      log).toOuterMeasure {y | y.1 ∈ E} +
                    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery .H_FO (m, pkh) k)
                      advFoLog).runRandom log).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
                    (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) := by
                simp only [compileCcaGame1, compileCcaGame2, MultiOracleComp.runRandom, hlook]
                simp_rw [ENNReal.tsum_add, mul_add, ENNReal.tsum_add, ← PMF.toOuterMeasure_apply,
                  ENNReal.tsum_mul_right, (uniform T.FoRand).tsum_coe, one_mul,
                  PMF.toOuterMeasure_bind_apply]
            _ ≤ _ := by
                simp only [compileCcaGame1, compileCcaGame2, MultiOracleComp.runRandom, hlook]
                calc (uniform T.FoRand).toOuterMeasure B_dfr + _
                    ≤ δ_DFR + _ := by gcongr
                  _ = _ := by ac_rfl
    | H_ct =>
      exact game12_roQuery_other_step alg s pubKeys pubPkh unpubSeed ivkC challenge
        hnodup hsyncFo hsyncPk hnoDfr hnoDiv E .H_ct (by decide) (by decide) t k ih hbKDF hbPk hbFO rfl
    | H_ss =>
      exact game12_roQuery_other_step alg s pubKeys pubPkh unpubSeed ivkC challenge
        hnodup hsyncFo hsyncPk hnoDfr hnoDiv E .H_ss (by decide) (by decide) t k ih hbKDF hbPk hbFO rfl
    | H_fb =>
      exact game12_roQuery_other_step alg s pubKeys pubPkh unpubSeed ivkC challenge
        hnodup hsyncFo hsyncPk hnoDfr hnoDiv E .H_fb (by decide) (by decide) t k ih hbKDF hbPk hbFO rfl
    | H_pk =>
      exact game12_roQuery_other_step alg s pubKeys pubPkh unpubSeed ivkC challenge
        hnodup hsyncFo hsyncPk hnoDfr hnoDiv E .H_pk (by decide) (by decide) t k ih hbKDF hbPk hbFO rfl
    | H_KDF =>
      exact game12_roQuery_other_step alg s pubKeys pubPkh unpubSeed ivkC challenge
        hnodup hsyncFo hsyncPk hnoDfr hnoDiv E .H_KDF (by decide) (by decide) t k ih hbKDF hbPk hbFO rfl
  | @decQuery dq k qRO qD _ ih =>
    have hcastD : ((qD + 1 : ℕ) : ℝ≥0∞) * ε_dec = (qD : ℝ≥0∞) * ε_dec + ε_dec := by
      push_cast; ring
    simp only [compileCcaGame1, compileCcaGame2]
    by_cases hch : dq = challenge
    · simp only [hch, ↓reduceIte]
      have h := ih .botStage1 hnodup hsyncFo hsyncPk hnoDfr hnoDiv (by omega) hbPk hbFO
      rw [hcastD]
      exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
        h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
    · simp only [hch, ↓reduceIte]
      cases hfo : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog with
      | none =>
        -- Unmatched case: `simDecapU12Comp` immediately returns `botStage1` without querying `O`.
        -- Use `runRandom_bind_diff_le` to absorb Game 1's extra oracle queries cleanly!
        have hsimPure : simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq = .pure .botStage1 := by
          simp [simDecapU12Comp, hfo]
        rw [hsimPure]
        have hbindPure : ((MultiOracleComp.pure U12Outcome.botStage1) >>= fun out =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) =
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k .botStage1) advFoLog := rfl
        rw [hbindPure]
        have hdiff := runRandom_bind_diff_le
          (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq) .botStage1
          (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)) log E
        have hstepBad : ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).toOuterMeasure
            {y | y.1 ≠ .botStage1} ≤ ε_dec := by
          refine (decapU12Game1Comp_unmatched_prob_le alg s pubKeys pubPkh unpubSeed ivkC dq
            hSpread hAead hsyncFo hsyncPk hnoDiv hfo).trans ?_
          dsimp only [ε_dec]
          gcongr
          · exact_mod_cast (show log.count .H_KDF ≤ bKDF by omega)
          · exact_mod_cast (show log.count .H_pk ≤ bPk by omega)
          · exact_mod_cast (show log.count .H_FO ≤ bFO by omega)
        have hih := ih .botStage1 hnodup hsyncFo hsyncPk hnoDfr hnoDiv (by omega) hbPk hbFO
        rw [hcastD]
        constructor
        · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k .botStage1)).runRandom
                log).toOuterMeasure {z | z.1 ∈ E} +
              ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).toOuterMeasure
                {y | y.1 ≠ .botStage1} := hdiff.1
            _ ≤ (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) + ε_dec := by
                have h1 := hih.1; gcongr
            _ = _ := by ring
        · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k .botStage1)).runRandom
                log).toOuterMeasure {z | z.1 ∈ E} + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR +
              (qD : ℝ≥0∞) * ε_dec := hih.2
            _ ≤ (((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                  compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom
                  log).toOuterMeasure {z | z.1 ∈ E} + ε_dec) +
                _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec := by
                have h2 : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                    (k .botStage1)).runRandom log).toOuterMeasure {z | z.1 ∈ E} ≤
                  ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
                    compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom
                    log).toOuterMeasure {z | z.1 ∈ E} + ε_dec :=
                  hdiff.2.trans (by gcongr)
                gcongr
            _ = _ := by ac_rfl
      | some jm =>
        -- Matched case: `findRecordedFo?` found `(j₀, m₀)`. Since `¬ HasDfrHit log`,
        -- `m₀ = alg.pkeDecrypt s dq.ctX`, so Game 1 and Game 2 share the exact same
        -- `H_ct >> H_ss >> H_KDF` prefix!
        obtain ⟨j₀, m₀⟩ := jm
        obtain ⟨r₀, hmem₀, hct₀⟩ := findRecordedFo_some hfo
        have hmEq : m₀ = alg.pkeDecrypt s dq.ctX := by
          by_contra hne
          exact hnoDfr ⟨j₀, m₀, r₀, hsyncFo.1 m₀ (pubPkh j₀) r₀ hmem₀, by rw [hct₀]; exact Ne.symm hne⟩
        let ecdhSS := alg.kaAgree ivkC dq.epk
        let pref : MultiOracleComp (xiphosOracleSpec T) T.AeadKey :=
          .query .H_ct dq.ctX fun cth =>
          .query .H_ss (m₀, cth) fun ssX =>
          .query .H_KDF (ecdhSS, dq.epk, ssX) fun kEnc => .pure kEnc
        let cont1 : T.AeadKey → MultiOracleComp (xiphosOracleSpec T) α := fun kEnc =>
          (match alg.aeadDecrypt kEnc dq.aeadCt with
          | none => .pure .botStage1
          | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt) >>= fun out =>
            compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)
        let cont2 : T.AeadKey → MultiOracleComp (xiphosOracleSpec T) α := fun kEnc =>
          (match alg.aeadDecrypt kEnc dq.aeadCt with
          | none => .pure .botStage1
          | some pt =>
            if hasRecordedMatch alg pubKeys pubPkh dq.ctX m₀ (alg.extractDiv pt) advFoLog then
              match alg.checkNote ivkC dq.epk pt with
              | none => .pure .botStage2
              | some n => .pure (.note n)
            else .pure .botStage1) >>= fun out =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog
        have hcomp1 : (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
            compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)) = (pref >>= cont1) := by
          simp only [decapU12Game1Comp, pref, cont1, ← hmEq, ecdhSS, Bind.bind, MultiOracleComp.bind]
        have hcomp2 : (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq >>= fun out =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) = (pref >>= cont2) := by
          simp only [simDecapU12Comp, hfo, pref, cont2, ecdhSS, Bind.bind, MultiOracleComp.bind]
        -- Properties of any `(kEnc, log1)` in `(pref.runRandom log).support`.
        have hprefProps (kEnc : T.AeadKey) (log1 : (xiphosOracleSpec T).Log)
            (hsup : (kEnc, log1) ∈ (pref.runRandom log).support) :
            log1.NodupKeys ∧ FoLogSynced advFoLog log1 ∧ PubPkhSynced pubKeys pubPkh log1 ∧
            ¬ HasDfrHit alg s pubKeys pubPkh log1 ∧ ¬ HasDivHit unpubSeed log1 ∧
            log1.count .H_KDF ≤ log.count .H_KDF + 1 ∧
            log1.count .H_pk = log.count .H_pk ∧
            log1.count .H_FO = log.count .H_FO := by
          have hstep (i : XiphosOracleId) (hnot : i ≠ .H_div ∧ i ≠ .H_FO ∧ i ≠ .H_pk)
              (t : (xiphosOracleSpec T).domain i)
              (kf : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) T.AeadKey)
              (l0 : (xiphosOracleSpec T).Log)
              (hnd : l0.NodupKeys) (hfo0 : FoLogSynced advFoLog l0)
              (hpk0 : PubPkhSynced pubKeys pubPkh l0)
              (hdfr0 : ¬ HasDfrHit alg s pubKeys pubPkh l0)
              (hdiv0 : ¬ HasDivHit unpubSeed l0)
              (h0 : (kEnc, log1) ∈ ((MultiOracleComp.query i t kf).runRandom l0).support) :
              ∃ r l1, (kEnc, log1) ∈ ((kf r).runRandom l1).support ∧
                l1.NodupKeys ∧ FoLogSynced advFoLog l1 ∧ PubPkhSynced pubKeys pubPkh l1 ∧
                ¬ HasDfrHit alg s pubKeys pubPkh l1 ∧ ¬ HasDivHit unpubSeed l1 ∧
                l1.count .H_KDF ≤ l0.count .H_KDF + (if i = .H_KDF then 1 else 0) ∧
                l1.count .H_pk = l0.count .H_pk ∧
                l1.count .H_FO = l0.count .H_FO := by
            simp only [MultiOracleComp.runRandom] at h0
            cases hlook : l0.dlookup ⟨i, t⟩ with
            | some r =>
              rw [hlook] at h0; dsimp only at h0
              exact ⟨r, l0, h0, hnd, hfo0, hpk0, hdfr0, hdiv0, Nat.le_add_right _ _, rfl, rfl⟩
            | none =>
              rw [hlook] at h0; dsimp only at h0
              obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
              refine ⟨r, ⟨⟨i, t⟩, r⟩ :: l0, hr,
                List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hlook, hnd⟩,
                ⟨fun m' pkh' r' hm => List.mem_cons_of_mem _ (hfo0.1 m' pkh' r' hm),
                 fun m' pkh' r' hl => hfo0.2 m' pkh' r' (by
                   have hne : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
                     intro heq; cases heq; exact hnot.2.1 rfl
                   rwa [dlookup_cons_ne' hne] at hl)⟩,
                (fun j => by
                  have hne : (⟨.H_pk, (pubKeys j).2⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ := by
                    intro heq; cases heq; exact hnot.2.2 rfl
                  rw [dlookup_cons_ne' hne]; exact hpk0 j),
                (fun ⟨j, m', r', hmem, hfail⟩ => by
                  rcases List.mem_cons.mp hmem with heq | hmem'
                  · cases heq; exact hnot.2.1 rfl
                  · exact hdfr0 ⟨j, m', r', hmem', hfail⟩),
                (fun ⟨d', hd'⟩ => by
                  rcases List.mem_cons.mp hd' with heq | hd''
                  · cases heq; exact hnot.1 rfl
                  · exact hdiv0 ⟨d', hd''⟩),
                (by simp [OracleSpec.Log.count, List.countP_cons]),
                (by simp [OracleSpec.Log.count, hnot.2.2]),
                (by simp [OracleSpec.Log.count, hnot.2.1])⟩
          obtain ⟨_, l1, h1, nd1, fo1, pk1, dfr1, div1, ck1, cp1, cf1⟩ :=
            hstep .H_ct ⟨by decide, by decide, by decide⟩ _ _ log hnodup hsyncFo hsyncPk hnoDfr
              hnoDiv hsup
          obtain ⟨_, l2, h2, nd2, fo2, pk2, dfr2, div2, ck2, cp2, cf2⟩ :=
            hstep .H_ss ⟨by decide, by decide, by decide⟩ _ _ l1 nd1 fo1 pk1 dfr1 div1 h1
          obtain ⟨k', l3, h3, nd3, fo3, pk3, dfr3, div3, ck3, cp3, cf3⟩ :=
            hstep .H_KDF ⟨by decide, by decide, by decide⟩ _ _ l2 nd2 fo2 pk2 dfr2 div2 h2
          simp only [MultiOracleComp.runRandom] at h3
          obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)
          simp only [reduceCtorEq, ↓reduceIte, add_zero] at ck1 ck2
          simp only [↓reduceIte] at ck3
          exact ⟨nd3, fo3, pk3, dfr3, div3, by omega, by omega, by omega⟩
        -- Pointwise coupling for every `(kEnc, log1)` in `(pref.runRandom log).support`.
        have hcont (kEnc : T.AeadKey) (log1 : (xiphosOracleSpec T).Log)
            (hsup : (kEnc, log1) ∈ (pref.runRandom log).support) :
            ((cont1 kEnc).runRandom log1).toOuterMeasure {y | y.1 ∈ E} ≤
              ((cont2 kEnc).runRandom log1).toOuterMeasure {y | y.1 ∈ E} +
              ((cont2 kEnc).runRandom log1).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
              (qRO .H_FO : ℝ≥0∞) * δ_DFR + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_dec ∧
            ((cont2 kEnc).runRandom log1).toOuterMeasure {y | y.1 ∈ E} ≤
              ((cont1 kEnc).runRandom log1).toOuterMeasure {y | y.1 ∈ E} +
              ((cont2 kEnc).runRandom log1).toOuterMeasure {y | HasDivHit unpubSeed y.2} +
              (qRO .H_FO : ℝ≥0∞) * δ_DFR + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_dec := by
          obtain ⟨nd1, fo1, pk1, dfr1, div1, ck1, cp1, cf1⟩ := hprefProps kEnc log1 hsup
          dsimp only [cont1, cont2]
          cases hdec : alg.aeadDecrypt kEnc dq.aeadCt with
          | none =>
            dsimp only [Bind.bind, MultiOracleComp.bind]
            have h := ih .botStage1 nd1 fo1 pk1 dfr1 div1 (by omega) (by omega) (by omega)
            rw [hcastD]
            exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
              h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
          | some pt =>
            dsimp only
            cases hm : hasRecordedMatch alg pubKeys pubPkh dq.ctX m₀ (alg.extractDiv pt) advFoLog with
            | true =>
              -- Both Stage 1 checks agree deterministically on `log1`!
              obtain ⟨j, hj, r, hf, hmem, hct⟩ := hasRecordedMatch_true hm
              have hfoLook : log1.dlookup ⟨.H_FO, (m₀, pubPkh j)⟩ = some r :=
                dlookup_of_mem_nodup nd1 (fo1.1 m₀ (pubPkh j) r hmem)
              have hsufEq : ((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt >>=
                  fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom
                    log1) =
                  ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                    (k (match alg.checkNote ivkC dq.epk pt with
                        | none => .botStage2
                        | some n => .note n))).runRandom log1) := by
                dsimp only [decapU12Game1Suffix]
                rw [hf]
                simp only [Bind.bind, MultiOracleComp.bind]
                rw [runRandom_query_some (pk1 j), runRandom_query_some hfoLook, ite_eq_left hct.symm]
                cases alg.checkNote ivkC dq.epk pt <;> rfl
              rw [hsufEq]
              have hsimEq : ((match alg.checkNote ivkC dq.epk pt with
                    | none => MultiOracleComp.pure U12Outcome.botStage2
                    | some n => MultiOracleComp.pure (U12Outcome.note n)) >>= fun out =>
                  compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) =
                  compileCcaGame2 alg pubKeys pubPkh ivkC challenge
                    (k (match alg.checkNote ivkC dq.epk pt with
                        | none => .botStage2
                        | some n => .note n)) advFoLog := by
                cases alg.checkNote ivkC dq.epk pt <;> rfl
              rw [ite_eq_left rfl, hsimEq]
              have h := ih (match alg.checkNote ivkC dq.epk pt with
                  | none => .botStage2
                  | some n => .note n) nd1 fo1 pk1 dfr1 div1 (by omega) (by omega) (by omega)
              rw [hcastD]
              exact ⟨h.1.trans (by gcongr; exact le_add_right le_rfl),
                h.2.trans (by gcongr; exact le_add_right le_rfl)⟩
            | false =>
              -- Simulator returns `botStage1`; apply `runRandom_bind_diff_le` + suffix bound!
              rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
              have hbindP : ((MultiOracleComp.pure U12Outcome.botStage1) >>= fun out =>
                  compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) =
                  compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k .botStage1) advFoLog := rfl
              rw [hbindP]
              have hdiff := runRandom_bind_diff_le
                (decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt) .botStage1
                (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)) log1 E
              have hsufBad : ((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt).runRandom
                  log1).toOuterMeasure {y | y.1 ≠ .botStage1} ≤ ε_dec := by
                refine (decapU12Game1Suffix_prob_le alg s pubKeys pubPkh unpubSeed ivkC dq m₀ pt
                  hSpread fo1 pk1 div1 hm).trans ?_
                dsimp only [ε_dec]
                have hle : (log1.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed +
                    (log1.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ ≤
                    (bPk : ℝ≥0∞) / Fintype.card T.Seed + (bFO : ℝ≥0∞) / Fintype.card T.PkHash + γ := by
                  gcongr
                  · exact_mod_cast (show log1.count .H_pk ≤ bPk by omega)
                  · exact_mod_cast (show log1.count .H_FO ≤ bFO by omega)
                refine hle.trans ?_
                rw [add_assoc (ε_aead + _), add_assoc (ε_aead + _)]
                exact le_add_self
              have hih := ih .botStage1 nd1 fo1 pk1 dfr1 div1 (by omega) (by omega) (by omega)
              rw [hcastD]
              constructor
              · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                      (k .botStage1)).runRandom log1).toOuterMeasure {z | z.1 ∈ E} +
                    ((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt).runRandom
                      log1).toOuterMeasure {y | y.1 ≠ .botStage1} := hdiff.1
                  _ ≤ (_ + _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) + ε_dec := by
                      have h1 := hih.1; gcongr
                  _ = _ := by ac_rfl
              · calc _ ≤ ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                      (k .botStage1)).runRandom log1).toOuterMeasure {z | z.1 ∈ E} +
                    _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec := hih.2
                  _ ≤ (((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt >>= fun out =>
                        compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom
                        log1).toOuterMeasure {z | z.1 ∈ E} + ε_dec) +
                      _ + (qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec := by
                      have h2 : ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                          (k .botStage1)).runRandom log1).toOuterMeasure {z | z.1 ∈ E} ≤
                        ((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt >>= fun out =>
                          compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom
                          log1).toOuterMeasure {z | z.1 ∈ E} + ε_dec :=
                        hdiff.2.trans (by gcongr)
                      gcongr
                  _ = _ := by ac_rfl
        rw [hcomp1, hcomp2]
        constructor
        · rw [runRandom_bind pref cont1, PMF.toOuterMeasure_bind_apply]
          calc ∑' y, (pref.runRandom log) y * ((cont1 y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E}
              ≤ ∑' y, (pref.runRandom log) y *
                  (((cont2 y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
                    ((cont2 y.1).runRandom y.2).toOuterMeasure {z | HasDivHit unpubSeed z.2} +
                    (qRO .H_FO : ℝ≥0∞) * δ_DFR + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_dec) := by
                refine ENNReal.tsum_le_tsum fun ⟨kEnc, log1⟩ => ?_
                by_cases hsup : (kEnc, log1) ∈ (pref.runRandom log).support
                · have h := (hcont kEnc log1 hsup).1; gcongr
                · have hz : (pref.runRandom log) (kEnc, log1) = 0 := by
                    simpa [PMF.mem_support_iff] using hsup
                  simp [hz]
            _ = _ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                  (pref.runRandom log).tsum_coe, one_mul, runRandom_bind pref cont2,
                  PMF.toOuterMeasure_bind_apply]
        · rw [runRandom_bind pref cont2, PMF.toOuterMeasure_bind_apply]
          calc ∑' y, (pref.runRandom log) y * ((cont2 y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E}
              ≤ ∑' y, (pref.runRandom log) y *
                  (((cont1 y.1).runRandom y.2).toOuterMeasure {z | z.1 ∈ E} +
                    ((cont2 y.1).runRandom y.2).toOuterMeasure {z | HasDivHit unpubSeed z.2} +
                    (qRO .H_FO : ℝ≥0∞) * δ_DFR + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_dec) := by
                refine ENNReal.tsum_le_tsum fun ⟨kEnc, log1⟩ => ?_
                by_cases hsup : (kEnc, log1) ∈ (pref.runRandom log).support
                · have h := (hcont kEnc log1 hsup).2; gcongr
                · have hz : (pref.runRandom log) (kEnc, log1) = 0 := by
                    simpa [PMF.mem_support_iff] using hsup
                  simp [hz]
            _ = _ := by
                rw [runRandom_bind pref cont1]
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
                  (pref.runRandom log).tsum_coe, one_mul]
                simp only [PMF.toOuterMeasure_bind_apply]

/-! ## Setup log, Game 1 → Game 2 hop bound, and Theorem 1 (Berik U-12 Zero-`s` Leakage) -/

/-- Build the initial random-oracle log pre-populated with the `M` published public-key hashes
`⟨⟨.H_pk, (pubKeys j).2⟩, pubPkh j⟩`. -/
def setupPubPkLog {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) : (xiphosOracleSpec T).Log :=
  (List.finRange M).map fun j => ⟨⟨.H_pk, (pubKeys j).2⟩, pubPkh j⟩

/-- `setupPubPkLog` has no duplicate keys whenever `j ↦ (pubKeys j).2` is injective. -/
theorem setupPubPkLog_nodupKeys {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (hinjPk : Function.Injective fun j => (pubKeys j).2) :
    (setupPubPkLog pubKeys pubPkh).NodupKeys := by
  rw [List.NodupKeys, setupPubPkLog, List.keys, List.map_map]
  refine List.Nodup.map ?_ (List.nodup_finRange M)
  intro j₁ j₂ heq
  exact hinjPk (eq_of_heq (Sigma.mk.inj heq).2)

/-- `setupPubPkLog` satisfies `PubPkhSynced` whenever `j ↦ (pubKeys j).2` is injective. -/
theorem setupPubPkLog_pubPkhSynced {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (hinjPk : Function.Injective fun j => (pubKeys j).2) :
    PubPkhSynced pubKeys pubPkh (setupPubPkLog pubKeys pubPkh) := fun j =>
  dlookup_of_mem_nodup (setupPubPkLog_nodupKeys pubKeys pubPkh hinjPk)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

/-- `setupPubPkLog` contains exactly `M` entries for `H_pk` and `0` entries for every other oracle. -/
theorem setupPubPkLog_count {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (i : XiphosOracleId) :
    (setupPubPkLog pubKeys pubPkh).count i = if i = .H_pk then M else 0 := by
  simp only [OracleSpec.Log.count, setupPubPkLog, List.countP_map, Function.comp_def]
  cases i with
  | H_pk => simp
  | H_div | H_ct | H_ss | H_fb | H_FO | H_KDF => simp

/-- **Game 1 → Game 2 hop bound (`game12_hop_prob_le`).** For any adaptive `CcaAdversary` with
query budget `(qRO, qD)` (receiving classical `ivk_c` explicitly!), any `M` distinct published
public keys with distinct hashes `pubPkh`, and any distinguishing event `E`, replacing real
`O_Dec^{U12}` (`compileCcaGame1`, which uses `s`) with the secret-free simulator
(`compileCcaGame2`, which takes zero access to `s`) changes the probability of `E` by at most:
`qRO .H_div / |Seed| + qRO .H_FO * δ_DFR + qD * (ε_aead + (qRO .H_KDF + qD) / |SharedSecret| + (M + qRO .H_pk) / |Seed| + qRO .H_FO / |PkHash| + γ)`. -/
theorem game12_hop_prob_le {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2)
    (hinjPkh : Function.Injective pubPkh)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (E : Set α) :
    let initLog := setupPubPkLog pubKeys pubPkh
    let bound : ℝ≥0∞ :=
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (qD : ℝ≥0∞) * (ε_aead +
          ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
          ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    ((uniform T.Seed).bind fun unpubSeed =>
      (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom initLog).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog).toOuterMeasure
        {y | y.1 ∈ E} + bound ∧
    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((uniform T.Seed).bind fun unpubSeed =>
        (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom initLog).toOuterMeasure
          {y | y.1 ∈ E} + bound := by
  intro initLog bound
  have hnd : initLog.NodupKeys := setupPubPkLog_nodupKeys pubKeys pubPkh hinjPk
  have hpk : PubPkhSynced pubKeys pubPkh initLog :=
    setupPubPkLog_pubPkhSynced pubKeys pubPkh hinjPk
  have hfo : FoLogSynced [] initLog :=
    ⟨fun _ _ _ hm => (by cases hm),
     fun m pkh r hl => by
       have hmem := List.of_mem_dlookup hl
       obtain ⟨j, -, heq⟩ := List.mem_map.mp hmem
       cases heq⟩
  have hdfr0 : ¬ HasDfrHit alg s pubKeys pubPkh initLog := by
    rintro ⟨j, m, r, hmem, -⟩
    obtain ⟨j', -, heq⟩ := List.mem_map.mp hmem
    cases heq
  have hdiv0 (unpubSeed : T.Seed) : ¬ HasDivHit unpubSeed initLog := by
    rintro ⟨d, hmem⟩
    obtain ⟨⟨⟨i, x⟩, r⟩, hmem', heq⟩ := List.mem_map.mp hmem
    obtain ⟨j', -, heq'⟩ := List.mem_map.mp hmem'
    cases heq'
    cases heq
  have hcKDF : initLog.count .H_KDF = 0 := by
    simpa using setupPubPkLog_count pubKeys pubPkh .H_KDF
  have hcPk : initLog.count .H_pk = M := by
    simpa using setupPubPkLog_count pubKeys pubPkh .H_pk
  have hcFO : initLog.count .H_FO = 0 := by
    simpa using setupPubPkLog_count pubKeys pubPkh .H_FO
  have hcDiv : initLog.count .H_div = 0 := by
    simpa using setupPubPkLog_count pubKeys pubPkh .H_div
  -- Average the `HasDivHit unpubSeed` bad-event probability over uniform `unpubSeed`.
  let P2 := (compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog
  have hdivAvg : ∑' unpubSeed, (uniform T.Seed) unpubSeed *
      P2.toOuterMeasure {y | HasDivHit unpubSeed y.2} ≤
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
    calc ∑' unpubSeed, (uniform T.Seed) unpubSeed * P2.toOuterMeasure {y | HasDivHit unpubSeed y.2}
        = ∑' unpubSeed, ∑' y, (uniform T.Seed) unpubSeed *
            {y | HasDivHit unpubSeed y.2}.indicator P2 y := by
          refine tsum_congr fun unpubSeed => ?_
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      _ = ∑' y, P2 y * (uniform T.Seed).toOuterMeasure {ms | HasDivHit ms y.2} := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun y => ?_
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ms => ?_
          by_cases h : HasDivHit ms y.2
          · rw [Set.indicator_of_mem (show y ∈ {y | HasDivHit ms y.2} from h),
              Set.indicator_of_mem (show ms ∈ {ms | HasDivHit ms y.2} from h), mul_comm]
          · rw [Set.indicator_of_notMem (show y ∉ {y | HasDivHit ms y.2} from h),
              Set.indicator_of_notMem (show ms ∉ {ms | HasDivHit ms y.2} from h),
              mul_zero, mul_zero]
      _ ≤ ∑' y, P2 y * ((qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          by_cases hy : y ∈ P2.support
          · have hcnt : y.2.count .H_div ≤ qRO .H_div := by
              have hle := compileCcaGame2_div_count_le alg pubKeys pubPkh ivkC challenge hq hy
              omega
            have hcard : (uniform T.Seed).toOuterMeasure {ms | HasDivHit ms y.2} ≤
                (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
              rw [uniform_apply_set]
              gcongr
              exact_mod_cast (ncard_divSeeds_le y.2).trans hcnt
            gcongr
          · have hz : P2 y = 0 := by simpa [PMF.mem_support_iff] using hy
            simp [hz]
      _ = (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
          rw [ENNReal.tsum_mul_right, P2.tsum_coe, one_mul]
  have hstep (unpubSeed : T.Seed) := game12_fixed_seed_ind alg s pubKeys pubPkh hinjPkh unpubSeed
    ivkC challenge hDFR hSpread hAead (bKDF := qRO .H_KDF + qD) (bPk := M + qRO .H_pk)
    (bFO := qRO .H_FO) hq hnd hfo hpk hdfr0 (hdiv0 unpubSeed)
    (by omega) (by omega) (by omega) E
  constructor
  · rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' unpubSeed, (uniform T.Seed) unpubSeed *
          ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom initLog).toOuterMeasure
            {y | y.1 ∈ E}
        ≤ ∑' unpubSeed, (uniform T.Seed) unpubSeed *
            (P2.toOuterMeasure {y | y.1 ∈ E} +
              P2.toOuterMeasure {y | HasDivHit unpubSeed y.2} +
              (qRO .H_FO : ℝ≥0∞) * δ_DFR +
              (qD : ℝ≥0∞) * (ε_aead +
                ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
                ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)) := by
          refine ENNReal.tsum_le_tsum fun unpubSeed => ?_
          have h := (hstep unpubSeed).1; gcongr
      _ = P2.toOuterMeasure {y | y.1 ∈ E} +
            (∑' unpubSeed, (uniform T.Seed) unpubSeed *
              P2.toOuterMeasure {y | HasDivHit unpubSeed y.2}) +
            (qRO .H_FO : ℝ≥0∞) * δ_DFR +
            (qD : ℝ≥0∞) * (ε_aead +
              ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
              ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
              (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ) := by
          simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
            (uniform T.Seed).tsum_coe, one_mul]
      _ ≤ P2.toOuterMeasure {y | y.1 ∈ E} + bound := by
          dsimp only [bound]
          calc P2.toOuterMeasure {y | y.1 ∈ E} + _ + _ + _
              ≤ P2.toOuterMeasure {y | y.1 ∈ E} +
                  (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed + _ + _ := by gcongr
            _ = _ := by ring
  · calc P2.toOuterMeasure {y | y.1 ∈ E}
        = ∑' unpubSeed, (uniform T.Seed) unpubSeed * P2.toOuterMeasure {y | y.1 ∈ E} := by
          rw [ENNReal.tsum_mul_right, (uniform T.Seed).tsum_coe, one_mul]
      _ ≤ ∑' unpubSeed, (uniform T.Seed) unpubSeed *
            (((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom
                initLog).toOuterMeasure {y | y.1 ∈ E} +
              P2.toOuterMeasure {y | HasDivHit unpubSeed y.2} +
              (qRO .H_FO : ℝ≥0∞) * δ_DFR +
              (qD : ℝ≥0∞) * (ε_aead +
                ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
                ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
                (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)) := by
          refine ENNReal.tsum_le_tsum fun unpubSeed => ?_
          have h := (hstep unpubSeed).2; gcongr
      _ = ((uniform T.Seed).bind fun unpubSeed =>
            (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom
              initLog).toOuterMeasure {y | y.1 ∈ E} +
            (∑' unpubSeed, (uniform T.Seed) unpubSeed *
              P2.toOuterMeasure {y | HasDivHit unpubSeed y.2}) +
            (qRO .H_FO : ℝ≥0∞) * δ_DFR +
            (qD : ℝ≥0∞) * (ε_aead +
              ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
              ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
              (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ) := by
          simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
            (uniform T.Seed).tsum_coe, one_mul, PMF.toOuterMeasure_bind_apply]
      _ ≤ _ := by
          dsimp only [bound]
          calc _ + (∑' unpubSeed, (uniform T.Seed) unpubSeed *
                P2.toOuterMeasure {y | HasDivHit unpubSeed y.2}) + _ + _
              ≤ _ + (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed + _ + _ := by gcongr
            _ = _ := by ring

/-- **Theorem 1 (Berik U-12 Zero-`s` Leakage).** Let `A` be any adaptive IND-CCA2 + U-12 adversary
with query budget `(qRO, qD)` that receives the classical incoming viewing key `ivk_c` explicitly
(modeling full post-quantum ECDLP compromise) and observes the full 3-outcome U-12 oracle
`O_Dec^{U12}` (`botStage1 | botStage2 | note`). Then the entire `O_Dec^{U12}` oracle — including
every `botStage2` vs `note` distinction — is simulated by `compileCcaGame2` using **zero access to
the Xiphos secret vector `s`**, with distinguishing advantage bounded by the Game 1 → Game 2 bound
of `game12_hop_prob_le` (baseline Kopis honest DFR `qRO .H_FO * δ_DFR` plus negligible ROM,
spreadness, and AEAD integrity terms). -/
theorem u12_zero_s_leakage_prob_le {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2)
    (hinjPkh : Function.Injective pubPkh)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (E : Set α) :
    let initLog := setupPubPkLog pubKeys pubPkh
    let bound : ℝ≥0∞ :=
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (qD : ℝ≥0∞) * (ε_aead +
          ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
          ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
          (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    ((uniform T.Seed).bind fun unpubSeed =>
      (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom initLog).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog).toOuterMeasure
        {y | y.1 ∈ E} + bound ∧
    ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog).toOuterMeasure
        {y | y.1 ∈ E} ≤
      ((uniform T.Seed).bind fun unpubSeed =>
        (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom initLog).toOuterMeasure
          {y | y.1 ∈ E} + bound :=
  game12_hop_prob_le alg s pubKeys pubPkh hinjPk hinjPkh ivkC challenge hDFR hSpread hAead hq E

end Xiphos.Security
