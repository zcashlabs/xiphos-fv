module

public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Model
public import Xiphos.Security.Game01

@[expose] public section

/-!
# Game 1 → Game 2 and Theorem 1 (Berik U-12 Zero-`s` Leakage)

Formalizes the **Game 1 → Game 2** hop of the `M`-diversifier IND-CCA2 + U-12 reduction for
Xiphos (`docs/draft-str4d-xiphos.md` and `ref/xiphos-zcash-prototype/FINDINGS.md`, U-12).

* `simDecapU12`, `simDecapU12Oracle`: computable secret-free decryption simulator (zero access
  to `T.SecretVec`).
* `Game12Break`, `game12Reduction`, `game12CcaReduction`: non-fabricable break data and
  computable reductions extracting a break whenever real `O_Dec^{U12}` and `simDecapU12` disagree.
* `u12_sim_eq_real_of_no_break`, `u12_cca_sim_eq_real_of_no_break`: deterministic Berik U-12
  simulation equivalence conditioned on no `Game12Break`.
* `game12_ctCollision_prob_le`, `game12_pkCollision_prob_le`, `game12_dfr_prob_le`,
  `game12_hop_prob_le`, `u12_zero_s_leakage_prob_le`: ROM bounds for adaptive `CcaAdversary`
  executions with budget `(qRO, qD)`.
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
    let tail := (findCollisionWith? O i x rest).map fun ⟨z, hne, heq, hmem⟩ =>
      ⟨z, hne, heq, List.mem_cons_of_mem _ hmem⟩
    if hj : j = i then
      let y' : spec.domain i := hj ▸ y
      if hne : x ≠ y' then
        if heq : O i x = O i y' then some ⟨y', hne, heq, by subst hj; exact List.mem_cons_self⟩
        else tail
      else tail
    else tail

/-- Computably find a `Collision O i qs` inside a finite query list, if one exists. -/
def findCollision? {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι]
    [∀ i, DecidableEq (spec.domain i)] [∀ i, DecidableEq (spec.range i)]
    (O : spec.Tables) (i : ι) : (qs : List spec.Query) → Option (Collision O i qs)
  | [] => none
  | ⟨j, x⟩ :: rest =>
    let tail := (findCollision? O i rest).map fun c =>
      c.mono (List.subset_cons_of_subset _ (List.Subset.refl _))
    if hj : j = i then
      let x' : spec.domain i := hj ▸ x
      match findCollisionWith? O i x' rest with
      | some ⟨y, hne, heq, hmem⟩ =>
        some ⟨x', y, hne, heq, by subst hj; exact List.mem_cons_self, List.mem_cons_of_mem _ hmem⟩
      | none => tail
    else tail

/-! ## Secret-free decryption simulator (`simDecapU12`) -/

/-- Check whether a published key `pubKeys j` and message `m` (whose `H_FO` point is in `queries`)
satisfies both FO re-encryption to `q.ctX` and Stage-1 AEAD decryption recovering `(pubKeys j).1`. -/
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

private abbrev SimStage1Ok {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (q : DecapQuery T)
    (m : T.Msg) (pkh : T.PkHash) (j : Fin M) (pt : T.Plaintext) : Prop :=
  O .H_pk (pubKeys j).2 = pkh ∧
  alg.pkeEncrypt (O .H_FO (m, pkh)) (pubKeys j).2 m = q.ctX ∧
  alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt = some pt ∧
  alg.extractDiv pt = (pubKeys j).1

private theorem matchSimKey_cons {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {q : DecapQuery T}
    {m : T.Msg} {pkh : T.PkHash} (j₀ : Fin M) (rest : List (Fin M)) :
    (∃ pt, matchSimKey? alg pubKeys ivkC O q m pkh (j₀ :: rest) = some (j₀, pt) ∧
      SimStage1Ok alg pubKeys ivkC O q m pkh j₀ pt) ∨
    ((∀ pt, ¬ SimStage1Ok alg pubKeys ivkC O q m pkh j₀ pt) ∧
      matchSimKey? alg pubKeys ivkC O q m pkh (j₀ :: rest) =
        matchSimKey? alg pubKeys ivkC O q m pkh rest) := by
  simp only [matchSimKey?]
  by_cases h1 : O .H_pk (pubKeys j₀).2 = pkh
  · rw [ite_eq_left h1]
    by_cases h2 : alg.pkeEncrypt (O .H_FO (m, pkh)) (pubKeys j₀).2 m = q.ctX
    · rw [ite_eq_left h2]
      rcases Option.eq_none_or_eq_some (alg.aeadDecrypt
          (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (m, O .H_ct q.ctX))) q.aeadCt) with
          h3 | ⟨pt₀, h3⟩
      · rw [h3]; exact Or.inr ⟨fun _ ok => (by have := ok.2.2.1; rw [h3] at this; cases this), rfl⟩
      · rw [h3]; dsimp only
        by_cases h4 : alg.extractDiv pt₀ = (pubKeys j₀).1
        · rw [ite_eq_left h4]; exact Or.inl ⟨pt₀, rfl, h1, h2, h3, h4⟩
        · rw [ite_eq_right h4]; exact Or.inr ⟨fun _ ok => h4 (by
            have := Option.some.inj (h3.symm.trans ok.2.2.1); rw [this]; exact ok.2.2.2), rfl⟩
    · rw [ite_eq_right h2]; exact Or.inr ⟨fun _ ok => h2 ok.2.1, rfl⟩
  · rw [ite_eq_right h1]; exact Or.inr ⟨fun _ ok => h1 ok.1, rfl⟩

/-- Soundness of `matchSimKey?`: any returned `(j, pt)` satisfies all four Stage-1 equations. -/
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
    rcases matchSimKey_cons (alg := alg) (pubKeys := pubKeys) (ivkC := ivkC) (O := O)
        (q := q) (m := m) (pkh := pkh) j₀ rest with ⟨pt₀, hs, ok⟩ | ⟨-, heq⟩
    · rw [hs] at h; cases h; exact ⟨List.mem_cons_self, ok⟩
    · rw [heq] at h; exact let ⟨hm, ok⟩ := ih h; ⟨.tail _ hm, ok⟩

/-- Completeness of `matchSimKey?`: if `none`, no `j ∈ js` satisfies the Stage-1 equations. -/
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
    rcases matchSimKey_cons (alg := alg) (pubKeys := pubKeys) (ivkC := ivkC) (O := O)
        (q := q) (m := m) (pkh := pkh) j₀ rest with ⟨_, hs, -⟩ | ⟨hno, heq⟩
    · rw [hs] at h; cases h
    · rcases List.mem_cons.mp hj with rfl | hj'
      · exact hno pt ⟨hpkh, hct, haead, hdiv⟩
      · exact ih (heq.symm.trans h) j hj' pt hpkh hct haead hdiv

/-- Scan `queries` for an `H_FO` entry matching a published key `pubKeys j` on Stage 1. -/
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

/-- Soundness of `findSimCandidate?`: any returned `(j, m, pt)` comes from an `H_FO` query in
`queries` and satisfies all Stage-1 acceptance conditions. -/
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
    rcases entry with ⟨i, t⟩
    cases i with
    | H_FO =>
      obtain ⟨m₀, pkh₀⟩ := t
      simp only [findSimCandidate?] at h
      cases hm : matchSimKey? alg pubKeys ivkC O q m₀ pkh₀ (List.finRange M) with
      | some jp =>
        rw [hm] at h; cases h
        obtain ⟨-, hpkh, hct, haead, hdiv⟩ := matchSimKey_some hm
        exact ⟨by rw [hpkh]; exact List.mem_cons_self, by rwa [hpkh], haead, hdiv⟩
      | none => rw [hm] at h; exact let ⟨hm', r⟩ := ih h; ⟨.tail _ hm', r⟩
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      simp only [findSimCandidate?] at h; exact let ⟨hm', r⟩ := ih h; ⟨.tail _ hm', r⟩

/-- Completeness of `findSimCandidate?`: when `none`, no `H_FO` query in `queries` matches any
published key on Stage 1. -/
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
  | nil => intro _ _ _ hm; cases hm
  | cons entry rest ih =>
    intro j m pt hm hct haead hdiv
    rcases entry with ⟨i, t⟩
    cases i with
    | H_FO =>
      obtain ⟨m₀, pkh₀⟩ := t
      simp only [findSimCandidate?] at h
      cases hm₀ : matchSimKey? alg pubKeys ivkC O q m₀ pkh₀ (List.finRange M) with
      | some _ => simp [hm₀] at h
      | none =>
        rw [hm₀] at h
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq; exact matchSimKey_none hm₀ j (List.mem_finRange j) pt rfl hct haead hdiv
        · exact ih h j m pt hm' hct haead hdiv
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      simp only [findSimCandidate?] at h
      exact (List.mem_cons.mp hm).elim (fun e => by cases e) fun hm' => ih h j m pt hm' hct haead hdiv

/-- **Secret-free decryption simulator `simDecapU12` (Game 2).** Simulates all three U-12 outcomes
using only `pubKeys`, `ivk_c`, and oracle tables on `queries` — zero access to `s`. -/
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
secret-free simulator `simDecapU12`. -/
inductive Game12Break {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed) (pubKeys : Fin M → T.Div × T.Pk)
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables)
    (queries : List (xiphosOracleSpec T).Query) (q : DecapQuery T) where
  /-- Explicit collision of `H_ct` among `queries`. -/
  | ctCollision (c : Collision O .H_ct queries)
  /-- Explicit collision of `H_pk` among `queries`. -/
  | pkCollision (c : Collision O .H_pk queries)
  /-- Unpublished diversifier or unqueried `H_FO` hit passing Stage-1 AEAD and FO re-encryption. -/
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
  /-- Unqueried `H_KDF` or `H_ss` hit passing Stage-1 AEAD and FO re-encryption. -/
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
  /-- Honest Kopis PKE decryption failure witness on an `H_FO` query in `queries`. -/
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
    simp only [findPublishedDiv?] at h
    split at h
    · cases h
    · intro j hj; rcases List.mem_cons.mp hj with rfl | hj' <;> [assumption; exact ih h j hj']

/-- **Game 1 → Game 2 computable reduction.** Extracts a concrete `Game12Break` whenever real
`O_Dec^{U12}` disagrees with secret-free `simDecapU12` on `q`. -/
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
        let hinfo := findSimCandidate_some hcand
        .dfrWitness j mSim hinfo.1 hinfo.2.1 fun hrec => hne <| by
          have hm : alg.pkeDecrypt s q.ctX = mSim := by rw [← hinfo.2.1]; exact hrec
          have hpk : alg.derivePk s (rhoIndep (alg.extractDiv ptSim)) = (pubKeys j).2 := by
            rw [hinfo.2.2.2, ← hpub j]
          dsimp only [decapU12With, simDecapU12]
          rw [hcand, hm, hinfo.2.2.1]; dsimp only
          rw [hpk, hinfo.2.1, ite_eq_left rfl]; rfl
      | none =>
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
            exact hne (by simp [decapU12With, simDecapU12, hcand, mReal, cth, ssReal, ecdhSS,
              kReal, haead, dReal, pkReal, pkhReal, Ne.symm hctne])
          if hKdfMem : (⟨.H_KDF, (ecdhSS, q.epk, ssReal)⟩ : (xiphosOracleSpec T).Query) ∈ queries then
            if hSsMem : (⟨.H_ss, (mReal, cth)⟩ : (xiphosOracleSpec T).Query) ∈ queries then
              if hFoMem : (⟨.H_FO, (mReal, pkhReal)⟩ : (xiphosOracleSpec T).Query) ∈ queries then
                match hpubDiv : findPublishedDiv? pubKeys dReal (List.finRange M) with
                | some ⟨j, hj⟩ =>
                  False.elim <| by
                    have hpkj : (pubKeys j).2 = pkReal := by rw [hpub j, hj]
                    exact findSimCandidate_none hcand j mReal ptReal
                      (by rwa [hpkj]) (by rwa [hpkj]) haead hj.symm
                | none =>
                  .unpubBreak dReal mReal ptReal rfl haead rfl hreenc
                    (Or.inl fun j => findPublishedDiv_none hpubDiv j (List.mem_finRange j))
              else .unpubBreak dReal mReal ptReal rfl haead rfl hreenc (Or.inr hFoMem)
            else .forgeBreak dReal mReal ptReal rfl haead rfl hreenc (Or.inr hSsMem)
          else .forgeBreak dReal mReal ptReal rfl haead rfl hreenc (Or.inl hKdfMem)

/-- **Deterministic Berik U-12 simulation equivalence.** Conditioned on no `Game12Break`, real
`O_Dec^{U12}` and secret-free `simDecapU12` agree identically on all three U-12 outcomes. -/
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

/-- Run an adaptive `CcaAdversary` against fixed oracle tables `O` and real `O_Dec^{U12}`. -/
def runCcaRealTables {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoIndep : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T) (O : (xiphosOracleSpec T).Tables) : CcaAdversary T α → α
  | .pure a => a
  | .roQuery i t k => runCcaRealTables alg s rhoIndep ivkC challenge O (k (O i t))
  | .decQuery dq k =>
    runCcaRealTables alg s rhoIndep ivkC challenge O
      (k (decapU12Oracle alg s rhoIndep ivkC challenge O dq))

/-- Run an adaptive `CcaAdversary` against fixed oracle tables `O` and secret-free
`simDecapU12Oracle`, tracking the adversary's direct RO query list `advQueries`. -/
def runCcaSimTables {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T) (O : (xiphosOracleSpec T).Tables) :
    CcaAdversary T α → List (xiphosOracleSpec T).Query → α
  | .pure a, _ => a
  | .roQuery i t k, advQueries =>
    runCcaSimTables alg pubKeys ivkC challenge O (k (O i t)) (⟨i, t⟩ :: advQueries)
  | .decQuery dq k, advQueries =>
    runCcaSimTables alg pubKeys ivkC challenge O
      (k (simDecapU12Oracle alg pubKeys ivkC challenge O advQueries dq)) advQueries

/-- **Adaptive Game 1 → Game 2 computable reduction.** Extracts the first decryption query `q`,
query prefix `qs`, and `Game12Break` witnessing any real-vs-simulator discrepancy. -/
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
      game12CcaReduction alg s rhoIndep pubKeys hpub ivkC challenge O (k .botStage1) advQueries
        (by simpa [runCcaRealTables, runCcaSimTables, decapU12Oracle, simDecapU12Oracle, hch] using hne)
    else
      let outReal := decapU12With alg s rhoIndep ivkC O dq
      if hout : outReal = simDecapU12 alg pubKeys ivkC O advQueries dq then
        game12CcaReduction alg s rhoIndep pubKeys hpub ivkC challenge O (k outReal) advQueries
          (by simpa [runCcaRealTables, runCcaSimTables, decapU12Oracle, simDecapU12Oracle, hch,
                outReal, hout] using hne)
      else
        ⟨dq, advQueries, game12Reduction alg s rhoIndep pubKeys hpub ivkC O advQueries dq hout⟩

/-- Contrapositive of `game12CcaReduction`: absent any `Game12Break`, an adaptive `CcaAdversary`
gets identical outputs from real `O_Dec^{U12}` and secret-free `simDecapU12Oracle`. -/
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

/-- Predicate asserting that `log` contains an `H_div` query carrying `unpubSeed`. -/
def HasDivHit {T : XiphosTypes} (unpubSeed : T.Seed) (log : (xiphosOracleSpec T).Log) : Prop :=
  ∃ d : T.Div, ⟨.H_div, (unpubSeed, d)⟩ ∈ log.keys

/-- Per-key PKE decryption failure rate (HHK17 δ-correctness): worst-case over messages `m` of the
decryption failure probability over `r ← uniform T.FoRand` for a fixed `(s, pk)`. -/
noncomputable def pkeKeyDfr {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec) (pk : T.Pk) :
    ℝ≥0∞ :=
  ⨆ m : T.Msg, (uniform T.FoRand).toOuterMeasure
    {r | alg.pkeDecrypt s (alg.pkeEncrypt r pk m) ≠ m}

/-- Worst-key decryption failure rate across a family of `M` diversified public keys sharing `s`:
`max_{j : Fin M} pkeKeyDfr alg s (pubKeys j).2`. -/
noncomputable def pkeMaxKeyDfr {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) : ℝ≥0∞ :=
  ⨆ j : Fin M, pkeKeyDfr alg s (pubKeys j).2

/-- Every `(j, m)` decryption failure probability is bounded by `pkeMaxKeyDfr alg s pubKeys`. -/
theorem pke_fail_prob_le_maxKeyDfr {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (j : Fin M) (m : T.Msg) :
    (uniform T.FoRand).toOuterMeasure
      {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤
      pkeMaxKeyDfr alg s pubKeys :=
  le_iSup_of_le j (le_iSup_of_le m le_rfl)

private theorem dfr_bad_prob_le {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinj : Function.Injective pubPkh) {δ_DFR : ℝ≥0∞}
    (hDFR : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
    (m : T.Msg) (pkh : T.PkHash) :
    (uniform T.FoRand).toOuterMeasure
      {r | ∃ j : Fin M, pubPkh j = pkh ∧
        alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR := by
  by_cases hex : ∃ j : Fin M, pubPkh j = pkh
  · obtain ⟨j₀, hj₀⟩ := hex
    refine ((uniform T.FoRand).toOuterMeasure.mono ?_).trans (hDFR j₀ m)
    rintro r ⟨j, hj, hfail⟩
    rwa [← hinj (hj.trans hj₀.symm)]
  · have hemp : {r : T.FoRand | ∃ j : Fin M, pubPkh j = pkh ∧
        alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, -⟩; exact hex ⟨j, hj⟩
    rw [hemp]; simp

/-- **Honest Kopis PKE DFR bound in the ROM.** With distinct published key hashes `pubPkh` and
per-key DFR at most `δ_DFR`, a run with budget `q` hits a DFR witness with probability at most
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
    | _ => ∅
  let ε : XiphosOracleId → ℕ → ℝ≥0∞ := fun i _ => if i = .H_FO then δ_DFR else 0
  have hbad (log : (xiphosOracleSpec T).Log) (x : (xiphosOracleSpec T).Query) :
      (uniform ((xiphosOracleSpec T).range x.1)).toOuterMeasure (bad log x) ≤ ε x.1 (log.count x.1) := by
    rcases x with ⟨i, t⟩
    cases i with
    | H_FO => exact dfr_bad_prob_le alg s pubKeys pubPkh hinj hDFR t.1 t.2
    | H_div | H_ct | H_ss | H_fb | H_pk | H_KDF => simp [bad, ε]
  have hhits (log : (xiphosOracleSpec T).Log) (h : HasDfrHit alg s pubKeys pubPkh log) : log.Hits bad := by
    induction log with
    | nil => obtain ⟨_, _, _, hm, _⟩ := h; cases hm
    | cons e log ih =>
      obtain ⟨j, m, r, hm, hf⟩ := h
      exact (List.mem_cons.mp hm).elim (fun e' => by subst e'; exact Or.inl ⟨j, rfl, hf⟩)
        fun hm' => Or.inr (ih ⟨j, m, r, hm', hf⟩)
  calc (A.runRandom []).toOuterMeasure {y | HasDfrHit alg s pubKeys pubPkh y.2}
      ≤ (A.runRandom []).toOuterMeasure {y | y.2.Hits bad} :=
        (A.runRandom []).toOuterMeasure.mono fun y hy => hhits y.2 hy
    _ ≤ ∑ i, ∑ n ∈ range (q i), ε i (OracleSpec.Log.count ([] : (xiphosOracleSpec T).Log) i + n) :=
        MultiOracleComp.hits_prob_le hbad hq (log := []) id
    _ = q .H_FO * δ_DFR := by simp [ε, sum_ite_irrel]

/-- Cardinality of `Seed` values with `alg.derivePk s rho` in `H_pk` queries of `log`. -/
theorem ncard_pkSeeds_le {T : XiphosTypes} (alg : XiphosAlg T) (s : T.SecretVec)
    (log : (xiphosOracleSpec T).Log) :
    ({rho : T.Seed | ⟨.H_pk, alg.derivePk s rho⟩ ∈ log.keys}).ncard ≤ log.count .H_pk := by
  refine (Set.ncard_le_ncard ?_).trans (ncard_log_proj_le log .H_pk alg.pkSeed)
  intro rho hm; exact ⟨alg.derivePk s rho, hm, alg.pkSeed_derivePk s rho⟩

/-- Cardinality of `PkHash` values appearing in `H_FO` queries of `log`. -/
theorem ncard_foPkhs_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({pkh : T.PkHash | ∃ m, ⟨.H_FO, (m, pkh)⟩ ∈ log.keys}).ncard ≤ log.count .H_FO := by
  refine (Set.ncard_le_ncard ?_).trans (ncard_log_proj_le log .H_FO Prod.snd)
  rintro pkh ⟨m, hm⟩; exact ⟨(m, pkh), hm, rfl⟩

/-- Cardinality of `SharedSecret` values appearing in `H_KDF` queries of `log`. -/
theorem ncard_kdfSecrets_le {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ({ss : T.SharedSecret | ∃ ecdh epk, ⟨.H_KDF, (ecdh, epk, ss)⟩ ∈ log.keys}).ncard ≤
      log.count .H_KDF := by
  refine (Set.ncard_le_ncard ?_).trans (ncard_log_proj_le log .H_KDF fun x => x.2.2)
  rintro ss ⟨e, p, hm⟩; exact ⟨(e, p, ss), hm, rfl⟩

/-! ## Game 1 vs Game 2 adaptive `MultiOracleComp` compilers -/

/-- Stage-1 FO re-encryption suffix of Game 1 `O_Dec^{U12}` after AEAD recovers plaintext `pt`. -/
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
    else .pure .botStage1
  | none =>
    .query .H_div (unpubSeed, d) fun rhoD =>
    let pkD := alg.derivePk s rhoD
    .query .H_pk pkD fun pkhD =>
    .query .H_FO (m, pkhD) fun rPrime =>
    if q.ctX = alg.pkeEncrypt rPrime pkD m then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure .botStage2
      | some n => .pure (.note n)
    else .pure .botStage1

/-- Game 1 `O_Dec^{U12}` decryption computation as a `MultiOracleComp`. -/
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

/-- Find an `H_FO` entry `(m, pubPkh j, r)` in `advFoLog` encrypting to `ctX` under `pubKeys j`. -/
def findRecordedFo? {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ctX : T.Ct) :
    List (T.Msg × T.PkHash × T.FoRand) → Option (Fin M × T.Msg)
  | [] => none
  | (m, pkh, r) :: rest =>
    match (List.finRange M).find? (fun j => decide (pubPkh j = pkh ∧
        alg.pkeEncrypt r (pubKeys j).2 m = ctX)) with
    | some j => some (j, m)
    | none => findRecordedFo? alg pubKeys pubPkh ctX rest

/-- Check whether `advFoLog` contains `(m, pubPkh j, r)` matching `d = (pubKeys j).1` and `ctX`. -/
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

/-- Secret-free Game 2 `O_Dec^{U12}` computation (zero access to `s` or `unpubSeed`). -/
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
      else .pure .botStage1

/-- Compile an adaptive `CcaAdversary` against secret-free `simDecapU12Comp`. -/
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

/-- Consistency invariant between `advFoLog` and the `H_FO` entries of `log`. -/
def FoLogSynced {T : XiphosTypes} (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (log : (xiphosOracleSpec T).Log) : Prop :=
  (∀ m pkh r, (m, pkh, r) ∈ advFoLog → ⟨⟨.H_FO, (m, pkh)⟩, r⟩ ∈ log) ∧
  (∀ m pkh r, log.dlookup ⟨.H_FO, (m, pkh)⟩ = some r → (m, pkh, r) ∈ advFoLog)

/-- Invariant asserting that `log` has all `M` published key hashes pre-populated as `pubPkh`. -/
def PubPkhSynced {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (log : (xiphosOracleSpec T).Log) : Prop :=
  ∀ j : Fin M, log.dlookup ⟨.H_pk, (pubKeys j).2⟩ = some (pubPkh j)

/-- Soundness of `findRecordedFo?`: any returned `(j, m)` witnesses an entry in `advFoLog`. -/
theorem findRecordedFo_some {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash} {ctX : T.Ct}
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {j : Fin M} {m : T.Msg}
    (h : findRecordedFo? alg pubKeys pubPkh ctX advFoLog = some (j, m)) :
    ∃ r : T.FoRand, (m, pubPkh j, r) ∈ advFoLog ∧ alg.pkeEncrypt r (pubKeys j).2 m = ctX := by
  induction advFoLog with
  | nil => simp [findRecordedFo?] at h
  | cons e rest ih =>
    obtain ⟨m₀, pkh₀, r₀⟩ := e
    simp only [findRecordedFo?] at h
    cases hf : (List.finRange M).find?
        (fun j => decide (pubPkh j = pkh₀ ∧ alg.pkeEncrypt r₀ (pubKeys j).2 m₀ = ctX)) with
    | some j₀ =>
      rw [hf] at h; cases h
      have hp := by simpa [decide_eq_true_eq] using List.find?_some hf
      exact ⟨r₀, by rw [hp.1]; exact List.mem_cons_self, hp.2⟩
    | none =>
      rw [hf] at h
      obtain ⟨r, hm, hct⟩ := ih h; exact ⟨r, .tail _ hm, hct⟩

/-- Completeness of `findRecordedFo?`: when `none`, no entry in `advFoLog` encrypts to `ctX`. -/
theorem findRecordedFo_none {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash} {ctX : T.Ct}
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    (h : findRecordedFo? alg pubKeys pubPkh ctX advFoLog = none) :
    ∀ (j : Fin M) (m : T.Msg) (r : T.FoRand),
      (m, pubPkh j, r) ∈ advFoLog → alg.pkeEncrypt r (pubKeys j).2 m ≠ ctX := by
  induction advFoLog with
  | nil => intro _ _ _ hm; cases hm
  | cons e rest ih =>
    intro j m r hm hct
    obtain ⟨m₀, pkh₀, r₀⟩ := e
    dsimp only [findRecordedFo?] at h
    cases hf : (List.finRange M).find?
        (fun j => decide (pubPkh j = pkh₀ ∧ alg.pkeEncrypt r₀ (pubKeys j).2 m₀ = ctX)) with
    | some _ => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq
        have hn := List.find?_eq_none.mp hf j (List.mem_finRange j)
        simp [hct] at hn
      · exact ih h j m r hm' hct

/-- Soundness of `hasRecordedMatch`: when `true`, `findPublishedDiv?` and `advFoLog` agree. -/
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
  | cons e rest ih =>
    obtain ⟨m', pkh', r'⟩ := e
    simp only [hasRecordedMatch] at h
    rcases Option.eq_none_or_eq_some (findPublishedDiv? pubKeys d (List.finRange M)) with
      hf | ⟨⟨j, hj⟩, hf⟩
    · rw [hf] at h; simp at h
    · rw [hf] at h; dsimp only at h
      by_cases hc : m' = m ∧ pkh' = pubPkh j ∧ alg.pkeEncrypt r' (pubKeys j).2 m = ctX
      · obtain ⟨rfl, rfl, hct⟩ := hc
        exact ⟨j, hj, r', hf, List.mem_cons_self, hct⟩
      · rw [ite_eq_right hc] at h
        obtain ⟨j₁, hj₁, r₁, hf₁, hm, hct⟩ := ih h
        exact ⟨j₁, hj₁, r₁, hf₁, .tail _ hm, hct⟩

/-- Completeness of `hasRecordedMatch`: when `false`, no matching entry lies in `advFoLog`. -/
theorem hasRecordedMatch_false {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {ctX : T.Ct} {m : T.Msg} {d : T.Div} {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    (h : hasRecordedMatch alg pubKeys pubPkh ctX m d advFoLog = false)
    {j : Fin M} {hj : (pubKeys j).1 = d}
    (hf : findPublishedDiv? pubKeys d (List.finRange M) = some ⟨j, hj⟩) :
    ∀ r : T.FoRand, (m, pubPkh j, r) ∈ advFoLog → alg.pkeEncrypt r (pubKeys j).2 m ≠ ctX := by
  induction advFoLog with
  | nil => intro _ hm; cases hm
  | cons e rest ih =>
    intro r hm hct
    obtain ⟨m', pkh', r'⟩ := e
    simp only [hasRecordedMatch, hf] at h
    by_cases hc : m' = m ∧ pkh' = pubPkh j ∧ alg.pkeEncrypt r' (pubKeys j).2 m = ctX
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hc ⟨rfl, rfl, hct⟩
      · exact ih h r hm' hct

private abbrev NotBot {T : XiphosTypes} : Set (U12Outcome T.Note × (xiphosOracleSpec T).Log) :=
  {y | y.1 ≠ .botStage1}

private theorem pmf_pure_not_bot_zero {T : XiphosTypes} (log : (xiphosOracleSpec T).Log) :
    ((MultiOracleComp.pure (U12Outcome.botStage1 : U12Outcome T.Note)).runRandom log).toOuterMeasure
      NotBot = 0 := by
  simp [MultiOracleComp.runRandom, PMF.toOuterMeasure_pure_apply, NotBot]

private abbrev rq_some {T : XiphosTypes} {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {log : (xiphosOracleSpec T).Log} {r : (xiphosOracleSpec T).range i}
    (h : log.dlookup ⟨i, t⟩ = some r) :=
  Xiphos.Security.runRandom_query_some (spec := xiphosOracleSpec T) (k := k) h

private abbrev rq_none {T : XiphosTypes} {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {log : (xiphosOracleSpec T).Log} (h : log.dlookup ⟨i, t⟩ = none) :=
  Xiphos.Security.runRandom_query_none (spec := xiphosOracleSpec T) (k := k) h

private structure Game12Inv {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (unpubSeed : T.Seed) (advFoLog : List (T.Msg × T.PkHash × T.FoRand))
    (log : (xiphosOracleSpec T).Log) : Prop where
  nodup : log.NodupKeys
  syncFo : FoLogSynced advFoLog log
  syncPk : PubPkhSynced pubKeys pubPkh log
  noDfr : ¬ HasDfrHit alg s pubKeys pubPkh log
  noDiv : ¬ HasDivHit unpubSeed log

/-- If `log` has `dlookup ⟨i, t⟩ = none`, any `Game12Inv` extends across a non-`H_FO`, non-`H_div(unpubSeed, _)` entry. -/
private theorem Game12Inv.cons_other {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {unpubSeed : T.Seed} {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    {log : (xiphosOracleSpec T).Log}
    (h : Game12Inv alg s pubKeys pubPkh unpubSeed advFoLog log)
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i} {r : (xiphosOracleSpec T).range i}
    (hlook : log.dlookup ⟨i, t⟩ = none) (hfo : i ≠ .H_FO)
    (hdiv : ∀ d, (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (unpubSeed, d)⟩) :
    Game12Inv alg s pubKeys pubPkh unpubSeed advFoLog (⟨⟨i, t⟩, r⟩ :: log) where
  nodup := List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hlook, h.nodup⟩
  syncFo :=
    ⟨fun m' pkh' r' hm => .tail _ (h.syncFo.1 m' pkh' r' hm),
     fun m' pkh' r' hl => h.syncFo.2 m' pkh' r' <| by
       have hne : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) ≠ ⟨i, t⟩ :=
         fun e => by cases e; exact hfo rfl
       rwa [dlookup_cons_ne' hne] at hl⟩
  syncPk := fun j => by
    by_cases hpk : (⟨.H_pk, (pubKeys j).2⟩ : (xiphosOracleSpec T).Query) = ⟨i, t⟩
    · have h1 := h.syncPk j; cases hpk; rw [hlook] at h1; cases h1
    · rw [dlookup_cons_ne' hpk]; exact h.syncPk j
  noDfr := fun ⟨j, m', r', hm, hf⟩ => (List.mem_cons.mp hm).elim (fun e => by cases e; exact hfo rfl)
    (fun hm' => h.noDfr ⟨j, m', r', hm', hf⟩)
  noDiv := fun ⟨d, hd⟩ => (List.mem_cons.mp hd).elim (fun e => by cases e; exact hdiv d rfl)
    (fun hd' => h.noDiv ⟨d, hd'⟩)

private theorem Game12Inv.cons_fo_none {T : XiphosTypes} {M : ℕ} {alg : XiphosAlg T}
    {s : T.SecretVec} {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {unpubSeed : T.Seed} {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    {log : (xiphosOracleSpec T).Log}
    (h : Game12Inv alg s pubKeys pubPkh unpubSeed advFoLog log)
    {m : T.Msg} {pkh : T.PkHash} {r : T.FoRand}
    (hlook : log.dlookup ⟨.H_FO, (m, pkh)⟩ = none)
    (hr : r ∉ {r | ∃ j : Fin M, pubPkh j = pkh ∧
      alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m}) :
    Game12Inv alg s pubKeys pubPkh unpubSeed ((m, pkh, r) :: advFoLog)
      (⟨⟨.H_FO, (m, pkh)⟩, r⟩ :: log) where
  nodup := List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hlook, h.nodup⟩
  syncFo :=
    ⟨fun m' pkh' r' hm => (List.mem_cons.mp hm).elim (fun e => by cases e; exact List.mem_cons_self)
      (fun hm' => .tail _ (h.syncFo.1 m' pkh' r' hm')),
     fun m' pkh' r' hl => by
      by_cases e : (⟨.H_FO, (m', pkh')⟩ : (xiphosOracleSpec T).Query) = ⟨.H_FO, (m, pkh)⟩
      · cases e; rw [List.dlookup_cons_eq] at hl; cases hl; exact List.mem_cons_self
      · rw [dlookup_cons_ne' e] at hl; exact .tail _ (h.syncFo.2 m' pkh' r' hl)⟩
  syncPk := fun j => by simpa [List.dlookup] using h.syncPk j
  noDfr := fun ⟨j, m', r', hm, hf⟩ => (List.mem_cons.mp hm).elim
    (fun e => by cases e; exact hr ⟨j, rfl, hf⟩) (fun hm' => h.noDfr ⟨j, m', r', hm', hf⟩)
  noDiv := fun ⟨d, hd⟩ => (List.mem_cons.mp hd).elim (fun e => by cases e) (fun hd' => h.noDiv ⟨d, hd'⟩)

private theorem query_support_step {T : XiphosTypes} {α : Type}
    {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {l l' : (xiphosOracleSpec T).Log} {out : α}
    (h : (out, l') ∈ ((MultiOracleComp.query i t k).runRandom l).support) :
    (∃ r, l.dlookup ⟨i, t⟩ = some r ∧ (out, l') ∈ ((k r).runRandom l).support) ∨
    (∃ r, l.dlookup ⟨i, t⟩ = none ∧
      (out, l') ∈ ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: l)).support) := by
  simp only [MultiOracleComp.runRandom] at h
  cases hlook : l.dlookup ⟨i, t⟩ with
  | some r => rw [hlook] at h; exact Or.inl ⟨r, rfl, h⟩
  | none =>
    rw [hlook] at h
    obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact Or.inr ⟨r, rfl, hr⟩

private theorem spread_step_le {T : XiphosTypes} (alg : XiphosAlg T)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) (pk : T.Pk) (pkh : T.PkHash)
    (m : T.Msg) (pt : T.Plaintext) (log : (xiphosOracleSpec T).Log) {γ : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ) :
    ((uniform T.FoRand).bind fun rPrime =>
      (if q.ctX = alg.pkeEncrypt rPrime pk m then
        match alg.checkNote ivkC q.epk pt with
        | none => MultiOracleComp.pure U12Outcome.botStage2
        | some n => MultiOracleComp.pure (U12Outcome.note n)
      else MultiOracleComp.pure U12Outcome.botStage1).runRandom
        (⟨⟨.H_FO, (m, pkh)⟩, rPrime⟩ :: log)).toOuterMeasure {y | y.1 ≠ .botStage1} ≤ γ := by
  simpa only [add_zero] using uniform_bind_split_le (α := T.FoRand) (ε_good := 0)
    (f := fun rPrime =>
      (if q.ctX = alg.pkeEncrypt rPrime pk m then
        match alg.checkNote ivkC q.epk pt with
        | none => MultiOracleComp.pure U12Outcome.botStage2
        | some n => MultiOracleComp.pure (U12Outcome.note n)
      else MultiOracleComp.pure U12Outcome.botStage1).runRandom
        (⟨⟨.H_FO, (m, pkh)⟩, rPrime⟩ :: log))
    {y | y.1 ≠ .botStage1} {rPrime | alg.pkeEncrypt rPrime pk m = q.ctX}
    (hSpread pk m q.ctX) fun rPrime hne => by
      rw [ite_eq_right (Ne.symm hne), pmf_pure_not_bot_zero]

/-- **Single-query suffix bound.** Assuming `hasRecordedMatch = false`, `¬ HasDivHit`, and synced
`log`, the Game 1 FO re-encryption suffix accepts with probability at most
`log.count .H_pk / |Seed| + log.count .H_FO / |PkHash| + γ`. -/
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
      rw [ite_eq_right (Ne.symm (hasRecordedMatch_false hnoMatch hf rPrime
        (hsyncFo.2 m (pubPkh j) rPrime hfo))), pmf_pure_not_bot_zero]
      exact zero_le
    | none =>
      exact (spread_step_le alg ivkC q (pubKeys j).2 (pubPkh j) m pt log hSpread).trans le_add_self
  | none =>
    rw [rq_none (List.dlookup_eq_none.mpr fun hm => hnoDiv ⟨alg.extractDiv pt, hm⟩), add_assoc]
    dsimp only [xiphosOracleSpec]
    have hbadSeed : (uniform T.Seed).toOuterMeasure
        {rhoD : T.Seed | ⟨.H_pk, alg.derivePk s rhoD⟩ ∈ log.keys} ≤
        (log.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed := by
      rw [uniform_apply_set]; gcongr; exact_mod_cast ncard_pkSeeds_le alg s log
    refine uniform_bind_split_le _ NotBot _ hbadSeed fun rhoD hrho => ?_
    set log1 := (⟨⟨.H_div, (unpubSeed, alg.extractDiv pt)⟩, rhoD⟩ :: log)
    rw [rq_none (List.dlookup_eq_none.mpr fun hm => by
      rcases List.mem_cons.mp hm with h | h <;> [cases h; exact hrho h])]
    dsimp only [xiphosOracleSpec]
    have hbadPkh : (uniform T.PkHash).toOuterMeasure
        {pkhD : T.PkHash | ∃ m', ⟨.H_FO, (m', pkhD)⟩ ∈ log.keys} ≤
        (log.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash := by
      rw [uniform_apply_set]; gcongr; exact_mod_cast ncard_foPkhs_le log
    refine uniform_bind_split_le _ NotBot _ hbadPkh fun pkhD hpkh => ?_
    set log2 := (⟨⟨.H_pk, alg.derivePk s rhoD⟩, pkhD⟩ :: log1)
    rw [rq_none (List.dlookup_eq_none.mpr fun hm => by
      rcases List.mem_cons.mp hm with h | h1
      · cases h
      · rcases List.mem_cons.mp h1 with h | h2 <;> [cases h; exact hpkh ⟨m, h2⟩])]
    exact spread_step_le alg ivkC q (alg.derivePk s rhoD) pkhD m pt log2 hSpread

/-- **Single-query unmatched decryption bound.** When `findRecordedFo?` returns `none`, Game 1's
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
  let m := alg.pkeDecrypt s q.ctX; let ecdhSS := alg.kaAgree ivkC q.epk
  let B : ℝ≥0∞ := ε_aead + (log.count .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
    (log.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed + (log.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ
  have hfreshKdf (ssX : T.SharedSecret) (l2 : (xiphosOracleSpec T).Log)
      (hk : l2.dlookup ⟨.H_KDF, (ecdhSS, q.epk, ssX)⟩ = none) :
      ((MultiOracleComp.query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
        match alg.aeadDecrypt kEnc q.aeadCt with
        | none => .pure .botStage1
        | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom l2).toOuterMeasure
          NotBot ≤ ε_aead := by
    rw [rq_none hk]
    simpa only [add_zero] using uniform_bind_split_le (α := T.AeadKey) (ε_good := 0) _
      NotBot {kEnc | (alg.aeadDecrypt kEnc q.aeadCt).isSome} (hAead q.aeadCt) fun kEnc hn => by
        rw [show alg.aeadDecrypt kEnc q.aeadCt = none by cases hd : alg.aeadDecrypt kEnc q.aeadCt <;> simp_all]
        exact (pmf_pure_not_bot_zero _).le
  have hafterCt (cth : T.CtHash) (l1 : (xiphosOracleSpec T).Log)
      (hfo1 : FoLogSynced advFoLog l1) (hpk1 : PubPkhSynced pubKeys pubPkh l1)
      (hdiv1 : ¬ HasDivHit unpubSeed l1) (hcKdf : l1.count .H_KDF = log.count .H_KDF)
      (hcPk : l1.count .H_pk = log.count .H_pk) (hcFo : l1.count .H_FO = log.count .H_FO) :
      ((MultiOracleComp.query .H_ss (m, cth) fun ssX =>
        MultiOracleComp.query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
        match alg.aeadDecrypt kEnc q.aeadCt with
        | none => .pure .botStage1
        | some pt => decapU12Game1Suffix alg s pubKeys unpubSeed ivkC q m pt).runRandom l1).toOuterMeasure
          NotBot ≤ B := by
    cases hss : l1.dlookup ⟨.H_ss, (m, cth)⟩ with
    | none =>
      rw [rq_none hss]
      have hbadSs : (uniform T.SharedSecret).toOuterMeasure
          {ssX : T.SharedSecret | ∃ e p, ⟨.H_KDF, (e, p, ssX)⟩ ∈ l1.keys} ≤
          (log.count .H_KDF : ℝ≥0∞) / Fintype.card T.SharedSecret := by
        rw [uniform_apply_set, ← hcKdf]; gcongr; exact_mod_cast ncard_kdfSecrets_le l1
      refine (uniform_bind_split_le _ NotBot _ hbadSs fun ssX hgood =>
        hfreshKdf ssX _ (List.dlookup_eq_none.mpr fun hm => by
          rcases List.mem_cons.mp hm with e | hm' <;> [cases e; exact hgood ⟨ecdhSS, q.epk, hm'⟩])).trans ?_
      dsimp only [B]; rw [add_comm ((log.count .H_KDF : ℝ≥0∞) / _) ε_aead]
      exact le_add_right (le_add_right (le_add_right le_rfl))
    | some ssX =>
      rw [rq_some hss]
      cases hk : l1.dlookup ⟨.H_KDF, (ecdhSS, q.epk, ssX)⟩ with
      | none =>
        refine (hfreshKdf ssX l1 hk).trans ?_
        dsimp only [B]; exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
      | some kEnc =>
        rw [rq_some hk]
        cases hdec : alg.aeadDecrypt kEnc q.aeadCt with
        | none => rw [pmf_pure_not_bot_zero]; exact zero_le
        | some pt =>
          have hnoMatch : hasRecordedMatch alg pubKeys pubPkh q.ctX m (alg.extractDiv pt) advFoLog = false := by
            cases hb : hasRecordedMatch alg pubKeys pubPkh q.ctX m (alg.extractDiv pt) advFoLog
            · rfl
            · obtain ⟨j, _, r, _, hm, hct⟩ := hasRecordedMatch_true hb
              exact absurd hct (findRecordedFo_none hnoFo j m r hm)
          have hsuf := decapU12Game1Suffix_prob_le alg s pubKeys pubPkh unpubSeed ivkC q m pt
            hSpread hfo1 hpk1 hdiv1 hnoMatch
          rw [hcPk, hcFo] at hsuf
          exact hsuf.trans (by dsimp only [B]; rw [add_assoc (ε_aead + _), add_assoc (ε_aead + _)]; exact le_add_self)
  dsimp only [decapU12Game1Comp]
  cases hct : log.dlookup ⟨.H_ct, q.ctX⟩ with
  | some cth => rw [rq_some hct]; exact hafterCt cth log hsyncFo hsyncPk hnoDiv rfl rfl rfl
  | none =>
    rw [rq_none hct, PMF.toOuterMeasure_bind_apply]
    calc ∑' cth, (uniform T.CtHash) cth * _
        ≤ ∑' cth, (uniform T.CtHash) cth * B := ENNReal.tsum_le_tsum fun cth =>
          mul_le_mul_right (hafterCt cth (⟨⟨.H_ct, q.ctX⟩, cth⟩ :: log)
            ⟨fun m' pkh' r' hm => .tail _ (hsyncFo.1 m' pkh' r' hm),
             fun m' pkh' r' hl => hsyncFo.2 m' pkh' r' (by simpa [List.dlookup] using hl)⟩
            (fun j => by simpa [List.dlookup] using hsyncPk j)
            (fun ⟨d, hd⟩ => by rcases List.mem_cons.mp hd with e | hd' <;> [cases e; exact hnoDiv ⟨d, hd'⟩])
            (by simp [OracleSpec.Log.count]) (by simp [OracleSpec.Log.count])
            (by simp [OracleSpec.Log.count])) _
      _ = B := pmf_tsum_mul_const _ _

/-! ## Inductive Game 1 → Game 2 coupling over adaptive `CcaAdversary` -/

private theorem count_cons_eq {T : XiphosTypes} (i j : XiphosOracleId)
    (t : (xiphosOracleSpec T).domain i) (r : (xiphosOracleSpec T).range i)
    (log : (xiphosOracleSpec T).Log) :
    OracleSpec.Log.count (⟨⟨i, t⟩, r⟩ :: log) j = log.count j + if i = j then 1 else 0 := by
  simp [OracleSpec.Log.count, List.countP_cons]

/-- `compileCcaGame2` never queries `H_div` inside `simDecapU12Comp`, so every outcome increases
`log.count .H_div` by at most `qRO .H_div`. -/
theorem compileCcaGame2_div_count_le {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD)
    {advFoLog : List (T.Msg × T.PkHash × T.FoRand)} {log log' : (xiphosOracleSpec T).Log} {a : α}
    (h : (a, log') ∈ ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log).support) :
    log'.count .H_div ≤ log.count .H_div + qRO .H_div := by
  have hstepDiv {β : Type} (i : XiphosOracleId) (hi : i ≠ .H_div)
      (t : (xiphosOracleSpec T).domain i)
      (k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) β)
      (l0 l1 : (xiphosOracleSpec T).Log) (b : β)
      (h0 : (b, l1) ∈ ((MultiOracleComp.query i t k).runRandom l0).support) :
      ∃ r lMid, (b, l1) ∈ ((k r).runRandom lMid).support ∧ lMid.count .H_div = l0.count .H_div := by
    rcases query_support_step h0 with ⟨r, -, hr⟩ | ⟨r, -, hr⟩ <;>
      exact ⟨r, _, hr, by simp [OracleSpec.Log.count, hi]⟩
  have hsimDiv (dq : DecapQuery T) (fl : List (T.Msg × T.PkHash × T.FoRand))
      (l l' : (xiphosOracleSpec T).Log) (out : U12Outcome T.Note)
      (hs : (out, l') ∈ ((simDecapU12Comp alg pubKeys pubPkh ivkC fl dq).runRandom l).support) :
      l'.count .H_div = l.count .H_div := by
    simp only [simDecapU12Comp] at hs
    cases hf : findRecordedFo? alg pubKeys pubPkh dq.ctX fl with
    | none =>
      rw [hf] at hs; simp only [MultiOracleComp.runRandom] at hs
      exact congrArg (OracleSpec.Log.count · .H_div) (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hs)).2
    | some p =>
      rw [hf] at hs; dsimp only at hs
      obtain ⟨_, l1, h1, hc1⟩ := hstepDiv .H_ct (by decide) _ _ l l' out hs
      obtain ⟨_, l2, h2, hc2⟩ := hstepDiv .H_ss (by decide) _ _ l1 l' out h1
      obtain ⟨kEnc, l3, h3, hc3⟩ := hstepDiv .H_KDF (by decide) _ _ l2 l' out h2
      have hp : l' = l3 := by
        cases hdec : alg.aeadDecrypt kEnc dq.aeadCt <;>
          simp only [hdec, MultiOracleComp.runRandom, PMF.mem_support_pure_iff] at h3
        · exact (Prod.mk.inj h3).2
        · split at h3
          · cases hn : alg.checkNote ivkC dq.epk _ <;>
              (rw [hn] at h3; exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2)
          · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)).2
      rw [hp, hc3, hc2, hc1]
  induction hq generalizing advFoLog log with
  | pure b _ _ =>
    rw [(Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2]; exact Nat.le_add_right _ _
  | @roQuery i t k qRO qD _ ih =>
    by_cases hi : i = .H_div
    · subst hi
      rcases query_support_step (i := .H_div) (t := t) h with ⟨r, -, hr⟩ | ⟨r, -, hr⟩
      · have hle := ih r hr; rw [Function.update_self]; omega
      · have hle := ih r hr; simp only [count_cons_eq, ↓reduceIte] at hle; rw [Function.update_self]; omega
    · cases i with
      | H_div => exact absurd rfl hi
      | H_FO =>
        obtain ⟨m, pkh⟩ := t
        obtain ⟨r, _, hr, hc⟩ := hstepDiv .H_FO hi (m, pkh) _ log log' a h
        have hle := ih r hr; rw [hc] at hle; rwa [Function.update_of_ne (Ne.symm hi)]
      | H_ct | H_ss | H_fb | H_pk | H_KDF =>
        obtain ⟨r, _, hr, hc⟩ := hstepDiv _ hi t _ log log' a h
        have hle := ih r hr; rw [hc] at hle; rwa [Function.update_of_ne (Ne.symm hi)]
  | @decQuery dq k qRO qD _ ih =>
    simp only [compileCcaGame2] at h
    by_cases hch : dq = challenge
    · rw [ite_eq_left hch] at h; exact ih .botStage1 h
    · rw [ite_eq_right hch, runRandom_bind (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq)] at h
      obtain ⟨⟨out, l1⟩, h1, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      rw [← hsimDiv dq advFoLog log l1 out h1]; exact ih out h2

private abbrev TwoSided {β : Type*} (p q h : PMF β) (E H : Set β) (c : ℝ≥0∞) : Prop :=
  p.toOuterMeasure E ≤ q.toOuterMeasure E + h.toOuterMeasure H + c ∧
  q.toOuterMeasure E ≤ p.toOuterMeasure E + h.toOuterMeasure H + c

private theorem TwoSided.mono_c {β : Type*} {p q h : PMF β} {E H : Set β} {c₁ c₂ : ℝ≥0∞}
    (h1 : TwoSided p q h E H c₁) (hc : c₁ ≤ c₂) : TwoSided p q h E H c₂ :=
  ⟨h1.1.trans (by gcongr), h1.2.trans (by gcongr)⟩

private theorem both_dirs_bind_le {α β : Type*} (P : PMF α) (f g h : α → PMF β)
    (E H : Set β) (c : ℝ≥0∞) (hstep : ∀ a ∈ P.support, TwoSided (f a) (g a) (h a) E H c) :
    TwoSided (P.bind f) (P.bind g) (P.bind h) E H c := by
  have hdir (p q : α → PMF β)
      (hpq : ∀ a ∈ P.support, (p a).toOuterMeasure E ≤ (q a).toOuterMeasure E + (h a).toOuterMeasure H + c) :
      (P.bind p).toOuterMeasure E ≤ (P.bind q).toOuterMeasure E + (P.bind h).toOuterMeasure H + c := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine (ENNReal.tsum_le_tsum (g := fun a => P a * ((q a).toOuterMeasure E + (h a).toOuterMeasure H + c)) fun a => ?_).trans_eq ?_
    · by_cases ha : a ∈ P.support
      · exact mul_le_mul_right (hpq a ha) _
      · rw [show P a = 0 by simpa [PMF.mem_support_iff] using ha, zero_mul, zero_mul]
    · simp only [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]
  exact ⟨hdir f g fun a ha => (hstep a ha).1, hdir g f fun a ha => (hstep a ha).2⟩

private theorem both_dirs_uniform_split_le {α β : Type*} [Fintype α] [Nonempty α]
    (f g h : α → PMF β) (E H : Set β) (B : Set α) {δ c : ℝ≥0∞}
    (hB : (uniform α).toOuterMeasure B ≤ δ)
    (hgood : ∀ a, a ∉ B → TwoSided (f a) (g a) (h a) E H c) :
    TwoSided ((uniform α).bind f) ((uniform α).bind g) ((uniform α).bind h) E H (δ + c) := by
  have hdir (p q : α → PMF β)
      (hpq : ∀ a, a ∉ B → (p a).toOuterMeasure E ≤ (q a).toOuterMeasure E + (h a).toOuterMeasure H + c) :
      ((uniform α).bind p).toOuterMeasure E ≤ ((uniform α).bind q).toOuterMeasure E +
        ((uniform α).bind h).toOuterMeasure H + (δ + c) := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' a, (uniform α) a * (p a).toOuterMeasure E
        ≤ ∑' a, (B.indicator (uniform α) a +
            (uniform α) a * ((q a).toOuterMeasure E + (h a).toOuterMeasure H + c)) :=
          ENNReal.tsum_le_tsum fun a => by
            by_cases ha : a ∈ B
            · rw [Set.indicator_of_mem ha]
              exact le_add_right ((mul_le_mul_right (pmf_toOuterMeasure_le_one (p a) E) _).trans_eq (mul_one _))
            · rw [Set.indicator_of_notMem ha, zero_add]; exact mul_le_mul_right (hpq a ha) _
      _ = (uniform α).toOuterMeasure B + (((uniform α).bind q).toOuterMeasure E +
            ((uniform α).bind h).toOuterMeasure H + c) := by
          simp_rw [ENNReal.tsum_add, mul_add, ENNReal.tsum_add, ← PMF.toOuterMeasure_apply,
            pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]
      _ ≤ _ := (add_le_add_left hB _).trans_eq (by ac_rfl)
  exact ⟨hdir f g fun a ha => (hgood a ha).1, hdir g f fun a ha => (hgood a ha).2⟩

private theorem both_dirs_bind_diff_le {T : XiphosTypes} {α β : Type}
    (pref : MultiOracleComp (xiphosOracleSpec T) β) (b0 : β)
    (cont : β → MultiOracleComp (xiphosOracleSpec T) α)
    (comp2 : MultiOracleComp (xiphosOracleSpec T) α)
    (log : (xiphosOracleSpec T).Log) (E : Set α) (unpubSeed : T.Seed) {ε c : ℝ≥0∞}
    (hbad : (pref.runRandom log).toOuterMeasure {y | y.1 ≠ b0} ≤ ε)
    (hih : TwoSided ((cont b0).runRandom log) (comp2.runRandom log) (comp2.runRandom log)
      {y | y.1 ∈ E} {y | HasDivHit unpubSeed y.2} c) :
    TwoSided ((pref >>= cont).runRandom log) (comp2.runRandom log) (comp2.runRandom log)
      {y | y.1 ∈ E} {y | HasDivHit unpubSeed y.2} (c + ε) := by
  have hdiff := runRandom_bind_diff_le pref b0 cont log E
  exact ⟨(hdiff.1.trans (add_le_add_right hbad _)).trans ((add_le_add_left hih.1 _).trans_eq (by ac_rfl)),
    (hih.2.trans (add_le_add_left (add_le_add_left (hdiff.2.trans (add_le_add_right hbad _)) _) _)).trans_eq
      (by ac_rfl)⟩

section FixedSeed
variable {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
  (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)

private theorem game12_fixed_seed_aux (hinj : Function.Injective pubPkh)
    (unpubSeed : T.Seed) (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (j : Fin M) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {bKDF bPk bFO : ℕ} {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) {advFoLog : List (T.Msg × T.PkHash × T.FoRand)}
    {log : (xiphosOracleSpec T).Log}
    (hinv : Game12Inv alg s pubKeys pubPkh unpubSeed advFoLog log)
    (hbKDF : log.count .H_KDF + qRO .H_KDF + qD ≤ bKDF)
    (hbPk : log.count .H_pk + qRO .H_pk ≤ bPk) (hbFO : log.count .H_FO + qRO .H_FO ≤ bFO)
    (E : Set α) :
    TwoSided
      ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom log)
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log)
      ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A advFoLog).runRandom log)
      {y | y.1 ∈ E} {y | HasDivHit unpubSeed y.2}
      ((qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) *
        (ε_aead + (bKDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
          (bPk : ℝ≥0∞) / Fintype.card T.Seed + (bFO : ℝ≥0∞) / Fintype.card T.PkHash + γ)) := by
  set ε_dec : ℝ≥0∞ :=
    ε_aead + (bKDF : ℝ≥0∞) / Fintype.card T.SharedSecret +
      (bPk : ℝ≥0∞) / Fintype.card T.Seed + (bFO : ℝ≥0∞) / Fintype.card T.PkHash + γ
  induction hq generalizing advFoLog log with
  | pure a qRO qD =>
    simp only [compileCcaGame1, compileCcaGame2, MultiOracleComp.runRandom,
      PMF.toOuterMeasure_pure_apply, TwoSided]
    exact ⟨le_add_right (le_add_right le_rfl), le_add_right (le_add_right le_rfl)⟩
  | @roQuery i t k qRO qD _ ih =>
    have hother (hiFo : i ≠ .H_FO)
        (hdivQ : ∀ d, (⟨i, t⟩ : (xiphosOracleSpec T).Query) ≠ ⟨.H_div, (unpubSeed, d)⟩)
        (hcomp2 : compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i t k) advFoLog =
          .query i t fun r => compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k r) advFoLog) :
        TwoSided
          ((compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (.roQuery i t k)).runRandom log)
          ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i t k) advFoLog).runRandom log)
          ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge (.roQuery i t k) advFoLog).runRandom log)
          {y | y.1 ∈ E} {y | HasDivHit unpubSeed y.2}
          ((Function.update qRO i (qRO i + 1) .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) := by
      rw [Function.update_of_ne hiFo.symm, compileCcaGame1, hcomp2]
      have hbK : log.count .H_KDF + qRO .H_KDF + (if i = .H_KDF then 1 else 0) + qD ≤ bKDF := by
        rcases eq_or_ne i .H_KDF with rfl | hn <;>
          [simp [Function.update_self] at hbKDF; simp [Function.update_of_ne hn.symm, hn] at hbKDF ⊢] <;>
          (try simp) <;> omega
      have hbP : log.count .H_pk + qRO .H_pk + (if i = .H_pk then 1 else 0) ≤ bPk := by
        rcases eq_or_ne i .H_pk with rfl | hn <;>
          [simp [Function.update_self] at hbPk; simp [Function.update_of_ne hn.symm, hn] at hbPk ⊢] <;>
          (try simp) <;> omega
      have hbF : log.count .H_FO + qRO .H_FO ≤ bFO := by rwa [Function.update_of_ne hiFo.symm] at hbFO
      simp only [MultiOracleComp.runRandom]
      cases hlook : log.dlookup ⟨i, t⟩ with
      | some r => exact ih r hinv (by omega) (by omega) hbF
      | none =>
        exact both_dirs_bind_le _ _ _ _ _ _ _ fun r _ =>
          ih r (hinv.cons_other hlook hiFo hdivQ)
            (by rw [count_cons_eq]; omega) (by rw [count_cons_eq]; omega)
            (by rw [count_cons_eq, ite_eq_right hiFo]; omega)
    cases i with
    | H_div =>
      obtain ⟨ms, d⟩ := t
      by_cases hms : ms = unpubSeed
      · subst hms
        have hone : ((compileCcaGame2 alg pubKeys pubPkh ivkC challenge
            (.roQuery .H_div (ms, d) k) advFoLog).runRandom log).toOuterMeasure
            {y | HasDivHit ms y.2} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨_, _⟩ hs; refine ⟨d, ?_⟩
          rcases query_support_step (i := .H_div) (t := (ms, d)) hs with ⟨_, hl, hr⟩ | ⟨_, -, hr⟩
          · exact List.mem_keys_of_mem (runRandom_log_subset hr (List.of_mem_dlookup hl))
          · exact List.mem_keys_of_mem (runRandom_log_subset hr List.mem_cons_self)
        unfold TwoSided; rw [hone]
        exact ⟨((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl),
          ((pmf_toOuterMeasure_le_one _ _).trans le_add_self).trans (le_add_right le_rfl)⟩
      · exact hother (by decide) (fun _ e => by cases e; exact hms rfl) rfl
    | H_FO =>
      obtain ⟨m, pkh⟩ := t
      simp only [compileCcaGame1, compileCcaGame2, MultiOracleComp.runRandom, Function.update_self]
      have hbK : log.count .H_KDF + qRO .H_KDF + qD ≤ bKDF := by
        simpa [Function.update_of_ne (show XiphosOracleId.H_KDF ≠ .H_FO by decide)] using hbKDF
      have hbP : log.count .H_pk + qRO .H_pk ≤ bPk := by
        simpa [Function.update_of_ne (show XiphosOracleId.H_pk ≠ .H_FO by decide)] using hbPk
      have hbF : log.count .H_FO + (qRO .H_FO + 1) ≤ bFO := by
        simpa [Function.update_self] using hbFO
      cases hlook : log.dlookup ⟨.H_FO, (m, pkh)⟩ with
      | some r =>
        have hsync' : FoLogSynced ((m, pkh, r) :: advFoLog) log :=
          ⟨fun m' pkh' r' hm => by
            rcases List.mem_cons.mp hm with e | hm'
            · cases e; exact List.of_mem_dlookup hlook
            · exact hinv.syncFo.1 m' pkh' r' hm',
           fun m' pkh' r' hl => .tail _ (hinv.syncFo.2 m' pkh' r' hl)⟩
        exact (ih r ⟨hinv.nodup, hsync', hinv.syncPk, hinv.noDfr, hinv.noDiv⟩ hbK hbP (by omega)).mono_c
          (by push_cast; ring_nf; exact add_le_add_left (le_add_right le_rfl) _)
      | none =>
        refine (both_dirs_uniform_split_le _ _ _ _ _ _ (dfr_bad_prob_le alg s pubKeys pubPkh hinj hDFR m pkh)
          fun r hr => ih r (hinv.cons_fo_none hlook hr)
            (by rw [count_cons_eq]; simpa using hbK) (by rw [count_cons_eq]; simpa using hbP)
            (by rw [count_cons_eq]; simp; omega)).mono_c ?_
        push_cast; ring_nf; exact le_rfl
    | H_ct | H_ss | H_fb | H_pk | H_KDF =>
      exact hother (by decide) (fun _ e => by cases e) rfl
  | @decQuery dq k qRO qD _ ih =>
    have hcastD : ((qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_dec) + ε_dec =
        (qRO .H_FO : ℝ≥0∞) * δ_DFR + ((qD + 1 : ℕ) : ℝ≥0∞) * ε_dec := by push_cast; ring
    simp only [compileCcaGame1, compileCcaGame2]
    by_cases hch : dq = challenge
    · simp only [hch, ↓reduceIte]
      exact (ih .botStage1 hinv (by omega) hbPk hbFO).mono_c
        (by rw [← hcastD]; exact le_add_right le_rfl)
    · simp only [hch, ↓reduceIte]
      cases hfo : findRecordedFo? alg pubKeys pubPkh dq.ctX advFoLog with
      | none =>
        rw [show simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq = .pure .botStage1 by
              simp [simDecapU12Comp, hfo]]
        have hbad : ((decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq).runRandom log).toOuterMeasure
            NotBot ≤ ε_dec :=
          (decapU12Game1Comp_unmatched_prob_le alg s pubKeys pubPkh unpubSeed ivkC dq
            hSpread hAead hinv.syncFo hinv.syncPk hinv.noDiv hfo).trans
            (by dsimp only [ε_dec]; gcongr <;> exact_mod_cast (by omega : _ ≤ _))
        rw [show ((MultiOracleComp.pure U12Outcome.botStage1) >>= fun out =>
              compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) =
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k .botStage1) advFoLog from rfl, ← hcastD]
        exact both_dirs_bind_diff_le _ .botStage1 _ _ log E unpubSeed hbad
          (ih .botStage1 hinv (by omega) hbPk hbFO)
      | some jm =>
        obtain ⟨j₀, m₀⟩ := jm; obtain ⟨r₀, hm₀, hct₀⟩ := findRecordedFo_some hfo
        have hmEq : m₀ = alg.pkeDecrypt s dq.ctX := by
          by_contra hne
          exact hinv.noDfr ⟨j₀, m₀, r₀, hinv.syncFo.1 m₀ (pubPkh j₀) r₀ hm₀, by rw [hct₀]; exact Ne.symm hne⟩
        let ecdhSS := alg.kaAgree ivkC dq.epk
        let pref : MultiOracleComp (xiphosOracleSpec T) T.AeadKey :=
          .query .H_ct dq.ctX fun cth => .query .H_ss (m₀, cth) fun ssX =>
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
              | none => .pure .botStage2 | some n => .pure (.note n)
            else .pure .botStage1) >>= fun out =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog
        have hcomp1 : (decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
            compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)) = (pref >>= cont1) := by
          simp only [decapU12Game1Comp, pref, cont1, ← hmEq, ecdhSS, Bind.bind, MultiOracleComp.bind]
        have hcomp2 : (simDecapU12Comp alg pubKeys pubPkh ivkC advFoLog dq >>= fun out =>
            compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) = (pref >>= cont2) := by
          simp only [simDecapU12Comp, hfo, pref, cont2, ecdhSS, Bind.bind, MultiOracleComp.bind]
        have hprefInv {i : XiphosOracleId} (hn : i ≠ .H_div ∧ i ≠ .H_FO ∧ i ≠ .H_pk)
            {t : (xiphosOracleSpec T).domain i}
            {kf : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) T.AeadKey}
            {l0 log1 : (xiphosOracleSpec T).Log} {kEnc : T.AeadKey}
            (h0 : Game12Inv alg s pubKeys pubPkh unpubSeed advFoLog l0)
            (hs : (kEnc, log1) ∈ ((MultiOracleComp.query i t kf).runRandom l0).support) :
            ∃ r l1, (kEnc, log1) ∈ ((kf r).runRandom l1).support ∧
              Game12Inv alg s pubKeys pubPkh unpubSeed advFoLog l1 ∧
              l1.count .H_KDF ≤ l0.count .H_KDF + (if i = .H_KDF then 1 else 0) ∧
              l1.count .H_pk = l0.count .H_pk ∧ l1.count .H_FO = l0.count .H_FO := by
          rcases query_support_step hs with ⟨r, -, hr⟩ | ⟨r, hl, hr⟩
          · exact ⟨r, l0, hr, h0, Nat.le_add_right _ _, rfl, rfl⟩
          · exact ⟨r, ⟨⟨i, t⟩, r⟩ :: l0, hr,
              h0.cons_other hl hn.2.1 (fun _ e => by cases e; exact hn.1 rfl),
              by rw [count_cons_eq], by rw [count_cons_eq, ite_eq_right hn.2.2, add_zero],
              by rw [count_cons_eq, ite_eq_right hn.2.1, add_zero]⟩
        rw [hcomp1, hcomp2, runRandom_bind pref cont1, runRandom_bind pref cont2]
        refine both_dirs_bind_le _ _ _ _ _ _ _ fun ⟨kEnc, log1⟩ hsup => ?_
        obtain ⟨_, l1, h1, inv1, ck1, cp1, cf1⟩ := hprefInv ⟨by decide, by decide, by decide⟩ hinv hsup
        obtain ⟨_, l2, h2, inv2, ck2, cp2, cf2⟩ := hprefInv ⟨by decide, by decide, by decide⟩ inv1 h1
        obtain ⟨_, l3, h3, inv3, ck3, cp3, cf3⟩ := hprefInv ⟨by decide, by decide, by decide⟩ inv2 h2
        simp only [MultiOracleComp.runRandom] at h3
        obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h3)
        simp only [reduceCtorEq, ↓reduceIte, add_zero] at ck1 ck2; simp only [↓reduceIte] at ck3
        dsimp only [cont1, cont2]; rw [← hcastD]
        have hihL (out : U12Outcome T.Note) := ih out inv3 (by omega) (by omega) (by omega)
        cases hdec : alg.aeadDecrypt kEnc dq.aeadCt with
        | none => exact (hihL .botStage1).mono_c (le_add_right le_rfl)
        | some pt =>
          dsimp only
          cases hm : hasRecordedMatch alg pubKeys pubPkh dq.ctX m₀ (alg.extractDiv pt) advFoLog with
          | true =>
            obtain ⟨j, _, r, hf, hmem, hct⟩ := hasRecordedMatch_true hm
            have hfoL := dlookup_of_mem_nodup inv3.nodup (inv3.syncFo.1 m₀ (pubPkh j) r hmem)
            have hsufEq : ((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt >>=
                fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out)).runRandom log1) =
                (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge
                  (k (match alg.checkNote ivkC dq.epk pt with
                      | none => .botStage2 | some n => .note n))).runRandom log1 := by
              dsimp only [decapU12Game1Suffix]; rw [hf]
              simp only [Bind.bind, MultiOracleComp.bind]
              rw [rq_some (inv3.syncPk j), rq_some hfoL, ite_eq_left hct.symm]
              cases alg.checkNote ivkC dq.epk pt <;> rfl
            have hsimEq : ((match alg.checkNote ivkC dq.epk pt with
                  | none => MultiOracleComp.pure U12Outcome.botStage2
                  | some n => MultiOracleComp.pure (U12Outcome.note n)) >>= fun out =>
                compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) =
                compileCcaGame2 alg pubKeys pubPkh ivkC challenge
                  (k (match alg.checkNote ivkC dq.epk pt with
                      | none => .botStage2 | some n => .note n)) advFoLog := by
              cases alg.checkNote ivkC dq.epk pt <;> rfl
            rw [hsufEq, ite_eq_left rfl, hsimEq]
            exact (hihL _).mono_c (le_add_right le_rfl)
          | false =>
            rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
            have hsufBad : ((decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt).runRandom
                log1).toOuterMeasure NotBot ≤ ε_dec :=
              (decapU12Game1Suffix_prob_le alg s pubKeys pubPkh unpubSeed ivkC dq m₀ pt
                hSpread inv3.syncFo inv3.syncPk inv3.noDiv hm).trans (by
                  dsimp only [ε_dec]
                  refine (show (log1.count .H_pk : ℝ≥0∞) / Fintype.card T.Seed +
                      (log1.count .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ ≤
                      (bPk : ℝ≥0∞) / Fintype.card T.Seed + (bFO : ℝ≥0∞) / Fintype.card T.PkHash + γ by
                    gcongr <;> exact_mod_cast (by omega : _ ≤ _)).trans ?_
                  rw [add_assoc (ε_aead + _), add_assoc (ε_aead + _)]; exact le_add_self)
            rw [show ((MultiOracleComp.pure U12Outcome.botStage1) >>= fun out =>
                  compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k out) advFoLog) =
                compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k .botStage1) advFoLog from rfl]
            exact both_dirs_bind_diff_le
              (decapU12Game1Suffix alg s pubKeys unpubSeed ivkC dq m₀ pt) .botStage1
              (fun out => compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (k out))
              (compileCcaGame2 alg pubKeys pubPkh ivkC challenge (k .botStage1) advFoLog)
              log1 E unpubSeed hsufBad (hihL .botStage1)

/-- Core fixed-`unpubSeed` induction coupling Game 1 (`compileCcaGame1`) and secret-free Game 2
(`compileCcaGame2`) across an adaptive `CcaAdversary` with budget `(qRO, qD)` (both directions). -/
theorem game12_fixed_seed_ind (hinj : Function.Injective pubPkh)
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
  have h := game12_fixed_seed_aux alg s pubKeys pubPkh hinj unpubSeed ivkC challenge
    hDFR hSpread hAead hq ⟨hnodup, hsyncFo, hsyncPk, hnoDfr, hnoDiv⟩ hbKDF hbPk hbFO E
  exact ⟨by simpa only [add_assoc] using h.1, by simpa only [add_assoc] using h.2⟩

end FixedSeed

/-! ## Setup log, Game 1 → Game 2 hop bound, and Theorem 1 (Berik U-12 Zero-`s` Leakage) -/

/-- Build the initial random-oracle log pre-populated with the `M` published public-key hashes. -/
def setupPubPkLog {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) : (xiphosOracleSpec T).Log :=
  (List.finRange M).map fun j => ⟨⟨.H_pk, (pubKeys j).2⟩, pubPkh j⟩

/-- `setupPubPkLog` has no duplicate keys whenever `j ↦ (pubKeys j).2` is injective. -/
theorem setupPubPkLog_nodupKeys {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (hinjPk : Function.Injective fun j => (pubKeys j).2) :
    (setupPubPkLog pubKeys pubPkh).NodupKeys := by
  rw [List.NodupKeys, setupPubPkLog, List.keys, List.map_map]
  exact (List.nodup_finRange M).map fun _ _ e => hinjPk (eq_of_heq (Sigma.mk.inj e).2)

/-- `setupPubPkLog` satisfies `PubPkhSynced` whenever `j ↦ (pubKeys j).2` is injective. -/
theorem setupPubPkLog_pubPkhSynced {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (hinjPk : Function.Injective fun j => (pubKeys j).2) :
    PubPkhSynced pubKeys pubPkh (setupPubPkLog pubKeys pubPkh) := fun j =>
  dlookup_of_mem_nodup (setupPubPkLog_nodupKeys pubKeys pubPkh hinjPk)
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

/-- `setupPubPkLog` contains `M` entries for `H_pk` and `0` entries for every other oracle. -/
theorem setupPubPkLog_count {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk)
    (pubPkh : Fin M → T.PkHash) (i : XiphosOracleId) :
    (setupPubPkLog pubKeys pubPkh).count i = if i = .H_pk then M else 0 := by
  simp only [OracleSpec.Log.count, setupPubPkLog, List.countP_map, Function.comp_def]
  cases i <;> simp

section Hop
variable {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
  (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
  (hinjPk : Function.Injective fun j => (pubKeys j).2) (hinjPkh : Function.Injective pubPkh)
  (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) {δ_DFR γ ε_aead : ℝ≥0∞}
  (hDFR : ∀ (j : Fin M) (m : T.Msg),
    (uniform T.FoRand).toOuterMeasure
      {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ δ_DFR)
  (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
    (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
  (hAead : ∀ (c : T.AeadCt),
    (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
  {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
  (hq : CcaQueryBound A qRO qD) (E : Set α)
include hinjPk hinjPkh hDFR hSpread hAead hq

/-- **Game 1 → Game 2 hop bound (`game12_hop_prob_le`).** Replacing real `O_Dec^{U12}`
(`compileCcaGame1`, using `s`) with the secret-free simulator (`compileCcaGame2`, zero access to
`s`) changes the probability of any event `E` by at most the explicit ROM/DFR/spreadness/AEAD bound. -/
theorem game12_hop_prob_le :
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
  have hnd := setupPubPkLog_nodupKeys pubKeys pubPkh hinjPk
  have hpk := setupPubPkLog_pubPkhSynced pubKeys pubPkh hinjPk
  have hfo : FoLogSynced [] initLog := by
    constructor
    · intro _ _ _ hm; cases hm
    · intro _ _ _ hl; obtain ⟨_, -, e⟩ := List.mem_map.mp (List.of_mem_dlookup hl); cases e
  have hdfr0 : ¬ HasDfrHit alg s pubKeys pubPkh initLog := by
    rintro ⟨_, _, _, hm, -⟩; obtain ⟨_, -, e⟩ := List.mem_map.mp hm; cases e
  have hdiv0 (u : T.Seed) : ¬ HasDivHit u initLog := by
    rintro ⟨_, hm⟩; obtain ⟨_, hm', e⟩ := List.mem_map.mp hm
    obtain ⟨_, -, e'⟩ := List.mem_map.mp hm'; cases e'; cases e
  have hcnt := setupPubPkLog_count pubKeys pubPkh
  let P2 := (compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog
  have hdivAvg : ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasDivHit u y.2} ≤
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed := by
    calc ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasDivHit u y.2}
        = ∑' u, ∑' y, (uniform T.Seed) u * {y | HasDivHit u y.2}.indicator P2 y :=
          tsum_congr fun _ => by rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
      _ = ∑' y, P2 y * (uniform T.Seed).toOuterMeasure {ms | HasDivHit ms y.2} := by
          rw [ENNReal.tsum_comm]; refine tsum_congr fun y => ?_
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun ms => by by_cases h : HasDivHit ms y.2 <;> simp [Set.indicator, h, mul_comm]
      _ ≤ ∑' y, P2 y * ((qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed) :=
          ENNReal.tsum_le_tsum fun y => by
            by_cases hy : y ∈ P2.support
            · have hle := compileCcaGame2_div_count_le alg pubKeys pubPkh ivkC challenge hq hy
              have h0 : initLog.count .H_div = 0 := by simpa using hcnt .H_div
              exact mul_le_mul_right (by rw [uniform_apply_set]; gcongr; exact_mod_cast (ncard_divSeeds_le y.2).trans (by omega)) _
            · simp [show P2 y = 0 by simpa [PMF.mem_support_iff] using hy]
      _ = _ := pmf_tsum_mul_const _ _
  have hstep (u : T.Seed) := game12_fixed_seed_aux alg s pubKeys pubPkh hinjPkh u
    ivkC challenge hDFR hSpread hAead (bKDF := qRO .H_KDF + qD) (bPk := M + qRO .H_pk)
    (bFO := qRO .H_FO) hq ⟨hnd, hfo, hpk, hdfr0, hdiv0 u⟩
    (by have := hcnt .H_KDF; simp at this; omega) (by have := hcnt .H_pk; simp at this; omega)
    (by have := hcnt .H_FO; simp at this; omega) E
  have hconst : ((uniform T.Seed).bind fun _ => P2) = P2 := by
    ext x; rw [PMF.bind_apply, pmf_tsum_mul_const]
  have havg (f g : T.Seed → PMF (α × (xiphosOracleSpec T).Log))
      (tail : ℝ≥0∞) (htail : bound = (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed + tail)
      (hf : ∀ u, (f u).toOuterMeasure {y | y.1 ∈ E} ≤ (g u).toOuterMeasure {y | y.1 ∈ E} +
        P2.toOuterMeasure {y | HasDivHit u y.2} + tail) :
      ((uniform T.Seed).bind f).toOuterMeasure {y | y.1 ∈ E} ≤
        ((uniform T.Seed).bind g).toOuterMeasure {y | y.1 ∈ E} + bound := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' u, (uniform T.Seed) u * (f u).toOuterMeasure {y | y.1 ∈ E}
        ≤ ∑' u, (uniform T.Seed) u * ((g u).toOuterMeasure {y | y.1 ∈ E} +
            P2.toOuterMeasure {y | HasDivHit u y.2} + tail) :=
          ENNReal.tsum_le_tsum fun u => mul_le_mul_right (hf u) _
      _ = ((uniform T.Seed).bind g).toOuterMeasure {y | y.1 ∈ E} +
            (tail + ∑' u, (uniform T.Seed) u * P2.toOuterMeasure {y | HasDivHit u y.2}) := by
          simp_rw [mul_add, ENNReal.tsum_add, pmf_tsum_mul_const, PMF.toOuterMeasure_bind_apply]
          ac_rfl
      _ ≤ _ := (add_le_add_right (add_le_add_right hdivAvg _) _).trans_eq (by rw [htail]; ac_rfl)
  exact ⟨by simpa only [hconst] using havg _ (fun _ => P2) _ (by dsimp only [bound]; ac_rfl) fun u => (hstep u).1,
    by simpa only [hconst] using havg (fun _ => P2) _ _ (by dsimp only [bound]; ac_rfl) fun u => (hstep u).2⟩

/-- **Theorem 1 (Berik U-12 Zero-`s` Leakage).** Any adaptive IND-CCA2 + U-12 adversary with budget
`(qRO, qD)` holding `ivk_c` cannot distinguish real `O_Dec^{U12}` (`compileCcaGame1`) from the
secret-free simulator (`compileCcaGame2`, zero access to `s`) beyond `game12_hop_prob_le`'s bound. -/
theorem u12_zero_s_leakage_prob_le :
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

end Hop

/-- **Per-key HHK17 δ-correctness Game 1 → Game 2 bound.** Uses the exact per-key-family DFR
`pkeMaxKeyDfr alg s pubKeys` directly without requiring a worst-case-over-all-keys `δ_DFR` bound,
enabling key-averaged HHK17 δ-correctness integration over `(s, rho)`. -/
theorem game12_hop_prob_le_of_maxKeyDfr {T : XiphosTypes} {M : ℕ} {α : Type} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2) (hinjPkh : Function.Injective pubPkh)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) {γ ε_aead : ℝ≥0∞}
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (E : Set α) :
    let initLog := setupPubPkLog pubKeys pubPkh
    let bound : ℝ≥0∞ :=
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
        (qRO .H_FO : ℝ≥0∞) * pkeMaxKeyDfr alg s pubKeys +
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
  game12_hop_prob_le alg s pubKeys pubPkh hinjPk hinjPkh ivkC challenge
    (pke_fail_prob_le_maxKeyDfr alg s pubKeys) hSpread hAead hq E

end Xiphos.Security
