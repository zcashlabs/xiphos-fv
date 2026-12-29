module

public import Xiphos.QROM.ImplicitHq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Active Non-Degenerate `qD = 1` Witness for `ImplicitHq`

Wave 11's `honest_implicit_hq{,_goodCoins}_qD1_hyps_sat` use `LinearMap.id` (`|LHS| = 0`),
`admissiblePk := fun _ => True`, `εBadKey = 0`, `εDfr = 0`, and `m = 1` (`RHS ≥ 233`). This
module constructs an active `qD = 1` witness proving `1 / 32 < |LHS| ≤ RHS < 1 / 4` for
`honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le` and `1 / 32 < |LHS| ≤ RHS < 1 / 2` for
`honest_implicit_hq_ind_cca2_u12_prob_le`.

## Concrete instance
* `M = 2`, `m = 32`, `qD = 1`, `W = Unit`, with all seven random-oracle counts equal to `1`
  (`sched 0 = [.H_div, .H_ct, .H_ss, .H_fb, .H_pk, .H_FO, .H_KDF]`, `sched 1 = []`).
* `activeAlg`: XOR-masked PKE whose decryption fails iff `(r ^^^ s).toNat < 2 ^ 12` (exact DFR
  `2 ^ (-20)` for every `(s, rho, msg)`), paired with an OTP+MAC AEAD where a tweak bit `true`
  decrypts iff `(k.extractLsb' 0 16).toNat < 2 ^ 12` (probability `1 / 16`).
* `activeAdmissiblePk pk := 2 ^ 22 ≤ pk.2.toNat` (rejects `(0#32, 0#32)`; exact
  `badPublishedKeyProb = 2047 / 1048576 ≤ 1 / 512`).
* `activeAdv`: submits `activeQuery pv = ⟨epk, activeTweak aeadCt, ctX⟩` (distinct from
  `pv.challenge`) to `O_Dec^{U12}`, and accepts iff the transcript records `.note 1#1`.

## Main endpoints
* `honest_implicit_hq_goodCoins_active_qD1_test` — full non-vacuity test for the linear-in-`εDfr`
  good-coins capstone (`1 / 32 < |LHS| ≤ RHS < 1 / 4`).
* `honest_implicit_hq_active_qD1_test` — full non-vacuity test for the `√(2 * εDfr)` capstone
  (`1 / 32 < |LHS| ≤ RHS < 1 / 2`).

## Scope and honest caveats
All seven random-oracle queries execute in block `0`, `queryExtractOf` returns `activeQuery pv`, and
`outProjOf` checks for `.note 1#1`, but the oracle answers are inert to acceptance (never read by
unitaries, query extraction, or the output projector). `blockUnitariesOf` remains `LinearMap.id`.
The distinguishing signal passes strictly through `O_Dec^{U12}` via the `dq.ctX = ct*` tweak-forgery
channel (priced by `aeadIntCtxtAdvantage ≤ 1 / 16`): replacing `activeQuery` with `pv.challenge`
(`activeNoDecapAdv`) collapses `|LHS|` to `0`. The toy OTP+MAC AEAD is hiding on `pt0, pt1`
(`aeadIndCpaAdvantage = 0` for every adversary choosing equal diversifiers) while malleable under
tweak flips on other queries. All cardinalities are proved symbolically via `card_bitVec` and
`Finset.card_bij` with no brute-force enumeration.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

section ActiveQd1Witness

/-! ## Concrete types, primitives, configuration, and adversary -/

/-- Multi-key finite type suite (`M = 2`, `m = 32`, `BitVec 2` diversifiers so both published and
unpublished diversifiers exist, and tweakable OTP+MAC AEAD ciphertexts). -/
abbrev activeTypes : XiphosTypes where
  Seed := BitVec 32
  Div := BitVec 2
  Msg := BitVec 32
  CtHash := BitVec 32
  PkHash := BitVec 32
  SharedSecret := BitVec 32
  FoRand := BitVec 32
  Pk := BitVec 32 × BitVec 32
  Ct := BitVec 32 × BitVec 32 × BitVec 32
  ClassicalIvk := BitVec 1
  ClassicalSS := BitVec 1
  Epk := BitVec 1
  AeadKey := BitVec 32
  AeadCt := BitVec 2 × BitVec 1 × BitVec 16 × Bool
  Plaintext := BitVec 2 × BitVec 1
  Note := BitVec 1
  SecretVec := BitVec 32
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

/-- Concrete primitives on `activeTypes` with exact DFR `2 ^ (-20)` (failing when
`(r ^^^ s).toNat < 2 ^ 12`) and an information-theoretically hiding OTP+MAC AEAD whose tweak bit
`true` decrypts iff `(k.extractLsb' 0 16).toNat < 2 ^ 12`. -/
def activeAlg : XiphosAlg activeTypes where
  derivePk s rho := (s ^^^ rho, rho)
  pkSeed pk := pk.2
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt r pk msg := (pk.2, pk.2 ^^^ r, pk.1 ^^^ r ^^^ msg)
  pkeDecrypt s ct :=
    let r := ct.2.1 ^^^ ct.1
    let msg := ct.2.2 ^^^ ct.2.1 ^^^ s
    if (r ^^^ s).toNat < 2 ^ 12 then msg ^^^ 1#32 else msg
  kaAgree ivk epk := ivk ^^^ epk
  aeadEncrypt k pt :=
    (pt.1, pt.2 ^^^ k.extractLsb' 0 1, k.extractLsb' 16 16, false)
  aeadDecrypt k ct :=
    if ct.2.2.1 = k.extractLsb' 16 16 ∧ (!ct.2.2.2 ∨ (k.extractLsb' 0 16).toNat < 2 ^ 12) then
      some (ct.1, ct.2.1 ^^^ k.extractLsb' 0 1)
    else none
  extractDiv pt := pt.1
  checkNote _ _ pt := some pt.2
  zeroDiv := 0#2

/-- Concrete multi-key (`M = 2`, `m = 32`) configuration with published diversifiers `0#2`, `1#2`
and unpublished diversifiers `2#2`, `3#2`. -/
noncomputable def activeCfg : HonestQromConfig activeTypes 2 32 where
  alg := activeAlg
  codec :=
    { toSeedEquiv := Equiv.refl _
      toCtHashEquiv := Equiv.refl _
      toSharedSecretEquiv := Equiv.refl _
      toPkHashEquiv := Equiv.refl _
      toFoRandEquiv := Equiv.refl _
      toAeadKeyEquiv := Equiv.refl _ }
  secretDist := uniform (BitVec 32)
  diversifiers j := BitVec.ofNat 2 j.val
  diversifiers_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  challengeIdx := ⟨0, by decide⟩
  ivkC := 0#1
  epkStar := 0#1
  pt0 := (0#2, 0#1)
  pt1 := (0#2, 1#1)

/-- Concrete `HonestMlwrBridge` matching `activeCfg` definitionally. -/
noncomputable def activeBridge :
    HonestMlwrBridge (Secret := BitVec 32) (EncSecret := BitVec 32) (Matrix := BitVec 32)
      (Sample := BitVec 32) (CtU := BitVec 32 × BitVec 32) (CtMask := BitVec 32)
      (CtTag := BitVec 32) activeCfg where
  pke :=
    { keyCfg :=
        { secretDist := uniform (BitVec 32)
          roundProd := fun a s => s ^^^ a }
      encSecretDist := uniform (BitVec 32)
      encU := fun a r => (a, a ^^^ r)
      encMask := fun b r => b ^^^ r
      maskMsg := fun w m => w ^^^ m
      maskMsg_bijective := fun m => by
        refine Function.bijective_iff_has_inverse.mpr ⟨fun t => t ^^^ m, ?_, ?_⟩ <;>
          intro x <;> apply BitVec.eq_of_getLsbD_eq <;> intro i <;> simp }
  genMat := id
  genSecret := id
  encodePk rho b := (b, rho)
  encodeCt uTag := (uTag.1.1, uTag.1.2, uTag.2)
  secretEquiv := Equiv.refl _
  secretDist_eq := by simp [activeCfg, PMF.map_id]
  derivePk_eq_encodePk _ _ := rfl
  encrypt_eq_pkeEncrypt _ _ _ _ := rfl

/-- Non-trivial key-admissibility predicate rejecting all public keys whose seed `pk.2` lies below
`2 ^ 22` (a `1 / 1024` fraction of seeds, including `(0#32, 0#32)`). -/
def activeAdmissiblePk (pk : activeTypes.Pk) : Prop :=
  2 ^ 22 ≤ pk.2.toNat

/-- Decidability of `activeAdmissiblePk`. -/
instance : DecidablePred activeAdmissiblePk := fun pk =>
  inferInstanceAs (Decidable (2 ^ 22 ≤ pk.2.toNat))

/-- Flips the AEAD tweak bit, yielding a distinct ciphertext on the same `(d, c, mac)`. -/
def activeTweak (ct : activeTypes.AeadCt) : activeTypes.AeadCt :=
  (ct.1, ct.2.1, ct.2.2.1, !ct.2.2.2)

/-- Crafted decapsulation query derived from `pv.challenge` by flipping the AEAD tweak bit. -/
def activeQuery (pv : PublicView activeTypes 2) : DecapQuery activeTypes :=
  ⟨pv.challenge.epk, activeTweak pv.challenge.aeadCt, pv.challenge.ctX⟩

/-- `activeQuery pv` is always distinct from `pv.challenge` (so it passes `decapU12Oracle`'s guard).
-/
theorem activeQuery_ne_challenge (pv : PublicView activeTypes 2) :
    activeQuery pv ≠ pv.challenge := by
  intro h
  have ht := congrArg (fun q => q.aeadCt.2.2.2) h
  dsimp only [activeQuery, activeTweak] at ht
  cases pv.challenge.aeadCt.2.2.2 <;> simp at ht

/-- Zero initial oracle register for `activeTypes` (with `0#32` in every message coordinate). -/
def activeZeroReg : MultiReg (xiphosQDom activeTypes) (fun _ => 32) Unit :=
  (fun j => match j with
    | .H_div => ((0#32, 0#2), 0#32)
    | .H_ct => ((0#32, 0#32, 0#32), 0#32)
    | .H_ss => ((0#32, 0#32), 0#32)
    | .H_fb => ((0#32, 0#32), 0#32)
    | .H_pk => ((0#32, 0#32), 0#32)
    | .H_FO => ((0#32, 0#32), 0#32)
    | .H_KDF => ((0#1, 0#1, 0#32), 0#32),
    ())

/-- Active `qD = 1` adversary querying all seven random oracles once in block `0`, invoking
`O_Dec^{U12}` on `activeQuery pv`, and accepting iff the oracle returns `.note 1#1`. -/
noncomputable def activeAdv : InteractiveXiphosQAdv activeTypes 2 32 1 Unit where
  sched
    | ⟨0, _⟩ => [.H_div, .H_ct, .H_ss, .H_fb, .H_pk, .H_FO, .H_KDF]
    | ⟨1, _⟩ => []
  initStateOf _ := QState.basis activeZeroReg
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  queryExtractOf pv _ _ := activeQuery pv
  outProjOf pv τ :=
    if τ ⟨0, by decide⟩ = (activeQuery pv, .note 1#1) then LinearMap.id else 0
  outProjOf_isProj pv τ := by
    by_cases h : τ ⟨0, by decide⟩ = (activeQuery pv, .note 1#1)
    · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨by ext _ _; simp, fun _ _ => by simp⟩

/-- Control adversary identical to `activeAdv` except that its `Decap` query is `pv.challenge`
(rejected by `decapU12Oracle`'s guard), used to witness mutation sensitivity. -/
noncomputable def activeNoDecapAdv : InteractiveXiphosQAdv activeTypes 2 32 1 Unit where
  sched := activeAdv.sched
  initStateOf := activeAdv.initStateOf
  initStateOf_norm := activeAdv.initStateOf_norm
  blockUnitariesOf := activeAdv.blockUnitariesOf
  blockUnitariesOf_unitary := activeAdv.blockUnitariesOf_unitary
  queryExtractOf pv _ _ := pv.challenge
  outProjOf pv τ :=
    if τ ⟨0, by decide⟩ = (pv.challenge, .note 1#1) then LinearMap.id else 0
  outProjOf_isProj pv τ := by
    by_cases h : τ ⟨0, by decide⟩ = (pv.challenge, .note 1#1)
    · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨by ext _ _; simp, fun _ _ => by simp⟩

/-- Every one of the seven random oracles is queried exactly once by `activeAdv`. -/
theorem activeAdv_qRO_eq_one (i : XiphosOracleId) : activeAdv.qRO i = 1 := by
  change totalQueryCount activeAdv.sched i = 1
  cases i <;> decide

/-- `activeAdmissiblePk` rejects `(0#32, 0#32)`. -/
theorem activeAdmissiblePk_nontrivial : ∃ pk : activeTypes.Pk, ¬ activeAdmissiblePk pk :=
  ⟨(0#32, 0#32), by simp [activeAdmissiblePk]⟩

/-! ## Symbolic `BitVec 32` cardinality lemmas -/

private theorem card_bv32 : Fintype.card (BitVec 32) = 2 ^ 32 := by
  rw [card_bitVec]

private theorem card_bv32_lt_pow {k : ℕ} (hk : k ≤ 32) :
    (Finset.univ.filter fun x : BitVec 32 => x.toNat < 2 ^ k).card = 2 ^ k := by
  have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  refine (Finset.card_bij (fun x _ => x.toNat) ?_ ?_ ?_).trans (Finset.card_range (2 ^ k))
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ heq
    exact BitVec.eq_of_toNat_eq heq
  · intro n hn
    have hlt : n < 2 ^ k := Finset.mem_range.mp hn
    have hlt32 : n < 2 ^ 32 := lt_of_lt_of_le hlt hle
    refine ⟨BitVec.ofNat 32 n, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]; exact hlt
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]

private theorem card_bv32_xor_lt_pow {k : ℕ} (hk : k ≤ 32) (s : BitVec 32) :
    (Finset.univ.filter fun r : BitVec 32 => (r ^^^ s).toNat < 2 ^ k).card = 2 ^ k := by
  refine (Finset.card_bij (fun r _ => r ^^^ s) ?_ ?_ ?_).trans (card_bv32_lt_pow hk)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  · intro r₁ _ r₂ _ heq
    have := congrArg (· ^^^ s) heq
    simpa [BitVec.xor_assoc] using this
  · intro x hx
    refine ⟨x ^^^ s, ?_, by simp [BitVec.xor_assoc]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [BitVec.xor_assoc] using (Finset.mem_filter.mp hx).2⟩

private theorem card_bv32_low16_lt_pow12 :
    (Finset.univ.filter fun k : BitVec 32 => (k.extractLsb' 0 16).toNat < 2 ^ 12).card = 2 ^ 28 := by
  have h16pos : 0 < 2 ^ 16 := by norm_num
  have hmul : 2 ^ 16 * 2 ^ 16 = 2 ^ 32 := by rw [← Nat.pow_add]
  have hcard_prod : Fintype.card (BitVec 12 × BitVec 16) = 2 ^ 28 := by
    rw [Fintype.card_prod, card_bitVec, card_bitVec, ← Nat.pow_add]
  rw [← Fintype.card_subtype, ← hcard_prod]
  refine Fintype.card_congr
    { toFun := fun ⟨k, _⟩ =>
        (BitVec.ofNat 12 (k.toNat % 2 ^ 16), BitVec.ofNat 16 (k.toNat / 2 ^ 16))
      invFun := fun ⟨lo, hi⟩ =>
        ⟨BitVec.ofNat 32 (lo.toNat + hi.toNat * 2 ^ 16), by
          have hlo : lo.toNat < 2 ^ 12 := lo.isLt
          have hhi : hi.toNat < 2 ^ 16 := hi.isLt
          have hlo16 : lo.toNat < 2 ^ 16 := lt_trans hlo (by norm_num)
          have hlt32 : lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 32 := by
            calc lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 16 + hi.toNat * 2 ^ 16 :=
                  Nat.add_lt_add_right hlo16 _
              _ = (hi.toNat + 1) * 2 ^ 16 := by ring
              _ ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_right _ hhi
              _ = 2 ^ 32 := hmul
          rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
            Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo16]
          exact hlo⟩
      left_inv := fun ⟨k, hk⟩ => by
        have hm1 : k.toNat % 2 ^ 16 < 2 ^ 12 := by
          have h := hk; rwa [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at h
        have hd1 : k.toNat / 2 ^ 16 < 2 ^ 16 := Nat.div_lt_of_lt_mul (hmul.symm ▸ k.isLt)
        apply Subtype.ext; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hd1]
        have heq : k.toNat % 2 ^ 16 + k.toNat / 2 ^ 16 * 2 ^ 16 = k.toNat := by
          rw [mul_comm, add_comm]; exact Nat.div_add_mod k.toNat (2 ^ 16)
        rw [heq, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun ⟨lo, hi⟩ => by
        have hlo : lo.toNat < 2 ^ 12 := lo.isLt
        have hhi : hi.toNat < 2 ^ 16 := hi.isLt
        have hlo16 : lo.toNat < 2 ^ 16 := lt_trans hlo (by norm_num)
        have hlt32 : lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 32 := by
          calc lo.toNat + hi.toNat * 2 ^ 16 < 2 ^ 16 + hi.toNat * 2 ^ 16 :=
                Nat.add_lt_add_right hlo16 _
            _ = (hi.toNat + 1) * 2 ^ 16 := by ring
            _ ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_right _ hhi
            _ = 2 ^ 32 := hmul
        apply Prod.ext <;> apply BitVec.eq_of_toNat_eq
        · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo16, Nat.mod_eq_of_lt hlo]
        · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
            Nat.add_mul_div_right _ _ h16pos, Nat.div_eq_of_lt hlo16, zero_add,
            Nat.mod_eq_of_lt hhi] }

private theorem card_bv32_high16_eq (mac : BitVec 16) :
    (Finset.univ.filter fun k : BitVec 32 => k.extractLsb' 16 16 = mac).card = 2 ^ 16 := by
  have h16pos : 0 < 2 ^ 16 := by norm_num
  have hmul : 2 ^ 16 * 2 ^ 16 = 2 ^ 32 := by norm_num
  refine (Finset.card_bij (fun k _ => k.toNat % 2 ^ 16) ?_ ?_ ?_).trans (Finset.card_range (2 ^ 16))
  · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ h16pos)
  · intro k₁ h1 k₂ h2 hm
    have e1 : k₁.toNat / 2 ^ 16 = mac.toNat := by
      have h := congrArg BitVec.toNat (Finset.mem_filter.mp h1).2
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h
      have hklt : k₁.toNat < 2 ^ 16 * 2 ^ 16 := by rw [hmul]; exact k₁.isLt
      rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hklt)] at h
    have e2 : k₂.toNat / 2 ^ 16 = mac.toNat := by
      have h := congrArg BitVec.toNat (Finset.mem_filter.mp h2).2
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h
      have hklt : k₂.toNat < 2 ^ 16 * 2 ^ 16 := by rw [hmul]; exact k₂.isLt
      rwa [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hklt)] at h
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.div_add_mod k₁.toNat (2 ^ 16), ← Nat.div_add_mod k₂.toNat (2 ^ 16), e1, e2, hm]
  · intro lo hlo
    have hlo' : lo < 2 ^ 16 := Finset.mem_range.mp hlo
    have hmac : mac.toNat < 2 ^ 16 := mac.isLt
    have hlt32 : lo + mac.toNat * 2 ^ 16 < 2 ^ 32 := by
      calc lo + mac.toNat * 2 ^ 16 < 2 ^ 16 + mac.toNat * 2 ^ 16 := Nat.add_lt_add_right hlo' _
        _ = (mac.toNat + 1) * 2 ^ 16 := by ring
        _ ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul_right _ hmac
        _ = 2 ^ 32 := hmul
    have hmod : (lo + mac.toNat * 2 ^ 16) % 2 ^ 16 = lo := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo']
    have hdiv : (lo + mac.toNat * 2 ^ 16) / 2 ^ 16 = mac.toNat := by
      rw [Nat.add_mul_div_right _ _ h16pos, Nat.div_eq_of_lt hlo', zero_add]
    refine ⟨BitVec.ofNat 32 (lo + mac.toNat * 2 ^ 16), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
        Nat.shiftRight_eq_div_pow, hdiv, Nat.mod_eq_of_lt hmac]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hmod]

/-! ## Helper lemmas for `activeCfg` properties -/

private theorem activeAlg_pkeDecrypt_encrypt (s rho r msg : BitVec 32) :
    activeAlg.pkeDecrypt s (activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg) =
      if (r ^^^ s).toNat < 2 ^ 12 then msg ^^^ 1#32 else msg := by
  have hr : (rho ^^^ r) ^^^ rho = r := by
    rw [BitVec.xor_comm rho r, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hm : ((s ^^^ rho) ^^^ r ^^^ msg) ^^^ (rho ^^^ r) ^^^ s = msg := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases s.getLsbD i <;> cases rho.getLsbD i <;> cases r.getLsbD i <;> cases msg.getLsbD i <;> rfl
  simp only [activeAlg, hr, hm]

private theorem activeAlg_pkeDecrypt_ne_iff (s rho r msg : BitVec 32) :
    activeAlg.pkeDecrypt s (activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg) ≠ msg ↔
      (r ^^^ s).toNat < 2 ^ 12 := by
  rw [activeAlg_pkeDecrypt_encrypt]
  by_cases h : (r ^^^ s).toNat < 2 ^ 12
  · rw [ite_eq_left h]
    refine ⟨fun _ => h, fun _ heq => ?_⟩
    have h0 := congrArg (msg ^^^ ·) heq
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at h0
    exact absurd h0 (by decide)
  · rw [ite_eq_right h]; exact ⟨fun hne => absurd rfl hne, fun hlt => absurd hlt h⟩

private theorem activeAlg_pkeEncrypt_inj_r (s rho msg r₁ r₂ : BitVec 32)
    (h : activeAlg.pkeEncrypt r₁ (activeAlg.derivePk s rho) msg =
      activeAlg.pkeEncrypt r₂ (activeAlg.derivePk s rho) msg) : r₁ = r₂ := by
  have e : rho ^^^ r₁ = rho ^^^ r₂ := congrArg (fun x => x.2.1) h
  simpa [BitVec.xor_assoc] using congrArg (rho ^^^ ·) e

private theorem tsum_pmf_bind_eq {α β : Type} [Fintype α] [Nonempty α]
    (μ : PMF α) (f : α → PMF β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1) :
    ∑' b, (μ.bind f b).toReal * g b =
      ∑ a : α, (μ a).toReal * ∑' b, (f a b).toReal * g b := by
  have hsumm_ab : ∀ a, Summable fun b => (μ a).toReal * ((f a b).toReal * g b) := fun a =>
    (Summable.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg (hg b).1)
      (fun b => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg b).2)
      (ENNReal.summable_toReal (by rw [(f a).tsum_coe]; exact ENNReal.one_ne_top))).mul_left _
  have hstep : ∀ b, (μ.bind f b).toReal * g b =
      ∑ a : α, (μ a).toReal * ((f a b).toReal * g b) := fun b => by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ =>
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (μ.coe_le_one a))
          (ne_top_of_le_ne_top ENNReal.one_ne_top ((f a).coe_le_one b)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hstep]
  rw [Summable.tsum_finsetSum fun a _ => hsumm_ab a]
  exact Finset.sum_congr rfl fun a _ => tsum_mul_left

private theorem tsum_pmf_map_eq {α β : Type} [Fintype α] [Nonempty α]
    (μ : PMF α) (e : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1) :
    ∑' b, (μ.map e b).toReal * g b = ∑ a : α, (μ a).toReal * g (e a) := by
  rw [show μ.map e = μ.bind (fun a => PMF.pure (e a)) from rfl,
    tsum_pmf_bind_eq μ (fun a => PMF.pure (e a)) g hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_single (e a)]
  · simp
  · intro b hb; simp [hb]

private theorem active_honestSampleAvg_bind {F : HonestSample activeTypes 32 → ℝ}
    (hF_bdd : ∀ smp, 0 ≤ F smp ∧ F smp ≤ 1) :
    honestSampleAvg activeCfg F =
      ∑ s : BitVec 32, ((uniform (BitVec 32)) s).toReal *
      ∑ rhoOf : BitVec 2 → BitVec 32, ((uniform (BitVec 2 → BitVec 32)) rhoOf).toReal *
      ∑ mStar : BitVec 32, ((uniform (BitVec 32)) mStar).toReal *
      ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
      ∑ ssBits : BitVec 32, ((uniform (BitVec 32)) ssBits).toReal *
      ∑ kBits : BitVec 32, ((uniform (BitVec 32)) kBits).toReal *
      ∑ hDiv : BitVec 32 × BitVec 2 → BitVec 32,
        ((uniform (BitVec 32 × BitVec 2 → BitVec 32)) hDiv).toReal *
      ∑ hSs : BitVec 32 × BitVec 32 → BitVec 32,
        ((uniform (BitVec 32 × BitVec 32 → BitVec 32)) hSs).toReal *
      ∑ hFb : BitVec 32 × BitVec 32 → BitVec 32,
        ((uniform (BitVec 32 × BitVec 32 → BitVec 32)) hFb).toReal *
      ∑ hKdf : BitVec 1 × BitVec 1 × BitVec 32 → BitVec 32,
        ((uniform (BitVec 1 × BitVec 1 × BitVec 32 → BitVec 32)) hKdf).toReal *
          F ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩ := by
  unfold honestSampleAvg honestSampleDist
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun rhoOf _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun mStar _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun rBits _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun ssBits _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun kBits _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun hDiv _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun hSs _ => congrArg _ ?_
  rw [tsum_pmf_bind_eq _ _ F hF_bdd]; refine Finset.sum_congr rfl fun hFb _ => congrArg _ ?_
  exact tsum_pmf_map_eq _ _ F hF_bdd

private theorem sum_uniform_toReal_eq_one {α : Type*} [Fintype α] [Nonempty α] :
    ∑ a : α, ((uniform α) a).toReal = 1 := by
  have h : (∑ a : α, (uniform α) a).toReal = 1 := by
    have hts : ∑' a : α, (uniform α) a = ∑ a : α, (uniform α) a := tsum_fintype _
    rw [← hts, (uniform α).tsum_coe, ENNReal.toReal_one]
  rwa [ENNReal.toReal_sum fun a _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((uniform α).coe_le_one a)] at h

private theorem tsum_uniform_const_eq {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    ∑' a : α, ((uniform α) a).toReal * c = c := by
  rw [tsum_fintype, ← Finset.sum_mul, sum_uniform_toReal_eq_one, one_mul]

private theorem uniform_toReal_const {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    ((uniform α) a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-! ## Exact DFR, bad-key, spreadness, and AEAD freshness bounds -/

/-- Exact challenge decryption failure rate of `activeCfg`: `1 / 2 ^ 20` (strictly positive). -/
theorem active_pkeChallengeDfr_eq : pkeChallengeDfr activeCfg = (1 : ℝ) / 2 ^ 20 := by
  have hts : ∀ (s : BitVec 32) (rhoOf : BitVec 2 → BitVec 32) (mStar rBits : BitVec 32),
      activeAlg.pkeDecrypt s
        (activeAlg.pkeEncrypt rBits (activeAlg.derivePk s (rhoOf 0#2)) mStar) ≠ mStar ↔
        (rBits ^^^ s).toNat < 2 ^ 12 := fun s rhoOf mStar rBits =>
    activeAlg_pkeDecrypt_ne_iff s (rhoOf 0#2) rBits mStar
  unfold pkeChallengeDfr
  rw [active_honestSampleAvg_bind (fun _ => by split_ifs <;> norm_num)]
  have hinner : ∀ (s : BitVec 32) (rhoOf : BitVec 2 → BitVec 32) (mStar : BitVec 32),
      ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
        (if activeAlg.pkeDecrypt s
            (activeAlg.pkeEncrypt rBits (activeAlg.derivePk s (rhoOf 0#2)) mStar) ≠ mStar
          then (1 : ℝ) else 0) = (1 : ℝ) / 2 ^ 20 := fun s rhoOf mStar => by
    rw [Finset.sum_congr rfl fun rBits _ => by
        rw [if_congr (hts s rhoOf mStar rBits) rfl rfl, uniform_toReal_const,
          mul_ite, mul_one, mul_zero],
      Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero,
      card_bv32_xor_lt_pow (by norm_num) s, card_bv32]
    norm_num
  have hc : ∀ {α : Type} [Fintype α] [Nonempty α] (c : ℝ),
      ∑ a : α, ((uniform α) a).toReal * c = c := fun c => by
    rw [← Finset.sum_mul, sum_uniform_toReal_eq_one, one_mul]
  have hcollapse : ∀ (s : BitVec 32) (rhoOf : BitVec 2 → BitVec 32) (mStar rBits : BitVec 32),
      (∑ _ss : BitVec 32, ((uniform (BitVec 32)) _ss).toReal *
       ∑ _k : BitVec 32, ((uniform (BitVec 32)) _k).toReal *
       ∑ _hD : BitVec 32 × BitVec 2 → BitVec 32, ((uniform _) _hD).toReal *
       ∑ _hS : BitVec 32 × BitVec 32 → BitVec 32, ((uniform _) _hS).toReal *
       ∑ _hF : BitVec 32 × BitVec 32 → BitVec 32, ((uniform _) _hF).toReal *
       ∑ _hK : BitVec 1 × BitVec 1 × BitVec 32 → BitVec 32, ((uniform _) _hK).toReal *
         (if activeCfg.alg.pkeDecrypt s
             (activeCfg.alg.pkeEncrypt rBits
               (activeCfg.alg.derivePk s (rhoOf (activeCfg.diversifiers activeCfg.challengeIdx))) mStar) ≠ mStar
           then (1 : ℝ) else 0)) =
      (if activeAlg.pkeDecrypt s
          (activeAlg.pkeEncrypt rBits (activeAlg.derivePk s (rhoOf 0#2)) mStar) ≠ mStar
        then (1 : ℝ) else 0) := fun _ _ _ _ => by
    rw [hc, hc, hc, hc, hc, hc]; rfl
  trans (∑ s : BitVec 32, ((uniform (BitVec 32)) s).toReal *
      ∑ rhoOf : BitVec 2 → BitVec 32, ((uniform (BitVec 2 → BitVec 32)) rhoOf).toReal *
      ∑ mStar : BitVec 32, ((uniform (BitVec 32)) mStar).toReal *
      ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
        (if activeAlg.pkeDecrypt s
            (activeAlg.pkeEncrypt rBits (activeAlg.derivePk s (rhoOf 0#2)) mStar) ≠ mStar
          then (1 : ℝ) else 0))
  · exact Finset.sum_congr rfl fun s _ => congrArg _ <|
      Finset.sum_congr rfl fun rhoOf _ => congrArg _ <|
      Finset.sum_congr rfl fun mStar _ => congrArg _ <|
      Finset.sum_congr rfl fun rBits _ => congrArg _ (hcollapse s rhoOf mStar rBits)
  · rw [Finset.sum_congr rfl fun s _ => congrArg _ <|
        Finset.sum_congr rfl fun rhoOf _ => congrArg _ <|
        Finset.sum_congr rfl fun mStar _ => congrArg _ (hinner s rhoOf mStar),
      Finset.sum_congr rfl fun s _ => congrArg _ <|
        Finset.sum_congr rfl fun rhoOf _ => congrArg _ (hc _),
      Finset.sum_congr rfl fun s _ => congrArg _ (hc _)]
    exact hc _

/-- Key-averaged worst-key DFR bound for `activeCfg` at the exact nonzero interior rate
`εDfr = 1 / 2 ^ 20`. -/
theorem active_hdfr : PublishedKeyDfrBound activeCfg ((1 : ℝ) / 2 ^ 20) := by
  refine ⟨by norm_num, ?_⟩
  rw [publishedKeyDfrAvg_eq (cfg := activeCfg)]
  have hpke : ∀ (s : BitVec 32) (rhoOf : BitVec 2 → BitVec 32),
      pkeMaxKeyDfr activeCfg.alg s
        (fun j => (activeCfg.diversifiers j,
          activeCfg.alg.derivePk s (rhoOf (activeCfg.diversifiers j)))) =
      (2 ^ 12 : ENNReal) / (2 ^ 32 : ENNReal) := fun s rhoOf => by
    have hkey : ∀ (j : Fin 2) (msg : BitVec 32),
        (uniform (BitVec 32)).toOuterMeasure
          {r : BitVec 32 | activeCfg.alg.pkeDecrypt s
            (activeCfg.alg.pkeEncrypt r
              (activeCfg.alg.derivePk s (rhoOf (activeCfg.diversifiers j))) msg) ≠ msg} =
        (2 ^ 12 : ENNReal) / (2 ^ 32 : ENNReal) := fun j msg => by
      have hset : {r : BitVec 32 | activeCfg.alg.pkeDecrypt s
            (activeCfg.alg.pkeEncrypt r
              (activeCfg.alg.derivePk s (rhoOf (activeCfg.diversifiers j))) msg) ≠ msg} =
          ((Finset.univ.filter fun r : BitVec 32 => (r ^^^ s).toNat < 2 ^ 12) : Set (BitVec 32)) := by
        ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact activeAlg_pkeDecrypt_ne_iff s (rhoOf (activeCfg.diversifiers j)) r msg
      rw [hset, PMF.toOuterMeasure_apply_finset]
      have hsum : (∑ r ∈ Finset.univ.filter fun r : BitVec 32 => (r ^^^ s).toNat < 2 ^ 12,
            uniform (BitVec 32) r) =
          ((Finset.univ.filter fun r : BitVec 32 => (r ^^^ s).toNat < 2 ^ 12).card : ENNReal) *
            (Fintype.card (BitVec 32) : ENNReal)⁻¹ := by
        simp_rw [uniform_apply, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, card_bv32_xor_lt_pow (by norm_num) s, card_bv32, div_eq_mul_inv]
      norm_num
    unfold pkeMaxKeyDfr pkeKeyDfr
    simp_rw [hkey, ciSup_const]
  have hreal : ((2 ^ 12 : ENNReal) / (2 ^ 32 : ENNReal)).toReal = (1 : ℝ) / 2 ^ 20 := by
    rw [ENNReal.toReal_div]; norm_num
  have hinner : ∀ s : BitVec 32,
      ∑' rhoOf : BitVec 2 → BitVec 32, ((uniform (BitVec 2 → BitVec 32)) rhoOf).toReal *
        (pkeMaxKeyDfr activeCfg.alg s
          (fun j => (activeCfg.diversifiers j,
            activeCfg.alg.derivePk s (rhoOf (activeCfg.diversifiers j))))).toReal =
      (1 : ℝ) / 2 ^ 20 := fun s => by
    rw [tsum_congr fun rhoOf => congrArg _ (by rw [hpke s rhoOf, hreal])]
    exact tsum_uniform_const_eq _
  rw [tsum_congr fun s => congrArg _ (hinner s)]
  exact (tsum_uniform_const_eq (α := BitVec 32) ((1 : ℝ) / 2 ^ 20)).le

/-- Probability that at least one of `f 0#2`, `f 1#2` fails predicate `P` for a uniform function
`f : BitVec 2 → α`, expressed symbolically in `Fintype.card α` and the failure count `k`. -/
private theorem uniform_pair_bad_prob {α : Type} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] (k : ℕ)
    (hgood : (Finset.univ.filter P).card = Fintype.card α - k) :
    (∑ f : BitVec 2 → α, ((uniform (BitVec 2 → α)) f).toReal *
      if P (f 0#2) ∧ P (f 1#2) then (0 : ℝ) else 1) =
    1 - (((Fintype.card α - k : ℕ) : ℝ) / (Fintype.card α : ℝ)) ^ 2 := by
  let e : (BitVec 2 → α) ≃ (α × α × α × α) :=
    { toFun := fun f => (f 0#2, f 1#2, f 2#2, f 3#2)
      invFun := fun t d => match d with
        | 0#2 => t.1 | 1#2 => t.2.1 | 2#2 => t.2.2.1 | 3#2 => t.2.2.2
      left_inv := fun f => funext fun d => by fin_cases d <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_all : (Fintype.card (BitVec 2 → α) : ℝ) = (Fintype.card α : ℝ) ^ 4 := by
    rw [Fintype.card_fun, card_bitVec]; norm_cast
  have hs : (∑ a : α, if P a then (1 : ℝ) else 0) = ((Fintype.card α - k : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const_zero,
      add_zero, hgood]
  rw [Finset.sum_congr rfl fun f _ => congrArg (· * _) (uniform_toReal_const f),
    ← Finset.mul_sum,
    Fintype.sum_equiv e (fun f => if P (f 0#2) ∧ P (f 1#2) then (0 : ℝ) else 1)
      (fun t => if P t.1 ∧ P t.2.1 then (0 : ℝ) else 1) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hsub : ∀ a b : α,
      (∑ _c : α, ∑ _d : α, if P a ∧ P b then (0 : ℝ) else 1) =
      (Fintype.card α : ℝ) ^ 2 *
        (1 - (if P a then (1 : ℝ) else 0) * (if P b then (1 : ℝ) else 0)) := fun a b => by
    by_cases ha : P a <;> by_cases hb : P b <;>
      simp only [ha, hb, and_self, and_false, false_and, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, sub_self,
        sub_zero] <;> ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsub a b]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, hs, ← Finset.sum_mul, hs]
  rw [hcard_all]
  field_simp [hcard_pos.ne']

/-- Exact bad-published-key probability for `activeAdmissiblePk`: `2047 / 1048576`
(`= 1 - (1023 / 1024) ^ 2`), strictly positive and bounded above by `1 / 512`. -/
theorem active_badPublishedKeyProb_eq :
    badPublishedKeyProb activeCfg activeAdmissiblePk = (2047 : ℝ) / 1048576 := by
  have hmem : ∀ smp : HonestSample activeTypes 32,
      (∀ j : Fin 2, activeAdmissiblePk (smp.pubKeys activeCfg j).2) ↔
        2 ^ 22 ≤ (smp.rhoOf 0#2).toNat ∧ 2 ^ 22 ≤ (smp.rhoOf 1#2).toNat := fun smp => by
    constructor
    · intro h
      exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩
    · intro ⟨h0, h1⟩ j
      fin_cases j <;> simpa [activeAdmissiblePk, HonestSample.pubKeys, activeCfg, activeAlg]
  have hmap_rho : (honestSampleDist activeCfg).map (fun smp => smp.rhoOf) =
      uniform (BitVec 2 → BitVec 32) := by
    have hmap_const : ∀ {α β : Type} [Fintype α] [Nonempty α] (b : β),
        (uniform α).map (fun _ => b) = PMF.pure b := fun b => by
      ext x; rw [PMF.map_apply, PMF.pure_apply]
      by_cases hx : x = b
      · subst hx; simp only [ite_true]; exact (uniform _).tsum_coe
      · simp [hx]
    unfold honestSampleDist
    simp only [activeCfg, PMF.map_bind, PMF.map_comp, Function.comp_def, hmap_const,
      PMF.bind_pure, PMF.bind_const]
  have havg_rho : badPublishedKeyProb activeCfg activeAdmissiblePk =
      ∑ rhoOf : BitVec 2 → BitVec 32, ((uniform (BitVec 2 → BitVec 32)) rhoOf).toReal *
        (if 2 ^ 22 ≤ (rhoOf 0#2).toNat ∧ 2 ^ 22 ≤ (rhoOf 1#2).toNat then (0 : ℝ) else 1) := by
    let g : (BitVec 2 → BitVec 32) → ℝ := fun rhoOf =>
      if 2 ^ 22 ≤ (rhoOf 0#2).toNat ∧ 2 ^ 22 ≤ (rhoOf 1#2).toNat then (0 : ℝ) else 1
    have hsumm : ∀ b : BitVec 2 → BitVec 32,
        Summable fun smp : HonestSample activeTypes 32 =>
          if smp.rhoOf = b then ((honestSampleDist activeCfg) smp).toReal * g b else 0 :=
      fun b => Summable.of_nonneg_of_le
        (fun smp => by
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (by dsimp only [g]; split_ifs <;> norm_num)
          · exact le_rfl)
        (fun smp => by
          split_ifs
          · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
              (by dsimp only [g]; split_ifs <;> norm_num)
          · exact ENNReal.toReal_nonneg)
        (ENNReal.summable_toReal (by
          rw [(honestSampleDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top))
    unfold badPublishedKeyProb honestSampleAvg
    dsimp only
    have hstep1 : ∀ smp : HonestSample activeTypes 32,
        ((honestSampleDist activeCfg) smp).toReal *
          (@ite ℝ (∀ j : Fin 2, activeAdmissiblePk (smp.pubKeys activeCfg j).2)
            (Classical.propDecidable _) 0 1) =
        ∑ b : BitVec 2 → BitVec 32,
          if smp.rhoOf = b then ((honestSampleDist activeCfg) smp).toReal * g b else 0 :=
      fun smp => by
        rw [show (@ite ℝ (∀ j : Fin 2, activeAdmissiblePk (smp.pubKeys activeCfg j).2)
            (Classical.propDecidable _) 0 1) = g smp.rhoOf from by
          dsimp only [g]
          by_cases h : ∀ j : Fin 2, activeAdmissiblePk (smp.pubKeys activeCfg j).2
          · rw [ite_eq_left h, ite_eq_left ((hmem smp).mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt (hmem smp).mpr h)]]
        rw [Finset.sum_ite_eq Finset.univ smp.rhoOf]; simp
    have hstep1' : (∑' smp, ((honestSampleDist activeCfg) smp).toReal *
          (@ite ℝ (∀ j : Fin 2, activeAdmissiblePk (smp.pubKeys activeCfg j).2)
            (@Nat.decidableForallFin 2 (fun j => activeAdmissiblePk (smp.pubKeys activeCfg j).2)
              fun a => (fun x => Classical.propDecidable (activeAdmissiblePk x))
                (smp.pubKeys activeCfg a).2)
            0 1)) =
        ∑' smp, ∑ b : BitVec 2 → BitVec 32,
          if smp.rhoOf = b then ((honestSampleDist activeCfg) smp).toReal * g b else 0 :=
      tsum_congr fun smp => by convert hstep1 smp
    have hstep2 : (∑' smp, ∑ b : BitVec 2 → BitVec 32,
          if smp.rhoOf = b then ((honestSampleDist activeCfg) smp).toReal * g b else 0) =
        ∑ b : BitVec 2 → BitVec 32, ∑' smp,
          if smp.rhoOf = b then ((honestSampleDist activeCfg) smp).toReal * g b else 0 :=
      Summable.tsum_finsetSum fun b _ => hsumm b
    have hstep3 : (∑ b : BitVec 2 → BitVec 32, ∑' smp,
          if smp.rhoOf = b then ((honestSampleDist activeCfg) smp).toReal * g b else 0) =
        ∑ b : BitVec 2 → BitVec 32,
          (((honestSampleDist activeCfg).map fun smp => smp.rhoOf) b).toReal * g b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (fun smp : HonestSample activeTypes 32 =>
            if smp.rhoOf = b then ((honestSampleDist activeCfg) smp).toReal * g b else 0) =
          fun smp => (if b = smp.rhoOf then (honestSampleDist activeCfg) smp else 0).toReal *
            g b from funext fun smp => by
          by_cases hb : smp.rhoOf = b
          · simp [hb]
          · simp [hb, Ne.symm hb],
        tsum_mul_right, PMF.map_apply,
        ENNReal.tsum_toReal_eq fun smp => by
          split_ifs
          · exact ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
          · exact ENNReal.zero_ne_top]
      exact congrArg (· * g b) (tsum_congr fun smp => by
        by_cases hb : b = smp.rhoOf <;> simp [hb])
    have hstep4 : (∑ b : BitVec 2 → BitVec 32,
          (((honestSampleDist activeCfg).map fun smp => smp.rhoOf) b).toReal * g b) =
        ∑ rhoOf : BitVec 2 → BitVec 32, ((uniform (BitVec 2 → BitVec 32)) rhoOf).toReal *
          (if 2 ^ 22 ≤ (rhoOf 0#2).toNat ∧ 2 ^ 22 ≤ (rhoOf 1#2).toNat then (0 : ℝ) else 1) := by
      rw [hmap_rho]
    exact (hstep1'.trans hstep2).trans (hstep3.trans hstep4)
  rw [havg_rho]
  have hgood : (Finset.univ.filter fun x : BitVec 32 => 2 ^ 22 ≤ x.toNat).card =
      Fintype.card (BitVec 32) - 2 ^ 22 := by
    let p : BitVec 32 → Prop := fun x => 2 ^ 22 ≤ x.toNat
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitVec 32))) (p := p)
    rw [Finset.card_univ] at hc
    have hlt : (Finset.univ.filter fun x : BitVec 32 => ¬ p x).card = 2 ^ 22 := by
      have hcongr : (Finset.univ.filter fun x : BitVec 32 => ¬ p x) =
          Finset.univ.filter fun x : BitVec 32 => x.toNat < 2 ^ 22 :=
        Finset.filter_congr fun _ _ => not_le
      rw [hcongr]
      exact card_bv32_lt_pow (by norm_num)
    rw [hlt] at hc
    exact Nat.eq_sub_of_add_eq hc
  rw [uniform_pair_bad_prob (fun x : BitVec 32 => 2 ^ 22 ≤ x.toNat) (2 ^ 22) hgood, card_bv32]
  norm_num

/-- Seed-averaged unpublished-diversifier spreadness bound for `activeCfg`: `1 / 2 ^ 32`. -/
theorem active_hspreadUnpub : SeedAvgUnpubSpreadBound activeCfg ((1 : ℝ) / 2 ^ 32) := by
  intro s _ msg ct
  have hinner : ∀ rho : BitVec 32,
      (∑ r : BitVec 32,
        if activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0) ≤ 1 := by
    intro rho
    by_cases hex : ∃ r : BitVec 32, activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct
    · rcases hex with ⟨r₀, hr₀⟩
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hne
        simp [show activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg ≠ ct from
          fun h => hne (activeAlg_pkeEncrypt_inj_r s rho msg r r₀ (h.trans hr₀.symm))]
      · simp
    · push Not at hex
      exact (Finset.sum_eq_zero fun r _ => by simp [hex r]).le.trans zero_le_one
  have hsum : (∑ rho : BitVec 32, ∑ r : BitVec 32,
      if activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0) ≤
      (2 ^ 32 : ℝ) := by
    refine (Finset.sum_le_sum fun rho _ => hinner rho).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_bv32]
    norm_num
  have heq : (∑ rho : BitVec 32, ∑ r : BitVec 32,
      @ite ℝ (activeCfg.alg.pkeEncrypt r (activeCfg.alg.derivePk s rho) msg = ct)
        (activeTypes.decEqCt _ _) 1 0) =
    ∑ rho : BitVec 32, ∑ r : BitVec 32,
      if activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  change (∑ rho : BitVec 32, ∑ r : BitVec 32,
      @ite ℝ (activeCfg.alg.pkeEncrypt r (activeCfg.alg.derivePk s rho) msg = ct)
        (activeTypes.decEqCt _ _) 1 0) /
    ((Fintype.card (BitVec 32) : ℝ) * (Fintype.card (BitVec 32) : ℝ)) ≤ (1 : ℝ) / 2 ^ 32
  rw [heq, card_bv32]
  have hle_div : (∑ rho : BitVec 32, ∑ r : BitVec 32,
        if activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0) /
      (((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 32 : ℕ) : ℝ)) ≤
      (2 ^ 32 : ℝ) / (((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 32 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_right hsum (by positivity)
  exact hle_div.trans_eq (by norm_num)

/-- Admissible-key ciphertext spreadness bound for `activeCfg`: `1 / 2 ^ 32`. -/
theorem active_hspread :
    PublishedKeySpreadBound activeCfg activeAdmissiblePk ((1 : ℝ) / 2 ^ 32) := by
  refine ⟨by norm_num, fun s _ rho msg ct _ => ?_⟩
  have hcard_le : (Finset.univ.filter fun r : BitVec 32 =>
      activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct).card ≤ 1 :=
    Finset.card_le_one.mpr fun r₁ h1 r₂ h2 =>
      activeAlg_pkeEncrypt_inj_r s rho msg r₁ r₂
        ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
  change ((Finset.univ.filter fun r : BitVec 32 =>
      activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct).card : ℝ) /
    (Fintype.card (BitVec 32) : ℝ) ≤ (1 : ℝ) / 2 ^ 32
  rw [card_bv32]
  have hc : ((Finset.univ.filter fun r : BitVec 32 =>
      activeAlg.pkeEncrypt r (activeAlg.derivePk s rho) msg = ct).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard_le
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans_eq (by norm_num)

/-- Fresh AEAD forgery acceptance probability bound for `activeCfg`: `1 / 2 ^ 16`. -/
theorem active_hfresh :
    ∀ c : activeTypes.AeadCt, aeadFreshAcceptProb activeCfg.alg c ≤ (1 : ℝ) / 2 ^ 16 := by
  intro ⟨d, p, mac, tw⟩
  unfold aeadFreshAcceptProb
  have hsub : (Finset.univ.filter fun k : BitVec 32 =>
      (activeAlg.aeadDecrypt k (d, p, mac, tw)).isSome) ⊆
      Finset.univ.filter fun k : BitVec 32 => k.extractLsb' 16 16 = mac := by
    intro k hk
    have hs := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [activeAlg] at hs
    split_ifs at hs with h
    · exact h.1.symm
    · simp at hs
  have hc : ((Finset.univ.filter fun k : BitVec 32 =>
      (activeAlg.aeadDecrypt k (d, p, mac, tw)).isSome).card : ℝ) ≤ 2 ^ 16 := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_bv32_high16_eq mac)
  change ((Finset.univ.filter fun k : BitVec 32 =>
      (activeAlg.aeadDecrypt k (d, p, mac, tw)).isSome).card : ℝ) /
    (Fintype.card (BitVec 32) : ℝ) ≤ (1 : ℝ) / 2 ^ 16
  rw [card_bv32]
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans_eq (by norm_num)

/-! ## Exact Game 0 evaluation and mutation sensitivity -/

private theorem active_interactiveProb_eq_aux
    (A : InteractiveXiphosQAdv activeTypes 2 32 1 Unit)
    (pv : PublicView activeTypes 2) (q₀ : DecapQuery activeTypes)
    (hQ : ∀ s, A.queryExtractOf pv ⟨0, by decide⟩ s = q₀)
    (hP : ∀ τ, A.outProjOf pv τ = if τ ⟨0, by decide⟩ = (q₀, .note 1#1) then LinearMap.id else 0)
    (H : MultiTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32))
    (O_dec : DecapQuery activeTypes → U12Outcome (BitVec 1)) :
    interactiveProb (A.toInteractiveQAlg pv) H (fun _ => O_dec) =
      if O_dec q₀ = .note 1#1 then 1 else 0 := by
  unfold interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single (fun _ : Fin 1 => q₀)]
  · have hnorm : ‖branchStateAux (A.toInteractiveQAlg pv) H (fun _ => O_dec) 1 (le_refl 1)
        (fun _ => q₀)‖ ^ 2 = 1 := by
      change ‖runBlockOp H (A.sched ⟨1, by decide⟩)
          (A.blockUnitariesOf pv ⟨1, by decide⟩ _)
          (coordProj {s | A.queryExtractOf pv ⟨0, by decide⟩ s = q₀}
            (runBlockOp H (A.sched ⟨0, by decide⟩)
              (A.blockUnitariesOf pv ⟨0, by decide⟩ Fin.elim0) (A.initStateOf pv)))‖ ^ 2 = 1
      rw [(runBlockOp_isUnitary H _ _ (A.blockUnitariesOf_unitary pv _ _)).norm_sq_eq]
      have hc : coordProj {s | A.queryExtractOf pv ⟨0, by decide⟩ s = q₀}
          (runBlockOp H (A.sched ⟨0, by decide⟩)
            (A.blockUnitariesOf pv ⟨0, by decide⟩ Fin.elim0) (A.initStateOf pv)) =
          runBlockOp H (A.sched ⟨0, by decide⟩)
            (A.blockUnitariesOf pv ⟨0, by decide⟩ Fin.elim0) (A.initStateOf pv) := by
        ext s
        have h0 : A.queryExtractOf pv 0 s = q₀ := hQ s
        change (if A.queryExtractOf pv 0 s = q₀ then _ else 0) = _
        rw [ite_eq_left h0]
      rw [hc, (runBlockOp_isUnitary H _ _ (A.blockUnitariesOf_unitary pv _ _)).norm_sq_eq,
        A.initStateOf_norm pv, one_pow]
    have hτ : (realizeTranscript (le_refl 1) (fun _ => O_dec) (fun _ => q₀)) ⟨0, by decide⟩ =
        (q₀, O_dec q₀) := rfl
    change measProb (A.outProjOf pv (realizeTranscript (le_refl 1) (fun _ => O_dec) (fun _ => q₀)))
      (branchStateAux (A.toInteractiveQAlg pv) H (fun _ => O_dec) 1 (le_refl 1) (fun _ => q₀)) = _
    rw [hP, hτ]
    by_cases ho : O_dec q₀ = .note 1#1
    · rw [ite_eq_left (by simp [ho]), ite_eq_left ho]; simp [measProb, hnorm]
    · rw [ite_eq_right (by simp [ho]), ite_eq_right ho]; simp [measProb]
  · intro qs _ hne
    have hqne : qs ⟨0, by decide⟩ ≠ q₀ := fun heq => hne (funext fun i => by fin_cases i; exact heq)
    have hzero : branchStateAux (A.toInteractiveQAlg pv) H (fun _ => O_dec) 1 (le_refl 1) qs = 0 := by
      change runBlockOp H _ _ (coordProj {s | A.queryExtractOf pv 0 s = qs 0}
        (runBlockOp H (A.sched ⟨0, by decide⟩)
          (A.blockUnitariesOf pv ⟨0, by decide⟩ Fin.elim0) (A.initStateOf pv))) = 0
      have hc : coordProj {s | A.queryExtractOf pv 0 s = qs 0}
          (runBlockOp H (A.sched ⟨0, by decide⟩)
            (A.blockUnitariesOf pv ⟨0, by decide⟩ Fin.elim0) (A.initStateOf pv)) = 0 := by
        ext s
        have h0 : A.queryExtractOf pv 0 s = q₀ := hQ s
        have hne' : q₀ ≠ qs 0 := Ne.symm hqne
        change (if A.queryExtractOf pv 0 s = qs 0 then _ else 0) = 0
        rw [ite_eq_right (by rwa [h0])]
      rw [hc, map_zero]
    simp [measProb, hzero]
  · simp

/-- Exact acceptance probability of `activeAdv` for fixed oracle tables and `O_dec`. -/
theorem activeAdv_interactiveProb_eq (pv : PublicView activeTypes 2)
    (H : MultiTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32))
    (O_dec : DecapQuery activeTypes → U12Outcome (BitVec 1)) :
    interactiveProb (activeAdv.toInteractiveQAlg pv) H (fun _ => O_dec) =
      if O_dec (activeQuery pv) = .note 1#1 then 1 else 0 :=
  active_interactiveProb_eq_aux activeAdv pv (activeQuery pv) (fun _ => rfl) (fun _ => rfl) H O_dec

/-- Mutation sensitivity: querying `pv.challenge` instead of `activeQuery pv` collapses the
Game 0 distinguishing advantage to exactly `0`. -/
theorem activeNoDecapAdv_lhs_eq_zero :
    |probHonestGame0 activeCfg activeNoDecapAdv false -
      probHonestGame0 activeCfg activeNoDecapAdv true| = 0 := by
  have hz : ∀ b : Bool, probHonestGame0 activeCfg activeNoDecapAdv b = 0 := fun b => by
    unfold probHonestGame0 honestSampleAvg
    have hinner : ∀ smp : HonestSample activeTypes 32,
        (∑ fbBits : BitVec 32 → BitVec 32,
          (∑ z : BitVec 32,
            (∑ ms : BitVec 32,
              avgCtPkFo fun hCt hPk hFO =>
                interactiveProb (activeNoDecapAdv.toInteractiveQAlg (honestView activeCfg smp b))
                  (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
                  (fun _ => honestRealDecapOracle activeCfg smp b ms z fbBits hCt hPk hFO)) /
            (Fintype.card (BitVec 32) : ℝ)) /
          (Fintype.card (BitVec 32) : ℝ)) /
        (Fintype.card (BitVec 32 → BitVec 32) : ℝ) = 0 := fun smp => by
      have hp : ∀ fbBits z ms hCt hPk hFO,
          interactiveProb (activeNoDecapAdv.toInteractiveQAlg (honestView activeCfg smp b))
            (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
            (fun _ => honestRealDecapOracle activeCfg smp b ms z fbBits hCt hPk hFO) = 0 := by
        intro fbBits z ms hCt hPk hFO
        rw [active_interactiveProb_eq_aux activeNoDecapAdv _ (smp.challengeQuery activeCfg b)
            (fun _ => rfl) (fun _ => rfl),
          honestRealDecapOracle_eq_honestDecapOracle, honestDecapOracle_challenge]
        simp
      simp_rw [hp, avgCtPkFo, Finset.sum_const_zero, zero_div]
      simp only [Finset.sum_const_zero, zero_div]
    simp_rw [hinner, mul_zero, tsum_zero]
  simp [hz]

/-- On `b = true`, whenever PKE decryption succeeds and the low 16 bits of `k*` lie below `2 ^ 12`,
`honestDecapOracle` on `activeQuery` returns `.note 1#1`. -/
private theorem active_decap_true_eq_note1 (smp : HonestSample activeTypes 32)
    (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
    (hFO : activeTypes.Msg × activeTypes.PkHash → BitVec 32)
    (hdec : ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12)
    (hk : (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12) :
    honestDecapOracle activeCfg smp true hCt hPk hFO
      (activeQuery (honestView activeCfg smp true)) = .note 1#1 := by
  have hne := activeQuery_ne_challenge (honestView activeCfg smp true)
  dsimp only [honestDecapOracle, decapU12Oracle]
  rw [ite_eq_right (by simpa [honestView, activeQuery, HonestSample.challengeQuery] using hne)]
  unfold decapU12With
  have hdecEq : activeCfg.alg.pkeDecrypt smp.secretVec
      (activeQuery (honestView activeCfg smp true)).ctX = smp.mStar := by
    simp only [activeQuery, honestView, HonestSample.challengeQuery, HonestSample.challengeCt,
      HonestSample.challengePk, HonestSample.pubKeys, HonestSample.rStar, activeCfg, Equiv.refl_apply]
    rw [activeAlg_pkeDecrypt_encrypt, ite_eq_right hdec]
  have hcth : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_ct
      (activeQuery (honestView activeCfg smp true)).ctX = smp.challengeCth activeCfg hCt := rfl
  have hss : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_ss
      (smp.mStar, smp.challengeCth activeCfg hCt) = smp.ssStar activeCfg := by
    change smp.programHSs activeCfg hCt (smp.challengeSsKey activeCfg hCt) = smp.ssStarBits
    exact smp.programHSs_self activeCfg hCt
  have hkdf : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_KDF
      (activeCfg.alg.kaAgree activeCfg.ivkC (activeQuery (honestView activeCfg smp true)).epk,
        (activeQuery (honestView activeCfg smp true)).epk,
        smp.ssStar activeCfg) = smp.kStar activeCfg := by
    change smp.programHKdf activeCfg (smp.challengeKdfKey activeCfg) = smp.kStarBits
    exact smp.programHKdf_self activeCfg
  have haead : activeCfg.alg.aeadDecrypt (smp.kStar activeCfg)
      (activeQuery (honestView activeCfg smp true)).aeadCt = some (0#2, 1#1) := by
    simp only [activeQuery, honestView, HonestSample.challengeQuery, HonestSample.challengeAeadCt,
      HonestSample.kStar, HonestQromConfig.challengePt,
      activeCfg, Equiv.refl_apply, activeAlg, activeTweak, hk, Bool.not_false, Bool.not_true,
      ↓reduceIte]
    refine congrArg some (Prod.ext rfl ?_)
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases (smp.kStarBits.extractLsb' 0 1).getLsbD i <;> simp
  have hpk : activeCfg.alg.derivePk smp.secretVec (smp.rhoOf 0#2) = smp.challengePk activeCfg := rfl
  have hrp : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_FO
      (smp.mStar, smp.challengePkh activeCfg hPk) = smp.rStar activeCfg := by
    change smp.programHFO activeCfg hPk hFO (smp.challengeFoKey activeCfg hPk) = smp.rStarBits
    exact smp.programHFO_self activeCfg hPk hFO
  have hctEq : (activeQuery (honestView activeCfg smp true)).ctX =
      activeCfg.alg.pkeEncrypt (smp.rStar activeCfg) (smp.challengePk activeCfg) smp.mStar := rfl
  have hdiv : activeCfg.alg.extractDiv (0#2, 1#1) = 0#2 := rfl
  have hpkh : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_pk
      (smp.challengePk activeCfg) = smp.challengePkh activeCfg hPk := rfl
  simp only [hdecEq, hcth, hss, hkdf]
  rw [haead]
  dsimp only
  rw [hdiv, hpk, hpkh, hrp, hctEq, ite_eq_left rfl]
  rfl

/-- On `b = false`, whenever PKE decryption succeeds, `honestDecapOracle` on `activeQuery` never
returns `.note 1#1`. -/
private theorem active_decap_false_ne_note1 (smp : HonestSample activeTypes 32)
    (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
    (hFO : activeTypes.Msg × activeTypes.PkHash → BitVec 32)
    (hdec : ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12) :
    honestDecapOracle activeCfg smp false hCt hPk hFO
      (activeQuery (honestView activeCfg smp false)) ≠ .note 1#1 := by
  have hne := activeQuery_ne_challenge (honestView activeCfg smp false)
  dsimp only [honestDecapOracle, decapU12Oracle]
  rw [ite_eq_right (by simpa [honestView, activeQuery, HonestSample.challengeQuery] using hne)]
  unfold decapU12With
  have hdecEq : activeCfg.alg.pkeDecrypt smp.secretVec
      (activeQuery (honestView activeCfg smp false)).ctX = smp.mStar := by
    simp only [activeQuery, honestView, HonestSample.challengeQuery, HonestSample.challengeCt,
      HonestSample.challengePk, HonestSample.pubKeys, HonestSample.rStar, activeCfg, Equiv.refl_apply]
    rw [activeAlg_pkeDecrypt_encrypt, ite_eq_right hdec]
  have hcth : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_ct
      (activeQuery (honestView activeCfg smp false)).ctX = smp.challengeCth activeCfg hCt := rfl
  have hss : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_ss
      (smp.mStar, smp.challengeCth activeCfg hCt) = smp.ssStar activeCfg := by
    change smp.programHSs activeCfg hCt (smp.challengeSsKey activeCfg hCt) = smp.ssStarBits
    exact smp.programHSs_self activeCfg hCt
  have hkdf : (activeCfg.codec.toTables (smp.honestGame1Tables activeCfg hCt hPk hFO)) .H_KDF
      (activeCfg.alg.kaAgree activeCfg.ivkC (activeQuery (honestView activeCfg smp false)).epk,
        (activeQuery (honestView activeCfg smp false)).epk,
        smp.ssStar activeCfg) = smp.kStar activeCfg := by
    change smp.programHKdf activeCfg (smp.challengeKdfKey activeCfg) = smp.kStarBits
    exact smp.programHKdf_self activeCfg
  simp only [hdecEq, hcth, hss, hkdf]
  cases ha : activeCfg.alg.aeadDecrypt (smp.kStar activeCfg)
      (activeQuery (honestView activeCfg smp false)).aeadCt with
  | none => simp
  | some pt =>
    have hpt2 : pt.2 = 0#1 := by
      simp only [activeQuery, honestView, HonestSample.challengeQuery, HonestSample.challengeAeadCt,
        HonestSample.kStar, HonestQromConfig.challengePt, Bool.false_eq_true, ↓reduceIte,
        activeCfg, Equiv.refl_apply, activeAlg, activeTweak] at ha
      split_ifs at ha with h
      have hpt := Option.some.inj ha
      rw [← hpt]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [BitVec.getLsbD_xor]
      cases (smp.kStarBits.extractLsb' 0 1).getLsbD 0 <;> simp
    dsimp only; split_ifs
    · simp only [activeCfg, activeAlg, hpt2]; decide
    · simp

/-- Lower bound on `probHonestGame0 activeCfg activeAdv true`: `(1 - 2 ^ (-20)) / 16`. -/
theorem active_probHonestGame0_true_ge :
    (1 - (1 : ℝ) / 2 ^ 20) * ((1 : ℝ) / 16) ≤ probHonestGame0 activeCfg activeAdv true := by
  have hpoint : ∀ smp : HonestSample activeTypes 32,
      (if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
          (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) ≤
        (∑ fbBits : BitVec 32 → BitVec 32,
          (∑ z : BitVec 32,
            (∑ ms : BitVec 32,
              avgCtPkFo fun hCt hPk hFO =>
                interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp true))
                  (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
                  (fun _ => honestRealDecapOracle activeCfg smp true ms z fbBits hCt hPk hFO)) /
            (Fintype.card (BitVec 32) : ℝ)) /
          (Fintype.card (BitVec 32) : ℝ)) /
        (Fintype.card (BitVec 32 → BitVec 32) : ℝ) := fun smp => by
    by_cases hcond : ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
        (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12
    · rw [ite_eq_left hcond]
      have h1 : ∀ fbBits z ms hCt hPk hFO,
          interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp true))
            (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
            (fun _ => honestRealDecapOracle activeCfg smp true ms z fbBits hCt hPk hFO) = 1 := by
        intro fbBits z ms hCt hPk hFO
        rw [activeAdv_interactiveProb_eq, honestRealDecapOracle_eq_honestDecapOracle,
          active_decap_true_eq_note1 smp hCt hPk hFO hcond.1 hcond.2]
        simp
      have havg : ∀ (α : Type) [Fintype α] [Nonempty α],
          (∑ _a : α, (1 : ℝ)) / (Fintype.card α : ℝ) = 1 := fun α _ _ => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      have hct : avgCtPkFo (T := activeTypes) (m := 32) (fun _ _ _ => (1 : ℝ)) = 1 := by
        unfold avgCtPkFo
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [div_eq_one_iff_eq (by positivity)]
        ring
      rw [Finset.sum_congr rfl fun fbBits _ => congrArg (· / _) <|
            Finset.sum_congr rfl fun z _ => congrArg (· / _) <|
            Finset.sum_congr rfl fun ms _ => by
              rw [show (avgCtPkFo fun hCt hPk hFO =>
                interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp true))
                  (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
                  (fun _ => honestRealDecapOracle activeCfg smp true ms z fbBits hCt hPk hFO)) = 1 from
                (by rw [show (fun hCt hPk hFO =>
                  interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp true))
                    (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
                    (fun _ => honestRealDecapOracle activeCfg smp true ms z fbBits hCt hPk hFO)) =
                  fun _ _ _ => (1 : ℝ) from funext fun hCt => funext fun hPk => funext fun hFO =>
                    h1 fbBits z ms hCt hPk hFO]; exact hct)]]
      simp_rw [havg]
      exact le_rfl
    · rw [ite_eq_right hcond]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => by
          unfold avgCtPkFo
          exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (by positivity))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hlhs : honestSampleAvg activeCfg (fun smp =>
      if ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 ∧
          (smp.kStarBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) =
      (1 - (1 : ℝ) / 2 ^ 20) * ((1 : ℝ) / 16) := by
    rw [active_honestSampleAvg_bind (fun _ => by split_ifs <;> norm_num)]
    have hk_sum : ∑ kBits : BitVec 32, ((uniform (BitVec 32)) kBits).toReal *
        (if (kBits.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) = (1 : ℝ) / 16 := by
      rw [Finset.sum_congr rfl fun k _ => by
          rw [uniform_toReal_const, mul_ite, mul_one, mul_zero],
        Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero,
        card_bv32_low16_lt_pow12, card_bv32]
      norm_num
    have hc : ∀ {α : Type} [Fintype α] [Nonempty α] (c : ℝ),
        ∑ a : α, ((uniform α) a).toReal * c = c := fun c => by
      rw [← Finset.sum_mul, sum_uniform_toReal_eq_one, one_mul]
    have hfold : ∀ (s : BitVec 32) (rBits : BitVec 32),
        ∑ _ss : BitVec 32, ((uniform (BitVec 32)) _ss).toReal *
        ∑ kBits : BitVec 32, ((uniform (BitVec 32)) kBits).toReal *
        ∑ _hD : BitVec 32 × BitVec 2 → BitVec 32, ((uniform _) _hD).toReal *
        ∑ _hS : BitVec 32 × BitVec 32 → BitVec 32, ((uniform _) _hS).toReal *
        ∑ _hF : BitVec 32 × BitVec 32 → BitVec 32, ((uniform _) _hF).toReal *
        ∑ _hK : BitVec 1 × BitVec 1 × BitVec 32 → BitVec 32, ((uniform _) _hK).toReal *
          (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 ∧ (kBits.extractLsb' 0 16).toNat < 2 ^ 12
            then (1 : ℝ) else 0) =
        (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) * ((1 : ℝ) / 16) := by
      intro s rBits
      rw [Finset.sum_congr rfl fun ss _ => congrArg _ <|
          Finset.sum_congr rfl fun k _ => congrArg _ (by rw [hc, hc, hc, hc])]
      by_cases hr : ¬ (rBits ^^^ s).toNat < 2 ^ 12
      · rw [ite_eq_left hr, one_mul]
        have hstep1 : ∀ (ss k : BitVec 32),
            ((uniform (BitVec 32)) k).toReal *
              (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 ∧ (k.extractLsb' 0 16).toNat < 2 ^ 12
                then (1 : ℝ) else 0) =
            ((uniform (BitVec 32)) k).toReal *
              (if (k.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) := fun _ k =>
          congrArg _ (if_congr (and_iff_right hr) rfl rfl)
        rw [Finset.sum_congr rfl fun ss _ => congrArg _ <|
            Finset.sum_congr rfl fun k _ => hstep1 ss k]
        rw [Finset.sum_congr rfl fun ss _ => congrArg _ hk_sum]
        exact hc _
      · rw [ite_eq_right hr, zero_mul]
        have : ∀ k : BitVec 32, (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 ∧
            (k.extractLsb' 0 16).toNat < 2 ^ 12 then (1 : ℝ) else 0) = 0 :=
          fun _ => ite_eq_right fun h => hr h.1
        simp_rw [this, mul_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero]
    have hr_sum : ∀ s : BitVec 32,
        ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
          ((if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) * ((1 : ℝ) / 16)) =
        (1 - (1 : ℝ) / 2 ^ 20) * ((1 : ℝ) / 16) := fun s => by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      have hbad : ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
          (if (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) = (1 : ℝ) / 2 ^ 20 := by
        rw [Finset.sum_congr rfl fun r _ => by
            rw [uniform_toReal_const, mul_ite, mul_one, mul_zero],
          Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero,
          card_bv32_xor_lt_pow (by norm_num) s, card_bv32]
        norm_num
      have hgood : ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
          (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) = 1 - (1 : ℝ) / 2 ^ 20 := by
        have htot : ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
            ((if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) +
             (if (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0)) = 1 := by
          have : ∀ rBits : BitVec 32,
              (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) +
              (if (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) = 1 := fun _ => by
            split_ifs <;> norm_num
          simp_rw [this, mul_one, sum_uniform_toReal_eq_one]
        have hadd : ∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
            ((if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0) +
             (if (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0)) =
            (∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
              (if ¬ (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0)) +
            (∑ rBits : BitVec 32, ((uniform (BitVec 32)) rBits).toReal *
              (if (rBits ^^^ s).toNat < 2 ^ 12 then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
        rw [hadd, hbad] at htot
        linarith
      rw [hgood]
    rw [Finset.sum_congr rfl fun s _ => congrArg _ <|
        Finset.sum_congr rfl fun rhoOf _ => congrArg _ <|
        Finset.sum_congr rfl fun mStar _ => congrArg _ <|
        Finset.sum_congr rfl fun rBits _ => congrArg _ (hfold s rBits)]
    rw [Finset.sum_congr rfl fun s _ => congrArg _ <|
        Finset.sum_congr rfl fun rhoOf _ => congrArg _ <|
        Finset.sum_congr rfl fun mStar _ => congrArg _ (hr_sum s)]
    rw [Finset.sum_congr rfl fun s _ => congrArg _ <|
        Finset.sum_congr rfl fun rhoOf _ => congrArg _ (hc _),
      Finset.sum_congr rfl fun s _ => congrArg _ (hc _)]
    exact hc _
  rw [← hlhs]
  unfold probHonestGame0 honestSampleAvg
  refine Summable.tsum_le_tsum (fun smp => mul_le_mul_of_nonneg_left (hpoint smp)
      ENNReal.toReal_nonneg) ?_ ?_
  · exact Summable.of_nonneg_of_le
      (fun smp => mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num))
      (fun smp => mul_le_of_le_one_right ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num))
      (ENNReal.summable_toReal (by rw [(honestSampleDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top))
  · exact Summable.of_nonneg_of_le
      (fun smp => mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
          div_nonneg (Finset.sum_nonneg fun _ _ => by
            unfold avgCtPkFo
            exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (by positivity))
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
      (fun smp => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (avg_le_of_forall_le _ 1 fun _ => avg_le_of_forall_le _ 1 fun _ =>
          avg_le_of_forall_le _ 1 fun _ => (le_abs_self _).trans
            (abs_avgCtPkFo_le _ 1 fun _ _ _ => by
              rw [abs_of_nonneg (interactiveProb_nonneg _ _ _)]
              exact interactiveProb_le_one _ _ _)))
      (ENNReal.summable_toReal (by rw [(honestSampleDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top))

/-- Upper bound on `probHonestGame0 activeCfg activeAdv false`: `1 / 2 ^ 20` (non-zero only on
PKE decryption failure events). -/
theorem active_probHonestGame0_false_le :
    probHonestGame0 activeCfg activeAdv false ≤ (1 : ℝ) / 2 ^ 20 := by
  have hpoint : ∀ smp : HonestSample activeTypes 32,
      (∑ fbBits : BitVec 32 → BitVec 32,
        (∑ z : BitVec 32,
          (∑ ms : BitVec 32,
            avgCtPkFo fun hCt hPk hFO =>
              interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp false))
                (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
                (fun _ => honestRealDecapOracle activeCfg smp false ms z fbBits hCt hPk hFO)) /
          (Fintype.card (BitVec 32) : ℝ)) /
        (Fintype.card (BitVec 32) : ℝ)) /
      (Fintype.card (BitVec 32 → BitVec 32) : ℝ) ≤
      (if activeAlg.pkeDecrypt smp.secretVec (smp.challengeCt activeCfg) ≠ smp.mStar
        then (1 : ℝ) else 0) := fun smp => by
    by_cases hfail : activeAlg.pkeDecrypt smp.secretVec (smp.challengeCt activeCfg) ≠ smp.mStar
    · rw [ite_eq_left hfail]
      exact avg_le_of_forall_le _ 1 fun _ => avg_le_of_forall_le _ 1 fun _ =>
        avg_le_of_forall_le _ 1 fun _ => (le_abs_self _).trans
          (abs_avgCtPkFo_le _ 1 fun _ _ _ => by
            rw [abs_of_nonneg (interactiveProb_nonneg _ _ _)]
            exact interactiveProb_le_one _ _ _)
    · rw [ite_eq_right hfail]
      have hdec : ¬ (smp.rStarBits ^^^ smp.secretVec).toNat < 2 ^ 12 := by
        intro hlt
        apply hfail
        simp only [HonestSample.challengeCt, HonestSample.challengePk, HonestSample.pubKeys,
          HonestSample.rStar, activeCfg, Equiv.refl_apply]
        exact (activeAlg_pkeDecrypt_ne_iff _ _ _ _).mpr hlt
      have h0 : ∀ fbBits z ms hCt hPk hFO,
          interactiveProb (activeAdv.toInteractiveQAlg (honestView activeCfg smp false))
            (smp.honestGame0Tables activeCfg ms z fbBits hCt hPk hFO)
            (fun _ => honestRealDecapOracle activeCfg smp false ms z fbBits hCt hPk hFO) = 0 := by
        intro fbBits z ms hCt hPk hFO
        rw [activeAdv_interactiveProb_eq, honestRealDecapOracle_eq_honestDecapOracle,
          ite_eq_right (active_decap_false_ne_note1 smp hCt hPk hFO hdec)]
      simp_rw [h0, avgCtPkFo, Finset.sum_const_zero, zero_div]
      simp only [Finset.sum_const_zero, zero_div]
      exact le_rfl
  rw [← active_pkeChallengeDfr_eq]
  unfold probHonestGame0 pkeChallengeDfr honestSampleAvg
  refine Summable.tsum_le_tsum (fun smp => mul_le_mul_of_nonneg_left (hpoint smp)
      ENNReal.toReal_nonneg) ?_ ?_
  · exact Summable.of_nonneg_of_le
      (fun smp => mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
          div_nonneg (Finset.sum_nonneg fun _ _ => by
            unfold avgCtPkFo
            exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (by positivity))
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
      (fun smp => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (avg_le_of_forall_le _ 1 fun _ => avg_le_of_forall_le _ 1 fun _ =>
          avg_le_of_forall_le _ 1 fun _ => (le_abs_self _).trans
            (abs_avgCtPkFo_le _ 1 fun _ _ _ => by
              rw [abs_of_nonneg (interactiveProb_nonneg _ _ _)]
              exact interactiveProb_le_one _ _ _)))
      (ENNReal.summable_toReal (by rw [(honestSampleDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top))
  · exact Summable.of_nonneg_of_le
      (fun smp => mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num))
      (fun smp => mul_le_of_le_one_right ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num))
      (ENNReal.summable_toReal (by rw [(honestSampleDist activeCfg).tsum_coe]; exact ENNReal.one_ne_top))

/-- Strictly positive distinguishing advantage of `activeAdv`: exceeds `1 / 32`. -/
theorem active_lhs_gt_one_div_32 :
    (1 : ℝ) / 32 <
      |probHonestGame0 activeCfg activeAdv false - probHonestGame0 activeCfg activeAdv true| := by
  have ht := active_probHonestGame0_true_ge
  have hf := active_probHonestGame0_false_le
  have hd : (1 : ℝ) / 32 < probHonestGame0 activeCfg activeAdv true -
      probHonestGame0 activeCfg activeAdv false := by linarith
  exact hd.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)

/-! ## Exact RHS term bounds (`AEAD`, `Game 3`, `MLWR`, `sampler`, `OW`) -/

/-- `activeAlg`'s AEAD encryption is perfectly IND-CPA hiding on `pt0, pt1` (`advantage = 0`). -/
theorem active_aeadIndCpaAdvantage_eq_zero :
    (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal = 0 := by
  have henc_swap : ∀ (pt0 pt1 : activeTypes.Plaintext) (_ : pt0.1 = pt1.1) (k : BitVec 32),
      activeCfg.alg.aeadEncrypt (k ^^^ (if pt0.2 = pt1.2 then 0#32 else 1#32)) pt1 =
      activeCfg.alg.aeadEncrypt k pt0 := fun pt0 pt1 hd k => by
    by_cases h2 : pt0.2 = pt1.2
    · simp [hd, h2, activeCfg, activeAlg]
    · have hne : pt1.2 = pt0.2 ^^^ 1#1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        have hb : pt0.2.getLsbD 0 ≠ pt1.2.getLsbD 0 := fun he =>
          h2 (BitVec.eq_of_getLsbD_eq fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; exact he)
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_one]
        cases h0 : pt0.2.getLsbD 0 <;> cases h1 : pt1.2.getLsbD 0 <;> simp_all
      have hlo : pt1.2 ^^^ (k ^^^ 1#32).extractLsb' 0 1 = pt0.2 ^^^ k.extractLsb' 0 1 := by
        rw [hne]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', BitVec.getLsbD_one]
        cases pt0.2.getLsbD 0 <;> cases k.getLsbD 0 <;> simp
      have hhi : (k ^^^ 1#32).extractLsb' 16 16 = k.extractLsb' 16 16 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
        have hne16 : (16 + i) ≠ 0 := by omega
        simp [BitVec.getLsbD_one]
      simp [h2, hd, hlo, hhi, activeCfg, activeAlg]
  have hgen : ∀ {State : Type} (B : AeadIndCpaAdversary State activeTypes.Plaintext activeTypes.AeadCt),
      (∀ t ∈ B.choose.support, t.1.1 = t.2.1.1) →
      aeadIndCpaGame ⟨activeCfg.alg.aeadEncrypt⟩ B false =
      aeadIndCpaGame ⟨activeCfg.alg.aeadEncrypt⟩ B true := fun B hpt => by
    ext x
    simp only [aeadIndCpaGame, PMF.bind_apply]
    refine tsum_congr fun ⟨m0, m1, st⟩ => ?_
    by_cases hmem : (m0, m1, st) ∈ B.choose.support
    · congr 1
      have hd : m0.1 = m1.1 := hpt (m0, m1, st) hmem
      let δ : BitVec 32 := if m0.2 = m1.2 then 0#32 else 1#32
      let e : BitVec 32 ≃ BitVec 32 :=
        { toFun := fun k => k ^^^ δ
          invFun := fun k => k ^^^ δ
          left_inv := fun k => by simp [BitVec.xor_assoc]
          right_inv := fun k => by simp [BitVec.xor_assoc] }
      simp only [Bool.false_eq_true, ↓reduceIte, uniform_apply, tsum_fintype]
      rw [Fintype.sum_equiv e _
        (fun k => (Fintype.card (BitVec 32) : ENNReal)⁻¹ *
          B.guess st (activeCfg.alg.aeadEncrypt k m1) x)
        (fun k => by simp only [e, Equiv.coe_fn_mk, δ, henc_swap m0 m1 hd k])]
    · rw [PMF.mem_support_iff, not_not] at hmem; simp [hmem]
  have hsupp : ∀ t ∈ (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt
      activeAdv).choose.support, t.1.1 = t.2.1.1 := by
    intro t ht
    unfold implAeadIndCpaAdv implBind7Tables at ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨_, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    rw [PMF.mem_support_pure_iff] at ht
    rw [ht]; rfl
  simp [aeadIndCpaAdvantage, hgen _ hsupp, pmfDist]

/-- `decompAtDBOpt` leaves the non-database register component unchanged. -/
private theorem decompAtDBOpt_preserves_fst {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (Q : A → Prop) (c : A → Option X) (ψ : QState (A × DB X m))
    (hψ : ∀ q, ψ q ≠ 0 → Q q.1) :
    ∀ q, decompAtDBOpt m c ψ q ≠ 0 → Q q.1 := by
  intro q hq
  by_contra hnq
  apply hq
  change (match c q.1 with
    | none => ψ q
    | some x => ∑ d' : Option (BitVec m),
        stdDecompMat m (q.2 x) d' * ψ (q.1, Function.update q.2 x d')) = 0
  cases c q.1 with
  | none => exact by_contra fun hne => hnq (hψ q hne)
  | some x =>
    refine Finset.sum_eq_zero fun d' _ => ?_
    have hz : ψ (q.1, Function.update q.2 x d') = 0 :=
      by_contra fun hne => hnq (hψ (q.1, Function.update q.2 x d') hne)
    simp [hz]

/-- `decompOptList` leaves the non-database register component unchanged. -/
private theorem decompOptList_preserves_fst {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (m : ℕ) (Q : A → Prop) : ∀ (cs : List (A → Option X)) (ψ : QState (A × DB X m)),
    (∀ q, ψ q ≠ 0 → Q q.1) → ∀ q, decompOptList m cs ψ q ≠ 0 → Q q.1
  | [], _, hψ => hψ
  | c :: cs, ψ, hψ => decompAtDBOpt_preserves_fst m Q c _
      (decompOptList_preserves_fst m Q cs ψ hψ)

/-- `decompPubOp` leaves every predicate on `(reg, w, rc)` invariant. -/
private theorem decompPubOp_preserves_statePred
    (Q : MixedLivePurifiedReg (xiphosQDom activeTypes) (fun _ => 32) Unit
      (DecapQuery activeTypes) (U12Outcome (BitVec 1)) 1 → Prop)
    (pubKeys : Fin 2 → activeTypes.Pk) (hPk : activeTypes.Pk → BitVec 32)
    (skip? : Option (activeTypes.Msg × activeTypes.PkHash))
    (ψ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (hψ : ∀ t, ψ t ≠ 0 → Q t.2.2.1) :
    ∀ t, decompPubOp activeCfg pubKeys hPk skip? ψ t ≠ 0 → Q t.2.2.1 := by
  intro t ht
  exact decompOptList_preserves_fst 32 (fun a => Q a.2.2) (pubCoordList activeCfg pubKeys hPk skip?)
    (WithLp.toLp 2 fun q => ψ (q.1.1, q.1.2.1, q.1.2.2, q.2))
    (fun q hq => hψ _ hq) ((t.1, t.2.1, t.2.2.1), t.2.2.2) ht

/-- Any `mixedOracleStep2` step preserves any predicate depending solely on the classical decap
record register `rc`. -/
private theorem active_mixedOracleStep2_preserves_rc
    (P : (Fin 1 → Option (DecapQuery activeTypes × U12Outcome (BitVec 1))) → Prop)
    (xStar : activeTypes.Msg × activeTypes.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO)
    (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct)
    (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
    (hSs : LiveSsTbl activeTypes 32) (hQ : activeTypes.Ct → BitVec 32)
    (j : XiphosOracleId)
    (ψ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (hψ : ∀ t, ψ t ≠ 0 → P t.2.2.1.2) :
    ∀ t, mixedOracleStep2 xStar H_rest (compO 32)
      (implCompHssStepOpt activeCfg pubKeys hPk none
        (ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none))
      j ψ t ≠ 0 → P t.2.2.1.2 := by
  have hcompO : ∀ (φ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)),
      (∀ t, φ t ≠ 0 → P t.2.2.1.2) → ∀ t, compO 32 φ t ≠ 0 → P t.2.2.1.2 := by
    intro φ hφ t ht
    by_contra hnp
    apply ht
    change compOLocal 32 (WithLp.toLp 2 fun p : BitVec 32 × Option (BitVec 32) =>
      φ (t.1, p.1, t.2.2.1, Function.update t.2.2.2 t.1 p.2)) (t.2.1, t.2.2.2 t.1) = 0
    have hz : (WithLp.toLp 2 fun p : BitVec 32 × Option (BitVec 32) =>
        φ (t.1, p.1, t.2.2.1, Function.update t.2.2.2 t.1 p.2)) = 0 := by
      ext p; by_contra hne
      exact hnp (hφ (t.1, p.1, t.2.2.1, Function.update t.2.2.2 t.1 p.2) hne)
    rw [hz, map_zero]; rfl
  unfold mixedOracleStep2
  have hstd_hss : ∀ (φ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)),
      (∀ t, φ t ≠ 0 → P t.2.2.1.2) →
      ∀ t, stdHssXorOpOpt (ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none) φ t ≠ 0 →
      P t.2.2.1.2 := fun φ hφ t ht =>
    hφ (t.1, t.2.1, ((Function.update t.2.2.1.1.1 .H_ss
      ((t.2.2.1.1.1 .H_ss).1, (t.2.2.1.1.1 .H_ss).2 ^^^
        ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none t.2.2.2 (t.2.2.1.1.1 .H_ss).1),
      t.2.2.1.1.2), t.2.2.1.2), t.2.2.2) ht
  by_cases hj : j = .H_FO
  · rw [dite_eq_left hj]
    intro t ht
    have h1 := hcompO _ (fun u hu => hψ
      (swapVal xStar (u.2.2.1.1.1 .H_FO).1 u.1, (u.2.2.1.1.1 .H_FO).2,
        ((Function.update u.2.2.1.1.1 .H_FO ((u.2.2.1.1.1 .H_FO).1, u.2.1), u.2.2.1.1.2),
          u.2.2.1.2), u.2.2.2) hu)
      (swapVal xStar (t.2.2.1.1.1 .H_FO).1 t.1, (t.2.2.1.1.1 .H_FO).2,
        ((Function.update t.2.2.1.1.1 .H_FO ((t.2.2.1.1.1 .H_FO).1, t.2.1), t.2.2.1.1.2),
          t.2.2.1.2), t.2.2.2) ht
    exact h1
  · rw [dite_eq_right hj]
    by_cases hs : j = .H_ss
    · rw [ite_eq_left hs]
      intro t ht
      exact decompPubOp_preserves_statePred (fun s => P s.2) pubKeys hPk none _
        (hstd_hss _ (decompPubOp_preserves_statePred (fun s => P s.2) pubKeys hPk none ψ hψ)) t ht
    · rw [ite_eq_right hs]
      intro t ht
      exact hψ (t.1, t.2.1, ((Function.update t.2.2.1.1.1 j
        ((t.2.2.1.1.1 j).1, (t.2.2.1.1.1 j).2 ^^^ H_rest ⟨j, hj⟩ (t.2.2.1.1.1 j).1),
        t.2.2.1.1.2), t.2.2.1.2), t.2.2.2) ht

/-- Every nonzero basis amplitude in `mixedInitState` of `activeAdv` has register `activeZeroReg.1`
and empty decap record `fun _ => none`. -/
private theorem mixedInitState_activeAdv_supp (pv : PublicView activeTypes 2)
    (a0 : activeTypes.Msg × activeTypes.PkHash)
    (u : ImplBasis (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (hu : mixedInitState (activeAdv.toInteractiveQAlg pv) .H_FO a0 u ≠ 0) :
    u.2.2.1.1.1 = activeZeroReg.1 ∧ u.2.2.1.2 = fun _ => none := by
  classical
  have hpur : mixedPurifiedInit (activeAdv.toInteractiveQAlg pv) u.2.2.1 ≠ 0 := by
    intro h0
    apply hu
    change (if u.1 = a0 ∧ u.2.1 = 0#32 then
        mixedPurifiedInit (activeAdv.toInteractiveQAlg pv) u.2.2.1 else 0) *
      (QState.basis (emptyDB (xiphosQDom activeTypes .H_FO) 32)) u.2.2.2 = 0
    simp [h0]
  have heq : u.2.2.1 = (activeZeroReg, fun _ => none) := by
    by_contra hne
    apply hpur
    unfold mixedPurifiedInit at *
    have h1 : u.2.2.1.1 ≠ activeZeroReg ∨ u.2.2.1.2 ≠ fun _ => none := by
      by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
    rcases h1 with hreg | hrc
    · change (if u.2.2.1.2 = fun _ => none then (QState.basis activeZeroReg) u.2.2.1.1 else 0) = 0
      split_ifs
      · simp [QState.basis, EuclideanSpace.single, hreg]
      · rfl
    · change (if u.2.2.1.2 = fun _ => none then (QState.basis activeZeroReg) u.2.2.1.1 else 0) = 0
      simp [hrc]
  exact ⟨congrArg (fun p => p.1.1) heq, congrArg Prod.snd heq⟩

/-- Every block control operator of `activeAdv` is the identity. -/
private theorem active_ctrlBlock_eq_id (pv : PublicView activeTypes 2)
    (r : Fin 2) (k : Fin (((activeAdv.toInteractiveQAlg pv).sched r).length + 1)) :
    (liftAdvOp (m := 32) (liftRight2 (mixedCtrlBlockUnitary
      (activeAdv.toInteractiveQAlg pv) r k)) :
        IOp (T := activeTypes) (m := 32) (qD := 1) (W := Unit)) = LinearMap.id := by
  refine LinearMap.ext fun ψ => ?_
  ext t
  simp only [liftAdvOp, liftRight2, mixedCtrlBlockUnitary, ctrlFiberOp,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  cases readMixedPrefix? (Nat.le_of_lt_succ r.isLt) t.2.2.1.2 <;> rfl

/-- For `activeAdv`, `mixedBlockOpAux2` preserves any predicate depending solely on the classical
decap record `rc`. -/
private theorem active_mixedBlockOpAux2_preserves_rc
    (P : (Fin 1 → Option (DecapQuery activeTypes × U12Outcome (BitVec 1))) → Prop)
    (pv : PublicView activeTypes 2) (xStar : activeTypes.Msg × activeTypes.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO)
    (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct)
    (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
    (hSs : LiveSsTbl activeTypes 32) (hQ : activeTypes.Ct → BitVec 32)
    (r : Fin 2) :
    ∀ (n : ℕ) (hn : n ≤ ((activeAdv.toInteractiveQAlg pv).sched r).length)
      (ψ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)),
      (∀ t, ψ t ≠ 0 → P t.2.2.1.2) →
      ∀ t, mixedBlockOpAux2 activeAdv pv xStar H_rest (compO 32)
        (implCompHssStepOpt activeCfg pubKeys hPk none
          (ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none))
        r n hn ψ t ≠ 0 → P t.2.2.1.2
  | 0, _, ψ, hψ, t, ht => by
    change liftAdvOp (m := 32) (liftRight2 (mixedCtrlBlockUnitary
      (activeAdv.toInteractiveQAlg pv) r ⟨0, Nat.zero_lt_succ _⟩)) ψ t ≠ 0 at ht
    rw [active_ctrlBlock_eq_id] at ht; exact hψ t ht
  | n + 1, hn, ψ, hψ, t, ht => by
    change liftAdvOp (m := 32) (liftRight2 (mixedCtrlBlockUnitary
      (activeAdv.toInteractiveQAlg pv) r ⟨n + 1, Nat.lt_succ_of_le hn⟩)) _ t ≠ 0 at ht
    rw [active_ctrlBlock_eq_id] at ht
    exact active_mixedOracleStep2_preserves_rc P xStar H_rest pubKeys ctStar hCt hPk hSs hQ
      _ _ (active_mixedBlockOpAux2_preserves_rc P pv xStar H_rest pubKeys ctStar hCt hPk hSs hQ
        r n (Nat.le_of_succ_le hn) ψ hψ) t ht

private theorem active_ms0_eq (pv : PublicView activeTypes 2)
    (xStar : activeTypes.Msg × activeTypes.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO)
    (foOp hssOp : IOp (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (recOp : Fin 1 → IOp (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (init : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)) :
    mixedStateAtAux2 activeAdv pv xStar H_rest foOp hssOp recOp init 0 (Nat.zero_le 1) =
    mixedBlockOpAux2 activeAdv pv xStar H_rest foOp hssOp ⟨0, Nat.zero_lt_succ 1⟩
      ((activeAdv.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ 1⟩).length (le_refl _) init := rfl

private theorem active_ms1_eq (pv : PublicView activeTypes 2)
    (xStar : activeTypes.Msg × activeTypes.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO)
    (foOp hssOp : IOp (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (recOp : Fin 1 → IOp (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (init : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)) :
    mixedStateAtAux2 activeAdv pv xStar H_rest foOp hssOp recOp init 1 (le_refl 1) =
    mixedBlockOpAux2 activeAdv pv xStar H_rest foOp hssOp ⟨1, by decide⟩
      ((activeAdv.toInteractiveQAlg pv).sched ⟨1, by decide⟩).length (le_refl _)
      (recOp ⟨0, by decide⟩
        (mixedStateAtAux2 activeAdv pv xStar H_rest foOp hssOp recOp init 0 (Nat.zero_le 1))) := rfl

/-- Applying `implRecUnitary` for `activeAdv` at slot `0` maps support from `rc 0 = none` to
`rc 0 = some (activeQuery pv, .botStage1)`. -/
private theorem active_implRecUnitary_supp_rc
    (pv : PublicView activeTypes 2)
    (resp : DecapQuery activeTypes → DB (activeTypes.Msg × activeTypes.PkHash) 32 →
      U12Outcome (BitVec 1))
    (hr : ∀ D, resp (activeQuery pv) D = .botStage1)
    (ψ0 : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (h0 : ∀ t, ψ0 t ≠ 0 → t.2.2.1.2 ⟨0, by decide⟩ = none) :
    ∀ t, implRecUnitary activeAdv pv resp ⟨0, by decide⟩ ψ0 t ≠ 0 →
      t.2.2.1.2 ⟨0, by decide⟩ = some (activeQuery pv, .botStage1) := by
  intro t ht
  have hq : (activeAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ t.2.2.1.1 =
      activeQuery pv := rfl
  have hback : ψ0 (t.1, t.2.1, (t.2.2.1.1, Function.update t.2.2.1.2 ⟨0, by decide⟩
      (swapVal none (some (activeQuery pv, .botStage1)) (t.2.2.1.2 ⟨0, by decide⟩))),
      t.2.2.2) ≠ 0 := by
    have ht' : ψ0.ofLp (t.1, t.2.1, (t.2.2.1.1, Function.update t.2.2.1.2 ⟨0, by decide⟩
        (swapVal none (some ((activeAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ t.2.2.1.1,
          resp ((activeAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ t.2.2.1.1) t.2.2.2))
          (t.2.2.1.2 ⟨0, by decide⟩))),
        t.2.2.2) ≠ 0 := ht
    rw [hq, hr t.2.2.2] at ht'
    exact ht'
  have hpre : Equiv.swap none (some (activeQuery pv, .botStage1)) (t.2.2.1.2 ⟨0, by decide⟩) =
      none := by
    have := h0 _ hback; dsimp only at this; rwa [Function.update_self] at this
  have h := congrArg (Equiv.swap none (some (activeQuery pv, .botStage1))) hpre
  simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using h

/-- Abstract 1-round support lemma for `mixedStateAtAux2` on `activeAdv`, keeping `H_rest`,
`resp`, and `init` opaque so `isDefEq` never unfolds `implOtherTablesRaw` or `mixedInitState`. -/
private theorem active_mixedStateAtAux2_supp_rc
    (pv : PublicView activeTypes 2) (xStar : activeTypes.Msg × activeTypes.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO)
    (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct)
    (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
    (hSs : LiveSsTbl activeTypes 32) (hQ : activeTypes.Ct → BitVec 32)
    (resp : DecapQuery activeTypes → DB (activeTypes.Msg × activeTypes.PkHash) 32 →
      U12Outcome (BitVec 1))
    (hr : ∀ D, resp (activeQuery pv) D = .botStage1)
    (init : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (hinit : ∀ u, init u ≠ 0 → u.2.2.1.2 ⟨0, by decide⟩ = none) :
    ∀ t, mixedStateAtAux2 activeAdv pv xStar H_rest (compO 32)
      (implCompHssStepOpt activeCfg pubKeys hPk none
        (ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none))
      (implRecUnitary activeAdv pv resp) init 1 (le_refl 1) t ≠ 0 →
      t.2.2.1.2 ⟨0, by decide⟩ = some (activeQuery pv, .botStage1) := by
  rw [active_ms1_eq]
  apply active_mixedBlockOpAux2_preserves_rc
    (P := fun rc => rc ⟨0, by decide⟩ = some (activeQuery pv, .botStage1))
  apply active_implRecUnitary_supp_rc pv resp hr
  rw [active_ms0_eq]
  apply active_mixedBlockOpAux2_preserves_rc (P := fun rc => rc ⟨0, by decide⟩ = none)
  exact hinit

/-- Generic unfolding equation for `implG3StateRaw` at `qD = 1` (avoids unfolding concrete
`activeTypes`/`activeCfg` inside `isDefEq`). -/
private theorem active_implG3StateRaw_eq
    {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m 1 W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m) :
    implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ =
      mixedStateAtAux2 A ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
        (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf) (compO m)
        (implCompHssStepOpt cfg pubKeys hPk none
          (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
        (implRecUnitary A ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
          (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf))
        (mixedInitState
          (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩)
          .H_FO (dummyAnchor cfg)) 1 (le_refl 1) := rfl

/-- Generic preservation lemma for `mixedBlockOpAux2` with opaque `T`, `A`, `foOp`, `hssOp`,
and `H_rest`. -/
private theorem gen_mixedBlockOpAux2_preserves_rc
    {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
    (A : InteractiveXiphosQAdv T M m qD W)
    (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (hctrl : ∀ (r : Fin (qD + 1)) (k : Fin (((A.toInteractiveQAlg pv).sched r).length + 1)),
      (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r k)) :
        IOp (T := T) (m := m) (qD := qD) (W := W)) = LinearMap.id)
    (hstep : ∀ (j : XiphosOracleId) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      (∀ t, ψ t ≠ 0 → P t.2.2.1.2) →
      ∀ t, mixedOracleStep2 xStar H_rest foOp hssOp j ψ t ≠ 0 → P t.2.2.1.2)
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length)
      (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      (∀ t, ψ t ≠ 0 → P t.2.2.1.2) →
      ∀ t, mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn ψ t ≠ 0 → P t.2.2.1.2
  | 0, _, ψ, hψ, t, ht => by
    change liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary
      (A.toInteractiveQAlg pv) r ⟨0, Nat.zero_lt_succ _⟩)) ψ t ≠ 0 at ht
    rw [hctrl] at ht; exact hψ t ht
  | n + 1, hn, ψ, hψ, t, ht => by
    change liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary
      (A.toInteractiveQAlg pv) r ⟨n + 1, Nat.lt_succ_of_le hn⟩)) _ t ≠ 0 at ht
    rw [hctrl] at ht
    exact hstep _ _ (gen_mixedBlockOpAux2_preserves_rc A P pv xStar H_rest foOp hssOp
      hctrl hstep r n (Nat.le_of_succ_le hn) ψ hψ) t ht

/-- Generic `qD = 1` support theorem for `implG3StateRaw` (never unfolds concrete `activeTypes`,
`activeCfg`, or `activeAdv`). -/
private theorem gen_implG3_supp_rc
    {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m 1 W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (q : DecapQuery T) (o : U12Outcome T.Note)
    (hctrl : ∀ (r : Fin 2)
      (k : Fin (((A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC,
        ⟨cfg.epkStar, cStar, ctStar⟩⟩).sched r).length + 1)),
      (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary
        (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC,
          ⟨cfg.epkStar, cStar, ctStar⟩⟩) r k)) :
        IOp (T := T) (m := m) (qD := 1) (W := W)) = LinearMap.id)
    (hstep : ∀ (P : (Fin 1 → Option (DecapQuery T × U12Outcome T.Note)) → Prop)
      (j : XiphosOracleId) (ψ : ISt (T := T) (m := m) (qD := 1) (W := W)),
      (∀ t, ψ t ≠ 0 → P t.2.2.1.2) →
      ∀ t, mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
        (compO m) (implCompHssStepOpt cfg pubKeys hPk none
          (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) j ψ t ≠ 0 → P t.2.2.1.2)
    (hinit : ∀ u : ImplBasis (T := T) (m := m) (qD := 1) (W := W),
      mixedInitState (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC,
        ⟨cfg.epkStar, cStar, ctStar⟩⟩) .H_FO (dummyAnchor cfg) u ≠ 0 →
      u.2.2.1.2 ⟨0, Nat.zero_lt_one⟩ = none)
    (hq : ∀ s, (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC,
        ⟨cfg.epkStar, cStar, ctStar⟩⟩).queryExtract ⟨0, Nat.zero_lt_one⟩ s = q)
    (hr : ∀ D, decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf q D = o) :
    ∀ t, implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ t ≠ 0 →
      t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩ = some (q, o) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
  rw [active_implG3StateRaw_eq]
  change ∀ t, mixedBlockOpAux2 A pv (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (compO m) (implCompHssStepOpt cfg pubKeys hPk none
      (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    ⟨1, by decide⟩ ((A.toInteractiveQAlg pv).sched ⟨1, by decide⟩).length (le_refl _)
    (implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf)
      ⟨0, Nat.zero_lt_one⟩
      (mixedBlockOpAux2 A pv (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
        (compO m) (implCompHssStepOpt cfg pubKeys hPk none
          (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
        ⟨0, by decide⟩ ((A.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length (le_refl _)
        (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)))) t ≠ 0 →
    t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩ = some (q, o)
  apply gen_mixedBlockOpAux2_preserves_rc A (fun rc => rc ⟨0, Nat.zero_lt_one⟩ = some (q, o))
    pv (dummyAnchor cfg) _ _ _ hctrl (hstep (fun rc => rc ⟨0, Nat.zero_lt_one⟩ = some (q, o)))
  intro t ht
  have hback : (mixedBlockOpAux2 A pv (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
      (compO m) (implCompHssStepOpt cfg pubKeys hPk none
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
      ⟨0, by decide⟩ ((A.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length (le_refl _)
      (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)))
      (t.1, t.2.1, (t.2.2.1.1, Function.update t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩
        (Equiv.swap none (some (q, o)) (t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩))), t.2.2.2) ≠ 0 := by
    have ht' : (mixedBlockOpAux2 A pv (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
        (compO m) (implCompHssStepOpt cfg pubKeys hPk none
          (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
        ⟨0, by decide⟩ ((A.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length (le_refl _)
        (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))).ofLp
        (t.1, t.2.1, (t.2.2.1.1, Function.update t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩
          (swapVal none (some ((A.toInteractiveQAlg pv).queryExtract ⟨0, Nat.zero_lt_one⟩ t.2.2.1.1,
            decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf
              ((A.toInteractiveQAlg pv).queryExtract ⟨0, Nat.zero_lt_one⟩ t.2.2.1.1) t.2.2.2))
            (t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩))), t.2.2.2) ≠ 0 := ht
    rw [hq t.2.2.1.1, hr t.2.2.2] at ht'
    exact ht'
  have hpre0 : (mixedBlockOpAux2 A pv (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
      (compO m) (implCompHssStepOpt cfg pubKeys hPk none
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
      ⟨0, by decide⟩ ((A.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length (le_refl _)
      (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)))
      (t.1, t.2.1, (t.2.2.1.1, Function.update t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩
        (Equiv.swap none (some (q, o)) (t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩))), t.2.2.2) ≠ 0 →
      Equiv.swap none (some (q, o)) (t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩) = none := by
    intro hb
    have := gen_mixedBlockOpAux2_preserves_rc A (fun rc => rc ⟨0, Nat.zero_lt_one⟩ = none)
      pv (dummyAnchor cfg) _ _ _ hctrl (hstep (fun rc => rc ⟨0, Nat.zero_lt_one⟩ = none))
      ⟨0, by decide⟩ ((A.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length (le_refl _)
      _ hinit _ hb
    dsimp only at this
    rwa [Function.update_self] at this
  have hsw := congrArg (Equiv.swap none (some (q, o))) (hpre0 hback)
  simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using hsw

/-- On `activeAdv`, every basis state in the support of `implG3StateRaw` records exactly
`some (activeQuery pv, .botStage1)` in slot `0`. -/
private theorem active_implG3_supp_rc
    (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct) (cStar : activeTypes.AeadCt)
    (hDiv : LiveDivTbl activeTypes 32) (hCt : activeTypes.Ct → BitVec 32)
    (hSs : LiveSsTbl activeTypes 32) (hFb : LiveFbTbl activeTypes 32)
    (hPk : activeTypes.Pk → BitVec 32) (hKdf : LiveKdfTbl activeTypes 32)
    (hQ : activeTypes.Ct → BitVec 32) :
    let qStar : DecapQuery activeTypes := ⟨activeCfg.epkStar, cStar, ctStar⟩
    let pv : PublicView activeTypes 2 := ⟨activeCfg.diversifiers, pubKeys, activeCfg.ivkC, qStar⟩
    ∀ t, implG3StateRaw activeCfg activeAdv pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ t ≠ 0 →
      t.2.2.1.2 ⟨0, by decide⟩ = some (activeQuery pv, .botStage1) := by
  intro qStar pv
  exact gen_implG3_supp_rc activeCfg activeAdv pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ
    (activeQuery pv) .botStage1
    (active_ctrlBlock_eq_id pv)
    (fun P j ψ hψ t ht => active_mixedOracleStep2_preserves_rc P (dummyAnchor activeCfg)
      (implOtherTablesRaw hDiv hCt hFb hPk hKdf) pubKeys ctStar hCt hPk hSs hQ j ψ hψ t ht)
    (fun u hu => congrFun (mixedInitState_activeAdv_supp pv (dummyAnchor activeCfg) u hu).2 _)
    (fun _ => rfl)
    (fun D => by simp [decapRespG3, activeQuery, pv, qStar])

/-- Every state in `implG3StateRaw` on `activeAdv` has zero probability of passing
`implCompOutProj`, because `decapRespG3` returns `.botStage1` on `activeQuery pv`. -/
private theorem active_implG3_measProb_eq_zero
    (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct) (cStar : activeTypes.AeadCt)
    (hDiv : LiveDivTbl activeTypes 32) (hCt : activeTypes.Ct → BitVec 32)
    (hSs : LiveSsTbl activeTypes 32) (hFb : LiveFbTbl activeTypes 32)
    (hPk : activeTypes.Pk → BitVec 32) (hKdf : LiveKdfTbl activeTypes 32)
    (hQ : activeTypes.Ct → BitVec 32) :
    let qStar : DecapQuery activeTypes := ⟨activeCfg.epkStar, cStar, ctStar⟩
    let pv : PublicView activeTypes 2 := ⟨activeCfg.diversifiers, pubKeys, activeCfg.ivkC, qStar⟩
    measProb (implCompOutProj activeAdv pv)
      (implG3StateRaw activeCfg activeAdv pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) = 0 := by
  intro qStar pv
  have hzero : implCompOutProj activeAdv pv
      (implG3StateRaw activeCfg activeAdv pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) = 0 := by
    ext t
    dsimp only [implCompOutProj, liftAdvOp, liftRight2, mixedPurifiedOutProj, ctrlFiberOp]
    by_cases hex : ∃ s, implG3StateRaw activeCfg activeAdv pubKeys ctStar cStar
        hDiv hCt hSs hFb hPk hKdf hQ (t.1, t.2.1, (s, t.2.2.1.2), t.2.2.2) ≠ 0
    · rcases hex with ⟨s₀, hs₀⟩
      have hrc := active_implG3_supp_rc pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ
        (t.1, t.2.1, (s₀, t.2.2.1.2), t.2.2.2) hs₀
      have hread : readMixedPrefix? (le_refl 1) t.2.2.1.2 =
          some (fun _ => (activeQuery pv, .botStage1)) := by
        have h0 : t.2.2.1.2 0 = some (activeQuery pv, .botStage1) := hrc
        have hsome : ∀ k : Fin 1, (t.2.2.1.2 ((fun i => i) k)).isSome = true := fun k => by
          fin_cases k; change (t.2.2.1.2 0).isSome = true; rw [h0]; rfl
        unfold readMixedPrefix?
        rw [dite_eq_left hsome]
        refine congrArg some (funext fun k => ?_)
        fin_cases k; change (t.2.2.1.2 0).get _ = _; simp [h0]
      simp [hread, activeAdv, InteractiveXiphosQAdv.toInteractiveQAlg]
    · push Not at hex
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hz : (WithLp.toLp 2 fun s => implG3StateRaw activeCfg activeAdv pubKeys ctStar cStar
          hDiv hCt hSs hFb hPk hKdf hQ (t.1, t.2.1, (s, t.2.2.1.2), t.2.2.2)) = 0 := by
        ext s; exact hex s
      rw [hz, map_zero]; rfl
  simp [measProb, hzero]

/-- `implSampleRun` on `activeAdv` always returns `PMF.pure false`. -/
private theorem active_implSampleRun_eq_pure_false (b : Bool)
    (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct) (cStar : activeTypes.AeadCt) :
    implSampleRun activeCfg activeAdv b pubKeys ctStar cStar = PMF.pure false := by
  unfold implSampleRun implBind7Tables
  trans ((uniform (LiveDivTbl activeTypes 32)).bind fun _ =>
    (uniform (activeTypes.Ct → BitVec 32)).bind fun _ =>
    (uniform (LiveSsTbl activeTypes 32)).bind fun _ =>
    (uniform (LiveFbTbl activeTypes 32)).bind fun _ =>
    (uniform (activeTypes.Pk → BitVec 32)).bind fun _ =>
    (uniform (LiveKdfTbl activeTypes 32)).bind fun _ =>
    (uniform (activeTypes.Ct → BitVec 32)).bind fun _ => PMF.pure false)
  · refine congrArg (PMF.bind _) (funext fun hDiv =>
      congrArg (PMF.bind _) (funext fun hCt =>
      congrArg (PMF.bind _) (funext fun hSs =>
      congrArg (PMF.bind _) (funext fun hFb =>
      congrArg (PMF.bind _) (funext fun hPk =>
      congrArg (PMF.bind _) (funext fun hKdf =>
      congrArg (PMF.bind _) (funext fun hQ => ?_)))))))
    ext x
    have hp0 : (if pkHashNoCollPub activeCfg pubKeys hPk then
        measProb (implCompOutProj activeAdv ⟨activeCfg.diversifiers, pubKeys, activeCfg.ivkC,
            ⟨activeCfg.epkStar, cStar, ctStar⟩⟩)
          (implG3StateRaw activeCfg activeAdv pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
        else 0) = 0 := by
      split_ifs
      · exact active_implG3_measProb_eq_zero pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ
      · rfl
    cases x <;> simp [bernoulliPMF, hp0] <;> rfl
  · simp only [PMF.bind_const]

/-- `samplerDistAdvantage` vanishes identically for `activeBridge` (`genSecret = id`). -/
theorem active_sampler_adv_eq_zero (b : Bool) :
    (samplerDistAdvantage activeBridge.genSecret activeBridge.pke.encSecretDist
      (implGame3GenSecretDist activeCfg activeBridge.pke activeBridge.genMat
        activeBridge.encodePk activeBridge.encodeCt activeAdv b)).toReal = 0 := by
  simp [samplerDistAdvantage, activeBridge, PMF.map_id, pmfDist]

/-- Key-replacement `M`-block MLWR advantage vanishes for `activeAdv` (Game 3 always outputs
`false`). -/
theorem active_mlwrKeys_adv_eq_zero (b : Bool) :
    (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).keyCfg 2
      (implGame34KeysDist activeCfg activeBridge.pke activeBridge.genMat
        activeBridge.encodePk activeBridge.encodeCt activeAdv b)).toReal = 0 := by
  have hrun : ∀ inst, (implGame34KeysDist activeCfg activeBridge.pke activeBridge.genMat
      activeBridge.encodePk activeBridge.encodeCt activeAdv b).run inst = PMF.pure false := by
    intro inst
    simp [implGame34KeysDist, active_implSampleRun_eq_pure_false, PMF.bind_const]
  simp [mlwrAdvantage, hrun, pmfDist]

/-- Ciphertext-replacement `1`-block MLWR advantage vanishes for `activeAdv` (Game 3 always
outputs `false`). -/
theorem active_mlwrCt_adv_eq_zero (b : Bool) :
    (mlwrAdvantage (activeBridge.pke.ofSeeded activeBridge.genMat).encMlwrConfig 1
      (implGame34CtDist activeCfg activeBridge.pke
        activeBridge.encodePk activeBridge.encodeCt activeAdv b)).toReal = 0 := by
  have hrun : ∀ ctInst, (implGame34CtDist activeCfg activeBridge.pke
      activeBridge.encodePk activeBridge.encodeCt activeAdv b).run ctInst = PMF.pure false := by
    intro ctInst
    simp [implGame34CtDist, active_implSampleRun_eq_pure_false, PMF.bind_const]
  simp [mlwrAdvantage, hrun, pmfDist]

/-- If every basis state in the support of `ψ` has slot `0` equal to `v`, then `measureRcPMF`
assigns zero probability to any transcript `rc` with `rc 0 ≠ v`. -/
private theorem active_measureRcPMF_eq_zero_of_supp_ne
    {ψ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)} (hψ : ‖ψ‖ = 1)
    {rc : Fin 1 → Option (DecapQuery activeTypes × U12Outcome (BitVec 1))}
    {v : Option (DecapQuery activeTypes × U12Outcome (BitVec 1))}
    (hsupp : ∀ t, ψ t ≠ 0 → t.2.2.1.2 ⟨0, by decide⟩ = v)
    (hne : rc ⟨0, by decide⟩ ≠ v) :
    measureRcPMF ψ hψ rc = 0 := by
  unfold measureRcPMF
  have hzero : (recPredOp fun x => x = rc) ψ = 0 := by
    ext t
    by_cases ht : ψ t = 0
    · simp [recPredOp, ht]
    · have hne' : t.2.2.1.2 ≠ rc := fun heq => hne (heq ▸ hsupp t ht)
      simp [recPredOp, hne']
  change ENNReal.ofReal (‖(recPredOp fun x => x = rc) ψ‖ ^ 2) = 0
  simp [hzero]

/-- If every basis state in the support of `ψ` records `some (q, o)` in slot `0`, then every
ciphertext emitted by `measureRecForgeriesPMF` equals `q.aeadCt`. -/
private theorem active_measureRecForgeriesPMF_supp_eq
    (qStar q : DecapQuery activeTypes) (o : U12Outcome (BitVec 1))
    {ψ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)} (hψ : ‖ψ‖ = 1)
    {L : List activeTypes.AeadCt} {c' : activeTypes.AeadCt}
    (hsupp : ∀ t, ψ t ≠ 0 → t.2.2.1.2 ⟨0, by decide⟩ = some (q, o))
    (hL : L ∈ (measureRecForgeriesPMF qStar ψ hψ).support) (hc' : c' ∈ L) :
    c' = q.aeadCt := by
  unfold measureRecForgeriesPMF at hL
  obtain ⟨rc, hrc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at hc'
  rcases hc' with ⟨r, hr⟩
  fin_cases r
  have hsupp_rc : rc ⟨0, by decide⟩ = some (q, o) := by
    by_contra hne
    exact hrc (active_measureRcPMF_eq_zero_of_supp_ne hψ hsupp hne)
  rw [hsupp_rc] at hr
  dsimp only at hr
  split_ifs at hr with hf
  exact (Option.some.inj hr).symm

/-- Generic forgery support lemma for `implG3StateRaw` at `qD = 1`: wraps `gen_implG3_supp_rc`
and `active_measureRecForgeriesPMF_supp_eq` without unfolding concrete `activeTypes`/`activeCfg`. -/
private theorem gen_implG3_forgery_supp_eq
    {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m 1 W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (q : DecapQuery T) (o : U12Outcome T.Note)
    (hsupp : ∀ t, implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ t ≠ 0 →
      t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩ = some (q, o))
    (hnorm : ‖implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ‖ = 1)
    {L : List T.AeadCt} {c' : T.AeadCt}
    (hL : L ∈ (measureRecForgeriesPMF ⟨cfg.epkStar, cStar, ctStar⟩
      (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
      hnorm).support) (hc' : c' ∈ L) :
    c' = q.aeadCt := by
  unfold measureRecForgeriesPMF at hL
  obtain ⟨rc, hrc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at hc'
  rcases hc' with ⟨r, hr⟩
  fin_cases r
  have hsupp_rc : rc ⟨0, Nat.zero_lt_one⟩ = some (q, o) := by
    by_contra hne
    apply hrc
    unfold measureRcPMF
    have hzero : (recPredOp fun x => x = rc)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) = 0 := by
      ext t
      by_cases ht : implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ t = 0
      · simp [recPredOp, ht]
      · have hne' : t.2.2.1.2 ≠ rc := fun heq => hne (heq ▸ hsupp t ht)
        simp [recPredOp, hne']
    exact show ENNReal.ofReal (‖(recPredOp fun x => x = rc)
      (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)‖ ^ 2) = 0 by
      simp [hzero]
  rw [hsupp_rc] at hr
  dsimp only at hr
  split_ifs at hr with hf
  exact (Option.some.inj hr).symm

/-- Generic forgery-support wrapper for `implIntCtxtAdversary` at `qD = 1` (never unfolds concrete
`activeTypes`/`activeCfg` inside `isDefEq`). -/
private theorem gen_implIntCtxtAdversary_forge_supp_eq
    {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m 1 W)
    (f : T.AeadCt → T.AeadCt)
    (hsupp : ∀ (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
      (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
      (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m),
      ∃ q o, q.aeadCt = f cStar ∧
        ∀ t, implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ t ≠ 0 →
          t.2.2.1.2 ⟨0, Nat.zero_lt_one⟩ = some (q, o))
    {cStar : T.AeadCt} {L : List T.AeadCt} {c' : T.AeadCt}
    (hL : L ∈ ((implIntCtxtAdversary cfg A).forge cStar).support) (hc' : c' ∈ L) :
    c' = f cStar := by
  unfold implIntCtxtAdversary implBind7Tables at hL
  simp only [PMF.mem_support_bind_iff] at hL
  rcases hL with ⟨s, _, rhoOf, _, mStar, _, rBits, _, hDiv, _, hCt, _, hSs, _, hFb, _,
    hPk, _, hKdf, _, hQ, _, hL'⟩
  split_ifs at hL' with hnc
  · obtain ⟨q, o, hqa, hqsupp⟩ := hsupp _ _ cStar hDiv hCt hSs hFb hPk hKdf hQ
    rw [← hqa]
    exact gen_implG3_forgery_supp_eq cfg A _ _ cStar hDiv hCt hSs hFb hPk hKdf hQ q o hqsupp _ hL' hc'
  · rw [PMF.mem_support_pure_iff] at hL'; simp [hL'] at hc'

/-- AEAD INT-CTXT advantage of `implIntCtxtAdversary` on `activeAdv` is at most `1 / 16`. -/
theorem active_aeadIntCtxtAdvantage_le (b : Bool) :
    (aeadIntCtxtAdvantage activeCfg.alg (activeCfg.challengePt b)
      (implIntCtxtAdversary activeCfg activeAdv)).toReal ≤ (1 : ℝ) / 16 := by
  have hsupp_forgeries : ∀ (cStar : activeTypes.AeadCt) (L : List activeTypes.AeadCt),
      L ∈ ((implIntCtxtAdversary activeCfg activeAdv).forge cStar).support →
      ∀ c' ∈ L, c' = activeTweak cStar := fun cStar _ hL _ hc' =>
    gen_implIntCtxtAdversary_forge_supp_eq activeCfg activeAdv activeTweak
      (fun pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ =>
        ⟨activeQuery ⟨activeCfg.diversifiers, pubKeys, activeCfg.ivkC,
          ⟨activeCfg.epkStar, cStar, ctStar⟩⟩, .botStage1, rfl,
          active_implG3_supp_rc pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ⟩)
      hL hc'
  have hbound : aeadIntCtxtAdvantage activeCfg.alg (activeCfg.challengePt b)
      (implIntCtxtAdversary activeCfg activeAdv) ≤
      ((uniform (BitVec 32)).map fun kStar =>
        decide ((kStar.extractLsb' 0 16).toNat < 2 ^ 12)) true := by
    unfold aeadIntCtxtAdvantage
    rw [PMF.bind_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun kStar => ?_
    by_cases hk : (kStar.extractLsb' 0 16).toNat < 2 ^ 12
    · simp only [hk, decide_true, ↓reduceIte]
      exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
    · simp only [hk, decide_false]
      have hz : ((implIntCtxtAdversary activeCfg activeAdv).forge
          (activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b)) |>.map fun L =>
            decide (∃ c' ∈ L, c' ≠ activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b) ∧
              (activeCfg.alg.aeadDecrypt kStar c').isSome)) true = 0 := by
        rw [PMF.map_apply, ENNReal.tsum_eq_zero]
        intro L
        by_cases hL : L ∈ ((implIntCtxtAdversary activeCfg activeAdv).forge
            (activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b))).support
        · have hno : ¬ ∃ c' ∈ L,
              c' ≠ activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b) ∧
              (activeCfg.alg.aeadDecrypt kStar c').isSome := by
            rintro ⟨c', hc', _, hdec⟩
            rw [hsupp_forgeries _ L hL c' hc'] at hdec
            simp [activeCfg, activeAlg, activeTweak] at hdec
            exact hk (by simpa [BitVec.extractLsb'_toNat] using hdec)
          simp [hno]
        · rw [PMF.mem_support_iff, not_not] at hL; simp [hL]
      rw [hz, mul_zero]; exact zero_le
  have hval : (((uniform (BitVec 32)).map fun kStar =>
      decide ((kStar.extractLsb' 0 16).toNat < 2 ^ 12)) true).toReal = (1 : ℝ) / 16 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun k _ => by
        split_ifs
        · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((uniform (BitVec 32)).coe_le_one k)
        · exact ENNReal.zero_ne_top]
    rw [Finset.sum_congr rfl fun k _ => by
        rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, uniform_toReal_const,
          eq_comm (a := true), decide_eq_true_eq]]
    trans (∑ _k ∈ Finset.univ.filter (fun k : BitVec 32 => (k.extractLsb' 0 16).toNat < 2 ^ 12),
        ((Fintype.card (BitVec 32) : ℝ))⁻¹)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : (k.extractLsb' 0 16).toNat < 2 ^ 12
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk]
    rw [Finset.sum_const, nsmul_eq_mul, card_bv32_low16_lt_pow12, card_bv32]
    norm_num
  have hfin : ((uniform (BitVec 32)).map fun kStar =>
      decide ((kStar.extractLsb' 0 16).toNat < 2 ^ 12)) true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  exact (ENNReal.toReal_mono hfin hbound).trans_eq hval

/-- Every oracle step in block `0` before `.H_FO` preserves the message coordinates of `.H_ss`
and `.H_FO` for `activeAdv`. -/
private theorem active_mixedOracleStep2_preserves_msgZero
    (xStar : activeTypes.Msg × activeTypes.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom activeTypes) (fun _ => 32) .H_FO)
    (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct)
    (hCt : activeTypes.Ct → BitVec 32) (hPk : activeTypes.Pk → BitVec 32)
    (hSs : LiveSsTbl activeTypes 32) (hQ : activeTypes.Ct → BitVec 32)
    (j : XiphosOracleId) (hj : j ≠ .H_FO)
    (ψ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit))
    (hψ : ∀ t, ψ t ≠ 0 →
      (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32) :
    ∀ t, mixedOracleStep2 xStar H_rest (compO 32)
      (implCompHssStepOpt activeCfg pubKeys hPk none
        (ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none))
      j ψ t ≠ 0 →
      (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32 := by
  have hdecomp : ∀ (skip? : Option (activeTypes.Msg × activeTypes.PkHash))
      (φ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)),
      (∀ t, φ t ≠ 0 →
        (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32) →
      ∀ t, decompPubOp activeCfg pubKeys hPk skip? φ t ≠ 0 →
        (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32 := fun skip? φ hφ =>
    decompPubOp_preserves_statePred
      (fun s => (s.1.1 .H_ss).1.1 = 0#32 ∧ (s.1.1 .H_FO).1.1 = 0#32) pubKeys hPk skip? φ hφ
  unfold mixedOracleStep2
  rw [dite_eq_right hj]
  have hstd_hss : ∀ (φ : ISt (T := activeTypes) (m := 32) (qD := 1) (W := Unit)),
      (∀ t, φ t ≠ 0 →
        (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32) →
      ∀ t, stdHssXorOpOpt (ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none) φ t ≠ 0 →
        (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32 := fun φ hφ t ht => by
    have hp := hφ (t.1, t.2.1, ((Function.update t.2.2.1.1.1 .H_ss
      ((t.2.2.1.1.1 .H_ss).1, (t.2.2.1.1.1 .H_ss).2 ^^^
        ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none t.2.2.2 (t.2.2.1.1.1 .H_ss).1),
      t.2.2.1.1.2), t.2.2.1.2), t.2.2.2) ht
    simpa [Function.update_self, Function.update_of_ne (by decide : XiphosOracleId.H_FO ≠ .H_ss)] using hp
  by_cases hs : j = .H_ss
  · rw [ite_eq_left hs]
    exact fun t ht => hdecomp none _ (hstd_hss _ (hdecomp none ψ hψ)) t ht
  · rw [ite_eq_right hs]
    intro t ht
    have ht' := hψ (t.1, t.2.1, ((Function.update t.2.2.1.1.1 j
      ((t.2.2.1.1.1 j).1, (t.2.2.1.1.1 j).2 ^^^ H_rest ⟨j, hj⟩ (t.2.2.1.1.1 j).1),
      t.2.2.1.1.2), t.2.2.1.2), t.2.2.2) ht
    have hss : (Function.update t.2.2.1.1.1 j
        ((t.2.2.1.1.1 j).1, (t.2.2.1.1.1 j).2 ^^^ H_rest ⟨j, hj⟩ (t.2.2.1.1.1 j).1) .H_ss).1.1 =
        (t.2.2.1.1.1 .H_ss).1.1 := by
      by_cases hjs : j = .H_ss
      · subst hjs; simp
      · simp [Function.update_of_ne (Ne.symm hjs)]
    have hfo : (Function.update t.2.2.1.1.1 j
        ((t.2.2.1.1.1 j).1, (t.2.2.1.1.1 j).2 ^^^ H_rest ⟨j, hj⟩ (t.2.2.1.1.1 j).1) .H_FO).1.1 =
        (t.2.2.1.1.1 .H_FO).1.1 := by
      simp [Function.update_of_ne (Ne.symm hj)]
    rw [hss, hfo] at ht'; exact ht'

/-- The OW-CPA winning probability of `implOwCpaAdversary` on `activeAdv` is at most
`1 / 2 ^ 32`. -/
theorem active_ow_prob_le (b : Bool) :
    ((((mlwrRealDist ((activeBridge.pke.keyCfg).ofSeeded activeBridge.genMat) 2).bind fun inst =>
      (uniform activeTypes.Msg).bind fun mStar =>
      (uniform activeTypes.FoRand).bind fun rStar =>
        ((implOwCpaAdversary activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv b
            (by rw [activeAdv_qRO_eq_one .H_FO, activeAdv_qRO_eq_one .H_ss]; decide)).guess inst
          (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
            (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)).map
          fun m' => decide (mStar = m')) true).toReal) ≤ (1 : ℝ) / 2 ^ 32 := by
  have hpos : 0 < activeAdv.qRO .H_FO + activeAdv.qRO .H_ss := by
    rw [activeAdv_qRO_eq_one .H_FO, activeAdv_qRO_eq_one .H_ss]; decide
  have hbefore_zero : ∀ (pubKeys : Fin 2 → activeTypes.Pk) (ctStar : activeTypes.Ct)
      (ssStarBits kStarBits : BitVec 32)
      (hDiv : LiveDivTbl activeTypes 32) (hCt : activeTypes.Ct → BitVec 32)
      (hSs : LiveSsTbl activeTypes 32) (hFb : LiveFbTbl activeTypes 32)
      (hPk : activeTypes.Pk → BitVec 32) (hKdf : LiveKdfTbl activeTypes 32)
      (hQ : activeTypes.Ct → BitVec 32)
      (kIdx : Fin (activeAdv.qRO .H_FO + activeAdv.qRO .H_ss)),
      let kStar := activeCfg.codec.toAeadKeyEquiv kStarBits
      let qStar : DecapQuery activeTypes :=
        ⟨activeCfg.epkStar, activeCfg.alg.aeadEncrypt kStar (activeCfg.challengePt b), ctStar⟩
      let pv : PublicView activeTypes 2 :=
        ⟨activeCfg.diversifiers, pubKeys, activeCfg.ivkC, qStar⟩
      let pos := (schedMatchingPos activeAdv pv isFoOrSs)[kIdx.val]'(by
        rw [schedMatchingPos_foSs_length (T := activeTypes)]; exact kIdx.isLt)
      let j := schedIdAt activeAdv pv pos
      let φ := implG2bStateBeforeRaw activeCfg activeAdv b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos
      ∀ mStar : BitVec 32, mStar ≠ 0#32 → foSsMsgProj mStar j φ = 0 := by
    intro pubKeys ctStar ssStarBits kStarBits hDiv hCt hSs hFb hPk hKdf hQ kIdx
      kStar qStar pv pos j φ mStar hmne
    have hinit : ∀ t : ImplBasis (T := activeTypes) (m := 32) (qD := 1) (W := Unit),
        mixedInitState (activeAdv.toInteractiveQAlg pv) .H_FO (dummyAnchor activeCfg) t ≠ 0 →
        (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32 := by
      intro t ht
      rw [(mixedInitState_activeAdv_supp pv (dummyAnchor activeCfg) t ht).1]
      exact ⟨rfl, rfl⟩
    have hpres_n : ∀ (n : ℕ) (hn : n ≤ 5) (hn' : n ≤ ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩).length),
        ∀ t, mixedBlockOpAux2 activeAdv pv (dummyAnchor activeCfg)
          (implOtherTablesRaw hDiv hCt hFb hPk
            (programAt (activeCfg.alg.kaAgree activeCfg.ivkC activeCfg.epkStar, activeCfg.epkStar,
              activeCfg.codec.toSharedSecretEquiv ssStarBits) kStarBits hKdf))
          (compO 32)
          (implCompHssStepOpt activeCfg pubKeys hPk none
            (ssFnRecOpt activeCfg pubKeys ctStar hCt hPk hSs hQ none none))
          ⟨0, by decide⟩ n hn'
          (mixedInitState (activeAdv.toInteractiveQAlg pv) .H_FO (dummyAnchor activeCfg)) t ≠ 0 →
        (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32 := by
      intro n hn hn'
      induction n with
      | zero =>
        intro t ht
        change liftAdvOp (m := 32) (liftRight2 (mixedCtrlBlockUnitary
          (activeAdv.toInteractiveQAlg pv) ⟨0, by decide⟩ ⟨0, Nat.zero_lt_succ _⟩)) _ t ≠ 0 at ht
        rw [active_ctrlBlock_eq_id] at ht; exact hinit t ht
      | succ k ih =>
        intro t ht
        have hne_fo : ((activeAdv.toInteractiveQAlg pv).sched ⟨0, by decide⟩)[k] ≠ .H_FO := by
          change (activeAdv.sched ⟨0, by decide⟩)[k] ≠ .H_FO
          have hklt : k < 5 := by omega
          interval_cases k <;> simp [activeAdv]
        change liftAdvOp (m := 32) (liftRight2 (mixedCtrlBlockUnitary
          (activeAdv.toInteractiveQAlg pv) ⟨0, by decide⟩ ⟨k + 1, Nat.lt_succ_of_le hn'⟩)) _ t ≠ 0 at ht
        rw [active_ctrlBlock_eq_id] at ht
        exact active_mixedOracleStep2_preserves_msgZero _ _ pubKeys ctStar hCt hPk hSs hQ _ hne_fo
          _ (ih (by omega) (Nat.le_of_succ_le hn')) t ht
    have hpos_cases : pos = (⟨0, by decide⟩, 2) ∨ pos = (⟨0, by decide⟩, 5) := by
      have hklt : kIdx.val < 2 := by
        simpa [activeAdv_qRO_eq_one .H_FO, activeAdv_qRO_eq_one .H_ss] using kIdx.isLt
      have hlist : schedMatchingPos activeAdv pv isFoOrSs =
          [(⟨0, by decide⟩, 2), (⟨0, by decide⟩, 5)] := by
        unfold schedMatchingPos isFoOrSs
        simp only [activeAdv, InteractiveXiphosQAdv.toInteractiveQAlg]
        decide
      dsimp only [pos]
      simp only [hlist]
      rcases kIdx with ⟨kv, hkv⟩
      match kv, hkv with
      | 0, _ => left; rfl
      | 1, _ => right; rfl
    ext t
    dsimp only [foSsMsgProj]
    by_cases ht : φ t = 0
    · simp [ht]
    · have hp : (t.2.2.1.1.1 .H_ss).1.1 = 0#32 ∧ (t.2.2.1.1.1 .H_FO).1.1 = 0#32 := by
        rcases hpos_cases with h2 | h5
        · dsimp only [φ, implG2bStateBeforeRaw, mixedStateBeforePos] at ht
          rw [h2] at ht
          exact hpres_n 2 (by decide)
            (by change 2 ≤ (activeAdv.sched ⟨0, by decide⟩).length; decide) t
            (by simpa [activeAdv, InteractiveXiphosQAdv.toInteractiveQAlg] using ht)
        · dsimp only [φ, implG2bStateBeforeRaw, mixedStateBeforePos] at ht
          rw [h5] at ht
          exact hpres_n 5 (by decide)
            (by change 5 ≤ (activeAdv.sched ⟨0, by decide⟩).length; decide) t
            (by simpa [activeAdv, InteractiveXiphosQAdv.toInteractiveQAlg] using ht)
      by_cases hjf : j = .H_FO
      · simp [hjf, hp.2, hmne.symm]
      · simp [hjf, hp.1, hmne.symm]
  have hbound : (((mlwrRealDist ((activeBridge.pke.keyCfg).ofSeeded activeBridge.genMat) 2).bind
      fun inst => (uniform activeTypes.Msg).bind fun mStar => (uniform activeTypes.FoRand).bind
      fun rStar => ((implOwCpaAdversary activeCfg activeBridge.encodePk activeBridge.encodeCt
        activeAdv b hpos).guess inst
        (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
          (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)).map
        fun m' => decide (mStar = m')) true) ≤
      ((uniform (BitVec 32)).map fun mStar => decide (mStar = 0#32)) true := by
    rw [PMF.bind_apply, PMF.map_apply]
    have hconst : ∀ inst, ((uniform activeTypes.Msg).bind fun mStar =>
        (uniform activeTypes.FoRand).bind fun rStar =>
          ((implOwCpaAdversary activeCfg activeBridge.encodePk activeBridge.encodeCt
            activeAdv b hpos).guess inst
            (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
              (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)).map
            fun m' => decide (mStar = m')) true ≤
        ∑' mStar : BitVec 32, if true = decide (mStar = 0#32) then uniform (BitVec 32) mStar else 0 := by
      intro inst
      rw [PMF.bind_apply]
      refine ENNReal.tsum_le_tsum fun mStar => ?_
      by_cases hm : mStar = 0#32
      · subst hm; simp only [decide_true, ↓reduceIte]
        exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
      · simp only [hm, decide_false]
        have hz : ((uniform activeTypes.FoRand).bind fun rStar =>
            ((implOwCpaAdversary activeCfg activeBridge.encodePk activeBridge.encodeCt
              activeAdv b hpos).guess inst
              (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
                (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)).map
              fun m' => decide (mStar = m')) true = 0 := by
          rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
          intro rStar
          have hz2 : (((implOwCpaAdversary activeCfg activeBridge.encodePk activeBridge.encodeCt
              activeAdv b hpos).guess inst
              (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
                (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)).map
              fun m' => decide (mStar = m')) true = 0 := by
            unfold implOwCpaAdversary implBind7Tables
            simp only [PMF.map_bind, PMF.bind_apply, ENNReal.tsum_eq_zero, mul_eq_zero]
            intro ssStarBits; right; intro kStarBits; right; intro hDiv; right
            intro hCt; right; intro hSs; right; intro hFb; right
            intro hPk; right; intro hKdf; right; intro hQ; right
            intro kIdx; right
            rw [PMF.map_apply, tsum_eq_single mStar]
            · simp only [decide_true, ↓reduceIte, measureFoSsMsgPMF]
              change ENNReal.ofReal (‖foSsMsgProj mStar _ _‖ ^ 2) = 0
              rw [hbefore_zero _ _ ssStarBits kStarBits hDiv hCt hSs hFb hPk hKdf hQ kIdx mStar hm]
              simp
            · intro m' hm'; simp [hm'.symm]
          simp [hz2]
        simp [hz]
    calc _ ≤ ∑' inst, (mlwrRealDist ((activeBridge.pke.keyCfg).ofSeeded activeBridge.genMat) 2 inst) *
            (∑' mStar : BitVec 32, if true = decide (mStar = 0#32) then uniform (BitVec 32) mStar else 0) :=
          ENNReal.tsum_le_tsum fun inst => mul_le_mul_right (hconst inst) _
      _ = _ := by
          rw [ENNReal.tsum_mul_right,
            (mlwrRealDist ((activeBridge.pke.keyCfg).ofSeeded activeBridge.genMat) 2).tsum_coe,
            one_mul]
          exact tsum_congr fun m => by by_cases hm : m = 0#32 <;> simp [hm]
  have hval : (((uniform (BitVec 32)).map fun mStar => decide (mStar = 0#32)) true).toReal =
      (1 : ℝ) / 2 ^ 32 := by
    rw [PMF.map_apply, tsum_eq_single (0#32)]
    · simp only [decide_true, ite_true, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        card_bv32]
      norm_num
    · intro m' hm'
      exact ite_eq_right (by simpa using hm')
  have hfin : ((uniform (BitVec 32)).map fun mStar => decide (mStar = 0#32)) true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  exact (ENNReal.toReal_mono hfin hbound).trans_eq hval

/-! ## Numerical upper bounds (`RHS < 1 / 4`, `RHS < 1 / 2`) and main non-vacuity theorems -/

private theorem active_sqrt_pow32 : Real.sqrt (2 ^ 32 : ℝ) = (2 ^ 16 : ℝ) := by
  rw [show (2 ^ 32 : ℝ) = (2 ^ 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem active_perBit_goodCoins_lt (b : Bool) :
    implicitHqGoodCoinsPerBitBound activeCfg activeBridge activeAdv b
      (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) < 1 / 8 := by
  have hq : ∀ i : XiphosOracleId, activeAdv.qRO i = 1 := activeAdv_qRO_eq_one
  have hpos : 0 < activeAdv.qRO .H_FO + activeAdv.qRO .H_ss := by
    rw [hq .H_FO, hq .H_ss]; decide
  have how := active_ow_prob_le b
  have hsqrt_ow : Real.sqrt ((((mlwrRealDist ((activeBridge.pke.keyCfg).ofSeeded activeBridge.genMat) 2).bind
      fun inst => (uniform activeTypes.Msg).bind fun mStar => (uniform activeTypes.FoRand).bind
      fun rStar => ((implOwCpaAdversary activeCfg activeBridge.encodePk activeBridge.encodeCt
        activeAdv b hpos).guess inst
        (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
          (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)).map
        fun m' => decide (mStar = m')) true).toReal) ≤ 1 / 2 ^ 16 := by
    calc _ ≤ Real.sqrt ((1 : ℝ) / 2 ^ 32) := Real.sqrt_le_sqrt how
      _ = 1 / 2 ^ 16 := by
          rw [show (1 : ℝ) / 2 ^ 32 = ((1 : ℝ) / 2 ^ 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_sp : Real.sqrt (2 * ((1 : ℝ) / 2 ^ 32)) ≤ 2 / 2 ^ 16 := by
    rw [show 2 * ((1 : ℝ) / 2 ^ 32) = (2 : ℝ) / 2 ^ 32 by ring]
    exact (Real.sqrt_le_sqrt (show (2 : ℝ) / 2 ^ 32 ≤ (2 / 2 ^ 16) ^ 2 by norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num))
  unfold implicitHqGoodCoinsPerBitBound
  simp only [hq, active_pkeChallengeDfr_eq, active_sqrt_pow32,
    active_sampler_adv_eq_zero b, active_mlwrKeys_adv_eq_zero b, active_mlwrCt_adv_eq_zero b]
  have hint := active_aeadIntCtxtAdvantage_le b
  norm_num at hint hsqrt_ow hsqrt_sp ⊢
  linarith

private theorem active_perBit_badFo_lt (b : Bool) :
    implicitHqPerBitBound activeCfg activeBridge activeAdv b
      (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) < 1 / 4 := by
  have hq : ∀ i : XiphosOracleId, activeAdv.qRO i = 1 := activeAdv_qRO_eq_one
  have hpos : 0 < activeAdv.qRO .H_FO + activeAdv.qRO .H_ss := by
    rw [hq .H_FO, hq .H_ss]; decide
  have how := active_ow_prob_le b
  have hsqrt_ow : Real.sqrt ((((mlwrRealDist ((activeBridge.pke.keyCfg).ofSeeded activeBridge.genMat) 2).bind
      fun inst => (uniform activeTypes.Msg).bind fun mStar => (uniform activeTypes.FoRand).bind
      fun rStar => ((implOwCpaAdversary activeCfg activeBridge.encodePk activeBridge.encodeCt
        activeAdv b hpos).guess inst
        (activeBridge.pke.encrypt (activeBridge.genMat (inst.1 activeCfg.challengeIdx))
          (inst.2 activeCfg.challengeIdx) (activeBridge.genSecret rStar) mStar)).map
        fun m' => decide (mStar = m')) true).toReal) ≤ 1 / 2 ^ 16 := by
    calc _ ≤ Real.sqrt ((1 : ℝ) / 2 ^ 32) := Real.sqrt_le_sqrt how
      _ = 1 / 2 ^ 16 := by
          rw [show (1 : ℝ) / 2 ^ 32 = ((1 : ℝ) / 2 ^ 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_sp : Real.sqrt (2 * ((1 : ℝ) / 2 ^ 32)) ≤ 2 / 2 ^ 16 := by
    rw [show 2 * ((1 : ℝ) / 2 ^ 32) = (2 : ℝ) / 2 ^ 32 by ring]
    exact (Real.sqrt_le_sqrt (show (2 : ℝ) / 2 ^ 32 ≤ (2 / 2 ^ 16) ^ 2 by norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hsqrt_dfr : Real.sqrt (2 * ((1 : ℝ) / 2 ^ 20)) ≤ 2 / 2 ^ 10 := by
    exact (Real.sqrt_le_sqrt (show 2 * ((1 : ℝ) / 2 ^ 20) ≤ (2 / 2 ^ 10) ^ 2 by norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num))
  unfold implicitHqPerBitBound
  simp only [hq, active_pkeChallengeDfr_eq, active_sqrt_pow32,
    active_sampler_adv_eq_zero b, active_mlwrKeys_adv_eq_zero b, active_mlwrCt_adv_eq_zero b]
  have hint := active_aeadIntCtxtAdvantage_le b
  norm_num at hint hsqrt_ow hsqrt_sp hsqrt_dfr ⊢
  linarith

/-- **Active `qD = 1` good-coins non-vacuity test.** Exercises
`honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le` on `activeCfg`, `activeBridge`, and `activeAdv`
to prove `1 / 32 < |LHS| ≤ RHS < 1 / 4`, with all seven `qRO i = 1`,
`activeQuery pv ≠ pv.challenge`, strictly interior `εDfr = 1 / 2 ^ 20` and
`badPublishedKeyProb = 2047 / 1048576 ≤ 1 / 512`, mutation control `|LHS_noDecap| = 0`, and
`aeadIndCpaAdvantage = 0`. Scope caveat (see module header): RO answers are inert to acceptance,
`blockUnitariesOf = LinearMap.id`, and signal flows through the U-12 `dq.ctX = ct*` tweak-forgery
channel priced by `aeadIntCtxtAdvantage ≤ 1 / 16`. -/
theorem honest_implicit_hq_goodCoins_active_qD1_test :
    (∀ i : XiphosOracleId, activeAdv.qRO i = 1) ∧
    (∀ pv : PublicView activeTypes 2, activeQuery pv ≠ pv.challenge) ∧
    (∃ pk : activeTypes.Pk, ¬ activeAdmissiblePk pk) ∧
    pkeChallengeDfr activeCfg = (1 : ℝ) / 2 ^ 20 ∧
    (0 : ℝ) < pkeChallengeDfr activeCfg ∧
    badPublishedKeyProb activeCfg activeAdmissiblePk = (2047 : ℝ) / 1048576 ∧
    (0 : ℝ) < badPublishedKeyProb activeCfg activeAdmissiblePk ∧
    ((0 : ℝ) < 1 / 2 ^ 20 ∧ (1 : ℝ) / 2 ^ 20 < 1) ∧
    ((0 : ℝ) < 1 / 512 ∧ (1 : ℝ) / 512 < 1) ∧
    (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal = 0 ∧
    |probHonestGame0 activeCfg activeNoDecapAdv false -
      probHonestGame0 activeCfg activeNoDecapAdv true| = 0 ∧
    (1 : ℝ) / 32 <
      |probHonestGame0 activeCfg activeAdv false - probHonestGame0 activeCfg activeAdv true| ∧
    |probHonestGame0 activeCfg activeAdv false - probHonestGame0 activeCfg activeAdv true| ≤
      implicitHqGoodCoinsPerBitBound activeCfg activeBridge activeAdv false
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      implicitHqGoodCoinsPerBitBound activeCfg activeBridge activeAdv true
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal ∧
    implicitHqGoodCoinsPerBitBound activeCfg activeBridge activeAdv false
      (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
    implicitHqGoodCoinsPerBitBound activeCfg activeBridge activeAdv true
      (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
    (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal < 1 / 4 := by
  have hbadKey : badPublishedKeyProb activeCfg activeAdmissiblePk ≤ (1 : ℝ) / 512 := by
    rw [active_badPublishedKeyProb_eq]; norm_num
  have hcap := honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le activeCfg activeBridge activeAdv
    active_hspreadUnpub active_hspread hbadKey active_hdfr active_hfresh
  have hlt : implicitHqGoodCoinsPerBitBound activeCfg activeBridge activeAdv false
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      implicitHqGoodCoinsPerBitBound activeCfg activeBridge activeAdv true
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal < 1 / 4 := by
    rw [active_aeadIndCpaAdvantage_eq_zero]
    linarith [active_perBit_goodCoins_lt false, active_perBit_goodCoins_lt true]
  exact ⟨activeAdv_qRO_eq_one, activeQuery_ne_challenge, activeAdmissiblePk_nontrivial,
    active_pkeChallengeDfr_eq, by rw [active_pkeChallengeDfr_eq]; norm_num,
    active_badPublishedKeyProb_eq, by rw [active_badPublishedKeyProb_eq]; norm_num,
    by norm_num, by norm_num, active_aeadIndCpaAdvantage_eq_zero,
    activeNoDecapAdv_lhs_eq_zero, active_lhs_gt_one_div_32, hcap, hlt⟩

/-- **Active `qD = 1` `√(2 * εDfr)` non-vacuity test.** Exercises
`honest_implicit_hq_ind_cca2_u12_prob_le` on the same `activeCfg`, `activeBridge`, and `activeAdv`
to prove `1 / 32 < |LHS| ≤ RHS < 1 / 2`, with the same conjuncts and scope caveats as
`honest_implicit_hq_goodCoins_active_qD1_test`. -/
theorem honest_implicit_hq_active_qD1_test :
    (∀ i : XiphosOracleId, activeAdv.qRO i = 1) ∧
    (∀ pv : PublicView activeTypes 2, activeQuery pv ≠ pv.challenge) ∧
    (∃ pk : activeTypes.Pk, ¬ activeAdmissiblePk pk) ∧
    pkeChallengeDfr activeCfg = (1 : ℝ) / 2 ^ 20 ∧
    (0 : ℝ) < pkeChallengeDfr activeCfg ∧
    badPublishedKeyProb activeCfg activeAdmissiblePk = (2047 : ℝ) / 1048576 ∧
    (0 : ℝ) < badPublishedKeyProb activeCfg activeAdmissiblePk ∧
    ((0 : ℝ) < 1 / 2 ^ 20 ∧ (1 : ℝ) / 2 ^ 20 < 1) ∧
    ((0 : ℝ) < 1 / 512 ∧ (1 : ℝ) / 512 < 1) ∧
    (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal = 0 ∧
    |probHonestGame0 activeCfg activeNoDecapAdv false -
      probHonestGame0 activeCfg activeNoDecapAdv true| = 0 ∧
    (1 : ℝ) / 32 <
      |probHonestGame0 activeCfg activeAdv false - probHonestGame0 activeCfg activeAdv true| ∧
    |probHonestGame0 activeCfg activeAdv false - probHonestGame0 activeCfg activeAdv true| ≤
      implicitHqPerBitBound activeCfg activeBridge activeAdv false
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      implicitHqPerBitBound activeCfg activeBridge activeAdv true
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal ∧
    implicitHqPerBitBound activeCfg activeBridge activeAdv false
      (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
    implicitHqPerBitBound activeCfg activeBridge activeAdv true
      (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
    (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal < 1 / 2 := by
  have hbadKey : badPublishedKeyProb activeCfg activeAdmissiblePk ≤ (1 : ℝ) / 512 := by
    rw [active_badPublishedKeyProb_eq]; norm_num
  have hcap := honest_implicit_hq_ind_cca2_u12_prob_le activeCfg activeBridge activeAdv
    active_hspreadUnpub active_hspread hbadKey active_hdfr active_hfresh
  have hlt : implicitHqPerBitBound activeCfg activeBridge activeAdv false
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      implicitHqPerBitBound activeCfg activeBridge activeAdv true
        (1 / 2 ^ 32) (1 / 2 ^ 32) (1 / 512) (1 / 2 ^ 20) (1 / 2 ^ 16) +
      (aeadIndCpaAdvantage ⟨activeCfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv activeCfg activeBridge.encodePk activeBridge.encodeCt activeAdv)).toReal < 1 / 2 := by
    rw [active_aeadIndCpaAdvantage_eq_zero]
    linarith [active_perBit_badFo_lt false, active_perBit_badFo_lt true]
  exact ⟨activeAdv_qRO_eq_one, activeQuery_ne_challenge, activeAdmissiblePk_nontrivial,
    active_pkeChallengeDfr_eq, by rw [active_pkeChallengeDfr_eq]; norm_num,
    active_badPublishedKeyProb_eq, by rw [active_badPublishedKeyProb_eq]; norm_num,
    by norm_num, by norm_num, active_aeadIndCpaAdvantage_eq_zero,
    activeNoDecapAdv_lhs_eq_zero, active_lhs_gt_one_div_32, hcap, hlt⟩

end ActiveQd1Witness

end Xiphos.QROM
