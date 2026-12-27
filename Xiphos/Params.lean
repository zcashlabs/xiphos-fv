module

public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
# Kopis and Xiphos parameters, domain separators, and F-01 separation

Defines `XiphosParams`, the concrete `xiphos768Params` and `xiphos1024Params` instances
(`vendor/kopis/src/consts.rs`, `docs/draft-str4d-xiphos.md`, 11-byte Zcash diversifier), all
Kopis (`0x01`–`0x06`) and Xiphos (`0x51`–`0x54`) TurboSHAKE domain separators, and the Finding
F-01 `DOMSEP_KGEXPAND` collision and separation lemmas.
-/

namespace Xiphos

/-! ## Parameter structure -/

/-- Parameter set for a Xiphos instantiation over Kopis PKE (`docs/draft-str4d-xiphos.md`,
`vendor/kopis/src/consts.rs`). All fields explicit; `q = 2 ^ logQ`, `p = 2 ^ logP`, `T = 2 ^ logT`. -/
structure XiphosParams where
  /-- Ring degree `n` in `ℤ[X] / (X^n + 1)` (`256`). -/ n : ℕ
  /-- Module rank `ℓ` (`3` for Kopis-768, `4` for Kopis-1024). -/ ℓ : ℕ
  /-- Bit-width `log₂ q` (`13`). -/ logQ : ℕ
  /-- Bit-width `log₂ p` (`10`). -/ logP : ℕ
  /-- Bit-width `log₂ T` (`4` or `6`). -/ logT : ℕ
  /-- Centered binomial parameter `μ`. -/ μ : ℕ
  /-- Diversifier byte length (`11`). -/ divLen : ℕ
  /-- Secret-key seed byte length (`32`). -/ skSize : ℕ
  /-- Public-key byte length (`n * ℓ * logP / 8 + 32`). -/ pkSize : ℕ
  /-- Ciphertext byte length (`n * ℓ * logP / 8 + n * logT / 8`). -/ ctSize : ℕ
  /-- Ring degree is positive. -/ hn : 0 < n
  /-- Module rank is positive. -/ hℓ : 0 < ℓ
  /-- Message bit-width is positive. -/ hlogT_pos : 0 < logT
  /-- Message bit-width is strictly below `logP`. -/ hlogT_lt_logP : logT < logP
  /-- Compressed modulus bit-width is strictly below `logQ`. -/ hlogP_lt_logQ : logP < logQ
  /-- Binomial parameter `μ` is positive. -/ hμ_pos : 0 < μ
  /-- Binomial parameter `μ` is even. -/ hμ_even : 2 ∣ μ
  /-- Packed public-key vector occupies whole bytes. -/ hdiv8_pk : 8 ∣ n * ℓ * logP
  /-- Packed message polynomial occupies whole bytes. -/ hdiv8_ct : 8 ∣ n * logT
  /-- Public-key size identity. -/ hpkSize : pkSize = n * ℓ * logP / 8 + 32
  /-- Ciphertext size identity. -/ hctSize : ctSize = n * ℓ * logP / 8 + n * logT / 8

namespace XiphosParams

variable (P : XiphosParams)

/-- Ring modulus `q = 2 ^ logQ`. -/
def q : ℕ := 2 ^ P.logQ
/-- Compressed vector modulus `p = 2 ^ logP`. -/
def p : ℕ := 2 ^ P.logP
/-- Ciphertext message-component modulus `T = 2 ^ logT`. -/
def T : ℕ := 2 ^ P.logT
/-- Bit shift `logQ - logP` used by `CompressToR10` (`3` in Kopis). -/
def shiftQP : ℕ := P.logQ - P.logP
/-- Bit shift `logP - logT` used by `CompressToRt` and decompression (`10 - t`). -/
def shiftPT : ℕ := P.logP - P.logT
/-- Rounding offset `h₁ = 2 ^ (logQ - logP - 1)` (`4` in Kopis, `vendor/kopis/src/pke.rs`). -/
def h1 : ℕ := 2 ^ (P.logQ - P.logP - 1)
/-- Decoding offset `h₂ = 2 ^ (logP - 2) - 2 ^ (logP - logT - 1) + h₁`. -/
def h2 : ℕ := 2 ^ (P.logP - 2) - 2 ^ (P.logP - P.logT - 1) + P.h1

/-- The ring modulus `q` is positive. -/
theorem q_pos : 0 < P.q := Nat.two_pow_pos P.logQ
/-- The compressed modulus `p` is positive. -/
theorem p_pos : 0 < P.p := Nat.two_pow_pos P.logP
/-- The message-component modulus `T` is positive. -/
theorem T_pos : 0 < P.T := Nat.two_pow_pos P.logT

/-- `NeZero` witness for `P.q`. -/
instance instNeZeroQ : NeZero P.q := ⟨Nat.ne_of_gt P.q_pos⟩
/-- `NeZero` witness for `P.p`. -/
instance instNeZeroP : NeZero P.p := ⟨Nat.ne_of_gt P.p_pos⟩
/-- `NeZero` witness for `P.T`. -/
instance instNeZeroT : NeZero P.T := ⟨Nat.ne_of_gt P.T_pos⟩
/-- `NeZero` witness for `P.n`. -/
instance instNeZeroN : NeZero P.n := ⟨Nat.ne_of_gt P.hn⟩
/-- `NeZero` witness for `P.ℓ`. -/
instance instNeZeroEll : NeZero P.ℓ := ⟨Nat.ne_of_gt P.hℓ⟩

/-- `logP ≥ 2`, from `0 < logT < logP`. -/
theorem two_le_logP : 2 ≤ P.logP := by have := P.hlogT_pos; have := P.hlogT_lt_logP; omega
/-- `logQ ≥ 3`, from `2 ≤ logP < logQ`. -/
theorem three_le_logQ : 3 ≤ P.logQ := by have := P.two_le_logP; have := P.hlogP_lt_logQ; omega
/-- `shiftQP` is positive. -/
theorem shiftQP_pos : 0 < P.shiftQP := by have := P.hlogP_lt_logQ; unfold shiftQP; omega
/-- `shiftPT` is positive. -/
theorem shiftPT_pos : 0 < P.shiftPT := by have := P.hlogT_lt_logP; unfold shiftPT; omega
/-- Strict ordering `T < p`. -/
theorem T_lt_p : P.T < P.p := Nat.pow_lt_pow_right (by omega) P.hlogT_lt_logP
/-- Strict ordering `p < q`. -/
theorem p_lt_q : P.p < P.q := Nat.pow_lt_pow_right (by omega) P.hlogP_lt_logQ

/-- Power-of-two factorization `q = 2 ^ shiftQP * p`. -/
theorem q_eq_shift_mul_p : P.q = 2 ^ P.shiftQP * P.p := by
  unfold q p shiftQP; rw [← Nat.pow_add]; congr 1; have := P.hlogP_lt_logQ; omega

/-- Power-of-two factorization `p = 2 ^ shiftPT * T`. -/
theorem p_eq_shift_mul_T : P.p = 2 ^ P.shiftPT * P.T := by
  unfold p T shiftPT; rw [← Nat.pow_add]; congr 1; have := P.hlogT_lt_logP; omega

/-- `2 ^ shiftQP = 2 * h1`. -/
theorem two_pow_shiftQP_eq_two_mul_h1 : 2 ^ P.shiftQP = 2 * P.h1 := by
  unfold shiftQP h1; rw [← Nat.pow_succ']; congr 1; have := P.hlogP_lt_logQ; omega
/-- `p = 2 * 2 ^ (logP - 1)`. -/
theorem p_eq_two_mul_half : P.p = 2 * 2 ^ (P.logP - 1) := by
  unfold p; rw [← Nat.pow_succ']; congr 1; have := P.two_le_logP; omega
/-- `p = 4 * 2 ^ (logP - 2)`. -/
theorem p_eq_four_mul_quarter : P.p = 4 * 2 ^ (P.logP - 2) := by
  unfold p; rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; have := P.two_le_logP; omega
/-- `q = 4 * 2 ^ (logQ - 2)`. -/
theorem q_eq_four_mul_quarter : P.q = 4 * 2 ^ (P.logQ - 2) := by
  unfold q; rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; have := P.three_le_logQ; omega
/-- Subtraction inside `h2` never underflows. -/
theorem half_shiftPT_le_quarter_p : 2 ^ (P.logP - P.logT - 1) ≤ 2 ^ (P.logP - 2) := by
  apply Nat.pow_le_pow_right (by omega); have := P.hlogT_pos; have := P.hlogT_lt_logP; omega

end XiphosParams

/-! ## Concrete parameter instances -/

/-- Concrete Xiphos-768 parameter set over Kopis-768 (`vendor/kopis/src/consts.rs`,
`ref/xiphos-zcash-prototype/crates/xiphos/src/lib.rs`). -/
def xiphos768Params : XiphosParams :=
  { n := 256, ℓ := 3, logQ := 13, logP := 10, logT := 4, μ := 8
    divLen := 11, skSize := 32, pkSize := 992, ctSize := 1088
    hn := by omega, hℓ := by omega, hlogT_pos := by omega
    hlogT_lt_logP := by omega, hlogP_lt_logQ := by omega, hμ_pos := by omega
    hμ_even := ⟨4, rfl⟩, hdiv8_pk := ⟨960, rfl⟩, hdiv8_ct := ⟨128, rfl⟩
    hpkSize := rfl, hctSize := rfl }

/-- Concrete Xiphos-1024 parameter set over Kopis-1024 (`vendor/kopis/src/consts.rs`). -/
def xiphos1024Params : XiphosParams :=
  { n := 256, ℓ := 4, logQ := 13, logP := 10, logT := 6, μ := 6
    divLen := 11, skSize := 32, pkSize := 1312, ctSize := 1472
    hn := by omega, hℓ := by omega, hlogT_pos := by omega
    hlogT_lt_logP := by omega, hlogP_lt_logQ := by omega, hμ_pos := by omega
    hμ_even := ⟨3, rfl⟩, hdiv8_pk := ⟨1280, rfl⟩, hdiv8_ct := ⟨192, rfl⟩
    hpkSize := rfl, hctSize := rfl }

/-- Bridge equation: Xiphos-768 ring modulus `q = 8192 = 2^13`. -/
theorem xiphos768Params_q : xiphos768Params.q = 8192 := rfl
/-- Bridge equation: Xiphos-768 compressed modulus `p = 1024 = 2^10`. -/
theorem xiphos768Params_p : xiphos768Params.p = 1024 := rfl
/-- Bridge equation: Xiphos-768 message modulus `T = 16 = 2^4`. -/
theorem xiphos768Params_T : xiphos768Params.T = 16 := rfl
/-- Bridge equation: Xiphos-768 rounding offset `h1 = 4`. -/
theorem xiphos768Params_h1 : xiphos768Params.h1 = 4 := rfl
/-- Bridge equation: Xiphos-768 decoding offset `h2 = 228`. -/
theorem xiphos768Params_h2 : xiphos768Params.h2 = 228 := rfl
/-- Bridge equation: Xiphos-1024 ring modulus `q = 8192 = 2^13`. -/
theorem xiphos1024Params_q : xiphos1024Params.q = 8192 := rfl
/-- Bridge equation: Xiphos-1024 compressed modulus `p = 1024 = 2^10`. -/
theorem xiphos1024Params_p : xiphos1024Params.p = 1024 := rfl
/-- Bridge equation: Xiphos-1024 message modulus `T = 64 = 2^6`. -/
theorem xiphos1024Params_T : xiphos1024Params.T = 64 := rfl
/-- Bridge equation: Xiphos-1024 rounding offset `h1 = 4`. -/
theorem xiphos1024Params_h1 : xiphos1024Params.h1 = 4 := rfl
/-- Bridge equation: Xiphos-1024 decoding offset `h2 = 252`. -/
theorem xiphos1024Params_h2 : xiphos1024Params.h2 = 252 := rfl

/-! ## TurboSHAKE domain-separation constants -/

/-- Kopis secret-key expansion separator (`0x01`, reused by drafted `XiphosExpandSecretKey`). -/
def DOMSEP_KGEXPAND : UInt8 := 0x01
/-- Kopis matrix generation separator (`0x02`). -/
def DOMSEP_GENMAT : UInt8 := 0x02
/-- Kopis secret-vector generation separator (`0x03`). -/
def DOMSEP_GENSEC : UInt8 := 0x03
/-- Kopis/Xiphos public-key hash separator (`0x04`). -/
def DOMSEP_PKHASH : UInt8 := 0x04
/-- Kopis/Xiphos Fujisaki–Okamoto hash separator (`0x05`). -/
def DOMSEP_FO : UInt8 := 0x05
/-- Kopis implicit-rejection separator (`0x06`). -/
def DOMSEP_NOREJECT : UInt8 := 0x06
/-- Xiphos diversified matrix-seed separator (`0x51`). -/
def DOMSEP_DIVERSIFY : UInt8 := 0x51
/-- Xiphos ciphertext hash separator (`0x52`). -/
def DOMSEP_CTHASH : UInt8 := 0x52
/-- Xiphos provisional shared-secret separator (`0x53`). -/
def DOMSEP_SHAREDSECRET : UInt8 := 0x53
/-- Xiphos fallback matrix-seed separator (`0x54`). -/
def DOMSEP_FALLBACK : UInt8 := 0x54

/-- The six Kopis TurboSHAKE domain separators (`0x01`–`0x06`). -/
def kopisDomSeps : List UInt8 :=
  [DOMSEP_KGEXPAND, DOMSEP_GENMAT, DOMSEP_GENSEC, DOMSEP_PKHASH, DOMSEP_FO, DOMSEP_NOREJECT]
/-- The four Xiphos-specific TurboSHAKE domain separators (`0x51`–`0x54`). -/
def xiphosDomSeps : List UInt8 :=
  [DOMSEP_DIVERSIFY, DOMSEP_CTHASH, DOMSEP_SHAREDSECRET, DOMSEP_FALLBACK]
/-- All ten Kopis and Xiphos domain separators. -/
def allDomSeps : List UInt8 := kopisDomSeps ++ xiphosDomSeps

/-- Valid TurboSHAKE domain-separation byte range `0x01 ≤ d ≤ 0x7f` (RFC 9861). -/
abbrev IsValidTurboShakeDomSep (d : UInt8) : Prop := 0x01 ≤ d ∧ d ≤ 0x7f

/-- Every Kopis and Xiphos domain separator lies in `0x01..=0x7f`. -/
theorem allDomSeps_valid : ∀ d ∈ allDomSeps, IsValidTurboShakeDomSep d := by decide
/-- **Pairwise distinctness.** All ten Kopis and Xiphos domain separators are distinct. -/
theorem allDomSeps_nodup : allDomSeps.Nodup := by decide
/-- The four Xiphos domain separators are pairwise distinct. -/
theorem xiphosDomSeps_nodup : xiphosDomSeps.Nodup := by decide
/-- The six Kopis domain separators are pairwise distinct. -/
theorem kopisDomSeps_nodup : kopisDomSeps.Nodup := by decide
/-- Xiphos-specific domain separators are disjoint from Kopis domain separators. -/
theorem xiphosDomSeps_disjoint_kopisDomSeps :
    ∀ x ∈ xiphosDomSeps, ∀ k ∈ kopisDomSeps, x ≠ k := by decide

/-! ## Finding F-01: `DOMSEP_KGEXPAND` collision and separation

Drafted `XiphosExpandSecretKey` reuses Kopis's `DOMSEP_KGEXPAND` on `sk || ℓ`, so a published
Kopis public key exposes `mat_seed` and links Xiphos diversified keys (`FINDINGS.md`, F-01).
-/

/-- Domain-separated `TurboSHAKE256` query `(domsep, input)`. -/
structure XofQuery where
  /-- TurboSHAKE domain-separation byte. -/
  domsep : UInt8
  /-- Input byte string. -/
  input : List UInt8
  deriving DecidableEq

/-- Key-expansion input `sk || (ℓ as u8)`. -/
def kgExpandInput (sk : List UInt8) (ℓ : UInt8) : List UInt8 := sk ++ [ℓ]
/-- Kopis `ExpandSecretKey` XOF query (`DOMSEP_KGEXPAND`, `sk || ℓ`). -/
def kopisKgExpandQuery (sk : List UInt8) (ℓ : UInt8) : XofQuery :=
  { domsep := DOMSEP_KGEXPAND, input := kgExpandInput sk ℓ }
/-- Drafted `XiphosExpandSecretKey` XOF query (reuses `DOMSEP_KGEXPAND`). -/
def xiphosKgExpandQueryDrafted (sk : List UInt8) (ℓ : UInt8) : XofQuery :=
  { domsep := DOMSEP_KGEXPAND, input := kgExpandInput sk ℓ }
/-- Separated Xiphos key-expansion XOF query with dedicated separator `domsep`. -/
def xiphosKgExpandQuerySeparated (domsep : UInt8) (sk : List UInt8) (ℓ : UInt8) : XofQuery :=
  { domsep := domsep, input := kgExpandInput sk ℓ }
/-- `mat_seed` output of Kopis key expansion. -/
def kopisExpandMatSeed {α : Type*} (xofMatSeed : XofQuery → α) (sk : List UInt8) (ℓ : UInt8) : α :=
  xofMatSeed (kopisKgExpandQuery sk ℓ)
/-- `mat_seed` output of drafted Xiphos key expansion. -/
def xiphosExpandMatSeed {α : Type*} (xofMatSeed : XofQuery → α) (sk : List UInt8) (ℓ : UInt8) : α :=
  xofMatSeed (xiphosKgExpandQueryDrafted sk ℓ)
/-- Diversified matrix seed `ρ_d = TurboSHAKE256(mat_seed || d, 32, DOMSEP_DIVERSIFY)`. -/
def deriveDiversifiedRho {α : Type*} (xofRho : XofQuery → α)
    (matSeedBytes d : List UInt8) : α :=
  xofRho { domsep := DOMSEP_DIVERSIFY, input := matSeedBytes ++ d }

/-- **Finding F-01 (`mat_seed` collision).** Drafted Xiphos and Kopis produce the exact same
`mat_seed` for any shared secret key `sk` and rank `ℓ`. -/
theorem f01_kopis_xiphos_matSeed_eq {α : Type*} (xofMatSeed : XofQuery → α)
    (sk : List UInt8) (ℓ : UInt8) :
    xiphosExpandMatSeed xofMatSeed sk ℓ = kopisExpandMatSeed xofMatSeed sk ℓ := rfl

/-- **Finding F-01 (linkability).** Reading `mat_seed` from a published Kopis public key lets an
observer compute the diversified matrix seed `ρ_d` of the corresponding Xiphos public key. -/
theorem f01_kopis_pk_links_xiphos_rho {α : Type*}
    (xofMatSeed : XofQuery → List UInt8) (xofRho : XofQuery → α)
    (sk : List UInt8) (ℓ : UInt8) (d : List UInt8) :
    deriveDiversifiedRho xofRho (kopisExpandMatSeed xofMatSeed sk ℓ) d =
      deriveDiversifiedRho xofRho (xiphosExpandMatSeed xofMatSeed sk ℓ) d := rfl

/-- **Finding F-01 remediation.** Any dedicated separator `domsep ≠ DOMSEP_KGEXPAND` makes the
Xiphos key-expansion query distinct from Kopis's. -/
theorem f01_distinct_domsep_separates_queries (domsep : UInt8) (hsep : domsep ≠ DOMSEP_KGEXPAND)
    (sk : List UInt8) (ℓ : UInt8) :
    xiphosKgExpandQuerySeparated domsep sk ℓ ≠ kopisKgExpandQuery sk ℓ :=
  fun heq => hsep (congrArg XofQuery.domsep heq)

/-- An injective key-expansion XOF with `domsep ≠ DOMSEP_KGEXPAND` separates Kopis and Xiphos
`mat_seed` values for the same secret key `sk`. -/
theorem f01_distinct_domsep_separates_matSeed {α : Type*} (xofMatSeed : XofQuery → α)
    (hinj : Function.Injective xofMatSeed)
    (domsep : UInt8) (hsep : domsep ≠ DOMSEP_KGEXPAND)
    (sk : List UInt8) (ℓ : UInt8) :
    xofMatSeed (xiphosKgExpandQuerySeparated domsep sk ℓ) ≠
      kopisExpandMatSeed xofMatSeed sk ℓ :=
  fun heq => f01_distinct_domsep_separates_queries domsep hsep sk ℓ (hinj heq)

end Xiphos
