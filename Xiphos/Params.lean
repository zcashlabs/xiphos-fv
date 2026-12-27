module

public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
# Kopis and Xiphos parameters, domain separators, and F-01 separation

This module defines the parameter structure `XiphosParams` shared by the Kopis PKE layer and the
Xiphos KEM layer, concrete parameter sets for Xiphos-768 and Xiphos-1024, all Kopis and Xiphos
TurboSHAKE domain-separation bytes, and the algebraic F-01 key-expansion collision and separation
lemmas.

## What is here

* `XiphosParams`: abstract parameter record (`n`, `ℓ`, `logQ`, `logP`, `logT`, `μ`, `divLen`,
  `skSize`, `pkSize`, `ctSize`) with well-formedness witnesses and derived power-of-two moduli
  `q = 2 ^ logQ`, `p = 2 ^ logP`, `T = 2 ^ logT`, bit shifts, and rounding constants `h1`, `h2`.
* `xiphos768Params`, `xiphos1024Params`: concrete instances matching Kopis-768 / Kopis-1024
  (`vendor/kopis/src/consts.rs`, `vendor/kopis/src/impls.rs`) and `docs/draft-str4d-xiphos.md`
  with the 11-byte Zcash diversifier (`ref/xiphos-zcash-prototype/crates/xiphos/src/lib.rs`).
* Kopis (`0x01`–`0x06`) and Xiphos (`0x51`–`0x54`) `DOMSEP_*` constants, RFC 9861 range proofs,
  and pairwise distinctness (`allDomSeps_nodup`, `xiphosDomSeps_disjoint_kopisDomSeps`).
* Finding F-01 (`ref/xiphos-zcash-prototype/FINDINGS.md`): `f01_kopis_xiphos_matSeed_eq` and
  `f01_kopis_pk_links_xiphos_rho` show that reusing `DOMSEP_KGEXPAND` yields identical `mat_seed`
  values across Kopis and Xiphos for a shared secret key, enabling public-key linkability from a
  published Kopis public key; `f01_distinct_domsep_separates_queries` shows that a distinct Xiphos
  key-expansion separator eliminates the XOF input collision.
-/

namespace Xiphos

/-! ## Parameter structure -/

/-- Parameter set for a Xiphos instantiation over a Kopis PKE parameter set.

Each field is explicit (no defaults) and matches `docs/draft-str4d-xiphos.md` (§ Parameters) and
`vendor/kopis/src/consts.rs`. Derived moduli are `q = 2 ^ logQ`, `p = 2 ^ logP`, and
`T = 2 ^ logT`. -/
structure XiphosParams where
  /-- Polynomial ring degree `n` in `ℤ[X] / (X^n + 1)` (`RING_DEG = 256` in Kopis). -/
  n : ℕ
  /-- Module rank `ℓ` (3 for Kopis-768, 4 for Kopis-1024). -/
  ℓ : ℕ
  /-- Bit-width `log₂ q` of the ring modulus `q` (13 in Kopis). -/
  logQ : ℕ
  /-- Bit-width `log₂ p` of the public-key and ciphertext-vector modulus `p` (10 in Kopis). -/
  logP : ℕ
  /-- Bit-width `log₂ T` of the ciphertext message-component modulus `T` (4 or 6 in Kopis). -/
  logT : ℕ
  /-- Centered binomial distribution parameter `μ`; secret coefficients lie in `[-μ/2, μ/2]`. -/
  μ : ℕ
  /-- Diversifier length `DIVERSIFIER_SIZE` in bytes (11 in the Zcash integration). -/
  divLen : ℕ
  /-- Secret-key seed length `SK_SIZE` in bytes (32 in Kopis and Xiphos). -/
  skSize : ℕ
  /-- Public-key byte length `PK_SIZE = n * ℓ * logP / 8 + 32`. -/
  pkSize : ℕ
  /-- Ciphertext byte length `CT_SIZE = n * ℓ * logP / 8 + n * logT / 8`. -/
  ctSize : ℕ
  /-- Ring degree is positive. -/
  hn : 0 < n
  /-- Module rank is positive. -/
  hℓ : 0 < ℓ
  /-- Ciphertext message bit-width is positive. -/
  hlogT_pos : 0 < logT
  /-- Message bit-width is strictly smaller than `logP`. -/
  hlogT_lt_logP : logT < logP
  /-- Public-key bit-width is strictly smaller than `logQ`. -/
  hlogP_lt_logQ : logP < logQ
  /-- Binomial parameter `μ` is positive. -/
  hμ_pos : 0 < μ
  /-- Binomial parameter `μ` is even so `μ / 2` is an exact integer half-width. -/
  hμ_even : 2 ∣ μ
  /-- Packed public-key vector occupies a whole number of bytes. -/
  hdiv8_pk : 8 ∣ n * ℓ * logP
  /-- Packed ciphertext message polynomial occupies a whole number of bytes. -/
  hdiv8_ct : 8 ∣ n * logT
  /-- Public-key size equals packed `VecR_p` bytes plus the 32-byte matrix seed. -/
  hpkSize : pkSize = n * ℓ * logP / 8 + 32
  /-- Ciphertext size equals packed `VecR_p` bytes plus packed `R_T` bytes. -/
  hctSize : ctSize = n * ℓ * logP / 8 + n * logT / 8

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

/-- Bit shift `logP - logT` used by `CompressToRt` and ciphertext decompression (`10 - t`). -/
def shiftPT : ℕ := P.logP - P.logT

/-- Rounding offset `h₁ = 2 ^ (logQ - logP - 1)` added before right-shifting in `CompressToR10`
and `CompressToRt` (`4` in Kopis, `vendor/kopis/src/pke.rs`). -/
def h1 : ℕ := 2 ^ (P.logQ - P.logP - 1)

/-- Decoding offset `h₂ = 2 ^ (logP - 2) - 2 ^ (logP - logT - 1) + h₁` added before extracting the
top bit in `DecodeMsg` (`vendor/kopis/src/pke.rs`). -/
def h2 : ℕ := 2 ^ (P.logP - 2) - 2 ^ (P.logP - P.logT - 1) + P.h1

/-- The ring modulus `q` is positive. -/
theorem q_pos : 0 < P.q := Nat.two_pow_pos P.logQ

/-- The compressed modulus `p` is positive. -/
theorem p_pos : 0 < P.p := Nat.two_pow_pos P.logP

/-- The message-component modulus `T` is positive. -/
theorem T_pos : 0 < P.T := Nat.two_pow_pos P.logT

/-- `NeZero` witness for `P.q`, enabling `ZMod P.q` instances downstream. -/
instance instNeZeroQ : NeZero P.q := ⟨Nat.ne_of_gt P.q_pos⟩

/-- `NeZero` witness for `P.p`, enabling `ZMod P.p` instances downstream. -/
instance instNeZeroP : NeZero P.p := ⟨Nat.ne_of_gt P.p_pos⟩

/-- `NeZero` witness for `P.T`, enabling `ZMod P.T` instances downstream. -/
instance instNeZeroT : NeZero P.T := ⟨Nat.ne_of_gt P.T_pos⟩

/-- `NeZero` witness for the ring degree `P.n`. -/
instance instNeZeroN : NeZero P.n := ⟨Nat.ne_of_gt P.hn⟩

/-- `NeZero` witness for the module rank `P.ℓ`. -/
instance instNeZeroEll : NeZero P.ℓ := ⟨Nat.ne_of_gt P.hℓ⟩

/-- `logP ≥ 2`, following from `0 < logT < logP`. -/
theorem two_le_logP : 2 ≤ P.logP := by
  have := P.hlogT_pos
  have := P.hlogT_lt_logP
  omega

/-- `logQ ≥ 3`, following from `2 ≤ logP < logQ`. -/
theorem three_le_logQ : 3 ≤ P.logQ := by
  have := P.two_le_logP
  have := P.hlogP_lt_logQ
  omega

/-- The `q → p` bit shift `shiftQP` is at least `1`. -/
theorem shiftQP_pos : 0 < P.shiftQP := by
  unfold shiftQP
  have := P.hlogP_lt_logQ
  omega

/-- The `p → T` bit shift `shiftPT` is at least `1`. -/
theorem shiftPT_pos : 0 < P.shiftPT := by
  unfold shiftPT
  have := P.hlogT_lt_logP
  omega

/-- Strict ordering `T < p` between ciphertext message and vector moduli. -/
theorem T_lt_p : P.T < P.p := Nat.pow_lt_pow_right (by omega) P.hlogT_lt_logP

/-- Strict ordering `p < q` between compressed and full ring moduli. -/
theorem p_lt_q : P.p < P.q := Nat.pow_lt_pow_right (by omega) P.hlogP_lt_logQ

/-- Exact power-of-two factorization `q = 2 ^ shiftQP * p`. -/
theorem q_eq_shift_mul_p : P.q = 2 ^ P.shiftQP * P.p := by
  unfold q p shiftQP
  rw [← Nat.pow_add]
  congr 1
  have := P.hlogP_lt_logQ
  omega

/-- Exact power-of-two factorization `p = 2 ^ shiftPT * T`. -/
theorem p_eq_shift_mul_T : P.p = 2 ^ P.shiftPT * P.T := by
  unfold p T shiftPT
  rw [← Nat.pow_add]
  congr 1
  have := P.hlogT_lt_logP
  omega

/-- `2 ^ shiftQP = 2 * h1`, relating the `q → p` scaling factor to the rounding constant `h1`. -/
theorem two_pow_shiftQP_eq_two_mul_h1 : 2 ^ P.shiftQP = 2 * P.h1 := by
  unfold shiftQP h1
  have h : P.logQ - P.logP = (P.logQ - P.logP - 1) + 1 := by
    have := P.hlogP_lt_logQ
    omega
  conv_lhs => rw [h]
  rw [Nat.pow_succ, Nat.mul_comm]

/-- `p = 2 * 2 ^ (logP - 1)`, exposing the half-modulus `p / 2` used in message encoding. -/
theorem p_eq_two_mul_half : P.p = 2 * 2 ^ (P.logP - 1) := by
  unfold p
  have h : P.logP = (P.logP - 1) + 1 := by
    have := P.two_le_logP
    omega
  conv_lhs => rw [h]
  rw [Nat.pow_succ, Nat.mul_comm]

/-- `p = 4 * 2 ^ (logP - 2)`, exposing the quarter-modulus `p / 4` used in decoding bounds. -/
theorem p_eq_four_mul_quarter : P.p = 4 * 2 ^ (P.logP - 2) := by
  unfold p
  have h : P.logP = (P.logP - 2) + 2 := by
    have := P.two_le_logP
    omega
  conv_lhs => rw [h]
  rw [Nat.pow_add, Nat.mul_comm]

/-- `q = 4 * 2 ^ (logQ - 2)`, exposing the quarter-modulus `q / 4` used in `R_q` noise bounds. -/
theorem q_eq_four_mul_quarter : P.q = 4 * 2 ^ (P.logQ - 2) := by
  unfold q
  have h : P.logQ = (P.logQ - 2) + 2 := by
    have := P.three_le_logQ
    omega
  conv_lhs => rw [h]
  rw [Nat.pow_add, Nat.mul_comm]

/-- The subtraction inside `h2` never underflows: `2 ^ (logP - logT - 1) ≤ 2 ^ (logP - 2)`. -/
theorem half_shiftPT_le_quarter_p : 2 ^ (P.logP - P.logT - 1) ≤ 2 ^ (P.logP - 2) := by
  apply Nat.pow_le_pow_right (by omega)
  have := P.hlogT_pos
  have := P.hlogT_lt_logP
  omega

end XiphosParams

/-! ## Concrete parameter instances -/

/-- Concrete Xiphos-768 parameter set over Kopis-768 (`n = 256`, `ℓ = 3`, `q = 2^13`, `p = 2^10`,
`T = 2^4`, `μ = 8`, `divLen = 11`, `skSize = 32`, `pkSize = 992`, `ctSize = 1088`).

Matches `vendor/kopis/src/consts.rs`, `vendor/kopis/src/impls.rs` (`kopis768`), and
`ref/xiphos-zcash-prototype/crates/xiphos/src/lib.rs` (`params`). -/
def xiphos768Params : XiphosParams where
  n := 256
  ℓ := 3
  logQ := 13
  logP := 10
  logT := 4
  μ := 8
  divLen := 11
  skSize := 32
  pkSize := 992
  ctSize := 1088
  hn := by omega
  hℓ := by omega
  hlogT_pos := by omega
  hlogT_lt_logP := by omega
  hlogP_lt_logQ := by omega
  hμ_pos := by omega
  hμ_even := ⟨4, rfl⟩
  hdiv8_pk := ⟨960, rfl⟩
  hdiv8_ct := ⟨128, rfl⟩
  hpkSize := rfl
  hctSize := rfl

/-- Concrete Xiphos-1024 parameter set over Kopis-1024 (`n = 256`, `ℓ = 4`, `q = 2^13`, `p = 2^10`,
`T = 2^6`, `μ = 6`, `divLen = 11`, `skSize = 32`, `pkSize = 1312`, `ctSize = 1472`).

Matches `vendor/kopis/src/consts.rs` and `vendor/kopis/src/impls.rs` (`kopis1024`) paired with
the 11-byte Zcash diversifier length. -/
def xiphos1024Params : XiphosParams where
  n := 256
  ℓ := 4
  logQ := 13
  logP := 10
  logT := 6
  μ := 6
  divLen := 11
  skSize := 32
  pkSize := 1312
  ctSize := 1472
  hn := by omega
  hℓ := by omega
  hlogT_pos := by omega
  hlogT_lt_logP := by omega
  hlogP_lt_logQ := by omega
  hμ_pos := by omega
  hμ_even := ⟨3, rfl⟩
  hdiv8_pk := ⟨1280, rfl⟩
  hdiv8_ct := ⟨192, rfl⟩
  hpkSize := rfl
  hctSize := rfl

/-- Bridge equation: Xiphos-768 ring modulus `q = 8192 = 2^13`. -/
theorem xiphos768Params_q : xiphos768Params.q = 8192 := rfl

/-- Bridge equation: Xiphos-768 compressed modulus `p = 1024 = 2^10`. -/
theorem xiphos768Params_p : xiphos768Params.p = 1024 := rfl

/-- Bridge equation: Xiphos-768 message modulus `T = 16 = 2^4`. -/
theorem xiphos768Params_T : xiphos768Params.T = 16 := rfl

/-- Bridge equation: Xiphos-768 rounding offset `h1 = 4`. -/
theorem xiphos768Params_h1 : xiphos768Params.h1 = 4 := rfl

/-- Bridge equation: Xiphos-768 decoding offset `h2 = 228 = 2^8 - 2^5 + 4`. -/
theorem xiphos768Params_h2 : xiphos768Params.h2 = 228 := rfl

/-- Bridge equation: Xiphos-1024 ring modulus `q = 8192 = 2^13`. -/
theorem xiphos1024Params_q : xiphos1024Params.q = 8192 := rfl

/-- Bridge equation: Xiphos-1024 compressed modulus `p = 1024 = 2^10`. -/
theorem xiphos1024Params_p : xiphos1024Params.p = 1024 := rfl

/-- Bridge equation: Xiphos-1024 message modulus `T = 64 = 2^6`. -/
theorem xiphos1024Params_T : xiphos1024Params.T = 64 := rfl

/-- Bridge equation: Xiphos-1024 rounding offset `h1 = 4`. -/
theorem xiphos1024Params_h1 : xiphos1024Params.h1 = 4 := rfl

/-- Bridge equation: Xiphos-1024 decoding offset `h2 = 252 = 2^8 - 2^3 + 4`. -/
theorem xiphos1024Params_h2 : xiphos1024Params.h2 = 252 := rfl

/-! ## TurboSHAKE domain-separation constants -/

/-- Kopis domain separator for secret-key expansion (`DOMSEP_KGEXPAND = 0x01`,
`vendor/kopis/src/consts.rs`). Reused by drafted `XiphosExpandSecretKey`
(`docs/draft-str4d-xiphos.md`, § Key Generation). -/
def DOMSEP_KGEXPAND : UInt8 := 0x01

/-- Kopis domain separator for matrix generation (`DOMSEP_GENMAT = 0x02`,
`vendor/kopis/src/consts.rs`). -/
def DOMSEP_GENMAT : UInt8 := 0x02

/-- Kopis domain separator for secret-vector generation (`DOMSEP_GENSEC = 0x03`,
`vendor/kopis/src/consts.rs`). -/
def DOMSEP_GENSEC : UInt8 := 0x03

/-- Kopis domain separator for public-key hashing (`DOMSEP_PKHASH = 0x04`,
`vendor/kopis/src/consts.rs`). Reused by Xiphos (`docs/draft-str4d-xiphos.md`). -/
def DOMSEP_PKHASH : UInt8 := 0x04

/-- Kopis domain separator for the Fujisaki–Okamoto hash (`DOMSEP_FO = 0x05`,
`vendor/kopis/src/consts.rs`). Reused by Xiphos (`docs/draft-str4d-xiphos.md`). -/
def DOMSEP_FO : UInt8 := 0x05

/-- Kopis domain separator for implicit-rejection key derivation (`DOMSEP_NOREJECT = 0x06`,
`vendor/kopis/src/consts.rs`). -/
def DOMSEP_NOREJECT : UInt8 := 0x06

/-- Xiphos domain separator for diversified matrix-seed derivation (`DOMSEP_DIVERSIFY = 0x51`,
`docs/draft-str4d-xiphos.md`, § Constants). -/
def DOMSEP_DIVERSIFY : UInt8 := 0x51

/-- Xiphos domain separator for ciphertext hashing (`DOMSEP_CTHASH = 0x52`,
`docs/draft-str4d-xiphos.md`, § Constants). -/
def DOMSEP_CTHASH : UInt8 := 0x52

/-- Xiphos domain separator for provisional shared-secret derivation (`DOMSEP_SHAREDSECRET = 0x53`,
`docs/draft-str4d-xiphos.md`, § Constants). -/
def DOMSEP_SHAREDSECRET : UInt8 := 0x53

/-- Xiphos domain separator for fallback matrix-seed derivation (`DOMSEP_FALLBACK = 0x54`,
`docs/draft-str4d-xiphos.md`, § Constants). -/
def DOMSEP_FALLBACK : UInt8 := 0x54

/-- Complete list of the six Kopis TurboSHAKE domain separators (`0x01`–`0x06`). -/
def kopisDomSeps : List UInt8 :=
  [DOMSEP_KGEXPAND, DOMSEP_GENMAT, DOMSEP_GENSEC, DOMSEP_PKHASH, DOMSEP_FO, DOMSEP_NOREJECT]

/-- Complete list of the four Xiphos-specific TurboSHAKE domain separators (`0x51`–`0x54`). -/
def xiphosDomSeps : List UInt8 :=
  [DOMSEP_DIVERSIFY, DOMSEP_CTHASH, DOMSEP_SHAREDSECRET, DOMSEP_FALLBACK]

/-- Combined list of all ten Kopis and Xiphos domain separators. -/
def allDomSeps : List UInt8 := kopisDomSeps ++ xiphosDomSeps

/-- Valid TurboSHAKE domain-separation byte range `0x01 ≤ d ≤ 0x7f` (RFC 9861). -/
abbrev IsValidTurboShakeDomSep (d : UInt8) : Prop :=
  0x01 ≤ d ∧ d ≤ 0x7f

/-- Every Kopis and Xiphos domain separator lies in the valid TurboSHAKE range `0x01..=0x7f`. -/
theorem allDomSeps_valid : ∀ d ∈ allDomSeps, IsValidTurboShakeDomSep d := by
  decide

/-- **Pairwise distinctness of all Kopis and Xiphos domain separators.** The six Kopis separators
(`0x01`–`0x06`) and four Xiphos separators (`0x51`–`0x54`) contain no duplicates. -/
theorem allDomSeps_nodup : allDomSeps.Nodup := by
  decide

/-- The four Xiphos domain separators are pairwise distinct. -/
theorem xiphosDomSeps_nodup : xiphosDomSeps.Nodup := by
  decide

/-- The six Kopis domain separators are pairwise distinct. -/
theorem kopisDomSeps_nodup : kopisDomSeps.Nodup := by
  decide

/-- Every Xiphos-specific domain separator is distinct from every Kopis domain separator. -/
theorem xiphosDomSeps_disjoint_kopisDomSeps :
    ∀ x ∈ xiphosDomSeps, ∀ k ∈ kopisDomSeps, x ≠ k := by
  decide

/-! ## Finding F-01: Kopis/Xiphos `DOMSEP_KGEXPAND` collision and separation

In `docs/draft-str4d-xiphos.md` (§ Key Generation), `XiphosExpandSecretKey` invokes
`TurboSHAKE256(sk || (ℓ as u8), 96, DOMSEP_KGEXPAND)` — the exact domain separator and input
used by Kopis `ExpandSecretKey` (`vendor/kopis/src/pke.rs`). Kopis publishes `mat_seed` as the
last 32 bytes of its public key, whereas Xiphos relies on `mat_seed` staying secret to prevent
linking diversified keys (`ref/xiphos-zcash-prototype/FINDINGS.md`, F-01).
-/

/-- Domain-separated XOF query tuple `(domsep, input)` passed to `TurboSHAKE256`. -/
structure XofQuery where
  /-- TurboSHAKE domain-separation byte. -/
  domsep : UInt8
  /-- Input byte string. -/
  input : List UInt8
  deriving DecidableEq

/-- Input byte string `sk || (ℓ as u8)` passed to key expansion in both Kopis and Xiphos. -/
def kgExpandInput (sk : List UInt8) (ℓ : UInt8) : List UInt8 :=
  sk ++ [ℓ]

/-- Key-expansion XOF query made by Kopis `ExpandSecretKey` (`DOMSEP_KGEXPAND`, `sk || ℓ`). -/
def kopisKgExpandQuery (sk : List UInt8) (ℓ : UInt8) : XofQuery :=
  { domsep := DOMSEP_KGEXPAND, input := kgExpandInput sk ℓ }

/-- Key-expansion XOF query made by drafted `XiphosExpandSecretKey` (reuses `DOMSEP_KGEXPAND`). -/
def xiphosKgExpandQueryDrafted (sk : List UInt8) (ℓ : UInt8) : XofQuery :=
  { domsep := DOMSEP_KGEXPAND, input := kgExpandInput sk ℓ }

/-- Key-expansion XOF query using a dedicated Xiphos separator `domsep`. -/
def xiphosKgExpandQuerySeparated (domsep : UInt8) (sk : List UInt8) (ℓ : UInt8) : XofQuery :=
  { domsep := domsep, input := kgExpandInput sk ℓ }

/-- `mat_seed` extracted from the key-expansion XOF output in Kopis. -/
def kopisExpandMatSeed {α : Type*} (xofMatSeed : XofQuery → α) (sk : List UInt8) (ℓ : UInt8) : α :=
  xofMatSeed (kopisKgExpandQuery sk ℓ)

/-- `mat_seed` extracted from the key-expansion XOF output in drafted Xiphos. -/
def xiphosExpandMatSeed {α : Type*} (xofMatSeed : XofQuery → α) (sk : List UInt8) (ℓ : UInt8) :
    α :=
  xofMatSeed (xiphosKgExpandQueryDrafted sk ℓ)

/-- Diversified matrix seed `ρ_d = TurboSHAKE256(mat_seed || d, 32, DOMSEP_DIVERSIFY)`. -/
def deriveDiversifiedRho {α : Type*} (xofRho : XofQuery → α)
    (matSeedBytes : List UInt8) (d : List UInt8) : α :=
  xofRho { domsep := DOMSEP_DIVERSIFY, input := matSeedBytes ++ d }

/-- **Finding F-01 (`mat_seed` collision under reused `DOMSEP_KGEXPAND`).** For any XOF
instantiation `xofMatSeed`, secret key `sk`, and rank byte `ℓ`, drafted `XiphosExpandSecretKey`
produces the exact same `mat_seed` as Kopis `ExpandSecretKey`. -/
theorem f01_kopis_xiphos_matSeed_eq {α : Type*} (xofMatSeed : XofQuery → α)
    (sk : List UInt8) (ℓ : UInt8) :
    xiphosExpandMatSeed xofMatSeed sk ℓ = kopisExpandMatSeed xofMatSeed sk ℓ := rfl

/-- **Finding F-01 (public-key linkability from a published Kopis public key).** If one secret key
`sk` is used in both Kopis and drafted Xiphos, an observer reading `mat_seed` from the published
Kopis public key computes the exact diversified matrix seed `ρ_d` published in the last 32 bytes
of the Xiphos public key for any known diversifier `d`. -/
theorem f01_kopis_pk_links_xiphos_rho {α : Type*}
    (xofMatSeed : XofQuery → List UInt8) (xofRho : XofQuery → α)
    (sk : List UInt8) (ℓ : UInt8) (d : List UInt8) :
    deriveDiversifiedRho xofRho (kopisExpandMatSeed xofMatSeed sk ℓ) d =
      deriveDiversifiedRho xofRho (xiphosExpandMatSeed xofMatSeed sk ℓ) d := rfl

/-- **Finding F-01 remediation (domain separation eliminates the XOF query collision).** Using any
dedicated Xiphos key-expansion separator `domsep ≠ DOMSEP_KGEXPAND` makes the Xiphos key-expansion
query distinct from the Kopis key-expansion query for every `sk` and `ℓ`. -/
theorem f01_distinct_domsep_separates_queries (domsep : UInt8) (hsep : domsep ≠ DOMSEP_KGEXPAND)
    (sk : List UInt8) (ℓ : UInt8) :
    xiphosKgExpandQuerySeparated domsep sk ℓ ≠ kopisKgExpandQuery sk ℓ := by
  intro heq
  exact hsep (congrArg XofQuery.domsep heq)

/-- If the key-expansion XOF is injective on queries (or modelled as independent outputs on distinct
domain-separated inputs), a dedicated separator `domsep ≠ DOMSEP_KGEXPAND` prevents `mat_seed`
equality across Kopis and Xiphos for the same secret key `sk`. -/
theorem f01_distinct_domsep_separates_matSeed {α : Type*} (xofMatSeed : XofQuery → α)
    (hinj : Function.Injective xofMatSeed)
    (domsep : UInt8) (hsep : domsep ≠ DOMSEP_KGEXPAND)
    (sk : List UInt8) (ℓ : UInt8) :
    xofMatSeed (xiphosKgExpandQuerySeparated domsep sk ℓ) ≠
      kopisExpandMatSeed xofMatSeed sk ℓ := by
  intro heq
  exact f01_distinct_domsep_separates_queries domsep hsep sk ℓ (hinj heq)

end Xiphos
