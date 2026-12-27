module

public import Mathlib.Tactic.NormNum
public import Xiphos.Params
public import Xiphos.Security.Model
public import Xiphos.Security.Game01
public import Xiphos.Security.Game12
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234
public import Xiphos.Security.Unlinkability
public import Xiphos.Security.QROMBounds

@[expose] public section

/-!
# Concrete security capstones for Xiphos-768 and Xiphos-1024

This module specializes the abstract classical-ROM, Decision-MLWR, AEAD IND-CPA, and Berik U-12
zero-`s` leakage reductions to the deployed literal parameters of **Xiphos-768** and
**Xiphos-1024** at `M = 10^6` diversified public keys per secret key, 256-bit hashes and seeds
(`2^256`), Kopis honest decryption failure rates `δ_768 = 2⁻¹³⁶` and `δ_1024 = 2⁻¹⁶⁵`, and
deployed query budgets `(qH = 2^48, qD = 2^32)` and `(qH = 2^64, qD = 2^40)`.

## Bridge equations and capstones

* **Bridge equations** (`xiphos768_param_literals`, `xiphos1024_param_literals`,
  `xiphos768_seed_card_eq`, `xiphos1024_seed_card_eq`, `xiphos768_samples_eq`,
  `xiphos1024_samples_eq`, `xiphos768_unlink_samples_eq`, `xiphos1024_unlink_samples_eq`): tie
  abstract parameter definitions (`XiphosParams`, `mlwrScalarSamples`) to the deployed literals
  in the capstone statements.
* **Theorem 1 concrete capstones** (`xiphos768_u12_zero_s_leakage_capstone`,
  `xiphos1024_u12_zero_s_leakage_capstone`): Berik U-12 zero-`s` leakage at `M = 10^6` and
  `δ_DFR = 2⁻¹³⁶` / `2⁻¹⁶⁵` even when the adversary holds classical `ivk_c`.
* **Unlinkability capstones** (`xiphos768_unlinkability_capstone`,
  `xiphos1024_unlinkability_capstone`): `M = 10^6` diversified public-key unlinkability via two
  one-shot `(10^6 + 1)`-block Decision-MLWR hops (zero factor-of-`M` loss; `768000768` /
  `1024001024` scalar LWR samples) plus the `2 * q / 2^256` ROM `mat_seed`-hit bound.
* **Bundled per-hop IND-CCA2 + U-12 capstones** (`xiphos768_rom_ind_cca2_u12_capstone`,
  `xiphos1024_rom_ind_cca2_u12_capstone`): state the conjunction of the three proven per-hop
  classical-ROM bounds (Game 0 → 1, Game 1 → 2 / U-12, and Games 2 → 3 → 4) at `M = 10^6` and
  `2^256` for separate per-hop adversaries (`A01`, `A12`, `A2`), paired with the algebraic sum
  `rom_dfr_hop_sum_eq`. Unifying `A01`/`A12`/`A2` into a single end-to-end adversary
  distribution chained by one `pmfDist` triangle inequality across all five games remains an
  explicit wiring boundary.
* **Concrete finite-security evaluations** (`xiphos768_finite_security`,
  `xiphos1024_finite_security`): numerical evaluation of the classical-ROM + DFR error terms at
  `(qH = 2^48, qD = 2^32)` and `(qH = 2^64, qD = 2^40)` alongside the algebraic QROM DFR
  evaluations from `Xiphos.Security.QROMBounds`.

## Proven vs. residual assumptions and unformalized boundary

* **Proven in Lean (classical ROM):** Game 0 → 1 seed decoupling (`Game01`), Game 1 → 2
  secret-free U-12 simulation (`Game12`), Games 2 → 3 → 4 ROM decoupling and one-shot tight
  `M`-block + `1`-block MLWR / AEAD reductions (`MLWR`, `Game234`), two-hop one-shot MLWR
  unlinkability (`Unlinkability`), and the algebraic QROM DFR crossover (`QROMBounds`).
* **Residual assumptions (explicit hypotheses / advantage terms, not proved):** Multi-Sample
  Decision-MLWR hardness (`mlwrAdvantage`), AEAD IND-CPA (`aeadIndCpaAdvantage`) and integrity
  (`ε_aead`), Kopis honest DFR (`2⁻¹³⁶` / `2⁻¹⁶⁵`) and ciphertext spreadness (`γ`), and
  `mat_seed` secrecy (never reusing a Xiphos secret key as a Kopis key, Finding F-01).
* **Unformalized boundary:** (1) full superposition QROM oracle semantics (O2H /
  compressed-oracle reductions) remain outside the classical `MultiOracleComp` kernel — the QROM
  terms cited in `xiphos768_finite_security` and `xiphos1024_finite_security` are algebraic
  evaluations of the published QROM FO formulas; (2) unifying the per-hop adversary interfaces
  (`A01` in `Game01`, `A12` in `Game12`, and `A2` in `Game234`) into one single end-to-end
  adversary distribution across Game 0 → 1 → 2 → 3 → 4 remains an explicit wiring boundary.
-/

namespace Xiphos.Capstones

open Xiphos
open Xiphos.Oracle
open Xiphos.Security
open Xiphos.Security.QROMBounds
open scoped ENNReal

/-! ## Bridge equations tying abstract parameters to deployed literals -/

/-- Bridge equation: Xiphos-768 parameter fields match the deployed literals
`(n = 256, ℓ = 3, q = 2^13, p = 2^10, T = 2^4, μ = 8, divLen = 11, sk = 32, pk = 992, ct = 1088)`. -/
theorem xiphos768_param_literals :
    xiphos768Params.n = 256 ∧
      xiphos768Params.ℓ = 3 ∧
      xiphos768Params.q = 2 ^ 13 ∧
      xiphos768Params.p = 2 ^ 10 ∧
      xiphos768Params.T = 2 ^ 4 ∧
      xiphos768Params.μ = 8 ∧
      xiphos768Params.divLen = 11 ∧
      xiphos768Params.skSize = 32 ∧
      xiphos768Params.pkSize = 992 ∧
      xiphos768Params.ctSize = 1088 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Bridge equation: Xiphos-1024 parameter fields match the deployed literals
`(n = 256, ℓ = 4, q = 2^13, p = 2^10, T = 2^6, μ = 6, divLen = 11, sk = 32, pk = 1312, ct = 1472)`. -/
theorem xiphos1024_param_literals :
    xiphos1024Params.n = 256 ∧
      xiphos1024Params.ℓ = 4 ∧
      xiphos1024Params.q = 2 ^ 13 ∧
      xiphos1024Params.p = 2 ^ 10 ∧
      xiphos1024Params.T = 2 ^ 6 ∧
      xiphos1024Params.μ = 6 ∧
      xiphos1024Params.divLen = 11 ∧
      xiphos1024Params.skSize = 32 ∧
      xiphos1024Params.pkSize = 1312 ∧
      xiphos1024Params.ctSize = 1472 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Bridge equation: a 32-byte Xiphos-768 seed/hash space has cardinality `256 ^ 32 = 2 ^ 256`. -/
theorem xiphos768_seed_card_eq : 256 ^ xiphos768Params.skSize = 2 ^ 256 := by
  change 256 ^ 32 = 2 ^ 256
  norm_num

/-- Bridge equation: a 32-byte Xiphos-1024 seed/hash space has cardinality `256 ^ 32 = 2 ^ 256`. -/
theorem xiphos1024_seed_card_eq : 256 ^ xiphos1024Params.skSize = 2 ^ 256 := by
  change 256 ^ 32 = 2 ^ 256
  norm_num

/-- Bridge equation: `M = 10^6` Xiphos-768 diversified keys expose `768,000,000` scalar LWR
samples sharing one secret vector `s`. -/
theorem xiphos768_samples_eq :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 := rfl

/-- Bridge equation: `M = 10^6` Xiphos-1024 diversified keys expose `1,024,000,000` scalar LWR
samples sharing one secret vector `s`. -/
theorem xiphos1024_samples_eq :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 := rfl

/-- Bridge equation: the `M = 10^6` unlinkability game for Xiphos-768 uses `10^6 + 1` MLWR
blocks per secret key, exposing `768,000,768` scalar LWR samples per secret key. -/
theorem xiphos768_unlink_samples_eq :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 := rfl

/-- Bridge equation: the `M = 10^6` unlinkability game for Xiphos-1024 uses `10^6 + 1` MLWR
blocks per secret key, exposing `1,024,001,024` scalar LWR samples per secret key. -/
theorem xiphos1024_unlink_samples_eq :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 := rfl

/-- Bridge equation: the 3-key draft unlinkability game (`M = 1`, `2` blocks per key) exposes
`1,536` scalar LWR samples per secret key for Xiphos-768 and `2,048` for Xiphos-1024. -/
theorem draft_unlink_samples_eq :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n 2 = 1536 ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n 2 = 2048 :=
  ⟨rfl, rfl⟩

/-! ## `ℝ≥0∞` arithmetic helpers for concrete capstones -/

/-- Lift an exact natural-number power-of-two inequality `a * 2 ^ k ≤ 2 ^ m` to
`(a : ℝ≥0∞) / 2 ^ m ≤ (2 ^ k)⁻¹`. -/
theorem ennreal_div_le_inv_pow {a m k : ℕ} (h : a * 2 ^ k ≤ 2 ^ m) :
    (a : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ m) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have h2m_ne0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := by positivity
  have h2m_top : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h2k_ne0 : ((2 : ℝ≥0∞) ^ k) ≠ 0 := by positivity
  have h2k_top : ((2 : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.div_le_iff_le_mul (Or.inl h2m_ne0) (Or.inl h2m_top)]
  have hcast : (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k) ≤ (2 : ℝ≥0∞) ^ m := by exact_mod_cast h
  have hmul : (a : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ m) := by
    calc (a : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * ((a : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) := by
          rw [mul_comm (a : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel h2k_ne0 h2k_top, one_mul]
      _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ m) := by gcongr
  exact hmul

/-- Exact power-of-two quotient in `ℝ≥0∞`: `(2 ^ a : ℝ≥0∞) * (2 ^ b : ℝ≥0∞)⁻¹ = (2 ^ (b - a))⁻¹`
whenever `a ≤ b`. -/
theorem ennreal_pow_mul_inv_pow {a b : ℕ} (hab : a ≤ b) :
    ((2 : ℝ≥0∞) ^ a) * ((2 : ℝ≥0∞) ^ b)⁻¹ = ((2 : ℝ≥0∞) ^ (b - a))⁻¹ := by
  have hne0 : ((2 : ℝ≥0∞) ^ a) ≠ 0 := by positivity
  have htop : ((2 : ℝ≥0∞) ^ a) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hba : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  conv_lhs => rw [hba, pow_add, ENNReal.mul_inv (Or.inl hne0) (Or.inl htop), ← mul_assoc,
    ENNReal.mul_inv_cancel hne0 htop, one_mul]

/-- Convert a two-sided `toOuterMeasure` bound on `{y | y.1 = true}` into a `pmfDist` bound on
`.map Prod.fst`. -/
theorem pmfDist_le_of_outerMeasure {β : Type*} (p q : PMF (Bool × β)) {ε : ℝ≥0∞}
    (h1 : p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
      q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} + ε)
    (h2 : q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} ≤
      p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} + ε) :
    pmfDist (p.map Prod.fst) (q.map Prod.fst) ≤ ε := by
  have hp : p.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} = (p.map Prod.fst) true := by
    have hmap := PMF.toOuterMeasure_map_apply Prod.fst p ({true} : Set Bool)
    have hsing : (p.map Prod.fst).toOuterMeasure ({true} : Set Bool) = (p.map Prod.fst) true := by
      simp
    exact hmap.symm.trans hsing
  have hq : q.toOuterMeasure {y | y.1 ∈ ({true} : Set Bool)} = (q.map Prod.fst) true := by
    have hmap := PMF.toOuterMeasure_map_apply Prod.fst q ({true} : Set Bool)
    have hsing : (q.map Prod.fst).toOuterMeasure ({true} : Set Bool) = (q.map Prod.fst) true := by
      simp
    exact hmap.symm.trans hsing
  rw [hp, hq] at h1 h2
  exact max_le (tsub_le_iff_left.mpr h1) (tsub_le_iff_left.mpr h2)

/-- Natural-number monotonicity helper specializing `u12_zero_s_leakage_prob_le` to uniform
per-oracle query cap `qH`, 256-bit oracle ranges, and literal DFR `δ_DFR`. -/
private theorem u12_bound_mono {T : XiphosTypes} {M qH qD : ℕ}
    {qRO : XiphosOracleId → ℕ} {δ_DFR γ ε_aead : ℝ≥0∞}
    (hqRO : ∀ i, qRO i ≤ qH)
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256) :
    (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (qD : ℝ≥0∞) * (ε_aead +
        ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ) ≤
    (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      (qH : ℝ≥0∞) * δ_DFR +
      (qD : ℝ≥0∞) * (ε_aead + γ +
        ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) := by
  have hS : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSeed]; norm_cast
  have hK : (Fintype.card T.SharedSecret : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSS]; norm_cast
  have hP : (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hPkh]; norm_cast
  rw [hS, hK, hP]
  have hdiv : (qRO .H_div : ℝ≥0∞) ≤ qH := by exact_mod_cast hqRO .H_div
  have hfo : (qRO .H_FO : ℝ≥0∞) ≤ qH := by exact_mod_cast hqRO .H_FO
  have hinner :
      ε_aead + ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ ≤
      ε_aead + γ + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
    have hsum :
        ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
          ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
          (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) =
        (((qRO .H_KDF + qD) + (M + qRO .H_pk) + qRO .H_FO : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) := by
      simp only [Nat.cast_add, ENNReal.add_div]
    have hnat : (qRO .H_KDF + qD) + (M + qRO .H_pk) + qRO .H_FO ≤ 3 * qH + qD + M := by
      have h1 := hqRO .H_KDF
      have h2 := hqRO .H_pk
      have h3 := hqRO .H_FO
      omega
    have hle : (((qRO .H_KDF + qD) + (M + qRO .H_pk) + qRO .H_FO : ℕ) : ℝ≥0∞) /
        ((2 : ℝ≥0∞) ^ 256) ≤
        ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
      gcongr
    calc ε_aead + ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
          ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
          (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ
        = ε_aead + γ +
          (((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
            ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
            (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) := by ac_rfl
      _ = ε_aead + γ +
          (((qRO .H_KDF + qD) + (M + qRO .H_pk) + qRO .H_FO : ℕ) : ℝ≥0∞) /
            ((2 : ℝ≥0∞) ^ 256) := by rw [hsum]
      _ ≤ ε_aead + γ + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by gcongr
  gcongr

/-! ## Theorem 1 capstones: Berik U-12 Zero-`s` Leakage at deployed parameters -/

/-- **Xiphos-768 Berik U-12 Zero-`s` Leakage capstone.** At `M = 10^6` diversified public keys,
256-bit oracle ranges (`2^256`), and Kopis-768 honest DFR `δ_768 = 2⁻¹³⁶`, any adaptive
IND-CCA2 + U-12 adversary with classical `ivk_c` and query budgets `(qRO ≤ qH, qD)` distinguishes
the real 3-outcome `O_Dec^{U12}` oracle from the secret-free simulator `compileCcaGame2` (zero
access to `s`) by at most
`qH / 2^256 + qH * 2⁻¹³⁶ + qD * (ε_aead + γ + (3 * qH + qD + 10^6) / 2^256)`.

Named assumptions: `hSeed`, `hSS`, `hPkh` pin 256-bit oracle cardinalities; `hinjPk`, `hinjPkh`
require distinct published keys and hashes; `hDFR` is the Kopis-768 honest DFR `2⁻¹³⁶`;
`hSpread` is ciphertext spreadness `γ`; `hAead` is AEAD unforgeability `ε_aead`. Classical ROM
only (superposition QROM unformalized). -/
theorem xiphos768_u12_zero_s_leakage_capstone {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin (10 ^ 6) → T.Div × T.Pk) (pubPkh : Fin (10 ^ 6) → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2)
    (hinjPkh : Function.Injective pubPkh)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hDFR : ∀ (j : Fin (10 ^ 6)) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ ((2 : ℝ≥0∞) ^ 136)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qH qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (hqRO : ∀ i, qRO i ≤ qH) :
    let initLog := setupPubPkLog pubKeys pubPkh
    pmfDist
      (((uniform T.Seed).bind fun unpubSeed =>
          (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom initLog).map
        Prod.fst)
      (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog).map
        Prod.fst) ≤
      (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
      (qD : ℝ≥0∞) * (ε_aead + γ + ((3 * qH + qD + 10 ^ 6 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) := by
  intro initLog
  have h := u12_zero_s_leakage_prob_le alg s pubKeys pubPkh hinjPk hinjPkh ivkC challenge
    hDFR hSpread hAead hq ({true} : Set Bool)
  have hmono := u12_bound_mono (T := T) (M := 10 ^ 6) (qH := qH) (qD := qD)
    (δ_DFR := ((2 : ℝ≥0∞) ^ 136)⁻¹) (γ := γ) (ε_aead := ε_aead) hqRO hSeed hSS hPkh
  exact (pmfDist_le_of_outerMeasure _ _ h.1 h.2).trans hmono

/-- **Xiphos-1024 Berik U-12 Zero-`s` Leakage capstone.** Specializes `u12_zero_s_leakage_prob_le`
to `M = 10^6`, 256-bit oracle ranges (`2^256`), and Kopis-1024 honest DFR `δ_1024 = 2⁻¹⁶⁵`; same
hypotheses and classical-ROM scope as `xiphos768_u12_zero_s_leakage_capstone`. -/
theorem xiphos1024_u12_zero_s_leakage_capstone {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin (10 ^ 6) → T.Div × T.Pk) (pubPkh : Fin (10 ^ 6) → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2)
    (hinjPkh : Function.Injective pubPkh)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hDFR : ∀ (j : Fin (10 ^ 6)) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ ((2 : ℝ≥0∞) ^ 165)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qH qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (hqRO : ∀ i, qRO i ≤ qH) :
    let initLog := setupPubPkLog pubKeys pubPkh
    pmfDist
      (((uniform T.Seed).bind fun unpubSeed =>
          (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom initLog).map
        Prod.fst)
      (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom initLog).map
        Prod.fst) ≤
      (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
      (qD : ℝ≥0∞) * (ε_aead + γ + ((3 * qH + qD + 10 ^ 6 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) := by
  intro initLog
  have h := u12_zero_s_leakage_prob_le alg s pubKeys pubPkh hinjPk hinjPkh ivkC challenge
    hDFR hSpread hAead hq ({true} : Set Bool)
  have hmono := u12_bound_mono (T := T) (M := 10 ^ 6) (qH := qH) (qD := qD)
    (δ_DFR := ((2 : ℝ≥0∞) ^ 165)⁻¹) (γ := γ) (ε_aead := ε_aead) hqRO hSeed hSS hPkh
  exact (pmfDist_le_of_outerMeasure _ _ h.1 h.2).trans hmono

/-! ## Diversified Public-Key Unlinkability capstones (`M = 10^6`) -/

/-- **Xiphos-768 Diversified Public-Key Unlinkability capstone (`M = 10^6`).** Given `10^6`
diversified public keys from `sk_0`, `10^6` from `sk_1`, and one challenge key from `sk_b`, the
adversary's guessing probability is at most `2⁻¹` plus two one-shot `(10^6 + 1)`-block
Decision-MLWR advantages (`768,000,768` scalar LWR samples per key via
`xiphos768_unlink_samples_eq`, zero factor-of-`10^6` hybrid loss). Also pins the `2 * q / 2^256`
ROM hit bound for the `mat_seed` secrecy precondition (Finding F-01: Xiphos keys must never be
reused as Kopis keys).

Residual assumptions: Multi-Sample Decision-MLWR at `10^6 + 1` blocks (`768,000,768` samples)
and secrecy of `mat_seed_0, mat_seed_1`. -/
theorem xiphos768_unlinkability_capstone {Secret Matrix Sample Seed : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    (cfg : MLWRConfig Secret Matrix Sample)
    (A : UnlinkabilityAdversary Matrix Sample (10 ^ 6))
    (hSeed : Fintype.card Seed = 2 ^ 256)
    (queriedSeeds : List Seed) :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 ∧
      (unlinkGuessGame cfg (10 ^ 6) A) true ≤
        (2 : ℝ≥0∞)⁻¹ +
        mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) A) +
        mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) A) ∧
      ((uniform Seed).bind fun ms0 =>
        (uniform Seed).map fun ms1 =>
          decide (ms0 ∈ queriedSeeds ∨ ms1 ∈ queriedSeeds)) true ≤
        2 * (queriedSeeds.length : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
  refine ⟨xiphos768_unlink_samples_eq, diversified_pk_unlinkability_prob_le cfg (10 ^ 6) A, ?_⟩
  have hhit := unlinkability_matSeed_hit_prob_le queriedSeeds
  have hS : (Fintype.card Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSeed]; norm_cast
  rwa [hS] at hhit

/-- **Xiphos-1024 Diversified Public-Key Unlinkability capstone (`M = 10^6`).** Specializes
`diversified_pk_unlinkability_prob_le` to Xiphos-1024 (`1,024,001,024` scalar LWR samples per
secret key via `xiphos1024_unlink_samples_eq`, zero factor-of-`10^6` hybrid loss) with the
`2 * q / 2^256` ROM `mat_seed` secrecy bound. Same residual assumptions as
`xiphos768_unlinkability_capstone`. -/
theorem xiphos1024_unlinkability_capstone {Secret Matrix Sample Seed : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    (cfg : MLWRConfig Secret Matrix Sample)
    (A : UnlinkabilityAdversary Matrix Sample (10 ^ 6))
    (hSeed : Fintype.card Seed = 2 ^ 256)
    (queriedSeeds : List Seed) :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      (unlinkGuessGame cfg (10 ^ 6) A) true ≤
        (2 : ℝ≥0∞)⁻¹ +
        mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) A) +
        mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) A) ∧
      ((uniform Seed).bind fun ms0 =>
        (uniform Seed).map fun ms1 =>
          decide (ms0 ∈ queriedSeeds ∨ ms1 ∈ queriedSeeds)) true ≤
        2 * (queriedSeeds.length : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
  refine ⟨xiphos1024_unlink_samples_eq, diversified_pk_unlinkability_prob_le cfg (10 ^ 6) A, ?_⟩
  have hhit := unlinkability_matSeed_hit_prob_le queriedSeeds
  have hS : (Fintype.card Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSeed]; norm_cast
  rwa [hS] at hhit

/-! ## Bundled per-hop classical-ROM IND-CCA2 + U-12 capstones (`M = 10^6`) -/

/-- Helper specializing `game24_combined_prob_le` to `M = 10^6`, 256-bit `Msg` and `SharedSecret`,
and per-oracle query cap `qH`. -/
private theorem game24_concrete_256
    {T : XiphosTypes} {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    (A : Game2Adversary T (10 ^ 6)) {qH : ℕ}
    (hqA : ∀ i, A.q i ≤ qH)
    (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) :
    pmfDist (game2Dist cfg A false) (game2Dist cfg A true) ≤
      (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A true)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A true))) +
      (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A false) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A false) +
       mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A true) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A true)) +
      6 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A) := by
  have h := game24_combined_prob_le cfg A
  have hM : (Fintype.card T.Msg : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hMsg]; norm_cast
  have hS : (Fintype.card T.SharedSecret : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by rw [hSS]; norm_cast
  rw [hM, hS] at h
  have hrom :
      2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        2 * (A.q .H_KDF : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      6 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
    have hnat : 2 * (A.q .H_FO + A.q .H_ss) + 2 * A.q .H_KDF ≤ 6 * qH := by
      have h1 := hqA .H_FO
      have h2 := hqA .H_ss
      have h3 := hqA .H_KDF
      omega
    have hcast :
        2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) + 2 * (A.q .H_KDF : ℝ≥0∞) ≤
        6 * (qH : ℝ≥0∞) := by
      exact_mod_cast hnat
    rw [← ENNReal.add_div]
    gcongr
  refine h.trans ?_
  have hreassoc :
      (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A true)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A true))) +
      (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A false) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A false) +
       mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A true) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A true)) +
      2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      2 * (A.q .H_KDF : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A) =
      ((mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A false)) +
       mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A true)) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1
          (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A true))) +
      (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A false) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A false) +
       mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A true) +
       mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A true))) +
      (2 * ((A.q .H_FO + A.q .H_ss : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
       2 * (A.q .H_KDF : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
      aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A) := by
    ac_rfl
  rw [hreassoc]
  gcongr

/-- **Xiphos-768 bundled per-hop classical-ROM IND-CCA2 + U-12 capstone (`M = 10^6`).** States
the conjunction of the three proven classical-ROM reduction hops at the deployed Xiphos-768
literals (`M = 10^6`, `768,000,000` scalar MLWR samples, 256-bit hashes/seeds `2^256`, Kopis-768
DFR `2⁻¹³⁶`, classical `ivk_c` exposed) for separate per-hop adversaries (`A01`, `A12`, `A2`):

1. **Game 0 → Game 1** (`game01_hop_prob_le_256`): `≤ 2 * qH / 2^256`;
2. **Game 1 → Game 2 / U-12 Zero-`s` Leakage** (`xiphos768_u12_zero_s_leakage_capstone`):
   `≤ qH / 2^256 + qH * 2⁻¹³⁶ + qD * (ε_aead + γ + (3 * qH + qD + 10^6) / 2^256)`;
3. **Games 2 → 3 → 4** (`game24_combined_prob_le`, one-shot tight `10^6`-block + `1`-block
   MLWR with zero factor-of-`10^6` hybrid loss): bounded by the MLWR advantages +
   `6 * qH / 2^256` + `aeadIndCpaAdvantage`.

**Wiring and residual boundaries:** This theorem is a bundled per-hop conjunction over separate
adversaries `A01`, `A12`, `A2` rather than a single end-to-end `pmfDist` triangle inequality
chaining one unified `CcaAdversary` across Game 0 → 1 → 2 → 3 → 4 (that cross-hop distribution
wiring remains open). Residual assumptions: Multi-Sample Decision-MLWR at `10^6` blocks
(`768,000,000` samples) and `1` block, AEAD IND-CPA (`aeadIndCpaAdvantage`) and integrity
(`ε_aead`), Kopis-768 DFR `2⁻¹³⁶`, and spreadness `γ`. Classical ROM only; superposition QROM is
unformalized. -/
theorem xiphos768_rom_ind_cca2_u12_capstone
    {T : XiphosTypes} {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    (s : T.SecretVec) (pubKeys : Fin (10 ^ 6) → T.Div × T.Pk) (pubPkh : Fin (10 ^ 6) → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2)
    (hinjPkh : Function.Injective pubPkh)
    (challenge : DecapQuery T)
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hDFR : ∀ (j : Fin (10 ^ 6)) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤
        ((2 : ℝ≥0∞) ^ 136)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {qH qD : ℕ}
    {A01 : MultiOracleComp (xiphosOracleSpec T) Bool} {q01 : XiphosOracleId → ℕ}
    (hq01 : A01.QueryBound q01) (hq01Cap : ∀ i, q01 i ≤ qH)
    (initLog01 : T.Seed → T.Seed → (xiphosOracleSpec T).Log)
    (hinit01 : ∀ matSeed z x, x ∉ Game01BadKeys T matSeed z →
      (initLog01 matSeed z).dlookup x = none)
    {A12 : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ}
    (hq12 : CcaQueryBound A12 qRO qD) (hq12Cap : ∀ i, qRO i ≤ qH)
    (A2 : Game2Adversary T (10 ^ 6)) (hq2Cap : ∀ i, A2.q i ≤ qH) :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      pmfDist
        (((uniform T.Seed).bind fun matSeed =>
            (uniform T.Seed).bind fun z => A01.runRandom (initLog01 matSeed z)).map Prod.fst)
        ((A01.runRandom []).map Prod.fst) ≤
        2 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ∧
      pmfDist
        (((uniform T.Seed).bind fun unpubSeed =>
            (compileCcaGame1 cfg.alg s pubKeys unpubSeed cfg.ivkC challenge A12).runRandom
              (setupPubPkLog pubKeys pubPkh)).map Prod.fst)
        (((compileCcaGame2 cfg.alg pubKeys pubPkh cfg.ivkC challenge A12 []).runRandom
            (setupPubPkLog pubKeys pubPkh)).map Prod.fst) ≤
        (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        (qD : ℝ≥0∞) * (ε_aead + γ + ((3 * qH + qD + 10 ^ 6 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) ∧
      pmfDist (game2Dist cfg A2 false) (game2Dist cfg A2 true) ≤
        (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 false)) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 false)) +
         mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 true)) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 true))) +
        (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A2 false) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A2 false) +
         mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A2 true) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A2 true)) +
        6 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A2) := by
  have h01 := game01_hop_prob_le_256 hq01 (hq01Cap .H_div) (hq01Cap .H_fb) hSeed
    initLog01 hinit01 ({true} : Set Bool)
  exact ⟨xiphos768_samples_eq,
    pmfDist_le_of_outerMeasure _ _ h01.1 h01.2,
    xiphos768_u12_zero_s_leakage_capstone cfg.alg s pubKeys pubPkh hinjPk hinjPkh cfg.ivkC
      challenge hSeed hSS hPkh hDFR hSpread hAead hq12 hq12Cap,
    game24_concrete_256 cfg A2 hq2Cap hMsg hSS⟩

/-- **Xiphos-1024 bundled per-hop classical-ROM IND-CCA2 + U-12 capstone (`M = 10^6`).**
Specializes the bundled per-hop conjunction of the three proven classical-ROM reduction hops
(`A01`, `A12`, `A2`) to Xiphos-1024 (`1,024,000,000` scalar MLWR samples, 256-bit hashes/seeds
`2^256`, Kopis-1024 DFR `2⁻¹⁶⁵`, classical `ivk_c` exposed). Same cross-hop adversary-unification
wiring boundary, residual assumptions, and classical-ROM scope as
`xiphos768_rom_ind_cca2_u12_capstone`. -/
theorem xiphos1024_rom_ind_cca2_u12_capstone
    {T : XiphosTypes} {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : Game234Config T Secret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    (s : T.SecretVec) (pubKeys : Fin (10 ^ 6) → T.Div × T.Pk) (pubPkh : Fin (10 ^ 6) → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2)
    (hinjPkh : Function.Injective pubPkh)
    (challenge : DecapQuery T)
    {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hDFR : ∀ (j : Fin (10 ^ 6)) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤
        ((2 : ℝ≥0∞) ^ 165)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {qH qD : ℕ}
    {A01 : MultiOracleComp (xiphosOracleSpec T) Bool} {q01 : XiphosOracleId → ℕ}
    (hq01 : A01.QueryBound q01) (hq01Cap : ∀ i, q01 i ≤ qH)
    (initLog01 : T.Seed → T.Seed → (xiphosOracleSpec T).Log)
    (hinit01 : ∀ matSeed z x, x ∉ Game01BadKeys T matSeed z →
      (initLog01 matSeed z).dlookup x = none)
    {A12 : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ}
    (hq12 : CcaQueryBound A12 qRO qD) (hq12Cap : ∀ i, qRO i ≤ qH)
    (A2 : Game2Adversary T (10 ^ 6)) (hq2Cap : ∀ i, A2.q i ≤ qH) :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      pmfDist
        (((uniform T.Seed).bind fun matSeed =>
            (uniform T.Seed).bind fun z => A01.runRandom (initLog01 matSeed z)).map Prod.fst)
        ((A01.runRandom []).map Prod.fst) ≤
        2 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ∧
      pmfDist
        (((uniform T.Seed).bind fun unpubSeed =>
            (compileCcaGame1 cfg.alg s pubKeys unpubSeed cfg.ivkC challenge A12).runRandom
              (setupPubPkLog pubKeys pubPkh)).map Prod.fst)
        (((compileCcaGame2 cfg.alg pubKeys pubPkh cfg.ivkC challenge A12 []).runRandom
            (setupPubPkLog pubKeys pubPkh)).map Prod.fst) ≤
        (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        (qD : ℝ≥0∞) * (ε_aead + γ + ((3 * qH + qD + 10 ^ 6 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) ∧
      pmfDist (game2Dist cfg A2 false) (game2Dist cfg A2 true) ≤
        (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 false)) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 false)) +
         mlwrAdvantage cfg.pke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 true)) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher cfg.pke (game23OwCpaAdversary cfg A2 true))) +
        (mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A2 false) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A2 false) +
         mlwrAdvantage cfg.pke.keyCfg (10 ^ 6) (game34KeysDist cfg A2 true) +
         mlwrAdvantage cfg.pke.encMlwrConfig 1 (game34CtDist cfg A2 true)) +
        6 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        aeadIndCpaAdvantage cfg.aeadScheme (game4AeadAdversary cfg A2) := by
  have h01 := game01_hop_prob_le_256 hq01 (hq01Cap .H_div) (hq01Cap .H_fb) hSeed
    initLog01 hinit01 ({true} : Set Bool)
  exact ⟨xiphos1024_samples_eq,
    pmfDist_le_of_outerMeasure _ _ h01.1 h01.2,
    xiphos1024_u12_zero_s_leakage_capstone cfg.alg s pubKeys pubPkh hinjPk hinjPkh cfg.ivkC
      challenge hSeed hSS hPkh hDFR hSpread hAead hq12 hq12Cap,
    game24_concrete_256 cfg A2 hq2Cap hMsg hSS⟩

/-! ## Concrete finite-security numerical bounds -/

/-- Algebraic bridge identity combining the per-hop classical-ROM + DFR terms from
`xiphos768_rom_ind_cca2_u12_capstone` / `xiphos1024_rom_ind_cca2_u12_capstone` across both
challenge bits `b = false, true` (`2×` Game 0 → 1, `2×` Game 1 → 2 ROM/DFR, plus Games 2 → 3 → 4
ROM terms) into the single expression evaluated by `xiphos768_finite_security` and
`xiphos1024_finite_security`. -/
theorem rom_dfr_hop_sum_eq (qH qD M : ℕ) (δ : ℝ≥0∞) :
    2 * (2 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
      2 * ((qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + (qH : ℝ≥0∞) * δ +
        (qD : ℝ≥0∞) * (((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256))) +
      6 * (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) =
    2 * (qH : ℝ≥0∞) * δ +
      ((12 * qH + 2 * qD * (3 * qH + qD + M) : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
  simp only [mul_add, ← mul_assoc, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Direct helper bounding `2 * qH * (2 ^ dfrExp)⁻¹ + (12 * qH + 2 * qD * (3 * qH + qD + M)) / 2 ^ 256`
by `(2 ^ outExp)⁻¹` when `2 * qH * 2 ^ (outExp + 1) ≤ 2 ^ dfrExp` and the ROM term is at most
`(2 ^ (outExp + 1))⁻¹`. -/
private theorem ennreal_rom_plus_dfr_le {qH qD M dfrExp outExp : ℕ}
    (hdfr : 2 * qH * 2 ^ (outExp + 1) ≤ 2 ^ dfrExp)
    (hrom : (12 * qH + 2 * qD * (3 * qH + qD + M)) * 2 ^ (outExp + 1) ≤ 2 ^ 256) :
    2 * (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
      ((12 * qH + 2 * qD * (3 * qH + qD + M) : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
    ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
  have hterm1 : 2 * (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ := by
    have hdiv := ennreal_div_le_inv_pow (a := 2 * qH) (m := dfrExp) (k := outExp + 1) hdfr
    simpa [div_eq_mul_inv, Nat.cast_mul] using hdiv
  have hterm2 :
      ((12 * qH + 2 * qD * (3 * qH + qD + M) : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ :=
    ennreal_div_le_inv_pow hrom
  have hhalf :
      ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ =
        ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hpne0 : ((2 : ℝ≥0∞) ^ outExp) ≠ 0 := by positivity
    have hptop : ((2 : ℝ≥0∞) ^ outExp) ≠ ⊤ := ENNReal.pow_ne_top h2top
    rw [pow_succ, ENNReal.mul_inv (Or.inl hpne0) (Or.inl hptop), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  exact (add_le_add hterm1 hterm2).trans (le_of_eq hhalf)

/-- **Xiphos-768 finite-security numerical bounds (`M = 10^6`, `δ_768 = 2⁻¹³⁶`, `2^256`).**
Evaluates the combined classical-ROM + DFR error terms from `xiphos768_rom_ind_cca2_u12_capstone`
(summed across both challenge bits `b = false, true`) at two deployed classical query profiles,
together with the algebraic QROM DFR evaluations from `Xiphos.Security.QROMBounds`:

1. At `(qH = 2^48, qD = 2^32, M = 10^6)`: classical-ROM + DFR total is at most `2⁻⁸⁶`
   (dominated by `2 * qH * δ_768 = 2⁻⁸⁷`; pure ROM terms `< 2⁻¹⁷²`).
2. At `(qH = 2^64, qD = 2^40, M = 10^6)`: classical-ROM + DFR total is at most `2⁻⁷⁰`
   (dominated by `2 * qH * δ_768 = 2⁻⁷¹`; pure ROM terms `< 2⁻¹⁴⁸`).
3. Published QROM DFR formula (`min (8 * qH^2 * δ) (8 * qH * √δ)`): evaluates algebraically to
   `2⁻³⁷` at `qH = 2^48` and `2⁻⁵` at `qH = 2^64` (crossover `qH = 2^68`).

**Scope:** Classical-ROM + DFR totals exclude the residual computational terms (Multi-Sample
Decision-MLWR at `768,000,000` samples, AEAD IND-CPA/integrity, PKE spreadness). QROM figures are
algebraic evaluations of published formulas; superposition QROM reductions are unformalized. -/
theorem xiphos768_finite_security :
    (2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        ((12 * 2 ^ 48 + 2 * 2 ^ 32 * (3 * 2 ^ 48 + 2 ^ 32 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 86)⁻¹) ∧
    (2 * ((2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        ((12 * 2 ^ 64 + 2 * 2 ^ 40 * (3 * 2 ^ 64 + 2 ^ 40 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 70)⁻¹) ∧
    (min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
        (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 37 : ℝ)⁻¹) ∧
    (min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
        (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 5 : ℝ)⁻¹) := by
  refine ⟨?_, ?_, xiphos768_qrom_dfr_q48_error_bound.2.2,
    xiphos768_qrom_dfr_q64_error_bound.2.2⟩
  · exact ennreal_rom_plus_dfr_le (by norm_num) (by norm_num)
  · exact ennreal_rom_plus_dfr_le (by norm_num) (by norm_num)

/-- **Xiphos-1024 finite-security numerical bounds (`M = 10^6`, `δ_1024 = 2⁻¹⁶⁵`, `2^256`).**
Evaluates the combined classical-ROM + DFR error terms from `xiphos1024_rom_ind_cca2_u12_capstone`
at two deployed classical query profiles, together with the algebraic QROM DFR evaluations from
`Xiphos.Security.QROMBounds`:

1. At `(qH = 2^48, qD = 2^32, M = 10^6)`: classical-ROM + DFR total is at most `2⁻¹¹⁵`
   (dominated by `2 * qH * δ_1024 = 2⁻¹¹⁶`; pure ROM terms `< 2⁻¹⁷²`).
2. At `(qH = 2^64, qD = 2^40, M = 10^6)`: classical-ROM + DFR total is at most `2⁻⁹⁹`
   (dominated by `2 * qH * δ_1024 = 2⁻¹⁰⁰`; pure ROM terms `< 2⁻¹⁴⁸`).
3. Published QROM DFR formula (`min (8 * qH^2 * δ) (8 * qH * √δ)`): evaluates algebraically to
   `2⁻⁶⁶` at `qH = 2^48` and `2⁻³⁴` at `qH = 2^64` (crossover `qH = 2^82 * √2`).

**Scope:** Classical-ROM + DFR totals exclude the residual computational terms (Multi-Sample
Decision-MLWR at `1,024,000,000` samples, AEAD IND-CPA/integrity, PKE spreadness). QROM figures
are algebraic evaluations of published formulas; superposition QROM reductions are unformalized. -/
theorem xiphos1024_finite_security :
    (2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        ((12 * 2 ^ 48 + 2 * 2 ^ 32 * (3 * 2 ^ 48 + 2 ^ 32 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 115)⁻¹) ∧
    (2 * ((2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        ((12 * 2 ^ 64 + 2 * 2 ^ 40 * (3 * 2 ^ 64 + 2 ^ 40 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 99)⁻¹) ∧
    (min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
        (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 66 : ℝ)⁻¹) ∧
    (min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
        (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 34 : ℝ)⁻¹) := by
  refine ⟨?_, ?_, xiphos1024_qrom_dfr_q48_error_bound.2.2,
    xiphos1024_qrom_dfr_q64_error_bound.2.2⟩
  · exact ennreal_rom_plus_dfr_le (by norm_num) (by norm_num)
  · exact ennreal_rom_plus_dfr_le (by norm_num) (by norm_num)

end Xiphos.Capstones
