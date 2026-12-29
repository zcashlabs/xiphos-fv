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
public import Xiphos.Security.UnifiedROM
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Bridge

@[expose] public section

/-!
# Concrete security capstones for Xiphos-768 and Xiphos-1024

Specializes the classical-ROM, Decision-MLWR, AEAD IND-CPA, adaptive unlinkability, and Berik
U-12 zero-`s` leakage reductions to concrete Kopis-768 / Kopis-1024 types at `M = 10^6` and
256-bit hashes/seeds (`2^256`).

## Scope & residual assumptions

* **Selective challenge scope:** `pt0, pt1, challengeIdx, epkStar` are fixed in `ucfg.cfg` before
  the adversary receives the public view (not adaptively chosen).
* **DFR targets are external assumptions:** `δ_768 = 2⁻¹³⁶` and `δ_1024 = 2⁻¹⁶⁵` for key-averaged
  multi-key `𝔼_{s,rho}[pkeMaxKeyDfr]` are **not** proved in Lean (`Xiphos.Kopis.DFR` proves only
  fixed-message single-key bounds `2⁻¹³¹` / `2⁻¹⁵⁹` conditional on
  `KopisDfrIndependenceAssumption`, and `2⁻¹¹¹` / `2⁻¹³⁹` for fixed `m` via union bound over
  `10^6` keys). Generic `dfrExp`-parameterized capstones are provided as
  `xiphos{768,1024}_unified_rom_capstone_of_dfr`.
* **Key expansion, MLWR, spreadness, and arithmetic conjuncts:** `unifiedGame0Dist` samples
  `(s, matSeed, z)` independently (see `Xiphos.Kopis.Bridge.kopis_idealHkg_to_modelKeyDist_le`);
  the unified capstones use **seed-visible** MLWR (`seededMlwrAdvantage`), distinct from
  matrix-only MLWR; the `2⁻⁸² / 2⁻⁶⁶` and `2⁻¹¹¹ / 2⁻⁹⁵` conjuncts are **config-independent
  arithmetic evaluations of the ROM + DFR terms alone**, excluding `γ`, AEAD, `genSecret`, and
  MLWR terms; QROM figures are algebraic evaluations of published formulas from `QROMBounds`.
-/

namespace Xiphos.Capstones

open Xiphos
open Xiphos.Kopis
open Xiphos.Oracle
open Xiphos.Security
open Xiphos.Security.QROMBounds
open Xiphos.Spec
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

/-- Bridge equation: `M = 10^6` Xiphos-1024 unlinkability exposes `1,024,001,024` scalar LWR
samples per secret key. -/
theorem xiphos1024_unlink_samples_eq :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 := rfl

/-- Exact cardinality of the 32-byte seed/hash type `Bytes 32` (`Vector UInt8 32`):
`Fintype.card (Bytes 32) = 2 ^ 256` for any `Fintype` instance on `Bytes 32`. -/
theorem card_bytes32 [Fintype (Bytes 32)] : Fintype.card (Bytes 32) = 2 ^ 256 := by
  have heq : Bytes 32 ≃ (Fin 32 → Fin 256) :=
    ⟨fun v i => (v[i.val]).toBitVec.toFin,
     fun f => Vector.ofFn fun i => UInt8.ofBitVec (BitVec.ofFin (f i)),
     fun v => Vector.ext fun i hi => by simp,
     fun f => funext fun i => by simp⟩
  rw [Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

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
  calc (a : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * ((a : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) := by
        rw [mul_comm (a : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel h2k_ne0 h2k_top, one_mul]
    _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ m) := by gcongr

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
  rw [show (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 by rw [hSeed]; norm_cast,
      show (Fintype.card T.SharedSecret : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 by rw [hSS]; norm_cast,
      show (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 by rw [hPkh]; norm_cast]
  have h1 := hqRO .H_div; have h2 := hqRO .H_FO; have h3 := hqRO .H_KDF; have h4 := hqRO .H_pk
  have hinner :
      ε_aead + ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ ≤
      ε_aead + γ + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
    calc _ = ε_aead + γ + (((qRO .H_KDF + qD) + (M + qRO .H_pk) + qRO .H_FO : ℕ) : ℝ≥0∞) /
              ((2 : ℝ≥0∞) ^ 256) := by simp only [Nat.cast_add, ENNReal.add_div]; ac_rfl
      _ ≤ _ := add_le_add_right (ENNReal.div_le_div_right (by
            exact_mod_cast (by omega : (qRO .H_KDF + qD) + (M + qRO .H_pk) + qRO .H_FO ≤ 3 * qH + qD + M)) _) _
  gcongr

private theorem u12_zero_s_leakage_capstone_of {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin (10 ^ 6) → T.Div × T.Pk) (pubPkh : Fin (10 ^ 6) → T.PkHash)
    (hinjPk : Function.Injective fun j => (pubKeys j).2) (hinjPkh : Function.Injective pubPkh)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hSS : Fintype.card T.SharedSecret = 2 ^ 256)
    (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hDFR : ∀ (j : Fin (10 ^ 6)) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j).2 m) ≠ m} ≤ ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    {A : CcaAdversary T Bool} {qRO : XiphosOracleId → ℕ} {qH qD : ℕ}
    (hq : CcaQueryBound A qRO qD) (hqRO : ∀ i, qRO i ≤ qH) :
    pmfDist
      (((uniform T.Seed).bind fun unpubSeed =>
          (compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge A).runRandom
            (setupPubPkLog pubKeys pubPkh)).map Prod.fst)
      (((compileCcaGame2 alg pubKeys pubPkh ivkC challenge A []).runRandom
          (setupPubPkLog pubKeys pubPkh)).map Prod.fst) ≤
      (qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
      (qD : ℝ≥0∞) * (ε_aead + γ + ((3 * qH + qD + 10 ^ 6 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) := by
  have h := u12_zero_s_leakage_prob_le alg s pubKeys pubPkh hinjPk hinjPkh ivkC challenge
    hDFR hSpread hAead hq ({true} : Set Bool)
  exact (pmfDist_le_of_outerMeasure' _ _ h.1 h.2).trans
    (u12_bound_mono hqRO hSeed hSS hPkh)

/-! ## Theorem 1 bounds: Experimental U-12 Zero-`s` Leakage at deployed parameters -/

/-- **Xiphos-768 Experimental U-12 Zero-`s` Leakage bound.** At `M = 10^6` diversified public keys
and 256-bit oracle ranges (`2^256`), given external assumed per-key, per-message `hDFR` at
`δ_768 = 2⁻¹³⁶`, upper-bounds the distinguishing advantage of any selective hybrid confidentiality
adversary (adaptive post-challenge queries, classical `ivk_c`, budgets `(qRO ≤ qH, qD)`) between
Game 1 `O_Dec^{U12}` and secret-free `compileCcaGame2`. Classical ROM only; U-12 is experimental. -/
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
      (qD : ℝ≥0∞) * (ε_aead + γ + ((3 * qH + qD + 10 ^ 6 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) :=
  u12_zero_s_leakage_capstone_of alg s pubKeys pubPkh hinjPk hinjPkh ivkC challenge
    hSeed hSS hPkh hDFR hSpread hAead hq hqRO

/-- **Xiphos-1024 Experimental U-12 Zero-`s` Leakage bound.** Specializes
`u12_zero_s_leakage_prob_le` to `M = 10^6`, 256-bit oracle ranges (`2^256`), and external assumed
per-key, per-message `hDFR` at `δ_1024 = 2⁻¹⁶⁵`, upper-bounding the Game 1 vs. Game 2
distinguishing advantage. Classical ROM only; U-12 is experimental, not draft. -/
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
      (qD : ℝ≥0∞) * (ε_aead + γ + ((3 * qH + qD + 10 ^ 6 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) :=
  u12_zero_s_leakage_capstone_of alg s pubKeys pubPkh hinjPk hinjPkh ivkC challenge
    hSeed hSS hPkh hDFR hSpread hAead hq hqRO

/-! ## Concrete Kopis-768 / Kopis-1024 Selective Hybrid Confidentiality + U-12 (`M = 10^6`) -/

/-- Concrete byte-message `MKeyPkeScheme` wrapping `kopisMKeyPkeScheme` via `codec.deserializeMsg`
(`Bytes 32 ≃ Poly2 params`), matching `kopisXiphosPrimitives.pkeEncrypt` and
`kopisEncodeCt_encrypt` directly. -/
noncomputable def kopisByteMKeyPkeScheme (params : XiphosParams) (codec : KopisCodec params)
    (keySecretDist encSecretDist : PMF (VecR (ZMod params.q) params.n params.ℓ)) :
    MKeyPkeScheme (VecR (ZMod params.q) params.n params.ℓ) (VecR (ZMod params.q) params.n params.ℓ)
      (MatR (ZMod params.q) params.n params.ℓ) (VecR (ZMod params.p) params.n params.ℓ)
      (VecR (ZMod params.p) params.n params.ℓ) (PolyT params) (PolyT params) (Bytes 32) where
  keyCfg := (kopisMKeyPkeScheme params keySecretDist encSecretDist).keyCfg
  encSecretDist := (kopisMKeyPkeScheme params keySecretDist encSecretDist).encSecretDist
  encU := (kopisMKeyPkeScheme params keySecretDist encSecretDist).encU
  encMask := (kopisMKeyPkeScheme params keySecretDist encSecretDist).encMask
  maskMsg mask m :=
    (kopisMKeyPkeScheme params keySecretDist encSecretDist).maskMsg mask (codec.deserializeMsg m)
  maskMsg_bijective m :=
    (kopisMKeyPkeScheme params keySecretDist encSecretDist).maskMsg_bijective
      (codec.deserializeMsg m)

/-- Concrete Kopis-768 byte-message `MKeyPkeScheme` with i.i.d. `CBD_8` secrets. -/
noncomputable def kopis768ByteMKeyPkeScheme :=
  kopisByteMKeyPkeScheme xiphos768Params kopis768Codec
    (cbdSecretPMF xiphos768Params) (cbdSecretPMF xiphos768Params)

/-- Concrete Kopis-1024 byte-message `MKeyPkeScheme` with i.i.d. `CBD_6` secrets. -/
noncomputable def kopis1024ByteMKeyPkeScheme :=
  kopisByteMKeyPkeScheme xiphos1024Params kopis1024Codec
    (cbdSecretPMF xiphos1024Params) (cbdSecretPMF xiphos1024Params)

/-- **Concrete Xiphos-768 Classical-ROM Selective Hybrid Confidentiality + Experimental U-12
(`M = 10^6`, parametric DFR `2 ^ (-dfrExp)`).** Avoids hard-coding an unproved Kopis `pkeMaxKeyDfr`
exponent: `dfrExp` is a parameter whose key-averaged multi-key DFR hypothesis `hDFR` remains an
explicit external assumption. Selective challenge with adaptive post-challenge queries (no adaptive
Phase 1, standalone KEM, or ciphertext anonymity); independent `(s, matSeed, z)` sampling;
seed-visible MLWR. Classical ROM only. -/
theorem xiphos768_unified_rom_capstone_of_dfr
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes xiphos768Params.pkSize)
    (hCtT : T.Ct = Bytes xiphos768Params.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (PolyT xiphos768Params) (10 ^ 6))
    (hKeyCfg : ∀ (A : MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
        (s : T.SecretVec),
      ucfg.cfg.pke.keyCfg.roundProd A s =
        kopis768MKeyPkeScheme.keyCfg.roundProd A (cast hSecVec s))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s =
        cbdSecretPMF xiphos768Params (cast hSecVec s))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        kopis768ByteMKeyPkeScheme.encrypt A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk xiphos768Params kopis768Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct =
        cast hCtT.symm (kopisEncodeCt xiphos768Params kopis768Codec ct))
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s : T.SecretVec, cbdSecretPMF xiphos768Params (cast hSecVec s) *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ := unifiedCapTotal ucfg A qH qD dfrExp γ ε_aead
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (∀ (s : T.SecretVec) (rho : T.Seed),
        ucfg.cfg.alg.derivePk s rho =
          cast hPkT.symm (kopisEncodePk xiphos768Params kopis768Codec (cast hSeedT rho)
            (kopis768MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s)))) ∧
      (∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
        ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m =
          cast hCtT.symm (kopisEncodeCt xiphos768Params kopis768Codec
            (kopis768ByteMKeyPkeScheme.encrypt (ucfg.cfg.genMat rho)
              (kopis768MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s))
              (ucfg.cfg.genSecret r) (cast hMsgT m)))) := by
  have hcard {α : Type} [Fintype α] (h : α = Bytes 32) : Fintype.card α = 2 ^ 256 := by
    subst h; exact card_bytes32
  have hDFR' : ∑' s : T.SecretVec, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ := by
    simpa only [hKeyDist] using hDFR
  have hbase := unified_rom_capstone_of ucfg
    (hcard hSeedT) (hcard hMsgT) (hcard hSST) (hcard hPkhT) (hcard hCthT)
    hDFR' hSpread hAead A hqRO hqD
  refine ⟨xiphos768_samples_eq, hbase.1, hbase.2, ?_, ?_⟩
  · intro s rho
    rw [← ucfg.encodePk_roundProd s rho, hEncPk, hKeyCfg]
  · intro s rho r m
    rw [← ucfg.encodeCt_encrypt s rho r m, hEncCt, hEnc, hKeyCfg]

/-- **Concrete Xiphos-768 Classical-ROM Selective Hybrid Confidentiality + Experimental U-12
(`M = 10^6`).** Specializes `xiphos768_unified_rom_capstone_of_dfr` to the **external, unproved**
key-averaged DFR target `δ_768 = 2⁻¹³⁶` (Lean's `Kopis.DFR` proves only fixed-message single-key
`2⁻¹³¹` conditionally under `KopisDfrIndependenceAssumption`, not `𝔼[pkeMaxKeyDfr] ≤ 2⁻¹³⁶`).
The final two conjuncts (`≤ 2⁻⁸²` / `≤ 2⁻⁶⁶`) are **config-independent arithmetic evaluations of
the ROM + DFR terms alone**, excluding `γ`, AEAD, `genSecret`, and seed-visible MLWR terms.
Selective challenge with adaptive post-challenge queries (no adaptive Phase 1, standalone KEM, or
ciphertext anonymity). Classical ROM only. -/
theorem xiphos768_unified_rom_capstone
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes xiphos768Params.pkSize)
    (hCtT : T.Ct = Bytes xiphos768Params.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (PolyT xiphos768Params) (10 ^ 6))
    (hKeyCfg : ∀ (A : MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
        (s : T.SecretVec),
      ucfg.cfg.pke.keyCfg.roundProd A s =
        kopis768MKeyPkeScheme.keyCfg.roundProd A (cast hSecVec s))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s =
        cbdSecretPMF xiphos768Params (cast hSecVec s))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        kopis768ByteMKeyPkeScheme.encrypt A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk xiphos768Params kopis768Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct =
        cast hCtT.symm (kopisEncodeCt xiphos768Params kopis768Codec ct))
    {γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s : T.SecretVec, cbdSecretPMF xiphos768Params (cast hSecVec s) *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 136)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ := unifiedCapTotal ucfg A qH qD 136 γ ε_aead
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (∀ (s : T.SecretVec) (rho : T.Seed),
        ucfg.cfg.alg.derivePk s rho =
          cast hPkT.symm (kopisEncodePk xiphos768Params kopis768Codec (cast hSeedT rho)
            (kopis768MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s)))) ∧
      (∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
        ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m =
          cast hCtT.symm (kopisEncodeCt xiphos768Params kopis768Codec
            (kopis768ByteMKeyPkeScheme.encrypt (ucfg.cfg.genMat rho)
              (kopis768MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s))
              (ucfg.cfg.genSecret r) (cast hMsgT m)))) ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          (unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 82)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          (unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 66)⁻¹) := by
  have hcard {α : Type} [Fintype α] (h : α = Bytes 32) : Fintype.card α = 2 ^ 256 := by
    subst h; exact card_bytes32
  have hDFR' : ∑' s : T.SecretVec, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 136)⁻¹ := by
    simpa only [hKeyDist] using hDFR
  have hbase := Xiphos.Security.xiphos768_unified_rom_capstone ucfg
    (hcard hSeedT) (hcard hMsgT) (hcard hSST) (hcard hPkhT) (hcard hCthT)
    hDFR' hSpread hAead A hqRO hqD
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_, ?_, hbase.2.2.2.1, hbase.2.2.2.2⟩
  · intro s rho
    rw [← ucfg.encodePk_roundProd s rho, hEncPk, hKeyCfg]
  · intro s rho r m
    rw [← ucfg.encodeCt_encrypt s rho r m, hEncCt, hEnc, hKeyCfg]

/-- **Concrete Xiphos-1024 Classical-ROM Selective Hybrid Confidentiality + Experimental U-12
(`M = 10^6`, parametric DFR `2 ^ (-dfrExp)`).** Avoids hard-coding an unproved Kopis `pkeMaxKeyDfr`
exponent: `dfrExp` is a parameter whose key-averaged multi-key DFR hypothesis `hDFR` remains an
explicit external assumption. Selective challenge with adaptive post-challenge queries (no adaptive
Phase 1, standalone KEM, or ciphertext anonymity); independent `(s, matSeed, z)` sampling;
seed-visible MLWR. Classical ROM only. -/
theorem xiphos1024_unified_rom_capstone_of_dfr
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes xiphos1024Params.pkSize)
    (hCtT : T.Ct = Bytes xiphos1024Params.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (PolyT xiphos1024Params) (10 ^ 6))
    (hKeyCfg : ∀ (A : MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
        (s : T.SecretVec),
      ucfg.cfg.pke.keyCfg.roundProd A s =
        kopis1024MKeyPkeScheme.keyCfg.roundProd A (cast hSecVec s))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s =
        cbdSecretPMF xiphos1024Params (cast hSecVec s))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        kopis1024ByteMKeyPkeScheme.encrypt A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk xiphos1024Params kopis1024Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct =
        cast hCtT.symm (kopisEncodeCt xiphos1024Params kopis1024Codec ct))
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s : T.SecretVec, cbdSecretPMF xiphos1024Params (cast hSecVec s) *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ := unifiedCapTotal ucfg A qH qD dfrExp γ ε_aead
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (∀ (s : T.SecretVec) (rho : T.Seed),
        ucfg.cfg.alg.derivePk s rho =
          cast hPkT.symm (kopisEncodePk xiphos1024Params kopis1024Codec (cast hSeedT rho)
            (kopis1024MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s)))) ∧
      (∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
        ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m =
          cast hCtT.symm (kopisEncodeCt xiphos1024Params kopis1024Codec
            (kopis1024ByteMKeyPkeScheme.encrypt (ucfg.cfg.genMat rho)
              (kopis1024MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s))
              (ucfg.cfg.genSecret r) (cast hMsgT m)))) := by
  have hcard {α : Type} [Fintype α] (h : α = Bytes 32) : Fintype.card α = 2 ^ 256 := by
    subst h; exact card_bytes32
  have hDFR' : ∑' s : T.SecretVec, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ := by
    simpa only [hKeyDist] using hDFR
  have hbase := unified_rom_capstone_of ucfg
    (hcard hSeedT) (hcard hMsgT) (hcard hSST) (hcard hPkhT) (hcard hCthT)
    hDFR' hSpread hAead A hqRO hqD
  refine ⟨xiphos1024_samples_eq, hbase.1, hbase.2, ?_, ?_⟩
  · intro s rho
    rw [← ucfg.encodePk_roundProd s rho, hEncPk, hKeyCfg]
  · intro s rho r m
    rw [← ucfg.encodeCt_encrypt s rho r m, hEncCt, hEnc, hKeyCfg]

/-- **Concrete Xiphos-1024 Classical-ROM Selective Hybrid Confidentiality + Experimental U-12
(`M = 10^6`).** Specializes `xiphos1024_unified_rom_capstone_of_dfr` to the **external, unproved**
key-averaged DFR target `δ_1024 = 2⁻¹⁶⁵` (Lean's `Kopis.DFR` proves only fixed-message single-key
`2⁻¹⁵⁹` conditionally under `KopisDfrIndependenceAssumption`, not `𝔼[pkeMaxKeyDfr] ≤ 2⁻¹⁶⁵`).
The final two conjuncts (`≤ 2⁻¹¹¹` / `≤ 2⁻⁹⁵`) are **config-independent arithmetic evaluations of
the ROM + DFR terms alone**, excluding `γ`, AEAD, `genSecret`, and seed-visible MLWR terms.
Selective challenge with adaptive post-challenge queries (no adaptive Phase 1, standalone KEM, or
ciphertext anonymity). Classical ROM only. -/
theorem xiphos1024_unified_rom_capstone
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes xiphos1024Params.pkSize)
    (hCtT : T.Ct = Bytes xiphos1024Params.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (PolyT xiphos1024Params) (10 ^ 6))
    (hKeyCfg : ∀ (A : MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
        (s : T.SecretVec),
      ucfg.cfg.pke.keyCfg.roundProd A s =
        kopis1024MKeyPkeScheme.keyCfg.roundProd A (cast hSecVec s))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s =
        cbdSecretPMF xiphos1024Params (cast hSecVec s))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        kopis1024ByteMKeyPkeScheme.encrypt A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk xiphos1024Params kopis1024Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct =
        cast hCtT.symm (kopisEncodeCt xiphos1024Params kopis1024Codec ct))
    {γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s : T.SecretVec, cbdSecretPMF xiphos1024Params (cast hSecVec s) *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 165)⁻¹)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let totalBound : ℝ≥0∞ := unifiedCapTotal ucfg A qH qD 165 γ ε_aead
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist ucfg A)) true ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound ∧
      (∀ (s : T.SecretVec) (rho : T.Seed),
        ucfg.cfg.alg.derivePk s rho =
          cast hPkT.symm (kopisEncodePk xiphos1024Params kopis1024Codec (cast hSeedT rho)
            (kopis1024MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s)))) ∧
      (∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (m : T.Msg),
        ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m =
          cast hCtT.symm (kopisEncodeCt xiphos1024Params kopis1024Codec
            (kopis1024ByteMKeyPkeScheme.encrypt (ucfg.cfg.genMat rho)
              (kopis1024MKeyPkeScheme.keyCfg.roundProd (ucfg.cfg.genMat rho) (cast hSecVec s))
              (ucfg.cfg.genSecret r) (cast hMsgT m)))) ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          (unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 111)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          (unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 95)⁻¹) := by
  have hcard {α : Type} [Fintype α] (h : α = Bytes 32) : Fintype.card α = 2 ^ 256 := by
    subst h; exact card_bytes32
  have hDFR' : ∑' s : T.SecretVec, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 165)⁻¹ := by
    simpa only [hKeyDist] using hDFR
  have hbase := Xiphos.Security.xiphos1024_unified_rom_capstone ucfg
    (hcard hSeedT) (hcard hMsgT) (hcard hSST) (hcard hPkhT) (hcard hCthT)
    hDFR' hSpread hAead A hqRO hqD
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, ?_, ?_, hbase.2.2.2.1, hbase.2.2.2.2⟩
  · intro s rho
    rw [← ucfg.encodePk_roundProd s rho, hEncPk, hKeyCfg]
  · intro s rho r m
    rw [← ucfg.encodeCt_encrypt s rho r m, hEncCt, hEnc, hKeyCfg]

/-! ## Concrete Adaptive Classical-ROM Unlinkability capstones (`M = 10^6`) -/

/-- **Concrete Xiphos-768 Adaptive Classical-ROM Unlinkability Capstone (`M = 10^6`).**
Pins concrete Kopis-768 types (`kopisKeyMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)`),
`UnlinkabilityDiversifiers T.Div (10 ^ 6)`, and `AdaptiveUnlinkabilityAdversary`. Reduces to two
one-shot `(10^6 + 1)`-block matrix-uniform Decision-MLWR advantages (`768,000,768` scalar LWR
samples per key), explicit `genMatDistAdvantage` XOF terms, and the adaptive `H_div` + `ms0 = ms1`
decoupling bound `(2 * q_div + 1) / 2^256`. Classical ROM only. -/
theorem xiphos768_unlinkability_capstone
    {T : XiphosTypes} (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (divs : UnlinkabilityDiversifiers T.Div (10 ^ 6))
    (genMat : T.Seed → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (A : AdaptiveUnlinkabilityAdversary T
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) (10 ^ 6)) :
    let cfg := kopisKeyMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)
    let D0mat : MLWRDistinguisher
        (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
        (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) (10 ^ 6 + 1) :=
      ⟨fun inst0 => (mlwrRealDist (cfg.ofSeeded genMat) (10 ^ 6 + 1)).bind fun inst1 =>
        (uniform Bool).bind fun b =>
          (A.toPlain.run (unlinkViewFromPair inst0
            (fun j => genMat (inst1.1 j), inst1.2) b)).map fun b' => decide (b' = b)⟩
    let D1mat : MLWRDistinguisher
        (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
        (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) (10 ^ 6 + 1) :=
      ⟨fun inst1 => (mlwrUniformDist T.Seed
          (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
          (10 ^ 6 + 1)).bind fun inst0 =>
        (uniform Bool).bind fun b =>
          (A.toPlain.run (unlinkViewFromPair
            (fun j => genMat (inst0.1 j), inst0.2) inst1 b)).map fun b' => decide (b' = b)⟩
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 ∧
      (unlinkRomRealGuessGame divs cfg genMat A) true ≤
        (2 : ℝ≥0∞)⁻¹ +
        mlwrAdvantage cfg (10 ^ 6 + 1) D0mat +
        mlwrAdvantage cfg (10 ^ 6 + 1) D1mat +
        (genMatDistAdvantage (10 ^ 6 + 1) genMat (fun A0 => cfg.secretDist.bind fun s =>
          D0mat.run (A0, fun j => cfg.roundProd (A0 j) s)) +
         genMatDistAdvantage (10 ^ 6 + 1) genMat
          (fun A0 => (uniform (Fin (10 ^ 6 + 1) →
            VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)).bind fun u =>
            D0mat.run (A0, u)) +
         genMatDistAdvantage (10 ^ 6 + 1) genMat (fun A1 => cfg.secretDist.bind fun s =>
          D1mat.run (A1, fun j => cfg.roundProd (A1 j) s)) +
         genMatDistAdvantage (10 ^ 6 + 1) genMat
          (fun A1 => (uniform (Fin (10 ^ 6 + 1) →
            VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)).bind fun u =>
            D1mat.run (A1, u))) +
        (2 * (A.q .H_div : ℝ≥0∞) + 1) / ((2 : ℝ≥0∞) ^ 256) := by
  refine ⟨xiphos768_unlink_samples_eq, ?_⟩
  have h := adaptive_unlinkability_matrix_mlwr_prob_le divs
    (kopisKeyMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)) genMat A
  simpa [show (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 by exact_mod_cast hSeed] using h

/-- **Concrete Xiphos-1024 Adaptive Classical-ROM Unlinkability Capstone (`M = 10^6`).**
Pins concrete Kopis-1024 types (`kopisKeyMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)`),
`UnlinkabilityDiversifiers T.Div (10 ^ 6)`, and `AdaptiveUnlinkabilityAdversary`. Reduces to two
one-shot `(10^6 + 1)`-block matrix-uniform Decision-MLWR advantages (`1,024,001,024` scalar LWR
samples per key), explicit `genMatDistAdvantage` XOF terms, and the adaptive `H_div` + `ms0 = ms1`
decoupling bound `(2 * q_div + 1) / 2^256`. Classical ROM only. -/
theorem xiphos1024_unlinkability_capstone
    {T : XiphosTypes} (hSeed : Fintype.card T.Seed = 2 ^ 256)
    (divs : UnlinkabilityDiversifiers T.Div (10 ^ 6))
    (genMat : T.Seed → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (A : AdaptiveUnlinkabilityAdversary T
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) (10 ^ 6)) :
    let cfg := kopisKeyMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)
    let D0mat : MLWRDistinguisher
        (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
        (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) (10 ^ 6 + 1) :=
      ⟨fun inst0 => (mlwrRealDist (cfg.ofSeeded genMat) (10 ^ 6 + 1)).bind fun inst1 =>
        (uniform Bool).bind fun b =>
          (A.toPlain.run (unlinkViewFromPair inst0
            (fun j => genMat (inst1.1 j), inst1.2) b)).map fun b' => decide (b' = b)⟩
    let D1mat : MLWRDistinguisher
        (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
        (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) (10 ^ 6 + 1) :=
      ⟨fun inst1 => (mlwrUniformDist T.Seed
          (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
          (10 ^ 6 + 1)).bind fun inst0 =>
        (uniform Bool).bind fun b =>
          (A.toPlain.run (unlinkViewFromPair
            (fun j => genMat (inst0.1 j), inst0.2) inst1 b)).map fun b' => decide (b' = b)⟩
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      (unlinkRomRealGuessGame divs cfg genMat A) true ≤
        (2 : ℝ≥0∞)⁻¹ +
        mlwrAdvantage cfg (10 ^ 6 + 1) D0mat +
        mlwrAdvantage cfg (10 ^ 6 + 1) D1mat +
        (genMatDistAdvantage (10 ^ 6 + 1) genMat (fun A0 => cfg.secretDist.bind fun s =>
          D0mat.run (A0, fun j => cfg.roundProd (A0 j) s)) +
         genMatDistAdvantage (10 ^ 6 + 1) genMat
          (fun A0 => (uniform (Fin (10 ^ 6 + 1) →
            VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)).bind fun u =>
            D0mat.run (A0, u)) +
         genMatDistAdvantage (10 ^ 6 + 1) genMat (fun A1 => cfg.secretDist.bind fun s =>
          D1mat.run (A1, fun j => cfg.roundProd (A1 j) s)) +
         genMatDistAdvantage (10 ^ 6 + 1) genMat
          (fun A1 => (uniform (Fin (10 ^ 6 + 1) →
            VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)).bind fun u =>
            D1mat.run (A1, u))) +
        (2 * (A.q .H_div : ℝ≥0∞) + 1) / ((2 : ℝ≥0∞) ^ 256) := by
  refine ⟨xiphos1024_unlink_samples_eq, ?_⟩
  have h := adaptive_unlinkability_matrix_mlwr_prob_le divs
    (kopisKeyMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)) genMat A
  simpa [show (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 by exact_mod_cast hSeed] using h

/-! ## Concrete finite-security numerical bounds (aligned with `UnifiedROM`) -/

/-- Algebraic bridge identity matching the exact unified classical-ROM + key-averaged HHK17 DFR
bound `2 * (1 + 8 * qH) * δ + unifiedRomTailNum qH qD M / 2 ^ 256` from
`Xiphos.Security.UnifiedROM`. -/
theorem rom_dfr_hop_sum_eq (qH qD M : ℕ) (δ : ℝ≥0∞) :
    2 * (δ + 8 * (qH : ℝ≥0∞) * δ) +
      (unifiedRomTailNum qH qD M : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) =
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * δ +
      (unifiedRomTailNum qH qD M : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
  congr 1; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; ring

/-- **Xiphos-768 config-independent finite-security arithmetic (`M = 10^6`, assumed `δ_768 = 2⁻¹³⁶`, `2^256`).**
Pure arithmetic evaluation of `2(1 + 8 qH) δ + unifiedRomTailNum / 2^256` (`≤ 2⁻⁸²` at
`(2^48, 2^32)` and `≤ 2⁻⁶⁶` at `(2^64, 2^40)`) and the published QROM DFR formula (`2⁻³⁷`, `2⁻⁵`).
**Excludes** spreadness (`γ`), AEAD (`ε_aead`, IND-CPA, INT-CTXT), `genSecret`, and MLWR terms,
and assumes the external unproved DFR target `δ_768 = 2⁻¹³⁶` (not derived by `Xiphos.Kopis.DFR`). -/
theorem xiphos768_finite_security :
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        (unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 82)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        (unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹) ∧
    (min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
        (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 37 : ℝ)⁻¹) ∧
    (min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
        (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 5 : ℝ)⁻¹) :=
  ⟨unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   xiphos768_qrom_dfr_q48_error_bound.2.2,
   xiphos768_qrom_dfr_q64_error_bound.2.2⟩

/-- **Xiphos-1024 config-independent finite-security arithmetic (`M = 10^6`, assumed `δ_1024 = 2⁻¹⁶⁵`, `2^256`).**
Pure arithmetic evaluation of `2(1 + 8 qH) δ + unifiedRomTailNum / 2^256` (`≤ 2⁻¹¹¹` at
`(2^48, 2^32)` and `≤ 2⁻⁹⁵` at `(2^64, 2^40)`) and the published QROM DFR formula (`2⁻⁶⁶`, `2⁻³⁴`).
**Excludes** spreadness (`γ`), AEAD (`ε_aead`, IND-CPA, INT-CTXT), `genSecret`, and MLWR terms,
and assumes the external unproved DFR target `δ_1024 = 2⁻¹⁶⁵` (not derived by `Xiphos.Kopis.DFR`). -/
theorem xiphos1024_finite_security :
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        (unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 111)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        (unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 95)⁻¹) ∧
    (min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
        (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 66 : ℝ)⁻¹) ∧
    (min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
        (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 34 : ℝ)⁻¹) :=
  ⟨unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   xiphos1024_qrom_dfr_q48_error_bound.2.2,
   xiphos1024_qrom_dfr_q64_error_bound.2.2⟩

end Xiphos.Capstones
