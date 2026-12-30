module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Xiphos.Oracle.Comp
public import Xiphos.Oracle.Random
public import Xiphos.Security.Game12
public import Xiphos.Security.Game234
public import Xiphos.Security.MLWR
public import Xiphos.Security.Model
public import Xiphos.Security.UnifiedROM
public import Xiphos.Security.Unlinkability
public import Xiphos.Spec

@[expose] public section

/-!
# Private-coin averaging, explicit cost accounting, and full-`H_FO` half-split

Addresses the classical-model gaps where `MultiOracleComp` has no private-coin instruction,
no intrinsic runtime semantics, independent key-component sampling rather than `H_kg(sk)`, and
only the second 32-byte half of `H_FO` in `xiphosOracleSpec`.

## Main definitions and theorems

* **Private-coin adversaries:** `RandUnifiedCcaAdversary` and
  `RandAdaptiveSeededUnlinkabilityAdversary` pair a finite nonempty coin space `Coin` and
  distribution `coinDist : PMF Coin` with a coin-indexed family of deterministic adversaries
  under uniform query caps.
* **Explicit cost records:** `ResourceBudget`, `FoSimCost`, `ReductionCost`, and
  `UnlinkReductionCost` separate query counts, local time bounds, coin-sampling cost, reduction
  overhead, key-expansion / sampler calls (`hkgCalls`, `genSecretCalls`, `genMatCalls`), and
  full-`H_FO` vs projected-half storage/time.
* **Averaging lifts:** `rand_unified_rom_ind_cca2_u12_prob_le` and
  `rand_adaptive_seeded_unlinkability_prob_le` lift `xiphos_unified_rom_ind_cca2_u12_prob_le`
  and `adaptive_seeded_unlinkability_prob_le` by `PMF` averaging (honest coin-indexed
  expectation form), alongside `⨆ c` / `∃ c` max-coin forms (`*_max_coin_prob_le`) and the
  reverse-direction cancellation warning `mlwrAdvantage_coinDist_cancel_le`.
* **Statistical vs computational separation:** `StatVsCompBreakdown` and
  `unifiedCapTotal_eq_stat_add_comp` / `xiphos_unified_rom_stat_vs_comp_prob_le` split every
  bound term into pure ROM counting bounds, external statistical scheme properties (`δ_DFR`,
  `γ`, `ε_aead`), and computational advantages tagged with `ReductionCost`.
* **Full-64B `H_FO` half-split:** `fullFo_map_pkeRand_eq_uniform`,
  `xiphosFullFoOracleSpec`, `projFoComp`, and `projFoComp_runRandom_fst_eq` lift `FoHead`-blind
  computations over the projected `FoRand` oracle into the full `(FoHead × FoRand)` oracle with
  exact marginal equality, while `canonicalFoSimCost_full_eq_two_mul_projected` records the
  `2×` output storage identity (`n * (32 + 32) = 2 * (n * 32)`).
* **Non-vacuity witnesses:** `flipRandAdv` over `witnessUcfg` exhibits a fair-coin adversary
  whose expected acceptance probability (`1/2`) strictly differs from every fixed coin (`0` or
  `1`), strictly separates `pmfDist (𝔼_c p0) (𝔼_c p1) = 0` from `𝔼_c [pmfDist p0 p1] = 1`, and
  instantiates `rand_unified_rom_ind_cca2_u12_prob_le`.

## Honest scope and remaining gaps

`ResourceBudget`, `FoSimCost`, `ReductionCost`, and `UnlinkReductionCost` are **inert
accounting records**, not an executable RAM or circuit cost semantics inside `MultiOracleComp`
or `PMF`: `hkgCalls`, `genSecretCalls`, and `genMatCalls` do not affect `totalTime`, `cost` does
not affect `StatVsCompBreakdown.total` or appear in the conclusion of
`rand_adaptive_seeded_unlinkability_prob_le` (only in its premises),
and `projFoComp` lifts `FoHead`-blind computations only (adversaries directly reading bytes
`0..32` of `H_FO` remain unreduced). The `∑_c coinDist(c) * Adv(D_c)` bounds assume per-coin
(non-uniform advice) hardness rather than a single hop-commuted coin-sampling reduction; for
the `∃ c` / `⨆ c` max-coin corollaries, computing `argmax_c` is generally not PPT. Deployed
deterministic `H_kg` pseudorandomness remains external (represented by `hkgCalls`), and
`δ_DFR`, `γ`, `ε_aead`, MLWR, `genSecret`, AEAD IND-CPA, and AEAD INT-CTXT remain external
assumptions inherited from `UnifiedROM` and `Unlinkability`.
-/

namespace Xiphos.Security

open Finset Xiphos.Oracle Xiphos.Spec
open scoped ENNReal

/-! ## Explicit resource budgets and reduction cost accounting -/

/-- Query, local computation, and private-coin sampling budget for a randomized adversary.
This record performs accounting only; `MultiOracleComp` and `PMF` carry no intrinsic step
semantics. -/
structure ResourceBudget where
  /-- Maximum direct queries to each random oracle across all coins. -/
  qRO : XiphosOracleId → ℕ
  /-- Maximum decryption-oracle queries across all coins. -/
  qD : ℕ
  /-- Adversary local computation bound in abstract RAM/circuit steps. -/
  timeBound : ℕ
  /-- Cost to draw one private coin `c ← coinDist` (not `argmax_c`). -/
  coinSampleCost : ℕ

/-- Accounting for simulating the full `H_FO` output `(FoHead × FoRand)` versus only the
projected second half `FoRand` used by Xiphos (`32 + 32 = 64` bytes in the draft). -/
structure FoSimCost where
  /-- Number of distinct `H_FO` queries simulated. -/
  foQueries : ℕ
  /-- Byte width of the discarded first half `FoHead` (`32` in Xiphos). -/
  headBytes : ℕ
  /-- Byte width of the retained second half `FoRand` (`32` in Xiphos). -/
  randBytes : ℕ
  /-- Table storage in bytes when storing both halves `(FoHead × FoRand)`. -/
  fullOutputStorage : ℕ
  /-- Table storage in bytes when storing only the projected half `FoRand`. -/
  projectedStorage : ℕ
  /-- Extra local simulation time to generate and store the discarded first half. -/
  extraSimTime : ℕ

/-- Canonical `FoSimCost` for `foQueries` distinct `H_FO` calls with `32`-byte halves and
`extraPerQuery` simulation steps per call for the discarded head half. -/
def canonicalFoSimCost (foQueries extraPerQuery : ℕ) : FoSimCost where
  foQueries := foQueries
  headBytes := 32
  randBytes := 32
  fullOutputStorage := foQueries * (32 + 32)
  projectedStorage := foQueries * 32
  extraSimTime := foQueries * extraPerQuery

/-- For equal `32`-byte halves, simulating full 64-byte `H_FO` outputs stores exactly twice as
many bytes as storing only the projected 32-byte `FoRand` half. -/
theorem canonicalFoSimCost_full_eq_two_mul_projected (foQueries extraPerQuery : ℕ) :
    (canonicalFoSimCost foQueries extraPerQuery).fullOutputStorage =
      2 * (canonicalFoSimCost foQueries extraPerQuery).projectedStorage := by
  dsimp only [canonicalFoSimCost]
  omega

/-- Explicit cost accounting for the unified classical-ROM confidentiality + U-12 reductions,
separating adversary budget, per-reduction wrapper overhead, key-expansion/sampler calls, and
full-`H_FO` simulation storage and time. -/
structure ReductionCost where
  /-- Adversary query, local time, and coin-sampling budget. -/
  advBudget : ResourceBudget
  /-- Extra local time for the `M`-block key-MLWR reduction wrappers around `A`. -/
  mlwrRedTime : ℕ
  /-- Extra local time for the `1`-block encryption-MLWR reduction wrappers around `A`. -/
  encMlwrRedTime : ℕ
  /-- Extra local time for the AEAD IND-CPA and INT-CTXT reduction wrappers around `A`. -/
  aeadRedTime : ℕ
  /-- Extra local time for the `genSecret` sampler distinguisher wrappers around `A`. -/
  samplerRedTime : ℕ
  /-- Calls to deployed `H_kg(sk)` expansion (`0` in `unifiedGame0Dist`, `1` in deployment). -/
  hkgCalls : ℕ
  /-- Calls to `genSecret` across key generation, challenge encryption, and reductions. -/
  genSecretCalls : ℕ
  /-- Calls to `genMat` across `M` diversified public keys and decryption re-encryption. -/
  genMatCalls : ℕ
  /-- Full-`H_FO` versus projected-second-half simulation storage and time cost. -/
  fullFoHalfSplitCost : FoSimCost

/-- Total accounted abstract time of a unified reduction run, combining adversary time, coin
sampling, all four reduction wrappers, and discarded-`H_FO`-half simulation overhead. -/
def ReductionCost.totalTime (rc : ReductionCost) : ℕ :=
  rc.advBudget.timeBound + rc.advBudget.coinSampleCost +
    rc.mlwrRedTime + rc.encMlwrRedTime + rc.aeadRedTime + rc.samplerRedTime +
    rc.fullFoHalfSplitCost.extraSimTime

/-- Canonical `ReductionCost` for an `M`-diversifier unified reduction, charging `1 + qRO .H_FO +
qD` full-64B `H_FO` evaluations, `M + qD` matrix expansions, and explicit `hkgCalls`. -/
def canonicalUnifiedReductionCost (M : ℕ) (advBudget : ResourceBudget)
    (mlwrRedTime encMlwrRedTime aeadRedTime samplerRedTime : ℕ)
    (hkgCalls genSecretCalls foExtraPerQuery : ℕ) : ReductionCost where
  advBudget := advBudget
  mlwrRedTime := mlwrRedTime
  encMlwrRedTime := encMlwrRedTime
  aeadRedTime := aeadRedTime
  samplerRedTime := samplerRedTime
  hkgCalls := hkgCalls
  genSecretCalls := genSecretCalls
  genMatCalls := M + advBudget.qD
  fullFoHalfSplitCost :=
    canonicalFoSimCost (1 + advBudget.qRO .H_FO + advBudget.qD) foExtraPerQuery

/-- Explicit cost accounting for the adaptive seeded unlinkability reduction, separating
adversary budget, the two `(M + 1)`-block MLWR wrappers, and key-expansion/sampler calls. -/
structure UnlinkReductionCost where
  /-- Adversary query, local time, and coin-sampling budget. -/
  advBudget : ResourceBudget
  /-- Extra local time for the first `(M + 1)`-block seeded MLWR reduction wrapper. -/
  mlwrRedTime0 : ℕ
  /-- Extra local time for the second `(M + 1)`-block seeded MLWR reduction wrapper. -/
  mlwrRedTime1 : ℕ
  /-- Calls to deployed `H_kg` expansion (`0` in the idealized model, `2` in deployment). -/
  hkgCalls : ℕ
  /-- Calls to `genSecret` for the two secret keys (`2` when derived from `H_kg`). -/
  genSecretCalls : ℕ
  /-- Calls to `genMat` across the `2 * (M + 1)` public keys in the two MLWR instances. -/
  genMatCalls : ℕ

/-- Total accounted abstract time of the unlinkability reduction wrappers plus adversary budget. -/
def UnlinkReductionCost.totalTime (rc : UnlinkReductionCost) : ℕ :=
  rc.advBudget.timeBound + rc.advBudget.coinSampleCost + rc.mlwrRedTime0 + rc.mlwrRedTime1

/-! ## Private-coin averaging utilities -/

/-- For a finite nonempty coin space, the `coinDist`-weighted average of `f` is bounded by the
supremum `⨆ c, f c` over `ℝ≥0∞`. -/
theorem pmf_avg_le_iSup {Coin : Type*} [Fintype Coin] [Nonempty Coin]
    (coinDist : PMF Coin) (f : Coin → ℝ≥0∞) :
    ∑ c : Coin, coinDist c * f c ≤ ⨆ c : Coin, f c := by
  calc ∑ c : Coin, coinDist c * f c
      ≤ ∑ c : Coin, coinDist c * (⨆ c' : Coin, f c') :=
        Finset.sum_le_sum fun c _ => mul_le_mul_right (le_iSup f c) _
    _ = (∑ c : Coin, coinDist c) * (⨆ c' : Coin, f c') := (Finset.sum_mul _ _ _).symm
    _ = ⨆ c' : Coin, f c' := by
      have h1 : ∑ c : Coin, coinDist c = 1 := by
        simpa only [tsum_fintype] using coinDist.tsum_coe
      rw [h1, one_mul]

/-- For a finite nonempty coin space, `⨆ c, f c` is attained at some coin `cStar`, bounding the
`coinDist`-weighted average by `f cStar`. -/
theorem exists_max_coin_ge_avg {Coin : Type*} [Fintype Coin] [Nonempty Coin]
    (coinDist : PMF Coin) (f : Coin → ℝ≥0∞) :
    ∃ cStar : Coin, f cStar = (⨆ c : Coin, f c) ∧ ∑ c : Coin, coinDist c * f c ≤ f cStar := by
  obtain ⟨cStar, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have heq : f cStar = ⨆ c : Coin, f c :=
    le_antisymm (le_iSup f cStar) (iSup_le fun c => hmax c (Finset.mem_univ c))
  exact ⟨cStar, heq, (pmf_avg_le_iSup coinDist f).trans_eq heq.symm⟩

/-- Pointwise `PMF` averaging inequality for `pmfDist` over a finite coin space:
`pmfDist (𝔼_c[p0 c]) (𝔼_c[p1 c]) ≤ 𝔼_c[pmfDist (p0 c) (p1 c)]`. -/
theorem pmfDist_bind_avg_le {Coin : Type*} [Fintype Coin]
    (coinDist : PMF Coin) (p0 p1 : Coin → PMF Bool) :
    pmfDist (coinDist.bind p0) (coinDist.bind p1) ≤
      ∑ c : Coin, coinDist c * pmfDist (p0 c) (p1 c) := by
  refine (pmfDist_bind_le coinDist p0 p1 (fun c => pmfDist (p0 c) (p1 c)) fun _ => le_rfl).trans_eq
    ?_
  exact tsum_fintype _

/-- Over `ℝ`, `pmfDist μ ν` equals the exact absolute gap `|μ true - ν true|`. -/
theorem pmfDist_toReal_eq_abs (μ ν : PMF Bool) :
    (pmfDist μ ν).toReal = |(μ true).toReal - (ν true).toReal| := by
  have hμ : μ true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ true)
  have hν : ν true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one ν true)
  unfold pmfDist
  rcases le_total (ν true) (μ true) with hle | hle
  · rw [tsub_eq_zero_of_le hle, max_eq_left zero_le, ENNReal.toReal_sub_of_le hle hμ,
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hμ hle))]
  · rw [tsub_eq_zero_of_le hle, max_eq_right zero_le, ENNReal.toReal_sub_of_le hle hν,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hν hle))]

/-- Real-valued expectation averaging inequality:
`|𝔼_c[p0(c)] - 𝔼_c[p1(c)]| ≤ 𝔼_c[|p0(c) - p1(c)|]`. -/
theorem rand_pmfDist_toReal_avg_le {Coin : Type*} [Fintype Coin]
    (coinDist : PMF Coin) (p0 p1 : Coin → PMF Bool) :
    |((coinDist.bind p0) true).toReal - ((coinDist.bind p1) true).toReal| ≤
      ∑ c : Coin, (coinDist c).toReal * |(p0 c true).toReal - (p1 c true).toReal| := by
  have hbind (p : Coin → PMF Bool) :
      ((coinDist.bind p) true).toReal = ∑ c : Coin, (coinDist c).toReal * (p c true).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun c _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one coinDist c))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (p c) true))]
    exact Finset.sum_congr rfl fun c _ => ENNReal.toReal_mul
  rw [hbind p0, hbind p1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Randomized MLWR distinguisher that samples `c ← coinDist` and runs `D c`. -/
noncomputable def randMlwrDistinguisher {Coin Matrix Sample : Type*} {M : ℕ}
    (coinDist : PMF Coin) (D : Coin → MLWRDistinguisher Matrix Sample M) :
    MLWRDistinguisher Matrix Sample M where
  run inst := coinDist.bind fun c => (D c).run inst

/-- **Sign-cancellation direction lemma.** Averaging private coins *inside* `mlwrAdvantage`
can only decrease the distinguishing gap (`adv(𝔼_c[D c]) ≤ 𝔼_c[adv(D c)]`). This is the
opposite inequality from bounding `∑_c coinDist(c) * adv(D c)` by `adv(randMlwrDistinguisher)`:
the coin-indexed expectation lifts assume per-coin (non-uniform advice) hardness, whereas a
single uniform coin-sampling reduction must commute `coinDist.bind` through the game hops before
taking `|real - uniform|` (as `DraftUnlinkability` and `SharedTableUnlink` do). -/
theorem mlwrAdvantage_coinDist_cancel_le {Coin Secret Matrix Sample : Type*}
    [Fintype Coin] [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (coinDist : PMF Coin) (D : Coin → MLWRDistinguisher Matrix Sample M) :
    mlwrAdvantage cfg M (randMlwrDistinguisher coinDist D) ≤
      ∑ c : Coin, coinDist c * mlwrAdvantage cfg M (D c) := by
  unfold mlwrAdvantage randMlwrDistinguisher
  rw [PMF.bind_comm (mlwrRealDist cfg M) coinDist,
    PMF.bind_comm (mlwrUniformDist Matrix Sample M) coinDist]
  exact pmfDist_bind_avg_le coinDist _ _

/-! ## Randomized unified adversary and statistical vs computational decomposition -/

/-- A randomized classical adversary for the unified selective hybrid confidentiality + U-12 game,
carrying an explicit finite nonempty private-coin space `Coin`, coin distribution `coinDist`,
coin-indexed deterministic adversaries `adv`, and uniform per-oracle / decryption budgets. -/
structure RandUnifiedCcaAdversary (T : XiphosTypes) (M : ℕ) where
  /-- Finite private-coin space sampled once prior to game interaction. -/
  Coin : Type
  /-- Finiteness of `Coin`. -/
  fintypeCoin : Fintype Coin
  /-- Nonemptiness of `Coin` (needed for coin-indexed maxima). -/
  nonemptyCoin : Nonempty Coin
  /-- Distribution from which the adversary's private coin is drawn. -/
  coinDist : PMF Coin
  /-- Deterministic classical adversary run on coin `c`. -/
  adv : Coin → UnifiedCcaAdversary T M
  /-- Uniform direct random-oracle query cap across all coins. -/
  qRO : XiphosOracleId → ℕ
  /-- Uniform `O_Dec^{U12}` query cap across all coins. -/
  qD : ℕ
  /-- Every coin-indexed adversary respects `qRO`. -/
  qRO_le : ∀ c i, (adv c).qRO i ≤ qRO i
  /-- Every coin-indexed adversary respects `qD`. -/
  qD_le : ∀ c, (adv c).qD ≤ qD

instance {T : XiphosTypes} {M : ℕ} (A : RandUnifiedCcaAdversary T M) : Fintype A.Coin :=
  A.fintypeCoin

instance {T : XiphosTypes} {M : ℕ} (A : RandUnifiedCcaAdversary T M) : Nonempty A.Coin :=
  A.nonemptyCoin

/-- Real single-`matSeed` Unified Game 0 driven by a private-coin `RandUnifiedCcaAdversary`. -/
noncomputable def randUnifiedGame0Dist
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : RandUnifiedCcaAdversary T M) (b : Bool) : PMF Bool :=
  A.coinDist.bind fun c => unifiedGame0Dist ucfg (A.adv c) b

/-- Computational advantage terms of `xiphos_unified_rom_ind_cca2_u12_prob_le` for a single
fixed-coin `UnifiedCcaAdversary A` (seeded `M`-block MLWR, `1`-block encryption MLWR, `genSecret`
sampler distinguishing, AEAD IND-CPA, and AEAD INT-CTXT). -/
noncomputable def unifiedCompTerm
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (A : UnifiedCcaAdversary T M) : ℝ≥0∞ :=
  7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A false) +
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
        (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (unifiedGuardGenSecretDist ucfg A true)) +
  (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
      (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
    mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
      (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
    mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
      (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
    samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
      (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
    mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
      (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
    mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
      (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
  aeadIndCpaAdvantage ucfg.cfg.aeadScheme
    (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
  (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
    aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A))

/-- Inner U-12 error term matching the `let u12` binder of
`xiphos_unified_rom_ind_cca2_u12_prob_le`. -/
noncomputable def unifiedU12Term (T : XiphosTypes) (M : ℕ)
    (qRO : XiphosOracleId → ℕ) (qD : ℕ) (δ_DFR γ ε_aead : ℝ≥0∞) : ℝ≥0∞ :=
  (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
  (qRO .H_FO : ℝ≥0∞) * δ_DFR +
  (qD : ℝ≥0∞) * (ε_aead +
    ((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
    ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
    (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)

/-- Pure information-theoretic / statistical terms of `xiphos_unified_rom_ind_cca2_u12_prob_le`
(requiring no adversary time bound), combining ROM collision/preimage bounds with the external
statistical scheme parameters `δ_DFR`, `γ`, and `ε_aead`. -/
noncomputable def unifiedStatTerm (T : XiphosTypes) (M : ℕ)
    (qRO : XiphosOracleId → ℕ) (qD : ℕ) (δ_DFR γ ε_aead : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (game01FullErr (T := T) qRO qD +
    δ_DFR +
    (qD : ℝ≥0∞) * ε_aead +
    8 * unifiedU12Term T M qRO qD δ_DFR γ ε_aead +
    7 * (((qRO .H_FO + qRO .H_ss + qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
    7 * (((qRO .H_KDF + qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
    7 * (((1 + qRO .H_pk + qD).choose 2 : ℕ) / Fintype.card T.PkHash +
      ((qRO .H_div + qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
    3 * (((1 + qRO .H_ct + qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
    8 * ((qD : ℝ≥0∞) * γ) +
    (qRO .H_FO : ℝ≥0∞) * γ +
    13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
    9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash))

/-- The ROM-only portion of `unifiedStatTerm` obtained by zeroing out `δ_DFR`, `γ`, and
`ε_aead` (depends solely on query counts, `M`, and oracle-range cardinalities). -/
noncomputable def unifiedStatRomOnlyTerm (T : XiphosTypes) (M : ℕ)
    (qRO : XiphosOracleId → ℕ) (qD : ℕ) : ℝ≥0∞ :=
  unifiedStatTerm T M qRO qD 0 0 0

/-- The scheme-level statistical assumption portion of `unifiedStatTerm` (`δ_DFR`, `ε_aead`,
and `γ`; requires no adversary time bound, though each parameter is an external hypothesis). -/
noncomputable def unifiedStatSchemeTerm (qRO : XiphosOracleId → ℕ) (qD : ℕ)
    (δ_DFR γ ε_aead : ℝ≥0∞) : ℝ≥0∞ :=
  2 * ((1 + 8 * qRO .H_FO : ℕ) : ℝ≥0∞) * δ_DFR +
  18 * (qD : ℝ≥0∞) * ε_aead +
  (32 * (qD : ℝ≥0∞) + 2 * (qRO .H_FO : ℝ≥0∞)) * γ

/-- Exact split of `unifiedStatTerm` into pure ROM counting bounds plus scheme-level
statistical assumption terms (`δ_DFR`, `ε_aead`, `γ`). -/
theorem unifiedStatTerm_eq_rom_add_scheme (T : XiphosTypes) (M : ℕ)
    (qRO : XiphosOracleId → ℕ) (qD : ℕ) (δ_DFR γ ε_aead : ℝ≥0∞) :
    unifiedStatTerm T M qRO qD δ_DFR γ ε_aead =
      unifiedStatRomOnlyTerm T M qRO qD + unifiedStatSchemeTerm qRO qD δ_DFR γ ε_aead := by
  have hcast_dfr : (2 : ℝ≥0∞) * ((1 + 8 * qRO .H_FO : ℕ) : ℝ≥0∞) =
      2 + 2 * (8 * (qRO .H_FO : ℝ≥0∞)) := by
    push_cast
    rw [mul_add, mul_one]
  have hcast_aead : (18 : ℝ≥0∞) * (qD : ℝ≥0∞) = 2 * (qD : ℝ≥0∞) + 2 * (8 * (qD : ℝ≥0∞)) := by
    rw [← mul_add, ← one_add_mul, ← mul_assoc]
    have h18 : (18 : ℝ≥0∞) = 2 * (1 + 8) := by exact_mod_cast (rfl : 18 = 2 * (1 + 8))
    rw [h18]
  have hcast_gamma : (32 : ℝ≥0∞) * (qD : ℝ≥0∞) + 2 * (qRO .H_FO : ℝ≥0∞) =
      2 * (8 * (qD : ℝ≥0∞)) + 2 * (8 * (qD : ℝ≥0∞)) + 2 * (qRO .H_FO : ℝ≥0∞) := by
    have h32 : (32 : ℝ≥0∞) = 2 * 8 + 2 * 8 := by exact_mod_cast (rfl : 32 = 2 * 8 + 2 * 8)
    rw [h32, add_mul, mul_assoc]
  have hu12 : unifiedU12Term T M qRO qD δ_DFR γ ε_aead =
      unifiedU12Term T M qRO qD 0 0 0 +
        ((qRO .H_FO : ℝ≥0∞) * δ_DFR + (qD : ℝ≥0∞) * ε_aead + (qD : ℝ≥0∞) * γ) := by
    unfold unifiedU12Term
    simp only [mul_zero, add_zero, zero_add, mul_add]
    ac_rfl
  have hgroup : ∀ (a b c d e f g h i j k l u : ℝ≥0∞),
      2 * (a + b + c + 8 * (d + u) + e + f + g + h + i + j + k + l) =
        2 * (a + 0 + 0 + 8 * d + e + f + g + h + 0 + 0 + k + l) +
          (2 * b + 2 * c + 2 * (8 * u) + 2 * i + 2 * j) := by
    intro a b c d e f g h i j k l u
    have hmid :
        a + b + c + 8 * (d + u) + e + f + g + h + i + j + k + l =
        (a + 0 + 0 + 8 * d + e + f + g + h + 0 + 0 + k + l) +
          (b + c + 8 * u + i + j) := by
      simp only [add_zero, mul_add]
      ac_rfl
    rw [hmid]
    simp only [mul_add]
  unfold unifiedStatRomOnlyTerm unifiedStatTerm unifiedStatSchemeTerm
  rw [hu12]
  rw [hgroup]
  refine congrArg₂ (· + ·) (by simp only [mul_zero]) ?_
  rw [hcast_dfr, hcast_aead, hcast_gamma]
  simp only [mul_add, add_mul, mul_assoc]
  ac_rfl

/-- `unifiedStatTerm` is monotone in per-oracle query caps `qRO` and decryption cap `qD`. -/
theorem unifiedStatTerm_mono {T : XiphosTypes} {M qD qD' : ℕ}
    {qRO qRO' : XiphosOracleId → ℕ} {δ_DFR γ ε_aead : ℝ≥0∞}
    (hqRO : ∀ i, qRO i ≤ qRO' i) (hqD : qD ≤ qD') :
    unifiedStatTerm T M qRO qD δ_DFR γ ε_aead ≤
      unifiedStatTerm T M qRO' qD' δ_DFR γ ε_aead := by
  have h01 : game01FullErr (T := T) qRO qD ≤ game01FullErr (T := T) qRO' qD' := by
    unfold game01FullErr
    refine add_le_add ?_ ?_
    · refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (by
        have h1 := hqRO .H_div
        have h2 := hqRO .H_fb
        have h3 := hqRO .H_pk
        have hm : qD * (1 + 3 * (qRO .H_div + qD) + 3 * (1 + qRO .H_pk + qD)) ≤
            qD' * (1 + 3 * (qRO' .H_div + qD') + 3 * (1 + qRO' .H_pk + qD')) :=
          Nat.mul_le_mul hqD (by omega)
        omega)
    · refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (Nat.mul_le_mul hqD (Nat.mul_le_mul_left 3 (by
        have h4 := hqRO .H_FO; omega)))
  have hu12 : unifiedU12Term T M qRO qD δ_DFR γ ε_aead ≤
      unifiedU12Term T M qRO' qD' δ_DFR γ ε_aead := by
    unfold unifiedU12Term
    refine add_le_add (add_le_add
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (hqRO .H_div)) _)
      (mul_le_mul_left (Nat.cast_le.mpr (hqRO .H_FO)) _)) ?_
    refine mul_le_mul' (Nat.cast_le.mpr hqD) ?_
    refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) le_rfl
    · refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (by have := hqRO .H_KDF; omega)
    · refine ENNReal.div_le_div_right ?_ _
      exact_mod_cast (by have := hqRO .H_pk; omega)
    · exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hqRO .H_FO)) _
  have hpkCh : (1 + qRO .H_pk + qD).choose 2 ≤ (1 + qRO' .H_pk + qD').choose 2 :=
    Nat.choose_le_choose 2 (by have := hqRO .H_pk; omega)
  have hctCh : (1 + qRO .H_ct + qD).choose 2 ≤ (1 + qRO' .H_ct + qD').choose 2 :=
    Nat.choose_le_choose 2 (by have := hqRO .H_ct; omega)
  unfold unifiedStatTerm
  refine mul_le_mul_right ?_ _
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h01 le_rfl)
      (mul_le_mul_left (Nat.cast_le.mpr hqD) _))
      (mul_le_mul_right hu12 _))
      (mul_le_mul_right (ENNReal.div_le_div_right (Nat.cast_le.mpr (by
        have := hqRO .H_FO; have := hqRO .H_ss; omega)) _) _))
      (mul_le_mul_right (ENNReal.div_le_div_right (Nat.cast_le.mpr (by
        have := hqRO .H_KDF; omega)) _) _))
      (mul_le_mul_right (add_le_add
        (ENNReal.div_le_div_right (Nat.cast_le.mpr hpkCh) _)
        (ENNReal.div_le_div_right (Nat.cast_le.mpr (by
          have := hqRO .H_div; omega)) _)) _))
      (mul_le_mul_right (ENNReal.div_le_div_right (Nat.cast_le.mpr hctCh) _) _))
      (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr hqD) _) _))
      (mul_le_mul_left (Nat.cast_le.mpr (hqRO .H_FO)) _))
      le_rfl) le_rfl

/-- Fixed-coin unified bound rewritten cleanly as `unifiedCompTerm + unifiedStatTerm`. -/
theorem xiphos_unified_rom_comp_add_stat_prob_le
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) :
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCompTerm ucfg A + unifiedStatTerm T M A.qRO A.qD δ_DFR γ ε_aead :=
  xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hDFR hSpread hAead A

/-! ## Private-coin averaging lifts -/

/-- **Private-coin averaging lift for unified classical-ROM confidentiality + U-12 (exact
coin-indexed expectation form).** Averages `xiphos_unified_rom_ind_cca2_u12_prob_le` over
`c ← A.coinDist`, keeping every coin-indexed reduction adversary inside the expectation. This
bounds hardness against each fixed-coin adversary (non-uniform coin advice), not a single
uniform coin-sampling reduction; see `mlwrAdvantage_coinDist_cancel_le`. The statistical tail
is bounded by the uniform cap `(A.qRO, A.qD)`. -/
theorem rand_unified_rom_ind_cca2_u12_prob_le
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : RandUnifiedCcaAdversary T M) :
    pmfDist (randUnifiedGame0Dist ucfg A false) (randUnifiedGame0Dist ucfg A true) ≤
      (∑ c : A.Coin, A.coinDist c * unifiedCompTerm ucfg (A.adv c)) +
      (∑ c : A.Coin, A.coinDist c *
        unifiedStatTerm T M (A.adv c).qRO (A.adv c).qD δ_DFR γ ε_aead) ∧
    (∑ c : A.Coin, A.coinDist c *
        unifiedStatTerm T M (A.adv c).qRO (A.adv c).qD δ_DFR γ ε_aead) ≤
      unifiedStatTerm T M A.qRO A.qD δ_DFR γ ε_aead := by
  refine ⟨?_, ?_⟩
  · calc pmfDist (randUnifiedGame0Dist ucfg A false) (randUnifiedGame0Dist ucfg A true)
        ≤ ∑ c : A.Coin, A.coinDist c *
            pmfDist (unifiedGame0Dist ucfg (A.adv c) false)
              (unifiedGame0Dist ucfg (A.adv c) true) :=
          pmfDist_bind_avg_le A.coinDist _ _
      _ ≤ ∑ c : A.Coin, A.coinDist c *
            (unifiedCompTerm ucfg (A.adv c) +
              unifiedStatTerm T M (A.adv c).qRO (A.adv c).qD δ_DFR γ ε_aead) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_right
            (xiphos_unified_rom_comp_add_stat_prob_le ucfg hDFR hSpread hAead (A.adv c)) _
      _ = (∑ c : A.Coin, A.coinDist c * unifiedCompTerm ucfg (A.adv c)) +
          (∑ c : A.Coin, A.coinDist c *
            unifiedStatTerm T M (A.adv c).qRO (A.adv c).qD δ_DFR γ ε_aead) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
  · calc ∑ c : A.Coin, A.coinDist c *
          unifiedStatTerm T M (A.adv c).qRO (A.adv c).qD δ_DFR γ ε_aead
        ≤ ∑ c : A.Coin, A.coinDist c * unifiedStatTerm T M A.qRO A.qD δ_DFR γ ε_aead :=
          Finset.sum_le_sum fun c _ => mul_le_mul_right
            (unifiedStatTerm_mono (A.qRO_le c) (A.qD_le c)) _
      _ = (∑ c : A.Coin, A.coinDist c) * unifiedStatTerm T M A.qRO A.qD δ_DFR γ ε_aead :=
          (Finset.sum_mul _ _ _).symm
      _ = unifiedStatTerm T M A.qRO A.qD δ_DFR γ ε_aead := by
          have h1 : ∑ c : A.Coin, A.coinDist c = 1 := by
            simpa only [tsum_fintype] using A.coinDist.tsum_coe
          rw [h1, one_mul]

/-- **Private-coin max-coin lift (`⨆ c` and `∃ c*` forms).** Bounds the randomized advantage by
the worst coin `c*` in the finite nonempty space `A.Coin` (with uniform statistical cap
`unifiedStatTerm T M A.qRO A.qD`). **PPT caveat:** finding `argmax_c` is generally not PPT; a
PPT reduction must *sample* `c ← A.coinDist` and pay `coinSampleCost`, not compute `c*`. -/
theorem rand_unified_rom_ind_cca2_u12_max_coin_prob_le
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : RandUnifiedCcaAdversary T M) :
    pmfDist (randUnifiedGame0Dist ucfg A false) (randUnifiedGame0Dist ucfg A true) ≤
      (⨆ c : A.Coin, unifiedCompTerm ucfg (A.adv c)) +
        unifiedStatTerm T M A.qRO A.qD δ_DFR γ ε_aead ∧
    ∃ cStar : A.Coin,
      pmfDist (randUnifiedGame0Dist ucfg A false) (randUnifiedGame0Dist ucfg A true) ≤
        unifiedCompTerm ucfg (A.adv cStar) +
          unifiedStatTerm T M A.qRO A.qD δ_DFR γ ε_aead := by
  have ⟨havg, hstat⟩ := rand_unified_rom_ind_cca2_u12_prob_le ucfg hDFR hSpread hAead A
  have hsup : ∑ c : A.Coin, A.coinDist c * unifiedCompTerm ucfg (A.adv c) ≤
      ⨆ c : A.Coin, unifiedCompTerm ucfg (A.adv c) :=
    pmf_avg_le_iSup A.coinDist fun c => unifiedCompTerm ucfg (A.adv c)
  obtain ⟨cStar, _, hmax⟩ :=
    exists_max_coin_ge_avg A.coinDist fun c => unifiedCompTerm ucfg (A.adv c)
  exact ⟨havg.trans (add_le_add hsup hstat), cStar, havg.trans (add_le_add hmax hstat)⟩

/-- Randomized classical adversary for wire-PK `(ρ, b)` adaptive `M`-key unlinkability, with
finite nonempty private-coin space `Coin`, coin distribution `coinDist`, and uniform `q` cap. -/
structure RandAdaptiveSeededUnlinkabilityAdversary (T : XiphosTypes) (Sample : Type*) (M : ℕ) where
  /-- Finite private-coin space sampled prior to interaction. -/
  Coin : Type
  /-- Finiteness of `Coin`. -/
  fintypeCoin : Fintype Coin
  /-- Nonemptiness of `Coin`. -/
  nonemptyCoin : Nonempty Coin
  /-- Private-coin distribution `c ← coinDist`. -/
  coinDist : PMF Coin
  /-- Deterministic adaptive unlinkability adversary run on coin `c`. -/
  adv : Coin → AdaptiveSeededUnlinkabilityAdversary T Sample M
  /-- Uniform per-oracle query cap across all coins. -/
  q : XiphosOracleId → ℕ
  /-- Every coin-indexed adversary respects `q`. -/
  q_le : ∀ c i, (adv c).q i ≤ q i

instance {T : XiphosTypes} {Sample : Type*} {M : ℕ}
    (A : RandAdaptiveSeededUnlinkabilityAdversary T Sample M) : Fintype A.Coin :=
  A.fintypeCoin

instance {T : XiphosTypes} {Sample : Type*} {M : ℕ}
    (A : RandAdaptiveSeededUnlinkabilityAdversary T Sample M) : Nonempty A.Coin :=
  A.nonemptyCoin

/-- True `H_div`-first wire-PK unlinkability game driven by a private-coin adversary. -/
noncomputable def randUnlinkRomSeededTrueGuessGame {T : XiphosTypes}
    {Secret Matrix Sample : Type*} {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : RandAdaptiveSeededUnlinkabilityAdversary T Sample M) : PMF Bool :=
  A.coinDist.bind fun c => unlinkRomSeededTrueGuessGame divs cfg genMat (A.adv c)

/-- **Private-coin averaging lift for wire-PK `(ρ, b)` adaptive `M`-key unlinkability.**
Averages `adaptive_seeded_unlinkability_prob_le` over `c ← A.coinDist`, keeping both
coin-indexed `(M + 1)`-block seeded MLWR distinguishers inside the expectation (per-coin
non-uniform advice hardness; see `mlwrAdvantage_coinDist_cancel_le`). The `cost` and `_hcostQ`
parameters are inert accounting inputs that do not enter the conclusion. Also provides the
`∃ c*` / `⨆ c` max-coin bound. -/
theorem rand_adaptive_seeded_unlinkability_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type*} [Fintype Sample] [Nonempty Sample] {M : ℕ}
    (divs : UnlinkabilityDiversifiers T.Div M)
    (cfg : MLWRConfig Secret Matrix Sample) (genMat : T.Seed → Matrix)
    (A : RandAdaptiveSeededUnlinkabilityAdversary T Sample M)
    (cost : UnlinkReductionCost)
    (_hcostQ : ∀ i, A.q i ≤ cost.advBudget.qRO i) :
    let mlwrPair (c : A.Coin) : ℝ≥0∞ :=
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
        (unlinkDist0 (cfg.ofSeeded genMat) M (A.adv c).toPlain) +
      mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)
        (unlinkDist1 T.Seed Sample M (A.adv c).toPlain)
    let romTail : ℝ≥0∞ := (2 * (A.q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed
    (randUnlinkRomSeededTrueGuessGame divs cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ + (∑ c : A.Coin, A.coinDist c * mlwrPair c) + romTail ∧
    (randUnlinkRomSeededTrueGuessGame divs cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ + (⨆ c : A.Coin, mlwrPair c) + romTail ∧
    ∃ cStar : A.Coin,
      (randUnlinkRomSeededTrueGuessGame divs cfg genMat A) true ≤
        (2 : ℝ≥0∞)⁻¹ + mlwrPair cStar + romTail := by
  intro mlwrPair romTail
  have havg : (randUnlinkRomSeededTrueGuessGame divs cfg genMat A) true ≤
      (2 : ℝ≥0∞)⁻¹ + (∑ c : A.Coin, A.coinDist c * mlwrPair c) + romTail := by
    unfold randUnlinkRomSeededTrueGuessGame
    rw [PMF.bind_apply, tsum_fintype]
    calc ∑ c : A.Coin, A.coinDist c *
            (unlinkRomSeededTrueGuessGame divs cfg genMat (A.adv c)) true
        ≤ ∑ c : A.Coin, A.coinDist c * ((2 : ℝ≥0∞)⁻¹ + mlwrPair c + romTail) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_right
            ((adaptive_seeded_unlinkability_prob_le divs cfg genMat (A.adv c)).trans (by
              have hq : ((2 * ((A.adv c).q .H_div : ℝ≥0∞) + 1) / Fintype.card T.Seed) ≤ romTail :=
                ENNReal.div_le_div_right (add_le_add_left
                  (mul_le_mul_right (Nat.cast_le.mpr (A.q_le c .H_div)) _) _) _
              refine (add_le_add le_rfl hq).trans_eq' ?_
              dsimp only [mlwrPair]
              ac_rfl)) _
      _ = (∑ c : A.Coin, A.coinDist c) * (2 : ℝ≥0∞)⁻¹ +
          (∑ c : A.Coin, A.coinDist c * mlwrPair c) +
          (∑ c : A.Coin, A.coinDist c) * romTail := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = (2 : ℝ≥0∞)⁻¹ + (∑ c : A.Coin, A.coinDist c * mlwrPair c) + romTail := by
          have h1 : ∑ c : A.Coin, A.coinDist c = 1 := by
            simpa only [tsum_fintype] using A.coinDist.tsum_coe
          rw [h1, one_mul, one_mul]
  have hsup := pmf_avg_le_iSup A.coinDist mlwrPair
  obtain ⟨cStar, _, hmax⟩ := exists_max_coin_ge_avg A.coinDist mlwrPair
  exact ⟨havg, havg.trans (add_le_add_left (add_le_add_right hsup _) _),
    cStar, havg.trans (add_le_add_left (add_le_add_right hmax _) _)⟩

/-! ## Statistical vs computational separation for `unifiedCapTotal` -/

/-- Explicit separation of `unifiedCapTotal` into (i) pure information-theoretic ROM counting
bounds, (ii) scheme-level statistical assumption terms (`δ_DFR`, `γ`, `ε_aead`), and (iii)
efficient computational advantage terms tagged with `ReductionCost`. -/
structure StatVsCompBreakdown where
  /-- Pure query-count / range-cardinality ROM tail (`unifiedRomTailNum / 2^256`; no time bound). -/
  statRomTerm : ℝ≥0∞
  /-- External statistical scheme terms (`δ_DFR`, `ε_aead`, `γ`; no adversary time bound). -/
  statExternalTerm : ℝ≥0∞
  /-- Seeded `M`-block key-MLWR terms (tagged with `mlwrRedTime`, `genMatCalls`, `hkgCalls`). -/
  compKeyMlwrTerm : ℝ≥0∞
  /-- Seeded `1`-block encryption-MLWR terms (tagged with `cost.encMlwrRedTime`). -/
  compEncMlwrTerm : ℝ≥0∞
  /-- `genSecret` XOF sampler terms (tagged with `cost.samplerRedTime`, `genSecretCalls`). -/
  compGenSecretTerm : ℝ≥0∞
  /-- One-time AEAD IND-CPA term (tagged with `cost.aeadRedTime`). -/
  compAeadIndCpaTerm : ℝ≥0∞
  /-- One-ciphertext AEAD INT-CTXT terms (tagged with `cost.aeadRedTime`). -/
  compAeadIntCtxtTerm : ℝ≥0∞
  /-- Explicit reduction cost accounting (includes `fullFoHalfSplitCost` and `hkgCalls`). -/
  cost : ReductionCost

/-- Sum of the information-theoretic / statistical parts (no adversary time bound required). -/
noncomputable def StatVsCompBreakdown.statTotal (b : StatVsCompBreakdown) : ℝ≥0∞ :=
  b.statRomTerm + b.statExternalTerm

/-- Sum of the computational assumption parts (each tagged by `b.cost`). -/
noncomputable def StatVsCompBreakdown.compTotal (b : StatVsCompBreakdown) : ℝ≥0∞ :=
  b.compKeyMlwrTerm + b.compEncMlwrTerm + b.compGenSecretTerm +
    b.compAeadIndCpaTerm + b.compAeadIntCtxtTerm

/-- Combined total bound `compTotal + statTotal`. -/
noncomputable def StatVsCompBreakdown.total (b : StatVsCompBreakdown) : ℝ≥0∞ :=
  b.compTotal + b.statTotal

/-- Build the exact `StatVsCompBreakdown` corresponding to `unifiedCapTotal ucfg A qH qD dfrExp γ
ε_aead` paired with a `ReductionCost`. -/
noncomputable def unifiedCapBreakdown
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    (A : UnifiedCcaAdversary T (10 ^ 6)) (qH qD dfrExp : ℕ) (γ ε_aead : ℝ≥0∞)
    (cost : ReductionCost) : StatVsCompBreakdown where
  statRomTerm := (unifiedRomTailNum qH qD (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)
  statExternalTerm :=
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
    18 * (qD : ℝ≥0∞) * ε_aead +
    (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ
  compKeyMlwrTerm :=
    7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
          (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true))) +
    (mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
        (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
      mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
        (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true))
  compEncMlwrTerm :=
    7 * (mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true))) +
    (mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
      mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
        (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true))
  compGenSecretTerm :=
    7 * (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (unifiedGuardGenSecretDist ucfg A false) +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (unifiedGuardGenSecretDist ucfg A true)) +
    (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
      samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
        (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true))
  compAeadIndCpaTerm :=
    aeadIndCpaAdvantage ucfg.cfg.aeadScheme
      (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A))
  compAeadIntCtxtTerm :=
    aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
    aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)
  cost := cost

/-- **Exact statistical-vs-computational decomposition of `unifiedCapTotal`.**
The sum of the separated pure ROM, external statistical (`δ_DFR`, `γ`, `ε_aead`), and
cost-tagged computational terms equals `unifiedCapTotal` identically. -/
theorem unifiedCapTotal_eq_stat_add_comp
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    (A : UnifiedCcaAdversary T (10 ^ 6)) (qH qD dfrExp : ℕ) (γ ε_aead : ℝ≥0∞)
    (cost : ReductionCost) :
    (unifiedCapBreakdown ucfg A qH qD dfrExp γ ε_aead cost).total =
      unifiedCapTotal ucfg A qH qD dfrExp γ ε_aead := by
  unfold StatVsCompBreakdown.total StatVsCompBreakdown.compTotal StatVsCompBreakdown.statTotal
    unifiedCapBreakdown unifiedCapTotal
  simp only [mul_add]
  ac_rfl

/-- **General unified ROM bound with explicit statistical-vs-computational separation.**
Matches `xiphos_unified_rom_ind_cca2_u12_prob_le` identically while exposing the three-way split
into pure ROM counting bounds, external statistical scheme properties, and computational terms. -/
theorem xiphos_unified_rom_stat_vs_comp_prob_le
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) :
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCompTerm ucfg A +
        unifiedStatRomOnlyTerm T M A.qRO A.qD +
        unifiedStatSchemeTerm A.qRO A.qD δ_DFR γ ε_aead := by
  refine (xiphos_unified_rom_comp_add_stat_prob_le ucfg hDFR hSpread hAead A).trans_eq ?_
  rw [unifiedStatTerm_eq_rom_add_scheme, add_assoc]

/-! ## Full-64B `H_FO` half-split statistical equivalence -/

/-- Projecting the second component from `uniform (FoHead × FoRand)` yields `uniform FoRand`
exactly (zero statistical loss). -/
theorem fullFo_map_pkeRand_eq_uniform {FoHead FoRand : Type*}
    [Fintype FoHead] [Nonempty FoHead] [Fintype FoRand] [Nonempty FoRand] :
    (uniform (FoHead × FoRand)).map Prod.snd = uniform FoRand := by
  classical
  ext r
  rw [PMF.map_apply, uniform_apply, tsum_fintype, Fintype.sum_prod_type]
  have hrow (h : FoHead) :
      ∑ r' : FoRand, (if r = r' then uniform (FoHead × FoRand) (h, r') else 0) =
        (Fintype.card (FoHead × FoRand) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_eq_single r]
    · simp [uniform_apply]
    · intro r' _ hne; simp [Ne.symm hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- The same marginal identity phrased over `Xiphos.Spec.FoOutput FoHead FoRand`. -/
theorem fullFo_foOutput_map_pkeRand_eq_uniform {FoHead FoRand : Type}
    [Fintype FoHead] [Nonempty FoHead] [Fintype FoRand] [Nonempty FoRand] :
    ((uniform (FoHead × FoRand)).map fun p => FoOutput.mk p.1 p.2).map FoOutput.pkeRand =
      uniform FoRand := by
  rw [PMF.map_comp]
  exact fullFo_map_pkeRand_eq_uniform

/-- Any continuation reading only the second `H_FO` half sees the exact same distribution under
`uniform (FoHead × FoRand)` as under `uniform FoRand`. -/
theorem fullFo_bind_snd_eq {FoHead FoRand β : Type*}
    [Fintype FoHead] [Nonempty FoHead] [Fintype FoRand] [Nonempty FoRand]
    (k : FoRand → PMF β) :
    (uniform (FoHead × FoRand)).bind (fun p => k p.2) = (uniform FoRand).bind k := by
  rw [← fullFo_map_pkeRand_eq_uniform (FoHead := FoHead) (FoRand := FoRand), PMF.bind_map]
  rfl

/-- Ciphertext spreadness over full `(FoHead × FoRand)` equals spreadness over `FoRand` alone
(statistical identity; computational simulation still pays `2×` output storage). -/
theorem fullFo_spread_eq_projected {FoHead FoRand Pk Msg Ct : Type*}
    [Fintype FoHead] [Nonempty FoHead] [Fintype FoRand] [Nonempty FoRand]
    (pkeEncrypt : FoRand → Pk → Msg → Ct) (pk : Pk) (m : Msg) (ct : Ct) :
    (uniform (FoHead × FoRand)).toOuterMeasure {p | pkeEncrypt p.2 pk m = ct} =
      (uniform FoRand).toOuterMeasure {r | pkeEncrypt r pk m = ct} := by
  have h := congrArg (fun μ : PMF FoRand => μ.toOuterMeasure {r | pkeEncrypt r pk m = ct})
    (fullFo_map_pkeRand_eq_uniform (FoHead := FoHead) (FoRand := FoRand))
  rw [PMF.toOuterMeasure_map_apply] at h
  exact h

/-- Oracle specification identical to `xiphosOracleSpec T` except `.H_FO` returns full pairs
`FoHead × T.FoRand` (`64` bytes when both halves are `Bytes 32`). -/
abbrev xiphosFullFoOracleSpec (T : XiphosTypes) (FoHead : Type) : OracleSpec XiphosOracleId where
  domain := (xiphosOracleSpec T).domain
  range
    | .H_FO => FoHead × T.FoRand
    | .H_div => T.Seed
    | .H_ct => T.CtHash
    | .H_ss => T.SharedSecret
    | .H_fb => T.Seed
    | .H_pk => T.PkHash
    | .H_KDF => T.AeadKey

instance (T : XiphosTypes) (FoHead : Type) (i : XiphosOracleId) :
    DecidableEq ((xiphosFullFoOracleSpec T FoHead).domain i) :=
  inferInstanceAs (DecidableEq ((xiphosOracleSpec T).domain i))

instance (T : XiphosTypes) (FoHead : Type) [DecidableEq FoHead] (i : XiphosOracleId) :
    DecidableEq ((xiphosFullFoOracleSpec T FoHead).range i) := by
  cases i <;> dsimp only [xiphosFullFoOracleSpec] <;> exact inferInstance

instance (T : XiphosTypes) (FoHead : Type) [Fintype FoHead] (i : XiphosOracleId) :
    Fintype ((xiphosFullFoOracleSpec T FoHead).range i) := by
  cases i <;> dsimp only [xiphosFullFoOracleSpec] <;> exact inferInstance

instance (T : XiphosTypes) (FoHead : Type) [Nonempty FoHead] (i : XiphosOracleId) :
    Nonempty ((xiphosFullFoOracleSpec T FoHead).range i) := by
  cases i <;> dsimp only [xiphosFullFoOracleSpec] <;> exact inferInstance

/-- Project a single full-`H_FO` oracle answer down to its `xiphosOracleSpec T` answer (keeping
only `Prod.snd` on `.H_FO` and leaving every other oracle unchanged). -/
def projFoRange {T : XiphosTypes} {FoHead : Type} :
    ∀ (i : XiphosOracleId), (xiphosFullFoOracleSpec T FoHead).range i →
      (xiphosOracleSpec T).range i
  | .H_FO, p => p.2
  | .H_div, x => x
  | .H_ct, x => x
  | .H_ss, x => x
  | .H_fb, x => x
  | .H_pk, x => x
  | .H_KDF, x => x

/-- Project one log entry from `xiphosFullFoOracleSpec T FoHead` to `xiphosOracleSpec T`. -/
def projFoEntry {T : XiphosTypes} {FoHead : Type}
    (e : Σ x : (xiphosFullFoOracleSpec T FoHead).Query,
      (xiphosFullFoOracleSpec T FoHead).range x.1) :
    Σ x : (xiphosOracleSpec T).Query, (xiphosOracleSpec T).range x.1 :=
  ⟨e.1, projFoRange e.1.1 e.2⟩

/-- Lift a `FoHead`-blind computation over the projected `FoRand` oracle to one that queries
the full `(FoHead × FoRand)` oracle and discards the first half `FoHead`. Does not cover
adversaries that directly inspect bytes `0..32` (`FoHead`) of `H_FO`. -/
def projFoComp {T : XiphosTypes} {FoHead α : Type} :
    MultiOracleComp (xiphosOracleSpec T) α →
      MultiOracleComp (xiphosFullFoOracleSpec T FoHead) α
  | .pure a => .pure a
  | .query i t k => .query i t fun r => projFoComp (k (projFoRange i r))

/-- `projFoComp` preserves exact per-oracle query bounds. -/
theorem projFoComp_queryBound {T : XiphosTypes} {FoHead α : Type}
    {A : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : A.QueryBound q) :
    (projFoComp (FoHead := FoHead) A).QueryBound q := by
  induction hq with
  | pure a q => exact MultiOracleComp.QueryBound.pure a q
  | query _ ih => exact MultiOracleComp.QueryBound.query fun r => ih (projFoRange _ r)

/-- Lookup in a projected log equals projecting the lookup result in the full log. -/
private theorem dlookup_map_projFoEntry {T : XiphosTypes} {FoHead : Type}
    (log : (xiphosFullFoOracleSpec T FoHead).Log)
    (x : (xiphosOracleSpec T).Query) :
    (log.map projFoEntry).dlookup x =
      (log.dlookup x).map (projFoRange x.1) := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k, v⟩ := e
    simp only [List.map_cons, projFoEntry, List.dlookup]
    by_cases h : k = x
    · subst h; simp
    · simp [h, ih]

/-- Pushing `uniform` on any range of `xiphosFullFoOracleSpec` through `projFoRange` produces
`uniform` on the corresponding range of `xiphosOracleSpec`. -/
private theorem uniform_map_projFoRange {T : XiphosTypes} {FoHead : Type}
    [Fintype FoHead] [Nonempty FoHead] (i : XiphosOracleId) :
    (uniform ((xiphosFullFoOracleSpec T FoHead).range i)).map (projFoRange i) =
      uniform ((xiphosOracleSpec T).range i) := by
  cases i
  · exact PMF.map_id _
  · exact PMF.map_id _
  · exact PMF.map_id _
  · exact PMF.map_id _
  · exact PMF.map_id _
  · exact fullFo_map_pkeRand_eq_uniform
  · exact PMF.map_id _

/-- **Full-`H_FO` vs projected-second-half adaptive equivalence.**
Running `projFoComp A` against the lazy random oracle `xiphosFullFoOracleSpec T FoHead` yields
the exact same output distribution as running `A` against the projected `xiphosOracleSpec T`,
for every initial full log `log` (with projected log `log.map projFoEntry`, of identical length
yet storing both halves on every `.H_FO` entry). -/
theorem projFoComp_runRandom_fst_eq {T : XiphosTypes} {FoHead α : Type}
    [DecidableEq FoHead] [Fintype FoHead] [Nonempty FoHead]
    (A : MultiOracleComp (xiphosOracleSpec T) α)
    (log : (xiphosFullFoOracleSpec T FoHead).Log) :
    ((projFoComp (FoHead := FoHead) A).runRandom log).map Prod.fst =
      (A.runRandom (log.map projFoEntry)).map Prod.fst := by
  induction A generalizing log with
  | pure a =>
    simp [projFoComp, MultiOracleComp.runRandom, PMF.pure_map]
  | query i t k ih =>
    simp only [projFoComp, MultiOracleComp.runRandom, dlookup_map_projFoEntry]
    cases hlook : log.dlookup ⟨i, t⟩ with
    | some r =>
      simp only [Option.map_some]
      exact ih (projFoRange i r) log
    | none =>
      simp only [Option.map_none, PMF.map_bind]
      have hrew :
          (uniform ((xiphosFullFoOracleSpec T FoHead).range i)).bind
              (fun r => ((projFoComp (k (projFoRange i r))).runRandom
                (⟨⟨i, t⟩, r⟩ :: log)).map Prod.fst) =
          (uniform ((xiphosFullFoOracleSpec T FoHead).range i)).bind
              (fun r => ((k (projFoRange i r)).runRandom
                (⟨⟨i, t⟩, projFoRange i r⟩ :: log.map projFoEntry)).map Prod.fst) :=
        congrArg _ (funext fun r => ih (projFoRange i r) (⟨⟨i, t⟩, r⟩ :: log))
      rw [hrew, ← uniform_map_projFoRange (T := T) (FoHead := FoHead) i, PMF.bind_map]
      rfl

/-- Starting from the empty log `[]`, `projFoComp A` under the full 64-byte `H_FO` oracle has the
exact same output distribution as `A` under the projected 32-byte `FoRand` oracle. -/
theorem projFoComp_runRandom_nil_fst_eq {T : XiphosTypes} {FoHead α : Type}
    [DecidableEq FoHead] [Fintype FoHead] [Nonempty FoHead]
    (A : MultiOracleComp (xiphosOracleSpec T) α) :
    ((projFoComp (FoHead := FoHead) A).runRandom []).map Prod.fst =
      (A.runRandom []).map Prod.fst :=
  projFoComp_runRandom_fst_eq A []

/-! ## Concrete non-vacuity and coin-cancellation witnesses -/

/-- Minimal finite `XiphosTypes` witness where `Plaintext = AeadCt = Bool` carries the challenge
bit `b` and all other components are `Unit`. -/
def witnessTypes : XiphosTypes where
  Seed := Unit
  Div := Unit
  Msg := Unit
  CtHash := Unit
  PkHash := Unit
  SharedSecret := Unit
  FoRand := Unit
  Pk := Unit
  Ct := Unit
  ClassicalIvk := Unit
  ClassicalSS := Unit
  Epk := Unit
  AeadKey := Unit
  AeadCt := Bool
  Plaintext := Bool
  Note := Unit
  SecretVec := Unit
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

/-- Minimal `XiphosAlg` over `witnessTypes` whose `aeadEncrypt` passes the challenge bit through. -/
def witnessAlg : XiphosAlg witnessTypes where
  derivePk _ _ := ()
  pkSeed _ := ()
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt _ _ _ := ()
  pkeDecrypt _ _ := ()
  kaAgree _ _ := ()
  aeadEncrypt _ pt := pt
  aeadDecrypt _ ct := some ct
  extractDiv _ := ()
  checkNote _ _ _ := none
  zeroDiv := ()

/-- Minimal `UnifiedConfig` over `witnessTypes` with `M = 1`, `pt0 = false`, and `pt1 = true`. -/
noncomputable def witnessUcfg : UnifiedConfig witnessTypes Unit Unit Unit Unit Unit Unit 1 where
  cfg :=
    { alg := witnessAlg
      pke :=
        { keyCfg := { secretDist := PMF.pure (), roundProd := fun _ _ => () }
          encSecretDist := PMF.pure ()
          encU := fun _ _ => ()
          encMask := fun _ _ => ()
          maskMsg := fun _ _ => ()
          maskMsg_bijective := fun _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩ }
      genMat := fun _ => ()
      genSecret := fun _ => ()
      encodePk := fun _ _ => ()
      encodeCt := fun _ => ()
      diversifiers := fun _ => ()
      challengeIdx := ⟨0, by decide⟩
      ivkC := ()
      epkStar := ()
      pt0 := false
      pt1 := true }
  encodePk_roundProd _ _ := rfl
  encodeCt_encrypt _ _ _ _ := rfl
  diversifiers_injective i j _ := by rw [Fin.eq_zero i, Fin.eq_zero j]

/-- Fair-coin `RandUnifiedCcaAdversary` that XORs its private coin `c : Bool` with the challenge
ciphertext bit `view.challenge.aeadCt`. -/
noncomputable def flipRandAdv : RandUnifiedCcaAdversary witnessTypes 1 where
  Coin := Bool
  fintypeCoin := inferInstance
  nonemptyCoin := inferInstance
  coinDist := uniform Bool
  adv c :=
    { run := fun view => .pure (xor c view.challenge.aeadCt)
      qRO := fun _ => 0
      qD := 0
      queryBound := fun view => CcaQueryBound.pure (xor c view.challenge.aeadCt) (fun _ => 0) 0 }
  qRO := fun _ => 0
  qD := 0
  qRO_le _ _ := le_rfl
  qD_le _ := le_rfl

/-- Evaluation of `unifiedGame0Dist` on `flipRandAdv.adv c`: returns `xor c b` deterministically. -/
theorem witness_fixed_coin_game0_eq (c b : Bool) :
    unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) b = PMF.pure (xor c b) := by
  have hpb (f : Unit → PMF Bool) : (PMF.pure ()).bind f = f () := PMF.pure_bind () f
  have hrew : ∀ (α : Type) [Fintype α] [Nonempty α] (h : α = Unit),
      uniform α = h.symm ▸ PMF.pure () := by
    rintro _ _ _ rfl
    ext x; cases x; simp [uniform_apply]
  unfold unifiedGame0Dist toGame0Comp
  simp only [queryDivSeedsFin, Bind.bind, MultiOracleComp.bind, MultiOracleComp.runRandom,
    List.dlookup, PMF.map_bind, flipRandAdv, compileCcaGame0, witnessUcfg, witnessAlg,
    Game234Config.toPublicView, Game234Config.challengePt, Game234Config.challengeEcdhSS,
    Game234Config.seededPke, MKeyPkeScheme.ofSeeded, MKeyPkeScheme.encrypt]
  dsimp only [witnessTypes]
  rw [PMF.pure_bind]
  have hcond : (if b = true then true else false) = b := by cases b <;> rfl
  simp only [hcond]
  change ((uniform Unit).bind fun matSeed =>
    (uniform Unit).bind fun z =>
    (uniform Unit).bind fun mStar =>
    (uniform Unit).bind fun a =>
    PMF.map Prod.fst
      ((MultiOracleComp.query (spec := xiphosOracleSpec witnessTypes) XiphosOracleId.H_pk ()
          fun pkhStar =>
        MultiOracleComp.query XiphosOracleId.H_FO (mStar, pkhStar) fun rStar =>
        MultiOracleComp.query XiphosOracleId.H_ct () fun cthStar =>
        MultiOracleComp.query XiphosOracleId.H_ss (mStar, cthStar) fun ssStar =>
        MultiOracleComp.query XiphosOracleId.H_KDF ((), (), ssStar) fun kStar =>
        MultiOracleComp.pure (xor c b)).runRandom [⟨⟨XiphosOracleId.H_div, (matSeed, ())⟩, a⟩])) =
    PMF.pure (xor c b)
  rw [hrew Unit rfl]
  simp only [hpb]
  change PMF.map Prod.fst
    ((uniform Unit).bind fun pkhStar =>
    (uniform Unit).bind fun rStar =>
    (uniform Unit).bind fun cthStar =>
    (uniform Unit).bind fun ssStar =>
    (uniform Unit).bind fun kStar =>
    PMF.pure (xor c b, _)) = PMF.pure (xor c b)
  rw [hrew Unit rfl]
  simp only [PMF.map_bind, hpb, PMF.pure_map]

/-- Under `flipRandAdv`, `randUnifiedGame0Dist` equals `uniform Bool` for every `b : Bool`. -/
theorem witness_rand_game0_eq_uniform (b : Bool) :
    randUnifiedGame0Dist witnessUcfg flipRandAdv b = uniform Bool := by
  unfold randUnifiedGame0Dist
  have hstep : (fun c : Bool => unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) b) =
      fun c => PMF.pure (xor c b) := funext fun c => witness_fixed_coin_game0_eq c b
  change (uniform Bool).bind (fun c => unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) b) =
    uniform Bool
  rw [hstep, show (uniform Bool).bind (fun c => PMF.pure (xor c b)) =
      (uniform Bool).map (fun c => xor c b) from rfl]
  refine uniform_map_bijective (fun c => xor c b) ?_
  cases b
  · exact ⟨fun _ _ h => by simpa using h, fun y => ⟨y, by simp⟩⟩
  · exact ⟨fun x y h => by cases x <;> cases y <;> simp_all,
      fun y => ⟨!y, by cases y <;> rfl⟩⟩

/-- **Non-vacuity witness: strict separation from every fixed coin.**
On `flipRandAdv`, the randomized game accepts with probability `2⁻¹`, whereas every fixed coin
`c : Bool` accepts with probability `0` or `1` (never `2⁻¹`). Moreover, the randomized
distinguishing gap is `0`, strictly smaller than the averaged fixed-coin gap `1`. -/
theorem witness_rand_strictly_differs_from_fixed_coins :
    (∀ b c : Bool,
      (randUnifiedGame0Dist witnessUcfg flipRandAdv b) true = (2 : ℝ≥0∞)⁻¹ ∧
      (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) b) true ≠
        (randUnifiedGame0Dist witnessUcfg flipRandAdv b) true) ∧
    pmfDist (randUnifiedGame0Dist witnessUcfg flipRandAdv false)
        (randUnifiedGame0Dist witnessUcfg flipRandAdv true) = 0 ∧
    (∑ c : Bool, flipRandAdv.coinDist c *
      pmfDist (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) false)
        (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) true)) = 1 ∧
    pmfDist (randUnifiedGame0Dist witnessUcfg flipRandAdv false)
        (randUnifiedGame0Dist witnessUcfg flipRandAdv true) <
      ∑ c : Bool, flipRandAdv.coinDist c *
        pmfDist (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) false)
          (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) true) := by
  have hrand (b : Bool) : (randUnifiedGame0Dist witnessUcfg flipRandAdv b) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [witness_rand_game0_eq_uniform b, uniform_apply]
    simp
  have hne_half (b c : Bool) :
      (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) b) true ≠ (2 : ℝ≥0∞)⁻¹ := by
    rw [witness_fixed_coin_game0_eq c b, PMF.pure_apply]
    have h0 : (0 : ℝ≥0∞) ≠ (2 : ℝ≥0∞)⁻¹ :=
      (ENNReal.inv_ne_zero.mpr (by simp)).symm
    have h1 : (1 : ℝ≥0∞) ≠ (2 : ℝ≥0∞)⁻¹ := by
      intro h
      have hmul := congrArg (fun x : ℝ≥0∞ => x * 2) h
      simp only [one_mul] at hmul
      rw [ENNReal.inv_mul_cancel (by simp) (by simp)] at hmul
      have h12 : (1 : ℝ≥0∞) = 2 := hmul.symm
      exact absurd (congrArg ENNReal.toReal h12) (by simp)
    cases c <;> cases b <;> simp [h0, h1]
  have hgap_rand :
      pmfDist (randUnifiedGame0Dist witnessUcfg flipRandAdv false)
        (randUnifiedGame0Dist witnessUcfg flipRandAdv true) = 0 := by
    rw [witness_rand_game0_eq_uniform false, witness_rand_game0_eq_uniform true, pmfDist_self]
  have hgap_avg :
      (∑ c : Bool, flipRandAdv.coinDist c *
        pmfDist (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) false)
          (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) true)) = 1 := by
    rw [Fintype.sum_bool]
    have hc (c : Bool) :
        pmfDist (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) false)
          (unifiedGame0Dist witnessUcfg (flipRandAdv.adv c) true) = 1 := by
      rw [witness_fixed_coin_game0_eq c false, witness_fixed_coin_game0_eq c true]
      cases c <;> simp [pmfDist, PMF.pure_apply]
    rw [hc true, hc false, mul_one, mul_one]
    change (uniform Bool) true + (uniform Bool) false = 1
    simp only [uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_two_add_inv_two
  exact ⟨fun b c => ⟨hrand b, (hrand b).symm ▸ hne_half b c⟩,
    hgap_rand, hgap_avg, by rw [hgap_rand, hgap_avg]; exact zero_lt_one⟩

/-- Direct instantiation of `rand_unified_rom_ind_cca2_u12_prob_le` on `(witnessUcfg,
flipRandAdv)` with trivial statistical caps `δ_DFR = γ = ε_aead = 1`. -/
theorem witness_rand_unified_rom_instantiated :
    pmfDist (randUnifiedGame0Dist witnessUcfg flipRandAdv false)
        (randUnifiedGame0Dist witnessUcfg flipRandAdv true) ≤
      (∑ c : flipRandAdv.Coin,
        flipRandAdv.coinDist c * unifiedCompTerm witnessUcfg (flipRandAdv.adv c)) +
      (∑ c : flipRandAdv.Coin,
        flipRandAdv.coinDist c *
          unifiedStatTerm witnessTypes 1 (flipRandAdv.adv c).qRO (flipRandAdv.adv c).qD 1 1 1) := by
  have hDFR : ∑' s, witnessUcfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin 1 → witnessTypes.Seed, (uniform (Fin 1 → witnessTypes.Seed)) rho *
        pkeMaxKeyDfr witnessUcfg.cfg.alg s
          (fun j => (witnessUcfg.cfg.diversifiers j, witnessUcfg.cfg.alg.derivePk s (rho j))) ≤
      1 := by
    have hle1 (s : witnessTypes.SecretVec) (rho : Fin 1 → witnessTypes.Seed) :
        pkeMaxKeyDfr witnessUcfg.cfg.alg s
          (fun j => (witnessUcfg.cfg.diversifiers j, witnessUcfg.cfg.alg.derivePk s (rho j))) ≤
          1 := by
      unfold pkeMaxKeyDfr
      exact iSup_le fun _ => iSup_le fun _ => pmf_toOuterMeasure_le_one _ _
    calc _ ≤ ∑' s, witnessUcfg.cfg.pke.keyCfg.secretDist s *
            ∑' rho : Fin 1 → witnessTypes.Seed, (uniform (Fin 1 → witnessTypes.Seed)) rho * 1 :=
          ENNReal.tsum_le_tsum fun s => mul_le_mul_right
            (ENNReal.tsum_le_tsum fun rho => mul_le_mul_right (hle1 s rho) _) _
      _ = 1 := by
          simp_rw [mul_one, (uniform (Fin 1 → witnessTypes.Seed)).tsum_coe, mul_one,
            witnessUcfg.cfg.pke.keyCfg.secretDist.tsum_coe]
  exact (rand_unified_rom_ind_cca2_u12_prob_le witnessUcfg hDFR
    (fun _ _ _ => pmf_toOuterMeasure_le_one _ _)
    (fun _ => pmf_toOuterMeasure_le_one _ _)
    flipRandAdv).1

end Xiphos.Security
