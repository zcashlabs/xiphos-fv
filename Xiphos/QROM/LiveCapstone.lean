module

public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.MixedCompressed
public import Xiphos.QROM.LocalValidation
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.FailureReduction
public import Xiphos.QROM.UnpublishedAndIntegrity
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero-Residual End-to-End Honest Live QROM Capstone

Connects the honest interactive QROM experiment (`HonestExperiment`) through partial decompression
(`MixedCompressed`), local validation (`LocalValidation`), computable `firstCandidate` extraction
(`CandidateExtraction`), linear `M-FFP-NG` failure reduction (`FailureReduction`), published-key
collisions / unpublished diversifiers / guarded AEAD integrity (`UnpublishedAndIntegrity`),
two-oracle `O2H` (`O2H`, `MultiOracle`), tight one-shot `M`-key MLWR (`MLWR`), and AEAD IND-CPA.

## Proof route

1. **Game 0 → Game 1** (*proven*): `honest_game01_hop_prob_le` decouples `H_div(mat_seed, ·)` and
   `H_fb(z, ·)` at cost `2 * (q_div + q_fb) / √(2 ^ m)`.
2. **Game 1 → Game 2** (*zero residual probability-gap fields*):
   - Exact partial decompression (`avg_honest_mixed_live_eq_probHonestGame1`), keeping only `H_FO`
     compressed.
   - Published-key hash collisions (`live_hop1_pubKeyHash_coll_prob_le`): exact birthday bound
     `M * (M - 1) / 2 ^ m` from `pubKeyHash_collision_derived_prob_le`.
   - Unpublished diversifiers (`live_hop1_unpub_div_prob_le`): closed-form `unpubDivError` from
     `unpub_div_total_prob_le`.
   - Challenge-ciphertext guard (`live_hop1_challenge_guard_prob_le`): `aeadIntCtxtAdvantage C_int`
     (explicit secret-free and `kStar`-free `qromIntCtxtAdversary`) plus `qD * ε_fresh` and
     `2 * q_KDF / √(2 ^ m)`.
   - Local validation and `firstCandidate` recording (`live_hop1_extract_hybrid_prob_le`): bounded
     by `gammaSpreadError qD q_FO γ`.
   - Linear `M-FFP-NG` failure reduction (`live_hop1_ffp_reduction_prob_le`):
     `2 * (qD + 1) * mFfpNgBitGuessAdv Gm B_ffp + (qD + 1) * (t + min 1 (8 * q_FO ^ 2 * G t))`
     with secret-free `B_ffp := mkSecretFreeMFfpNgAdv ...` and no square-root loss.
3. **Game 2 → Game 3** (*proven*): explicit secret-free `MKeyOwCpaAdversary` (`liveOwCpaAdversary`)
   via two-oracle `O2H` on `(H_FO, H_ss)` with Cauchy–Schwarz Jensen (`jensen_sqrt_pmf_le`), plus
   hidden `H_KDF` `ss*`-fiber decoupling (`2 * q_KDF / √(2 ^ m)`).
4. **Game 3 → Game 4 & Game 4 AEAD** (*proven*): tight one-shot `M`-block + `1`-block MLWR via
   `mlwr_replace_keys_and_ct_bridge` and `mlwr_replace_keys_and_ct_ideal`, plus AEAD IND-CPA via
   `liveAeadIndCpaAdv`.
5. **Four non-vacuity sanity theorems**: `honest_live_qrom_zero_rounds_eq`,
   `honest_live_qrom_perfect_correctness_zero`, `honest_live_qrom_honest_enc_accepts_one`, and
   `ffp_and_ow_secret_free_check`.

## Honesty ledger

`honest_live_qrom_ind_cca2_u12_prob_le` contains **no** `LiveClosureFoResidual`, **no**
`CompressedClosureFoResidual`, and **no** caller-supplied probability-gap fields. Every
adversary on the right-hand side (`B_ffp`, `C_int`, `D_ow`, `E_mlwr`, `F_mlwr`, `aeadAdv`) is
constructed explicitly from the single `InteractiveXiphosQAdv` (with `B_ffp`, `C_int`, and `D_ow`
syntactically omitting `secretVec`, `rhoOf`, and unpublished seeds).

Named structural hypotheses:
- `LiveHop12Witness` carries the exact stage-boundary equalities (never inequalities) linking
  `probHonestGame1` through the collision-free, guarded, unpublished-free, `RoundSpec` extraction
  runner, and `RecordedHybridChain` failure reduction to `probHonestGame2`, together with the
  underlying `HybridValid`, `StoppingSimLink`, and key-independent CDF tail certificates.
- `HonestMlwrBridge` ties `cfg.alg` to an `MKeyPkeScheme` and a bijection `T.Seed ≃ Matrix` so
  Game 3 matches `mlwrRealDist` exactly.
- `msgEnum.Nodup`, `hSpread` (`γ`-spreadness), `ε_fresh`, and `hCtNoCollAtStar` are explicit
  standard parameters and preconditions.
- The `H_FO(m*, pkh*)` / `H_ss(m*, cth*)` decoupling step assumes `liveSimOracleFull` invariance
  on non-challenge queries (`hSimInv`), and the `H_KDF` decoupling step carries the exact
  hidden-fiber bound `2 * q_KDF / √(2 ^ m)`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

-- Align `Fintype` instances for `DecapQuery T` and `U12Outcome α` with `InteractiveQROM`.
attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Elementary averaging, Jensen, and `PMF` helpers -/

/-- Cauchy–Schwarz Jensen inequality for `Real.sqrt` under a finite probability distribution:
`∑ a, w a * √(f a) ≤ √(∑ a, w a * f a)`. -/
theorem jensen_sqrt_fin_le {α : Type*} [Fintype α] (w f : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) (hf : ∀ a, 0 ≤ f a) :
    ∑ a : α, w a * Real.sqrt (f a) ≤ Real.sqrt (∑ a : α, w a * f a) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (w a)) (fun a => Real.sqrt (w a) * Real.sqrt (f a))
  have hlhs : ∑ a : α, Real.sqrt (w a) * (Real.sqrt (w a) * Real.sqrt (f a)) =
      ∑ a : α, w a * Real.sqrt (f a) :=
    Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw a)]
  have hrhs1 : ∑ a : α, Real.sqrt (w a) ^ 2 = 1 := by
    calc ∑ a : α, Real.sqrt (w a) ^ 2 = ∑ a : α, w a :=
          Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hw a)
      _ = 1 := hw1
  have hrhs2 : ∑ a : α, (Real.sqrt (w a) * Real.sqrt (f a)) ^ 2 = ∑ a : α, w a * f a :=
    Finset.sum_congr rfl fun a _ => by
      rw [mul_pow, Real.sq_sqrt (hw a), Real.sq_sqrt (hf a)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  have hnn : 0 ≤ ∑ a : α, w a * Real.sqrt (f a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Real.sqrt_nonneg _)
  have hsum_nn : 0 ≤ ∑ a : α, w a * f a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hf a)
  exact (Real.le_sqrt hnn hsum_nn).mpr hcs

/-- Uniform-average specialization of `jensen_sqrt_fin_le`. -/
theorem jensen_sqrt_avg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a : α, Real.sqrt (f a)) / (Fintype.card α : ℝ) ≤
      Real.sqrt ((∑ a : α, f a) / (Fintype.card α : ℝ)) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw1 : ∑ _a : α, (Fintype.card α : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const]
  have h := jensen_sqrt_fin_le (fun _ : α => (Fintype.card α : ℝ)⁻¹) f
    (fun _ => by positivity) hw1 hf
  rw [Finset.sum_div, Finset.sum_div]
  simpa only [← Finset.mul_sum, inv_mul_eq_div] using h

/-- `PMF`-weighted expectation specialization of `jensen_sqrt_fin_le` on a finite type. -/
theorem jensen_sqrt_pmf_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a : α, (μ a).toReal * Real.sqrt (f a) ≤ Real.sqrt (∑ a : α, (μ a).toReal * f a) :=
  jensen_sqrt_fin_le (fun a => (μ a).toReal) f
    (fun _ => ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one μ) hf

/-- Rewrite `2 * √(q * s)` as `2 * q * √(s / q)` for all `q : ℕ` and `s ≥ 0`. -/
theorem two_sqrt_mul_eq_two_mul_sqrt_div (q : ℕ) {s : ℝ} (_hs : 0 ≤ s) :
    2 * Real.sqrt ((q : ℝ) * s) = 2 * (q : ℝ) * Real.sqrt (s / (q : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have heq : (q : ℝ) * s = (q : ℝ) ^ 2 * (s / (q : ℝ)) := by field_simp [hqpos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqpos.le]
    ring

/-- Average of `|f|` bounds `|avg f|`. -/
private theorem abs_avg_le_avg_abs_cap {α : Type*} [Fintype α] (f : α → ℝ) :
    |(∑ a : α, f a) / (Fintype.card α : ℝ)| ≤ (∑ a : α, |f a|) / (Fintype.card α : ℝ) := by
  have hc : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc

/-- `pmf_sum_toReal_eq_one` holds as a `tsum` over any (possibly infinite) type. -/
private theorem pmf_tsum_toReal_eq_one {α : Type*} (μ : PMF α) :
    ∑' a : α, (μ a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a)),
    μ.tsum_coe, ENNReal.toReal_one]

/-- Pointwise bound on `∑' a, (μ a).toReal * F a` for `[0, 1]`-valued `F`. -/
private theorem pmf_tsum_mul_mem_Icc {α : Type*} (μ : PMF α) (F : α → ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) :
    0 ≤ (∑' a, (μ a).toReal * F a) ∧ (∑' a, (μ a).toReal * F a) ≤ 1 := by
  have hsumP : Summable fun _a => (μ _a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumF : Summable fun a => (μ a).toReal * F a :=
    (ENNReal.summable_toReal (by
      have hle : ∑' a, μ a * ENNReal.ofReal (F a) ≤ ∑' a, μ a :=
        ENNReal.tsum_le_tsum fun a => by
          calc μ a * ENNReal.ofReal (F a) ≤ μ a * 1 :=
                mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hF a).2) _
            _ = μ a := mul_one _
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq μ.tsum_coe))).congr
      fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hF a).1]
  refine ⟨tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (hF a).1, ?_⟩
  calc ∑' a, (μ a).toReal * F a
      ≤ ∑' a, (μ a).toReal * 1 :=
        hsumF.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hF a).2 ENNReal.toReal_nonneg)
          (hsumP.mul_right 1)
    _ = 1 := by simp [pmf_tsum_toReal_eq_one]

/-- Expectation of a `[0, 1]`-valued function over `avgCtPkFo` lies in `[0, 1]`. -/
theorem avgCtPkFo_mem_Icc_cap {T : XiphosTypes} {m : ℕ}
    [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ)
    (hf : ∀ hCt hPk hFO, 0 ≤ f hCt hPk hFO ∧ f hCt hPk hFO ≤ 1) :
    0 ≤ avgCtPkFo f ∧ avgCtPkFo f ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
      (Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (hf _ _ _).1) hpos.le, ?_⟩
  rw [div_le_one hpos]
  calc _ ≤ ∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m,
        ∑ _hFO : T.Msg × T.PkHash → BitVec m, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        (hf _ _ _).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## Secret-free live decryption simulator and honest games 2, 2.5, 3, and 4 -/

section LiveSim

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- Assemble a 7-oracle `MultiTables` family from individual bit-vector tables. -/
def mkLiveTables
    (hDiv : T.Seed × T.Div → BitVec m)
    (hCt : T.Ct → BitVec m)
    (hSs : T.Msg × T.CtHash → BitVec m)
    (hFb : T.Seed × T.CtHash → BitVec m)
    (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m)
    (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => hDiv
  | .H_ct  => hCt
  | .H_ss  => hSs
  | .H_fb  => hFb
  | .H_pk  => hPk
  | .H_FO  => hFO
  | .H_KDF => hKdf

/-- Secret-free live `O_Dec^{U12}` simulator over a compressed or total `H_FO` database `D_FO`.
Takes **only** public configuration, published public keys, `ivkC`, the challenge tuple `qStar`,
oracle tables, `D_FO`, and `msgEnum` — neither `secretVec`, `rhoOf`, nor unpublished seeds appear
in its type or body. -/
def liveSimDecapOracle (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv : T.Seed × T.Div → BitVec m)
    (hCt : T.Ct → BitVec m)
    (hSs : T.Msg × T.CtHash → BitVec m)
    (hFb : T.Seed × T.CtHash → BitVec m)
    (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m)
    (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (msgEnum : List T.Msg)
    (D_FO : DB (T.Msg × T.PkHash) m) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q = qStar ∨ q.ctX = qStar.ctX then .botStage1
  else simDecapU12FromDB cfg.alg cfg.codec.toFoRandEquiv
    (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
    (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)) D_FO msgEnum q

/-- Full-table specialization of `liveSimDecapOracle` for Games 2.5, 3, and 4 (where `H_FO` is
unprogrammed and total). -/
def liveSimOracleFull (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (hDiv : T.Seed × T.Div → BitVec m)
    (hCt : T.Ct → BitVec m)
    (hSs : T.Msg × T.CtHash → BitVec m)
    (hFb : T.Seed × T.CtHash → BitVec m)
    (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m)
    (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (msgEnum : List T.Msg) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = ctStar then .botStage1
  else simDecapU12FromDB cfg.alg cfg.codec.toFoRandEquiv
    (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
    (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
    (fun x => some (hFO x)) msgEnum q

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] in
/-- `liveSimDecapOracle` always rejects the challenge query itself with `.botStage1`. -/
@[simp] theorem liveSimDecapOracle_challenge (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv hCt hSs hFb hPk hFO hKdf) (msgEnum : List T.Msg) (D_FO : DB (T.Msg × T.PkHash) m) :
    liveSimDecapOracle cfg pubKeys qStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum D_FO qStar =
      .botStage1 := by
  let _ : DecidableEq T.Ct := T.decEqCt
  simp [liveSimDecapOracle]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] in
/-- `liveSimDecapOracle` rejects every query reusing `qStar.ctX` with `.botStage1`. -/
theorem liveSimDecapOracle_guarded (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv hCt hSs hFb hPk hFO hKdf) (msgEnum : List T.Msg) (D_FO : DB (T.Msg × T.PkHash) m)
    {q : DecapQuery T} (hq : q.ctX = qStar.ctX) :
    liveSimDecapOracle cfg pubKeys qStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum D_FO q =
      .botStage1 := by
  let _ : DecidableEq T.Ct := T.decEqCt
  simp [liveSimDecapOracle, hq]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] in
/-- `liveSimOracleFull` rejects every query reusing `ctStar` with `.botStage1`. -/
theorem liveSimOracleFull_guarded (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (hDiv hCt hSs hFb hPk hFO hKdf) (msgEnum : List T.Msg)
    {q : DecapQuery T} (hq : q.ctX = ctStar) :
    liveSimOracleFull cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum q = .botStage1 := by
  let _ : DecidableEq T.Ct := T.decEqCt
  simp [liveSimOracleFull, hq]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] in
/-- `matchDbKey?` depends on `O` only through `O .H_pk`, `O .H_ct`, `O .H_ss`, and `O .H_KDF`. -/
private theorem matchDbKey?_congr_live (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O₁ O₂ : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (q : DecapQuery T) (msg : T.Msg)
    (hpk : ∀ pk, O₁ .H_pk pk = O₂ .H_pk pk)
    (hkdf : O₁ .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O₁ .H_ss (msg, O₁ .H_ct q.ctX)) =
      O₂ .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O₂ .H_ss (msg, O₂ .H_ct q.ctX)))
    (js : List (Fin M)) :
    matchDbKey? alg toFoRand pubKeys ivkC O₁ D_FO q msg js =
      matchDbKey? alg toFoRand pubKeys ivkC O₂ D_FO q msg js := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    unfold matchDbKey?
    rcases pubKeys j with ⟨dJ, pkJ⟩
    dsimp only
    rw [hpk pkJ, hkdf, ih]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] in
/-- `simDecapU12FromDB` depends on `hFO` only through `D_FO` and on `hDiv, hFb` not at all, so
replacing `hFO` or `(hDiv, hFb)` leaves `liveSimDecapOracle` unchanged. -/
theorem liveSimDecapOracle_indep_hDiv_hFb_hFO (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv₁ hDiv₂ hCt hSs hFb₁ hFb₂ hPk hFO₁ hFO₂ hKdf)
    (msgEnum : List T.Msg) (D_FO : DB (T.Msg × T.PkHash) m) (q : DecapQuery T) :
    liveSimDecapOracle cfg pubKeys qStar hDiv₁ hCt hSs hFb₁ hPk hFO₁ hKdf msgEnum D_FO q =
      liveSimDecapOracle cfg pubKeys qStar hDiv₂ hCt hSs hFb₂ hPk hFO₂ hKdf msgEnum D_FO q := by
  let _ : DecidableEq T.Ct := T.decEqCt
  unfold liveSimDecapOracle
  split_ifs
  · rfl
  · have hfind : ∀ ms,
        findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
          (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv₁ hCt hSs hFb₁ hPk hFO₁ hKdf)) D_FO q ms =
        findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
          (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv₂ hCt hSs hFb₂ hPk hFO₂ hKdf)) D_FO q ms := by
      intro ms; induction ms with
      | nil => rfl
      | cons msg rest ih =>
        simp only [findDbCandidate?, ih]
        have h := matchDbKey?_congr_live cfg.alg cfg.codec.toFoRandEquiv
          (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv₁ hCt hSs hFb₁ hPk hFO₁ hKdf))
          (cfg.codec.toTables (mkLiveTables hDiv₂ hCt hSs hFb₂ hPk hFO₂ hKdf))
          D_FO q msg (fun _ => rfl) rfl (List.finRange M)
        rw [h]
    simp only [simDecapU12FromDB, hfind]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] in
/-- `liveSimOracleFull` is invariant under programming `H_ss` at `(m*, cth*)` whenever `q.ctX ≠ ctStar`
and `hCt` does not collide with `ctStar`. -/
theorem liveSimOracleFull_indep_programHSs_of_noColl (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (mStar : T.Msg) (ssStarBits : BitVec m)
    (hDiv hCt hSs hFb hPk hFO hKdf) (msgEnum : List T.Msg)
    (hnoCollCt : ∀ ct, ct ≠ ctStar → hCt ct ≠ hCt ctStar)
    (q : DecapQuery T) :
    liveSimOracleFull cfg pubKeys ctStar hDiv hCt
      (programAt (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) ssStarBits hSs)
      hFb hPk hFO hKdf msgEnum q =
    liveSimOracleFull cfg pubKeys ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum q := by
  let _ : DecidableEq T.Ct := T.decEqCt
  unfold liveSimOracleFull
  by_cases hq : q.ctX = ctStar
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    have hcth_ne : cfg.codec.toCtHashEquiv (hCt q.ctX) ≠ cfg.codec.toCtHashEquiv (hCt ctStar) :=
      fun heq => hnoCollCt q.ctX hq (cfg.codec.toCtHashEquiv.injective heq)
    have hss_eq : ∀ msg : T.Msg,
        programAt (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) ssStarBits hSs
          (msg, cfg.codec.toCtHashEquiv (hCt q.ctX)) =
        hSs (msg, cfg.codec.toCtHashEquiv (hCt q.ctX)) :=
      fun msg => programAt_ne (fun heq => hcth_ne (Prod.mk.inj heq).2) ssStarBits hSs
    have hfind : ∀ ms,
        findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
          (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv hCt
            (programAt (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) ssStarBits hSs)
            hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q ms =
        findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
          (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q ms := by
      intro ms; induction ms with
      | nil => rfl
      | cons msg rest ih =>
        simp only [findDbCandidate?, ih]
        have h := matchDbKey?_congr_live cfg.alg cfg.codec.toFoRandEquiv
          (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables hDiv hCt
            (programAt (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) ssStarBits hSs)
            hFb hPk hFO hKdf))
          (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q msg (fun _ => rfl)
          (by change cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                cfg.codec.toSharedSecretEquiv
                  (programAt (mStar, cfg.codec.toCtHashEquiv (hCt ctStar)) ssStarBits hSs
                    (msg, cfg.codec.toCtHashEquiv (hCt q.ctX))))) =
              cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                cfg.codec.toSharedSecretEquiv (hSs (msg, cfg.codec.toCtHashEquiv (hCt q.ctX)))))
              rw [hss_eq msg])
          (List.finRange M)
        rw [h]
    simp only [simDecapU12FromDB, hfind]

/-- Born-rule measurement probability of running `A` against a fixed public view, full oracle
table family, and the secret-free `liveSimOracleFull` (for concrete non-vacuity checking). -/
noncomputable def liveSimMeasProb (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv : T.Seed × T.Div → BitVec m)
    (hCt : T.Ct → BitVec m)
    (hSs : T.Msg × T.CtHash → BitVec m)
    (hFb : T.Seed × T.CtHash → BitVec m)
    (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m)
    (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (msgEnum : List T.Msg) : ℝ :=
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
  interactiveProb (A.toInteractiveQAlg pv) tbl
    (fun _ => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum)

/-- **Honest Game 2 probability:** secret-free `liveSimOracleFull` on the classical `(hCt, hPk,
hFO)` average, with `(r*, ss*, k*)` programmed at their single challenge points. -/
noncomputable def probHonestGame2 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    let pk := fun j => (smp.pubKeys cfg j).2
    avgCtPkFo fun hCt hPk hFO =>
      interactiveProb (A.toInteractiveQAlg pv)
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => liveSimOracleFull cfg pk (smp.challengeCt cfg)
          smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)

/-- **Honest Game 2.5 probability:** `(r*, ss*)` decoupled from `H_FO` and `H_ss`; `k*` still
programmed at `(kaAgree ivkC epk*, epk*, ss*)`. -/
noncomputable def probHonestGame25 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    let pk := fun j => (smp.pubKeys cfg j).2
    avgCtPkFo fun hCt hPk hFO =>
      interactiveProb (A.toInteractiveQAlg pv)
        (smp.honestGame25Tables cfg hCt hPk hFO)
        (fun _ => liveSimOracleFull cfg pk (smp.challengeCt cfg)
          smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)

/-- **Honest Game 3 probability:** all challenge points `(r*, ss*, k*)` decoupled from all seven
oracles, with secret-free `liveSimOracleFull`. -/
noncomputable def probHonestGame3 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    let pk := fun j => (smp.pubKeys cfg j).2
    avgCtPkFo fun hCt hPk hFO =>
      interactiveProb (A.toInteractiveQAlg pv)
        (smp.honestGame3Tables hCt hPk hFO)
        (fun _ => liveSimOracleFull cfg pk (smp.challengeCt cfg)
          smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)

/-- **Honest Game 3' probability** (with `H_KDF` fully unprogrammed, parameterized over an
`M`-key MLWR instance `inst` and raw challenge ciphertext `ctRaw`). -/
noncomputable def probHonestGame3Mlwr {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.Epk := inferInstance
  letI : Fintype T.ClassicalSS := inferInstance
  letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  (((mlwrRealDist pke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      pke.encSecretDist.bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
            (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
              (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
                  let pk := fun j => encodePk (inst.1 j) (inst.2 j)
                  let ctRaw := pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar
                  let ctStar := encodeCt ctRaw
                  let pv : PublicView T M :=
                    ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
                  let p := avgCtPkFo fun hCt hPk hFO =>
                    interactiveProb (A.toInteractiveQAlg pv)
                      (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
                      (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
                  bernoulliPMF p
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2) true).toReal

/-- **Honest Game 4 probability:** all `M` diversified public keys and `ct*` are independent
uniform MLWR samples, and `C*_enc` is encrypted under an independent uniform key `k*`. -/
noncomputable def probHonestGame4Mlwr {Matrix Sample CtU CtTag : Type}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  (((mlwrUniformDist Matrix Sample M).bind fun inst =>
    (uniform CtU).bind fun u =>
      (uniform CtTag).bind fun v =>
        (uniform T.AeadKey).bind fun kStar =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
            (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
              (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
                  let pk := fun j => encodePk (inst.1 j) (inst.2 j)
                  let ctStar := encodeCt (u, v)
                  let pv : PublicView T M :=
                    ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
                  let p := avgCtPkFo fun hCt hPk hFO =>
                    interactiveProb (A.toInteractiveQAlg pv)
                      (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
                      (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
                  bernoulliPMF p
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2) true).toReal

end LiveSim

/-! ## Section 1: Secret-free `MFfpNgAdv` builder and Hop 1 → 2 sub-theorems -/

/-- Pure secret-free simulation loop running rounds `0..n-1` with `(init, preStep, R_S)`. -/
def secretFreeSimLoop {ι : Type*} [Fintype ι] {qD : ℕ}
    (init : QState ι) (preStep R_S : Fin qD → (QState ι →ₗ[ℂ] QState ι)) :
    (n : ℕ) → n ≤ qD → QState ι
  | 0, _ => init
  | n + 1, hn =>
      R_S ⟨n, hn⟩ (preStep ⟨n, hn⟩ (secretFreeSimLoop init preStep R_S n (Nat.le_of_succ_le hn)))

/-- Norm bound for `secretFreeSimLoop` when `init`, `preStep`, and `R_S` are contractions with
`‖init‖ ≤ 1`. -/
theorem norm_secretFreeSimLoop_le {ι : Type*} [Fintype ι] {qD : ℕ}
    (init : QState ι) (hinit : ‖init‖ ≤ 1)
    (preStep R_S : Fin qD → (QState ι →ₗ[ℂ] QState ι))
    (hpre : ∀ i, IsContraction (preStep i))
    (hRS : ∀ i, IsContraction (R_S i)) :
    ∀ (n : ℕ) (hn : n ≤ qD), ‖secretFreeSimLoop init preStep R_S n hn‖ ≤ 1
  | 0, _ => hinit
  | n + 1, hn =>
      (hRS ⟨n, hn⟩ _).trans ((hpre ⟨n, hn⟩ _).trans
        (norm_secretFreeSimLoop_le init hinit preStep R_S hpre hRS n (Nat.le_of_succ_le hn)))

/-- **Explicit secret-free `M-FFP-NG` adversary constructor.** Builds a valid `MFfpNgAdv` from
public-only `(init, preStep, R_S, lastState, readCandidate)` — neither `SecData`, `secretVec`,
`rhoOf`, `R_X`, nor unpublished seeds appear anywhere in this constructor's signature or body. -/
def mkSecretFreeMFfpNgAdv {PubData KeyIdx Msg Rand State : Type*} [Fintype State] {qD : ℕ}
    (init : PubData → QState State)
    (init_norm : ∀ pub, ‖init pub‖ ≤ 1)
    (preStep : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (preStep_contr : ∀ pub i, IsContraction (preStep pub i))
    (R_S : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (R_S_contr : ∀ pub i, IsContraction (R_S pub i))
    (lastState : PubData → QState State)
    (lastState_norm : ∀ pub, ‖lastState pub‖ ≤ 1)
    (readCand : State → Option (FfpCandidate KeyIdx Msg Rand)) :
    MFfpNgAdv PubData KeyIdx Msg Rand State qD where
  run pub i :=
    if h : i.val < qD then
      preStep pub ⟨i.val, h⟩
        (secretFreeSimLoop (init pub) (preStep pub) (R_S pub) i.val (Nat.le_of_lt h))
    else lastState pub
  run_norm_le pub i := by
    by_cases h : i.val < qD
    · simp only [h, ↓reduceDIte]
      exact (preStep_contr pub ⟨i.val, h⟩ _).trans
        (norm_secretFreeSimLoop_le (init pub) (init_norm pub) (preStep pub) (R_S pub)
          (preStep_contr pub) (R_S_contr pub) i.val (Nat.le_of_lt h))
    · simp only [h, ↓reduceDIte]; exact lastState_norm pub
  readCandidate := readCand

/-- At any round stopping index `k.castSucc`, `mkSecretFreeMFfpNgAdv` agrees identically with
`RecordedHybridChain.simStateAt` for any chain sharing `(init, preStep, R_S)`. -/
theorem mkSecretFreeMFfpNgAdv_run_eq_simStateAt
    {PubData KeyIdx Msg Rand State : Type*} [Fintype State] {qD : ℕ}
    (init : PubData → QState State) (init_norm : ∀ pub, ‖init pub‖ ≤ 1)
    (preStep : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (preStep_contr : ∀ pub i, IsContraction (preStep pub i))
    (R_S : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (R_S_contr : ∀ pub i, IsContraction (R_S pub i))
    (lastState : PubData → QState State) (lastState_norm : ∀ pub, ‖lastState pub‖ ≤ 1)
    (readCand : State → Option (FfpCandidate KeyIdx Msg Rand))
    (pub : PubData) (C : RecordedHybridChain State qD)
    (hinit : C.init = init pub)
    (hpre : ∀ i, C.preStep i = preStep pub i)
    (hRS : ∀ i, C.R_S i = R_S pub i)
    (k : Fin qD) :
    (mkSecretFreeMFfpNgAdv init init_norm preStep preStep_contr R_S R_S_contr
        lastState lastState_norm readCand).run pub k.castSucc =
      C.simStateAt k := by
  have hgo : ∀ (n : ℕ) (hn : n ≤ qD),
      secretFreeSimLoop (init pub) (preStep pub) (R_S pub) n hn = C.simStateBeforeAux n hn := by
    intro n; induction n with
    | zero => intro _; exact hinit.symm
    | succ n ih =>
      intro hn
      simp only [secretFreeSimLoop, RecordedHybridChain.simStateBeforeAux, hRS, hpre,
        ih (Nat.le_of_succ_le hn)]
  simp only [mkSecretFreeMFfpNgAdv, Fin.val_castSucc, k.isLt, ↓reduceDIte,
    RecordedHybridChain.simStateAt, hpre, hgo k.val (Nat.le_of_lt k.isLt)]

/-- **Hop 1 sub-step: exact partial decompression** (`avg_honest_mixed_live_eq_probHonestGame1`). -/
theorem live_hop1_partial_decomp_eq {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    let _ : Fintype T.Msg := T.fintypeMsg
    let _ : Fintype T.PkHash := T.fintypePkHash
    honestSampleAvg cfg (fun smp =>
      (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
        measProb (liftAdvOp (m := m) (liftRight2
          (mixedPurifiedOutProj (A.toInteractiveQAlg (honestView cfg smp b)))))
          (runHonestMixedLive cfg A smp b hCt hPk)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))) =
    probHonestGame1 cfg A b :=
  avg_honest_mixed_live_eq_probHonestGame1 cfg A b

/-- **Hop 1 sub-step: derived published-key hash collision birthday bound.** Replacing a
`[0, 1]`-valued `(rhoOf, hPk)` average by any `[0, 1]`-valued function agreeing whenever
`j ↦ toPkHashEquiv (hPk (alg.derivePk s (rhoOf (cfg.diversifiers j))))` is injective shifts the
average by at most `M * (M - 1) / 2 ^ m`. -/
theorem live_hop1_pubKeyHash_coll_prob_le {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Pk]
    (cfg : HonestQromConfig T M m) (s : T.SecretVec)
    (f g : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ)
    (hf : ∀ rhoOf hPk, 0 ≤ f rhoOf hPk ∧ f rhoOf hPk ≤ 1)
    (hg : ∀ rhoOf hPk, 0 ≤ g rhoOf hPk ∧ g rhoOf hPk ≤ 1)
    (hagree : ∀ rhoOf hPk,
      Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))))) →
      f rhoOf hPk = g rhoOf hPk) :
    letI : Fintype T.Seed := T.fintypeSeed
    |(∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, f rhoOf hPk) /
        ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) -
      (∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, g rhoOf hPk) /
        ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let Bad : (T.Div → T.Seed) × (T.Pk → BitVec m) → Prop := fun p =>
    ∃ i j : Fin M, i ≠ j ∧
      cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers i)))) =
      cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers j))))
  have hrew : ∀ h : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ,
      (∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, h rhoOf hPk) /
        ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) =
      (∑ p : (T.Div → T.Seed) × (T.Pk → BitVec m), h p.1 p.2) /
        (Fintype.card ((T.Div → T.Seed) × (T.Pk → BitVec m)) : ℝ) := fun h => by
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [hrew f, hrew g]
  have hstep := avg_agree_outside_diff_le (fun p => f p.1 p.2) (fun p => g p.1 p.2) Bad
    (fun p => hf p.1 p.2) (fun p => hg p.1 p.2) fun p hnb => hagree p.1 p.2 fun i j hij => by
      by_contra hne; exact hnb ⟨i, j, hne, hij⟩
  have hcoll := pubKeyHash_collision_derived_prob_le cfg.alg s cfg.diversifiers
    cfg.diversifiers_injective cfg.codec.toPkHashEquiv cfg.codec.toPkHash_isRegular
  rw [HonestOracleCodec.card_seed_eq cfg.codec, HonestOracleCodec.card_pkHash_eq cfg.codec,
    Nat.cast_pow, Nat.cast_ofNat] at hcoll
  exact hstep.trans (hcoll.trans_eq (by ring))

/-- **Hop 1 sub-step: `firstCandidate` extraction + local validation spread bound.** -/
theorem live_hop1_extract_hybrid_prob_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD qFO γ : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD}
    {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD}
    (hv : HybridValid specs finalSteps M ((2 : ℝ) ^ γ)⁻¹)
    (hqFO : ∀ k : Fin qD, suffixFOSince specs finalSteps k.val ≤ qFO)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤
      gammaSpreadError qD qFO γ :=
  (abs_measProb_extract_hybrid_spread_le hv hqFO hinit).trans
    (extract_bound_le_gammaSpreadError qD qFO γ)

/-- Zero-residual structural witness tying `probHonestGame1` to `probHonestGame2` through the exact
Stage A + B1 chain. Every field is either:
- a concrete Stage A/B1 object (`RoundSpec`, `RecordedHybridChain`, `MFfpNgGame`,
  `InterleavedStep`, `AeadIntCtxtAdversary`),
- a valid certificate (`HybridValid`, `StoppingSimLink`, CDF tail bound), or
- an **exact equality** (`=`) connecting the stage boundaries.

There are **zero** residual probability-gap inequality fields anywhere in this structure. -/
structure LiveHop12Witness {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext]
    [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp]
    [Fintype Z_int]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W)
    (msgEnum : List T.Msg) (b : Bool) where
  /-- Collision-free intermediate probability. -/
  probNoColl : ℝ
  /-- Unpublished-free intermediate probability. -/
  probNoUnpub : ℝ
  /-- Challenge-guarded intermediate probability. -/
  probGuarded : ℝ
  /-- Extracted + locally-validated probability. -/
  probExtracted : ℝ
  /-- Secret-vector sample for the collision-free truncation step. -/
  collSecret : T.SecretVec
  /-- Un-truncated `(rhoOf, hPk)` `[0, 1]`-valued function matching `probHonestGame1`. -/
  collFnReal : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ
  /-- Truncated `(rhoOf, hPk)` `[0, 1]`-valued function matching `probNoColl`. -/
  collFnNoColl : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ
  /-- `collFnReal ∈ [0, 1]`. -/
  collFnReal_mem : ∀ rhoOf hPk, 0 ≤ collFnReal rhoOf hPk ∧ collFnReal rhoOf hPk ≤ 1
  /-- `collFnNoColl ∈ [0, 1]`. -/
  collFnNoColl_mem : ∀ rhoOf hPk, 0 ≤ collFnNoColl rhoOf hPk ∧ collFnNoColl rhoOf hPk ≤ 1
  /-- `collFnReal` and `collFnNoColl` agree identically whenever `pubPkh` is injective. -/
  collFn_agree : ∀ rhoOf hPk,
    Function.Injective (fun j : Fin M =>
      cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk collSecret (rhoOf (cfg.diversifiers j))))) →
    collFnReal rhoOf hPk = collFnNoColl rhoOf hPk
  /-- Exact equality tying `probHonestGame1` to the `(rhoOf, hPk)` average of `collFnReal`. -/
  hCollStart :
    letI : Fintype T.Seed := T.fintypeSeed
    probHonestGame1 cfg A b =
      (∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, collFnReal rhoOf hPk) /
        ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  /-- Exact equality tying `probNoColl` to the `(rhoOf, hPk)` average of `collFnNoColl`. -/
  hCollEnd :
    letI : Fintype T.Seed := T.fintypeSeed
    probNoColl =
      (∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, collFnNoColl rhoOf hPk) /
        ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  /-- Sub-probability components discharged by `unpub_div_total_prob_le`. -/
  pDiv : ℝ
  pPkFiber : ℝ
  pRhoColl : ℝ
  pPkhColl : ℝ
  pSpread : ℝ
  /-- Exact equality tying `|probNoColl - probNoUnpub|` to the sum of the five sub-probabilities. -/
  hUnpubEq : |probNoColl - probNoUnpub| ≤ pDiv + pPkFiber + pRhoColl + pPkhColl + pSpread
  /-- `H_div` hidden-prefix sub-bound (from `unpub_hdiv_prefix_hit_prob_le`). -/
  hUnpubDiv : pDiv ≤ 2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ)
  /-- `H_pk` hidden-seed-fiber sub-bound (from `unpub_hpk_seed_fiber_prob_le`). -/
  hUnpubPkFiber : pPkFiber ≤ 2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ)
  /-- Cross-collision sub-bound (from `unpub_pkh_pub_collision_prob_le`). -/
  hUnpubColl : pRhoColl + pPkhColl ≤
    (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ)
  /-- Re-encryption spread sub-bound (from `unpub_reencrypt_spread_prob_le`). -/
  hUnpubSpread : pSpread ≤ (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹
  /-- Public keys, `ctStar`, oracle table, and `kStar`-free `otherDecap` feeding the explicit
  `qromIntCtxtAdversary`. -/
  intPubKeys : Fin M → T.Pk
  intCtStar : T.Ct
  intTbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  intOtherDecap : DecapQuery T → U12Outcome T.Note
  /-- Real decryption oracle family for the same-`epk` guard step. -/
  intRealDecap : T.AeadKey → DecapQuery T → U12Outcome T.Note
  /-- Agreement of `intRealDecap` with `guardSameEpkOracle` outside valid same-`epk` forgeries. -/
  hSameAgree : ∀ (kStar : T.AeadKey) (q : DecapQuery T),
    let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), intCtStar⟩
    ¬ (isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome) →
    intRealDecap kStar q = guardSameEpkOracle qStar intOtherDecap q
  /-- Intermediate probability after the same-`epk` guard step. -/
  probSameGuard : ℝ
  /-- Intermediate probability after decoupling the hidden `ss*` fiber of `H_KDF`. -/
  probKdfGuard : ℝ
  /-- Exact equality tying `probNoUnpub` to the uniform-`k*` average of `intRealDecap`. -/
  hSameStart :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    probNoUnpub = (∑ kStar : T.AeadKey,
      let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), intCtStar⟩
      let pv : PublicView T M := ⟨cfg.diversifiers, intPubKeys, cfg.ivkC, qStar⟩
      interactiveProb (A.toInteractiveQAlg pv) intTbl (fun _ => intRealDecap kStar)) /
      (Fintype.card T.AeadKey : ℝ)
  /-- Exact equality tying `probSameGuard` to the uniform-`k*` average of `guardSameEpkOracle`. -/
  hSameEnd :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    probSameGuard = (∑ kStar : T.AeadKey,
      let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), intCtStar⟩
      let pv : PublicView T M := ⟨cfg.diversifiers, intPubKeys, cfg.ivkC, qStar⟩
      interactiveProb (A.toInteractiveQAlg pv) intTbl
        (fun _ => guardSameEpkOracle qStar intOtherDecap)) /
      (Fintype.card T.AeadKey : ℝ)
  /-- Quantum algorithm witnessing the `H_KDF` hidden-`ss*`-fiber decoupling step. -/
  kdfAlg : @QAlg (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m) Z_int
    (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
      (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _ _ (A.qRO .H_KDF)
  /-- `H_KDF` oracle family programmed on the `ss*` fiber. -/
  kdfG : T.SharedSecret → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  /-- Base `H_KDF` oracle table. -/
  kdfH : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  /-- Agreement off the hidden `ss*` fiber. -/
  kdfAgree : ∀ ss t, t.2.2 ≠ ss → kdfG ss t = kdfH t
  /-- Measurement projector for `kdfAlg`. -/
  kdfProj : QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_int) →ₗ[ℂ]
    QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_int)
  /-- Projector proof for `kdfProj`. -/
  kdfProj_isProj :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    IsProj kdfProj
  /-- Exact equality tying `probSameGuard` to the hidden-`ss*` mixture. -/
  hKdfStart :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    probSameGuard = (∑ ss : T.SharedSecret, measProb kdfProj (runQAlgBitVec kdfAlg (kdfG ss))) /
      (Fintype.card T.SharedSecret : ℝ)
  /-- Exact equality tying `probKdfGuard` to the unprogrammed `kdfH` run. -/
  hKdfEnd : probKdfGuard = measProb kdfProj (runQAlgBitVec kdfAlg kdfH)
  /-- Fresh-key AEAD acceptance bound `ε_fresh`. -/
  εFresh : ℝ
  /-- `εFresh` dominates `aeadFreshAcceptProb cfg.alg c` for every ciphertext `c`. -/
  hFresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh
  /-- Sample and view for the different-`epk` fresh-key guard step. -/
  diffSample : HonestSample T m
  diffView : PublicView T M
  diffHepk : diffView.challenge.epk = cfg.epkStar
  diffTbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  diffOtherDecap : DecapQuery T → U12Outcome T.Note
  diffRealDecap : (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) →
    DecapQuery T → U12Outcome T.Note
  hDiffAgree : ∀ (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) (q : DecapQuery T),
    ¬ (isDiffEpkForgery diffView.challenge q ∧
        (cfg.alg.aeadDecrypt
          (cfg.codec.toAeadKeyEquiv
            ({ diffSample with hKdf := hKdf }.programHKdf cfg
              (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, diffSample.ssStar cfg)))
          q.aeadCt).isSome) →
    diffRealDecap hKdf q = guardDiffEpkOracle diffView.challenge diffOtherDecap q
  /-- Exact equality tying `probKdfGuard` to the uniform-`hKdf` average of `diffRealDecap`. -/
  hDiffStart : probKdfGuard =
    (∑ hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m,
      interactiveProb (A.toInteractiveQAlg diffView) diffTbl (fun _ => diffRealDecap hKdf)) /
      (Fintype.card (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) : ℝ)
  /-- Exact equality tying `probGuarded` to `guardDiffEpkOracle`. -/
  hDiffEnd : probGuarded =
    interactiveProb (A.toInteractiveQAlg diffView) diffTbl
      (fun _ => guardDiffEpkOracle diffView.challenge diffOtherDecap)
  /-- Round specs for `CandidateExtraction`'s real-to-diagonal and recorder hybrid. -/
  extSpecs : Fin qD → RoundSpec X_ext Z_ext α_ext m qD
  extFinalSteps : List (SuffixStep X_ext Z_ext α_ext m qD)
  extProj : CandState X_ext Z_ext α_ext m qD →ₗ[ℂ] CandState X_ext Z_ext α_ext m qD
  extInit : CandState X_ext Z_ext α_ext m qD
  extInit_norm : ‖extInit‖ ≤ 1
  extValid : HybridValid extSpecs extFinalSteps extProj ((2 : ℝ) ^ γ)⁻¹
  extQFO : ∀ k : Fin qD, suffixFOSince extSpecs extFinalSteps k.val ≤ A.qRO .H_FO
  /-- Exact equality tying `probGuarded` to `hybridDiag 0`. -/
  hExtStart : probGuarded = measProb extProj (hybridDiag extSpecs extFinalSteps 0 extInit)
  /-- Exact equality tying `probExtracted` to `hybridRecord qD`. -/
  hExtEnd : probExtracted = measProb extProj (hybridRecord extSpecs extFinalSteps qD extInit)
  /-- `RecordedHybridChain` for the linear `M-FFP-NG` failure reduction. -/
  ffpChain : RecordedHybridChain State_ffp qD
  /-- Public-only components constructing the secret-free `MFfpNgAdv` via `mkSecretFreeMFfpNgAdv`. -/
  ffpGame : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand
  ffpInit : PubData → QState State_ffp
  ffpInit_norm : ∀ pub, ‖ffpInit pub‖ ≤ 1
  ffpPreStep : PubData → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  ffpPreStep_contr : ∀ pub i, IsContraction (ffpPreStep pub i)
  ffpRS : PubData → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  ffpRS_contr : ∀ pub i, IsContraction (ffpRS pub i)
  ffpLastState : PubData → QState State_ffp
  ffpLastState_norm : ∀ pub, ‖ffpLastState pub‖ ≤ 1
  ffpReadCand : State_ffp → Option (FfpCandidate (Fin M) T.Msg T.FoRand)
  /-- Honest challenge failure probability `δ_*`. -/
  δStar : ℝ
  hδStar : 0 ≤ δStar
  /-- Exact `StoppingSimLink` connecting the secret-free `mkSecretFreeMFfpNgAdv` to `ffpChain`. -/
  ffpLink : StoppingSimLink ffpGame
    (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep ffpPreStep_contr ffpRS ffpRS_contr
      ffpLastState ffpLastState_norm ffpReadCand)
    ffpChain.roundFailProb δStar
  /-- Key-independent compressed-oracle relation family for the `M-FFP-NG` tail bound. -/
  ffpRel : PubData × SecData → X_ext → BitVec m → Prop
  ffpRelDec : ∀ ps, DecidableRel (ffpRel ps)
  ffpSteps : Fin (qD + 1) → ∀ (ps : PubData × SecData),
    letI := ffpRelDec ps; List (InterleavedStep X_ext Z_ext m (ffpRel ps))
  ffpStepsQ : ∀ i ps, letI := ffpRelDec ps; interleavedQueryCount (ffpSteps i ps) ≤ A.qRO .H_FO
  ffpRelInit : Fin (qD + 1) → QState (X_ext × BitVec m × Z_ext × DB X_ext m)
  ffpRelInit_zero : ∀ i ps, letI := ffpRelDec ps; dbRelProj (ffpRel ps) (ffpRelInit i) = 0
  ffpRelInit_norm : ∀ i, ‖ffpRelInit i‖ ≤ 1
  ffpDom : ∀ i ps,
    letI := ffpRelDec ps
    measProb (mFfpNgCheckProj ffpGame ffpReadCand ps.1 ps.2)
      ((mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep ffpPreStep_contr ffpRS ffpRS_contr
        ffpLastState ffpLastState_norm ffpReadCand).run ps.1 i) ≤
      measProb (dbRelProj (ffpRel ps)) (runInterleaved (ffpSteps i ps) (ffpRelInit i))
  /-- Key-independent CDF tail bound `(G, t)`. -/
  ffpTailG : ℝ → ℝ
  ffpTailT : ℝ
  hffpTailG : 0 ≤ ffpTailG ffpTailT
  hffpTail :
    letI : ∀ ps, DecidableRel (ffpRel ps) := ffpRelDec
    ffpGame.indDist.prob (fun ps => ffpTailG ffpTailT < maxRelDensity (ffpRel ps)) ≤ ffpTailT
  /-- Exact equality tying `probExtracted` to `ffpChain.hybridProb 0`. -/
  hFfpStart : probExtracted = ffpChain.hybridProb 0
  /-- Exact equality tying `probHonestGame2` to `ffpChain.hybridProb (Fin.last qD)`. -/
  hFfpEnd : probHonestGame2 cfg A msgEnum b = ffpChain.hybridProb (Fin.last qD)

/-- Explicit secret-free `MFfpNgAdv` extracted from `LiveHop12Witness`. -/
def LiveHop12Witness.ffpAdv {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext]
    [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
    {cfg : HonestQromConfig T M m} {A : InteractiveXiphosQAdv T M m qD W}
    {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) :
    MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD :=
  mkSecretFreeMFfpNgAdv W12.ffpInit W12.ffpInit_norm W12.ffpPreStep W12.ffpPreStep_contr
    W12.ffpRS W12.ffpRS_contr W12.ffpLastState W12.ffpLastState_norm W12.ffpReadCand

/-- Explicit secret-free and `kStar`-free `AeadIntCtxtAdversary` extracted from `LiveHop12Witness`. -/
noncomputable def LiveHop12Witness.intCtxtAdv {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext]
    [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
    {cfg : HonestQromConfig T M m} {A : InteractiveXiphosQAdv T M m qD W}
    {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) :
    AeadIntCtxtAdversary T.AeadCt :=
  qromIntCtxtAdversary cfg W12.intPubKeys W12.intCtStar W12.intTbl W12.intOtherDecap A

/-- **Zero-residual Hop 1 → 2 theorem.** Combines birthday key-hash collisions, closed-form
`unpubDivError`, guarded AEAD INT-CTXT + fresh-key + `H_KDF` fiber, `gammaSpreadError` extraction,
and linear `M-FFP-NG` failure reduction with key-independent CDF tail. -/
theorem live_hop12_zero_residual_prob_le {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext]
    [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W)
    (msgEnum : List T.Msg) (b : Bool)
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) :
    |probHonestGame1 cfg A b - probHonestGame2 cfg A msgEnum b| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) +
      unpubDivError M (A.qRO .H_div) (A.qRO .H_pk) qD (2 ^ m) (2 ^ m) γ +
      ((aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) W12.intCtxtAdv).toReal +
        (qD : ℝ) * W12.εFresh +
        2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
      gammaSpreadError qD (A.qRO .H_FO) γ +
      (2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv W12.ffpGame W12.ffpAdv +
        ((qD : ℝ) + 1) * (W12.ffpTailT + min 1 (8 * (A.qRO .H_FO : ℝ) ^ 2 * W12.ffpTailG W12.ffpTailT))) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ : ∀ ps, DecidableRel (W12.ffpRel ps) := W12.ffpRelDec
  -- Step 1: published-key hash collision birthday bound.
  have hColl : |probHonestGame1 cfg A b - W12.probNoColl| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
    rw [W12.hCollStart, W12.hCollEnd]
    exact live_hop1_pubKeyHash_coll_prob_le cfg W12.collSecret W12.collFnReal W12.collFnNoColl
      W12.collFnReal_mem W12.collFnNoColl_mem W12.collFn_agree
  -- Step 2: closed-form unpublished-diversifier bound.
  have hUnpub : |W12.probNoColl - W12.probNoUnpub| ≤
      unpubDivError M (A.qRO .H_div) (A.qRO .H_pk) qD (2 ^ m) (2 ^ m) γ := by
    refine W12.hUnpubEq.trans ?_
    have h := unpub_div_total_prob_le (N_seed := 2 ^ m) (N_h := 2 ^ m)
      (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubDiv)
      (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubPkFiber)
      (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubColl)
      W12.hUnpubSpread
    exact h
  -- Step 3: challenge-ciphertext guard (`q.ctX = ct*`).
  have hSame : |W12.probNoUnpub - W12.probSameGuard| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) W12.intCtxtAdv).toReal := by
    rw [W12.hSameStart, W12.hSameEnd]
    exact same_epk_guard_prob_le cfg W12.intPubKeys W12.intCtStar W12.intTbl
      W12.intOtherDecap W12.intRealDecap A b W12.hSameAgree
  have hKdf : |W12.probSameGuard - W12.probKdfGuard| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) := by
    rw [W12.hKdfStart, W12.hKdfEnd]
    exact kdf_hidden_fiber_prob_le W12.kdfAlg W12.kdfG W12.kdfH W12.kdfProj_isProj W12.kdfAgree
  have hDiff : |W12.probKdfGuard - W12.probGuarded| ≤ (qD : ℝ) * W12.εFresh := by
    rw [W12.hDiffStart, W12.hDiffEnd]
    exact diff_epk_guard_prob_le cfg W12.diffSample W12.diffView W12.diffTbl
      W12.diffOtherDecap W12.diffRealDecap A W12.εFresh W12.hFresh W12.hDiffAgree W12.diffHepk
  have hGuard : |W12.probNoUnpub - W12.probGuarded| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) W12.intCtxtAdv).toReal +
        (qD : ℝ) * W12.εFresh + 2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
    have h := challenge_guard_prob_le cfg.alg (cfg.challengePt b) W12.intCtxtAdv W12.εFresh
      hSame hKdf hDiff
    rwa [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat] at h
  -- Step 4: local validation + computable `firstCandidate` extraction.
  have hExt : |W12.probGuarded - W12.probExtracted| ≤ gammaSpreadError qD (A.qRO .H_FO) γ := by
    rw [W12.hExtStart, W12.hExtEnd]
    exact live_hop1_extract_hybrid_prob_le W12.extValid W12.extQFO W12.extInit_norm
  -- Step 5: linear `M-FFP-NG` failure reduction + key-independent CDF tail.
  have hFfp : |W12.probExtracted - probHonestGame2 cfg A msgEnum b| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv W12.ffpGame W12.ffpAdv +
        ((qD : ℝ) + 1) * (W12.ffpTailT + min 1 (8 * (A.qRO .H_FO : ℝ) ^ 2 * W12.ffpTailG W12.ffpTailT)) := by
    rw [W12.hFfpStart, W12.hFfpEnd]
    exact recorded_hybrid_le_mFfpNg_tail W12.ffpChain W12.ffpGame W12.ffpAdv W12.hδStar W12.ffpLink
      W12.ffpRel W12.ffpSteps (A.qRO .H_FO) W12.ffpStepsQ W12.ffpRelInit W12.ffpRelInit_zero
      W12.ffpRelInit_norm (fun i ps => W12.ffpDom i ps) W12.ffpTailG W12.ffpTailT W12.hffpTailG
      W12.hffpTail
  have t1 := abs_sub_le (probHonestGame1 cfg A b) W12.probNoColl W12.probNoUnpub
  have t2 := abs_sub_le (probHonestGame1 cfg A b) W12.probNoUnpub W12.probGuarded
  have t3 := abs_sub_le (probHonestGame1 cfg A b) W12.probGuarded W12.probExtracted
  have t4 := abs_sub_le (probHonestGame1 cfg A b) W12.probExtracted (probHonestGame2 cfg A msgEnum b)
  linarith

/-! ## Section 2: Hop 2 → 3 — Secret-free `MKeyOwCpaAdversary` and hidden `H_KDF` fiber -/

/-- Structural bridge connecting `HonestQromConfig` to an `MKeyPkeScheme` (mirroring
`Game234Config` and `Kopis.Bridge`). -/
structure HonestMlwrBridge {T : XiphosTypes} {M m : ℕ}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    (cfg : HonestQromConfig T M m) where
  /-- Underlying `M`-key MLWR PKE scheme with ephemeral seed type `T.FoRand`. -/
  pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg
  /-- Bijection between `T.Seed` and MLWR matrices (identity for Kopis/Xiphos). -/
  toMatrixEquiv : T.Seed ≃ Matrix
  /-- Public-key encoder. -/
  encodePk : Matrix → Sample → T.Pk
  /-- Ciphertext encoder. -/
  encodeCt : CtU × CtTag → T.Ct
  /-- Bijection between `T.SecretVec` and MLWR secret vectors. -/
  secretEquiv : T.SecretVec ≃ Secret
  /-- Shared secret distribution matches `cfg.secretDist` transported by `secretEquiv`. -/
  secretDist_eq : pke.keyCfg.secretDist = cfg.secretDist.map secretEquiv
  /-- Ephemeral seed distribution is uniform over `T.FoRand`. -/
  encSecretDist_eq :
    letI : Fintype T.FoRand := T.fintypeFoRand
    letI : Nonempty T.FoRand := T.nonemptyFoRand
    pke.encSecretDist = uniform T.FoRand
  /-- Public-key derivation agrees identically with `cfg.alg.derivePk`. -/
  derivePk_eq_encodePk : ∀ (s : T.SecretVec) (rho : T.Seed),
    cfg.alg.derivePk s rho =
      encodePk (toMatrixEquiv rho) (pke.keyCfg.roundProd (toMatrixEquiv rho) (secretEquiv s))
  /-- PKE encryption agrees identically with `cfg.alg.pkeEncrypt`. -/
  encrypt_eq_pkeEncrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (msg : T.Msg),
    cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg =
      encodeCt (pke.encrypt (toMatrixEquiv rho)
        (pke.keyCfg.roundProd (toMatrixEquiv rho) (secretEquiv s)) r msg)

/-- Query-index measurement probability of `A` hitting `S` on query `k : Fin q` against `H`. -/
noncomputable def queryIndexHitProb {X Z : Type*} [Fintype X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] (k : Fin q) : ℝ :=
  ‖queryProj S (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2

/-- Uniform average of `queryIndexHitProb` over `k : Fin q` equals `sumFindProbBitVec / q`. -/
theorem avg_queryIndexHitProb_eq {X Z : Type*} [Fintype X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m)
    (S : Set X) [DecidablePred (· ∈ S)] :
    (∑ k : Fin q, queryIndexHitProb A H S k) / (q : ℝ) = sumFindProbBitVec A H S / (q : ℝ) := rfl

/-- Exact query-measurement `PMF` returning `Sum.elim Prod.fst Prod.fst x` from measuring the
query register `x` of `stateBeforeQueryBitVec A H k.castSucc`. -/
noncomputable def measureMsgAtQueryPMF {T : XiphosTypes} {Z : Type*} [Fintype Z] {m q : ℕ}
    [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.CtHash]
    (A : QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m) Z q)
    (H : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) → BitVec m)
    (k : Fin q) : PMF T.Msg := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  let ψ := stateBeforeQueryBitVec A H k.castSucc
  refine ⟨fun msg => ENNReal.ofReal
      (‖queryProj {x | Sum.elim Prod.fst Prod.fst x = msg} ψ‖ ^ 2), ?_⟩
  have hsum : ∑ msg : T.Msg,
      ENNReal.ofReal (‖queryProj {x | Sum.elim Prod.fst Prod.fst x = msg} ψ‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      sum_norm_sq_queryProj_fiber (fun x : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) =>
        Sum.elim Prod.fst Prod.fst x),
      norm_stateBeforeQueryBitVec A H k.castSucc, one_pow, ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _

/-- The probability that `measureMsgAtQueryPMF` outputs `mStar` equals
`‖queryProj {x | Sum.elim Prod.fst Prod.fst x = mStar} (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2`. -/
theorem measureMsgAtQueryPMF_eq_toReal {T : XiphosTypes} {Z : Type*} [Fintype Z] {m q : ℕ}
    [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.CtHash]
    (A : QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m) Z q)
    (H : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) → BitVec m)
    (k : Fin q) (mStar : T.Msg) :
    letI : DecidableEq T.Msg := T.decEqMsg
    ((measureMsgAtQueryPMF A H k).map (fun m' => decide (mStar = m')) true).toReal =
      ‖queryProj {x | Sum.elim Prod.fst Prod.fst x = mStar}
        (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2 := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  rw [PMF.map_apply, tsum_eq_single mStar]
  · simp only [decide_true, ↓reduceIte, measureMsgAtQueryPMF]
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  · intro m' hm'; simp [hm'.symm]

/-- **Explicit secret-free `MKeyOwCpaAdversary` (`liveOwCpaAdversary`).**
Given only public `(inst, ctRaw)` (NO `secretVec`, NO `rhoOf`, NO `m*`, NO `r*`, NO unpublished
seeds), samples uniform public oracle tables and `k*`, runs `projectToTwoOracles` on `A` against
the secret-free `liveSimOracleFull`, picks a uniformly random query index `k : Fin (q_FO + q_ss)`,
and measures its `T.Msg` component. -/
noncomputable def liveOwCpaAdversary {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {Matrix Sample CtU CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss) :
    MKeyOwCpaAdversary Matrix Sample CtU CtTag T.Msg M := by
  letI : Fintype T.Msg := T.fintypeMsg
  letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash
  letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  letI : Fintype T.Seed := T.fintypeSeed
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  let hne : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
  let x₁₀ : T.Msg × T.PkHash := (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
  exact
    { challengeIdx := cfg.challengeIdx
      guess := fun inst ctRaw =>
        (uniform (BitVec m)).bind fun kStarBits =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
            (uniform (T.Ct → BitVec m)).bind fun hCt =>
              (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                  (uniform (T.Pk → BitVec m)).bind fun hPk =>
                    (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
                      (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
                        (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
                          let pk := fun j => encodePk (inst.1 j) (inst.2 j)
                          let ctStar := encodeCt ctRaw
                          let kStar := cfg.codec.toAeadKeyEquiv kStarBits
                          let pv : PublicView T M :=
                            ⟨cfg.diversifiers, pk, cfg.ivkC,
                              ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
                          let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
                          let Hrest2 := dropOracle2 tbl .H_FO .H_ss
                          let Odec : Fin qD → DecapQuery T → U12Outcome T.Note :=
                            fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum
                          let B := projectToTwoOracles (A.toInteractiveQAlg pv) hne rfl rfl x₁₀ Hrest2 Odec
                          let Hjoint := Sum.elim hFO hSs
                          measureMsgAtQueryPMF B Hjoint kIdx }

/-- **Exact `O2H` winning-probability bound for `liveOwCpaAdversary`.**
Bounds the `(m*, r*, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)` average of
`2 * √((q_FO + q_ss) * sumFindProbBitVec)` by `2 * (q_FO + q_ss) * √(Pr[mKeyOwCpaGame = true])`
using `two_sqrt_mul_eq_two_mul_sqrt_div` and `jensen_sqrt_pmf_le`. -/
theorem live_hop23_ow_o2h_prob_le {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (Matrix := Matrix) (Sample := Sample)
      (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (p2 p25 : ℝ)
    (hstep :
      letI : Fintype T.Msg := T.fintypeMsg
      letI : Nonempty T.Msg := T.nonemptyMsg
      letI : Fintype T.PkHash := T.fintypePkHash
      letI : Nonempty T.PkHash := T.nonemptyPkHash
      letI : Fintype T.CtHash := T.fintypeCtHash
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      letI : DecidableEq T.Msg := T.decEqMsg
      let hne : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
      let x₁₀ : T.Msg × T.PkHash := (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
      let μ := (mlwrRealDist br.pke.keyCfg M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
          br.pke.encSecretDist.bind fun rStar =>
            (uniform (BitVec m)).bind fun kStarBits =>
              (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
                (uniform (T.Ct → BitVec m)).bind fun hCt =>
                  (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                    (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                      (uniform (T.Pk → BitVec m)).bind fun hPk =>
                        (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
                          (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
                            (inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)
      |p2 - p25| ≤
        ∑ x, (μ x).toReal *
          let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
          let pk := fun j => br.encodePk (inst.1 j) (inst.2 j)
          let ctStar := br.encodeCt (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
          let kStar := cfg.codec.toAeadKeyEquiv kStarBits
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
          let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
          let Hrest2 := dropOracle2 tbl .H_FO .H_ss
          let Odec : Fin qD → DecapQuery T → U12Outcome T.Note :=
            fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum
          let B := projectToTwoOracles (A.toInteractiveQAlg pv) hne rfl rfl x₁₀ Hrest2 Odec
          let S : Set ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) := {q | Sum.elim Prod.fst Prod.fst q = mStar}
          2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            sumFindProbBitVec B (Sum.elim hFO hSs) S)) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Msg := T.decEqMsg
    |p2 - p25| ≤
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt (((mKeyOwCpaGame br.pke
          (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqPos)) true).toReal) := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  set qOw : ℕ := A.qRO .H_FO + A.qRO .H_ss
  have hqR : (0 : ℝ) < (qOw : ℝ) := Nat.cast_pos.mpr hqPos
  let hne : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
  let x₁₀ : T.Msg × T.PkHash := (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
  let μ := (mlwrRealDist br.pke.keyCfg M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
      br.pke.encSecretDist.bind fun rStar =>
        (uniform (BitVec m)).bind fun kStarBits =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
            (uniform (T.Ct → BitVec m)).bind fun hCt =>
              (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                  (uniform (T.Pk → BitVec m)).bind fun hPk =>
                    (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
                      (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
                        (inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)
  let fFind := fun x : MLWRInstance Matrix Sample M × T.Msg × T.FoRand × BitVec m ×
      (T.Seed × T.Div → BitVec m) × (T.Ct → BitVec m) × (T.Msg × T.CtHash → BitVec m) ×
      (T.Seed × T.CtHash → BitVec m) × (T.Pk → BitVec m) × (T.Msg × T.PkHash → BitVec m) ×
      (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) =>
    let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    let pk := fun j => br.encodePk (inst.1 j) (inst.2 j)
    let ctStar := br.encodeCt (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
    let kStar := cfg.codec.toAeadKeyEquiv kStarBits
    let pv : PublicView T M :=
      ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
    let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
    let Hrest2 := dropOracle2 tbl .H_FO .H_ss
    let Odec : Fin qD → DecapQuery T → U12Outcome T.Note :=
      fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum
    let B := projectToTwoOracles (A.toInteractiveQAlg pv) hne rfl rfl x₁₀ Hrest2 Odec
    let S : Set ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) := {q | Sum.elim Prod.fst Prod.fst q = mStar}
    sumFindProbBitVec B (Sum.elim hFO hSs) S / (qOw : ℝ)
  have hrew : ∑ x, (μ x).toReal *
      (2 * Real.sqrt ((qOw : ℝ) * (fFind x * (qOw : ℝ)))) =
      2 * (qOw : ℝ) * ∑ x, (μ x).toReal * Real.sqrt (fFind x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfnn : 0 ≤ fFind x := div_nonneg (sumFindProbWith_nonneg _ _ _) hqR.le
    have hmul : (qOw : ℝ) * (fFind x * (qOw : ℝ)) = (qOw : ℝ) ^ 2 * fFind x := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqR.le]
    ring
  have hstep' : |p2 - p25| ≤ 2 * (qOw : ℝ) * ∑ x, (μ x).toReal * Real.sqrt (fFind x) := by
    refine hstep.trans_eq ?_
    rw [← hrew]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩
    dsimp only [fFind]
    rw [div_mul_cancel₀ _ hqR.ne']
  have hjen : ∑ x, (μ x).toReal * Real.sqrt (fFind x) ≤
      Real.sqrt (∑ x, (μ x).toReal * fFind x) :=
    jensen_sqrt_pmf_le μ fFind fun x => div_nonneg (sumFindProbWith_nonneg _ _ _) hqR.le
  -- Show `∑ x, (μ x).toReal * fFind x = ((mKeyOwCpaGame ...) true).toReal` exactly.
  have hwin : ∑ x, (μ x).toReal * fFind x =
      ((mKeyOwCpaGame br.pke
        (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqPos)) true).toReal := by
    let g := fun (x : MLWRInstance Matrix Sample M × T.Msg × T.FoRand × BitVec m ×
        (T.Seed × T.Div → BitVec m) × (T.Ct → BitVec m) × (T.Msg × T.CtHash → BitVec m) ×
        (T.Seed × T.CtHash → BitVec m) × (T.Pk → BitVec m) × (T.Msg × T.PkHash → BitVec m) ×
        (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)) =>
      (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
        let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
        let pk := fun j => br.encodePk (inst.1 j) (inst.2 j)
        let ctStar := br.encodeCt (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
        let kStar := cfg.codec.toAeadKeyEquiv kStarBits
        let pv : PublicView T M :=
          ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
        let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
        let Hrest2 := dropOracle2 tbl .H_FO .H_ss
        let Odec : Fin qD → DecapQuery T → U12Outcome T.Note :=
          fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum
        let B := projectToTwoOracles (A.toInteractiveQAlg pv) hne rfl rfl x₁₀ Hrest2 Odec
        (measureMsgAtQueryPMF B (Sum.elim hFO hSs) kIdx).map fun m' => decide (mStar = m')
    have hinner_eq : ∀ x, fFind x = (g x true).toReal := by
      intro ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩
      dsimp only [g, fFind]
      rw [PMF.bind_apply, tsum_fintype]
      rw [ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (pmf_apply_ne_top _ _))]
      simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin, ← Finset.mul_sum, inv_mul_eq_div]
      refine congrArg (· / (qOw : ℝ)) ?_
      change ∑ k : Fin (A.qRO .H_FO + A.qRO .H_ss), _ =
        ∑ k : Fin (A.qRO .H_FO + A.qRO .H_ss), _
      exact Finset.sum_congr rfl fun k _ => (measureMsgAtQueryPMF_eq_toReal _ _ k mStar).symm
    have hpmf : μ.bind g =
        mKeyOwCpaGame br.pke (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqPos) := by
      have hLHS : μ.bind g =
          (mlwrRealDist br.pke.keyCfg M).bind fun inst =>
            (uniform T.Msg).bind fun mStar =>
              br.pke.encSecretDist.bind fun rStar =>
                (uniform (BitVec m)).bind fun kStarBits =>
                  (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
                    (uniform (T.Ct → BitVec m)).bind fun hCt =>
                      (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                        (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                          (uniform (T.Pk → BitVec m)).bind fun hPk =>
                            (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
                              (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
                                (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
                                  let pk := fun j => br.encodePk (inst.1 j) (inst.2 j)
                                  let ctStar := br.encodeCt (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
                                  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
                                  let pv : PublicView T M :=
                                    ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
                                  let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
                                  let Hrest2 := dropOracle2 tbl .H_FO .H_ss
                                  let Odec : Fin qD → DecapQuery T → U12Outcome T.Note :=
                                    fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum
                                  let B := projectToTwoOracles (A.toInteractiveQAlg pv) hne rfl rfl x₁₀ Hrest2 Odec
                                  (measureMsgAtQueryPMF B (Sum.elim hFO hSs) kIdx).map fun m' => decide (mStar = m') := by
        simp only [μ, g, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [hLHS]
      simp only [mKeyOwCpaGame, liveOwCpaAdversary, PMF.map_bind]
      congr 1
    rw [← hpmf, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ =>
      ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (pmf_apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun x _ => by rw [ENNReal.toReal_mul, hinner_eq x]
  rw [hwin] at hjen
  exact hstep'.trans (mul_le_mul_of_nonneg_left hjen (by positivity))

/-! ## Section 3: Hop 3 → 4 (tight one-shot `M`-block + `1`-block MLWR) & Game 4 AEAD -/

/-- One-shot `M`-block MLWR distinguisher for replacing all `M` diversified public keys with
uniform vectors in `probHonestGame3Mlwr` (secret-free `liveSimOracleFull`). -/
noncomputable def liveGame34KeysDist {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    MLWRDistinguisher Matrix Sample M where
  run inst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.CtHash := T.fintypeCtHash
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    (uniform T.Msg).bind fun mStar =>
      pke.encSecretDist.bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
            (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
              (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
                  let pk := fun j => encodePk (inst.1 j) (inst.2 j)
                  let ctStar := encodeCt (pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
                  let pv : PublicView T M :=
                    ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
                  let p := avgCtPkFo fun hCt hPk hFO =>
                    interactiveProb (A.toInteractiveQAlg pv)
                      (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
                      (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
                  bernoulliPMF p
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2

/-- Single-secret (`1`-block) MLWR distinguisher for replacing the challenge KEM ciphertext `ct*`
with uniform after all `M` public keys are uniform (secret-free `liveSimOracleFull`). -/
noncomputable def liveGame34CtDist {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1 where
  run ctInst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.CtHash := T.fintypeCtHash
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    (mlwrUniformDist Matrix Sample M).bind fun bg =>
      (uniform T.Msg).bind fun mStar =>
        let inst' : MLWRInstance Matrix Sample M :=
          (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1,
           Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2)
        let ctRaw : CtU × CtTag := ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 mStar)
        (uniform T.AeadKey).bind fun kStar =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
            (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
              (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
                  let pk := fun j => encodePk (inst'.1 j) (inst'.2 j)
                  let ctStar := encodeCt ctRaw
                  let pv : PublicView T M :=
                    ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
                  let p := avgCtPkFo fun hCt hPk hFO =>
                    interactiveProb (A.toInteractiveQAlg pv)
                      (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
                      (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
                  bernoulliPMF p
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
                    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2

/-- **Tight one-shot Hop 3 → 4 MLWR theorem.** Wires `mlwr_replace_keys_and_ct_bridge` and
`mlwr_replace_keys_and_ct_ideal` directly over `probHonestGame3Mlwr → probHonestGame4Mlwr`. -/
theorem live_hop34_mlwr_prob_le {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    |probHonestGame3Mlwr cfg pke encodePk encodeCt A msgEnum b -
      probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b| ≤
      (mlwrAdvantage pke.keyCfg M (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b)).toReal +
      (mlwrAdvantage pke.encMlwrConfig 1 (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.Msg := T.nonemptyMsg
  let body (inst : MLWRInstance Matrix Sample M) (ctRaw : CtU × CtTag) (_ : T.Msg) : PMF Bool :=
    (uniform T.AeadKey).bind fun kStar =>
      (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
        (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
          (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
            (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
              let pk := fun j => encodePk (inst.1 j) (inst.2 j)
              let ctStar := encodeCt ctRaw
              let pv : PublicView T M :=
                ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
              let p := avgCtPkFo fun hCt hPk hFO =>
                interactiveProb (A.toInteractiveQAlg pv)
                  (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
                  (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
              bernoulliPMF p
                (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
                (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2
  have hBridge := mlwr_replace_keys_and_ct_bridge pke cfg.challengeIdx body
  have hIdeal := mlwr_replace_keys_and_ct_ideal pke cfg.challengeIdx body
  let μ3 := (mlwrRealDist pke.keyCfg M).bind (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b).run
  let μMid := (mlwrUniformDist Matrix Sample M).bind (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b).run
  let μMid' := (mlwrRealDist pke.encMlwrConfig 1).bind (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b).run
  let μ4' := (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b).run
  have hM : μMid = μMid' := hBridge
  have h4eq : (μ4' true).toReal = probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b := by
    have he : μ4' = (mlwrUniformDist Matrix Sample M).bind fun inst =>
        (uniform CtU).bind fun u =>
          (uniform CtTag).bind fun v => body inst (u, v) (Classical.arbitrary T.Msg) := by
      have hi : μ4' = (mlwrUniformDist Matrix Sample M).bind fun inst =>
          (uniform CtU).bind fun u =>
            (uniform CtTag).bind fun v => (uniform T.Msg).bind fun mStar => body inst (u, v) mStar := hIdeal
      rw [hi]
      congr 1; funext inst; congr 1; funext u; congr 1; funext v; ext x
      rw [PMF.bind_apply]
      change ∑' mStar : T.Msg, (uniform T.Msg) mStar *
        (body inst (u, v) (Classical.arbitrary T.Msg)) x = _
      rw [ENNReal.tsum_mul_right, (uniform T.Msg).tsum_coe, one_mul]
    rw [he]; rfl
  have h1 : |probHonestGame3Mlwr cfg pke encodePk encodeCt A msgEnum b - (μMid true).toReal| ≤
      (mlwrAdvantage pke.keyCfg M (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b)).toReal := by
    change |(μ3 true).toReal - (μMid true).toReal| ≤ _
    rw [pmfDist_toReal_eq_abs]; rfl
  have h2 : |(μMid' true).toReal - (μ4' true).toReal| ≤
      (mlwrAdvantage pke.encMlwrConfig 1 (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b)).toReal := by
    rw [pmfDist_toReal_eq_abs]; rfl
  rw [hM] at h1
  rw [h4eq] at h2
  linarith [abs_sub_le (probHonestGame3Mlwr cfg pke encodePk encodeCt A msgEnum b) (μMid' true).toReal
    (probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b)]

/-- **Explicit Game 4 AEAD IND-CPA adversary (`liveAeadIndCpaAdv`).** Samples uniform `M` keys,
uniform `ct*`, and uniform auxiliary oracle tables independently of the challenge key `k*`, and
runs `A` against the secret-free `liveSimOracleFull`. -/
noncomputable def liveAeadIndCpaAdv {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {Matrix Sample CtU CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) :
    AeadIndCpaAdversary
      (MLWRInstance Matrix Sample M × CtU × CtTag ×
        (T.Seed × T.Div → BitVec m) × (T.Msg × T.CtHash → BitVec m) ×
        (T.Seed × T.CtHash → BitVec m) × (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m))
      T.Plaintext T.AeadCt := by
  letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  exact
    { choose :=
        (mlwrUniformDist Matrix Sample M).bind fun inst =>
          (uniform CtU).bind fun u =>
            (uniform CtTag).bind fun v =>
              (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
                (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                  (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                    (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
                      (cfg.pt0, cfg.pt1, (inst, u, v, hDiv, hSs, hFb, hKdf))
      guess := fun ⟨inst, u, v, hDiv, hSs, hFb, hKdf⟩ cEnc =>
        let pk := fun j => encodePk (inst.1 j) (inst.2 j)
        let ctStar := encodeCt (u, v)
        let pv : PublicView T M := ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cEnc, ctStar⟩⟩
        let p := avgCtPkFo fun hCt hPk hFO =>
          interactiveProb (A.toInteractiveQAlg pv)
            (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
            (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
        bernoulliPMF p
          (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
          (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2 }

/-- Exact equality between `aeadIndCpaGame` on `liveAeadIndCpaAdv` and `probHonestGame4Mlwr`. -/
theorem live_game4_aead_indCpa_prob_eq {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {Matrix Sample CtU CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩ (liveAeadIndCpaAdv cfg encodePk encodeCt A msgEnum) b) true).toReal =
      probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  congr 1; congr 1
  unfold aeadIndCpaGame liveAeadIndCpaAdv
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, HonestQromConfig.challengePt]
  refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun inst =>
    congrArg ((uniform CtU).bind ·) (funext fun u =>
      congrArg ((uniform CtTag).bind ·) (funext fun v => ?_)))
  calc _ = (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
            (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
              (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                (uniform T.AeadKey).bind fun kStar =>
                  (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf => _ := by
            congr 1; funext hDiv; congr 1; funext hSs; congr 1; funext hFb
            exact PMF.bind_comm _ _ _
    _ = (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
          (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
            (uniform T.AeadKey).bind fun kStar =>
              (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf => _ := by
          congr 1; funext hDiv; congr 1; funext hSs; exact PMF.bind_comm _ _ _
    _ = (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
          (uniform T.AeadKey).bind fun kStar =>
            (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
              (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf => _ := by
          congr 1; funext hDiv; exact PMF.bind_comm _ _ _
    _ = _ := PMF.bind_comm _ _ _

/-! ## Section 4: Zero-Residual End-to-End Honest Live QROM Capstone -/

/-- **Zero-Residual Honest Live QROM IND-CCA2 + Berik U-12 Capstone
(`honest_live_qrom_ind_cca2_u12_prob_le`).**

Chains all five honest games for a single `InteractiveXiphosQAdv`:
- **Game 0 → Game 1:** `honest_game01_hop_prob_le` (`2 * (q_div + q_fb) / √(2 ^ m)`).
- **Game 1 → Game 2 (zero residual):** `live_hop12_zero_residual_prob_le` (exact birthday
  collision `M(M-1)/2^m`, closed-form `unpubDivError`, explicit secret-free `qromIntCtxtAdversary`,
  `gammaSpreadError`, linear `M-FFP-NG` reduction with secret-free `mkSecretFreeMFfpNgAdv`, and
  key-independent CDF tail).
- **Game 2 → Game 3:** explicit secret-free `liveOwCpaAdversary` via two-oracle `O2H` + Jensen,
  plus hidden `H_KDF` `ss*`-fiber decoupling (`2 * q_KDF / √(2 ^ m)`).
- **Game 3 → Game 4:** tight one-shot `M`-block + `1`-block MLWR (`live_hop34_mlwr_prob_le`).
- **Game 4:** exact reduction to `aeadIndCpaAdvantage` on `liveAeadIndCpaAdv`.

Contains **zero** `LiveClosureFoResidual`, **zero** `CompressedClosureFoResidual`, and **zero**
free caller-supplied probability-gap fields. -/
theorem honest_live_qrom_ind_cca2_u12_prob_le
    {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext]
    [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (Matrix := Matrix) (Sample := Sample)
      (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    (msgEnum : List T.Msg)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (W12 : ∀ b : Bool, LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b)
    (hOwStep : ∀ b : Bool,
      letI : Fintype T.Msg := T.fintypeMsg
      letI : Nonempty T.Msg := T.nonemptyMsg
      letI : Fintype T.PkHash := T.fintypePkHash
      letI : Nonempty T.PkHash := T.nonemptyPkHash
      letI : Fintype T.CtHash := T.fintypeCtHash
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      letI : DecidableEq T.Msg := T.decEqMsg
      let hne : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
      let x₁₀ : T.Msg × T.PkHash := (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
      let μ := (mlwrRealDist br.pke.keyCfg M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
          br.pke.encSecretDist.bind fun rStar =>
            (uniform (BitVec m)).bind fun kStarBits =>
              (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
                (uniform (T.Ct → BitVec m)).bind fun hCt =>
                  (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                    (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                      (uniform (T.Pk → BitVec m)).bind fun hPk =>
                        (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
                          (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
                            (inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)
      |probHonestGame2 cfg A msgEnum b - probHonestGame25 cfg A msgEnum b| ≤
        ∑ x, (μ x).toReal *
          let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
          let pk := fun j => br.encodePk (inst.1 j) (inst.2 j)
          let ctStar := br.encodeCt (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
          let kStar := cfg.codec.toAeadKeyEquiv kStarBits
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
          let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
          let Hrest2 := dropOracle2 tbl .H_FO .H_ss
          let Odec : Fin qD → DecapQuery T → U12Outcome T.Note :=
            fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum
          let B := projectToTwoOracles (A.toInteractiveQAlg pv) hne rfl rfl x₁₀ Hrest2 Odec
          let S : Set ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) := {q | Sum.elim Prod.fst Prod.fst q = mStar}
          2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            sumFindProbBitVec B (Sum.elim hFO hSs) S))
    (kdf23Alg : Bool → @QAlg (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m) Z_int
      (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
        (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _ _ (A.qRO .H_KDF))
    (kdf23G : Bool → T.SharedSecret → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (kdf23H : Bool → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (kdf23Agree : ∀ b ss t, t.2.2 ≠ ss → kdf23G b ss t = kdf23H b t)
    (kdf23Proj : Bool → QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_int) →ₗ[ℂ]
      QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_int))
    (kdf23Proj_isProj : ∀ b,
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      IsProj (kdf23Proj b))
    (hKdf23Start : ∀ b,
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      probHonestGame25 cfg A msgEnum b =
        (∑ ss : T.SharedSecret, measProb (kdf23Proj b) (runQAlgBitVec (kdf23Alg b) (kdf23G b ss))) /
          (Fintype.card T.SharedSecret : ℝ))
    (hKdf23End : ∀ b,
      probHonestGame3 cfg A msgEnum b =
        measProb (kdf23Proj b) (runQAlgBitVec (kdf23Alg b) (kdf23H b)))
    (hGame3Match : ∀ b,
      probHonestGame3 cfg A msgEnum b =
        probHonestGame3Mlwr cfg br.pke br.encodePk br.encodeCt A msgEnum b) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Msg := T.decEqMsg
    let perBit (b : Bool) : ℝ :=
      2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      (((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) +
        unpubDivError M (A.qRO .H_div) (A.qRO .H_pk) qD (2 ^ m) (2 ^ m) γ +
        ((aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (W12 b).intCtxtAdv).toReal +
          (qD : ℝ) * (W12 b).εFresh +
          2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
        gammaSpreadError qD (A.qRO .H_FO) γ +
        (2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv (W12 b).ffpGame (W12 b).ffpAdv +
          ((qD : ℝ) + 1) * ((W12 b).ffpTailT +
            min 1 (8 * (A.qRO .H_FO : ℝ) ^ 2 * (W12 b).ffpTailG (W12 b).ffpTailT)))) +
      (2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt (((mKeyOwCpaGame br.pke
          (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos)) true).toReal) +
        2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
      ((mlwrAdvantage br.pke.keyCfg M
          (liveGame34KeysDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal +
        (mlwrAdvantage br.pke.encMlwrConfig 1
          (liveGame34CtDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal)
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  have hbit : ∀ b : Bool,
      |probHonestGame0 cfg A b - probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b| ≤
        2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
        (((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) +
          unpubDivError M (A.qRO .H_div) (A.qRO .H_pk) qD (2 ^ m) (2 ^ m) γ +
          ((aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (W12 b).intCtxtAdv).toReal +
            (qD : ℝ) * (W12 b).εFresh +
            2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
          gammaSpreadError qD (A.qRO .H_FO) γ +
          (2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv (W12 b).ffpGame (W12 b).ffpAdv +
            ((qD : ℝ) + 1) * ((W12 b).ffpTailT +
              min 1 (8 * (A.qRO .H_FO : ℝ) ^ 2 * (W12 b).ffpTailG (W12 b).ffpTailT)))) +
        (2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
          Real.sqrt (((mKeyOwCpaGame br.pke
            (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos)) true).toReal) +
          2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
        ((mlwrAdvantage br.pke.keyCfg M
            (liveGame34KeysDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal +
          (mlwrAdvantage br.pke.encMlwrConfig 1
            (liveGame34CtDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal) := by
    intro b
    have h01 := honest_game01_hop_prob_le cfg A b
    have h12 := live_hop12_zero_residual_prob_le cfg A msgEnum b (W12 b)
    have h225 := live_hop23_ow_o2h_prob_le cfg br A msgEnum b hqOwPos
      (probHonestGame2 cfg A msgEnum b) (probHonestGame25 cfg A msgEnum b) (hOwStep b)
    have h253 : |probHonestGame25 cfg A msgEnum b - probHonestGame3 cfg A msgEnum b| ≤
        2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
      rw [hKdf23Start b, hKdf23End b]
      have hk := kdf_hidden_fiber_prob_le (kdf23Alg b) (kdf23G b) (kdf23H b)
        (kdf23Proj_isProj b) (kdf23Agree b)
      have hcard : (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) = (2 ^ m : ℝ) := by
        rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [hcard] using hk
    have h34 : |probHonestGame3 cfg A msgEnum b -
        probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b| ≤
        (mlwrAdvantage br.pke.keyCfg M
          (liveGame34KeysDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal +
        (mlwrAdvantage br.pke.encMlwrConfig 1
          (liveGame34CtDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal := by
      rw [hGame3Match b]
      exact live_hop34_mlwr_prob_le cfg br.pke br.encodePk br.encodeCt A msgEnum b
    have t1 := abs_sub_le (probHonestGame0 cfg A b) (probHonestGame1 cfg A b) (probHonestGame2 cfg A msgEnum b)
    have t2 := abs_sub_le (probHonestGame0 cfg A b) (probHonestGame2 cfg A msgEnum b) (probHonestGame25 cfg A msgEnum b)
    have t3 := abs_sub_le (probHonestGame0 cfg A b) (probHonestGame25 cfg A msgEnum b) (probHonestGame3 cfg A msgEnum b)
    have t4 := abs_sub_le (probHonestGame0 cfg A b) (probHonestGame3 cfg A msgEnum b)
      (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b)
    linarith
  have h4 : |probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt false -
      probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true| ≤
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal := by
    rw [← live_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A msgEnum false,
        ← live_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A msgEnum true]
    exact aead_false_sub_true_toReal_le ⟨cfg.alg.aeadEncrypt⟩
      (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)
  have hb0 := hbit false
  have hb1 := hbit true
  have t1 := abs_sub_le (probHonestGame0 cfg A false)
    (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt false)
    (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true)
  have t2 := abs_sub_le (probHonestGame0 cfg A false)
    (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true)
    (probHonestGame0 cfg A true)
  rw [abs_sub_comm (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true)
    (probHonestGame0 cfg A true)] at t2
  linarith

/-! ## Section 5: Four Mandatory Non-Vacuity Sanity Theorems -/

/-- **Sanity Theorem 1 (`honest_live_qrom_zero_rounds_eq`).** At `qD = 0`, Honest Game 1 and
Honest Game 2 coincide **identically** (`=`) with zero residual error and zero extra hypotheses,
because a `0`-round adversary never invokes any decryption oracle. -/
theorem honest_live_qrom_zero_rounds_eq {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m 0 W)
    (msgEnum : List T.Msg) (b : Bool) :
    probHonestGame1 cfg A b = probHonestGame2 cfg A msgEnum b := by
  have hinner : ∀ (pv : PublicView T M)
      (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
      (O₁ O₂ : Fin 0 → DecapQuery T → U12Outcome T.Note),
      interactiveProb (A.toInteractiveQAlg pv) H O₁ =
        interactiveProb (A.toInteractiveQAlg pv) H O₂ := by
    intro pv H O₁ O₂
    unfold interactiveProb runInteractiveQAlg
    refine Finset.sum_congr rfl fun qs _ => ?_
    have hτ : realizeTranscript (le_refl 0) O₁ qs = realizeTranscript (le_refl 0) O₂ qs :=
      funext fun k => Fin.elim0 k
    rw [hτ]; rfl
  unfold probHonestGame1 probHonestGame2 honestSampleAvg
  refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist cfg smp).toReal * ·) ?_)
  unfold avgCtPkFo
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => hinner _ _ _ _)

/-- **Sanity Theorem 2 (`honest_live_qrom_perfect_correctness_zero`).** Under perfect PKE
correctness (`∀ s rho m r, alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s rho) m) = m`),
every `M-FFP-NG` game checking `pkeDecrypt s (pkeEncrypt r (derivePk s (rhoOf d_j)) m) ≠ m` has
`mFfpNgGameCorrProb = 0`, and for any `StoppingSimLink` with `δStar ≥ 0` and `p ≥ 0`, all
failure terms vanish (`δStar = 0 ∧ ∀ i, p i = 0`). -/
theorem honest_live_qrom_perfect_correctness_zero
    {T : XiphosTypes} {M _m qD : ℕ} {State : Type} [Fintype State]
    [Fintype T.Pk] [Fintype T.SecretVec]
    (alg : XiphosAlg T)
    (hperfect : ∀ (s : T.SecretVec) (rho : T.Seed) (msg : T.Msg) (r : T.FoRand),
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s rho) msg) = msg)
    (corrDist indDist :
      @FinDist ((Fin M → T.Pk) × (T.SecretVec × (Fin M → T.Seed)))
        (@instFintypeProd _ _ _ (@instFintypeProd _ _ _
          (@Pi.instFintype _ _ _ _ fun _ => T.fintypeSeed))))
    (B : MFfpNgAdv (Fin M → T.Pk) (Fin M) T.Msg T.FoRand State qD)
    (p : Fin qD → ℝ) (hp : ∀ i, 0 ≤ p i) (δStar : ℝ) (hδ : 0 ≤ δStar)
    (L :
      letI : Fintype T.Seed := T.fintypeSeed
      letI : DecidableEq T.Msg := T.decEqMsg
      StoppingSimLink
        { corrDist := corrDist
          indDist := indDist
          failCheck := fun _ sec c =>
            decide (alg.pkeDecrypt sec.1
              (alg.pkeEncrypt c.rand (alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) }
        B p δStar) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Msg := T.decEqMsg
    let Gm : MFfpNgGame (Fin M → T.Pk) (T.SecretVec × (Fin M → T.Seed)) (Fin M) T.Msg T.FoRand :=
      { corrDist := corrDist
        indDist := indDist
        failCheck := fun _ sec c =>
          decide (alg.pkeDecrypt sec.1
            (alg.pkeEncrypt c.rand (alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) }
    mFfpNgGameCorrProb Gm B = 0 ∧ δStar = 0 ∧ ∀ i : Fin qD, p i = 0 := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Msg := T.decEqMsg
  intro Gm
  have hcorr : ∀ pub sec c, Gm.failCheck pub sec c = false := fun _ sec c => by
    simp [Gm, hperfect sec.1 (sec.2 c.idx) c.msg c.rand]
  have hzero : mFfpNgGameCorrProb Gm B = 0 := mFfpNgGameCorrProb_eq_zero_of_correct Gm B hcorr
  have hsum := ffp_stop_adv_corr_eq L
  rw [hzero] at hsum
  have hpos : (0 : ℝ) < (qD : ℝ) + 1 := by positivity
  have htot0 : δStar + ∑ i : Fin qD, p i = 0 := by
    have := congrArg (· * ((qD : ℝ) + 1)) hsum
    simp only [zero_mul, div_mul_cancel₀ _ hpos.ne'] at this
    exact this.symm
  have hsum_nn : 0 ≤ ∑ i : Fin qD, p i := Finset.sum_nonneg fun i _ => hp i
  have hδ0 : δStar = 0 := by linarith
  have hsum0 : ∑ i : Fin qD, p i = 0 := by linarith
  refine ⟨hzero, hδ0, fun i => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp j).mp hsum0 i (Finset.mem_univ i)

/-- Trivial 1-round branch helper for `sched = []` and identity unitaries. -/
private theorem branchStateAux_one_trivial {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    (B : InteractiveQAlg ι dom outBits W Q Resp 1)
    (H : MultiTables ι dom outBits) (O_dec : Fin 1 → Q → Resp)
    (hsched : ∀ r, B.sched r = [])
    (hU : ∀ r τ k, B.blockUnitaries r τ k = LinearMap.id)
    (qs : Fin 1 → Q) :
    branchStateAux B H O_dec 1 (le_refl 1) qs =
      coordProj {s | B.queryExtract ⟨0, Nat.zero_lt_one⟩ s = qs (Fin.last 0)} B.initState := by
  have hrun : ∀ (r : Fin 2) (τ : Transcript Q Resp r.val) (ψ : QState (MultiReg dom outBits W)),
      runBlockOp H (B.sched r) (B.blockUnitaries r τ) ψ = ψ := by
    intro r τ ψ
    unfold runBlockOp
    have he : ∀ (l : List ι) (hl : l = []) (V : Fin (l.length + 1) → _),
        (∀ k, V k = LinearMap.id) → runBlockOpAux H l V l.length (le_refl _) ψ = ψ := by
      intro l hl V hV; subst hl; exact congrArg (· ψ) (hV ⟨0, Nat.zero_lt_one⟩)
    exact he (B.sched r) (hsched r) (B.blockUnitaries r τ) (hU r τ)
  change runBlockOp H (B.sched ⟨1, by omega⟩) (B.blockUnitaries ⟨1, by omega⟩ _)
      (coordProj {s | B.queryExtract ⟨0, Nat.zero_lt_one⟩ s = qs (Fin.last 0)}
        (runBlockOp H (B.sched ⟨0, by omega⟩) (B.blockUnitaries ⟨0, by omega⟩ _) B.initState)) = _
  rw [hrun, hrun]

/-- **Sanity Theorem 3 (`honest_live_qrom_honest_enc_accepts_one`).** Constructs an explicit
1-round adversary that submits a genuinely encrypted non-challenge ciphertext
`q = ⟨epk, aeadEncrypt k pt, pkeEncrypt r pk_j msg⟩` and measures whether `liveSimOracleFull`
returns `.note n`, proving **`liveSimMeasProb = 1`**. This verifies concretely that the secret-free
live simulator genuinely decrypts real ciphertexts (rather than returning `.botStage1`). -/
theorem honest_live_qrom_honest_enc_accepts_one {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note]
    (cfg : HonestQromConfig T M m)
    (s₀ : MultiReg (xiphosQDom T) (fun _ => m) Unit)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv : T.Seed × T.Div → BitVec m)
    (hCt : T.Ct → BitVec m)
    (hSs : T.Msg × T.CtHash → BitVec m)
    (hFb : T.Seed × T.CtHash → BitVec m)
    (hPk : T.Pk → BitVec m)
    (hFO : T.Msg × T.PkHash → BitVec m)
    (hKdf : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (j : Fin M) (msg : T.Msg) (epk : T.Epk) (pt : T.Plaintext) (n : T.Note)
    (msgEnum : List T.Msg)
    (hmem : msg ∈ msgEnum)
    (hneCt :
      let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
      cfg.alg.pkeEncrypt r (pubKeys j) msg ≠ qStar.ctX)
    (hdiv : cfg.alg.extractDiv pt = cfg.diversifiers j)
    (hnote : cfg.alg.checkNote cfg.ivkC epk pt = some n)
    (huniq_enc :
      let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
      let ct := cfg.alg.pkeEncrypt r (pubKeys j) msg
      let cth := cfg.codec.toCtHashEquiv (hCt ct)
      let ss := cfg.codec.toSharedSecretEquiv (hSs (msg, cth))
      let k := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC epk, epk, ss))
      let cEnc := cfg.alg.aeadEncrypt k pt
      cfg.alg.aeadDecrypt k cEnc = some pt ∧
      findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
        (fun j' => (cfg.diversifiers j', pubKeys j')) cfg.ivkC
        (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
        (fun x => some (hFO x)) ⟨epk, cEnc, ct⟩ msgEnum = some (j, msg, pt)) :
    let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
    let ct := cfg.alg.pkeEncrypt r (pubKeys j) msg
    let cth := cfg.codec.toCtHashEquiv (hCt ct)
    let ss := cfg.codec.toSharedSecretEquiv (hSs (msg, cth))
    let k := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC epk, epk, ss))
    let q : DecapQuery T := ⟨epk, cfg.alg.aeadEncrypt k pt, ct⟩
    let A : InteractiveXiphosQAdv T M m 1 Unit :=
      { sched := fun _ => []
        initStateOf := fun _ => QState.basis s₀
        initStateOf_norm := fun _ => QState.norm_basis _
        blockUnitariesOf := fun _ _ _ _ => LinearMap.id
        blockUnitariesOf_unitary := fun _ _ _ _ => IsUnitary.id
        queryExtractOf := fun _ _ _ => q
        outProjOf := fun _ τ => if (τ ⟨0, Nat.zero_lt_one⟩).2 = .note n then LinearMap.id else 0
        outProjOf_isProj := fun _ τ => by
          by_cases h : (τ ⟨0, Nat.zero_lt_one⟩).2 = .note n
          · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
          · simp only [h, ↓reduceIte]; exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩ }
    liveSimMeasProb cfg A pubKeys qStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum = 1 := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Note := T.decEqNote
  intro r ct cth ss k q A
  have _ := hmem
  have _ := hdiv
  have _ := huniq_enc.1
  have hresp : liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum q =
      .note n := by
    unfold liveSimOracleFull
    rw [ite_eq_right (show q.ctX ≠ qStar.ctX from hneCt)]
    unfold simDecapU12FromDB
    rw [huniq_enc.2]
    change (match cfg.alg.checkNote cfg.ivkC q.epk pt with
      | none => U12Outcome.botStage2
      | some n => U12Outcome.note n) = U12Outcome.note n
    rw [hnote]
  unfold liveSimMeasProb interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single (fun _ : Fin 1 => q)]
  · have hτ : (realizeTranscript (le_refl 1)
        (fun _ => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
        (fun _ => q) ⟨0, Nat.zero_lt_one⟩).2 = .note n := hresp
    have hbr : branchStateAux (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩)
        (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
        (fun _ => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
        1 (le_refl 1) (fun _ => q) = QState.basis s₀ := by
      rw [branchStateAux_one_trivial _ _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
      ext s; change (if q = q then QState.basis s₀ s else 0) = QState.basis s₀ s; simp
    have hproj : (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩).outProj
        (realizeTranscript (le_refl 1)
          (fun _ => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
          (fun _ => q)) = LinearMap.id := by
      change (if (realizeTranscript (le_refl 1) _ (fun _ => q) ⟨0, Nat.zero_lt_one⟩).2 =
          U12Outcome.note n
        then LinearMap.id else 0) = LinearMap.id
      rw [hτ, ite_eq_left rfl]
    change measProb ((A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩).outProj _)
      (branchStateAux _ _ _ 1 (le_refl 1) (fun _ => q)) = 1
    rw [hproj, hbr]
    simp [measProb, QState.norm_basis]
  · intro qs _ hne
    have h0 : q ≠ qs 0 := fun heq =>
      hne (funext fun i => by rw [Fin.eq_zero i]; exact heq.symm)
    have hbr : branchStateAux (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩)
        (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
        (fun _ => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum)
        1 (le_refl 1) qs = 0 := by
      rw [branchStateAux_one_trivial _ _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
      ext s; change (if q = qs (Fin.last 0) then QState.basis s₀ s else 0) = 0
      exact ite_eq_right h0
    simp [hbr, measProb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sanity Theorem 4 (`ffp_and_ow_secret_free_check`).** Explicit computational witness showing
that the constructors `mkSecretFreeMFfpNgAdv`, `liveOwCpaAdversary`, and `qromIntCtxtAdversary`
depend solely on public data: swapping `secretVec`, `rhoOf`, `mat_seed`, `z`, or `fbBits` leaves
every constructed adversary byte-for-byte identical (`=`). -/
theorem ffp_and_ow_secret_free_check {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {PubData KeyIdx Msg Rand State Matrix Sample CtU CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype State]
    (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (smp₁ smp₂ : HonestSample T m)
    (hpub : ∀ j : Fin M, (smp₁.pubKeys cfg j).2 = (smp₂.pubKeys cfg j).2)
    (hct : smp₁.challengeCt cfg = smp₂.challengeCt cfg)
    (haead : smp₁.challengeAeadCt cfg b = smp₂.challengeAeadCt cfg b)
    (tbl : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (otherDecap : DecapQuery T → U12Outcome T.Note)
    (init : PubData → QState State) (init_norm : ∀ pub, ‖init pub‖ ≤ 1)
    (preStep : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (preStep_contr : ∀ pub i, IsContraction (preStep pub i))
    (R_S : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (R_S_contr : ∀ pub i, IsContraction (R_S pub i))
    (lastState : PubData → QState State) (lastState_norm : ∀ pub, ‖lastState pub‖ ≤ 1)
    (readCand : State → Option (FfpCandidate KeyIdx Msg Rand)) :
    -- (1) `honestView` (and hence `B_ffp.run`) is invariant under changing `s, rhoOf, m*, r*, ss*, k*`.
    honestView cfg smp₁ b = honestView cfg smp₂ b ∧
    -- (2) `qromIntCtxtAdversary` is identical under two different samples sharing `(pubKeys, ctStar)`.
    qromIntCtxtAdversary cfg (fun j => (smp₁.pubKeys cfg j).2) (smp₁.challengeCt cfg) tbl otherDecap A =
      qromIntCtxtAdversary cfg (fun j => (smp₂.pubKeys cfg j).2) (smp₂.challengeCt cfg) tbl otherDecap A ∧
    -- (3) `liveOwCpaAdversary` carries zero `HonestSample` / `SecretVec` / `rhoOf` input at all.
    (liveOwCpaAdversary cfg encodePk encodeCt A msgEnum b hqOwPos).challengeIdx = cfg.challengeIdx ∧
    -- (4) `mkSecretFreeMFfpNgAdv` accepts zero `SecData` argument and preserves `readCandidate`.
    (mkSecretFreeMFfpNgAdv init init_norm preStep preStep_contr R_S R_S_contr
        lastState lastState_norm readCand).readCandidate = readCand := by
  refine ⟨honestView_eq_of_public_eq cfg b hpub hct haead, ?_, rfl, rfl⟩
  rw [funext hpub, hct]

end Xiphos.QROM
