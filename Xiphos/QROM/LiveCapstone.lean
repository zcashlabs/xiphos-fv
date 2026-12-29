module

public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.MixedCompressed
public import Xiphos.QROM.LocalValidation
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.FailureReduction
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.UnpublishedAndIntegrity
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# End-to-End Honest Live QROM Capstone (CONDITIONAL)

Chains the honest interactive QROM experiment (`HonestExperiment`) through partial decompression
(`MixedCompressed`), local validation (`LocalValidation`), `firstCandidate` extraction
(`CandidateExtraction`), linear `M-FFP-NG` failure reduction (`FailureReduction`), key-hash
collisions / unpublished diversifiers / guarded AEAD integrity (`UnpublishedAndIntegrity`),
two-oracle `O2H` (`MultiOracle` + `O2H`), seeded-to-MLWR reduction (`MLWR`), and AEAD IND-CPA
(`Game234`).

## Honest Status of Each Hop (Wave 10)
* **Game 0 → 1** (*CLOSED, internal*): `honest_game01_hop_prob_le`.
* **Game 1 → 2** (*CONDITIONAL on `LiveHop12Witness`*): `live_hop12_conditional_prob_le`
  (renamed from `live_hop12_zero_residual_prob_le`; **not** zero-residual!).
  - *Fixed in Wave 9*: (1) `hDiffStart`/`hDiffEnd` use the real sampled `hKdf` (eliminating
    the `9366914` random-vs-zero KDF contradiction, proved internally via
    `diff_epk_guard_real_kdf_sampled_prob_le` + `programHKdfDiffEpk`); (2) `pkHashNoColl` is
    carried consistently through `hSame*`/`hDiff*`/`hFfpEnd` and restored internally via
    `honest_game2_to_noColl_prob_le`.
  - *Fixed in Wave 10*: (3) **Fable C2 table-programming separation**: `honestGame1Tables`
    vs `honestGame3Tables` mismatches are no longer forced under a statistical budget; they are
    explicitly separated into nonnegative terms `εTable13` and `εTable32` in `liveHop12Bound`
    (outside `liveQromStatOverhead`; still **unreduced**!). (4) **Pinned `ffpGame`**:
    `LiveHop12Witness.ffpGame` is no longer witness-chosen; `ffpLink` and `hFfpInd` are pinned
    directly to `(canonicalMFfpNgGameOfCfg cfg).toGame` (using `cfg.alg`,
    `cfg.secretDist × uniform (Fin M → T.Seed)`, and the real PKE `failCheck`).
    (5) `kdfG` and `kdfH` are pinned directly to `programHKdf` and `ctx.hKdf` (`kdfAgree`
    proved internally via `programAt_ne`).
  - *Still OPEN / CONDITIONAL*: `εTable13`/`εTable32` are unreduced explicit gaps;
    `kdfAlg`/`kdfProj` (coupled only to `A.qRO .H_KDF`), `intOtherDecap`/`intRealDecap`,
    `diffOtherDecap`/`diffRealDecap`, `extSpecs`/`extFinalSteps`/`extProj`/`extInit`, and
    `ffpChain`/`ffpInit`/`ffpPreStep`/`ffpRS`/`ffpLastState`/`ffpReadCand` remain witness-chosen
    rather than structurally compiled from `A` and `cfg.alg` (Carbon 3.1 / Fable C3).
* **Game 2 → 2.25** (*INTERNAL, unbounded term*): `live_game2_to_game225_ctColl_le` charges
  published-key collisions plus `honestCtCollProb` (left as an explicit term on the RHS).
* **Game 2.25 → 2.5** (*CLOSED, internal — CF-02*): `live_game225_to_game25_ow_le` proves the
  two-oracle `O2H` step internally with zero `hOwStep` hypothesis over the real sampling
  distribution (`uniform T.FoRand` expanded via `br.genSecret` and programmed `programHKdf`),
  and `liveOwStepBound_le_owCpa_sqrt` applies `jensen_sqrt_pmf_le` to reduce it to
  `liveOwCpaAdversary` (seeded OW-CPA; note `br.pke.encSecretDist` replacement is charged in
  Hop 3 via `samplerDistAdvantage`).
* **Game 2.5 → 2.75** (*CONDITIONAL on `hMatchCap`*): `live_game25_to_game275_prob_le` charges
  `2 * q_KDF / √(2^m) + qD * matchCap / 2^m`. `matchCap` is an explicit worst-case hypothesis.
* **Game 2.75 → 3** (*CLOSED, internal*): `live_game275_to_game3_prob_le`.
* **Game 3 → 4** (*CLOSED, internal*): `probHonestGame3_eq_game3Gen`,
  `live_hop3_genSecret_prob_le`, `live_hop34_mlwr_prob_le` (`HonestMlwrBridge` uses seeded MLWR
  with seed visible to the distinguisher).
* **Simulator scope**: `liveSimOracleFull` brute-forces `msgEnum × Fin M` over a total `hFO`
  table (unbounded/information-theoretic simulator). The decorative unused `hMsgComplete`
  parameter was dropped in Wave 10: the reduction holds for any fixed `msgEnum : List T.Msg`,
  while faithful simulation of the full message space requires passing a complete `msgEnum`.
* **Mechanized R2 counterexamples**: `legacy_liveHop12_kdf_mismatch_unsat`,
  `legacy_liveHop12_coll_drop_unsat`, `legacy_liveHop12_c2_gap_unsat`, and
  `colliding_pke_simCandSsSet_ge_two`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Domain shorthands and elementary Jensen / `avgCtPkFo` helpers -/

/-- Shorthand for the 7-oracle table family over `xiphosQDom T`. -/
abbrev LiveTables (T : XiphosTypes) (m : ℕ) :=
  MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

/-- Shorthand for the `H_KDF` domain. -/
abbrev LiveKdfDom (T : XiphosTypes) := T.ClassicalSS × T.Epk × T.SharedSecret

/-- Shorthand for an `H_KDF` oracle table. -/
abbrev LiveKdfTbl (T : XiphosTypes) (m : ℕ) := LiveKdfDom T → BitVec m

/-- Shorthand for an `H_KDF`-domain quantum algorithm with query budget `q`. -/
abbrev LiveKdfQAlg (T : XiphosTypes) (m q : ℕ) (Z : Type) [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype Z] :=
  @QAlg (LiveKdfDom T) (BitVec m) Z
    (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
      (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _ _ q

/-- Shorthand for a `T.Seed × T.Div → BitVec m` table (`H_div`). -/
abbrev LiveDivTbl (T : XiphosTypes) (m : ℕ) := T.Seed × T.Div → BitVec m

/-- Shorthand for a `T.Msg × T.CtHash → BitVec m` table (`H_ss`). -/
abbrev LiveSsTbl (T : XiphosTypes) (m : ℕ) := T.Msg × T.CtHash → BitVec m

/-- Shorthand for a `T.Seed × T.CtHash → BitVec m` table (`H_fb`). -/
abbrev LiveFbTbl (T : XiphosTypes) (m : ℕ) := T.Seed × T.CtHash → BitVec m

/-- Shorthand for a `T.Msg × T.PkHash → BitVec m` table (`H_FO`). -/
abbrev LiveFoTbl (T : XiphosTypes) (m : ℕ) := T.Msg × T.PkHash → BitVec m

/-- Shorthand for the Hop 1 → 2 overhead bound with tight `(qD + 1) * δInd` failure term,
symmetric Game 1 / Game 2 collision-free truncation, real-`hKdf` hidden-`ss*` fiber decoupling
in the different-`epk` challenge guard, and explicit unreduced table-programming gaps
`εTable13` / `εTable32` (separating `honestGame1Tables` from `honestGame3Tables`). -/
noncomputable abbrev liveHop12Bound {T : XiphosTypes} {M m qD γ : ℕ}
    {PubData SecData State_ffp : Type} [Fintype PubData] [Fintype SecData] [Fintype State_ffp]
    (cfg : HonestQromConfig T M m) (qRO : XiphosOracleId → ℕ) (pt : T.Plaintext)
    (intAdv : AeadIntCtxtAdversary T.AeadCt) (εFresh : ℝ)
    (ffpGm : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand)
    (ffpAdv : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD)
    (δInd εTable13 εTable32 : ℝ) : ℝ :=
  2 * (((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ)) +
  unpubDivError M (qRO .H_div) (qRO .H_pk) qD (2 ^ m) (2 ^ m) γ +
  εTable13 +
  ((aeadIntCtxtAdvantage cfg.alg pt intAdv).toReal + (qD : ℝ) * εFresh +
    4 * (qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
  gammaSpreadError qD (qRO .H_FO) γ +
  (2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv ffpGm ffpAdv + ((qD : ℝ) + 1) * δInd) +
  εTable32

/-- Total per-bit overhead expression for the honest live QROM conditional sub-reduction. -/
noncomputable abbrev liveQromPerBitBound {T : XiphosTypes} {M m qD γ : ℕ}
    {PubData SecData State_ffp : Type} [Fintype PubData] [Fintype SecData] [Fintype State_ffp]
    (cfg : HonestQromConfig T M m) (qRO : XiphosOracleId → ℕ) (pt : T.Plaintext)
    (intAdv : AeadIntCtxtAdversary T.AeadCt) (εFresh : ℝ)
    (ffpGm : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand)
    (ffpAdv : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD)
    (δInd εTable13 εTable32 ctCollTerm owTerm : ℝ) (matchCap : ℕ)
    (εGenSecret εMlwrKeys εMlwrCt : ℝ) : ℝ :=
  2 * ((qRO .H_div : ℝ) + (qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
  liveHop12Bound (γ := γ) cfg qRO pt intAdv εFresh ffpGm ffpAdv δInd εTable13 εTable32 +
  (((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) + ctCollTerm) +
  owTerm +
  (2 * (qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) + (qD : ℝ) * (matchCap : ℝ) / (2 ^ m : ℝ)) +
  (2 * (qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
  (εGenSecret + εMlwrKeys + εMlwrCt)

/-- Cauchy–Schwarz Jensen inequality for `Real.sqrt` under a `PMF` on a finite type. -/
theorem jensen_sqrt_pmf_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a : α, (μ a).toReal * Real.sqrt (f a) ≤ Real.sqrt (∑ a : α, (μ a).toReal * f a) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (μ a).toReal) (fun a => Real.sqrt (μ a).toReal * Real.sqrt (f a))
  have hlhs : ∑ a : α, Real.sqrt (μ a).toReal * (Real.sqrt (μ a).toReal * Real.sqrt (f a)) =
      ∑ a : α, (μ a).toReal * Real.sqrt (f a) :=
    Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hr1 : ∑ a : α, Real.sqrt (μ a).toReal ^ 2 = 1 :=
    (Finset.sum_congr rfl fun a _ => Real.sq_sqrt ENNReal.toReal_nonneg).trans
      (pmf_sum_toReal_eq_one μ)
  have hr2 : ∑ a : α, (Real.sqrt (μ a).toReal * Real.sqrt (f a)) ^ 2 =
      ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_congr rfl fun a _ => by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hf a)]
  rw [hlhs, hr1, hr2, one_mul] at hcs
  exact (Real.le_sqrt (Finset.sum_nonneg fun a _ =>
      mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf a))).mpr hcs

/-- Expectation of a `[0, 1]`-valued function over `avgCtPkFo` lies in `[0, 1]`. -/
theorem avgCtPkFo_mem_Icc_cap {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → LiveFoTbl T m → ℝ)
    (hf : ∀ hCt hPk hFO, 0 ≤ f hCt hPk hFO ∧ f hCt hPk hFO ≤ 1) :
    0 ≤ avgCtPkFo f ∧ avgCtPkFo f ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
      (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) := by positivity
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => (hf _ _ _).1) hpos.le,
    (div_le_one hpos).mpr ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => (hf _ _ _).2).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring))⟩

private theorem abs_pmf_tsum_sub_le_cap {α : Type*} (μ : PMF α) (F G : α → ℝ) (B : ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1)
    (hdiff : ∀ a, |F a - G a| ≤ B) :
    |(∑' a, (μ a).toReal * F a) - (∑' a, (μ a).toReal * G a)| ≤ B := by
  have hsum : ∀ H : α → ℝ, (∀ a, 0 ≤ H a ∧ H a ≤ 1) → Summable fun a => (μ a).toReal * H a :=
    fun H hH => (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun a => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH a).2) (μ a)).trans_eq
        μ.tsum_coe)).congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH a).1]
  have hP1 : ∑' a, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (μ.coe_le_one a),
      μ.tsum_coe, ENNReal.toReal_one]
  have hone : ∀ H₁ H₂ : α → ℝ, (∀ a, 0 ≤ H₁ a ∧ H₁ a ≤ 1) → (∀ a, 0 ≤ H₂ a ∧ H₂ a ≤ 1) →
      (∀ a, H₁ a - H₂ a ≤ B) → (∑' a, (μ a).toReal * H₁ a) - (∑' a, (μ a).toReal * H₂ a) ≤ B :=
    fun H₁ H₂ h1 h2 hd => by
      rw [← (hsum H₁ h1).tsum_sub (hsum H₂ h2)]
      exact (((hsum H₁ h1).sub (hsum H₂ h2)).tsum_le_tsum (fun a => by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hd a) ENNReal.toReal_nonneg)
        ((ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)).mul_right B)).trans_eq
        (by rw [tsum_mul_right, hP1, one_mul])
  exact abs_sub_le_iff.mpr ⟨hone F G hF hG fun a => (le_abs_self _).trans (hdiff a),
    hone G F hG hF fun a => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff a)⟩

private theorem abs_pmf_tsum_sub_le_pt_cap {α : Type*} (μ : PMF α) (F G D : α → ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1)
    (hD : ∀ a, 0 ≤ D a ∧ D a ≤ 1) (hdiff : ∀ a, |F a - G a| ≤ D a) :
    |(∑' a, (μ a).toReal * F a) - (∑' a, (μ a).toReal * G a)| ≤
      ∑' a, (μ a).toReal * D a := by
  have hsum : ∀ H : α → ℝ, (∀ a, 0 ≤ H a ∧ H a ≤ 1) → Summable fun a => (μ a).toReal * H a :=
    fun H hH => (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun a => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH a).2) (μ a)).trans_eq
        μ.tsum_coe)).congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH a).1]
  have hone : ∀ H₁ H₂ : α → ℝ, (∀ a, 0 ≤ H₁ a ∧ H₁ a ≤ 1) → (∀ a, 0 ≤ H₂ a ∧ H₂ a ≤ 1) →
      (∀ a, H₁ a - H₂ a ≤ D a) →
      (∑' a, (μ a).toReal * H₁ a) - (∑' a, (μ a).toReal * H₂ a) ≤ ∑' a, (μ a).toReal * D a :=
    fun H₁ H₂ h1 h2 hd => by
      rw [← (hsum H₁ h1).tsum_sub (hsum H₂ h2)]
      exact ((hsum H₁ h1).sub (hsum H₂ h2)).tsum_le_tsum (fun a => by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hd a) ENNReal.toReal_nonneg) (hsum D hD)
  exact abs_sub_le_iff.mpr ⟨hone F G hF hG fun a => (le_abs_self _).trans (hdiff a),
    hone G F hG hF fun a => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff a)⟩

private theorem uniform_map_restrict_equiv {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Nonempty β]
    {idx : ι → α} (hidx : Function.Injective idx) :
    (uniform (α → β)).map (fun g j => g (idx j)) = uniform (ι → β) := by
  have hreg := restrict_injective_isRegularMap (β := β) hidx
  ext h; rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ g : α → β, if (fun j => g (idx j)) = h then (uniform (α → β)) g else 0) =
      (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) * (Fintype.card (α → β) : ℝ≥0∞)⁻¹ := by
    simp_rw [uniform_apply]
    rw [← Finset.sum_filter, Finset.sum_const, hreg.2 h, nsmul_eq_mul]
  have hcard : (Fintype.card (α → β) : ℝ≥0∞) =
      (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) * (Fintype.card (ι → β) : ℝ≥0∞) := by
    exact_mod_cast hreg.card_eq_mul
  have hne0 : (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnetop : (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  calc (∑ g : α → β, @ite ℝ≥0∞ (h = fun j => g (idx j)) (Classical.propDecidable _)
          ((uniform (α → β)) g) 0)
      = ∑ g : α → β, if (fun j => g (idx j)) = h then (uniform (α → β)) g else 0 :=
          Finset.sum_congr rfl fun g _ => by
            by_cases e : (fun j => g (idx j)) = h
            · simp [e]
            · have e' : h ≠ fun j => g (idx j) := Ne.symm e; simp [e, e']
    _ = _ := hsum
    _ = (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) *
          ((Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞)⁻¹ *
            (Fintype.card (ι → β) : ℝ≥0∞)⁻¹) := by
          rw [hcard, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop)]
    _ = (uniform (ι → β)) h := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul, uniform_apply]

private theorem uniform_map_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (uniform α).map e = uniform β := by
  ext b; rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, uniform_apply, Fintype.card_congr e]
  · intro a ha; simp [show b ≠ e a from fun h => ha (by rw [h, Equiv.symm_apply_apply])]

/-! ## Secret-free live decryption simulator and honest games 1', 2, 2.25, 2.5, 2.75, 3, and 4 -/

section LiveSim

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- Assemble a 7-oracle `LiveTables` family from individual bit-vector tables. -/
def mkLiveTables (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) : LiveTables T m
  | .H_div => hDiv | .H_ct => hCt | .H_ss => hSs | .H_fb => hFb
  | .H_pk => hPk | .H_FO => hFO | .H_KDF => hKdf

/-- Secret-free live `O_Dec^{U12}` simulator over total `H_FO`, rejecting `q.ctX = ctStar`. -/
def liveSimOracleFull (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (msgEnum : List T.Msg) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = ctStar then .botStage1
  else simDecapU12FromDB cfg.alg cfg.codec.toFoRandEquiv
    (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
    (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
    (fun x => some (hFO x)) msgEnum q

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- **Consistency of `liveSimOracleFull` under programmed `H_FO` (CF-02).**
When published public-key hashes are pairwise distinct and `q.ctX` does not equal the
unprogrammed re-encryption of `m*` under `hFO (m*, h_{j*})`, passing `smp.programHFO cfg hPk hFO`
instead of `hFO` produces the exact same oracle response on `q`. -/
theorem liveSimOracleFull_programHFO_eq_of_noColl
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (msgEnum : List T.Msg) (q : DecapQuery T)
    (hnoColl : Function.Injective fun j : Fin M =>
      cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))
    (hnoUnprogHit :
      cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey cfg hPk)))
        (smp.challengePk cfg) smp.mStar ≠ q.ctX) :
    liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
      smp.hDiv hCt hSs hFb hPk (smp.programHFO cfg hPk hFO) hKdf msgEnum q =
    liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
      smp.hDiv hCt hSs hFb hPk hFO hKdf msgEnum q := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Div := T.decEqDiv
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  unfold liveSimOracleFull
  by_cases hct : q.ctX = smp.challengeCt cfg
  · simp [hct]
  · simp only [hct, ↓reduceIte, simDecapU12FromDB]
    have hloop : ∀ (j : Fin M) (ms : List T.Msg),
        matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk (smp.programHFO cfg hPk hFO) hKdf))
          (fun x => some (smp.programHFO cfg hPk hFO x)) q j ms =
        matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q j ms := fun j ms => by
      induction ms with
      | nil => rfl
      | cons hd tl ih =>
        unfold matchDbMsg?
        by_cases hx : (hd, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
            smp.challengeFoKey cfg hPk
        · have hm : hd = smp.mStar := (Prod.mk.inj hx).1
          have hj : j = cfg.challengeIdx := hnoColl (Prod.mk.inj hx).2
          subst hm; subst hj
          have h1 : cfg.alg.pkeEncrypt
              (cfg.codec.toFoRandEquiv
                (smp.programHFO cfg hPk hFO (smp.challengeFoKey cfg hPk)))
              (smp.challengePk cfg) smp.mStar ≠ q.ctX := by
            rw [HonestSample.programHFO_self]
            simpa [HonestSample.challengeCt, HonestSample.challengePk, HonestSample.rStar] using
              Ne.symm hct
          simp only [show smp.programHFO cfg hPk hFO (smp.mStar,
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2)) =
              smp.programHFO cfg hPk hFO (smp.challengeFoKey cfg hPk) from rfl,
            show cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk
                (smp.programHFO cfg hPk hFO) hKdf) .H_pk (smp.pubKeys cfg cfg.challengeIdx).2 =
                cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2) from rfl,
            show cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf) .H_pk
                (smp.pubKeys cfg cfg.challengeIdx).2 =
                cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2) from rfl,
            show cfg.alg.pkeEncrypt
              (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk hFO (smp.challengeFoKey cfg hPk)))
              (smp.pubKeys cfg cfg.challengeIdx).2 smp.mStar ≠ q.ctX from h1,
            show cfg.alg.pkeEncrypt
              (cfg.codec.toFoRandEquiv (hFO (smp.mStar,
                cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2))))
              (smp.pubKeys cfg cfg.challengeIdx).2 smp.mStar ≠ q.ctX from hnoUnprogHit,
            ↓reduceIte]
          exact ih
        · have hne_fo : smp.programHFO cfg hPk hFO
              (hd, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
              hFO (hd, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) :=
            smp.programHFO_ne cfg hPk hFO hx
          have hpk_eq₁ : cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk
              (smp.programHFO cfg hPk hFO) hKdf) .H_pk (smp.pubKeys cfg j).2 =
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2) := rfl
          have hpk_eq₂ : cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf)
              .H_pk (smp.pubKeys cfg j).2 =
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2) := rfl
          have hss_eq' : cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk
              (smp.programHFO cfg hPk hFO) hKdf) .H_ss (hd,
                cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk
                  (smp.programHFO cfg hPk hFO) hKdf) .H_ct q.ctX) =
              cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf) .H_ss (hd,
                cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf) .H_ct q.ctX) := rfl
          have hk_eq' : cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk
              (smp.programHFO cfg hPk hFO) hKdf) .H_KDF =
              cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf) .H_KDF := rfl
          simp only [hpk_eq₁, hpk_eq₂, hne_fo, hss_eq', hk_eq', ih]
    have hgo : ∀ js : List (Fin M),
        findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk (smp.programHFO cfg hPk hFO) hKdf))
          (fun x => some (smp.programHFO cfg hPk hFO x)) q msgEnum js =
        findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q msgEnum js := fun js => by
      induction js with
      | nil => rfl
      | cons j js ih => simp only [findDbCandidateAux?, hloop j msgEnum, ih]
    rw [show findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk (smp.programHFO cfg hPk hFO) hKdf))
          (fun x => some (smp.programHFO cfg hPk hFO x)) q msgEnum =
        findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
          (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
          (cfg.codec.toTables (mkLiveTables smp.hDiv hCt hSs hFb hPk hFO hKdf))
          (fun x => some (hFO x)) q msgEnum from hgo (List.finRange M)]

/-- Uniformly sample `(hDiv, hSs, hFb, hKdf)` and feed them to `f`. -/
noncomputable abbrev liveBind4Tables {α : Type*}
    (f : LiveDivTbl T m → LiveSsTbl T m → LiveFbTbl T m → LiveKdfTbl T m → PMF α) : PMF α :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  (uniform (LiveDivTbl T m)).bind fun hDiv => (uniform (LiveSsTbl T m)).bind fun hSs =>
    (uniform (LiveFbTbl T m)).bind fun hFb => (uniform (LiveKdfTbl T m)).bind fun hKdf =>
      f hDiv hSs hFb hKdf

omit [Fintype T.Ct] [Fintype T.Pk] [Fintype T.AeadCt] [Fintype T.Note] in
private theorem bind_liveBind4Tables_comm {α β : Type*} (μ : PMF α)
    (f : α → LiveDivTbl T m → LiveSsTbl T m → LiveFbTbl T m → LiveKdfTbl T m → PMF β) :
    liveBind4Tables (fun hDiv hSs hFb hKdf => μ.bind fun a => f a hDiv hSs hFb hKdf) =
      μ.bind fun a => liveBind4Tables (f a) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  unfold liveBind4Tables; dsimp only
  conv_lhs => arg 2; ext hDiv; arg 2; ext hSs; arg 2; ext hFb; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext hDiv; arg 2; ext hSs; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext hDiv; rw [PMF.bind_comm]
  exact PMF.bind_comm _ _ _

/-- Bernoulli outcome PMF of `avgCtPkFo` interactive acceptance against `liveSimOracleFull`. -/
noncomputable abbrev liveSimBernoulli (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg)
    (pk : Fin M → T.Pk) (ctStar : T.Ct) (cEnc : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hKdf : LiveKdfTbl T m) : PMF Bool :=
  bernoulliPMF
    (avgCtPkFo fun hCt hPk hFO =>
      interactiveProb (A.toInteractiveQAlg ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cEnc, ctStar⟩⟩)
        (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
        (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum))
    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2

/-- Shared sampling of `(k*, hDiv, hSs, hFb, hKdf)` followed by `liveSimBernoulli`. -/
noncomputable abbrev liveSampleRun (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (pk : Fin M → T.Pk) (ctStar : T.Ct) : PMF Bool :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (uniform T.AeadKey).bind fun kStar =>
    liveBind4Tables fun hDiv hSs hFb hKdf =>
      liveSimBernoulli cfg A msgEnum pk ctStar
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) hDiv hSs hFb hKdf

/-- Born-rule measurement probability against a fixed table family and `liveSimOracleFull`. -/
noncomputable def liveSimMeasProb (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (msgEnum : List T.Msg) : ℝ :=
  interactiveProb (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩)
    (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
    (fun _ => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum)

/-- Published public-key hash collision-free predicate (CF-01, Astra CRITICAL-2). -/
def pkHashNoColl {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hPk : T.Pk → BitVec m) : Prop :=
  Function.Injective fun j : Fin M =>
    cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)

/-- Decidability of `pkHashNoColl`. -/
instance instDecidablePkHashNoColl {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m) (hPk : T.Pk → BitVec m) :
    Decidable (pkHashNoColl cfg smp hPk) :=
  letI : DecidableEq T.PkHash := T.decEqPkHash
  inferInstanceAs (Decidable (Function.Injective _))

omit [Fintype T.AeadCt] [Fintype T.Note] in
/-- Shared collision-free truncation bound for any `[0, 1]`-valued `honestFullAvg` integrand. -/
private theorem honestFullAvg_to_noColl_le (cfg : HonestQromConfig T M m)
    (F : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) → LiveFoTbl T m → ℝ)
    (hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1) :
    |honestFullAvg cfg F -
      honestFullAvg cfg (fun smp hCt hPk hFO =>
        if pkHashNoColl cfg smp hPk then F smp hCt hPk hFO else 0)| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let G (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then F smp hCt hPk hFO else 0
  have hG : ∀ smp hCt hPk hFO, 0 ≤ G smp hCt hPk hFO ∧ G smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [G]; split_ifs <;> [exact hF _ _ _ _; exact ⟨le_rfl, zero_le_one⟩]
  rw [honestFullAvg_eq_tsum cfg F hF, honestFullAvg_eq_tsum cfg G hG]
  have hBad_mem : ∀ p : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m,
      0 ≤ (if ¬ pkHashNoColl cfg p.1 p.2.2.1 then (1 : ℝ) else 0) ∧
      (if ¬ pkHashNoColl cfg p.1 p.2.2.1 then (1 : ℝ) else 0) ≤ 1 :=
    fun _ => by split_ifs <;> norm_num
  have hpt : ∀ p : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m,
      |F p.1 p.2.1 p.2.2.1 p.2.2.2 - G p.1 p.2.1 p.2.2.1 p.2.2.2| ≤
      if ¬ pkHashNoColl cfg p.1 p.2.2.1 then (1 : ℝ) else 0 := by
    intro p; dsimp only [G]
    by_cases h : pkHashNoColl cfg p.1 p.2.2.1
    · simp [h]
    · simp only [h, ↓reduceIte, sub_zero, not_false_eq_true]
      rw [abs_of_nonneg (hF _ _ _ _).1]; exact (hF _ _ _ _).2
  refine (abs_pmf_tsum_sub_le_pt_cap (honestFullDist cfg) _ _ _
    (fun p => hF _ _ _ _) (fun p => hG _ _ _ _) hBad_mem hpt).trans ?_
  rw [show (∑' p, (honestFullDist cfg p).toReal *
        (if ¬ pkHashNoColl cfg p.1 p.2.2.1 then (1 : ℝ) else 0)) =
      (((honestFullDist cfg).bind fun p => bernoulliPMF
        (if ¬ pkHashNoColl cfg p.1 p.2.2.1 then (1 : ℝ) else 0)
        (hBad_mem p).1 (hBad_mem p).2) true).toReal by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact tsum_congr fun p => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]]
  unfold honestFullDist honestSampleDist
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun s => ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ s))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  have hP1 : ∑' s, (cfg.secretDist s).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun s => ne_top_of_le_ne_top ENNReal.one_ne_top
      (cfg.secretDist.coe_le_one s), cfg.secretDist.tsum_coe, ENNReal.toReal_one]
  refine ((ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' (PMF.coe_le_one _ true)).trans_eq
        cfg.secretDist.tsum_coe)).tsum_le_tsum (fun s => ?_)
      ((ENNReal.summable_toReal (by rw [cfg.secretDist.tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)).trans_eq
    (by rw [tsum_mul_right, hP1, one_mul])
  rw [ENNReal.toReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hcoll := pubKeyHash_collision_derived_prob_le cfg.alg s cfg.diversifiers
    cfg.diversifiers_injective cfg.codec.toPkHashEquiv cfg.codec.toPkHash_isRegular
  rw [HonestOracleCodec.card_seed_eq cfg.codec, HonestOracleCodec.card_pkHash_eq cfg.codec,
    Nat.cast_pow, Nat.cast_ofNat] at hcoll
  have hdrop : ∀ {α : Type} [Fintype α] [Nonempty α] (x : PMF Bool),
      (uniform α).bind (fun _ => x) = x := fun x => by
    ext u; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul]
  have hinner : ((uniform (T.Div → T.Seed)).bind fun rhoOf =>
      (uniform T.Msg).bind fun _ => (uniform (BitVec m)).bind fun _ =>
      (uniform (BitVec m)).bind fun _ => (uniform (BitVec m)).bind fun _ =>
      (uniform (LiveDivTbl T m)).bind fun _ => (uniform (LiveSsTbl T m)).bind fun _ =>
      (uniform (LiveFbTbl T m)).bind fun _ => (uniform (LiveKdfTbl T m)).bind fun _ =>
      (uniform (T.Ct → BitVec m)).bind fun _ => (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (LiveFoTbl T m)).bind fun _ =>
        bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
          then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true =
    ((uniform (T.Div → T.Seed)).bind fun rhoOf => (uniform (T.Pk → BitVec m)).bind fun hPk =>
        bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
          then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true := by
    congr 1; refine congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf => ?_)
    have hinner1 : ∀ hPk : T.Pk → BitVec m,
        (uniform (LiveFoTbl T m)).bind (fun _ =>
          bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) =
        bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
          then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) :=
      fun hPk => hdrop (bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
        then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    simp_rw [hinner1, hdrop]
  change (((uniform (T.Div → T.Seed)).bind fun rhoOf =>
      (uniform T.Msg).bind fun _ => (uniform (BitVec m)).bind fun _ =>
      (uniform (BitVec m)).bind fun _ => (uniform (BitVec m)).bind fun _ =>
      (uniform (LiveDivTbl T m)).bind fun _ => (uniform (LiveSsTbl T m)).bind fun _ =>
      (uniform (LiveFbTbl T m)).bind fun _ => (uniform (LiveKdfTbl T m)).bind fun _ =>
      (uniform (T.Ct → BitVec m)).bind fun _ => (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (LiveFoTbl T m)).bind fun _ =>
        bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
          then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal ≤ _
  rw [hinner, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  have hrow : ∀ rhoOf : T.Div → T.Seed,
      (((uniform (T.Div → T.Seed)) rhoOf) *
        ((uniform (T.Pk → BitVec m)).bind fun hPk =>
          bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
      ((∑ hPk : T.Pk → BitVec m,
          if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
          then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ)) /
        (Fintype.card (T.Div → T.Seed) : ℝ) := fun rhoOf => by
    rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      pmfBind_bernoulli_true_toReal _ _ (fun _ => by split_ifs <;> norm_num), inv_mul_eq_div]
    refine congrArg (· / _) ?_
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  simp_rw [hrow]
  rw [← Finset.sum_div]
  rw [show (∑ rhoOf : T.Div → T.Seed,
        (∑ hPk : T.Pk → BitVec m,
          if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
          then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ)) /
        (Fintype.card (T.Div → T.Seed) : ℝ) =
      (∑ p : (T.Div → T.Seed) × (T.Pk → BitVec m),
        if ∃ i j : Fin M, i ≠ j ∧
          cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers i)))) =
          cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers j))))
        then (1 : ℝ) else 0) / (Fintype.card ((T.Div → T.Seed) × (T.Pk → BitVec m)) : ℝ) by
      rw [← Finset.sum_div, div_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
        mul_comm (Fintype.card (T.Pk → BitVec m) : ℝ)]
      refine congrArg (· / _) (Finset.sum_congr rfl fun rhoOf _ =>
        Finset.sum_congr rfl fun hPk _ => ?_)
      have hiff : (¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))) ↔
          ∃ i j : Fin M, i ≠ j ∧
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers i)))) =
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))) := by
        simp only [Function.Injective, not_forall, exists_prop]
        exact exists_congr fun i => exists_congr fun j =>
          ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      by_cases h : ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]]
  exact hcoll.trans_eq (by ring)

/-- **Collision-free Honest Game 1** (CF-01): defined directly over `honestFullAvg`. -/
noncomputable def probHonestGame1NoColl (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
    else 0

/-- **Internal collision-free step for Game 1 (CF-01, zero witness).** -/
theorem honest_game1_to_noColl_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    |probHonestGame1 cfg A b - probHonestGame1NoColl cfg A b| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) :=
  honestFullAvg_to_noColl_le cfg _ fun _ _ _ _ =>
    ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩

/-- **Honest Game 2 (CF-02):** secret-free `liveSimOracleFull` receiving the **consistent**
programmed tables `(programHSs, programHFO, programHKdf)`. -/
noncomputable def probHonestGame2 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk (smp.programHFO cfg hPk hFO)
        (smp.programHKdf cfg) msgEnum)

/-- **Collision-free Honest Game 2** (CF-01, Astra CRITICAL-2): matches `probHonestGame1NoColl`'s
`pkHashNoColl` restriction symmetrically. -/
noncomputable def probHonestGame2NoColl (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
          smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk (smp.programHFO cfg hPk hFO)
          (smp.programHKdf cfg) msgEnum)
    else 0

/-- **Internal collision-free step for Game 2 (CF-01, zero witness).** -/
theorem honest_game2_to_noColl_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    |probHonestGame2 cfg A msgEnum b - probHonestGame2NoColl cfg A msgEnum b| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) :=
  honestFullAvg_to_noColl_le cfg _ fun _ _ _ _ =>
    ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩

/-- **Honest Game 2.25 (CF-02):** `A` still has `(programHSs, programHFO, programHKdf)`, while
`liveSimOracleFull` receives unprogrammed `(hSs, hFO)` (and still `programHKdf`). -/
noncomputable def probHonestGame225 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)

/-- **Honest Game 2.5:** `(r*, ss*)` decoupled; `k*` still programmed at its challenge point
in both `A`'s `.H_KDF` oracle and `liveSimOracleFull`. -/
noncomputable def probHonestGame25 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame25Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)

/-- **Honest Game 2.75 (CF-02):** `(r*, ss*)` decoupled; `A`'s `.H_KDF` oracle still has
`programHKdf`, while `liveSimOracleFull` uses unprogrammed `hKdf`. -/
noncomputable def probHonestGame275 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame25Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)

/-- **Honest Game 3:** all challenge points `(r*, ss*, k*)` decoupled from all seven oracles
and from `liveSimOracleFull`. -/
noncomputable def probHonestGame3 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame3Tables hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)

/-- Exact outer-averaged probability of `H_ct(q.ctX) = H_ct(ct*)` (second-preimage event) or
unprogrammed `H_FO(m*, h_{j*})` encrypting to `q.ctX` in `liveSimOracleFull` during Game
`2 → 2.25` (CF-02). -/
noncomputable def honestCtCollProb (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : DecidableEq T.Ct := T.decEqCt
  honestFullAvg cfg fun smp hCt hPk hFO =>
    transcriptHitProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)
      (fun q => (q.ctX ≠ smp.challengeCt cfg ∧ hCt q.ctX = hCt (smp.challengeCt cfg)) ∨
        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey cfg hPk)))
          (smp.challengePk cfg) smp.mStar = q.ctX)

/-- Set of candidate shared secrets evaluated by `liveSimOracleFull` on a non-challenge query `q`
with `q.epk = cfg.epkStar`. -/
def simCandSsSet (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hPk : T.Pk → BitVec m)
    (hFO : LiveFoTbl T m) (msgEnum : List T.Msg) (q : DecapQuery T) :
    Finset T.SharedSecret :=
  letI : DecidableEq T.Ct := T.decEqCt; letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  ((List.finRange M).flatMap fun j => msgEnum.filterMap fun msg =>
    let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
    if cfg.alg.pkeEncrypt r (pubKeys j) msg = q.ctX then
      some (cfg.codec.toSharedSecretEquiv (hSs (msg, cfg.codec.toCtHashEquiv (hCt q.ctX))))
    else none).toFinset

/-- **Hop 2.75 → 3 (CF-02, proved 100% internally, zero witness).**
Because `liveSimOracleFull` in Game 2.75 and Game 3 uses unprogrammed `hKdf`, `ss*` appears
only in `A`'s `.H_KDF` oracle on the hidden fiber `t.2.2 = ss*`. -/
theorem live_game275_to_game3_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    |probHonestGame275 cfg A msgEnum b - probHonestGame3 cfg A msgEnum b| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let F275 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame25Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)
  let F3 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame3Tables hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)
  have h275 : ∀ smp hCt hPk hFO, 0 ≤ F275 smp hCt hPk hFO ∧ F275 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have h3 : ∀ smp hCt hPk hFO, 0 ≤ F3 smp hCt hPk hFO ∧ F3 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  rw [show probHonestGame275 cfg A msgEnum b = honestFullAvg cfg F275 from rfl,
    show probHonestGame3 cfg A msgEnum b = honestFullAvg cfg F3 from rfl,
    honestFullAvg_eq_bind_bernoulli cfg F275 h275 (honestCtxNoSsDist cfg) _
      (honestFullDist_eq_ctxNoSs_bind cfg),
    honestFullAvg_eq_bind_bernoulli cfg F3 h3 (honestCtxNoSsDist cfg) _
      (honestFullDist_eq_ctxNoSs_bind cfg)]
  refine abs_pmf_tsum_sub_le_cap (honestCtxNoSsDist cfg) _ _ _
    (fun ctx => by
      rw [PMF.map, PMF.bind_bind]
      simp_rw [Function.comp_apply, PMF.pure_bind]
      rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => h275 _ _ _ _)]
      exact ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (h275 _ _ _ _).1,
        (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h275 _ _ _ _).2).trans_eq
          (pmf_sum_toReal_eq_one _)⟩)
    (fun ctx => by
      rw [PMF.map, PMF.bind_bind]
      simp_rw [Function.comp_apply, PMF.pure_bind]
      rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => h3 _ _ _ _)]
      exact ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (h3 _ _ _ _).1,
        (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h3 _ _ _ _).2).trans_eq
          (pmf_sum_toReal_eq_one _)⟩)
    fun ctx => ?_
  let smp0 := ctx.withSs (0#m)
  let pv := honestView cfg smp0 b
  let B := A.toInteractiveQAlg pv
  let O := fun _ : Fin qD => liveSimOracleFull cfg (fun j => (smp0.pubKeys cfg j).2)
    (smp0.challengeCt cfg) smp0.hDiv ctx.hCt smp0.hSs smp0.hFb ctx.hPk ctx.hFO smp0.hKdf msgEnum
  let H_rest := dropOracle (smp0.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO) .H_KDF
  let G_kdf (ss : T.SharedSecret) : LiveKdfTbl T m :=
    (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg
  have hl : ((((uniform T.SharedSecret).map fun ss =>
        (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)).bind
      fun p => bernoulliPMF (F275 p.1 p.2.1 p.2.2.1 p.2.2.2) (h275 _ _ _ _).1 (h275 _ _ _ _).2)
        true).toReal =
      (∑ ss : T.SharedSecret, interactiveProb B (mergeTables .H_KDF H_rest (G_kdf ss)) O) /
        (Fintype.card T.SharedSecret : ℝ) := by
    rw [PMF.map, PMF.bind_bind]; simp_rw [Function.comp_apply, PMF.pure_bind]
    rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => h275 _ _ _ _)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum,
      inv_mul_eq_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun ss _ => ?_)
    have htbl : mergeTables .H_KDF H_rest (G_kdf ss) =
        (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).honestGame25Tables cfg
          ctx.hCt ctx.hPk ctx.hFO :=
      funext fun i => by cases i <;> simp [mergeTables, H_rest, dropOracle, G_kdf,
        HonestSample.honestGame25Tables, HonestSample.honestGame3Tables, HonestCtxNoSs.withSs, smp0]
    rw [htbl]; rfl
  have hr : ((((uniform T.SharedSecret).map fun ss =>
        (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)).bind
      fun p => bernoulliPMF (F3 p.1 p.2.1 p.2.2.1 p.2.2.2) (h3 _ _ _ _).1 (h3 _ _ _ _).2)
        true).toReal =
      interactiveProb B (mergeTables .H_KDF H_rest ctx.hKdf) O := by
    rw [PMF.map, PMF.bind_bind]; simp_rw [Function.comp_apply, PMF.pure_bind]
    rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => h3 _ _ _ _)]
    have hconst : ∀ ss : T.SharedSecret,
        F3 (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO =
        interactiveProb B (mergeTables .H_KDF H_rest ctx.hKdf) O := fun ss => by
      have htbl : mergeTables .H_KDF H_rest ctx.hKdf =
          (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).honestGame3Tables
            ctx.hCt ctx.hPk ctx.hFO :=
        funext fun i => by cases i <;> simp [mergeTables, H_rest, dropOracle,
          HonestSample.honestGame3Tables, HonestCtxNoSs.withSs, smp0]
      rw [htbl]; rfl
    simp_rw [hconst, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  rw [hl, hr, singleOracle_avg_gap_eq B .H_KDF H_rest O G_kdf ctx.hKdf _ _
    (fun _ => rfl) rfl]
  have hk := kdf_hidden_fiber_prob_le (projectToSingleOracle B .H_KDF H_rest O)
    G_kdf ctx.hKdf (projectOutProj_isProj B .H_KDF O) fun ss t ht => by
      refine programAt_ne (fun heq => ht ?_) _ _
      have := congrArg (fun x : LiveKdfDom T => x.2.2) heq
      simpa [HonestSample.challengeKdfKey, HonestSample.ssStar, HonestCtxNoSs.withSs] using this
  have hcard : (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) = (2 ^ m : ℝ) := by
    rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat]
  exact hk.trans_eq (by rw [hcard]; rfl)

/-- **Hop 2.5 → 2.75 (CF-02): explicit accounting for `liveSimOracleFull`'s classical `H_KDF`
evaluations.** Defeats Astra/Carbon's 1-bit C-2 counterexample (`M = 1, m = 1, q_KDF = 0, q_D = 1`
yields `≤ 1/2` when `matchCap = 1`, never `0`). -/
theorem live_game25_to_game275_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) (matchCap : ℕ)
    (hMatchCap : ∀ (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) (q : DecapQuery T), q.ctX ≠ smp.challengeCt cfg →
      (simCandSsSet cfg (fun j => (smp.pubKeys cfg j).2) hCt smp.hSs hPk hFO msgEnum q).card ≤
        matchCap) :
    |probHonestGame25 cfg A msgEnum b - probHonestGame275 cfg A msgEnum b| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) +
        (qD : ℝ) * (matchCap : ℝ) / (2 ^ m : ℝ) := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let F25 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame25Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)
  let F275 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame25Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)
  have h25 : ∀ smp hCt hPk hFO, 0 ≤ F25 smp hCt hPk hFO ∧ F25 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have h275 : ∀ smp hCt hPk hFO, 0 ≤ F275 smp hCt hPk hFO ∧ F275 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  rw [show probHonestGame25 cfg A msgEnum b = honestFullAvg cfg F25 from rfl,
    show probHonestGame275 cfg A msgEnum b = honestFullAvg cfg F275 from rfl,
    honestFullAvg_eq_bind_bernoulli cfg F25 h25 (honestCtxNoSsDist cfg) _
      (honestFullDist_eq_ctxNoSs_bind cfg),
    honestFullAvg_eq_bind_bernoulli cfg F275 h275 (honestCtxNoSsDist cfg) _
      (honestFullDist_eq_ctxNoSs_bind cfg)]
  refine abs_pmf_tsum_sub_le_cap (honestCtxNoSsDist cfg) _ _ _
    (fun ctx => by
      rw [show (uniform T.SharedSecret).map (fun ss =>
          (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform T.SharedSecret).bind fun ss =>
          PMF.pure (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
        PMF.bind_bind]; simp_rw [PMF.pure_bind]
      rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => h25 _ _ _ _)]
      exact ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (h25 _ _ _ _).1,
        (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h25 _ _ _ _).2).trans_eq
          (pmf_sum_toReal_eq_one _)⟩)
    (fun ctx => by
      rw [show (uniform T.SharedSecret).map (fun ss =>
          (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform T.SharedSecret).bind fun ss =>
          PMF.pure (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
        PMF.bind_bind]; simp_rw [PMF.pure_bind]
      rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => h275 _ _ _ _)]
      exact ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (h275 _ _ _ _).1,
        (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h275 _ _ _ _).2).trans_eq
          (pmf_sum_toReal_eq_one _)⟩)
    fun ctx => ?_
  rw [show (uniform T.SharedSecret).map (fun ss =>
          (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform T.SharedSecret).bind fun ss =>
          PMF.pure (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
    PMF.bind_bind, PMF.bind_bind]
  simp_rw [PMF.pure_bind]
  rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => h25 _ _ _ _),
    pmfBind_bernoulli_true_toReal _ _ (fun ss => h275 _ _ _ _)]
  simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, inv_mul_eq_div, ← Finset.mul_sum, inv_mul_eq_div]
  let smp0 := ctx.withSs (0#m)
  let pv := honestView cfg smp0 b
  let B := A.toInteractiveQAlg pv
  let O_guard := liveSimOracleFull cfg (fun j => (smp0.pubKeys cfg j).2) (smp0.challengeCt cfg)
    smp0.hDiv ctx.hCt smp0.hSs smp0.hFb ctx.hPk ctx.hFO smp0.hKdf msgEnum
  let Bad (ss : T.SharedSecret) (q : DecapQuery T) : Prop :=
    q.ctX ≠ smp0.challengeCt cfg ∧ q.epk = cfg.epkStar ∧
      ss ∈ simCandSsSet cfg (fun j => (smp0.pubKeys cfg j).2) ctx.hCt smp0.hSs ctx.hPk ctx.hFO
        msgEnum q
  have hagree : ∀ (ss : T.SharedSecret) (q : DecapQuery T), ¬ Bad ss q →
      liveSimOracleFull cfg (fun j => (smp0.pubKeys cfg j).2) (smp0.challengeCt cfg)
        smp0.hDiv ctx.hCt smp0.hSs smp0.hFb ctx.hPk ctx.hFO
        ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg) msgEnum q =
      O_guard q := by
    intro ss q hnb
    dsimp only [O_guard]
    unfold liveSimOracleFull
    by_cases hct : q.ctX = smp0.challengeCt cfg
    · rw [ite_eq_left hct, ite_eq_left hct]
    · simp only [hct, ↓reduceIte, simDecapU12FromDB]
      have hlookup : ∀ (j : Fin M) (msg : T.Msg), msg ∈ msgEnum →
          cfg.alg.pkeEncrypt
            (cfg.codec.toFoRandEquiv
              (ctx.hFO (msg, cfg.codec.toPkHashEquiv (ctx.hPk (smp0.pubKeys cfg j).2))))
            (smp0.pubKeys cfg j).2 msg = q.ctX →
          (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg
            (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
              cfg.codec.toSharedSecretEquiv (ctx.hSs (msg, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX)))) =
          ctx.hKdf
            (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
              cfg.codec.toSharedSecretEquiv (ctx.hSs (msg, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX)))) := by
        intro j msg hmsg henc
        refine programAt_ne (fun heq => hnb ⟨hct, (Prod.mk.inj (Prod.mk.inj heq).2).1, ?_⟩) _ _
        have hss_eq := (Prod.mk.inj (Prod.mk.inj heq).2).2
        simp only [HonestSample.ssStar, HonestCtxNoSs.withSs,
          Equiv.apply_symm_apply] at hss_eq
        simp only [simCandSsSet, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap]
        exact ⟨j, List.mem_finRange j, msg, hmsg, by
          change (if cfg.alg.pkeEncrypt _ _ _ = q.ctX then _ else none) = some ss
          rw [ite_eq_left henc]
          exact congrArg some hss_eq⟩
      have hcand : findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
            (fun j => (cfg.diversifiers j, (smp0.pubKeys cfg j).2)) cfg.ivkC
            (cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
              ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)))
            (fun x => some (ctx.hFO x)) q msgEnum =
          findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
            (fun j => (cfg.diversifiers j, (smp0.pubKeys cfg j).2)) cfg.ivkC
            (cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
              ctx.hKdf))
            (fun x => some (ctx.hFO x)) q msgEnum := by
        have hloop : ∀ (j : Fin M) (ms : List T.Msg), (∀ msg ∈ ms, msg ∈ msgEnum) →
            matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
              (fun j => (cfg.diversifiers j, (smp0.pubKeys cfg j).2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)))
              (fun x => some (ctx.hFO x)) q j ms =
            matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
              (fun j => (cfg.diversifiers j, (smp0.pubKeys cfg j).2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                ctx.hKdf))
              (fun x => some (ctx.hFO x)) q j ms := fun j ms hsub => by
          induction ms with
          | nil => rfl
          | cons hd tl ih =>
            unfold matchDbMsg?
            have hih := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
            by_cases henc : cfg.alg.pkeEncrypt
                (cfg.codec.toFoRandEquiv
                  (ctx.hFO (hd, cfg.codec.toPkHashEquiv (ctx.hPk (smp0.pubKeys cfg j).2))))
                (smp0.pubKeys cfg j).2 hd = q.ctX
            · have hk_eq := congrArg cfg.codec.toAeadKeyEquiv
                (hlookup j hd (hsub hd List.mem_cons_self) henc)
              have hct' : cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                    ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)) .H_ct q.ctX =
                  cfg.codec.toCtHashEquiv (ctx.hCt q.ctX) := rfl
              have hpk' : cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                    ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)) .H_pk
                    (smp0.pubKeys cfg j).2 =
                  cfg.codec.toPkHashEquiv (ctx.hPk (smp0.pubKeys cfg j).2) := rfl
              have hss' : cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                    ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)) .H_ss
                    (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX)) =
                  cfg.codec.toSharedSecretEquiv (ctx.hSs (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX))) := rfl
              have hk' : cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                    ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)) .H_KDF
                    (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                      cfg.codec.toSharedSecretEquiv (ctx.hSs (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX)))) =
                  cfg.codec.toAeadKeyEquiv (ctx.hKdf
                    (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                      cfg.codec.toSharedSecretEquiv (ctx.hSs (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX))))) :=
                hk_eq
              simp only [hpk', hct', hss', hk', show cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs
                  ctx.hFb ctx.hPk ctx.hFO ctx.hKdf) .H_pk (smp0.pubKeys cfg j).2 =
                  cfg.codec.toPkHashEquiv (ctx.hPk (smp0.pubKeys cfg j).2) from rfl,
                show cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                  ctx.hKdf) .H_ct q.ctX = cfg.codec.toCtHashEquiv (ctx.hCt q.ctX) from rfl,
                show cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                  ctx.hKdf) .H_ss (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX)) =
                  cfg.codec.toSharedSecretEquiv (ctx.hSs (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX))) from rfl,
                show cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                  ctx.hKdf) .H_KDF (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                    cfg.codec.toSharedSecretEquiv (ctx.hSs (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX)))) =
                  cfg.codec.toAeadKeyEquiv (ctx.hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                    cfg.codec.toSharedSecretEquiv (ctx.hSs (hd, cfg.codec.toCtHashEquiv (ctx.hCt q.ctX))))) from rfl,
                henc, ↓reduceIte, hih]
            · simp only [show cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                  ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)) .H_pk
                  (smp0.pubKeys cfg j).2 = cfg.codec.toPkHashEquiv (ctx.hPk (smp0.pubKeys cfg j).2) from rfl,
                show cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                  ctx.hKdf) .H_pk (smp0.pubKeys cfg j).2 =
                  cfg.codec.toPkHashEquiv (ctx.hPk (smp0.pubKeys cfg j).2) from rfl,
                henc, ↓reduceIte, hih]
        have hgo : ∀ js : List (Fin M),
            findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
              (fun j => (cfg.diversifiers j, (smp0.pubKeys cfg j).2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)))
              (fun x => some (ctx.hFO x)) q msgEnum js =
            findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
              (fun j => (cfg.diversifiers j, (smp0.pubKeys cfg j).2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk ctx.hFO
                ctx.hKdf))
              (fun x => some (ctx.hFO x)) q msgEnum js := fun js => by
          induction js with
          | nil => rfl
          | cons j js ih =>
            simp only [findDbCandidateAux?, hloop j msgEnum (fun _ h => h), ih]
        exact hgo (List.finRange M)
      have hcand' := hcand
      dsimp only [smp0, HonestCtxNoSs.withSs] at hcand' ⊢
      rw [hcand']
  -- Step 1: bound |avg_{ss} (F25 - F275)| by avg_{ss} transcriptHitProb(programHKdf, O_guard, Bad ss)
  let H_rest := dropOracle (smp0.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO) .H_KDF
  let G_kdf (ss : T.SharedSecret) : LiveKdfTbl T m :=
    (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg
  have hstep1 :
      |(∑ ss : T.SharedSecret, F25 (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss))
          ctx.hCt ctx.hPk ctx.hFO) / (Fintype.card T.SharedSecret : ℝ) -
        (∑ ss : T.SharedSecret, F275 (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss))
          ctx.hCt ctx.hPk ctx.hFO) / (Fintype.card T.SharedSecret : ℝ)| ≤
      (∑ ss : T.SharedSecret, transcriptHitProb B (mergeTables .H_KDF H_rest (G_kdf ss))
        (fun _ => O_guard) (Bad ss)) / (Fintype.card T.SharedSecret : ℝ) := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos (show (0 : ℝ) < (Fintype.card T.SharedSecret : ℝ) from Nat.cast_pos.mpr Fintype.card_pos)]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ss _ => ?_)) (Nat.cast_nonneg _)
    have htbl : mergeTables .H_KDF H_rest (G_kdf ss) =
        (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).honestGame25Tables cfg
          ctx.hCt ctx.hPk ctx.hFO :=
      funext fun i => by cases i <;> simp [mergeTables, H_rest, dropOracle, G_kdf,
        HonestSample.honestGame25Tables, HonestSample.honestGame3Tables, HonestCtxNoSs.withSs, smp0]
    rw [htbl]
    exact interactiveProb_sub_guarded_le_transcriptHitProb B _ _ O_guard (Bad ss) (hagree ss)
  -- Step 2: replace `programHKdf` by `hKdf` inside `transcriptHitProb` via family-projector O2H
  let B_bad (ss : T.SharedSecret) :
      InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T)
        (U12Outcome T.Note) qD :=
    { B with
      outProj := fun τ => if ∃ r : Fin qD, Bad ss (τ r).1 then LinearMap.id else 0
      outProj_isProj := fun τ => by
        by_cases h : ∃ r : Fin qD, Bad ss (τ r).1
        · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
        · simp only [h, ↓reduceIte]; exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩ }
  have htx_eq : ∀ (ss : T.SharedSecret) (tbl : LiveTables T m),
      transcriptHitProb B tbl (fun _ => O_guard) (Bad ss) =
        interactiveProb (B_bad ss) tbl (fun _ => O_guard) := fun ss tbl => by
    have hbr : ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → DecapQuery T),
        branchStateAux (B_bad ss) tbl (fun _ => O_guard) r hr qs =
          branchStateAux B tbl (fun _ => O_guard) r hr qs := fun r => by
      induction r with
      | zero => intro _ _; rfl
      | succ r ih =>
        intro hr qs
        simp only [branchStateAux, ih (Nat.le_of_succ_le hr), B_bad]
    unfold transcriptHitProb interactiveProb
    refine Finset.sum_congr rfl fun qs _ => ?_
    have hcond : (∃ r : Fin qD, Bad ss (realizeTranscript (le_refl qD) (fun _ => O_guard) qs r).1) ↔
        ∃ r : Fin qD, Bad ss (qs r) := Iff.rfl
    by_cases h : ∃ r : Fin qD, Bad ss (qs r)
    · simp only [h, ↓reduceIte, B_bad, hcond.mpr h, LinearMap.id_apply, measProb,
        runInteractiveQAlg, hbr qD (le_refl qD) qs]
    · simp only [h, ↓reduceIte, B_bad, show ¬ ∃ r : Fin qD, Bad ss
        (realizeTranscript (le_refl qD) (fun _ => O_guard) qs r).1 from h,
        LinearMap.zero_apply, measProb, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  let A_kdf := projectToSingleOracle B .H_KDF H_rest (fun _ => O_guard)
  have hstep2 :
      (∑ ss : T.SharedSecret, transcriptHitProb B (mergeTables .H_KDF H_rest (G_kdf ss))
          (fun _ => O_guard) (Bad ss)) / (Fintype.card T.SharedSecret : ℝ) -
        (∑ ss : T.SharedSecret, transcriptHitProb B (mergeTables .H_KDF H_rest ctx.hKdf)
          (fun _ => O_guard) (Bad ss)) / (Fintype.card T.SharedSecret : ℝ) ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have h1 : (∑ ss : T.SharedSecret,
          (transcriptHitProb B (mergeTables .H_KDF H_rest (G_kdf ss)) (fun _ => O_guard) (Bad ss) -
            transcriptHitProb B (mergeTables .H_KDF H_rest ctx.hKdf) (fun _ => O_guard) (Bad ss))) /
          (Fintype.card T.SharedSecret : ℝ) ≤
        (∑ ss : T.SharedSecret,
          |transcriptHitProb B (mergeTables .H_KDF H_rest (G_kdf ss)) (fun _ => O_guard) (Bad ss) -
            transcriptHitProb B (mergeTables .H_KDF H_rest ctx.hKdf) (fun _ => O_guard) (Bad ss)|) /
          (Fintype.card T.SharedSecret : ℝ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (Fintype.card T.SharedSecret : ℝ) from
        Nat.cast_pos.mpr Fintype.card_pos)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    refine h1.trans ?_
    have hfam := quantum_hidden_fiber_with_prob_family_le A_kdf (fun t => t.2.2)
      (fun ss => bitVecXorOracle (G_kdf ss)) (bitVecXorOracle ctx.hKdf)
      (fun ss => projectOutProj (B_bad ss) .H_KDF (fun _ => O_guard))
      (fun ss => bitVecXorOracle_isUnitary (G_kdf ss)) (bitVecXorOracle_isUnitary ctx.hKdf)
      (fun ss => projectOutProj_isProj (B_bad ss) .H_KDF (fun _ => O_guard))
      (fun ss => bitVecXorOracle_agrees_outside fun t ht =>
        programAt_ne (fun heq => ht (by
          have := congrArg (fun x : LiveKdfDom T => x.2.2) heq
          simpa [HonestSample.challengeKdfKey, HonestSample.ssStar, HonestCtxNoSs.withSs] using this)) _ _)
    have hcard : (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) = (2 ^ m : ℝ) := by
      rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat]
    have hproj_eq : ∀ ss : T.SharedSecret,
        projectToSingleOracle (B_bad ss) .H_KDF H_rest (fun _ => O_guard) = A_kdf := fun ss => by
      let R := singleOracleRouter (W := W) (Q := DecapQuery T) (qD := qD) XiphosOracleId.H_KDF H_rest (fun _ => 0#m)
      have hcb : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (B.sched r).length),
          compileBlockRoutedAux (B_bad ss) (fun _ => O_guard) R r n hn =
            compileBlockRoutedAux B (fun _ => O_guard) R r n hn := fun r n => by
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          show compileBlockRoutedAux (B_bad ss) (fun _ => O_guard) R r n (Nat.le_of_succ_le hn) ++ _ ++ _ =
            compileBlockRoutedAux B (fun _ => O_guard) R r n (Nat.le_of_succ_le hn) ++ _ ++ _
          rw [ih (Nat.le_of_succ_le hn)]; rfl
      have hca : ∀ (r : ℕ) (hr : r ≤ qD),
          compileRoutedAux (B_bad ss) (fun _ => O_guard) R r hr =
            compileRoutedAux B (fun _ => O_guard) R r hr := fun r => by
        induction r with
        | zero => intro _; exact hcb ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _)
        | succ r ih =>
          intro hr
          show compileRoutedAux (B_bad ss) (fun _ => O_guard) R r (Nat.le_of_succ_le hr) ++ _ ++ _ =
            compileRoutedAux B (fun _ => O_guard) R r (Nat.le_of_succ_le hr) ++ _ ++ _
          rw [ih (Nat.le_of_succ_le hr)]
          exact congrArg _ (hcb ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _))
      dsimp only [projectToSingleOracle, A_kdf]
      congr 1
      have hca' := hca qD (le_refl qD)
      have hgen : ∀ (l₁ l₂ : List (FlatStep (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)))
          (h : l₁ = l₂) (n : ℕ) (h₁ : n = countTarget l₁ + 1) (h₂ : n = countTarget l₂ + 1) (k : Fin n),
          foldUnitaries l₁ (k.cast h₁) = foldUnitaries l₂ (k.cast h₂) := by
        intro l₁ l₂ h; subst h; intro n h₁ h₂ k; rfl
      funext k
      exact congrArg (conjUnitary (splitPurifiedEquiv (xiphosQDom T) (fun _ => m) W
        (DecapQuery T) qD XiphosOracleId.H_KDF)) (hgen _ _ hca' _ _ _ k)
    have hsum_eq : (∑ ss : T.SharedSecret,
          |transcriptHitProb B (mergeTables .H_KDF H_rest (G_kdf ss)) (fun _ => O_guard) (Bad ss) -
            transcriptHitProb B (mergeTables .H_KDF H_rest ctx.hKdf) (fun _ => O_guard) (Bad ss)|) =
        ∑ ss : T.SharedSecret,
          |measProb (projectOutProj (B_bad ss) .H_KDF (fun _ => O_guard))
              (runQAlgWith A_kdf (bitVecXorOracle (G_kdf ss))) -
            measProb (projectOutProj (B_bad ss) .H_KDF (fun _ => O_guard))
              (runQAlgWith A_kdf (bitVecXorOracle ctx.hKdf))| :=
      Finset.sum_congr rfl fun ss _ => by
        rw [htx_eq ss _, htx_eq ss _,
          ← measProb_projectToSingleOracle_eq_interactiveProb (B_bad ss) .H_KDF H_rest (fun _ => O_guard) (G_kdf ss),
          ← measProb_projectToSingleOracle_eq_interactiveProb (B_bad ss) .H_KDF H_rest (fun _ => O_guard) ctx.hKdf,
          hproj_eq ss]
        rfl
    rw [hsum_eq]
    have hq_eq : totalQueryCount B.sched .H_KDF = A.qRO .H_KDF := rfl
    exact hfam.trans_eq (by rw [hq_eq, hcard])
  -- Step 3: under `hKdf`, `ss*` is independent of the transcript; union bound gives `qD * matchCap / 2^m`
  have hstep3 :
      (∑ ss : T.SharedSecret, transcriptHitProb B (mergeTables .H_KDF H_rest ctx.hKdf)
        (fun _ => O_guard) (Bad ss)) / (Fintype.card T.SharedSecret : ℝ) ≤
      (qD : ℝ) * (matchCap : ℝ) / (2 ^ m : ℝ) := by
    have hcard : (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) = (2 ^ m : ℝ) := by
      rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat]
    have hper_qs : ∀ qs : Fin qD → DecapQuery T,
        (∑ ss : T.SharedSecret, if ∃ r : Fin qD, Bad ss (qs r) then (1 : ℝ) else 0) /
          (Fintype.card T.SharedSecret : ℝ) ≤ (qD : ℝ) * (matchCap : ℝ) / (2 ^ m : ℝ) := fun qs => by
      rw [hcard]
      calc (∑ ss : T.SharedSecret, if ∃ r : Fin qD, Bad ss (qs r) then (1 : ℝ) else 0) / (2 ^ m : ℝ)
          ≤ (∑ r : Fin qD, ∑ ss : T.SharedSecret, if Bad ss (qs r) then (1 : ℝ) else 0) / (2 ^ m : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [Finset.sum_comm]
              refine Finset.sum_le_sum fun ss _ => ?_
              by_cases h : ∃ r : Fin qD, Bad ss (qs r)
              · rcases h with ⟨r₀, hr₀⟩
                rw [ite_eq_left ⟨r₀, hr₀⟩]
                exact (ite_eq_left hr₀).symm.trans_le
                  (Finset.single_le_sum (f := fun r => if Bad ss (qs r) then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r₀))
              · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        _ ≤ (∑ _r : Fin qD, (matchCap : ℝ)) / (2 ^ m : ℝ) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) (by positivity)
              by_cases hct : (qs r).ctX ≠ smp0.challengeCt cfg
              · calc (∑ ss : T.SharedSecret, if Bad ss (qs r) then (1 : ℝ) else 0)
                    ≤ ∑ ss : T.SharedSecret,
                        if ss ∈ simCandSsSet cfg (fun j => (smp0.pubKeys cfg j).2)
                            ctx.hCt smp0.hSs ctx.hPk ctx.hFO msgEnum (qs r)
                        then (1 : ℝ) else 0 :=
                      Finset.sum_le_sum fun ss _ => by
                        by_cases hb : Bad ss (qs r)
                        · simp [hb, hb.2.2]
                        · simp only [hb, ↓reduceIte]; split_ifs <;> norm_num
                  _ = ((simCandSsSet cfg (fun j => (smp0.pubKeys cfg j).2)
                          ctx.hCt smp0.hSs ctx.hPk ctx.hFO msgEnum (qs r)).card : ℝ) := by
                        simp
                  _ ≤ (matchCap : ℝ) := Nat.cast_le.mpr (hMatchCap smp0 ctx.hCt ctx.hPk ctx.hFO (qs r) hct)
              · simp [Bad, hct]
        _ = (qD : ℝ) * (matchCap : ℝ) / (2 ^ m : ℝ) := by simp [Finset.sum_const]
    calc (∑ ss : T.SharedSecret, transcriptHitProb B (mergeTables .H_KDF H_rest ctx.hKdf)
            (fun _ => O_guard) (Bad ss)) / (Fintype.card T.SharedSecret : ℝ)
        = ∑ qs : Fin qD → DecapQuery T,
            ‖branchStateAux B (mergeTables .H_KDF H_rest ctx.hKdf) (fun _ => O_guard)
              qD (le_refl qD) qs‖ ^ 2 *
            ((∑ ss : T.SharedSecret, if ∃ r : Fin qD, Bad ss (qs r) then (1 : ℝ) else 0) /
              (Fintype.card T.SharedSecret : ℝ)) := by
          unfold transcriptHitProb; rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun qs _ => ?_
          rw [mul_div_assoc', Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun ss _ => by split_ifs <;> ring
      _ ≤ ∑ qs : Fin qD → DecapQuery T,
            ‖branchStateAux B (mergeTables .H_KDF H_rest ctx.hKdf) (fun _ => O_guard)
              qD (le_refl qD) qs‖ ^ 2 * ((qD : ℝ) * (matchCap : ℝ) / (2 ^ m : ℝ)) :=
          Finset.sum_le_sum fun qs _ => mul_le_mul_of_nonneg_left (hper_qs qs) (sq_nonneg _)
      _ = (qD : ℝ) * (matchCap : ℝ) / (2 ^ m : ℝ) := by
          rw [← Finset.sum_mul, sum_norm_sq_branchStateAux, one_mul]
  linarith

/-- **Hop 2 → 2.25 (CF-02, proved internally, zero hypothesis):** replacing programmed
`(programHSs, programHFO)` inside `liveSimOracleFull` with unprogrammed `(hSs, hFO)` charges
only the published-key hash collision rate and the explicit `honestCtCollProb` event. -/
theorem live_game2_to_game225_ctColl_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    |probHonestGame2 cfg A msgEnum b - probHonestGame225 cfg A msgEnum b| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) + honestCtCollProb cfg A msgEnum b := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Div := T.decEqDiv
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let F2 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk (smp.programHFO cfg hPk hFO)
        (smp.programHKdf cfg) msgEnum)
  let F225 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)
  let Hit (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    transcriptHitProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)
      (fun q => (q.ctX ≠ smp.challengeCt cfg ∧ hCt q.ctX = hCt (smp.challengeCt cfg)) ∨
        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey cfg hPk)))
          (smp.challengePk cfg) smp.mStar = q.ctX)
  let Coll (smp : HonestSample T m) (hPk : T.Pk → BitVec m) : ℝ :=
    if ¬ Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) then 1 else 0
  have hF2 : ∀ smp hCt hPk hFO, 0 ≤ F2 smp hCt hPk hFO ∧ F2 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have hF225 : ∀ smp hCt hPk hFO, 0 ≤ F225 smp hCt hPk hFO ∧ F225 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have hHit : ∀ smp hCt hPk hFO, 0 ≤ Hit smp hCt hPk hFO ∧ Hit smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity,
      (Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]).trans_eq
        (sum_norm_sq_branchStateAux _ _ _ _ _)⟩
  have hColl_mem : ∀ smp hPk, 0 ≤ Coll smp hPk ∧ Coll smp hPk ≤ 1 :=
    fun _ _ => by dsimp only [Coll]; split_ifs <;> norm_num
  have hpt : ∀ smp hCt hPk hFO, |F2 smp hCt hPk hFO - F225 smp hCt hPk hFO| ≤
      Coll smp hPk + Hit smp hCt hPk hFO := fun smp hCt hPk hFO => by
    by_cases hnc : Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))
    · simp only [Coll, hnc, not_true_eq_false, ↓reduceIte, zero_add]
      refine interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ fun q hnb => ?_
      have hctne : q.ctX ≠ smp.challengeCt cfg → hCt q.ctX ≠ hCt (smp.challengeCt cfg) :=
        fun h1 h2 => hnb (Or.inl ⟨h1, h2⟩)
      have hfne : cfg.alg.pkeEncrypt
          (cfg.codec.toFoRandEquiv (hFO (smp.challengeFoKey cfg hPk)))
          (smp.challengePk cfg) smp.mStar ≠ q.ctX :=
        fun h => hnb (Or.inr h)
      rw [liveSimOracleFull_programHFO_eq_of_noColl cfg smp hCt (smp.programHSs cfg hCt)
        smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum q hnc hfne]
      unfold liveSimOracleFull
      by_cases hct : q.ctX = smp.challengeCt cfg
      · simp [hct]
      · simp only [hct, ↓reduceIte, simDecapU12FromDB]
        have hss_eq : ∀ msg : T.Msg,
            smp.programHSs cfg hCt (msg, cfg.codec.toCtHashEquiv (hCt q.ctX)) =
            smp.hSs (msg, cfg.codec.toCtHashEquiv (hCt q.ctX)) := fun msg =>
          programAt_ne (fun heq => hctne hct (cfg.codec.toCtHashEquiv.injective (Prod.mk.inj heq).2)) _ _
        have hloop : ∀ (j : Fin M) (ms : List T.Msg),
            matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
              (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk hFO (smp.programHKdf cfg)))
              (fun x => some (hFO x)) q j ms =
            matchDbMsg? cfg.alg cfg.codec.toFoRandEquiv
              (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg)))
              (fun x => some (hFO x)) q j ms := fun j ms => by
          induction ms with
          | nil => rfl
          | cons hd tl ih =>
            unfold matchDbMsg?
            have hss' : cfg.codec.toTables (mkLiveTables smp.hDiv hCt (smp.programHSs cfg hCt)
                  smp.hFb hPk hFO (smp.programHKdf cfg)) .H_ss
                  (hd, cfg.codec.toTables (mkLiveTables smp.hDiv hCt (smp.programHSs cfg hCt)
                    smp.hFb hPk hFO (smp.programHKdf cfg)) .H_ct q.ctX) =
                cfg.codec.toTables (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO
                  (smp.programHKdf cfg)) .H_ss
                  (hd, cfg.codec.toTables (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO
                    (smp.programHKdf cfg)) .H_ct q.ctX) :=
              congrArg cfg.codec.toSharedSecretEquiv (hss_eq hd)
            have hpk' : cfg.codec.toTables (mkLiveTables smp.hDiv hCt (smp.programHSs cfg hCt)
                  smp.hFb hPk hFO (smp.programHKdf cfg)) .H_pk =
                cfg.codec.toTables (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO
                  (smp.programHKdf cfg)) .H_pk := rfl
            have hk' : cfg.codec.toTables (mkLiveTables smp.hDiv hCt (smp.programHSs cfg hCt)
                  smp.hFb hPk hFO (smp.programHKdf cfg)) .H_KDF =
                cfg.codec.toTables (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO
                  (smp.programHKdf cfg)) .H_KDF := rfl
            simp only [hss', hpk', hk', ih]
        have hgo : ∀ js : List (Fin M),
            findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
              (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk hFO (smp.programHKdf cfg)))
              (fun x => some (hFO x)) q msgEnum js =
            findDbCandidateAux? cfg.alg cfg.codec.toFoRandEquiv
              (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg)))
              (fun x => some (hFO x)) q msgEnum js := fun js => by
          induction js with
          | nil => rfl
          | cons j js ih => simp only [findDbCandidateAux?, hloop j msgEnum, ih]
        rw [show findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
              (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk hFO (smp.programHKdf cfg)))
              (fun x => some (hFO x)) q msgEnum =
            findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv
              (fun j' => (cfg.diversifiers j', (smp.pubKeys cfg j').2)) cfg.ivkC
              (cfg.codec.toTables (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg)))
              (fun x => some (hFO x)) q msgEnum from hgo (List.finRange M)]
    · simp only [Coll, hnc, not_false_eq_true, ↓reduceIte]
      have hdiff1 : |F2 smp hCt hPk hFO - F225 smp hCt hPk hFO| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hF2 smp hCt hPk hFO).1, (hF225 smp hCt hPk hFO).2],
                    by linarith [(hF2 smp hCt hPk hFO).2, (hF225 smp hCt hPk hFO).1]⟩
      linarith [(hHit smp hCt hPk hFO).1]
  rw [show probHonestGame2 cfg A msgEnum b = honestFullAvg cfg F2 from rfl,
    show probHonestGame225 cfg A msgEnum b = honestFullAvg cfg F225 from rfl,
    show honestCtCollProb cfg A msgEnum b = honestFullAvg cfg Hit from rfl,
    honestFullAvg_eq_tsum cfg F2 hF2, honestFullAvg_eq_tsum cfg F225 hF225,
    honestFullAvg_eq_tsum cfg Hit hHit]
  have hsum_fn : ∀ (H : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) ×
        LiveFoTbl T m → ℝ), (∀ p, 0 ≤ H p ∧ H p ≤ 1) →
      Summable fun p => (honestFullDist cfg p).toReal * H p := fun H hH =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun p => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH p).2)
          (honestFullDist cfg p)).trans_eq (honestFullDist cfg).tsum_coe)).congr
      fun p => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH p).1]
  have hcoll_bound : ∑' p, (honestFullDist cfg p).toReal * Coll p.1 p.2.2.1 ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
    rw [show (∑' p, (honestFullDist cfg p).toReal * Coll p.1 p.2.2.1) =
        (((honestFullDist cfg).bind fun p => bernoulliPMF (Coll p.1 p.2.2.1)
          (hColl_mem p.1 p.2.2.1).1 (hColl_mem p.1 p.2.2.1).2) true).toReal by
        rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
        exact tsum_congr fun p => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]]
    unfold honestFullDist honestSampleDist
    simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun s => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ s))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    have hP1 : ∑' s, (cfg.secretDist s).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun s => ne_top_of_le_ne_top ENNReal.one_ne_top
        (cfg.secretDist.coe_le_one s), cfg.secretDist.tsum_coe, ENNReal.toReal_one]
    have hdrop : ∀ {α : Type} [Fintype α] [Nonempty α] (x : PMF Bool),
        (uniform α).bind (fun _ => x) = x := fun x => by
      ext u; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul]
    refine ((ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' (PMF.coe_le_one _ true)).trans_eq
          cfg.secretDist.tsum_coe)).tsum_le_tsum (fun s => ?_)
        ((ENNReal.summable_toReal (by rw [cfg.secretDist.tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)).trans_eq
      (by rw [tsum_mul_right, hP1, one_mul])
    rw [ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hcoll := pubKeyHash_collision_derived_prob_le cfg.alg s cfg.diversifiers
      cfg.diversifiers_injective cfg.codec.toPkHashEquiv cfg.codec.toPkHash_isRegular
    rw [HonestOracleCodec.card_seed_eq cfg.codec, HonestOracleCodec.card_pkHash_eq cfg.codec,
      Nat.cast_pow, Nat.cast_ofNat] at hcoll
    have hinner : ((uniform (T.Div → T.Seed)).bind fun rhoOf =>
        (uniform T.Msg).bind fun _ => (uniform (BitVec m)).bind fun _ =>
        (uniform (BitVec m)).bind fun _ => (uniform (BitVec m)).bind fun _ =>
        (uniform (LiveDivTbl T m)).bind fun _ => (uniform (LiveSsTbl T m)).bind fun _ =>
        (uniform (LiveFbTbl T m)).bind fun _ => (uniform (LiveKdfTbl T m)).bind fun _ =>
        (uniform (T.Ct → BitVec m)).bind fun _ => (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (LiveFoTbl T m)).bind fun _ =>
          bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true =
      ((uniform (T.Div → T.Seed)).bind fun rhoOf => (uniform (T.Pk → BitVec m)).bind fun hPk =>
          bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true := by
      congr 1; refine congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf => ?_)
      have hinner1 : ∀ hPk : T.Pk → BitVec m,
          (uniform (LiveFoTbl T m)).bind (fun _ =>
            bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
              cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
              then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) =
          bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) :=
        fun hPk => hdrop (bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
          then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      simp_rw [hinner1, hdrop]
    dsimp only [Coll]
    change (((uniform (T.Div → T.Seed)).bind fun rhoOf =>
        (uniform T.Msg).bind fun _ => (uniform (BitVec m)).bind fun _ =>
        (uniform (BitVec m)).bind fun _ => (uniform (BitVec m)).bind fun _ =>
        (uniform (LiveDivTbl T m)).bind fun _ => (uniform (LiveSsTbl T m)).bind fun _ =>
        (uniform (LiveFbTbl T m)).bind fun _ => (uniform (LiveKdfTbl T m)).bind fun _ =>
        (uniform (T.Ct → BitVec m)).bind fun _ => (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (LiveFoTbl T m)).bind fun _ =>
          bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal ≤ _
    rw [hinner, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    have hrow : ∀ rhoOf : T.Div → T.Seed,
        (((uniform (T.Div → T.Seed)) rhoOf) *
          ((uniform (T.Pk → BitVec m)).bind fun hPk =>
            bernoulliPMF (if ¬ Function.Injective (fun j : Fin M =>
              cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
              then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
        ((∑ hPk : T.Pk → BitVec m,
            if ¬ Function.Injective (fun j : Fin M =>
              cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ)) /
          (Fintype.card (T.Div → T.Seed) : ℝ) := fun rhoOf => by
      rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        pmfBind_bernoulli_true_toReal _ _ (fun _ => by split_ifs <;> norm_num), inv_mul_eq_div]
      refine congrArg (· / _) ?_
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [← Finset.mul_sum, inv_mul_eq_div]
    simp_rw [hrow]
    rw [← Finset.sum_div]
    rw [show (∑ rhoOf : T.Div → T.Seed,
          (∑ hPk : T.Pk → BitVec m,
            if ¬ Function.Injective (fun j : Fin M =>
              cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
            then (1 : ℝ) else 0) / (Fintype.card (T.Pk → BitVec m) : ℝ)) /
          (Fintype.card (T.Div → T.Seed) : ℝ) =
        (∑ p : (T.Div → T.Seed) × (T.Pk → BitVec m),
          if ∃ i j : Fin M, i ≠ j ∧
            cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers i)))) =
            cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers j))))
          then (1 : ℝ) else 0) / (Fintype.card ((T.Div → T.Seed) × (T.Pk → BitVec m)) : ℝ) by
        rw [← Finset.sum_div, div_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
          mul_comm (Fintype.card (T.Pk → BitVec m) : ℝ)]
        refine congrArg (· / _) (Finset.sum_congr rfl fun rhoOf _ =>
          Finset.sum_congr rfl fun hPk _ => ?_)
        have hiff : (¬ Function.Injective (fun j : Fin M =>
              cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))) ↔
            ∃ i j : Fin M, i ≠ j ∧
              cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers i)))) =
              cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))) := by
          simp only [Function.Injective, not_forall, exists_prop]
          exact exists_congr fun i => exists_congr fun j =>
            ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        by_cases h : ¬ Function.Injective (fun j : Fin M =>
            cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))))
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]]
    exact hcoll.trans_eq (by ring)
  have hone : ∀ (H₁ H₂ : _ → ℝ), (∀ p, 0 ≤ H₁ p ∧ H₁ p ≤ 1) → (∀ p, 0 ≤ H₂ p ∧ H₂ p ≤ 1) →
      (∀ p, H₁ p - H₂ p ≤ Coll p.1 p.2.2.1 + Hit p.1 p.2.1 p.2.2.1 p.2.2.2) →
      (∑' p, (honestFullDist cfg p).toReal * H₁ p) - (∑' p, (honestFullDist cfg p).toReal * H₂ p) ≤
        ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) +
          ∑' p, (honestFullDist cfg p).toReal * Hit p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    fun H₁ H₂ h1 h2 hd => by
      have hsC := hsum_fn (fun p => Coll p.1 p.2.2.1) (fun p => hColl_mem p.1 p.2.2.1)
      have hsH := hsum_fn (fun p => Hit p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => hHit _ _ _ _)
      have hsAdd : Summable fun p => (honestFullDist cfg p).toReal *
          (Coll p.1 p.2.2.1 + Hit p.1 p.2.1 p.2.2.1 p.2.2.2) :=
        (hsC.add hsH).congr fun p => by ring
      rw [← (hsum_fn H₁ h1).tsum_sub (hsum_fn H₂ h2)]
      have hle := ((hsum_fn H₁ h1).sub (hsum_fn H₂ h2)).tsum_le_tsum
        (fun p => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hd p) ENNReal.toReal_nonneg)
        hsAdd
      rw [show (∑' p, (honestFullDist cfg p).toReal *
          (Coll p.1 p.2.2.1 + Hit p.1 p.2.1 p.2.2.1 p.2.2.2)) =
        (∑' p, (honestFullDist cfg p).toReal * Coll p.1 p.2.2.1) +
        (∑' p, (honestFullDist cfg p).toReal * Hit p.1 p.2.1 p.2.2.1 p.2.2.2) by
        rw [← hsC.tsum_add hsH]; exact tsum_congr fun p => by ring] at hle
      linarith
  exact abs_sub_le_iff.mpr
    ⟨hone (fun p => F2 p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => F225 p.1 p.2.1 p.2.2.1 p.2.2.2)
        (fun p => hF2 _ _ _ _) (fun p => hF225 _ _ _ _)
        fun p => (le_abs_self _).trans (hpt _ _ _ _),
     hone (fun p => F225 p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => F2 p.1 p.2.1 p.2.2.1 p.2.2.2)
        (fun p => hF225 _ _ _ _) (fun p => hF2 _ _ _ _)
        fun p => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hpt _ _ _ _)⟩

section MlwrGames

variable {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]

/-- **Honest Game 3' (seeded `genMat`/`genSecret`, CF-04 Option 2).**
Matches `probHonestGame3` identically (proved internally by `probHonestGame3_eq_game3Gen`). -/
noncomputable def probHonestGame3Gen (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (genSecret : T.FoRand → EncSecret)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
  (((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
    (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
      liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          (genSecret rStar) mStar))) true).toReal

/-- **Honest Game 3' (seeded MLWR with `pke.encSecretDist`).** -/
noncomputable def probHonestGame3Mlwr (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  (((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
    (uniform T.Msg).bind fun mStar => pke.encSecretDist.bind fun rStar =>
      liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          rStar mStar))) true).toReal

/-- **Honest Game 4 probability** over uniform `(rho, b)` keys, uniform `ct*`, and `liveSampleRun`. -/
noncomputable def probHonestGame4Mlwr (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct) (b : Bool) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  (((mlwrUniformDist T.Seed Sample M).bind fun inst => (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v =>
      liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (u, v))) true).toReal

end MlwrGames
end LiveSim

/-! ## Section 1: Secret-free `MFfpNgAdv` builder and Hop 1 → 2 (CF-01, zero point-collapse) -/

/-- Pure secret-free simulation loop running rounds `0..n-1` with `(init, preStep, R_S)`. -/
def secretFreeSimLoop {ι : Type*} [Fintype ι] {qD : ℕ}
    (init : QState ι) (preStep R_S : Fin qD → (QState ι →ₗ[ℂ] QState ι)) :
    (n : ℕ) → n ≤ qD → QState ι
  | 0, _ => init
  | n + 1, hn =>
      R_S ⟨n, hn⟩ (preStep ⟨n, hn⟩ (secretFreeSimLoop init preStep R_S n (Nat.le_of_succ_le hn)))

/-- Norm bound for `secretFreeSimLoop` under contractions and `‖init‖ ≤ 1`. -/
theorem norm_secretFreeSimLoop_le {ι : Type*} [Fintype ι] {qD : ℕ}
    (init : QState ι) (hinit : ‖init‖ ≤ 1)
    (preStep R_S : Fin qD → (QState ι →ₗ[ℂ] QState ι))
    (hpre : ∀ i, IsContraction (preStep i)) (hRS : ∀ i, IsContraction (R_S i)) :
    ∀ (n : ℕ) (hn : n ≤ qD), ‖secretFreeSimLoop init preStep R_S n hn‖ ≤ 1
  | 0, _ => hinit
  | n + 1, hn => (hRS ⟨n, hn⟩ _).trans ((hpre ⟨n, hn⟩ _).trans
      (norm_secretFreeSimLoop_le init hinit preStep R_S hpre hRS n (Nat.le_of_succ_le hn)))

/-- **Explicit secret-free `M-FFP-NG` adversary constructor** (omits `SecData` syntactically). -/
def mkSecretFreeMFfpNgAdv {PubData KeyIdx Msg Rand State : Type*} [Fintype State] {qD : ℕ}
    (init : PubData → QState State) (init_norm : ∀ pub, ‖init pub‖ ≤ 1)
    (preStep : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (preStep_contr : ∀ pub i, IsContraction (preStep pub i))
    (R_S : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (R_S_contr : ∀ pub i, IsContraction (R_S pub i))
    (lastState : PubData → QState State) (lastState_norm : ∀ pub, ‖lastState pub‖ ≤ 1)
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

/-- **Hop 1 sub-step: `firstCandidate` extraction + local validation spread bound.** -/
theorem live_hop1_extract_hybrid_prob_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD qFO γ : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD} {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD}
    (hv : HybridValid specs finalSteps M ((2 : ℝ) ^ γ)⁻¹)
    (hqFO : ∀ k : Fin qD, suffixFOSince specs finalSteps k.val ≤ qFO)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤ gammaSpreadError qD qFO γ :=
  (abs_measProb_extract_hybrid_spread_le hv hqFO hinit).trans
    (extract_bound_le_gammaSpreadError qD qFO γ)

section Hop12

variable {T : XiphosTypes} {M m qD γ : ℕ}
  {W X_ext Z_ext α_ext State_ffp Z_int : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
  [Fintype State_ffp] [Fintype Z_int]

/-- Program `H_KDF` on the distinct-`epk` challenge-`ss*` entries
`{(kaAgree ivkC epk, epk, ss*) | epk ≠ cfg.epkStar}` to return `kFresh epk`. -/
def programHKdfDiffEpk {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (ssStar : T.SharedSecret) (kFresh : T.Epk → BitVec m) (hKdf : LiveKdfTbl T m) :
    LiveKdfTbl T m :=
  fun t =>
    letI : DecidableEq T.ClassicalSS := T.decEqClassicalSS
    letI : DecidableEq T.Epk := T.decEqEpk
    letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
    if t.2.2 = ssStar ∧ t.2.1 ≠ cfg.epkStar ∧ t.1 = cfg.alg.kaAgree cfg.ivkC t.2.1 then
      kFresh t.2.1
    else hKdf t

/-- Outside the `ss*` fiber, `programHKdfDiffEpk` agrees with `hKdf`. -/
theorem programHKdfDiffEpk_ne_ss {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (ssStar : T.SharedSecret) (kFresh : T.Epk → BitVec m) (hKdf : LiveKdfTbl T m)
    {t : LiveKdfDom T} (ht : t.2.2 ≠ ssStar) :
    programHKdfDiffEpk cfg ssStar kFresh hKdf t = hKdf t := by
  let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  simp [programHKdfDiffEpk, ht]

/-- On any `epk ≠ cfg.epkStar`, `programHKdfDiffEpk` returns `kFresh epk`. -/
theorem programHKdfDiffEpk_self {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (ssStar : T.SharedSecret) (kFresh : T.Epk → BitVec m) (hKdf : LiveKdfTbl T m)
    {epk : T.Epk} (hep : epk ≠ cfg.epkStar) :
    programHKdfDiffEpk cfg ssStar kFresh hKdf (cfg.alg.kaAgree cfg.ivkC epk, epk, ssStar) =
      kFresh epk := by
  let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  simp [programHKdfDiffEpk, hep]

/-- Exact involution swapping `hKdf (kaAgree ivkC epk, epk, ssStar)` and `kFresh epk`
for every `epk ≠ cfg.epkStar`, leaving all other entries untouched. -/
def programHKdfDiffEpkEquiv {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (ssStar : T.SharedSecret) :
    (LiveKdfTbl T m × (T.Epk → BitVec m)) ≃ (LiveKdfTbl T m × (T.Epk → BitVec m)) :=
  letI : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  letI : DecidableEq T.Epk := T.decEqEpk
  letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let swap (p : LiveKdfTbl T m × (T.Epk → BitVec m)) : LiveKdfTbl T m × (T.Epk → BitVec m) :=
    (programHKdfDiffEpk cfg ssStar p.2 p.1,
      fun epk => if epk ≠ cfg.epkStar then
          p.1 (cfg.alg.kaAgree cfg.ivkC epk, epk, ssStar)
        else p.2 epk)
  { toFun := swap
    invFun := swap
    left_inv := fun ⟨hKdf, kFresh⟩ => Prod.ext
      (funext fun ⟨ec, epk, ss⟩ => by
        dsimp only [swap, programHKdfDiffEpk]
        by_cases h : ss = ssStar ∧ epk ≠ cfg.epkStar ∧ ec = cfg.alg.kaAgree cfg.ivkC epk
        · rcases h with ⟨rfl, hep, rfl⟩; simp [hep]
        · simp [h])
      (funext fun epk => by
        dsimp only [swap, programHKdfDiffEpk]
        by_cases hep : epk ≠ cfg.epkStar <;> simp [hep])
    right_inv := fun ⟨hKdf, kFresh⟩ => Prod.ext
      (funext fun ⟨ec, epk, ss⟩ => by
        dsimp only [swap, programHKdfDiffEpk]
        by_cases h : ss = ssStar ∧ epk ≠ cfg.epkStar ∧ ec = cfg.alg.kaAgree cfg.ivkC epk
        · rcases h with ⟨rfl, hep, rfl⟩; simp [hep]
        · simp [h])
      (funext fun epk => by
        dsimp only [swap, programHKdfDiffEpk]
        by_cases hep : epk ≠ cfg.epkStar <;> simp [hep]) }

/-- **Real-`hKdf` masked different-`epk` challenge-guard bound (CF-01, Astra CRITICAL-1).**
Unlike `9366914`'s `smp0 := ctx.withKdf (fun _ => 0#m)`, both sides expose the **actual uniformly
sampled `hKdf`** to `A` and carry `pkHashNoColl`. Proved 100% internally via
`programHKdfDiffEpkEquiv` + `quantum_hidden_fiber_with_prob_family_le` + fresh-key averaging. -/
theorem diff_epk_guard_real_kdf_sampled_prob_le {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) (εFresh : ℝ)
    (hFresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh)
    (diffOtherDecap : HonestCtxNoSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (diffRealDecap : HonestCtxNoSsKdf T m → T.SharedSecret → LiveKdfTbl T m →
      DecapQuery T → U12Outcome T.Note)
    (hDiffAgree : ∀ (ctx : HonestCtxNoSsKdf T m) (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m)
      (q : DecapQuery T),
      let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
      let pv := honestView cfg smp b
      ¬ (isDiffEpkForgery pv.challenge q ∧
        (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
          (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt).isSome) →
      diffRealDecap ctx ss hKdf q = guardDiffEpkOracle pv.challenge (diffOtherDecap ctx) q) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    |(∑' ctx : HonestCtxNoSsKdf T m, (honestCtxNoSsKdfDist cfg ctx).toReal *
        ((∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
          let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => diffRealDecap ctx ss hKdf)
          else 0) /
          ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)))) -
      (∑' ctx : HonestCtxNoSsKdf T m, (honestCtxNoSsKdfDist cfg ctx).toReal *
        ((∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
          let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => guardDiffEpkOracle (honestView cfg smp b).challenge (diffOtherDecap ctx))
          else 0) /
          ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ))))| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) + (qD : ℝ) * εFresh := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hε_nn : 0 ≤ εFresh :=
    (aeadFreshAcceptProb_mem_Icc cfg.alg
      (cfg.alg.aeadEncrypt (Classical.arbitrary T.AeadKey) (cfg.challengePt b))).1.trans
      (hFresh _)
  have hcard_ss : (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) = (2 ^ m : ℝ) := by
    rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat]
  have hmem : ∀ (ctx : HonestCtxNoSsKdf T m) (F : T.SharedSecret → LiveKdfTbl T m → ℝ),
      (∀ ss hKdf, 0 ≤ F ss hKdf ∧ F ss hKdf ≤ 1) →
      0 ≤ (∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m, F ss hKdf) /
        ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)) ∧
      (∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m, F ss hKdf) /
        ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)) ≤ 1 :=
    fun _ F hF => by
      have hp : (0 : ℝ) < (Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ) := by
        positivity
      exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF _ _).1) hp.le,
        (div_le_one hp).mpr ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (hF _ _).2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))⟩
  refine abs_pmf_tsum_sub_le_cap (honestCtxNoSsKdfDist cfg) _ _ _
    (fun ctx => hmem ctx _ fun _ _ => by
      dsimp only; split_ifs <;> [exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩;
        exact ⟨le_rfl, zero_le_one⟩])
    (fun ctx => hmem ctx _ fun _ _ => by
      dsimp only; split_ifs <;> [exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩;
        exact ⟨le_rfl, zero_le_one⟩])
    fun ctx => ?_
  let smp0 := ctx.withSsKdf 0#m (fun _ => 0#m)
  by_cases hnc : pkHashNoColl cfg smp0 ctx.hPk
  · have hnc_all : ∀ ss hKdf, pkHashNoColl cfg
        (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf) ctx.hPk := fun _ _ => hnc
    simp_rw [ite_eq_left (hnc_all _ _)]
    let pv := honestView cfg smp0 b
    let B := A.toInteractiveQAlg pv
    let O_guard := guardDiffEpkOracle pv.challenge (diffOtherDecap ctx)
    let H_rest := dropOracle (smp0.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO) .H_KDF
    have hpv_eq : ∀ ss hKdf,
        honestView cfg (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf) b = pv :=
      fun _ _ => rfl
    have htbl_eq : ∀ ss hKdf,
        (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf).honestGame3Tables
          ctx.hCt ctx.hPk ctx.hFO = mergeTables .H_KDF H_rest hKdf := fun _ hKdf =>
      funext fun i => by cases i <;> simp [mergeTables, H_rest, dropOracle,
        HonestSample.honestGame3Tables, HonestCtxNoSsKdf.withSsKdf, smp0]
    simp_rw [hpv_eq, htbl_eq]
    let Bad (kFresh : T.Epk → BitVec m) (q : DecapQuery T) : Prop :=
      isDiffEpkForgery pv.challenge q ∧
        (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (kFresh q.epk)) q.aeadCt).isSome
    let hKdf_pos : (0 : ℝ) < (Fintype.card (LiveKdfTbl T m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let kF_pos : (0 : ℝ) < (Fintype.card (T.Epk → BitVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let ss_pos : (0 : ℝ) < (Fintype.card T.SharedSecret : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    -- Step 1: introduce fresh `kFresh` via `programHKdfDiffEpkEquiv` and dominate by `transcriptHitProb`
    have hstep1 :
        |(∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
            interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf)) /
            ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)) -
          (∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
            interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)) /
            ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ))| ≤
        (∑ kFresh : T.Epk → BitVec m, ∑ hKdf : LiveKdfTbl T m, ∑ ss : T.SharedSecret,
            transcriptHitProb B (mergeTables .H_KDF H_rest (programHKdfDiffEpk cfg ss kFresh hKdf))
              (fun _ => O_guard) (Bad kFresh)) /
          ((Fintype.card (T.Epk → BitVec m) : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ) *
            (Fintype.card T.SharedSecret : ℝ)) := by
      have hswap_avg : ∀ (ss : T.SharedSecret) (g : LiveKdfTbl T m → ℝ),
          (∑ hKdf : LiveKdfTbl T m, g hKdf) / (Fintype.card (LiveKdfTbl T m) : ℝ) =
          (∑ kFresh : T.Epk → BitVec m, ∑ hKdf : LiveKdfTbl T m,
            g (programHKdfDiffEpk cfg ss kFresh hKdf)) /
            ((Fintype.card (T.Epk → BitVec m) : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)) :=
        fun ss g => by
          have heq := Fintype.sum_equiv (programHKdfDiffEpkEquiv cfg ss)
            (fun p : LiveKdfTbl T m × (T.Epk → BitVec m) => g (programHKdfDiffEpk cfg ss p.2 p.1))
            (fun p : LiveKdfTbl T m × (T.Epk → BitVec m) => g p.1) fun _ => rfl
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at heq
          have heq' : (∑ kFresh : T.Epk → BitVec m, ∑ hKdf : LiveKdfTbl T m,
              g (programHKdfDiffEpk cfg ss kFresh hKdf)) =
              ∑ hKdf : LiveKdfTbl T m, ∑ _kFresh : T.Epk → BitVec m, g hKdf := by
            rw [Finset.sum_comm]; exact heq
          rw [heq']
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, mul_comm (Fintype.card (T.Epk → BitVec m) : ℝ)]
          field_simp [kF_pos.ne', hKdf_pos.ne']
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (mul_pos ss_pos hKdf_pos)]
      calc (|∑ ss : T.SharedSecret, (∑ hKdf : LiveKdfTbl T m,
              interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf) -
            ∑ hKdf : LiveKdfTbl T m,
              interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard))|) /
            ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ))
          ≤ (∑ ss : T.SharedSecret,
              |(∑ hKdf : LiveKdfTbl T m,
                  interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf)) /
                  (Fintype.card (LiveKdfTbl T m) : ℝ) -
                (∑ hKdf : LiveKdfTbl T m,
                  interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)) /
                  (Fintype.card (LiveKdfTbl T m) : ℝ)|) /
              (Fintype.card T.SharedSecret : ℝ) := by
            have h1 := Finset.abs_sum_le_sum_abs (fun ss : T.SharedSecret =>
              ∑ hKdf : LiveKdfTbl T m,
                interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf) -
              ∑ hKdf : LiveKdfTbl T m,
                interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)) Finset.univ
            have h2 : (∑ ss : T.SharedSecret,
                |(∑ hKdf : LiveKdfTbl T m,
                    interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf)) /
                    (Fintype.card (LiveKdfTbl T m) : ℝ) -
                  (∑ hKdf : LiveKdfTbl T m,
                    interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)) /
                    (Fintype.card (LiveKdfTbl T m) : ℝ)|) /
                (Fintype.card T.SharedSecret : ℝ) =
              (∑ ss : T.SharedSecret,
                |∑ hKdf : LiveKdfTbl T m,
                    interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf) -
                  ∑ hKdf : LiveKdfTbl T m,
                    interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)|) /
                ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)) := by
              have hrow : ∀ ss : T.SharedSecret,
                  |(∑ hKdf : LiveKdfTbl T m,
                      interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf)) /
                      (Fintype.card (LiveKdfTbl T m) : ℝ) -
                    (∑ hKdf : LiveKdfTbl T m,
                      interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)) /
                      (Fintype.card (LiveKdfTbl T m) : ℝ)| =
                  |∑ hKdf : LiveKdfTbl T m,
                      interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => diffRealDecap ctx ss hKdf) -
                    ∑ hKdf : LiveKdfTbl T m,
                      interactiveProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)| /
                    (Fintype.card (LiveKdfTbl T m) : ℝ) := fun ss => by
                rw [← sub_div, abs_div, abs_of_pos hKdf_pos]
              simp_rw [hrow, ← Finset.sum_div, div_div, mul_comm (Fintype.card (LiveKdfTbl T m) : ℝ)]
            rw [h2]
            exact div_le_div_of_nonneg_right h1 (mul_pos ss_pos hKdf_pos).le
        _ ≤ (∑ ss : T.SharedSecret,
              (∑ kFresh : T.Epk → BitVec m, ∑ hKdf : LiveKdfTbl T m,
                transcriptHitProb B
                  (mergeTables .H_KDF H_rest (programHKdfDiffEpk cfg ss kFresh hKdf))
                  (fun _ => O_guard) (Bad kFresh)) /
                ((Fintype.card (T.Epk → BitVec m) : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ))) /
              (Fintype.card T.SharedSecret : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ss _ => ?_) ss_pos.le
            rw [hswap_avg ss (fun h => interactiveProb B (mergeTables .H_KDF H_rest h)
                (fun _ => diffRealDecap ctx ss h)),
              hswap_avg ss (fun h => interactiveProb B (mergeTables .H_KDF H_rest h)
                (fun _ => O_guard)),
              ← sub_div]
            rw [abs_div, abs_of_pos (mul_pos kF_pos hKdf_pos)]
            refine div_le_div_of_nonneg_right ?_ (mul_pos kF_pos hKdf_pos).le
            simp_rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun kFresh _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun hKdf _ =>
                interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ fun q hnb =>
                  hDiffAgree ctx ss (programHKdfDiffEpk cfg ss kFresh hKdf) q fun ⟨hf, hdec⟩ =>
                    hnb ⟨hf, by rwa [programHKdfDiffEpk_self cfg ss kFresh hKdf hf.2] at hdec⟩))
        _ = _ := by
            rw [← Finset.sum_div, div_div]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun kFresh _ => Finset.sum_comm
    -- Step 2: replace `programHKdfDiffEpk` with `hKdf` via hidden-`ss*` fiber O2H per `(kFresh, hKdf)`
    have hstep2 : ∀ (kFresh : T.Epk → BitVec m) (hKdf : LiveKdfTbl T m),
        (∑ ss : T.SharedSecret,
          transcriptHitProb B (mergeTables .H_KDF H_rest (programHKdfDiffEpk cfg ss kFresh hKdf))
            (fun _ => O_guard) (Bad kFresh)) / (Fintype.card T.SharedSecret : ℝ) -
        transcriptHitProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard) (Bad kFresh) ≤
        2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := fun kFresh hKdf => by
      let B_bad : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W
          (DecapQuery T) (U12Outcome T.Note) qD :=
        { B with
          outProj := fun τ => if ∃ r : Fin qD, Bad kFresh (τ r).1 then LinearMap.id else 0
          outProj_isProj := fun τ => by
            by_cases h : ∃ r : Fin qD, Bad kFresh (τ r).1
            · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
            · simp only [h, ↓reduceIte]; exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩ }
      have htx_eq : ∀ tbl : LiveTables T m,
          transcriptHitProb B tbl (fun _ => O_guard) (Bad kFresh) =
            interactiveProb B_bad tbl (fun _ => O_guard) := fun tbl => by
        have hbr : ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → DecapQuery T),
            branchStateAux B_bad tbl (fun _ => O_guard) r hr qs =
              branchStateAux B tbl (fun _ => O_guard) r hr qs := fun r => by
          induction r with
          | zero => intro _ _; rfl
          | succ r ih => intro hr qs; simp only [branchStateAux, ih (Nat.le_of_succ_le hr), B_bad]
        unfold transcriptHitProb interactiveProb
        refine Finset.sum_congr rfl fun qs _ => ?_
        have hcond : (∃ r : Fin qD, Bad kFresh (realizeTranscript (le_refl qD)
            (fun _ => O_guard) qs r).1) ↔ ∃ r : Fin qD, Bad kFresh (qs r) := Iff.rfl
        by_cases h : ∃ r : Fin qD, Bad kFresh (qs r)
        · simp only [h, ↓reduceIte, B_bad, hcond.mpr h, LinearMap.id_apply, measProb,
            runInteractiveQAlg, hbr qD (le_refl qD) qs]
        · simp only [h, ↓reduceIte, B_bad, show ¬ ∃ r : Fin qD, Bad kFresh
            (realizeTranscript (le_refl qD) (fun _ => O_guard) qs r).1 from h,
            LinearMap.zero_apply, measProb, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      simp_rw [htx_eq]
      rw [singleOracle_avg_gap_eq B_bad .H_KDF H_rest (fun _ => O_guard)
        (fun ss => programHKdfDiffEpk cfg ss kFresh hKdf) hKdf _ _ (fun _ => rfl) rfl]
      exact (le_abs_self _).trans ((kdf_hidden_fiber_prob_le
        (projectToSingleOracle B_bad .H_KDF H_rest (fun _ => O_guard))
        (fun ss => programHKdfDiffEpk cfg ss kFresh hKdf) hKdf
        (projectOutProj_isProj B_bad .H_KDF (fun _ => O_guard))
        (fun ss _ ht => programHKdfDiffEpk_ne_ss cfg ss kFresh hKdf ht)).trans_eq
        (by rw [hcard_ss]; rfl))
    -- Step 3: under fixed `hKdf`, `kFresh` is independent of the transcript; union bound gives `qD * εFresh`
    have hstep3 : ∀ hKdf : LiveKdfTbl T m,
        (∑ kFresh : T.Epk → BitVec m,
          transcriptHitProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard) (Bad kFresh)) /
          (Fintype.card (T.Epk → BitVec m) : ℝ) ≤ (qD : ℝ) * εFresh := fun hKdf => by
      have hper_qs : ∀ qs : Fin qD → DecapQuery T,
          (∑ kFresh : T.Epk → BitVec m,
            if ∃ r : Fin qD, Bad kFresh (qs r) then (1 : ℝ) else 0) /
            (Fintype.card (T.Epk → BitVec m) : ℝ) ≤ (qD : ℝ) * εFresh := fun qs => by
        have hunion : (∑ kFresh : T.Epk → BitVec m,
              if ∃ r : Fin qD, Bad kFresh (qs r) then (1 : ℝ) else 0) /
              (Fintype.card (T.Epk → BitVec m) : ℝ) ≤
            ∑ r : Fin qD, (∑ kFresh : T.Epk → BitVec m,
              if Bad kFresh (qs r) then (1 : ℝ) else 0) /
              (Fintype.card (T.Epk → BitVec m) : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_comm]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun kFresh _ => ?_) kF_pos.le
          by_cases h : ∃ r : Fin qD, Bad kFresh (qs r)
          · rcases h with ⟨r₀, hr₀⟩
            rw [ite_eq_left ⟨r₀, hr₀⟩]
            exact (ite_eq_left hr₀).symm.trans_le
              (Finset.single_le_sum (f := fun r => if Bad kFresh (qs r) then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r₀))
          · rw [ite_eq_right h]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        refine hunion.trans ?_
        calc ∑ r : Fin qD, _
            ≤ ∑ _r : Fin qD, εFresh := Finset.sum_le_sum fun r _ => by
              by_cases hf : isDiffEpkForgery pv.challenge (qs r)
              · simp only [Bad, hf, true_and]
                have hrew := avg_comp_regular_eq
                  ((eval_at_isRegularMap (β := BitVec m) (qs r).epk).comp
                    (isRegularMap_one cfg.codec.toAeadKeyEquiv))
                  (fun k : T.AeadKey =>
                    if (cfg.alg.aeadDecrypt k (qs r).aeadCt).isSome then (1 : ℝ) else 0)
                rw [show (∑ kFresh : T.Epk → BitVec m,
                      if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (kFresh (qs r).epk))
                        (qs r).aeadCt).isSome then (1 : ℝ) else 0) /
                      (Fintype.card (T.Epk → BitVec m) : ℝ) =
                    (∑ k : T.AeadKey,
                      if (cfg.alg.aeadDecrypt k (qs r).aeadCt).isSome then (1 : ℝ) else 0) /
                      (Fintype.card T.AeadKey : ℝ) from hrew]
                have hfr : (∑ k : T.AeadKey,
                      if (cfg.alg.aeadDecrypt k (qs r).aeadCt).isSome then (1 : ℝ) else 0) /
                      (Fintype.card T.AeadKey : ℝ) = aeadFreshAcceptProb cfg.alg (qs r).aeadCt := by
                  simp [aeadFreshAcceptProb, Finset.sum_boole]
                rw [hfr]; exact hFresh (qs r).aeadCt
              · simp [Bad, hf, hε_nn]
          _ = (qD : ℝ) * εFresh := by simp [Finset.sum_const]
      calc (∑ kFresh : T.Epk → BitVec m,
              transcriptHitProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard) (Bad kFresh)) /
              (Fintype.card (T.Epk → BitVec m) : ℝ)
          = ∑ qs : Fin qD → DecapQuery T,
              ‖branchStateAux B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)
                qD (le_refl qD) qs‖ ^ 2 *
              ((∑ kFresh : T.Epk → BitVec m,
                if ∃ r : Fin qD, Bad kFresh (qs r) then (1 : ℝ) else 0) /
                (Fintype.card (T.Epk → BitVec m) : ℝ)) := by
            unfold transcriptHitProb; rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun qs _ => ?_
            rw [mul_div_assoc', Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun kFresh _ => by split_ifs <;> ring
        _ ≤ ∑ qs : Fin qD → DecapQuery T,
              ‖branchStateAux B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard)
                qD (le_refl qD) qs‖ ^ 2 * ((qD : ℝ) * εFresh) :=
            Finset.sum_le_sum fun qs _ => mul_le_mul_of_nonneg_left (hper_qs qs) (sq_nonneg _)
        _ = (qD : ℝ) * εFresh := by
            rw [← Finset.sum_mul, sum_norm_sq_branchStateAux, one_mul]
    -- Combine Steps 1, 2, 3
    refine hstep1.trans ?_
    have hcomb :
        (∑ kFresh : T.Epk → BitVec m, ∑ hKdf : LiveKdfTbl T m, ∑ ss : T.SharedSecret,
          transcriptHitProb B (mergeTables .H_KDF H_rest (programHKdfDiffEpk cfg ss kFresh hKdf))
            (fun _ => O_guard) (Bad kFresh)) /
          ((Fintype.card (T.Epk → BitVec m) : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ) *
            (Fintype.card T.SharedSecret : ℝ)) ≤
        (∑ hKdf : LiveKdfTbl T m, ∑ kFresh : T.Epk → BitVec m,
          (transcriptHitProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard) (Bad kFresh) +
            2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ))) /
          ((Fintype.card (LiveKdfTbl T m) : ℝ) * (Fintype.card (T.Epk → BitVec m) : ℝ)) := by
      rw [show (∑ kFresh : T.Epk → BitVec m, ∑ hKdf : LiveKdfTbl T m, ∑ ss : T.SharedSecret,
            transcriptHitProb B (mergeTables .H_KDF H_rest (programHKdfDiffEpk cfg ss kFresh hKdf))
              (fun _ => O_guard) (Bad kFresh)) /
            ((Fintype.card (T.Epk → BitVec m) : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ) *
              (Fintype.card T.SharedSecret : ℝ)) =
          (∑ hKdf : LiveKdfTbl T m, ∑ kFresh : T.Epk → BitVec m,
            (∑ ss : T.SharedSecret,
              transcriptHitProb B (mergeTables .H_KDF H_rest (programHKdfDiffEpk cfg ss kFresh hKdf))
                (fun _ => O_guard) (Bad kFresh)) / (Fintype.card T.SharedSecret : ℝ)) /
            ((Fintype.card (LiveKdfTbl T m) : ℝ) * (Fintype.card (T.Epk → BitVec m) : ℝ)) by
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div, div_div]; ring_nf]
      refine div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun hKdf _ => Finset.sum_le_sum fun kFresh _ => ?_)
        (mul_pos hKdf_pos kF_pos).le
      linarith [hstep2 kFresh hKdf]
    refine hcomb.trans ?_
    have hfin : (∑ hKdf : LiveKdfTbl T m, ∑ kFresh : T.Epk → BitVec m,
          (transcriptHitProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard) (Bad kFresh) +
            2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ))) /
          ((Fintype.card (LiveKdfTbl T m) : ℝ) * (Fintype.card (T.Epk → BitVec m) : ℝ)) =
        (∑ hKdf : LiveKdfTbl T m,
          (∑ kFresh : T.Epk → BitVec m,
            transcriptHitProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard) (Bad kFresh)) /
            (Fintype.card (T.Epk → BitVec m) : ℝ)) / (Fintype.card (LiveKdfTbl T m) : ℝ) +
        2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div]
      rw [← Finset.sum_div, div_div]
      field_simp [hKdf_pos.ne', kF_pos.ne']
    rw [hfin]
    have h3 : (∑ hKdf : LiveKdfTbl T m,
          (∑ kFresh : T.Epk → BitVec m,
            transcriptHitProb B (mergeTables .H_KDF H_rest hKdf) (fun _ => O_guard) (Bad kFresh)) /
            (Fintype.card (T.Epk → BitVec m) : ℝ)) / (Fintype.card (LiveKdfTbl T m) : ℝ) ≤
        (qD : ℝ) * εFresh :=
      avg_le_of_forall_le _ _ hstep3
    linarith
  · have hnc_all : ∀ ss hKdf, ¬ pkHashNoColl cfg
        (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf) ctx.hPk := fun _ _ => hnc
    simp_rw [ite_eq_right (hnc_all _ _)]
    simp only [Finset.sum_const_zero, zero_div, sub_self, abs_zero]
    positivity

/-- **Masked sampled same-`epk` challenge-guard bound (CF-01, Astra CRITICAL-2).**
Carries `mask ctx` symmetrically across both expectations; upper-bounded by the unmasked
`qromSampledIntCtxtAdversary` advantage. -/
theorem same_epk_guard_sampled_masked_prob_le {Ctx : Type*} {T : XiphosTypes} {M m qD : ℕ}
    {W : Type} [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (μ : PMF Ctx) (mask : Ctx → Prop) [DecidablePred mask]
    (pubKeys : Ctx → Fin M → T.Pk) (ctStar : Ctx → T.Ct)
    (tbl : Ctx → LiveTables T m)
    (otherDecap : Ctx → DecapQuery T → U12Outcome T.Note)
    (realDecap : Ctx → T.AeadKey → DecapQuery T → U12Outcome T.Note)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hagree : ∀ (ctx : Ctx) (kStar : T.AeadKey) (q : DecapQuery T),
      let qStar : DecapQuery T :=
        ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
      ¬ (isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome) →
      realDecap ctx kStar q = guardSameEpkOracle qStar (otherDecap ctx) q) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |(∑' ctx : Ctx, (μ ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
          let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
          if mask ctx then
            interactiveProb (A.toInteractiveQAlg pv) (tbl ctx) (fun _ => realDecap ctx kStar)
          else 0) / (Fintype.card T.AeadKey : ℝ))) -
      (∑' ctx : Ctx, (μ ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar ctx⟩
          let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys ctx, cfg.ivkC, qStar⟩
          if mask ctx then
            interactiveProb (A.toInteractiveQAlg pv) (tbl ctx)
              (fun _ => guardSameEpkOracle qStar (otherDecap ctx))
          else 0) / (Fintype.card T.AeadKey : ℝ)))| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b)
        (qromSampledIntCtxtAdversary cfg μ pubKeys ctStar tbl otherDecap A)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  rw [qromSampledIntCtxtAdversary_win_prob_eq cfg μ pubKeys ctStar tbl otherDecap A b]
  refine abs_pmf_tsum_sub_le_pt_cap μ _ _ _
    (fun _ => ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact interactiveProb_nonneg _ _ _; exact le_rfl]) (Nat.cast_nonneg _),
      avg_le_of_forall_le _ 1 fun _ => by
        split_ifs <;> [exact interactiveProb_le_one _ _ _; exact zero_le_one]⟩)
    (fun _ => ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact interactiveProb_nonneg _ _ _; exact le_rfl]) (Nat.cast_nonneg _),
      avg_le_of_forall_le _ 1 fun _ => by
        split_ifs <;> [exact interactiveProb_le_one _ _ _; exact zero_le_one]⟩)
    (fun _ => ⟨div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Nat.cast_nonneg _),
      avg_le_of_forall_le _ 1 fun _ => by
        unfold transcriptHitProb
        exact (Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]).trans_eq
          (sum_norm_sq_branchStateAux _ _ _ _ _)⟩)
    fun ctx => ?_
  by_cases hm : mask ctx
  · simp_rw [ite_eq_left hm]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos (show (0 : ℝ) < (Fintype.card T.AeadKey : ℝ) from Nat.cast_pos.mpr Fintype.card_pos)]
    exact div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun kStar _ =>
        interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ _ (hagree ctx kStar)))
      (Nat.cast_nonneg _)
  · simp_rw [ite_eq_right hm]
    simp only [Finset.sum_const_zero, zero_div, sub_self, abs_zero]
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Nat.cast_nonneg _)

/-- Canonical multi-key HHM22 `M-FFP-NG` game pinned directly to `cfg.alg` and `cfg`'s honest
key-generation distribution `cfg.secretDist × uniform (Fin M → T.Seed)`. Prevents a
`LiveHop12Witness` from choosing a degenerate `failCheck` or favorable `keyDist`. -/
noncomputable def canonicalMFfpNgGameOfCfg {T : XiphosTypes} {M m : ℕ}
    [Fintype T.SecretVec] [Fintype T.Pk]
    (cfg : HonestQromConfig T M m) : CanonicalMFfpNgGame T M where
  alg := cfg.alg
  keyDist :=
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Nonempty T.Seed := T.nonemptySeed
    { w := fun sec => (cfg.secretDist sec.1).toReal * (Fintype.card (Fin M → T.Seed) : ℝ)⁻¹
      w_nonneg := fun _ => mul_nonneg ENNReal.toReal_nonneg (by positivity)
      sum_w_eq_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (Fin M → T.Seed) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp_rw [mul_inv_cancel₀ hne, mul_one]
        exact pmf_sum_toReal_eq_one cfg.secretDist }

/-- `canonicalMFfpNgGameOfCfg` uses `cfg.alg` definitionally. -/
@[simp] theorem canonicalMFfpNgGameOfCfg_alg {T : XiphosTypes} {M m : ℕ}
    [Fintype T.SecretVec] [Fintype T.Pk] (cfg : HonestQromConfig T M m) :
    (canonicalMFfpNgGameOfCfg cfg).alg = cfg.alg := rfl

/-- `canonicalMFfpNgGameOfCfg` assigns exact honest weight `cfg.secretDist(s) / |Seed|^M`. -/
theorem canonicalMFfpNgGameOfCfg_keyDist_w {T : XiphosTypes} {M m : ℕ}
    [Fintype T.SecretVec] [Fintype T.Pk] (cfg : HonestQromConfig T M m)
    (sec : T.SecretVec × (Fin M → T.Seed)) :
    letI : Fintype T.Seed := T.fintypeSeed
    (canonicalMFfpNgGameOfCfg cfg).keyDist.w sec =
      (cfg.secretDist sec.1).toReal * (Fintype.card (Fin M → T.Seed) : ℝ)⁻¹ := rfl

/-- **Hop 1 → 2 witness (CF-01, CONDITIONAL — NOT zero-residual).**
* **Fixed in Wave 9 R2**:
  1. Random-vs-zero KDF contradiction (`9366914` Astra CRITICAL-1 / Fable C1) eliminated:
     `hDiffStart` and `hDiffEnd` integrate over `honestCtxNoSsKdfDist × uniform ss × uniform hKdf`
     with the **actual sampled `hKdf`** (never `ctx.withKdf (fun _ => 0#m)`).
  2. Dropped collision-free restriction (`9366914` Astra CRITICAL-2) eliminated:
     `hSameStart`, `hSameEnd`, `hDiffStart`, `hDiffEnd`, and `hFfpEnd` (`probHonestGame2NoColl`)
     all carry `pkHashNoColl` consistently.
* **Fixed in Wave 10**:
  3. **Fable C2 table-programming separation**: `probKdfGuard → probSameStart` (`honestGame3Tables`)
     and `probFfpEnd` (`honestGame3Tables` end) `→ probHonestGame2NoColl` (`honestGame1Tables`)
     now carry explicit nonnegative gaps `εTable13` and `εTable32` (added to `liveHop12Bound`,
     outside `liveQromStatOverhead`), so the computational Game-1 ↔ Game-3 gap is no longer forced
     under a statistical budget.
  4. **Pinned `ffpGame` (Workstream 4)**: `ffpGame` is removed as a witness-chosen field;
     `ffpLink` and `hFfpInd` are pinned directly to `(canonicalMFfpNgGameOfCfg cfg).toGame`
     (exact `cfg.alg`, `cfg.secretDist × uniform (Fin M → T.Seed)`, real PKE `failCheck`).
  5. **Pinned `kdfG` / `kdfH`**: `hKdfStart` and `hKdfEnd` now use `programHKdf` and `ctx.hKdf`
     directly; off-fiber agreement is proved internally via `programAt_ne`.
* **Still OPEN / CONDITIONAL**:
  1. `εTable13` and `εTable32` are explicit unreduced table-programming gaps (not bounded by
     MLWR/OW-CPA in Lean).
  2. `kdfAlg`/`kdfProj` (typed with `A.qRO .H_KDF`), `intOtherDecap`/`intRealDecap`,
     `diffOtherDecap`/`diffRealDecap`, `extSpecs`/`extFinalSteps`/`extProj`/`extInit`, and
     `ffpChain`/`ffpInit`/`ffpPreStep`/`ffpRS`/`ffpLastState`/`ffpReadCand` remain witness-chosen
     rather than structurally compiled from `A` and `cfg.alg` (Carbon 3.1 / Fable C3). -/
structure LiveHop12Witness [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) where
  /-- Unpublished-free intermediate probability (full outer average, collision-free). -/
  probNoUnpub : ℝ
  /-- `H_KDF`-decoupled intermediate probability (full outer average over `honestCtxNoSsDist`). -/
  probKdfGuard : ℝ
  /-- Intermediate probability at `hSameStart` (on `honestGame3Tables`, separated from
  `probKdfGuard` by the explicit unreduced gap `εTable13`). -/
  probSameStart : ℝ
  /-- Explicit nonnegative gap separating `probKdfGuard` from `probSameStart`
  (Game-1 programmed vs Game-3 unprogrammed table-programming transition; unreduced). -/
  εTable13 : ℝ
  /-- `0 ≤ εTable13`. -/
  hεTable13 : 0 ≤ εTable13
  /-- Table-programming gap bound `|probKdfGuard - probSameStart| ≤ εTable13`. -/
  hTable13 : |probKdfGuard - probSameStart| ≤ εTable13
  /-- Same-`epk`-guarded intermediate probability (full outer average over `honestCtxNoKDist`). -/
  probSameGuard : ℝ
  /-- Challenge-guarded intermediate probability (full outer average over `honestCtxNoSsKdfDist`). -/
  probGuarded : ℝ
  /-- Extracted + locally-validated probability. -/
  probExtracted : ℝ
  /-- Terminal probability of `ffpChain` (on `honestGame3Tables`, separated from
  `probHonestGame2NoColl` on `honestGame1Tables` by the explicit unreduced gap `εTable32`). -/
  probFfpEnd : ℝ
  /-- Explicit nonnegative gap separating `probFfpEnd` from `probHonestGame2NoColl`
  (Game-3 unprogrammed vs Game-1 programmed table-programming transition; unreduced). -/
  εTable32 : ℝ
  /-- `0 ≤ εTable32`. -/
  hεTable32 : 0 ≤ εTable32
  /-- Table-programming gap bound `|probFfpEnd - probHonestGame2NoColl| ≤ εTable32`. -/
  hTable32 : |probFfpEnd - probHonestGame2NoColl cfg A msgEnum b| ≤ εTable32
  /-- `H_div` hidden-prefix sub-probability. -/
  pDiv : ℝ
  /-- `H_pk` hidden-seed-fiber sub-probability. -/
  pPkFiber : ℝ
  /-- `rhoOf` cross-collision sub-probability. -/
  pRhoColl : ℝ
  /-- `H_pk` cross-collision sub-probability. -/
  pPkhColl : ℝ
  /-- Re-encryption spread sub-probability. -/
  pSpread : ℝ
  /-- Unpublished-diversifier step bound from `probHonestGame1NoColl`. -/
  hUnpubEq : |probHonestGame1NoColl cfg A b - probNoUnpub| ≤
    pDiv + pPkFiber + pRhoColl + pPkhColl + pSpread
  /-- `H_div` hidden-prefix bound. -/
  hUnpubDiv : pDiv ≤ 2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ)
  /-- `H_pk` hidden-seed-fiber bound. -/
  hUnpubPkFiber : pPkFiber ≤ 2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ)
  /-- Cross-collision bound. -/
  hUnpubColl : pRhoColl + pPkhColl ≤
    (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ)
  /-- Re-encryption spread bound. -/
  hUnpubSpread : pSpread ≤ (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹
  /-- Per-sample `H_KDF` hidden-`ss*`-fiber algorithm (witness-chosen; query budget `A.qRO .H_KDF`). -/
  kdfAlg : HonestCtxNoSs T m → LiveKdfQAlg T m (A.qRO .H_KDF) Z_int
  /-- Per-sample measurement projector for `kdfAlg`. -/
  kdfProj : HonestCtxNoSs T m →
    QState (LiveKdfDom T × BitVec m × Z_int) →ₗ[ℂ] QState (LiveKdfDom T × BitVec m × Z_int)
  /-- Projector proof for `kdfProj`. -/
  kdfProj_isProj : ∀ ctx,
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret; IsProj (kdfProj ctx)
  /-- `probNoUnpub` equals the full outer expectation over `honestCtxNoSsDist` of `kdfAlg`
  against the structurally pinned `programHKdf` table. -/
  hKdfStart : letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    probNoUnpub = ∑' ctx : HonestCtxNoSs T m, (honestCtxNoSsDist cfg ctx).toReal *
      ((∑ ss : T.SharedSecret, measProb (kdfProj ctx)
        (runQAlgBitVec (kdfAlg ctx)
          ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg))) /
        (Fintype.card T.SharedSecret : ℝ))
  /-- `probKdfGuard` equals the full outer expectation over `honestCtxNoSsDist` of `kdfAlg`
  against the structurally pinned base table `ctx.hKdf`. -/
  hKdfEnd : probKdfGuard = ∑' ctx : HonestCtxNoSs T m, (honestCtxNoSsDist cfg ctx).toReal *
    measProb (kdfProj ctx) (runQAlgBitVec (kdfAlg ctx) ctx.hKdf)
  /-- Per-sample `kStar`-free `otherDecap` oracle for `qromSampledIntCtxtAdversary` (witness-chosen). -/
  intOtherDecap : HonestCtxNoK T m → DecapQuery T → U12Outcome T.Note
  /-- Per-sample real decryption oracle family for the same-`epk` guard step (witness-chosen). -/
  intRealDecap : HonestCtxNoK T m → T.AeadKey → DecapQuery T → U12Outcome T.Note
  /-- Pointwise agreement outside valid same-`epk` forgeries on the real sample `(ctx, kStar)`. -/
  hSameAgree : ∀ (ctx : HonestCtxNoK T m) (kStar : T.AeadKey) (q : DecapQuery T),
    let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
    let qStar : DecapQuery T :=
      ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
    ¬ (isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome) →
    intRealDecap ctx kStar q = guardSameEpkOracle qStar (intOtherDecap ctx) q
  /-- `probSameStart` equals the `pkHashNoColl`-masked `honestCtxNoKDist × uniform T.AeadKey`
  expectation of `intRealDecap` on `honestGame3Tables`. -/
  hSameStart : letI : Fintype T.AeadKey := T.fintypeAeadKey
    probSameStart = ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
      ((∑ kStar : T.AeadKey,
        let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
        let qStar : DecapQuery T :=
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
        let pv : PublicView T M :=
          ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
        if pkHashNoColl cfg smp ctx.hPk then
          interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => intRealDecap ctx kStar)
        else 0) / (Fintype.card T.AeadKey : ℝ))
  /-- `probSameGuard` equals the `pkHashNoColl`-masked `honestCtxNoKDist × uniform T.AeadKey`
  expectation of `guardSameEpkOracle` on `honestGame3Tables` (with actual sampled `ctx.hKdf`). -/
  hSameEnd : letI : Fintype T.AeadKey := T.fintypeAeadKey
    probSameGuard = ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
      ((∑ kStar : T.AeadKey,
        let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
        let qStar : DecapQuery T :=
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
        let pv : PublicView T M :=
          ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
        if pkHashNoColl cfg smp ctx.hPk then
          interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => guardSameEpkOracle qStar (intOtherDecap ctx))
        else 0) / (Fintype.card T.AeadKey : ℝ))
  /-- Fresh-key AEAD acceptance bound `ε_fresh`. -/
  εFresh : ℝ
  /-- `εFresh` dominates `aeadFreshAcceptProb cfg.alg c`. -/
  hFresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh
  /-- Per-sample guarded fallback oracle for the different-`epk` guard step (witness-chosen). -/
  diffOtherDecap : HonestCtxNoSsKdf T m → DecapQuery T → U12Outcome T.Note
  /-- Per-sample real decryption oracle family for the different-`epk` guard step (receiving the
  actual sampled `hKdf`; witness-chosen). -/
  diffRealDecap : HonestCtxNoSsKdf T m → T.SharedSecret → LiveKdfTbl T m →
    DecapQuery T → U12Outcome T.Note
  /-- Pointwise agreement outside valid different-`epk` forgeries against the real `hKdf`. -/
  hDiffAgree : ∀ (ctx : HonestCtxNoSsKdf T m) (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T),
    let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
    let pv := honestView cfg smp b
    ¬ (isDiffEpkForgery pv.challenge q ∧
      (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt).isSome) →
    diffRealDecap ctx ss hKdf q = guardDiffEpkOracle pv.challenge (diffOtherDecap ctx) q
  /-- `probSameGuard` equals the `pkHashNoColl`-masked `honestCtxNoSsKdfDist × uniform ss × uniform hKdf`
  expectation on `honestGame3Tables` with the **actual sampled `hKdf`**. -/
  hDiffStart : letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    probSameGuard = ∑' ctx : HonestCtxNoSsKdf T m, (honestCtxNoSsKdfDist cfg ctx).toReal *
      ((∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
        let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
        if pkHashNoColl cfg smp ctx.hPk then
          interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => diffRealDecap ctx ss hKdf)
        else 0) / ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)))
  /-- `probGuarded` equals the `pkHashNoColl`-masked `honestCtxNoSsKdfDist × uniform ss × uniform hKdf`
  expectation of `guardDiffEpkOracle` on `honestGame3Tables` with the **actual sampled `hKdf`**. -/
  hDiffEnd : letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    probGuarded = ∑' ctx : HonestCtxNoSsKdf T m, (honestCtxNoSsKdfDist cfg ctx).toReal *
      ((∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
        let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
        if pkHashNoColl cfg smp ctx.hPk then
          interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => guardDiffEpkOracle (honestView cfg smp b).challenge (diffOtherDecap ctx))
        else 0) / ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)))
  /-- Round specs for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extSpecs : Fin qD → RoundSpec X_ext Z_ext α_ext m qD
  /-- Suffix steps for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extFinalSteps : List (SuffixStep X_ext Z_ext α_ext m qD)
  /-- Measurement projector for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extProj : CandState X_ext Z_ext α_ext m qD →ₗ[ℂ] CandState X_ext Z_ext α_ext m qD
  /-- Initial state for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extInit : CandState X_ext Z_ext α_ext m qD
  /-- `‖extInit‖ ≤ 1`. -/
  extInit_norm : ‖extInit‖ ≤ 1
  /-- Validity certificate for `CandidateExtraction`'s hybrid. -/
  extValid : HybridValid extSpecs extFinalSteps extProj ((2 : ℝ) ^ γ)⁻¹
  /-- Query-count bound for `CandidateExtraction`'s hybrid. -/
  extQFO : ∀ k : Fin qD, suffixFOSince extSpecs extFinalSteps k.val ≤ A.qRO .H_FO
  /-- `probGuarded = measProb extProj (hybridDiag ... 0 extInit)`. -/
  hExtStart : probGuarded = measProb extProj (hybridDiag extSpecs extFinalSteps 0 extInit)
  /-- `probExtracted = measProb extProj (hybridRecord ... qD extInit)`. -/
  hExtEnd : probExtracted = measProb extProj (hybridRecord extSpecs extFinalSteps qD extInit)
  /-- `RecordedHybridChain` for the linear `M-FFP-NG` failure reduction (witness-chosen). -/
  ffpChain : RecordedHybridChain State_ffp qD
  /-- Secret-free initial state map on published keys `Fin M → T.Pk`. -/
  ffpInit : (Fin M → T.Pk) → QState State_ffp
  /-- Norm bound on `ffpInit`. -/
  ffpInit_norm : ∀ pub, ‖ffpInit pub‖ ≤ 1
  /-- Secret-free pre-round step map on published keys `Fin M → T.Pk`. -/
  ffpPreStep : (Fin M → T.Pk) → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpPreStep`. -/
  ffpPreStep_contr : ∀ pub i, IsContraction (ffpPreStep pub i)
  /-- Secret-free simulator round operator map on published keys `Fin M → T.Pk`. -/
  ffpRS : (Fin M → T.Pk) → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpRS`. -/
  ffpRS_contr : ∀ pub i, IsContraction (ffpRS pub i)
  /-- Secret-free terminal state map on published keys `Fin M → T.Pk`. -/
  ffpLastState : (Fin M → T.Pk) → QState State_ffp
  /-- Norm bound on `ffpLastState`. -/
  ffpLastState_norm : ∀ pub, ‖ffpLastState pub‖ ≤ 1
  /-- Candidate readout function. -/
  ffpReadCand : State_ffp → Option (FfpCandidate (Fin M) T.Msg T.FoRand)
  /-- Honest challenge failure probability `δ_*`. -/
  δStar : ℝ
  /-- `0 ≤ δStar`. -/
  hδStar : 0 ≤ δStar
  /-- `StoppingSimLink` connecting `mkSecretFreeMFfpNgAdv` to `ffpChain` against the
  structurally pinned `(canonicalMFfpNgGameOfCfg cfg).toGame`. -/
  ffpLink :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Pk := T.decEqPk
    letI : DecidableEq T.Seed := T.decEqSeed
    StoppingSimLink (canonicalMFfpNgGameOfCfg cfg).toGame
      (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep ffpPreStep_contr
        ffpRS ffpRS_contr ffpLastState ffpLastState_norm ffpReadCand)
      ffpChain.roundFailProb δStar
  /-- Swapped-expectation independent-key failure bound `δInd`. -/
  δInd : ℝ
  /-- `mFfpNgGameIndProb (canonicalMFfpNgGameOfCfg cfg).toGame ffpAdv ≤ δInd`. -/
  hFfpInd :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Pk := T.decEqPk
    letI : DecidableEq T.Seed := T.decEqSeed
    mFfpNgGameIndProb (canonicalMFfpNgGameOfCfg cfg).toGame
      (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep ffpPreStep_contr
        ffpRS ffpRS_contr ffpLastState ffpLastState_norm ffpReadCand) ≤ δInd
  /-- `probExtracted = ffpChain.hybridProb 0`. -/
  hFfpStart : probExtracted = ffpChain.hybridProb 0
  /-- `probFfpEnd = ffpChain.hybridProb (Fin.last qD)` (separated from `probHonestGame2NoColl`
  by `εTable32` via `hTable32`). -/
  hFfpEnd : probFfpEnd = ffpChain.hybridProb (Fin.last qD)

/-- Structurally pinned canonical `M-FFP-NG` game for `LiveHop12Witness` (equals
`canonicalMFfpNgGameOfCfg cfg` definitionally — never witness-chosen). -/
noncomputable def LiveHop12Witness.ffpGame [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    {cfg : HonestQromConfig T M m}
    {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}
    (_W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ) cfg A msgEnum b) :
    CanonicalMFfpNgGame T M :=
  canonicalMFfpNgGameOfCfg cfg

/-- Explicit secret-free `MFfpNgAdv` extracted from `LiveHop12Witness`. -/
def LiveHop12Witness.ffpAdv [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    {cfg : HonestQromConfig T M m}
    {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ) cfg A msgEnum b) :
    MFfpNgAdv (Fin M → T.Pk) (Fin M) T.Msg T.FoRand State_ffp qD :=
  mkSecretFreeMFfpNgAdv W12.ffpInit W12.ffpInit_norm W12.ffpPreStep W12.ffpPreStep_contr
    W12.ffpRS W12.ffpRS_contr W12.ffpLastState W12.ffpLastState_norm W12.ffpReadCand

/-- Explicit sampled (non-collapsed), secret-free, and `kStar`-free `AeadIntCtxtAdversary`
extracted from `LiveHop12Witness` over `honestCtxNoKDist cfg`. -/
noncomputable def LiveHop12Witness.intCtxtAdv [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    {cfg : HonestQromConfig T M m}
    {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ) cfg A msgEnum b) :
    AeadIntCtxtAdversary T.AeadCt :=
  qromSampledIntCtxtAdversary cfg (honestCtxNoKDist cfg)
    (fun ctx j => ((ctx.withK (0#m)).pubKeys cfg j).2)
    (fun ctx => (ctx.withK (0#m)).challengeCt cfg)
    (fun ctx => (ctx.withK (0#m)).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
    W12.intOtherDecap A

/-- **Conditional Hop 1 → 2 sub-reduction (CF-01; renamed from `live_hop12_zero_residual_prob_le`).**
Fixes the `9366914` random-vs-zero KDF contradiction and dropped collision-free restriction,
pins `ffpGame` to `canonicalMFfpNgGameOfCfg cfg` and `kdfG`/`kdfH` to `programHKdf`/`ctx.hKdf`,
and separates the `honestGame1Tables` ↔ `honestGame3Tables` table-programming gaps into explicit
unreduced terms `W12.εTable13` and `W12.εTable32` (Fable C2). Remains **CONDITIONAL** on
`LiveHop12Witness` (see its docstring for remaining witness-chosen C3 fields). -/
theorem live_hop12_conditional_prob_le [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ) cfg A msgEnum b) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Pk := T.decEqPk
    letI : DecidableEq T.Seed := T.decEqSeed
    |probHonestGame1 cfg A b - probHonestGame2 cfg A msgEnum b| ≤
      liveHop12Bound (γ := γ) cfg A.qRO (cfg.challengePt b) W12.intCtxtAdv W12.εFresh
        W12.ffpGame.toGame W12.ffpAdv W12.δInd W12.εTable13 W12.εTable32 := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Pk := T.decEqPk; let _ : DecidableEq T.Seed := T.decEqSeed
  have hColl1 := honest_game1_to_noColl_prob_le cfg A b
  have hColl2 := honest_game2_to_noColl_prob_le cfg A msgEnum b
  have hUnpub := W12.hUnpubEq.trans (unpub_div_total_prob_le (N_seed := 2 ^ m) (N_h := 2 ^ m)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubDiv)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubPkFiber)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubColl) W12.hUnpubSpread)
  have hKdf : |W12.probNoUnpub - W12.probKdfGuard| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) := by
    rw [W12.hKdfStart, W12.hKdfEnd]
    exact kdf_hidden_fiber_sampled_prob_le (honestCtxNoSsDist cfg)
      W12.kdfAlg
      (fun ctx ss => (ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg)
      (fun ctx => ctx.hKdf)
      W12.kdfProj W12.kdfProj_isProj fun ctx ss t ht =>
        programAt_ne (fun heq => ht (by
          have := congrArg (fun x : LiveKdfDom T => x.2.2) heq
          simpa [HonestSample.challengeKdfKey, HonestSample.ssStar, HonestCtxNoSs.withSs] using this)) _ _
  have hSame : |W12.probSameStart - W12.probSameGuard| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) W12.intCtxtAdv).toReal := by
    rw [W12.hSameStart, W12.hSameEnd]
    exact same_epk_guard_sampled_masked_prob_le cfg (honestCtxNoKDist cfg)
      (fun ctx => pkHashNoColl cfg (ctx.withK (0#m)) ctx.hPk)
      (fun ctx j => ((ctx.withK (0#m)).pubKeys cfg j).2)
      (fun ctx => (ctx.withK (0#m)).challengeCt cfg)
      (fun ctx => (ctx.withK (0#m)).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
      W12.intOtherDecap W12.intRealDecap A b W12.hSameAgree
  have hDiff : |W12.probSameGuard - W12.probGuarded| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) + (qD : ℝ) * W12.εFresh := by
    rw [W12.hDiffStart, W12.hDiffEnd]
    exact diff_epk_guard_real_kdf_sampled_prob_le cfg A b
      W12.εFresh W12.hFresh W12.diffOtherDecap W12.diffRealDecap W12.hDiffAgree
  rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat] at hKdf
  have hExt : |W12.probGuarded - W12.probExtracted| ≤ gammaSpreadError qD (A.qRO .H_FO) γ := by
    rw [W12.hExtStart, W12.hExtEnd]
    exact live_hop1_extract_hybrid_prob_le W12.extValid W12.extQFO W12.extInit_norm
  have hFfp : |W12.probExtracted - W12.probFfpEnd| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv W12.ffpGame.toGame W12.ffpAdv +
        ((qD : ℝ) + 1) * W12.δInd := by
    rw [W12.hFfpStart, W12.hFfpEnd]
    exact recorded_hybrid_le_mFfpNg_indBound W12.ffpChain W12.hδStar W12.ffpLink W12.hFfpInd
  rw [abs_sub_comm (probHonestGame2 cfg A msgEnum b)] at hColl2
  unfold liveHop12Bound
  have hk_sum : 2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) +
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) =
      4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by ring
  linarith [hk_sum, W12.hTable13, W12.hTable32,
    abs_sub_le (probHonestGame1 cfg A b) (probHonestGame1NoColl cfg A b) W12.probNoUnpub,
    abs_sub_le (probHonestGame1 cfg A b) W12.probNoUnpub W12.probKdfGuard,
    abs_sub_le (probHonestGame1 cfg A b) W12.probKdfGuard W12.probSameStart,
    abs_sub_le (probHonestGame1 cfg A b) W12.probSameStart W12.probSameGuard,
    abs_sub_le (probHonestGame1 cfg A b) W12.probSameGuard W12.probGuarded,
    abs_sub_le (probHonestGame1 cfg A b) W12.probGuarded W12.probExtracted,
    abs_sub_le (probHonestGame1 cfg A b) W12.probExtracted W12.probFfpEnd,
    abs_sub_le (probHonestGame1 cfg A b) W12.probFfpEnd (probHonestGame2NoColl cfg A msgEnum b),
    abs_sub_le (probHonestGame1 cfg A b) (probHonestGame2NoColl cfg A msgEnum b)
      (probHonestGame2 cfg A msgEnum b)]

end Hop12

/-! ## Section 2: Hop 2.25 → 2.5 — Secret-free `MKeyOwCpaAdversary` (CF-04 Option 2) -/

/-- Structural bridge connecting `HonestQromConfig` to an `MKeyPkeScheme` (CF-04 Option 2:
`encodePk : T.Seed → Sample → T.Pk`, zero `invGenMat`, zero `genMat_injective`). -/
structure HonestMlwrBridge {T : XiphosTypes} {M m : ℕ}
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type} (cfg : HonestQromConfig T M m) where
  /-- Underlying `M`-key MLWR PKE scheme. -/
  pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg
  /-- Public matrix-expansion function `genMat : T.Seed → Matrix`. -/
  genMat : T.Seed → Matrix
  /-- Ephemeral secret-expansion function `genSecret : T.FoRand → EncSecret`. -/
  genSecret : T.FoRand → EncSecret
  /-- Public-key encoder taking the seed `rho` directly (`rfl` on Kopis `pk = (vecB, rho)`). -/
  encodePk : T.Seed → Sample → T.Pk
  /-- Ciphertext encoder. -/
  encodeCt : CtU × CtTag → T.Ct
  /-- Bijection between `T.SecretVec` and MLWR secrets. -/
  secretEquiv : T.SecretVec ≃ Secret
  /-- Secret distribution matches `cfg.secretDist`. -/
  secretDist_eq : pke.keyCfg.secretDist = cfg.secretDist.map secretEquiv
  /-- Public-key derivation matches `cfg.alg.derivePk`. -/
  derivePk_eq_encodePk : ∀ (s : T.SecretVec) (rho : T.Seed),
    cfg.alg.derivePk s rho =
      encodePk rho (pke.keyCfg.roundProd (genMat rho) (secretEquiv s))
  /-- PKE encryption matches `cfg.alg.pkeEncrypt`. -/
  encrypt_eq_pkeEncrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (msg : T.Msg),
    cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg =
      encodeCt (pke.encrypt (genMat rho) (pke.keyCfg.roundProd (genMat rho) (secretEquiv s))
        (genSecret r) msg)

/-- Query-measurement `PMF` returning `Sum.elim Prod.fst Prod.fst x` from query `k`. -/
noncomputable def measureMsgAtQueryPMF {T : XiphosTypes} {Z : Type*} [Fintype Z] {m q : ℕ}
    [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.CtHash]
    (A : QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m) Z q)
    (H : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) → BitVec m) (k : Fin q) : PMF T.Msg := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  refine ⟨fun msg => ENNReal.ofReal
    (‖queryProj {x | Sum.elim Prod.fst Prod.fst x = msg}
      (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2), ?_⟩
  have hsum : ∑ msg : T.Msg, ENNReal.ofReal (‖queryProj {x | Sum.elim Prod.fst Prod.fst x = msg}
      (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      sum_norm_sq_queryProj_fiber (fun x : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) =>
        Sum.elim Prod.fst Prod.fst x),
      norm_stateBeforeQueryBitVec A H k.castSucc, one_pow, ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _

/-- `measureMsgAtQueryPMF` hits `mStar` with probability `‖queryProj {fst = m*} ψ_k‖ ^ 2`. -/
theorem measureMsgAtQueryPMF_eq_toReal {T : XiphosTypes} {Z : Type*} [Fintype Z] {m q : ℕ}
    [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.CtHash]
    (A : QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m) Z q)
    (H : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) → BitVec m) (k : Fin q) (mStar : T.Msg) :
    letI : DecidableEq T.Msg := T.decEqMsg
    ((measureMsgAtQueryPMF A H k).map (fun m' => decide (mStar = m')) true).toReal =
      ‖queryProj {x | Sum.elim Prod.fst Prod.fst x = mStar}
        (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2 := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  rw [PMF.map_apply, tsum_eq_single mStar]
  · simp only [decide_true, ↓reduceIte, measureMsgAtQueryPMF]; exact ENNReal.toReal_ofReal (sq_nonneg _)
  · intro m' hm'; simp [hm'.symm]

section Hop234

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag]

/-- Sample tuple type for the Hop 2.25 → 2.5 two-oracle `O2H` expectation (CF-02).
Uses `rStar : T.FoRand` (expanded via `br.genSecret`) and includes `ssStarBits` so that both the
challenge ciphertext distribution and the programmed `H_KDF` table match `probHonestGame225` and
`probHonestGame25` identically. -/
abbrev LiveOwSample (T : XiphosTypes) (Sample : Type) (M m : ℕ) :=
  MLWRInstance T.Seed Sample M × T.Msg × T.FoRand × BitVec m × BitVec m ×
    LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
    (T.Pk → BitVec m) × LiveFoTbl T m × LiveKdfTbl T m

/-- Uniformly sample all 7 oracle tables and pass them to `f`. -/
noncomputable abbrev liveBind7Tables {α : Type*}
    (f : LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
      (T.Pk → BitVec m) → LiveFoTbl T m → LiveKdfTbl T m → PMF α) : PMF α :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  (uniform (LiveDivTbl T m)).bind fun hDiv => (uniform (T.Ct → BitVec m)).bind fun hCt =>
    (uniform (LiveSsTbl T m)).bind fun hSs => (uniform (LiveFbTbl T m)).bind fun hFb =>
      (uniform (T.Pk → BitVec m)).bind fun hPk => (uniform (LiveFoTbl T m)).bind fun hFO =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf => f hDiv hCt hSs hFb hPk hFO hKdf

/-- Joint sampling distribution over `LiveOwSample` for Hop 2.25 → 2.5 (CF-02).
Samples `rStar ← uniform T.FoRand` (expanded via `br.genSecret`), matching `probHonestGame225`
and `probHonestGame25` identically (no unproved `encSecretDist` substitution). -/
noncomputable abbrev liveOwDist (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg) :
    PMF (LiveOwSample T Sample M m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
  (mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
    (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
      (uniform (BitVec m)).bind fun ssStarBits => (uniform (BitVec m)).bind fun kStarBits =>
        liveBind7Tables fun hDiv hCt hSs hFb hPk hFO hKdf =>
          PMF.pure (inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)

/-- Project `A` to the `(H_FO, H_ss)` oracle pair at a sampled `LiveOwSample` with the **consistent
programmed `H_KDF` table** (`programAt (kaAgree ivkC epk*, epk*, ss*) k* hKdf`, CF-02). -/
noncomputable abbrev liveOwProj (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag)
    (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) :
    QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m)
      (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (A.qRO .H_FO + A.qRO .H_ss) :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  letI : DecidableEq T.Epk := T.decEqEpk
  letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let pk := fun j => encodePk (inst.1 j) (inst.2 j); let ctStar := encodeCt ctRaw
  let kdfProg : LiveKdfTbl T m :=
    programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar,
      cfg.codec.toSharedSecretEquiv ssStarBits) kStarBits hKdf
  let pv : PublicView T M := ⟨cfg.diversifiers, pk, cfg.ivkC,
    ⟨cfg.epkStar, cfg.alg.aeadEncrypt (cfg.codec.toAeadKeyEquiv kStarBits) (cfg.challengePt b), ctStar⟩⟩
  projectToTwoOracles (A.toInteractiveQAlg pv) (by decide : (XiphosOracleId.H_FO : XiphosOracleId) ≠ .H_ss)
    rfl rfl (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
    (dropOracle2 (mkLiveTables hDiv hCt hSs hFb hPk hFO kdfProg) .H_FO .H_ss)
    (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO kdfProg msgEnum)

/-- Reducible shorthand for the two-oracle `O2H` expectation bound in Hop 2.25 → 2.5 (CF-02),
now **proved internally** by `live_game225_to_game25_ow_le` over the exact sampling distribution
(`uniform T.FoRand` expanded by `br.genSecret`) and programmed `H_KDF` table. -/
noncomputable abbrev liveOwStepBound (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : DecidableEq T.Msg := T.decEqMsg
  ∑' x, (liveOwDist cfg br x).toReal *
    let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      sumFindProbBitVec (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
        (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          (br.genSecret rStar) mStar)
        ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
      (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar})

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Explicit secret-free `MKeyOwCpaAdversary`** measuring a random `(H_FO, H_ss)` query
against the consistent programmed `H_KDF` table. -/
noncomputable def liveOwCpaAdversary (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss) :
    MKeyOwCpaAdversary T.Seed Sample CtU CtTag T.Msg M := by
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  letI : Fintype T.Seed := T.fintypeSeed
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  exact
    { challengeIdx := cfg.challengeIdx
      guess := fun inst ctRaw => (uniform (BitVec m)).bind fun ssStarBits =>
        (uniform (BitVec m)).bind fun kStarBits =>
        liveBind7Tables fun hDiv hCt hSs hFb hPk hFO hKdf =>
          (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
            measureMsgAtQueryPMF (liveOwProj cfg encodePk encodeCt A msgEnum b inst ctRaw
              ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf) (Sum.elim hFO hSs) kIdx }

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Internal Hop 2.25 → 2.5 two-oracle `O2H` theorem (CF-02, CLOSED, zero `hOwStep` hypothesis).**
Proves `|probHonestGame225 - probHonestGame25| ≤ liveOwStepBound` directly from
`measProb_projectToTwoOracles_eq_interactiveProb` and `o2h_bitVec_dist_prob_le`, using the exact
sampling distribution (`uniform T.FoRand` expanded by `br.genSecret`) and consistent programmed
`programHKdf` table. -/
theorem live_game225_to_game25_ow_le (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    |probHonestGame225 cfg A msgEnum b - probHonestGame25 cfg A msgEnum b| ≤
      liveOwStepBound cfg br A msgEnum b := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Seed := T.decEqSeed; let _ : DecidableEq T.Div := T.decEqDiv
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let F225 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)
  let F25 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame25Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)
  let OwTerm (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    let pv := honestView cfg smp b
    let B := A.toInteractiveQAlg pv
    let O := fun _ : Fin qD => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2)
      (smp.challengeCt cfg) smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum
    let H_rest2 := dropOracle2 (smp.honestGame25Tables cfg hCt hPk hFO) .H_FO .H_ss
    let A2 := projectToTwoOracles B (by decide : (XiphosOracleId.H_FO : XiphosOracleId) ≠ .H_ss)
      rfl rfl (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash) H_rest2 O
    2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      sumFindProbBitVec A2 (Sum.elim hFO smp.hSs) {q | Sum.elim Prod.fst Prod.fst q = smp.mStar})
  have hF225 : ∀ smp hCt hPk hFO, 0 ≤ F225 smp hCt hPk hFO ∧ F225 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have hF25 : ∀ smp hCt hPk hFO, 0 ≤ F25 smp hCt hPk hFO ∧ F25 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have hpt : ∀ smp hCt hPk hFO,
      |F225 smp hCt hPk hFO - F25 smp hCt hPk hFO| ≤ OwTerm smp hCt hPk hFO := by
    intro smp hCt hPk hFO
    let pv := honestView cfg smp b
    let B := A.toInteractiveQAlg pv
    let O := fun _ : Fin qD => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2)
      (smp.challengeCt cfg) smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum
    let H_rest2 := dropOracle2 (smp.honestGame25Tables cfg hCt hPk hFO) .H_FO .H_ss
    have htbl1 : mergeTables2 .H_FO .H_ss H_rest2 (smp.programHFO cfg hPk hFO)
        (smp.programHSs cfg hCt) = smp.honestGame1Tables cfg hCt hPk hFO :=
      funext fun i => by cases i <;> simp [mergeTables2, H_rest2, dropOracle2,
        HonestSample.honestGame1Tables, HonestSample.honestGame25Tables]
    have htbl25 : mergeTables2 .H_FO .H_ss H_rest2 hFO smp.hSs =
        smp.honestGame25Tables cfg hCt hPk hFO :=
      funext fun i => by cases i <;> simp [mergeTables2, H_rest2, dropOracle2,
        HonestSample.honestGame25Tables]
    have hm1 := measProb_projectToTwoOracles_eq_interactiveProb (m := m) B
      (by decide : (XiphosOracleId.H_FO : XiphosOracleId) ≠ .H_ss) rfl rfl
      (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash) H_rest2 O
      (smp.programHFO cfg hPk hFO) (smp.programHSs cfg hCt)
    have hm2 := measProb_projectToTwoOracles_eq_interactiveProb (m := m) B
      (by decide : (XiphosOracleId.H_FO : XiphosOracleId) ≠ .H_ss) rfl rfl
      (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash) H_rest2 O hFO smp.hSs
    rw [htbl1] at hm1; rw [htbl25] at hm2
    change |interactiveProb B (smp.honestGame1Tables cfg hCt hPk hFO) O -
        interactiveProb B (smp.honestGame25Tables cfg hCt hPk hFO) O| ≤ _
    rw [← hm1, ← hm2]
    exact o2h_bitVec_dist_prob_le
      (projectToTwoOracles B (by decide : (XiphosOracleId.H_FO : XiphosOracleId) ≠ .H_ss)
        rfl rfl (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash) H_rest2 O)
      (projectTwoOutProj_isProj B .H_FO .H_ss O)
      (fun q hq => by
        cases q with
        | inl x =>
          refine programAt_ne (fun heq => hq ?_) _ _
          simpa [HonestSample.challengeFoKey] using congrArg Prod.fst heq
        | inr x =>
          refine programAt_ne (fun heq => hq ?_) _ _
          simpa [HonestSample.challengeSsKey] using congrArg Prod.fst heq)
  -- Sum over `honestFullDist cfg` (without needing `OwTerm ≤ 1`, using direct `Summable` via `min 1`)
  rw [show probHonestGame225 cfg A msgEnum b = honestFullAvg cfg F225 from rfl,
    show probHonestGame25 cfg A msgEnum b = honestFullAvg cfg F25 from rfl,
    honestFullAvg_eq_tsum cfg F225 hF225, honestFullAvg_eq_tsum cfg F25 hF25]
  let P := HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m
  have hsum_fn : ∀ (H : P → ℝ), (∀ p, 0 ≤ H p ∧ H p ≤ 1) →
      Summable fun p => (honestFullDist cfg p).toReal * H p := fun H hH =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun p => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH p).2)
          (honestFullDist cfg p)).trans_eq (honestFullDist cfg).tsum_coe)).congr
      fun p => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH p).1]
  have hOw_nn : ∀ p : P, 0 ≤ OwTerm p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => by positivity
  -- Bound via `∑' p, μ(p) * min 1 (OwTerm p) ≤ ∑' p, μ(p) * OwTerm p`
  have hmin_mem : ∀ p : P, 0 ≤ min (1 : ℝ) (OwTerm p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      min (1 : ℝ) (OwTerm p.1 p.2.1 p.2.2.1 p.2.2.2) ≤ 1 :=
    fun p => ⟨le_min zero_le_one (hOw_nn p), min_le_left _ _⟩
  have hstep_min :
      |(∑' p : P, (honestFullDist cfg p).toReal * F225 p.1 p.2.1 p.2.2.1 p.2.2.2) -
        (∑' p : P, (honestFullDist cfg p).toReal * F25 p.1 p.2.1 p.2.2.1 p.2.2.2)| ≤
      ∑' p : P, (honestFullDist cfg p).toReal * min (1 : ℝ) (OwTerm p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    abs_pmf_tsum_sub_le_pt_cap (honestFullDist cfg)
      (fun p : P => F225 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p : P => F25 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p : P => min (1 : ℝ) (OwTerm p.1 p.2.1 p.2.2.1 p.2.2.2))
      (fun p => hF225 p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun p => hF25 p.1 p.2.1 p.2.2.1 p.2.2.2) hmin_mem fun p =>
      le_min (abs_le.mpr ⟨by linarith [(hF225 p.1 p.2.1 p.2.2.1 p.2.2.2).1,
                                       (hF25 p.1 p.2.1 p.2.2.1 p.2.2.2).2],
                          by linarith [(hF225 p.1 p.2.1 p.2.2.1 p.2.2.2).2,
                                       (hF25 p.1 p.2.1 p.2.2.1 p.2.2.2).1]⟩)
        (hpt p.1 p.2.1 p.2.2.1 p.2.2.2)
  -- Rewrite the `honestFullDist` expectation of `OwTerm` to `liveOwStepBound` via `map`
  let φ (p : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m) :
      LiveOwSample T Sample M m :=
    let ⟨smp, hCt, hPk, hFO⟩ := p
    (⟨fun j => smp.rhoOf (cfg.diversifiers j),
      fun j => br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers j)))
        (br.secretEquiv smp.secretVec)⟩,
      smp.mStar, smp.rStar cfg, smp.ssStarBits, smp.kStarBits,
      smp.hDiv, hCt, smp.hSs, smp.hFb, hPk, hFO, smp.hKdf)
  have hmap : (honestFullDist cfg).map φ = liveOwDist cfg br := by
    unfold honestFullDist honestSampleDist liveOwDist mlwrRealDist MLWRConfig.ofSeeded
    rw [br.secretDist_eq]
    simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (cfg.secretDist.bind ·) (funext fun s => ?_)
    have hrho := uniform_map_restrict_equiv (β := T.Seed) cfg.diversifiers_injective
    rw [← hrho, PMF.bind_map]
    refine congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
      congrArg ((uniform T.Msg).bind ·) (funext fun mStar => ?_))
    rw [show uniform T.FoRand = (uniform (BitVec m)).map cfg.codec.toFoRandEquiv from
        (uniform_map_equiv cfg.codec.toFoRandEquiv).symm, PMF.bind_map]
    refine congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits =>
      congrArg ((uniform (BitVec m)).bind ·) (funext fun ssBits =>
        congrArg ((uniform (BitVec m)).bind ·) (funext fun kBits => ?_)))
    unfold liveBind7Tables
    refine congrArg ((uniform (LiveDivTbl T m)).bind ·) (funext fun hDiv => ?_)
    -- LHS order: `hSs, hFb, hKdf, hCt, hPk, hFO`
    -- RHS order: `hCt, hSs, hFb, hPk, hFO, hKdf`
    -- Step 1: move `hKdf` past `hCt, hPk, hFO` → `hSs, hFb, hCt, hPk, hFO, hKdf`
    conv_lhs =>
      arg 2; ext hSs; arg 2; ext hFb; rw [PMF.bind_comm]; arg 2; ext hCt
      rw [PMF.bind_comm]; arg 2; ext hPk; rw [PMF.bind_comm]
    -- Step 2: move `hFb` past `hCt` → `hSs, hCt, hFb, hPk, hFO, hKdf`
    conv_lhs => arg 2; ext hSs; rw [PMF.bind_comm]
    -- Step 3: move `hSs` past `hCt` → `hCt, hSs, hFb, hPk, hFO, hKdf`
    conv_lhs => rw [PMF.bind_comm]
    rfl
  let g (x : LiveOwSample T Sample M m) : ℝ :=
    let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      sumFindProbBitVec (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
        (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          (br.genSecret rStar) mStar)
        ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
      (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar})
  have hOw_eq_g : ∀ p, OwTerm p.1 p.2.1 p.2.2.1 p.2.2.2 = g (φ p) := by
    rintro ⟨smp, hCt, hPk, hFO⟩
    have hpk_eq : (fun j => br.encodePk (smp.rhoOf (cfg.diversifiers j))
        (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers j)))
          (br.secretEquiv smp.secretVec))) = fun j => (smp.pubKeys cfg j).2 :=
      funext fun j => (br.derivePk_eq_encodePk smp.secretVec (smp.rhoOf (cfg.diversifiers j))).symm
    have hct_eq : br.encodeCt (br.pke.encrypt (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
        (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
          (br.secretEquiv smp.secretVec)) (br.genSecret (smp.rStar cfg)) smp.mStar) =
        smp.challengeCt cfg :=
      (br.encrypt_eq_pkeEncrypt smp.secretVec (smp.rhoOf (cfg.diversifiers cfg.challengeIdx))
        (smp.rStar cfg) smp.mStar).symm
    have hrest_eq : dropOracle2 (mkLiveTables smp.hDiv hCt smp.hSs smp.hFb hPk hFO
          (programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar,
            cfg.codec.toSharedSecretEquiv smp.ssStarBits) smp.kStarBits smp.hKdf)) .H_FO .H_ss =
        dropOracle2 (smp.honestGame25Tables cfg hCt hPk hFO) .H_FO .H_ss :=
      funext fun i => by cases i; all_goals rfl
    have hsim_eq :
        liveSimOracleFull cfg
          (fun j => br.encodePk (smp.rhoOf (cfg.diversifiers j))
            (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers j)))
              (br.secretEquiv smp.secretVec)))
          (br.encodeCt (br.pke.encrypt
            (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
            (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
              (br.secretEquiv smp.secretVec))
            (br.genSecret (smp.rStar cfg)) smp.mStar))
          smp.hDiv hCt smp.hSs smp.hFb hPk hFO
          (programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar,
            cfg.codec.toSharedSecretEquiv smp.ssStarBits) smp.kStarBits smp.hKdf) msgEnum =
        liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
          smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum := by
      rw [hpk_eq, hct_eq]; rfl
    have hpv_eq : (⟨cfg.diversifiers,
          fun j => br.encodePk (smp.rhoOf (cfg.diversifiers j))
            (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers j)))
              (br.secretEquiv smp.secretVec)),
          cfg.ivkC,
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt (cfg.codec.toAeadKeyEquiv smp.kStarBits) (cfg.challengePt b),
            br.encodeCt (br.pke.encrypt
              (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
              (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
                (br.secretEquiv smp.secretVec))
              (br.genSecret (smp.rStar cfg)) smp.mStar)⟩⟩ : PublicView T M) =
        honestView cfg smp b := by
      unfold honestView HonestSample.challengeQuery HonestSample.challengeAeadCt HonestSample.kStar
      rw [hpk_eq, hct_eq]
    dsimp only [OwTerm, φ, g, liveOwProj]
    rw [hrest_eq, hsim_eq, hpv_eq]
    congr 3
  have hle_sum : ∑' p, (honestFullDist cfg p).toReal * min (1 : ℝ) (OwTerm p.1 p.2.1 p.2.2.1 p.2.2.2) ≤
      ∑' p, (honestFullDist cfg p).toReal * g (φ p) := by
    have hfg : ∀ p, 0 ≤ g (φ p) ∧ g (φ p) ≤ 2 * (A.qRO .H_FO + A.qRO .H_ss : ℕ) := by
      intro p; rw [← hOw_eq_g p]; dsimp only [OwTerm]
      refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (by norm_num)⟩
      calc Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * sumFindProbBitVec _ _ _)
          ≤ Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
              ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ)) := by
            refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            unfold sumFindProbBitVec sumFindProbWith
            calc ∑ k : Fin (A.qRO .H_FO + A.qRO .H_ss),
                    ‖queryProj _ (stateBeforeQueryWith _ _ k.castSucc)‖ ^ 2
                ≤ ∑ _k : Fin (A.qRO .H_FO + A.qRO .H_ss), (1 : ℝ) :=
                  Finset.sum_le_sum fun k _ =>
                    measProb_le_one (queryProj_isProj _)
                      (norm_stateBeforeQueryWith _ (bitVecXorOracle_isUnitary _) _).le
              _ = _ := by simp
        _ = _ := Real.sqrt_mul_self (Nat.cast_nonneg _)
    have hsum_g : Summable fun p => (honestFullDist cfg p).toReal * g (φ p) :=
      Summable.of_nonneg_of_le (fun p => mul_nonneg ENNReal.toReal_nonneg (hfg p).1)
        (fun p => mul_le_mul_of_nonneg_left (hfg p).2 ENNReal.toReal_nonneg)
        ((ENNReal.summable_toReal (by rw [(honestFullDist cfg).tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)
    exact (hsum_fn _ hmin_mem).tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans_eq (hOw_eq_g p)) ENNReal.toReal_nonneg) hsum_g
  have hpush : ∑' p, (honestFullDist cfg p).toReal * g (φ p) =
      ∑' x, (liveOwDist cfg br x).toReal * g x := by
    rw [← hmap]
    have hpos_g : ∀ x, 0 ≤ g x := fun _ => by dsimp only [g]; positivity
    have hsum_lhs : ∑' p : P, (honestFullDist cfg p).toReal * g (φ p) =
        ((∑' p : P, honestFullDist cfg p * ENNReal.ofReal (g (φ p)))).toReal := by
      rw [ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p)) ENNReal.ofReal_ne_top]
      exact tsum_congr fun p => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos_g (φ p))]
    have hsum_rhs : ∑' x, ((honestFullDist cfg).map φ x).toReal * g x =
        ((∑' x, ((honestFullDist cfg).map φ x) * ENNReal.ofReal (g x))).toReal := by
      rw [ENNReal.tsum_toReal_eq fun x => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ x)) ENNReal.ofReal_ne_top]
      exact tsum_congr fun x => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos_g x)]
    rw [hsum_lhs, hsum_rhs]; congr 1
    let _ : DecidableEq (LiveOwSample T Sample M m) := Classical.decEq _
    have hstep : ∀ x, ((honestFullDist cfg).map φ x) * ENNReal.ofReal (g x) =
        ∑' p : P, (if x = φ p then honestFullDist cfg p else 0) * ENNReal.ofReal (g x) := fun x => by
      rw [PMF.map_apply, ENNReal.tsum_mul_right]
    simp_rw [hstep]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun p => ?_
    rw [tsum_eq_single (φ p)]
    · simp
    · intro x hx; simp [hx]
  exact hstep_min.trans (hle_sum.trans_eq hpush)

omit [Fintype Matrix] [Nonempty Matrix] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Seeded OW-CPA reduction of `liveOwStepBound` via `jensen_sqrt_pmf_le` (CF-02).**
Connects `liveOwStepBound` directly to `liveOwCpaAdversary`'s winning probability when `rStar` is
sampled from `uniform T.FoRand` and expanded by `br.genSecret` (using `hqOwPos` and
`jensen_sqrt_pmf_le`). -/
theorem liveOwStepBound_le_owCpa_sqrt (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    letI : DecidableEq T.Msg := T.decEqMsg
    liveOwStepBound cfg br A msgEnum b ≤
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt ((((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
          (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
            ((liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos).guess inst
              (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
                (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.Seed := T.decEqSeed; let _ : DecidableEq T.Div := T.decEqDiv
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.CtHash := T.decEqCtHash
  let _ : DecidableEq T.PkHash := T.decEqPkHash; let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  let _ : DecidableEq T.Epk := T.decEqEpk; let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Pk := T.decEqPk
  set q := A.qRO .H_FO + A.qRO .H_ss
  have : Nonempty (Fin q) := ⟨⟨0, hqOwPos⟩⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqOwPos
  have hFT : Fintype (LiveOwSample T Sample M m) := by
    letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Fintype T.PkHash := T.fintypePkHash
    letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    have : Fintype (LiveDivTbl T m) := Pi.instFintype
    have : Fintype (T.Ct → BitVec m) := Pi.instFintype
    have : Fintype (LiveSsTbl T m) := Pi.instFintype
    have : Fintype (LiveFbTbl T m) := Pi.instFintype
    have : Fintype (T.Pk → BitVec m) := Pi.instFintype
    have : Fintype (LiveFoTbl T m) := Pi.instFintype
    have : Fintype (LiveKdfTbl T m) := @Pi.instFintype _ _ _ _ (fun _ => inferInstance)
    have : Fintype (MLWRInstance T.Seed Sample M) := instFintypeProd _ _
    exact instFintypeProd _ _
  let _ : Fintype (LiveOwSample T Sample M m) := hFT
  let f (x : LiveOwSample T Sample M m) : ℝ :=
    let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    sumFindProbBitVec (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
      (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
        (br.genSecret rStar) mStar)
      ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
      (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar}
  have hf_nn : ∀ x, 0 ≤ f x := fun _ => by
    unfold f sumFindProbBitVec sumFindProbWith
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlhs : liveOwStepBound cfg br A msgEnum b =
      2 * Real.sqrt (q : ℝ) * ∑ x : LiveOwSample T Sample M m,
        (liveOwDist cfg br x).toReal * Real.sqrt (f x) := by
    unfold liveOwStepBound
    rw [tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      dsimp only [f]; rw [Real.sqrt_mul hq_pos.le]; ring
  have hwin : (((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
          ((liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos).guess inst
            (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal =
      (∑ x : LiveOwSample T Sample M m, (liveOwDist cfg br x).toReal * f x) / (q : ℝ) := by
    have hrew : ((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
          ((liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos).guess inst
            (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) =
      (liveOwDist cfg br).bind fun x =>
        let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
        (uniform (Fin q)).bind fun kIdx =>
          (measureMsgAtQueryPMF (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
            (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)
            ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf) (Sum.elim hFO hSs) kIdx).map
            fun m' => decide (mStar = m') := by
      unfold liveOwDist liveOwCpaAdversary liveBind7Tables
      simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_bind]; rfl
    rw [hrew, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, mul_div_assoc]; congr 1
    rcases x with ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩
    dsimp only [f]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    have hk_eq : ∀ kIdx : Fin q,
        ((uniform (Fin q)) kIdx *
          ((measureMsgAtQueryPMF (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b
            inst (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)
            ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf) (Sum.elim hFO hSs)
            kIdx).map fun m' => decide (mStar = m')) true).toReal =
        (q : ℝ)⁻¹ * ‖queryProj {y | Sum.elim Prod.fst Prod.fst y = mStar}
          (stateBeforeQueryBitVec (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b
            inst (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)
            ssStarBits kStarBits hDiv hCt hSs hFb hPk hFO hKdf) (Sum.elim hFO hSs)
            kIdx.castSucc)‖ ^ 2 := fun kIdx => by
      rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin, measureMsgAtQueryPMF_eq_toReal]
    rw [Finset.sum_congr rfl fun kIdx _ => hk_eq kIdx, ← Finset.mul_sum, inv_mul_eq_div]
    rfl
  rw [hlhs, hwin]
  calc 2 * Real.sqrt (q : ℝ) * ∑ x : LiveOwSample T Sample M m,
          (liveOwDist cfg br x).toReal * Real.sqrt (f x)
      ≤ 2 * Real.sqrt (q : ℝ) * Real.sqrt (∑ x : LiveOwSample T Sample M m,
          (liveOwDist cfg br x).toReal * f x) :=
        mul_le_mul_of_nonneg_left (jensen_sqrt_pmf_le (liveOwDist cfg br) f hf_nn) (by positivity)
    _ = 2 * (q : ℝ) * Real.sqrt ((∑ x : LiveOwSample T Sample M m,
          (liveOwDist cfg br x).toReal * f x) / (q : ℝ)) := by
        rw [Real.sqrt_div (Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hf_nn x))]
        have hsqrt_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        have hmul_sq : (q : ℝ) / Real.sqrt (q : ℝ) = Real.sqrt (q : ℝ) := by
          rw [div_eq_iff hsqrt_ne]; exact (Real.mul_self_sqrt hq_pos.le).symm
        calc 2 * Real.sqrt (q : ℝ) * Real.sqrt (∑ x : LiveOwSample T Sample M m,
                (liveOwDist cfg br x).toReal * f x)
            = 2 * ((q : ℝ) / Real.sqrt (q : ℝ)) * Real.sqrt (∑ x : LiveOwSample T Sample M m,
                (liveOwDist cfg br x).toReal * f x) := by rw [hmul_sq]
          _ = 2 * (q : ℝ) * (Real.sqrt (∑ x : LiveOwSample T Sample M m,
                (liveOwDist cfg br x).toReal * f x) / Real.sqrt (q : ℝ)) := by ring

/-! ## Section 3: Internal `hGame3Match` proof (CF-02), Hop 3 → 4, and Game 4 AEAD -/

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Internal `hGame3Match` theorem (CF-02, zero hypothesis).**
Proves identically that `probHonestGame3 cfg A msgEnum b` equals `probHonestGame3Gen` by
pushing `(cfg.secretDist, uniform (T.Div → T.Seed))` to `mlwrRealDist (liveSeededKeyCfg ...)`
via `br.secretDist_eq` and `restrict_injective_isRegularMap cfg.diversifiers_injective`,
decoding `rStarBits` and `kStarBits` via `cfg.codec`, and summing out the unused `ssStarBits`. -/
theorem probHonestGame3_eq_game3Gen (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    probHonestGame3 cfg A msgEnum b =
      probHonestGame3Gen cfg br.pke br.genMat br.genSecret br.encodePk br.encodeCt A msgEnum b := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Seed := T.decEqSeed; let _ : DecidableEq T.Div := T.decEqDiv
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let F3 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame3Tables hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)
  have hF3 : ∀ smp hCt hPk hFO, 0 ≤ F3 smp hCt hPk hFO ∧ F3 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  rw [show probHonestGame3 cfg A msgEnum b = honestFullAvg cfg F3 from rfl,
    honestFullAvg_eq_tsum cfg F3 hF3]
  have hrew : (∑' p : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m,
        (honestFullDist cfg p).toReal * F3 p.1 p.2.1 p.2.2.1 p.2.2.2) =
      (((honestFullDist cfg).bind fun p => bernoulliPMF (F3 p.1 p.2.1 p.2.2.1 p.2.2.2)
        (hF3 _ _ _ _).1 (hF3 _ _ _ _).2) true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    exact tsum_congr fun p => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
  rw [hrew]; congr 1; congr 1
  unfold honestFullDist honestSampleDist mlwrRealDist MLWRConfig.ofSeeded liveSampleRun
  rw [br.secretDist_eq]
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (cfg.secretDist.bind ·) (funext fun s => ?_)
  have hrho : (uniform (T.Div → T.Seed)).map (fun rhoOf j => rhoOf (cfg.diversifiers j)) =
      uniform (Fin M → T.Seed) := uniform_map_restrict_equiv cfg.diversifiers_injective
  rw [show ((uniform (Fin M → T.Seed)).bind fun A_seed =>
      (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
      (uniform T.AeadKey).bind fun kStar =>
      liveBind4Tables fun hDiv hSs hFb hKdf =>
        liveSimBernoulli cfg A msgEnum
          (fun j => br.encodePk (A_seed j) (br.pke.keyCfg.roundProd (br.genMat (A_seed j)) (br.secretEquiv s)))
          (br.encodeCt (br.pke.encrypt (br.genMat (A_seed cfg.challengeIdx))
            (br.pke.keyCfg.roundProd (br.genMat (A_seed cfg.challengeIdx)) (br.secretEquiv s))
            (br.genSecret rStar) mStar))
          (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) hDiv hSs hFb hKdf) =
    (uniform (T.Div → T.Seed)).bind fun rhoOf =>
      (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
      (uniform T.AeadKey).bind fun kStar =>
      liveBind4Tables fun hDiv hSs hFb hKdf =>
        liveSimBernoulli cfg A msgEnum
          (fun j => cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))
          (cfg.alg.pkeEncrypt rStar (cfg.alg.derivePk s (rhoOf (cfg.diversifiers cfg.challengeIdx))) mStar)
          (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) hDiv hSs hFb hKdf by
      rw [← hrho, PMF.bind_map]
      refine congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
        congrArg ((uniform T.Msg).bind ·) (funext fun mStar =>
          congrArg ((uniform T.FoRand).bind ·) (funext fun rStar =>
            congrArg ((uniform T.AeadKey).bind ·) (funext fun kStar => ?_))))
      simp_rw [← br.derivePk_eq_encodePk, ← br.encrypt_eq_pkeEncrypt]]
  refine congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
    congrArg ((uniform T.Msg).bind ·) (funext fun mStar => ?_))
  rw [show uniform T.FoRand = (uniform (BitVec m)).map cfg.codec.toFoRandEquiv from
      (uniform_map_equiv cfg.codec.toFoRandEquiv).symm, PMF.bind_map]
  refine congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits => ?_)
  -- Drop unused `ssBits`
  have hdrop : (uniform (BitVec m)).bind (fun _ssBits =>
      (uniform (BitVec m)).bind fun kBits =>
      (uniform (LiveDivTbl T m)).bind fun hDiv => (uniform (LiveSsTbl T m)).bind fun hSs =>
      (uniform (LiveFbTbl T m)).bind fun hFb => (uniform (LiveKdfTbl T m)).bind fun hKdf =>
      (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (LiveFoTbl T m)).bind fun hFO =>
        bernoulliPMF (F3 ⟨s, rhoOf, mStar, rBits, _ssBits, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hFO)
          (hF3 _ _ _ _).1 (hF3 _ _ _ _).2) =
    (uniform (BitVec m)).bind fun kBits =>
      (uniform (LiveDivTbl T m)).bind fun hDiv => (uniform (LiveSsTbl T m)).bind fun hSs =>
      (uniform (LiveFbTbl T m)).bind fun hFb => (uniform (LiveKdfTbl T m)).bind fun hKdf =>
      (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (LiveFoTbl T m)).bind fun hFO =>
        bernoulliPMF (F3 ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hFO)
          (hF3 _ _ _ _).1 (hF3 _ _ _ _).2 := by
    have hconst : ∀ ssBits : BitVec m,
        (fun kBits hDiv hSs hFb hKdf hCt hPk hFO =>
          F3 ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hFO) =
        (fun kBits hDiv hSs hFb hKdf hCt hPk hFO =>
          F3 ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hFO) :=
      fun _ => rfl
    ext u; rw [PMF.bind_apply]
    trans ∑' _ss : BitVec m, (uniform (BitVec m)) _ss *
      ((uniform (BitVec m)).bind fun kBits =>
        (uniform (LiveDivTbl T m)).bind fun hDiv => (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb => (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (LiveFoTbl T m)).bind fun hFO =>
          bernoulliPMF (F3 ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hFO)
            (hF3 _ _ _ _).1 (hF3 _ _ _ _).2) u
    · exact tsum_congr fun _ => rfl
    · rw [ENNReal.tsum_mul_right, (uniform (BitVec m)).tsum_coe, one_mul]
  rw [hdrop, show uniform T.AeadKey = (uniform (BitVec m)).map cfg.codec.toAeadKeyEquiv from
      (uniform_map_equiv cfg.codec.toAeadKeyEquiv).symm]
  dsimp only [Function.comp_apply]
  rw [PMF.bind_map]
  refine congrArg ((uniform (BitVec m)).bind ·) (funext fun kBits => ?_)
  unfold liveBind4Tables
  refine congrArg ((uniform (LiveDivTbl T m)).bind ·) (funext fun hDiv =>
    congrArg ((uniform (LiveSsTbl T m)).bind ·) (funext fun hSs =>
      congrArg ((uniform (LiveFbTbl T m)).bind ·) (funext fun hFb =>
        congrArg ((uniform (LiveKdfTbl T m)).bind ·) (funext fun hKdf => ?_))))
  -- Show the 3-table Bernoulli bind matches `liveSimBernoulli`
  let f3 (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) : ℝ :=
    F3 ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hFO
  have hf3 : ∀ hCt hPk hFO, 0 ≤ f3 hCt hPk hFO ∧ f3 hCt hPk hFO ≤ 1 := fun _ _ _ => hF3 _ _ _ _
  have htrue : ((uniform (T.Ct → BitVec m)).bind fun hCt =>
      (uniform (T.Pk → BitVec m)).bind fun hPk => (uniform (LiveFoTbl T m)).bind fun hFO =>
        bernoulliPMF (f3 hCt hPk hFO) (hf3 _ _ _).1 (hf3 _ _ _).2) true =
    ENNReal.ofReal (avgCtPkFo f3) := by
    have hr : (((uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk => (uniform (LiveFoTbl T m)).bind fun hFO =>
          bernoulliPMF (f3 hCt hPk hFO) (hf3 _ _ _).1 (hf3 _ _ _).2) true).toReal =
        avgCtPkFo f3 := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hmid : ∀ hCt, (((uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (LiveFoTbl T m)).bind fun hFO =>
            bernoulliPMF (f3 hCt hPk hFO) (hf3 _ _ _).1 (hf3 _ _ _).2) true).toReal =
          (∑ hPk, ∑ hFO, f3 hCt hPk hFO) /
            ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) :=
        fun hCt => by
          rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
          simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            pmfBind_bernoulli_true_toReal _ _ (fun hFO => hf3 hCt _ hFO),
            uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ← Finset.mul_sum, inv_mul_eq_div, div_div, mul_comm]
      simp_rw [hmid, ← Finset.mul_sum, inv_mul_eq_div, ← Finset.sum_div, div_div]
      unfold avgCtPkFo; ring_nf
    rw [← hr, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
  ext u; cases u
  · have ht := PMF.tsum_coe ((uniform (T.Ct → BitVec m)).bind fun hCt =>
      (uniform (T.Pk → BitVec m)).bind fun hPk => (uniform (LiveFoTbl T m)).bind fun hFO =>
        bernoulliPMF (f3 hCt hPk hFO) (hf3 _ _ _).1 (hf3 _ _ _).2)
    rw [tsum_fintype, Fintype.sum_bool, add_comm] at ht
    have hfalse := ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) ht
    rw [hfalse, htrue, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (avgCtPkFo_mem_Icc_cap f3 hf3).1]
    rfl
  · exact htrue

/-- Distinguisher for the CF-04 `genSecret` hop (`probHonestGame3Gen → probHonestGame3Mlwr`). -/
noncomputable def liveGame3GenSecretDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    EncSecret → PMF Bool :=
  fun rStar =>
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
        liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
          (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
            rStar mStar))

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **CF-04 `genSecret` hop (`probHonestGame3Gen → probHonestGame3Mlwr`).** -/
theorem live_hop3_genSecret_prob_le (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (genSecret : T.FoRand → EncSecret)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    |probHonestGame3Gen cfg pke genMat genSecret encodePk encodeCt A msgEnum b -
      probHonestGame3Mlwr cfg pke genMat encodePk encodeCt A msgEnum b| ≤
      (samplerDistAdvantage genSecret pke.encSecretDist
        (liveGame3GenSecretDist cfg pke genMat encodePk encodeCt A msgEnum b)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  unfold probHonestGame3Gen probHonestGame3Mlwr
  have h1 : ((uniform T.FoRand).map genSecret).bind
        (liveGame3GenSecretDist cfg pke genMat encodePk encodeCt A msgEnum b) =
      (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
          liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
            (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (genSecret rStar) mStar)) := by
    unfold liveGame3GenSecretDist
    rw [PMF.bind_map]
    change (uniform T.FoRand).bind (fun rStar =>
      (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
          liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
            (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (genSecret rStar) mStar))) = _
    rw [PMF.bind_comm]
    refine congrArg ((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind ·) (funext fun inst => ?_)
    exact PMF.bind_comm _ _ _
  have h2 : pke.encSecretDist.bind
        (liveGame3GenSecretDist cfg pke genMat encodePk encodeCt A msgEnum b) =
      (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => pke.encSecretDist.bind fun rStar =>
          liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
            (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              rStar mStar)) := by
    unfold liveGame3GenSecretDist
    rw [PMF.bind_comm]
    refine congrArg ((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind ·) (funext fun inst => ?_)
    rw [PMF.bind_comm]
  rw [← h1, ← h2]
  exact (pmfDist_toReal_eq_abs _ _).le

/-- One-shot `M`-block seeded MLWR distinguisher replacing all `M` public keys. -/
noncomputable def liveGame34KeysDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    MLWRDistinguisher T.Seed Sample M where
  run inst := letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    (uniform T.Msg).bind fun mStar => pke.encSecretDist.bind fun rStar =>
      liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          rStar mStar))

/-- Single-secret (`1`-block) seeded MLWR distinguisher replacing `ct*` after keys are uniform. -/
noncomputable def liveGame34CtDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    MLWRDistinguisher (T.Seed × Sample) (CtU × CtMask) 1 where
  run ctInst :=
    let _ := genMat
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    (mlwrUniformDist T.Seed Sample M).bind fun bg => (uniform T.Msg).bind fun mStar =>
      liveSampleRun cfg A msgEnum b
        (fun j => encodePk (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1 j)
          (Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2 j))
        (encodeCt ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 mStar))

omit [Fintype Matrix] [Nonempty Matrix] in
/-- **Tight one-shot Hop 3 → 4 seeded MLWR theorem (Option 2, zero `invGenMat`).** -/
theorem live_hop34_mlwr_prob_le (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    |probHonestGame3Mlwr cfg pke genMat encodePk encodeCt A msgEnum b -
      probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b| ≤
      (mlwrAdvantage (pke.ofSeeded genMat).keyCfg M
        (liveGame34KeysDist cfg pke genMat encodePk encodeCt A msgEnum b)).toReal +
      (mlwrAdvantage (pke.ofSeeded genMat).encMlwrConfig 1
        (liveGame34CtDist cfg pke genMat encodePk encodeCt A msgEnum b)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let spke := pke.ofSeeded genMat
  let body (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag) (_ : T.Msg) : PMF Bool :=
    liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j)) (encodeCt ctRaw)
  let μMid := (mlwrUniformDist T.Seed Sample M).bind
    (liveGame34KeysDist cfg pke genMat encodePk encodeCt A msgEnum b).run
  let μMid' := (mlwrRealDist spke.encMlwrConfig 1).bind
    (liveGame34CtDist cfg pke genMat encodePk encodeCt A msgEnum b).run
  let μ4' := (mlwrUniformDist (T.Seed × Sample) (CtU × CtMask) 1).bind
    (liveGame34CtDist cfg pke genMat encodePk encodeCt A msgEnum b).run
  have hM : μMid = μMid' := mlwr_replace_keys_and_ct_bridge spke cfg.challengeIdx body
  have h4eq : (μ4' true).toReal = probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b := by
    have he : μ4' = (mlwrUniformDist T.Seed Sample M).bind fun inst => (uniform CtU).bind fun u =>
        (uniform CtTag).bind fun v => body inst (u, v) (Classical.arbitrary T.Msg) := by
      have hi : μ4' = (mlwrUniformDist T.Seed Sample M).bind fun inst =>
          (uniform CtU).bind fun u => (uniform CtTag).bind fun v =>
            (uniform T.Msg).bind fun mStar => body inst (u, v) mStar :=
        mlwr_replace_keys_and_ct_ideal spke cfg.challengeIdx body
      rw [hi]; congr 1; funext inst; congr 1; funext u; congr 1; funext v; ext x
      rw [PMF.bind_apply]
      change ∑' _ : T.Msg, (uniform T.Msg) _ * (body inst (u, v) (Classical.arbitrary T.Msg)) x = _
      rw [ENNReal.tsum_mul_right, (uniform T.Msg).tsum_coe, one_mul]
    rw [he]; rfl
  have h1 : |probHonestGame3Mlwr cfg pke genMat encodePk encodeCt A msgEnum b - (μMid true).toReal| ≤
      (mlwrAdvantage spke.keyCfg M
        (liveGame34KeysDist cfg pke genMat encodePk encodeCt A msgEnum b)).toReal := by
    unfold probHonestGame3Mlwr; rw [pmfDist_toReal_eq_abs]; rfl
  have h2 : |(μMid' true).toReal - (μ4' true).toReal| ≤
      (mlwrAdvantage spke.encMlwrConfig 1
        (liveGame34CtDist cfg pke genMat encodePk encodeCt A msgEnum b)).toReal := by
    rw [pmfDist_toReal_eq_abs]; rfl
  rw [hM] at h1; rw [h4eq] at h2
  linarith [abs_sub_le (probHonestGame3Mlwr cfg pke genMat encodePk encodeCt A msgEnum b)
    (μMid' true).toReal (probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b)]

omit [Fintype Matrix] [Nonempty Matrix] [Fintype CtMask] [Nonempty CtMask] in
/-- **Explicit Game 4 AEAD IND-CPA adversary (`liveAeadIndCpaAdv`).** -/
noncomputable def liveAeadIndCpaAdv (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) :
    AeadIndCpaAdversary (MLWRInstance T.Seed Sample M × CtU × CtTag ×
      LiveDivTbl T m × LiveSsTbl T m × LiveFbTbl T m × LiveKdfTbl T m) T.Plaintext T.AeadCt where
  choose :=
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    (mlwrUniformDist T.Seed Sample M).bind fun inst => (uniform CtU).bind fun u =>
      (uniform CtTag).bind fun v => liveBind4Tables fun hDiv hSs hFb hKdf =>
        PMF.pure (cfg.pt0, cfg.pt1, (inst, u, v, hDiv, hSs, hFb, hKdf))
  guess := fun ⟨inst, u, v, hDiv, hSs, hFb, hKdf⟩ cEnc =>
    liveSimBernoulli cfg A msgEnum (fun j => encodePk (inst.1 j) (inst.2 j))
      (encodeCt (u, v)) cEnc hDiv hSs hFb hKdf

omit [Fintype Matrix] [Nonempty Matrix] [Fintype CtMask] [Nonempty CtMask] in
/-- Exact equality between `aeadIndCpaGame` on `liveAeadIndCpaAdv` and `probHonestGame4Mlwr`. -/
theorem live_game4_aead_indCpa_prob_eq (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩
      (liveAeadIndCpaAdv cfg encodePk encodeCt A msgEnum) b) true).toReal =
      probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  congr 1; congr 1; unfold aeadIndCpaGame liveAeadIndCpaAdv
  simp only [PMF.bind_bind, PMF.pure_bind, liveBind4Tables]
  refine congrArg ((mlwrUniformDist T.Seed Sample M).bind ·) (funext fun inst =>
    congrArg ((uniform CtU).bind ·) (funext fun u =>
      congrArg ((uniform CtTag).bind ·) (funext fun v =>
        bind_liveBind4Tables_comm (uniform T.AeadKey) fun kStar hDiv hSs hFb hKdf =>
          liveSimBernoulli cfg A msgEnum (fun j => encodePk (inst.1 j) (inst.2 j))
            (encodeCt (u, v)) (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) hDiv hSs hFb hKdf)))

end Hop234

/-! ## Section 4: End-to-End Honest Live QROM Conditional Sub-Reduction -/

/-- **Honest Live QROM IND-CCA2 + Berik U-12 Conditional Sub-Reduction (Wave 10).**
Chains Games `0 → 1 → 2 → 2.25 → 2.5 → 2.75 → 3 → 3Gen → 3Mlwr → 4` and Game 4 AEAD IND-CPA.
* **Proved internally (zero hypothesis)**: Game `0 → 1`, Game `1/2 → NoColl`, Game `2 → 2.25`
  (explicit `honestCtCollProb` term), **Game `2.25 → 2.5` (`live_game225_to_game25_ow_le`, CF-02
  CLOSED — `hOwStep` eliminated!)**, Game `2.75 → 3`, `probHonestGame3_eq_game3Gen`,
  `live_hop3_genSecret_prob_le`, `live_hop34_mlwr_prob_le`, and `live_game4_aead_indCpa_prob_eq`.
* **Still CONDITIONAL on**: `W12 : ∀ b, LiveHop12Witness ...` (CF-01: `ffpGame` is now pinned to
  `canonicalMFfpNgGameOfCfg cfg` and Game-1 ↔ Game-3 table mismatches are separated into explicit
  unreduced `εTable13`/`εTable32` terms, while several C3 fields remain witness-chosen) and
  `hMatchCap` (worst-case candidate multiplicity). The unused `hMsgComplete` hypothesis was removed
  in Wave 10: the theorem holds for any fixed `msgEnum : List T.Msg` (faithful simulation of the
  full message space requires passing a complete `msgEnum`). -/
theorem honest_live_qrom_ind_cca2_u12_prob_le
    {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext State_ffp Z_int : Type}
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype State_ffp] [Fintype Z_int]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg)
    (_hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (matchCap : ℕ)
    (hMatchCap : ∀ (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) (q : DecapQuery T), q.ctX ≠ smp.challengeCt cfg →
      (simCandSsSet cfg (fun j => (smp.pubKeys cfg j).2) hCt smp.hSs hPk hFO msgEnum q).card ≤
        matchCap)
    (W12 : ∀ b : Bool, LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ) cfg A msgEnum b) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Pk := T.decEqPk; letI : DecidableEq T.Seed := T.decEqSeed
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := γ) cfg A.qRO (cfg.challengePt b)
        (W12 b).intCtxtAdv (W12 b).εFresh (W12 b).ffpGame.toGame (W12 b).ffpAdv (W12 b).δInd
        (W12 b).εTable13 (W12 b).εTable32
        (honestCtCollProb cfg A msgEnum b)
        (liveOwStepBound cfg br A msgEnum b)
        matchCap
        (samplerDistAdvantage br.genSecret br.pke.encSecretDist
          (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg M
          (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
          (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤ perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : DecidableEq T.Pk := T.decEqPk; let _ : DecidableEq T.Seed := T.decEqSeed
  intro perBit
  have hbit (b : Bool) : |probHonestGame0 cfg A b -
      probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b| ≤ perBit b := by
    have h01 := honest_game01_hop_prob_le cfg A b
    have h12 := live_hop12_conditional_prob_le cfg A msgEnum b (W12 b)
    have h2_225 := live_game2_to_game225_ctColl_le cfg A msgEnum b
    have h225_25 := live_game225_to_game25_ow_le cfg br A msgEnum b
    have h25_275 := live_game25_to_game275_prob_le cfg A msgEnum b matchCap hMatchCap
    have h275_3 := live_game275_to_game3_prob_le cfg A msgEnum b
    have h3eq := probHonestGame3_eq_game3Gen cfg br A msgEnum b
    have h3gs := live_hop3_genSecret_prob_le cfg br.pke br.genMat br.genSecret br.encodePk
      br.encodeCt A msgEnum b
    have h34 := live_hop34_mlwr_prob_le cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b
    rw [← h3eq] at h3gs
    unfold perBit liveQromPerBitBound
    linarith [
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame1 cfg A b)
        (probHonestGame2 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame2 cfg A msgEnum b)
        (probHonestGame225 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame225 cfg A msgEnum b)
        (probHonestGame25 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame25 cfg A msgEnum b)
        (probHonestGame275 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame275 cfg A msgEnum b)
        (probHonestGame3 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame3 cfg A msgEnum b)
        (probHonestGame3Mlwr cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b)
        (probHonestGame3Mlwr cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)
        (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b)]
  have h4 : |probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt false -
        probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true| ≤
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal := by
    rw [← live_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A msgEnum false,
      ← live_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A msgEnum true]
    exact aead_false_sub_true_toReal_le ⟨cfg.alg.aeadEncrypt⟩ _
  have t2 := abs_sub_le (probHonestGame0 cfg A false)
    (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true) (probHonestGame0 cfg A true)
  rw [abs_sub_comm (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true)] at t2
  linarith [hbit false, hbit true, h4,
    abs_sub_le (probHonestGame0 cfg A false)
      (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt false)
      (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true)]

/-! ## Section 5: Four Mandatory Non-Vacuity Sanity Theorems -/

/-- **Sanity Theorem 1:** at `qD = 0`, Honest Game 1 and Honest Game 2 coincide identically. -/
theorem honest_live_qrom_zero_rounds_eq {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m 0 W)
    (msgEnum : List T.Msg) (b : Bool) :
    probHonestGame1 cfg A b = probHonestGame2 cfg A msgEnum b := by
  unfold probHonestGame1 probHonestGame2 honestFullAvg honestSampleAvg
  refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist cfg smp).toReal * ·) ?_)
  unfold avgCtPkFo
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun qs _ => by
      rw [show realizeTranscript (le_refl 0) _ qs = realizeTranscript (le_refl 0) _ qs from
        funext fun k => Fin.elim0 k]; rfl)

/-- **Sanity Theorem 2:** under perfect PKE correctness, `mFfpNgGameCorrProb = 0`, `δStar = 0`,
and every per-round failure probability vanishes. -/
theorem honest_live_qrom_perfect_correctness_zero
    {T : XiphosTypes} {M _m qD : ℕ} {State : Type} [Fintype State]
    [Fintype T.Pk] [Fintype T.SecretVec] (alg : XiphosAlg T)
    (hperfect : ∀ (s : T.SecretVec) (rho : T.Seed) (msg : T.Msg) (r : T.FoRand),
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s rho) msg) = msg)
    (corrDist indDist : @FinDist ((Fin M → T.Pk) × (T.SecretVec × (Fin M → T.Seed)))
      (@instFintypeProd _ _ _ (@instFintypeProd _ _ _ (@Pi.instFintype _ _ _ _ fun _ => T.fintypeSeed))))
    (B : MFfpNgAdv (Fin M → T.Pk) (Fin M) T.Msg T.FoRand State qD)
    (p : Fin qD → ℝ) (hp : ∀ i, 0 ≤ p i) (δStar : ℝ) (hδ : 0 ≤ δStar)
    (L : letI : Fintype T.Seed := T.fintypeSeed; letI : DecidableEq T.Msg := T.decEqMsg
      StoppingSimLink
        { corrDist := corrDist
          indDist := indDist
          failCheck := fun _ sec c =>
            decide (alg.pkeDecrypt sec.1 (alg.pkeEncrypt c.rand (alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) }
        B p δStar) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : DecidableEq T.Msg := T.decEqMsg
    let Gm : MFfpNgGame (Fin M → T.Pk) (T.SecretVec × (Fin M → T.Seed)) (Fin M) T.Msg T.FoRand :=
      { corrDist := corrDist
        indDist := indDist
        failCheck := fun _ sec c =>
          decide (alg.pkeDecrypt sec.1 (alg.pkeEncrypt c.rand (alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) }
    mFfpNgGameCorrProb Gm B = 0 ∧ δStar = 0 ∧ ∀ i : Fin qD, p i = 0 := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Msg := T.decEqMsg
  intro Gm
  have hzero := mFfpNgGameCorrProb_eq_zero_of_correct Gm B fun _ sec c => by
    simp [Gm, hperfect sec.1 (sec.2 c.idx) c.msg c.rand]
  have hsum := ffp_stop_adv_corr_eq L; rw [hzero] at hsum
  have htot0 : δStar + ∑ i : Fin qD, p i = 0 := by
    have := congrArg (· * ((qD : ℝ) + 1)) hsum
    simp only [zero_mul, div_mul_cancel₀ _ (by positivity : (0 : ℝ) < (qD : ℝ) + 1).ne'] at this
    exact this.symm
  have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hp i
  exact ⟨hzero, by linarith, fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp j).mp (by linarith) i (Finset.mem_univ i)⟩

/-- **Sanity Theorem 3 (conditional on candidate selection):** *assuming* `findDbCandidate?`
already selects `(j, msg, pt)` (the second conjunct of `huniq_enc`), submitting that ciphertext to
`liveSimOracleFull` returns `.note n` with `liveSimMeasProb = 1`. Note: this does **not** prove
that `findDbCandidate?` succeeds; `_hmem` and `_hdiv` are unused because `huniq_enc` presupposes
selection. -/
theorem honest_live_qrom_honest_enc_accepts_one {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note]
    (cfg : HonestQromConfig T M m) (s₀ : MultiReg (xiphosQDom T) (fun _ => m) Unit)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (j : Fin M) (msg : T.Msg) (epk : T.Epk) (pt : T.Plaintext) (n : T.Note)
    (msgEnum : List T.Msg) (_hmem : msg ∈ msgEnum)
    (hneCt :
      let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
      cfg.alg.pkeEncrypt r (pubKeys j) msg ≠ qStar.ctX)
    (_hdiv : cfg.alg.extractDiv pt = cfg.diversifiers j)
    (hnote : cfg.alg.checkNote cfg.ivkC epk pt = some n)
    (huniq_enc :
      let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
      let ct := cfg.alg.pkeEncrypt r (pubKeys j) msg
      let ss := cfg.codec.toSharedSecretEquiv (hSs (msg, cfg.codec.toCtHashEquiv (hCt ct)))
      let k := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC epk, epk, ss))
      let cEnc := cfg.alg.aeadEncrypt k pt
      cfg.alg.aeadDecrypt k cEnc = some pt ∧
      findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv (fun j' => (cfg.diversifiers j', pubKeys j'))
        cfg.ivkC (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
        (fun x => some (hFO x)) ⟨epk, cEnc, ct⟩ msgEnum = some (j, msg, pt)) :
    let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
    let ct := cfg.alg.pkeEncrypt r (pubKeys j) msg
    let ss := cfg.codec.toSharedSecretEquiv (hSs (msg, cfg.codec.toCtHashEquiv (hCt ct)))
    let k := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC epk, epk, ss))
    let q : DecapQuery T := ⟨epk, cfg.alg.aeadEncrypt k pt, ct⟩
    let A : InteractiveXiphosQAdv T M m 1 Unit :=
      { sched := fun _ => [], initStateOf := fun _ => QState.basis s₀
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
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Note := T.decEqNote
  intro r ct ss k q A
  set tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
  set O := fun _ : Fin 1 => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum
  set B := A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  have hresp : O ⟨0, Nat.zero_lt_one⟩ q = .note n := by
    unfold O liveSimOracleFull; rw [ite_eq_right (show q.ctX ≠ qStar.ctX from hneCt)]
    unfold simDecapU12FromDB; rw [huniq_enc.2]
    change (match cfg.alg.checkNote cfg.ivkC q.epk pt with
      | none => U12Outcome.botStage2 | some n => U12Outcome.note n) = .note n
    rw [hnote]
  have hbr (qs : Fin 1 → DecapQuery T) :
      branchStateAux B tbl O 1 (le_refl 1) qs = coordProj {s | q = qs (Fin.last 0)} (QState.basis s₀) := rfl
  unfold liveSimMeasProb interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single (fun _ : Fin 1 => q)]
  · change measProb (B.outProj _) (branchStateAux B tbl O 1 (le_refl 1) (fun _ => q)) = 1
    rw [hbr, show B.outProj (realizeTranscript (le_refl 1) O (fun _ => q)) = LinearMap.id by
      change (if (realizeTranscript (le_refl 1) O (fun _ => q) ⟨0, Nat.zero_lt_one⟩).2 = U12Outcome.note n
        then LinearMap.id else 0) = LinearMap.id
      rw [show (realizeTranscript (le_refl 1) O (fun _ => q) ⟨0, Nat.zero_lt_one⟩).2 = U12Outcome.note n
        from hresp, ite_eq_left rfl]]
    rw [show coordProj {s | q = q} (QState.basis s₀) = QState.basis s₀ by
      ext s; change (if q = q then _ else 0) = _; simp]
    simp [measProb, QState.norm_basis]
  · intro qs _ hne; change measProb _ (branchStateAux B tbl O 1 (le_refl 1) qs) = 0
    rw [hbr, show coordProj {s | q = qs (Fin.last 0)} (QState.basis s₀) = 0 by
      ext s; change (if q = qs (Fin.last 0) then _ else 0) = 0
      exact ite_eq_right fun heq => hne (funext fun i => by rw [Fin.eq_zero i]; exact heq.symm)]
    simp [measProb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sanity Theorem 4:** `mkSecretFreeMFfpNgAdv`, `liveOwCpaAdversary`, and
`qromSampledIntCtxtAdversary` depend solely on public data (and omit `secretVec` / `kStar`). -/
theorem ffp_and_ow_secret_free_check {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {PubData KeyIdx Msg Rand State Sample CtU CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype State]
    (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss) (smp₁ smp₂ : HonestSample T m)
    (hpub : ∀ j : Fin M, (smp₁.pubKeys cfg j).2 = (smp₂.pubKeys cfg j).2)
    (hct : smp₁.challengeCt cfg = smp₂.challengeCt cfg)
    (haead : smp₁.challengeAeadCt cfg b = smp₂.challengeAeadCt cfg b)
    (tbl : LiveTables T m) (otherDecap : DecapQuery T → U12Outcome T.Note)
    (init : PubData → QState State) (init_norm : ∀ pub, ‖init pub‖ ≤ 1)
    (preStep : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (preStep_contr : ∀ pub i, IsContraction (preStep pub i))
    (R_S : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (R_S_contr : ∀ pub i, IsContraction (R_S pub i))
    (lastState : PubData → QState State) (lastState_norm : ∀ pub, ‖lastState pub‖ ≤ 1)
    (readCand : State → Option (FfpCandidate KeyIdx Msg Rand)) :
    honestView cfg smp₁ b = honestView cfg smp₂ b ∧
    qromIntCtxtAdversary cfg (fun j => (smp₁.pubKeys cfg j).2) (smp₁.challengeCt cfg) tbl otherDecap A =
      qromIntCtxtAdversary cfg (fun j => (smp₂.pubKeys cfg j).2) (smp₂.challengeCt cfg) tbl otherDecap A ∧
    (liveOwCpaAdversary cfg encodePk encodeCt A msgEnum b hqOwPos).challengeIdx = cfg.challengeIdx ∧
    (mkSecretFreeMFfpNgAdv init init_norm preStep preStep_contr R_S R_S_contr
        lastState lastState_norm readCand).readCandidate = readCand := by
  refine ⟨honestView_eq_of_public_eq cfg b hpub hct haead, ?_, rfl, rfl⟩; rw [funext hpub, hct]

/-! ## Section 6: Mechanized Counterexamples for `9366914` R2 Defects -/

/-- **Mechanized Counterexample 1 (CF-01, Astra CRITICAL-1 / Fable C1):**
At `9366914`, `LiveHop12Witness.hSameEnd` exposed the uniformly sampled `ctx.hKdf` to `A`,
whereas `hDiffStart` exposed the constant all-zero table `smp0 := ctx.withKdf (fun _ => 0#m)`.
For any `m ≥ 1`, `qD = 0`, and any `1`-query `.H_KDF` adversary accepting iff the answer is
nonzero at a fixed point `x₀`, `hSameEnd` forces `probSameGuard = 1 - 2^(-m) > 0` while
`hDiffStart` forces `probSameGuard = 0` — a contradiction. -/
theorem legacy_liveHop12_kdf_mismatch_unsat {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (hm : 1 ≤ m) (b : Bool) (x₀ : LiveKdfDom T)
    (A : InteractiveXiphosQAdv T M m 0 W)
    (hacc : ∀ (pv : PublicView T M) (tbl : LiveTables T m) (O : Fin 0 → DecapQuery T → U12Outcome T.Note),
      interactiveProb (A.toInteractiveQAlg pv) tbl O =
        if (tbl .H_KDF x₀) ≠ 0#m then (1 : ℝ) else 0)
    (intOtherDecap : HonestCtxNoK T m → DecapQuery T → U12Outcome T.Note)
    (diffRealDecap : HonestCtxNoKdf T m → LiveKdfTbl T m → DecapQuery T → U12Outcome T.Note) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    ¬ ∃ probSameGuard : ℝ,
      (probSameGuard = ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => guardSameEpkOracle qStar (intOtherDecap ctx))) / (Fintype.card T.AeadKey : ℝ))) ∧
      (probSameGuard = ∑' ctx : HonestCtxNoKdf T m, (honestCtxNoKdfDist cfg ctx).toReal *
        ((∑ hKdf : LiveKdfTbl T m,
          let smp0 := ctx.withKdf (fun _ => 0#m)
          interactiveProb (A.toInteractiveQAlg (honestView cfg smp0 b))
            (smp0.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => diffRealDecap ctx hKdf)) / (Fintype.card (LiveKdfTbl T m) : ℝ))) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.ClassicalSS := T.decEqClassicalSS
  let _ : DecidableEq T.Epk := T.decEqEpk
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  rintro ⟨probSameGuard, hSameEnd, hDiffStart⟩
  -- RHS of `hDiffStart` is identically 0 because `smp0.hKdf = fun _ => 0#m`
  have hzero : probSameGuard = 0 := by
    rw [hDiffStart]
    refine (tsum_congr fun ctx => ?_).trans tsum_zero
    have hinner : ∀ hKdf : LiveKdfTbl T m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg (ctx.withKdf (fun _ => 0#m)) b))
          ((ctx.withKdf (fun _ => 0#m)).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => diffRealDecap ctx hKdf) = 0 := fun hKdf => by
      rw [hacc]; simp [HonestSample.honestGame3Tables, HonestCtxNoKdf.withKdf]
    simp_rw [hinner]; simp
  -- RHS of `hSameEnd` is strictly positive because `ctx.hKdf` is uniformly sampled and `m ≥ 1`
  have hpos : 0 < probSameGuard := by
    rw [hSameEnd]
    let ind (hKdf : LiveKdfTbl T m) : ℝ := if hKdf x₀ ≠ 0#m then 1 else 0
    have hind_mem : ∀ hKdf, 0 ≤ ind hKdf ∧ ind hKdf ≤ 1 := fun _ => by dsimp [ind]; split_ifs <;> norm_num
    have heq : (∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
          ((∑ kStar : T.AeadKey,
            let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
            let qStar : DecapQuery T :=
              ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
            let pv : PublicView T M :=
              ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
            interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => guardSameEpkOracle qStar (intOtherDecap ctx))) / (Fintype.card T.AeadKey : ℝ))) =
        (((honestCtxNoKDist cfg).bind fun ctx =>
          bernoulliPMF (ind ctx.hKdf) (hind_mem _).1 (hind_mem _).2) true).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun ctx => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ ctx))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      refine tsum_congr fun ctx => ?_
      rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]; congr 1
      have hconst : ∀ kStar : T.AeadKey,
          (let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => guardSameEpkOracle qStar (intOtherDecap ctx))) = ind ctx.hKdf := fun kStar => by
        dsimp only; rw [hacc]; rfl
      have hsum_eq : (∑ kStar : T.AeadKey,
            let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
            let qStar : DecapQuery T :=
              ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
            let pv : PublicView T M :=
              ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
            interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => guardSameEpkOracle qStar (intOtherDecap ctx))) =
          (Fintype.card T.AeadKey : ℝ) * ind ctx.hKdf := by
        rw [Finset.sum_congr rfl fun kStar _ => hconst kStar, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [hsum_eq, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := T.AeadKey)))]
    rw [heq]
    have hdrop : ∀ {α : Type} [Fintype α] [Nonempty α] (x : PMF Bool),
        (uniform α).bind (fun _ => x) = x := fun x => by
      ext u; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul]
    have hdropS : ∀ (μ : PMF T.SecretVec) (x : PMF Bool), μ.bind (fun _ => x) = x := fun μ x => by
      ext u; rw [PMF.bind_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    have hval : ((honestCtxNoKDist cfg).bind fun ctx =>
          bernoulliPMF (ind ctx.hKdf) (hind_mem _).1 (hind_mem _).2) true =
        ((uniform (LiveKdfTbl T m)).bind fun hKdf =>
          bernoulliPMF (ind hKdf) (hind_mem _).1 (hind_mem _).2) true := by
      unfold honestCtxNoKDist
      simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
      have h1 : ∀ hKdf : LiveKdfTbl T m,
          (uniform (T.Ct → BitVec m)).bind (fun _ =>
            (uniform (T.Pk → BitVec m)).bind (fun _ =>
              (uniform (LiveFoTbl T m)).bind (fun _ =>
                bernoulliPMF (ind hKdf) (hind_mem _).1 (hind_mem _).2))) =
          bernoulliPMF (ind hKdf) (hind_mem _).1 (hind_mem _).2 := fun hKdf => by
        rw [hdrop, hdrop, hdrop]
      simp_rw [h1, hdrop, hdropS]
    rw [hval, pmfBind_bernoulli_true_toReal _ _ hind_mem]
    have h1_mem : (fun _ : LiveKdfDom T => (1 : BitVec m)) ∈ (Finset.univ : Finset (LiveKdfTbl T m)) :=
      Finset.mem_univ _
    have hne : (1 : BitVec m) ≠ 0#m := fun h => by
      have hnat := congrArg BitVec.toNat h
      have h1 : (1 : BitVec m).toNat = 1 := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : m ≠ 0))]
      rw [h1] at hnat
      exact absurd hnat (by simp)
    have hterm_pos : 0 < ((uniform (LiveKdfTbl T m)) (fun _ => (1 : BitVec m))).toReal *
        ind (fun _ => (1 : BitVec m)) := by
      rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hcard_pos : (0 : ℝ) < (Fintype.card (LiveKdfTbl T m) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have : ind (fun _ => (1 : BitVec m)) = 1 := by dsimp only [ind]; rw [ite_eq_left hne]
      rw [this, mul_one]; exact inv_pos.mpr hcard_pos
    exact hterm_pos.trans_le (Finset.single_le_sum (fun hKdf _ =>
      mul_nonneg ENNReal.toReal_nonneg (hind_mem hKdf).1) h1_mem)
  linarith

/-- **Mechanized Counterexample 2 (CF-01, Astra CRITICAL-2):**
At `9366914`, `probHonestGame1NoColl` zeroed colliding `hPk` tables while `hSameStart` integrated
over unfiltered `honestCtxNoKDist`. For `M ≥ 2`, `qD = 0`, `qRO = 0`, and any always-accepting
adversary, `probHonestGame1NoColl < 1` while `hSameStart` forces `probKdfGuard = 1`. -/
theorem legacy_liveHop12_coll_drop_unsat {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (hM : 2 ≤ M) (b : Bool)
    (A : InteractiveXiphosQAdv T M m 0 W)
    (hqDiv : A.qRO .H_div = 0) (hqPk : A.qRO .H_pk = 0) (hqKdf : A.qRO .H_KDF = 0)
    (hacc : ∀ (pv : PublicView T M) (tbl : LiveTables T m) (O : Fin 0 → DecapQuery T → U12Outcome T.Note),
      interactiveProb (A.toInteractiveQAlg pv) tbl O = 1)
    (intRealDecap : HonestCtxNoK T m → T.AeadKey → DecapQuery T → U12Outcome T.Note) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    ¬ ∃ (probNoUnpub probKdfGuard : ℝ),
      |probHonestGame1NoColl cfg A b - probNoUnpub| ≤
        2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ) +
        2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ) ∧
      |probNoUnpub - probKdfGuard| ≤ 2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) ∧
      probKdfGuard = ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
            (fun _ => intRealDecap ctx kStar)) / (Fintype.card T.AeadKey : ℝ)) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  rintro ⟨probNoUnpub, probKdfGuard, h1, h2, hSameStart⟩
  rw [hqDiv, hqPk] at h1; simp at h1
  rw [hqKdf] at h2; simp at h2
  have heq1 : probHonestGame1NoColl cfg A b = probKdfGuard := by linarith
  have hkdf1 : probKdfGuard = 1 := by
    rw [hSameStart]
    have hP1 : ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun ctx => ne_top_of_le_ne_top ENNReal.one_ne_top
        ((honestCtxNoKDist cfg).coe_le_one ctx), (honestCtxNoKDist cfg).tsum_coe, ENNReal.toReal_one]
    refine (tsum_congr fun ctx => ?_).trans hP1
    simp_rw [hacc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_self (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := T.AeadKey))), mul_one]
  -- Show `probHonestGame1NoColl cfg A b < 1` because constant-zero `hPk` collides for `M ≥ 2`
  have hlt1 : probHonestGame1NoColl cfg A b < 1 := by
    let F (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
        (hFO : LiveFoTbl T m) : ℝ := if pkHashNoColl cfg smp hPk then 1 else 0
    have hF_mem : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp [F]; split_ifs <;> norm_num
    have hcoll_eq : probHonestGame1NoColl cfg A b = honestFullAvg cfg F := by
      unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
      refine tsum_congr fun smp => congrArg _ (congrArg (· / _)
        (Finset.sum_congr rfl fun hCt _ => Finset.sum_congr rfl fun hPk _ =>
          Finset.sum_congr rfl fun hFO _ => by dsimp [F]; split_ifs <;> [exact hacc _ _ _; rfl]))
    rw [hcoll_eq, honestFullAvg_eq_tsum cfg F hF_mem]
    obtain ⟨smp₀, hsmp₀⟩ := (honestSampleDist cfg).support_nonempty
    let p₀ : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m :=
      (smp₀, fun _ => 0#m, fun _ => 0#m, fun _ => 0#m)
    have hp₀_supp : p₀ ∈ (honestFullDist cfg).support := by
      unfold honestFullDist
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨smp₀, hsmp₀, fun _ => 0#m, by simp [uniform_apply],
        fun _ => 0#m, by simp [uniform_apply], fun _ => 0#m, by simp [uniform_apply], rfl⟩
    have hbad : ¬ pkHashNoColl cfg p₀.1 p₀.2.2.1 := fun hinj => by
      have h01 := hinj (show cfg.codec.toPkHashEquiv (p₀.2.2.1 (p₀.1.pubKeys cfg ⟨0, by omega⟩).2) =
          cfg.codec.toPkHashEquiv (p₀.2.2.1 (p₀.1.pubKeys cfg ⟨1, by omega⟩).2) from rfl)
      have : (0 : ℕ) = 1 := congrArg Fin.val h01
      omega
    let P := HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m
    have hP1 : ∑' p : P, (honestFullDist cfg p).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun p => ne_top_of_le_ne_top ENNReal.one_ne_top
        ((honestFullDist cfg).coe_le_one p), (honestFullDist cfg).tsum_coe, ENNReal.toReal_one]
    have hsum_F : Summable fun p : P => (honestFullDist cfg p).toReal * F p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      Summable.of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg (hF_mem p.1 p.2.1 p.2.2.1 p.2.2.2).1)
        (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF_mem p.1 p.2.1 p.2.2.1 p.2.2.2).2)
        (ENNReal.summable_toReal (by rw [(honestFullDist cfg).tsum_coe]; exact ENNReal.one_ne_top))
    have hsum_1 : Summable fun p : P => (honestFullDist cfg p).toReal :=
      ENNReal.summable_toReal (by rw [(honestFullDist cfg).tsum_coe]; exact ENNReal.one_ne_top)
    have hlt_p₀ : (honestFullDist cfg p₀).toReal * F p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 <
        (honestFullDist cfg p₀).toReal := by
      have hp_pos : 0 < (honestFullDist cfg p₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hp₀_supp)
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p₀))
      simp [F, hbad, hp_pos]
    rw [← hP1]
    exact hsum_F.tsum_lt_tsum (i := p₀)
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF_mem p.1 p.2.1 p.2.2.1 p.2.2.2).2)
      hlt_p₀ hsum_1
  linarith

/-- **Mechanized Counterexample 3 (Carbon 3.3 / `hMatchCap` with `matchCap = 1`):**
Whenever two distinct `(j₁, msg₁) ≠ (j₂, msg₂)` both encrypt to `q.ctX` under `hFO` and map to
distinct shared secrets under `hSs`, `simCandSsSet` has cardinality `≥ 2`, so `hMatchCap` with
`matchCap = 1` cannot hold unconditionally for arbitrary `XiphosAlg`. -/
theorem colliding_pke_simCandSsSet_ge_two {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hPk : T.Pk → BitVec m)
    (hFO : LiveFoTbl T m) (msgEnum : List T.Msg) (q : DecapQuery T)
    (j₁ j₂ : Fin M) (msg₁ msg₂ : T.Msg)
    (hm₁ : msg₁ ∈ msgEnum) (hm₂ : msg₂ ∈ msgEnum)
    (henc₁ : cfg.alg.pkeEncrypt
      (cfg.codec.toFoRandEquiv (hFO (msg₁, cfg.codec.toPkHashEquiv (hPk (pubKeys j₁)))))
      (pubKeys j₁) msg₁ = q.ctX)
    (henc₂ : cfg.alg.pkeEncrypt
      (cfg.codec.toFoRandEquiv (hFO (msg₂, cfg.codec.toPkHashEquiv (hPk (pubKeys j₂)))))
      (pubKeys j₂) msg₂ = q.ctX)
    (hss_ne : hSs (msg₁, cfg.codec.toCtHashEquiv (hCt q.ctX)) ≠
      hSs (msg₂, cfg.codec.toCtHashEquiv (hCt q.ctX))) :
    2 ≤ (simCandSsSet cfg pubKeys hCt hSs hPk hFO msgEnum q).card := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  set ss₁ := cfg.codec.toSharedSecretEquiv (hSs (msg₁, cfg.codec.toCtHashEquiv (hCt q.ctX)))
  set ss₂ := cfg.codec.toSharedSecretEquiv (hSs (msg₂, cfg.codec.toCtHashEquiv (hCt q.ctX)))
  have h1 : ss₁ ∈ simCandSsSet cfg pubKeys hCt hSs hPk hFO msgEnum q := by
    simp only [simCandSsSet, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap]
    exact ⟨j₁, List.mem_finRange j₁, msg₁, hm₁, by simp [henc₁, ss₁]⟩
  have h2 : ss₂ ∈ simCandSsSet cfg pubKeys hCt hSs hPk hFO msgEnum q := by
    simp only [simCandSsSet, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap]
    exact ⟨j₂, List.mem_finRange j₂, msg₂, hm₂, by simp [henc₂, ss₂]⟩
  have hne : ss₁ ≠ ss₂ := fun h => hss_ne (cfg.codec.toSharedSecretEquiv.injective h)
  have hsub : ({ss₁, ss₂} : Finset T.SharedSecret) ⊆
      simCandSsSet cfg pubKeys hCt hSs hPk hFO msgEnum q := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1
    · rw [Finset.mem_singleton.mp hx']; exact h2
  calc 2 = ({ss₁, ss₂} : Finset T.SharedSecret).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- **Mechanized Counterexample 4 (CF-01, Fable C2 table-programming gap under statistical budget):**
At `9366914` and `654844b`, `probHonestGame1NoColl` runs on programmed `honestGame1Tables` (where
`H_FO(m*, h_{j*}) = r*`), whereas `LiveHop12Witness.hSameStart` runs on unprogrammed
`honestGame3Tables` (where `H_FO` is independent of `r*`). For any `m ≥ 3`, `qD = 0`,
`q_div = q_KDF = 0`, `q_pk = 1`, and any adversary whose Game-1 acceptance probability is `1`
(`hacc1`) and whose Game-3 acceptance probability on the `hSameStart` distribution is at most
`2^(-m)` (`hacc3`), no statistical-only chain bridging `probHonestGame1NoColl` to
`honestGame3Tables` can exist: `1 - 2^(-m) > 2 / √(2^m)` for all `m ≥ 3`.

Unlike the earlier Wave 10 draft, `hacc1` and `hacc3` are **distributional** (not pointwise),
and `legacy_liveHop12_c2_gap_hyps_sat` exhibits an explicit `2`-query adversary (`H_pk`, `H_FO`)
satisfying every hypothesis of this theorem for all `m ≥ 3`. -/
theorem legacy_liveHop12_c2_gap_unsat {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (hm : 3 ≤ m) (b : Bool)
    (A : InteractiveXiphosQAdv T M m 0 W)
    (hqDiv : A.qRO .H_div = 0) (hqPk : A.qRO .H_pk = 1) (hqKdf : A.qRO .H_KDF = 0)
    (intRealDecap : HonestCtxNoK T m → T.AeadKey → DecapQuery T → U12Outcome T.Note)
    (hacc1 : probHonestGame1NoColl cfg A b = 1)
    (hacc3 : letI : Fintype T.AeadKey := T.fintypeAeadKey
      (∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => intRealDecap ctx kStar)
          else 0) / (Fintype.card T.AeadKey : ℝ))) ≤ (2 ^ m : ℝ)⁻¹) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    ¬ ∃ (probNoUnpub probKdfGuard : ℝ),
      |probHonestGame1NoColl cfg A b - probNoUnpub| ≤
        2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ) +
        2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ) ∧
      |probNoUnpub - probKdfGuard| ≤ 2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) ∧
      probKdfGuard = ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
        ((∑ kStar : T.AeadKey,
          let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery T :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => intRealDecap ctx kStar)
          else 0) / (Fintype.card T.AeadKey : ℝ)) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  rintro ⟨probNoUnpub, probKdfGuard, h1, h2, hSameStart⟩
  rw [hqDiv, hqPk] at h1; simp only [Nat.cast_zero, mul_zero, zero_div, zero_add, Nat.cast_one,
    mul_one] at h1
  rw [hqKdf] at h2; simp only [Nat.cast_zero, mul_zero, zero_div] at h2
  have hkdf_le : probKdfGuard ≤ (2 ^ m : ℝ)⁻¹ := by rw [hSameStart]; exact hacc3
  have hgap : 1 - (2 ^ m : ℝ)⁻¹ ≤ 2 / Real.sqrt (2 ^ m : ℝ) := by
    have htri := abs_sub_le (probHonestGame1NoColl cfg A b) probNoUnpub probKdfGuard
    have : 1 - (2 ^ m : ℝ)⁻¹ ≤ |probHonestGame1NoColl cfg A b - probKdfGuard| := by
      rw [hacc1]; exact (by linarith : 1 - (2 ^ m : ℝ)⁻¹ ≤ 1 - probKdfGuard).trans (le_abs_self _)
    linarith
  have hpow : (8 : ℝ) ≤ (2 ^ m : ℝ) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    norm_num at this; exact this
  have hs_pos : 0 < Real.sqrt (2 ^ m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hmul : (1 - (2 ^ m : ℝ)⁻¹) * Real.sqrt (2 ^ m : ℝ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hgap hs_pos.le
    rwa [div_mul_cancel₀ _ hs_pos.ne'] at this
  have hsq : ((1 - (2 ^ m : ℝ)⁻¹) * Real.sqrt (2 ^ m : ℝ)) ^ 2 ≤ 4 := by
    have hnn : 0 ≤ (1 - (2 ^ m : ℝ)⁻¹) * Real.sqrt (2 ^ m : ℝ) :=
      mul_nonneg (by
        have : (2 ^ m : ℝ)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
        linarith) hs_pos.le
    nlinarith
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
  have hgt : 4 < (1 - (2 ^ m : ℝ)⁻¹) ^ 2 * (2 ^ m : ℝ) := by
    have hinv_le : (2 ^ m : ℝ)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
    have hcoef : (7 / 8 : ℝ) ^ 2 ≤ (1 - (2 ^ m : ℝ)⁻¹) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Minimal `m`-bit `XiphosTypes` witnessing satisfiability of `legacy_liveHop12_c2_gap_unsat`:
ciphertexts carry `(msg, r)` directly, modeling an unbounded adversary that recovers `(m*, r*)`
offline from `ct*` before issuing 1 `.H_pk` query and 1 `.H_FO` query. -/
abbrev c2GapTypes (m : ℕ) : XiphosTypes where
  Seed := BitVec m
  Div := Unit
  Msg := BitVec m
  CtHash := BitVec m
  PkHash := BitVec m
  SharedSecret := BitVec m
  FoRand := BitVec m
  Pk := BitVec m
  Ct := BitVec m × BitVec m
  ClassicalIvk := Unit
  ClassicalSS := Unit
  Epk := Unit
  AeadKey := BitVec m
  AeadCt := Unit
  Plaintext := Unit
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
  nonemptySeed := ⟨0#m⟩
  nonemptyMsg := ⟨0#m⟩
  nonemptyCtHash := ⟨0#m⟩
  nonemptyPkHash := ⟨0#m⟩
  nonemptySharedSecret := ⟨0#m⟩
  nonemptyFoRand := ⟨0#m⟩
  nonemptyAeadKey := ⟨0#m⟩

/-- **Anti-vacuity satisfiability witness for `legacy_liveHop12_c2_gap_unsat`.**
For every `m ≥ 3`, exhibits an explicit `HonestQromConfig` (`M = 1`) and a concrete `2`-query
quantum adversary `A` (`q_div = 0, q_pk = 1, q_FO = 1, q_KDF = 0, qD = 0`) that queries
`pkh := H_pk ()`, then `r := H_FO (m*, pkh)`, and accepts iff `r = r*`. Proves both
`probHonestGame1NoColl cfg A b = 1` and that the `honestGame3Tables` expectation equals
`(2 ^ m : ℝ)⁻¹` — confirming the hypotheses of `legacy_liveHop12_c2_gap_unsat` are jointly
satisfiable. -/
theorem legacy_liveHop12_c2_gap_hyps_sat {m : ℕ} (hm : 3 ≤ m) (b : Bool) :
    ∃ (cfg : HonestQromConfig (c2GapTypes m) 1 m)
      (A : InteractiveXiphosQAdv (c2GapTypes m) 1 m 0 Unit)
      (intRealDecap : HonestCtxNoK (c2GapTypes m) m → (c2GapTypes m).AeadKey →
        DecapQuery (c2GapTypes m) → U12Outcome (c2GapTypes m).Note),
      3 ≤ m ∧
      A.qRO .H_div = 0 ∧ A.qRO .H_pk = 1 ∧ A.qRO .H_KDF = 0 ∧
      probHonestGame1NoColl cfg A b = 1 ∧
      (∑' ctx : HonestCtxNoK (c2GapTypes m) m, (honestCtxNoKDist cfg ctx).toReal *
        ((∑ kStar : (c2GapTypes m).AeadKey,
          let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
          let qStar : DecapQuery (c2GapTypes m) :=
            ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
          let pv : PublicView (c2GapTypes m) 1 :=
            ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => intRealDecap ctx kStar)
          else 0) / (Fintype.card (c2GapTypes m).AeadKey : ℝ))) ≤ (2 ^ m : ℝ)⁻¹ := by
  let alg : XiphosAlg (c2GapTypes m) :=
    { derivePk := fun _ rho => rho
      pkSeed := id
      pkSeed_derivePk := fun _ _ => rfl
      pkeEncrypt := fun r _ msg => (msg, r)
      pkeDecrypt := fun _ ct => ct.1
      kaAgree := fun _ _ => ()
      aeadEncrypt := fun _ _ => ()
      aeadDecrypt := fun _ _ => some ()
      extractDiv := fun _ => ()
      checkNote := fun _ _ _ => some ()
      zeroDiv := () }
  let codec : HonestOracleCodec (c2GapTypes m) m :=
    { toSeedEquiv := Equiv.refl _
      toCtHashEquiv := Equiv.refl _
      toSharedSecretEquiv := Equiv.refl _
      toPkHashEquiv := Equiv.refl _
      toFoRandEquiv := Equiv.refl _
      toAeadKeyEquiv := Equiv.refl _ }
  let cfg : HonestQromConfig (c2GapTypes m) 1 m :=
    { alg := alg
      codec := codec
      secretDist := uniform Unit
      diversifiers := fun _ => ()
      diversifiers_injective := fun i j _ => Fin.ext (by omega)
      challengeIdx := ⟨0, Nat.one_pos⟩
      ivkC := ()
      epkStar := ()
      pt0 := ()
      pt1 := () }
  let initReg (pv : PublicView (c2GapTypes m) 1) :
      (i : XiphosOracleId) → xiphosQDom (c2GapTypes m) i × BitVec m
    | .H_div => ((0#m, ()), 0#m)
    | .H_ct => ((0#m, 0#m), 0#m)
    | .H_ss => ((0#m, 0#m), 0#m)
    | .H_fb => ((0#m, 0#m), 0#m)
    | .H_pk => (pv.pubKeys ⟨0, Nat.one_pos⟩, 0#m)
    | .H_FO => ((pv.challenge.ctX.1, 0#m), 0#m)
    | .H_KDF => (((), (), 0#m), 0#m)
  let swapPkFo :
      MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit →
      MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit :=
    fun ⟨reg, w⟩ =>
      let pkOut : BitVec m := (reg .H_pk).2
      let foIn : BitVec m × BitVec m := (reg .H_FO).1
      let foOut : BitVec m := (reg .H_FO).2
      let reg1 := Function.update reg .H_pk ((reg .H_pk).1, foIn.2)
      let reg2 := Function.update reg1 .H_FO ((foIn.1, pkOut), foOut)
      (reg2, w)
  have hswap_invol : Function.Involutive swapPkFo := by
    intro ⟨reg, w⟩
    refine Prod.ext (funext fun i => ?_) rfl
    cases i <;> simp [swapPkFo]
  have hswap_u : IsUnitary (involUnitary swapPkFo) := fun ψ φ => by
    simp only [PiLp.inner_apply, involUnitary_apply]
    exact Fintype.sum_equiv hswap_invol.toPerm _ _ fun _ => rfl
  let A : InteractiveXiphosQAdv (c2GapTypes m) 1 m 0 Unit :=
    { sched := fun _ => [.H_pk, .H_FO]
      initStateOf := fun pv => QState.basis (initReg pv, ())
      initStateOf_norm := fun _ => QState.norm_basis _
      blockUnitariesOf := fun _ _ _ k =>
        if k.val = 1 then involUnitary swapPkFo else LinearMap.id
      blockUnitariesOf_unitary := fun _ _ _ k => by
        by_cases h : k.val = 1
        · simp only [h, ↓reduceIte]; exact hswap_u
        · simp only [h, ↓reduceIte]; exact IsUnitary.id
      queryExtractOf := fun _ k => Fin.elim0 k
      outProjOf := fun pv _ => coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2}
      outProjOf_isProj := fun _ _ => coordProj_isProj _ }
  have hprob : ∀ (pv : PublicView (c2GapTypes m) 1) (tbl : LiveTables (c2GapTypes m) m)
      (O : Fin 0 → DecapQuery (c2GapTypes m) → U12Outcome (c2GapTypes m).Note),
      interactiveProb (A.toInteractiveQAlg pv) tbl O =
        if tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk (pv.pubKeys ⟨0, Nat.one_pos⟩)) =
            pv.challenge.ctX.2 then 1 else 0 := by
    intro pv tbl O
    let pk0 := pv.pubKeys ⟨0, Nat.one_pos⟩
    let s1 : MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit :=
      (Function.update (initReg pv) .H_pk (pk0, tbl .H_pk pk0), ())
    let s2 : MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit := swapPkFo s1
    let s3 : MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit :=
      (Function.update s2.1 .H_FO ((pv.challenge.ctX.1, tbl .H_pk pk0),
        tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk pk0)), ())
    have hbasis_inv : ∀ {α : Type} [DecidableEq α] {f : α → α} (hf : Function.Involutive f)
        (x : α), involUnitary f (QState.basis x) = QState.basis (f x) := fun {α _ f} hf x => by
      ext y; change (QState.basis x) (f y) = (QState.basis (f x)) y
      simp only [QState.basis, PiLp.single_apply]
      have hiff : f y = x ↔ y = f x := ⟨fun h => by rw [← h, hf], fun h => by rw [h, hf]⟩
      by_cases h : y = f x <;> simp [h, hiff, hf x]
    have hxor_invol : ∀ (i : XiphosOracleId) (H : xiphosQDom (c2GapTypes m) i → BitVec m),
        Function.Involutive (fun t : MultiReg (xiphosQDom (c2GapTypes m)) (fun _ => m) Unit =>
          (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H (t.1 i).1), t.2)) := by
      intro i H ⟨reg, w⟩; refine Prod.ext (funext fun j => ?_) rfl
      by_cases hj : j = i
      · subst hj; simp [BitVec.xor_assoc]
      · simp [hj]
    have hstate : runInteractiveQAlg (A.toInteractiveQAlg pv) tbl O (fun k => Fin.elim0 k) =
        QState.basis s3 := by
      change multiXorOracle .H_FO (tbl .H_FO)
          (involUnitary swapPkFo (multiXorOracle .H_pk (tbl .H_pk) (QState.basis (initReg pv, ())))) =
        QState.basis s3
      unfold multiXorOracle
      rw [hbasis_inv (hxor_invol .H_pk (tbl .H_pk)), hbasis_inv hswap_invol,
        hbasis_inv (hxor_invol .H_FO (tbl .H_FO))]
      congr 1; refine Prod.ext (funext fun i => ?_) rfl
      cases i <;> simp [s3, s2, s1, swapPkFo, initReg, pk0]
    unfold interactiveProb
    rw [Finset.sum_eq_single (fun k => Fin.elim0 k)]
    · rw [hstate]
      change measProb (coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2}) (QState.basis s3) = _
      have hs3_fo : (s3.1 .H_FO).2 = tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk pk0) := by
        simp [s3]
      by_cases hcond : tbl .H_FO (pv.challenge.ctX.1, tbl .H_pk pk0) = pv.challenge.ctX.2
      · rw [ite_eq_left hcond]
        have : coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2} (QState.basis s3) =
            QState.basis s3 := by
          ext t; by_cases ht : t = s3
          · subst ht; simp [QState.basis, hs3_fo, hcond]
          · simp [QState.basis, ht]
        rw [measProb, this, QState.norm_basis, one_pow]
      · rw [ite_eq_right hcond]
        have : coordProj {t | (t.1 .H_FO).2 = pv.challenge.ctX.2} (QState.basis s3) = 0 := by
          ext t; by_cases ht : t = s3
          · subst ht; simp [QState.basis, hs3_fo, hcond]
          · simp [QState.basis, ht]
        rw [measProb, this, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · intro qs _ hne; exact absurd (funext fun k => Fin.elim0 k) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnc_all : ∀ (smp : HonestSample (c2GapTypes m) m) (hPk : BitVec m → BitVec m),
      pkHashNoColl cfg smp hPk := fun _ _ i j _ => Fin.ext (by omega)
  refine ⟨cfg, A, fun _ _ _ => .botStage1, hm, rfl, rfl, rfl, ?_, ?_⟩
  · -- Game 1: `programHFO` returns `smp.rStarBits` at `(smp.mStar, hPk (smp.rhoOf ()))`, so acceptance is `1`.
    unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
    have hP1 : ∑' smp : HonestSample (c2GapTypes m) m, (honestSampleDist cfg smp).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun smp => ne_top_of_le_ne_top ENNReal.one_ne_top
        ((honestSampleDist cfg).coe_le_one smp), (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
    refine (tsum_congr fun smp => ?_).trans hP1
    have hterm : ∀ hCt hPk hFO,
        (if pkHashNoColl cfg smp hPk then
          interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGame1Tables cfg hCt hPk hFO)
            (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
        else 0) = (1 : ℝ) := fun hCt hPk hFO => by
      rw [ite_eq_left (hnc_all smp hPk), hprob]
      change (if smp.programHFO cfg hPk hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits
        then (1 : ℝ) else 0) = 1
      rw [show (smp.mStar, hPk (smp.rhoOf ())) = smp.challengeFoKey cfg hPk from rfl,
        smp.programHFO_self cfg hPk hFO, ite_eq_left rfl]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < (Fintype.card ((c2GapTypes m).Ct → BitVec m) : ℝ) *
        (Fintype.card ((c2GapTypes m).Pk → BitVec m) : ℝ) *
        (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) := by positivity
    rw [show (Fintype.card ((c2GapTypes m).Ct → BitVec m) : ℝ) *
        ((Fintype.card ((c2GapTypes m).Pk → BitVec m) : ℝ) *
          (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ)) =
        (Fintype.card ((c2GapTypes m).Ct → BitVec m) : ℝ) *
        (Fintype.card ((c2GapTypes m).Pk → BitVec m) : ℝ) *
        (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) by ring,
      div_self hpos.ne', mul_one]
  · -- Game 3: `hFO (smp.mStar, hPk (smp.rhoOf ()))` is uniform in `BitVec m`, independent of `smp.rStarBits`.
    let F (smp : HonestSample (c2GapTypes m) m) (_ : (c2GapTypes m).Ct → BitVec m)
        (hPk : BitVec m → BitVec m) (hFO : LiveFoTbl (c2GapTypes m) m) : ℝ :=
      if hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then 1 else 0
    have hF_mem : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp [F]; split_ifs <;> norm_num
    let botO : Fin 0 → DecapQuery (c2GapTypes m) → U12Outcome (c2GapTypes m).Note :=
      fun _ _ => .botStage1
    have hrew : (∑' ctx : HonestCtxNoK (c2GapTypes m) m, (honestCtxNoKDist cfg ctx).toReal *
          ((∑ kStar : BitVec m,
            let smp := ctx.withK kStar
            let qStar : DecapQuery (c2GapTypes m) :=
              ⟨(), (), (smp.mStar, smp.rStarBits)⟩
            let pv : PublicView (c2GapTypes m) 1 :=
              ⟨fun _ => (), fun _ => smp.rhoOf (), (), qStar⟩
            if pkHashNoColl cfg smp ctx.hPk then
              interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                botO
            else 0) / (Fintype.card (BitVec m) : ℝ))) =
        honestFullAvg cfg F := by
      rw [honestFullAvg_eq_bind_bernoulli cfg F hF_mem (honestCtxNoKDist cfg)
        (fun ctx => (uniform (c2GapTypes m).AeadKey).map fun kStar =>
          (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO))
        (honestFullDist_eq_ctxNoK_bind cfg)]
      refine tsum_congr fun ctx => congrArg ((honestCtxNoKDist cfg ctx).toReal * ·) ?_
      rw [PMF.map, PMF.bind_bind]
      simp_rw [Function.comp_apply, PMF.pure_bind]
      rw [pmfBind_bernoulli_true_toReal _ _
        (fun kStar => hF_mem (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)) ctx.hCt ctx.hPk ctx.hFO)]
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, inv_mul_eq_div]
      refine congrArg (· / _) (Finset.sum_congr rfl fun kStar _ => ?_)
      rw [ite_eq_left (hnc_all _ _), hprob]; rfl
    change (∑' ctx : HonestCtxNoK (c2GapTypes m) m, (honestCtxNoKDist cfg ctx).toReal *
          ((∑ kStar : BitVec m,
            let smp := ctx.withK kStar
            let qStar : DecapQuery (c2GapTypes m) :=
              ⟨(), (), (smp.mStar, smp.rStarBits)⟩
            let pv : PublicView (c2GapTypes m) 1 :=
              ⟨fun _ => (), fun _ => smp.rhoOf (), (), qStar⟩
            if pkHashNoColl cfg smp ctx.hPk then
              interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                botO
            else 0) / (Fintype.card (BitVec m) : ℝ))) ≤ (2 ^ m : ℝ)⁻¹
    rw [hrew]
    have hP1 : ∑' smp : HonestSample (c2GapTypes m) m, (honestSampleDist cfg smp).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun smp => ne_top_of_le_ne_top ENNReal.one_ne_top
        ((honestSampleDist cfg).coe_le_one smp), (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
    have havg : ∀ smp : HonestSample (c2GapTypes m) m, avgCtPkFo (F smp) = (2 ^ m : ℝ)⁻¹ := by
      intro smp
      unfold avgCtPkFo
      have hfo_eq : ∀ hPk : BitVec m → BitVec m,
          (∑ hFO : LiveFoTbl (c2GapTypes m) m,
            if hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then (1 : ℝ) else 0) /
            (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) = (2 ^ m : ℝ)⁻¹ := fun hPk => by
        rw [avg_comp_regular_eq (eval_at_isRegularMap (β := BitVec m) (smp.mStar, hPk (smp.rhoOf ())))
          (fun v : BitVec m => if v = smp.rStarBits then (1 : ℝ) else 0)]
        simp [card_bitVec]
      have hsum_fo : ∀ hPk : BitVec m → BitVec m,
          (∑ hFO : LiveFoTbl (c2GapTypes m) m,
            if hFO (smp.mStar, hPk (smp.rhoOf ())) = smp.rStarBits then (1 : ℝ) else 0) =
            (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) * (2 ^ m : ℝ)⁻¹ := fun hPk => by
        have hpos : (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have h := hfo_eq hPk
        rw [div_eq_iff hpos] at h
        linarith
      dsimp only [F]
      simp_rw [hsum_fo, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (Fintype.card ((c2GapTypes m).Ct → BitVec m) : ℝ) *
          (Fintype.card (BitVec m → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl (c2GapTypes m) m) : ℝ) := by
        positivity
      field_simp [hpos.ne']
    unfold honestFullAvg honestSampleAvg
    exact le_of_eq ((tsum_congr fun smp => congrArg _ (havg smp)).trans (by rw [tsum_mul_right, hP1, one_mul]))

end Xiphos.QROM
