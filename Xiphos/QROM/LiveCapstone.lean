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

Chains the honest interactive QROM experiment (`HonestExperiment`) through partial decompression
(`MixedCompressed`), local validation (`LocalValidation`), `firstCandidate` extraction
(`CandidateExtraction`), linear `M-FFP-NG` failure reduction (`FailureReduction`), key-hash
collisions / unpublished diversifiers / guarded AEAD integrity (`UnpublishedAndIntegrity`),
two-oracle `O2H`, seeded-to-MLWR reduction (`MLWR`), and AEAD IND-CPA (`Game234`).

* **Game 0 → 1**: `honest_game01_hop_prob_le`.
* **Game 1 → 2** (*zero point-collapse, CF-01*): `live_hop12_zero_residual_prob_le` via
  `LiveHop12Witness` with every intermediate probability averaged over the full outer expectation
  (`honestFullAvg` / `honestCtxNoKDist` / `honestCtxNoSsDist` / `honestCtxNoKdfDist`),
  internal collision-free step `honest_game1_to_noColl_prob_le`, sampled
  `qromSampledIntCtxtAdversary`, and tight `(qD + 1) * δInd` failure overhead
  (`recorded_hybrid_le_mFfpNg_indBound`).
* **Game 2 → 2.25 → 2.5 → 2.75 → 3** (*simulator oracle accounting, CF-02*):
  `liveSimOracleFull` receives consistent programmed `H_FO` in Game 2
  (`liveSimOracleFull_programHFO_eq_of_noColl`), Game `2 → 2.25` explicitly charges
  `H_ct(q.ctX) = H_ct(ct*)` (`honestCtCollProb`), Game `2.5 → 2.75` explicitly charges
  `liveSimOracleFull`'s classical `H_KDF` evaluations
  (`2 * q_KDF / √(2^m) + qD * matchCap / 2^m`), and Game `2.75 → 3` is proved internally
  (`2 * q_KDF / √(2^m)`).
* **Game 3 → 4** (*internal `hGame3Match` & Option 2 CF-04*):
  `probHonestGame3_eq_game3Gen` proves the Game-3 MLWR bridge internally with zero hypothesis;
  `HonestMlwrBridge` decouples `T.Seed` from `Matrix` (`genMat`) and `T.FoRand` from `EncSecret`
  (`genSecret`) with `encodePk : T.Seed → Sample → T.Pk` (no `invGenMat` or `genMat_injective`).
* **Non-vacuity**: `honest_live_qrom_zero_rounds_eq`,
  `honest_live_qrom_perfect_correctness_zero`, `honest_live_qrom_honest_enc_accepts_one`, and
  `ffp_and_ow_secret_free_check`.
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

/-- Shorthand for the Hop 1 → 2 overhead bound with tight `(qD + 1) * δInd` failure term. -/
noncomputable abbrev liveHop12Bound {T : XiphosTypes} {M m qD γ : ℕ}
    {PubData SecData State_ffp : Type} [Fintype PubData] [Fintype SecData] [Fintype State_ffp]
    (cfg : HonestQromConfig T M m) (qRO : XiphosOracleId → ℕ) (pt : T.Plaintext)
    (intAdv : AeadIntCtxtAdversary T.AeadCt) (εFresh : ℝ)
    (ffpGm : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand)
    (ffpAdv : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD)
    (δInd : ℝ) : ℝ :=
  ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) +
  unpubDivError M (qRO .H_div) (qRO .H_pk) qD (2 ^ m) (2 ^ m) γ +
  ((aeadIntCtxtAdvantage cfg.alg pt intAdv).toReal + (qD : ℝ) * εFresh +
    2 * (qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
  gammaSpreadError qD (qRO .H_FO) γ +
  (2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv ffpGm ffpAdv + ((qD : ℝ) + 1) * δInd)

/-- Total per-bit overhead expression for the honest live QROM capstone. -/
noncomputable abbrev liveQromPerBitBound {T : XiphosTypes} {M m qD γ : ℕ}
    {PubData SecData State_ffp : Type} [Fintype PubData] [Fintype SecData] [Fintype State_ffp]
    (cfg : HonestQromConfig T M m) (qRO : XiphosOracleId → ℕ) (pt : T.Plaintext)
    (intAdv : AeadIntCtxtAdversary T.AeadCt) (εFresh : ℝ)
    (ffpGm : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand)
    (ffpAdv : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD)
    (δInd ctCollTerm owTerm : ℝ) (matchCap : ℕ)
    (εGenSecret εMlwrKeys εMlwrCt : ℝ) : ℝ :=
  2 * ((qRO .H_div : ℝ) + (qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
  liveHop12Bound (γ := γ) cfg qRO pt intAdv εFresh ffpGm ffpAdv δInd +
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

/-- **Collision-free Honest Game 1** (CF-01): defined directly over `honestFullAvg`. -/
noncomputable def probHonestGame1NoColl (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
    else 0

/-- **Internal collision-free step (CF-01, zero witness).** -/
theorem honest_game1_to_noColl_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    |probHonestGame1 cfg A b - probHonestGame1NoColl cfg A b| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let F (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
  let G (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) then
      F smp hCt hPk hFO
    else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have hG : ∀ smp hCt hPk hFO, 0 ≤ G smp hCt hPk hFO ∧ G smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [G]; split_ifs <;> [exact hF _ _ _ _; exact ⟨le_rfl, zero_le_one⟩]
  rw [show probHonestGame1 cfg A b = honestFullAvg cfg F from rfl,
    show probHonestGame1NoColl cfg A b = honestFullAvg cfg G from rfl,
    honestFullAvg_eq_tsum cfg F hF, honestFullAvg_eq_tsum cfg G hG]
  have hBad_mem : ∀ p : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m,
      0 ≤ (if ¬ Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (p.2.2.1 (p.1.pubKeys cfg j).2)) then (1 : ℝ) else 0) ∧
      (if ¬ Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (p.2.2.1 (p.1.pubKeys cfg j).2)) then (1 : ℝ) else 0) ≤ 1 :=
    fun _ => by split_ifs <;> norm_num
  have hpt : ∀ p : HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m,
      |F p.1 p.2.1 p.2.2.1 p.2.2.2 - G p.1 p.2.1 p.2.2.1 p.2.2.2| ≤
      if ¬ Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (p.2.2.1 (p.1.pubKeys cfg j).2)) then (1 : ℝ) else 0 := by
    intro p; dsimp only [G]
    by_cases h : Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (p.2.2.1 (p.1.pubKeys cfg j).2))
    · simp [h]
    · simp only [h, ↓reduceIte, sub_zero, not_false_eq_true]
      rw [abs_of_nonneg (hF _ _ _ _).1]; exact (hF _ _ _ _).2
  refine (abs_pmf_tsum_sub_le_pt_cap (honestFullDist cfg) _ _ _
    (fun p => hF _ _ _ _) (fun p => hG _ _ _ _) hBad_mem hpt).trans ?_
  -- Bound the collision event under `honestFullDist cfg` by `M * (M - 1) / 2^m` per fixed `s`
  rw [show (∑' p, (honestFullDist cfg p).toReal *
        (if ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (p.2.2.1 (p.1.pubKeys cfg j).2)) then (1 : ℝ) else 0)) =
      (((honestFullDist cfg).bind fun p => bernoulliPMF
        (if ¬ Function.Injective (fun j : Fin M =>
          cfg.codec.toPkHashEquiv (p.2.2.1 (p.1.pubKeys cfg j).2)) then (1 : ℝ) else 0)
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
    have hdrop : ∀ {α : Type} [Fintype α] [Nonempty α] (x : PMF Bool),
        (uniform α).bind (fun _ => x) = x := fun x => by
      ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul]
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
  {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
  [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]

/-- **Non-collapsed zero-residual Hop 1 → 2 witness (CF-01 + H-02).**
Every intermediate probability is integrated over the **full outer expectation**
(`honestFullAvg`, `honestCtxNoSsDist`, `honestCtxNoKDist`, `honestCtxNoKdfDist`). There are zero
fixed-secret, fixed-view, or fixed-table collapse fields (`collSecret`, `intPubKeys`, `intCtStar`,
`intTbl`, `diffSample`, `diffView`, `diffTbl` are all eliminated). -/
structure LiveHop12Witness (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) where
  /-- Unpublished-free intermediate probability (full outer average). -/
  probNoUnpub : ℝ
  /-- `H_KDF`-decoupled intermediate probability (full outer average over `honestCtxNoSsDist`). -/
  probKdfGuard : ℝ
  /-- Same-`epk`-guarded intermediate probability (full outer average over `honestCtxNoKDist`). -/
  probSameGuard : ℝ
  /-- Challenge-guarded intermediate probability (full outer average over `honestCtxNoKdfDist`). -/
  probGuarded : ℝ
  /-- Extracted + locally-validated probability. -/
  probExtracted : ℝ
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
  /-- Per-sample `H_KDF` hidden-`ss*`-fiber algorithm (indexed by full `HonestCtxNoSs`). -/
  kdfAlg : HonestCtxNoSs T m → LiveKdfQAlg T m (A.qRO .H_KDF) Z_int
  /-- Per-sample `H_KDF` oracle family programmed on the `ss*` fiber. -/
  kdfG : HonestCtxNoSs T m → T.SharedSecret → LiveKdfTbl T m
  /-- Per-sample base `H_KDF` oracle table. -/
  kdfH : HonestCtxNoSs T m → LiveKdfTbl T m
  /-- Agreement off the hidden `ss*` fiber. -/
  kdfAgree : ∀ ctx ss t, t.2.2 ≠ ss → kdfG ctx ss t = kdfH ctx t
  /-- Per-sample measurement projector for `kdfAlg`. -/
  kdfProj : HonestCtxNoSs T m →
    QState (LiveKdfDom T × BitVec m × Z_int) →ₗ[ℂ] QState (LiveKdfDom T × BitVec m × Z_int)
  /-- Projector proof for `kdfProj`. -/
  kdfProj_isProj : ∀ ctx,
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret; IsProj (kdfProj ctx)
  /-- `probNoUnpub` equals the full outer expectation over `honestCtxNoSsDist` of `kdfG`. -/
  hKdfStart : letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    probNoUnpub = ∑' ctx : HonestCtxNoSs T m, (honestCtxNoSsDist cfg ctx).toReal *
      ((∑ ss : T.SharedSecret, measProb (kdfProj ctx) (runQAlgBitVec (kdfAlg ctx) (kdfG ctx ss))) /
        (Fintype.card T.SharedSecret : ℝ))
  /-- `probKdfGuard` equals the full outer expectation over `honestCtxNoSsDist` of `kdfH`. -/
  hKdfEnd : probKdfGuard = ∑' ctx : HonestCtxNoSs T m, (honestCtxNoSsDist cfg ctx).toReal *
    measProb (kdfProj ctx) (runQAlgBitVec (kdfAlg ctx) (kdfH ctx))
  /-- Per-sample `kStar`-free `otherDecap` oracle for `qromSampledIntCtxtAdversary`. -/
  intOtherDecap : HonestCtxNoK T m → DecapQuery T → U12Outcome T.Note
  /-- Per-sample real decryption oracle family for the same-`epk` guard step. -/
  intRealDecap : HonestCtxNoK T m → T.AeadKey → DecapQuery T → U12Outcome T.Note
  /-- Pointwise agreement outside valid same-`epk` forgeries on the real sample `(ctx, kStar)`. -/
  hSameAgree : ∀ (ctx : HonestCtxNoK T m) (kStar : T.AeadKey) (q : DecapQuery T),
    let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
    let qStar : DecapQuery T :=
      ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
    ¬ (isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome) →
    intRealDecap ctx kStar q = guardSameEpkOracle qStar (intOtherDecap ctx) q
  /-- `probKdfGuard` equals the full `honestCtxNoKDist × uniform T.AeadKey` expectation of `intRealDecap`. -/
  hSameStart : letI : Fintype T.AeadKey := T.fintypeAeadKey
    probKdfGuard = ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
      ((∑ kStar : T.AeadKey,
        let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
        let qStar : DecapQuery T :=
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
        let pv : PublicView T M :=
          ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
        interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => intRealDecap ctx kStar)) / (Fintype.card T.AeadKey : ℝ))
  /-- `probSameGuard` equals the full `honestCtxNoKDist × uniform T.AeadKey` expectation of `guardSameEpkOracle`. -/
  hSameEnd : letI : Fintype T.AeadKey := T.fintypeAeadKey
    probSameGuard = ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
      ((∑ kStar : T.AeadKey,
        let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
        let qStar : DecapQuery T :=
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
        let pv : PublicView T M :=
          ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
        interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => guardSameEpkOracle qStar (intOtherDecap ctx))) / (Fintype.card T.AeadKey : ℝ))
  /-- Fresh-key AEAD acceptance bound `ε_fresh`. -/
  εFresh : ℝ
  /-- `εFresh` dominates `aeadFreshAcceptProb cfg.alg c`. -/
  hFresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh
  /-- Per-sample guarded fallback oracle for the different-`epk` guard step. -/
  diffOtherDecap : HonestCtxNoKdf T m → DecapQuery T → U12Outcome T.Note
  /-- Per-sample real decryption oracle family for the different-`epk` guard step. -/
  diffRealDecap : HonestCtxNoKdf T m → LiveKdfTbl T m → DecapQuery T → U12Outcome T.Note
  /-- Pointwise agreement outside valid different-`epk` forgeries on the real sample `ctx`. -/
  hDiffAgree : ∀ (ctx : HonestCtxNoKdf T m) (hKdf : LiveKdfTbl T m) (q : DecapQuery T),
    let smp0 := ctx.withKdf (fun _ => 0#m)
    let pv := honestView cfg smp0 b
    ¬ (isDiffEpkForgery pv.challenge q ∧ (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        ((ctx.withKdf hKdf).programHKdf cfg
          (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp0.ssStar cfg))) q.aeadCt).isSome) →
    diffRealDecap ctx hKdf q = guardDiffEpkOracle pv.challenge (diffOtherDecap ctx) q
  /-- `probSameGuard` equals the full `honestCtxNoKdfDist × uniform hKdf` expectation. -/
  hDiffStart : letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    probSameGuard = ∑' ctx : HonestCtxNoKdf T m, (honestCtxNoKdfDist cfg ctx).toReal *
      ((∑ hKdf : LiveKdfTbl T m,
        let smp0 := ctx.withKdf (fun _ => 0#m)
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp0 b))
          (smp0.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => diffRealDecap ctx hKdf)) / (Fintype.card (LiveKdfTbl T m) : ℝ))
  /-- `probGuarded` equals the full `honestCtxNoKdfDist` expectation of `guardDiffEpkOracle`. -/
  hDiffEnd : probGuarded = ∑' ctx : HonestCtxNoKdf T m, (honestCtxNoKdfDist cfg ctx).toReal *
    let smp0 := ctx.withKdf (fun _ => 0#m)
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp0 b))
      (smp0.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
      (fun _ => guardDiffEpkOracle (honestView cfg smp0 b).challenge (diffOtherDecap ctx))
  /-- Round specs for `CandidateExtraction`'s hybrid. -/
  extSpecs : Fin qD → RoundSpec X_ext Z_ext α_ext m qD
  /-- Suffix steps for `CandidateExtraction`'s hybrid. -/
  extFinalSteps : List (SuffixStep X_ext Z_ext α_ext m qD)
  /-- Measurement projector for `CandidateExtraction`'s hybrid. -/
  extProj : CandState X_ext Z_ext α_ext m qD →ₗ[ℂ] CandState X_ext Z_ext α_ext m qD
  /-- Initial state for `CandidateExtraction`'s hybrid. -/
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
  /-- `RecordedHybridChain` for the linear `M-FFP-NG` failure reduction. -/
  ffpChain : RecordedHybridChain State_ffp qD
  /-- `M-FFP-NG` game. -/
  ffpGame : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand
  /-- Secret-free initial state map. -/
  ffpInit : PubData → QState State_ffp
  /-- Norm bound on `ffpInit`. -/
  ffpInit_norm : ∀ pub, ‖ffpInit pub‖ ≤ 1
  /-- Secret-free pre-round step map. -/
  ffpPreStep : PubData → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpPreStep`. -/
  ffpPreStep_contr : ∀ pub i, IsContraction (ffpPreStep pub i)
  /-- Secret-free simulator round operator map. -/
  ffpRS : PubData → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpRS`. -/
  ffpRS_contr : ∀ pub i, IsContraction (ffpRS pub i)
  /-- Secret-free terminal state map. -/
  ffpLastState : PubData → QState State_ffp
  /-- Norm bound on `ffpLastState`. -/
  ffpLastState_norm : ∀ pub, ‖ffpLastState pub‖ ≤ 1
  /-- Candidate readout function. -/
  ffpReadCand : State_ffp → Option (FfpCandidate (Fin M) T.Msg T.FoRand)
  /-- Honest challenge failure probability `δ_*`. -/
  δStar : ℝ
  /-- `0 ≤ δStar`. -/
  hδStar : 0 ≤ δStar
  /-- `StoppingSimLink` connecting `mkSecretFreeMFfpNgAdv` to `ffpChain`. -/
  ffpLink : StoppingSimLink ffpGame (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep
    ffpPreStep_contr ffpRS ffpRS_contr ffpLastState ffpLastState_norm ffpReadCand)
    ffpChain.roundFailProb δStar
  /-- Swapped-expectation independent-key failure bound `δInd` (no `8 * qFO^2 * G t` cliff). -/
  δInd : ℝ
  /-- `mFfpNgGameIndProb ffpGame ffpAdv ≤ δInd` (discharged by `CanonicalMFfpNgGame.indProb_le`). -/
  hFfpInd : mFfpNgGameIndProb ffpGame (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep
    ffpPreStep_contr ffpRS ffpRS_contr ffpLastState ffpLastState_norm ffpReadCand) ≤ δInd
  /-- `probExtracted = ffpChain.hybridProb 0`. -/
  hFfpStart : probExtracted = ffpChain.hybridProb 0
  /-- `probHonestGame2 = ffpChain.hybridProb (Fin.last qD)`. -/
  hFfpEnd : probHonestGame2 cfg A msgEnum b = ffpChain.hybridProb (Fin.last qD)

/-- Explicit secret-free `MFfpNgAdv` extracted from `LiveHop12Witness`. -/
def LiveHop12Witness.ffpAdv {cfg : HonestQromConfig T M m}
    {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD :=
  mkSecretFreeMFfpNgAdv W12.ffpInit W12.ffpInit_norm W12.ffpPreStep W12.ffpPreStep_contr
    W12.ffpRS W12.ffpRS_contr W12.ffpLastState W12.ffpLastState_norm W12.ffpReadCand

/-- Explicit sampled (non-collapsed), secret-free, and `kStar`-free `AeadIntCtxtAdversary`
extracted from `LiveHop12Witness` over `honestCtxNoKDist cfg`. -/
noncomputable def LiveHop12Witness.intCtxtAdv {cfg : HonestQromConfig T M m}
    {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) : AeadIntCtxtAdversary T.AeadCt :=
  qromSampledIntCtxtAdversary cfg (honestCtxNoKDist cfg)
    (fun ctx j => ((ctx.withK (0#m)).pubKeys cfg j).2)
    (fun ctx => (ctx.withK (0#m)).challengeCt cfg)
    (fun ctx => (ctx.withK (0#m)).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
    W12.intOtherDecap A

/-- **Zero-residual, non-collapsed Hop 1 → 2 theorem (CF-01 + H-02).** -/
theorem live_hop12_zero_residual_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) :
    |probHonestGame1 cfg A b - probHonestGame2 cfg A msgEnum b| ≤
      liveHop12Bound (γ := γ) cfg A.qRO (cfg.challengePt b) W12.intCtxtAdv W12.εFresh
        W12.ffpGame W12.ffpAdv W12.δInd := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  have hColl := honest_game1_to_noColl_prob_le cfg A b
  have hUnpub := W12.hUnpubEq.trans (unpub_div_total_prob_le (N_seed := 2 ^ m) (N_h := 2 ^ m)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubDiv)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubPkFiber)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubColl) W12.hUnpubSpread)
  have hKdf : |W12.probNoUnpub - W12.probKdfGuard| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) :=
    W12.hKdfStart ▸ W12.hKdfEnd ▸ kdf_hidden_fiber_sampled_prob_le (honestCtxNoSsDist cfg)
      W12.kdfAlg W12.kdfG W12.kdfH W12.kdfProj W12.kdfProj_isProj W12.kdfAgree
  have hSame : |W12.probKdfGuard - W12.probSameGuard| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) W12.intCtxtAdv).toReal :=
    W12.hSameStart ▸ W12.hSameEnd ▸ same_epk_guard_sampled_prob_le cfg (honestCtxNoKDist cfg)
      (fun ctx j => ((ctx.withK (0#m)).pubKeys cfg j).2)
      (fun ctx => (ctx.withK (0#m)).challengeCt cfg)
      (fun ctx => (ctx.withK (0#m)).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
      W12.intOtherDecap W12.intRealDecap A b W12.hSameAgree
  have hDiff : |W12.probSameGuard - W12.probGuarded| ≤ (qD : ℝ) * W12.εFresh :=
    W12.hDiffStart ▸ W12.hDiffEnd ▸ diff_epk_guard_sampled_prob_le cfg (honestCtxNoKdfDist cfg)
      (fun ctx => ctx.withKdf (fun _ => 0#m))
      (fun ctx => honestView cfg (ctx.withKdf (fun _ => 0#m)) b)
      (fun ctx => (ctx.withKdf (fun _ => 0#m)).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
      W12.diffOtherDecap W12.diffRealDecap A W12.εFresh W12.hFresh W12.hDiffAgree (fun _ => rfl)
  rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat] at hKdf
  have hExt : |W12.probGuarded - W12.probExtracted| ≤ gammaSpreadError qD (A.qRO .H_FO) γ :=
    W12.hExtStart ▸ W12.hExtEnd ▸ live_hop1_extract_hybrid_prob_le W12.extValid W12.extQFO W12.extInit_norm
  have hFfp : |W12.probExtracted - probHonestGame2 cfg A msgEnum b| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv W12.ffpGame W12.ffpAdv + ((qD : ℝ) + 1) * W12.δInd :=
    W12.hFfpStart ▸ W12.hFfpEnd ▸ recorded_hybrid_le_mFfpNg_indBound W12.ffpChain W12.hδStar
      W12.ffpLink W12.hFfpInd
  unfold liveHop12Bound
  linarith [abs_sub_le (probHonestGame1 cfg A b) (probHonestGame1NoColl cfg A b) W12.probNoUnpub,
    abs_sub_le (probHonestGame1 cfg A b) W12.probNoUnpub W12.probKdfGuard,
    abs_sub_le (probHonestGame1 cfg A b) W12.probKdfGuard W12.probSameGuard,
    abs_sub_le (probHonestGame1 cfg A b) W12.probSameGuard W12.probGuarded,
    abs_sub_le (probHonestGame1 cfg A b) W12.probGuarded W12.probExtracted,
    abs_sub_le (probHonestGame1 cfg A b) W12.probExtracted (probHonestGame2 cfg A msgEnum b)]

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

/-- Sample tuple type for the Hop 2.25 → 2.5 two-oracle `O2H` expectation. -/
abbrev LiveOwSample (T : XiphosTypes) (EncSecret Sample : Type) (M m : ℕ) :=
  MLWRInstance T.Seed Sample M × T.Msg × EncSecret × BitVec m ×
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

/-- Joint sampling distribution over `LiveOwSample` for Hop 2.25 → 2.5. -/
noncomputable abbrev liveOwDist (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg) :
    PMF (LiveOwSample T EncSecret Sample M m) :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  (mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
    (uniform T.Msg).bind fun mStar => br.pke.encSecretDist.bind fun rStar =>
      (uniform (BitVec m)).bind fun kStarBits =>
        liveBind7Tables fun hDiv hCt hSs hFb hPk hFO hKdf =>
          PMF.pure (inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)

/-- Project `A` to the `(H_FO, H_ss)` oracle pair at a sampled `LiveOwSample`. -/
noncomputable abbrev liveOwProj (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag) (kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) :
    QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m)
      (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (A.qRO .H_FO + A.qRO .H_ss) :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  let pk := fun j => encodePk (inst.1 j) (inst.2 j); let ctStar := encodeCt ctRaw
  let pv : PublicView T M := ⟨cfg.diversifiers, pk, cfg.ivkC,
    ⟨cfg.epkStar, cfg.alg.aeadEncrypt (cfg.codec.toAeadKeyEquiv kStarBits) (cfg.challengePt b), ctStar⟩⟩
  projectToTwoOracles (A.toInteractiveQAlg pv) (by decide : (XiphosOracleId.H_FO : XiphosOracleId) ≠ .H_ss)
    rfl rfl (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
    (dropOracle2 (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf) .H_FO .H_ss)
    (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)

/-- Reducible shorthand for the two-oracle `O2H` expectation bound in Hop 2.25 → 2.5. -/
noncomputable abbrev liveOwStepBound (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : DecidableEq T.Msg := T.decEqMsg
  ∑' x, (liveOwDist cfg br x).toReal *
    let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      sumFindProbBitVec (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
        (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx) rStar mStar)
        kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
      (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar})

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Explicit secret-free `MKeyOwCpaAdversary`** measuring a random `(H_FO, H_ss)` query. -/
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
      guess := fun inst ctRaw => (uniform (BitVec m)).bind fun kStarBits =>
        liveBind7Tables fun hDiv hCt hSs hFb hPk hFO hKdf =>
          (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
            measureMsgAtQueryPMF (liveOwProj cfg encodePk encodeCt A msgEnum b inst ctRaw
              kStarBits hDiv hCt hSs hFb hPk hFO hKdf) (Sum.elim hFO hSs) kIdx }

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

/-! ## Section 4: Zero-Residual, Non-Collapsed End-to-End Honest Live QROM Capstone -/

/-- **Zero-Residual Honest Live QROM IND-CCA2 + Berik U-12 Capstone (CF-01 + CF-02 + CF-04 + H-02).**
Chains Games `0 → 1 → 2 → 2.25 → 2.5 → 2.75 → 3 → 3Gen → 3Mlwr → 4` and Game 4 AEAD IND-CPA
with zero point-collapse, explicit `H_ct` and simulator `H_KDF` accounting, internal
`probHonestGame3_eq_game3Gen` (no `hGame3Match` hypothesis!), Option 2 `genMat`/`genSecret`
decoupling, and tight `(qD + 1) * δInd` failure overhead. -/
theorem honest_live_qrom_ind_cca2_u12_prob_le
    {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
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
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b)
    (hOwStep : ∀ b : Bool,
      |probHonestGame225 cfg A msgEnum b - probHonestGame25 cfg A msgEnum b| ≤
        liveOwStepBound cfg br A msgEnum b) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := γ) cfg A.qRO (cfg.challengePt b)
        (W12 b).intCtxtAdv (W12 b).εFresh (W12 b).ffpGame (W12 b).ffpAdv (W12 b).δInd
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
  intro perBit
  have hbit (b : Bool) : |probHonestGame0 cfg A b -
      probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b| ≤ perBit b := by
    have h01 := honest_game01_hop_prob_le cfg A b
    have h12 := live_hop12_zero_residual_prob_le cfg A msgEnum b (W12 b)
    have h2_225 := live_game2_to_game225_ctColl_le cfg A msgEnum b
    have h225_25 := hOwStep b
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

/-- **Sanity Theorem 3:** submitting a genuinely encrypted non-challenge ciphertext to
`liveSimOracleFull` returns `.note n` with `liveSimMeasProb = 1`. -/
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

end Xiphos.QROM
