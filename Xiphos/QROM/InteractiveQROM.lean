module

public import Xiphos.QROM.MultiOracle
public import Xiphos.QROM.XiphosQROM
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interactive 7-Oracle QROM Foundations and Joint-`H_div` Unlinkability for Xiphos

Shared `InteractiveXiphosQAdv` and Bernoulli `PMF` foundations consumed by the Wave 6 honest
live QROM proof (`HonestExperiment` → `LiveCapstone`) and `SideChannelBridge`, together with the
joint-`H_div` interactive 7-oracle QROM diversified public-key unlinkability theorems:

* **Wire public-key `(ρ, b)` unlinkability (`xiphos_interactive_qrom_seeded_unlinkability_prob_le`)**:
  exposes `(ρ, b)` (matching `kopisEncodePk`), **scores equal master seeds `ms0 = ms1` as `0`**
  (`probQromGuessNoColl`), fixes non-`H_div` tables and unprogrammed `H_div` rows to `baseTables`
  (no full shared-table collision game; `probQromGuessRaw` gives wallet `0` priority on equality),
  fixes `sched` before the view, and reduces to two `(M + 1)`-block seeded Decision-MLWR terms
  over `E.cfg.ofSeeded E.genMat` (no `genMat`-hiding gap).
* **Matrix-only unlinkability (`xiphos_interactive_qrom_unlinkability_prob_le`, legacy)**:
  models the strictly weaker `(genMat ρ, b)` view hiding `ρ`, decoupling `genMat` via
  `unlinkGenMatAdv`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal

/-- Local `Fintype` instance for `DecapQuery T` wired to `instFintypeDecapQuery`. -/
local instance instFintypeDecapQueryLocal (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

/-- Local `Fintype` instance for `U12Outcome α` wired to `instFintypeU12Outcome`. -/
local instance instFintypeU12OutcomeLocal (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-! ## Bernoulli `PMF Bool` and finite-expectation averaging helpers -/

/-- Bernoulli `PMF Bool` with `true` probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]; norm_num
    exact hsum ▸ hasSum_fintype _⟩

/-- Point-mass formula for `bernoulliPMF`. -/
@[simp] theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl

/-- Real probability of `true` under `bernoulliPMF p` is `p`. -/
@[simp] theorem bernoulliPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := ENNReal.toReal_ofReal hp0

/-- `true`-probability of `μ.bind (bernoulliPMF ∘ f)` equals `∑ a, (μ a).toReal * f a`. -/
theorem pmfBind_bernoulli_true_toReal {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a : α, 0 ≤ f a ∧ f a ≤ 1) :
    ((μ.bind fun a => bernoulliPMF (f a) (hf a).1 (hf a).2) true).toReal =
      ∑ a : α, (μ a).toReal * f a := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  exact Finset.sum_congr rfl fun _ _ => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]

/-- The real probabilities of a `PMF` on a finite type sum to `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have hts : (∑ a : α, μ a) = ∑' a : α, μ a := (tsum_fintype (fun a => μ a)).symm
  rw [← ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a),
    hts, μ.tsum_coe, ENNReal.toReal_one]

/-- Convex averaging: some `a` satisfies `|∑ x, (μ x).toReal * f x| ≤ |f a|`. -/
theorem pmf_expect_abs_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α)
    (f : α → ℝ) : ∃ a : α, |∑ x : α, (μ x).toReal * f x| ≤ |f a| := by
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => |f x|) Finset.univ_nonempty
  refine ⟨a, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  calc ∑ x, |(μ x).toReal * f x|
      = ∑ x, (μ x).toReal * |f x| := Finset.sum_congr rfl fun _ _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x, (μ x).toReal * |f a| := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hmax x (Finset.mem_univ x)) ENNReal.toReal_nonneg
    _ = |f a| := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-- Pointwise bound lifting through a finite `PMF` expectation. -/
private theorem pmf_expect_abs_sub_le {α : Type*} [Fintype α] (μ : PMF α)
    (f g : α → ℝ) {B : ℝ} (h : ∀ a, |f a - g a| ≤ B) :
    |∑ a : α, (μ a).toReal * f a - ∑ a : α, (μ a).toReal * g a| ≤ B := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : α, |(μ a).toReal * f a - (μ a).toReal * g a|
      = ∑ a : α, (μ a).toReal * |f a - g a| := Finset.sum_congr rfl fun _ _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : α, (μ a).toReal * B := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-- Rewrite an averaged `interactiveProb` gap as the corresponding `projectToSingleOracle` gap. -/
theorem singleOracle_avg_gap_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp α : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    [Fintype α] {qD : ℕ} (B : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (G : α → dom i → BitVec (outBits i)) (H_i : dom i → BitVec (outBits i))
    (T_G : α → MultiTables ι dom outBits) (T_H : MultiTables ι dom outBits)
    (h1 : ∀ a, mergeTables i H_rest (G a) = T_G a) (h2 : mergeTables i H_rest H_i = T_H) :
    ((∑ a : α, interactiveProb B (T_G a) O_dec) / (Fintype.card α : ℝ)) -
      interactiveProb B T_H O_dec =
    ((∑ a : α, measProb (projectOutProj B i O_dec)
        (runQAlgBitVec (projectToSingleOracle B i H_rest O_dec) (G a))) /
      (Fintype.card α : ℝ)) -
      measProb (projectOutProj B i O_dec)
        (runQAlgBitVec (projectToSingleOracle B i H_rest O_dec) H_i) := by
  simp_rw [measProb_projectToSingleOracle_eq_interactiveProb, h1, h2]

private theorem avg_sub_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (g : ℝ) :
    (∑ a : α, f a) / (Fintype.card α : ℝ) - g =
      (∑ a : α, (f a - g)) / (Fintype.card α : ℝ) := by
  have hpos : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos]

/-! ## Shared interactive 7-oracle Xiphos adversary and environment -/

/-- Single interactive 7-oracle quantum-classical Xiphos adversary holding `PublicView T M` and
making `qD` adaptive classical queries to `O_Dec^{U12}`. The oracle schedule `sched` (oracle names,
order, and per-block query counts) is **fixed before the public view**; unitaries adapt to the view
and transcript. Queries are projected `(epk, aeadCt, ctX)` triples with fixed `checkNote`. -/
structure InteractiveXiphosQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Oracle query schedule per block. -/
  sched : Fin (qD + 1) → List XiphosOracleId
  /-- Initial quantum state conditioned on `PublicView T M`. -/
  initStateOf : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  /-- Classically-controlled block unitaries conditioned on view and transcript. -/
  blockUnitariesOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note) r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  /-- Classical query readout measured after block `r < qD`. -/
  queryExtractOf : PublicView T M → Fin qD →
    MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T
  /-- Final output projector conditioned on view and transcript. -/
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ pv τ, IsProj (outProjOf pv τ)

/-- Per-oracle quantum query budget of `InteractiveXiphosQAdv`. -/
def InteractiveXiphosQAdv.qRO {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (i : XiphosOracleId) : ℕ :=
  totalQueryCount A.sched i

/-- Specialize `InteractiveXiphosQAdv` on a concrete public view `pv` into an `InteractiveQAlg`. -/
def InteractiveXiphosQAdv.toInteractiveQAlg {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) :
    InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m)
      W (DecapQuery T) (U12Outcome T.Note) qD where
  initState := A.initStateOf pv; initState_norm := A.initStateOf_norm pv
  sched := A.sched; blockUnitaries := A.blockUnitariesOf pv
  blockUnitaries_unitary := A.blockUnitariesOf_unitary pv
  queryExtract := A.queryExtractOf pv; outProj := A.outProjOf pv
  outProj_isProj := A.outProjOf_isProj pv

/-! ## Joint-`H_div` interactive 7-oracle QROM diversified public-key unlinkability -/

/-- Split a function `Div → Seed` along an injective indexing `f : Fin k → Div` into its values
on `range f` and its values on the complement. -/
private noncomputable def funSplitRange {Div Seed : Type*} [DecidableEq Div] {k : ℕ}
    {f : Fin k → Div} (hf : Function.Injective f) :
    (Div → Seed) ≃ (Fin k → Seed) × ({d : Div // d ∉ Set.range f} → Seed) where
  toFun rho := (fun j => rho (f j), fun d => rho d.1)
  invFun p d := by
    classical
    exact if h : ∃ j, f j = d then p.1 h.choose else p.2 ⟨d, h⟩
  left_inv rho := funext fun d => by
    classical
    dsimp only; split_ifs with h
    · exact congrArg rho h.choose_spec
    · rfl
  right_inv p := Prod.ext
    (funext fun j => by
      classical
      have h : ∃ j', f j' = f j := ⟨j, rfl⟩
      simp only [h, ↓reduceDIte]
      exact congrArg p.1 (hf h.choose_spec))
    (funext fun d => by
      classical
      have hd : ¬ ∃ j, f j = d.1 := d.2
      simp only [hd, ↓reduceDIte])

/-- Restricting a uniformly random function `Div → Seed` to an injective list `f : Fin k → Div`
yields `k` independent uniform seeds. -/
theorem uniform_restrict_injective_eq {Div Seed : Type*}
    [Fintype Div] [DecidableEq Div] [Fintype Seed] [Nonempty Seed]
    {k : ℕ} {f : Fin k → Div} (hf : Function.Injective f) :
    (uniform (Div → Seed)).map (fun rho j => rho (f j)) = uniform (Fin k → Seed) := by
  classical
  ext g
  rw [PMF.map_apply, uniform_apply]
  let e := funSplitRange (Seed := Seed) hf
  have hcard : Fintype.card (Div → Seed) =
      Fintype.card (Fin k → Seed) * Fintype.card ({d : Div // d ∉ Set.range f} → Seed) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have htsum :
      (∑' rho : Div → Seed, if g = (fun j => rho (f j)) then uniform (Div → Seed) rho else 0) =
      ∑' p : (Fin k → Seed) × ({d : Div // d ∉ Set.range f} → Seed),
        if g = p.1 then (Fintype.card (Div → Seed) : ℝ≥0∞)⁻¹ else 0 := by
    rw [← e.symm.tsum_eq]
    exact tsum_congr fun p => by
      have hp : (fun j => e.symm p (f j)) = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
      simp only [uniform_apply, hp]
  trans (∑' p : (Fin k → Seed) × ({d : Div // d ∉ Set.range f} → Seed),
      if g = p.1 then (Fintype.card (Div → Seed) : ℝ≥0∞)⁻¹ else 0)
  · refine (tsum_congr fun rho => ?_).trans htsum
    by_cases h : g = fun j => rho (f j) <;> simp [h]
  rw [tsum_fintype, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm ((Fintype.card (Fin k → Seed) : ℝ≥0∞)⁻¹), ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
  · intro g' _ hg'; simp [Ne.symm hg']
  · intro h; exact absurd (Finset.mem_univ g) h

/-- The `M + 1` diversifiers issued under secret key `sk_0` (published keys plus `dStar`). -/
def divVec0 {Div : Type*} {M : ℕ} (divs : UnlinkabilityDiversifiers Div M) : Fin (M + 1) → Div :=
  Fin.snoc divs.d0 divs.dStar

/-- The `M + 1` diversifiers issued under secret key `sk_1` (published keys plus `dStar`). -/
def divVec1 {Div : Type*} {M : ℕ} (divs : UnlinkabilityDiversifiers Div M) : Fin (M + 1) → Div :=
  Fin.snoc divs.d1 divs.dStar

/-- `divVec0 divs` is injective from `d0_injective` and `dStar_ne_d0`. -/
theorem divVec0_injective {Div : Type*} {M : ℕ} (divs : UnlinkabilityDiversifiers Div M) :
    Function.Injective (divVec0 divs) := fun i j hij => by
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      simp only [divVec0, Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij (divs.dStar_ne_d0 j')
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      simp only [divVec0, Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij.symm (divs.dStar_ne_d0 i')
    | cast j' =>
      simp only [divVec0, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (divs.d0_injective hij)

/-- `divVec1 divs` is injective from `d1_injective` and `dStar_ne_d1`. -/
theorem divVec1_injective {Div : Type*} {M : ℕ} (divs : UnlinkabilityDiversifiers Div M) :
    Function.Injective (divVec1 divs) := fun i j hij => by
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      simp only [divVec1, Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij (divs.dStar_ne_d1 j')
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      simp only [divVec1, Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd hij.symm (divs.dStar_ne_d1 i')
    | cast j' =>
      simp only [divVec1, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (divs.d1_injective hij)

/-- Distinguishing advantage between `k` matrices expanded via `genMat` from independent uniform
seeds and `k` independent uniform matrices (matches `MLWR.genMatDistAdvantage`). -/
noncomputable def unlinkGenMatAdv {Seed Matrix : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Matrix] [Nonempty Matrix] (k : ℕ) (genMat : Seed → Matrix)
    (D : (Fin k → Matrix) → PMF Bool) : ℝ≥0∞ :=
  pmfDist (((uniform (Fin k → Seed)).map fun r j => genMat (r j)).bind D)
    ((uniform (Fin k → Matrix)).bind D)

/-- Interactive 7-oracle quantum unlinkability adversary (`qD = 0`). The oracle schedule `sched`
is fixed before `UnlinkabilityView`; `initStateOf`, unitaries, and `outProjOf` may depend on it. -/
structure InteractiveUnlinkQAdv (T : XiphosTypes) (Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (M m : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Oracle query schedule for the single block. -/
  sched : Fin 1 → List XiphosOracleId
  /-- Initial quantum state conditioned on `UnlinkabilityView`. -/
  initStateOf : UnlinkabilityView Matrix Sample M →
    QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ view, ‖initStateOf view‖ = 1
  /-- Block transition unitaries conditioned on view and transcript. -/
  blockUnitariesOf : UnlinkabilityView Matrix Sample M → (r : Fin 1) →
    Transcript Unit Unit r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ view r τ k, IsUnitary (blockUnitariesOf view r τ k)
  /-- Final output projector conditioned on view and transcript. -/
  outProjOf : UnlinkabilityView Matrix Sample M → Transcript Unit Unit 0 →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ view τ, IsProj (outProjOf view τ)

/-- Specialize `InteractiveUnlinkQAdv` on a view into a `0`-decryption-round `InteractiveQAlg`. -/
def InteractiveUnlinkQAdv.toInteractiveQAlg {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (view : UnlinkabilityView Matrix Sample M) :
    InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W Unit Unit 0 where
  initState := A.initStateOf view; initState_norm := A.initStateOf_norm view
  sched := A.sched; blockUnitaries := A.blockUnitariesOf view
  blockUnitaries_unitary := A.blockUnitariesOf_unitary view
  queryExtract k := Fin.elim0 k; outProj := A.outProjOf view
  outProj_isProj := A.outProjOf_isProj view

/-- Guessing probability of `InteractiveUnlinkQAdv` against table family `H` on bit `b` and `view`. -/
noncomputable def InteractiveUnlinkQAdv.guessCorrectProb {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) : ℝ :=
  let p := interactiveProb (A.toInteractiveQAlg view) H (fun k => Fin.elim0 k)
  if b then p else 1 - p

/-- `guessCorrectProb` always lies in `[0, 1]`. -/
theorem InteractiveUnlinkQAdv.guessCorrectProb_mem_Icc {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
    0 ≤ A.guessCorrectProb H view b ∧ A.guessCorrectProb H view b ≤ 1 := by
  unfold InteractiveUnlinkQAdv.guessCorrectProb; split_ifs
  · exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  · exact ⟨by linarith [interactiveProb_le_one (A.toInteractiveQAlg view) H (fun k => Fin.elim0 k)],
           by linarith [interactiveProb_nonneg (A.toInteractiveQAlg view) H (fun k => Fin.elim0 k)]⟩

/-- Environment for the *matrix-only* joint-`H_div` interactive 7-oracle QROM unlinkability game
(view exposes `(genMat ρ, b)`, hiding `ρ`). For the wire public-key `(ρ, b)` view matching
`kopisEncodePk`, use `InteractiveSeededUnlinkEnv` and
`xiphos_interactive_qrom_seeded_unlinkability_prob_le`. -/
structure InteractiveUnlinkEnv (T : XiphosTypes) (Secret Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M m : ℕ) where
  /-- MLWR configuration for diversified keys. -/
  cfg : MLWRConfig Secret Matrix Sample
  /-- Valid diversifier tuple (`d0`, `d1`, and fresh `dStar`). -/
  divs : UnlinkabilityDiversifiers T.Div M
  /-- Matrix expansion map `genMat : T.Seed → Matrix` (e.g. XOF expansion). -/
  genMat : T.Seed → Matrix
  /-- Equivalence decoding `H_div` bit-vector outputs to `T.Seed`. -/
  toSeedEquiv : BitVec m ≃ T.Seed
  /-- Base multi-oracle tables. -/
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

/-- Re-order `unlinkGuessGame` so `uniform Bool` is sampled first. -/
theorem unlinkGuessGame_eq_uniform_bind {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    unlinkGuessGame cfg M A =
      (uniform Bool).bind fun b => (unlinkRealView cfg M b).bind fun view =>
        (A.run view).map fun b' => decide (b' = b) := by
  unfold unlinkGuessGame unlinkRealView
  rw [show (mlwrRealDist cfg (M + 1)).bind (fun i0 => (mlwrRealDist cfg (M + 1)).bind fun i1 =>
        (uniform Bool).bind fun b => (A.run (unlinkViewFromPair i0 i1 b)).map fun b' => decide (b' = b)) =
      (mlwrRealDist cfg (M + 1)).bind (fun i0 => (uniform Bool).bind fun b =>
        (mlwrRealDist cfg (M + 1)).bind fun i1 => (A.run (unlinkViewFromPair i0 i1 b)).map fun b' => decide (b' = b)) from
      congrArg _ (funext fun _ => PMF.bind_comm _ _ _), PMF.bind_comm]
  exact congrArg _ (funext fun _ => by simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def])

section UnlinkAssembly

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [DecidableEq T.Div]
  [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype Secret]
  {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
  (A : InteractiveUnlinkQAdv T Matrix Sample M m W)

/-- Build an `(M + 1)`-block MLWR instance from a matrix tuple `mat` and secret `s`. -/
def InteractiveUnlinkEnv.instFromMat (mat : Fin (M + 1) → Matrix) (s : Secret) :
    MLWRInstance Matrix Sample (M + 1) :=
  (mat, fun j => E.cfg.roundProd (mat j) s)

/-- Build the unlinkability view directly from `rho0, rho1 : T.Div → T.Seed` via `E.genMat`. -/
def InteractiveUnlinkEnv.viewOfRho (s0 s1 : Secret) (rho0 rho1 : T.Div → T.Seed) (b : Bool) :
    UnlinkabilityView Matrix Sample M :=
  unlinkViewFromPair
    (E.instFromMat (fun j => E.genMat (rho0 (divVec0 E.divs j))) s0)
    (E.instFromMat (fun j => E.genMat (rho1 (divVec1 E.divs j))) s1)
    b

/-- `H_div` table with `mat_seed_1` programmed to `toSeedEquiv.symm (rho1 d)`. -/
def InteractiveUnlinkEnv.oracle1 (ms1 : T.Seed) (rho1 : T.Div → T.Seed)
    (p : T.Seed × T.Div) : BitVec m :=
  letI := T.decEqSeed
  if p.1 = ms1 then E.toSeedEquiv.symm (rho1 p.2) else E.baseTables .H_div p

/-- `H_div` table with `mat_seed_0` programmed to `toSeedEquiv.symm (rho0 d)` and `mat_seed_1`
programmed to `toSeedEquiv.symm (rho1 d)` (wallet `0` takes priority if `ms0 = ms1`; unprogrammed
rows come from fixed `E.baseTables .H_div`). -/
def InteractiveUnlinkEnv.oracle01 (ms1 ms0 : T.Seed) (rho1 rho0 : T.Div → T.Seed)
    (p : T.Seed × T.Div) : BitVec m :=
  letI := T.decEqSeed
  if p.1 = ms0 then E.toSeedEquiv.symm (rho0 p.2) else E.oracle1 ms1 rho1 p

omit [DecidableEq T.Div] [Fintype Secret] in
/-- Consistency of `oracle01` with `viewOfRho`'s wallet-0 matrices on every diversifier `d`. -/
theorem InteractiveUnlinkEnv.oracle01_consistent_0 (ms1 ms0 : T.Seed)
    (rho1 rho0 : T.Div → T.Seed) (d : T.Div) :
    E.genMat (E.toSeedEquiv (E.oracle01 ms1 ms0 rho1 rho0 (ms0, d))) = E.genMat (rho0 d) := by
  let _ := T.decEqSeed
  simp [InteractiveUnlinkEnv.oracle01]

omit [DecidableEq T.Div] [Fintype Secret] in
/-- Consistency of `oracle01` with `viewOfRho`'s wallet-1 matrices whenever `ms0 ≠ ms1`. -/
theorem InteractiveUnlinkEnv.oracle01_consistent_1 (ms1 ms0 : T.Seed)
    (rho1 rho0 : T.Div → T.Seed) (hne : ms1 ≠ ms0) (d : T.Div) :
    E.genMat (E.toSeedEquiv (E.oracle01 ms1 ms0 rho1 rho0 (ms1, d))) = E.genMat (rho1 d) := by
  let _ := T.decEqSeed
  simp [InteractiveUnlinkEnv.oracle01, InteractiveUnlinkEnv.oracle1, hne]

/-- Outer joint expectation over `(s0, s1) ← secretDist`, `(rho0, rho1) ← uniform (Div → Seed)`,
and `b ← uniform Bool`. -/
noncomputable def InteractiveUnlinkEnv.expectParams
    (f : Secret → Secret → (T.Div → T.Seed) → (T.Div → T.Seed) → Bool → ℝ) : ℝ :=
  letI := T.fintypeSeed
  ∑ s0 : Secret, (E.cfg.secretDist s0).toReal *
    ∑ s1 : Secret, (E.cfg.secretDist s1).toReal *
      ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
        ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
          ∑ b : Bool, (uniform Bool b).toReal * f s0 s1 rho0 rho1 b

/-- Real joint-`H_div` QROM unlinkability guessing probability returning `badVal` on the seed
collision event `ms0 = ms1`. -/
noncomputable def InteractiveUnlinkEnv.probQromGuessWithBad (badVal : ℝ) : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  E.expectParams fun s0 s1 rho0 rho1 b =>
    (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
      if ms0 = ms1 then badVal
      else A.guessCorrectProb
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
        (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)

/-- Real joint-`H_div` QROM unlinkability guessing probability (returning `0` on `ms0 = ms1`). -/
noncomputable def InteractiveUnlinkEnv.probQromGuessNoColl : ℝ :=
  E.probQromGuessWithBad A 0

/-- Raw joint-`H_div` QROM unlinkability guessing probability (no `ms0 = ms1` cutoff). -/
noncomputable def InteractiveUnlinkEnv.probQromGuessRaw : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  E.expectParams fun s0 s1 rho0 rho1 b =>
    (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
      A.guessCorrectProb
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
        (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)

/-- Intermediate probability after decoupling `mat_seed_0` from `H_div`. -/
noncomputable def InteractiveUnlinkEnv.probMidGuess : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  E.expectParams fun s0 s1 rho0 rho1 b =>
    (∑ ms1 : T.Seed,
      A.guessCorrectProb
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1 rho1))
        (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)

/-- Probability after decoupling both `mat_seed_0` and `mat_seed_1` (matrices still generated via
`E.genMat`). -/
noncomputable def InteractiveUnlinkEnv.probDecoupledGuess : ℝ :=
  E.expectParams fun s0 s1 rho0 rho1 b =>
    A.guessCorrectProb E.baseTables (E.viewOfRho s0 s1 rho0 rho1 b) b

/-- MLWR unlinkability adversary extracted from `InteractiveUnlinkQAdv` via `bernoulliPMF`. -/
noncomputable def unlinkMlwrAdv : UnlinkabilityAdversary Matrix Sample M where
  run view := bernoulliPMF
    (interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k))
    (interactiveProb_nonneg _ _ _) (interactiveProb_le_one _ _ _)

/-- `genMat` PRG distinguisher for wallet `0`'s `M + 1` matrices. -/
noncomputable def unlinkGenMatDist0 : (Fin (M + 1) → Matrix) → PMF Bool :=
  letI := T.fintypeSeed; letI := T.nonemptySeed
  fun mat0 => (uniform (Fin (M + 1) → T.Seed)).bind fun r1 =>
    E.cfg.secretDist.bind fun s0 => E.cfg.secretDist.bind fun s1 =>
      (uniform Bool).bind fun b =>
        ((unlinkMlwrAdv E A).run (unlinkViewFromPair
          (E.instFromMat mat0 s0) (E.instFromMat (fun j => E.genMat (r1 j)) s1) b)).map
          fun g => decide (g = b)

/-- `genMat` PRG distinguisher for wallet `1`'s `M + 1` matrices (wallet `0` already uniform). -/
noncomputable def unlinkGenMatDist1 : (Fin (M + 1) → Matrix) → PMF Bool :=
  fun mat1 => (uniform (Fin (M + 1) → Matrix)).bind fun mat0 =>
    E.cfg.secretDist.bind fun s0 => E.cfg.secretDist.bind fun s1 =>
      (uniform Bool).bind fun b =>
        ((unlinkMlwrAdv E A).run (unlinkViewFromPair
          (E.instFromMat mat0 s0) (E.instFromMat mat1 s1) b)).map
          fun g => decide (g = b)

private theorem expectParams_abs_sub_le
    (f g : Secret → Secret → (T.Div → T.Seed) → (T.Div → T.Seed) → Bool → ℝ)
    {B : ℝ} (h : ∀ s0 s1 rho0 rho1 b, |f s0 s1 rho0 rho1 b - g s0 s1 rho0 rho1 b| ≤ B) :
    |E.expectParams f - E.expectParams g| ≤ B := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  exact pmf_expect_abs_sub_le E.cfg.secretDist _ _ fun s0 =>
    pmf_expect_abs_sub_le E.cfg.secretDist _ _ fun s1 =>
      pmf_expect_abs_sub_le (uniform (T.Div → T.Seed)) _ _ fun rho0 =>
        pmf_expect_abs_sub_le (uniform (T.Div → T.Seed)) _ _ fun rho1 =>
          pmf_expect_abs_sub_le (uniform Bool) _ _ fun b => h s0 s1 rho0 rho1 b

/-- Diagonal collision bound: replacing the `ms0 = ms1` entries by any `badVal ∈ [0, 1]` shifts
the probability by at most `1 / |T.Seed|`. -/
theorem unlink_coll_step_le {badVal : ℝ} (hbad : 0 ≤ badVal ∧ badVal ≤ 1) :
    letI : Fintype T.Seed := T.fintypeSeed
    |E.probQromGuessWithBad A badVal - E.probQromGuessRaw A| ≤ (Fintype.card T.Seed : ℝ)⁻¹ := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  refine expectParams_abs_sub_le E _ _ fun s0 s1 rho0 rho1 b => ?_
  have hpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiag :
      (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
        if ms0 = ms1 then badVal
        else A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ) -
      (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
        A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ) =
      (∑ ms1 : T.Seed,
        (badVal - A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b)) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ)) := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_div, div_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun ms1 _ => ?_)
    rw [Finset.sum_eq_single ms1]
    · simp
    · intro ms0 _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ ms1) h
  rw [hdiag, abs_div, abs_of_pos (mul_pos hpos hpos)]
  calc |∑ ms1 : T.Seed, (badVal - A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b)| /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ))
      ≤ (∑ ms1 : T.Seed, |badVal - A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b|) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (mul_pos hpos hpos).le
    _ ≤ (∑ _ms1 : T.Seed, (1 : ℝ)) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun ms1 _ => by
            have hf := A.guessCorrectProb_mem_Icc
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
              (E.viewOfRho s0 s1 rho0 rho1 b) b
            rw [abs_le]; constructor <;> linarith) (mul_pos hpos hpos).le
    _ = (Fintype.card T.Seed : ℝ)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [mul_comm, ← div_div, div_self hpos.ne', one_div]

omit [DecidableEq T.Div] [Fintype Matrix] [Nonempty Matrix]
  [Fintype Sample] [Nonempty Sample] [Fintype Secret] in
private theorem guessCorrectProb_avg_sub_abs_eq
    (H₁ : T.Seed → MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (H₂ : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
    letI : Fintype T.Seed := T.fintypeSeed
    |((∑ ms : T.Seed, A.guessCorrectProb (H₁ ms) view b) / (Fintype.card T.Seed : ℝ)) -
      A.guessCorrectProb H₂ view b| =
    |((∑ ms : T.Seed, interactiveProb (A.toInteractiveQAlg view) (H₁ ms) (fun k => Fin.elim0 k)) /
        (Fintype.card T.Seed : ℝ)) -
      interactiveProb (A.toInteractiveQAlg view) H₂ (fun k => Fin.elim0 k)| := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  rw [avg_sub_const, avg_sub_const]
  have hrew : (∑ ms : T.Seed, (A.guessCorrectProb (H₁ ms) view b - A.guessCorrectProb H₂ view b)) =
      (if b then (1 : ℝ) else -1) *
        ∑ ms : T.Seed, (interactiveProb (A.toInteractiveQAlg view) (H₁ ms) (fun k => Fin.elim0 k) -
          interactiveProb (A.toInteractiveQAlg view) H₂ (fun k => Fin.elim0 k)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ms _ => ?_
    cases b <;> simp [InteractiveUnlinkQAdv.guessCorrectProb]
  rw [hrew, mul_div_assoc, abs_mul,
    show |(if b then (1 : ℝ) else -1)| = 1 by cases b <;> norm_num, one_mul]

/-- Hidden-prefix O2H bound decoupling `mat_seed_0` from `H_div` (`≤ 2 * qDiv / √|Seed|`). -/
theorem unlink_step0_le :
    letI : Fintype T.Seed := T.fintypeSeed
    |E.probQromGuessRaw A - E.probMidGuess A| ≤
      2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  let Hrest := dropOracle E.baseTables .H_div
  refine expectParams_abs_sub_le E _ _ fun s0 s1 rho0 rho1 b => ?_
  have hpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ ms1 : T.Seed,
          ((∑ ms0 : T.Seed, A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle01 ms1 ms0 rho1 rho0))
              (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ) -
            A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle1 ms1 rho1))
              (E.viewOfRho s0 s1 rho0 rho1 b) b)|
      ≤ ∑ ms1 : T.Seed,
          |(∑ ms0 : T.Seed, A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle01 ms1 ms0 rho1 rho0))
              (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ) -
            A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle1 ms1 rho1))
              (E.viewOfRho s0 s1 rho0 rho1 b) b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ms1 : T.Seed,
          (2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ)) :=
        Finset.sum_le_sum fun ms1 _ => by
          rw [guessCorrectProb_avg_sub_abs_eq A,
            singleOracle_avg_gap_eq (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
              .H_div Hrest (fun k => Fin.elim0 k) (E.oracle01 ms1 · rho1 rho0)
              (E.oracle1 ms1 rho1) _ _ (fun _ => rfl) rfl]
          exact quantum_hidden_prefix_bitVec_prob_le
            (projectToSingleOracle (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
              .H_div Hrest (fun k => Fin.elim0 k))
            (E.oracle01 ms1 · rho1 rho0) (E.oracle1 ms1 rho1)
            (projectOutProj_isProj _ _ _)
            (fun ms0 p hp => by simp [InteractiveUnlinkEnv.oracle01, hp])
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Hidden-prefix O2H bound decoupling `mat_seed_1` from `H_div` (`≤ 2 * qDiv / √|Seed|`). -/
theorem unlink_step1_le :
    letI : Fintype T.Seed := T.fintypeSeed
    |E.probMidGuess A - E.probDecoupledGuess A| ≤
      2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  let Hrest := dropOracle E.baseTables .H_div
  refine expectParams_abs_sub_le E _ _ fun s0 s1 rho0 rho1 b => ?_
  rw [guessCorrectProb_avg_sub_abs_eq A,
    singleOracle_avg_gap_eq (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
      .H_div Hrest (fun k => Fin.elim0 k) (E.oracle1 · rho1)
      (E.baseTables .H_div) _ E.baseTables (fun _ => rfl)
      (mergeTables_dropOracle E.baseTables .H_div)]
  exact quantum_hidden_prefix_bitVec_prob_le
    (projectToSingleOracle (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
      .H_div Hrest (fun k => Fin.elim0 k))
    (E.oracle1 · rho1) (E.baseTables .H_div)
    (projectOutProj_isProj _ _ _)
    (fun ms1 p hp => by simp [InteractiveUnlinkEnv.oracle1, hp])

/-- Exact identity connecting `probDecoupledGuess` to the `genMat`-expanded `PMF Bool` game
using `uniform_restrict_injective_eq` on `divVec0_injective` and `divVec1_injective`. -/
theorem probDecoupledGuess_eq_genMat_game :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probDecoupledGuess A =
      (((uniform (Fin (M + 1) → T.Seed)).map fun r j => E.genMat (r j)).bind
        (unlinkGenMatDist0 E A) true).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  let runView (view : UnlinkabilityView Matrix Sample M) (b : Bool) : PMF Bool :=
    ((unlinkMlwrAdv E A).run view).map fun g => decide (g = b)
  have hrun (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
      runView view b = bernoulliPMF (A.guessCorrectProb E.baseTables view b)
        (A.guessCorrectProb_mem_Icc E.baseTables view b).1
        (A.guessCorrectProb_mem_Icc E.baseTables view b).2 := by
    ext out; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> cases out <;>
      simp [unlinkMlwrAdv, bernoulliPMF_apply, InteractiveUnlinkQAdv.guessCorrectProb]
  have hrhs_eq :
      ((uniform (Fin (M + 1) → T.Seed)).map fun r j => E.genMat (r j)).bind
        (unlinkGenMatDist0 E A) =
      E.cfg.secretDist.bind fun s0 => E.cfg.secretDist.bind fun s1 =>
        (uniform (T.Div → T.Seed)).bind fun rho0 =>
          (uniform (T.Div → T.Seed)).bind fun rho1 =>
            (uniform Bool).bind fun b =>
              runView (E.viewOfRho s0 s1 rho0 rho1 b) b := by
    have h0 := uniform_restrict_injective_eq (Seed := T.Seed) (divVec0_injective E.divs)
    have h1 := uniform_restrict_injective_eq (Seed := T.Seed) (divVec1_injective E.divs)
    have hr0 : ((uniform (Fin (M + 1) → T.Seed)).map fun r j => E.genMat (r j)) =
        (uniform (T.Div → T.Seed)).map fun rho j => E.genMat (rho (divVec0 E.divs j)) := by
      rw [← h0, PMF.map_comp]; rfl
    have hr1 : (uniform (Fin (M + 1) → T.Seed)) =
        (uniform (T.Div → T.Seed)).map fun rho j => rho (divVec1 E.divs j) := h1.symm
    unfold unlinkGenMatDist0
    rw [hr0, hr1]
    simp only [PMF.bind_map, Function.comp_def]
    conv_lhs => rw [PMF.bind_comm]; arg 2; ext rho1; rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (E.cfg.secretDist.bind ·) (funext fun s0 => ?_)
    conv_lhs => arg 2; ext rho0; rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (E.cfg.secretDist.bind ·) (funext fun s1 => ?_)
    rw [PMF.bind_comm]
    rfl
  rw [hrhs_eq]
  unfold InteractiveUnlinkEnv.probDecoupledGuess InteractiveUnlinkEnv.expectParams
  have hstep {α : Type} [Fintype α] (μ : PMF α) (f : α → PMF Bool) :
      ((μ.bind f) true).toReal = ∑ a : α, (μ a).toReal * (f a true).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a))
        (pmf_apply_ne_top (f a) true)]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
  symm
  rw [hstep]
  refine Finset.sum_congr rfl fun s0 _ => congrArg ((E.cfg.secretDist s0).toReal * ·) ?_
  rw [hstep]
  refine Finset.sum_congr rfl fun s1 _ => congrArg ((E.cfg.secretDist s1).toReal * ·) ?_
  rw [hstep]
  refine Finset.sum_congr rfl fun rho0 _ => congrArg ((uniform (T.Div → T.Seed) rho0).toReal * ·) ?_
  rw [hstep]
  refine Finset.sum_congr rfl fun rho1 _ => congrArg ((uniform (T.Div → T.Seed) rho1).toReal * ·) ?_
  rw [hstep]
  exact Finset.sum_congr rfl fun b _ => by rw [hrun, bernoulliPMF_true_toReal]

/-- Decouple `E.genMat` on both wallets into `unlinkGuessGame`, charging the two `genMat` PRG
distinguishing advantages `unlinkGenMatDist0` and `unlinkGenMatDist1`. -/
theorem unlink_decoupled_to_mlwr_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    |E.probDecoupledGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal| ≤
      (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist0 E A)).toReal +
        (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist1 E A)).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  let μ0 := ((uniform (Fin (M + 1) → T.Seed)).map fun r j => E.genMat (r j)).bind
    (unlinkGenMatDist0 E A)
  let μMid := (uniform (Fin (M + 1) → Matrix)).bind (unlinkGenMatDist0 E A)
  let μMid' := ((uniform (Fin (M + 1) → T.Seed)).map fun r j => E.genMat (r j)).bind
    (unlinkGenMatDist1 E A)
  let μGame := (uniform (Fin (M + 1) → Matrix)).bind (unlinkGenMatDist1 E A)
  have hswap : μMid = μMid' := by
    unfold μMid μMid' unlinkGenMatDist0 unlinkGenMatDist1
    rw [PMF.bind_map, PMF.bind_comm]
    refine congrArg ((uniform (Fin (M + 1) → T.Seed)).bind ·) (funext fun r1 => rfl)
  have hgame : μGame = unlinkGuessGame E.cfg M (unlinkMlwrAdv E A) := by
    unfold μGame unlinkGenMatDist1 unlinkGuessGame mlwrRealDist
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    conv_lhs =>
      arg 2; ext mat1; rw [PMF.bind_comm]
      arg 2; ext s0; rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (E.cfg.secretDist.bind ·) (funext fun s0 => ?_)
    conv_lhs => arg 2; ext mat1; rw [PMF.bind_comm]
    conv_rhs => arg 2; ext mat0; rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    conv_lhs => arg 2; ext s1; rw [PMF.bind_comm]
    refine congrArg ((uniform (Fin (M + 1) → Matrix)).bind ·) (funext fun mat0 => ?_)
    exact PMF.bind_comm _ _ _
  have h0 : |E.probDecoupledGuess A - (μMid true).toReal| ≤
      (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist0 E A)).toReal := by
    rw [probDecoupledGuess_eq_genMat_game E A, pmfDist_toReal_eq_abs]; rfl
  have h1 : |(μMid' true).toReal - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal| ≤
      (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist1 E A)).toReal := by
    rw [← hgame, pmfDist_toReal_eq_abs]; rfl
  rw [hswap] at h0
  exact (abs_sub_le (E.probDecoupledGuess A) (μMid' true).toReal _).trans (add_le_add h0 h1)

/-- **Matrix-Only Interactive 7-Oracle QROM Unlinkability (`probQromGuessRaw`, no `ms0 = ms1`
cutoff).** Gives wallet `0` priority on `ms0 = ms1` and fixes non-`H_div` tables and unprogrammed
`H_div` rows to `baseTables` (no full shared-table collision game); `sched` is fixed beforehand. -/
theorem xiphos_interactive_qrom_unlinkability_raw_prob_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probQromGuessRaw A ≤
      (1 / 2 : ℝ) +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist0 E A)).toReal +
        (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist1 E A)).toReal +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist0 E.cfg M (unlinkMlwrAdv E A))).toReal +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist1 Matrix Sample M (unlinkMlwrAdv E A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have h0 := le_abs_self (E.probQromGuessRaw A - E.probMidGuess A)
  have h1 := le_abs_self (E.probMidGuess A - E.probDecoupledGuess A)
  have h2 := le_abs_self
    (E.probDecoupledGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal)
  have hsum : 2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
      2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) =
      4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by ring
  linarith [unlink_step0_le E A, unlink_step1_le E A, unlink_decoupled_to_mlwr_le E A,
    unlinkGuessGame_toReal_le E.cfg M (unlinkMlwrAdv E A)]

/-- **Legacy Matrix-Only Interactive 7-Oracle QROM Unlinkability (`probQromGuessNoColl`).**
Hides `ρ` behind `genMat ρ`, **scores `ms0 = ms1` as `0`** (collisions discarded), fixes
non-`H_div` tables and unprogrammed `H_div` rows to `baseTables` (no full shared-table game),
fixes `sched` before the view, and decouples `genMat` via `unlinkGenMatAdv`. -/
theorem xiphos_interactive_qrom_unlinkability_prob_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probQromGuessNoColl A ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist0 E A)).toReal +
        (unlinkGenMatAdv (M + 1) E.genMat (unlinkGenMatDist1 E A)).toReal +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist0 E.cfg M (unlinkMlwrAdv E A))).toReal +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist1 Matrix Sample M (unlinkMlwrAdv E A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have hc := le_abs_self (E.probQromGuessNoColl A - E.probQromGuessRaw A)
  have hcoll : |E.probQromGuessNoColl A - E.probQromGuessRaw A| ≤ (Fintype.card T.Seed : ℝ)⁻¹ :=
    unlink_coll_step_le E A (by norm_num)
  linarith [xiphos_interactive_qrom_unlinkability_raw_prob_le E A]

end UnlinkAssembly

/-! ## Wire public-key `(ρ, b)` joint-`H_div` interactive 7-oracle QROM unlinkability (CF-06/CF-10) -/

/-- Wire public-key `(ρ, b)` interactive 7-oracle QROM unlinkability adversary (`qD = 0`).
Receives `UnlinkabilityView T.Seed Sample M` (pairs `(ρ, b)` matching `kopisEncodePk`).
The oracle schedule `sched` is fixed before the view. -/
abbrev InteractiveSeededUnlinkQAdv (T : XiphosTypes) (Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (M m : ℕ) (W : Type) [Fintype W] [DecidableEq W] :=
  InteractiveUnlinkQAdv T T.Seed Sample M m W

/-- Environment for the wire public-key `(ρ, b)` joint-`H_div` interactive 7-oracle QROM
unlinkability game (reduces directly to seeded Decision-MLWR `E.cfg.ofSeeded E.genMat`). -/
structure InteractiveSeededUnlinkEnv (T : XiphosTypes) (Secret Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M m : ℕ) where
  /-- Base MLWR configuration for diversified keys. -/
  cfg : MLWRConfig Secret Matrix Sample
  /-- Valid diversifier tuple (`d0`, `d1`, and fresh `dStar`). -/
  divs : UnlinkabilityDiversifiers T.Div M
  /-- Matrix expansion map `genMat : T.Seed → Matrix`. -/
  genMat : T.Seed → Matrix
  /-- Equivalence decoding `H_div` bit-vector outputs to `T.Seed`. -/
  toSeedEquiv : BitVec m ≃ T.Seed
  /-- Base multi-oracle tables. -/
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

section SeededUnlinkAssembly

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [DecidableEq T.Div]
  [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype Secret]
  {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveSeededUnlinkEnv T Secret Matrix Sample M m)
  (A : InteractiveSeededUnlinkQAdv T Sample M m W)

/-- Build the wire public-key `(ρ, b)` view directly from `rho0, rho1 : T.Div → T.Seed`. -/
def InteractiveSeededUnlinkEnv.viewOfRho (s0 s1 : Secret)
    (rho0 rho1 : T.Div → T.Seed) (b : Bool) : UnlinkabilityView T.Seed Sample M :=
  unlinkViewFromPair
    (fun j => rho0 (divVec0 E.divs j),
      fun j => E.cfg.roundProd (E.genMat (rho0 (divVec0 E.divs j))) s0)
    (fun j => rho1 (divVec1 E.divs j),
      fun j => E.cfg.roundProd (E.genMat (rho1 (divVec1 E.divs j))) s1)
    b

/-- `H_div` table with `mat_seed_1` programmed to `toSeedEquiv.symm (rho1 d)`. -/
def InteractiveSeededUnlinkEnv.oracle1 (ms1 : T.Seed) (rho1 : T.Div → T.Seed)
    (p : T.Seed × T.Div) : BitVec m :=
  letI := T.decEqSeed
  if p.1 = ms1 then E.toSeedEquiv.symm (rho1 p.2) else E.baseTables .H_div p

/-- `H_div` table with `mat_seed_0` programmed to `toSeedEquiv.symm (rho0 d)` and `mat_seed_1`
programmed to `toSeedEquiv.symm (rho1 d)` (wallet `0` takes priority if `ms0 = ms1`; unprogrammed
rows come from fixed `E.baseTables .H_div`). -/
def InteractiveSeededUnlinkEnv.oracle01 (ms1 ms0 : T.Seed) (rho1 rho0 : T.Div → T.Seed)
    (p : T.Seed × T.Div) : BitVec m :=
  letI := T.decEqSeed
  if p.1 = ms0 then E.toSeedEquiv.symm (rho0 p.2) else E.oracle1 ms1 rho1 p

omit [DecidableEq T.Div] [Fintype Secret] in
/-- Raw-seed consistency of `oracle01` with `viewOfRho`'s wallet-0 seeds on every diversifier. -/
theorem InteractiveSeededUnlinkEnv.oracle01_consistent_0 (ms1 ms0 : T.Seed)
    (rho1 rho0 : T.Div → T.Seed) (d : T.Div) :
    E.toSeedEquiv (E.oracle01 ms1 ms0 rho1 rho0 (ms0, d)) = rho0 d := by
  let _ := T.decEqSeed
  simp [InteractiveSeededUnlinkEnv.oracle01]

omit [DecidableEq T.Div] [Fintype Secret] in
/-- Raw-seed consistency of `oracle01` with `viewOfRho`'s wallet-1 seeds whenever `ms1 ≠ ms0`. -/
theorem InteractiveSeededUnlinkEnv.oracle01_consistent_1 (ms1 ms0 : T.Seed)
    (rho1 rho0 : T.Div → T.Seed) (hne : ms1 ≠ ms0) (d : T.Div) :
    E.toSeedEquiv (E.oracle01 ms1 ms0 rho1 rho0 (ms1, d)) = rho1 d := by
  let _ := T.decEqSeed
  simp [InteractiveSeededUnlinkEnv.oracle01, InteractiveSeededUnlinkEnv.oracle1, hne]

/-- Outer joint expectation over `(s0, s1) ← secretDist`, `(rho0, rho1) ← uniform (Div → Seed)`,
and `b ← uniform Bool`. -/
noncomputable def InteractiveSeededUnlinkEnv.expectParams
    (f : Secret → Secret → (T.Div → T.Seed) → (T.Div → T.Seed) → Bool → ℝ) : ℝ :=
  letI := T.fintypeSeed
  ∑ s0 : Secret, (E.cfg.secretDist s0).toReal *
    ∑ s1 : Secret, (E.cfg.secretDist s1).toReal *
      ∑ rho0 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho0).toReal *
        ∑ rho1 : T.Div → T.Seed, (uniform (T.Div → T.Seed) rho1).toReal *
          ∑ b : Bool, (uniform Bool b).toReal * f s0 s1 rho0 rho1 b

/-- Real wire-PK `(ρ, b)` QROM unlinkability probability returning `badVal` on `ms0 = ms1`. -/
noncomputable def InteractiveSeededUnlinkEnv.probQromGuessWithBad (badVal : ℝ) : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  E.expectParams fun s0 s1 rho0 rho1 b =>
    (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
      if ms0 = ms1 then badVal
      else A.guessCorrectProb
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
        (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)

/-- Real wire-PK `(ρ, b)` QROM unlinkability probability (returning `0` on `ms0 = ms1`). -/
noncomputable def InteractiveSeededUnlinkEnv.probQromGuessNoColl : ℝ :=
  E.probQromGuessWithBad A 0

/-- Raw wire-PK `(ρ, b)` QROM unlinkability probability (no `ms0 = ms1` cutoff). -/
noncomputable def InteractiveSeededUnlinkEnv.probQromGuessRaw : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  E.expectParams fun s0 s1 rho0 rho1 b =>
    (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
      A.guessCorrectProb
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
        (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)

/-- Intermediate wire-PK probability after decoupling `mat_seed_0` from `H_div`. -/
noncomputable def InteractiveSeededUnlinkEnv.probMidGuess : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  E.expectParams fun s0 s1 rho0 rho1 b =>
    (∑ ms1 : T.Seed,
      A.guessCorrectProb
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1 rho1))
        (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)

/-- Wire-PK probability after decoupling both `mat_seed_0` and `mat_seed_1`. -/
noncomputable def InteractiveSeededUnlinkEnv.probDecoupledGuess : ℝ :=
  E.expectParams fun s0 s1 rho0 rho1 b =>
    A.guessCorrectProb E.baseTables (E.viewOfRho s0 s1 rho0 rho1 b) b

/-- Seeded MLWR unlinkability adversary extracted from `InteractiveSeededUnlinkQAdv`. -/
noncomputable def unlinkSeededMlwrAdv : UnlinkabilityAdversary T.Seed Sample M where
  run view := bernoulliPMF
    (interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k))
    (interactiveProb_nonneg _ _ _) (interactiveProb_le_one _ _ _)

private theorem expectSeededParams_abs_sub_le
    (f g : Secret → Secret → (T.Div → T.Seed) → (T.Div → T.Seed) → Bool → ℝ)
    {B : ℝ} (h : ∀ s0 s1 rho0 rho1 b, |f s0 s1 rho0 rho1 b - g s0 s1 rho0 rho1 b| ≤ B) :
    |E.expectParams f - E.expectParams g| ≤ B := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  exact pmf_expect_abs_sub_le E.cfg.secretDist _ _ fun s0 =>
    pmf_expect_abs_sub_le E.cfg.secretDist _ _ fun s1 =>
      pmf_expect_abs_sub_le (uniform (T.Div → T.Seed)) _ _ fun rho0 =>
        pmf_expect_abs_sub_le (uniform (T.Div → T.Seed)) _ _ fun rho1 =>
          pmf_expect_abs_sub_le (uniform Bool) _ _ fun b => h s0 s1 rho0 rho1 b

/-- Diagonal collision bound for wire-PK unlinkability (`≤ 1 / |T.Seed|`). -/
theorem unlink_seeded_coll_step_le {badVal : ℝ} (hbad : 0 ≤ badVal ∧ badVal ≤ 1) :
    letI : Fintype T.Seed := T.fintypeSeed
    |E.probQromGuessWithBad A badVal - E.probQromGuessRaw A| ≤ (Fintype.card T.Seed : ℝ)⁻¹ := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  refine expectSeededParams_abs_sub_le E _ _ fun s0 s1 rho0 rho1 b => ?_
  have hpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiag :
      (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
        if ms0 = ms1 then badVal
        else A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ) -
      (∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
        A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ) =
      (∑ ms1 : T.Seed,
        (badVal - A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b)) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ)) := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_div, div_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun ms1 _ => ?_)
    rw [Finset.sum_eq_single ms1]
    · simp
    · intro ms0 _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ ms1) h
  rw [hdiag, abs_div, abs_of_pos (mul_pos hpos hpos)]
  calc |∑ ms1 : T.Seed, (badVal - A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b)| /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ))
      ≤ (∑ ms1 : T.Seed, |badVal - A.guessCorrectProb
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
          (E.viewOfRho s0 s1 rho0 rho1 b) b|) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (mul_pos hpos hpos).le
    _ ≤ (∑ _ms1 : T.Seed, (1 : ℝ)) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card T.Seed : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun ms1 _ => by
            have hf := A.guessCorrectProb_mem_Icc
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms1 rho1 rho0))
              (E.viewOfRho s0 s1 rho0 rho1 b) b
            rw [abs_le]; constructor <;> linarith) (mul_pos hpos hpos).le
    _ = (Fintype.card T.Seed : ℝ)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [mul_comm, ← div_div, div_self hpos.ne', one_div]

/-- Hidden-prefix O2H bound decoupling `mat_seed_0` from `H_div` in wire-PK unlinkability. -/
theorem unlink_seeded_step0_le :
    letI : Fintype T.Seed := T.fintypeSeed
    |E.probQromGuessRaw A - E.probMidGuess A| ≤
      2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  let Hrest := dropOracle E.baseTables .H_div
  refine expectSeededParams_abs_sub_le E _ _ fun s0 s1 rho0 rho1 b => ?_
  have hpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ ms1 : T.Seed,
          ((∑ ms0 : T.Seed, A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle01 ms1 ms0 rho1 rho0))
              (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ) -
            A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle1 ms1 rho1))
              (E.viewOfRho s0 s1 rho0 rho1 b) b)|
      ≤ ∑ ms1 : T.Seed,
          |(∑ ms0 : T.Seed, A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle01 ms1 ms0 rho1 rho0))
              (E.viewOfRho s0 s1 rho0 rho1 b) b) / (Fintype.card T.Seed : ℝ) -
            A.guessCorrectProb (mergeTables .H_div Hrest (E.oracle1 ms1 rho1))
              (E.viewOfRho s0 s1 rho0 rho1 b) b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ms1 : T.Seed,
          (2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ)) :=
        Finset.sum_le_sum fun ms1 _ => by
          rw [guessCorrectProb_avg_sub_abs_eq A,
            singleOracle_avg_gap_eq (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
              .H_div Hrest (fun k => Fin.elim0 k) (E.oracle01 ms1 · rho1 rho0)
              (E.oracle1 ms1 rho1) _ _ (fun _ => rfl) rfl]
          exact quantum_hidden_prefix_bitVec_prob_le
            (projectToSingleOracle (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
              .H_div Hrest (fun k => Fin.elim0 k))
            (E.oracle01 ms1 · rho1 rho0) (E.oracle1 ms1 rho1)
            (projectOutProj_isProj _ _ _)
            (fun ms0 p hp => by simp [InteractiveSeededUnlinkEnv.oracle01, hp])
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Hidden-prefix O2H bound decoupling `mat_seed_1` from `H_div` in wire-PK unlinkability. -/
theorem unlink_seeded_step1_le :
    letI : Fintype T.Seed := T.fintypeSeed
    |E.probMidGuess A - E.probDecoupledGuess A| ≤
      2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by
  let _ := T.fintypeSeed; let _ := T.decEqSeed; let _ := T.nonemptySeed
  let Hrest := dropOracle E.baseTables .H_div
  refine expectSeededParams_abs_sub_le E _ _ fun s0 s1 rho0 rho1 b => ?_
  rw [guessCorrectProb_avg_sub_abs_eq A,
    singleOracle_avg_gap_eq (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
      .H_div Hrest (fun k => Fin.elim0 k) (E.oracle1 · rho1)
      (E.baseTables .H_div) _ E.baseTables (fun _ => rfl)
      (mergeTables_dropOracle E.baseTables .H_div)]
  exact quantum_hidden_prefix_bitVec_prob_le
    (projectToSingleOracle (A.toInteractiveQAlg (E.viewOfRho s0 s1 rho0 rho1 b))
      .H_div Hrest (fun k => Fin.elim0 k))
    (E.oracle1 · rho1) (E.baseTables .H_div)
    (projectOutProj_isProj _ _ _)
    (fun ms1 p hp => by simp [InteractiveSeededUnlinkEnv.oracle1, hp])

/-- Exact identity connecting `probDecoupledGuess` to the seeded `unlinkGuessGame` over
`E.cfg.ofSeeded E.genMat` (zero `genMat`-hiding hop). -/
theorem probDecoupledGuessSeeded_eq_mlwr_game :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probDecoupledGuess A =
      ((unlinkGuessGame (E.cfg.ofSeeded E.genMat) M (unlinkSeededMlwrAdv E A)) true).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  let runView (view : UnlinkabilityView T.Seed Sample M) (b : Bool) : PMF Bool :=
    ((unlinkSeededMlwrAdv E A).run view).map fun g => decide (g = b)
  have hrun (view : UnlinkabilityView T.Seed Sample M) (b : Bool) :
      runView view b = bernoulliPMF (A.guessCorrectProb E.baseTables view b)
        (A.guessCorrectProb_mem_Icc E.baseTables view b).1
        (A.guessCorrectProb_mem_Icc E.baseTables view b).2 := by
    ext out; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> cases out <;>
      simp [unlinkSeededMlwrAdv, bernoulliPMF_apply, InteractiveUnlinkQAdv.guessCorrectProb]
  have hrhs_eq :
      unlinkGuessGame (E.cfg.ofSeeded E.genMat) M (unlinkSeededMlwrAdv E A) =
      E.cfg.secretDist.bind fun s0 => E.cfg.secretDist.bind fun s1 =>
        (uniform (T.Div → T.Seed)).bind fun rho0 =>
          (uniform (T.Div → T.Seed)).bind fun rho1 =>
            (uniform Bool).bind fun b =>
              runView (E.viewOfRho s0 s1 rho0 rho1 b) b := by
    have h0 : uniform (Fin (M + 1) → T.Seed) =
        (uniform (T.Div → T.Seed)).map fun rho j => rho (divVec0 E.divs j) :=
      (uniform_restrict_injective_eq (Seed := T.Seed) (divVec0_injective E.divs)).symm
    have h1 : uniform (Fin (M + 1) → T.Seed) =
        (uniform (T.Div → T.Seed)).map fun rho j => rho (divVec1 E.divs j) :=
      (uniform_restrict_injective_eq (Seed := T.Seed) (divVec1_injective E.divs)).symm
    unfold unlinkGuessGame mlwrRealDist
    simp only [MLWRConfig.ofSeeded, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (E.cfg.secretDist.bind ·) (funext fun s0 => ?_)
    rw [PMF.bind_comm]
    refine congrArg (E.cfg.secretDist.bind ·) (funext fun s1 => ?_)
    rw [show (uniform (Fin (M + 1) → T.Seed)).bind (fun r0 =>
        (uniform (Fin (M + 1) → T.Seed)).bind (fun r1 =>
          (uniform Bool).bind fun b =>
            PMF.map (fun b' => decide (b' = b))
              ((unlinkSeededMlwrAdv E A).run
                (unlinkViewFromPair (r0, fun j => E.cfg.roundProd (E.genMat (r0 j)) s0)
                  (r1, fun j => E.cfg.roundProd (E.genMat (r1 j)) s1) b)))) =
      ((uniform (T.Div → T.Seed)).map fun rho j => rho (divVec0 E.divs j)).bind (fun r0 =>
        ((uniform (T.Div → T.Seed)).map fun rho j => rho (divVec1 E.divs j)).bind (fun r1 =>
          (uniform Bool).bind fun b =>
            PMF.map (fun b' => decide (b' = b))
              ((unlinkSeededMlwrAdv E A).run
                (unlinkViewFromPair (r0, fun j => E.cfg.roundProd (E.genMat (r0 j)) s0)
                  (r1, fun j => E.cfg.roundProd (E.genMat (r1 j)) s1) b)))) by
        rw [← h0, ← h1]]
    simp only [PMF.bind_map, Function.comp_def]
    rfl
  rw [hrhs_eq]
  unfold InteractiveSeededUnlinkEnv.probDecoupledGuess InteractiveSeededUnlinkEnv.expectParams
  have hstep {α : Type} [Fintype α] (μ : PMF α) (f : α → PMF Bool) :
      ((μ.bind f) true).toReal = ∑ a : α, (μ a).toReal * (f a true).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a))
        (pmf_apply_ne_top (f a) true)]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
  symm
  rw [hstep]
  refine Finset.sum_congr rfl fun s0 _ => congrArg ((E.cfg.secretDist s0).toReal * ·) ?_
  rw [hstep]
  refine Finset.sum_congr rfl fun s1 _ => congrArg ((E.cfg.secretDist s1).toReal * ·) ?_
  rw [hstep]
  refine Finset.sum_congr rfl fun rho0 _ => congrArg ((uniform (T.Div → T.Seed) rho0).toReal * ·) ?_
  rw [hstep]
  refine Finset.sum_congr rfl fun rho1 _ => congrArg ((uniform (T.Div → T.Seed) rho1).toReal * ·) ?_
  rw [hstep]
  exact Finset.sum_congr rfl fun b _ => by rw [hrun, bernoulliPMF_true_toReal]

/-- **Wire public-key `(ρ, b)` Interactive 7-Oracle QROM Unlinkability (`probQromGuessRaw`, no
`ms0 = ms1` cutoff).** Gives wallet `0` priority in the shared `H_div` table on equal master seeds
and fixes non-`H_div` tables and unprogrammed `H_div` rows to `baseTables` (no full shared-table
collision game); oracle schedule `sched` is fixed before the public view. -/
theorem xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probQromGuessRaw A ≤
      (1 / 2 : ℝ) +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) M (unlinkSeededMlwrAdv E A))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist1 T.Seed Sample M (unlinkSeededMlwrAdv E A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have h0 := le_abs_self (E.probQromGuessRaw A - E.probMidGuess A)
  have h1 := le_abs_self (E.probMidGuess A - E.probDecoupledGuess A)
  have hmlwr := unlinkGuessGame_toReal_le (E.cfg.ofSeeded E.genMat) M (unlinkSeededMlwrAdv E A)
  rw [← probDecoupledGuessSeeded_eq_mlwr_game E A] at hmlwr
  have hsum : 2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
      2 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) =
      4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) := by ring
  linarith [unlink_seeded_step0_le E A, unlink_seeded_step1_le E A]

/-- **Wire public-key `(ρ, b)` Interactive 7-Oracle QROM Unlinkability (`probQromGuessNoColl`,
CF-06/CF-10).** Exposes `(ρ, b)` (matching `kopisEncodePk`), **scores equal master seeds
`ms0 = ms1` as `0`** (collision discarded), fixes non-`H_div` tables and unprogrammed `H_div` rows
to `baseTables` (no full shared-table game), fixes oracle schedule `sched`, and reduces to two
`(M + 1)`-block seeded Decision-MLWR advantages over `E.cfg.ofSeeded E.genMat` (no `genMat` gap). -/
theorem xiphos_interactive_qrom_seeded_unlinkability_prob_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    E.probQromGuessNoColl A ≤
      (1 / 2 : ℝ) +
        (Fintype.card T.Seed : ℝ)⁻¹ +
        4 * (totalQueryCount A.sched .H_div : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist0 (E.cfg.ofSeeded E.genMat) M (unlinkSeededMlwrAdv E A))).toReal +
        (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (M + 1)
          (unlinkDist1 T.Seed Sample M (unlinkSeededMlwrAdv E A))).toReal := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  have hc := le_abs_self (E.probQromGuessNoColl A - E.probQromGuessRaw A)
  have hcoll : |E.probQromGuessNoColl A - E.probQromGuessRaw A| ≤ (Fintype.card T.Seed : ℝ)⁻¹ :=
    unlink_seeded_coll_step_le E A (by norm_num)
  linarith [xiphos_interactive_qrom_seeded_unlinkability_raw_prob_le E A]

end SeededUnlinkAssembly

end Xiphos.QROM
