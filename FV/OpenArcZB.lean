import FV.OpenArcGauss
import FV.NearFullLaw
import FV.OuterArcDefs
import GMSConeTimes.ConeLimit13

/-!
# Hypotheses `h2a`, `h2b` of results 23, 24 for GMS I's two-sided Brownian motion `ZB`

For four independent standard Brownian motions `B` and `p ∈ (0, 1/2)`:

* `fvw_ZB_version`: GMS I's two-sided correlated Brownian motion `ZB B p` has a measurable
  continuous version `Z : Ω → PathL` (`∀ᵐ ω, ∀ t, Z ω t = ZB B p ω t`);
* `fvw_isCorrBM_shift`, `fvw_isCorrBM_rev`: for every such version and every real `q`, the
  forward increment process `shiftR q Z` and the reversed increment process `fvo_rev q Z` are
  correlated Brownian motions (`IsCorrBM`). The four driving motions are explicit two-sided
  shifts of `B` (`FV/OpenArcGauss.lean`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvw_alpha_pos {p : unitInterval} (hp1 : (p : ℝ) < 1 / 2) : 0 < Sheffield.alpha (p : ℝ) := by
  unfold Sheffield.alpha
  exact lt_max_of_lt_left (by linarith)

lemma fvw_ZB_eq {Ω : Type*} [MeasurableSpace Ω] {p : unitInterval} (hα : 0 < Sheffield.alpha (p : ℝ))
    (B : Fin 4 → ℝ≥0 → Ω → ℝ) (ω : Ω) (x : ℝ) :
    PS.ZB B p ω x = Lmap (fvw_V B 0 (Sheffield.alpha (p : ℝ) * x) ω, fvw_V B 1 x ω) := by
  rw [fvw_V_eq, fvw_V_eq]
  unfold PS.ZB
  by_cases hx : 0 ≤ x
  · simp [hx, mul_nonneg hα.le hx, fvw_pos]
  · have h1 : ¬ 0 ≤ Sheffield.alpha (p : ℝ) * x := not_le.2 (mul_neg_of_pos_of_neg hα (not_le.1 hx))
    simp [hx, h1, fvw_neg, mul_neg]

section

set_option linter.unusedSectionVars false

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open Classical in
/-- The continuous version of `ZB B p` (`0` off the continuity set). -/
def fvw_Zc (B : Fin 4 → ℝ≥0 → Ω → ℝ) (p : unitInterval) (ω : Ω) : PathL :=
  if h : Continuous (PS.ZB B p ω) then ⟨_, h⟩ else 0

lemma fvw_Zc_aemeasurable {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (p : unitInterval) : AEMeasurable (fvw_Zc B p) P := by
  have hBm : ∀ i t, AEMeasurable (B i t) P := fun i t => (hB i).toIsPreBrownianReal.aemeasurable t
  have h1 : AEMeasurable (fun ω (q : ℚ) => PS.ZB B p ω q) P := by
    refine aemeasurable_pi_lambda (fun q => ?_)
    unfold PS.ZB
    split_ifs
    · exact continuous_Lmap.measurable.comp_aemeasurable ((hBm _ _).prodMk (hBm _ _))
    · exact continuous_Lmap.measurable.comp_aemeasurable ((hBm _ _).prodMk (hBm _ _))
  have hR : AEMeasurable (fun ω => fva2r_rat (fvw_Zc B p ω)) P := by
    refine h1.congr ?_
    filter_upwards [PS.ae_continuous_ZB B hB p] with ω h
    funext q
    simp [fvw_Zc, h, fva2r_rat]
  have hN : NullMeasurable (fvw_Zc B p) P := by
    intro S hS
    obtain ⟨S', hS', hSS⟩ := fvn_borel_le_rat S hS
    rw [← hSS]
    exact hR.nullMeasurable hS'
  exact hN.aemeasurable

/-- **Measurable continuous version of `ZB`.** -/
theorem fvw_ZB_version {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (p : unitInterval) :
    ∃ Z : Ω → PathL, Measurable Z ∧ ∀ᵐ ω ∂P, ∀ t, Z ω t = PS.ZB B p ω t := by
  have hA := fvw_Zc_aemeasurable hB p
  refine ⟨hA.mk _, hA.measurable_mk, ?_⟩
  filter_upwards [hA.ae_eq_mk, PS.ae_continuous_ZB B hB p] with ω h hc t
  rw [← h]
  simp [fvw_Zc, hc]

lemma fvw_coe_toNNReal_mul {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    (((α * t).toNNReal : ℝ≥0) : ℝ) = α * max t 0 := by
  rw [Real.coe_toNNReal', mul_max_of_nonneg _ _ hα, mul_zero]

/-- Choices for the forward shift. -/
def fvw_aS : Fin 4 → Fin 2 := ![0, 1, 0, 1]
def fvw_eS : Fin 4 → ℝ := ![1, 1, -1, -1]
def fvw_eR : Fin 4 → ℝ := ![-1, -1, 1, 1]

lemma fvw_adm_S : fvw_Adm fvw_aS fvw_eS := by
  refine ⟨fun i => ?_, fun i j hij h => ?_⟩
  · fin_cases i <;> simp [fvw_eS]
  · fin_cases i <;> fin_cases j <;> simp_all [fvw_aS, fvw_eS]

lemma fvw_adm_R : fvw_Adm fvw_aS fvw_eR := by
  refine ⟨fun i => ?_, fun i j hij h => ?_⟩
  · fin_cases i <;> simp [fvw_eR]
  · fin_cases i <;> fin_cases j <;> simp_all [fvw_aS, fvw_eR]

variable {B : Fin 4 → ℝ≥0 → Ω → ℝ} {p : unitInterval}

/-- **Hypothesis `h2b` for `ZB`**: forward increments from any time `q` of a version of `ZB` form a
correlated Brownian motion. -/
theorem fvw_isCorrBM_shift (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (hp1 : (p : ℝ) < 1 / 2) {Z : Ω → PathL}
    (hZm : Measurable Z) (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = PS.ZB B p ω t) (q : ℝ) :
    IsCorrBM P p (fun ω => shiftR q (Z ω)) := by
  have hα := fvw_alpha_pos hp1
  set α := Sheffield.alpha (p : ℝ)
  let c : Fin 2 → ℝ := ![α * q, q]
  refine ⟨(continuous_shiftR.comp (continuous_const.prodMk continuous_id)).measurable.comp hZm,
    fvw_B' B fvw_aS fvw_eS c, fun i => fvw_B'_bm hB hind fvw_adm_S c i,
    fvw_B'_indep (fun i => (hB i).toIsPreBrownianReal) hind fvw_adm_S c, ?_⟩
  filter_upwards [hZ] with ω h t
  rw [shiftR_apply, h, h, fvw_ZB_eq hα, fvw_ZB_eq hα]
  simp only [fvw_B', fvw_aS, fvw_eS, c, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fvw_coe_toNNReal_mul hα.le, Real.coe_toNNReal']
  have e1 : α * q + 1 * (α * max t 0) = α * (q + max t 0) := by ring
  have e2 : q + 1 * max t 0 = q + max t 0 := by ring
  rw [e1, e2]
  ext <;> simp [Lmap] <;> ring

lemma fvw_measurable_rev (q : ℝ) : Measurable (fun w : PathL => fvo_rev q w) :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    ((continuous_eval_const _).sub (continuous_eval_const _)).measurable

/-- **Hypothesis `h2a` for `ZB`**: reversed increments from any time `q` of a version of `ZB` form a
correlated Brownian motion. -/
theorem fvw_isCorrBM_rev (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (hp1 : (p : ℝ) < 1 / 2) {Z : Ω → PathL}
    (hZm : Measurable Z) (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = PS.ZB B p ω t) (q : ℝ) :
    IsCorrBM P p (fun ω => fvo_rev q (Z ω)) := by
  have hα := fvw_alpha_pos hp1
  set α := Sheffield.alpha (p : ℝ)
  let c : Fin 2 → ℝ := ![α * q, q]
  refine ⟨(fvw_measurable_rev q).comp hZm,
    fvw_B' B fvw_aS fvw_eR c, fun i => fvw_B'_bm hB hind fvw_adm_R c i,
    fvw_B'_indep (fun i => (hB i).toIsPreBrownianReal) hind fvw_adm_R c, ?_⟩
  filter_upwards [hZ] with ω h t
  rw [fvo_rev_apply, h, h, fvw_ZB_eq hα, fvw_ZB_eq hα]
  simp only [fvw_B', fvw_aS, fvw_eR, c, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fvw_coe_toNNReal_mul hα.le, Real.coe_toNNReal']
  have e1 : α * q + -1 * (α * max t 0) = α * (q - max t 0) := by ring
  have e2 : q + -1 * max t 0 = q - max t 0 := by ring
  rw [e1, e2]
  ext <;> simp [Lmap] <;> ring

end

end FV
