import GMSFK2.TailImports
import GMSFK2.TailAnalysis

/-!
# Marginals of the density `gJL`

* `∫ gJL(t, v) dv = Kτ t^{−3/2} e^{−a₁/t}` with `Kτ = A √(π/a₂)` (`integral_gJL_v`);
* `∫ gJL(t, v) dt = A / (a₁ + a₂(v − c)²)` (`integral_gJL_t`), a Cauchy density;
* tails of the two marginal measures (`tail_tau`, `tail_w_up`, `tail_w_low`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

variable {p : unitInterval}

lemma alpha_pos (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : 0 < alpha p := by
  unfold alpha; exact lt_max_of_lt_left (by linarith)

lemma alpha_lt_one (hp0 : 0 < (p : ℝ)) : alpha p < 1 := by
  unfold alpha; exact max_lt (by linarith) one_pos

section consts
variable (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

lemma sig2_pos : 0 < sig2 p := by unfold sig2; linarith [alpha_pos hp0 hp1]
lemma sigt2_pos : 0 < sigt2 p := by
  unfold sigt2; have := alpha_pos hp0 hp1; positivity
lemma a1_pos : 0 < a1JL p := by unfold a1JL; have := sig2_pos hp0 hp1; positivity
lemma a2_pos : 0 < a2JL p := by unfold a2JL; have := sigt2_pos hp0 hp1; positivity
lemma A_pos : 0 < AJL p := by
  unfold AJL
  have h1 := Real.sqrt_pos.2 (sig2_pos hp0 hp1)
  have h2 := Real.sqrt_pos.2 (sigt2_pos hp0 hp1)
  positivity

end consts

/-- `Kτ = A √(π / a₂)`. -/
def Ktau (p : unitInterval) : ℝ := AJL p * √(π / a2JL p)

lemma gJL_pos_t {t : ℝ} (ht : 0 < t) (v : ℝ) :
    gJL p (t, v) = AJL p * t ^ (-2 : ℝ) * exp (-(a1JL p + a2JL p * (v - cJL p) ^ 2) / t) := by
  simp [gJL, ht]

lemma gJL_nonpos_t {t : ℝ} (ht : t ≤ 0) (v : ℝ) : gJL p (t, v) = 0 := by
  simp [gJL, not_lt.2 ht]

lemma gJL_nonneg (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (z : ℝ × ℝ) : 0 ≤ gJL p z := by
  unfold gJL
  split_ifs with h
  · have := A_pos hp0 hp1; positivity
  · exact le_rfl

lemma measurable_gJL : Measurable (gJL p) := by
  unfold gJL
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  fun_prop

section marg
variable (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

lemma integral_gJL_v {t : ℝ} (ht : 0 < t) :
    ∫ v, gJL p (t, v) = Ktau p * t ^ (-(3 / 2) : ℝ) * exp (-a1JL p / t) := by
  simp_rw [gJL_pos_t ht]
  rw [integral_const_mul, integral_gauss_shift ht]
  have ha2 := a2_pos hp0 hp1
  have e1 : √(π / (a2JL p / t)) = √(π / a2JL p) * t ^ (1 / 2 : ℝ) := by
    rw [show π / (a2JL p / t) = π / a2JL p * t by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow t]
  have e2 : t ^ (-2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (-(3 / 2) : ℝ) := by
    rw [← rpow_add ht]; norm_num
  rw [e1, Ktau]
  calc AJL p * t ^ (-2 : ℝ) * (exp (-a1JL p / t) * (√(π / a2JL p) * t ^ (1 / 2 : ℝ)))
      = AJL p * √(π / a2JL p) * (t ^ (-2 : ℝ) * t ^ (1 / 2 : ℝ)) * exp (-a1JL p / t) := by ring
    _ = _ := by rw [e2]

lemma integrable_gJL_v {t : ℝ} (ht : 0 < t) : Integrable fun v => gJL p (t, v) := by
  simp_rw [gJL_pos_t ht]
  exact (integrable_gauss_shift (a2_pos hp0 hp1) ht).const_mul _

lemma lintegral_gJL_v {t : ℝ} (ht : 0 < t) :
    ∫⁻ v, ENNReal.ofReal (gJL p (t, v)) =
      ENNReal.ofReal (Ktau p * t ^ (-(3 / 2) : ℝ) * exp (-a1JL p / t)) := by
  rw [← integral_gJL_v hp0 hp1 ht, ofReal_integral_eq_lintegral_ofReal
    (integrable_gJL_v hp0 hp1 ht) (ae_of_all _ fun v => gJL_nonneg hp0 hp1 _)]

lemma lintegral_gJL_v_nonpos {t : ℝ} (ht : t ≤ 0) : ∫⁻ v, ENNReal.ofReal (gJL p (t, v)) = 0 := by
  simp [gJL_nonpos_t ht]

lemma lintegral_gJL_t (v : ℝ) :
    ∫⁻ t, ENNReal.ofReal (gJL p (t, v)) =
      ENNReal.ofReal (AJL p / (a1JL p + a2JL p * (v - cJL p) ^ 2)) := by
  set b := a1JL p + a2JL p * (v - cJL p) ^ 2
  have hb : 0 < b := cauchy_den_pos (a1_pos hp0 hp1) (a2_pos hp0 hp1) _
  have e : (fun t => ENNReal.ofReal (gJL p (t, v))) =
      (Ioi 0).indicator fun t => ENNReal.ofReal (AJL p * ((t ^ 2)⁻¹ * exp (-b / t))) := by
    ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), gJL_pos_t ht]
      congr 1
      rw [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [rpow_neg ht.le]; norm_cast]
      ring
    · rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), gJL_nonpos_t (not_lt.1 ht)]
      simp
  rw [e, lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_inv_sq_exp hb).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
      have := A_pos hp0 hp1; positivity), integral_const_mul, integral_inv_sq_exp hb]
  congr 1; field_simp

end marg

/-- The measure with density `gJL`. -/
def muG (p : unitInterval) : Measure (ℝ × ℝ) := volume.withDensity fun z => ENNReal.ofReal (gJL p z)

section tails
variable (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

lemma muG_fst_Ioi {x : ℝ} (hx : 0 < x) :
    (muG p).map Prod.fst (Ioi x) =
      ENNReal.ofReal (∫ t in Ioi x, Ktau p * t ^ (-(3 / 2) : ℝ) * exp (-a1JL p / t)) := by
  rw [Measure.map_apply measurable_fst measurableSet_Ioi, muG,
    withDensity_apply _ (measurable_fst measurableSet_Ioi)]
  rw [show (Prod.fst ⁻¹' Ioi x : Set (ℝ × ℝ)) = Ioi x ×ˢ univ by ext; simp]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (measurable_gJL.ennreal_ofReal.aemeasurable)]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t (ht : x < t) =>
    lintegral_gJL_v hp0 hp1 (lt_trans hx ht))]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_tau_density (a1_pos hp0 hp1).le hx)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : x < t) => by
      have := A_pos hp0 hp1
      have : 0 < t := lt_trans hx ht
      unfold Ktau; positivity)]

lemma muG_fst_Iio {x : ℝ} (hx : 0 ≤ x) : (muG p).map Prod.fst (Iio (-x)) = 0 := by
  rw [Measure.map_apply measurable_fst measurableSet_Iio, muG,
    withDensity_apply _ (measurable_fst measurableSet_Iio)]
  rw [show (Prod.fst ⁻¹' Iio (-x) : Set (ℝ × ℝ)) = Iio (-x) ×ˢ univ by ext; simp]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (measurable_gJL.ennreal_ofReal.aemeasurable)]
  have h0 : ∀ t ∈ Iio (-x), ∫⁻ v, ENNReal.ofReal (gJL p (t, v)) = 0 := fun t ht =>
    lintegral_gJL_v_nonpos hp0 hp1 (by have : t < -x := ht; linarith)
  rw [setLIntegral_congr_fun measurableSet_Iio h0]
  simp

lemma muG_snd (s : Set ℝ) (hs : MeasurableSet s) :
    (muG p).map Prod.snd s =
      ∫⁻ v in s, ENNReal.ofReal (AJL p / (a1JL p + a2JL p * (v - cJL p) ^ 2)) := by
  rw [Measure.map_apply measurable_snd hs, muG, withDensity_apply _ (measurable_snd hs)]
  rw [show (Prod.snd ⁻¹' s : Set (ℝ × ℝ)) = univ ×ˢ s by ext; simp]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm _ (measurable_gJL.ennreal_ofReal.aemeasurable)]
  exact setLIntegral_congr_fun hs fun v _ => lintegral_gJL_t hp0 hp1 v

lemma integrableOn_cauchy (c : ℝ) {x : ℝ} (hx : c < x) :
    IntegrableOn (fun v => AJL p / (a1JL p + a2JL p * (v - c) ^ 2)) (Ioi x) := by
  have ha := a1_pos hp0 hp1; have hb := a2_pos hp0 hp1; have hA := A_pos hp0 hp1
  refine Integrable.mono' ((integrableOn_inv_sq_shift (e := -c) (by linarith)).const_mul
    (AJL p / a2JL p)) (continuous_cauchy _ _ _ c ha hb).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
  have hv' : c < v := lt_trans hx hv
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hA.le (cauchy_den_pos ha hb _).le),
    ← sub_eq_add_neg]
  exact cauchy_le hA.le ha hb (by linarith)

lemma muG_snd_Ioi {x : ℝ} (hx : cJL p < x) :
    (muG p).map Prod.snd (Ioi x) =
      ENNReal.ofReal (∫ v in Ioi x, AJL p / (a1JL p + a2JL p * (v - cJL p) ^ 2)) := by
  rw [muG_snd hp0 hp1 _ measurableSet_Ioi, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_cauchy hp0 hp1 _ hx) (ae_of_all _ fun v => div_nonneg (A_pos hp0 hp1).le
      (cauchy_den_pos (a1_pos hp0 hp1) (a2_pos hp0 hp1) _).le)]

lemma muG_snd_Iio {x : ℝ} (hx : -cJL p < x) :
    (muG p).map Prod.snd (Iio (-x)) =
      ENNReal.ofReal (∫ v in Ioi x, AJL p / (a1JL p + a2JL p * (v - -cJL p) ^ 2)) := by
  rw [muG_snd hp0 hp1 _ measurableSet_Iio]
  set F : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (AJL p / (a1JL p + a2JL p * (v - cJL p) ^ 2))
  have hF : Measurable F := (continuous_cauchy _ _ _ _ (a1_pos hp0 hp1)
    (a2_pos hp0 hp1)).measurable.ennreal_ofReal
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self]
  have e : (fun v => (Iio (-x)).indicator F (-v)) = (Ioi x).indicator fun v =>
      ENNReal.ofReal (AJL p / (a1JL p + a2JL p * (v - -cJL p) ^ 2)) := by
    ext v
    by_cases hv : x < v
    · rw [Set.indicator_of_mem (show -v ∈ Iio (-x) by simp [hv]),
        Set.indicator_of_mem (show v ∈ Ioi x from hv)]
      simp only [F]; congr 2; ring
    · rw [Set.indicator_of_notMem (show -v ∉ Iio (-x) by simpa using hv),
        Set.indicator_of_notMem (show v ∉ Ioi x from hv)]
  rw [e, lintegral_indicator measurableSet_Ioi, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_cauchy hp0 hp1 _ hx) (ae_of_all _ fun v => div_nonneg (A_pos hp0 hp1).le
      (cauchy_den_pos (a1_pos hp0 hp1) (a2_pos hp0 hp1) _).le)]

end tails

end FK2
end GMS
