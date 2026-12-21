import FV.OpenCompD2

/-!
# FV result 48, component graph property from the reference: closing tools

* `fvz_d_cond_bound`: from the bound on the good box (`fvz_d_dom`) and the box mass of result
  34a, the conditional expectation under `μ(· | ℰ)` of a `[0,1]`-valued function is `≤ q + r`.
* `fvz_d_close`: if `∫ g∘T dν ≤ a + b ∫ g dρ` for every Lipschitz `g ∈ [0,1]`, then
  `ν(A) ≤ a` for every Borel `A` with `T⁻¹A = A` and `ρ(A) = 0` (closed sets via thickened
  indicators, then inner regularity).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

lemma fvz_d_cond_bound {p : unitInterval} {E' B : Set Seq} (hB : MeasurableSet B)
    {f : Seq → ℝ≥0} (hf : Measurable f) (hf1 : ∀ X, f X ≤ 1) {q r : ℝ} (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hBE : ∫⁻ X in B ∩ E', (f X : ℝ≥0∞) ∂(mu p) ≤ ENNReal.ofReal r * mu p E')
    (h34 : (1 - q) * (mu p E').toReal ≤ (mu p (E' ∩ B)).toReal) :
    ∫ X, (f X : ℝ) ∂((mu p)[|E']) ≤ q + r := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun X => NNReal.coe_nonneg _)
    (NNReal.continuous_coe.measurable.comp hf).aestronglyMeasurable]
  simp only [ENNReal.ofReal_coe_nnreal]
  by_cases h0 : mu p E' = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0, lintegral_zero_measure, ENNReal.toReal_zero]
    positivity
  have hdiff : mu p (E' \ B) ≤ ENNReal.ofReal q * mu p E' := by
    have h1 := measure_inter_add_sdiff (μ := mu p) E' hB
    have h2 : (mu p (E' ∩ B)).toReal + (mu p (E' \ B)).toReal = (mu p E').toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (E' \ B)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) E'), ← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hsplit : ∫⁻ X in E', (f X : ℝ≥0∞) ∂(mu p) ≤ ENNReal.ofReal (r + q) * mu p E' := by
    rw [← lintegral_inter_add_sdiff _ E' hB, Set.inter_comm E' B]
    have h3 : ∫⁻ X in E' \ B, (f X : ℝ≥0∞) ∂(mu p) ≤ mu p (E' \ B) := by
      calc _ ≤ ∫⁻ _ in E' \ B, 1 ∂(mu p) := lintegral_mono fun X => ENNReal.coe_le_one_iff.2 (hf1 X)
        _ = _ := by rw [setLIntegral_const, one_mul]
    calc _ ≤ ENNReal.ofReal r * mu p E' + ENNReal.ofReal q * mu p E' :=
          add_le_add hBE (h3.trans hdiff)
      _ = _ := by rw [ENNReal.ofReal_add hr hq, add_mul]
  have hκ : ∫⁻ X, (f X : ℝ≥0∞) ∂((mu p)[|E']) ≤ ENNReal.ofReal (r + q) := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    calc (mu p E')⁻¹ * ∫⁻ X in E', (f X : ℝ≥0∞) ∂(mu p)
        ≤ (mu p E')⁻¹ * (ENNReal.ofReal (r + q) * mu p E') := by gcongr
      _ = _ := by
        rw [mul_comm (ENNReal.ofReal _), ← mul_assoc,
          ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  calc _ ≤ (ENNReal.ofReal (r + q)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hκ
    _ = q + r := by rw [ENNReal.toReal_ofReal (by positivity)]; ring

lemma fvz_d_close {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (ν ρ : Measure S) [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (T : S → S) (hT : Measurable T)
    {a b : ℝ≥0∞}
    (h : ∀ g : S →ᵇ ℝ≥0, (∃ K : ℝ≥0, LipschitzWith K g) → (∀ z, g z ≤ 1) →
      ∫⁻ z, (g (T z) : ℝ≥0∞) ∂ν ≤ a + b * ∫⁻ z, (g z : ℝ≥0∞) ∂ρ) (hb : b ≠ ⊤)
    {A : Set S} (hA : MeasurableSet A) (hTA : T ⁻¹' A = A) (hρA : ρ A = 0) : ν A ≤ a := by
  have hcl : ∀ F : Set S, IsClosed F → ν.map T F ≤ a + b * ρ F := by
    intro F hF
    have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed (ν.map T) hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed ρ hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 : Tendsto (fun n => a + b * ∫⁻ z, (thickenedIndicator (hδ n) F z : ℝ≥0∞) ∂ρ)
        atTop (𝓝 (a + b * ρ F)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h2 (Or.inr hb))
    refine le_of_tendsto_of_tendsto' h1 h3 fun n => ?_
    rw [lintegral_map (thickenedIndicator (hδ n) F).measurable_coe_ennreal_comp hT]
    exact h _ ⟨_, lipschitzWith_thickenedIndicator (hδ n) F⟩
      (fun z => thickenedIndicator_le_one _ _ _)
  calc ν A = ν.map T A := by rw [Measure.map_apply hT hA, hTA]
    _ = ⨆ (K) (_ : K ⊆ A) (_ : IsClosed K), ν.map T K :=
        hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)
    _ ≤ a := iSup₂_le fun F hF => iSup_le fun hFc => (hcl F hFc).trans (by
        rw [measure_mono_null hF hρA, mul_zero, add_zero])

end FV
