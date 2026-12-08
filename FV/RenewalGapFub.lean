import FV.RenewalGapW

/-!
# Integrating the prefix-density premise over `(s, v)`

`∫ g(z) E[G(Q_z stopped at τ_a)] dz = E[G(w stopped at τ_a)]` (Tonelli/Fubini, the inner density
integrating to one by an affine change of variables and `Imported.HitJointLaw`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

lemma fvm_map_affine1 {d : ℝ} (hd : 0 < d) (t : ℝ) :
    Measure.map (fun y : ℝ => (y - t) / d) volume = ENNReal.ofReal d • volume := by
  have e : (fun y : ℝ => (y - t) / d) = (fun y => d⁻¹ * y) ∘ (fun y => y + -t) := by
    funext y; simp only [Function.comp_apply]; ring
  rw [e, ← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
    map_add_right_eq_self, Real.map_volume_mul_left (inv_ne_zero hd.ne'), inv_inv,
    abs_of_pos hd]

lemma fvm_map_affine {c : ℝ} (hc : 0 < c) (t x : ℝ) :
    Measure.map (fun z : ℝ × ℝ => ((z.1 - t) / c ^ 2, (z.2 - x) / c)) volume =
      ENNReal.ofReal (c ^ 3) • volume := by
  have e : (fun z : ℝ × ℝ => ((z.1 - t) / c ^ 2, (z.2 - x) / c)) =
      Prod.map (fun y : ℝ => (y - t) / c ^ 2) (fun y : ℝ => (y - x) / c) := rfl
  rw [e, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    fvm_map_affine1 (by positivity) t, fvm_map_affine1 hc x, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
  congr 2

lemma fvm_integral_affine {g : ℝ × ℝ → ℝ} (hg : Integrable g) {c : ℝ} (hc : 0 < c) (t x : ℝ) :
    Integrable (fun z : ℝ × ℝ => g ((z.1 - t) / c ^ 2, (z.2 - x) / c)) ∧
      ∫ z : ℝ × ℝ, (c ^ 3)⁻¹ * g ((z.1 - t) / c ^ 2, (z.2 - x) / c) = ∫ z, g z := by
  have hL : Measurable fun z : ℝ × ℝ => ((z.1 - t) / c ^ 2, (z.2 - x) / c) := by fun_prop
  have hmap := fvm_map_affine hc t x
  have hgi : Integrable g (Measure.map (fun z : ℝ × ℝ => ((z.1 - t) / c ^ 2, (z.2 - x) / c))
      volume) := by
    rw [hmap]; exact hg.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure hgi.aestronglyMeasurable hL.aemeasurable).1 hgi, ?_⟩
  rw [integral_const_mul]
  have := integral_map (μ := volume) hL.aemeasurable (f := g) (by
    rw [hmap]; exact hg.aestronglyMeasurable.smul_measure _)
  rw [← this, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- `gJL` is a probability density (from `Imported.HitJointLaw`). -/
lemma fvm_gJL_prob (hHJ : Imported.HitJointLaw) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    Integrable (gJL p) ∧ ∫ z, gJL p z = 1 := by
  have h := hHJ P' B hB hind p hp0 hp1
  have hmass : ∫⁻ z, ENNReal.ofReal (gJL p z) = 1 := by
    have : (volume.withDensity fun z => ENNReal.ofReal (gJL p z)) univ = 1 := by
      rw [← h]
      by_cases hAE : AEMeasurable (JLlimit B p) P'
      · rw [Measure.map_apply_of_aemeasurable hAE MeasurableSet.univ]; simp
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero hAE (IsProbabilityMeasure.ne_zero P')]
        simp
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hnn : 0 ≤ᵐ[volume] gJL p := Eventually.of_forall fun z => gJL_nonneg hp0 hp1 z
  have hint : Integrable (gJL p) := by
    refine ⟨measurable_gJL.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hmass]; exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_gJL.aestronglyMeasurable, hmass]
  simp

/-- The integrand of the integrated prefix-density identity. -/
def fvm_D {Ω' : Type} (p : unitInterval) (B : Fin 4 → ℝ≥0 → Ω' → ℝ) {T : ℝ}
    (G : fvb_Path T → ℝ) (a : ℝ) (z : ℝ × ℝ) (ω : Ω') : ℝ :=
  G (fvb_toPath T (fvb_stop a (fvb_w B p ω))) *
    (((1 - a) ^ 3)⁻¹ * gJL p ((z.1 - fvb_tau a (fvb_w B p ω)) / (1 - a) ^ 2,
      (z.2 - (fvb_w B p ω (fvb_tau a (fvb_w B p ω))).2) / (1 - a)))

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {B : Fin 4 → ℝ≥0 → Ω' → ℝ}

/-- The premise, extended by `0` to `s ≤ 0`, with `W = B`. -/
lemma fvm_prefix_all (hFP : Imported.FirstPassageBridgePrefix) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') {T : ℝ} (hT : 0 < T)
    (G : fvb_Path T →ᵇ ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (z : ℝ × ℝ) :
    gJL p z * ∫ ω, G (fvb_toPath T (fvb_stop a (fvb_Q p B z.1 z.2 ω))) ∂P' =
      ∫ ω, fvm_D p B G a z ω ∂P' := by
  rcases lt_or_ge 0 z.1 with hz | hz
  · exact hFP p hp0 hp1 P' B hB hind P' B hB hind z.1 z.2 a T hz ha0 ha1 hT G
      G.continuous.measurable ⟨‖G‖, fun x => G.norm_coe_le_norm x⟩
  · have h0 : gJL p z = 0 := by unfold gJL; rw [if_neg (not_lt.2 hz)]
    rw [h0, zero_mul]
    symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
    have h1 : ¬ 0 < (z.1 - fvb_tau a (fvb_w B p ω)) / (1 - a) ^ 2 := by
      have := fvb_tau_nonneg a (fvb_w B p ω)
      exact not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp only [fvm_D, gJL, if_neg h1, mul_zero, Pi.zero_apply]

lemma fvm_D_aesm (hLC : Imported.LevelCross) {p : unitInterval} (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') {T : ℝ} (G : fvb_Path T →ᵇ ℝ) {a : ℝ}
    (ha0 : 0 < a) :
    AEStronglyMeasurable (Function.uncurry (fvm_D p B G a)) (volume.prod P') := by
  have hY := (G.continuous.measurable.comp_aemeasurable (fvm_aemeas_stopw hLC hB hind p ha0 T))
  have hτ := fvm_aemeas_tau hLC hB hind p ha0
  have hx := fvm_aemeas_xa hLC hB hind p ha0
  have h1 : AEMeasurable (fun q : (ℝ × ℝ) × Ω' =>
      G (fvb_toPath T (fvb_stop a (fvb_w B p q.2)))) (volume.prod P') := hY.comp_snd
  have h2 : AEMeasurable (fun q : (ℝ × ℝ) × Ω' =>
      (q.1, fvb_tau a (fvb_w B p q.2), (fvb_w B p q.2 (fvb_tau a (fvb_w B p q.2))).2))
      (volume.prod P') := measurable_fst.aemeasurable.prodMk (hτ.comp_snd.prodMk hx.comp_snd)
  have hg : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ =>
      ((1 - a) ^ 3)⁻¹ * gJL p ((r.1.1 - r.2.1) / (1 - a) ^ 2, (r.1.2 - r.2.2) / (1 - a)) :=
    measurable_const.mul (measurable_gJL.comp (by fun_prop))
  exact (h1.mul (hg.comp_aemeasurable h2)).aestronglyMeasurable

/-- **Integrated prefix identity.** -/
theorem fvm_fubini (hLC : Imported.LevelCross) (hHJ : Imported.HitJointLaw)
    (hFP : Imported.FirstPassageBridgePrefix) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') {T : ℝ} (hT : 0 < T)
    (G : fvb_Path T →ᵇ ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    AEStronglyMeasurable (fun z => gJL p z *
        ∫ ω, G (fvb_toPath T (fvb_stop a (fvb_Q p B z.1 z.2 ω))) ∂P') volume ∧
      ∫ z, gJL p z * ∫ ω, G (fvb_toPath T (fvb_stop a (fvb_Q p B z.1 z.2 ω))) ∂P' =
        ∫ ω, G (fvb_toPath T (fvb_stop a (fvb_w B p ω))) ∂P' := by
  obtain ⟨hgi, hg1⟩ := fvm_gJL_prob hHJ hp0 hp1 P' B hB hind
  have hc : 0 < 1 - a := by linarith
  have hpre := fvm_prefix_all hFP hp0 hp1 hB hind hT G ha0 ha1 (P' := P')
  have hfun : (fun z => gJL p z * ∫ ω, G (fvb_toPath T (fvb_stop a (fvb_Q p B z.1 z.2 ω))) ∂P') =
      fun z => ∫ ω, fvm_D p B G a z ω ∂P' := funext hpre
  have haesm := fvm_D_aesm hLC (p := p) hB hind G ha0 (P' := P')
  refine ⟨by rw [hfun]; exact haesm.integral_prod_right', ?_⟩
  -- inner integrals in `z`
  have hinner : ∀ ω, ∫ z, fvm_D p B G a z ω = G (fvb_toPath T (fvb_stop a (fvb_w B p ω))) := by
    intro ω
    simp only [fvm_D]
    rw [integral_const_mul, (fvm_integral_affine hgi hc _ _).2, hg1, mul_one]
  have hinner' : ∀ ω, ∫ z, ‖fvm_D p B G a z ω‖ =
      ‖G (fvb_toPath T (fvb_stop a (fvb_w B p ω)))‖ := by
    intro ω
    have : (fun z => ‖fvm_D p B G a z ω‖) = fun z =>
        ‖G (fvb_toPath T (fvb_stop a (fvb_w B p ω)))‖ *
          (((1 - a) ^ 3)⁻¹ * gJL p ((z.1 - fvb_tau a (fvb_w B p ω)) / (1 - a) ^ 2,
            (z.2 - (fvb_w B p ω (fvb_tau a (fvb_w B p ω))).2) / (1 - a))) := by
      funext z
      simp only [fvm_D, norm_mul]
      congr 1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gJL_nonneg hp0 hp1 _),
        abs_of_nonneg (by positivity)]
    rw [this, integral_const_mul, (fvm_integral_affine hgi hc _ _).2, hg1, mul_one]
  have hYm := (G.continuous.measurable.comp_aemeasurable (fvm_aemeas_stopw hLC hB hind p ha0 T))
  have hint : Integrable (Function.uncurry (fvm_D p B G a)) (volume.prod P') := by
    rw [integrable_prod_iff' haesm]
    refine ⟨Eventually.of_forall fun ω => ?_, ?_⟩
    · simp only [Function.uncurry_apply_pair, fvm_D]
      exact ((fvm_integral_affine hgi hc _ _).1.const_mul _).const_mul _
    · simp only [Function.uncurry_apply_pair, hinner']
      exact (integrable_const ‖G‖).mono' hYm.norm.aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [norm_norm]; exact G.norm_coe_le_norm _)
  rw [hfun, integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall hinner)

end FV
