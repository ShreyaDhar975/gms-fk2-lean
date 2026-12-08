import FV.RenewalMax

/-!
# Coupling-free versions of `fvb_Q_noHit` and `fvb_Q_stop_conv` (RecordLLT.lean)

Same proofs, with the auxiliary four Brownian motions given directly instead of through a
Skorokhod coupling `GMS.Coupling p`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

section QStop
variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

/-- **The 3D bridge radius does not vanish before time `s`** (derived from the prefix premise). -/
lemma fvm_Q_noHit (hFP : Imported.FirstPassageBridgePrefix) {p : unitInterval} {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hW : ∀ i, IsBrownianReal (W i) P₂) (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {s : ℝ} (hs : 0 < s) (v : ℝ) {u0 : ℝ} (hu00 : 0 < u0) (hu0 : u0 < s) :
    P₂ {ω | ∃ u ∈ Icc 0 u0, 1 ≤ (fvb_Q p W s v ω u).1} = 0 := by
  set H := {ω | ∃ u ∈ Icc 0 u0, 1 ≤ (fvb_Q p W s v ω u).1} with hH
  set K := AJL p / (s - u0) ^ 2 with hK
  have hg := fvb_gJL_pos hp0 hp1 hs v
  have key : ∀ a, 0 < a → a < 1 → gJL p (s, v) * (P₂ H).toReal ≤ K * (1 - a) := by
    intro a ha0 ha1
    set E := fvb_E u0 a u0
    have hEm : MeasurableSet E := (fvb_isClosed_E _ _ _).measurableSet
    let G : fvb_Path u0 → ℝ := E.indicator 1
    have hGm : Measurable G := measurable_one.indicator hEm
    have hFPa := hFP p hp0 hp1 P' B hB hind P₂ W hW hWind s v a u0 hs ha0 ha1 hu00 G hGm
      ⟨1, fun x => by
        simp only [G, Set.indicator]; split_ifs <;> norm_num⟩
    -- LHS lower bound
    have hfm := fvb_aemeas_stopQ hW p u0 hs v a
    have hnull : NullMeasurableSet ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E)
        P₂ := hfm.nullMeasurable hEm
    have hL : ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ =
        (P₂ ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E)).toReal := by
      have : (fun ω => G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω)))) =
          ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E).indicator 1 := by
        funext ω; simp only [G, Set.indicator, Set.mem_preimage, Pi.one_apply]
      rw [this, integral_indicator₀ hnull, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def]
    have hsub : H ≤ᵐ[P₂] ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E) := by
      filter_upwards [fvb_ae_good hW] with ω hω
      rintro ⟨u, hu, h1⟩
      have hc := fvb_Q_cont p hω hs.ne' v
      have hau : a ≤ (fvb_Q p W s v ω u).1 := by linarith
      have hτu := fvb_tau_le hu.1 hau
      have hτ0 := fvb_tau_nonneg a (fvb_Q p W s v ω)
      show fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω)) ∈ E
      refine ⟨⟨fvb_tau a (fvb_Q p W s v ω), hτ0, hτu.trans hu.2⟩, hτu.trans hu.2, ?_⟩
      rw [fvb_toPath_apply (fvb_stop_Q_cont p hω hs v a)]
      simp only [fvb_stop, min_self]
      exact fvb_tau_mem hc hu.1 hau
    have hLb : (P₂ H).toReal ≤ ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ := by
      rw [hL]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    -- RHS upper bound
    have hR : ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_w B p ω))) *
        (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w B p ω)) / (1 - a) ^ 2,
          (v - (fvb_w B p ω (fvb_tau a (fvb_w B p ω))).2) / (1 - a))) ∂P' ≤
        K * (1 - a) := by
      have h1a : 0 < 1 - a := by linarith
      have hbd : ∀ ω, G (fvb_toPath u0 (fvb_stop a (fvb_w B p ω))) *
          (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w B p ω)) / (1 - a) ^ 2,
            (v - (fvb_w B p ω (fvb_tau a (fvb_w B p ω))).2) / (1 - a))) ≤ K * (1 - a) := by
        intro ω
        set f := fvb_w B p ω
        by_cases hE : fvb_toPath u0 (fvb_stop a f) ∈ E
        · have hτ : fvb_tau a f ≤ u0 := by
            obtain ⟨t, ht, hat⟩ := hE
            by_cases hc : Continuous (fvb_stop a f)
            · rw [fvb_toPath_apply hc] at hat
              simp only [fvb_stop] at hat
              have h0 : 0 ≤ min (t : ℝ) (fvb_tau a f) := le_min t.2.1 (fvb_tau_nonneg a f)
              exact (fvb_tau_le h0 hat).trans ((min_le_left _ _).trans ht)
            · simp only [fvb_toPath, hc, dif_neg, not_false_eq_true] at hat
              simp at hat; linarith
          simp only [G, Set.indicator_of_mem hE, Pi.one_apply, one_mul]
          have := fvb_weight_le hp0 hp1 ha0 ha1 hu0 hτ ((v - (f (fvb_tau a f)).2) / (1 - a))
          calc _ ≤ AJL p * (1 - a) / (s - u0) ^ 2 := this
            _ = K * (1 - a) := by rw [hK]; ring
        · simp only [G, Set.indicator_of_notMem hE, zero_mul]
          have := A_pos hp0 hp1
          have : 0 < s - u0 := by linarith
          rw [hK]; positivity
      have hnn : ∀ ω, 0 ≤ G (fvb_toPath u0 (fvb_stop a (fvb_w B p ω))) *
          (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w B p ω)) / (1 - a) ^ 2,
            (v - (fvb_w B p ω (fvb_tau a (fvb_w B p ω))).2) / (1 - a))) := by
        intro ω
        refine mul_nonneg ?_ (mul_nonneg (by positivity) (gJL_nonneg hp0 hp1 _))
        simp only [G, Set.indicator]; split_ifs <;> norm_num
      calc _ ≤ ∫ _, K * (1 - a) ∂P' :=
            integral_mono_of_nonneg (Eventually.of_forall hnn) (integrable_const _)
              (Eventually.of_forall hbd)
        _ = K * (1 - a) := by simp
    calc gJL p (s, v) * (P₂ H).toReal
        ≤ gJL p (s, v) * ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ := by
          gcongr
      _ ≤ K * (1 - a) := by rw [hFPa]; exact hR
  have hlim : Tendsto (fun a : ℝ => K * (1 - a)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => K * (1 - a)) (𝓝 1) (𝓝 (K * (1 - 1))) := by
      exact (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  have hle : gJL p (s, v) * (P₂ H).toReal ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact key a ha.1 ha.2
  have h0 : (P₂ H).toReal = 0 := le_antisymm (by
    by_contra hc; push_neg at hc; have := mul_pos hg hc; linarith) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)

theorem fvm_Q_stop_conv (hFP : Imported.FirstPassageBridgePrefix) {p : unitInterval} {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hW : ∀ i, IsBrownianReal (W i) P₂) (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {s : ℝ} (hs : 0 < s) (v : ℝ) {T : ℝ} (hT : 0 < T) (F : fvb_Path T →ᵇ ℝ) :
    Tendsto (fun a => ∫ ω, F (fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) ∂P₂) (𝓝[<] 1)
      (𝓝 (∫ ω, F (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂)) := by
  have hnh : ∀ᵐ ω ∂P₂, ∀ n : ℕ,
      ω ∉ {ω | ∃ u ∈ Icc 0 (s - s / (n + 2)), 1 ≤ (fvb_Q p W s v ω u).1} := by
    refine ae_all_iff.2 fun n => ?_
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : s / (n + 2) < s := div_lt_self hs (by linarith)
    have h2 : 0 < s / (n + 2) := div_pos hs hn
    exact measure_eq_zero_iff_ae_notMem.1
      (fvm_Q_noHit hFP P' B hB hind hp0 hp1 hW hWind hs v (by linarith) (by linarith))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun a =>
      (F.continuous.measurable.comp_aemeasurable (fvb_aemeas_stopQ hW p T hs v a)).aestronglyMeasurable
  · exact Eventually.of_forall fun a => Eventually.of_forall fun ω => F.norm_coe_le_norm _
  · filter_upwards [fvb_ae_good hW, hnh] with ω hω hn
    have hU : ∀ u, 0 ≤ u → u < s → (fvb_Q p W s v ω u).1 < 1 := by
      intro u hu0 hus
      obtain ⟨n, hn'⟩ := exists_nat_gt (s / (s - u))
      have hsu : 0 < s - u := by linarith
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      have : u ≤ s - s / (n + 2) := by
        have : s / (n + 2) ≤ s - u := by
          rw [div_le_iff₀ hn2]
          rw [div_lt_iff₀ hsu] at hn'
          nlinarith
        linarith
      by_contra hcon; push_neg at hcon
      exact hn n ⟨u, ⟨hu0, this⟩, hcon⟩
    have hτ := fvb_tau_Q_tendsto p hω hs v hU
    set f := fvb_Q p W s v ω
    have hc : Continuous f := fvb_Q_cont p hω hs.ne' v
    let Φ : C(ℝ × Icc (0:ℝ) T, ℝ × ℝ) :=
      ⟨fun x => f (min (x.2 : ℝ) x.1), hc.comp (by fun_prop)⟩
    have hΦ : ∀ a, Φ.curry (fvb_tau a f) = fvb_toPath T (fvb_stop a f) := by
      intro a; ext t <;>
      · rw [fvb_toPath_apply (fvb_stop_Q_cont p hω hs v a)]; rfl
    have hΦs : Φ.curry s = fvb_toPath T f := by
      ext t <;>
      · rw [fvb_toPath_apply hc]
        simp only [Φ, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
        have e := fvb_Q_cl p W hs.le v ω (t : ℝ)
        rw [fvb_cl, max_eq_right (le_min t.2.1 hs.le)] at e
        exact congrArg _ e
    have h2 := (Φ.curry.continuous.tendsto s).comp hτ
    rw [hΦs] at h2
    have h3 : Tendsto (fun a => fvb_toPath T (fvb_stop a f)) (𝓝[<] 1) (𝓝 (fvb_toPath T f)) := by
      refine h2.congr fun a => ?_
      simp only [Function.comp_apply, hΦ]
    exact (F.continuous.tendsto _).comp h3

end QStop

end FV
