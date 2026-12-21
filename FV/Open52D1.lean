import FV.Open52Defs
import FV.RenewalMax

/-!
# FV §14–15 (`fvf_Core52`): regularity of the cutoff kernel (`fvq_HypGcont`)

`fvqd_gcut_cont`: the map `(a, s, v) ↦ g_a(s, v) = 2 gJL(s,v) Q_{s,v}[max V ≤ a]` (`fvb_gcut`) is
jointly continuous on all of `ℝ³`:
* at `s > 0`: `gJL` is continuous, and `Q_{s,v}[max V ≤ a]` is continuous by dominated
  convergence (`max V` of `Q_{s,v}` is a.s. continuous in `(s,v)`, `fvb_Q_contAt`, and has no atom
  at `a`, `fvb_noAtom`);
* at `s ≤ 0`: `g = 0` there and `0 ≤ g_a(s,v) ≤ 2 gJL(s,v) → 0` uniformly as `s ↓ 0`
  (`fvb_gJL_small`).
Hence bounded and uniformly continuous on every compact box (`fvqd_wReg`, `fvqd_gcont`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

section
variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

lemma fvqd_aemeas_maxV (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) {s : ℝ}
    (hs : 0 < s) (v : ℝ) : AEMeasurable (fun ω => fvb_maxV s (fvb_Q p W s v ω)) P₂ :=
  ((fvb_maxVP_cont hs.le).measurable.comp_aemeasurable (fvb_aemeas_Q hW p s hs.ne' v)).congr
    ((fvb_ae_good hW).mono fun ω hω => fvb_maxVP_Q_path p hω v hs le_rfl)

lemma fvqd_prob_eq_int {M : Ω₂ → ℝ} (hM : AEMeasurable M P₂) (a : ℝ) :
    (P₂ {ω | M ω ≤ a}).toReal = ∫ ω, (Iic a).indicator (1 : ℝ → ℝ) (M ω) ∂P₂ := by
  rw [← integral_map hM (by
      exact (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable),
    integral_indicator_one measurableSet_Iic, measureReal_def,
    Measure.map_apply_of_aemeasurable hM measurableSet_Iic]
  rfl

/-- Sequential continuity of `(a,s,v) ↦ Q_{s,v}[max V ≤ a]` at `s > 0`. -/
lemma fvqd_F_tendsto (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval)
    (hNA : ∀ s > 0, ∀ v b : ℝ, P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0)
    {a s v : ℝ} (hs : 0 < s) {aj sj vj : ℕ → ℝ} (haj : Tendsto aj atTop (𝓝 a))
    (hsj : Tendsto sj atTop (𝓝 s)) (hvj : Tendsto vj atTop (𝓝 v)) :
    Tendsto (fun j => (P₂ {ω | fvb_maxV (sj j) (fvb_Q p W (sj j) (vj j) ω) ≤ aj j}).toReal)
      atTop (𝓝 (P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ a}).toReal) := by
  have hT : 0 < 2 * s := by linarith
  have hev : ∀ᶠ j in atTop, 0 < sj j ∧ sj j ≤ 2 * s := by
    have h1 : ∀ᶠ j in atTop, 0 < sj j := hsj.eventually (lt_mem_nhds hs)
    have h2 : ∀ᶠ j in atTop, sj j < 2 * s := hsj.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with j a1 a2 using ⟨a1, a2.le⟩
  rw [fvqd_prob_eq_int (fvqd_aemeas_maxV hW p hs v)]
  have hcongr : (fun j => ∫ ω, (Iic (aj j)).indicator (1 : ℝ → ℝ)
      (fvb_maxV (sj j) (fvb_Q p W (sj j) (vj j) ω)) ∂P₂) =ᶠ[atTop]
      (fun j => (P₂ {ω | fvb_maxV (sj j) (fvb_Q p W (sj j) (vj j) ω) ≤ aj j}).toReal) := by
    filter_upwards [hev] with j hj
    rw [fvqd_prob_eq_int (fvqd_aemeas_maxV hW p hj.1 (vj j))]
  refine Tendsto.congr' hcongr ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hev] with j hj
    exact ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable
      (fvqd_aemeas_maxV hW p hj.1 (vj j))).aestronglyMeasurable
  · refine Eventually.of_forall fun j => Eventually.of_forall fun ω => ?_
    by_cases h : fvb_maxV (sj j) (fvb_Q p W (sj j) (vj j) ω) ∈ Iic (aj j)
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have hna : ∀ᵐ ω ∂P₂, fvb_maxV s (fvb_Q p W s v ω) ≠ a :=
      (measure_eq_zero_iff_ae_notMem.1 (hNA s hs v a)).mono fun ω h => h
    filter_upwards [fvb_ae_good hW, hna] with ω hω hne
    have hconv : Tendsto (fun j => fvb_maxV (sj j) (fvb_Q p W (sj j) (vj j) ω)) atTop
        (𝓝 (fvb_maxV s (fvb_Q p W s v ω))) := by
      have h1 : Tendsto (fun j => (sj j, vj j)) atTop (𝓝 (s, v)) := hsj.prodMk_nhds hvj
      have h2 := (fvb_Q_contAt p hω (2 * s) hs v).tendsto.comp h1
      have h3 := ((fvb_maxVP_cont hT.le).tendsto _).comp h2
      simp only [Function.comp_def] at h3
      rw [← fvb_maxVP_Q_path (T := 2 * s) p hω v hs (by linarith)]
      refine h3.congr' ?_
      filter_upwards [hev] with j hj
      exact fvb_maxVP_Q_path p hω _ hj.1 hj.2
    set M := fvb_maxV s (fvb_Q p W s v ω)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : ∀ᶠ j in atTop, fvb_maxV (sj j) (fvb_Q p W (sj j) (vj j) ω) - aj j < 0 :=
        (hconv.sub haj).eventually (gt_mem_nhds (by linarith))
      rw [Set.indicator_of_mem (show M ∈ Iic a from hlt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hk] with j hj
      rw [Set.indicator_of_mem (show _ ∈ Iic (aj j) by simp only [mem_Iic]; linarith)]; rfl
    · have hk : ∀ᶠ j in atTop, 0 < fvb_maxV (sj j) (fvb_Q p W (sj j) (vj j) ω) - aj j :=
        (hconv.sub haj).eventually (lt_mem_nhds (by linarith))
      rw [Set.indicator_of_notMem (show M ∉ Iic a by simp only [mem_Iic, not_le]; exact hgt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hk] with j hj
      rw [Set.indicator_of_notMem (show _ ∉ Iic (aj j) by simp only [mem_Iic, not_le]; linarith)]

lemma fvqd_gJL_tendsto (p : unitInterval) {s v : ℝ} (hs : 0 < s) {sj vj : ℕ → ℝ}
    (hsj : Tendsto sj atTop (𝓝 s)) (hvj : Tendsto vj atTop (𝓝 v)) :
    Tendsto (fun j => gJL p (sj j, vj j)) atTop (𝓝 (gJL p (s, v))) := by
  have hev : ∀ᶠ j in atTop, 0 < sj j := hsj.eventually (lt_mem_nhds hs)
  rw [gJL_pos_t hs]
  have hlim : Tendsto (fun j => AJL p * sj j ^ (-2 : ℝ) *
      exp (-(a1JL p + a2JL p * (vj j - cJL p) ^ 2) / sj j)) atTop
      (𝓝 (AJL p * s ^ (-2 : ℝ) * exp (-(a1JL p + a2JL p * (v - cJL p) ^ 2) / s))) := by
    refine (tendsto_const_nhds.mul (hsj.rpow_const (Or.inl hs.ne'))).mul ?_
    refine (Real.continuous_exp.tendsto _).comp ?_
    exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((hvj.sub tendsto_const_nhds).pow 2))).neg).div hsj hs.ne'
  refine hlim.congr' ?_
  filter_upwards [hev] with j hj
  rw [gJL_pos_t hj]

lemma fvqd_prob_le_one (A : Set Ω₂) : (P₂ A).toReal ≤ 1 := by
  have := prob_le_one (μ := P₂) (s := A)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

/-- **Joint continuity of the cutoff kernel** `(a,s,v) ↦ g_a(s,v)` on `ℝ³`. -/
theorem fvqd_gcut_cont {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hNA : ∀ s > 0, ∀ v b : ℝ, P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0) :
    Continuous (fun x : ℝ × ℝ × ℝ => fvb_gcut p P₂ W x.1 (x.2.1, x.2.2)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨a, s, v⟩ := x
  refine tendsto_nhds_iff_seq_tendsto.2 fun xj hxj => ?_
  have haj : Tendsto (fun j => (xj j).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hxj
  have hsj : Tendsto (fun j => (xj j).2.1) atTop (𝓝 s) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hxj
  have hvj : Tendsto (fun j => (xj j).2.2) atTop (𝓝 v) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hxj
  simp only [Function.comp_def]
  rcases lt_or_ge 0 s with hs | hs
  · have hev : ∀ᶠ j in atTop, 0 < (xj j).2.1 := hsj.eventually (lt_mem_nhds hs)
    unfold fvb_gcut
    rw [if_pos hs]
    refine Tendsto.congr' ?_ ((tendsto_const_nhds.mul (fvqd_gJL_tendsto p hs hsj hvj)).mul
      (fvqd_F_tendsto hW p hNA hs haj hsj hvj))
    filter_upwards [hev] with j hj
    simp only [if_pos hj]
  · have h0 : fvb_gcut p P₂ W a (s, v) = 0 := by unfold fvb_gcut; rw [if_neg (not_lt.2 hs)]
    rw [h0]
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨δ0, hδ0, hδ⟩ := fvb_gJL_small hp0 hp1 ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsj δ0 hδ0
    refine ⟨N, fun j hj => ?_⟩
    have hsl : (xj j).2.1 < δ0 := by
      have := hN j hj; rw [Real.dist_eq] at this; linarith [le_abs_self ((xj j).2.1 - s)]
    rw [Real.dist_eq, sub_zero]
    unfold fvb_gcut
    split_ifs with hp
    · have hg := gJL_nonneg hp0 hp1 ((xj j).2.1, (xj j).2.2)
      have hpr := fvqd_prob_le_one (P₂ := P₂)
        {ω | fvb_maxV (xj j).2.1 (fvb_Q p W (xj j).2.1 (xj j).2.2 ω) ≤ (xj j).1}
      have h2 := hδ _ (xj j).2.2 hp hsl
      rw [abs_of_nonneg (by positivity)]
      calc 2 * gJL p ((xj j).2.1, (xj j).2.2) * _ ≤ 2 * gJL p ((xj j).2.1, (xj j).2.2) * 1 := by
            gcongr
        _ < ε := by linarith
    · simpa using hε

/-- Bounded and uniformly continuous on every box. -/
theorem fvqd_wReg {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hNA : ∀ s > 0, ∀ v b : ℝ, P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0)
    (a1 a2 S V : ℝ) : fvf_w_Reg (fvb_gcut p P₂ W) a1 a2 S V := by
  have hc := fvqd_gcut_cont hp0 hp1 hW hNA
  set K : Set (ℝ × ℝ × ℝ) := Icc a1 a2 ×ˢ (Icc 0 S ×ˢ Icc (-V) V)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun a ha s hs v hv => by
      simpa [Real.norm_eq_abs] using hC (a, s, v) ⟨ha, ⟨hs.1.le, hs.2⟩, hv⟩⟩
  · intro ε hε
    obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
    refine ⟨δ, hδ, fun a ha a' ha' s hs s' hs' v hv v' hv' h1 h2 h3 => ?_⟩
    have := hU (a, s, v) ⟨ha, ⟨hs.1.le, hs.2⟩, hv⟩ (a', s', v') ⟨ha', ⟨hs'.1.le, hs'.2⟩, hv'⟩
      (by
        simp only [Prod.dist_eq, Real.dist_eq]
        exact max_lt h1 (max_lt h2 h3))
    simpa [Real.dist_eq] using this

end

/-- **`fvq_HypGcont`** (regularity hypothesis of `fvf_bulk_local_weight`). -/
theorem fvqd_gcont (hBlu : Imported.Blumenthal01Fin4) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) : fvq_HypGcont p P₂ W :=
  fun _ _ _ _ => fvqd_wReg hp0 hp1 hW (fvb_noAtom hBlu hp0 hp1 P₂ W hW hWind) _ _ _ _

end FV
