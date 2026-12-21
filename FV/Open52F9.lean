import FV.Open52F8
import FV.Cones

/-!
# FV §15 (`fvf_Core52`), part F9: (C-IV-d) almost-sure regularity and the choice of parameters

* `fvqf_ae_Rg`: if `E.map fvf_Φ` is a duration-two correlated quadrant excursion law satisfying
  the hypotheses of Proposition 13 (`fvg_Hyp13`), then `E`-a.e. path is regular (`fvqf_Rg`,
  i.e. `fvg_Reg` of §16 for `fvf_Φ w`, with the window coordinates as deterministic times).
* `fvqf_params`: for a probability measure `PW` carried by regular paths, the window (stage 1),
  the geometric cutoffs `R, bl` (stage 2) and, for every `α₁ > 0`, a barrier level `α < α₁`
  (stage 3) can be chosen in this order with each failure probability `< q/4`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- **Almost-sure regularity** (Corollary 8, Lemmas 7, 9, 10, Proposition 13 via `fvg_reg_ae`). -/
theorem fvqf_ae_Rg (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {E : Measure (fvx_E 1)} [IsProbabilityMeasure E]
    (hE2 : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (E.map fvf_Φ))
    (h13 : fvg_Hyp13 p (E.map fvf_Φ)) : ∀ᵐ w ∂E, fvqf_Rg w := by
  have : IsProbabilityMeasure (E.map fvf_Φ) :=
    (Measure.isProbabilityMeasure_map_iff fvf_Φ_continuous.measurable.aemeasurable).2 inferInstance
  have hNF := fvg_hNF hWil CTE Blu hCK hWKP hSupp hp0 hp1 hE2 h13
  have h := fvg_reg_ae hSM hSupp hWil CTE Blu hWK hRS hp0 hp1 hE2 hNF fvqf_D_countable
    countable_empty (fun ar har => absurd har (notMem_empty _))
  exact ae_of_ae_map fvf_Φ_continuous.measurable.aemeasurable h

lemma fvqf_graph_meas (k : ℕ) :
    Measurable fun w : fvx_E 1 => (w, fvt_contMark w (fvqf_win k)) :=
  measurable_id.prodMk (fvp_g_contMark_meas (fvqf_win_ok k))

/-- **The choice of the window, the cutoffs and the barrier level.** -/
theorem fvqf_params (PW : Measure (fvx_E 1)) [IsProbabilityMeasure PW]
    (hreg : ∀ᵐ w ∂PW, fvqf_Rg w) {β η t q : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) (hη : 0 < η)
    (ht : 1 / 2 < t) (ht1 : t < 1) (hq : 0 < q) :
    ∃ k₀ m₀ : ℕ,
      PW {w | ¬ fvqf_St1 (fvqf_Sθ β η) (w, fvt_contMark w (fvqf_win k₀))} <
        ENNReal.ofReal (q / 4) ∧
      PW {w | ¬ fvqf_St2 t ((m₀ : ℝ) + 2) ((m₀ : ℝ) + 2)⁻¹ (w, fvt_contMark w (fvqf_win k₀))} <
        ENNReal.ofReal (q / 4) ∧
      ∀ α₁ : ℝ, 0 < α₁ → ∃ α : ℝ, 0 < α ∧ α < α₁ ∧ 2 * Real.sqrt α < ((m₀ : ℝ) + 2)⁻¹ ∧
        PW {w | fvqf_St2 t ((m₀ : ℝ) + 2) ((m₀ : ℝ) + 2)⁻¹ (w, fvt_contMark w (fvqf_win k₀)) ∧
          ¬ fvqf_St3 t (((m₀ : ℝ) + 2)⁻¹ / 2) α (w, fvt_contMark w (fvqf_win k₀))} <
          ENNReal.ofReal (q / 4) := by
  have hq4 : (0 : ℝ≥0∞) < ENNReal.ofReal (q / 4) := ENNReal.ofReal_pos.2 (by linarith)
  -- stage 1
  have h1 := fvqf_tendsto_compl PW (A := fun k => {w | fvqf_St1 (fvqf_Sθ β η)
      (w, fvt_contMark w (fvqf_win k))})
    (fun k => fvqf_graph_meas k (fvqf_meas_St1 _))
    (by filter_upwards [hreg] with w hw using fvqf_st1_ev hw hβ hβ4 hη)
  obtain ⟨k₀, hk₀⟩ := (h1.eventually (gt_mem_nhds hq4)).exists
  -- stage 2
  have h2 := fvqf_tendsto_compl PW (A := fun m : ℕ => {w | fvqf_St2 t ((m : ℝ) + 2)
      ((m : ℝ) + 2)⁻¹ (w, fvt_contMark w (fvqf_win k₀))})
    (fun m => fvqf_graph_meas k₀ (fvqf_meas_St2 _ _ _))
    (by filter_upwards [hreg] with w hw using fvqf_st2_ev (fvqf_reg_mark hw k₀).2.2.2.1 ht ht1)
  obtain ⟨m₀, hm₀⟩ := (h2.eventually (gt_mem_nhds hq4)).exists
  refine ⟨k₀, m₀, hk₀, hm₀, fun α₁ hα₁ => ?_⟩
  -- stage 3
  set R : ℝ := (m₀ : ℝ) + 2
  have hR0 : 0 < R := by positivity
  set bl : ℝ := R⁻¹
  have hb : 0 < bl / 2 := by positivity
  set αs : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hαs : Tendsto αs atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h3 := fvqf_tendsto_compl PW (A := fun j => {w | fvqf_St2 t R bl
      (w, fvt_contMark w (fvqf_win k₀)) → fvqf_St3 t (bl / 2) (αs j)
        (w, fvt_contMark w (fvqf_win k₀))})
    (fun j => by
      have e : {w | fvqf_St2 t R bl (w, fvt_contMark w (fvqf_win k₀)) → fvqf_St3 t (bl / 2) (αs j)
          (w, fvt_contMark w (fvqf_win k₀))} =
          {w | fvqf_St2 t R bl (w, fvt_contMark w (fvqf_win k₀))}ᶜ ∪
            {w | fvqf_St3 t (bl / 2) (αs j) (w, fvt_contMark w (fvqf_win k₀))} := by
        ext w; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
      rw [e]
      exact (fvqf_graph_meas k₀ (fvqf_meas_St2 _ _ _)).compl.union
        (fvqf_graph_meas k₀ (fvqf_meas_St3 ht _ _)))
    (by
      filter_upwards [hreg] with w hw
      filter_upwards [fvqf_st3_ev (fvqf_reg_mark hw k₀).2.2.2.1 ht ht1 hb hαs] with j hj
      exact fun _ => hj)
  have hsq : Tendsto (fun j => 2 * Real.sqrt (αs j)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hαs
    rw [Real.sqrt_zero] at this
    simpa using this.const_mul 2
  obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := ((hαs.eventually (gt_mem_nhds hα₁)).and
    (hsq.eventually (gt_mem_nhds (inv_pos.2 hR0)))).and (h3.eventually (gt_mem_nhds hq4))
    |>.exists
  refine ⟨αs j, by positivity, hj1, hj2, lt_of_le_of_lt (measure_mono fun w hw => ?_) hj3⟩
  simp only [mem_setOf_eq, mem_compl_iff] at hw ⊢
  exact fun h => hw.2 (h hw.1)

end FV
