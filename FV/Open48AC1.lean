import FV.Transfer48

/-!
# FV result 48, item (2): helpers (component limits)

* `fvp_m_B_zero`: the backwards block path starts at `0`.
* `fvp_m_lint`: `fvt_ConvTo` gives convergence of integrals of bounded continuous `ℝ≥0`-valued
  test functions (via `FiniteMeasure` weak convergence).
* `fvp_m_comp`: **uniform smallness of the small-boundary components on thickenings of an
  `E`-null closed set.** If `F` is closed and `E(F) = 0`, then for every `q > 0` there is a
  thickening `F^δ` (`δ = 1/(m+1)`) and `M₀` such that every component law `fvu_nu p ξ ε₁ M l`
  with `M ≥ M₀` and admissible `l` gives `F^δ` mass `≤ q`. Proof by contradiction: a violating
  sequence is tight (result 37 via `fvu_BlockOsc`, Arzelà–Ascoli `fvu_tight_of_osc`), so has a
  limit `P'` (Prokhorov) with `P'(F) ≥ q`; but by result 46 (`fvt_Stmt46`) some `M' ≤ P'` of
  mass `≥ 1 - q/2` satisfies `M' ≤ C E`, so `P'(F) ≤ q/2 + M'(F) = q/2`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

lemma fvp_m_B_zero (M : ℕ) (Y : Seq) : fvt_B M Y fvu_zero = 0 := by
  have h0 : ((fvt_lin 0 (-1) fvu_zero : Icc (-1 : ℝ) 1) : ℝ) = 0 := by
    simp only [fvt_lin, fvu_zero, ContinuousMap.coe_mk, mul_zero, add_zero]
    exact congrArg Subtype.val (Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩)
  simp only [fvt_B, ContinuousMap.comp_apply, GMS.ZnPath, GMS.LmapC,
    ContinuousMap.coe_mk, rescaledPath, h0, zero_div, interpSum, clamp01, Aint, Dwalk, Cwalk,
    walk]
  simp [GMS.Lmap]

lemma fvp_m_lint {Ω S : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : ℕ → Measure Ω) [∀ j, IsFiniteMeasure (μ j)] (f : ℕ → Ω → S)
    (hf : ∀ j, Measurable (f j)) (P : Measure S) [IsFiniteMeasure P] (h : fvt_ConvTo μ f P)
    (g : S →ᵇ ℝ≥0) :
    Tendsto (fun j => ∫⁻ ω, (g (f j ω) : ℝ≥0∞) ∂(μ j)) atTop (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂P)) := by
  let m : ℕ → FiniteMeasure S := fun j => ⟨(μ j).map (f j), inferInstance⟩
  let P' : FiniteMeasure S := ⟨P, inferInstance⟩
  have hm : Tendsto m atTop (𝓝 P') := by
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    refine (h F).congr fun j => ?_
    show _ = ∫ x, F x ∂((μ j).map (f j))
    rw [integral_map (hf j).aemeasurable F.continuous.aestronglyMeasurable]
  refine ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hm) g).congr fun j => ?_
  show ∫⁻ x, (g x : ℝ≥0∞) ∂((μ j).map (f j)) = _
  exact lintegral_map (f := fun x => (g x : ℝ≥0∞))
    (ENNReal.continuous_coe.comp g.continuous).measurable (hf j)

/-- **Component limits are `≪ E`, uniformly on thickenings** (from results 46 and 37). -/
lemma fvp_m_comp (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {ξ ε₀ ε₁ : ℝ} (h46 : fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁) (hB : fvu_BlockOsc p ξ ε₀ ε₁)
    (E : Measure (fvx_E 1)) (hE : fvt_IsE p hp0 hp1 E) {F : Set (fvx_E 1)} (hF : IsClosed F)
    (hEF : E F = 0) {q : ℝ} (hq : 0 < q) :
    ∃ m M₀ : ℕ, ∀ M l : ℕ, M₀ ≤ M → fve_lOK ξ ε₀ M l →
      fvu_nu p ξ ε₁ M l (Metric.thickening (1 / ((m : ℝ) + 1)) F) ≤ ENNReal.ofReal q := by
  by_contra hcon
  push Not at hcon
  choose Ms ls hMs hls hgt using fun m => hcon m m
  set κ : ℕ → Measure Seq := fun m => (mu p)[|fve_E ξ ε₁ (Ms m) (ls m)] with hκ
  have hne : ∀ m, mu p (fve_E ξ ε₁ (Ms m) (ls m)) ≠ 0 := by
    intro m h0
    have := hgt m
    rw [fvu_nu, cond_eq_zero_of_meas_eq_zero h0, Measure.map_zero] at this
    simp at this
  have hprob : ∀ m, IsProbabilityMeasure (fvu_nu p ξ ε₁ (Ms m) (ls m)) := fun m => by
    have := cond_isProbabilityMeasure (μ := mu p) (hne m)
    rw [fvu_nu]; infer_instance
  let ν : ℕ → ProbabilityMeasure (fvx_E 1) := fun m => ⟨_, hprob m⟩
  have hT0 : fvt_TightAlong κ (fun m => fvt_B (Ms m)) := by
    refine fvu_tight_of_osc κ _ (fun m => fvu_B_meas _) ?_ ?_
    · intro ε hε
      refine ⟨0, 0, fun n _ => ?_⟩
      simp [fvp_m_B_zero]
    · intro ε δ hε hδ
      obtain ⟨η, hη, M₀, hM₀⟩ := hB ε δ hε hδ
      exact ⟨η, hη, M₀, fun n hn => hM₀ _ (hn.trans (hMs n)) _ (hls n)⟩
  have hT : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E 1)) : Measure (fvx_E 1)) | μ ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    obtain ⟨K, hK, hKb⟩ := hT0 ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    show fvu_nu p ξ ε₁ (Ms n) (ls n) Kᶜ ≤ ε
    rw [fvu_nu, Measure.map_apply (fvu_B_meas _) hK.isClosed.measurableSet.compl]
    exact (hKb n).trans (by rw [ENNReal.ofReal_toReal hεt])
  obtain ⟨P', -, ψ, hψ, hconv⟩ :=
    (isCompact_closure_of_isTightMeasureSet hT).isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  obtain ⟨C, hC⟩ := h46 E hE (q / 2) (by linarith)
  have hN : Tendsto (fun j => Ms (ψ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hψ.id_le j).trans (hMs _)) tendsto_id
  have hcv : fvt_ConvTo (fun j => (mu p)[|fve_E ξ ε₁ (Ms (ψ j)) (ls (ψ j))])
      (fun j => fvt_B (Ms (ψ j))) (P' : Measure (fvx_E 1)) := by
    intro G
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) G).congr
      fun j => ?_
    show ∫ x, G x ∂(fvu_nu p ξ ε₁ (Ms (ψ j)) (ls (ψ j))) = _
    rw [fvu_nu, integral_map (fvu_B_meas _).aemeasurable G.continuous.aestronglyMeasurable]
  obtain ⟨M', hM'P, hM'1, hM'C⟩ :=
    hC (fun j => Ms (ψ j)) (fun j => ls (ψ j)) hN (fun j => hls _) P' hcv
  have hup : (P' : Measure (fvx_E 1)) F ≤ ENNReal.ofReal (q / 2) := by
    have h1 := fva_le_eps_add (P' : Measure (fvx_E 1)) M' (q / 2) hM'P hM'1 hF.measurableSet
    have h2 : M' F = 0 := by
      have := Measure.le_iff'.1 hM'C F
      rw [smul_apply, smul_eq_mul, hEF, mul_zero] at this
      exact le_antisymm this bot_le
    rwa [h2, add_zero] at h1
  have hge : ∀ m0 : ℕ, ENNReal.ofReal q ≤
      (P' : Measure (fvx_E 1)) (Metric.cthickening (1 / ((m0 : ℝ) + 1)) F) := by
    intro m0
    set V := Metric.cthickening (1 / ((m0 : ℝ) + 1)) F
    have hev : ∀ᶠ j in atTop, ENNReal.ofReal q ≤ ((ν ∘ ψ) j : Measure (fvx_E 1)) V := by
      filter_upwards [eventually_ge_atTop m0] with j hj
      refine (hgt (ψ j)).le.trans (measure_mono ?_)
      refine (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono ?_ F)
      have : (m0 : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    calc ENNReal.ofReal q ≤ atTop.limsup fun j => ((ν ∘ ψ) j : Measure (fvx_E 1)) V :=
          le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv
          Metric.isClosed_cthickening
  have ht : Tendsto (fun m0 : ℕ =>
      (P' : Measure (fvx_E 1)) (Metric.cthickening (1 / ((m0 : ℝ) + 1)) F)) atTop
      (𝓝 ((P' : Measure (fvx_E 1)) F)) :=
    (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow := ge_of_tendsto ht (Eventually.of_forall hge)
  have hlt : ENNReal.ofReal (q / 2) < ENNReal.ofReal q :=
    (ENNReal.ofReal_lt_ofReal_iff hq).2 (by linarith)
  exact absurd (hlow.trans hup) (not_le.2 hlt)

end FV
