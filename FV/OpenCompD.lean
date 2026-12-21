import FV.OpenCompD3

/-!
# FV result 48: the component graph property for one window from the reference graph law

`fvz_comp_of_ref`: if the reference joint law (`fvz_RefGraph p δ θ win`, under
`μ(· | X(-⌊θN⌋,-1)` has no burgers`)`) is carried by the graph of the continuum mark, then every
limit `ν` of the joint laws of (block path, block mark in `w_j → win`) under `ℰ_{M_j}^{l_j}` is
carried by the graph of `w ↦ fvt_contMark w win` (the conclusion of `fvp_g_OpenComp` for this
window, without the hypothesis `≪ E`).

Proof (joint version of the proof of result 46, `fvp_d_dom`). Fix `q > 0`; `S = fvt_stop (1-δ)`
does not change the continuum mark in `win` (`b₀ < 1-δ`), so it suffices that `ν ∘ (S × id)⁻¹`
gives the off-graph set mass `≤ q`. For bounded Lipschitz `g ∈ [0,1]`:
`∫ g(S B_N, mark) dμ(·|ℰ) ≤ q + K' ∫ g dρ + ε` for large `j`: the part off the endpoint box is
`≤ q` (34a); on the box, the joint history function, 34b (function form), the box mass
`≥ c δ^{1+μ} μ(J > m)`, the regular variation `μ(J > ⌊θN⌋) ≤ C_θ μ(J > m)`, rare flexible orders
and the reference convergence (`fvz_d_dom`). Then closed sets and inner regularity
(`fvz_d_close`).

**Premises:** `fve_Prem`, `Imported.MeanderEndpointDensity`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- Eventually the windows force the block mark into the history of length `m`. -/
lemma fvz_d_win_ev {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {win : ℝ × ℝ × ℝ}
    (hb : win.2.1 < 1 - δ) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {ws : ℕ → ℝ × ℝ × ℝ}
    (hws : Tendsto ws atTop (𝓝 win)) :
    ∀ᶠ j in atTop, (ws j).2.1 * M j ≤ fve_m δ (M j) := by
  set b' := (win.2.1 + (1 - δ)) / 2 with hb'
  have hc : Continuous fun w : ℝ × ℝ × ℝ => w.2.1 := continuous_fst.comp continuous_snd
  have h1 : ∀ᶠ j in atTop, (ws j).2.1 < b' :=
    ((hc.tendsto win).comp hws).eventually (gt_mem_nhds (by rw [hb']; linarith))
  have h2 : ∀ᶠ j in atTop, 2 / (1 - δ - win.2.1) ≤ (M j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hM).eventually (eventually_ge_atTop _)
  filter_upwards [h1, h2] with j hj1 hj2
  have hm := (fve_B_m_facts hδ0 hδ1 (M j)).2.2.1
  have hN0 : (0 : ℝ) ≤ M j := Nat.cast_nonneg _
  have hgap : 0 < 1 - δ - win.2.1 := by linarith
  have h3 : 2 ≤ (1 - δ - win.2.1) * M j := by
    rw [div_le_iff₀ hgap] at hj2; linarith
  have h4 : (ws j).2.1 * M j ≤ b' * M j := mul_le_mul_of_nonneg_right hj1.le hN0
  rw [hb'] at h4
  nlinarith

/-- **The component graph property for one window, from the reference graph law.** -/
theorem fvz_comp_of_ref (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {δ θ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hθ0 : 0 < θ) (hθδ : θ ≤ 1 - δ)
    {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) (hb : win.2.1 < 1 - δ)
    (hR : fvz_RefGraph p δ θ win) :
    ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ →
    ∀ (M l : ℕ → ℕ) (ws : ℕ → ℝ × ℝ × ℝ), Tendsto M atTop atTop →
      (∀ j, fve_lOK (fvp_g_xi p) ε₀ (M j) (l j)) → Tendsto ws atTop (𝓝 win) →
      ∀ ν : ProbabilityMeasure (fvx_E 1 × (ℝ × ℝ × ℝ)),
        fvt_ConvTo (fun j => (mu p)[|fve_E (fvp_g_xi p) ε₁ (M j) (l j)])
          (fun j => fvp_g_obs (M j) (ws j)) (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) →
        (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) {z | z.2 ≠ fvt_contMark z.1 win} = 0 := by
  intro ε₀ ε₁ hε₀ hε₁ M l ws hM hl hws ν hconv
  obtain ⟨ρ, hρ1, hρ0, hρc⟩ := hR
  have hμh : 1 / 2 < GMS.coneMu p := fvd_W_coneMu_gt_half hp0 hp1
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  set nu : ℝ := (1 - GMS.coneMu p + 1 / 2) / 2 with hνdef
  have hξe : fvp_g_xi p = (2 * nu + 1) / 2 := rfl
  set ξ := fvp_g_xi p with hξ
  have hν1 : 1 - GMS.coneMu p < nu := by rw [hνdef]; linarith
  have hν2 : nu < 1 / 2 := by rw [hνdef]; linarith
  have hpar : fve_Params p nu ξ ε₀ ε₁ :=
    ⟨hp0, hp1, hν1, hν2, by rw [hξe]; linarith, by rw [hξe]; linarith, hε₀, hε₁⟩
  obtain ⟨Cc⟩ := hP.SC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨ψ₀, hψ⟩ := GMS.FK2.I_reg_var_repr (P' := Cc.P) hP.Shi hP.Shi2 hP.Sup hP.MU hP.MC
    hP.ML Cc.B Cc.hB Cc.hind p hp0 hp1
  obtain ⟨Mhat, hMh⟩ := GMS.PS.exists_meanderLaw hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC
    hP.ML (P' := Cc.P) Cc.B Cc.hB Cc.hind p hp0 hp1
  obtain ⟨-, ⟨cl, hcl0, hcl⟩⟩ := hMED p hp0 hp1 Mhat hMh
  obtain ⟨cJ, hcJ, hJ⟩ := fve_B_Jn_lower hP hp0 hp1
  have hF := fve_fewF hP hpar
  obtain ⟨Cθ, hCθ, hRV⟩ := fvz_d_rv hP hp0 hp1 (by linarith : δ < 1) hθ0 hθδ
  have hwin := fvz_d_win_ev hδ0 (by linarith) hb hM hws
  -- the stopping map and the off-graph set
  set T : fvx_E 1 × (ℝ × ℝ × ℝ) → fvx_E 1 × (ℝ × ℝ × ℝ) := fun z => (fvt_stop (1 - δ) z.1, z.2)
    with hT_def
  have hTc : Continuous T := ((fvt_stop_continuous _).comp continuous_fst).prodMk continuous_snd
  set A : Set (fvx_E 1 × (ℝ × ℝ × ℝ)) := {z | z.2 ≠ fvt_contMark z.1 win} with hA_def
  have hAm : MeasurableSet A :=
    (measurableSet_eq_fun measurable_snd ((fvp_g_contMark_meas hw).comp measurable_fst)).compl
  have hTA : T ⁻¹' A = A := by
    ext z
    simp only [hA_def, hT_def, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [fvz_d_contMark_stop hb.le (by linarith) z.1]
  -- the bound for each `q`
  have hq_bound : ∀ q : ℝ, 0 < q →
      (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) A ≤ ENNReal.ofReal q := by
    intro q hq
    obtain ⟨C0, hC0, h34a⟩ := fve_result34a hP hMED hpar hψ q hq
    set C := max C0 4 with hC_def
    have hC4 : 4 ≤ C := le_max_right _ _
    obtain ⟨K, hK, h34b⟩ := fve_result34b hP hpar hψ C (by linarith)
    have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
    set K' := K * Cθ / (cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4 * δ ^ (1 + GMS.coneMu p))
      with hK'_def
    have hK'0 : 0 ≤ K' := by
      have : 0 < cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4 * δ ^ (1 + GMS.coneMu p) := by
        positivity
      have : 0 ≤ K * Cθ := mul_nonneg (by linarith) hCθ
      positivity
    obtain ⟨n34a, h34a'⟩ := h34a δ hδ0 hδ1
    have hg_bound : ∀ g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0, (∃ L : ℝ≥0, LipschitzWith L g) →
        (∀ z, g z ≤ 1) →
        ∫⁻ z, (g (T z) : ℝ≥0∞) ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) ≤
          ENNReal.ofReal q + ENNReal.ofReal K' * ∫⁻ z, (g z : ℝ≥0∞) ∂ρ := by
      intro g ⟨Lg, hg⟩ hg1
      set IR := ∫ z, (g z : ℝ) ∂ρ with hIR_def
      have hIR0 : 0 ≤ IR := integral_nonneg fun z => NNReal.coe_nonneg _
      have href := hρc M ws hM hws (fvz_d_toR g)
      simp only [fvz_d_toR_apply] at href
      set gT : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0 := g.compContinuous ⟨T, hTc⟩ with hgT_def
      have hlim := hconv (fvz_d_toR gT)
      have key : ∀ ε : ℝ, 0 < ε →
          ∫ z, (gT z : ℝ) ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) ≤ q + K' * IR + ε := by
        intro ε hε
        have hdom := fvz_d_dom hp0 hν2 hF hcJ hJ hMh hcl hcl0 hC4 hK hCθ hδ0 hδ1 hθ0 hθδ
          (by
            obtain ⟨n₀, h⟩ := h34b δ hδ0 hδ1
            exact ⟨n₀, fun n hn l hl hodd A hA => (h n hn l hl hodd A hA).1⟩)
          hRV hM hwin g hg hg1 hIR0 href hε
        refine le_of_tendsto hlim ?_
        filter_upwards [hdom, hM.eventually (eventually_ge_atTop n34a)] with j hj hjN
        have h1 := h34a' (M j) hjN (l j) (hl j)
        have h2 : (mu p (fve_E ξ ε₁ (M j) (l j) ∩ fve_Box nu C0 δ (M j))).toReal ≤
            (mu p (fve_E ξ ε₁ (M j) (l j) ∩ fve_Box nu C δ (M j))).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.inter_subset_inter_right _
            (fvp_d_Box_mono (by linarith) (le_max_left _ _))))
        have hb' := fvz_d_cond_bound (p := p) (fvp_d_Box_meas nu C δ (M j))
          (f := fun X => gT (fvp_g_obs (M j) (ws j) X))
          (gT.continuous.measurable.comp (fvp_g_obs_meas _ _)) (fun X => hg1 _) hq.le
          (by positivity : 0 ≤ K' * IR + ε) (hj (l j) (hl j)) (h1.trans h2)
        calc ∫ X, fvz_d_toR gT (fvp_g_obs (M j) (ws j) X) ∂((mu p)[|fve_E ξ ε₁ (M j) (l j)])
            = ∫ X, (gT (fvp_g_obs (M j) (ws j) X) : ℝ) ∂((mu p)[|fve_E ξ ε₁ (M j) (l j)]) := rfl
          _ ≤ q + (K' * IR + ε) := hb'
          _ = q + K' * IR + ε := by ring
      have hreal : ∫ z, (gT z : ℝ) ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) ≤ q + K' * IR :=
        le_of_forall_pos_le_add key
      have eν : ∫⁻ z, (g (T z) : ℝ≥0∞) ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) =
          ENNReal.ofReal (∫ z, (gT z : ℝ) ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ)))) := by
        rw [← toReal_lintegral_coe_eq_integral,
          ENNReal.ofReal_toReal (lintegral_lt_top_of_nnreal _ gT).ne]
        rfl
      have eρ : ∫⁻ z, (g z : ℝ≥0∞) ∂ρ = ENNReal.ofReal IR := by
        rw [hIR_def, ← toReal_lintegral_coe_eq_integral,
          ENNReal.ofReal_toReal (lintegral_lt_top_of_nnreal _ g).ne]
      rw [eν, eρ, ← ENNReal.ofReal_mul hK'0, ← ENNReal.ofReal_add hq.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    exact fvz_d_close _ ρ T hTc.measurable hg_bound ENNReal.ofReal_ne_top hAm hTA hρ0
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  exact (hq_bound ε (by exact_mod_cast hε)).trans (by rw [ENNReal.ofReal_coe_nnreal])

end FV
