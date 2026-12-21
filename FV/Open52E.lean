import FV.Open52E5

/-!
# FV §15: the bulk integrated bridge estimate `fvf_Core52` from the regularization hypothesis

Source: `source/finite_volume_proof_reviewed.tex` l.5262–5456.

**Theorem `fvqe_core52`.** Under the premises `fve_Prem`, `Imported.FirstPassageBridgePrefix`,
`Imported.Blumenthal01Fin4`, `Imported.WedgeKernelCK`, `Imported.WedgeKernelPolar` and the
regularization-probability hypothesis `fvqe_HypReg` (`FV/Open52EDefs.lean`, part C-IV/F),
`fvf_Core52 p hp0 hp1` holds.

Proof. Fix a test `(a, c, τ, F, g)` and `δ > 0`; put `q = δ/(4(C_Ξ+1))`, `ε = δ/4`,
`ε' = ε/(2(C_g+1))`. Translation continuity `fvqa_KDShift` (on `tsupport g`) gives `η_K`; the
hypothesis `fvqe_HypReg` with `η = η_K/2` gives the parameters, and `α` is chosen so small that
the barrier shift `√λ σ_h(2√α, 0)` has norm `< η_K/2` for `λ` in the (compact) parameter set.
Then:
* on the regular event, `fvqc_decomp` (with `fvqe_Xi_eq`) reduces `E_ℚ[Ξ; Reg]` to cell
  estimates, which hold eventually by `fvqe_cell_ev` (compactness + `fvqb_CAT`), using the strict
  limiting estimate `|Λ(Φ_θ)| ≤ ε' C_g Λ(1) < ε Λ(1)` (`fvqe_lam_bound`, `fvqd_pos`);
* off the regular event, `|E_ℚ[Ξ; Regᶜ]| ≤ C_Ξ q`.
So eventually `|E_ℚ[Ξ]| ≤ ε + C_Ξ q < δ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace FV

open GMS GMS.FK2 Sheffield Sheffield.Proved

set_option maxHeartbeats 2000000 in
/-- **The bulk integrated bridge estimate** from the regularization hypothesis. -/
theorem fvqe_core52 (hP : fve_Prem) (hFP : Imported.FirstPassageBridgePrefix)
    (hBlu : Imported.Blumenthal01Fin4) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hreg : fvqe_HypReg p hp0 hp1) : fvf_Core52 p hp0 hp1 := by
  intro ψ hψ νl hνl a c ha hc j τ hτ haτ hτc F g hg hgc hgs
  have hac : (a : ℝ) < c := haτ.trans_le ((hτ.monotone (Fin.zero_le _)).trans_lt hτc).le
  -- Brownian objects
  obtain ⟨Ω, _, P, hPr, Z, hZ⟩ := hP.CBE p hp0 hp1
  obtain ⟨-, B, hB, hind, -⟩ := id hZ
  have hCAT := fvqb_CAT hP.SC hP.LC hP.HJ hP.Doney hFP hBlu hP hp0 hp1 (fvqd_nullMin p)
    (fvqd_nullCross p) (fvqd_nullHitVal hp0 hp1) (fvqd_nullLocMin p) hZ hB hind
    (fvqd_gcont hBlu hp0 hp1 P B hB hind)
  have hpos := fvqd_pos hP.Sup hBlu hp0 hp1 P Z hZ P B hB hind
  -- bounds
  obtain ⟨Cg', hCg'⟩ := hg.bounded_above_of_compact_support hgc
  set Cg := max Cg' 0 with hCgdef
  have hCg : ∀ xy, |g xy| ≤ Cg := fun xy => (Real.norm_eq_abs _ ▸ hCg' xy).trans (le_max_left _ _)
  have hCg0 : 0 ≤ Cg := le_max_right _ _
  set CΞ := 2 * ‖F‖ * Cg with hCΞ
  have hCΞ0 : 0 ≤ CΞ := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set q := δ / (4 * (CΞ + 1)) with hq
  have hq0 : 0 < q := by positivity
  set ε := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  set ε' := ε / (2 * (Cg + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'Cg : ε' * Cg < ε := by
    rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  -- translation continuity on `tsupport g`
  obtain ⟨ηK, hηK, hηKw⟩ := fvqa_KDShift hCK p hp0 hp1 j τ a c hτ haτ hτc F
    F.continuous.measurable ⟨‖F‖, fun u => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _⟩
    (tsupport g) hgc hgs ε' hε'0
  -- parameters
  obtain ⟨win, t, R, b, ν', bl, lmin, K₀, Sθ, hwin, ht1, ht2, hR, hb, hb1, hbl, hν1, hν2, hK₀,
    hK₀D, hSθ, hl, hSθp, hα⟩ := hreg ψ hψ νl hνl a c ha hac hc q hq0 (ηK / 2) (by positivity)
  obtain ⟨Lm, hLm⟩ := (hSθ.image (continuous_fst.comp continuous_snd :
    Continuous fun θ : fvqc_Θ => θ.2.1)).isBounded.bddAbove
  set L := max Lm 0 with hL
  have hLθ : ∀ θ ∈ Sθ, θ.2.1 ≤ L := fun θ hθ => (hLm ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)
  set α₁ := (ηK / (4 * (Real.sqrt L + 1))) ^ 2 with hα₁
  obtain ⟨α, hα0, hαα₁, hK₀α, hαR, hregev⟩ := hα α₁ (by positivity)
  have hsα : Real.sqrt α < ηK / (4 * (Real.sqrt L + 1)) := by
    rw [show ηK / (4 * (Real.sqrt L + 1)) = Real.sqrt α₁ from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_lt_sqrt hα0.le hαα₁
  -- the test functional and the strict limiting estimate
  set Φ := fvqe_Phi hp0 hp1 τ a c F g t lmin with hΦ
  have hlim : ∀ θ ∈ Sθ, ∀ z ∈ K₀, ∀ y ∈ Icc bl bl⁻¹,
      |fvq_Lam P Z (fvb_gcut p P B) t R b α z y (fun f => Φ θ (fvq_win (1 - t) f))| <
        ε * fvq_Lam P Z (fvb_gcut p P B) t R b α z y (fun _ => 1) := by
    intro θ hθ z hz y hy
    obtain ⟨hw, hlam, h1, h2⟩ := hSθp θ hθ
    have hyb : y ≤ b⁻¹ := hy.2.trans ((inv_le_inv₀ (hb.trans hbl) hb).2 hbl.le)
    have hL0 := hpos t R b α ht1 ht2 hR hb hb1 hα0 hαR z y (hK₀α z hz) (hK₀D hz).2
      (hbl.le.trans hy.1) hyb
    have hη : ∀ xy ∈ tsupport g,
        |fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c
            (fun u => F fun i => (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0)) + u i)
            (xy.1 - (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0)))
            (xy.2 - (θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0))) -
          fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F xy.1 xy.2| ≤ ε' := by
      intro xy hxy
      refine (hηKw _ ?_ xy hxy).le
      have hsig : ‖fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0)‖ = 2 * Real.sqrt α := by
        cases θ.2.2.2 <;> simp [fvqc_sig, Prod.norm_def, abs_of_nonneg (Real.sqrt_nonneg α)]
      have hsl : Real.sqrt θ.2.1 ≤ Real.sqrt L := Real.sqrt_le_sqrt (hLθ θ hθ)
      calc ‖θ.1 + Real.sqrt θ.2.1 • fvqc_sig θ.2.2.2 (2 * Real.sqrt α, 0)‖
          ≤ ‖θ.1‖ + Real.sqrt θ.2.1 * (2 * Real.sqrt α) := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, hsig, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ ηK / 2 + Real.sqrt L * (2 * (ηK / (4 * (Real.sqrt L + 1)))) := by
            gcongr
        _ < ηK / 2 + ηK / 2 := by
            have hsL := Real.sqrt_nonneg L
            have : Real.sqrt L * (2 * (ηK / (4 * (Real.sqrt L + 1)))) =
                ηK / 2 * (Real.sqrt L / (Real.sqrt L + 1)) := by field_simp; ring
            rw [this]
            have : Real.sqrt L / (Real.sqrt L + 1) < 1 := by
              rw [div_lt_one (by positivity)]; linarith
            nlinarith
        _ = ηK := by ring
    have hbd := fvqe_lam_bound hp0 hp1 hCK hWKP hZ (G := fvb_gcut p P B) (R := R) (y := y)
      (fvqd_gcut_nonneg hp0 hp1 P B) (fvqd_gcut_le hp0 hp1 P B) ht1 ht2 hα0 hb hyb
      (fvqd_gcont hBlu hp0 hp1 P B hB hind α b hα0 hb) (fun a s v hs hav => fvf_w_gcut_van hB p hs hav)
      hτ haτ hτc F hg hgs hCg hl hlam h1 h2 hε'0.le hη z
    calc _ ≤ ε' * Cg * fvq_Lam P Z (fvb_gcut p P B) t R b α z y (fun _ => 1) := hbd
      _ < ε * fvq_Lam P Z (fvb_gcut p P B) t R b α z y (fun _ => 1) :=
          mul_lt_mul_of_pos_right hε'Cg hL0
  -- the cell estimate, eventually
  have hcell := fvqe_cell_ev hCAT (win := win) ht1 ht2 hR hb hb1 hα0 hαR hν1 hν2 hbl hK₀
    (fun z hz => ⟨hK₀α z hz, (hK₀D hz).2⟩) hSθ hl (fun θ hθ => (hSθp θ hθ).2.1)
    (fvqe_Phi_cont hp0 hp1 hCK hτ haτ hτc F hg hgs hl)
    ⟨_, fvqe_Phi_bound hp0 hp1 hCK hτ haτ hτc F hCg hgs t lmin⟩
    (fvqe_Phi_local hp0 hp1 τ a c F g t lmin) hlim hψ.tendsto_atTop
  filter_upwards [hcell, hregev, eventually_ge_atTop 1] with k hk1 hk2 hk3
  have hn : 1 ≤ ψ k := hk3.trans (hψ.id_le k)
  have hQ : IsProbabilityMeasure (fvt_Q p (ψ k)) :=
    cond_isProbabilityMeasure (fve_ep_u_pos p (hp1.trans (by norm_num)) (ψ k))
  set Reg := fvqc_Reg (ψ k) win t R b α ν' Sθ K₀ bl with hReg
  have hRm : MeasurableSet Reg := fvqc_meas_Reg (by linarith)
  set Ξ : Seq → ℝ := fun X => fvqe_XiP hp0 hp1 τ a c F g (fvf_Zn2 (ψ k) X) with hΞ
  have hXc := fvqe_XiP_cont hp0 hp1 hCK hτ haτ hτc F hg hgs
  have hΞm : Measurable Ξ := hXc.measurable.comp (fvf_Zn2_measurable _)
  have hΞC : ∀ X, |Ξ X| ≤ CΞ := fun X => fvqe_Xi0_bound hp0 hp1 hCK hτ haτ hτc F hCg hgs _ _ _
  -- the integral over the law is the integral of `Ξ` under `ℚ`
  have hint : ∫ f, (F (fun i => fvx_ev two_pos (τ i) f) -
      fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F (fvx_ev two_pos a f)
        (fvx_ev two_pos c f)) * g (fvx_ev two_pos a f, fvx_ev two_pos c f) ∂(fvf_law p (ψ k)) =
      ∫ X, Ξ X ∂(fvt_Q p (ψ k)) :=
    integral_map (fvf_Zn2_measurable _).aemeasurable hXc.aestronglyMeasurable
  rw [Real.dist_eq, sub_zero, hint]
  -- decomposition on the regular event
  have hdec := fvqc_decomp p hn hwin (by linarith : (0 : ℝ) ≤ t) Φ
    (fvqe_Phi_bound hp0 hp1 hCK hτ haτ hτc F hCg hgs t lmin) Ξ hΞm hΞC
    (fun h a' b' l => by
      filter_upwards [VC.ae_NF p] with X hNF hX
      exact fvqe_Xi_eq hp0 hp1 hn hτ ha hc haτ hτc F g ht2 hl
        (fun θ hθ => (hSθp θ hθ).2) hNF hX) hε0.le hk1
  have hΞi : Integrable Ξ (fvt_Q p (ψ k)) :=
    Integrable.of_bound hΞm.aestronglyMeasurable CΞ
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hΞC X)
  rw [← integral_add_compl hRm hΞi]
  have hc1 : |∫ X in Reg, Ξ X ∂(fvt_Q p (ψ k))| ≤ ε := by
    refine hdec.trans ?_
    have : (fvt_Q p (ψ k) Reg).toReal ≤ 1 := by
      rw [← measureReal_def]; exact measureReal_le_one
    nlinarith
  have hc2 : |∫ X in Regᶜ, Ξ X ∂(fvt_Q p (ψ k))| ≤ CΞ * q := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      fun X _ => by rw [Real.norm_eq_abs]; exact hΞC X).trans ?_
    rw [measureReal_def]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_lt_of_lt_ofReal hk2).le hCΞ0
  have hCq : CΞ * q < δ / 2 := by
    rw [hq, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |∫ X in Reg, Ξ X ∂(fvt_Q p (ψ k)) + ∫ X in Regᶜ, Ξ X ∂(fvt_Q p (ψ k))|
      ≤ |∫ X in Reg, Ξ X ∂(fvt_Q p (ψ k))| + |∫ X in Regᶜ, Ξ X ∂(fvt_Q p (ψ k))| :=
        abs_add_le _ _
    _ < δ := by linarith

end FV
