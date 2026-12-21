import FV.OpenCompA
import FV.OpenCompB
import FV.OpenCompC1

/-!
# FV `fvp_g_OpenComp`: the reference joint convergence `fvz_RefGraph`

`fvz_refGraph`: from GMSI Cor. 6.8 (`GMS.PS.cone_limit_no_burger`, the conditioned coupling of
the no-burger words with the meander-glued limit `Ẑ`), the deterministic mark convergence
`fvz_detConv`, the a.s. real-point property `fvz_realPts_ae` and the path convergence
`fvz_c_path`: under `μ(· | X(-n,-1)` has no burgers`)`, `n = ⌊θN⌋₊`, the joint law of
(rescaled backwards path of the history of length `⌊(1-δ)N⌋₊`, block mark) converges to the
law `ρ` of `(U, contMark U)`, `U = fvz_U θ δ Ẑ`, which is carried by the graph of the
continuum mark. Requires `θ < a₀` (the window sits in the Brownian part of `Ẑ`) and the marked
point rational in reference time.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.PS

/-- The joint reference observable of the coupling. -/
def fvz_c_obs {p : unitInterval} (C : CondCoupling p) (δ θ : ℝ) (N : ℕ → ℕ)
    (ws : ℕ → ℝ × ℝ × ℝ) (j : ℕ) (ω : C.Ω) : fvx_E 1 × (ℝ × ℝ × ℝ) :=
  (fvp_Phi δ (fvp_d_gam (fve_m δ (N j)) (GMS.FS.tr 1 (C.Xs ⌊θ * N j⌋₊ ω))),
    fvp_g_blockMark (N j) (GMS.FS.tr 1 (C.Xs ⌊θ * N j⌋₊ ω)) (ws j))

lemma fvz_c_obs_meas {p : unitInterval} (C : CondCoupling p) (δ θ : ℝ) (N : ℕ → ℕ)
    (ws : ℕ → ℝ × ℝ × ℝ) (j : ℕ) : Measurable (fvz_c_obs C δ θ N ws j) := by
  have hX : Measurable fun ω => GMS.FS.tr 1 (C.Xs ⌊θ * N j⌋₊ ω) :=
    (GMS.FS.measurable_tr 1).comp (C.hXm _)
  exact (((fvp_c_Phi_continuous δ).measurable.comp (fvp_d_gam_meas _)).comp hX).prodMk
    ((fvp_g_blockMark_meas (N j) (ws j)).comp hX)

/-- The change of variables from the coupling to `μ` restricted to `X(-n,-1)` burger-free. -/
lemma fvz_c_cov {p : unitInterval} (C : CondCoupling p) (n : ℕ)
    (G : Seq → ℝ) (hG : Measurable G) :
    ∫ ω, G (GMS.FS.tr 1 (C.Xs n ω)) ∂C.P =
      (∫ X in fve_B_Jn n, G X ∂(mu p)) / (mu p (fve_B_Jn n)).toReal := by
  have h1 : ∫ ω, G (GMS.FS.tr 1 (C.Xs n ω)) ∂C.P =
      ∫ X', G (GMS.FS.tr 1 X') ∂((mu p)[|Jp n]) := by
    rw [← C.hlaw n]
    exact (integral_map (C.hXm n).aemeasurable
      (hG.comp (GMS.FS.measurable_tr 1)).aestronglyMeasurable).symm
  have hmp : MeasurePreserving (GMS.FS.tr (-1)) (mu p) (mu p) := GMS.RW.mp_translate p (-1)
  have h2 := hmp.setIntegral_preimage_emb fvp_d_trEquiv.measurableEmbedding
    (fun X' => G (GMS.FS.tr 1 X')) (Jp n)
  rw [fvp_d_Jn_pre] at h2
  have e : ∀ X : Seq, GMS.FS.tr 1 (GMS.FS.tr (-1) X) = X := fun X => by
    funext k; simp [GMS.FS.tr]
  simp only [e] at h2
  rw [h1, ProbabilityTheory.cond, integral_smul_measure, ← h2, fve_B_mu_Jp, smul_eq_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]

/-- **The reference joint convergence** (graph form). -/
theorem fvz_refGraph (Shi : GMS.Imported.Shimura43) (Shi2 : GMS.Imported.Shimura2)
    (Sup : GMS.Imported.BMSupport) (NotMin : GMS.Imported.BMNotAtMin)
    (MU : GMS.Imported.MeanderUniform) (MC : GMS.Imported.MinCDFCont)
    (ML : GMS.Imported.MeanderLimit) (SC : GMS.Imported.SheffieldCoupling)
    (CS : GMS.Imported.CondSkorokhod) (CRc : GMS.Imported.CondRecouple)
    (CCR : GMS.Imported.CondConeRegular) (CMR : GMS.Imported.CondMaximalRegular)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {δ θ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 < θ)
    {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) (hb : win.2.1 < 1 - δ) (hθa : θ < win.1)
    (hq : ∃ q : ℚ, (q : ℝ) = -win.2.2 / θ) : fvz_RefGraph p δ θ win := by
  obtain ⟨C, hC⟩ := cone_limit_no_burger Shi Shi2 Sup NotMin MU MC ML SC CS CRc CCR CMR p hp0 hp1
  have hαβ : -win.2.1 / θ < -win.1 / θ := by
    rw [div_lt_div_iff_of_pos_right hθ0]; linarith [hw.2.1, hw.2.2.1]
  have hβ : -win.1 / θ < -1 := by
    rw [div_lt_iff₀ hθ0]; linarith
  have hgood : ∀ᵐ ω ∂C.P, Continuous (C.Zh ω) ∧
      (∀ n, (∀ k, Y (C.Xs n ω) k ≠ .flex) ∧ ∀ i, C.Xs n ω i = .flex →
        ∃ m, phi (C.Xs n ω) i = some m ∧ IsMatch (C.Xs n ω) m i) ∧
      fvz_Items (fun n => C.Xs n ω) (C.Zh ω) ∧ ConeReg (extUp (C.Zh ω)) ∧
      fvz_CMR (extUp (C.Zh ω)) ∧
      fvz_RealPts (extUp (C.Zh ω)) (-win.2.1 / θ) (-win.1 / θ) := by
    filter_upwards [hC, GMS.PS.CondCoupling.ae_word C, CCR p hp0 hp1 C, CMR p hp0 hp1 C,
      fvz_realPts_ae hWil CTE Blu hp0 hp1 C hαβ hβ, ae_continuous_ZB C.B C.hB p]
      with ω h1 h2 h3 h4 h5 h6
    exact ⟨continuous_Zhat _ h6, h2, ⟨h1.1, h1.2.1, h1.2.2.2⟩, h3, h4, h5 h3⟩
  set L : C.Ω → fvx_E 1 × (ℝ × ℝ × ℝ) := fun ω =>
    (fvz_U θ δ (C.Zh ω), fvt_contMark (fvz_U θ δ (C.Zh ω)) win) with hL
  have hconv : ∀ (N : ℕ → ℕ) (ws : ℕ → ℝ × ℝ × ℝ), Tendsto N atTop atTop →
      Tendsto ws atTop (𝓝 win) →
      ∀ᵐ ω ∂C.P, Tendsto (fun j => fvz_c_obs C δ θ N ws j ω) atTop (𝓝 (L ω)) := by
    intro N ws hN hws
    filter_upwards [hgood] with ω ⟨hc, hword, hit, hreg, hcmr, hrp⟩
    exact (fvz_c_path hc hit.1 hθ0 hδ0 hδ1 hN).prodMk_nhds
      (fvz_detConv _ _ θ δ win hθ0 hδ0 hδ1 hw hb hq hc hword hit hreg hcmr hrp N ws hN hws)
  have hLm : AEMeasurable L C.P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun j => (fvz_c_obs_meas C δ θ id (fun _ => win) j).aemeasurable)
      (hconv id (fun _ => win) tendsto_id tendsto_const_nhds)
  refine ⟨C.P.map L, inferInstance, ?_, ?_⟩
  · have hoff : MeasurableSet {z : fvx_E 1 × (ℝ × ℝ × ℝ) | z.2 ≠ fvt_contMark z.1 win} :=
      (measurableSet_eq_fun measurable_snd
        ((fvp_g_contMark_meas hw).comp measurable_fst)).compl
    rw [Measure.map_apply_of_aemeasurable hLm hoff]
    have : L ⁻¹' {z : fvx_E 1 × (ℝ × ℝ × ℝ) | z.2 ≠ fvt_contMark z.1 win} = ∅ := by
      ext ω; simp [hL]
    rw [this, measure_empty]
  · intro N ws hN hws g
    have hlim : Tendsto (fun j => ∫ ω, g (fvz_c_obs C δ θ N ws j ω) ∂C.P) atTop
        (𝓝 (∫ ω, g (L ω) ∂C.P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
        (fun j => (g.continuous.measurable.comp
          (fvz_c_obs_meas C δ θ N ws j)).aestronglyMeasurable)
        (integrable_const _) (fun j => Eventually.of_forall fun ω => g.norm_coe_le_norm _) ?_
      filter_upwards [hconv N ws hN hws] with ω hω
      exact (g.continuous.tendsto _).comp hω
    rw [integral_map hLm g.continuous.aestronglyMeasurable]
    refine hlim.congr fun j => ?_
    exact fvz_c_cov C ⌊θ * N j⌋₊
      (fun X => g (fvp_Phi δ (fvp_d_gam (fve_m δ (N j)) X), fvp_g_blockMark (N j) X (ws j)))
      (g.continuous.measurable.comp (((fvp_c_Phi_continuous δ).measurable.comp
        (fvp_d_gam_meas _)).prodMk (fvp_g_blockMark_meas (N j) (ws j))))

end FV
