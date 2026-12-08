import FV.NearFullDefs
import FV.NearFullTV

/-!
# FV Lemma 11: the zero–one argument, part A (tex l.1047–1061)

For `A` in the completed germ σ-field and a window event `C = {Y|[t,t+u] ∈ S}`,
`P(A ∩ C) = P(A) P(C)`: condition at a time `ε < t`, use the Markov property, the transition
density `q↑` and the total-variation convergence `fvn_tv`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvn_clamp_clamp {ε t : ℝ} (hεt : ε ≤ t) (v : ℝ) :
    max 0 (min (max 0 (min v ε)) t) = max 0 (min v ε) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma fvn_stop_stop {ε t : ℝ} (hεt : ε ≤ t) (w : PathL) :
    fvn_stop ε (fvn_stop t w) = fvn_stop ε w := by
  ext v <;> simp only [fvn_stop_apply, fvn_clamp_clamp hεt]

lemma fvn_germSigma_mono {Ω : Type*} (Y : Ω → PathL) {ε t : ℝ} (hεt : ε ≤ t) :
    fvn_germSigma Y ε ≤ fvn_germSigma Y t := by
  have e : (fun ω => fvn_stop ε (Y ω)) = fvn_stop ε ∘ fun ω => fvn_stop t (Y ω) := by
    funext ω; exact (fvn_stop_stop hεt (Y ω)).symm
  unfold fvn_germSigma
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (fvn_continuous_stop ε).measurable.comap_le

lemma fvn_germSigma_le {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → PathL} (hY : Measurable Y)
    (ε : ℝ) : fvn_germSigma Y ε ≤ ‹MeasurableSpace Ω› :=
  ((fvn_continuous_stop ε).measurable.comp hY).comap_le

/-! ## The total-variation distance and its measurability -/

/-- `D_{t,s}(x) = ∫_W |q↑_s(x, ·) − k_t|` (polar coordinates `x`). -/
def fvn_D (ω t s : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal |fvn_qupP ω s x q * q.1 - fvn_k ω t q * q.1| ∂(fva2e_polar ω)

lemma fvn_measurable_k (ω t : ℝ) : Measurable fun q : ℝ × ℝ => fvn_k ω t q * q.1 := by
  unfold fvn_k fva2e_g fva_hpol; fun_prop

lemma fvn_measurable_pol (p : ℝ) : Measurable (fvn_pol p) := by
  have hT : Continuous (fva9_T p) := by unfold fva9_T; fun_prop
  have hrad : Continuous fva9_rad := by unfold fva9_rad; fun_prop
  have hang : Measurable fva9_ang := by
    unfold fva9_ang
    exact Real.continuous_arccos.measurable.comp (measurable_fst.div hrad.measurable)
  exact (hrad.measurable.comp hT.measurable).prodMk (hang.comp hT.measurable)

lemma fvn_measurable_hpol (ω : ℝ) : Measurable fun q : ℝ × ℝ => fva_hpol ω q.1 q.2 := by
  unfold fva_hpol; fun_prop

/-- `fvn_D` agrees, for `x.1 > 0`, with a measurable function of `x`. -/
lemma fvn_D_measurable (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (t s : ℝ) (hs : 0 < s) :
    ∃ g : ℝ × ℝ → ℝ≥0∞, Measurable g ∧ ∀ x : ℝ × ℝ, 0 < x.1 → fvn_D ω t s x = g x := by
  classical
  set U := fva2i_U
  have hU : MeasurableSet U := show MeasurableSet ({v : ℝ × ℝ × ℝ × ℝ | 0 < v.1} ∩ {v | 0 < v.2.2.1}) from
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  set qM : ℝ × ℝ × ℝ × ℝ → ℝ :=
    U.piecewise (fun v => fva_qpol ω s v.1 v.2.1 v.2.2.1 v.2.2.2) 0 with hqM
  have hqMm : Measurable qM :=
    (fva2i_qpol_continuousOn ω hω1 hω2 s hs).measurable_piecewise continuousOn_const hU
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal
    |qM (z.1.1, z.1.2, z.2.1, z.2.2) * fva_hpol ω z.2.1 z.2.2 / fva_hpol ω z.1.1 z.1.2 * z.2.1 -
      fvn_k ω t z.2 * z.2.1| with hG
  have hGm : Measurable G := by
    refine ENNReal.measurable_ofReal.comp (Measurable.abs ?_)
    refine Measurable.sub ?_ ((fvn_measurable_k ω t).comp measurable_snd)
    refine ((hqMm.comp ?_).mul ?_).div ?_ |>.mul (measurable_fst.comp measurable_snd)
    · fun_prop
    · exact (fvn_measurable_hpol ω).comp measurable_snd
    · exact (fvn_measurable_hpol ω).comp measurable_fst
  refine ⟨fun x => ∫⁻ q, G (x, q) ∂(fva2e_polar ω), hGm.lintegral_prod_right', fun x hx => ?_⟩
  refine lintegral_congr_ae ((fva2e_polar_ae ω).mono fun q hq => ?_)
  have hmem : (x.1, x.2, q.1, q.2) ∈ U := ⟨hx, hq.1⟩
  simp only [hG, hqM, Set.piecewise_eq_of_mem _ _ _ hmem, fvn_qupP]

/-! ## Elementary bounds -/

lemma fvn_ofReal_mul_le (A B : ℝ) {x : ℝ≥0∞} (hx : x ≤ 1) :
    ENNReal.ofReal A * x ≤ ENNReal.ofReal B * x + ENNReal.ofReal |A - B| := by
  have h1 : ENNReal.ofReal A ≤ ENNReal.ofReal B + ENNReal.ofReal |A - B| :=
    (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (A - B)])).trans ENNReal.ofReal_add_le
  calc ENNReal.ofReal A * x ≤ (ENNReal.ofReal B + ENNReal.ofReal |A - B|) * x := by gcongr
    _ = ENNReal.ofReal B * x + ENNReal.ofReal |A - B| * x := add_mul _ _ _
    _ ≤ ENNReal.ofReal B * x + ENNReal.ofReal |A - B| * 1 := by gcongr
    _ = _ := by rw [mul_one]

variable {p : unitInterval} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

/-- **Total-variation bound for the Markov property** at `ε < t`. -/
theorem fvn_tv_ineq (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) [IsProbabilityMeasure P'] (hZ : IsCorrBM P' p Z)
    (hY : fvn_IsHProc p P' Z P Y) {ε t u : ℝ} (hε : 0 < ε) (hεt : ε < t) (hu : 0 < u)
    {B : Set Ω} (hB : MeasurableSet[fvn_germSigma Y ε] B) {S : Set PathL} (hS : MeasurableSet S) :
    let C := (fun ω => fvn_win t u (Y ω)) ⁻¹' S
    let D := fun ω => fvn_D (fva9_om p) t (t - ε) (fvn_pol p (Y ω ε))
    P (B ∩ C) ≤ P B * P C + ∫⁻ ω in B, D ω ∂P ∧ P B * P C ≤ P (B ∩ C) + ∫⁻ ω in B, D ω ∂P := by
  intro C D
  set ω₀ := fva9_om (p : ℝ)
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  have ht : 0 < t := hε.trans hεt
  have hBt : MeasurableSet[fvn_germSigma Y t] B := fvn_germSigma_mono Y hεt.le B hB
  have hPsim := fvn_measurable_Psi (p : ℝ) P' hZ.1 u hS
  set Ψ : ℝ × ℝ → ℝ≥0∞ := fun y => fvn_Psi p P' Z u y S
  -- `a(ω)` and `c`
  set a : Ω → ℝ≥0∞ := fun ω => ∫⁻ q, ENNReal.ofReal
    (fvn_qupP ω₀ (t - ε) (fvn_pol p (Y ω ε)) q * q.1) * Ψ (fvn_cart p q) ∂(fva2e_polar ω₀)
  set c : ℝ≥0∞ := ∫⁻ q, ENNReal.ofReal (fvn_k ω₀ t q * q.1) * Ψ (fvn_cart p q) ∂(fva2e_polar ω₀)
  have hBC : P (B ∩ C) = ∫⁻ ω in B, a ω ∂P := by
    rw [hY.markov t ht u hu B hBt S hS]
    exact hY.trans ε t hε hεt B hB Ψ hPsim
  have hC : P C = c := by
    have := hY.markov t ht u hu univ MeasurableSet.univ S hS
    rw [univ_inter, Measure.restrict_univ] at this
    rw [this]; exact hY.entr t ht Ψ hPsim
  -- pointwise comparison
  have hΨ1 : ∀ᵐ q ∂(fva2e_polar ω₀), Ψ (fvn_cart p q) ≤ 1 := by
    filter_upwards [fva2e_polar_ae ω₀] with q hq
    have := fvn_cart_mem hp0 hp1 (q := q) hq.1 hq.2
    exact fvn_Psi_le_one hCK hWKP hp0 hp1 hZ hu this.1 this.2 S
  have hkm : Measurable fun q => ENNReal.ofReal (fvn_k ω₀ t q * q.1) * Ψ (fvn_cart p q) :=
    (ENNReal.measurable_ofReal.comp (fvn_measurable_k ω₀ t)).mul (hPsim.comp (fvn_measurable_cart _))
  have hpw : ∀ᵐ ω ∂P, a ω ≤ c + D ω ∧ c ≤ a ω + D ω := by
    filter_upwards [hY.path] with ω hω
    have hy := (hω.2 ε hε)
    have hX := fvn_pol_mem hp0 hp1 hy.1 hy.2
    have hqa : AEMeasurable (fun q => ENNReal.ofReal
        (fvn_qupP ω₀ (t - ε) (fvn_pol p (Y ω ε)) q * q.1) * Ψ (fvn_cart p q)) (fva2e_polar ω₀) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (fvn_qup_aesm ω₀ hω1 hω2 _ (by linarith) _ hX.1.le).aemeasurable).mul
        (hPsim.comp (fvn_measurable_cart _)).aemeasurable
    constructor
    · calc a ω ≤ ∫⁻ q, (ENNReal.ofReal (fvn_k ω₀ t q * q.1) * Ψ (fvn_cart p q) +
            ENNReal.ofReal |fvn_qupP ω₀ (t - ε) (fvn_pol p (Y ω ε)) q * q.1 - fvn_k ω₀ t q * q.1|)
              ∂(fva2e_polar ω₀) :=
            lintegral_mono_ae (hΨ1.mono fun q hq => fvn_ofReal_mul_le _ _ hq)
        _ = c + D ω := lintegral_add_left hkm _
    · calc c ≤ ∫⁻ q, (ENNReal.ofReal (fvn_qupP ω₀ (t - ε) (fvn_pol p (Y ω ε)) q * q.1) *
            Ψ (fvn_cart p q) +
            ENNReal.ofReal |fvn_qupP ω₀ (t - ε) (fvn_pol p (Y ω ε)) q * q.1 - fvn_k ω₀ t q * q.1|)
              ∂(fva2e_polar ω₀) := by
            refine lintegral_mono_ae (hΨ1.mono fun q hq => ?_)
            have := fvn_ofReal_mul_le (fvn_k ω₀ t q * q.1)
              (fvn_qupP ω₀ (t - ε) (fvn_pol p (Y ω ε)) q * q.1) hq
            rwa [abs_sub_comm] at this
        _ = a ω + D ω := lintegral_add_left' hqa _
  -- measurability of `D`
  obtain ⟨g, hg, hgD⟩ := fvn_D_measurable ω₀ hω1 hω2 t (t - ε) (by linarith)
  have hDae : AEMeasurable D P := by
    refine ⟨fun ω => g (fvn_pol p (Y ω ε)), hg.comp ((fvn_measurable_pol _).comp
      ((ContinuousMap.measurable_eval ε).comp hY.meas)), ?_⟩
    filter_upwards [hY.path] with ω hω
    have hy := (hω.2 ε hε)
    exact hgD _ (fvn_pol_mem hp0 hp1 hy.1 hy.2).1
  constructor
  · rw [hBC, hC]
    calc ∫⁻ ω in B, a ω ∂P ≤ ∫⁻ ω in B, (c + D ω) ∂P :=
          lintegral_mono_ae (ae_restrict_of_ae (hpw.mono fun ω h => h.1))
      _ = c * P B + ∫⁻ ω in B, D ω ∂P := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ = P B * c + ∫⁻ ω in B, D ω ∂P := by rw [mul_comm]
  · rw [hBC, hC]
    calc P B * c = ∫⁻ ω in B, c ∂P := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in B, (a ω + D ω) ∂P :=
          lintegral_mono_ae (ae_restrict_of_ae (hpw.mono fun ω h => h.2))
      _ = ∫⁻ ω in B, a ω ∂P + ∫⁻ ω in B, D ω ∂P := lintegral_add_right' _ hDae.restrict

end FV
