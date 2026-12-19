import FV.Open13Ext

/-!
# Prop 13's absolute continuity hypothesis `hac`

* `fvr_density`: on `[0,1]`, the duration-two correlated quadrant excursion has density
  `fvr_w p g = ρ_1(g(1))` (a bounded function of the time-`1` value) with respect to the
  `𝔥`-process `Y` of Lemma 11: `μ.map fvr_r = (Law(Y|[0,1])).withDensity (fvr_w p)`.
* `fvr_hac`: hence, after the Brownian rescaling `fvg_E1` and using the scale invariance of `Y`
  (`fvn_scaling`), `Law(E1|[0,1/2]) ≪ Law(Y|[0,1/2])`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- The inclusion `[0,1] → [0,2]`. -/
def fvr_ι : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 2) :=
  ⟨fun x => ⟨x.1, x.2.1, x.2.2.trans one_le_two⟩, continuous_subtype_val.subtype_mk _⟩

/-- Restriction of a path on `[0,2]` to `[0,1]`. -/
def fvr_r (f : fvx_E 2) : fvx_E 1 := f.comp fvr_ι

lemma fvr_continuous_r : Continuous fvr_r := ContinuousMap.continuous_precomp _

/-- Restriction of a path on `ℝ` to `[0,1]`. -/
def fvr_rY (w : PathL) : fvx_E 1 := w.comp ⟨Subtype.val, continuous_subtype_val⟩

lemma fvr_continuous_rY : Continuous fvr_rY := ContinuousMap.continuous_precomp _

/-- The density `ρ_1(g(1))` (excursion of duration `2` versus `Y` on `[0,1]`). -/
def fvr_w (p : ℝ) (g : fvx_E 1) : ℝ≥0∞ := fvr_rho p 2 1 (g fvr_o1)

lemma fvr_w_measurable (p : ℝ) : Measurable (fvr_w p) :=
  (fvr_rho_measurable p 2 1).comp (continuous_eval_const fvr_o1).measurable

lemma fvr_cyl_meas {j : ℕ} (τ : Fin (j + 1) → Icc (0 : ℝ) 1) {S : Fin (j + 1) → Set (ℝ × ℝ)}
    (hS : ∀ i, MeasurableSet (S i)) : MeasurableSet {g : fvx_E 1 | ∀ i, g (τ i) ∈ S i} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (continuous_eval_const (τ i)).measurable (hS i)

section

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

include hp0 hp1 in
/-- **Density of the excursion with respect to `Y` on `[0,1]`** (path level). -/
theorem fvr_density (hCK : Imported.WedgeKernelCK) (hY : fvn_IsHProc p P' Z P Y)
    [IsProbabilityMeasure P] {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ) :
    μ.map fvr_r = (P.map (fun ω => fvr_rY (Y ω))).withDensity (fvr_w p) := by
  have hr := fvr_continuous_r.measurable
  have hYm : Measurable fun ω => fvr_rY (Y ω) := fvr_continuous_rY.measurable.comp hY.meas
  set m0 := P.map (fun ω => fvr_rY (Y ω))
  have : IsProbabilityMeasure m0 := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map fvr_r) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  set C := ENNReal.ofReal ((2 : ℝ) ^ (1 + fva_lam (fva9_om p)) *
    (2 - 1) ^ (-1 - fva_lam (fva9_om p)))
  have hfin : ∫⁻ g, fvr_w p g ∂m0 ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, C ∂m0) (by simp [C]) (lintegral_mono fun g => ?_)
    exact fvr_rho_le _ two_pos one_lt_two _
  have : IsFiniteMeasure (m0.withDensity (fvr_w p)) := isFiniteMeasure_withDensity hfin
  have hz0 : MeasurableSet {g : fvx_E 1 | g fvr_z0 = 0} :=
    (continuous_eval_const fvr_z0).measurable (measurableSet_singleton 0)
  refine fvr_ext1 ?_ ?_ ?_
  · rw [ae_map_iff hr.aemeasurable hz0]
    filter_upwards [ae_of_ae_map (fvx_Φ_continuous _ 2).measurable.aemeasurable hμ.1]
      with f hf
    have e := fvx_whiteH_zero (p : ℝ) hp0 hp1
    have h1 : fvr_ι fvr_z0 = projIcc 0 2 two_pos.le 0 := Subtype.ext (by simp [fvr_ι, fvr_z0])
    refine (fvx_whiteH p hp0 hp1).injective ?_
    rw [e]
    show fvx_whiteH p hp0 hp1 (f (fvr_ι fvr_z0)) = 0
    rw [h1]; exact hf.1
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    show ∀ᵐ g ∂(P.map fun ω => fvr_rY (Y ω)), g fvr_z0 = 0
    rw [ae_map_iff hYm.aemeasurable hz0]
    filter_upwards [hY.path] with ω hω using hω.1 0 le_rfl
  · intro j τ hτ hτ0 hlast S hS
    set τr : Fin (j + 1) → ℝ := fun i => (τ i : ℝ)
    have hτr : StrictMono τr := fun a b h => Subtype.coe_lt_coe.2 (hτ h)
    have hl : τr (Fin.last j) = 1 := by simp [τr, hlast, fvr_o1]
    have hcore := fvr_core hp0 hp1 hCK hY two_pos hμ j τr hτr hτ0 (by rw [hl]; norm_num) S hS
    rw [hl] at hcore
    have hm := fvr_cyl_meas τ hS
    rw [Measure.map_apply hr hm, withDensity_apply _ hm, setLIntegral_map hm (fvr_w_measurable _) hYm]
    have e1 : fvr_r ⁻¹' {g | ∀ i, g (τ i) ∈ S i} = {f | ∀ i, fvx_ev two_pos (τr i) f ∈ S i} := by
      ext f
      have : ∀ i, fvr_ι (τ i) = projIcc 0 2 two_pos.le (τr i) := fun i => Subtype.ext (by
        rw [projIcc_of_mem _ ⟨(τ i).2.1, (τ i).2.2.trans one_le_two⟩]; rfl)
      simp only [mem_preimage, mem_ofPred_eq, fvx_ev, fvr_r, ContinuousMap.comp_apply, this]
    have e2 : (fun ω => fvr_rY (Y ω)) ⁻¹' {g | ∀ i, g (τ i) ∈ S i} =
        (fun ω i => Y ω (τr i)) ⁻¹' Set.pi univ S := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_const]
      rfl
    have hFm : Measurable fun ω i => Y ω (τr i) :=
      measurable_pi_iff.2 fun i => (continuous_eval_const _).measurable.comp hY.meas
    rw [e1, hcore, e2, ← lintegral_indicator (hFm (MeasurableSet.univ_pi hS))]
    refine lintegral_congr fun ω => ?_
    rw [fvy_preimage_ind, mul_comm]
    rfl

lemma fvr_clamp (s : ℝ) : 2 * max 0 (min s (1 / 2)) = max 0 (min 1 (2 * s)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Rescaling `C([0,1]) → PathL`, `g ↦ (s ↦ 2^{-1/2} g(clamp(2s)))`. -/
def fvr_G (g : fvx_E 1) : PathL :=
  (√2)⁻¹ • g.comp ⟨fun s => projIcc 0 1 zero_le_one (2 * s), continuous_projIcc.comp (by fun_prop)⟩

lemma fvr_continuous_G : Continuous fvr_G :=
  (continuous_const_smul _).comp (ContinuousMap.continuous_precomp _)

include hp0 hp1 in
/-- **Prop 13's `hac`**: the rescaled excursion stopped at `1/2` is absolutely continuous with
respect to the `𝔥`-process stopped at `1/2`. -/
theorem fvr_hac (hCK : Imported.WedgeKernelCK) [IsProbabilityMeasure P'] (hZ : IsCorrBM P' p Z)
    (hY : fvn_IsHProc p P' Z P Y) [IsProbabilityMeasure P] {μ : Measure (fvx_E 2)}
    [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ) :
    μ.map (fun f => fvn_stop (1 / 2) (fvg_E1 f)) ≪ P.map (fun ω => fvn_stop (1 / 2) (Y ω)) := by
  have hr := fvr_continuous_r.measurable
  have hYm : Measurable fun ω => fvr_rY (Y ω) := fvr_continuous_rY.measurable.comp hY.meas
  have hG := fvr_continuous_G.measurable
  have hst := (fvn_continuous_stop (1 / 2)).measurable
  have hE : (fun f => fvn_stop (1 / 2) (fvg_E1 f)) = fvr_G ∘ fvr_r := by
    funext f
    refine ContinuousMap.ext fun s => ?_
    rw [fvn_stop_apply, fvg_E1_apply]
    show (√2)⁻¹ • f (projIcc 0 2 two_pos.le (2 * max 0 (min s (1 / 2)))) =
      (√2)⁻¹ • f (fvr_ι (projIcc 0 1 zero_le_one (2 * s)))
    congr 2
    refine Subtype.ext ?_
    rw [fvr_clamp]
    simp only [fvr_ι, ContinuousMap.coe_mk, coe_projIcc]
    have h0 : 0 ≤ max 0 (min 1 (2 * s)) := le_max_left _ _
    have h1 : max 0 (min 1 (2 * s)) ≤ 2 := max_le zero_le_two ((min_le_left _ _).trans one_le_two)
    rw [min_eq_right h1, max_eq_right h0]
  have hYe : (fun ω => fvn_stop (1 / 2) (fva2r_sc 2 (Y ω))) = fvr_G ∘ fun ω => fvr_rY (Y ω) := by
    funext ω
    refine ContinuousMap.ext fun s => ?_
    rw [fvn_stop_apply, fva2r_sc_apply]
    show (√2)⁻¹ • Y ω (2 * max 0 (min s (1 / 2))) =
      (√2)⁻¹ • Y ω ((projIcc 0 1 zero_le_one (2 * s) : Icc (0 : ℝ) 1) : ℝ)
    rw [fvr_clamp, coe_projIcc]
  have hscale := fvn_scaling hp0 hp1 hZ hY (H := 2) two_pos
  have hRHS : P.map (fun ω => fvn_stop (1 / 2) (Y ω)) =
      (P.map fun ω => fvr_rY (Y ω)).map fvr_G := by
    rw [show (fun ω => fvn_stop (1 / 2) (Y ω)) = fvn_stop (1 / 2) ∘ Y from rfl,
      ← Measure.map_map hst hY.meas, ← hscale,
      Measure.map_map hst (show Measurable (fun ω => fva2r_sc 2 (Y ω)) from
        (fva2r_continuous_sc 2).measurable.comp hY.meas)]
    rw [show fvn_stop (1 / 2) ∘ (fun ω => fva2r_sc 2 (Y ω)) =
      fun ω => fvn_stop (1 / 2) (fva2r_sc 2 (Y ω)) from rfl, hYe, Measure.map_map hG hYm]
  rw [hRHS, hE, ← Measure.map_map hG hr, fvr_density hp0 hp1 hCK hY hμ]
  exact (withDensity_absolutelyContinuous _ _).map hG

end

end FV
