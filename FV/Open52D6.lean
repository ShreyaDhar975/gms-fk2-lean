import FV.Open52D5

/-!
# FV §14–15 (`fvq_StmtPos`), part 3: the tube argument

`fvqd_pos`: `Λ(z, y; 1) > 0`. The weight `fvq_wt` is nonnegative, bounded and Borel; it is
strictly positive on the tube of `fvqd_tube` (by `fvqd_gcut_pos`, since `V(T) - y < b/8`), and
the tube has positive probability by the support theorem (`GMS.Imported.BMSupport`, applied to
the driving motions of the correlated Brownian motion `Z`, `fvqd_Z_tube`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.PS

lemma fvqd_meas_X (z : ℝ × ℝ) (r₀ : ℝ) : Measurable fun w : PathL => fvq_X z r₀ w := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact measurable_const.add (ContinuousMap.measurable_eval _)

/-- `fvqb_meas_wt` with the non-strict hypothesis `y ≤ b⁻¹` (same proof). -/
theorem fvqd_meas_wt {G : ℝ → ℝ × ℝ → ℝ} {t R b α y : ℝ} (hα : 0 < α) (hb : 0 < b)
    (ht : 1 / 2 < t) (hy2 : y ≤ b⁻¹)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) :
    Measurable (fvq_wt G t R b α (1 - t) y) := by
  set Kp : ℝ × ℝ → ℝ := (fvqb_KD b).piecewise (fun q => fvf_K G α b q.1 q.2) 0
  have hKp : Measurable Kp :=
    (fvqb_K_contOn hα hb hreg hvan).measurable_piecewise continuousOn_const
      (fvqb_KD_open b).measurableSet
  have hmT := fvqb_meas_T α t
  have hpair : Measurable fun f : PathL => (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) :=
    (measurable_const.sub hmT).prodMk
      ((measurable_snd.comp (fvqb_meas_evalT hmT)).sub measurable_const)
  have e : fvq_wt G t R b α (1 - t) y = fun f =>
      if fvq_Gb t R b α (1 - t) f then Kp (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) else 0 := by
    funext f
    unfold fvq_wt
    split_ifs with hG
    · obtain ⟨hex, -, hU2, -, hVT⟩ := hG
      have hUt : Real.sqrt α < (f t).1 := by
        have := hU2 t ⟨by linarith, le_rfl⟩
        have : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
        linarith
      obtain ⟨htT, hT1, -, -⟩ := fvqb_T_props hex hUt
      have hmem : (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) ∈ fvqb_KD b := by
        refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
        simp only
        have : 0 < b⁻¹ := inv_pos.2 hb
        linarith
      simp only [Kp, Set.piecewise_eq_of_mem _ _ _ hmem]
    · rfl
  rw [e]
  exact Measurable.ite (fvqb_meas_Gb t R b α (1 - t)) (hKp.comp hpair) measurable_const

/-- **Tube positivity for a correlated Brownian motion** (support theorem). -/
lemma fvqd_Z_tube (hBMS : GMS.Imported.BMSupport) {p : unitInterval} (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) {f₀ : ℝ → ℝ × ℝ} (hf : Continuous f₀) (hf0 : f₀ 0 = 0) {Tt : ℝ}
    (hTt : 0 ≤ Tt) {η : ℝ} (hη : 0 < η) :
    0 < P {ω | ∀ s ∈ Icc 0 Tt, dist (Z ω s) (f₀ s) < η} := by
  obtain ⟨_, B, hB, hind, hrep⟩ := hZ
  have h0 : (0 : ℝ) ∈ Icc (-Tt) Tt := ⟨by linarith, hTt⟩
  let f : C(Icc (-Tt) Tt, ℝ × ℝ) := ⟨fun x => f₀ x, hf.comp continuous_subtype_val⟩
  have hpos := hBMS P B hB hind p hp1 Tt h0 f hf0 η hη
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_Zlimit_eq_ZB B hB p, hrep] with ω hZl hr hd
  change dist (Zlimit B p Tt ω) f < η at hd
  show ∀ s ∈ Icc 0 Tt, dist (Z ω s) (f₀ s) < η
  intro s hs
  have hsm : s ∈ Icc (-Tt) Tt := ⟨by linarith [hs.1], hs.2⟩
  have e : Z ω s = Zlimit B p Tt ω ⟨s, hsm⟩ := by
    rw [hZl Tt ⟨s, hsm⟩, hr s]
    simp only [ZB, if_pos hs.1]
  rw [e]
  exact (ContinuousMap.dist_apply_le_dist (f := Zlimit B p Tt ω) (g := f) ⟨s, hsm⟩).trans_lt hd

lemma fvqd_gcut_le {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Fin 4 → ℝ≥0 → Ω → ℝ) (a : ℝ) (z : ℝ × ℝ) :
    fvb_gcut p P W a z ≤ 2 * (2 * AJL p / a1JL p ^ 2) := by
  unfold fvb_gcut
  have hb := gJL_le_bound hp0 hp1 z
  have hg := gJL_nonneg hp0 hp1 z
  split_ifs
  · have hpr := fvqd_prob_le_one (P₂ := P) {ω | fvb_maxV z.1 (fvb_Q p W z.1 z.2 ω) ≤ a}
    have h0 : 0 ≤ (P {ω | fvb_maxV z.1 (fvb_Q p W z.1 z.2 ω) ≤ a}).toReal := ENNReal.toReal_nonneg
    nlinarith
  · have := A_pos hp0 hp1; positivity

/-- **`fvq_StmtPos`** (positivity of the limiting completion mass, tube argument). -/
theorem fvqd_pos (hBMS : GMS.Imported.BMSupport) (hBlu : Imported.Blumenthal01Fin4)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : Ω' → PathL) (hZ : IsCorrBM P' p Z)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) : fvq_StmtPos p P' Z P₂ W := by
  intro t R b α ht1 ht2 hR hb hb1 hα hαR z y hz1 hz2 hby hyb
  set G := fvb_gcut p P₂ W
  have hreg := fvqd_gcont hBlu hp0 hp1 P₂ W hW hWind α b hα hb
  have hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0 :=
    fun a s v hs hav => fvf_w_gcut_van hW p hs hav
  have hmw := fvqd_meas_wt (t := t) (R := R) (y := y) hα hb ht1 hyb hreg hvan
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  -- bounds on the weight
  set Mg := 2 * (2 * AJL p / a1JL p ^ 2)
  have hwt0 : ∀ f, 0 ≤ fvq_wt G t R b α (1 - t) y f := fun f => by
    unfold fvq_wt fvf_K
    split_ifs
    · have := fvqd_gcut_nonneg hp0 hp1 P₂ W (b / (8 * Real.sqrt α))
        ((1 - fvq_T α t f) / α, ((f (fvq_T α t f)).2 - y) / Real.sqrt α)
      positivity
    all_goals exact le_rfl
  have hwtM : ∀ f, fvq_wt G t R b α (1 - t) y f ≤ α ^ (-(3 / 2 : ℝ)) * Mg := fun f => by
    have hA := A_pos hp0 hp1
    have hMg : 0 ≤ Mg := by positivity
    have hαp : 0 ≤ α ^ (-(3 / 2 : ℝ)) := by positivity
    unfold fvq_wt fvf_K
    split_ifs
    · exact mul_le_mul_of_nonneg_left (fvqd_gcut_le hp0 hp1 P₂ W _ _) hαp
    all_goals positivity
  -- the integrand
  set F : Ω' → ℝ := fun ω => (fun _ : PathL => (1 : ℝ)) (fvq_X z (1 - t) (Z ω)) *
    fvq_wt G t R b α (1 - t) y (fvq_X z (1 - t) (Z ω))
  have hFm : Measurable F := by
    simp only [F, one_mul]
    exact hmw.comp ((fvqd_meas_X z (1 - t)).comp hZ.1)
  have hF0 : 0 ≤ F := fun ω => by simp only [F, one_mul]; exact hwt0 _
  have hFi : Integrable F P' := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (α ^ (-(3 / 2 : ℝ)) * Mg)
      (Eventually.of_forall fun ω => ?_)
    simp only [F, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (hwt0 _)]
    exact hwtM _
  show 0 < ∫ ω, F ω ∂P'
  rw [integral_pos_iff_support_of_nonneg hF0 hFi]
  -- the tube
  obtain ⟨η, hη, htube⟩ := fvqd_tube ht1 ht2 hR hb hα hαR hz1 hz2 hby
  set f₀ : ℝ → ℝ × ℝ := fun s =>
    (fvqd_U0 z t (max s 0 + (1 - t)), fvqd_V0 z t α b y (max s 0 + (1 - t))) - z
  have hf₀ : Continuous f₀ := by
    refine Continuous.sub (Continuous.prodMk ?_ ?_) continuous_const
    · exact (fvqd_U0_cont z t).comp ((continuous_id.max continuous_const).add continuous_const)
    · exact (fvqd_V0_cont z t α b y).comp
        ((continuous_id.max continuous_const).add continuous_const)
  have hd0 : 0 < fvqd_d t α := by
    have : Real.sqrt α < 1 := by
      have := inv_lt_one_of_one_lt₀ hR; linarith
    unfold fvqd_d; nlinarith
  have hf₀0 : f₀ 0 = 0 := by
    simp only [f₀, max_self, zero_add]
    have e1 : fvqd_U0 z t (1 - t) = z.1 := by
      unfold fvqd_U0
      rw [sub_self, zero_div, fvqd_cl_nonpos le_rfl,
        fvqd_cl_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      ring
    have e2 : fvqd_V0 z t α b y (1 - t) = z.2 := by
      unfold fvqd_V0
      rw [sub_self, zero_div, fvqd_cl_nonpos le_rfl,
        fvqd_cl_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      ring
    rw [e1, e2]; simp
  have hTpos := fvqd_Z_tube hBMS hp1 hZ hf₀ hf₀0 (Tt := t) (by linarith) hη
  refine hTpos.trans_le (measure_mono fun ω hω => ?_)
  simp only [mem_ofPred_eq] at hω
  show F ω ≠ 0
  simp only [F, one_mul]
  set X := fvq_X z (1 - t) (Z ω)
  have hXt : ∀ r ∈ Icc (1 - t) 1, |(X r).1 - fvqd_U0 z t r| < η ∧
      |(X r).2 - fvqd_V0 z t α b y r| < η := by
    intro r hr
    have hs : r - (1 - t) ∈ Icc 0 t := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hd := hω _ hs
    have hmx : max (r - (1 - t)) 0 + (1 - t) = r := by
      rw [max_eq_left hs.1]; ring
    have eX : X r = z + Z ω (r - (1 - t)) := rfl
    simp only [f₀, hmx] at hd
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
    rw [eX]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hd ⊢
    constructor
    · have := hd.1; rw [show z.1 + (Z ω (r - (1 - t))).1 - fvqd_U0 z t r =
        (Z ω (r - (1 - t))).1 - (fvqd_U0 z t r - z.1) by ring]; exact this
    · have := hd.2; rw [show z.2 + (Z ω (r - (1 - t))).2 - fvqd_V0 z t α b y r =
        (Z ω (r - (1 - t))).2 - (fvqd_V0 z t α b y r - z.2) by ring]; exact this
  obtain ⟨hGb, hT1, hVT⟩ := htube X hXt
  apply ne_of_gt
  unfold fvq_wt fvf_K
  rw [if_pos hGb, if_pos (by linarith)]
  have hαp : 0 < α ^ (-(3 / 2 : ℝ)) := by positivity
  refine mul_pos hαp (fvqd_gcut_pos hBMS hp0 hp1 hW hWind (div_pos (by linarith) hα) ?_
    (by positivity))
  rw [show b / (8 * Real.sqrt α) = (b / 8) / Real.sqrt α by field_simp,
    div_lt_div_iff_of_pos_right hsα]
  exact hVT

end FV
