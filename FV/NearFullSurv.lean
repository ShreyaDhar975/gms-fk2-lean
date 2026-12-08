import FV.NearFullGermA
import FV.NearFullMono
import FV.BrownianA2

/-!
# FV Lemma 12: the uniform positive lower bound (tex l.1094–1121)

`fvn_cone_bound`: there is `c > 0` such that for every `R ≥ 2`, with probability at least `c`
the process `Y` of Lemma 11 has a forward cone origin `a ∈ (0,2]` whose weak cone interval
reaches `R`. Ingredients:
* Lemma 10 reversed (`fva2r_records_rev`) for the Brownian motion `Z`, transferred to `Y|[1,2]`
  by the Markov property at time `1` (local absolute continuity w.r.t. Brownian motion);
* the shifted survival estimate `eq:blc-shifted-survival` (`fvn_Psi_surv`, from harmonicity
  and the monotonicity of `𝔥`, `fvn_h_mono`) and the Markov property at time `2`.
Instead of the paper's measurable selection of `a`, we discretize the level `Y(a)` by a
rational vector `z` with `Y(a) ≤ z < Y(2)` (countably many events `E_z`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

variable {p : unitInterval} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

/-- Harmonicity in Brownian form: `E[1{x + Z ∈ D on [0,u]} 𝔥(x + Z(u))] = 𝔥(x)`. -/
theorem fvn_harm_BM (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hZ : IsCorrBM P' p Z) {u : ℝ} (hu : 0 < u)
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    ∫⁻ ω', (fvn_StaySet u).indicator 1 (x, Z ω') * ENNReal.ofReal (fvn_h p (x + Z ω' u)) ∂P' =
      ENNReal.ofReal (fvn_h p x) := by
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  refine (hWKP P' p Z hp0 hp1 hZ x hx1 hx2 u hu _ (fvn_measurable_h _).ennreal_ofReal).trans ?_
  rw [show fvn_h (p : ℝ) x = fva_hpol (fva9_om p) (fvn_pol p x).1 (fvn_pol p x).2 from rfl,
    ← fvn_harmonic hCK _ hω1 hω2 u hu _ (fvn_pol_mem hp0 hp1 hx1 hx2)]
  refine lintegral_congr_ae ((fva2e_polar_ae _).mono fun q hq => ?_)
  have hq1 : 0 < q.1 := hq.1
  dsimp only
  rw [fvn_h_cart hp0 hp1 hq1 hq.2, ← ENNReal.ofReal_mul (by
    have := (hCK _ hω1 hω2).1 u hu (fvn_pol p x) q (fvn_pol_mem hp0 hp1 hx1 hx2) hq
    positivity)]
  congr 1; ring

/-- Paths staying above the level `z` on `[0,u]`. -/
def fvn_Above (z : ℝ × ℝ) (u : ℝ) : Set PathL := {w | ∀ s ∈ Icc 0 u, z ≤ w s}

lemma fvn_isClosed_Above (z : ℝ × ℝ) (u : ℝ) : IsClosed (fvn_Above z u) := by
  have : fvn_Above z u = ⋂ s ∈ Icc 0 u, {w : PathL | z ≤ w s} := by
    ext w; simp [fvn_Above]
  rw [this]
  exact isClosed_biInter fun s _ => isClosed_le continuous_const (continuous_eval_const s)

/-- **Shifted survival estimate** `eq:blc-shifted-survival`:
`P↑_y(Y stays ≥ z on [0,u]) ≥ 𝔥(y - z)/𝔥(y)` for `0 ≤ z < y`, uniformly in `u`. -/
theorem fvn_Psi_surv (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hZ : IsCorrBM P' p Z) {u : ℝ} (hu : 0 < u)
    {y z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) (hyz1 : z.1 < y.1) (hyz2 : z.2 < y.2) :
    ENNReal.ofReal (fvn_h p (y - z)) / ENNReal.ofReal (fvn_h p y) ≤
      fvn_Psi p P' Z u y (fvn_Above z u) := by
  unfold fvn_Psi
  refine ENNReal.div_le_div_right ?_ _
  have hx1 : 0 < (y - z).1 := by simp; linarith
  have hx2 : 0 < (y - z).2 := by simp; linarith
  rw [← fvn_harm_BM hCK hWKP hp0 hp1 hZ hu hx1 hx2]
  refine lintegral_mono fun ω' => ?_
  by_cases hs : (y - z, Z ω') ∈ fvn_StaySet u
  · have hs' : (y, Z ω') ∈ fvn_StaySet u := by
      intro s hs0
      have := hs s hs0
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      exact ⟨by linarith, by linarith⟩
    have hA : fvn_win 0 u (fvn_from y (Z ω')) ∈ fvn_Above z u := by
      intro s hs0
      have := hs s hs0
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      have e : fvn_win 0 u (fvn_from y (Z ω')) s = y + Z ω' s := by
        simp only [fvn_win_apply, fvn_from, ContinuousMap.add_apply, ContinuousMap.const_apply,
          zero_add, min_eq_left hs0.2, max_eq_right hs0.1]
      rw [e]
      exact ⟨by simp; linarith, by simp; linarith⟩
    rw [indicator_of_mem hs, indicator_of_mem hs', indicator_of_mem hA]
    simp only [Pi.one_apply, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm := hs u ⟨hu.le, le_rfl⟩
    have := fvn_h_mono hp0 hp1 (x := y - z + Z ω' u) (z := z) (by simpa using hm.1)
      (by simpa using hm.2) hz1 hz2
    convert this using 2
    abel
  · rw [indicator_of_notMem hs]; simp

/-! ## The record events -/

lemma fvn_param_iff {f : ℝ → ℝ × ℝ} {a T : ℝ} (haT : a ≤ T) :
    (∀ v ∈ Icc (0 : ℝ) 1, f a ≤ f (a + v * (T - a))) ↔ ∀ s ∈ Icc a T, f a ≤ f s := by
  constructor
  · intro h s hs
    rcases eq_or_lt_of_le haT with hT | hT
    · have : s = a := le_antisymm (hs.2.trans hT.ge) hs.1
      rw [this]
    · have := h ((s - a) / (T - a)) ⟨div_nonneg (by linarith [hs.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hs.2])⟩
      rwa [div_mul_cancel₀ _ (by linarith : T - a ≠ 0), add_sub_cancel] at this
  · intro h v hv
    refine h _ ⟨?_, ?_⟩
    · have : 0 ≤ v * (T - a) := mul_nonneg hv.1 (by linarith); linarith
    · have : v * (T - a) ≤ 1 * (T - a) := mul_le_mul_of_nonneg_right hv.2 (by linarith)
      linarith

/-- Record events on `[0,1]` with a level `z`: some `a ∈ [0,1]` with `w ≥ w(a)` on `[a,1]`,
`w(a) ≤ z < w(1)`. -/
def fvn_Egood (z : ℝ × ℝ) : Set PathL :=
  {w | ∃ a ∈ Icc (0 : ℝ) 1, (∀ v ∈ Icc (0 : ℝ) 1, w a ≤ w (a + v * (1 - a))) ∧ w a ≤ z} ∩
    {w | z.1 < (w 1).1 ∧ z.2 < (w 1).2}

lemma fvn_measurableSet_Egood (z : ℝ × ℝ) : MeasurableSet (fvn_Egood z) := by
  refine MeasurableSet.inter ?_ ?_
  · refine IsClosed.measurableSet ?_
    set K : Set (Icc (0 : ℝ) 1 × PathL) :=
      (⋂ v ∈ Icc (0 : ℝ) 1, {q | q.2 q.1 ≤ q.2 (q.1 + v * (1 - q.1))}) ∩ {q | q.2 q.1 ≤ z} with hK
    have hc : Continuous fun q : Icc (0 : ℝ) 1 × PathL => q.2 q.1 :=
      ContinuousEval.continuous_eval.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    have hKc : IsClosed K := by
      refine (isClosed_biInter fun v _ => isClosed_le hc ?_).inter (isClosed_le hc continuous_const)
      exact ContinuousEval.continuous_eval.comp (continuous_snd.prodMk
        ((continuous_subtype_val.comp continuous_fst).add
          (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))))
    have : {w : PathL | ∃ a ∈ Icc (0 : ℝ) 1, (∀ v ∈ Icc (0 : ℝ) 1, w a ≤ w (a + v * (1 - a))) ∧
        w a ≤ z} = Prod.snd '' K := by
      ext w
      simp only [hK, mem_ofPred_eq, mem_image, mem_inter_iff, mem_iInter, Prod.exists,
        Subtype.exists, exists_eq_right]
      constructor
      · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, ha, h1, h2⟩
      · rintro ⟨a, ha, h1, h2⟩; exact ⟨a, ha, h1, h2⟩
    rw [this]
    exact isClosedMap_snd_of_compactSpace _ hKc
  · exact (IsOpen.inter (isOpen_lt continuous_const
      (continuous_fst.comp (continuous_eval_const (1:ℝ) : Continuous fun w : PathL => w 1)))
      (isOpen_lt continuous_const (continuous_snd.comp (continuous_eval_const (1:ℝ) : Continuous fun w : PathL => w 1)))).measurableSet

/-- The bad set: no rational level works. -/
def fvn_Nbad : Set PathL := ⋂ z : ℚ × ℚ, (fvn_Egood ((z.1 : ℝ), (z.2 : ℝ)))ᶜ

lemma fvn_measurableSet_Nbad : MeasurableSet fvn_Nbad :=
  MeasurableSet.iInter fun z => (fvn_measurableSet_Egood _).compl

/-- **Lemma 10 (reversed) transferred to the `𝔥`-transform window on `[0,1]`**: the window law
`Ψ₁(y, ·)` does not charge the bad set. -/
theorem fvn_Psi_Nbad (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    [IsProbabilityMeasure P'] (hZ : IsCorrBM P' p Z) (y : ℝ × ℝ) :
    fvn_Psi p P' Z 1 y fvn_Nbad = 0 := by
  unfold fvn_Psi
  rw [ENNReal.div_eq_zero_iff]; left
  have hrec := fva2r_records_rev (fva2d_firstPassageDip hWil) CTE Blu hp0 hp1 hZ one_pos
  rw [← lintegral_zero (μ := P')]
  refine lintegral_congr_ae (hrec.mono fun ω' h => ?_)
  by_cases hs : (y, Z ω') ∈ fvn_StaySet 1
  · obtain ⟨a, ha, ha0, hrecs⟩ := h 1 one_pos
    have ha1 : a < 1 := ha.2
    set w := fvn_win 0 1 (fvn_from y (Z ω'))
    have hw : ∀ v ∈ Icc (0:ℝ) 1, w v = y + Z ω' v := fun v hv => by
      simp only [w, fvn_win_apply, fvn_from, ContinuousMap.add_apply, ContinuousMap.const_apply,
        zero_add, min_eq_left hv.2, max_eq_right hv.1]
    have hwa := hw a ⟨ha0.le, ha1.le⟩
    have hw1 := hw 1 ⟨zero_le_one, le_rfl⟩
    have hr1 := hrecs 1 ⟨ha1, le_rfl⟩
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show (w a).1 < (w 1).1 by
      rw [hwa, hw1]; simp; exact hr1.1)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show (w a).2 < (w 1).2 by
      rw [hwa, hw1]; simp; exact hr1.2)
    have hgood : w ∈ fvn_Egood ((q1 : ℝ), (q2 : ℝ)) := by
      refine ⟨⟨a, ⟨ha0.le, ha1.le⟩, (fvn_param_iff ha1.le).2 fun s hs => ?_, ⟨hq1a.le, hq2a.le⟩⟩,
        ⟨hq1b, hq2b⟩⟩
      rcases eq_or_lt_of_le hs.1 with h' | h'
      · rw [h']
      · rw [hwa, hw s ⟨ha0.le.trans hs.1, hs.2⟩]
        have := hrecs s ⟨h', hs.2⟩
        exact ⟨by simp; linarith [this.1], by simp; linarith [this.2]⟩
    have hN : w ∉ fvn_Nbad := fun hN => (mem_iInter.1 hN (q1, q2)) hgood
    show _ * _ * _ = 0
    rw [show fvn_Nbad.indicator (1 : PathL → ℝ≥0∞) w = 0 from indicator_of_notMem hN _,
      zero_mul, zero_mul]
  · simp [indicator_of_notMem hs]

lemma fvn_win_stop {t u T : ℝ} (ht : 0 ≤ t) (hT : t + u ≤ T) (hu : 0 ≤ u) (w : PathL) :
    fvn_win t u (fvn_stop T w) = fvn_win t u w := by
  ext v <;>
  · simp only [fvn_win_apply, fvn_stop_apply]
    congr 2
    simp only [min_def, max_def]; split_ifs <;> linarith

/-- **The uniform lower bound of the proof of Lemma 12.** -/
theorem fvn_cone_bound (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    (hZ : IsCorrBM P' p Z) (hY : fvn_IsHProc p P' Z P Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 2 ≤ R → ENNReal.ofReal c ≤ P (Y ⁻¹' fvn_A 2 R) := by
  -- the record event at level `z`, measurable at time `2`
  set E : ℚ × ℚ → Set Ω := fun z =>
    (fun ω => fvn_win 1 1 (Y ω)) ⁻¹' fvn_Egood ((z.1 : ℝ), (z.2 : ℝ))
  have hE2 : ∀ z, MeasurableSet[fvn_germSigma Y 2] (E z) := by
    intro z
    have e : E z = (fun ω => fvn_stop 2 (Y ω)) ⁻¹' (fvn_win 1 1 ⁻¹' fvn_Egood ((z.1 : ℝ), (z.2 : ℝ))) := by
      ext ω; simp only [E, mem_preimage, fvn_win_stop zero_le_one (by norm_num : (1:ℝ) + 1 ≤ 2) zero_le_one]
    rw [e]
    exact ⟨_, (fvn_continuous_win 1 1).measurable (fvn_measurableSet_Egood _), rfl⟩
  have hEm : ∀ z, MeasurableSet (E z) := fun z => fvn_germSigma_le hY.meas 2 _ (hE2 z)
  -- a.s. some record event occurs
  have hNull : P ((fun ω => fvn_win 1 1 (Y ω)) ⁻¹' fvn_Nbad) = 0 := by
    have := hY.markov 1 one_pos 1 one_pos univ MeasurableSet.univ _ fvn_measurableSet_Nbad
    rw [univ_inter] at this
    rw [this, Measure.restrict_univ]
    simp [fvn_Psi_Nbad hWil CTE Blu hp0 hp1 hZ]
  have hU : ∃ z, P (E z) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : P (⋃ z, E z) = 0 := measure_iUnion_null hcon
    have : (univ : Set Ω) ⊆ (⋃ z, E z) ∪ (fun ω => fvn_win 1 1 (Y ω)) ⁻¹' fvn_Nbad := by
      intro ω _
      by_cases h : fvn_win 1 1 (Y ω) ∈ fvn_Nbad
      · exact Or.inr h
      · left
        simp only [fvn_Nbad, mem_iInter, mem_compl_iff, not_forall, not_not] at h
        obtain ⟨z, hz⟩ := h
        exact mem_iUnion.2 ⟨z, hz⟩
    have h3 : P univ ≤ P ((⋃ z, E z) ∪ (fun ω => fvn_win 1 1 (Y ω)) ⁻¹' fvn_Nbad) := measure_mono this
    rw [measure_univ] at h3
    have h2 := h3.trans (measure_union_le (⋃ z, E z) ((fun ω => fvn_win 1 1 (Y ω)) ⁻¹' fvn_Nbad))
    rw [h1, hNull, add_zero] at h2
    exact absurd h2 (by simp)
  obtain ⟨z, hz⟩ := hU
  set zr : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))
  -- properties on `E z`
  have hEprop : ∀ᵐ ω ∂P, ω ∈ E z → (0 < zr.1 ∧ 0 < zr.2) ∧ zr.1 < (Y ω 2).1 ∧ zr.2 < (Y ω 2).2 := by
    filter_upwards [hY.path] with ω hω hωE
    obtain ⟨⟨a, ha, -, hle0⟩, h10⟩ := hωE
    have hle : fvn_win 1 1 (Y ω) a ≤ zr := hle0
    have h1 : zr.1 < (fvn_win 1 1 (Y ω) 1).1 ∧ zr.2 < (fvn_win 1 1 (Y ω) 1).2 := h10
    have e1 : fvn_win 1 1 (Y ω) 1 = Y ω 2 := by
      simp only [fvn_win_apply]; norm_num
    have ea : fvn_win 1 1 (Y ω) a = Y ω (1 + a) := by
      simp only [fvn_win_apply, min_eq_left ha.2, max_eq_right ha.1]
    rw [e1] at h1
    rw [ea] at hle
    have hpos := hω.2 (1 + a) (by linarith [ha.1])
    exact ⟨⟨by linarith [hle.1], by linarith [hle.2]⟩, h1⟩
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (fvn_h p (Y ω 2 - zr)) / ENNReal.ofReal (fvn_h p (Y ω 2))
  have hfm : Measurable f := by
    have hm2 : Measurable fun ω => Y ω 2 := (ContinuousMap.measurable_eval 2).comp hY.meas
    exact (ENNReal.measurable_ofReal.comp ((fvn_measurable_h _).comp (hm2.sub measurable_const))).div
      (ENNReal.measurable_ofReal.comp ((fvn_measurable_h _).comp hm2))
  set cz := ∫⁻ ω in E z, f ω ∂P
  have hf1 : ∀ᵐ ω ∂P, ω ∈ E z → f ω ≤ 1 := by
    filter_upwards [hEprop] with ω h hωE
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h hωE
    have hm := fvn_h_mono (p := (p : ℝ)) hp0 hp1 (x := Y ω 2 - zr) (z := zr)
      (by simp; linarith) (by simp; linarith) h1.le h2.le
    rw [sub_add_cancel] at hm
    have hpos := fvn_h_pos hp0 hp1 (x := Y ω 2) (by linarith) (by linarith)
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact ENNReal.ofReal_le_ofReal hm)
  have hcz_pos : cz ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff hfm] at h0
    have : ∀ᵐ ω ∂P.restrict (E z), False := by
      filter_upwards [h0, ae_restrict_mem (hEm z), ae_restrict_of_ae hEprop] with ω h1 h2 h3
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h3 h2
      have hpos := fvn_h_pos hp0 hp1 (x := Y ω 2 - zr) (by simp; linarith) (by simp; linarith)
      have : 0 < f ω := ENNReal.div_pos (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top
      exact this.ne' h1
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at this
    exact hz this
  have hcz_fin : cz ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top P (E z)) ?_
    calc cz ≤ ∫⁻ ω in E z, 1 ∂P :=
          setLIntegral_mono_ae measurable_const.aemeasurable (hf1.mono fun ω h hω => h hω)
      _ = P (E z) := by simp
  refine ⟨cz.toReal, ENNReal.toReal_pos hcz_pos hcz_fin, fun R hR => ?_⟩
  rw [ENNReal.ofReal_toReal hcz_fin]
  -- work with `R' = R + 1 > 2`
  set u := R + 1 - 2
  have hu : 0 < u := by simp only [u]; linarith
  set C := (fun ω => fvn_win 2 u (Y ω)) ⁻¹' fvn_Above zr u
  have hmk := hY.markov 2 two_pos u hu (E z) (hE2 z) _ (fvn_isClosed_Above zr u).measurableSet
  have hlow : cz ≤ P (E z ∩ C) := by
    rw [hmk]
    refine setLIntegral_mono_ae' (hEm z) ?_ |>.trans' le_rfl
    filter_upwards [hEprop] with ω h hωE
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h hωE
    exact fvn_Psi_surv hCK hWKP hp0 hp1 hZ hu h1.le h2.le h3 h4
  refine hlow.trans (measure_mono fun ω hω => ?_)
  obtain ⟨⟨⟨a, ha, hcone, hle⟩, -⟩, hC⟩ := hω
  simp only [mem_preimage]
  rw [fvn_mem_A_iff two_pos hR]
  have ea : fvn_win 1 1 (Y ω) a = Y ω (1 + a) := by
    simp only [fvn_win_apply, min_eq_left ha.2, max_eq_right ha.1]
  refine ⟨1 + a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, fun s hs => ?_⟩
  by_cases hs2 : s ≤ 2
  · have h := (fvn_param_iff ha.2).1 hcone (s - 1) ⟨by linarith [hs.1], by linarith⟩
    rw [ea] at h
    have e : fvn_win 1 1 (Y ω) (s - 1) = Y ω s := by
      simp only [fvn_win_apply, min_eq_left (show s - 1 ≤ 1 by linarith),
        max_eq_right (show (0:ℝ) ≤ s - 1 by linarith [hs.1, ha.1])]
      ring_nf
    rwa [e] at h
  · push Not at hs2
    have h := hC (s - 2) ⟨by linarith, by simp only [u]; linarith [hs.2]⟩
    have e : fvn_win 2 u (Y ω) (s - 2) = Y ω s := by
      simp only [fvn_win_apply, min_eq_left (show s - 2 ≤ u by simp only [u]; linarith [hs.2]),
        max_eq_right (show (0:ℝ) ≤ s - 2 by linarith)]
      ring_nf
    rw [e] at h
    rw [ea] at hle
    exact hle.trans h

end FV
