import FV.NearFullGermA

/-!
# FV Lemma 11: the zero–one law for the germ σ-field (tex l.1047–1061)

`fvn_germ_trivial`: the completed germ σ-field of the process `Y` of Lemma 11 is trivial.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## Bounds for `fvn_D` -/

lemma fvn_qup_integrable (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {s : ℝ} (hs : 0 < s) {x : ℝ × ℝ} (hx : x ∈ fva2i_W ω) :
    Integrable (fun q => fvn_qupP ω s x q * q.1) (fva2e_polar ω) ∧
      ∀ᵐ q ∂(fva2e_polar ω), 0 ≤ fvn_qupP ω s x q * q.1 := by
  have h0 : ∀ᵐ q ∂(fva2e_polar ω), 0 ≤ fvn_qupP ω s x q * q.1 := by
    filter_upwards [fva2e_polar_ae ω] with q hq
    have h1 := (hCK ω hω1 hω2).1 s hs x q hx hq
    have h2 := fva2b_hpol_pos ω hω1 hω2 _ _ hq.1 hq.2
    have h3 := fva2b_hpol_pos ω hω1 hω2 _ _ hx.1 hx.2
    have h4 : 0 < q.1 := hq.1
    simp only [fvn_qupP]; positivity
  refine ⟨⟨fvn_qup_aesm ω hω1 hω2 _ hs _ hx.1.le, ?_⟩, h0⟩
  rw [hasFiniteIntegral_iff_ofReal h0, fvn_qup_mass hCK ω hω1 hω2 _ hs _ hx]
  exact ENNReal.one_lt_top

lemma fvn_k_integrable (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) {t : ℝ} (ht : 0 < t) :
    Integrable (fun q : ℝ × ℝ => fvn_k ω t q * q.1) (fva2e_polar ω) ∧
      ∀ᵐ q ∂(fva2e_polar ω), 0 ≤ fvn_k ω t q * q.1 := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  refine ⟨Integrable.of_integral_ne_zero (by rw [fvn_k_mass ω hω1 hω2 t ht]; exact one_ne_zero), ?_⟩
  filter_upwards [fva2e_polar_ae ω] with q hq
  have h2 := fva2b_hpol_pos ω hω1 hω2 _ _ hq.1 hq.2
  have h4 : 0 < q.1 := hq.1
  have := fva2e_cw_pos ω hω0 (by linarith)
  simp only [fvn_k, fva2e_g]; positivity

lemma fvn_D_eq (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {x : ℝ × ℝ} (hx : x ∈ fva2i_W ω) :
    fvn_D ω t s x = ENNReal.ofReal
      (∫ q, |fvn_qupP ω s x q * q.1 - fvn_k ω t q * q.1| ∂(fva2e_polar ω)) := by
  have h1 := fvn_qup_integrable hCK ω hω1 hω2 hs hx
  have h2 := fvn_k_integrable ω hω1 hω2 ht
  have := ofReal_integral_eq_lintegral_ofReal (h1.1.sub h2.1).abs
    (Eventually.of_forall fun _ => abs_nonneg _)
  simp only [Pi.sub_apply] at this
  rw [this]; rfl

lemma fvn_D_le_two (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {x : ℝ × ℝ} (hx : x ∈ fva2i_W ω) :
    fvn_D ω t s x ≤ 2 := by
  have h1 := fvn_qup_integrable hCK ω hω1 hω2 hs hx
  have h2 := fvn_k_integrable ω hω1 hω2 ht
  have hk1 : ∫⁻ q, ENNReal.ofReal (fvn_k ω t q * q.1) ∂(fva2e_polar ω) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal h2.1 h2.2, fvn_k_mass ω hω1 hω2 t ht,
      ENNReal.ofReal_one]
  calc fvn_D ω t s x ≤ ∫⁻ q, (ENNReal.ofReal (fvn_qupP ω s x q * q.1) +
        ENNReal.ofReal (fvn_k ω t q * q.1)) ∂(fva2e_polar ω) := by
        refine lintegral_mono_ae ((h1.2.and h2.2).mono fun q hq => ?_)
        rw [← ENNReal.ofReal_add hq.1 hq.2]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
    _ = 1 + 1 := by
        rw [lintegral_add_right _ (fvn_measurable_k ω t).ennreal_ofReal, hk1,
          fvn_qup_mass hCK ω hω1 hω2 _ hs _ hx]
    _ = 2 := one_add_one_eq_two

variable {p : unitInterval} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

lemma fvn_D_aemeas (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hY : fvn_IsHProc p P' Z P Y)
    {ε t s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    AEMeasurable (fun ω => fvn_D (fva9_om p) t s (fvn_pol p (Y ω ε))) P := by
  obtain ⟨g, hg, hgD⟩ := fvn_D_measurable (fva9_om p) (fva9_om_gt hp0 hp1) (fva9_om_lt hp0 hp1) t s hs
  refine ⟨fun ω => g (fvn_pol p (Y ω ε)), hg.comp ((fvn_measurable_pol _).comp
    ((ContinuousMap.measurable_eval ε).comp hY.meas)), ?_⟩
  filter_upwards [hY.path] with ω hω
  have hy := (hω.2 ε hε)
  exact hgD _ (fvn_pol_mem hp0 hp1 hy.1 hy.2).1

/-! ## Independence of the germ from window events -/

/-- Every set of the completed germ σ-field is independent of every window event after a
positive time. -/
theorem fvn_indep_win (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    (hZ : IsCorrBM P' p Z) (hY : fvn_IsHProc p P' Z P Y) {A : Set Ω}
    (hA : ∀ ε > 0, ∃ B, MeasurableSet[fvn_germSigma Y ε] B ∧ A =ᵐ[P] B)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {S : Set PathL} (hS : MeasurableSet S) :
    P (A ∩ (fun ω => fvn_win t u (Y ω)) ⁻¹' S) = P A * P ((fun ω => fvn_win t u (Y ω)) ⁻¹' S) := by
  set C := (fun ω => fvn_win t u (Y ω)) ⁻¹' S
  set ω₀ := fva9_om (p : ℝ)
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  set e : ℕ → ℝ := fun n => t / ((n : ℝ) + 2)
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have het : ∀ n, e n < t := fun n => by
    simp only [e]; rw [div_lt_iff₀ (by positivity)]; nlinarith [n.cast_nonneg (α := ℝ)]
  have hetend : Tendsto e atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop t
  choose B hBm hBA using fun n => hA (e n) (he0 n)
  set D : ℕ → Ω → ℝ≥0∞ := fun n ω => fvn_D ω₀ t (t - e n) (fvn_pol p (Y ω (e n)))
  set J : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, D n ω ∂P
  have hJ : Tendsto J atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := P) (F := D) (f := fun _ => 0)
      (fun _ => 2) (fun n => fvn_D_aemeas hp0 hp1 hY (he0 n) (by linarith [het n]))
      (fun n => by
        filter_upwards [hY.path] with ω hω
        have hy := hω.2 (e n) (he0 n)
        exact fvn_D_le_two hCK ω₀ hω1 hω2 ht (by linarith [het n]) (fvn_pol_mem hp0 hp1 hy.1 hy.2))
      (by simp) ?_
    · simpa using this
    filter_upwards [hY.path] with ω hω
    have hX : ∀ n, fvn_pol p (Y ω (e n)) ∈ fva2i_W ω₀ := fun n =>
      fvn_pol_mem hp0 hp1 (hω.2 (e n) (he0 n)).1 (hω.2 (e n) (he0 n)).2
    have hT : Continuous fun v : ℝ × ℝ => fva9_rad (fva9_T p v) := by
      unfold fva9_rad fva9_T; fun_prop
    have hX1 : Tendsto (fun n => (fvn_pol p (Y ω (e n))).1) atTop (𝓝 0) := by
      have h := ((hT.comp (Y ω).continuous).tendsto 0).comp hetend
      have h0 : fva9_rad (fva9_T p (Y ω 0)) = 0 := by
        rw [hω.1 0 le_rfl]; simp [fva9_rad, fva9_T]
      simp only [Function.comp_def] at h
      rw [h0] at h
      exact h
    have hs : Tendsto (fun n => t - e n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hetend
    have htv := fvn_tv hCK ω₀ hω1 hω2 ht (fun n => t - e n) (fun n => fvn_pol p (Y ω (e n)))
      hs (Eventually.of_forall hX) hX1
    have := (ENNReal.continuous_ofReal.tendsto 0).comp htv
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, D]
    rw [fvn_D_eq hCK ω₀ hω1 hω2 ht (by linarith [het n]) (hX n)]
  have hPB : ∀ n, P (B n) = P A := fun n => measure_congr (hBA n).symm
  have hPBC : ∀ n, P (B n ∩ C) = P (A ∩ C) := fun n =>
    measure_congr ((hBA n).symm.inter EventuallyEqSet.rfl)
  have hDle : ∀ n, ∫⁻ ω in B n, D n ω ∂P ≤ J n := fun n => setLIntegral_le_lintegral _ _
  have hlim : Tendsto (fun n => P A * P C + J n) atTop (𝓝 (P A * P C)) := by
    simpa using (tendsto_const_nhds (x := P A * P C)).add hJ
  have hlim' : Tendsto (fun n => P (A ∩ C) + J n) atTop (𝓝 (P (A ∩ C))) := by
    simpa using (tendsto_const_nhds (x := P (A ∩ C))).add hJ
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (ge_of_tendsto' hlim' fun n => ?_)
  · have h := (fvn_tv_ineq hCK hWKP hp0 hp1 hZ hY (he0 n) (het n) hu (hBm n) hS).1
    rw [hPB, hPBC] at h
    exact h.trans (add_le_add le_rfl (hDle n))
  · have h := (fvn_tv_ineq hCK hWKP hp0 hp1 hZ hY (he0 n) (het n) hu (hBm n) hS).2
    rw [hPB, hPBC] at h
    exact h.trans (add_le_add le_rfl (hDle n))

/-! ## The generated σ-field -/

lemma fvn_win_reparam {a a' u u' : ℝ} (h1 : a' ≤ a) (h2 : a + u ≤ a' + u') (hu : 0 ≤ u)
    (w : PathL) :
    fvn_win a u w = (fvn_win a' u' w).comp ⟨fun v => (a - a') + max 0 (min v u), by fun_prop⟩ := by
  ext v <;>
  · simp only [fvn_win_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 2
    have : max 0 (min (a - a' + max 0 (min v u)) u') = a - a' + max 0 (min v u) := by
      simp only [min_def, max_def]; split_ifs <;> linarith
    rw [this]; ring

/-- The window σ-fields `σ(Y(s) : 1/(n+1) ≤ s ≤ 1/(n+1) + n + 1)`. -/
def fvn_mwin {Ω : Type*} (Y : Ω → PathL) (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => fvn_win (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (Y ω)) inferInstance

lemma fvn_mwin_mono {Ω : Type*} (Y : Ω → PathL) : Monotone (fvn_mwin Y) := by
  intro n n' hnn
  have hn : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  have h1 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1 / ((n : ℝ) + 1) + ((n : ℝ) + 1) ≤ 1 / ((n' : ℝ) + 1) + ((n' : ℝ) + 1) := by
    rcases eq_or_lt_of_le hnn with h | h
    · subst h; rfl
    · have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have : (0:ℝ) ≤ 1 / ((n' : ℝ) + 1) := by positivity
      linarith
  have e : (fun ω => fvn_win (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (Y ω)) =
      (fun w : PathL => w.comp ⟨fun v => (1 / ((n : ℝ) + 1) - 1 / ((n' : ℝ) + 1)) +
        max 0 (min v ((n : ℝ) + 1)), by fun_prop⟩) ∘
      (fun ω => fvn_win (1 / ((n' : ℝ) + 1)) ((n' : ℝ) + 1) (Y ω)) := by
    funext ω; exact fvn_win_reparam h1 h2 (by positivity) _
  unfold fvn_mwin
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (ContinuousMap.continuous_precomp _).measurable.comap_le

lemma fvn_germSigma_one_le {Ω : Type*} (Y : Ω → PathL) :
    fvn_germSigma Y 1 ≤ ⨆ n, fvn_mwin Y n := by
  set ψ : C(ℝ, ℝ) := ⟨fun v => max 0 (min v 1), by fun_prop⟩
  set f : ℕ → Ω → PathL := fun n ω =>
    (fvn_win (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (Y ω)).comp ψ
  have hf : ∀ n, Measurable[⨆ n, fvn_mwin Y n] (f n) := by
    intro n
    have : Measurable[fvn_mwin Y n] (f n) :=
      (ContinuousMap.continuous_precomp ψ).measurable.comp (comap_measurable _)
    exact this.mono (le_iSup (fvn_mwin Y) n) le_rfl
  have hlim : Tendsto f atTop (𝓝 fun ω => fvn_stop 1 (Y ω)) := by
    rw [tendsto_pi_nhds]
    intro ω
    have e : ∀ n, f n ω = (Y ω).comp (ContinuousMap.const ℝ (1 / ((n : ℝ) + 1)) + ψ) := by
      intro n; ext v <;>
      · simp only [f, ψ, fvn_win_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          ContinuousMap.add_apply, ContinuousMap.const_apply]
        congr 2
        have hn : (0:ℝ) ≤ n := n.cast_nonneg
        have : max 0 (min (max 0 (min v 1)) ((n : ℝ) + 1)) = max 0 (min v 1) := by
          simp only [min_def, max_def]; split_ifs <;> linarith
        rw [this]
    simp_rw [e]
    have hc : Tendsto (fun n : ℕ => ContinuousMap.const ℝ (1 / ((n : ℝ) + 1)) + ψ) atTop
        (𝓝 (ContinuousMap.const ℝ (0:ℝ) + ψ)) :=
      ((ContinuousMap.continuous_const'.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).add
        tendsto_const_nhds
    have := ((ContinuousMap.continuous_postcomp (Y ω)).tendsto _).comp hc
    have e0 : (Y ω).comp (ContinuousMap.const ℝ (0:ℝ) + ψ) = fvn_stop 1 (Y ω) := by
      ext v <;> simp [fvn_stop_apply, ψ]
    rw [e0] at this
    exact this
  have hm := @measurable_of_tendsto_metrizable Ω PathL (⨆ n, fvn_mwin Y n) _ _ _ _ _ _ hf hlim
  exact hm.comap_le

/-- **Lemma `lem:blc-h-transform`, germ triviality**: the completed germ σ-field of `Y` is
trivial. -/
theorem fvn_germ_trivial (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    (hZ : IsCorrBM P' p Z) (hY : fvn_IsHProc p P' Z P Y) : fvn_GermTrivial P Y := by
  intro A hA
  obtain ⟨B1, hB1m, hB1A⟩ := hA 1 one_pos
  have hle : ∀ n, fvn_mwin Y n ≤ ‹MeasurableSpace Ω› := fun n =>
    ((fvn_continuous_win _ _).measurable.comp hY.meas).comap_le
  have hB1 : MeasurableSet B1 := fvn_germSigma_le hY.meas 1 B1 hB1m
  have hind : Indep (⨆ n, fvn_mwin Y n) (generateFrom {B1}) P := by
    refine indep_iSup_of_directed_le (fun n => ?_) hle
      (generateFrom_le fun s hs => by rw [mem_singleton_iff.1 hs]; exact hB1)
      (fvn_mwin_mono Y).directed_le
    refine IndepSets.indep (hle n) (generateFrom_le fun s hs => by rw [mem_singleton_iff.1 hs]; exact hB1)
      (p1 := {s | MeasurableSet[fvn_mwin Y n] s}) (fun s hs t ht _ => @MeasurableSet.inter Ω (fvn_mwin Y n) s t hs ht)
      (IsPiSystem.singleton B1)
      (@generateFrom_measurableSet Ω (fvn_mwin Y n)).symm rfl ?_
    rw [IndepSets_iff]
    intro s1 s2 hs1 hs2
    rw [mem_singleton_iff.1 hs2]
    obtain ⟨S', hS', rfl⟩ := hs1
    have h := fvn_indep_win hCK hWKP hp0 hp1 hZ hY hA (t := 1 / ((n : ℝ) + 1)) (u := (n : ℝ) + 1)
      (by positivity) (by positivity) hS'
    rw [inter_comm, measure_congr (hB1A.symm.inter EventuallyEqSet.rfl), h,
      measure_congr hB1A, mul_comm]
  have hB1s : MeasurableSet[⨆ n, fvn_mwin Y n] B1 := fvn_germSigma_one_le Y B1 hB1m
  have h := (Indep_iff _ _ _).1 hind B1 B1 hB1s (measurableSet_generateFrom rfl)
  rw [inter_self] at h
  rw [measure_congr hB1A]
  rcases eq_or_ne (P B1) 0 with h0 | h0
  · exact Or.inl h0
  · right
    have htop : P B1 ≠ ∞ := measure_ne_top _ _
    have : P B1 * 1 = P B1 * P B1 := by rw [mul_one]; exact h
    exact ((ENNReal.mul_right_inj h0 htop).1 this).symm
end FV
