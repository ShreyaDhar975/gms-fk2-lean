import FV.Open48Cont2
import FV.Open48Cont4

/-!
# FV results 46/48: eq. `ed-density` and eq. `ed-meander-comparison` (tex l.4485–4521)

`fvp_meander_dom`: for every meander law `M̂`, every correlated excursion law `E` of duration
one and every `C > 1` there is `C₁` with
`(M̂|_{γ(−1) ∈ [σ/C, Cσ]²}) ∘ Φ_δ⁻¹ ≤ C₁ δ^{1+μ} · E ∘ stop_{1−δ}⁻¹` for all `δ ∈ (0, 1/2)`.

Proof. Write `a = 1 − δ`. Both sides are carried by paths stopped at `a`. For times
`0 < τ₀ < ⋯ < τ_j = a`, the finite-dimensional law of the left side is (whitened, polar
coordinates) the meander density at times `τ/a`, Brownian-rescaled by `√a`; by the scaling of
the killed heat kernel it is the excursion density at times `τ` times the ratio
`ρ(z_j) = (c/c_ω) a^{λ/2} δ^{1+λ} e^{|z_j|²/(2δ)} / h(z_j)`, a function of the last point only
(`fvp_c_fd_eq`). Hence (`fvp_c_ext`) the left side equals `(E · g(γ(a))) ∘ stop_a⁻¹` with
`g = 1_{box} ρ`, and on the box `ρ ≤ K δ^{1+λ/2}` (`fvp_c_box_bound`), `λ/2 = μ` (`fvp_c_lam`).

Premise used: only `Imported.MeanderFdd` (the premise `WedgeKernelCK` is not needed).
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

open GMS.XA (PathT)

lemma fvp_c_Phi_continuous (δ : ℝ) : Continuous (fvp_Phi δ) := by
  let θ : C(Icc (0 : ℝ) 1, Icc (-1 : ℝ) 1) :=
    ⟨fun s => fvp_negT (min (s : ℝ) (1 - δ) / (1 - δ)), by unfold fvp_negT; fun_prop⟩
  let m : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun x => √(1 - δ) • x, by fun_prop⟩
  have : fvp_Phi δ = fun γ => m.comp (γ.comp θ) := by
    funext γ; ext s <;> rfl
  rw [this]
  exact (ContinuousMap.continuous_postcomp m).comp (ContinuousMap.continuous_precomp θ)

lemma fvp_c_stop_Phi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (γ : PathT) :
    fvt_stop (1 - δ) (fvp_Phi δ γ) = fvp_Phi δ γ := by
  ext s <;>
  · simp only [fvt_stop, fvp_Phi, fvt_clamp, ContinuousMap.comp_apply, ContinuousMap.curry_apply,
      ContinuousMap.coe_mk]
    rw [projIcc_of_mem _ ⟨le_min s.2.1 (by linarith), (min_le_right _ _).trans (by linarith)⟩]
    simp only [min_eq_left (min_le_right (s : ℝ) (1 - δ))]

lemma fvp_c_map_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {h : β → ℝ≥0∞} (hh : Measurable h) :
    (μ.withDensity (h ∘ f)).map f = (μ.map f).withDensity h := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hh hf]
  rfl

lemma fvp_c_negT_one : fvp_negT 1 = fve_B_e := by
  apply Subtype.ext
  simp [fvp_negT, fve_B_e]

/-- **Eq. `ed-meander-comparison`** (with eq. `ed-density`). -/
theorem fvp_meander_dom (hMF : Imported.MeanderFdd) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) : fvp_MeanderDom p hp0 hp1 := by
  intro Mhat hM E hE C hC
  have := hM.1
  obtain ⟨c, hc, hfdd⟩ := hMF p hp0 hp1 Mhat hM
  obtain ⟨K, hK0, hK⟩ := fvp_c_box_bound p hp0 hp1 C hC
  set ω := fvx_omega p with hω_def
  set e := fvx_whiteH p hp0 hp1 with he_def
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  have hω : 0 < ω := by linarith [pi_pos]
  have hcw := fvp_c_cw_pos hω
  have hE' : fvx_IsExc ω 1 one_pos (E.map (fvx_Φ e 1)) := hE
  refine ⟨c / fva_cw ω * K, by positivity, fun δ hδ0 hδ1 => ?_⟩
  have hδ1' : δ < 1 := by linarith
  set a := 1 - δ with ha_def
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by linarith
  set g := fvp_c_g p hp0 hp1 c δ C
  have hg : Measurable g := fvp_c_g_measurable p hp0 hp1 c δ C
  set G : fvx_E 1 → ℝ≥0∞ := fun w => g (fvx_ev one_pos a w)
  have hPhi : Measurable (fvp_Phi δ) := (fvp_c_Phi_continuous δ).measurable
  set S := {γ : PathT | γ fve_B_e ∈ fvp_box (fve_B_sig δ) C}
  have heq : (Mhat.restrict S).map (fvp_Phi δ) = (E.withDensity G).map (fvt_stop a) := by
    refine fvp_c_ext ha0 ha1 _ _ ?_ ?_ ?_
    · rw [Measure.map_map (fvt_stop_measurable a) hPhi]
      congr 1
      funext γ
      exact fvp_c_stop_Phi hδ0 hδ1' γ
    · rw [Measure.map_map (fvt_stop_measurable a) (fvt_stop_measurable a)]
      congr 1
      funext w
      exact fvt_stop_stop le_rfl w
    · intro j τ hτ hτ0 hτl
      have hτle : ∀ i, τ i ≤ a := fun i => hτl ▸ hτ.monotone (Fin.le_last i)
      have hτpos : ∀ i, 0 < τ i := fun i => lt_of_lt_of_le hτ0 (hτ.monotone (Fin.zero_le i))
      set τ' : Fin (j + 1) → ℝ := fun i => τ i / a with hτ'_def
      have hτ' : StrictMono τ' := fun i k h => div_lt_div_of_pos_right (hτ h) ha0
      have hτ'0 : 0 < τ' 0 := div_pos hτ0 ha0
      have hτ'l : τ' (Fin.last j) = 1 := by simp only [τ', hτl, div_self ha0.ne']
      set M : PathT → (Fin (j + 1) → ℝ × ℝ) := fun γ i => e (γ (fvp_negT (τ' i)))
      have hMm : Measurable M := Measurable.of_eval fun i =>
        e.continuous.measurable.comp (continuous_eval_const _).measurable
      have hMlaw : Mhat.map M = fvp_meLaw ω c τ' := hfdd j τ' hτ' hτ'0 hτ'l
      set Sb := {z : Fin (j + 1) → ℝ × ℝ | e.symm (z (Fin.last j)) ∈ fvp_box (fve_B_sig δ) C}
      have hSb : MeasurableSet Sb := (fvp_c_box_closed _ _).measurableSet.preimage
        (e.symm.continuous.measurable.comp (measurable_pi_apply _))
      have hΛ := fvp_c_Lam_measurable e (√a) j
      have hfd := fvp_c_fdd_measurable τ
      have hL : ((Mhat.restrict S).map (fvp_Phi δ)).map (fvp_c_fdd τ) =
          ((fvp_meLaw ω c τ').restrict Sb).map (fvp_c_Lam e (√a)) := by
        rw [Measure.map_map hfd hPhi, ← hMlaw, Measure.restrict_map hMm hSb,
          Measure.map_map hΛ hMm]
        have hS : M ⁻¹' Sb = S := by
          ext γ
          simp only [M, Sb, S, mem_preimage, mem_ofPred_eq, hτ'l, fvp_c_negT_one,
            Homeomorph.symm_apply_apply]
        rw [hS]
        congr 1
        funext γ i
        simp only [Function.comp_apply, fvp_c_fdd, fvp_c_Lam, M, Homeomorph.symm_apply_apply,
          fvx_ev, fvp_Phi, ContinuousMap.coe_mk, τ']
        rw [projIcc_of_mem _ ⟨(hτpos i).le, (hτle i).trans ha1⟩, min_eq_left (hτle i)]
      have hR : ((E.withDensity G).map (fvt_stop a)).map (fvp_c_fdd τ) =
          ((fvx_excLaw ω 1 τ).map (fvp_c_Psi e)).withDensity
            (fun z => g (z (Fin.last j))) := by
        rw [Measure.map_map hfd (fvt_stop_measurable a)]
        have h1 : fvp_c_fdd τ ∘ fvt_stop a = fvp_c_fdd τ := by
          funext w i
          simp only [Function.comp_apply, fvp_c_fdd, fvx_ev, fvt_stop, fvt_clamp,
            ContinuousMap.comp_apply, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
          congr 1
          apply Subtype.ext
          rw [projIcc_of_mem _ ⟨(hτpos i).le, (hτle i).trans ha1⟩, Subtype.coe_mk,
            min_eq_left (hτle i), projIcc_of_mem _ ⟨(hτpos i).le, (hτle i).trans ha1⟩]
        have h2 : G = (fun z : Fin (j + 1) → ℝ × ℝ => g (z (Fin.last j))) ∘ fvp_c_fdd τ := by
          funext w
          simp only [G, Function.comp_apply, fvp_c_fdd, hτl]
        rw [h1, h2, fvp_c_map_withDensity E hfd
          (h := fun z : Fin (j + 1) → ℝ × ℝ => g (z (Fin.last j))) (hg.comp (measurable_pi_apply _))]
        congr 1
        have hx := hE'.2 j τ hτ hτ0 (by rw [hτl]; linarith)
        change (E.map (fvx_Φ e 1)).map (fvp_c_fdd τ) = _ at hx
        rw [← hx, Measure.map_map hfd (fvx_Φ_continuous e 1).measurable,
          Measure.map_map (fvp_c_Psi_measurable e j) (hfd.comp (fvx_Φ_continuous e 1).measurable)]
        congr 1
        funext w i
        simp only [Function.comp_apply, fvp_c_Psi, fvp_c_fdd, fvx_ev_Φ,
          Homeomorph.symm_apply_apply]
      rw [hL, hR]
      exact fvp_c_fd_eq p hp0 hp1 c hc δ hδ0 hδ1' C τ hτ hτ0 hτl
  rw [heq]
  set k := ENNReal.ofReal (c / fva_cw ω * K * δ ^ (1 + GMS.coneMu p))
  have hGk : ∀ w, G w ≤ k := by
    intro w
    simp only [G, g, fvp_c_g]
    by_cases hx : fvx_ev one_pos a w ∈
        {x : ℝ × ℝ | (√(1 - δ))⁻¹ • x ∈ fvp_box (fve_B_sig δ) C}
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := hK δ hδ0 hδ1' _ hx
      have hb' : fva_lam ω / 2 = GMS.coneMu p := by
        rw [fvp_c_lam p hp0 hp1]; ring
      rw [hb'] at hb
      unfold fvp_c_rho
      have hcc : 0 ≤ c / fva_cw ω := by positivity
      calc c / fva_cw ω * √(1 - δ) ^ fva_lam ω * δ ^ (1 + fva_lam ω) *
            rexp ((polarCoord (e (fvx_ev one_pos a w))).1 ^ 2 / (2 * δ)) /
            fva_hpol ω (polarCoord (e (fvx_ev one_pos a w))).1
              (polarCoord (e (fvx_ev one_pos a w))).2
          = c / fva_cw ω * (√(1 - δ) ^ fva_lam ω * δ ^ (1 + fva_lam ω) *
            rexp ((polarCoord (e (fvx_ev one_pos a w))).1 ^ 2 / (2 * δ)) /
            fva_hpol ω (polarCoord (e (fvx_ev one_pos a w))).1
              (polarCoord (e (fvx_ev one_pos a w))).2) := by ring
        _ ≤ c / fva_cw ω * (K * δ ^ (1 + GMS.coneMu p)) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  calc (E.withDensity G).map (fvt_stop a)
      ≤ (E.withDensity fun _ => k).map (fvt_stop a) :=
        Measure.map_mono (withDensity_mono (Eventually.of_forall hGk)) (fvt_stop_measurable a)
    _ = k • E.map (fvt_stop a) := by
        rw [withDensity_const, Measure.map_smul _ (fvt_stop_measurable a).aemeasurable]

end FV
