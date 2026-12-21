import FV.Open48AC1

/-!
# FV result 48, item (2): subsequential limits of `W_n` under `ℚ_n` are `≪ E` — top file

Proof of Prop. `fv-transfer` (l.4686-4778), item (2), with result 46 (`fvt_Stmt46`) as a
hypothesis.

Route (a direct closed-set version of the paper's argument, combining `lem:bi-mixtures` with
the coupling step): let `A` be `E`-null and Borel, `F ⊆ A` closed, `q > 0`.
* Prop. 38 (`h38`) gives the good event `G_n = fvu_G n ξ a ε₁ a'` with `ℚ_n(G_nᶜ) ≤ q`
  eventually (`fvu_Q_Gc`).
* `fvp_m_comp` (results 46 + 37): some thickening `F^δ` has mass `≤ q` under every
  small-boundary component law `fvu_nu p ξ ε₁ M l` with `M ≥ M₀`, `l` admissible.
* The mixture decomposition (`fvu_mixture` via `fvu_mix_bound`) gives
  `ℚ_n(G_n ∩ {V_n ∈ F^δ}) ≤ q` for large `n` (as `M ≥ 2n - r_n ≥ n`).
* The coupling eq. `fv-path-coupling` (`fvu_coupling`) gives
  `ℚ_n(G_n ∩ {‖W_n - V_n‖_∞ > δ/2}) ≤ q` for large `n`.
* Hence `ℚ_n(W_n ∈ F^{δ/2}) ≤ 3q` eventually, and testing the weak convergence along `φ`
  against the thickened indicator of `F` gives `P(F) ≤ 3q`. Inner regularity: `P(A) = 0`.

`fvp_item2'` discharges Prop. 38, the block modulus (result 37) and the polynomial lower bound
on `P(E_n)` exactly as `fvt_result48_tight'`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- **Result 48, item (2)**: every subsequential limit of the laws of `W_n` under `ℚ_n` is
absolutely continuous with respect to the excursion law `E` (given result 46). -/
theorem fvp_item2 (p : unitInterval) {ξ : ℝ} (hp0 : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1/2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (h46 : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁)
    (h38 : fvu_Hyp38 p ξ)
    (hB : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvu_BlockOsc p ξ ε₀ ε₁)
    (hEn : ∃ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (n : ℝ) ^ (-B) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal)
    (E : Measure (fvx_E 1)) (hE : fvt_IsE p hp0 hp1 E) :
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure (fvx_E 1),
      fvt_ConvTo (fun j => fvt_Q p (φ j)) (fun j => fvt_W (φ j)) (P : Measure (fvx_E 1)) →
      (P : Measure (fvx_E 1)) ≪ E := by
  intro φ hφ P hP
  have : ∀ n, IsFiniteMeasure (fvt_Q p n) := fun n => by rw [fvt_Q]; infer_instance
  have key : ∀ F : Set (fvx_E 1), IsClosed F → E F = 0 → ∀ q : ℝ, 0 < q →
      (P : Measure (fvx_E 1)) F ≤ ENNReal.ofReal (3 * q) := by
    intro F hF hEF q hq
    obtain ⟨a, ε₁, a', ha, hε₁, ha', hev⟩ := h38 q hq
    obtain ⟨m, M₀, hM₀⟩ := fvp_m_comp p hp0 hp1 (h46 (a' / 2) ε₁ (by linarith) hε₁)
      (hB (a' / 2) ε₁ (by linarith) hε₁) E hE hF hEF hq
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδdef
    have hδ : 0 < δ := by positivity
    have hδ2 : 0 < δ / 2 := by linarith
    have hc := ENNReal.tendsto_nhds_zero.1
      (fvu_coupling p hξ0 hξ1 hEn hB a ε₁ a' hε₁ ha' (δ / 2) hδ2)
      (ENNReal.ofReal q) (by simp; linarith)
    obtain ⟨n₀, hn₀⟩ := (hev.and hc).exists_forall_of_atTop
    have hbound : ∀ n, max n₀ (max M₀ 1) ≤ n →
        fvt_Q p n {X | fvt_W n X ∈ Metric.thickening (δ / 2) F} ≤ ENNReal.ofReal (3 * q) := by
      intro n hn
      obtain ⟨h1, h2⟩ := hn₀ n (le_of_max_le_left hn)
      have hnM : M₀ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
      have hn1 : 1 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
      set G := fvu_G n ξ a ε₁ a'
      set U := Metric.thickening δ F
      have hU : MeasurableSet U := Metric.isOpen_thickening.measurableSet
      have hsub : {X | fvt_W n X ∈ Metric.thickening (δ / 2) F} ⊆ Gᶜ ∪
          (G ∩ {X | ∃ s, δ / 2 < ‖fvt_W n X s - fvu_V n ξ a X s‖}) ∪
          (G ∩ fvu_V n ξ a ⁻¹' U) := by
        intro X hX
        by_cases hG : X ∈ G
        · by_cases hD : ∃ s, δ / 2 < ‖fvt_W n X s - fvu_V n ξ a X s‖
          · exact Or.inl (Or.inr ⟨hG, hD⟩)
          · refine Or.inr ⟨hG, ?_⟩
            push Not at hD
            obtain ⟨z, hz, hWz⟩ := Metric.mem_thickening_iff.1 hX
            have hVW : dist (fvu_V n ξ a X) (fvt_W n X) ≤ δ / 2 := by
              rw [ContinuousMap.dist_le hδ2.le]
              intro s
              rw [dist_eq_norm, norm_sub_rev]
              exact hD s
            show fvu_V n ξ a X ∈ Metric.thickening δ F
            exact Metric.mem_thickening_iff.2 ⟨z, hz, by
              linarith [dist_triangle (fvu_V n ξ a X) (fvt_W n X) z]⟩
        · exact Or.inl (Or.inl hG)
      have hmix : fvt_Q p n (G ∩ fvu_V n ξ a ⁻¹' U) ≤ ENNReal.ofReal q := by
        rw [fvu_Q_G]
        have hb := fvu_mix_bound p hn1 ξ a ε₁ a' hU (ENNReal.ofReal q)
          (fun M l h1 h2 h4 h5 _ => by
            refine hM₀ M l ?_ (fvu_lOK_of hξ0.le ha' h2 h4 h5)
            have := fvu_r_le hξ0 hξ1.le n
            omega)
        have hGE : mu p G ≤ mu p (GMS.FK2.EmptyEvent n) := measure_mono inter_subset_left
        calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p (G ∩ fvu_V n ξ a ⁻¹' U)
            ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * (ENNReal.ofReal q * mu p G) := by gcongr
          _ ≤ ENNReal.ofReal q := by
              rw [mul_comm (ENNReal.ofReal _), ← mul_assoc]
              by_cases hE0 : mu p (GMS.FK2.EmptyEvent n) = 0
              · have : mu p G = 0 := le_antisymm (hGE.trans hE0.le) bot_le
                simp [this]
              calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p G * ENNReal.ofReal q
                  ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p (GMS.FK2.EmptyEvent n) *
                      ENNReal.ofReal q := by gcongr
                _ = _ := by rw [ENNReal.inv_mul_cancel hE0 (measure_ne_top _ _), one_mul]
      calc _ ≤ _ := measure_mono hsub
        _ ≤ _ := measure_union_le _ _
        _ ≤ fvt_Q p n Gᶜ + fvt_Q p n (G ∩ {X | ∃ s, δ / 2 < ‖fvt_W n X s - fvu_V n ξ a X s‖})
              + fvt_Q p n (G ∩ fvu_V n ξ a ⁻¹' U) :=
            add_le_add_left (measure_union_le _ _) _
        _ ≤ ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q :=
            add_le_add (add_le_add (fvu_Q_Gc p h1) h2) hmix
        _ = ENNReal.ofReal (3 * q) := by
            rw [← ENNReal.ofReal_add hq.le hq.le, ← ENNReal.ofReal_add (by linarith) hq.le]
            ring_nf
    set g := thickenedIndicator hδ2 F
    have hlim := fvp_m_lint (fun j => fvt_Q p (φ j)) (fun j => fvt_W (φ j))
      (fun j => fvu_W_meas _) (P : Measure (fvx_E 1)) hP g
    have hgm : Measurable fun x => (g x : ℝ≥0∞) :=
      (ENNReal.continuous_coe.comp g.continuous).measurable
    have hPF : (P : Measure (fvx_E 1)) F ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂(P : Measure (fvx_E 1)) := by
      calc (P : Measure (fvx_E 1)) F = ∫⁻ x in F, 1 ∂(P : Measure (fvx_E 1)) := by simp
        _ ≤ ∫⁻ x in F, (g x : ℝ≥0∞) ∂(P : Measure (fvx_E 1)) :=
            setLIntegral_mono hgm fun x hx => by
              simp [g, thickenedIndicator_one hδ2 F hx]
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hev2 : ∀ᶠ j in atTop, ∫⁻ ω, (g (fvt_W (φ j) ω) : ℝ≥0∞) ∂(fvt_Q p (φ j)) ≤
        ENNReal.ofReal (3 * q) := by
      filter_upwards [eventually_ge_atTop (max n₀ (max M₀ 1))] with j hj
      have hn := hj.trans (hφ.id_le j)
      have hTm : MeasurableSet {X | fvt_W (φ j) X ∈ Metric.thickening (δ / 2) F} :=
        fvu_W_meas _ Metric.isOpen_thickening.measurableSet
      calc ∫⁻ ω, (g (fvt_W (φ j) ω) : ℝ≥0∞) ∂(fvt_Q p (φ j))
          ≤ ∫⁻ ω, {X | fvt_W (φ j) X ∈ Metric.thickening (δ / 2) F}.indicator 1 ω
              ∂(fvt_Q p (φ j)) := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : fvt_W (φ j) ω ∈ Metric.thickening (δ / 2) F
            · rw [indicator_of_mem (by exact hω)]
              have := thickenedIndicator_le_one hδ2 F (fvt_W (φ j) ω)
              simp only [Pi.one_apply]
              exact_mod_cast this
            · rw [indicator_of_notMem (by exact hω), thickenedIndicator_zero hδ2 F hω]
              simp
        _ = _ := lintegral_indicator_one hTm
        _ ≤ _ := hbound _ hn
    exact hPF.trans (le_of_tendsto hlim hev2)
  have hmeas : ∀ A : Set (fvx_E 1), MeasurableSet A → E A = 0 →
      (P : Measure (fvx_E 1)) A = 0 := by
    intro A hA hEA
    by_contra hne
    have ht : 0 < ((P : Measure (fvx_E 1)) A).toReal :=
      ENNReal.toReal_pos hne (measure_ne_top _ _)
    set t := ((P : Measure (fvx_E 1)) A).toReal
    have hle : (P : Measure (fvx_E 1)) A ≤ ENNReal.ofReal (t / 2) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) hlt
      have := key F hFc (measure_mono_null hFA hEA) (t / 6) (by linarith)
      rw [show 3 * (t / 6) = t / 2 by ring] at this
      exact absurd this (not_le.2 hF)
    have hlt : ENNReal.ofReal (t / 2) < (P : Measure (fvx_E 1)) A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P : Measure (fvx_E 1)) A)]
      exact (ENNReal.ofReal_lt_ofReal_iff ht).2 (by linarith)
    exact lt_irrefl _ (hle.trans_lt hlt)
  intro A hEA
  obtain ⟨B, hAB, hB, hEB⟩ := exists_measurable_superset_of_null hEA
  exact measure_mono_null hAB (hmeas B hB hEB)

/-- Result 48, item (2), with Prop. 38, the block modulus (result 37) and the lower bound on
`P(E_n)` discharged from the library's premises as in `fvt_result48_tight'`. Remaining
hypotheses: result 46 (`h46`) and Lemma 39's centered estimate `fvl_l_Centered p`. -/
theorem fvp_item2' (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity)
    (hR : Imported.SheffieldReroot) (RT : GMS.Imported.RenewalTauberian)
    (NotMin : GMS.Imported.BMNotAtMin) (hM : GMS.FK2.Imported.ZMarkovHeatKernel)
    (p : unitInterval) {ν ξ : ℝ} {ψ₀ : ℝ → ℝ} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hν1 : 1 - GMS.coneMu p < ν) (hν2 : ν < 1 / 2) (hνξ : 2 * ν < ξ) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (hψ : fve_Psi0 p ψ₀) (hC : fvl_l_Centered p)
    (h46 : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁)
    (E : Measure (fvx_E 1)) (hE : fvt_IsE p hp0 hp1 E) :
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure (fvx_E 1),
      fvt_ConvTo (fun j => fvt_Q p (φ j)) (fun j => fvt_W (φ j)) (P : Measure (fvx_E 1)) →
      (P : Measure (fvx_E 1)) ≪ E := by
  refine fvp_item2 p hp0 hp1 hξ0 hξ1 h46
    (fvl_large_block' hR hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2 hP.Sup hP.MU hP.MC
      hP.ML RT NotMin hM p hp0 hp1 hC hξ0 hξ1)
    (fun ε₀ ε₁ h0 h1 => fvu_blockOsc_of_37 (ν := ν) ⟨hp0, hp1, hν1, hν2, hνξ, hξ1, h0, h1⟩
      (fve_result37 hP hMED ⟨hp0, hp1, hν1, hν2, hνξ, hξ1, h0, h1⟩ hψ)) ?_ E hE
  obtain ⟨N, hN⟩ := GMS.FK2.thm_empty_prob hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2
    hP.Sup hP.MU hP.MC hP.ML RT NotMin hM p hp0 hp1 1 one_pos
  refine ⟨2 + 2 * GMS.coneMu p, N, fun n hn => ?_⟩
  rw [show -(2 + 2 * GMS.coneMu p) = -1 - 2 * GMS.coneMu p - 1 by ring]
  exact (hN n hn).1

end FV
