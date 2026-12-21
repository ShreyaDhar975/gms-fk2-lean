import FV.Open48G4

/-!
# FV result 48, graph property: reduction to the component statement

`fvp_g_graph1_of_comp`: the component graph property `fvp_g_OpenComp` (together with result 46,
the conclusion of Prop. 38, the block modulus and the polynomial lower bound on `P(E_n)`)
implies `fvp_k_OpenGraph1`. Route (closed-set version of the mixture + coupling argument of the
proof of Prop. `fv-transfer`, as in `fvp_item2`): for a closed `F` off the graph and `q > 0`,
* `ℚ_n(G_nᶜ) ≤ q` (Prop. 38);
* on `G_n`, the discrete mark of `W_n` is the affine image (`fvp_g_flexMark_eq`) of the block
  mark `m'_n` of the interior word in a transported window within `O(r_n/n)` of `win`, and the
  affine map moves marks by `O(r_n/n)`;
* the coupling `fvu_coupling` makes `‖W_n - V_n‖_∞` small on `G_n` with high probability;
* the joint mixture bound `fvp_g_mix_bound` with the uniform component bound
  `fvp_g_comp_unif` bounds `ℚ_n(G_n ∩ {(V_n, m'_n) ∈ F^δ}) ≤ q`.
Hence `ν(F) ≤ 3q`; inner regularity and the measurability of the continuum mark
(`fvp_g_contMark_meas`) give `ν{z | z.2 ≠ contMark z.1 win} = 0`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- `r_n = o(n)`. -/
lemma fvp_g_r_small {ξ : ℝ} (hξ1 : ξ < 1) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 2 * ((fvu_r ξ n : ℝ) + 1) ≤ κ * n := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ξ - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < 1 - ξ by linarith)).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp only [Function.comp, neg_sub]
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h1.eventually (ge_mem_nhds (show (0:ℝ) < κ / 4 by positivity)),
    h2.eventually (ge_mem_nhds (show (0:ℝ) < κ / 8 by positivity)),
    eventually_ge_atTop 1] with n hn1 hn2 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (fvu_r ξ n : ℝ) ≤ (n : ℝ) ^ ξ := Nat.floor_le (by positivity)
  have he : (n : ℝ) ^ ξ = (n : ℝ) ^ (ξ - 1) * n := by
    rw [Real.rpow_sub_one hn0.ne']; field_simp
  have h3 : (n : ℝ) ^ ξ ≤ κ / 4 * n := by
    rw [he]; exact mul_le_mul_of_nonneg_right hn1 hn0.le
  have h4 : 1 ≤ κ / 8 * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ (by positivity)] at hn2; linarith
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 : κ / 8 * ((n : ℝ) + 1) ≤ κ / 4 * n := by nlinarith
  linarith

/-- Bounds on the affine time change. -/
lemma fvp_g_cd_bound {n M b r : ℕ} (hn : 1 ≤ n) (hb : M + 1 ≤ b) (hb2 : b ≤ 2 * n)
    (hr : 2 * n ≤ M + r) (hrn : (r : ℝ) ≤ n) :
    0 < fvp_g_d n M ∧ |fvp_g_c n b| + |fvp_g_d n M - 1| ≤ r / n ∧
      (|fvp_g_c n b| + |fvp_g_d n M - 1|) / fvp_g_d n M ≤ 2 * r / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb' : (M : ℝ) + 1 ≤ b := by exact_mod_cast hb
  have hb2' : (b : ℝ) ≤ 2 * n := by exact_mod_cast hb2
  have hr' : 2 * (n : ℝ) ≤ M + r := by exact_mod_cast hr
  have hc0 : 0 ≤ fvp_g_c n b := by
    unfold fvp_g_c; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hc1 : fvp_g_c n b ≤ r / (2 * n) := by
    unfold fvp_g_c; rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    linarith
  have hd1 : fvp_g_d n M ≤ 1 := by
    unfold fvp_g_d; rw [div_le_one (by positivity)]; linarith
  have hd2 : 1 - r / (2 * n) ≤ fvp_g_d n M := by
    unfold fvp_g_d; rw [sub_le_iff_le_add, ← add_div, one_le_div (by positivity)]
    linarith
  have hhalf : r / (2 * n) ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hd0 : 0 < fvp_g_d n M := by linarith
  have hsum : |fvp_g_c n b| + |fvp_g_d n M - 1| ≤ r / n := by
    rw [abs_of_nonneg hc0, abs_of_nonpos (by linarith)]
    have : (r : ℝ) / n = r / (2 * n) + r / (2 * n) := by field_simp; ring
    linarith
  refine ⟨hd0, hsum, ?_⟩
  rw [div_le_iff₀ hd0]
  have : 2 * (r : ℝ) / n * (1 / 2) = r / n := by ring
  have hrn0 : 0 ≤ 2 * (r : ℝ) / n := by positivity
  nlinarith

/-- **Reduction: component graph property ⇒ `fvp_k_OpenGraph1`.** -/
theorem fvp_g_graph1_of_comp (p : unitInterval) {ξ : ℝ} (hp0 : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1/2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hC : fvp_g_OpenComp p hp0 hp1 ξ)
    (h46 : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁)
    (h38 : fvu_Hyp38 p ξ)
    (hB : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvu_BlockOsc p ξ ε₀ ε₁)
    (hEn : ∃ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (n : ℝ) ^ (-B) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal) :
    fvp_k_OpenGraph1 p hp0 hp1 := by
  intro win hw ψ hψ ν hν _
  have : ∀ n, IsFiniteMeasure (fvt_Q p n) := fun n => by rw [fvt_Q]; infer_instance
  set bad : Set (fvx_E 1 × (ℝ × ℝ × ℝ)) := {z | z.2 ≠ fvt_contMark z.1 win} with hbad
  have hbadm : MeasurableSet bad :=
    (measurableSet_eq_fun measurable_snd ((fvp_g_contMark_meas hw).comp measurable_fst)).compl
  obtain ⟨η', hη', hball⟩ := Metric.isOpen_iff.1 fvp_g_winOK_open win hw
  have key : ∀ F : Set (fvx_E 1 × (ℝ × ℝ × ℝ)), IsClosed F → F ⊆ bad → ∀ q : ℝ, 0 < q →
      (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) F ≤ ENNReal.ofReal (3 * q) := by
    intro F hF hFb q hq
    obtain ⟨a, ε₁, a', ha, hε₁, ha', hev⟩ := h38 q hq
    obtain ⟨m, M₀, hM₀⟩ := fvp_g_comp_unif p hp0 hp1 hC (by linarith : 0 < a' / 2) hε₁
      (h46 (a' / 2) ε₁ (by linarith) hε₁) (hB (a' / 2) ε₁ (by linarith) hε₁) hw hF hFb hq
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδdef
    have hδ : 0 < δ := by positivity
    have hδ2 : 0 < δ / 2 := by linarith
    have hδ4 : 0 < δ / 4 := by linarith
    set κ : ℝ := min (δ / 4) (η' / 2) with hκdef
    have hκ : 0 < κ := lt_min hδ4 (by linarith)
    have hc := ENNReal.tendsto_nhds_zero.1
      (fvu_coupling p hξ0 hξ1 hEn hB a ε₁ a' hε₁ ha' (δ / 4) hδ4)
      (ENNReal.ofReal q) (by simp; linarith)
    have hsm : ∀ᶠ n : ℕ in atTop, 2 * ((fvu_r ξ n : ℝ) + 1) ≤ min κ (min win.1 (1 - win.2.1)) * n :=
      fvp_g_r_small hξ1 (lt_min hκ (lt_min hw.1 (by linarith [hw.2.2.2])))
    obtain ⟨n₀, hn₀⟩ := ((hev.and hc).and hsm).exists_forall_of_atTop
    have hbound : ∀ n, max n₀ (max M₀ 1) ≤ n →
        fvt_Q p n {X | (fvt_W n X, fvt_flexMark n X win) ∈ Metric.thickening (δ / 2) F} ≤
          ENNReal.ofReal (3 * q) := by
      intro n hn
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn₀ n (le_of_max_le_left hn)
      have hnM : M₀ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
      have hn1 : 1 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      set r := fvu_r ξ n with hrdef
      have hmin1 := min_le_left κ (min win.1 (1 - win.2.1))
      have hmin2 := min_le_right κ (min win.1 (1 - win.2.1))
      have hκ1 := min_le_left (δ / 4) (η' / 2)
      have hκ2 := min_le_right (δ / 4) (η' / 2)
      have hw1 : (r : ℝ) + 1 ≤ 2 * n * win.1 := by
        have := mul_le_mul_of_nonneg_right ((hmin2.trans (min_le_left _ _))) hn0.le
        nlinarith [hw.1]
      have hw2 : (r : ℝ) + 1 ≤ 2 * n * (1 - win.2.1) := by
        have := mul_le_mul_of_nonneg_right ((hmin2.trans (min_le_right _ _))) hn0.le
        nlinarith [hw.2.2.2]
      have hrκ : 2 * (r : ℝ) / n ≤ κ := by
        rw [div_le_iff₀ hn0]
        have := mul_le_mul_of_nonneg_right hmin1 hn0.le
        nlinarith
      have hrn : (r : ℝ) ≤ n := by
        have : 2 * (r : ℝ) / n ≤ 1 := by
          have hδ1 : δ ≤ 1 := by
            rw [hδdef, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
          have : κ ≤ δ / 4 := min_le_left _ _
          linarith
        rw [div_le_iff₀ hn0] at this; linarith
      set G := fvu_G n ξ a ε₁ a'
      set U := Metric.thickening δ F
      have hsub : {X | (fvt_W n X, fvt_flexMark n X win) ∈ Metric.thickening (δ / 2) F} ⊆ Gᶜ ∪
          (G ∩ {X | ∃ s, δ / 4 < ‖fvt_W n X s - fvu_V n ξ a X s‖}) ∪
          (G ∩ {X | (fvu_V n ξ a X, fvp_g_mk' n ξ a win X) ∈ U}) := by
        intro X hX
        by_cases hG : X ∈ G
        · by_cases hD : ∃ s, δ / 4 < ‖fvt_W n X s - fvu_V n ξ a X s‖
          · exact Or.inl (Or.inr ⟨hG, hD⟩)
          · refine Or.inr ⟨hG, ?_⟩
            push Not at hD
            obtain ⟨hM1b, hb2, hr2, -⟩ := fvu_G_spec hn1 hG
            obtain ⟨hd0, hcd, hcd2⟩ := fvp_g_cd_bound hn1 hM1b hb2 hr2 hrn
            have hwin : dist (fvp_g_affW (fvp_g_c n (fvu_b n ξ a X))
                (fvp_g_d n (fvu_M n ξ a X)) win) win < η' :=
              ((fvp_g_affW_dist hw hd0).trans hcd2).trans_lt (by linarith)
            have hOK := hball (Metric.mem_ball.2 hwin)
            have hmem := fvp_g_blockMark_mem (fvu_M n ξ a X)
              (shiftBy (fvu_b n ξ a X : ℤ) X) hOK
            have heq := fvp_g_flexMark_eq n (fvu_M n ξ a X) (fvu_b n ξ a X) r X hw hM1b hb2 hr2
              hw1 hw2
            have hmd : dist (fvt_flexMark n X win) (fvp_g_mk' n ξ a win X) ≤ δ / 4 := by
              rw [heq]
              refine (fvp_g_affM_dist _ _ hmem).trans (hcd.trans ?_)
              have : (r : ℝ) / n ≤ 2 * r / n := by
                apply div_le_div_of_nonneg_right _ hn0.le; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
              linarith
            obtain ⟨z, hz, hWz⟩ := Metric.mem_thickening_iff.1 hX
            have hVW : dist (fvu_V n ξ a X) (fvt_W n X) ≤ δ / 4 := by
              rw [ContinuousMap.dist_le hδ4.le]
              intro s
              rw [dist_eq_norm, norm_sub_rev]
              exact hD s
            have hpair : dist (fvu_V n ξ a X, fvp_g_mk' n ξ a win X)
                (fvt_W n X, fvt_flexMark n X win) ≤ δ / 4 := by
              rw [Prod.dist_eq]
              exact max_le hVW (by rw [dist_comm]; exact hmd)
            show (fvu_V n ξ a X, fvp_g_mk' n ξ a win X) ∈ Metric.thickening δ F
            exact Metric.mem_thickening_iff.2 ⟨z, hz, by
              linarith [dist_triangle (fvu_V n ξ a X, fvp_g_mk' n ξ a win X)
                (fvt_W n X, fvt_flexMark n X win) z]⟩
        · exact Or.inl (Or.inl hG)
      have hmix : fvt_Q p n (G ∩ {X | (fvu_V n ξ a X, fvp_g_mk' n ξ a win X) ∈ U}) ≤
          ENNReal.ofReal q := by
        rw [fvu_Q_G]
        have hb := fvp_g_mix_bound p hn1 ξ a ε₁ a' win U (ENNReal.ofReal q)
          (fun b M l hb1 hb2 hr2 hM1 hl1 hl2 _ => by
            obtain ⟨hd0, -, hcd2⟩ := fvp_g_cd_bound hn1 hb1 hb2 hr2 hrn
            refine hM₀ M l _ ?_ (fvu_lOK_of hξ0.le ha' hM1 hl1 hl2) ?_
            · have : r ≤ n := by exact_mod_cast hrn
              omega
            · exact (fvp_g_affW_dist hw hd0).trans (hcd2.trans (by linarith)))
        have hGE : mu p G ≤ mu p (GMS.FK2.EmptyEvent n) := measure_mono inter_subset_left
        calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ *
              mu p (G ∩ {X | (fvu_V n ξ a X, fvp_g_mk' n ξ a win X) ∈ U})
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
        _ ≤ fvt_Q p n Gᶜ + fvt_Q p n (G ∩ {X | ∃ s, δ / 4 < ‖fvt_W n X s - fvu_V n ξ a X s‖})
              + fvt_Q p n (G ∩ {X | (fvu_V n ξ a X, fvp_g_mk' n ξ a win X) ∈ U}) :=
            add_le_add_left (measure_union_le _ _) _
        _ ≤ ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q :=
            add_le_add (add_le_add (fvu_Q_Gc p h1) h2) hmix
        _ = ENNReal.ofReal (3 * q) := by
            rw [← ENNReal.ofReal_add hq.le hq.le, ← ENNReal.ofReal_add (by linarith) hq.le]
            ring_nf
    set g := thickenedIndicator hδ2 F
    have hfm : ∀ j, Measurable fun X => (fvt_W (ψ j) X, fvt_flexMark (ψ j) X win) :=
      fun j => (fvu_W_meas _).prodMk (fvp_k_flexMark_meas _ _)
    have hlim := fvp_m_lint (fun j => fvt_Q p (ψ j))
      (fun j X => (fvt_W (ψ j) X, fvt_flexMark (ψ j) X win)) hfm
      (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) hν g
    have hgm : Measurable fun x => (g x : ℝ≥0∞) :=
      (ENNReal.continuous_coe.comp g.continuous).measurable
    have hPF : (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) F ≤
        ∫⁻ x, (g x : ℝ≥0∞) ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) := by
      calc (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) F =
            ∫⁻ x in F, 1 ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) := by simp
        _ ≤ ∫⁻ x in F, (g x : ℝ≥0∞) ∂(ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) :=
            setLIntegral_mono hgm fun x hx => by
              simp [g, thickenedIndicator_one hδ2 F hx]
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hev2 : ∀ᶠ j in atTop, ∫⁻ ω, (g (fvt_W (ψ j) ω, fvt_flexMark (ψ j) ω win) : ℝ≥0∞)
        ∂(fvt_Q p (ψ j)) ≤ ENNReal.ofReal (3 * q) := by
      filter_upwards [eventually_ge_atTop (max n₀ (max M₀ 1))] with j hj
      have hn := hj.trans (hψ.id_le j)
      have hTm : MeasurableSet
          {X | (fvt_W (ψ j) X, fvt_flexMark (ψ j) X win) ∈ Metric.thickening (δ / 2) F} :=
        hfm j Metric.isOpen_thickening.measurableSet
      calc ∫⁻ ω, (g (fvt_W (ψ j) ω, fvt_flexMark (ψ j) ω win) : ℝ≥0∞) ∂(fvt_Q p (ψ j))
          ≤ ∫⁻ ω, {X | (fvt_W (ψ j) X, fvt_flexMark (ψ j) X win) ∈
              Metric.thickening (δ / 2) F}.indicator 1 ω ∂(fvt_Q p (ψ j)) := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : (fvt_W (ψ j) ω, fvt_flexMark (ψ j) ω win) ∈
                Metric.thickening (δ / 2) F
            · rw [indicator_of_mem (by exact hω)]
              have := thickenedIndicator_le_one hδ2 F
                (fvt_W (ψ j) ω, fvt_flexMark (ψ j) ω win)
              simp only [Pi.one_apply]
              exact_mod_cast this
            · rw [indicator_of_notMem (by exact hω), thickenedIndicator_zero hδ2 F hω]
              simp
        _ = _ := lintegral_indicator_one hTm
        _ ≤ _ := hbound _ hn
    exact hPF.trans (le_of_tendsto hlim hev2)
  by_contra hne
  have ht : 0 < ((ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) bad).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  set t := ((ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) bad).toReal
  have hle : (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) bad ≤ ENNReal.ofReal (t / 2) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨F, hFA, hFc, hF⟩ := hbadm.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) hlt
    have := key F hFc hFA (t / 6) (by linarith)
    rw [show 3 * (t / 6) = t / 2 by ring] at this
    exact absurd this (not_le.2 hF)
  have hlt : ENNReal.ofReal (t / 2) < (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) bad := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) bad)]
    exact (ENNReal.ofReal_lt_ofReal_iff ht).2 (by linarith)
  exact lt_irrefl _ (hle.trans_lt hlt)

end FV
