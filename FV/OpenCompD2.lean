import FV.OpenCompD1

/-!
# FV result 48, component graph property from the reference: the joint domination

* `fvz_d_rv`: regular variation of `μ(J > ·)` (`GMS.PS.J_reg_var`) gives
  `μ(J > ⌊θN⌋) ≤ C_θ μ(J > m)`, `m = ⌊(1−δ)N⌋`, for large `N`.
* `fvz_d_dom`: the joint (path, mark) version of `fvp_d_dom`. Along a sequence `N_j → ∞`,
  windows `w_j` with `b₀(w_j) N_j ≤ m_j`, for a Lipschitz `g ≥ 0`, `g ≤ 1` on
  `C([0,1],ℝ²) × ℝ³` whose reference averages
  `∫_{J > ⌊θN⌋} g(Φ_δ(path of the history), block mark) / μ(J > ⌊θN⌋)` converge to `I`:
  eventually, for every admissible `l`,
  `∫_{B ∩ ℰ} g(B_N(· ∧ (1−δ)), block mark) dμ ≤ (K C_θ/(c δ^{1+μ}) I + ε) μ(ℰ)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

open GMS.XA (PathT)

/-- **Regular variation comparison** `μ(J > ⌊θN⌋) ≤ C_θ μ(J > ⌊(1−δ)N⌋)`. -/
lemma fvz_d_rv (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {δ θ : ℝ} (hδ1 : δ < 1) (hθ0 : 0 < θ) (hθδ : θ ≤ 1 - δ) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ᶠ N : ℕ in atTop,
      (mu p (fve_B_Jn ⌊θ * N⌋₊)).toReal ≤ Cθ * (mu p (fve_B_Jn (fve_m δ N))).toReal := by
  obtain ⟨Cc⟩ := hP.SC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  set c : ℝ := 2 * (1 - δ) / θ with hc
  have hc1 : 1 < c := by rw [hc, lt_div_iff₀ hθ0]; linarith
  have hRV := GMS.PS.J_reg_var hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML Cc.B Cc.hB
    Cc.hind p hp0 hp1 c hc1
  set r := c ^ (-GMS.coneMu p) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have ht : Tendsto (fun N : ℕ => θ * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hθ0
  refine ⟨2 / r, by positivity, ?_⟩
  filter_upwards [(hRV.comp ht).eventually (lt_mem_nhds (half_lt_self hr0))] with N hN
  simp only [Function.comp_apply] at hN
  have e : c * (θ * N) = 2 * (1 - δ) * N := by rw [hc]; field_simp
  rw [e] at hN
  have hN' : r / 2 < (mu p (fve_B_Jn ⌊2 * (1 - δ) * (N : ℝ)⌋₊)).toReal /
      (mu p (fve_B_Jn ⌊θ * (N : ℝ)⌋₊)).toReal := hN
  have hsub : fve_B_Jn ⌊2 * (1 - δ) * (N : ℝ)⌋₊ ⊆ fve_B_Jn (fve_m δ N) := fun X hX =>
    GMS.FK2.ep5U_Jn_anti (Nat.floor_le_floor (by
      have : 0 ≤ (1 - δ) * (N : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith)) hX
  have hb : (mu p (fve_B_Jn ⌊2 * (1 - δ) * (N : ℝ)⌋₊)).toReal ≤
      (mu p (fve_B_Jn (fve_m δ N))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rcases (ENNReal.toReal_nonneg : 0 ≤ (mu p (fve_B_Jn ⌊θ * (N : ℝ)⌋₊)).toReal).lt_or_eq
    with hpos | h0
  · rw [lt_div_iff₀ hpos] at hN'
    rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
    nlinarith
  · rw [← h0]; positivity

set_option maxHeartbeats 1000000 in
/-- **Joint per-`δ` domination along a sequence.** -/
theorem fvz_d_dom {p : unitInterval} {ν ξ ε₀ ε₁ δ θ : ℝ} (hp0 : 0 < (p : ℝ)) (hν : ν < 1 / 2)
    (hF : fve_FewF p ν) {cJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ m n : ℕ, 1 ≤ m → m ≤ n → cJ * (n : ℝ) ^ (-2 : ℝ) ≤ (mu p (fve_B_Jn m)).toReal)
    {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat) {cl : ℝ}
    (hcl : ∀ s : ℝ, 0 < s → s ≤ 1 → cl * s ^ (2 + 2 * GMS.coneMu p) ≤
        (Mhat {γ : PathT | s < (γ fve_B_e).1 ∧ (γ fve_B_e).1 < 2 * s ∧
          s < (γ fve_B_e).2 ∧ (γ fve_B_e).2 < 2 * s}).toReal) (hcl0 : 0 < cl)
    {C K Cθ : ℝ} (hC : 4 ≤ C) (hK : 1 ≤ K) (hCθ : 0 ≤ Cθ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hθ0 : 0 < θ) (hθδ : θ ≤ 1 - δ)
    (h34 : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) → ∀ A : Set Seq,
      DepOn (Finset.Icc (-(fve_m δ n : ℤ)) (-1)) A →
      (mu p (A ∩ fve_Box ν C δ n ∩ fve_E ξ ε₁ n l)).toReal * (mu p (fve_Box ν C δ n)).toReal ≤
          K * (mu p (A ∩ fve_Box ν C δ n)).toReal *
            (mu p (fve_E ξ ε₁ n l ∩ fve_Box ν C δ n)).toReal)
    (hRV : ∀ᶠ N : ℕ in atTop,
      (mu p (fve_B_Jn ⌊θ * N⌋₊)).toReal ≤ Cθ * (mu p (fve_B_Jn (fve_m δ N))).toReal)
    {Ns : ℕ → ℕ} (hNs : Tendsto Ns atTop atTop) {ws : ℕ → ℝ × ℝ × ℝ}
    (hwin : ∀ᶠ j in atTop, (ws j).2.1 * Ns j ≤ fve_m δ (Ns j))
    (g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0) {Lg : ℝ≥0} (hg : LipschitzWith Lg g)
    (hg1 : ∀ z, g z ≤ 1) {IR : ℝ} (hIR : 0 ≤ IR)
    (href : Tendsto (fun j => (∫ X in fve_B_Jn ⌊θ * Ns j⌋₊,
        (g (fvp_Phi δ (fvp_d_gam (fve_m δ (Ns j)) X), fvp_g_blockMark (Ns j) X (ws j)) : ℝ)
          ∂(mu p)) / (mu p (fve_B_Jn ⌊θ * Ns j⌋₊)).toReal) atTop (𝓝 IR))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ l : ℕ, fve_lOK ξ ε₀ (Ns j) l →
      ∫⁻ X in fve_Box ν C δ (Ns j) ∩ fve_E ξ ε₁ (Ns j) l,
        (g (fvt_stop (1 - δ) (fvt_B (Ns j) X), fvp_g_blockMark (Ns j) X (ws j)) : ℝ≥0∞) ∂(mu p)
        ≤ ENNReal.ofReal (K * Cθ / (cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4 *
            δ ^ (1 + GMS.coneMu p)) * IR + ε) * mu p (fve_E ξ ε₁ (Ns j) l) := by
  have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
  set c := cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4 with hc_def
  have hc : 0 < c := by positivity
  set D := δ ^ (1 + GMS.coneMu p) with hD_def
  have hD : 0 < D := by positivity
  set σ := fve_B_sig δ with hσ_def
  have hσ : 0 < σ := fve_B_sig_pos hδ0 hδ1
  set εa := ε * c * D / (4 * K * (Cθ + 1)) with hεa_def
  have hεa : 0 < εa := by positivity
  set εb := ε * c * D / (4 * K) with hεb_def
  have hεb : 0 < εb := by positivity
  -- eventual facts in `N`
  have e2 := fvp_d_Bmass hp0 hδ0 hδ1 hν hC hF hcJ hJ hM hcl hcl0 (ν := ν)
  have e3 := fvp_d_Few_small hδ0 hδ1 hF hcJ hJ hεb (ν := ν)
  obtain ⟨n34, h34'⟩ := h34
  have e4 : ∀ᶠ N : ℕ in atTop, (Lg : ℝ) * ((N : ℝ) ^ ν / √(fve_m δ N : ℝ)) < ε / (4 * K) := by
    obtain ⟨N4, hN4⟩ := fve_B_scale hδ0 hδ1 hν (θ := ε / (4 * K * ((Lg : ℝ) + 1) * σ))
      (by positivity)
    filter_upwards [eventually_ge_atTop N4] with N hN
    obtain ⟨hm1, -, -, -, -, hE⟩ := hN4 N hN
    have hsm : 0 < √(fve_m δ N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm1)
    have h1 : (N : ℝ) ^ ν / √(fve_m δ N : ℝ) ≤ ε / (4 * K * ((Lg : ℝ) + 1)) := by
      rw [div_le_iff₀ hsm]
      refine hE.trans (le_of_eq ?_)
      rw [← hσ_def]
      field_simp
    have h2 : (Lg : ℝ) * (ε / (4 * K * ((Lg : ℝ) + 1))) < ε / (4 * K) := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < ε * (4 * K) := by positivity
      nlinarith [Lg.2]
    exact (mul_le_mul_of_nonneg_left h1 Lg.2).trans_lt h2
  have hsN : Tendsto (fun N : ℕ => (Lg : ℝ) * (2 / √(N : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h.const_mul (Lg : ℝ)
  have e5 := hsN.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have e6 : ∀ᶠ N : ℕ in atTop, 1 ≤ ⌊θ * (N : ℝ)⌋₊ :=
    (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hθ0)).eventually
      (eventually_ge_atTop 1)
  have eN := e2.and (e3.and (e4.and (e5.and (hRV.and (e6.and ((eventually_ge_atTop n34).and
    (eventually_ge_atTop 1)))))))
  have e1 := href.eventually (Iio_mem_nhds (lt_add_of_pos_right IR hεa))
  filter_upwards [hNs.eventually eN, e1, hwin] with j hjN he1 hwj
  intro l hl
  obtain ⟨he2, he3, he4, he5, hrv, hn1, hN34, hN1⟩ := hjN
  set N := Ns j with hN_def
  set m := fve_m δ N with hm_def
  set n := ⌊θ * (N : ℝ)⌋₊ with hn_def
  set B := fve_Box ν C δ N with hB_def
  set E' := fve_E ξ ε₁ N l with hE'_def
  set J := fve_B_Jn m with hJ_def
  set Jθ := fve_B_Jn n with hJθ_def
  set η := (Lg : ℝ) * (2 / √(N : ℝ)) with hη_def
  set η' := (Lg : ℝ) * ((N : ℝ) ^ ν / √(m : ℝ)) with hη'_def
  have hη0 : 0 ≤ η := by positivity
  have hη'0 : 0 ≤ η' := by positivity
  have hmN : m ≤ N := (fve_B_m_facts hδ0 (by linarith) N).1
  have hnm : n ≤ m := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hθδ (Nat.cast_nonneg _))
  have hm1 : 1 ≤ m := hn1.trans hnm
  by_cases hodd : ¬ Odd (N + l)
  · rw [show E' = ∅ from fve_B_E_empty hodd, Set.inter_empty, Measure.restrict_empty,
      lintegral_zero_measure]
    exact zero_le
  push Not at hodd
  have hBm := fvp_d_Box_meas ν C δ N
  have hEm : MeasurableSet E' := fvu_E_meas ξ ε₁ N l
  set w := fvz_d_w δ ν N (ws j) g with hw_def
  -- S1: stopped block path ≤ history function
  have S1 : ∫⁻ X in B ∩ E', (g (fvt_stop (1 - δ) (fvt_B N X), fvp_g_blockMark N X (ws j)) :
      ℝ≥0∞) ∂(mu p) ≤ ∫⁻ X in B ∩ E', w (fve_B_seg m X) ∂(mu p) + ENNReal.ofReal η *
        mu p (B ∩ E') := by
    rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (GMS.XA.ae_noflex p)] with X hX
    exact fvz_d_a hδ0 hδ1 hN1 hm1 (ws j) hg hg1 hX
  -- the reference observable
  set G : Seq → ℝ := fun X =>
    (g (fvp_Phi δ (fvp_d_gam m X), fvp_g_blockMark N X (ws j)) : ℝ) with hG_def
  have hGm : Measurable G :=
    (NNReal.continuous_coe.comp g.continuous).measurable.comp
      (((fvp_c_Phi_continuous δ).measurable.comp (fvp_d_gam_meas m)).prodMk
        (fvp_g_blockMark_meas N (ws j)))
  have hG0 : ∀ X, 0 ≤ G X := fun X => NNReal.coe_nonneg _
  have hGint : Integrable G ((mu p).restrict Jθ) :=
    Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (hG0 X)]; exact_mod_cast hg1 _)
  have hJθ0 : 0 < (mu p Jθ).toReal := by
    have h2 := Real.rpow_pos_of_pos (show (0 : ℝ) < N by exact_mod_cast hN1) (-2 : ℝ)
    exact lt_of_lt_of_le (mul_pos hcJ h2) (hJ n N hn1 (hnm.trans hmN))
  have hint : (∫ X in Jθ, G X ∂(mu p)) ≤ (IR + εa) * (mu p Jθ).toReal := by
    have := he1.le
    rwa [div_le_iff₀ hJθ0] at this
  have hBJ : B ⊆ Jθ := fun X hX => GMS.FK2.ep5U_Jn_anti hnm (fvp_d_Box_Jn hX)
  -- S3: history function on the box ≤ reference observable
  have S3 : ∫⁻ X in B, w (fve_B_seg m X) ∂(mu p) ≤
      ENNReal.ofReal ((IR + εa) * (mu p Jθ).toReal) + ENNReal.ofReal η' * mu p B +
        mu p (fvp_d_Few ν N) := by
    have hpt : ∀ᵐ X ∂((mu p).restrict B), w (fve_B_seg m X) ≤
        ENNReal.ofReal (G X) + ENNReal.ofReal η' +
          (fvp_d_Few ν N).indicator (fun _ => (1 : ℝ≥0∞)) X := by
      filter_upwards [ae_restrict_of_ae (GMS.XA.ae_noflex p), ae_restrict_mem hBm] with X hX hXB
      refine (fvz_d_b hδ0 hδ1 hm1 hwj hg hg1 hX).trans ?_
      rw [ENNReal.ofReal_add (hG0 X) hη'0]
      gcongr
      split_ifs with hP
      · exact zero_le
      · rw [Set.indicator_of_mem (fvp_d_notPw_Few hXB hP hmN)]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator (fvp_d_Few_meas ν N)),
      lintegral_add_right _ measurable_const, setLIntegral_const]
    gcongr
    · calc ∫⁻ X in B, ENNReal.ofReal (G X) ∂(mu p)
          ≤ ∫⁻ X in Jθ, ENNReal.ofReal (G X) ∂(mu p) := lintegral_mono_set hBJ
        _ = ENNReal.ofReal (∫ X in Jθ, G X ∂(mu p)) :=
            (ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hG0)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hint
    · calc ∫⁻ X in B, (fvp_d_Few ν N).indicator (fun _ => (1 : ℝ≥0∞)) X ∂(mu p)
          ≤ ∫⁻ X, (fvp_d_Few ν N).indicator (fun _ => (1 : ℝ≥0∞)) X ∂(mu p) :=
            setLIntegral_le_lintegral _ _
        _ = _ := by rw [lintegral_indicator_const (fvp_d_Few_meas ν N), one_mul]
  -- real bound for S3
  set μB := (mu p B).toReal with hμB
  set μJ := (mu p J).toReal with hμJ
  set μJθ := (mu p Jθ).toReal with hμJθ
  set μF := (mu p (fvp_d_Few ν N)).toReal with hμF
  set R := (Cθ * (IR + εa) + εb) / (c * D) + η' with hR_def
  have hcJB : c * D * μJ ≤ μB := he2
  have hFJ : μF ≤ εb * μJ := he3
  have hRV' : μJθ ≤ Cθ * μJ := hrv
  have hR0 : 0 ≤ R := by positivity
  have S3' : ∫⁻ X in B, w (fve_B_seg m X) ∂(mu p) ≤ ENNReal.ofReal (R * μB) := by
    refine S3.trans ((le_of_eq (b := ENNReal.ofReal ((IR + εa) * μJθ + η' * μB + μF)) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) B),
        ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fvp_d_Few ν N)),
        ← ENNReal.ofReal_mul hη'0,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · have hJB' : μJ ≤ μB / (c * D) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h1 : (IR + εa) * μJθ ≤ (IR + εa) * (Cθ * μJ) :=
        mul_le_mul_of_nonneg_left hRV' (by positivity)
      have h2 : (Cθ * (IR + εa) + εb) * μJ ≤ (Cθ * (IR + εa) + εb) * (μB / (c * D)) :=
        mul_le_mul_of_nonneg_left hJB' (by positivity)
      have e : R * μB = (Cθ * (IR + εa) + εb) * (μB / (c * D)) + η' * μB := by
        rw [hR_def]; ring
      rw [e]; nlinarith
  -- S2/S4: transfer to `ℰ` via result 34b
  have h34c := h34' N hN34 l hl hodd
  have S2 := fvp_d_func34b (p := p) (m := m) hBm hEm (by linarith : (0 : ℝ) ≤ K)
    (fun A hA => h34c A hA) w
  have S4 : ∫⁻ X in B ∩ E', w (fve_B_seg m X) ∂(mu p) ≤
      ENNReal.ofReal (K * R) * mu p (B ∩ E') := by
    by_cases hB0 : mu p B = 0
    · have : (mu p).restrict (B ∩ E') = 0 :=
        Measure.restrict_eq_zero.2 (measure_mono_null Set.inter_subset_left hB0)
      rw [this, lintegral_zero_measure]; exact zero_le
    · have hBt : mu p B ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.mul_le_mul_iff_left hB0 hBt]
      refine S2.trans ?_
      calc ENNReal.ofReal K * (∫⁻ X in B, w (fve_B_seg m X) ∂(mu p)) * mu p (E' ∩ B)
          ≤ ENNReal.ofReal K * ENNReal.ofReal (R * μB) * mu p (E' ∩ B) := by gcongr
        _ = ENNReal.ofReal (K * R) * mu p (B ∩ E') * mu p B := by
            rw [hμB, ENNReal.ofReal_mul hR0, ENNReal.ofReal_toReal hBt,
              ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ K), Set.inter_comm E' B]
            ring
  -- S5: assemble
  have hfin : K * R + η ≤ K * Cθ / (c * D) * IR + ε := by
    have h1 : K * (Cθ * εa / (c * D)) ≤ ε / 4 := by
      rw [show K * (Cθ * εa / (c * D)) = ε / 4 * (Cθ / (Cθ + 1)) by
        rw [hεa_def]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h2 : K * (εb / (c * D)) = ε / 4 := by rw [hεb_def]; field_simp
    have h3 : K * η' ≤ ε / 4 := by
      have := he4.le
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have e : K * R = K * Cθ / (c * D) * IR + K * (Cθ * εa / (c * D)) + K * (εb / (c * D)) +
        K * η' := by rw [hR_def]; ring
    rw [e]; linarith [he5.le]
  calc _ ≤ ∫⁻ X in B ∩ E', w (fve_B_seg m X) ∂(mu p) + ENNReal.ofReal η * mu p (B ∩ E') := S1
    _ ≤ ENNReal.ofReal (K * R) * mu p (B ∩ E') + ENNReal.ofReal η * mu p (B ∩ E') := by gcongr
    _ = ENNReal.ofReal (K * R + η) * mu p (B ∩ E') := by
        rw [ENNReal.ofReal_add (by positivity) hη0, add_mul]
    _ ≤ ENNReal.ofReal (K * Cθ / (c * D) * IR + ε) * mu p E' :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hfin) (measure_mono Set.inter_subset_right)

end FV
