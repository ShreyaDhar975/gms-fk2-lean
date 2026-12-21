import FV.Open48Disc3

/-!
# FV result 46: the per-`δ` domination (tex l.4532–4542)

`fvp_d_dom`: for fixed `C ≥ 4` (endpoint-box constant) with density constant `K` from result
34b, every `δ ∈ (0,1/2)`, every bounded Lipschitz `g ≥ 0` on `C([0,1],ℝ²)` and `ε > 0`, for
large `N` and every admissible `l`:
`∫_{B_N^δ(C) ∩ ℰ_N^l} g(B_N(· ∧ (1−δ))) dμ ≤ (K C₁/c · ∫ g(w(· ∧ (1−δ))) dE + ε) μ(ℰ_N^l)`,
with `C₁` the meander comparison constant (`fvp_MeanderDom`, box constant `2C`) and `c` the
meander box lower constant; none of these depends on `δ`.

Ingredients: the mass lower bound `μ(B) ≥ c δ^{1+μ} μ(J > m)` (`fvp_d_Bmass`, from the meander
theorem and `MeanderEndpointDensity`), superpolynomially rare flexible orders (`fve_FewF`)
against the polynomial lower bound of `μ(J > m)`, the history function of `Open48Disc3`, and
the function form of result 34b.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

open GMS.XA (PathT)

/-- The rare event of many flexible orders in some backward window `X(−j,−1)`, `j ≤ N`. -/
def fvp_d_Few (ν : ℝ) (N : ℕ) : Set Seq :=
  {X | ∃ j : ℕ, j ≤ N ∧ (N : ℝ) ^ ν < GMS.XA.cF (window X (-(j : ℤ)) (-1))}

lemma fvp_d_Few_meas (ν : ℝ) (N : ℕ) : MeasurableSet (fvp_d_Few ν N) := by
  have : fvp_d_Few ν N = ⋃ j : ℕ, {X : Seq | j ≤ N} ∩
      {X | (N : ℝ) ^ ν < GMS.XA.cF (window X (-(j : ℤ)) (-1))} := by
    ext X; simp [fvp_d_Few]
  rw [this]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
    (GMS.depOn_window (a := -(j : ℤ)) (b := -1)
      (fun r => (N : ℝ) ^ ν < GMS.XA.cF r)).measurableSet

lemma fvp_d_Box_meas (ν C δ : ℝ) (N : ℕ) : MeasurableSet (fve_Box ν C δ N) := by
  rw [fve_B_Box_eq]
  exact (fve_B_depOn_seg _ _).measurableSet.inter
    (Sheffield.Proved.Var.measurable_Jtime measurableSet_Ioi)

lemma fvp_d_Box_Jn {ν C δ : ℝ} {N : ℕ} : fve_Box ν C δ N ⊆ fve_B_Jn (fve_m δ N) :=
  fun _ hX => hX.2.1

lemma fvp_d_histBox_mono {ν C C' δ : ℝ} {n : ℕ} {x : List Sym} (hC : 0 < C) (hCC : C ≤ C')
    (h : fve_histBox ν C δ n x) : fve_histBox ν C' δ n x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have hs : 0 ≤ √(δ * n) := Real.sqrt_nonneg _
  have hn : 0 ≤ (n : ℝ) ^ ν := by positivity
  have hd : √(δ * n) / C' ≤ √(δ * n) / C := div_le_div_of_nonneg_left hs hC hCC
  refine ⟨h0, hd.trans h1, h2.trans (by nlinarith), hd.trans h3, h4.trans (by nlinarith),
    h5.trans (by nlinarith)⟩

lemma fvp_d_Box_mono {ν C C' δ : ℝ} {n : ℕ} (hC : 0 < C) (hCC : C ≤ C') :
    fve_Box ν C δ n ⊆ fve_Box ν C' δ n :=
  fun _ hX => ⟨hX.1, fvp_d_histBox_mono hC hCC hX.2⟩

lemma fvp_d_notPw_Few {ν C δ : ℝ} {N : ℕ} {X : Seq} (hB : X ∈ fve_Box ν C δ N)
    (hP : ¬ fvp_d_Pw (fve_m δ N) ((N : ℝ) ^ ν) X) (hmN : fve_m δ N ≤ N) : X ∈ fvp_d_Few ν N := by
  unfold fvp_d_Pw at hP
  push Not at hP
  obtain ⟨j, hj1, hjm, hj⟩ := hP
  have hb : (window X (-(j : ℤ)) (-1)).burgers = [] := by
    by_contra hne
    have : Jtime X ≤ j := Nat.sInf_le ⟨hj1, hne⟩
    have := hB.1
    omega
  exact ⟨j, hjm.trans hmN, hj hb⟩

/-- Rare flexible orders against the polynomial lower bound of `μ(J > m)`. -/
lemma fvp_d_Few_small {p : unitInterval} {ν δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hF : fve_FewF p ν) {cJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ m n : ℕ, 1 ≤ m → m ≤ n → cJ * (n : ℝ) ^ (-2 : ℝ) ≤ (mu p (fve_B_Jn m)).toReal)
    {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∀ᶠ N in atTop, (mu p (fvp_d_Few ν N)).toReal ≤ ε₂ * (mu p (fve_B_Jn (fve_m δ N))).toReal := by
  obtain ⟨CA, hCA⟩ := hF 3
  obtain ⟨N1, hN1⟩ := exists_nat_gt (|CA| / (ε₂ * cJ))
  filter_upwards [eventually_ge_atTop (max N1 1), (fve_B_m_tendsto hδ0 hδ1).eventually
    (eventually_ge_atTop 1)] with N hN hm
  have hN1' : N1 ≤ N := le_of_max_le_left hN
  have hN1'' : 1 ≤ N := le_of_max_le_right hN
  obtain ⟨hmN, -⟩ := fve_B_m_facts hδ0 (by linarith) N
  have hJl := hJ _ N hm hmN
  have hFl : (mu p (fvp_d_Few ν N)).toReal ≤ CA * (N : ℝ) ^ (-3 : ℝ) := hCA N hN1''
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1''
  have e : (N : ℝ) ^ (-3 : ℝ) = (N : ℝ) ^ (-2 : ℝ) * (N : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hN0]; norm_num
  have hNb : |CA| / (ε₂ * cJ) < N := lt_of_lt_of_le hN1 (by exact_mod_cast hN1')
  rw [div_lt_iff₀ (by positivity)] at hNb
  have h2 : 0 < (N : ℝ) ^ (-2 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have h3 : CA * (N : ℝ)⁻¹ ≤ ε₂ * cJ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hN0]
    nlinarith [le_abs_self CA]
  calc (mu p (fvp_d_Few ν N)).toReal ≤ CA * (N : ℝ) ^ (-3 : ℝ) := hFl
    _ = (CA * (N : ℝ)⁻¹) * (N : ℝ) ^ (-2 : ℝ) := by rw [e]; ring
    _ ≤ (ε₂ * cJ) * (N : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right h3 h2.le
    _ = ε₂ * (cJ * (N : ℝ) ^ (-2 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJl hε₂.le

lemma fvp_d_sig_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (μ0 : ℝ) (hμ : 0 ≤ μ0) :
    δ ^ (1 + μ0) ≤ fve_B_sig δ ^ (2 + 2 * μ0) := by
  have h1 : √δ ≤ fve_B_sig δ := by
    unfold fve_B_sig
    exact Real.sqrt_le_sqrt (le_div_self hδ0.le (by linarith) (by linarith))
  have e : δ ^ (1 + μ0) = √δ ^ (2 + 2 * μ0) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ0.le]; congr 1; ring
  rw [e]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) h1 (by linarith)

/-- **Mass of the endpoint box**: `μ(B_N^δ(C)) ≥ c δ^{1+μ} μ(J > m)` for large `N`. -/
theorem fvp_d_Bmass {p : unitInterval} {ν δ C : ℝ} (hp0 : 0 < (p : ℝ)) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hν : ν < 1 / 2) (hC : 4 ≤ C) (hF : fve_FewF p ν) {cJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ m n : ℕ, 1 ≤ m → m ≤ n → cJ * (n : ℝ) ^ (-2 : ℝ) ≤ (mu p (fve_B_Jn m)).toReal)
    {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat) {cl : ℝ}
    (hcl : ∀ s : ℝ, 0 < s → s ≤ 1 → cl * s ^ (2 + 2 * GMS.coneMu p) ≤
        (Mhat {γ : PathT | s < (γ fve_B_e).1 ∧ (γ fve_B_e).1 < 2 * s ∧
          s < (γ fve_B_e).2 ∧ (γ fve_B_e).2 < 2 * s}).toReal) (hcl0 : 0 < cl) :
    ∀ᶠ N in atTop, cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4 * δ ^ (1 + GMS.coneMu p) *
        (mu p (fve_B_Jn (fve_m δ N))).toReal ≤ (mu p (fve_Box ν C δ N)).toReal := by
  set a := 2 + 2 * GMS.coneMu p
  have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
  have hσ := fve_B_sig_pos hδ0 hδ1
  set L := cl * (3 / 5 * fve_B_sig δ) ^ a with hL
  have hL0 : 0 < L := by positivity
  filter_upwards [fve_B_meander_low hM hcl hcl0 hδ0 hδ1 hν,
    fvp_d_Few_small hδ0 hδ1 hF hcJ hJ (ε₂ := L / 4) (by positivity)] with N h1 h2
  set m := fve_m δ N
  obtain ⟨hmN, -⟩ := fve_B_m_facts hδ0 (by linarith) N
  have hW : (mu p (fve_B_Wref ν δ N)).toReal ≤ (mu p (fve_Box ν C δ N)).toReal := by
    rw [← fve_B_ae_eq p (W := fve_B_Wref ν δ N) (m := m) (fun X hX => hX.1)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_)
    exact ⟨hX.2, fvp_d_histBox_mono (by norm_num) hC hX.1⟩
  have hBad : fve_B_Bad ν δ N ⊆ fvp_d_Few ν N := fun X hX => ⟨m, hmN, hX⟩
  have hu : (mu p (fve_B_Jn m ∩ (fve_B_Wref ν δ N ∪ fve_B_Bad ν δ N))).toReal ≤
      (mu p (fve_B_Wref ν δ N)).toReal + (mu p (fvp_d_Few ν N)).toReal := by
    rw [← measureReal_def, ← measureReal_def, ← measureReal_def]
    exact (measureReal_mono Set.inter_subset_right).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_mono hBad)))
  have e : (3 / 5 * fve_B_sig δ) ^ a = (3 / 5) ^ a * fve_B_sig δ ^ a :=
    Real.mul_rpow (by norm_num) hσ.le
  have hs := fvp_d_sig_rpow hδ0 hδ1 _ hμ0.le
  have hJ0 : 0 ≤ (mu p (fve_B_Jn m)).toReal := ENNReal.toReal_nonneg
  have h3 : cl * (3 / 5) ^ a / 4 * δ ^ (1 + GMS.coneMu p) ≤ L / 4 := by
    rw [hL, e]
    have : 0 < cl * (3 / 5 : ℝ) ^ a := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_right h3 hJ0
  nlinarith

/-! ## The per-`δ` domination -/

lemma fvp_d_lint_w_le (δ ν : ℝ) (N : ℕ) (g : fvx_E 1 →ᵇ ℝ≥0) (x : List Sym) :
    fvp_d_w δ ν N g x ≤ (nndist g 0 : ℝ≥0∞) := by
  refine iSup₂_le fun X' _ => ?_
  unfold fvp_d_F0; split_ifs
  · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g _)
  · exact le_rfl

set_option maxHeartbeats 1000000 in
/-- **Per-`δ` domination** (the first paragraph of the proof of Proposition `ed-full-ac`). -/
theorem fvp_d_dom {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} (hp0 : 0 < (p : ℝ)) (hν : ν < 1 / 2)
    (hF : fve_FewF p ν) {cJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ m n : ℕ, 1 ≤ m → m ≤ n → cJ * (n : ℝ) ^ (-2 : ℝ) ≤ (mu p (fve_B_Jn m)).toReal)
    {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat) {cl : ℝ}
    (hcl : ∀ s : ℝ, 0 < s → s ≤ 1 → cl * s ^ (2 + 2 * GMS.coneMu p) ≤
        (Mhat {γ : PathT | s < (γ fve_B_e).1 ∧ (γ fve_B_e).1 < 2 * s ∧
          s < (γ fve_B_e).2 ∧ (γ fve_B_e).2 < 2 * s}).toReal) (hcl0 : 0 < cl)
    {E : Measure (fvx_E 1)} [IsFiniteMeasure E] {C C₁ K : ℝ} (hC : 4 ≤ C) (hC₁ : 0 ≤ C₁)
    (hK : 1 ≤ K)
    (hdomM : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      (Mhat.restrict (fvp_d_S (fve_B_sig δ) (2 * C))).map (fvp_Phi δ) ≤
        ENNReal.ofReal (C₁ * δ ^ (1 + GMS.coneMu p)) • E.map (fvt_stop (1 - δ)))
    (h34 : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) → ∀ A : Set Seq,
      DepOn (Finset.Icc (-(fve_m δ n : ℤ)) (-1)) A →
      (mu p (A ∩ fve_Box ν C δ n ∩ fve_E ξ ε₁ n l)).toReal * (mu p (fve_Box ν C δ n)).toReal ≤
          K * (mu p (A ∩ fve_Box ν C δ n)).toReal *
            (mu p (fve_E ξ ε₁ n l ∩ fve_Box ν C δ n)).toReal)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (g : fvx_E 1 →ᵇ ℝ≥0) {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N → ∀ l : ℕ, fve_lOK ξ ε₀ N l →
      ∫⁻ X in fve_Box ν C δ N ∩ fve_E ξ ε₁ N l, (g (fvt_stop (1 - δ) (fvt_B N X)) : ℝ≥0∞) ∂(mu p)
        ≤ ENNReal.ofReal (K * C₁ / (cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4) *
            (∫⁻ w, (g (fvt_stop (1 - δ) w) : ℝ≥0∞) ∂E).toReal + ε) *
          mu p (fve_E ξ ε₁ N l) := by
  have hM1 : IsProbabilityMeasure Mhat := hM.1
  have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
  set c := cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4 with hc_def
  have hc : 0 < c := by positivity
  set D := δ ^ (1 + GMS.coneMu p) with hD_def
  have hD : 0 < D := by positivity
  set σ := fve_B_sig δ with hσ_def
  have hσ : 0 < σ := fve_B_sig_pos hδ0 hδ1
  have hC0 : 0 < C := by linarith
  set IE := (∫⁻ w, (g (fvt_stop (1 - δ) w) : ℝ≥0∞) ∂E).toReal with hIE_def
  have hIE : 0 ≤ IE := ENNReal.toReal_nonneg
  set FG := fvp_d_FG δ σ C g with hFG_def
  set IG := ∫ γ, FG γ ∂Mhat with hIG_def
  have hIG0 : 0 ≤ IG := integral_nonneg (fvp_d_FG_nonneg δ σ C g)
  have hIG : IG ≤ C₁ * D * IE :=
    fvp_d_FG_int hσ hC0 (by positivity) (hdomM δ hδ0 hδ1) g
  set Bg : ℝ := (nndist g 0 : ℝ) with hBg_def
  have hBg : 0 ≤ Bg := NNReal.coe_nonneg _
  set εa := ε * c * D / (6 * K) with hεa_def
  have hεa : 0 < εa := by positivity
  set εb := ε * c * D / (6 * K * (Bg + 1)) with hεb_def
  have hεb : 0 < εb := by positivity
  -- eventual facts
  have hconv := (fvp_d_conv hM FG _ (fvp_d_FG_lip hδ0.le (by linarith) hσ hC0 hg)).comp
    (fve_B_m_tendsto hδ0 hδ1)
  have e1 := hconv.eventually (Iio_mem_nhds (lt_add_of_pos_right IG hεa))
  have e2 := fvp_d_Bmass hp0 hδ0 hδ1 hν hC hF hcJ hJ hM hcl hcl0 (ν := ν)
  have e3 := fvp_d_Few_small hδ0 hδ1 hF hcJ hJ hεb (ν := ν)
  obtain ⟨N₀, hN₀⟩ := fvp_d_end_box (ν := ν) (by linarith : (1 : ℝ) ≤ C) hδ0 hδ1 hν
  obtain ⟨n34, h34'⟩ := h34 δ hδ0 hδ1
  -- smallness of the path errors
  have e4 : ∀ᶠ N : ℕ in atTop, (Lg : ℝ) * ((N : ℝ) ^ ν / √(fve_m δ N : ℝ)) < ε / (3 * K) := by
    obtain ⟨N4, hN4⟩ := fve_B_scale hδ0 hδ1 hν (θ := ε / (3 * K * ((Lg : ℝ) + 1) * σ))
      (by positivity)
    filter_upwards [eventually_ge_atTop N4] with N hN
    obtain ⟨hm1, -, -, -, -, hE⟩ := hN4 N hN
    have hsm : 0 < √(fve_m δ N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm1)
    have h1 : (N : ℝ) ^ ν / √(fve_m δ N : ℝ) ≤ ε / (3 * K * ((Lg : ℝ) + 1)) := by
      rw [div_le_iff₀ hsm]
      refine hE.trans (le_of_eq ?_)
      rw [← hσ_def]
      field_simp
    have h2 : (Lg : ℝ) * (ε / (3 * K * ((Lg : ℝ) + 1))) < ε / (3 * K) := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < ε * (3 * K) := by positivity
      nlinarith [Lg.2]
    exact (mul_le_mul_of_nonneg_left h1 Lg.2).trans_lt h2
  have hsN : Tendsto (fun N : ℕ => (Lg : ℝ) * (2 / √(N : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h.const_mul (Lg : ℝ)
  have e5 := hsN.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and (e5.and
    ((eventually_ge_atTop N₀).and ((eventually_ge_atTop n34).and (eventually_ge_atTop 1))))))))
  refine ⟨n₀, fun N hN l hl => ?_⟩
  obtain ⟨he1, he2, he3, he4, he5, hNN₀, hN34, hN1⟩ := hn₀ N hN
  simp only [Function.comp, Set.mem_Iio] at he1 he5
  obtain ⟨hm1, hend⟩ := hN₀ N hNN₀
  set m := fve_m δ N with hm_def
  set B := fve_Box ν C δ N with hB_def
  set E' := fve_E ξ ε₁ N l with hE'_def
  set J := fve_B_Jn m with hJ_def
  set η := (Lg : ℝ) * (2 / √(N : ℝ)) with hη_def
  set η' := (Lg : ℝ) * ((N : ℝ) ^ ν / √(m : ℝ)) with hη'_def
  have hη0 : 0 ≤ η := by positivity
  have hη'0 : 0 ≤ η' := by positivity
  by_cases hodd : ¬ Odd (N + l)
  · rw [show E' = ∅ from fve_B_E_empty hodd, Set.inter_empty, Measure.restrict_empty,
      lintegral_zero_measure]
    exact zero_le
  push Not at hodd
  have hBm := fvp_d_Box_meas ν C δ N
  have hEm : MeasurableSet E' := fvu_E_meas ξ ε₁ N l
  have hJm : MeasurableSet J := fve_B_measurable_Jn m
  set w := fvp_d_w δ ν N g with hw_def
  -- S1: block path ≤ history function
  have S1 : ∫⁻ X in B ∩ E', (g (fvt_stop (1 - δ) (fvt_B N X)) : ℝ≥0∞) ∂(mu p) ≤
      ∫⁻ X in B ∩ E', w (fve_B_seg m X) ∂(mu p) + ENNReal.ofReal η * mu p (B ∩ E') := by
    rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (GMS.XA.ae_noflex p)] with X hX
    exact fvp_d_a hδ0 hδ1 hN1 hm1 hg hX
  -- S3: history function on the box ≤ meander test
  have hJ0 : 0 < (mu p J).toReal := by
    have h2 := Real.rpow_pos_of_pos (show (0 : ℝ) < N by exact_mod_cast hN1) (-2 : ℝ)
    exact lt_of_lt_of_le (mul_pos hcJ h2) (hJ m N hm1 (fve_B_m_facts hδ0 (by linarith) N).1)
  have hFGint : Integrable (fun X => FG (fvp_d_gam m X)) ((mu p).restrict J) :=
    Integrable.of_bound (FG.continuous.measurable.comp (fvp_d_gam_meas m)).aestronglyMeasurable
      ‖FG‖ (ae_of_all _ fun X => FG.norm_coe_le_norm _)
  have hint : (∫ X in J, FG (fvp_d_gam m X) ∂(mu p)) ≤ (IG + εa) * (mu p J).toReal := by
    have := he1.le
    rwa [div_le_iff₀ hJ0] at this
  have S3 : ∫⁻ X in B, w (fve_B_seg m X) ∂(mu p) ≤
      ENNReal.ofReal ((IG + εa) * (mu p J).toReal) + ENNReal.ofReal η' * mu p B +
        ENNReal.ofReal Bg * mu p (fvp_d_Few ν N) := by
    have hpt : ∀ᵐ X ∂((mu p).restrict B), w (fve_B_seg m X) ≤
        ENNReal.ofReal (FG (fvp_d_gam m X)) + ENNReal.ofReal η' +
          (fvp_d_Few ν N).indicator (fun _ => ENNReal.ofReal Bg) X := by
      filter_upwards [ae_restrict_of_ae (GMS.XA.ae_noflex p), ae_restrict_mem hBm] with X hX hXB
      refine (fvp_d_b hδ0 hδ1 (by linarith) hm1 hg hX (hend X hXB hX)).trans ?_
      rw [ENNReal.ofReal_add (fvp_d_FG_nonneg _ _ _ _ _) hη'0]
      gcongr
      split_ifs with hP
      · exact zero_le
      · rw [Set.indicator_of_mem (fvp_d_notPw_Few hXB hP (fve_B_m_facts hδ0 (by linarith) N).1),
          ← ENNReal.ofReal_coe_nnreal]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator (fvp_d_Few_meas ν N)),
      lintegral_add_right _ measurable_const, setLIntegral_const]
    gcongr
    · calc ∫⁻ X in B, ENNReal.ofReal (FG (fvp_d_gam m X)) ∂(mu p)
          ≤ ∫⁻ X in J, ENNReal.ofReal (FG (fvp_d_gam m X)) ∂(mu p) :=
            lintegral_mono_set fvp_d_Box_Jn
        _ = ENNReal.ofReal (∫ X in J, FG (fvp_d_gam m X) ∂(mu p)) :=
            (ofReal_integral_eq_lintegral_ofReal hFGint
              (Eventually.of_forall fun X => fvp_d_FG_nonneg _ _ _ _ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hint
    · calc ∫⁻ X in B, (fvp_d_Few ν N).indicator (fun _ => ENNReal.ofReal Bg) X ∂(mu p)
          ≤ ∫⁻ X, (fvp_d_Few ν N).indicator (fun _ => ENNReal.ofReal Bg) X ∂(mu p) :=
            setLIntegral_le_lintegral _ _
        _ = _ := lintegral_indicator_const (fvp_d_Few_meas ν N) _
  -- real bound for S3
  set μB := (mu p B).toReal with hμB
  set μJ := (mu p J).toReal with hμJ
  set μF := (mu p (fvp_d_Few ν N)).toReal with hμF
  set R := (IG + εa + Bg * εb) / (c * D) + η' with hR_def
  have hcJB : c * D * μJ ≤ μB := he2
  have hFJ : μF ≤ εb * μJ := he3
  have hR0 : 0 ≤ R := by positivity
  have S3' : ∫⁻ X in B, w (fve_B_seg m X) ∂(mu p) ≤ ENNReal.ofReal (R * μB) := by
    refine S3.trans ((le_of_eq (b := ENNReal.ofReal ((IG + εa) * μJ + η' * μB + Bg * μF)) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) B),
        ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fvp_d_Few ν N)),
        ← ENNReal.ofReal_mul hη'0, ← ENNReal.ofReal_mul hBg,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    · have hJB' : μJ ≤ μB / (c * D) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h1 : (IG + εa + Bg * εb) * μJ ≤ (IG + εa + Bg * εb) * (μB / (c * D)) :=
        mul_le_mul_of_nonneg_left hJB' (by positivity)
      have h2 : Bg * μF ≤ Bg * (εb * μJ) := mul_le_mul_of_nonneg_left hFJ hBg
      have e : R * μB = (IG + εa + Bg * εb) * (μB / (c * D)) + η' * μB := by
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
  have hfin : K * R + η ≤ K * C₁ / c * IE + ε := by
    have hεsum : εa + Bg * εb ≤ ε * c * D / (3 * K) := by
      have : Bg * εb ≤ ε * c * D / (6 * K) := by
        rw [hεb_def, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < ε * c * D := by positivity
        nlinarith
      have e : ε * c * D / (3 * K) = ε * c * D / (6 * K) + ε * c * D / (6 * K) := by
        field_simp; ring
      rw [e, hεa_def]; linarith
    have h1 : (IG + εa + Bg * εb) / (c * D) ≤ C₁ * IE / c + ε / (3 * K) := by
      rw [div_le_iff₀ (by positivity)]
      have e : (C₁ * IE / c + ε / (3 * K)) * (c * D) = C₁ * D * IE + ε * c * D / (3 * K) := by
        field_simp
      rw [e]; linarith
    have h2 : K * R ≤ K * C₁ / c * IE + ε / 3 + K * η' := by
      have : K * R ≤ K * (C₁ * IE / c + ε / (3 * K) + η') := by
        rw [hR_def]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e : K * (C₁ * IE / c + ε / (3 * K) + η') = K * C₁ / c * IE + ε / 3 + K * η' := by
        field_simp
      linarith
    have h3 : K * η' ≤ ε / 3 := by
      have := he4.le
      rw [le_div_iff₀ (by positivity)] at this; linarith
    linarith [he5.le]
  calc _ ≤ ∫⁻ X in B ∩ E', w (fve_B_seg m X) ∂(mu p) + ENNReal.ofReal η * mu p (B ∩ E') := S1
    _ ≤ ENNReal.ofReal (K * R) * mu p (B ∩ E') + ENNReal.ofReal η * mu p (B ∩ E') := by gcongr
    _ = ENNReal.ofReal (K * R + η) * mu p (B ∩ E') := by
        rw [ENNReal.ofReal_add (by positivity) hη0, add_mul]
    _ ≤ ENNReal.ofReal (K * C₁ / c * IE + ε) * mu p E' :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hfin) (measure_mono Set.inter_subset_right)

end FV
