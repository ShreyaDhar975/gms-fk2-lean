import FV.Open48Disc1

/-!
# FV result 46: deterministic path comparisons

For `m = ⌊(1−δ)N⌋ ≥ 1` and a word `X` with all `F` identified:
* `fvp_d_stopB_Phi`: the block path `B_N` stopped at `1 − δ` is within `2/√N` of the rescaled
  backwards meander path `Φ_δ(Zᵐ[τ_{−1}X]|_{[−1,0]})` (sup norm);
* `fvp_d_gam_close`: two words with the same `X_{−m}⋯X_{−1}`, burger-free backward windows and
  at most `N^ν` flexible orders in each backward window `X(−j,−1)`, `j ≤ m`, have backwards
  paths within `N^ν/√m`;
* `fvp_d_end_box`: on the endpoint box `B_N^δ(C)` the endpoint `Zᵐ(−1)` lies in
  `[σ/C, (3/2)Cσ]²`, `σ = √(δ/(1−δ))`, for large `N`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS.XA (PathT)

lemma fvp_d_ineq {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hba : b ≤ c * a) (hgap : c ^ 2 * a ^ 2 - b ^ 2 ≤ 1) (hu : u ≤ c ^ 2) :
    a * (u - b ^ 2 / (c ^ 2 * a ^ 2) * u) + (c * a / b - 1) * (a * (b ^ 2 / (c ^ 2 * a ^ 2) * u))
      ≤ 2 / a := by
  have key : a * (u - b ^ 2 / (c ^ 2 * a ^ 2) * u) +
      (c * a / b - 1) * (a * (b ^ 2 / (c ^ 2 * a ^ 2) * u)) =
      u * ((c * a - b) * (c * a + 2 * b)) / (c ^ 2 * a) := by
    field_simp; ring
  rw [key, div_le_div_iff₀ (by positivity) ha]
  have h1 : (c * a - b) * (c * a + 2 * b) ≤ 2 * (c ^ 2 * a ^ 2 - b ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hba) (mul_pos hc ha).le]
  have h2 : 0 ≤ (c * a - b) * (c * a + 2 * b) := mul_nonneg (by linarith) (by positivity)
  have h3 : u * ((c * a - b) * (c * a + 2 * b)) ≤ c ^ 2 * 2 := by
    calc u * ((c * a - b) * (c * a + 2 * b)) ≤ c ^ 2 * (2 * (c ^ 2 * a ^ 2 - b ^ 2)) :=
          mul_le_mul hu h1 h2 (by positivity)
      _ ≤ c ^ 2 * 2 := by nlinarith [sq_nonneg c]
  nlinarith

/-- Rescaling between `Zᵐ` and `Zᴺ`. -/
lemma fvp_d_Zn_scale {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {Z : Seq} (hZ : ∀ k, Y Z k ≠ .flex)
    (t t' : Icc (-1 : ℝ) 1) (h : (m : ℝ) * t = N * t') :
    √(m : ℝ) • GMS.ZnPath m Z 1 t = √(N : ℝ) • GMS.ZnPath N Z 1 t' := by
  rw [GMS.ZnPath_apply m hm Z hZ, GMS.ZnPath_apply N hN Z hZ, smul_smul, smul_smul, h]
  have hm0 : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hN0 : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  rw [mul_inv_cancel₀ hm0.ne', mul_inv_cancel₀ hN0.ne']

lemma fvp_d_stopB_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) (X : Seq) (s : Icc (0 : ℝ) 1)
    (t : Icc (-1 : ℝ) 1) (ht : (t : ℝ) = -min (s : ℝ) (1 - δ)) :
    fvt_stop (1 - δ) (fvt_B N X) s = GMS.ZnPath N (GMS.FS.tr (-1) X) 1 t := by
  simp only [fvt_stop, fvt_B, fvt_clamp, fvt_lin, ContinuousMap.comp_apply,
    ContinuousMap.curry_apply, ContinuousMap.coe_mk]
  congr 1
  apply Subtype.ext
  have h0 : 0 ≤ min (s : ℝ) (1 - δ) := le_min s.2.1 (by linarith)
  have h1 : min (s : ℝ) (1 - δ) ≤ 1 := (min_le_left _ _).trans s.2.2
  simp only [coe_projIcc]
  rw [ht, min_eq_right h1, max_eq_right h0, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

lemma fvp_d_Phi_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) (X : Seq) (s : Icc (0 : ℝ) 1)
    (t : Icc (-1 : ℝ) 1) (ht : (t : ℝ) = -(min (s : ℝ) (1 - δ) / (1 - δ))) :
    fvp_Phi δ (fvp_d_gam m X) s = √(1 - δ) • GMS.ZnPath m (GMS.FS.tr (-1) X) 1 t := by
  have h0 : 0 ≤ min (s : ℝ) (1 - δ) / (1 - δ) :=
    div_nonneg (le_min s.2.1 (by linarith)) (by linarith)
  have h1 : min (s : ℝ) (1 - δ) / (1 - δ) ≤ 1 :=
    (div_le_one (by linarith)).2 (min_le_right _ _)
  simp only [fvp_Phi, fvp_d_gam, ContinuousMap.coe_mk, GMS.PS.negHalf_apply]
  congr 2
  apply Subtype.ext
  rw [GMS.XA.coe_rhoN, ht]
  simp only [fvp_negT, coe_projIcc]
  rw [min_eq_right (show -(min (s : ℝ) (1 - δ) / (1 - δ)) ≤ 1 by linarith),
    max_eq_right (show (-1 : ℝ) ≤ -(min (s : ℝ) (1 - δ) / (1 - δ)) by linarith),
    min_eq_left (show -(min (s : ℝ) (1 - δ) / (1 - δ)) ≤ 0 by linarith)]

/-- **Block path versus the rescaled meander path.** -/
theorem fvp_d_stopB_Phi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {N : ℕ} (hN : 1 ≤ N)
    (hm : 1 ≤ fve_m δ N) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) :
    dist (fvt_stop (1 - δ) (fvt_B N X)) (fvp_Phi δ (fvp_d_gam (fve_m δ N) X)) ≤
      2 / √(N : ℝ) := by
  set m := fve_m δ N with hmdef
  obtain ⟨-, hm1, hm2, -⟩ := fve_B_m_facts hδ0 (by linarith) N
  have hZ := GMS.PS.noflex_tr hX (-1)
  set Z := GMS.FS.tr (-1) X
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set a := √(N : ℝ) with ha_def
  set b := √(m : ℝ) with hb_def
  set c := √(1 - δ) with hc_def
  have ha : 0 < a := Real.sqrt_pos.2 hN0
  have hb : 0 < b := Real.sqrt_pos.2 hm0
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = N := Real.sq_sqrt hN0.le
  have hb2 : b ^ 2 = m := Real.sq_sqrt hm0.le
  have hc2 : c ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hba2 : b ^ 2 ≤ (c * a) ^ 2 := by rw [mul_pow, ha2, hb2, hc2]; exact hm1
  have hba : b ≤ c * a := (pow_le_pow_iff_left₀ hb.le (by positivity) two_ne_zero).1 hba2
  have hgap : c ^ 2 * a ^ 2 - b ^ 2 ≤ 1 := by rw [ha2, hb2, hc2]; linarith
  refine (ContinuousMap.dist_le (by positivity)).2 fun s => ?_
  set u := min (s : ℝ) (1 - δ) with hu_def
  have hu0 : 0 ≤ u := le_min s.2.1 (by linarith)
  have hu1 : u ≤ 1 - δ := min_le_right _ _
  have hv0 : 0 ≤ u / (1 - δ) := div_nonneg hu0 (by linarith)
  have hv1 : u / (1 - δ) ≤ 1 := (div_le_one (by linarith)).2 hu1
  set t0 : Icc (-1 : ℝ) 1 := ⟨-u, by constructor <;> linarith⟩
  set t1 : Icc (-1 : ℝ) 1 := ⟨-(u / (1 - δ)), by constructor <;> linarith⟩
  rw [fvp_d_stopB_eq hδ0 (by linarith) N X s t0 rfl, fvp_d_Phi_eq hδ0 (by linarith) m X s t1 rfl]
  set r := b ^ 2 / (c ^ 2 * a ^ 2) with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hr_def, div_le_one (by positivity)]; nlinarith
  have hru : 0 ≤ r * u := mul_nonneg hr0 hu0
  have hru1 : r * u ≤ 1 := by nlinarith
  set t' : Icc (-1 : ℝ) 1 := ⟨-(r * u), by constructor <;> linarith⟩
  have hscale := fvp_d_Zn_scale hm hN hZ t1 t' (by
      simp only [t1, t', hr_def]
      rw [hb2, ha2, hc2]
      field_simp)
  set A := GMS.ZnPath N Z 1 t0
  set B := GMS.ZnPath N Z 1 t'
  have hR : √(1 - δ) • GMS.ZnPath m Z 1 t1 = (c * a / b) • B := by
    rw [← hc_def]
    have : GMS.ZnPath m Z 1 t1 = (a / b) • B := by
      rw [div_eq_inv_mul, mul_smul, ← hscale, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    rw [this, smul_smul, mul_div_assoc]
  rw [hR, dist_eq_norm]
  have hAB : ‖A - B‖ ≤ a * (u - r * u) := by
    refine (GMS.PS.Zn_lip hN hZ _ _).trans (le_of_eq ?_)
    simp only [t0, t']
    rw [show -u - -(r * u) = -(u - r * u) by ring, abs_neg, abs_of_nonneg (by nlinarith)]
  have hB : ‖B‖ ≤ a * (r * u) := by
    refine (GMS.PS.Zn_small hN hZ _).trans (le_of_eq ?_)
    simp only [t']
    rw [abs_neg, abs_of_nonneg hru]
  have hκ : 1 ≤ c * a / b := by rw [le_div_iff₀ hb, one_mul]; exact hba
  calc ‖A - (c * a / b) • B‖ = ‖(A - B) - (c * a / b - 1) • B‖ := by
        congr 1; rw [sub_smul, one_smul]; abel
    _ ≤ ‖A - B‖ + ‖(c * a / b - 1) • B‖ := norm_sub_le _ _
    _ = ‖A - B‖ + (c * a / b - 1) * ‖B‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    _ ≤ a * (u - r * u) + (c * a / b - 1) * (a * (r * u)) := by
        gcongr
    _ ≤ 2 / a := fvp_d_ineq ha hb hc hba hgap (by rw [hc2]; exact hu1)

/-! ## Two words with the same recent history -/

lemma fvp_d_linInterp_close {a b : ℤ → ℝ × ℝ} {m : ℕ} {θ : ℝ}
    (h : ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → ‖a k - b k‖ ≤ θ) {x : ℝ} (hx0 : -(m : ℝ) ≤ x)
    (hx1 : x ≤ 0) : ‖linInterp a x - linInterp b x‖ ≤ θ := by
  have hfl : -(m : ℤ) ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; exact hx0)
  have hfu : ⌊x⌋ ≤ 0 := Int.floor_nonpos hx1
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  have e : linInterp a x - linInterp b x = (1 - Int.fract x) • (a ⌊x⌋ - b ⌊x⌋) +
      Int.fract x • (a (⌊x⌋ + 1) - b (⌊x⌋ + 1)) := by
    simp only [linInterp, smul_sub]; abel
  rw [e]
  have h1 : ‖(1 - Int.fract x) • (a ⌊x⌋ - b ⌊x⌋)‖ ≤ (1 - Int.fract x) * θ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (h _ hfl hfu) (by linarith)
  have h2 : ‖Int.fract x • (a (⌊x⌋ + 1) - b (⌊x⌋ + 1))‖ ≤ Int.fract x * θ := by
    rcases eq_or_lt_of_le hf0 with h0 | h0
    · rw [← h0, zero_smul, norm_zero, zero_mul]
    · rw [norm_smul, Real.norm_of_nonneg hf0]
      refine mul_le_mul_of_nonneg_left (h _ (by omega) ?_) hf0
      have : (⌊x⌋ : ℝ) < x := by
        have := Int.floor_add_fract x
        linarith
      have : (⌊x⌋ : ℝ) < 0 := by linarith
      have : ⌊x⌋ < 0 := by exact_mod_cast this
      omega
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (1 - Int.fract x) * θ + Int.fract x * θ := add_le_add h1 h2
    _ = θ := by ring

/-- The window property used for the comparison: the backward windows `X(−j,−1)`, `1 ≤ j ≤ m`,
have no burgers and at most `θ` flexible orders. -/
def fvp_d_Pw (m : ℕ) (θ : ℝ) (X : Seq) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ m → (window X (-(j : ℤ)) (-1)).burgers = [] ∧
    (GMS.XA.cF (window X (-(j : ℤ)) (-1)) : ℝ) ≤ θ

lemma fvp_d_window_eq {m : ℕ} {X X' : Seq} (h : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), X i = X' i)
    {j : ℕ} (hj : j ≤ m) : window X (-(j : ℤ)) (-1) = window X' (-(j : ℤ)) (-1) :=
  GMS.FK2.window_congr_Icc fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)

lemma fvp_d_Pw_congr {m : ℕ} {θ : ℝ} {X X' : Seq}
    (h : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), X i = X' i) (hP : fvp_d_Pw m θ X) :
    fvp_d_Pw m θ X' := fun j hj1 hj2 => by
  rw [← fvp_d_window_eq h hj2]; exact hP j hj1 hj2

lemma fvp_d_window_tr (X : Seq) (j : ℕ) :
    window (GMS.FS.tr (-1) X) (1 - j) 0 = window X (-(j : ℤ)) (-1) := by
  rw [GMS.FS.window_tr]; congr 1; ring

lemma fvp_d_Dint_close {m : ℕ} {θ : ℝ} {X X' : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (hX' : ∀ k, Y X' k ≠ .flex) (h : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), X i = X' i)
    (hP : fvp_d_Pw m θ X) (hθ : 0 ≤ θ) (k : ℤ) (hk0 : -(m : ℤ) ≤ k) (hk1 : k ≤ 0) :
    ‖GMS.Dint (GMS.FS.tr (-1) X) k - GMS.Dint (GMS.FS.tr (-1) X') k‖ ≤ θ := by
  have hZ := GMS.PS.noflex_tr hX (-1)
  have hZ' := GMS.PS.noflex_tr hX' (-1)
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨(-k).toNat, by omega⟩
  have hjm : j ≤ m := by omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [GMS.Dint, GMS.dWalk, GMS.dStarWalk, Sheffield.walk, hθ]
  have hcrd : ∀ (Z : Seq) (b : Burger), GMS.XA.crd b (GMS.Dint Z (-(j : ℤ))) =
      (GMS.XA.dB Z b (-(j : ℤ)) : ℝ) := fun Z b => by
    cases b
    · rfl
    · rfl
  refine GMS.PS.norm_le_of_crd fun b => ?_
  have hw := fvp_d_window_eq h hjm
  obtain ⟨hb0, hcF⟩ := hP j hj hjm
  have hb0' : (window X' (-(j : ℤ)) (-1)).burgers = [] := by rw [← hw]; exact hb0
  have h1 := GMS.PS.Dm_bounds hZ b j (by rw [fvp_d_window_tr]; exact hb0)
  have h2 := GMS.PS.Dm_bounds hZ' b j (by rw [fvp_d_window_tr]; exact hb0')
  rw [fvp_d_window_tr] at h1 h2
  rw [← hw] at h2
  have e : GMS.XA.crd b (GMS.Dint (GMS.FS.tr (-1) X) (-(j : ℤ)) -
      GMS.Dint (GMS.FS.tr (-1) X') (-(j : ℤ))) =
      (GMS.XA.dB (GMS.FS.tr (-1) X) b (-(j : ℤ)) : ℝ) - GMS.XA.dB (GMS.FS.tr (-1) X') b (-(j : ℤ)) := by
    rw [← hcrd, ← hcrd]; cases b <;> rfl
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Two words with the same recent history have close backwards paths.** -/
theorem fvp_d_gam_close {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) {X X' : Seq}
    (hX : ∀ k, Y X k ≠ .flex) (hX' : ∀ k, Y X' k ≠ .flex)
    (h : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), X i = X' i) (hP : fvp_d_Pw m θ X) :
    dist (fvp_d_gam m X) (fvp_d_gam m X') ≤ θ / √(m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
  simp only [fvp_d_gam, GMS.PS.negHalf_apply]
  rw [GMS.ZnPath_apply m hm _ (GMS.PS.noflex_tr hX (-1)),
    GMS.ZnPath_apply m hm _ (GMS.PS.noflex_tr hX' (-1)), dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), GMS.XA.coe_rhoN]
  have ht := t.2.1
  rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hs]
  refine fvp_d_linInterp_close (fvp_d_Dint_close hX hX' h hP hθ) ?_ ?_
  · have : -1 ≤ min (t : ℝ) 0 := le_min ht (by norm_num)
    nlinarith
  · exact mul_nonpos_of_nonneg_of_nonpos hm0.le (min_le_right _ _)

/-! ## The endpoint on the endpoint box -/

theorem fvp_d_end_box {ν C δ : ℝ} (hC : 1 ≤ C) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hν : ν < 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ fve_m δ N ∧ ∀ X ∈ fve_Box ν C δ N, (∀ k, Y X k ≠ .flex) →
      ∀ b : Burger, fve_B_sig δ / C ≤ GMS.XA.crd b (fvp_d_gam (fve_m δ N) X fve_B_e) ∧
        GMS.XA.crd b (fvp_d_gam (fve_m δ N) X fve_B_e) ≤ 3 / 2 * C * fve_B_sig δ := by
  obtain ⟨N₀, hN⟩ := fve_B_scale hδ0 hδ1 hν (θ := 1 / 10) (by norm_num)
  refine ⟨N₀, fun N hN0 => ?_⟩
  obtain ⟨hm1, hA, hB, -, -, hE⟩ := hN N hN0
  refine ⟨hm1, fun X hXB hX b => ?_⟩
  set m := fve_m δ N
  set σ := fve_B_sig δ
  obtain ⟨hb, hh1, hh2, hc1, hc2, hf⟩ := hXB.2
  have hZ := GMS.PS.noflex_tr hX (-1)
  have hw : window (GMS.FS.tr (-1) X) (1 - m) 0 = reduce (segment X (-(m : ℤ)) (-1)) :=
    fvp_d_window_tr X m
  obtain ⟨k1, k2⟩ := fve_B_count hm1 hZ (by rw [hw]; exact hb) b
  rw [hw] at k1 k2
  have hgam : fve_B_Zend m (GMS.FS.tr (-1) X) = fvp_d_gam m X fve_B_e := rfl
  rw [hgam] at k1 k2
  have hO : √(δ * N) / C ≤ (GMS.XA.cO (reduce (segment X (-(m : ℤ)) (-1))) b : ℝ) ∧
      (GMS.XA.cO (reduce (segment X (-(m : ℤ)) (-1))) b : ℝ) ≤ C * √(δ * N) := by
    cases b
    · exact ⟨hc1, hc2⟩
    · exact ⟨hh1, hh2⟩
  have hF : (GMS.XA.cF (reduce (segment X (-(m : ℤ)) (-1))) : ℝ) ≤ C * (N : ℝ) ^ ν := hf
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm1)
  have hσ : 0 < σ := fve_B_sig_pos hδ0 hδ1
  have hC0 : 0 < C := by linarith
  set z := GMS.XA.crd b (fvp_d_gam m X fve_B_e)
  constructor
  · have h1 : √(m : ℝ) * σ / C ≤ √(m : ℝ) * z := by
      have : √(m : ℝ) * σ / C ≤ √(δ * N) / C := div_le_div_of_nonneg_right hB hC0.le
      linarith [hO.1]
    rw [mul_div_assoc] at h1
    exact le_of_mul_le_mul_left h1 hsm
  · have h1 : √(m : ℝ) * z ≤ √(m : ℝ) * (3 / 2 * C * σ) := by
      have e1 : C * √(δ * N) ≤ C * (10 / 9 * (√(m : ℝ) * σ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0.le
      have e2 : C * (N : ℝ) ^ ν ≤ C * (1 / 10 * (√(m : ℝ) * σ)) :=
        mul_le_mul_of_nonneg_left hE hC0.le
      have e3 : 0 ≤ C * (√(m : ℝ) * σ) := by positivity
      nlinarith [hO.2]
    exact le_of_mul_le_mul_left h1 hsm

/-- The endpoint bump `φ_up = clip(gBox_{σ/(2C), 2Cσ}/(σ/(2C)))`. -/
def fvp_d_phiUp (σ C : ℝ) : ℝ × ℝ → ℝ := fve_B_phi (fve_B_gBox (σ / (2 * C)) (2 * C * σ)) (σ / (2 * C))

lemma fvp_d_phiUp_lip {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C) :
    LipschitzWith (Real.toNNReal (1 / (σ / (2 * C)))) (fvp_d_phiUp σ C) :=
  fve_B_phi_lip (fve_B_gBox_L1 _ _) (by positivity)

lemma fvp_d_phiUp_nonneg (σ C : ℝ) (z : ℝ × ℝ) : 0 ≤ fvp_d_phiUp σ C z := fve_B_clip_nonneg _
lemma fvp_d_phiUp_le_one (σ C : ℝ) (z : ℝ × ℝ) : fvp_d_phiUp σ C z ≤ 1 := fve_B_clip_le_one _

lemma fvp_d_phiUp_one {σ C : ℝ} (hσ : 0 < σ) (hC : 1 ≤ C) {z : ℝ × ℝ}
    (h1 : σ / C ≤ z.1) (h2 : z.1 ≤ 3 / 2 * C * σ) (h3 : σ / C ≤ z.2) (h4 : z.2 ≤ 3 / 2 * C * σ) :
    fvp_d_phiUp σ C z = 1 := by
  have hC0 : 0 < C := by linarith
  have hw : 0 < σ / (2 * C) := by positivity
  apply fve_B_clip_one
  rw [le_div_iff₀ hw, one_mul]
  have e : σ / C - σ / (2 * C) = σ / (2 * C) := by field_simp; ring
  have e2 : σ / (2 * C) ≤ 2 * C * σ - 3 / 2 * C * σ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  simp only [fve_B_gBox, le_min_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma fvp_d_phiUp_supp {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C) {z : ℝ × ℝ}
    (h : 0 < fvp_d_phiUp σ C z) : z ∈ fvp_box σ (2 * C) := by
  have hg : 0 < fve_B_gBox (σ / (2 * C)) (2 * C * σ) z / (σ / (2 * C)) := fve_B_clip_pos h
  have hg' : 0 < fve_B_gBox (σ / (2 * C)) (2 * C * σ) z :=
    (div_pos_iff_of_pos_right (by positivity)).1 hg
  simp only [fve_B_gBox, lt_min_iff] at hg'
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hg'
  simp only [fvp_box, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

end FV
