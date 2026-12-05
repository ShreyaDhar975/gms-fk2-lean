import Mathlib

/-!
# Real-analysis lemmas for the tails of `(τ, −V(−τ))`
-/

open MeasureTheory Filter Topology Set Real

noncomputable section

namespace GMS
namespace FK2

/-- `∫_0^∞ t^{−2} e^{−b/t} dt = 1/b`. -/
lemma integral_inv_sq_exp' {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * exp (-b / t) = 1 / b := by
  set g : ℝ → ℝ := fun t => if 0 < t then exp (-b / t) / b else 0
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hg0 : g 0 = 0 := by simp [g]
    rw [ContinuousWithinAt, hg0]
    have h1 : Tendsto (fun t : ℝ => -b / t) (𝓝[>] 0) atBot := by
      have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hb
      exact (tendsto_neg_atTop_atBot.comp this).congr fun t => by
        simp [Function.comp, div_eq_mul_inv]
    have h2 : Tendsto (fun t : ℝ => exp (-b / t) / b) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp h1).div_const b
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [g, show (0 : ℝ) < t from ht]
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g ((x ^ 2)⁻¹ * exp (-b / x)) x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hd : HasDerivAt (fun t => exp (-b / t) / b) ((x ^ 2)⁻¹ * exp (-b / x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -b / t) (b / x ^ 2) x := by
        have := (hasDerivAt_inv hx0.ne').const_mul (-b)
        convert this using 1
        · ext t; simp [div_eq_mul_inv]
        · field_simp
      have := (h1.exp).div_const b
      convert this using 1
      field_simp
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx0] with t ht
    simp [g, ht]
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (x ^ 2)⁻¹ * exp (-b / x) := fun x _ => by positivity
  have hlim : Tendsto g atTop (𝓝 (1 / b)) := by
    have h1 : Tendsto (fun t : ℝ => -b / t) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun t : ℝ => exp (-b / t) / b) atTop (𝓝 (1 / b)) := by
      simpa using ((continuous_exp.tendsto 0).comp h1).div_const b
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [g, ht]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]
  simp [g]

lemma integrableOn_inv_sq_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ * exp (-b / t)) (Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  have := integral_inv_sq_exp' hb
  rw [h0] at this
  have : (0 : ℝ) < 1 / b := by positivity
  linarith

lemma integral_inv_sq_exp {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * exp (-b / t) = 1 / b := integral_inv_sq_exp' hb

/-- The Gaussian integral `∫ e^{−(a + b(v−c)²)/t} dv = e^{−a/t} √(π t / b)`. -/
lemma integral_gauss_shift {a b c t : ℝ} (ht : 0 < t) :
    ∫ v, exp (-(a + b * (v - c) ^ 2) / t) = exp (-a / t) * √(π / (b / t)) := by
  have e : ∀ v, exp (-(a + b * (v - c) ^ 2) / t) = exp (-a / t) * exp (-(b / t) * (v - c) ^ 2) := by
    intro v; rw [← exp_add]; congr 1; field_simp; ring
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  rw [integral_sub_right_eq_self (fun v => exp (-(b / t) * v ^ 2)) c, integral_gaussian]

lemma integrable_gauss_shift {a b c t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    Integrable fun v => exp (-(a + b * (v - c) ^ 2) / t) := by
  have e : (fun v => exp (-(a + b * (v - c) ^ 2) / t)) =
      fun v => exp (-a / t) * exp (-(b / t) * (v - c) ^ 2) := by
    ext v; rw [← exp_add]; congr 1; field_simp; ring
  rw [e]
  exact ((integrable_exp_neg_mul_sq (div_pos hb ht)).comp_sub_right c).const_mul _

/-- `∫_x^∞ (v + e)^{−2} dv = 1/(x + e)`. -/
lemma integral_inv_sq_shift {x e : ℝ} (hxe : 0 < x + e) :
    ∫ v in Ioi x, ((v + e) ^ 2)⁻¹ = 1 / (x + e) := by
  have hderiv : ∀ v ∈ Ici x, HasDerivAt (fun v => -(v + e)⁻¹) (((v + e) ^ 2)⁻¹) v := by
    intro v hv
    have hv0 : v + e ≠ 0 := by have : x ≤ v := hv; linarith
    have h := (((hasDerivAt_id' v).add_const e).inv hv0).neg
    rw [show -(-1 / (v + e) ^ 2) = ((v + e) ^ 2)⁻¹ by field_simp] at h
    exact h
  have hpos : ∀ v ∈ Ioi x, (0 : ℝ) ≤ ((v + e) ^ 2)⁻¹ := fun v _ => by positivity
  have hlim : Tendsto (fun v : ℝ => -(v + e)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_atTop_add_const_right _ e tendsto_id).inv_tendsto_atTop
    simpa using this.neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  simp

lemma integrableOn_inv_sq_shift {x e : ℝ} (hxe : 0 < x + e) :
    IntegrableOn (fun v => ((v + e) ^ 2)⁻¹) (Ioi x) := by
  have hderiv : ∀ v ∈ Ici x, HasDerivAt (fun v => -(v + e)⁻¹) (((v + e) ^ 2)⁻¹) v := by
    intro v hv
    have hv0 : v + e ≠ 0 := by have : x ≤ v := hv; linarith
    have h := (((hasDerivAt_id' v).add_const e).inv hv0).neg
    rw [show -(-1 / (v + e) ^ 2) = ((v + e) ^ 2)⁻¹ by field_simp] at h
    exact h
  have hpos : ∀ v ∈ Ioi x, (0 : ℝ) ≤ ((v + e) ^ 2)⁻¹ := fun v _ => by positivity
  have hlim : Tendsto (fun v : ℝ => -(v + e)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_atTop_add_const_right _ e tendsto_id).inv_tendsto_atTop
    simpa using this.neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim

lemma tendsto_mul_div_add (e : ℝ) : Tendsto (fun x : ℝ => x * (1 / (x + e))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => e / (x + e)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ e tendsto_id)
  have h : Tendsto (fun x : ℝ => 1 - e / (x + e)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-e))] with x hx
  have hxe : 0 < x + e := by linarith [le_max_right 0 (-e)]
  field_simp
  ring

lemma cauchy_den_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) : 0 < a + b * y ^ 2 := by
  have : 0 ≤ b * y ^ 2 := mul_nonneg hb.le (sq_nonneg y)
  linarith

lemma continuous_cauchy (A a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Continuous fun v : ℝ => A / (a + b * (v - c) ^ 2) :=
  continuous_const.div (continuous_const.add (continuous_const.mul
    ((continuous_id.sub continuous_const).pow 2))) fun _ => (cauchy_den_pos ha hb _).ne'

lemma cauchy_le {A a b y : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    A / (a + b * y ^ 2) ≤ A / b * (y ^ 2)⁻¹ := by
  have hy2 : 0 < y ^ 2 := pow_pos hy 2
  calc A / (a + b * y ^ 2) ≤ A / (b * y ^ 2) :=
        div_le_div_of_nonneg_left hA (mul_pos hb hy2) (by linarith)
    _ = A / b * (y ^ 2)⁻¹ := by field_simp

lemma cauchy_ge {A a b y d : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hy : 0 ≤ y) (hd0 : 0 ≤ d)
    (hd : a = b * d ^ 2) : A / b * ((y + d) ^ 2)⁻¹ ≤ A / (a + b * y ^ 2) := by
  have hyd : 0 < (y + d) ^ 2 ∨ y + d = 0 := by
    rcases (add_nonneg hy hd0).lt_or_eq with h | h
    · exact Or.inl (pow_pos h 2)
    · exact Or.inr h.symm
  rcases hyd with h | h
  · have hden : 0 < a + b * y ^ 2 ∨ a + b * y ^ 2 = 0 := by
      rcases (show 0 ≤ a + b * y ^ 2 by rw [hd]; positivity).lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'.symm
    rcases hden with h' | h'
    · calc A / b * ((y + d) ^ 2)⁻¹ = A / (b * (y + d) ^ 2) := by field_simp
        _ ≤ A / (a + b * y ^ 2) := by
          refine div_le_div_of_nonneg_left hA h' ?_
          rw [hd]; nlinarith [mul_nonneg (mul_nonneg hb.le hy) hd0]
    · -- `a + b y² = 0` forces `y = d = 0`, contradicting `0 < (y + d)²`
      have hs : b * (d ^ 2 + y ^ 2) = 0 := by rw [hd] at h'; linarith
      have hs' : d ^ 2 + y ^ 2 = 0 := (mul_eq_zero.1 hs).resolve_left hb.ne'
      have hy0 : y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (le_antisymm (by nlinarith [sq_nonneg d]) (sq_nonneg y))
      have hd0' : d = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (le_antisymm (by nlinarith [sq_nonneg y]) (sq_nonneg d))
      rw [hy0, hd0'] at h; simp at h
  · rw [h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
      mul_zero]
    exact div_nonneg hA (by rw [hd]; positivity)

/-- **Cauchy tail.** `x ∫_x^∞ A/(a + b(v−c)²) dv → A/b`. -/
theorem tendsto_cauchy_tail {A a b c : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * ∫ v in Ioi x, A / (a + b * (v - c) ^ 2)) atTop (𝓝 (A / b)) := by
  set d := √(a / b)
  have hd2 : d ^ 2 = a / b := sq_sqrt (div_pos ha hb).le
  have hd0 : 0 ≤ d := sqrt_nonneg _
  have hd : a = b * d ^ 2 := by rw [hd2]; field_simp
  have hint : ∀ x, c < x → IntegrableOn (fun v => A / (a + b * (v - c) ^ 2)) (Ioi x) := by
    intro x hx
    refine Integrable.mono' ((integrableOn_inv_sq_shift (e := -c) (by linarith)).const_mul (A / b))
      (continuous_cauchy A a b c ha hb).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
    have hv' : c < v := lt_trans hx hv
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hA (cauchy_den_pos ha hb _).le),
      ← sub_eq_add_neg]
    exact cauchy_le hA ha hb (by linarith)
  have hup : ∀ x, c < x → ∫ v in Ioi x, A / (a + b * (v - c) ^ 2) ≤ A / b * (1 / (x - c)) := by
    intro x hx
    rw [show A / b * (1 / (x - c)) = ∫ v in Ioi x, A / b * ((v + -c) ^ 2)⁻¹ by
      rw [integral_const_mul, integral_inv_sq_shift (by linarith)]; ring_nf]
    refine setIntegral_mono_on (hint x hx) ((integrableOn_inv_sq_shift (by linarith)).const_mul _)
      measurableSet_Ioi fun v hv => ?_
    have hv' : c < v := lt_trans hx hv
    rw [← sub_eq_add_neg]
    exact cauchy_le hA ha hb (by linarith)
  have hlow : ∀ x, c < x → A / b * (1 / (x - c + d)) ≤ ∫ v in Ioi x, A / (a + b * (v - c) ^ 2) := by
    intro x hx
    rw [show A / b * (1 / (x - c + d)) = ∫ v in Ioi x, A / b * ((v + (-c + d)) ^ 2)⁻¹ by
      rw [integral_const_mul, integral_inv_sq_shift (by linarith)]; ring_nf]
    refine setIntegral_mono_on ((integrableOn_inv_sq_shift (by linarith)).const_mul _) (hint x hx)
      measurableSet_Ioi fun v hv => ?_
    have hv' : c < v := lt_trans hx hv
    rw [show v + (-c + d) = (v - c) + d by ring]
    exact cauchy_ge hA hb (by linarith) hd0 hd
  have hU : Tendsto (fun x : ℝ => x * (A / b * (1 / (x - c)))) atTop (𝓝 (A / b)) := by
    have := (tendsto_mul_div_add (-c)).const_mul (A / b)
    simp only [mul_one] at this
    refine this.congr fun x => ?_
    rw [sub_eq_add_neg]; ring
  have hL : Tendsto (fun x : ℝ => x * (A / b * (1 / (x - c + d)))) atTop (𝓝 (A / b)) := by
    have := (tendsto_mul_div_add (-c + d)).const_mul (A / b)
    simp only [mul_one] at this
    refine this.congr fun x => ?_
    rw [show x - c + d = x + (-c + d) by ring]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_gt_atTop (max 0 c)] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    exact mul_le_mul_of_nonneg_left (hlow x (lt_of_le_of_lt (le_max_right _ _) hx)) hx0.le
  · filter_upwards [eventually_gt_atTop (max 0 c)] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    exact mul_le_mul_of_nonneg_left (hup x (lt_of_le_of_lt (le_max_right _ _) hx)) hx0.le

lemma integral_rpow_tail {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi x, t ^ (-(3 / 2) : ℝ) = 2 * x ^ (-(1 / 2) : ℝ) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hx]
  norm_num
  ring

lemma rpow_half_mul {x : ℝ} (hx : 0 < x) : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ) = 1 := by
  rw [← rpow_add hx]; norm_num

lemma integrableOn_tau_density {K a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => K * t ^ (-(3 / 2) : ℝ) * exp (-a / t)) (Ioi x) := by
  have hcont : ContinuousOn (fun t : ℝ => K * t ^ (-(3 / 2) : ℝ) * exp (-a / t)) (Ioi x) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hx ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const.mul (continuousAt_rpow_const _ _ (Or.inl ht0.ne'))).mul ?_
    exact Real.continuous_exp.continuousAt.comp
      ((continuousAt_const (y := -a)).div continuousAt_id ht0.ne')
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hx).norm.const_mul ‖K‖)
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have ht0 : 0 < t := lt_trans hx ht
  have : exp (-a / t) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le)
  rw [norm_mul, norm_mul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
  calc ‖K‖ * ‖t ^ (-(3 / 2) : ℝ)‖ * exp (-a / t) ≤ ‖K‖ * ‖t ^ (-(3 / 2) : ℝ)‖ * 1 := by gcongr
    _ = ‖K‖ * ‖t ^ (-(3 / 2) : ℝ)‖ := mul_one _

/-- **Tail of the hitting time.** `√x ∫_x^∞ K t^{−3/2} e^{−a/t} dt → 2K`. -/
theorem tendsto_tau_tail {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ) * ∫ t in Ioi x, K * t ^ (-(3 / 2) : ℝ) * exp (-a / t))
      atTop (𝓝 (2 * K)) := by
  have hint0 : ∀ x, 0 < x → IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Ioi x) :=
    fun x hx => integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  have hcont : ∀ x, 0 < x → ContinuousOn (fun t : ℝ => K * t ^ (-(3 / 2) : ℝ) * exp (-a / t))
      (Ioi x) := by
    intro x hx t ht
    have ht0 : 0 < t := lt_trans hx ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const.mul (continuousAt_rpow_const _ _ (Or.inl ht0.ne'))).mul ?_
    exact Real.continuous_exp.continuousAt.comp
      ((continuousAt_const (y := -a)).div continuousAt_id ht0.ne')
  have hint : ∀ x, 0 < x → IntegrableOn (fun t : ℝ => K * t ^ (-(3 / 2) : ℝ) * exp (-a / t))
      (Ioi x) := by
    intro x hx
    refine Integrable.mono' ((hint0 x hx).const_mul K)
      ((hcont x hx).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht0 : 0 < t := lt_trans hx ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : exp (-a / t) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le)
    calc K * t ^ (-(3 / 2) : ℝ) * exp (-a / t) ≤ K * t ^ (-(3 / 2) : ℝ) * 1 := by gcongr
      _ = K * t ^ (-(3 / 2) : ℝ) := mul_one _
  have hup : ∀ x, 0 < x → ∫ t in Ioi x, K * t ^ (-(3 / 2) : ℝ) * exp (-a / t) ≤
      K * (2 * x ^ (-(1 / 2) : ℝ)) := by
    intro x hx
    rw [← integral_rpow_tail hx, ← integral_const_mul]
    refine setIntegral_mono_on (hint x hx) ((hint0 x hx).const_mul K) measurableSet_Ioi
      fun t ht => ?_
    have ht0 : 0 < t := lt_trans hx ht
    have : exp (-a / t) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le)
    calc K * t ^ (-(3 / 2) : ℝ) * exp (-a / t) ≤ K * t ^ (-(3 / 2) : ℝ) * 1 := by gcongr
      _ = K * t ^ (-(3 / 2) : ℝ) := mul_one _
  have hlow : ∀ x, 0 < x → K * exp (-a / x) * (2 * x ^ (-(1 / 2) : ℝ)) ≤
      ∫ t in Ioi x, K * t ^ (-(3 / 2) : ℝ) * exp (-a / t) := by
    intro x hx
    rw [← integral_rpow_tail hx, ← integral_const_mul]
    refine setIntegral_mono_on ((hint0 x hx).const_mul _) (hint x hx) measurableSet_Ioi
      fun t ht => ?_
    have ht0 : 0 < t := lt_trans hx ht
    have : exp (-a / x) ≤ exp (-a / t) := by
      apply exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left ha hx (le_of_lt ht)
    have h0 : 0 ≤ t ^ (-(3 / 2) : ℝ) := by positivity
    calc K * exp (-a / x) * t ^ (-(3 / 2) : ℝ) = K * t ^ (-(3 / 2) : ℝ) * exp (-a / x) := by ring
      _ ≤ K * t ^ (-(3 / 2) : ℝ) * exp (-a / t) := by gcongr
  have hL : Tendsto (fun x : ℝ => 2 * K * exp (-a / x)) atTop (𝓝 (2 * K)) := by
    have h1 : Tendsto (fun x : ℝ => -a / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((continuous_exp.tendsto 0).comp h1).const_mul (2 * K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := mul_le_mul_of_nonneg_left (hlow x hx) (rpow_nonneg hx.le (1 / 2 : ℝ))
    calc 2 * K * exp (-a / x) = x ^ (1 / 2 : ℝ) * (K * exp (-a / x) * (2 * x ^ (-(1 / 2) : ℝ))) := by
          rw [show x ^ (1 / 2 : ℝ) * (K * exp (-a / x) * (2 * x ^ (-(1 / 2) : ℝ))) =
            2 * K * exp (-a / x) * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ)) by ring, rpow_half_mul hx,
            mul_one]
      _ ≤ _ := this
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := mul_le_mul_of_nonneg_left (hup x hx) (rpow_nonneg hx.le (1 / 2 : ℝ))
    calc _ ≤ x ^ (1 / 2 : ℝ) * (K * (2 * x ^ (-(1 / 2) : ℝ))) := this
      _ = 2 * K := by
          rw [show x ^ (1 / 2 : ℝ) * (K * (2 * x ^ (-(1 / 2) : ℝ))) =
            2 * K * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ)) by ring, rpow_half_mul hx, mul_one]

end FK2
end GMS
