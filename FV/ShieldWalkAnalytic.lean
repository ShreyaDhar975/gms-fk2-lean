import FV.ShieldWalkBase

/-! # FV §5 random clock: elementary real inequalities and the exponent `β` -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FV

lemma fvd_W_g_pos (β : ℝ) (n : ℕ) : 0 < fvd_W_g β n := by
  unfold fvd_W_g; exact Real.rpow_pos_of_pos (by positivity) _

lemma fvd_W_g_le_one {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : fvd_W_g β n ≤ 1 := by
  unfold fvd_W_g
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    (by linarith)

lemma fvd_W_g_anti {β : ℝ} (hβ : 0 ≤ β) {m n : ℕ} (h : m ≤ n) : fvd_W_g β n ≤ fvd_W_g β m := by
  unfold fvd_W_g
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- One step of the integral comparison: `(1-β)(a)^{-β} ≤ a^{1-β} - (a-1)^{1-β}` for `a ≥ 1`. -/
lemma fvd_W_rpow_step {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {a : ℝ} (ha : 1 ≤ a) :
    (a - 1) ^ (1 - β) ≤ a ^ (1 - β) - (1 - β) * a ^ (-β) := by
  have ha0 : 0 < a := by linarith
  have hs : -1 ≤ -1 / a := by
    rw [neg_div, neg_le_neg_iff, div_le_one ha0]; exact ha
  have hB := rpow_one_add_le_one_add_mul_self hs (by linarith : (0:ℝ) ≤ 1 - β)
    (by linarith)
  have hx : a - 1 = a * (1 + -1 / a) := by field_simp; ring
  have hnn : (0:ℝ) ≤ 1 + -1 / a := by linarith
  rw [hx, Real.mul_rpow ha0.le hnn]
  have hpow : a ^ (1 - β) * (1 / a) = a ^ (-β) := by
    rw [show -β = (1 - β) - 1 by ring, Real.rpow_sub_one ha0.ne']; ring
  have hapos : 0 < a ^ (1 - β) := Real.rpow_pos_of_pos ha0 _
  calc a ^ (1 - β) * (1 + -1 / a) ^ (1 - β) ≤ a ^ (1 - β) * (1 + (1 - β) * (-1 / a)) :=
        mul_le_mul_of_nonneg_left hB hapos.le
    _ = a ^ (1 - β) - (1 - β) * (a ^ (1 - β) * (1 / a)) := by ring
    _ = _ := by rw [hpow]

/-- `∑_{j ≤ n} (j+1)^{-β} ≤ (n+1)^{1-β}/(1-β)`. -/
lemma fvd_W_sum_g_le {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fvd_W_g β j ≤ ((n : ℝ) + 1) ^ (1 - β) / (1 - β) := by
  have hb : 0 < 1 - β := by linarith
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, fvd_W_g, Nat.cast_zero,
      Real.one_rpow]
    rw [le_div_iff₀ hb]; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hst := fvd_W_rpow_step h0 h1 (a := ((n + 1 : ℕ) : ℝ) + 1)
      (by have := (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ _); linarith)
    have hc : ((n + 1 : ℕ) : ℝ) + 1 - 1 = (n : ℝ) + 1 := by push_cast; ring
    rw [hc] at hst
    unfold fvd_W_g at ih ⊢
    rw [le_div_iff₀ hb] at ih ⊢
    rw [add_mul]
    nlinarith

/-- `(h+1) x^h (y-x) ≤ y^{h+1} - x^{h+1}` for `0 ≤ x ≤ y`. -/
lemma fvd_W_pow_succ_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h : ℕ) :
    ((h : ℝ) + 1) * x ^ h * (y - x) ≤ y ^ (h + 1) - x ^ (h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    have e : y ^ (h + 1 + 1) - x ^ (h + 1 + 1) =
        y * (y ^ (h + 1) - x ^ (h + 1)) + x ^ (h + 1) * (y - x) := by ring
    rw [e]
    have hxh : 0 ≤ x ^ h := pow_nonneg hx h
    have hyx : 0 ≤ y - x := by linarith
    have h1 : y * (((h : ℝ) + 1) * x ^ h * (y - x)) ≤ y * (y ^ (h + 1) - x ^ (h + 1)) :=
      mul_le_mul_of_nonneg_left ih hy
    have h2 : x * (((h : ℝ) + 1) * x ^ h * (y - x)) ≤ y * (((h : ℝ) + 1) * x ^ h * (y - x)) :=
      mul_le_mul_of_nonneg_right hxy (by positivity)
    push_cast
    have : x * (((h : ℝ) + 1) * x ^ h * (y - x)) + x ^ (h + 1) * (y - x) =
        ((h : ℝ) + 1 + 1) * x ^ (h + 1) * (y - x) := by ring
    linarith

/-- Discrete telescoping bound behind the negative-moment estimate. -/
lemma fvd_W_telescope {β c : ℝ} (hβ : 0 ≤ β) (hc0 : 0 < c) (hc1 : c ≤ 1) (h M : ℕ) :
    ∑ n ∈ Finset.range M, (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - c * fvd_W_g β n) ^ h ≤
      (1 - c * fvd_W_g β M) ^ (h + 1) / (c * ((h : ℝ) + 1)) := by
  set f : ℕ → ℝ := fun n => (1 - c * fvd_W_g β n) ^ (h + 1) / (c * ((h : ℝ) + 1)) with hf
  have hD : 0 < c * ((h : ℝ) + 1) := by positivity
  have hterm : ∀ n ∈ Finset.range M,
      (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - c * fvd_W_g β n) ^ h ≤ f (n + 1) - f n := by
    intro n _
    simp only [hf]
    rw [← sub_div, le_div_iff₀ hD]
    have hx : 0 ≤ 1 - c * fvd_W_g β n := by
      have := fvd_W_g_le_one hβ n
      have := fvd_W_g_pos β n
      nlinarith
    have hxy : 1 - c * fvd_W_g β n ≤ 1 - c * fvd_W_g β (n + 1) := by
      have := fvd_W_g_anti hβ (Nat.le_succ n)
      nlinarith
    have key := fvd_W_pow_succ_sub hx hxy h
    have e : (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - c * fvd_W_g β n) ^ h *
        (c * ((h : ℝ) + 1)) = ((h : ℝ) + 1) * (1 - c * fvd_W_g β n) ^ h *
          ((1 - c * fvd_W_g β (n + 1)) - (1 - c * fvd_W_g β n)) := by ring
    rw [e]; exact key
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_range_sub] at hsum
  have hf0 : 0 ≤ f 0 := by
    simp only [hf]
    have : fvd_W_g β 0 = 1 := by simp [fvd_W_g]
    rw [this]
    exact div_nonneg (pow_nonneg (by linarith) _) hD.le
  linarith

lemma fvd_W_one_sub_pow_le_exp {x : ℝ} (h1 : x ≤ 1) (h : ℕ) :
    (1 - x) ^ h ≤ Real.exp (-((h : ℝ) * x)) := by
  have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 - x) (Real.one_sub_le_exp_neg x) h
  rw [← Real.exp_nat_mul] at this
  convert this using 2; ring

lemma fvd_W_pow_mul_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : ℕ) :
    (1 - x) ^ h * ((h : ℝ) * x) ≤ 1 := by
  set t := (h : ℝ) * x
  have ht : 0 ≤ t := by positivity
  have he := fvd_W_one_sub_pow_le_exp h1 h
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h5 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  calc (1 - x) ^ h * t ≤ Real.exp (-t) * t := mul_le_mul_of_nonneg_right he ht
    _ ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_left h4 h5
    _ = 1 := h3

lemma fvd_W_pow_mul_sq_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : ℕ) :
    (1 - x) ^ h * ((h : ℝ) * x) ^ 2 ≤ 2 := by
  set t := (h : ℝ) * x
  have ht : 0 ≤ t := by positivity
  have he := fvd_W_one_sub_pow_le_exp h1 h
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 : t ^ 2 ≤ 2 * Real.exp t := by
    nlinarith [Real.quadratic_le_exp_of_nonneg ht]
  have h5 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  calc (1 - x) ^ h * t ^ 2 ≤ Real.exp (-t) * t ^ 2 :=
        mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ Real.exp (-t) * (2 * Real.exp t) := mul_le_mul_of_nonneg_left h4 h5
    _ = 2 := by rw [mul_left_comm, h3, mul_one]

lemma fvd_W_one_sub_pow_ge {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (c : ℕ) :
    min 1 ((c : ℝ) * q) / 2 ≤ 1 - (1 - q) ^ c := by
  set t := (c : ℝ) * q
  have ht : 0 ≤ t := by positivity
  have he := fvd_W_one_sub_pow_le_exp h1 c
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h4 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h5 : 0 < Real.exp (-t) := Real.exp_pos _
  have h6 : Real.exp (-t) * (1 + t) ≤ 1 := by
    calc Real.exp (-t) * (1 + t) ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_left h4 h5.le
      _ = 1 := h3
  rcases le_total 1 t with h | h
  · rw [min_eq_left h]
    have : Real.exp (-t) ≤ 1 / 2 := by nlinarith
    linarith
  · rw [min_eq_right h]
    have : Real.exp (-t) ≤ 1 - t / 2 := by nlinarith
    linarith

set_option linter.unusedVariables false in
lemma fvd_W_beta_gt {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    1 / 2 < fvd_beta p := by
  unfold fvd_beta
  have h0 := GMS.coneMu_pos hp0
  have h1 := GMS.coneMu_lt_one hp0
  rw [lt_div_iff₀ (by linarith)]; linarith

lemma fvd_W_coneMu_gt_half {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    1 / 2 < GMS.coneMu p := by
  unfold GMS.coneMu GMS.coneAngle
  have h1 : Real.arctan (√(1 - 2 * p) / p) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h0 : 0 < Real.arctan (√(1 - 2 * p) / p) :=
    Real.arctan_pos.2 (div_pos (Real.sqrt_pos.2 (by linarith)) hp0)
  have hpi := Real.pi_pos
  rw [lt_div_iff₀ (by linarith)]; linarith

lemma fvd_W_beta_lt {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    fvd_beta p < 1 := by
  unfold fvd_beta
  have h := fvd_W_coneMu_gt_half hp0 hp
  rw [div_lt_one (by linarith)]; linarith

/-- The step law is supported on `{-1} ∪ ℕ` (downward skip-free). -/
lemma fvd_W_stepLaw_lt (p : unitInterval) : fvd_stepLaw p {x : ℤ | x < -1} = 0 := by
  have hm : MeasurableSet {x : ℤ | x < -1} := MeasurableSet.of_discrete
  unfold fvd_stepLaw
  rw [add_apply, add_apply, Measure.sum_apply _ hm]
  simp only [smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  simp

end FV
