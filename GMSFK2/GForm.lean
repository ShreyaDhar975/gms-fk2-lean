import GMSFK2.Marginals

/-!
# Lemma `prop-g-form`

The joint density of `(τ, −V(−τ))` is
`g(t, v) = A t^{−2} exp(−(a₁ + a₂ (v − c)²)/t)` for `t > 0` (and `0` for `t ≤ 0`), with
`A, a₁, a₂, c > 0` depending only on `p` (`Imported.HitJointLaw`, `gJL`). In particular `g` is
bounded (`gJL_le_bound`) and continuous (`continuous_gJL`).

SIGN: the paper writes `(v + a₃)²` for the density of `V(−τ)`. Our second coordinate is
`−V(−τ)` (see `JHLaw.lean`), so `a₃ = c`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

/-- `t^{−2} e^{−a/t} ≤ (n!/aⁿ) t^{n−2}` for `t > 0`. -/
lemma rpow_exp_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    t ^ (-2 : ℝ) * exp (-a / t) ≤ n.factorial / a ^ n * t ^ ((n : ℝ) - 2) := by
  have h := Real.pow_div_factorial_le_exp (a / t) (by positivity) n
  have hexp : exp (-a / t) = (exp (a / t))⁻¹ := by rw [neg_div, exp_neg]
  rw [hexp]
  have hpos : 0 < (a / t) ^ n / n.factorial := by positivity
  have h2 : (exp (a / t))⁻¹ ≤ ((a / t) ^ n / n.factorial)⁻¹ := inv_anti₀ hpos h
  have e : ((a / t) ^ n / n.factorial)⁻¹ = n.factorial / a ^ n * t ^ (n : ℝ) := by
    rw [rpow_natCast, div_pow]; field_simp
  rw [e] at h2
  calc t ^ (-2 : ℝ) * (exp (a / t))⁻¹ ≤ t ^ (-2 : ℝ) * (n.factorial / a ^ n * t ^ (n : ℝ)) := by
        gcongr
    _ = n.factorial / a ^ n * (t ^ (n : ℝ) * t ^ (-2 : ℝ)) := by ring
    _ = n.factorial / a ^ n * t ^ ((n : ℝ) - 2) := by
        rw [← rpow_add ht]; ring_nf

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

lemma cJL_pos : 0 < cJL p := by
  unfold cJL; have := alpha_lt_one hp0; have := alpha_pos hp0 hp1
  exact div_pos (by linarith) (by linarith)

lemma gJL_le_t {t : ℝ} (ht : 0 < t) (v : ℝ) :
    gJL p (t, v) ≤ AJL p * t ^ (-2 : ℝ) * exp (-a1JL p / t) := by
  rw [gJL_pos_t ht]
  have hA := A_pos hp0 hp1; have ha2 := a2_pos hp0 hp1
  gcongr
  nlinarith [mul_nonneg ha2.le (sq_nonneg (v - cJL p))]

/-- **`g` is bounded.** -/
theorem gJL_le_bound (z : ℝ × ℝ) : gJL p z ≤ 2 * AJL p / a1JL p ^ 2 := by
  have hA := A_pos hp0 hp1; have ha1 := a1_pos hp0 hp1
  rcases le_or_gt z.1 0 with h | h
  · rw [show z = (z.1, z.2) from rfl, gJL_nonpos_t h]; positivity
  · rw [show z = (z.1, z.2) from rfl]
    refine (gJL_le_t hp0 hp1 h z.2).trans ?_
    have := rpow_exp_le ha1 h 2
    simp only [Nat.factorial, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.reduceAdd,
      sub_self, rpow_zero, mul_one] at this
    rw [mul_assoc]
    calc AJL p * (z.1 ^ (-2 : ℝ) * exp (-a1JL p / z.1)) ≤ AJL p * (2 / a1JL p ^ 2) := by
          gcongr
      _ = 2 * AJL p / a1JL p ^ 2 := by ring

lemma gJL_le_lin (z : ℝ × ℝ) : gJL p z ≤ 6 * AJL p / a1JL p ^ 3 * |z.1| := by
  have hA := A_pos hp0 hp1; have ha1 := a1_pos hp0 hp1
  rcases le_or_gt z.1 0 with h | h
  · rw [show z = (z.1, z.2) from rfl, gJL_nonpos_t h]; positivity
  · rw [show z = (z.1, z.2) from rfl, abs_of_pos h]
    refine (gJL_le_t hp0 hp1 h z.2).trans ?_
    have := rpow_exp_le ha1 h 3
    have e : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    rw [e, rpow_one] at this
    simp only [Nat.factorial] at this
    rw [mul_assoc]
    calc AJL p * (z.1 ^ (-2 : ℝ) * exp (-a1JL p / z.1)) ≤
          AJL p * (((3 * (2 * (1 * 1)) : ℕ) : ℝ) / a1JL p ^ 3 * z.1) := by gcongr
      _ = 6 * AJL p / a1JL p ^ 3 * z.1 := by push_cast; ring

/-- **`g` is continuous.** -/
theorem continuous_gJL : Continuous (gJL p) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy z.1 0 with h | h | h
  · -- locally zero
    have : gJL p =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(continuous_fst.tendsto z).eventually (gt_mem_nhds h)] with w hw
      rw [show w = (w.1, w.2) from rfl, gJL_nonpos_t hw.le]
    exact (continuousAt_const).congr this.symm
  · -- squeeze by `6A/a₁³ |t|`
    have hz : gJL p z = 0 := by rw [show z = (z.1, z.2) from rfl, gJL_nonpos_t h.le]
    rw [ContinuousAt, hz]
    have hb : Tendsto (fun w : ℝ × ℝ => 6 * AJL p / a1JL p ^ 3 * |w.1|) (𝓝 z) (𝓝 0) := by
      have := ((continuous_abs.comp continuous_fst).const_mul (6 * AJL p / a1JL p ^ 3)).tendsto z
      simpa [h] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun w => gJL_nonneg hp0 hp1 w) (fun w => gJL_le_lin hp0 hp1 w)
  · -- locally the explicit formula
    have : gJL p =ᶠ[𝓝 z] fun w => AJL p * w.1 ^ (-2 : ℝ) *
        exp (-(a1JL p + a2JL p * (w.2 - cJL p) ^ 2) / w.1) := by
      filter_upwards [(continuous_fst.tendsto z).eventually (lt_mem_nhds h)] with w hw
      rw [show w = (w.1, w.2) from rfl, gJL_pos_t hw]
    refine ContinuousAt.congr ?_ this.symm
    refine (continuousAt_const.mul ((continuous_fst.continuousAt).rpow_const (Or.inl h.ne'))).mul ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact (by fun_prop : Continuous fun w : ℝ × ℝ => -(a1JL p + a2JL p * (w.2 - cJL p) ^ 2)
      ).continuousAt.div continuous_fst.continuousAt h.ne'

end FK2
end GMS
