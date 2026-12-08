import FV.CompletionTimeTrials

/-!
# FV chunk D2, result 32: numerical lemmas for the trial scheme
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- The total length of the geometric trials is at most `Δ/2`. -/
lemma fve_T_geom_floor_sum {q Δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hΔ : 0 ≤ Δ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (⌊(1 - q) / 2 * q ^ (i + 1) * Δ⌋₊ : ℝ)) ≤ Δ / 2 := by
  have h1 : ∀ i ∈ Finset.range m, (⌊(1 - q) / 2 * q ^ (i + 1) * Δ⌋₊ : ℝ) ≤
      (1 - q) / 2 * Δ * q ^ i := by
    intro i _
    refine (Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) (pow_pos hq0 (i + 1)).le) hΔ)).trans ?_
    rw [pow_succ]
    have : 0 ≤ (1 - q) / 2 * Δ * q ^ i :=
      mul_nonneg (mul_nonneg (by linarith) hΔ) (pow_pos hq0 i).le
    nlinarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq hq1.ne m]
  have hqm : 0 ≤ q ^ m := (pow_pos hq0 m).le
  have e : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [e, show (1 - q) / 2 * Δ * ((1 - q ^ m) / (1 - q)) = Δ / 2 * (1 - q ^ m) by
    field_simp [show (1 - q) ≠ 0 by linarith]]
  nlinarith

lemma fve_T_floor_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one x
  linarith

/-- `r^K = ((r^γ)^K)^{1/γ}`. -/
lemma fve_T_pow_rpow {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (K : ℕ) :
    r ^ K = ((r ^ γ) ^ K) ^ (1 / γ) := by
  rw [← Real.rpow_natCast (r ^ γ) K, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
    ← Real.rpow_natCast r K]
  congr 1; field_simp

/-- The geometric series of the trial bounds. -/
lemma fve_T_trial_sum {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (hr1 : r < 1) (hvr : v * r ≤ √r)
    (K : ℕ) : ∑ i ∈ Finset.range K, v ^ (i + 1) * r ^ i ≤ v / (1 - √r) := by
  have hs1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hr1
  have hs0 : 0 ≤ √r := Real.sqrt_nonneg _
  have h1 : ∀ i ∈ Finset.range K, v ^ (i + 1) * r ^ i ≤ v * √r ^ i := by
    intro i _
    calc v ^ (i + 1) * r ^ i = v * (v * r) ^ i := by rw [mul_pow, pow_succ]; ring
      _ ≤ v * √r ^ i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hv hr) hvr i) hv
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq hs1.ne K]
  have hsK : 0 ≤ √r ^ K := pow_nonneg hs0 K
  rw [div_eq_mul_inv v]
  apply mul_le_mul_of_nonneg_left _ hv
  rw [show (√r ^ K - 1) / (√r - 1) = (1 - √r ^ K) / (1 - √r) by
    rw [← neg_div_neg_eq]; ring_nf, div_eq_mul_inv]
  have : 0 < (1 - √r)⁻¹ := inv_pos.2 (by linarith)
  nlinarith

end FV
