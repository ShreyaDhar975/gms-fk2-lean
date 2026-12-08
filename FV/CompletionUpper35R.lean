import FV.CompletionUpperK

/-!
# FV result 35: real-variable lemmas

`fve_U5_kernel_real`: the kernel bound of `fve_U_kernel_real` for a general regularization
slack `ε₂ < ε₁` (reduced to the `ε₁/2` case with `ε₁' = ε₁ - ε₂` and a shifted `hπ`).
`fve_U5_case`: the pointwise bound `(1+x)E ≤ 2η + (η + 4/B)x²` off the box.
-/

open Real

noncomputable section

namespace FV

set_option maxHeartbeats 800000 in
theorem fve_U5_kernel_real {ε₀ ε₁ ε₂ α L o cf k hπ cπ hz cz l : ℝ} (hε₀ : 0 < ε₀)
    (hε₂ : 0 < ε₂) (hε₂₁ : ε₂ < ε₁)
    (hα : 0 < α) (hL : 0 < L) (hcf : 0 ≤ cf) (hk : 0 < k) (hkL : k ≤ L ^ 2 / ε₁)
    (hl0 : 0 ≤ l) (hlL : l ≤ L / ε₀) (hcπ0 : 0 ≤ cπ) (hπz : hπ ≤ hz + ε₂ * L)
    (hcz : cπ ≤ cz + L / 2) (hoz : hz ≤ o) (hoL : (ε₁ - ε₂) * L ≤ o) :
    max 1 (o / (cf + 1)) * (exp (-α * o ^ 2 / k - α * (|cz - l| + 1) / √k) / o ^ 3) ≤
      exp (fve_U_c (ε₁ - ε₂) α * ε₂) * fve_U_K ε₀ (ε₁ - ε₂) α / L ^ 3 * (1 + L / (cf + 1)) *
        exp (-fve_U_c (ε₁ - ε₂) α * (1 + (hπ + |cπ - l|) / L)) *
        exp (-fve_U_c (ε₁ - ε₂) α * (hz / L + |cz - l| / L + L ^ 2 / k)) := by
  have he : 0 < ε₁ - ε₂ := by linarith
  have hkL' : k ≤ L ^ 2 / (ε₁ - ε₂) := le_trans hkL
    (div_le_div_of_nonneg_left (by positivity) he (by linarith))
  have hπz' : hπ - ε₂ * L + (ε₁ - ε₂) / 2 * L ≤ hz + (ε₁ - ε₂) / 2 * L := by linarith
  have hoL' : (ε₁ - ε₂) * L / 2 ≤ o := by nlinarith
  have h := fve_U_kernel_real hε₀ he hα hL hcf hk hkL' hl0 hlL hcπ0 hπz' hcz hoz hoL'
  set c := fve_U_c (ε₁ - ε₂) α
  have hc0 : 0 < c := fve_U_c_pos he hα
  have hx : exp (-c * (1 + (hπ - ε₂ * L + (ε₁ - ε₂) / 2 * L + |cπ - l|) / L)) ≤
      exp (c * ε₂) * exp (-c * (1 + (hπ + |cπ - l|) / L)) := by
    rw [← exp_add]; apply exp_le_exp.2
    have e : (hπ - ε₂ * L + (ε₁ - ε₂) / 2 * L + |cπ - l|) / L =
        (hπ + |cπ - l|) / L - ε₂ + (ε₁ - ε₂) / 2 := by field_simp; ring
    rw [e]; nlinarith
  refine le_trans h ?_
  have hK := fve_U_K_pos (ε₀ := ε₀) (α := α) he
  have : 0 ≤ fve_U_K ε₀ (ε₁ - ε₂) α / L ^ 3 * (1 + L / (cf + 1)) := by positivity
  calc fve_U_K ε₀ (ε₁ - ε₂) α / L ^ 3 * (1 + L / (cf + 1)) *
        exp (-c * (1 + (hπ - ε₂ * L + (ε₁ - ε₂) / 2 * L + |cπ - l|) / L)) *
        exp (-c * (hz / L + |cz - l| / L + L ^ 2 / k))
      ≤ fve_U_K ε₀ (ε₁ - ε₂) α / L ^ 3 * (1 + L / (cf + 1)) *
        (exp (c * ε₂) * exp (-c * (1 + (hπ + |cπ - l|) / L))) *
        exp (-c * (hz / L + |cz - l| / L + L ^ 2 / k)) := by gcongr
    _ = _ := by ring

/-- `(1+x)E ≤ 2η + (η + 4/B)x²` if `E ≤ η` or `x > B/2`. -/
lemma fve_U5_case {x E η B : ℝ} (hx0 : 0 ≤ x) (hE1 : E ≤ 1) (hη : 0 ≤ η) (hB : 2 ≤ B)
    (h : E ≤ η ∨ B / 2 < x) :
    (1 + x) * E ≤ 2 * η + (η + 4 / B) * x ^ 2 := by
  have hB0 : 0 < B := by linarith
  have h4 : 0 ≤ 4 / B * x ^ 2 := by positivity
  rcases h with h | h
  · have : (1 + x) * E ≤ (1 + x) * η := mul_le_mul_of_nonneg_left h (by linarith)
    have : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    nlinarith
  · have h1 : (1 + x) * E ≤ 1 + x := by nlinarith
    have hx1 : 1 ≤ x := by linarith
    have h2 : 2 * x ≤ 4 / B * x ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hB0]; nlinarith
    have : 0 ≤ 2 * η + η * x ^ 2 := by positivity
    nlinarith

end FV
