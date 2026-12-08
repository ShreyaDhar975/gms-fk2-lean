import FV.CompletionLowerAsym

/-!
# FV result 31 (`prop:lc-lower`): comparison of the stage scales with `Λ_n(√Δ)`

`ψ₀(Δ) ψ₂(L²) Δ^{−1−μ} L^{2μ−1} ≤ P Q (8/κ)^{1+μ} · ψ₀(n₁) ψ₂(K) n₁^{−1−μ} K^{1+μ} / L³`
when `n₁ ≤ Δ`, `κ L²/8 ≤ K`, `ψ₀(Δ) ≤ P ψ₀(n₁)`, `ψ₂(L²) ≤ Q ψ₂(K)` (Potter, slow variation).
-/

noncomputable section

namespace FV

lemma fve_W_powL {μ κ L K : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hL : 0 < L) (hK : κ * L ^ 2 / 8 ≤ K) :
    L ^ (2 * μ - 1) ≤ (8 / κ) ^ (1 + μ) * K ^ (1 + μ) / L ^ 3 := by
  have hK0 : 0 < κ * L ^ 2 / 8 := by positivity
  have h1 : (κ * L ^ 2 / 8) ^ (1 + μ) ≤ K ^ (1 + μ) :=
    Real.rpow_le_rpow hK0.le hK (by linarith)
  have h2 : (κ * L ^ 2 / 8) ^ (1 + μ) = (κ / 8) ^ (1 + μ) * (L ^ (2 * μ - 1) * L ^ 3) := by
    rw [show κ * L ^ 2 / 8 = (κ / 8) * L ^ 2 by ring, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL, ← Real.rpow_natCast L 2,
      ← Real.rpow_mul hL.le]
    congr 1; push_cast; ring
  have h3 : (8 / κ) ^ (1 + μ) * (κ / 8) ^ (1 + μ) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), show 8 / κ * (κ / 8) = 1 by field_simp,
      Real.one_rpow]
  rw [le_div_iff₀ (by positivity)]
  calc L ^ (2 * μ - 1) * L ^ 3 = (8 / κ) ^ (1 + μ) * ((κ / 8) ^ (1 + μ) * (L ^ (2 * μ - 1) * L ^ 3)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ (8 / κ) ^ (1 + μ) * K ^ (1 + μ) := by rw [← h2]; gcongr

lemma fve_W_scale {μ κ L K Δ n1 P Q a0 a1 b0 b1 : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hL : 0 < L)
    (hK : κ * L ^ 2 / 8 ≤ K) (hn1 : 0 < n1) (hn1Δ : n1 ≤ Δ) (ha0 : 0 < a0) (ha1 : 0 ≤ a1)
    (hb0 : 0 ≤ b0) (hP : a0 ≤ P * a1) (hQ : b0 ≤ Q * b1) :
    a0 * b0 * Δ ^ (-1 - μ) * L ^ (2 * μ - 1) ≤
      (P * Q * (8 / κ) ^ (1 + μ)) * (a1 * b1 * n1 ^ (-1 - μ) * K ^ (1 + μ)) / L ^ 3 := by
  have hD : Δ ^ (-1 - μ) ≤ n1 ^ (-1 - μ) := Real.rpow_le_rpow_of_nonpos hn1 hn1Δ (by linarith)
  have hD0 : 0 ≤ Δ ^ (-1 - μ) := Real.rpow_nonneg (by linarith) _
  have hLp := fve_W_powL hμ hκ hL hK
  have hL0 : 0 ≤ L ^ (2 * μ - 1) := Real.rpow_nonneg hL.le _
  have hab : a0 * b0 ≤ (P * a1) * (Q * b1) := mul_le_mul hP hQ hb0 (le_trans ha0.le hP)
  have hQb : 0 ≤ Q * b1 := le_trans hb0 hQ
  have hPa : 0 ≤ P * a1 * (Q * b1) := le_trans (by positivity) hab
  have hn10 : 0 ≤ n1 ^ (-1 - μ) := Real.rpow_nonneg hn1.le _
  calc a0 * b0 * Δ ^ (-1 - μ) * L ^ (2 * μ - 1)
      ≤ ((P * a1) * (Q * b1)) * n1 ^ (-1 - μ) * ((8 / κ) ^ (1 + μ) * K ^ (1 + μ) / L ^ 3) := by
        apply mul_le_mul _ hLp hL0 (mul_nonneg hPa hn10)
        exact mul_le_mul hab hD hD0 hPa
    _ = _ := by ring

end FV
