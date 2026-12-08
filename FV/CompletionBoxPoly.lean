import FV.CompletionBoxB

/-!
# FV result 34: elementary estimates

* `fve_B_exp_le`: `e^{−cy} ≤ 24/(cy)⁴`.
* `fve_B_dyadic`: dyadic index of a real `y ≥ 1`.
* `fve_B_Lam_lower`: `Λ_n(√Δ) ≥ c n^{−4}` for `Δ ≤ n` large (Potter bounds for `ψ₀, ψ₂`);
  this is the polynomial lower bound that lets superpolynomial errors be discarded
  (tex l.3537-3541).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_B_exp_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y) : Real.exp (-(c * y)) ≤ 24 / (c * y) ^ 4 := by
  have h := Real.pow_div_factorial_le_exp (c * y) (by positivity) 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have : (c * y) ^ 4 ≤ 24 * Real.exp (c * y) := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).1 h; linarith
  linarith

lemma fve_B_dyadic {y : ℝ} (hy : 1 ≤ y) : ∃ k : ℕ, (2 : ℝ) ^ k ≤ y ∧ y < 2 ^ (k + 1) := by
  set j := ⌊y⌋₊
  have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hy)
  refine ⟨Nat.log 2 j, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
    have h2 : (j : ℝ) ≤ y := Nat.floor_le (by linarith)
    calc (2 : ℝ) ^ Nat.log 2 j = ((2 ^ Nat.log 2 j : ℕ) : ℝ) := by push_cast; ring
      _ ≤ j := Nat.cast_le.2 h1
      _ ≤ y := h2
  · have h1 : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    have h2 : y < j + 1 := Nat.lt_floor_add_one y
    have h3 : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 j + 1) : ℕ) : ℝ) := Nat.cast_le.2 h1
    push_cast at h3
    linarith

/-- `Λ_n(√Δ) ≥ c n^{−4}` for `N ≤ Δ ≤ n`. -/
theorem fve_B_Lam_lower {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (hPot2 : fve_Potter (psi2 p)) (hψ2 : ∀ t, 0 < psi2 p t) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ Δ : ℕ, N ≤ Δ → Δ ≤ n →
      c * (n : ℝ) ^ (-4 : ℝ) ≤ fve_Lam p ψ₀ ξ n Δ := by
  obtain ⟨hp0, -, hμν, hν2, hνξ, hξ1, -, -⟩ := hpar
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  have hμh : 1 / 2 < GMS.coneMu p := by linarith
  have hξ0 : 0 < ξ := by linarith
  obtain ⟨C0, hC0, t0, hP0⟩ := hPot0 1 one_pos
  obtain ⟨C2, hC2, t2, hP2⟩ := hPot2 1 one_pos
  set s0 := max t0 1
  set s2 := max t2 1
  -- `L ≥ s2` eventually
  have hLt : Tendsto (fun n : ℕ => (n : ℝ) ^ (ξ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hLt.eventually_ge_atTop ((s2 : ℝ) + 1))
  refine ⟨ψ₀ s0 / C0 * (psi2 p s2 / C2), by
    have := hψ.1 s0; have := hψ2 s2; positivity, max (max N1 s0) 1, fun n hn Δ hΔ hΔn => ?_⟩
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hs0Δ : s0 ≤ Δ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hΔ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs01 : 1 ≤ s0 := le_max_right _ _
  have hΔ1 : 1 ≤ Δ := le_trans hs01 hs0Δ
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  set L := fve_L ξ n
  have hL : (s2 : ℝ) ≤ L := by
    have h := hN1 n hnN1
    have : ((s2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ξ / 2) := by push_cast; exact h
    have h2 : s2 + 1 ≤ L := Nat.le_floor this
    exact_mod_cast (by omega : s2 ≤ L)
  have hs21 : (1 : ℝ) ≤ s2 := by exact_mod_cast (le_max_right t2 1)
  have hL1 : (1 : ℝ) ≤ L := le_trans hs21 hL
  have hL2n : (L : ℝ) ^ 2 ≤ n := by
    refine (fve_B_L_sq_le ξ n).trans ?_
    have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) hξ1.le
    simpa using this
  have hsL : s2 ≤ L ^ 2 := by
    have : (s2 : ℝ) ≤ (L : ℝ) ^ 2 := hL.trans (by nlinarith)
    exact_mod_cast this
  -- the four factors
  have f1 : ψ₀ s0 / C0 * (n : ℝ)⁻¹ ≤ ψ₀ Δ := by
    have h := (hP0 s0 Δ (le_max_left _ _) hs0Δ).2
    rw [Real.rpow_one] at h
    have hs0p : (1 : ℝ) ≤ s0 := by exact_mod_cast hs01
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have hψΔ := (hψ.1 Δ).le
    calc ψ₀ s0 * (n : ℝ)⁻¹ ≤ ψ₀ s0 * (s0 / Δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (hψ.1 _).le
          rw [le_div_iff₀ hΔ0]
          calc (n : ℝ)⁻¹ * Δ ≤ 1 := by
                rw [inv_mul_le_iff₀ hn0]; simpa using (Nat.cast_le.2 hΔn : (Δ : ℝ) ≤ n)
            _ ≤ s0 := hs0p
      _ ≤ C0 * ((Δ : ℝ) / s0) * ψ₀ Δ * (s0 / Δ) := by
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = ψ₀ Δ * C0 := by field_simp
  have f2 : psi2 p s2 / C2 * (n : ℝ)⁻¹ ≤ psi2 p ((L : ℝ) ^ 2) := by
    have h := (hP2 s2 (L ^ 2) (le_max_left _ _) hsL).2
    rw [Real.rpow_one] at h
    have eL : (((L ^ 2 : ℕ) : ℝ)) = (L : ℝ) ^ 2 := by push_cast; ring
    rw [eL] at h
    have hs2p : (1 : ℝ) ≤ s2 := by exact_mod_cast (le_max_right t2 1 : 1 ≤ s2)
    have hL20 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    calc psi2 p s2 * (n : ℝ)⁻¹ ≤ psi2 p s2 * (s2 / (L : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (hψ2 _).le
          rw [le_div_iff₀ hL20]
          calc (n : ℝ)⁻¹ * (L : ℝ) ^ 2 ≤ 1 := by rw [inv_mul_le_iff₀ hn0]; linarith
            _ ≤ s2 := hs2p
      _ ≤ C2 * ((L : ℝ) ^ 2 / s2) * psi2 p ((L : ℝ) ^ 2) * (s2 / (L : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ = psi2 p ((L : ℝ) ^ 2) * C2 := by field_simp
  have f3 : (n : ℝ) ^ (-2 : ℝ) ≤ (Δ : ℝ) ^ (-1 - GMS.coneMu p) := by
    have h1 : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-1 - GMS.coneMu p) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    exact h1.trans (Real.rpow_le_rpow_of_nonpos hΔ0 (Nat.cast_le.2 hΔn) (by linarith))
  have f4 : (1 : ℝ) ≤ (L : ℝ) ^ (2 * GMS.coneMu p - 1) := Real.one_le_rpow hL1 (by linarith)
  have e : (n : ℝ) ^ (-4 : ℝ) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (n : ℝ) ^ (-2 : ℝ) := by
    rw [show (-4 : ℝ) = -1 + -1 + -2 by norm_num, Real.rpow_add hn0, Real.rpow_add hn0,
      Real.rpow_neg_one]
  unfold fve_Lam
  rw [e]
  have a1 : 0 ≤ ψ₀ s0 / C0 * (n : ℝ)⁻¹ := by have := hψ.1 s0; positivity
  have a2 : 0 ≤ psi2 p s2 / C2 * (n : ℝ)⁻¹ := by have := hψ2 s2; positivity
  calc ψ₀ s0 / C0 * (psi2 p s2 / C2) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (n : ℝ) ^ (-2 : ℝ))
      = (ψ₀ s0 / C0 * (n : ℝ)⁻¹) * (psi2 p s2 / C2 * (n : ℝ)⁻¹) * (n : ℝ) ^ (-2 : ℝ) * 1 := by
        ring
    _ ≤ ψ₀ Δ * psi2 p ((L : ℝ) ^ 2) * (Δ : ℝ) ^ (-1 - GMS.coneMu p) *
        (L : ℝ) ^ (2 * GMS.coneMu p - 1) := by
        have b1 := mul_le_mul f1 f2 a2 (hψ.1 _).le
        have b2 := mul_le_mul b1 f3 (by positivity)
          (mul_nonneg (hψ.1 _).le (hψ2 _).le)
        exact mul_le_mul b2 f4 zero_le_one
          (mul_nonneg (mul_nonneg (hψ.1 _).le (hψ2 _).le) (by positivity))

end FV
