import Mathlib

/-!
# FV result 30: the analytic form of the completion kernel (eq. `upper-shield-kernel`)

Pure real inequality behind eq. `upper-shield-kernel` (l.3021-3036): the record kernel
`max{1, o/(c_f+1)} · exp(-a o²/k - a(|u|+1)/√k)/o³` at the regularized time is at most
`K L^{-3} (1 + L/(c_f+1)) e^{-cS} e^{-c(h(y)/L + |c(y)-l|/L + L²/k)}`. The last factor is not used
for Proposition `completion-upper`; it is the extra decay used in Lemma `lc-compact-buffer`.
-/

open Real

noncomputable section

namespace FV

/-- The decay constant of the kernel bound. -/
def fve_U_c (ε₁ α : ℝ) : ℝ := min (min (1 / 6) (α * √ε₁ / 2)) (α * ε₁ ^ 2 / 8)

/-- The multiplicative constant of the kernel bound. -/
def fve_U_K (ε₀ ε₁ α : ℝ) : ℝ :=
  8 / ε₁ ^ 3 * exp (2 / (α * ε₁)) * exp (fve_U_c ε₁ α * (3 / 2 + 1 / ε₀))

lemma fve_U_c_pos {ε₁ α : ℝ} (h1 : 0 < ε₁) (hα : 0 < α) : 0 < fve_U_c ε₁ α := by
  unfold fve_U_c
  have : 0 < √ε₁ := Real.sqrt_pos.2 h1
  apply lt_min (lt_min (by norm_num) (by positivity)) (by positivity)

lemma fve_U_K_pos {ε₀ ε₁ α : ℝ} (h1 : 0 < ε₁) : 0 < fve_U_K ε₀ ε₁ α := by
  unfold fve_U_K; positivity

/-- `(1+ρ) e^{-γρ²} ≤ e^{1/γ} e^{-ρ}`. -/
lemma fve_U_gauss_lin {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    (1 + ρ) * exp (-γ * ρ ^ 2) ≤ exp (1 / γ) * exp (-ρ) := by
  have h1 : 1 + ρ ≤ exp ρ := by linarith [add_one_le_exp ρ]
  have h2 : -γ * ρ ^ 2 ≤ -2 * ρ + 1 / γ := by
    have : 0 ≤ γ * (ρ - 1 / γ) ^ 2 := by positivity
    have e : γ * (ρ - 1 / γ) ^ 2 = γ * ρ ^ 2 - 2 * ρ + 1 / γ := by field_simp; ring
    linarith
  calc (1 + ρ) * exp (-γ * ρ ^ 2) ≤ exp ρ * exp (-2 * ρ + 1 / γ) :=
        mul_le_mul h1 (exp_le_exp.2 h2) (exp_pos _).le (exp_pos _).le
    _ = exp (1 / γ) * exp (-ρ) := by rw [← exp_add, ← exp_add]; ring_nf

set_option maxHeartbeats 800000 in
/-- **eq. `upper-shield-kernel`, analytic part.** Variables: `o` = `o(y)`, `cf` = `c_f(y)`,
`k` = remaining time, `hπ, cπ` = typed order counts at `π`, `hz, cz` = typed order counts of the
regularized history `y`, `l` = target count. -/
theorem fve_U_kernel_real {ε₀ ε₁ α L o cf k hπ cπ hz cz l : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (hα : 0 < α) (hL : 0 < L) (hcf : 0 ≤ cf) (hk : 0 < k) (hkL : k ≤ L ^ 2 / ε₁)
    (hl0 : 0 ≤ l) (hlL : l ≤ L / ε₀) (hcπ0 : 0 ≤ cπ) (hπz : hπ ≤ hz + ε₁ / 2 * L)
    (hcz : cπ ≤ cz + L / 2) (hoz : hz ≤ o) (hoL : ε₁ * L / 2 ≤ o) :
    max 1 (o / (cf + 1)) * (exp (-α * o ^ 2 / k - α * (|cz - l| + 1) / √k) / o ^ 3) ≤
      fve_U_K ε₀ ε₁ α / L ^ 3 * (1 + L / (cf + 1)) *
        exp (-fve_U_c ε₁ α * (1 + (hπ + |cπ - l|) / L)) *
        exp (-fve_U_c ε₁ α * (hz / L + |cz - l| / L + L ^ 2 / k)) := by
  set c := fve_U_c ε₁ α with hc
  have hc0 : 0 < c := fve_U_c_pos hε₁ hα
  have hc1 : c ≤ 1 / 6 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2 : c ≤ α * √ε₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc3 : c ≤ α * ε₁ ^ 2 / 8 := min_le_right _ _
  have ho0 : 0 < o := lt_of_lt_of_le (by positivity) hoL
  set ρ := o / L with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set x := L / (cf + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  set u := |cz - l| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hsk : 0 < √k := Real.sqrt_pos.2 hk
  have hse : 0 < √ε₁ := Real.sqrt_pos.2 hε₁
  -- (1) the RN factor
  have h1 : max 1 (o / (cf + 1)) ≤ (1 + ρ) * (1 + x) := by
    apply max_le
    · nlinarith
    · have : o / (cf + 1) = ρ * x := by
        rw [hρ, hx]; field_simp
      rw [this]; nlinarith
  -- (2) the power
  have h2 : 1 / o ^ 3 ≤ 8 / ε₁ ^ 3 / L ^ 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (ε₁ * L / 2) ^ 3 ≤ o ^ 3 := pow_le_pow_left₀ (by positivity) hoL 3
    nlinarith
  -- (3) the exponent
  have hk1 : ε₁ / L ^ 2 ≤ 1 / k := by
    rw [div_le_div_iff₀ (by positivity) hk]; rw [le_div_iff₀ hε₁] at hkL; nlinarith
  have hsq : √k ≤ L / √ε₁ := by
    rw [le_div_iff₀ hse, ← Real.sqrt_mul hk.le]
    rw [Real.sqrt_le_left (by positivity)]
    rw [le_div_iff₀ hε₁] at hkL; linarith
  have hA : α * ε₁ / 2 * ρ ^ 2 ≤ α * o ^ 2 / (2 * k) := by
    have : ε₁ / 2 * ρ ^ 2 ≤ o ^ 2 / (2 * k) := by
      have e1 : ε₁ / 2 * ρ ^ 2 = o ^ 2 / 2 * (ε₁ / L ^ 2) := by rw [hρ]; field_simp
      have e2 : o ^ 2 / (2 * k) = o ^ 2 / 2 * (1 / k) := by field_simp
      rw [e1, e2]; gcongr
    have := mul_le_mul_of_nonneg_left this hα.le
    calc α * ε₁ / 2 * ρ ^ 2 = α * (ε₁ / 2 * ρ ^ 2) := by ring
      _ ≤ α * (o ^ 2 / (2 * k)) := this
      _ = α * o ^ 2 / (2 * k) := by ring
  have hB : c * (L ^ 2 / k) ≤ α * o ^ 2 / (2 * k) := by
    have e : α * o ^ 2 / (2 * k) = α / 2 * o ^ 2 * (1 / k) := by field_simp
    have e' : c * (L ^ 2 / k) = c * L ^ 2 * (1 / k) := by field_simp
    rw [e, e']
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (ε₁ * L / 2) ^ 2 ≤ o ^ 2 := pow_le_pow_left₀ (by positivity) hoL 2
    have : c * L ^ 2 ≤ α * ε₁ ^ 2 / 8 * L ^ 2 := mul_le_mul_of_nonneg_right hc3 (by positivity)
    nlinarith
  have hU : 2 * c * (u / L) ≤ α * (u + 1) / √k := by
    have : u / L ≤ (u + 1) / (√ε₁ * √k) := by
      rw [div_le_div_iff₀ hL (by positivity)]
      have : √ε₁ * √k ≤ L := by rw [le_div_iff₀ hse] at hsq; linarith
      nlinarith
    have e : α * (u + 1) / √k = α * √ε₁ * ((u + 1) / (√ε₁ * √k)) := by field_simp
    rw [e]
    have : 2 * c ≤ α * √ε₁ := by linarith
    have hul : 0 ≤ u / L := by positivity
    calc 2 * c * (u / L) ≤ α * √ε₁ * (u / L) := mul_le_mul_of_nonneg_right this hul
      _ ≤ α * √ε₁ * ((u + 1) / (√ε₁ * √k)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : exp (-α * o ^ 2 / k - α * (u + 1) / √k) ≤
      exp (-(α * ε₁ / 2) * ρ ^ 2) * exp (-(c * (L ^ 2 / k)) - 2 * c * (u / L)) := by
    rw [← exp_add]
    apply exp_le_exp.2
    have e : -α * o ^ 2 / k = -(α * o ^ 2 / (2 * k)) - α * o ^ 2 / (2 * k) := by field_simp; ring
    rw [e]; linarith
  -- (4) Gaussian to linear
  have h4 := fve_U_gauss_lin (γ := α * ε₁ / 2) (by positivity) hρ0
  have e2 : 1 / (α * ε₁ / 2) = 2 / (α * ε₁) := by field_simp
  rw [e2] at h4
  -- (5) comparing counts
  have h5 : c * ((hπ + hz) / L) ≤ ρ := by
    have : hπ + hz ≤ 3 * o := by nlinarith
    rw [hρ]
    have : (hπ + hz) / L ≤ 3 * o / L := div_le_div_of_nonneg_right this hL.le
    have : 3 * o / L = 3 * (o / L) := by ring
    nlinarith
  have h6 : |cπ - l| ≤ u + L / 2 + L / ε₀ := by
    rw [abs_le]; constructor
    · have : 0 ≤ L / 2 := by positivity
      linarith [abs_nonneg (cz - l)]
    · have := le_abs_self (cz - l); linarith
  -- assemble the exponentials
  have hexp : exp (-ρ) * exp (-(c * (L ^ 2 / k)) - 2 * c * (u / L)) ≤
      exp (c * (3 / 2 + 1 / ε₀)) * exp (-c * (1 + (hπ + |cπ - l|) / L)) *
        exp (-c * (hz / L + u / L + L ^ 2 / k)) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    apply exp_le_exp.2
    have e1 : (hπ + |cπ - l|) / L = hπ / L + |cπ - l| / L := by ring
    have e2 : (hπ + hz) / L = hπ / L + hz / L := by ring
    have h7 : |cπ - l| / L ≤ u / L + 1 / 2 + 1 / ε₀ := by
      have : |cπ - l| / L ≤ (u + L / 2 + L / ε₀) / L := div_le_div_of_nonneg_right h6 hL.le
      have e : (u + L / 2 + L / ε₀) / L = u / L + 1 / 2 + 1 / ε₀ := by field_simp
      linarith
    rw [e1]; rw [e2] at h5
    have := mul_le_mul_of_nonneg_left h7 hc0.le
    nlinarith
  -- final
  have hexp0 : 0 ≤ exp (-α * o ^ 2 / k - α * (u + 1) / √k) := (exp_pos _).le
  calc max 1 (o / (cf + 1)) * (exp (-α * o ^ 2 / k - α * (u + 1) / √k) / o ^ 3)
      ≤ ((1 + ρ) * (1 + x)) * (exp (-α * o ^ 2 / k - α * (u + 1) / √k) * (8 / ε₁ ^ 3 / L ^ 3)) := by
        rw [div_eq_mul_one_div _ (o ^ 3)]
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hexp0) (by positivity) (by positivity)
    _ ≤ ((1 + ρ) * (1 + x)) * ((exp (-(α * ε₁ / 2) * ρ ^ 2) *
          exp (-(c * (L ^ 2 / k)) - 2 * c * (u / L))) * (8 / ε₁ ^ 3 / L ^ 3)) := by
        gcongr
    _ = (8 / ε₁ ^ 3 / L ^ 3) * (1 + x) * (((1 + ρ) * exp (-(α * ε₁ / 2) * ρ ^ 2)) *
          exp (-(c * (L ^ 2 / k)) - 2 * c * (u / L))) := by ring
    _ ≤ (8 / ε₁ ^ 3 / L ^ 3) * (1 + x) * ((exp (2 / (α * ε₁)) * exp (-ρ)) *
          exp (-(c * (L ^ 2 / k)) - 2 * c * (u / L))) := by gcongr
    _ = (8 / ε₁ ^ 3 / L ^ 3) * (1 + x) * exp (2 / (α * ε₁)) *
          (exp (-ρ) * exp (-(c * (L ^ 2 / k)) - 2 * c * (u / L))) := by ring
    _ ≤ (8 / ε₁ ^ 3 / L ^ 3) * (1 + x) * exp (2 / (α * ε₁)) *
          (exp (c * (3 / 2 + 1 / ε₀)) * exp (-c * (1 + (hπ + |cπ - l|) / L)) *
            exp (-c * (hz / L + u / L + L ^ 2 / k))) := by gcongr
    _ = fve_U_K ε₀ ε₁ α / L ^ 3 * (1 + x) * exp (-c * (1 + (hπ + |cπ - l|) / L)) *
          exp (-c * (hz / L + u / L + L ^ 2 / k)) := by
        rw [fve_U_K, ← hc]; ring

end FV
