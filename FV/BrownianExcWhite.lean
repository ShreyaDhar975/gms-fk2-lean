import FV.BrownianExcInteg

/-!
# FV §2: the whitening map from the quadrant `D` to the wedge `W` (paper l.603–607)

For `p ∈ (0, 1/2)`, `Σ = ½ [[1-p, p], [p, 1-p]]`, `ρ = p/(1-p)`, `ω = arccos(-ρ) ∈ (π/2, π)`:
the linear map `A x = s (x₁ + x₂ cos ω, x₂ sin ω)`, `s = √(2(1-p)/(1-2p))`,
* whitens `Σ`: `A Σ Aᵀ = I` (`fvx_white_cov`);
* maps the open quadrant `D = (0,∞)²` bijectively onto the wedge `W` of angle `ω`
  (`fvx_white_image`, `fvx_white_injective`).
Hence the results for the wedge (`fvx_IsExc`, Prop. `prop:bi-identification`, Lemma
`lem:bi-integrated`) apply to the correlated quadrant excursion after this linear change of
coordinates (`λ = π/ω = 2μ` with `μ = π/(2ω)`).
-/

open Real Set Matrix
noncomputable section
namespace FV

/-- `ω = arccos(-p/(1-p))`. -/
def fvx_omega (p : ℝ) : ℝ := arccos (-(p / (1 - p)))

/-- `s = √(2(1-p)/(1-2p))`. -/
def fvx_wscale (p : ℝ) : ℝ := √(2 * (1 - p) / (1 - 2 * p))

/-- The whitening map `A`. -/
def fvx_white (p : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (fvx_wscale p * (x.1 + x.2 * cos (fvx_omega p)), fvx_wscale p * (x.2 * sin (fvx_omega p)))

/-- The covariance `Σ` of inventory Brownian motion. -/
def fvx_Sigma (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![(1 - p) / 2, p / 2; p / 2, (1 - p) / 2]

/-- The matrix of `A`. -/
def fvx_whiteM (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fvx_wscale p, fvx_wscale p * cos (fvx_omega p); 0, fvx_wscale p * sin (fvx_omega p)]

lemma fvx_rho_facts (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < p / (1 - p) ∧ p / (1 - p) < 1 := by
  have h1 : 0 < 1 - p := by linarith
  exact ⟨div_pos hp0 h1, (div_lt_one h1).2 (by linarith)⟩

lemma fvx_omega_cos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    cos (fvx_omega p) = -(p / (1 - p)) := by
  obtain ⟨h0, h1⟩ := fvx_rho_facts p hp0 hp1
  exact cos_arccos (by linarith) (by linarith)

/-- `π/2 < ω < π`. -/
lemma fvx_omega_range (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    π / 2 < fvx_omega p ∧ fvx_omega p < π := by
  obtain ⟨h0, h1⟩ := fvx_rho_facts p hp0 hp1
  refine ⟨?_, ?_⟩
  · unfold fvx_omega
    rw [arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]
    have := arcsin_pos.2 h0
    linarith
  · exact arccos_lt_pi.2 (by linarith)

lemma fvx_omega_sin_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < sin (fvx_omega p) := by
  obtain ⟨h1, h2⟩ := fvx_omega_range p hp0 hp1
  exact sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h2

lemma fvx_wscale_pos (p : ℝ) (hp1 : p < 1 / 2) : 0 < fvx_wscale p := by
  unfold fvx_wscale
  exact sqrt_pos.2 (div_pos (by linarith) (by linarith))

lemma fvx_wscale_sq (p : ℝ) (hp1 : p < 1 / 2) :
    fvx_wscale p ^ 2 = 2 * (1 - p) / (1 - 2 * p) := by
  unfold fvx_wscale
  exact sq_sqrt (div_nonneg (by linarith) (by linarith))

/-- **Whitening**: `A Σ Aᵀ = I`. -/
theorem fvx_white_cov (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    fvx_whiteM p * fvx_Sigma p * (fvx_whiteM p)ᵀ = 1 := by
  have hc := fvx_omega_cos p hp0 hp1
  have hs := fvx_wscale_sq p hp1
  have hsc : sin (fvx_omega p) ^ 2 = 1 - cos (fvx_omega p) ^ 2 := by
    rw [← sin_sq_add_cos_sq (fvx_omega p)]; ring
  set c := cos (fvx_omega p)
  set sn := sin (fvx_omega p)
  set s := fvx_wscale p
  have h1p : (1 - p) ≠ 0 := by linarith
  have h2p : (1 - 2 * p) ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fvx_whiteM, fvx_Sigma, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [show s * ((1 - p) / 2) + s * c * (p / 2) = s * ((1 - p) / 2 + c * (p / 2)) by ring,
      show s * (p / 2) + s * c * ((1 - p) / 2) = s * (p / 2 + c * ((1 - p) / 2)) by ring]
    have e : s * ((1 - p) / 2 + c * (p / 2)) * s + s * (p / 2 + c * ((1 - p) / 2)) * (s * c) =
        s ^ 2 / 2 * ((1 - p) + 2 * c * p + c ^ 2 * (1 - p)) := by ring
    rw [e, hs, hc]
    field_simp
    ring
  · left
    rw [fvx_omega_cos p hp0 hp1]
    field_simp
    ring
  · have e : s * sn * (p / 2) * s + s * sn * ((1 - p) / 2) * (s * c) =
        s ^ 2 * sn / 2 * (p + c * (1 - p)) := by ring
    rw [e, hc]
    field_simp
    ring
  · have e : s * sn * ((1 - p) / 2) * (s * sn) = s ^ 2 * sn ^ 2 * ((1 - p) / 2) := by ring
    rw [e, hs, hsc, hc]
    field_simp
    ring

/-- The wedge in Cartesian coordinates as a set of linear inequalities. -/
theorem fvx_Wc_eq (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) :
    fvx_Wc ω = {y : ℝ × ℝ | 0 < y.2 ∧ y.2 * cos ω < y.1 * sin ω} := by
  ext y
  constructor
  · rintro ⟨hsrc, hW⟩
    have hy := polarCoord.left_inv hsrc
    set r := (polarCoord y).1
    set θ := (polarCoord y).2
    have hr : 0 < r := hW.1
    have hθ : θ ∈ Ioo 0 ω := hW.2
    have e1 : y.1 = r * cos θ := by
      have := congrArg Prod.fst hy; simp only [polarCoord_symm_apply] at this; exact this.symm
    have e2 : y.2 = r * sin θ := by
      have := congrArg Prod.snd hy; simp only [polarCoord_symm_apply] at this; exact this.symm
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans hω2)
    have hs2 : 0 < sin (ω - θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.2])
      (by linarith [hθ.1])
    rw [sin_sub] at hs2
    refine ⟨by rw [e2]; positivity, ?_⟩
    rw [e1, e2]
    nlinarith
  · rintro ⟨h2, h12⟩
    have hsrc : y ∈ polarCoord.source := Or.inr h2.ne'
    have ht := polarCoord.map_source hsrc
    have hy := polarCoord.left_inv hsrc
    set r := (polarCoord y).1
    set θ := (polarCoord y).2
    have hr : 0 < r := ht.1
    have hθ : θ ∈ Ioo (-π) π := ht.2
    have e1 : y.1 = r * cos θ := by
      have := congrArg Prod.fst hy; simp only [polarCoord_symm_apply] at this; exact this.symm
    have e2 : y.2 = r * sin θ := by
      have := congrArg Prod.snd hy; simp only [polarCoord_symm_apply] at this; exact this.symm
    have hs : 0 < sin θ := by
      rw [e2] at h2; exact pos_of_mul_pos_right h2 hr.le
    have hθ0 : 0 < θ := by
      by_contra h
      have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hθ.1.le
      linarith
    have hsω : 0 < sin (ω - θ) := by
      rw [sin_sub]
      rw [e1, e2] at h12
      nlinarith
    have hθω : θ < ω := by
      by_contra h
      have := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : ω - θ ≤ 0)
        (by linarith [hθ.2])
      linarith
    exact ⟨hsrc, hr, hθ0, hθω⟩

/-- **The whitening map sends the open quadrant `D` onto the wedge `W` of angle `ω`.** -/
theorem fvx_white_image (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    fvx_white p '' (Ioi 0 ×ˢ Ioi 0) = fvx_Wc (fvx_omega p) := by
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  have hsn := fvx_omega_sin_pos p hp0 hp1
  have hs := fvx_wscale_pos p hp1
  rw [fvx_Wc_eq _ hω1 hω2]
  set c := cos (fvx_omega p)
  set sn := sin (fvx_omega p)
  set s := fvx_wscale p
  ext y
  simp only [mem_image, mem_prod, mem_Ioi, mem_ofPred_eq, fvx_white]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨by positivity, ?_⟩
    simp only
    nlinarith [mul_pos (mul_pos hs hsn) hx1]
  · rintro ⟨h2, h12⟩
    refine ⟨((y.1 - y.2 * c / sn) / s, y.2 / (s * sn)), ⟨?_, by positivity⟩, ?_⟩
    · apply div_pos _ hs
      rw [sub_pos, div_lt_iff₀ hsn]
      linarith
    · ext <;> simp only <;> field_simp <;> ring

lemma fvx_white_injective (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Function.Injective (fvx_white p) := by
  have hsn := fvx_omega_sin_pos p hp0 hp1
  have hs := fvx_wscale_pos p hp1
  intro x y h
  simp only [fvx_white, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e2 : x.2 = y.2 := by
    have := mul_left_cancel₀ hs.ne' h2
    exact mul_right_cancel₀ hsn.ne' this
  have e1 : x.1 = y.1 := by
    have := mul_left_cancel₀ hs.ne' h1
    rw [e2] at this; linarith
  exact Prod.ext e1 e2

end FV
