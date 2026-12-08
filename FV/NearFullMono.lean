import FV.NearFullH

/-!
# Monotonicity of the harmonic function `𝔥` of the quadrant (FV tex l.1062–1075)

`fvn_h_mono`: `𝔥(x) ≤ 𝔥(x + z)` for `x ∈ (0,∞)²`, `z ∈ [0,∞)²`.  In whitened coordinates
`𝔥 = Im(v^λ)`; along the segment `s ↦ T(x + s z)` its derivative is
`Im(λ v^{λ-1} T z) = λ |v|^{λ-1}/(σ√(1-ρ²)) (z₁ sin((λ-1)θ) + z₂ sin((λ-1)θ + ω)) ≥ 0`.
-/

open Real Set

noncomputable section

namespace FV

/-- The whitening map `T` as a complex number. -/
def fvn_c (p : ℝ) (y : ℝ × ℝ) : ℂ := ⟨(fva9_T p y).1, (fva9_T p y).2⟩

lemma fvn_c_seg (p : ℝ) (x z : ℝ × ℝ) (s : ℝ) :
    fvn_c p (x.1 + s * z.1, x.2 + s * z.2) = fvn_c p x + (s : ℂ) * fvn_c p z := by
  apply Complex.ext <;> simp [fvn_c, fva9_T] <;> ring

lemma fvn_c_im_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {y : ℝ × ℝ} (hy : 0 < y.2) :
    0 < (fvn_c p y).im := div_pos hy (fva9_sig_pos hp0 hp1)

lemma fvn_c_norm (p : ℝ) (y : ℝ × ℝ) : ‖fvn_c p y‖ = fva9_rad (fva9_T p y) := by
  rw [Complex.norm_def, Complex.normSq_apply, fva9_rad]; simp [fvn_c, sq]

lemma fvn_c_arg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {y : ℝ × ℝ} (hy : 0 < y.2) :
    Complex.arg (fvn_c p y) = fva9_ang (fva9_T p y) := by
  rw [Complex.arg_of_im_pos (fvn_c_im_pos hp0 hp1 hy), fvn_c_norm, fva9_ang]; rfl

lemma fvn_h_eq_im {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {y : ℝ × ℝ} (hy : 0 < y.2) :
    fvn_h p y = (fvn_c p y ^ (fva_lam (fva9_om p) : ℂ)).im := by
  have him := fvn_c_im_pos hp0 hp1 hy
  have hne : fvn_c p y ≠ 0 := fun h => by simp [h] at him
  rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  rw [fvn_c_norm, fvn_c_arg hp0 hp1 hy, fvn_h, fva_hpol, fvn_pol,
    Real.rpow_def_of_pos (fva9_rad_T_pos hp0 hp1 y hy), mul_comm (fva_lam _) (fva9_ang _)]

lemma fvn_cos_om {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : cos (fva9_om p) = -fva9_rho p := by
  have := fva9_rho_pos hp0 hp1; have := fva9_rho_lt_one hp0 hp1
  rw [fva9_om, Real.cos_arccos (by linarith) (by linarith)]

lemma fvn_sin_om (p : ℝ) : sin (fva9_om p) = fva9_sr p := by
  rw [fva9_om, Real.sin_arccos, fva9_sr, neg_sq]

/-- The derivative of `Im(v^λ)` in a direction `T z`, `z ∈ [0,∞)²`, is nonnegative. -/
lemma fvn_deriv_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {y z : ℝ × ℝ}
    (hy1 : 0 < y.1) (hy2 : 0 < y.2) (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    0 ≤ ((fva_lam (fva9_om p) : ℂ) * fvn_c p y ^ ((fva_lam (fva9_om p) : ℂ) - 1)
      * fvn_c p z).im := by
  set ω := fva9_om p with hω
  set L := fva_lam ω with hL
  obtain ⟨hω0, hL1, -, hLω⟩ := fva2e_lam_facts ω (fva9_om_gt hp0 hp1) (fva9_om_lt hp0 hp1)
  have hσ := fva9_sig_pos hp0 hp1
  have hs := fva9_sr_pos hp0 hp1
  have him := fvn_c_im_pos hp0 hp1 hy2
  have hne : fvn_c p y ≠ 0 := fun h => by simp [h] at him
  have hθ := fva9_ang_T_mem hp0 hp1 y hy1 hy2
  rw [← fvn_c_arg hp0 hp1 hy2] at hθ
  set θ := Complex.arg (fvn_c p y)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = θ * (L - 1) := ⟨_, rfl⟩
  have hφ0 : 0 ≤ φ := hφ ▸ mul_nonneg hθ.1.le (by linarith)
  have hφ1 : φ ≤ ω * (L - 1) := hφ ▸ mul_le_mul_of_nonneg_right hθ.2.le (by linarith)
  have hsφ : 0 ≤ sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by nlinarith)
  have hsφω : 0 ≤ sin (φ + ω) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by nlinarith)
  have hcast : (L : ℂ) - 1 = ((L - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.cpow_def_of_ne_zero hne]
  obtain ⟨a, ha⟩ : ∃ a, a = Real.log ‖fvn_c p y‖ * (L - 1) := ⟨_, rfl⟩
  have hre : (Complex.exp (Complex.log (fvn_c p y) * ((L - 1 : ℝ) : ℂ))).re
      = Real.exp a * cos φ := by
    rw [Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    rw [← ha, ← hφ]
  have him' : (Complex.exp (Complex.log (fvn_c p y) * ((L - 1 : ℝ) : ℂ))).im
      = Real.exp a * sin φ := by
    rw [Complex.exp_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    rw [← ha, ← hφ]
  have key : ((L : ℂ) * Complex.exp (Complex.log (fvn_c p y) * ((L - 1 : ℝ) : ℂ))
      * fvn_c p z).im = L * Real.exp a / (fva9_sig p * fva9_sr p) *
        (z.1 * sin φ + z.2 * sin (φ + ω)) := by
    rw [Complex.mul_im, Complex.mul_re, Complex.mul_im, hre, him', sin_add, hω,
      fvn_cos_om hp0 hp1, fvn_sin_om p]
    simp only [Complex.ofReal_re, Complex.ofReal_im, fvn_c, fva9_T]
    field_simp
    ring
  rw [key]
  apply mul_nonneg (div_nonneg (by positivity) (by positivity))
  exact add_nonneg (mul_nonneg hz1 hsφ) (mul_nonneg hz2 hsφω)

theorem fvn_h_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {x z : ℝ × ℝ}
    (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    fvn_h p x ≤ fvn_h p (x + z) := by
  set L : ℂ := (fva_lam (fva9_om p) : ℂ)
  set cx := fvn_c p x
  set cz := fvn_c p z
  let F : ℝ → ℝ := fun s => ((cx + (s : ℂ) * cz) ^ L).im
  let F' : ℝ → ℝ := fun s => (L * (cx + (s : ℂ) * cz) ^ (L - 1) * cz).im
  have hseg1 : ∀ s : ℝ, 0 ≤ s → 0 < x.1 + s * z.1 := fun s hs => by positivity
  have hseg2 : ∀ s : ℝ, 0 ≤ s → 0 < x.2 + s * z.2 := fun s hs => by positivity
  have hder : ∀ s : ℝ, 0 ≤ s → HasDerivAt F (F' s) s := by
    intro s hs
    have hslit : cx + (s : ℂ) * cz ∈ Complex.slitPlane := by
      rw [← fvn_c_seg, Complex.mem_slitPlane_iff]
      exact Or.inr (fvn_c_im_pos hp0 hp1 (y := (x.1 + s * z.1, x.2 + s * z.2))
        (hseg2 s hs)).ne'
    have h1 : HasDerivAt (fun t : ℂ => cx + t * cz) cz (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const cz).const_add cx
    have h2 := (h1.cpow_const (c := L) hslit).comp_ofReal
    have h3 := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt s h2
    simpa [Function.comp_def, F, F'] using h3
  have hmono : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (f' := F')
    · intro s hs; exact (hder s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs.1.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      simp only [F']
      rw [← fvn_c_seg]
      exact fvn_deriv_nonneg hp0 hp1 (hseg1 s hs.1.le) (hseg2 s hs.1.le) hz1 hz2
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have e0 : F 0 = fvn_h p x := by
    rw [fvn_h_eq_im hp0 hp1 hx2]; simp [F, cx, L]
  have e1 : F 1 = fvn_h p (x + z) := by
    have hxz : (x.1 + 1 * z.1, x.2 + 1 * z.2) = x + z := Prod.ext (by simp) (by simp)
    have hpos : 0 < (x + z).2 := by rw [← hxz]; exact hseg2 1 zero_le_one
    rw [fvn_h_eq_im hp0 hp1 hpos, ← hxz, fvn_c_seg]
  rw [← e0, ← e1]; exact h01

end FV
