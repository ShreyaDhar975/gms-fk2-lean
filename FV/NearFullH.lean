import FV.BrownianIdentKernel
import FV.BrownianNonReturn

/-!
# FV Lemma 11 (`lem:blc-h-transform`): analytic layer

Whitened polar coordinates of the quadrant, the harmonic function `𝔥`, the `𝔥`-transform
density `q↑` and the entrance density `k_t` (`eq:blc-h-entrance`), all written in the polar
coordinates `(r, θ)` of the whitened wedge `W = {0 < θ < ω}` (area element `r dr dθ`).

* `fvn_pol_cart`: polar coordinates of `fvn_cart q` are `q` (for `q ∈ W`), and
  `fvn_cart q ∈ D = (0,∞)²`.
* `fvn_harmonic`: **harmonicity** `∫_W q_t(x,y) 𝔥(y) dy = 𝔥(x)` (tex l.1018–1021), derived
  from the series via the entrance identity `eq:bi-entrance-semigroup` and monotone
  convergence (`s → ∞`); uses only positivity of the kernel (`Imported.WedgeKernelCK`).
* `fvn_k_mass`: `∫_W k_t = 1` (the normalization of `eq:blc-h-entrance`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## Whitened polar coordinates -/

/-- Whitened polar coordinates `(|T x|, arg T x)` of `x ∈ ℝ²`. -/
def fvn_pol (p : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (fva9_rad (fva9_T p x), fva9_ang (fva9_T p x))

/-- The point of `ℝ²` with whitened polar coordinates `q = (r, θ)`: `T⁻¹(r cos θ, r sin θ)`. -/
def fvn_cart (p : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (fva9_sig p * (fva9_sr p * (q.1 * cos q.2) + fva9_rho p * (q.1 * sin q.2)),
    fva9_sig p * (q.1 * sin q.2))

lemma fvn_measurable_cart (p : ℝ) : Measurable (fvn_cart p) := by
  unfold fvn_cart; fun_prop

/-- The positive harmonic function `𝔥` of the quadrant, degree `λ`, in original coordinates. -/
def fvn_h (p : ℝ) (x : ℝ × ℝ) : ℝ := fva_hpol (fva9_om p) (fvn_pol p x).1 (fvn_pol p x).2

/-- The `𝔥`-transform density `q↑_t(x, q) = q_t(x,q) 𝔥(q)/𝔥(x)` in polar coordinates
(`x = (r,θ)`, `q = (s,φ)`; density with respect to `s ds dφ`). -/
def fvn_qupP (ω t : ℝ) (x q : ℝ × ℝ) : ℝ :=
  fva_qpol ω t x.1 x.2 q.1 q.2 * fva_hpol ω q.1 q.2 / fva_hpol ω x.1 x.2

/-- The entrance density `k_t = g_t 𝔥` of `eq:blc-h-entrance`, in polar coordinates. -/
def fvn_k (ω t : ℝ) (q : ℝ × ℝ) : ℝ := fva2e_g ω t q.1 q.2 * fva_hpol ω q.1 q.2

section coords

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
include hp0 hp1

lemma fvn_T_cart (q : ℝ × ℝ) : fva9_T p (fvn_cart p q) = (q.1 * cos q.2, q.1 * sin q.2) := by
  have hσ := (fva9_sig_pos hp0 hp1).ne'
  have hs := (fva9_sr_pos hp0 hp1).ne'
  simp only [fva9_T, fvn_cart, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

lemma fvn_pol_cart {q : ℝ × ℝ} (hr : 0 < q.1) (hθ : q.2 ∈ Icc 0 π) :
    fvn_pol p (fvn_cart p q) = q := by
  have hrad : fva9_rad (q.1 * cos q.2, q.1 * sin q.2) = q.1 := by
    unfold fva9_rad
    simp only
    rw [show (q.1 * cos q.2) ^ 2 + (q.1 * sin q.2) ^ 2 = q.1 ^ 2 * (sin q.2 ^ 2 + cos q.2 ^ 2) by ring,
      sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hr.le]
  simp only [fvn_pol, fvn_T_cart hp0 hp1, fva9_ang, hrad]
  rw [mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos hθ.1 hθ.2]

lemma fvn_cart_mem {q : ℝ × ℝ} (hr : 0 < q.1) (hθ : q.2 ∈ Ioo 0 (fva9_om p)) :
    0 < (fvn_cart p q).1 ∧ 0 < (fvn_cart p q).2 := by
  have hσ := fva9_sig_pos hp0 hp1
  have hρ := fva9_rho_pos hp0 hp1
  have hρ1 := fva9_rho_lt_one hp0 hp1
  have hωπ := fva9_om_lt hp0 hp1
  have hsin : 0 < sin q.2 := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans hωπ)
  -- `√(1-ρ²) cos θ + ρ sin θ = sin(ω - θ)`
  have hcos : cos (fva9_om p) = -fva9_rho p := Real.cos_arccos (by linarith) (by linarith)
  have hsinω : sin (fva9_om p) = fva9_sr p := by
    rw [fva9_om, Real.sin_arccos, neg_sq]; rfl
  have hkey : fva9_sr p * cos q.2 + fva9_rho p * sin q.2 = sin (fva9_om p - q.2) := by
    rw [Real.sin_sub, hcos, hsinω]; ring
  have hpos : 0 < sin (fva9_om p - q.2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
  constructor
  · simp only [fvn_cart]
    have : fva9_sr p * (q.1 * cos q.2) + fva9_rho p * (q.1 * sin q.2) =
        q.1 * (fva9_sr p * cos q.2 + fva9_rho p * sin q.2) := by ring
    rw [this, hkey]; positivity
  · simp only [fvn_cart]; positivity

lemma fvn_pol_mem {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) :
    fvn_pol p x ∈ fva2i_W (fva9_om p) :=
  ⟨fva9_rad_T_pos hp0 hp1 x h2, fva9_ang_T_mem hp0 hp1 x h1 h2⟩

lemma fvn_h_pos {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) : 0 < fvn_h p x :=
  fva2b_hpol_pos _ (fva9_om_gt hp0 hp1) (fva9_om_lt hp0 hp1) _ _
    (fvn_pol_mem hp0 hp1 h1 h2).1 (fvn_pol_mem hp0 hp1 h1 h2).2

lemma fvn_h_cart {q : ℝ × ℝ} (hr : 0 < q.1) (hθ : q.2 ∈ Ioo 0 (fva9_om p)) :
    fvn_h p (fvn_cart p q) = fva_hpol (fva9_om p) q.1 q.2 := by
  have hωπ := fva9_om_lt hp0 hp1
  rw [fvn_h, fvn_pol_cart hp0 hp1 hr ⟨hθ.1.le, (hθ.2.trans hωπ).le⟩]

end coords

/-! ## Harmonicity -/

lemma fvn_hpol_nonneg (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (q : ℝ × ℝ)
    (hq : q ∈ fva2i_W ω) : 0 ≤ fva_hpol ω q.1 q.2 :=
  (fva2b_hpol_pos ω hω1 hω2 _ _ hq.1 hq.2).le

/-- **Harmonicity of `𝔥` for the killed kernel** (tex l.1018–1021):
`∫_W q_t(x,y) 𝔥(y) dy = 𝔥(x)` for `x ∈ W`, `t > 0`. -/
theorem fvn_harmonic (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (t : ℝ) (ht : 0 < t) (w : ℝ × ℝ) (hw : w ∈ fva2i_W ω) :
    ∫⁻ q, ENNReal.ofReal (fva_qpol ω t w.1 w.2 q.1 q.2 * fva_hpol ω q.1 q.2 * q.1)
      ∂(fva2e_polar ω) = ENNReal.ofReal (fva_hpol ω w.1 w.2) := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  set L := fva_lam ω with hL
  have hpos := (hCK ω hω1 hω2).1
  -- truncated integrands
  set F : ℕ → ℝ × ℝ → ℝ := fun n q => fva_hpol ω q.1 q.2 * exp (-q.1 ^ 2 / (2 * ((n : ℝ) + 1))) *
    fva_qpol ω t q.1 q.2 w.1 w.2 * q.1 with hF
  have hFg : ∀ n q, F n q = ((n : ℝ) + 1) ^ (1 + L) / fva_cw ω *
      (fva2e_g ω ((n : ℝ) + 1) q.1 q.2 * fva_qpol ω t q.1 q.2 w.1 w.2 * q.1) := by
    intro n q
    have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hF, fva2e_g, ← hL]
    rw [show (-1 - L) = -(1 + L) by ring, Real.rpow_neg hn.le]
    field_simp
  have hFint : ∀ n, ∫ q, F n q ∂(fva2e_polar ω) =
      (((n : ℝ) + 1) / ((n : ℝ) + 1 + t)) ^ (1 + L) * fva_hpol ω w.1 w.2 *
        exp (-w.1 ^ 2 / (2 * ((n : ℝ) + 1 + t))) := by
    intro n
    have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
    simp_rw [hFg]
    rw [integral_const_mul, fva2e_entrance ω hω1 hω2 _ _ _ _ hn ht hw.1.le]
    simp only [fva2e_g, ← hL]
    rw [Real.div_rpow hn.le (by positivity), show (-1 - L) = -(1 + L) by ring,
      Real.rpow_neg (by positivity)]
    field_simp
  have hFi : ∀ n, Integrable (F n) (fva2e_polar ω) := by
    intro n
    rw [show F n = _ from funext (hFg n)]
    exact (fva2e_entrance_integrable ω hω1 hω2 _ _ _ _ (by positivity) ht hw.1.le).const_mul _
  have hF0 : ∀ n, ∀ᵐ q ∂(fva2e_polar ω), 0 ≤ F n q := by
    intro n
    filter_upwards [fva2e_polar_ae ω] with q hq
    have := hpos t ht q w hq hw
    have := fvn_hpol_nonneg ω hω1 hω2 q hq
    have : 0 < q.1 := hq.1
    simp only [hF]; positivity
  -- monotone convergence
  have hmono : ∀ᵐ q ∂(fva2e_polar ω), Monotone fun n => ENNReal.ofReal (F n q) := by
    filter_upwards [fva2e_polar_ae ω] with q hq
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    have h1 := hpos t ht q w hq hw
    have h2 := fvn_hpol_nonneg ω hω1 hω2 q hq
    have h3 : 0 < q.1 := hq.1
    simp only [hF]
    have : exp (-q.1 ^ 2 / (2 * ((m : ℝ) + 1))) ≤ exp (-q.1 ^ 2 / (2 * ((n : ℝ) + 1))) := by
      apply exp_le_exp.2
      rw [neg_div, neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    have := mul_le_mul_of_nonneg_left this h2
    have h4 : 0 ≤ fva_qpol ω t q.1 q.2 w.1 w.2 * q.1 := by positivity
    calc fva_hpol ω q.1 q.2 * exp (-q.1 ^ 2 / (2 * ((m : ℝ) + 1))) * fva_qpol ω t q.1 q.2 w.1 w.2 * q.1
        = (fva_hpol ω q.1 q.2 * exp (-q.1 ^ 2 / (2 * ((m : ℝ) + 1)))) *
          (fva_qpol ω t q.1 q.2 w.1 w.2 * q.1) := by ring
      _ ≤ (fva_hpol ω q.1 q.2 * exp (-q.1 ^ 2 / (2 * ((n : ℝ) + 1)))) *
          (fva_qpol ω t q.1 q.2 w.1 w.2 * q.1) := mul_le_mul_of_nonneg_right this h4
      _ = _ := by ring
  have hlim : ∀ᵐ q ∂(fva2e_polar ω), Tendsto (fun n => ENNReal.ofReal (F n q)) atTop
      (𝓝 (ENNReal.ofReal (fva_qpol ω t w.1 w.2 q.1 q.2 * fva_hpol ω q.1 q.2 * q.1))) := by
    filter_upwards with q
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    have he : Tendsto (fun n : ℕ => exp (-q.1 ^ 2 / (2 * ((n : ℝ) + 1)))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have := (Real.continuous_exp.tendsto 0).comp (h1.const_div_atTop (-q.1 ^ 2))
      simpa [Function.comp_def] using this
    have := ((tendsto_const_nhds (x := fva_hpol ω q.1 q.2)).mul he).mul
      (tendsto_const_nhds (x := fva_qpol ω t q.1 q.2 w.1 w.2 * q.1))
    simp only [mul_one] at this
    rw [fva2b_qpol_symm ω t w.1 w.2 q.1 q.2]
    convert this using 1
    · funext n; simp only [hF]; ring
    · ring
  have h1 := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (ENNReal.measurable_ofReal.comp_aemeasurable (hFi n).aemeasurable)) hmono hlim
  have h2 : Tendsto (fun n : ℕ => ∫⁻ q, ENNReal.ofReal (F n q) ∂(fva2e_polar ω)) atTop
      (𝓝 (ENNReal.ofReal (fva_hpol ω w.1 w.2))) := by
    have e : ∀ n : ℕ, ∫⁻ q, ENNReal.ofReal (F n q) ∂(fva2e_polar ω) = ENNReal.ofReal
        ((((n : ℝ) + 1) / ((n : ℝ) + 1 + t)) ^ (1 + L) * fva_hpol ω w.1 w.2 *
          exp (-w.1 ^ 2 / (2 * ((n : ℝ) + 1 + t)))) := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (hF0 n), hFint n]
    simp_rw [e]
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    have hb : Tendsto (fun n : ℕ => (n : ℝ) + 1 + t) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 1 + t)) atTop (𝓝 1) := by
      have : (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 1 + t)) =
          fun n : ℕ => 1 - t / ((n : ℝ) + 1 + t) := by
        funext n
        have : (0:ℝ) < (n : ℝ) + 1 + t := by positivity
        field_simp; ring
      rw [this]
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hb.const_div_atTop t)
    have hp : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / ((n : ℝ) + 1 + t)) ^ (1 + L)) atTop (𝓝 1) := by
      have := hr.rpow_const (p := 1 + L) (Or.inl one_ne_zero)
      simpa using this
    have he : Tendsto (fun n : ℕ => exp (-w.1 ^ 2 / (2 * ((n : ℝ) + 1 + t)))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto 0).comp
        ((hb.const_mul_atTop two_pos).const_div_atTop (-w.1 ^ 2))
      simpa [Function.comp_def] using this
    have := (hp.mul (tendsto_const_nhds (x := fva_hpol ω w.1 w.2))).mul he
    simpa using this
  exact tendsto_nhds_unique h1 h2

/-- The `𝔥`-transform density is a probability density: `∫_W q↑_t(x, ·) = 1`. -/
theorem fvn_qup_mass (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (t : ℝ) (ht : 0 < t) (w : ℝ × ℝ) (hw : w ∈ fva2i_W ω) :
    ∫⁻ q, ENNReal.ofReal (fvn_qupP ω t w q * q.1) ∂(fva2e_polar ω) = 1 := by
  have hh := fva2b_hpol_pos ω hω1 hω2 _ _ hw.1 hw.2
  have e : ∀ q : ℝ × ℝ, ENNReal.ofReal (fvn_qupP ω t w q * q.1) =
      ENNReal.ofReal (fva_qpol ω t w.1 w.2 q.1 q.2 * fva_hpol ω q.1 q.2 * q.1) *
        ENNReal.ofReal (fva_hpol ω w.1 w.2)⁻¹ := by
    intro q
    rw [← ENNReal.ofReal_mul' (inv_nonneg.2 hh.le)]
    congr 1; simp only [fvn_qupP]; field_simp
  simp_rw [e]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, fvn_harmonic hCK ω hω1 hω2 t ht w hw,
    ← ENNReal.ofReal_mul hh.le, mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one]

/-- **Normalization of the entrance density** `eq:blc-h-entrance`: `∫_W k_t = 1`. -/
theorem fvn_k_mass (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (t : ℝ) (ht : 0 < t) :
    ∫ q, fvn_k ω t q * q.1 ∂(fva2e_polar ω) = 1 := by
  obtain ⟨hω0, hL1, -, hLω⟩ := fva2e_lam_facts ω hω1 hω2
  set L := fva_lam ω with hLdef
  set a := 1 / (2 * t) with ha_def
  have ha : 0 < a := by positivity
  set K := fva_cw ω * t ^ (-1 - L) with hK
  have hpt : ∀ᵐ q ∂(fva2e_polar ω), fvn_k ω t q * q.1 =
      (K * (q.1 ^ (2 * L + 1) * exp (-a * q.1 ^ 2))) * sin (L * q.2) ^ 2 := by
    filter_upwards [fva2e_polar_ae ω] with q hq
    have hr : 0 < q.1 := hq.1
    unfold fvn_k fva2e_g fva_hpol
    rw [← hLdef, show 2 * L + 1 = L + L + 1 by ring, Real.rpow_add_one hr.ne',
      Real.rpow_add hr, hK, ha_def]
    have : -q.1 ^ 2 / (2 * t) = -(1 / (2 * t)) * q.1 ^ 2 := by ring
    rw [this]; ring
  rw [integral_congr_ae hpt, fva2e_polar, integral_prod_mul
    (fun r : ℝ => K * (r ^ (2 * L + 1) * exp (-a * r ^ 2))) (fun θ : ℝ => sin (L * θ) ^ 2),
    integral_const_mul, fva2e_radial_sq L a (by linarith) ha, fva2e_sin_sq L ω hLω (by linarith) hω0]
  rw [hK, ha_def, Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
    Real.mul_rpow (by norm_num) ht.le, show -1 - L = -(L + 1) by ring, Real.rpow_neg ht.le]
  unfold fva_cw
  rw [← hLdef, show 1 - L = 2 - (L + 1) by ring, Real.rpow_sub two_pos, Real.rpow_two]
  have := Gamma_pos_of_pos (by linarith : 0 < L + 1)
  have : 0 < t ^ (L + 1) := by positivity
  have : 0 < (2:ℝ) ^ (L + 1) := by positivity
  field_simp

end FV
