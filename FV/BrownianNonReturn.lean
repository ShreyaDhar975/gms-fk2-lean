import GMSFK2.BMLemmas3
import FV.BrownianKernel
import FV.BrownianCone

/-!
# FV §2.4, Lemma `lem:bi-cone-nonreturn` (Lemma 9): no cone interval returns to its vertex
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## The whitening map of the correlated Brownian motion -/

/-- Correlation `ρ = p/(1-p)` of the two coordinates of `IsCorrBM`. -/
def fva9_rho (p : ℝ) : ℝ := p / (1 - p)
/-- Standard deviation `σ = √((1-p)/2)` of each coordinate at time `1`. -/
def fva9_sig (p : ℝ) : ℝ := √((1 - p) / 2)
/-- `√(1-ρ²)`. -/
def fva9_sr (p : ℝ) : ℝ := √(1 - fva9_rho p ^ 2)
/-- The opening angle `ω = arccos(-ρ)` of the whitened quadrant. -/
def fva9_om (p : ℝ) : ℝ := arccos (-fva9_rho p)
/-- The whitening map `T(y) = ((y₁ − ρ y₂)/(σ√(1−ρ²)), y₂/σ)`: it maps the covariance
`σ² [[1,ρ],[ρ,1]]` of `IsCorrBM` to the identity and the quadrant `(0,∞)²` onto the wedge
`{0 < arg < ω}` (the ray `{y₂ = 0}` to the ray of angle `0`, the ray `{y₁ = 0}` to the ray of
angle `arccos(-ρ)`). -/
def fva9_T (p : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((y.1 - fva9_rho p * y.2) / (fva9_sig p * fva9_sr p), y.2 / fva9_sig p)
/-- Euclidean norm (polar radius). -/
def fva9_rad (y : ℝ × ℝ) : ℝ := √(y.1 ^ 2 + y.2 ^ 2)
/-- Polar angle `arccos(y₁/|y|)` (the argument for points in the closed upper half plane). -/
def fva9_ang (y : ℝ × ℝ) : ℝ := arccos (y.1 / fva9_rad y)
/-- The Jacobian `det T = 1/(σ² √(1-ρ²))`. -/
def fva9_J (p : ℝ) : ℝ := 1 / (fva9_sig p ^ 2 * fva9_sr p)

/-- The killed transition density `q^Σ_r(x,y)` of the correlated Brownian motion in the quadrant
`D = (0,∞)²`: `|det T| · q^W_r(Tx, Ty)` with `q^W = fva_qpol` the wedge kernel series. -/
def fva9_qSig (p r : ℝ) (x y : ℝ × ℝ) : ℝ :=
  fva9_J p * fva_qpol (fva9_om p) r (fva9_rad (fva9_T p x)) (fva9_ang (fva9_T p x))
    (fva9_rad (fva9_T p y)) (fva9_ang (fva9_T p y))

section whitening

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
include hp0 hp1

lemma fva9_rho_pos : 0 < fva9_rho p := by unfold fva9_rho; apply div_pos hp0; linarith

lemma fva9_rho_lt_one : fva9_rho p < 1 := by
  unfold fva9_rho; rw [div_lt_one (by linarith)]; linarith

lemma fva9_sig_pos : 0 < fva9_sig p := by unfold fva9_sig; apply Real.sqrt_pos.2; linarith

lemma fva9_sr_pos : 0 < fva9_sr p := by
  unfold fva9_sr; apply Real.sqrt_pos.2
  have := fva9_rho_pos hp0 hp1; have := fva9_rho_lt_one hp0 hp1; nlinarith

lemma fva9_sr_sq : fva9_sr p ^ 2 = 1 - fva9_rho p ^ 2 := by
  unfold fva9_sr; rw [Real.sq_sqrt]
  have := fva9_rho_pos hp0 hp1; have := fva9_rho_lt_one hp0 hp1; nlinarith

lemma fva9_om_gt : π / 2 < fva9_om p := by
  unfold fva9_om; rw [← Real.arccos_zero]
  have := fva9_rho_pos hp0 hp1; have := fva9_rho_lt_one hp0 hp1
  exact Real.arccos_lt_arccos (by linarith) (by linarith) (by norm_num)

lemma fva9_om_lt : fva9_om p < π := by
  unfold fva9_om; rw [← Real.arccos_neg_one]
  have := fva9_rho_pos hp0 hp1; have := fva9_rho_lt_one hp0 hp1
  exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith)

lemma fva9_J_pos : 0 < fva9_J p := by
  unfold fva9_J; have := fva9_sig_pos hp0 hp1; have := fva9_sr_pos hp0 hp1; positivity

lemma fva9_rad_T_pos (y : ℝ × ℝ) (hy : 0 < y.2) : 0 < fva9_rad (fva9_T p y) := by
  unfold fva9_rad; apply Real.sqrt_pos.2
  have : 0 < (fva9_T p y).2 := div_pos hy (fva9_sig_pos hp0 hp1)
  positivity

/-- Points of the open quadrant are mapped to angles in `(0, ω)`. -/
lemma fva9_ang_T_mem (y : ℝ × ℝ) (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    fva9_ang (fva9_T p y) ∈ Ioo 0 (fva9_om p) := by
  have hρ := fva9_rho_pos hp0 hp1
  have hρ1 := fva9_rho_lt_one hp0 hp1
  have hσ := fva9_sig_pos hp0 hp1
  have hs := fva9_sr_pos hp0 hp1
  have hs2 := fva9_sr_sq hp0 hp1
  set z1 := (fva9_T p y).1 with hz1
  set z2 := (fva9_T p y).2 with hz2
  have hz2p : 0 < z2 := div_pos hy2 hσ
  set R := fva9_rad (fva9_T p y) with hR
  have hRsq : R ^ 2 = z1 ^ 2 + z2 ^ 2 := by
    rw [hR, fva9_rad, Real.sq_sqrt (by positivity)]
  have hRpos : 0 < R := fva9_rad_T_pos hp0 hp1 y hy2
  have habs : |z1| < R := by
    apply lt_of_pow_lt_pow_left₀ 2 hRpos.le
    rw [sq_abs, hRsq]; nlinarith
  have hlt1 : z1 / R < 1 := by
    rw [div_lt_one hRpos]; exact (le_abs_self z1).trans_lt habs
  have hgt1 : -1 < z1 / R := by
    rw [lt_div_iff₀ hRpos]; linarith [neg_abs_le z1]
  -- `−ρ < z₁/R`
  have hkey : -fva9_rho p < z1 / R := by
    rw [lt_div_iff₀ hRpos]
    rcases le_or_gt 0 z1 with h | h
    · nlinarith
    · have hz1e : z1 * (fva9_sig p * fva9_sr p) = y.1 - fva9_rho p * y.2 := by
        rw [hz1, fva9_T]; field_simp
      have hz2e : z2 * fva9_sig p = y.2 := by rw [hz2, fva9_T]; field_simp
      have hyl : y.1 - fva9_rho p * y.2 < 0 := by
        rw [← hz1e]; exact mul_neg_of_neg_of_pos h (by positivity)
      -- `(ρR)² − z₁² = ρ² z₂² − (1−ρ²) z₁² = y₁ (2ρy₂ − y₁)/σ² > 0`
      have e1 : (fva9_rho p * R) ^ 2 - z1 ^ 2 =
          (y.1 * (2 * fva9_rho p * y.2 - y.1)) / fva9_sig p ^ 2 := by
        rw [mul_pow, hRsq]
        have h1 : (1 - fva9_rho p ^ 2) * z1 ^ 2 = (y.1 - fva9_rho p * y.2) ^ 2 / fva9_sig p ^ 2 := by
          rw [← hz1e, ← hs2]; field_simp
        have h2 : z2 ^ 2 = y.2 ^ 2 / fva9_sig p ^ 2 := by rw [← hz2e]; field_simp
        have : (fva9_rho p) ^ 2 * (z1 ^ 2 + z2 ^ 2) - z1 ^ 2 =
            fva9_rho p ^ 2 * z2 ^ 2 - (1 - fva9_rho p ^ 2) * z1 ^ 2 := by ring
        rw [this, h1, h2]; field_simp; ring
      have hpos : 0 < (y.1 * (2 * fva9_rho p * y.2 - y.1)) / fva9_sig p ^ 2 := by
        apply div_pos _ (by positivity)
        apply mul_pos hy1; nlinarith
      have : (-z1) ^ 2 < (fva9_rho p * R) ^ 2 := by nlinarith
      have := lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      nlinarith
  refine ⟨Real.arccos_pos.2 hlt1, ?_⟩
  exact Real.arccos_lt_arccos (by linarith) hkey hlt1.le

/-- `|T y| ≤ K b` when `|y₁|, |y₂| ≤ b`. -/
lemma fva9_rad_T_le (y : ℝ × ℝ) {b : ℝ} (h1 : |y.1| ≤ b) (h2 : |y.2| ≤ b) :
    fva9_rad (fva9_T p y) ≤
      ((1 + fva9_rho p) / (fva9_sig p * fva9_sr p) + 1 / fva9_sig p) * b := by
  have hρ := fva9_rho_pos hp0 hp1
  have hσ := fva9_sig_pos hp0 hp1
  have hs := fva9_sr_pos hp0 hp1
  have hb : 0 ≤ b := (abs_nonneg _).trans h1
  have ha1 : |(fva9_T p y).1| ≤ (1 + fva9_rho p) / (fva9_sig p * fva9_sr p) * b := by
    simp only [fva9_T]
    rw [abs_div, abs_of_pos (by positivity : 0 < fva9_sig p * fva9_sr p), div_le_iff₀ (by positivity)]
    calc |y.1 - fva9_rho p * y.2| ≤ |y.1| + fva9_rho p * |y.2| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hρ]
      _ ≤ b + fva9_rho p * b := by gcongr
      _ = _ := by field_simp
  have ha2 : |(fva9_T p y).2| ≤ 1 / fva9_sig p * b := by
    simp only [fva9_T]
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    calc |y.2| ≤ b := h2
      _ = _ := by field_simp
  unfold fva9_rad
  rw [Real.sqrt_le_left (by positivity)]
  calc (fva9_T p y).1 ^ 2 + (fva9_T p y).2 ^ 2 = |(fva9_T p y).1| ^ 2 + |(fva9_T p y).2| ^ 2 := by
        rw [sq_abs, sq_abs]
    _ ≤ (|(fva9_T p y).1| + |(fva9_T p y).2|) ^ 2 := by
        nlinarith [abs_nonneg (fva9_T p y).1, abs_nonneg (fva9_T p y).2]
    _ ≤ _ := by
        gcongr
        calc |(fva9_T p y).1| + |(fva9_T p y).2| ≤ _ + _ := add_le_add ha1 ha2
          _ = _ := by ring

end whitening

lemma fva9_lam_gt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 1 < fva_lam (fva9_om p) := by
  have h1 := fva9_om_gt hp0 hp1; have h2 := fva9_om_lt hp0 hp1
  rw [fva_lam, one_lt_div (by linarith [pi_pos])]; exact h2

lemma fva9_cw_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < fva_cw (fva9_om p) := by
  have h1 := fva9_om_gt hp0 hp1
  have hL := fva9_lam_gt_one hp0 hp1
  have hG : 0 < Gamma (fva_lam (fva9_om p) + 1) := Real.Gamma_pos_of_pos (by linarith)
  unfold fva_cw
  apply div_pos (Real.rpow_pos_of_pos (by norm_num) _)
  exact mul_pos (by linarith [pi_pos]) hG

/-- `|h(R,θ)| ≤ R^λ`. -/
lemma fva9_abs_hpol_le (ω R θ : ℝ) (hR : 0 ≤ R) : |fva_hpol ω R θ| ≤ R ^ fva_lam ω := by
  unfold fva_hpol
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hR _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hR _) (abs_sin_le_one _)

/-- **The small-return kernel bound** (pointwise form of eq. `eq:bi-small-return-bound`): for
`r ≥ d/2`, `x = 2a·1` and `y ∈ (0,4a]²`, `q^Σ_r(x,y) ≤ C (a^λ)²`, for small `a`. -/
lemma fva9_kernel_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {d : ℝ} (hd : 0 < d) :
    ∃ C a0 : ℝ, 0 < C ∧ 0 < a0 ∧ ∀ a r : ℝ, ∀ y : ℝ × ℝ, 0 < a → a < a0 → d / 2 ≤ r →
      0 < y.1 → y.1 ≤ 4 * a → 0 < y.2 → y.2 ≤ 4 * a →
        fva9_qSig p r (2 * a, 2 * a) y ≤ C * (a ^ fva_lam (fva9_om p)) ^ 2 := by
  set ω := fva9_om p with hω
  set L := fva_lam ω with hLdef
  obtain ⟨C0, δ, hC0, hδ, hcorner⟩ := fva_bi_corner ω (fva9_om_gt hp0 hp1) (fva9_om_lt hp0 hp1)
  have hρ := fva9_rho_pos hp0 hp1
  have hσ := fva9_sig_pos hp0 hp1
  have hs := fva9_sr_pos hp0 hp1
  have hJ := fva9_J_pos hp0 hp1
  have hcw := fva9_cw_pos hp0 hp1
  have hL1 : 1 < L := fva9_lam_gt_one hp0 hp1
  set K0 := (1 + fva9_rho p) / (fva9_sig p * fva9_sr p) + 1 / fva9_sig p with hK0
  have hK0p : 0 < K0 := by positivity
  set K := K0 * 4 with hK
  have hKp : 0 < K := by positivity
  set m := min δ 1 with hm
  have hmp : 0 < m := lt_min hδ one_pos
  have hmd : 0 < m * (d / 2) := by positivity
  set C := fva9_J p * (1 + C0) * fva_cw ω * (d / 2) ^ (-1 - L) * (K ^ L) ^ 2 with hC
  refine ⟨C, √(m * (d / 2)) / K, by positivity, div_pos (Real.sqrt_pos.2 hmd) hKp, ?_⟩
  intro a r y ha ha0 hr hy1 hy1' hy2 hy2'
  have hr0 : 0 < r := by linarith
  have hx1 : |(2 * a, 2 * a).1| ≤ 4 * a := by
    show |2 * a| ≤ 4 * a; rw [abs_of_pos (by linarith)]; linarith
  have hx2 : |(2 * a, 2 * a).2| ≤ 4 * a := by
    show |2 * a| ≤ 4 * a; rw [abs_of_pos (by linarith)]; linarith
  have hR1 := fva9_rad_T_le hp0 hp1 (2 * a, 2 * a) hx1 hx2
  have hR2 := fva9_rad_T_le hp0 hp1 y (b := 4 * a) (by rw [abs_of_pos hy1]; exact hy1')
    (by rw [abs_of_pos hy2]; exact hy2')
  rw [← hK0] at hR1 hR2
  have hR1' : fva9_rad (fva9_T p (2 * a, 2 * a)) ≤ K * a := by rw [hK]; linarith
  have hR2' : fva9_rad (fva9_T p y) ≤ K * a := by rw [hK]; linarith
  set R1 := fva9_rad (fva9_T p (2 * a, 2 * a))
  set R2 := fva9_rad (fva9_T p y)
  have hR1p : 0 < R1 := fva9_rad_T_pos hp0 hp1 _ (by simp only; linarith)
  have hR2p : 0 < R2 := fva9_rad_T_pos hp0 hp1 _ hy2
  have hθ := fva9_ang_T_mem hp0 hp1 (2 * a, 2 * a) (by simp only; linarith) (by simp only; linarith)
  have hφ := fva9_ang_T_mem hp0 hp1 y hy1 hy2
  -- `R₁R₂/r ≤ min δ 1`
  have hKa : K * a < √(m * (d / 2)) := by rwa [lt_div_iff₀ hKp, mul_comm] at ha0
  have hKa2 : (K * a) ^ 2 < m * (d / 2) := by
    have := pow_lt_pow_left₀ hKa (by positivity) (two_ne_zero)
    rwa [Real.sq_sqrt hmd.le] at this
  have hz : R1 * R2 / r ≤ m := by
    rw [div_le_iff₀ hr0]
    calc R1 * R2 ≤ (K * a) * (K * a) := mul_le_mul hR1' hR2' hR2p.le (by positivity)
      _ ≤ m * (d / 2) := by nlinarith
      _ ≤ m * r := by gcongr
  have hz0 : 0 ≤ R1 * R2 / r := by positivity
  have hc := hcorner r R1 R2 _ _ hr0 hR1p hR2p hθ hφ (hz.trans (min_le_left _ _))
  have hzp : (R1 * R2 / r) ^ min 2 L ≤ 1 :=
    Real.rpow_le_one hz0 (hz.trans (min_le_right _ _)) (le_min (by norm_num) (by linarith))
  have hzp0 : 0 ≤ (R1 * R2 / r) ^ min 2 L := Real.rpow_nonneg hz0 _
  set Q := fva_qlead ω r R1 (fva9_ang (fva9_T p (2 * a, 2 * a))) R2 (fva9_ang (fva9_T p y))
    with hQ
  -- `|lead| ≤ c_ω (d/2)^{-1-λ} (K^λ)² (a^λ)²`
  have hlead : |Q| ≤ fva_cw ω * (d / 2) ^ (-1 - L) * (K ^ L) ^ 2 * (a ^ L) ^ 2 := by
    rw [hQ, fva_qlead]
    simp only [abs_mul]
    rw [abs_of_pos hcw, abs_of_nonneg (Real.rpow_nonneg hr0.le _), abs_of_pos (exp_pos _)]
    have he : exp (-(R1 ^ 2 + R2 ^ 2) / (2 * r)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      nlinarith
    have hrp : r ^ (-1 - L) ≤ (d / 2) ^ (-1 - L) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hr (by linarith)
    have hh1 := fva9_abs_hpol_le ω R1 (fva9_ang (fva9_T p (2 * a, 2 * a))) hR1p.le
    have hh2 := fva9_abs_hpol_le ω R2 (fva9_ang (fva9_T p y)) hR2p.le
    rw [← hLdef] at hh1 hh2
    have hKaL : (K * a) ^ L = K ^ L * a ^ L := Real.mul_rpow hKp.le ha.le
    have h1' : R1 ^ L ≤ K ^ L * a ^ L := hKaL ▸ Real.rpow_le_rpow hR1p.le hR1' (by linarith)
    have h2' : R2 ^ L ≤ K ^ L * a ^ L := hKaL ▸ Real.rpow_le_rpow hR2p.le hR2' (by linarith)
    have hA : 0 ≤ K ^ L * a ^ L := by positivity
    calc fva_cw ω * r ^ (-1 - L) * exp (-(R1 ^ 2 + R2 ^ 2) / (2 * r)) *
          |fva_hpol ω R1 (fva9_ang (fva9_T p (2 * a, 2 * a)))| * |fva_hpol ω R2 (fva9_ang (fva9_T p y))|
        ≤ fva_cw ω * (d / 2) ^ (-1 - L) * 1 * (K ^ L * a ^ L) * (K ^ L * a ^ L) := by
          gcongr
          · exact hh1.trans h1'
          · exact hh2.trans h2'
      _ = _ := by ring
  have hq : fva_qpol ω r R1 (fva9_ang (fva9_T p (2 * a, 2 * a))) R2 (fva9_ang (fva9_T p y)) ≤
      (1 + C0) * |Q| := by
    have e1 := le_abs_self Q
    have e2 := (le_abs_self _).trans hc
    have e3 : C0 * (R1 * R2 / r) ^ min 2 L * Q ≤ C0 * |Q| := by
      calc C0 * (R1 * R2 / r) ^ min 2 L * Q ≤ C0 * (R1 * R2 / r) ^ min 2 L * |Q| :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
        _ ≤ C0 * 1 * |Q| := by gcongr
        _ = _ := by ring
    linarith
  unfold fva9_qSig
  rw [← hω]
  calc fva9_J p * fva_qpol ω r R1 _ R2 _ ≤ fva9_J p * ((1 + C0) * |Q|) :=
        mul_le_mul_of_nonneg_left hq hJ.le
    _ ≤ fva9_J p * ((1 + C0) * (fva_cw ω * (d / 2) ^ (-1 - L) * (K ^ L) ^ 2 * (a ^ L) ^ 2)) := by
        gcongr
    _ = _ := by rw [hC]; ring


/-! ## Premises -/

namespace Imported

/-- **The killed heat kernel of correlated Brownian motion in the quadrant is the whitened wedge
series** (classical: Carslaw–Jaeger, *Conduction of Heat in Solids*, 2nd ed., §14 (the Dirichlet
heat kernel of a wedge by separation of variables / Bessel expansion); Bañuelos–Smits, *Brownian
motion in cones*, PTRF 108 (1997), eq. (2.6)), combined with the linear change of variables.
For the correlated Brownian motion `Z` of `IsCorrBM` (`Var U(t) = Var V(t) = σ²t`, `σ² = (1-p)/2`,
`Cov(U(t),V(t)) = pt/2 = ρσ²t`, `ρ = p/(1-p)`), `T Z` is a standard planar Brownian motion, where
`T = fva9_T p` (upper triangular, `det T = fva9_J p = 1/(σ²√(1-ρ²))`), and `T` maps
`D = (0,∞)²` onto the wedge `W = {0 < arg < ω}`, `ω = arccos(-ρ) ∈ (π/2, π)`, whose Dirichlet
heat kernel (for generator `Δ/2`) is the series `fva_qpol ω`. Hence for `x ∈ D`, `r > 0` and Borel
`A ⊆ D`:
`P(x + Z(s) ∈ D ∀ s ∈ [0,r], x + Z(r) ∈ A) = ∫_A |det T| q^W_r(Tx, Ty) dy`.
We only use (and state) the inequality `≤`. -/
def WedgeKernelSeries : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : unitInterval) (Z : Ω → PathL),
    0 < (p : ℝ) → (p : ℝ) < 1 / 2 → IsCorrBM P p Z →
    ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → ∀ r : ℝ, 0 < r →
    ∀ A : Set (ℝ × ℝ), MeasurableSet A → A ⊆ {y | 0 < y.1 ∧ 0 < y.2} →
      P {ω | (∀ s ∈ Icc 0 r, 0 < x.1 + (Z ω s).1 ∧ 0 < x.2 + (Z ω s).2) ∧ x + Z ω r ∈ A} ≤
        ∫⁻ y in A, ENNReal.ofReal (fva9_qSig p r x y)

end Imported

/-- Stationarity of increments: the increment process after a deterministic time `u ≥ 0` of a
correlated Brownian motion is again a correlated Brownian motion. -/
lemma fva9_isCorrBM_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}
    {Z : Ω → PathL} (hZ : IsCorrBM P p Z) {u : ℝ} (hu : 0 ≤ u) :
    IsCorrBM P p (fun ω => shiftR u (Z ω)) := by
  obtain ⟨hmeas, B, hB, hind, hrep⟩ := hZ
  set α := Sheffield.alpha (p : ℝ) with hαdef
  have hα : 0 ≤ α := le_max_right _ _
  let c : Fin 4 → ℝ≥0 := fun i => if i = 0 then (α * u).toNNReal else u.toNNReal
  refine ⟨?_, fun i t ω => B i (c i + t) ω - B i (c i) ω, fun i => (hB i).shift (c i), ?_, ?_⟩
  · exact (continuous_shiftR.comp (continuous_const.prodMk continuous_id)).measurable.comp hmeas
  · exact hind.comp (fun i f t => f (c i + t) - f (c i))
      (fun i => Measurable.of_eval (fun t => (measurable_pi_apply _).sub (measurable_pi_apply _)))
  · filter_upwards [hrep] with ω h t
    show shiftR u (Z ω) t = _
    have e0 : (α * (u + max t 0)).toNNReal = (α * u).toNNReal + (α * t).toNNReal := by
      rw [mul_add, Real.toNNReal_add (by positivity) (by positivity)]
      congr 1
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, mul_zero, Real.toNNReal_zero,
          Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hα ht)]
      · rw [max_eq_left ht]
    have e1 : (u + max t 0).toNNReal = u.toNNReal + t.toNNReal := by
      rw [Real.toNNReal_add hu (le_max_right _ _)]
      congr 1
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, Real.toNNReal_zero, Real.toNNReal_of_nonpos ht]
      · rw [max_eq_left ht]
    rw [shiftR_apply, h, h, e0, e1]
    simp only [c, Lmap, ite_true, show (1 : Fin 4) ≠ 0 by decide, ite_false]
    ext <;> simp <;> ring

namespace Imported

/-- **Reflection-principle bound for the running maximum of `|W|`** (classical; Mörters–Peres,
*Brownian Motion*, Thm. 2.21 (reflection principle) together with the Gaussian tail
`P(N(0,δ) ≥ x) ≤ ½ e^{-x²/(2δ)}`; Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*,
§2.6.A): for a standard Brownian motion `W`, `δ > 0`, `x > 0`,
`P(∃ s ∈ [0,δ], |W s| ≥ x) ≤ 2 P(max_{[0,δ]} W ≥ x) = 4 P(W_δ ≥ x) ≤ 2 e^{-x²/(2δ)}`; we state the
weaker constant `4`. (`P` of a possibly non-measurable set is the outer measure; since `W` has
a.s. continuous paths the set agrees a.s. with a measurable one, so the bound holds.) -/
def ReflectionSup : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
    ∀ δ x : ℝ, 0 < δ → 0 < x →
      P {ω | ∃ s : ℝ≥0, (s : ℝ) ≤ δ ∧ x ≤ |W s ω|} ≤ ENNReal.ofReal (4 * exp (-x ^ 2 / (2 * δ)))

end Imported

/-- Discrete modulus-of-continuity event for a path `f` on `[0,M]` at scale `1/N`: on each window
`[k/N, k/N + 2/N]`, `k ≤ NM`, the path moves by less than `a/2` from its left endpoint. -/
def fva9_modOK (f : ℝ≥0 → ℝ) (N M : ℕ) (a : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ N * M → ∀ s : ℝ≥0, (s : ℝ) ≤ 2 / N →
    |f ((k : ℝ≥0) / N + s) - f ((k : ℝ≥0) / N)| < a / 2

lemma fva9_modOK_apply {f : ℝ≥0 → ℝ} {N M : ℕ} {a : ℝ} (hN : 0 < N)
    (h : fva9_modOK f N M a) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvM : v ≤ M)
    (hvu : v - u ≤ 1 / N) : |f u.toNNReal - f v.toNNReal| < a := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set k := ⌊u * N⌋₊ with hk
  have hk1 : (k : ℝ) ≤ u * N := Nat.floor_le (by positivity)
  have hk2 : u * N < k + 1 := Nat.lt_floor_add_one _
  have hkM : k ≤ N * M := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith
  have hc : (((k : ℝ≥0) / N : ℝ≥0) : ℝ) = (k : ℝ) / N := by push_cast; rfl
  have hcu : (k : ℝ) / N ≤ u := by rw [div_le_iff₀ hNr]; exact hk1
  have hcu' : u - (k : ℝ) / N < 1 / N := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hNr]; linarith
  have key : ∀ w : ℝ, (k : ℝ) / N ≤ w → w - (k : ℝ) / N ≤ 2 / N →
      |f w.toNNReal - f ((k : ℝ≥0) / N)| < a / 2 := by
    intro w hw1 hw2
    have e : w.toNNReal = (k : ℝ≥0) / N + (w - (k : ℝ) / N).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, hc, Real.coe_toNNReal _ (by linarith),
        Real.coe_toNNReal _ (by linarith)]
      ring
    rw [e]
    exact h k hkM _ (by rw [Real.coe_toNNReal _ (by linarith)]; exact hw2)
  have h1 := key u hcu (by
    have : (1 : ℝ) / N ≤ 2 / N := by gcongr; norm_num
    linarith)
  have h2 := key v (hcu.trans huv) (by
    have : (2 : ℝ) / N = 1 / N + 1 / N := by ring
    linarith)
  calc |f u.toNNReal - f v.toNNReal|
      ≤ |f u.toNNReal - f ((k : ℝ≥0) / N)| + |f v.toNNReal - f ((k : ℝ≥0) / N)| := by
        rw [← abs_neg (f v.toNNReal - _)]
        refine (abs_add_le _ _).trans_eq' ?_
        ring_nf
    _ < a / 2 + a / 2 := add_lt_add h1 h2
    _ = a := by ring

/-- Union bound for the modulus event of one Brownian motion. -/
lemma fva9_modOK_compl (hRS : Imported.ReflectionSup) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {N : ℕ} (M : ℕ) (hN : 0 < N)
    {a : ℝ} (ha : 0 < a) :
    P {ω | ¬ fva9_modOK (fun t => B t ω) N M a} ≤
      ((N * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * exp (-(a / 2) ^ 2 / (2 * (2 / N)))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : {ω | ¬ fva9_modOK (fun t => B t ω) N M a} ⊆
      ⋃ k ∈ Finset.range (N * M + 1), {ω | ∃ s : ℝ≥0, (s : ℝ) ≤ 2 / N ∧
        a / 2 ≤ |(fun t ω => B ((k : ℝ≥0) / N + t) ω - B ((k : ℝ≥0) / N) ω) s ω|} := by
    intro ω hω
    simp only [fva9_modOK, not_forall, not_lt, Set.mem_ofPred_eq] at hω
    obtain ⟨k, hk, s, hs, hle⟩ := hω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨k, by omega, s, hs, hle⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ (fun k _ => hRS P _ (hB.shift _) (2 / N) (a / 2)
    (by positivity) (by positivity))).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]

/-- The modulus of the correlated path `z(t) = Lmap(f₀(αt), f₁(t))` from those of `f₀, f₁`. -/
lemma fva9_Zmod {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {z : ℝ → ℝ × ℝ} {f0 f1 : ℝ≥0 → ℝ}
    {N M : ℕ} {a : ℝ} (hN : 0 < N)
    (hz : ∀ t, z t = Lmap (f0 (α * t).toNNReal, f1 t.toNNReal))
    (h0 : fva9_modOK f0 N M a) (h1 : fva9_modOK f1 N M a) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hvM : v ≤ M) (hvu : v - u ≤ 1 / N) :
    |(z u).1 - (z v).1| < a ∧ |(z u).2 - (z v).2| < a := by
  have g0 := fva9_modOK_apply hN h0 (mul_nonneg hα0 hu) (mul_le_mul_of_nonneg_left huv hα0)
    ((mul_le_of_le_one_left (hu.trans huv) hα1).trans hvM)
    (by rw [← mul_sub]; exact (mul_le_of_le_one_left (sub_nonneg.2 huv) hα1).trans hvu)
  have g1 := fva9_modOK_apply hN h1 hu huv hvM hvu
  rw [hz u, hz v]
  simp only [Lmap]
  rw [abs_lt] at g0 g1
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [g0.1, g0.2, g1.1, g1.2]

/-- **Pathwise grid step** of the proof of Lemma 9: a returning cone interval `[s,t]` of duration
`≥ d` produces a grid pair `u = ⌈sN⌉/N`, `v = ⌊tN⌋/N` with `v - u ≥ d/2` such that the
increment path after `u`, shifted by `2a·1`, stays in `D` on `[u,v]` and ends in `(0,4a]²`. -/
lemma fva9_path_incl {z : ℝ → ℝ × ℝ} {N M : ℕ} {a d : ℝ} (hN : 0 < N) (hd0 : 0 < d)
    (hNd : 4 / d ≤ N)
    (hmod : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ M → v - u ≤ 1 / N →
      |(z u).1 - (z v).1| < a ∧ |(z u).2 - (z v).2| < a)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htM : t ≤ M) (hd : d ≤ t - s) (heq : z s = z t)
    (hcone : ∀ w ∈ Icc s t, InCone z t w) :
    ∃ j k : ℕ, j ≤ N * M ∧ k ≤ N * M ∧ d / 2 ≤ ((k : ℝ) - j) / N ∧
      (∀ w ∈ Icc 0 (((k : ℝ) - j) / N), 0 < 2 * a + ((z ((j : ℝ) / N + w)).1 - (z ((j : ℝ) / N)).1)
        ∧ 0 < 2 * a + ((z ((j : ℝ) / N + w)).2 - (z ((j : ℝ) / N)).2)) ∧
      2 * a + ((z ((j : ℝ) / N + ((k : ℝ) - j) / N)).1 - (z ((j : ℝ) / N)).1) ∈ Ioc 0 (4 * a) ∧
      2 * a + ((z ((j : ℝ) / N + ((k : ℝ) - j) / N)).2 - (z ((j : ℝ) / N)).2) ∈ Ioc 0 (4 * a) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N : 2 / (N : ℝ) ≤ d / 2 := by
    rw [div_le_iff₀ hd0] at hNd
    rw [div_le_div_iff₀ hNr two_pos]; linarith
  set j := ⌈s * N⌉₊ with hj
  set k := ⌊t * N⌋₊ with hk
  have hj1 : s * N ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < s * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk1 : (k : ℝ) ≤ t * N := Nat.floor_le (mul_nonneg (by linarith) hNr.le)
  have hk2 : t * N < k + 1 := Nat.lt_floor_add_one _
  set u := (j : ℝ) / N with hu
  set v := (k : ℝ) / N with hv
  have hsu : s ≤ u := by rw [hu, le_div_iff₀ hNr]; exact hj1
  have hus : u - s ≤ 1 / N := by
    have : (j : ℝ) / N < s + 1 / N := by
      rw [div_lt_iff₀ hNr, add_mul, one_div_mul_cancel hNr.ne']; linarith
    linarith
  have hvt : v ≤ t := by rw [hv, div_le_iff₀ hNr]; exact hk1
  have htv : t - v ≤ 1 / N := by
    have : t < v + 1 / N := by rw [hv, ← add_div, lt_div_iff₀ hNr]; linarith
    linarith
  have hr : ((k : ℝ) - j) / N = v - u := by rw [hu, hv, sub_div]
  have hvu : d / 2 ≤ v - u := by
    have : (1 : ℝ) / N + 1 / N = 2 / N := by ring
    linarith
  have hkM : k ≤ N * M := by
    apply Nat.floor_le_of_le; push_cast
    rw [mul_comm (N : ℝ)]; exact mul_le_mul_of_nonneg_right htM hNr.le
  have hjk : j ≤ k := by
    have : (j : ℝ) ≤ k := by
      have : u ≤ v := by linarith
      rwa [hu, hv, div_le_div_iff_of_pos_right hNr] at this
    exact_mod_cast this
  have m1' := hmod s u hs.le hsu (by linarith) hus
  have m2' := hmod v t (by linarith) hvt htM htv
  rw [abs_lt, abs_lt] at m1' m2'
  refine ⟨j, k, hjk.trans hkM, hkM, hr ▸ hvu, ?_, ?_, ?_⟩
  · intro w hw
    rw [hr] at hw
    obtain ⟨hc1, hc2⟩ := hcone (u + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rw [← heq] at hc1 hc2
    exact ⟨by linarith [m1'.1.1], by linarith [m1'.2.1]⟩
  · rw [hr, show u + (v - u) = v by ring]
    rw [heq] at m1'
    constructor <;> linarith [m1'.1.1, m1'.1.2, m2'.1.1, m2'.1.2]
  · rw [hr, show u + (v - u) = v by ring]
    rw [heq] at m1'
    constructor <;> linarith [m1'.2.1, m1'.2.2, m2'.2.1, m2'.2.2]

/-- `x e^{-x^β/16} → 0`. -/
lemma fva9_tendsto_x_exp {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => x * exp (-(x ^ β / 16))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / β) (1 / 16) (by norm_num)).comp
    (tendsto_rpow_atTop hβ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp]
  rw [← Real.rpow_mul hx, mul_one_div_cancel hβ.ne', Real.rpow_one]
  congr 2; ring

/-- The two error terms of the grid argument tend to `0` when `a = N^{-α}`,
`1/(1+λ) < α < 1/2`. -/
lemma fva9_asymp {L α : ℝ} (hL : 1 < L) (hα1 : 1 / (1 + L) < α) (hα2 : α < 1 / 2) (M : ℕ)
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun N : ℕ => 2 * ((N * M + 1 : ℕ) : ℝ) *
        (4 * exp (-((N : ℝ) ^ (-α) / 2) ^ 2 / (2 * (2 / N)))) +
      ((N * M + 1 : ℕ) : ℝ) ^ 2 * (C * (((N : ℝ) ^ (-α)) ^ L) ^ 2 *
        (4 * (N : ℝ) ^ (-α)) * (4 * (N : ℝ) ^ (-α)))) atTop (𝓝 0) := by
  have hα0 : 0 < α := lt_trans (by positivity) hα1
  have hβ : 0 < 1 - 2 * α := by linarith
  have hγ : 0 < 2 * α * (1 + L) - 2 := by
    rw [div_lt_iff₀ (by linarith)] at hα1; linarith
  rw [show (0 : ℝ) = 8 * (M + 1) * 0 + 16 * C * (M + 1) ^ 2 * 0 by ring]
  apply Tendsto.add
  · -- first term
    have hlim := ((fva9_tendsto_x_exp hβ).comp tendsto_natCast_atTop_atTop).const_mul
      (8 * ((M : ℝ) + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun N => by rw [mul_zero]; positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < N := by linarith
      have e : ((N : ℝ) ^ (-α) / 2) ^ 2 / (2 * (2 / N)) = (N : ℝ) ^ (1 - 2 * α) / 16 := by
        have : (N : ℝ) ^ (1 - 2 * α) = ((N : ℝ) ^ (-α)) ^ 2 * N := by
          rw [sq, ← Real.rpow_add hN0, ← Real.rpow_add_one hN0.ne']; congr 1; ring
        rw [this]; field_simp; ring
      rw [neg_div, e]
      simp only [Function.comp]
      have hc : ((N * M + 1 : ℕ) : ℝ) ≤ ((M : ℝ) + 1) * N := by push_cast; nlinarith
      have hexp : 0 ≤ exp (-((N : ℝ) ^ (1 - 2 * α) / 16)) := (exp_pos _).le
      calc 2 * ((N * M + 1 : ℕ) : ℝ) * (4 * exp (-((N : ℝ) ^ (1 - 2 * α) / 16)))
          = 8 * ((N * M + 1 : ℕ) : ℝ) * exp (-((N : ℝ) ^ (1 - 2 * α) / 16)) := by ring
        _ ≤ 8 * (((M : ℝ) + 1) * N) * exp (-((N : ℝ) ^ (1 - 2 * α) / 16)) := by gcongr
        _ = _ := by ring
  · have hlim := ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul
      (16 * C * ((M : ℝ) + 1) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun N => by rw [mul_zero]; positivity
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < N := by linarith
      simp only [Function.comp]
      have hc : ((N * M + 1 : ℕ) : ℝ) ≤ ((M : ℝ) + 1) * N := by push_cast; nlinarith
      have e : (((N : ℝ) ^ (-α)) ^ L) ^ 2 * (4 * (N : ℝ) ^ (-α)) * (4 * (N : ℝ) ^ (-α)) *
          (N : ℝ) ^ 2 = 16 * (N : ℝ) ^ (-(2 * α * (1 + L) - 2)) := by
        rw [← Real.rpow_mul hN0.le]
        have : (N : ℝ) ^ (-(2 * α * (1 + L) - 2)) =
            (N : ℝ) ^ (-α * L) * (N : ℝ) ^ (-α * L) * (N : ℝ) ^ (-α) * (N : ℝ) ^ (-α) *
              ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 : ℝ)) := by
          simp only [← Real.rpow_add hN0]; congr 1; ring
        rw [this, Real.rpow_one]; ring
      have hpos : 0 ≤ (((N : ℝ) ^ (-α)) ^ L) ^ 2 * (4 * (N : ℝ) ^ (-α)) * (4 * (N : ℝ) ^ (-α)) :=
        by positivity
      calc ((N * M + 1 : ℕ) : ℝ) ^ 2 * (C * (((N : ℝ) ^ (-α)) ^ L) ^ 2 *
            (4 * (N : ℝ) ^ (-α)) * (4 * (N : ℝ) ^ (-α)))
          = C * ((((N : ℝ) ^ (-α)) ^ L) ^ 2 * (4 * (N : ℝ) ^ (-α)) * (4 * (N : ℝ) ^ (-α))) *
              ((N * M + 1 : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ C * ((((N : ℝ) ^ (-α)) ^ L) ^ 2 * (4 * (N : ℝ) ^ (-α)) * (4 * (N : ℝ) ^ (-α))) *
              (((M : ℝ) + 1) * N) ^ 2 := by gcongr
        _ = C * ((M : ℝ) + 1) ^ 2 * ((((N : ℝ) ^ (-α)) ^ L) ^ 2 * (4 * (N : ℝ) ^ (-α)) *
              (4 * (N : ℝ) ^ (-α)) * (N : ℝ) ^ 2) := by ring
        _ = _ := by rw [e]; ring

/-! ## Per-grid-pair probability bound -/

/-- **One grid pair** (stationary increments + the wedge kernel): the probability that the
increment path after `u`, shifted by `2a·1`, stays in `D` on `[0,r]` and ends in `(0,4a]²` is at
most `K · (4a)²` when `q^Σ_r(2a·1, ·) ≤ K` on `(0,4a]²`. -/
lemma fva9_pair_bound (hWK : Imported.WedgeKernelSeries) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {Z : Ω → PathL} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hZ : IsCorrBM P p Z) {a u r K : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hr : 0 < r)
    (hK : ∀ y : ℝ × ℝ, 0 < y.1 → y.1 ≤ 4 * a → 0 < y.2 → y.2 ≤ 4 * a →
      fva9_qSig p r (2 * a, 2 * a) y ≤ K) :
    P {ω | (∀ w ∈ Icc 0 r, 0 < 2 * a + ((Z ω (u + w)).1 - (Z ω u).1)
        ∧ 0 < 2 * a + ((Z ω (u + w)).2 - (Z ω u).2)) ∧
      2 * a + ((Z ω (u + r)).1 - (Z ω u).1) ∈ Ioc 0 (4 * a) ∧
      2 * a + ((Z ω (u + r)).2 - (Z ω u).2) ∈ Ioc 0 (4 * a)} ≤
      ENNReal.ofReal K * (ENNReal.ofReal (4 * a) * ENNReal.ofReal (4 * a)) := by
  set A : Set (ℝ × ℝ) := Ioc 0 (4 * a) ×ˢ Ioc 0 (4 * a) with hA
  have hAm : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioc
  have hAD : A ⊆ {y | 0 < y.1 ∧ 0 < y.2} := fun y hy => ⟨hy.1.1, hy.2.1⟩
  have hW := hWK P p (fun ω => shiftR u (Z ω)) hp0 hp1 (fva9_isCorrBM_shift hZ hu) (2 * a, 2 * a)
    (by simp only; linarith) (by simp only; linarith) r hr A hAm hAD
  have hsub : {ω | (∀ w ∈ Icc 0 r, 0 < 2 * a + ((Z ω (u + w)).1 - (Z ω u).1)
        ∧ 0 < 2 * a + ((Z ω (u + w)).2 - (Z ω u).2)) ∧
      2 * a + ((Z ω (u + r)).1 - (Z ω u).1) ∈ Ioc 0 (4 * a) ∧
      2 * a + ((Z ω (u + r)).2 - (Z ω u).2) ∈ Ioc 0 (4 * a)} ⊆
      {ω | (∀ s ∈ Icc 0 r, 0 < (2 * a, 2 * a).1 + (shiftR u (Z ω) s).1 ∧
        0 < (2 * a, 2 * a).2 + (shiftR u (Z ω) s).2) ∧ (2 * a, 2 * a) + shiftR u (Z ω) r ∈ A} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨h1, h2, h3⟩ := hω
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [shiftR_apply, max_eq_left hs.1]
      exact h1 s hs
    · rw [shiftR_apply, max_eq_left hr.le]
      exact ⟨h2, h3⟩
  refine (measure_mono hsub).trans (hW.trans ?_)
  calc ∫⁻ y in A, ENNReal.ofReal (fva9_qSig p r (2 * a, 2 * a) y)
      ≤ ∫⁻ _ in A, ENNReal.ofReal K := by
        refine setLIntegral_mono' hAm fun y hy => ENNReal.ofReal_le_ofReal ?_
        exact hK y hy.1.1 hy.1.2 hy.2.1 hy.2.2
    _ = _ := by
        rw [setLIntegral_const, hA, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
          sub_zero]

/-! ## The grid union bound for fixed `M`, `d` -/

/-- The event of a returning cone interval `[s,t] ⊂ (0,M]` of duration `≥ d`. -/
def fva9_bad {Ω : Type} (Z : Ω → PathL) (M : ℕ) (d : ℝ) : Set Ω :=
  {ω | ∃ s t : ℝ, 0 < s ∧ s < t ∧ t ≤ M ∧ d ≤ t - s ∧ Z ω s = Z ω t ∧
    ∀ w ∈ Icc s t, InCone (⇑(Z ω)) t w}

/-- The single-grid-pair event (with `u = j/N`, `r = (k-j)/N ≥ d/2`). -/
def fva9_E {Ω : Type} (Z : Ω → PathL) (N : ℕ) (a d : ℝ) (j k : ℕ) : Set Ω :=
  {ω | d / 2 ≤ ((k : ℝ) - j) / N ∧
    ((∀ w ∈ Icc 0 (((k : ℝ) - j) / N), 0 < 2 * a + ((Z ω ((j : ℝ) / N + w)).1 - (Z ω ((j : ℝ) / N)).1)
        ∧ 0 < 2 * a + ((Z ω ((j : ℝ) / N + w)).2 - (Z ω ((j : ℝ) / N)).2)) ∧
      2 * a + ((Z ω ((j : ℝ) / N + ((k : ℝ) - j) / N)).1 - (Z ω ((j : ℝ) / N)).1) ∈ Ioc 0 (4 * a) ∧
      2 * a + ((Z ω ((j : ℝ) / N + ((k : ℝ) - j) / N)).2 - (Z ω ((j : ℝ) / N)).2) ∈ Ioc 0 (4 * a))}

lemma fva9_alpha_le_one {p : ℝ} (hp : 0 ≤ p) : Sheffield.alpha p ≤ 1 :=
  max_le (by linarith) zero_le_one

/-- The bound on `P(bad)` at grid scale `1/N` and modulus level `a`. -/
lemma fva9_bad_le (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {Z : Ω → PathL} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hZ : IsCorrBM P p Z) (M : ℕ) {d : ℝ} (hd : 0 < d) {N : ℕ} (hN : 0 < N) (hNd : 4 / d ≤ N)
    {a K : ℝ} (ha : 0 < a)
    (hK : ∀ r : ℝ, ∀ y : ℝ × ℝ, d / 2 ≤ r → 0 < y.1 → y.1 ≤ 4 * a → 0 < y.2 → y.2 ≤ 4 * a →
      fva9_qSig p r (2 * a, 2 * a) y ≤ K) :
    P (fva9_bad Z M d) ≤
      2 * (((N * M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * exp (-(a / 2) ^ 2 / (2 * (2 / N))))) +
      ((N * M + 1 : ℕ) : ℝ≥0∞) ^ 2 *
        (ENNReal.ofReal K * (ENNReal.ofReal (4 * a) * ENNReal.ofReal (4 * a))) := by
  have hZ' := hZ
  obtain ⟨_, B, hB, _, hrep⟩ := hZ'
  set α := Sheffield.alpha (p : ℝ) with hαdef
  have hα0 : 0 ≤ α := le_max_right _ _
  have hα1 : α ≤ 1 := fva9_alpha_le_one hp0.le
  set n := N * M + 1 with hn
  set S0 : Set Ω := {ω | ¬ ∀ t : ℝ, Z ω t = Lmap (B 0 (α * t).toNNReal ω, B 1 t.toNNReal ω)}
  have hS0 : P S0 = 0 := ae_iff.1 hrep
  set S1 : Set Ω := {ω | ¬ fva9_modOK (fun t => B 0 t ω) N M a}
  set S2 : Set Ω := {ω | ¬ fva9_modOK (fun t => B 1 t ω) N M a}
  set U : Set Ω := ⋃ j ∈ Finset.range n, ⋃ k ∈ Finset.range n, fva9_E Z N a d j k
  have hsub : fva9_bad Z M d ⊆ ((S0 ∪ S1) ∪ S2) ∪ U := by
    intro ω hω
    obtain ⟨s, t, hs, hst, htM, hdst, heq, hcone⟩ := hω
    by_cases h0 : ω ∈ S0
    · exact Or.inl (Or.inl (Or.inl h0))
    by_cases h1 : ω ∈ S1
    · exact Or.inl (Or.inl (Or.inr h1))
    by_cases h2 : ω ∈ S2
    · exact Or.inl (Or.inr h2)
    refine Or.inr ?_
    simp only [S0, S1, S2, Set.mem_ofPred_eq, not_not] at h0 h1 h2
    have hmod := fun u v hu huv hvM hvu =>
      fva9_Zmod (z := ⇑(Z ω)) hα0 hα1 hN h0 h1 h2 (u := u) (v := v) hu huv hvM hvu
    obtain ⟨j, k, hj, hk, hr, h3, h4, h5⟩ :=
      fva9_path_incl hN hd hNd hmod hs hst htM hdst heq hcone
    simp only [U, Set.mem_iUnion, Finset.mem_range]
    exact ⟨j, by omega, k, by omega, hr, h3, h4, h5⟩
  have hU : P U ≤ (n : ℝ≥0∞) ^ 2 *
      (ENNReal.ofReal K * (ENNReal.ofReal (4 * a) * ENNReal.ofReal (4 * a))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _).trans ?_
    have hE : ∀ j k : ℕ, P (fva9_E Z N a d j k) ≤
        ENNReal.ofReal K * (ENNReal.ofReal (4 * a) * ENNReal.ofReal (4 * a)) := by
      intro j k
      by_cases hc : d / 2 ≤ ((k : ℝ) - j) / N
      · have hsub' : fva9_E Z N a d j k ⊆ {ω | (∀ w ∈ Icc 0 (((k : ℝ) - j) / N),
            0 < 2 * a + ((Z ω ((j : ℝ) / N + w)).1 - (Z ω ((j : ℝ) / N)).1)
            ∧ 0 < 2 * a + ((Z ω ((j : ℝ) / N + w)).2 - (Z ω ((j : ℝ) / N)).2)) ∧
            2 * a + ((Z ω ((j : ℝ) / N + ((k : ℝ) - j) / N)).1 - (Z ω ((j : ℝ) / N)).1) ∈
              Ioc 0 (4 * a) ∧
            2 * a + ((Z ω ((j : ℝ) / N + ((k : ℝ) - j) / N)).2 - (Z ω ((j : ℝ) / N)).2) ∈
              Ioc 0 (4 * a)} := fun ω hω => hω.2
        refine (measure_mono hsub').trans ?_
        exact fva9_pair_bound hWK hp0 hp1 hZ ha (by positivity) (by linarith)
          (fun y => hK _ y hc)
      · have : fva9_E Z N a d j k = ∅ := by
          ext ω; simp only [fva9_E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hc h.1
        rw [this, measure_empty]; exact zero_le
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hE j k).trans ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    rw [sq, mul_assoc]
  refine (measure_mono hsub).trans ?_
  have h1 := fva9_modOK_compl hRS (hB 0) M hN ha
  have h2 := fva9_modOK_compl hRS (hB 1) M hN ha
  have e1 : P ((S0 ∪ S1) ∪ S2) ≤ P S1 + P S2 := by
    calc P ((S0 ∪ S1) ∪ S2) ≤ P (S0 ∪ S1) + P S2 := measure_union_le _ _
      _ ≤ (P S0 + P S1) + P S2 := by gcongr; exact measure_union_le _ _
      _ = P S1 + P S2 := by rw [hS0, zero_add]
  calc P (((S0 ∪ S1) ∪ S2) ∪ U) ≤ P ((S0 ∪ S1) ∪ S2) + P U := measure_union_le _ _
    _ ≤ P S1 + P S2 + P U := by gcongr
    _ ≤ _ + _ + _ := add_le_add (add_le_add h1 h2) hU
    _ = _ := by rw [← hn, ← two_mul]

lemma fva9_ennreal_conv (n : ℕ) {e K b : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hb : 0 ≤ b) :
    2 * ((n : ℝ≥0∞) * ENNReal.ofReal e) +
      (n : ℝ≥0∞) ^ 2 * (ENNReal.ofReal K * (ENNReal.ofReal b * ENNReal.ofReal b)) =
    ENNReal.ofReal (2 * (n : ℝ) * e + (n : ℝ) ^ 2 * (K * b * b)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

/-- **The bad event for fixed `M`, `d` is null** (`ε = 1/N → 0`, `a = ε^α`). -/
lemma fva9_bad_null (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {Z : Ω → PathL} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hZ : IsCorrBM P p Z) (M : ℕ) {d : ℝ} (hd : 0 < d) : P (fva9_bad Z M d) = 0 := by
  obtain ⟨C, a0, hC, ha0, hker⟩ := fva9_kernel_bound hp0 hp1 hd
  set L := fva_lam (fva9_om p) with hL
  have hL1 : 1 < L := fva9_lam_gt_one hp0 hp1
  set αe := (1 / (1 + L) + 1 / 2) / 2 with hαe
  have hlt : 1 / (1 + L) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by linarith)
  have hα1 : 1 / (1 + L) < αe := by rw [hαe]; linarith
  have hα2 : αe < 1 / 2 := by rw [hαe]; linarith
  have hα0 : 0 < αe := lt_trans (by positivity) hα1
  have hg := fva9_asymp hL1 hα1 hα2 M hC.le
  have hsmall : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-αe) < a0 :=
    ((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds ha0)
  have hb : ∀ᶠ N : ℕ in atTop, P (fva9_bad Z M d) ≤ ENNReal.ofReal
      (2 * ((N * M + 1 : ℕ) : ℝ) * (4 * exp (-((N : ℝ) ^ (-αe) / 2) ^ 2 / (2 * (2 / N)))) +
        ((N * M + 1 : ℕ) : ℝ) ^ 2 * (C * (((N : ℝ) ^ (-αe)) ^ L) ^ 2 *
          (4 * (N : ℝ) ^ (-αe)) * (4 * (N : ℝ) ^ (-αe)))) := by
    filter_upwards [hsmall, eventually_ge_atTop 1, eventually_ge_atTop ⌈4 / d⌉₊] with N h1 h2 h3
    have hN0 : (0 : ℝ) < N := by exact_mod_cast h2
    have ha : 0 < (N : ℝ) ^ (-αe) := Real.rpow_pos_of_pos hN0 _
    refine (fva9_bad_le hWK hRS hp0 hp1 hZ M hd (N := N) (by omega) (Nat.ceil_le.1 h3) ha
      (K := C * (((N : ℝ) ^ (-αe)) ^ L) ^ 2)
      (fun r y hr hy1 hy1' hy2 hy2' => hker _ r y ha h1 hr hy1 hy1' hy2 hy2')).trans_eq ?_
    exact fva9_ennreal_conv _ (by positivity) (by positivity) (by positivity)
  have := ge_of_tendsto (ENNReal.tendsto_ofReal hg) hb
  rw [ENNReal.ofReal_zero] at this
  exact le_antisymm this (zero_le)

/-! ## Main theorem -/

/-- **Lemma `lem:bi-cone-nonreturn`** (FV, Lemma 9): almost surely the correlated Brownian motion
`Z` of `IsCorrBM` (`0 < p < 1/2`) has no cone interval `[s,t] ⊂ (0,b)` returning to its vertex,
`Z(s) = Z(t)`, `Z ≥ Z(t)` on `[s,t]`, for every `b`. -/
theorem fva9_nonReturn (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (Z : Ω → PathL) (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ b : ℝ, fva_NonReturnOn (Z ω) 0 b := by
  have hnull : ∀ q : ℕ × ℕ, P (fva9_bad Z q.1 (1 / ((q.2 : ℝ) + 1))) = 0 :=
    fun q => fva9_bad_null hWK hRS hp0 hp1 hZ q.1 (by positivity)
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_forall, fva_NonReturnOn] at hω
  obtain ⟨b, s, t, hs, hst, _, heq, hcone⟩ := hω
  push Not at hcone
  obtain ⟨M, hM⟩ := exists_nat_ge t
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hst)
  simp only [Set.mem_iUnion]
  exact ⟨(M, n), s, t, hs, hst, hM, hn.le, heq, hcone⟩

end FV

