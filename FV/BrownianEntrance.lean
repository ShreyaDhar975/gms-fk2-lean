import FV.BrownianKernel

/-!
# FV §2, Lemma `lem:bi-corner-bridge`: analytic content (radial integral, normalization,
entrance law), for the wedge kernel `fva_qpol` defined by its series.

Polar coordinates: `z = (r, θ) ∈ (0,∞) × (0,ω)`; the area measure is `r dr dθ`, implemented as
`∫ p, f p * p.1 ∂(fva2e_polar ω)` with `fva2e_polar ω = dr|_(0,∞) ⊗ dθ|_(0,ω)`.
No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace FV

/-- Gaussian moments: `∫_0^∞ r^q e^{-a r²} dr = Γ((q+1)/2) / (2 a^{(q+1)/2})`. -/
lemma fva2e_gaussMoment (q a : ℝ) (hq : -1 < q) (ha : 0 < a) :
    ∫ r in Ioi (0:ℝ), r ^ q * exp (-a * r ^ 2) = Gamma ((q + 1) / 2) / (2 * a ^ ((q + 1) / 2)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow two_pos hq ha
  simp_rw [Real.rpow_two] at h
  rw [h, neg_div, Real.rpow_neg ha.le]
  have : 0 < a ^ ((q + 1) / 2) := by positivity
  field_simp

lemma fva2e_gaussMoment_integrable (q a : ℝ) (hq : -1 < q) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ q * exp (-a * r ^ 2)) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_sq ha hq

/-- The `j`-th term of the radial integrand, after expanding `I_L(br)`. -/
def fva2e_radTerm (L a b : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  (b / 2) ^ (L + 2 * j) / ((j.factorial : ℝ) * Gamma (L + j + 1)) *
    (r ^ (2 * L + 2 * j + 1) * exp (-a * r ^ 2))

lemma fva2e_radTerm_integrable (L a b : ℝ) (hL : 0 < L) (ha : 0 < a) (j : ℕ) :
    IntegrableOn (fva2e_radTerm L a b j) (Ioi 0) := by
  unfold fva2e_radTerm
  exact (fva2e_gaussMoment_integrable _ a (by have := (j.cast_nonneg : (0:ℝ) ≤ j); linarith) ha).const_mul _

lemma fva2e_radTerm_integral (L a b : ℝ) (hL : 0 < L) (ha : 0 < a) (hb : 0 ≤ b) (j : ℕ) :
    ∫ r in Ioi (0:ℝ), fva2e_radTerm L a b j r =
      (b / 2) ^ L / (2 * a ^ (L + 1)) * ((b ^ 2 / (4 * a)) ^ j / (j.factorial : ℝ)) := by
  unfold fva2e_radTerm
  rw [integral_const_mul, fva2e_gaussMoment _ a (by have := (j.cast_nonneg : (0:ℝ) ≤ j); linarith) ha]
  have e1 : (2 * L + 2 * (j:ℝ) + 1 + 1) / 2 = L + j + 1 := by ring
  rw [e1]
  have hG : 0 < Gamma (L + j + 1) := Gamma_pos_of_pos (by positivity)
  have hf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hb2 : 0 ≤ b / 2 := by positivity
  have e2 : (b / 2) ^ (L + 2 * (j:ℝ)) = (b / 2) ^ L * ((b / 2) ^ 2) ^ j := by
    rw [Real.rpow_add_of_nonneg hb2 hL.le (by positivity), Real.rpow_mul hb2,
      Real.rpow_two, Real.rpow_natCast]
  have e3 : a ^ (L + j + 1) = a ^ (L + 1) * a ^ j := by
    rw [show L + (j:ℝ) + 1 = (L + 1) + j by ring, Real.rpow_add ha, Real.rpow_natCast]
  have e4 : (b ^ 2 / (4 * a)) ^ j = ((b / 2) ^ 2) ^ j / a ^ j := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [e2, e3, e4]
  have : 0 < a ^ (L + 1) := by positivity
  have haj : (0:ℝ) < a ^ j := pow_pos ha j
  field_simp

lemma fva2e_radTerm_nonneg (L a b : ℝ) (hL : 0 < L) (hb : 0 ≤ b) (j : ℕ) (r : ℝ) (hr : 0 < r) :
    0 ≤ fva2e_radTerm L a b j r := by
  unfold fva2e_radTerm
  have hG : 0 < Gamma (L + j + 1) := Gamma_pos_of_pos (by positivity)
  positivity

lemma fva2e_radial_pointwise (L a b r : ℝ) (hb : 0 ≤ b) (hr : 0 < r) :
    r ^ (L + 1) * exp (-a * r ^ 2) * fva_besselI L (b * r) = ∑' j, fva2e_radTerm L a b j r := by
  unfold fva_besselI
  rw [← tsum_mul_left]
  congr 1; funext j
  unfold fva2e_radTerm
  rw [show b * r / 2 = (b / 2) * r by ring, Real.mul_rpow (by positivity) hr.le]
  have : r ^ (2 * L + 2 * (j:ℝ) + 1) = r ^ (L + 1) * r ^ (L + 2 * (j:ℝ)) := by
    rw [← Real.rpow_add hr]; ring_nf
  rw [this]; ring

lemma fva2e_exp_tsum (x : ℝ) : ∑' n : ℕ, x ^ n / (n.factorial : ℝ) = exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- **Radial integral** (proof of Lemma `lem:bi-corner-bridge`):
`∫_0^∞ r^{λ+1} e^{-a r²} I_λ(b r) dr = b^λ / (2^{λ+1} a^{λ+1}) · e^{b²/(4a)}` for `a > 0`, `b ≥ 0`.
Proved by Tonelli on the nonnegative power series of `I_λ` and Gaussian moments. -/
theorem fva2e_radial (L a b : ℝ) (hL : 0 < L) (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ r in Ioi (0:ℝ), r ^ (L + 1) * exp (-a * r ^ 2) * fva_besselI L (b * r) =
      b ^ L / (2 ^ (L + 1) * a ^ (L + 1)) * exp (b ^ 2 / (4 * a)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => fva2e_radial_pointwise L a b r hb (mem_Ioi.mp hr))]
  have hnorm : ∀ j : ℕ, ∫ r in Ioi (0:ℝ), ‖fva2e_radTerm L a b j r‖ =
      ∫ r in Ioi (0:ℝ), fva2e_radTerm L a b j r := fun j =>
    setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => Real.norm_of_nonneg (fva2e_radTerm_nonneg L a b hL hb j r (mem_Ioi.mp hr)))
  rw [← integral_tsum_of_summable_integral_norm (fva2e_radTerm_integrable L a b hL ha) ?_]
  · simp_rw [fva2e_radTerm_integral L a b hL ha hb]
    rw [tsum_mul_left, fva2e_exp_tsum, Real.div_rpow hb (by norm_num),
      Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    have : 0 < a ^ (L + 1) := by positivity
    have : 0 < (2:ℝ) ^ L := by positivity
    field_simp
  · simp_rw [hnorm, fva2e_radTerm_integral L a b hL ha hb]
    exact (Real.summable_pow_div_factorial _).mul_left _

/-! ## Angular integrals -/

lemma fva2e_int_cos_nat (L ω : ℝ) (hLω : L * ω = π) (hL : 0 < L) (n : ℕ) (hn : 1 ≤ n) :
    ∫ θ in (0:ℝ)..ω, cos (n * L * θ) = 0 := by
  have hc : (n:ℝ) * L ≠ 0 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hc, integral_cos]
  rw [mul_zero, sin_zero, sub_zero, mul_assoc, hLω, sin_nat_mul_pi, smul_zero]

lemma fva2e_Ioo_eq_interval (f : ℝ → ℝ) (ω : ℝ) (hω : 0 ≤ ω) :
    ∫ θ in Ioo 0 ω, f θ = ∫ θ in (0:ℝ)..ω, f θ := by
  rw [intervalIntegral.integral_of_le hω, integral_Ioc_eq_integral_Ioo]

/-- Angular orthogonality: `∫_0^ω sin(λθ) sin((k+1)λθ) dθ = ω/2` if `k = 0` and `0` otherwise. -/
lemma fva2e_angular (L ω : ℝ) (hLω : L * ω = π) (hL : 0 < L) (hω : 0 < ω) (k : ℕ) :
    ∫ θ in Ioo 0 ω, sin (L * θ) * sin ((k + 1) * L * θ) = if k = 0 then ω / 2 else 0 := by
  rw [fva2e_Ioo_eq_interval _ ω hω.le]
  have e : ∀ θ : ℝ, sin (L * θ) * sin ((k + 1) * L * θ) =
      (cos ((k:ℕ) * L * θ) - cos (((k + 2 : ℕ) : ℝ) * L * θ)) / 2 := by
    intro θ
    have h1 : cos ((k:ℕ) * L * θ) = cos ((k + 1) * L * θ - L * θ) := by congr 1; ring
    have h2 : cos (((k + 2 : ℕ) : ℝ) * L * θ) = cos ((k + 1) * L * θ + L * θ) := by
      congr 1; push_cast; ring
    rw [h1, h2, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    fva2e_int_cos_nat L ω hLω hL (k + 2) (by omega)]
  split_ifs with hk
  · subst hk; simp
  · rw [fva2e_int_cos_nat L ω hLω hL k (by omega)]; simp

/-- Normalization: `∫_0^ω sin²(λθ) dθ = ω/2`. -/
lemma fva2e_sin_sq (L ω : ℝ) (hLω : L * ω = π) (hL : 0 < L) (hω : 0 < ω) :
    ∫ θ in Ioo 0 ω, sin (L * θ) ^ 2 = ω / 2 := by
  have := fva2e_angular L ω hLω hL hω 0
  simp only [Nat.cast_zero, zero_add, one_mul, ite_true] at this
  rw [← this]; congr 1; funext θ; ring

/-- Normalization: `∫_0^∞ r^{2λ+1} e^{-a r²} dr = Γ(λ+1)/(2 a^{λ+1})`. -/
lemma fva2e_radial_sq (L a : ℝ) (hL : 0 < L) (ha : 0 < a) :
    ∫ r in Ioi (0:ℝ), r ^ (2 * L + 1) * exp (-a * r ^ 2) = Gamma (L + 1) / (2 * a ^ (L + 1)) := by
  rw [fva2e_gaussMoment _ a (by linarith) ha]
  rw [show (2 * L + 1 + 1) / 2 = L + 1 by ring]

/-! ## A global bound for the Bessel series -/

/-- `x^c e^{-x} ≤ Γ(c+1)` for `c, x ≥ 0` (from the Euler integral). -/
lemma fva2e_gamma_lower (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) : x ^ c * exp (-x) ≤ Gamma (c + 1) := by
  rw [Gamma_eq_integral (by linarith)]
  simp only [add_sub_cancel_right]
  have hint : IntegrableOn (fun y => exp (-y) * y ^ c) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := c + 1) (by linarith)
    simpa using this
  calc x ^ c * exp (-x) = ∫ y in Ioi x, x ^ c * exp (-y) := by
        rw [integral_const_mul, integral_exp_neg_Ioi]
    _ ≤ ∫ y in Ioi x, exp (-y) * y ^ c := by
        refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi x).const_mul _)
          (hint.mono_set (Ioi_subset_Ioi hx)) measurableSet_Ioi ?_
        intro y hy
        rw [mul_comm]
        gcongr
        exact le_of_lt hy
    _ ≤ ∫ y in Ioi 0, exp (-y) * y ^ c := by
        refine setIntegral_mono_set hint ?_ (Eventually.of_forall (fun y (hy : y ∈ Ioi x) => (Ioi_subset_Ioi hx hy : y ∈ Ioi 0)))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have : 0 < y := hy
        positivity

lemma fva2e_besselTerm_le (a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) (j : ℕ) :
    0 ≤ (z / 2) ^ (a + 2 * j) / ((j.factorial : ℝ) * Gamma (a + j + 1)) ∧
    (z / 2) ^ (a + 2 * j) / ((j.factorial : ℝ) * Gamma (a + j + 1)) ≤
      exp z / 2 ^ a * ((z / 4) ^ j / (j.factorial : ℝ)) := by
  have hG : 0 < Gamma (a + j + 1) := Gamma_pos_of_pos (by positivity)
  have hf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  refine ⟨by positivity, ?_⟩
  have hz2 : 0 ≤ z / 2 := by positivity
  have e1 : (z / 2) ^ (a + 2 * (j:ℝ)) = z ^ (a + j) / (2 ^ a * 2 ^ j) * (z / 2) ^ j := by
    rw [show a + 2 * (j:ℝ) = (a + j) + j by ring, Real.rpow_add_of_nonneg hz2 (by positivity)
      (by positivity), Real.rpow_natCast, Real.div_rpow hz (by norm_num),
      Real.rpow_add (show (0:ℝ) < 2 by norm_num) a j, Real.rpow_natCast]
  have hgl := fva2e_gamma_lower (a + j) z (by positivity) hz
  have hle : z ^ (a + j) ≤ exp z * Gamma (a + j + 1) := by
    have := mul_le_mul_of_nonneg_right hgl (exp_pos z).le
    rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, mul_comm] at this
  rw [e1]
  have h4 : (z / 4) ^ j = (z / 2) ^ j / 2 ^ j := by rw [← div_pow]; ring_nf
  rw [h4]
  have h2a : 0 < (2:ℝ) ^ a := by positivity
  have h2j : 0 < (2:ℝ) ^ j := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hzj : 0 ≤ (z / 2) ^ j := by positivity
  calc z ^ (a + ↑j) / (2 ^ a * 2 ^ j) * (z / 2) ^ j
      ≤ exp z * Gamma (a + j + 1) / (2 ^ a * 2 ^ j) * (z / 2) ^ j := by gcongr
    _ = _ := by field_simp

lemma fva2e_besselI_summable (a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    Summable (fun j : ℕ => (z / 2) ^ (a + 2 * j) / ((j.factorial : ℝ) * Gamma (a + j + 1))) :=
  Summable.of_nonneg_of_le (fun j => (fva2e_besselTerm_le a z ha hz j).1)
    (fun j => (fva2e_besselTerm_le a z ha hz j).2)
    ((Real.summable_pow_div_factorial _).mul_left _)

/-- Global bound `0 ≤ I_a(z) ≤ 2^{-a} e^{5z/4}` for `a, z ≥ 0`. -/
lemma fva2e_besselI_le (a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) :
    0 ≤ fva_besselI a z ∧ fva_besselI a z ≤ exp (z + z / 4) / 2 ^ a := by
  refine ⟨tsum_nonneg (fun j => (fva2e_besselTerm_le a z ha hz j).1), ?_⟩
  unfold fva_besselI
  calc _ ≤ ∑' j : ℕ, exp z / 2 ^ a * ((z / 4) ^ j / (j.factorial : ℝ)) :=
        Summable.tsum_le_tsum (fun j => (fva2e_besselTerm_le a z ha hz j).2)
          (fva2e_besselI_summable a z ha hz) ((Real.summable_pow_div_factorial _).mul_left _)
    _ = _ := by rw [tsum_mul_left, fva2e_exp_tsum, exp_add]; ring

/-! ## Bounds for the kernel series -/

lemma fva2e_kterm_le (L z u v : ℝ) (hL : 1 ≤ L) (hz : 0 ≤ z) (k : ℕ) :
    |fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * u) * sin ((k + 1) * L * v)| ≤
      exp (z + z / 4) * (1 / 2) ^ k := by
  have ha : 0 ≤ ((k:ℝ) + 1) * L := by positivity
  obtain ⟨h0, h1⟩ := fva2e_besselI_le _ z ha hz
  have hk : (2:ℝ) ^ k ≤ 2 ^ (((k:ℝ) + 1) * L) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg h0]
  have s1 := abs_sin_le_one (((k:ℝ) + 1) * L * u)
  have s2 := abs_sin_le_one (((k:ℝ) + 1) * L * v)
  calc fva_besselI ((k + 1) * L) z * |sin ((k + 1) * L * u)| * |sin ((k + 1) * L * v)|
      ≤ fva_besselI ((k + 1) * L) z * 1 * 1 := by gcongr
    _ ≤ exp (z + z / 4) / 2 ^ (((k:ℝ) + 1) * L) := by rw [mul_one, mul_one]; exact h1
    _ ≤ exp (z + z / 4) / 2 ^ k := by gcongr
    _ = exp (z + z / 4) * (1 / 2) ^ k := by rw [one_div_pow]; ring

lemma fva2e_kseries_summable (L z u v : ℝ) (hL : 1 ≤ L) (hz : 0 ≤ z) :
    Summable (fun k : ℕ => fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * u) *
      sin ((k + 1) * L * v)) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (exp (z + z / 4)))
    (fun k => by rw [Real.norm_eq_abs]; exact fva2e_kterm_le L z u v hL hz k)

lemma fva2e_kseries_le (L z u v : ℝ) (hL : 1 ≤ L) (hz : 0 ≤ z) :
    |∑' k : ℕ, fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * u) * sin ((k + 1) * L * v)| ≤
      2 * exp (z + z / 4) := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left
    (exp (z + z / 4))
  have hs := fva2e_kseries_summable L z u v hL hz
  calc _ = ‖∑' k : ℕ, fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * u) *
          sin ((k + 1) * L * v)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, exp (z + z / 4) * (1 / 2) ^ k :=
        tsum_of_norm_bounded hg.hasSum (fun k => by
          rw [Real.norm_eq_abs]; exact fva2e_kterm_le L z u v hL hz k)
    _ = 2 * exp (z + z / 4) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num; ring

/-- Global bound on the kernel series: `|q_t(x,y)| ≤ (4/(ωt)) e^{-(r²+s²)/(2t)} e^{5rs/(4t)}`. -/
lemma fva2e_qpol_abs_le (ω t r θ s φ : ℝ) (hω : 0 < ω) (hL : 1 ≤ fva_lam ω) (ht : 0 < t)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |fva_qpol ω t r θ s φ| ≤
      4 / (ω * t) * exp (-(r ^ 2 + s ^ 2) / (2 * t)) * exp (r * s / t + r * s / t / 4) := by
  unfold fva_qpol
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (ω * t) * exp (-(r ^ 2 + s ^ 2) / (2 * t)))]
  have := fva2e_kseries_le (fva_lam ω) (r * s / t) θ φ hL (by positivity)
  calc _ ≤ 2 / (ω * t) * exp (-(r ^ 2 + s ^ 2) / (2 * t)) * (2 * exp (r * s / t + r * s / t / 4)) := by
        gcongr
    _ = _ := by ring

/-! ## Measurability -/

lemma fva2e_aesm_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hs : ∀ᵐ x ∂μ, Summable (fun n => f n x)) :
    AEStronglyMeasurable (fun x => ∑' n, f n x) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => Finset.aestronglyMeasurable_fun_sum (Finset.range n) (fun i _ => hf i))
    (hs.mono fun _ hx => hx.hasSum.tendsto_sum_nat)

lemma fva2e_besselI_aesm {α : Type*} [MeasurableSpace α] {μ : Measure α} (a : ℝ) (ha : 0 ≤ a)
    {F : α → ℝ} (hF : Measurable F) (hF0 : ∀ᵐ x ∂μ, 0 ≤ F x) :
    AEStronglyMeasurable (fun x => fva_besselI a (F x)) μ := by
  unfold fva_besselI
  refine fva2e_aesm_tsum (fun j => ?_) (hF0.mono fun x hx => fva2e_besselI_summable a _ ha hx)
  apply Measurable.aestronglyMeasurable
  exact ((hF.div_const 2).pow_const _).div_const _

/-- Polar coordinates on the wedge: the measure `dr dθ` on `(0,∞) × (0,ω)`.
The area element of `W` is `r dr dθ`, so integrals `∫_W f(z) dz` are written
`∫ p, f p * p.1 ∂(fva2e_polar ω)` with `p = (r, θ)`. -/
def fva2e_polar (ω : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 ω))

lemma fva2e_polar_ae (ω : ℝ) : ∀ᵐ p ∂(fva2e_polar ω), p ∈ Ioi (0:ℝ) ×ˢ Ioo 0 ω := by
  rw [fva2e_polar, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)

/-- The kernel `q_t((r,θ), y)` is a.e.-strongly measurable in `(r,θ)` for fixed `y = (ρ,φ)`. -/
lemma fva2e_qpol_aesm (ω t ρ φ : ℝ) (hL : 1 ≤ fva_lam ω) (ht : 0 < t) (hρ : 0 ≤ ρ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => fva_qpol ω t p.1 p.2 ρ φ) (fva2e_polar ω) := by
  have hae := fva2e_polar_ae ω
  have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => 2 / (ω * t) * exp (-(p.1 ^ 2 + ρ ^ 2) / (2 * t)))
      (fva2e_polar ω) := Continuous.aestronglyMeasurable (by fun_prop)
  have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ∑' k : ℕ,
      fva_besselI ((k + 1) * fva_lam ω) (p.1 * ρ / t) * sin ((k + 1) * fva_lam ω * p.2) *
        sin ((k + 1) * fva_lam ω * φ)) (fva2e_polar ω) := by
    refine fva2e_aesm_tsum (fun k => ?_) (hae.mono fun p hp =>
      fva2e_kseries_summable _ _ _ _ hL (by have : 0 < p.1 := hp.1; positivity))
    have hb : AEStronglyMeasurable (fun p : ℝ × ℝ => fva_besselI ((k + 1) * fva_lam ω) (p.1 * ρ / t))
        (fva2e_polar ω) :=
      fva2e_besselI_aesm _ (by positivity) (by fun_prop)
        (hae.mono fun p hp => by have : 0 < p.1 := hp.1; positivity)
    have hs1 : AEStronglyMeasurable (fun p : ℝ × ℝ => sin ((k + 1) * fva_lam ω * p.2))
        (fva2e_polar ω) := Continuous.aestronglyMeasurable (by fun_prop)
    exact (hb.mul hs1).mul aestronglyMeasurable_const
  exact h1.mul h2

/-! ## Gaussian-type integrability -/

lemma fva2e_lin_le (a β r : ℝ) (ha : 0 < a) : β * r ≤ a / 2 * r ^ 2 + β ^ 2 / (2 * a) := by
  have h : a / 2 * r ^ 2 + β ^ 2 / (2 * a) - β * r = (a * r - β) ^ 2 / (2 * a) := by
    field_simp; ring
  have : 0 ≤ (a * r - β) ^ 2 / (2 * a) := by positivity
  linarith

lemma fva2e_integrable_gauss_lin (q a β : ℝ) (hq : -1 < q) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ q * exp (-a * r ^ 2) * exp (β * r)) (Ioi 0) := by
  have hi := (fva2e_gaussMoment_integrable q (a / 2) hq (by positivity)).const_mul
    (exp (β ^ 2 / (2 * a)))
  refine hi.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, ← exp_add]
    rw [show exp (β ^ 2 / (2 * a)) * (r ^ q * exp (-(a / 2) * r ^ 2)) =
      r ^ q * exp (β ^ 2 / (2 * a) + -(a / 2) * r ^ 2) by rw [exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have := fva2e_lin_le a β r ha
    linarith

/-! ## The entrance law -/

/-- The entrance law `g_s(z) = c_ω s^{-1-λ} h(z) e^{-|z|²/(2s)}`, `z = (r, θ)` in polar coordinates. -/
def fva2e_g (ω s r θ : ℝ) : ℝ :=
  fva_cw ω * s ^ (-1 - fva_lam ω) * fva_hpol ω r θ * exp (-r ^ 2 / (2 * s))

lemma fva2e_lam_facts (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) :
    0 < ω ∧ 1 < fva_lam ω ∧ fva_lam ω < 2 ∧ fva_lam ω * ω = π := by
  have hω0 : 0 < ω := by linarith [pi_pos]
  refine ⟨hω0, ?_, ?_, ?_⟩
  · rw [fva_lam, lt_div_iff₀ hω0]; linarith
  · rw [fva_lam, div_lt_iff₀ hω0]; linarith
  · rw [fva_lam]; field_simp

lemma fva2e_cw_pos (ω : ℝ) (hω : 0 < ω) (hL : 0 < fva_lam ω) : 0 < fva_cw ω := by
  unfold fva_cw
  have := Gamma_pos_of_pos (by linarith : 0 < fva_lam ω + 1)
  positivity

lemma fva2e_entrance_integrable (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (s t ρ φ : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hρ : 0 ≤ ρ) :
    Integrable (fun p : ℝ × ℝ => fva2e_g ω s p.1 p.2 * fva_qpol ω t p.1 p.2 ρ φ * p.1)
      (fva2e_polar ω) := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  set L := fva_lam ω with hLdef
  have hc := fva2e_cw_pos ω hω0 (by linarith)
  set a := 1 / (2 * s) + 1 / (2 * t) with ha_def
  have ha : 0 < a := by positivity
  set β := 5 * ρ / (4 * t) with hβ
  set K := fva_cw ω * s ^ (-1 - L) * (4 / (ω * t)) with hK
  have hD : Integrable (fun p : ℝ × ℝ =>
      (K * (p.1 ^ (L + 1) * exp (-a * p.1 ^ 2) * exp (β * p.1))) * (fun _ : ℝ => (1:ℝ)) p.2)
      (fva2e_polar ω) :=
    Integrable.mul_prod (((fva2e_integrable_gauss_lin (L + 1) a β (by linarith) ha).const_mul K))
      (integrable_const 1)
  refine hD.mono' ?_ ?_
  · have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => fva2e_g ω s p.1 p.2) (fva2e_polar ω) := by
      apply Measurable.aestronglyMeasurable
      unfold fva2e_g fva_hpol
      fun_prop
    exact (hg.mul (fva2e_qpol_aesm ω t ρ φ hL1.le ht hρ)).mul
      (measurable_fst.aestronglyMeasurable)
  · filter_upwards [fva2e_polar_ae ω] with p hp
    obtain ⟨r, θ⟩ := p
    have hr : 0 < r := hp.1
    simp only [mul_one]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr]
    have hgle : |fva2e_g ω s r θ| ≤ fva_cw ω * s ^ (-1 - L) * r ^ L * exp (-r ^ 2 / (2 * s)) := by
      unfold fva2e_g fva_hpol
      rw [← hLdef, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hc,
        abs_of_pos (by positivity : 0 < s ^ (-1 - L)), abs_of_pos (by positivity : 0 < r ^ L),
        abs_of_pos (exp_pos _)]
      have := abs_sin_le_one (L * θ)
      calc fva_cw ω * s ^ (-1 - L) * (r ^ L * |sin (L * θ)|) * exp (-r ^ 2 / (2 * s))
          ≤ fva_cw ω * s ^ (-1 - L) * (r ^ L * 1) * exp (-r ^ 2 / (2 * s)) := by gcongr
        _ = _ := by ring
    have hqle : |fva_qpol ω t r θ ρ φ| ≤ 4 / (ω * t) * exp (-r ^ 2 / (2 * t)) * exp (β * r) := by
      refine (fva2e_qpol_abs_le ω t r θ ρ φ hω0 hL1.le ht hr.le hρ).trans ?_
      have e1 : exp (r * ρ / t + r * ρ / t / 4) = exp (β * r) := by congr 1; rw [hβ]; field_simp; ring
      rw [e1]
      gcongr
      nlinarith [sq_nonneg ρ]
    have hexp : exp (-r ^ 2 / (2 * s)) * exp (-r ^ 2 / (2 * t)) = exp (-a * r ^ 2) := by
      rw [← exp_add]; congr 1; rw [ha_def]; ring
    have hrL : r ^ L * r = r ^ (L + 1) := by rw [Real.rpow_add_one hr.ne']
    calc |fva2e_g ω s r θ| * |fva_qpol ω t r θ ρ φ| * r
        ≤ (fva_cw ω * s ^ (-1 - L) * r ^ L * exp (-r ^ 2 / (2 * s))) *
          (4 / (ω * t) * exp (-r ^ 2 / (2 * t)) * exp (β * r)) * r := by gcongr
      _ = K * ((r ^ L * r) * (exp (-r ^ 2 / (2 * s)) * exp (-r ^ 2 / (2 * t))) * exp (β * r)) := by
          rw [hK]; ring
      _ = _ := by rw [hexp, hrL]

/-- Angular integration of `g_s(z) q_t(z,w)` at fixed radius `r > 0`: by orthogonality only
the `k = 1` term of the kernel series survives (exchange of `∑` and `∫` justified by the
summable bound `fva2e_kterm_le`, uniform in the angle). -/
lemma fva2e_entrance_inner (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (s t ρ φ r : ℝ)
    (ht : 0 < t) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    ∫ θ in Ioo 0 ω, fva2e_g ω s r θ * fva_qpol ω t r θ ρ φ * r =
      fva_cw ω * s ^ (-1 - fva_lam ω) * r ^ fva_lam ω * exp (-r ^ 2 / (2 * s)) * r *
        (2 / (ω * t) * exp (-(r ^ 2 + ρ ^ 2) / (2 * t))) *
        (fva_besselI (fva_lam ω) (r * ρ / t) * sin (fva_lam ω * φ) * (ω / 2)) := by
  obtain ⟨hω0, hL1, -, hLω⟩ := fva2e_lam_facts ω hω1 hω2
  set L := fva_lam ω with hLdef
  set z := r * ρ / t with hz
  have hz0 : 0 ≤ z := by positivity
  set A := fva_cw ω * s ^ (-1 - L) * r ^ L * exp (-r ^ 2 / (2 * s)) * r *
    (2 / (ω * t) * exp (-(r ^ 2 + ρ ^ 2) / (2 * t))) with hA
  set F : ℕ → ℝ → ℝ := fun k θ => A * (sin (L * θ) * (fva_besselI ((k + 1) * L) z *
    sin ((k + 1) * L * θ) * sin ((k + 1) * L * φ))) with hF
  have hpt : ∀ θ, fva2e_g ω s r θ * fva_qpol ω t r θ ρ φ * r = ∑' k, F k θ := by
    intro θ
    simp only [hF]
    rw [tsum_mul_left, tsum_mul_left]
    unfold fva2e_g fva_hpol fva_qpol
    rw [← hLdef, ← hz, hA]
    ring
  simp_rw [hpt]
  clear_value A
  have hcont : ∀ k, Continuous (F k) := fun k => by simp only [hF]; fun_prop
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioo 0 ω)) := fun k =>
    ((hcont k).integrableOn_Icc (a := 0) (b := ω)).mono_set Ioo_subset_Icc_self
  have hbd : ∀ k θ, ‖F k θ‖ ≤ |A| * (exp (z + z / 4) * (1 / 2) ^ k) := fun k θ => by
    show ‖A * (sin (L * θ) * (fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * θ) *
      sin ((k + 1) * L * φ)))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := abs_sin_le_one (L * θ)
    have h2 := fva2e_kterm_le L z θ φ hL1.le hz0 k
    calc |A| * (|sin (L * θ)| * |fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * θ) *
          sin ((k + 1) * L * φ)|) ≤ |A| * (1 * (exp (z + z / 4) * (1 / 2) ^ k)) := by gcongr
      _ = _ := by ring
  have hsum : Summable fun k => ∫ θ in Ioo 0 ω, ‖F k θ‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _))
      (fun k => ?_)
      (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left
        (|A| * exp (z + z / 4))).mul_right (volume.real (Ioo (0:ℝ) ω)))
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0:ℝ) ω)
      (f := fun θ => ‖F k θ‖) measure_Ioo_lt_top
      (fun θ _ => by rw [norm_norm]; exact hbd k θ)
    calc ∫ θ in Ioo 0 ω, ‖F k θ‖ ≤ ‖∫ θ in Ioo 0 ω, ‖F k θ‖‖ := le_norm_self _
      _ ≤ _ := this
      _ = _ := by ring
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  have hterm : ∀ k, ∫ θ in Ioo 0 ω, F k θ = A * (fva_besselI ((k + 1) * L) z *
      sin ((k + 1) * L * φ)) * (if k = 0 then ω / 2 else 0) := fun k => by
    show ∫ θ in Ioo 0 ω, A * (sin (L * θ) * (fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * θ) *
      sin ((k + 1) * L * φ))) = _
    rw [← fva2e_angular L ω hLω (by linarith) hω0 k, ← integral_const_mul]
    congr 1; funext θ; ring
  simp_rw [hterm]
  rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
  simp
  ring

lemma fva2e_alg_pow (L s t ρ : ℝ) (hs : 0 < s) (ht : 0 < t) (hρ : 0 ≤ ρ) :
    s ^ (-1 - L) * (1 / t) * ((ρ / t) ^ L / (2 ^ (L + 1) * (1 / (2 * s) + 1 / (2 * t)) ^ (L + 1))) =
      (s + t) ^ (-1 - L) * ρ ^ L := by
  have ha : 1 / (2 * s) + 1 / (2 * t) = (s + t) / (2 * s * t) := by field_simp; ring
  rw [ha, Real.div_rpow (by positivity : (0:ℝ) ≤ s + t) (by positivity : (0:ℝ) ≤ 2 * s * t),
    Real.mul_rpow (by positivity : (0:ℝ) ≤ 2 * s) ht.le,
    Real.mul_rpow (by norm_num) hs.le, Real.div_rpow hρ ht.le,
    show -1 - L = -(L + 1) by ring, Real.rpow_neg hs.le, Real.rpow_neg (by positivity),
    Real.rpow_add_one ht.ne' L]
  have h1 : 0 < s ^ (L + 1) := by positivity
  have h2 : 0 < t ^ L := by positivity
  have h3 : 0 < (s + t) ^ (L + 1) := by positivity
  have h4 : 0 < (2:ℝ) ^ (L + 1) := by positivity
  field_simp

lemma fva2e_alg_exp (s t ρ : ℝ) (hs : 0 < s) (ht : 0 < t) :
    exp (-ρ ^ 2 / (2 * t)) * exp ((ρ / t) ^ 2 / (4 * (1 / (2 * s) + 1 / (2 * t)))) =
      exp (-ρ ^ 2 / (2 * (s + t))) := by
  rw [← exp_add]; congr 1
  field_simp
  ring

/-- **Entrance-law identity** (`eq:bi-entrance-semigroup`):
`∫_W g_s(z) q_t(z,w) dz = g_{s+t}(w)`, written in polar coordinates `z = (r,θ)` with the area
measure `r dr dθ` on `(0,∞) × (0,ω)`; here `w = (ρ, φ)` with `ρ ≥ 0` (any angle `φ`). -/
theorem fva2e_entrance (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (s t ρ φ : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hρ : 0 ≤ ρ) :
    ∫ p, fva2e_g ω s p.1 p.2 * fva_qpol ω t p.1 p.2 ρ φ * p.1 ∂(fva2e_polar ω) =
      fva2e_g ω (s + t) ρ φ := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  rw [fva2e_polar, integral_prod _ (fva2e_entrance_integrable ω hω1 hω2 s t ρ φ hs ht hρ)]
  simp only
  set L := fva_lam ω with hLdef
  set a := 1 / (2 * s) + 1 / (2 * t) with ha_def
  have ha : 0 < a := by positivity
  set K := fva_cw ω * s ^ (-1 - L) * (1 / t) * exp (-ρ ^ 2 / (2 * t)) * sin (L * φ) with hK
  have hcongr : ∀ r ∈ Ioi (0:ℝ), ∫ θ in Ioo 0 ω, fva2e_g ω s r θ * fva_qpol ω t r θ ρ φ * r =
      K * (r ^ (L + 1) * exp (-a * r ^ 2) * fva_besselI L ((ρ / t) * r)) := by
    intro r hr
    have hr0 : 0 < r := hr
    rw [fva2e_entrance_inner ω hω1 hω2 s t ρ φ r ht hρ hr0, ← hLdef, Real.rpow_add_one hr0.ne',
      show ρ / t * r = r * ρ / t by ring]
    have hexp : exp (-r ^ 2 / (2 * s)) * exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) =
        exp (-ρ ^ 2 / (2 * t)) * exp (-a * r ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; rw [ha_def]; ring
    have e : fva_cw ω * s ^ (-1 - L) * r ^ L * exp (-r ^ 2 / (2 * s)) * r *
        (2 / (ω * t) * exp (-(r ^ 2 + ρ ^ 2) / (2 * t))) *
        (fva_besselI L (r * ρ / t) * sin (L * φ) * (ω / 2)) =
        fva_cw ω * s ^ (-1 - L) * (r ^ L * r) * (exp (-r ^ 2 / (2 * s)) *
          exp (-(r ^ 2 + ρ ^ 2) / (2 * t))) * fva_besselI L (r * ρ / t) * sin (L * φ) *
          (2 / (ω * t) * (ω / 2)) := by ring
    rw [e, hexp, show 2 / (ω * t) * (ω / 2) = 1 / t by field_simp, hK]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    fva2e_radial L a (ρ / t) (by linarith) ha (by positivity)]
  unfold fva2e_g fva_hpol
  rw [← hLdef, hK]
  have hp := fva2e_alg_pow L s t ρ hs ht hρ
  have he := fva2e_alg_exp s t ρ hs ht
  rw [← ha_def] at hp he
  calc fva_cw ω * s ^ (-1 - L) * (1 / t) * exp (-ρ ^ 2 / (2 * t)) * sin (L * φ) *
        ((ρ / t) ^ L / (2 ^ (L + 1) * a ^ (L + 1)) * exp ((ρ / t) ^ 2 / (4 * a)))
      = fva_cw ω * (s ^ (-1 - L) * (1 / t) * ((ρ / t) ^ L / (2 ^ (L + 1) * a ^ (L + 1)))) *
          sin (L * φ) * (exp (-ρ ^ 2 / (2 * t)) * exp ((ρ / t) ^ 2 / (4 * a))) := by ring
    _ = _ := by rw [hp, he, neg_div]; ring

/-- The one-time excursion density (`eq:bi-excursion-density`, `j = 1`) in polar coordinates:
`c_ω T^{1+λ} t^{-1-λ} (T-t)^{-1-λ} h(z)² e^{-|z|²/(2t) - |z|²/(2(T-t))}`. -/
def fva2e_exc1 (ω T t r θ : ℝ) : ℝ :=
  fva_cw ω * T ^ (1 + fva_lam ω) * t ^ (-1 - fva_lam ω) * (T - t) ^ (-1 - fva_lam ω) *
    fva_hpol ω r θ ^ 2 * exp (-r ^ 2 / (2 * t) - r ^ 2 / (2 * (T - t)))

/-- **Normalization** (`j = 1`): `∫_W (excursion density) dz = 1` (area measure `r dr dθ`). -/
theorem fva2e_exc1_norm (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t : ℝ) (ht : 0 < t)
    (htT : t < T) :
    ∫ p, fva2e_exc1 ω T t p.1 p.2 * p.1 ∂(fva2e_polar ω) = 1 := by
  obtain ⟨hω0, hL1, -, hLω⟩ := fva2e_lam_facts ω hω1 hω2
  set L := fva_lam ω with hLdef
  have hTt : 0 < T - t := by linarith
  have hT0 : 0 < T := by linarith
  set a := 1 / (2 * t) + 1 / (2 * (T - t)) with ha_def
  have ha : 0 < a := by positivity
  set K := fva_cw ω * T ^ (1 + L) * t ^ (-1 - L) * (T - t) ^ (-1 - L) with hK
  have hpt : ∀ᵐ p ∂(fva2e_polar ω), fva2e_exc1 ω T t p.1 p.2 * p.1 =
      (K * (p.1 ^ (2 * L + 1) * exp (-a * p.1 ^ 2))) * sin (L * p.2) ^ 2 := by
    filter_upwards [fva2e_polar_ae ω] with p hp
    have hr : 0 < p.1 := hp.1
    unfold fva2e_exc1 fva_hpol
    rw [← hLdef, mul_pow, ← Real.rpow_natCast (p.1 ^ L) 2, ← Real.rpow_mul hr.le,
      show 2 * L + 1 = L * ((2:ℕ):ℝ) + 1 by push_cast; ring, Real.rpow_add_one hr.ne', hK]
    have : -p.1 ^ 2 / (2 * t) - p.1 ^ 2 / (2 * (T - t)) = -a * p.1 ^ 2 := by rw [ha_def]; ring
    rw [this]; ring
  rw [integral_congr_ae hpt, fva2e_polar, integral_prod_mul
    (fun r : ℝ => K * (r ^ (2 * L + 1) * exp (-a * r ^ 2))) (fun θ : ℝ => sin (L * θ) ^ 2),
    integral_const_mul,
    fva2e_radial_sq L a (by linarith) ha, fva2e_sin_sq L ω hLω (by linarith) hω0]
  have ha' : a = T / (2 * t * (T - t)) := by rw [ha_def]; field_simp; ring
  rw [hK, ha', Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity : (0:ℝ) ≤ 2 * t) hTt.le, Real.mul_rpow (by norm_num) ht.le,
    show -1 - L = -(L + 1) by ring, Real.rpow_neg ht.le, Real.rpow_neg hTt.le,
    show 1 + L = L + 1 by ring]
  unfold fva_cw
  rw [← hLdef, show 1 - L = 2 - (L + 1) by ring, Real.rpow_sub two_pos, Real.rpow_two]
  have := Gamma_pos_of_pos (by linarith : 0 < L + 1)
  have : 0 < T ^ (L + 1) := by have : 0 < T := by linarith
                               positivity
  have : 0 < t ^ (L + 1) := by positivity
  have : 0 < (T - t) ^ (L + 1) := by positivity
  have : 0 < (2:ℝ) ^ (L + 1) := by positivity
  field_simp


end FV


