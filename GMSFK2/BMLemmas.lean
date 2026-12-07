import GMSFK2.Intro

/-!
# Gwynne–Sun, FK planar maps II (arXiv 1505.03375), §3.4.1: Brownian-motion lemmas

## Done: Lemma `prop-bm-last-hit` (`bm_last_hit`)
Let `B` be a standard linear Brownian motion (Mathlib's `IsBrownianReal`), and let
`τ_u = lastHit (B ·) u 1` be the first `t ∈ [0,1]` such that `B_s > u` for every `s ∈ (t,1]`.
For `u > 0` and `0 < a ≤ b < 1`,
`P(τ_u ≤ b) = P(τ_u ≤ a) + ∫_a^b e^{−u²/2t} / (2π √(t(1−t))) dt`.
So the density of `τ_u` on `(0,1)` is `e^{−u²/2t}/(2π√(t(1−t)))`.

**Correction: the paper's constant is off by a factor 2.** The paper states the density
`e^{−u²/2t}/(π√(t(1−t)))`. The correct constant is `1/(2π)`, and the paper's own proof gives it: its
last displayed equality is wrong. The convolution `∫₀ᵗ s^{−3/2}e^{−u²/2s}(t−s)^{−1/2} ds` equals
`√(2π) |u|^{−1} t^{−1/2} e^{−u²/2t}`, so the left side of that display is
`e^{−u²/2t}/(2π√(t(1−t)))`. Sanity check at `u = 0`: the last zero `g` of `B` on `[0,1]` has the
arcsine density `1/(π√(t(1−t)))`, and `{τ_0 ∈ dt} = {g ∈ dt, B_1 > 0}` has half of it.
Downstream, only the form `a₀ t^{−1/2}(1−t)^{−1/2}e^{−…}` with some constant `a₀` is used.

**Other deviations.**
* `u > 0` is assumed (every use in the paper has `u ≥ b > 0` or `u ≥ C^{−1}`). The formula also
  holds for `u ≤ 0`, but the calculus proof used here relies on `∂ₜ h(z(t,x)) ≥ 0`, which needs
  `u ≥ 0`, and on the exceptional set `{t : z(t,x) = 0}` being finite, which needs `u ≠ 0`.
* The density is stated in CDF form (differences of `P(τ_u ≤ ·)`). This avoids needing the
  measurability of `{τ_u ≤ t}` for a merely a.s.-continuous `B`.
* `{t ∈ [0,1] : B_s > u ∀ s ∈ (t,1]}` always contains `1`, so the paper's clause "`τ_u = 0` if
  no such time exists" never applies.

**Route.** This differs from the paper, which uses the strong Markov property at the hitting time
`σ_u`, the arcsine law, and a convolution. Here:
1. `τ_u ≤ t ⟺ B_s > u for all s ∈ (t,1]` (`lastHit_le_iff`, deterministic).
2. Premise `Imported.ReflectionMarkov`:
   `P(B_s > u ∀ s ∈ (t,T]) = ∫ P(|N(0,T−t)| < y−u) N(0,t)(dy)`. This is the simple Markov property
   at the fixed time `t` combined with the reflection principle.
3. Gaussian calculus, all proved:
   * standardize to `∫ φ(x) h(z(t,x)) dx`, where `h(c) = P(|N(0,1)| < c)` and
     `z(t,x) = (√t x − u)/√(1−t)` (`lintegral_link`);
   * apply the FTC in `t` for each fixed `x`, off the countable set `{z = 0}` (`integral_Df`);
   * swap the integrals by Tonelli (`lintegral_diff_eq`);
   * evaluate the inner integral `∫ φ(x) ∂ₜh(z(t,x)) dx = e^{−u²/2t}/(2π√(t(1−t)))` exactly
     (`lintegral_phi_Df`). This uses the identity `x² + z² = (x − u√t)²/(1−t) + u²`.

## Imported premise added
* `Imported.ReflectionMarkov` (see its docstring).

## Not done (reasons)
The remaining five lemmas are not formalized in this file. Each needs infrastructure that neither
Mathlib nor the project has:
* `prop-Z-last-hit`: (i) `U/σ` and `Ṽ = V − a₁U` (`a₁ = p/(1−p)`) as independent standard
  Brownian motions built from GMS's `Zlimit`. Mathlib has the pieces (`IndepFun.hasGaussianLaw`,
  `IsGaussianProcess.indepFun_of_covariance_eq_zero`), but the plumbing is missing.
  (ii) Evaluating `Ṽ` at the random time `τ_u(U)` via Fubini, which needs a jointly measurable
  version of the path. (iii) Passing from the CDF form above to the law of `τ_u` on `(0,1)`.
  (iv) Brownian scaling in `T`. Also note that the paper's range `(t,v) ∈ (0,1) × ℝ` should read
  `(0,T) × ℝ`. The constants are `a₁ = p/(1−p)`, `a₂ = 1/(2σ²)` with `σ² = (1−p)/2`,
  `a₃ = 1/(2s²)` with `s² = Var Ṽ(1)`, and `a₀ = (2π)^{−3/2}/s`. Here `a₀` includes the corrected
  factor `1/2` from `prop-bm-last-hit`.
* `prop-last-unconditioned` needs the strong Markov property at the hitting time `σ_b`, which is
  not in Mathlib. It also needs the bound `P(H̃_b^ζ) ≲ ζ`. The paper calls this bound obvious, but
  its `V`-part ("`V ≥ −ζ` until `U` hits `b`") is a wedge exit estimate for a correlated planar
  Brownian motion, not a one-dimensional gambler's-ruin fact.
* `prop-bm-last-cond` and `prop-bm-uniform` concern the quadrant-conditioned process `Ẑ`.
  They need its Markov property at stopping times ([GMS, Lemma 3.1], [Shimura, §3]), regular
  conditional laws given the null events `{(τ̂_u, V̂(τ̂_u)) = (t,v')}`, and continuity of
  `P_t^{u,v}` in its parameters. None of this is available (compare `Imported.BMTip`).
* `prop-bm-point-asymp` needs the simple Markov property at time `1/2` for the four-BM
  construction, with path-space measurability. Its other inputs are GMS's cone asymptotics and a
  Gaussian lower bound through the bridge decomposition plus `Imported.BMSupport`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace GMS
namespace FK2
namespace BML

/-! ## Gaussian calculus for the last-hit density -/

/-- The standard normal density. -/
def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma phi_eq (x : ℝ) : phi x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

lemma phi_pos (x : ℝ) : 0 < phi x := by
  rw [phi_eq]; positivity

lemma continuous_phi : Continuous phi := by
  have : phi = fun x => (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := funext phi_eq
  rw [this]; fun_prop

/-- The paper's density of `τ_u` on `(0,1)`, with the corrected constant `1/(2π)`. -/
def lastHitDensity (u t : ℝ) : ℝ := exp (-u ^ 2 / (2 * t)) / (2 * π * √(t * (1 - t)))

/-- `z(t,x) = (√t x − u)/√(1−t)`. -/
def zf (u t x : ℝ) : ℝ := (√t * x - u) / √(1 - t)

/-- `∂ₜ z(t,x)`. -/
def dzf (u t x : ℝ) : ℝ := (x - u * √t) / (2 * √t * ((1 - t) * √(1 - t)))

/-- The integrand `∂ₜ h(z(t,x))`. -/
def Df (u t x : ℝ) : ℝ := if 0 < zf u t x then 2 * phi (zf u t x) * dzf u t x else 0

lemma zf_pos_iff {u t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < zf u t x ↔ u / √t < x := by
  have hs : 0 < √(1 - t) := Real.sqrt_pos.mpr (by linarith)
  have hst : 0 < √t := Real.sqrt_pos.mpr ht0
  rw [zf, div_pos_iff_of_pos_right hs, div_lt_iff₀ hst, sub_pos, mul_comm]

lemma exponent_id {u t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -x ^ 2 / 2 + -(zf u t x) ^ 2 / 2 = -u ^ 2 / 2 + -(x - u * √t) ^ 2 / (2 * (1 - t)) := by
  have hs : 0 < 1 - t := by linarith
  have h1 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have h2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt hs.le
  have hs' : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  rw [zf, div_pow, h2]
  field_simp
  linear_combination (u ^ 2 - x ^ 2) * h1

lemma phi_mul_Df {u t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    phi x * Df u t x = (Ioi (u / √t)).indicator (fun x =>
      exp (-u ^ 2 / 2) / (2 * π * √t * ((1 - t) * √(1 - t))) *
        ((x - u * √t) * exp (-(x - u * √t) ^ 2 / (2 * (1 - t))))) x := by
  by_cases hx : u / √t < x
  · rw [indicator_of_mem hx, Df, if_pos ((zf_pos_iff ht0 ht1).2 hx), phi_eq, phi_eq, dzf]
    have hst : 0 < √t := Real.sqrt_pos.mpr ht0
    have hs : 0 < √(1 - t) := Real.sqrt_pos.mpr (by linarith)
    have hpi : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    have hpi0 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    have he : exp (-x ^ 2 / 2) * exp (-zf u t x ^ 2 / 2) =
        exp (-u ^ 2 / 2) * exp (-(x - u * √t) ^ 2 / (2 * (1 - t))) := by
      rw [← exp_add, ← exp_add, exponent_id ht0 ht1]
    have h1t : 0 < 1 - t := by linarith
    field_simp
    rw [hpi]
    simp only [neg_div] at he
    linear_combination (2 * π * (x - u * √t)) * he
  · rw [indicator_of_notMem hx, Df, if_neg (fun h => hx ((zf_pos_iff ht0 ht1).1 h)), mul_zero]

lemma exponent_id2 {u t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -u ^ 2 / 2 + -(u / √t - u * √t) ^ 2 / (2 * (1 - t)) = -u ^ 2 / (2 * t) := by
  have hs : 0 < 1 - t := by linarith
  have h1 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have h3 : u / √t - u * √t = u * (1 - t) / √t := by
    field_simp; rw [h1]
  rw [h3, div_pow, h1]
  field_simp
  ring

lemma hasDerivAt_gaussTail (m s x : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => -s * exp (-(x - m) ^ 2 / (2 * s)))
      ((x - m) * exp (-(x - m) ^ 2 / (2 * s))) x := by
  have h1 : HasDerivAt (fun x => -(x - m) ^ 2 / (2 * s)) (-(2 * (x - m)) / (2 * s)) x := by
    have := (((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2 * s)
    simpa using this
  have h2 := (h1.exp).const_mul (-s)
  convert h2 using 1
  field_simp

lemma tendsto_gaussTail (m s : ℝ) (hs : 0 < s) :
    Tendsto (fun x => -s * exp (-(x - m) ^ 2 / (2 * s))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (x - m) ^ 2 / (2 * s)) atTop atTop :=
    ((tendsto_pow_atTop (two_ne_zero)).comp (tendsto_atTop_add_const_right _ (-m) tendsto_id)
      ).atTop_div_const (show (0 : ℝ) < 2 * s by positivity) |>.congr (fun x => by simp [sub_eq_add_neg])
  have h2 : Tendsto (fun x : ℝ => exp (-(x - m) ^ 2 / (2 * s))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    refine this.congr (fun x => ?_)
    simp [neg_div]
  simpa using h2.const_mul (-s)

/-- The inner Gaussian integral: `∫ φ(x) ∂ₜh(z(t,x)) dx` is the last-hit density. -/
lemma lintegral_phi_Df {u t : ℝ} (hu : 0 < u) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫⁻ x, ENNReal.ofReal (phi x * Df u t x) = ENNReal.ofReal (lastHitDensity u t) := by
  have hs : 0 < 1 - t := by linarith
  have hst : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : 0 < √(1 - t) := Real.sqrt_pos.mpr hs
  set C0 := exp (-u ^ 2 / 2) / (2 * π * √t * ((1 - t) * √(1 - t))) with hC0
  set g' : ℝ → ℝ := fun x => (x - u * √t) * exp (-(x - u * √t) ^ 2 / (2 * (1 - t)))
  have hfun : (fun x => ENNReal.ofReal (phi x * Df u t x)) =
      (Ioi (u / √t)).indicator (fun x => ENNReal.ofReal (C0 * g' x)) := by
    funext x
    rw [phi_mul_Df ht0 ht1]
    by_cases hx : x ∈ Ioi (u / √t)
    · simp [indicator_of_mem hx, g', C0]
    · simp [indicator_of_notMem hx]
  have hle : u * √t ≤ u / √t := by
    rw [le_div_iff₀ hst, mul_assoc, ← sq, Real.sq_sqrt ht0.le]
    nlinarith
  have hpos : ∀ x ∈ Ioi (u / √t), 0 ≤ g' x := fun x hx => by
    have : 0 ≤ x - u * √t := by have := hx.out; linarith
    exact mul_nonneg this (exp_pos _).le
  have hderiv : ∀ x ∈ Ioi (u / √t), HasDerivAt (fun x => -(1 - t) *
      exp (-(x - u * √t) ^ 2 / (2 * (1 - t)))) (g' x) x :=
    fun x _ => hasDerivAt_gaussTail _ _ x hs
  have hcont : ContinuousWithinAt (fun x => -(1 - t) *
      exp (-(x - u * √t) ^ 2 / (2 * (1 - t)))) (Ici (u / √t)) (u / √t) :=
    (hasDerivAt_gaussTail (u * √t) (1 - t) _ hs).continuousAt.continuousWithinAt
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos (tendsto_gaussTail _ _ hs)
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos (tendsto_gaussTail _ _ hs)
  rw [hfun, lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
    (hint.const_mul C0) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx =>
      mul_nonneg (by positivity) (hpos x hx))), integral_const_mul, hval]
  congr 1
  rw [lastHitDensity, hC0, Real.sqrt_mul ht0.le]
  have he : exp (-u ^ 2 / 2) * exp (-(u / √t - u * √t) ^ 2 / (2 * (1 - t))) =
      exp (-u ^ 2 / (2 * t)) := by rw [← exp_add, exponent_id2 ht0 ht1]
  rw [← he]
  field_simp
  ring

/-- `Φ₀(c) = ∫₀ᶜ φ`. -/
def Phi0 (c : ℝ) : ℝ := ∫ y in (0 : ℝ)..c, phi y

/-- `h(c) = P(|N(0,1)| < c) = 2Φ₀(max c 0)`. -/
def hf (c : ℝ) : ℝ := 2 * Phi0 (max c 0)

lemma hasDerivAt_Phi0 (c : ℝ) : HasDerivAt Phi0 (phi c) c :=
  (continuous_phi.integral_hasStrictDerivAt 0 c).hasDerivAt

lemma continuous_Phi0 : Continuous Phi0 :=
  continuous_iff_continuousAt.2 fun c => (hasDerivAt_Phi0 c).continuousAt

lemma continuous_hf : Continuous hf := by
  unfold hf; exact continuous_const.mul (continuous_Phi0.comp (continuous_id.max continuous_const))

lemma hasDerivAt_hf_pos {c : ℝ} (hc : 0 < c) : HasDerivAt hf (2 * phi c) c := by
  have h1 : HasDerivAt (fun c => 2 * Phi0 c) (2 * phi c) c := (hasDerivAt_Phi0 c).const_mul 2
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hc] with y hy
  simp [hf, max_eq_left hy.le]

lemma hasDerivAt_hf_neg {c : ℝ} (hc : c < 0) : HasDerivAt hf 0 c := by
  refine (hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hc] with y hy
  simp [hf, max_eq_right hy.le, Phi0]

lemma hasDerivAt_zf {u t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun t => zf u t x) (dzf u t x) t := by
  have hs : 0 < 1 - t := by linarith
  have hst : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : 0 < √(1 - t) := Real.sqrt_pos.mpr hs
  have h1 : HasDerivAt (fun t => √t * x - u) (1 / (2 * √t) * x) t :=
    ((Real.hasDerivAt_sqrt ht0.ne').mul_const x).sub_const u
  have h2 : HasDerivAt (fun t => √(1 - t)) (-1 / (2 * √(1 - t))) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).sqrt hs.ne'
  have h3 : HasDerivAt (fun t => zf u t x) _ t := h1.div h2 hss.ne'
  refine h3.congr_deriv ?_
  have e1 : √t ^ 2 = t := Real.sq_sqrt ht0.le
  have e2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt hs.le
  unfold dzf
  field_simp
  rw [e2]
  linear_combination (1 - t) * x * e1

lemma continuousOn_zf (u x : ℝ) : ContinuousOn (fun t => zf u t x) (Ioo 0 1) := fun _ ht =>
  (hasDerivAt_zf (x := x) (u := u) ht.1 ht.2).continuousAt.continuousWithinAt

lemma zf_eq_zero_sub {u x : ℝ} (hu : u ≠ 0) :
    {t : ℝ | 0 < t ∧ t < 1 ∧ zf u t x = 0} ⊆ {(u / x) ^ 2} := by
  rintro t ⟨ht0, ht1, h⟩
  have hst : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : 0 < √(1 - t) := Real.sqrt_pos.mpr (by linarith)
  rw [zf, div_eq_zero_iff, or_iff_left hss.ne'] at h
  have hx : x ≠ 0 := by rintro rfl; exact hu (by linarith)
  have : √t = u / x := by field_simp; linarith
  rw [Set.mem_singleton_iff, ← this, Real.sq_sqrt ht0.le]

lemma measurable_Df (u : ℝ) : Measurable (fun q : ℝ × ℝ => Df u q.1 q.2) := by
  have hs1 : Measurable (fun q : ℝ × ℝ => √q.1) := Real.continuous_sqrt.measurable.comp measurable_fst
  have hs2 : Measurable (fun q : ℝ × ℝ => √(1 - q.1)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_fst)
  have hz : Measurable (fun q : ℝ × ℝ => zf u q.1 q.2) :=
    ((hs1.mul measurable_snd).sub_const u).div hs2
  have hd : Measurable (fun q : ℝ × ℝ => dzf u q.1 q.2) :=
    (measurable_snd.sub (hs1.const_mul u)).div
      ((hs1.const_mul 2).mul ((measurable_const.sub measurable_fst).mul hs2))
  have hp : Measurable phi := continuous_phi.measurable
  unfold Df
  exact Measurable.ite (measurableSet_lt measurable_const hz)
    ((measurable_const.mul (hp.comp hz)).mul hd) measurable_const

lemma measurable_Df' (u : ℝ) : Measurable (fun q : ℝ × ℝ => Df u q.2 q.1) := by
  have hs1 : Measurable (fun q : ℝ × ℝ => √q.2) := Real.continuous_sqrt.measurable.comp measurable_snd
  have hs2 : Measurable (fun q : ℝ × ℝ => √(1 - q.2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_snd)
  have hz : Measurable (fun q : ℝ × ℝ => zf u q.2 q.1) :=
    ((hs1.mul measurable_fst).sub_const u).div hs2
  have hd : Measurable (fun q : ℝ × ℝ => dzf u q.2 q.1) :=
    (measurable_fst.sub (hs1.const_mul u)).div
      ((hs1.const_mul 2).mul ((measurable_const.sub measurable_snd).mul hs2))
  have hp : Measurable phi := continuous_phi.measurable
  unfold Df
  exact Measurable.ite (measurableSet_lt measurable_const hz)
    ((measurable_const.mul (hp.comp hz)).mul hd) measurable_const

lemma continuousOn_dzf (u x : ℝ) : ContinuousOn (fun t => dzf u t x) (Ioo 0 1) := by
  unfold dzf
  have hc1 : Continuous fun t : ℝ => x - u * √t := continuous_const.sub
    (continuous_const.mul Real.continuous_sqrt)
  have hc2 : Continuous fun t : ℝ => 2 * √t * ((1 - t) * √(1 - t)) :=
    (continuous_const.mul Real.continuous_sqrt).mul ((continuous_const.sub continuous_id).mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  refine ContinuousOn.div hc1.continuousOn hc2.continuousOn fun t ht => ?_
  have h1 : 0 < √t := Real.sqrt_pos.mpr ht.1
  have h2 : 0 < √(1 - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
  have h3 : 0 < 1 - t := by linarith [ht.2]
  have : 0 < 2 * √t * ((1 - t) * √(1 - t)) := by positivity
  exact this.ne'

lemma Df_nonneg {u t x : ℝ} (hu : 0 ≤ u) (ht0 : 0 < t) (ht1 : t < 1) : 0 ≤ Df u t x := by
  unfold Df
  split_ifs with h
  · have hx := (zf_pos_iff ht0 ht1).1 h
    have hst : 0 < √t := Real.sqrt_pos.mpr ht0
    have hle : u * √t ≤ u / √t := by
      rw [le_div_iff₀ hst, mul_assoc, ← sq, Real.sq_sqrt ht0.le]
      nlinarith
    have h3 : 0 < 1 - t := by linarith
    have h2 : 0 < √(1 - t) := Real.sqrt_pos.mpr h3
    unfold dzf
    have : 0 ≤ x - u * √t := by linarith
    have := phi_pos (zf u t x)
    positivity
  · exact le_rfl

lemma intervalIntegrable_Df {u x a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < 1) :
    IntervalIntegrable (fun t => Df u t x) volume a b := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg : IntegrableOn (fun t => |2 * phi (zf u t x) * dzf u t x|) (Icc a b) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact ((continuous_const.mul continuous_phi).comp_continuousOn
      ((continuousOn_zf u x).mono hsub) |>.mul ((continuousOn_dzf u x).mono hsub)).abs
  refine hg.mono' ((measurable_Df u).comp (measurable_id.prodMk measurable_const)
    |>.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t _ => ?_)
  simp only [Real.norm_eq_abs]
  unfold Df
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- Pointwise fundamental theorem of calculus in `t`. -/
lemma integral_Df {u x a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ t in a..b, Df u t x = hf (zf u b x) - hf (zf u a x) := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine integral_eq_of_hasDerivAt_off_countable_of_le (fun t => hf (zf u t x))
    (fun t => Df u t x) hab (s := {(u / x) ^ 2}) (countable_singleton _)
    (continuous_hf.comp_continuousOn ((continuousOn_zf u x).mono hsub)) ?_ ?_
  · rintro t ⟨ht, hts⟩
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : t < 1 := by linarith [ht.2]
    have hz : zf u t x ≠ 0 := fun h => hts (zf_eq_zero_sub hu.ne' ⟨ht0, ht1, h⟩)
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have := (hasDerivAt_hf_neg hneg).comp t (hasDerivAt_zf (u := u) (x := x) ht0 ht1)
      refine (this : HasDerivAt (fun t => hf (zf u t x)) _ t).congr_deriv ?_
      simp [Df, not_lt.2 hneg.le]
    · have := (hasDerivAt_hf_pos hpos).comp t (hasDerivAt_zf (u := u) (x := x) ht0 ht1)
      refine (this : HasDerivAt (fun t => hf (zf u t x)) _ t).congr_deriv ?_
      simp [Df, hpos]
  · exact intervalIntegrable_Df hab ha hb

/-- Tonelli: integrating the pointwise FTC against `φ(x) dx`. -/
lemma lintegral_diff_eq {u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫⁻ x, ENNReal.ofReal (phi x * (hf (zf u b x) - hf (zf u a x))) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (lastHitDensity u t) := by
  have hF : ∀ x, ENNReal.ofReal (phi x * (hf (zf u b x) - hf (zf u a x))) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (phi x * Df u t x) := by
    intro x
    rw [← integral_Df (x := x) hu ha hab hb, intervalIntegral.integral_of_le hab,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal]
    · exact ((intervalIntegrable_Df (x := x) (u := u) hab ha hb).1).const_mul _
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
      exact mul_nonneg (phi_pos x).le (Df_nonneg hu.le (by linarith [ht.1]) (by linarith [ht.2]))
  simp_rw [hF]
  rw [lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact lintegral_phi_Df hu (by linarith [ht.1]) (by linarith [ht.2])
  · have h1 : Measurable (fun q : ℝ × ℝ => Df u q.2 q.1) :=
      measurable_Df' u
    have h2 : Measurable (fun q : ℝ × ℝ => phi q.1) := continuous_phi.measurable.comp measurable_fst
    have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (phi q.1 * Df u q.2 q.1)) :=
      ENNReal.measurable_ofReal.comp (h2.mul h1)
    exact hm.aemeasurable

lemma Phi0_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ Phi0 c :=
  intervalIntegral.integral_nonneg hc fun y _ => (phi_pos y).le

lemma hf_nonneg (c : ℝ) : 0 ≤ hf c := mul_nonneg zero_le_two (Phi0_nonneg (le_max_right _ _))

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by simp [phi_eq]

/-- `P(|N(0,1)| < c) = h(c)`. -/
lemma gauss_Ioo (c : ℝ) : gaussianReal 0 1 (Ioo (-c) c) = ENNReal.ofReal (hf c) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [Ioo_eq_empty (by linarith), measure_empty, hf, max_eq_right hc]
    simp [Phi0]
  · rw [gaussianReal_apply_eq_integral _ one_ne_zero, hf, max_eq_left hc.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := -c) (b := 0) (c := c) (f := gaussianPDFReal 0 1)
      (continuous_phi.intervalIntegrable _ _) (continuous_phi.intervalIntegrable _ _)
    have h2 : ∫ x in -c..0, gaussianPDFReal 0 1 x = Phi0 c := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun x => phi x)
      simp only [phi_neg, neg_zero] at this
      rw [Phi0, this]; rfl
    rw [← h1, h2]
    simp only [Phi0, phi]
    ring

lemma gauss_scale {v : ℝ} (hv : 0 < v) {S : Set ℝ} (hS : MeasurableSet S) :
    gaussianReal 0 v.toNNReal S = gaussianReal 0 1 ((fun x => √v * x) ⁻¹' S) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
  have h2 : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [h, mul_zero]; congr 1; ext; simp [Real.sq_sqrt hv.le, hv.le]
  rw [h2, Measure.map_apply (measurable_const_mul _) hS]

lemma preimage_Ioo_scale {r y u : ℝ} (hr : 0 < r) :
    (fun x => r * x) ⁻¹' Ioo (u - y) (y - u) = Ioo (-((y - u) / r)) ((y - u) / r) := by
  ext w
  simp only [mem_preimage, mem_Ioo]
  have e : -((y - u) / r) = (u - y) / r := by ring
  rw [e, div_lt_iff₀ hr, lt_div_iff₀ hr, mul_comm w r]

/-- The Gaussian integral of the reflection premise, in standardized form. -/
lemma lintegral_link {u t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∫⁻ y, gaussianReal 0 (1 - t).toNNReal (Ioo (u - y) (y - u)) ∂(gaussianReal 0 t.toNNReal) =
      ∫⁻ x, ENNReal.ofReal (phi x * hf (zf u t x)) := by
  have hs : 0 < 1 - t := by linarith
  have hss : 0 < √(1 - t) := Real.sqrt_pos.mpr hs
  have hst : 0 < √t := Real.sqrt_pos.mpr ht0
  have e1 : ∀ y, gaussianReal 0 (1 - t).toNNReal (Ioo (u - y) (y - u)) =
      ENNReal.ofReal (hf ((y - u) / √(1 - t))) := fun y => by
    rw [gauss_scale hs measurableSet_Ioo, preimage_Ioo_scale hss, gauss_Ioo]
  simp_rw [e1]
  have hm : Measurable fun y => ENNReal.ofReal (hf ((y - u) / √(1 - t))) :=
    ENNReal.measurable_ofReal.comp (continuous_hf.comp
      ((continuous_id.sub continuous_const).div_const _)).measurable
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√t)
  have h2 : gaussianReal 0 t.toNNReal = (gaussianReal 0 1).map (fun x => √t * x) := by
    rw [h, mul_zero]; congr 1; ext; simp [Real.sq_sqrt ht0.le, ht0.le]
  have hm2 : Measurable fun a => ENNReal.ofReal (hf ((√t * a - u) / √(1 - t))) :=
    hm.comp (measurable_const_mul _)
  rw [h2, lintegral_map hm (measurable_const_mul _),
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm2]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ x)]
  rfl

end BML

namespace Imported

/-- **Reflection principle at a fixed time** (classical; e.g. Mörters–Peres, *Brownian Motion*,
Thm. 2.21 together with the simple Markov property, Thm. 2.5; Karatzas–Shreve, §2.6.A).
For a standard Brownian motion `B`, `0 < t < T` and `u ∈ ℝ`:
`P(B_s > u for all s ∈ (t, T]) = ∫ P(|N(0, T − t)| < y − u) N(0,t)(dy)`.
This is the simple Markov property at time `t` (the post-`t` process `W = B(t + ·) − B(t)` is a
standard Brownian motion independent of `B_t`; Mathlib: `IsPreBrownianReal.indepFun_shift`)
combined with the reflection principle `P(min_{[0,r]} W > −x) = P(|W_r| < x)` for `x > 0`
(and `= 0` for `x ≤ 0`). -/
def ReflectionMarkov : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ t T u : ℝ, 0 < t → t < T →
      P {ω | ∀ s : ℝ, t < s → s ≤ T → u < B s.toNNReal ω} =
        ∫⁻ y, gaussianReal 0 (T - t).toNNReal (Ioo (u - y) (y - u)) ∂(gaussianReal 0 t.toNNReal)

end Imported

open BML

/-! ## Lemma `prop-bm-last-hit` -/

/-- `τ_u(T)`: the first `t ∈ [0,T]` such that `f(s) > u` for every `s ∈ (t,T]`. The set always
contains `T`, so the paper's clause "`τ_u = 0` if no such time exists" is never needed. -/
def lastHit (f : ℝ → ℝ) (u T : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ t ≤ T ∧ ∀ s, t < s → s ≤ T → u < f s}

lemma lastHit_le_iff {f : ℝ → ℝ} {u T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    lastHit f u T ≤ t ↔ ∀ s, t < s → s ≤ T → u < f s := by
  have hne : ({t | 0 ≤ t ∧ t ≤ T ∧ ∀ s, t < s → s ≤ T → u < f s} : Set ℝ).Nonempty :=
    ⟨T, ht0.trans htT, le_rfl, fun _ h1 h2 => absurd h2 (not_le.2 h1)⟩
  have hbdd : BddBelow ({t | 0 ≤ t ∧ t ≤ T ∧ ∀ s, t < s → s ≤ T → u < f s} : Set ℝ) :=
    ⟨0, fun t ht => ht.1⟩
  constructor
  · intro h s hs hsT
    obtain ⟨t', ht', hlt⟩ := (csInf_lt_iff hbdd hne).1 (lt_of_le_of_lt h hs)
    exact ht'.2.2 s hlt hsT
  · intro h
    exact csInf_le hbdd ⟨ht0, htT, h⟩

lemma lastHit_nonneg (f : ℝ → ℝ) (u : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ lastHit f u T :=
  le_csInf ⟨T, hT, le_rfl, fun _ h1 h2 => absurd h2 (not_le.2 h1)⟩ fun _ ht => ht.1

lemma continuousOn_lastHitDensity (u : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (lastHitDensity u) (Icc a b) := by
  unfold lastHitDensity
  refine ContinuousOn.div ?_ ?_ fun t ht => ?_
  · refine ContinuousOn.rexp (ContinuousOn.div continuousOn_const
      (continuousOn_const.mul continuousOn_id) fun t ht => ?_)
    have : 0 < t := by linarith [ht.1]
    have : 0 < 2 * t := by positivity
    exact this.ne'
  · exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))
  · have h1 : 0 < t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have : 0 < 2 * π * √(t * (1 - t)) := by
      have := Real.sqrt_pos.mpr (mul_pos h1 h2); positivity
    exact this.ne'

/-- **Lemma `prop-bm-last-hit`** (corrected constant; `u > 0`). For a standard Brownian motion
`B` and `τ_u = lastHit B u 1`, the law of `τ_u` on `(0,1)` has density
`e^{−u²/2t} / (2π √(t(1−t)))`, in the CDF form
`P(τ_u ≤ b) = P(τ_u ≤ a) + ∫_a^b e^{−u²/2t}/(2π√(t(1−t))) dt` for `0 < a ≤ b < 1`. -/
theorem bm_last_hit (hR : Imported.ReflectionMarkov) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    {u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    P {ω | lastHit (fun s => B s.toNNReal ω) u 1 ≤ b} =
      P {ω | lastHit (fun s => B s.toNNReal ω) u 1 ≤ a} +
        ENNReal.ofReal (∫ t in a..b, lastHitDensity u t) := by
  have hE : ∀ t, 0 < t → t < 1 → P {ω | lastHit (fun s => B s.toNNReal ω) u 1 ≤ t} =
      ∫⁻ x, ENNReal.ofReal (phi x * hf (zf u t x)) := by
    intro t ht0 ht1
    have hset : {ω | lastHit (fun s => B s.toNNReal ω) u 1 ≤ t} =
        {ω | ∀ s : ℝ, t < s → s ≤ 1 → u < B s.toNNReal ω} := by
      ext ω; exact lastHit_le_iff ht0.le ht1.le
    rw [hset, hR P B hB t 1 u ht0 ht1, lintegral_link ht0 ht1]
  rw [hE b (by linarith) hb, hE a ha (by linarith)]
  have hdiff : ∀ x, 0 ≤ hf (zf u b x) - hf (zf u a x) := fun x => by
    rw [← integral_Df hu ha hab hb]
    exact intervalIntegral.integral_nonneg hab fun t ht =>
      Df_nonneg hu.le (by linarith [ht.1]) (by linarith [ht.2])
  have hpt : ∀ x, ENNReal.ofReal (phi x * hf (zf u b x)) =
      ENNReal.ofReal (phi x * hf (zf u a x)) +
        ENNReal.ofReal (phi x * (hf (zf u b x) - hf (zf u a x))) := fun x => by
    rw [← ENNReal.ofReal_add (mul_nonneg (phi_pos x).le (hf_nonneg _))
      (mul_nonneg (phi_pos x).le (hdiff x))]
    congr 1; ring
  have hmeas : Measurable fun x => ENNReal.ofReal (phi x * hf (zf u a x)) := by
    refine ENNReal.measurable_ofReal.comp (continuous_phi.mul (continuous_hf.comp ?_)).measurable
    unfold zf; fun_prop
  simp_rw [hpt]
  rw [lintegral_add_left hmeas, lintegral_diff_eq hu ha hab hb,
    intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuousOn_lastHitDensity u ha hb).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    have h1 : 0 < t := by linarith [ht.1]
    unfold lastHitDensity
    positivity

end FK2
end GMS
