import FV.BrownianBridge

/-!
# FV §2: the wedge kernel series — measurability, continuity, and the Chapman–Kolmogorov premise

Support file for `FV/BrownianIdent.lean` (Proposition `prop:bi-identification`, Lemma
`lem:bi-integrated`). Polar coordinates `(r, θ)` and area measure `r dr dθ` as in
`FV/BrownianEntrance.lean`.

* `fva2i_measurable_tsum`: a pointwise `tsum` of measurable real functions is measurable
  (no summability assumption).
* `fva2i_qpol_measurable`: the kernel series `fva_qpol` is jointly measurable in all arguments.
* `fva2i_besselI_continuousOn`, `fva2i_qpol_continuousOn`: continuity of the Bessel series on
  `(0,∞)` and of the kernel series in its spatial arguments `(r,θ,s,φ)` on `r, s > 0`
  (Weierstrass M-test with the bounds of `FV/BrownianEntrance.lean`).
* `FV.Imported.WedgeKernelCK`: the single premise — strict positivity of the series on `W × W`
  and Chapman–Kolmogorov in the polar area measure.
* Consequences: bridge densities are positive and of mass one (`fva2i_br1_mass`,
  `fva2i_br2w_mass`), the excursion densities are integrable.
No `sorry`, no axioms.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace FV

/-! ### Measurability of series -/

/-- A pointwise `tsum` of measurable real functions is measurable. (In `ℝ`, summability is
absolute summability, a measurable condition; off it the `tsum` is `0`.) -/
lemma fva2i_measurable_tsum {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x => ∑' n, f n x) := by
  set S : Set α := ⋃ M : ℕ, ⋂ N : ℕ, {x | ∑ n ∈ Finset.range N, |f n x| ≤ M}
  have hS : MeasurableSet S := by
    refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun N => ?_
    exact measurableSet_le (Finset.measurable_fun_sum _ fun n _ => (hf n).abs) measurable_const
  have hsum : ∀ x, x ∈ S ↔ Summable (fun n => f n x) := by
    intro x
    rw [← summable_abs_iff]
    simp only [S, mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨M, hM⟩
      exact summable_of_sum_range_le (fun n => abs_nonneg _) hM
    · intro hs
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' n, |f n x|)
      exact ⟨M, fun N => (hs.sum_le_tsum _ (fun i _ => abs_nonneg _)).trans hM⟩
  have heq : (fun x => ∑' n, f n x) = fun x => ∑' n, S.indicator (f n) x := by
    funext x
    by_cases hx : x ∈ S
    · simp [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, tsum_zero]
      exact tsum_eq_zero_of_not_summable ((hsum x).not.1 hx)
  rw [heq]
  refine measurable_of_tendsto_metrizable
    (f := fun N x => ∑ n ∈ Finset.range N, S.indicator (f n) x)
    (fun N => Finset.measurable_fun_sum _ fun n _ => (hf n).indicator hS) ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx]
    exact ((hsum x).1 hx).hasSum.tendsto_sum_nat
  · simp only [indicator_of_notMem hx, Finset.sum_const_zero, tsum_zero]
    exact tendsto_const_nhds

@[fun_prop]
lemma fva2i_besselI_measurable {α : Type*} [MeasurableSpace α] (a : ℝ) {F : α → ℝ}
    (hF : Measurable F) : Measurable (fun x => fva_besselI a (F x)) := by
  unfold fva_besselI
  exact fva2i_measurable_tsum fun j => ((hF.div_const 2).pow_const _).div_const _

/-- The kernel series is jointly measurable in all five arguments `(t, r, θ, s, φ)`. -/
lemma fva2i_qpol_meas5 (ω : ℝ) :
    Measurable (fun v : ℝ × ℝ × ℝ × ℝ × ℝ => fva_qpol ω v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  unfold fva_qpol
  have h1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ × ℝ =>
      2 / (ω * v.1) * exp (-(v.2.1 ^ 2 + v.2.2.2.1 ^ 2) / (2 * v.1))) := by fun_prop
  have h2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ × ℝ => ∑' k : ℕ,
      fva_besselI ((k + 1) * fva_lam ω) (v.2.1 * v.2.2.2.1 / v.1) *
        sin ((k + 1) * fva_lam ω * v.2.2.1) * sin ((k + 1) * fva_lam ω * v.2.2.2.2)) := by
    refine fva2i_measurable_tsum fun k => ?_
    have hb := fva2i_besselI_measurable (α := ℝ × ℝ × ℝ × ℝ × ℝ) ((k + 1) * fva_lam ω)
      (F := fun v => v.2.1 * v.2.2.2.1 / v.1) (by fun_prop)
    have hs1 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ × ℝ => sin ((k + 1) * fva_lam ω * v.2.2.1)) := by
      fun_prop
    have hs2 : Measurable (fun v : ℝ × ℝ × ℝ × ℝ × ℝ =>
      sin ((k + 1) * fva_lam ω * v.2.2.2.2)) := by fun_prop
    exact (hb.mul hs1).mul hs2
  exact h1.mul h2

/-- The kernel series is jointly measurable in all of its arguments. -/
@[fun_prop]
lemma fva2i_qpol_measurable {α : Type*} [MeasurableSpace α] (ω : ℝ) {t r θ s φ : α → ℝ}
    (ht : Measurable t) (hr : Measurable r) (hθ : Measurable θ) (hs : Measurable s)
    (hφ : Measurable φ) :
    Measurable (fun x => fva_qpol ω (t x) (r x) (θ x) (s x) (φ x)) := by
  have h := (fva2i_qpol_meas5 ω).comp (ht.prodMk (hr.prodMk (hθ.prodMk (hs.prodMk hφ))))
  simp only [Function.comp_def] at h
  exact h

/-! ### Continuity -/

lemma fva2i_besselI_continuousOn (a : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (fva_besselI a) (Ioi 0) := by
  intro z0 hz0
  have key : ContinuousOn (fva_besselI a) (Ioo 0 (z0 + 1)) := by
    unfold fva_besselI
    refine continuousOn_tsum
      (u := fun j : ℕ => exp (z0 + 1) / 2 ^ a * (((z0 + 1) / 4) ^ j / (j.factorial : ℝ)))
      (fun j => ?_) ((Real.summable_pow_div_factorial _).mul_left _) (fun j z hz => ?_)
    · apply ContinuousOn.div_const
      exact ContinuousOn.rpow_const (continuousOn_id.div_const 2)
        (fun z hz => Or.inl (div_pos hz.1 two_pos).ne')
    · obtain ⟨h0, h1⟩ := fva2e_besselTerm_le a z ha (le_of_lt hz.1) j
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      refine h1.trans ?_
      have hz1 : z ≤ z0 + 1 := hz.2.le
      have hz4 : 0 ≤ z / 4 := by linarith [hz.1]
      gcongr
  exact (key.continuousAt (Ioo_mem_nhds hz0 (by linarith))).continuousWithinAt

/-- The open set `{r > 0, s > 0}` of spatial arguments `(r, θ, s, φ)`. -/
def fva2i_U : Set (ℝ × ℝ × ℝ × ℝ) := {v | 0 < v.1 ∧ 0 < v.2.2.1}

lemma fva2i_U_open : IsOpen fva2i_U := by
  have h1 : IsOpen {v : ℝ × ℝ × ℝ × ℝ | 0 < v.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {v : ℝ × ℝ × ℝ × ℝ | 0 < v.2.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact h1.inter h2

/-- The kernel series is continuous in its spatial arguments on `r, s > 0` (fixed `t > 0`). -/
theorem fva2i_qpol_continuousOn (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (t : ℝ) (ht : 0 < t) :
    ContinuousOn (fun v : ℝ × ℝ × ℝ × ℝ => fva_qpol ω t v.1 v.2.1 v.2.2.1 v.2.2.2) fva2i_U := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  intro v0 hv0
  set Z := v0.1 * v0.2.2.1 + 1
  set V : Set (ℝ × ℝ × ℝ × ℝ) := fva2i_U ∩ {v | v.1 * v.2.2.1 < Z}
  have hVo : IsOpen V := fva2i_U_open.inter (isOpen_lt (by fun_prop) continuous_const)
  have hv0V : v0 ∈ V := ⟨hv0, by simp [Z]⟩
  have key : ContinuousOn (fun v : ℝ × ℝ × ℝ × ℝ => fva_qpol ω t v.1 v.2.1 v.2.2.1 v.2.2.2) V := by
    unfold fva_qpol
    have hc1 : Continuous (fun v : ℝ × ℝ × ℝ × ℝ =>
        2 / (ω * t) * exp (-(v.1 ^ 2 + v.2.2.1 ^ 2) / (2 * t))) := by fun_prop
    refine ContinuousOn.mul hc1.continuousOn ?_
    refine continuousOn_tsum (u := fun k : ℕ => exp (Z / t + Z / t / 4) * (1 / 2) ^ k)
      (fun k => ?_) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (fun k v hv => ?_)
    · have hb : ContinuousOn (fun v : ℝ × ℝ × ℝ × ℝ =>
          fva_besselI ((k + 1) * fva_lam ω) (v.1 * v.2.2.1 / t)) V := by
        refine (fva2i_besselI_continuousOn _ (by positivity)).comp
          (Continuous.continuousOn (by fun_prop)) (fun v hv => ?_)
        have h1 : 0 < v.1 := hv.1.1
        have h2 : 0 < v.2.2.1 := hv.1.2
        show 0 < v.1 * v.2.2.1 / t
        positivity
      have hs1 : Continuous (fun v : ℝ × ℝ × ℝ × ℝ => sin ((k + 1) * fva_lam ω * v.2.1)) := by
        fun_prop
      have hs2 : Continuous (fun v : ℝ × ℝ × ℝ × ℝ => sin ((k + 1) * fva_lam ω * v.2.2.2)) := by
        fun_prop
      exact (hb.mul hs1.continuousOn).mul hs2.continuousOn
    · have h1 : 0 < v.1 := hv.1.1
      have h2 : 0 < v.2.2.1 := hv.1.2
      have hz : 0 ≤ v.1 * v.2.2.1 / t := by positivity
      rw [Real.norm_eq_abs]
      refine (fva2e_kterm_le _ _ _ _ hL1.le hz k).trans ?_
      have hle : v.1 * v.2.2.1 / t ≤ Z / t := div_le_div_of_nonneg_right hv.2.le ht.le
      gcongr
  exact (key.continuousAt (hVo.mem_nhds hv0V)).continuousWithinAt

/-- Sequential/filter form of `fva2i_qpol_continuousOn`. -/
lemma fva2i_qpol_tendsto (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (t : ℝ) (ht : 0 < t)
    {α : Type*} {G : Filter α} {r θ s φ : α → ℝ} {r₀ θ₀ s₀ φ₀ : ℝ} (hr₀ : 0 < r₀) (hs₀ : 0 < s₀)
    (hr : Tendsto r G (𝓝 r₀)) (hθ : Tendsto θ G (𝓝 θ₀)) (hs : Tendsto s G (𝓝 s₀))
    (hφ : Tendsto φ G (𝓝 φ₀)) :
    Tendsto (fun a => fva_qpol ω t (r a) (θ a) (s a) (φ a)) G
      (𝓝 (fva_qpol ω t r₀ θ₀ s₀ φ₀)) := by
  have hc := (fva2i_qpol_continuousOn ω hω1 hω2 t ht).continuousAt
    (x := (r₀, θ₀, s₀, φ₀)) (fva2i_U_open.mem_nhds ⟨hr₀, hs₀⟩)
  exact hc.tendsto.comp (f := fun a => (r a, θ a, s a, φ a))
    (hr.prodMk_nhds (hθ.prodMk_nhds (hs.prodMk_nhds hφ)))

/-! ### The premise -/

/-- The open wedge in polar coordinates. -/
abbrev fva2i_W (ω : ℝ) : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 ω

namespace Imported

/-- **The wedge kernel series is a (strictly positive) transition density: positivity and
Chapman–Kolmogorov.** For `π/2 < ω < π`, all `t > 0` and `x, y ∈ W` (polar coordinates
`(r,θ)`, `r > 0`, `0 < θ < ω`):
* `q_t(x,y) > 0`;
* `∫_W q_s(x,z) q_t(z,y) dz = q_{s+t}(x,y)` for `s, t > 0`, with `dz = r dr dθ`.

Classical: the series `fva_qpol` (eq. `eq:bi-kernel-series`) is the Dirichlet heat kernel of
`W` for the generator `Δ/2`, i.e. the transition density (w.r.t. planar Lebesgue measure,
`= r dr dθ` in polar coordinates) of planar Brownian motion killed on leaving `W`
(Carslaw–Jaeger, *Conduction of Heat in Solids*, 2nd ed., §14.10; Bañuelos–Smits, *Brownian
motion in cones*, PTRF 108 (1997), eq. (2.6)). Chapman–Kolmogorov is the Markov property of
killed Brownian motion; strict positivity holds because `W` is connected (strong maximum
principle). The (true) normalizations already derived from the series in
`FV/BrownianEntrance.lean` are consistent with this normalization of the measure. -/
def WedgeKernelCK : Prop :=
  ∀ ω : ℝ, π / 2 < ω → ω < π →
    (∀ t : ℝ, 0 < t → ∀ x y : ℝ × ℝ, x ∈ fva2i_W ω → y ∈ fva2i_W ω →
      0 < fva_qpol ω t x.1 x.2 y.1 y.2) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → ∀ x y : ℝ × ℝ, x ∈ fva2i_W ω → y ∈ fva2i_W ω →
      ∫ p, fva_qpol ω s x.1 x.2 p.1 p.2 * fva_qpol ω t p.1 p.2 y.1 y.2 * p.1 ∂(fva2e_polar ω) =
        fva_qpol ω (s + t) x.1 x.2 y.1 y.2)

end Imported

/-- Chapman–Kolmogorov integrand is integrable (its integral is `q > 0`). -/
lemma fva2i_ck_integrable (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : ℝ × ℝ) (hx : x ∈ fva2i_W ω)
    (hy : y ∈ fva2i_W ω) :
    Integrable (fun p : ℝ × ℝ => fva_qpol ω s x.1 x.2 p.1 p.2 * fva_qpol ω t p.1 p.2 y.1 y.2 * p.1)
      (fva2e_polar ω) := by
  obtain ⟨hpos, hck⟩ := hCK ω hω1 hω2
  refine Integrable.of_integral_ne_zero ?_
  rw [hck s t hs ht x y hx hy]
  exact (hpos (s + t) (by linarith) x y hx hy).ne'

/-! ### One interior time: the bridge with variable start/end times -/

/-- The one-time killed-bridge density of `B` started at `x` at time `a`, ending at `y` at time
`b`, observed at time `t`: `q_{t-a}(x,z) q_{b-t}(z,y) / q_{b-a}(x,y)`
(eq. `eq:bi-bridge-density`, time interval translated). -/
def fva2i_br1 (ω a b t : ℝ) (x y z : ℝ × ℝ) : ℝ :=
  fva_qpol ω (t - a) x.1 x.2 z.1 z.2 * fva_qpol ω (b - t) z.1 z.2 y.1 y.2 /
    fva_qpol ω (b - a) x.1 x.2 y.1 y.2

lemma fva2i_br1_measurable (ω t : ℝ) :
    Measurable (fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      fva2i_br1 ω q.1.2.1 q.1.2.2 t q.1.1.1 q.1.1.2 q.2 * q.2.1) := by
  unfold fva2i_br1
  fun_prop

/-- The one-time bridge density (area weight included) is a probability density on `W`. -/
theorem fva2i_br1_mass (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (a b t : ℝ) (hat : a < t) (htb : t < b) (x y : ℝ × ℝ) (hx : x ∈ fva2i_W ω)
    (hy : y ∈ fva2i_W ω) :
    (∀ᵐ p ∂(fva2e_polar ω), 0 ≤ fva2i_br1 ω a b t x y p * p.1) ∧
    Integrable (fun p => fva2i_br1 ω a b t x y p * p.1) (fva2e_polar ω) ∧
    ∫ p, fva2i_br1 ω a b t x y p * p.1 ∂(fva2e_polar ω) = 1 := by
  obtain ⟨hpos, hck⟩ := hCK ω hω1 hω2
  have hd := hpos (b - a) (by linarith) x y hx hy
  have he : ∀ p : ℝ × ℝ, fva2i_br1 ω a b t x y p * p.1 =
      (fva_qpol ω (t - a) x.1 x.2 p.1 p.2 * fva_qpol ω (b - t) p.1 p.2 y.1 y.2 * p.1) /
        fva_qpol ω (b - a) x.1 x.2 y.1 y.2 := fun p => by unfold fva2i_br1; ring
  simp_rw [he]
  refine ⟨(fva2e_polar_ae ω).mono fun p hp => ?_,
    (fva2i_ck_integrable hCK ω hω1 hω2 _ _ (by linarith) (by linarith) x y hx hy).div_const _, ?_⟩
  · have h1 := hpos (t - a) (by linarith) x p hx hp
    have h2 := hpos (b - t) (by linarith) p y hp hy
    have h3 : 0 < p.1 := hp.1
    positivity
  · rw [integral_div, hck _ _ (by linarith) (by linarith) x y hx hy,
      show t - a + (b - t) = b - a by ring, div_self hd.ne']

/-! ### Two interior times -/

/-- The two-time killed-bridge density with variable start/end times `a, b`, on `v = (z₂, z₁)`
(same ordering convention as `fva2b_bridge2w`), area weights `r₁ r₂` included:
`q_{t₁-a}(x,z₁) q_{t₂-t₁}(z₁,z₂) q_{b-t₂}(z₂,y) / q_{b-a}(x,y) · r₁ r₂`. -/
def fva2i_br2w (ω a b t₁ t₂ : ℝ) (x y : ℝ × ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  fva_qpol ω (t₁ - a) x.1 x.2 v.2.1 v.2.2 * fva_qpol ω (t₂ - t₁) v.2.1 v.2.2 v.1.1 v.1.2 *
    fva_qpol ω (b - t₂) v.1.1 v.1.2 y.1 y.2 / fva_qpol ω (b - a) x.1 x.2 y.1 y.2 *
    (v.2.1 * v.1.1)

lemma fva2i_br2w_measurable (ω t₁ t₂ : ℝ) :
    Measurable (fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      fva2i_br2w ω q.1.2.1 q.1.2.2 t₁ t₂ q.1.1.1 q.1.1.2 q.2) := by
  unfold fva2i_br2w
  fun_prop

/-- The two-time bridge density is a probability density on `W × W` (Fubini–Tonelli and two
applications of Chapman–Kolmogorov). -/
theorem fva2i_br2w_mass (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (a b t₁ t₂ : ℝ) (hat : a < t₁) (h12 : t₁ < t₂) (htb : t₂ < b) (x y : ℝ × ℝ)
    (hx : x ∈ fva2i_W ω) (hy : y ∈ fva2i_W ω) :
    (∀ᵐ v ∂(fva2b_polar2 ω), 0 ≤ fva2i_br2w ω a b t₁ t₂ x y v) ∧
    Integrable (fva2i_br2w ω a b t₁ t₂ x y) (fva2b_polar2 ω) ∧
    ∫ v, fva2i_br2w ω a b t₁ t₂ x y v ∂(fva2b_polar2 ω) = 1 := by
  obtain ⟨hpos, hck⟩ := hCK ω hω1 hω2
  have hd := hpos (b - a) (by linarith) x y hx hy
  set D := fva_qpol ω (b - a) x.1 x.2 y.1 y.2
  have hae := fva2e_polar_ae ω
  -- factorization over the inner variable `z₁ = v.2`
  have hfac : ∀ z₂ z₁ : ℝ × ℝ, fva2i_br2w ω a b t₁ t₂ x y (z₂, z₁) =
      (fva_qpol ω (t₁ - a) x.1 x.2 z₁.1 z₁.2 * fva_qpol ω (t₂ - t₁) z₁.1 z₁.2 z₂.1 z₂.2 * z₁.1) *
        (fva_qpol ω (b - t₂) z₂.1 z₂.2 y.1 y.2 * z₂.1 / D) := by
    intro z₂ z₁; unfold fva2i_br2w; ring
  have hinner : ∀ z₂ ∈ fva2i_W ω, ∫ z₁, fva2i_br2w ω a b t₁ t₂ x y (z₂, z₁) ∂(fva2e_polar ω) =
      fva_qpol ω (t₂ - a) x.1 x.2 z₂.1 z₂.2 * fva_qpol ω (b - t₂) z₂.1 z₂.2 y.1 y.2 * z₂.1 / D := by
    intro z₂ hz₂
    simp_rw [hfac z₂]
    rw [integral_mul_const, hck _ _ (by linarith) (by linarith) x z₂ hx hz₂,
      show t₁ - a + (t₂ - t₁) = t₂ - a by ring]
    ring
  have hinner_int : ∀ z₂ ∈ fva2i_W ω,
      Integrable (fun z₁ => fva2i_br2w ω a b t₁ t₂ x y (z₂, z₁)) (fva2e_polar ω) := by
    intro z₂ hz₂
    simp_rw [hfac z₂]
    exact (fva2i_ck_integrable hCK ω hω1 hω2 _ _ (by linarith) (by linarith) x z₂ hx hz₂).mul_const _
  have h0 : ∀ᵐ v ∂(fva2b_polar2 ω), 0 ≤ fva2i_br2w ω a b t₁ t₂ x y v := by
    filter_upwards [fva2b_polar2_ae ω] with v hv
    have h1 := hpos (t₁ - a) (by linarith) x v.2 hx hv.2
    have h2 := hpos (t₂ - t₁) (by linarith) v.2 v.1 hv.2 hv.1
    have h3 := hpos (b - t₂) (by linarith) v.1 y hv.1 hy
    have h4 : 0 < v.1.1 := hv.1.1
    have h5 : 0 < v.2.1 := hv.2.1
    unfold fva2i_br2w
    positivity
  have hm : AEStronglyMeasurable (fva2i_br2w ω a b t₁ t₂ x y) (fva2b_polar2 ω) := by
    have : Measurable (fun v : (ℝ × ℝ) × (ℝ × ℝ) => fva2i_br2w ω a b t₁ t₂ x y v) := by
      unfold fva2i_br2w; fun_prop
    exact this.aestronglyMeasurable
  have houter : ∀ᵐ z₂ ∂(fva2e_polar ω), ∫ z₁, fva2i_br2w ω a b t₁ t₂ x y (z₂, z₁) ∂(fva2e_polar ω)
      = fva_qpol ω (t₂ - a) x.1 x.2 z₂.1 z₂.2 * fva_qpol ω (b - t₂) z₂.1 z₂.2 y.1 y.2 * z₂.1 / D :=
    hae.mono fun z₂ hz => hinner z₂ hz
  have hint : Integrable (fva2i_br2w ω a b t₁ t₂ x y) (fva2b_polar2 ω) := by
    rw [integrable_prod_iff hm]
    refine ⟨hae.mono fun z₂ hz => hinner_int z₂ hz, ?_⟩
    refine ((fva2i_ck_integrable hCK ω hω1 hω2 (t₂ - a) (b - t₂) (by linarith) (by linarith)
      x y hx hy).div_const D).congr ?_
    filter_upwards [hae, Measure.ae_ae_of_ae_prod h0] with z₂ hz h0'
    rw [← hinner z₂ hz]
    refine integral_congr_ae (h0'.mono fun z₁ h => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg h]
  refine ⟨h0, hint, ?_⟩
  rw [integral_prod _ hint, integral_congr_ae houter, integral_div,
    hck _ _ (by linarith) (by linarith) x y hx hy, show t₂ - a + (b - t₂) = b - a by ring,
    div_self hd.ne']

end FV

