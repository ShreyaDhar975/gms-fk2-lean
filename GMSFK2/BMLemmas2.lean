import GMSFK2.BMLemmas

/-!
# Gwynne–Sun, FK planar maps II (arXiv 1505.03375), §3.4.1: Brownian-motion lemmas, part 2

## Done: Lemma `prop-Z-last-hit` (`Z_last_hit`)
Setting. `Z = (U,V) = Zlimit B p 1` is GMS's correlated Brownian motion of `eqn-bm-cov`, with
`0 < p < 1/2`. `τ_u` is the first `t ∈ [0,1]` such that `U(s) > u` for all `s ∈ (t,1]`
(`lastHit`). The constants are:
* `σ = √((1−p)/2)` (`sigU`);
* `a₁ = p/(1−p)` (`aOne`);
* `s = √((1−2p)/(2(1−p)))` (`sV`).

Statement. For `u > 0`, `0 < a ≤ b < 1` and Borel `I`,
`P(τ_u ∈ (a,b], V(τ_u) ∈ I) = ∫_{(a,b]} f_{u/σ}(t) N(a₁u, s²t)(I) dt`,
where `f_c(t) = e^{−c²/2t}/(2π√(t(1−t)))` is the density of `prop-bm-last-hit`.

Paper's form. Expanding the Gaussian density gives
`a₀ t^{−1}(1−t)^{−1/2} exp(−(a₂u² + a₃(v−a₁u)²)/t)`, with `a₀ = (2π)^{−3/2}/s`, `a₂ = 1/(2σ²)` and
`a₃ = 1/(2s²)`. So the constants are explicit. `a₀` includes the factor `1/2` that corrects
`prop-bm-last-hit`.

Route. This is the paper's route.
1. `U = σW` and `V = a₁U + sW'`, with `W ⊥ W'` (`Imported.CorrBMDecomp`).
2. `τ_u(U) = τ_{u/σ}(W)` (`lastHit_congr_scale`).
3. `U(τ_u) = u` at an interior last-hit time, by continuity (`lastHit_val`).
4. The last-hit functional on `C([0,1])` is Borel (`measurable_lastHitC`). Hence `τ ⊥ W'`.
5. `W'(τ) | τ ∼ N(0,τ)` (`Imported.IndepTimeEval`).
6. The law of `τ` on `(a,b]` has density `f` (from `bm_last_hit`, via `Measure.ext_of_Ioc`).
7. Affine image of a Gaussian (`gauss_affine`).

Deviations.
* `T = 1`, where the paper has general `T`. General `T` follows by Brownian scaling, which is not
  formalized here.
* `u > 0`, as in `bm_last_hit`.
* The paper's range `(t,v) ∈ (0,1) × ℝ` should read `(0,T) × ℝ`.

Premises: `Imported.ReflectionMarkov` (from `BMLemmas`), `Imported.CorrBMDecomp`,
`Imported.IndepTimeEval`. These are classical and stated with citations below. Axioms: standard
only.

## Done: Lemma `prop-bm-point-asymp` (`bm_point_asymp`)
Statement. For `C > 1` there are `c, δ₀ > 0` such that for all `δ ∈ (0,δ₀)` and
`z ∈ [1/C,C]²`, `P(F_δ^z) ≥ c δ^{μ+1}`. Here `F_δ^z = Edelta B p δ ∩ {‖Z(1) − z‖ ≤ δ^{1/2}}`,
the norm is the sup norm, and `μ = coneMu p`. This is the paper's statement with explicit
quantifiers.

Route. This is the paper's route.
1. Brownian scaling `Z'(t) = √2 Z(t/2)` (`Zlimit_Bhalf`, proved from `IsBrownianReal.smul`).
   It transfers GMS's time-1 estimates to `[0,1/2]`:
   * `bm_cone_asymp_asymp` gives `P(E_δ) ≍ δ^μ` (premise `Shimura43`);
   * `bm_cone_asymp_G` gives `P(E_δ ∩ G(C)) ≥ c P(E_δ)` (premise `Shimura2`).
   Together these give `P(Ẽ_δ) ≳ δ^μ`, where `Ẽ_δ` is the event that `U,V ≥ −δ^{1/2}` on
   `[0,1/2]` and `Z(1/2) ∈ [1/C'',C'']²`.
2. The factor `δ` for `[1/2,1]` comes from the new premise `Imported.ZMarkovHeatKernel`. It
   combines the simple Markov property at time `1/2` with the strict positivity of the Dirichlet
   heat kernel of the quadrant on compacts.

Premises: `Shimura43`, `Shimura2`, `ZMarkovHeatKernel`. Axioms: standard only.

## Not done
`prop-last-unconditioned`, `prop-bm-last-cond`, `prop-bm-uniform`. These need:
* the strong Markov property of `Z` at the hitting time `σ_b`, applied to path functionals;
* `Z_last_hit` for general `T` (Brownian scaling) and for windows `[T−ε₁², T)`;
* a wedge exit estimate;
* for the last two lemmas, the Markov property and regular conditional laws of the
  quadrant-conditioned process `Ẑ`.

Two notes on the statements, for whoever continues:
* With the convention used here, `lastHit = T` when `U(T) ≤ u`. In the paper's convention this
  is `τ = 0`. So the window in `E_{u,v}^{ε₁,ε₂}(T)` must be `[T−ε₁², T)`.
* In `prop-last-unconditioned`, `H_b^ζ(T)` should read `H_u^ζ(T)` (infimum over `[0,τ_u]`).
  This is how its proof and `prop-bm-last-cond` use it.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace GMS
namespace FK2

/-- Continuous real paths on `[0,1]` (Borel σ-algebra of the uniform topology). -/
abbrev PathR := C(Set.Icc (0 : ℝ) 1, ℝ)

/-! ## Deterministic facts about `lastHit` -/

lemma lastHit_le_one (f : ℝ → ℝ) (u : ℝ) : lastHit f u 1 ≤ 1 :=
  (lastHit_le_iff zero_le_one le_rfl).2 fun _ h1 h2 => absurd h2 (not_le.2 h1)

lemma lastHit_congr_scale {f g : ℝ → ℝ} {σ u : ℝ} (hσ : 0 < σ)
    (h : ∀ s, 0 < s → s ≤ 1 → f s = σ * g s) : lastHit f u 1 = lastHit g (u / σ) 1 := by
  unfold lastHit
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun ht0 => and_congr_right fun _ => forall_congr' fun s =>
    imp_congr_right fun hts => imp_congr_right fun hs1 => ?_
  rw [h s (by linarith) hs1, div_lt_iff₀ hσ, mul_comm]

/-- At a last-hit time in `(0,1)`, a continuous path is at the level. -/
lemma lastHit_val {g : ℝ → ℝ} (hg : Continuous g) {u : ℝ} (h0 : 0 < lastHit g u 1)
    (h1 : lastHit g u 1 < 1) : g (lastHit g u 1) = u := by
  set τ := lastHit g u 1 with hτ
  have hright : ∀ s, τ < s → s ≤ 1 → u < g s := (lastHit_le_iff h0.le h1.le).1 le_rfl
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hg) τ hlt
    set t' := max (τ - ε / 2) 0
    have ht'0 : 0 ≤ t' := le_max_right _ _
    have ht'τ : t' < τ := max_lt (by linarith) h0
    have : τ ≤ t' := by
      refine (lastHit_le_iff ht'0 (by linarith)).2 fun s hs hs1 => ?_
      rcases le_or_gt s τ with hsτ | hsτ
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_left (τ - ε / 2) 0]
      · exact hright s hsτ hs1
    linarith
  · have hlim : Tendsto g (𝓝[>] τ) (𝓝 (g τ)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with s hs
    exact (hright s hs.1 hs.2.le).le

/-- `f ↦ τ_c(f)` on `C([0,1])`. -/
def lastHitC (c : ℝ) (f : PathR) : ℝ := lastHit (fun s => f (Set.projIcc 0 1 zero_le_one s)) c 1

lemma measurable_lastHitC (c : ℝ) : Measurable (lastHitC c) := by
  refine measurable_of_Iic fun x => ?_
  rcases lt_or_ge x 0 with hx | hx
  · convert MeasurableSet.empty
    ext f
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hx (lastHit_nonneg _ _ zero_le_one)
  rcases le_or_gt 1 x with hx1 | hx1
  · convert MeasurableSet.univ
    ext f
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (lastHit_le_one _ _).trans hx1
  -- `0 ≤ x < 1`: a countable intersection of open sets
  set K : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun n => {r | x + 1 / ((n : ℝ) + 1) ≤ (r : ℝ)}
  have hK : ∀ n, IsCompact (K n) := fun n =>
    (isClosed_le continuous_const continuous_subtype_val).isCompact
  have hset : lastHitC c ⁻¹' Iic x = ⋂ n, {f : PathR | MapsTo f (K n) (Ioi c)} := by
    ext f
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq, lastHitC]
    rw [lastHit_le_iff hx hx1.le]
    constructor
    · intro h n r hr
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hr2 : x + 1 / ((n : ℝ) + 1) ≤ (r : ℝ) := hr
      have hr' : x < (r : ℝ) := by linarith
      have := h r hr' r.2.2
      rwa [Set.projIcc_val] at this
    · intro h s hs hs1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
      refine h n ?_
      show x + 1 / ((n : ℝ) + 1) ≤ ((Set.projIcc 0 1 zero_le_one s : Set.Icc (0 : ℝ) 1) : ℝ)
      rw [Set.projIcc_of_mem _ ⟨by linarith, hs1⟩]
      simp only
      linarith
  rw [hset]
  exact MeasurableSet.iInter fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (hK n) isOpen_Ioi).measurableSet

lemma lastHit_congr {f g : ℝ → ℝ} {u : ℝ} (h : ∀ s, 0 < s → s ≤ 1 → f s = g s) :
    lastHit f u 1 = lastHit g u 1 := by
  have := lastHit_congr_scale (f := f) (g := g) (u := u) one_pos (fun s h1 h2 => by
    rw [one_mul]; exact h s h1 h2)
  rwa [div_one] at this

/-! ## Lemma `prop-Z-last-hit` -/

/-- `σ = √((1−p)/2)`, the standard deviation of `U(1)`. -/
def sigU (p : ℝ) : ℝ := √((1 - p) / 2)
/-- `a₁ = Cov(U,V)/Var U = p/(1−p)`. -/
def aOne (p : ℝ) : ℝ := p / (1 - p)
/-- `s = √Var(V(1) − a₁U(1)) = √((1−2p)/(2(1−p)))`. -/
def sV (p : ℝ) : ℝ := √((1 - 2 * p) / (2 * (1 - p)))

namespace Imported

/-- **Cholesky decomposition of the correlated Brownian motion** (classical Gaussian linear
algebra; e.g. Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*, §3.4 / Problem 2.6.?,
or any treatment of `d`-dimensional Brownian motion with covariance matrix `Σ`): for the
correlated Brownian motion `Z = (U,V) = Zlimit B p 1` of `eqn-bm-cov` on `[0,1]`
(`Var U(t) = Var V(t) = (1−p)t/2`, `Cov = pt/2`), there are two independent standard Brownian
motions `W, W'` with `U = σ W` and `V = a₁ U + s W'` on `[0,1]` a.s., where `σ = sigU p`,
`a₁ = aOne p`, `s = sV p`; moreover `W` has a measurable continuous version `Wp` with values in
`C([0,1])` which is independent of the process `W'`. (Concretely `σW(t) = (B₁(t) + B₀(αt))/2` and
`sW'(t) = V(t) − a₁U(t)`; independence holds since the two are jointly Gaussian and
uncorrelated.) -/
def CorrBMDecomp : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (B i) P) →
    iIndepFun (fun i ω => fun t => B i t ω) P → ∀ p : unitInterval, 0 < (p : ℝ) →
    (p : ℝ) < 1 / 2 → ∃ (W W' : ℝ≥0 → Ω → ℝ) (Wp : Ω → PathR),
      IsBrownianReal W P ∧ IsBrownianReal W' P ∧ Measurable Wp ∧
      IndepFun Wp (fun ω t => W' t ω) P ∧
      ∀ᵐ ω ∂P, ∀ r : Set.Icc (0 : ℝ) 1, Wp ω r = W (r : ℝ).toNNReal ω ∧
        (Zlimit B p 1 ω (incl01 r)).1 = sigU p * W (r : ℝ).toNNReal ω ∧
        (Zlimit B p 1 ω (incl01 r)).2 =
          aOne p * (Zlimit B p 1 ω (incl01 r)).1 + sV p * W' (r : ℝ).toNNReal ω

/-- **Brownian motion at an independent random time** (Fubini's theorem for a jointly measurable
continuous version of the path; e.g. Kallenberg, *Foundations of Modern Probability*, Lemma 3.11
(disintegration), with the continuous modification of Brownian motion): if `W'` is a standard
Brownian motion and `τ ≥ 0` is a random time independent of the process `W'`, then
`P(τ ∈ A, W'(τ) ∈ I) = ∫_A P(N(0,t) ∈ I) P_τ(dt)`. -/
def IndepTimeEval : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W' : ℝ≥0 → Ω → ℝ), IsBrownianReal W' P → ∀ τ : Ω → ℝ, Measurable τ → (∀ ω, 0 ≤ τ ω) →
    IndepFun τ (fun ω t => W' t ω) P → ∀ A I : Set ℝ, MeasurableSet A → MeasurableSet I →
      P {ω | τ ω ∈ A ∧ W' (τ ω).toNNReal ω ∈ I} =
        ∫⁻ t in A, gaussianReal 0 t.toNNReal I ∂(P.map τ)

end Imported

open BML

lemma gauss_affine {t m s : ℝ} (ht : 0 ≤ t) {I : Set ℝ} (hI : MeasurableSet I) :
    gaussianReal 0 t.toNNReal {w | m + s * w ∈ I} = gaussianReal m (s ^ 2 * t).toNNReal I := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := t.toNNReal) s
  have hmap : (gaussianReal 0 t.toNNReal).map (fun w => m + s * w) =
      gaussianReal m (s ^ 2 * t).toNNReal := by
    rw [show (fun w => m + s * w) = (fun w => m + w) ∘ (fun w => s * w) from rfl,
      ← Measure.map_map (measurable_const_add m) (measurable_const_mul s), h1,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [ht, mul_nonneg (sq_nonneg s) ht]
  rw [← hmap, Measure.map_apply (by fun_prop) hI]
  rfl

lemma measurable_lastHitDensity (u : ℝ) : Measurable (lastHitDensity u) := by
  unfold lastHitDensity
  refine Measurable.div ?_ ?_
  · exact Real.measurable_exp.comp (measurable_const.div (measurable_const.mul measurable_id))
  · exact measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_id.mul (measurable_const.sub measurable_id)))

/-- **Lemma `prop-Z-last-hit`** (`T = 1`, `u > 0`; corrected constant). Let `Z = (U,V)` be the
correlated Brownian motion of `eqn-bm-cov` (`Zlimit B p 1`) and `τ_u` the last time in `[0,1]` at
which `U` crosses `u`. For `0 < a ≤ b < 1` and Borel `I`,
`P(τ_u ∈ (a,b], V(τ_u) ∈ I) = ∫_{(a,b]} f_{u/σ}(t) · N(a₁u, s²t)(I) dt`,
with `f_c(t) = e^{−c²/2t}/(2π√(t(1−t)))`. Expanding the Gaussian density gives the paper's
joint density `a₀ t^{−1}(1−t)^{−1/2} exp(−(a₂u² + a₃(v−a₁u)²)/t)` with `a₀ = (2π)^{−3/2}/s`,
`a₂ = 1/(2σ²)`, `a₃ = 1/(2s²)`. -/
theorem Z_last_hit (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
    (hE : Imported.IndepTimeEval) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Fin 4 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    {I : Set ℝ} (hI : MeasurableSet I) :
    let τU : Ω → ℝ := fun ω => lastHit (fun s => (Zlimit B p 1 ω (incl01 (at01 s))).1) u 1
    P {ω | τU ω ∈ Ioc a b ∧ (Zlimit B p 1 ω (incl01 (at01 (τU ω)))).2 ∈ I} =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (lastHitDensity (u / sigU p) t) *
        gaussianReal (aOne p * u) (sV p ^ 2 * t).toNNReal I := by
  intro τU
  obtain ⟨W, W', Wp, hW, hW', hWp, hindW, hrep⟩ := hD P B hB hind p hp0 hp
  have hσ : 0 < sigU p := Real.sqrt_pos.mpr (by linarith)
  set c := u / sigU p with hc
  have hc0 : 0 < c := div_pos hu hσ
  set τp : Ω → ℝ := fun ω => lastHitC c (Wp ω)
  set τW : Ω → ℝ := fun ω => lastHit (fun s => W s.toNNReal ω) c 1
  have hτpm : Measurable τp := (measurable_lastHitC c).comp hWp
  set I' : Set ℝ := {w | aOne p * u + sV p * w ∈ I}
  have hI' : MeasurableSet I' := (by fun_prop : Measurable fun w => aOne p * u + sV p * w) hI
  -- the good event
  have hgood : ∀ᵐ ω ∂P, (∀ r : Set.Icc (0 : ℝ) 1, Wp ω r = W (r : ℝ).toNNReal ω ∧
        (Zlimit B p 1 ω (incl01 r)).1 = sigU p * W (r : ℝ).toNNReal ω ∧
        (Zlimit B p 1 ω (incl01 r)).2 =
          aOne p * (Zlimit B p 1 ω (incl01 r)).1 + sV p * W' (r : ℝ).toNNReal ω) ∧
      Continuous (fun t => W t ω) := by
    filter_upwards [hrep, hW.cont] with ω h1 h2 using ⟨h1, h2⟩
  have hat : ∀ s, 0 < s → s ≤ 1 → ((at01 s : Set.Icc (0 : ℝ) 1) : ℝ) = s := fun s h0 h1 => by
    simp [at01, Set.projIcc_of_mem _ ⟨h0.le, h1⟩]
  have hτeq : ∀ᵐ ω ∂P, τU ω = τp ω ∧ τW ω = τp ω := by
    filter_upwards [hgood] with ω ⟨hω, _⟩
    have e1 : τU ω = τW ω := by
      refine lastHit_congr_scale hσ fun s h0 h1 => ?_
      rw [(hω (at01 s)).2.1, hat s h0 h1]
    have e2 : τW ω = τp ω := by
      refine lastHit_congr fun s h0 h1 => ?_
      have := (hω (Set.projIcc 0 1 zero_le_one s)).1
      rw [this, Set.projIcc_of_mem _ ⟨h0.le, h1⟩]
    exact ⟨e1.trans e2, e2⟩
  -- Step 1: the event, in terms of `τp` and `W'`
  have hev : {ω | τU ω ∈ Ioc a b ∧ (Zlimit B p 1 ω (incl01 (at01 (τU ω)))).2 ∈ I} =ᵐ[P]
      {ω | τp ω ∈ Ioc a b ∧ W' (τp ω).toNNReal ω ∈ I'} := by
    filter_upwards [hgood, hτeq] with ω ⟨hω, hcont⟩ ⟨e1, e2⟩
    show (τU ω ∈ Ioc a b ∧ _) ↔ (τp ω ∈ Ioc a b ∧ _)
    rw [e1]
    refine and_congr_right fun hmem => ?_
    have h0 : 0 < τp ω := lt_of_lt_of_le ha hmem.1.le |>.trans_le' le_rfl
    have h0' : 0 < τp ω := lt_trans ha hmem.1
    have h1 : τp ω < 1 := lt_of_le_of_lt hmem.2 hb
    have hgc : Continuous fun s : ℝ => W s.toNNReal ω := hcont.comp continuous_real_toNNReal
    have hval : W (τp ω).toNNReal ω = c := by
      have := lastHit_val hgc (u := c) (by rw [show lastHit _ c 1 = τW ω from rfl, e2]; exact h0')
        (by rw [show lastHit _ c 1 = τW ω from rfl, e2]; exact h1)
      rwa [show lastHit _ c 1 = τW ω from rfl, e2] at this
    obtain ⟨_, hU, hV⟩ := hω (at01 (τp ω))
    rw [hat _ h0' h1.le] at hU hV
    rw [hV, hU, hval, hc, mul_div_cancel₀ _ hσ.ne']
    rfl
  rw [measure_congr hev]
  -- Step 2: the independent-time premise
  have hindτ : IndepFun τp (fun ω t => W' t ω) P := hindW.comp (measurable_lastHitC c) measurable_id
  rw [hE P W' hW' τp hτpm (fun ω => lastHit_nonneg _ _ zero_le_one) hindτ _ _ measurableSet_Ioc hI']
  -- Step 3: the law of `τp` on `(a,b]` has density `f_c` (from `bm_last_hit`)
  have hcdf : ∀ y, 0 < y → y < 1 → P {ω | τp ω ≤ y} = P {ω | τW ω ≤ y} := fun y _ _ => by
    refine measure_congr ?_
    filter_upwards [hτeq] with ω ⟨_, e2⟩
    simp only [e2]
  have hint : ∀ x y, 0 < x → x ≤ y → y < 1 → IntegrableOn (lastHitDensity c) (Ioc x y) :=
    fun x y hx hxy hy =>
      ((continuousOn_lastHitDensity c hx hy).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : ∀ x, 0 < x → 0 ≤ lastHitDensity c x := fun x hx => by
    unfold lastHitDensity; positivity
  have hIoc : ∀ x y, 0 < x → x ≤ y → y < 1 →
      (P.map τp) (Ioc x y) = ∫⁻ t in Ioc x y, ENNReal.ofReal (lastHitDensity c t) := by
    intro x y hx hxy hy
    rw [Measure.map_apply hτpm measurableSet_Ioc]
    have hsplit : {ω | τp ω ≤ y} = {ω | τp ω ≤ x} ∪ τp ⁻¹' Ioc x y := by
      ext ω; simp only [Set.mem_union, Set.mem_setOf_eq, mem_preimage, mem_Ioc]
      constructor
      · intro h; by_cases h' : τp ω ≤ x
        · exact Or.inl h'
        · exact Or.inr ⟨not_le.1 h', h⟩
      · rintro (h | h)
        · linarith
        · exact h.2
    have hdisj : Disjoint {ω | τp ω ≤ x} (τp ⁻¹' Ioc x y) :=
      Set.disjoint_left.2 fun ω h1 h2 => absurd h1 (not_le.2 h2.1)
    have hm := measure_union (μ := P) hdisj (hτpm measurableSet_Ioc)
    rw [← hsplit, hcdf y (by linarith) hy, hcdf x hx (by linarith),
      bm_last_hit hR P W hW hc0 hx hxy hy] at hm
    have hfin : P {ω | τW ω ≤ x} ≠ ∞ := measure_ne_top _ _
    have := (ENNReal.add_right_inj hfin).1 hm
    rw [← this, intervalIntegral.integral_of_le hxy,
      ofReal_integral_eq_lintegral_ofReal (hint x y hx hxy hy)
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hnn t (hx.trans ht.1)))]
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (lastHitDensity c t)
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (measurable_lastHitDensity c)
  have hrestr : (P.map τp).restrict (Ioc a b) = (volume.withDensity F).restrict (Ioc a b) := by
    have : IsFiniteMeasure (P.map τp) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((volume.withDensity F).restrict (Ioc a b)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, withDensity_apply _
        measurableSet_Ioc, ← hIoc a b ha hab hb]
      exact measure_lt_top _ _
    refine Measure.ext_of_Ioc _ _ fun x y _ => ?_
    rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      Set.Ioc_inter_Ioc, withDensity_apply _ measurableSet_Ioc]
    rcases le_or_gt (x ⊔ a) (y ⊓ b) with hle | hlt
    · exact hIoc _ _ (lt_of_lt_of_le ha le_sup_right) hle (lt_of_le_of_lt inf_le_right hb)
    · rw [Set.Ioc_eq_empty (not_lt.2 hlt.le), measure_empty, Measure.restrict_empty,
        lintegral_zero_measure]
  rw [show (∫⁻ t in Ioc a b, gaussianReal 0 t.toNNReal I' ∂(P.map τp)) =
      ∫⁻ t, gaussianReal 0 t.toNNReal I' ∂((volume.withDensity F).restrict (Ioc a b)) by
    rw [hrestr], restrict_withDensity measurableSet_Ioc,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hFm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [Pi.mul_apply, F]
  rw [gauss_affine (ha.trans ht.1).le hI]

/-! ## Lemma `prop-bm-point-asymp` -/

/-- `t ↦ t/2` on `[−1,1]`. -/
def halfT (t : Set.Icc (-1 : ℝ) 1) : Set.Icc (-1 : ℝ) 1 :=
  ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The rescaled Brownian motions `B'ᵢ(t) = √2 Bᵢ(t/2)`. -/
def Bhalf {Ω : Type} (B : Fin 4 → ℝ≥0 → Ω → ℝ) : Fin 4 → ℝ≥0 → Ω → ℝ :=
  fun i t ω => (√((1 / 2 : ℝ≥0) : ℝ))⁻¹ * B i ((1 / 2 : ℝ≥0) * t) ω

lemma sqrt_half_inv : (√((1 / 2 : ℝ≥0) : ℝ))⁻¹ = √2 := by
  rw [← Real.sqrt_inv]; norm_num

lemma half_toNNReal {x : ℝ} (hx : 0 ≤ x) : (1 / 2 : ℝ≥0) * x.toNNReal = (x / 2).toNNReal := by
  ext
  have : 0 ≤ x / 2 := by positivity
  simp [hx, this]; ring

/-- **Brownian scaling** for GMS's limit: a.s., `Z'(t) = √2 Z(t/2)` for `t ∈ [0,1]`, where `Z'` is
built from `Bhalf B`. -/
lemma Zlimit_Bhalf {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : Fin 4 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (p : unitInterval) :
    ∀ᵐ ω ∂P, ∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) →
      Zlimit (Bhalf B) p 1 ω t = √2 • Zlimit B p 1 ω (halfT t) := by
  have hB' : ∀ i, IsBrownianReal (Bhalf B i) P := fun i => (hB i).smul (by norm_num)
  filter_upwards [Sheffield.Proved.BM.ae_bmRaw_continuous P B hB (Sheffield.alpha p) 1,
    Sheffield.Proved.BM.ae_bmRaw_continuous P (Bhalf B) hB' (Sheffield.alpha p) 1] with ω h1 h2 t ht
  simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Sheffield.Proved.BM.bmLimitPath_eq_bmRaw _ _ _ ω h2,
    Sheffield.Proved.BM.bmLimitPath_eq_bmRaw _ _ _ ω h1]
  have hα : 0 ≤ Sheffield.alpha p := le_max_right _ _
  have hht : 0 ≤ ((halfT t : Set.Icc (-1 : ℝ) 1) : ℝ) := by
    show 0 ≤ (t : ℝ) / 2; linarith
  simp only [Sheffield.Proved.BM.bmRaw, if_pos ht, if_pos hht, Bhalf, sqrt_half_inv,
    half_toNNReal (mul_nonneg hα ht), half_toNNReal ht]
  have e : ((halfT t : Set.Icc (-1 : ℝ) 1) : ℝ) = (t : ℝ) / 2 := rfl
  rw [e, mul_div_assoc]
  simp only [Lmap, Prod.smul_mk, smul_eq_mul]
  ext <;> ring

/-- The correlated Brownian motion restricted to `[0,1]`. -/
def Zp {Ω : Type} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (p : unitInterval) (ω : Ω) : PathU :=
  (Zlimit B p 1 ω).comp incl01

/-- The box `[1/C, C]²`. -/
def boxC (C : ℝ) : Set (ℝ × ℝ) := Icc (1 / C) C ×ˢ Icc (1 / C) C

namespace Imported

/-- **Markov property at time `1/2` + positivity of the Dirichlet heat kernel of the quadrant**
(classical: the simple Markov property of Brownian motion, e.g. Mörters–Peres Thm 2.5, and the
strict positivity and continuity of the transition density `p^D_t(w,y)` of Brownian motion killed
on exiting a domain `D`, e.g. Chung–Zhao, *From Brownian Motion to Schrödinger's Equation*,
Thm 2.4, or Port–Stone, *Brownian Motion and Classical Potential Theory*, Ch. 2). For the
correlated Brownian motion `Z` of `eqn-bm-cov`, `D = (0,∞)²`, and `C > 1`: there are `c, r₀ > 0`
such that for every Borel event `A` of `Z|_{[0,1/2]}` on which `Z(1/2) ∈ [1/C,C]²`, every
`z ∈ [1/C,C]²` and `r ∈ (0,r₀]`,
`P(A, Z([1/2,1]) ⊂ [0,∞)², ‖Z(1) − z‖ ≤ r) ≥ c r² P(A)`.
(Indeed the conditional probability given `Z|_{[0,1/2]}` is `∫_{B(z,r)} p^D_{1/2}(Z(1/2),y) dy`,
and `p^D_{1/2}` is bounded below on the compact set `[1/C,C]² × [1/(2C),2C]²`.) -/
def ZMarkovHeatKernel : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (B i) P) →
    iIndepFun (fun i ω => fun t => B i t ω) P → ∀ p : unitInterval, 0 < (p : ℝ) →
    (p : ℝ) < 1 / 2 → ∀ C : ℝ, 1 < C → ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧
      ∀ A : Set PathU, MeasurableSet A → A ⊆ {f | f (at01 (1 / 2)) ∈ boxC C} →
      ∀ z ∈ boxC C, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        c * r ^ 2 * (P {ω | stopAt (1 / 2) (Zp B p ω) ∈ A}).toReal ≤
          (P {ω | stopAt (1 / 2) (Zp B p ω) ∈ A ∧
            (∀ t : Set.Icc (0 : ℝ) 1, 1 / 2 ≤ (t : ℝ) →
              0 ≤ (Zp B p ω t).1 ∧ 0 ≤ (Zp B p ω t).2) ∧
            ‖Zp B p ω (at01 1) - z‖ ≤ r}).toReal

end Imported

lemma incl01_at01 {t : Set.Icc (-1 : ℝ) 1} (ht : 0 ≤ (t : ℝ)) : incl01 (at01 t) = t := by
  apply Subtype.ext
  show ((at01 t : Set.Icc (0 : ℝ) 1) : ℝ) = t
  simp [at01, Set.projIcc_of_mem _ ⟨ht, t.2.2⟩]

lemma at01_val {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ((at01 s : Set.Icc (0 : ℝ) 1) : ℝ) = s := by
  simp [at01, Set.projIcc_of_mem _ ⟨h0, h1⟩]

lemma box_coord {x y C' C'' : ℝ} (hC' : 0 < C') (hC'' : √2 * C' ≤ C'') (hy : y = √2 * x)
    (h1 : 1 / C' ≤ y) (h2 : y ≤ C') : 1 / C'' ≤ x ∧ x ≤ C'' := by
  have hs : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 < √2 := by linarith
  have hx : x = y / √2 := by rw [hy]; field_simp
  have hCC : 0 < √2 * C' := by positivity
  constructor
  · rw [hx, le_div_iff₀ hs0]
    have : 1 / C'' ≤ 1 / (√2 * C') := one_div_le_one_div_of_le hCC hC''
    have e : 1 / (√2 * C') * √2 = 1 / C' := by field_simp
    nlinarith
  · rw [hx, div_le_iff₀ hs0]
    nlinarith

lemma stopAt_half_apply {Ω : Type} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (p : unitInterval) (ω : Ω)
    (r : Set.Icc (0 : ℝ) 1) :
    stopAt (1 / 2) (Zp B p ω) r = Zlimit B p 1 ω (incl01 (at01 (min (r : ℝ) (1 / 2)))) := rfl

/-- **Lemma `prop-bm-point-asymp`.** Fix `C > 1`. There are `c, δ₀ > 0` such that for every
`δ ∈ (0,δ₀)` and every `z ∈ [1/C,C]²`, the event `F_δ^z` (`U,V ≥ −δ^{1/2}` on `[0,1]` and
`‖Z(1) − z‖ ≤ δ^{1/2}`) has `P(F_δ^z) ≥ c δ^{μ+1}`. -/
theorem bm_point_asymp (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (hM : Imported.ZMarkovHeatKernel) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Fin 4 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 1 < C) :
    ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ z ∈ boxC C,
      c * δ ^ (coneMu p + 1) ≤
        (P (Edelta B p δ ∩ {ω | ‖Zlimit B p 1 ω one11 - z‖ ≤ √δ})).toReal := by
  -- the rescaled motions
  have hB' : ∀ i, IsBrownianReal (Bhalf B i) P := fun i => (hB i).smul (by norm_num)
  have hind' : iIndepFun (fun i ω => fun t => Bhalf B i t ω) P :=
    hind.comp (fun _ f t => (√((1 / 2 : ℝ≥0) : ℝ))⁻¹ * f ((1 / 2 : ℝ≥0) * t))
      (fun _ => measurable_scalePath _ _)
  obtain ⟨C₀, hC₀, hG⟩ := bm_cone_asymp_G Shi2 (Bhalf B) hB' hind' p hp 1 (Or.inl rfl)
  set C' := max C₀ 2
  obtain ⟨c', hc', δ₁, hδ₁, hG'⟩ := hG C' (le_max_left _ _)
  simp only [if_true] at hG'
  obtain ⟨c₁, c₂, δ₂, hc₁, hc₂, hδ₂, hE⟩ := (bm_cone_asymp_asymp Shi (Bhalf B) hB' hind' p hp0 hp).1
  have hC'2 : 2 ≤ C' := le_max_right _ _
  set C'' := max C (√2 * C')
  have hs2 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hC'' : 1 < C'' := lt_of_lt_of_le hC (le_max_left _ _)
  obtain ⟨c, r₀, hc, hr₀, hMk⟩ := hM P B hB hind p hp0 hp C'' hC''
  have hμ := coneMu_pos hp0
  refine ⟨c * c' * c₁, min (min δ₁ δ₂ / 2) (r₀ ^ 2), by positivity, by positivity,
    fun δ hδ hδ₀ z hz => ?_⟩
  have hδ12 : 2 * δ < min δ₁ δ₂ := by
    have := lt_of_lt_of_le hδ₀ (min_le_left _ _); linarith
  have hsδ : √δ ≤ r₀ := by
    rw [show r₀ = √(r₀ ^ 2) from (Real.sqrt_sq hr₀.le).symm]
    exact Real.sqrt_le_sqrt (lt_of_lt_of_le hδ₀ (min_le_right _ _)).le
  have hsδ0 : 0 < √δ := Real.sqrt_pos.mpr hδ
  -- the past event
  set A : Set PathU := {f | (∀ r, -√δ ≤ (f r).1 ∧ -√δ ≤ (f r).2) ∧ f (at01 (1 / 2)) ∈ boxC C''}
  have hAc : IsClosed A := by
    have h1 : IsClosed {f : PathU | ∀ r, -√δ ≤ (f r).1 ∧ -√δ ≤ (f r).2} := by
      rw [Set.setOf_forall]
      refine isClosed_iInter fun r => ?_
      have hr : Continuous fun f : PathU => f r := continuous_eval_const r
      exact (isClosed_le continuous_const hr.fst).inter (isClosed_le continuous_const hr.snd)
    have h2 : IsClosed {f : PathU | f (at01 (1 / 2)) ∈ boxC C''} :=
      IsClosed.preimage (continuous_eval_const (at01 (1 / 2)) : Continuous
        fun f : PathU => f (at01 (1 / 2))) (isClosed_Icc.prod isClosed_Icc)
    exact h1.inter h2
  have hAsub : A ⊆ {f | f (at01 (1 / 2)) ∈ boxC C''} := fun f hf => hf.2
  have hz' : z ∈ boxC C'' := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    have hle : 1 / C'' ≤ 1 / C := one_div_le_one_div_of_le (by linarith) (le_max_left _ _)
    exact ⟨⟨hle.trans h1, h2.trans (le_max_left _ _)⟩, hle.trans h3, h4.trans (le_max_left _ _)⟩
  have key := hMk A hAc.measurableSet hAsub z hz' (√δ) hsδ0 hsδ
  rw [Real.sq_sqrt hδ.le] at key
  -- `P(A) ≥ c' c₁ (2δ)^μ`, by scaling
  have hincl : Edelta (Bhalf B) p (2 * δ) ∩ GZ (Bhalf B) p C' ≤ᵐ[P]
      {ω | stopAt (1 / 2) (Zp B p ω) ∈ A} := by
    filter_upwards [Zlimit_Bhalf P B hB p] with ω hω hmem
    obtain ⟨hEd, hGZ⟩ := hmem
    have hs0 : 0 < √2 := by positivity
    -- the time `t' = 2 min(r, 1/2)`
    have hm0 : ∀ r : Set.Icc (0 : ℝ) 1, 0 ≤ min (r : ℝ) (1 / 2) := fun r =>
      le_min r.2.1 (by norm_num)
    have hm1 : ∀ r : Set.Icc (0 : ℝ) 1, min (r : ℝ) (1 / 2) ≤ 1 / 2 := fun r => min_le_right _ _
    let tp : Set.Icc (0 : ℝ) 1 → Set.Icc (-1 : ℝ) 1 := fun r =>
      ⟨2 * min (r : ℝ) (1 / 2), by linarith [hm0 r], by linarith [hm1 r]⟩
    have htp0 : ∀ r, 0 ≤ ((tp r : Set.Icc (-1 : ℝ) 1) : ℝ) := fun r => by
      show 0 ≤ 2 * min (r : ℝ) (1 / 2); linarith [hm0 r]
    have hst : ∀ r, stopAt (1 / 2) (Zp B p ω) r = Zlimit B p 1 ω (halfT (tp r)) := fun r => by
      rw [stopAt_half_apply]
      congr 1
      apply Subtype.ext
      show ((at01 (min (r : ℝ) (1 / 2)) : Set.Icc (0 : ℝ) 1) : ℝ) = 2 * min (r : ℝ) (1 / 2) / 2
      rw [at01_val (hm0 r) (by linarith [hm1 r])]; ring
    have hsq : √(2 * δ) = √2 * √δ := Real.sqrt_mul (by norm_num) δ
    refine ⟨fun r => ?_, ?_⟩
    · rw [hst]
      have hz := hω (tp r) (htp0 r)
      obtain ⟨e1, e2⟩ := hEd (tp r) (htp0 r)
      rw [hz, hsq] at e1 e2
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
      constructor
      · exact le_of_mul_le_mul_left (by linarith) hs0
      · exact le_of_mul_le_mul_left (by linarith) hs0
    · have hv : ((at01 (1 / 2) : Set.Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := at01_val (by norm_num)
        (by norm_num)
      have ht1 : tp (at01 (1 / 2)) = ⟨1, by norm_num, le_rfl⟩ := by
        apply Subtype.ext
        show 2 * min (((at01 (1 / 2)) : Set.Icc (0 : ℝ) 1) : ℝ) (1 / 2) = 1
        rw [hv]; norm_num
      rw [hst]
      have hz := hω (tp (at01 (1 / 2))) (htp0 _)
      obtain ⟨hGb, hG1, hG2⟩ := hGZ
      have hb := hGb (tp (at01 (1 / 2))) (htp0 _)
      rw [← ht1] at hG1 hG2
      have hC'0 : 0 < C' := by linarith
      have hy1 : (Zlimit (Bhalf B) p 1 ω (tp (at01 (1 / 2)))).1 ≤ C' := by
        have := one_div_pos.2 hC'0
        nlinarith [sq_nonneg (Zlimit (Bhalf B) p 1 ω (tp (at01 (1 / 2)))).2]
      have hy2 : (Zlimit (Bhalf B) p 1 ω (tp (at01 (1 / 2)))).2 ≤ C' := by
        have := one_div_pos.2 hC'0
        nlinarith [sq_nonneg (Zlimit (Bhalf B) p 1 ω (tp (at01 (1 / 2)))).1]
      rw [hz] at hG1 hG2 hy1 hy2
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hG1 hG2 hy1 hy2
      obtain ⟨a1, a2⟩ := box_coord hC'0 (le_max_right _ _) rfl hG1 hy1
      obtain ⟨b1, b2⟩ := box_coord hC'0 (le_max_right _ _) rfl hG2 hy2
      exact ⟨⟨a1, a2⟩, b1, b2⟩
  -- assembling
  have hPA : c' * (c₁ * (2 * δ) ^ coneMu p) ≤ (P {ω | stopAt (1 / 2) (Zp B p ω) ∈ A}).toReal := by
    have h1 := (hE (2 * δ) (by linarith) (lt_of_lt_of_le hδ12 (min_le_right _ _))).1
    have h2 := hG' (2 * δ) (by linarith) (lt_of_lt_of_le hδ12 (min_le_left _ _))
    have h3 := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hincl)
    nlinarith
  have hsub : {ω | stopAt (1 / 2) (Zp B p ω) ∈ A ∧
      (∀ t : Set.Icc (0 : ℝ) 1, 1 / 2 ≤ (t : ℝ) → 0 ≤ (Zp B p ω t).1 ∧ 0 ≤ (Zp B p ω t).2) ∧
      ‖Zp B p ω (at01 1) - z‖ ≤ √δ} ⊆ Edelta B p δ ∩ {ω | ‖Zlimit B p 1 ω one11 - z‖ ≤ √δ} := by
    rintro ω ⟨hA, hfut, hend⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases le_or_gt (t : ℝ) (1 / 2) with h | h
      · have := hA.1 (at01 t)
        rw [stopAt_half_apply, at01_val ht t.2.2, min_eq_left h, incl01_at01 ht] at this
        exact this
      · have := hfut (at01 t) (by rw [at01_val ht t.2.2]; linarith)
        have e : Zp B p ω (at01 t) = Zlimit B p 1 ω t := by
          show Zlimit B p 1 ω (incl01 (at01 t)) = _; rw [incl01_at01 ht]
        rw [e] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have e : Zp B p ω (at01 1) = Zlimit B p 1 ω one11 := by
        show Zlimit B p 1 ω (incl01 (at01 ((one11 : Set.Icc (-1 : ℝ) 1) : ℝ))) = _
        rw [incl01_at01 (by norm_num [one11])]
      rw [e] at hend
      exact hend
  have hF := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
  have hpow : δ ^ coneMu p ≤ (2 * δ) ^ coneMu p :=
    Real.rpow_le_rpow hδ.le (by linarith) hμ.le
  rw [Real.rpow_add_one hδ.ne']
  have hδμ : 0 ≤ δ ^ coneMu p := Real.rpow_nonneg hδ.le _
  have hPA0 : 0 ≤ (P {ω | stopAt (1 / 2) (Zp B p ω) ∈ A}).toReal := ENNReal.toReal_nonneg
  calc c * c' * c₁ * (δ ^ coneMu p * δ) ≤ c * δ * (c' * (c₁ * (2 * δ) ^ coneMu p)) := by
        have : c * c' * c₁ * (δ ^ coneMu p * δ) = c * δ * (c' * (c₁ * δ ^ coneMu p)) := by ring
        rw [this]
        have h0 : 0 ≤ c * δ := by positivity
        have : c' * (c₁ * δ ^ coneMu p) ≤ c' * (c₁ * (2 * δ) ^ coneMu p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hc₁.le) hc'.le
        exact mul_le_mul_of_nonneg_left this h0
    _ ≤ c * δ * (P {ω | stopAt (1 / 2) (Zp B p ω) ∈ A}).toReal :=
        mul_le_mul_of_nonneg_left hPA (by positivity)
    _ ≤ _ := key.trans hF

end FK2
end GMS
