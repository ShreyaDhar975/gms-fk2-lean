import GMSFK2.Intro

/-!
# §4.1: probability of a time with no orders in a small interval

This file formalizes Lemma `prop-sum-reg-var`, Lemma `prop-interval-reg-var` and
Lemma `prop-P-interval-reg-var` of Gwynne–Sun (arXiv 1505.03375, tex l.1798–1887).

## Conventions
* `IsRegVar f α` is the paper's definition (§1.4): `f > 0` on `[1, ∞)` and
  `f(λt)/f(t) → λ^{−α}` for every `λ > 0`. Slow variation is `IsSlowlyVarying` (`Intro.lean`).
* **Precise reading of `(1 + o_{k/n}(1))`.** For every `ε > 0` there are `δ > 0` and `N` such that
  `|LHS / (ψ(n) ψ̃(k) (k/n)^{1−α}) − 1| ≤ ε` for all `n ≥ N` and all integers `1 ≤ k ≤ δ n`.
  The estimate is uniform in `k ≥ 1`; `k → ∞` is **not** needed, because `ψ̃(k)` is defined so that
  `ψ̃(k) k^{1−α}` is exactly the window sum `∑_{j=0}^{k} P(Y ≥ j+1)`.

## Results
* **`sum_reg_var`** (`prop-sum-reg-var`, the paper leaves the proof to the reader): if
  `g : (0,∞) → (0,∞)` is bounded, measurable and regularly varying with exponent `α ∈ (0,1)`, then
  `t ↦ ∫₀^{⌊t⌋} g` is regularly varying with exponent `−(1−α)`. The proof follows the paper's
  commented-out argument. `∫₀ᵗ g → ∞` is proved by a doubling argument (`tendsto_integral_atTop`),
  and Karamata's ratio limit `∫₀^{ct} g / ∫₀ᵗ g → c^{1−α}` (`RVBdd.ratio`) follows from a
  Cesàro-type lemma (`tendsto_integral_ratio_zero`). The paper's assumption that `g` is integrable
  is made explicit as `Measurable g`.
* **`interval_reg_var`** (`prop-interval-reg-var`). The paper's proof: the last-renewal
  decomposition `P(G_n^k) = ∑_{i=n−k}^{n} f(i) g(n−i+1)` (`GEv_prob`, using independence of
  `S_m` and `Y_m`); `f(i) = (1 + o(1)) f(n)` uniformly for `i ∈ [n−k, n]` (`unifNear_of_regVar`);
  and `prop-sum-reg-var` for the window sum. Here `ψ̃ = sumPsi (tailFn P Y) α` is explicit and
  depends only on the law of `Y₀`.
* **`P_interval_reg_var`** (`prop-P-interval-reg-var`). `IntEv n k` is the event, and
  `ψ₂ = psi2 p`, with `ψ₂(k) k^μ = ∑_{j=0}^{k} P(P > j)`. `ψ₀` is any function with
  `P(I > n) = ψ₀(n) n^{−μ}` for `n ≥ 1`, as provided by `I_reg_var_repr`.

## Imported premise
* **`Imported.UniformConvergenceSV`**: the Uniform Convergence Theorem for measurable slowly
  varying functions (Bingham–Goldie–Teugels, *Regular Variation*, Thm 1.2.1). Only
  `interval_reg_var` uses it, to get `f(i)/f(n) → 1` uniformly over `i ∈ [(1−δ)n, n]`; this is the
  step the paper writes as `f(i) = (1+o_{k/n}(1)) f(n)`. The renewal function `f` there need not be
  monotone. `P_interval_reg_var` does **not** need it: `P(I > i)` is nonincreasing, so the uniform
  estimate follows from the GMS ratio limits (`unifNear_of_antitone`).
  `P_interval_reg_var` carries over the GMS premises of `I_reg_var` / `P_reg_var`
  (`Shimura43`, `Shimura2`, `BMSupport`, `MeanderUniform`, `MinCDFCont`, `MeanderLimit`,
  `RenewalTauberian`).

## Deviations (minimal, with reasons)
* `prop-interval-reg-var`: the `Y_j` are taken **`ℕ`-valued with `Y_j ≥ 1`**. The paper says
  "non-negative random variables". Integer values are implicit, since the events `S_m ∈ [n−k,n]_ℤ`
  and the identity `{S_{M} = i} = {i = S_m} ∩ {Y_{m+1} ≥ n−i+1}` use them. `Y ≥ 1` is a WLOG
  normalization: zero increments do not change the renewal set `{S_m}`, and removing them rescales
  `P(Y ≥ t)`, `t ≥ 1`, by a constant. Both hold in the application (`P_m − P_{m−1} ≥ 1`). Also,
  `S_0 = 0` is allowed as a renewal time. This affects only `f(0)`, which never enters.
* `prop-P-interval-reg-var`: the paper deduces it from `prop-interval-reg-var` applied to the
  iid gaps `P_m − P_{m−1}`. Here the same argument (last renewal time in `[n−k, n]` and the Markov
  property) is run directly on the word. The last time `i` with `X(−i,−1)` free of orders makes
  `X(−j,−1)` order free for `j > i` iff `X(−j,−i−1)` is (`orders_shift`). This factorizes by
  independence and translation invariance (`IntEv_prob`). The identity is the paper's, with
  `f(i) = P(I > i)` and `g(j+1) = P(P > j)`, and the analytic part is shared (`RVBdd.window_core`).
  This avoids building the sequence `(P_m)` and its iid structure, which the paper takes for
  granted.

No `sorry`, no `axiom`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical NNReal ENNReal

noncomputable section

namespace GMS
namespace FK2

/-! ## Regular variation -/

/-- The paper's definition (§1.4): `f` is regularly varying of exponent `α` if `f > 0` on
`[1, ∞)` and `f(λt)/f(t) → λ^{−α}` as `t → ∞`, for every `λ > 0`. -/
def IsRegVar (f : ℝ → ℝ) (α : ℝ) : Prop :=
  (∀ t, 1 ≤ t → 0 < f t) ∧
    ∀ lam : ℝ, 0 < lam → Tendsto (fun t => f (lam * t) / f t) atTop (𝓝 (lam ^ (-α)))

/-! ### Integrals of bounded measurable functions -/

lemma iiOfBdd {g : ℝ → ℝ} {B : ℝ} (hg : Measurable g) (hB : ∀ x, 0 < x → |g x| ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := B) measure_Ioc_lt_top.ne
    hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]; exact hB x (lt_of_le_of_lt ha hx.1)

lemma integral_nonneg_of_pos {g : ℝ → ℝ} (hpos : ∀ x, 0 < x → 0 < g x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_nonneg measurableSet_Ioc fun x hx => (hpos x (by linarith [hx.1])).le

/-- A Cesàro-type lemma: if `|F| ≤ ε G` eventually for every `ε > 0` and `∫₀ᵗ G → ∞`, then
`∫₀ᵗ F / ∫₀ᵗ G → 0`. -/
lemma tendsto_integral_ratio_zero {F G : ℝ → ℝ}
    (hF : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable F volume a b)
    (hG : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable G volume a b)
    (hG0 : ∀ x, 0 < x → 0 < G x)
    (hGt : Tendsto (fun t => ∫ s in (0 : ℝ)..t, G s) atTop atTop)
    (hFG : ∀ ε > 0, ∀ᶠ s in atTop, |F s| ≤ ε * G s) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..t, F s) / ∫ s in (0 : ℝ)..t, G s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (hFG (η / 2) (by linarith))
  set s1 := max s0 0 with hs1
  have hs10 : 0 ≤ s1 := le_max_right _ _
  set K := |∫ s in (0 : ℝ)..s1, F s|
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hGt.eventually_ge_atTop (2 * (K + 1) / η))
  refine ⟨max T s1, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have hts : s1 ≤ t := le_trans (le_max_right _ _) ht
  have hGbig := hT t htT
  have hK0 : 0 ≤ K := abs_nonneg _
  have hpos : 0 < ∫ s in (0 : ℝ)..t, G s := lt_of_lt_of_le (by positivity) hGbig
  have h2 : 2 * (K + 1) ≤ (∫ s in (0 : ℝ)..t, G s) * η := (div_le_iff₀ hη).1 hGbig
  have hsplitF : ∫ s in (0 : ℝ)..t, F s = (∫ s in (0 : ℝ)..s1, F s) + ∫ s in s1..t, F s :=
    (intervalIntegral.integral_add_adjacent_intervals (hF 0 s1 le_rfl hs10)
      (hF s1 t hs10 hts)).symm
  have hsplitG : ∫ s in (0 : ℝ)..t, G s = (∫ s in (0 : ℝ)..s1, G s) + ∫ s in s1..t, G s :=
    (intervalIntegral.integral_add_adjacent_intervals (hG 0 s1 le_rfl hs10)
      (hG s1 t hs10 hts)).symm
  have hG1 : 0 ≤ ∫ s in (0 : ℝ)..s1, G s := integral_nonneg_of_pos hG0 le_rfl hs10
  have hbd : |∫ s in s1..t, F s| ≤ η / 2 * ∫ s in s1..t, G s := by
    refine (intervalIntegral.abs_integral_le_integral_abs hts).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hts (hF s1 t hs10 hts).abs
      ((hG s1 t hs10 hts).const_mul _) fun x hx => hs0 x ?_
    exact le_trans (le_max_left _ _) hx.1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, hsplitF]
  have := abs_add_le (∫ s in (0 : ℝ)..s1, F s) (∫ s in s1..t, F s)
  rw [hsplitG] at h2 ⊢
  nlinarith


lemma integral_mono_upper {g : ℝ → ℝ} {B : ℝ} (hg : Measurable g) (hB : ∀ x, 0 < x → |g x| ≤ B)
    (hpos : ∀ x, 0 < x → 0 < g x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in (0 : ℝ)..a, g s ≤ ∫ s in (0 : ℝ)..b, g s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (iiOfBdd hg hB le_rfl ha)
    (iiOfBdd hg hB ha hab)]
  linarith [integral_nonneg_of_pos hpos ha hab]

lemma abs_of_pos_le {g : ℝ → ℝ} {B : ℝ} (hpos : ∀ x, 0 < x → 0 < g x)
    (hB : ∀ x, 0 < x → g x ≤ B) : ∀ x, 0 < x → |g x| ≤ B := fun x hx => by
  rw [abs_of_pos (hpos x hx)]; exact hB x hx

/-- `∫₀ᵗ g → ∞` for a positive, bounded, measurable `g` with `g(2t)/g(t) → 2^{−α}`, `α < 1`. -/
lemma tendsto_integral_atTop {g : ℝ → ℝ} {α B : ℝ} (hα1 : α < 1) (hg : Measurable g)
    (hpos : ∀ t, 0 < t → 0 < g t) (hB : ∀ t, 0 < t → g t ≤ B)
    (hrv : Tendsto (fun t => g (2 * t) / g t) atTop (𝓝 (2 ^ (-α)))) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, g s) atTop atTop := by
  have hB' := abs_of_pos_le hpos hB
  have hhalf : (1 / 2 : ℝ) < 2 ^ (-α) := by
    have : (2 : ℝ) ^ (-1 : ℝ) < 2 ^ (-α) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  obtain ⟨s0, hs0⟩ := eventually_atTop.1 (hrv.eventually (lt_mem_nhds hhalf))
  set t0 := max s0 1 with ht0
  have ht01 : 1 ≤ t0 := le_max_right _ _
  have hdbl : ∀ t, t0 ≤ t → g t ≤ 2 * g (2 * t) := by
    intro t ht
    have h1 := hs0 t (le_trans (le_max_left _ _) ht)
    have hgt := hpos t (by linarith)
    rw [lt_div_iff₀ hgt] at h1
    linarith
  set D : ℝ → ℝ := fun t => ∫ s in t..2 * t, g s with hD
  have hg2 : Measurable fun x => 2 * g (2 * x) := (hg.comp (measurable_const_mul 2)).const_mul 2
  have hB2 : ∀ x, 0 < x → |2 * g (2 * x)| ≤ 2 * B := fun x hx => by
    rw [abs_mul, abs_two]; linarith [hB' (2 * x) (by linarith)]
  have hDstep : ∀ t, t0 ≤ t → D t ≤ D (2 * t) := by
    intro t ht
    have ht0' : 0 ≤ t := by linarith
    have e : D (2 * t) = ∫ x in t..2 * t, 2 * g (2 * x) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _
        two_ne_zero, smul_eq_mul]
      simp only [hD]
      field_simp
    rw [e]
    exact intervalIntegral.integral_mono_on (by linarith) (iiOfBdd hg hB' ht0' (by linarith))
      (iiOfBdd hg2 hB2 ht0' (by linarith)) fun x hx => hdbl x (le_trans ht hx.1)
  have hD0 : 0 < D t0 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (iiOfBdd hg hB' (by linarith) (by linarith))
      (fun x hx => hpos x (by linarith [hx.1])) (by linarith)
  have hind : ∀ J : ℕ, D t0 ≤ D (2 ^ J * t0) ∧
      (J : ℝ) * D t0 ≤ ∫ s in (0 : ℝ)..2 ^ J * t0, g s := by
    intro J
    induction J with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, le_refl, true_and]
      exact integral_nonneg_of_pos hpos le_rfl (by linarith)
    | succ J ih =>
      have hJ1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
      have hJ : t0 ≤ 2 ^ J * t0 := by nlinarith
      have e2 : (2 : ℝ) ^ (J + 1) * t0 = 2 * (2 ^ J * t0) := by ring
      refine ⟨?_, ?_⟩
      · rw [e2]; exact ih.1.trans (hDstep _ hJ)
      · have hJ0 : (0 : ℝ) ≤ 2 ^ J * t0 := by linarith
        rw [e2, ← intervalIntegral.integral_add_adjacent_intervals (b := 2 ^ J * t0)
          (iiOfBdd hg hB' le_rfl hJ0) (iiOfBdd hg hB' hJ0 (by linarith))]
        push_cast
        have : D t0 ≤ D (2 ^ J * t0) := ih.1
        simp only [hD] at this
        linarith [ih.2]
  rw [tendsto_atTop]
  intro M
  obtain ⟨J, hJ⟩ := exists_nat_ge (M / D t0)
  rw [div_le_iff₀ hD0] at hJ
  filter_upwards [eventually_ge_atTop (2 ^ J * t0)] with t ht
  have hJ0 : 0 ≤ (2 : ℝ) ^ J * t0 := by positivity
  linarith [(hind J).2, integral_mono_upper hg hB' hpos hJ0 ht]


/-- Hypotheses on `g` shared by the results below: measurable, positive and bounded on `(0,∞)`,
with `g(λt)/g(t) → λ^{−α}` for every `λ > 0`. -/
structure RVBdd (g : ℝ → ℝ) (α B : ℝ) : Prop where
  meas : Measurable g
  pos : ∀ t, 0 < t → 0 < g t
  bdd : ∀ t, 0 < t → g t ≤ B
  lim : ∀ lam : ℝ, 0 < lam → Tendsto (fun t => g (lam * t) / g t) atTop (𝓝 (lam ^ (-α)))

namespace RVBdd

variable {g : ℝ → ℝ} {α B : ℝ} (h : RVBdd g α B)
include h

lemma abs_le : ∀ x, 0 < x → |g x| ≤ B := abs_of_pos_le h.pos h.bdd

lemma ii {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
  iiOfBdd h.meas h.abs_le ha hab

lemma tendsto_atTop (hα1 : α < 1) : Tendsto (fun t => ∫ s in (0 : ℝ)..t, g s) atTop atTop :=
  tendsto_integral_atTop hα1 h.meas h.pos h.bdd (h.lim 2 two_pos)

lemma integral_pos {t : ℝ} (ht : 0 < t) : 0 < ∫ s in (0 : ℝ)..t, g s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (h.ii le_rfl ht.le)
    (fun x hx => h.pos x hx.1) ht

/-- Karamata: `∫₀^{ct} g / ∫₀ᵗ g → c^{1−α}`. -/
lemma ratio (hα1 : α < 1) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..c * t, g s) / ∫ s in (0 : ℝ)..t, g s) atTop
      (𝓝 (c ^ (1 - α))) := by
  have hcα : c ^ (1 - α) = c * c ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hc, Real.rpow_one]
  set F : ℝ → ℝ := fun s => c * g (c * s) - c ^ (1 - α) * g s with hFdef
  have hFm : Measurable F :=
    ((h.meas.comp (measurable_const_mul c)).const_mul c).sub (h.meas.const_mul _)
  have hFB : ∀ x, 0 < x → |F x| ≤ c * B + c ^ (1 - α) * B := by
    intro x hx
    have h1 := h.abs_le (c * x) (by positivity)
    have h2 := h.abs_le x hx
    have hc1 : 0 ≤ c ^ (1 - α) := by positivity
    calc |F x| ≤ |c * g (c * x)| + |c ^ (1 - α) * g x| := abs_sub _ _
      _ = c * |g (c * x)| + c ^ (1 - α) * |g x| := by
          rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hc1]
      _ ≤ c * B + c ^ (1 - α) * B := by gcongr
  have hFG : ∀ ε > 0, ∀ᶠ s in atTop, |F s| ≤ ε * g s := by
    intro ε hε
    have hl := h.lim c hc
    filter_upwards [hl.eventually (Metric.closedBall_mem_nhds _ (show 0 < ε / c by positivity)),
      eventually_gt_atTop 0] with s hs hs0
    rw [Real.dist_eq] at hs
    have hgs := h.pos s hs0
    have e : F s = c * g s * (g (c * s) / g s - c ^ (-α)) := by
      simp only [hFdef, hcα]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc c * g s * |g (c * s) / g s - c ^ (-α)| ≤ c * g s * (ε / c) := by gcongr
      _ = ε * g s := by field_simp
  have h0 := tendsto_integral_ratio_zero (F := F) (G := g)
    (fun a b ha hab => iiOfBdd hFm hFB ha hab) (fun a b ha hab => h.ii ha hab) h.pos
    (h.tendsto_atTop hα1) hFG
  have h1 := h0.const_add (c ^ (1 - α))
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hI := h.integral_pos ht
  have hcomp : ∫ s in (0 : ℝ)..t, g (c * s) = c⁻¹ * ∫ s in (0 : ℝ)..c * t, g s := by
    rw [intervalIntegral.integral_comp_mul_left _ hc.ne', mul_zero, smul_eq_mul]
  have hgc : IntervalIntegrable (fun s => c * g (c * s)) volume 0 t := by
    refine iiOfBdd ((h.meas.comp (measurable_const_mul c)).const_mul c) (B := c * B) ?_ le_rfl
      ht.le
    intro x hx
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (h.abs_le _ (by positivity)) hc.le
  have hIF : ∫ s in (0 : ℝ)..t, F s =
      (∫ s in (0 : ℝ)..c * t, g s) - c ^ (1 - α) * ∫ s in (0 : ℝ)..t, g s := by
    simp only [hFdef]
    rw [intervalIntegral.integral_sub hgc ((h.ii le_rfl ht.le).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcomp]
    field_simp
  rw [hIF]
  field_simp
  ring

/-- `∫₀^{r(x)} g / ∫₀ˣ g → 1` when `|r(x) − x| ≤ 1` and `r(x) ≥ 1` eventually. -/
lemma ratio_shift (hα1 : α < 1) {r : ℝ → ℝ} (hr : ∀ᶠ x in atTop, |r x - x| ≤ 1 ∧ 1 ≤ r x) :
    Tendsto (fun x => (∫ s in (0 : ℝ)..r x, g s) / ∫ s in (0 : ℝ)..x, g s) atTop (𝓝 1) := by
  have hgt := h.tendsto_atTop hα1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (h.abs_le 1 one_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := B)).div_atTop hgt)
  filter_upwards [hr, eventually_ge_atTop 1] with x ⟨hx1, hx2⟩ hx
  have hI := h.integral_pos (by linarith : (0 : ℝ) < x)
  have hd : (∫ s in (0 : ℝ)..r x, g s) - (∫ s in (0 : ℝ)..x, g s) = ∫ s in x..r x, g s :=
    intervalIntegral.integral_interval_sub_left (h.ii le_rfl (by linarith))
      (h.ii le_rfl (by linarith))
  have hb : ‖∫ s in x..r x, g s‖ ≤ B * |r x - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Real.norm_eq_abs]
    refine h.abs_le t ?_
    rcases le_total x (r x) with hxr | hxr
    · rw [Set.uIoc_of_le hxr] at ht; linarith [ht.1]
    · rw [Set.uIoc_of_ge hxr] at ht; linarith [ht.1]
  rw [Real.norm_eq_abs, div_sub_one hI.ne', hd, abs_div, abs_of_pos hI]
  rw [Real.norm_eq_abs] at hb
  gcongr
  nlinarith [abs_nonneg (r x - x)]

end RVBdd

lemma floor_shift : ∀ᶠ x : ℝ in atTop, |(⌊x⌋₊ : ℝ) - x| ≤ 1 ∧ 1 ≤ (⌊x⌋₊ : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  have h1 := Nat.floor_le (show 0 ≤ x by linarith)
  have h2 := Nat.lt_floor_add_one x
  refine ⟨?_, by exact_mod_cast Nat.one_le_floor_iff _ |>.2 hx⟩
  rw [abs_le]; constructor <;> linarith

/-- **Lemma `prop-sum-reg-var`.** Let `g : (0,∞) → (0,∞)` be bounded, measurable and regularly
varying with exponent `α ∈ (0,1)`. Then `g̃(t) := ∫₀^{⌊t⌋} g(s) ds` is regularly varying with
exponent `−(1−α)`. -/
theorem sum_reg_var {g : ℝ → ℝ} {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hgm : Measurable g)
    (hpos : ∀ t, 0 < t → 0 < g t) (hB : ∀ t, 0 < t → g t ≤ B) (hg : IsRegVar g α) :
    IsRegVar (fun t => ∫ s in (0 : ℝ)..(⌊t⌋₊ : ℝ), g s) (-(1 - α)) := by
  have h : RVBdd g α B := ⟨hgm, hpos, hB, hg.2⟩
  refine ⟨fun t ht => h.integral_pos ?_, fun c hc => ?_⟩
  · exact_mod_cast Nat.one_le_floor_iff _ |>.2 ht
  rw [neg_neg]
  have T1 := (h.ratio_shift hα1 floor_shift).comp (tendsto_id.const_mul_atTop hc)
  have T2 := h.ratio hα1 hc
  have T3 := h.ratio_shift hα1 floor_shift
  have T := (T1.mul T2).div T3 one_ne_zero
  rw [one_mul, div_one] at T
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht1
  have ht : 0 < t := by linarith
  have h1 := h.integral_pos ht
  have h2 := h.integral_pos (mul_pos hc ht)
  have h3 := h.integral_pos (show (0 : ℝ) < ⌊t⌋₊ by
    exact_mod_cast Nat.one_le_floor_iff _ |>.2 ht1)
  simp only [Function.comp, id, Pi.div_apply]
  field_simp

/-! ## The slowly varying function of the interval estimates -/

/-- `ψ̃(t) := (∫₀^{⌊t⌋+1} g) · max(t,1)^{−(1−α)}`. For a step function `g` equal to `w j` on
`(j, j+1)`, `ψ̃(k) = (∑_{j ≤ k} w j) k^{−(1−α)}` at integers `k ≥ 1`. -/
def sumPsi (g : ℝ → ℝ) (α : ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..((⌊t⌋₊ : ℝ) + 1), g s) * (max t 1) ^ (-(1 - α))

lemma floor_succ_shift : ∀ᶠ x : ℝ in atTop, |((⌊x⌋₊ : ℝ) + 1) - x| ≤ 1 ∧ 1 ≤ (⌊x⌋₊ : ℝ) + 1 := by
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one x
  have h3 : (0 : ℝ) ≤ ⌊x⌋₊ := Nat.cast_nonneg _
  refine ⟨?_, by linarith⟩
  rw [abs_le]; constructor <;> linarith

namespace RVBdd

variable {g : ℝ → ℝ} {α B : ℝ} (h : RVBdd g α B)
include h

lemma sumPsi_pos (t : ℝ) : 0 < sumPsi g α t :=
  mul_pos (h.integral_pos (by positivity)) (Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _)

lemma sumPsi_slowly (hα1 : α < 1) : IsSlowlyVarying (sumPsi g α) := by
  intro lam hlam
  have A := h.ratio_shift hα1 floor_succ_shift
  have T1 := A.comp (tendsto_id.const_mul_atTop hlam)
  have T2 := h.ratio hα1 hlam
  have T := ((T1.mul T2).div A one_ne_zero).mul_const (lam ^ (-(1 - α)))
  have e : 1 * lam ^ (1 - α) / 1 * lam ^ (-(1 - α)) = 1 := by
    rw [one_mul, div_one, Real.rpow_neg hlam.le, mul_inv_cancel₀ (by positivity)]
  rw [e] at T
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (1 / lam)] with t ht1 ht2
  have ht : 0 < t := by linarith
  have hlt : 1 ≤ lam * t := by rwa [div_le_iff₀' hlam] at ht2
  have h1 := h.integral_pos ht
  have h2 := h.integral_pos (mul_pos hlam ht)
  have h3 := h.integral_pos (show (0 : ℝ) < (⌊t⌋₊ : ℝ) + 1 by positivity)
  have h4 := h.integral_pos (show (0 : ℝ) < (⌊lam * t⌋₊ : ℝ) + 1 by positivity)
  have ht' : 0 < t ^ (-(1 - α)) := Real.rpow_pos_of_pos ht _
  simp only [Function.comp, id, Pi.div_apply, sumPsi, max_eq_left ht1, max_eq_left hlt,
    Real.mul_rpow hlam.le ht.le]
  field_simp

end RVBdd

/-- `u(i)/u(n) → 1` uniformly over `i ∈ [(1−δ)n, n]` as `n → ∞` and `δ → 0`. -/
def UnifNear (u : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℕ, (1 - δ) * (n : ℝ) ≤ (i : ℝ) → i ≤ n →
    |u i / u n - 1| ≤ ε

namespace RVBdd

variable {g : ℝ → ℝ} {α B : ℝ} (h : RVBdd g α B)
include h

/-- The integral of a step function `g = w j` on `(j, j+1)` is the partial sum of `w`. -/
lemma integral_step {w : ℕ → ℝ} (hw : ∀ j : ℕ, ∀ s ∈ Ioo (j : ℝ) (j + 1), g s = w j) (K : ℕ) :
    ∫ s in (0 : ℝ)..(K : ℝ), g s = ∑ j ∈ Finset.range K, w j := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (h.ii le_rfl hK) (h.ii hK (by linarith))]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => w K) (fun s hs => hw K s hs),
      setIntegral_const, measureReal_def, Real.volume_Ioo]
    simp

/-- The core estimate behind `prop-interval-reg-var` and `prop-P-interval-reg-var`:
`∑_{j=0}^{k} u(n−j) w(j) = (1 + o_{k/n}(1)) ψ(n) ψ̃(k) (k/n)^{1−α}` when `u(n) = ψ(n) n^{−(1−α)}`
is uniformly near-constant on `[(1−δ)n, n]` and `w` is the step function of `g`. -/
theorem window_core {w : ℕ → ℝ} (hw : ∀ j : ℕ, ∀ s ∈ Ioo (j : ℝ) (j + 1), g s = w j)
    (hw0 : ∀ j, 0 ≤ w j) {u : ℕ → ℝ} (hu : ∀ n : ℕ, 1 ≤ n → 0 < u n) (huni : UnifNear u)
    (ψ : ℝ → ℝ) (hψ : ∀ n : ℕ, 1 ≤ n → u n = ψ n * (n : ℝ) ^ (-(1 - α))) :
    ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ δ * n →
      |(∑ j ∈ Finset.range (k + 1), u (n - j) * w j) /
        (ψ n * sumPsi g α k * ((k : ℝ) / n) ^ (1 - α)) - 1| ≤ ε := by
  intro ε hε
  obtain ⟨δ0, hδ0, N0, hN0⟩ := huni ε hε
  refine ⟨min δ0 (1 / 2), by positivity, max N0 1, fun n hn k hk hkn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hun := hu n hn1
  set W := ∑ j ∈ Finset.range (k + 1), w j with hW
  have hWg : W = ∫ s in (0 : ℝ)..((k : ℝ) + 1), g s := by
    rw [hW, ← h.integral_step hw (k + 1)]; push_cast; rfl
  have hWpos : 0 < W := by rw [hWg]; exact h.integral_pos (by positivity)
  -- the normalization
  have hden : ψ n * sumPsi g α k * ((k : ℝ) / n) ^ (1 - α) = u n * W := by
    have e1 := hψ n hn1
    simp only [sumPsi, Nat.floor_natCast, max_eq_left hkr, ← hWg]
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)] at *
    rw [e1]
    have hk' : 0 < (k : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
    have hn' : 0 < (n : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
    field_simp
  rw [hden]
  -- the comparison
  have hdiff : |∑ j ∈ Finset.range (k + 1), u (n - j) * w j - u n * W| ≤ ε * (u n * W) := by
    rw [hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hjr : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hjn : j ≤ n := by
      have : (j : ℝ) ≤ n := by
        have := min_le_right δ0 (1 / 2)
        nlinarith
      exact_mod_cast this
    have hi := hN0 n hnN (n - j) (by
      rw [Nat.cast_sub hjn]
      have := min_le_left δ0 (1 / 2)
      nlinarith) (Nat.sub_le n j)
    rw [div_sub_one hun.ne', abs_div, abs_of_pos hun, div_le_iff₀ hun] at hi
    rw [← sub_mul, abs_mul, abs_of_nonneg (hw0 j)]
    calc |u (n - j) - u n| * w j ≤ ε * u n * w j := mul_le_mul_of_nonneg_right hi (hw0 j)
      _ = ε * (u n * w j) := by ring
  have hpos : 0 < u n * W := mul_pos hun hWpos
  rw [div_sub_one hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact hdiff

end RVBdd

/-! ## Uniform closeness of `u(i)/u(n)` to `1` -/

/-- A nonincreasing positive sequence with `u(⌊ca⌋)/u(⌊a⌋) → c^{−μ}` (`c > 1`), `μ ≤ 1`, is
uniformly near-constant on `[(1−δ)n, n]`. -/
lemma unifNear_of_antitone {u : ℕ → ℝ} {μ : ℝ} (hμ1 : μ ≤ 1) (hu : ∀ n, 0 < u n)
    (hanti : Antitone u)
    (hlim : ∀ c : ℝ, 1 < c → Tendsto (fun a : ℝ => u ⌊c * a⌋₊ / u ⌊a⌋₊) atTop (𝓝 (c ^ (-μ)))) :
    UnifNear u := by
  intro ε hε
  set c : ℝ := 1 + ε / 2 with hc
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have T := ((hlim c hc1).comp (tendsto_natCast_atTop_atTop.atTop_div_const hc0)).inv₀
    (Real.rpow_pos_of_pos hc0 _).ne'
  rw [Real.rpow_neg hc0.le, inv_inv] at T
  obtain ⟨N, hN⟩ := eventually_atTop.1 (T.eventually (gt_mem_nhds
    (show c ^ μ < c ^ μ + ε / 2 by linarith)))
  refine ⟨1 - 1 / c, by
    rw [sub_pos, div_lt_one hc0]; exact hc1, N, fun n hn i hi hin => ?_⟩
  have hr := hN n hn
  simp only [Function.comp] at hr
  rw [mul_div_cancel₀ _ hc0.ne', Nat.floor_natCast, inv_div] at hr
  have hfl : ⌊(n : ℝ) / c⌋₊ ≤ i := by
    have : (n : ℝ) / c ≤ i := by
      rw [sub_sub_cancel, one_div_mul_eq_div] at hi; exact hi
    exact (Nat.floor_le_floor this).trans_eq (Nat.floor_natCast i)
  have h1 : u n ≤ u i := hanti hin
  have h2 : u i ≤ u ⌊(n : ℝ) / c⌋₊ := hanti hfl
  have hcμ : c ^ μ ≤ c := by
    calc c ^ μ ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1.le hμ1
      _ = c := Real.rpow_one c
  have hun := hu n
  have hq1 : 1 ≤ u i / u n := by rw [le_div_iff₀ hun]; linarith
  have hq2 : u i / u n ≤ u ⌊(n : ℝ) / c⌋₊ / u n := div_le_div_of_nonneg_right h2 hun.le
  rw [abs_of_nonneg (by linarith)]
  linarith

namespace Imported

/-- **Uniform Convergence Theorem for slowly varying functions** (Karamata; Bingham–Goldie–
Teugels, *Regular Variation*, Theorem 1.2.1). If `ψ` is measurable, positive on `[1, ∞)` and slowly
varying, then `ψ(λt)/ψ(t) → 1` as `t → ∞` uniformly in `λ` on each compact `[a, b] ⊂ (0, ∞)`. -/
def UniformConvergenceSV : Prop :=
  ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ t, 1 ≤ t → 0 < ψ t) → IsSlowlyVarying ψ →
    ∀ a b : ℝ, 0 < a → a ≤ b → ∀ ε > 0, ∀ᶠ t in atTop, ∀ lam ∈ Icc a b,
      |ψ (lam * t) / ψ t - 1| ≤ ε

end Imported

/-- A sequence `f` such that `t ↦ f(⌊t⌋)` is regularly varying with exponent `β ∈ [0,1]` is
uniformly near-constant on `[(1−δ)n, n]` (via the Uniform Convergence Theorem). -/
lemma unifNear_of_regVar (UCT : Imported.UniformConvergenceSV) {f : ℕ → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hf : IsRegVar (fun t => f ⌊t⌋₊) β) : UnifNear f := by
  set ψf : ℝ → ℝ := fun t => f ⌊t⌋₊ * t ^ β with hψf
  have hm : Measurable ψf :=
    (measurable_from_nat.comp Nat.measurable_floor).mul (measurable_id.pow_const β)
  have hpos : ∀ t, 1 ≤ t → 0 < ψf t := fun t ht =>
    mul_pos (hf.1 t ht) (Real.rpow_pos_of_pos (by linarith) _)
  have hsv : IsSlowlyVarying ψf := by
    intro lam hlam
    have T := (hf.2 lam hlam).mul_const (lam ^ β)
    rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero] at T
    refine T.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 : 0 < t ^ β := Real.rpow_pos_of_pos ht _
    simp only [hψf, Real.mul_rpow hlam.le ht.le]
    by_cases h0 : f ⌊t⌋₊ = 0
    · simp [h0]
    · field_simp
  intro ε hε
  set e := ε / 3 with he
  have he0 : 0 < e := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (UCT ψf hm hpos hsv (1 / 2) 1 (by norm_num) (by norm_num) e he0)
  refine ⟨min (1 / 2) (e / 2), by positivity, ⌈max T 1⌉₊, fun n hn i hi hin => ?_⟩
  have hnT : max T 1 ≤ n := (Nat.ceil_le.1 hn)
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hnT
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ1 := min_le_left (1 / 2 : ℝ) (e / 2)
  have hδ2 := min_le_right (1 / 2 : ℝ) (e / 2)
  have hδ0 : 0 ≤ min (1 / 2 : ℝ) (e / 2) := by positivity
  set x : ℝ := (i : ℝ) / n with hx
  have hxlo : 1 - min (1 / 2 : ℝ) (e / 2) ≤ x := by rw [hx, le_div_iff₀ hn0]; linarith
  have hxhi : x ≤ 1 := by
    rw [hx, div_le_one hn0]; exact_mod_cast hin
  have hx0 : 0 < x := by linarith
  have hU := hT n (le_trans (le_max_left _ _) hnT) x ⟨by linarith, hxhi⟩
  have hxn : x * n = i := by rw [hx]; field_simp
  rw [hxn] at hU
  simp only [hψf, Nat.floor_natCast] at hU
  have hi0 : (0 : ℝ) < i := by rw [← hxn]; positivity
  have hfn := hf.1 n hn1
  set b := x ^ β with hb
  have hb1 : b ≤ 1 := Real.rpow_le_one hx0.le hxhi hβ0
  have hbx : x ≤ b := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ b := Real.rpow_le_rpow_of_exponent_ge hx0 hxhi hβ1
  have hb0 : 0 < b := by linarith
  have hR : f i * (i : ℝ) ^ β / (f n * (n : ℝ) ^ β) = f i / f n * b := by
    rw [hb, hx, Real.div_rpow hi0.le hn0.le]
    have : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn0 _
    field_simp
  rw [hR] at hU
  set q := f i / f n
  have key : |q - 1| * b ≤ |q * b - 1| + (1 - b) := by
    have : |q - 1| * b = |q * b - b| := by
      rw [show q * b - b = (q - 1) * b by ring, abs_mul, abs_of_pos hb0]
    rw [this]
    calc |q * b - b| = |(q * b - 1) + (1 - b)| := by rw [show q * b - b = (q * b - 1) + (1 - b) by ring]
      _ ≤ |q * b - 1| + |1 - b| := abs_add_le _ _
      _ = |q * b - 1| + (1 - b) := by rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - b by linarith)]
  have hb2 : (1 : ℝ) / 2 ≤ b := by linarith
  have hq0 := abs_nonneg (q - 1)
  nlinarith


/-! ## Renewal sequences with iid increments (`prop-interval-reg-var`) -/

section IID

variable {Ω : Type*}

/-- `S_m = Y_0 + ⋯ + Y_{m−1}` (`S_0 = 0`). -/
def rvSsum (Y : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) : ℕ := ∑ j ∈ Finset.range m, Y j ω

/-- `{i = S_m` for some `m}`. -/
def renewalSet (Y : ℕ → Ω → ℕ) (i : ℕ) : Set Ω := {ω | ∃ m, rvSsum Y m ω = i}

/-- The event `G_n^k`: some `S_m` lies in `[n−k, n]`. -/
def GEv (Y : ℕ → Ω → ℕ) (n k : ℕ) : Set Ω := {ω | ∃ m, n - k ≤ rvSsum Y m ω ∧ rvSsum Y m ω ≤ n}

variable {Y : ℕ → Ω → ℕ}

lemma Ssum_succ (m : ℕ) (ω : Ω) : rvSsum Y (m + 1) ω = rvSsum Y m ω + Y m ω :=
  Finset.sum_range_succ _ _

lemma Ssum_strictMono (hY1 : ∀ j ω, 1 ≤ Y j ω) (ω : Ω) : StrictMono fun m => rvSsum Y m ω :=
  strictMono_nat_of_lt_succ fun m => by
    show rvSsum Y m ω < rvSsum Y (m + 1) ω
    rw [Ssum_succ]; have := hY1 m ω; omega

lemma le_Ssum (hY1 : ∀ j ω, 1 ≤ Y j ω) (m : ℕ) (ω : Ω) : m ≤ rvSsum Y m ω :=
  (Ssum_strictMono hY1 ω).id_le m

lemma Ssum_mono (hY1 : ∀ j ω, 1 ≤ Y j ω) {m m' : ℕ} (h : m ≤ m') (ω : Ω) :
    rvSsum Y m ω ≤ rvSsum Y m' ω :=
  (Ssum_strictMono hY1 ω).monotone h

lemma measurable_rvSsum [MeasurableSpace Ω] (hY : ∀ j, Measurable (Y j)) (m : ℕ) : Measurable (rvSsum Y m) :=
  Finset.measurable_sum _ fun j _ => hY j

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma renewal_sum (hY : ∀ j, Measurable (Y j)) (hY1 : ∀ j ω, 1 ≤ Y j ω) {i n : ℕ} (hin : i ≤ n) :
    P.real (renewalSet Y i) = ∑ m ∈ Finset.range (n + 1), P.real {ω | rvSsum Y m ω = i} := by
  have hcov : renewalSet Y i = ⋃ m ∈ Finset.range (n + 1), {ω | rvSsum Y m ω = i} := by
    ext ω
    simp only [renewalSet, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by have := le_Ssum hY1 m ω; omega, hm⟩
    · rintro ⟨m, -, hm⟩; exact ⟨m, hm⟩
  rw [hcov]
  refine measureReal_biUnion_finset (fun m _ m' _ hne => Set.disjoint_left.2 fun ω h h' => ?_)
    (fun m _ => measurable_rvSsum hY m (measurableSet_singleton i))
  exact hne ((Ssum_strictMono hY1 ω).injective (h.trans h'.symm))

/-- The last-renewal decomposition (`P(G_n^k) = ∑_{i=n−k}^n f(i) g(n−i+1)`). -/
lemma GEv_prob (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hY1 : ∀ j ω, 1 ≤ Y j ω) {n k : ℕ} (hk : k ≤ n) :
    P.real (GEv Y n k) = ∑ j ∈ Finset.range (k + 1),
      P.real (renewalSet Y (n - j)) * P.real {ω | j + 1 ≤ Y 0 ω} := by
  set A : ℕ × ℕ → Set Ω := fun q => {ω | rvSsum Y q.2 ω = n - q.1 ∧ q.1 + 1 ≤ Y q.2 ω} with hA
  have hcov : GEv Y n k = ⋃ q ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1), A q := by
    ext ω
    simp only [GEv, hA, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product, Finset.mem_range,
      exists_prop, Prod.exists]
    have hsm := Ssum_strictMono hY1 ω
    constructor
    · rintro ⟨m0, h1, h2⟩
      have hm0n : m0 ≤ n := by have := le_Ssum hY1 m0 ω; omega
      obtain ⟨M, hM⟩ : ∃ M, M = Nat.findGreatest (fun m => rvSsum Y m ω ≤ n) n := ⟨_, rfl⟩
      have hMs : rvSsum Y M ω ≤ n := by
        rw [hM]; exact Nat.findGreatest_spec (P := fun m => rvSsum Y m ω ≤ n) hm0n h2
      have hm0M : m0 ≤ M := by rw [hM]; exact Nat.le_findGreatest hm0n h2
      have hMn : M ≤ n := by rw [hM]; exact Nat.findGreatest_le n
      have hM1 : n < rvSsum Y (M + 1) ω := by
        by_cases hc : M + 1 ≤ n
        · by_contra hle
          rw [hM] at hc hle
          exact Nat.findGreatest_is_greatest (P := fun m => rvSsum Y m ω ≤ n) (Nat.lt_succ_self _)
            hc (not_lt.1 hle)
        · have := le_Ssum hY1 (M + 1) ω; omega
      have hmono : rvSsum Y m0 ω ≤ rvSsum Y M ω := Ssum_mono hY1 hm0M ω
      rw [Ssum_succ] at hM1
      exact ⟨n - rvSsum Y M ω, M, ⟨by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨j, m, ⟨hj, -⟩, h1, -⟩
      exact ⟨m, by omega, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1) ×ˢ Finset.range (n + 1))) A := by
    rintro ⟨j, m⟩ hq ⟨j', m'⟩ hq' hne
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hq hq'
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    simp only [hA, Set.mem_ofPred_eq] at h h'
    have hsm := Ssum_strictMono hY1 ω
    have hmm : m = m' := by
      by_contra hmm
      rcases lt_or_gt_of_ne hmm with hlt | hlt
      · have := Ssum_mono hY1 (Nat.succ_le_of_lt hlt) ω
        rw [Ssum_succ] at this
        omega
      · have := Ssum_mono hY1 (Nat.succ_le_of_lt hlt) ω
        rw [Ssum_succ] at this
        omega
    subst hmm
    have : j = j' := by omega
    rw [this]
  have hmeas : ∀ q ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1), MeasurableSet (A q) :=
    fun q _ => (measurable_rvSsum hY q.2 (measurableSet_singleton _)).inter
      (hY q.2 (measurableSet_le measurable_const measurable_id |>.preimage measurable_id))
  rw [hcov, measureReal_biUnion_finset hdisj hmeas, Finset.sum_product]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : n - j ≤ n := Nat.sub_le n j
  have hfac : ∀ m, P.real (A (j, m)) =
      P.real {ω | rvSsum Y m ω = n - j} * P.real {ω | j + 1 ≤ Y 0 ω} := by
    intro m
    have hI := hind.indepFun_sum_range_succ hY m
    have e : A (j, m) = (∑ i ∈ Finset.range m, Y i) ⁻¹' {n - j} ∩ (Y m) ⁻¹' {x | j + 1 ≤ x} := by
      ext ω; simp [hA, rvSsum, Finset.sum_apply]
    have e1 : {ω | rvSsum Y m ω = n - j} = (∑ i ∈ Finset.range m, Y i) ⁻¹' {n - j} := by
      ext ω; simp [rvSsum, Finset.sum_apply]
    have e2 : P {ω | j + 1 ≤ Y 0 ω} = P ((Y m) ⁻¹' {x | j + 1 ≤ x}) :=
      ((hid m).measure_mem_eq (s := {x | j + 1 ≤ x}) MeasurableSet.of_discrete).symm
    simp only [measureReal_def]
    rw [e, hI.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      MeasurableSet.of_discrete, ENNReal.toReal_mul, e1, e2]
  rw [Finset.sum_congr rfl fun m _ => hfac m, ← Finset.sum_mul,
    renewal_sum hY hY1 hjn]

end IID

section IIDMain

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The tail `t ↦ P(Y₀ ≥ t)` (a function of the law of `Y₀` only). -/
def tailFn (P : Measure Ω) (Y : ℕ → Ω → ℕ) (t : ℝ) : ℝ := P.real {ω | t ≤ (Y 0 ω : ℝ)}

lemma tailFn_anti (Y : ℕ → Ω → ℕ) : Antitone (tailFn P Y) := fun _ _ h =>
  measureReal_mono fun _ hω => le_trans h hω

omit [IsProbabilityMeasure P] in
lemma tailFn_step (Y : ℕ → Ω → ℕ) (j : ℕ) (s : ℝ) (hs : s ∈ Ioo (j : ℝ) (j + 1)) :
    tailFn P Y s = P.real {ω | j + 1 ≤ Y 0 ω} := by
  unfold tailFn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have : (j : ℝ) < Y 0 ω := lt_of_lt_of_le hs.1 h
    exact_mod_cast this
  · intro h
    have : ((j + 1 : ℕ) : ℝ) ≤ Y 0 ω := by exact_mod_cast h
    push_cast at this
    linarith [hs.2]

/-- **Lemma `prop-interval-reg-var`.** Let `α ∈ (0,1)` and `(Y_j)` iid with values in
`{1, 2, …}`, `S_m = Y_0 + ⋯ + Y_{m−1}`, and `G_n^k = {∃ m, S_m ∈ [n−k, n]}`. Assume
`t ↦ P(Y ≥ t)` is regularly varying with exponent `α` and `t ↦ P(⌊t⌋ = S_m` for some `m)` is
regularly varying with exponent `1 − α`, and write `P(n = S_m` for some `m) = ψ(n) n^{−(1−α)}`.
Then, with `ψ̃ := sumPsi (tailFn P Y) α` (a positive slowly varying function depending only on the
law of `Y_0`), `P(G_n^k) = (1 + o_{k/n}(1)) ψ(n) ψ̃(k) (k/n)^{1−α}`: for every `ε > 0` there are
`δ > 0` and `N` such that the ratio is within `ε` of `1` for all `n ≥ N` and `1 ≤ k ≤ δ n`. -/
theorem interval_reg_var (UCT : Imported.UniformConvergenceSV) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (Y : ℕ → Ω → ℕ) (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P) (hY1 : ∀ j ω, 1 ≤ Y j ω)
    (hg : IsRegVar (tailFn P Y) α)
    (hf : IsRegVar (fun t => P.real (renewalSet Y ⌊t⌋₊)) (1 - α))
    (ψ : ℝ → ℝ) (hψ : ∀ n : ℕ, 1 ≤ n → P.real (renewalSet Y n) = ψ n * (n : ℝ) ^ (-(1 - α))) :
    (∀ t, 0 < sumPsi (tailFn P Y) α t) ∧ IsSlowlyVarying (sumPsi (tailFn P Y) α) ∧
      ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ δ * n →
        |P.real (GEv Y n k) / (ψ n * sumPsi (tailFn P Y) α k * ((k : ℝ) / n) ^ (1 - α)) - 1|
          ≤ ε := by
  have hpos : ∀ t, 0 < t → 0 < tailFn P Y t := by
    intro t ht
    rcases le_total 1 t with h1 | h1
    · exact hg.1 t h1
    · exact lt_of_lt_of_le (hg.1 1 le_rfl) (tailFn_anti Y h1)
  have h : RVBdd (tailFn P Y) α 1 :=
    ⟨(tailFn_anti Y).measurable, hpos, fun _ _ => measureReal_le_one, hg.2⟩
  refine ⟨h.sumPsi_pos, h.sumPsi_slowly hα1, fun ε hε => ?_⟩
  have hu : ∀ n : ℕ, 1 ≤ n → 0 < P.real (renewalSet Y n) := by
    intro n hn
    have := hf.1 n (by exact_mod_cast hn)
    simpa only [Nat.floor_natCast] using this
  obtain ⟨δ, hδ, N, hN⟩ := h.window_core (fun j s hs => tailFn_step Y j s hs)
    (fun _ => measureReal_nonneg) hu
    (unifNear_of_regVar UCT (by linarith) (by linarith) hf) ψ hψ ε hε
  refine ⟨min δ 1, by positivity, max N 1, fun n hn k hk hkn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hkn' : k ≤ n := by
    have : (k : ℝ) ≤ n := by nlinarith [min_le_right δ 1]
    exact_mod_cast this
  rw [GEv_prob hY hind hid hY1 hkn']
  exact hN n (le_trans (le_max_left _ _) hn) k hk
    (le_trans hkn (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))

end IIDMain

/-! ## The hamburger–cheeseburger model (`prop-P-interval-reg-var`) -/

/-- `λ > 1` ratio limits give ratio limits for every `λ > 0`. -/
lemma ratio_all {h : ℝ → ℝ} {α : ℝ} (hpos : ∀ᶠ t in atTop, 0 < h t)
    (hgt : ∀ c : ℝ, 1 < c → Tendsto (fun t => h (c * t) / h t) atTop (𝓝 (c ^ (-α)))) :
    ∀ lam : ℝ, 0 < lam → Tendsto (fun t => h (lam * t) / h t) atTop (𝓝 (lam ^ (-α))) := by
  intro lam hlam
  rcases lt_trichotomy lam 1 with hl | rfl | hl
  · have T := ((hgt lam⁻¹ ((one_lt_inv₀ hlam).2 hl)).comp
      (tendsto_id.const_mul_atTop hlam)).inv₀ (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [Real.inv_rpow hlam.le, inv_inv] at T
    refine T.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp, id]
    rw [inv_mul_cancel_left₀ hlam.ne', inv_div]
  · rw [Real.one_rpow]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with t ht
    rw [one_mul, div_self ht.ne']
  · exact hgt lam hl

open PS XA FS AO Sheffield.Proved.IS

/-- The event of Lemma `prop-P-interval-reg-var`: some `j ∈ [n−k, n]` has `X(−j,−1)` free of
orders. -/
def IntEv (n k : ℕ) : Set Seq :=
  {X | ∃ j : ℕ, n - k ≤ j ∧ j ≤ n ∧ (window X (-(j : ℤ)) (-1)).orders = []}

/-- If `X(−i,−1)` has no orders, then `X(−l−i,−1)` and `X(−l−i,−1−i)` have the same orders. -/
lemma orders_shift {X : Seq} {i : ℕ} (hi : 1 ≤ i)
    (h0 : (window X (-(i : ℤ)) (-1)).orders = []) {l : ℤ} (hl : 1 ≤ l) :
    (window X (-l + -(i : ℤ)) (-1)).orders = (window X (-l + -(i : ℤ)) (-1 + -(i : ℤ))).orders := by
  rw [window_split_back X (a := -l + -(i : ℤ)) (c := -(i : ℤ)) (by omega) (by omega)]
  rw [orders_append_noOrd _ _ h0]
  unfold window
  congr 3
  ring

/-- `{P > j}` read at the left of `−i`: `X(−l−i, −1−i)` has an order for every `l ∈ [1, j]`. -/
def Bset (i j : ℕ) : Set Seq :=
  {X | ∀ l : ℤ, 1 ≤ l → l ≤ j → (window X (-l + -(i : ℤ)) (-1 + -(i : ℤ))).orders ≠ []}

lemma depOn_Bset (i j : ℕ) :
    DepOn (Finset.Icc (-(j : ℤ) + -(i : ℤ)) (-1 + -(i : ℤ))) (Bset i j) := by
  intro X X' h
  simp only [Bset, Set.mem_ofPred_eq]
  refine forall₂_congr fun l hl1 => forall_congr' fun hl2 => ?_
  rw [Sheffield.Proved.window_congr (X' := X') (fun m h1 h2 => h m (by
    simp only [Finset.mem_Icc]; omega)) le_rfl]

variable (p : unitInterval)

lemma measure_Bset (i j : ℕ) : mu p (Bset i j) = mu p (Pgt j) := by
  rw [← measure_tr_eq p (-(i : ℤ)) (measurableSet_Pgt j)]
  congr 1
  ext X
  simp only [Bset, Pgt, Set.mem_ofPred_eq, window_tr]

lemma measure_NoOrdE_back (i : ℕ) : mu p (NoOrdE (-(i : ℤ)) (-1)) = mu p (NoOrdE 1 i) := by
  have e := measure_window_shift (p := p) (fun r => r.orders = []) 1 (i : ℤ) (-(i : ℤ) - 1)
  rw [show (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) by ring,
    show (i : ℤ) + (-(i : ℤ) - 1) = -1 by ring] at e
  exact e

/-- The last-time decomposition: `P(∃ j ∈ [n−k,n], X(−j,−1)` order free`) =
∑_{j=0}^{k} P(X(−(n−j),−1)` order free`) P(P > j)`. -/
lemma IntEv_prob {n k : ℕ} (hk : k < n) :
    (mu p (IntEv n k)).toReal = ∑ j ∈ Finset.range (k + 1),
      (mu p (NoOrdE 1 ((n - j : ℕ) : ℤ))).toReal * (mu p (Pgt j)).toReal := by
  classical
  set A : ℕ → Set Seq := fun j => NoOrdE (-((n - j : ℕ) : ℤ)) (-1) ∩ Bset (n - j) j with hA
  -- two distinct last times are incompatible
  have hno : ∀ X j j', j < j' → j' ≤ k → X ∈ A j → X ∈ A j' → False := by
    intro X j j' hjj hj' hX hX'
    obtain ⟨hX1, -⟩ := hX
    obtain ⟨hX1', hX2'⟩ := hX'
    have hB := hX2' ((j' : ℤ) - j) (by omega) (by omega)
    rw [← orders_shift (i := n - j') (by omega) hX1' (by omega)] at hB
    apply hB
    have e : -((j' : ℤ) - j) + -((n - j' : ℕ) : ℤ) = -((n - j : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    rw [e]; exact hX1
  have hcov : IntEv n k = ⋃ j ∈ Finset.range (k + 1), A j := by
    ext X
    simp only [IntEv, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨j0, h1, h2, h3⟩
      obtain ⟨M, hM⟩ : ∃ M, M = Nat.findGreatest
          (fun i => (window X (-(i : ℤ)) (-1)).orders = []) n := ⟨_, rfl⟩
      have hMs : (window X (-(M : ℤ)) (-1)).orders = [] := by
        rw [hM]; exact Nat.findGreatest_spec
          (P := fun i => (window X (-(i : ℤ)) (-1)).orders = []) h2 h3
      have hj0M : j0 ≤ M := by rw [hM]; exact Nat.le_findGreatest h2 h3
      have hMn : M ≤ n := by rw [hM]; exact Nat.findGreatest_le n
      refine ⟨n - M, by omega, ?_, ?_⟩
      · show (window X (-((n - (n - M) : ℕ) : ℤ)) (-1)).orders = []
        rw [show n - (n - M) = M by omega]; exact hMs
      · intro l hl1 hl2 hl
        rw [show n - (n - M) = M by omega] at hl
        rw [← orders_shift (by omega) hMs hl1] at hl
        obtain ⟨l', rfl⟩ : ∃ l' : ℕ, l = l' := ⟨l.toNat, by omega⟩
        have hgr := Nat.findGreatest_is_greatest
          (P := fun i => (window X (-(i : ℤ)) (-1)).orders = []) (k := M + l')
          (by rw [← hM]; omega) (by omega)
        apply hgr
        rw [show (-((M + l' : ℕ) : ℤ)) = -(l' : ℤ) + -(M : ℤ) by push_cast; ring]
        exact hl
    · rintro ⟨j, hj, h1, -⟩
      exact ⟨n - j, by omega, by omega, h1⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1))) A := by
    intro j hj j' hj' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact hno X j j' h (by omega) hX hX'
    · exact hno X j' j h (by omega) hX' hX
  have hmA : ∀ j ∈ Finset.range (k + 1), MeasurableSet (A j) := fun j _ =>
    (depOn_NoOrdE _ _).measurableSet.inter (depOn_Bset _ _).measurableSet
  have h1 : (mu p).real (⋃ j ∈ Finset.range (k + 1), A j) =
      ∑ j ∈ Finset.range (k + 1), (mu p).real (A j) := measureReal_biUnion_finset hdisj hmA
  rw [hcov, ← measureReal_def, h1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [hA, measureReal_def]
  rw [indep_inter p ?_ (depOn_NoOrdE _ _) (depOn_Bset _ _), ENNReal.toReal_mul,
    measure_NoOrdE_back, measure_Bset]
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  simp only [Finset.mem_Icc] at hx hy
  omega

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The slowly varying function `ψ₂` of Lemma `prop-P-interval-reg-var`:
`ψ₂(t) = (∑_{j=0}^{⌊t⌋} P(P > j)) · max(t,1)^{−μ}`. It depends only on the law of `P`. -/
def psi2 : ℝ → ℝ := sumPsi (fun s => (mu p (Pgt ⌊s⌋₊)).toReal) (1 - coneMu p)

/-- **Lemma `prop-P-interval-reg-var`** (conditional on the GMS imported results). Let `ψ₀` be
the slowly varying function of Lemma `prop-I-reg-var` (`P(I > n) = ψ₀(n) n^{−μ}`, `n ≥ 1`). Then
`ψ₂ = psi2 p` is positive and slowly varying, and
`P(∃ j ∈ [n−k, n], X(−j,−1)` contains no orders`) = (1 + o_{k/n}(1)) ψ₀(n) ψ₂(k) (k/n)^μ`:
for every `ε > 0` there are `δ > 0` and `N` such that the ratio is within `ε` of `1` whenever
`n ≥ N` and `1 ≤ k ≤ δ n`. -/
theorem P_interval_reg_var (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (ψ₀ : ℝ → ℝ) (hψ₀ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p)) :
    (∀ t, 0 < psi2 p t) ∧ IsSlowlyVarying (psi2 p) ∧
      ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ δ * n →
        |(mu p (IntEv n k)).toReal / (ψ₀ n * psi2 p k * ((k : ℝ) / n) ^ coneMu p) - 1| ≤ ε := by
  have hμ0 : 0 < coneMu p := coneMu_pos hp0
  have hμ1 : coneMu p < 1 := coneMu_lt_one hp0
  have e1 : 1 - (1 - coneMu p) = coneMu p := by ring
  -- the tail `v j = P(P > j)`
  set v : ℕ → ℝ := fun j => (mu p (Pgt j)).toReal with hv
  have hvanti : Antitone v := fun i j h =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Pgt_anti h))
  obtain ⟨ψ₁, hψ₁pos, -, hψ₁⟩ := P_reg_var_repr Shi Shi2 Sup MU MC ML RT B hB hind p hp0 hp
  have hvpos : ∀ j, 0 < v j := by
    have h1 : 0 < v 1 := by
      rw [hv]; simp only; rw [hψ₁ 1 le_rfl]
      exact mul_pos (hψ₁pos _) (Real.rpow_pos_of_pos (by norm_num) _)
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact lt_of_lt_of_le h1 (hvanti (Nat.zero_le 1))
    · rw [hv]; simp only; rw [hψ₁ j hj]
      exact mul_pos (hψ₁pos _) (Real.rpow_pos_of_pos (by exact_mod_cast hj) _)
  have h : RVBdd (fun s => v ⌊s⌋₊) (1 - coneMu p) 1 := by
    refine ⟨(measurable_from_nat (f := v)).comp Nat.measurable_floor, fun t _ => hvpos _,
      fun t _ => measureReal_le_one, ratio_all (Eventually.of_forall fun t => hvpos _) ?_⟩
    intro c hc
    have := AO.P_reg_var Shi Shi2 Sup MU MC ML RT B hB hind p hp0 hp c hc
    rwa [show -(1 - coneMu p) = coneMu p - 1 by ring]
  -- the renewal function `u i = P(I > i)`
  set u : ℕ → ℝ := fun i => (mu p (Igt i)).toReal with hu
  have huanti : Antitone u := fun i j h =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Igt_anti h))
  obtain ⟨ψ', hψ'pos, -, hψ'⟩ := I_reg_var_repr Shi Shi2 Sup MU MC ML B hB hind p hp0 hp
  have hupos : ∀ j, 0 < u j := by
    have h1 : 0 < u 1 := by
      rw [hu]; simp only; rw [hψ' 1 le_rfl]
      exact mul_pos (hψ'pos _) (Real.rpow_pos_of_pos (by norm_num) _)
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact lt_of_lt_of_le h1 (huanti (Nat.zero_le 1))
    · rw [hu]; simp only; rw [hψ' j hj]
      exact mul_pos (hψ'pos _) (Real.rpow_pos_of_pos (by exact_mod_cast hj) _)
  have huni : UnifNear u := unifNear_of_antitone hμ1.le hupos huanti fun c hc => by
    simpa only [hu, Igt_eq] using AO.I_reg_var Shi Shi2 Sup MU MC ML B hB hind p hp0 hp c hc
  refine ⟨h.sumPsi_pos, h.sumPsi_slowly (by linarith), fun ε hε => ?_⟩
  have hw : ∀ j : ℕ, ∀ s ∈ Ioo (j : ℝ) (j + 1), v ⌊s⌋₊ = v j := fun j s hs => by
    have hs0 : (0 : ℝ) ≤ s := le_trans (Nat.cast_nonneg j) hs.1.le
    rw [(Nat.floor_eq_iff hs0).2 ⟨hs.1.le, hs.2⟩]
  obtain ⟨δ, hδ, N, hN⟩ := h.window_core hw (fun j => (hvpos j).le) (fun n _ => hupos n) huni ψ₀
    (by rw [e1]; exact hψ₀) ε hε
  refine ⟨min δ (1 / 2), by positivity, max N 1, fun n hn k hk hkn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hkn' : k < n := by
    have : (k : ℝ) < n := by nlinarith [min_le_right δ (1 / 2)]
    exact_mod_cast this
  have hNO : ∀ i : ℕ, mu p (NoOrdE 1 (i : ℤ)) = mu p (Igt i) := fun i => by rw [Igt_eq]; rfl
  rw [IntEv_prob p hkn']
  simp only [hNO]
  have := hN n (le_trans (le_max_left _ _) hn) k hk
    (le_trans hkn (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)))
  rw [e1] at this
  exact this

end FK2
end GMS
