import GMSFK2.Endpoint
import GMSFK2.BMUniform

/-!
# Theorem `thm-local-conv`: local convergence to the quadrant-conditioned Brownian bridge

Main result: `local_conv`. Fix `p ∈ (0, 1/2)`. There is a probability law `M̂` on `PathT`: the
quadrant meander, i.e. the same object that `last_conv` / `ep_setup` produce. Its defining
weak-limit property (the conditional laws of `Zⁿ` given `{I > n}` converge to `M̂` on bounded
1-Lipschitz test functions, GMS Theorem A.1) and the `prop-last-conv` estimate are exposed. So
is a correlated Brownian motion `Z` such that the forward-time law `ρ = M̂ ∘ ep_fwd⁻¹` satisfies
`IsQuadSM`.

The conclusion holds for every Markov kernel `κ` such that `IsQuadMarkov ρ` and
`IsBridgeKernel ρ κ` hold, i.e. `κ (t, z)` is a weakly continuous regular conditional law of
`Ẑ|_{[0,t]}` given `Ẑ(t) = z`. For all `ε > 0` and `C > 1` there is `N` such that for `n ≥ N`
and integers `h, c ∈ [√n/C, C√n]` with `Even (n + h + c)`:
`d_LP(law(Zⁿ|_{[0,1]} | E_n^{h,c}), κ(1, (h/√n, c/√n))) ≤ ε`.
Here `Zⁿ|_{[0,1]}` is `lcv_Zn n` (forward time, a point of `PathU`), and
`κ(1, (u, v)) = P_1^{u,v}` is the law of `Ẑ` conditioned on `Ẑ(1) = (u, v)`.

## The `M̂` and `κ` hypotheses
`M̂` is produced existentially, exactly as in `ep_setup` (whose proof is reproduced in
`lcv_setup` to also expose the weak-limit property). The bridge laws `κ` enter only through the
explicit hypotheses `IsQuadMarkov ρ` and `IsBridgeKernel ρ κ`. In particular the premise
`Imported.QuadBridgeKernel` (see the caution in `PROGRESS_LOG.md`) is **not** used. The positivity
`Ẑ(t) ∈ (0,∞)²` for `t ∈ (0,1]`, needed by `bm_uniform` and the last-exit decomposition
(`lcv_mix`), comes from `IsQuadSM` (premises `MeanderQuadSM`, `CorrBMExists`), as in
`Endpoint.lean`.

## Parity
The hypothesis `Even (n + h + c)` is necessary. Otherwise `E_n^{h,c} = ∅` (`ep_LE_parity`), the
conditional law is the zero measure, and the statement is false. The parity hypothesis is also
what `no_order_lower_cond'` (lower bound `P(E) ≥ c₀ P(I > n)/n`) and `no_order_cont` require.

## Route (deviation from the paper)
The paper conditions on cells `P_{u_δ}^{t,v'}(ζ)` of the last-exit data `(K/n, Q/√n)` and
compares, cell by cell, the discrete conditional laws with the continuum ones. Making this
rigorous needs two things: that the continuum cell boundaries carry no mass ("boundary
thinness") and lower bounds on the continuum cell masses. Instead we use a **weighted
transfer**.
* `lcv_weight` builds, from the discrete Radon–Nikodym weights
  `g(x) = P(E | X_1…X_K = x, I > n) · P(I > n)/P(E)` (`lcv_g`), a continuous Lipschitz weight
  `F(k/n, l/√n)`. `F` is supported in the rescaled box `U_n^δ(2A,h,c)` and is within a factor
  `1 − θ` of `g` there. Inputs: `prop_endpoint_realization` + `ep_cover` + `no_order_lower_cond'`
  give `g ≤ G = K/(δ²c₀)`, and `no_order_cont` gives the ratio continuity of `g`.
* Bayes over realizations (`lcv_bayes`, `lcv_J_eq`): the law of `Zⁿ(· ∧ K/n)` given `E` is
  comparable, up to `1 − θ`, to the `F`-weighted law of the triple
  `(Zⁿ, K/n, Q/√n)` given `{I > n}` (`lcLaw`).
* `lcv_transfer`: Lévy–Prokhorov transfer of Lipschitz-weighted integrals from `lcLaw` to
  `M̂ ∘ lcPsi⁻¹`, using `last_conv` and a modulus-of-continuity set `lcv_Mod` for `M̂`.
* `lcv_mix` / `lcv_mix_le`: the `F`-weighted continuum law of `Ẑ|_{[0,τ̂]}` is a `κ`-mixture
  (last-exit decomposition `bu_last_exit`). `bm_uniform` (kernel continuity) makes every mixed
  kernel LP-close to `κ(1,(h/√n, c/√n))`.
* Discrete coupling (`lcv_dist_Phi`, `lcv_PhiM_eq`): on the forward sup event of
  `no_order_reg`, `Zⁿ` is uniformly within `Bδ` of `Zⁿ(· ∧ K/n)`. `prop_no_order_endpoint`
  shows that `(K, Q) ∈ U_n^δ(A,h,c)` with conditional probability `≥ 1 − θ`.
* `lcv_core` assembles the chain, and `lcv_step` is the deterministic per-`(n,h,c)` estimate.
  `local_conv` chooses the constants in the order
  `θ → η (bm_uniform) → A, B, δ → ζ, G, L → r → N`.

## Premises
Exactly those of `prop_no_order_endpoint`, together with `hp0`, `hp1`:
`SheffieldCoupling`, `LevelCross`, `HitJointLaw`, `NormalAttraction`, `DoneyLLT`, `Shimura43`,
`Shimura2`, `BMSupport`, `MeanderUniform`, `MinCDFCont`, `MeanderLimit`, `MeanderSupport`,
`MeanderMinNoAtom`, `MeanderQuadSM`, `CorrBMExists`, `ReflectionMarkov`, `CorrBMDecomp`,
`IndepTimeEval`, `StrongMarkovHit`, `GamblersRuin`, `WedgeExit`, `QuadSurvivalLower`.
No new `Imported.*` premise. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Other deviations
* The Prokhorov distance is Mathlib's `levyProkhorovDist` on `PathU = C([0,1], ℝ²)` with the
  uniform metric.
* The quantifiers are made explicit: `ε, C` come first, then `N`, uniformly in `(h, c)`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace GMS
namespace FK2
open PS XA BML

/-! ## C1: weighted Lévy–Prokhorov transfer -/

lemma lcv_layer {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure ν]
    {w : α → ℝ} (hwm : Measurable w) {G : ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hwG : ∀ x, w x ≤ G) {B A : Set α}
    {c : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, 0 < t → t < G →
      μ ({x | t < w x} ∩ B) ≤ ν ({x | t < w x + s} ∩ A) + c) :
    ∫⁻ x in B, ENNReal.ofReal (w x) ∂μ ≤
      ∫⁻ x in A, ENNReal.ofReal (w x) ∂ν + ENNReal.ofReal s + c * ENNReal.ofReal G := by
  have hL := lintegral_eq_lintegral_meas_lt (μ.restrict B) (f := w)
    (Eventually.of_forall hw0) hwm.aemeasurable
  have hR := lintegral_eq_lintegral_meas_lt (ν.restrict A) (f := fun x => w x + s)
    (Eventually.of_forall fun x => add_nonneg (hw0 x) hs) (hwm.add_const s).aemeasurable
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (μ.restrict B) {x | t < w x} ≤
      (ν.restrict A) {x | t < w x + s} + (Iio G).indicator (fun _ => c) t := by
    intro t ht
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hwm),
      Measure.restrict_apply (measurableSet_lt measurable_const (hwm.add_const s))]
    by_cases htG : t < G
    · rw [indicator_of_mem (show t ∈ Iio G from htG)]
      exact h t ht htG
    · have : {x | t < w x} ∩ B = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx; linarith [hwG x]
      rw [this, measure_empty]; exact bot_le
  calc ∫⁻ x in B, ENNReal.ofReal (w x) ∂μ
      = ∫⁻ t in Ioi 0, (μ.restrict B) {x | t < w x} := hL
    _ ≤ ∫⁻ t in Ioi 0, ((ν.restrict A) {x | t < w x + s} + (Iio G).indicator (fun _ => c) t) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ∫⁻ x in A, ENNReal.ofReal (w x + s) ∂ν + c * ENNReal.ofReal G := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio), ← hR,
          lintegral_indicator measurableSet_Iio, setLIntegral_const,
          Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (w x) ∂ν + ENNReal.ofReal s + c * ENNReal.ofReal G := by
        gcongr
        calc ∫⁻ x in A, ENNReal.ofReal (w x + s) ∂ν
            ≤ ∫⁻ x in A, (ENNReal.ofReal (w x) + ENNReal.ofReal s) ∂ν :=
              lintegral_mono fun x => ENNReal.ofReal_add_le
          _ = ∫⁻ x in A, ENNReal.ofReal (w x) ∂ν + ENNReal.ofReal s * ν A := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const]
          _ ≤ _ := by
              gcongr
              calc ENNReal.ofReal s * ν A ≤ ENNReal.ofReal s * 1 := by gcongr; exact prob_le_one
                _ = _ := mul_one _

lemma lcv_ennreal_alg (I N : ℝ≥0∞) {L G r : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L) (hr : 0 < r) :
    I + ENNReal.ofReal (L * r) + (N + ENNReal.ofReal r) * ENNReal.ofReal G =
      I + ENNReal.ofReal G * N + ENNReal.ofReal ((L + G) * r) := by
  rw [show (L + G) * r = L * r + r * G by ring,
    ENNReal.ofReal_add (mul_nonneg hL hr.le) (mul_nonneg hr.le hG),
    ENNReal.ofReal_mul hr.le]
  ring

theorem lcv_transfer {Ξ Y : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (hLP : levyProkhorovEDist μ ν < ENNReal.ofReal r)
    {w : Ξ → ℝ} {G L : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L) (hw0 : ∀ x, 0 ≤ w x) (hwG : ∀ x, w x ≤ G)
    (hwL : ∀ x y, |w x - w y| ≤ L * dist x y)
    {Γ : Ξ → Y} (hΓ : Measurable Γ) {D : Set Ξ} (hD : MeasurableSet D) {a : ℝ}
    (hgood : ∀ x ∈ D, ∀ y, dist x y < r → dist (Γ x) (Γ y) < a)
    {S : Set Y} (hS : MeasurableSet S) :
    (∫⁻ x in Γ ⁻¹' S, ENNReal.ofReal (w x) ∂μ ≤
      ∫⁻ x in Γ ⁻¹' Metric.thickening a S, ENNReal.ofReal (w x) ∂ν +
        ENNReal.ofReal G * ν Dᶜ + ENNReal.ofReal ((L + G) * r)) ∧
    (∫⁻ x in Γ ⁻¹' S, ENNReal.ofReal (w x) ∂ν ≤
      ∫⁻ x in Γ ⁻¹' Metric.thickening a S, ENNReal.ofReal (w x) ∂μ +
        ENNReal.ofReal G * ν Dᶜ + ENNReal.ofReal ((L + G) * r)) := by
  have hwc : Continuous w := by
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := hwL x y
    have h2 : L * dist x y ≤ L * (ε / (L + 1)) :=
      mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hy.le) hL
    have h3 : L * (ε / (L + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hwm : Measurable w := hwc.measurable
  have hSm : MeasurableSet (Γ ⁻¹' S) := hΓ hS
  have hTm : MeasurableSet (Γ ⁻¹' Metric.thickening a S) :=
    hΓ Metric.isOpen_thickening.measurableSet
  have hrr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have hlev : ∀ t : ℝ, MeasurableSet {x | t < w x} := fun t => measurableSet_lt measurable_const hwm
  -- the Lipschitz step
  have hlip : ∀ {t : ℝ} {x y : Ξ}, t < w x → dist y x < r → t < w y + L * r := by
    intro t x y ht hyx
    have h1 := (abs_le.1 (hwL x y)).2
    have h2 : L * dist x y ≤ L * r := mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hyx.le) hL
    linarith
  constructor
  · have key := lcv_layer (μ := μ) (ν := ν) hwm hw0 hwG (B := Γ ⁻¹' S)
      (A := Γ ⁻¹' Metric.thickening a S) (c := ν Dᶜ + ENNReal.ofReal r)
      (mul_nonneg hL hr.le) (fun t _ _ => by
        have h1 := left_measure_le_of_levyProkhorovEDist_lt hLP ((hlev t).inter hSm)
        rw [hrr] at h1
        refine h1.trans ?_
        rw [← add_assoc]
        gcongr
        refine (measure_mono ?_).trans (measure_union_le _ _)
        intro y hy
        obtain ⟨x, ⟨hxt, hxS⟩, hyx⟩ := Metric.mem_thickening_iff.1 hy
        by_cases hyD : y ∈ D
        · left
          refine ⟨hlip hxt hyx, ?_⟩
          exact Metric.mem_thickening_iff.2 ⟨Γ x, hxS, hgood y hyD x hyx⟩
        · right; exact hyD)
    exact key.trans (le_of_eq (lcv_ennreal_alg _ _ hG hL hr))
  · have hsplit : ∫⁻ x in Γ ⁻¹' S, ENNReal.ofReal (w x) ∂ν ≤
        ∫⁻ x in Γ ⁻¹' S ∩ D, ENNReal.ofReal (w x) ∂ν + ENNReal.ofReal G * ν Dᶜ := by
      calc ∫⁻ x in Γ ⁻¹' S, ENNReal.ofReal (w x) ∂ν
          ≤ ∫⁻ x in (Γ ⁻¹' S ∩ D) ∪ Dᶜ, ENNReal.ofReal (w x) ∂ν := by
            refine lintegral_mono_set fun x hx => ?_
            by_cases hxD : x ∈ D
            · exact Or.inl ⟨hx, hxD⟩
            · exact Or.inr hxD
        _ ≤ _ := lintegral_union_le _ _ _
        _ ≤ ∫⁻ x in Γ ⁻¹' S ∩ D, ENNReal.ofReal (w x) ∂ν + ∫⁻ x in Dᶜ, ENNReal.ofReal G ∂ν := by
            gcongr with x; exact hwG x
        _ = _ := by rw [setLIntegral_const]
    have key := lcv_layer (μ := ν) (ν := μ) hwm hw0 hwG (B := Γ ⁻¹' S ∩ D)
      (A := Γ ⁻¹' Metric.thickening a S) (c := ENNReal.ofReal r)
      (mul_nonneg hL hr.le) (fun t _ _ => by
        have h1 := right_measure_le_of_levyProkhorovEDist_lt hLP ((hlev t).inter (hSm.inter hD))
        rw [hrr] at h1
        refine h1.trans ?_
        gcongr
        intro y hy
        obtain ⟨x, ⟨hxt, hxS, hxD⟩, hyx⟩ := Metric.mem_thickening_iff.1 hy
        refine ⟨hlip hxt hyx, ?_⟩
        refine Metric.mem_thickening_iff.2 ⟨Γ x, hxS, ?_⟩
        rw [dist_comm]; exact hgood x hxD y (by rw [dist_comm]; exact hyx))
    calc ∫⁻ x in Γ ⁻¹' S, ENNReal.ofReal (w x) ∂ν
        ≤ _ := hsplit
      _ ≤ (∫⁻ x in Γ ⁻¹' Metric.thickening a S, ENNReal.ofReal (w x) ∂μ +
            ENNReal.ofReal (L * r) + ENNReal.ofReal r * ENNReal.ofReal G) +
            ENNReal.ofReal G * ν Dᶜ := by gcongr
      _ = _ := by
        have := lcv_ennreal_alg (∫⁻ x in Γ ⁻¹' Metric.thickening a S, ENNReal.ofReal (w x) ∂μ)
          0 hG hL hr
        rw [zero_add, mul_zero, add_zero] at this
        rw [this]; ring

/-! ## C2: modulus of continuity sets on `PathT` -/

def lcv_Mod (r a : ℝ) : Set PathT :=
  {γ | ∀ s s' : Set.Icc (-1 : ℝ) 1, |(s : ℝ) - s'| ≤ r → dist (γ s) (γ s') ≤ a}

lemma lcv_Mod_closed (r a : ℝ) : IsClosed (lcv_Mod r a) := by
  have : lcv_Mod r a = ⋂ s : Set.Icc (-1 : ℝ) 1, ⋂ s' : Set.Icc (-1 : ℝ) 1,
      {γ : PathT | |(s : ℝ) - s'| ≤ r → dist (γ s) (γ s') ≤ a} := by
    ext γ; simp only [lcv_Mod, mem_iInter, mem_ofPred_eq]
  rw [this]
  refine isClosed_iInter fun s => isClosed_iInter fun s' => ?_
  by_cases h : |(s : ℝ) - s'| ≤ r
  · simp only [h, true_implies]
    exact isClosed_le ((continuous_eval_const s).dist (continuous_eval_const s')) continuous_const
  · simp only [h, false_implies, ofPred_true]; exact isClosed_univ

lemma lcv_Mod_meas (r a : ℝ) : MeasurableSet (lcv_Mod r a) := (lcv_Mod_closed r a).measurableSet

lemma lcv_exists_Mod (M : Measure PathT) [IsFiniteMeasure M] {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    ∃ r : ℝ, 0 < r ∧ M (lcv_Mod r a)ᶜ ≤ ENNReal.ofReal θ := by
  set W : ℕ → Set PathT := fun k => lcv_Mod (1 / ((k : ℝ) + 1)) a
  have hmono : Monotone W := by
    intro i j hij γ hγ s s' hs
    refine hγ s s' (hs.trans ?_)
    have : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact one_div_le_one_div_of_le (by positivity) this
  have hU : (⋃ k, W k) = univ := by
    refine eq_univ_of_forall fun γ => ?_
    obtain ⟨d, hd, hdd⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous γ.continuous) a ha
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
    refine mem_iUnion.2 ⟨k, fun s s' hs => ?_⟩
    have := hdd (a := s) (b := s') (by rw [Subtype.dist_eq, Real.dist_eq]; linarith)
    exact this.le
  have ht := tendsto_measure_iInter_atTop (μ := M) (s := fun k => (W k)ᶜ)
    (fun k => (lcv_Mod_meas _ _).compl.nullMeasurableSet)
    (fun i j hij => compl_subset_compl.2 (hmono hij)) ⟨0, measure_ne_top _ _⟩
  rw [← compl_iUnion, hU, compl_univ, measure_empty] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal θ by
    simpa using hθ))).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk.le⟩

def lcv_Γ (x : PathT × ℝ × ℝ) : PathU := stopAt x.2.1 (ep_fwd x.1)

lemma lcv_continuous_Γ : Continuous lcv_Γ :=
  bu_continuous_stopAt.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_ep_fwd.comp continuous_fst))

lemma measurable_lcv_Γ : Measurable lcv_Γ := lcv_continuous_Γ.measurable

lemma lcv_Γ_apply (x : PathT × ℝ × ℝ) (s : Set.Icc (0 : ℝ) 1) :
    lcv_Γ x s = x.1 (lcPt (at01 (min (s : ℝ) x.2.1))) := rfl

lemma lcv_lcPt_at01 (u v : ℝ) :
    |((lcPt (at01 u) : Set.Icc (-1 : ℝ) 1) : ℝ) - lcPt (at01 v)| ≤ |u - v| := by
  have h1 := (LipschitzWith.projIcc (show (-1 : ℝ) ≤ 1 by norm_num)).dist_le_mul
    (-((at01 u : Set.Icc (0 : ℝ) 1) : ℝ)) (-((at01 v : Set.Icc (0 : ℝ) 1) : ℝ))
  have h2 := (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 by norm_num)).dist_le_mul u v
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at h1 h2
  have h3 : |-((at01 u : Set.Icc (0 : ℝ) 1) : ℝ) - -((at01 v : Set.Icc (0 : ℝ) 1) : ℝ)| =
      |((at01 u : Set.Icc (0 : ℝ) 1) : ℝ) - at01 v| := by
    rw [← abs_neg]; congr 1; ring
  unfold lcPt
  rw [h3] at h1
  exact h1.trans h2

lemma lcv_Γ_good {r a : ℝ} {x y : PathT × ℝ × ℝ} (hx : x.1 ∈ lcv_Mod r a) (hxy : dist x y < r) :
    dist (lcv_Γ x) (lcv_Γ y) < r + a := by
  have hd1 : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist x.2.1 y.2.1 ≤ dist x y := by
    rw [Prod.dist_eq (x := x)]
    refine le_trans ?_ (le_max_right _ _)
    rw [Prod.dist_eq]; exact le_max_left _ _
  rw [Real.dist_eq] at hd2
  have ha : 0 ≤ a := by
    have := hx ⟨0, by norm_num, by norm_num⟩ ⟨0, by norm_num, by norm_num⟩ (by simp; linarith [dist_nonneg (x := x) (y := y)])
    exact dist_nonneg.trans this
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2 fun s => ?_)
    (show dist x y + a < r + a by linarith)
  rw [lcv_Γ_apply, lcv_Γ_apply]
  set px := lcPt (at01 (min (s : ℝ) x.2.1))
  set py := lcPt (at01 (min (s : ℝ) y.2.1))
  have hp : |(px : ℝ) - py| ≤ r := by
    refine (lcv_lcPt_at01 _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    exact max_le (by linarith [dist_nonneg (x := x) (y := y)]) (by linarith)
  calc dist (x.1 px) (y.1 py) ≤ dist (x.1 px) (x.1 py) + dist (x.1 py) (y.1 py) :=
        dist_triangle _ _ _
    _ ≤ a + dist x y := by
        gcongr
        · exact hx px py hp
        · exact (ContinuousMap.dist_apply_le_dist py).trans hd1
    _ = dist x y + a := add_comm _ _

/-! ## C3: weighted last-exit mixture -/

lemma lcv_measurable_Φ (c : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Measurable fun f : PathU => F (bu_tau c f, (ext01 f (bu_tau c f)).2) :=
  hF.measurable.comp ((bu_measurable_tau c).prodMk
    (measurable_snd.comp (bu_measurable_at (bu_measurable_tau c))))

theorem lcv_mix {ρ : Measure PathU} [IsProbabilityMeasure ρ]
    (hpos : ∀ᵐ f ∂ρ, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)
    (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {c a : ℝ} (ha : 0 < a) {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hF0 : ∀ z, 0 ≤ F z) (hFs : ∀ z, 0 < F z → z.1 ∈ Ioo a 1) {S : Set PathU}
    (hS : MeasurableSet S) :
    ∫⁻ f in bu_pre c ⁻¹' S, ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)) ∂ρ =
      ∫⁻ f, ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)) * κ (bu_pt c f) S ∂ρ := by
  set Φ : PathU → ℝ := fun f => F (bu_tau c f, (ext01 f (bu_tau c f)).2) with hΦ
  have hΦm : Measurable Φ := lcv_measurable_Φ c hF
  set g : PathU → ℝ≥0∞ := fun f => κ (bu_pt c f) S with hg
  have hgm : Measurable g := (κ.measurable_coe hS).comp (bu_measurable_pt c)
  have hpre : MeasurableSet (bu_pre c ⁻¹' S) := bu_measurable_pre c hS
  have hR : ∫⁻ f, ENNReal.ofReal (Φ f) * g f ∂ρ = ∫⁻ f, ENNReal.ofReal (Φ f) ∂(ρ.withDensity g) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hgm
      (show Measurable fun f => ENNReal.ofReal (Φ f) from ENNReal.measurable_ofReal.comp hΦm)]
    exact lintegral_congr fun f => mul_comm _ _
  rw [hR, lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun f => hF0 _) hΦm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun f => hF0 _) hΦm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hW : MeasurableSet {z : ℝ × ℝ | t < F z} := measurableSet_lt measurable_const hF.measurable
  have hWs : {z : ℝ × ℝ | t < F z} ⊆ Ioo a 1 ×ˢ univ := fun z hz =>
    ⟨hFs z (lt_trans (mem_Ioi.1 ht) hz), mem_univ _⟩
  have hE : {f | t < Φ f} = bu_E c {z : ℝ × ℝ | t < F z} := rfl
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hΦm), hE,
    withDensity_apply _ (bu_measurableSet_E c hW)]
  exact bu_last_exit hpos hM hκ ha hW hWs hS

/-! ## C4: mixture closeness -/

theorem lcv_mix_le {ρ : Measure PathU} [IsProbabilityMeasure ρ]
    (hpos : ∀ᵐ f ∂ρ, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)
    (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {c a : ℝ} (ha : 0 < a) {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hF0 : ∀ z, 0 ≤ F z) (hFs : ∀ z, 0 < F z → z.1 ∈ Ioo a 1)
    {κ0 : Measure PathU} [IsProbabilityMeasure κ0] {ε : ℝ} (hε : 0 < ε)
    (hclose : ∀ f, 0 < F (bu_tau c f, (ext01 f (bu_tau c f)).2) →
      levyProkhorovEDist (κ (bu_pt c f)) κ0 < ENNReal.ofReal ε)
    {S : Set PathU} (hS : MeasurableSet S) :
    ∫⁻ f in bu_pre c ⁻¹' S, ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)) ∂ρ ≤
        (∫⁻ f, ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)) ∂ρ) *
          (κ0 (Metric.thickening ε S) + ENNReal.ofReal ε) ∧
      (∫⁻ f, ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)) ∂ρ) * κ0 S ≤
        ∫⁻ f in bu_pre c ⁻¹' Metric.thickening ε S,
            ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)) ∂ρ +
          (∫⁻ f, ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)) ∂ρ) *
            ENNReal.ofReal ε := by
  set Φ : PathU → ℝ := fun f => F (bu_tau c f, (ext01 f (bu_tau c f)).2) with hΦ
  have hΦm : Measurable fun f => ENNReal.ofReal (Φ f) :=
    ENNReal.measurable_ofReal.comp (lcv_measurable_Φ c hF)
  have hεε : (ENNReal.ofReal ε).toReal = ε := ENNReal.toReal_ofReal hε.le
  have hT : MeasurableSet (Metric.thickening ε S) := Metric.isOpen_thickening.measurableSet
  -- pointwise: either the weight vanishes or the LP bound applies
  have hcase : ∀ f, Φ f ≤ 0 ∨ levyProkhorovEDist (κ (bu_pt c f)) κ0 < ENNReal.ofReal ε := by
    intro f
    rcases le_or_gt (Φ f) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (hclose f h)
  constructor
  · rw [lcv_mix hpos hM hκ ha hF hF0 hFs hS, ← lintegral_mul_const _ hΦm]
    refine lintegral_mono fun f => ?_
    rcases hcase f with h | h
    · simp only [Φ] at h
      rw [ENNReal.ofReal_of_nonpos h, zero_mul, zero_mul]
    · gcongr
      have := left_measure_le_of_levyProkhorovEDist_lt h hS
      rwa [hεε] at this
  · have hmeas : Measurable fun f => ENNReal.ofReal (Φ f) * κ (bu_pt c f) (Metric.thickening ε S) :=
      hΦm.mul ((κ.measurable_coe hT).comp (bu_measurable_pt c))
    rw [lcv_mix hpos hM hκ ha hF hF0 hFs hT, ← lintegral_mul_const _ hΦm,
      ← lintegral_mul_const _ hΦm, ← lintegral_add_left hmeas]
    refine lintegral_mono fun f => ?_
    rcases hcase f with h | h
    · simp only [Φ] at h
      rw [ENNReal.ofReal_of_nonpos h, zero_mul, zero_mul, zero_mul, add_zero]
    · rw [← mul_add]
      gcongr
      have := right_measure_le_of_levyProkhorovEDist_lt h hS
      rwa [hεε] at this


/-- Signed distance-like margin of `z` inside the box `[a1,a2] × [b1,b2]`. -/
def lcv_d (a1 a2 b1 b2 : ℝ) (z : ℝ × ℝ) : ℝ :=
  min (min (z.1 - a1) (a2 - z.1)) (min (z.2 - b1) (b2 - z.2))

lemma lcv_d_lip (a1 a2 b1 b2 : ℝ) (z w : ℝ × ℝ) :
    |lcv_d a1 a2 b1 b2 z - lcv_d a1 a2 b1 b2 w| ≤ dist z w := by
  have h1 : |z.1 - w.1| ≤ dist z w := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have h2 : |z.2 - w.2| ≤ dist z w := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
  unfold lcv_d
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_) <;>
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show z.1 - a1 - (w.1 - a1) = z.1 - w.1 by ring]; exact h1
  · rw [show a2 - z.1 - (a2 - w.1) = -(z.1 - w.1) by ring, abs_neg]; exact h1
  · rw [show z.2 - b1 - (w.2 - b1) = z.2 - w.2 by ring]; exact h2
  · rw [show b2 - z.2 - (b2 - w.2) = -(z.2 - w.2) by ring, abs_neg]; exact h2

lemma lcv_d_pos {a1 a2 b1 b2 : ℝ} {z : ℝ × ℝ} (h : 0 < lcv_d a1 a2 b1 b2 z) :
    z ∈ Icc a1 a2 ×ˢ Icc b1 b2 := by
  unfold lcv_d at h
  simp only [lt_min_iff] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma lcv_d_inner {a1 a2 b1 b2 a1' a2' b1' b2' m : ℝ} {z : ℝ × ℝ}
    (ha1 : a1' + m ≤ a1) (ha2 : a2 + m ≤ a2') (hb1 : b1' + m ≤ b1) (hb2 : b2 + m ≤ b2')
    (hz : z ∈ Icc a1 a2 ×ˢ Icc b1 b2) : m ≤ lcv_d a1' a2' b1' b2' z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  unfold lcv_d
  simp only [le_min_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Cutoff `G · min 1 (d⁺ / m)`. -/
def lcv_cut (G m d : ℝ) : ℝ := G * min 1 (max 0 d / m)

lemma lcv_cut_lip {G m : ℝ} (hG : 0 ≤ G) (hm : 0 < m) (x y : ℝ) :
    |lcv_cut G m x - lcv_cut G m y| ≤ G / m * |x - y| := by
  have h1 : |min 1 (max 0 x / m) - min 1 (max 0 y / m)| ≤ |x - y| / m := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, ← sub_div, abs_div, abs_of_pos hm]
    refine max_le (by positivity) ((div_le_div_iff_of_pos_right hm).2 ?_)
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]; exact max_le (abs_nonneg _) le_rfl
  unfold lcv_cut
  calc |G * min 1 (max 0 x / m) - G * min 1 (max 0 y / m)|
      = G * |min 1 (max 0 x / m) - min 1 (max 0 y / m)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hG]
    _ ≤ G * (|x - y| / m) := mul_le_mul_of_nonneg_left h1 hG
    _ = G / m * |x - y| := by ring

lemma lcv_cut_nonneg {G m : ℝ} (hG : 0 ≤ G) (hm : 0 < m) (x : ℝ) : 0 ≤ lcv_cut G m x :=
  mul_nonneg hG (le_min zero_le_one (div_nonneg (le_max_left _ _) hm.le))

lemma lcv_cut_le {G m : ℝ} (hG : 0 ≤ G) (x : ℝ) : lcv_cut G m x ≤ G := by
  unfold lcv_cut
  calc G * min 1 (max 0 x / m) ≤ G * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hG
    _ = G := mul_one G

lemma lcv_cut_pos {G m x : ℝ} (h : 0 < lcv_cut G m x) : 0 < x := by
  by_contra hx
  push Not at hx
  unfold lcv_cut at h
  rw [max_eq_left hx, zero_div, min_eq_right zero_le_one, mul_zero] at h
  exact lt_irrefl _ h

lemma lcv_cut_eq {G m x : ℝ} (hm : 0 < m) (h : m ≤ x) : lcv_cut G m x = G := by
  unfold lcv_cut
  have : 1 ≤ max 0 x / m := by
    rw [le_div_iff₀ hm, one_mul]; exact h.trans (le_max_right _ _)
  rw [min_eq_left this, mul_one]

set_option linter.unusedVariables false in
theorem lcv_weight {G ζ m0 V q : ℝ} (hG : 0 ≤ G) (hζ : 0 < ζ) (hm0 : 0 < m0) (hV : 0 < V)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (a1 a2 b1 b2 a1' a2' b1' b2' : ℝ),
      0 ≤ a1' → a1' + m0 ≤ a1 → a1 ≤ a2 → a2 + m0 ≤ a2' → a2' ≤ 1 →
      0 ≤ b1' → b1' + m0 ≤ b1 → b1 ≤ b2 → b2 + m0 ≤ b2' → b2' ≤ V →
      ∀ {ι : Type} (pz : ι → ℝ × ℝ) (R : Set ι) (g : ι → ℝ),
        (∀ i, 0 ≤ g i) →
        (∀ i ∈ R, pz i ∈ Set.Icc a1' a2' ×ˢ Set.Icc b1' b2' → g i ≤ G) →
        (∀ i ∈ R, ∀ j ∈ R, pz i ∈ Set.Icc a1' a2' ×ˢ Set.Icc b1' b2' →
          pz j ∈ Set.Icc a1' a2' ×ˢ Set.Icc b1' b2' → dist (pz i) (pz j) ≤ ζ → (1 - q) * g j ≤ g i) →
        ∃ F : ℝ × ℝ → ℝ, (∀ z, 0 ≤ F z) ∧ (∀ z, F z ≤ G) ∧
          (∀ z w, |F z - F w| ≤ L * dist z w) ∧
          (∀ z, 0 < F z → z ∈ Set.Icc a1' a2' ×ˢ Set.Icc b1' b2') ∧
          (∀ i ∈ R, pz i ∈ Set.Icc a1 a2 ×ˢ Set.Icc b1 b2 → (1 - q) * g i ≤ F (pz i)) ∧
          (∀ i ∈ R, (1 - q) * F (pz i) ≤ g i) := by
  set K : ℝ := G / ζ with hK
  have hK0 : 0 ≤ K := div_nonneg hG hζ.le
  have hKζ : K * ζ = G := by rw [hK]; field_simp
  refine ⟨K + G / m0, add_nonneg hK0 (div_nonneg hG hm0.le), ?_⟩
  intro a1 a2 b1 b2 a1' a2' b1' b2' ha1' ha1 ha12 ha2 ha2' hb1' hb1 hb12 hb2 hb2' ι pz R g
    hg0 hgG hgq
  set B' : Set (ℝ × ℝ) := Set.Icc a1' a2' ×ˢ Set.Icc b1' b2' with hB'
  set T : ℝ × ℝ → Set ℝ := fun z =>
    insert 0 {y | ∃ k ∈ R, pz k ∈ B' ∧ y = g k - K * dist z (pz k)} with hT
  have hTne : ∀ z, (T z).Nonempty := fun z => ⟨0, mem_insert _ _⟩
  have hTle : ∀ z, ∀ y ∈ T z, y ≤ G := by
    intro z y hy
    rcases hy with rfl | ⟨k, hk, hkB, rfl⟩
    · exact hG
    · have := mul_nonneg hK0 (dist_nonneg (x := z) (y := pz k))
      linarith [hgG k hk hkB]
  have hTbdd : ∀ z, BddAbove (T z) := fun z => ⟨G, hTle z⟩
  set h : ℝ × ℝ → ℝ := fun z => sSup (T z) with hh
  have hh0 : ∀ z, 0 ≤ h z := fun z => le_csSup (hTbdd z) (mem_insert _ _)
  have hhG : ∀ z, h z ≤ G := fun z => csSup_le (hTne z) (hTle z)
  have hhlip : ∀ z w, h z ≤ h w + K * dist z w := by
    intro z w
    refine csSup_le (hTne z) fun y hy => ?_
    have hd := mul_nonneg hK0 (dist_nonneg (x := z) (y := w))
    rcases hy with rfl | ⟨k, hk, hkB, rfl⟩
    · linarith [hh0 w]
    · have hmem : g k - K * dist w (pz k) ∈ T w := Or.inr ⟨k, hk, hkB, rfl⟩
      have h1 := le_csSup (hTbdd w) hmem
      have h2 : dist w (pz k) ≤ dist w z + dist z (pz k) := dist_triangle _ _ _
      have h3 : K * dist w (pz k) ≤ K * dist w z + K * dist z (pz k) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 hK0
      rw [dist_comm w z] at h3
      show g k - K * dist z (pz k) ≤ h w + K * dist z w
      linarith
  have hhabs : ∀ z w, |h z - h w| ≤ K * dist z w := by
    intro z w
    refine abs_sub_le_iff.2 ⟨by linarith [hhlip z w], ?_⟩
    have := hhlip w z; rw [dist_comm] at this; linarith
  have hq : 0 < 1 - q := by linarith
  -- upper bound of `h` at points of the outer box
  have hhup : ∀ i ∈ R, pz i ∈ B' → (1 - q) * h (pz i) ≤ g i := by
    intro i hi hiB
    have : h (pz i) ≤ g i / (1 - q) := by
      refine csSup_le (hTne _) fun y hy => ?_
      rcases hy with rfl | ⟨k, hk, hkB, rfl⟩
      · exact div_nonneg (hg0 i) hq.le
      · rw [le_div_iff₀ hq]
        by_cases hd : dist (pz i) (pz k) ≤ ζ
        · have h1 := hgq i hi k hk hiB hkB hd
          have h2 := mul_nonneg hK0 (dist_nonneg (x := pz i) (y := pz k))
          have h3 : (g k - K * dist (pz i) (pz k)) * (1 - q) ≤ g k * (1 - q) :=
            mul_le_mul_of_nonneg_right (by linarith) hq.le
          linarith
        · push Not at hd
          have h1 : K * ζ ≤ K * dist (pz i) (pz k) := mul_le_mul_of_nonneg_left hd.le hK0
          have h2 : g k - K * dist (pz i) (pz k) ≤ 0 := by linarith [hgG k hk hkB]
          have h3 := mul_nonpos_of_nonpos_of_nonneg h2 hq.le
          linarith [hg0 i]
    rw [le_div_iff₀ hq] at this; linarith
  set c : ℝ × ℝ → ℝ := fun z => lcv_cut G m0 (lcv_d a1' a2' b1' b2' z) with hc
  refine ⟨fun z => min (h z) (c z), fun z => le_min (hh0 z) (lcv_cut_nonneg hG hm0 _),
    fun z => (min_le_left _ _).trans (hhG z), ?_, ?_, ?_, ?_⟩
  · intro z w
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · have := mul_nonneg (div_nonneg hG hm0.le) (dist_nonneg (x := z) (y := w))
      have h1 := hhabs z w
      rw [add_mul]; linarith
    · have h1 := lcv_cut_lip hG hm0 (lcv_d a1' a2' b1' b2' z) (lcv_d a1' a2' b1' b2' w)
      have h2 := mul_le_mul_of_nonneg_left (lcv_d_lip a1' a2' b1' b2' z w)
        (div_nonneg hG hm0.le)
      have h3 := mul_nonneg hK0 (dist_nonneg (x := z) (y := w))
      show |c z - c w| ≤ _
      rw [add_mul]; linarith
  · intro z hz
    exact lcv_d_pos (lcv_cut_pos (lt_of_lt_of_le hz (min_le_right _ _)))
  · intro i hi hiB
    have hiB' : pz i ∈ B' := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hiB
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hci : c (pz i) = G := lcv_cut_eq hm0 (lcv_d_inner ha1 ha2 hb1 hb2 hiB)
    have hmem : g i - K * dist (pz i) (pz i) ∈ T (pz i) := Or.inr ⟨i, hi, hiB', rfl⟩
    rw [dist_self, mul_zero, sub_zero] at hmem
    have h1 : g i ≤ h (pz i) := le_csSup (hTbdd _) hmem
    have h2 : (1 - q) * g i ≤ g i := by nlinarith [hg0 i]
    show (1 - q) * g i ≤ min (h (pz i)) (c (pz i))
    rw [hci]
    exact le_min (h2.trans h1) (h2.trans (hgG i hi hiB'))
  · intro i hi
    by_cases hiB : pz i ∈ B'
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hq.le).trans (hhup i hi hiB)
    · have hle : min (h (pz i)) (c (pz i)) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hiB (lcv_d_pos (lcv_cut_pos (lt_of_lt_of_le hpos (min_le_right _ _))))
      have := mul_nonpos_of_nonneg_of_nonpos hq.le hle
      show (1 - q) * min (h (pz i)) (c (pz i)) ≤ g i
      linarith [hg0 i]

lemma lcv_continuous_of_lip {F : ℝ × ℝ → ℝ} {L : ℝ} (hF : ∀ z w, |F z - F w| ≤ L * dist z w) :
    Continuous F := by
  have hL : ∀ z w, dist (F z) (F w) ≤ max L 0 * dist z w := fun z w => by
    rw [Real.dist_eq]
    exact (hF z w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨max L 0, le_max_right _ _⟩) hL).continuous

open Sheffield AO
open Sheffield.Proved.VC (shiftBy)

/-! ### Discrete path facts -/

/-- `Zⁿ|_{[0,1]}` in forward time, as a point of `PathU`. -/
def lcv_Zn (n : ℕ) (X : Seq) : PathU := ep_fwd (negHalf (refl (ZnPath n X 1)))

lemma lcv_Zn_apply {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (s : Set.Icc (0 : ℝ) 1) :
    lcv_Zn n X s = (√(n : ℝ))⁻¹ • linInterp (Dint X) (n * (s : ℝ)) := by
  show negHalf (refl (ZnPath n X 1)) (lcPt s) = _
  rw [negHalf_apply, refl_apply, ZnPath_apply n hn X hX 1]
  congr 3
  show (-(rhoN (lcPt s) : ℝ)) = s
  rw [coe_rhoN, coe_lcPt s.2.1 s.2.2, min_eq_left (by linarith [s.2.1]), neg_neg]

lemma lcv_dint {n : ℕ} {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n) (hn : 1 ≤ n)
    {j : ℕ} (hj : j ≤ n) (b : Burger) :
    crd b (Dint X (j : ℤ)) = cB (window X 1 j) b := by
  rw [KR.crd_Dint]
  exact Dm_boundsO hX b j (noOrd_mono X hj (hI n hn le_rfl))

lemma lcv_dint_eq {n : ℕ} {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n) (hn : 1 ≤ n)
    {j : ℕ} (hj : j ≤ n) :
    Dint X (j : ℤ) = ((cB (window X 1 j) .H : ℝ), (cB (window X 1 j) .C : ℝ)) := by
  ext
  · exact lcv_dint hX hI hn hj .H
  · exact lcv_dint hX hI hn hj .C

/-- `linInterp` only depends on the values on `[0, K]` for `t ∈ [0, K]`. -/
lemma lcv_linInterp_congr {a a' : ℤ → ℝ × ℝ} {K : ℕ}
    (h : ∀ j : ℕ, j ≤ K → a j = a' j) {t : ℝ} (ht0 : 0 ≤ t) (htK : t ≤ K) :
    linInterp a t = linInterp a' t := by
  unfold linInterp
  have hf0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 ht0
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hf0
  have hjK : j ≤ K := by
    have : (⌊t⌋ : ℝ) ≤ K := (Int.floor_le t).trans htK
    rw [hj] at this; exact_mod_cast this
  rw [hj, h j hjK]
  rcases lt_or_eq_of_le hjK with hlt | heq
  · have : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, h (j + 1) hlt]
  · have hfr : Int.fract t = 0 := by
      have h1 : (j : ℝ) ≤ t := by
        have := Int.floor_le t; rw [hj] at this; exact_mod_cast this
      have : t = j := le_antisymm (by rw [heq]; exact htK) h1
      rw [this]; exact Int.fract_natCast j
    rw [hfr]; simp

/-- The stopped discrete path `Zⁿ(· ∧ K/n)`. -/
def lcv_Phi (n m : ℕ) (X : Seq) : PathU := stopAt ((KH X n m : ℝ) / n) (lcv_Zn n X)

/-- The no-flex event. -/
def lcv_NF : Set Seq := {X | ∀ k, Y X k ≠ .flex}

lemma lcv_NF_ae (p : unitInterval) : (mu p) lcv_NFᶜ = 0 := by
  have := ae_noflex p
  rw [ae_iff] at this
  simpa [lcv_NF, compl_ofPred] using this

/-- `Zⁿ(· ∧ K/n)` is determined by the realization `x = X_1 … X_K` on `{I > n}`. -/
lemma lcv_Phi_congr {n m : ℕ} (hn : 1 ≤ n) {x : List Sym} {X X' : Seq}
    (hX : X ∈ AK n m x ∩ Igt n ∩ lcv_NF) (hX' : X' ∈ AK n m x ∩ Igt n ∩ lcv_NF) :
    lcv_Phi n m X = lcv_Phi n m X' := by
  obtain ⟨⟨⟨hK, hC⟩, hI⟩, hF⟩ := hX
  obtain ⟨⟨⟨hK', hC'⟩, hI'⟩, hF'⟩ := hX'
  have hKn : KH X n m ≤ n := (ep_KH_le X n m).trans (Nat.sub_le _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hwin : ∀ j : ℕ, j ≤ x.length → window X 1 j = window X' 1 j := by
    intro j hj
    apply window_congr_Icc
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
    have hk : k < x.length := by omega
    rw [hC k hk, hC' k hk]
  have hD : ∀ j : ℕ, j ≤ x.length → Dint X (j : ℤ) = Dint X' (j : ℤ) := by
    intro j hj
    have hjn : j ≤ n := by omega
    rw [lcv_dint_eq hF hI hn hjn, lcv_dint_eq hF' hI' hn hjn, hwin j hj]
  ext1 r
  simp only [lcv_Phi, stopAt, ContinuousMap.comp_apply]
  rw [hK, hK', lcv_Zn_apply hn hF, lcv_Zn_apply hn hF']
  congr 1
  apply lcv_linInterp_congr (K := x.length) hD
  · have : 0 ≤ ((at01 (min (r : ℝ) ((x.length : ℝ) / n)) : Set.Icc (0 : ℝ) 1) : ℝ) :=
      (at01 _).2.1
    exact mul_nonneg (Nat.cast_nonneg _) this
  · have h1 : ((at01 (min (r : ℝ) ((x.length : ℝ) / n)) : Set.Icc (0 : ℝ) 1) : ℝ) ≤
        (x.length : ℝ) / n := by
      have hm0 : 0 ≤ min (r : ℝ) ((x.length : ℝ) / n) := le_min r.2.1 (by positivity)
      have hm1 : min (r : ℝ) ((x.length : ℝ) / n) ≤ 1 := (min_le_left _ _).trans r.2.2
      rw [at01_val hm0 hm1]; exact min_le_right _ _
    calc (n : ℝ) * _ ≤ n * ((x.length : ℝ) / n) := mul_le_mul_of_nonneg_left h1 hn0.le
      _ = x.length := by field_simp

/-- Each fill removes at most one burger. -/
lemma lcv_foldl_fill_ge (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cB s b ≤ cB (os.foldl Reduced.fill s) b + os.length := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.length_cons]
    have := ih (s.fill o)
    rcases XA.fill_cases s o with ⟨y, _hy1, _hy2, hc⟩ | ⟨_hz1, _hz2, hb⟩
    · have := hc b; split_ifs at this <;> omega
    · have : cB (s.fill o) b = cB s b := by unfold cB; rw [hb]
      omega

lemma lcv_cB_concatR_ge (r t : Reduced) (b : Burger) :
    cB r b ≤ cB (concatR r t) b + t.length := by
  have := lcv_foldl_fill_ge b t.orders r
  have e : cB (concatR r t) b = cB (t.orders.foldl Reduced.fill r) b + cB t b := by
    simp only [concatR, cB, List.count_append]
  unfold Reduced.length
  omega

lemma lcv_cB_concatR_le' (r t : Reduced) (b : Burger) :
    cB (concatR r t) b ≤ cB r b + t.length := by
  have := cB_concatR_le r t b
  have : cB t b ≤ t.burgers.length := List.count_le_length
  unfold Reduced.length; omega

/-- Burger counts of `X(1,j)` and `X(1,K)` differ by at most `|X(K+1,j)|`. -/
lemma lcv_cB_diff (X : Seq) {K j : ℕ} (hKj : K ≤ j) (b : Burger) :
    |(cB (window X 1 j) b : ℝ) - cB (window X 1 K) b| ≤ (window X ((K : ℤ) + 1) j).length := by
  have hw := window_concatR X (a := 1) (c := (K : ℤ)) (t := (j : ℤ)) (by omega) (by omega)
  have h1 := lcv_cB_concatR_ge (window X 1 K) (window X ((K : ℤ) + 1) j) b
  have h2 := lcv_cB_concatR_le' (window X 1 K) (window X ((K : ℤ) + 1) j) b
  rw [← hw] at h1 h2
  rw [abs_le]
  constructor
  · have : (cB (window X 1 K) b : ℝ) ≤ cB (window X 1 j) b +
        (window X ((K : ℤ) + 1) j).length := by exact_mod_cast h1
    linarith
  · have : (cB (window X 1 j) b : ℝ) ≤ cB (window X 1 K) b +
        (window X ((K : ℤ) + 1) j).length := by exact_mod_cast h2
    linarith

lemma lcv_abs_crd_le {z w : ℝ × ℝ} {R : ℝ} (h1 : |z.1 - w.1| ≤ R) (h2 : |z.2 - w.2| ≤ R) :
    dist z w ≤ R := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le h1 h2

/-- After `K/n`, `Zⁿ` stays within `R/√n` of `Zⁿ(K/n)` on `FSupEv n K R`. -/
lemma lcv_dist_Phi {n m : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : X ∈ Igt n ∩ lcv_NF) {R : ℝ}
    (hR : 0 ≤ R) (hS : X ∈ FSupEv n (KH X n m) R) :
    dist (lcv_Zn n X) (lcv_Phi n m X) ≤ R / √(n : ℝ) := by
  obtain ⟨hI, hF⟩ := hX
  set K := KH X n m with hKdef
  have hKn : K ≤ n := (ep_KH_le X n m).trans (Nat.sub_le _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  -- lattice differences
  have hlat : ∀ j : ℕ, K ≤ j → j ≤ n → dist (Dint X (j : ℤ)) (Dint X (K : ℤ)) ≤ R := by
    intro j hKj hjn
    rw [lcv_dint_eq hF hI hn hjn, lcv_dint_eq hF hI hn hKn]
    have hw : ((window X ((K : ℤ) + 1) j).length : ℝ) ≤ R := by
      rcases eq_or_lt_of_le hKj with rfl | hlt
      · have := window_len_le X ((K : ℤ) + 1) K
        have h0 : (window X ((K : ℤ) + 1) K).length = 0 := by
          have : ((K : ℤ) - ((K : ℤ) + 1) + 1).toNat = 0 := by omega
          omega
        rw [h0]; simpa using hR
      · exact hS j (Finset.mem_Icc.2 ⟨hlt, hjn⟩)
    exact lcv_abs_crd_le ((lcv_cB_diff X hKj .H).trans hw) ((lcv_cB_diff X hKj .C).trans hw)
  refine (ContinuousMap.dist_le (by positivity)).2 fun r => ?_
  simp only [lcv_Phi, stopAt, ContinuousMap.comp_apply]
  rw [lcv_Zn_apply hn hF, lcv_Zn_apply hn hF]
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have hm0 : 0 ≤ min (r : ℝ) ((K : ℝ) / n) := le_min r.2.1 (by positivity)
  have hm1 : min (r : ℝ) ((K : ℝ) / n) ≤ 1 := (min_le_left _ _).trans r.2.2
  change dist (linInterp (Dint X) ((n : ℝ) * r))
    (linInterp (Dint X) ((n : ℝ) * ((at01 (min (r : ℝ) ((K : ℝ) / n)) : Set.Icc (0 : ℝ) 1) : ℝ)))
      ≤ R
  rw [at01_val hm0 hm1]
  by_cases hr : (r : ℝ) ≤ (K : ℝ) / n
  · rw [min_eq_left hr, dist_self]; exact hR
  · push Not at hr
    rw [min_eq_right hr.le, show (n : ℝ) * ((K : ℝ) / n) = (K : ℤ) by push_cast; field_simp]
    have hlin : linInterp (Dint X) ((K : ℤ) : ℝ) = Dint X K := by
      simp [linInterp]
    rw [hlin]
    set t := (n : ℝ) * r with ht
    have htK : (K : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_left hr.le hn0.le
      rw [show (n : ℝ) * ((K : ℝ) / n) = K by field_simp] at this; exact this
    have htn : t ≤ n := by
      have := mul_le_mul_of_nonneg_left r.2.2 hn0.le; rw [mul_one] at this; exact this
    have hf0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 (le_trans (Nat.cast_nonneg _) htK)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hf0
    have hKj : K ≤ j := by
      have : (K : ℤ) ≤ ⌊t⌋ := Int.le_floor.2 (by exact_mod_cast htK)
      omega
    have hjn : j ≤ n := by
      have : (⌊t⌋ : ℝ) ≤ n := (Int.floor_le t).trans htn
      rw [hj] at this; exact_mod_cast this
    unfold linInterp
    rw [hj]
    set f := Int.fract t
    have hf0' : 0 ≤ f := Int.fract_nonneg t
    have hf1 : f < 1 := Int.fract_lt_one t
    have hA := hlat j hKj hjn
    -- second point
    have hB : f * dist (Dint X ((j : ℤ) + 1)) (Dint X K) ≤ f * R := by
      rcases lt_or_eq_of_le hjn with hlt | heq
      · have := hlat (j + 1) (by omega) hlt
        rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left this hf0'
      · have hfz : f = 0 := by
          have h1 : (j : ℝ) ≤ t := by
            have := Int.floor_le t; rw [hj] at this; exact_mod_cast this
          have : t = j := le_antisymm (by rw [heq]; exact htn) h1
          simp only [f, this, Int.fract_natCast]
        rw [hfz]; simp
    have hsplit : (1 - f) • Dint X (j : ℤ) + f • Dint X ((j : ℤ) + 1) - Dint X K =
        (1 - f) • (Dint X (j : ℤ) - Dint X K) + f • (Dint X ((j : ℤ) + 1) - Dint X K) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [dist_eq_norm, hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_nonneg hf0', ← dist_eq_norm, ← dist_eq_norm]
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 - f)
    nlinarith

/-! ### Sums over realizations of `X_1 … X_K` -/

lemma lcv_NF_meas : MeasurableSet lcv_NF := by
  have : lcv_NF = ⋂ k : ℤ, (fun X : Seq => Y X k) ⁻¹' {Sym.flex}ᶜ := by
    ext X; simp [lcv_NF]
  rw [this]
  exact MeasurableSet.iInter fun k =>
    (Sheffield.Proved.Var.measurable_Y k) (measurableSet_singleton _).compl

lemma lcv_pref_AK {n m : ℕ} {x : List Sym} {X : Seq} (hX : X ∈ AK n m x) :
    pref X (KH X n m) = x := by
  obtain ⟨hK, hC⟩ := hX
  apply List.ext_getElem
  · rw [pref_length, hK]
  · intro i h1 h2
    rw [← hC i h2]
    simp [pref]

lemma lcv_mem_AK_pref (X : Seq) (n m : ℕ) : X ∈ AK n m (pref X (KH X n m)) :=
  ⟨by rw [pref_length], mem_Cyl_pref X _⟩

/-- `AK` restricted to nonempty realizations. -/
def lcv_AKp (n m : ℕ) (x : List Sym) : Set Seq := {X | 0 < x.length ∧ X ∈ AK n m x}

lemma lcv_AKp_meas (n m : ℕ) (x : List Sym) : MeasurableSet (lcv_AKp n m x) := by
  by_cases hx : 0 < x.length
  · have : lcv_AKp n m x = AK n m x := by ext X; simp [lcv_AKp, hx]
    rw [this]; exact measurableSet_AK hx
  · have : lcv_AKp n m x = ∅ := by ext X; simp [lcv_AKp, hx]
    rw [this]; exact MeasurableSet.empty

lemma lcv_AKp_disj (n m : ℕ) : Pairwise (Function.onFun Disjoint (lcv_AKp n m)) := by
  intro x y hxy
  refine Set.disjoint_left.2 fun X hx hy => hxy (AK_disj hx.2 hy.2)

lemma lcv_iUnion_AKp (n m : ℕ) : (⋃ x, lcv_AKp n m x) = {X | 1 ≤ KH X n m} := by
  ext X
  simp only [Set.mem_iUnion, lcv_AKp, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, hX⟩; rw [hX.1]; exact hx
  · intro h
    exact ⟨pref X (KH X n m), by rw [pref_length]; exact h, lcv_mem_AK_pref X n m⟩

lemma lcv_K1_meas (n m : ℕ) : MeasurableSet {X : Seq | 1 ≤ KH X n m} := by
  rw [← lcv_iUnion_AKp]; exact MeasurableSet.iUnion fun x => lcv_AKp_meas n m x

lemma lcv_lintegral_sum (μ : Measure Seq) (n m : ℕ) {T : Set Seq} (hT : MeasurableSet T)
    (H : Seq → ℝ≥0∞) :
    ∫⁻ X in T ∩ {X | 1 ≤ KH X n m}, H X ∂μ = ∑' x, ∫⁻ X in T ∩ lcv_AKp n m x, H X ∂μ := by
  rw [← lcv_iUnion_AKp, Set.inter_iUnion]
  exact lintegral_iUnion (fun x => hT.inter (lcv_AKp_meas n m x))
    (fun x y hxy => Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (lcv_AKp_disj n m hxy)) H

lemma lcv_measure_sum (μ : Measure Seq) (n m : ℕ) {T : Set Seq} (hT : MeasurableSet T) :
    μ (T ∩ {X | 1 ≤ KH X n m}) = ∑' x, μ (T ∩ lcv_AKp n m x) := by
  have := lcv_lintegral_sum μ n m hT (fun _ => 1)
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at this
  exact this

/-- The measurable version of `Zⁿ(· ∧ K/n)` (`lcv_Γ ∘ Ψ_u ∘ Zⁿ`). -/
def lcv_PhiM (n m : ℕ) (X : Seq) : PathU :=
  lcv_Γ (lcPsi ((m : ℝ) / √(n : ℝ)) (negHalf (refl (ZnPath n X 1))))

lemma measurable_lcv_PhiM (n m : ℕ) : Measurable (lcv_PhiM n m) :=
  measurable_lcv_Γ.comp ((measurable_lcPsi _).comp (measurable_negZnR n))

lemma lcv_PhiM_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Seq} (hX : X ∈ Igt n ∩ lcv_NF) :
    lcv_PhiM n m X = lcv_Phi n m X := by
  unfold lcv_PhiM
  rw [← lc_triple_eq hn hm hX.2 hX.1]
  rfl

lemma lcv_le_of_sub_null {μ : Measure Seq} {s t N : Set Seq} (h : s ⊆ t ∪ N) (hN : μ N = 0) :
    μ s ≤ μ t :=
  (measure_mono h).trans ((measure_union_le t N).trans (by rw [hN, add_zero]))

lemma lcv_ae_NF (p : unitInterval) : ∀ᵐ X ∂(mu p), X ∈ lcv_NF := by
  filter_upwards [ae_noflex p] with X hX using hX

/-- The dichotomy: on `AK x ∩ {I > n}` (no flex), `Zⁿ(· ∧ K/n)` is constant. -/
lemma lcv_dich {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (x : List Sym) (B : Set PathU) :
    (lcv_AKp n m x ∩ Igt n ∩ lcv_NF ⊆ lcv_PhiM n m ⁻¹' B) ∨
      (lcv_AKp n m x ∩ Igt n ∩ lcv_NF ∩ lcv_PhiM n m ⁻¹' B = ∅) := by
  by_cases h : ∃ X0, X0 ∈ lcv_AKp n m x ∩ Igt n ∩ lcv_NF ∩ lcv_PhiM n m ⁻¹' B
  · left
    obtain ⟨X0, ⟨⟨⟨hx0, hA0⟩, hI0⟩, hF0⟩, hB0⟩ := h
    intro X ⟨⟨⟨_, hA⟩, hI⟩, hF⟩
    show lcv_PhiM n m X ∈ B
    rw [lcv_PhiM_eq hn hm ⟨hI, hF⟩, lcv_Phi_congr hn ⟨⟨hA, hI⟩, hF⟩ ⟨⟨hA0, hI0⟩, hF0⟩,
      ← lcv_PhiM_eq hn hm ⟨hI0, hF0⟩]
    exact hB0
  · right
    push Not at h
    exact Set.eq_empty_of_forall_notMem h

/-- **The Bayes comparison over realizations.** -/
theorem lcv_bayes (p : unitInterval) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {E : Set Seq}
    (hEm : MeasurableSet E) (hEI : E ⊆ Igt n) {wf : Seq → ℝ} (hwf : Measurable wf)
    (Fw : List Sym → ℝ) (Gd : List Sym → Prop) {q : ℝ}
    (hwx : ∀ x, ∀ X ∈ lcv_AKp n m x ∩ Igt n ∩ lcv_NF, wf X = Fw x)
    (hw0 : ∀ X ∈ Igt n ∩ lcv_NF, KH X n m = 0 → wf X = 0)
    (h1 : ∀ x, 0 < x.length → Gd x → ENNReal.ofReal (1 - q) * mu p (E ∩ AK n m x) * mu p (Igt n) ≤
      ENNReal.ofReal (Fw x) * mu p (AK n m x ∩ Igt n) * mu p E)
    (h2 : ∀ x, 0 < x.length → ENNReal.ofReal (1 - q) * ENNReal.ofReal (Fw x) *
      mu p (AK n m x ∩ Igt n) * mu p E ≤ mu p (E ∩ AK n m x) * mu p (Igt n))
    {B : Set PathU} (hB : MeasurableSet B) :
    ENNReal.ofReal (1 - q) * mu p (E ∩ lcv_PhiM n m ⁻¹' B ∩ ⋃ x ∈ {x | Gd x}, lcv_AKp n m x) *
        mu p (Igt n) ≤
      mu p E * ∫⁻ X in Igt n, (lcv_PhiM n m ⁻¹' B).indicator (fun X => ENNReal.ofReal (wf X)) X
        ∂(mu p) ∧
    ENNReal.ofReal (1 - q) * mu p E * ∫⁻ X in Igt n,
        (lcv_PhiM n m ⁻¹' B).indicator (fun X => ENNReal.ofReal (wf X)) X ∂(mu p) ≤
      mu p (E ∩ lcv_PhiM n m ⁻¹' B) * mu p (Igt n) := by
  classical
  set μ := mu p
  set I := Igt n
  set Φ := lcv_PhiM n m
  have hI := measurableSet_Igt n
  have hΦB : MeasurableSet (Φ ⁻¹' B) := measurable_lcv_PhiM n m hB
  set H : Seq → ℝ≥0∞ := (Φ ⁻¹' B).indicator (fun X => ENNReal.ofReal (wf X)) with hH
  have hNF := lcv_NF_ae p
  have hae := lcv_ae_NF p
  -- the integral lives on `{K ≥ 1}`
  have hHK : ∫⁻ X in I, H X ∂μ = ∫⁻ X in I ∩ {X | 1 ≤ KH X n m}, H X ∂μ := by
    have hsplit : I = (I ∩ {X | 1 ≤ KH X n m}) ∪ (I ∩ {X | 1 ≤ KH X n m}ᶜ) :=
      (Set.inter_union_compl I _).symm
    conv_lhs => rw [hsplit]
    rw [lintegral_union (hI.inter (lcv_K1_meas n m).compl)
      (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right)]
    have : ∫⁻ X in I ∩ {X | 1 ≤ KH X n m}ᶜ, H X ∂μ = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ X in I ∩ {X | 1 ≤ KH X n m}ᶜ, H X ∂μ ≤ ∫⁻ _ in I ∩ {X | 1 ≤ KH X n m}ᶜ, 0 ∂μ := by
            refine setLIntegral_mono_ae aemeasurable_const ?_
            filter_upwards [hae] with X hX hXs
            have hK : KH X n m = 0 := by
              have := hXs.2; simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at this; omega
            show (Φ ⁻¹' B).indicator (fun X => ENNReal.ofReal (wf X)) X ≤ 0
            rw [Set.indicator_apply]
            split_ifs <;> simp [hw0 X ⟨hXs.1, hX⟩ hK]
        _ = 0 := lintegral_zero
    rw [this, add_zero]
  -- the termwise integrals
  have hterm : ∀ x, 0 < x.length →
      ((lcv_AKp n m x ∩ I ∩ lcv_NF ⊆ Φ ⁻¹' B) →
        ∫⁻ X in I ∩ lcv_AKp n m x, H X ∂μ = ENNReal.ofReal (Fw x) * μ (AK n m x ∩ I)) ∧
      ((lcv_AKp n m x ∩ I ∩ lcv_NF ∩ Φ ⁻¹' B = ∅) → ∫⁻ X in I ∩ lcv_AKp n m x, H X ∂μ = 0) := by
    intro x hx
    have hAK : lcv_AKp n m x = AK n m x := by ext X; simp [lcv_AKp, hx]
    have hm' := hI.inter (lcv_AKp_meas n m x)
    constructor
    · intro hsub
      rw [setLIntegral_congr_fun_ae hm' (g := fun _ => ENNReal.ofReal (Fw x)), setLIntegral_const,
        hAK, Set.inter_comm]
      filter_upwards [hae] with X hX hXs
      have hmem : X ∈ lcv_AKp n m x ∩ I ∩ lcv_NF := ⟨⟨hXs.2, hXs.1⟩, hX⟩
      simp only [hH, Set.indicator_of_mem (hsub hmem), hwx x X hmem]
    · intro hemp
      rw [setLIntegral_congr_fun_ae hm' (g := fun _ => 0), lintegral_zero]
      filter_upwards [hae] with X hX hXs
      have hmem : X ∈ lcv_AKp n m x ∩ I ∩ lcv_NF := ⟨⟨hXs.2, hXs.1⟩, hX⟩
      have hnot : X ∉ Φ ⁻¹' B := fun h => by
        have : X ∈ lcv_AKp n m x ∩ I ∩ lcv_NF ∩ Φ ⁻¹' B := ⟨hmem, h⟩
        rw [hemp] at this; exact this
      simp only [hH, Set.indicator_of_notMem hnot]
  have hsumI : ∫⁻ X in I, H X ∂μ = ∑' x, ∫⁻ X in I ∩ lcv_AKp n m x, H X ∂μ := by
    rw [hHK]; exact lcv_lintegral_sum μ n m hI H
  constructor
  · -- (a)
    set TG := ⋃ x ∈ {x | Gd x}, lcv_AKp n m x
    have hTG : MeasurableSet TG := MeasurableSet.biUnion (Set.to_countable _)
      fun x _ => lcv_AKp_meas n m x
    have hTGK : TG ⊆ {X | 1 ≤ KH X n m} := by
      rw [← lcv_iUnion_AKp]; exact Set.iUnion₂_subset fun x _ => Set.subset_iUnion (lcv_AKp n m) x
    set T := E ∩ Φ ⁻¹' B ∩ TG
    have hT : MeasurableSet T := (hEm.inter hΦB).inter hTG
    have hTeq : μ T = ∑' x, μ (T ∩ lcv_AKp n m x) := by
      rw [← lcv_measure_sum μ n m hT]
      congr 1; ext X; exact ⟨fun h => ⟨h, hTGK h.2⟩, fun h => h.1⟩
    rw [hTeq, hsumI, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : 0 < x.length
    swap
    · have : T ∩ lcv_AKp n m x = ∅ := by
        ext X; simp only [Set.mem_inter_iff, lcv_AKp, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; intros; omega
      simp [this]
    by_cases hg : Gd x
    swap
    · have : T ∩ lcv_AKp n m x = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun X ⟨⟨_, hTG'⟩, hA⟩ => ?_
        obtain ⟨y, hy, hXy⟩ := Set.mem_iUnion₂.1 hTG'
        have : y = x := AK_disj hXy.2 hA.2
        exact hg (this ▸ hy)
      simp [this]
    have hAK : lcv_AKp n m x = AK n m x := by ext X; simp [lcv_AKp, hx]
    rcases lcv_dich hn hm x B with hsub | hemp
    · rw [(hterm x hx).1 hsub]
      have hle : μ (T ∩ lcv_AKp n m x) ≤ μ (E ∩ AK n m x) := by
        rw [hAK]; exact measure_mono fun X hX => ⟨hX.1.1.1, hX.2⟩
      calc ENNReal.ofReal (1 - q) * μ (T ∩ lcv_AKp n m x) * μ I
          ≤ ENNReal.ofReal (1 - q) * μ (E ∩ AK n m x) * μ I := by gcongr
        _ ≤ ENNReal.ofReal (Fw x) * μ (AK n m x ∩ I) * μ E := h1 x hx hg
        _ = μ E * (ENNReal.ofReal (Fw x) * μ (AK n m x ∩ I)) := by ring
    · have h0 : μ (T ∩ lcv_AKp n m x) = 0 := by
        refine le_antisymm ?_ bot_le
        refine (lcv_le_of_sub_null (t := ∅) (N := lcv_NFᶜ) ?_ hNF).trans (by simp)
        intro X hX
        by_cases hXF : X ∈ lcv_NF
        · exfalso
          have : X ∈ lcv_AKp n m x ∩ I ∩ lcv_NF ∩ Φ ⁻¹' B :=
            ⟨⟨⟨hX.2, hEI hX.1.1.1⟩, hXF⟩, hX.1.1.2⟩
          rw [hemp] at this; exact this
        · exact Or.inr hXF
      simp [h0]
  · -- (b)
    have hsumE : ∑' x, μ (E ∩ Φ ⁻¹' B ∩ lcv_AKp n m x) ≤ μ (E ∩ Φ ⁻¹' B) := by
      rw [← lcv_measure_sum μ n m (hEm.inter hΦB)]; exact measure_mono Set.inter_subset_left
    refine le_trans ?_ (mul_le_mul_left hsumE _)
    rw [hsumI, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : 0 < x.length
    swap
    · have : I ∩ lcv_AKp n m x = ∅ := by
        ext X; simp only [Set.mem_inter_iff, lcv_AKp, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; intros; omega
      simp [this]
    have hAK : lcv_AKp n m x = AK n m x := by ext X; simp [lcv_AKp, hx]
    rcases lcv_dich hn hm x B with hsub | hemp
    · rw [(hterm x hx).1 hsub]
      have hge : μ (E ∩ AK n m x) ≤ μ (E ∩ Φ ⁻¹' B ∩ lcv_AKp n m x) := by
        refine lcv_le_of_sub_null (N := lcv_NFᶜ) ?_ hNF
        intro X hX
        by_cases hXF : X ∈ lcv_NF
        · left
          have hA : X ∈ lcv_AKp n m x := by rw [hAK]; exact hX.2
          exact ⟨⟨hX.1, hsub ⟨⟨hA, hEI hX.1⟩, hXF⟩⟩, hA⟩
        · exact Or.inr hXF
      calc ENNReal.ofReal (1 - q) * μ E * (ENNReal.ofReal (Fw x) * μ (AK n m x ∩ I))
          = ENNReal.ofReal (1 - q) * ENNReal.ofReal (Fw x) * μ (AK n m x ∩ I) * μ E := by ring
        _ ≤ μ (E ∩ AK n m x) * μ I := h2 x hx
        _ ≤ μ (E ∩ Φ ⁻¹' B ∩ lcv_AKp n m x) * μ I := by gcongr
    · rw [(hterm x hx).2 hemp]; simp

/-! ### Bookkeeping lemmas -/

lemma lcv_Igt_eq (n : ℕ) : Igt n = {X : Seq | (n : ℕ∞) < Itime X} := by
  ext X
  simp only [Set.mem_ofPred_eq, lt_Itime_iff]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := window_len_le X 1 ((0 : ℕ) : ℤ)
      have h0 : ((((0 : ℕ) : ℤ) - 1 + 1).toNat) = 0 := by omega
      unfold Reduced.length at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    · exact h n hn le_rfl
  · intro h i _ hi
    exact noOrd_mono X hi h

lemma lcv_Mod_anti {r r' a : ℝ} (h : r' ≤ r) : lcv_Mod r a ⊆ lcv_Mod r' a :=
  fun _ hγ s s' hss => hγ s s' (hss.trans h)

lemma lcv_lastHit_one {f : ℝ → ℝ} {u : ℝ} (h : f 1 ≤ u) : lastHit f u 1 = 1 := by
  refine le_antisymm (lastHit_le_self f u zero_le_one) ?_
  by_contra hlt
  push Not at hlt
  have := (lastHit_le_iff (lastHit_nonneg' f u 1) hlt.le).1 le_rfl 1 hlt le_rfl
  linarith

/-- The weight of a triple. -/
def lcv_w (F : ℝ × ℝ → ℝ) (x : PathT × ℝ × ℝ) : ℝ := F (x.2.1, x.2.2)

/-- The continuum weighted law, read on `ρ = M̂ ∘ ep_fwd⁻¹`. -/
lemma lcv_cont_eq {Mhat : Measure PathT} {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hF01 : ∀ z, 0 < F z → z.1 ∈ Ioo 0 1) (c : ℝ) {B : Set PathU} (hB : MeasurableSet B) :
    ∫⁻ x in lcv_Γ ⁻¹' B, ENNReal.ofReal (lcv_w F x) ∂(Mhat.map (lcPsi c)) =
      ∫⁻ f in bu_pre c ⁻¹' B, ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2))
        ∂(Mhat.map ep_fwd) := by
  classical
  have hwm : Measurable (lcv_w F) := hF.measurable.comp
    (measurable_fst.comp measurable_snd |>.prodMk (measurable_snd.comp measurable_snd))
  rw [setLIntegral_map (f := fun x => ENNReal.ofReal (lcv_w F x)) (measurable_lcv_Γ hB)
      (ENNReal.measurable_ofReal.comp hwm) (measurable_lcPsi c),
    setLIntegral_map (f := fun f => ENNReal.ofReal (F (bu_tau c f, (ext01 f (bu_tau c f)).2)))
      (bu_measurable_pre c hB) (lcv_measurable_Φ c hF).ennreal_ofReal
      continuous_ep_fwd.measurable,
    ← lintegral_indicator ((measurable_lcv_Γ hB).preimage (measurable_lcPsi c)),
    ← lintegral_indicator ((bu_measurable_pre c hB).preimage continuous_ep_fwd.measurable)]
  refine lintegral_congr fun γ => ?_
  have hτ := ep_lastHit_fwd (u := c) γ
  by_cases hU : c < lcU γ 1
  · have e1 : lcTau c γ = bu_tau c (ep_fwd γ) := by
      rw [lcTau_eq_lastHit hU, bu_tau, hτ]
    have h0 := lcTau_nonneg c γ
    have h1 := lcTau_le_one c γ
    have e2 : lcV γ (lcTau c γ) = (ext01 (ep_fwd γ) (bu_tau c (ep_fwd γ))).2 := by
      rw [← e1, ep_ext01_fwd γ h0 h1]; rfl
    have e3 : lcv_Γ (lcPsi c γ) = bu_pre c (ep_fwd γ) := by
      simp only [lcv_Γ, lcPsi, bu_pre, e1]
    simp only [Set.indicator_apply, Set.mem_preimage, e3]
    simp only [lcv_w, lcPsi]
    rw [e2, e1]
  · push Not at hU
    have e1 : lcTau c γ = 0 := lcTau_of_le hU
    have e2 : bu_tau c (ep_fwd γ) = 1 := by
      rw [bu_tau, hτ]; exact lcv_lastHit_one hU
    have z1 : ∀ v, F (0, v) ≤ 0 := fun v => by
      by_contra h; push Not at h; exact (lt_irrefl _ (hF01 _ h).1)
    have z2 : ∀ v, F (1, v) ≤ 0 := fun v => by
      by_contra h; push Not at h; exact (lt_irrefl _ (hF01 _ h).2)
    simp only [Set.indicator_apply, Set.mem_preimage]
    simp only [lcv_w, lcPsi, e1, e2]
    split_ifs <;> simp only [ENNReal.ofReal_of_nonpos (z1 _), ENNReal.ofReal_of_nonpos (z2 _)]

/-- The discrete weighted integral, read on `lcLaw`. -/
lemma lcv_J_eq (p : unitInterval) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) {B : Set PathU} (hB : MeasurableSet B) :
    ∫⁻ X in Igt n, (lcv_PhiM n m ⁻¹' B).indicator
        (fun X => ENNReal.ofReal (lcv_w F (lcPsi ((m : ℝ) / √(n : ℝ))
          (negHalf (refl (ZnPath n X 1)))))) X ∂(mu p) =
      mu p (Igt n) * ∫⁻ x in lcv_Γ ⁻¹' B, ENNReal.ofReal (lcv_w F x) ∂(lcLaw p n m) := by
  have hwm : Measurable (lcv_w F) := hF.measurable.comp
    (measurable_fst.comp measurable_snd |>.prodMk (measurable_snd.comp measurable_snd))
  set u := (m : ℝ) / √(n : ℝ)
  have hg : Measurable (lcPsi u ∘ fun X : Seq => negHalf (refl (ZnPath n X 1))) :=
    (measurable_lcPsi u).comp (measurable_negZnR n)
  rw [lcLaw_eq hn hm, lcCondPath, Measure.map_map (measurable_lcPsi u) (measurable_negZnR n),
    setLIntegral_map (f := fun x => ENNReal.ofReal (lcv_w F x)) (measurable_lcv_Γ hB)
      (ENNReal.measurable_ofReal.comp hwm) hg,
    ← lintegral_indicator ((measurable_lcv_Γ hB).preimage hg), ProbabilityTheory.cond,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (kq_Igt_pos p n).ne'
      (measure_ne_top _ _), one_mul]
  rfl

/-! ### The final estimate chain -/

lemma lcv_arith1 {θ q β ε2 PE Ga Jn1 Jc2 Jcu Jnu k : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10)
    (hq0 : 0 ≤ q) (hq : q ≤ θ) (hβ0 : 0 ≤ β) (hβ : β ≤ θ) (hε0 : 0 ≤ ε2) (hε : ε2 ≤ θ)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hGa1 : Ga ≤ 1) (hJcu : 0 ≤ Jcu)
    (h1 : PE ≤ Ga + 2 * θ) (h2 : (1 - q) * Ga ≤ Jn1) (h3 : Jn1 ≤ Jc2 + β)
    (h4 : Jc2 ≤ Jcu * (k + ε2)) (h5 : Jcu ≤ Jnu + β) (h6 : (1 - q) * Jnu ≤ 1) :
    PE ≤ k + 20 * θ := by
  set d := 1 - q with hd
  have hd0 : 9 / 10 ≤ d := by linarith
  have hd1 : d ≤ 1 := by linarith
  have hdJ : d * Jcu ≤ 1 + β := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have hkε : 0 ≤ k + ε2 := by linarith
  -- d² Ga ≤ d Jn1 ≤ d Jcu (k+ε2) + d β ≤ (1+β)(k+ε2) + β
  have e1 : d * (d * Ga) ≤ d * Jn1 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have e2 : d * Jn1 ≤ d * Jcu * (k + ε2) + d * β := by
    have := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h4 le_rfl)) (by linarith : (0:ℝ) ≤ d)
    linarith [this]
  have e3 : d * Jcu * (k + ε2) ≤ (1 + β) * (k + ε2) := mul_le_mul_of_nonneg_right hdJ hkε
  have e4 : d * β ≤ β := by nlinarith
  have e5 : (1 + β) * (k + ε2) ≤ k + 3 * θ := by nlinarith
  have hGa0 : d * d * Ga ≤ k + 4 * θ := by nlinarith
  have hdd : 1 - 2 * θ ≤ d * d := by nlinarith
  rcases le_or_gt Ga 0 with hG | hG
  · linarith
  have : (1 - 2 * θ) * Ga ≤ k + 4 * θ := by nlinarith
  nlinarith

lemma lcv_arith2 {θ q β ε2 kB Jc2 Jn3 Ga PE4 Jcu Jnu Ga0 : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10)
    (hq0 : 0 ≤ q) (hq : q ≤ θ) (hβ0 : 0 ≤ β) (hβ : β ≤ θ) (hε0 : 0 ≤ ε2) (hε : ε2 ≤ θ)
    (hk0 : 0 ≤ kB) (hk1 : kB ≤ 1) (hPE : PE4 ≤ 1)
    (h1 : Jcu * kB ≤ Jc2 + Jcu * ε2) (h2 : Jc2 ≤ Jn3 + β) (h3 : (1 - q) * Jn3 ≤ Ga)
    (h4 : Ga ≤ PE4 + 2 * θ) (h5 : Jcu ≤ Jnu + β) (h6 : (1 - q) * Jnu ≤ 1)
    (h7 : Jnu ≤ Jcu + β) (h8 : (1 - q) * Ga0 ≤ Jnu) (h9 : 1 - θ ≤ Ga0) :
    kB ≤ PE4 + 20 * θ := by
  set d := 1 - q with hd
  have hd0 : 9 / 10 ≤ d := by linarith
  have hd1 : d ≤ 1 := by linarith
  have hdJ : d * Jcu ≤ 1 + β := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have hJnu : d * (1 - θ) ≤ Jnu := le_trans (mul_le_mul_of_nonneg_left h9 (by linarith)) h8
  have hdd : 1 - 2 * θ ≤ d * d := by nlinarith
  have f1 : d * Jnu ≤ d * Jcu + d * β := by
    have := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ d); linarith
  have f2 : d * (d * (1 - θ)) ≤ d * Jnu := mul_le_mul_of_nonneg_left hJnu (by linarith)
  have f3 : (1 - 2 * θ) * (1 - θ) ≤ d * d * (1 - θ) :=
    mul_le_mul_of_nonneg_right hdd (by linarith)
  have hJcu : 1 - 4 * θ ≤ d * Jcu := by nlinarith
  have hJcu0 : 0 ≤ Jcu := by nlinarith
  -- d Jcu kB ≤ d Jn3 + d β + d Jcu ε2 ≤ PE4 + 2θ + θ + (1+θ)θ
  have e1 : d * (Jcu * kB) ≤ d * Jn3 + d * β + d * Jcu * ε2 := by
    have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) (by linarith : (0:ℝ) ≤ d)
    linarith [this]
  have e2 : d * Jcu * ε2 ≤ (1 + β) * ε2 := mul_le_mul_of_nonneg_right hdJ hε0
  have e3 : d * β ≤ β := by nlinarith
  have e4 : (1 + 4 * θ) * kB * 0 = 0 := by ring
  have e5 : (1 - 4 * θ) * kB ≤ d * Jcu * kB := mul_le_mul_of_nonneg_right hJcu hk0
  have e6 : (1 + β) * ε2 ≤ 2 * θ := by nlinarith
  have : (1 - 4 * θ) * kB ≤ PE4 + 5 * θ := by nlinarith
  nlinarith

lemma lcv_P_eq {μ : Measure Seq} [IsFiniteMeasure μ] {E : Set Seq} (hE : MeasurableSet E)
    (hE0 : μ E ≠ 0) {Zn : Seq → PathU} (hZn : Measurable Zn) {B : Set PathU}
    (hB : MeasurableSet B) :
    ((μ[|E]).map Zn) B = ENNReal.ofReal ((μ (E ∩ Zn ⁻¹' B)).toReal / (μ E).toReal) := by
  rw [Measure.map_apply hZn hB, cond_apply hE, ENNReal.ofReal_div_of_pos
    (ENNReal.toReal_pos hE0 (measure_ne_top _ _)), ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.div_eq_inv_mul]

lemma lcv_toReal_le3 {μ : Measure Seq} [IsFiniteMeasure μ] {s t u N : Set Seq}
    (h : s ⊆ t ∪ u ∪ N) (hN : μ N = 0) :
    (μ s).toReal ≤ (μ t).toReal + (μ u).toReal := by
  have h1 : μ s ≤ μ t + μ u := by
    calc μ s ≤ μ (t ∪ u ∪ N) := measure_mono h
      _ ≤ μ (t ∪ u) + μ N := measure_union_le _ _
      _ ≤ μ t + μ u := by rw [hN, add_zero]; exact measure_union_le _ _
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (by finiteness) h1

lemma lcv_thick_univ {a : ℝ} (ha : 0 < a) : Metric.thickening a (univ : Set PathU) = univ :=
  eq_univ_of_univ_subset (Metric.self_subset_thickening ha _)

lemma lcv_thick3 {ε1 a ε2 ε : ℝ} (h : ε1 + a + ε2 ≤ ε) (B : Set PathU) :
    Metric.thickening ε2 (Metric.thickening a (Metric.thickening ε1 B)) ⊆
      Metric.thickening ε B := by
  intro x hx
  have h1 := Metric.thickening_thickening_subset ε2 a (Metric.thickening ε1 B) hx
  have h2 := Metric.thickening_thickening_subset (ε2 + a) ε1 B h1
  exact Metric.thickening_mono (by linarith) B h2

/-- **The core estimate chain.** -/
theorem lcv_core {μ : Measure Seq} [IsFiniteMeasure μ] {E Gs GA NF : Set Seq}
    (hE : MeasurableSet E) (hE0 : μ E ≠ 0) (hNF : μ NFᶜ = 0)
    {Zn Φ : Seq → PathU} (hZn : Measurable Zn) (hΦ : Measurable Φ)
    {κ0 : Measure PathU} [IsProbabilityMeasure κ0]
    {Jn Jc : Set PathU → ℝ} {θ q β ε1 a ε2 ε : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10) (hq0 : 0 ≤ q) (hq : q ≤ θ) (hβ0 : 0 ≤ β) (hβ : β ≤ θ)
    (hε1 : 0 < ε1) (ha : 0 < a) (hε20 : 0 < ε2) (hε2 : ε2 ≤ θ)
    (hsum : ε1 + a + ε2 ≤ ε) (hθε : 20 * θ ≤ ε)
    (hJc0 : 0 ≤ Jc univ)
    (hA : ∀ B, MeasurableSet B →
      (1 - q) * ((μ (E ∩ Φ ⁻¹' B ∩ GA)).toReal / (μ E).toReal) ≤ Jn B)
    (hB : ∀ B, MeasurableSet B → (1 - q) * Jn B ≤ (μ (E ∩ Φ ⁻¹' B)).toReal / (μ E).toReal)
    (ht1 : ∀ B, MeasurableSet B → Jn B ≤ Jc (Metric.thickening a B) + β)
    (ht2 : ∀ B, MeasurableSet B → Jc B ≤ Jn (Metric.thickening a B) + β)
    (hm1 : ∀ B, MeasurableSet B →
      Jc B ≤ Jc univ * ((κ0 (Metric.thickening ε2 B)).toReal + ε2))
    (hm2 : ∀ B, MeasurableSet B →
      Jc univ * (κ0 B).toReal ≤ Jc (Metric.thickening ε2 B) + Jc univ * ε2)
    (hGs : (μ (E \ Gs)).toReal ≤ 2 * θ * (μ E).toReal)
    (hGA : (1 - θ) * (μ E).toReal ≤ (μ (E ∩ GA)).toReal) (hGsA : Gs ⊆ GA)
    (hcp : ∀ X ∈ E ∩ Gs ∩ NF, dist (Zn X) (Φ X) < ε1) :
    levyProkhorovEDist ((μ[|E]).map Zn) κ0 ≤ ENNReal.ofReal ε := by
  have he : 0 < (μ E).toReal := ENNReal.toReal_pos hE0 (measure_ne_top _ _)
  set e := (μ E).toReal
  have hεpos : 0 < ε := by linarith
  have hJnu : (1 - q) * Jn univ ≤ 1 := by
    have := hB univ MeasurableSet.univ
    rwa [Set.preimage_univ, Set.inter_univ, div_self he.ne'] at this
  have hJcu : Jc univ ≤ Jn univ + β := by
    have := ht2 univ MeasurableSet.univ; rwa [lcv_thick_univ ha] at this
  have hJnu' : Jn univ ≤ Jc univ + β := by
    have := ht1 univ MeasurableSet.univ; rwa [lcv_thick_univ ha] at this
  have hGa0 : (1 - q) * ((μ (E ∩ GA)).toReal / e) ≤ Jn univ := by
    have := hA univ MeasurableSet.univ; rwa [Set.preimage_univ, Set.inter_univ] at this
  have hGa0' : 1 - θ ≤ (μ (E ∩ GA)).toReal / e := by rw [le_div_iff₀ he]; exact hGA
  have hfrac : ∀ s : Set Seq, s ⊆ E → (μ s).toReal / e ≤ 1 := fun s hs => by
    rw [div_le_one he]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hs)
  have hfrac0 : ∀ s : Set Seq, 0 ≤ (μ s).toReal / e := fun s => by positivity
  have hGsE : (μ (E \ Gs)).toReal / e ≤ 2 * θ := by rw [div_le_iff₀ he]; exact hGs
  -- discrete coupling, both directions
  have hc1 : ∀ B : Set PathU, (μ (E ∩ Zn ⁻¹' B)).toReal / e ≤
      (μ (E ∩ Φ ⁻¹' Metric.thickening ε1 B ∩ GA)).toReal / e + 2 * θ := by
    intro B
    have : (μ (E ∩ Zn ⁻¹' B)).toReal ≤ (μ (E ∩ Φ ⁻¹' Metric.thickening ε1 B ∩ GA)).toReal +
        (μ (E \ Gs)).toReal := by
      refine lcv_toReal_le3 (N := NFᶜ) ?_ hNF
      intro X ⟨hXE, hXB⟩
      by_cases hG : X ∈ Gs
      · by_cases hF : X ∈ NF
        · left; left
          refine ⟨⟨hXE, ?_⟩, hGsA hG⟩
          exact Metric.mem_thickening_iff.2 ⟨Zn X, hXB, by
            rw [dist_comm]; exact hcp X ⟨⟨hXE, hG⟩, hF⟩⟩
        · right; exact hF
      · left; right; exact ⟨hXE, hG⟩
    calc (μ (E ∩ Zn ⁻¹' B)).toReal / e ≤ ((μ (E ∩ Φ ⁻¹' Metric.thickening ε1 B ∩ GA)).toReal +
          (μ (E \ Gs)).toReal) / e := div_le_div_of_nonneg_right this he.le
      _ ≤ _ := by rw [add_div]; linarith
  have hc2 : ∀ B : Set PathU, (μ (E ∩ Φ ⁻¹' B)).toReal / e ≤
      (μ (E ∩ Zn ⁻¹' Metric.thickening ε1 B)).toReal / e + 2 * θ := by
    intro B
    have : (μ (E ∩ Φ ⁻¹' B)).toReal ≤ (μ (E ∩ Zn ⁻¹' Metric.thickening ε1 B)).toReal +
        (μ (E \ Gs)).toReal := by
      refine lcv_toReal_le3 (N := NFᶜ) ?_ hNF
      intro X ⟨hXE, hXB⟩
      by_cases hG : X ∈ Gs
      · by_cases hF : X ∈ NF
        · left; left
          exact ⟨hXE, Metric.mem_thickening_iff.2 ⟨Φ X, hXB, hcp X ⟨⟨hXE, hG⟩, hF⟩⟩⟩
        · right; exact hF
      · left; right; exact ⟨hXE, hG⟩
    calc (μ (E ∩ Φ ⁻¹' B)).toReal / e ≤ ((μ (E ∩ Zn ⁻¹' Metric.thickening ε1 B)).toReal +
          (μ (E \ Gs)).toReal) / e := div_le_div_of_nonneg_right this he.le
      _ ≤ _ := by rw [add_div]; linarith
  have hmeasT : ∀ (r : ℝ) (B : Set PathU), MeasurableSet (Metric.thickening r B) :=
    fun r B => Metric.isOpen_thickening.measurableSet
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε' B hε' hε'top hBm => ?_
  have hεε' : ε ≤ ε'.toReal := by
    have := ENNReal.toReal_mono hε'top.ne hε'.le
    rwa [ENNReal.toReal_ofReal hεpos.le] at this
  have hthk : ∀ S : Set PathU, Metric.thickening ε S ⊆ Metric.thickening ε'.toReal S :=
    fun S => Metric.thickening_mono hεε' S
  have hε'ge : ENNReal.ofReal ε ≤ ε' := hε'.le
  constructor
  · -- direction 1
    set B1 := Metric.thickening ε1 B
    set B2 := Metric.thickening a B1
    have key := lcv_arith1 (PE := (μ (E ∩ Zn ⁻¹' B)).toReal / e)
      (Ga := (μ (E ∩ Φ ⁻¹' B1 ∩ GA)).toReal / e) (Jn1 := Jn B1) (Jc2 := Jc B2)
      (Jcu := Jc univ) (Jnu := Jn univ) (k := (κ0 (Metric.thickening ε2 B2)).toReal)
      hθ0 hθ hq0 hq hβ0 hβ hε20.le hε2 ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
      (hfrac _ (fun X hX => hX.1.1)) hJc0 (hc1 B) (hA B1 (hmeasT _ _)) (ht1 B1 (hmeasT _ _))
      (hm1 B2 (hmeasT _ _)) hJcu hJnu
    rw [lcv_P_eq hE hE0 hZn hBm]
    have hk : (κ0 (Metric.thickening ε2 B2)).toReal ≤ (κ0 (Metric.thickening ε'.toReal B)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono ((lcv_thick3 hsum B).trans (hthk B)))
    calc ENNReal.ofReal ((μ (E ∩ Zn ⁻¹' B)).toReal / e)
        ≤ ENNReal.ofReal ((κ0 (Metric.thickening ε'.toReal B)).toReal + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = κ0 (Metric.thickening ε'.toReal B) + ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hεpos.le,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := add_le_add le_rfl hε'ge
  · -- direction 2
    set B2 := Metric.thickening ε2 B
    set B3 := Metric.thickening a B2
    have key := lcv_arith2 (kB := (κ0 B).toReal) (Jc2 := Jc B2) (Jn3 := Jn B3)
      (Ga := (μ (E ∩ Φ ⁻¹' B3)).toReal / e)
      (PE4 := (μ (E ∩ Zn ⁻¹' Metric.thickening ε1 B3)).toReal / e)
      (Jcu := Jc univ) (Jnu := Jn univ) (Ga0 := (μ (E ∩ GA)).toReal / e)
      hθ0 hθ hq0 hq hβ0 hβ hε20.le hε2 ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
      (hfrac _ Set.inter_subset_left) (hm2 B hBm) (ht2 B2 (hmeasT _ _)) (hB B3 (hmeasT _ _))
      (hc2 B3) hJcu hJnu hJnu' hGa0 hGa0'
    have hsub : Metric.thickening ε1 B3 ⊆ Metric.thickening ε'.toReal B := by
      intro x hx
      have h1 := Metric.thickening_thickening_subset ε1 a B2 hx
      have h2 := Metric.thickening_thickening_subset (ε1 + a) ε2 B h1
      exact hthk B (Metric.thickening_mono (by linarith) B h2)
    rw [lcv_P_eq hE hE0 hZn (hmeasT _ _)]
    have hP : (μ (E ∩ Zn ⁻¹' Metric.thickening ε1 B3)).toReal / e ≤
        (μ (E ∩ Zn ⁻¹' Metric.thickening ε'.toReal B)).toReal / e :=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono hsub)))) he.le
    calc κ0 B = ENNReal.ofReal (κ0 B).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((μ (E ∩ Zn ⁻¹' Metric.thickening ε'.toReal B)).toReal / e + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal ((μ (E ∩ Zn ⁻¹' Metric.thickening ε'.toReal B)).toReal / e) +
            ENNReal.ofReal ε := ENNReal.ofReal_add (hfrac0 _) hεpos.le
      _ ≤ _ := add_le_add le_rfl hε'ge


/-! ### The per-`(n,h,c)` estimate -/

lemma measurable_lcv_Zn (n : ℕ) : Measurable (lcv_Zn n) :=
  continuous_ep_fwd.measurable.comp (measurable_negZnR n)

lemma lcv_lint_le {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    {w : Ξ → ℝ} {G : ℝ} (hwG : ∀ x, w x ≤ G) (S : Set Ξ) :
    ∫⁻ x in S, ENNReal.ofReal (w x) ∂ν ≤ ENNReal.ofReal G := by
  calc ∫⁻ x in S, ENNReal.ofReal (w x) ∂ν ≤ ∫⁻ _ in S, ENNReal.ofReal G ∂ν :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hwG x)
    _ = ENNReal.ofReal G * ν S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal G * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-- The rescaled realization point `(|x|/n, 𝔠(x)/√n)`. -/
def lcv_pz (n : ℕ) (x : List Sym) : ℝ × ℝ := ((x.length : ℝ) / n, (frkc x : ℝ) / √(n : ℝ))

lemma lcv_hwx {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (F : ℝ × ℝ → ℝ) (x : List Sym) {X : Seq}
    (hX : X ∈ lcv_AKp n m x ∩ Igt n ∩ lcv_NF) :
    lcv_w F (lcPsi ((m : ℝ) / √(n : ℝ)) (negHalf (refl (ZnPath n X 1)))) = F (lcv_pz n x) := by
  obtain ⟨⟨⟨_, hA⟩, hI⟩, hF⟩ := hX
  rw [← lc_triple_eq hn hm hF hI]
  simp only [lcv_w, lcv_pz, hA.1, ep_QH_AK hA]

lemma lcv_hw0 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {F : ℝ × ℝ → ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hFs : ∀ z, 0 < F z → 0 < z.1) {X : Seq} (hX : X ∈ Igt n ∩ lcv_NF) (hK : KH X n m = 0) :
    lcv_w F (lcPsi ((m : ℝ) / √(n : ℝ)) (negHalf (refl (ZnPath n X 1)))) = 0 := by
  rw [← lc_triple_eq hn hm hX.2 hX.1]
  simp only [lcv_w, hK, Nat.cast_zero, zero_div]
  refine le_antisymm ?_ (hF0 _)
  by_contra h
  push Not at h
  exact lt_irrefl _ (hFs _ h)

lemma lcv_cancel1 {x I e J : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) (hI0 : I ≠ 0) (hIt : I ≠ ⊤)
    (het : e ≠ ⊤) (hJ : J ≠ ⊤) (he : 0 < e.toReal)
    (h : ENNReal.ofReal t * x * I ≤ e * (I * J)) : t * (x.toReal / e.toReal) ≤ J.toReal := by
  have h' : ENNReal.ofReal t * x ≤ e * J := by
    rw [mul_comm I J, ← mul_assoc] at h
    exact (ENNReal.mul_le_mul_iff_left hI0 hIt).1 h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top het hJ) h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h2
  rw [← mul_div_assoc, div_le_iff₀ he]
  linarith

lemma lcv_cancel2 {y I e J : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) (hI0 : I ≠ 0) (hIt : I ≠ ⊤)
    (hy : y ≠ ⊤) (he : 0 < e.toReal)
    (h : ENNReal.ofReal t * e * (I * J) ≤ y * I) : t * J.toReal ≤ y.toReal / e.toReal := by
  have h' : ENNReal.ofReal t * e * J ≤ y := by
    rw [mul_comm I J, ← mul_assoc] at h
    exact (ENNReal.mul_le_mul_iff_left hI0 hIt).1 h
  have h2 := ENNReal.toReal_mono hy h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h2
  rw [le_div_iff₀ he]
  linarith

lemma lcv_toReal3 {X Y Z : ℝ≥0∞} {G c θ' β : ℝ} (hG : 0 ≤ G) (hc : 0 ≤ c) (hθ' : 0 ≤ θ')
    (h : X ≤ Y + ENNReal.ofReal G * Z + ENNReal.ofReal c) (hZ : Z ≤ ENNReal.ofReal θ')
    (hY : Y ≠ ⊤) (hβ : G * θ' + c ≤ β) : X.toReal ≤ Y.toReal + β := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have h1 : X ≤ Y + ENNReal.ofReal β := by
    refine h.trans ?_
    rw [add_assoc]
    gcongr
    calc ENNReal.ofReal G * Z + ENNReal.ofReal c ≤ ENNReal.ofReal G * ENNReal.ofReal θ' +
          ENNReal.ofReal c := by gcongr
      _ = ENNReal.ofReal (G * θ' + c) := by
          rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_mul hG]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hβ
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rwa [ENNReal.toReal_add hY ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ0] at h2

/-- **The per-`(n,h,c)` estimate.** All analytic inputs enter as hypotheses. -/
theorem lcv_step (p : unitInterval) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {E : Set Seq} (hEm : MeasurableSet E) (hEI : E ⊆ Igt n) (hE0 : mu p E ≠ 0)
    {Mhat : Measure PathT} [IsProbabilityMeasure Mhat]
    {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hpos : ∀ᵐ f ∂(Mhat.map ep_fwd), ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)
    (hM : IsQuadMarkov (Mhat.map ep_fwd)) (hκ : IsBridgeKernel (Mhat.map ep_fwd) κ)
    {κ0 : Measure PathU} [IsProbabilityMeasure κ0]
    {F : ℝ × ℝ → ℝ} {G L a0 : ℝ} (hG : 0 ≤ G) (hL : 0 ≤ L) (ha0 : 0 < a0)
    (hF0 : ∀ z, 0 ≤ F z) (hFG : ∀ z, F z ≤ G) (hFL : ∀ z w, |F z - F w| ≤ L * dist z w)
    (hFs : ∀ z, 0 < F z → z.1 ∈ Ioo a0 1)
    {θ β ε1 a' r θ' ε2 ε R : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10) (hβ0 : 0 ≤ β) (hβ : β ≤ θ)
    (hε1 : 0 < ε1) (ha' : 0 < a') (hr : 0 < r) (hε20 : 0 < ε2) (hε2 : ε2 ≤ θ)
    (hsum : ε1 + (r + a') + ε2 ≤ ε) (hθε : 20 * θ ≤ ε)
    (hclose : ∀ f, 0 < F (bu_tau ((m : ℝ) / √(n : ℝ)) f,
        (ext01 f (bu_tau ((m : ℝ) / √(n : ℝ)) f)).2) →
      levyProkhorovEDist (κ (bu_pt ((m : ℝ) / √(n : ℝ)) f)) κ0 < ENNReal.ofReal ε2)
    (Gd : List Sym → Prop)
    (h1 : ∀ x, 0 < x.length → Gd x →
      ENNReal.ofReal (1 - θ) * mu p (E ∩ AK n m x) * mu p (Igt n) ≤
        ENNReal.ofReal (F (lcv_pz n x)) * mu p (AK n m x ∩ Igt n) * mu p E)
    (h2 : ∀ x, 0 < x.length → ENNReal.ofReal (1 - θ) * ENNReal.ofReal (F (lcv_pz n x)) *
      mu p (AK n m x ∩ Igt n) * mu p E ≤ mu p (E ∩ AK n m x) * mu p (Igt n))
    (hGA : (1 - θ) * (mu p E).toReal ≤
      (mu p (E ∩ ⋃ x ∈ {x | Gd x}, lcv_AKp n m x)).toReal)
    (hFS : ∀ x, Gd x → 0 < x.length →
      mu p ((E ∩ AK n m x) \ FSupEv n x.length R) ≤ ENNReal.ofReal θ * mu p (E ∩ AK n m x))
    (hR : 0 ≤ R) (hRε : R / √(n : ℝ) < ε1)
    (hLP : levyProkhorovEDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) <
      ENNReal.ofReal r)
    (hMod : Mhat (lcv_Mod r a')ᶜ ≤ ENNReal.ofReal θ')
    (hθ'0 : 0 ≤ θ') (hβ' : G * θ' + (L + G) * r ≤ β) :
    levyProkhorovEDist (((mu p)[|E]).map (lcv_Zn n)) κ0 ≤ ENNReal.ofReal ε := by
  classical
  set μ := mu p with hμ
  set u : ℝ := (m : ℝ) / √(n : ℝ) with hu
  set ν := Mhat.map (lcPsi u) with hν
  set ρ := Mhat.map ep_fwd with hρ
  have : IsProbabilityMeasure ν := inferInstance
  have : IsProbabilityMeasure ρ := inferInstance
  have : IsProbabilityMeasure (lcLaw p n m) := by
    rw [lcLaw_eq hn hm]; infer_instance
  have hFc : Continuous F := lcv_continuous_of_lip hFL
  have hwm : Measurable (lcv_w F) := hFc.measurable.comp
    (measurable_fst.comp measurable_snd |>.prodMk (measurable_snd.comp measurable_snd))
  have hw0 : ∀ x, 0 ≤ lcv_w F x := fun x => hF0 _
  have hwG : ∀ x, lcv_w F x ≤ G := fun x => hFG _
  have hwL : ∀ x y, |lcv_w F x - lcv_w F y| ≤ L * dist x y := by
    intro x y
    refine (hFL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    show dist x.2 y.2 ≤ dist x y
    rw [Prod.dist_eq (x := x)]; exact le_max_right _ _
  have hF01 : ∀ z, 0 < F z → z.1 ∈ Ioo 0 1 := fun z hz =>
    ⟨ha0.trans (hFs z hz).1, (hFs z hz).2⟩
  have hI0 : μ (Igt n) ≠ 0 := (kq_Igt_pos p n).ne'
  have hIt : μ (Igt n) ≠ ⊤ := measure_ne_top _ _
  have he : 0 < (μ E).toReal := ENNReal.toReal_pos hE0 (measure_ne_top _ _)
  set Jn : Set PathU → ℝ := fun B =>
    (∫⁻ x in lcv_Γ ⁻¹' B, ENNReal.ofReal (lcv_w F x) ∂(lcLaw p n m)).toReal with hJn
  set Jc : Set PathU → ℝ := fun B =>
    (∫⁻ x in lcv_Γ ⁻¹' B, ENNReal.ofReal (lcv_w F x) ∂ν).toReal with hJc
  set GA := ⋃ x ∈ {x | Gd x}, lcv_AKp n m x with hGAdef
  set Gs := GA ∩ {X | X ∈ FSupEv n (KH X n m) R} with hGsdef
  have hGAm : MeasurableSet GA :=
    MeasurableSet.biUnion (Set.to_countable _) fun x _ => lcv_AKp_meas n m x
  -- Bayes
  have hbayes := fun (B : Set PathU) (hB : MeasurableSet B) => lcv_bayes p hn hm hEm hEI
    (wf := fun X => lcv_w F (lcPsi u (negHalf (refl (ZnPath n X 1)))))
    (hwm.comp ((measurable_lcPsi u).comp (measurable_negZnR n)))
    (fun x => F (lcv_pz n x)) Gd (q := θ) (fun x X hX => lcv_hwx hn hm F x hX)
    (fun X hX hK => lcv_hw0 hn hm hF0 (fun z hz => (hF01 z hz).1) hX hK) h1 h2 hB
  have hJeq := fun (B : Set PathU) (hB : MeasurableSet B) => lcv_J_eq p hn hm hFc hB
  have hθ1 : 0 ≤ 1 - θ := by linarith
  have hA : ∀ B, MeasurableSet B →
      (1 - θ) * ((μ (E ∩ lcv_PhiM n m ⁻¹' B ∩ GA)).toReal / (μ E).toReal) ≤ Jn B := by
    intro B hB
    have h := (hbayes B hB).1
    rw [hJeq B hB] at h
    exact lcv_cancel1 hθ1 hI0 hIt (measure_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lcv_lint_le _ hwG _)) he h
  have hB : ∀ B, MeasurableSet B →
      (1 - θ) * Jn B ≤ (μ (E ∩ lcv_PhiM n m ⁻¹' B)).toReal / (μ E).toReal := by
    intro B hB
    have h := (hbayes B hB).2
    rw [hJeq B hB] at h
    exact lcv_cancel2 hθ1 hI0 hIt (measure_ne_top _ _) he h
  have hD : MeasurableSet {x : PathT × ℝ × ℝ | x.1 ∈ lcv_Mod r a'} :=
    measurable_fst (lcv_Mod_meas r a')
  have hgood : ∀ x ∈ {x : PathT × ℝ × ℝ | x.1 ∈ lcv_Mod r a'}, ∀ y, dist x y < r →
      dist (lcv_Γ x) (lcv_Γ y) < r + a' := fun x hx y hxy => lcv_Γ_good hx hxy
  have hνD : ν {x : PathT × ℝ × ℝ | x.1 ∈ lcv_Mod r a'}ᶜ ≤ ENNReal.ofReal θ' := by
    rw [hν, Measure.map_apply (measurable_lcPsi u) hD.compl]
    exact hMod
  have hc0 : 0 ≤ (L + G) * r := by positivity
  have hfin : ∀ (ν' : Measure (PathT × ℝ × ℝ)) [IsProbabilityMeasure ν'] (S : Set (PathT × ℝ × ℝ)),
      ∫⁻ x in S, ENNReal.ofReal (lcv_w F x) ∂ν' ≠ ⊤ := fun ν' _ S =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lcv_lint_le ν' hwG S)
  have hT := fun (B : Set PathU) (hBm : MeasurableSet B) =>
    lcv_transfer (μ := lcLaw p n m) (ν := ν) hr hLP hG hL hw0 hwG hwL measurable_lcv_Γ hD hgood hBm
  have ht1 : ∀ B, MeasurableSet B → Jn B ≤ Jc (Metric.thickening (r + a') B) + β := fun B hBm =>
    lcv_toReal3 hG hc0 hθ'0 (hT B hBm).1 hνD (hfin _ _) hβ'
  have ht2 : ∀ B, MeasurableSet B → Jc B ≤ Jn (Metric.thickening (r + a') B) + β := fun B hBm =>
    lcv_toReal3 hG hc0 hθ'0 (hT B hBm).2 hνD (hfin _ _) hβ'
  have hcont := fun (B : Set PathU) (hBm : MeasurableSet B) =>
    lcv_cont_eq (Mhat := Mhat) hFc hF01 u hBm
  have hJcu : (∫⁻ x in lcv_Γ ⁻¹' univ, ENNReal.ofReal (lcv_w F x) ∂ν) =
      ∫⁻ f, ENNReal.ofReal (F (bu_tau u f, (ext01 f (bu_tau u f)).2)) ∂ρ := by
    rw [hcont univ MeasurableSet.univ, Set.preimage_univ, Measure.restrict_univ]
  have hIf : ∫⁻ f, ENNReal.ofReal (F (bu_tau u f, (ext01 f (bu_tau u f)).2)) ∂ρ ≠ ⊤ := by
    rw [← hJcu]; exact hfin _ _
  have hmix := fun (B : Set PathU) (hBm : MeasurableSet B) =>
    lcv_mix_le hpos hM hκ ha0 hFc hF0 hFs hε20 hclose hBm
  have hm1 : ∀ B, MeasurableSet B →
      Jc B ≤ Jc univ * ((κ0 (Metric.thickening ε2 B)).toReal + ε2) := by
    intro B hBm
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hIf
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)) (hmix B hBm).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε20.le, ← hcont B hBm, ← hJcu] at h
    exact h
  have hm2 : ∀ B, MeasurableSet B →
      Jc univ * (κ0 B).toReal ≤ Jc (Metric.thickening ε2 B) + Jc univ * ε2 := by
    intro B hBm
    have hTm : MeasurableSet (Metric.thickening ε2 B) := Metric.isOpen_thickening.measurableSet
    have hne1 := hfin ν (lcv_Γ ⁻¹' Metric.thickening ε2 B)
    rw [hcont _ hTm] at hne1
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1,
      ENNReal.mul_ne_top hIf ENNReal.ofReal_ne_top⟩) (hmix B hBm).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hne1 (ENNReal.mul_ne_top hIf ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hε20.le, ← hcont _ hTm, ← hJcu] at h
    exact h
  have hcp : ∀ X ∈ E ∩ Gs ∩ lcv_NF, dist (lcv_Zn n X) (lcv_PhiM n m X) < ε1 := by
    rintro X ⟨⟨hXE, -, hXS⟩, hXF⟩
    have hXI : X ∈ Igt n ∩ lcv_NF := ⟨hEI hXE, hXF⟩
    rw [lcv_PhiM_eq hn hm hXI]
    exact lt_of_le_of_lt (lcv_dist_Phi hn hXI hR hXS) hRε
  have hbad : μ ((E ∩ GA) \ {X | X ∈ FSupEv n (KH X n m) R}) ≤ ENNReal.ofReal θ * μ E := by
    set f : List Sym → Set Seq := fun x =>
      if Gd x ∧ 0 < x.length then (E ∩ AK n m x) \ FSupEv n x.length R else ∅ with hf
    have hsub : (E ∩ GA) \ {X | X ∈ FSupEv n (KH X n m) R} ⊆ ⋃ x, f x := by
      rintro X ⟨⟨hXE, hXG⟩, hXS⟩
      obtain ⟨x, hx, hXx⟩ := Set.mem_iUnion₂.1 hXG
      refine Set.mem_iUnion.2 ⟨x, ?_⟩
      simp only [f, if_pos (show Gd x ∧ 0 < x.length from ⟨hx, hXx.1⟩)]
      refine ⟨⟨hXE, hXx.2⟩, fun h => hXS ?_⟩
      show X ∈ FSupEv n (KH X n m) R
      rw [hXx.2.1]; exact h
    calc μ ((E ∩ GA) \ {X | X ∈ FSupEv n (KH X n m) R}) ≤ μ (⋃ x, f x) := measure_mono hsub
      _ ≤ ∑' x, μ (f x) := measure_iUnion_le _
      _ ≤ ∑' x, ENNReal.ofReal θ * μ (E ∩ lcv_AKp n m x) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          by_cases hx : Gd x ∧ 0 < x.length
          · have hAK : lcv_AKp n m x = AK n m x := by ext X; simp [lcv_AKp, hx.2]
            simp only [f, if_pos hx, hAK]
            exact hFS x hx.1 hx.2
          · simp only [f, if_neg hx, measure_empty]; exact zero_le
      _ = ENNReal.ofReal θ * ∑' x, μ (E ∩ lcv_AKp n m x) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal θ * μ (E ∩ {X | 1 ≤ KH X n m}) := by rw [lcv_measure_sum μ n m hEm]
      _ ≤ ENNReal.ofReal θ * μ E := by gcongr; exact Set.inter_subset_left
  have hGs : (μ (E \ Gs)).toReal ≤ 2 * θ * (μ E).toReal := by
    have hsub : E \ Gs ⊆ (E \ GA) ∪ ((E ∩ GA) \ {X | X ∈ FSupEv n (KH X n m) R}) := by
      rintro X ⟨hXE, hXG⟩
      by_cases hX : X ∈ GA
      · right; exact ⟨⟨hXE, hX⟩, fun h => hXG ⟨hX, h⟩⟩
      · left; exact ⟨hXE, hX⟩
    have h1' : μ (E \ Gs) ≤ μ (E \ GA) + ENNReal.ofReal θ * μ E :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))
    have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩) h1'
    rw [ENNReal.toReal_add (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hθ0] at h2'
    have h3 : (μ (E ∩ GA)).toReal + (μ (E \ GA)).toReal = (μ E).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_inter_add_diff₀ E hGAm.nullMeasurableSet]
    linarith
  exact lcv_core (μ := μ) (E := E) (Gs := Gs) (GA := GA) (NF := lcv_NF) hEm hE0 (lcv_NF_ae p)
    (measurable_lcv_Zn n) (measurable_lcv_PhiM n m) (Jn := Jn) (Jc := Jc) (q := θ)
    hθ0 hθ hθ0 le_rfl hβ0 hβ hε1 (by positivity) hε20 hε2 hsum hθε ENNReal.toReal_nonneg
    hA hB ht1 ht2 hm1 hm2 hGs hGA Set.inter_subset_left hcp

/-! ### Inputs for `lcv_step` -/

/-- The weight `g(x) = P(E | X_1…X_K = x, I > n) · P(I > n) / P(E)`. -/
def lcv_g (p : unitInterval) (n m : ℕ) (E : Set Seq) (x : List Sym) : ℝ :=
  ((mu p)[E | AK n m x ∩ Igt n]).toReal * (mu p (Igt n)).toReal / (mu p E).toReal

lemma lcv_g_nonneg (p : unitInterval) (n m : ℕ) (E : Set Seq) (x : List Sym) :
    0 ≤ lcv_g p n m E x := by unfold lcv_g; positivity

lemma lcv_ofReal3 {s : ℝ} (hs : 0 ≤ s) {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ENNReal.ofReal s * A * B = ENNReal.ofReal (s * A.toReal * B.toReal) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hs, ENNReal.ofReal_toReal hA,
    ENNReal.ofReal_toReal hB]

lemma lcv_cond_toReal (p : unitInterval) {n m : ℕ} {E : Set Seq} (hEI : E ⊆ Igt n)
    {x : List Sym} (hx : 0 < x.length) :
    ((mu p)[E | AK n m x ∩ Igt n]).toReal =
      (mu p (E ∩ AK n m x)).toReal / (mu p (AK n m x ∩ Igt n)).toReal := by
  have hT : MeasurableSet (AK n m x ∩ Igt n) := (measurableSet_AK hx).inter (measurableSet_Igt n)
  have hs : AK n m x ∩ Igt n ∩ E = E ∩ AK n m x := by
    ext X; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, hEI h1⟩, h1⟩
  rw [cond_apply hT, ENNReal.toReal_mul, ENNReal.toReal_inv, hs, inv_mul_eq_div]

lemma lcv_h12 (p : unitInterval) {n m : ℕ} {E : Set Seq} (hEI : E ⊆ Igt n)
    (hE0 : mu p E ≠ 0) {θ : ℝ} (hθ1 : θ ≤ 1) (Fw : List Sym → ℝ) (hFw : ∀ x, 0 ≤ Fw x)
    (Gd : List Sym → Prop)
    (hin : ∀ x, 0 < x.length → mu p (AK n m x ∩ Igt n) ≠ 0 → Gd x →
      (1 - θ) * lcv_g p n m E x ≤ Fw x)
    (hout : ∀ x, 0 < x.length → mu p (AK n m x ∩ Igt n) ≠ 0 →
      (1 - θ) * Fw x ≤ lcv_g p n m E x) :
    (∀ x, 0 < x.length → Gd x →
      ENNReal.ofReal (1 - θ) * mu p (E ∩ AK n m x) * mu p (Igt n) ≤
        ENNReal.ofReal (Fw x) * mu p (AK n m x ∩ Igt n) * mu p E) ∧
    (∀ x, 0 < x.length → ENNReal.ofReal (1 - θ) * ENNReal.ofReal (Fw x) *
      mu p (AK n m x ∩ Igt n) * mu p E ≤ mu p (E ∩ AK n m x) * mu p (Igt n)) := by
  have hθ0 : 0 ≤ 1 - θ := by linarith
  have he : 0 < (mu p E).toReal := ENNReal.toReal_pos hE0 (measure_ne_top _ _)
  have hi : 0 < (mu p (Igt n)).toReal :=
    ENNReal.toReal_pos (kq_Igt_pos p n).ne' (measure_ne_top _ _)
  have hsub : ∀ x, E ∩ AK n m x ⊆ AK n m x ∩ Igt n := fun x X hX => ⟨hX.2, hEI hX.1⟩
  constructor
  · intro x hx hGd
    by_cases ht : mu p (AK n m x ∩ Igt n) = 0
    · have : mu p (E ∩ AK n m x) = 0 := le_antisymm ((measure_mono (hsub x)).trans ht.le) bot_le
      simp [this]
    have htr : 0 < (mu p (AK n m x ∩ Igt n)).toReal := ENNReal.toReal_pos ht (measure_ne_top _ _)
    have h := hin x hx ht hGd
    unfold lcv_g at h
    rw [lcv_cond_toReal p hEI hx] at h
    rw [lcv_ofReal3 hθ0 (measure_ne_top _ _) (measure_ne_top _ _),
      lcv_ofReal3 (hFw x) (measure_ne_top _ _) (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := (mu p (E ∩ AK n m x)).toReal
    set t := (mu p (AK n m x ∩ Igt n)).toReal
    set i := (mu p (Igt n)).toReal
    set e := (mu p E).toReal
    have : (1 - θ) * a * i = (1 - θ) * (a / t * i / e) * (t * e) := by field_simp
    rw [this]
    calc (1 - θ) * (a / t * i / e) * (t * e) ≤ Fw x * (t * e) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = Fw x * t * e := by ring
  · intro x hx
    by_cases ht : mu p (AK n m x ∩ Igt n) = 0
    · simp [ht]
    have htr : 0 < (mu p (AK n m x ∩ Igt n)).toReal := ENNReal.toReal_pos ht (measure_ne_top _ _)
    have h := hout x hx ht
    unfold lcv_g at h
    rw [lcv_cond_toReal p hEI hx] at h
    rw [← ENNReal.ofReal_mul hθ0, lcv_ofReal3 (mul_nonneg hθ0 (hFw x)) (measure_ne_top _ _)
      (measure_ne_top _ _)]
    have eR : mu p (E ∩ AK n m x) * mu p (Igt n) =
        ENNReal.ofReal ((mu p (E ∩ AK n m x)).toReal * (mu p (Igt n)).toReal) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [eR]
    refine ENNReal.ofReal_le_ofReal ?_
    set a := (mu p (E ∩ AK n m x)).toReal
    set t := (mu p (AK n m x ∩ Igt n)).toReal
    set i := (mu p (Igt n)).toReal
    set e := (mu p E).toReal
    have : a * i = (a / t * i / e) * (t * e) := by field_simp
    rw [this]
    calc (1 - θ) * Fw x * t * e = ((1 - θ) * Fw x) * (t * e) := by ring
      _ ≤ (a / t * i / e) * (t * e) := mul_le_mul_of_nonneg_right h (by positivity)

lemma lcv_gG {cond i e c0 K1 δ : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) (hc0 : 0 < c0) (hδ : 0 < δ)
    (hi : 0 < i) (hcond0 : 0 ≤ cond) (hcond : cond ≤ K1 / (δ ^ 2 * n))
    (hlow : c0 / n * i ≤ e) : cond * i / e ≤ K1 / (δ ^ 2 * c0) := by
  have h0 : 0 < c0 / n * i := by positivity
  calc cond * i / e ≤ cond * i / (c0 / n * i) :=
        div_le_div_of_nonneg_left (by positivity) h0 hlow
    _ = cond * n / c0 := by field_simp
    _ ≤ K1 / (δ ^ 2 * n) * n / c0 := by gcongr
    _ = K1 / (δ ^ 2 * c0) := by field_simp

lemma lcv_hFS (p : unitInterval) {n m : ℕ} {E : Set Seq} (hEm : MeasurableSet E)
    {x : List Sym} (hx : 0 < x.length) {R θ : ℝ} (hθ : 0 ≤ θ)
    (h : mu p (AK n m x ∩ E) ≠ 0 →
      1 - θ ≤ ((mu p)[FSupEv n x.length R | AK n m x ∩ E]).toReal) :
    mu p ((E ∩ AK n m x) \ FSupEv n x.length R) ≤ ENNReal.ofReal θ * mu p (E ∩ AK n m x) := by
  have hT : MeasurableSet (AK n m x ∩ E) := (measurableSet_AK hx).inter hEm
  have hS : MeasurableSet (FSupEv n x.length R) := (depOn_FSupEv n x.length R).measurableSet
  rw [Set.inter_comm E]
  by_cases h0 : mu p (AK n m x ∩ E) = 0
  · rw [h0, mul_zero]; exact (measure_mono diff_subset).trans h0.le
  have h1 := h h0
  rw [cond_apply hT, ENNReal.toReal_mul, ENNReal.toReal_inv] at h1
  have ht : 0 < (mu p (AK n m x ∩ E)).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have h2 : (1 - θ) * (mu p (AK n m x ∩ E)).toReal ≤
      (mu p (AK n m x ∩ E ∩ FSupEv n x.length R)).toReal := by
    rw [inv_mul_eq_div, le_div_iff₀ ht] at h1; linarith
  have h3 : (mu p (AK n m x ∩ E ∩ FSupEv n x.length R)).toReal +
      (mu p ((AK n m x ∩ E) \ FSupEv n x.length R)).toReal = (mu p (AK n m x ∩ E)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_diff₀ _ hS.nullMeasurableSet]
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hθ]
  linarith

lemma lcv_hGA {n h c : ℕ} {δ A : ℝ} (hsmall : A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 < n) :
    LocalEvent n h c ∩ ep_U n δ A h c ⊆ LocalEvent n h c ∩
      ⋃ x ∈ {x | InU n δ A h c x.length (frkc x)}, lcv_AKp n (mh δ h) x := by
  rintro X ⟨hE, hK1, hK2, hQ⟩
  have hA := lcv_mem_AK_pref X n (mh δ h)
  refine ⟨hE, Set.mem_iUnion₂.2 ⟨pref X (KH X n (mh δ h)), ?_, ?_, hA⟩⟩
  · show InU n δ A h c (pref X (KH X n (mh δ h))).length (frkc (pref X (KH X n (mh δ h))))
    rw [pref_length, ← ep_QH_AK hA]
    exact ⟨hK1, hK2, by linarith [(abs_le.1 hQ).1], by linarith [(abs_le.1 hQ).2]⟩
  · rw [pref_length]
    have : (0 : ℝ) < KH X n (mh δ h) := by linarith
    exact_mod_cast this

open Sheffield AO
open Sheffield.Proved.VC (shiftBy)
/-- The box `[1 − A²δ²H², 1 − δ²H²/A²] × [V − AδH, V + AδH]`. -/
def lcv_box (A δ H V : ℝ) : Set (ℝ × ℝ) :=
  Icc (1 - A ^ 2 * δ ^ 2 * H ^ 2) (1 - δ ^ 2 * H ^ 2 / A ^ 2) ×ˢ Icc (V - A * δ * H) (V + A * δ * H)

lemma lcv_InU_iff {n : ℕ} (hn : 0 < (n : ℝ)) (δ A : ℝ) (hA : A ≠ 0) (h c k l : ℕ) :
    InU n δ A h c k l ↔
      ((k : ℝ) / n, (l : ℝ) / √(n : ℝ)) ∈ lcv_box A δ ((h : ℝ) / √(n : ℝ)) ((c : ℝ) / √(n : ℝ)) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn.le
  have e1 : (1 - A ^ 2 * δ ^ 2 * ((h : ℝ) / √(n : ℝ)) ^ 2) * n = n - A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by
    rw [div_pow, hss]; field_simp
  have e2 : (1 - δ ^ 2 * ((h : ℝ) / √(n : ℝ)) ^ 2 / A ^ 2) * n = n - δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2 := by
    rw [div_pow, hss]; field_simp
  have e3 : ((c : ℝ) / √(n : ℝ) - A * δ * ((h : ℝ) / √(n : ℝ))) * √(n : ℝ) = c - A * δ * h := by
    field_simp
  have e4 : ((c : ℝ) / √(n : ℝ) + A * δ * ((h : ℝ) / √(n : ℝ))) * √(n : ℝ) = c + A * δ * h := by
    field_simp
  have i1 : ((n : ℝ) - A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ k) ↔
      1 - A ^ 2 * δ ^ 2 * ((h : ℝ) / √(n : ℝ)) ^ 2 ≤ (k : ℝ) / n := by rw [le_div_iff₀ hn, e1]
  have i2 : ((k : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2) ↔
      (k : ℝ) / n ≤ 1 - δ ^ 2 * ((h : ℝ) / √(n : ℝ)) ^ 2 / A ^ 2 := by rw [div_le_iff₀ hn, e2]
  have i3 : ((c : ℝ) - A * δ * h ≤ l) ↔
      (c : ℝ) / √(n : ℝ) - A * δ * ((h : ℝ) / √(n : ℝ)) ≤ (l : ℝ) / √(n : ℝ) := by
    rw [le_div_iff₀ hs, e3]
  have i4 : ((l : ℝ) ≤ c + A * δ * h) ↔
      (l : ℝ) / √(n : ℝ) ≤ (c : ℝ) / √(n : ℝ) + A * δ * ((h : ℝ) / √(n : ℝ)) := by
    rw [div_le_iff₀ hs, e4]
  unfold InU lcv_box
  simp only [Set.mem_prod, Set.mem_Icc]
  rw [← i1, ← i2, ← i3, ← i4]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- Real facts about the inner box `lcv_box A` and outer box `lcv_box (2A)`. -/
lemma lcv_box_facts {A C δ H V : ℝ} (hA : 1 < A) (hC : 1 < C) (hδ : 0 < δ)
    (hH1 : 1 / C ≤ H) (hH2 : H ≤ C) (hV1 : 1 / C ≤ V) (hV2 : V ≤ C)
    (hsm : 4 * A * C ^ 2 * δ ≤ 1) :
    0 < (δ / (A * C)) ^ 2 / 2 ∧ 0 ≤ 1 - (2 * A) ^ 2 * δ ^ 2 * H ^ 2 ∧
    1 - (2 * A) ^ 2 * δ ^ 2 * H ^ 2 + (δ / (A * C)) ^ 2 / 2 ≤ 1 - A ^ 2 * δ ^ 2 * H ^ 2 ∧
    1 - A ^ 2 * δ ^ 2 * H ^ 2 ≤ 1 - δ ^ 2 * H ^ 2 / A ^ 2 ∧
    1 - δ ^ 2 * H ^ 2 / A ^ 2 + (δ / (A * C)) ^ 2 / 2 ≤ 1 - δ ^ 2 * H ^ 2 / (2 * A) ^ 2 ∧
    1 - δ ^ 2 * H ^ 2 / (2 * A) ^ 2 < 1 ∧
    0 ≤ V - 2 * A * δ * H ∧ V - 2 * A * δ * H + (δ / (A * C)) ^ 2 / 2 ≤ V - A * δ * H ∧
    V - A * δ * H ≤ V + A * δ * H ∧ V + A * δ * H + (δ / (A * C)) ^ 2 / 2 ≤ V + 2 * A * δ * H ∧
    V + 2 * A * δ * H ≤ 2 * C ∧
    1 / 2 < 1 - (2 * A) ^ 2 * δ ^ 2 * H ^ 2 ∧
    (2 * A) ^ 2 * δ ^ 2 * H ^ 2 ≤ 4 * A ^ 2 * δ ^ 2 * C ^ 2 ∧ 2 * A * δ * H ≤ 2 * A * δ * C ∧
    1 / (2 * C) ≤ V - 2 * A * δ * H := by
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH1
  have hAC : 1 ≤ A * C := one_le_mul_of_one_le_of_one_le hA.le hC.le
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA.le
  have hAC2 : 1 < A * C ^ 2 := one_lt_mul_of_lt_of_le hA (one_le_pow₀ hC.le)
  have hδ1 : δ ≤ 1 / 4 := by
    have h1 : δ * 1 < δ * (A * C ^ 2) := mul_lt_mul_of_pos_left hAC2 hδ
    linarith
  set D := δ / (A * C) with hD
  have hD0 : 0 < D := by positivity
  set P := A * δ * H with hP
  set Q := δ * H / A with hQ
  have hDδ : D ≤ δ := div_le_self hδ.le hAC
  have hD1 : D ≤ 1 := by linarith
  have hHC : 1 ≤ H * C := by rw [div_le_iff₀ hC0] at hH1; linarith
  have hPD : D ≤ P := by
    rw [hD, div_le_iff₀ (by positivity), hP]
    have h1 : 1 ≤ A ^ 2 * (H * C) := one_le_mul_of_one_le_of_one_le hA2 hHC
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * (A ^ 2 * (H * C)) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = A * δ * H * (A * C) := by ring
  have hQD : D ≤ Q := by
    rw [hD, hQ, div_le_div_iff₀ (by positivity) hA0]
    calc δ * A = δ * A * 1 := (mul_one _).symm
      _ ≤ δ * A * (H * C) := mul_le_mul_of_nonneg_left hHC (by positivity)
      _ = δ * H * (A * C) := by ring
  have hPC : P ≤ A * δ * C := by rw [hP]; exact mul_le_mul_of_nonneg_left hH2 (by positivity)
  have hP4 : A * δ * C ≤ 1 / (4 * C) := by
    rw [le_div_iff₀ (by positivity)]
    have : A * δ * C * (4 * C) = 4 * A * C ^ 2 * δ := by ring
    linarith
  have hP4' : 1 / (4 * C) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hP0 : 0 < P := by positivity
  have hQ0 : 0 < Q := by positivity
  have hPq : P ≤ 1 / 4 := by linarith
  have hP2 : P ^ 2 ≤ 1 / 16 := by
    have := mul_le_mul hPq hPq hP0.le (by norm_num)
    rw [sq]; linarith
  have e1 : (2 * A) ^ 2 * δ ^ 2 * H ^ 2 = 4 * P ^ 2 := by rw [hP]; ring
  have e2 : A ^ 2 * δ ^ 2 * H ^ 2 = P ^ 2 := by rw [hP]; ring
  have e3 : δ ^ 2 * H ^ 2 / A ^ 2 = Q ^ 2 := by rw [hQ]; ring
  have e4 : δ ^ 2 * H ^ 2 / (2 * A) ^ 2 = Q ^ 2 / 4 := by rw [hQ]; ring
  have e5 : 2 * A * δ * H = 2 * P := by rw [hP]; ring
  have hQP : Q ≤ P := by
    rw [hQ, hP, div_le_iff₀ hA0]
    calc δ * H = δ * H * 1 := (mul_one _).symm
      _ ≤ δ * H * A ^ 2 := mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = A * δ * H * A := by ring
  have hVP : 1 / (2 * C) ≤ V - 2 * P := by
    have h1 : 1 / C - 1 / (2 * C) = 1 / (2 * C) := by ring
    have h2 : 2 * (1 / (4 * C)) = 1 / (2 * C) := by ring
    linarith
  have hDP2 : D ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hD0.le hPD 2
  have hDQ2 : D ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hD0.le hQD 2
  have hQP2 : Q ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hQ0.le hQP 2
  have hDD : D ^ 2 ≤ D := by rw [sq]; nlinarith
  have hQs : 0 < Q ^ 2 := by positivity
  have hC2 : 0 < 1 / (2 * C) := by positivity
  have hPC2 : P ^ 2 ≤ (A * δ * C) ^ 2 := pow_le_pow_left₀ hP0.le hPC 2
  have e6 : (A * δ * C) ^ 2 = A ^ 2 * δ ^ 2 * C ^ 2 := by ring
  rw [e1, e2, e3, e4, e5]
  refine ⟨by positivity, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, hVP⟩

set_option linter.deprecated false in
lemma lcv_ER_le {a₀ : ℝ} (ha₀ : 0 < a₀) (k1 : ℤ) (k2 : ℕ) : ep_ER a₀ k1 k2 ≤ 1 + 2 / a₀ ^ 2 := by
  have hq : ∀ a b : ℕ, (3 / 4 : ℝ) ^ a * (3 / 4) ^ b ≤ 1 := fun a b =>
    mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hc : 0 ≤ 1 + 2 / a₀ ^ 2 := by positivity
  rcases le_or_gt 0 k1 with h | h
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (ep_maj_pos ha₀ a k2).1.trans
      ((mul_le_mul_of_nonneg_left (hq a k2) hc).trans (le_of_eq (mul_one _)))
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, k1 = -((a : ℤ) + 1) := ⟨(-k1 - 1).toNat, by omega⟩
    subst ha
    exact (ep_maj_neg ha₀ a k2).1.trans
      ((mul_le_mul_of_nonneg_left (hq a k2) hc).trans (le_of_eq (mul_one _)))

lemma lcv_pz_dist {n : ℕ} (hn : 0 < (n : ℝ)) {x x' : List Sym} {ζ : ℝ}
    (hd : dist (lcv_pz n x) (lcv_pz n x') ≤ ζ) :
    |(x.length : ℝ) - x'.length| ≤ ζ * n ∧ |(frkc x : ℝ) - frkc x'| ≤ ζ * √(n : ℝ) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hd
  obtain ⟨h1, h2⟩ := hd
  simp only [lcv_pz] at h1 h2
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn] at h1
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs] at h2
  exact ⟨h1, h2⟩

lemma lcv_mh_close {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {h n : ℕ} (hs : 0 < √(n : ℝ)) {C : ℝ}
    (hh2 : (h : ℝ) ≤ C * √(n : ℝ)) :
    |(mh δ h : ℝ) / √(n : ℝ) - (h : ℝ) / √(n : ℝ)| ≤ δ * C + 1 / √(n : ℝ) := by
  have hfl := Nat.lt_floor_add_one ((1 - δ) * (h : ℝ))
  have hfl2 : (⌊(1 - δ) * (h : ℝ)⌋₊ : ℝ) ≤ (1 - δ) * h :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  set y : ℝ := (⌊(1 - δ) * (h : ℝ)⌋₊ : ℝ) with hy
  have e : (mh δ h : ℝ) = y := rfl
  have e2 : (1 - δ) * (h : ℝ) = h - δ * h := by ring
  rw [e2] at hfl hfl2
  rw [e, ← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs, add_mul, one_div_mul_cancel hs.ne']
  have hδh : δ * h ≤ δ * C * √(n : ℝ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh2 hδ0
  have hδh0 : 0 ≤ δ * (h : ℝ) := by positivity
  rw [abs_le]; constructor <;> linarith

lemma lcv_hclose {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ] {u0 v0 uu η ε2 : ℝ}
    {F : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hFs : ∀ z, 0 < F z → z ∈ S)
    (hS : ∀ z ∈ S, z.1 ∈ Ioo 0 1 ∧ 1 - η ≤ z.1 ∧ |z.2 - v0| ≤ η) (huu : |uu - u0| ≤ η)
    (hunif : ∀ t c v' : ℝ, t ∈ Icc (1 - η) 1 → |c - u0| ≤ η → |v' - v0| ≤ η →
      levyProkhorovEDist (κ (t, (c, v'))) (κ (1, (u0, v0))) ≤ ENNReal.ofReal (ε2 / 2))
    (hε2 : 0 < ε2) :
    ∀ f, 0 < F (bu_tau uu f, (ext01 f (bu_tau uu f)).2) →
      levyProkhorovEDist (κ (bu_pt uu f)) (κ (1, (u0, v0))) < ENNReal.ofReal ε2 := by
  intro f hf
  obtain ⟨⟨h0, h1⟩, ht, hv⟩ := hS _ (hFs _ hf)
  rw [bu_pt_eq h0 h1]
  exact lt_of_le_of_lt (hunif _ _ _ ⟨ht, h1.le⟩ huu hv)
    ((ENNReal.ofReal_lt_ofReal_iff hε2).2 (by linarith))

/-! ### The limit law -/

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
  (hDoney : Imported.DoneyLLT) (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
  (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit)
  (MS : Imported.MeanderSupport)
  (MMA : Imported.MeanderMinNoAtom) (MQ : Imported.MeanderQuadSM) (CBE : Imported.CorrBMExists)
  (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
  (hIE : Imported.IndepTimeEval) (hSM : Imported.StrongMarkovHit) (hGR : Imported.GamblersRuin)
  (hW : Imported.WedgeExit) (hQ : Imported.QuadSurvivalLower)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include Shi Shi2 Sup MU MC ML MMA hSC MQ CBE hp0 hp1 in
/-- `ep_setup`, also exposing the defining weak-limit property of `M̂` (as in `last_conv`). -/
lemma lcv_setup :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧
      (∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
        Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
            F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
            (mu p {X | (window X 1 n).orders = []}).toReal)
          atTop (𝓝 (∫ γ, F γ ∂Mhat))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 1 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ,
        √(n : ℝ) / C ≤ m → (m : ℝ) ≤ C * √(n : ℝ) →
        levyProkhorovDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) ≤ ε) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : Ω → PathL), IsCorrBM P p Z ∧ IsQuadSM P Z (Mhat.map ep_fwd) := by
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hMp, hMLaw, hconv⟩ :=
    no_order_conv_ML (P' := Cc.P) Shi Shi2 Sup MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp1
  obtain ⟨Ω, mΩ, P, hP, Z, hZ⟩ := CBE p hp0 hp1
  refine ⟨Mhat, hMp, hconv, fun ε hε C hC => last_conv_of hconv (fun u hu a h1 h2 =>
    MMA Cc.P (Bs Cc.B) (hB_s Cc.hB) (hind_s Cc.hind) p hp0 hp1 Mhat hMp hMLaw u hu a h1 h2) hε hC,
    Ω, mΩ, P, hP, Z, hZ, MQ Cc.P (Bs Cc.B) (hB_s Cc.hB) (hind_s Cc.hind) p hp0 hp1 Mhat hMp hMLaw
      P Z hZ⟩

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 in
/-- **Theorem `thm-local-conv`.** -/
theorem local_conv :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧
      (∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
        Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
            F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
            (mu p {X | (window X 1 n).orders = []}).toReal)
          atTop (𝓝 (∫ γ, F γ ∂Mhat))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 1 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ,
        √(n : ℝ) / C ≤ m → (m : ℝ) ≤ C * √(n : ℝ) →
        levyProkhorovDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) ≤ ε) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : Ω → PathL), IsCorrBM P p Z ∧ IsQuadSM P Z (Mhat.map ep_fwd)) ∧
      ∀ (κ : Kernel (ℝ × (ℝ × ℝ)) PathU) [IsMarkovKernel κ],
        IsQuadMarkov (Mhat.map ep_fwd) → IsBridgeKernel (Mhat.map ep_fwd) κ →
        ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 1 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h c : ℕ,
          √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
          (c : ℝ) ≤ C * √(n : ℝ) → Even (n + h + c) →
          levyProkhorovDist (((mu p)[|LocalEvent n h c]).map (lcv_Zn n))
            (κ (1, ((h : ℝ) / √(n : ℝ), (c : ℝ) / √(n : ℝ)))) ≤ ε := by
  obtain ⟨Mhat, hMp, hconv, hLPc, Ω, mΩ, P, hP, Z, hZ, hρ⟩ :=
    lcv_setup hSC Shi Shi2 Sup MU MC ML MMA MQ CBE hp0 hp1
  refine ⟨Mhat, hMp, hconv, hLPc, ⟨Ω, mΩ, P, hP, Z, hZ, hρ⟩, ?_⟩
  intro κ _ hM hκ ε hε C hC
  have hC0 : 0 < C := by linarith
  have hpos : ∀ᵐ f ∂(Mhat.map ep_fwd), ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2 := hρ.2.1.mono fun f hf => hf.2
  -- the accuracy parameters
  set θ : ℝ := min (1 / 10) (ε / 40) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 10 := min_le_left _ _
  have hθε : θ ≤ ε / 40 := min_le_right _ _
  -- constants from the analytic inputs
  obtain ⟨η, hη0, hη1, hunif⟩ := bm_uniform hpos hM hκ (ε := θ / 2) (by positivity) hC.le
  obtain ⟨A, hA1, δs1, hδs1, hEP⟩ := prop_no_order_endpoint hSC hLC hHJ hNA hDoney Shi Shi2 Sup
    MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 hC (q := θ) hθ0
  have hA0 : 0 < A := by linarith
  obtain ⟨δs2, hδs2, B, hB0, hreg⟩ :=
    no_order_reg hSC hLC hHJ hNA hDoney hp0 hp1 C hC A hA0 θ hθ0 (by linarith)
  obtain ⟨δs3, hδs3, hcont⟩ :=
    no_order_cont hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 θ hθ0 (by linarith) C hC A hA0
  obtain ⟨KE, a0E, hKE, ha0E, hER⟩ := prop_endpoint_realization hSC hLC hHJ hNA hDoney hp0 hp1
    Sup C hC (1 / (2 * C)) (by positivity)
  obtain ⟨c0, hc0, n0L, hlow⟩ :=
    no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 Sup MU MC ML MS C hC
  -- the mesh `δ`
  set δ : ℝ := min (min (min δs1 δs2) (min δs3 (1 / 4)))
    (min (ε / (8 * B)) (η / (8 * A ^ 2 * C ^ 2))) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (lt_min hδs1 hδs2) (lt_min hδs3 (by norm_num)))
    (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ δs1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ δs2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ δs3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδB : δ ≤ ε / (8 * B) := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / (8 * A ^ 2 * C ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hBδ : B * δ ≤ ε / 8 := by
    rw [le_div_iff₀ (by positivity)] at hδB; linarith
  have hηδ : 8 * A ^ 2 * C ^ 2 * δ ≤ η := by
    rw [le_div_iff₀ (by positivity)] at hδη; linarith
  have hAC : 1 < A * C := one_lt_mul_of_lt_of_le hA1 hC.le
  have hAδC : 0 < A * δ * C := by positivity
  have hk1 : 2 * A * δ * C ≤ 8 * A ^ 2 * C ^ 2 * δ := by
    have : 2 * A * δ * C * 1 ≤ 2 * A * δ * C * (4 * (A * C)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hk2 : 4 * A * C ^ 2 * δ ≤ 8 * A ^ 2 * C ^ 2 * δ := by
    have : 4 * A * C ^ 2 * δ * 1 ≤ 4 * A * C ^ 2 * δ * (2 * A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hk3 : 4 * A ^ 2 * δ ^ 2 * C ^ 2 ≤ 8 * A ^ 2 * C ^ 2 * δ := by
    have : 8 * A ^ 2 * C ^ 2 * δ * (δ / 2) ≤ 8 * A ^ 2 * C ^ 2 * δ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : 8 * A ^ 2 * C ^ 2 * δ * (δ / 2) = 4 * A ^ 2 * δ ^ 2 * C ^ 2 := by ring
    linarith
  have hk4 : δ * C ≤ 8 * A ^ 2 * C ^ 2 * δ / 2 := by
    have : δ * C * 1 ≤ δ * C * (4 * (A * C) * A) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hsm : 4 * A * C ^ 2 * δ ≤ 1 := by linarith
  -- δ-dependent constants
  obtain ⟨N1, hN1⟩ := hEP δ hδ0 hδ1
  obtain ⟨ζs, hζs, hcont'⟩ := hcont δ hδ0 hδ3
  obtain ⟨n0C, hn0C⟩ := hcont' ζs hζs le_rfl
  obtain ⟨NE, hNE⟩ := hER δ hδ0 hδ4
  set cM : ℝ := 1 + 2 / a0E ^ 2 with hcM
  set G : ℝ := KE * cM / (δ ^ 2 * c0) with hGdef
  have hG : 0 ≤ G := by positivity
  set m0 : ℝ := (δ / (A * C)) ^ 2 / 2 with hm0def
  have hm0 : 0 < m0 := by positivity
  obtain ⟨L, hL, hWt⟩ := lcv_weight hG hζs hm0 (show (0 : ℝ) < 2 * C by positivity) hθ0.le
    (by linarith : θ < 1)
  set θ' : ℝ := θ / (4 * (G + 1)) with hθ'def
  have hθ'0 : 0 < θ' := by positivity
  obtain ⟨rM, hrM, hMod⟩ := lcv_exists_Mod Mhat (a := ε / 4) (θ := θ') (by positivity) hθ'0
  set r : ℝ := min rM (min (ε / 8) (θ / (4 * (L + G + 1)))) with hrdef
  have hr0 : 0 < r := lt_min hrM (lt_min (by positivity) (by positivity))
  have hrM' : r ≤ rM := min_le_left _ _
  have hr8 : r ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hrL : r ≤ θ / (4 * (L + G + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hMod' : Mhat (lcv_Mod r (ε / 4))ᶜ ≤ ENNReal.ofReal θ' :=
    (measure_mono (compl_subset_compl.2 (lcv_Mod_anti hrM'))).trans hMod
  have hβ' : G * θ' + (L + G) * r ≤ θ := by
    have h1 : G * θ' ≤ θ / 4 := by
      rw [hθ'def, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (L + G) * r ≤ θ / 4 := by
      have := mul_le_mul_of_nonneg_left hrL (by positivity : (0 : ℝ) ≤ L + G)
      refine this.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨N2, hN2⟩ := hLPc (r / 2) (by positivity) (4 * C) (by linarith)
  obtain ⟨N3, hN3⟩ := exists_nat_ge (16 * C ^ 2 + 4 / η ^ 2)
  refine ⟨max (max (max N1 n0C) (max NE n0L)) (max N2 (N3 + 1)), ?_⟩
  intro n hn h c hh1 hh2 hc1 hc2 hpar
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have hnC : n0C ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  have hnE : NE ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hnL : n0L ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hnN2 : N2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnN3 : N3 + 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnR.le
  have hN3n : (N3 : ℝ) ≤ n := by exact_mod_cast (show N3 ≤ n by omega)
  have hη2 : 0 ≤ 4 / η ^ 2 := by positivity
  have hn16 : 16 * C ^ 2 ≤ (n : ℝ) := by linarith
  have hsη : 1 / √(n : ℝ) ≤ η / 2 := by
    have h1 : 2 / η ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by positivity) hnR.le, div_pow]; norm_num; linarith [sq_nonneg C]
    rw [div_le_iff₀ hs]
    calc (1 : ℝ) = η / 2 * (2 / η) := by field_simp
      _ ≤ η / 2 * √(n : ℝ) := by gcongr
  obtain ⟨hm1', hm2', hm1⟩ := ep_mh_range hδ0 (by linarith : δ < 1 / 2) hC hn16 hh1 hh2
  set m := mh δ h with hmdef
  have : IsProbabilityMeasure (lcLaw p n m) := by rw [lcLaw_eq hn1 hm1]; infer_instance
  have hLP : levyProkhorovEDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) <
      ENNReal.ofReal r := by
    have hne := levyProkhorovEDist_ne_top (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ))))
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).2
      (lt_of_le_of_lt (hN2 n hnN2 m hm1' hm2') (by linarith))
  -- the event
  set E := LocalEvent n h c with hEdef
  have hEm : MeasurableSet E := measurableSet_LocalEvent n h c
  have hEI : E ⊆ Igt n := fun X hX => ep_Igt_of_LE hX
  have hi : 0 < (mu p (Igt n)).toReal :=
    ENNReal.toReal_pos (kq_Igt_pos p n).ne' (measure_ne_top _ _)
  have hlowE := hlow n hnL h c hh1 hh2 hc1 hc2 hpar
  have he : 0 < (mu p E).toReal := lt_of_lt_of_le (by positivity) hlowE
  have hE0 : mu p E ≠ 0 := (ENNReal.toReal_pos_iff.1 he).1.ne'
  -- rescaled parameters
  set H : ℝ := (h : ℝ) / √(n : ℝ) with hHdef
  set V0 : ℝ := (c : ℝ) / √(n : ℝ) with hV0def
  have hH1 : 1 / C ≤ H := by rw [hHdef, le_div_iff₀ hs, one_div_mul_eq_div]; exact hh1
  have hH2 : H ≤ C := by rw [hHdef, div_le_iff₀ hs]; exact hh2
  have hV1 : 1 / C ≤ V0 := by rw [hV0def, le_div_iff₀ hs, one_div_mul_eq_div]; exact hc1
  have hV2 : V0 ≤ C := by rw [hV0def, div_le_iff₀ hs]; exact hc2
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f12, f13, f14, f15⟩ :=
    lcv_box_facts hA1 hC hδ0 hH1 hH2 hV1 hV2 hsm
  have hh0 : 0 < h := by
    have : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
    exact_mod_cast this
  have hnC2 : (n : ℝ) ≤ C ^ 2 * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hh1 hC0.le
    rw [mul_div_cancel₀ _ hC0.ne'] at this
    have h2 := pow_le_pow_left₀ hs.le this 2
    rw [hss, mul_pow] at h2; exact h2
  -- the realization set and the weight
  set Rr : Set (List Sym) := {x | 0 < x.length ∧ mu p (AK n m x ∩ Igt n) ≠ 0} with hRr
  have hgG : ∀ x ∈ Rr, lcv_pz n x ∈ lcv_box (2 * A) δ H V0 → lcv_g p n m E x ≤ G := by
    rintro x ⟨hx, hx0⟩ hxB
    have hxn : x.length < n := by
      have h1 : (x.length : ℝ) / n < 1 := lt_of_le_of_lt hxB.1.2 f5
      rw [div_lt_one hnR] at h1; exact_mod_cast h1
    have hfr : 1 / (2 * C) * √(n : ℝ) ≤ frkc x := by
      have h1 : 1 / (2 * C) ≤ (frkc x : ℝ) / √(n : ℝ) := f15.trans hxB.2.1
      rwa [le_div_iff₀ hs] at h1
    obtain ⟨k1, -, hk1b, k2, hk2, hcell⟩ :=
      ep_cover (c := c) hxn hδ0 (by linarith) hC hh0 hnC2
    have hc := hNE n hnE h c hh1 hh2 hc1 hc2 k1 k2 hk1b hk2 x hcell hfr
    rw [← lcv_Igt_eq] at hc
    have hc' : ((mu p)[E | AK n m x ∩ Igt n]).toReal ≤ KE * cM / (δ ^ 2 * n) :=
      hc.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lcv_ER_le ha0E k1 k2) hKE.le) (by positivity))
    exact lcv_gG hnR hc0 hδ0 hi ENNReal.toReal_nonneg hc' hlowE
  have hgq : ∀ x ∈ Rr, ∀ x' ∈ Rr, lcv_pz n x ∈ lcv_box (2 * A) δ H V0 →
      lcv_pz n x' ∈ lcv_box (2 * A) δ H V0 → dist (lcv_pz n x) (lcv_pz n x') ≤ ζs →
      (1 - θ) * lcv_g p n m E x' ≤ lcv_g p n m E x := by
    rintro x ⟨hx, hx0⟩ x' ⟨hx', hx0'⟩ hxB hxB' hd
    have hU := (lcv_InU_iff hnR δ (2 * A) (by positivity) h c x.length (frkc x)).2 hxB
    have hU' := (lcv_InU_iff hnR δ (2 * A) (by positivity) h c x'.length (frkc x')).2 hxB'
    obtain ⟨hd1, hd2⟩ := lcv_pz_dist hnR hd
    rw [lcv_Igt_eq] at hx0 hx0'
    have h00 : |(h : ℝ) - h| ≤ ζs * √(n : ℝ) := by rw [sub_self, abs_zero]; positivity
    have h00' : |(c : ℝ) - c| ≤ ζs * √(n : ℝ) := by rw [sub_self, abs_zero]; positivity
    obtain ⟨hpos', hlo, -⟩ := hn0C n hnC h c h c hh1 hh2 hc1 hc2 hh1 hh2 hc1 hc2 h00 h00' hpar
      hpar x x' hU hU' hd1 hd2 hx0 hx0'
    have hlo' := (le_div_iff₀ hpos').1 hlo
    unfold lcv_g
    rw [lcv_Igt_eq]
    have := mul_le_mul_of_nonneg_right hlo' (div_nonneg hi.le he.le)
    rw [lcv_Igt_eq] at this
    calc (1 - θ) * (((mu p)[E | AK n m x' ∩ {X | (n : ℕ∞) < Itime X}]).toReal *
          (mu p {X | (n : ℕ∞) < Itime X}).toReal / (mu p E).toReal) =
        (1 - θ) * ((mu p)[E | AK n m x' ∩ {X | (n : ℕ∞) < Itime X}]).toReal *
          ((mu p {X | (n : ℕ∞) < Itime X}).toReal / (mu p E).toReal) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨F, hF0, hFG, hFL, hFs, hFin, hFout⟩ := hWt
    (1 - A ^ 2 * δ ^ 2 * H ^ 2) (1 - δ ^ 2 * H ^ 2 / A ^ 2) (V0 - A * δ * H) (V0 + A * δ * H)
    (1 - (2 * A) ^ 2 * δ ^ 2 * H ^ 2) (1 - δ ^ 2 * H ^ 2 / (2 * A) ^ 2)
    (V0 - 2 * A * δ * H) (V0 + 2 * A * δ * H)
    f1 f2 f3 f4 f5.le f6 f7 f8 f9 f10
    (lcv_pz n) Rr (lcv_g p n m E) (fun x => lcv_g_nonneg p n m E x) hgG hgq
  -- the inputs of `lcv_step`
  set Gd : List Sym → Prop := fun x => InU n δ A h c x.length (frkc x) with hGd
  have h12 := lcv_h12 p hEI hE0 (by linarith : θ ≤ 1) (fun x => F (lcv_pz n x))
    (fun x => hF0 _) Gd
    (fun x hx hx0 hGx => hFin x ⟨hx, hx0⟩ ((lcv_InU_iff hnR δ A hA0.ne' h c _ _).1 hGx))
    (fun x hx hx0 => hFout x ⟨hx, hx0⟩)
  have hsmall : A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 < n := by
    have h1 : (h : ℝ) ^ 2 ≤ C ^ 2 * n := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg h) hh2 2
      rwa [mul_pow, hss] at this
    have h2 : A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ A ^ 2 * δ ^ 2 * (C ^ 2 * n) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : A ^ 2 * δ ^ 2 * C ^ 2 < 1 := by linarith
    have h4 : A ^ 2 * δ ^ 2 * (C ^ 2 * n) = (A ^ 2 * δ ^ 2 * C ^ 2) * n := by ring
    have h5 : (A ^ 2 * δ ^ 2 * C ^ 2) * n < 1 * n := mul_lt_mul_of_pos_right h3 hnR
    linarith
  have hGA : (1 - θ) * (mu p E).toReal ≤
      (mu p (E ∩ ⋃ x ∈ {x | Gd x}, lcv_AKp n m x)).toReal :=
    (hN1 n hnN1 h c hh1 hh2 hc1 hc2).1.trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (lcv_hGA hsmall)))
  have hFS : ∀ x, Gd x → 0 < x.length →
      mu p ((E ∩ AK n m x) \ FSupEv n x.length (B * δ * √(n : ℝ))) ≤
        ENNReal.ofReal θ * mu p (E ∩ AK n m x) := fun x hGx hx =>
    lcv_hFS p hEm hx hθ0.le
      (fun h0 => hreg n hn1 δ hδ0 hδ2 h c hh1 hh2 hc1 hc2 x hGx h0)
  have hRε : B * δ * √(n : ℝ) / √(n : ℝ) < ε / 4 := by
    rw [mul_div_assoc, div_self hs.ne', mul_one]; linarith
  have hFsup : ∀ z, 0 < F z → z.1 ∈ Ioo (1 / 2) 1 := fun z hz =>
    ⟨lt_of_lt_of_le f12 (hFs z hz).1.1, lt_of_le_of_lt (hFs z hz).1.2 f5⟩
  have huu : |(m : ℝ) / √(n : ℝ) - H| ≤ η := by
    have := lcv_mh_close hδ0.le (by linarith) hs hh2
    linarith
  have hclose := lcv_hclose (κ := κ) (S := lcv_box (2 * A) δ H V0) (F := F) (ε2 := θ)
    (uu := (m : ℝ) / √(n : ℝ)) hFs
    (fun z hz => ⟨⟨by linarith [hz.1.1], lt_of_le_of_lt hz.1.2 f5⟩, by linarith [hz.1.1],
      abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩)
    huu ((hunif H V0 ⟨hH1, hH2⟩ ⟨hV1, hV2⟩).1) hθ0
  have key := lcv_step p hn1 hm1 hEm hEI hE0 hpos hM hκ (κ0 := κ (1, (H, V0))) hG hL
    (by norm_num : (0 : ℝ) < 1 / 2) hF0 hFG hFL hFsup (θ := θ) (β := θ) (ε1 := ε / 4)
    (a' := ε / 4) (θ' := θ') (ε2 := θ) (ε := ε) hθ0.le hθ1 hθ0.le le_rfl (by positivity)
    (by positivity) hr0 hθ0 le_rfl (by linarith) (by linarith) hclose Gd h12.1 h12.2 hGA hFS
    (by positivity) hRε hLP hMod' hθ'0.le hβ'
  exact ENNReal.toReal_le_of_le_ofReal hε.le key

end main

end FK2
end GMS
