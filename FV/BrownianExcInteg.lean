import FV.BrownianExcKernel

/-!
# FV §2, Lemma `lem:bi-integrated` (integrated bridge criterion) on path space

`fvx_integrated`: let `μₙ` be tight probability measures on `C([0,T], ℝ²)` with both endpoint
values tending to `0` in probability, such that every subsequential limit has its marginals at
deterministic interior times supported in `W`, and such that the integrated bridge identity
`eq:bi-integrated` holds asymptotically for rational `0 < a < c < T`, bounded continuous
finite-dimensional functionals `F(Z(τ₀), …, Z(τ_j))` of `Z|_{[a,c]}` and continuous compactly
supported `g` on `W × W`. Then `μₙ` converges weakly to the (unique) Brownian excursion law
in `W` of duration `T` — in particular this law exists.

Proof as in the paper: Prokhorov (Mathlib `isCompact_closure_of_isTightMeasureSet`), passage to
the limit in `eq:bi-integrated` along a subsequence (continuous mapping + weak continuity of the
bridge kernel, `fvx_Kcg_continuous`), removal of the cutoffs `g`, Proposition
`prop:bi-identification` (`fvx_isExc_of_cond`), uniqueness (`fvx_IsExc_unique`), and "every
cluster point is the same ⇒ convergence" (`IsCompact.tendsto_nhds_of_unique_mapClusterPt`).

Deviations (documented):
* wedge `W` (identity covariance) instead of the quadrant `D` with covariance `Σ`; the whitening
  map is in `FV/BrownianExcWhite.lean`;
* the integrated identity is required only for finite-dimensional path functionals `F(Z(τ))`
  (a weaker hypothesis than for all bounded continuous path functionals on `[a,c]`, since the
  finite-dimensional marginals of the killed bridge path law are the densities
  `eq:bi-bridge-density`); accordingly `K_{a,c}F` is `fvx_Kc`;
* "convergence in probability of the endpoint values" is `μₙ{‖Z(0)‖ > ε or ‖Z(T)‖ > ε} → 0`.
-/

open Real MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal
noncomputable section
namespace FV

/-- The open set `W × W` in Cartesian coordinates. -/
abbrev fvx_WW (ω : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) := fvx_Wc ω ×ˢ fvx_Wc ω

lemma fvx_WW_open (ω : ℝ) : IsOpen (fvx_WW ω) := (fvx_Wc_open ω).prod (fvx_Wc_open ω)

lemma fvx_WW_compl_ne (ω : ℝ) : (fvx_WW ω)ᶜ.Nonempty := by
  refine ⟨((0, 0), (0, 0)), fun h => ?_⟩
  have := h.1.2.1
  simp [polarCoord_apply] at this

/-- Endpoints of a subsequential limit vanish. -/
lemma fvx_limit_endpoints {T : ℝ} (hT : 0 < T) (μn : ℕ → ProbabilityMeasure (fvx_E T))
    (hend : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μn n : Measure (fvx_E T))
      {f | ε < ‖fvx_ev hT 0 f‖ ∨ ε < ‖fvx_ev hT T f‖}) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {ν : ProbabilityMeasure (fvx_E T)}
    (hlim : Tendsto (μn ∘ ψ) atTop (𝓝 ν)) :
    ∀ᵐ f ∂(ν : Measure (fvx_E T)), fvx_ev hT 0 f = 0 ∧ fvx_ev hT T f = 0 := by
  set G : ℕ → Set (fvx_E T) := fun k =>
    {f | 1 / ((k : ℝ) + 1) < ‖fvx_ev hT 0 f‖ ∨ 1 / ((k : ℝ) + 1) < ‖fvx_ev hT T f‖}
  have hG : ∀ k, (ν : Measure (fvx_E T)) (G k) = 0 := by
    intro k
    have hopen : IsOpen (G k) := by
      simp only [G, ofPred_or]
      exact (isOpen_lt continuous_const (continuous_norm.comp (fvx_ev_continuous hT 0))).union
          (isOpen_lt continuous_const (continuous_norm.comp (fvx_ev_continuous hT T)))
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
    have h2 : Tendsto (fun n => ((μn ∘ ψ) n : Measure (fvx_E T)) (G k)) atTop (𝓝 0) :=
      (hend _ (by positivity)).comp hψ.tendsto_atTop
    rw [h2.liminf_eq] at h1
    exact le_antisymm h1 bot_le
  have hae : ∀ᵐ f ∂(ν : Measure (fvx_E T)), ∀ k, f ∉ G k :=
    ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1 (hG k)
  filter_upwards [hae] with f hf
  have hle : ∀ k : ℕ, ‖fvx_ev hT 0 f‖ ≤ 1 / ((k : ℝ) + 1) ∧ ‖fvx_ev hT T f‖ ≤ 1 / ((k : ℝ) + 1) :=
    fun k => by
      have := hf k
      simp only [G, mem_ofPred_eq, not_or, not_lt] at this
      exact this
  have z0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k => (hle k).1
  have zT := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k => (hle k).2
  exact ⟨norm_le_zero_iff.1 z0, norm_le_zero_iff.1 zT⟩

/-- Passage to the limit in `eq:bi-integrated` and removal of the cutoffs: the limit satisfies
`E F(Z(τ)) = E K_{a,c}F(Z(a), Z(c))`. -/
theorem fvx_limit_K (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {T : ℝ} (hT : 0 < T) (μn : ℕ → ProbabilityMeasure (fvx_E T)) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) {ν : ProbabilityMeasure (fvx_E T)}
    (hlim : Tendsto (μn ∘ ψ) atTop (𝓝 ν))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂(ν : Measure (fvx_E T)), fvx_ev hT s f ∈ fvx_Wc ω)
    (a c : ℝ) (ha : 0 < a) (hc : c < T) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ)
    (haτ : a < τ 0) (hτc : τ (Fin.last j) < c) (F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ)
    (hint : ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g → HasCompactSupport g →
      tsupport g ⊆ fvx_WW ω →
      Tendsto (fun n => ∫ f, (F (fun i => fvx_ev hT (τ i) f) -
        fvx_Kc ω τ a c F (fvx_ev hT a f) (fvx_ev hT c f)) * g (fvx_ev hT a f, fvx_ev hT c f)
          ∂(μn n : Measure (fvx_E T))) atTop (𝓝 0)) :
    ∫ f, F (fun i => fvx_ev hT (τ i) f) ∂(ν : Measure (fvx_E T)) =
      ∫ f, fvx_Kc ω τ a c F (fvx_ev hT a f) (fvx_ev hT c f) ∂(ν : Measure (fvx_E T)) := by
  have hτl : τ 0 ≤ τ (Fin.last j) := hτ.monotone (Fin.zero_le _)
  have hFC : ∀ z, |F z| ≤ ‖F‖ := fun z => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm z
  set Y : fvx_E T → (Fin (j + 1) → ℝ × ℝ) := fun f i => fvx_ev hT (τ i) f with hY
  have hYc : Continuous Y := continuous_pi fun i => fvx_ev_continuous hT _
  set E : fvx_E T → (ℝ × ℝ) × (ℝ × ℝ) := fun f => (fvx_ev hT a f, fvx_ev hT c f) with hE
  have hEc : Continuous E := (fvx_ev_continuous hT a).prodMk (fvx_ev_continuous hT c)
  set Kp : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => fvx_Kc ω τ a c F p.1 p.2 with hKp
  -- step 1: the identity with each cutoff
  have hid : ∀ m : ℕ, ∫ f, (F (Y f) - Kp (E f)) * fvx_cut (fvx_WW ω) m (E f)
      ∂(ν : Measure (fvx_E T)) = 0 := by
    intro m
    set g := fvx_cut (fvx_WW ω) m
    have hg := fvx_cut_continuous (fvx_WW ω) m
    have hgW := fvx_cut_tsupport_sub (fvx_WW ω) m
    have hKg := fvx_Kcg_continuous hCK ω hω1 hω2 τ hτ a c haτ hτc F.continuous.measurable hFC hg
      hgW
    set H : fvx_E T → ℝ := fun f => (F (Y f) - Kp (E f)) * g (E f) with hH
    have hHc : Continuous H := by
      have e : H = fun f => F (Y f) * g (E f) - Kp (E f) * g (E f) := by
        funext f; simp only [hH]; ring
      rw [e]
      exact ((F.continuous.comp hYc).mul (hg.comp hEc)).sub (hKg.comp hEc)
    have hHb : ∀ f, ‖H f‖ ≤ ‖F‖ + ‖F‖ := by
      intro f
      obtain ⟨g0, g1⟩ := fvx_cut_mem (fvx_WW ω) m (E f)
      have e : H f = F (Y f) * g (E f) - Kp (E f) * g (E f) := by simp only [hH]; ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_eq_abs (g _), abs_of_nonneg g0]
        calc ‖F (Y f)‖ * g (E f) ≤ ‖F‖ * 1 :=
              mul_le_mul (F.norm_coe_le_norm _) g1 g0 (norm_nonneg _)
          _ = ‖F‖ := mul_one _
      · by_cases hv : E f ∈ fvx_WW ω
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (g _), abs_of_nonneg g0]
          calc |Kp (E f)| * g (E f) ≤ ‖F‖ * 1 :=
                mul_le_mul (fvx_Kc_bound hCK ω hω1 hω2 τ hτ a c haτ hτc hFC _ _ hv.1 hv.2) g1 g0
                  (norm_nonneg _)
            _ = ‖F‖ := mul_one _
        · have : g (E f) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hv (hgW h))
          rw [this, mul_zero, norm_zero]
          positivity
    set HB := BoundedContinuousFunction.ofNormedAddCommGroup H hHc _ hHb
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) HB
    have h2 := (hint g hg (fvx_cut_hasCompactSupport (fvx_WW ω) m) hgW).comp hψ.tendsto_atTop
    simp only [HB, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1
    exact tendsto_nhds_unique h1 h2
  -- step 2: remove the cutoffs (dominated convergence)
  have hXW : ∀ᵐ f ∂(ν : Measure (fvx_E T)), E f ∈ fvx_WW ω := by
    filter_upwards [hW a ⟨ha, by linarith⟩, hW c ⟨by linarith, hc⟩] with f h1 h2
    exact ⟨h1, h2⟩
  have hm1 : Measurable (fun f => F (Y f)) := F.continuous.measurable.comp hYc.measurable
  have hm2 : Measurable (fun f => Kp (E f)) :=
    (fvx_Kc_measurable ω τ a c F.continuous.measurable).comp hEc.measurable
  have hb2 : ∀ᵐ f ∂(ν : Measure (fvx_E T)), ‖Kp (E f)‖ ≤ ‖F‖ := hXW.mono fun f hf => by
    rw [Real.norm_eq_abs]; exact fvx_Kc_bound hCK ω hω1 hω2 τ hτ a c haτ hτc hFC _ _ hf.1 hf.2
  have i1 : Integrable (fun f => F (Y f)) (ν : Measure (fvx_E T)) :=
    Integrable.of_bound hm1.aestronglyMeasurable ‖F‖ (ae_of_all _ fun f => F.norm_coe_le_norm _)
  have i2 : Integrable (fun f => Kp (E f)) (ν : Measure (fvx_E T)) :=
    Integrable.of_bound hm2.aestronglyMeasurable ‖F‖ hb2
  have hDCT := tendsto_integral_of_dominated_convergence (μ := (ν : Measure (fvx_E T)))
    (F := fun m f => (F (Y f) - Kp (E f)) * fvx_cut (fvx_WW ω) m (E f))
    (f := fun f => F (Y f) - Kp (E f)) (fun _ => ‖F‖ + ‖F‖)
    (fun m => ((hm1.sub hm2).mul
      ((fvx_cut_continuous (fvx_WW ω) m).measurable.comp hEc.measurable)).aestronglyMeasurable)
    (integrable_const _)
    (fun m => hb2.mono fun f hf => by
      obtain ⟨c0, c1⟩ := fvx_cut_mem (fvx_WW ω) m (E f)
      rw [norm_mul, Real.norm_eq_abs (fvx_cut _ m _), abs_of_nonneg c0]
      calc ‖F (Y f) - Kp (E f)‖ * fvx_cut (fvx_WW ω) m (E f)
          ≤ ‖F (Y f) - Kp (E f)‖ * 1 := by gcongr
        _ ≤ ‖F‖ + ‖F‖ := by
          rw [mul_one]; exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) hf))
    (hXW.mono fun f hf => by
      have := (fvx_cut_tendsto (fvx_WW_open ω) (fvx_WW_compl_ne ω) hf).const_mul
        (F (Y f) - Kp (E f))
      simpa using this)
  have h0 : ∫ f, (F (Y f) - Kp (E f)) ∂(ν : Measure (fvx_E T)) = 0 :=
    tendsto_nhds_unique hDCT (by simp only [hid]; exact tendsto_const_nhds)
  rw [integral_sub i1 i2, sub_eq_zero] at h0
  exact h0

/-- **Lemma `lem:bi-integrated` (integrated bridge criterion), path level.** -/
theorem fvx_integrated (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (T : ℝ) (hT : 0 < T) (μn : ℕ → ProbabilityMeasure (fvx_E T))
    (htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E T)) : Measure (fvx_E T)) | μ ∈ range μn})
    (hend : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μn n : Measure (fvx_E T))
      {f | ε < ‖fvx_ev hT 0 f‖ ∨ ε < ‖fvx_ev hT T f‖}) atTop (𝓝 0))
    (hsupp : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E T),
      Tendsto (μn ∘ ψ) atTop (𝓝 ν) →
      ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂(ν : Measure (fvx_E T)), fvx_ev hT s f ∈ fvx_Wc ω)
    (hint : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ),
      StrictMono τ → (a : ℝ) < τ 0 → τ (Fin.last j) < c →
      ∀ F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g →
        HasCompactSupport g → tsupport g ⊆ fvx_Wc ω ×ˢ fvx_Wc ω →
        Tendsto (fun n => ∫ f, (F (fun i => fvx_ev hT (τ i) f) -
          fvx_Kc ω τ a c F (fvx_ev hT a f) (fvx_ev hT c f)) * g (fvx_ev hT a f, fvx_ev hT c f)
            ∂(μn n : Measure (fvx_E T))) atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure (fvx_E T), fvx_IsExc ω T hT μ ∧ Tendsto μn atTop (𝓝 μ) := by
  have hK : IsCompact (closure (range μn)) := isCompact_closure_of_isTightMeasureSet htight
  have hclus : ∀ ν : ProbabilityMeasure (fvx_E T), MapClusterPt ν atTop μn →
      fvx_IsExc ω T hT (ν : Measure (fvx_E T)) := by
    intro ν hν
    have : IsProbabilityMeasure (ν : Measure (fvx_E T)) := ν.prop
    obtain ⟨ψ, hψ, hlim⟩ := hν.tendsto_subseq
    have hW := hsupp ψ hψ ν hlim
    exact fvx_isExc_of_cond hCK ω hω1 hω2 T hT _ (fvx_limit_endpoints hT μn hend hψ hlim) hW
      fun s u hs hu j τ hτ hsτ hτu F => fvx_limit_K hCK ω hω1 hω2 hT μn hψ hlim hW s u hs hu τ
        hτ hsτ hτu F (hint s u hs hu j τ hτ hsτ hτu F)
  have hmem : ∀ᶠ n in atTop, μn n ∈ closure (range μn) :=
    Eventually.of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨μ0, -, hμ0⟩ := hK.exists_mapClusterPt (f := atTop) (u := μn) (tendsto_principal.2 hmem)
  refine ⟨μ0, hclus μ0 hμ0, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun ν _ hν => ?_⟩
  apply Subtype.ext
  exact @fvx_IsExc_unique ω T hT _ _ ν.prop μ0.prop (hclus ν hν) (hclus μ0 hμ0)

end FV
