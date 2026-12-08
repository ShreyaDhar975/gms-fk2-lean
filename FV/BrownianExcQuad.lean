import FV.BrownianExcWhite

/-!
# FV §2: transport to the quadrant (correlated quadrant excursion), Lemma `lem:bi-integrated`
in the paper's form

Let `e : ℝ² ≃ₜ ℝ²` be a homeomorphism with `e 0 = 0` mapping a set `S` onto the wedge `W`
(`x ∈ S ↔ e x ∈ W`). For the paper, `e` is the whitening map `fvx_whiteH p` and `S = D` the open
quadrant (`fvx_whiteH_quadrant`). The **correlated quadrant excursion law** is the law whose image
under `f ↦ e ∘ f` is the wedge excursion law (`fvx_IsExcD`); the killed `Σ`-bridge kernel on `D`
is the transported kernel `fvx_KD` (the `Σ`-correlated Brownian motion is the image of standard
Brownian motion under `e⁻¹`, and killing on leaving `D` corresponds to killing on leaving `W`).

* `fvx_IsExcD_unique`: uniqueness of the quadrant excursion law;
* `fvx_integrated_D`: **Lemma `lem:bi-integrated`** for `D` (paper's form, finite-dimensional
  functionals): tight laws, endpoints → 0 in probability, subsequential limits supported in `D`
  at interior times, the integrated bridge identity with `K_{a,c}` the `D`-kernel and `g`
  compactly supported in `D²` ⇒ convergence to the correlated quadrant excursion.
-/

open Real MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal
noncomputable section
namespace FV

/-- Post-composition with a homeomorphism of `ℝ²`, on path space. -/
def fvx_Φ (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (f : fvx_E T) : fvx_E T :=
  (⟨e, e.continuous⟩ : C(ℝ × ℝ, ℝ × ℝ)).comp f

lemma fvx_Φ_continuous (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) : Continuous (fvx_Φ e T) :=
  ContinuousMap.continuous_postcomp _

lemma fvx_Φ_symm (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (f : fvx_E T) :
    fvx_Φ e.symm T (fvx_Φ e T f) = f := by
  ext t <;> simp [fvx_Φ]

lemma fvx_Φ_symm' (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (f : fvx_E T) :
    fvx_Φ e T (fvx_Φ e.symm T f) = f := by
  ext t <;> simp [fvx_Φ]

lemma fvx_ev_Φ (e : ℝ × ℝ ≃ₜ ℝ × ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) (f : fvx_E T) :
    fvx_ev hT t (fvx_Φ e T f) = e (fvx_ev hT t f) := rfl

/-- The correlated quadrant excursion law (transport of the wedge excursion law). -/
def fvx_IsExcD (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (ω T : ℝ) (hT : 0 < T) (μ : Measure (fvx_E T)) : Prop :=
  fvx_IsExc ω T hT (μ.map (fvx_Φ e T))

lemma fvx_map_Φ_Φ (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (μ : Measure (fvx_E T)) :
    (μ.map (fvx_Φ e T)).map (fvx_Φ e.symm T) = μ := by
  rw [Measure.map_map (fvx_Φ_continuous _ T).measurable (fvx_Φ_continuous _ T).measurable]
  have : fvx_Φ e.symm T ∘ fvx_Φ e T = id := funext (fvx_Φ_symm e T)
  rw [this, Measure.map_id]

lemma fvx_map_Φ_Φ' (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (μ : Measure (fvx_E T)) :
    (μ.map (fvx_Φ e.symm T)).map (fvx_Φ e T) = μ := by
  rw [Measure.map_map (fvx_Φ_continuous _ T).measurable (fvx_Φ_continuous _ T).measurable]
  have : fvx_Φ e T ∘ fvx_Φ e.symm T = id := funext (fvx_Φ_symm' e T)
  rw [this, Measure.map_id]

/-- Uniqueness of the correlated quadrant excursion law. -/
theorem fvx_IsExcD_unique (e : ℝ × ℝ ≃ₜ ℝ × ℝ) {ω T : ℝ} (hT : 0 < T)
    {μ ν : Measure (fvx_E T)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : fvx_IsExcD e ω T hT μ) (hν : fvx_IsExcD e ω T hT ν) : μ = ν := by
  have : IsProbabilityMeasure (μ.map (fvx_Φ e T)) :=
    (Measure.isProbabilityMeasure_map_iff (fvx_Φ_continuous e T).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map (fvx_Φ e T)) :=
    (Measure.isProbabilityMeasure_map_iff (fvx_Φ_continuous e T).aemeasurable).2 inferInstance
  have h := fvx_IsExc_unique hT hμ hν
  rw [← fvx_map_Φ_Φ e T μ, ← fvx_map_Φ_Φ e T ν, h]

/-- The killed `Σ`-bridge kernel on the quadrant, transported from the wedge. -/
def fvx_KD (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ)
    (F : (Fin (j + 1) → ℝ × ℝ) → ℝ) (x y : ℝ × ℝ) : ℝ :=
  fvx_Kc ω τ a b (fun z => F fun i => e.symm (z i)) (e x) (e y)

/-- The pushforward on `ProbabilityMeasure`. -/
abbrev fvx_Ψ (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (μ : ProbabilityMeasure (fvx_E T)) :
    ProbabilityMeasure (fvx_E T) :=
  μ.map (fvx_Φ e T)

lemma fvx_Ψ_continuous (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) : Continuous (fvx_Ψ e T) :=
  ProbabilityMeasure.continuous_map (fvx_Φ_continuous e T)

lemma fvx_Ψ_symm (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (μ : ProbabilityMeasure (fvx_E T)) :
    fvx_Ψ e.symm T (fvx_Ψ e T μ) = μ :=
  Subtype.ext (fvx_map_Φ_Φ e T μ)

lemma fvx_Ψ_symm' (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (μ : ProbabilityMeasure (fvx_E T)) :
    fvx_Ψ e T (fvx_Ψ e.symm T μ) = μ :=
  Subtype.ext (fvx_map_Φ_Φ' e T μ)

/-- **Lemma `lem:bi-integrated` for the quadrant** (via a homeomorphism `e` onto the wedge; for
the paper `e` is the whitening map, `fvx_whiteH`). -/
theorem fvx_integrated_D (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (he0 : e 0 = 0) (S : Set (ℝ × ℝ))
    (hS : ∀ x, x ∈ S ↔ e x ∈ fvx_Wc ω)
    (T : ℝ) (hT : 0 < T) (μn : ℕ → ProbabilityMeasure (fvx_E T))
    (htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E T)) : Measure (fvx_E T)) | μ ∈ range μn})
    (hend : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μn n : Measure (fvx_E T))
      {f | ε < ‖fvx_ev hT 0 f‖ ∨ ε < ‖fvx_ev hT T f‖}) atTop (𝓝 0))
    (hsupp : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E T),
      Tendsto (μn ∘ ψ) atTop (𝓝 ν) →
      ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂(ν : Measure (fvx_E T)), fvx_ev hT s f ∈ S)
    (hint : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ),
      StrictMono τ → (a : ℝ) < τ 0 → τ (Fin.last j) < c →
      ∀ F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g →
        HasCompactSupport g → tsupport g ⊆ S ×ˢ S →
        Tendsto (fun n => ∫ f, (F (fun i => fvx_ev hT (τ i) f) -
          fvx_KD e ω τ a c F (fvx_ev hT a f) (fvx_ev hT c f)) * g (fvx_ev hT a f, fvx_ev hT c f)
            ∂(μn n : Measure (fvx_E T))) atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure (fvx_E T), fvx_IsExcD e ω T hT μ ∧ Tendsto μn atTop (𝓝 μ) := by
  set μn' : ℕ → ProbabilityMeasure (fvx_E T) := fun n => fvx_Ψ e T (μn n) with hμn'
  have hΦm := (fvx_Φ_continuous e T).measurable
  -- tightness
  have htight' : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E T)) : Measure (fvx_E T)) | μ ∈ range μn'} := by
    have hK : IsCompact (closure (range μn)) := isCompact_closure_of_isTightMeasureSet htight
    have hK' := hK.image (fvx_Ψ_continuous e T)
    have hsub : closure (range μn') ⊆ fvx_Ψ e T '' closure (range μn) :=
      closure_minimal (by
        rintro _ ⟨n, rfl⟩; exact ⟨μn n, subset_closure (mem_range_self n), rfl⟩) hK'.isClosed
    exact isTightMeasureSet_of_isCompact_closure (hK'.of_isClosed_subset isClosed_closure hsub)
  -- endpoints
  have hend' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μn' n : Measure (fvx_E T))
      {f | ε < ‖fvx_ev hT 0 f‖ ∨ ε < ‖fvx_ev hT T f‖}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ x : ℝ × ℝ, ‖x‖ < δ → ‖e x‖ < ε := by
      have hc := e.continuous.continuousAt (x := 0)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ, hδ, h⟩ := hc ε hε
      exact ⟨δ, hδ, fun x hx => by simpa [he0] using h (by simpa using hx)⟩
    have hmeas : MeasurableSet {f : fvx_E T | ε < ‖fvx_ev hT 0 f‖ ∨ ε < ‖fvx_ev hT T f‖} :=
      (measurableSet_lt measurable_const (fvx_ev_measurable hT 0).norm).union
        (measurableSet_lt measurable_const (fvx_ev_measurable hT T).norm)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hend (δ / 2) (by linarith))
      (fun n => bot_le) (fun n => ?_)
    simp only [hμn', fvx_Ψ, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_apply hΦm hmeas]
    refine measure_mono fun f hf => ?_
    simp only [mem_preimage, mem_ofPred_eq, fvx_ev_Φ] at hf ⊢
    rcases hf with h | h
    · left; by_contra h'
      exact absurd (hδε _ ((not_lt.1 h').trans_lt (by linarith))) (not_lt.2 h.le)
    · right; by_contra h'
      exact absurd (hδε _ ((not_lt.1 h').trans_lt (by linarith))) (not_lt.2 h.le)
  -- support of subsequential limits
  have hsupp' : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E T),
      Tendsto (μn' ∘ ψ) atTop (𝓝 ν) →
      ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂(ν : Measure (fvx_E T)), fvx_ev hT s f ∈ fvx_Wc ω := by
    intro ψ hψ ν hlim s hs
    have hlim' : Tendsto (μn ∘ ψ) atTop (𝓝 (fvx_Ψ e.symm T ν)) := by
      have := ((fvx_Ψ_continuous e.symm T).tendsto ν).comp hlim
      refine this.congr fun n => ?_
      simp only [Function.comp, hμn', fvx_Ψ_symm]
    have h := hsupp ψ hψ _ hlim' s hs
    rw [← fvx_Ψ_symm' e T ν]
    simp only [fvx_Ψ, ProbabilityMeasure.toMeasure_map]
    rw [ae_map_iff hΦm.aemeasurable
      ((fvx_Wc_open ω).measurableSet.preimage (fvx_ev_measurable hT s))]
    filter_upwards [h] with f hf
    rw [fvx_ev_Φ]; exact (hS _).1 hf
  -- the integrated identity
  have hint' : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ),
      StrictMono τ → (a : ℝ) < τ 0 → τ (Fin.last j) < c →
      ∀ F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g →
        HasCompactSupport g → tsupport g ⊆ fvx_Wc ω ×ˢ fvx_Wc ω →
        Tendsto (fun n => ∫ f, (F (fun i => fvx_ev hT (τ i) f) -
          fvx_Kc ω τ a c F (fvx_ev hT a f) (fvx_ev hT c f)) * g (fvx_ev hT a f, fvx_ev hT c f)
            ∂(μn' n : Measure (fvx_E T))) atTop (𝓝 0) := by
    intro a c ha hc j τ hτ haτ hτc F g hg hgc hgW
    set eP : (Fin (j + 1) → ℝ × ℝ) → (Fin (j + 1) → ℝ × ℝ) := fun y i => e (y i)
    have heP : Continuous eP := continuous_pi fun i => e.continuous.comp (continuous_apply i)
    set F' := F.compContinuous ⟨eP, heP⟩ with hF'
    set e2 : (ℝ × ℝ) × (ℝ × ℝ) ≃ₜ (ℝ × ℝ) × (ℝ × ℝ) := e.prodCongr e
    have hg' : Continuous (g ∘ e2) := hg.comp e2.continuous
    have hgc' : HasCompactSupport (g ∘ e2) := hgc.comp_homeomorph e2
    have hgW' : tsupport (g ∘ e2) ⊆ S ×ˢ S := by
      rw [tsupport_comp_eq_preimage g e2]
      intro x hx
      have := hgW hx
      exact ⟨(hS _).2 this.1, (hS _).2 this.2⟩
    have h := hint a c ha hc j τ hτ haτ hτc F' (g ∘ e2) hg' hgc' hgW'
    refine h.congr fun n => ?_
    simp only [hμn', fvx_Ψ, ProbabilityMeasure.toMeasure_map]
    have hHm : Measurable (fun f : fvx_E T => (F (fun i => fvx_ev hT (τ i) f) -
        fvx_Kc ω τ a c F (fvx_ev hT a f) (fvx_ev hT c f)) * g (fvx_ev hT a f, fvx_ev hT c f)) := by
      have h1 : Measurable (fun f : fvx_E T => fun i => fvx_ev hT (τ i) f) :=
        Measurable.of_eval fun i => fvx_ev_measurable hT _
      have h2 : Measurable (fun f : fvx_E T => (fvx_ev hT a f, fvx_ev hT c f)) :=
        (fvx_ev_measurable hT _).prodMk (fvx_ev_measurable hT _)
      exact ((F.continuous.measurable.comp h1).sub
        ((fvx_Kc_measurable ω τ a c F.continuous.measurable).comp h2)).mul
        (hg.measurable.comp h2)
    rw [integral_map hΦm.aemeasurable hHm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    simp only [fvx_ev_Φ, fvx_KD, hF', compContinuous_apply, ContinuousMap.coe_mk, eP,
      Function.comp, e2, Homeomorph.apply_symm_apply]
    rfl
  obtain ⟨μ', hμ', hlim⟩ := fvx_integrated hCK ω hω1 hω2 T hT μn' htight' hend' hsupp' hint'
  refine ⟨fvx_Ψ e.symm T μ', ?_, ?_⟩
  · unfold fvx_IsExcD
    have : ((fvx_Ψ e.symm T μ' : ProbabilityMeasure (fvx_E T)) : Measure (fvx_E T)).map
        (fvx_Φ e T) = μ' := fvx_map_Φ_Φ' e T μ'
    rw [this]; exact hμ'
  · have := ((fvx_Ψ_continuous e.symm T).tendsto μ').comp hlim
    refine this.congr fun n => ?_
    simp only [Function.comp, hμn', fvx_Ψ_symm]

/-! ### The paper's instance: the whitening map and the open quadrant -/

/-- The whitening map as a homeomorphism of `ℝ²` (`0 < p < 1/2`). -/
def fvx_whiteH (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := fvx_white p
  invFun y := ((y.1 - y.2 * cos (fvx_omega p) / sin (fvx_omega p)) / fvx_wscale p,
    y.2 / (fvx_wscale p * sin (fvx_omega p)))
  left_inv x := by
    have := (fvx_omega_sin_pos p hp0 hp1).ne'
    have := (fvx_wscale_pos p hp1).ne'
    ext <;> simp only [fvx_white] <;> field_simp <;> ring
  right_inv y := by
    have := (fvx_omega_sin_pos p hp0 hp1).ne'
    have := (fvx_wscale_pos p hp1).ne'
    ext <;> simp only [fvx_white] <;> field_simp <;> ring
  continuous_toFun := by unfold fvx_white; fun_prop
  continuous_invFun := by fun_prop

lemma fvx_whiteH_zero (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : fvx_whiteH p hp0 hp1 0 = 0 := by
  change fvx_white p 0 = 0
  simp [fvx_white]

/-- `x ∈ D ↔ A x ∈ W`. -/
lemma fvx_whiteH_quadrant (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (x : ℝ × ℝ) :
    x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ↔ fvx_whiteH p hp0 hp1 x ∈ fvx_Wc (fvx_omega p) := by
  change _ ↔ fvx_white p x ∈ _
  rw [← fvx_white_image p hp0 hp1]
  constructor
  · intro hx; exact mem_image_of_mem _ hx
  · rintro ⟨x', hx', h⟩
    rwa [← fvx_white_injective p hp0 hp1 h]

/-- **Lemma `lem:bi-integrated`, the paper's statement** (finite-dimensional functionals): for
inventory Brownian motion with `0 < p < 1/2`, quadrant `D = (0,∞)²`, killed `Σ`-bridge kernel
`fvx_KD` (whitening `A`, wedge angle `ω = arccos(-p/(1-p))`), the laws converge to the correlated
quadrant excursion of duration `T`. -/
theorem fvx_integrated_quadrant (hCK : Imported.WedgeKernelCK) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (T : ℝ) (hT : 0 < T) (μn : ℕ → ProbabilityMeasure (fvx_E T))
    (htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E T)) : Measure (fvx_E T)) | μ ∈ range μn})
    (hend : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μn n : Measure (fvx_E T))
      {f | ε < ‖fvx_ev hT 0 f‖ ∨ ε < ‖fvx_ev hT T f‖}) atTop (𝓝 0))
    (hsupp : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E T),
      Tendsto (μn ∘ ψ) atTop (𝓝 ν) →
      ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂(ν : Measure (fvx_E T)), fvx_ev hT s f ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hint : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ),
      StrictMono τ → (a : ℝ) < τ 0 → τ (Fin.last j) < c →
      ∀ F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g →
        HasCompactSupport g →
        tsupport g ⊆ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) →
        Tendsto (fun n => ∫ f, (F (fun i => fvx_ev hT (τ i) f) -
          fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F (fvx_ev hT a f) (fvx_ev hT c f)) *
            g (fvx_ev hT a f, fvx_ev hT c f) ∂(μn n : Measure (fvx_E T))) atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure (fvx_E T),
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) T hT μ ∧ Tendsto μn atTop (𝓝 μ) := by
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  exact fvx_integrated_D hCK (fvx_omega p) hω1 hω2 (fvx_whiteH p hp0 hp1)
    (fvx_whiteH_zero p hp0 hp1) _ (fvx_whiteH_quadrant p hp0 hp1) T hT μn htight hend hsupp hint

end FV
