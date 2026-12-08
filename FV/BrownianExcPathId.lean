import FV.BrownianExcPath

/-!
# FV §2, Proposition `prop:bi-identification` on path space

* `fvx_Kc`: the killed-bridge kernel `K_{a,b}` acting on functions of `j+1` Cartesian points:
  `K_{a,b} F (x, y) = ∫ F(z) · (bridge density of B^{b-a}_{x,y} at times τ) dz`.
* `fvx_BridgeCondC`: the rational interior bridge condition for a path law (conditional law of
  `(Z(τ₀), …, Z(τ_j))` given `(Z(s), Z(u))` is the killed-bridge marginal).
* `fvx_isExc_of_cond`: core — zero endpoints, interior values in `W`, and the unconditional
  identity `E F(Z(τ)) = E K_{s,u} F(Z(s), Z(u))` for bounded continuous `F` and rational
  `0 < s < τ₀`, `τ_j < u < T` imply that the law is the excursion law.
* `fvx_identification_path`: **Proposition `prop:bi-identification`** (path level), with
  `fvx_identification_path_eq`: the law then *equals* any given excursion law (uniqueness).
-/

open Real MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal
noncomputable section
namespace FV

/-- The killed-bridge kernel on functions of `j+1` Cartesian points (bridge from `x` at time `a`
to `y` at time `b`, observed at times `τ`). -/
def fvx_Kc (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) → ℝ)
    (x y : ℝ × ℝ) : ℝ :=
  ∫ z, F (fun i => polarCoord.symm (z i)) * fvx_brj ω τ ((polarCoord x, polarCoord y), (a, b)) z
    ∂(fvx_pi ω j)

/-- **The rational interior bridge condition** for a path law `μ` on `C([0,T], ℝ²)`. -/
def fvx_BridgeCondC (ω T : ℝ) (hT : 0 < T) (μ : Measure (fvx_E T)) : Prop :=
  ∀ s u : ℚ, 0 < (s : ℝ) → (u : ℝ) < T → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ →
    (s : ℝ) < τ 0 → τ (Fin.last j) < u →
    ∀ F : (Fin (j + 1) → ℝ × ℝ) → ℝ, Measurable F → (∃ C, ∀ z, |F z| ≤ C) →
    ∀ G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable G → (∃ C, ∀ z, |G z| ≤ C) →
      ∫ f, F (fun i => fvx_ev hT (τ i) f) * G (fvx_ev hT s f, fvx_ev hT u f) ∂μ =
        ∫ f, fvx_Kc ω τ s u F (fvx_ev hT s f) (fvx_ev hT u f) *
          G (fvx_ev hT s f, fvx_ev hT u f) ∂μ

lemma fvx_polar_pi_measurable (j : ℕ) :
    Measurable (fun y : Fin (j + 1) → ℝ × ℝ => fun i => polarCoord (y i)) :=
  Measurable.of_eval fun i => fvx_polarCoord_measurable.comp (measurable_pi_apply i)

lemma fvx_polarSymm_pi_measurable (j : ℕ) :
    Measurable (fun z : Fin (j + 1) → ℝ × ℝ => fun i => polarCoord.symm (z i)) :=
  Measurable.of_eval fun i => fvx_polarSymm_measurable.comp (measurable_pi_apply i)

/-- Consequences of `Z(s) ∈ W` and the endpoint condition for the polar process. -/
lemma fvx_polar_setup (ω T : ℝ) (hT : 0 < T) (μ : Measure (fvx_E T))
    (hend : ∀ᵐ f ∂μ, fvx_ev hT 0 f = 0 ∧ fvx_ev hT T f = 0)
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂μ, fvx_ev hT s f ∈ fvx_Wc ω) :
    (∀ t, Measurable fun f : fvx_E T => polarCoord (fvx_ev hT t f)) ∧
    (∀ s ∈ Ioo 0 T, ∀ᵐ f ∂μ, polarCoord (fvx_ev hT s f) ∈ fva2i_W ω) ∧
    (∀ᵐ f ∂μ, Tendsto (fun s => (polarCoord (fvx_ev hT s f)).1) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ᵐ f ∂μ, Tendsto (fun s => (polarCoord (fvx_ev hT s f)).1) (𝓝[<] T) (𝓝 0)) := by
  have hr : Continuous fun q : ℝ × ℝ => (polarCoord q).1 := by
    simp only [polarCoord_apply]; fun_prop
  refine ⟨fun t => fvx_polarCoord_measurable.comp (fvx_ev_measurable hT t),
    fun s hs => (hW s hs).mono fun f hf => hf.2, ?_, ?_⟩
  · filter_upwards [hend] with f hf
    have h := (hr.comp (fvx_ev_time_continuous hT f)).tendsto 0
    simp only [Function.comp_def, hf.1, polarCoord_apply] at h
    simpa [polarCoord_apply] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [hend] with f hf
    have h := (hr.comp (fvx_ev_time_continuous hT f)).tendsto T
    simp only [Function.comp_def, hf.2, polarCoord_apply] at h
    simpa [polarCoord_apply] using h.mono_left nhdsWithin_le_nhds

lemma fvx_ae_all_Wc (ω T : ℝ) (hT : 0 < T) (μ : Measure (fvx_E T))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂μ, fvx_ev hT s f ∈ fvx_Wc ω) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (hτ : StrictMono τ) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T) :
    ∀ᵐ f ∂μ, ∀ i, fvx_ev hT (τ i) f ∈ fvx_Wc ω :=
  ae_all_iff.2 fun _ => hW _ ⟨hτ0.trans_le (hτ.monotone (Fin.zero_le _)),
    (hτ.monotone (Fin.le_last _)).trans_lt hτT⟩

/-- **Core of the identification on path space.** -/
theorem fvx_isExc_of_cond (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) (hT : 0 < T) (μ : Measure (fvx_E T)) [IsProbabilityMeasure μ]
    (hend : ∀ᵐ f ∂μ, fvx_ev hT 0 f = 0 ∧ fvx_ev hT T f = 0)
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂μ, fvx_ev hT s f ∈ fvx_Wc ω)
    (hK : ∀ s u : ℚ, 0 < (s : ℝ) → (u : ℝ) < T → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ),
      StrictMono τ → (s : ℝ) < τ 0 → τ (Fin.last j) < u → ∀ F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ,
      ∫ f, F (fun i => fvx_ev hT (τ i) f) ∂μ =
        ∫ f, fvx_Kc ω τ s u F (fvx_ev hT s f) (fvx_ev hT u f) ∂μ) :
    fvx_IsExc ω T hT μ := by
  obtain ⟨hZ, hWp, h0, hTl⟩ := fvx_polar_setup ω T hT μ hend hW
  refine ⟨hend, fun j τ hτ hτ0 hτT => ?_⟩
  have hfin : IsFiniteMeasure (fvx_excLaw ω T τ) := by
    have := fvx_excPolar_prob hCK ω hω1 hω2 T τ hτ hτ0 hτT
    unfold fvx_excLaw; infer_instance
  have hm : Measurable (fun f : fvx_E T => fun i => fvx_ev hT (τ i) f) :=
    Measurable.of_eval fun i => fvx_ev_measurable hT _
  have hWall := fvx_ae_all_Wc ω T hT μ hW τ hτ hτ0 hτT
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable, fvx_excLaw,
    integral_map (fvx_polarSymm_pi_measurable j).aemeasurable
      (F.continuous.aestronglyMeasurable),
    fvx_integral_excPolar hCK ω hω1 hω2 T τ hτ hτ0 hτT]
  set f : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun z => F (fun i => polarCoord.symm (z i)) with hfdef
  have hfm : Measurable f := F.continuous.measurable.comp (fvx_polarSymm_pi_measurable j)
  have hfC : ∃ C, ∀ z, |f z| ≤ C :=
    ⟨‖F‖, fun z => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _⟩
  have hFf : ∫ x, F (fun i => fvx_ev hT (τ i) x) ∂μ =
      ∫ x, f (fun i => polarCoord (fvx_ev hT (τ i) x)) ∂μ := by
    refine integral_congr_ae (hWall.mono fun x hx => ?_)
    simp only [hfdef, fvx_symm_polar_Wc ω (hx _)]
  rw [hFf]
  refine fvx_ident_gen hCK ω hω1 hω2 T μ _ hZ hWp h0 hTl τ hτ hτ0 hτT f hfm hfC
    (fun s u hs hu hsτ hτu => ?_)
  rw [← hFf, hK s u hs hu j τ hτ hsτ hτu F]
  rfl

/-- **Proposition `prop:bi-identification`, path level.** A path law on `C([0,T], ℝ²)` with
`Z(0) = Z(T) = 0` a.s., `Z(s) ∈ W` a.s. for each `s ∈ (0,T)`, and the rational interior bridge
condition is a Brownian excursion law in `W` of duration `T`. -/
theorem fvx_identification_path (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) (hT : 0 < T) (μ : Measure (fvx_E T)) [IsProbabilityMeasure μ]
    (hend : ∀ᵐ f ∂μ, fvx_ev hT 0 f = 0 ∧ fvx_ev hT T f = 0)
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂μ, fvx_ev hT s f ∈ fvx_Wc ω)
    (hB : fvx_BridgeCondC ω T hT μ) : fvx_IsExc ω T hT μ := by
  refine fvx_isExc_of_cond hCK ω hω1 hω2 T hT μ hend hW fun s u hs hu j τ hτ hsτ hτu F => ?_
  have h := hB s u hs hu j τ hτ hsτ hτu F F.continuous.measurable
    ⟨‖F‖, fun z => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _⟩
    (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
  simpa using h

/-- **Proposition `prop:bi-identification` with uniqueness**: under the hypotheses of
`fvx_identification_path`, the law equals the (unique) excursion law `ν`. -/
theorem fvx_identification_path_eq (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) (hT : 0 < T) (μ ν : Measure (fvx_E T)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : fvx_IsExc ω T hT ν)
    (hend : ∀ᵐ f ∂μ, fvx_ev hT 0 f = 0 ∧ fvx_ev hT T f = 0)
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ f ∂μ, fvx_ev hT s f ∈ fvx_Wc ω)
    (hB : fvx_BridgeCondC ω T hT μ) : μ = ν :=
  fvx_IsExc_unique hT (fvx_identification_path hCK ω hω1 hω2 T hT μ hend hW hB) hν

end FV
