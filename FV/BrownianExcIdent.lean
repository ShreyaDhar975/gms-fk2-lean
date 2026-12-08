import FV.BrownianExcMass

/-!
# FV §2, Proposition `prop:bi-identification` for all finite-dimensional distributions

Polar-coordinate process `Z : ℝ → Ω → ℝ × ℝ` as in `FV/BrownianIdent.lean`.

* `fvx_BridgeCond`: the rational interior bridge condition for every number `j+1` of
  observation times: for rational `0 < s < u < T` and `s < τ₀ < ⋯ < τ_j < u`, the conditional
  law of `(Z(τ₀), …, Z(τ_j))` given `(Z(s), Z(u))` is the killed-bridge marginal
  `eq:bi-bridge-density` (time interval translated), tested against bounded measurable
  functions.
* `fvx_identification`: under the hypotheses of the proposition, every finite-dimensional
  distribution of `Z` has the excursion density `eq:bi-excursion-density`;
  `fvx_identification_law`: measure form.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

/-- The interior bridge condition at `j+1` observation times. -/
def fvx_BridgeCond {Ω : Type*} [MeasurableSpace Ω] (ω T : ℝ) (P : Measure Ω)
    (Z : ℝ → Ω → ℝ × ℝ) : Prop :=
  ∀ s u : ℚ, 0 < (s : ℝ) → (u : ℝ) < T → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ →
    (s : ℝ) < τ 0 → τ (Fin.last j) < u →
    ∀ f : (Fin (j + 1) → ℝ × ℝ) → ℝ, Measurable f → (∃ C, ∀ z, |f z| ≤ C) →
    ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable g → (∃ C, ∀ z, |g z| ≤ C) →
      ∫ o, f (fun i => Z (τ i) o) * g (Z s o, Z u o) ∂P =
        ∫ o, (∫ z, f z * fvx_brj ω τ ((Z s o, Z u o), ((s : ℝ), (u : ℝ))) z ∂(fvx_pi ω j)) *
          g (Z s o, Z u o) ∂P

/-- **Proposition `prop:bi-identification`, one test function, every `j`.** If, for this `f`,
`E f(Z(τ)) = E ∫ f · bridge_{s,u}(Z s, Z u)` for all rational `0 < s < τ₀`, `τ_j < u < T`,
then `E f(Z(τ)) = ∫ f · (excursion density)`. -/
theorem fvx_ident_gen (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0)) {j : ℕ}
    (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T)
    (f : (Fin (j + 1) → ℝ × ℝ) → ℝ) (hf : Measurable f) (hfC : ∃ C, ∀ z, |f z| ≤ C)
    (hcond : ∀ s u : ℚ, 0 < (s : ℝ) → (u : ℝ) < T → (s : ℝ) < τ 0 → τ (Fin.last j) < u →
      ∫ o, f (fun i => Z (τ i) o) ∂P =
        ∫ o, (∫ z, f z * fvx_brj ω τ ((Z s o, Z u o), ((s : ℝ), (u : ℝ))) z ∂(fvx_pi ω j)) ∂P) :
    ∫ o, f (fun i => Z (τ i) o) ∂P = ∫ z, f z * fvx_excj ω T τ z ∂(fvx_pi ω j) := by
  have hτl : τ 0 ≤ τ (Fin.last j) := hτ.monotone (Fin.zero_le _)
  obtain ⟨s, u, hs, hu, hwG, hwL⟩ :=
    fva2i_seq_setup P ω T (τ 0) (τ (Fin.last j)) hτ0 hτl hτT Z hW h0 hT
  obtain ⟨-, hei, -⟩ := fvx_exc_mass hCK ω hω1 hω2 T τ hτ hτ0 hτT
  have hG : ∀ w ∈ fva2i_G ω (τ 0) (τ (Fin.last j)), (∀ᵐ a ∂(fvx_pi ω j), 0 ≤ fvx_brj ω τ w a) ∧
      Integrable (fvx_brj ω τ w) (fvx_pi ω j) ∧ ∫ a, fvx_brj ω τ w a ∂(fvx_pi ω j) = 1 :=
    fun w hw => fvx_brj_mass hCK ω hω1 hω2 τ hτ w.1.1 w.1.2 w.2.1 w.2.2 hw.1 hw.2.1 hw.2.2.1
      hw.2.2.2
  have key := fva2i_ident_core P (fvx_pi ω j) (fvx_brj ω τ) (fvx_brj_measurable ω τ) _ hei _ hG
    (fvx_tv_times hCK ω hω1 hω2 T τ hτ hτ0 hτT) (fun o i => Z (τ i) o) (fva2i_wseq Z s u)
    (fva2i_wseq_measurable hZ s u) hwG hwL f hf hfC
  exact key fun k => hcond (s k) (u k) (hs k).1 (by linarith [(hu k).2]) (hs k).2 (hu k).1

/-- **Proposition `prop:bi-identification` (finite-dimensional distributions, every `j`).**
Let `Z` (polar coordinates) have measurable coordinates, `Z(s) ∈ W` a.s. for every
`s ∈ (0,T)`, `|Z(s)| → 0` a.s. as `s ↓ 0` and as `s ↑ T`, and satisfy the rational interior
bridge condition. Then for all `0 < τ₀ < ⋯ < τ_j < T` and bounded measurable `f`,
`E f(Z(τ₀), …, Z(τ_j)) = ∫_{W^{j+1}} f · (excursion density eq:bi-excursion-density)`. -/
theorem fvx_identification (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0))
    (hB : fvx_BridgeCond ω T P Z) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ)
    (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T)
    (f : (Fin (j + 1) → ℝ × ℝ) → ℝ) (hf : Measurable f) (hfC : ∃ C, ∀ z, |f z| ≤ C) :
    ∫ o, f (fun i => Z (τ i) o) ∂P = ∫ z, f z * fvx_excj ω T τ z ∂(fvx_pi ω j) := by
  refine fvx_ident_gen hCK ω hω1 hω2 T P Z hZ hW h0 hT τ hτ hτ0 hτT f hf hfC
    (fun s u hs hu hsτ hτu => ?_)
  have h := hB s u hs hu j τ hτ hsτ hτu f hf hfC (fun _ => 1) measurable_const
    ⟨1, fun _ => by norm_num⟩
  simp only [mul_one] at h
  exact h

/-- The excursion `j+1`-time law in polar coordinates, `excursion density · (dr dθ)^{j+1}`. -/
def fvx_excPolar (ω T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) : Measure (Fin (j + 1) → ℝ × ℝ) :=
  (fvx_pi ω j).withDensity fun z => ENNReal.ofReal (fvx_excj ω T τ z)

lemma fvx_excPolar_prob (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0)
    (hτT : τ (Fin.last j) < T) : IsProbabilityMeasure (fvx_excPolar ω T τ) :=
  ⟨by rw [fvx_excPolar, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    fvx_exc_lintegral hCK ω hω1 hω2 T τ hτ hτ0 hτT]⟩

/-- Integrals against `fvx_excPolar`. -/
lemma fvx_integral_excPolar (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0)
    (hτT : τ (Fin.last j) < T) (f : (Fin (j + 1) → ℝ × ℝ) → ℝ) :
    ∫ z, f z ∂(fvx_excPolar ω T τ) = ∫ z, f z * fvx_excj ω T τ z ∂(fvx_pi ω j) := by
  obtain ⟨h0, -, -⟩ := fvx_exc_mass hCK ω hω1 hω2 T τ hτ hτ0 hτT
  rw [fvx_excPolar, integral_withDensity_eq_integral_toReal_smul
    (fvx_excj_measurable ω T τ).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (h0.mono fun z hz => ?_)
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul]
  ring

/-- **Proposition `prop:bi-identification`, measure form**: the law of `(Z(τ₀), …, Z(τ_j))` is
the excursion law `fvx_excPolar`. -/
theorem fvx_identification_law (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0))
    (hB : fvx_BridgeCond ω T P Z) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ)
    (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T) :
    P.map (fun o i => Z (τ i) o) = fvx_excPolar ω T τ := by
  have := fvx_excPolar_prob hCK ω hω1 hω2 T τ hτ hτ0 hτT
  have hm : Measurable (fun o i => Z (τ i) o) := Measurable.of_eval fun i => hZ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    fvx_integral_excPolar hCK ω hω1 hω2 T τ hτ hτ0 hτT]
  exact fvx_identification hCK ω hω1 hω2 T P Z hZ hW h0 hT hB τ hτ hτ0 hτT f
    f.continuous.measurable ⟨‖f‖, fun z => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm z⟩

end FV
