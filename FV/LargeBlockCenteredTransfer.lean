import FV.LargeBlockCenteredDet

/-!
# FV §10, Lemma 39, centered estimate: locality of the core event, transfer to a coupling

* `fvl_c_Core_of`: for all-matched words, `fvl_c_Core X D N r a b` only depends on
  `X_{-D}, …, X_D` (the locality observation of l.4031-4038, for the core event).
* `fvl_c_transfer`: for an event `E` that is local on a finite window (for all-matched words)
  and a measurable random word `f` with law `mu p`, `mu p {¬ E} ≤ P {¬ E ∘ f}`. No
  measurability of `E` is needed (the event is saturated over the window).
-/

open Sheffield MeasureTheory Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- **Locality of the core event.** -/
theorem fvl_c_Core_of {X X' : Seq} (hA : AllM X) (hA' : AllM X') {D N : ℤ}
    (h : ∀ j, -D ≤ j → j ≤ D → X j = X' j) {r : ℕ} {a b : ℝ}
    (hC : fvl_c_Core X D N r a b) : fvl_c_Core X' D N r a b := by
  obtain ⟨ι₀, θ₀, ι₁, θ₁, h0, hH0, hq0, h1, h01, hD1, hD2, hb⟩ := hC
  have hn01 := fvl_c_sw_nest h0 h1 h01.le
  have e0 := (fvl_g_FT h h0.2.1.1.1 (by omega) (by omega)).2
  have e1 := (fvl_g_FT h h1.2.1.1.1 hD1 hD2).2
  have h1' := fvl_g_sw h h1 hD1 hD2
  refine ⟨ι₀, θ₀, ι₁, θ₁, fvl_g_sw h h0 (by omega) (by omega), ?_, ?_, h1', h01,
    by rw [e1]; exact hD1, hD2, fun ι θ hw' hle hnot => ?_⟩
  · rw [fvl_g_fdir h h0.2.1.1.1 (by omega) (by omega)]; exact hH0
  · rw [← fvl_g_outerLen hA hA' h h0.2.1.1.1 (by omega) (by omega)]; exact hq0
  · have hn := fvl_c_sw_nest hw' h1' hle
    have hsy := fvl_g_symm h
    have hs : -D ≤ mOf X' θ := by rw [e1] at hn; omega
    have ht : θ ≤ D := by omega
    have hw := fvl_g_sw hsy hw' hs ht
    have e := (fvl_g_FT hsy hw'.2.1.1.1 hs ht).2
    rw [← e] at hnot
    have := hb ι θ hw hle hnot
    rwa [fvl_g_outerLen hA hA' h hw.2.1.1.1 (by rw [e]; exact hs) ht] at this

/-- **Transfer of a local event to a coupling.** -/
theorem fvl_c_transfer (p : unitInterval) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Seq} (hf : Measurable f) (hlaw : P.map f = mu p) (T : Finset ℤ) (E : Seq → Prop)
    (hE : ∀ X X', AllM X → AllM X' → (∀ i ∈ T, X i = X' i) → E X → E X') :
    mu p {X | ¬ E X} ≤ P {ω | ¬ E (f ω)} := by
  set Sat : Set Seq := {X | ∃ X', AllM X' ∧ (∀ i ∈ T, X' i = X i) ∧ E X'}
  have hdep : Sheffield.Proved.IS.DepOn T Sat := by
    intro X Y h
    exact ⟨fun ⟨X', h1, h2, h3⟩ => ⟨X', h1, fun i hi => (h2 i hi).trans (h i hi), h3⟩,
      fun ⟨X', h1, h2, h3⟩ => ⟨X', h1, fun i hi => (h2 i hi).trans (h i hi).symm, h3⟩⟩
  have hSm : MeasurableSet Sat := hdep.measurableSet
  have hnull : mu p {X | AllM X}ᶜ = 0 := GMS.LP.ae_allM p
  have hnullΩ : P (f ⁻¹' {X | AllM X}ᶜ) = 0 :=
    le_antisymm ((Measure.le_map_apply hf.aemeasurable _).trans (by rw [hlaw, hnull])) bot_le
  have hsub1 : {X | ¬ E X} ⊆ Satᶜ ∪ {X | AllM X}ᶜ := by
    intro X hX
    by_cases hA : AllM X
    · left; rintro ⟨X', h1, h2, h3⟩
      exact hX (hE X' X h1 hA h2 h3)
    · right; exact hA
  have hsub2 : f ⁻¹' Satᶜ ⊆ {ω | ¬ E (f ω)} ∪ f ⁻¹' {X | AllM X}ᶜ := by
    intro ω hω
    by_cases hA : AllM (f ω)
    · left; intro hE'; exact hω ⟨f ω, hA, fun _ _ => rfl, hE'⟩
    · right; exact hA
  calc mu p {X | ¬ E X} ≤ mu p (Satᶜ ∪ {X | AllM X}ᶜ) := measure_mono hsub1
    _ ≤ mu p Satᶜ + mu p {X | AllM X}ᶜ := measure_union_le _ _
    _ = P (f ⁻¹' Satᶜ) := by rw [hnull, add_zero, ← hlaw, Measure.map_apply hf hSm.compl]
    _ ≤ P ({ω | ¬ E (f ω)} ∪ f ⁻¹' {X | AllM X}ᶜ) := measure_mono hsub2
    _ ≤ P {ω | ¬ E (f ω)} + P (f ⁻¹' {X | AllM X}ᶜ) := measure_union_le _ _
    _ = P {ω | ¬ E (f ω)} := by rw [hnullΩ, add_zero]

end FV
