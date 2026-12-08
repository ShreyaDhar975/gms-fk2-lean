import FV.NearFull
import FV.ConesExc

/-!
# FV: near-full cone intervals for the duration-two excursion from Proposition 13

`fvg_E1` rescales a duration-two path to unit time (Brownian scaling `s ↦ 2s`, `x ↦ x/√2`);
`fvg_nearFull_of13` derives the `hNF` hypothesis of `fvg_reg_ae` from `fvn_blc_near_full`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- Unit-time rescaling of a duration-two path. -/
def fvg_E1 (f : fvx_E 2) : PathL :=
  (√2)⁻¹ • f.comp (⟨fun s => projIcc 0 2 two_pos.le (2 * s), by fun_prop⟩ : C(ℝ, Icc (0 : ℝ) 2))

lemma fvg_E1_apply (f : fvx_E 2) (s : ℝ) : fvg_E1 f s = (√2)⁻¹ • fvg_path f (2 * s) := rfl

lemma fvg_nf_continuous_E1 : Continuous fvg_E1 :=
  (continuous_const_smul ((√2)⁻¹ : ℝ)).comp (ContinuousMap.continuous_precomp
    (⟨fun s => projIcc 0 2 two_pos.le (2 * s), by fun_prop⟩ : C(ℝ, Icc (0 : ℝ) 2)))

lemma fvg_nf_measurable_E1 : Measurable fvg_E1 := fvg_nf_continuous_E1.measurable

lemma fvg_nf_c_pos : 0 < (√2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)

lemma fvg_nf_le {x y : ℝ × ℝ} (h : (√2)⁻¹ • x ≤ (√2)⁻¹ • y) : x ≤ y := by
  have hc := fvg_nf_c_pos
  obtain ⟨h1, h2⟩ := h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  exact ⟨le_of_mul_le_mul_left h1 hc, le_of_mul_le_mul_left h2 hc⟩

theorem fvg_nearFull_of13 (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hSupp : Imported.ExcPathSupport)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Y : Ω₁ → PathL} (hY : fvn_IsHProc p P' Z P₁ Y)
    {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ)
    (hreg : ∀ᵐ f ∂μ, fvn_ConeReg01 (fvg_E1 f))
    (hac : μ.map (fun f => fvn_stop (1 / 2) (fvg_E1 f)) ≪ P₁.map (fun ω => fvn_stop (1 / 2) (Y ω)))
    (hrev : μ.map (fun f => fvn_rev (fvg_E1 f)) = μ.map fvg_E1) :
    ∀ᵐ f ∂μ, ∀ ε > 0, ∃ s t, 0 < s ∧ s < ε ∧ 2 - ε < t ∧ t < 2 ∧ fvg_Cone (fvg_path f) s t := by
  have hc := fvg_nf_c_pos
  have h02 : ∀ᵐ f ∂μ, fvg_path f 0 = 0 ∧ fvg_path f 2 = 0 := by
    filter_upwards [ae_of_ae_map (fvx_Φ_continuous _ 2).measurable.aemeasurable hμ.1]
      with f hf
    have e := fvx_whiteH_zero (p : ℝ) hp0 hp1
    refine ⟨(fvx_whiteH p hp0 hp1).injective ?_, (fvx_whiteH p hp0 hp1).injective ?_⟩
    · rw [e]; exact hf.1
    · rw [e]; exact hf.2
  have hpath : ∀ᵐ f ∂μ, fvg_E1 f 0 = 0 ∧ fvg_E1 f 1 = 0 ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (fvg_E1 f s).1 ∧ 0 < (fvg_E1 f s).2 := by
    filter_upwards [h02, hSupp p hp0 hp1 μ inferInstance hμ] with f hz hpos
    refine ⟨?_, ?_, fun s hs => ?_⟩
    · rw [fvg_E1_apply, mul_zero, hz.1, smul_zero]
    · rw [fvg_E1_apply, mul_one, hz.2, smul_zero]
    · have := hpos (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [fvg_E1_apply]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨mul_pos hc this.1, mul_pos hc this.2⟩
  filter_upwards [fvn_blc_near_full hWil CTE Blu hCK hWKP hp0 hp1 hZ hY fvg_nf_measurable_E1
    hpath hreg hac hrev] with f hf
  intro ε hε
  obtain ⟨a, b, ha0, haε, hbε, hb1, hab, hint, hle, -, -⟩ := (hf (ε / 2) (half_pos hε)).2
  refine ⟨2 * a, 2 * b, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro r hr
  rcases eq_or_lt_of_le hr.1 with h | h
  · rw [← h]; exact fvg_nf_le (by simpa only [fvg_E1_apply] using hle)
  rcases eq_or_lt_of_le hr.2 with h' | h'
  · rw [h']
  have := hint (r / 2) ⟨by linarith, by linarith⟩
  simp only [fvg_E1_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    show 2 * (r / 2) = r by ring] at this
  exact ⟨(lt_of_mul_lt_mul_left this.1 hc.le).le, (lt_of_mul_lt_mul_left this.2 hc.le).le⟩

end FV
