import FV.ExcExist

/-!
# Prop 13's reversal hypothesis `hrev` for the duration-two quadrant excursion

`fvr_hrev`: `μ.map (fvn_rev ∘ fvg_E1) = μ.map fvg_E1` for the correlated quadrant excursion law
`μ` of duration two, transported from the path-level reversal invariance of the wedge excursion
(`fvy_IsExc_rev`) through the whitening transport `fvx_Φ` and the rescaling `fvg_E1`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvr_Φ_revE (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (T : ℝ) (f : fvx_E T) :
    fvx_Φ e T (fvy_revE T f) = fvy_revE T (fvx_Φ e T f) := rfl

lemma fvr_projIcc_rev (t : ℝ) :
    (2 - (projIcc 0 2 two_pos.le (2 * t) : ℝ)) ∈ Icc (0 : ℝ) 2 ∧
    (2 - (projIcc 0 2 two_pos.le (2 * t) : ℝ)) = (projIcc 0 2 two_pos.le (2 * (1 - t)) : ℝ) := by
  simp only [coe_projIcc, mem_Icc]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> (try constructor) <;> linarith

lemma fvr_E1_revE (f : fvx_E 2) : fvg_E1 (fvy_revE 2 f) = fvn_rev (fvg_E1 f) := by
  refine ContinuousMap.ext fun t => ?_
  rw [fvg_E1_apply, show fvn_rev (fvg_E1 f) t = fvg_E1 f (1 - t) from rfl, fvg_E1_apply]
  congr 1
  show f (fvy_refl 2 (projIcc 0 2 two_pos.le (2 * t))) = f (projIcc 0 2 two_pos.le (2 * (1 - t)))
  congr 1
  exact Subtype.ext (fvr_projIcc_rev t).2

/-- Path-level reversal invariance of the correlated quadrant excursion of duration `T`. -/
theorem fvr_IsExcD_rev (hCK : Imported.WedgeKernelCK) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {T : ℝ} (hT : 0 < T) {μ : Measure (fvx_E T)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) T hT μ) :
    μ.map (fvy_revE T) = μ := by
  set e := fvx_whiteH p hp0 hp1
  have hΦ := (fvx_Φ_continuous e T).measurable
  have hΦ' := (fvx_Φ_continuous e.symm T).measurable
  have hR := fvy_revE_measurable T
  have : IsProbabilityMeasure (μ.map (fvx_Φ e T)) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hν := fvy_IsExc_rev hCK hBM hDoob hp0 hp1 hT _ hμ
  conv_lhs => rw [← fvx_map_Φ_Φ e T μ]
  rw [Measure.map_map hR hΦ']
  have : fvy_revE T ∘ fvx_Φ e.symm T = fvx_Φ e.symm T ∘ fvy_revE T := rfl
  rw [this, ← Measure.map_map hΦ' hR, hν, fvx_map_Φ_Φ]

/-- **Prop 13's `hrev`** for the duration-two correlated quadrant excursion. -/
theorem fvr_hrev (hCK : Imported.WedgeKernelCK) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ) :
    μ.map (fun f => fvn_rev (fvg_E1 f)) = μ.map fvg_E1 := by
  have h := fvr_IsExcD_rev hCK hBM hDoob hp0 hp1 two_pos hμ
  have : (fun f => fvn_rev (fvg_E1 f)) = fvg_E1 ∘ fvy_revE 2 := funext fun f => (fvr_E1_revE f).symm
  rw [this, ← Measure.map_map fvg_nf_measurable_E1 (fvy_revE_measurable 2), h]

end FV
