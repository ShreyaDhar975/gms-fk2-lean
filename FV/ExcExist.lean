import FV.ExcExistFdd3
import FV.ExcExistPath
import FV.Bulk
import FV.Cones
import GMSFK2.Endpoint

/-!
# FV §2: existence of the Brownian excursion in the wedge / correlated quadrant (tex l.546–561)

Construction (deviation from the paper, documented): instead of gluing two meander bridges at
the midpoint by disintegration, we take the **space-time inversion** of the process `Y`
conditioned to stay in the quadrant (Lemma 11, `fvn_IsHProc`):
`X(t) = (1 - t/T) · A Y(t/(1 - t/T))` (`A` = whitening). Its finite-dimensional laws are exactly
the excursion densities `eq:bi-excursion-density` (`fvy_X_fdd`, a pointwise kernel identity
plus Markov induction). Continuity at `T` follows from the reversal symmetry of those fdds
(`fvy_excLaw_rev`, `fvy_exists_of_fdd`).

* `fvy_exc_exists`: for every `T > 0` there is a wedge excursion law of duration `T`, and it is
  reversal invariant.
* `fvy_IsExc_rev`: every wedge excursion law is reversal invariant (by uniqueness).
* `fvy_excD_exists`, `fvy_hE`: the correlated quadrant excursion law exists for every `T > 0`
  (via the whitening transport), in particular for `T = 1` (`fvt_IsE`).
* `fv_thm_finite_path'`, `fv_thm_finite_cones'`: Theorems 1.1 and 1.2 without the
  excursion-existence hypothesis.

Premises used: `Imported.WedgeKernelCK`, `GMS.FK2.Imported.CorrBMExists`,
`Imported.DoobHTransform` (all pre-existing; no new premise).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- **Existence of the Brownian excursion in the wedge**, every duration `T > 0`, together with
reversal invariance of its path law. -/
theorem fvy_exc_exists (hCK : Imported.WedgeKernelCK) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {T : ℝ} (hT : 0 < T) :
    ∃ μ : Measure (fvx_E T), IsProbabilityMeasure μ ∧ fvx_IsExc (fvx_omega p) T hT μ ∧
      μ.map (fvy_revE T) = μ := by
  obtain ⟨Ω', _, P', hP', Z, hZ⟩ := hBM p hp0 hp1
  obtain ⟨Ω, _, P, hP, Y, hY⟩ := hDoob p hp0 hp1 P' Z hP' hZ
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  have hwc : Continuous (fvx_white (p : ℝ)) := (fvx_whiteH p hp0 hp1).continuous
  refine fvy_exists_of_fdd (fvx_omega p) hω1 hω2 hT P (fun o t => fvy_X p T (Y o) t)
    (fun t => ?_) (fun o => ?_) ?_ (fun j τ hτ hτ0 hτT => fvy_X_fdd hCK hp0 hp1 hY hT τ hτ hτ0 hτT)
  · have hc : Continuous fun w : PathL => fvy_X p T w t := by
      unfold fvy_X
      exact (continuous_const (y := (1 - t / T : ℝ))).smul
        (hwc.comp (continuous_eval_const (F := PathL) (t / (1 - t / T))))
    exact hc.measurable.comp hY.meas
  · unfold fvy_X
    intro t ht
    have hc : 1 - t / T ≠ 0 := by
      have : t / T < 1 := (div_lt_one hT).2 ht
      linarith
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => 1 - t / T) t :=
      (continuous_const.sub (continuous_id.div_const T)).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => t / (1 - t / T)) t := continuousAt_id.div h1 hc
    exact h1.smul (hwc.continuousAt.comp ((Y o).continuous.continuousAt.comp h2))
  · filter_upwards [hY.path] with o ho
    simp only [fvy_X, zero_div, sub_zero, one_smul, ho.1 0 le_rfl]
    simp [fvx_white]

/-- **Every wedge excursion law is reversal invariant** (path level). -/
theorem fvy_IsExc_rev (hCK : Imported.WedgeKernelCK) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {T : ℝ} (hT : 0 < T) (μ : Measure (fvx_E T))
    [IsProbabilityMeasure μ] (hμ : fvx_IsExc (fvx_omega p) T hT μ) :
    μ.map (fvy_revE T) = μ := by
  obtain ⟨ν, hν, hνE, hνr⟩ := fvy_exc_exists hCK hBM hDoob hp0 hp1 hT
  rw [fvx_IsExc_unique hT hμ hνE, hνr]

/-- **Existence of the correlated quadrant excursion law**, every duration `T > 0`. -/
theorem fvy_excD_exists (hCK : Imported.WedgeKernelCK) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {T : ℝ} (hT : 0 < T) :
    ∃ μ : Measure (fvx_E T), IsProbabilityMeasure μ ∧
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) T hT μ := by
  obtain ⟨ν, hν, hνE, -⟩ := fvy_exc_exists hCK hBM hDoob hp0 hp1 hT
  set e := fvx_whiteH p hp0 hp1
  refine ⟨ν.map (fvx_Φ e.symm T), ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (fvx_Φ_continuous _ T).aemeasurable).2 hν
  · unfold fvx_IsExcD
    rw [fvx_map_Φ_Φ' e T ν]
    exact hνE

/-- The duration-one quadrant excursion (`hE` / `hE1` of Theorems 1.1, 1.2). -/
theorem fvy_hE (hCK : Imported.WedgeKernelCK) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) :
    ∃ E : Measure (fvx_E 1), IsProbabilityMeasure E ∧ fvt_IsE p hp0 hp1 E :=
  fvy_excD_exists hCK hBM hDoob hp0 hp1 one_pos

/-- **Theorem 1.1** without the excursion-existence hypothesis. -/
theorem fv_thm_finite_path' (hCK : Imported.WedgeKernelCK)
    (hBM : GMS.FK2.Imported.CorrBMExists) (hDoob : Imported.DoobHTransform) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (h48 : fvt_Stmt48 p hp0 hp1)
    (hcore : fvf_Core52 p hp0 hp1) : fvf_StmtThm11 p hp0 hp1 :=
  fv_thm_finite_path hCK p hp0 hp1 h48 (fvy_hE hCK hBM hDoob p hp0 hp1) hcore

/-- **Theorem 1.2** without the excursion-existence hypothesis `hE1`. -/
theorem fv_thm_finite_cones' (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC)
    (hSupp : Imported.ExcPathSupport) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hBM : GMS.FK2.Imported.CorrBMExists) (hDoob : Imported.DoobHTransform)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h11 : fvf_StmtThm11 p hp0 hp1) (h48 : fvt_Stmt48 p hp0 hp1)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ)
    {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    fvg_Thm12 p hp0 hp1 Q := by
  obtain ⟨E, -, hE⟩ := fvy_hE hCK hBM hDoob p hp0 hp1
  exact fv_thm_finite_cones hSk hSM hSupp hWil CTE Blu hWK hRS hCK hWKP hp0 hp1 h11 h48
    ⟨E, hE⟩ h13 hQc hQ

end FV

