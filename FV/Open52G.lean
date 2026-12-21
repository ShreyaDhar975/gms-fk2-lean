import FV.Open52
import FV.Open52GS

/-!
# FV §15: Theorem 1.1 (`thm:finite-path`) from result 48 and Proposition 13

The scaling hypothesis `hScale` of `fvqe_thm_finite_path_final` is discharged by
`fvqg_scale` (`FV/Open52GS.lean`, no premise).

* `fvq_core52`: the bulk integrated bridge estimate `fvf_Core52` from library premises,
  result 48 and Proposition 13 (`fvqe_core52` + `fvqf_HypReg`).
* `fvq_thm_finite_path`: **Theorem 1.1** (`fvf_StmtThm11`) from library premises, result 48
  and Proposition 13.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Sheffield Sheffield.Proved

noncomputable section

namespace FV

/-- The polynomial lower bound for `P(E_n)` (from `GMS.FK2.thm_empty_prob`). -/
lemma fvqg_hLB (hP : fve_Prem) (hM : GMS.FK2.Imported.ZMarkovHeatKernel) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (-K) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal := by
  obtain ⟨N, hN⟩ := GMS.FK2.thm_empty_prob hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2
    hP.Sup hP.MU hP.MC hP.ML hP.RT hP.NotMin hM p hp0 hp1 1 one_pos
  refine ⟨2 + 2 * GMS.coneMu p, N, fun n hn => ?_⟩
  rw [show -(2 + 2 * GMS.coneMu p) = -1 - 2 * GMS.coneMu p - 1 by ring]
  exact (hN n hn).1

/-- **The bulk integrated bridge estimate** `fvf_Core52` from result 48 and Proposition 13. -/
theorem fvq_core52 (hP : fve_Prem) (hFP : Imported.FirstPassageBridgePrefix)
    (hBlu : Imported.Blumenthal01Fin4) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) (hDoob : Imported.DoobHTransform)
    (hM : GMS.FK2.Imported.ZMarkovHeatKernel)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (h48 : fvt_Stmt48 p hp0 hp1)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ) :
    fvf_Core52 p hp0 hp1 :=
  fvqe_core52 hP hFP hBlu hCK hWKP hp0 hp1
    (fvqf_HypReg hP hSM hSupp hWil CTE Blu hWK hRS hCK hWKP p hp0 hp1 (fvqg_hLB hP hM hp0 hp1)
      (fvy_hE hCK hP.CBE hDoob p hp0 hp1) (fvqg_scale p hp0 hp1) h48 h13)

/-- **Theorem 1.1** (`thm:finite-path`) from result 48 and Proposition 13 (all other inputs
are library premises). -/
theorem fvq_thm_finite_path (hP : fve_Prem) (hFP : Imported.FirstPassageBridgePrefix)
    (hBlu : Imported.Blumenthal01Fin4) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) (hDoob : Imported.DoobHTransform)
    (hM : GMS.FK2.Imported.ZMarkovHeatKernel)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (h48 : fvt_Stmt48 p hp0 hp1)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ) :
    fvf_StmtThm11 p hp0 hp1 :=
  fvqe_thm_finite_path_final hP hFP hBlu hCK hWKP hDoob hM hSM hSupp hWil CTE Blu hWK hRS hp0
    hp1 (fvqg_scale p hp0 hp1) h48 h13

end FV
