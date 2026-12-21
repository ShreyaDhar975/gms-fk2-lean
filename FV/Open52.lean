import FV.Open52E
import FV.Open52F

/-!
# FV §15: Theorem 1.1 (`thm:finite-path`) without the `fvf_Core52` hypothesis

**`fvqe_thm_finite_path`.** Theorem 1.1 (`fvf_StmtThm11`) from the premises
`fve_Prem`, `Imported.FirstPassageBridgePrefix`, `Imported.Blumenthal01Fin4`,
`Imported.WedgeKernelCK`, `Imported.WedgeKernelPolar`, `Imported.DoobHTransform`, result 48
(`fvt_Stmt48`) and the regularization-probability hypothesis `fvqe_HypReg`
(`FV/Open52EDefs.lean`): `fv_thm_finite_path'` with `hcore := fvqe_core52 …`.

**`fvqe_thm_finite_path_final`.** The same with `fvqe_HypReg` discharged by part F
(`fvqf_HypReg`, `FV/Open52F.lean`, from `fvt_Stmt48` and Proposition 13), the polynomial lower
bound for `P(E_n)` from `GMS.FK2.thm_empty_prob` (extra premise `Imported.ZMarkovHeatKernel`),
and the duration-one excursion from `fvy_hE`. Remaining non-premise hypotheses: `h48`, `h13`,
and `hScale` (Brownian scaling + time reversal of the excursion law, carried by part F).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Sheffield Sheffield.Proved

noncomputable section

namespace FV

/-- **Theorem 1.1** from result 48 and the regularization hypothesis `fvqe_HypReg`. -/
theorem fvqe_thm_finite_path (hP : fve_Prem) (hFP : Imported.FirstPassageBridgePrefix)
    (hBlu : Imported.Blumenthal01Fin4) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) (hDoob : Imported.DoobHTransform) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (h48 : fvt_Stmt48 p hp0 hp1)
    (hreg : fvqe_HypReg p hp0 hp1) : fvf_StmtThm11 p hp0 hp1 :=
  fv_thm_finite_path' hCK hP.CBE hDoob p hp0 hp1 h48
    (fvqe_core52 hP hFP hBlu hCK hWKP hp0 hp1 hreg)

/-- **Theorem 1.1** from result 48, Proposition 13 and the scaling hypothesis `hScale` of part F
(all other inputs are library premises). -/
theorem fvqe_thm_finite_path_final (hP : fve_Prem) (hFP : Imported.FirstPassageBridgePrefix)
    (hBlu : Imported.Blumenthal01Fin4) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) (hDoob : Imported.DoobHTransform)
    (hM : GMS.FK2.Imported.ZMarkovHeatKernel)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2)
    (hScale : ∀ E : Measure (fvx_E 1), IsProbabilityMeasure E → fvt_IsE p hp0 hp1 E →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (E.map fvf_Φ))
    (h48 : fvt_Stmt48 p hp0 hp1)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ) :
    fvf_StmtThm11 p hp0 hp1 := by
  have hLB : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (-K) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal := by
    obtain ⟨N, hN⟩ := GMS.FK2.thm_empty_prob hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2
      hP.Sup hP.MU hP.MC hP.ML hP.RT hP.NotMin hM p hp0 hp1 1 one_pos
    refine ⟨2 + 2 * GMS.coneMu p, N, fun n hn => ?_⟩
    rw [show -(2 + 2 * GMS.coneMu p) = -1 - 2 * GMS.coneMu p - 1 by ring]
    exact (hN n hn).1
  exact fvqe_thm_finite_path hP hFP hBlu hCK hWKP hDoob hp0 hp1 h48
    (fvqf_HypReg hP hSM hSupp hWil CTE Blu hWK hRS hCK hWKP p hp0 hp1 hLB
      (fvy_hE hCK hP.CBE hDoob p hp0 hp1) hScale h48 h13)

end FV
