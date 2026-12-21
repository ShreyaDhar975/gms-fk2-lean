import FV.OpenComp
import FV.Open52G
import FV.Open13

/-!
# Main theorems of the finite-volume paper, with no open hypotheses

Theorem 1.1 (`fvf_StmtThm11`) and Theorem 1.2 (`fvg_Thm12`) assuming only the library's
`Imported.*` premises (cited / classical results). Result 48 is `fvt_result48''`
(`FV/OpenComp.lean`), Proposition 13's hypothesis is `fvg_hyp13_holds` (`FV/Open13.lean`), and the
§14–15 core is `fvq_thm_finite_path` (`FV/Open52G.lean`).
-/

open MeasureTheory

namespace FV

section final
variable (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity) (hMF : Imported.MeanderFdd)
  (hCK : Imported.WedgeKernelCK) (hR : Imported.SheffieldReroot)
  (hM : GMS.FK2.Imported.ZMarkovHeatKernel) (CTE : GMS.Imported.ConeTimeExists)
  (RC : GMS.Imported.Recouple) (CR : GMS.Imported.ConeRegular) (MR : GMS.Imported.MaximalRegular)
  (LR : GMS.Imported.LoopRegular) (SM : Imported.StrongMarkovStop)
  (hWil : Imported.WilliamsReversal) (Blu : Imported.Blumenthal01)
  (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
  (Blu4 : Imported.Blumenthal01Fin4)
  (CS : GMS.Imported.CondSkorokhod) (CRc : GMS.Imported.CondRecouple)
  (CCR : GMS.Imported.CondConeRegular) (CMR : GMS.Imported.CondMaximalRegular)
  (hFP : Imported.FirstPassageBridgePrefix) (hWKP : Imported.WedgeKernelPolar)
  (hDoob : Imported.DoobHTransform) (hSM : Imported.ExcStrongMarkovAC)
  (hSupp : Imported.ExcPathSupport) (hBM : GMS.FK2.Imported.CorrBMExists)
  (hSk : Imported.SkorokhodTransfer)

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR hFP hWKP
  hDoob hSM hSupp hBM in
/-- **Theorem 1.1** (`thm:finite-path`), modulo the library's `Imported.*` premises only. -/
theorem fv_theorem_1_1 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    fvf_StmtThm11 p hp0 hp1 :=
  fvq_thm_finite_path hP hFP Blu4 hCK hWKP hDoob hM hSM hSupp hWil CTE Blu hWK hRS hp0 hp1
    (fvt_result48'' hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR
      p hp0 hp1)
    (fvg_hyp13_holds hCK hBM hDoob hSM hWil hWK hRS hp0 hp1)

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR hFP hWKP
  hDoob hSM hSupp hBM hSk in
/-- **Theorem 1.2** (`thm:finite-cones`), modulo the library's `Imported.*` premises only. -/
theorem fv_theorem_1_2 {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) : fvg_Thm12 p hp0 hp1 Q :=
  fv_thm_finite_cones_48'' hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc
    CCR CMR hSk hSM hSupp hWKP hBM hDoob hp0 hp1
    (fv_theorem_1_1 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR
      hFP hWKP hDoob hSM hSupp hBM hp0 hp1) hQc hQ

end final

end FV
