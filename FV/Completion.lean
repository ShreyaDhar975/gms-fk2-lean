import FV.CompletionUtil
import FV.CompletionUpper
import FV.CompletionUpper35
import FV.CompletionLower
import FV.CompletionTime32
import FV.CompletionTime33
import FV.CompletionBoxA
import FV.CompletionBoxB
import FV.CompletionDiam
import FV.CompletionTight
import FV.RenewalGap

/-!
# FV §8–§9: completion estimates (results 30–37) — main theorems

Source: `source/finite_volume_proof_reviewed.tex`, l.2944-3804. Definitions and the statements
`fve_Stmt30` … `fve_Stmt37` are in `FV/CompletionDefs.lean` (see its docstring for the
conventions). This file discharges all cross-dependencies between the results:

* utilities: `fve_potter_psi0`, `fve_potter_psi2`, `fve_fewF` (`CompletionUtil`);
* 30 `fve_completion_upper` (`CompletionUpper30`), 35 `fve_compact_buffer` (`CompletionUpper35`);
* 31 `fve_lc_lower` (`CompletionLower`);
* 32 `fve_lc_time_max` (`CompletionTime32`), 33 `fve_lc_fast` (`CompletionTime33`);
* 34 `fve_lc_endpoint_box_a/b` (`CompletionBoxA/B`); 36 `fve_lc_final_diameter`
  (`CompletionDiam`); 37 `fve_lc_tightness` (`CompletionTight`).

Premises: the bundle `fve_Prem` (existing GMS / GMSFK2 / FV imported premises, plus
`fvd_BrownianGapPos`, which `fve_Prem.ofGapPremises` discharges via `fvm_gapPos`), and for
34a and 37 the new premise `FV.Imported.MeanderEndpointDensity` (`CompletionBoxPrem`).
-/

open Sheffield MeasureTheory ProbabilityTheory
open GMS.FK2

noncomputable section

namespace FV

/-- Build `fve_Prem` without the hypothesis `fvd_BrownianGapPos`, which is proved in
`FV/RenewalGap.lean` (`fvm_gapPos`) from `HitJointLaw`, `FirstPassageBridgePrefix`,
`Blumenthal01Fin4`. -/
theorem fve_Prem.ofGapPremises
    (SC : GMS.Imported.SheffieldCoupling) (LC : GMS.Imported.LevelCross)
    (HJ : GMS.Imported.HitJointLaw) (NA : GMS.Imported.NormalAttraction)
    (Doney : GMS.Imported.DoneyLLT) (Shi : GMS.Imported.Shimura43)
    (Shi2 : GMS.Imported.Shimura2) (Sup : GMS.Imported.BMSupport)
    (MU : GMS.Imported.MeanderUniform) (MC : GMS.Imported.MinCDFCont)
    (ML : GMS.Imported.MeanderLimit) (MS : GMS.FK2.Imported.MeanderSupport)
    (MMA : GMS.FK2.Imported.MeanderMinNoAtom) (MQ : GMS.FK2.Imported.MeanderQuadSM)
    (CBE : GMS.FK2.Imported.CorrBMExists) (RM : GMS.FK2.Imported.ReflectionMarkov)
    (CBD : GMS.FK2.Imported.CorrBMDecomp) (ITE : GMS.FK2.Imported.IndepTimeEval)
    (SMH : GMS.FK2.Imported.StrongMarkovHit) (GR : GMS.FK2.Imported.GamblersRuin)
    (WE : GMS.FK2.Imported.WedgeExit) (QSL : GMS.FK2.Imported.QuadSurvivalLower)
    (RT : GMS.Imported.RenewalTauberian) (NotMin : GMS.Imported.BMNotAtMin)
    (RWT : Imported.ReducedWalkTail) (Harris : Imported.HarrisProduct)
    (FP : Imported.FirstPassageBridgePrefix) (Blu : Imported.Blumenthal01Fin4) : fve_Prem :=
  ⟨SC, LC, HJ, NA, Doney, Shi, Shi2, Sup, MU, MC, ML, MS, MMA, MQ, CBE, RM, CBD, ITE, SMH, GR,
    WE, QSL, RT, NotMin, RWT, Harris, fvm_gapPos LC HJ FP Blu⟩

variable {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}

/-- **Proposition `completion-upper`** (result 30). -/
theorem fve_result30 (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁ :=
  fve_completion_upper hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar)

/-- **Proposition `lc-lower`** (result 31). -/
theorem fve_result31 (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁ :=
  fve_lc_lower hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar)

/-- **Proposition `lc-time-max`** (result 32). -/
theorem fve_result32 (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    fve_Stmt32 p ψ₀ ν ξ ε₀ ε₁ :=
  fve_lc_time_max hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar) (fve_result30 hP hpar hψ)

/-- **Lemma `lc-fast`** (result 33). -/
theorem fve_result33 (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    fve_Stmt33 p ψ₀ ν ξ ε₀ ε₁ :=
  fve_lc_fast hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar) (fve_result30 hP hpar hψ)

/-- **Proposition `lc-endpoint-box`**, density assertion (result 34, second part). -/
theorem fve_result34b (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    fve_Stmt34b p ν ξ ε₀ ε₁ :=
  fve_lc_endpoint_box_b hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar) (fve_result30 hP hpar hψ) (fve_result31 hP hpar hψ)

/-- **Proposition `lc-endpoint-box`**, eq. `lc-endpoint-box` (result 34, first part). -/
theorem fve_result34a (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity)
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) : fve_Stmt34a p ν ξ ε₀ ε₁ :=
  fve_lc_endpoint_box_a hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar) (fve_result30 hP hpar hψ) (fve_result31 hP hpar hψ)
    (fve_result32 hP hpar hψ) (fve_result33 hP hpar hψ) hMED

/-- **Lemma `lc-compact-buffer`** (result 35). -/
theorem fve_result35 (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    fve_Stmt35 p ν ξ ε₀ ε₁ :=
  fve_compact_buffer hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar) (fve_result31 hP hpar hψ)

/-- **Proposition `lc-final-diameter`** (result 36). -/
theorem fve_result36 (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    fve_Stmt36 p ν ξ ε₀ ε₁ :=
  fve_lc_final_diameter hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar) (fve_result30 hP hpar hψ) (fve_result31 hP hpar hψ)
    (fve_result35 hP hpar hψ)

/-- **Proposition `lc-conditioned-tightness`** (result 37). -/
theorem fve_result37 (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity)
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) : fve_Stmt37 p ξ ε₀ ε₁ :=
  fve_lc_tightness hP hpar hψ (fve_potter_psi0 hpar hψ) (fve_potter_psi2 hP hpar hψ)
    (fve_fewF hP hpar) (fve_result30 hP hpar hψ) (fve_result31 hP hpar hψ)
    (fve_result32 hP hpar hψ) (fve_result33 hP hpar hψ) (fve_result36 hP hpar hψ) hMED

end FV
