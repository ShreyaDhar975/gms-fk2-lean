import FV.Open39
import FV.OpenArc

/-!
# FV Lemma 39: discharging the hypothesis `fvs_H2` via `FV/OpenArc*`

`fvs_H2_holds`: GMS I's `ZB` has a measurable continuous version whose increment processes are
correlated Brownian motions (`fvw_ZB_version`, `fvw_isCorrBM_rev`, `fvw_isCorrBM_shift` of
`FV/OpenArcZB.lean`). Hence `fvl_l_centered_holds'` and `fvl_large_block_holds'` without `H2`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

theorem fvs_H2_holds {p : unitInterval} (hp1 : (p : ℝ) < 1 / 2) : fvs_H2 p := by
  intro Ω _ P _ B hB hind
  obtain ⟨Z, hZm, hZ⟩ := fvw_ZB_version hB p
  exact ⟨Z, fvw_version_ext hZ, fun q => fvw_isCorrBM_rev hB hind hp1 hZm hZ q,
    fun q => fvw_isCorrBM_shift hB hind hp1 hZm hZ q⟩

section main

variable (Shi : GMS.Imported.Shimura43) (Shi2 : GMS.Imported.Shimura2)
  (Sup : GMS.Imported.BMSupport) (NotMin : GMS.Imported.BMNotAtMin)
  (MU : GMS.Imported.MeanderUniform) (MC : GMS.Imported.MinCDFCont)
  (ML : GMS.Imported.MeanderLimit) (CTE : GMS.Imported.ConeTimeExists)
  (SC : GMS.Imported.SheffieldCoupling) (RC : GMS.Imported.Recouple)
  (CR : GMS.Imported.ConeRegular) (MR : GMS.Imported.MaximalRegular)
  (LR : GMS.Imported.LoopRegular)
  (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
  (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
  (hRS : Imported.ReflectionSup) (Blu4 : Imported.Blumenthal01Fin4)
  (hT : FV.Imported.ReducedWalkTail) (hLC : GMS.Imported.LevelCross)
  (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)

include Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 hT hLC hHJ hNA in
/-- **Lemma 39, centred estimate `(lb-centered-local)`**, from premises only. -/
theorem fvl_l_centered_holds' {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    fvl_l_Centered p :=
  fvl_l_centered_holds Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4
    hT hLC hHJ hNA hp0 hp1 (fvs_H2_holds hp1)

variable (hR : Imported.SheffieldReroot) (hDoney : GMS.Imported.DoneyLLT)
  (RT : GMS.Imported.RenewalTauberian) (hM : GMS.FK2.Imported.ZMarkovHeatKernel)

include Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 hT hLC hHJ hNA
  hR hDoney RT hM in
/-- **FV Result 38** (`fvl_large_block'`) without `hC`, from premises only. -/
theorem fvl_large_block_holds' (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ q > 0, ∃ a ε a' : ℝ, 0 < a ∧ 0 < ε ∧ 0 < a' ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 - q) * mu p (GMS.FK2.EmptyEvent n) ≤
        mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_LB (2*n) ⌊(n:ℝ)^ξ⌋₊ a ε ξ a' X}) :=
  fvl_large_block_holds Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4
    hT hLC hHJ hNA hR hDoney RT hM p hp0 hp1 (fvs_H2_holds hp1) hξ0 hξ1

end main

end FV
