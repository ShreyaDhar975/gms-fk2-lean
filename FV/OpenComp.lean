import FV.OpenCompC
import FV.OpenCompD

/-!
# FV result 48, component graph property: `fvp_g_OpenComp` proved — top file

* `fvz_openComp`: `fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p)` (paper l.4570–4661, 4785–4813).
  For a window `win = (a₀, b₀, x)` choose `δ` with `b₀ < 1 - δ` and `θ < a₀` with `x/θ`
  rational. The reference joint convergence `fvz_RefGraph p δ θ win` (`FV/OpenCompC.lean`) comes
  from GMSI Cor. 6.8 (`GMS.PS.cone_limit_no_burger`) under `μ(· | X(-⌊θN⌋,-1)` has no burgers`)`,
  via the deterministic mark convergence `fvz_detConv` (`FV/OpenCompA*.lean`: laminarity,
  identification of discrete / continuum marks with maximal flexible-order intervals / maximal
  cone intervals, rational outer window and real endpoints) and the a.s. fact that the real
  window endpoints are not cone data of the Brownian part of the limit (`fvz_realPts_ae`,
  `FV/OpenCompB.lean`). The transfer to `ℰ_N^l` is `fvz_comp_of_ref` (`FV/OpenCompD*.lean`:
  results 34a/34b, joint history function, endpoint-box mass, regular variation of `J`,
  closed-set and inner-regularity argument).
* `fvt_result48''`, `fv_thm_finite_path_48''`, `fv_thm_finite_cones_48''`,
  `fv_thm_finite_both_48''`: result 48 and Theorems 1.1 / 1.2 with the graph hypothesis
  discharged.

New premises used (all existing GMS premises of `cone_limit_no_burger`):
`GMS.Imported.CondSkorokhod`, `CondRecouple`, `CondConeRegular`, `CondMaximalRegular`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- Choice of the parameters `δ`, `θ` for a window. -/
lemma fvz_params {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 - δ ∧ win.2.1 < 1 - δ ∧ θ < win.1 ∧
      ∃ q : ℚ, (q : ℝ) = -win.2.2 / θ := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  set δ : ℝ := min (1 / 4) ((1 - win.2.1) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hb : win.2.1 < 1 - δ := by
    have := min_le_right (1 / 4 : ℝ) ((1 - win.2.1) / 2); linarith
  have hx0 : 0 < win.2.2 := by linarith
  obtain ⟨q, hq1, -⟩ := exists_rat_btwn (lt_add_one (win.2.2 / win.1))
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq1
  set θ : ℝ := win.2.2 / q
  have hθ0 : 0 < θ := by positivity
  have hθa : θ < win.1 := by
    rw [div_lt_iff₀ hq0]; rw [div_lt_iff₀ h1] at hq1; linarith
  refine ⟨δ, θ, hδ0, hδ1, hθ0, by linarith, hb, hθa, -q, ?_⟩
  simp only [θ, Rat.cast_neg]
  field_simp

/-- **`fvp_g_OpenComp` holds.** -/
theorem fvz_openComp (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity)
    (CS : GMS.Imported.CondSkorokhod) (CRc : GMS.Imported.CondRecouple)
    (CCR : GMS.Imported.CondConeRegular) (CMR : GMS.Imported.CondMaximalRegular)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) : fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p) := by
  intro ε₀ ε₁ h0 h1 win hw M l ws hM hl hws ν hν _
  obtain ⟨δ, θ, hδ0, hδ1, hθ0, hθδ, hb, hθa, hq⟩ := fvz_params hw
  have hR : fvz_RefGraph p δ θ win :=
    fvz_refGraph hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML hP.SC CS CRc CCR CMR
      hWil CTE Blu hp0 hp1 hδ0 (by linarith) hθ0 hw hb hθa hq
  exact fvz_comp_of_ref hP hMED p hp0 hp1 hδ0 hδ1 hθ0 hθδ hw hb hR ε₀ ε₁ h0 h1 M l ws hM hl hws
    ν hν

section main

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

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR in
/-- **Result 48** (Prop. `fv-transfer`), unconditional modulo the library's premises. -/
theorem fvt_result48'' (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    fvt_Stmt48 p hp0 hp1 :=
  fvt_result48' hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1
    (fvz_openComp hP hMED CS CRc CCR CMR hWil CTE Blu p hp0 hp1)

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR in
/-- **Theorem 1.1** (conditional only on `fvf_Core52` and the premises). -/
theorem fv_thm_finite_path_48'' (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hcore : fvf_Core52 p hp0 hp1) : fvf_StmtThm11 p hp0 hp1 :=
  fv_thm_finite_path_48' hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 hBM
    hDoob p hp0 hp1 (fvz_openComp hP hMED CS CRc CCR CMR hWil CTE Blu p hp0 hp1) hcore

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR in
/-- **Theorem 1.2** (conditional only on Theorem 1.1 and the premises). -/
theorem fv_thm_finite_cones_48'' (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWKP : Imported.WedgeKernelPolar) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (h11 : fvf_StmtThm11 p hp0 hp1) {Q : Set ℝ} (hQc : Q.Countable)
    (hQ : Dense Q) : fvg_Thm12 p hp0 hp1 Q :=
  fv_thm_finite_cones_48' hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 hSk hSM
    hSupp hWKP hBM hDoob hp0 hp1 (fvz_openComp hP hMED CS CRc CCR CMR hWil CTE Blu p hp0 hp1)
    h11 hQc hQ

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 CS CRc CCR CMR in
/-- **Theorems 1.1 and 1.2 together** (conditional only on `fvf_Core52` and the premises). -/
theorem fv_thm_finite_both_48'' (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWKP : Imported.WedgeKernelPolar) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hcore : fvf_Core52 p hp0 hp1) {Q : Set ℝ} (hQc : Q.Countable)
    (hQ : Dense Q) : fvf_StmtThm11 p hp0 hp1 ∧ fvg_Thm12 p hp0 hp1 Q :=
  fv_thm_finite_both_48' hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 hSk hSM
    hSupp hWKP hBM hDoob hp0 hp1 (fvz_openComp hP hMED CS CRc CCR CMR hWil CTE Blu p hp0 hp1)
    hcore hQc hQ

end main

end FV
