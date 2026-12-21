import FV.Open48G5

/-!
# FV result 48 without `hG`: the graph property from the component statement — top file

* `fvp_g_graph1`: `fvp_k_OpenGraph1 p` from the library's premises (those of `fvt_result48`)
  and the component graph property `fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p)` (open,
  paper-internal; `FV/Open48G4.lean`). Prop. 38, the block modulus (result 37), the lower bound
  on `P(E_n)` and result 46 are discharged exactly as in `fvt_result48` / `fvp_item2'`.
* `fvt_result48'`, `fv_thm_finite_path_48'`, `fv_thm_finite_cones_48'`,
  `fv_thm_finite_both_48'`: result 48 and Theorems 1.1 / 1.2 with `hG` replaced by
  `fvp_g_OpenComp`.

Files: `Open48G0` (definitions: block marks, affine time change), `Open48G1` (measurability of
the continuum mark), `Open48G2` (deterministic identity discrete mark = affine image of the
block mark of the interior word), `Open48G3` (joint mixture decomposition), `Open48G4` (the
open component statement and its uniform form), `Open48G5` (the reduction).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- The exponent `ξ` used in `fvt_result48`: `ξ = (2ν+1)/2`, `ν = (1 - μ + 1/2)/2`. -/
def fvp_g_xi (p : unitInterval) : ℝ := (2 * ((1 - GMS.coneMu p + 1 / 2) / 2) + 1) / 2

section main

variable (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity) (hMF : Imported.MeanderFdd)
  (hCK : Imported.WedgeKernelCK) (hR : Imported.SheffieldReroot)
  (hM : GMS.FK2.Imported.ZMarkovHeatKernel) (CTE : GMS.Imported.ConeTimeExists)
  (RC : GMS.Imported.Recouple) (CR : GMS.Imported.ConeRegular) (MR : GMS.Imported.MaximalRegular)
  (LR : GMS.Imported.LoopRegular) (SM : Imported.StrongMarkovStop)
  (hWil : Imported.WilliamsReversal) (Blu : Imported.Blumenthal01)
  (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
  (Blu4 : Imported.Blumenthal01Fin4)

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **The graph property `fvp_k_OpenGraph1`** from the library's premises and the component
graph property `fvp_g_OpenComp`. -/
theorem fvp_g_graph1 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hComp : fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p)) : fvp_k_OpenGraph1 p hp0 hp1 := by
  have hμh : 1 / 2 < GMS.coneMu p := fvd_W_coneMu_gt_half hp0 hp1
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  set ν : ℝ := (1 - GMS.coneMu p + 1 / 2) / 2 with hνdef
  set ξ : ℝ := (2 * ν + 1) / 2 with hξdef
  have hξe : fvp_g_xi p = ξ := rfl
  rw [hξe] at hComp
  have hν1 : 1 - GMS.coneMu p < ν := by rw [hνdef]; linarith
  have hν2 : ν < 1 / 2 := by rw [hνdef]; linarith
  have hνξ : 2 * ν < ξ := by rw [hξdef]; linarith
  have hξ0 : 0 < ξ := by rw [hξdef]; linarith
  have hξ1 : ξ < 1 := by rw [hξdef]; linarith
  obtain ⟨Cc⟩ := hP.SC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨ψ₀, hψ⟩ := GMS.FK2.I_reg_var_repr (P' := Cc.P) hP.Shi hP.Shi2 hP.Sup hP.MU hP.MC
    hP.ML Cc.B Cc.hB Cc.hind p hp0 hp1
  have hC : fvl_l_Centered p :=
    fvl_l_centered_holds' hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML CTE hP.SC RC CR MR
      LR SM hWil Blu hWK hRS Blu4 hP.RWT hP.LC hP.HJ hP.NA hp0 hp1
  have h46 : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁ :=
    fun ε₀ ε₁ h0 h1 => fvp_result46 hP hMED hMF hCK (ν := ν)
      ⟨hp0, hp1, hν1, hν2, hνξ, hξ1, h0, h1⟩ hψ hp0 hp1
  have h38 := fvl_large_block' hR hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2 hP.Sup hP.MU
    hP.MC hP.ML hP.RT hP.NotMin hM p hp0 hp1 hC hξ0 hξ1
  have hB : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvu_BlockOsc p ξ ε₀ ε₁ :=
    fun ε₀ ε₁ h0 h1 => fvu_blockOsc_of_37 (ν := ν) ⟨hp0, hp1, hν1, hν2, hνξ, hξ1, h0, h1⟩
      (fve_result37 hP hMED ⟨hp0, hp1, hν1, hν2, hνξ, hξ1, h0, h1⟩ hψ)
  have hEn : ∃ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (n : ℝ) ^ (-B) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal := by
    obtain ⟨N, hN⟩ := GMS.FK2.thm_empty_prob hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2
      hP.Sup hP.MU hP.MC hP.ML hP.RT hP.NotMin hM p hp0 hp1 1 one_pos
    refine ⟨2 + 2 * GMS.coneMu p, N, fun n hn => ?_⟩
    rw [show -(2 + 2 * GMS.coneMu p) = -1 - 2 * GMS.coneMu p - 1 by ring]
    exact (hN n hn).1
  exact fvp_g_graph1_of_comp p hp0 hp1 hξ0 hξ1 hComp h46 h38 hB hEn

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **Result 48** with the graph hypothesis replaced by the component statement. -/
theorem fvt_result48' (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hComp : fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p)) : fvt_Stmt48 p hp0 hp1 :=
  fvt_result48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1
    (fvp_g_graph1 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1 hComp)

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **Theorem 1.1** (conditional on `fvp_g_OpenComp` and `fvf_Core52`). -/
theorem fv_thm_finite_path_48' (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hComp : fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p))
    (hcore : fvf_Core52 p hp0 hp1) : fvf_StmtThm11 p hp0 hp1 :=
  fv_thm_finite_path_48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 hBM hDoob
    p hp0 hp1
    (fvp_g_graph1 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1 hComp)
    hcore

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **Theorem 1.2** (conditional on `fvp_g_OpenComp` and Theorem 1.1). -/
theorem fv_thm_finite_cones_48' (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWKP : Imported.WedgeKernelPolar) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hComp : fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p))
    (h11 : fvf_StmtThm11 p hp0 hp1) {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    fvg_Thm12 p hp0 hp1 Q :=
  fv_thm_finite_cones_48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 hSk hSM
    hSupp hWKP hBM hDoob hp0 hp1
    (fvp_g_graph1 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1 hComp)
    h11 hQc hQ

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **Theorems 1.1 and 1.2 together** (conditional on `fvp_g_OpenComp` and `fvf_Core52`). -/
theorem fv_thm_finite_both_48' (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWKP : Imported.WedgeKernelPolar) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hComp : fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p))
    (hcore : fvf_Core52 p hp0 hp1) {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    fvf_StmtThm11 p hp0 hp1 ∧ fvg_Thm12 p hp0 hp1 Q :=
  fv_thm_finite_both_48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 hSk hSM
    hSupp hWKP hBM hDoob hp0 hp1
    (fvp_g_graph1 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1 hComp)
    hcore hQc hQ

end main

end FV
