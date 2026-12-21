import FV.Open48Mk1
import FV.Open48Mk2
import FV.Transfer48
import FV.Open48AC
import FV.Open48Disc
import FV.Open39H2
import FV.ExcExist
import FV.Open13

/-!
# FV result 48 (Prop. `fv-transfer`, l.4675): assembly

* `fvp_item3`: item (3) of `fvt_Stmt48` (joint convergence of `W_n` with the discrete maximal
  flexible-order marks to a law `ν` with first marginal `P`, carried by the graph of the
  continuum marks), from item (1) and the graph property `fvp_k_OpenGraph1` of subsequential
  joint limits. Proved here: tightness of the joint laws (marks lie in a compact box,
  `FV/Open48Mk2.lean`), measurability of the discrete marks, Prokhorov, the reduction of a finite
  family of windows to single windows, and the uniqueness of the joint limit (its first marginal
  is `P`, which determines a graph-carried law, by Lusin–Souslin; `FV/Open48Mk1.lean`), hence
  convergence of the whole sequence.
* `fvt_result48`: result 48 from the library's premises and `fvp_k_OpenGraph1`.
* `fv_thm_finite_path_48`, `fv_thm_finite_cones_48`: Theorems 1.1 and 1.2 with `h48`
  discharged (conditional on `fvp_k_OpenGraph1`).

## The open hypothesis

`fvp_k_OpenGraph1 p` is the paper's own content (proof of Prop. `fv-transfer`, mark part,
l.4785–4813, with the paragraphs after Lemma `ed-mark-transfer` on the Borel versions and the
affine-window stability, l.4600–4661): for one admissible window, every subsequential limit of
the joint laws of `(W_n, discrete mark)` under `ℚ_n` is carried by the graph of the continuum
mark. The paper's route (component level via result 47 with GMS Cor. 6.8 as reference, mixtures,
path coupling) is not formalized.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- **Open hypothesis (paper-internal): graph property of the joint mark limits** for a single
window. For every admissible window `win`, every strictly increasing `ψ` and every probability
law `ν` on `C([0,1],ℝ²) × ℝ³` such that the joint laws of `(W_{ψ j}, flexMark_{ψ j}(win))`
under `ℚ_{ψ j}` converge to `ν`, the law `ν` is carried by the graph of
`w ↦ fvt_contMark w win`. The first marginal of `ν` may be assumed absolutely continuous with
respect to the excursion law (item (2), which the paper uses for the a.s. continuum facts). -/
def fvp_k_OpenGraph1 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ win : ℝ × ℝ × ℝ, fvt_WinOK win → ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∀ ν : ProbabilityMeasure (fvx_E 1 × (ℝ × ℝ × ℝ)),
      fvt_ConvTo (fun j => fvt_Q p (ψ j)) (fun j X => (fvt_W (ψ j) X, fvt_flexMark (ψ j) X win))
        (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) →
      (∀ E : Measure (fvx_E 1), fvt_IsE p hp0 hp1 E →
        (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))).map Prod.fst ≪ E) →
      (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) {z | z.2 ≠ fvt_contMark z.1 win} = 0

lemma fvp_k_Q_zero_or_prob (p : unitInterval) (n : ℕ) :
    fvt_Q p n = 0 ∨ IsProbabilityMeasure (fvt_Q p n) := by
  by_cases h : mu p (GMS.FK2.EmptyEvent n) = 0
  · exact Or.inl (cond_eq_zero_of_meas_eq_zero h)
  · exact Or.inr (cond_isProbabilityMeasure h)

/-- **Result 48, item (3)**, from items (1), (2) and the graph property `fvp_k_OpenGraph1`. -/
theorem fvp_item3 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (htight : fvt_TightAlong (fvt_Q p) fvt_W)
    (h2 : ∀ E : Measure (fvx_E 1), fvt_IsE p hp0 hp1 E →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure (fvx_E 1),
      fvt_ConvTo (fun j => fvt_Q p (φ j)) (fun j => fvt_W (φ j)) (P : Measure (fvx_E 1)) →
      (P : Measure (fvx_E 1)) ≪ E)
    (hG : fvp_k_OpenGraph1 p hp0 hp1) :
    ∀ (k : ℕ) (win : Fin k → ℝ × ℝ × ℝ), (∀ i, fvt_WinOK (win i)) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure (fvx_E 1),
      fvt_ConvTo (fun j => fvt_Q p (φ j)) (fun j => fvt_W (φ j)) (P : Measure (fvx_E 1)) →
      ∃ ν : ProbabilityMeasure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ)),
        fvt_ConvTo (fun j => fvt_Q p (φ j))
          (fun j X => (fvt_W (φ j) X, fun i => fvt_flexMark (φ j) X (win i)))
          (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ))) ∧
        (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ))).map Prod.fst = P ∧
        (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ)))
          {z | z.2 ≠ fun i => fvt_contMark z.1 (win i)} = 0 := by
  intro k win hwin φ hφ P hP
  -- `ℚ_{φ j}` is a probability measure for all large `j`
  have h1 := hP (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
    probReal_univ] at h1
  obtain ⟨j₀, hj₀⟩ := (h1.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  have hprob : ∀ j, IsProbabilityMeasure (fvt_Q p (φ (j + j₀))) := by
    intro j
    rcases fvp_k_Q_zero_or_prob p (φ (j + j₀)) with h | h
    · have := hj₀ (j + j₀) (by omega)
      rw [h] at this
      simp at this
      linarith
    · exact h
  set φ' : ℕ → ℕ := fun j => φ (j + j₀) with hφ'
  have hφ'm : StrictMono φ' := hφ.comp (strictMono_id.add_const j₀)
  have hP' : fvt_ConvTo (fun j => fvt_Q p (φ' j)) (fun j => fvt_W (φ' j))
      (P : Measure (fvx_E 1)) := fun F =>
    (tendsto_add_atTop_iff_nat j₀).2 (hP F)
  have ht' : fvt_TightAlong (fun j => fvt_Q p (φ' j)) (fun j => fvt_W (φ' j)) := fun ε hε => by
    obtain ⟨K, hK, hb⟩ := htight ε hε
    exact ⟨K, hK, fun j => hb _⟩
  have hK : IsCompact (univ.pi fun _ : Fin k => fvp_k_box) :=
    isCompact_univ_pi fun _ => fvp_k_box_compact
  -- graph property of subsequential limits, coordinatewise
  have hgr : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ ν : ProbabilityMeasure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ)),
      fvt_ConvTo (fun j => fvt_Q p (φ' (ψ j)))
        (fun j X => (fvt_W (φ' (ψ j)) X, fun i => fvt_flexMark (φ' (ψ j)) X (win i)))
        (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ))) →
      (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ)))
        {z | z.2 ≠ fun i => fvt_contMark z.1 (win i)} = 0 := by
    intro ψ hψ ν hν
    refine fvp_k_graph_of_coords (fun i w => fvt_contMark w (win i)) _ fun i => ?_
    have hπ : Continuous fun z : fvx_E 1 × (Fin k → ℝ × ℝ × ℝ) => (z.1, z.2 i) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    have := hG (win i) (hwin i) (fun j => φ' (ψ j)) (hφ'm.comp hψ)
      (ν.map (fun z : fvx_E 1 × (Fin k → ℝ × ℝ × ℝ) => (z.1, z.2 i))) (fun F => by
        have hF := hν (F.compContinuous ⟨_, hπ⟩)
        simp only [compContinuous_apply, ContinuousMap.coe_mk] at hF
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map hπ.measurable.aemeasurable F.continuous.aestronglyMeasurable]
        exact hF) ?_
    · simpa [ProbabilityMeasure.toMeasure_map] using this
    intro E hE
    have hac := h2 E hE _ (hφ'm.comp hψ) (ν.map Prod.fst) (fun F => by
      have hF := hν (F.compContinuous ⟨_, continuous_fst⟩)
      simp only [compContinuous_apply, ContinuousMap.coe_mk] at hF
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map measurable_fst.aemeasurable F.continuous.aestronglyMeasurable]
      exact hF)
    show ((ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ))).map
      (fun z : fvx_E 1 × (Fin k → ℝ × ℝ × ℝ) => (z.1, z.2 i))).map Prod.fst ≪ E
    rw [Measure.map_map measurable_fst hπ.measurable]
    exact hac
  obtain ⟨ν, hν, hνm, hνg⟩ := fvp_k_engine (fun j => fvt_Q p (φ' j)) (fun j => fvt_W (φ' j))
    (fun j X i => fvt_flexMark (φ' j) X (win i)) (fun j => fvu_W_meas _)
    (fun j => measurable_pi_iff.2 fun i => fvp_k_flexMark_meas _ _)
    _ hK (fun j X => fun i _ => fvp_k_flexMark_mem _ X (hwin i)) ht' P hP'
    (fun w i => fvt_contMark w (win i)) hgr
  exact ⟨ν, fun F => (tendsto_add_atTop_iff_nat j₀).1 (hν F), hνm, hνg⟩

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
/-- **Result 48** (Prop. `fv-transfer`), from the library's premises and the open
paper-internal hypothesis `fvp_k_OpenGraph1` (graph property of the joint mark limits).
Items (1), (2) are unconditional modulo premises (`fvt_result48_tight'`, `fvp_item2'` with
`fvl_l_Centered` discharged by `fvl_l_centered_holds'` and result 46 by `fvp_result46`). -/
theorem fvt_result48 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hG : fvp_k_OpenGraph1 p hp0 hp1) : fvt_Stmt48 p hp0 hp1 := by
  -- parameters `ν, ξ, ψ₀`
  have hμh : 1 / 2 < GMS.coneMu p := fvd_W_coneMu_gt_half hp0 hp1
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  set ν : ℝ := (1 - GMS.coneMu p + 1 / 2) / 2 with hνdef
  set ξ : ℝ := (2 * ν + 1) / 2 with hξdef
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
  have htight : fvt_TightAlong (fvt_Q p) fvt_W :=
    fvt_result48_tight' hP hMED hR hP.RT hP.NotMin hM p hp0 hp1 hν1 hν2 hνξ hξ0 hξ1 hψ hC
  have h2 := fun E hE => fvp_item2' hP hMED hR hP.RT hP.NotMin hM p hp0 hp1 hν1 hν2 hνξ hξ0
    hξ1 hψ hC h46 E hE
  exact fun E hE => ⟨htight, h2 E hE, fvp_item3 p hp0 hp1 htight h2 hG⟩

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **Theorem 1.1** with result 48 discharged (conditional on `fvp_k_OpenGraph1` and the
open `fvf_Core52`). -/
theorem fv_thm_finite_path_48 (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hG : fvp_k_OpenGraph1 p hp0 hp1) (hcore : fvf_Core52 p hp0 hp1) :
    fvf_StmtThm11 p hp0 hp1 :=
  fv_thm_finite_path' hCK hBM hDoob p hp0 hp1
    (fvt_result48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1 hG)
    hcore

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **Theorem 1.2** with result 48 and Prop. 13's hypotheses discharged (conditional on
`fvp_k_OpenGraph1` and Theorem 1.1). -/
theorem fv_thm_finite_cones_48 (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWKP : Imported.WedgeKernelPolar) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hG : fvp_k_OpenGraph1 p hp0 hp1) (h11 : fvf_StmtThm11 p hp0 hp1)
    {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    fvg_Thm12 p hp0 hp1 Q :=
  fv_thm_finite_cones'' hSk hSM hSupp hWil CTE Blu hWK hRS hCK hWKP hBM hDoob hp0 hp1 h11
    (fvt_result48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 p hp0 hp1 hG)
    hQc hQ

include hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **Theorems 1.1 and 1.2 together** (conditional on `fvp_k_OpenGraph1` and `fvf_Core52`). -/
theorem fv_thm_finite_both_48 (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWKP : Imported.WedgeKernelPolar) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hG : fvp_k_OpenGraph1 p hp0 hp1) (hcore : fvf_Core52 p hp0 hp1)
    {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    fvf_StmtThm11 p hp0 hp1 ∧ fvg_Thm12 p hp0 hp1 Q := by
  have h11 := fv_thm_finite_path_48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS
    Blu4 hBM hDoob p hp0 hp1 hG hcore
  exact ⟨h11, fv_thm_finite_cones_48 hP hMED hMF hCK hR hM CTE RC CR MR LR SM hWil Blu hWK hRS
    Blu4 hSk hSM hSupp hWKP hBM hDoob hp0 hp1 hG h11 hQc hQ⟩

end main

end FV
