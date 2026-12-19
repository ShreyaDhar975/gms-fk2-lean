import FV.Open13AC
import FV.Open13Rev
import FV.Open13Reg

/-!
# FV Proposition 13: the excursion hypotheses discharged (top file)

For the duration-two correlated quadrant excursion law `μ` (`fvx_IsExcD`), rescaled to unit
time by `fvg_E1`:

* `fvr_hac` (FV/Open13AC.lean): `Law(E1|[0,1/2]) ≪ Law(Y|[0,1/2])` for the `𝔥`-process `Y` of
  Lemma 11. Route: exact density `ρ_1(f(1))` of the excursion on `[0,1]` with respect to `Y`
  (fdd identity `fvr_core` = Markov induction with terminal weight + telescoping of the
  `𝔥`-kernel; path level by finite cylinders `fvr_ext1`), then Brownian scaling of `Y`
  (`fvn_scaling`).
* `fvr_hreg` (FV/Open13Reg.lean): a.s. cone regularity on `(0,1)`. Backward part from Cor 8 and
  Lemma 9 transferred by local absolute continuity (`Imported.ExcStrongMarkovAC` at
  deterministic rational times); forward part from the same applied to the time-reversed
  Brownian window (`fva2r_isCorrBM_rev`).
* `fvr_hrev` (FV/Open13Rev.lean): reversal invariance, transported from `fvy_IsExc_rev`.

Main results: `fvg_hyp13_holds`, `fv_prop13` (Proposition 13 for the excursion without the
hypotheses `hac`, `hreg`, `hrev`), `fv_thm_finite_cones''` (Theorem 1.2 without `h13`).
No new premises.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- **The hypotheses of Proposition 13 hold for the duration-two correlated quadrant
excursion.** -/
theorem fvg_hyp13_holds (hCK : Imported.WedgeKernelCK) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) (hSM : Imported.ExcStrongMarkovAC)
    (hWil : Imported.WilliamsReversal) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) :
    ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ := by
  intro μ hμp hμ
  obtain ⟨Ω', _, P', hP', Z, hZ⟩ := hBM p hp0 hp1
  obtain ⟨Ω, _, P, hP, Y, hY⟩ := hDoob p hp0 hp1 P' Z hP' hZ
  exact ⟨⟨Ω', _, P', hP', Z, hZ, Ω, _, P, hP, Y, hY, fvr_hac hp0 hp1 hCK hZ hY hμ⟩,
    fvr_hreg hSM hWil hWK hRS hp0 hp1 hμ, fvr_hrev hCK hBM hDoob hp0 hp1 hμ⟩

/-- **Proposition 13** (`prop:blc-near-full`) for the correlated quadrant excursion (duration
two, rescaled to unit time by `fvg_E1`), without the hypotheses `hac`, `hreg`, `hrev`. -/
theorem fv_prop13 (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) (hSupp : Imported.ExcPathSupport)
    (hSM : Imported.ExcStrongMarkovAC) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) (hBM : GMS.FK2.Imported.CorrBMExists)
    (hDoob : Imported.DoobHTransform) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ) :
    ∀ᵐ f ∂μ, ∀ ε > 0,
      (∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictFwd (fvg_E1 f) a b) ∧
      (∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictBwd (fvg_E1 f) a b) := by
  obtain ⟨⟨Ω', _, P', _, Z, hZ, Ω₁, _, P₁, _, Y, hY, hac⟩, hreg, hrev⟩ :=
    fvg_hyp13_holds hCK hBM hDoob hSM hWil hWK hRS hp0 hp1 μ inferInstance hμ
  have hc := fvg_nf_c_pos
  have h02 : ∀ᵐ f ∂μ, fvg_path f 0 = 0 ∧ fvg_path f 2 = 0 := by
    filter_upwards [ae_of_ae_map (fvx_Φ_continuous _ 2).measurable.aemeasurable hμ.1]
      with f hf
    have e := fvx_whiteH_zero (p : ℝ) hp0 hp1
    refine ⟨(fvx_whiteH p hp0 hp1).injective ?_, (fvx_whiteH p hp0 hp1).injective ?_⟩
    · rw [e]; exact hf.1
    · rw [e]; exact hf.2
  have hpath : ∀ᵐ f ∂μ, fvg_E1 f 0 = 0 ∧ fvg_E1 f 1 = 0 ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (fvg_E1 f s).1 ∧ 0 < (fvg_E1 f s).2 := by
    filter_upwards [h02, hSupp p hp0 hp1 μ inferInstance hμ] with f hz hpos
    refine ⟨?_, ?_, fun s hs => ?_⟩
    · rw [fvg_E1_apply, mul_zero, hz.1, smul_zero]
    · rw [fvg_E1_apply, mul_one, hz.2, smul_zero]
    · have := hpos (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [fvg_E1_apply]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨mul_pos hc this.1, mul_pos hc this.2⟩
  exact fvn_blc_near_full hWil CTE Blu hCK hWKP hp0 hp1 hZ hY fvg_nf_measurable_E1
    hpath hreg hac hrev

/-- **Theorem 1.2** (`thm:finite-cones`) without the excursion-existence hypothesis and without
Proposition 13's hypotheses `h13`. -/
theorem fv_thm_finite_cones'' (hSk : Imported.SkorokhodTransfer)
    (hSM : Imported.ExcStrongMarkovAC)
    (hSupp : Imported.ExcPathSupport) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (hBM : GMS.FK2.Imported.CorrBMExists) (hDoob : Imported.DoobHTransform)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h11 : fvf_StmtThm11 p hp0 hp1) (h48 : fvt_Stmt48 p hp0 hp1)
    {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    fvg_Thm12 p hp0 hp1 Q :=
  fv_thm_finite_cones' hSk hSM hSupp hWil CTE Blu hWK hRS hCK hWKP hBM hDoob hp0 hp1 h11 h48
    (fvg_hyp13_holds hCK hBM hDoob hSM hWil hWK hRS hp0 hp1) hQc hQ

end FV
