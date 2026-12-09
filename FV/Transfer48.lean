import FV.Transfer48Couple
import FV.Completion
import FV.LargeBlock

/-!
# FV result 48 (Prop. `fv-transfer`, l.4675-4808): item (1), tightness — top file

PROVED: the laws of `W_n` under `ℚ_n` are tight (`fvt_result48_tight`), from
* result 37 (`fve_Stmt37`, turned into block-path modulus control by `fvu_blockOsc_of_37`),
* result 38 (`fvu_Hyp38` = the conclusion of `fvl_large_block'`),
* a polynomial lower bound on `P(E_n)` (GSII Thm 1.9),
via the mixture decomposition (`fvu_mixture`, Lemma `er-selected`), the path coupling
eq. `fv-path-coupling` (`fvu_coupling`, using eq. `fv-end-errors`) and Arzelà–Ascoli
(`fvu_tight_of_osc`). `fvt_result48_tight'` discharges the three inputs from the library's
premises (`fve_result37`, `fvl_large_block'`, `GMS.FK2.thm_empty_prob`).

OPEN: items (2) (absolute continuity of the limits) and (3) (marks) of `fvt_Stmt48`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- **Result 48, item (1)** (tightness of `W_n` under `ℚ_n`). -/
theorem fvt_result48_tight (p : unitInterval) {ν ξ : ℝ} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hν1 : 1 - GMS.coneMu p < ν) (hν2 : ν < 1 / 2) (hνξ : 2 * ν < ξ)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (h37 : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fve_Stmt37 p ξ ε₀ ε₁)
    (h38 : fvu_Hyp38 p ξ)
    (hEn : ∃ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (n : ℝ) ^ (-B) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal) :
    fvt_TightAlong (fvt_Q p) fvt_W := by
  have hB : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvu_BlockOsc p ξ ε₀ ε₁ := fun ε₀ ε₁ h0 h1 =>
    fvu_blockOsc_of_37 (ν := ν) ⟨hp0, hp1, hν1, hν2, hνξ, hξ1, h0, h1⟩ (h37 ε₀ ε₁ h0 h1)
  exact fvu_tight p hξ0 hξ1 h38 hB
    (fun a ε a' _ hε ha' => fvu_coupling p hξ0 hξ1 hEn hB a ε a' hε ha')

/-- Result 48, item (1), with the inputs discharged from the library's premises. Result 38
remains conditional on `fvl_l_Centered p` (Lemma 39's centered estimate, see
`FV/LargeBlock.lean`). -/
theorem fvt_result48_tight' (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity)
    (hR : Imported.SheffieldReroot) (RT : GMS.Imported.RenewalTauberian)
    (NotMin : GMS.Imported.BMNotAtMin) (hM : GMS.FK2.Imported.ZMarkovHeatKernel)
    (p : unitInterval) {ν ξ : ℝ} {ψ₀ : ℝ → ℝ} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hν1 : 1 - GMS.coneMu p < ν) (hν2 : ν < 1 / 2) (hνξ : 2 * ν < ξ) (hξ0 : 0 < ξ)
    (hξ1 : ξ < 1) (hψ : fve_Psi0 p ψ₀) (hC : fvl_l_Centered p) :
    fvt_TightAlong (fvt_Q p) fvt_W := by
  refine fvt_result48_tight p hp0 hp1 hν1 hν2 hνξ hξ0 hξ1
    (fun ε₀ ε₁ h0 h1 => fve_result37 hP hMED ⟨hp0, hp1, hν1, hν2, hνξ, hξ1, h0, h1⟩ hψ)
    (fvl_large_block' hR hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2 hP.Sup hP.MU hP.MC
      hP.ML RT NotMin hM p hp0 hp1 hC hξ0 hξ1) ?_
  obtain ⟨N, hN⟩ := GMS.FK2.thm_empty_prob hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2
    hP.Sup hP.MU hP.MC hP.ML RT NotMin hM p hp0 hp1 1 one_pos
  refine ⟨2 + 2 * GMS.coneMu p, N, fun n hn => ?_⟩
  rw [show -(2 + 2 * GMS.coneMu p) = -1 - 2 * GMS.coneMu p - 1 by ring]
  exact (hN n hn).1

end FV
