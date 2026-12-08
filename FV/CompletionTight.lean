import FV.CompletionTightA

/-!
# FV result 37: Proposition `lc-conditioned-tightness`

`fve_lc_tightness`: parts (a) (`fve_lc_tightness_a`) and (b) (`fve_lc_tightness_b`), with
results 34a/34b supplied by `fve_lc_endpoint_box_a` / `fve_lc_endpoint_box_b`.
Premises: as for result 34a, plus result 36 (`fve_Stmt36`); the only classical premise is
`FV.Imported.MeanderEndpointDensity` (no new premise for the tightness of the meander law,
proved in `fve_B_osc_small`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- **Proposition `lc-conditioned-tightness`** (result 37, tex l.3758-3804). -/
theorem fve_lc_tightness {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν)
    (h30 : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁) (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁)
    (h32 : fve_Stmt32 p ψ₀ ν ξ ε₀ ε₁) (h33 : fve_Stmt33 p ψ₀ ν ξ ε₀ ε₁)
    (h36 : fve_Stmt36 p ν ξ ε₀ ε₁) (hMED : Imported.MeanderEndpointDensity) :
    fve_Stmt37 p ξ ε₀ ε₁ := by
  intro q hq ε hε
  have h34a := fve_lc_endpoint_box_a hP hpar hψ hPot0 hPot2 hF h30 h31 h32 h33 hMED
  have h34b := fve_lc_endpoint_box_b hP hpar hψ hPot0 hPot2 hF h30 h31
  obtain ⟨η, hη, na, ha⟩ :=
    fve_lc_tightness_a hP hpar hψ hPot0 hPot2 hF h31 h34a h34b h36 hMED q hq ε hε
  obtain ⟨nb, hb⟩ := fve_lc_tightness_b hP hpar hψ hPot0 hPot2 hF h31 hMED q hq ε hε
  exact ⟨η, hη, max na nb, fun n hn l hl =>
    ⟨ha n (le_of_max_le_left hn) l hl, hb n (le_of_max_le_right hn) l hl⟩⟩

end FV
