import FV.BulkMain
import FV.BulkShield
import FV.BulkWeight

/-!
# FV §14–15 (top file): bulk resampling and Theorem 1.1 (`thm:finite-path`)

* U6 definitions and **Lemma 49** (`lem:bulk-shield`): `fvf_bulk_shield`, `fvf_bulk_shield_event`,
  `fvf_A_rho_N`, `fvf_bulk_shield_rhoN` (`FV/BulkShield*.lean`).
* eq. `bulk-local-weight` (Lemma 49 + result 15): `fvf_bulk_local_weight` (`FV/BulkWeight*.lean`;
  explicit regularity hypothesis `hgcont` on the marked kernel `fvb_gcut`);
  eq. `bulk-fresh-F`: `fvf_bulk_fresh_F`.
* **Theorem 1.1**: `fv_thm_finite_path` (statement `fvf_StmtThm11`, `FV/BulkDefs.lean`), from
  Proposition 48 (`fvt_Stmt48`), existence of the duration-one excursion law, and the bulk
  integrated bridge estimate `fvf_Core52` (OPEN: Lemma 50, U7 convergence, U8, and the
  exterior-conditioning argument of §15 are not formalized), see `FV/BulkMain.lean`.
-/

namespace FV

/-- **Theorem 1.1 (`thm:finite-path`).** Under `ℚₙ = P(· | X(1,2n) = ∅)`, `Zⁿ|_{[0,2]}`
converges in law (uniform topology) to the correlated quadrant excursion of duration `2`.
Hypotheses: Lemma 4's premise `WedgeKernelCK`; result 48 (`fvt_Stmt48`); existence of the
duration-one excursion law (paper l.546–561, not constructed in the library); the bulk
integrated bridge estimate `fvf_Core52` (paper §14–15, open). -/
theorem fv_thm_finite_path (hCK : Imported.WedgeKernelCK) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (h48 : fvt_Stmt48 p hp0 hp1)
    (hE : ∃ E : MeasureTheory.Measure (fvx_E 1), MeasureTheory.IsProbabilityMeasure E ∧
      fvt_IsE p hp0 hp1 E)
    (hcore : fvf_Core52 p hp0 hp1) : fvf_StmtThm11 p hp0 hp1 :=
  fv_thm_finite_path_of_core hCK p hp0 hp1 h48 hE hcore

end FV

