import FV.Open52D3
import FV.Open52D6

/-!
# FV §14–15 (`fvf_Core52`): sub-task D — regularity and positivity of the cutoff kernel,
positivity of the limiting completion mass, and the Brownian null-set facts

Main results (no `sorry`):
* `fvqd_gcont : Imported.Blumenthal01Fin4 → … → fvq_HypGcont p P₂ W` (`FV/Open52D1.lean`);
* `fvqd_pos : GMS.Imported.BMSupport → Imported.Blumenthal01Fin4 → … → IsCorrBM P' p Z → …
  → fvq_StmtPos p P' Z P₂ W` (`FV/Open52D4.lean`–`FV/Open52D6.lean`);
* `fvqd_nullMin p`, `fvqd_nullCross p`, `fvqd_nullLocMin p` (no premises, every `p`;
  `FV/Open52D2.lean`) and `fvqd_nullHitVal` (`0 < p < 1/2`, no premises; `FV/Open52D3.lean`).
-/
