import FV.TransferDefs
import FV.TransferTools
import FV.TransferMeas
import FV.TransferEnd

/-!
# FV §12–§13 (results 46, 47, 48; eq. `fv-end-errors`): top file

Statements: `FV/TransferDefs.lean` (`fvt_Stmt46`, `fvt_Stmt47`, `fvt_Stmt48`, `fvt_StmtEndErr`).

Proved (no premises):
* `fvt_result47 : fvt_Stmt47` — **Lemma `ed-mark-transfer`** (result 47).
* `fvt_endErr : ξ < 1 → fvt_StmtEndErr p ξ` — **eq. `fv-end-errors`** (from Sheffield's
  `wordlength` concentration and translation invariance).
* `fvt_ac_close` — the closing (diagonal / limit) argument of **Prop. `ed-full-ac`** (result 46),
  in abstract form; `fvt_sub_limit`, `fvt_le_of_lintegral_le`, `fvt_le_of_tendsto`,
  `fvt_tight_of_tendsto`, `fvt_stop*`.

OPEN: the concrete Prop. 46 (`fvt_Stmt46`) — its per-`δ` domination step (34b + GMSI Thm 5.1 +
eq. `ed-meander-comparison`, which needs eq. `ed-density`, i.e. the excursion's entrance density
against the meander law, not available since the excursion is not constructed) is not
formalized; and Prop. 48 (`fvt_Stmt48`) — mixture decomposition via results 38/45, path
tightness from result 37 (Arzelà–Ascoli), the coupling eq. `fv-path-coupling`, and the mark
transfer (GMSI Cor 6.8) are not formalized. Remark U5 not formalized.
-/

namespace FV

/-- Result 48's polynomial input (eq. `fv-end-errors`), re-exported. -/
theorem fvt_end_errors (p : unitInterval) {ξ : ℝ} (hξ1 : ξ < 1) : fvt_StmtEndErr p ξ :=
  fvt_endErr p ξ hξ1

end FV
