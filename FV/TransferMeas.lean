import FV.TransferDefs
import FV.TransferTools

/-!
# FV §12: Lemma `ed-mark-transfer` (result 47)

`fvt_result47 : fvt_Stmt47`, from `fva_bi_domination` (result 5) and `fvt_tight_of_tendsto`.
No premises.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- **Lemma `ed-mark-transfer`** (result 47). -/
theorem fvt_result47 : fvt_Stmt47 := by
  intro S T _ _ _ _ _ _ _ _ μ κ ρ F hF hμ hdom
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (S × T)
  choose C G hG using hdom
  have hμt := fvt_tight_of_tendsto hμ
  have hbd := fva_bi_domination κ fun ε hε =>
    ⟨C ε hε, μ, G ε hε, hμt, fun n => hG ε hε n⟩
  refine ⟨hbd.1, fun φ κl hφ hκ => ?_⟩
  have hA : MeasurableSet {z : S × T | z.2 ≠ F z.1} :=
    (measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)).compl
  have h0 : ((ρ.map fun a => (a, F a) : ProbabilityMeasure (S × T)) : Measure (S × T))
      {z : S × T | z.2 ≠ F z.1} = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (show Measurable fun a : S => (a, F a) from measurable_id.prodMk hF) hA]
    simp
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  have := hbd.2 ε (C ε (by exact_mod_cast hε)) μ (G ε (by exact_mod_cast hε))
    (fun n => hG ε (by exact_mod_cast hε) n) φ κl _ hκ (hμ.comp hφ.tendsto_atTop) _ hA h0
  simpa using this

end FV
