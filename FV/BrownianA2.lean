import FV.BrownianDip
import FV.BrownianRecords
import FV.BrownianIdentWeak

/-! # FV results 2–4 (fdd level), 7–10: top file

Composes Lemma 10 (`fva2r_records`) with the derived first-passage dip
(`fva2d_firstPassageDip`, from `Imported.WilliamsReversal`), removing the `hDip` hypothesis. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-- FV Lemma 10 (`lem:blc-records`), with the dip hypothesis discharged. -/
theorem fva_records (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ t ∈ Ioo 0 ε,
      (∀ s ∈ Ico 0 t, (Z ω t).1 < (Z ω s).1 ∧ (Z ω t).2 < (Z ω s).2) ∧
        (Z ω t).1 < 0 ∧ (Z ω t).2 < 0 :=
  fva2r_records (fva2d_firstPassageDip hWil) CTE Blu hp0 hp1 hZ

end FV
