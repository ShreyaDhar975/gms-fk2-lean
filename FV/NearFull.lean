import FV.NearFullScale
import FV.NearFullGerm
import FV.NearFullSurv
import FV.NearFullProp

/-!
# FV Section 3, results 11–13 (tex l.984–1194)

* `fvn_blc_h_transform` (Lemma 11, `lem:blc-h-transform`): the process `Y` conditioned to stay
  in the quadrant (characterized by `fvn_IsHProc`: continuous paths, Markov property with the
  `𝔥`-transform window laws, transition and entrance densities) exists, is scale invariant and
  has trivial germ σ-field.
* `fvn_blc_entrance_cones` (Lemma 12, `lem:blc-entrance-cones`): a.s., for every `T > 0` there
  are times `a_j ↓ 0` (`a_j > 0`, `a_j → 0`) with `Y(a_j) ≤ Y(s)` for all `s ∈ [a_j, T]`.
* `fvn_blc_near_full` (Proposition 13, `prop:blc-near-full`): a.s. strict forward and backward
  cone intervals `[a,b]` with `0 < a < ε`, `1 - ε < b < 1`, for a unit excursion `Z`
  characterized by its path properties, cone regularity on `(0,1)`, local absolute continuity
  near `0` with respect to `Y`, and reversal invariance.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- Properties of any process satisfying the characterization of Lemma 11. -/
theorem fvn_hproc_props (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → PathL}
    (hY : fvn_IsHProc p P' Z P Y) :
    (∀ H : ℝ, 0 < H → P.map (fun ω => fva2r_sc H (Y ω)) = P.map Y) ∧ fvn_GermTrivial P Y :=
  ⟨fun _ hH => fvn_scaling hp0 hp1 hZ hY hH, fvn_germ_trivial hCK hWKP hp0 hp1 hZ hY⟩

/-- **Lemma 11** (`lem:blc-h-transform`). -/
theorem fvn_blc_h_transform (hDoob : Imported.DoobHTransform) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ Y : Ω → PathL, fvn_IsHProc p P' Z P Y ∧
        (∀ H : ℝ, 0 < H → P.map (fun ω => fva2r_sc H (Y ω)) = P.map Y) ∧ fvn_GermTrivial P Y := by
  obtain ⟨Ω, mΩ, P, hP, Y, hY⟩ := hDoob p hp0 hp1 P' Z inferInstance hZ
  exact ⟨Ω, mΩ, P, hP, Y, hY, fvn_hproc_props hCK hWKP hp0 hp1 hZ hY⟩

/-- **Lemma 12** (`lem:blc-entrance-cones`). -/
theorem fvn_blc_entrance_cones (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → PathL}
    (hY : fvn_IsHProc p P' Z P Y) :
    ∀ᵐ ω ∂P, ∀ T > 0, fvn_ConesTo (Y ω) T := by
  obtain ⟨hsc, hgerm⟩ := fvn_hproc_props hCK hWKP hp0 hp1 hZ hY
  obtain ⟨c, hc0, hc⟩ := fvn_cone_bound hWil CTE Blu hCK hWKP hp0 hp1 hZ hY
  refine fvn_entrance_cones_of hY.meas ?_ hsc hgerm hc0 hc
  filter_upwards [hY.path] with ω hω using ⟨hω.1 0 le_rfl, hω.2⟩

/-- **Proposition 13** (`prop:blc-near-full`). -/
theorem fvn_blc_near_full (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Y : Ω₁ → PathL} (hY : fvn_IsHProc p P' Z P₁ Y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → PathL} (hE : Measurable E)
    (hpath : ∀ᵐ ω ∂P, E ω 0 = 0 ∧ E ω 1 = 0 ∧ ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (E ω s).1 ∧ 0 < (E ω s).2)
    (hreg : ∀ᵐ ω ∂P, fvn_ConeReg01 (E ω))
    (hac : P.map (fun ω => fvn_stop (1 / 2) (E ω)) ≪ P₁.map (fun ω => fvn_stop (1 / 2) (Y ω)))
    (hrev : P.map (fun ω => fvn_rev (E ω)) = P.map E) :
    ∀ᵐ ω ∂P, ∀ ε > 0,
      (∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictFwd (E ω) a b) ∧
      (∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictBwd (E ω) a b) := by
  have hYc := fvn_blc_entrance_cones hWil CTE Blu hCK hWKP hp0 hp1 hZ hY
  refine fvn_nearFull_of hE hpath hreg hY.meas ?_ hac hrev
  filter_upwards [hYc] with ω hω using hω _ (by norm_num)

end FV

