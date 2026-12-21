import FV.Open52B2

/-!
# FV §14–15 (`fvqb_CAT`), part 3: measure-theoretic tools on the word space

* `fvqb_meas_dep`: functions depending on finitely many coordinates are measurable.
* `fvqb_cond_integral`: conditioning on the cylinder `{X_{-|x|} ⋯ X_{-1} = x}` is the same as
  prefixing `x` to an independent fresh word (`fvqb_cat`); `fvqb_cond_null` for null sets.
* `fvqb_tower`: the tower property for a countably-valued `π` (discrete conditional
  expectation of an indicator).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-! ## Measurability -/

lemma fvqb_meas_dep {β : Type*} [MeasurableSpace β] (T : Finset ℤ) (f : Seq → β)
    (hf : ∀ X X' : Seq, (∀ i ∈ T, X i = X' i) → f X = f X') : Measurable f := by
  have e : f = (f ∘ Sheffield.Proved.IS.extT T) ∘ Sheffield.Proved.IS.proj T := by
    funext X
    exact hf _ _ fun i hi => (Sheffield.Proved.IS.proj_extT T X i hi).symm
  rw [e]
  exact (measurable_of_countable _).comp (Sheffield.Proved.IS.measurable_proj T)

/-! ## Conditioning on a prefix -/

/-- Replace the coordinates in `[-|x|, -1]` by `x`. -/
def fvqb_Gam (x : List Sym) (X : Seq) : Seq := fun i =>
  if -(x.length : ℤ) ≤ i ∧ i ≤ -1 then x.getD (i + x.length).toNat .flex else X i

lemma fvqb_cat_eq (x : List Sym) (X' : Seq) :
    fvqb_cat x X' = fvqb_Gam x (Sheffield.Proved.IS.shiftBy (x.length : ℤ) X') := by
  funext i
  simp only [fvqb_cat, fvqb_Gam, Sheffield.Proved.IS.shiftBy]

lemma fvqb_cyl_coord {x : List Sym} {X : Seq} (hX : X ∈ fvf_cyl x.length x) {i : ℤ}
    (h1 : -(x.length : ℤ) ≤ i) (h2 : i ≤ -1) : X i = x.getD (i + x.length).toNat .flex := by
  simp only [fvf_cyl, Set.mem_ofPred_eq] at hX
  have hlt : (i + x.length).toNat < x.length := by omega
  have e := congrArg (fun l : List Sym => l[(i + x.length).toNat]?) hX
  simp only [Sheffield.Proved.IS.segment_eq_range] at e
  rw [show (-1 - -(x.length : ℤ) + 1).toNat = x.length by omega] at e
  simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some] at e
  rw [show -(x.length : ℤ) + ((i + x.length).toNat : ℤ) = i by omega] at e
  rw [List.getElem?_eq_getElem hlt] at e
  simp only [Option.some.injEq] at e
  rw [e, List.getD_eq_getElem _ _ hlt]

lemma fvqb_Gam_cyl {x : List Sym} {X : Seq} (hX : X ∈ fvf_cyl x.length x) : fvqb_Gam x X = X := by
  funext i
  simp only [fvqb_Gam]
  split_ifs with h
  · exact (fvqb_cyl_coord hX h.1 h.2).symm
  · rfl

/-- The σ-algebra of the coordinates in `S`. -/
def fvqb_sig (S : Set ℤ) : MeasurableSpace Seq :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun X : Seq => X i) inferInstance

lemma fvqb_indep_sig (p : unitInterval) {S T : Set ℤ} (hST : Disjoint S T) :
    Indep (fvqb_sig S) (fvqb_sig T) (mu p) := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  exact indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi.iIndep hST

lemma fvqb_coord_meas {S : Set ℤ} {i : ℤ} (hi : i ∈ S) :
    Measurable[fvqb_sig S] (fun X : Seq => X i) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun j (_ : j ∈ S) => MeasurableSpace.comap (fun X : Seq => X j)
    inferInstance) i hi

/-- The prefix window `[-|x|, -1]`. -/
def fvqb_win (x : List Sym) : Set ℤ := {i | -(x.length : ℤ) ≤ i ∧ i ≤ -1}

lemma fvqb_Gam_meas (x : List Sym) : Measurable[fvqb_sig (fvqb_win x)ᶜ] (fvqb_Gam x) := by
  refine @measurable_pi_lambda _ _ _ (fvqb_sig (fvqb_win x)ᶜ) _ _ (fun i => ?_)
  simp only [fvqb_Gam]
  split_ifs with h
  · exact measurable_const
  · exact fvqb_coord_meas (by simpa [fvqb_win] using h)

lemma fvqb_cyl_meas (x : List Sym) : MeasurableSet[fvqb_sig (fvqb_win x)] (fvf_cyl x.length x) := by
  have e : fvf_cyl x.length x = ⋂ q : Fin x.length,
      {X : Seq | X (-(x.length : ℤ) + q) = x.getD q .flex} := by
    ext X
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hX q
      rw [fvqb_cyl_coord hX (by omega) (by omega)]
      congr 1; omega
    · intro h
      simp only [fvf_cyl, Set.mem_ofPred_eq]
      rw [Sheffield.Proved.IS.segment_eq_range,
        show (-1 - -(x.length : ℤ) + 1).toNat = x.length by omega]
      apply List.ext_getElem (by simp)
      intro q h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [h ⟨q, h2⟩]
      simp [List.getElem?_eq_getElem h2]
  rw [e]
  refine @MeasurableSet.iInter _ _ (fvqb_sig (fvqb_win x)) _ _ (fun q => ?_)
  exact (fvqb_coord_meas (S := fvqb_win x) (i := -(x.length : ℤ) + q)
    ⟨by omega, by omega⟩) (measurableSet_singleton _)

lemma fvqb_cyl_measurableSet (x : List Sym) : MeasurableSet (fvf_cyl x.length x) := by
  have hle : fvqb_sig (fvqb_win x) ≤ (inferInstance : MeasurableSpace Seq) :=
    iSup₂_le fun i _ => (measurable_pi_apply i).comap_le
  exact hle _ (fvqb_cyl_meas x)

/-- **Conditioning on a prefix**: `E[G(x · X')] = E[G ; cyl] / P(cyl)`. -/
theorem fvqb_cond_integral (p : unitInterval) (x : List Sym) (G : Seq → ℝ) (hGm : Measurable G)
    {C : ℝ} (hGb : ∀ X, |G X| ≤ C) :
    (∫ X', G (fvqb_cat x X') ∂(mu p)) * (mu p (fvf_cyl x.length x)).toReal =
      ∫ X in fvf_cyl x.length x, G X ∂(mu p) := by
  have hS : Disjoint (fvqb_win x) (fvqb_win x)ᶜ := disjoint_compl_right
  have hind := fvqb_indep_sig p hS
  set f : Seq → ℝ := (fvf_cyl x.length x).indicator 1
  set g : Seq → ℝ := fun X => G (fvqb_Gam x X)
  have hfm : Measurable[fvqb_sig (fvqb_win x)] f := by
    exact @Measurable.indicator Seq ℝ _ (fun _ => (1 : ℝ)) (fvqb_sig (fvqb_win x)) _ _
      (@measurable_const ℝ Seq _ (fvqb_sig (fvqb_win x)) (1 : ℝ)) (fvqb_cyl_meas x)
  have hgm : Measurable[fvqb_sig (fvqb_win x)ᶜ] g := hGm.comp (fvqb_Gam_meas x)
  have hle1 : fvqb_sig (fvqb_win x) ≤ (inferInstance : MeasurableSpace Seq) :=
    iSup₂_le fun i _ => (measurable_pi_apply i).comap_le
  have hle2 : fvqb_sig (fvqb_win x)ᶜ ≤ (inferInstance : MeasurableSpace Seq) :=
    iSup₂_le fun i _ => (measurable_pi_apply i).comap_le
  have hfg : IndepFun f g (mu p) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hfm.comap_le)
      hgm.comap_le
  have hmul := hfg.integral_mul_eq_mul_integral
    (hfm.mono hle1 le_rfl).aestronglyMeasurable (hgm.mono hle2 le_rfl).aestronglyMeasurable
  have hshift : ∫ X', G (fvqb_cat x X') ∂(mu p) = ∫ X, g X ∂(mu p) := by
    simp only [fvqb_cat_eq, g]
    have hmp := Sheffield.Proved.IS.mp_shiftBy p (x.length : ℤ)
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable (hgm.mono hle2 le_rfl).aestronglyMeasurable]
  rw [hshift]
  have hf_int : ∫ X, f X ∂(mu p) = (mu p (fvf_cyl x.length x)).toReal := by
    simp only [f]
    rw [integral_indicator_one (fvqb_cyl_measurableSet x), measureReal_def]
  have hset : ∫ X in fvf_cyl x.length x, G X ∂(mu p) = ∫ X, (f * g) X ∂(mu p) := by
    rw [← integral_indicator (fvqb_cyl_measurableSet x)]
    congr 1
    funext X
    simp only [f, g, Pi.mul_apply, Set.indicator]
    split_ifs with h
    · rw [fvqb_Gam_cyl h]; simp
    · simp
  rw [hset, hmul, hf_int, mul_comm]

/-- Null sets transfer from `μ` to the law of the prefixed fresh word. -/
theorem fvqb_cond_null (p : unitInterval) (x : List Sym) {S : Set Seq} (hS : MeasurableSet S)
    (h0 : mu p S = 0) (hc : mu p (fvf_cyl x.length x) ≠ 0) :
    mu p {X' | fvqb_cat x X' ∈ S} = 0 := by
  have h := fvqb_cond_integral p x (S.indicator 1) (measurable_one.indicator hS)
    (C := 1) (fun X => by simp only [Set.indicator]; split_ifs <;> simp)
  have hlhs : ∫ X', S.indicator 1 (fvqb_cat x X') ∂(mu p) =
      (mu p {X' | fvqb_cat x X' ∈ S}).toReal := by
    have hm : Measurable (fvqb_cat x) := by
      rw [show fvqb_cat x = fun X' => fvqb_cat x X' from rfl]
      simp only [fvqb_cat_eq]
      exact ((fvqb_Gam_meas x).mono (iSup₂_le fun i _ => (measurable_pi_apply i).comap_le)
        le_rfl).comp (Sheffield.Proved.IS.mp_shiftBy p _).measurable
    rw [show (fun X' => S.indicator (1 : Seq → ℝ) (fvqb_cat x X')) =
      (fvqb_cat x ⁻¹' S).indicator (fun _ => (1 : ℝ)) from by
        funext X'; simp [Set.indicator]]
    rw [integral_indicator_const _ (hm hS), measureReal_def, smul_eq_mul, mul_one]
    rfl
  have hrhs : ∫ X in fvf_cyl x.length x, S.indicator (1 : Seq → ℝ) X ∂(mu p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h0)] with X hX
    simp [Set.indicator, hX]
  rw [hlhs, hrhs] at h
  have hc' : (mu p (fvf_cyl x.length x)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hc, measure_ne_top _ _⟩
  have := (mul_eq_zero.1 h).resolve_right hc'
  exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (measure_ne_top _ _)

/-! ## The tower property for a countably-valued map -/

theorem fvqb_tower {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (μ : Measure Seq) [IsFiniteMeasure μ] (π : Seq → β) (hπ : Measurable π) {E A : Set Seq}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (g : β → ℝ) {C : ℝ} (hg : ∀ b, |g b| ≤ C) :
    ∫ X in A ∩ E, g (π X) ∂μ =
      ∫ X in E, g (π X) * ((μ (A ∩ E ∩ π ⁻¹' {π X})).toReal /
        (μ (E ∩ π ⁻¹' {π X})).toReal) ∂μ := by
  set κ : β → ℝ := fun b => (μ (A ∩ E ∩ π ⁻¹' {b})).toReal / (μ (E ∩ π ⁻¹' {b})).toReal
  have hκ0 : ∀ b, 0 ≤ κ b := fun b => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hκ1 : ∀ b, κ b ≤ 1 := by
    intro b
    apply div_le_one_of_le₀ _ ENNReal.toReal_nonneg
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_right))
  have hint : ∀ (ν : Measure β) [IsFiniteMeasure ν] (f : β → ℝ) (D : ℝ), (∀ b, |f b| ≤ D) →
      Integrable f ν := by
    intro ν _ f D hf
    exact Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable D
      (Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hf b)
  have h1 : ∫ X in A ∩ E, g (π X) ∂μ = ∫ b, g b ∂(μ.restrict (A ∩ E)).map π := by
    rw [integral_map hπ.aemeasurable (measurable_of_countable g).aestronglyMeasurable]
  have h2 : ∫ X in E, g (π X) * κ (π X) ∂μ = ∫ b, g b * κ b ∂(μ.restrict E).map π := by
    rw [integral_map hπ.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  show ∫ X in A ∩ E, g (π X) ∂μ = ∫ X in E, g (π X) * κ (π X) ∂μ
  rw [h1, h2, integral_countable (hint _ g C hg),
    integral_countable (hint _ (fun b => g b * κ b) C (fun b => by
      rw [abs_mul, abs_of_nonneg (hκ0 b)]
      exact (mul_le_mul_of_nonneg_left (hκ1 b) (abs_nonneg _)).trans (by rw [mul_one]; exact hg b)))]
  congr 1
  funext b
  simp only [measureReal_def, Measure.map_apply hπ (measurableSet_singleton b),
    Measure.restrict_apply (hπ (measurableSet_singleton b)), smul_eq_mul]
  have e1 : π ⁻¹' {b} ∩ (A ∩ E) = A ∩ E ∩ π ⁻¹' {b} := Set.inter_comm _ _
  have e2 : π ⁻¹' {b} ∩ E = E ∩ π ⁻¹' {b} := Set.inter_comm _ _
  rw [e1, e2]
  simp only [κ]
  by_cases h0 : (μ (E ∩ π ⁻¹' {b})).toReal = 0
  · have : (μ (A ∩ E ∩ π ⁻¹' {b})).toReal = 0 := by
      apply le_antisymm _ ENNReal.toReal_nonneg
      rw [← h0]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_right))
    rw [h0, this]; simp
  · field_simp

/-- The set of `X ∈ E` whose fibre `E ∩ π⁻¹{π X}` is null is null. -/
theorem fvqb_fibre_null {β : Type*} [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] (μ : Measure Seq) (π : Seq → β) (hπ : Measurable π)
    (E : Set Seq) : ∀ᵐ X ∂μ, X ∈ E → μ (E ∩ π ⁻¹' {π X}) ≠ 0 := by
  have : {X | X ∈ E ∧ μ (E ∩ π ⁻¹' {π X}) = 0} ⊆ ⋃ b ∈ {b : β | μ (E ∩ π ⁻¹' {b}) = 0},
      E ∩ π ⁻¹' {b} := by
    rintro X ⟨hX, h0⟩
    exact Set.mem_biUnion (x := π X) h0 ⟨hX, rfl⟩
  have hnull : μ (⋃ b ∈ {b : β | μ (E ∩ π ⁻¹' {b}) = 0}, E ∩ π ⁻¹' {b}) = 0 :=
    (measure_biUnion_null_iff (Set.to_countable _)).2 fun b hb => hb
  rw [ae_iff]
  refine measure_mono_null (fun X hX => ?_) hnull
  simp only [Set.mem_setOf_eq, not_imp, not_not] at hX
  exact this hX

end FV
