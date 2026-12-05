import GMSFK2.IIDSum

/-!
# Block sums in the iid model

`law_fsum`: for a finite index set `s`, `∑_{i∈s} ω i` has law `convPow ν |s|`.
`split_le`: for disjoint `s, t`,
`P(∑_{s∪t} = z, ∑_s ∈ A) ≤ P(∑_s ∈ A) · sup_w convPow ν |t| w`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

/-- Block sums. -/
def Fsum (s : Finset ℕ) (ω : ℕ → ℕ × ℤ) : ℕ × ℤ := ∑ i ∈ s, ω i

lemma measurable_Fsum (s : Finset ℕ) : Measurable (Fsum s) := by
  unfold Fsum
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

lemma Ssum_eq_Fsum (m : ℕ) : Ssum m = Fsum (range m) := rfl

variable {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1)
include hν

lemma iIndep_coords : iIndepFun (fun i (ω : ℕ → ℕ × ℤ) => ω i) (iidP ν) := by
  haveI := isProb_pmfMeasure hν
  exact iIndepFun_infinitePi (P := fun _ : ℕ => pmfMeasure ν) (X := fun _ => id)
    fun _ => measurable_id

/-- Sums over disjoint blocks are independent. -/
lemma indep_Fsum {s t : Finset ℕ} (hst : Disjoint s t) :
    IndepFun (Fsum s) (Fsum t) (iidP ν) := by
  have h := (iIndep_coords hν).indepFun_finset s t hst fun i => measurable_pi_apply i
  have h1 : Measurable fun u : s → ℕ × ℤ => ∑ i : s, u i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have h2 : Measurable fun u : t → ℕ × ℤ => ∑ i : t, u i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have := h.comp h1 h2
  convert this using 1
  · funext ω; simp only [Function.comp, Fsum]
    exact (Finset.sum_coe_sort s (fun i => ω i)).symm
  · funext ω; simp only [Function.comp, Fsum]
    exact (Finset.sum_coe_sort t (fun i => ω i)).symm

/-- **Law of block sums.** -/
theorem law_Fsum (s : Finset ℕ) (z : ℕ × ℤ) :
    iidP ν {ω | Fsum s ω = z} = convPow ν s.card z := by
  haveI := isProb_iidP hν
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [Fsum, sum_empty, Finset.card_empty, convPow]
    by_cases hz : z = (0, 0)
    · subst hz
      rw [if_pos rfl, show {ω : ℕ → ℕ × ℤ | (0 : ℕ × ℤ) = (0, 0)} = univ from
        Set.eq_univ_of_forall fun _ => rfl, measure_univ]
    · rw [if_neg hz]
      have : {ω : ℕ → ℕ × ℤ | (0 : ℕ × ℤ) = z} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hz (h.symm.trans rfl)
      rw [this, measure_empty]
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha]
    have hind : IndepFun (Fsum s) (fun ω => ω a) (iidP ν) := by
      have := indep_Fsum hν (s := s) (t := {a}) (by simpa using ha)
      convert this using 1
      funext ω; simp [Fsum]
    have hset : {ω | Fsum (insert a s) ω = z} = ⋃ j ∈ range (z.1 + 1), ⋃ l' : ℤ,
        ({ω | Fsum s ω = (j, l')} ∩ {ω | ω a = (z.1 - j, z.2 - l')}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
        exists_prop]
      rw [show Fsum (insert a s) ω = Fsum s ω + ω a by
        simp only [Fsum]; rw [Finset.sum_insert ha, add_comm]]
      constructor
      · intro h
        refine ⟨(Fsum s ω).1, ?_, (Fsum s ω).2, rfl, ?_⟩
        · have := congrArg Prod.fst h; simp at this; omega
        · ext
          · have := congrArg Prod.fst h; simp at this ⊢; omega
          · have := congrArg Prod.snd h; simp at this ⊢; omega
      · rintro ⟨j, hj, l', h1, h2⟩
        rw [h1, h2]
        ext
        · simp; omega
        · simp
    rw [hset, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [measure_iUnion]
      · refine tsum_congr fun l' => ?_
        rw [show {ω | Fsum s ω = (j, l')} ∩ {ω : ℕ → ℕ × ℤ | ω a = (z.1 - j, z.2 - l')} =
          Fsum s ⁻¹' {(j, l')} ∩ (fun ω : ℕ → ℕ × ℤ => ω a) ⁻¹' {(z.1 - j, z.2 - l')} from rfl,
          hind.measure_inter_preimage_eq_mul {(j, l')} {(z.1 - j, z.2 - l')}
          (measurableSet_singleton _) (measurableSet_singleton _)]
        have h1 : Fsum s ⁻¹' {(j, l')} = {ω | Fsum s ω = (j, l')} := rfl
        have h2 : (fun ω : ℕ → ℕ × ℤ => ω a) ⁻¹' {(z.1 - j, z.2 - l')} =
            {ω | ω a ∈ ({(z.1 - j, z.2 - l')} : Set (ℕ × ℤ))} := rfl
        rw [h1, h2, ih, iidP_coord hν, pmfMeasure_singleton]
      · intro x y hxy
        refine Set.disjoint_left.2 fun ω hx hy => hxy ?_
        have := hx.1.symm.trans hy.1
        simpa using congrArg Prod.snd this
      · exact fun l' => ((measurable_Fsum s) (measurableSet_singleton _)).inter
          ((measurable_pi_apply a) (measurableSet_singleton _))
    · intro x _ y _ hxy
      refine Set.disjoint_left.2 fun ω hx hy => hxy ?_
      simp only [Set.mem_iUnion] at hx hy
      obtain ⟨_, hx⟩ := hx; obtain ⟨_, hy⟩ := hy
      have := hx.1.symm.trans hy.1
      simpa using congrArg Prod.fst this
    · exact fun j _ => MeasurableSet.iUnion fun l' =>
        ((measurable_Fsum s) (measurableSet_singleton _)).inter
          ((measurable_pi_apply a) (measurableSet_singleton _))

/-- Block sums have the same law as partial sums of the same length. -/
lemma iidP_Fsum_mem (s : Finset ℕ) (A : Set (ℕ × ℤ)) :
    iidP ν {ω | Fsum s ω ∈ A} = iidP ν {ω | Ssum s.card ω ∈ A} := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have e1 : iidP ν {ω | Fsum s ω ∈ A} = ∑' z, A.indicator (fun z => iidP ν {ω | Fsum s ω = z}) z := by
    have := Measure.tsum_indicator_apply_singleton ((iidP ν).map (Fsum s)) A hA
    rw [Measure.map_apply (measurable_Fsum s) hA] at this
    rw [show {ω | Fsum s ω ∈ A} = Fsum s ⁻¹' A from rfl, ← this]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        Measure.map_apply (measurable_Fsum s) (measurableSet_singleton z)]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  rw [e1, iidP_Ssum_mem hν]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ A
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, law_Fsum hν]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

/-- **Splitting bound.** -/
theorem split_le {s t : Finset ℕ} (hst : Disjoint s t) (A : Set (ℕ × ℤ)) (z : ℕ × ℤ)
    (B : ℝ≥0∞) (hB : ∀ w, convPow ν t.card w ≤ B) :
    iidP ν {ω | Fsum s ω + Fsum t ω = z ∧ Fsum s ω ∈ A} ≤ iidP ν {ω | Fsum s ω ∈ A} * B := by
  haveI := isProb_iidP hν
  have hind := indep_Fsum hν hst
  have hsub : {ω | Fsum s ω + Fsum t ω = z ∧ Fsum s ω ∈ A} ⊆
      ⋃ w : ℕ × ℤ, ({ω | Fsum s ω ∈ A ∩ {w}} ∩ {ω | Fsum t ω ∈ ({(z.1 - w.1, z.2 - w.2)} : Set (ℕ × ℤ))}) := by
    intro ω ⟨h1, h2⟩
    refine Set.mem_iUnion.2 ⟨Fsum s ω, ⟨h2, rfl⟩, ?_⟩
    show Fsum t ω = (z.1 - (Fsum s ω).1, z.2 - (Fsum s ω).2)
    rw [← h1]; ext <;> simp
  calc iidP ν {ω | Fsum s ω + Fsum t ω = z ∧ Fsum s ω ∈ A}
      ≤ ∑' w : ℕ × ℤ, iidP ν ({ω | Fsum s ω ∈ A ∩ {w}} ∩
          {ω | Fsum t ω ∈ ({(z.1 - w.1, z.2 - w.2)} : Set (ℕ × ℤ))}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' w : ℕ × ℤ, iidP ν {ω | Fsum s ω ∈ A ∩ {w}} *
          iidP ν {ω | Fsum t ω ∈ ({(z.1 - w.1, z.2 - w.2)} : Set (ℕ × ℤ))} := by
        refine tsum_congr fun w => ?_
        exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
          (measurableSet_singleton _)
    _ ≤ ∑' w : ℕ × ℤ, iidP ν {ω | Fsum s ω ∈ A ∩ {w}} * B := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        gcongr
        have : {ω | Fsum t ω ∈ ({(z.1 - w.1, z.2 - w.2)} : Set (ℕ × ℤ))} =
            {ω | Fsum t ω = (z.1 - w.1, z.2 - w.2)} := rfl
        rw [this, law_Fsum hν]; exact hB _
    _ = iidP ν {ω | Fsum s ω ∈ A} * B := by
        rw [ENNReal.tsum_mul_right]
        congr 1
        have hA : MeasurableSet A := (Set.to_countable A).measurableSet
        rw [show {ω | Fsum s ω ∈ A} = Fsum s ⁻¹' A from rfl,
          ← Measure.map_apply (measurable_Fsum s) hA,
          ← Measure.tsum_indicator_apply_singleton ((iidP ν).map (Fsum s)) A hA]
        refine tsum_congr fun w => ?_
        by_cases hw : w ∈ A
        · rw [Set.indicator_of_mem hw, Measure.map_apply (measurable_Fsum s)
            (measurableSet_singleton w), Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hw)]
          rfl
        · rw [Set.indicator_of_notMem hw]
          have : A ∩ {w} = ∅ := Set.inter_singleton_eq_empty.2 hw
          simp [this]

end FK2
end GMS
