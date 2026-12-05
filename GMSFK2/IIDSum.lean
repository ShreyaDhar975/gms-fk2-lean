import GMSFK2.JTime

/-!
# An iid model for convolution powers

For a mass function `ν` on `ℕ × ℤ` with total mass `1`, `pmfMeasure ν` is the corresponding
probability measure, `iidP ν` the law of an iid sequence with that marginal, and
`Ssum m ω = ∑_{i<m} ω i`. Then `P(Ssum m = z) = convPow ν m z` (`law_Ssum`). This turns
statements about `(J_m^H, L_m^H)` (whose law is `convPow (nuJL p) m`) into statements about iid
sums, where Mathlib's moment and independence tools apply.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

/-- The measure with mass function `ν`. -/
def pmfMeasure (ν : ℕ × ℤ → ℝ≥0∞) : Measure (ℕ × ℤ) :=
  Measure.sum fun z => ν z • Measure.dirac z

lemma pmfMeasure_apply (ν : ℕ × ℤ → ℝ≥0∞) (S : Set (ℕ × ℤ)) :
    pmfMeasure ν S = ∑' z, S.indicator ν z := by
  rw [pmfMeasure, Measure.sum_apply _ (Set.to_countable S).measurableSet]
  refine tsum_congr fun z => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.to_countable S).measurableSet, smul_eq_mul]
  by_cases hz : z ∈ S <;> simp [hz]

lemma pmfMeasure_singleton (ν : ℕ × ℤ → ℝ≥0∞) (z : ℕ × ℤ) : pmfMeasure ν {z} = ν z := by
  rw [pmfMeasure_apply]
  rw [tsum_eq_single z (fun b hb => by simp [hb])]
  simp

lemma isProb_pmfMeasure {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1) :
    IsProbabilityMeasure (pmfMeasure ν) :=
  ⟨by rw [pmfMeasure_apply]; simpa using hν⟩

/-- The iid model. -/
def iidP (ν : ℕ × ℤ → ℝ≥0∞) : Measure (ℕ → ℕ × ℤ) :=
  Measure.infinitePi fun _ : ℕ => pmfMeasure ν

/-- Partial sums. -/
def Ssum (m : ℕ) (ω : ℕ → ℕ × ℤ) : ℕ × ℤ := ∑ i ∈ range m, ω i

lemma measurable_Ssum (m : ℕ) : Measurable (Ssum m) := by
  unfold Ssum
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

variable {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1)
include hν

lemma isProb_iidP : IsProbabilityMeasure (iidP ν) := by
  haveI := isProb_pmfMeasure hν
  unfold iidP; infer_instance

lemma iidP_coord (i : ℕ) (S : Set (ℕ × ℤ)) :
    iidP ν {ω | ω i ∈ S} = pmfMeasure ν S := by
  haveI := isProb_pmfMeasure hν
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => pmfMeasure ν) i)
  exact this.measure_preimage (Set.to_countable S).measurableSet.nullMeasurableSet

lemma indep_Ssum (m : ℕ) : IndepFun (Ssum m) (fun ω => ω m) (iidP ν) := by
  haveI := isProb_pmfMeasure hν
  have hI : iIndepFun (fun i (ω : ℕ → ℕ × ℤ) => ω i) (iidP ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => pmfMeasure ν) (X := fun _ => id) fun _ => measurable_id
  have h := hI.indepFun_finset (range m) {m} (by simp) fun i => measurable_pi_apply i
  have h1 : Measurable fun t : (range m) → ℕ × ℤ => ∑ i : (range m), t i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have h2 : Measurable fun t : ({m} : Finset ℕ) → ℕ × ℤ => t ⟨m, by simp⟩ := measurable_pi_apply _
  have := h.comp h1 h2
  convert this using 1
  · funext ω
    simp only [Function.comp, Ssum]
    exact (Finset.sum_coe_sort (range m) (fun i => ω i)).symm
  · rfl

/-- **The law of the partial sums is the convolution power.** -/
theorem law_Ssum (m : ℕ) (z : ℕ × ℤ) : iidP ν {ω | Ssum m ω = z} = convPow ν m z := by
  haveI := isProb_iidP hν
  induction m generalizing z with
  | zero =>
    simp only [Ssum, range_zero, sum_empty, convPow]
    by_cases hz : z = (0, 0)
    · subst hz
      rw [if_pos rfl, show {ω : ℕ → ℕ × ℤ | (0 : ℕ × ℤ) = (0, 0)} = univ from
        Set.eq_univ_of_forall fun _ => rfl, measure_univ]
    · rw [if_neg hz]
      have : {ω : ℕ → ℕ × ℤ | (0 : ℕ × ℤ) = z} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hz (h.symm.trans rfl)
      rw [this, measure_empty]
  | succ m ih =>
    have hset : {ω | Ssum (m + 1) ω = z} = ⋃ j ∈ range (z.1 + 1), ⋃ l' : ℤ,
        ({ω | Ssum m ω = (j, l')} ∩ {ω | ω m = (z.1 - j, z.2 - l')}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
        exists_prop]
      rw [show Ssum (m + 1) ω = Ssum m ω + ω m from Finset.sum_range_succ _ _]
      constructor
      · intro h
        refine ⟨(Ssum m ω).1, ?_, (Ssum m ω).2, rfl, ?_⟩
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
        rw [show {ω | Ssum m ω = (j, l')} ∩ {ω : ℕ → ℕ × ℤ | ω m = (z.1 - j, z.2 - l')} =
          Ssum m ⁻¹' {(j, l')} ∩ (fun ω : ℕ → ℕ × ℤ => ω m) ⁻¹' {(z.1 - j, z.2 - l')} from rfl,
          (indep_Ssum hν m).measure_inter_preimage_eq_mul {(j, l')} {(z.1 - j, z.2 - l')}
          (measurableSet_singleton _) (measurableSet_singleton _)]
        have h1 : Ssum m ⁻¹' {(j, l')} = {ω | Ssum m ω = (j, l')} := rfl
        have h2 : (fun ω : ℕ → ℕ × ℤ => ω m) ⁻¹' {(z.1 - j, z.2 - l')} =
            {ω | ω m ∈ ({(z.1 - j, z.2 - l')} : Set (ℕ × ℤ))} := rfl
        rw [h1, h2, ih, iidP_coord hν, pmfMeasure_singleton]
      · intro a b hab
        refine Set.disjoint_left.2 fun ω ha hb => hab ?_
        have := ha.1.symm.trans hb.1
        simpa using congrArg Prod.snd this
      · exact fun l' => ((measurable_Ssum m) (measurableSet_singleton _)).inter
          ((measurable_pi_apply m) (measurableSet_singleton _))
    · intro a _ b _ hab
      refine Set.disjoint_left.2 fun ω ha hb => hab ?_
      simp only [Set.mem_iUnion] at ha hb
      obtain ⟨_, ha⟩ := ha; obtain ⟨_, hb⟩ := hb
      have := ha.1.symm.trans hb.1
      simpa using congrArg Prod.fst this
    · exact fun j _ => MeasurableSet.iUnion fun l' =>
        ((measurable_Ssum m) (measurableSet_singleton _)).inter
          ((measurable_pi_apply m) (measurableSet_singleton _))

/-- Probabilities of events of the partial sums. -/
theorem iidP_Ssum_mem (m : ℕ) (S : Set (ℕ × ℤ)) :
    iidP ν {ω | Ssum m ω ∈ S} = ∑' z, S.indicator (convPow ν m) z := by
  have e : ∀ z, S.indicator (convPow ν m) z =
      S.indicator (fun z => (iidP ν).map (Ssum m) {z}) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        Measure.map_apply (measurable_Ssum m) (measurableSet_singleton z)]
      exact (law_Ssum hν m z).symm
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  simp_rw [e]
  rw [Measure.tsum_indicator_apply_singleton _ S (Set.to_countable S).measurableSet,
    Measure.map_apply (measurable_Ssum m) (Set.to_countable S).measurableSet]
  rfl

end FK2
end GMS
