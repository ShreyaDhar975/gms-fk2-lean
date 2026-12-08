import FV.CompletionTimeWords

/-!
# FV chunk D2, results 32–33: measure-theoretic tools

* `fve_T_hist_bound`: the "tower property" in cross-multiplied, per-history form: if an event
  `D` is determined by `X_{−M}⋯X_{−1}` and `P[E | X_{−M}⋯X_{−1} = z] ≤ β` for every history
  `z` of length `M` with `S_z ⊆ D`, then `P[E ∩ D] ≤ β P[D]`.
* dependence-set and independence helpers.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_T_seg_eq_of_agree {X X' : Seq} {a b : ℤ} (h : ∀ i ∈ Finset.Icc a b, X i = X' i) :
    Sheffield.segment X a b = Sheffield.segment X' a b := by
  rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range]
  refine List.map_congr_left fun l hl => h _ ?_
  have := List.mem_range.1 hl
  simp only [Finset.mem_Icc]; omega

lemma fve_T_agree_of_seg_eq {X X' : Seq} {a b : ℤ}
    (h : Sheffield.segment X a b = Sheffield.segment X' a b) : ∀ i ∈ Finset.Icc a b, X i = X' i := by
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hk : (i - a).toNat < (b - a + 1).toNat := by omega
  rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range] at h
  have := congrArg (fun l => l[(i - a).toNat]?) h
  simp [hk] at this
  rwa [show a + max (i - a) 0 = i by omega] at this

lemma fve_T_depOn_seg {a b : ℤ} (f : List Sym → Prop) :
    DepOn (Finset.Icc a b) {X | f (Sheffield.segment X a b)} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq, fve_T_seg_eq_of_agree h]

lemma fve_T_depOn_S (z : List Sym) : DepOn (Finset.Icc (-(z.length : ℤ)) (-1)) (fve_S z) :=
  fve_T_depOn_seg (fun w => w = z)

lemma fve_T_depOn_mono {T T' : Finset ℤ} (hT : T ⊆ T') {A : Set Seq} (h : DepOn T A) :
    DepOn T' A := fun X X' hX => h X X' fun i hi => hX i (hT hi)

lemma fve_T_depOn_compl {T : Finset ℤ} {A : Set Seq} (h : DepOn T A) : DepOn T Aᶜ :=
  fun X X' hX => not_congr (h X X' hX)

lemma fve_T_depOn_inter {T : Finset ℤ} {A B : Set Seq} (hA : DepOn T A) (hB : DepOn T B) :
    DepOn T (A ∩ B) := fun X X' h => and_congr (hA X X' h) (hB X X' h)

lemma fve_T_indep_real (p : unitInterval) {S T : Finset ℤ} (hST : Disjoint S T) {A B : Set Seq}
    (hA : DepOn S A) (hB : DepOn T B) :
    (mu p (A ∩ B)).toReal = (mu p A).toReal * (mu p B).toReal := by
  rw [Sheffield.Proved.IS.indep_inter p hST hA hB, ENNReal.toReal_mul]

lemma fve_T_seg_len (X : Seq) (M : ℕ) : (Sheffield.segment X (-(M : ℤ)) (-1)).length = M := by
  simp [Sheffield.segment]

/-- **Per-history tower property** (cross-multiplied). -/
theorem fve_T_hist_bound (p : unitInterval) {M : ℕ} {D : Set Seq}
    (hD : DepOn (Finset.Icc (-(M : ℤ)) (-1)) D) (E : Set Seq) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ z : List Sym, z.length = M → fve_S z ⊆ D →
      (mu p (E ∩ fve_S z)).toReal ≤ β * (mu p (fve_S z)).toReal) :
    (mu p (E ∩ D)).toReal ≤ β * (mu p D).toReal := by
  let ι := {z : List Sym // z.length = M ∧ fve_S z ⊆ D}
  have hmem : ∀ X ∈ D, fve_S (Sheffield.segment X (-(M : ℤ)) (-1)) ⊆ D := by
    intro X hX X' hX'
    simp only [fve_S, Set.mem_ofPred_eq, fve_T_seg_len] at hX'
    exact (hD X X' (fve_T_agree_of_seg_eq hX'.symm)).1 hX
  have hDeq : D = ⋃ i : ι, fve_S i.1 := by
    ext X
    simp only [Set.mem_iUnion]
    constructor
    · intro hX
      refine ⟨⟨Sheffield.segment X (-(M : ℤ)) (-1), fve_T_seg_len X M, hmem X hX⟩, ?_⟩
      simp [fve_S, fve_T_seg_len]
    · rintro ⟨i, hi⟩; exact i.2.2 hi
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ι => fve_S i.1) := by
    intro i j hij
    refine Set.disjoint_left.2 fun X hi hj => hij (Subtype.ext ?_)
    simp only [fve_S, Set.mem_ofPred_eq, i.2.1, j.2.1] at hi hj
    rw [← hi, ← hj]
  have hmeas : ∀ i : ι, MeasurableSet (fve_S i.1) := fun i => (fve_T_depOn_S i.1).measurableSet
  have hz : ∀ i : ι, mu p (E ∩ fve_S i.1) ≤ ENNReal.ofReal β * mu p (fve_S i.1) := by
    intro i
    have h1 := h i.1 i.2.1 i.2.2
    calc mu p (E ∩ fve_S i.1) = ENNReal.ofReal (mu p (E ∩ fve_S i.1)).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (β * (mu p (fve_S i.1)).toReal) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal β * mu p (fve_S i.1) := by
          rw [ENNReal.ofReal_mul hβ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hE : mu p (E ∩ D) ≤ ENNReal.ofReal β * mu p D := by
    calc mu p (E ∩ D) ≤ mu p (⋃ i : ι, E ∩ fve_S i.1) := by
          apply measure_mono
          rintro X ⟨hXE, hXD⟩
          have hX' : X ∈ ⋃ i : ι, fve_S i.1 := hDeq ▸ hXD
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hX'
          exact Set.mem_iUnion.2 ⟨i, hXE, hi⟩
      _ ≤ ∑' i : ι, mu p (E ∩ fve_S i.1) := measure_iUnion_le _
      _ ≤ ∑' i : ι, ENNReal.ofReal β * mu p (fve_S i.1) := ENNReal.summable.tsum_le_tsum hz ENNReal.summable
      _ = ENNReal.ofReal β * mu p D := by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hmeas, congrArg (mu p) hDeq.symm]
  calc (mu p (E ∩ D)).toReal ≤ (ENNReal.ofReal β * mu p D).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hE
    _ = β * (mu p D).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ]

/-- Translation invariance in real form. -/
lemma fve_T_shift_real (p : unitInterval) (s : ℤ) (A : Set Seq) :
    (mu p ((shiftEquiv s) ⁻¹' A)).toReal = (mu p A).toReal := by
  have hmp : MeasurePreserving (shiftEquiv s) (mu p) (mu p) := Sheffield.Proved.VC.mp_shiftBy p _
  rw [hmp.measure_preimage_equiv A]

lemma fve_T_shift_apply (s : ℤ) (X : Seq) (i : ℤ) : (shiftEquiv s) X i = X (i + s) := rfl

lemma fve_T_window_shift (s : ℤ) (X : Seq) (a b : ℤ) :
    window ((shiftEquiv s) X) a b = window X (a + s) (b + s) :=
  window_shiftBy X s a b

end FV
