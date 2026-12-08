import FV.ShieldWalkBase

/-! # FV §5 random clock: thinning — the atom sequence as an interleaving of three
independent iid sequences -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FV

lemma fvd_W_measurable_Phi : Measurable fvd_W_Phi := by
  rw [measurable_pi_iff]
  intro i
  have hb : Measurable (fun x : ((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ) => x.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hy : Measurable (fun x : ((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ) =>
      x.1.2 (fvd_W_cT x.1.1 i)) := by
    have h1 : Measurable (fun q : (ℕ → ℤ) × ℕ => q.1 q.2) :=
      measurable_from_prod_countable_left (fun n => measurable_pi_apply n)
    exact h1.comp ((measurable_snd.comp measurable_fst).prodMk
      ((fvd_W_measurable_cT i).comp (measurable_fst.comp measurable_fst)))
  have hz : Measurable (fun x : ((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ) =>
      x.2 (fvd_W_cF x.1.1 i)) := by
    have h1 : Measurable (fun q : (ℕ → ℤ) × ℕ => q.1 q.2) :=
      measurable_from_prod_countable_left (fun n => measurable_pi_apply n)
    exact h1.comp (measurable_snd.prodMk
      ((fvd_W_measurable_cF i).comp (measurable_fst.comp measurable_fst)))
  refine hb.prodMk ?_
  exact Measurable.ite (measurableSet_eq_fun hb measurable_const) hy hz

lemma fvd_W_cT_congr {b b' : ℕ → Bool} {i : ℕ} (h : ∀ k < i, b k = b' k) :
    fvd_W_cT b i = fvd_W_cT b' i := by
  unfold fvd_W_cT
  congr 1
  exact Finset.filter_congr (fun k hk => by rw [h k (Finset.mem_range.mp hk)])

lemma fvd_W_cF_congr {b b' : ℕ → Bool} {i : ℕ} (h : ∀ k < i, b k = b' k) :
    fvd_W_cF b i = fvd_W_cF b' i := by
  unfold fvd_W_cF
  congr 1
  exact Finset.filter_congr (fun k hk => by rw [h k (Finset.mem_range.mp hk)])

lemma fvd_W_cT_lt {b : ℕ → Bool} {i j : ℕ} (hij : i < j) (hb : b i = true) :
    fvd_W_cT b i < fvd_W_cT b j := by
  unfold fvd_W_cT
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono hij.le), fun hs => ?_⟩
  have : i ∈ (Finset.range j).filter (fun k => b k = true) := by simp [hij, hb]
  simpa using hs this

lemma fvd_W_cF_lt {b : ℕ → Bool} {i j : ℕ} (hij : i < j) (hb : b i = false) :
    fvd_W_cF b i < fvd_W_cF b j := by
  unfold fvd_W_cF
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono hij.le), fun hs => ?_⟩
  have : i ∈ (Finset.range j).filter (fun k => b k = false) := by simp [hij, hb]
  simpa using hs this

lemma fvd_W_cT_injOn {b : ℕ → Bool} {i j : ℕ} (hi : b i = true) (hj : b j = true)
    (h : fvd_W_cT b i = fvd_W_cT b j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (fvd_W_cT_lt hij hi).ne
  · exact hij
  · exact absurd h (fvd_W_cT_lt hij hj).ne'

lemma fvd_W_cF_injOn {b : ℕ → Bool} {i j : ℕ} (hi : b i = false) (hj : b j = false)
    (h : fvd_W_cF b i = fvd_W_cF b j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (fvd_W_cF_lt hij hi).ne
  · exact hij
  · exact absurd h (fvd_W_cF_lt hij hj).ne'

/-- The finite-dimensional marginals of the interleaving, on singletons. -/
lemma fvd_W_thin_singleton (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (n : ℕ) (v : Fin n → Bool × ℤ) :
    fvd_W_P3 p {ω | (fun i : Fin n => fvd_W_Phi ω i) = v} =
      ∏ i, fvd_atomLaw p {v i} := by
  classical
  set b0 : ℕ → Bool := fun j => if h : j < n then (v ⟨j, h⟩).1 else false with hb0
  have hb0v : ∀ i : Fin n, b0 i = (v i).1 := fun i => by simp [hb0, i.2]
  set B : Set (ℕ → Bool) := {b | ∀ i : Fin n, b i = b0 i}
  set Y : Set (ℕ → ℤ) :=
    {y | ∀ j : {i : Fin n // (v i).1 = true}, y (fvd_W_cT b0 j.1) = (v j.1).2}
  set Z : Set (ℕ → ℤ) :=
    {z | ∀ j : {i : Fin n // ¬ (v i).1 = true}, z (fvd_W_cF b0 j.1) = (v j.1).2}
  have hset : {ω | (fun i : Fin n => fvd_W_Phi ω i) = v} = (B ×ˢ Y) ×ˢ Z := by
    ext ⟨⟨b, y⟩, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, funext_iff, fvd_W_Phi, B, Y, Z]
    constructor
    · intro h
      have hbb : ∀ i : Fin n, b i = b0 i := fun i => by rw [hb0v, ← h i]
      have hagree : ∀ i : Fin n, ∀ k < (i : ℕ), b k = b0 k := fun i k hk =>
        hbb ⟨k, hk.trans i.2⟩
      refine ⟨⟨hbb, fun j => ?_⟩, fun j => ?_⟩
      · have h1 := h j.1
        have hbj : b j.1 = true := by rw [hbb, hb0v]; exact j.2
        rw [hbj] at h1
        simp only [↓reduceIte] at h1
        rw [← fvd_W_cT_congr (hagree j.1)]
        exact (Prod.ext_iff.mp h1).2
      · have h1 := h j.1
        have hbj : b j.1 = false := by
          rw [hbb, hb0v]; simpa using j.2
        rw [hbj] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [← fvd_W_cF_congr (hagree j.1)]
        exact (Prod.ext_iff.mp h1).2
    · rintro ⟨⟨hbb, hy⟩, hz⟩ i
      have hagree : ∀ k < (i : ℕ), b k = b0 k := fun k hk => hbb ⟨k, hk.trans i.2⟩
      refine Prod.ext (by rw [hbb, hb0v]) ?_
      by_cases hvi : (v i).1 = true
      · have hbi : b i = true := by rw [hbb, hb0v]; exact hvi
        simp only [hbi, ↓reduceIte]
        rw [fvd_W_cT_congr hagree]
        exact hy ⟨i, hvi⟩
      · have hbi : b i = false := by rw [hbb, hb0v]; simpa using hvi
        simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        rw [fvd_W_cF_congr hagree]
        exact hz ⟨i, hvi⟩
  rw [hset, fvd_W_P3, fvd_W_Pc, Measure.prod_prod, Measure.prod_prod]
  have hB : fvd_W_Pb B = ∏ i : Fin n, fvd_W_coin {(v i).1} := by
    rw [fvd_W_Pb, fvd_W_box fvd_W_coin (fun i : Fin n => (i : ℕ)) Fin.val_injective]
    simp only [hb0v]
  have hY : fvd_W_Pw p Y = ∏ j : {i : Fin n // (v i).1 = true}, fvd_stepLaw p {(v j.1).2} := by
    rw [fvd_W_Pw, fvd_W_box (fvd_stepLaw p) (fun j : {i : Fin n // (v i).1 = true} =>
      fvd_W_cT b0 j.1)]
    intro j j' h
    have := fvd_W_cT_injOn (b := b0) (by rw [hb0v]; exact j.2) (by rw [hb0v]; exact j'.2) h
    exact Subtype.ext (Fin.ext this)
  have hZ : fvd_W_Pw p Z =
      ∏ j : {i : Fin n // ¬ (v i).1 = true}, fvd_stepLaw p {(v j.1).2} := by
    rw [fvd_W_Pw, fvd_W_box (fvd_stepLaw p) (fun j : {i : Fin n // ¬ (v i).1 = true} =>
      fvd_W_cF b0 j.1)]
    intro j j' h
    have := fvd_W_cF_injOn (b := b0) (by rw [hb0v]; simpa using j.2)
      (by rw [hb0v]; simpa using j'.2) h
    exact Subtype.ext (Fin.ext this)
  rw [hB, hY, hZ, mul_assoc, Fintype.prod_subtype_mul_prod_subtype (fun i => (v i).1 = true)
    (fun i => fvd_stepLaw p {(v i).2}), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have : ({v i} : Set (Bool × ℤ)) = {(v i).1} ×ˢ {(v i).2} := by
    rw [Set.singleton_prod_singleton]
  rw [this, fvd_atomLaw, Measure.prod_prod]
  rfl

theorem fvd_W_thin (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] :
    (fvd_W_P3 p).map fvd_W_Phi = Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) := by
  classical
  -- finite-dimensional marginals agree
  have hmarg : ∀ n : ℕ, ((fvd_W_P3 p).map fvd_W_Phi).map (fun s (i : Fin n) => s i) =
      (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p)).map (fun s (i : Fin n) => s i) := by
    intro n
    rw [fvd_W_cyl_map (fvd_atomLaw p) (fun i : Fin n => (i : ℕ)) Fin.val_injective]
    apply Measure.ext_of_singleton
    intro v
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton v),
      Measure.map_apply fvd_W_measurable_Phi ((measurableSet_singleton v).preimage (by fun_prop)), Measure.pi_singleton,
      ← fvd_W_thin_singleton p n v]
    rfl
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  obtain ⟨n, hn⟩ : ∃ n, ∀ i ∈ s, i < n :=
    ⟨s.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  have hpi : Set.pi (s : Set ℕ) t = (fun s (i : Fin n) => s i) ⁻¹'
      {u | ∀ i : Fin n, (i : ℕ) ∈ s → u i ∈ t i} := by
    ext w
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h i hi => h i hi, fun h i hi => h ⟨i, hn i hi⟩ hi⟩
  have hA : MeasurableSet {u : Fin n → Bool × ℤ | ∀ i : Fin n, (i : ℕ) ∈ s → u i ∈ t i} :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hmeas : Measurable (fun s (i : Fin n) => s i : (ℕ → Bool × ℤ) → Fin n → Bool × ℤ) := by
    fun_prop
  rw [← Measure.infinitePi_pi _ (fun i _ => ht i), hpi, ← Measure.map_apply hmeas hA,
    hmarg n, Measure.map_apply hmeas hA]

end FV
