import FV.LargeBlockLen1

/-!
# GMSI Lemma 2.7 (`prop-discrete-outer`), length part `(eqn-nu-discrete)`

For an `F`-time `o`, the loop `ℓ = L(o)` and its unbounded complementary component `U`:
`Len(∂U) = -|X(φ(o),o)| + Σ_{i∈I(o)} (Ξ_i + 1) + 2 #U(o) + 1` (`fvl_bdryLen_outer`).

Counting (`FV/LargeBlockLen1.lean`): the boundary diagonals of `U` are `φ(o) - 1`, one for each
`u ∈ U(o)`, and `1 + #{outer orders of i matched after φ(o)}` for each `i ∈ I(o)`. The outer
orders of `o` split into `U(o)` and the outer orders of the `i ∈ I(o)` matched before `φ(o)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

variable {X : Seq}

/-- The outer orders of `i`, as a finite set. -/
def fvl_len_outF (X : Seq) (i : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X i) i).filter (fun q => q ∈ outerOrders X i)

lemma fvl_len_Xi_eq (hA : GMS.LP.AllM X) {i : ℤ} (hi : IsFT X i) :
    ((window X (mOf X i) i).orders.length : ℤ) = ((fvl_len_outF X i).card : ℤ) := by
  rw [orders_len_eq_outer hA hi, ← Set.ncard_coe_finset]
  congr 2
  ext q
  simp only [fvl_len_outF, Finset.coe_filter, Finset.mem_Ioo, mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h⟩, fun h => h.2⟩

lemma fvl_len_isetO_disj {o : ℤ} {i j : ℤ} (hi : i ∈ isetO X o) (hj : j ∈ isetO X o)
    (hne : i ≠ j) {q q' : ℤ} (hq : mOf X i ≤ q ∧ q ≤ i - 1) (hq' : mOf X j ≤ q' ∧ q' ≤ j - 1) :
    q ≠ q' := by
  have hi' := mem_maxSetO.1 (Finset.mem_filter.1 hi).1
  have hj' := mem_maxSetO.1 (Finset.mem_filter.1 hj).1
  rcases maxD_disjoint hi' hj' hne with h | h <;> omega

lemma fvl_len_card_Sb (o i : ℤ) : (fvl_len_Sb X o i).card = (fvl_len_hiF X o i).card + 1 := by
  rw [fvl_len_Sb, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ sub_left_injective]
  simp only [Finset.mem_image, fvl_len_hiF, Finset.mem_filter, Finset.mem_Ioo]
  rintro ⟨q, ⟨⟨-, h⟩, -⟩, e⟩; omega

lemma fvl_len_card_SU (hA : GMS.LP.AllM X) (o : ℤ) :
    (fvl_len_SU X o).card = (fvc_U X o).card + 1 := by
  have hinj : Function.Injective (fun q => mate X q - 1) := fun a b h => by
    have : mate X a = mate X b := by simpa using h
    rw [← mate_mate hA a, this, mate_mate hA b]
  rw [fvl_len_SU, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj]
  simp only [Finset.mem_image, fvc_U, Finset.mem_filter, Finset.mem_Ioo]
  rintro ⟨q, ⟨-, hqX, hqm, -⟩, e⟩
  have hqb : ∀ b, X q ≠ .burger b := fun b e => by rw [e] at hqX; simp at hqX
  obtain ⟨p, hp⟩ := order_matched hA hqb
  rw [fvl_len_mate_order hp] at e
  omega

lemma fvl_len_card_S (hA : GMS.LP.AllM X) {o : ℤ} (ho : IsFT X o) :
    (fvl_len_S X o).card =
      (fvc_U X o).card + 1 + ∑ i ∈ isetO X o, ((fvl_len_hiF X o i).card + 1) := by
  have hmo := ho.lt
  have hSb : ∀ i ∈ isetO X o, ∀ k ∈ fvl_len_Sb X o i, mOf X i ≤ k ∧ k ≤ i - 1 := by
    intro i hi k hk
    have hlt := (mem_maxSetO.1 (Finset.mem_filter.1 hi).1).1.lt
    simp only [fvl_len_Sb, Finset.mem_insert, Finset.mem_image, fvl_len_hiF, Finset.mem_filter,
      Finset.mem_Ioo] at hk
    rcases hk with rfl | ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩ <;> omega
  rw [fvl_len_S, Finset.card_union_eq_card_add_card.2, fvl_len_card_SU hA, Finset.card_biUnion]
  · simp only [fvl_len_card_Sb]
  · intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hk'
    exact fvl_len_isetO_disj hi hj hne (hSb i hi k hk) (hSb j hj k hk') rfl
  · rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.1 hk'
    have h1 := hSb i hi k hki
    have hmi := (mem_maxSetO.1 (Finset.mem_filter.1 hi).1).2.1
    simp only [fvl_len_SU, Finset.mem_insert, Finset.mem_image, fvc_U, Finset.mem_filter,
      Finset.mem_Ioo] at hk
    rcases hk with rfl | ⟨q, ⟨-, hqX, hqm, -⟩, rfl⟩
    · omega
    · have hqb : ∀ b, X q ≠ .burger b := fun b e => by rw [e] at hqX; simp at hqX
      obtain ⟨p, hp⟩ := order_matched hA hqb
      rw [fvl_len_mate_order hp] at h1
      omega

/-- The outer orders of `i ∈ I(o)` split by the position of their match relative to `φ(o)`. -/
lemma fvl_len_outF_split (hA : GMS.LP.AllM X) {o i : ℤ} (ho : IsFT X o) (hi : i ∈ isetO X o) :
    (fvl_len_outF X i).card = (fvl_len_hiF X o i).card + (fvl_len_loF X o i).card := by
  have hmax := (fvl_len_of_isetO hA ho hi).1
  rw [← Finset.card_union_eq_card_add_card.2]
  · congr 1
    ext q
    simp only [fvl_len_outF, fvl_len_hiF, fvl_len_loF, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp⟩ := h2.2.2.1
      rcases lt_trichotomy (mOf X q) (mOf X o) with h | h | h
      · exact Or.inr ⟨h1, h2, h⟩
      · exfalso
        rw [mOf_eq hp] at h
        rw [h] at hp
        have := Sheffield.isMatch_unique X hp ho.match
        have := hmax.2.2.1; have := h2.2.1; omega
      · exact Or.inl ⟨h1, h2, h⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2⟩
  · rw [Finset.disjoint_left]
    intro q h h'
    simp only [fvl_len_hiF, fvl_len_loF, Finset.mem_filter] at h h'
    omega

/-- The outer orders of `o` are `U(o)` and the low outer orders of the bubbles of `I(o)`. -/
lemma fvl_len_outF_o (hA : GMS.LP.AllM X) {o : ℤ} (ho : IsFT X o) :
    (fvl_len_outF X o).card = (fvc_U X o).card + ∑ i ∈ isetO X o, (fvl_len_loF X o i).card := by
  have hmo := ho.lt
  obtain ⟨B, hB⟩ := burger_of_isMatch ho.match
  have hbub : ∀ i ∈ isetO X o, mOf X o < mOf X i ∧ i < o ∧ mOf X i < i := fun i hi => by
    have h := (fvl_len_of_isetO hA ho hi).1
    exact ⟨h.2.1, h.2.2.1, h.1.lt⟩
  have hlo : ∀ i ∈ isetO X o, ∀ q ∈ fvl_len_loF X o i,
      mOf X i < q ∧ q < i ∧ (∃ p, IsMatch X p q) ∧ mOf X q < mOf X o := by
    intro i hi q hq
    simp only [fvl_len_loF, Finset.mem_filter, Finset.mem_Ioo] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2.1.2.2.1, hq.2.2⟩
  have hdisj : ((isetO X o : Set ℤ)).PairwiseDisjoint (fvl_len_loF X o) := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    have h1 := hlo i hi q hq
    have h2 := hlo j hj q hq'
    exact fvl_len_isetO_disj (q := q) (q' := q) hi hj hne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ rfl
  rw [← Finset.card_biUnion hdisj, ← Finset.card_union_eq_card_add_card.2]
  · congr 1
    ext q
    simp only [fvl_len_outF, fvc_U, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨-, hq⟩
      obtain ⟨hq1, hq2, ⟨p, hp⟩, hqm⟩ := hq
      by_cases hin : ∃ i ∈ isetO X o, mOf X i < q ∧ q < i
      · obtain ⟨i, hi, h1, h2⟩ := hin
        right
        refine ⟨i, hi, ?_⟩
        simp only [fvl_len_loF, Finset.mem_filter, Finset.mem_Ioo]
        have := hbub i hi
        exact ⟨⟨h1, h2⟩, ⟨h1, h2, ⟨p, hp⟩, by omega⟩, hqm⟩
      · left
        push Not at hin
        refine ⟨⟨hq1, hq2⟩, ?_, hqm, fun i hi h => (not_lt.2 (hin i hi h.1)) h.2⟩
        rw [outer_type ho hB hq1 hq2 hp (by rw [mOf_eq hp] at hqm; exact hqm)]
        simp [fdir, btype_eq hB]
    · rintro (⟨⟨hq1, hq2⟩, hqX, hqm, -⟩ | ⟨i, hi, hq⟩)
      · have hqb : ∀ b, X q ≠ .burger b := fun b e => by rw [e] at hqX; simp at hqX
        exact ⟨⟨hq1, hq2⟩, hq1, hq2, order_matched hA hqb, hqm⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hlo i hi q hq
        have := hbub i hi
        exact ⟨⟨by omega, by omega⟩, by omega, by omega, h3, h4⟩
  · rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq'
    have h1 := hlo i hi q hqi
    simp only [fvc_U, Finset.mem_filter] at hq
    exact hq.2.2.2 i hi ⟨h1.1, h1.2.1⟩

/-- **GMSI Lemma 2.7, `(eqn-nu-discrete)`.** The boundary length of the unbounded complementary
component of the loop `L(o)` is `-|X(φ(o),o)| + Σ_{i∈I(o)} (Ξ_i + 1) + 2 #U + 1`. -/
theorem fvl_bdryLen_outer (hA : GMS.LP.AllM X) {o : ℤ} (ho : IsFT X o) :
    ((bdryLen X (orbit X (mOf X o)) (comp X (orbit X (mOf X o)) (mOf X o - 1)) : ℕ) : ℤ) =
      fvc_outerLen X o := by
  unfold bdryLen
  rw [fvl_len_bdry_set hA ho, Set.ncard_coe_finset, fvl_len_card_S hA ho, fvc_outerLen,
    fvl_len_Xi_eq hA ho, fvl_len_outF_o hA ho]
  have hXi : ∀ i ∈ isetO X o, fvc_Xi X i + 1 =
      ((fvl_len_hiF X o i).card : ℤ) + (fvl_len_loF X o i).card + 1 := by
    intro i hi
    rw [fvc_Xi, fvl_len_Xi_eq hA (fvl_len_of_isetO hA ho hi).1.1, fvl_len_outF_split hA ho hi]
    push_cast; ring
  rw [Finset.sum_congr rfl hXi]
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

end FV
