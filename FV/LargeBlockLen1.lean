import FV.OuterDefs
import GMSConeTimes.MapLen

/-!
# GMSI Lemma 2.7 (length part): the boundary diagonals of the outside of `L(o)`

For an `F`-time `o`, `m = φ(o)`, `ℓ = L(o)` and `U` the unbounded complementary component of
`ℓ` (the component of `m - 1`):
* `fvl_len_mem_U`: `U` is the outside `{k < m} ∪ {k ≥ o}` together with the bubbles of `I(o)`.
* `fvl_len_bdry_set`: the triangles of `U` whose partner is in `ℓ` are
  `m - 1`, `mate(u) - 1` for `u ∈ U(o)` (`fvc_U`), and, for each `i ∈ I(o)`, `i - 1` and `q - 1`
  for the outer orders `q` of `i` matched after `m`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

variable {X : Seq}

lemma fvl_len_eqv_notin {ℓ : Set ℤ} {a b : ℤ} (h : Relation.EqvGen (cAdj X ℓ) a b) :
    (a ∉ ℓ ↔ b ∉ ℓ) := by
  induction h with
  | rel x y hxy => exact ⟨fun _ => hxy.2.1, fun _ => hxy.1⟩
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma fvl_len_mem_isetO {o i : ℤ} (hA : GMS.LP.AllM X) (ho : IsFT X o)
    (hi : IsMaxD X (mOf X o) o i) (hL : LowOuter X o i) : i ∈ isetO X o := by
  simp only [isetO, Finset.mem_filter, mem_maxSetO]
  exact ⟨hi, (lowOuter_iff hA ho hi).1 hL⟩

lemma fvl_len_of_isetO {o i : ℤ} (hA : GMS.LP.AllM X) (ho : IsFT X o) (hi : i ∈ isetO X o) :
    IsMaxD X (mOf X o) o i ∧ LowOuter X o i := by
  simp only [isetO, Finset.mem_filter, mem_maxSetO] at hi
  exact ⟨hi.1, (lowOuter_iff hA ho hi.1).2 hi.2⟩

/-- **The unbounded component** of the complement of `L(o)`. -/
theorem fvl_len_mem_U (hA : GMS.LP.AllM X) {o : ℤ} (ho : IsFT X o) (k : ℤ) :
    k ∈ comp X (orbit X (mOf X o)) (mOf X o - 1) ↔
      (k < mOf X o ∨ o ≤ k) ∨ ∃ i ∈ isetO X o, k ∈ bub X i := by
  constructor
  · intro hk
    have hmo := ho.lt
    have hnot : k ∉ orbit X (mOf X o) :=
      (fvl_len_eqv_notin hk).1 (notin_L hA ho (Or.inl (by omega)))
    rcases compl_cases hA ho hnot with hO | ⟨i', hmax, hkB⟩
    · exact Or.inl hO
    · by_cases hL : LowOuter X o i'
      · exact Or.inr ⟨i', fvl_len_mem_isetO hA ho hmax hL, hkB⟩
      · exfalso
        have hinf := comp_outside_infinite hA ho hk
        rw [comp_bubble hA ho hmax hL hkB] at hinf
        exact hinf (Set.finite_Icc _ _)
  · rintro (hO | ⟨i, hi, hkB⟩)
    · exact outside_connected hA ho hO
    · obtain ⟨hmax, hL⟩ := fvl_len_of_isetO hA ho hi
      exact comp_bubble_low hA ho hmax hL hkB

lemma fvl_len_mate_order {p q : ℤ} (hp : IsMatch X p q) : mate X q = mOf X q := by
  rw [(mate_of_match hp).2, mOf_eq hp]

/-- The `TopD` criterion for `p - 1` with `p` a burger matched to an outer order of a maximal
bubble, `φ(o) < p < φ(i)` (from the proof of `partner_mem`). -/
lemma fvl_len_topD_outer {o i q p : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i)
    (hp : IsMatch X p q) (hq1 : mOf X i < q) (hq2 : q < i) (hpo : mOf X o < p)
    (hpi : p < mOf X i) : TopD X o (p - 1) := by
  have hlt := hi.1.lt
  refine ⟨by omega, by have := hi.2.2.1; omega, ?_⟩
  rintro ⟨i3, hi3, h31, h32, h33⟩
  obtain ⟨bp, hbp⟩ := burger_of_isMatch hp
  have hi3p : p < i3 := by
    rcases eq_or_lt_of_le (show p ≤ i3 by omega) with e' | e'
    · rw [← e'] at hi3; rw [hi3.1] at hbp; simp at hbp
    · exact e'
  have h3p : mOf X i3 < p := by
    rcases eq_or_lt_of_le (show mOf X i3 ≤ p by omega) with e' | e'
    · exfalso
      have h1 := hi3.match
      rw [e'] at h1
      have := Sheffield.isMatch_unique X h1 hp
      omega
    · exact e'
  obtain ⟨l, hl, hl2⟩ := burger_inside hi3.match hi3.1 hbp h3p hi3p
  have hlq := Sheffield.isMatch_unique X hl hp
  have hi3o : i3 < o := inner_lt ho hi3 h31 (by have := hi.2.2.1; omega)
  rcases ft_laminar hi.1 hi3 with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩
  · omega
  · omega
  · omega
  · rcases eq_or_lt_of_le h' with e' | e'
    · have := mOf_eq_of_ft hi.1 hi3 e'; omega
    · exact hi.2.2.2 ⟨i3, hi3, h31, hi3o, by omega, e'⟩

/-- The outer orders of `i` matched after `m`, as a finite set. -/
def fvl_len_hiF (X : Seq) (o i : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X i) i).filter (fun q => q ∈ outerOrders X i ∧ mOf X o < mOf X q)

/-- The outer orders of `i` matched before `m`, as a finite set. -/
def fvl_len_loF (X : Seq) (o i : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X i) i).filter (fun q => q ∈ outerOrders X i ∧ mOf X q < mOf X o)

/-- The boundary diagonals of the bubble of `i ∈ I(o)` shared with `ℓ`. -/
def fvl_len_Sb (X : Seq) (o i : ℤ) : Finset ℤ :=
  insert (i - 1) ((fvl_len_hiF X o i).image (· - 1))

/-- The boundary diagonals of the outside shared with `ℓ`. -/
def fvl_len_SU (X : Seq) (o : ℤ) : Finset ℤ :=
  insert (mOf X o - 1) ((fvc_U X o).image (fun q => mate X q - 1))

/-- All boundary diagonals of `U` shared with `ℓ`. -/
def fvl_len_S (X : Seq) (o : ℤ) : Finset ℤ :=
  fvl_len_SU X o ∪ (isetO X o).biUnion (fvl_len_Sb X o)

/-- **The boundary diagonals of the unbounded component.** -/
theorem fvl_len_bdry_set (hA : GMS.LP.AllM X) {o : ℤ} (ho : IsFT X o) :
    {k ∈ comp X (orbit X (mOf X o)) (mOf X o - 1) | partner X k ∈ orbit X (mOf X o)} =
      ↑(fvl_len_S X o) := by
  have hmo := ho.lt
  ext k
  simp only [mem_ofPred_eq, fvl_len_mem_U hA ho]
  simp only [orbit_eq_top hA ho, Finset.coe_union, fvc_U, mem_ofPred_eq,
    Finset.coe_biUnion, mem_union, mem_iUnion, Finset.mem_coe, fvl_len_S, fvl_len_SU,
    fvl_len_Sb, Finset.mem_insert, Finset.mem_image, fvl_len_hiF, Finset.mem_filter,
    Finset.mem_Ioo, exists_prop, partner_eq]
  constructor
  · rintro ⟨(hO | ⟨i, hi, hkB⟩), hT⟩
    · left
      rcases hO with hO | hO
      · rcases eq_or_lt_of_le (show k ≤ mOf X o - 1 by omega) with e | e
        · exact Or.inl e
        · right
          by_cases hb : ∃ b, X (k + 1) = .burger b
          · obtain ⟨b, hb⟩ := hb
            obtain ⟨l, hl⟩ := hA (k + 1)
            have hm := matched_burger hb hl
            have hml := (mate_of_match hm).1
            rw [hml] at hT
            have hkl := hm.1
            have hlo : l ≠ o := by
              intro e; rw [e] at hm
              have := Sheffield.Proved.AM.isMatch_inj X hm ho.match; omega
            have hl1 : mOf X o < l := by
              rcases eq_or_lt_of_le (show mOf X o ≤ l by have := hT.1; omega) with e | e
              · exfalso; rw [← e] at hm
                obtain ⟨c, hc⟩ := burger_of_isMatch ho.match
                exact not_burger_of_isMatch hm c hc
              · exact e
            have hl2 : l < o := lt_of_le_of_ne (by have := hT.2.1; omega) hlo
            obtain ⟨B, hB⟩ := burger_of_isMatch ho.match
            refine ⟨l, ⟨⟨hl1, hl2⟩, ?_, by rw [mOf_eq hm]; omega, ?_⟩, ?_⟩
            · have := outer_type ho hB hl1 hl2 hm (by omega)
              rw [this]; simp [fdir, btype_eq hB]
            · rintro i hi ⟨h1, h2⟩
              exact hT.2.2 ⟨i, (fvl_len_of_isetO hA ho hi).1.1,
                (fvl_len_of_isetO hA ho hi).1.2.1, by omega, by omega⟩
            · rw [(mate_of_match hm).2]; ring
          · push Not at hb
            exfalso
            obtain ⟨p, hp⟩ := order_matched hA hb
            rw [(mate_of_match hp).2] at hT
            have := hp.1; have := hT.1; omega
      · exfalso
        by_cases hb : ∃ b, X (k + 1) = .burger b
        · obtain ⟨b, hb⟩ := hb
          obtain ⟨l, hl⟩ := hA (k + 1)
          have hm := matched_burger hb hl
          rw [(mate_of_match hm).1] at hT
          have := hm.1; have := hT.2.1; omega
        · push Not at hb
          obtain ⟨p, hp⟩ := order_matched hA hb
          rw [(mate_of_match hp).2] at hT
          have hpk := hp.1
          obtain ⟨c, hc⟩ := burger_of_isMatch hp
          have hpo : p ≠ o := by intro e; rw [e, ho.1] at hc; simp at hc
          have h1 : mOf X o < p := by
            rcases eq_or_lt_of_le (show mOf X o ≤ p by have := hT.1; omega) with e | e
            · exfalso; rw [← e] at hp
              have := Sheffield.isMatch_unique X hp ho.match; omega
            · exact e
          obtain ⟨l, hl, hl2⟩ := burger_inside ho.match ho.1 hc h1
            (lt_of_le_of_ne (by have := hT.2.1; omega) hpo)
          have := Sheffield.isMatch_unique X hl hp
          omega
    · right
      refine ⟨i, hi, ?_⟩
      obtain ⟨hmax, -⟩ := fvl_len_of_isetO hA ho hi
      have hT' : partner X k ∈ orbit X (mOf X o) := by
        rw [orbit_eq_top hA ho, partner_eq]; exact hT
      rcases link_cases hA ho hmax hkB hT' with e | ⟨p, hp, hp1, hp2⟩
      · exact Or.inl e
      · right
        have hki : k + 1 ≠ i := by
          intro e; rw [e] at hp
          have := Sheffield.Proved.AM.isMatch_inj X hp hmax.1.match; omega
        have hk1 := hkB.1; have hk2 := hkB.2
        refine ⟨k + 1, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, ⟨p, hp⟩, ?_⟩, ?_⟩, by ring⟩
        · rw [mOf_eq hp]; exact hp2
        · rw [mOf_eq hp]; exact hp1
  · rintro ((e | ⟨q, ⟨⟨hq1, hq2⟩, hqX, hqm, hqI⟩, rfl⟩) | ⟨i, hi, hk⟩)
    · subst e
      refine ⟨Or.inl (Or.inl (by omega)), ?_⟩
      rw [sub_add_cancel, (mate_of_match ho.match).1]
      exact topD_last ho
    · have hqb : ∀ b, X q ≠ .burger b := fun b e => by rw [e] at hqX; simp at hqX
      obtain ⟨p, hp⟩ := order_matched hA hqb
      rw [fvl_len_mate_order hp]
      rw [mOf_eq hp] at hqm ⊢
      refine ⟨Or.inl (Or.inl (by omega)), ?_⟩
      rw [sub_add_cancel, (mate_of_match hp).1]
      refine ⟨by omega, by omega, ?_⟩
      intro hex
      obtain ⟨i', hmax, h1, h2⟩ := exists_maxsub ho (by omega) hex
      have hqi : q ≠ i' := by intro e; rw [e, hmax.1.1] at hqX; simp at hqX
      have hm1 : mOf X i' < q := by
        rcases eq_or_lt_of_le (show mOf X i' ≤ q by omega) with e | e
        · exfalso
          have := hmax.1.match; rw [e] at this
          obtain ⟨c, hc⟩ := burger_of_isMatch this
          exact hqb c hc
        · exact e
      have hL : LowOuter X o i' := ⟨q, hm1, lt_of_le_of_ne (by omega) hqi, hqb,
        by rw [fvl_len_mate_order hp, mOf_eq hp]; exact hqm⟩
      exact hqI i' (fvl_len_mem_isetO hA ho hmax hL) ⟨hm1, lt_of_le_of_ne (by omega) hqi⟩
    · obtain ⟨hmax, -⟩ := fvl_len_of_isetO hA ho hi
      have hlt := hmax.1.lt
      rcases hk with rfl | ⟨q, ⟨⟨hq1, hq2⟩, ⟨-, -, ⟨p, hp⟩, hqo⟩, hqm⟩, rfl⟩
      · refine ⟨Or.inr ⟨i, hi, ⟨by omega, le_rfl⟩⟩, ?_⟩
        rw [sub_add_cancel, isFT_mate hmax.1]
        exact topD_before ho hmax
      · refine ⟨Or.inr ⟨i, hi, ⟨by omega, by omega⟩⟩, ?_⟩
        rw [sub_add_cancel, fvl_len_mate_order hp]
        rw [mOf_eq hp] at hqo hqm ⊢
        exact fvl_len_topD_outer ho hmax hp hq1 hq2 hqm hqo

end FV
