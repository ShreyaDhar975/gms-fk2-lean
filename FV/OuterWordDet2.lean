import FV.OuterWordDet1

/-!
# FV §6: deterministic word combinatorics, part 2 (envelope elements, left side)

Source: `source/finite_volume_proof_reviewed.tex`, l.2083-2100 (geometric consequence of
Proposition `outer-one-anchor`), l.2430-2445; GMSI Lemmas 2.7-2.8.

Main result: `fvc_left_le`. The left boundary pieces of a root-surrounding envelope `[φ(o), o]`
(outward bubbles `i ≤ 0` and orders `u ∈ U`, `u ≤ 0`) are distinct backward atoms anchored at
`1` (the word `shiftBy 1 X`), the interval `(φ(o), 0]` is a union of `n` whole atoms, and each
piece contributes exactly the ladder term `ξ_j + 1 - k_j` (with `k_j > 0`) of the walk
functional `B(S_0,…,S_n)` of the colour `(fdir o).swap`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

variable {X : Seq}

/-! ## Elements of the envelope -/

/-- Reduced length of a piece: `Ξ_i` for a bubble, `1` for an order. -/
def fvc_D_xi (X : Seq) (e : ℤ) : ℤ := if X e = .flex then fvc_Xi X e else 1

/-- Number of orders of a piece matched before `φ(o)`: `k_i` for a bubble, `1` for an order. -/
def fvc_D_kq (X : Seq) (o e : ℤ) : ℤ := if X e = .flex then fvc_kk X o e else 1

/-- Contribution `Ξ + 1 - k` of a piece to eq. `(outer-positive-sum)`. -/
def fvc_D_contr (X : Seq) (o e : ℤ) : ℤ := fvc_D_xi X e + 1 - fvc_D_kq X o e

lemma fvc_D_kq_nonneg (X : Seq) (o e : ℤ) : 0 ≤ fvc_D_kq X o e := by
  unfold fvc_D_kq fvc_kk; split_ifs <;> positivity

lemma fvc_D_mem_I {o i : ℤ} (hi : i ∈ GMS.FK.isetO X o) :
    IsMaxD X (mOf X o) o i ∧ InI X o i :=
  ⟨GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩

lemma fvc_D_mem_U {o u : ℤ} (hu : u ∈ fvc_U X o) :
    mOf X o < u ∧ u < o ∧ X u = .order (fdir X o).swap ∧ mOf X u < mOf X o ∧
      ∀ i ∈ GMS.FK.isetO X o, ¬ (mOf X i < u ∧ u < i) := by
  simp only [fvc_U, Finset.mem_filter, Finset.mem_Ioo] at hu
  exact ⟨hu.1.1, hu.1.2, hu.2.1, hu.2.2.1, hu.2.2.2⟩

lemma fvc_D_burger_I {o i : ℤ} (hi : i ∈ GMS.FK.isetO X o) :
    X (mOf X i) = .burger (fdir X o) := by
  obtain ⟨hmax, hI⟩ := fvc_D_mem_I hi
  obtain ⟨b, hb⟩ := burger_of_isMatch hmax.1.match
  have : fdir X i = b := btype_eq hb
  rw [hb, ← this, hI.1]

/-- The counting form of `k_i` (with `c = φ(o) + 1`). -/
lemma fvc_D_count_I (hA : AllM X) {o i : ℤ} (ho : IsFT X o) (hi : i ∈ GMS.FK.isetO X o) :
    (((Finset.Icc (mOf X i) i).filter
      (fun k => X k = .order (fdir X o).swap ∧ mOf X k < mOf X o + 1)).card : ℤ) =
      fvc_kk X o i := by
  obtain ⟨hmax, hI⟩ := fvc_D_mem_I hi
  have hB := fvc_D_burger_I hi
  have hil := hmax.1.lt
  rw [fvc_D_kk_eq]
  congr 2
  ext k
  simp only [fvc_D_Ki, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hXk, hkm⟩
    have hk1' : mOf X i < k := lt_of_le_of_ne hk1 (fun e => by rw [← e, hB] at hXk; simp at hXk)
    have hk2' : k < i := lt_of_le_of_ne hk2 (fun e => by rw [e, hmax.1.1] at hXk; simp at hXk)
    have hM := fvc_D_order_match hA hXk
    have hne : mOf X k ≠ mOf X o := by
      intro e; rw [e] at hM
      have := Sheffield.isMatch_unique X hM ho.match; have := hmax.2.2.1; omega
    have := hmax.2.1
    exact ⟨⟨hk1', hk2'⟩, ⟨_, hM⟩, by omega, by omega⟩
  · rintro ⟨⟨hk1, hk2⟩, ⟨m, hm⟩, hkm1, hkm2⟩
    have hmk : mOf X k = m := mOf_eq hm
    have := GMS.FK.outer_type hmax.1 hB hk1 hk2 hm (by omega)
    exact ⟨⟨hk1.le, hk2.le⟩, this, by omega⟩

/-- An outward bubble has an order matched before `φ(o)` (`φ_*(i) < φ(o)`). -/
lemma fvc_D_witness_I {o i : ℤ} (hi : i ∈ GMS.FK.isetO X o) :
    ∃ k, mOf X i < k ∧ k < i ∧ X k = .order (fdir X o).swap ∧ mOf X k < mOf X o := by
  obtain ⟨hmax, hI⟩ := fvc_D_mem_I hi
  have hB := fvc_D_burger_I hi
  have hlt := hI.2
  have hne : (outerOrders X i).Nonempty := by
    by_contra h
    simp only [phiStar, dif_neg h] at hlt
    have := hmax.2.1; omega
  obtain ⟨hk, hXk, hps⟩ := GMS.LP.phiStar_spec hmax.1 hB hne
  obtain ⟨hk1, hk2, -, -⟩ := hk
  exact ⟨_, hk1, hk2, hXk, by rw [← hps]; exact hlt⟩

/-- **The pieces of the envelope.** -/
theorem fvc_D_elem (hA : AllM X) {o e : ℤ} (ho : IsFT X o)
    (he : e ∈ GMS.FK.isetO X o ∪ fvc_U X o) :
    (mOf X o < fvc_D_lend X e ∧ fvc_D_lend X e ≤ e ∧ e < o) ∧
    (∀ v, IsFT X v → mOf X o < mOf X v → v < o → ¬ (mOf X v ≤ e ∧ e < v)) ∧
    (∃ k ∈ Finset.Icc (fvc_D_lend X e) e,
        X k = .order (fdir X o).swap ∧ mOf X k < mOf X o) ∧
    ((((Finset.Icc (fvc_D_lend X e) e).filter
      (fun k => X k = .order (fdir X o).swap ∧ mOf X k < mOf X o + 1)).card : ℤ) =
        fvc_D_kq X o e) ∧
    (∀ (E : ℤ) (m : ℕ), (fvd_A_time m (shiftBy E X) : ℤ) = E - 1 - e →
      (fvd_A_time (m + 1) (shiftBy E X) : ℤ) = E - fvc_D_lend X e →
      fvd_A_atoms (shiftBy E X) m = (fvd_A_bool (fdir X o).swap, fvc_D_xi X e)) := by
  rcases Finset.mem_union.1 he with hi | hu
  · obtain ⟨hmax, hI⟩ := fvc_D_mem_I hi
    have hF := hmax.1.1
    have hl : fvc_D_lend X e = mOf X e := by simp [fvc_D_lend, hF]
    have hB := fvc_D_burger_I hi
    refine ⟨⟨by rw [hl]; exact hmax.2.1, by rw [hl]; exact hmax.1.lt.le, hmax.2.2.1⟩,
      fun v hv h1 h2 => fvc_D_I_notin hi hv h1 h2, ?_, ?_, ?_⟩
    · obtain ⟨k, h1, h2, h3, h4⟩ := fvc_D_witness_I hi
      exact ⟨k, by rw [hl]; exact Finset.mem_Icc.2 ⟨h1.le, h2.le⟩, h3, h4⟩
    · rw [hl, fvc_D_count_I hA ho hi]; simp [fvc_D_kq, hF]
    · intro E m h1 h2
      have e1 : E - 1 - (fvd_A_time m (shiftBy E X) : ℤ) = e := by omega
      have e2 : E - (fvd_A_time (m + 1) (shiftBy E X) : ℤ) = mOf X e := by omega
      have hv := fvc_D_val_flex (X := X) (E := E) m (by rw [e1]; exact hF) (b := fdir X o)
        (by rw [e2]; exact hB)
      rw [hv, e1, e2]
      obtain ⟨b0, -, hbur, -, -⟩ := fvd_A_exc_struct hF hmax.1.match
      simp [fvc_D_xi, hF, fvc_Xi, Reduced.length, hbur]
  · obtain ⟨hu1, hu2, hXu, hmu, hnot⟩ := fvc_D_mem_U hu
    have hF : X e ≠ .flex := by rw [hXu]; simp
    have hl : fvc_D_lend X e = e := by simp [fvc_D_lend, hF]
    refine ⟨⟨by rw [hl]; exact hu1, by rw [hl], hu2⟩,
      fun v hv h1 h2 => fvc_D_U_notin hA ho hu hv h1 h2, ⟨e, by rw [hl]; simp, hXu, hmu⟩, ?_, ?_⟩
    · rw [hl]
      have : (Finset.Icc e e).filter
          (fun k => X k = .order (fdir X o).swap ∧ mOf X k < mOf X o + 1) = {e} := by
        rw [Finset.Icc_self, Finset.filter_singleton, if_pos ⟨hXu, by omega⟩]
      rw [this]; simp [fvc_D_kq, hF]
    · intro E m h1 _
      have e1 : E - 1 - (fvd_A_time m (shiftBy E X) : ℤ) = e := by omega
      rw [fvc_D_val_order (X := X) (E := E) m (b := (fdir X o).swap) (by rw [e1]; exact hXu)]
      simp [fvc_D_xi, hF]

/-- A sum of contributions over pieces. -/
lemma fvc_D_sum_contr (_hA : AllM X) {o : ℤ} (S T : Finset ℤ)
    (hS : S ⊆ GMS.FK.isetO X o) (hT : T ⊆ fvc_U X o) :
    ∑ i ∈ S, (fvc_Xi X i + 1 - fvc_kk X o i) + (T.card : ℤ) =
      ∑ e ∈ S ∪ T, fvc_D_contr X o e := by
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have h1 := (fvc_D_mem_I (hS hk)).1.1.1
    have h2 := (fvc_D_mem_U (hT hk')).2.2.1
    rw [h1] at h2; simp at h2
  rw [Finset.sum_union hdis]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := (fvc_D_mem_I (hS hi)).1.1.1
    simp [fvc_D_contr, fvc_D_xi, fvc_D_kq, h1]
  · rw [Finset.card_eq_sum_ones]; push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    have h2 := (fvc_D_mem_U (hT hu)).2.2.1
    have : X u ≠ .flex := by rw [h2]; simp
    simp [fvc_D_contr, fvc_D_xi, fvc_D_kq, this]

/-- Injective domination of sums. -/
lemma fvc_D_sum_le {ι : Type*} [DecidableEq ι] {S : Finset ℤ} {F : Finset ι} (f : ℤ → ℤ)
    (g : ι → ℤ) (J : ℤ → ι) (hJ : ∀ e ∈ S, J e ∈ F) (hinj : ∀ e ∈ S, ∀ e' ∈ S, J e = J e' → e = e')
    (hfg : ∀ e ∈ S, f e ≤ g (J e)) (hg : ∀ j ∈ F, 0 ≤ g j) :
    ∑ e ∈ S, f e ≤ ∑ j ∈ F, g j := by
  calc ∑ e ∈ S, f e ≤ ∑ e ∈ S, g (J e) := Finset.sum_le_sum hfg
    _ = ∑ j ∈ S.image J, g j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ F, g j := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj; exact hJ e he)
        (fun j hj _ => hg j hj)

lemma fvc_D_term_pos (s : ℕ → ℤ) {n j : ℕ}
    (hj : j ∈ (Finset.Icc 1 n).filter (fun j => 0 < fvc_k s n j)) :
    1 ≤ s j - s (j - 1) + 1 - fvc_k s n j := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  have := fvc_term_nonneg s hj.1.2 hj.2.le; linarith

lemma fvc_D_walkB_nonneg (s : ℕ → ℤ) (n : ℕ) : 0 ≤ fvc_walkB s n :=
  Finset.sum_nonneg fun j hj => by have := fvc_D_term_pos s hj; linarith

/-! ## The left side -/

theorem fvc_left_le (hG : fvc_Good X) {o : ℤ} (ho : fvc_rootOK X o) :
    ∃ n, fvd_A_time n (shiftBy 1 X) = (-(mOf X o)).toNat ∧
      fvc_leftLen X o ≤
        fvc_walkB (fvd_Swalk (fvd_A_atoms (shiftBy 1 X)) (fvd_A_bool (fdir X o).swap)) n := by
  have hA := hG.1
  have hOKs := hG.2.2
  obtain ⟨hoF, hoa, ho0, -⟩ := ho
  set a := mOf X o with ha
  have hpar : ∀ v, a + 1 ≤ v → v ≤ 1 - 1 → X v = .flex → a + 1 ≤ mOf X v := fun v h1 h2 hv =>
    fvc_D_inside_lt hoF (fvc_D_flex_isFT hA hv) (by omega) (by omega)
  obtain ⟨n, hn⟩ := fvc_D_parse (hOKs 1) (by omega) hpar
  refine ⟨n, by omega, ?_⟩
  set s := fvd_Swalk (fvd_A_atoms (shiftBy 1 X)) (fvd_A_bool (fdir X o).swap)
  set S := (GMS.FK.isetO X o).filter (· ≤ 0) ∪ (fvc_U X o).filter (· ≤ 0)
  have hsub : S ⊆ GMS.FK.isetO X o ∪ fvc_U X o :=
    Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold fvc_leftLen
  rw [fvc_D_sum_contr hA _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
  have key : ∀ e, ∃ j : ℕ, e ∈ S →
      j ∈ (Finset.Icc 1 n).filter (fun j => 0 < fvc_k s n j) ∧
      fvc_D_contr X o e = s j - s (j - 1) + 1 - fvc_k s n j ∧
      (fvd_A_time (j - 1) (shiftBy 1 X) : ℤ) = 1 - 1 - e := by
    intro e
    by_cases heS : e ∈ S
    swap; · exact ⟨0, fun h => absurd h heS⟩
    have he0 : e ≤ 0 := by
      rcases Finset.mem_union.1 heS with h | h <;> exact (Finset.mem_filter.1 h).2
    obtain ⟨⟨hl1, hl2, he3⟩, hin, hwit, hcnt, hval⟩ := fvc_D_elem hA hoF (hsub heS)
    have hin' : ∀ v, e < v → v ≤ 1 - 1 → X v = .flex → e < mOf X v := by
      intro v h1 h2 hv
      have hvF := fvc_D_flex_isFT hA hv
      have h3 := fvc_D_inside_lt hoF hvF (by omega) (by omega)
      have := hin v hvF h3 (by omega)
      by_contra h4; exact this ⟨by omega, h1⟩
    obtain ⟨m, hmn, hm1, hm2, hk⟩ :=
      fvc_D_atom hA hOKs hn (show a + 1 ≤ fvc_D_lend X e by omega) (by omega) hin'
        (fdir X o).swap
    rw [hcnt] at hk
    have hkpos : 0 < fvc_D_kq X o e := by
      rw [← hcnt]
      obtain ⟨k, hk1, hk2, hk3⟩ := hwit
      have hpos : 0 < ((Finset.Icc (fvc_D_lend X e) e).filter
          (fun k => X k = .order (fdir X o).swap ∧ mOf X k < mOf X o + 1)).card :=
        Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk1, hk2, by omega⟩⟩
      exact_mod_cast hpos
    have hkk : fvc_k s n (m + 1) = fvc_D_kq X o e := by
      rcases le_total 0 (fvc_k s n (m + 1)) with h | h
      · rw [max_eq_right h] at hk; exact hk
      · rw [max_eq_left h] at hk; omega
    have hv := hval 1 m hm1 hm2
    have hinc : s (m + 1) - s m = fvc_D_xi X e := by
      simp only [s]; rw [fvd_A_Swalk_succ, hv]; simp
    refine ⟨m + 1, fun _ => ⟨?_, ?_, by simpa using hm1⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Nat.add_sub_cancel]; rw [hkk]; unfold fvc_D_contr; linarith
  choose J hJ using key
  unfold fvc_walkB
  refine fvc_D_sum_le _ (fun j => s j - s (j - 1) + 1 - fvc_k s n j) J
    (fun e he => (hJ e he).1) ?_ (fun e he => (hJ e he).2.1.le)
    (fun j hj => by have := fvc_D_term_pos s hj; linarith)
  intro e he e' he' hee
  have h1 := (hJ e he).2.2
  have h2 := (hJ e' he').2.2
  rw [hee] at h1; omega

end FV
