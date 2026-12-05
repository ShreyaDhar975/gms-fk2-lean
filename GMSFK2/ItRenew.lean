import GMSFK2.JHLocal

/-!
# Forward renewal times `Ĩ_m^H` (Lemma `prop-I^H-law`, step 1: deterministic)

`NHf X i = N_H(X(1,i))`, and `It X m` is the `m`-th smallest `i ≥ 1` with `NHf X i = 0`.
If `N_H(X(1,I)) = 0`, then `N_H(X(1,I+j)) = N_H(X(I+1,I+j))`: burgers of the right factor survive
concatenation, and the left factor has no hamburgers left to contribute (`NHf_shift`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.IS (shiftBy seg_shift)

/-- `N_H(X(1,i))`. -/
def NHf (X : Seq) (i : ℕ) : ℕ := cB (window X 1 i) .H

/-- `Ĩ_m^H`: `It X 0 = 0`, and `It X (m+1)` is the least `i > It X m` with `NHf X i = 0`
(junk `0`). -/
def It (X : Seq) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if m ≠ 0 ∧ It X m = 0 then 0 else
      if h : ∃ i, It X m < i ∧ NHf X i = 0 then Nat.find h else 0

lemma window_shift (X : Seq) (I j : ℕ) :
    window (shiftBy (I : ℤ) X) 1 j = window X ((I : ℤ) + 1) ((I : ℤ) + j) := by
  unfold window; rw [seg_shift]

/-- **Renewal identity.** -/
lemma NHf_shift (X : Seq) {I : ℕ} (hI : I = 0 ∨ NHf X I = 0) (j : ℕ) :
    NHf X (I + j) = NHf (shiftBy (I : ℤ) X) j := by
  rcases hI with rfl | hI
  · have : shiftBy ((0 : ℕ) : ℤ) X = X := by funext i; simp [shiftBy]
    rw [this, zero_add]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [add_zero, NHf] at hI ⊢
    rw [hI]
    simp [window, Sheffield.Proved.segment_eq_range, reduce, Reduced.empty, cB]
  have hI1 : 1 ≤ I ∨ I = 0 := by omega
  rcases hI1 with hI1 | rfl
  · unfold NHf at hI ⊢
    rw [window_shift, FS.window_split X (a := 1) (c := (I : ℤ)) (t := ((I + j : ℕ) : ℤ))
      (by omega) (by push_cast; omega)]
    unfold window
    push_cast
    rw [reduce_uv]
    simp only [cB, List.count_append]
    have h0 := foldA .H (reduce (segment X ((I : ℤ) + 1) ((I : ℤ) + j))).orders
      (reduce (segment X 1 I))
    have h1 : cB (reduce (segment X 1 I)) .H = 0 := hI
    unfold cB at h0 h1
    rw [h1] at h0
    omega
  · have : shiftBy ((0 : ℕ) : ℤ) X = X := by funext i; simp [shiftBy]
    rw [this, zero_add]

/-- Characterisation of `It X (m+1)`. -/
lemma It_succ_eq_iff (X : Seq) (m K : ℕ) (hm : m = 0 ∨ 1 ≤ It X m) (hK : It X m < K) :
    It X (m + 1) = K ↔ NHf X K = 0 ∧ ∀ i, It X m < i → i < K → NHf X i ≠ 0 := by
  have hg : ¬ (m ≠ 0 ∧ It X m = 0) := by omega
  simp only [It, if_neg hg]
  constructor
  · intro h
    have hex : ∃ i, It X m < i ∧ NHf X i = 0 := by
      by_contra hc; rw [dif_neg hc] at h; omega
    rw [dif_pos hex] at h
    subst h
    exact ⟨(Nat.find_spec hex).2, fun i h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  · rintro ⟨h1, h2⟩
    have hex : ∃ i, It X m < i ∧ NHf X i = 0 := ⟨K, hK, h1⟩
    rw [dif_pos hex]
    refine (Nat.find_eq_iff hex).2 ⟨⟨hK, h1⟩, fun n hn ⟨hn1, hn2⟩ => h2 n hn1 hn hn2⟩

lemma It_succ_spec (X : Seq) (m : ℕ) (h : 1 ≤ It X (m + 1)) :
    (m = 0 ∨ 1 ≤ It X m) ∧ It X m < It X (m + 1) ∧ NHf X (It X (m + 1)) = 0 ∧
      ∀ i, It X m < i → i < It X (m + 1) → NHf X i ≠ 0 := by
  have hg : ¬ (m ≠ 0 ∧ It X m = 0) := by
    intro hc; simp only [It, if_pos hc] at h; omega
  have hm : m = 0 ∨ 1 ≤ It X m := by omega
  have hex : ∃ i, It X m < i ∧ NHf X i = 0 := by
    by_contra hc; simp only [It, if_neg hg, dif_neg hc] at h; omega
  have hlt : It X m < It X (m + 1) := by
    simp only [It, if_neg hg, dif_pos hex]; exact (Nat.find_spec hex).1
  exact ⟨hm, hlt, ((It_succ_eq_iff X m _ hm hlt).1 rfl).1, ((It_succ_eq_iff X m _ hm hlt).1 rfl).2⟩

lemma It_valid (X : Seq) (m : ℕ) (hm : m = 0 ∨ 1 ≤ It X m) : It X m = 0 ∨ NHf X (It X m) = 0 := by
  rcases m with _ | m
  · left; rfl
  · rcases hm with h | h
    · omega
    · right; exact (It_succ_spec X m h).2.2.1

/-- **Regeneration of `Ĩ^H`.** -/
theorem It_succ_iff (X : Seq) (m : ℕ) (hm : m = 0 ∨ 1 ≤ It X m) (k : ℕ) (hk : 1 ≤ k) :
    It X (m + 1) = It X m + k ↔ It (shiftBy (It X m : ℤ) X) 1 = k := by
  set I := It X m
  have hv := It_valid X m hm
  rw [It_succ_eq_iff X m _ hm (by omega)]
  have h0 : It (shiftBy (I : ℤ) X) 0 = 0 := rfl
  rw [It_succ_eq_iff _ 0 k (Or.inl rfl) (by rw [h0]; omega), h0]
  rw [NHf_shift X hv k]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi1 hi2 => ?_⟩
    rw [← NHf_shift X hv i]; exact h2 _ (by omega) (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi1 hi2 => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, i = I + d := ⟨i - I, by omega⟩
    rw [NHf_shift X hv d]; exact h2 d (by omega) (by omega)

end FK2
end GMS
