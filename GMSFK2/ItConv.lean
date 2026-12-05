import GMSFK2.ItRenew

/-!
# The law of `Ĩ_m^H` is a convolution power (Lemma `prop-I^H-law`, step 1: measure)

`qI p m k = P(Ĩ_m^H = k ≥ 1)`, and `qI p (m+1) K = ∑_{1 ≤ j < K} qI p m j · qI p 1 (K − j)`
(`qI_succ`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.IS (shiftBy DepOn indep_inter)

/-- `{Ĩ_m^H = j ≥ 1}`. -/
def EI (m j : ℕ) : Set Seq := {X | 1 ≤ It X m ∧ It X m = j}

/-- `P(Ĩ_m^H = j ≥ 1)`. -/
def qI (p : unitInterval) (m j : ℕ) : ℝ≥0∞ := mu p (EI m j)

lemma NHf_congr {X X' : Seq} {j : ℕ} (h : ∀ i ∈ Finset.Icc (1 : ℤ) j, X i = X' i) {i : ℕ}
    (hi : i ≤ j) : NHf X i = NHf X' i := by
  unfold NHf
  rw [window_congr_Icc (fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega))]

lemma It_congr : ∀ (m j : ℕ) (X X' : Seq), (∀ i ∈ Finset.Icc (1 : ℤ) j, X i = X' i) →
    1 ≤ It X m → It X m = j → It X' m = j := by
  intro m
  induction m with
  | zero => intro j X X' _ h; simp [It] at h
  | succ m ih =>
    intro j X X' hXX h1 h2
    obtain ⟨hm, hlt, hN, hb⟩ := It_succ_spec X m h1
    have heq : It X' m = It X m := by
      rcases hm with rfl | hm
      · rfl
      · exact ih (It X m) X X' (fun i hi => hXX i (by
          simp only [Finset.mem_Icc] at hi ⊢; omega)) hm rfl
    have hm' : m = 0 ∨ 1 ≤ It X' m := by rw [heq]; exact hm
    rw [← h2]
    refine (It_succ_eq_iff X' m _ hm' (by rw [heq]; exact hlt)).2 ⟨?_, fun i hi1 hi2 => ?_⟩
    · rw [← NHf_congr hXX (by omega)]; exact hN
    · rw [← NHf_congr hXX (by omega)]; exact hb i (by rw [← heq]; exact hi1) hi2

lemma depOn_EI (m j : ℕ) : DepOn (Finset.Icc (1 : ℤ) j) (EI m j) := by
  intro X X' h
  constructor
  · rintro ⟨h1, h2⟩
    have := It_congr m j X X' h h1 h2
    exact ⟨this ▸ (h2 ▸ h1), this⟩
  · rintro ⟨h1, h2⟩
    have := It_congr m j X' X (fun i hi => (h i hi).symm) h1 h2
    exact ⟨this ▸ (h2 ▸ h1), this⟩

/-- The shifted event `{Ĩ_1^H(θ^j X) = a ≥ 1}`. -/
def FI (j a : ℕ) : Set Seq := shiftBy (j : ℤ) ⁻¹' EI 1 a

lemma depOn_FI (j a : ℕ) : DepOn (Finset.Icc ((j : ℤ) + 1) ((j : ℤ) + a)) (FI j a) := by
  intro X X' h
  refine depOn_EI 1 a _ _ fun i hi => ?_
  simp only [shiftBy]
  apply h
  simp only [Finset.mem_Icc] at hi ⊢; omega

lemma disjoint_fwd (j a : ℕ) :
    Disjoint (Finset.Icc (1 : ℤ) j) (Finset.Icc ((j : ℤ) + 1) ((j : ℤ) + a)) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [Finset.mem_Icc] at h1 h2; omega

lemma mu_FI (p : unitInterval) (j a : ℕ) : mu p (FI j a) = qI p 1 a :=
  (Sheffield.Proved.IS.mp_shiftBy p _).measure_preimage
    (depOn_EI 1 a).measurableSet.nullMeasurableSet

lemma EI_succ_iff (X : Seq) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    X ∈ EI (m + 1) K ↔ ∃ j ∈ Finset.Ico 1 K, X ∈ EI m j ∧ X ∈ FI j (K - j) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hv, hlt, -, -⟩ := It_succ_spec X m h1
    have hJ1 : 1 ≤ It X m := by omega
    have hk : 1 ≤ K - It X m := by omega
    have hsh := (It_succ_iff X m hv (K - It X m) hk).1 (by omega)
    exact ⟨It X m, Finset.mem_Ico.2 ⟨hJ1, by omega⟩, ⟨hJ1, rfl⟩, hsh ▸ hk, hsh⟩
  · rintro ⟨j, hj, ⟨h1, h2⟩, h3, h4⟩
    rw [Finset.mem_Ico] at hj
    subst h2
    have := (It_succ_iff X m (Or.inr h1) (K - It X m) (by omega)).2 h4
    exact ⟨by omega, by omega⟩

theorem qI_succ (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    qI p (m + 1) K = ∑ j ∈ Finset.Ico 1 K, qI p m j * qI p 1 (K - j) := by
  have he : EI (m + 1) K = ⋃ j ∈ Finset.Ico 1 K, EI m j ∩ FI j (K - j) := by
    ext X; simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]; exact EI_succ_iff X hm K
  unfold qI
  rw [he, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [indep_inter p (disjoint_fwd j (K - j)) (depOn_EI m j) (depOn_FI _ _), mu_FI]
    rfl
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    rw [← ha.1.2, ← hb.1.2]
  · exact fun j _ => (depOn_EI m j).measurableSet.inter (depOn_FI _ _).measurableSet

/-- The law of `(Ĩ_1^H, 0)` on `ℕ × ℤ`. -/
def nuI (p : unitInterval) (z : ℕ × ℤ) : ℝ≥0∞ := if z.2 = 0 then qI p 1 z.1 else 0

lemma qI_zero (p : unitInterval) (m : ℕ) : qI p m 0 = 0 := by
  have : EI m 0 = ∅ := by
    ext X; simp only [EI, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; omega
  simp [qI, this]

theorem qI_eq_convPow (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (z : ℕ × ℤ) :
    (if z.2 = 0 then qI p m z.1 else 0) = convPow (nuI p) m z := by
  induction m generalizing z with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; rw [convPow_one]; rfl
    · obtain ⟨K, L⟩ := z
      simp only [convPow]
      -- only `l' = 0` contributes
      have hinner : ∀ j, ∑' l' : ℤ, convPow (nuI p) m (j, l') * nuI p (K - j, L - l') =
          if L = 0 then qI p m j * qI p 1 (K - j) else 0 := by
        intro j
        rw [tsum_eq_single L]
        · rw [← ih hpos (j, L)]
          simp only [nuI, sub_self, if_true]
          by_cases hL : L = 0 <;> simp [hL]
        · intro l' hl'
          simp only [nuI]
          rw [if_neg (show L - l' ≠ 0 by omega), mul_zero]
      simp_rw [hinner]
      by_cases hL : L = 0
      · simp only [hL, if_true]
        rw [qI_succ p hpos K]
        rw [← Finset.sum_subset (s₁ := Finset.Ico 1 K) (s₂ := Finset.range (K + 1))]
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro j hj hj'
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj'
          rcases hj' with h | h
          · have : j = 0 := by omega
            subst this; simp [qI_zero]
          · have : K - j = 0 := by omega
            simp [this, qI_zero]
      · simp [hL]

end FK2
end GMS
