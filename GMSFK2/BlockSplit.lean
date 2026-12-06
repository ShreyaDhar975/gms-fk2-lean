import GMSFK2.JHLong
import GMSFK2.WordBack

/-!
# Block regeneration at `J_m^H`

* `EJL_add_iff`: `{J_{m+n} = K, L_{m+n} = L}` splits at `J_m = j` into
  `{J_m = j, L_m = l'}` and `θ^{-j}X ∈ {J_n = K - j, L_n = L - l'}`.
* `mu_EJL_split`: the corresponding measure bound, with an extra event on either block.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

lemma shiftBy_shiftBy (a b : ℤ) (X : Seq) : shiftBy a (shiftBy b X) = shiftBy (a + b) X := by
  funext i; simp only [shiftBy]; congr 1; ring

lemma depOn_inter' {T : Finset ℤ} {A B : Set Seq} (hA : DepOn T A) (hB : DepOn T B) :
    DepOn T (A ∩ B) := fun X X' h =>
  ⟨fun ⟨a, b⟩ => ⟨(hA X X' h).1 a, (hB X X' h).1 b⟩,
    fun ⟨a, b⟩ => ⟨(hA X X' h).2 a, (hB X X' h).2 b⟩⟩

lemma depOn_shift_pre (j a : ℕ) {B : Set Seq} (hB : DepOn (Finset.Icc (-(a : ℤ)) (-1)) B) :
    DepOn (Finset.Icc (-(j : ℤ) - a) (-(j : ℤ) - 1)) (shiftBy (-(j : ℤ)) ⁻¹' B) := by
  intro X X' h
  refine hB _ _ fun i hi => ?_
  simp only [shiftBy]
  apply h
  simp only [Finset.mem_Icc] at hi ⊢; omega

lemma mu_shift_pre (p : unitInterval) (j : ℕ) {T : Finset ℤ} {B : Set Seq} (hB : DepOn T B) :
    mu p (shiftBy (-(j : ℤ)) ⁻¹' B) = mu p B :=
  (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage hB.measurableSet.nullMeasurableSet

/-- **Block regeneration.** -/
lemma EJL_add_iff {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m) :
    ∀ n : ℕ, 1 ≤ n → ∀ (K : ℕ) (L : ℤ), X ∈ EJL (m + n) K L ↔
      ∃ j ∈ Finset.Ico 1 K, ∃ l' : ℤ,
        X ∈ EJL m j l' ∧ shiftBy (-(j : ℤ)) X ∈ EJL n (K - j) (L - l') := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro K L; exact EJL_succ_iff hX hm K L
  | succ n hn ih =>
    intro K L
    rw [show m + (n + 1) = m + n + 1 by ring, EJL_succ_iff hX (by omega) K L]
    constructor
    · rintro ⟨j2, hj2, l2, h1, h2⟩
      obtain ⟨j, hj, l', h3, h4⟩ := (ih j2 l2).1 h1
      rw [Finset.mem_Ico] at hj hj2
      refine ⟨j, Finset.mem_Ico.2 ⟨hj.1, by omega⟩, l', h3, ?_⟩
      have hY := noflex_shift hX (-(j : ℤ))
      rw [EJL_succ_iff hY hn (K - j) (L - l')]
      refine ⟨j2 - j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, l2 - l', h4, ?_⟩
      show shiftBy (-((j2 - j : ℕ) : ℤ)) (shiftBy (-(j : ℤ)) X) ∈
        EJL 1 (K - j - (j2 - j)) (L - l' - (l2 - l'))
      rw [shiftBy_shiftBy, show -((j2 - j : ℕ) : ℤ) + -(j : ℤ) = -(j2 : ℤ) by omega,
        show K - j - (j2 - j) = K - j2 by omega, show L - l' - (l2 - l') = L - l2 by ring]
      exact h2
    · rintro ⟨j, hj, l', h3, h4⟩
      have hY := noflex_shift hX (-(j : ℤ))
      obtain ⟨j3, hj3, l3, h5, h6⟩ := (EJL_succ_iff hY hn (K - j) (L - l')).1 h4
      rw [Finset.mem_Ico] at hj hj3
      refine ⟨j + j3, Finset.mem_Ico.2 ⟨by omega, by omega⟩, l' + l3, ?_, ?_⟩
      · refine (ih (j + j3) (l' + l3)).2 ⟨j, Finset.mem_Ico.2 ⟨hj.1, by omega⟩, l', h3, ?_⟩
        rwa [show j + j3 - j = j3 by omega, show l' + l3 - l' = l3 by ring]
      · have h6' : shiftBy (-((j3 : ℕ) : ℤ)) (shiftBy (-(j : ℤ)) X) ∈
            EJL 1 (K - j - j3) (L - l' - l3) := h6
        rw [shiftBy_shiftBy, show -((j3 : ℕ) : ℤ) + -(j : ℤ) = -((j + j3 : ℕ) : ℤ) by
          push_cast; ring, show K - j - j3 = K - (j + j3) by omega,
          show L - l' - l3 = L - (l' + l3) by ring] at h6'
        exact h6'

/-- **Splitting with extra events on the blocks.** -/
theorem mu_EJL_split (p : unitInterval) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (K : ℕ) (L : ℤ)
    (G1 G2 : ℕ → Set Seq) (hG1 : ∀ j : ℕ, DepOn (Finset.Icc (-(j : ℤ)) (-1)) (G1 j))
    (hG2 : ∀ a : ℕ, DepOn (Finset.Icc (-(a : ℤ)) (-1)) (G2 a)) (H : Set Seq)
    (hH : ∀ X, (∀ k, Y X k ≠ .flex) → ∀ (j : ℕ) (l' : ℤ), j < K → X ∈ EJL m j l' →
      shiftBy (-(j : ℤ)) X ∈ EJL n (K - j) (L - l') → X ∈ H →
        X ∈ G1 j ∨ shiftBy (-(j : ℤ)) X ∈ G2 (K - j)) :
    mu p (EJL (m + n) K L ∩ H) ≤ ∑ j ∈ Finset.Ico 1 K, ∑' l' : ℤ,
      (mu p (EJL m j l' ∩ G1 j) * qJL p n (K - j) (L - l') +
        qJL p m j l' * mu p (EJL n (K - j) (L - l') ∩ G2 (K - j))) := by
  have hae : EJL (m + n) K L ∩ H ≤ᵐ[mu p] ⋃ j ∈ Finset.Ico 1 K, ⋃ l' : ℤ,
      ((EJL m j l' ∩ G1 j) ∩ shiftBy (-(j : ℤ)) ⁻¹' EJL n (K - j) (L - l') ∪
       EJL m j l' ∩ shiftBy (-(j : ℤ)) ⁻¹' (EJL n (K - j) (L - l') ∩ G2 (K - j))) := by
    filter_upwards [ae_noflex p] with X hX
    intro hXm
    obtain ⟨hE, hXH⟩ := hXm
    obtain ⟨j, hj, l', h1, h2⟩ := (EJL_add_iff hX hm n hn K L).1 hE
    show X ∈ ⋃ j ∈ Finset.Ico 1 K, ⋃ l' : ℤ, _
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
    refine ⟨j, hj, l', ?_⟩
    rcases hH X hX j l' (Finset.mem_Ico.1 hj).2 h1 h2 hXH with h | h
    · exact Or.inl ⟨⟨h1, h⟩, h2⟩
    · exact Or.inr ⟨h1, h2, h⟩
  refine (measure_mono_ae hae).trans ?_
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun l' => ?_)
  refine (measure_union_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · rw [indep_inter p (disjoint_blocks j (K - j)) (depOn_inter' (depOn_EJL m j l') (hG1 j))
      (depOn_shift_pre j (K - j) (depOn_EJL n (K - j) (L - l'))),
      mu_shift_pre p j (depOn_EJL n (K - j) (L - l'))]
    rfl
  · rw [indep_inter p (disjoint_blocks j (K - j)) (depOn_EJL m j l')
      (depOn_shift_pre j (K - j) (depOn_inter' (depOn_EJL n (K - j) (L - l')) (hG2 (K - j)))),
      mu_shift_pre p j (depOn_inter' (depOn_EJL n (K - j) (L - l')) (hG2 (K - j)))]
    rfl

end FK2
end GMS
