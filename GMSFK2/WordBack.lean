import GMSFK2.JTime

/-!
# Backward version of Sheffield's Lemma 3.13

`wordlength_back`: `P(sup_{1 ≤ j ≤ n} |X(-j,-1)| > 2a√n) ≤ C₁ e^{-C₂ a}`. Proof: translate by
`n+1`, so that `X(-j,-1)` becomes `X(n+1-j, n)`. By `reverse_length`, `|X(i,n)| ≤ |X(1,n)| + |X(1,i-1)|`.
Then apply `Sheffield.wordlength`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

theorem wordlength_back (p : unitInterval) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ j ∈ Finset.Icc 1 n, 2 * a * Real.sqrt n <
        ((window X (-(j : ℤ)) (-1)).length : ℝ)} ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hwl⟩ := Sheffield.wordlength p
  refine ⟨C₁, C₂, hC₁, hC₂, fun a ha n hn => ?_⟩
  set F := {X : Seq | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)}
  have hsub : {X : Seq | ∃ j ∈ Finset.Icc 1 n, 2 * a * Real.sqrt n <
      ((window X (-(j : ℤ)) (-1)).length : ℝ)} ⊆
      Sheffield.Proved.VC.shiftBy (-((n : ℤ) + 1)) ⁻¹' F := by
    intro X ⟨j, hj, hlt⟩
    simp only [Finset.mem_Icc] at hj
    set Y := Sheffield.Proved.VC.shiftBy (-((n : ℤ) + 1)) X
    have hw : window X (-(j : ℤ)) (-1) = window Y ((n + 1 - j : ℕ) : ℤ) (n : ℤ) := by
      rw [window_shiftBy]; congr 1 <;> push_cast [Nat.cast_sub (by omega : j ≤ n + 1)] <;> ring
    rw [hw] at hlt
    show ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window Y 1 i).length : ℝ)
    by_contra hne
    push_neg at hne
    have hsq : 0 ≤ a * Real.sqrt n := by positivity
    rcases Nat.lt_or_ge (n + 1 - j) 2 with h1 | h2
    · have : n + 1 - j = 1 := by omega
      rw [this] at hlt
      have := hne n (by simp; omega)
      push_cast at hlt
      linarith
    · have hr := reverse_length Y n (n + 1 - j) h2 (by omega)
      have hA := hne n (by simp; omega)
      have hB := hne (n + 1 - j - 1) (by simp; omega)
      have e : ((n + 1 - j - 1 : ℕ) : ℤ) = ((n + 1 - j : ℕ) : ℤ) - 1 := by omega
      rw [e] at hB
      have hr' : ((window Y ((n + 1 - j : ℕ) : ℤ) (n : ℤ)).length : ℝ) ≤
          ((window Y 1 (n : ℤ)).length : ℝ) +
            ((window Y 1 (((n + 1 - j : ℕ) : ℤ) - 1)).length : ℝ) := by
        exact_mod_cast hr
      linarith
  calc _ ≤ mu p (Sheffield.Proved.VC.shiftBy (-((n : ℤ) + 1)) ⁻¹' F) := measure_mono hsub
    _ ≤ mu p F := (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage_le F
    _ ≤ _ := hwl a ha n hn

end FK2
end GMS
