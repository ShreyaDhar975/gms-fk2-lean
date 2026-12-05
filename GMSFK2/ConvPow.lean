import GMSFK2.JHFinite
import GMSFK2.Parity

/-!
# Convolution powers on `ℕ × ℤ`, and `(J_m^H, L_m^H)` as an iid sum

`convPow ν m` is the law of the sum of `m` iid `ν`-distributed vectors in `ℕ × ℤ`.
`qJL_eq_convPow`: `P(J_m^H = k, L_m^H = l) = convPow ν m (k, l)` with `ν = law(J_1^H, L_1^H)`.
`integral_JLpair`: `E F(J_m^H, L_m^H) = ∑ convPow ν m z · F z`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- Convolution powers of a measure (given by its masses) on `ℕ × ℤ`. -/
def convPow (ν : ℕ × ℤ → ℝ≥0∞) : ℕ → ℕ × ℤ → ℝ≥0∞
  | 0 => fun z => if z = (0, 0) then 1 else 0
  | m + 1 => fun z => ∑ j ∈ Finset.range (z.1 + 1), ∑' l' : ℤ,
      convPow ν m (j, l') * ν (z.1 - j, z.2 - l')

lemma convPow_one (ν : ℕ × ℤ → ℝ≥0∞) (z : ℕ × ℤ) : convPow ν 1 z = ν z := by
  simp only [convPow]
  rw [Finset.sum_eq_single 0]
  · rw [tsum_eq_single 0]
    · simp
    · intro l hl; simp [hl]
  · intro j _ hj; simp [hj]
  · intro h; simp at h

/-- The law of `(J_1^H, L_1^H)`. -/
def nuJL (p : unitInterval) (z : ℕ × ℤ) : ℝ≥0∞ := qJL p 1 z.1 z.2

lemma qJL_zero (p : unitInterval) (m : ℕ) (l : ℤ) : qJL p m 0 l = 0 := by
  have : EJL m 0 l = ∅ := by
    ext X; simp only [EJL, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, -⟩; omega
  simp [qJL, this]

theorem qJL_eq_convPow (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (z : ℕ × ℤ) :
    qJL p m z.1 z.2 = convPow (nuJL p) m z := by
  induction m generalizing z with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; rw [convPow_one]; rfl
    · obtain ⟨K, L⟩ := z
      rw [qJL_succ p hpos]
      simp only [convPow]
      rw [← Finset.sum_subset (s₁ := Finset.Ico 1 K) (s₂ := Finset.range (K + 1))]
      · refine Finset.sum_congr rfl fun j _ => tsum_congr fun l' => ?_
        rw [← ih hpos (j, l')]; rfl
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro j hj hj'
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj'
        refine tsum_eq_zero_iff.2 fun l' => ?_
        rcases hj' with h | h
        · have : j = 0 := by omega
          subst this
          rw [← ih hpos (0, l')]; simp [qJL_zero]
        · have : K - j = 0 := by omega
          simp only [nuJL, this, qJL_zero, mul_zero]

lemma measurable_JHLH (m : ℕ) : Measurable fun X => (JH X m, LH X m) :=
  (measurable_JH m).prodMk (measurable_LH m)

lemma mu_JHLH_singleton (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (hLC : Imported.LevelCross)
    (C : Coupling p) (z : ℕ × ℤ) :
    (mu p).map (fun X => (JH X m, LH X m)) {z} = convPow (nuJL p) m z := by
  rw [Measure.map_apply (measurable_JHLH m) (measurableSet_singleton z), ← qJL_eq_convPow p hm]
  -- `JH = 0` has probability `0`
  have hHJ : mu p (HJ m)ᶜ = 0 := by
    have hHJ' : HJ m = (fun X => JH X m) ⁻¹' Set.Ici 1 := rfl
    rw [measure_compl (hHJ' ▸ (measurable_JH m) measurableSet_Ici) (measure_ne_top _ _),
      mu_HJ_pow p hm, mu_HJ_one hLC C, one_pow, measure_univ, tsub_self]
  apply le_antisymm
  · calc mu p ((fun X => (JH X m, LH X m)) ⁻¹' {z}) ≤ mu p (EJL m z.1 z.2 ∪ (HJ m)ᶜ) := by
          refine measure_mono fun X hX => ?_
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hX
          by_cases h : 1 ≤ JH X m
          · left; exact ⟨h, by rw [← hX], by rw [← hX]⟩
          · right; exact h
      _ ≤ mu p (EJL m z.1 z.2) + mu p (HJ m)ᶜ := measure_union_le _ _
      _ = qJL p m z.1 z.2 := by rw [hHJ, add_zero]; rfl
  · refine measure_mono fun X hX => ?_
    obtain ⟨-, h2, h3⟩ := hX
    simp only [Set.mem_preimage, Set.mem_singleton_iff, h2, h3]

/-- **`E F(J_m^H, L_m^H)` as a convolution sum.** -/
theorem integral_JHLH (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (hLC : Imported.LevelCross)
    (C : Coupling p) (F : ℕ × ℤ → ℝ) (hF : ∃ M, ∀ z, |F z| ≤ M) :
    ∫ X, F (JH X m, LH X m) ∂(mu p) = ∑' z, (convPow (nuJL p) m z).toReal * F z := by
  obtain ⟨M, hM⟩ := hF
  rw [← integral_map (measurable_JHLH m).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable]
  rw [integral_countable (Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable M
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM z))]
  refine tsum_congr fun z => ?_
  rw [measureReal_def, mu_JHLH_singleton p hm hLC C z, smul_eq_mul]

end FK2
end GMS
