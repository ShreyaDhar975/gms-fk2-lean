import FV.LargeBlockLocalMarkov
import FV.LargeBlockAmp

/-!
# FV §10, Lemma 39 (`lem:lb-local`, l.4020-4136): probabilistic part

* `FV/LargeBlockLocalShift.lean`: translation covariance of `𝒜` (`fvl_l_A_shift`) and
  monotonicity in the interval (`fvl_l_A_mono`).
* `FV/LargeBlockLocalMarkov.lean`: the counting step (l.4126-4135), translation invariance of
  `mu p` plus Markov's inequality, from the centered estimate `fvl_l_Centered`
  (eq. `lb-centered-local`, l.4120-4124), which is carried as a hypothesis.

`fvl_l_local` is in exactly the form of hypothesis `hL` of `fvl_a_amp_A` (`fvl_l_amp_A`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace FV

/-- **Lemma 39 (`lem:lb-local`), eq. `(lb-local)`**, from the centered estimate. -/
theorem fvl_l_local (p : unitInterval) (hC : fvl_l_Centered p) :
    ∀ η > 0, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - η) ≤ mu p {X | (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} :=
  fvl_l_local_of_centered p hC

/-- Lemma 39 feeds the amplification lemma (`fvl_a_amp_A`, hypothesis `hL`). -/
theorem fvl_l_amp_A (p : unitInterval) (hC : fvl_l_Centered p) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (fvl_a_Local (fvl_a_GA a b) →
      ∀ {ξ : ℝ}, 0 < ξ → ξ < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        mu p {X | (fvl_a_SA ξ n a b X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)} ≤
          ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ (1 - ξ)))) := by
  obtain ⟨a, b, ha, hb, r₀, hL⟩ := fvl_l_local p hC u hu0
  exact ⟨a, b, ha, hb, fun hloc ξ hξ0 hξ1 => fvl_a_amp_A p a b hloc hu0 hu1 r₀ hL hξ0 hξ1⟩

end FV
