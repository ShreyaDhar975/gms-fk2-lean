import FV.LargeBlockAmpGen
import FV.LargeBlockLocalDefs

/-!
# FV §10: amplification for the local loop event (Lemma `lem:lb-amplification`, l.4138-4168)

Specialization of `fvl_a_amp`/`fvl_a_amp_Q` (FV/LargeBlockAmpGen.lean) to
`G r X k s t := fvl_A X k s t r a b`, whose block count is `fvl_nGood X s r a b`.
Locality of `fvl_A` under `AllM` and the Lemma-39 bound (`lem:lb-local`) are hypotheses.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.LP
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

/-- The local loop event as a generic block predicate (scale `r` first). -/
def fvl_a_GA (a b : ℝ) : ℕ → Seq → ℤ → ℤ → ℤ → Prop := fun r X k s t => fvl_A X k s t r a b

lemma fvl_a_cnt_GA (a b : ℝ) (X : Seq) (s : ℤ) (r : ℕ) :
    fvl_a_cnt (fvl_a_GA a b) X s r = fvl_nGood X s r a b := rfl

/-- `#S_n`: the number of good positions over the full blocks of length `r_n`. -/
def fvl_a_SA (ξ : ℝ) (n : ℕ) (a b : ℝ) (X : Seq) : ℕ :=
  ∑ j ∈ Finset.range (fvl_a_nb ξ n), fvl_nGood X (1 + (j : ℤ) * fvl_a_rn ξ n) (fvl_a_rn ξ n) a b

lemma fvl_a_SA_eq (ξ : ℝ) (n : ℕ) (a b : ℝ) (X : Seq) :
    fvl_a_SA ξ n a b X = fvl_a_S (fvl_a_GA a b) ξ n X := rfl

/-- **Lemma `lem:lb-amplification`, unconditioned part**, for the local loop event. -/
theorem fvl_a_amp_A (p : unitInterval) (a b : ℝ)
    (hloc : fvl_a_Local (fvl_a_GA a b))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r₀ : ℕ)
    (hL : ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - u) ≤ mu p {X | (1 - u) * r ≤ (fvl_nGood X s r a b : ℝ)})
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      mu p {X | (fvl_a_SA ξ n a b X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)} ≤
        ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ (1 - ξ))) :=
  fvl_a_amp p (fvl_a_GA a b) hloc hu0 hu1 r₀ hL hξ0 hξ1

/-- **Lemma `lem:lb-amplification`, part under `Q_n`**, for the local loop event, given a
polynomial lower bound on `P[E_n]` (see `fvl_a_poly_of_empty` for deriving it from
`GMS.FK2.thm_empty_prob`). -/
theorem fvl_a_amp_A_Q (p : unitInterval) (a b : ℝ)
    (hloc : fvl_a_Local (fvl_a_GA a b))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r₀ : ℕ)
    (hL : ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - u) ≤ mu p {X | (1 - u) * r ≤ (fvl_nGood X s r a b : ℝ)})
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hE : ∃ κ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-κ) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal)
    (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      mu p (GMS.FK2.EmptyEvent n ∩
          {X | (fvl_a_SA ξ n a b X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)})
        ≤ ENNReal.ofReal ((n : ℝ) ^ (-A)) * mu p (GMS.FK2.EmptyEvent n) :=
  fvl_a_amp_Q p (fvl_a_GA a b) hloc hu0 hu1 r₀ hL hξ0 hξ1 hE A

/-- The `Q_n` part with the polynomial lower bound taken in the conclusion form of
`GMS.FK2.thm_empty_prob`. -/
theorem fvl_a_amp_A_Q' (p : unitInterval) (a b : ℝ)
    (hloc : fvl_a_Local (fvl_a_GA a b))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r₀ : ℕ)
    (hL : ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - u) ≤ mu p {X | (1 - u) * r ≤ (fvl_nGood X s r a b : ℝ)})
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (μ : ℝ)
    (hemp : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (-1 - 2 * μ - ε) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal ∧
        (mu p (GMS.FK2.EmptyEvent n)).toReal ≤ (n : ℝ) ^ (-1 - 2 * μ + ε))
    (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      mu p (GMS.FK2.EmptyEvent n ∩
          {X | (fvl_a_SA ξ n a b X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)})
        ≤ ENNReal.ofReal ((n : ℝ) ^ (-A)) * mu p (GMS.FK2.EmptyEvent n) :=
  fvl_a_amp_A_Q p a b hloc hu0 hu1 r₀ hL hξ0 hξ1 (fvl_a_poly_of_empty p μ _ hemp) A

end FV
