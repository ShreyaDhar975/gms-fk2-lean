import FV.CompletionLowerCore

/-!
# FV result 31 (`prop:lc-lower`): probabilities of stages 2 and 3 (the support fact)

Uniform positive lower bounds for the stage-2 (hamburger record) and stage-3 (cheeseburger record)
events, obtained by summing `GMS.FK2.JH_corner_lower` over the boxes (`fve_W_box`) and the type
swap (`fve_W_mu_swap`).
-/

open Sheffield MeasureTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal

noncomputable section

namespace FV

lemma fve_W_cube_le (U : ℕ) (hU : 1 ≤ U) (c : ℝ) (hc : 0 < c) :
    c ≤ (((U + 1) * U ^ 2 : ℕ) : ℝ) * (c / (U : ℝ) ^ 3) := by
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  push_cast
  nlinarith [mul_pos hc hU0, pow_pos hU0 2]

/-- **Stage 2 has probability bounded below** (support fact, hamburger record). -/
theorem fve_W_G2_lower (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ U : ℕ, m0 ≤ U → 1 ≤ U → c ≤ (mu p (fve_W_G2 U)).toReal := by
  obtain ⟨c, hc, m0, h⟩ := JH_corner_lower hP.SC hP.LC hP.HJ hP.NA hP.Doney hp0 hp1 hP.Sup
    4 1 (by norm_num) one_pos
  refine ⟨c, hc, m0, fun U hU0 hU => ?_⟩
  have hUr : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hb := fve_W_box p U (U ^ 2) (U ^ 2) U (-((4 * U : ℕ) : ℤ)) 1 (c / (U : ℝ) ^ 3)
    (fun k l hk1 hk2 hl1 hl2 hpar => by
      refine h U hU0 k l ?_ ?_ ?_ ?_ hpar
      · have : ((U ^ 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
        push_cast at this; nlinarith
      · have : (k : ℝ) ≤ ((U ^ 2 + 2 * U ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
        push_cast at this; nlinarith
      · have : ((-((4 * U : ℕ) : ℤ) : ℤ) : ℝ) ≤ l := by exact_mod_cast hl1
        push_cast at this; linarith
      · have : (l : ℝ) ≤ ((-((4 * U : ℕ) : ℤ) + U : ℤ) : ℝ) := by exact_mod_cast hl2
        push_cast at this; linarith)
  exact (fve_W_cube_le U hU c hc).trans hb

/-- **Stage 3 has probability bounded below** (support fact, cheeseburger record, via swap). -/
theorem fve_W_G3_lower (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (C3 : ℝ) (hC3 : 1 < C3) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ U Hs : ℕ, m0 ≤ U → 1 ≤ U → ((Hs + 2 * U : ℕ) : ℝ) ≤ C3 * U →
      c ≤ (mu p (fve_W_G3 U Hs)).toReal := by
  obtain ⟨c, hc, m0, h⟩ := JH_corner_lower hP.SC hP.LC hP.HJ hP.NA hP.Doney hp0 hp1 hP.Sup
    (max C3 4) 1 (lt_of_lt_of_le hC3 (le_max_left _ _)) one_pos
  refine ⟨c, hc, m0, fun U Hs hU0 hU hHs => ?_⟩
  have hUr : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have h4 : (4 : ℝ) ≤ max C3 4 := le_max_right _ _
  have h3 : C3 ≤ max C3 4 := le_max_left _ _
  have hb := fve_W_box p U (U ^ 2) (U ^ 2) U (-((Hs + 2 * U : ℕ) : ℤ)) 1 (c / (U : ℝ) ^ 3)
    (fun k l hk1 hk2 hl1 hl2 hpar => by
      refine h U hU0 k l ?_ ?_ ?_ ?_ hpar
      · have : ((U ^ 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
        push_cast at this
        have : (U : ℝ) ^ 2 / max C3 4 ≤ (U : ℝ) ^ 2 / 1 := by
          apply div_le_div_of_nonneg_left (by positivity) one_pos; linarith
        rw [div_one] at this
        linarith
      · have : (k : ℝ) ≤ ((U ^ 2 + 2 * U ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hk2
        push_cast at this; nlinarith
      · have : ((-((Hs + 2 * U : ℕ) : ℤ) : ℤ) : ℝ) ≤ l := by exact_mod_cast hl1
        push_cast at this hHs
        nlinarith
      · have : (l : ℝ) ≤ ((-((Hs + 2 * U : ℕ) : ℤ) + U : ℤ) : ℝ) := by exact_mod_cast hl2
        push_cast at this; linarith)
  have hswap : mu p (fve_W_G3 U Hs) = mu p (fve_W_Rec U (fve_W_P3 U Hs)) :=
    fve_W_mu_swap p (fve_W_rec_depN U _ _ fve_W_boxP_le)
  rw [hswap]
  exact (fve_W_cube_le U hU c hc).trans hb

end FV
