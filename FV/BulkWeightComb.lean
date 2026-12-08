import FV.BulkShield

/-!
# FV §14, eq. `bulk-local-weight`: combinatorial inputs

* `fvf_w_len_par`: cancellation parity, `|X(-j,-1)| ≡ j (mod 2)`.
* `fvf_w_H_succ`: `H_j ≤ H_{j+1} + 1`.
* `fvf_w_hist`: on a history satisfying `fvf_ShieldHyp` (with `r < N`, `t ≥ 1/2`):
  `H_r = k`, `1 ≤ r`, no burgers, and `r ≡ H_r + C_r + F_r (mod 2)`.
* `fvf_w_LH_le`: on the event of the shielding identity, `L ≤ B` (signed cheeseburger count is at
  most the number of cheeseburgers).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open GMS.XA GMS.FK2
open scoped Classical

noncomputable section

namespace FV

lemma fvf_w_len_count (l : List Demand) :
    l.length = l.count (.ord .H) + l.count (.ord .C) + l.count .flex := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with (_ | _) | _ <;> simp [ih] <;> omega

lemma fvf_w_stepLeft_len (s : Sym) (r : Reduced) :
    (Reduced.stepLeft s r).length % 2 = (r.length + 1) % 2 := by
  unfold Reduced.length
  rcases s with b | b | _
  · simp only [Reduced.stepLeft]
    split
    · rename_i x os' h
      obtain ⟨u, v, h1, h2, -, -⟩ := extractFirst_spec _ _ _ _ h
      simp only [h1, h2, List.length_append, List.length_cons]
      omega
    · simp only [List.length_cons]; omega
  · simp only [Reduced.stepLeft, List.length_cons]; omega
  · simp only [Reduced.stepLeft, List.length_cons]; omega

/-- **Cancellation parity**: `|X(-j,-1)| ≡ j (mod 2)`. -/
lemma fvf_w_len_par (X : Seq) (j : ℕ) : (fvf_W X j).length % 2 = j % 2 := by
  induction j with
  | zero => rw [fvf_W_zero]; rfl
  | succ j ih => rw [fvf_W_succ, fvf_w_stepLeft_len]; omega

lemma fvf_w_H_succ (X : Seq) (j : ℕ) : fvf_H X j ≤ fvf_H X (j + 1) + 1 := by
  unfold fvf_H cO
  rw [fvf_W_succ]
  rcases X (-((j + 1 : ℕ) : ℤ)) with b | b | _
  · simp only [Reduced.stepLeft]
    split
    · rename_i x os' h
      have := fvf_count_extract h (.ord .H)
      dsimp only
      split_ifs at this <;> omega
    · exact Nat.le_succ _
  · simp only [Reduced.stepLeft, List.count_cons]; omega
  · simp only [Reduced.stepLeft, List.count_cons]; omega

/-- The history facts used for eq. `bulk-local-weight`. -/
lemma fvf_w_hist {N : ℕ} {t R b α ν : ℝ} {r : ℕ} {X : Seq} (ht : 1 / 2 ≤ t) (hrN : r < N)
    (h : fvf_ShieldHyp N t R b α ν r X) :
    fvf_H X r = fvf_k N α ∧ 1 ≤ r ∧ (fvf_W X r).burgers = [] ∧
      r % 2 = (fvf_H X r + fvf_C X r + fvf_F X r) % 2 := by
  obtain ⟨hG, hρ, hJ, -, -⟩ := h
  set m := fvf_m N t with hm
  set k := fvf_k N α with hk
  obtain ⟨-, -, -, hmin, -, -⟩ := hG
  have hbr := (fvf_J_lt_iff X r).1 hJ
  have hs : fvf_rhoP X N m k r := by rw [← hρ]; exact Nat.find_spec (fvf_rhoP_ex X N m k)
  have hmin' : ∀ j < r, ¬ fvf_rhoP X N m k j := by
    intro j hj; rw [← hρ] at hj; exact Nat.find_min _ hj
  have hfl : ⌊(1 - t) * N⌋₊ ≤ m :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))
  have hHm := hmin m hfl le_rfl
  have hbur0 : ∀ j, 1 ≤ j → j ≤ r → (fvf_W X j).burgers = [] := hbr
  obtain ⟨hmr, hHr⟩ : m ≤ r ∧ fvf_H X r ≤ k := by
    rcases hs with h | h | ⟨h1, h⟩
    · omega
    · exact h
    · exact absurd (hbr r h1 le_rfl) h
  have hmr' : m < r := by
    rcases Nat.lt_or_ge m r with h | h
    · exact h
    · have : r = m := le_antisymm h hmr
      subst this; omega
  have hr1 : 1 ≤ r := by omega
  have hprev := hmin' (r - 1) (by omega)
  have hHp : k < fvf_H X (r - 1) := by
    by_contra hc
    exact hprev (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hstep := fvf_w_H_succ X (r - 1)
  rw [show r - 1 + 1 = r by omega] at hstep
  have hb := hbr r hr1 le_rfl
  refine ⟨by omega, hr1, hb, ?_⟩
  have hp := fvf_w_len_par X r
  unfold Reduced.length at hp
  rw [hb, fvf_w_len_count] at hp
  unfold fvf_H fvf_C fvf_F cO cF
  simp only [List.length_nil, add_zero] at hp
  omega

/-- On the event of the shielding identity, `L_o^H ≤ N_C(X(-J_o^H,-1))`. -/
lemma fvf_w_LH_le (X : Seq) (o : ℕ) : LH X o ≤ (NC X (JH X o) : ℤ) := by
  unfold LH NC; omega

end FV
