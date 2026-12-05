import GMSFK2.ItConv

/-!
# `Ĩ_m^H` versus the forward walk

On `{Y has no F}`, `N_H(X(1,i)) = 0` whenever `d_H(i) ≤ d_H(j)` for all `j ≤ i`
(`NHf_zero_of_min`, forward Lindley). In particular every first hitting time of a new minimum
level is a renewal time. So `Ĩ_m^H ≤ H_{−m}`, the first time `d_H` reaches `−m`
(`It_le_of_hit`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

lemma NHf_zero_of_min {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (i : ℕ)
    (h : ∀ j ≤ i, dB X .H i ≤ dB X .H j) : NHf X i = 0 := by
  unfold NHf
  rw [cB_window_Y]
  have hl := lindley .H (segment (Y X) 1 ((1 : ℤ) + i - 1)) (flex_not_mem_seg X hX _ _) 0 le_rfl
    fun k hk => by
      rw [length_seg] at hk
      rw [sum_drop_seg X .H 1 i k hk]
      have := h k hk
      rw [show (1 : ℤ) + i - 1 = i by ring, show (1 : ℤ) + k - 1 = k by ring]
      linarith
  rw [show (1 : ℤ) + i - 1 = i by ring] at hl
  exact_mod_cast le_antisymm (by exact_mod_cast hl) (Nat.zero_le _)

lemma dB_zero (X : Seq) (b : Burger) : dB X b 0 = 0 := by simp [dB, walk]

lemma dB_step (X : Seq) (b : Burger) (k : ℕ) : |dB X b (k + 1) - dB X b k| ≤ 1 := by
  have h := Sheffield.Proved.IS.walk_succ (fun i => val b (Y X i)) k
  simp only [dB] at h ⊢
  rw [h, add_sub_cancel_left]
  generalize Y X ((k : ℤ) + 1) = s
  rcases s with b' | b' | _
  · rw [val_burger]; split_ifs <;> simp
  · rw [val_order]; split_ifs <;> simp
  · rw [val_flex]; simp

/-- First hitting time of level `−ℓ` (for `ℓ ≥ 1`) is a renewal time. -/
lemma first_hit_renewal {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {ℓ : ℕ} (h : ∃ k : ℕ, dB X .H k ≤ -(ℓ : ℤ)) :
    NHf X (Nat.find h) = 0 ∧ dB X .H (Nat.find h) = -(ℓ : ℤ) := by
  set T := Nat.find h
  have hT : dB X .H T ≤ -(ℓ : ℤ) := Nat.find_spec h
  have hb : ∀ j < T, -(ℓ : ℤ) < dB X .H j := fun j hj => lt_of_not_ge (Nat.find_min h hj)
  have heq : dB X .H T = -(ℓ : ℤ) ∨ T = 0 := by
    rcases Nat.eq_zero_or_pos T with h0 | hpos
    · right; exact h0
    · left
      obtain ⟨j, hj⟩ : ∃ j, T = j + 1 := ⟨T - 1, by omega⟩
      have := abs_le.1 (dB_step X .H j)
      have := hb j (by omega)
      rw [hj] at hT ⊢; push_cast at *; omega
  have hval : dB X .H T = -(ℓ : ℤ) := by
    rcases heq with h' | h'
    · exact h'
    · rw [h', Nat.cast_zero, dB_zero] at hT
      rw [h', Nat.cast_zero, dB_zero]; omega
  refine ⟨NHf_zero_of_min hX T fun j hj => ?_, hval⟩
  rcases hj.lt_or_eq with h' | h'
  · rw [hval]; exact (hb j h').le
  · rw [h']

/-- **`Ĩ_m^H ≤ H_{−m}`.** -/
theorem It_le_of_hit {X : Seq} (hX : ∀ k, Y X k ≠ .flex) :
    ∀ (m : ℕ) (k : ℕ), dB X .H k ≤ -(m : ℤ) → (m = 0 ∨ 1 ≤ It X m) ∧ It X m ≤ k := by
  intro m
  induction m with
  | zero => intro k _; exact ⟨Or.inl rfl, Nat.zero_le _⟩
  | succ m ih =>
    intro k hk
    have hex : ∃ k : ℕ, dB X .H k ≤ -((m + 1 : ℕ) : ℤ) := ⟨k, hk⟩
    obtain ⟨hTr, hTv⟩ := first_hit_renewal hX hex
    set T := Nat.find hex
    have hTk : T ≤ k := Nat.find_min' hex hk
    have hT1 : 1 ≤ T := by
      by_contra h0; push Not at h0
      have : T = 0 := by omega
      rw [this, Nat.cast_zero, dB_zero] at hTv; omega
    obtain ⟨j, hj⟩ : ∃ j, T = j + 1 := ⟨T - 1, by omega⟩
    -- level `−m` is reached strictly before `T`
    have hm : dB X .H j ≤ -(m : ℤ) := by
      have hb : -((m + 1 : ℕ) : ℤ) < dB X .H j := lt_of_not_ge (Nat.find_min hex (by omega))
      have := abs_le.1 (dB_step X .H j)
      rw [hj] at hTv
      push_cast at *; omega
    obtain ⟨hv, hle⟩ := ih j hm
    have hlt : It X m < T := by omega
    -- `It X (m+1)` is the least renewal after `It X m`, and `T` is one
    have hex2 : ∃ i, It X m < i ∧ NHf X i = 0 := ⟨T, hlt, hTr⟩
    have hg : ¬ (m ≠ 0 ∧ It X m = 0) := by omega
    have hdef : It X (m + 1) = Nat.find hex2 := by simp only [It, if_neg hg, dif_pos hex2]
    have h1 := (Nat.find_spec hex2).1
    refine ⟨Or.inr (by rw [hdef]; omega), ?_⟩
    rw [hdef]
    exact (Nat.find_min' hex2 ⟨hlt, hTr⟩).trans hTk

end FK2
end GMS
