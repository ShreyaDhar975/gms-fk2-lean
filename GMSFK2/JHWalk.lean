import GMSFK2.Basic

/-!
# `J_m^H` as a hitting time of the reversed walk

Deterministic facts behind Lemma `prop-J^H-law`, on the full-measure event that `Y` has no `F`:
* `RW X b k = d_b(−1) − d_b(−1−k)` is the `b`-coordinate of the walk read backward from `−1`.
* `NH X j = max_{i ≤ j} RW X .H i` (`NH_ge_RW`, `NH_le_of_RW`): the hamburger count of
  `X(−j,−1)` is the running maximum of the reversed walk (Lindley).
* `JH_eq_hit`: for `m ≥ 1`, `J_m^H` is the first time `RW X .H` hits `m`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- `d_b(−1) − d_b(−1−k)`: the walk read backward from `−1`. -/
def RW (X : Seq) (b : Burger) (k : ℕ) : ℤ := dB X b (-1) - dB X b (-1 - (k : ℤ))

lemma RW_zero (X : Seq) (b : Burger) : RW X b 0 = 0 := by simp [RW]

/-- Suffix sums are at most the burger count (`F`-free words). -/
lemma sum_drop_le_cB (b : Burger) (w : List Sym) (hw : Sym.flex ∉ w) (k : ℕ) :
    ((w.drop k).map (val b)).sum ≤ (cB (reduce w) b : ℤ) := by
  have h1 := cB_sub_cO b (w.drop k) (fun h => hw (List.mem_of_mem_drop h))
  have h2 := cB_le_uv (w.take k) (w.drop k) b
  rw [List.take_append_drop] at h2
  have h3 : (0 : ℤ) ≤ cO (reduce (w.drop k)) b := Int.natCast_nonneg _
  have h2' : (cB (reduce (w.drop k)) b : ℤ) ≤ cB (reduce w) b := by exact_mod_cast h2
  linarith

section walk

variable {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
include hX

lemma cB_win_neg (b : Burger) (j : ℕ) :
    cB (window X (-(j : ℤ)) (-1)) b = cB (reduce (segment (Y X) (-(j : ℤ)) (-(j : ℤ) + j - 1))) b := by
  rw [show -(j : ℤ) + j - 1 = -1 by ring]
  exact cB_window_Y X _ _ b

/-- `RW X b i ≤ N_b(X(−j,−1))` for `i ≤ j`. -/
theorem RW_le_cB (b : Burger) {i j : ℕ} (hij : i ≤ j) :
    RW X b i ≤ (cB (window X (-(j : ℤ)) (-1)) b : ℤ) := by
  rw [cB_win_neg hX b j]
  have h := sum_drop_le_cB b (segment (Y X) (-(j : ℤ)) (-(j : ℤ) + j - 1))
    (flex_not_mem_seg X hX (-(j : ℤ)) (-(j : ℤ) + j - 1)) (j - i)
  rw [sum_drop_seg X b (-(j : ℤ)) j (j - i) (by omega)] at h
  refine le_trans (le_of_eq ?_) h
  simp only [RW]
  congr 2
  · ring
  · push_cast [Nat.cast_sub hij]; ring

/-- If `RW X b i ≤ a` for all `i ≤ j` (`a ≥ 0`), then `N_b(X(−j,−1)) ≤ a`. -/
theorem cB_le_of_RW (b : Burger) (j : ℕ) (a : ℤ) (ha : 0 ≤ a) (h : ∀ i ≤ j, RW X b i ≤ a) :
    (cB (window X (-(j : ℤ)) (-1)) b : ℤ) ≤ a := by
  rw [cB_win_neg hX b j]
  refine lindley b _ (flex_not_mem_seg X hX _ _) a ha fun k hk => ?_
  rw [length_seg] at hk
  rw [sum_drop_seg X b (-(j : ℤ)) j k hk]
  have := h (j - k) (by omega)
  refine le_trans (le_of_eq ?_) this
  simp only [RW]
  congr 2
  · ring
  · push_cast [Nat.cast_sub hk]; ring

end walk

/-- Steps of the reversed walk are in `{−1, 0, 1}`. -/
lemma RW_step (X : Seq) (b : Burger) (k : ℕ) : |RW X b (k + 1) - RW X b k| ≤ 1 := by
  have h := Sheffield.Proved.IS.walk_succ (fun i => val b (Y X i)) (-1 - (k : ℤ) - 1)
  rw [show -1 - (k : ℤ) - 1 + 1 = -1 - (k : ℤ) by ring] at h
  have e : RW X b (k + 1) - RW X b k = val b (Y X (-1 - (k : ℤ))) := by
    simp only [RW, dB]
    rw [show -1 - ((k + 1 : ℕ) : ℤ) = -1 - (k : ℤ) - 1 by push_cast; ring, h]; ring
  rw [e]
  generalize Y X (-1 - (k : ℤ)) = s
  rcases s with b' | b' | _
  · rw [val_burger]; split_ifs <;> simp
  · rw [val_order]; split_ifs <;> simp
  · rw [val_flex]; simp

/-- Discrete intermediate values. -/
lemma exists_eq_of_unit_steps (f : ℕ → ℤ) (hf : ∀ k, |f (k + 1) - f k| ≤ 1) {m : ℤ} :
    ∀ n, f 0 ≤ m → m ≤ f n → ∃ i ≤ n, f i = m := by
  intro n
  induction n with
  | zero => intro h0 h1; exact ⟨0, le_rfl, le_antisymm h0 h1⟩
  | succ n ih =>
    intro h0 h1
    by_cases hn : m ≤ f n
    · obtain ⟨i, hi, hfi⟩ := ih h0 hn
      exact ⟨i, by omega, hfi⟩
    · push Not at hn
      have := abs_le.1 (hf n)
      exact ⟨n + 1, le_rfl, by omega⟩

/-- **`J_m^H` is a hitting time.** On `{Y has no F}`, for `m ≥ 1`, if the reversed walk hits `m`,
then `J_m^H` is its first hitting time of `m`. -/
theorem JH_eq_hit {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m)
    (hex : ∃ j, RW X .H j = m) :
    JH X m = Nat.find hex := by
  set T := Nat.find hex
  have hT : RW X .H T = m := Nat.find_spec hex
  have hbelow : ∀ i, i < T → RW X .H i < m := by
    intro i hi
    by_contra hc
    push Not at hc
    obtain ⟨i', hi', hfi'⟩ := exists_eq_of_unit_steps (RW X .H) (RW_step X .H) i
      (by rw [RW_zero]; exact_mod_cast (Nat.zero_le m)) hc
    exact Nat.find_min hex (lt_of_le_of_lt hi' hi) hfi'
  have hT1 : 1 ≤ T := by
    by_contra h0
    push Not at h0
    have : T = 0 := by omega
    rw [this, RW_zero] at hT
    omega
  -- `NH X T = m`
  have hNT : NH X T = m := by
    apply le_antisymm
    · have := cB_le_of_RW hX .H T m (by positivity) fun i hi => by
        rcases hi.lt_or_eq with h | h
        · exact (hbelow i h).le
        · rw [h, hT]
      unfold NH; exact_mod_cast this
    · have := RW_le_cB hX .H (le_refl T)
      rw [hT] at this
      unfold NH; exact_mod_cast this
  have hex' : ∃ j, 1 ≤ j ∧ NH X j = m := ⟨T, hT1, hNT⟩
  obtain ⟨h1, h2, h3⟩ := JH_spec hex'
  apply le_antisymm
  · by_contra hc
    push Not at hc
    exact h3 T hT1 hc hNT
  · by_contra hc
    push Not at hc
    have hlt : ∀ i ≤ JH X m, RW X .H i < m := fun i hi => hbelow i (lt_of_le_of_lt hi hc)
    have := cB_le_of_RW hX .H (JH X m) (m - 1) (by omega) fun i hi => by
      have := hlt i hi; omega
    unfold NH at h2
    omega

end FK2
end GMS
