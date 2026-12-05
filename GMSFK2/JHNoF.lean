import GMSFK2.JHWalk

/-!
# `X(−J_m^H, −1)` has no flexible orders, and `L_m^H` as a walk value

* `cF_JH_window`: `X(−J_m^H, −1)` contains no `F` (the hamburger added at time `−J_m^H` would fill
  the leftmost `F` order otherwise).
* `LH_eq_RW`: on `{Y has no F}`, `L_m^H = RW X .C (J_m^H)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- Folding orders never adds `F`'s beyond those folded in. -/
lemma foldl_fill_cF (os : List Demand) : ∀ s : Reduced,
    (os.foldl Reduced.fill s).orders.count .flex ≤ s.orders.count .flex + os.count .flex := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq]
    refine (ih _).trans ?_
    rcases GMS.fill_cases s o with ⟨ho, -⟩ | ⟨s', ho⟩
    · rw [ho]; simp only [List.count_append, List.count_singleton]
      split_ifs <;> simp_all; omega
    · rw [ho]; dsimp only; split_ifs <;> omega

/-- A single `b`-burger is eaten by the first `F` (or `b`-order). -/
lemma foldl_single_flex (b : Burger) (os : List Demand) (hos : Demand.flex ∈ os) :
    ∀ ords : List Demand, (os.foldl Reduced.fill ⟨ords, [b]⟩).burgers = [] := by
  induction os with
  | nil => simp at hos
  | cons o os ih =>
    intro ords
    simp only [List.foldl_cons]
    by_cases hfill : o.fills b = true
    · have hr : (Reduced.fill ⟨ords, [b]⟩ o).burgers = [] := by
        simp [Reduced.fill, extractLast, hfill]
      have := foldl_fill_burgers os (Reduced.fill ⟨ords, [b]⟩ o)
      rw [hr, List.length_nil] at this
      exact List.length_eq_zero_iff.1 (by omega)
    · have ho : o ≠ .flex := by rintro rfl; simp [Demand.fills] at hfill
      have hos' : Demand.flex ∈ os := by
        rcases List.mem_cons.1 hos with h | h
        · exact absurd h.symm ho
        · exact h
      have hr : Reduced.fill ⟨ords, [b]⟩ o = ⟨ords ++ [o], [b]⟩ := by
        simp [Reduced.fill, extractLast, hfill]
      rw [hr]
      exact ih hos' _

lemma NH_zero (X : Seq) : NH X 0 = 0 := by
  simp [NH, window, cB, Sheffield.segment, reduce, Reduced.empty]

/-- `NH X (j+1) ≤ NH X j + 1`, and `X(−j−1, −1) = reduce (X_{−j−1} :: X(−j, −1))`. -/
lemma win_cons (X : Seq) (j : ℕ) :
    window X (-((j + 1 : ℕ) : ℤ)) (-1) =
      reduce (segment X (-((j + 1 : ℕ) : ℤ)) (-((j + 1 : ℕ) : ℤ)) ++ segment X (-(j : ℤ)) (-1)) := by
  unfold window
  rw [Sheffield.Proved.segment_append X _ (-((j + 1 : ℕ) : ℤ)) (-1) (by omega) (by omega)]
  congr 3; push_cast; ring

/-- **`X(−J_m^H, −1)` contains no flexible order.** -/
theorem cF_JH_window (X : Seq) {m : ℕ} (hm : 1 ≤ m) (hex : ∃ j, 1 ≤ j ∧ NH X j = m) :
    cF (window X (-(JH X m : ℤ)) (-1)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := JH_spec hex
  set J := JH X m
  obtain ⟨j, hj⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  -- `NH X j < m`
  have hprev : NH X j < m := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0; rw [NH_zero]; omega
    · have hne := h3 j hjpos (by omega)
      have hmono : NH X j ≤ NH X J := by
        unfold NH
        rw [hj, win_cons X j]
        exact cB_le_uv _ _ .H
      omega
  set u := segment X (-((j + 1 : ℕ) : ℤ)) (-((j + 1 : ℕ) : ℤ))
  set v := segment X (-(j : ℤ)) (-1)
  have hw : window X (-(J : ℤ)) (-1) = reduce (u ++ v) := by rw [hj]; exact win_cons X j
  have hNJ : cB (reduce (u ++ v)) .H = m := by rw [← hw]; exact h2
  have hNj : cB (reduce v) .H = NH X j := rfl
  rw [hw]
  -- the burger contribution of `u`
  have huv := reduce_uv u v
  have hsplit : cB (reduce (u ++ v)) .H =
      cB ((reduce v).orders.foldl Reduced.fill (reduce u)) .H + cB (reduce v) .H := by
    rw [huv]; simp [cB, List.count_append]
  have hpos : 0 < cB ((reduce v).orders.foldl Reduced.fill (reduce u)) .H := by omega
  -- `u` is a single symbol
  have hu : u = [X (-((j + 1 : ℕ) : ℤ))] := by
    simp only [u]
    rw [Sheffield.Proved.segment_eq_range]
    simp
  -- it is an `H` burger
  have hred_u : reduce u = ⟨[], [.H]⟩ := by
    rw [hu] at hpos ⊢
    generalize X (-((j + 1 : ℕ) : ℤ)) = s at hpos ⊢
    rcases s with b' | b' | _
    · cases b'
      · exfalso
        have : reduce [Sym.burger .C] = ⟨[], [.C]⟩ := rfl
        rw [this] at hpos
        have := foldA .H (reduce v).orders ⟨[], [.C]⟩
        have h0 : cB (⟨[], [.C]⟩ : Reduced) .H = 0 := rfl
        rw [h0] at this
        omega
      · rfl
    · exfalso
      have hz : cB (reduce [Sym.order b']) .H = 0 := by
        cases b' <;> simp [reduce, Reduced.step, Reduced.fill, extractLast, Reduced.empty, cB]
      have := foldl_fill_burgers (reduce v).orders (reduce [Sym.order b'])
      have hb0 : (reduce [Sym.order b']).burgers = [] := by
        cases b' <;> simp [reduce, Reduced.step, Reduced.fill, extractLast, Reduced.empty]
      rw [hb0, List.length_nil] at this
      have := List.count_le_length (a := Burger.H)
        (l := ((reduce v).orders.foldl Reduced.fill (reduce [Sym.order b'])).burgers)
      unfold cB at hpos
      omega
    · exfalso
      have hb0 : (reduce [Sym.flex]).burgers = [] := by
        simp [reduce, Reduced.step, Reduced.fill, extractLast, Reduced.empty]
      have := foldl_fill_burgers (reduce v).orders (reduce [Sym.flex])
      rw [hb0, List.length_nil] at this
      have := List.count_le_length (a := Burger.H)
        (l := ((reduce v).orders.foldl Reduced.fill (reduce [Sym.flex])).burgers)
      unfold cB at hpos
      omega
  -- `v` has no `F` order
  have hvF : (reduce v).orders.count .flex = 0 := by
    by_contra hc
    have hmem : Demand.flex ∈ (reduce v).orders := List.count_pos_iff.1 (by omega)
    have := foldl_single_flex .H (reduce v).orders hmem []
    rw [hred_u] at hpos
    simp [cB, this] at hpos
  -- conclude
  have := foldl_fill_cF (reduce v).orders (reduce u)
  rw [hred_u, hvF] at this
  simp only [List.count_nil, zero_add, nonpos_iff_eq_zero] at this
  unfold cF
  rw [huv]
  rw [hred_u]
  exact this

/-- **`L_m^H` is the reversed `d^*`-walk at `J_m^H`.** -/
theorem LH_eq_RW {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m)
    (hex : ∃ j, 1 ≤ j ∧ NH X j = m) : LH X m = RW X .C (JH X m) := by
  have hF := cF_JH_window X hm hex
  set J := JH X m
  have h1 := cO_window_le_Y X (-(J : ℤ)) (-1) .C
  have h2 := cO_Y_le_window X (-(J : ℤ)) (-1) .C
  rw [hF, add_zero] at h2
  have hO : cO (reduce (segment (Y X) (-(J : ℤ)) (-1))) .C = cO (window X (-(J : ℤ)) (-1)) .C :=
    le_antisymm h2 h1
  have hB := cB_window_Y X (-(J : ℤ)) (-1) .C
  have hs := cB_sub_cO .C (segment (Y X) (-(J : ℤ)) (-(J : ℤ) + J - 1))
    (flex_not_mem_seg X hX _ _)
  rw [sum_seg] at hs
  rw [show -(J : ℤ) + J - 1 = -1 by ring] at hs
  simp only [LH, RW]
  rw [hB, ← hO]
  rw [show -(J : ℤ) - 1 = -1 - (J : ℤ) by ring] at hs
  exact hs

end FK2
end GMS
