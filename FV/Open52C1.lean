import FV.Resample
import FV.BulkShieldDefs

/-!
# FV §15 (`fvf_Core52`), part C1: combinatorics of flexible-order intervals

Source: `source/finite_volume_proof_reviewed.tex` l.5298–5330 (selection of the maximal
flexible-order interval), l.4382–4478 (§11).

* `fvqc_noncross`: flexible-order intervals are laminar: if `[a,b]` is a flexible-order
  interval (`X_b = F`, `φ(b) = a`) and a match `[a',b']` starts strictly inside `(a,b)`, then
  it also ends inside, `b' < b`. (Typed matches of different colours may cross; the flexible
  order at `b` consumes the topmost burger, which forbids crossing.)
* `fvqc_flex_match_inside`: if the reduction of `X_c ⋯ X_d` contains no flexible order, every
  flexible order in `[c,d]` is matched to a burger in `[c, i)`.
* `fvqc_Y_congr_left`, `fvqc_Y_congr_in`: locality of the resolved word `Y`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section

namespace FV

/-! ## Laminarity -/

lemma fvqc_window_burgers_of_start {X : Seq} {a' b' n : ℤ} (h : IsMatch X a' b') (h1 : a' ≤ n)
    (h2 : n < b') : (window X a' n).burgers ≠ [] := by
  obtain ⟨-, β, hβ, -, hall⟩ := h
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [fve_window_self, hβ]
    simp [reduce, Reduced.step, Reduced.empty]
  · intro he
    have := hall n hlt h2
    rw [he] at this
    cases this

lemma fvqc_flex_mid_noburger {X : Seq} {a b : ℤ} (h : IsMatch X a b) (hb : X b = .flex) :
    (window X (a + 1) (b - 1)).burgers = [] := by
  rw [isMatch_iff_cases] at h
  have hw : ∀ s ∈ (window X (a + 1) (b - 1)).toWord, ∃ c, s = .order c := by
    rcases h.2 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · rw [hb] at h2; cases h2
    · rw [hb] at h2; cases h2
    · exact fun s hs => ⟨_, h3 s hs⟩
    · exact fun s hs => ⟨_, h3 s hs⟩
  rcases hrb : (window X (a + 1) (b - 1)).burgers with _ | ⟨y, ys⟩
  · rfl
  · obtain ⟨c, hc⟩ := hw (.burger y) (by simp [Reduced.toWord, hrb])
    cases hc

/-- **Laminarity of flexible-order intervals.** -/
theorem fvqc_noncross {X : Seq} {a b a' b' : ℤ} (h : IsMatch X a b) (hb : X b = .flex)
    (h' : IsMatch X a' b') (ha : a < a') (ha' : a' < b) : b' < b := by
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le hcon with rfl | hlt
  · exact absurd (isMatch_unique_left X h h') (by omega)
  have hmid := fvqc_flex_mid_noburger h hb
  have hne := fvqc_window_burgers_of_start h' (show a' ≤ b - 1 by omega) (by omega)
  have hsplit : Sheffield.segment X (a + 1) (b - 1) =
      Sheffield.segment X (a + 1) (a' - 1) ++ Sheffield.segment X a' (b - 1) := by
    rw [segment_append X (a + 1) (a' - 1) (b - 1) (by omega) (by omega)]
    rw [show a' - 1 + 1 = a' by ring]
  have hsuf := burgers_suffix_reduce_append (Sheffield.segment X (a + 1) (a' - 1))
    (Sheffield.segment X a' (b - 1))
  rw [← hsplit] at hsuf
  change (window X a' (b - 1)).burgers <:+ (window X (a + 1) (b - 1)).burgers at hsuf
  rw [hmid] at hsuf
  exact hne (List.eq_nil_of_suffix_nil hsuf)

/-- Two flexible-order intervals sharing an interior point of `(a-1, b) ∩ (a'-1, b')` (real
point `y`, not an integer) are nested: the one with the larger right end has the smaller left
end. -/
theorem fvqc_nested {X : Seq} {a b a' b' : ℤ} (h : IsMatch X a b) (hb : X b = .flex)
    (h' : IsMatch X a' b') (hb' : X b' = .flex) {y : ℝ} (hy : ∀ k : ℤ, (k : ℝ) ≠ y)
    (h1 : (a : ℝ) - 1 ≤ y) (h2 : y ≤ b) (h1' : (a' : ℝ) - 1 ≤ y) (h2' : y ≤ b')
    (hbb : b ≤ b') : a' ≤ a := by
  by_contra hcon
  push Not at hcon
  have hy1 : (a' : ℝ) - 1 < y := lt_of_le_of_ne h1' (by have := hy (a' - 1); push_cast at this; exact this)
  have hy2 : y < b := lt_of_le_of_ne h2 (hy b).symm
  have : a' < b + 1 := by
    have : (a' : ℝ) < b + 1 := by linarith
    exact_mod_cast this
  have ha'b : a' ≠ b := by
    intro he
    obtain ⟨-, β, hβ, -⟩ := h'
    rw [he, hb] at hβ; cases hβ
  have hlt := fvqc_noncross h hb h' hcon (by omega)
  omega

/-! ## Flexible orders matched inside -/

lemma fvqc_extractLast_flex_none {l : List Burger}
    (h : extractLast (fun b : Burger => Demand.flex.fills b) l = none) : l = [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [extractLast] at h
    rcases he : extractLast (fun b : Burger => Demand.flex.fills b) l with _ | ⟨y, l'⟩
    · rw [he] at h; simp [Demand.fills] at h
    · rw [he] at h; cases h

/-- If the reduction of `X_c ⋯ X_d` contains no flexible order, every flexible order at
`i ∈ [c,d]` is matched to a burger at some `m ∈ [c, i)`. -/
theorem fvqc_flex_match_inside {X : Seq} {c d i : ℤ} (hF : Demand.flex ∉ (window X c d).orders)
    (hci : c ≤ i) (hid : i ≤ d) (hXi : X i = .flex) : ∃ m, c ≤ m ∧ m < i ∧ IsMatch X m i := by
  -- the reduction of `X_c ⋯ X_i` has no flexible order
  have hF' : Demand.flex ∉ (window X c i).orders := by
    intro hm
    apply hF
    have hpre := Gen.orders_prefix_append (Sheffield.segment X c i) (Sheffield.segment X (i + 1) d)
    rw [← segment_append X c i d (by omega) hid] at hpre
    exact hpre.subset hm
  -- hence there is a burger in `X(c, i-1)`
  have hne : (window X c (i - 1)).burgers ≠ [] := by
    intro he
    apply hF'
    unfold window
    rw [segment_snoc X c i hci, reduce_snoc, hXi]
    change Demand.flex ∈ ((reduce (Sheffield.segment X c (i - 1))).fill .flex).orders
    unfold Reduced.fill
    change (window X c (i - 1)).burgers = [] at he
    have : extractLast (Demand.flex.fills) (reduce (Sheffield.segment X c (i - 1))).burgers = none := by
      change extractLast _ (window X c (i - 1)).burgers = none
      rw [he]; rfl
    rw [this]
    simp
  have hci1 : c ≤ i - 1 := by
    by_contra hlt
    apply hne
    unfold window
    rw [show Sheffield.segment X c (i - 1) = [] by
      unfold Sheffield.segment; rw [show (i - 1 - c + 1).toNat = 0 by omega]; rfl]
    rfl
  -- the largest `m ∈ [c, i-1]` with a burger in `X(m, i-1)`
  set P : ℕ → Prop := fun k => (window X (c + k) (i - 1)).burgers ≠ [] with hP
  have hP0 : P 0 := by simp only [hP, Nat.cast_zero, add_zero]; exact hne
  set K := Nat.findGreatest P (i - 1 - c).toNat with hK
  have hPK : P K := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hKle : K ≤ (i - 1 - c).toNat := Nat.findGreatest_le _
  set m := c + (K : ℤ) with hm
  have hmi : m ≤ i - 1 := by omega
  have hnext : (window X (m + 1) (i - 1)).burgers = [] := by
    rcases eq_or_lt_of_le hmi with he | hlt
    · rw [he, show i - 1 + 1 = i by ring]
      unfold window Sheffield.segment
      rw [show (i - 1 - i + 1).toNat = 0 by omega]; rfl
    · have hn := Nat.findGreatest_is_greatest (P := P) (n := (i - 1 - c).toNat) (k := K + 1) (by omega) (by omega)
      simp only [hP, not_not] at hn
      rw [show m + 1 = c + ((K + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hn
  have hwm := IS.window_succ_left X hmi
  have hPK' : (window X m (i - 1)).burgers ≠ [] := hPK
  rw [hwm] at hPK'
  set r := window X (m + 1) (i - 1) with hr
  rcases hXm : X m with β | β | _
  · rw [hXm] at hPK'
    simp only [Reduced.stepLeft] at hPK'
    rcases hex : extractFirst (fun o : Demand => o.fills β) r.orders with _ | ⟨o, os'⟩
    · -- no order of `X(m+1, i-1)` fills `β`
      have hord : ∀ o ∈ r.orders, o.fills β = false := fun o ho =>
        extractFirst_none _ _ hex o ho
      refine ⟨m, by omega, by omega, ?_⟩
      rw [isMatch_iff_cases]
      have hw : ∀ s ∈ r.toWord, s = .order β.swap := by
        intro s hs
        simp only [Reduced.toWord, hnext, List.map_nil, List.append_nil, List.mem_map] at hs
        obtain ⟨o, ho, rfl⟩ := hs
        exact ord_ok o β (hord o ho)
      refine ⟨by omega, ?_⟩
      cases β with
      | H => exact Or.inr (Or.inr (Or.inl ⟨hXm, hXi, fun s hs => hw s hs⟩))
      | C => exact Or.inr (Or.inr (Or.inr ⟨hXm, hXi, fun s hs => hw s hs⟩))
    · rw [hex] at hPK'
      exact absurd hnext hPK'
  · rw [hXm] at hPK'
    exact absurd hnext hPK'
  · rw [hXm] at hPK'
    exact absurd hnext hPK'

/-! ## Locality of the resolved word -/

lemma fvqc_isMatch_congr_iff {X X' : Seq} {m n : ℤ} (h : ∀ i, m ≤ i → i ≤ n → X i = X' i) :
    IsMatch X m n ↔ IsMatch X' m n :=
  ⟨fve_isMatch_congr h, fve_isMatch_congr (fun i h1 h2 => (h i h1 h2).symm)⟩

/-- `Y X k` only depends on `X` on `(-∞, k]`. -/
theorem fvqc_Y_congr_left {X X' : Seq} {c : ℤ} (h : ∀ i, i ≤ c → X i = X' i) {k : ℤ}
    (hk : k ≤ c) : Y X k = Y X' k := by
  symm
  rw [Var.Y_eq_iff]
  have hY := (Var.Y_eq_iff X k (Y X k)).1 rfl
  have hk' : X' k = X k := (h k hk).symm
  rw [hk']
  have hm : ∀ m, IsMatch X m k ↔ IsMatch X' m k := fun m =>
    fvqc_isMatch_congr_iff (fun i _ hi => h i (by omega))
  rcases hY with h1 | ⟨h1, ⟨h2, h3⟩ | ⟨m, b, h2, h3, h4⟩⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, Or.inl ⟨h2, fun ⟨m, hm'⟩ => h3 ⟨m, (hm m).2 hm'⟩⟩⟩
  · refine Or.inr ⟨h1, Or.inr ⟨m, b, h2, (hm m).1 h3, ?_⟩⟩
    rw [← h m (by have := h3.1; omega)]; exact h4

/-- If `X(c,d)` has no flexible order, then on `[c,d]` the resolved word has no `F` and only
depends on `X` on `[c,d]`. -/
theorem fvqc_Y_congr_in {X X' : Seq} {c d : ℤ} (hF : Demand.flex ∉ (window X c d).orders)
    (h : ∀ i, c ≤ i → i ≤ d → X i = X' i) {k : ℤ} (hck : c ≤ k) (hkd : k ≤ d) :
    Y X k = Y X' k ∧ Y X k ≠ .flex := by
  by_cases hXk : X k = .flex
  · obtain ⟨m, hcm, hmk, hM⟩ := fvqc_flex_match_inside hF hck hkd hXk
    obtain ⟨b, hb⟩ : ∃ b, X m = .burger b := fve_isMatch_left_burger hM
    have hM' : IsMatch X' m k := (fvqc_isMatch_congr_iff (fun i h1 h2 => h i (by omega) (by omega))).1 hM
    have hb' : X' m = .burger b := by rw [← h m hcm (by omega)]; exact hb
    have hXk' : X' k = .flex := by rw [← h k hck hkd]; exact hXk
    have e1 : Y X k = .order b := (Var.Y_eq_iff X k _).2 (Or.inr ⟨hXk, Or.inr ⟨m, b, rfl, hM, hb⟩⟩)
    have e2 : Y X' k = .order b :=
      (Var.Y_eq_iff X' k _).2 (Or.inr ⟨hXk', Or.inr ⟨m, b, rfl, hM', hb'⟩⟩)
    rw [e1, e2]
    exact ⟨rfl, by simp⟩
  · have hXk' : X' k ≠ .flex := by rw [← h k hck hkd]; exact hXk
    have e1 : Y X k = X k := (Var.Y_eq_iff X k _).2 (Or.inl ⟨hXk, rfl⟩)
    have e2 : Y X' k = X' k := (Var.Y_eq_iff X' k _).2 (Or.inl ⟨hXk', rfl⟩)
    rw [e1, e2, h k hck hkd]
    exact ⟨rfl, by rw [← h k hck hkd]; exact hXk⟩

end FV
