import FV.LargeBlockRoot2

/-!
# FV §10: the finite map of a closed word inside the infinite-volume map (T0, T1)

For a closed word `X_1 ⋯ X_{2n}` and its embedding `Y = fvl_hat (2n) X` (filler `⋯ h H h H ⋯`
outside `[1, 2n]`):
* (T0) every symbol of `Y` is matched (`fvl_t_allM`); matches of symbols of `[1,2n]` are internal
  (`fvl_t_match_in`); the filler pairs `(k, k+1)`, `k` odd, are matched (`fvl_t_fill_match`);
  the `F`-times of `Y` lie in `[1,2n]` with `1 ≤ φ(o)` (`fvl_t_ft`).
* (T1) on the labels `[0,2n)`, `fvl_nx` is `loopNext Y` except that `2n` is replaced by `0`
  (`fvl_t_nx_eq`), and `fvl_pt` is `partner Y` (`fvl_t_pt_eq`); outside `[0,2n)` the loop
  permutation is `k ↦ k + 1` and the partner stays outside (`fvl_t_next_out`, `fvl_t_partner_out`).
-/

open Sheffield Set
open Sheffield.Proved (segment_append segment_snoc segment_eq_segN step_toSym segN)
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

variable {n : ℕ} {X : Seq}

/-- The hat word of a closed word is closed on `[1, 2n]`. -/
lemma fvl_t_hE (hX : fvl_closed (2 * n) X) :
    window (fvl_hat (2 * n) X) 1 (2 * (n : ℤ)) = Reduced.empty := by
  have := (fvl_closed_hat (N := 2 * n) X).2 hX
  unfold fvl_closed at this
  exact_mod_cast this

lemma fvl_t_out (X : Seq) {k : ℤ} (hk : k < 1 ∨ 2 * (n : ℤ) < k) :
    fvl_hat (2 * n) X k = fvl_fill k := by
  have : ¬ (1 ≤ k ∧ k ≤ ((2 * n : ℕ) : ℤ)) := by push_cast; omega
  simp only [fvl_hat, this, ite_false]

lemma fvl_t_fill_ne_flex (k : ℤ) : fvl_fill k ≠ .flex := by
  unfold fvl_fill; split_ifs <;> simp

/-! ### Matches in a closed word -/

/-- A burger of a closed word `[1, 2n]` is matched. -/
lemma fvl_t_burger_match {Y : Seq} (hE : window Y 1 (2 * (n : ℤ)) = Reduced.empty) {m : ℤ}
    {b : Burger} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * (n : ℤ)) (hb : Y m = .burger b) :
    ∃ o, IsMatch Y m o := by
  have hsuf : b ∉ (window Y m (2 * (n : ℤ))).burgers := by
    have : (window Y m (2 * (n : ℤ))).burgers <:+ (window Y 1 (2 * (n : ℤ))).burgers := by
      unfold window
      rw [segment_append Y 1 (m - 1) (2 * (n : ℤ)) (by omega) (by omega),
        show m - 1 + 1 = m by ring]
      exact burgers_suffix_reduce_append _ _
    rw [hE] at this
    intro hmem
    have := this.subset hmem
    simp [Reduced.empty] at this
  have hex : ∃ k : ℕ, b ∉ (window Y m (m + k)).burgers := by
    refine ⟨(2 * (n : ℤ) - m).toNat, ?_⟩
    rw [show m + ((2 * (n : ℤ) - m).toNat : ℤ) = 2 * n by omega]
    exact hsuf
  have hk0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hk0
    apply hk0
    simp [window, Sheffield.segment, hb, reduce, Reduced.step, Reduced.empty]
  refine ⟨m + Nat.find hex, by omega, b, hb, hk0, fun n' h1 h2 => ?_⟩
  have := Nat.find_min hex (m := (n' - m).toNat) (by omega)
  rw [show m + ((n' - m).toNat : ℤ) = n' by omega] at this
  push Not at this
  exact this

/-- An order of a closed word `[1, 2n]` is matched. -/
lemma fvl_t_order_match {Y : Seq} (hE : window Y 1 (2 * (n : ℤ)) = Reduced.empty) {i : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * (n : ℤ)) (hi : ∀ b, Y i ≠ .burger b) : ∃ m, IsMatch Y m i := by
  by_contra hu
  obtain ⟨o, ho⟩ : ∃ o : Demand, Y i = o.toSym := by
    rcases h : Y i with b | b | _
    · exact absurd h (hi b)
    · exact ⟨.ord b, rfl⟩
    · exact ⟨.flex, rfl⟩
  have hno := Sheffield.Proved.AM.bgood_of_unmatched Y i o ho hu (i - 1).toNat
  have hw : reduce (segN Y (i - ((i - 1).toNat : ℕ)) (i - 1).toNat) = window Y 1 (i - 1) := by
    unfold window
    rw [segment_eq_segN]
    congr 2
    · omega
    · omega
  rw [hw] at hno
  have hfill : window Y 1 i =
      ⟨(window Y 1 (i - 1)).orders ++ [o], (window Y 1 (i - 1)).burgers⟩ := by
    rw [fve_ep_window_snoc Y 1 i hi1, ho, step_toSym]
    rcases Proved.fill_cases (window Y 1 (i - 1)) o with ⟨h1, -⟩ | ⟨y, l1, l2, hb, -, hf, -⟩
    · exact h1
    · exfalso
      have := hno y (by rw [hb]; simp)
      rw [hf] at this; cases this
  have hpre : (window Y 1 i).orders <+: (window Y 1 (2 * (n : ℤ))).orders := by
    unfold window
    rw [segment_append Y 1 i (2 * (n : ℤ)) (by omega) hi2]
    exact orders_prefix_reduce_append _ _
  rw [hE, hfill] at hpre
  simp [Reduced.empty] at hpre

/-- Matches touching `[1, 2n]` are internal to `[1, 2n]`. -/
lemma fvl_t_match_in {Y : Seq} (hE : window Y 1 (2 * (n : ℤ)) = Reduced.empty) {m o : ℤ}
    (h : IsMatch Y m o) (hin : (1 ≤ m ∧ m ≤ 2 * (n : ℤ)) ∨ (1 ≤ o ∧ o ≤ 2 * (n : ℤ))) :
    1 ≤ m ∧ o ≤ 2 * (n : ℤ) := by
  have hlt := h.1
  rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨h1, ?_⟩
    rcases lt_or_eq_of_le h2 with h2 | h2
    · exact fvl_r_match_le hE h1 h2 h
    · exfalso
      obtain ⟨β, hβ⟩ := fve_ep_isMatch_left h
      have := fve_ep_window_snoc Y 1 (2 * (n : ℤ)) (by omega)
      rw [← h2, hβ, h2] at this
      rw [this] at hE
      exact fve_ep_step_burger_ne _ _ hE
  · exact ⟨fve_ep_internal hE h1 h2 h, h2⟩

/-- The filler pairs are matched. -/
lemma fvl_t_fill_match (X : Seq) {k : ℤ} (hodd : Odd k) (hk : k < 1 ∨ 2 * (n : ℤ) < k) :
    IsMatch (fvl_hat (2 * n) X) k (k + 1) := by
  have h1 : fvl_hat (2 * n) X k = .burger .H := by
    rw [fvl_t_out X hk]; simp [fvl_fill, hodd]
  have hk1 : k + 1 < 1 ∨ 2 * (n : ℤ) < k + 1 := by
    rcases hk with hk | hk
    · obtain ⟨j, rfl⟩ := hodd; left; omega
    · right; omega
  have h2 : fvl_hat (2 * n) X (k + 1) = .order .H := by
    rw [fvl_t_out X hk1]
    have : ¬ Odd (k + 1) := by rw [Int.not_odd_iff_even]; exact hodd.add_one
    simp [fvl_fill, this]
  refine ⟨by omega, .H, h1, ?_, fun n' h1' h2' => by omega⟩
  have hs : Sheffield.segment (fvl_hat (2 * n) X) k (k + 1) = [.burger .H, .order .H] := by
    rw [segment_snoc _ _ _ (by omega), show k + 1 - 1 = k by ring, h2]
    simp [Sheffield.segment, h1]
  simp [window, hs, reduce, Reduced.step, Reduced.empty, Reduced.fill, extractLast,
    Demand.fills]

/-- **Every symbol of the hat word is matched.** -/
theorem fvl_t_allM (hX : fvl_closed (2 * n) X) : AllM (fvl_hat (2 * n) X) := by
  have hE := fvl_t_hE hX
  intro k
  by_cases hin : 1 ≤ k ∧ k ≤ 2 * (n : ℤ)
  · rcases h : fvl_hat (2 * n) X k with b | b | _
    · obtain ⟨o, ho⟩ := fvl_t_burger_match hE hin.1 hin.2 h
      exact ⟨o, Or.inl ho⟩
    · obtain ⟨m, hm⟩ := fvl_t_order_match hE hin.1 hin.2 (by rw [h]; simp)
      exact ⟨m, Or.inr hm⟩
    · obtain ⟨m, hm⟩ := fvl_t_order_match hE hin.1 hin.2 (by rw [h]; simp)
      exact ⟨m, Or.inr hm⟩
  · rcases Int.even_or_odd k with he | ho
    · have hodd : Odd (k - 1) := by
        obtain ⟨j, rfl⟩ := he; exact ⟨j - 1, by ring⟩
      have hout : k - 1 < 1 ∨ 2 * (n : ℤ) < k - 1 := by
        obtain ⟨j, rfl⟩ := he; omega
      have := fvl_t_fill_match X hodd hout
      rw [sub_add_cancel] at this
      exact ⟨k - 1, Or.inr this⟩
    · exact ⟨k + 1, Or.inl (fvl_t_fill_match X ho (by omega))⟩

/-! ### `mate` -/

lemma fvl_t_mate_eq {Y : Seq} {k l : ℤ} (h : Matched Y k l) : mate Y k = l := by
  simp [mate, fve_ep_phi_eq_some.2 h]

lemma fvl_t_mate_spec {Y : Seq} (hA : AllM Y) (k : ℤ) : Matched Y k (mate Y k) := by
  obtain ⟨l, hl⟩ := hA k
  rw [fvl_t_mate_eq hl]; exact hl

lemma fvl_t_mate_in (hX : fvl_closed (2 * n) X) {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ 2 * (n : ℤ)) :
    1 ≤ mate (fvl_hat (2 * n) X) k ∧ mate (fvl_hat (2 * n) X) k ≤ 2 * (n : ℤ) := by
  have hE := fvl_t_hE hX
  rcases fvl_t_mate_spec (fvl_t_allM hX) k with h | h
  · have := fvl_t_match_in hE h (Or.inl ⟨h1, h2⟩); have := h.1; omega
  · have := fvl_t_match_in hE h (Or.inr ⟨h1, h2⟩); have := h.1; omega

lemma fvl_t_mate_odd (X : Seq) {k : ℤ} (hodd : Odd k) (hk : k < 1 ∨ 2 * (n : ℤ) < k) :
    mate (fvl_hat (2 * n) X) k = k + 1 :=
  fvl_t_mate_eq (Or.inl (fvl_t_fill_match X hodd hk))

lemma fvl_t_mate_even (X : Seq) {k : ℤ} (he : Even k) (hk : k < 1 ∨ 2 * (n : ℤ) < k) :
    mate (fvl_hat (2 * n) X) k = k - 1 := by
  have hodd : Odd (k - 1) := by obtain ⟨j, rfl⟩ := he; exact ⟨j - 1, by ring⟩
  have hout : k - 1 < 1 ∨ 2 * (n : ℤ) < k - 1 := by obtain ⟨j, rfl⟩ := he; omega
  have := fvl_t_fill_match X hodd hout
  rw [sub_add_cancel] at this
  exact fvl_t_mate_eq (Or.inr this)

/-! ### `F`-times -/

/-- The `F`-times of the hat word lie in `[1, 2n]`, with their match. -/
lemma fvl_t_ft (hX : fvl_closed (2 * n) X) {o : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o) :
    1 ≤ mOf (fvl_hat (2 * n) X) o ∧ o ≤ 2 * (n : ℤ) := by
  have hin : 1 ≤ o ∧ o ≤ 2 * (n : ℤ) := by
    by_contra h
    have := ho.1
    rw [fvl_t_out X (by omega)] at this
    exact fvl_t_fill_ne_flex _ this
  exact fvl_t_match_in (fvl_t_hE hX) ho.match (Or.inr hin)

/-! ### `loopNext` and `partner` -/

/-- Outside `[0, 2n)`, the loop permutation is the successor. -/
lemma fvl_t_next_out (X : Seq) {x : ℤ} (hx : x < 0 ∨ 2 * (n : ℤ) ≤ x) :
    loopNext (fvl_hat (2 * n) X) x = x + 1 := by
  have hx1 : x + 1 < 1 ∨ 2 * (n : ℤ) < x + 1 := by omega
  unfold loopNext
  refine if_neg ?_
  rintro (h | ⟨⟨b, hb⟩, hF⟩)
  · rw [fvl_t_out X hx1] at h; exact fvl_t_fill_ne_flex _ h
  · rw [fvl_t_out X hx1] at hb
    rcases Int.even_or_odd (x + 1) with he | hodd
    · have : ¬ Odd (x + 1) := Int.not_odd_iff_even.2 he
      simp [fvl_fill, this] at hb
    · rw [fvl_t_mate_odd X hodd hx1] at hF
      have hx2 : x + 1 + 1 < 1 ∨ 2 * (n : ℤ) < x + 1 + 1 := by
        rcases hx1 with h | h
        · obtain ⟨j, hj⟩ := hodd; left; omega
        · right; omega
      rw [fvl_t_out X hx2] at hF
      exact fvl_t_fill_ne_flex _ hF

/-- Outside `[0, 2n)`, the partner stays outside. -/
lemma fvl_t_partner_out (X : Seq) {x : ℤ} (hx : x < 0 ∨ 2 * (n : ℤ) ≤ x) :
    partner (fvl_hat (2 * n) X) x < 0 ∨ 2 * (n : ℤ) ≤ partner (fvl_hat (2 * n) X) x := by
  have hx1 : x + 1 < 1 ∨ 2 * (n : ℤ) < x + 1 := by omega
  unfold partner
  rcases Int.even_or_odd (x + 1) with he | hodd
  · rw [fvl_t_mate_even X he hx1]
    obtain ⟨j, hj⟩ := he
    omega
  · rw [fvl_t_mate_odd X hodd hx1]
    obtain ⟨j, hj⟩ := hodd
    omega

lemma fvl_t_next_in (hX : fvl_closed (2 * n) X) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 * (n : ℤ)) :
    1 ≤ loopNext (fvl_hat (2 * n) X) x ∧ loopNext (fvl_hat (2 * n) X) x ≤ 2 * (n : ℤ) := by
  unfold loopNext
  split_ifs
  · exact fvl_t_mate_in hX (by omega) (by omega)
  · omega

lemma fvl_t_partner_in (hX : fvl_closed (2 * n) X) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 * (n : ℤ)) :
    0 ≤ partner (fvl_hat (2 * n) X) x ∧ partner (fvl_hat (2 * n) X) x < 2 * (n : ℤ) := by
  unfold partner
  have := fvl_t_mate_in hX (k := x + 1) (by omega) (by omega)
  omega

lemma fvl_t_E_iff {x : ℤ} : x ∈ fvl_E (2 * n) ↔ 0 ≤ x ∧ x < 2 * (n : ℤ) := by
  simp [fvl_E]

/-- **(T1)** The loop permutation of the finite map. -/
lemma fvl_t_nx_eq (hX : fvl_closed (2 * n) X) {x : ℤ} (hx : x ∈ fvl_E (2 * n)) :
    fvl_nx (2 * n) X x =
      if loopNext (fvl_hat (2 * n) X) x = 2 * (n : ℤ) then 0 else loopNext (fvl_hat (2 * n) X) x := by
  rw [fvl_t_E_iff] at hx
  have h := fvl_t_next_in hX hx.1 hx.2
  unfold fvl_nx
  push_cast
  split_ifs with he
  · rw [he]; exact Int.emod_self
  · exact fvl_r_mod_self (by omega) (by omega)

lemma fvl_t_nx_of_ne (hX : fvl_closed (2 * n) X) {x : ℤ} (hx : x ∈ fvl_E (2 * n))
    (hne : loopNext (fvl_hat (2 * n) X) x ≠ 2 * (n : ℤ)) :
    fvl_nx (2 * n) X x = loopNext (fvl_hat (2 * n) X) x := by
  rw [fvl_t_nx_eq hX hx, if_neg hne]

lemma fvl_t_nx_of_eq (hX : fvl_closed (2 * n) X) {x : ℤ} (hx : x ∈ fvl_E (2 * n))
    (he : loopNext (fvl_hat (2 * n) X) x = 2 * (n : ℤ)) : fvl_nx (2 * n) X x = 0 := by
  rw [fvl_t_nx_eq hX hx, if_pos he]

/-- **(T1)** The partner map of the finite map. -/
lemma fvl_t_pt_eq (hX : fvl_closed (2 * n) X) {x : ℤ} (hx : x ∈ fvl_E (2 * n)) :
    fvl_pt (2 * n) X x = partner (fvl_hat (2 * n) X) x := by
  rw [fvl_t_E_iff] at hx
  have h := fvl_t_partner_in hX hx.1 hx.2
  unfold fvl_pt
  push_cast
  exact fvl_r_mod_self (by omega) (by omega)

end FV
