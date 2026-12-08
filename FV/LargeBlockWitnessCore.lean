import FV.LargeBlockDefs

/-!
# FV Lemma `lem:lb-witness` (l.4317-4365): the deterministic core

For a hamburger-type `F`-time `i₀` (with `a₀ = φ(i₀)`, `m = i₀ − a₀`) and a nested
cheeseburger-type `F`-time `i₁` (with `a₁ = φ(i₁)`), maximal among cheeseburger-type `F`-times
inside `I(i₀)` of duration `≥ m/2`, the shifted word `X_{a₀} ⋯ X_{i₀-1}` satisfies `ℰ_m^l(ε)`
with shield `j = i₀ − a₁`, provided the two numerical shield requirements hold.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.VC (shiftBy)
open scoped Classical

noncomputable section

namespace FV

/-- Splitting a window `X(p,r)` at `c` (`p ≤ c + 1`, `c ≤ r`). -/
lemma fvl_w_split (X : Seq) {p c r : ℤ} (h1 : p ≤ c + 1) (h2 : c ≤ r) :
    window X p r =
      ⟨(window X p c).orders ++ (fvd_R_run (window X p c).burgers (window X (c + 1) r).orders).2,
        (fvd_R_run (window X p c).burgers (window X (c + 1) r).orders).1 ++
          (window X (c + 1) r).burgers⟩ := by
  unfold window
  rw [Sheffield.Proved.segment_append X p c r h1 h2, fvd_R_reduce_append]

lemma fvl_w_split_burgers (X : Seq) {p c r : ℤ} (h1 : p ≤ c + 1) (h2 : c ≤ r) :
    (window X p r).burgers =
      (fvd_R_run (window X p c).burgers (window X (c + 1) r).orders).1 ++
          (window X (c + 1) r).burgers := by
  rw [fvl_w_split X h1 h2]

lemma fvl_w_noFC_append (s : List Burger) (x y : List Demand) :
    fvd_R_noFC s (x ++ y) = (fvd_R_noFC s x && fvd_R_noFC (fvd_R_run s x).1 y) := by
  induction x generalizing s with
  | nil => simp [fvd_R_run, fvd_R_noFC]
  | cons o os ih =>
    rcases h : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_noFC, fvd_R_run, List.cons_append, h, ih]
    · simp only [fvd_R_noFC, fvd_R_run, List.cons_append, h, ih]
      split_ifs <;> simp

lemma fvl_w_noFC_flex_H (L : List Burger) : fvd_R_noFC (L ++ [Burger.H]) [.flex] = true := by
  simp [fvd_R_noFC, fvd_R_extractLast_append, extractLast, Demand.fills]

lemma fvl_w_hf_rep (n : ℕ) (t : List Demand) :
    n ≤ fvd_hf (List.replicate n (.ord .H) ++ t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, fvd_R_hf_ordH]; omega

/-- The excursion of an `F`-time, without its final `F`: one burger of type `b` and only
orders of the opposite type. -/
lemma fvl_w_exc {X : Seq} {i : ℤ} (hi : IsFT X i) {b : Burger} (hb : X (mOf X i) = .burger b) :
    window X (mOf X i) (i - 1) =
      ⟨List.replicate (fvl_ell X i) (.ord b.swap), [b]⟩ := by
  obtain ⟨hB, hF, hO⟩ := window_match_struct hi.match hi.1 hb
  have e : window X (mOf X i) (i - 1) =
      ⟨(window X (mOf X i) (i - 1)).orders, (window X (mOf X i) (i - 1)).burgers⟩ := rfl
  rw [e, hB]
  congr 1
  refine List.eq_replicate_iff.2 ⟨?_, fun d hd => ?_⟩
  · unfold fvl_ell; rw [orders_window_succ_flex hi.match hi.1 hb]
  · have h1 := hO d hd
    have h2 : d ≠ .flex := by
      rintro rfl; exact absurd (List.count_pos_iff.2 hd) (by omega)
    rcases d with (_ | _) | _ <;> rcases b with _ | _ <;>
      simp [Demand.fills, Burger.swap] at h1 h2 ⊢

/-- Burgers of the `F`-excursion of `i`, read from any later start, are all consumed. -/
lemma fvl_w_suffix {X : Seq} {i : ℤ} (hi : IsFT X i) {p : ℤ} (hp1 : mOf X i < p) (hp2 : p ≤ i) :
    (window X p (i - 1)).burgers = [] := by
  have hnb := noBurger_of_match hi.match hi.1
  rcases eq_or_lt_of_le (show mOf X i + 1 ≤ p by omega) with e | hlt
  · rw [← e]; exact hnb
  · rw [fvl_w_split_burgers X (c := p - 1) (by omega) (by omega), sub_add_cancel] at hnb
    exact (List.append_eq_nil_iff.1 hnb).2

theorem fvl_witness_core {X : Seq} (hA : AllM X) {i0 i1 : ℤ} (h0 : IsFT X i0) (hd0 : fdir X i0 = .H)
    (h1 : IsFT X i1) (hd1 : fdir X i1 = .C) (hn1 : mOf X i0 < mOf X i1) (hn2 : i1 < i0)
    (hbig : i0 - mOf X i0 < 2 * (i1 - mOf X i1))
    (hmax : ∀ j, IsFT X j → fdir X j = .C → mOf X i0 < mOf X j → j < i0 →
      i0 - mOf X i0 ≤ 2 * (j - mOf X j) → j ≤ i1)
    {ξ ε : ℝ} (_hε : 0 < ε)
    (hL : ((mOf X i1 - mOf X i0 : ℤ) : ℝ) ≤
      ((⌊(((i0 - mOf X i0).toNat : ℕ) : ℝ) ^ (ξ / 2)⌋₊ : ℕ) : ℝ) ^ 2 / ε)
    (hH : ⌈ε * ((⌊(((i0 - mOf X i0).toNat : ℕ) : ℝ) ^ (ξ / 2)⌋₊ : ℕ) : ℝ)⌉₊ ≤ fvl_ell X i1) :
    shiftBy i0 X ∈ fvl_Eml ξ ε (i0 - mOf X i0).toNat (fvl_ell X i0) := by
  set a0 := mOf X i0 with ha0
  set a1 := mOf X i1 with ha1
  set m := (i0 - a0).toNat with hm
  set Z := shiftBy i0 X with hZdef
  have hai0 := h0.lt
  have hai1 := h1.lt
  have hmZ : (m : ℤ) = i0 - a0 := by rw [hm]; omega
  have hZ : ∀ u v, window Z u v = window X (u + i0) (v + i0) := fun u v =>
    Sheffield.Proved.VC.window_shiftBy i0 X u v
  obtain ⟨b0, hb0⟩ := burger_of_isMatch h0.match
  obtain ⟨b1, hb1⟩ := burger_of_isMatch h1.match
  have e0 : b0 = .H := by rw [← hd0]; unfold fdir; rw [btype_eq hb0]
  have e1 : b1 = .C := by rw [← hd1]; unfold fdir; rw [btype_eq hb1]
  subst e0 e1
  have hW0 := fvl_w_exc h0 hb0
  have hW1 := fvl_w_exc h1 hb1
  -- the time `J`
  have hJ : Jtime Z = m := by
    apply fvd_R_J_eq (by omega)
    · rw [hZ, show -(m : ℤ) + i0 = a0 by omega, show (-1 : ℤ) + i0 = i0 - 1 by ring, hW0]
      simp
    · intro j hj1 hj2
      rw [hZ, show (-1 : ℤ) + i0 = i0 - 1 by ring]
      exact fvl_w_suffix h0 (by omega) (by omega)
  refine ⟨hJ, ?_, ?_⟩
  · rw [hZ, show -(m : ℤ) + i0 = a0 by omega, show (-1 : ℤ) + i0 = i0 - 1 by ring, hW0]
    rfl
  -- the shield at `j = i₀ − a₁`
  set j := (i0 - a1).toNat with hjdef
  have hj : (j : ℤ) = i0 - a1 := by rw [hjdef]; omega
  have hjJ : j < Jtime Z := by rw [hJ]; omega
  have hobs : fvd_R_obs Z j = (window X a1 (i0 - 1)).orders := by
    unfold fvd_R_obs
    rw [hZ, show -(j : ℤ) + i0 = a1 by omega, show (-1 : ℤ) + i0 = i0 - 1 by ring]
  set s := (window X a0 (a1 - 1)).burgers with hs
  -- the invariant: no flexible order consumes a cheeseburger of `s`
  have hinv : ∀ n : ℕ, a1 + n ≤ i0 → fvd_R_noFC s (window X a1 (a1 + n - 1)).orders = true := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show a1 + ((0 : ℕ) : ℤ) - 1 = a1 - 1 by simp, fvd_R_window_zero]; rfl
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      set k := a1 + n with hk
      rw [show a1 + ((n + 1 : ℕ) : ℤ) - 1 = (a1 + n - 1) + 1 by push_cast; ring,
        window_succ_gen X (by omega), show a1 + (n : ℤ) - 1 + 1 = k by omega]
      set R := window X a1 (a1 + n - 1) with hR
      rcases hX : X k with b | b | _
      · simpa [Reduced.step] using ih
      · simp only [Reduced.step, Reduced.fill]
        rcases hext : extractLast (Demand.ord b).fills R.burgers with _ | ⟨_, _⟩
        · simp only
          rw [fvl_w_noFC_append, ih, fvd_R_noFC_of_not_mem _ _ (by simp)]; rfl
        · simpa using ih
      · simp only [Reduced.step, Reduced.fill]
        rcases hext : extractLast Demand.flex.fills R.burgers with _ | ⟨_, _⟩
        · simp only
          rw [fvl_w_noFC_append, ih, Bool.true_and]
          have hRb : R.burgers = [] := by
            have := fvd_R_ex_none hext
            rcases hRe : R.burgers with _ | ⟨y, ys⟩
            · rfl
            · have := this y (by rw [hRe]; simp); simp [Demand.fills] at this
          have hkF : IsFT X k := isFT_of_flex hA hX
          set q := mOf X k with hq
          have hqk := hkF.lt
          obtain ⟨bq, hbq⟩ := burger_of_isMatch hkF.match
          have hWq := (window_match_struct hkF.match hX hbq).1
          -- `q < a₁`
          have hqa1 : q < a1 := by
            by_contra hc
            push Not at hc
            have := fvl_w_split_burgers X (p := a1) (c := q - 1) (r := k - 1) (by omega) (by omega)
            rw [sub_add_cancel, hWq, show k - 1 = a1 + n - 1 by omega, ← hR, hRb] at this
            simp at this
          -- `a₀ ≤ q` by laminarity
          have hqa0 : a0 ≤ q := by
            rcases ft_laminar h0 hkF with (h | h) | h | h <;> omega
          have hsp := fvl_w_split_burgers X (p := a0) (c := a1 - 1) (r := k - 1) (by omega)
            (by omega)
          rw [sub_add_cancel, show k - 1 = a1 + n - 1 by omega, ← hR, hRb, List.append_nil] at hsp
          have hsq := fvl_w_split_burgers X (p := a0) (c := q - 1) (r := k - 1) (by omega)
            (by omega)
          rw [sub_add_cancel, hWq, show k - 1 = a1 + n - 1 by omega, hsp] at hsq
          rw [hsq]
          rcases bq with _ | _
          · exfalso
            have hqa0' : a0 < q := by
              rcases eq_or_lt_of_le hqa0 with e | e
              · have h' : X (mOf X k) = X (mOf X i0) := by rw [← hq, ← e]
                rw [hbq, hb0] at h'; cases h'
              · exact e
            have hki1 : i1 < k := by
              rcases ft_laminar hkF h1 with (h | h) | h | h
              · omega
              · omega
              · rcases eq_or_lt_of_le h.2 with e | e
                · have := mOf_eq_of_ft h1 hkF e; omega
                · exact e
              · omega
            have hdk : fdir X k = .C := by unfold fdir; rw [btype_eq hbq]
            have := hmax k hkF hdk hqa0' (by omega) (by omega)
            omega
          · exact fvl_w_noFC_flex_H _
        · simpa using ih
  have hcond : fvd_R_cond ⌈(m : ℝ) - ((⌊(m : ℝ) ^ (ξ / 2)⌋₊ : ℕ) : ℝ) ^ 2 / ε⌉₊
      ⌈ε * ((⌊(m : ℝ) ^ (ξ / 2)⌋₊ : ℕ) : ℝ)⌉₊ Z j := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.ceil_le]
      have c1 : ((m : ℤ) : ℝ) = ((i0 - a0 : ℤ) : ℝ) := by rw [hmZ]
      have c2 : ((j : ℤ) : ℝ) = ((i0 - a1 : ℤ) : ℝ) := by rw [hj]
      push_cast at c1 c2 hL
      linarith
    · refine hH.trans ?_
      rw [hobs, fvl_w_split X (p := a1) (c := i1) (r := i0 - 1) (by omega) (by omega)]
      dsimp only
      have hO1 : (window X a1 i1).orders = List.replicate (fvl_ell X i1) (.ord .H) := by
        rw [orders_window_succ_flex h1.match h1.1 hb1, hW1]; rfl
      rw [hO1]
      exact fvl_w_hf_rep _ _
    · rw [hJ, hobs, hZ, show -(m : ℤ) + i0 = a0 by omega,
        show -(j : ℤ) - 1 + i0 = a1 - 1 by omega, ← hs]
      have hx := hinv (i0 - a1).toNat (by omega)
      rw [show a1 + ((i0 - a1).toNat : ℤ) - 1 = i0 - 1 by omega] at hx
      rw [← List.append_nil (window X a1 (i0 - 1)).orders, fvd_R_shieldOK_append_orders, hx,
        Bool.true_and]
      have hsp := fvl_w_split_burgers X (p := a0) (c := a1 - 1) (r := i0 - 1) (by omega)
        (by omega)
      rw [sub_add_cancel, fvl_w_suffix h0 (p := a1) (by omega) (by omega), List.append_nil, hW0] at hsp
      rw [← hs] at hsp
      rw [← hsp]
      simp [fvd_shieldOK]
  exact lt_of_le_of_lt (fvd_R_pi_le_of hjJ hcond) hjJ

end FV
