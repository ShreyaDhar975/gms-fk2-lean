import FV.ShieldRegIdent

/-!
# FV §7.1: the time `π`, the recognition property and the conditional-law identity

* facts on `J = Jtime` and the shielding decomposition;
* `fvd_R_fwd` / `fvd_R_bwd`: at a time `t < J` at which the burgers of `X(-J,-t-1)` are
  shielded by `x = X(-t,-1)`, the unread word lies in `F_{o(x)}(x)` with `J_{o(x)}^H = J - t`,
  and conversely.
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## The time `J` -/

lemma fvd_R_J_lt {X : Seq} {j : ℕ} (hj : j < Jtime X) :
    (window X (-(j : ℤ)) (-1)).burgers = [] := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [Sheffield.Proved.IS.window_empty X (by omega)]; rfl
  · by_contra h
    exact Nat.notMem_of_lt_sInf hj ⟨hpos, h⟩

lemma fvd_R_J_mem {X : Seq} (h : 1 ≤ Jtime X) :
    (window X (-(Jtime X : ℤ)) (-1)).burgers ≠ [] := by
  have hne : {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have : Jtime X = 0 := by unfold Jtime; rw [hc]; exact Nat.sInf_empty
    omega
  exact (Nat.sInf_mem hne).2

lemma fvd_R_J_eq {X : Seq} {n : ℕ} (hn : 1 ≤ n) (hne : (window X (-(n : ℤ)) (-1)).burgers ≠ [])
    (hlt : ∀ j, 1 ≤ j → j < n → (window X (-(j : ℤ)) (-1)).burgers = []) : Jtime X = n := by
  unfold Jtime
  apply le_antisymm
  · exact Nat.sInf_le ⟨hn, hne⟩
  · refine le_csInf (⟨n, hn, hne⟩ : Set.Nonempty
      {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []}) ?_
    rintro j ⟨hj1, hj2⟩
    by_contra hc; push Not at hc
    exact hj2 (hlt j hj1 hc)

/-! ## Splitting at a time `t` -/

/-- Burgers of `X(-j,-1)` split at `t ≤ j`, the older part read in the shifted word. -/
lemma fvd_R_bsplit (X : Seq) {t j : ℕ} (h : t ≤ j) :
    (window X (-(j : ℤ)) (-1)).burgers =
      (fvd_R_run (window (shiftBy (-(t : ℤ)) X) (-((j - t : ℕ) : ℤ)) (-1)).burgers
        (fvd_R_obs X t)).1 ++ (window X (-(t : ℤ)) (-1)).burgers := by
  rw [fvd_R_window_split X h, ← fvd_R_window_shift X h]; rfl

lemma fvd_R_osplit (X : Seq) {t j : ℕ} (h : t ≤ j) :
    fvd_R_obs X j =
      (window (shiftBy (-(t : ℤ)) X) (-((j - t : ℕ) : ℤ)) (-1)).orders ++
        (fvd_R_run (window (shiftBy (-(t : ℤ)) X) (-((j - t : ℕ) : ℤ)) (-1)).burgers
          (fvd_R_obs X t)).2 := by
  unfold fvd_R_obs
  rw [fvd_R_window_split X h, ← fvd_R_window_shift X h]

lemma fvd_R_shift_window (X : Seq) {t J : ℕ} (h : t ≤ J) :
    window X (-(J : ℤ)) (-(t : ℤ) - 1) = window (shiftBy (-(t : ℤ)) X) (-((J - t : ℕ) : ℤ)) (-1) :=
  fvd_R_window_shift X h

lemma fvd_R_shift_shift (X : Seq) (a b : ℤ) : shiftBy a (shiftBy b X) = shiftBy (a + b) X := by
  funext i; simp only [shiftBy]; congr 1; ring

/-! ## The shielding decomposition -/

lemma fvd_R_decomp (X : Seq) {k k' j : ℕ} (h1 : k ≤ k') (h2 : k' ≤ j) :
    fvd_shieldOK (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) =
      (fvd_shieldOK (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) &&
        fvd_shieldOK (fvd_R_run (window X (-(j : ℤ)) (-(k' : ℤ) - 1)).burgers
            (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).orders).1
          (fvd_R_run (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k)).2) := by
  rw [fvd_R_window_split' X h1 h2]; exact fvd_R_shieldOK_append_stack _ _ _

lemma fvd_R_decomp' (X : Seq) {k k' j : ℕ} (h1 : k ≤ k') :
    fvd_shieldOK (window X (-(j : ℤ)) (-(k' : ℤ) - 1)).burgers (fvd_R_obs X k') =
      (fvd_R_noFC (window X (-(j : ℤ)) (-(k' : ℤ) - 1)).burgers
          (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).orders &&
        fvd_shieldOK (fvd_R_run (window X (-(j : ℤ)) (-(k' : ℤ) - 1)).burgers
            (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).orders).1
          (fvd_R_run (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k)).2) := by
  unfold fvd_R_obs
  rw [fvd_R_window_split X h1]; exact fvd_R_shieldOK_append_orders _ _ _

/-- If the shield holds at `k'`, the shield at `k ≤ k'` only depends on `X(-k',-1)`. -/
lemma fvd_R_shield_reduce (X : Seq) {k k' j : ℕ} (h1 : k ≤ k') (h2 : k' ≤ j)
    (h : fvd_shieldOK (window X (-(j : ℤ)) (-(k' : ℤ) - 1)).burgers (fvd_R_obs X k') = true) :
    fvd_shieldOK (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) =
      fvd_shieldOK (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) := by
  rw [fvd_R_decomp' X h1, Bool.and_eq_true] at h
  rw [fvd_R_decomp X h1 h2, h.2, Bool.and_true]

lemma fvd_R_shield_mono (X : Seq) {k k' j : ℕ} (h1 : k ≤ k') (h2 : k' ≤ j)
    (h : fvd_shieldOK (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) = true) :
    fvd_shieldOK (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) = true := by
  rw [fvd_R_decomp X h1 h2, Bool.and_eq_true] at h; exact h.1

/-- Transfer of the shield from `k` to `k' ≥ k` when `X(-k',-k-1)` has no flexible order, and
back. -/
lemma fvd_R_shield_transfer (X : Seq) {k k' j : ℕ} (h1 : k ≤ k') (h2 : k' ≤ j)
    (hF : Demand.flex ∉ (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).orders) :
    fvd_shieldOK (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) =
      (fvd_shieldOK (window X (-(k' : ℤ)) (-(k : ℤ) - 1)).burgers (fvd_R_obs X k) &&
        fvd_shieldOK (window X (-(j : ℤ)) (-(k' : ℤ) - 1)).burgers (fvd_R_obs X k')) := by
  rw [fvd_R_decomp X h1 h2, fvd_R_decomp' X h1, fvd_R_noFC_of_not_mem _ _ hF, Bool.true_and]

/-! ## The forward and backward lemmas -/

lemma fvd_R_o_pos (x : List Demand) : 1 ≤ fvd_o x := by simp [fvd_o]

lemma fvd_R_fwd {X : Seq} {t : ℕ} (ht : t < Jtime X)
    (hS : fvd_shieldOK (window X (-(Jtime X : ℤ)) (-(t : ℤ) - 1)).burgers (fvd_R_obs X t) = true) :
    GMS.FK2.JH (shiftBy (-(t : ℤ)) X) (fvd_o (fvd_R_obs X t)) = Jtime X - t ∧
      shiftBy (-(t : ℤ)) X ∈ fvd_R_FF (fvd_R_obs X t) := by
  set W := shiftBy (-(t : ℤ)) X
  set x := fvd_R_obs X t
  set J := Jtime X
  have hJ1 : 1 ≤ J := by omega
  have hwJ : window X (-(J : ℤ)) (-(t : ℤ) - 1) = window W (-((J - t : ℕ) : ℤ)) (-1) :=
    fvd_R_shift_window X ht.le
  rw [hwJ] at hS
  -- the burgers left over at `J`
  have hb := fvd_R_bsplit X ht.le
  rw [fvd_R_J_lt ht, List.append_nil] at hb
  have hne := fvd_R_J_mem hJ1
  rw [hb] at hne
  have hnoC := fvd_R_C_not_mem_of_shieldOK hS
  have hH : Burger.H ∈ (fvd_R_run (window W (-((J - t : ℕ) : ℤ)) (-1)).burgers x).1 := by
    obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
    cases b
    · exact absurd hb' hnoC
    · exact hb'
  have hcount := fvd_R_count_H_eq_of_shieldOK hS hH
  have hpos : 1 ≤ (fvd_R_run (window W (-((J - t : ℕ) : ℤ)) (-1)).burgers x).1.count .H :=
    List.count_pos_iff.2 hH
  have hge : fvd_o x ≤ GMS.FK2.NH W (J - t) := by
    rw [fvd_R_NH_eq]; unfold fvd_o; omega
  have hlt : ∀ i, i < J - t → GMS.FK2.NH W i < fvd_o x := by
    intro i hi
    have hbi := fvd_R_bsplit X (t := t) (j := t + i) (by omega)
    rw [fvd_R_J_lt (show t + i < J by omega), fvd_R_J_lt ht, List.append_nil,
      show t + i - t = i by omega] at hbi
    have := fvd_R_count_H_le (window W (-(i : ℤ)) (-1)).burgers x
    rw [← hbi] at this
    rw [fvd_R_NH_eq]; unfold fvd_o; simp at this; omega
  obtain ⟨hJH1, hJHle⟩ := fvd_R_JH_le_of_le (fvd_R_o_pos x) hge
  have hJHeq : GMS.FK2.JH W (fvd_o x) = J - t := by
    by_contra hc
    have := hlt _ (lt_of_le_of_ne hJHle hc)
    rw [fvd_R_JH_spec' hJH1] at this; omega
  refine ⟨hJHeq, Or.inr hJH1, ?_⟩
  have ho : fvd_o x ≠ 0 := by have := fvd_R_o_pos x; omega
  simp only [fvd_Wm, if_neg ho, hJHeq]
  exact hS

lemma fvd_R_bwd {X : Seq} {t : ℕ} (h0 : (window X (-(t : ℤ)) (-1)).burgers = [])
    (hF : shiftBy (-(t : ℤ)) X ∈ fvd_R_FF (fvd_R_obs X t)) :
    Jtime X = t + GMS.FK2.JH (shiftBy (-(t : ℤ)) X) (fvd_o (fvd_R_obs X t)) ∧
      fvd_shieldOK (window X (-(Jtime X : ℤ)) (-(t : ℤ) - 1)).burgers (fvd_R_obs X t) = true := by
  set W := shiftBy (-(t : ℤ)) X
  set x := fvd_R_obs X t
  set o := fvd_o x
  set n := GMS.FK2.JH W o
  have ho : o ≠ 0 := by have := fvd_R_o_pos x; omega
  obtain ⟨hn1, hS⟩ := hF
  rcases hn1 with h | hn1
  · exact absurd h ho
  change 1 ≤ n at hn1
  simp only [fvd_Wm, if_neg ho] at hS
  change fvd_shieldOK (window W (-(n : ℤ)) (-1)).burgers x = true at hS
  have hwin : window X (-((t + n : ℕ) : ℤ)) (-(t : ℤ) - 1) = window W (-(n : ℤ)) (-1) := by
    rw [fvd_R_window_shift' X t n]
  have hJ : Jtime X = t + n := by
    apply fvd_R_J_eq (by omega)
    · rw [fvd_R_bsplit X (show t ≤ t + n by omega), h0, List.append_nil,
        show t + n - t = n by omega]
      have hnoC := fvd_R_C_not_mem_of_shieldOK hS
      have := fvd_R_count_H_le (window W (-(n : ℤ)) (-1)).burgers x
      have hNH : GMS.FK2.NH W n = o := fvd_R_JH_spec' hn1
      rw [fvd_R_NH_eq] at hNH
      intro hnil
      rw [hnil] at this; simp [hNH, o, fvd_o] at this
    · intro j hj1 hjn
      rcases le_or_gt j t with hjt | hjt
      · obtain ⟨u, hu⟩ := fvd_R_burgers_suffix X hjt
        rw [h0] at hu; exact List.eq_nil_of_append_eq_nil hu.symm |>.2
      · set i := j - t
        rw [fvd_R_bsplit X hjt.le, h0, List.append_nil]
        obtain ⟨u, hu⟩ := fvd_R_burgers_suffix W (show i ≤ n by omega)
        have hS' := hS
        rw [hu, fvd_R_shieldOK_append_stack, Bool.and_eq_true] at hS'
        have hnoC := fvd_R_C_not_mem_of_shieldOK hS'.1
        have hNHlt : GMS.FK2.NH W i < o := fvd_R_NH_lt_of_lt_JH (by omega) hn1 (by omega)
        rw [fvd_R_NH_eq] at hNHlt
        apply fvd_R_nil_of_count (List.count_eq_zero.2 hnoC)
        rw [List.count_eq_zero]
        intro hH
        have := fvd_R_count_H_eq_of_shieldOK hS'.1 hH
        have := List.count_pos_iff.2 hH
        simp only [o, fvd_o] at hNHlt; omega
  refine ⟨hJ, ?_⟩
  rw [hJ, hwin]; exact hS

end FV
