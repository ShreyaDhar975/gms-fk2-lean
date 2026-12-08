import FV.CompletionLowerBox

/-!
# FV result 31 (`prop:lc-lower`): deterministic matching of one fresh record block

A burger-free prefix `X(−t,−1)` with order word `O`, followed (backwards) by a fresh block stopped
at a hamburger record (`fve_W_stageH`) or a cheeseburger record (`fve_W_stageC`): if the block's
burgers can all be absorbed by the typed orders of `O`, the new prefix is burger-free, and its
order counts / front counts are controlled (tex l.3270-3330, "simple matching rules").
-/

open Sheffield MeasureTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)

noncomputable section

namespace FV

/-- Splitting at a burger-free prefix. -/
lemma fve_W_block (X : Seq) (t j : ℕ) :
    window X (-((t + j : ℕ) : ℤ)) (-1) =
      ⟨(window (shiftBy (-(t : ℤ)) X) (-(j : ℤ)) (-1)).orders ++
          (fvd_R_run (window (shiftBy (-(t : ℤ)) X) (-(j : ℤ)) (-1)).burgers
            (window X (-(t : ℤ)) (-1)).orders).2,
        (fvd_R_run (window (shiftBy (-(t : ℤ)) X) (-(j : ℤ)) (-1)).burgers
            (window X (-(t : ℤ)) (-1)).orders).1 ++ (window X (-(t : ℤ)) (-1)).burgers⟩ := by
  rw [fvd_R_window_split X (Nat.le_add_right t j), fvd_R_window_shift X (Nat.le_add_right t j),
    Nat.add_sub_cancel_left]

/-- Data of a hamburger-record block. -/
lemma fve_W_recH {Y : Seq} {m : ℕ} (hm : 1 ≤ m) (hJ : 1 ≤ JH Y m) :
    (∀ o ∈ (window Y (-(JH Y m : ℤ)) (-1)).orders, o = .ord .C) ∧
      (window Y (-(JH Y m : ℤ)) (-1)).burgers.count .H = m ∧
      (window Y (-(JH Y m : ℤ)) (-1)).burgers.count .C = NC Y (JH Y m) ∧
      ((window Y (-(JH Y m : ℤ)) (-1)).orders.count (.ord .C) : ℤ) = NC Y (JH Y m) - LH Y m :=
  ⟨fvd_R_record_orders hm hJ, fvd_R_JH_spec' hJ, rfl, by unfold LH NC cO cB; ring⟩

lemma fve_W_count_swap (l : List Burger) (b : Burger) :
    (l.map Burger.swap).count b.swap = l.count b :=
  List.count_map_of_injective _ _ (fun x y h => by cases x <;> cases y <;> simp_all [Burger.swap]) _

lemma fve_W_dswap_inj : Function.Injective Sheffield.Proved.Var.dswap := by
  intro x y h
  rcases x with (_ | _) | _ <;> rcases y with (_ | _) | _ <;>
    simp_all [Sheffield.Proved.Var.dswap, Burger.swap]

/-- Data of a cheeseburger-record block (via the type swap). -/
lemma fve_W_recC {Y : Seq} {m : ℕ} (hm : 1 ≤ m) (hJ : 1 ≤ JH (swapSeq Y) m) :
    (∀ o ∈ (window Y (-(JH (swapSeq Y) m : ℤ)) (-1)).orders, o = .ord .H) ∧
      (window Y (-(JH (swapSeq Y) m : ℤ)) (-1)).burgers.count .C = m ∧
      (window Y (-(JH (swapSeq Y) m : ℤ)) (-1)).burgers.count .H =
        NC (swapSeq Y) (JH (swapSeq Y) m) ∧
      ((window Y (-(JH (swapSeq Y) m : ℤ)) (-1)).orders.count (.ord .H) : ℤ) =
        NC (swapSeq Y) (JH (swapSeq Y) m) - LH (swapSeq Y) m := by
  obtain ⟨h1, h2, h3, h4⟩ := fve_W_recH hm hJ
  rw [Sheffield.Proved.Var.window_swap] at h1 h2 h3 h4
  simp only [Sheffield.Proved.Var.swapR] at h1 h2 h3 h4
  refine ⟨fun o ho => ?_, ?_, ?_, ?_⟩
  · have := h1 _ (List.mem_map_of_mem ho)
    rcases o with (_ | _) | _ <;> simp_all [Sheffield.Proved.Var.dswap, Burger.swap]
  · have := fve_W_count_swap (window Y (-(JH (swapSeq Y) m : ℤ)) (-1)).burgers .C
    simp only [Burger.swap] at this; omega
  · have := fve_W_count_swap (window Y (-(JH (swapSeq Y) m : ℤ)) (-1)).burgers .H
    simp only [Burger.swap] at this; omega
  · have := List.count_map_of_injective
      (window Y (-(JH (swapSeq Y) m : ℤ)) (-1)).orders _ fve_W_dswap_inj (.ord .H)
    simp only [Sheffield.Proved.Var.dswap, Burger.swap] at this
    rw [← this]; exact h4

/-- **Hamburger-record step.** -/
theorem fve_W_stageH {X : Seq} {t m : ℕ} (hm : 1 ≤ m) (hP : (window X (-(t : ℤ)) (-1)).burgers = [])
    (hJ : 1 ≤ JH (shiftBy (-(t : ℤ)) X) m)
    (hH : m ≤ (window X (-(t : ℤ)) (-1)).orders.count (.ord .H))
    (hC : NC (shiftBy (-(t : ℤ)) X) (JH (shiftBy (-(t : ℤ)) X) m) ≤
      (window X (-(t : ℤ)) (-1)).orders.count (.ord .C)) :
    let Y := shiftBy (-(t : ℤ)) X
    let O := (window X (-(t : ℤ)) (-1)).orders
    let O' := (window X (-((t + JH Y m : ℕ) : ℤ)) (-1)).orders
    (window X (-((t + JH Y m : ℕ) : ℤ)) (-1)).burgers = [] ∧
      O.count (.ord .H) ≤ O'.count (.ord .H) + m ∧
      m + O'.count (.ord .H) ≤ O.count (.ord .H) + O.count .flex ∧
      (O'.count (.ord .C) : ℤ) + LH Y m ≤ O.count (.ord .C) + O.count .flex ∧
      (O.count (.ord .C) : ℤ) ≤ O'.count (.ord .C) + LH Y m ∧
      O'.count .flex ≤ O.count .flex ∧
      (NC Y (JH Y m) : ℤ) - LH Y m ≤ fvd_cf O' ∧
      fvd_hf O ≤ fvd_hf O' + m := by
  intro Y O O'
  obtain ⟨r1, r2, r3, r4⟩ := fve_W_recH (Y := Y) hm hJ
  set R := window Y (-(JH Y m : ℤ)) (-1) with hR
  have hnil : (fvd_R_run R.burgers O).1 = [] := fve_W_run_nil _ _ (by rw [r2]; exact hH)
    (by rw [r3]; exact hC)
  have hw := fve_W_block X t (JH Y m)
  rw [← hR, hnil, hP] at hw
  have hO' : O' = R.orders ++ (fvd_R_run R.burgers O).2 := by simp only [O', hw]; rfl
  obtain ⟨a1, a2, a3⟩ := fve_W_allC_count r1
  have l1 := fve_W_run_lower .H R.burgers O
  have l2 := fve_W_run_lower .C R.burgers O
  have u1 := fve_W_run_upper .H R.burgers O
  have u2 := fve_W_run_upper .C R.burgers O
  have f1 := fve_W_run_flex R.burgers O
  rw [hnil] at u1 u2
  simp only [List.count_nil] at u1 u2
  rw [r2] at l1 u1; rw [r3] at l2 u2
  set u := (fvd_R_run R.burgers O).2 with hu
  have cf1 := fve_W_cf_allC R.orders u r1
  have hf1 := fve_W_hf_allC R.orders u r1
  have hf2 := fve_W_hf_run R.burgers O
  rw [r2] at hf2
  refine ⟨by rw [hw]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO', List.count_append]; omega
  · rw [hO', List.count_append]; omega
  · rw [hO', List.count_append]; push_cast; omega
  · rw [hO', List.count_append]; push_cast; omega
  · rw [hO', List.count_append]; omega
  · rw [hO', cf1]; omega
  · rw [hO', hf1]; omega

/-- **Cheeseburger-record step.** -/
theorem fve_W_stageC {X : Seq} {t m : ℕ} (hm : 1 ≤ m) (hP : (window X (-(t : ℤ)) (-1)).burgers = [])
    (hJ : 1 ≤ JH (swapSeq (shiftBy (-(t : ℤ)) X)) m)
    (hC : m ≤ (window X (-(t : ℤ)) (-1)).orders.count (.ord .C))
    (hH : NC (swapSeq (shiftBy (-(t : ℤ)) X)) (JH (swapSeq (shiftBy (-(t : ℤ)) X)) m) ≤
      (window X (-(t : ℤ)) (-1)).orders.count (.ord .H)) :
    let Y := swapSeq (shiftBy (-(t : ℤ)) X)
    let O := (window X (-(t : ℤ)) (-1)).orders
    let O' := (window X (-((t + JH Y m : ℕ) : ℤ)) (-1)).orders
    (window X (-((t + JH Y m : ℕ) : ℤ)) (-1)).burgers = [] ∧
      O.count (.ord .C) ≤ O'.count (.ord .C) + m ∧
      m + O'.count (.ord .C) ≤ O.count (.ord .C) + O.count .flex ∧
      (O'.count (.ord .H) : ℤ) + LH Y m ≤ O.count (.ord .H) + O.count .flex ∧
      (O.count (.ord .H) : ℤ) ≤ O'.count (.ord .H) + LH Y m ∧
      O'.count .flex ≤ O.count .flex ∧
      (NC Y (JH Y m) : ℤ) - LH Y m ≤ fvd_hf O' ∧
      fvd_cf O ≤ fvd_cf O' + m := by
  intro Y O O'
  obtain ⟨r1, r2, r3', r4'⟩ := fve_W_recC hm hJ
  set R := window (shiftBy (-(t : ℤ)) X) (-(JH Y m : ℤ)) (-1) with hR
  have r3 : R.burgers.count .H = NC Y (JH Y m) := r3'
  have r4 : (R.orders.count (.ord .H) : ℤ) = NC Y (JH Y m) - LH Y m := r4'
  clear r3' r4'
  have hnil : (fvd_R_run R.burgers O).1 = [] := fve_W_run_nil _ _ (by rw [r3]; exact hH)
    (by rw [r2]; exact hC)
  have hw := fve_W_block X t (JH Y m)
  rw [← hR, hnil, hP] at hw
  have hO' : O' = R.orders ++ (fvd_R_run R.burgers O).2 := by simp only [O', hw]; rfl
  obtain ⟨a1, a2, a3⟩ := fve_W_allH_count r1
  have l1 := fve_W_run_lower .H R.burgers O
  have l2 := fve_W_run_lower .C R.burgers O
  have u1 := fve_W_run_upper .H R.burgers O
  have u2 := fve_W_run_upper .C R.burgers O
  have f1 := fve_W_run_flex R.burgers O
  rw [hnil] at u1 u2
  simp only [List.count_nil] at u1 u2
  rw [r3] at l1 u1; rw [r2] at l2 u2
  set u := (fvd_R_run R.burgers O).2 with hu
  have cf1 := fve_W_cf_allH R.orders u r1
  have hf1 := fve_W_hf_allH R.orders u r1
  have cf2 := fve_W_cf_run R.burgers O
  rw [r2] at cf2
  refine ⟨by rw [hw]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO', List.count_append]; omega
  · rw [hO', List.count_append]; omega
  · rw [hO', List.count_append]; push_cast; omega
  · rw [hO', List.count_append]; push_cast; omega
  · rw [hO', List.count_append]; omega
  · rw [hO', hf1]; omega
  · rw [hO', cf1]; omega

end FV
