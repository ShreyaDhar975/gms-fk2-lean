import FV.ShieldDefs

/-!
# FV §7: list-level combinatorics of feeding orders to a burger stack

`fvd_R_run s x`: feed the orders `x` (left to right) to the burger stack `s` (bottom to top,
top = last element); each order consumes the topmost burger it can fill (same rule as
`Reduced.fill` and `fvd_shieldOK`). Returns the remaining stack and the unmatched orders
(in their original order).
-/

open Sheffield

noncomputable section

namespace FV

/-- Feed orders to a burger stack: (remaining stack, unmatched orders). -/
def fvd_R_run : List Burger → List Demand → List Burger × List Demand
  | s, [] => (s, [])
  | s, o :: os =>
    match extractLast o.fills s with
    | some (_, s') => fvd_R_run s' os
    | none => ((fvd_R_run s os).1, o :: (fvd_R_run s os).2)

/-- No flexible order of `x` consumes a cheeseburger when `x` is fed to `s`. -/
def fvd_R_noFC : List Burger → List Demand → Bool
  | _, [] => true
  | s, o :: os =>
    match extractLast o.fills s with
    | some (b, s') => if o = .flex ∧ b = .C then false else fvd_R_noFC s' os
    | none => fvd_R_noFC s os


lemma fvd_R_ex_some {P : Burger → Bool} {s s' : List Burger} {b : Burger}
    (h : extractLast P s = some (b, s')) :
    s'.Sublist s ∧ P b = true ∧ b ∈ s ∧
      ∀ c, s.count c = s'.count c + (if b = c then 1 else 0) := by
  obtain ⟨l1, l2, rfl, rfl, hP, -⟩ := Sheffield.Proved.extractLast_spec P s b s' h
  refine ⟨(List.sublist_cons_self b l2).append_left l1, hP, by simp, fun c => ?_⟩
  by_cases hbc : b = c
  · subst hbc; simp [List.count_append]; omega
  · simp [List.count_append, hbc]

lemma fvd_R_ex_none {P : Burger → Bool} {s : List Burger}
    (h : extractLast P s = none) : ∀ y ∈ s, P y = false :=
  Sheffield.Proved.extractLast_none P s h

lemma fvd_R_pre_ord (b : Burger) (l : List Demand) :
    fvd_pre (.ord b :: l) = .ord b :: fvd_pre l := by
  simp [fvd_pre]

lemma fvd_R_pre_flex (l : List Demand) : fvd_pre (.flex :: l) = [] := by
  simp [fvd_pre]

lemma fvd_R_hf_ordH (l : List Demand) : fvd_hf (.ord .H :: l) = fvd_hf l + 1 := by
  simp [fvd_hf, fvd_R_pre_ord]
lemma fvd_R_hf_ordC (l : List Demand) : fvd_hf (.ord .C :: l) = fvd_hf l := by
  simp [fvd_hf, fvd_R_pre_ord]
lemma fvd_R_cf_ordH (l : List Demand) : fvd_cf (.ord .H :: l) = fvd_cf l := by
  simp [fvd_cf, fvd_R_pre_ord]
lemma fvd_R_cf_ordC (l : List Demand) : fvd_cf (.ord .C :: l) = fvd_cf l + 1 := by
  simp [fvd_cf, fvd_R_pre_ord]
lemma fvd_R_hf_flex (l : List Demand) : fvd_hf (.flex :: l) = 0 := by
  simp [fvd_hf, fvd_R_pre_flex]
lemma fvd_R_cf_flex (l : List Demand) : fvd_cf (.flex :: l) = 0 := by
  simp [fvd_cf, fvd_R_pre_flex]
lemma fvd_R_hf_nil : fvd_hf [] = 0 := by simp [fvd_hf, fvd_pre]
lemma fvd_R_cf_nil : fvd_cf [] = 0 := by simp [fvd_cf, fvd_pre]

lemma fvd_R_nil_of_count {s : List Burger} (hC : s.count .C = 0) (hH : s.count .H = 0) :
    s = [] := by
  rcases s with _ | ⟨b, s⟩
  · rfl
  · cases b <;> simp at hC hH

lemma fvd_R_shieldOK_of_C_not_mem {s : List Burger} (x : List Demand) (h : Burger.C ∉ s) :
    fvd_shieldOK s x = true := by
  induction x generalizing s with
  | nil => simp [fvd_shieldOK, h]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_shieldOK, hext]; exact ih h
    · obtain ⟨hsub, -, hb, -⟩ := fvd_R_ex_some hext
      simp only [fvd_shieldOK, hext]
      split_ifs with hc
      · exact absurd hb (hc.2 ▸ h)
      · exact ih (fun hm => h (hsub.subset hm))

lemma fvd_R_extractLast_append {α : Type*} (P : α → Bool) (t s : List α) :
    extractLast P (t ++ s) =
      match extractLast P s with
      | some (b, s') => some (b, t ++ s')
      | none => (extractLast P t).map (fun q => (q.1, q.2 ++ s)) := by
  rcases h : extractLast P s with _ | ⟨b, s'⟩
  · exact Sheffield.Proved.extractLast_append_none P t s h
  · exact Sheffield.Proved.extractLast_append_some P t s b s' h

lemma fvd_R_run_append_stack (t s : List Burger) (x : List Demand) :
    fvd_R_run (t ++ s) x =
      ((fvd_R_run t (fvd_R_run s x).2).1 ++ (fvd_R_run s x).1,
        (fvd_R_run t (fvd_R_run s x).2).2) := by
  induction x generalizing t s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hs : extractLast o.fills s with _ | ⟨b, s'⟩
    · rcases ht : extractLast o.fills t with _ | ⟨b, t'⟩
      · have e : extractLast o.fills (t ++ s) = none := by
          rw [fvd_R_extractLast_append, hs]; simp [ht]
        simp only [fvd_R_run, e, hs, ht, ih]
      · have e : extractLast o.fills (t ++ s) = some (b, t' ++ s) := by
          rw [fvd_R_extractLast_append, hs]; simp [ht]
        simp only [fvd_R_run, e, hs, ht, ih]
    · have e : extractLast o.fills (t ++ s) = some (b, t ++ s') := by
        rw [fvd_R_extractLast_append, hs]
      simp only [fvd_R_run, e, hs, ih]

lemma fvd_R_shieldOK_append_stack (t s : List Burger) (x : List Demand) :
    fvd_shieldOK (t ++ s) x = (fvd_shieldOK s x && fvd_shieldOK t (fvd_R_run s x).2) := by
  induction x generalizing t s with
  | nil => simp [fvd_shieldOK, fvd_R_run, Bool.and_comm]
  | cons o os ih =>
    rcases hs : extractLast o.fills s with _ | ⟨b, s'⟩
    · rcases ht : extractLast o.fills t with _ | ⟨b, t'⟩
      · have e : extractLast o.fills (t ++ s) = none := by
          rw [fvd_R_extractLast_append, hs]; simp [ht]
        simp only [fvd_shieldOK, fvd_R_run, e, hs, ht, ih]
      · have e : extractLast o.fills (t ++ s) = some (b, t' ++ s) := by
          rw [fvd_R_extractLast_append, hs]; simp [ht]
        simp only [fvd_shieldOK, fvd_R_run, e, hs, ht, ih]
        split_ifs <;> simp
    · have e : extractLast o.fills (t ++ s) = some (b, t ++ s') := by
        rw [fvd_R_extractLast_append, hs]
      simp only [fvd_shieldOK, fvd_R_run, e, hs, ih]
      split_ifs <;> simp

lemma fvd_R_run_append_orders (s : List Burger) (x y : List Demand) :
    fvd_R_run s (x ++ y) =
      ((fvd_R_run (fvd_R_run s x).1 y).1, (fvd_R_run s x).2 ++ (fvd_R_run (fvd_R_run s x).1 y).2) := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases h : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, List.cons_append, h, ih]
    · simp only [fvd_R_run, List.cons_append, h, ih]

lemma fvd_R_shieldOK_append_orders (s : List Burger) (x y : List Demand) :
    fvd_shieldOK s (x ++ y) = (fvd_R_noFC s x && fvd_shieldOK (fvd_R_run s x).1 y) := by
  induction x generalizing s with
  | nil => simp [fvd_R_run, fvd_R_noFC]
  | cons o os ih =>
    rcases h : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_shieldOK, fvd_R_noFC, fvd_R_run, List.cons_append, h, ih]
    · simp only [fvd_shieldOK, fvd_R_noFC, fvd_R_run, List.cons_append, h, ih]
      split_ifs <;> simp

lemma fvd_R_noFC_of_not_mem (s : List Burger) (x : List Demand) (h : Demand.flex ∉ x) :
    fvd_R_noFC s x = true := by
  induction x generalizing s with
  | nil => rfl
  | cons o os ih =>
    have ho : o ≠ Demand.flex := by rintro rfl; exact h (by simp)
    have hos : Demand.flex ∉ os := fun hm => h (List.mem_cons_of_mem _ hm)
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_noFC, hext]; exact ih s hos
    · simp only [fvd_R_noFC, hext]
      simp [ho, ih s' hos]

lemma fvd_R_run_sublist (s : List Burger) (x : List Demand) : (fvd_R_run s x).1.Sublist s := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]; exact ih s
    · simp only [fvd_R_run, hext]; exact (ih s').trans (fvd_R_ex_some hext).1

lemma fvd_R_C_not_mem_of_shieldOK {s : List Burger} {x : List Demand}
    (h : fvd_shieldOK s x = true) : Burger.C ∉ (fvd_R_run s x).1 := by
  induction x generalizing s with
  | nil => simpa [fvd_shieldOK, fvd_R_run] using h
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_shieldOK, hext] at h; simp only [fvd_R_run, hext]; exact ih h
    · simp only [fvd_shieldOK, hext] at h; simp only [fvd_R_run, hext]
      split_ifs at h
      exact ih h

lemma fvd_R_count_H_le (s : List Burger) (x : List Demand) :
    s.count .H ≤ x.count (.ord .H) + x.count .flex + (fvd_R_run s x).1.count .H := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]
      have := ih s
      rcases o with (_ | _) | _ <;> simp <;> omega
    · simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      have := ih s'
      have h1 := hc .H
      rcases o with (_ | _) | _ <;> rcases b with _ | _ <;>
        simp [Demand.fills] at hP h1 <;> simp <;> omega

lemma fvd_R_count_H_eq_of_shieldOK {s : List Burger} {x : List Demand}
    (h : fvd_shieldOK s x = true) (hH : Burger.H ∈ (fvd_R_run s x).1) :
    s.count .H = x.count (.ord .H) + x.count .flex + (fvd_R_run s x).1.count .H := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_shieldOK, hext] at h
      simp only [fvd_R_run, hext] at hH ⊢
      have := ih h hH
      have hall := fvd_R_ex_none hext
      have hmem : Burger.H ∈ s := (fvd_R_run_sublist s os).subset hH
      have hf := hall _ hmem
      rcases o with (_ | _) | _ <;> simp [Demand.fills] at hf; simp; omega
    · simp only [fvd_shieldOK, hext] at h
      simp only [fvd_R_run, hext] at hH ⊢
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      split_ifs at h with hcond
      have := ih h hH
      have h1 := hc .H
      rcases o with (_ | _) | _ <;> rcases b with _ | _ <;>
        simp [Demand.fills] at hP h1 hcond <;> simp <;> omega

lemma fvd_R_shieldOK_of_count_C {s : List Burger} {x : List Demand}
    (h : s.count .C ≤ fvd_cf x) : fvd_shieldOK s x = true := by
  induction x generalizing s with
  | nil =>
    rw [fvd_R_cf_nil, Nat.le_zero, List.count_eq_zero] at h
    exact fvd_R_shieldOK_of_C_not_mem _ h
  | cons o os ih =>
    rcases o with (_ | _) | _
    · rw [fvd_R_cf_ordC] at h
      rcases hext : extractLast (Demand.ord .C).fills s with _ | ⟨b, s'⟩
      · apply fvd_R_shieldOK_of_C_not_mem
        intro hm
        have := fvd_R_ex_none hext _ hm
        simp [Demand.fills] at this
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .C
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_shieldOK, hext]
        simp only [reduceCtorEq, false_and, ite_false]
        apply ih
        simp at h1
        omega
    · rw [fvd_R_cf_ordH] at h
      rcases hext : extractLast (Demand.ord .H).fills s with _ | ⟨b, s'⟩
      · simp only [fvd_shieldOK, hext]; exact ih h
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .C
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_shieldOK, hext]
        simp only [reduceCtorEq, false_and, ite_false]
        apply ih
        simp at h1
        omega
    · rw [fvd_R_cf_flex, Nat.le_zero, List.count_eq_zero] at h
      exact fvd_R_shieldOK_of_C_not_mem _ h

lemma fvd_R_count_C_le_of_shieldOK {s : List Burger} {x : List Demand}
    (hH : s.count .H ≤ fvd_hf x) (h : fvd_shieldOK s x = true) : s.count .C ≤ fvd_cf x := by
  induction x generalizing s with
  | nil =>
    simp [fvd_shieldOK] at h
    simp [List.count_eq_zero_of_not_mem h]
  | cons o os ih =>
    rcases o with (_ | _) | _
    · rw [fvd_R_cf_ordC]
      rw [fvd_R_hf_ordC] at hH
      rcases hext : extractLast (Demand.ord .C).fills s with _ | ⟨b, s'⟩
      · have : s.count .C = 0 := by
          rw [List.count_eq_zero]
          intro hm
          have := fvd_R_ex_none hext _ hm
          simp [Demand.fills] at this
        omega
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .C
        have h2 := hc .H
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_shieldOK, hext] at h
        simp only [reduceCtorEq, false_and, ite_false] at h
        simp at h1 h2
        have := ih (s := s') (by omega) h
        omega
    · rw [fvd_R_cf_ordH]
      rw [fvd_R_hf_ordH] at hH
      rcases hext : extractLast (Demand.ord .H).fills s with _ | ⟨b, s'⟩
      · have : s.count .H = 0 := by
          rw [List.count_eq_zero]
          intro hm
          have := fvd_R_ex_none hext _ hm
          simp [Demand.fills] at this
        simp only [fvd_shieldOK, hext] at h
        exact ih (by omega) h
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .C
        have h2 := hc .H
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_shieldOK, hext] at h
        simp only [reduceCtorEq, false_and, ite_false] at h
        simp at h1 h2
        have := ih (s := s') (by omega) h
        omega
    · rw [fvd_R_cf_flex]
      rw [fvd_R_hf_flex, Nat.le_zero, List.count_eq_zero] at hH
      rcases hext : extractLast Demand.flex.fills s with _ | ⟨b, s'⟩
      · rw [Nat.le_zero, List.count_eq_zero]
        intro hm
        have := fvd_R_ex_none hext _ hm
        simp [Demand.fills] at this
      · obtain ⟨-, -, hb, -⟩ := fvd_R_ex_some hext
        cases b
        · simp [fvd_shieldOK, hext] at h
        · exact absurd hb hH

/-- Feeding a stack that the prefix (before the first flexible order) can absorb. -/
lemma fvd_R_run_prefix {s : List Burger} {x : List Demand}
    (hH : s.count .H ≤ fvd_hf x) (hC : s.count .C ≤ fvd_cf x) :
    (fvd_R_run s x).1 = [] ∧
      fvd_hf (fvd_R_run s x).2 = fvd_hf x - s.count .H ∧
      fvd_cf (fvd_R_run s x).2 = fvd_cf x - s.count .C ∧
      (fvd_R_run s x).2.count (.ord .H) = x.count (.ord .H) - s.count .H ∧
      (fvd_R_run s x).2.count (.ord .C) = x.count (.ord .C) - s.count .C ∧
      (fvd_R_run s x).2.count .flex = x.count .flex := by
  induction x generalizing s with
  | nil =>
    rw [fvd_R_hf_nil, Nat.le_zero] at hH
    rw [fvd_R_cf_nil, Nat.le_zero] at hC
    obtain rfl := fvd_R_nil_of_count hC hH
    simp [fvd_R_run, fvd_R_hf_nil, fvd_R_cf_nil]
  | cons o os ih =>
    rcases o with (_ | _) | _
    · rw [fvd_R_hf_ordC] at hH ⊢
      rw [fvd_R_cf_ordC] at hC ⊢
      rcases hext : extractLast (Demand.ord .C).fills s with _ | ⟨b, s'⟩
      · have h0 : s.count .C = 0 := by
          rw [List.count_eq_zero]
          intro hm
          have := fvd_R_ex_none hext _ hm
          simp [Demand.fills] at this
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hH (by omega)
        simp only [fvd_R_run, hext]
        refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [fvd_R_hf_ordC, h2]
        · rw [fvd_R_cf_ordC, h3]; omega
        · simp [ h4]
        · simp [ h5]; omega
        · simp [ h6]
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have hc1 := hc .C
        have hc2 := hc .H
        cases b <;> simp [Demand.fills] at hP
        simp at hc1 hc2
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (s := s') (by omega) (by omega)
        simp only [fvd_R_run, hext]
        refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h2]; omega
        · rw [h3]; omega
        · simp [ h4]; omega
        · simp [ h5]; omega
        · simp [ h6]
    · rw [fvd_R_hf_ordH] at hH ⊢
      rw [fvd_R_cf_ordH] at hC ⊢
      rcases hext : extractLast (Demand.ord .H).fills s with _ | ⟨b, s'⟩
      · have h0 : s.count .H = 0 := by
          rw [List.count_eq_zero]
          intro hm
          have := fvd_R_ex_none hext _ hm
          simp [Demand.fills] at this
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega) hC
        simp only [fvd_R_run, hext]
        refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [fvd_R_hf_ordH, h2]; omega
        · rw [fvd_R_cf_ordH, h3]
        · simp [ h4]; omega
        · simp [ h5]
        · simp [ h6]
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have hc1 := hc .C
        have hc2 := hc .H
        cases b <;> simp [Demand.fills] at hP
        simp at hc1 hc2
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (s := s') (by omega) (by omega)
        simp only [fvd_R_run, hext]
        refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h2]; omega
        · rw [h3]; omega
        · simp [ h4]; omega
        · simp [ h5]; omega
        · simp [ h6]
    · rw [fvd_R_hf_flex, Nat.le_zero] at hH
      rw [fvd_R_cf_flex, Nat.le_zero] at hC
      obtain rfl := fvd_R_nil_of_count hC hH
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (s := []) (by simp) (by simp)
      have e : extractLast Demand.flex.fills ([] : List Burger) = none := rfl
      simp only [fvd_R_run, e]
      refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
      · simp [fvd_R_hf_flex]
      · simp [fvd_R_cf_flex]
      · simp [ h4]
      · simp [ h5]
      · simp [ h6]

lemma fvd_R_pre_append {c y : List Demand} (h : Demand.flex ∉ c) :
    fvd_pre (c ++ y) = c ++ fvd_pre y := by
  induction c with
  | nil => rfl
  | cons o os ih =>
    have ho : o ≠ Demand.flex := by rintro rfl; exact h (by simp)
    have hos : Demand.flex ∉ os := fun hm => h (List.mem_cons_of_mem _ hm)
    rcases o with b | _
    · rw [List.cons_append, fvd_R_pre_ord, ih hos, List.cons_append]
    · exact absurd rfl ho

lemma fvd_R_hf_append {c y : List Demand} (h : Demand.flex ∉ c) :
    fvd_hf (c ++ y) = c.count (.ord .H) + fvd_hf y := by
  simp [fvd_hf, fvd_R_pre_append h, List.count_append]

lemma fvd_R_cf_append {c y : List Demand} (h : Demand.flex ∉ c) :
    fvd_cf (c ++ y) = c.count (.ord .C) + fvd_cf y := by
  simp [fvd_cf, fvd_R_pre_append h, List.count_append]

lemma fvd_R_hf_le_count (x : List Demand) : fvd_hf x ≤ x.count (.ord .H) := by
  exact (List.takeWhile_sublist _).count_le _

lemma fvd_R_cf_le_count (x : List Demand) : fvd_cf x ≤ x.count (.ord .C) := by
  exact (List.takeWhile_sublist _).count_le _

end FV
