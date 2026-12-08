import FV.CompletionDefs

/-!
# FV result 31 (`prop:lc-lower`): list-level feeding lemmas

Counting facts for `fvd_R_run s x` (feed the orders `x` to the burger stack `s`), used in the
deterministic matching part of Proposition `lc-lower` (tex l.3240-3345).
-/

open Sheffield

noncomputable section

namespace FV

lemma fve_W_run_sub (s : List Burger) (x : List Demand) : (fvd_R_run s x).2.Sublist x := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]; exact (ih s).cons_cons o
    · simp only [fvd_R_run, hext]; exact (ih s').cons o

/-- Every `b`-order not left over consumed a `b`-burger (weak form). -/
lemma fve_W_run_lower (c : Burger) (s : List Burger) (x : List Demand) :
    x.count (.ord c) ≤ (fvd_R_run s x).2.count (.ord c) + s.count c := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]
      have := ih s
      rcases o with (_ | _) | _ <;> rcases c with _ | _ <;> simp <;> omega
    · simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      have := ih s'
      have h1 := hc c
      rcases o with (_ | _) | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
        simp [Demand.fills] at hP h1 <;> simp <;> omega

/-- Every removed `b`-burger was removed by a `b`-order or a flexible order. -/
lemma fve_W_run_upper (c : Burger) (s : List Burger) (x : List Demand) :
    s.count c + (fvd_R_run s x).2.count (.ord c) ≤
      x.count (.ord c) + x.count .flex + (fvd_R_run s x).1.count c := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]
      have := ih s
      rcases o with (_ | _) | _ <;> rcases c with _ | _ <;> simp <;> omega
    · simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      have := ih s'
      have h1 := hc c
      rcases o with (_ | _) | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
        simp [Demand.fills] at hP h1 <;> simp <;> omega

lemma fve_W_run_flex (s : List Burger) (x : List Demand) :
    (fvd_R_run s x).2.count .flex ≤ x.count .flex :=
  (fve_W_run_sub s x).count_le _

/-- No `b`-burger is left if there are at least as many `b`-orders as `b`-burgers. -/
lemma fve_W_run_noleft (c : Burger) (s : List Burger) (x : List Demand)
    (h : s.count c ≤ x.count (.ord c)) : (fvd_R_run s x).1.count c = 0 := by
  induction x generalizing s with
  | nil => simpa [fvd_R_run] using h
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]
      have hall := fvd_R_ex_none hext
      by_cases ho : o = .ord c
      · subst ho
        have h0 : s.count c = 0 := by
          rw [List.count_eq_zero]; intro hm
          have := hall _ hm; simp [Demand.fills] at this
        have := (fvd_R_run_sublist s os).count_le c
        omega
      · apply ih
        have : (o :: os).count (.ord c) = os.count (.ord c) := by
          rw [List.count_cons]; simp only [beq_iff_eq, ho, ite_false, add_zero]
        omega
    · simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      apply ih
      have h1 := hc c
      rcases o with (_ | _) | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;>
        simp [Demand.fills] at hP h1 h <;> simp at h ⊢ <;> omega

lemma fve_W_run_nil (s : List Burger) (x : List Demand) (hH : s.count .H ≤ x.count (.ord .H))
    (hC : s.count .C ≤ x.count (.ord .C)) : (fvd_R_run s x).1 = [] :=
  fvd_R_nil_of_count (fve_W_run_noleft .C s x hC) (fve_W_run_noleft .H s x hH)

lemma fve_W_cf_run (s : List Burger) (x : List Demand) :
    fvd_cf x ≤ fvd_cf (fvd_R_run s x).2 + s.count .C := by
  induction x generalizing s with
  | nil => simp [fvd_R_run, fvd_R_cf_nil]
  | cons o os ih =>
    rcases o with (_ | _) | _
    · rw [fvd_R_cf_ordC]
      rcases hext : extractLast (Demand.ord .C).fills s with _ | ⟨b, s'⟩
      · simp only [fvd_R_run, hext, fvd_R_cf_ordC]; have := ih s; omega
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .C
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_R_run, hext]; have := ih s'; simp at h1; omega
    · rw [fvd_R_cf_ordH]
      rcases hext : extractLast (Demand.ord .H).fills s with _ | ⟨b, s'⟩
      · simp only [fvd_R_run, hext, fvd_R_cf_ordH]; exact ih s
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .C
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_R_run, hext]; have := ih s'; simp at h1; omega
    · rw [fvd_R_cf_flex]; omega

lemma fve_W_hf_run (s : List Burger) (x : List Demand) :
    fvd_hf x ≤ fvd_hf (fvd_R_run s x).2 + s.count .H := by
  induction x generalizing s with
  | nil => simp [fvd_R_run, fvd_R_hf_nil]
  | cons o os ih =>
    rcases o with (_ | _) | _
    · rw [fvd_R_hf_ordC]
      rcases hext : extractLast (Demand.ord .C).fills s with _ | ⟨b, s'⟩
      · simp only [fvd_R_run, hext, fvd_R_hf_ordC]; exact ih s
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .H
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_R_run, hext]; have := ih s'; simp at h1; omega
    · rw [fvd_R_hf_ordH]
      rcases hext : extractLast (Demand.ord .H).fills s with _ | ⟨b, s'⟩
      · simp only [fvd_R_run, hext, fvd_R_hf_ordH]; have := ih s; omega
      · obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
        have h1 := hc .H
        cases b <;> simp [Demand.fills] at hP
        simp only [fvd_R_run, hext]; have := ih s'; simp at h1; omega
    · rw [fvd_R_hf_flex]; omega

lemma fve_W_len_run (s : List Burger) (x : List Demand) :
    x.length + (fvd_R_run s x).1.length = (fvd_R_run s x).2.length + s.length := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext, List.length_cons]; have := ih s; omega
    · simp only [fvd_R_run, hext, List.length_cons]
      obtain ⟨l1, l2, rfl, rfl, -, -⟩ := Sheffield.Proved.extractLast_spec _ _ _ _ hext
      have := ih (l1 ++ l2); simp at this ⊢; omega

/-- If a hamburger survives, every unmatched order is a cheeseburger order. -/
lemma fve_W_run_H_mem (s : List Burger) (x : List Demand) (h : Burger.H ∈ (fvd_R_run s x).1) :
    ∀ o ∈ (fvd_R_run s x).2, o = .ord .C := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext] at h ⊢
      intro o' ho'
      rcases List.mem_cons.1 ho' with rfl | ho'
      · have hmem : Burger.H ∈ s := (fvd_R_run_sublist s os).subset h
        have := fvd_R_ex_none hext _ hmem
        rcases o' with (_ | _) | _ <;> simp [Demand.fills] at this ⊢
      · exact ih s h o' ho'
    · simp only [fvd_R_run, hext] at h ⊢
      exact ih s' h

lemma fve_W_len_dem (x : List Demand) :
    x.length = x.count (.ord .H) + x.count (.ord .C) + x.count .flex := by
  induction x with
  | nil => simp
  | cons o os ih => rcases o with (_ | _) | _ <;> simp <;> omega

lemma fve_W_len_bur (s : List Burger) : s.length = s.count .H + s.count .C := by
  induction s with
  | nil => simp
  | cons b bs ih => rcases b with _ | _ <;> simp <;> omega

lemma fve_W_allC_count {A : List Demand} (hA : ∀ o ∈ A, o = .ord .C) :
    A.count (.ord .C) = A.length ∧ A.count (.ord .H) = 0 ∧ A.count .flex = 0 := by
  refine ⟨List.count_eq_length.2 fun o ho => by simp [hA o ho], List.count_eq_zero.2 fun hm => ?_,
    List.count_eq_zero.2 fun hm => ?_⟩
  · have := hA _ hm; simp at this
  · have := hA _ hm; simp at this

lemma fve_W_allH_count {A : List Demand} (hA : ∀ o ∈ A, o = .ord .H) :
    A.count (.ord .H) = A.length ∧ A.count (.ord .C) = 0 ∧ A.count .flex = 0 := by
  refine ⟨List.count_eq_length.2 fun o ho => by simp [hA o ho], List.count_eq_zero.2 fun hm => ?_,
    List.count_eq_zero.2 fun hm => ?_⟩
  · have := hA _ hm; simp at this
  · have := hA _ hm; simp at this

lemma fve_W_cf_allC (A B : List Demand) (hA : ∀ o ∈ A, o = .ord .C) :
    fvd_cf (A ++ B) = A.length + fvd_cf B := by
  induction A with
  | nil => simp
  | cons o os ih =>
    rw [hA o (by simp), List.cons_append, fvd_R_cf_ordC, ih fun o' h => hA o' (by simp [h])]
    simp; omega

lemma fve_W_hf_allC (A B : List Demand) (hA : ∀ o ∈ A, o = .ord .C) :
    fvd_hf (A ++ B) = fvd_hf B := by
  induction A with
  | nil => simp
  | cons o os ih =>
    rw [hA o (by simp), List.cons_append, fvd_R_hf_ordC, ih fun o' h => hA o' (by simp [h])]

lemma fve_W_cf_allH (A B : List Demand) (hA : ∀ o ∈ A, o = .ord .H) :
    fvd_cf (A ++ B) = fvd_cf B := by
  induction A with
  | nil => simp
  | cons o os ih =>
    rw [hA o (by simp), List.cons_append, fvd_R_cf_ordH, ih fun o' h => hA o' (by simp [h])]

lemma fve_W_hf_allH (A B : List Demand) (hA : ∀ o ∈ A, o = .ord .H) :
    fvd_hf (A ++ B) = A.length + fvd_hf B := by
  induction A with
  | nil => simp
  | cons o os ih =>
    rw [hA o (by simp), List.cons_append, fvd_R_hf_ordH, ih fun o' h => hA o' (by simp [h])]
    simp; omega

/-- Parity of a reduced word. -/
lemma fve_W_step_len (r : Reduced) (a : Sym) :
    (r.step a).length = r.length + 1 ∨ (r.step a).length + 1 = r.length := by
  obtain ⟨os, bs⟩ := r
  rcases a with b | b | _
  · left; simp [Reduced.step, Reduced.length]; omega
  all_goals
    simp only [Reduced.step, Reduced.fill]
    split
    · rename_i h
      obtain ⟨l1, l2, h1, h2, -, -⟩ := Sheffield.Proved.extractLast_spec _ _ _ _ h
      right; simp only [Reduced.length] at *; subst h1 h2; simp; omega
    · left; simp [Reduced.length]; omega

lemma fve_W_reduce_parity (w : List Sym) : Even ((reduce w).length + w.length) := by
  unfold reduce
  have key : ∀ (w : List Sym) (r : Reduced), Even ((w.foldl Reduced.step r).length + w.length + r.length) := by
    intro w
    induction w with
    | nil => intro r; simp
    | cons a w ih =>
      intro r
      rw [List.foldl_cons, List.length_cons]
      have := ih (r.step a)
      rcases fve_W_step_len r a with h | h
      · rw [h] at this
        have e : (List.foldl Reduced.step (r.step a) w).length + (w.length + 1) + r.length =
          (List.foldl Reduced.step (r.step a) w).length + w.length + (r.length + 1) := by ring
        rw [e]; exact this
      · rw [← h]
        have e : (List.foldl Reduced.step (r.step a) w).length + (w.length + 1) +
            ((r.step a).length + 1) =
          (List.foldl Reduced.step (r.step a) w).length + w.length + (r.step a).length + 2 := by
          ring
        rw [e]; exact this.add (by decide)
  have := key w Reduced.empty
  simpa [Reduced.length, Reduced.empty] using this

end FV
