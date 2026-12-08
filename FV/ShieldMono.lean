import FV.ShieldDefs

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## One order acting on a burger stack -/

/-- The stack after the order `o` consumes the topmost burger it can fill (if any). -/
def fvd_M_step (o : Demand) (s : List Burger) : List Burger :=
  match extractLast o.fills s with
  | some (_, s') => s'
  | none => s

/-- The burger consumed by `o` (if any). -/
def fvd_M_top (o : Demand) (s : List Burger) : Option Burger :=
  (extractLast o.fills s).map Prod.fst

lemma fvd_M_extractLast_cons {α : Type*} (P : α → Bool) (a : α) (l : List α) :
    extractLast P (a :: l) =
      match extractLast P l with
      | some (x, l') => some (x, a :: l')
      | none => if P a then some (a, l) else none := rfl

lemma fvd_M_extractLast_none {α : Type*} (P : α → Bool) (l : List α) :
    extractLast P l = none ↔ l.any P = false := by
  induction l with
  | nil => simp [extractLast]
  | cons a l ih =>
    rw [fvd_M_extractLast_cons]
    rcases h : extractLast P l with _ | ⟨x, l'⟩
    · have := ih.1 h
      simp [this]
    · have : l.any P = true := by
        by_contra hc; simp only [Bool.not_eq_true] at hc; rw [ih.2 hc] at h; cases h
      simp at this ⊢
      obtain ⟨y, hy, hy'⟩ := this
      exact fun _ => ⟨y, hy, hy'⟩

lemma fvd_M_step_nil (o : Demand) : fvd_M_step o [] = [] := rfl

lemma fvd_M_step_cons (o : Demand) (a : Burger) (l : List Burger) :
    fvd_M_step o (a :: l) =
      if l.any o.fills then a :: fvd_M_step o l else if o.fills a then l else a :: l := by
  unfold fvd_M_step
  rw [fvd_M_extractLast_cons]
  rcases h : extractLast o.fills l with _ | ⟨x, l'⟩
  · have := (fvd_M_extractLast_none _ _).1 h
    simp only [this]
    by_cases ha : o.fills a <;> simp [ha]
  · have : l.any o.fills = true := by
      by_contra hc; simp only [Bool.not_eq_true] at hc
      rw [(fvd_M_extractLast_none _ _).2 hc] at h; cases h
    simp [this]

lemma fvd_M_top_cons (o : Demand) (a : Burger) (l : List Burger) :
    fvd_M_top o (a :: l) =
      if l.any o.fills then fvd_M_top o l else if o.fills a then some a else none := by
  unfold fvd_M_top
  rw [fvd_M_extractLast_cons]
  rcases h : extractLast o.fills l with _ | ⟨x, l'⟩
  · have := (fvd_M_extractLast_none _ _).1 h
    simp only [this]
    by_cases ha : o.fills a <;> simp [ha]
  · have : l.any o.fills = true := by
      by_contra hc; simp only [Bool.not_eq_true] at hc
      rw [(fvd_M_extractLast_none _ _).2 hc] at h; cases h
    simp [this]

lemma fvd_M_step_of_not_any {o : Demand} {l : List Burger} (h : l.any o.fills = false) :
    fvd_M_step o l = l := by
  unfold fvd_M_step; rw [(fvd_M_extractLast_none _ _).2 h]

lemma fvd_M_shieldOK_cons (s : List Burger) (o : Demand) (os : List Demand) :
    fvd_shieldOK s (o :: os) =
      if o = .flex ∧ fvd_M_top o s = some .C then false
      else fvd_shieldOK (fvd_M_step o s) os := by
  unfold fvd_M_top fvd_M_step
  rw [fvd_shieldOK]
  rcases h : extractLast o.fills s with _ | ⟨b, s'⟩
  · simp
  · simp

/-! ## Deleting cheeseburgers from a stack -/

/-- `fvd_M_Del s' s`: `s'` is obtained from `s` by deleting some cheeseburgers. -/
inductive fvd_M_Del : List Burger → List Burger → Prop
  | nil : fvd_M_Del [] []
  | cons (a : Burger) {l' l : List Burger} : fvd_M_Del l' l → fvd_M_Del (a :: l') (a :: l)
  | skipC {l' l : List Burger} : fvd_M_Del l' l → fvd_M_Del l' (.C :: l)

lemma fvd_M_Del_refl : ∀ l : List Burger, fvd_M_Del l l
  | [] => .nil
  | a :: l => .cons a (fvd_M_Del_refl l)

lemma fvd_M_Del_any {l' l : List Burger} (hD : fvd_M_Del l' l) (P : Burger → Bool)
    (h : l'.any P = true) : l.any P = true := by
  induction hD with
  | nil => exact h
  | cons a _ ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (ih h)
  | skipC _ ih =>
    simp only [List.any_cons, Bool.or_eq_true]; exact Or.inr (ih h)

lemma fvd_M_Del_anyH {l' l : List Burger} (hD : fvd_M_Del l' l) :
    l'.any (Demand.ord .H).fills = l.any (Demand.ord .H).fills := by
  induction hD with
  | nil => rfl
  | cons a _ ih => simp only [List.any_cons, ih]
  | skipC _ ih => simp [List.any_cons, ih, Demand.fills]

lemma fvd_M_Del_mem {l' l : List Burger} (hD : fvd_M_Del l' l) {b : Burger} (h : b ∈ l') :
    b ∈ l := by
  have := fvd_M_Del_any hD (fun x => x == b) (List.any_eq_true.2 ⟨b, h, by simp⟩)
  obtain ⟨y, hy, hyb⟩ := List.any_eq_true.1 this
  simp at hyb; exact hyb ▸ hy

lemma fvd_M_not_any_of_Del {l' l : List Burger} (hD : fvd_M_Del l' l) {P : Burger → Bool}
    (h : l.any P = false) : l'.any P = false := by
  by_contra hc; simp only [Bool.not_eq_false] at hc
  rw [fvd_M_Del_any hD P hc] at h; cases h

lemma fvd_M_Del_step_ord (b : Burger) {l' l : List Burger} (hD : fvd_M_Del l' l) :
    fvd_M_Del (fvd_M_step (.ord b) l') (fvd_M_step (.ord b) l) := by
  induction hD with
  | nil => exact .nil
  | @cons a l' l hD ih =>
    rw [fvd_M_step_cons, fvd_M_step_cons]
    by_cases h1 : l.any (Demand.ord b).fills = true
    · by_cases h2 : l'.any (Demand.ord b).fills = true
      · simp only [h1, h2, ite_true]; exact .cons a ih
      · have hb : b = .C := by
          cases b
          · rfl
          · exfalso; rw [fvd_M_Del_anyH hD] at h2; exact h2 h1
        subst hb
        simp only [Bool.not_eq_true] at h2
        rw [fvd_M_step_of_not_any h2] at ih
        simp only [h1, h2, ite_true]
        cases a
        · simp only [Demand.fills, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
          exact .skipC ih
        · simp only [Demand.fills, Bool.false_eq_true, ite_false]
          exact .cons _ ih
    · simp only [Bool.not_eq_true] at h1
      have h2 := fvd_M_not_any_of_Del hD h1
      simp only [h1, h2, Bool.false_eq_true, ite_false]
      split_ifs
      · exact hD
      · exact .cons a hD
  | @skipC l' l hD ih =>
    rw [fvd_M_step_cons]
    by_cases h1 : l.any (Demand.ord b).fills = true
    · simp only [h1, ite_true]; exact .skipC ih
    · simp only [Bool.not_eq_true] at h1
      have h2 := fvd_M_not_any_of_Del hD h1
      rw [fvd_M_step_of_not_any h2]
      simp only [h1, Bool.false_eq_true, ite_false]
      split_ifs
      · exact hD
      · exact .skipC hD

lemma fvd_M_any_flex (l : List Burger) : l.any Demand.flex.fills = !l.isEmpty := by
  cases l <;> simp [Demand.fills]

lemma fvd_M_top_eq_none {o : Demand} {l : List Burger} :
    fvd_M_top o l = none ↔ l.any o.fills = false := by
  unfold fvd_M_top; rw [Option.map_eq_none_iff]; exact fvd_M_extractLast_none _ _

lemma fvd_M_Del_step_flex {l' l : List Burger} (hD : fvd_M_Del l' l)
    (h : fvd_M_top .flex l ≠ some .C) :
    fvd_M_top .flex l' = fvd_M_top .flex l ∧
      fvd_M_Del (fvd_M_step .flex l') (fvd_M_step .flex l) := by
  induction hD with
  | nil => exact ⟨rfl, .nil⟩
  | @cons a l' l hD ih =>
    rw [fvd_M_top_cons] at h
    rw [fvd_M_top_cons, fvd_M_top_cons, fvd_M_step_cons, fvd_M_step_cons]
    rcases l with _ | ⟨b, l⟩
    · cases hD
      simp [Demand.fills]; exact .nil
    · have hl : (b :: l).any Demand.flex.fills = true := by simp [List.any_cons, Demand.fills]
      simp only [hl, ite_true] at h ⊢
      obtain ⟨e, hd⟩ := ih h
      have hl' : l'.any Demand.flex.fills = true := by
        rcases l' with _ | ⟨b', l'⟩
        · exfalso
          have h0 : fvd_M_top Demand.flex ([] : List Burger) = none := rfl
          rw [h0, eq_comm, fvd_M_top_eq_none, hl] at e; cases e
        · simp [List.any_cons, Demand.fills]
      simp only [hl', ite_true]
      exact ⟨e, .cons a hd⟩
  | @skipC l' l hD ih =>
    rw [fvd_M_top_cons] at h
    rcases l with _ | ⟨b, l⟩
    · simp [Demand.fills] at h
    · have hl : (b :: l).any Demand.flex.fills = true := by simp [List.any_cons, Demand.fills]
      simp only [hl, ite_true] at h
      obtain ⟨e, hd⟩ := ih h
      rw [fvd_M_top_cons, fvd_M_step_cons]
      simp only [hl, ite_true]
      exact ⟨e, .skipC hd⟩

/-- **Deleting cheeseburgers can only help the shielding check.** -/
theorem fvd_M_shieldOK_Del {t : List Demand} : ∀ {s' s : List Burger}, fvd_M_Del s' s →
    fvd_shieldOK s t = true → fvd_shieldOK s' t = true := by
  induction t with
  | nil =>
    intro s' s hD h
    simp only [fvd_shieldOK, decide_eq_true_eq] at h ⊢
    exact fun hm => h (fvd_M_Del_mem hD hm)
  | cons o t ih =>
    intro s' s hD h
    rw [fvd_M_shieldOK_cons] at h ⊢
    rcases o with b | _
    · simp only [reduceCtorEq, false_and, ite_false] at h ⊢
      exact ih (fvd_M_Del_step_ord b hD) h
    · by_cases hC : fvd_M_top .flex s = some .C
      · simp [hC] at h
      · simp only [hC, and_false, ite_false] at h
        obtain ⟨e, hd⟩ := fvd_M_Del_step_flex hD hC
        simp only [e, hC, and_false, ite_false]
        exact ih hd h

lemma fvd_M_Del_stepC_self : ∀ u : List Burger, fvd_M_Del (fvd_M_step (.ord .C) u) u
  | [] => .nil
  | a :: l => by
    rw [fvd_M_step_cons]
    split_ifs with h1 h2
    · exact .cons a (fvd_M_Del_stepC_self l)
    · cases a
      · exact .skipC (fvd_M_Del_refl l)
      · simp [Demand.fills] at h2
    · exact fvd_M_Del_refl _

lemma fvd_M_shieldOK_iterC {t : List Demand} (k : ℕ) {u : List Burger}
    (h : fvd_shieldOK u t = true) : fvd_shieldOK ((fvd_M_step (.ord .C))^[k] u) t = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fvd_M_shieldOK_Del (fvd_M_Del_stepC_self _) ih

/-! ## Typed orders commute -/

lemma fvd_M_any_step {b b' : Burger} (hb : b ≠ b') (l : List Burger) :
    (fvd_M_step (.ord b) l).any (Demand.ord b').fills = l.any (Demand.ord b').fills := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [fvd_M_step_cons]
    split_ifs with h1 h2
    · simp only [List.any_cons, ih]
    · have : b = a := by simpa [Demand.fills] using h2
      subst this
      have : (b' == b) = false := by simpa using (Ne.symm hb)
      simp [List.any_cons, Demand.fills, this]
    · rfl

lemma fvd_M_step_comm (s : List Burger) :
    fvd_M_step (.ord .C) (fvd_M_step (.ord .H) s) = fvd_M_step (.ord .H) (fvd_M_step (.ord .C) s) := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    have e1 := fvd_M_any_step (b := .H) (b' := .C) (by decide) l
    have e2 := fvd_M_any_step (b := .C) (b' := .H) (by decide) l
    by_cases hH : l.any (Demand.ord .H).fills = true <;>
    by_cases hC : l.any (Demand.ord .C).fills = true
    · simp only [fvd_M_step_cons, hH, hC, e1, e2, ite_true, ih]
    · simp only [Bool.not_eq_true] at hC
      have := fvd_M_step_of_not_any hC
      cases a <;> simp [fvd_M_step_cons, hH, hC, e1, e2, this, Demand.fills]
    · simp only [Bool.not_eq_true] at hH
      have := fvd_M_step_of_not_any hH
      cases a <;> simp [fvd_M_step_cons, hH, hC, e1, e2, this, Demand.fills]
    · simp only [Bool.not_eq_true] at hH hC
      have h1 := fvd_M_step_of_not_any hH
      have h2 := fvd_M_step_of_not_any hC
      cases a <;> simp [fvd_M_step_cons, hH, hC, e1, e2, h1, h2, Demand.fills]

/-- Feed a list of orders to a stack. -/
def fvd_M_feed (q : List Demand) (s : List Burger) : List Burger :=
  q.foldl (fun s o => fvd_M_step o s) s

lemma fvd_M_shieldOK_append {q : List Demand} (hq : ∀ o ∈ q, o ≠ .flex) (t : List Demand) :
    ∀ s, fvd_shieldOK s (q ++ t) = fvd_shieldOK (fvd_M_feed q s) t := by
  induction q with
  | nil => intro s; rfl
  | cons o q ih =>
    intro s
    have ho : o ≠ .flex := hq o (by simp)
    rw [List.cons_append, fvd_M_shieldOK_cons]
    simp only [ho, false_and, ite_false]
    exact ih (fun o' h => hq o' (by simp [h])) _

lemma fvd_M_feed_eq {q : List Demand} (hq : ∀ o ∈ q, o ≠ .flex) :
    ∀ s, fvd_M_feed q s = (fvd_M_step (.ord .C))^[q.count (.ord .C)]
      ((fvd_M_step (.ord .H))^[q.count (.ord .H)] s) := by
  induction q with
  | nil => intro s; rfl
  | cons o q ih =>
    intro s
    have ho : o ≠ .flex := hq o (by simp)
    have ih' := ih (fun o' h => hq o' (by simp [h]))
    show fvd_M_feed q (fvd_M_step o s) = _
    rw [ih']
    rcases o with b | _
    · cases b
      · simp only [List.count_cons, beq_iff_eq, Demand.ord.injEq, reduceCtorEq, ite_true,
          ite_false, add_zero]
        rw [Function.iterate_succ_apply]
        congr 1
        exact ((Function.Commute.iterate_left (fun s => (fvd_M_step_comm s).symm) _) s)
      · simp only [List.count_cons, beq_iff_eq, Demand.ord.injEq, reduceCtorEq, ite_true,
          ite_false, add_zero]
        rw [Function.iterate_succ_apply]
    · exact absurd rfl ho

lemma fvd_M_pre_noflex (x : List Demand) : ∀ o ∈ fvd_pre x, o ≠ .flex := fun o h => by
  have := List.mem_takeWhile_imp h
  simpa using this

lemma fvd_M_split (x : List Demand) : x = fvd_pre x ++ x.dropWhile (· ≠ .flex) :=
  (List.takeWhile_append_dropWhile).symm

/-- **Lemma `shield-monotone`, general deterministic form.** -/
theorem fvd_shieldOK_mono {x x' : List Demand}
    (hsuf : x.dropWhile (· ≠ .flex) = x'.dropWhile (· ≠ .flex))
    (hh : fvd_hf x = fvd_hf x') (hc : fvd_cf x ≤ fvd_cf x') (s : List Burger)
    (h : fvd_shieldOK s x = true) : fvd_shieldOK s x' = true := by
  rw [fvd_M_split x, fvd_M_shieldOK_append (fvd_M_pre_noflex x)] at h
  rw [fvd_M_split x', fvd_M_shieldOK_append (fvd_M_pre_noflex x'), ← hsuf]
  rw [fvd_M_feed_eq (fvd_M_pre_noflex x)] at h
  rw [fvd_M_feed_eq (fvd_M_pre_noflex x')]
  unfold fvd_hf at hh; unfold fvd_cf at hc
  rw [← hh, show (fvd_pre x').count (.ord .C) =
    ((fvd_pre x').count (.ord .C) - (fvd_pre x).count (.ord .C)) + (fvd_pre x).count (.ord .C)
    by omega, Function.iterate_add_apply]
  exact fvd_M_shieldOK_iterC _ h

/-- **Lemma `shield-monotone`** (l.2672): `F_m(x) ⊆ F_m(x')`. -/
theorem fvd_shield_monotone {x x' : List Demand}
    (hsuf : x.dropWhile (· ≠ .flex) = x'.dropWhile (· ≠ .flex))
    (hh : fvd_hf x = fvd_hf x') (hc : fvd_cf x ≤ fvd_cf x') (m : ℕ) :
    fvd_Fm m x ⊆ fvd_Fm m x' := fun _ hW =>
  ⟨hW.1, fvd_shieldOK_mono hsuf hh hc _ hW.2⟩

/-! ## Stack algebra for Lemma `shield-tilt` -/

lemma fvd_M_step_append (o : Demand) (B b : List Burger) :
    fvd_M_step o (B ++ b) =
      if b.any o.fills then B ++ fvd_M_step o b else fvd_M_step o B ++ b := by
  induction B with
  | nil =>
    by_cases h : b.any o.fills = true
    · simp [h]
    · simp only [Bool.not_eq_true] at h
      simp [h, fvd_M_step_of_not_any h, fvd_M_step_nil]
  | cons a B ih =>
    rw [List.cons_append, fvd_M_step_cons, ih]
    by_cases h : b.any o.fills = true
    · have : (B ++ b).any o.fills = true := by simp [List.any_append, h]
      simp [h, this]
    · simp only [Bool.not_eq_true] at h
      have e : (B ++ b).any o.fills = B.any o.fills := by simp [List.any_append, h]
      simp only [h, e, Bool.false_eq_true, ite_false, fvd_M_step_cons]
      split_ifs <;> rfl

lemma fvd_M_top_append (o : Demand) (B b : List Burger) :
    fvd_M_top o (B ++ b) = if b.any o.fills then fvd_M_top o b else fvd_M_top o B := by
  induction B with
  | nil =>
    by_cases h : b.any o.fills = true
    · simp [h]
    · simp only [Bool.not_eq_true] at h
      simp only [List.nil_append, h, Bool.false_eq_true, ite_false]
      rw [fvd_M_top_eq_none.2 h]; rfl
  | cons a B ih =>
    rw [List.cons_append, fvd_M_top_cons, ih]
    by_cases h : b.any o.fills = true
    · have : (B ++ b).any o.fills = true := by simp [List.any_append, h]
      simp [h, this]
    · simp only [Bool.not_eq_true] at h
      have e : (B ++ b).any o.fills = B.any o.fills := by simp [List.any_append, h]
      simp only [h, e, Bool.false_eq_true, ite_false, fvd_M_top_cons]

lemma fvd_M_any_ord (β : Burger) (l : List Burger) :
    l.any (Demand.ord β).fills = decide (β ∈ l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, ih, List.mem_cons, Demand.fills]
    by_cases h : β = a
    · subst h; simp
    · simp [h]

lemma fvd_M_count_step_self (β : Burger) (l : List Burger) :
    (fvd_M_step (.ord β) l).count β = l.count β - 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [fvd_M_step_cons]
    split_ifs with h1 h2
    · rw [fvd_M_any_ord, decide_eq_true_eq] at h1
      have := List.count_pos_iff.2 h1
      simp only [List.count_cons, ih]
      split_ifs <;> omega
    · rw [fvd_M_any_ord, decide_eq_true_eq] at h1
      have : β = a := by simpa [Demand.fills] using h2
      subst this
      simp [List.count_cons, List.count_eq_zero.2 h1]
    · rw [fvd_M_any_ord, decide_eq_true_eq] at h1
      have : (β == a) = false := by simpa [Demand.fills] using h2
      have : (a == β) = false := by
        rw [beq_eq_false_iff_ne] at this ⊢; exact Ne.symm this
      simp [List.count_cons, List.count_eq_zero.2 h1, this]

lemma fvd_M_count_step_other {β β' : Burger} (hb : β ≠ β') (l : List Burger) :
    (fvd_M_step (.ord β) l).count β' = l.count β' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [fvd_M_step_cons]
    split_ifs with h1 h2
    · simp only [List.count_cons, ih]
    · have : β = a := by simpa [Demand.fills] using h2
      subst this
      have : (β == β') = false := beq_eq_false_iff_ne.2 hb
      simp [List.count_cons, this]
    · rfl

lemma fvd_M_count_iter_self (β : Burger) (n : ℕ) (l : List Burger) :
    ((fvd_M_step (.ord β))^[n] l).count β = l.count β - n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', fvd_M_count_step_self, ih]; omega

lemma fvd_M_count_iter_other {β β' : Burger} (hb : β ≠ β') (n : ℕ) (l : List Burger) :
    ((fvd_M_step (.ord β))^[n] l).count β' = l.count β' := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', fvd_M_count_step_other hb, ih]

lemma fvd_M_iter_append_le (β : Burger) (B b : List Burger) :
    ∀ n, n ≤ b.count β →
      (fvd_M_step (.ord β))^[n] (B ++ b) = B ++ (fvd_M_step (.ord β))^[n] b := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      fvd_M_step_append]
    have : ((fvd_M_step (.ord β))^[n] b).any (Demand.ord β).fills = true := by
      rw [fvd_M_any_ord, decide_eq_true_eq, ← List.count_pos_iff, fvd_M_count_iter_self]
      omega
    simp [this]

lemma fvd_M_iter_append_none (β : Burger) (B b : List Burger) (hb : b.count β = 0) (n : ℕ) :
    (fvd_M_step (.ord β))^[n] (B ++ b) = (fvd_M_step (.ord β))^[n] B ++ b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fvd_M_step_append]
    have : b.any (Demand.ord β).fills = false := by
      rw [fvd_M_any_ord, decide_eq_false_iff_not, ← List.count_pos_iff]; omega
    simp [this]

lemma fvd_M_eq_nil_of_counts (l : List Burger) (hH : l.count .H = 0) (hC : l.count .C = 0) :
    l = [] := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  · cases a <;> simp [List.count_cons] at hH hC

lemma fvd_M_length_eq (l : List Burger) : l.length = l.count .H + l.count .C := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [List.count_cons, ih] <;> omega

lemma fvd_M_top_flex_allC (l : List Burger) (hl : l ≠ []) (hH : l.count .H = 0) :
    fvd_M_top .flex l = some .C := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [fvd_M_top_cons]
    rcases l with _ | ⟨b, l'⟩
    · cases a
      · rfl
      · simp [List.count_cons] at hH
    · have h1 : (b :: l').any Demand.flex.fills = true := by simp [List.any_cons, Demand.fills]
      simp only [h1, ite_true]
      exact ih (by simp) (by
        have := List.count_cons (a := Burger.H) (b := a) (l := b :: l')
        omega)

lemma fvd_M_dropWhile_cases (x : List Demand) :
    x.dropWhile (· ≠ .flex) = [] ∨ ∃ t', x.dropWhile (· ≠ .flex) = .flex :: t' := by
  induction x with
  | nil => exact Or.inl rfl
  | cons a x ih =>
    by_cases ha : a = .flex
    · subst ha; right; exact ⟨x, by simp [List.dropWhile_cons]⟩
    · rw [List.dropWhile_cons_of_pos (by simpa using ha)]; exact ih

lemma fvd_M_shieldOK_nil (y : List Demand) : fvd_shieldOK [] y = true := by
  induction y with
  | nil => rfl
  | cons o y ih =>
    rw [fvd_M_shieldOK_cons]
    have : fvd_M_top o [] = none := rfl
    simp only [this, reduceCtorEq, and_false, ite_false]
    exact ih

lemma fvd_M_shieldOK_false (x : List Demand) (B b : List Burger) (hC : 0 < b.count .C)
    (hH : b.count .H = 0) : fvd_shieldOK (B ++ b) (x.dropWhile (· ≠ .flex)) = false := by
  have hb : b ≠ [] := by rintro rfl; simp at hC
  rcases fvd_M_dropWhile_cases x with h | ⟨t', h⟩
  · rw [h, fvd_shieldOK]
    simp only [decide_eq_false_iff_not, not_not]
    exact List.mem_append_right _ (List.count_pos_iff.1 hC)
  · rw [h, fvd_M_shieldOK_cons, fvd_M_top_append]
    have h1 : b.any Demand.flex.fills = true := by
      rcases b with _ | ⟨a, b⟩
      · exact absurd rfl hb
      · simp [List.any_cons, Demand.fills]
    simp [h1, fvd_M_top_flex_allC b hb hH]

/-- `shieldOK` for an order word whose part before the first `F` is `h` `H`-orders followed by
`c` `C`-orders. -/
lemma fvd_M_shieldOK_rep (s : List Burger) (a b : ℕ) (t : List Demand) :
    fvd_shieldOK s (List.replicate a (.ord .H) ++ List.replicate b (.ord .C) ++ t) =
      fvd_shieldOK ((fvd_M_step (.ord .C))^[b] ((fvd_M_step (.ord .H))^[a] s)) t := by
  have hq : ∀ o ∈ List.replicate a (Demand.ord .H) ++ List.replicate b (.ord .C), o ≠ .flex := by
    intro o ho
    simp only [List.mem_append, List.mem_replicate] at ho
    rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  rw [fvd_M_shieldOK_append hq, fvd_M_feed_eq hq]
  simp [List.count_replicate]

/-- **Key computation.** Let `b` be a stack with `m ≤ h_f(x)` hamburgers and `k` cheeseburgers,
placed on top of an arbitrary stack `B`. -/
lemma fvd_M_shieldOK_top (x : List Demand) (B b : List Burger) (hm : b.count .H ≤ fvd_hf x) :
    fvd_shieldOK (B ++ b) x =
      (decide (b.count .C ≤ fvd_cf x) &&
        fvd_shieldOK ((fvd_M_step (.ord .C))^[fvd_cf x - b.count .C]
          ((fvd_M_step (.ord .H))^[fvd_hf x - b.count .H] B)) (x.dropWhile (· ≠ .flex))) := by
  conv_lhs => rw [fvd_M_split x]
  rw [fvd_M_shieldOK_append (fvd_M_pre_noflex x), fvd_M_feed_eq (fvd_M_pre_noflex x)]
  change fvd_shieldOK ((fvd_M_step (.ord .C))^[fvd_cf x] ((fvd_M_step (.ord .H))^[fvd_hf x]
    (B ++ b))) _ = _
  set m := b.count .H
  set k := b.count .C
  set b1 := (fvd_M_step (.ord .H))^[m] b
  have hb1H : b1.count .H = 0 := by simp [b1, fvd_M_count_iter_self, m]
  have hb1C : b1.count .C = k := fvd_M_count_iter_other (by decide) _ _
  have e1 : (fvd_M_step (.ord .H))^[fvd_hf x] (B ++ b) =
      (fvd_M_step (.ord .H))^[fvd_hf x - m] B ++ b1 := by
    rw [show fvd_hf x = (fvd_hf x - m) + m by omega, Function.iterate_add_apply,
      fvd_M_iter_append_le .H B b m le_rfl, fvd_M_iter_append_none .H _ _ hb1H,
      show fvd_hf x - m + m - m = fvd_hf x - m by omega]
  rw [e1]
  set B' := (fvd_M_step (.ord .H))^[fvd_hf x - m] B
  by_cases hk : k ≤ fvd_cf x
  · set b2 := (fvd_M_step (.ord .C))^[k] b1
    have hb2 : b2 = [] := fvd_M_eq_nil_of_counts _
      (by simp only [b2]; rw [fvd_M_count_iter_other (by decide), hb1H])
      (by simp only [b2]; rw [fvd_M_count_iter_self, hb1C]; omega)
    have e2 : ∀ N, k ≤ N → (fvd_M_step (.ord .C))^[N] (B' ++ b1) =
        (fvd_M_step (.ord .C))^[N - k] B' := by
      intro N hN
      obtain ⟨d, rfl⟩ : ∃ d, N = d + k := ⟨N - k, by omega⟩
      rw [Function.iterate_add_apply, fvd_M_iter_append_le .C B' b1 k hb1C.ge]
      change (fvd_M_step (.ord .C))^[d] (B' ++ b2) = _
      rw [hb2, List.append_nil, Nat.add_sub_cancel]
    rw [e2 _ hk]
    simp [hk]
  · rw [fvd_M_iter_append_le .C B' b1 _ (by omega)]
    simp only [hk, decide_false, Bool.false_and]
    apply fvd_M_shieldOK_false
    · rw [fvd_M_count_iter_self]; omega
    · rw [fvd_M_count_iter_other (by decide), hb1H]

/-! ## The residual word and the restart at `J_m^H` -/

open GMS.FK2
open Sheffield.Proved.VC (shiftBy)

/-- The residual order word of `W_m x` on `A` (proof of Lemma `shield-tilt`): `h_f(x) − m`
hamburger orders and `c_f(x) − L_m` cheeseburger orders, then the suffix of `x` from its first
flexible order. -/
def fvd_M_xr (x : List Demand) (m : ℕ) (l : ℤ) : List Demand :=
  List.replicate (fvd_hf x - m) (.ord .H) ++ List.replicate ((fvd_cf x : ℤ) - l).toNat (.ord .C) ++
    x.dropWhile (· ≠ .flex)

lemma fvd_M_fill_burgers (os : List Demand) : ∀ r : Reduced,
    (os.foldl Reduced.fill r).burgers = fvd_M_feed os r.burgers := by
  induction os with
  | nil => intro r; rfl
  | cons o os ih =>
    intro r
    rw [List.foldl_cons, ih]
    show fvd_M_feed os (r.fill o).burgers = fvd_M_feed os (fvd_M_step o r.burgers)
    congr 1
    unfold Reduced.fill fvd_M_step
    rcases extractLast o.fills r.burgers with _ | ⟨_, _⟩ <;> rfl

lemma fvd_M_window_split (W : Seq) (J K : ℕ) :
    (window W (-((J + K : ℕ) : ℤ)) (-1)).burgers =
      fvd_M_feed (window W (-(J : ℤ)) (-1)).orders
        (window (shiftBy (-(J : ℤ)) W) (-(K : ℤ)) (-1)).burgers ++
      (window W (-(J : ℤ)) (-1)).burgers := by
  have hseg := Sheffield.Proved.segment_append W (-((J + K : ℕ) : ℤ)) (-(J : ℤ) - 1) (-1)
    (by push_cast; omega) (by omega)
  have hsh : segment (shiftBy (-(J : ℤ)) W) (-(K : ℤ)) (-1) =
      segment W (-((J + K : ℕ) : ℤ)) (-(J : ℤ) - 1) := by
    have := GMS.segment_shift W (-(J : ℤ)) (-(K : ℤ)) (-1)
    rw [show -(K : ℤ) + -(J : ℤ) = -((J + K : ℕ) : ℤ) by push_cast; ring,
      show (-1 : ℤ) + -(J : ℤ) = -(J : ℤ) - 1 by ring] at this
    exact this
  unfold window
  rw [hseg, show -(J : ℤ) - 1 + 1 = -(J : ℤ) by ring, GMS.XA.reduce_uv, ← hsh]
  simp only [fvd_M_fill_burgers]

/-- At `J = J_m^H`, the reduced word `X(−J,−1)` has only cheeseburger orders. -/
lemma fvd_M_JH_orders {W : Seq} {m : ℕ} (hm : 1 ≤ m) (hJ : 1 ≤ JH W m) :
    (window W (-(JH W m : ℤ)) (-1)).orders =
      List.replicate (cO (window W (-(JH W m : ℤ)) (-1)) .C) (.ord .C) := by
  obtain ⟨h1, h2, h3⟩ := JH_spec (exists_NH_of_JH hJ)
  obtain ⟨j, hj⟩ : ∃ j, JH W m = j + 1 := ⟨JH W m - 1, by omega⟩
  have hprev : NH W j < m := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0; rw [NH_zero]; omega
    · have hne := h3 j hjpos (by omega)
      have hmono : NH W j ≤ NH W (JH W m) := NH_mono W (by omega)
      omega
  have hs := NH_succ W j
  rw [show NH W (j + 1) = m from hj ▸ h2] at hs
  have hcond : W (-((j + 1 : ℕ) : ℤ)) = .burger .H ∧ cO (window W (-(j : ℤ)) (-1)) .H = 0 ∧
      cF (window W (-(j : ℤ)) (-1)) = 0 := by
    by_contra hc; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hs; omega
  obtain ⟨hX, hO, hF⟩ := hcond
  have hw : window W (-(JH W m : ℤ)) (-1) =
      Reduced.stepLeft (W (-((j + 1 : ℕ) : ℤ))) (window W (-(j : ℤ)) (-1)) := by
    rw [hj, GMS.FS.window_cons W (by omega)]
    congr 2; push_cast; ring
  have hord : (window W (-(JH W m : ℤ)) (-1)).orders = (window W (-(j : ℤ)) (-1)).orders := by
    rw [hw, hX]
    simp only [Reduced.stepLeft]
    rw [(GMS.FS.extractFirst_none_iff_counts _ _).2 ⟨hO, hF⟩]
  have hall : ∀ o ∈ (window W (-(JH W m : ℤ)) (-1)).orders, o = .ord .C := by
    intro o ho
    rw [hord] at ho
    rcases o with b | _
    · cases b
      · rfl
      · exfalso; unfold cO at hO; exact (List.count_eq_zero.1 hO) ho
    · exfalso; unfold cF at hF; exact (List.count_eq_zero.1 hF) ho
  rw [List.eq_replicate_iff]
  refine ⟨?_, hall⟩
  unfold cO
  exact (List.count_eq_length.2 (fun o ho => by rw [hall o ho])).symm

lemma fvd_M_feed_repC (o : ℕ) (s : List Burger) :
    fvd_M_feed (List.replicate o (.ord .C)) s = (fvd_M_step (.ord .C))^[o] s := by
  rw [fvd_M_feed_eq (by intro o' ho'; rw [(List.mem_replicate.1 ho').2]; simp)]
  simp [List.count_replicate]

lemma fvd_M_NH_shift {W : Seq} {m : ℕ} (hm : 1 ≤ m) (hJ : 1 ≤ JH W m) (i : ℕ) :
    NH W (JH W m + i) = m + NH (shiftBy (-(JH W m : ℤ)) W) i := by
  unfold NH cB
  rw [fvd_M_window_split, fvd_M_JH_orders hm hJ, fvd_M_feed_repC, List.count_append,
    fvd_M_count_iter_other (by decide)]
  have := NH_of_JH hJ rfl
  unfold NH cB at this
  omega

lemma fvd_M_JH_shift {W : Seq} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hJ : 1 ≤ JH W m) :
    (1 ≤ JH W (m + n) ↔ 1 ≤ JH (shiftBy (-(JH W m : ℤ)) W) n) ∧
      (1 ≤ JH (shiftBy (-(JH W m : ℤ)) W) n →
        JH W (m + n) = JH W m + JH (shiftBy (-(JH W m : ℤ)) W) n) := by
  have hNJ : NH W (JH W m) = m := NH_of_JH hJ rfl
  have hsh := fvd_M_NH_shift hm hJ
  have key : ∀ k, 1 ≤ k → NH (shiftBy (-(JH W m : ℤ)) W) k = n →
      (∀ i, 1 ≤ i → i < k → NH (shiftBy (-(JH W m : ℤ)) W) i ≠ n) →
      JH W (m + n) = JH W m + k := by
    intro k hk hk1 hk2
    rw [JH_eq_iff]; right
    refine ⟨by omega, by rw [hsh, hk1], fun j hj1 hj2 => ?_⟩
    by_cases hjJ : j ≤ JH W m
    · have := NH_mono W hjJ
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = JH W m + i := ⟨j - JH W m, by omega⟩
      rw [hsh]
      have := hk2 i (by omega) (by omega); omega
  have hW' : 1 ≤ JH (shiftBy (-(JH W m : ℤ)) W) n →
      JH W (m + n) = JH W m + JH (shiftBy (-(JH W m : ℤ)) W) n := fun h => by
    obtain ⟨h1, h2, h3⟩ := JH_spec (exists_NH_of_JH h)
    exact key _ h1 h2 h3
  refine ⟨⟨fun h => ?_, fun h => by rw [hW' h]; omega⟩, hW'⟩
  obtain ⟨h1, h2, h3⟩ := JH_spec (exists_NH_of_JH h)
  have hKJ : JH W m < JH W (m + n) := by
    by_contra hc
    have := NH_mono W (not_lt.1 hc)
    omega
  obtain ⟨i, hi⟩ : ∃ i, JH W (m + n) = JH W m + i := ⟨JH W (m + n) - JH W m, by omega⟩
  rw [hi, hsh] at h2
  exact (JH_spec ⟨i, by omega, by omega⟩).1

/-- The shielding check for `W(−(J+K), −1) x`, `J = J_m^H`, reduced to the restarted word. -/
lemma fvd_M_shieldOK_restart (x : List Demand) {W : Seq} {m : ℕ} (hm : 1 ≤ m)
    (hmh : m ≤ fvd_hf x) (hJ : 1 ≤ JH W m) (K : ℕ) :
    fvd_shieldOK (window W (-((JH W m + K : ℕ) : ℤ)) (-1)).burgers x =
      (decide (NC W (JH W m) ≤ fvd_cf x) &&
        fvd_shieldOK (window (shiftBy (-(JH W m : ℤ)) W) (-(K : ℤ)) (-1)).burgers
          (fvd_M_xr x m (LH W m))) := by
  have hRH : (window W (-(JH W m : ℤ)) (-1)).burgers.count .H = m := NH_of_JH hJ rfl
  rw [fvd_M_window_split, fvd_M_JH_orders hm hJ, fvd_M_feed_repC,
    fvd_M_shieldOK_top x _ _ (by rw [hRH]; exact hmh), hRH, fvd_M_xr, fvd_M_shieldOK_rep]
  set U := (window (shiftBy (-(JH W m : ℤ)) W) (-(K : ℤ)) (-1)).burgers
  set k := (window W (-(JH W m : ℤ)) (-1)).burgers.count .C
  set o := cO (window W (-(JH W m : ℤ)) (-1)) .C
  have hNC : NC W (JH W m) = k := rfl
  have hL : LH W m = (k : ℤ) - o := rfl
  rw [hNC, hL]
  by_cases hk : k ≤ fvd_cf x
  · simp only [hk, decide_true, Bool.true_and]
    have hcomm : Function.Commute (fvd_M_step (.ord .C)) (fvd_M_step (.ord .H)) :=
      fun s => fvd_M_step_comm s
    rw [← (hcomm.iterate_iterate o (fvd_hf x - m)) U, ← Function.iterate_add_apply,
      show ((fvd_cf x : ℤ) - ((k : ℤ) - o)).toNat = fvd_cf x - k + o by omega]
  · simp [hk]

/-- **Restart at `J_m^H`** (proof of Lemma `shield-tilt`). For `1 ≤ m ≤ h_f(x)` and
`J = J_m^H(W) ≥ 1`: `W ∈ F_{m+n}(x)` iff `N_C(W(−J,−1)) ≤ c_f(x)` and the restarted word
`θ^{−J}W` lies in `F_n` of the residual word. -/
theorem fvd_M_Fm_iff (x : List Demand) {m n : ℕ} (hm : 1 ≤ m) (hmh : m ≤ fvd_hf x) {W : Seq}
    (hJ : 1 ≤ JH W m) :
    W ∈ fvd_Fm (m + n) x ↔ NC W (JH W m) ≤ fvd_cf x ∧
      shiftBy (-(JH W m : ℤ)) W ∈ fvd_Fm n (fvd_M_xr x m (LH W m)) := by
  have hR := fvd_M_shieldOK_restart x hm hmh hJ
  simp only [fvd_Fm, Set.mem_ofPred_eq]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 := hR 0
    have hw : window (shiftBy (-(JH W m : ℤ)) W) (-((0 : ℕ) : ℤ)) (-1) = Reduced.empty :=
      Sheffield.Proved.IS.window_empty _ (by omega)
    rw [hw, add_zero] at h0
    have hWm : fvd_Wm W m = window W (-(JH W m : ℤ)) (-1) := by
      simp [fvd_Wm, show m ≠ 0 by omega]
    rw [add_zero, hWm, h0]
    have e0 : fvd_Wm (shiftBy (-(JH W m : ℤ)) W) 0 = Reduced.empty := rfl
    simp [e0, Reduced.empty, fvd_M_shieldOK_nil, hJ]
  · obtain ⟨e1, e2⟩ := fvd_M_JH_shift (n := n) hm hn hJ
    have hWm : ∀ V : Seq, ∀ k, k ≠ 0 → fvd_Wm V k = window V (-(JH V k : ℤ)) (-1) := by
      intro V k hk; simp [fvd_Wm, hk]
    rw [hWm W (m + n) (by omega), hWm _ n (by omega)]
    simp only [show m + n ≠ 0 by omega, show n ≠ 0 by omega, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := e1.1 h1
      rw [e2 h1', hR, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨h2.1, h1', h2.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨e1.2 h2, ?_⟩
      rw [e2 h2, hR, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, h3⟩

/-! ## `J_c^C < ∞` a.s. -/

lemma fvd_M_NC_swap (X : Seq) (j : ℕ) : NC X j = NH (swapSeq X) j := by
  unfold NC NH; rw [cB_swap_H]

lemma fvd_M_NH_succ_le (X : Seq) (j : ℕ) : NH X (j + 1) ≤ NH X j + 1 := by
  rw [NH_succ]; split_ifs <;> omega

lemma fvd_M_NH_reach {X : Seq} {M j : ℕ} (hM : 1 ≤ M) (h : M ≤ NH X j) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ NH X i = M := by
  obtain ⟨i, hi, hfi⟩ := exists_eq_of_unit_steps (m := (M : ℤ)) (fun i => (NH X i : ℤ))
    (fun k => by
      have := fvd_M_NH_succ_le X k; have := NH_mono X (show k ≤ k + 1 by omega)
      rw [abs_le]; constructor <;> push_cast <;> omega) j
    (by simp [NH_zero]) (by exact_mod_cast h)
  have hfi' : NH X i = M := by exact_mod_cast hfi
  refine ⟨i, ?_, hi, hfi'⟩
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rw [NH_zero] at hfi'; omega
  · exact h0

lemma fvd_M_NC_reach {X : Seq} {M j : ℕ} (hM : 1 ≤ M) (h : M ≤ NC X j) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ NC X i = M := by
  rw [fvd_M_NC_swap] at h
  obtain ⟨i, h1, h2, h3⟩ := fvd_M_NH_reach hM h
  exact ⟨i, h1, h2, by rw [fvd_M_NC_swap]; exact h3⟩

lemma fvd_M_NC_mono (X : Seq) : Monotone (NC X) := fun a b h => by
  rw [fvd_M_NC_swap, fvd_M_NC_swap]; exact NH_mono _ h

lemma fvd_M_measurableSet_HJ (M : ℕ) : MeasurableSet (HJ M) :=
  (measurable_JH M) measurableSet_Ici

/-- **`J_M^H < ∞` a.s.**, without imported premises: `P(J_M^H < ∞) = ρ^M` (`mu_HJ_pow`), the
same holds for `J_M^C` by the `H/C` symmetry, and a.s. `X(−∞,−1)` is infinite, so `ρ = 1`. -/
theorem fvd_M_HJ_full (p : unitInterval) {M : ℕ} (hM : 1 ≤ M) : mu p (HJ M) = 1 := by
  suffices hρ : mu p (HJ 1) = 1 by rw [mu_HJ_pow p hM, hρ, one_pow]
  set ρ := mu p (HJ 1)
  by_contra hne
  have hlt : ρ < 1 := lt_of_le_of_ne prob_le_one hne
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  have hev : ∀ᶠ M in atTop, ρ ^ M < 2⁻¹ :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨M, hMM⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hub : ∀ᵐ X ∂(mu p), ∀ L : ℕ, ∃ j : ℕ, L ≤ NH X j + NC X j := by
    filter_upwards [Sheffield.Proved.AM.bwd_unbdd p] with X hX
    intro L
    obtain ⟨m0, hm0⟩ := Sheffield.Proved.IS.Ub_neg_one X hX L
    rcases le_or_gt 0 m0 with h0 | h0
    · rw [Sheffield.Proved.IS.window_empty X (by omega)] at hm0
      exact ⟨0, by simp [Reduced.empty] at hm0; omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m0 = -(j : ℤ) := ⟨(-m0).toNat, by omega⟩
      refine ⟨j, ?_⟩
      unfold NH NC cB; rw [← fvd_M_length_eq]; exact hm0
  have hsub : ∀ᵐ X ∂(mu p), X ∈ HJ M ∪ swapSeq ⁻¹' HJ M := by
    filter_upwards [hub] with X hX
    obtain ⟨j, hj⟩ := hX (2 * M)
    by_cases h : M ≤ NH X j
    · obtain ⟨i, h1, -, h3⟩ := fvd_M_NH_reach hMM.2 h
      exact Or.inl (JH_spec ⟨i, h1, h3⟩).1
    · right
      obtain ⟨i, h1, -, h3⟩ := fvd_M_NH_reach (X := swapSeq X) (j := j) hMM.2
        (by rw [← fvd_M_NC_swap]; omega)
      exact (JH_spec ⟨i, h1, h3⟩).1
  have h1 : (1 : ℝ≥0∞) ≤ mu p (HJ M) + mu p (swapSeq ⁻¹' HJ M) := by
    calc (1 : ℝ≥0∞) = mu p univ := measure_univ.symm
      _ ≤ mu p (HJ M ∪ swapSeq ⁻¹' HJ M) :=
          measure_mono_ae (by filter_upwards [hsub] with X hX _; exact hX)
      _ ≤ _ := measure_union_le _ _
  rw [(Sheffield.measurePreserving_swapSeq p).measure_preimage
    (fvd_M_measurableSet_HJ M).nullMeasurableSet, mu_HJ_pow p hMM.2] at h1
  have : ρ ^ M + ρ ^ M < 1 := by
    calc ρ ^ M + ρ ^ M < 2⁻¹ + 2⁻¹ := ENNReal.add_lt_add hMM.1 hMM.1
      _ = 1 := ENNReal.inv_two_add_inv_two
  exact absurd h1 (not_le.2 this)

lemma fvd_M_NC_bdd_null (p : unitInterval) (c : ℕ) : mu p {X | ∀ j, NC X j ≤ c} = 0 := by
  have hsub : {X : Seq | ∀ j, NC X j ≤ c} ⊆ swapSeq ⁻¹' (HJ (c + 1))ᶜ := by
    intro X hX hJ
    obtain ⟨j, -, hj⟩ := exists_NH_of_JH hJ
    have := hX j; rw [fvd_M_NC_swap] at this; omega
  refine measure_mono_null hsub ?_
  rw [(Sheffield.measurePreserving_swapSeq p).measure_preimage
    (fvd_M_measurableSet_HJ _).compl.nullMeasurableSet]
  exact (prob_compl_eq_zero_iff (fvd_M_measurableSet_HJ _)).2 (fvd_M_HJ_full p (by omega))

/-- `A' = {J_m^H < ∞, N_C(W(−J_m^H,−1)) ≤ c}`. -/
def fvd_M_A (m c : ℕ) : Set Seq := {W | 1 ≤ JH W m ∧ NC W (JH W m) ≤ c}

lemma fvd_M_race_ae (p : unitInterval) (m c : ℕ) :
    fvd_raceW m (c + 1) =ᵐ[mu p] fvd_M_A m c := by
  have hnull := fvd_M_NC_bdd_null p c
  rw [measure_eq_zero_iff_ae_notMem] at hnull
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hnull] with W hW
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hW
  obtain ⟨j0, hj0⟩ := hW
  obtain ⟨i, hi1, -, hi⟩ := fvd_M_NC_reach (M := c + 1) (by omega) (Nat.succ_le_of_lt hj0)
  have hex : ∃ j, 1 ≤ j ∧ GMS.FK2.NC W j = c + 1 := ⟨i, hi1, hi⟩
  have key : 1 ≤ fvd_JC W (c + 1) ∧ NC W (fvd_JC W (c + 1)) = c + 1 ∧
      ∀ k, 1 ≤ k → NC W k = c + 1 → fvd_JC W (c + 1) ≤ k := by
    unfold fvd_JC; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun k hk1 hk2 => Nat.find_min' hex ⟨hk1, hk2⟩⟩
  simp only [fvd_raceW, fvd_M_A, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, ?_⟩
    by_contra hc; push Not at hc
    obtain ⟨i', hi'1, hi'2, hi'⟩ := fvd_M_NC_reach (M := c + 1) (by omega) hc
    have := key.2.2 i' hi'1 hi'; omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, key.1, ?_⟩
    by_contra hc; push Not at hc
    have := fvd_M_NC_mono W hc; rw [key.2.1] at this; omega

/-! ## Independence of the restarted word -/

open Sheffield.Proved.IS (DepOn indep_inter)

lemma fvd_M_depOn_shift {j a : ℕ} {G : Set Seq} (hG : DepOn (Finset.Icc (-(a : ℤ)) (-1)) G) :
    DepOn (Finset.Icc (-(j : ℤ) - a) (-(j : ℤ) - 1)) (shiftBy (-(j : ℤ)) ⁻¹' G) := by
  intro X X' h
  refine hG _ _ fun i hi => ?_
  simp only [shiftBy]; apply h
  simp only [Finset.mem_Icc] at hi ⊢; omega

/-- `{J_n^H = k ≥ 1, shieldOK(W(−k,−1), y)}`. -/
def fvd_M_G (n k : ℕ) (y : List Demand) : Set Seq :=
  {W | 1 ≤ JH W n ∧ JH W n = k ∧ fvd_shieldOK (window W (-(k : ℤ)) (-1)).burgers y = true}

lemma fvd_M_depOn_G (n k : ℕ) (y : List Demand) :
    DepOn (Finset.Icc (-(k : ℤ)) (-1)) (fvd_M_G n k y) := by
  have e : fvd_M_G n k y = EJ n k ∩ {W | fvd_shieldOK (window W (-(k : ℤ)) (-1)).burgers y = true} := by
    ext W; simp [fvd_M_G, EJ, and_assoc]
  rw [e]
  exact GMS.RW.depOn_inter (depOn_EJ n k)
    (GMS.depOn_window (a := -(k : ℤ)) (b := -1) (fun r => fvd_shieldOK r.burgers y = true))

lemma fvd_M_Fm_eq_iUnion {n : ℕ} (hn : 1 ≤ n) (y : List Demand) :
    fvd_Fm n y = ⋃ k, fvd_M_G n k y := by
  ext W
  simp only [fvd_Fm, fvd_M_G, fvd_Wm, Set.mem_ofPred_eq, Set.mem_iUnion,
    show n ≠ 0 by omega, if_false, false_or]
  exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨k, h1, h2, h3⟩ => ⟨h1, h2 ▸ h3⟩⟩

lemma fvd_M_G_disj (n : ℕ) (y : List Demand) : Pairwise (Function.onFun Disjoint (fun k => fvd_M_G n k y)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  rw [← ha.2.1, ← hb.2.1]

lemma fvd_M_Fm_zero (y : List Demand) : fvd_Fm 0 y = univ := by
  ext W
  simp only [fvd_Fm, fvd_Wm, Set.mem_ofPred_eq, Set.mem_univ, iff_true, true_or, true_and, if_true]
  exact fvd_M_shieldOK_nil y

lemma fvd_M_Fm_meas (n : ℕ) (y : List Demand) : MeasurableSet (fvd_Fm n y) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [fvd_M_Fm_zero]; exact MeasurableSet.univ
  · rw [fvd_M_Fm_eq_iUnion hn]
    exact MeasurableSet.iUnion fun k => (fvd_M_depOn_G n k y).measurableSet

/-- **Strong Markov property at a fixed restart time.** -/
lemma fvd_M_indep (p : unitInterval) {j : ℕ} {E : Set Seq}
    (hE : DepOn (Finset.Icc (-(j : ℤ)) (-1)) E) (n : ℕ) (y : List Demand) :
    mu p (E ∩ shiftBy (-(j : ℤ)) ⁻¹' fvd_Fm n y) = mu p E * mu p (fvd_Fm n y) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp [fvd_M_Fm_zero]
  · have hmeas : ∀ k, MeasurableSet (fvd_M_G n k y) := fun k => (fvd_M_depOn_G n k y).measurableSet
    have hd1 : Pairwise (Function.onFun Disjoint
        (fun k => E ∩ shiftBy (-(j : ℤ)) ⁻¹' fvd_M_G n k y)) := fun a b hab =>
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Disjoint.preimage _ (fvd_M_G_disj n y hab))
    have hm1 : ∀ k, MeasurableSet (E ∩ shiftBy (-(j : ℤ)) ⁻¹' fvd_M_G n k y) := fun k =>
      hE.measurableSet.inter ((hmeas k).preimage (Sheffield.Proved.VC.mp_shiftBy p _).measurable)
    rw [fvd_M_Fm_eq_iUnion hn, Set.preimage_iUnion, Set.inter_iUnion, measure_iUnion hd1 hm1,
      measure_iUnion (fvd_M_G_disj n y) hmeas, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [indep_inter p (disjoint_blocks j k) hE (fvd_M_depOn_shift (fvd_M_depOn_G n k y)),
      (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage (hmeas k).nullMeasurableSet]

/-! ## Decomposition over `(J_m^H, L_m^H)` -/

/-- `{J_m^H = j ≥ 1, L_m^H = l, N_C(W(−j,−1)) ≤ c}`. -/
def fvd_M_E (m c j : ℕ) (l : ℤ) : Set Seq :=
  {W | 1 ≤ JH W m ∧ JH W m = j ∧ LH W m = l ∧ NC W j ≤ c}

lemma fvd_M_depOn_E (m c j : ℕ) (l : ℤ) :
    DepOn (Finset.Icc (-(j : ℤ)) (-1)) (fvd_M_E m c j l) := by
  have e : fvd_M_E m c j l = EJL m j l ∩ {W | cB (window W (-(j : ℤ)) (-1)) .C ≤ c} := by
    ext W; simp [fvd_M_E, EJL, NC, and_assoc]
  rw [e]
  exact GMS.RW.depOn_inter (depOn_EJL m j l)
    (GMS.depOn_window (a := -(j : ℤ)) (b := -1) (fun r => cB r .C ≤ c))

lemma fvd_M_E_disj (m c : ℕ) :
    Pairwise (Function.onFun Disjoint (fun jl : ℕ × ℤ => fvd_M_E m c jl.1 jl.2)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  obtain ⟨_, h1, h2, -⟩ := ha; obtain ⟨_, h3, h4, -⟩ := hb
  exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)

lemma fvd_M_ite_subset {S : Set Seq} (P : Prop) [Decidable P] : (if P then S else ∅) ⊆ S := by
  split_ifs <;> simp

lemma fvd_M_sumA (p : unitInterval) (m c : ℕ) (P : ℤ → Prop) :
    mu p (fvd_M_A m c ∩ {W | P (LH W m)}) =
      ∑' jl : ℕ × ℤ, if P jl.2 then mu p (fvd_M_E m c jl.1 jl.2) else 0 := by
  have e : fvd_M_A m c ∩ {W | P (LH W m)} =
      ⋃ jl : ℕ × ℤ, if P jl.2 then fvd_M_E m c jl.1 jl.2 else ∅ := by
    ext W
    simp only [fvd_M_A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(JH W m, LH W m), by simp only [h3, if_true]; exact ⟨h1, rfl, rfl, h2⟩⟩
    · rintro ⟨⟨j, l⟩, h⟩
      by_cases hP : P l
      · simp only [hP, if_true] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        exact ⟨⟨h1, h2 ▸ h4⟩, h3 ▸ hP⟩
      · simp [hP] at h
  rw [e, measure_iUnion]
  · refine tsum_congr fun jl => ?_
    split_ifs <;> simp
  · intro a b hab
    exact Disjoint.mono (fvd_M_ite_subset _) (fvd_M_ite_subset _) (fvd_M_E_disj m c hab)
  · intro jl; split_ifs
    · exact (fvd_M_depOn_E m c jl.1 jl.2).measurableSet
    · exact MeasurableSet.empty

lemma fvd_M_JH_of_Fm {x : List Demand} {m n : ℕ} (hm : 1 ≤ m) {W : Seq}
    (h : W ∈ fvd_Fm (m + n) x) : 1 ≤ JH W m := by
  rcases h.1 with h0 | h1
  · omega
  · obtain ⟨-, h2, -⟩ := JH_spec (X := W) (m := m + n) (exists_NH_of_JH h1)
    obtain ⟨i, hi1, -, hi⟩ := fvd_M_NH_reach (X := W) (M := m) (j := JH W (m + n)) hm (by omega)
    exact (JH_spec ⟨i, hi1, hi⟩).1

lemma fvd_M_sumF (p : unitInterval) (x : List Demand) {m : ℕ} (n : ℕ) (hm : 1 ≤ m)
    (hmh : m ≤ fvd_hf x) (P : ℤ → Prop) :
    mu p (fvd_Fm (m + n) x ∩ {W | P (LH W m)}) =
      ∑' jl : ℕ × ℤ, if P jl.2 then
        mu p (fvd_M_E m (fvd_cf x) jl.1 jl.2) * mu p (fvd_Fm n (fvd_M_xr x m jl.2)) else 0 := by
  have e : fvd_Fm (m + n) x ∩ {W | P (LH W m)} =
      ⋃ jl : ℕ × ℤ, if P jl.2 then fvd_M_E m (fvd_cf x) jl.1 jl.2 ∩
        shiftBy (-(jl.1 : ℤ)) ⁻¹' fvd_Fm n (fvd_M_xr x m jl.2) else ∅ := by
    ext W
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hF, hP⟩
      have hJ := fvd_M_JH_of_Fm hm hF
      obtain ⟨h1, h2⟩ := (fvd_M_Fm_iff x hm hmh hJ).1 hF
      refine ⟨(JH W m, LH W m), ?_⟩
      simp only [hP, if_true]
      exact ⟨⟨hJ, rfl, rfl, h1⟩, h2⟩
    · rintro ⟨⟨j, l⟩, h⟩
      by_cases hP : P l
      · simp only [hP, if_true] at h
        obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
        subst h2; subst h3
        exact ⟨(fvd_M_Fm_iff x hm hmh h1).2 ⟨h4, h5⟩, hP⟩
      · simp [hP] at h
  rw [e, measure_iUnion]
  · refine tsum_congr fun jl => ?_
    split_ifs
    · exact fvd_M_indep p (fvd_M_depOn_E _ _ _ _) n _
    · simp
  · intro a b hab
    exact Disjoint.mono ((fvd_M_ite_subset _).trans Set.inter_subset_left)
      ((fvd_M_ite_subset _).trans Set.inter_subset_left) (fvd_M_E_disj m _ hab)
  · intro jl; split_ifs
    · exact (fvd_M_depOn_E _ _ _ _).measurableSet.inter
        ((fvd_M_Fm_meas n _).preimage (Sheffield.Proved.VC.mp_shiftBy p _).measurable)
    · exact MeasurableSet.empty

/-! ## The weight is nonincreasing -/

lemma fvd_M_xr_mono (x : List Demand) (m : ℕ) {l l' : ℤ} (h : l ≤ l') (s : List Burger)
    (hs : fvd_shieldOK s (fvd_M_xr x m l') = true) : fvd_shieldOK s (fvd_M_xr x m l) = true := by
  unfold fvd_M_xr at hs ⊢
  rw [fvd_M_shieldOK_rep] at hs ⊢
  rw [show ((fvd_cf x : ℤ) - l).toNat = (((fvd_cf x : ℤ) - l).toNat - ((fvd_cf x : ℤ) - l').toNat)
    + ((fvd_cf x : ℤ) - l').toNat by omega, Function.iterate_add_apply]
  exact fvd_M_shieldOK_iterC _ hs

lemma fvd_M_w_anti (p : unitInterval) (x : List Demand) (m n : ℕ) :
    Antitone fun l : ℤ => mu p (fvd_Fm n (fvd_M_xr x m l)) := fun l l' h =>
  measure_mono fun _ hW => ⟨hW.1, fvd_M_xr_mono x m h _ hW.2⟩

/-! ## Chebyshev's sum inequality for a nonincreasing weight -/

lemma fvd_M_cheb {ι : Type*} (a : ι → ℝ≥0∞) (g : ι → ℤ) (w : ℤ → ℝ≥0∞) (hw : Antitone w)
    (u : ℤ) :
    (∑' i, if g i ≤ u then a i else 0) * (∑' i, a i * w (g i)) ≤
      (∑' i, if g i ≤ u then a i * w (g i) else 0) * (∑' i, a i) := by
  set S1 := ∑' i, if g i ≤ u then a i else 0
  set S2 := ∑' i, if g i ≤ u then 0 else a i
  set T1 := ∑' i, if g i ≤ u then a i * w (g i) else 0
  set T2 := ∑' i, if g i ≤ u then 0 else a i * w (g i)
  have hS : ∑' i, a i = S1 + S2 := by
    rw [← ENNReal.tsum_add]; congr 1; ext i; split_ifs <;> simp
  have hT : ∑' i, a i * w (g i) = T1 + T2 := by
    rw [← ENNReal.tsum_add]; congr 1; ext i; split_ifs <;> simp
  have h2 : T2 ≤ w u * S2 := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    split_ifs with h
    · simp
    · rw [mul_comm (w u)]; exact mul_le_mul_right (hw (le_of_lt (not_le.1 h))) _
  have h1 : w u * S1 ≤ T1 := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    split_ifs with h
    · rw [mul_comm (w u)]; exact mul_le_mul_right (hw h) _
    · simp
  rw [hS, hT]
  calc S1 * (T1 + T2) = S1 * T1 + S1 * T2 := mul_add _ _ _
    _ ≤ S1 * T1 + S1 * (w u * S2) := by gcongr
    _ = S1 * T1 + (w u * S1) * S2 := by ring
    _ ≤ S1 * T1 + T1 * S2 := by gcongr
    _ = T1 * (S1 + S2) := by ring

/-! ## Lemma `shield-tilt` -/

/-- **Lemma `shield-tilt`** (l.2705): for `1 ≤ m ≤ h_f(x)`, `m ≤ m'` and every `u`,
`P[L_m ≤ u, A] P[F_{m'}(x)] ≤ P[L_m ≤ u, F_{m'}(x)] P[A]`, `A = {J_m^H < J_{c_f(x)+1}^C}`. -/
theorem fvd_shield_tilt (p : unitInterval) : fvd_TiltStatement p := by
  intro x m m' hm hmh hmm' u
  obtain ⟨n, rfl⟩ : ∃ n, m' = m + n := ⟨m' - m, by omega⟩
  have hae := fvd_M_race_ae p m (fvd_cf x)
  have e1 : mu p ({W | LH W m ≤ u} ∩ fvd_raceW m (fvd_cf x + 1)) =
      mu p (fvd_M_A m (fvd_cf x) ∩ {W | (fun l : ℤ => l ≤ u) (LH W m)}) := by
    rw [Set.inter_comm]; exact measure_congr (hae.inter (Filter.eventuallyEq_set.2 (Eventually.of_forall fun _ => Iff.rfl)))
  have e2 : mu p (fvd_raceW m (fvd_cf x + 1)) =
      mu p (fvd_M_A m (fvd_cf x) ∩ {W | (fun _ : ℤ => True) (LH W m)}) := by
    rw [measure_congr hae]; simp
  have e3 : mu p ({W | LH W m ≤ u} ∩ fvd_Fm (m + n) x) =
      mu p (fvd_Fm (m + n) x ∩ {W | (fun l : ℤ => l ≤ u) (LH W m)}) := by rw [Set.inter_comm]
  have e4 : mu p (fvd_Fm (m + n) x) =
      mu p (fvd_Fm (m + n) x ∩ {W | (fun _ : ℤ => True) (LH W m)}) := by simp
  have key : mu p ({W | LH W m ≤ u} ∩ fvd_raceW m (fvd_cf x + 1)) * mu p (fvd_Fm (m + n) x) ≤
      mu p ({W | LH W m ≤ u} ∩ fvd_Fm (m + n) x) * mu p (fvd_raceW m (fvd_cf x + 1)) := by
    rw [e1, e2, e3, e4, fvd_M_sumA p m _ (fun l : ℤ => l ≤ u), fvd_M_sumA p m _ (fun _ : ℤ => True),
      fvd_M_sumF p x n hm hmh (fun l : ℤ => l ≤ u), fvd_M_sumF p x n hm hmh (fun _ : ℤ => True)]
    simp only [if_true]
    convert fvd_M_cheb (fun jl : ℕ × ℤ => mu p (fvd_M_E m (fvd_cf x) jl.1 jl.2)) (fun jl => jl.2)
      _ (fvd_M_w_anti p x m n) u
  rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) key

end FV
