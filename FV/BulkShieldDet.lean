import FV.BulkShieldDefs

/-!
# FV §14, Lemma `lem:bulk-shield`: deterministic part

* `fvf_struct`: between the last upcrossing `σ-1 → σ` of `H` above `k` and the downcrossing at
  `ρ`, the order list of `X(-ρ,-1)` is `P ++ Q` with `P` made of typed cheeseburger orders only
  and `Q` a sublist of the order list of `X(-(σ-1),-1)`.
* `fvf_inv2`, `fvf_final`: an abstract two-process lemma describing `R(w ++ x)` when `R(x)` is
  `c^a Q` (no burgers) and the fresh word `w` has at most `a` cheeseburgers in its reduction.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open GMS.XA GMS.FK2
open scoped Classical

noncomputable section

namespace FV

/-- Number of orders fillable by a hamburger. -/
def fvf_hf (l : List Demand) : ℕ := l.count (.ord .H) + l.count .flex

lemma fvf_count_extract {P : Demand → Bool} {l : List Demand} {x : Demand} {l' : List Demand}
    (h : extractFirst P l = some (x, l')) (y : Demand) :
    l.count y = l'.count y + (if x = y then 1 else 0) := by
  obtain ⟨u, v, rfl, rfl, -, -⟩ := extractFirst_spec P l x l' h
  simp only [List.count_append, List.count_cons, beq_iff_eq]
  split_ifs <;> omega

lemma fvf_sub_extract {P : Demand → Bool} {l : List Demand} {x : Demand} {l' : List Demand}
    (h : extractFirst P l = some (x, l')) : l'.Sublist l := by
  obtain ⟨u, v, rfl, rfl, -, -⟩ := extractFirst_spec P l x l' h
  exact List.Sublist.append_left (List.sublist_cons_self x v) u

lemma fvf_fillsH_false {y : Demand} (h : y.fills .H = false) : y = .ord .C := by
  rcases y with (_ | _) | _ <;> simp_all [Demand.fills]

lemma fvf_fillsC_ordH : (Demand.ord .H).fills .C = false := rfl
lemma fvf_fillsH_ordC : (Demand.ord .C).fills .H = false := rfl

/-! ## The structural lemma -/

/-- Invariant between the crossings. -/
def fvf_Inv1 (os : List Demand) (k : ℕ) (r : Reduced) : Prop :=
  r.burgers = [] ∧ ∃ P Q, r.orders = P ++ .ord .H :: Q ∧ Q.Sublist os ∧ Q.count (.ord .H) = k

/-- Terminal shape after the downcrossing. -/
def fvf_Fin1 (os : List Demand) (r : Reduced) : Prop :=
  ∃ P Q, r.orders = P ++ Q ∧ (∀ y ∈ P, y = .ord .C) ∧ Q.Sublist os

lemma fvf_inv1_step (os : List Demand) (k : ℕ) (s : Sym) (r : Reduced) (h : fvf_Inv1 os k r)
    (hb : (Reduced.stepLeft s r).burgers = []) :
    (fvf_Inv1 os k (Reduced.stepLeft s r) ∧ k + 1 ≤ cO (Reduced.stepLeft s r) .H) ∨
      (fvf_Fin1 os (Reduced.stepLeft s r) ∧ cO (Reduced.stepLeft s r) .H = k) := by
  obtain ⟨hr0, P, Q, hr, hQ, hQk⟩ := h
  obtain ⟨os', bs⟩ := r
  simp only at hr0 hr; subst hr0 hr
  have cnt : ∀ P' : List Demand, cO ⟨P' ++ .ord .H :: Q, []⟩ .H = P'.count (.ord .H) + k + 1 := by
    intro P'; simp [cO, List.count_append, hQk]; omega
  rcases s with b | b | _
  · rcases hP : extractFirst (fun o : Demand => o.fills b) P with _ | ⟨x, P'⟩
    · have hP0 := extractFirst_none _ P hP
      rcases b
      · -- cheeseburger: skips the separator
        rcases hQ' : extractFirst (fun o : Demand => o.fills .C) Q with _ | ⟨x, Q'⟩
        · exfalso
          have : extractFirst (fun o : Demand => o.fills .C) (P ++ .ord .H :: Q) = none := by
            rw [fvf_ef_append_none _ _ _ hP0]
            simp [extractFirst, fvf_fillsC_ordH, hQ']
          simp [Reduced.stepLeft, this] at hb
        · have : extractFirst (fun o : Demand => o.fills .C) (P ++ .ord .H :: Q) =
              some (x, P ++ .ord .H :: Q') := by
            rw [fvf_ef_append_none _ _ _ hP0]
            simp [extractFirst, fvf_fillsC_ordH, hQ']
          have hx : x ≠ .ord .H := by
            obtain ⟨-, -, -, -, hx, -⟩ := extractFirst_spec _ Q x Q' hQ'
            rintro rfl; simp [Demand.fills] at hx
          left
          simp only [Reduced.stepLeft, this]
          refine ⟨⟨rfl, P, Q', rfl, (fvf_sub_extract hQ').trans hQ, ?_⟩, ?_⟩
          · have := fvf_count_extract hQ' (.ord .H); simp [hx] at this; omega
          · have := fvf_count_extract hQ' (.ord .H); simp [hx] at this
            simp [cO, List.count_append, List.count_cons]; omega
      · -- hamburger: consumes the separator
        have : extractFirst (fun o : Demand => o.fills .H) (P ++ .ord .H :: Q) =
            some (.ord .H, P ++ Q) := fvf_ef_of _ P _ Q rfl hP0
        right
        simp only [Reduced.stepLeft, this]
        refine ⟨⟨P, Q, rfl, fun y hy => fvf_fillsH_false (hP0 y hy), hQ⟩, ?_⟩
        have : P.count (.ord .H) = 0 := List.count_eq_zero.2 (fun hm => by
          have := hP0 _ hm; simp [Demand.fills] at this)
        simp [cO, List.count_append, hQk, this]
    · have := fvf_ef_append_some _ P (.ord .H :: Q) x P' hP
      left
      simp only [Reduced.stepLeft, this]
      refine ⟨⟨rfl, P', Q, rfl, hQ, hQk⟩, ?_⟩
      rw [cnt]; omega
  · left
    refine ⟨⟨rfl, .ord b :: P, Q, rfl, hQ, hQk⟩, ?_⟩
    have := cnt (.ord b :: P); simp only [Reduced.stepLeft, List.cons_append] at this ⊢
    rw [this]; omega
  · left
    refine ⟨⟨rfl, .flex :: P, Q, rfl, hQ, hQk⟩, ?_⟩
    have := cnt (.flex :: P); simp only [Reduced.stepLeft, List.cons_append] at this ⊢
    rw [this]; omega

lemma fvf_inv1_init (os : List Demand) (k : ℕ) (s : Sym)
    (hk : cO ⟨os, []⟩ .H ≤ k) (hb : (Reduced.stepLeft s ⟨os, []⟩).burgers = [])
    (hup : k < cO (Reduced.stepLeft s ⟨os, []⟩) .H) :
    fvf_Inv1 os k (Reduced.stepLeft s ⟨os, []⟩) := by
  rcases s with b | b | _
  · exfalso
    rcases h : extractFirst (fun o : Demand => o.fills b) os with _ | ⟨x, os'⟩
    · simp [Reduced.stepLeft, h] at hb
    · simp only [Reduced.stepLeft, h, cO] at hup hk
      have := fvf_count_extract h (.ord .H); split_ifs at this <;> omega
  · rcases b
    · simp [Reduced.stepLeft, cO, List.count_cons] at hup hk; omega
    · simp only [Reduced.stepLeft, cO, List.count_cons] at hup hk ⊢
      refine ⟨rfl, [], os, rfl, List.Sublist.refl _, ?_⟩
      simp at hup; omega
  · simp [Reduced.stepLeft, cO, List.count_cons] at hup hk; omega

/-- **Structural lemma.** `s` is the last time `≤ m` with `H_s ≤ k`, `H > k` on `(s, r)`,
`H_r ≤ k`, no burgers up to `r`. Then `X(-r,-1)` has orders `P ++ Q`, `P` made of typed
cheeseburger orders, `Q` a sublist of the orders of `X(-s,-1)`. -/
lemma fvf_struct (X : Seq) {s r k : ℕ} (hsr : s + 1 < r)
    (hbur : ∀ j, j ≤ r → (fvf_W X j).burgers = [])
    (hHs : fvf_H X s ≤ k) (hHmid : ∀ j, s < j → j < r → k < fvf_H X j) (hHr : fvf_H X r ≤ k) :
    fvf_Fin1 (fvf_W X s).orders (fvf_W X r) := by
  have hWs : fvf_W X s = ⟨(fvf_W X s).orders, []⟩ := by
    rw [← hbur s (by omega)]
  have key : ∀ j, s + 1 ≤ j → j ≤ r →
      (fvf_Inv1 (fvf_W X s).orders k (fvf_W X j) ∧ k + 1 ≤ fvf_H X j) ∨
        (fvf_Fin1 (fvf_W X s).orders (fvf_W X j) ∧ fvf_H X j = k) := by
    intro j hj hjr
    induction j, hj using Nat.le_induction with
    | base =>
      have h := hHmid (s + 1) (by omega) (by omega)
      left
      refine ⟨?_, h⟩
      rw [fvf_W_succ, hWs]
      exact fvf_inv1_init _ _ _ (by rw [← hWs]; exact hHs)
        (by rw [← hWs, ← fvf_W_succ]; exact hbur _ (by omega))
        (by rw [← hWs, ← fvf_W_succ]; exact h)
    | succ j hj ih =>
      rcases ih (by omega) with ⟨hi, -⟩ | ⟨-, hk⟩
      · have := fvf_inv1_step _ k (X (-((j + 1 : ℕ) : ℤ))) _ hi
          (by rw [← fvf_W_succ]; exact hbur _ hjr)
        rw [← fvf_W_succ] at this
        exact this
      · exact absurd hk (by have := hHmid j (by omega) (by omega); omega)
  rcases key r (by omega) le_rfl with ⟨-, h⟩ | ⟨h, -⟩
  · omega
  · exact h

/-! ## The fresh continuation -/

/-- The invariant of the two-process picture: `Z = R(V ++ x)` where `R(x) = c^a Q₀`. -/
def fvf_Inv2 (a o' cq : ℕ) (V Z : Reduced) : Prop :=
  ∃ Q', Z = ⟨V.orders ++ List.replicate (a - cB V .C) (.ord .C) ++ Q', []⟩ ∧
    fvf_hf Q' + cB V .H = o' ∧ Q'.count (.ord .C) = cq

lemma fvf_ef_rep (b : Burger) (hb : b = .H) (n : ℕ) :
    ∀ y ∈ List.replicate n (Demand.ord .C), y.fills b = false := by
  intro y hy; rw [List.eq_of_mem_replicate hy, hb]; rfl

lemma fvf_inv2_step (a o' cq : ℕ) (s : Sym) (V Z : Reduced) (h : fvf_Inv2 a o' cq V Z)
    (hc : cB (Reduced.stepLeft s V) .C ≤ a) (hh : cB (Reduced.stepLeft s V) .H ≤ o') :
    fvf_Inv2 a o' cq (Reduced.stepLeft s V) (Reduced.stepLeft s Z) := by
  obtain ⟨Q', rfl, hQ1, hQ2⟩ := h
  obtain ⟨vo, vb⟩ := V
  rcases s with b | b | _
  · rcases hv : extractFirst (fun o : Demand => o.fills b) vo with _ | ⟨x, vo'⟩
    · have hv0 := extractFirst_none _ vo hv
      rcases b
      · -- new cheeseburger in V: absorbed by the `c^a` buffer
        simp only [Reduced.stepLeft, hv, cB, List.count_cons] at hc hh hQ1 ⊢
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        have ha : a - vb.count .C = (a - (vb.count .C + 1)) + 1 := by omega
        have e : extractFirst (fun o : Demand => o.fills .C)
            (vo ++ List.replicate (a - vb.count .C) (Demand.ord .C) ++ Q') =
            some (.ord .C, vo ++ List.replicate (a - (vb.count .C + 1)) (Demand.ord .C) ++ Q') := by
          rw [ha, List.append_assoc, fvf_ef_append_none _ _ _ hv0, List.replicate_succ,
            List.cons_append]
          simp [extractFirst, Demand.fills]
        simp only [e]
        refine ⟨Q', ?_, ?_, hQ2⟩
        · simp [cB]
        · simpa [cB] using hQ1
      · -- new hamburger in V: consumes an `H`/`F` order of `Q'`
        simp only [Reduced.stepLeft, hv, cB, List.count_cons] at hc hh hQ1 ⊢
        simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq] at hh hc
        have hQ0 : 1 ≤ fvf_hf Q' := by simp at hh; omega
        rcases hq : extractFirst (fun o : Demand => o.fills .H) Q' with _ | ⟨x, Q''⟩
        · exfalso
          have := extractFirst_none _ Q' hq
          have h1 : Q'.count (.ord .H) = 0 := List.count_eq_zero.2 (fun hm => by
            have := this _ hm; simp [Demand.fills] at this)
          have h2 : Q'.count .flex = 0 := List.count_eq_zero.2 (fun hm => by
            have := this _ hm; simp [Demand.fills] at this)
          simp [fvf_hf, h1, h2] at hQ0
        · have hx : x = .ord .H ∨ x = .flex := by
            obtain ⟨-, -, -, -, hx, -⟩ := extractFirst_spec _ Q' x Q'' hq
            rcases x with (_ | _) | _ <;> simp_all [Demand.fills]
          have e : extractFirst (fun o : Demand => o.fills .H)
              (vo ++ List.replicate (a - vb.count .C) (Demand.ord .C) ++ Q') =
              some (x, vo ++ List.replicate (a - vb.count .C) (Demand.ord .C) ++ Q'') := by
            rw [List.append_assoc, fvf_ef_append_none _ _ _ hv0,
              fvf_ef_append_none _ _ _ (fvf_ef_rep _ rfl _), hq]
            simp
          simp only [e]
          have c1 := fvf_count_extract hq (.ord .H)
          have c2 := fvf_count_extract hq .flex
          have c3 := fvf_count_extract hq (.ord .C)
          refine ⟨Q'', ?_, ?_, ?_⟩
          · simp [cB]
          · rcases hx with rfl | rfl <;> simp [fvf_hf, cB] at c1 c2 hQ1 ⊢ <;> omega
          · rcases hx with rfl | rfl <;> simp at c3 <;> omega
    · have e := fvf_ef_append_some _ vo (List.replicate (a - cB ⟨vo, vb⟩ .C) (Demand.ord .C) ++ Q')
        x vo' hv
      simp only [Reduced.stepLeft, hv, ← List.append_assoc] at e ⊢
      simp only [List.append_assoc] at e ⊢
      rw [e]
      exact ⟨Q', by simp [cB], by simpa [cB] using hQ1, hQ2⟩
  · exact ⟨Q', by simp [Reduced.stepLeft, cB], by simpa [Reduced.stepLeft, cB] using hQ1, hQ2⟩
  · exact ⟨Q', by simp [Reduced.stepLeft, cB], by simpa [Reduced.stepLeft, cB] using hQ1, hQ2⟩

/-- The step at which the `(o'+1)`-st hamburger survives. -/
lemma fvf_final (a o' cq : ℕ) (s : Sym) (V Z : Reduced) (h : fvf_Inv2 a o' cq V Z)
    (hh0 : cB V .H = o') (hh : cB (Reduced.stepLeft s V) .H = o' + 1) :
    s = .burger .H ∧ (Reduced.stepLeft s V).orders = V.orders ∧
      cB (Reduced.stepLeft s V) .C = cB V .C ∧
      Reduced.stepLeft s Z = ⟨List.replicate
        (V.orders.count (.ord .C) + (a - cB V .C) + cq) (.ord .C), [.H]⟩ := by
  obtain ⟨Q', rfl, hQ1, hQ2⟩ := h
  obtain ⟨vo, vb⟩ := V
  simp only [cB] at hh0 hh hQ1 ⊢
  rcases s with b | b | _
  · rcases hv : extractFirst (fun o : Demand => o.fills b) vo with _ | ⟨x, vo'⟩
    · have hv0 := extractFirst_none _ vo hv
      rcases b
      · simp [Reduced.stepLeft, hv, List.count_cons] at hh; omega
      · have eV : Reduced.stepLeft (.burger .H) ⟨vo, vb⟩ = ⟨vo, .H :: vb⟩ := by
          simp [Reduced.stepLeft, hv]
        rw [eV] at hh ⊢
        simp only [List.count_cons] at hh
        refine ⟨rfl, rfl, by simp, ?_⟩
        have hQ0 : fvf_hf Q' = 0 := by omega
        have hq : ∀ y ∈ Q', y.fills .H = false := by
          intro y hy; rcases y with (_ | _) | _
          · rfl
          · exfalso; simp [fvf_hf] at hQ0; exact absurd hy (List.count_eq_zero.1 hQ0.1)
          · exfalso; simp [fvf_hf] at hQ0; exact absurd hy (List.count_eq_zero.1 hQ0.2)
        have hall : ∀ y ∈ vo ++ List.replicate (a - vb.count .C) (Demand.ord .C) ++ Q',
            y.fills .H = false := by
          intro y hy
          simp only [List.mem_append] at hy
          rcases hy with (hy | hy) | hy
          · exact hv0 y hy
          · exact fvf_ef_rep _ rfl _ y hy
          · exact hq y hy
        simp only [Reduced.stepLeft, fvf_ef_none _ _ hall]
        congr 1
        rw [List.eq_replicate_iff]
        refine ⟨?_, fun y hy => fvf_fillsH_false (hall y hy)⟩
        have h1 : List.count (Demand.ord .C) vo = vo.length := by
          rw [List.count_eq_length]; intro y hy; rw [fvf_fillsH_false (hv0 y hy)]
        have h2 : List.count (Demand.ord .C) Q' = Q'.length := by
          rw [List.count_eq_length]; intro y hy; rw [fvf_fillsH_false (hq y hy)]
        simp only [List.length_append, List.length_replicate]
        omega
    · simp [Reduced.stepLeft, hv] at hh; omega
  · simp [Reduced.stepLeft] at hh; omega
  · simp [Reduced.stepLeft] at hh; omega

end FV
