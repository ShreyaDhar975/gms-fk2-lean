import FV.CompletionDefs

/-!
# FV result 30 / 35: deterministic word combinatorics

* `fve_U_kernel_event`: on `E_n^l`, at an observation time `t < n` with the unread word
  `W = θ^{-t}X ∈ F_{o(y)}(y)` (`y` the observed orders), `W` has its `o(y)`-th hamburger
  record at time `n − t`, with `L^H = c(y) − l`, and its reduced word at that time has length
  `≥ |c(y) − l| + 1` (l.2990-2994 of the paper, "On `E_n^l` at the regularized history `y` …").
* `fve_U_split_counts`: counting relations between the burgers of the fresh word between an
  initial order-only history `R(x)` and a later burger-free observation (l.3068-3080).
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open scoped Classical

noncomputable section

namespace FV

/-! ## Feeding orders to a stack: counting -/

/-- Under `shieldOK`, every cheeseburger of `s` is consumed by a typed cheeseburger order. -/
lemma fve_U_countC_bal {s : List Burger} {x : List Demand} (h : fvd_shieldOK s x = true) :
    s.count .C + (fvd_R_run s x).2.count (.ord .C) = x.count (.ord .C) := by
  induction x generalizing s with
  | nil =>
    simp only [fvd_shieldOK, decide_eq_true_eq] at h
    simp [fvd_R_run, List.count_eq_zero_of_not_mem h]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_shieldOK, hext] at h
      simp only [fvd_R_run, hext]
      have := ih h
      have hall := fvd_R_ex_none hext
      rcases o with (_ | _) | _
      · have h0 : s.count .C = 0 := List.count_eq_zero.2 fun hm => by
          have := hall _ hm; simp [Demand.fills] at this
        simp; omega
      · simp; omega
      · simp; omega
    · simp only [fvd_shieldOK, hext] at h
      simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      split_ifs at h with hcond
      have := ih h
      have h1 := hc .C
      rcases o with (_ | _) | _ <;> rcases b with _ | _ <;>
        simp [Demand.fills] at hP h1 hcond <;> simp <;> omega

/-- Unmatched orders form a sublist. -/
lemma fve_U_run_sublist2 (s : List Burger) (x : List Demand) : (fvd_R_run s x).2.Sublist x := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]; exact (ih s).cons_cons o
    · simp only [fvd_R_run, hext]; exact (ih s').cons o

/-- A typed order of `x` either consumes a burger of its type or stays unmatched. -/
lemma fve_U_count_ord_le (β : Burger) (s : List Burger) (x : List Demand) :
    x.count (.ord β) ≤ s.count β + (fvd_R_run s x).2.count (.ord β) := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]
      have := ih s
      by_cases ho : o = .ord β
      · subst ho; simp; omega
      · simp [ho]; omega
    · simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      have := ih s'
      have h1 := hc β
      by_cases ho : o = .ord β
      · subst ho
        have hb : b = β := by cases b <;> cases β <;> simp_all [Demand.fills]
        subst hb; simp at h1 ⊢; omega
      · simp [ho]; split_ifs at h1 <;> omega

/-- Burgers of type `β` of `s` are consumed by typed `β` orders or flexible orders. -/
lemma fve_U_count_bur_le (β : Burger) (s : List Burger) (x : List Demand) :
    s.count β ≤ x.count (.ord β) + x.count .flex + (fvd_R_run s x).1.count β := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨b, s'⟩
    · simp only [fvd_R_run, hext]
      have := ih s
      have h1 := (List.sublist_cons_self o os).count_le (Demand.ord β)
      have h2 := (List.sublist_cons_self o os).count_le Demand.flex
      omega
    · simp only [fvd_R_run, hext]
      obtain ⟨-, hP, -, hc⟩ := fvd_R_ex_some hext
      have := ih s'
      have h1 := hc β
      rcases o with (_ | _) | _ <;> rcases b with _ | _ <;> rcases β with _ | _ <;>
        simp [Demand.fills] at hP h1 <;> simp <;> omega

/-! ## The kernel event -/

lemma fve_U_target_burgers (l : ℕ) : (fve_target l).burgers = [.H] := rfl
lemma fve_U_target_orders (l : ℕ) : (fve_target l).orders = List.replicate l (.ord .C) := rfl

lemma fve_U_o_pos (y : List Demand) : 1 ≤ fvd_o y := by unfold fvd_o; omega

/-- Burgers of `X(-(t+j),-t-1)` for `t + j < J` satisfy `N_H ≤ o(y) − 1`, `y = X(-t,-1)`. -/
lemma fve_U_NH_before {X : Seq} {t j : ℕ} (hj : t + j < Jtime X) :
    (window (shiftBy (-(t : ℤ)) X) (-(j : ℤ)) (-1)).burgers.count .H + 1 ≤
      fvd_o (fvd_R_obs X t) := by
  rw [fvd_R_window_shift']
  have hsplit := fvd_R_window_split X (Nat.le_add_right t j)
  have hb := fvd_R_J_lt hj
  rw [hsplit] at hb
  have h0 : (fvd_R_run (window X (-((t + j : ℕ) : ℤ)) (-(t : ℤ) - 1)).burgers
      (window X (-(t : ℤ)) (-1)).orders).1 = [] := List.append_eq_nil_iff.1 hb |>.1
  have := fve_U_count_bur_le .H (window X (-((t + j : ℕ) : ℤ)) (-(t : ℤ) - 1)).burgers
    (window X (-(t : ℤ)) (-1)).orders
  rw [h0] at this
  simp only [List.count_nil, add_zero] at this
  unfold fvd_o fvd_R_obs; omega

/-- **The kernel event** (l.2990-2994): on `E_n^l`, at an observation time `t < n` whose
unread word `W = θ^{-t}X` lies in `F_{o(y)}(y)`, `y = X(-t,-1)`:
`J_{o(y)}^H(W) = n − t`, `L_{o(y)}^H(W) = c(y) − l`, and `|W(-(n-t),-1)| ≥ |c(y) − l| + 1`. -/
theorem fve_U_kernel_event {X : Seq} {n t l : ℕ} (htn : t < n) (hJ : Jtime X = n)
    (hwin : window X (-(n : ℤ)) (-1) = fve_target l)
    (hF : shiftBy (-(t : ℤ)) X ∈ fvd_R_FF (fvd_R_obs X t)) :
    shiftBy (-(t : ℤ)) X ∈ EJL (fvd_o (fvd_R_obs X t)) (n - t)
        (((fvd_R_obs X t).count (.ord .C) : ℤ) - l) ∩
      Hsup (n - t) (|(((fvd_R_obs X t).count (.ord .C) : ℤ) - l : ℤ)| + 1 : ℝ) := by
  set W := shiftBy (-(t : ℤ)) X with hW
  set y := fvd_R_obs X t with hy
  set o := fvd_o y with ho
  have ho1 : 1 ≤ o := fve_U_o_pos y
  set k := n - t with hk
  have hk1 : 1 ≤ k := by omega
  -- burgers before `k`
  have hbefore : ∀ j, j < k → (window W (-(j : ℤ)) (-1)).burgers.count .H < o := by
    intro j hj
    exact fve_U_NH_before (X := X) (t := t) (j := j) (by omega)
  -- the record exists
  have hFm : W ∈ fvd_Fm o y := hF
  have hJ1 : 1 ≤ JH W o := by
    rcases hFm.1 with h0 | h1
    · omega
    · exact h1
  have hNHJ : NH W (JH W o) = o := fvd_R_JH_spec' hJ1
  have hkJ : k ≤ JH W o := by
    by_contra hc
    push Not at hc
    have := hbefore _ hc
    rw [fvd_R_NH_eq] at hNHJ; omega
  -- shieldOK at time `k`
  obtain ⟨t', ht'⟩ := fvd_R_burgers_suffix W hkJ
  have hok : fvd_shieldOK (window W (-(JH W o : ℤ)) (-1)).burgers y = true := by
    have := hFm.2
    simp only [fvd_Wm, if_neg (show o ≠ 0 by omega)] at this
    exact this
  rw [ht', fvd_R_shieldOK_append_stack, Bool.and_eq_true] at hok
  have hok' := hok.1
  -- the target at time `n`, split at `t`
  have hVk : window X (-(n : ℤ)) (-(t : ℤ) - 1) = window W (-(k : ℤ)) (-1) :=
    fvd_R_window_shift X htn.le
  have hsplit := fvd_R_window_split X htn.le
  rw [hwin, hVk] at hsplit
  have hYb : (window X (-(t : ℤ)) (-1)).burgers = [] := fvd_R_J_lt (by omega)
  rw [hYb, List.append_nil] at hsplit
  have hbur : (fvd_R_run (window W (-(k : ℤ)) (-1)).burgers y).1 = [.H] := by
    have := congrArg Reduced.burgers hsplit
    exact this.symm
  have hord : (window W (-(k : ℤ)) (-1)).orders ++
      (fvd_R_run (window W (-(k : ℤ)) (-1)).burgers y).2 = List.replicate l (.ord .C) := by
    have := congrArg Reduced.orders hsplit
    exact this.symm
  -- `N_H(W(-k,-1)) = o`
  have hcount := fvd_R_count_H_eq_of_shieldOK hok' (by rw [hbur]; simp)
  rw [hbur] at hcount
  have hNHk : (window W (-(k : ℤ)) (-1)).burgers.count .H = o := by
    rw [hcount]; simp [ho, fvd_o]
  have hJk : JH W o = k := by
    have := (fvd_R_JH_le_of_le (X := W) (j := k) ho1 (by rw [fvd_R_NH_eq, hNHk])).2
    omega
  -- cheeseburger balance
  have hbal := fve_U_countC_bal hok'
  have hcl := congrArg (List.count (Demand.ord .C)) hord
  rw [List.count_append, List.count_replicate_self] at hcl
  refine ⟨⟨by omega, hJk, ?_⟩, ⟨k, Finset.mem_Icc.2 ⟨hk1, le_rfl⟩, ?_⟩⟩
  · unfold LH
    rw [hJk]
    simp only [cB, cO]
    omega
  · simp only [Reduced.length]
    have h1 : (window W (-(k : ℤ)) (-1)).orders.count (.ord .C) ≤
        (window W (-(k : ℤ)) (-1)).orders.length := List.count_le_length
    have h2 : (window W (-(k : ℤ)) (-1)).burgers.count .C +
        (window W (-(k : ℤ)) (-1)).burgers.count .H ≤
        (window W (-(k : ℤ)) (-1)).burgers.length := by
      have := fvd_M_length_eq (window W (-(k : ℤ)) (-1)).burgers; omega
    have h3 : (|((y.count (.ord .C) : ℤ) - l : ℤ)| : ℤ) ≤
        (window W (-(k : ℤ)) (-1)).orders.count (.ord .C) +
          (window W (-(k : ℤ)) (-1)).burgers.count .C := by
      rw [abs_le]; constructor <;> push_cast <;> omega
    have h4 : (|((y.count (.ord .C) : ℤ) - l : ℤ)| : ℤ) + 1 ≤
        ((window W (-(k : ℤ)) (-1)).orders.length + (window W (-(k : ℤ)) (-1)).burgers.length : ℕ) := by
      push_cast; omega
    have h5 : ((|((y.count (.ord .C) : ℤ) - l : ℤ)| + 1 : ℤ) : ℝ) ≤
        (((window W (-(k : ℤ)) (-1)).orders.length +
          (window W (-(k : ℤ)) (-1)).burgers.length : ℕ) : ℤ) := by exact_mod_cast h4
    push_cast at h5 ⊢
    linarith

/-! ## Splitting a burger-free observation at an initial history -/

/-- Counting relations (l.3068-3080). `N ≤ j`, `X(-j,-1)` burger-free (`Z`), `X(-N,-1) = R`
burger-free, `V = X(-j,-N-1)`. -/
theorem fve_U_split_counts {X : Seq} {N j : ℕ} (hNj : N ≤ j)
    (hZ : (window X (-(j : ℤ)) (-1)).burgers = [])
    (hR : (window X (-(N : ℤ)) (-1)).burgers = []) (β : Burger) :
    let V := window X (-(j : ℤ)) (-(N : ℤ) - 1)
    let R := window X (-(N : ℤ)) (-1)
    let Z := window X (-(j : ℤ)) (-1)
    V.burgers.count β ≤ R.orders.count (.ord β) + R.orders.count .flex ∧
      R.orders.count (.ord β) ≤ V.burgers.count β + Z.orders.count (.ord β) ∧
      V.orders.count (.ord β) ≤ Z.orders.count (.ord β) ∧
      V.orders.count .flex ≤ Z.orders.count .flex ∧
      Z.orders.count .flex ≤ V.orders.count .flex + R.orders.count .flex := by
  intro V R Z
  have hsplit := fvd_R_window_split X hNj
  have hZb := hZ
  rw [hsplit] at hZb
  dsimp only at hZb
  rw [hR, List.append_nil] at hZb
  have hZo : Z.orders = V.orders ++ (fvd_R_run V.burgers R.orders).2 := by
    show (window X (-(j : ℤ)) (-1)).orders = _
    rw [hsplit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := fve_U_count_bur_le β V.burgers R.orders
    rw [hZb] at this; simpa using this
  · have := fve_U_count_ord_le β V.burgers R.orders
    rw [hZo, List.count_append]; omega
  · rw [hZo, List.count_append]; omega
  · rw [hZo, List.count_append]; omega
  · rw [hZo, List.count_append]
    have := (fve_U_run_sublist2 V.burgers R.orders).count_le Demand.flex
    omega

/-- Flexible orders do not increase when prepending a segment without flexible orders. -/
lemma fve_U_flex_regularized {X : Seq} {j j' : ℕ} (hjj : j ≤ j')
    (hnf : Demand.flex ∉ (window X (-(j' : ℤ)) (-(j : ℤ) - 1)).orders) :
    (window X (-(j' : ℤ)) (-1)).orders.count .flex ≤
      (window X (-(j : ℤ)) (-1)).orders.count .flex := by
  rw [fvd_R_window_split X hjj]
  simp only [List.count_append, List.count_eq_zero_of_not_mem hnf, zero_add]
  exact (fve_U_run_sublist2 _ _).count_le _

end FV
