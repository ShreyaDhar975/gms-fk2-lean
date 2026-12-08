import FV.OuterDefs

/-!
# FV §6.3, Prop. 20 (probabilistic half), part 1: forward regeneration (deterministic)

Source: `source/finite_volume_proof_reviewed.tex`, l.2128-2160 (forward blocks) and
l.2296-2306 (eq. `fp-simple-walk`).

Word-level facts about the forward block decomposition of `FV/OuterDefs.lean`:

* `fvc_P_c X j = cF (window X 1 j)` (the `F`-count of `R(X_1 ⋯ X_j)`) starts at `0`, is
  monotone and increases by at most `1` (`fvc_P_c_succ`); it increases exactly at an `F` read
  when the reduced prefix has no burgers.
* `fvc_P_tau_noBurger`: `R(X_1 ⋯ X_{τ_r})` has no burgers.
* **Forward regeneration** (`fvc_P_c_shift`, `fvc_P_tauOK_shift`, `fvc_P_tau_shift`):
  `τ_{r+m}(X) = τ_r(X) + τ_m(θ^{τ_r} X)` with `θ^s = shiftBy s`; block `r+1` of `X` is block `1`
  of `shiftBy τ_r X` (`fvc_P_blkCnt_succ`, `fvc_P_blkB_succ`, `fvc_P_blkQ_succ`).
* **eq. `fp-simple-walk`** (`fvc_P_walk_identity`): `A_{τ_r} = -∑_{i ≤ r} Q_i`, where
  `A_j = cntW (X_1 ⋯ X_j)` (#burgers − #orders).
* Locality (`fvc_P_local`): whether `τ_r = j`, and the values `τ_i`, `H_i`, `C_i` (`i ≤ r`) on
  that event, only depend on `X_1, …, X_j`.

Finiteness of `τ_r` is never used: everything is stated on the event `fvc_tauOK X r`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

noncomputable section

namespace FV

/-- The `F`-count of `R(X_1 ⋯ X_j)`. -/
def fvc_P_c (X : Seq) (j : ℕ) : ℕ := cF (window X 1 j)

lemma fvc_P_extractLast_flex (l : List Burger) :
    extractLast Demand.flex.fills l = none ↔ l = [] := by
  induction l with
  | nil => simp [extractLast]
  | cons a l ih =>
    simp only [extractLast, reduceCtorEq, iff_false]
    cases extractLast Demand.flex.fills l with
    | some y => simp
    | none => simp [Demand.fills]

lemma fvc_P_cF_step (r : Reduced) (x : Sym) :
    cF (r.step x) = cF r + if x = .flex ∧ r.burgers = [] then 1 else 0 := by
  cases x with
  | burger b => simp [Reduced.step, cF]
  | order b =>
    simp only [Reduced.step, Reduced.fill, reduceCtorEq, false_and, if_false, add_zero]
    cases extractLast (Demand.ord b).fills r.burgers with
    | none => simp [cF, List.count_append]
    | some y => simp [cF]
  | flex =>
    simp only [Reduced.step, Reduced.fill, true_and]
    by_cases h : r.burgers = []
    · rw [(fvc_P_extractLast_flex _).2 h]; simp [cF, List.count_append, h]
    · rcases hy : extractLast Demand.flex.fills r.burgers with _ | y
      · exact absurd ((fvc_P_extractLast_flex _).1 hy) h
      · simp [cF, h]

lemma fvc_P_burgers_step_flex (r : Reduced) (h : r.burgers = []) :
    (r.step .flex).burgers = [] := by
  simp only [Reduced.step, Reduced.fill]
  rw [(fvc_P_extractLast_flex _).2 h]; exact h

lemma fvc_P_window_succ (X : Seq) (j : ℕ) :
    window X 1 ((j + 1 : ℕ) : ℤ) = (window X 1 j).step (X ((j : ℤ) + 1)) := by
  rw [Nat.cast_succ]; exact GMS.window_succ X j

lemma fvc_P_window_zero (X : Seq) : window X 1 ((0 : ℕ) : ℤ) = Reduced.empty := by
  simp [window, Sheffield.segment, reduce]

lemma fvc_P_c_zero (X : Seq) : fvc_P_c X 0 = 0 := by
  rw [fvc_P_c, fvc_P_window_zero]; rfl

lemma fvc_P_c_succ (X : Seq) (j : ℕ) :
    fvc_P_c X (j + 1) = fvc_P_c X j +
      if X ((j : ℤ) + 1) = .flex ∧ (window X 1 j).burgers = [] then 1 else 0 := by
  unfold fvc_P_c; rw [fvc_P_window_succ, fvc_P_cF_step]

lemma fvc_P_c_succ_le (X : Seq) (j : ℕ) : fvc_P_c X (j + 1) ≤ fvc_P_c X j + 1 := by
  rw [fvc_P_c_succ]; split_ifs <;> omega

lemma fvc_P_c_mono (X : Seq) : Monotone (fvc_P_c X) :=
  monotone_nat_of_le_succ fun j => by rw [fvc_P_c_succ]; omega

lemma fvc_P_ivt (X : Seq) (r : ℕ) (h : ∃ j, r ≤ fvc_P_c X j) : ∃ j, fvc_P_c X j = r := by
  classical
  rcases hj : Nat.find h with _ | k
  · have := Nat.find_spec h; rw [hj, fvc_P_c_zero] at this
    exact ⟨0, by rw [fvc_P_c_zero]; omega⟩
  · have h1 := Nat.find_spec h
    have h2 := Nat.find_min h (show k < Nat.find h by omega)
    rw [hj] at h1
    have := fvc_P_c_succ_le X k
    exact ⟨k + 1, by omega⟩

lemma fvc_P_tauOK_iff (X : Seq) (r : ℕ) : fvc_tauOK X r ↔ ∃ j, fvc_P_c X j = r := Iff.rfl

lemma fvc_P_tauOK_zero (X : Seq) : fvc_tauOK X 0 := ⟨0, fvc_P_c_zero X⟩

lemma fvc_P_tauOK_mono {X : Seq} {r r' : ℕ} (hr : r ≤ r') (h : fvc_tauOK X r') :
    fvc_tauOK X r := by
  obtain ⟨j, hj⟩ := h
  exact fvc_P_ivt X r ⟨j, by unfold fvc_P_c; omega⟩

lemma fvc_P_tau_spec {X : Seq} {r : ℕ} (h : fvc_tauOK X r) :
    fvc_P_c X (fvc_tau X r) = r ∧ ∀ j < fvc_tau X r, fvc_P_c X j < r := by
  have e : fvc_tau X r = Nat.find h := by rw [fvc_tau, dif_pos h]
  have h1 : fvc_P_c X (fvc_tau X r) = r := by rw [e]; exact Nat.find_spec h
  refine ⟨h1, fun j hj => ?_⟩
  have h2 : fvc_P_c X j ≠ r := by rw [e] at hj; exact Nat.find_min h hj
  have := fvc_P_c_mono X hj.le
  omega

lemma fvc_P_tau_eq_iff {X : Seq} {r : ℕ} (t : ℕ) :
    (fvc_tauOK X r ∧ fvc_tau X r = t) ↔ (fvc_P_c X t = r ∧ ∀ j < t, fvc_P_c X j ≠ r) := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨h1, h2⟩ := fvc_P_tau_spec h
    exact ⟨h1, fun j hj => (h2 j hj).ne⟩
  · rintro ⟨h1, h2⟩
    have h : fvc_tauOK X r := ⟨t, h1⟩
    refine ⟨h, ?_⟩
    rw [fvc_tau, dif_pos h]
    exact (Nat.find_eq_iff h).2 ⟨h1, fun j hj => h2 j hj⟩

lemma fvc_P_tau_zero (X : Seq) : fvc_tau X 0 = 0 :=
  ((fvc_P_tau_eq_iff 0).2 ⟨fvc_P_c_zero X, fun j hj => absurd hj (by omega)⟩).2

lemma fvc_P_tau_mono {X : Seq} {r r' : ℕ} (hr : r ≤ r') (h : fvc_tauOK X r') :
    fvc_tau X r ≤ fvc_tau X r' := by
  have h' := fvc_P_tauOK_mono hr h
  by_contra hlt
  have := (fvc_P_tau_spec h').2 _ (not_le.1 hlt)
  rw [(fvc_P_tau_spec h).1] at this
  omega

/-- At `τ_r` (`r ≥ 1`): `X_{τ_r} = F`, and `R(X_1 ⋯ X_{τ_r - 1})` has no burgers and `r - 1`
flexible orders. -/
lemma fvc_P_tau_last {X : Seq} {r : ℕ} (hr : 1 ≤ r) (h : fvc_tauOK X r) :
    ∃ k, fvc_tau X r = k + 1 ∧ X ((k : ℤ) + 1) = .flex ∧ (window X 1 k).burgers = [] ∧
      fvc_P_c X k = r - 1 := by
  obtain ⟨h1, h2⟩ := fvc_P_tau_spec h
  rcases ht : fvc_tau X r with _ | k
  · rw [ht, fvc_P_c_zero] at h1; omega
  · rw [ht] at h1 h2
    have h3 := h2 k (by omega)
    rw [fvc_P_c_succ] at h1
    split_ifs at h1 with hc
    · exact ⟨k, rfl, hc.1, hc.2, by omega⟩
    · omega

lemma fvc_P_tau_noBurger {X : Seq} {r : ℕ} (h : fvc_tauOK X r) :
    (window X 1 (fvc_tau X r)).burgers = [] := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [fvc_P_tau_zero, fvc_P_window_zero]; rfl
  · obtain ⟨k, hk, hF, hB, -⟩ := fvc_P_tau_last hr h
    rw [hk, fvc_P_window_succ, hF]
    exact fvc_P_burgers_step_flex _ hB

/-! ## Forward regeneration -/

/-- After a burger-free prefix, the `F`-counts add. -/
lemma fvc_P_c_shift {X : Seq} {r : ℕ} (h : fvc_tauOK X r) (k : ℕ) :
    fvc_P_c X (fvc_tau X r + k) = r + fvc_P_c (shiftBy (fvc_tau X r) X) k := by
  set s := fvc_tau X r with hs
  have hB := fvc_P_tau_noBurger h
  have hc := (fvc_P_tau_spec h).1
  rw [← hs] at hB hc
  unfold fvc_P_c at hc ⊢
  rw [GMS.FK2.window_shiftBy]
  unfold window at hB hc ⊢
  rw [show (((s + k : ℕ) : ℤ)) = (s : ℤ) + k by push_cast; ring,
    Sheffield.Proved.segment_append X 1 s ((s : ℤ) + k) (by omega) (by omega),
    Sheffield.Proved.reduce_append_key]
  have e : reduce (Sheffield.segment X 1 (s : ℤ)) =
      ⟨(reduce (Sheffield.segment X 1 (s : ℤ))).orders ++ Reduced.empty.orders, Reduced.empty.burgers⟩ := by
    rcases hr : reduce (Sheffield.segment X 1 (s : ℤ)) with ⟨o, b⟩
    rw [hr] at hB; simp only at hB; simp [hB, Reduced.empty]
  rw [e, GMS.foldl_prepend]
  simp only [cF, List.count_append] at hc ⊢
  rw [hc, show (1 : ℤ) + s = (s : ℤ) + 1 by ring, show ((k : ℕ) : ℤ) + s = (s : ℤ) + k by ring]
  rfl

lemma fvc_P_tauOK_shift {X : Seq} {r : ℕ} (h : fvc_tauOK X r) (m : ℕ) :
    fvc_tauOK X (r + m) ↔ fvc_tauOK (shiftBy (fvc_tau X r) X) m := by
  constructor
  · rintro ⟨j, hj⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact fvc_P_tauOK_zero _
    · by_cases hjs : j < fvc_tau X r
      · have := (fvc_P_tau_spec h).2 j hjs
        change fvc_P_c X j = r + m at hj; omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjs)
        have := fvc_P_c_shift h k
        change fvc_P_c X _ = r + m at hj
        exact ⟨k, by change fvc_P_c _ k = m; omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨fvc_tau X r + k, ?_⟩
    have := fvc_P_c_shift h k
    change fvc_P_c _ k = m at hk
    change fvc_P_c X _ = r + m
    omega

lemma fvc_P_tau_shift {X : Seq} {r : ℕ} (h : fvc_tauOK X r) {m : ℕ}
    (hm : fvc_tauOK (shiftBy (fvc_tau X r) X) m) :
    fvc_tau X (r + m) = fvc_tau X r + fvc_tau (shiftBy (fvc_tau X r) X) m := by
  obtain ⟨hY1, hY2⟩ := fvc_P_tau_spec hm
  refine ((fvc_P_tau_eq_iff _).2 ⟨?_, fun j hj => ?_⟩).2
  · rw [fvc_P_c_shift h, hY1]
  · by_cases hjs : j < fvc_tau X r
    · have := (fvc_P_tau_spec h).2 j hjs; omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjs)
      rw [fvc_P_c_shift h]
      have := hY2 k (by omega); omega

/-- The successor block is the first block of the shifted word. -/
lemma fvc_P_succ_data {X : Seq} {r : ℕ} (h : fvc_tauOK X (r + 1)) :
    fvc_tauOK X r ∧ fvc_tauOK (shiftBy (fvc_tau X r) X) 1 ∧
      fvc_tau X (r + 1) = fvc_tau X r + fvc_tau (shiftBy (fvc_tau X r) X) 1 := by
  have hr := fvc_P_tauOK_mono (Nat.le_succ r) h
  have hY := (fvc_P_tauOK_shift hr 1).1 h
  exact ⟨hr, hY, fvc_P_tau_shift hr hY⟩

lemma fvc_P_blkCnt_succ {X : Seq} {r : ℕ} (h : fvc_tauOK X (r + 1)) (b : Burger) :
    fvc_blkCnt X (r + 1) b = fvc_blkCnt (shiftBy (fvc_tau X r) X) 1 b := by
  obtain ⟨-, -, he⟩ := fvc_P_succ_data h
  unfold fvc_blkCnt
  rw [Nat.add_sub_cancel, Nat.sub_self, fvc_P_tau_zero, he, GMS.FK2.window_shiftBy]
  congr 2 <;> push_cast <;> ring

lemma fvc_P_blkQ_succ {X : Seq} {r : ℕ} (h : fvc_tauOK X (r + 1)) :
    fvc_blkQ X (r + 1) = fvc_blkQ (shiftBy (fvc_tau X r) X) 1 := by
  unfold fvc_blkQ; rw [fvc_P_blkCnt_succ h, fvc_P_blkCnt_succ h]

lemma fvc_P_blkB_succ {X : Seq} {r : ℕ} (h : fvc_tauOK X (r + 1)) :
    fvc_blkB X (r + 1) = fvc_blkB (shiftBy (fvc_tau X r) X) 1 := by
  obtain ⟨-, -, he⟩ := fvc_P_succ_data h
  have h1 : fvc_blkSeq X (r + 1) = fvc_blkSeq (shiftBy (fvc_tau X r) X) 1 := by
    unfold fvc_blkSeq
    rw [GMS.FK2.shiftBy_shiftBy, he]; push_cast; ring_nf
  have h2 : fvc_blkLen X (r + 1) = fvc_blkLen (shiftBy (fvc_tau X r) X) 1 := by
    unfold fvc_blkLen
    rw [Nat.add_sub_cancel, Nat.sub_self, fvc_P_tau_zero, he]; omega
  have h3 : fvc_blkN X (r + 1) = fvc_blkN (shiftBy (fvc_tau X r) X) 1 := by
    unfold fvc_blkN; simp only [h1, h2]
  unfold fvc_blkB fvc_blkBt
  rw [h1, h3]

/-! ## eq. `fp-simple-walk` -/

lemma fvc_P_orders_len (l : List Demand) :
    l.length = l.count (.ord .H) + l.count (.ord .C) + l.count .flex := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with (_ | _) | _ <;> simp [List.count_cons, ih] <;> omega

lemma fvc_P_cntW_orders (l : List Demand) : cntW (l.map Demand.toSym) = -(l.length : ℤ) := by
  induction l with
  | nil => simp [cntW]
  | cons a l ih =>
    rw [List.map_cons, show (a.toSym :: l.map Demand.toSym) = [a.toSym] ++ l.map Demand.toSym
      from rfl, Sheffield.Proved.cntW_append, ih]
    rcases a with _ | _ <;> simp [cntW, Demand.toSym, Sym.cnt] <;> ring

lemma fvc_P_block1_cnt {Y : Seq} (h : fvc_tauOK Y 1) :
    cntW (Sheffield.segment Y 1 (fvc_tau Y 1)) = -fvc_blkQ Y 1 := by
  obtain ⟨k, hk, hF, hB, hc⟩ := fvc_P_tau_last le_rfl h
  rw [hk, Sheffield.Proved.segment_succ, Sheffield.Proved.cntW_append, hF]
  have e1 : cntW (Sheffield.segment Y 1 k) = cntW (window Y 1 k).toWord := by
    rw [window, Sheffield.Proved.Var.cntW_reduce]
  have e2 : cntW (window Y 1 k).toWord = -((window Y 1 k).orders.length : ℤ) := by
    rw [Reduced.toWord, hB, List.map_nil, List.append_nil, fvc_P_cntW_orders]
  rw [e1, e2, fvc_P_orders_len]
  unfold fvc_blkQ fvc_blkCnt
  rw [Nat.sub_self, fvc_P_tau_zero, hk, Nat.cast_zero, zero_add, Nat.cast_succ,
    add_sub_cancel_right]
  have hc' : (window Y 1 k).orders.count .flex = 0 := hc
  simp only [cO, hc', Nat.cast_add, Nat.cast_zero]
  simp [cntW, Sym.cnt]; ring

/-- **eq. `fp-simple-walk`**: `A_{τ_r} = -∑_{i ≤ r} Q_i`. -/
theorem fvc_P_walk_identity {X : Seq} {r : ℕ} (h : fvc_tauOK X r) :
    cntW (Sheffield.segment X 1 (fvc_tau X r)) = -∑ i ∈ Finset.Icc 1 r, fvc_blkQ X i := by
  induction r with
  | zero => simp [fvc_P_tau_zero, Sheffield.segment, cntW]
  | succ r ih =>
    obtain ⟨hr, hY, he⟩ := fvc_P_succ_data h
    rw [he, Finset.sum_Icc_succ_top (by omega), fvc_P_blkQ_succ h, neg_add, ← fvc_P_block1_cnt hY,
      ← ih hr, ← Sheffield.Proved.cntW_append, Sheffield.Proved.VC.segment_shiftBy]
    congr 1
    rw [Sheffield.Proved.segment_append X 1 (fvc_tau X r) (((fvc_tau X r +
      fvc_tau (shiftBy (fvc_tau X r) X) 1 : ℕ) : ℤ)) (by omega) (by push_cast; omega)]
    congr 2 <;> push_cast <;> ring

lemma fvc_P_blkQ_pos (X : Seq) (i : ℕ) : 1 ≤ fvc_blkQ X i := by
  unfold fvc_blkQ; omega

lemma fvc_P_blkCnt_le_Q (X : Seq) (i : ℕ) : (fvc_blkCnt X i .C : ℤ) < fvc_blkQ X i := by
  unfold fvc_blkQ; omega

end FV
