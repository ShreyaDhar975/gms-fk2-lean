import FV.OuterDefs

/-!
# FV §6: deterministic word combinatorics, part 1 (counts, outer split, atom geometry)

Source: `source/finite_volume_proof_reviewed.tex`, l.1866-1885 (eq. `outer-positive-sum`),
l.2083-2100, l.2348-2445; GMSI Lemmas 2.7-2.8 (`prop-discrete-outer`,
`prop-extra-bubbles-discrete`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

variable {X : Seq}

/-! ## a.s. regularity -/

theorem fvc_good_ae (p : unitInterval) : ∀ᵐ X ∂(mu p), fvc_Good X := by
  filter_upwards [GMS.LP.ae_allM p, GMS.XA.ae_noflex p, fvd_A_ae_OK_shift p] with X h1 h2 h3
  refine ⟨h1, h2, fun s n => ?_⟩
  rw [fvd_A_OKn_iff]
  intro i _
  rw [fvd_A_iterate, fvd_A_shiftBy_shiftBy]; exact h3 _

/-! ## Counting unmatched letters of a window -/

/-- The letters `s` (not a burger) of `X(c, r)` are the indices `k ∈ [c, r]` with `X_k = s`
matched before `c`. -/
lemma fvc_D_count (hA : AllM X) (c r : ℤ) (s : Sym) (hs : s.isBurger = false) :
    (window X c r).toWord.count s =
      ((Finset.Icc c r).filter (fun k => X k = s ∧ mOf X k < c)).card := by
  rw [Sheffield.window_toWord_eq_unmatched, List.count_append]
  have h2 : List.count s (List.map X (List.filter (fun k => (X k).isBurger &&
      decide ¬∃ l, c ≤ l ∧ l ≤ r ∧ Matched X k l) (segIdx c r))) = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
    have := (List.mem_filter.1 hk).2
    simp only [Bool.and_eq_true] at this
    rw [e, hs] at this; exact absurd this.1 (by simp)
  rw [h2, add_zero, List.count_eq_length_filter, List.filter_map, List.length_map,
    List.filter_filter, GMS.FK.filter_len]
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_Icc] at hk
  simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, hnb, hun⟩
    obtain ⟨m, hm⟩ := order_matched hA (fun b e => by rw [e] at hnb; simp [Sym.isBurger] at hnb)
    refine ⟨rfl, ?_⟩
    rw [mOf_eq hm]
    by_contra hmc
    exact hun ⟨m, by omega, by have := hm.1; omega, Or.inr hm⟩
  · rintro ⟨rfl, hmc⟩
    refine ⟨rfl, hs, ?_⟩
    rintro ⟨l, hl1, hl2, hl | hl⟩
    · obtain ⟨b, hb⟩ := burger_of_isMatch hl
      rw [hb] at hs; simp [Sym.isBurger] at hs
    · rw [mOf_eq hl] at hmc; omega

lemma fvc_D_count_orders (hA : AllM X) (c r : ℤ) (d : Demand) :
    (window X c r).orders.count d =
      ((Finset.Icc c r).filter (fun k => X k = d.toSym ∧ mOf X k < c)).card := by
  have hinj : Function.Injective Demand.toSym := by
    intro x y h; cases x <;> cases y <;> simp_all [Demand.toSym]
  have hb : d.toSym.isBurger = false := by cases d <;> rfl
  rw [← fvc_D_count hA c r _ hb, Reduced.toWord, List.count_append,
    List.count_map_of_injective _ _ hinj]
  have : List.count d.toSym (List.map Sym.burger (window X c r).burgers) = 0 := by
    rw [List.count_eq_zero]; intro hm
    obtain ⟨y, -, e⟩ := List.mem_map.1 hm
    cases d <;> simp [Demand.toSym] at e
  omega

lemma fvc_D_cO (hA : AllM X) (c r : ℤ) (b : Burger) :
    cO (window X c r) b =
      ((Finset.Icc c r).filter (fun k => X k = .order b ∧ mOf X k < c)).card :=
  fvc_D_count_orders hA c r (.ord b)

lemma fvc_D_cF (hA : AllM X) (c r : ℤ) :
    cF (window X c r) = ((Finset.Icc c r).filter (fun k => X k = .flex ∧ mOf X k < c)).card :=
  fvc_D_count_orders hA c r .flex

lemma fvc_D_card_split (P : ℤ → Prop) [DecidablePred P] {c r' r : ℤ} (h1 : c ≤ r' + 1) (h2 : r' ≤ r) :
    ((Finset.Icc c r).filter P).card =
      ((Finset.Icc c r').filter P).card + ((Finset.Icc (r' + 1) r).filter P).card := by
  have e : Finset.Icc c r = Finset.Icc c r' ∪ Finset.Icc (r' + 1) r := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [e, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun k h h' => by
    simp only [Finset.mem_Icc] at h h'; omega)

/-! ## Basic facts on the envelope -/

lemma fvc_D_flex_isFT (hA : AllM X) {v : ℤ} (hv : X v = .flex) : IsFT X v :=
  GMS.FK.isFT_of_flex hA hv

lemma fvc_D_order_match (hA : AllM X) {k : ℤ} {b : Burger} (hk : X k = .order b) :
    IsMatch X (mOf X k) k := by
  obtain ⟨m, hm⟩ := order_matched hA (k := k) (fun c e => by rw [hk] at e; simp at e)
  rw [mOf_eq hm]; exact hm

/-- An `F`-excursion ending strictly inside `(φ(o), o)` starts after `φ(o)`. -/
lemma fvc_D_inside_lt {o v : ℤ} (ho : IsFT X o) (hv : IsFT X v) (h1 : mOf X o < v)
    (_h2 : v < o) : mOf X o < mOf X v := by
  have := hv.lt
  rcases GMS.FK.ft_laminar ho hv with (h | h) | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · omega
  · omega
  · rcases eq_or_lt_of_le h3 with e | e
    · have := GMS.FK.ft_eq_of_mOf ho hv e; omega
    · exact e
  · omega

/-- An outward bubble is not strictly inside another `F`-excursion of the envelope. -/
lemma fvc_D_I_notin {o i v : ℤ} (hi : i ∈ GMS.FK.isetO X o) (hv : IsFT X v)
    (h1 : mOf X o < mOf X v) (h2 : v < o) : ¬ (mOf X v ≤ i ∧ i < v) := by
  rintro ⟨h3, h4⟩
  have hmax := GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1
  have hil := hmax.1.lt
  have hvl := hv.lt
  rcases GMS.FK.ft_laminar hmax.1 hv with (h | h) | ⟨h5, h6⟩ | ⟨h5, h6⟩
  · omega
  · omega
  · omega
  · rcases eq_or_lt_of_le h5 with e | e
    · have := GMS.FK.ft_eq_of_mOf hv hmax.1 e; omega
    · exact hmax.2.2.2 ⟨v, hv, h1, h2, e, h4⟩

/-- An order of `U` is not strictly inside an `F`-excursion of the envelope. -/
lemma fvc_D_U_notin (hA : AllM X) {o u v : ℤ} (ho : IsFT X o) (hu : u ∈ fvc_U X o)
    (hv : IsFT X v) (h1 : mOf X o < mOf X v) (_h2 : v < o) : ¬ (mOf X v ≤ u ∧ u < v) := by
  rintro ⟨h3, h4⟩
  simp only [fvc_U, Finset.mem_filter, Finset.mem_Ioo] at hu
  obtain ⟨⟨hu1, hu2⟩, hXu, hmu, hnot⟩ := hu
  obtain ⟨i', hmax, hi1, hi2⟩ := GMS.FK.exists_maxsub ho (k := u) (by omega) ⟨v, hv, h1, h3, h4⟩
  have hne : mOf X i' ≠ u := by
    intro e
    obtain ⟨b, hb⟩ := burger_of_isMatch hmax.1.match
    rw [e, hXu] at hb; simp at hb
  have hlow : GMS.FK.LowOuter X o i' := by
    refine ⟨u, lt_of_le_of_ne hi1 hne, hi2, fun b e => by rw [hXu] at e; simp at e, ?_⟩
    rw [(GMS.FK.mate_of_match (fvc_D_order_match hA hXu)).2]; exact hmu
  have hI := (GMS.FK.lowOuter_iff hA ho hmax).1 hlow
  exact hnot i' (Finset.mem_filter.2 ⟨GMS.FK.mem_maxSetO.2 hmax, hI⟩)
    ⟨lt_of_le_of_ne hi1 hne, hi2⟩

/-! ## Eq. `(outer-positive-sum)` -/

/-- The outer orders of `o`, as a finite set. -/
def fvc_D_Of (X : Seq) (o : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X o) o).filter (fun k => (∃ m, IsMatch X m k) ∧ mOf X k < mOf X o)

/-- The orders of the bubble `i` matched before `φ(o)`, as a finite set. -/
def fvc_D_Ki (X : Seq) (o i : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X i) i).filter (fun k => (∃ m, IsMatch X m k) ∧ mOf X k < mOf X i ∧
    mOf X k < mOf X o)

lemma fvc_D_Of_card (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    (window X (mOf X o) o).orders.length = (fvc_D_Of X o).card := by
  rw [GMS.FK.orders_len_eq_outer hA ho, ← Set.ncard_coe_finset]
  congr 1; ext k
  simp [fvc_D_Of, outerOrders, and_assoc]

lemma fvc_D_kk_eq (X : Seq) (o i : ℤ) : fvc_kk X o i = (fvc_D_Ki X o i).card := by
  rw [fvc_kk, ← Set.ncard_coe_finset]
  congr 2; ext k
  simp [fvc_D_Ki, outerOrders, and_assoc]

lemma fvc_D_Of_decomp (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    fvc_D_Of X o = fvc_U X o ∪ (GMS.FK.isetO X o).biUnion (fvc_D_Ki X o) := by
  obtain ⟨B, hB⟩ := burger_of_isMatch ho.match
  have hfd : fdir X o = B := btype_eq hB
  ext k
  simp only [fvc_D_Of, fvc_D_Ki, fvc_U, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, ⟨m, hm⟩, hkm⟩
    by_cases hin : ∃ i ∈ GMS.FK.isetO X o, mOf X i < k ∧ k < i
    · obtain ⟨i, hi, hk3, hk4⟩ := hin
      have hmax := GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1
      right
      refine ⟨i, hi, ⟨hk3, hk4⟩, ⟨m, hm⟩, by have := hmax.2.1; omega, hkm⟩
    · left
      push Not at hin
      have hm' : mOf X k = m := mOf_eq hm
      have hXk := GMS.FK.outer_type ho hB hk1 hk2 hm (by omega)
      refine ⟨⟨hk1, hk2⟩, by rw [hfd]; exact hXk, hkm, fun i hi h => ?_⟩
      have := hin i hi h.1; omega
  · rintro (⟨⟨hk1, hk2⟩, hXk, hkm, -⟩ | ⟨i, hi, ⟨hk1, hk2⟩, hmk, -, hkm⟩)
    · exact ⟨⟨hk1, hk2⟩, ⟨_, fvc_D_order_match hA hXk⟩, hkm⟩
    · have hmax := GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1
      have := hmax.2.1; have := hmax.2.2.1
      exact ⟨⟨by omega, by omega⟩, hmk, hkm⟩

/-- **Eq. `(outer-positive-sum)`**: `|X(φ(o),o)| = #U + Σ_{i∈I} k_i`. -/
theorem fvc_D_len_decomp (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    ((window X (mOf X o) o).orders.length : ℤ) =
      (fvc_U X o).card + ∑ i ∈ GMS.FK.isetO X o, fvc_kk X o i := by
  rw [fvc_D_Of_card hA ho, fvc_D_Of_decomp hA ho, Finset.card_union_of_disjoint,
    Finset.card_biUnion]
  · push_cast
    rw [Finset.sum_congr rfl fun i _ => fvc_D_kk_eq X o i]
  · intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hk'
    simp only [fvc_D_Ki, Finset.mem_filter, Finset.mem_Ioo] at hk hk'
    rcases GMS.LP.maxD_disjoint (GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1)
      (GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi').1) hne with h | h <;> omega
  · rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.1 hk'
    simp only [fvc_D_Ki, fvc_U, Finset.mem_filter, Finset.mem_Ioo] at hk hki
    exact hk.2.2.2 i hi hki.1

theorem fvc_outer_split (hG : fvc_Good X) {o : ℤ} (ho : fvc_rootOK X o) :
    fvc_outerLen X o = 1 + fvc_leftLen X o + fvc_rightLen X o := by
  have hA := hG.1
  have hd := fvc_D_len_decomp hA ho.1
  have hI : (GMS.FK.isetO X o).filter (fun i => 0 < mOf X i) =
      (GMS.FK.isetO X o).filter (fun i => ¬ i ≤ 0) := by
    apply Finset.filter_congr
    intro i hi
    have hmax := GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1
    have := hmax.1.lt
    have := ho.2.2.2 i hi
    constructor
    · intro h; omega
    · intro h; by_contra h'; exact this ⟨by omega, by omega⟩
  have hU : (fvc_U X o).filter (fun u => 0 < u) = (fvc_U X o).filter (fun u => ¬ u ≤ 0) :=
    Finset.filter_congr fun u _ => by constructor <;> intro h <;> omega
  have e1 := Finset.sum_filter_add_sum_filter_not (GMS.FK.isetO X o) (fun i => i ≤ 0)
    (fun i => fvc_Xi X i + 1 - fvc_kk X o i)
  have e2 := Finset.card_filter_add_card_filter_not (s := fvc_U X o) (fun u => u ≤ 0)
  unfold fvc_outerLen fvc_leftLen fvc_rightLen
  rw [hI, hU]
  have e3 : ∑ i ∈ GMS.FK.isetO X o, (fvc_Xi X i + 1 - fvc_kk X o i) =
      ∑ i ∈ GMS.FK.isetO X o, (fvc_Xi X i + 1) - ∑ i ∈ GMS.FK.isetO X o, fvc_kk X o i :=
    Finset.sum_sub_distrib _ _
  have e2' : (((fvc_U X o).filter (fun u => u ≤ 0)).card : ℤ) +
      ((fvc_U X o).filter (fun u => ¬ u ≤ 0)).card = (fvc_U X o).card := by exact_mod_cast e2
  linarith

/-! ## Backward atoms anchored at `E` (reading `X_{E-1}, X_{E-2}, …`) -/

lemma fvc_D_iter (E : ℤ) (m : ℕ) :
    fvd_A_shift^[m] (shiftBy E X) = shiftBy (E - fvd_A_time m (shiftBy E X)) X := by
  rw [fvd_A_iterate, fvd_A_shiftBy_shiftBy]; congr 1; ring

lemma fvc_D_time_add (m k : ℕ) (W : Seq) :
    fvd_A_time (m + k) W = fvd_A_time m W + fvd_A_time k (fvd_A_shift^[m] W) := by
  induction m generalizing W with
  | zero => simp [fvd_A_time]
  | succ m ih =>
    rw [show m + 1 + k = (m + k) + 1 by ring, fvd_A_time, fvd_A_time, ih,
      Function.iterate_succ_apply]; ring

lemma fvc_D_atoms_shift (m k : ℕ) (W : Seq) :
    fvd_A_atoms (fvd_A_shift^[m] W) k = fvd_A_atoms W (m + k) := by
  unfold fvd_A_atoms; rw [← Function.iterate_add_apply, add_comm]

lemma fvc_D_Swalk_shift (m k : ℕ) (W : Seq) (t : Bool) :
    fvd_Swalk (fvd_A_atoms (fvd_A_shift^[m] W)) t k =
      fvd_Swalk (fvd_A_atoms W) t (m + k) - fvd_Swalk (fvd_A_atoms W) t m := by
  induction k with
  | zero => simp [fvd_A_Swalk_zero]
  | succ k ih =>
    rw [fvd_A_Swalk_succ, ih, show m + (k + 1) = (m + k) + 1 by ring,
      fvd_A_Swalk_succ (fvd_A_atoms W), fvc_D_atoms_shift]; ring

lemma fvc_D_M_shift (f : ℕ → ℤ) (m K : ℕ) :
    fvd_A_M (fun k => f (m + k) - f m) K = fvc_sufMin f (m + K) m - f m := by
  obtain ⟨h1, r, hr1, hr2, hr⟩ := fvc_sufMin_spec f (n := m + K) (j := m) (by omega)
  apply le_antisymm
  · rw [← hr]
    have := fvd_A_M_le (fun k => f (m + k) - f m) (i := r - m) (n := K) (by omega)
    rw [show m + (r - m) = r by omega] at this; linarith
  · obtain ⟨i, hi, he⟩ := fvd_A_M_exists (fun k => f (m + k) - f m) K
    rw [← he]
    have := h1 (m + i) (by omega) (by omega); linarith

lemma fvc_D_pt (E : ℤ) (m : ℕ) (k : ℤ) :
    fvd_A_shift^[m] (shiftBy E X) k = X (k + (E - fvd_A_time m (shiftBy E X))) := by
  rw [fvc_D_iter]; rfl

lemma fvc_D_win (E : ℤ) (m : ℕ) (a b : ℤ) :
    window (fvd_A_shift^[m] (shiftBy E X)) a b =
      window X (a + (E - fvd_A_time m (shiftBy E X))) (b + (E - fvd_A_time m (shiftBy E X))) := by
  rw [fvc_D_iter, Sheffield.Proved.VC.window_shiftBy]

lemma fvc_D_match (E : ℤ) (m : ℕ) (a b : ℤ) (h : IsMatch (fvd_A_shift^[m] (shiftBy E X)) a b) :
    IsMatch X (a + (E - fvd_A_time m (shiftBy E X))) (b + (E - fvd_A_time m (shiftBy E X))) := by
  rw [fvc_D_iter, Sheffield.Proved.VC.isMatch_shiftBy] at h; exact h

/-- The geometry of atom `m`: it occupies `[E - t_{m+1}, E - 1 - t_m]`. -/
lemma fvc_D_geom {E : ℤ} (hOK : ∀ n, fvd_A_OKn n (shiftBy E X)) (m : ℕ) :
    (X (E - 1 - fvd_A_time m (shiftBy E X)) ≠ .flex →
        fvd_A_time (m + 1) (shiftBy E X) = fvd_A_time m (shiftBy E X) + 1) ∧
    (X (E - 1 - fvd_A_time m (shiftBy E X)) = .flex →
        IsMatch X (E - fvd_A_time (m + 1) (shiftBy E X))
          (E - 1 - fvd_A_time m (shiftBy E X))) := by
  have hOKm : fvd_A_OK (fvd_A_shift^[m] (shiftBy E X)) :=
    (fvd_A_OKn_iff (m + 1) _).1 (hOK _) m (by omega)
  have hts := fvd_A_time_succ' m (shiftBy E X)
  have hW1 : fvd_A_shift^[m] (shiftBy E X) (-1) = X (E - 1 - fvd_A_time m (shiftBy E X)) := by
    rw [fvc_D_pt]; congr 1; ring
  constructor
  · intro hne
    rw [hts, fvd_A_len_of_ne (by rw [hW1]; exact hne)]
  · intro hF
    have hM := fvc_D_match E m _ _ (fvd_A_match_len (by rw [hW1]; exact hF) hOKm)
    convert hM using 2
    · rw [hts]; push_cast; ring
    · ring

lemma fvc_D_val_order {E : ℤ} (m : ℕ) {b : Burger}
    (hb : X (E - 1 - fvd_A_time m (shiftBy E X)) = .order b) :
    fvd_A_atoms (shiftBy E X) m = (fvd_A_bool b, 1) := by
  unfold fvd_A_atoms fvd_A_val
  exact fvd_A_valAt_order (by rw [fvc_D_pt, ← hb]; congr 1; ring)

lemma fvc_D_val_flex {E : ℤ} (m : ℕ)
    (hF : X (E - 1 - fvd_A_time m (shiftBy E X)) = .flex) {b : Burger}
    (hb : X (E - fvd_A_time (m + 1) (shiftBy E X)) = .burger b) :
    fvd_A_atoms (shiftBy E X) m = (fvd_A_bool b.swap,
      ((window X (E - fvd_A_time (m + 1) (shiftBy E X))
        (E - 1 - fvd_A_time m (shiftBy E X))).length : ℤ)) := by
  have hts := fvd_A_time_succ' m (shiftBy E X)
  unfold fvd_A_atoms fvd_A_val
  rw [fvd_A_valAt_flex (by rw [fvc_D_pt, ← hF]; congr 1; ring)
    (by rw [fvc_D_pt, ← hb, hts]; congr 1; push_cast; ring), fvc_D_win]
  congr 4
  · rw [hts]; push_cast; ring
  · ring

/-- The backward parse from `E - 1` stops exactly at `c` when no `F` in `[c, E-1]` is matched
before `c`. -/
lemma fvc_D_parse {E : ℤ} (hOK : ∀ n, fvd_A_OKn n (shiftBy E X)) {c : ℤ} (hc : c ≤ E)
    (hF : ∀ v, c ≤ v → v ≤ E - 1 → X v = .flex → c ≤ mOf X v) :
    ∃ n, (fvd_A_time n (shiftBy E X) : ℤ) = E - c := by
  obtain ⟨n, h1, h2⟩ := fvd_A_index (shiftBy E X) (E - c).toNat
  refine ⟨n, ?_⟩
  by_contra hne
  obtain ⟨g1, g2⟩ := fvc_D_geom hOK n
  by_cases hX : X (E - 1 - fvd_A_time n (shiftBy E X)) = .flex
  · have hM := g2 hX
    have := hF _ (by omega) (by omega) hX
    rw [mOf_eq hM] at this; omega
  · have := g1 hX; omega

/-- A letter not strictly inside an `F`-excursion of `[c, E-1]` is the right end of an atom. -/
lemma fvc_D_locate {E : ℤ} (hOK : ∀ n, fvd_A_OKn n (shiftBy E X)) {c : ℤ} {n : ℕ}
    (hn : (fvd_A_time n (shiftBy E X) : ℤ) = E - c) {p : ℤ} (hp1 : c ≤ p) (hp2 : p ≤ E - 1)
    (hin : ∀ v, p < v → v ≤ E - 1 → X v = .flex → p < mOf X v) :
    ∃ m < n, (fvd_A_time m (shiftBy E X) : ℤ) = E - 1 - p := by
  obtain ⟨m, h1, h2⟩ := fvd_A_index (shiftBy E X) (E - 1 - p).toNat
  have hmn : m < n := by
    by_contra h; have := fvd_A_time_mono (shiftBy E X) (not_lt.1 h); omega
  refine ⟨m, hmn, ?_⟩
  by_contra hne
  obtain ⟨g1, g2⟩ := fvc_D_geom hOK m
  by_cases hX : X (E - 1 - fvd_A_time m (shiftBy E X)) = .flex
  · have hM := g2 hX
    have := hin _ (by omega) (by omega) hX
    rw [mOf_eq hM] at this; omega
  · have := g1 hX; omega

/-- Orders of colour `b` of `X(c, E - 1 - t_m)`: `S_n - min_{m ≤ r ≤ n} S_r`. -/
lemma fvc_D_cO_bdry (hOKs : ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X)) {E c : ℤ} {n m : ℕ}
    (hn : (fvd_A_time n (shiftBy E X) : ℤ) = E - c) (hm : m ≤ n) (b : Burger) :
    (cO (window X c (E - 1 - fvd_A_time m (shiftBy E X))) b : ℤ) =
      fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b) n -
        fvc_sufMin (fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b)) n m := by
  have hOKm : ∀ k, fvd_A_OKn k (fvd_A_shift^[m] (shiftBy E X)) := by
    rw [fvc_D_iter]; exact hOKs _
  obtain ⟨-, hc⟩ := fvd_A_core _ hOKm (n - m)
  obtain ⟨-, hO⟩ := hc b
  have ht := fvc_D_time_add m (n - m) (shiftBy E X)
  rw [show m + (n - m) = n by omega] at ht
  have hwin : fvd_A_W (fvd_A_shift^[m] (shiftBy E X)) (n - m) =
      window X c (E - 1 - fvd_A_time m (shiftBy E X)) := by
    unfold fvd_A_W
    rw [fvc_D_win]
    congr 1 <;> push_cast [ht] at hn ⊢ <;> omega
  have hS : fvd_Swalk (fvd_A_atoms (fvd_A_shift^[m] (shiftBy E X))) (fvd_A_bool b) =
      fun k => fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b) (m + k) -
        fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b) m :=
    funext fun k => fvc_D_Swalk_shift m k _ _
  rw [hwin, hS, fvc_D_M_shift, show m + (n - m) = n by omega] at hO
  simp only at hO
  rw [show m + (n - m) = n by omega] at hO
  rw [hO]; ring

/-- The left end of the atom with right end `e`. -/
def fvc_D_lend (X : Seq) (e : ℤ) : ℤ := if X e = .flex then mOf X e else e

/-- **The atom with right end `e`.** Its index `m`, its left end, and its surviving amount
`max(0, k_{m+1})` (the number of its `b`-orders matched before `c`). -/
theorem fvc_D_atom (hA : AllM X) (hOKs : ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X))
    {E c : ℤ} {n : ℕ} (hn : (fvd_A_time n (shiftBy E X) : ℤ) = E - c) {e : ℤ}
    (hl : c ≤ fvc_D_lend X e) (he : e ≤ E - 1)
    (hin : ∀ v, e < v → v ≤ E - 1 → X v = .flex → e < mOf X v) (b : Burger) :
    ∃ m < n, (fvd_A_time m (shiftBy E X) : ℤ) = E - 1 - e ∧
      (fvd_A_time (m + 1) (shiftBy E X) : ℤ) = E - fvc_D_lend X e ∧
      max 0 (fvc_k (fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b)) n (m + 1)) =
        (((Finset.Icc (fvc_D_lend X e) e).filter
          (fun k => X k = .order b ∧ mOf X k < c)).card : ℤ) := by
  have hle : fvc_D_lend X e ≤ e := by
    unfold fvc_D_lend; split_ifs with h
    · exact (fvc_D_flex_isFT hA h).lt.le
    · exact le_rfl
  obtain ⟨m, hmn, hm⟩ := fvc_D_locate (hOKs E) hn (by omega) he hin
  have he' : E - 1 - (fvd_A_time m (shiftBy E X) : ℤ) = e := by omega
  obtain ⟨g1, g2⟩ := fvc_D_geom (hOKs E) m
  rw [he'] at g1 g2
  have hm1 : (fvd_A_time (m + 1) (shiftBy E X) : ℤ) = E - fvc_D_lend X e := by
    unfold fvc_D_lend
    split_ifs with h
    · rw [mOf_eq (g2 h)]; ring
    · have := g1 h; omega
  refine ⟨m, hmn, hm, hm1, ?_⟩
  have c1 := fvc_D_cO_bdry hOKs hn hmn.le b
  have c2 := fvc_D_cO_bdry hOKs hn (show m + 1 ≤ n by omega) b
  rw [he'] at c1
  rw [show E - 1 - (fvd_A_time (m + 1) (shiftBy E X) : ℤ) = fvc_D_lend X e - 1 by omega] at c2
  rw [fvc_D_cO hA, fvc_D_card_split _ (show c ≤ fvc_D_lend X e - 1 + 1 by omega)
    (show fvc_D_lend X e - 1 ≤ e by omega), ← fvc_D_cO hA,
    show fvc_D_lend X e - 1 + 1 = fvc_D_lend X e by ring] at c1
  have hp := fvc_sufMin_pred (fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b))
    (n := n) (j := m + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hp
  unfold fvc_k
  simp only [Nat.add_sub_cancel]
  push_cast at c1 c2 ⊢
  rw [hp] at c1
  set A := fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b) m
  set B := fvc_sufMin (fvd_Swalk (fvd_A_atoms (shiftBy E X)) (fvd_A_bool b)) n (m + 1)
  rcases le_total A B with h | h
  · rw [min_eq_left h] at c1; rw [max_eq_right (by omega)]; omega
  · rw [min_eq_right h] at c1; rw [max_eq_left (by omega)]; omega

end FV
