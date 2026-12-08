import FV.OuterDefs

/-!
# FV Prop. 24 (`prop:outer-liminf`, l.2601-2650): the deterministic part

Source: `source/finite_volume_proof_reviewed.tex`, l.1828-1885 (eq. `outer-positive-sum`) and
the proof of Prop. 24.

* `fvo_word` (coordinatewise LIFO): for an `F`-time `o`, an outward maximal child
  `i ∈ I(o) = GMS.FK.isetO X o`, and `φ(o) ≤ r ≤ φ(i) - 1`,
  `d_{b'}(φ(i) - 1) - d_{b'}(r) ≤ Ξ_i - k_i`, where `b' = (fdir X o).swap` and
  `d_{b'} = GMS.XA.dB X b'`. The error constant of the paper is `0` with this convention.
  Proof: the rightmost reduced order `q` of the child is matched at `p = φ_*(i) < φ(o)`;
  every `b'`-burger `β ∈ (r, φ(i))` not matched inside `(r, φ(i))` is therefore matched in
  `(φ(i), q)`, i.e. to a reduced order of the child matched at `β ≥ φ(o)`.
  (Only the inequality `≥` of the paper's identity is needed and proved.)
* `fvo_term_le`: `Ξ_i + 1 - k_i ≤ B = fvc_outerLen X o`, from `|X(φ(o),o)| = #U + Σ k_i`
  (`fvo_D_len_decomp`, a copy of `fvc_D_len_decomp` of `FV/OuterWordDet1.lean`) and
  `k_j ≤ Ξ_j`.
* `fvo_liminf_det`: the analytic conclusion `liminf n^{-1/2} B_n ≥ (V(v) - V(s))/2 > 0`.

The target statement is proved as given; the only change is that `XA.crd` is written
`GMS.XA.crd` (with the opens of `FV/OuterDefs.lean`, `XA.crd` does not resolve). The
hypothesis `a < v` is not needed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical

noncomputable section

namespace FV

variable {X : Seq}

/-! ## Unmatched burgers of a window -/

lemma fvo_cB_eq (c d : ℤ) (b : Burger) :
    cB (window X c d) b = ((Finset.Icc c d).filter
      (fun k => X k = .burger b ∧ ¬ ∃ l, c ≤ l ∧ l ≤ d ∧ Matched X k l)).card := by
  have e1 : cB (window X c d) b = (window X c d).toWord.count (.burger b) := by
    rw [Reduced.toWord, List.count_append, cB]
    have : List.count (Sym.burger b) (List.map Demand.toSym (window X c d).orders) = 0 := by
      rw [List.count_eq_zero]; intro hm
      obtain ⟨y, -, e⟩ := List.mem_map.1 hm
      cases y <;> simp [Demand.toSym] at e
    rw [this, zero_add, List.count_map_of_injective _ _ (fun x y h => by cases h; rfl)]
  rw [e1, Sheffield.window_toWord_eq_unmatched, List.count_append]
  have h1 : List.count (Sym.burger b) (List.map X (List.filter (fun k => !(X k).isBurger &&
      decide ¬∃ l, c ≤ l ∧ l ≤ d ∧ Matched X k l) (segIdx c d))) = 0 := by
    rw [List.count_eq_zero]; intro hm
    obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
    have := (List.mem_filter.1 hk).2
    simp only [Bool.and_eq_true] at this
    rw [e] at this; simp [Sym.isBurger] at this
  rw [h1, zero_add, List.count_eq_length_filter, List.filter_map, List.length_map,
    List.filter_filter, GMS.FK.filter_len]
  congr 1
  apply Finset.filter_congr
  intro k _
  simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by rw [h]; rfl, h'⟩

/-! ## `Ξ_i` and `k_i` as cardinalities -/

/-- The outer orders of the bubble `i`, as a finite set. -/
def fvo_O (X : Seq) (i : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X i) i).filter (fun k => (∃ m, IsMatch X m k) ∧ mOf X k < mOf X i)

lemma fvo_Xi_eq (hA : AllM X) {i : ℤ} (hi : IsFT X i) : fvc_Xi X i = (fvo_O X i).card := by
  unfold fvc_Xi
  rw [GMS.FK.orders_len_eq_outer hA hi, ← Set.ncard_coe_finset]
  congr 2; ext k
  simp [fvo_O, outerOrders, and_assoc]

lemma fvo_kk_eq (X : Seq) (o i : ℤ) :
    fvc_kk X o i = ((fvo_O X i).filter (fun k => mOf X k < mOf X o)).card := by
  rw [fvc_kk, ← Set.ncard_coe_finset]
  congr 2; ext k
  simp [fvo_O, outerOrders, and_assoc]

lemma fvo_kk_le (hA : AllM X) {o i : ℤ} (hi : IsFT X i) : fvc_kk X o i ≤ fvc_Xi X i := by
  rw [fvo_kk_eq, fvo_Xi_eq hA hi]
  exact_mod_cast Finset.card_filter_le _ _

/-! ## The word estimate (coordinatewise LIFO) -/

/-- **Word estimate.** For an outward maximal child `i ∈ I(o)` and `φ(o) ≤ r ≤ φ(i) - 1`, the
increase of the walk `d_{b'}` (`b'` the type opposite to the burger at `φ(o)`) over
`(r, φ(i) - 1]` is at most `Ξ_i - k_i`. -/
theorem fvo_word (hY : ∀ k, Y X k ≠ .flex) (hA : AllM X) {o i r : ℤ} (_ho : IsFT X o)
    (hi : i ∈ GMS.FK.isetO X o) (hr1 : mOf X o ≤ r) (hr2 : r ≤ mOf X i - 1) :
    dB X (fdir X o).swap (mOf X i - 1) - dB X (fdir X o).swap r ≤
      fvc_Xi X i - fvc_kk X o i := by
  have hmax := GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1
  have hII : InI X o i := (Finset.mem_filter.1 hi).2
  have hfi := hmax.1
  obtain ⟨b', hb'⟩ := burger_of_isMatch hfi.match
  have hbo : fdir X o = b' := by rw [← hII.1]; exact btype_eq hb'
  rw [hbo]
  have hne : (outerOrders X i).Nonempty := by
    by_contra h
    have := hII.2
    simp [phiStar, h] at this
    have := hmax.2.1; omega
  have hbdd : BddAbove (outerOrders X i) := ⟨i, fun k hk => hk.2.1.le⟩
  have hq : sSup (outerOrders X i) ∈ outerOrders X i := Int.csSup_mem hne hbdd
  have hq' : mOf X (sSup (outerOrders X i)) < mOf X o := by
    have := hII.2; simpa [phiStar, hne] using this
  set q := sSup (outerOrders X i)
  obtain ⟨hq1, hq2, ⟨p, hp⟩, hpq⟩ := hq
  rw [mOf_eq hp] at hq' hpq
  have hXq := GMS.FK.outer_type hfi hb' hq1 hq2 hp hpq
  have hXp := GMS.FK.burger_of_order hp hXq
  -- coordinatewise LIFO
  have lifo : ∀ β, p < β → β < q → X β = .burger b'.swap → ∃ l, IsMatch X β l ∧ l < q := by
    intro β h1 h2 hβ
    have hp0 := hp
    obtain ⟨-, c, hc, hcn, -⟩ := hp0
    rw [hXp] at hc; cases hc
    by_contra hno
    push Not at hno
    apply hcn
    have hmem : Sym.burger b'.swap ∈ (window X p q).toWord := by
      refine mem_window.2 ⟨β, h1.le, h2.le, hβ, ?_⟩
      rintro ⟨l, -, hl2, hl⟩
      have hm := matched_burger hβ hl
      rcases eq_or_lt_of_le hl2 with e | hlt
      · rw [e] at hm
        have := Sheffield.Proved.AM.isMatch_inj X hm hp
        omega
      · exact absurd (hno l hm) (not_le.2 hlt)
    simp only [Reduced.toWord, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨d, -, e⟩ | ⟨y, hy, e⟩
    · cases d <;> simp [Demand.toSym] at e
    · cases e; exact hy
  -- counting
  have hdB := dB_diff_le hY b'.swap (a := r + 1) (c := mOf X i - 1) (by omega)
  rw [show r + 1 - 1 = r by ring, fvo_cB_eq] at hdB
  rw [fvo_Xi_eq hA hfi, fvo_kk_eq]
  have hsplit := Finset.card_filter_add_card_filter_not (s := fvo_O X i)
    (fun k => mOf X k < mOf X o)
  have hST : ((Finset.Icc (r + 1) (mOf X i - 1)).filter (fun k => X k = .burger b'.swap ∧
      ¬ ∃ l, r + 1 ≤ l ∧ l ≤ mOf X i - 1 ∧ Matched X k l)).card ≤
      ((fvo_O X i).filter (fun k => ¬ mOf X k < mOf X o)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le
      (f := mOf X) (s := (fvo_O X i).filter (fun k => ¬ mOf X k < mOf X o)))
    intro β hβ
    simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
    obtain ⟨⟨h1, h2⟩, hXβ, hun⟩ := hβ
    obtain ⟨l, hl, hlq⟩ := lifo β (by omega) (by omega) hXβ
    have hβl := hl.1
    have hl1 : mOf X i - 1 < l := by
      by_contra h; exact hun ⟨l, by omega, by omega, Or.inl hl⟩
    have hl2 : l ≠ mOf X i := fun e => not_burger_of_isMatch hl b' (e ▸ hb')
    refine Finset.mem_image.2 ⟨l, ?_, mOf_eq hl⟩
    simp only [Finset.mem_filter, fvo_O, Finset.mem_Ioo]
    rw [mOf_eq hl]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨β, hl⟩, by omega⟩, by omega⟩
  have : (((fvo_O X i).filter (fun k => mOf X k < mOf X o)).card : ℤ) +
      ((fvo_O X i).filter (fun k => ¬ mOf X k < mOf X o)).card = (fvo_O X i).card := by
    exact_mod_cast hsplit
  have : (((Finset.Icc (r + 1) (mOf X i - 1)).filter (fun k => X k = .burger b'.swap ∧
      ¬ ∃ l, r + 1 ≤ l ∧ l ≤ mOf X i - 1 ∧ Matched X k l)).card : ℤ) ≤
      ((fvo_O X i).filter (fun k => ¬ mOf X k < mOf X o)).card := by exact_mod_cast hST
  linarith

/-! ## Eq. `(outer-positive-sum)` (copied from `FV/OuterWordDet1.lean`) -/

lemma fvo_D_order_match (hA : AllM X) {k : ℤ} {b : Burger} (hk : X k = .order b) :
    IsMatch X (mOf X k) k := by
  obtain ⟨m, hm⟩ := order_matched hA (k := k) (fun c e => by rw [hk] at e; simp at e)
  rw [mOf_eq hm]; exact hm

/-- The outer orders of `o`, as a finite set. -/
def fvo_D_Of (X : Seq) (o : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X o) o).filter (fun k => (∃ m, IsMatch X m k) ∧ mOf X k < mOf X o)

/-- The orders of the bubble `i` matched before `φ(o)`, as a finite set. -/
def fvo_D_Ki (X : Seq) (o i : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X i) i).filter (fun k => (∃ m, IsMatch X m k) ∧ mOf X k < mOf X i ∧
    mOf X k < mOf X o)

lemma fvo_D_Of_card (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    (window X (mOf X o) o).orders.length = (fvo_D_Of X o).card := by
  rw [GMS.FK.orders_len_eq_outer hA ho, ← Set.ncard_coe_finset]
  congr 1; ext k
  simp [fvo_D_Of, outerOrders, and_assoc]

lemma fvo_D_kk_eq (X : Seq) (o i : ℤ) : fvc_kk X o i = (fvo_D_Ki X o i).card := by
  rw [fvc_kk, ← Set.ncard_coe_finset]
  congr 2; ext k
  simp [fvo_D_Ki, outerOrders, and_assoc]

lemma fvo_D_Of_decomp (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    fvo_D_Of X o = fvc_U X o ∪ (GMS.FK.isetO X o).biUnion (fvo_D_Ki X o) := by
  obtain ⟨B, hB⟩ := burger_of_isMatch ho.match
  have hfd : fdir X o = B := btype_eq hB
  ext k
  simp only [fvo_D_Of, fvo_D_Ki, fvc_U, Finset.mem_union, Finset.mem_biUnion,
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
    · exact ⟨⟨hk1, hk2⟩, ⟨_, fvo_D_order_match hA hXk⟩, hkm⟩
    · have hmax := GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1
      have := hmax.2.1; have := hmax.2.2.1
      exact ⟨⟨by omega, by omega⟩, hmk, hkm⟩

/-- **Eq. `(outer-positive-sum)`**: `|X(φ(o),o)| = #U + Σ_{i∈I} k_i`. -/
theorem fvo_D_len_decomp (hA : AllM X) {o : ℤ} (ho : IsFT X o) :
    ((window X (mOf X o) o).orders.length : ℤ) =
      (fvc_U X o).card + ∑ i ∈ GMS.FK.isetO X o, fvc_kk X o i := by
  rw [fvo_D_Of_card hA ho, fvo_D_Of_decomp hA ho, Finset.card_union_of_disjoint,
    Finset.card_biUnion]
  · push_cast
    rw [Finset.sum_congr rfl fun i _ => fvo_D_kk_eq X o i]
  · intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hk'
    simp only [fvo_D_Ki, Finset.mem_filter, Finset.mem_Ioo] at hk hk'
    rcases GMS.LP.maxD_disjoint (GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi).1)
      (GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hi').1) hne with h | h <;> omega
  · rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.1 hk'
    simp only [fvo_D_Ki, fvc_U, Finset.mem_filter, Finset.mem_Ioo] at hk hki
    exact hk.2.2.2 i hi hki.1

/-- `B ≥ Ξ_i + 1 - k_i` for every `i ∈ I(o)` (all terms of `(outer-positive-sum)` are
nonnegative). -/
theorem fvo_term_le (hA : AllM X) {o i : ℤ} (ho : IsFT X o) (hi : i ∈ GMS.FK.isetO X o) :
    fvc_Xi X i + 1 - fvc_kk X o i ≤ fvc_outerLen X o := by
  have hd := fvo_D_len_decomp hA ho
  have hnn : ∀ j ∈ GMS.FK.isetO X o, (0 : ℤ) ≤ fvc_Xi X j + 1 - fvc_kk X o j := by
    intro j hj
    have := fvo_kk_le hA (o := o) (GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hj).1).1
    omega
  have hs := Finset.single_le_sum hnn hi
  have e3 : ∑ j ∈ GMS.FK.isetO X o, (fvc_Xi X j + 1 - fvc_kk X o j) =
      ∑ j ∈ GMS.FK.isetO X o, (fvc_Xi X j + 1) - ∑ j ∈ GMS.FK.isetO X o, fvc_kk X o j :=
    Finset.sum_sub_distrib _ _
  have hU : (0 : ℤ) ≤ (fvc_U X o).card := Int.natCast_nonneg _
  unfold fvc_outerLen
  rw [hd]
  linarith

/-! ## The limit -/

lemma fvo_floor_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => ((⌊(n : ℝ) * s⌋ : ℤ) : ℝ) / n) atTop (𝓝 s) := by
  have h0 : Tendsto (fun n : ℕ => s - 1 / (n : ℝ)) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn0, sub_mul, one_div, inv_mul_cancel₀ hn0.ne', mul_comm]
    linarith [Int.sub_one_lt_floor ((n : ℝ) * s)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn0, mul_comm]
    exact Int.floor_le _

lemma fvo_crd_cont (b : Burger) : Continuous (crd b) := by
  cases b <;> first | exact continuous_fst | exact continuous_snd

theorem fvo_liminf_det {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {Xs : ℕ → Seq}
    (hA : ∀ n, AllM (Xs n)) (hY : ∀ n k, Y (Xs n) k ≠ .flex)
    (hconv : TendstoLocallyUniformly (fun n => Zfull n (Xs n)) Z atTop)
    (b : Sheffield.Burger) {a v : ℝ} (hav : a < v) {o i : ℕ → ℤ}
    (ho : ∀ᶠ n in atTop, IsFT (Xs n) (o n) ∧ fdir (Xs n) (o n) = b)
    (hi : ∀ᶠ n in atTop, i n ∈ GMS.FK.isetO (Xs n) (o n))
    (hma : Tendsto (fun n => (mOf (Xs n) (o n) : ℝ) / n) atTop (𝓝 a))
    (hmv : Tendsto (fun n => (mOf (Xs n) (i n) : ℝ) / n) atTop (𝓝 v))
    (harc : ∃ s ∈ Icc a v, GMS.XA.crd b.swap (Z s) < GMS.XA.crd b.swap (Z v)) :
    ∃ c > 0, ∀ᶠ n in atTop, c ≤ (fvc_outerLen (Xs n) (o n) : ℝ) / √(n : ℝ) := by
  have _ := hav
  obtain ⟨s, ⟨has, hsv⟩, hlt⟩ := harc
  set δ := crd b.swap (Z v) - crd b.swap (Z s) with hδ
  refine ⟨δ / 2, by linarith, ?_⟩
  set r : ℕ → ℤ := fun n => max (mOf (Xs n) (o n)) (min ⌊(n : ℝ) * s⌋ (mOf (Xs n) (i n) - 1))
    with hr
  have hmv' : Tendsto (fun n : ℕ => (((mOf (Xs n) (i n) - 1 : ℤ)) : ℝ) / n) atTop (𝓝 v) := by
    have := hmv.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    push_cast; ring
  have hrt : Tendsto (fun n : ℕ => ((r n : ℤ) : ℝ) / n) atTop (𝓝 s) := by
    have h := hma.max ((fvo_floor_tendsto s).min hmv')
    rw [min_eq_left hsv, max_eq_right has] at h
    refine h.congr fun n => ?_
    simp only [hr, Int.cast_max, Int.cast_min]
    rw [min_div_div_right (Nat.cast_nonneg n), max_div_div_right (Nat.cast_nonneg n)]
  have hcv := ((fvo_crd_cont b.swap).tendsto _).comp (hconv.tendsto_comp hZ.continuousAt hmv')
  have hcs := ((fvo_crd_cont b.swap).tendsto _).comp (hconv.tendsto_comp hZ.continuousAt hrt)
  have hgap := (hcv.sub hcs).eventually (lt_mem_nhds (show δ / 2 < δ by linarith))
  filter_upwards [ho, hi, hgap, eventually_ge_atTop 1] with n hon hin hg hn1
  simp only [Function.comp_apply] at hg
  rw [Zfull_grid hn1 (hY n), Zfull_grid hn1 (hY n)] at hg
  have hmax := GMS.FK.mem_maxSetO.1 (Finset.mem_filter.1 hin).1
  have hφ := hmax.2.1
  have hw := fvo_word (hY n) (hA n) hon.1 hin (r := r n) (le_max_left _ _)
    (max_le (by omega) (min_le_right _ _))
  rw [hon.2] at hw
  have ht := fvo_term_le (hA n) hon.1 hin
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hint : (dB (Xs n) b.swap (mOf (Xs n) (i n) - 1) : ℝ) - dB (Xs n) b.swap (r n) ≤
      fvc_outerLen (Xs n) (o n) := by
    have : dB (Xs n) b.swap (mOf (Xs n) (i n) - 1) - dB (Xs n) b.swap (r n) ≤
        fvc_outerLen (Xs n) (o n) := by omega
    exact_mod_cast this
  rw [le_div_iff₀ hsq]
  rw [← sub_div, lt_div_iff₀ hsq] at hg
  linarith

end FV
