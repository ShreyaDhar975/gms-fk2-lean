import FV.ShieldRegList

/-!
# FV §7: window-level combinatorics and the measure-theoretic framework

* `fvd_R_reduce_append`: `reduce (u ++ v)` in terms of `reduce u`, `reduce v` and `fvd_R_run`.
* window splitting and shifting; the backward step.
* `fvd_R_NegDep`: events depending only on the negative coordinates; independence of a finite
  block `[-n,-1]` and the shifted past.
* `fvd_R_Regular E τ`: the deterministic "conditional law" property of an event `E` and a time
  `τ` (on `E`, the unread word `θ^{-τ}X` lies in `F_{o(x)}(x)`, `x` the observed order word, and
  conversely any word with the same observed letters and an unread word in `F_{o(x)}(x)` lies in
  `E` with the same `τ`). It implies the cross-multiplied conditional-law identity.
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## Reduction of a concatenation -/

lemma fvd_R_foldl_fill (x : List Demand) : ∀ r : Reduced,
    x.foldl Reduced.fill r = ⟨r.orders ++ (fvd_R_run r.burgers x).2, (fvd_R_run r.burgers x).1⟩ := by
  induction x with
  | nil => intro r; simp [fvd_R_run]
  | cons o os ih =>
    intro r
    rw [List.foldl_cons, ih]
    rcases h : extractLast o.fills r.burgers with _ | ⟨b, s'⟩
    · simp [Reduced.fill, h, fvd_R_run]
    · simp [Reduced.fill, h, fvd_R_run]

lemma fvd_R_foldl_burgers (bs : List Burger) : ∀ r : Reduced,
    (bs.map Sym.burger).foldl Reduced.step r = ⟨r.orders, r.burgers ++ bs⟩ := by
  induction bs with
  | nil => intro r; simp
  | cons b bs ih =>
    intro r
    rw [List.map_cons, List.foldl_cons, ih]
    simp [Reduced.step]

lemma fvd_R_reduce_append (u v : List Sym) :
    reduce (u ++ v) =
      ⟨(reduce u).orders ++ (fvd_R_run (reduce u).burgers (reduce v).orders).2,
        (fvd_R_run (reduce u).burgers (reduce v).orders).1 ++ (reduce v).burgers⟩ := by
  rw [Sheffield.Proved.reduce_append_right_red, Sheffield.Proved.reduce_append_key]
  unfold Reduced.toWord
  rw [List.foldl_append, Sheffield.Proved.foldl_step_toSym, fvd_R_foldl_fill, fvd_R_foldl_burgers]

/-! ## Windows -/

/-- Splitting `X(-j,-1)` at `k ≤ j`. -/
lemma fvd_R_window_split (X : Seq) {k j : ℕ} (hkj : k ≤ j) :
    window X (-(j : ℤ)) (-1) =
      ⟨(window X (-(j : ℤ)) (-(k : ℤ) - 1)).orders ++
          (fvd_R_run (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers
            (window X (-(k : ℤ)) (-1)).orders).2,
        (fvd_R_run (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers
            (window X (-(k : ℤ)) (-1)).orders).1 ++ (window X (-(k : ℤ)) (-1)).burgers⟩ := by
  unfold window
  rw [Sheffield.Proved.segment_append X (-(j : ℤ)) (-(k : ℤ) - 1) (-1) (by omega) (by omega),
    show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, fvd_R_reduce_append]

/-- General splitting `X(-j,-l-1)` at `l ≤ k ≤ j`. -/
lemma fvd_R_window_split' (X : Seq) {l k j : ℕ} (hlk : l ≤ k) (hkj : k ≤ j) :
    window X (-(j : ℤ)) (-(l : ℤ) - 1) =
      ⟨(window X (-(j : ℤ)) (-(k : ℤ) - 1)).orders ++
          (fvd_R_run (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers
            (window X (-(k : ℤ)) (-(l : ℤ) - 1)).orders).2,
        (fvd_R_run (window X (-(j : ℤ)) (-(k : ℤ) - 1)).burgers
            (window X (-(k : ℤ)) (-(l : ℤ) - 1)).orders).1 ++
          (window X (-(k : ℤ)) (-(l : ℤ) - 1)).burgers⟩ := by
  unfold window
  rw [Sheffield.Proved.segment_append X (-(j : ℤ)) (-(k : ℤ) - 1) (-(l : ℤ) - 1) (by omega)
      (by omega), show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring, fvd_R_reduce_append]

lemma fvd_R_window_shift (X : Seq) {t j : ℕ} (htj : t ≤ j) :
    window X (-(j : ℤ)) (-(t : ℤ) - 1) =
      window (shiftBy (-(t : ℤ)) X) (-((j - t : ℕ) : ℤ)) (-1) := by
  rw [Sheffield.Proved.VC.window_shiftBy]
  congr 1 <;> push_cast [htj] <;> ring

lemma fvd_R_window_shift' (X : Seq) (t i : ℕ) :
    window (shiftBy (-(t : ℤ)) X) (-(i : ℤ)) (-1) =
      window X (-((t + i : ℕ) : ℤ)) (-(t : ℤ) - 1) := by
  rw [Sheffield.Proved.VC.window_shiftBy]
  congr 1 <;> push_cast <;> ring

lemma fvd_R_window_zero (X : Seq) (a : ℤ) : window X a (a - 1) = Reduced.empty :=
  Sheffield.Proved.IS.window_empty X (by omega)

/-- Backward step. -/
lemma fvd_R_window_succ (X : Seq) (j : ℕ) :
    window X (-((j + 1 : ℕ) : ℤ)) (-1) =
      Reduced.stepLeft (X (-((j + 1 : ℕ) : ℤ))) (window X (-(j : ℤ)) (-1)) := by
  rw [Sheffield.Proved.IS.window_succ_left X (by omega)]
  congr 2; push_cast; ring

lemma fvd_R_stepLeft_burgers (x : Sym) (r : Reduced) :
    (Reduced.stepLeft x r).burgers = r.burgers ∨
      ∃ b, x = .burger b ∧ (Reduced.stepLeft x r).burgers = b :: r.burgers ∧
        (Reduced.stepLeft x r).orders = r.orders := by
  obtain ⟨os, bs⟩ := r
  cases x with
  | order b => left; rfl
  | flex => left; rfl
  | burger b =>
    simp only [Reduced.stepLeft]
    split
    · left; rfl
    · right; exact ⟨b, rfl, rfl, rfl⟩

/-- The window's burger list at `j` is a suffix of that at `j' ≥ j` (new burgers at the bottom). -/
lemma fvd_R_burgers_suffix (X : Seq) {j j' : ℕ} (h : j ≤ j') :
    ∃ t, (window X (-(j' : ℤ)) (-1)).burgers = t ++ (window X (-(j : ℤ)) (-1)).burgers := by
  rw [fvd_R_window_split X h]
  exact ⟨_, rfl⟩

lemma fvd_R_count_succ_le (X : Seq) (j : ℕ) (b : Burger) :
    (window X (-((j + 1 : ℕ) : ℤ)) (-1)).burgers.count b ≤
      (window X (-(j : ℤ)) (-1)).burgers.count b + 1 := by
  rw [fvd_R_window_succ]
  rcases fvd_R_stepLeft_burgers (X (-((j + 1 : ℕ) : ℤ))) (window X (-(j : ℤ)) (-1)) with h | ⟨b', -, h, -⟩
  · rw [h]; omega
  · rw [h, List.count_cons]; split <;> omega

lemma fvd_R_count_mono (X : Seq) {j j' : ℕ} (h : j ≤ j') (b : Burger) :
    (window X (-(j : ℤ)) (-1)).burgers.count b ≤ (window X (-(j' : ℤ)) (-1)).burgers.count b := by
  obtain ⟨t, ht⟩ := fvd_R_burgers_suffix X h
  rw [ht, List.count_append]; omega

/-- Discrete intermediate value theorem for `ℕ`-valued functions with upward steps `≤ 1`. -/
lemma fvd_R_ivt (f : ℕ → ℕ) (hf : ∀ j, f (j + 1) ≤ f j + 1) {v k : ℕ} (h0 : f 0 ≤ v)
    (hk : v ≤ f k) : ∃ j ≤ k, f j = v := by
  induction k with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 (by simpa using hk)⟩
  | succ k ih =>
    by_cases hv : v ≤ f k
    · obtain ⟨j, hj, hj'⟩ := ih hv; exact ⟨j, by omega, hj'⟩
    · exact ⟨k + 1, le_rfl, by have := hf k; omega⟩

/-! ## Hamburger records -/

lemma fvd_R_NH_zero (X : Seq) : GMS.FK2.NH X 0 = 0 := by
  simp [GMS.FK2.NH, GMS.XA.cB]
  rfl

lemma fvd_R_NH_eq (X : Seq) (j : ℕ) :
    GMS.FK2.NH X j = (window X (-(j : ℤ)) (-1)).burgers.count .H := rfl

lemma fvd_R_NC_eq (X : Seq) (j : ℕ) :
    GMS.FK2.NC X j = (window X (-(j : ℤ)) (-1)).burgers.count .C := rfl

/-- `NH X j < m` before `J_m^H`, and `NH (J_m^H) = m`. -/
lemma fvd_R_NH_lt_of_lt_JH {X : Seq} {m j : ℕ} (hm : 1 ≤ m) (hJ : 1 ≤ GMS.FK2.JH X m)
    (hj : j < GMS.FK2.JH X m) : GMS.FK2.NH X j < m := by
  obtain ⟨h1, h2, h3⟩ := GMS.FK2.JH_spec (GMS.FK2.exists_NH_of_JH hJ)
  by_contra hc; push Not at hc
  obtain ⟨i, hi, hi'⟩ := fvd_R_ivt (fun j => GMS.FK2.NH X j)
    (fun j => by simp only [fvd_R_NH_eq]; exact fvd_R_count_succ_le X j .H)
    (v := m) (k := j) (by simp [fvd_R_NH_zero]) hc
  have hi0 : i ≠ 0 := by
    rintro rfl; simp [fvd_R_NH_zero] at hi'; omega
  exact h3 i (by omega) (by omega) hi'

lemma fvd_R_JH_spec' {X : Seq} {m : ℕ} (hJ : 1 ≤ GMS.FK2.JH X m) :
    GMS.FK2.NH X (GMS.FK2.JH X m) = m :=
  (GMS.FK2.JH_spec (GMS.FK2.exists_NH_of_JH hJ)).2.1

/-- Existence of `J_m^H` from `NH ≥ m` (for `m ≥ 1`), with `J_m^H ≤ j`. -/
lemma fvd_R_JH_le_of_le {X : Seq} {m j : ℕ} (hm : 1 ≤ m) (h : m ≤ GMS.FK2.NH X j) :
    1 ≤ GMS.FK2.JH X m ∧ GMS.FK2.JH X m ≤ j := by
  obtain ⟨i, hi, hi'⟩ := fvd_R_ivt (fun j => GMS.FK2.NH X j)
    (fun j => by simp only [fvd_R_NH_eq]; exact fvd_R_count_succ_le X j .H)
    (v := m) (k := j) (by simp [fvd_R_NH_zero]) h
  have hi0 : 1 ≤ i := by
    by_contra h0; have : i = 0 := by omega
    subst this; simp [fvd_R_NH_zero] at hi'; omega
  have hex : ∃ j, 1 ≤ j ∧ GMS.FK2.NH X j = m := ⟨i, hi0, hi'⟩
  obtain ⟨h1, h2, h3⟩ := GMS.FK2.JH_spec hex
  refine ⟨h1, ?_⟩
  by_contra hc; push Not at hc
  exact h3 i hi0 (by omega) hi'

lemma fvd_R_JH_mono {X : Seq} {m m' : ℕ} (hm : 1 ≤ m) (hmm' : m ≤ m')
    (hJ : 1 ≤ GMS.FK2.JH X m') : 1 ≤ GMS.FK2.JH X m ∧ GMS.FK2.JH X m ≤ GMS.FK2.JH X m' :=
  fvd_R_JH_le_of_le hm (by rw [fvd_R_JH_spec' hJ]; exact hmm')

lemma fvd_R_JH_strictMono {X : Seq} {m m' : ℕ} (hm : 1 ≤ m) (hmm' : m < m')
    (hJ : 1 ≤ GMS.FK2.JH X m') : GMS.FK2.JH X m < GMS.FK2.JH X m' := by
  obtain ⟨h1, h2⟩ := fvd_R_JH_mono hm hmm'.le hJ
  rcases h2.lt_or_eq with h | h
  · exact h
  · have := fvd_R_JH_spec' h1; rw [h, fvd_R_JH_spec' hJ] at this; omega

/-- `J_m^H` depends only on the letters in `[-J_m^H, -1]`. -/
lemma fvd_R_JH_congr {X X' : Seq} {m k : ℕ} (hk : 1 ≤ GMS.FK2.JH X m) (hJ : GMS.FK2.JH X m = k)
    (h : ∀ i ∈ Finset.Icc (-(k : ℤ)) (-1), X i = X' i) : GMS.FK2.JH X' m = k := by
  have := (GMS.FK2.depOn_EJ m k X X' h).1 ⟨hk, hJ⟩
  exact this.2

/-- The orders of the window at a hamburger record contain no `h` and no `F`. -/
lemma fvd_R_record_orders {X : Seq} {m : ℕ} (hm : 1 ≤ m) (hJ : 1 ≤ GMS.FK2.JH X m) :
    ∀ o ∈ (window X (-(GMS.FK2.JH X m : ℤ)) (-1)).orders, o = .ord .C := by
  set J := GMS.FK2.JH X m with hJdef
  obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hlt : GMS.FK2.NH X J' < m := fvd_R_NH_lt_of_lt_JH hm hJ (by omega)
  have heq : GMS.FK2.NH X J = m := fvd_R_JH_spec' hJ
  rw [hJ'] at heq ⊢
  rw [fvd_R_NH_eq, fvd_R_window_succ] at heq
  rw [fvd_R_NH_eq] at hlt
  rw [fvd_R_window_succ]
  set r := window X (-(J' : ℤ)) (-1)
  rcases hsym : X (-((J' + 1 : ℕ) : ℤ)) with b | b | _
  · rw [hsym] at heq
    obtain ⟨os, bs⟩ := r
    simp only [Reduced.stepLeft] at heq ⊢
    rcases hx : extractFirst (fun o : Demand => o.fills b) os with _ | ⟨o', os'⟩
    · rw [hx] at heq
      simp only at heq hlt ⊢
      cases b with
      | C => simp at heq; omega
      | H =>
        intro o ho
        have := Sheffield.Proved.extractFirst_none _ _ hx o ho
        rcases o with (_ | _) | _ <;> simp_all [Demand.fills]
    · rw [hx] at heq; simp only at heq hlt; omega
  · rw [hsym] at heq; simp [Reduced.stepLeft] at heq; omega
  · rw [hsym] at heq; simp [Reduced.stepLeft] at heq; omega

/-! ## Segments and coordinates -/

lemma fvd_R_segment_length (X : Seq) (n : ℕ) : (segment X (-(n : ℤ)) (-1)).length = n := by
  rw [Sheffield.Proved.segment_length]; omega

lemma fvd_R_segment_eq_iff {X X' : Seq} (n : ℕ) :
    segment X (-(n : ℤ)) (-1) = segment X' (-(n : ℤ)) (-1) ↔
      ∀ i ∈ Finset.Icc (-(n : ℤ)) (-1), X i = X' i := by
  rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range, List.map_inj_left]
  constructor
  · intro h i hi
    simp only [Finset.mem_Icc] at hi
    have := h (i + n).toNat (List.mem_range.2 (by omega))
    rwa [show -(n : ℤ) + ((i + n).toNat : ℤ) = i by omega] at this
  · intro h k hk
    rw [List.mem_range] at hk
    exact h _ (by simp only [Finset.mem_Icc]; omega)

lemma fvd_R_window_congr {X X' : Seq} {a b : ℤ} (h : ∀ i ∈ Finset.Icc a b, X i = X' i) :
    window X a b = window X' a b := GMS.FK2.window_congr_Icc h

/-! ## Events depending on the past -/

/-- `B` depends only on the coordinates `i < 0`. -/
def fvd_R_NegDep (B : Set Seq) : Prop :=
  ∀ X X' : Seq, (∀ i : ℤ, i < 0 → X i = X' i) → (X ∈ B ↔ X' ∈ B)

lemma fvd_R_NegDep.inter {A B : Set Seq} (hA : fvd_R_NegDep A) (hB : fvd_R_NegDep B) :
    fvd_R_NegDep (A ∩ B) := fun X X' h => and_congr (hA X X' h) (hB X X' h)

lemma fvd_R_NegDep.compl {A : Set Seq} (hA : fvd_R_NegDep A) : fvd_R_NegDep Aᶜ :=
  fun X X' h => not_congr (hA X X' h)

lemma fvd_R_depOn_negDep {A : Set Seq} {j : ℕ} (hA : DepOn (Finset.Icc (-(j : ℤ)) (-1)) A) :
    fvd_R_NegDep A := fun X X' h =>
  hA X X' fun i hi => h i (by simp only [Finset.mem_Icc] at hi; omega)

lemma fvd_R_NH_congr {X X' : Seq} (h : ∀ i : ℤ, i < 0 → X i = X' i) (j : ℕ) :
    GMS.FK2.NH X j = GMS.FK2.NH X' j := by
  unfold GMS.FK2.NH
  rw [fvd_R_window_congr fun i hi => h i (by simp only [Finset.mem_Icc] at hi; omega)]

lemma fvd_R_JH_congr_neg {X X' : Seq} (h : ∀ i : ℤ, i < 0 → X i = X' i) (m : ℕ) :
    GMS.FK2.JH X m = GMS.FK2.JH X' m := by
  unfold GMS.FK2.JH
  simp only [fvd_R_NH_congr h]

lemma fvd_R_Fm_negDep (m : ℕ) (x : List Demand) : fvd_R_NegDep (fvd_Fm m x) := by
  intro X X' h
  have hJ := fvd_R_JH_congr_neg h m
  have hW : fvd_Wm X m = fvd_Wm X' m := by
    unfold fvd_Wm
    split_ifs
    · rfl
    · rw [hJ]; exact fvd_R_window_congr fun i hi => h i (by simp only [Finset.mem_Icc] at hi; omega)
  simp only [fvd_Fm, Set.mem_ofPred_eq, hJ, hW]

lemma fvd_R_Fm_measurable (m : ℕ) (x : List Demand) : MeasurableSet (fvd_Fm m x) := by
  have : fvd_Fm m x = ⋃ j : ℕ, ({W | GMS.FK2.JH W m = j} ∩
      {W | (fun r : Reduced => (m = 0 ∨ 1 ≤ j) ∧
        fvd_shieldOK (if m = 0 then Reduced.empty else r).burgers x = true)
          (window W (-(j : ℤ)) (-1))}) := by
    ext W
    simp only [fvd_Fm, fvd_Wm, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro h; exact ⟨_, rfl, h⟩
    · rintro ⟨j, rfl, h⟩; exact h
  rw [this]
  exact MeasurableSet.iUnion fun j =>
    (GMS.FK2.measurable_JH m (measurableSet_singleton j)).inter
      (GMS.depOn_window (a := -(j : ℤ)) (b := -1) (fun r : Reduced => (m = 0 ∨ 1 ≤ j) ∧
        fvd_shieldOK (if m = 0 then Reduced.empty else r).burgers x = true)).measurableSet

/-- A measurable set depending only on the coordinates in `T` is measurable for
`⨆ i ∈ T, σ(X_i)`. -/
lemma fvd_R_measurable_sup {T : Set ℤ} {A : Set Seq} (hA : MeasurableSet A)
    (hdep : ∀ X X' : Seq, (∀ i ∈ T, X i = X' i) → (X ∈ A ↔ X' ∈ A)) :
    MeasurableSet[⨆ i ∈ T, MeasurableSpace.comap (fun X : Seq => X i) inferInstance] A := by
  set m0 := ⨆ i ∈ T, MeasurableSpace.comap (fun X : Seq => X i) (inferInstance : MeasurableSpace Sym)
  set r : Seq → Seq := fun X i => if i ∈ T then X i else Sym.flex
  have hr : @Measurable Seq Seq m0 MeasurableSpace.pi r := by
    refine @measurable_pi_lambda Seq ℤ (fun _ => Sym) m0 _ r (fun i => ?_)
    by_cases hi : i ∈ T
    · have : (fun X : Seq => r X i) = fun X => X i := by funext X; simp [r, hi]
      rw [this]
      exact Measurable.of_comap_le (le_iSup₂_of_le (f := fun i (_ : i ∈ T) =>
        MeasurableSpace.comap (fun X : Seq => X i) (inferInstance : MeasurableSpace Sym)) i hi le_rfl)
    · have : (fun X : Seq => r X i) = fun _ => Sym.flex := by funext X; simp [r, hi]
      rw [this]; exact @measurable_const _ _ _ m0 _
  have : A = r ⁻¹' A := by
    ext X
    exact hdep X (r X) fun i hi => by simp [r, hi]
  rw [this]
  exact hr hA

/-- Independence of a block `[-n,-1]` and the shifted past `θ^{-n}X ∈ S`. -/
lemma fvd_R_indep (p : unitInterval) (n : ℕ) {A S : Set Seq}
    (hA : DepOn (Finset.Icc (-(n : ℤ)) (-1)) A) (hS : MeasurableSet S) (hSd : fvd_R_NegDep S) :
    mu p (A ∩ shiftBy (-(n : ℤ)) ⁻¹' S) = mu p A * mu p S := by
  set m : ℤ → MeasurableSpace Seq := fun i => MeasurableSpace.comap (fun X : Seq => X i) inferInstance
  have hi : iIndep m (mu p) := by
    have h : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
      unfold mu
      exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
        (fun _ => measurable_id)
    exact (iIndepFun_iff_iIndep _ _ _).1 h
  have hle : ∀ i, m i ≤ (MeasurableSpace.pi : MeasurableSpace Seq) :=
    fun i => (measurable_pi_apply i).comap_le
  have hST : Disjoint (↑(Finset.Icc (-(n : ℤ)) (-1)) : Set ℤ) (Set.Iio (-(n : ℤ))) := by
    rw [Set.disjoint_left]; intro i h1 h2
    simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_Iio] at h1 h2; omega
  have hind := indep_iSup_of_disjoint hle hi hST
  have hmeas : Measurable (shiftBy (-(n : ℤ))) := (Sheffield.Proved.VC.mp_shiftBy p _).measurable
  rw [(Indep_iff _ _ _).1 hind A (shiftBy (-(n : ℤ)) ⁻¹' S)
    (fvd_R_measurable_sup hA.measurableSet fun X X' h => hA X X' h)
    (fvd_R_measurable_sup (hmeas hS) fun X X' h => by
      apply hSd
      intro i hi
      simp only [shiftBy]
      exact h _ (by simp only [Set.mem_Iio]; omega)),
    (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage hS.nullMeasurableSet]

/-! ## Regular events and the conditional-law identity -/

/-- The observed order word `X(-t,-1)` (an order word when `t < J`). -/
def fvd_R_obs (X : Seq) (t : ℕ) : List Demand := (window X (-(t : ℤ)) (-1)).orders

/-- `F_{o(x)}(x)`. -/
def fvd_R_FF (x : List Demand) : Set Seq := fvd_Fm (fvd_o x) x

lemma fvd_R_FF_measurable (x : List Demand) : MeasurableSet (fvd_R_FF x) :=
  fvd_R_Fm_measurable _ _

lemma fvd_R_FF_negDep (x : List Demand) : fvd_R_NegDep (fvd_R_FF x) := fvd_R_Fm_negDep _ _

/-- **Regularity** of an event `E` with observation time `τ`: the deterministic content of
"conditionally on the observed word `x = X_{-τ}⋯X_{-1}` on `E`, the unread word `θ^{-τ}X`
is a fresh word conditioned on `F_{o(x)}(x)`". -/
def fvd_R_Regular (E : Set Seq) (τ : Seq → ℕ) : Prop :=
  ∀ X ∈ E, shiftBy (-(τ X : ℤ)) X ∈ fvd_R_FF (fvd_R_obs X (τ X)) ∧
    ∀ X' : Seq, (∀ i ∈ Finset.Icc (-(τ X : ℤ)) (-1), X' i = X i) →
      shiftBy (-(τ X : ℤ)) X' ∈ fvd_R_FF (fvd_R_obs X (τ X)) → X' ∈ E ∧ τ X' = τ X

/-- `{X ∈ E, X_{-τ}⋯X_{-1} = w}`. -/
def fvd_R_Ew (E : Set Seq) (τ : Seq → ℕ) (w : List Sym) : Set Seq :=
  {X | X ∈ E ∧ segment X (-(τ X : ℤ)) (-1) = w}

lemma fvd_R_segDep (w : List Sym) :
    DepOn (Finset.Icc (-(w.length : ℤ)) (-1))
      {X : Seq | Sheffield.segment X (-(w.length : ℤ)) (-1) = w} := by
  intro X X' h
  have : Sheffield.segment X (-(w.length : ℤ)) (-1) = Sheffield.segment X' (-(w.length : ℤ)) (-1) :=
    (fvd_R_segment_eq_iff _).2 h
  simp only [Set.mem_ofPred_eq, this]

lemma fvd_R_Ew_eq {E : Set Seq} {τ : Seq → ℕ} (hE : fvd_R_Regular E τ) (w : List Sym) :
    fvd_R_Ew E τ w = ∅ ∨
      fvd_R_Ew E τ w = {X | Sheffield.segment X (-(w.length : ℤ)) (-1) = w} ∩
        shiftBy (-(w.length : ℤ)) ⁻¹' fvd_R_FF (reduce w).orders := by
  by_cases hne : (fvd_R_Ew E τ w).Nonempty
  · right
    obtain ⟨X₀, hX₀E, hX₀w⟩ := hne
    have hn : τ X₀ = w.length := by rw [← hX₀w, fvd_R_segment_length]
    have hobs : fvd_R_obs X₀ (τ X₀) = (reduce w).orders := by
      simp only [fvd_R_obs, window, hX₀w]
    ext X
    simp only [fvd_R_Ew, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hXE, hXw⟩
      have hn' : τ X = w.length := by rw [← hXw, fvd_R_segment_length]
      have h1 := (hE X hXE).1
      have hobs' : fvd_R_obs X (τ X) = (reduce w).orders := by
        simp only [fvd_R_obs, window, hXw]
      rw [hobs', hn'] at h1
      rw [hn'] at hXw
      exact ⟨hXw, h1⟩
    · rintro ⟨hXw, hXF⟩
      have hagree : ∀ i ∈ Finset.Icc (-(τ X₀ : ℤ)) (-1), X i = X₀ i := by
        rw [hn]; apply (fvd_R_segment_eq_iff _).1; rw [hXw]; rw [hn] at hX₀w; exact hX₀w.symm
      obtain ⟨hXE, hτ⟩ := (hE X₀ hX₀E).2 X hagree (by rw [hobs, hn]; exact hXF)
      exact ⟨hXE, by rw [hτ, hn]; exact hXw⟩
  · left; exact Set.not_nonempty_iff_eq_empty.1 hne

lemma fvd_R_Ew_measurable {E : Set Seq} {τ : Seq → ℕ} (hE : fvd_R_Regular E τ) (w : List Sym) :
    MeasurableSet (fvd_R_Ew E τ w) := by
  rcases fvd_R_Ew_eq hE w with h | h <;> rw [h]
  · exact MeasurableSet.empty
  · exact (fvd_R_segDep w).measurableSet.inter
      ((Sheffield.Proved.VC.mp_shiftBy (0 : unitInterval) _).measurable (fvd_R_FF_measurable _))

end FV
