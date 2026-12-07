import GMSFK2.Intro

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

noncomputable section

/-!
# FV Section 11: resampling the interior of a flexible-order interval (results 44, 45)

Source: `source/finite_volume_proof_reviewed.tex`, l.4382-4478; `source/FV_PLAN.md` results 44-45.
Word model, reduction, matches `IsMatch`/`phi`, and the iid measure `mu p` are Sheffield's
(`SheffieldHamburger`); `Burger.H` is the hamburger.

* `HatE l w`: the word-level event `Ĥ E_m^l` (l.397): reading `w` (of length `m`) backwards,
  the first time the reduction contains a burger is `J = m`, and `R(w)` consists of one
  hamburger and `l` cheeseburger orders. `hatE_iff`: equivalently `w = h · u` with `R(u) = C^l`.
* `hatE_of_isMatch`, `fve_isMatch_of_hatE`: `[a,b]` is a hamburger-type flexible-order interval
  (`X_b = F` matched to a hamburger at `a`) iff the interior `X_a ⋯ X_{b-1}` satisfies `Ĥ E^l`,
  `l` = reduced length of the interval; and `R(X_a ⋯ X_b) = C^l`.
* **`er_exterior`** (Lemma `lem:er-exterior`): exterior invariance.
* **`er_selected`** (Lemma `lem:er-selected`): exact conditional law of the selected interval.
  The selection rule is formalized by `SelEvent N Cond Later a b l`: `b` is the largest flexible
  index `≤ N` whose matching data `flexData` (match index, matched symbol = matching type, reduced
  interval length) satisfies `Cond`; flexible orders in `(b,N]` satisfy `Later` (a condition on
  their matching data); `φ(b) = a`, hamburger type, reduced length `l`. The background event is
  any measurable event invariant under the replacements of `er_exterior` (examples:
  `window_event_invariant`, `emptyEvent_invariant`; fixed exterior letters are trivially
  invariant). The conclusion is an equality of conditional probabilities
  `P[X_a⋯X_{b-1} ∈ W | Sel ∩ Bg ∩ {interior ∈ A}] = P[X_a⋯X_{b-1} ∈ W | interior ∈ Ĥ E^l ∩ A]`
  for every set of words `W`, under positivity of the conditioning event.
  The proof uses independence of interior and exterior coordinates of the product measure
  (`fve_indep`, via Mathlib's `indep_iSup_of_disjoint`), instead of the paper's "fixed exterior
  letters" weight factorization; this covers the bi-infinite word directly.

Deviations / remarks:
* The cheeseburger-type version ("interchanging the two burger types") is not restated.
* The paper's remark that the lemma applies to "the maximal flexible-order interval containing a
  specified index inside a prescribed open interval" is an instance of `SelEvent` (by laminarity),
  not separately formalized.
* No imported premises.
-/

namespace FV

/-- The word-level event `Ĥ E^l` (l.397): all proper nonempty suffixes reduce to burger-free words
(`J = |w|`) and `R(w) = C^l h`. -/
def HatE (l : ℕ) (w : List Sym) : Prop :=
  (∀ k, 1 ≤ k → (reduce (w.drop k)).burgers = []) ∧
    reduce w = ⟨List.replicate l (.ord .C), [.H]⟩

lemma fve_extractFirst_rep (l : ℕ) :
    extractFirst (fun o : Demand => o.fills Burger.H) (List.replicate l (Demand.ord .C)) = none := by
  induction l with
  | zero => rfl
  | succ l ih => rw [List.replicate_succ, extractFirst, ih]; rfl

lemma fve_reduce_H_cons (u : List Sym) (l : ℕ)
    (hu : reduce u = ⟨List.replicate l (.ord .C), []⟩) :
    reduce (.burger .H :: u) = ⟨List.replicate l (.ord .C), [.H]⟩ := by
  rw [← stepLeft_reduce, hu]
  simp [Reduced.stepLeft, fve_extractFirst_rep]

lemma hatE_iff (l : ℕ) (w : List Sym) :
    HatE l w ↔ ∃ u, w = .burger .H :: u ∧ reduce u = ⟨List.replicate l (.ord .C), []⟩ := by
  constructor
  · rintro ⟨hs, hr⟩
    rcases w with _ | ⟨x, u⟩
    · simp [reduce, Reduced.empty] at hr
    have hu : (reduce u).burgers = [] := by simpa using hs 1 le_rfl
    rw [← stepLeft_reduce] at hr
    rcases hru : reduce u with ⟨os, bs⟩
    rw [hru] at hr hu
    change bs = [] at hu
    subst hu
    cases x with
    | order b => simp [Reduced.stepLeft] at hr
    | flex => simp [Reduced.stepLeft] at hr
    | burger b =>
      simp only [Reduced.stepLeft] at hr
      split at hr
      · simp at hr
      · simp only [Reduced.mk.injEq, List.cons.injEq, and_true] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨u, rfl, hru⟩
  · rintro ⟨u, rfl, hu⟩
    refine ⟨fun k hk => ?_, fve_reduce_H_cons u l hu⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, List.drop_succ_cons]
    have h := burgers_suffix_reduce_append (u.take k) (u.drop k)
    rw [List.take_append_drop, hu] at h
    exact List.eq_nil_of_suffix_nil h

/-- The reduced word `C^l` (`l` typed cheeseburger orders). -/
abbrev fve_Cl (l : ℕ) : Reduced := ⟨List.replicate l (.ord .C), []⟩

lemma fve_segment_congr {X X' : Seq} {c d : ℤ} (h : ∀ i, c ≤ i → i ≤ d → X i = X' i) :
    Sheffield.segment X c d = Sheffield.segment X' c d := by
  rw [segment_eq_segN, segment_eq_segN]
  apply segN_congr
  intro i hi
  exact h _ (by omega) (by omega)

lemma fve_isMatch_congr {X X' : Seq} {m n : ℤ} (h : ∀ i, m ≤ i → i ≤ n → X i = X' i) :
    IsMatch X m n → IsMatch X' m n := by
  rintro ⟨hmn, b, hb, hn, hall⟩
  refine ⟨hmn, b, by rw [← h m le_rfl hmn.le]; exact hb, ?_, ?_⟩
  · rwa [← window_congr h le_rfl]
  · intro n' h1 h2
    rw [← window_congr h h2.le]
    exact hall n' h1 h2

lemma fve_reduce_left {y y' : List Sym} (z : List Sym) (h : reduce y = reduce y') :
    reduce (y ++ z) = reduce (y' ++ z) := by
  rw [Blk.reduce_append_eq y z, h, ← Blk.reduce_append_eq]

lemma fve_reduce_mid (x : List Sym) {y y' : List Sym} (z : List Sym) (h : reduce y = reduce y') :
    reduce (x ++ (y ++ z)) = reduce (x ++ (y' ++ z)) := by
  rw [Blk.reduce_append_eq x (y ++ z), fve_reduce_left z h, ← Blk.reduce_append_eq]

lemma fve_window_self (X : Seq) (m : ℤ) : window X m m = reduce [X m] := by
  unfold window Sheffield.segment
  rw [show (m - m + 1).toNat = 1 by omega]
  simp

/-- First letter and the rest of a `Ĥ E` interior word. -/
lemma fve_hat_first {X : Seq} {a b : ℤ} {l : ℕ} (hab : a < b) (hv : HatE l (Sheffield.segment X a (b - 1))) :
    X a = .burger .H ∧ reduce (Sheffield.segment X (a + 1) (b - 1)) = fve_Cl l := by
  obtain ⟨u, hu, hr⟩ := (hatE_iff l _).1 hv
  rw [segment_cons X a (b - 1) (by omega)] at hu
  obtain ⟨h1, h2⟩ := List.cons.inj hu
  exact ⟨h1, h2 ▸ hr⟩

/-- Proper suffixes of a `Ĥ E` interior word contain no burger. -/
lemma fve_hat_suffix {X : Seq} {a b : ℤ} {l : ℕ} (hv : HatE l (Sheffield.segment X a (b - 1))) {m : ℤ}
    (h1 : a < m) (h2 : m ≤ b - 1) : (window X m (b - 1)).burgers = [] := by
  have e := segment_append X a (m - 1) (b - 1) (by omega) (by omega)
  have hk := hv.1 (Sheffield.segment X a (m - 1)).length (by rw [Sheffield.Proved.segment_length]; omega)
  rw [e, List.drop_left] at hk
  rw [show m - 1 + 1 = m by ring] at hk
  exact hk

/-- A `Ĥ E^l` interior followed by `F` reduces to `C^l`. -/
lemma fve_window_close {X : Seq} {a b : ℤ} {l : ℕ} (hab : a < b) (hb : X b = .flex)
    (hv : HatE l (Sheffield.segment X a (b - 1))) : window X a b = fve_Cl l := by
  unfold window
  rw [segment_snoc X a b hab.le, reduce_snoc, hv.2, hb]
  simp [Reduced.step, Reduced.fill, extractLast, Demand.fills]

/-- An interior word satisfying `Ĥ E^l`, closed by `F`, is a hamburger-type flexible interval. -/
lemma fve_isMatch_of_hatE {X : Seq} {a b : ℤ} {l : ℕ} (hab : a < b) (hb : X b = .flex)
    (hv : HatE l (Sheffield.segment X a (b - 1))) : IsMatch X a b := by
  obtain ⟨hXa, hu⟩ := fve_hat_first hab hv
  rw [isMatch_iff_cases]
  refine ⟨hab, Or.inr (Or.inr (Or.inl ⟨hXa, hb, fun s hs => ?_⟩))⟩
  unfold window at hs
  rw [hu] at hs
  simp only [Reduced.toWord, List.map_replicate, List.map_nil, List.append_nil,
    List.mem_replicate] at hs
  rw [hs.2]
  rfl

/-- Conversely the interior of a hamburger-type flexible interval satisfies `Ĥ E^l`, where
`l` is the reduced length of the interval, and the interval reduces to `C^l`. -/
lemma hatE_of_isMatch {X : Seq} {a b : ℤ} (h : IsMatch X a b) (ha : X a = .burger .H)
    (hb : X b = .flex) :
    HatE (window X a b).length (Sheffield.segment X a (b - 1)) ∧
      window X a b = fve_Cl (window X a b).length := by
  have hab := h.1
  rw [isMatch_iff_cases] at h
  have hw : ∀ s ∈ (window X (a + 1) (b - 1)).toWord, s = .order .C := by
    rcases h.2 with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨h1, -⟩
    · rw [hb] at h2; cases h2
    · rw [ha] at h1; cases h1
    · exact h3
    · rw [ha] at h1; cases h1
  set r := window X (a + 1) (b - 1) with hr
  have hbur : r.burgers = [] := by
    rcases hrb : r.burgers with _ | ⟨y, ys⟩
    · rfl
    · have := hw (.burger y) (by simp [Reduced.toWord, hrb])
      cases this
  have hord : r.orders = List.replicate r.orders.length (.ord .C) := by
    apply List.eq_replicate_iff.2 ⟨rfl, fun d hd => ?_⟩
    have := hw d.toSym (by simp [Reduced.toWord, hd])
    cases d with
    | flex => cases this
    | ord c => cases c <;> first | rfl | cases this
  have hu : reduce (Sheffield.segment X (a + 1) (b - 1)) = fve_Cl r.orders.length := by
    change r = _
    rcases hr' : r with ⟨os, bs⟩
    rw [hr'] at hbur hord
    simp only at hbur hord ⊢
    subst hbur
    exact congrArg (fun o => (⟨o, []⟩ : Reduced)) hord
  have hv : HatE r.orders.length (Sheffield.segment X a (b - 1)) :=
    (hatE_iff _ _).2 ⟨_, by rw [segment_cons X a (b - 1) (by omega), ha], hu⟩
  have hc := fve_window_close hab hb hv
  have hl : (window X a b).length = r.orders.length := by
    rw [hc]; simp [Reduced.length]
  rw [hl]
  exact ⟨hv, hc⟩

section Exterior

variable {X X' : Seq} {a b : ℤ} {l : ℕ}

/-- Windows starting at or before `a` (or at `a+1`) and ending at or after `b-1` are unchanged. -/
lemma fve_window_eq (hab : a < b) (hext : ∀ i, (i < a ∨ b ≤ i) → X' i = X i)
    (hv : HatE l (Sheffield.segment X a (b - 1))) (hv' : HatE l (Sheffield.segment X' a (b - 1)))
    {c d : ℤ} (hc : c ≤ a ∨ c = a + 1) (hd : b - 1 ≤ d) : window X' c d = window X c d := by
  unfold window
  rcases hc with hc | rfl
  · rw [segment_append X c (a - 1) d (by omega) (by omega),
      segment_append X' c (a - 1) d (by omega) (by omega),
      show a - 1 + 1 = a by ring,
      segment_append X a (b - 1) d (by omega) hd, segment_append X' a (b - 1) d (by omega) hd,
      fve_segment_congr (X := X') (X' := X) (c := c) (d := a - 1)
        (fun i _ hi => hext i (Or.inl (by omega))),
      fve_segment_congr (X := X') (X' := X) (c := b - 1 + 1) (d := d)
        (fun i hi _ => hext i (Or.inr (by omega)))]
    exact fve_reduce_mid _ _ (hv'.2.trans hv.2.symm)
  · rw [segment_append X (a + 1) (b - 1) d (by omega) hd,
      segment_append X' (a + 1) (b - 1) d (by omega) hd,
      fve_segment_congr (X := X') (X' := X) (c := b - 1 + 1) (d := d)
        (fun i hi _ => hext i (Or.inr (by omega)))]
    exact fve_reduce_left _ ((fve_hat_first hab hv').2.trans (fve_hat_first hab hv).2.symm)

/-- No burger strictly inside `(a,b)` is matched at or after `b`. -/
lemma fve_no_interior_match (hv : HatE l (Sheffield.segment X a (b - 1)))
    {m n : ℤ} (hm1 : a < m) (hm2 : m < b) (hn : b ≤ n) : ¬ IsMatch X m n := by
  rintro ⟨hmn, β, hβ, -, hall⟩
  have hmem : β ∈ (window X m (b - 1)).burgers := by
    rcases eq_or_lt_of_le (show m ≤ b - 1 by omega) with h | h
    · rw [← h, fve_window_self, hβ]
      simp [reduce, Reduced.step, Reduced.empty]
    · exact hall (b - 1) h (by omega)
  rw [fve_hat_suffix hv hm1 (by omega)] at hmem
  cases hmem

lemma fve_match_transfer (hab : a < b) (hext : ∀ i, (i < a ∨ b ≤ i) → X' i = X i)
    (hv : HatE l (Sheffield.segment X a (b - 1))) (hv' : HatE l (Sheffield.segment X' a (b - 1)))
    {m n : ℤ} (hn : n < a ∨ b ≤ n) (h : IsMatch X m n) : IsMatch X' m n := by
  rcases hn with hn | hn
  · exact fve_isMatch_congr (fun i _ hi => (hext i (Or.inl (by omega))).symm) h
  rcases le_or_gt b m with hm | hm
  · exact fve_isMatch_congr (fun i hi _ => (hext i (Or.inr (by omega))).symm) h
  rcases le_or_gt m a with hm' | hm'
  · have e1 : X' m = X m := by
      rcases lt_or_eq_of_le hm' with h1 | rfl
      · exact hext m (Or.inl h1)
      · rw [(fve_hat_first hab hv).1, (fve_hat_first hab hv').1]
    have e2 : X' n = X n := hext n (Or.inr hn)
    have e3 : window X' (m + 1) (n - 1) = window X (m + 1) (n - 1) :=
      fve_window_eq hab hext hv hv' (by omega) (by omega)
    rw [isMatch_iff_cases] at h ⊢
    rw [e1, e2, e3]
    exact h
  · exact absurd h (fve_no_interior_match hv hm' hm hn)

lemma fve_isMatch_left_burger {Y : Seq} {m n : ℤ} (h : IsMatch Y m n) : ∃ β, Y m = .burger β := by
  obtain ⟨-, β, hβ, -⟩ := h
  exact ⟨β, hβ⟩

/-- **Lemma `lem:er-exterior` (Exterior invariance).** Let `X_b = F` and let the interior word
`v = X_a ⋯ X_{b-1}` satisfy `Ĥ E^l` (equivalently, `[a,b]` is a hamburger-type flexible-order
interval of reduced length `l`, see `hatE_of_isMatch`, `fve_isMatch_of_hatE`). Replace `v` by
any word of the same length satisfying `Ĥ E^l`, keeping all exterior letters (including `X_b`).
Then: (1) every window `X(c,d)` with `c ≤ a`, `d ≥ b-1` is unchanged (in particular the
reduction of the full word, and `R(vF) = R(ṽF) = C^l`); (2) `[a,b]` is still a matched
interval; (3) every order at an index outside `(a,b)` has the same match; (4) for such matches
the matched symbol (hence the matching type) and the reduced interval word are unchanged;
(5) every flexible order outside `(a,b)` has the same value of `φ`. -/
theorem er_exterior (hab : a < b) (hb : X b = .flex) (hext : ∀ i, (i < a ∨ b ≤ i) → X' i = X i)
    (hv : HatE l (Sheffield.segment X a (b - 1))) (hv' : HatE l (Sheffield.segment X' a (b - 1))) :
    (∀ c d, c ≤ a → b - 1 ≤ d → window X' c d = window X c d) ∧
    window X' a b = fve_Cl l ∧ window X a b = fve_Cl l ∧
    IsMatch X' a b ∧ X' a = .burger .H ∧
    (∀ m n, (n < a ∨ b ≤ n) → (IsMatch X' m n ↔ IsMatch X m n)) ∧
    (∀ m n, (n < a ∨ b ≤ n) → IsMatch X m n → X' m = X m ∧ window X' m n = window X m n) ∧
    (∀ n, (n < a ∨ b ≤ n) → X n = .flex → phi X' n = phi X n) := by
  have hext' : ∀ i, (i < a ∨ b ≤ i) → X i = X' i := fun i hi => (hext i hi).symm
  have hb' : X' b = .flex := (hext b (Or.inr le_rfl)).trans hb
  have hiff : ∀ m n, (n < a ∨ b ≤ n) → (IsMatch X' m n ↔ IsMatch X m n) := fun m n hn =>
    ⟨fve_match_transfer hab hext' hv' hv hn, fve_match_transfer hab hext hv hv' hn⟩
  refine ⟨fun c d hc hd => fve_window_eq hab hext hv hv' (Or.inl hc) hd,
    fve_window_close hab hb' hv', fve_window_close hab hb hv,
    fve_isMatch_of_hatE hab hb' hv', (fve_hat_first hab hv').1, hiff, ?_, ?_⟩
  · intro m n hn h
    have hmn := h.1
    rcases hn with hn | hn
    · refine ⟨hext m (Or.inl (by omega)), window_congr (fun i _ hi => hext i (Or.inl (by omega))) le_rfl⟩
    rcases le_or_gt b m with hm | hm
    · exact ⟨hext m (Or.inr hm), window_congr (fun i hi _ => hext i (Or.inr (by omega))) le_rfl⟩
    rcases le_or_gt m a with hm' | hm'
    · refine ⟨?_, fve_window_eq hab hext hv hv' (Or.inl hm') (by omega)⟩
      rcases lt_or_eq_of_le hm' with h1 | rfl
      · exact hext m (Or.inl h1)
      · rw [(fve_hat_first hab hv).1, (fve_hat_first hab hv').1]
    · exact absurd h (fve_no_interior_match hv hm' hm hn)
  · intro n hn hXn
    have hX'n : X' n = .flex := (hext n hn).trans hXn
    have e : Matched X' n = Matched X n := by
      funext m
      apply propext
      unfold Matched
      constructor
      · rintro (h | h)
        · obtain ⟨β, hβ⟩ := fve_isMatch_left_burger h
          rw [hX'n] at hβ; cases hβ
        · exact Or.inr ((hiff m n hn).1 h)
      · rintro (h | h)
        · obtain ⟨β, hβ⟩ := fve_isMatch_left_burger h
          rw [hXn] at hβ; cases hβ
        · exact Or.inr ((hiff m n hn).2 h)
    unfold phi
    simp only [e]

end Exterior

/-! ## Independence of interior and exterior coordinates -/

set_option warn.classDefReducibility false in
/-- The σ-algebra generated by the coordinates in `S`. -/
def fve_mS (S : Set ℤ) : MeasurableSpace Seq :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun X : Seq => X i) inferInstance

lemma fve_coord_meas (S : Set ℤ) {i : ℤ} (hi : i ∈ S) :
    @Measurable Seq Sym (fve_mS S) _ (fun X : Seq => X i) := by
  intro t ht
  have h1 : MeasurableSet[MeasurableSpace.comap (fun X : Seq => X i) inferInstance]
      ((fun X : Seq => X i) ⁻¹' t) := ⟨t, ht, rfl⟩
  exact (le_iSup₂ (f := fun i (_ : i ∈ S) =>
    MeasurableSpace.comap (fun X : Seq => X i) (inferInstance : MeasurableSpace Sym)) i hi) _ h1

lemma fve_meas_of_dep (S : Set ℤ) {A : Set Seq} (hA : MeasurableSet A)
    (hdep : ∀ X X', (∀ i ∈ S, X i = X' i) → X ∈ A → X' ∈ A) : MeasurableSet[fve_mS S] A := by
  let σ : Seq → Seq := fun X i => if i ∈ S then X i else Sym.flex
  have hσ : @Measurable Seq Seq (fve_mS S) _ σ := by
    rw [@measurable_pi_iff]
    intro i
    by_cases hi : i ∈ S
    · simp only [σ, hi, ↓reduceIte]
      exact fve_coord_meas S hi
    · simp only [σ, hi, ↓reduceIte]
      exact @measurable_const _ _ _ (fve_mS S) _
  have e : A = σ ⁻¹' A := by
    ext X
    constructor
    · intro h
      exact hdep X (σ X) (fun i hi => by simp [σ, hi]) h
    · intro h
      exact hdep (σ X) X (fun i hi => by simp [σ, hi]) h
  rw [e]
  exact hσ hA

lemma fve_indep (p : unitInterval) {S T : Set ℤ} (hST : Disjoint S T) {A B : Set Seq}
    (hA : MeasurableSet[fve_mS S] A) (hB : MeasurableSet[fve_mS T] B) :
    mu p (A ∩ B) = mu p A * mu p B := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  have h2 := (iIndepFun_iff_iIndep _ _ _).1 hi
  have h3 := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) h2 hST
  exact (Indep_iff _ _ _).1 h3 A B hA hB

lemma fve_meas_seg (a b : ℤ) (V : Set (List Sym)) :
    MeasurableSet {X : Seq | Sheffield.segment X a (b - 1) ∈ V} := by
  apply IS.DepOn.measurableSet (T := Finset.Icc a (b - 1))
  intro X X' h
  show _ ∈ V ↔ _ ∈ V
  rw [fve_segment_congr (X := X) (X' := X') (fun i h1 h2 => h i (Finset.mem_Icc.2 ⟨h1, h2⟩))]

lemma fve_meas_seg_int (a b : ℤ) (V : Set (List Sym)) :
    MeasurableSet[fve_mS {i | a ≤ i ∧ i < b}] {X : Seq | Sheffield.segment X a (b - 1) ∈ V} := by
  apply fve_meas_of_dep _ (fve_meas_seg a b V)
  intro X X' h hX
  rw [Set.mem_ofPred_eq, ← fve_segment_congr (X := X) (X' := X')
    (fun i h1 h2 => h i ⟨h1, by omega⟩)]
  exact hX

/-- The abstract factorization in the proof of Lemma `lem:er-selected`: if an event `G` forces the
interior word `X_a ⋯ X_{b-1}` into a set `H` and is invariant under every replacement of the
interior by a word in `H`, then given `G` the interior has the iid law conditioned on `H`. -/
theorem fve_cond_interior (p : unitInterval) {a b : ℤ} {G : Set Seq} (hG : MeasurableSet G)
    (H : Set (List Sym)) (hsub : ∀ X ∈ G, Sheffield.segment X a (b - 1) ∈ H)
    (hinv : ∀ X X', X ∈ G → (∀ i, (i < a ∨ b ≤ i) → X' i = X i) →
      Sheffield.segment X' a (b - 1) ∈ H → X' ∈ G)
    (hpos : mu p G ≠ 0) (W : Set (List Sym)) :
    (mu p)[{X | Sheffield.segment X a (b - 1) ∈ W} | G] =
      (mu p)[{X | Sheffield.segment X a (b - 1) ∈ W} | {X | Sheffield.segment X a (b - 1) ∈ H}] := by
  obtain ⟨X0, hX0⟩ := nonempty_of_measure_ne_zero hpos
  let I : Set ℤ := {i | a ≤ i ∧ i < b}
  let ρ : Seq → Seq := fun X i => if a ≤ i ∧ i < b then X0 i else X i
  have hρ : @Measurable Seq Seq (fve_mS Iᶜ) _ ρ := by
    rw [@measurable_pi_iff]
    intro i
    by_cases hi : a ≤ i ∧ i < b
    · simp only [ρ, hi]
      exact @measurable_const _ _ _ (fve_mS Iᶜ) _
    · simp only [ρ, hi, ↓reduceIte]
      exact fve_coord_meas Iᶜ hi
  let T := ρ ⁻¹' G
  have hT : MeasurableSet[fve_mS Iᶜ] T := hρ hG
  have hρseg : ∀ X, Sheffield.segment (ρ X) a (b - 1) = Sheffield.segment X0 a (b - 1) := fun X =>
    fve_segment_congr (fun i h1 h2 => by simp [ρ, h1, show i < b by omega])
  have hρext : ∀ X, ∀ i, (i < a ∨ b ≤ i) → ρ X i = X i := fun X i hi => by
    simp only [ρ, show ¬(a ≤ i ∧ i < b) by omega, ↓reduceIte]
  have hGT : G = T ∩ {X | Sheffield.segment X a (b - 1) ∈ H} := by
    ext X
    constructor
    · intro hX
      refine ⟨hinv X (ρ X) hX (hρext X) ?_, hsub X hX⟩
      rw [hρseg]; exact hsub X0 hX0
    · rintro ⟨hX, hH⟩
      exact hinv (ρ X) X hX (fun i hi => (hρext X i hi).symm) hH
  have hdisj : Disjoint Iᶜ I := disjoint_compl_left
  have hKH := fve_meas_seg_int a b H
  have hKW := fve_meas_seg_int a b W
  have e1 : mu p G = mu p T * mu p {X | Sheffield.segment X a (b - 1) ∈ H} := by
    conv_lhs => rw [hGT]
    exact fve_indep p hdisj hT hKH
  have e2 : mu p (G ∩ {X | Sheffield.segment X a (b - 1) ∈ W}) =
      mu p T * mu p ({X | Sheffield.segment X a (b - 1) ∈ H} ∩
        {X | Sheffield.segment X a (b - 1) ∈ W}) := by
    rw [hGT, Set.inter_assoc]
    exact fve_indep p hdisj hT (hKH.inter hKW)
  rw [cond_apply hG, cond_apply (fve_meas_seg a b H), e1, e2]
  have ht0 : mu p T ≠ 0 := fun h => hpos (by rw [e1, h, zero_mul])
  have htt : mu p T ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.mul_inv (Or.inl ht0) (Or.inl htt)]
  calc (mu p T)⁻¹ * (mu p {X | Sheffield.segment X a (b - 1) ∈ H})⁻¹ *
        (mu p T * mu p ({X | Sheffield.segment X a (b - 1) ∈ H} ∩
          {X | Sheffield.segment X a (b - 1) ∈ W}))
      = ((mu p T)⁻¹ * mu p T) * ((mu p {X | Sheffield.segment X a (b - 1) ∈ H})⁻¹ *
          mu p ({X | Sheffield.segment X a (b - 1) ∈ H} ∩
            {X | Sheffield.segment X a (b - 1) ∈ W})) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel ht0 htt, one_mul]

/-! ## Matching data and the selection event of Lemma `lem:er-selected` -/

lemma fve_isMatch_right_not_burger {Y : Seq} {m n : ℤ} (h : IsMatch Y m n) (β : Burger) :
    Y n ≠ .burger β := by
  rw [isMatch_iff_cases] at h
  rcases h.2 with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp

lemma fve_matched_unique {Y : Seq} {j m m' : ℤ} (h : Matched Y j m) (h' : Matched Y j m') :
    m = m' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact isMatch_unique Y h h'
  · obtain ⟨β, hβ⟩ := fve_isMatch_left_burger h
    exact absurd hβ (fve_isMatch_right_not_burger h' β)
  · obtain ⟨β, hβ⟩ := fve_isMatch_left_burger h'
    exact absurd hβ (fve_isMatch_right_not_burger h β)
  · exact isMatch_unique_left Y h h'

lemma fve_phi_eq_some {Y : Seq} {j m : ℤ} : phi Y j = some m ↔ Matched Y j m := by
  constructor
  · exact Var.phi_some
  · intro h
    have hex : ∃ n, Matched Y j n := ⟨m, h⟩
    unfold phi
    simp only [hex, ↓reduceDIte]
    exact congrArg some (fve_matched_unique hex.choose_spec h)

/-- The matching data of the symbol at `j`: its match index `φ(j)`, the matched symbol (whose
burger type is the matching type), and the reduced length of the matching interval
`|X(φ(j), j)|`; `none` if `j` is unmatched. -/
def flexData (X : Seq) (j : ℤ) : Option (ℤ × Sym × ℕ) :=
  match phi X j with
  | some m => some (m, X m, (window X m j).length)
  | none => none

/-- The event that the selected flexible-order index is `b`, matched to a hamburger at `a`,
with reduced interval length `l`. The selection rule: `b` is the largest index `≤ N` of a
flexible order whose matching data satisfies `Cond`; additionally every flexible order in
`(b, N]` satisfies `Later` (a condition on its matching data). -/
def SelEvent (N : ℤ) (Cond Later : ℤ → Option (ℤ × Sym × ℕ) → Prop) (a b : ℤ) (l : ℕ) :
    Set Seq :=
  {X | X b = .flex ∧ phi X b = some a ∧ X a = .burger .H ∧ (window X a b).length = l ∧
    Cond b (flexData X b) ∧
    (∀ j, b < j → j ≤ N → X j = .flex → ¬ Cond j (flexData X j)) ∧
    (∀ j, b < j → j ≤ N → X j = .flex → Later j (flexData X j))}

section Selected

variable {N : ℤ} {Cond Later : ℤ → Option (ℤ × Sym × ℕ) → Prop} {a b : ℤ} {l : ℕ}

lemma fve_sel_match {X : Seq} (hX : X ∈ SelEvent N Cond Later a b l) : IsMatch X a b := by
  obtain ⟨hb, hphi, -⟩ := hX
  rcases fve_phi_eq_some.1 hphi with h | h
  · obtain ⟨β, hβ⟩ := fve_isMatch_left_burger h
    rw [hb] at hβ; cases hβ
  · exact h

lemma fve_sel_hatE {X : Seq} (hX : X ∈ SelEvent N Cond Later a b l) :
    a < b ∧ HatE l (Sheffield.segment X a (b - 1)) := by
  have hm := fve_sel_match hX
  obtain ⟨hb, -, ha, hl, -⟩ := hX
  refine ⟨hm.1, ?_⟩
  have := (hatE_of_isMatch hm ha hb).1
  rwa [hl] at this

lemma fve_sel_inv {X X' : Seq} (hX : X ∈ SelEvent N Cond Later a b l)
    (hext : ∀ i, (i < a ∨ b ≤ i) → X' i = X i) (hv' : HatE l (Sheffield.segment X' a (b - 1))) :
    X' ∈ SelEvent N Cond Later a b l := by
  obtain ⟨hab, hv⟩ := fve_sel_hatE hX
  obtain ⟨hb, hphi, ha, hl, hc, hmax, hlat⟩ := hX
  obtain ⟨-, hw', hw, -, ha', -, hdat, hphi'⟩ := er_exterior hab hb hext hv hv'
  have hfd : ∀ j, b ≤ j → X j = .flex → flexData X' j = flexData X j := by
    intro j hj hXj
    have e := hphi' j (Or.inr hj) hXj
    unfold flexData
    rw [e]
    rcases hp : phi X j with _ | m
    · rfl
    · have hM := fve_phi_eq_some.1 hp
      have hM' : IsMatch X m j := by
        rcases hM with h | h
        · obtain ⟨β, hβ⟩ := fve_isMatch_left_burger h
          rw [hXj] at hβ; cases hβ
        · exact h
      obtain ⟨e1, e2⟩ := hdat m j (Or.inr hj) hM'
      simp only [e1, e2]
  have hX'j : ∀ j, b ≤ j → X' j = X j := fun j hj => hext j (Or.inr hj)
  refine ⟨(hX'j b le_rfl).trans hb, (hphi' b (Or.inr le_rfl) hb).trans hphi, ha', ?_, ?_, ?_, ?_⟩
  · rw [hw']; rw [hw] at hl; exact hl
  · rw [hfd b le_rfl hb]; exact hc
  · intro j h1 h2 hj
    rw [hX'j j h1.le] at hj
    rw [hfd j h1.le hj]
    exact hmax j h1 h2 hj
  · intro j h1 h2 hj
    rw [hX'j j h1.le] at hj
    rw [hfd j h1.le hj]
    exact hlat j h1 h2 hj

/-! ### Measurability of the selection event -/

lemma fve_ms_imp {p q : Seq → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} := by
  have e : {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]; tauto
  rw [e]; exact hp.compl.union hq

lemma fve_ms_const (c : Prop) : MeasurableSet {_x : Seq | c} := by
  by_cases h : c <;> simp [h]

lemma fve_ms_isMatch (m n : ℤ) : MeasurableSet {X : Seq | IsMatch X m n} := by
  apply IS.DepOn.measurableSet (T := Finset.Icc m n)
  intro X X' h
  have h1 : ∀ i, m ≤ i → i ≤ n → X i = X' i := fun i h1 h2 => h i (Finset.mem_Icc.2 ⟨h1, h2⟩)
  exact ⟨fve_isMatch_congr h1, fve_isMatch_congr (fun i a b => (h1 i a b).symm)⟩

lemma fve_ms_phi_some (j m : ℤ) : MeasurableSet {X : Seq | phi X j = some m} := by
  have e : {X : Seq | phi X j = some m} = {X | IsMatch X j m} ∪ {X | IsMatch X m j} := by
    ext X; exact fve_phi_eq_some
  rw [e]; exact (fve_ms_isMatch j m).union (fve_ms_isMatch m j)

lemma fve_ms_phi_none (j : ℤ) : MeasurableSet {X : Seq | phi X j = none} := by
  have e : {X : Seq | phi X j = none} = (⋃ m, {X : Seq | phi X j = some m})ᶜ := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro h m hm; rw [h] at hm; cases hm
    · intro h
      rcases hp : phi X j with _ | m
      · rfl
      · exact absurd hp (h m)
  rw [e]; exact (MeasurableSet.iUnion fun m => fve_ms_phi_some j m).compl

lemma fve_ms_coord (m : ℤ) (s : Sym) : MeasurableSet {X : Seq | X m = s} := by
  have := (measurable_pi_apply (X := fun _ : ℤ => Sym) m) (measurableSet_singleton s)
  exact this

lemma fve_ms_len (m j : ℤ) (k : ℕ) : MeasurableSet {X : Seq | (window X m j).length = k} := by
  apply IS.DepOn.measurableSet (T := Finset.Icc m j)
  intro X X' h
  show _ = k ↔ _ = k
  rw [window_congr (fun i h1 h2 => h i (Finset.mem_Icc.2 ⟨h1, h2⟩)) le_rfl]

lemma fve_ms_flexData (j : ℤ) (P : Option (ℤ × Sym × ℕ) → Prop) :
    MeasurableSet {X : Seq | P (flexData X j)} := by
  have e : {X : Seq | P (flexData X j)} = ⋃ d : {d // P d}, {X : Seq | flexData X j = d.1} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨d, hd⟩ => hd ▸ d.2⟩
  rw [e]
  refine MeasurableSet.iUnion fun ⟨d, _⟩ => ?_
  rcases d with _ | ⟨m, s, k⟩
  · have e2 : {X : Seq | flexData X j = none} = {X | phi X j = none} := by
      ext X; unfold flexData; simp only [Set.mem_ofPred_eq]
      rcases phi X j with _ | m <;> simp
    rw [e2]; exact fve_ms_phi_none j
  · have e2 : {X : Seq | flexData X j = some (m, s, k)} =
        {X | phi X j = some m} ∩ ({X | X m = s} ∩ {X | (window X m j).length = k}) := by
      ext X; unfold flexData; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rcases hp : phi X j with _ | m'
      · simp
      · simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
        · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
    rw [e2]
    exact (fve_ms_phi_some j m).inter ((fve_ms_coord m s).inter (fve_ms_len m j k))

lemma fve_ms_later (b N : ℤ) (Q : ℤ → Option (ℤ × Sym × ℕ) → Prop) :
    MeasurableSet {X : Seq | ∀ j, b < j → j ≤ N → X j = .flex → Q j (flexData X j)} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  exact fve_ms_imp (fve_ms_const _) (fve_ms_imp (fve_ms_const _)
    (fve_ms_imp (fve_ms_coord j _) (fve_ms_flexData j (Q j))))

lemma measurableSet_selEvent (N : ℤ) (Cond Later : ℤ → Option (ℤ × Sym × ℕ) → Prop) (a b : ℤ)
    (l : ℕ) : MeasurableSet (SelEvent N Cond Later a b l) := by
  unfold SelEvent
  simp only [Set.ofPred_and]
  refine (fve_ms_coord b _).inter ((fve_ms_phi_some b a).inter ((fve_ms_coord a _).inter
    ((fve_ms_len a b l).inter ((fve_ms_flexData b (Cond b)).inter
    ((fve_ms_later b N (fun j d => ¬ Cond j d)).inter (fve_ms_later b N Later))))))

/-- **Lemma `lem:er-selected` (Exact conditional law of a selected interval).** Select the
largest flexible-order index `b ≤ N` whose matching data (match index, matching type, reduced
interval length) satisfies `Cond`, impose `Later` on the matching data of every flexible order
in `(b,N]`, and fix the match `a`, the reduced length `l` and the hamburger matching type
(`SelEvent`). Let `Bg` be any measurable background event invariant under the replacements of
Lemma `lem:er-exterior` (e.g. fixed exterior letters, `EmptyEvent n`, see below), and `A` any
additional event on the interior word. If the conditioning event has positive probability,
then the conditional law of the interior word `X_a ⋯ X_{b-1}` is the iid word law conditioned
on `Ĥ E_{b-a}^l ∩ A`. -/
theorem er_selected (p : unitInterval) (N : ℤ) (Cond Later : ℤ → Option (ℤ × Sym × ℕ) → Prop)
    (a b : ℤ) (l : ℕ) (Bg : Set Seq) (hBg : MeasurableSet Bg)
    (hBinv : ∀ X X' : Seq, (∀ i, (i < a ∨ b ≤ i) → X' i = X i) →
      HatE l (Sheffield.segment X a (b - 1)) → HatE l (Sheffield.segment X' a (b - 1)) →
      X ∈ Bg → X' ∈ Bg)
    (A : Set (List Sym))
    (hpos : mu p (SelEvent N Cond Later a b l ∩ Bg ∩ {X | Sheffield.segment X a (b - 1) ∈ A}) ≠ 0)
    (W : Set (List Sym)) :
    (mu p)[{X | Sheffield.segment X a (b - 1) ∈ W} |
        SelEvent N Cond Later a b l ∩ Bg ∩ {X | Sheffield.segment X a (b - 1) ∈ A}] =
      (mu p)[{X | Sheffield.segment X a (b - 1) ∈ W} |
        {X | Sheffield.segment X a (b - 1) ∈ {w | HatE l w} ∩ A}] := by
  apply fve_cond_interior p (((measurableSet_selEvent N Cond Later a b l).inter hBg).inter
    (fve_meas_seg a b A)) _ _ _ hpos W
  · rintro X ⟨⟨hS, -⟩, hA⟩
    exact ⟨(fve_sel_hatE hS).2, hA⟩
  · rintro X X' ⟨⟨hS, hB⟩, -⟩ hext ⟨hv', hA'⟩
    exact ⟨⟨fve_sel_inv hS hext hv', hBinv X X' hext (fve_sel_hatE hS).2 hv' hB⟩, hA'⟩

end Selected

/-- Events determined by a window `X(c,d)` with `c ≤ a`, `b-1 ≤ d` are invariant under the
replacements of Lemma `lem:er-exterior`. -/
lemma window_event_invariant {a b c d : ℤ} {l : ℕ} (R : Set Reduced) (hc : c ≤ a) (hd : b - 1 ≤ d)
    (X X' : Seq) (hab : a < b) (hext : ∀ i, (i < a ∨ b ≤ i) → X' i = X i)
    (hv : HatE l (Sheffield.segment X a (b - 1))) (hv' : HatE l (Sheffield.segment X' a (b - 1)))
    (hX : window X c d ∈ R) : window X' c d ∈ R := by
  rw [fve_window_eq hab hext hv hv' (Or.inl hc) hd]; exact hX

/-- In particular the empty-word event `E_n = {X(1,2n) = ∅}` is invariant when `[a,b] ⊆ [1,2n]`. -/
lemma emptyEvent_invariant {n : ℕ} {a b : ℤ} {l : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2 * n) (hab : a < b)
    (X X' : Seq) (hext : ∀ i, (i < a ∨ b ≤ i) → X' i = X i)
    (hv : HatE l (Sheffield.segment X a (b - 1))) (hv' : HatE l (Sheffield.segment X' a (b - 1)))
    (hX : X ∈ GMS.FK2.EmptyEvent n) : X' ∈ GMS.FK2.EmptyEvent n := by
  unfold GMS.FK2.EmptyEvent at *
  simp only [Set.mem_ofPred_eq] at *
  rw [fve_window_eq hab hext hv hv' (Or.inl ha) (by omega)]; exact hX

end FV
