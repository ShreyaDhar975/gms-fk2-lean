import FV.LargeBlockAmp

/-!
# FV §10, Lemma 39 (`lem:lb-local`): locality of the local loop event (l.4004-4036)

`fvl_A X k s t r a b` only depends on the symbols `X_s, …, X_t` (for words in which every
symbol is matched):
* `IsMatch X m q` only reads `X` on `[m, q]` (`GMS.PS.isMatch_congr`), so `F`-times with
  envelope `[φ(q), q] ⊆ [s, t]`, their matches and directions are local (`fvl_g_FT`);
* for an order `q ≤ t` and `s ≤ c`, `φ(q) < c` is local (`fvl_g_mOf_lt`): if `φ(q) ≥ c ≥ s`
  then the match is visible in `[s, t]`;
* hence `maxSetO`, `outerOrders`, `InI` (through `φ_*`), `isetO`, `fvc_U` and the outer
  perimeter `fvc_outerLen X θ` of an `F`-time with envelope in `[s, t]` are local
  (`fvl_g_outerLen`);
* the chain at `k` is laminar (`fvl_g_lam`), so all chain elements below `θ'` have their
  envelope inside `[φ(θ'), θ'] ⊆ [s, t]`, and every quantifier of `fvl_A` only involves these.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ### Laminarity of the chain -/

lemma fvl_g_lam {X : Seq} {k j j' : ℤ} (hj : fvl_ch X k j) (hj' : fvl_ch X k j')
    (hle : j ≤ j') : mOf X j' ≤ mOf X j := by
  obtain ⟨h1, h2, h3⟩ := hj
  obtain ⟨h1', h2', h3'⟩ := hj'
  rcases ft_laminar h1 h1' with (h | h) | h | h
  · omega
  · omega
  · have : j = j' := by omega
    subst this; exact le_rfl
  · exact h.1

lemma fvl_g_nxt_le {X : Seq} {k ι θ j : ℤ} (h : fvl_nxt X k ι θ) (hj : fvl_ch X k j)
    (hlt : ι < j) : θ ≤ j := h.2.2 j hj hlt

lemma fvl_g_nxt_unique {X : Seq} {k ι θ θ' : ℤ} (h : fvl_nxt X k ι θ) (h' : fvl_nxt X k ι θ') :
    θ = θ' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

/-- Under `fvl_A`, the marked triangle lies in `[s, t)`. -/
lemma fvl_g_A_mem {X : Seq} {k s t : ℤ} {r : ℕ} {a b : ℝ} (h : fvl_A X k s t r a b) :
    s ≤ k ∧ k < t := by
  obtain ⟨-, -, -, θ', -, -, -, -, ⟨-, ⟨⟨-, h1, h2⟩, -⟩, -⟩, -, -, hs, ht, -⟩ := h
  omega

/-! ### Locality of matches -/

section Local

variable {X X' : Seq} {s t : ℤ} (h : ∀ j, s ≤ j → j ≤ t → X j = X' j)
include h

lemma fvl_g_symm : ∀ j, s ≤ j → j ≤ t → X' j = X j := fun j h1 h2 => (h j h1 h2).symm

lemma fvl_g_match {m q : ℤ} (hm : s ≤ m) (hq : q ≤ t) (hmq : IsMatch X m q) :
    IsMatch X' m q :=
  isMatch_congr (fun j h1 h2 => h j (by omega) (by omega)) hmq

lemma fvl_g_mOf {q : ℤ} (hm : IsMatch X (mOf X q) q) (hs : s ≤ mOf X q) (hq : q ≤ t) :
    IsMatch X' (mOf X q) q ∧ mOf X' q = mOf X q :=
  let h' := fvl_g_match h hs hq hm; ⟨h', mOf_eq h'⟩

lemma fvl_g_mOf_lt {q c : ℤ} (hm : IsMatch X (mOf X q) q) (hm' : IsMatch X' (mOf X' q) q)
    (hc : s ≤ c) (hq : q ≤ t) : mOf X q < c ↔ mOf X' q < c := by
  constructor
  · intro h1
    by_contra h2
    have := (fvl_g_mOf (fvl_g_symm h) hm' (by omega) hq).2
    omega
  · intro h1
    by_contra h2
    have := (fvl_g_mOf h hm (by omega) hq).2
    omega

lemma fvl_g_FT {q : ℤ} (hq : IsFT X q) (hs : s ≤ mOf X q) (ht : q ≤ t) :
    IsFT X' q ∧ mOf X' q = mOf X q := by
  obtain ⟨h1, h2⟩ := fvl_g_mOf h hq.match hs ht
  have := hq.lt
  exact ⟨⟨by rw [← h q (by omega) ht]; exact hq.1, _, h1⟩, h2⟩

lemma fvl_g_fdir {q : ℤ} (hq : IsFT X q) (hs : s ≤ mOf X q) (ht : q ≤ t) :
    fdir X' q = fdir X q := by
  have := hq.lt
  unfold fdir btype
  rw [(fvl_g_FT h hq hs ht).2, h _ hs (by omega)]

lemma fvl_g_maxD {a b i : ℤ} (ha : s ≤ a) (hb : b ≤ t + 1) (hi : IsMaxD X a b i) :
    IsMaxD X' a b i := by
  obtain ⟨hi, h1, h2, hno⟩ := hi
  obtain ⟨hi', e⟩ := fvl_g_FT h hi (by omega) (by omega)
  refine ⟨hi', by rw [e]; exact h1, h2, ?_⟩
  rintro ⟨i', hi'', h3, h4, h5, h6⟩
  obtain ⟨hX, e'⟩ := fvl_g_FT (fvl_g_symm h) hi'' (by omega) (by omega)
  exact hno ⟨i', hX, by rw [e']; exact h3, h4, by rw [e', ← e]; exact h5, h6⟩

lemma fvl_g_maxD_iff {a b i : ℤ} (ha : s ≤ a) (hb : b ≤ t + 1) :
    IsMaxD X a b i ↔ IsMaxD X' a b i :=
  ⟨fvl_g_maxD h ha hb, fvl_g_maxD (fvl_g_symm h) ha hb⟩

lemma fvl_g_maxSetO {o : ℤ} (ho : IsFT X o) (hs : s ≤ mOf X o) (ht : o ≤ t) :
    maxSetO X o = maxSetO X' o := by
  have e := (fvl_g_FT h ho hs ht).2
  ext i
  rw [mem_maxSetO, mem_maxSetO, e]
  exact fvl_g_maxD_iff h (by omega) (by omega)

lemma fvl_g_outer_sub (hA' : AllM X') {i : ℤ} (hi : IsFT X i) (hs : s ≤ mOf X i)
    (ht : i ≤ t) : outerOrders X i ⊆ outerOrders X' i := by
  have e := (fvl_g_FT h hi hs ht).2
  rintro q ⟨h1, h2, ⟨m, hm⟩, h3⟩
  have hm1 : IsMatch X (mOf X q) q := by rw [mOf_eq hm]; exact hm
  have hnb : ∀ b, X' q ≠ .burger b := by
    rw [← h q (by omega) (by omega)]; exact not_burger_of_isMatch hm
  obtain ⟨m', hm'⟩ := order_matched hA' hnb
  have hm2 : IsMatch X' (mOf X' q) q := by rw [mOf_eq hm']; exact hm'
  refine ⟨by rw [e]; exact h1, h2, ⟨m', hm'⟩, ?_⟩
  rw [e]
  exact (fvl_g_mOf_lt h hm1 hm2 hs (by omega)).1 h3

end Local

lemma fvl_g_isetO_mem {X : Seq} {s t o i : ℤ} (hs : s ≤ mOf X o) (ht : o ≤ t)
    (hi : i ∈ isetO X o) : IsFT X i ∧ s ≤ mOf X i ∧ i ≤ t := by
  have hmax := mem_maxSetO.1 (Finset.mem_filter.1 hi).1
  exact ⟨hmax.1, by have := hmax.2.1; omega, by have := hmax.2.2.1; omega⟩

section Local2

variable {X X' : Seq} {s t : ℤ} (hA : AllM X) (hA' : AllM X')
  (h : ∀ j, s ≤ j → j ≤ t → X j = X' j)
include hA hA' h

lemma fvl_g_outer {i : ℤ} (hi : IsFT X i) (hs : s ≤ mOf X i) (ht : i ≤ t) :
    outerOrders X i = outerOrders X' i := by
  obtain ⟨hi', e⟩ := fvl_g_FT h hi hs ht
  exact (fvl_g_outer_sub h hA' hi hs ht).antisymm
    (fvl_g_outer_sub (fvl_g_symm h) hA hi' (by rw [e]; exact hs) ht)

lemma fvl_g_phiStar_lt {i c : ℤ} (hi : IsFT X i) (hs : s ≤ mOf X i) (ht : i ≤ t)
    (hc : s ≤ c) : phiStar X i < c ↔ phiStar X' i < c := by
  have hS := fvl_g_outer hA hA' h hi hs ht
  have e := (fvl_g_FT h hi hs ht).2
  unfold phiStar
  by_cases hne : (outerOrders X i).Nonempty
  · rw [dite_eq_left hne, dite_eq_left (hS ▸ hne), ← hS]
    have hbdd : BddAbove (outerOrders X i) := ⟨i, fun q hq => hq.2.1.le⟩
    have hmem := Int.csSup_mem hne hbdd
    set q := sSup (outerOrders X i)
    have hmem' : q ∈ outerOrders X' i := hS ▸ hmem
    obtain ⟨-, hq2, ⟨m, hm⟩, -⟩ := hmem
    obtain ⟨-, -, ⟨m', hm'⟩, -⟩ := hmem'
    have hm1 : IsMatch X (mOf X q) q := by rw [mOf_eq hm]; exact hm
    have hm2 : IsMatch X' (mOf X' q) q := by rw [mOf_eq hm']; exact hm'
    exact fvl_g_mOf_lt h hm1 hm2 hc (by omega)
  · rw [dite_eq_right hne, dite_eq_right (hS ▸ hne), e]

lemma fvl_g_InI {o i : ℤ} (ho : IsFT X o) (hs : s ≤ mOf X o) (ht : o ≤ t)
    (hi : IsMaxD X (mOf X o) o i) : InI X o i ↔ InI X' o i := by
  have e := (fvl_g_FT h ho hs ht).2
  have hs' : s ≤ mOf X i := by have := hi.2.1; omega
  have ht' : i ≤ t := by have := hi.2.2.1; omega
  unfold InI
  rw [fvl_g_fdir h hi.1 hs' ht', fvl_g_fdir h ho hs ht, e]
  exact and_congr Iff.rfl (fvl_g_phiStar_lt hA hA' h hi.1 hs' ht' hs)

lemma fvl_g_isetO {o : ℤ} (ho : IsFT X o) (hs : s ≤ mOf X o) (ht : o ≤ t) :
    isetO X o = isetO X' o := by
  ext i
  simp only [isetO, Finset.mem_filter]
  rw [← fvl_g_maxSetO h ho hs ht]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (fvl_g_InI hA hA' h ho hs ht (mem_maxSetO.1 h1)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (fvl_g_InI hA hA' h ho hs ht (mem_maxSetO.1 h1)).2 h2⟩

lemma fvl_g_U {o : ℤ} (ho : IsFT X o) (hs : s ≤ mOf X o) (ht : o ≤ t) :
    fvc_U X o = fvc_U X' o := by
  have e := (fvl_g_FT h ho hs ht).2
  have hI := fvl_g_isetO hA hA' h ho hs ht
  have hd := fvl_g_fdir h ho hs ht
  ext u
  simp only [fvc_U, Finset.mem_filter, Finset.mem_Ioo, e, hd, ← hI]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have hu := h u (by omega) (by omega)
    have hnb : ∀ b, X u ≠ .burger b := by rw [h3]; simp
    obtain ⟨m, hm⟩ := order_matched hA hnb
    obtain ⟨m', hm'⟩ := order_matched hA' (by rw [← hu]; exact hnb)
    have hm1 : IsMatch X (mOf X u) u := by rw [mOf_eq hm]; exact hm
    have hm2 : IsMatch X' (mOf X' u) u := by rw [mOf_eq hm']; exact hm'
    refine ⟨⟨h1, h2⟩, by rw [← hu]; exact h3,
      (fvl_g_mOf_lt h hm1 hm2 hs (by omega)).1 h4, fun i hi => ?_⟩
    obtain ⟨hi1, hi2, hi3⟩ := fvl_g_isetO_mem hs ht hi
    rw [(fvl_g_FT h hi1 hi2 hi3).2]; exact h5 i hi
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have hu := h u (by omega) (by omega)
    have hnb : ∀ b, X u ≠ .burger b := by rw [hu, h3]; simp
    obtain ⟨m, hm⟩ := order_matched hA hnb
    obtain ⟨m', hm'⟩ := order_matched hA' (by rw [← hu]; exact hnb)
    have hm1 : IsMatch X (mOf X u) u := by rw [mOf_eq hm]; exact hm
    have hm2 : IsMatch X' (mOf X' u) u := by rw [mOf_eq hm']; exact hm'
    refine ⟨⟨h1, h2⟩, by rw [hu]; exact h3,
      (fvl_g_mOf_lt h hm1 hm2 hs (by omega)).2 h4, fun i hi => ?_⟩
    obtain ⟨hi1, hi2, hi3⟩ := fvl_g_isetO_mem hs ht hi
    rw [← (fvl_g_FT h hi1 hi2 hi3).2]; exact h5 i hi

/-- **The outer perimeter of an `F`-time with envelope in `[s, t]` is local.** -/
theorem fvl_g_outerLen {o : ℤ} (ho : IsFT X o) (hs : s ≤ mOf X o) (ht : o ≤ t) :
    fvc_outerLen X o = fvc_outerLen X' o := by
  have e := (fvl_g_FT h ho hs ht).2
  have hw : ∀ i, IsFT X i → s ≤ mOf X i → i ≤ t →
      window X (mOf X i) i = window X' (mOf X' i) i := fun i hi h1 h2 => by
    rw [(fvl_g_FT h hi h1 h2).2]
    exact Sheffield.Proved.window_congr (m := mOf X i) (n := i)
      (fun j hj1 hj2 => h j (by omega) (by omega)) le_rfl
  unfold fvc_outerLen
  rw [hw o ho hs ht, fvl_g_U hA hA' h ho hs ht, ← fvl_g_isetO hA hA' h ho hs ht]
  congr 2
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  obtain ⟨hi1, hi2, hi3⟩ := fvl_g_isetO_mem hs ht hi
  unfold fvc_Xi
  rw [hw i hi1 hi2 hi3]

end Local2

/-! ### Locality of the chain objects -/

section Chain

variable {X X' : Seq} {s t k : ℤ} (h : ∀ j, s ≤ j → j ≤ t → X j = X' j)
include h

lemma fvl_g_ch {j : ℤ} (hj : fvl_ch X k j) (hs : s ≤ mOf X j) (ht : j ≤ t) :
    fvl_ch X' k j ∧ mOf X' j = mOf X j := by
  obtain ⟨h1, e⟩ := fvl_g_FT h hj.1 hs ht
  exact ⟨⟨h1, by rw [e]; exact hj.2.1, hj.2.2⟩, e⟩

lemma fvl_g_nxt {ι θ : ℤ} (hn : fvl_nxt X k ι θ) (hs : s ≤ mOf X θ) (ht : θ ≤ t) :
    fvl_nxt X' k ι θ := by
  obtain ⟨hθ', e⟩ := fvl_g_ch h hn.1 hs ht
  refine ⟨hθ', hn.2.1, fun j hj hιj => ?_⟩
  by_contra hjθ
  push Not at hjθ
  have hl := fvl_g_lam hj hθ' hjθ.le
  obtain ⟨hjX, -⟩ := fvl_g_ch (fvl_g_symm h) hj (by omega) (by omega)
  have := hn.2.2 j hjX hιj
  omega

lemma fvl_g_sw {ι θ : ℤ} (hw : fvl_sw X k ι θ) (hs : s ≤ mOf X θ) (ht : θ ≤ t) :
    fvl_sw X' k ι θ := by
  obtain ⟨hι, hn, hd⟩ := hw
  have hl := fvl_g_lam hι hn.1 hn.2.1.le
  have hιt : ι ≤ t := by have := hn.2.1; omega
  refine ⟨(fvl_g_ch h hι (by omega) hιt).1, fvl_g_nxt h hn hs ht, ?_⟩
  rw [fvl_g_fdir h hn.1.1 hs ht, fvl_g_fdir h hι.1 (by omega) hιt]
  exact hd

end Chain

/-- One direction of the locality of `fvl_A`. -/
lemma fvl_g_A_of {X X' : Seq} (hA : AllM X) (hA' : AllM X') {k s t : ℤ}
    (h : ∀ j, s ≤ j → j ≤ t → X j = X' j) {r : ℕ} {a b : ℝ} (hX : fvl_A X k s t r a b) :
    fvl_A X' k s t r a b := by
  obtain ⟨ι, θ, ι', θ', hw, hH, hq, hin, hw', hιι', hadj, hs, ht, hb⟩ := hX
  have hs' := fvl_g_symm h
  have hθι' : θ ≤ ι' := hw.2.1.2.2 ι' hw'.1 hιι'
  have hθθ' : θ < θ' := by have := hw'.2.1.2.1; omega
  have hl := fvl_g_lam hw.2.1.1 hw'.2.1.1 hθθ'.le
  have hθs : s ≤ mOf X θ := by omega
  have hθt : θ ≤ t := by omega
  have hX'θ := fvl_g_sw h hw hθs hθt
  have hX'θ' := fvl_g_sw h hw' hs ht
  have eθ := (fvl_g_FT h hw.2.1.1.1 hθs hθt).2
  have eθ' := (fvl_g_FT h hw'.2.1.1.1 hs ht).2
  refine ⟨ι, θ, ι', θ', hX'θ, ?_, ?_, ?_, hX'θ', hιι', ?_, by rw [eθ']; exact hs, ht, ?_⟩
  · rw [fvl_g_fdir h hw.2.1.1.1 hθs hθt]; exact hH
  · rw [← fvl_g_outerLen hA hA' h hw.2.1.1.1 hθs hθt]; exact hq
  · intro ι'' θ'' hw'' hlt hH''
    have hθ''ι : θ'' ≤ ι := hw''.2.1.2.2 ι hX'θ.1 hlt
    have hl' := fvl_g_lam hw''.2.1.1 hX'θ.1 hθ''ι
    have eι := (fvl_g_ch h hw.1 (by have := fvl_g_lam hw.1 hw.2.1.1 hw.2.1.2.1.le; omega)
      (by have := hw.2.1.2.1; omega)).2
    have h1 : s ≤ mOf X' θ'' := by
      have := fvl_g_lam hw.1 hw.2.1.1 hw.2.1.2.1.le; omega
    have h2 : θ'' ≤ t := by have := hw.2.1.2.1; omega
    have hwX := fvl_g_sw hs' hw'' h1 h2
    rw [fvl_g_outerLen hA' hA hs' hw''.2.1.1.1 h1 h2]
    exact hin ι'' θ'' hwX hlt (by rw [fvl_g_fdir hs' hw''.2.1.1.1 h1 h2]; exact hH'')
  · intro ι'' θ'' hw'' hlt
    by_contra hge
    push Not at hge
    have hθ''ι' : θ'' ≤ ι' := hw''.2.1.2.2 ι' hX'θ'.1 hge
    have hl' := fvl_g_lam hw''.2.1.1 hX'θ'.1 hθ''ι'
    have eι' := (fvl_g_ch h hw'.1 (by have := fvl_g_lam hw'.1 hw'.2.1.1 hw'.2.1.2.1.le; omega)
      (by have := hw'.2.1.2.1; omega)).2
    have h1 : s ≤ mOf X' θ'' := by
      have := fvl_g_lam hw'.1 hw'.2.1.1 hw'.2.1.2.1.le; omega
    have h2 : θ'' ≤ t := by have := hw'.2.1.2.1; omega
    have := hadj ι'' θ'' (fvl_g_sw hs' hw'' h1 h2) hlt
    omega
  · rw [← fvl_g_outerLen hA hA' h hw'.2.1.1.1 hs ht]; exact hb

/-- **Locality of the local loop event** (Lemma 39, measurability part): for words in which
every symbol is matched, `fvl_A X k s t r a b` only depends on `X_s, …, X_t`. -/
theorem fvl_g_A_local {X X' : Seq} (hA : AllM X) (hA' : AllM X') {k s t : ℤ}
    (hst : ∀ j, s ≤ j → j ≤ t → X j = X' j) {r : ℕ} {a b : ℝ} :
    fvl_A X k s t r a b ↔ fvl_A X' k s t r a b :=
  ⟨fvl_g_A_of hA hA' hst, fvl_g_A_of hA' hA (fvl_g_symm hst)⟩

/-- **Lemma 39 (locality)**, in the form with `k ∈ [s, t]` (the hypotheses on `k` are not
needed). -/
theorem fvl_A_local {X X' : Seq} (hA : AllM X) (hA' : AllM X') {k s t : ℤ}
    (hst : ∀ j, s ≤ j → j ≤ t → X j = X' j) (_hks : s ≤ k) (_hkt : k ≤ t) {r : ℕ} {a b : ℝ} :
    fvl_A X k s t r a b ↔ fvl_A X' k s t r a b :=
  fvl_g_A_local hA hA' hst

/-- The locality hypothesis of the amplification lemma (`FV/LargeBlockAmp.lean`). -/
theorem fvl_g_a_Local (a b : ℝ) : fvl_a_Local (fvl_a_GA a b) :=
  fun _ _ _ _ _ _ hA hA' hst => fvl_g_A_local hA hA' hst

end FV
