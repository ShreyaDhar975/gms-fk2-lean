import FV.LargeBlockLocalDefs

/-!
# FV §10, Lemma 39 (`lem:lb-local`): translation covariance of the local loop event

All the word-level objects entering `fvl_A` (`IsMatch`, `φ = mOf`, `IsFT`, `fdir`, `φ_*`,
maximal bubbles, `I(o)`, `U`, `Ξ`, and the outer perimeter `fvc_outerLen`) are covariant under
the index shift `shiftBy c X = X(· + c)`. Consequently
`fvl_A (shiftBy c X) k s t r a b → fvl_A X (k + c) (s + c) (t + c) r a b` (`fvl_l_A_shift`),
and `fvl_A` is monotone in the interval `[s, t]` (`fvl_l_A_mono`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

variable (c : ℤ) (X : Seq)

lemma fvl_l_shift_apply (i : ℤ) : shiftBy c X i = X (i + c) := rfl

lemma fvl_l_isMatch (m i : ℤ) : IsMatch (shiftBy c X) m i ↔ IsMatch X (m + c) (i + c) :=
  Sheffield.Proved.VC.isMatch_shiftBy c X m i

lemma fvl_l_mOf (i : ℤ) : mOf (shiftBy c X) i = mOf X (i + c) - c := by
  by_cases h : ∃ m, IsMatch (shiftBy c X) m i
  · obtain ⟨m, hm⟩ := h
    rw [mOf_eq hm, mOf_eq ((fvl_l_isMatch c X m i).1 hm)]; ring
  · have h' : ¬ ∃ m, IsMatch X m (i + c) := by
      rintro ⟨m, hm⟩
      exact h ⟨m - c, (fvl_l_isMatch c X _ i).2 (by simpa using hm)⟩
    simp only [mOf, dif_neg h, dif_neg h']; ring

lemma fvl_l_IsFT (i : ℤ) : IsFT (shiftBy c X) i ↔ IsFT X (i + c) := by
  unfold IsFT
  rw [fvl_l_shift_apply]
  constructor
  · rintro ⟨h1, m, hm⟩; exact ⟨h1, m + c, (fvl_l_isMatch c X m i).1 hm⟩
  · rintro ⟨h1, m, hm⟩
    exact ⟨h1, m - c, (fvl_l_isMatch c X _ i).2 (by simpa using hm)⟩

lemma fvl_l_fdir (i : ℤ) : fdir (shiftBy c X) i = fdir X (i + c) := by
  unfold fdir btype
  rw [fvl_l_mOf, fvl_l_shift_apply, sub_add_cancel]

lemma fvl_l_window (a b : ℤ) : window (shiftBy c X) a b = window X (a + c) (b + c) :=
  Sheffield.Proved.VC.window_shiftBy c X a b

lemma fvl_l_Xi (i : ℤ) : fvc_Xi (shiftBy c X) i = fvc_Xi X (i + c) := by
  unfold fvc_Xi; rw [fvl_l_mOf, fvl_l_window, sub_add_cancel]

lemma fvl_l_outerOrders (i k : ℤ) :
    k ∈ outerOrders (shiftBy c X) i ↔ k + c ∈ outerOrders X (i + c) := by
  simp only [outerOrders, mem_setOf_eq, fvl_l_mOf]
  constructor
  · rintro ⟨h1, h2, ⟨m, hm⟩, h4⟩
    exact ⟨by omega, by omega, ⟨m + c, (fvl_l_isMatch c X m k).1 hm⟩, by omega⟩
  · rintro ⟨h1, h2, ⟨m, hm⟩, h4⟩
    exact ⟨by omega, by omega, ⟨m - c, (fvl_l_isMatch c X _ k).2 (by simpa using hm)⟩, by omega⟩

lemma fvl_l_outerOrders_eq (i : ℤ) :
    outerOrders (shiftBy c X) i = (fun k => k - c) '' outerOrders X (i + c) := by
  ext k
  rw [fvl_l_outerOrders]
  constructor
  · intro h; exact ⟨k + c, h, by ring⟩
  · rintro ⟨k', hk', rfl⟩; simpa using hk'

lemma fvl_l_outerOrders_bdd (i : ℤ) : BddAbove (outerOrders X i) :=
  ⟨i, fun _ hk => le_of_lt hk.2.1⟩

lemma fvl_l_phiStar (i : ℤ) : phiStar (shiftBy c X) i = phiStar X (i + c) - c := by
  unfold phiStar
  rw [fvl_l_outerOrders_eq]
  by_cases hne : (outerOrders X (i + c)).Nonempty
  · have hne' : ((fun k => k - c) '' outerOrders X (i + c)).Nonempty := hne.image _
    rw [dif_pos hne', dif_pos hne]
    have hs : sSup ((fun k => k - c) '' outerOrders X (i + c)) =
        sSup (outerOrders X (i + c)) - c := by
      have := (OrderIso.addRight (-c)).map_csSup' hne (fvl_l_outerOrders_bdd X (i + c))
      simp only [OrderIso.addRight_apply] at this
      rw [← sub_eq_add_neg] at this
      rw [this]
      simp only [sub_eq_add_neg]
    rw [hs, fvl_l_mOf, sub_add_cancel]
  · have hne' : ¬ ((fun k => k - c) '' outerOrders X (i + c)).Nonempty := by
      rwa [Set.image_nonempty]
    rw [dif_neg hne', dif_neg hne, fvl_l_mOf]

lemma fvl_l_IsMaxD (a b i : ℤ) :
    IsMaxD (shiftBy c X) a b i ↔ IsMaxD X (a + c) (b + c) (i + c) := by
  unfold IsMaxD
  simp only [fvl_l_IsFT, fvl_l_mOf]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by omega, by omega, ?_⟩
    rintro ⟨i', g1, g2, g3, g4, g5⟩
    exact h4 ⟨i' - c, by simpa using g1, by simp; omega, by omega, by simp; omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by omega, by omega, ?_⟩
    rintro ⟨i', g1, g2, g3, g4, g5⟩
    exact h4 ⟨i' + c, g1, by omega, by omega, by omega, by omega⟩

lemma fvl_l_InI (θ i : ℤ) : InI (shiftBy c X) θ i ↔ InI X (θ + c) (i + c) := by
  unfold InI
  rw [fvl_l_fdir, fvl_l_fdir, fvl_l_phiStar, fvl_l_mOf]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma fvl_l_mem_isetO (o i : ℤ) : i ∈ isetO (shiftBy c X) o ↔ i + c ∈ isetO X (o + c) := by
  simp only [isetO, maxSetO, Finset.mem_filter, Finset.mem_Ioo, fvl_l_mOf, fvl_l_IsMaxD,
    fvl_l_InI, sub_add_cancel]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩

lemma fvl_l_mem_U (o u : ℤ) : u ∈ fvc_U (shiftBy c X) o ↔ u + c ∈ fvc_U X (o + c) := by
  simp only [fvc_U, Finset.mem_filter, Finset.mem_Ioo, fvl_l_mOf, fvl_l_fdir, fvl_l_shift_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    refine ⟨⟨by omega, by omega⟩, h3, by omega, fun i hi => ?_⟩
    have := h5 (i - c) ((fvl_l_mem_isetO c X o _).2 (by simpa using hi))
    rw [sub_add_cancel] at this
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    refine ⟨⟨by omega, by omega⟩, h3, by omega, fun i hi => ?_⟩
    have := h5 (i + c) ((fvl_l_mem_isetO c X o _).1 hi)
    omega

lemma fvl_l_outerLen (o : ℤ) : fvc_outerLen (shiftBy c X) o = fvc_outerLen X (o + c) := by
  unfold fvc_outerLen
  have h1 : ∑ i ∈ isetO (shiftBy c X) o, (fvc_Xi (shiftBy c X) i + 1) =
      ∑ i ∈ isetO X (o + c), (fvc_Xi X i + 1) := by
    refine Finset.sum_nbij' (fun i => i + c) (fun i => i - c) ?_ ?_ ?_ ?_ ?_
    · intro i hi; exact (fvl_l_mem_isetO c X o i).1 hi
    · intro i hi; exact (fvl_l_mem_isetO c X o _).2 (by simpa using hi)
    · intro i _; simp
    · intro i _; simp
    · intro i _; rw [fvl_l_Xi]
  have h2 : (fvc_U (shiftBy c X) o).card = (fvc_U X (o + c)).card := by
    refine Finset.card_nbij' (fun i => i + c) (fun i => i - c) ?_ ?_ ?_ ?_
    · intro i hi; exact (fvl_l_mem_U c X o i).1 hi
    · intro i hi; exact (fvl_l_mem_U c X o _).2 (by simpa using hi)
    · intro i _; simp
    · intro i _; simp
  rw [h1, h2, fvl_l_mOf, fvl_l_window, sub_add_cancel]

/-! ### The chain at the marked edge -/

lemma fvl_l_ch (k i : ℤ) : fvl_ch (shiftBy c X) k i ↔ fvl_ch X (k + c) (i + c) := by
  unfold fvl_ch
  rw [fvl_l_IsFT, fvl_l_mOf]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩

lemma fvl_l_nxt (k i i' : ℤ) : fvl_nxt (shiftBy c X) k i i' ↔ fvl_nxt X (k + c) (i + c) (i' + c) := by
  unfold fvl_nxt
  simp only [fvl_l_ch]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by omega, fun j hj hij => ?_⟩
    have := h3 (j - c) (by simpa using hj) (by omega)
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, fun j hj hij => by have := h3 (j + c) hj (by omega); omega⟩

lemma fvl_l_sw (k ι θ : ℤ) : fvl_sw (shiftBy c X) k ι θ ↔ fvl_sw X (k + c) (ι + c) (θ + c) := by
  unfold fvl_sw
  rw [fvl_l_ch, fvl_l_nxt, fvl_l_fdir, fvl_l_fdir]

/-- **Translation covariance of `𝒜`.** -/
theorem fvl_l_A_shift {k s t : ℤ} {r : ℕ} {a b : ℝ} (h : fvl_A (shiftBy c X) k s t r a b) :
    fvl_A X (k + c) (s + c) (t + c) r a b := by
  obtain ⟨ι, θ, ι', θ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨ι + c, θ + c, ι' + c, θ' + c, (fvl_l_sw c X k ι θ).1 h1, ?_, ?_, ?_,
    (fvl_l_sw c X k ι' θ').1 h5, by omega, ?_, ?_, by omega, ?_⟩
  · rwa [← fvl_l_fdir]
  · rwa [← fvl_l_outerLen]
  · intro ι'' θ'' hs hlt hd
    have := h4 (ι'' - c) (θ'' - c) ((fvl_l_sw c X k _ _).2 (by simpa using hs)) (by omega)
      (by rw [fvl_l_fdir]; simpa using hd)
    rwa [fvl_l_outerLen, sub_add_cancel] at this
  · intro ι'' θ'' hs hlt
    have := h7 (ι'' - c) (θ'' - c) ((fvl_l_sw c X k _ _).2 (by simpa using hs)) (by omega)
    omega
  · rw [fvl_l_mOf] at h8; omega
  · rwa [← fvl_l_outerLen]

/-- `𝒜_k([s,t])` is monotone in the interval. -/
theorem fvl_l_A_mono {k s t s' t' : ℤ} {r : ℕ} {a b : ℝ} (h : fvl_A X k s t r a b)
    (hs : s' ≤ s) (ht : t ≤ t') : fvl_A X k s' t' r a b := by
  obtain ⟨ι, θ, ι', θ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨ι, θ, ι', θ', h1, h2, h3, h4, h5, h6, h7, hs.trans h8, h9.trans ht, h10⟩

end FV
