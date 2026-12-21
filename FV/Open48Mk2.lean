import FV.TransferDefs
import FV.Resample

/-!
# FV result 48, item (3): elementary facts on the marks

* `fvp_k_flexMark_meas`: the discrete mark `X ↦ fvt_flexMark n X win` is measurable (it depends
  only on the coordinates `X_1, …, X_{2n}`).
* `fvp_k_markOf_mem`: every mark of a set of candidates inside an admissible window lies in the
  compact box `[0,1] × [0,1] × [0,2]` (this covers the dummy value `0`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

open Sheffield.Proved.IS in
/-- A function of the coordinates in a finite set `T` is measurable. -/
lemma fvp_k_meas_of_dep {β : Type*} [MeasurableSpace β] (T : Finset ℤ) (f : Seq → β)
    (h : ∀ X X' : Seq, (∀ i ∈ T, X i = X' i) → f X = f X') : Measurable f := by
  have e : f = (fun v => f (extT T v)) ∘ proj T := by
    funext X
    exact h X _ (fun i hi => (proj_extT T X i hi).symm)
  rw [e]
  exact (measurable_of_countable _).comp (measurable_proj T)

lemma fvp_k_phi_some_lt {X : Seq} {a b : ℤ} (hab : a < b) :
    phi X b = some a ↔ IsMatch X a b := by
  rw [fve_phi_eq_some]
  constructor
  · rintro (h | h)
    · exact absurd h.1 (by omega)
    · exact h
  · exact fun h => Or.inr h

lemma fvp_k_flexCand_congr {n : ℕ} {X X' : Seq}
    (h : ∀ i ∈ Finset.Icc (1 : ℤ) (2 * n), X i = X' i) :
    fvt_flexCand n X ⊆ fvt_flexCand n X' := by
  rintro c ⟨a, b, h1, hab, hb, hX, hphi, rfl⟩
  have hI : ∀ i, a ≤ i → i ≤ b → X i = X' i := fun i h2 h3 =>
    h i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  refine ⟨a, b, h1, hab, hb, by rw [← hI b hab.le le_rfl]; exact hX, ?_, ?_⟩
  · exact (fvp_k_phi_some_lt hab).2 (fve_isMatch_congr hI ((fvp_k_phi_some_lt hab).1 hphi))
  · rw [hI a le_rfl hab.le]

/-- **Measurability of the discrete marks.** -/
lemma fvp_k_flexMark_meas (n : ℕ) (win : ℝ × ℝ × ℝ) :
    Measurable fun X : Seq => fvt_flexMark n X win := by
  refine fvp_k_meas_of_dep (Finset.Icc (1 : ℤ) (2 * n)) _ fun X X' h => ?_
  have e : fvt_flexCand n X = fvt_flexCand n X' :=
    (fvp_k_flexCand_congr h).antisymm (fvp_k_flexCand_congr fun i hi => (h i hi).symm)
  simp only [fvt_flexMark, e]

/-- The compact box containing all marks. -/
def fvp_k_box : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2)

lemma fvp_k_box_compact : IsCompact fvp_k_box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma fvp_k_markOf_mem {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) {C : Set (ℝ × ℝ × ℝ)}
    (hC : ∀ c ∈ C, fvt_inWin win c) : fvt_markOf C ∈ fvp_k_box := by
  obtain ⟨h0, h1, h2, h3⟩ := hw
  unfold fvt_markOf
  by_cases hne : C.Nonempty
  · simp only [hne, ↓reduceIte]
    obtain ⟨c, hc⟩ := hne
    have hs : ∀ y ∈ Prod.fst '' C, win.1 ≤ y ∧ y ≤ win.2.2 := by
      rintro _ ⟨d, hd, rfl⟩; have := hC d hd; exact ⟨this.1.le, this.2.1⟩
    have ht : ∀ y ∈ (fun c : ℝ × ℝ × ℝ => c.2.1) '' C, win.2.2 ≤ y ∧ y ≤ win.2.1 := by
      rintro _ ⟨d, hd, rfl⟩; have := hC d hd; exact ⟨this.2.2.1, this.2.2.2.le⟩
    have hsn : (Prod.fst '' C).Nonempty := ⟨_, c, hc, rfl⟩
    have htn : ((fun c : ℝ × ℝ × ℝ => c.2.1) '' C).Nonempty := ⟨_, c, hc, rfl⟩
    have hsI : win.1 ≤ sInf (Prod.fst '' C) := le_csInf hsn fun y hy => (hs y hy).1
    have hsS : sInf (Prod.fst '' C) ≤ win.2.2 :=
      (csInf_le ⟨win.1, fun y hy => (hs y hy).1⟩ ⟨c, hc, rfl⟩).trans (hs _ ⟨c, hc, rfl⟩).2
    have htS : sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' C) ≤ win.2.1 :=
      csSup_le htn fun y hy => (ht y hy).2
    have htI : win.2.2 ≤ sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' C) :=
      (ht _ ⟨c, hc, rfl⟩).1.trans
        (le_csSup ⟨win.2.1, fun y hy => (ht y hy).2⟩ ⟨c, hc, rfl⟩)
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    show (if _ then (1:ℝ) else 2) ∈ Icc (0:ℝ) 2
    split_ifs <;> constructor <;> norm_num
  · simp only [hne, ↓reduceIte]
    simp only [fvp_k_box, mem_prod, mem_Icc]
    refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_two⟩

lemma fvp_k_flexMark_mem (n : ℕ) (X : Seq) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) :
    fvt_flexMark n X win ∈ fvp_k_box :=
  fvp_k_markOf_mem hw fun _ hc => hc.1

lemma fvp_k_contMark_mem (w : fvx_E 1) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) :
    fvt_contMark w win ∈ fvp_k_box :=
  fvp_k_markOf_mem hw fun _ hc => hc.1

end FV
