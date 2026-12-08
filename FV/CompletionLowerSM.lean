import FV.CompletionLowerList

/-!
# FV result 31 (`prop:lc-lower`): strong Markov concatenation of fresh blocks

`fve_W_sm`: if `A ∩ {τ = t}` is determined by `X_{−t}⋯X_{−1}` for every `t`, and the fresh word
`θ^{−τ}X` is asked to lie in an event `B(w)` depending on the observed word `w = X_{−τ}⋯X_{−1}`,
with `μ(B(w)) ≥ β` for every observed `w` on `A`, then the probability is at least `β μ(A)`.
This is the product structure of `mu p` over disjoint index sets (via `fvd_R_indep`).
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal

noncomputable section

namespace FV

/-- **Strong Markov lower bound** for a stopping time and a word-dependent fresh event. -/
theorem fve_W_sm (p : unitInterval) {A : Set Seq} {τ : Seq → ℕ}
    (hA : ∀ t : ℕ, DepOn (Finset.Icc (-(t : ℤ)) (-1)) (A ∩ {X | τ X = t}))
    (B : List Sym → Set Seq) (hBm : ∀ w, MeasurableSet (B w)) (hBd : ∀ w, fvd_R_NegDep (B w))
    (β : ℝ≥0∞) (hβ : ∀ X ∈ A, β ≤ mu p (B (segment X (-(τ X : ℤ)) (-1)))) :
    β * mu p A ≤
      mu p {X | X ∈ A ∧ shiftBy (-(τ X : ℤ)) X ∈ B (segment X (-(τ X : ℤ)) (-1))} := by
  set Aw : List Sym → Set Seq := fun w => fvd_R_Ew A τ w with hAw
  have hAw_eq : ∀ w, Aw w = (A ∩ {X | τ X = w.length}) ∩
      {X | segment X (-(w.length : ℤ)) (-1) = w} := by
    intro w; ext X
    simp only [hAw, fvd_R_Ew, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hn : τ X = w.length := by rw [← h2, fvd_R_segment_length]
      exact ⟨⟨h1, hn⟩, by rw [← hn]; exact h2⟩
    · rintro ⟨⟨h1, hn⟩, h2⟩; exact ⟨h1, by rw [hn]; exact h2⟩
  have hdep : ∀ w, DepOn (Finset.Icc (-(w.length : ℤ)) (-1)) (Aw w) := fun w => by
    rw [hAw_eq]; exact GMS.FK2.depOn_inter' (hA _) (fvd_R_segDep w)
  set piece : List Sym → Set Seq := fun w => Aw w ∩ shiftBy (-(w.length : ℤ)) ⁻¹' B w
  have hpiece : ∀ w, mu p (piece w) = mu p (Aw w) * mu p (B w) := fun w =>
    fvd_R_indep p w.length (hdep w) (hBm w) (hBd w)
  have hsub : (⋃ w, piece w) ⊆
      {X | X ∈ A ∧ shiftBy (-(τ X : ℤ)) X ∈ B (segment X (-(τ X : ℤ)) (-1))} := by
    intro X hX
    obtain ⟨w, ⟨hX1, hX2⟩, hX3⟩ := Set.mem_iUnion.1 hX
    have hn : τ X = w.length := by rw [← hX2, fvd_R_segment_length]
    refine ⟨hX1, ?_⟩
    rw [hX2, hn]; exact hX3
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro w w' hww'
    exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (fvd_R_Ew_disjoint A τ hww')
  have hmeasP : ∀ w, MeasurableSet (piece w) := fun w =>
    (hdep w).measurableSet.inter ((Sheffield.Proved.VC.mp_shiftBy p _).measurable (hBm w))
  have hdisjA : Pairwise (Function.onFun Disjoint Aw) := fvd_R_Ew_disjoint A τ
  have hA_eq : A = ⋃ w, Aw w := by
    have := fvd_R_iUnion_Ew (E := A) (A := A) τ subset_rfl
    rw [this]; ext X; simp only [Set.mem_iUnion, Set.mem_inter_iff, hAw, fvd_R_Ew]
    constructor
    · rintro ⟨w, h1, h2⟩; exact ⟨w, h2⟩
    · rintro ⟨w, h2⟩; exact ⟨w, h2.1, h2⟩
  calc β * mu p A = ∑' w, β * mu p (Aw w) := by
        conv_lhs => rw [hA_eq]
        rw [measure_iUnion hdisjA fun w => (hdep w).measurableSet, ENNReal.tsum_mul_left]
    _ ≤ ∑' w, mu p (piece w) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [hpiece, mul_comm]
        rcases (Aw w).eq_empty_or_nonempty with h | ⟨X, hX⟩
        · simp [h]
        · gcongr
          have hb := hβ X hX.1
          have h2 := hX.2
          rwa [h2] at hb
    _ = mu p (⋃ w, piece w) := (measure_iUnion hdisj hmeasP).symm
    _ ≤ _ := measure_mono hsub

/-- Composition of stopping-time events: `A` at `τ`, then a fresh event `G` at `σ`. -/
lemma fve_W_comp {A G : Set Seq} {τ σ : Seq → ℕ}
    (hA : ∀ t : ℕ, DepOn (Finset.Icc (-(t : ℤ)) (-1)) (A ∩ {X | τ X = t}))
    (hG : ∀ t : ℕ, DepOn (Finset.Icc (-(t : ℤ)) (-1)) (G ∩ {X | σ X = t})) (t : ℕ) :
    DepOn (Finset.Icc (-(t : ℤ)) (-1))
      ({X | X ∈ A ∧ shiftBy (-(τ X : ℤ)) X ∈ G} ∩
        {X | τ X + σ (shiftBy (-(τ X : ℤ)) X) = t}) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(t : ℤ)) (-1), X i = X' i) →
      X ∈ ({X | X ∈ A ∧ shiftBy (-(τ X : ℤ)) X ∈ G} ∩
        {X | τ X + σ (shiftBy (-(τ X : ℤ)) X) = t}) →
      X' ∈ ({X | X ∈ A ∧ shiftBy (-(τ X : ℤ)) X ∈ G} ∩
        {X | τ X + σ (shiftBy (-(τ X : ℤ)) X) = t}) := by
    rintro X X' h ⟨⟨hXA, hXG⟩, hXt⟩
    simp only [Set.mem_ofPred_eq] at hXt
    set s := τ X with hs
    have hst : s ≤ t := by omega
    have hA' : X' ∈ A ∩ {X | τ X = s} :=
      (hA s X X' fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)).1 ⟨hXA, rfl⟩
    have hτ' : τ X' = s := hA'.2
    have hagree : ∀ i ∈ Finset.Icc (-((t - s : ℕ) : ℤ)) (-1),
        shiftBy (-(s : ℤ)) X i = shiftBy (-(s : ℤ)) X' i := by
      intro i hi
      simp only [shiftBy]
      exact h _ (by simp only [Finset.mem_Icc] at hi ⊢; omega)
    have hG' := (hG (t - s) _ _ hagree).1 ⟨hXG, by simp only [Set.mem_ofPred_eq]; omega⟩
    refine ⟨⟨hA'.1, ?_⟩, ?_⟩
    · rw [hτ']; exact hG'.1
    · simp only [Set.mem_ofPred_eq]; rw [hτ']; have := hG'.2; simp only [Set.mem_ofPred_eq] at this
      omega
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

/-- The history event at the constant time `|x|`. -/
lemma fve_W_dep_S (x : List Sym) (t : ℕ) :
    DepOn (Finset.Icc (-(t : ℤ)) (-1)) (fve_S x ∩ {X | x.length = t}) := by
  by_cases ht : x.length = t
  · subst ht
    have : fve_S x ∩ {X : Seq | x.length = x.length} = fve_S x := by ext; simp
    rw [this]; exact fvd_R_segDep x
  · have : fve_S x ∩ {X : Seq | x.length = t} = ∅ := by ext; simp [ht]
    rw [this]; intro X X' _; simp

/-! ## Record events -/

/-- A hamburger-record event: `J_m^H` exists and `(J_m^H, L_m^H, N_C(X(−J_m^H,−1)))` satisfies `P`. -/
def fve_W_Rec (m : ℕ) (P : ℕ → ℤ → ℕ → Prop) : Set Seq :=
  {Y | 1 ≤ JH Y m ∧ P (JH Y m) (LH Y m) (NC Y (JH Y m))}

lemma fve_W_rec_congr {X X' : Seq} {m t : ℕ} (hJ : 1 ≤ JH X m) (ht : JH X m = t)
    (h : ∀ i ∈ Finset.Icc (-(t : ℤ)) (-1), X i = X' i) :
    JH X' m = t ∧ LH X' m = LH X m ∧ NC X' t = NC X t := by
  have h1 := fvd_R_JH_congr hJ ht h
  have hw : window X' (-(t : ℤ)) (-1) = window X (-(t : ℤ)) (-1) :=
    (fvd_R_window_congr h).symm
  refine ⟨h1, ?_, ?_⟩
  · unfold LH; rw [h1, ← ht, ← ht] at *; rw [hw]
  · unfold NC; rw [hw]

lemma fve_W_rec_dep (m : ℕ) (P : ℕ → ℤ → ℕ → Prop) (t : ℕ) :
    DepOn (Finset.Icc (-(t : ℤ)) (-1)) (fve_W_Rec m P ∩ {Y | JH Y m = t}) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(t : ℤ)) (-1), X i = X' i) →
      X ∈ fve_W_Rec m P ∩ {Y | JH Y m = t} → X' ∈ fve_W_Rec m P ∩ {Y | JH Y m = t} := by
    rintro X X' h ⟨⟨h1, hP⟩, ht⟩
    simp only [Set.mem_ofPred_eq] at ht
    obtain ⟨e1, e2, e3⟩ := fve_W_rec_congr h1 ht h
    refine ⟨⟨by omega, ?_⟩, e1⟩
    rw [e1, e2, e3]; rw [ht] at hP; exact hP
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma fve_W_rec_depN (m N : ℕ) (P : ℕ → ℤ → ℕ → Prop) (hP : ∀ j l c, P j l c → j ≤ N) :
    DepOn (Finset.Icc (-(N : ℤ)) (-1)) (fve_W_Rec m P) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(N : ℤ)) (-1), X i = X' i) →
      X ∈ fve_W_Rec m P → X' ∈ fve_W_Rec m P := by
    intro X X' h hX
    have hjN := hP _ _ _ hX.2
    exact ((fve_W_rec_dep m P (JH X m) X X' fun i hi =>
      h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)).1 ⟨hX, rfl⟩).1
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma fve_W_swap_dep {T : Finset ℤ} {A : Set Seq} (hA : DepOn T A) :
    DepOn T (swapSeq ⁻¹' A) := fun X X' h =>
  hA (swapSeq X) (swapSeq X') fun i hi => by simp only [swapSeq]; rw [h i hi]

/-- The cheeseburger-record version (via the type swap) of `fve_W_rec_dep`. -/
lemma fve_W_srec_dep (m : ℕ) (P : ℕ → ℤ → ℕ → Prop) (t : ℕ) :
    DepOn (Finset.Icc (-(t : ℤ)) (-1))
      (swapSeq ⁻¹' fve_W_Rec m P ∩ {Y | JH (swapSeq Y) m = t}) := by
  have := fve_W_swap_dep (fve_W_rec_dep m P t)
  exact this

lemma fve_W_negDep_of_depOn {N : ℕ} {A : Set Seq} (hA : DepOn (Finset.Icc (-(N : ℤ)) (-1)) A) :
    MeasurableSet A ∧ fvd_R_NegDep A := ⟨hA.measurableSet, fvd_R_depOn_negDep hA⟩

end FV
