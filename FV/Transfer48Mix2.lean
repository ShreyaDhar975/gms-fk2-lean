import FV.Transfer48Mix1
import FV.LargeBlockTransfer0

/-!
# FV result 48, mixture step (part 2): the good event `G_{n,q}`

* `fvu_G_spec`: on `G_{n,q}`, `ι = b`, `a₀ = b - M ≥ 1`, `2n ≤ M + r_n`, the shifted word lies in
  `ℰ_M^l` and `a' M^{ξ/2} ≤ l ≤ a'^{-1} M^{ξ/2}`.
* `fvu_piece_inv`: the pieces `G ∩ {b, M, l fixed}` are invariant under replacing the interior
  word `X_{a₀} ⋯ X_{b-1}` by any word satisfying `Ĥ E^l` and the `ℰ_M^l` condition.
* measurability of `G`, of the pieces, and of `fvu_V`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.IS (DepOn)
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## The selected index -/

lemma fvu_iota_bdd (N r : ℕ) (a : ℝ) (X : Seq) : BddAbove {i : ℕ | fvl_iotaOK N r a X i} :=
  ⟨N, fun _ hi => hi.2.1⟩

lemma fvu_iota_mem {N r : ℕ} {a : ℝ} {X : Seq} (hpos : 0 < fvl_iota N r a X) :
    fvl_iotaOK N r a X (fvl_iota N r a X) := by
  have hne : {i : ℕ | fvl_iotaOK N r a X i}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    unfold fvl_iota at hpos
    rw [he] at hpos
    simp at hpos
  exact Nat.sSup_mem hne (fvu_iota_bdd N r a X)

lemma fvu_empty_iff {n : ℕ} {X : Seq} : X ∈ GMS.FK2.EmptyEvent n ↔ fvl_closed (2 * n) X := by
  simp only [GMS.FK2.EmptyEvent, fvl_closed, Set.mem_ofPred_eq]
  push_cast
  rfl

/-- The data of the selected interval on `G_{n,q}` (in the hat word). -/
lemma fvu_G_data {n : ℕ} {ξ a ε a' : ℝ} {X : Seq} (hX : X ∈ fvu_G n ξ a ε a') :
    fvl_iotaOK (2 * n) (fvu_r ξ n) a X (fvu_b n ξ a X) ∧
      1 ≤ mOf (fvl_hat (2 * n) X) (fvu_b n ξ a X) ∧
      mOf (fvl_hat (2 * n) X) (fvu_b n ξ a X) < (fvu_b n ξ a X : ℤ) ∧
      ((fvu_M n ξ a X : ℕ) : ℤ) = (fvu_b n ξ a X : ℤ) - mOf (fvl_hat (2 * n) X) (fvu_b n ξ a X) := by
  have hok := fvu_iota_mem hX.2.1
  have hcl : fvl_closed (2 * n) X := fvu_empty_iff.1 hX.1
  have h1 := (fvl_t_ft hcl hok.2.2.1).1
  have h2 := hok.2.2.1.lt
  refine ⟨hok, h1, h2, ?_⟩
  simp only [fvu_M, fvl_m, fvu_b]
  omega

/-- **(A)** The properties of the selected interval on `G_{n,q}`. -/
theorem fvu_G_spec {n : ℕ} {ξ a ε a' : ℝ} {X : Seq} (hn : 1 ≤ n) (hX : X ∈ fvu_G n ξ a ε a') :
    fvu_M n ξ a X + 1 ≤ fvu_b n ξ a X ∧ fvu_b n ξ a X ≤ 2 * n ∧
      2 * n ≤ fvu_M n ξ a X + fvu_r ξ n ∧
      shiftBy (fvu_b n ξ a X : ℤ) X ∈
        fve_E ξ ε (fvu_M n ξ a X) (fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X)) ∧
      a' * (fvu_M n ξ a X : ℝ) ^ (ξ / 2) ≤ fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X) ∧
      (fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X) : ℝ) ≤ (fvu_M n ξ a X : ℝ) ^ (ξ / 2) / a' := by
  have _hn := hn
  obtain ⟨hok, h1, h2, hM⟩ := fvu_G_data hX
  have hb2 := hok.2.1
  have hr := hok.2.2.2.2.1
  obtain ⟨-, hE, hl1, hl2⟩ := hX.2
  refine ⟨by omega, hb2, ?_, ?_, hl1, hl2⟩
  · have : ((2 * n : ℕ) : ℤ) ≤ ((fvu_M n ξ a X : ℕ) : ℤ) + (fvu_r ξ n : ℤ) := by
      rw [hM]; push_cast at hr ⊢; simp only [fvu_b] at hr ⊢; omega
    omega
  · have hM1 : 1 ≤ fvu_M n ξ a X := by omega
    have e : fvl_Eml ξ ε (fvu_M n ξ a X) (fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X)) =
        fve_E ξ ε (fvu_M n ξ a X) (fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X)) := rfl
    have hE' : shiftBy (fvu_b n ξ a X : ℤ) (fvl_hat (2 * n) X) ∈
        fve_E ξ ε (fvu_M n ξ a X) (fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X)) := by
      rw [← e]; exact hE
    refine (fvu_E_dep ξ ε hM1 _ _ _ (fun i hi => ?_)).1 hE'
    simp only [Finset.mem_Icc] at hi
    simp only [shiftBy]
    exact fvl_r_hat_agree X (by omega) (by push_cast; omega)

/-! ## Exterior invariance of the selection data -/

/-- The symmetric hypotheses of `er_exterior`. -/
def fvu_Rep (Y Y' : Seq) (a0 b : ℤ) (l : ℕ) : Prop :=
  a0 < b ∧ Y b = .flex ∧ (∀ i, (i < a0 ∨ b ≤ i) → Y' i = Y i) ∧
    HatE l (segment Y a0 (b - 1)) ∧ HatE l (segment Y' a0 (b - 1))

lemma fvu_Rep.swap {Y Y' : Seq} {a0 b : ℤ} {l : ℕ} (h : fvu_Rep Y Y' a0 b l) :
    fvu_Rep Y' Y a0 b l :=
  ⟨h.1, (h.2.2.1 b (Or.inr le_rfl)).trans h.2.1, fun i hi => (h.2.2.1 i hi).symm, h.2.2.2.2,
    h.2.2.2.1⟩

section Rep

variable {Y Y' : Seq} {a0 b : ℤ} {l : ℕ}

lemma fvu_Rep.mat (h : fvu_Rep Y Y' a0 b l) {j : ℤ} (hj : b ≤ j) (m : ℤ) :
    IsMatch Y' m j ↔ IsMatch Y m j :=
  (er_exterior h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2.2.2.2.2.1 m j (Or.inr hj)

lemma fvu_Rep.mof (h : fvu_Rep Y Y' a0 b l) {j : ℤ} (hj : b ≤ j) : mOf Y' j = mOf Y j := by
  by_cases hm : ∃ m, IsMatch Y m j
  · obtain ⟨m, hm⟩ := hm
    rw [mOf_eq hm, mOf_eq ((h.mat hj m).2 hm)]
  · have hm' : ¬ ∃ m, IsMatch Y' m j := fun ⟨m, h'⟩ => hm ⟨m, (h.mat hj m).1 h'⟩
    unfold GMS.LP.mOf; rw [dif_neg hm, dif_neg hm']

lemma fvu_Rep.sym (h : fvu_Rep Y Y' a0 b l) {j : ℤ} (hj : b ≤ j) :
    Y' (mOf Y j) = Y (mOf Y j) ∧ window Y' (mOf Y j) j = window Y (mOf Y j) j := by
  by_cases hm : ∃ m, IsMatch Y m j
  · obtain ⟨m, hm⟩ := hm
    rw [mOf_eq hm]
    exact (er_exterior h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2.2.2.2.2.2.1 m j (Or.inr hj) hm
  · have e : mOf Y j = j := by unfold GMS.LP.mOf; rw [dif_neg hm]
    rw [e]
    have hY : Y' j = Y j := h.2.2.1 j (Or.inr hj)
    exact ⟨hY, window_congr (fun k hk1 hk2 => by rw [show k = j by omega]; exact hY) le_rfl⟩

lemma fvu_Rep.ft (h : fvu_Rep Y Y' a0 b l) {j : ℤ} (hj : b ≤ j) : IsFT Y j → IsFT Y' j :=
  fun ⟨h1, m, hm⟩ => ⟨(h.2.2.1 j (Or.inr hj)).trans h1, m, (h.mat hj m).2 hm⟩

lemma fvu_Rep.fd (h : fvu_Rep Y Y' a0 b l) {j : ℤ} (hj : b ≤ j) : fdir Y' j = fdir Y j := by
  unfold GMS.LP.fdir GMS.LP.btype; rw [h.mof hj, (h.sym hj).1]

lemma fvu_Rep.el (h : fvu_Rep Y Y' a0 b l) {j : ℤ} (hj : b ≤ j) :
    fvl_ell Y' j = fvl_ell Y j := by
  unfold fvl_ell; rw [h.mof hj, (h.sym hj).2]

end Rep

/-- `fvl_iotaOK` as a predicate on the (hat) word. -/
def fvu_okY (N r : ℕ) (a : ℝ) (Y : Seq) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ N ∧ IsFT Y i ∧ fdir Y i = .H ∧
    (N : ℤ) ≤ ((i : ℤ) - mOf Y i) + r ∧
    fvl_qual r a (fvl_ell Y i + 1) ∧
    ∃ j, fvl_firstUp Y i j ∧ fdir Y j = .C

lemma fvu_okY_imp {Y Y' : Seq} {a0 b : ℤ} {l : ℕ} (h : fvu_Rep Y Y' a0 b l) {N r : ℕ} {a : ℝ}
    {i : ℕ} (hi : b ≤ i) (hY : fvu_okY N r a Y i) : fvu_okY N r a Y' i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, j, ⟨hj1, hj2, hj3, hj4⟩, hj5⟩ := hY
  have hbj : b ≤ j := by omega
  refine ⟨h1, h2, h.ft hi h3, by rw [h.fd hi]; exact h4, by rw [h.mof hi]; exact h5,
    by rw [h.el hi]; exact h6, j, ⟨h.ft hbj hj1, hj2, by rw [h.mof hbj, h.mof hi]; exact hj3,
    fun j' hj'1 hj'2 hj'3 => ?_⟩, by rw [h.fd hbj]; exact hj5⟩
  have hbj' : b ≤ j' := by omega
  exact hj4 j' (h.swap.ft hbj' hj'1) hj'2 (by rw [← h.mof hbj', ← h.mof hi]; exact hj'3)

lemma fvu_okY_iff {Y Y' : Seq} {a0 b : ℤ} {l : ℕ} (h : fvu_Rep Y Y' a0 b l) {N r : ℕ} {a : ℝ}
    {i : ℕ} (hi : b ≤ i) : fvu_okY N r a Y' i ↔ fvu_okY N r a Y i :=
  ⟨fvu_okY_imp h.swap hi, fvu_okY_imp h hi⟩

/-! ## The pieces of `G` -/

/-- The piece of `G_{n,q}` with selected index `b`, block length `M` and boundary length `l`. -/
def fvu_piece (n : ℕ) (ξ a ε a' : ℝ) (b M l : ℕ) : Set Seq :=
  fvu_G n ξ a ε a' ∩
    {X | fvu_b n ξ a X = b ∧ fvu_M n ξ a X = M ∧ fvl_ell (fvl_hat (2 * n) X) b = l}

lemma fvu_hat_ext {n : ℕ} {X X' : Seq} {a0 b : ℤ}
    (hext : ∀ i, (i < a0 ∨ b ≤ i) → X' i = X i) :
    ∀ i, (i < a0 ∨ b ≤ i) → fvl_hat (2 * n) X' i = fvl_hat (2 * n) X i := by
  intro i hi
  unfold fvl_hat
  split_ifs
  · exact hext i hi
  · rfl

/-- On a piece: the hat interior satisfies `Ĥ E^l`, with `a₀ = b - M`. -/
lemma fvu_piece_hatE {n : ℕ} {ξ a ε a' : ℝ} {b M l : ℕ} {X : Seq}
    (hX : X ∈ fvu_piece n ξ a ε a' b M l) :
    mOf (fvl_hat (2 * n) X) b = (b : ℤ) - M ∧ 1 ≤ (b : ℤ) - M ∧ 1 ≤ M ∧ b ≤ 2 * n ∧
      fvl_hat (2 * n) X b = .flex ∧
      HatE l (segment (fvl_hat (2 * n) X) ((b : ℤ) - M) (b - 1)) ∧
      HatE l (segment X ((b : ℤ) - M) (b - 1)) := by
  obtain ⟨hG, hb, hM, hl⟩ := hX
  obtain ⟨hok, h1, h2, hMe⟩ := fvu_G_data hG
  rw [hb] at hok h1 h2 hMe
  rw [hM] at hMe
  have ha0 : mOf (fvl_hat (2 * n) X) b = (b : ℤ) - M := by omega
  have hb2 := hok.2.1
  have hm : IsMatch (fvl_hat (2 * n) X) ((b : ℤ) - M) b := by rw [← ha0]; exact hok.2.2.1.match
  have hH : (fvl_hat (2 * n) X) ((b : ℤ) - M) = .burger .H := by
    obtain ⟨β, hβ⟩ := fve_isMatch_left_burger hm
    have h4 := hok.2.2.2.1
    unfold GMS.LP.fdir GMS.LP.btype at h4
    rw [ha0, hβ] at h4
    rw [hβ]; exact congrArg _ h4
  obtain ⟨hv, hc⟩ := hatE_of_isMatch hm hH hok.2.2.1.1
  have hlen : (window (fvl_hat (2 * n) X) ((b : ℤ) - M) b).length = l := by
    rw [← hl]
    unfold fvl_ell
    rw [ha0]
    conv_rhs => rw [hc]
    simp
  rw [hlen] at hv
  refine ⟨ha0, by omega, by omega, hb2, hok.2.2.1.1, hv, ?_⟩
  rwa [fve_segment_congr (X := (fvl_hat (2 * n) X)) (X' := X) (fun i hi1 hi2 =>
    fvl_r_hat_agree X (by omega) (by push_cast; omega))] at hv

/-- **Invariance of the pieces** under interior replacement. -/
theorem fvu_piece_inv {n : ℕ} {ξ a ε a' : ℝ} {b M l : ℕ} {X X' : Seq}
    (hX : X ∈ fvu_piece n ξ a ε a' b M l)
    (hext : ∀ i, (i < (b : ℤ) - M ∨ (b : ℤ) ≤ i) → X' i = X i)
    (hv' : HatE l (segment X' ((b : ℤ) - M) (b - 1)))
    (hE' : shiftBy (b : ℤ) X' ∈ fve_E ξ ε M l) : X' ∈ fvu_piece n ξ a ε a' b M l := by
  obtain ⟨ha0, ha1, hM1, hb2, hYb, hvY, hvX⟩ := fvu_piece_hatE hX
  obtain ⟨⟨hEn, hLB⟩, hb, hM, hl⟩ := hX
  have hagree : ∀ Z : Seq, ∀ i, (b : ℤ) - M ≤ i → i ≤ b - 1 → fvl_hat (2 * n) Z i = Z i :=
    fun Z i h1 h2 => fvl_r_hat_agree Z (by omega) (by push_cast; omega)
  have hvY' : HatE l (segment (fvl_hat (2 * n) X') ((b : ℤ) - M) (b - 1)) := by
    rwa [fve_segment_congr (X := (fvl_hat (2 * n) X')) (X' := X') (fun i h1 h2 => hagree X' i h1 h2)]
  have hR : fvu_Rep (fvl_hat (2 * n) X) (fvl_hat (2 * n) X') ((b : ℤ) - M) b l :=
    ⟨by omega, hYb, fvu_hat_ext hext, hvY, hvY'⟩
  have hEn' : X' ∈ GMS.FK2.EmptyEvent n :=
    emptyEvent_invariant (by omega) (by omega) (by omega) X X' hext hvX hv' hEn
  -- the selected index is unchanged
  have hokX : fvl_iotaOK (2 * n) (fvu_r ξ n) a X b := by
    have := fvu_iota_mem hLB.1; unfold fvu_b at hb; rw [hb] at this; exact this
  have hokX' : fvl_iotaOK (2 * n) (fvu_r ξ n) a X' b :=
    (fvu_okY_iff hR (le_refl (b : ℤ))).2 hokX
  have hiota : fvl_iota (2 * n) (fvu_r ξ n) a X' = b := by
    apply le_antisymm _ (le_csSup (fvu_iota_bdd _ _ _ _) hokX')
    apply csSup_le ⟨b, hokX'⟩
    intro i hi
    by_contra hlt
    push Not at hlt
    have h1 : fvl_iotaOK (2 * n) (fvu_r ξ n) a X i :=
      (fvu_okY_iff hR (by exact_mod_cast hlt.le)).1 hi
    have h2 : i ≤ fvl_iota (2 * n) (fvu_r ξ n) a X := le_csSup (fvu_iota_bdd _ _ _ _) h1
    unfold fvu_b at hb
    omega
  have hmOf : mOf (fvl_hat (2 * n) X') b = mOf (fvl_hat (2 * n) X) b := hR.mof le_rfl
  have hM' : fvl_m (2 * n) X' b = M := by
    have hbX : fvl_iota (2 * n) (fvu_r ξ n) a X = b := hb
    rw [← hM]; unfold fvu_M fvu_b fvl_m; rw [hbX, hmOf]
  have hl' : fvl_ell (fvl_hat (2 * n) X') b = l := by rw [hR.el le_rfl]; exact hl
  have hbX : fvl_iota (2 * n) (fvu_r ξ n) a X = b := hb
  have hMX : fvl_m (2 * n) X b = M := by rw [← hM]; unfold fvu_M fvu_b; rw [hbX]
  refine ⟨⟨hEn', ?_⟩, hiota, by unfold fvu_M fvu_b; rw [hiota]; exact hM', hl'⟩
  show fvl_LB (2 * n) (fvu_r ξ n) a ε ξ a' X'
  unfold fvl_LB
  rw [hiota, hM', hl']
  obtain ⟨-, -, hl1, hl2⟩ := hLB
  rw [hbX, hMX] at hl1 hl2
  refine ⟨by omega, ?_, by rw [hl] at hl1; exact hl1, by rw [hl] at hl2; exact hl2⟩
  refine (fvu_E_dep ξ ε hM1 l _ _ (fun i hi => ?_)).2 hE'
  simp only [Finset.mem_Icc] at hi
  simp only [shiftBy]
  exact hagree X' (i + b) (by omega) (by omega)

/-! ## Measurability -/

lemma fvu_hat_congr {N : ℕ} {X X' : Seq} (h : ∀ i ∈ Finset.Icc (1 : ℤ) N, X i = X' i) :
    fvl_hat N X = fvl_hat N X' := by
  funext k
  unfold fvl_hat
  split_ifs with hk
  · exact h k (Finset.mem_Icc.2 hk)
  · rfl

lemma fvu_iota_congr {N r : ℕ} {a : ℝ} {X X' : Seq} (h : fvl_hat N X = fvl_hat N X') :
    fvl_iota N r a X = fvl_iota N r a X' := by
  unfold fvl_iota fvl_iotaOK; rw [h]

lemma fvu_m_congr {N : ℕ} {X X' : Seq} (h : fvl_hat N X = fvl_hat N X') (i : ℕ) :
    fvl_m N X i = fvl_m N X' i := by
  unfold fvl_m; rw [h]

lemma fvu_b_congr {n : ℕ} {ξ a : ℝ} {X X' : Seq} (h : fvl_hat (2 * n) X = fvl_hat (2 * n) X') :
    fvu_b n ξ a X = fvu_b n ξ a X' := by
  unfold fvu_b; exact fvu_iota_congr h

lemma fvu_M_congr {n : ℕ} {ξ a : ℝ} {X X' : Seq} (h : fvl_hat (2 * n) X = fvl_hat (2 * n) X') :
    fvu_M n ξ a X = fvu_M n ξ a X' := by
  unfold fvu_M; rw [fvu_b_congr h, fvu_m_congr h]

lemma fvu_hat_meas {N : ℕ} {P : Seq → Prop}
    (hP : ∀ X X', fvl_hat N X = fvl_hat N X' → (P X ↔ P X')) : MeasurableSet {X | P X} :=
  IS.DepOn.measurableSet (T := Finset.Icc (1 : ℤ) N) fun X X' h => hP X X' (fvu_hat_congr h)

lemma fvu_G_hat {n : ℕ} {ξ a ε a' : ℝ} {X X' : Seq}
    (h : fvl_hat (2 * n) X = fvl_hat (2 * n) X') :
    X ∈ fvu_G n ξ a ε a' ↔ X' ∈ fvu_G n ξ a ε a' := by
  have e1 : X ∈ GMS.FK2.EmptyEvent n ↔ X' ∈ GMS.FK2.EmptyEvent n := by
    rw [fvu_empty_iff, fvu_empty_iff, ← fvl_closed_hat, h, fvl_closed_hat]
  have e2 : fvl_LB (2 * n) (fvu_r ξ n) a ε ξ a' X ↔ fvl_LB (2 * n) (fvu_r ξ n) a ε ξ a' X' := by
    unfold fvl_LB; rw [fvu_iota_congr h, fvu_m_congr h, h]
  exact and_congr e1 e2

/-- **(B)** `G_{n,q}` is measurable. -/
theorem fvu_G_meas (n : ℕ) (ξ a ε a' : ℝ) : MeasurableSet (fvu_G n ξ a ε a') :=
  fvu_hat_meas (N := 2 * n) (P := fun X => X ∈ fvu_G n ξ a ε a') fun _ _ h => fvu_G_hat h

lemma fvu_piece_meas (n : ℕ) (ξ a ε a' : ℝ) (b M l : ℕ) :
    MeasurableSet (fvu_piece n ξ a ε a' b M l) := by
  refine (fvu_G_meas n ξ a ε a').inter (fvu_hat_meas (N := 2 * n) fun X X' h => ?_)
  rw [fvu_b_congr h, fvu_M_congr h, h]

lemma fvu_bM_meas (n : ℕ) (ξ a : ℝ) :
    Measurable fun X => (fvu_b n ξ a X, fvu_M n ξ a X) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun X => (fvu_b n ξ a X, fvu_M n ξ a X)) ⁻¹' {k} =
      {X | fvu_b n ξ a X = k.1 ∧ fvu_M n ξ a X = k.2} := by
    ext X; simp [Prod.ext_iff]
  rw [this]
  refine fvu_hat_meas (N := 2 * n) fun X X' h => ?_
  rw [fvu_b_congr h, fvu_M_congr h]

/-- **(B)** `fvu_V` is measurable. -/
theorem fvu_V_meas (n : ℕ) (ξ a : ℝ) : Measurable (fvu_V n ξ a) := by
  let F : Seq × (ℕ × ℕ) → fvx_E 1 := fun z => fvt_B z.2.2 (shiftBy (z.2.1 : ℤ) z.1)
  have hF : Measurable F := measurable_from_prod_countable_left fun k => by
    show Measurable fun X : Seq => fvt_B k.2 (shiftBy (k.1 : ℤ) X)
    exact (fvu_B_meas k.2).comp (measurable_pi_iff.2 fun i => measurable_pi_apply (i + (k.1 : ℤ)))
  have e : fvu_V n ξ a = F ∘ (fun X => (X, (fvu_b n ξ a X, fvu_M n ξ a X))) := by
    funext X; rfl
  rw [e]
  exact hF.comp (measurable_id.prodMk (fvu_bM_meas n ξ a))

/-- **(B)** `fvt_B M` is measurable. -/
theorem fvt_B_meas (M : ℕ) : Measurable (fvt_B M) := fvu_B_meas M

end FV
