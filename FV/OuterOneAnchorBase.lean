import FV.OuterDefs
import FV.OuterRenewal
import GMSFK2.JHTails

/-!
# FV §6.2, word level (part 1): regeneration at the hamburger records

Source: `source/finite_volume_proof_reviewed.tex`, l.1917-2012 (the backward decorated forest,
`D_i`, `K_N`, `T_N`, the tails of `D_i`).

We verify, for the word `X ~ mu p` and `J_k = fvc_J X k` (`J_0 = 0`, `J_k = J_k^H`), the
hypotheses of the abstract renewal file `FV/OuterRenewal.lean`:

* `fvc_R_indep`: an event on `X_{-n}, …, X_{-1}` is independent of `θ^{-n} X ∈ E` whenever `E`
  only depends on the negative coordinates (`fvc_R_DepNeg`); with shift invariance this gives
  `fvc_R_split`: `P{J_k = n, θ^{-n} X ∈ E} = P{J_k = n} P(E)`.
* `fvc_R_gap_ae`: a.s. `J_k < J_{k+1}` and `J_{k+1} - J_k = J_1^H(θ^{-J_k} X)`
  (regeneration, GMSFK2 `JH_succ_iff`), hence the gap split `fvc_R_gap_split`.
* `fvc_R_D_tails`: `c N^{-1/2} ≤ P{J_1^H ≥ N}` and `P{J_1^H > x} ≤ C x^{-1/2}`, from
  `GMS.FK2.JH_tail` (GSII Lemma 2.1 in the paper; here with the hamburger records, by colour
  symmetry, see `FV/OuterDefs.lean`).
* `fvc_R_atoms_congr`: the backward atoms only depend on the negative coordinates.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)

noncomputable section

namespace FV

/-! ## Events depending on the negative coordinates only -/

/-- `E` only depends on `(X_i)_{i ≤ -1}`. -/
def fvc_R_DepNeg (E : Set Seq) : Prop :=
  ∀ X X' : Seq, (∀ i : ℤ, i ≤ -1 → X i = X' i) → (X ∈ E ↔ X' ∈ E)

/-- The σ-algebra of the coordinates in `U`. -/
abbrev fvc_R_sig (U : Set ℤ) : MeasurableSpace Seq :=
  ⨆ i ∈ U, MeasurableSpace.comap (fun X : Seq => X i) inferInstance

lemma fvc_R_meas_coord {U : Set ℤ} {i : ℤ} (hi : i ∈ U) :
    Measurable[fvc_R_sig U] (fun X : Seq => X i) :=
  (comap_measurable (fun X : Seq => X i)).mono
    (le_iSup₂ (f := fun i (_ : i ∈ U) => MeasurableSpace.comap (fun X : Seq => X i) inferInstance)
      i hi) le_rfl

/-- **Independence of the block `[-n,-1]` and the past before `-n`.** -/
lemma fvc_R_indep (p : unitInterval) (n : ℕ) {A E : Set Seq}
    (hA : DepOn (Finset.Icc (-(n : ℤ)) (-1)) A) (hE : MeasurableSet E) (hEn : fvc_R_DepNeg E) :
    mu p (A ∩ shiftBy (-(n : ℤ)) ⁻¹' E) = mu p A * mu p E := by
  have hi : iIndepFun (fun (i : ℤ) (X : Seq) => X i) (mu p) := by
    unfold mu
    exact iIndepFun_infinitePi (P := fun _ : ℤ => symLaw p) (X := fun _ => id)
      (fun _ => measurable_id)
  have hI := (iIndepFun_iff_iIndep _ _ _).1 hi
  set S : Set ℤ := ((Finset.Icc (-(n : ℤ)) (-1) : Finset ℤ) : Set ℤ) with hS
  set T : Set ℤ := {i : ℤ | i ≤ -(n : ℤ) - 1} with hT
  have hInd := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hI
    (S := S) (T := T) (by
      rw [Set.disjoint_left]; intro i h1 h2
      simp only [hS, hT, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq] at h1 h2; omega)
  rw [Indep_iff] at hInd
  have hproj : Measurable[fvc_R_sig S] (Sheffield.Proved.IS.proj (Finset.Icc (-(n : ℤ)) (-1))) := by
    let _ : MeasurableSpace Seq := fvc_R_sig S
    exact measurable_pi_iff.2 fun i => fvc_R_meas_coord (U := S) (by simp only [hS, Finset.mem_coe]; exact i.2)
  have hAm : MeasurableSet[fvc_R_sig S] A := by
    rw [hA.eq_preimage]; exact hproj (Set.to_countable _).measurableSet
  set g : Seq → Seq := fun X i => if i ≤ -1 then X (i + -(n : ℤ)) else Sym.flex with hg
  have hgm : Measurable[fvc_R_sig T] g := by
    let _ : MeasurableSpace Seq := fvc_R_sig T
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ≤ -1
    · simp only [hg, h, ite_true]
      exact fvc_R_meas_coord (U := T) (by simp only [hT, Set.mem_ofPred_eq]; omega)
    · simp only [hg, h, ite_false]; exact measurable_const
  have hpre : shiftBy (-(n : ℤ)) ⁻¹' E = g ⁻¹' E := by
    ext X
    exact hEn _ _ (fun i hi => by simp [hg, hi, shiftBy])
  have h1 := hInd A (g ⁻¹' E) hAm (hgm hE)
  rw [hpre, h1, ← hpre, (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage hE.nullMeasurableSet]

/-! ## Locality of the records and of the atoms -/

section congr
variable {X X' : Seq} (h : ∀ i : ℤ, i ≤ -1 → X i = X' i)
include h

lemma fvc_R_NH_congr (j : ℕ) : GMS.FK2.NH X j = GMS.FK2.NH X' j := by
  unfold GMS.FK2.NH
  rw [GMS.FK2.window_congr_Icc (X' := X') fun i hi => h i (Finset.mem_Icc.1 hi).2]

lemma fvc_R_JH_congr (m : ℕ) : GMS.FK2.JH X m = GMS.FK2.JH X' m := by
  have : ∀ j, GMS.FK2.NH X j = GMS.FK2.NH X' j := fvc_R_NH_congr h
  unfold GMS.FK2.JH; simp only [this]

lemma fvc_R_len_congr : fvd_A_len X = fvd_A_len X' := by
  have h1 := h (-1) le_rfl
  have hm : ∀ j : ℕ, IsMatch X (-(j : ℤ)) (-1) ↔ IsMatch X' (-(j : ℤ)) (-1) :=
    fun j => Sheffield.isMatch_congr fun k _ hk => h k hk
  unfold fvd_A_len; simp only [h1, hm]

lemma fvc_R_val_congr : fvd_A_val X = fvd_A_val X' := by
  unfold fvd_A_val
  rw [fvc_R_len_congr h]
  have hj : 1 ≤ fvd_A_len X' := fvd_A_len_pos X'
  unfold fvd_A_valAt
  rw [h (-1) le_rfl, h (-(fvd_A_len X' : ℤ)) (by omega),
    GMS.FK2.window_congr_Icc (X' := X') fun i hi => h i (Finset.mem_Icc.1 hi).2]

lemma fvc_R_shift_congr : ∀ i : ℤ, i ≤ -1 → fvd_A_shift X i = fvd_A_shift X' i := by
  intro i hi
  have := fvd_A_len_pos X'
  simp only [fvd_A_shift, shiftBy, fvc_R_len_congr h]
  exact h _ (by omega)

end congr

lemma fvc_R_atoms_congr_n (n : ℕ) : ∀ {X X' : Seq}, (∀ i : ℤ, i ≤ -1 → X i = X' i) →
    fvd_A_atoms X n = fvd_A_atoms X' n ∧ fvd_A_time n X = fvd_A_time n X' := by
  induction n with
  | zero => intro X X' h; exact ⟨fvc_R_val_congr h, rfl⟩
  | succ n ih =>
    intro X X' h
    obtain ⟨h1, h2⟩ := ih (fvc_R_shift_congr h)
    refine ⟨by rw [fvd_A_atoms_succ, fvd_A_atoms_succ, h1], ?_⟩
    show fvd_A_len X + fvd_A_time n (fvd_A_shift X) = fvd_A_len X' + fvd_A_time n (fvd_A_shift X')
    rw [h2, fvc_R_len_congr h]

lemma fvc_R_atoms_congr {X X' : Seq} (h : ∀ i : ℤ, i ≤ -1 → X i = X' i) :
    fvd_A_atoms X = fvd_A_atoms X' :=
  funext fun n => (fvc_R_atoms_congr_n n h).1

/-! ## Measurability of the tree event -/

lemma fvc_R_meas_finZ (N : ℕ) {f : (ℕ → ℤ) → Prop}
    (hf : ∀ a a', (∀ i < N, a i = a' i) → f a = f a') : Measurable f := by
  have : f = (fun v : Fin N → ℤ => f (fun i => if h : i < N then v ⟨i, h⟩ else 0)) ∘
      (fun a i => a i.1) := by
    funext a
    exact hf _ _ fun i hi => by simp [hi]
  rw [this]
  exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)

lemma fvc_R_sm_congr {s s' : ℕ → ℤ} : ∀ (m j : ℕ), (∀ r, j ≤ r → r ≤ j + m → s r = s' r) →
    fvc_sm s j m = fvc_sm s' j m := by
  intro m
  induction m with
  | zero => intro j h; simp only [fvc_sm]; exact h j le_rfl (by omega)
  | succ m ih =>
    intro j h
    simp only [fvc_sm]
    rw [h j le_rfl (by omega), ih (j + 1) (fun r h1 h2 => h r (by omega) (by omega))]

lemma fvc_R_walkB_congr {s s' : ℕ → ℤ} {n : ℕ} (h : ∀ r, r ≤ n → s r = s' r) :
    fvc_walkB s n = fvc_walkB s' n := by
  have hk : ∀ j ∈ Finset.Icc 1 n, fvc_k s n j = fvc_k s' n j := by
    intro j hj
    have hj' := Finset.mem_Icc.1 hj
    unfold fvc_k fvc_sufMin
    rw [fvc_R_sm_congr (n - j) j (fun r _ h2 => h r (by omega)), h (j - 1) (by omega)]
  unfold fvc_walkB
  rw [Finset.filter_congr (fun j hj => by rw [hk j hj])]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1
  rw [hk j (Finset.mem_filter.1 hj).1, h j (by omega), h (j - 1) (by omega)]

lemma fvc_R_ps_congr {a a' : ℕ → ℤ} {m : ℕ} (h : ∀ i < m, a i = a' i) :
    fvc_ps a m = fvc_ps a' m :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)

lemma fvc_R_ms_treeBigSeq (x : ℝ) : MeasurableSet (fvc_treeBigSeq x) := by
  have e : fvc_treeBigSeq x = ⋃ n : ℕ,
      {ξ : ℕ → ℤ | (∀ m ≤ n, 0 ≤ fvc_ps ξ m) ∧ x < (fvc_walkB (fvc_ps ξ) n : ℝ)} := by
    ext ξ; simp [fvc_treeBigSeq]
  rw [e]
  refine MeasurableSet.iUnion fun n => measurableSet_setOfPred.2 ?_
  refine fvc_R_meas_finZ (n + 1) fun a a' h => ?_
  have hps : ∀ m ≤ n, fvc_ps a m = fvc_ps a' m :=
    fun m hm => fvc_R_ps_congr fun i hi => h i (by omega)
  rw [fvc_R_walkB_congr hps]
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun m hm => (hps m hm) ▸ h1 m hm, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun m hm => (hps m hm).symm ▸ h1 m hm, h2⟩

/-- The hamburger increment of an atom. -/
def fvc_R_zeta (q : Bool × ℤ) : ℤ := if q.1 = true then q.2 else 0

lemma fvc_R_meas_zeta : Measurable fvc_R_zeta := measurable_of_countable _

lemma fvc_R_meas_zmap : Measurable fun a : ℕ → Bool × ℤ => fun i => fvc_R_zeta (a i) :=
  measurable_pi_iff.2 fun i => fvc_R_meas_zeta.comp (measurable_pi_apply i)

lemma fvc_R_SH_eq (a : ℕ → Bool × ℤ) : fvd_SH a = fvc_ps (fun i => fvc_R_zeta (a i)) := rfl

lemma fvc_R_treeBig_eq (x : ℝ) : {X : Seq | fvc_treeBig X x} =
    fvd_A_atoms ⁻¹' ((fun a : ℕ → Bool × ℤ => fun i => fvc_R_zeta (a i)) ⁻¹' fvc_treeBigSeq x) := by
  ext X; simp only [Set.mem_ofPred_eq, Set.mem_preimage, fvc_treeBig, fvc_treeBigSeq, fvc_R_SH_eq]

lemma fvc_R_ms_treeBig (x : ℝ) : MeasurableSet {X : Seq | fvc_treeBig X x} := by
  rw [fvc_R_treeBig_eq]
  exact fvd_A_measurable_atoms (fvc_R_meas_zmap (fvc_R_ms_treeBigSeq x))

lemma fvc_R_depNeg_treeBig (x : ℝ) : fvc_R_DepNeg {X : Seq | fvc_treeBig X x} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq, fvc_treeBig, fvc_R_atoms_congr h]

lemma fvc_R_ms_JH1 (S : Set ℕ) : MeasurableSet {X : Seq | GMS.FK2.JH X 1 ∈ S} :=
  GMS.FK2.measurable_JH 1 (Set.to_countable S).measurableSet

lemma fvc_R_depNeg_JH1 (S : Set ℕ) : fvc_R_DepNeg {X : Seq | GMS.FK2.JH X 1 ∈ S} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq, fvc_R_JH_congr h]

/-! ## The split identity -/

lemma fvc_R_measurable_J (k : ℕ) : Measurable fun X => fvc_J X k := by
  by_cases hk : k = 0
  · simp only [fvc_J, hk, ite_true]; exact measurable_const
  · simp only [fvc_J, hk, ite_false]; exact GMS.FK2.measurable_JH k

lemma fvc_R_J_zero (X : Seq) : fvc_J X 0 = 0 := by simp [fvc_J]

lemma fvc_R_J_pos {X : Seq} {k : ℕ} (hk : k ≠ 0) : fvc_J X k = GMS.FK2.JH X k := by
  simp [fvc_J, hk]

lemma fvc_R_mu_HJ (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) {m : ℕ} (hm : 1 ≤ m) :
    mu p (GMS.FK2.HJ m) = 1 := by
  rw [GMS.FK2.mu_HJ_pow p hm, hJ, one_pow]

lemma fvc_R_ae_HJ (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) :
    ∀ᵐ X ∂(mu p), ∀ m : ℕ, 1 ≤ m → 1 ≤ GMS.FK2.JH X m := by
  rw [ae_all_iff]
  intro m
  by_cases hm : 1 ≤ m
  · have hms : MeasurableSet (GMS.FK2.HJ m) := (GMS.FK2.measurable_JH m) measurableSet_Ici
    have hae : ∀ᵐ X ∂(mu p), X ∈ GMS.FK2.HJ m :=
      (ae_iff_measure_eq hms.nullMeasurableSet).2 (by rw [measure_univ]; exact fvc_R_mu_HJ p hJ hm)
    filter_upwards [hae] with X hX _
    exact hX
  · exact ae_of_all _ fun _ h => absurd h hm

lemma fvc_R_JH_depOn {k n : ℕ} (hn : 1 ≤ n) :
    DepOn (Finset.Icc (-(n : ℤ)) (-1)) {X : Seq | GMS.FK2.JH X k = n} := by
  intro X X' h
  have hN : ∀ j, j ≤ n → GMS.FK2.NH X j = GMS.FK2.NH X' j := by
    intro j hj
    unfold GMS.FK2.NH
    rw [GMS.FK2.window_congr_Icc (X' := X') fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi ⊢; omega)]
  simp only [Set.mem_ofPred_eq, GMS.FK2.JH_eq_iff]
  constructor
  · rintro (⟨h0, -⟩ | ⟨h1, h2, h3⟩)
    · omega
    · exact Or.inr ⟨h1, (hN n le_rfl) ▸ h2, fun j hj1 hj2 => (hN j hj2.le) ▸ h3 j hj1 hj2⟩
  · rintro (⟨h0, -⟩ | ⟨h1, h2, h3⟩)
    · omega
    · exact Or.inr ⟨h1, (hN n le_rfl).symm ▸ h2, fun j hj1 hj2 => (hN j hj2.le).symm ▸ h3 j hj1 hj2⟩

/-- **Split identity**: `P{J_k = n, θ^{-n} X ∈ E} = P{J_k = n} P(E)` for `E` depending on the
negative coordinates. -/
theorem fvc_R_split (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) (k n : ℕ) {E : Set Seq}
    (hE : MeasurableSet E) (hEn : fvc_R_DepNeg E) :
    mu p ({X | fvc_J X k = n} ∩ shiftBy (-(n : ℤ)) ⁻¹' E) =
      mu p {X | fvc_J X k = n} * mu p E := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [fvc_R_J_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Set.ofPred_true, Set.univ_inter, measure_univ, one_mul]
      exact (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage hE.nullMeasurableSet
    · have : {X : Seq | (0 : ℕ) = n} = ∅ := by ext X; simp; omega
      simp [this]
  · have hk0 : k ≠ 0 := by omega
    simp only [fvc_R_J_pos hk0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : mu p {X : Seq | GMS.FK2.JH X k = 0} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [fvc_R_ae_HJ p hJ] with X hX
        intro h0; change GMS.FK2.JH X k = 0 at h0; have := hX k hk; omega
      rw [h0, zero_mul]
      exact measure_mono_null Set.inter_subset_left h0
    · exact fvc_R_indep p n (fvc_R_JH_depOn hn) hE hEn

/-! ## Regeneration of the gaps -/

lemma fvc_R_JH_strict {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m)
    (h1 : 1 ≤ GMS.FK2.JH X m) (h2 : 1 ≤ GMS.FK2.JH X (m + 1)) :
    GMS.FK2.JH X m < GMS.FK2.JH X (m + 1) := by
  obtain ⟨a1, a2⟩ := (GMS.FK2.JH_hit_iff hX hm _).1 ⟨h1, rfl⟩
  obtain ⟨b1, b2⟩ := (GMS.FK2.JH_hit_iff hX (by omega) _).1 ⟨h2, rfl⟩
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with hlt | heq
  · have := a2 _ hlt; push_cast at this b1; omega
  · rw [heq] at b1; push_cast at a1 b1; omega

/-- A.s. `J_k < J_{k+1}` and `J_{k+1} - J_k = J_1^H(θ^{-J_k} X)`. -/
theorem fvc_R_gap_ae (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) :
    ∀ᵐ X ∂(mu p), ∀ k : ℕ, fvc_J X k < fvc_J X (k + 1) ∧
      fvc_J X (k + 1) - fvc_J X k = GMS.FK2.JH (shiftBy (-(fvc_J X k : ℤ)) X) 1 := by
  filter_upwards [fvc_R_ae_HJ p hJ, GMS.XA.ae_noflex p] with X hH hX k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [fvc_R_J_zero, zero_add, fvc_R_J_pos one_ne_zero, Nat.sub_zero, CharP.cast_eq_zero,
      neg_zero]
    refine ⟨hH 1 le_rfl, ?_⟩
    rw [show shiftBy 0 X = X from funext fun i => by simp [shiftBy]]
  · rw [fvc_R_J_pos (by omega), fvc_R_J_pos (by omega)]
    have h1 := hH k hk
    have h2 := hH (k + 1) (by omega)
    have hlt := fvc_R_JH_strict hX hk h1 h2
    refine ⟨hlt, ?_⟩
    have := (GMS.FK2.JH_succ_iff hX hk h1 rfl (GMS.FK2.JH X (k + 1) - GMS.FK2.JH X k)
      (by omega)).1 (by omega)
    exact this.symm

/-- **Gap split**: `P{J_k = n, J_{k+1} - J_k ∈ S} = P{J_k = n} P{J_1^H ∈ S}`. -/
theorem fvc_R_gap_split (p : unitInterval) (hJ : mu p (GMS.FK2.HJ 1) = 1) (k n : ℕ)
    (S : Set ℕ) :
    mu p ({X | fvc_J X k = n} ∩ {X | fvc_J X (k + 1) - fvc_J X k ∈ S}) =
      mu p {X | fvc_J X k = n} * mu p {X | GMS.FK2.JH X 1 ∈ S} := by
  rw [← fvc_R_split p hJ k n (fvc_R_ms_JH1 S) (fvc_R_depNeg_JH1 S)]
  refine measure_congr ?_
  filter_upwards [fvc_R_gap_ae p hJ] with X hX
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [(hX k).2, h1] at h2; exact h2
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [(hX k).2, h1]; exact h2

/-! ## Tails of `D = J_1^H` -/

section tails
variable (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
  (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hSC hLC hHJ hNA hp0 hp1

/-- **Tails of `D`** (l.2003-2010). -/
theorem fvc_R_D_tails :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal (c / Real.sqrt N) ≤ mu p {X | N ≤ GMS.FK2.JH X 1}) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      mu p {X | x < (GMS.FK2.JH X 1 : ℝ)} ≤ ENNReal.ofReal (C / Real.sqrt x)) := by
  obtain ⟨ha, hT⟩ := GMS.FK2.JH_tail hSC hLC hHJ hNA hp0 hp1
  set f : ℕ → ℝ := fun n => (mu p {X | n < GMS.FK2.JH X 1}).toReal with hf
  have hanti : Antitone f := by
    intro m n hmn
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun X (hX : n < _) => show m < _ by omega)
  have hf1 : ∀ n, f n ≤ 1 := fun n => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := mu p)
      (s := {X | n < GMS.FK2.JH X 1}))
    simpa using this
  obtain ⟨⟨c, hc, hlow⟩, ⟨C, hC, hup⟩⟩ := fvc_R_tail_of_tendsto hanti hf1 ha hT
  refine ⟨⟨c, hc, fun N hN => ?_⟩, ⟨C, hC, fun x hx => ?_⟩⟩
  · calc ENNReal.ofReal (c / Real.sqrt N) ≤ ENNReal.ofReal (f N) := ENNReal.ofReal_le_ofReal (hlow N hN)
      _ = mu p {X | N < GMS.FK2.JH X 1} := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ _ := measure_mono fun X (hX : N < _) => show N ≤ _ by omega
  · calc mu p {X | x < (GMS.FK2.JH X 1 : ℝ)} ≤ mu p {X | ⌊x⌋₊ < GMS.FK2.JH X 1} :=
          measure_mono fun X (hX : x < _) => show _ < _ from (Nat.floor_lt (by linarith)).2 hX
      _ = ENNReal.ofReal (f ⌊x⌋₊) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hup x hx)

end tails

end FV
