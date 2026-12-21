import FV.Open52C5
import FV.Open52B3

/-!
# FV §15 (`fvf_Core52`), part C6: measure-theoretic tools for the decomposition

* `fvqc_measT`: a function of the coordinates in a finite set `T` is `σ(X_i : i ∈ T)`-measurable.
* `fvqc_indep_integral`: for `T ∈ σ(X_i : i ∉ S)` and a bounded `σ(X_i : i ∈ S)`-measurable `g`,
  `∫_T g dμ = μ(T) ∫ g dμ` (independence of disjoint coordinate sets).
* `fvqc_meas_dpair`, `fvqc_meas_RegCell`, `fvqc_meas_emb`: measurability.
* `fvqc_mp_emb`: the embedding `fvqc_emb h b` preserves `μ` (shift invariance and colour-swap
  symmetry).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- A function of the coordinates in a finite set `T` is `σ(X_i : i ∈ T)`-measurable. -/
lemma fvqc_measT {β : Type*} [MeasurableSpace β] (T : Finset ℤ) (f : Seq → β)
    (hf : ∀ X X' : Seq, (∀ i ∈ T, X i = X' i) → f X = f X') :
    Measurable[fvqb_sig (T : Set ℤ)] f := by
  have e : f = (f ∘ IS.extT T) ∘ IS.proj T := by
    funext X
    exact hf _ _ fun i hi => (IS.proj_extT T X i hi).symm
  rw [e]
  have hp : Measurable[fvqb_sig (T : Set ℤ)] (IS.proj T) := by
    refine @measurable_pi_lambda _ _ _ (fvqb_sig (T : Set ℤ)) _ _ (fun i => ?_)
    exact fvqb_coord_meas (S := (T : Set ℤ)) (Finset.mem_coe.2 i.2)
  exact (measurable_of_countable _).comp hp

lemma fvqb_sig_le (S : Set ℤ) : fvqb_sig S ≤ (inferInstance : MeasurableSpace Seq) :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-- **Independence of disjoint coordinate sets.** -/
theorem fvqc_indep_integral (p : unitInterval) {S : Set ℤ} {T : Set Seq}
    (hT : MeasurableSet[fvqb_sig Sᶜ] T) (g : Seq → ℝ) (hg : Measurable[fvqb_sig S] g) {C : ℝ}
    (hgC : ∀ X, |g X| ≤ C) :
    ∫ X in T, g X ∂(mu p) = (mu p T).toReal * ∫ X, g X ∂(mu p) := by
  have hind := fvqb_indep_sig p (disjoint_compl_left : Disjoint Sᶜ S)
  set f : Seq → ℝ := T.indicator 1
  have hfm : Measurable[fvqb_sig Sᶜ] f :=
    @Measurable.indicator Seq ℝ _ (fun _ => (1 : ℝ)) (fvqb_sig Sᶜ) _ _
      (@measurable_const ℝ Seq _ (fvqb_sig Sᶜ) (1 : ℝ)) hT
  have hfg : IndepFun f g (mu p) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hfm.comap_le) hg.comap_le
  have hmul := hfg.integral_mul_eq_mul_integral
    (hfm.mono (fvqb_sig_le _) le_rfl).aestronglyMeasurable
    (hg.mono (fvqb_sig_le _) le_rfl).aestronglyMeasurable
  have hTm : MeasurableSet T := fvqb_sig_le _ _ hT
  have hf_int : ∫ X, f X ∂(mu p) = (mu p T).toReal := by
    simp only [f]
    rw [integral_indicator_one hTm, measureReal_def]
  rw [← integral_indicator hTm, ← hf_int, ← hmul]
  congr 1
  funext X
  simp only [f, Set.indicator, Pi.mul_apply]
  split_ifs <;> simp

/-! ## Measurability -/

lemma fvqc_meas_dWalk (m : ℤ) : Measurable fun X : Seq => GMS.dWalk X m := by
  unfold GMS.dWalk walk
  split_ifs
  · exact Finset.measurable_sum _ fun k _ =>
      (measurable_of_countable (fun s : Sym => s.hVal)).comp (Var.measurable_Y k)
  · exact (Finset.measurable_sum _ fun k _ =>
      (measurable_of_countable (fun s : Sym => s.hVal)).comp (Var.measurable_Y k)).neg

lemma fvqc_meas_dStarWalk (m : ℤ) : Measurable fun X : Seq => GMS.dStarWalk X m := by
  unfold GMS.dStarWalk walk
  split_ifs
  · exact Finset.measurable_sum _ fun k _ =>
      (measurable_of_countable (fun s : Sym => s.cVal)).comp (Var.measurable_Y k)
  · exact (Finset.measurable_sum _ fun k _ =>
      (measurable_of_countable (fun s : Sym => s.cVal)).comp (Var.measurable_Y k)).neg

lemma fvqc_meas_dpair (m : ℤ) : Measurable fun X : Seq => fvqc_dpair X m :=
  (fvqc_meas_dWalk m).prodMk (fvqc_meas_dStarWalk m)

lemma fvqc_meas_sw (h : Bool) : Measurable (fvqc_sw h) := by
  cases h
  · exact (measurePreserving_swapSeq (1 : unitInterval)).measurable
  · exact measurable_id

lemma fvqc_mp_sw (p : unitInterval) (h : Bool) : MeasurePreserving (fvqc_sw h) (mu p) (mu p) := by
  cases h
  · exact measurePreserving_swapSeq p
  · exact MeasurePreserving.id _

/-- The embedding preserves `μ`. -/
lemma fvqc_mp_emb (p : unitInterval) (h : Bool) (b : ℤ) :
    MeasurePreserving (fvqc_emb h b) (mu p) (mu p) :=
  (VC.mp_shiftBy p b).comp (fvqc_mp_sw p h)

lemma fvqc_emb_agree {h : Bool} {a b : ℤ} {X X' : Seq}
    (hag : ∀ i ∈ Finset.Ico a b, X i = X' i) :
    ∀ i, -((b - a).toNat : ℤ) ≤ i → i ≤ -1 → fvqc_emb h b X i = fvqc_emb h b X' i := by
  intro i h1 h2
  rw [fvqc_emb_apply, fvqc_emb_apply, fvqc_sw_apply, fvqc_sw_apply,
    hag (i + b) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]

lemma fvqc_j0_le {M : ℕ} {t : ℝ} (ht : 0 ≤ t) : fvq_j0 M t ≤ M := by
  unfold fvq_j0
  apply Nat.floor_le_of_le
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

/-- The set of words whose embedded interior lies in a set determined by `[-M,-1]`. -/
lemma fvqc_meas_embSet {h : Bool} {a b : ℤ} {K : Set Seq}
    (hK : ∀ X X', (∀ i, -((b - a).toNat : ℤ) ≤ i → i ≤ -1 → X i = X' i) → X ∈ K → X' ∈ K) :
    MeasurableSet {X | fvqc_emb h b X ∈ K} := by
  apply IS.DepOn.measurableSet (T := Finset.Ico a b)
  intro X X' hag
  have e := fvqc_emb_agree (h := h) hag
  exact ⟨hK _ _ e, hK _ _ fun i h1 h2 => (e i h1 h2).symm⟩

lemma fvqc_prefSet_congr {M : ℕ} {t ν : ℝ} (ht : 0 ≤ t) {K₀ : Set (ℝ × ℝ)} {x₀ : List Sym} :
    ∀ X X' : Seq, (∀ i, -(M : ℤ) ≤ i → i ≤ -1 → X i = X' i) →
      X ∈ {X | fvqc_prefOK M t ν K₀ X ∧ Sheffield.segment X (-(fvq_j0 M t : ℤ)) (-1) = x₀} →
      X' ∈ {X | fvqc_prefOK M t ν K₀ X ∧ Sheffield.segment X (-(fvq_j0 M t : ℤ)) (-1) = x₀} := by
  intro X X' hag ⟨h1, h2⟩
  have hj := fvqc_j0_le (M := M) ht
  have hs : Sheffield.segment X (-(fvq_j0 M t : ℤ)) (-1) =
      Sheffield.segment X' (-(fvq_j0 M t : ℤ)) (-1) :=
    fve_segment_congr fun i h1 h2 => hag i (by omega) h2
  exact ⟨fvqc_prefOK_congr hs h1, hs ▸ h2⟩

/-- Measurability of a cell of the regular event. -/
theorem fvqc_meas_RegCell {n : ℕ} {win : ℝ × ℝ × ℝ} {t R b α ν : ℝ} (ht : 0 ≤ t)
    {Sθ : Set fvqc_Θ} {K₀ : Set (ℝ × ℝ)} {bl : ℝ} (h : Bool) (a b' : ℤ) (l : ℕ) :
    MeasurableSet (fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l) := by
  have h1 : MeasurableSet (fvqc_sel n win h a b' l) :=
    (fvqc_meas_sw h) (measurableSet_selEvent _ _ _ a b' l)
  have h3 : MeasurableSet {X | fvqc_thetaE n h a b' l X ∈ Sθ} := by
    have : {X | fvqc_thetaE n h a b' l X ∈ Sθ} = (fun X => fvqc_dpair X (a - 1)) ⁻¹'
        {d | ((Real.sqrt n)⁻¹ • (((d.1 : ℝ), (d.2 : ℝ)) + fvqc_sig h ((1 : ℝ), -(l : ℝ))),
          ((b' : ℝ) - a) / n, ((b' : ℝ) - 1) / n, h) ∈ Sθ} := by
      ext X; simp [fvqc_thetaE]
    rw [this]
    exact fvqc_meas_dpair _ (Set.Countable.measurableSet (Set.to_countable _))
  have h4 : MeasurableSet {X | fvqc_emb h b' X ∈ fvf_A (b' - a).toNat l t R b α ν ∩
      {X' | fvqc_prefOK (b' - a).toNat t ν K₀ X'}} := by
    apply fvqc_meas_embSet
    intro X X' hag ⟨hA, hP⟩
    refine ⟨fvqc_A_congr hag hA, ?_⟩
    have hj := fvqc_j0_le (M := (b' - a).toNat) ht
    exact fvqc_prefOK_congr (fve_segment_congr fun i h1 h2 => hag i (by omega) h2) hP
  have e : fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l =
      fvqc_sel n win h a b' l ∩ EmptyEvent n ∩ {X | fvqc_thetaE n h a b' l X ∈ Sθ} ∩
        {X | fvqc_emb h b' X ∈ fvf_A (b' - a).toNat l t R b α ν ∩
          {X' | fvqc_prefOK (b' - a).toNat t ν K₀ X'}} ∩
        {_X | bl ≤ (l : ℝ) / Real.sqrt ((b' - a).toNat : ℕ) ∧
          (l : ℝ) / Real.sqrt ((b' - a).toNat : ℕ) ≤ bl⁻¹} := by
    ext X
    simp only [fvqc_RegCell, mem_setOf_eq, mem_inter_iff]
    tauto
  rw [e]
  exact (((h1.inter (fve_ep_meas_empty n)).inter h3).inter h4).inter (fve_ms_const _)

end FV
