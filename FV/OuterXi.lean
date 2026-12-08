import FV.OuterDefs

/-!
# FV §6.2: the reduced-walk step law has mean zero (`E Ξ = 1`)

Source: `source/finite_volume_proof_reviewed.tex`, l.1933-1940 (and eq. `rw-step`, l.1580).

Main result: `fvc_xiMean : fvc_StmtXiMean`, i.e. for `p ∈ (0,1/2)`,
`∑_d d · ν{d-1} = 1` for `ν = fvd_stepLaw p` (equivalently `E ξ = 0`, i.e. `E Ξ = 1`).

Proof (the paper's): on `{X_0 = F}` (and `J < ∞`, a.s.) the `F` at `0` is matched to the burger
at `-J` (Sheffield's `J`, the first `j` with a burger in `X(-j,-1)`), and
`X(-J,-1) = (b.swap)^k b`, so `Ξ = |X(-J,0)| = k = |X(-J,-1)| - 1`
(`Sheffield.Proved.VC.isMatch_J_zero`). The event `{X_0 = F}` is independent of
`{J = j, |X(-j,-1)| = l}` (which depends on the coordinates `[-j,-1]`), so
`E[Ξ; X_0 = F] = P[X_0 = F] (E|X(-J,-1)| - 1) = (p/2)(χ - 1) = p/2` by Sheffield's `χ = 2`
(`Sheffield.pchivariance`, valid for `p ≤ 1/2`).

No deviations from the paper.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA
open scoped Classical ENNReal
open Sheffield.Proved.IS (DepOn indep_inter)

noncomputable section

namespace FV

/-- `{J = j, |X(-j,-1)| = l}` (with `j ≥ 1`). -/
def fvc_L_A (j l : ℕ) : Set Seq :=
  {X | 1 ≤ j ∧ Jtime X = j ∧ (window X (-(j : ℤ)) (-1)).length = l}

/-- `{|X(-J,-1)| = l, J ≥ 1}`. -/
def fvc_L_B (l : ℕ) : Set Seq := ⋃ j, fvc_L_A j l

lemma fvc_L_depOn_A (j l : ℕ) : DepOn (Finset.Icc (-(j : ℤ)) (-1)) (fvc_L_A j l) := by
  intro X X' h
  have hw : ∀ i : ℕ, i ≤ j → window X (-(i : ℤ)) (-1) = window X' (-(i : ℤ)) (-1) :=
    fun i hi => GMS.FK2.window_congr_Icc fun k hk => h k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hmem : ∀ i, i ≤ j →
      (i ∈ Sheffield.Proved.Var.Jset X ↔ i ∈ Sheffield.Proved.Var.Jset X') := by
    intro i hi
    simp only [Sheffield.Proved.Var.Jset, Set.mem_ofPred_eq, hw i hi]
  have hJ : 1 ≤ j → (Jtime X = j ↔ Jtime X' = j) := by
    intro hj
    rw [Sheffield.Proved.Var.Jtime_eq_iff, Sheffield.Proved.Var.Jtime_eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · exact Or.inl ⟨(hmem j le_rfl).1 h1, fun i hi hi' => h2 i hi ((hmem i hi.le).2 hi')⟩
      · omega
    · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
      · exact Or.inl ⟨(hmem j le_rfl).2 h1, fun i hi hi' => h2 i hi ((hmem i hi.le).1 hi')⟩
      · omega
  simp only [fvc_L_A, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hj, hJX, hl⟩; exact ⟨hj, (hJ hj).1 hJX, by rw [← hw j le_rfl]; exact hl⟩
  · rintro ⟨hj, hJX, hl⟩; exact ⟨hj, (hJ hj).2 hJX, by rw [hw j le_rfl]; exact hl⟩

lemma fvc_L_depOn_F : DepOn {0} {X : Seq | X 0 = .flex} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq, h 0 (by simp)]

lemma fvc_L_B_iff {X : Seq} (h : Sheffield.Proved.Var.Jfin X) (l : ℕ) :
    X ∈ fvc_L_B l ↔ Sheffield.Proved.Var.Lw X = l := by
  have h1 : 1 ≤ Jtime X := (Sheffield.Proved.Var.J_mem h).1
  simp only [fvc_L_B, fvc_L_A, Set.mem_iUnion, Set.mem_ofPred_eq, Sheffield.Proved.Var.Lw]
  constructor
  · rintro ⟨j, -, rfl, hl⟩; exact hl
  · intro hl; exact ⟨_, h1, rfl, hl⟩

/-- On `{X_0 = F, J < ∞}`: `Ξ = k ↔ |X(-J,-1)| = k + 1`. -/
lemma fvc_L_xi_iff {X : Seq} (h : Sheffield.Proved.Var.Jfin X) (k : ℕ) :
    X ∈ fvd_xiEvent k ↔ X 0 = .flex ∧ Sheffield.Proved.Var.Lw X = k + 1 := by
  simp only [fvd_xiEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, m, hm, hk⟩
    refine ⟨h0, ?_⟩
    obtain ⟨b, k', hb, hw, hM, -⟩ := Sheffield.Proved.VC.isMatch_J_zero h h0
    have hmJ := Sheffield.Proved.AM.isMatch_inj X hm hM
    subst hmJ
    have hs := fvd_A_window_snoc X (m := -(Jtime X : ℤ)) (n := -1) (by have := (Sheffield.Proved.Var.J_mem h).1; omega)
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, hw, h0] at hs
    rw [hs] at hk
    simp only [Sheffield.Proved.Var.Lw, hw, Reduced.length, List.length_replicate,
      List.length_singleton]
    simp [Reduced.step, Reduced.fill, extractLast, Demand.fills, Reduced.length] at hk
    omega
  · rintro ⟨h0, hl⟩
    refine ⟨h0, ?_⟩
    obtain ⟨b, k', hb, hw, hM, -⟩ := Sheffield.Proved.VC.isMatch_J_zero h h0
    refine ⟨_, hM, ?_⟩
    have hs := fvd_A_window_snoc X (m := -(Jtime X : ℤ)) (n := -1) (by have := (Sheffield.Proved.Var.J_mem h).1; omega)
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, hw, h0] at hs
    rw [hs]
    simp only [Sheffield.Proved.Var.Lw, hw, Reduced.length, List.length_replicate,
      List.length_singleton] at hl
    simp [Reduced.step, Reduced.fill, extractLast, Demand.fills, Reduced.length]
    omega

lemma fvc_L_ms_A (j l : ℕ) : MeasurableSet (fvc_L_A j l) := (fvc_L_depOn_A j l).measurableSet

lemma fvc_L_ms_B (l : ℕ) : MeasurableSet (fvc_L_B l) := MeasurableSet.iUnion fun j => fvc_L_ms_A j l

lemma fvc_L_A_disj (l : ℕ) : Pairwise (Function.onFun Disjoint fun j => fvc_L_A j l) := by
  intro i j hij
  refine Set.disjoint_left.2 fun X hi hj => hij ?_
  exact hi.2.1.symm.trans hj.2.1

lemma fvc_L_mu_F (p : unitInterval) : mu p {X : Seq | X 0 = .flex} = ENNReal.ofReal (p / 2) := by
  rw [GMS.FK2.mu_coord p 0, fvd_A_symLaw_flex]

/-- Independence of `X_0` and the past: `P[X_0 = F, |X(-J,-1)| = l] = (p/2) P[|X(-J,-1)| = l]`. -/
lemma fvc_L_indep (p : unitInterval) (l : ℕ) :
    mu p ({X : Seq | X 0 = .flex} ∩ fvc_L_B l) = ENNReal.ofReal (p / 2) * mu p (fvc_L_B l) := by
  rw [fvc_L_B, Set.inter_iUnion, measure_iUnion, measure_iUnion (fvc_L_A_disj l) (fvc_L_ms_A · l),
    ← ENNReal.tsum_mul_left]
  · refine tsum_congr fun j => ?_
    rw [indep_inter p (S := {0}) (T := Finset.Icc (-(j : ℤ)) (-1)) ?_ fvc_L_depOn_F
      (fvc_L_depOn_A j l), fvc_L_mu_F]
    rw [Finset.disjoint_singleton_left]; simp
  · intro i j hij
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (fvc_L_A_disj l hij)
  · intro j
    exact (fvc_L_depOn_F.measurableSet).inter (fvc_L_ms_A j l)

lemma fvc_L_mu_B (p : unitInterval) (l : ℕ) :
    mu p (fvc_L_B l) = mu p (Sheffield.Proved.Var.Lw ⁻¹' {l}) := by
  refine measure_congr ?_
  filter_upwards [Sheffield.Proved.Var.ae_Jfin p] with X hX
  exact fvc_L_B_iff hX l

lemma fvc_L_mu_xi (p : unitInterval) (k : ℕ) :
    mu p (fvd_xiEvent k) = ENNReal.ofReal (p / 2) * mu p (fvc_L_B (k + 1)) := by
  rw [← fvc_L_indep]
  refine measure_congr ?_
  filter_upwards [Sheffield.Proved.Var.ae_Jfin p] with X hX
  rw [fvc_L_xi_iff hX, Set.mem_inter_iff, fvc_L_B_iff hX]
  rfl

/-- `χ = ∑_l l P[|X(-J,-1)| = l]`. -/
lemma fvc_L_chiE_sum (p : unitInterval) :
    chiE p = ∑' l : ℕ, (l : ℝ≥0∞) * mu p (fvc_L_B l) := by
  have hm := Sheffield.Proved.Var.measurable_Lw
  have e : ∀ X, (Sheffield.Proved.Var.Lw X : ℝ≥0∞) =
      ∑' l : ℕ, (Sheffield.Proved.Var.Lw ⁻¹' {l}).indicator (fun _ => (l : ℝ≥0∞)) X := by
    intro X
    rw [tsum_eq_single (Sheffield.Proved.Var.Lw X)]
    · simp [Set.indicator]
    · intro b hb; simp [Set.indicator, Ne.symm hb]
  calc chiE p = ∫⁻ X, (Sheffield.Proved.Var.Lw X : ℝ≥0∞) ∂(mu p) := rfl
    _ = ∑' l : ℕ, ∫⁻ X, (Sheffield.Proved.Var.Lw ⁻¹' {l}).indicator (fun _ => (l : ℝ≥0∞)) X
          ∂(mu p) := by
        simp_rw [e]
        exact lintegral_tsum fun l =>
          (measurable_const.indicator (hm (measurableSet_singleton l))).aemeasurable
    _ = _ := by
        refine tsum_congr fun l => ?_
        rw [lintegral_indicator_const (hm (measurableSet_singleton l)), fvc_L_mu_B]

lemma fvc_L_sum_B (p : unitInterval) : ∑' l : ℕ, mu p (fvc_L_B l) = 1 := by
  simp_rw [fvc_L_mu_B]
  rw [← measure_iUnion]
  · have : (⋃ l : ℕ, Sheffield.Proved.Var.Lw ⁻¹' {l}) = univ := by
      ext X; simp
    rw [this, measure_univ]
  · intro i j hij
    exact Set.disjoint_left.2 fun X hi hj => hij (hi.symm.trans hj)
  · exact fun l => Sheffield.Proved.Var.measurable_Lw (measurableSet_singleton l)

lemma fvc_L_B_zero (p : unitInterval) : mu p (fvc_L_B 0) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [Sheffield.Proved.Var.ae_Jfin p] with X hX
  rw [fvc_L_B_iff hX]
  have h := (Sheffield.Proved.Var.J_mem hX).2
  intro h0
  apply h
  have : (window X (-(Jtime X : ℤ)) (-1)).length = 0 := h0
  simp only [Reduced.length] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- `E[|X(-J,-1)| - 1] = χ - 1 = 1`. -/
lemma fvc_L_sum_k (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2) :
    ∑' k : ℕ, (k : ℝ≥0∞) * mu p (fvc_L_B (k + 1)) = 1 := by
  have hchi : chi p = 2 := ((pchivariance p).1 hp).1
  have hchiE : chiE p = 2 := by
    have hne : chiE p ≠ ⊤ := by
      intro h; rw [chi, h] at hchi; simp at hchi
    rw [← ENNReal.ofReal_toReal hne]
    show ENNReal.ofReal (chi p) = 2
    rw [hchi]; simp
  have hz : ∀ f : ℕ → ℝ≥0∞, ∑' l, f l = f 0 + ∑' k, f (k + 1) := fun f =>
    tsum_eq_zero_add' CompleteLattice.summable
  have h1 : ∑' k : ℕ, mu p (fvc_L_B (k + 1)) = 1 := by
    have := fvc_L_sum_B p
    rw [hz, fvc_L_B_zero, zero_add] at this
    exact this
  have h2 := fvc_L_chiE_sum p
  rw [hz, hchiE] at h2
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    tsum_add, h1] at h2
  have h3 : (2 : ℝ≥0∞) = 1 + 1 := by norm_num
  rw [h3] at h2
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 h2.symm

lemma fvc_L_step_single (p : unitInterval) (hp0 : 0 < (p : ℝ)) (d : ℕ) :
    fvd_stepLaw p {(d : ℤ) - 1} = (if d = 0 then ENNReal.ofReal (1 / 2) else 0) +
      (if d = 2 then ENNReal.ofReal ((1 - p) / 2) else 0) +
      (if d = 0 then 0 else mu p (fvd_xiEvent (d - 1))) := by
  rw [fvd_A_stepLaw_single p hp0, fvd_A_mu_xiZ]
  have e1 : ((d : ℤ) - 1 = -1) ↔ d = 0 := by omega
  have e2 : ((d : ℤ) - 1 = 1) ↔ d = 2 := by omega
  simp only [e1, e2]
  congr 1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [if_true]
    refine ENNReal.tsum_eq_zero.2 fun k => ?_
    have : (k : ℤ) ∉ ({(((0 : ℕ) : ℤ) - 1)} : Set ℤ) := by simp only [Set.mem_singleton_iff]; omega
    simp [Set.indicator, this]
  · rw [if_neg (by omega), tsum_eq_single (d - 1)]
    · have : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      simp [Measure.dirac_apply, this]
    · intro k hk
      have : (k : ℤ) ∉ ({(d : ℤ) - 1} : Set ℤ) := by simp only [Set.mem_singleton_iff]; omega
      simp [Measure.dirac_apply, Set.indicator, this]

/-- **`E Ξ = 1`** (l.1933-1940): the step law of eq. `rw-step` has mean zero. -/
theorem fvc_xiMean : fvc_StmtXiMean := by
  intro p hp0 hp
  have hz : ∀ f : ℕ → ℝ≥0∞, ∑' l, f l = f 0 + ∑' k, f (k + 1) := fun f =>
    tsum_eq_zero_add' CompleteLattice.summable
  have hk : ∑' k : ℕ, (k : ℝ≥0∞) * mu p (fvd_xiEvent k) = ENNReal.ofReal (p / 2) := by
    simp_rw [fvc_L_mu_xi, mul_left_comm _ (ENNReal.ofReal _), ENNReal.tsum_mul_left,
      fvc_L_sum_k p hp.le, mul_one]
  have h1 : ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * (if k + 1 = 2 then ENNReal.ofReal ((1 - p) / 2) else 0)
      = 2 * ENNReal.ofReal ((1 - p) / 2) := by
    rw [tsum_eq_single 1]
    · norm_num
    · intro k hk; simp [show k + 1 ≠ 2 by omega]
  rw [hz]
  simp_rw [fvc_L_step_single p hp0]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_one_ne_zero,
    if_false, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_add, tsum_add]
  rw [h1]
  simp only [add_mul, one_mul, tsum_add, hk, fvd_A_tsum_xi]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by have := p.2.2; nlinarith) (by positivity),
    ← ENNReal.ofReal_add (by have := p.2.2; nlinarith) (by positivity), ← ENNReal.ofReal_one]
  congr 1; ring

end FV
