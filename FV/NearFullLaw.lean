import FV.NearFullDefs

/-!
# Laws on path space

* `fvn_corrBM_map`: two correlated Brownian motions (`IsCorrBM`, same `p`) have the same law on
  `PathL` (from the rational-time law `fva2r_law` and the identification of the Borel σ-field
  of `C(ℝ, ℝ²)` with the evaluation σ-field, `ContinuousMap.measurableSpace_eq_iSup_comap_eval`).
* `fvn_law_eq_of_win`: two random paths vanishing on `(-∞,0]` whose windows `w|[t,t+u]`
  (`t, u > 0`) have the same laws have the same law.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvn_borel_le_rat :
    (inferInstance : MeasurableSpace PathL) ≤ MeasurableSpace.comap fva2r_rat inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  refine iSup_le fun x => ?_
  rw [← measurable_iff_comap_le]
  have hq : ∀ n : ℕ, ∃ q : ℚ, x - 1 / ((n : ℝ) + 1) < q ∧ (q : ℝ) < x := fun n =>
    exists_rat_btwn (by have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                        linarith)
  choose q hq1 hq2 using hq
  have hqt : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => x - 1 / ((n : ℝ) + 1))
      (h := fun _ => x) (f := fun n => (q n : ℝ)) ?_ tendsto_const_nhds
      (fun n => (hq1 n).le) (fun n => (hq2 n).le)
    simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hf : ∀ n, Measurable[MeasurableSpace.comap fva2r_rat inferInstance]
      (fun b : PathL => b (q n)) := fun n =>
    (measurable_pi_apply (q n)).comp (comap_measurable fva2r_rat)
  exact @measurable_of_tendsto_metrizable PathL (ℝ × ℝ) (MeasurableSpace.comap fva2r_rat inferInstance)
    _ _ _ _ _ _ hf (tendsto_pi_nhds.2 fun b => (b.continuous.tendsto x).comp hqt)

/-- Two correlated Brownian motions with the same `p` have the same law on `PathL`. -/
theorem fvn_corrBM_map {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {p : unitInterval}
    {Z : Ω → PathL} {Z' : Ω' → PathL} (hZ : IsCorrBM P p Z) (hZ' : IsCorrBM P' p Z') :
    P.map Z = P'.map Z' := by
  ext S hS
  obtain ⟨S', hS', hSS⟩ := fvn_borel_le_rat S hS
  rw [Measure.map_apply hZ.1 hS, Measure.map_apply hZ'.1 hS, ← hSS]
  exact fva2r_law hZ hZ' hS'

/-! ## Laws from window laws -/

/-- Finite-dimensional cylinder sets. -/
def fvn_cyl : Set (Set PathL) :=
  {S | ∃ F : Finset ℝ, ∃ B : ℝ → Set (ℝ × ℝ), (∀ x ∈ F, MeasurableSet (B x)) ∧
    S = {w | ∀ x ∈ F, w x ∈ B x}}

lemma fvn_cyl_gen : (inferInstance : MeasurableSpace PathL) = generateFrom fvn_cyl := by
  apply le_antisymm
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun x s hs => ?_
    obtain ⟨B, hB, rfl⟩ := hs
    refine measurableSet_generateFrom ⟨{x}, fun _ => B, by simp [hB], ?_⟩
    ext w; simp
  · refine generateFrom_le fun S hS => ?_
    obtain ⟨F, B, hB, rfl⟩ := hS
    have : {w : PathL | ∀ x ∈ F, w x ∈ B x} = ⋂ x ∈ F, (fun w : PathL => w x) ⁻¹' B x := by
      ext w; simp
    rw [this]
    exact Finset.measurableSet_biInter F fun x hx => ContinuousMap.measurable_eval x (hB x hx)

lemma fvn_cyl_pi : IsPiSystem fvn_cyl := by
  classical
  rintro S ⟨F, B, hB, rfl⟩ T ⟨G, B', hB', rfl⟩ -
  refine ⟨F ∪ G, fun x => (if x ∈ F then B x else univ) ∩ (if x ∈ G then B' x else univ),
    fun x _ => ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · split_ifs with h; exacts [hB x h, MeasurableSet.univ]
    · split_ifs with h; exacts [hB' x h, MeasurableSet.univ]
  · ext w
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      refine ⟨?_, ?_⟩
      · split_ifs with h; exacts [h1 x h, mem_univ _]
      · split_ifs with h; exacts [h2 x h, mem_univ _]
    · intro h
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have := (h x (Or.inl hx)).1; rwa [if_pos hx] at this
      · have := (h x (Or.inr hx)).2; rwa [if_pos hx] at this

/-- Every cylinder set agrees, on paths vanishing on `(-∞,0]`, with a window event. -/
lemma fvn_cyl_win {S : Set PathL} (hS : S ∈ fvn_cyl) :
    ∃ t u : ℝ, ∃ S' : Set PathL, 0 < t ∧ 0 < u ∧ MeasurableSet S' ∧
      ∀ w : PathL, (∀ v ≤ 0, w v = 0) → (w ∈ S ↔ fvn_win t u w ∈ S') := by
  classical
  obtain ⟨F, B, hB, rfl⟩ := hS
  by_cases hbad : ∃ x ∈ F, x ≤ 0 ∧ (0 : ℝ × ℝ) ∉ B x
  · obtain ⟨x, hx, hx0, hxB⟩ := hbad
    refine ⟨1, 1, ∅, one_pos, one_pos, MeasurableSet.empty, fun w hw => ?_⟩
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨x, hx, by rw [hw x hx0]; exact hxB⟩
  push Not at hbad
  by_cases hpos : ∃ x ∈ F, 0 < x
  · set Fp := F.filter (fun x => 0 < x)
    have hne : Fp.Nonempty := by
      obtain ⟨x, hx, hx0⟩ := hpos; exact ⟨x, Finset.mem_filter.2 ⟨hx, hx0⟩⟩
    set m := Fp.min' hne
    set M := Fp.max' hne
    have hm0 : 0 < m := (Finset.mem_filter.1 (Fp.min'_mem hne)).2
    have hmM : m ≤ M := Fp.min'_le_max' hne
    set t := m / 2
    refine ⟨t, M, {W | ∀ x ∈ F, 0 < x → W (x - t) ∈ B x}, by positivity, by linarith, ?_, ?_⟩
    · have : {W : PathL | ∀ x ∈ F, 0 < x → W (x - t) ∈ B x} =
          ⋂ x ∈ F, {W : PathL | 0 < x → W (x - t) ∈ B x} := by ext W; simp
      rw [this]
      refine Finset.measurableSet_biInter F fun x hx => ?_
      by_cases h : 0 < x
      · have := ContinuousMap.measurable_eval (x - t) (hB x hx)
        simp only [h, true_imp_iff]
        exact this
      · simp [h]
    · intro w hw
      have hval : ∀ x ∈ F, 0 < x → fvn_win t M w (x - t) = w x := by
        intro x hx hx0
        have hxm : m ≤ x := Fp.min'_le x (Finset.mem_filter.2 ⟨hx, hx0⟩)
        have hxM : x ≤ M := Fp.le_max' x (Finset.mem_filter.2 ⟨hx, hx0⟩)
        rw [fvn_win_apply, min_eq_left (by simp only [t]; linarith), max_eq_right (by simp only [t]; linarith)]
        congr 1; ring
      simp only [mem_ofPred_eq]
      constructor
      · intro h x hx hx0; rw [hval x hx hx0]; exact h x hx
      · intro h x hx
        by_cases hx0 : 0 < x
        · rw [← hval x hx hx0]; exact h x hx hx0
        · push Not at hx0; rw [hw x hx0]; exact hbad x hx hx0
  · push Not at hpos
    refine ⟨1, 1, univ, one_pos, one_pos, MeasurableSet.univ, fun w hw => ?_⟩
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    intro x hx; rw [hw x (hpos x hx)]; exact hbad x hx (hpos x hx)

/-- **Laws are determined by window laws** (for paths vanishing on `(-∞,0]`). -/
theorem fvn_law_eq_of_win {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y₁ : Ω₁ → PathL} {Y₂ : Ω₂ → PathL} (hm₁ : Measurable Y₁) (hm₂ : Measurable Y₂)
    (h₁ : ∀ᵐ ω ∂P₁, ∀ v ≤ 0, Y₁ ω v = 0) (h₂ : ∀ᵐ ω ∂P₂, ∀ v ≤ 0, Y₂ ω v = 0)
    (hwin : ∀ t u : ℝ, 0 < t → 0 < u → ∀ S : Set PathL, MeasurableSet S →
      P₁ ((fun ω => fvn_win t u (Y₁ ω)) ⁻¹' S) = P₂ ((fun ω => fvn_win t u (Y₂ ω)) ⁻¹' S)) :
    P₁.map Y₁ = P₂.map Y₂ := by
  refine ext_of_generate_finite fvn_cyl fvn_cyl_gen fvn_cyl_pi (fun S hS => ?_)
    (by rw [measure_univ, Measure.map_apply hm₂ MeasurableSet.univ, preimage_univ, measure_univ])
  have hSm : MeasurableSet S := by
    have := measurableSet_generateFrom (t := S) hS
    rw [← fvn_cyl_gen] at this; exact this
  obtain ⟨t, u, S', ht, hu, hS', hiff⟩ := fvn_cyl_win hS
  rw [Measure.map_apply hm₁ hSm, Measure.map_apply hm₂ hSm]
  have e₁ : P₁ (Y₁ ⁻¹' S) = P₁ ((fun ω => fvn_win t u (Y₁ ω)) ⁻¹' S') :=
    measure_congr (h₁.mono fun ω h => hiff _ h)
  have e₂ : P₂ (Y₂ ⁻¹' S) = P₂ ((fun ω => fvn_win t u (Y₂ ω)) ⁻¹' S') :=
    measure_congr (h₂.mono fun ω h => hiff _ h)
  rw [e₁, e₂, hwin t u ht hu S' hS']

end FV
