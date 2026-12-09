import FV.Transfer48Defs

/-!
# FV result 48: compactness of modulus sets (Arzelà–Ascoli) and a generic tightness criterion
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace FV

/-- The defining property of the modulus set, for plain functions. -/
def fvu_oa_PP (η δ : ℕ → ℝ) (R : ℝ) (f : Icc (0 : ℝ) 1 → ℝ × ℝ) : Prop :=
  ‖f fvu_zero‖ ≤ R ∧ ∀ k, ∀ s t : Icc (0 : ℝ) 1, |(s : ℝ) - t| ≤ η k → ‖f s - f t‖ ≤ δ k

lemma fvu_oa_PP_isClosed (η δ : ℕ → ℝ) (R : ℝ) :
    IsClosed {f : Icc (0 : ℝ) 1 → ℝ × ℝ | fvu_oa_PP η δ R f} := by
  unfold fvu_oa_PP
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_le
    (show Continuous fun f : Icc (0 : ℝ) 1 → ℝ × ℝ => ‖f fvu_zero‖ by fun_prop)
    continuous_const) ?_
  refine isClosed_iInter fun k => isClosed_iInter fun s => isClosed_iInter fun t => ?_
  by_cases h : |(s : ℝ) - t| ≤ η k
  · simp only [h, true_implies, iInter_true]
    exact isClosed_le (show Continuous fun f : Icc (0 : ℝ) 1 → ℝ × ℝ => ‖f s - f t‖ by fun_prop)
      continuous_const
  · simp [h]

lemma fvu_oa_osc_closed (η δ : ℝ) : IsClosed {w : fvx_E 1 | fvu_OscLe w η δ} := by
  unfold fvu_OscLe
  simp only [ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
  by_cases h : |(s : ℝ) - t| ≤ η
  · simp only [h, true_implies, iInter_true]
    exact isClosed_le (show Continuous fun w : fvx_E 1 => ‖w s - w t‖ by fun_prop)
      continuous_const
  · simp [h]

lemma fvu_oa_osc_mono {w : fvx_E 1} {η η' δ : ℝ} (h : fvu_OscLe w η δ) (hη : η' ≤ η) :
    fvu_OscLe w η' δ := fun s t hst => h s t (hst.trans hη)

lemma fvu_oa_osc_exists (w : fvx_E 1) {δ : ℝ} (hδ : 0 < δ) : ∃ η, 0 < η ∧ fvu_OscLe w η δ := by
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous w.continuous) δ hδ
  refine ⟨η / 2, half_pos hη, fun s t hst => ?_⟩
  have : dist s t < η := by
    rw [Subtype.dist_eq, Real.dist_eq]; linarith
  have := h this
  rw [dist_eq_norm] at this
  exact this.le

/-- Bound by chaining. -/
lemma fvu_oa_PP_bound {f : Icc (0 : ℝ) 1 → ℝ × ℝ} {η δ : ℕ → ℝ} {R : ℝ} (hη : 0 < η 0)
    (hf : fvu_oa_PP η δ R f) (t : Icc (0 : ℝ) 1) :
    ‖f t‖ ≤ R + (⌈1 / η 0⌉₊ : ℝ) * δ 0 := by
  have hx : ∀ i : ℕ, min ((i : ℝ) * η 0) (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨le_min (by positivity) t.2.1, (min_le_right _ _).trans t.2.2⟩
  have key : ∀ i : ℕ, ‖f ⟨_, hx i⟩‖ ≤ R + (i : ℝ) * δ 0 := by
    intro i
    induction i with
    | zero =>
      have : (⟨_, hx 0⟩ : Icc (0 : ℝ) 1) = fvu_zero := by
        apply Subtype.ext; simp [fvu_zero, t.2.1]
      rw [this]; simpa using hf.1
    | succ i ih =>
      have hst : |((⟨_, hx (i + 1)⟩ : Icc (0 : ℝ) 1) : ℝ) - (⟨_, hx i⟩ : Icc (0 : ℝ) 1)| ≤ η 0 := by
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        simp only [sub_self, abs_zero]
        rw [max_le_iff]; push_cast
        refine ⟨?_, hη.le⟩
        rw [show ((i : ℝ) + 1) * η 0 - i * η 0 = η 0 by ring, abs_of_pos hη]
      have := hf.2 0 _ _ hst
      have h2 := norm_le_insert' (f ⟨_, hx (i + 1)⟩) (f ⟨_, hx i⟩)
      have e : ((i + 1 : ℕ) : ℝ) * δ 0 = i * δ 0 + δ 0 := by push_cast; ring
      rw [e]; linarith
  have hN : (t : ℝ) ≤ (⌈1 / η 0⌉₊ : ℝ) * η 0 := by
    have := Nat.le_ceil (1 / η 0)
    rw [div_le_iff₀ hη] at this
    linarith [t.2.2]
  have : (⟨_, hx ⌈1 / η 0⌉₊⟩ : Icc (0 : ℝ) 1) = t := Subtype.ext (min_eq_right hN)
  have k2 := key ⌈1 / η 0⌉₊
  rwa [this] at k2

/-- **Arzelà–Ascoli** for modulus sets. -/
theorem fvu_isCompact_osc (η δ : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hδ : Tendsto δ atTop (𝓝 0))
    (R : ℝ) : IsCompact {w : fvx_E 1 | ‖w fvu_zero‖ ≤ R ∧ ∀ k, fvu_OscLe w (η k) (δ k)} := by
  have hk : ∀ ε : ℝ, 0 < ε → ∃ k, δ k < ε := fun ε hε =>
    (hδ.eventually (gt_mem_nhds hε)).exists
  have himg : ContinuousMap.toFun ''
      {w : fvx_E 1 | ‖w fvu_zero‖ ≤ R ∧ ∀ k, fvu_OscLe w (η k) (δ k)} =
      {f | fvu_oa_PP η δ R f} := by
    ext f; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hf
      refine ⟨⟨f, Metric.continuous_iff.2 fun b ε hε => ?_⟩, hf, rfl⟩
      obtain ⟨k, hk⟩ := hk ε hε
      refine ⟨η k, hη k, fun a hab => ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq] at hab
      rw [dist_eq_norm]
      exact (hf.2 k a b hab.le).trans_lt hk
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [himg]
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ × ℝ)
        (R + (⌈1 / η 0⌉₊ : ℝ) * δ 0)) (fvu_oa_PP_isClosed η δ R) fun f hf => ?_
    intro t _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact fvu_oa_PP_bound (hη 0) hf t
  · refine (Metric.uniformEquicontinuous_iff.2 fun ε hε => ?_).equicontinuous
    obtain ⟨k, hk⟩ := hk ε hε
    refine ⟨η k, hη k, fun x y hxy w => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hxy
    rw [dist_eq_norm]
    exact (w.2.2 k x y hxy.le).trans_lt hk

lemma fvu_oa_ev_small {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (A : ℕ → Set Ω) (hA : ∀ m, MeasurableSet (A m)) (hanti : Antitone A)
    (hemp : ⋂ m, A m = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ν (A m) ≤ ENNReal.ofReal ε := by
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun m => (hA m).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hemp, measure_empty] at h
  exact h.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))

/-- **Generic tightness criterion.** -/
theorem fvu_tight_of_osc {Ω : Type*} [MeasurableSpace Ω] (Q : ℕ → Measure Ω)
    [∀ n, IsFiniteMeasure (Q n)] (W : ℕ → Ω → fvx_E 1) (hW : ∀ n, Measurable (W n))
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Q n {ω | R < ‖W n ω fvu_zero‖} ≤ ENNReal.ofReal ε)
    (hosc : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Q n {ω | ¬ fvu_OscLe (W n ω) η δ} ≤ ENNReal.ofReal ε) :
    fvt_TightAlong Q W := by
  intro ε hε
  have hev : ∀ (ε' : ℝ), 0 < ε' → ∀ (A : ℕ → ℕ → Set Ω), (∀ n m, MeasurableSet (A n m)) →
      (∀ n, Antitone (A n)) → (∀ n, ⋂ m, A n m = ∅) → ∀ N : ℕ,
      ∀ᶠ m in atTop, ∀ n ∈ {n : ℕ | n < N}, Q n (A n m) ≤ ENNReal.ofReal ε' :=
    fun ε' hε' A hA hanti hemp N => (Filter.eventually_all_finite (Set.finite_lt_nat N)).2
      fun n _ => fvu_oa_ev_small (Q n) (A n) (hA n) (hanti n) (hemp n) hε'
  -- the norm part
  obtain ⟨R, n₀, hR⟩ := h0 (ε / 2) (half_pos hε)
  have hmeasR : ∀ n (r : ℝ), MeasurableSet {ω | r < ‖W n ω fvu_zero‖} := fun n r =>
    measurableSet_lt measurable_const
      ((show Continuous fun w : fvx_E 1 => ‖w fvu_zero‖ by fun_prop).measurable.comp (hW n))
  obtain ⟨m₀, hm₀⟩ := (hev (ε / 2) (half_pos hε) (fun n m => {ω | (m : ℝ) < ‖W n ω fvu_zero‖})
    (fun n m => hmeasR n m)
    (fun n m m' hmm' ω (h : (m' : ℝ) < _) => lt_of_le_of_lt (Nat.cast_le.2 hmm') h)
    (fun n => by
      ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨m, hm⟩ := exists_nat_gt ‖W n ω fvu_zero‖
      exact ⟨m, hm.le⟩) n₀).exists
  -- the oscillation part
  set e : ℕ → ℝ := fun k => ε / 2 / 2 / 2 ^ k with he
  have he0 : ∀ k, 0 < e k := fun k => by simp only [he]; positivity
  have hd0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose η' hη' n' hn' using fun k => hosc (e k) (1 / ((k : ℝ) + 1)) (he0 k) (hd0 k)
  have hmeasO : ∀ n (a b : ℝ), MeasurableSet {ω | ¬ fvu_OscLe (W n ω) a b} := fun n a b =>
    hW n (fvu_oa_osc_closed a b).measurableSet.compl
  have hm : ∀ k, ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ η' k ∧ ∀ n ∈ {n : ℕ | n < n' k},
      Q n {ω | ¬ fvu_OscLe (W n ω) (1 / ((m : ℝ) + 1)) (1 / ((k : ℝ) + 1))} ≤
        ENNReal.ofReal (e k) := by
    intro k
    have h1 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ η' k := by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hη' k)
      refine eventually_atTop.2 ⟨m, fun m' hm' => le_trans ?_ hm.le⟩
      gcongr
    refine (h1.and (hev (e k) (he0 k)
      (fun n m => {ω | ¬ fvu_OscLe (W n ω) (1 / ((m : ℝ) + 1)) (1 / ((k : ℝ) + 1))})
      (fun n m => hmeasO n _ _) (fun n m m' hmm' ω h h' => h (fvu_oa_osc_mono h' (by gcongr)))
      (fun n => ?_) (n' k))).exists
    ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_not]
    obtain ⟨a, ha, hoa⟩ := fvu_oa_osc_exists (W n ω) (hd0 k)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
    exact ⟨m, fvu_oa_osc_mono hoa hm.le⟩
  choose m hm1 hm2 using hm
  refine ⟨{w : fvx_E 1 | ‖w fvu_zero‖ ≤ max R m₀ ∧
      ∀ k, fvu_OscLe w (1 / ((m k : ℝ) + 1)) (1 / ((k : ℝ) + 1))},
    fvu_isCompact_osc _ _ (fun k => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat _,
    fun n => ?_⟩
  have hsub : {ω | W n ω ∉ {w : fvx_E 1 | ‖w fvu_zero‖ ≤ max R m₀ ∧
      ∀ k, fvu_OscLe w (1 / ((m k : ℝ) + 1)) (1 / ((k : ℝ) + 1))}} ⊆
      {ω | max R m₀ < ‖W n ω fvu_zero‖} ∪
        ⋃ k, {ω | ¬ fvu_OscLe (W n ω) (1 / ((m k : ℝ) + 1)) (1 / ((k : ℝ) + 1))} := by
    intro ω hω
    simp only [mem_ofPred_eq, not_and_or, not_le, not_forall] at hω
    rcases hω with h | ⟨k, hk⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨k, hk⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hA : Q n {ω | max R m₀ < ‖W n ω fvu_zero‖} ≤ ENNReal.ofReal (ε / 2) := by
    rcases le_or_gt n₀ n with h | h
    · exact (measure_mono (s := {ω | max R (m₀ : ℝ) < ‖W n ω fvu_zero‖})
        (t := {ω | R < ‖W n ω fvu_zero‖})
        fun ω hω => lt_of_le_of_lt (le_max_left R (m₀ : ℝ)) hω).trans (hR n h)
    · exact (measure_mono (s := {ω | max R (m₀ : ℝ) < ‖W n ω fvu_zero‖})
        (t := {ω | (m₀ : ℝ) < ‖W n ω fvu_zero‖})
        fun ω hω => lt_of_le_of_lt (le_max_right R (m₀ : ℝ)) hω).trans (hm₀ n h)
  have hB : Q n (⋃ k, {ω | ¬ fvu_OscLe (W n ω) (1 / ((m k : ℝ) + 1)) (1 / ((k : ℝ) + 1))}) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (measure_iUnion_le _).trans ?_
    rw [show ε / 2 = ∑' k, e k from (tsum_geometric_two' (ε / 2)).symm,
      ENNReal.ofReal_tsum_of_nonneg (fun k => (he0 k).le) (summable_geometric_two' _)]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rcases le_or_gt (n' k) n with h | h
    · exact (measure_mono
        (s := {ω | ¬ fvu_OscLe (W n ω) (1 / ((m k : ℝ) + 1)) (1 / ((k : ℝ) + 1))})
        (t := {ω | ¬ fvu_OscLe (W n ω) (η' k) (1 / ((k : ℝ) + 1))})
        fun ω hω h' => hω (fvu_oa_osc_mono h' (hm1 k))).trans (hn' k n h)
    · exact hm2 k n h
  calc _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hA hB
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end FV
