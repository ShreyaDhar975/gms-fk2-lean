import FV.ShieldRegNum

/-!
# FV §7.2: from the small-buffer bound to inverse moments (Corollary `shield-inverse`)
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace FV

/-- Dyadic layer-cake bound (l.2934-2942): if `μ{X ∈ G, f(X) ≤ ζL} ≤ C ζ^{s+1} μ(G)` for all
`ζ ≥ 1/L`, then `∫_G (L/(f+1))^s dμ ≤ (1 + 2^{s+1} C) μ(G)`. -/
lemma fvd_R_moment {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) {L : ℕ} (hL : 1 ≤ L) (G : Set α) (f : α → ℕ)
    (h : ∀ ζ : ℝ, 1 / (L : ℝ) ≤ ζ →
      (μ {X | X ∈ G ∧ (f X : ℝ) ≤ ζ * L}).toReal ≤ C * ζ ^ (s + 1) * (μ G).toReal) :
    ∫⁻ X, G.indicator (fun X => ENNReal.ofReal (((L : ℝ) / (f X + 1)) ^ s)) X ∂μ ≤
      ENNReal.ofReal (1 + 2 ^ (s + 1) * C) * μ G := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set A : ℕ → Set α := fun i => {X | X ∈ G ∧ (f X : ℝ) + 1 ≤ L / 2 ^ i}
  set w : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal ((2 : ℝ) ^ (s * ((i : ℝ) + 1)))
  set g : α → ℝ≥0∞ := fun X => (toMeasurable μ G).indicator 1 X +
    ∑' i, w i * (toMeasurable μ (A i)).indicator 1 X
  have hpt : ∀ X, G.indicator (fun X => ENNReal.ofReal (((L : ℝ) / (f X + 1)) ^ s)) X ≤ g X := by
    intro X
    by_cases hX : X ∈ G
    · rw [Set.indicator_of_mem hX]
      set t := (L : ℝ) / (f X + 1)
      have ht0 : 0 < t := by positivity
      rcases lt_or_ge t 1 with ht1 | ht1
      · refine le_trans ?_ le_self_add
        rw [Set.indicator_of_mem (subset_toMeasurable μ G hX)]
        simp only [Pi.one_apply]
        exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one ht0.le ht1.le hs.le)
      · set n := ⌊t⌋₊
        have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht1)
        set i := Nat.log 2 n
        have h2i : ((2 : ℕ) ^ i : ℝ) ≤ t :=
          le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) (Nat.floor_le ht0.le)
        have h2i' : t < (2 : ℝ) ^ (i + 1) := lt_of_lt_of_le (Nat.lt_floor_add_one t)
          (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n)
        have hXA : X ∈ A i := by
          refine ⟨hX, ?_⟩
          push_cast at h2i
          rw [le_div_iff₀ (by positivity)]
          have := (le_div_iff₀ (show (0 : ℝ) < f X + 1 by positivity)).1 h2i
          linarith
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (ENNReal.le_tsum i)
        rw [Set.indicator_of_mem (subset_toMeasurable μ (A i) hXA)]
        simp only [Pi.one_apply, mul_one, w]
        apply ENNReal.ofReal_le_ofReal
        calc t ^ s ≤ ((2 : ℝ) ^ (i + 1)) ^ s := Real.rpow_le_rpow ht0.le h2i'.le hs.le
          _ = (2 : ℝ) ^ (s * ((i : ℝ) + 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
    · rw [Set.indicator_of_notMem hX]; exact zero_le
  have hmA : ∀ i, μ (A i) ≤ ENNReal.ofReal (C * (1 / 2 ^ i) ^ (s + 1)) * μ G := by
    intro i
    by_cases hi : (2 : ℝ) ^ i ≤ L
    · have hζ : 1 / (L : ℝ) ≤ 1 / 2 ^ i :=
        one_div_le_one_div_of_le (by positivity) hi
      have hsub : A i ⊆ {X | X ∈ G ∧ (f X : ℝ) ≤ (1 / 2 ^ i) * L} := by
        rintro X ⟨hX, hf⟩
        refine ⟨hX, ?_⟩
        rw [one_div_mul_eq_div]; linarith
      calc μ (A i) ≤ μ {X | X ∈ G ∧ (f X : ℝ) ≤ (1 / 2 ^ i) * L} := measure_mono hsub
        _ = ENNReal.ofReal (μ {X | X ∈ G ∧ (f X : ℝ) ≤ (1 / 2 ^ i) * L}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C * (1 / 2 ^ i) ^ (s + 1) * (μ G).toReal) :=
            ENNReal.ofReal_le_ofReal (h _ hζ)
        _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have : A i = ∅ := by
        ext X; simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hf
        push Not at hi
        have : (L : ℝ) / 2 ^ i < 1 := by rw [div_lt_one (by positivity)]; exact hi
        have : (0 : ℝ) ≤ f X := by positivity
        linarith
      rw [this, measure_empty]; exact zero_le
  have hw : ∀ i, w i * ENNReal.ofReal (C * (1 / 2 ^ i) ^ (s + 1)) =
      ENNReal.ofReal (2 ^ s * C) * 2⁻¹ ^ i := by
    intro i
    simp only [w]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show (2⁻¹ : ℝ≥0∞) ^ i = ENNReal.ofReal ((1 / 2) ^ i) by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : (2 : ℝ) ^ (s * ((i : ℝ) + 1)) = 2 ^ s * ((2 : ℝ) ^ i) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      ring_nf
    have e2 : ((1 : ℝ) / 2 ^ i) ^ (s + 1) = ((1 : ℝ) / 2 ^ i) ^ s * (1 / 2 ^ i) :=
      Real.rpow_add_one (by positivity) s
    have e3 : ((2 : ℝ) ^ i) ^ s * ((1 : ℝ) / 2 ^ i) ^ s = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_one_div_cancel (by positivity),
        Real.one_rpow]
    rw [e1, e2, one_div_pow]
    calc 2 ^ s * ((2 : ℝ) ^ i) ^ s * (C * ((1 / 2 ^ i) ^ s * (1 / 2 ^ i)))
        = 2 ^ s * C * (((2 : ℝ) ^ i) ^ s * (1 / 2 ^ i) ^ s) * (1 / 2 ^ i) := by ring
      _ = _ := by rw [e3]; ring
  calc ∫⁻ X, G.indicator (fun X => ENNReal.ofReal (((L : ℝ) / (f X + 1)) ^ s)) X ∂μ
      ≤ ∫⁻ X, g X ∂μ := lintegral_mono hpt
    _ = μ G + ∑' i, w i * μ (A i) := by
        simp only [g]
        rw [lintegral_add_left ((measurable_one.indicator (measurableSet_toMeasurable μ G))),
          lintegral_tsum (fun i => ((measurable_one.indicator
            (measurableSet_toMeasurable μ (A i))).const_mul _).aemeasurable)]
        simp only [lintegral_const_mul _ (measurable_one.indicator (measurableSet_toMeasurable _ _)),
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    _ ≤ μ G + ∑' i, ENNReal.ofReal (2 ^ s * C) * 2⁻¹ ^ i * μ G := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => ?_)
        calc w i * μ (A i) ≤ w i * (ENNReal.ofReal (C * (1 / 2 ^ i) ^ (s + 1)) * μ G) :=
              mul_le_mul' le_rfl (hmA i)
          _ = _ := by rw [← mul_assoc, hw]
    _ = μ G + ENNReal.ofReal (2 ^ s * C) * 2 * μ G := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.one_sub_inv_two, inv_inv]
    _ = ENNReal.ofReal (1 + 2 ^ (s + 1) * C) * μ G := by
        have e : ENNReal.ofReal (1 + 2 ^ (s + 1) * C) = 1 + ENNReal.ofReal (2 ^ s * C) * 2 := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
            Real.rpow_add_one (by norm_num), show (2 : ℝ) ^ s * 2 * C = 2 ^ s * C * 2 by ring,
            ENNReal.ofReal_mul (by positivity)]
          norm_num
        rw [e]; ring

end FV
