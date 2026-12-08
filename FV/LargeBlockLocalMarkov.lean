import FV.LargeBlockLocalShift

/-!
# FV §10, Lemma 39 (`lem:lb-local`): the counting step (l.4126-4135)

From the centered estimate `(lb-centered-local)` at the marked edge `0`
(`fvl_l_Centered`), translation invariance of `mu p` (`Sheffield.Proved.VC.mp_shiftBy`) and the
translation covariance `fvl_l_A_shift` give `P[¬𝒜_k(I)] ≤ u` for every `k ∈ I` at distance
`≥ ⌈dr⌉` from the ends of `I`; the expected number of bad indices is `≤ 2⌈dr⌉ + ur`, and
Markov's inequality yields `(lb-local)`. No measurability of `𝒜` is needed (measurable hulls).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- **The centered estimate `(lb-centered-local)`** (l.4120-4124), in bad-event form: for all
`d, u > 0` there are `a, b > 0` such that for large `r`, outside probability `u`, the local loop
event `𝒜_0([-⌈dr⌉, ⌈dr⌉]; a, b)` holds (thresholds based on `r`). -/
def fvl_l_Centered (p : unitInterval) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ u : ℝ, 0 < u → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    mu p {X | ¬ fvl_A X 0 (-(⌈d * r⌉₊ : ℤ)) (⌈d * r⌉₊ : ℤ) r a b} ≤ ENNReal.ofReal u

lemma fvl_l_preimage_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) (S : Set α) : μ (f ⁻¹' S) ≤ μ S := by
  calc μ (f ⁻¹' S) ≤ μ (f ⁻¹' toMeasurable μ S) :=
        measure_mono (preimage_mono (subset_toMeasurable μ S))
    _ = μ (toMeasurable μ S) :=
        hf.measure_preimage (measurableSet_toMeasurable μ S).nullMeasurableSet
    _ = μ S := measure_toMeasurable S

/-- Bad-index bound at a single index of the block. -/
lemma fvl_l_bad_le (p : unitInterval) {a b : ℝ} {r D : ℕ} {u : ℝ}
    (hG : mu p {X | ¬ fvl_A X 0 (-(D : ℤ)) (D : ℤ) r a b} ≤ ENNReal.ofReal u) (s k : ℤ) :
    mu p {X | ¬ fvl_A X k s (s + r - 1) r a b} ≤
      ENNReal.ofReal u + (if s + D ≤ k ∧ k + D ≤ s + r - 1 then 0 else 1) := by
  split_ifs with hk
  · rw [add_zero]
    refine le_trans (measure_mono ?_) ((fvl_l_preimage_le (Sheffield.Proved.VC.mp_shiftBy p k)
      _).trans hG)
    intro X hX hA
    apply hX
    have := fvl_l_A_shift k X hA
    rw [zero_add] at this
    exact fvl_l_A_mono X this (by omega) (by omega)
  · exact le_trans prob_le_one le_add_self

/-- **Counting step of Lemma 39**: Markov's inequality on the number of bad indices. -/
theorem fvl_l_count (p : unitInterval) {a b η u : ℝ} (hη : 0 < η) {r D : ℕ}
    (hG : mu p {X | ¬ fvl_A X 0 (-(D : ℤ)) (D : ℤ) r a b} ≤ ENNReal.ofReal u) (hu : 0 ≤ u)
    (hr : 0 < r) (hineq : u * r + 2 * D ≤ η * (η * r)) (s : ℤ) :
    ENNReal.ofReal (1 - η) ≤ mu p {X | (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} := by
  set S := Finset.Ico s (s + r)
  set E : ℤ → Set Seq := fun k => {X | ¬ fvl_A X k s (s + r - 1) r a b}
  set T : ℤ → Set Seq := fun k => toMeasurable (mu p) (E k)
  set f : Seq → ℝ≥0∞ := fun X => ∑ k ∈ S, (T k).indicator 1 X
  have hS : S.card = r := by simp [S]
  have hf : Measurable f :=
    Finset.measurable_sum _ fun k _ => measurable_one.indicator (measurableSet_toMeasurable _ _)
  -- integral of `f`
  have hint : ∫⁻ X, f X ∂(mu p) ≤ ENNReal.ofReal (u * r + 2 * D) := by
    rw [lintegral_finsetSum _ fun k _ =>
      measurable_one.indicator (measurableSet_toMeasurable _ _)]
    simp only [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    calc ∑ k ∈ S, mu p (E k)
        ≤ ∑ k ∈ S, (ENNReal.ofReal u +
            (if s + D ≤ k ∧ k + D ≤ s + r - 1 then 0 else 1)) :=
          Finset.sum_le_sum fun k _ => fvl_l_bad_le p hG s k
      _ = r * ENNReal.ofReal u +
            ((S.filter (fun k => ¬ (s + D ≤ k ∧ k + D ≤ s + r - 1))).card : ℝ≥0∞) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hS, nsmul_eq_mul]
          congr 1
          rw [← Finset.sum_boole]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp_all
      _ ≤ r * ENNReal.ofReal u + ((2 * D : ℕ) : ℝ≥0∞) := by
          gcongr
          calc (S.filter (fun k => ¬ (s + D ≤ k ∧ k + D ≤ s + r - 1))).card
              ≤ (Finset.Ico s (s + D) ∪ Finset.Ico (s + r - D) (s + r)).card := by
                apply Finset.card_le_card
                intro k hk
                simp only [S, Finset.mem_filter, Finset.mem_Ico] at hk
                simp only [Finset.mem_union, Finset.mem_Ico]
                omega
            _ ≤ (Finset.Ico s (s + D)).card + (Finset.Ico (s + r - D) (s + r)).card :=
                Finset.card_union_le _ _
            _ = 2 * D := by simp; omega
      _ = ENNReal.ofReal (u * r + 2 * D) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hu]
          simp [mul_comm]
  -- bad words have many bad indices
  have hbad : {X | ¬ (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} ⊆
      {X | ENNReal.ofReal (η * r) ≤ f X} := by
    intro X hX
    simp only [mem_setOf_eq, not_le] at hX ⊢
    have hc := Finset.card_filter_add_card_filter_not
      (s := S) (fun k => fvl_A X k s (s + r - 1) r a b)
    rw [hS] at hc
    have hng : fvl_nGood X s r a b = (S.filter (fun k => fvl_A X k s (s + r - 1) r a b)).card :=
      rfl
    set nb := (S.filter (fun k => ¬ fvl_A X k s (s + r - 1) r a b)).card
    have h1 : η * r ≤ (nb : ℝ) := by
      have : ((fvl_nGood X s r a b : ℕ) : ℝ) + nb = r := by rw [hng]; exact_mod_cast hc
      linarith
    calc ENNReal.ofReal (η * r) ≤ ENNReal.ofReal nb := ENNReal.ofReal_le_ofReal h1
      _ = ∑ k ∈ S, if ¬ fvl_A X k s (s + r - 1) r a b then (1 : ℝ≥0∞) else 0 := by
          rw [Finset.sum_boole]; simp [nb]
      _ ≤ f X := Finset.sum_le_sum fun k _ => by
          by_cases h : fvl_A X k s (s + r - 1) r a b
          · simp [h]
          · have : X ∈ T k := subset_toMeasurable _ _ (show X ∈ E k from h)
            simp [h, Set.indicator_of_mem this]
  -- Markov
  have hηr : 0 < η * r := mul_pos hη (by exact_mod_cast hr)
  have hM := mul_meas_ge_le_lintegral (μ := mu p) hf (ENNReal.ofReal (η * r))
  have hmb : mu p {X | ¬ (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} ≤ ENNReal.ofReal η := by
    have h0 : ENNReal.ofReal (η * r) ≠ 0 := by simpa using hηr
    have key : ENNReal.ofReal (η * r) * mu p {X | ¬ (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} ≤
        ENNReal.ofReal (η * r) * ENNReal.ofReal η := by
      calc _ ≤ ENNReal.ofReal (η * r) * mu p {X | ENNReal.ofReal (η * r) ≤ f X} := by
            gcongr
        _ ≤ ENNReal.ofReal (u * r + 2 * D) := hM.trans hint
        _ ≤ ENNReal.ofReal (η * r * η) := ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = _ := ENNReal.ofReal_mul hηr.le
    exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 key
  -- complement
  set Gd := {X | (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)}
  have hU : (1 : ℝ≥0∞) ≤ mu p Gd + mu p Gdᶜ := by
    rw [← measure_univ (μ := mu p), ← union_compl_self Gd]
    exact measure_union_le _ _
  have hcompl : Gdᶜ = {X | ¬ (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} := rfl
  rw [hcompl] at hU
  calc ENNReal.ofReal (1 - η) = 1 - ENNReal.ofReal η := by
        rw [ENNReal.ofReal_sub _ hη.le, ENNReal.ofReal_one]
    _ ≤ 1 - mu p {X | ¬ (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} := tsub_le_tsub_left hmb _
    _ ≤ mu p Gd := tsub_le_iff_right.2 hU

/-- **Lemma 39 (`lem:lb-local`), probabilistic part, from the centered estimate.** -/
theorem fvl_l_local_of_centered (p : unitInterval) (hC : fvl_l_Centered p) :
    ∀ η > 0, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - η) ≤ mu p {X | (1 - η) * r ≤ (fvl_nGood X s r a b : ℝ)} := by
  intro η hη
  have hd : 0 < η ^ 2 / 8 := by positivity
  have hu : 0 < η ^ 2 / 4 := by positivity
  obtain ⟨a, b, ha, hb, r₀, hr₀⟩ := hC _ hd _ hu
  refine ⟨a, b, ha, hb, max r₀ (⌈4 / η ^ 2⌉₊ + 1), fun r hr s => ?_⟩
  have hr1 : r₀ ≤ r := le_of_max_le_left hr
  have hr2 : ⌈4 / η ^ 2⌉₊ + 1 ≤ r := le_of_max_le_right hr
  have hrpos : 0 < r := by omega
  refine fvl_l_count p hη (hr₀ r hr1) hu.le hrpos ?_ s
  have hrR : 4 / η ^ 2 ≤ (r : ℝ) := by
    have := Nat.le_ceil (4 / η ^ 2)
    have : ((⌈4 / η ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hr2
    linarith
  have hD : ((⌈η ^ 2 / 8 * r⌉₊ : ℕ) : ℝ) ≤ η ^ 2 / 8 * r + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : 4 ≤ η ^ 2 * r := by
    rw [div_le_iff₀ (by positivity)] at hrR; linarith
  nlinarith

end FV
