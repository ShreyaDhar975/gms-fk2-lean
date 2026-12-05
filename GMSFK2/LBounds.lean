import GMSFK2.IIDBounds

/-!
# Length bound for iid sums of second coordinates

In the iid model, let `ξ_i = (ω i).2 ∈ ℤ` and `S_m = ∑_{i<m} ξ_i` (`SL`). Assume
* `P(|ξ| ≥ j+1) ≤ C₁/(j+1)` (tail bound), and
* tightness of `S_m/m`: `P(|S_m| > M m) ≤ 1/8` for `m ≥ n₀`.

Then `P(|S_m| ≥ R) ≤ C m / R` (`iid_length`).

The proof first bounds the truncated means `μ_K = E[ξ; |ξ| ≤ K]` uniformly in `K` (`μtr_bdd`), using
tightness, truncation and Chebyshev. Then it uses truncation at `R` and Chebyshev again. This
replaces the paper's argument via strict stability, which fails for skewed `1`-stable laws.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

/-- Truncation at level `K`. -/
def trc (K x : ℝ) : ℝ := if |x| ≤ K then x else 0

lemma trc_abs_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |trc K x| ≤ K := by
  unfold trc; split_ifs with h
  · exact h
  · simpa using hK

lemma sum_sq_ind (n N : ℕ) :
    ∑ j ∈ range N, (if j + 1 ≤ n then 2 * j + 1 else 0) = (min n N) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    rcases le_or_gt (N + 1) n with h | h
    · rw [if_pos h, min_eq_right (by omega), min_eq_right h]; ring
    · rw [if_neg (by omega), min_eq_left (by omega), min_eq_left (by omega), add_zero]

/-- Partial sums of second coordinates. -/
def SL (m : ℕ) (ω : ℕ → ℕ × ℤ) : ℝ := ((Ssum m ω).2 : ℝ)

/-- Truncated partial sums. -/
def SLt (K : ℝ) (m : ℕ) (ω : ℕ → ℕ × ℤ) : ℝ := ∑ i ∈ range m, trc K ((ω i).2 : ℝ)

/-- Truncated mean. -/
def μtr (ν : ℕ × ℤ → ℝ≥0∞) (K : ℝ) : ℝ := ∫ z, trc K (z.2 : ℝ) ∂(pmfMeasure ν)

lemma SL_eq (m : ℕ) (ω : ℕ → ℕ × ℤ) : SL m ω = ∑ i ∈ range m, ((ω i).2 : ℝ) := by
  simp [SL, Ssum, Prod.snd_sum]

lemma cast_natAbs_real (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma C1_nonneg {ν : ℕ × ℤ → ℝ≥0∞} {C1 : ℝ}
    (hT : ∀ j : ℕ, (pmfMeasure ν {z | j + 1 ≤ z.2.natAbs}).toReal ≤ C1 / (j + 1)) : 0 ≤ C1 := by
  have : 0 ≤ C1 / (((0 : ℕ) : ℝ) + 1) := ENNReal.toReal_nonneg.trans (hT 0)
  simpa using this

variable {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1)
include hν

lemma iidP_integral_coord (F : ℕ × ℤ → ℝ) (i : ℕ) :
    ∫ ω, F (ω i) ∂(iidP ν) = ∫ z, F z ∂(pmfMeasure ν) := by
  haveI := isProb_pmfMeasure hν
  have hmap : (iidP ν).map (fun ω => ω i) = pmfMeasure ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => pmfMeasure ν) i).map_eq
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable]

lemma integrable_trc {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun z : ℕ × ℤ => trc K (z.2 : ℝ)) (pmfMeasure ν) := by
  haveI := isProb_pmfMeasure hν
  exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable K
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact trc_abs_le hK _)

variable (C1 : ℝ)
  (hT : ∀ j : ℕ, (pmfMeasure ν {z | j + 1 ≤ z.2.natAbs}).toReal ≤ C1 / (j + 1))
include hT

lemma moment2 {K : ℝ} (hK : 0 ≤ K) :
    ∫ z, (trc K (z.2 : ℝ)) ^ 2 ∂(pmfMeasure ν) ≤ 2 * C1 * K := by
  haveI := isProb_pmfMeasure hν
  have hC1 := C1_nonneg hT
  set N := ⌊K⌋₊
  set S : ℕ → Set (ℕ × ℤ) := fun j => {z | j + 1 ≤ z.2.natAbs} with hSdef
  have hS : ∀ j, MeasurableSet (S j) := fun j => (Set.to_countable _).measurableSet
  have hSi : ∀ j : ℕ, Integrable (fun z => (2 * (j : ℝ) + 1) * (S j).indicator 1 z) (pmfMeasure ν) :=
    fun j => ((integrable_const (1 : ℝ)).indicator (hS j)).const_mul _
  have hpt : ∀ z : ℕ × ℤ, (trc K (z.2 : ℝ)) ^ 2 ≤
      ∑ j ∈ range N, (2 * (j : ℝ) + 1) * (S j).indicator 1 z := by
    intro z
    have key : ((min z.2.natAbs N : ℕ) : ℝ) ^ 2 =
        ∑ j ∈ range N, (2 * (j : ℝ) + 1) * (S j).indicator 1 z := by
      have := sum_sq_ind z.2.natAbs N
      rw [← Nat.cast_pow, ← this]; push_cast
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j + 1 ≤ z.2.natAbs
      · rw [if_pos h, Set.indicator_of_mem (show z ∈ S j from h)]; simp
      · rw [if_neg h, Set.indicator_of_notMem (show z ∉ S j from h)]; simp
    rw [← key]
    unfold trc; split_ifs with h
    · have hn : z.2.natAbs ≤ N := Nat.le_floor (by rw [cast_natAbs_real]; exact h)
      rw [min_eq_left hn, cast_natAbs_real, sq_abs]
    · rw [zero_pow two_ne_zero]; positivity
  have hint2 : Integrable (fun z : ℕ × ℤ => (trc K (z.2 : ℝ)) ^ 2) (pmfMeasure ν) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (K ^ 2)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (trc_abs_le hK _) 2)
  calc ∫ z, (trc K (z.2 : ℝ)) ^ 2 ∂(pmfMeasure ν)
      ≤ ∫ z, ∑ j ∈ range N, (2 * (j : ℝ) + 1) * (S j).indicator 1 z ∂(pmfMeasure ν) :=
        integral_mono hint2 (integrable_finsetSum _ fun j _ => hSi j) hpt
    _ = ∑ j ∈ range N, (2 * (j : ℝ) + 1) * (pmfMeasure ν (S j)).toReal := by
        rw [integral_finsetSum _ fun j _ => hSi j]
        refine sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_indicator_one (hS j), measureReal_def]
    _ ≤ ∑ _j ∈ range N, 2 * C1 := by
        refine sum_le_sum fun j _ => ?_
        calc (2 * (j : ℝ) + 1) * (pmfMeasure ν (S j)).toReal
            ≤ (2 * (j : ℝ) + 1) * (C1 / (j + 1)) :=
              mul_le_mul_of_nonneg_left (hT j) (by positivity)
          _ = C1 * ((2 * (j : ℝ) + 1) / (j + 1)) := by ring
          _ ≤ C1 * 2 := mul_le_mul_of_nonneg_left
              (by rw [div_le_iff₀ (by positivity)]; linarith) hC1
          _ = 2 * C1 := by ring
    _ = 2 * C1 * N := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * C1 * K := mul_le_mul_of_nonneg_left (Nat.floor_le hK) (by positivity)

lemma tail_gt {K : ℝ} (hK : 0 < K) :
    (pmfMeasure ν {z | K < |(z.2 : ℝ)|}).toReal ≤ C1 / K := by
  haveI := isProb_pmfMeasure hν
  have hC1 := C1_nonneg hT
  have hsub : {z : ℕ × ℤ | K < |(z.2 : ℝ)|} ⊆ {z | ⌊K⌋₊ + 1 ≤ z.2.natAbs} := by
    intro z hz
    have hz' : K < ((z.2.natAbs : ℕ) : ℝ) := by rw [cast_natAbs_real]; exact hz
    exact Nat.succ_le_of_lt ((Nat.floor_lt hK.le).2 hz')
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ((hT _).trans ?_)
  exact div_le_div_of_nonneg_left hC1 hK (Nat.lt_floor_add_one K).le

lemma prob_ne_trunc {K : ℝ} (hK : 0 < K) (m : ℕ) :
    (iidP ν).real {ω | SL m ω ≠ SLt K m ω} ≤ m * (C1 / K) := by
  haveI := isProb_iidP hν
  have hsub : {ω | SL m ω ≠ SLt K m ω} ⊆
      ⋃ i ∈ range m, {ω : ℕ → ℕ × ℤ | ω i ∈ {z : ℕ × ℤ | K < |(z.2 : ℝ)|}} := by
    intro ω hω
    by_contra hne
    simp only [Set.mem_iUnion, not_exists] at hne
    apply hω
    rw [SL_eq]; unfold SLt
    refine sum_congr rfl fun i hi => ?_
    have : ¬ K < |((ω i).2 : ℝ)| := fun h => hne i hi h
    unfold trc; rw [if_pos (not_lt.1 this)]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc ∑ i ∈ range m, (iidP ν).real {ω : ℕ → ℕ × ℤ | ω i ∈ {z : ℕ × ℤ | K < |(z.2 : ℝ)|}}
      ≤ ∑ _i ∈ range m, C1 / K := sum_le_sum fun i _ => by
        rw [iidP_real_coord hν]; exact tail_gt hν C1 hT hK
    _ = m * (C1 / K) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Chebyshev for truncated sums.** -/
lemma cheb {K : ℝ} (hK : 0 ≤ K) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (iidP ν).real {ω | a ≤ |SLt K m ω - m * μtr ν K|} ≤ m * (2 * C1 * K) / a ^ 2 := by
  haveI := isProb_iidP hν
  haveI := isProb_pmfMeasure hν
  set g : ℕ × ℤ → ℝ := fun z => trc K (z.2 : ℝ) with hg
  set Y : ℕ → (ℕ → ℕ × ℤ) → ℝ := fun i => g ∘ fun ω => ω i with hY
  have hI : iIndepFun (fun i (ω : ℕ → ℕ × ℤ) => ω i) (iidP ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => pmfMeasure ν) (X := fun _ => id) fun _ => measurable_id
  have hIY : iIndepFun Y (iidP ν) := hI.comp (fun _ => g) fun _ => measurable_of_countable _
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    (measurable_of_countable g).comp (measurable_pi_apply i)
  have hYL : ∀ i, MemLp (Y i) 2 (iidP ν) := fun i =>
    MemLp.of_bound (hYm i).aestronglyMeasurable K (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact trc_abs_le hK _)
  have hsumY : SLt K m = ∑ i ∈ range m, Y i := by
    funext ω; simp [SLt, Y, g, Finset.sum_apply]
  have hmean : (iidP ν)[SLt K m] = m * μtr ν K := by
    show ∫ ω, ∑ i ∈ range m, g (ω i) ∂(iidP ν) = _
    rw [integral_finsetSum (f := fun i (ω : ℕ → ℕ × ℤ) => g (ω i)) _
      fun i _ => (hYL i).integrable one_le_two]
    rw [Finset.sum_congr rfl fun i _ => iidP_integral_coord hν g i, sum_const, card_range,
      nsmul_eq_mul]
    rfl
  have hvar : variance (SLt K m) (iidP ν) ≤ m * (2 * C1 * K) := by
    rw [hsumY, IndepFun.variance_sum (fun i _ => hYL i) (fun i _ j _ hij => hIY.indepFun hij)]
    calc ∑ i ∈ range m, variance (Y i) (iidP ν) ≤ ∑ _i ∈ range m, 2 * C1 * K :=
          sum_le_sum fun i _ => by
            refine (variance_le_expectation_sq (hYm i).aestronglyMeasurable).trans ?_
            have : (iidP ν)[Y i ^ 2] = ∫ z, g z ^ 2 ∂(pmfMeasure ν) :=
              iidP_integral_coord hν (fun z => g z ^ 2) i
            rw [this]; exact moment2 hν C1 hT hK
      _ = m * (2 * C1 * K) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hmemL : MemLp (SLt K m) 2 (iidP ν) := by
    rw [hsumY]; exact memLp_finsetSum' _ fun i _ => hYL i
  have h := meas_ge_le_variance_div_sq hmemL ha
  rw [hmean] at h
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right hvar (sq_nonneg a)

omit hT in
lemma abs_μtr_le {K : ℝ} (hK : 0 ≤ K) : |μtr ν K| ≤ K := by
  haveI := isProb_pmfMeasure hν
  unfold μtr
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ z, |trc K (z.2 : ℝ)| ∂(pmfMeasure ν) ≤ ∫ _z, K ∂(pmfMeasure ν) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const K)
          (ae_of_all _ fun z => trc_abs_le hK _)
    _ = K := by simp

omit hT in
lemma μtr_diff {K K' : ℝ} (hK' : 0 ≤ K') (hKK : K' ≤ K) :
    |μtr ν K - μtr ν K'| ≤ K * (pmfMeasure ν {z | K' < |(z.2 : ℝ)|}).toReal := by
  haveI := isProb_pmfMeasure hν
  have hK : 0 ≤ K := hK'.trans hKK
  set S : Set (ℕ × ℤ) := {z | K' < |(z.2 : ℝ)|}
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  unfold μtr
  rw [← integral_sub (integrable_trc hν hK) (integrable_trc hν hK')]
  refine abs_integral_le_integral_abs.trans ?_
  have hpt : ∀ z : ℕ × ℤ, |trc K (z.2 : ℝ) - trc K' (z.2 : ℝ)| ≤ K * S.indicator 1 z := by
    intro z
    have hind0 : 0 ≤ S.indicator (1 : ℕ × ℤ → ℝ) z :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    unfold trc
    split_ifs with h1 h2 h2
    · rw [sub_self, abs_zero]; exact mul_nonneg hK hind0
    · rw [sub_zero, Set.indicator_of_mem (show z ∈ S from not_le.1 h2), Pi.one_apply, mul_one]
      exact h1
    · exact absurd (h2.trans hKK) h1
    · rw [sub_self, abs_zero]; exact mul_nonneg hK hind0
  calc ∫ z, |trc K (z.2 : ℝ) - trc K' (z.2 : ℝ)| ∂(pmfMeasure ν)
      ≤ ∫ z, K * S.indicator 1 z ∂(pmfMeasure ν) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (((integrable_const (1 : ℝ)).indicator hS).const_mul _) (ae_of_all _ hpt)
    _ = K * (pmfMeasure ν S).toReal := by
        rw [integral_const_mul, integral_indicator_one hS, measureReal_def]

/-- **Truncated means are bounded.** -/
theorem μtr_bdd (M : ℝ) (n0 : ℕ)
    (hTight : ∀ m : ℕ, n0 ≤ m → (iidP ν).real {ω | M * m < |SL m ω|} ≤ 1 / 8) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ K : ℝ, 0 ≤ K → |μtr ν K| ≤ M0 := by
  haveI := isProb_iidP hν
  have hC1 := C1_nonneg hT
  set K := 8 * C1 + 1 with hKdef
  have hK : 0 < K := by positivity
  set A := 16 * C1 * K + 1 with hAdef
  have hA0 : 0 ≤ 16 * C1 * K := by positivity
  have hA1 : 1 ≤ A := by linarith
  set n1 := max n0 1
  have hlev : ∀ m : ℕ, n1 ≤ m → |μtr ν (K * m)| ≤ A + M := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hKm : 0 < K * m := by positivity
    set B1 := {ω : ℕ → ℕ × ℤ | M * m < |SL m ω|}
    set B2 := {ω | SL m ω ≠ SLt (K * m) m ω}
    set B3 := {ω | A * m ≤ |SLt (K * m) m ω - m * μtr ν (K * m)|}
    have h1 : (iidP ν).real B1 ≤ 1 / 8 := hTight m (le_trans (le_max_left _ _) hm)
    have h2 : (iidP ν).real B2 ≤ 1 / 8 := by
      refine (prob_ne_trunc hν C1 hT hKm m).trans ?_
      rw [show (m : ℝ) * (C1 / (K * m)) = C1 / K by field_simp, div_le_iff₀ hK]; linarith
    have h3 : (iidP ν).real B3 ≤ 1 / 8 := by
      refine (cheb hν C1 hT hKm.le m (by positivity : 0 < A * m)).trans ?_
      rw [show (m : ℝ) * (2 * C1 * (K * m)) / (A * m) ^ 2 = 2 * C1 * K / A ^ 2 by
        field_simp]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hU : (iidP ν).real (B1 ∪ B2 ∪ B3) < 1 := by
      have := measureReal_union_le (μ := iidP ν) (B1 ∪ B2) B3
      have := measureReal_union_le (μ := iidP ν) B1 B2
      linarith
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ B1 ∪ B2 ∪ B3 := by
      by_contra hne
      push_neg at hne
      rw [Set.eq_univ_of_forall hne, probReal_univ] at hU
      linarith
    simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hω
    have hb1' : |SL m ω| ≤ M * m := not_lt.1 hb1
    have hb2' : SL m ω = SLt (K * m) m ω := not_not.1 hb2
    have hb3' : |SLt (K * m) m ω - m * μtr ν (K * m)| < A * m := not_le.1 hb3
    have habs := abs_sub_abs_le_abs_sub ((m : ℝ) * μtr ν (K * m)) (SLt (K * m) m ω)
    rw [abs_sub_comm, abs_mul, Nat.abs_cast] at habs
    rw [← hb2'] at hb3' habs
    have h : (m : ℝ) * |μtr ν (K * m)| < m * (A + M) := by nlinarith
    exact (lt_of_mul_lt_mul_left h hm0.le).le
  refine ⟨max (A + M + 2 * C1) (K * n1), le_max_of_le_right (by positivity), fun R hR => ?_⟩
  set m := ⌊R / K⌋₊ with hmdef
  by_cases hm : n1 ≤ m
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
    have hKm : 0 < K * m := by positivity
    have hKmR : K * m ≤ R := by
      have := Nat.floor_le (div_nonneg hR hK.le)
      rw [← hmdef, le_div_iff₀ hK] at this; linarith
    have hRK : R < 2 * (K * m) := by
      have := Nat.lt_floor_add_one (R / K)
      rw [← hmdef, div_lt_iff₀ hK] at this; nlinarith
    have hd := μtr_diff hν hKm.le hKmR
    have ht := tail_gt hν C1 hT hKm
    have h2 : R * (pmfMeasure ν {z | K * m < |(z.2 : ℝ)|}).toReal ≤ 2 * C1 := by
      calc R * (pmfMeasure ν {z | K * m < |(z.2 : ℝ)|}).toReal ≤ R * (C1 / (K * m)) :=
            mul_le_mul_of_nonneg_left ht hR
        _ ≤ 2 * C1 := by
            rw [mul_div_assoc', div_le_iff₀ hKm]; nlinarith
    have hl := hlev m hm
    have := abs_sub_abs_le_abs_sub (μtr ν R) (μtr ν (K * m))
    exact le_max_of_le_left (by linarith)
  · push_neg at hm
    have hm' : (m : ℝ) + 1 ≤ n1 := by exact_mod_cast hm
    have hRK : R < K * n1 := by
      have := Nat.lt_floor_add_one (R / K)
      rw [← hmdef, div_lt_iff₀ hK] at this; nlinarith
    exact le_max_of_le_right ((abs_μtr_le hν hR).trans hRK.le)

/-- **Length bound for iid sums.** -/
theorem iid_length (M : ℝ) (n0 : ℕ)
    (hTight : ∀ m : ℕ, n0 ≤ m → (iidP ν).real {ω | M * m < |SL m ω|} ≤ 1 / 8) :
    ∃ C : ℝ, ∀ m : ℕ, ∀ R : ℝ, 0 < R → (iidP ν).real {ω | R ≤ |SL m ω|} ≤ C * m / R := by
  haveI := isProb_iidP hν
  obtain ⟨M0, hM0, hμ⟩ := μtr_bdd hν C1 hT M n0 hTight
  have hC1 := C1_nonneg hT
  refine ⟨9 * C1 + 2 * M0, fun m R hR => ?_⟩
  by_cases hcase : 2 * (m * M0) ≤ R
  · have hsub : {ω | R ≤ |SL m ω|} ⊆
        {ω | SL m ω ≠ SLt R m ω} ∪ {ω | R / 2 ≤ |SLt R m ω - m * μtr ν R|} := by
      intro ω hω
      have hω' : R ≤ |SL m ω| := hω
      by_contra hne
      simp only [Set.mem_union, not_or] at hne
      obtain ⟨h1, h2⟩ := hne
      have h1' : SL m ω = SLt R m ω := not_not.1 h1
      have h2' : |SLt R m ω - m * μtr ν R| < R / 2 := not_le.1 h2
      have hμR : |(m : ℝ) * μtr ν R| ≤ m * M0 := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hμ R hR.le) (Nat.cast_nonneg _)
      have := abs_sub_abs_le_abs_sub (SLt R m ω) (m * μtr ν R)
      rw [h1'] at hω'
      linarith
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have h1 := prob_ne_trunc hν C1 hT hR m
    have h2 := cheb hν C1 hT hR.le m (half_pos hR)
    rw [show (m : ℝ) * (2 * C1 * R) / (R / 2) ^ 2 = 8 * C1 * m / R by field_simp; ring] at h2
    rw [show (m : ℝ) * (C1 / R) = C1 * m / R by ring] at h1
    have e : (9 * C1 + 2 * M0) * m / R = C1 * m / R + 8 * C1 * m / R + 2 * M0 * m / R := by ring
    rw [e]
    have : 0 ≤ 2 * M0 * m / R := by positivity
    linarith
  · push_neg at hcase
    refine measureReal_le_one.trans ?_
    rw [le_div_iff₀ hR]
    nlinarith [mul_nonneg hC1 (Nat.cast_nonneg (α := ℝ) m)]

end FK2
end GMS
