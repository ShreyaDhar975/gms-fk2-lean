import GMSFK2.IIDSum

/-!
# Tail bounds for iid sums of first coordinates

Within the iid model `iidP ν`:
* `iid_big`: if `P(ξ ≥ k+1) ≤ C (k+1)^{-1/2}`, then `P(S_m ≥ N) ≤ 2 C m N^{-1/2}`. Proof: truncate
  each summand at `N`, then Markov.
* `iid_small`: if `ξ ≥ 1` a.s. and `P(ξ ≥ t) ≥ c t^{-1/2}` for `t ≥ 1`, then
  `P(S_m ≤ T) ≤ exp(-b² m² / (4T))` with `b = (1 - e^{-1}) c`. Proof: Chernoff.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

lemma sum_inv_sqrt_le (N : ℕ) : ∑ k ∈ range N, 1 / √((k : ℝ) + 1) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have ha : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have haa : √((N : ℝ) + 1) * √((N : ℝ) + 1) = N + 1 := Real.mul_self_sqrt (by positivity)
    have hbb : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
    have key : 1 / √((N : ℝ) + 1) ≤ 2 * √((N : ℝ) + 1) - 2 * √(N : ℝ) := by
      rw [div_le_iff₀ ha]; nlinarith [sq_nonneg (√((N : ℝ) + 1) - √(N : ℝ))]
    push_cast
    linarith

lemma sum_ind_eq_min (x N : ℕ) : ∑ k ∈ range N, (if k + 1 ≤ x then 1 else 0) = min x N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; split_ifs <;> omega

lemma le_sum_min {ι : Type*} (s : Finset ι) (x : ι → ℕ) (N : ℕ) (h : N ≤ ∑ i ∈ s, x i) :
    N ≤ ∑ i ∈ s, min (x i) N := by
  by_cases hex : ∃ i ∈ s, N ≤ x i
  · obtain ⟨i, hi, hxi⟩ := hex
    calc N = min (x i) N := (min_eq_right hxi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun i => min (x i) N) (fun _ _ => Nat.zero_le _) hi
  · push_neg at hex
    rwa [Finset.sum_congr rfl fun i hi => min_eq_left (hex i hi).le]

lemma measurableSet_coord_mem (i : ℕ) (S : Set (ℕ × ℤ)) :
    MeasurableSet {ω : ℕ → ℕ × ℤ | ω i ∈ S} :=
  (measurable_pi_apply i) (Set.to_countable S).measurableSet

lemma Ssum_fst (m : ℕ) (ω : ℕ → ℕ × ℤ) : (Ssum m ω).1 = ∑ i ∈ range m, (ω i).1 := by
  simp [Ssum, Prod.fst_sum]

variable {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1)
include hν

lemma iidP_real_coord (i : ℕ) (S : Set (ℕ × ℤ)) :
    (iidP ν).real {ω | ω i ∈ S} = (pmfMeasure ν S).toReal := by
  rw [measureReal_def, iidP_coord hν]

/-- **Upper tail of iid sums** (truncation and Markov). -/
theorem iid_big (C : ℝ)
    (hT : ∀ k : ℕ, (pmfMeasure ν {z | k + 1 ≤ z.1}).toReal ≤ C / √((k : ℝ) + 1))
    (m N : ℕ) (hN : 1 ≤ N) :
    (iidP ν).real {ω | N ≤ (Ssum m ω).1} ≤ 2 * C * m / √(N : ℝ) := by
  haveI := isProb_iidP hν
  have hC0 : 0 ≤ C := by
    have := hT 0; simp only [Nat.cast_zero, zero_add, Real.sqrt_one,
      div_one] at this
    exact ENNReal.toReal_nonneg.trans this
  set A : ℕ → ℕ → Set (ℕ → ℕ × ℤ) := fun i k => {ω | ω i ∈ {z : ℕ × ℤ | k + 1 ≤ z.1}} with hAdef
  have hA : ∀ i k, MeasurableSet (A i k) := fun i k => measurableSet_coord_mem i _
  have hgi : ∀ i k, Integrable ((A i k).indicator (1 : (ℕ → ℕ × ℤ) → ℝ)) (iidP ν) :=
    fun i k => (integrable_const (1 : ℝ)).indicator (hA i k)
  set g : (ℕ → ℕ × ℤ) → ℝ := fun ω => ∑ i ∈ range m, ∑ k ∈ range N, (A i k).indicator 1 ω
  have hg_int : Integrable g (iidP ν) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hgi i k
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hsub : {ω | N ≤ (Ssum m ω).1} ⊆ {ω | (N : ℝ) ≤ g ω} := by
    intro ω hω
    have hω' : N ≤ (Ssum m ω).1 := hω
    show (N : ℝ) ≤ g ω
    have e2 : ∀ i, (∑ k ∈ range N, (A i k).indicator (1 : (ℕ → ℕ × ℤ) → ℝ) ω) =
        ((min (ω i).1 N : ℕ) : ℝ) := by
      intro i
      rw [← sum_ind_eq_min]; push_cast
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k + 1 ≤ (ω i).1
      · rw [Set.indicator_of_mem (show ω ∈ A i k from h), if_pos h]; rfl
      · rw [Set.indicator_of_notMem (show ω ∉ A i k from h), if_neg h]
    show (N : ℝ) ≤ ∑ i ∈ range m, ∑ k ∈ range N, (A i k).indicator (1 : (ℕ → ℕ × ℤ) → ℝ) ω
    simp only [e2]
    rw [Ssum_fst] at hω'
    exact_mod_cast le_sum_min _ _ N hω'
  have hint : ∫ ω, g ω ∂(iidP ν) ≤ m * (C * (2 * √(N : ℝ))) := by
    simp only [g]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hgi i k]
    calc ∑ i ∈ range m, ∫ ω, ∑ k ∈ range N, (A i k).indicator 1 ω ∂(iidP ν)
        ≤ ∑ _i ∈ range m, (C * (2 * √(N : ℝ))) := by
          refine sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => hgi i k]
          calc ∑ k ∈ range N, ∫ ω, (A i k).indicator 1 ω ∂(iidP ν)
              ≤ ∑ k ∈ range N, C * (1 / √((k : ℝ) + 1)) := by
                refine sum_le_sum fun k _ => ?_
                rw [integral_indicator_one (hA i k), hAdef, iidP_real_coord hν, mul_one_div]
                exact hT k
            _ = C * ∑ k ∈ range N, 1 / √((k : ℝ) + 1) := (mul_sum _ _ _).symm
            _ ≤ C * (2 * √(N : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) hC0
      _ = m * (C * (2 * √(N : ℝ))) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg0) hg_int (N : ℝ)
  have hP := measureReal_mono (μ := iidP ν) hsub
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hNN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [le_div_iff₀ hsN]
  have h1 : √(N : ℝ) * ((iidP ν).real {ω | N ≤ (Ssum m ω).1} * √(N : ℝ)) ≤
      √(N : ℝ) * (2 * C * m) := by
    have := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) N)
    calc √(N : ℝ) * ((iidP ν).real {ω | N ≤ (Ssum m ω).1} * √(N : ℝ))
        = (√(N : ℝ) * √(N : ℝ)) * (iidP ν).real {ω | N ≤ (Ssum m ω).1} := by ring
      _ = (N : ℝ) * (iidP ν).real {ω | N ≤ (Ssum m ω).1} := by rw [hNN]
      _ ≤ (N : ℝ) * (iidP ν).real {x | (N : ℝ) ≤ g x} := this
      _ ≤ m * (C * (2 * √(N : ℝ))) := hM.trans hint
      _ = √(N : ℝ) * (2 * C * m) := by ring
  exact le_of_mul_le_mul_left h1 hsN

/-- **Lower tail of iid sums** (Chernoff). -/
theorem iid_small (c : ℝ) (hc : 0 < c) (h0 : pmfMeasure ν {z | z.1 = 0} = 0)
    (hL : ∀ t : ℝ, 1 ≤ t → c / √t ≤ (pmfMeasure ν {z | t ≤ (z.1 : ℝ)}).toReal)
    (m : ℕ) (T : ℝ) (hT : 0 < T) :
    (iidP ν).real {ω | ((Ssum m ω).1 : ℝ) ≤ T} ≤
      exp (-(((1 - exp (-1)) * c) ^ 2 / 4) * (m : ℝ) ^ 2 / T) := by
  haveI := isProb_iidP hν
  haveI := isProb_pmfMeasure hν
  set b := (1 - exp (-1)) * c with hb
  have he1 : exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [exp_zero] at this
  have he0 : 0 < exp (-1) := exp_pos _
  have hb0 : 0 < b := mul_pos (by linarith) hc
  have hc1 : c ≤ 1 := by
    have := hL 1 le_rfl
    rw [Real.sqrt_one, div_one] at this
    exact this.trans (ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one))
  have hb1 : b ≤ 1 := by rw [hb]; nlinarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [show -(b ^ 2 / 4) * ((0 : ℕ) : ℝ) ^ 2 / T = 0 by simp, exp_zero]
    exact measureReal_le_one
  by_cases hTm : T < m * b / 2
  · -- impossible event: every summand is `≥ 1` a.s.
    have hsub : {ω | ((Ssum m ω).1 : ℝ) ≤ T} ⊆ ⋃ i : ℕ, {ω : ℕ → ℕ × ℤ | ω i ∈ {z : ℕ × ℤ | z.1 = 0}} := by
      intro ω hω
      have hω' : ((Ssum m ω).1 : ℝ) ≤ T := hω
      by_contra hne
      simp only [Set.mem_iUnion, not_exists] at hne
      have : ∑ _i ∈ range m, 1 ≤ ∑ i ∈ range m, (ω i).1 :=
        sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (hne i)
      rw [sum_const, card_range, smul_eq_mul, mul_one, ← Ssum_fst] at this
      have : (m : ℝ) ≤ (Ssum m ω).1 := by exact_mod_cast this
      nlinarith
    have hnull : iidP ν (⋃ i : ℕ, {ω : ℕ → ℕ × ℤ | ω i ∈ {z : ℕ × ℤ | z.1 = 0}}) = 0 :=
      measure_iUnion_null fun i => by rw [iidP_coord hν, h0]
    rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
    exact (exp_pos _).le
  push_neg at hTm
  set s := m * b / (2 * T) with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]; nlinarith
  set lam := s ^ 2 with hlam
  have hlam0 : 0 < lam := by positivity
  -- the summands
  set ξ : ℕ → (ℕ → ℕ × ℤ) → ℝ := fun i => (fun z : ℕ × ℤ => ((z.1 : ℕ) : ℝ)) ∘ fun ω => ω i
  have hξm : ∀ i, Measurable (ξ i) := fun i =>
    (measurable_of_countable _).comp (measurable_pi_apply i)
  have hI : iIndepFun (fun i (ω : ℕ → ℕ × ℤ) => ω i) (iidP ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => pmfMeasure ν) (X := fun _ => id) fun _ => measurable_id
  have hIξ : iIndepFun ξ (iidP ν) :=
    hI.comp (fun _ (z : ℕ × ℤ) => ((z.1 : ℕ) : ℝ)) fun _ => measurable_of_countable _
  set X : (ℕ → ℕ × ℤ) → ℝ := fun ω => ((Ssum m ω).1 : ℝ)
  have hX : X = ∑ i ∈ range m, ξ i := by
    funext ω; simp [X, ξ, Finset.sum_apply, Ssum_fst]
  have hXm : Measurable X := (measurable_of_countable (fun z : ℕ × ℤ => ((z.1 : ℕ) : ℝ))).comp
    (measurable_Ssum m)
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => Nat.cast_nonneg _
  -- one-summand bound
  have hone : ∀ i, mgf (ξ i) (iidP ν) (-lam) ≤ exp (-(b * s)) := by
    intro i
    set F : ℕ × ℤ → ℝ := fun z => exp (-lam * ((z.1 : ℕ) : ℝ))
    have hmap : (iidP ν).map (fun ω => ω i) = pmfMeasure ν :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => pmfMeasure ν) i).map_eq
    have e1 : mgf (ξ i) (iidP ν) (-lam) = ∫ z, F z ∂(pmfMeasure ν) := by
      rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_countable F).aestronglyMeasurable]
      rfl
    set S : Set (ℕ × ℤ) := {z | 1 / lam ≤ ((z.1 : ℕ) : ℝ)}
    have hS : MeasurableSet S := (Set.to_countable S).measurableSet
    have hpt : ∀ z, F z ≤ 1 - (1 - exp (-1)) * S.indicator 1 z := by
      intro z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, sub_sub_cancel]
        refine exp_le_exp.2 ?_
        have hz' : 1 / lam ≤ ((z.1 : ℕ) : ℝ) := hz
        rw [div_le_iff₀ hlam0] at hz'
        nlinarith
      · rw [Set.indicator_of_notMem hz, mul_zero, sub_zero]
        exact Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg z.1 : (0:ℝ) ≤ _)])
    have hFi : Integrable F (pmfMeasure ν) :=
      Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable 1
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg z.1 : (0:ℝ) ≤ _)]))
    have hS1 : Integrable (S.indicator (1 : ℕ × ℤ → ℝ)) (pmfMeasure ν) :=
      (integrable_const (1 : ℝ)).indicator hS
    have hGi : Integrable (fun z => 1 - (1 - exp (-1)) * S.indicator (1 : ℕ × ℤ → ℝ) z)
        (pmfMeasure ν) :=
      (integrable_const _).sub (hS1.const_mul _)
    have hint : ∫ z, (1 - (1 - exp (-1)) * S.indicator (1 : ℕ × ℤ → ℝ) z) ∂(pmfMeasure ν) =
        1 - (1 - exp (-1)) * (pmfMeasure ν S).toReal := by
      rw [integral_sub (integrable_const _) (hS1.const_mul _),
        integral_const, integral_const_mul, integral_indicator_one hS]
      simp [measureReal_def]
    have hLS : c * s ≤ (pmfMeasure ν S).toReal := by
      have h1 : (1 : ℝ) ≤ 1 / lam := by
        rw [le_div_iff₀ hlam0, one_mul, hlam]; nlinarith
      have := hL (1 / lam) h1
      have hsq : √(1 / lam) = 1 / s := by
        rw [hlam, one_div, ← inv_pow, Real.sqrt_sq (by positivity), one_div]
      rw [hsq, div_div_eq_mul_div, div_one] at this
      exact this
    rw [e1]
    calc ∫ z, F z ∂(pmfMeasure ν)
        ≤ ∫ z, (1 - (1 - exp (-1)) * S.indicator (1 : ℕ × ℤ → ℝ) z) ∂(pmfMeasure ν) :=
          integral_mono hFi hGi hpt
      _ = 1 - (1 - exp (-1)) * (pmfMeasure ν S).toReal := hint
      _ ≤ 1 - b * s := by
          rw [hb]; nlinarith [mul_le_mul_of_nonneg_left hLS (by linarith : (0:ℝ) ≤ 1 - exp (-1))]
      _ ≤ exp (-(b * s)) := by linarith [add_one_le_exp (-(b * s))]
  have hmgf : mgf X (iidP ν) (-lam) ≤ exp (-(m * (b * s))) := by
    rw [hX, hIξ.mgf_sum hξm]
    calc ∏ i ∈ range m, mgf (ξ i) (iidP ν) (-lam) ≤ ∏ _i ∈ range m, exp (-(b * s)) :=
          Finset.prod_le_prod₀ (h0 := fun i _ => mgf_nonneg) (h1 := fun i _ => hone i)
      _ = exp (-(m * (b * s))) := by
          rw [prod_const, card_range, ← Real.exp_nat_mul]; ring_nf
  have hint : Integrable (fun ω => exp (-lam * X ω)) (iidP ν) :=
    Integrable.of_bound ((hXm.const_mul _).exp).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact Real.exp_le_one_iff.2 (by nlinarith [hX0 ω]))
  have hch := measure_le_le_exp_mul_mgf (X := X) (μ := iidP ν) T (neg_nonpos.2 hlam0.le) hint
  calc (iidP ν).real {ω | ((Ssum m ω).1 : ℝ) ≤ T} ≤ exp (-(-lam) * T) * mgf X (iidP ν) (-lam) := hch
    _ ≤ exp (-(-lam) * T) * exp (-(m * (b * s))) :=
        mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
    _ = exp (-(b ^ 2 / 4) * (m : ℝ) ^ 2 / T) := by
        rw [← exp_add]; congr 1
        rw [hlam, hs]; field_simp; ring

end FK2
end GMS
