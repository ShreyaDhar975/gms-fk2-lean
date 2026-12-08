import FV.CompletionTime32

/-!
# FV chunk D2, result 33: auxiliary facts

* `fve_T_short_record`: the short-record estimate (eq. `lc-short-record`, GSII Lemma 2.7,
  `GMS.FK2.JH_sup_small`) in the form needed for blocks: a fresh block of length `t` has at least
  `m ≥ 1` unmatched burgers of a prescribed type with probability `≤ exp(−a m²/t)`; the
  cheeseburger case uses the `H ↔ C` symmetry of `mu p` (`swapSeq`), any position by translation.
* `fve_T_block_sum`: `∑_j Q^j exp(−c X (16/9)^j) ≤ C exp(−c X/2)` for `X ≥ 1`.
* `fve_T_exp_pow`: `exp(−c n^δ) ≤ n^{−A}` eventually.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_T_NH_zero (X : Seq) : NH X 0 = 0 := by
  simp [NH, window, Sheffield.segment, reduce, Reduced.empty, cB]

/-- Discrete intermediate value property of `N_H`. -/
lemma fve_T_NH_ivt (X : Seq) {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, m ≤ NH X k → ∃ j, 1 ≤ j ∧ j ≤ k ∧ NH X j = m
  | 0, h => by rw [fve_T_NH_zero] at h; omega
  | k + 1, h => by
    by_cases hk : m ≤ NH X k
    · obtain ⟨j, h1, h2, h3⟩ := fve_T_NH_ivt X hm k hk
      exact ⟨j, h1, by omega, h3⟩
    · have := NH_succ X k
      refine ⟨k + 1, by omega, le_rfl, ?_⟩
      split_ifs at this <;> omega

lemma fve_T_JH_le {X : Seq} {m k : ℕ} (hm : 1 ≤ m) (h : m ≤ NH X k) : (JH X m : ℝ) ≤ k := by
  obtain ⟨j, h1, h2, h3⟩ := fve_T_NH_ivt X hm k h
  have hex : ∃ j, 1 ≤ j ∧ NH X j = m := ⟨j, h1, h3⟩
  have e : JH X m = Nat.find hex := by simp only [JH, dif_pos hex]
  have : JH X m ≤ j := by rw [e]; exact Nat.find_min' hex ⟨h1, h3⟩
  exact_mod_cast this.trans h2

/-- **Short-record estimate for backward prefixes**, both types. -/
theorem fve_T_short_record (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) : ∃ a : ℝ, 0 < a ∧ ∀ b : Burger, ∀ m : ℕ, 1 ≤ m → ∀ t : ℕ,
      (mu p {X | m ≤ cB (window X (-(t : ℤ)) (-1)) b}).toReal ≤
        Real.exp (-a * (m : ℝ) ^ 2 / t) := by
  obtain ⟨a, ha, h⟩ := JH_sup_small hP.SC hP.LC hP.HJ hP.NA hp0 hp1
  refine ⟨a, ha, fun b m hm t => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Nat.cast_zero, div_zero, Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hH : (mu p {X | m ≤ NH X t}).toReal ≤ Real.exp (-a * (m : ℝ) ^ 2 / t) := by
    refine le_trans ?_ (h m hm t (by exact_mod_cast ht))
    rw [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => fve_T_JH_le hm hX)
  cases b
  · -- `C`: swap symmetry
    have hdep : DepOn (Finset.Icc (-(t : ℤ)) (-1)) {X : Seq | m ≤ NH X t} :=
      GMS.depOn_window (fun r => m ≤ cB r .H)
    have hmp := Sheffield.Proved.Var.mp_swap p
    have e : {X : Seq | m ≤ cB (window X (-(t : ℤ)) (-1)) .C} = swapSeq ⁻¹' {X | m ≤ NH X t} := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← cl_NC_eq_NH_swap]; rfl
    rw [e, hmp.measure_preimage hdep.measurableSet.nullMeasurableSet]
    exact hH
  · exact hH

/-- The block version: any position `[−B, −A−1]`, `A ≤ B`. -/
lemma fve_T_block_record {p : unitInterval} {a : ℝ}
    (hrec : ∀ b : Burger, ∀ m : ℕ, 1 ≤ m → ∀ t : ℕ,
      (mu p {X | m ≤ cB (window X (-(t : ℤ)) (-1)) b}).toReal ≤ Real.exp (-a * (m : ℝ) ^ 2 / t))
    (b : Burger) (m : ℕ) (hm : 1 ≤ m) (A B : ℕ) (hAB : A ≤ B) :
    (mu p {X | m ≤ cB (window X (-(B : ℤ)) (-(A : ℤ) - 1)) b}).toReal ≤
      Real.exp (-a * (m : ℝ) ^ 2 / ((B - A : ℕ) : ℝ)) := by
  refine le_of_eq_of_le ?_ (hrec b m hm (B - A))
  rw [← fve_T_shift_real p (-(A : ℤ)) {X | m ≤ cB (window X (-((B - A : ℕ) : ℤ)) (-1)) b}]
  congr 2
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, fve_T_window_shift]
  rw [show -((B - A : ℕ) : ℤ) + -(A : ℤ) = -(B : ℤ) by push_cast [Nat.cast_sub hAB]; ring,
    show (-1 : ℤ) + -(A : ℤ) = -(A : ℤ) - 1 by ring]

/-- `∑_{j<K} Q^{j+1} exp(−c X (16/9)^{j+1}) ≤ C exp(−cX/2)` for `X ≥ 1`. -/
lemma fve_T_block_sum {Q c : ℝ} (hQ : 1 ≤ Q) (hc : 0 < c) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ X : ℝ, 1 ≤ X → ∀ K : ℕ,
      ∑ j ∈ Finset.range K, Q ^ (j + 1) * Real.exp (-c * X * (16 / 9 : ℝ) ^ (j + 1)) ≤
        Cs * Real.exp (-c * X / 2) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * Q) (show (1 : ℝ) < 16 / 9 by norm_num)
  refine ⟨(k.factorial : ℝ) * (2 / c) ^ k, by positivity, fun X hX K => ?_⟩
  have hterm : ∀ j : ℕ, Q ^ (j + 1) * Real.exp (-c * X * (16 / 9 : ℝ) ^ (j + 1)) ≤
      (k.factorial : ℝ) * (2 / c) ^ k * Real.exp (-c * X / 2) * (1 / 2) ^ (j + 1) := by
    intro j
    set Y := (16 / 9 : ℝ) ^ (j + 1) with hY
    have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
    have hXY : (X + Y) / 2 ≤ X * Y := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 hY1)]
    have h1 : -c * X * Y ≤ -c * X / 2 + -(c * Y / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hXY hc.le]
    have h2 : Real.exp (-c * X * Y) ≤ Real.exp (-c * X / 2) * Real.exp (-(c * Y / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 h1
    have h3 : (c * Y / 2) ^ k / k.factorial ≤ Real.exp (c * Y / 2) :=
      Real.pow_div_factorial_le_exp (c * Y / 2) (by positivity) k
    have hpos : 0 < (c * Y / 2) ^ k := by positivity
    have h4 : Real.exp (-(c * Y / 2)) ≤ k.factorial / (c * Y / 2) ^ k := by
      rw [Real.exp_neg, le_div_iff₀ hpos]
      have hf : (0 : ℝ) < k.factorial := by positivity
      rw [div_le_iff₀ hf] at h3
      calc (Real.exp (c * Y / 2))⁻¹ * (c * Y / 2) ^ k ≤ (Real.exp (c * Y / 2))⁻¹ *
            (Real.exp (c * Y / 2) * k.factorial) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = k.factorial := by field_simp
    have hYk : (2 * Q) ^ (j + 1) ≤ Y ^ k := by
      have : (2 * Q) ^ (j + 1) ≤ ((16 / 9 : ℝ) ^ k) ^ (j + 1) :=
        pow_le_pow_left₀ (by positivity) hk.le _
      calc (2 * Q) ^ (j + 1) ≤ ((16 / 9 : ℝ) ^ k) ^ (j + 1) := this
        _ = Y ^ k := by rw [hY, ← pow_mul, ← pow_mul, mul_comm]
    have e5 : (k.factorial : ℝ) / (c * Y / 2) ^ k = k.factorial * (2 / c) ^ k / Y ^ k := by
      rw [show c * Y / 2 = Y * (c / 2) by ring, mul_pow, div_pow, div_pow]; field_simp
    have hYk0 : 0 < Y ^ k := by positivity
    calc Q ^ (j + 1) * Real.exp (-c * X * Y)
        ≤ Q ^ (j + 1) * (Real.exp (-c * X / 2) * (k.factorial * (2 / c) ^ k / Y ^ k)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          rw [← e5]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (k.factorial : ℝ) * (2 / c) ^ k * Real.exp (-c * X / 2) * (Q ^ (j + 1) / Y ^ k) := by
          ring
      _ ≤ (k.factorial : ℝ) * (2 / c) ^ k * Real.exp (-c * X / 2) * (1 / 2) ^ (j + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hYk0]
          calc Q ^ (j + 1) = (1 / 2) ^ (j + 1) * (2 * Q) ^ (j + 1) := by
                rw [← mul_pow]; ring
            _ ≤ (1 / 2) ^ (j + 1) * Y ^ k := mul_le_mul_of_nonneg_left hYk (by positivity)
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.mul_sum]
  have hs : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    have := fve_T_geom_floor_sum (q := 1 / 2) (Δ := 0) (by norm_num) (by norm_num) le_rfl K
    clear this
    rw [show (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1)) =
      1 / 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j by rw [Finset.mul_sum]; simp [pow_succ, mul_comm]]
    rw [geom_sum_eq (by norm_num) K]
    have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
    have : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2) ^ K := by field_simp; ring
    rw [this]; linarith
  have h0 : 0 ≤ (k.factorial : ℝ) * (2 / c) ^ k * Real.exp (-c * X / 2) := by positivity
  calc (k.factorial : ℝ) * (2 / c) ^ k * Real.exp (-c * X / 2) *
        ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1)
      ≤ (k.factorial : ℝ) * (2 / c) ^ k * Real.exp (-c * X / 2) * 1 :=
        mul_le_mul_of_nonneg_left hs h0
    _ = _ := by ring

/-- `exp(−c n^δ) ≤ n^{−A}` eventually. -/
lemma fve_T_exp_pow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (A : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Real.exp (-c * (n : ℝ) ^ δ) ≤ (n : ℝ) ^ (-A) := by
  obtain ⟨n₁, h1⟩ := fve_T_ev_pow (show δ / 2 < δ by linarith) ((|A| + 1) * (2 / δ) / c)
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn))
  have hlog : Real.log n ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) :=
    Real.log_le_rpow_div hn0.le (by linarith)
  have h2 := h1 n (le_trans (le_max_left _ _) hn)
  conv_rhs => rw [Real.rpow_def_of_pos hn0]
  apply Real.exp_le_exp.2
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by
    exact_mod_cast (le_trans (le_max_right _ _) hn))
  have h3 : (|A| + 1) * Real.log n ≤ c * (n : ℝ) ^ δ := by
    have e : (n : ℝ) ^ (δ / 2) / (δ / 2) = (2 / δ) * (n : ℝ) ^ (δ / 2) := by field_simp
    rw [e] at hlog
    have : (|A| + 1) * (2 / δ) / c * (n : ℝ) ^ (δ / 2) * c = (|A| + 1) * ((2 / δ) * (n : ℝ) ^ (δ / 2)) := by
      field_simp
    have h4 := mul_le_mul_of_nonneg_right h2 hc.le
    rw [this] at h4
    have h5 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ |A| + 1 by positivity)
    linarith
  have : A * Real.log n ≤ (|A| + 1) * Real.log n :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hlog0
  linarith

end FV
