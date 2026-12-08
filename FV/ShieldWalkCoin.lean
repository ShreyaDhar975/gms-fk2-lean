import FV.ShieldWalkBase

/-! # FV §5 random clock: the fair-coin sequence (Chebyshev bounds, the clock `N(b,k)`) -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal

noncomputable section

namespace FV

lemma fvd_W_cT_add_cF (b : ℕ → Bool) (n : ℕ) : fvd_W_cT b n + fvd_W_cF b n = n := by
  unfold fvd_W_cT fvd_W_cF
  have := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun i => b i = true)
  simp only [Bool.not_eq_true, Finset.card_range] at this
  exact this

lemma fvd_W_cT_mono (b : ℕ → Bool) {n n' : ℕ} (h : n ≤ n') : fvd_W_cT b n ≤ fvd_W_cT b n' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma fvd_W_cF_mono (b : ℕ → Bool) {n n' : ℕ} (h : n ≤ n') : fvd_W_cF b n ≤ fvd_W_cF b n' :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma fvd_W_pos_spec {b : ℕ → Bool} (hb : ∀ k, ∃ n, k ≤ fvd_W_cT b n) (k : ℕ) :
    k ≤ fvd_W_cT b (fvd_W_pos b k) ∧ ∀ n, k ≤ fvd_W_cT b n → fvd_W_pos b k ≤ n := by
  classical
  unfold fvd_W_pos
  rw [dif_pos (hb k)]
  exact ⟨Nat.find_spec (hb k), fun n hn => Nat.find_min' (hb k) hn⟩

/-- Indicator of a `false` coin at position `i`. -/
def fvd_W_X (i : ℕ) (b : ℕ → Bool) : ℝ := if b i = false then 1 else 0

lemma fvd_W_X_indep : iIndepFun fvd_W_X fvd_W_Pb :=
  iIndepFun_infinitePi (P := fun _ : ℕ => fvd_W_coin)
    (X := fun _ (x : Bool) => if x = false then (1 : ℝ) else 0) (fun _ => measurable_from_top)

lemma fvd_W_X_meas (i : ℕ) : Measurable (fvd_W_X i) := by
  unfold fvd_W_X
  exact (measurable_from_top (f := fun x : Bool => if x = false then (1 : ℝ) else 0)).comp
    (measurable_pi_apply i)

lemma fvd_W_cF_eq_sum (b : ℕ → Bool) (n : ℕ) :
    (fvd_W_cF b n : ℝ) = ∑ i ∈ Finset.range n, fvd_W_X i b := by
  unfold fvd_W_cF fvd_W_X
  rw [Finset.card_filter]; push_cast; rfl

lemma fvd_W_mgf_X (i : ℕ) (t : ℝ) : mgf (fvd_W_X i) fvd_W_Pb t = (1 + exp t) / 2 := by
  unfold mgf
  have := integral_map (μ := fvd_W_Pb) (φ := fun b : ℕ → Bool => b i)
    (f := fun x : Bool => exp (t * if x = false then (1 : ℝ) else 0))
    (measurable_pi_apply i).aemeasurable
    (measurable_from_top (f := fun x : Bool => exp (t * if x = false then (1 : ℝ) else 0))).aestronglyMeasurable
  unfold fvd_W_Pb at this ⊢
  rw [Measure.infinitePi_map_eval] at this
  unfold fvd_W_X
  rw [← this]
  unfold fvd_W_coin
  rw [integral_smul_measure, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_dirac, integral_dirac]
  simp
  ring

lemma fvd_W_mgf (n : ℕ) (t : ℝ) :
    mgf (fun b => (fvd_W_cF b n : ℝ)) fvd_W_Pb t = ((1 + exp t) / 2) ^ n := by
  have : (fun b => (fvd_W_cF b n : ℝ)) = ∑ i ∈ Finset.range n, fvd_W_X i := by
    funext b; rw [Finset.sum_apply, fvd_W_cF_eq_sum]
  rw [this, fvd_W_X_indep.mgf_sum fvd_W_X_meas, Finset.prod_congr rfl (fun i _ => fvd_W_mgf_X i t),
    Finset.prod_const, Finset.card_range]

lemma fvd_W_int_exp (n : ℕ) (t : ℝ) :
    Integrable (fun b => exp (t * (fvd_W_cF b n : ℝ))) fvd_W_Pb := by
  refine Integrable.of_bound (C := exp (|t| * n)) ?_ (ae_of_all _ fun b => ?_)
  · exact (((measurable_from_top (f := fun k : ℕ => exp (t * (k : ℝ)))).comp
      (fvd_W_measurable_cF n))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    have h1 : (fvd_W_cF b n : ℝ) ≤ n := by
      have := fvd_W_cT_add_cF b n; exact_mod_cast (by omega : fvd_W_cF b n ≤ n)
    have h0 : (0 : ℝ) ≤ fvd_W_cF b n := Nat.cast_nonneg _
    calc t * (fvd_W_cF b n : ℝ) ≤ |t| * fvd_W_cF b n :=
          mul_le_mul_of_nonneg_right (le_abs_self t) h0
      _ ≤ |t| * n := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)

lemma fvd_W_half_le (u : ℝ) : (1 + exp u) / 2 ≤ exp (u / 2 + u ^ 2 / 8) := by
  have h := cosh_le_exp_half_sq (u / 2)
  have he : (1 + exp u) / 2 = exp (u / 2) * cosh (u / 2) := by
    rw [cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add]; ring_nf; simp; ring
  rw [he, exp_add]
  have : (u / 2) ^ 2 / 2 = u ^ 2 / 8 := by ring
  rw [this] at h
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

lemma fvd_W_exp_le (x : ℝ) (hx : 0 < x) : exp (-x) ≤ 1 / (2 * x) := by
  have := quadratic_le_exp_of_nonneg hx.le
  rw [exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg (x - 1)]

/-- Chernoff lower tail. -/
lemma fvd_W_chernoff_le (n m : ℕ) (h : 2 * m < n) :
    (fvd_W_Pb {b | fvd_W_cF b n ≤ m}).toReal ≤ exp (-((n : ℝ) - 2 * m) ^ 2 / (2 * n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set d : ℝ := (n : ℝ) - 2 * m
  have hd : 0 < d := by
    have : ((2 * m : ℕ) : ℝ) < n := by exact_mod_cast h
    push_cast at this; simp only [d]; linarith
  set s : ℝ := 2 * d / n
  have hs : 0 ≤ s := by positivity
  have hset : {b | fvd_W_cF b n ≤ m} = {b | (fun b => (fvd_W_cF b n : ℝ)) b ≤ (m : ℝ)} := by
    ext b; simp
  have key := measure_le_le_exp_mul_mgf (μ := fvd_W_Pb) (X := fun b => (fvd_W_cF b n : ℝ))
    (t := -s) (m : ℝ) (by linarith) (fvd_W_int_exp n (-s))
  rw [← hset, fvd_W_mgf] at key
  rw [← measureReal_def]
  refine key.trans ?_
  have h2 : ((1 + exp (-s)) / 2) ^ n ≤ exp (-s / 2 + (-s) ^ 2 / 8) ^ n :=
    pow_le_pow_left₀ (by positivity) (fvd_W_half_le _) n
  calc exp (- -s * m) * ((1 + exp (-s)) / 2) ^ n ≤ exp (- -s * m) * exp (-s / 2 + (-s) ^ 2 / 8) ^ n :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = exp (-d ^ 2 / (2 * n)) := by
        rw [← exp_nat_mul, ← exp_add]; congr 1; simp only [s, d]; field_simp; ring

/-- Chernoff upper tail. -/
lemma fvd_W_chernoff_ge (n m : ℕ) (h : n < 2 * m) :
    (fvd_W_Pb {b | m ≤ fvd_W_cF b n}).toReal ≤ exp (-(2 * (m : ℝ) - n) ^ 2 / (2 * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero, div_zero, exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  set d : ℝ := 2 * (m : ℝ) - n
  have hd : 0 < d := by
    have : (n : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; simp only [d]; linarith
  set s : ℝ := 2 * d / n
  have hs : 0 ≤ s := by positivity
  have hset : {b | m ≤ fvd_W_cF b n} = {b | (m : ℝ) ≤ (fun b => (fvd_W_cF b n : ℝ)) b} := by
    ext b; simp
  have key := measure_ge_le_exp_mul_mgf (μ := fvd_W_Pb) (X := fun b => (fvd_W_cF b n : ℝ))
    (t := s) (m : ℝ) hs (fvd_W_int_exp n s)
  rw [← hset, fvd_W_mgf] at key
  rw [← measureReal_def]
  refine key.trans ?_
  have h2 : ((1 + exp s) / 2) ^ n ≤ exp (s / 2 + s ^ 2 / 8) ^ n :=
    pow_le_pow_left₀ (by positivity) (fvd_W_half_le _) n
  calc exp (-s * m) * ((1 + exp s) / 2) ^ n ≤ exp (-s * m) * exp (s / 2 + s ^ 2 / 8) ^ n :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ = exp (-d ^ 2 / (2 * n)) := by
        rw [← exp_nat_mul, ← exp_add]; congr 1; simp only [s, d]; field_simp; ring

lemma fvd_W_cheb_le (n m : ℕ) (h : 2 * m < n) :
    (fvd_W_Pb {b | fvd_W_cF b n ≤ m}).toReal ≤ n / ((n : ℝ) - 2 * m) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : 0 < (n : ℝ) - 2 * m := by
    have : ((2 * m : ℕ) : ℝ) < n := by exact_mod_cast h
    push_cast at this; linarith
  refine (fvd_W_chernoff_le n m h).trans ?_
  have := fvd_W_exp_le (((n : ℝ) - 2 * m) ^ 2 / (2 * n)) (by positivity)
  rw [neg_div]
  refine this.trans (le_of_eq ?_)
  field_simp

lemma fvd_W_cheb_ge (n m : ℕ) (h : n < 2 * m) :
    (fvd_W_Pb {b | m ≤ fvd_W_cF b n}).toReal ≤ n / (2 * (m : ℝ) - n) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have : {b : ℕ → Bool | m ≤ fvd_W_cF b 0} = ∅ := by
      ext b; simp [fvd_W_cF]; omega
    simp [this]
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd : 0 < 2 * (m : ℝ) - n := by
    have : (n : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  refine (fvd_W_chernoff_ge n m h).trans ?_
  have := fvd_W_exp_le ((2 * (m : ℝ) - n) ^ 2 / (2 * n)) (by positivity)
  rw [neg_div]
  refine this.trans (le_of_eq ?_)
  field_simp

lemma fvd_W_Pb_ae_pos : ∀ᵐ b ∂fvd_W_Pb, ∀ k, ∃ n, k ≤ fvd_W_cT b n := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  set S := {b : ℕ → Bool | ¬∃ n, k ≤ fvd_W_cT b n}
  have hbd : ∀ j : ℕ, 1 ≤ j → (fvd_W_Pb S).toReal ≤ (2 * k + 1) / j := by
    intro j hj
    have hsub : S ⊆ {b | k + j ≤ fvd_W_cF b (2 * k + j)} := by
      intro b hb
      simp only [S, not_exists, not_le, Set.mem_ofPred_eq] at hb ⊢
      have h1 := hb (2 * k + j); have h2 := fvd_W_cT_add_cF b (2 * k + j); omega
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans ?_
    refine (fvd_W_cheb_ge (2 * k + j) (k + j) (by omega)).trans ?_
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    rw [show 2 * ((k : ℝ) + j) - (2 * k + j) = j by ring, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) (by linarith : (0:ℝ) ≤ j - 1))
      (by linarith : (0:ℝ) ≤ j)]
  have h0 : (fvd_W_Pb S).toReal ≤ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := exists_nat_gt ((2 * k + 1) / (fvd_W_Pb S).toReal + 1)
    have hj1 : 1 ≤ j := by
      have : (0 : ℝ) < j := lt_of_le_of_lt (by positivity) hj
      exact_mod_cast this
    have := hbd j hj1
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [le_div_iff₀ hjpos] at this
    have h3 : (2 * k + 1) / (fvd_W_Pb S).toReal < j := by linarith
    rw [div_lt_iff₀ hc] at h3
    linarith
  have := (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 ENNReal.toReal_nonneg)
  exact this.resolve_right (measure_ne_top _ _)

lemma fvd_W_N_le_iff {b : ℕ → Bool} (hb : ∀ k, ∃ n, k ≤ fvd_W_cT b n) (k m : ℕ) :
    fvd_W_N b k ≤ m ↔ fvd_W_cF b (k + m) ≤ m := by
  obtain ⟨hp1, hp2⟩ := fvd_W_pos_spec hb k
  unfold fvd_W_N
  set p := fvd_W_pos b k
  have hs := fvd_W_cT_add_cF b (k + m)
  constructor
  · intro h
    by_cases hp : p ≤ k + m
    · have := fvd_W_cT_mono b hp; omega
    · exfalso
      have h1 : fvd_W_cT b (k + m) < k := by
        by_contra hc; exact hp (hp2 _ (by omega))
      have := fvd_W_cF_mono b (by omega : k + m ≤ p); omega
  · intro h
    have hp : p ≤ k + m := hp2 _ (by omega)
    exact (fvd_W_cF_mono b hp).trans h

lemma fvd_W_N_mono {b : ℕ → Bool} (hb : ∀ k, ∃ n, k ≤ fvd_W_cT b n) {k k' : ℕ} (h : k ≤ k') :
    fvd_W_N b k ≤ fvd_W_N b k' := by
  rw [fvd_W_N_le_iff hb]
  exact (fvd_W_cF_mono b (by omega)).trans ((fvd_W_N_le_iff hb _ _).1 le_rfl)

lemma fvd_W_N_small (k0 K m : ℕ) (hK : k0 ≤ K) (hm : m < k0) :
    (fvd_W_Pb {b | fvd_W_N b K ≤ m}).toReal ≤ ((k0 : ℝ) + m) / ((k0 : ℝ) - m) ^ 2 := by
  have hsub : {b | fvd_W_N b K ≤ m} ≤ᵐ[fvd_W_Pb] {b | fvd_W_cF b (k0 + m) ≤ m} := by
    filter_upwards [fvd_W_Pb_ae_pos] with b hb hN
    exact (fvd_W_cF_mono b (by omega)).trans ((fvd_W_N_le_iff hb K m).1 hN)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  refine (fvd_W_cheb_le (k0 + m) m (by omega)).trans (le_of_eq ?_)
  push_cast; ring_nf

lemma fvd_W_N_large (k1 K x : ℕ) (hK : K ≤ k1) (hx : k1 < x) :
    (fvd_W_Pb {b | x < fvd_W_N b K}).toReal ≤ ((k1 : ℝ) + x) / ((x : ℝ) - k1) ^ 2 := by
  have hsub : {b | x < fvd_W_N b K} ≤ᵐ[fvd_W_Pb] {b | x ≤ fvd_W_cF b (k1 + x)} := by
    filter_upwards [fvd_W_Pb_ae_pos] with b hb hN
    have h1 : ¬ fvd_W_N b K ≤ x := not_le.2 hN
    rw [fvd_W_N_le_iff hb] at h1
    have := fvd_W_cF_mono b (by omega : K + x ≤ k1 + x)
    show x ≤ _; omega
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  refine (fvd_W_cheb_ge (k1 + x) x (by omega)).trans (le_of_eq ?_)
  push_cast; ring_nf

lemma fvd_W_C_g_le_one {β : ℝ} (hβ0 : 0 < β) (n : ℕ) : fvd_W_g β n ≤ 1 := by
  unfold fvd_W_g
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    (by linarith)

lemma fvd_W_C_g_anti {β : ℝ} (hβ0 : 0 < β) {n n' : ℕ} (h : n ≤ n') : fvd_W_g β n' ≤ fvd_W_g β n := by
  unfold fvd_W_g
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ n' + 1))
    (by linarith)

lemma fvd_W_coin_negmoment {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) :
    ∫⁻ b, ENNReal.ofReal (fvd_W_g β (fvd_W_N b k)) ∂fvd_W_Pb ≤
      ENNReal.ofReal (10 * fvd_W_g β k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · calc ∫⁻ b, ENNReal.ofReal (fvd_W_g β (fvd_W_N b 0)) ∂fvd_W_Pb ≤ ∫⁻ _, 1 ∂fvd_W_Pb :=
          lintegral_mono fun b => ENNReal.ofReal_le_one.2 (fvd_W_C_g_le_one hβ0 _)
      _ = 1 := by simp
      _ ≤ _ := by
          rw [show fvd_W_g β 0 = 1 by simp [fvd_W_g]]; norm_num
  set m := k / 3
  have hm3 : 3 * m ≤ k := Nat.mul_div_le k 3
  have hm3' : k < 3 * m + 3 := by omega
  have hmk : m < k := by omega
  set A := {b : ℕ → Bool | fvd_W_N b k ≤ m}
  have hpt : ∀ b, ENNReal.ofReal (fvd_W_g β (fvd_W_N b k)) ≤
      A.indicator 1 b + ENNReal.ofReal (fvd_W_g β (m + 1)) := by
    intro b
    by_cases hb : b ∈ A
    · rw [Set.indicator_of_mem hb]
      exact (ENNReal.ofReal_le_one.2 (fvd_W_C_g_le_one hβ0 _)).trans le_self_add
    · rw [Set.indicator_of_notMem hb, zero_add]
      simp only [A, Set.mem_ofPred_eq, not_le] at hb
      exact ENNReal.ofReal_le_ofReal (fvd_W_C_g_anti hβ0 (by omega))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hgk : (0 : ℝ) < fvd_W_g β k := by unfold fvd_W_g; positivity
  -- probability bound
  have hP : (fvd_W_Pb A).toReal ≤ 6 * fvd_W_g β k := by
    refine (fvd_W_N_small k k m le_rfl hmk).trans ?_
    have hm' : 3 * (m : ℝ) ≤ k := by exact_mod_cast hm3
    have hkm : 0 < (k : ℝ) - m := by linarith
    have h1 : ((k : ℝ) + m) / ((k : ℝ) - m) ^ 2 ≤ 6 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k - 3 * m) (by linarith : (0:ℝ) ≤ k),
        mul_nonneg (by linarith : (0:ℝ) ≤ k - 3 * m) (by positivity : (0:ℝ) ≤ m)]
    refine h1.trans ?_
    have h2 : 1 / ((k : ℝ) + 1) ≤ fvd_W_g β k := by
      unfold fvd_W_g
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [show 6 / ((k : ℝ) + 1) = 6 * (1 / ((k : ℝ) + 1)) by ring]
    linarith
  have hG : fvd_W_g β (m + 1) ≤ 3 * fvd_W_g β k := by
    unfold fvd_W_g
    have hm' : (k : ℝ) < 3 * m + 3 := by exact_mod_cast hm3'
    have e1 : (((m + 1 : ℕ) : ℝ) + 1) ^ (-β) ≤ (((k : ℝ) + 1) * 3⁻¹) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    rw [Real.mul_rpow (by positivity) (by norm_num), Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3), inv_inv] at e1
    have e2 : (3 : ℝ) ^ β ≤ 3 := by
      calc (3 : ℝ) ^ β ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
        _ = 3 := Real.rpow_one 3
    have : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (-β) := by positivity
    nlinarith
  calc ∫⁻ b, ENNReal.ofReal (fvd_W_g β (fvd_W_N b k)) ∂fvd_W_Pb
      ≤ ∫⁻ b, (A.indicator 1 b + ENNReal.ofReal (fvd_W_g β (m + 1))) ∂fvd_W_Pb :=
        lintegral_mono hpt
    _ = ∫⁻ b, A.indicator 1 b ∂fvd_W_Pb + ENNReal.ofReal (fvd_W_g β (m + 1)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ fvd_W_Pb A + ENNReal.ofReal (fvd_W_g β (m + 1)) := by
        gcongr; exact lintegral_indicator_one_le A
    _ = ENNReal.ofReal ((fvd_W_Pb A).toReal + fvd_W_g β (m + 1)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by unfold fvd_W_g; positivity),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (10 * fvd_W_g β k) := ENNReal.ofReal_le_ofReal (by linarith)

lemma fvd_W_N_small2 : ∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, 3 * m ≤ k →
    (fvd_W_Pb {b | fvd_W_N b k ≤ m}).toReal ≤ C / ((k : ℝ) + 1) ^ 2 := by
  refine ⟨288, by norm_num, fun k m hkm => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)).trans
      (by norm_num)
  have hsub : {b | fvd_W_N b k ≤ m} ≤ᵐ[fvd_W_Pb] {b | fvd_W_cF b (k + m) ≤ m} := by
    filter_upwards [fvd_W_Pb_ae_pos] with b hb hN
    exact (fvd_W_N_le_iff hb k m).1 hN
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  refine (fvd_W_chernoff_le (k + m) m (by omega)).trans ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : 3 * (m : ℝ) ≤ k := by exact_mod_cast hkm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  have e1 : -(((k : ℝ) + m) - 2 * m) ^ 2 / (2 * ((k : ℝ) + m)) ≤ -((k : ℝ) / 6) := by
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * k - m) (by linarith : (0:ℝ) ≤ k - 3 * m)]
  refine (exp_le_exp.2 e1).trans ?_
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have := quadratic_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ k / 6)
  nlinarith

end FV
