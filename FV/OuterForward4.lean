import FV.ShieldWalkW1

/-!
# FV Lemma 19 (`lem:fp-tails`), part 4: analytic estimates

Source: `source/finite_volume_proof_reviewed.tex`, l.2246-2295.

* `fvc_F_tail_sum`: `∑_{i<d} (K+i+1)^{-(1+r)} ≤ K^{-r}/r` (`0 < r ≤ 1`, `K ≥ 1`).
* `fvc_F_min_sum`: `∑_{n<N} g(n) min(A g(n), D) ≤ K D^{2-1/β}` for `D ∈ (0,1]`,
  `g(n) = (n+1)^{-β}`, `β ∈ (1/2,1)`.  With `D ≍ x^{-1}` this is the computation
  `E[T^{1-β}; B_* > x] ≤ C x^{-γ}` of l.2252-2266 (split at `n ≈ D^{-1/β} = x^{1/β}`).
* `fvc_F_surv_height` (eq. `fp-survival-height`, l.2270-2283): for some `a, c₀ > 0` and all
  large `k`, `P[T > k, S_k > a (k+1)^β] ≥ c₀ (k+1)^{-β}`.  Proof as in the paper: by the Markov
  property at `k`, `P[T > 2k] ≤ P[T > k, S_k > a(k+1)^β] + P[T > k] P[τ_{H+1} > k]`,
  `H = ⌊a(k+1)^β⌋`, and eq. `rw-survival-bound` gives `P[τ_{H+1} > k] ≤ C(a + g(k))`.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal

noncomputable section

namespace FV

lemma fvc_F_rpow_step {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) {a : ℝ} (ha : 2 ≤ a) :
    r * a ^ (-(1 + r)) ≤ (a - 1) ^ (-r) - a ^ (-r) := by
  have ha0 : 0 < a := by linarith
  set t := 1 / a with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) ha
  have hB : (1 + -t) ^ r ≤ 1 + r * (-t) :=
    rpow_one_add_le_one_add_mul_self (by linarith) h0.le h1
  have hx : a - 1 = a * (1 + -t) := by rw [ht]; field_simp; ring
  have hq : 0 < (1 + -t) ^ r := rpow_pos_of_pos (by linarith) _
  have hinv : 1 + r * t ≤ ((1 + -t) ^ r)⁻¹ := by
    rw [← one_div, le_div_iff₀ hq]
    have : (1 + r * t) * (1 + -t) ^ r ≤ (1 + r * t) * (1 + r * -t) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    nlinarith [sq_nonneg (r * t)]
  have hpow : a ^ (-(1 + r)) = a ^ (-r) * t := by
    rw [show -(1 + r) = -r - 1 by ring, rpow_sub_one ha0.ne', ht]; ring
  rw [hx, mul_rpow ha0.le (by linarith), rpow_neg (by linarith : (0:ℝ) ≤ 1 + -t) r, hpow]
  have hap : 0 < a ^ (-r) := rpow_pos_of_pos ha0 _
  have := mul_le_mul_of_nonneg_left hinv hap.le
  nlinarith

/-- Tail sum: `∑_{i<d} (K+i+1)^{-(1+r)} ≤ K^{-r}/r`. -/
lemma fvc_F_tail_sum {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) {K : ℕ} (hK : 1 ≤ K) (d : ℕ) :
    ∑ i ∈ Finset.range d, ((K : ℝ) + i + 1) ^ (-(1 + r)) ≤ (K : ℝ) ^ (-r) / r := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have key : ∀ d : ℕ, ∑ i ∈ Finset.range d, ((K : ℝ) + i + 1) ^ (-(1 + r)) ≤
      ((K : ℝ) ^ (-r) - ((K : ℝ) + d) ^ (-r)) / r := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have hst := fvc_F_rpow_step h0 h1 (a := (K : ℝ) + d + 1)
        (by have := (Nat.cast_nonneg d : (0:ℝ) ≤ d); linarith)
      rw [show (K : ℝ) + d + 1 - 1 = K + d by ring] at hst
      have e : ((K : ℝ) + ((d + 1 : ℕ) : ℝ)) = K + d + 1 := by push_cast; ring
      rw [e]
      set t := ((K : ℝ) + d + 1) ^ (-(1 + r))
      set S := ∑ i ∈ Finset.range d, ((K : ℝ) + i + 1) ^ (-(1 + r))
      rw [le_div_iff₀ h0] at ih ⊢
      rw [add_mul]
      linarith [mul_comm r t]
  refine (key d).trans ?_
  have : 0 ≤ ((K : ℝ) + d) ^ (-r) := rpow_nonneg (by positivity) _
  exact div_le_div_of_nonneg_right (by linarith) h0.le

lemma fvc_F_g_sq (β : ℝ) (n : ℕ) : fvd_W_g β n ^ 2 = ((n : ℝ) + 1) ^ (-(2 * β)) := by
  unfold fvd_W_g
  rw [← rpow_natCast, ← rpow_mul (by positivity)]
  congr 1; push_cast; ring

/-- **The split sum** (l.2252-2266). -/
lemma fvc_F_min_sum {β : ℝ} (hβ1 : 1 / 2 < β) (hβ2 : β < 1) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Kc : ℝ, 0 < Kc ∧ ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ N : ℕ,
      ∑ n ∈ Finset.range N, fvd_W_g β n * min (A * fvd_W_g β n) D ≤ Kc * D ^ (2 - 1 / β) := by
  have hβ0 : 0 < β := by linarith
  set r := 2 * β - 1 with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 1 := by linarith
  refine ⟨2 ^ (1 - β) / (1 - β) + A / r + 1, by
    have : 0 < 2 ^ (1 - β) / (1 - β) := div_pos (by positivity) (by linarith)
    have : 0 ≤ A / r := div_nonneg hA hr0.le
    linarith, fun D hD0 hD1 N => ?_⟩
  set y := D ^ (-1 / β) with hy
  have hy1 : 1 ≤ y := one_le_rpow_of_pos_of_le_one_of_nonpos hD0 hD1
    (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  set K0 := ⌈y⌉₊ with hK0
  have hK0y : y ≤ K0 := Nat.le_ceil y
  have hK0y' : (K0 : ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ y); linarith
  have hK01 : 1 ≤ K0 := by
    have : (0 : ℝ) < K0 := by linarith
    exact_mod_cast this
  have hg0 : ∀ n, 0 < fvd_W_g β n := fvd_W_g_pos β
  -- pointwise split
  have hpt : ∀ n ∈ Finset.range N, fvd_W_g β n * min (A * fvd_W_g β n) D ≤
      (if n < K0 then D * fvd_W_g β n else 0) +
        (if K0 ≤ n then A * fvd_W_g β n ^ 2 else 0) := by
    intro n _
    have h1 := min_le_right (A * fvd_W_g β n) D
    have h2 := min_le_left (A * fvd_W_g β n) D
    have hg := (hg0 n).le
    by_cases h : n < K0
    · rw [if_pos h, if_neg (by omega)]; nlinarith
    · rw [if_neg h, if_pos (by omega)]; nlinarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  -- first part
  have hS1 : ∑ n ∈ Finset.range N, (if n < K0 then D * fvd_W_g β n else 0) ≤
      D * (2 ^ (1 - β) / (1 - β) * D ^ (-(1 - β) / β)) := by
    have e1 : ∑ n ∈ Finset.range N, (if n < K0 then D * fvd_W_g β n else 0) ≤
        ∑ n ∈ Finset.range K0, D * fvd_W_g β n := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact hn.2
      · exact mul_nonneg hD0.le (hg0 n).le
    refine e1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hD0.le
    have e2 := fvd_W_sum_g_le hβ0 hβ2 (K0 - 1)
    rw [show K0 - 1 + 1 = K0 by omega, show ((K0 - 1 : ℕ) : ℝ) + 1 = K0 by
      rw [Nat.cast_sub hK01]; push_cast; ring] at e2
    refine e2.trans ?_
    have hK : (K0 : ℝ) ^ (1 - β) ≤ 2 ^ (1 - β) * D ^ (-(1 - β) / β) :=
      calc (K0 : ℝ) ^ (1 - β) ≤ (2 * y) ^ (1 - β) :=
            rpow_le_rpow (by positivity) hK0y' (by linarith)
        _ = 2 ^ (1 - β) * D ^ (-(1 - β) / β) := by
            rw [mul_rpow (by norm_num) (by linarith), hy, ← rpow_mul hD0.le]
            congr 2; ring
    calc (K0 : ℝ) ^ (1 - β) / (1 - β) ≤ (2 ^ (1 - β) * D ^ (-(1 - β) / β)) / (1 - β) :=
          div_le_div_of_nonneg_right hK (by linarith)
      _ = _ := by ring
  -- second part
  have hS2 : ∑ n ∈ Finset.range N, (if K0 ≤ n then A * fvd_W_g β n ^ 2 else 0) ≤
      A / r * D ^ ((2 * β - 1) / β) := by
    have e1 : ∑ n ∈ Finset.range N, (if K0 ≤ n then A * fvd_W_g β n ^ 2 else 0) ≤
        ∑ n ∈ Finset.range (K0 + N), (if K0 ≤ n then A * fvd_W_g β n ^ 2 else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun n _ _ => by split_ifs <;> positivity)
    refine e1.trans ?_
    rw [Finset.sum_range_add]
    have z1 : ∑ x ∈ Finset.range K0, (if K0 ≤ x then A * fvd_W_g β x ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [if_neg (by rw [Finset.mem_range] at hn; omega)]
    rw [z1, zero_add]
    simp only [show ∀ x, K0 ≤ K0 + x from fun x => by omega, if_true]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have e3 : ∑ i ∈ Finset.range N, fvd_W_g β (K0 + i) ^ 2 =
        ∑ i ∈ Finset.range N, ((K0 : ℝ) + i + 1) ^ (-(1 + r)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fvc_F_g_sq]; push_cast; congr 1; rw [hr]; ring
    rw [e3]
    refine (fvc_F_tail_sum hr0 hr1 hK01 N).trans ?_
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr0.le)
    calc (K0 : ℝ) ^ (-r) ≤ y ^ (-r) :=
          rpow_le_rpow_of_nonpos (by linarith) hK0y (by linarith)
      _ = D ^ ((2 * β - 1) / β) := by
          rw [hy, ← rpow_mul hD0.le]; congr 1; rw [hr]; field_simp
  have eD1 : D * D ^ (-(1 - β) / β) = D ^ (2 - 1 / β) := by
    rw [← rpow_one_add' hD0.le (by
      have : 1 + -(1 - β) / β = 2 - 1 / β := by field_simp; ring
      rw [this]; intro h
      have : 1 / β < 2 := by rw [div_lt_iff₀ hβ0]; linarith
      linarith)]
    congr 1; field_simp; ring
  have eD2 : D ^ ((2 * β - 1) / β) = D ^ (2 - 1 / β) := by congr 1; field_simp
  have hDγ : 0 ≤ D ^ (2 - 1 / β) := rpow_nonneg hD0.le _
  rw [eD2] at hS2
  have : D * (2 ^ (1 - β) / (1 - β) * D ^ (-(1 - β) / β)) =
      2 ^ (1 - β) / (1 - β) * D ^ (2 - 1 / β) := by rw [← eD1]; ring
  rw [this] at hS1
  nlinarith

/-- `g(⌊n/4⌋) ≤ 4^β g(n)`. -/
lemma fvc_F_g_div4 {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    fvd_W_g β (n / 4) ≤ 4 ^ β * fvd_W_g β n := by
  unfold fvd_W_g
  have h1 : ((n : ℝ) + 1) / 4 ≤ ((n / 4 : ℕ) : ℝ) + 1 := by
    have : n + 1 ≤ 4 * (n / 4) + 4 := by omega
    have : (n : ℝ) + 1 ≤ 4 * ((n / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
    linarith
  calc (((n / 4 : ℕ) : ℝ) + 1) ^ (-β) ≤ (((n : ℝ) + 1) / 4) ^ (-β) :=
        rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = 4 ^ β * ((n : ℝ) + 1) ^ (-β) := by
        rw [div_rpow (by positivity) (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
        field_simp

/-- **eq. `fp-survival-height`** (l.2270-2283). -/
theorem fvc_F_surv_height (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ a c₀ : ℝ, 0 < a ∧ 0 < c₀ ∧ ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      c₀ * fvd_W_g (fvd_beta p) k ≤ (fvd_W_Pw p).real
        (fvd_W_surv 1 k ∩ {z | a * ((k : ℝ) + 1) ^ fvd_beta p < ((fvd_W_Z z k : ℤ) : ℝ)}) := by
  obtain ⟨c₁, C₁, hc₁, -, hC₁, hb⟩ := fvd_W_q_bounds p hp0 hp hT
  obtain ⟨c₀', C₀, hc₀', hC₀, hsb⟩ := fvd_W_survival_bound p hp0 hp hT
  set β := fvd_beta p
  have hβ0 : 0 < β := lt_trans (by norm_num) (fvd_W_beta_gt hp0 hp)
  set ρ := c₁ * (2 : ℝ) ^ (-β)
  have hρ : 0 < ρ := mul_pos hc₁ (by positivity)
  set a := ρ / (4 * C₀ * C₁)
  have ha : 0 < a := by positivity
  refine ⟨a, ρ / 2, ha, by positivity, ⌈a ^ (-1 / β)⌉₊, fun k hk => ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- `g(k) ≤ a`
  have hga : fvd_W_g β k ≤ a := by
    have h1 : a ^ (-1 / β) ≤ (k : ℝ) + 1 := by
      have := (Nat.ceil_le).1 hk; linarith
    calc fvd_W_g β k = ((k : ℝ) + 1) ^ (-β) := rfl
      _ ≤ (a ^ (-1 / β)) ^ (-β) := rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = a := by rw [← rpow_mul ha.le]; field_simp; simp
  -- `g(2k) ≥ 2^{-β} g(k)`
  have hg2 : (2 : ℝ) ^ (-β) * fvd_W_g β k ≤ fvd_W_g β (2 * k) := by
    unfold fvd_W_g
    rw [← mul_rpow (by norm_num) hk1.le]
    refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    push_cast; linarith
  set H := ⌊a * ((k : ℝ) + 1) ^ β⌋₊
  set Big := fvd_W_surv 1 k ∩ {z | a * ((k : ℝ) + 1) ^ β < ((fvd_W_Z z k : ℤ) : ℝ)}
  have hsub : fvd_W_surv 1 (2 * k) ⊆
      Big ∪ {s | s ∈ fvd_W_surv 1 k ∧ fvd_W_sh k s ∈ fvd_W_surv (H + 1) k} := by
    intro s hs
    have hsk : s ∈ fvd_W_surv 1 k := fvd_W_surv_anti (by omega) hs
    by_cases hbig : a * ((k : ℝ) + 1) ^ β < ((fvd_W_Z s k : ℤ) : ℝ)
    · exact Or.inl ⟨hsk, hbig⟩
    right
    refine ⟨hsk, fun j hj => ?_⟩
    have hZk : 0 ≤ fvd_W_Z s k := by have := hsk k le_rfl; push_cast at this; omega
    have hZH : fvd_W_Z s k ≤ H := by
      have h1 : (fvd_W_Z s k).toNat ≤ H := Nat.le_floor (by
        rw [show (((fvd_W_Z s k).toNat : ℕ) : ℝ) = ((fvd_W_Z s k : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hZk]
        exact not_lt.1 hbig)
      omega
    rw [fvd_W_Z_sh]
    have := hs (k + j) (by omega)
    push_cast at this ⊢; omega
  have hm := fvd_W_markov' p (fvd_W_dep_surv 1 k) (fvd_W_dep_surv (H + 1) k)
  have h1 : (fvd_W_Pw p).real (fvd_W_surv 1 (2 * k)) ≤ (fvd_W_Pw p).real Big +
      (fvd_W_Pw p).real (fvd_W_surv 1 k) * (fvd_W_Pw p).real (fvd_W_surv (H + 1) k) := by
    rw [← hm]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h2 : (fvd_W_Pw p).real (fvd_W_surv (H + 1) k) ≤ C₀ * (2 * a) := by
    have := (hsb (H + 1) k (by omega)).2
    rw [measureReal_def]
    refine this.trans ?_
    have hH : (H : ℝ) ≤ a * ((k : ℝ) + 1) ^ β := Nat.floor_le (by positivity)
    have hgk : ((k : ℝ) + 1) ^ β * fvd_W_g β k = 1 := by
      unfold fvd_W_g; rw [← rpow_add hk1]; simp
    have hg0 := (fvd_W_g_pos β k).le
    push_cast
    have : ((H : ℝ) + 1) * fvd_W_g β k ≤ a + fvd_W_g β k := by nlinarith
    nlinarith
  have hlow := (hb (2 * k)).1
  have hup := (hb k).2
  have hgk0 := (fvd_W_g_pos β k).le
  have hP0 : 0 ≤ (fvd_W_Pw p).real (fvd_W_surv (H + 1) k) := measureReal_nonneg
  have : (fvd_W_Pw p).real (fvd_W_surv 1 k) * (fvd_W_Pw p).real (fvd_W_surv (H + 1) k) ≤
      C₁ * fvd_W_g β k * (C₀ * (2 * a)) :=
    mul_le_mul hup h2 hP0 (by positivity)
  have e : C₁ * fvd_W_g β k * (C₀ * (2 * a)) = ρ / 2 * fvd_W_g β k := by
    simp only [a]; field_simp; ring
  have : c₁ * ((2 : ℝ) ^ (-β) * fvd_W_g β k) ≤ c₁ * fvd_W_g β (2 * k) :=
    mul_le_mul_of_nonneg_left hg2 hc₁.le
  nlinarith

end FV
