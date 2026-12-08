import FV.OuterForward3
import FV.OuterForward4

/-!
# FV result 19: Lemma `lem:fp-tails` (two tails for the first forward block)

Source: `source/finite_volume_proof_reviewed.tex`, l.2105-2295.

Main theorem `fvc_fp_tails`: for `0 < p < 1/2`, `γ = 2 - 1/β`, there are `C, c > 0` with
`P[B_1 > x] ≤ C x^{-γ}` and `P[C_1 > x] ≥ c x^{-γ}` for `x ≥ 1` (`fvc_StmtFpTails p`).

Premises: `FV.Imported.ReducedWalkTail` (Berestycki–Da Silva, eq. `fp-T-tail`) and the two
interfaces `fvc_StmtTreeMax` (eq. `fp-tree-max`, Lemma 16) and `fvc_StmtXiMean` (`E Ξ = 1`),
both proved elsewhere (`FV/OuterLuk.lean`, `FV/OuterXi.lean`) and taken as hypotheses.

Route (files `FV/OuterForward1..4.lean`):
1. `fvc_F_tau1_iff` (eq. `fp-word-law`, word level), `fvc_F_core_good` (atom boundaries,
   eq. `fp-C-endpoint`), `fvc_F_walkB_comp` (`B` in atom time = `B` in own time).
2. `fvc_F_occupation` (eq. `fp-occupation`, atom-time form), `fvc_F_B_le`, `fvc_F_C_ge`.
3. `fvc_F_term_C/H/SC` (coin interleaving: own-time product formula), `fvc_F_coin_split`,
   `fvc_F_coin_half` (Chernoff; these replace the weights `w_n` of eq. `fp-weight`).
4. `fvc_F_min_sum` (the split integral of l.2252-2266), `fvc_F_surv_height`
   (eq. `fp-survival-height`).
Here: `fvc_F_B_tail` (upper tail; union bound `B = B^H + B^C`, each colour by the same
computation) and `fvc_F_C_tail` (lower tail, summing over `4M ≤ n ≤ 8M`, `M ≍ x^{1/β}`).

*Deviations.* (i) `w_n ≍ (n+1)^{-β}` is not formed; we use per-`n` coin bounds instead.
(ii) The upper tail uses `∑_n g(n) min(C g(n), C/x)` directly instead of `E[T^{1-β}; B_* > x]`
(the same split at `n = x^{1/β}`). (iii) Finiteness of `τ_1` is not used: on `{τ_1 = ∞}` the junk
value of `B_1` is `0`. Exponent algebra: `β ∈ (1/2,1)`, `γ = 2 - 1/β ∈ (0,1)`,
`D · D^{-(1-β)/β} = D^γ`, `(D^{-1/β})^{1-2β} = D^γ`, `M^{1-2β} ≍ x^{(1-2β)/β} = x^{-γ}`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace FV

lemma fvc_F_stepLaw_ne (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    fvd_stepLaw p {0} ≠ 1 := by
  haveI := fvd_A_stepLaw_prob p hp0 hp
  intro h
  have h1 : ENNReal.ofReal (1 / 2) ≤ fvd_stepLaw p {-1} := by
    rw [fvd_A_stepLaw_single p hp0, if_pos rfl]
    exact le_self_add.trans le_self_add
  have h2 : fvd_stepLaw p ({0} ∪ {-1}) = fvd_stepLaw p {0} + fvd_stepLaw p {-1} :=
    measure_union (by simp) (measurableSet_singleton _)
  have h3 := prob_le_one (μ := fvd_stepLaw p) (s := {0} ∪ {-1})
  rw [h2, h] at h3
  have : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := by simp
  have h4 : 1 + ENNReal.ofReal (1 / 2) ≤ 1 := (add_le_add le_rfl h1).trans h3
  have : (1 : ℝ≥0∞) < 1 + ENNReal.ofReal (1 / 2) :=
    ENNReal.lt_add_right ENNReal.one_ne_top (ne_of_gt this)
  exact absurd h4 (not_le.2 this)

lemma fvc_F_ps_eq (z : ℕ → ℤ) : fvc_ps z = fvd_W_Z z := rfl

/-- `E[F; T > k]` for `F = 1{B > y}` is at most `min(1, C_t/(y+1))` and `P[T > k]`. -/
lemma fvc_F_fB_bounds (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] {Ct y : ℝ}
    (hCt : ∀ x : ℝ, 0 ≤ x → ((Measure.infinitePi fun _ : ℕ => fvd_stepLaw p)
      (fvc_treeBigSeq x)).toReal ≤ Ct / (x + 1)) (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ (fvd_W_Pw p (fvc_F_EB y k)).toReal ∧
      (fvd_W_Pw p (fvc_F_EB y k)).toReal ≤ min 1 (Ct / (y + 1)) ∧
      (fvd_W_Pw p (fvc_F_EB y k)).toReal ≤ fvc_F_h p k := by
  refine ⟨ENNReal.toReal_nonneg, le_min ?_ ?_, ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) (hCt y hy)
    rintro z ⟨hs, hb⟩
    refine ⟨k, fun m hm => ?_, by rw [fvc_F_ps_eq]; exact hb⟩
    have := hs m hm; rw [fvc_F_ps_eq]; push_cast at this; omega
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)

/-- Per-`n` bound for the upper tail. -/
lemma fvc_F_Qn_upper (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] {β A Ct x : ℝ}
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hCt : ∀ x : ℝ, 0 ≤ x → ((Measure.infinitePi fun _ : ℕ => fvd_stepLaw p)
      (fvc_treeBigSeq x)).toReal ≤ Ct / (x + 1))
    (hh : ∀ n, fvc_F_h p n ≤ A * fvd_W_g β n) (n : ℕ) :
    (fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiB x n a}).toReal ≤
      2 * (4 ^ β * A * fvd_W_g β n * min (4 ^ β * A * fvd_W_g β n) (min 1 (Ct / (x / 2 + 1))) +
        2 * exp (-(n : ℝ) / 8) * min 1 (Ct / (x / 2 + 1))) := by
  set D := min 1 (Ct / (x / 2 + 1))
  have hy : 0 ≤ x / 2 := by linarith
  have hfb := fvc_F_fB_bounds p hCt hy
  have hh0 : ∀ n, 0 ≤ fvc_F_h p n := fun n => measureReal_nonneg
  have hh1 : ∀ n, fvc_F_h p n ≤ 1 := fun n => by
    unfold fvc_F_h; exact measureReal_le_one
  have hD : 0 ≤ D := (hfb 0).1.trans (hfb 0).2.1
  -- union bound
  have hsub : {a : ℕ → Bool × ℤ | fvc_F_good n a ∧ fvc_F_PsiB x n a} ⊆
      {a | fvc_F_good n a ∧ x / 2 < ((fvc_walkB (fvd_SH a) n : ℤ) : ℝ)} ∪
        {a | fvc_F_good n a ∧ x / 2 < ((fvc_walkB (fvd_SC a) n : ℤ) : ℝ)} := by
    rintro a ⟨hg, hb⟩
    unfold fvc_F_PsiB at hb; push_cast at hb
    by_cases h : x / 2 < ((fvc_walkB (fvd_SH a) n : ℤ) : ℝ)
    · exact Or.inl ⟨hg, h⟩
    · exact Or.inr ⟨hg, by push_neg at h; linarith⟩
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top (fvc_F_Q p) _, measure_ne_top (fvc_F_Q p) _⟩)
    ((measure_mono hsub).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), fvc_F_term_H,
    fvc_F_term_C] at hle
  set m := n / 4
  have bH := fvc_F_coin_split hβ hA (fun j => (fvd_W_Pw p (fvc_F_EB (x / 2) j)).toReal)
    (fvc_F_h p) (fun j => (hfb j).1) hh0 (fun j => (hfb j).2.1) hh1
    (fun j => (hfb j).2.2.trans (hh j)) hh n
  have bC := fvc_F_coin_split hβ hA (fvc_F_h p)
    (fun j => (fvd_W_Pw p (fvc_F_EB (x / 2) j)).toReal) hh0 (fun j => (hfb j).1) hh1
    (fun j => (hfb j).2.1) hh (fun j => (hfb j).2.2.trans (hh j)) n
  have hg4 := fvc_F_g_div4 hβ n
  have hAg : A * fvd_W_g β m ≤ 4 ^ β * A * fvd_W_g β n := by
    have := mul_le_mul_of_nonneg_left hg4 hA; linarith [mul_comm A (4 ^ β)]
  have hAg0 : 0 ≤ A * fvd_W_g β m := mul_nonneg hA (fvd_W_g_pos β m).le
  have k1 : min (A * fvd_W_g β m) D * min (A * fvd_W_g β m) 1 ≤
      4 ^ β * A * fvd_W_g β n * min (4 ^ β * A * fvd_W_g β n) D := by
    rw [mul_comm]
    exact mul_le_mul ((min_le_left _ _).trans hAg) (min_le_min hAg le_rfl)
      (le_min hAg0 hD) (by linarith)
  have k2 : min (A * fvd_W_g β m) 1 * min (A * fvd_W_g β m) D ≤
      4 ^ β * A * fvd_W_g β n * min (4 ^ β * A * fvd_W_g β n) D := by
    rw [mul_comm]; exact k1
  have e1 : D * 1 = D := mul_one D
  have e2 : 1 * D = D := one_mul D
  rw [e1] at bH; rw [e2] at bC
  linarith

/-- **Upper tail** `P[B_1 > x] ≤ C x^{-γ}`. -/
theorem fvc_F_B_tail (hT : FV.Imported.ReducedWalkTail) (hTree : fvc_StmtTreeMax)
    (hXi : fvc_StmtXiMean) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (mu p {X | x < (fvc_blkB X 1 : ℝ)}).toReal ≤ C * x ^ (-fvc_gamma p) := by
  haveI := fvd_A_stepLaw_prob p hp0 hp
  set β := fvd_beta p
  have hβ1 := fvd_W_beta_gt hp0 hp
  have hβ2 := fvd_W_beta_lt hp0 hp
  have hβ0 : 0 < β := by linarith
  have hγ : fvc_gamma p = 2 - 1 / β := rfl
  have hγ0 : 0 < 2 - 1 / β := by
    have : 1 / β < 2 := by rw [div_lt_iff₀ hβ0]; linarith
    linarith
  have hγ1 : 2 - 1 / β ≤ 1 := by
    have : 1 ≤ 1 / β := by rw [le_div_iff₀ hβ0]; linarith
    linarith
  obtain ⟨Ct, hCt0, hCt⟩ := hTree (fvd_stepLaw p) (fvd_W_stepLaw_lt p) (hXi p hp0 hp)
    (fvc_F_stepLaw_ne p hp0 hp)
  obtain ⟨c₁, C₁, -, -, hC₁, hb⟩ := fvd_W_q_bounds p hp0 hp hT
  have hh : ∀ n, fvc_F_h p n ≤ C₁ * fvd_W_g β n := fun n => (hb n).2
  set A' := 4 ^ β * C₁ with hA'
  obtain ⟨Kc, hKc, hmin⟩ := fvc_F_min_sum hβ1 hβ2 (A := A') (by positivity)
  set r := exp (-1 / 8)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := by rw [show (1:ℝ) = exp 0 from exp_zero.symm]; exact exp_lt_exp.2 (by norm_num)
  set Gs := (1 - r)⁻¹
  have hGs : 0 < Gs := inv_pos.2 (by linarith)
  set K := 2 * (A' * Kc + 2 * Gs) * (2 * Ct) ^ (2 - 1 / β)
  refine ⟨p / 2 * K + 1, by positivity, fun x hx => ?_⟩
  set D := min 1 (Ct / (x / 2 + 1))
  have hD0 : 0 < D := lt_min one_pos (by positivity)
  have hD1 : D ≤ 1 := min_le_left _ _
  -- the sum of the per-`n` bounds
  have hsumN : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      (fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiB x n a}).toReal ≤ K * x ^ (-(2 - 1 / β)) := by
    intro N
    have hq := fun n => fvc_F_Qn_upper p (x := x) hβ0.le hC₁.le (by linarith) hCt hh n
    refine (Finset.sum_le_sum fun n _ => hq n).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have s1 : ∑ n ∈ Finset.range N, 4 ^ β * C₁ * fvd_W_g β n * min (4 ^ β * C₁ * fvd_W_g β n) D
        ≤ A' * (Kc * D ^ (2 - 1 / β)) := by
      calc _ = A' * ∑ n ∈ Finset.range N, fvd_W_g β n * min (A' * fvd_W_g β n) D := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by rw [hA']; ring
        _ ≤ A' * (Kc * D ^ (2 - 1 / β)) :=
            mul_le_mul_of_nonneg_left (hmin D hD0 hD1 N) (by positivity)
    have s2 : ∑ n ∈ Finset.range N, 2 * exp (-(n : ℝ) / 8) * D ≤ 2 * Gs * D := by
      have : ∀ n : ℕ, exp (-(n : ℝ) / 8) = r ^ n := fun n => by
        rw [← exp_nat_mul]; congr 1; ring
      simp_rw [this]
      have e : ∑ n ∈ Finset.range N, 2 * r ^ n * D = 2 * D * ∑ n ∈ Finset.range N, r ^ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      rw [e]
      have : ∑ n ∈ Finset.range N, r ^ n ≤ Gs := by
        calc _ ≤ ∑' n, r ^ n :=
              (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun n _ => pow_nonneg hr0 n)
          _ = Gs := tsum_geometric_of_lt_one hr0 hr1
      nlinarith
    have hDγ : D ≤ D ^ (2 - 1 / β) := by
      calc D = D ^ (1 : ℝ) := (rpow_one D).symm
        _ ≤ D ^ (2 - 1 / β) := rpow_le_rpow_of_exponent_ge hD0 hD1 hγ1
    have hDx : D ^ (2 - 1 / β) ≤ (2 * Ct) ^ (2 - 1 / β) * x ^ (-(2 - 1 / β)) := by
      have h1 : D ≤ 2 * Ct * x⁻¹ := by
        refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ (by positivity)]
        have : 0 < x := by linarith
        field_simp; nlinarith
      calc D ^ (2 - 1 / β) ≤ (2 * Ct * x⁻¹) ^ (2 - 1 / β) := rpow_le_rpow hD0.le h1 hγ0.le
        _ = _ := by
            rw [mul_rpow (by positivity) (by positivity), inv_rpow (by linarith),
              ← rpow_neg (by linarith)]
    have hDγ0 : 0 ≤ D ^ (2 - 1 / β) := rpow_nonneg hD0.le _
    have : 2 * (A' * (Kc * D ^ (2 - 1 / β)) + 2 * Gs * D) ≤
        2 * (A' * Kc + 2 * Gs) * D ^ (2 - 1 / β) := by nlinarith
    have hx0 : 0 ≤ x ^ (-(2 - 1 / β)) := rpow_nonneg (by linarith) _
    have hc0 : 0 ≤ 2 * (A' * Kc + 2 * Gs) := by positivity
    calc _ ≤ 2 * (A' * (Kc * D ^ (2 - 1 / β)) + 2 * Gs * D) := by nlinarith
      _ ≤ 2 * (A' * Kc + 2 * Gs) * D ^ (2 - 1 / β) := this
      _ ≤ 2 * (A' * Kc + 2 * Gs) * ((2 * Ct) ^ (2 - 1 / β) * x ^ (-(2 - 1 / β))) :=
          mul_le_mul_of_nonneg_left hDx hc0
      _ = K * x ^ (-(2 - 1 / β)) := by simp only [K]; ring
  have hKx : 0 ≤ K * x ^ (-(2 - 1 / β)) := by
    have : 0 ≤ x ^ (-(2 - 1 / β)) := rpow_nonneg (by linarith) _
    positivity
  have htsum : ∑' n, fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiB x n a} ≤
      ENNReal.ofReal (K * x ^ (-(2 - 1 / β))) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.2 fun n _ => measure_ne_top _ _) hKx,
      ENNReal.toReal_sum fun n _ => measure_ne_top _ _]
    exact hsumN N
  have hmu := (fvc_F_B_le p hp0 hp (by linarith : (0 : ℝ) ≤ x)).trans
    (by gcongr : ENNReal.ofReal (p / 2) * ∑' n, fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiB x n a}
      ≤ ENNReal.ofReal (p / 2) * ENNReal.ofReal (K * x ^ (-(2 - 1 / β))))
  rw [← ENNReal.ofReal_mul (by linarith)] at hmu
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) hmu
  rw [hγ]
  have hx0 : 0 ≤ x ^ (-(2 - 1 / β)) := rpow_nonneg (by linarith) _
  nlinarith

/-- Per-`n` lower bound for `C_1`. -/
lemma fvc_F_Qn_lower (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] {β c₁ c₀ x : ℝ}
    (hβ : 0 ≤ β) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (M : ℕ)
    (hh : ∀ n, c₁ * fvd_W_g β n ≤ fvc_F_h p n)
    (hf : ∀ k, M ≤ k → c₀ * fvd_W_g β k ≤ (fvd_W_Pw p (fvc_F_EC x k)).toReal)
    (n : ℕ) (hM : 4 * M ≤ n) (h8 : 8 ≤ n) :
    c₁ * c₀ * fvd_W_g β n ^ 2 / 2 ≤ (fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiC x n a}).toReal := by
  rw [fvc_F_term_SC]
  set P : ℕ → ℝ := fun k => (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal
  have hg := (fvd_W_g_pos β n).le
  have hpt : ∀ k ∈ Finset.range (n + 1),
      (if M ≤ k then P k else 0) * (c₁ * c₀ * fvd_W_g β n ^ 2) ≤
        P k * fvc_F_h p (n - k) * (fvd_W_Pw p (fvc_F_EC x k)).toReal := by
    intro k hk
    have hP : 0 ≤ P k := ENNReal.toReal_nonneg
    have hk' : k ≤ n := by simp at hk; omega
    by_cases hMk : M ≤ k
    · rw [if_pos hMk]
      have e1 : c₁ * fvd_W_g β n ≤ fvc_F_h p (n - k) :=
        (mul_le_mul_of_nonneg_left (fvd_W_g_anti hβ (by omega)) hc₁).trans (hh _)
      have e2 : c₀ * fvd_W_g β n ≤ (fvd_W_Pw p (fvc_F_EC x k)).toReal :=
        (mul_le_mul_of_nonneg_left (fvd_W_g_anti hβ hk') hc₀).trans (hf k hMk)
      have := mul_le_mul e1 e2 (by positivity) ((mul_nonneg hc₁ hg).trans e1)
      calc P k * (c₁ * c₀ * fvd_W_g β n ^ 2) = P k * ((c₁ * fvd_W_g β n) * (c₀ * fvd_W_g β n)) := by
            ring
        _ ≤ P k * (fvc_F_h p (n - k) * (fvd_W_Pw p (fvc_F_EC x k)).toReal) :=
            mul_le_mul_of_nonneg_left this hP
        _ = _ := by ring
    · rw [if_neg hMk, zero_mul]
      exact mul_nonneg (mul_nonneg hP measureReal_nonneg) ENNReal.toReal_nonneg
  refine le_trans ?_ (Finset.sum_le_sum hpt)
  rw [← Finset.sum_mul]
  have q : ∑ k ∈ Finset.range (n + 1), (if M ≤ k then P k else 0) =
      (fvd_W_Pb {b | M ≤ fvd_W_cF b n}).toReal := fvc_F_sum_P_ite n (M ≤ ·)
  rw [q]
  have := fvc_F_coin_half n M hM h8
  have h0 : 0 ≤ c₁ * c₀ * fvd_W_g β n ^ 2 := by positivity
  nlinarith

/-- **Lower tail** `P[C_1 > x] ≥ c x^{-γ}`. -/
theorem fvc_F_C_tail (hT : FV.Imported.ReducedWalkTail) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x →
      c * x ^ (-fvc_gamma p) ≤ (mu p {X | x < (fvc_blkCnt X 1 .C : ℝ)}).toReal := by
  haveI := fvd_A_stepLaw_prob p hp0 hp
  set β := fvd_beta p
  have hβ1 := fvd_W_beta_gt hp0 hp
  have hβ2 := fvd_W_beta_lt hp0 hp
  have hβ0 : 0 < β := by linarith
  have hγ : fvc_gamma p = 2 - 1 / β := rfl
  obtain ⟨c₁, C₁, hc₁, -, -, hb⟩ := fvd_W_q_bounds p hp0 hp hT
  obtain ⟨a, c₀, ha, hc₀, k₀, hk⟩ := fvc_F_surv_height p hp0 hp hT
  set Cm := a ^ (-1 / β) + k₀ + 3
  have hCm : 0 < Cm := by positivity
  set c := p / 2 * (c₁ * c₀ / 2 * 4 * (9 : ℝ) ^ (-(2 * β)) * Cm ^ (1 - 2 * β))
  refine ⟨c, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set M := max ⌈(x / a) ^ (1 / β)⌉₊ (max k₀ 2)
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMk : k₀ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMx : (x / a) ^ (1 / β) ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hx1 : 1 ≤ x ^ (1 / β) := one_le_rpow hx (by positivity)
  have hMC : (M : ℝ) ≤ Cm * x ^ (1 / β) := by
    have h1 : (M : ℝ) ≤ (x / a) ^ (1 / β) + 1 + k₀ + 2 := by
      have e1 := Nat.ceil_lt_add_one (rpow_nonneg (by positivity : 0 ≤ x / a) (1 / β))
      rcases le_total ⌈(x / a) ^ (1 / β)⌉₊ (max k₀ 2) with h | h
      · rw [show M = max k₀ 2 from max_eq_right h]
        have : ((max k₀ 2 : ℕ) : ℝ) ≤ k₀ + 2 := by
          have : max k₀ 2 ≤ k₀ + 2 := by omega
          exact_mod_cast this
        have := rpow_nonneg (by positivity : 0 ≤ x / a) (1 / β)
        linarith
      · rw [show M = ⌈(x / a) ^ (1 / β)⌉₊ from max_eq_left h]
        have := (Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)
        linarith
    have e2 : (x / a) ^ (1 / β) = a ^ (-1 / β) * x ^ (1 / β) := by
      rw [div_rpow hx0.le ha.le, neg_div, rpow_neg ha.le]; ring
    rw [e2] at h1
    have : ((k₀ : ℝ) + 3) ≤ ((k₀ : ℝ) + 3) * x ^ (1 / β) := le_mul_of_one_le_right (by positivity) hx1
    simp only [Cm]; nlinarith
  -- `x ≤ a (k+1)^β` for `k ≥ M`
  have hf : ∀ k, M ≤ k → c₀ * fvd_W_g β k ≤ (fvd_W_Pw p (fvc_F_EC x k)).toReal := by
    intro k hMk'
    have hxk : x ≤ a * ((k : ℝ) + 1) ^ β := by
      have h1 : (x / a) ^ (1 / β) ≤ (k : ℝ) + 1 := by
        have : (M : ℝ) ≤ k := by exact_mod_cast hMk'
        linarith
      have h2 := rpow_le_rpow (rpow_nonneg (by positivity) _) h1 hβ0.le
      rw [← rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', rpow_one] at h2
      rw [div_le_iff₀ ha] at h2; linarith
    refine (hk k (hMk.trans hMk')).trans ?_
    rw [measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    rintro z ⟨hs, hz⟩
    exact ⟨hs, lt_of_le_of_lt hxk hz⟩
  have hh : ∀ n, c₁ * fvd_W_g β n ≤ fvc_F_h p n := fun n => (hb n).1
  set L := c₁ * c₀ / 2 * ((9 * (M : ℝ)) ^ (-β)) ^ 2
  have hL : ∀ n ∈ Finset.Icc (4 * M) (8 * M), L ≤
      (fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiC x n a}).toReal := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    refine le_trans ?_ (fvc_F_Qn_lower p hβ0.le hc₁.le hc₀.le M hh hf n hn.1 (by omega))
    have hgn : (9 * (M : ℝ)) ^ (-β) ≤ fvd_W_g β n := by
      unfold fvd_W_g
      refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have : (n : ℝ) ≤ 8 * M := by exact_mod_cast hn.2
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      linarith
    have h0 : 0 ≤ (9 * (M : ℝ)) ^ (-β) := rpow_nonneg (by positivity) _
    have := pow_le_pow_left₀ h0 hgn 2
    simp only [L]
    nlinarith [mul_pos hc₁ hc₀]
  have hsum : (4 * (M : ℝ)) * L ≤ ∑ n ∈ Finset.Icc (4 * M) (8 * M),
      (fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiC x n a}).toReal := by
    have := Finset.card_nsmul_le_sum _ _ _ hL
    rw [Nat.card_Icc, nsmul_eq_mul] at this
    refine le_trans ?_ this
    have hL0 : 0 ≤ L := by positivity
    have : (4 * (M : ℝ)) ≤ ((8 * M + 1 - 4 * M : ℕ) : ℝ) := by
      rw [show 8 * M + 1 - 4 * M = 4 * M + 1 by omega]; push_cast; linarith
    nlinarith
  -- the exponent algebra
  have hMpos : (0 : ℝ) < M := by have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
                                 linarith
  have e3 : (4 * (M : ℝ)) * L = c₁ * c₀ / 2 * 4 * (9 : ℝ) ^ (-(2 * β)) * (M : ℝ) ^ (1 - 2 * β) := by
    simp only [L]
    rw [← rpow_natCast, ← rpow_mul (by positivity), mul_rpow (by norm_num) hMpos.le]
    have : (M : ℝ) ^ (1 - 2 * β) = M * (M : ℝ) ^ (-β * ((2 : ℕ) : ℝ)) := by
      rw [show (1 - 2 * β) = 1 + (-β * ((2 : ℕ) : ℝ)) by push_cast; ring,
        rpow_add hMpos, rpow_one]
    rw [this, show -(2 * β) = -β * ((2 : ℕ) : ℝ) by push_cast; ring]; ring
  have e4 : Cm ^ (1 - 2 * β) * x ^ (-(2 - 1 / β)) ≤ (M : ℝ) ^ (1 - 2 * β) := by
    have := rpow_le_rpow_of_nonpos hMpos hMC (by linarith : 1 - 2 * β ≤ 0)
    rw [mul_rpow hCm.le (by positivity), ← rpow_mul hx0.le] at this
    rw [show 1 / β * (1 - 2 * β) = -(2 - 1 / β) by field_simp; ring] at this
    exact this
  have hge := fvc_F_C_ge p hp0 hp x
  have hfin := ENNReal.sum_le_tsum (f := fun n => fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiC x n a})
    (Finset.Icc (4 * M) (8 * M))
  have hE : ENNReal.ofReal (p / 2 * ∑ n ∈ Finset.Icc (4 * M) (8 * M),
      (fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiC x n a}).toReal) ≤
      mu p {X | x < (fvc_blkCnt X 1 .C : ℝ)} := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
      (fun n _ => ENNReal.toReal_nonneg)]
    simp_rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine le_trans ?_ hge
    gcongr
  have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hE
  rw [hγ]
  have hp2 : 0 ≤ (p : ℝ) / 2 := by positivity
  have hK0 : 0 ≤ c₁ * c₀ / 2 * 4 * (9 : ℝ) ^ (-(2 * β)) := by positivity
  have := mul_le_mul_of_nonneg_left e4 hK0
  have := mul_le_mul_of_nonneg_left (hsum.trans' (le_of_eq e3.symm) |>.trans le_rfl) hp2
  simp only [c]
  nlinarith

/-- **FV result 19, Lemma `lem:fp-tails`** (l.2229) for the first forward block. -/
theorem fvc_fp_tails (hT : FV.Imported.ReducedWalkTail) (hTree : fvc_StmtTreeMax)
    (hXi : fvc_StmtXiMean) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    fvc_StmtFpTails p := by
  obtain ⟨C, hC, hup⟩ := fvc_F_B_tail hT hTree hXi hp0 hp
  obtain ⟨c, hc, hlow⟩ := fvc_F_C_tail hT hp0 hp
  exact ⟨C, c, hC, hc, fun x hx => ⟨hup x hx, hlow x hx⟩⟩

end FV
