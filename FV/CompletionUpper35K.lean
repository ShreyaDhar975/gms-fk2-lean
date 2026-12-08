import FV.CompletionUpperM
import FV.CompletionUpper35R

/-!
# FV result 35: the shell kernel off the box `H_n(B)` (l.3605-3700)

`fve_U5_shell_kernel`: for a regularized time `π̃` (slack `ε₂ < ε₁`, exponent `M = 3`),
`μ(E_n^l ∩ (T_k \ H_n(B))) ≤ K (1 + 8 max(C_reg,1)) (e^{-c(B - 1/ε₀)} + 4/B) L^{-3} e^{-ck} μ(T_k)`.

Off the box, either one of `h(z), c(z) > BL`, `n - π̃ < L²/B` holds (and the record kernel gains
`e^{-c(B-1/ε₀)}`), or the final buffer is small, `c_f(z)+1 < 2L/B`, and the inverse-buffer factor
is bounded by `(4/B) (L/(c_f+1))²`, integrated with the second moment (`fve_U_moment`, `s = 2`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

set_option maxHeartbeats 3200000 in
/-- **The kernel bound on a shell, off the box.** -/
theorem fve_U5_shell_kernel {p : unitInterval} {ν ξ ε₀ ε₁ ε₂ : ℝ} (hP : fve_Prem)
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hε₂ : 0 < ε₂) (hε₂₁ : ε₂ < ε₁) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (C B : ℝ) (n l k : ℕ) (x : List Sym) (πt : Seq → ℕ) (Creg : ℝ),
      fvd_R_IsRegularized p (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) ε₂ (fve_L ξ n) Creg 3 πt →
      2 ≤ B → 1 / (ε₁ - ε₂) ≤ B → B ≤ fve_L ξ n → 1 ≤ fve_L ξ n →
      (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁ →
      (l : ℝ) ≤ fve_L ξ n / ε₀ →
      (mu p (fve_E ξ ε₁ n l ∩ (fve_U_T ν ξ ε₁ C n l x k \ fve_HB ν ξ ε₁ C B n πt))).toReal ≤
        K * (1 + 8 * max Creg 1) * (exp (-c * (B - 1 / ε₀)) + 4 / B) / (fve_L ξ n : ℝ) ^ 3 *
          exp (-c * k) * (mu p (fve_U_T ν ξ ε₁ C n l x k)).toReal := by
  obtain ⟨hp0, hp1, -, -, -, -, hε₀, hε₁⟩ := hpar
  obtain ⟨CR, hCR, -, hRN⟩ := fvd_shield_RN hP.SC hP.LC hP.RWT hp0 hp1
  obtain ⟨CJ, a1, ha1, hJ⟩ := JH_long_exact_sup hP.SC hP.LC hP.HJ hP.NA hP.Doney hp0 hp1
  have hCJ : 0 ≤ CJ := by
    have h := hJ 1 le_rfl 1 le_rfl 0 1 one_pos
    have : 0 ≤ (mu p (EJL 1 1 0 ∩ Hsup 1 1)).toReal := ENNReal.toReal_nonneg
    have h2 : 0 < exp (-a1 * ((1 : ℕ) : ℝ) ^ 2 / ((1 : ℕ) : ℝ) - a1 * 1 / √((1 : ℕ) : ℝ)) /
        ((1 : ℕ) : ℝ) ^ 3 := by positivity
    by_contra hc; push Not at hc
    have : CJ * exp (-a1 * ((1 : ℕ) : ℝ) ^ 2 / ((1 : ℕ) : ℝ) - a1 * 1 / √((1 : ℕ) : ℝ)) /
        ((1 : ℕ) : ℝ) ^ 3 < 0 := by rw [mul_div_assoc]; exact mul_neg_of_neg_of_pos hc h2
    linarith
  have he : 0 < ε₁ - ε₂ := by linarith
  set c := fve_U_c (ε₁ - ε₂) a1
  have hc0 : 0 < c := fve_U_c_pos he ha1
  have hK0 := fve_U_K_pos (ε₀ := ε₀) (α := a1) he
  set K0 := CR * CJ * (exp (c * ε₂) * fve_U_K ε₀ (ε₁ - ε₂) a1)
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨3 * K0 + 1, c, by positivity, hc0,
    fun C B n l k x πt Creg hreg hB2 hBe hBL hL1 hx hlL => ?_⟩
  set L := fve_L ξ n with hLdef
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hB0 : 0 < B := by linarith
  have hregc := hreg
  obtain ⟨-, hreg1, hreg3, -, -⟩ := hregc
  set T := fve_U_T ν ξ ε₁ C n l x k
  set HB := fve_HB ν ξ ε₁ C B n πt
  set D : Set Seq := {X | X ∈ T ∧ πt X < n ∧ X ∉ HB}
  have hDet : fvd_R_Determined {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} D πt := by
    refine ⟨fun X hX => hX.1.1.1, fun X hX X' hX' hτ hag => ?_⟩
    obtain ⟨hπ1, hπ2, -⟩ := hreg1 X hX.1.1.1
    obtain ⟨hπ1', hπ2', -⟩ := hreg1 X' hX'
    have hpe := fvd_R_pi_eq_of_agree hπ1 hπ2 (hτ ▸ hπ1') (hτ ▸ hπ2')
      (fun i hi => (hag i hi).symm)
    have hseg : segment X' (-(πt X' : ℤ)) (-1) = segment X (-(πt X : ℤ)) (-1) := by
      rw [hτ]; exact (fvd_R_segment_eq_iff _).2 hag
    refine ⟨fve_U_T_transfer hx hX.1 hX' ?_, by rw [hτ]; exact hX.2.1, fun hH => hX.2.2
      ⟨hX.1.1.1, hX.2.1, hseg ▸ hH.2.2⟩⟩
    have hpe' : fve_U_pi ξ ε₁ n X' = fve_U_pi ξ ε₁ n X := hpe.symm
    rw [hpe']
    apply (fvd_R_segment_eq_iff _).2
    intro i hi
    have h' : (fve_U_pi ξ ε₁ n X : ℤ) ≤ πt X := by exact_mod_cast hπ1
    exact hag i (by simp only [Finset.mem_Icc] at hi ⊢; constructor <;> omega)
  have hDm : MeasurableSet D := fve_U_det_meas hreg3 hDet
  have hTm : MeasurableSet T := fve_U_DetPi_meas (fve_U_T_detPi k hx)
  -- the kernel bound per observed word
  set g : List Sym → ℝ≥0∞ := fun w => ENNReal.ofReal (fve_U_g CR CJ a1 n l w)
  have hg : ∀ w, (D ∩ fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w).Nonempty →
      mu p (fvd_R_EwB {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w (fve_U_B n l w)) ≤
        g w * mu p (fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w) := by
    rintro w ⟨X, hXD, -, hXw⟩
    have hwn : w.length < n := by rw [← hXw, fvd_R_segment_length]; exact hXD.2.1
    have hBdep := fve_U_B_dep n l w
    have h1 := hRN _ _ hreg3 w (fve_U_B n l w) hBdep.measurableSet
      (fvd_R_depOn_negDep hBdep)
    have ho1 : 1 ≤ fvd_o (reduce w).orders := fve_U_o_pos _
    have h2 := hJ (fvd_o (reduce w).orders) ho1 (n - w.length) (by omega)
      (((reduce w).orders.count (.ord .C) : ℤ) - l)
      (|(((reduce w).orders.count (.ord .C) : ℤ) - l : ℤ)| + 1 : ℝ) (by positivity)
    have hEw0 : 0 ≤ (mu p (fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w)).toReal :=
      ENNReal.toReal_nonneg
    have hmax0 : 0 ≤ max 1 ((fvd_o (reduce w).orders : ℝ) / (fvd_cf (reduce w).orders + 1)) :=
      le_trans zero_le_one (le_max_left _ _)
    have h3 : (mu p (fvd_R_EwB {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w (fve_U_B n l w))).toReal ≤
        fve_U_g CR CJ a1 n l w * (mu p (fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w)).toReal := by
      refine le_trans h1 ?_
      unfold fve_U_g
      have e : (|(((reduce w).orders.count (.ord .C) : ℤ) - l : ℤ)| + 1 : ℝ) =
          |((reduce w).orders.count (.ord .C) : ℝ) - l| + 1 := by push_cast; rfl
      have h2' : (mu p (fve_U_B n l w)).toReal ≤ CJ * (exp (-a1 * (fvd_o (reduce w).orders : ℝ) ^ 2 /
          ((n - w.length : ℕ) : ℝ) - a1 * (|((reduce w).orders.count (.ord .C) : ℝ) - l| + 1) /
            √((n - w.length : ℕ) : ℝ)) / (fvd_o (reduce w).orders : ℝ) ^ 3) := by
        unfold fve_U_B; refine le_trans h2 (le_of_eq ?_); rw [e, mul_div_assoc]
      calc CR * max 1 ((fvd_o (reduce w).orders : ℝ) / (fvd_cf (reduce w).orders + 1)) *
            (mu p (fve_U_B n l w)).toReal *
            (mu p (fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w)).toReal
          ≤ CR * max 1 ((fvd_o (reduce w).orders : ℝ) / (fvd_cf (reduce w).orders + 1)) *
            (CJ * (exp (-a1 * (fvd_o (reduce w).orders : ℝ) ^ 2 /
              ((n - w.length : ℕ) : ℝ) - a1 * (|((reduce w).orders.count (.ord .C) : ℝ) - l| + 1) /
                √((n - w.length : ℕ) : ℝ)) / (fvd_o (reduce w).orders : ℝ) ^ 3)) *
            (mu p (fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w)).toReal := by gcongr
        _ = _ := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fvd_R_Ew _ πt w)), ← ENNReal.ofReal_mul
      (by unfold fve_U_g; positivity)]
    exact ENNReal.ofReal_le_ofReal h3
  have hA : ∀ X ∈ fve_E ξ ε₁ n l ∩ (T \ HB), X ∈ D ∧
      shiftBy (-(πt X : ℤ)) X ∈ fve_U_B n l (segment X (-(πt X : ℤ)) (-1)) := by
    rintro X ⟨⟨hJn, hwin, hπJ⟩, hXT, hXH⟩
    obtain ⟨-, hτJ, -⟩ := hreg1 X hπJ
    have hτn : πt X < n := hJn ▸ hτJ
    refine ⟨⟨hXT, hτn, hXH⟩, ?_⟩
    have hF := (hreg3 X hπJ).1
    have := fve_U_kernel_event hτn hJn hwin hF
    simpa [fve_U_B, fvd_R_segment_length, fvd_R_obs, window] using this
  have hstep := fve_U_varStep p hreg3 hDet (fve_U_B n l) g hg hA
  set A : ℝ := K0 / (L : ℝ) ^ 3 * exp (-c * k)
  have hA0 : 0 ≤ A := by positivity
  set η := exp (-c * (B - 1 / ε₀))
  have hη : 0 ≤ η := (exp_pos _).le
  have hη4 : 0 ≤ η + 4 / B := by positivity
  have hpt : ∀ X ∈ D, g (segment X (-(πt X : ℤ)) (-1)) ≤
      ENNReal.ofReal A * (ENNReal.ofReal (2 * η) + ENNReal.ofReal (η + 4 / B) *
        ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ (2 : ℝ))) := by
    rintro X ⟨⟨⟨hπJ, hπn, -, hfp⟩, hk⟩, hτn, hnHB⟩
    obtain ⟨hπ1, hτJ, hnf, hhf, hhH, hcC⟩ := hreg1 X hπJ
    set w := segment X (-(πt X : ℤ)) (-1)
    have hwl : w.length = πt X := fvd_R_segment_length _ _
    have hy : (reduce w).orders = fvd_R_obs X (πt X) := rfl
    set y := fvd_R_obs X (πt X)
    have hcond := (fvd_R_pi_spec hπJ).1
    have ha : (fve_a ξ ε₁ n : ℝ) ≤ fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X := by exact_mod_cast hcond.1
    have haR : (n : ℝ) - ((L : ℝ) ^ 2) / ε₁ ≤ fve_a ξ ε₁ n := Nat.le_ceil _
    have hHR : ε₁ * L ≤ (fve_H ξ ε₁ n : ℝ) := Nat.le_ceil _
    have hHf : (fve_H ξ ε₁ n : ℝ) ≤ fvd_hf (fvd_R_obs X (fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X)) := by exact_mod_cast hcond.2.1
    have hπτ : (fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X : ℝ) ≤ πt X := by exact_mod_cast hπ1
    have hkpos : (0 : ℝ) < ((n - w.length : ℕ) : ℝ) := by
      have : 0 < n - w.length := by omega
      exact_mod_cast this
    have hkL : ((n - w.length : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 / ε₁ := by
      rw [Nat.cast_sub (by omega), hwl]; linarith
    have hhf_le : (fvd_hf y : ℝ) ≤ y.count (.ord .H) := by exact_mod_cast fvd_R_hf_le_count y
    have ho : (fvd_o y : ℝ) = y.count (.ord .H) + y.count .flex + 1 := by
      unfold fvd_o; push_cast; ring
    have hoz : (y.count (.ord .H) : ℝ) ≤ fvd_o y := by
      rw [ho]; have := Nat.cast_nonneg (α := ℝ) (y.count .flex); linarith
    have hoL : (ε₁ - ε₂) * L ≤ fvd_o y := by
      rw [ho]; have := Nat.cast_nonneg (α := ℝ) (y.count .flex); nlinarith
    have hcC' : (fve_U_cp ξ ε₁ n X : ℝ) ≤ (y.count (.ord .C) : ℝ) + (L : ℝ) / 2 := by
      simpa only [fve_U_cp, fve_U_pi] using hcC
    have hhH' : (fve_U_hp ξ ε₁ n X : ℝ) ≤ (y.count (.ord .H) : ℝ) + ε₂ * (L : ℝ) := by
      simpa only [fve_U_hp, fve_U_pi] using hhH
    have hcf0 : (0 : ℝ) ≤ fvd_cf y := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hcp0 : (0 : ℝ) ≤ fve_U_cp ξ ε₁ n X := Nat.cast_nonneg _
    have hker := fve_U5_kernel_real hε₀ hε₂ hε₂₁ ha1 hL0 hcf0 hkpos hkL hl0 hlL hcp0 hhH' hcC'
      hoz hoL
    have hSk : (k : ℝ) ≤ fve_U_Sv ξ ε₁ n l X := by
      rw [← hk]; exact Nat.floor_le (by unfold fve_U_Sv; positivity)
    have hexp1 : exp (-c * (1 + ((fve_U_hp ξ ε₁ n X : ℝ) + |(fve_U_cp ξ ε₁ n X : ℝ) - l|) / L)) ≤
        exp (-c * k) := by
      apply exp_le_exp.2
      have : (k : ℝ) ≤ 1 + ((fve_U_hp ξ ε₁ n X : ℝ) + |(fve_U_cp ξ ε₁ n X : ℝ) - l|) / L := hSk
      nlinarith
    -- off the box
    have hwn' : ((n - w.length : ℕ) : ℝ) = (n : ℝ) - w.length := by
      rw [Nat.cast_sub (by omega)]
    have hcase : B * L < (y.count (.ord .H) : ℝ) ∨ B * L < (y.count (.ord .C) : ℝ) ∨
        (fvd_cf y : ℝ) + 1 < 2 * L / B ∨ ((n - w.length : ℕ) : ℝ) < (L : ℝ) ^ 2 / B := by
      by_contra hno
      push Not at hno
      obtain ⟨h1, h2, h3, h4⟩ := hno
      apply hnHB
      refine ⟨hπJ, hτn, ?_⟩
      have hcfc : (fvd_cf y : ℝ) ≤ y.count (.ord .C) := by exact_mod_cast fvd_R_cf_le_count y
      have hflex : (y.count .flex : ℝ) ≤ fve_U_fp ξ ε₁ n X := by
        exact_mod_cast fve_U_flex_regularized hπ1 hnf
      have hLB : L / B ≤ (ε₁ - ε₂) * L := by
        rw [div_le_iff₀ hB0]
        have := (div_le_iff₀ he).1 hBe
        nlinarith
      have hLB1 : 1 ≤ (L : ℝ) / B := by rw [le_div_iff₀ hB0]; linarith
      have hnu : 0 ≤ (n : ℝ) ^ ν := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have e2 : 2 * (L : ℝ) / B = 2 * (L / B) := by ring
      rw [e2] at h3
      refine ⟨fvd_R_J_lt hτJ, ?_, h1, ?_, h2, ?_, ?_, ?_, ?_⟩
      · show (L : ℝ) / B ≤ (y.count (.ord .H) : ℝ)
        rw [ho] at hoL; have := Nat.cast_nonneg (α := ℝ) (y.count .flex)
        nlinarith
      · show (L : ℝ) / B ≤ (y.count (.ord .C) : ℝ)
        linarith
      · show (L : ℝ) / B ≤ (fvd_cf y : ℝ) + 1
        linarith
      · show (y.count .flex : ℝ) ≤ (C + 2) * (n : ℝ) ^ ν
        linarith
      · rw [← hwn']; exact h4
      · rw [← hwn']; exact hkL
    set E2 := exp (-c * ((y.count (.ord .H) : ℝ) / L + |(y.count (.ord .C) : ℝ) - l| / L +
        (L : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ)))
    have ht1 : 0 ≤ (y.count (.ord .H) : ℝ) / L := by positivity
    have ht2 : 0 ≤ |(y.count (.ord .C) : ℝ) - l| / L := by positivity
    have ht3 : 0 ≤ (L : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ) := by positivity
    have hE1 : E2 ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have hgo : B - 1 / ε₀ ≤ (y.count (.ord .H) : ℝ) / L + |(y.count (.ord .C) : ℝ) - l| / L +
        (L : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ) → E2 ≤ η := by
      intro hS
      apply exp_le_exp.2
      nlinarith
    have hiε : 0 ≤ 1 / ε₀ := by positivity
    have hx0 : 0 ≤ (L : ℝ) / (fvd_cf y + 1) := by positivity
    have hcase' : E2 ≤ η ∨ B / 2 < (L : ℝ) / (fvd_cf y + 1) := by
      rcases hcase with h | h | h | h
      · left; apply hgo
        have : B ≤ (y.count (.ord .H) : ℝ) / L := by rw [le_div_iff₀ hL0]; linarith
        linarith
      · left; apply hgo
        have h' : (B - 1 / ε₀) * L ≤ |(y.count (.ord .C) : ℝ) - l| := by
          have := le_abs_self ((y.count (.ord .C) : ℝ) - l)
          have e : (B - 1 / ε₀) * L = B * L - L / ε₀ := by ring
          linarith
        have : B - 1 / ε₀ ≤ |(y.count (.ord .C) : ℝ) - l| / L := by rw [le_div_iff₀ hL0]; exact h'
        linarith
      · right
        rw [lt_div_iff₀ (by positivity)]
        rw [lt_div_iff₀ hB0] at h
        linarith
      · left; apply hgo
        have : B ≤ (L : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ) := by
          rw [le_div_iff₀ hkpos]; rw [lt_div_iff₀ hB0] at h; linarith
        linarith
    have hfin : fve_U_g CR CJ a1 n l w ≤ A * (2 * η + (η + 4 / B) * ((L : ℝ) / (fvd_cf y + 1)) ^ 2) := by
      unfold fve_U_g
      rw [hy]
      have hCRJ : 0 ≤ CR * CJ := by positivity
      calc CR * CJ * (max 1 ((fvd_o y : ℝ) / (fvd_cf y + 1)) *
            (exp (-a1 * (fvd_o y : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ) -
              a1 * (|(y.count (.ord .C) : ℝ) - l| + 1) / √((n - w.length : ℕ) : ℝ)) /
              (fvd_o y : ℝ) ^ 3))
          ≤ CR * CJ * (exp (c * ε₂) * fve_U_K ε₀ (ε₁ - ε₂) a1 / (L : ℝ) ^ 3 *
            (1 + (L : ℝ) / (fvd_cf y + 1)) *
            exp (-c * (1 + ((fve_U_hp ξ ε₁ n X : ℝ) + |(fve_U_cp ξ ε₁ n X : ℝ) - l|) / L)) * E2) :=
            mul_le_mul_of_nonneg_left hker hCRJ
        _ ≤ CR * CJ * (exp (c * ε₂) * fve_U_K ε₀ (ε₁ - ε₂) a1 / (L : ℝ) ^ 3 *
            (1 + (L : ℝ) / (fvd_cf y + 1)) * exp (-c * k) * E2) := by gcongr
        _ = A * ((1 + (L : ℝ) / (fvd_cf y + 1)) * E2) := by simp only [A, K0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (fve_U5_case hx0 hE1 hη hB2 hcase') hA0
    show ENNReal.ofReal (fve_U_g CR CJ a1 n l w) ≤ _
    rw [Real.rpow_two, ← ENNReal.ofReal_mul hη4, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hA0]
    exact ENNReal.ofReal_le_ofReal hfin
  -- integrate
  have hmom : ∀ v, ∫⁻ X in fvd_R_G (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) v,
      ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ (2 : ℝ)) ∂(mu p) ≤
        ENNReal.ofReal (1 + 2 ^ ((2 : ℝ) + 1) * max Creg 1) *
          mu p (fvd_R_G (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) v) :=
    fun v => fve_U_moment p hreg (by norm_num) (by norm_num) hL1 v
  have hint := fve_U_unionG p (fve_U_T_detPi (ν := ν) (CF := C) (l := l) k hx) _ _ hmom
  have hDT : D ⊆ T := fun X h => h.1
  set Cs := 1 + 2 ^ ((2 : ℝ) + 1) * max Creg 1
  have hmx : 0 ≤ max Creg 1 := le_trans zero_le_one (le_max_right _ _)
  have hCs0 : 0 ≤ Cs := by positivity
  have hmain : mu p (fve_E ξ ε₁ n l ∩ (T \ HB)) ≤
      ENNReal.ofReal (A * (2 * η + (η + 4 / B) * Cs)) * mu p T := by
    calc mu p (fve_E ξ ε₁ n l ∩ (T \ HB)) ≤ ∫⁻ X in D, g (segment X (-(πt X : ℤ)) (-1)) ∂(mu p) :=
          hstep
      _ ≤ ∫⁻ X in D, ENNReal.ofReal A * (ENNReal.ofReal (2 * η) + ENNReal.ofReal (η + 4 / B) *
            ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ (2 : ℝ))) ∂(mu p) :=
          setLIntegral_mono' hDm hpt
      _ ≤ ∫⁻ X in T, ENNReal.ofReal A * (ENNReal.ofReal (2 * η) + ENNReal.ofReal (η + 4 / B) *
            ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ (2 : ℝ))) ∂(mu p) :=
          lintegral_mono_set hDT
      _ = ENNReal.ofReal A * (ENNReal.ofReal (2 * η) * mu p T + ENNReal.ofReal (η + 4 / B) *
            ∫⁻ X in T, ENNReal.ofReal
              (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ (2 : ℝ)) ∂(mu p)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
            setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (2 * η) * mu p T + ENNReal.ofReal (η + 4 / B) *
            (ENNReal.ofReal Cs * mu p T)) := by gcongr
      _ = ENNReal.ofReal A * (ENNReal.ofReal (2 * η) + ENNReal.ofReal (η + 4 / B) *
            ENNReal.ofReal Cs) * mu p T := by ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul hη4, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hA0]
  have hfinal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hfinal
  have e8 : (2 : ℝ) ^ ((2 : ℝ) + 1) = 8 := by norm_num
  have hCse : Cs = 1 + 8 * max Creg 1 := by simp only [Cs]; rw [e8]
  have hT0 : 0 ≤ (mu p T).toReal := ENNReal.toReal_nonneg
  have hq : 2 * η + (η + 4 / B) * Cs ≤ 3 * Cs * (η + 4 / B) := by
    have : 1 ≤ Cs := by linarith [show 0 ≤ 2 ^ ((2 : ℝ) + 1) * max Creg 1 by positivity]
    have h4 : 0 ≤ 4 / B := by positivity
    nlinarith
  calc (mu p (fve_E ξ ε₁ n l ∩ (T \ HB))).toReal ≤ A * (2 * η + (η + 4 / B) * Cs) * (mu p T).toReal :=
        hfinal
    _ ≤ A * (3 * Cs * (η + 4 / B)) * (mu p T).toReal := by gcongr
    _ = 3 * K0 * Cs * (η + 4 / B) / (L : ℝ) ^ 3 * exp (-c * k) * (mu p T).toReal := by
        simp only [A]; ring
    _ ≤ (3 * K0 + 1) * (1 + 8 * max Creg 1) * (exp (-c * (B - 1 / ε₀)) + 4 / B) / (L : ℝ) ^ 3 *
          exp (-c * k) * (mu p T).toReal := by
        rw [← hCse]; gcongr; linarith

end FV
