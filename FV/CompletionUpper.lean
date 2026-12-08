import FV.CompletionUpper30

/-!
# FV results 30 and 35 (part (b)): top file

* `fve_completion_upper : fve_Stmt30 …` — Proposition `completion-upper` (result 30), in
  `FV/CompletionUpper30.lean`.
* `fve_compact_buffer_b : fve_Stmt35b …` — the second assertion of Lemma `lc-compact-buffer`
  (result 35): on `H_n(B)`, the conditional probability of completion given the observed
  regularized history is at most `C_B L^{-3}` (l.3690-3693).

The first assertion of Lemma `lc-compact-buffer` (`P[H_n(B) | x, E_n^l] ≥ 1 − q`) is **not**
formalized here (see the report); hence `fve_Stmt35` itself is not proved in this file.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- **Lemma `lc-compact-buffer`, second assertion** (the conjunct (b) of `fve_Stmt35`,
with `B` arbitrary): for every `B > 1` there is `C_B` such that for large `n` (independent of
`δ` and of the regularized time), every regularized time `π̃` and every observed regularized
word `w` satisfying the `H_n(B)` conditions,
`P[E_n^l | π < J, X_{-π̃}⋯X_{-1} = w] ≤ C_B L^{-3}`. -/
def fve_Stmt35b (p : unitInterval) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ ε₂ : ℝ, ∀ Creg : ℝ, ∀ C : ℝ, 1 < C → ∀ B : ℝ, 1 < B → ∃ CB : ℝ, 0 < CB ∧ ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → ∀ πt : Seq → ℕ,
      fvd_R_IsRegularized p (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) ε₂ (fve_L ξ n) Creg 3 πt →
      ∀ l : ℕ, ∀ w : List Sym, fve_Hbox ν ξ ε₁ C B n w →
        (mu p (fve_E ξ ε₁ n l ∩
            fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w)).toReal ≤
          CB * (fve_L ξ n : ℝ) ^ (-3 : ℝ) *
            (mu p (fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X}
              πt w)).toReal

set_option maxHeartbeats 1600000 in
/-- **Lemma `lc-compact-buffer` (b)** (result 35, l.3690-3693). -/
theorem fve_compact_buffer_b {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} (hP : fve_Prem)
    (hpar : fve_Params p ν ξ ε₀ ε₁) : fve_Stmt35b p ν ξ ε₀ ε₁ := by
  obtain ⟨hp0, hp1, hν1, hν2, hξν, hξ1, hε₀, hε₁⟩ := hpar
  intro ε₂ Creg C hC B hB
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
  have hB0 : 0 < B := by linarith
  have hμ1 := GMS.coneMu_lt_one hp0
  obtain ⟨n₀, hn₀⟩ := fve_U_L_large (by linarith : (0 : ℝ) ≤ ν) (by linarith : ν < ξ / 2) (C + 2) 1
  refine ⟨CR * (CJ + 1) * (B * (B + 1)) * B ^ 3, by positivity, n₀, fun n hn πt hreg l w hw => ?_⟩
  set L := fve_L ξ n with hLdef
  set Ew := fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w
  obtain ⟨hwb, hhl, hhu, hcl, hcu, hcf, hf, ht1, ht2⟩ := hw
  have hLν := hn₀ n hn
  have hnu0 : 0 ≤ (n : ℝ) ^ ν := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCn : 0 ≤ (C + 2) * (n : ℝ) ^ ν := mul_nonneg (by linarith) hnu0
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hEw0 : 0 ≤ (mu p Ew).toReal := ENNReal.toReal_nonneg
  have hreg3 : fvd_R_Regular {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt :=
    hreg.2.2.1
  -- `|w| < n`
  have hwn : w.length < n := by
    have hL2 : 0 < (L : ℝ) ^ 2 / B := by positivity
    have : (w.length : ℝ) < n := by linarith
    exact_mod_cast this
  -- the inclusion into the kernel event
  have hsub : fve_E ξ ε₁ n l ∩ Ew ⊆ fvd_R_EwB {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X}
      πt w (fve_U_B n l w) := by
    rintro X ⟨⟨hJn, hwin, hπJ⟩, hXE, hXw⟩
    have hτ : πt X = w.length := by rw [← hXw, fvd_R_segment_length]
    refine ⟨hXE, hXw, ?_⟩
    have hF := (hreg3 X hπJ).1
    have := fve_U_kernel_event (t := πt X) (by omega) hJn hwin hF
    have hobs : fvd_R_obs X (πt X) = (reduce w).orders := by
      simp only [fvd_R_obs, window, hXw]
    rw [hobs, hτ] at this
    rw [hτ]; exact this
  have hBdep := fve_U_B_dep n l w
  have h1 := hRN _ _ hreg3 w (fve_U_B n l w) hBdep.measurableSet (fvd_R_depOn_negDep hBdep)
  set y := (reduce w).orders
  set o := fvd_o y
  have ho1 : 1 ≤ o := fve_U_o_pos _
  have h2 := hJ o ho1 (n - w.length) (by omega) ((y.count (.ord .C) : ℤ) - l)
    (|((y.count (.ord .C) : ℤ) - l : ℤ)| + 1 : ℝ) (by positivity)
  have hBw : (mu p (fve_U_B n l w)).toReal ≤ CJ / (o : ℝ) ^ 3 := by
    refine le_trans h2 ?_
    rw [mul_div_assoc]
    have : exp (-a1 * (o : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ) -
        a1 * (|((y.count (.ord .C) : ℤ) - l : ℤ)| + 1 : ℝ) / √((n - w.length : ℕ) : ℝ)) ≤ 1 := by
      apply exp_le_one_iff.2
      rw [show -a1 * (o : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ) =
        -(a1 * (o : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ)) by ring]
      have : 0 ≤ a1 * (o : ℝ) ^ 2 / ((n - w.length : ℕ) : ℝ) := by positivity
      have : 0 ≤ a1 * (|((y.count (.ord .C) : ℤ) - l : ℤ)| + 1 : ℝ) / √((n - w.length : ℕ) : ℝ) := by
        positivity
      linarith
    have ho3 : 0 < (o : ℝ) ^ 3 := by positivity
    calc CJ * (exp _ / (o : ℝ) ^ 3) ≤ CJ * (1 / (o : ℝ) ^ 3) := by gcongr
      _ = CJ / (o : ℝ) ^ 3 := by ring
  -- the numerics of `H_n(B)`
  have e_h : fve_h w = y.count (.ord .H) := rfl
  have e_f : fve_f w = y.count .flex := rfl
  have hoR : (o : ℝ) = y.count (.ord .H) + y.count .flex + 1 := by
    simp only [o, fvd_o]; push_cast; ring
  have hoL : (L : ℝ) / B ≤ o := by
    have hh : (L : ℝ) / B ≤ y.count (.ord .H) := hhl
    rw [hoR]; have := Nat.cast_nonneg (α := ℝ) (y.count .flex); linarith
  have hoU : (o : ℝ) ≤ (B + 1) * L := by
    have hh : (y.count (.ord .H) : ℝ) ≤ B * L := hhu
    have hff : (y.count .flex : ℝ) ≤ (C + 2) * (n : ℝ) ^ ν := hf
    rw [hoR]; linarith
  have hcf1 : (L : ℝ) / B ≤ fvd_cf y + 1 := hcf
  have hcfpos : 0 < (fvd_cf y : ℝ) + 1 := by positivity
  have hmax : max 1 ((o : ℝ) / (fvd_cf y + 1)) ≤ B * (B + 1) := by
    apply max_le
    · have : (1 : ℝ) * 1 ≤ B * (B + 1) := mul_le_mul hB.le (by linarith) zero_le_one hB0.le
      linarith
    · rw [div_le_iff₀ hcfpos]
      have : (B + 1) * L = B * (B + 1) * (L / B) := by field_simp
      have h4 := mul_le_mul_of_nonneg_left hcf1 (by positivity : (0 : ℝ) ≤ B * (B + 1))
      linarith
  have hopos : 0 < (o : ℝ) := by positivity
  have hinv : 1 / (o : ℝ) ^ 3 ≤ B ^ 3 / (L : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((L : ℝ) / B) ^ 3 ≤ (o : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hoL 3
    have e : ((L : ℝ) / B) ^ 3 * B ^ 3 = (L : ℝ) ^ 3 := by field_simp
    have h3 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ B ^ 3)
    rw [e] at h3; linarith
  have hLr : (L : ℝ) ^ (-3 : ℝ) = 1 / (L : ℝ) ^ 3 := by
    rw [Real.rpow_neg hL0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hmax0 : 0 ≤ max 1 ((o : ℝ) / (fvd_cf y + 1)) := le_trans zero_le_one (le_max_left _ _)
  calc (mu p (fve_E ξ ε₁ n l ∩ Ew)).toReal
      ≤ (mu p (fvd_R_EwB {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w
          (fve_U_B n l w))).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ CR * max 1 ((o : ℝ) / (fvd_cf y + 1)) * (mu p (fve_U_B n l w)).toReal *
          (mu p Ew).toReal := h1
    _ ≤ CR * (B * (B + 1)) * ((CJ + 1) * (B ^ 3 / (L : ℝ) ^ 3)) * (mu p Ew).toReal := by
        gcongr
        calc (mu p (fve_U_B n l w)).toReal ≤ CJ / (o : ℝ) ^ 3 := hBw
          _ = CJ * (1 / (o : ℝ) ^ 3) := by ring
          _ ≤ (CJ + 1) * (B ^ 3 / (L : ℝ) ^ 3) := by
              apply mul_le_mul (by linarith) hinv (by positivity) (by linarith)
    _ = CR * (CJ + 1) * (B * (B + 1)) * B ^ 3 * (L : ℝ) ^ (-3 : ℝ) * (mu p Ew).toReal := by
        rw [hLr]; ring

end FV
