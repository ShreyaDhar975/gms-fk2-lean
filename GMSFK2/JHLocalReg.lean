import GMSFK2.LongSup

/-!
# `prop-J^H-local-reg`

For `C > 1` and `q ∈ (0,1)` there are `A > 0` and `m_*` such that for `m ≥ m_*` and
`(k,l) ∈ [C^{-1}m², Cm²] × [-Cm, Cm]` with `k + l + m` even,
`P(sup_{j ≤ J_m^H} |X(-j,-1)| ≤ A m | (J_m^H, L_m^H) = (k,l)) ≥ 1 - q`.

FAITHFULNESS: the parity restriction is needed. For `k + l + m` odd the conditioning event has
probability `0` (`qJL_parity`); see the `prop-J^H-local` finding in the progress log.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hp0 hp1 in
/-- `g` is bounded below on compact boxes in `{t > 0}`. -/
lemma gJL_lower {C : ℝ} (hC : 1 ≤ C) {t v : ℝ} (ht1 : 1 / C ≤ t) (ht2 : t ≤ C) (hv : |v| ≤ C) :
    AJL p / C ^ 2 * exp (-(a1JL p + a2JL p * (C + cJL p) ^ 2) * C) ≤ gJL p (t, v) := by
  have hC0 : 0 < C := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hA := A_pos hp0 hp1
  have ha1 := a1_pos hp0 hp1
  have ha2 := a2_pos hp0 hp1
  have hc := cJL_pos hp0 hp1
  simp only [gJL, if_pos ht]
  rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 1 / C ^ 2 ≤ (t ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ht.le ht2 2)
  have hvc : (v - cJL p) ^ 2 ≤ (C + cJL p) ^ 2 := by
    have : |v - cJL p| ≤ C + cJL p := (abs_sub _ _).trans (by rw [abs_of_pos hc]; linarith)
    calc (v - cJL p) ^ 2 = |v - cJL p| ^ 2 := (sq_abs _).symm
      _ ≤ (C + cJL p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hinv : 1 / t ≤ C := by
    rw [div_le_iff₀ ht]; rw [div_le_iff₀ hC0] at ht1; linarith
  have h2 : exp (-(a1JL p + a2JL p * (C + cJL p) ^ 2) * C) ≤
      exp (-(a1JL p + a2JL p * (v - cJL p) ^ 2) / t) := by
    apply exp_le_exp.2
    rw [neg_mul, neg_div, neg_le_neg_iff]
    have hpos : 0 ≤ a1JL p + a2JL p * (v - cJL p) ^ 2 := by positivity
    calc (a1JL p + a2JL p * (v - cJL p) ^ 2) / t = (a1JL p + a2JL p * (v - cJL p) ^ 2) * (1 / t) := by
          ring
      _ ≤ (a1JL p + a2JL p * (C + cJL p) ^ 2) * C := by
          apply mul_le_mul (by nlinarith) hinv (by positivity) (by positivity)
  calc AJL p / C ^ 2 * exp (-(a1JL p + a2JL p * (C + cJL p) ^ 2) * C)
      = AJL p * (1 / C ^ 2) * exp (-(a1JL p + a2JL p * (C + cJL p) ^ 2) * C) := by ring
    _ ≤ AJL p * (t ^ 2)⁻¹ * exp (-(a1JL p + a2JL p * (v - cJL p) ^ 2) / t) := by
        gcongr

include hSC hLC hHJ hNA hDoney hp0 hp1

/-- **`prop-J^H-local-reg`** (with the parity restriction). -/
theorem JH_local_reg (C : ℝ) (hC : 1 < C) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ A : ℝ, 0 < A ∧ ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → ∀ (k : ℕ) (l : ℤ),
      (m : ℝ) ^ 2 / C ≤ k → (k : ℝ) ≤ C * (m : ℝ) ^ 2 → |(l : ℝ)| ≤ C * m →
      Even ((k : ℤ) + l + m) →
        (1 - q) * (mu p (EJL m k l)).toReal ≤
          (mu p (EJL m k l ∩ {X | ∀ j ∈ Finset.Icc 1 k,
            ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * m})).toReal := by
  obtain ⟨C', a1, ha1, hsup⟩ := JH_long_exact_sup hSC hLC hHJ hNA hDoney hp0 hp1
  set g0 := AJL p / C ^ 2 * exp (-(a1JL p + a2JL p * (C + cJL p) ^ 2) * C) with hg0
  have hg0p : 0 < g0 := by have := A_pos hp0 hp1; positivity
  have hC0 : 0 < C := by linarith
  have hsC : 0 < √C := Real.sqrt_pos.2 hC0
  set Lg := |Real.log ((|C'| + 1) / (q * g0))| + 1
  have hLg : 0 < Lg := by positivity
  set A := √C / a1 * Lg
  have hA : 0 < A := by positivity
  refine ⟨A, hA, ?_⟩
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (JH_local hSC hLC hHJ hDoney hp0 hp1 g0 hg0p)
  refine ⟨max m0 1, fun m hm k l hk1 hk2 hl hpar => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm1
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hk : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by
    have : (0 : ℕ) < k := by exact_mod_cast hkpos
    exact_mod_cast this)
  set P := (mu p (EJL m k l)).toReal
  -- local lower bound
  have hloc := hm0 m (le_trans (le_max_left _ _) hm) k l
  have hg : g0 ≤ gJL p ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m) := by
    apply gJL_lower hp0 hp1 hC.le
    · rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hC0] at hk1
      calc 1 / C * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 / C := by ring
        _ ≤ (k : ℝ) := by rw [div_le_iff₀ hC0]; linarith
    · rw [div_le_iff₀ (by positivity)]; exact hk2
    · rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0']; exact hl
  rw [if_pos hpar] at hloc
  have hPlow : g0 / (m : ℝ) ^ 3 ≤ P := by
    rw [div_le_iff₀ (by positivity)]
    have := (abs_lt.1 hloc).1
    show g0 ≤ (mu p (EJL m k l)).toReal * (m : ℝ) ^ 3
    have e : (mu p {X | 1 ≤ JH X m ∧ JH X m = k ∧ LH X m = l}).toReal = P := rfl
    rw [e] at this
    nlinarith
  -- the bad part
  have hbad := hsup m hm1 k hk l (A * m) (by positivity)
  have hsk : √(k : ℝ) ≤ √C * m := by
    rw [show √C * (m : ℝ) = √(C * (m : ℝ) ^ 2) by
      rw [Real.sqrt_mul hC0.le, Real.sqrt_sq hm0'.le]]
    exact Real.sqrt_le_sqrt hk2
  have hskp : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkpos
  have hexp : exp (-a1 * (m : ℝ) ^ 2 / k - a1 * (A * m) / √(k : ℝ)) ≤ q * g0 / (|C'| + 1) := by
    have h1 : -a1 * (m : ℝ) ^ 2 / k - a1 * (A * m) / √(k : ℝ) ≤ -Lg := by
      have h2 : a1 * (A * m) / √(k : ℝ) ≥ Lg := by
        rw [ge_iff_le, le_div_iff₀ hskp]
        have : a1 * A = √C * Lg := by
          rw [show A = √C / a1 * Lg from rfl]; field_simp
        calc Lg * √(k : ℝ) ≤ Lg * (√C * m) := mul_le_mul_of_nonneg_left hsk hLg.le
          _ = a1 * (A * m) := by rw [show a1 * (A * (m:ℝ)) = (a1 * A) * m by ring, this]; ring
      have h3 : 0 ≤ a1 * (m : ℝ) ^ 2 / k := by positivity
      have e : -a1 * (m : ℝ) ^ 2 / k = -(a1 * (m : ℝ) ^ 2 / k) := by ring
      rw [e]; linarith
    refine (exp_le_exp.2 h1).trans ?_
    have hpos : 0 < (|C'| + 1) / (q * g0) := by positivity
    calc exp (-Lg) ≤ exp (-Real.log ((|C'| + 1) / (q * g0))) := by
          apply exp_le_exp.2
          have := le_abs_self (Real.log ((|C'| + 1) / (q * g0)))
          simp only [Lg]; linarith
      _ = q * g0 / (|C'| + 1) := by
          rw [Real.exp_neg, Real.exp_log hpos, inv_div]
  have hbad' : (mu p (EJL m k l ∩ Hsup k (A * m))).toReal ≤ q * P := by
    refine hbad.trans ?_
    have hE0 := exp_pos (-a1 * (m : ℝ) ^ 2 / k - a1 * (A * m) / √(k : ℝ))
    calc C' * exp (-a1 * (m : ℝ) ^ 2 / k - a1 * (A * m) / √(k : ℝ)) / (m : ℝ) ^ 3
        ≤ (|C'| + 1) * (q * g0 / (|C'| + 1)) / (m : ℝ) ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          calc C' * exp (-a1 * (m : ℝ) ^ 2 / k - a1 * (A * m) / √(k : ℝ))
              ≤ (|C'| + 1) * exp (-a1 * (m : ℝ) ^ 2 / k - a1 * (A * m) / √(k : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith [le_abs_self C']) hE0.le
            _ ≤ (|C'| + 1) * (q * g0 / (|C'| + 1)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = q * (g0 / (m : ℝ) ^ 3) := by field_simp
      _ ≤ q * P := mul_le_mul_of_nonneg_left hPlow hq0.le
  -- conclude
  have hmeasE : MeasurableSet (EJL m k l) := (depOn_EJL m k l).measurableSet
  have hmeasH : MeasurableSet (Hsup k (A * m)) := (depOn_Hsup k _).measurableSet
  have hsplit := measure_inter_add_diff (EJL m k l) hmeasH (μ := mu p)
  have hdiff : EJL m k l \ Hsup k (A * m) ⊆ EJL m k l ∩ {X | ∀ j ∈ Finset.Icc 1 k,
      ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * m} := by
    rintro X ⟨hE, hH⟩
    refine ⟨hE, fun j hj => ?_⟩
    by_contra hc
    exact hH ⟨j, hj, (not_le.1 hc).le⟩
  have hP : P = (mu p (EJL m k l ∩ Hsup k (A * m))).toReal +
      (mu p (EJL m k l \ Hsup k (A * m))).toReal := by
    simp only [P]
    rw [← hsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hmono := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hdiff (μ := mu p))
  nlinarith

end main

end FK2
end GMS
