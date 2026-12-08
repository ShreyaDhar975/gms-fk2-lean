import FV.CompletionTightU

/-!
# FV result 37, part (a): auxiliary facts

Monotonicity of the box in `C`, a lower bound `μ(B_n^δ(C)) ≥ r μ(J > m)`, termwise summation
of conditional bounds over histories, and the triangle inequalities for the typed counts.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_B_hist_mono {ν C C' δ : ℝ} {n : ℕ} {x : List Sym} (hC : 1 ≤ C) (hCC : C ≤ C')
    (h : fve_histBox ν C δ n x) : fve_histBox ν C' δ n x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have hs : 0 ≤ √(δ * n) := Real.sqrt_nonneg _
  have hd : √(δ * n) / C' ≤ √(δ * n) / C := div_le_div_of_nonneg_left hs (by linarith) hCC
  have hm : C * √(δ * n) ≤ C' * √(δ * n) := mul_le_mul_of_nonneg_right hCC hs
  have hν : C * (n : ℝ) ^ ν ≤ C' * (n : ℝ) ^ ν := mul_le_mul_of_nonneg_right hCC (by positivity)
  exact ⟨h0, hd.trans h1, h2.trans hm, hd.trans h3, h4.trans hm, h5.trans hν⟩

lemma fve_B_Box_mono {ν C C' δ : ℝ} {n : ℕ} (hC : 1 ≤ C) (hCC : C ≤ C') :
    fve_Box ν C δ n ⊆ fve_Box ν C' δ n :=
  fun _ ⟨h1, h2⟩ => ⟨h1, fve_B_hist_mono hC hCC h2⟩

lemma fve_B_measurable_W (ν C δ : ℝ) (n : ℕ) : MeasurableSet (fve_B_W ν C δ n) :=
  (fve_B_depOn_seg (fve_m δ n) (fve_histBox ν C δ n)).measurableSet

/-- `μ(B_n^δ(C)) ≥ r μ(J > m)` for `C ≥ 4`. -/
theorem fve_B_Box_lower (hP : fve_Prem) {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hF : fve_FewF p ν) (hMED : Imported.MeanderEndpointDensity)
    {C : ℝ} (hC : 4 ≤ C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      r * (mu p (fve_B_Jn (fve_m δ n))).toReal ≤ (mu p (fve_Box ν C δ n)).toReal := by
  have hpar' := hpar
  obtain ⟨hp0, hp, -, hν2, -, -, -, -⟩ := hpar'
  obtain ⟨Cc⟩ := hP.SC p hp0 hp
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hM⟩ := GMS.PS.exists_meanderLaw hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML
    (P' := Cc.P) Cc.B Cc.hB Cc.hind p hp0 hp
  obtain ⟨-, ⟨cl, hcl0, hcl⟩⟩ := hMED p hp0 hp Mhat hM
  obtain ⟨cJ, hcJ, hJlow⟩ := fve_B_Jn_lower hP hp0 hp
  obtain ⟨CF, hCF⟩ := hF 8
  have hlow := fve_B_meander_low hM hcl hcl0 hδ0 hδ1 hν2
  set L := cl * (3 / 5 * fve_B_sig δ) ^ (2 + 2 * GMS.coneMu p) / 2
  have hL : 0 < L := by have := fve_B_sig_pos hδ0 hδ1; positivity
  refine ⟨L / 2, by positivity, ?_⟩
  obtain ⟨N4, hN4⟩ := fve_B_scale hδ0 hδ1 hν2 (θ := 1 / 10) (by norm_num)
  obtain ⟨N6, hN6⟩ := exists_nat_gt (2 * |CF| / (L * cJ))
  filter_upwards [hlow, eventually_ge_atTop (max N4 (max N6 1))] with n hn hn'
  simp only [max_le_iff] at hn'
  obtain ⟨hn4, hn6, hn1⟩ := hn'
  set m := fve_m δ n
  obtain ⟨hm1, -⟩ := hN4 n hn4
  obtain ⟨hmn, -⟩ := fve_B_m_facts hδ0 (by linarith) n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set μJ := (mu p (fve_B_Jn m)).toReal
  -- the `Wref` part lies in the box
  have hW : (mu p (fve_B_Jn m ∩ fve_B_Wref ν δ n)).toReal ≤ (mu p (fve_Box ν C δ n)).toReal := by
    rw [← fve_B_ae_eq p (W := fve_B_Jn m ∩ fve_B_Wref ν δ n) (fun X hX => hX.1)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    rintro X ⟨⟨-, hX⟩, hJ⟩
    exact ⟨hJ, fve_B_hist_mono (by norm_num) hC hX⟩
  have hBad : (mu p (fve_B_Bad ν δ n)).toReal ≤ L / 2 * μJ := by
    have hsub : fve_B_Bad ν δ n ⊆ {X | ∃ j : ℕ, j ≤ n ∧
        (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} := fun X hX => ⟨m, hmn, hX⟩
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      ((hCF n hn1).trans ?_)
    have r3 : (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
    have hinv : |CF| * (n : ℝ)⁻¹ ≤ L / 2 * cJ := by
      have h1 : 2 * |CF| / (L * cJ) < n := lt_of_lt_of_le hN6 (by exact_mod_cast hn6)
      rw [div_lt_iff₀ (by positivity)] at h1
      rw [← div_eq_mul_inv, div_le_iff₀ hn0]; linarith
    have hJl : cJ * (n : ℝ) ^ (-2 : ℝ) ≤ μJ := hJlow m n hm1 hmn
    calc CF * (n : ℝ) ^ (-8 : ℝ) ≤ |CF| * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹) :=
          mul_le_mul (le_abs_self _) r3 (by positivity) (abs_nonneg _)
      _ = (|CF| * (n : ℝ)⁻¹) * (n : ℝ) ^ (-2 : ℝ) := by ring
      _ ≤ (L / 2 * cJ) * (n : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = L / 2 * (cJ * (n : ℝ) ^ (-2 : ℝ)) := by ring
      _ ≤ L / 2 * μJ := mul_le_mul_of_nonneg_left hJl (by positivity)
  have hU : (mu p (fve_B_Jn m ∩ (fve_B_Wref ν δ n ∪ fve_B_Bad ν δ n))).toReal ≤
      (mu p (fve_B_Jn m ∩ fve_B_Wref ν δ n)).toReal + (mu p (fve_B_Bad ν δ n)).toReal := by
    rw [Set.inter_union_distrib_left]
    refine (measureReal_union_le _ _).trans ?_
    simp only [measureReal_def]
    gcongr
    · exact measure_ne_top _ _
    · exact Set.inter_subset_right
  have := hn
  linarith

/-- Termwise summation over histories of a conditional bound. -/
lemma fve_B_sum_ratio (μ : Measure Seq) (m : ℕ) (E G W : Set Seq) (hW : MeasurableSet W)
    (q : ℝ≥0∞) (h : ∀ x, μ (E ∩ Gᶜ ∩ (W ∩ fve_B_G m x)) ≤ q * μ (E ∩ (W ∩ fve_B_G m x))) :
    μ (E ∩ Gᶜ ∩ W) ≤ q * μ (E ∩ W) := by
  rw [fve_B_measure_tsum μ m _ W hW, fve_B_measure_tsum μ m E W hW, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum h

/-- The final-diameter event of result 36. -/
def fve_B_Fin (A δ : ℝ) (n : ℕ) : Set Seq :=
  {X | ∀ j : ℕ, fve_m δ n ≤ j → j ≤ n →
    ((window X (-(j : ℤ)) (-(fve_m δ n : ℤ) - 1)).length : ℝ) ≤ A * √(δ * n)}

lemma fve_B_measurable_Fin (A δ : ℝ) (n : ℕ) : MeasurableSet (fve_B_Fin A δ n) := by
  have : fve_B_Fin A δ n = ⋂ j : ℕ, {X | (fun r : Reduced => fve_m δ n ≤ j → j ≤ n →
      (r.length : ℝ) ≤ A * √(δ * n)) (window X (-(j : ℤ)) (-(fve_m δ n : ℤ) - 1))} := by
    ext X; simp [fve_B_Fin]
  rw [this]
  exact MeasurableSet.iInter fun j => (GMS.depOn_window (a := -(j : ℤ)) (b := -(fve_m δ n : ℤ) - 1)
    (fun r : Reduced => fve_m δ n ≤ j → j ≤ n → (r.length : ℝ) ≤ A * √(δ * n))).measurableSet

lemma fve_B_dHC_comm (X : Seq) (i j : ℕ) : fve_B_dHC X i j = fve_B_dHC X j i := by
  unfold fve_B_dHC; rw [abs_sub_comm, abs_sub_comm (cO _ .C : ℝ)]

lemma fve_B_dHC_tri (X : Seq) (i j k : ℕ) : fve_B_dHC X i j ≤ fve_B_dHC X i k + fve_B_dHC X k j := by
  unfold fve_B_dHC
  have := abs_sub_le (cO (window X (-(i : ℤ)) (-1)) .H : ℝ) (cO (window X (-(k : ℤ)) (-1)) .H)
    (cO (window X (-(j : ℤ)) (-1)) .H)
  have := abs_sub_le (cO (window X (-(i : ℤ)) (-1)) .C : ℝ) (cO (window X (-(k : ℤ)) (-1)) .C)
    (cO (window X (-(j : ℤ)) (-1)) .C)
  linarith

lemma fve_B_dHC_fin (X : Seq) {k j : ℕ} (hkj : k ≤ j) :
    fve_B_dHC X j k ≤ 2 * (window X (-(j : ℤ)) (-(k : ℤ) - 1)).length := by
  unfold fve_B_dHC
  have := fve_B_cO_diff X hkj .H
  have := fve_B_cO_diff X hkj .C
  linarith

end FV
