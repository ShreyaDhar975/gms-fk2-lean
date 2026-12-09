import FV.Transfer48Tight
import FV.Transfer
import GMSConeTimes.NBShift

/-!
# FV result 48: the path coupling eq. `fv-path-coupling` (l.4747-4762)

`‖W_n - B_v‖_∞ → 0` in `ℚ_n`-probability on the good event `G_{n,q}`. Deterministically
(`fvu_cpl_det`), on `G_{n,q}` and on the no-flex event,
`‖W_n - B_v‖_∞ ≤ 3e + δ' + R r_n/(2n)` as soon as the end errors of eq. `fv-end-errors` are
`≤ e√n`, the modulus of `B_v` at scale `r_n/M` is `≤ δ'`, and `‖B_v‖_∞ ≤ R`. The end errors
are handled by `fvt_end_errors` and the polynomial lower bound on `P(E_n)`; the modulus and the
sup norm of `B_v` by the mixture decomposition and result 37.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal

noncomputable section

namespace FV

lemma fvu_lin_pt (a : ℤ → ℝ × ℝ) {k0 k1 : ℤ} {x : ℝ} (hx1 : (k0 : ℝ) ≤ x) (hx2 : x ≤ k1)
    (w : ℝ × ℝ) {C : ℝ} (h : ∀ i : ℤ, k0 ≤ i → i ≤ k1 → ‖a i - w‖ ≤ C) :
    ‖linInterp a x - w‖ ≤ C := by
  unfold linInterp
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · simpa [Int.floor_intCast, Int.fract_intCast] using h k1 (by exact_mod_cast hx1) le_rfl
  · have h1 : k0 ≤ ⌊x⌋ := Int.le_floor.2 hx1
    have h2 : ⌊x⌋ < k1 := Int.floor_lt.2 hx
    exact fvu_ob_conv _ _ _ (Int.fract_nonneg x) (Int.fract_lt_one x).le
      (h _ h1 h2.le) (h _ (by omega) (by omega))

lemma fvu_W_apply {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (s : Icc (0 : ℝ) 1) :
    fvt_W n X s = (√((2 * n : ℕ) : ℝ))⁻¹ •
      linInterp (GMS.Dint X) (((2 * n : ℕ) : ℝ) * (1 - (s : ℝ))) := by
  have e : ((fvt_lin 1 (-1) s : Icc (-1 : ℝ) 1) : ℝ) = 1 - s := by
    simp only [fvt_lin, ContinuousMap.coe_mk]
    rw [Set.projIcc_of_mem _ ⟨by linarith [s.2.2], by linarith [s.2.1]⟩]; ring
  rw [fvt_W, ContinuousMap.comp_apply, GMS.ZnPath_apply (2 * n) (by omega) X hX 1, e]

lemma fvu_V_apply {M b : ℕ} (hM : 1 ≤ M) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (s : Icc (0 : ℝ) 1) :
    (√(M : ℝ)) • fvt_B M (shiftBy (b : ℤ) X) s + GMS.Dint X ((b : ℤ) - 1) =
      linInterp (GMS.Dint X) (-((M : ℝ) * s) + ((b : ℝ) - 1)) := by
  have hX' : ∀ k, Y (shiftBy (b : ℤ) X) k ≠ .flex := fun k => by
    rw [Sheffield.Proved.VC.Y_shiftBy]; exact hX _
  rw [fvu_ob_B_apply hM hX' s]
  have e1 : shiftBy (-1) (shiftBy (b : ℤ) X) = GMS.FS.tr ((b : ℤ) - 1) X := by
    funext i; simp only [shiftBy, GMS.FS.tr]; congr 1; ring
  have e2 : GMS.Dint (GMS.FS.tr ((b : ℤ) - 1) X) =
      fun k => GMS.Dint X (k + ((b : ℤ) - 1)) - GMS.Dint X ((b : ℤ) - 1) :=
    funext (GMS.PS.Dint_tr _ X)
  rw [e1, e2, GMS.PS.linInterp_shift, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hM)), one_smul]
  push_cast; ring_nf

set_option maxHeartbeats 1000000 in
/-- **Deterministic coupling estimate.** -/
lemma fvu_cpl_det {n M b r : ℕ} {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (hn : 1 ≤ n)
    (hM : 1 ≤ M) (hMb : M + 1 ≤ b) (hb : b ≤ 2 * n) (hr : 2 * n ≤ M + r) {e δ' R : ℝ} (he : 0 ≤ e)
    (hL : ∀ i : ℤ, 0 ≤ i → i ≤ r → ‖GMS.Dint X i‖ ≤ e * √(n : ℝ))
    (hR : ∀ i : ℤ, 2 * (n : ℤ) - r ≤ i → i ≤ 2 * n → ‖GMS.Dint X i‖ ≤ e * √(n : ℝ))
    (hO : fvu_OscLe (fvt_B M (shiftBy (b : ℤ) X)) (r / M) δ')
    (hS : ∀ s, ‖fvt_B M (shiftBy (b : ℤ) X) s‖ ≤ R) (s : Icc (0 : ℝ) 1) :
    ‖fvt_W n X s - fvt_B M (shiftBy (b : ℤ) X) s‖ ≤ 3 * e + δ' + R * (r / (2 * n)) := by
  set V := fvt_B M (shiftBy (b : ℤ) X)
  set D := GMS.Dint X
  set Φ := linInterp D
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set N : ℕ := 2 * n with hN
  have hNr : (N : ℝ) = 2 * n := by rw [hN]; push_cast; ring
  have hs0 := s.2.1
  have hs1 := s.2.2
  have cMb : (M : ℝ) + 1 ≤ b := by exact_mod_cast hMb
  have cb : (b : ℝ) ≤ N := by exact_mod_cast hb
  have cr : (N : ℝ) ≤ M + r := by exact_mod_cast hr
  have hNM : (M : ℝ) ≤ N := by linarith
  set sN := √(N : ℝ)
  set sM := √(M : ℝ)
  have hsN : 0 < sN := Real.sqrt_pos.2 (by linarith)
  have hsMN : sM ≤ sN := Real.sqrt_le_sqrt hNM
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hsnN : √(n : ℝ) ≤ sN := Real.sqrt_le_sqrt (by rw [hNr]; linarith)
  have hsMM : sM * sM = M := Real.mul_self_sqrt hMr.le
  set t : ℝ := (N : ℝ) * (1 - s)
  set u : ℝ := -((M : ℝ) * s) + ((b : ℝ) - 1)
  set c : ℝ := max ((b : ℝ) - 1 - M) (min t ((b : ℝ) - 1))
  have hW : fvt_W n X s = sN⁻¹ • Φ t := fvu_W_apply hn hX s
  have hV : sM • V s + D ((b : ℤ) - 1) = Φ u := fvu_V_apply hM hX s
  -- interval facts
  have hNMs : ((N : ℝ) - M) * s ≤ N - M := mul_le_of_le_one_right (by linarith) hs1
  have hNMs0 : 0 ≤ ((N : ℝ) - M) * s := mul_nonneg (by linarith) hs0
  have htu1 : t - u ≤ r := by simp only [t, u]; nlinarith
  have htu2 : -(r : ℝ) ≤ t - u := by simp only [t, u]; nlinarith
  have hu1 : (b : ℝ) - 1 - M ≤ u := by simp only [u]; nlinarith
  have hu2 : u ≤ (b : ℝ) - 1 := by simp only [u]; nlinarith
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) (by linarith)
  have htN : t ≤ N := by simp only [t]; nlinarith
  -- clamp cases
  have hcu : |u - c| ≤ r ∧ (b : ℝ) - 1 - M ≤ c ∧ c ≤ (b : ℝ) - 1 ∧
      (c = t ∨ (0 ≤ t ∧ t ≤ r ∧ 0 ≤ c ∧ c ≤ r) ∨
        ((N : ℝ) - r ≤ t ∧ t ≤ N ∧ (N : ℝ) - r ≤ c ∧ c ≤ N)) := by
    rcases le_or_gt t ((b : ℝ) - 1 - M) with h1 | h1
    · have hc : c = (b : ℝ) - 1 - M := by
        simp only [c]; rw [min_eq_left (by linarith), max_eq_left h1]
      rw [hc]; refine ⟨by rw [abs_le]; constructor <;> linarith, le_rfl, by linarith, ?_⟩
      right; left; refine ⟨ht0, by linarith, by linarith, by linarith⟩
    rcases le_or_gt ((b : ℝ) - 1) t with h2 | h2
    · have hc : c = (b : ℝ) - 1 := by
        simp only [c]; rw [min_eq_right h2, max_eq_right (by linarith)]
      rw [hc]; refine ⟨by rw [abs_le]; constructor <;> linarith, by linarith, le_rfl, ?_⟩
      right; right; refine ⟨by linarith, htN, by linarith, by linarith⟩
    · have hc : c = t := by
        simp only [c]; rw [min_eq_left h2.le, max_eq_right h1.le]
      rw [hc]; exact ⟨by rw [abs_le]; constructor <;> linarith, h1.le, h2.le, Or.inl rfl⟩
  obtain ⟨huc, hc1, hc2, hcases⟩ := hcu
  -- (E2)
  have hE2 : ‖Φ t - Φ c‖ ≤ 2 * (e * √(n : ℝ)) := by
    rcases hcases with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rw [h, sub_self, norm_zero]; positivity
    · have a1 := fvu_lin_pt D (x := t) (k0 := 0) (k1 := r) (by exact_mod_cast h1) (by exact_mod_cast h2) 0
        (C := e * √(n : ℝ)) (fun i hi1 hi2 => by rw [sub_zero]; exact hL i hi1 hi2)
      have a2 := fvu_lin_pt D (x := c) (k0 := 0) (k1 := r) (by exact_mod_cast h3) (by exact_mod_cast h4) 0
        (C := e * √(n : ℝ)) (fun i hi1 hi2 => by rw [sub_zero]; exact hL i hi1 hi2)
      rw [sub_zero] at a1 a2
      calc ‖Φ t - Φ c‖ ≤ ‖Φ t‖ + ‖Φ c‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    · have k0e : (((2 * (n : ℤ) - r : ℤ)) : ℝ) = (N : ℝ) - r := by push_cast; rw [hNr]
      have k1e : (((2 * (n : ℤ) : ℤ)) : ℝ) = (N : ℝ) := by push_cast; rw [hNr]
      have a1 := fvu_lin_pt D (x := t) (k0 := 2 * (n : ℤ) - r) (k1 := 2 * n) (by rw [k0e]; exact h1)
        (by rw [k1e]; exact h2) 0 (C := e * √(n : ℝ))
        (fun i hi1 hi2 => by rw [sub_zero]; exact hR i hi1 hi2)
      have a2 := fvu_lin_pt D (x := c) (k0 := 2 * (n : ℤ) - r) (k1 := 2 * n) (by rw [k0e]; exact h3)
        (by rw [k1e]; exact h4) 0 (C := e * √(n : ℝ))
        (fun i hi1 hi2 => by rw [sub_zero]; exact hR i hi1 hi2)
      rw [sub_zero] at a1 a2
      calc ‖Φ t - Φ c‖ ≤ ‖Φ t‖ + ‖Φ c‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
  -- (E1)
  have hs1' : (0 : ℝ) ≤ ((b : ℝ) - 1 - c) / M ∧ ((b : ℝ) - 1 - c) / M ≤ 1 := by
    constructor
    · exact div_nonneg (by linarith) hMr.le
    · rw [div_le_one hMr]; linarith
  set s1 : Icc (0 : ℝ) 1 := ⟨((b : ℝ) - 1 - c) / M, hs1'⟩
  have hVs1 : sM • V s1 + D ((b : ℤ) - 1) = Φ c := by
    rw [fvu_V_apply hM hX s1]; congr 1; simp only [s1]; field_simp; ring
  have hE1 : ‖Φ c - (sM • V s + D ((b : ℤ) - 1))‖ ≤ sM * δ' := by
    rw [← hVs1, show sM • V s1 + D ((b : ℤ) - 1) - (sM • V s + D ((b : ℤ) - 1)) =
      sM • (V s1 - V s) by module, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left (hO s1 s ?_) (Real.sqrt_nonneg _)
    have : (s1 : ℝ) - s = (u - c) / M := by simp only [s1, u]; field_simp; ring
    rw [this, abs_div, abs_of_pos hMr]
    exact div_le_div_of_nonneg_right huc hMr.le
  -- (E3)
  have hE3 : ‖D ((b : ℤ) - 1)‖ ≤ e * √(n : ℝ) := hR _ (by omega) (by omega)
  -- (E4)
  have hk1 : sM / sN ≤ 1 := (div_le_one hsN).2 hsMN
  have hk2 : (M : ℝ) / N ≤ sM / sN := by
    rw [div_le_div_iff₀ (by linarith) hsN]
    have hsNN : sN * sN = N := Real.mul_self_sqrt (by positivity)
    have := mul_le_mul_of_nonneg_left hsMN (mul_nonneg (Real.sqrt_nonneg (M : ℝ)) hsN.le)
    nlinarith
  have hk3 : 1 - sM / sN ≤ r / (2 * n) := by
    rw [← hNr]
    have : 1 - (M : ℝ) / N ≤ r / N := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by linarith)]; linarith
    linarith
  -- decomposition
  have key : fvt_W n X s - V s = sN⁻¹ • (Φ t - Φ c) +
      sN⁻¹ • (Φ c - (sM • V s + D ((b : ℤ) - 1))) + sN⁻¹ • D ((b : ℤ) - 1) +
      (sN⁻¹ * sM - 1) • V s := by
    rw [hW]; module
  rw [key]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hS s)
  have hen := mul_le_mul_of_nonneg_left hsnN he
  have i1 : ‖sN⁻¹ • (Φ t - Φ c)‖ ≤ 2 * e := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsN.le), inv_mul_le_iff₀ hsN]
    linarith
  have i2 : ‖sN⁻¹ • (Φ c - (sM • V s + D ((b : ℤ) - 1)))‖ ≤ δ' := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsN.le), inv_mul_le_iff₀ hsN]
    have hδ0 : 0 ≤ δ' := by
      have := hO s s (by simp; positivity); simpa using this
    exact hE1.trans (mul_le_mul_of_nonneg_right hsMN hδ0)
  have i3 : ‖sN⁻¹ • D ((b : ℤ) - 1)‖ ≤ e := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsN.le), inv_mul_le_iff₀ hsN]
    linarith
  have i4 : ‖(sN⁻¹ * sM - 1) • V s‖ ≤ R * (r / (2 * n)) := by
    rw [norm_smul, Real.norm_eq_abs, show sN⁻¹ * sM = sM / sN by ring,
      abs_of_nonpos (by linarith), mul_comm]
    exact mul_le_mul (hS s) (by linarith) (by linarith) hR0
  calc _ ≤ ‖sN⁻¹ • (Φ t - Φ c)‖ + ‖sN⁻¹ • (Φ c - (sM • V s + D ((b : ℤ) - 1)))‖ +
        ‖sN⁻¹ • D ((b : ℤ) - 1)‖ + ‖(sN⁻¹ * sM - 1) • V s‖ :=
        by
          have h1 := norm_add_le (sN⁻¹ • (Φ t - Φ c) +
            sN⁻¹ • (Φ c - (sM • V s + D ((b : ℤ) - 1))) + sN⁻¹ • D ((b : ℤ) - 1))
            ((sN⁻¹ * sM - 1) • V s)
          have h2 := norm_add_le (sN⁻¹ • (Φ t - Φ c) +
            sN⁻¹ • (Φ c - (sM • V s + D ((b : ℤ) - 1)))) (sN⁻¹ • D ((b : ℤ) - 1))
          have h3 := norm_add_le (sN⁻¹ • (Φ t - Φ c))
            (sN⁻¹ • (Φ c - (sM • V s + D ((b : ℤ) - 1))))
          linarith
    _ ≤ 2 * e + δ' + e + R * (r / (2 * n)) := by gcongr
    _ = _ := by ring

lemma fvu_Q_le (p : unitInterval) (n : ℕ) (T : Set Seq) :
    fvt_Q p n T ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p T := by
  rw [fvt_Q, cond_apply (fve_ep_meas_empty n)]
  gcongr; exact inter_subset_right

/-- Mixture + block modulus: the modulus of `B_v` is controlled on `G_{n,q}`. -/
lemma fvu_G_osc (p : unitInterval) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {a ε₁ a' : ℝ}
    (ha' : 0 < a') {e δ' η : ℝ} {M₀ : ℕ}
    (hM₀ : ∀ M : ℕ, M₀ ≤ M → ∀ l : ℕ, fve_lOK ξ (a' / 2) M l →
      (mu p)[|fve_E ξ ε₁ M l] {X | ¬ fvu_OscLe (fvt_B M X) η δ'} ≤ ENNReal.ofReal e)
    {n : ℕ} (hn1 : 1 ≤ n) (hnM : M₀ ≤ n) :
    fvt_Q p n (fvu_G n ξ a ε₁ a' ∩ fvu_V n ξ a ⁻¹' {w | ¬ fvu_OscLe w η δ'}) ≤
      ENNReal.ofReal e := by
  set G := fvu_G n ξ a ε₁ a'
  set A : Set (fvx_E 1) := {w | ¬ fvu_OscLe w η δ'}
  have hA : MeasurableSet A := (fvu_oa_osc_closed η δ').measurableSet.compl
  rw [fvu_Q_G]
  have hb := fvu_mix_bound p hn1 ξ a ε₁ a' hA (ENNReal.ofReal e)
    (fun M l h1 h2 h4 h5 h6 => by
      rw [fvu_nu, Measure.map_apply (fvu_B_meas _) hA]
      refine hM₀ M ?_ l (fvu_lOK_of hξ0.le ha' h2 h4 h5)
      have := fvu_r_le hξ0 hξ1.le n
      omega)
  have hGE : mu p G ≤ mu p (GMS.FK2.EmptyEvent n) := measure_mono inter_subset_left
  calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p (G ∩ fvu_V n ξ a ⁻¹' A)
      ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * (ENNReal.ofReal e * mu p G) := by gcongr
    _ ≤ ENNReal.ofReal e := by
        rw [mul_comm (ENNReal.ofReal _), ← mul_assoc]
        by_cases hE : mu p (GMS.FK2.EmptyEvent n) = 0
        · have : mu p G = 0 := le_antisymm (hGE.trans hE.le) bot_le
          simp [this]
        calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p G * ENNReal.ofReal e
            ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p (GMS.FK2.EmptyEvent n) *
                ENNReal.ofReal e := by gcongr
          _ = _ := by rw [ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul]

/-- **Eq. `fv-path-coupling`** (l.4760), from the block modulus (result 37), the end errors
(eq. `fv-end-errors`, `fvt_end_errors`) and a polynomial lower bound on `P(E_n)`
(GSII Theorem 1.9, `GMS.FK2.thm_empty_prob`). -/
theorem fvu_coupling (p : unitInterval) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hEn : ∃ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (n : ℝ) ^ (-B) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal)
    (hB : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvu_BlockOsc p ξ ε₀ ε₁)
    (a ε₁ a' : ℝ) (hε₁ : 0 < ε₁) (ha' : 0 < a') : fvu_Coupling p ξ a ε₁ a' := by
  intro δ hδ
  obtain ⟨B, nE, hBn⟩ := hEn
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  set e := ε.toReal / 3 with he_def
  have he : 0 < e := div_pos (ENNReal.toReal_pos hε.ne' hεt) (by norm_num)
  have h3e : ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e = ε := by
    rw [← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add (by positivity) he.le,
      show e + e + e = ε.toReal by rw [he_def]; ring, ENNReal.ofReal_toReal hεt]
  obtain ⟨η, hη, M₀, hM₀⟩ := hB (a' / 2) ε₁ (by linarith) hε₁ e (δ / 4) he (by linarith)
  obtain ⟨η₁, hη₁, M₁, hM₁⟩ := hB (a' / 2) ε₁ (by linarith) hε₁ e 1 he one_pos
  set R : ℝ := (⌈1 / η₁⌉₊ : ℝ) with hRdef
  have hR0 : 0 ≤ R := by positivity
  set κ := min η (δ / (4 * (R + 1))) with hκdef
  have hκ : 0 < κ := lt_min hη (by positivity)
  obtain ⟨C, hC⟩ := fvt_end_errors p hξ1 (δ / 8) (by linarith) (B + 1)
  have t1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ξ - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ξ)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using this
  have t2 : Tendsto (fun n : ℕ => C * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [t1.eventually (ge_mem_nhds hκ), t2.eventually (ge_mem_nhds he),
    eventually_ge_atTop (max (max nE 1) (max M₀ M₁))] with n h1 h2 hn
  have hnE : nE ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hnM0 : M₀ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hnM1 : M₁ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  set r := fvu_r ξ n with hrdef
  have hrr : r = ⌊(n : ℝ) ^ ξ⌋₊ := hrdef
  have hrn : (r : ℝ) / n ≤ κ := by
    have hr : (r : ℝ) ≤ (n : ℝ) ^ ξ := Nat.floor_le (Real.rpow_nonneg hnr.le ξ)
    calc (r : ℝ) / n ≤ (n : ℝ) ^ ξ / n := div_le_div_of_nonneg_right hr hnr.le
      _ = (n : ℝ) ^ (ξ - 1) := (Real.rpow_sub_one hnr.ne' ξ).symm
      _ ≤ κ := h1
  set G := fvu_G n ξ a ε₁ a'
  set Nf : Set Seq := {X | ¬ ∀ k, Y X k ≠ .flex}
  set Sb : Set Seq := {X | ∃ j k : ℕ, j ≤ ⌊(n : ℝ) ^ ξ⌋₊ + 2 ∧ k ≤ ⌊(n : ℝ) ^ ξ⌋₊ + 2 ∧
      δ / 8 * √(n : ℝ) < ‖GMS.Dint X j‖ +
        ‖GMS.Dint X (2 * (n : ℤ) - k) - GMS.Dint X (2 * (n : ℤ))‖}
  set O1 := G ∩ fvu_V n ξ a ⁻¹' {w | ¬ fvu_OscLe w η (δ / 4)}
  set O2 := G ∩ fvu_V n ξ a ⁻¹' {w | ¬ fvu_OscLe w η₁ 1}
  have hsub : G ∩ {X | ∃ s, δ < ‖fvt_W n X s - fvu_V n ξ a X s‖} ⊆ Nf ∪ Sb ∪ O1 ∪ O2 := by
    rintro X ⟨hG, s, hs⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨hnf, hsb⟩, ho1⟩, ho2⟩ := hc
    have hX : ∀ k, Y X k ≠ .flex := by simpa [Nf] using hnf
    have hO1 : fvu_OscLe (fvu_V n ξ a X) η (δ / 4) := by
      by_contra h; exact ho1 ⟨hG, h⟩
    have hO2 : fvu_OscLe (fvu_V n ξ a X) η₁ 1 := by
      by_contra h; exact ho2 ⟨hG, h⟩
    obtain ⟨hMb, hb, hr2, -⟩ := fvu_G_spec hn1 hG
    obtain ⟨-, -, hlt, hMe⟩ := fvu_G_data hG
    have hM1 : 1 ≤ fvu_M n ξ a X := by omega
    have hrle := fvu_r_le hξ0 hξ1.le n
    have hD0 : GMS.Dint X 0 = 0 := fvt_e_Dint_zero X
    have hDN : GMS.Dint X (2 * (n : ℤ)) = 0 := by
      have h := fvt_e_seg hX 0 (2 * n)
      have hw : window X (0 + 1) (0 + ((2 * n : ℕ) : ℤ)) = Reduced.empty := by
        have := hG.1; simp only [GMS.FK2.EmptyEvent, mem_setOf_eq] at this
        rw [show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) + ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by
          push_cast; ring]
        exact_mod_cast this
      rw [hw, hD0, sub_zero] at h
      have h0 : ((Reduced.empty).length : ℝ) = 0 := by simp [Reduced.empty, Reduced.length]
      rw [h0] at h
      have : GMS.Dint X (0 + ((2 * n : ℕ) : ℤ)) = 0 := norm_le_zero_iff.1 h
      simpa using this
    have hsb' : ∀ j k : ℕ, j ≤ ⌊(n : ℝ) ^ ξ⌋₊ + 2 → k ≤ ⌊(n : ℝ) ^ ξ⌋₊ + 2 →
        ‖GMS.Dint X j‖ + ‖GMS.Dint X (2 * (n : ℤ) - k) - GMS.Dint X (2 * (n : ℤ))‖ ≤
          δ / 8 * √(n : ℝ) := by
      intro j k hj hk; by_contra h; exact hsb ⟨j, k, hj, hk, lt_of_not_ge h⟩
    have hL : ∀ i : ℤ, 0 ≤ i → i ≤ r → ‖GMS.Dint X i‖ ≤ δ / 8 * √(n : ℝ) := by
      intro i hi1 hi2
      have h := hsb' i.toNat 0 (by rw [← hrr]; omega) (by omega)
      rw [Int.toNat_of_nonneg hi1] at h
      simp only [Nat.cast_zero, sub_zero, sub_self, norm_zero, add_zero] at h
      exact h
    have hR : ∀ i : ℤ, 2 * (n : ℤ) - r ≤ i → i ≤ 2 * n →
        ‖GMS.Dint X i‖ ≤ δ / 8 * √(n : ℝ) := by
      intro i hi1 hi2
      have h := hsb' 0 (2 * (n : ℤ) - i).toNat (by omega) (by rw [← hrr]; omega)
      rw [Int.toNat_of_nonneg (by omega), show 2 * (n : ℤ) - (2 * n - i) = i by ring, hDN,
        sub_zero] at h
      simp only [Nat.cast_zero, hD0, norm_zero, zero_add] at h
      exact h
    have hMn : (n : ℝ) ≤ fvu_M n ξ a X := by
      have : n ≤ fvu_M n ξ a X := by omega
      exact_mod_cast this
    have hrM : (r : ℝ) / fvu_M n ξ a X ≤ η :=
      (div_le_div_of_nonneg_left (by positivity) hnr hMn).trans (hrn.trans (min_le_left _ _))
    have hO : fvu_OscLe (fvt_B (fvu_M n ξ a X) (shiftBy (fvu_b n ξ a X : ℤ) X))
        (r / fvu_M n ξ a X) (δ / 4) := fvu_oa_osc_mono hO1 hrM
    have hS : ∀ t, ‖fvt_B (fvu_M n ξ a X) (shiftBy (fvu_b n ξ a X : ℤ) X) t‖ ≤ R := by
      intro t
      have := fvu_oa_PP_bound (η := fun _ => η₁) (δ := fun _ => 1) (R := 0) hη₁
        ⟨by rw [fvu_V_zero]; simp, fun _ => hO2⟩ t
      simp only [zero_add, mul_one] at this
      exact this
    have hdet := fvu_cpl_det hX hn1 hM1 hMb hb hr2 (by positivity) hL hR hO hS s
    have hRr : R * (r / (2 * n)) ≤ δ / 4 := by
      have h2n : (r : ℝ) / (2 * n) ≤ r / n :=
        div_le_div_of_nonneg_left (by positivity) hnr (by linarith)
      have hk2 : κ ≤ δ / (4 * (R + 1)) := min_le_right _ _
      calc R * (r / (2 * n)) ≤ R * (δ / (4 * (R + 1))) :=
            mul_le_mul_of_nonneg_left (h2n.trans (hrn.trans hk2)) hR0
        _ ≤ δ / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have : ‖fvt_W n X s - fvu_V n ξ a X s‖ < δ := by
      have := hdet; simp only [fvu_V] at hs ⊢; linarith
    exact absurd hs (not_lt.2 this.le)
  have hQN : fvt_Q p n Nf = 0 := by
    have h0 : mu p Nf = 0 := by
      have := GMS.XA.ae_noflex p
      rw [ae_iff] at this; simpa [Nf] using this
    exact le_antisymm ((fvu_Q_le p n Nf).trans (by rw [h0, mul_zero])) bot_le
  have hQS : fvt_Q p n Sb ≤ ENNReal.ofReal e := by
    have hμE : ENNReal.ofReal ((n : ℝ) ^ (-B)) ≤ mu p (GMS.FK2.EmptyEvent n) :=
      ENNReal.ofReal_le_of_le_toReal (hBn n hnE)
    have hinv : (mu p (GMS.FK2.EmptyEvent n))⁻¹ ≤ ENNReal.ofReal ((n : ℝ) ^ B) := by
      calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ ≤ (ENNReal.ofReal ((n : ℝ) ^ (-B)))⁻¹ :=
            ENNReal.inv_le_inv.2 hμE
        _ = ENNReal.ofReal (((n : ℝ) ^ (-B))⁻¹) :=
            (ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hnr _)).symm
        _ = _ := by rw [Real.rpow_neg hnr.le, inv_inv]
    have hμS : mu p Sb ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(B + 1))) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (hC n hn1))
    calc fvt_Q p n Sb ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p Sb := fvu_Q_le p n Sb
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ B) * ENNReal.ofReal (C * (n : ℝ) ^ (-(B + 1))) :=
          mul_le_mul' hinv hμS
      _ = ENNReal.ofReal ((n : ℝ) ^ B * (C * (n : ℝ) ^ (-(B + 1)))) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hnr.le _)).symm
      _ = ENNReal.ofReal (C * (n : ℝ)⁻¹) := by
          congr 1
          rw [mul_left_comm, ← Real.rpow_add hnr, show B + -(B + 1) = -1 by ring,
            Real.rpow_neg_one]
      _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal h2
  have hQ1 := fvu_G_osc p hξ0 hξ1 (a := a) ha' hM₀ hn1 hnM0
  have hQ2 := fvu_G_osc p hξ0 hξ1 (a := a) ha' hM₁ hn1 hnM1
  calc _ ≤ fvt_Q p n (Nf ∪ Sb ∪ O1 ∪ O2) := measure_mono hsub
    _ ≤ fvt_Q p n Nf + fvt_Q p n Sb + fvt_Q p n O1 + fvt_Q p n O2 := by
        have u1 := measure_union_le (μ := fvt_Q p n) (Nf ∪ Sb ∪ O1) O2
        have u2 := measure_union_le (μ := fvt_Q p n) (Nf ∪ Sb) O1
        have u3 := measure_union_le (μ := fvt_Q p n) Nf Sb
        exact le_trans u1 (by gcongr; exact le_trans u2 (by gcongr))
    _ ≤ 0 + ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e := by
        rw [hQN]; gcongr
    _ = ε := by rw [zero_add, h3e]

end FV
