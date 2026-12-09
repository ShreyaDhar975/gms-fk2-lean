import FV.Transfer48OscA
import GMSConeTimes.AppNBPath
import GMSConeTimes.CLMarkov

/-!
# FV result 48: path modulus of the small-boundary block paths from result 37

`fvu_blockOsc_of_37`: Proposition `lc-conditioned-tightness` (result 37) implies the uniform
modulus control `fvu_BlockOsc` of the block paths `fvt_B M` under `ℰ_M^l`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.XA
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal

noncomputable section

namespace FV

lemma fvu_ob_B_meas (M : ℕ) : Measurable (fvt_B M) := by
  unfold fvt_B
  exact (ContinuousMap.continuous_precomp _).measurable.comp
    ((GMS.PS.measurable_ZnPath_T M 1).comp
      (measurable_pi_iff.2 fun n => measurable_pi_apply (n + -1)))

lemma fvu_ob_conv (u v w : ℝ × ℝ) {t C : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : ‖u - w‖ ≤ C)
    (hv : ‖v - w‖ ≤ C) : ‖((1 - t) • u + t • v) - w‖ ≤ C := by
  have e : ((1 - t) • u + t • v) - w = (1 - t) • (u - w) + t • (v - w) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
  nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 1 - t),
    mul_le_mul_of_nonneg_left hv h0]

lemma fvu_ob_pt (a : ℤ → ℝ × ℝ) (M : ℕ) {x : ℝ} (hx1 : -(M : ℝ) ≤ x) (hx2 : x ≤ 0)
    (w : ℝ × ℝ) {C : ℝ}
    (h : ∀ i : ℤ, -(M : ℤ) ≤ i → i ≤ 0 → |(i : ℝ) - x| ≤ 1 → ‖a i - w‖ ≤ C) :
    ‖linInterp a x - w‖ ≤ C := by
  unfold linInterp
  rcases eq_or_lt_of_le hx2 with rfl | hx
  · simpa using h 0 (by omega) le_rfl (by simp)
  · have h1 : -(M : ℤ) ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h2 : ⌊x⌋ < 0 := Int.floor_lt.2 (by push_cast; linarith)
    have f1 := Int.floor_le x
    have f2 := Int.lt_floor_add_one x
    refine fvu_ob_conv _ _ _ (Int.fract_nonneg x) (Int.fract_lt_one x).le
      (h _ h1 h2.le ?_) (h _ (by omega) (by omega) ?_)
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; push_cast; constructor <;> linarith

lemma fvu_ob_lin_osc (a : ℤ → ℝ × ℝ) (M : ℕ) (K C : ℝ)
    (h : ∀ i j : ℤ, -(M : ℤ) ≤ i → i ≤ 0 → -(M : ℤ) ≤ j → j ≤ 0 → |(i : ℝ) - j| ≤ K + 2 →
      ‖a i - a j‖ ≤ C)
    (x y : ℝ) (hx1 : -(M : ℝ) ≤ x) (hx2 : x ≤ 0) (hy1 : -(M : ℝ) ≤ y) (hy2 : y ≤ 0)
    (hxy : |x - y| ≤ K) : ‖linInterp a x - linInterp a y‖ ≤ C := by
  refine fvu_ob_pt a M hx1 hx2 _ fun i hi1 hi2 hi => ?_
  rw [norm_sub_rev]
  refine fvu_ob_pt a M hy1 hy2 _ fun j hj1 hj2 hj => ?_
  refine h j i hj1 hj2 hi1 hi2 ?_
  rw [abs_le] at hi hj hxy ⊢; constructor <;> linarith

lemma fvu_ob_B_apply {M : ℕ} (hM : 1 ≤ M) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (s : Icc (0 : ℝ) 1) :
    fvt_B M X s = (√(M : ℝ))⁻¹ • linInterp (GMS.Dint (shiftBy (-1) X)) ((M : ℝ) * (-(s : ℝ))) := by
  have hX' : ∀ k, Y (shiftBy (-1) X) k ≠ .flex := fun k => by
    rw [Sheffield.Proved.VC.Y_shiftBy]; exact hX _
  have e : ((fvt_lin 0 (-1) s : Icc (-1 : ℝ) 1) : ℝ) = -(s : ℝ) := by
    simp only [fvt_lin, ContinuousMap.coe_mk, coe_projIcc]
    have := s.2.1; have := s.2.2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [fvt_B, ContinuousMap.comp_apply, GMS.ZnPath_apply M hM _ hX' 1, e]

lemma fvu_ob_cB {ξ ε : ℝ} {M l : ℕ} {X : Seq} (hE : X ∈ fve_E ξ ε M l) {j : ℕ} (hj : j ≤ M)
    (b : Burger) : cB (window X (-(j : ℤ)) (-1)) b ≤ 1 := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [hE.2.1]; cases b <;> simp [fve_target, cB]
  · have hb : (window X (-(j : ℤ)) (-1)).burgers = [] := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [window, Sheffield.segment, reduce, Reduced.empty]
      · by_contra hne
        have h1 : Jtime X ≤ j := Nat.sInf_le ⟨hj0, hne⟩
        rw [hE.1] at h1
        omega
    simp [cB, hb]

lemma fvu_ob_one {ξ ε : ℝ} {M l : ℕ} {X : Seq} (hE : X ∈ fve_E ξ ε M l)
    (hX : ∀ k, Y X k ≠ .flex) {j : ℕ} (hj : j ≤ M) (b : Burger) :
    |(dB (shiftBy (-1) X) b (-(j : ℤ)) : ℝ) - cO (window X (-(j : ℤ)) (-1)) b| ≤
      cF (window X (-(j : ℤ)) (-1)) + 1 := by
  have hX' : ∀ k, Y (shiftBy (-1) X) k ≠ .flex := fun k => by
    rw [Sheffield.Proved.VC.Y_shiftBy]; exact hX _
  have h := GMS.AO.dB_seg_bounds hX' b (1 - (j : ℤ)) j
  rw [show 1 - (j : ℤ) + j - 1 = 0 by ring, show 1 - (j : ℤ) - 1 = -j by ring,
    GMS.XA.dB_zero, Sheffield.Proved.VC.window_shiftBy, show 1 - (j : ℤ) + -1 = -j by ring,
    show (0 : ℤ) + -1 = -1 by ring] at h
  have hb : (cB (window X (-(j : ℤ)) (-1)) b : ℝ) ≤ 1 := by exact_mod_cast fvu_ob_cB hE hj b
  have h0 : (0 : ℝ) ≤ cB (window X (-(j : ℤ)) (-1)) b := Nat.cast_nonneg _
  have hf : (0 : ℝ) ≤ cF (window X (-(j : ℤ)) (-1)) := Nat.cast_nonneg _
  push_cast at h
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

lemma fvu_ob_pair {ξ ε : ℝ} {M l : ℕ} {X : Seq} (hE : X ∈ fve_E ξ ε M l)
    (hX : ∀ k, Y X k ≠ .flex) {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) :
    ‖GMS.Dint (shiftBy (-1) X) (-(i : ℤ)) - GMS.Dint (shiftBy (-1) X) (-(j : ℤ))‖ ≤
      |(cO (window X (-(i : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j : ℤ)) (-1)) .H| +
      |(cO (window X (-(i : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j : ℤ)) (-1)) .C| +
      cF (window X (-(i : ℤ)) (-1)) + cF (window X (-(j : ℤ)) (-1)) + 2 := by
  have key : ∀ b : Burger,
      |(dB (shiftBy (-1) X) b (-(i : ℤ)) : ℝ) - dB (shiftBy (-1) X) b (-(j : ℤ))| ≤
      |(cO (window X (-(i : ℤ)) (-1)) b : ℝ) - cO (window X (-(j : ℤ)) (-1)) b| +
      cF (window X (-(i : ℤ)) (-1)) + cF (window X (-(j : ℤ)) (-1)) + 2 := by
    intro b
    have h1 := fvu_ob_one hE hX hi b
    have h2 := fvu_ob_one hE hX hj b
    rw [abs_le] at h1 h2 ⊢
    have a1 := neg_abs_le ((cO (window X (-(i : ℤ)) (-1)) b : ℝ) - cO (window X (-(j : ℤ)) (-1)) b)
    have a2 := le_abs_self ((cO (window X (-(i : ℤ)) (-1)) b : ℝ) - cO (window X (-(j : ℤ)) (-1)) b)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hH := key .H
  have hC := key .C
  have a1 := abs_nonneg ((cO (window X (-(i : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j : ℤ)) (-1)) .H)
  have a2 := abs_nonneg ((cO (window X (-(i : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j : ℤ)) (-1)) .C)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖(GMS.Dint (shiftBy (-1) X) (-(i : ℤ)) - GMS.Dint (shiftBy (-1) X) (-(j : ℤ))).1‖
          = |(dB (shiftBy (-1) X) .H (-(i : ℤ)) : ℝ) - dB (shiftBy (-1) X) .H (-(j : ℤ))| := rfl
      _ ≤ _ := by linarith
  · calc ‖(GMS.Dint (shiftBy (-1) X) (-(i : ℤ)) - GMS.Dint (shiftBy (-1) X) (-(j : ℤ))).2‖
          = |(dB (shiftBy (-1) X) .C (-(i : ℤ)) : ℝ) - dB (shiftBy (-1) X) .C (-(j : ℤ))| := rfl
      _ ≤ _ := by linarith

/-- Deterministic step: off the two bad events of result 37, the modulus bound holds. -/
lemma fvu_ob_det {ξ ε₁ : ℝ} {M l : ℕ} (hM : 1 ≤ M) {X : Seq} (hE : X ∈ fve_E ξ ε₁ M l)
    (hX : ∀ k, Y X k ≠ .flex) {η₀ η δ ε' : ℝ} (hηM : η * M + 2 ≤ η₀ * M)
    (hδ : 3 * ε' + 2 / √(M : ℝ) ≤ δ)
    (hA : ¬ ∃ i j : ℕ, i ≤ M ∧ j ≤ M ∧ ((i : ℝ) - j) ≤ η₀ * M ∧ ((j : ℝ) - i) ≤ η₀ * M ∧
      ε' * √(M : ℝ) < |(cO (window X (-(i : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j : ℤ)) (-1)) .H| +
        |(cO (window X (-(i : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j : ℤ)) (-1)) .C|)
    (hB : ¬ ∃ j : ℕ, j ≤ M ∧ ε' * √(M : ℝ) < (cF (window X (-(j : ℤ)) (-1)) : ℝ)) :
    fvu_OscLe (fvt_B M X) η δ := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : 0 < √(M : ℝ) := Real.sqrt_pos.2 hMr
  have hint : ∀ i j : ℤ, -(M : ℤ) ≤ i → i ≤ 0 → -(M : ℤ) ≤ j → j ≤ 0 →
      |(i : ℝ) - j| ≤ η * M + 2 →
      ‖GMS.Dint (shiftBy (-1) X) i - GMS.Dint (shiftBy (-1) X) j‖ ≤ 3 * ε' * √(M : ℝ) + 2 := by
    intro i j hi1 hi2 hj1 hj2 hij
    obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = -(i' : ℤ) := ⟨(-i).toNat, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = -(j' : ℤ) := ⟨(-j).toNat, by omega⟩
    have hi' : i' ≤ M := by omega
    have hj' : j' ≤ M := by omega
    push_cast at hij
    rw [abs_le] at hij
    have hd := fvu_ob_pair hE hX hi' hj'
    have ha : |(cO (window X (-(i' : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j' : ℤ)) (-1)) .H| +
        |(cO (window X (-(i' : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j' : ℤ)) (-1)) .C| ≤
        ε' * √(M : ℝ) :=
      not_lt.1 fun h => hA ⟨i', j', hi', hj', by linarith, by linarith, h⟩
    have hbi : (cF (window X (-(i' : ℤ)) (-1)) : ℝ) ≤ ε' * √(M : ℝ) :=
      not_lt.1 fun h => hB ⟨i', hi', h⟩
    have hbj : (cF (window X (-(j' : ℤ)) (-1)) : ℝ) ≤ ε' * √(M : ℝ) :=
      not_lt.1 fun h => hB ⟨j', hj', h⟩
    linarith
  intro s t hst
  rw [fvu_ob_B_apply hM hX s, fvu_ob_B_apply hM hX t, ← smul_sub, norm_smul, norm_inv,
    Real.norm_of_nonneg hs.le]
  have hs1 := s.2.1; have hs2 := s.2.2; have ht1 := t.2.1; have ht2 := t.2.2
  have hL := fvu_ob_lin_osc (GMS.Dint (shiftBy (-1) X)) M (η * M) _ hint
    ((M : ℝ) * -(s : ℝ)) ((M : ℝ) * -(t : ℝ)) (by nlinarith) (by nlinarith) (by nlinarith)
    (by nlinarith) (by
      rw [show (M : ℝ) * -(s : ℝ) - M * -(t : ℝ) = M * ((t : ℝ) - s) by ring, abs_mul,
        abs_of_pos hMr, abs_sub_comm, mul_comm η]
      exact mul_le_mul_of_nonneg_left hst hMr.le)
  calc (√(M : ℝ))⁻¹ * ‖_‖ ≤ (√(M : ℝ))⁻¹ * (3 * ε' * √(M : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hL (inv_nonneg.2 hs.le)
    _ = 3 * ε' + 2 / √(M : ℝ) := by field_simp
    _ ≤ δ := hδ

/-- Conditional-measure bookkeeping. -/
lemma fvu_ob_cond (p : unitInterval) {E Bad A B : Set Seq} (hbad : MeasurableSet Bad)
    (hsub : E ∩ Bad ⊆ (E ∩ A) ∪ (E ∩ B) ∪ {X | ¬ ∀ k, Y X k ≠ .flex}) {q : ℝ} (hq : 0 ≤ q)
    (hA : (mu p (E ∩ A)).toReal ≤ q * (mu p E).toReal)
    (hB : (mu p (E ∩ B)).toReal ≤ q * (mu p E).toReal) :
    (mu p)[|E] Bad ≤ ENNReal.ofReal (2 * q) := by
  have hnull : mu p {X | ¬ ∀ k, Y X k ≠ .flex} = 0 := by
    have := GMS.XA.ae_noflex p
    rwa [ae_iff] at this
  have conv : ∀ S, (mu p S).toReal ≤ q * (mu p E).toReal →
      mu p S ≤ ENNReal.ofReal q * mu p E := fun S h => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) S),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) E), ← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal h
  have hle : mu p (E ∩ Bad) ≤ ENNReal.ofReal q * mu p E + ENNReal.ofReal q * mu p E := by
    calc mu p (E ∩ Bad) ≤ mu p ((E ∩ A) ∪ (E ∩ B) ∪ {X | ¬ ∀ k, Y X k ≠ .flex}) :=
          measure_mono hsub
      _ ≤ mu p (E ∩ A) + mu p (E ∩ B) + mu p {X | ¬ ∀ k, Y X k ≠ .flex} :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ _ := by rw [hnull, add_zero]; exact add_le_add (conv _ hA) (conv _ hB)
  rw [cond_apply' hbad]
  rcases eq_or_ne (mu p E) 0 with h0 | h0
  · rw [measure_mono_null inter_subset_left h0, mul_zero]; exact bot_le
  · calc (mu p E)⁻¹ * mu p (E ∩ Bad)
        ≤ (mu p E)⁻¹ * (ENNReal.ofReal q * mu p E + ENNReal.ofReal q * mu p E) :=
          by gcongr
      _ = ENNReal.ofReal (2 * q) := by
        rw [← add_mul, mul_comm, mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), mul_one,
          ← ENNReal.ofReal_add hq hq, two_mul]

/-- **Result 37 ⇒ modulus control of the block paths.** -/
theorem fvu_blockOsc_of_37 {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (h37 : fve_Stmt37 p ξ ε₀ ε₁) :
    fvu_BlockOsc p ξ ε₀ ε₁ := by
  intro ε δ hε hδ
  obtain ⟨η₀, hη₀, n₀, hn⟩ := h37 (ε / 2) (half_pos hε) (δ / 4) (by positivity)
  refine ⟨η₀ / 2, half_pos hη₀, n₀ + 1 + ⌈4 / η₀⌉₊ + ⌈64 / δ ^ 2⌉₊, fun M hM l hl => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hMn : n₀ ≤ M := by omega
  have hM4 : 4 / η₀ ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 / η₀⌉₊ ≤ M))
  have hM64 : 64 / δ ^ 2 ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈64 / δ ^ 2⌉₊ ≤ M))
  have hηM : η₀ / 2 * M + 2 ≤ η₀ * M := by
    rw [div_le_iff₀ hη₀] at hM4; linarith
  have hsq : 8 / δ ≤ √(M : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (8 / δ) ^ 2 ≤ (M : ℝ) by
      rw [show (8 / δ) ^ 2 = 64 / δ ^ 2 by ring]; exact hM64)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hδ' : 3 * (δ / 4) + 2 / √(M : ℝ) ≤ δ := by
    have hs : 0 < √(M : ℝ) := lt_of_lt_of_le (by positivity) hsq
    have h8 := (div_le_iff₀ hδ).1 hsq
    have : 2 / √(M : ℝ) ≤ δ / 4 := by
      rw [div_le_iff₀ hs]; nlinarith
    linarith
  obtain ⟨hA, hB⟩ := hn M hMn l hl
  refine (fvu_ob_cond p (fvu_ob_B_meas M (fvu_oa_osc_closed _ _).measurableSet.compl) ?_
    (half_pos hε).le hA hB).trans (le_of_eq (by congr 1; ring))
  rintro X ⟨hE, hbad⟩
  by_contra hc
  rw [mem_union, mem_union, not_or, not_or] at hc
  exact hbad (fvu_ob_det hM1 hE (not_not.1 hc.2) hηM hδ' (fun h => hc.1.1 ⟨hE, h⟩)
    (fun h => hc.1.2 ⟨hE, h⟩))

end FV
