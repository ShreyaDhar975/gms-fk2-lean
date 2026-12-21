import FV.Open52B13

/-!
# FV §14–15 (`fvqb_CAT`), part 14: the hypotheses `fvqb_DH` in Sheffield's coupling

`fvqb_DH_of_coupling`: if `Zⁿ(Xₙ) → Z` locally uniformly (no `F` in the `Xₙ`), then along any
sequence `N n → ∞` of lengths, the concatenations `x_n · X_{N n}` (prefixes in `G_pre` using at
most half of the flexible budget, fresh words using at most the other half) satisfy `fvqb_DH`
with limit path `f = z + Ẑ(· - (1-t))`, `Ẑ = fvo_rev 0 Z` (so `Ẑ(s) = Z(-s)` for `s ≥ 0`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_cat_agree {N : ℕ} (x : List Sym) {X' X'' : Seq}
    (h : ∀ i ∈ fvqb_TN N, X' i = X'' i) :
    ∀ i ∈ fvqb_TN N, fvqb_cat x X' i = fvqb_cat x X'' i := by
  intro i hi
  have hi' := Finset.mem_Icc.1 hi
  unfold fvqb_cat
  split_ifs with hc
  · rfl
  · exact h _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

lemma fvqb_T_cyl {x : List Sym} {X : Seq} (hX : X ∈ fvf_cyl x.length x) :
    fvqb_T X x.length = ((fvq_h x : ℝ), (fvq_c x : ℝ)) := by
  simp only [fvqb_T, fvf_H, fvf_C, fvf_W_cyl hX, fvq_h, fvq_c]

set_option maxHeartbeats 2000000 in
theorem fvqb_DH_of_coupling {t b α ν : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) (hν : ν < 1 / 2)
    {Xs : ℕ → Seq} (hXs : ∀ n k, Y (Xs n) k ≠ .flex) {Zc : PathL}
    (hconv : TendstoLocallyUniformly (fun n => PS.Zfull n (Xs n)) Zc atTop)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {x : ℕ → List Sym} {z : ℝ × ℝ}
    (hx : ∀ n, (x n).length = fvq_j0 (N n) t)
    (hGpre : ∀ n, fvqb_cat (x n) (Xs (N n)) ∈ fvq_Gpre (N n) t b α ν)
    (hFpre : ∀ n, ∀ j ≤ fvq_j0 (N n) t,
      (fvf_F (fvqb_cat (x n) (Xs (N n))) j : ℝ) ≤ (N n : ℝ) ^ ν / 2)
    (hgood : ∀ n, ∀ i ≤ N n, (fvf_F (Xs (N n)) i : ℝ) ≤ (N n : ℝ) ^ ν / 2)
    (hnf : ∀ n k, Y (fvqb_cat (x n) (Xs (N n))) k ≠ .flex)
    (hz : Tendsto (fun n => ((fvq_h (x n) : ℝ) / Real.sqrt (N n),
      (fvq_c (x n) : ℝ) / Real.sqrt (N n))) atTop (𝓝 z)) :
    fvqb_DH t ν (fvq_X z (1 - t) (fvo_rev 0 Zc)) N (fun n => fvqb_cat (x n) (Xs (N n))) := by
  have hwalk := fvqb_walk_approx hXs Zc.continuous hconv
  have hwalkN : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : ℕ, i ≤ N n →
      ‖(Real.sqrt (N n))⁻¹ • (-fvb_D (Xs (N n)) i) - Zc (-(i : ℝ) / N n)‖ < ε :=
    fun ε hε => hN.eventually (hwalk ε hε)
  -- `Z(0) = 0`
  have hZ0 : Zc 0 = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn⟩ := (hwalkN ε hε).exists
    have := hn 0 (Nat.zero_le _)
    simp only [fvb_D_zero, neg_zero, smul_zero, Nat.cast_zero, neg_zero, zero_div, zero_sub,
      norm_neg] at this
    linarith
  set f := fvq_X z (1 - t) (fvo_rev 0 Zc) with hfdef
  have hfval : ∀ r, f r = z + Zc (-max (r - (1 - t)) 0) := by
    intro r
    simp only [hfdef, fvq_X, ContinuousMap.coe_mk, fvo_rev_apply, hZ0, sub_zero, zero_sub]
  refine ⟨hN, hnf, ?_, ?_, fun n => (hGpre n).1, ?_⟩
  · -- uniform approximation
    intro δ hδ
    obtain ⟨η, hη, hU⟩ := fvqb_unif Zc (δ / 4) (by linarith)
    have hsmall := (fvqb_nu_small hν).comp hN
    have h1N : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hN
    filter_upwards [hwalkN (δ / 4) (by linarith), hsmall.eventually (ge_mem_nhds
      (by linarith : (0 : ℝ) < δ / 4)), h1N.eventually (ge_mem_nhds hη),
      Metric.tendsto_nhds.1 hz (δ / 4) (by linarith), hN.eventually (eventually_ge_atTop 1)]
      with n hw hs h1 hzn hN1 j hj0 hjN
    have hM0 : (0 : ℝ) < N n := by exact_mod_cast hN1
    have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hM0
    obtain ⟨i, rfl⟩ : ∃ i, j = fvq_j0 (N n) t + i := ⟨j - fvq_j0 (N n) t, by omega⟩
    have hiN : i ≤ N n := by omega
    set Xc := fvqb_cat (x n) (Xs (N n))
    have hlen := hx n
    -- decomposition of the walk
    have hDc : fvb_D Xc (fvq_j0 (N n) t + i) = fvb_D Xc (fvq_j0 (N n) t) + fvb_D (Xs (N n)) i := by
      rw [← hlen]; exact fvqb_D_cat _ _ i
    -- the prefix part
    have hmem : Xc ∈ fvf_cyl (x n).length (x n) := fvqb_cat_mem _ _
    have hT0 : fvqb_T Xc (fvq_j0 (N n) t) = ((fvq_h (x n) : ℝ), (fvq_c (x n) : ℝ)) := by
      rw [← hlen]; exact fvqb_T_cyl hmem
    have hDT := fvqb_DT_norm (hnf n) (fvq_j0 (N n) t) (fvqb_burgers_nil (hGpre n).1)
    rw [hT0] at hDT
    have hF0 := hFpre n _ le_rfl
    have hpre : ‖(Real.sqrt (N n))⁻¹ • (-fvb_D Xc (fvq_j0 (N n) t)) - z‖ ≤ δ / 2 := by
      have e : (Real.sqrt (N n))⁻¹ • (-fvb_D Xc (fvq_j0 (N n) t)) - z =
          -((Real.sqrt (N n))⁻¹ • (fvb_D Xc (fvq_j0 (N n) t) +
            ((fvq_h (x n) : ℝ), (fvq_c (x n) : ℝ)))) +
          (((fvq_h (x n) : ℝ) / Real.sqrt (N n), (fvq_c (x n) : ℝ) / Real.sqrt (N n)) - z) := by
        rw [smul_add]
        ext <;> simp [div_eq_inv_mul] <;> ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsq)]
      have a1 : (Real.sqrt (N n))⁻¹ * ‖fvb_D Xc (fvq_j0 (N n) t) +
          ((fvq_h (x n) : ℝ), (fvq_c (x n) : ℝ))‖ ≤ (N n : ℝ) ^ ν / Real.sqrt (N n) := by
        rw [div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left (hDT.trans (hF0.trans ?_)) (inv_pos.2 hsq).le
        have : (0 : ℝ) ≤ (N n : ℝ) ^ ν := by positivity
        linarith
      have a2 := hzn
      rw [dist_eq_norm] at a2
      simp only [Function.comp] at hs
      linarith
    -- the fresh part and the limit path
    have hfresh := hw i hiN
    have hj : ((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t) ≤ (i : ℝ) / N n := by
      have : (fvq_j0 (N n) t : ℝ) ≤ (1 - t) * N n := Nat.floor_le (by nlinarith)
      push_cast; rw [add_div]
      have : (fvq_j0 (N n) t : ℝ) / N n ≤ 1 - t := by rw [div_le_iff₀ hM0]; linarith
      linarith
    have hj' : (i : ℝ) / N n - 1 / N n ≤ ((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t) := by
      have : (1 - t) * N n < (fvq_j0 (N n) t : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast; rw [add_div]
      have : 1 - t - 1 / N n < (fvq_j0 (N n) t : ℝ) / N n := by
        rw [lt_div_iff₀ hM0, sub_mul, one_div, inv_mul_cancel₀ hM0.ne']; linarith
      linarith
    have hi01 : (i : ℝ) / N n ≤ 1 := by rw [div_le_one hM0]; exact_mod_cast hiN
    have hi0 : 0 ≤ (i : ℝ) / N n := by positivity
    have hZd : ‖Zc (-(i : ℝ) / N n) -
        Zc (-max (((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t)) 0)‖ ≤ δ / 4 := by
      refine hU _ ⟨by rw [neg_div]; linarith, by rw [neg_div]; linarith⟩ _
        ⟨by linarith [max_le (hj.trans hi01) (zero_le_one' ℝ)], by
          linarith [le_max_right (((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t)) 0]⟩ ?_
      rw [neg_div, abs_le]
      constructor
      · rcases le_total (((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t)) 0 with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      · rcases le_total (((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t)) 0 with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
    rw [hfval, hDc]
    have e : (Real.sqrt (N n))⁻¹ • -(fvb_D Xc (fvq_j0 (N n) t) + fvb_D (Xs (N n)) i) -
        (z + Zc (-max (((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t)) 0)) =
        ((Real.sqrt (N n))⁻¹ • (-fvb_D Xc (fvq_j0 (N n) t)) - z) +
        ((Real.sqrt (N n))⁻¹ • (-fvb_D (Xs (N n)) i) - Zc (-(i : ℝ) / N n)) +
        (Zc (-(i : ℝ) / N n) - Zc (-max (((fvq_j0 (N n) t + i : ℕ) : ℝ) / N n - (1 - t)) 0)) := by
      rw [neg_add, smul_add]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    linarith [hfresh.le]
  · -- the flexible budget
    intro n j hj
    set Xc := fvqb_cat (x n) (Xs (N n))
    have hpos : (0 : ℝ) ≤ (N n : ℝ) ^ ν := by positivity
    rcases le_or_gt j (fvq_j0 (N n) t) with hjj | hjj
    · linarith [hFpre n j hjj]
    · obtain ⟨i, rfl⟩ : ∃ i, j = (x n).length + i := ⟨j - (x n).length, by rw [hx n]; omega⟩
      have h1 := fvqb_cF_cat (x n) (Xs (N n)) i
      have h2 : cF (reduce (x n)) = fvf_F Xc (x n).length := by
        show cF (reduce (x n)) = cF (fvf_W (fvqb_cat (x n) (Xs (N n))) (x n).length)
        rw [fvf_W_cyl (fvqb_cat_mem (x n) (Xs (N n)))]
      have h3 := hFpre n (x n).length (by rw [hx n])
      have h4 := hgood n i (by omega)
      have : (fvf_F Xc ((x n).length + i) : ℝ) ≤ fvf_F (Xs (N n)) i + cF (reduce (x n)) := by
        exact_mod_cast h1
      rw [h2] at this
      linarith
  · -- `f` is frozen before `1 - t`
    intro r hr
    rw [hfval, hfval, max_eq_right (by linarith), sub_self, max_self]

end FV
