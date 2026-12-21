import FV.Open52B6

/-!
# FV §14–15 (`fvqb_CAT`), part 7: the coupling approximation and the walk of `x · X'`

* `fvqb_walk_approx`: in Sheffield's coupling (`Zⁿ → Z` locally uniformly, no `F` in `Y`),
  `n^{-1/2}(-D(i)) ≈ Z(-i/n)` uniformly in `i ≤ n` (general `n`, unlike `unifApprox_RW`).
* `fvqb_D_cat`: `D_{|x|+i}(x · X') = D_{|x|}(x · X') + D_i(X')`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_crd_neg_D {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger)
    (i : ℕ) :
    crd b ((Real.sqrt n)⁻¹ • (-fvb_D X i)) =
      crd b (PS.Zfull n X (((-1 - (i : ℤ) : ℤ) : ℝ) / n)) - (dB X b (-1) : ℝ) / Real.sqrt n := by
  rw [PS.Zfull_grid hn hX b]
  cases b <;> simp [crd, fvb_D, RW, div_eq_inv_mul] <;> ring

lemma fvqb_norm_lt_of_crd {v : ℝ × ℝ} {ε : ℝ} (h : ∀ b, |crd b v| < ε) : ‖v‖ < ε := by
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨h .H, h .C⟩

lemma fvqb_abs_crd_le (b : Burger) (v : ℝ × ℝ) : |crd b v| ≤ ‖v‖ := by
  rw [Prod.norm_def]
  cases b
  · exact (le_of_eq (Real.norm_eq_abs _).symm).trans (le_max_right _ _)
  · exact (le_of_eq (Real.norm_eq_abs _).symm).trans (le_max_left _ _)

lemma fvqb_crd_sub (b : Burger) (v w : ℝ × ℝ) : crd b (v - w) = crd b v - crd b w := by
  cases b <;> rfl

lemma fvqb_crd_add (b : Burger) (v w : ℝ × ℝ) : crd b (v + w) = crd b v + crd b w := by
  cases b <;> rfl

theorem fvqb_walk_approx {Xs : ℕ → Seq} (hX : ∀ n k, Y (Xs n) k ≠ .flex) {Zc : ℝ → ℝ × ℝ}
    (hZ : Continuous Zc) (hconv : TendstoLocallyUniformly (fun n => PS.Zfull n (Xs n)) Zc atTop) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i ≤ n →
      ‖(Real.sqrt n)⁻¹ • (-fvb_D (Xs n) i) - Zc (-(i : ℝ) / n)‖ < ε := by
  intro ε hε
  set K : Set ℝ := Icc (-3) 1
  have hK : IsCompact K := isCompact_Icc
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hU
  have hU' := hU (ε / 3) (by linarith)
  have hUC := hK.uniformContinuousOn_of_continuous hZ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδ, hδZ⟩ := hUC (ε / 3) (by linarith)
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < min δ 1 ∧ 1 / Real.sqrt n < ε / 3 := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
      exact this.congr fun n => by simp [Function.comp]
    exact (h1.eventually (gt_mem_nhds (lt_min hδ one_pos))).and
      (h2.eventually (gt_mem_nhds (by linarith)))
  filter_upwards [hU', hsmall, eventually_ge_atTop 1] with n hnU hns hn1 i hi
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  apply fvqb_norm_lt_of_crd
  intro b
  rw [fvqb_crd_sub, fvqb_crd_neg_D hn1 (hX n) b]
  set s := -(i : ℝ) / n
  set s' : ℝ := (((-1 - (i : ℤ) : ℤ) : ℝ)) / n
  have hs'eq : s' = s - 1 / n := by simp only [s, s']; push_cast; field_simp; ring
  have hin : (i : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hi
  have hi0 : 0 ≤ (i : ℝ) / n := by positivity
  have hs0 : s ≤ 0 := by simp only [s, neg_div]; linarith
  have hs1 : -1 ≤ s := by simp only [s, neg_div]; linarith
  have h1n : 1 / (n : ℝ) ≤ 1 := hns.1.le.trans (min_le_right _ _)
  have hmemK : s ∈ K := ⟨by linarith, by linarith⟩
  have h1n0 : 0 < 1 / (n : ℝ) := by positivity
  have hmemK' : s' ∈ K := ⟨by rw [hs'eq]; linarith, by rw [hs'eq]; linarith⟩
  have e1 : |(dB (Xs n) b (-1) : ℝ) / Real.sqrt n| < ε / 3 := by
    rw [abs_div, abs_of_pos hsq]
    have : |(dB (Xs n) b (-1) : ℝ)| ≤ 1 := by exact_mod_cast abs_dB_neg_one _ b
    calc |(dB (Xs n) b (-1) : ℝ)| / Real.sqrt n ≤ 1 / Real.sqrt n := by gcongr
      _ < ε / 3 := hns.2
  have e2 : |crd b (Zc s') - crd b (PS.Zfull n (Xs n) s')| < ε / 3 :=
    lt_of_le_of_lt (abs_crd_sub b _ _) (hnU s' hmemK')
  have e3 : |crd b (Zc s) - crd b (Zc s')| < ε / 3 := by
    refine lt_of_le_of_lt (abs_crd_sub b _ _) (hδZ _ hmemK _ hmemK' ?_)
    rw [Real.dist_eq, hs'eq]
    have : 0 < 1 / (n : ℝ) := by positivity
    rw [show s - (s - 1 / n) = 1 / n by ring, abs_of_pos this]
    exact hns.1.trans_le (min_le_left _ _)
  calc |crd b (PS.Zfull n (Xs n) s') - (dB (Xs n) b (-1) : ℝ) / Real.sqrt n - crd b (Zc s)|
      = |-((dB (Xs n) b (-1) : ℝ) / Real.sqrt n) +
          -(crd b (Zc s') - crd b (PS.Zfull n (Xs n) s')) +
          -(crd b (Zc s) - crd b (Zc s'))| := by ring_nf
    _ ≤ |(dB (Xs n) b (-1) : ℝ) / Real.sqrt n| +
          |crd b (Zc s') - crd b (PS.Zfull n (Xs n) s')| +
          |crd b (Zc s) - crd b (Zc s')| := by
        refine (abs_add_three _ _ _).trans (le_of_eq ?_); simp only [abs_neg]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ## The walk of `x · X'` -/

lemma fvqb_Y_cat (x : List Sym) (X' : Seq) {i : ℤ} (hi : i ≤ -1) :
    Y (fvqb_cat x X') (i - x.length) = Y X' i := by
  have h1 := Sheffield.Proved.VC.Y_shiftBy (-(x.length : ℤ)) (fvqb_cat x X') i
  rw [show i + -(x.length : ℤ) = i - x.length by ring] at h1
  rw [← h1]
  exact Sheffield.Proved.VC.Y_congr_le (fun i' hi' => fvqb_shift_cat x X' hi') hi

lemma fvqb_RW_cat (x : List Sym) (X' : Seq) (b : Burger) (i : ℕ) :
    RW (fvqb_cat x X') b (x.length + i) = RW (fvqb_cat x X') b x.length + RW X' b i := by
  induction i with
  | zero => simp [RW]
  | succ i ih =>
    rw [show x.length + (i + 1) = (x.length + i) + 1 by ring, fvqb_RW_succ, ih, fvqb_RW_succ X' b i]
    have := fvqb_Y_cat x X' (i := -((i + 1 : ℕ) : ℤ)) (by omega)
    rw [show -((i + 1 : ℕ) : ℤ) - (x.length : ℤ) = -((x.length + i + 1 : ℕ) : ℤ) by push_cast; ring]
      at this
    rw [this]; ring

lemma fvqb_D_cat (x : List Sym) (X' : Seq) (i : ℕ) :
    fvb_D (fvqb_cat x X') (x.length + i) = fvb_D (fvqb_cat x X') x.length + fvb_D X' i := by
  simp only [fvb_D, fvqb_RW_cat]; push_cast; rfl

end FV
