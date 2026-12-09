import FV.ExcExistFdd

/-!
# Space-time inversion of the `𝔥`-process: the recursive scaling identity
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- The killed kernel with the area weight (polar coordinates). -/
def fvy_KE (ω t : ℝ) (q q' : ℝ × ℝ) : ℝ≥0∞ := fvx_Q ω t q q' * fvx_wt q'

lemma fvy_KE_measurable (ω t : ℝ) : Measurable (Function.uncurry (fvy_KE ω t)) :=
  (fvx_Q_measurable ω measurable_const measurable_fst measurable_snd).mul
    (fvx_wt_measurable.comp measurable_snd)

/-- The inverted times `u_i = τ_i / (1 - τ_i/T)`. -/
def fvy_u (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) : Fin (j + 1) → ℝ := fun i => τ i / (1 - τ i / T)

/-- The rescaled test functions `q ↦ f_i(c_i r, θ)`. -/
def fvy_fs (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞) :
    Fin (j + 1) → ℝ × ℝ → ℝ≥0∞ := fun i q => f i ((1 - τ i / T) * q.1, q.2)

/-- The terminal factor `g_{T-b}`. -/
def fvy_Lg (ω T b : ℝ) (y : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (fva2e_g ω (T - b) y.1 y.2)

lemma fvy_Lg_measurable (ω T b : ℝ) : Measurable (fvy_Lg ω T b) := by
  unfold fvy_Lg fva2e_g fva_hpol; fun_prop

lemma fvy_fs_measurable (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) {f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (i : Fin (j + 1)) : Measurable (fvy_fs T τ f i) :=
  (hf i).comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)

/-- Radial change of variables `q = (c⁻¹ r, θ)`. -/
lemma fvy_cv (ω : ℝ) {c : ℝ} (hc : 0 < c) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂(fva2e_polar ω) =
      ∫⁻ q, ENNReal.ofReal c⁻¹ * F (c⁻¹ * q.1, q.2) ∂(fva2e_polar ω) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fvn_polar_scale ω c⁻¹ (inv_pos.2 hc) F hF,
    inv_inv, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

lemma fvy_c_pos {T t : ℝ} (hT : 0 < T) (ht : t < T) : 0 < 1 - t / T := by
  rw [sub_pos, div_lt_one hT]; exact ht

/-- **Recursive inversion identity.** -/
theorem fvy_scale {ω : ℝ} (hω1 : π / 2 < ω) (hω2 : ω < π) {T : ℝ} (hT : 0 < T) :
    ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ → 0 < τ 0 → ∀ b, τ (Fin.last j) = b → b < T →
      ∀ f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞, (∀ i, Measurable (f i)) → ∀ y ∈ fva2i_W ω,
        fvy_R ω (fvy_KY ω) 1 j (fvy_u T τ) (fvy_fs T τ f) ((1 - τ 0 / T)⁻¹ * y.1, y.2) *
            ENNReal.ofReal (fva2e_g ω (T - τ 0) y.1 y.2) =
          fvy_R ω (fvy_KE ω) (fvy_Lg ω T b) j τ f y := by
  intro j
  induction j with
  | zero =>
    intro τ _ _ b hb hbT f _ y hy
    have h0 : τ 0 < T := by rw [show (0 : Fin 1) = Fin.last 0 from rfl, hb]; exact hbT
    have hc0 : 0 < 1 - τ 0 / T := fvy_c_pos hT h0
    simp only [fvy_R_zero, fvy_fs, fvy_Lg, Pi.one_apply, mul_one,
      mul_inv_cancel_left₀ hc0.ne', Prod.mk.eta]
    rw [← hb]; rfl
  | succ j ih =>
    intro τ hτ hτ0 b hb hbT f hf y hy
    have hlast : τ (Fin.last (j + 1)) < T := hb ▸ hbT
    have h01 : τ 0 < Fin.tail τ 0 := hτ (Fin.succ_pos 0)
    have h1T : Fin.tail τ 0 < T := lt_of_le_of_lt (hτ.monotone (Fin.le_last _)) hlast
    have hc0 : 0 < 1 - τ 0 / T := fvy_c_pos hT (h01.trans h1T)
    have hc1 : 0 < 1 - Fin.tail τ 0 / T := fvy_c_pos hT h1T
    have ih' := ih (Fin.tail τ) (hτ.comp Fin.strictMono_succ) (hτ0.trans h01) b
      (by simp only [Fin.tail, Fin.succ_last]; exact hb) hbT (Fin.tail f) (fun i => hf _)
    rw [fvy_R_succ, fvy_R_succ]
    simp only [fvy_fs, mul_inv_cancel_left₀ hc0.ne', Prod.mk.eta]
    rw [mul_assoc]
    congr 1
    set x : ℝ × ℝ := ((1 - τ 0 / T)⁻¹ * y.1, y.2)
    set RY := fvy_R ω (fvy_KY ω) 1 j (Fin.tail (fvy_u T τ)) (Fin.tail (fvy_fs T τ f))
    have hRY : Measurable RY := fvy_R_measurable ω (fvy_KY_measurable ω) measurable_const _ _ _
      (fun i => fvy_fs_measurable T τ hf _)
    have hF : Measurable fun q' => fvy_KY ω (Fin.tail (fvy_u T τ) 0 - fvy_u T τ 0) x q' * RY q' :=
      ((fvy_KY_measurable ω _).comp (measurable_const.prodMk measurable_id)).mul hRY
    rw [fvy_cv ω hc1 hF, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [fva2e_polar_ae ω] with q hq
    have hih := ih' q hq
    have hq1 : 0 < q.1 := hq.1
    have hy1 : 0 < y.1 := hy.1
    have key : ENNReal.ofReal (1 - Fin.tail τ 0 / T)⁻¹ *
        fvy_KY ω (Fin.tail (fvy_u T τ) 0 - fvy_u T τ 0) x ((1 - Fin.tail τ 0 / T)⁻¹ * q.1, q.2) *
          ENNReal.ofReal (fva2e_g ω (T - τ 0) y.1 y.2) =
        fvy_KE ω (Fin.tail τ 0 - τ 0) y q *
          ENNReal.ofReal (fva2e_g ω (T - Fin.tail τ 0) q.1 q.2) := by
      have hg0 := fvx_g_nonneg ω hω1 hω2 (T - τ 0) (by linarith) y hy
      have hg1 := fvx_g_nonneg ω hω1 hω2 (T - Fin.tail τ 0) (by linarith) q hq
      unfold fvy_KY fvy_KE fvx_Q fvx_wt
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc1.le), ← ENNReal.ofReal_mul' hg0,
        mul_assoc (ENNReal.ofReal _),
        ← ENNReal.ofReal_mul hq1.le, ← ENNReal.ofReal_mul' (mul_nonneg hq1.le hg1)]
      congr 1
      exact fvy_step_real hω1 hω2 hτ0 h01 h1T hy1 hq1 hy.2 hq.2
    have hRYq : RY ((1 - Fin.tail τ 0 / T)⁻¹ * q.1, q.2) =
        fvy_R ω (fvy_KY ω) 1 j (fvy_u T (Fin.tail τ)) (fvy_fs T (Fin.tail τ) (Fin.tail f))
          ((1 - Fin.tail τ 0 / T)⁻¹ * q.1, q.2) := rfl
    rw [← hih, ← hRYq]
    calc ENNReal.ofReal (1 - Fin.tail τ 0 / T)⁻¹ *
          (fvy_KY ω (Fin.tail (fvy_u T τ) 0 - fvy_u T τ 0) x ((1 - Fin.tail τ 0 / T)⁻¹ * q.1, q.2) *
            RY ((1 - Fin.tail τ 0 / T)⁻¹ * q.1, q.2)) *
          ENNReal.ofReal (fva2e_g ω (T - τ 0) y.1 y.2)
        = (ENNReal.ofReal (1 - Fin.tail τ 0 / T)⁻¹ *
          fvy_KY ω (Fin.tail (fvy_u T τ) 0 - fvy_u T τ 0) x ((1 - Fin.tail τ 0 / T)⁻¹ * q.1, q.2) *
          ENNReal.ofReal (fva2e_g ω (T - τ 0) y.1 y.2)) *
            RY ((1 - Fin.tail τ 0 / T)⁻¹ * q.1, q.2) := by ring
      _ = _ := by rw [key]; ring

/-- **Entrance part of the inversion identity.** -/
theorem fvy_entr_scale {ω : ℝ} (hω1 : π / 2 < ω) (hω2 : ω < π) {T : ℝ} (hT : 0 < T) (j : ℕ)
    (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T)
    (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ q, ENNReal.ofReal (fvn_k ω (fvy_u T τ 0) q * q.1) *
        fvy_R ω (fvy_KY ω) 1 j (fvy_u T τ) (fvy_fs T τ f) q ∂(fva2e_polar ω) =
      ∫⁻ y, ENNReal.ofReal (T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) y.1 y.2 * y.1) *
        fvy_R ω (fvy_KE ω) (fvy_Lg ω T (τ (Fin.last j))) j τ f y ∂(fva2e_polar ω) := by
  have h0T : τ 0 < T := lt_of_le_of_lt (hτ.monotone (Fin.zero_le _)) hτT
  have hc0 : 0 < 1 - τ 0 / T := fvy_c_pos hT h0T
  have hRY : Measurable (fvy_R ω (fvy_KY ω) 1 j (fvy_u T τ) (fvy_fs T τ f)) :=
    fvy_R_measurable ω (fvy_KY_measurable ω) measurable_const _ _ _ (fvy_fs_measurable T τ hf)
  have hF : Measurable fun q => ENNReal.ofReal (fvn_k ω (fvy_u T τ 0) q * q.1) *
      fvy_R ω (fvy_KY ω) 1 j (fvy_u T τ) (fvy_fs T τ f) q :=
    (fvn_measurable_k ω _).ennreal_ofReal.mul hRY
  rw [fvy_cv ω hc0 hF]
  refine lintegral_congr_ae ?_
  filter_upwards [fva2e_polar_ae ω] with y hy
  have hy1 : 0 < y.1 := hy.1
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  rw [← fvy_scale hω1 hω2 hT j τ hτ hτ0 _ rfl hτT f hf y hy]
  have hg0 := fvx_g_nonneg ω hω1 hω2 (τ 0) hτ0 y hy
  have hg1 := fvx_g_nonneg ω hω1 hω2 (T - τ 0) (by linarith) y hy
  have hC : 0 ≤ T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) y.1 y.2 * y.1 := by
    have := Real.rpow_pos_of_pos hT (1 + fva_lam ω)
    positivity
  have key : ENNReal.ofReal (1 - τ 0 / T)⁻¹ *
      ENNReal.ofReal (fvn_k ω (fvy_u T τ 0) ((1 - τ 0 / T)⁻¹ * y.1, y.2) *
        ((1 - τ 0 / T)⁻¹ * y.1, y.2).1) =
      ENNReal.ofReal (T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) y.1 y.2 * y.1) *
        ENNReal.ofReal (fva2e_g ω (T - τ 0) y.1 y.2) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), ← ENNReal.ofReal_mul hC]
    congr 1
    exact fvy_entr_real hω1 hω2 hτ0 h0T hy1 hy.2
  rw [← mul_assoc, key]
  ring

end FV
