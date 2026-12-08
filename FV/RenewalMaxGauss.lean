import FV.RecordLLT

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma fvm_memLp {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (t : ℝ≥0) :
    MemLp (W t) 2 P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- Covariance of two finite linear combinations of values of a (pre-)Brownian motion. -/
lemma fvm_cov_lin {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {m n : ℕ}
    (c : Fin m → ℝ) (t : Fin m → ℝ≥0) (d : Fin n → ℝ) (t' : Fin n → ℝ≥0) :
    cov[fun ω => ∑ j, c j * W (t j) ω, fun ω => ∑ k, d k * W (t' k) ω; P] =
      ∑ j, ∑ k, c j * d k * ((min (t j) (t' k) : ℝ≥0) : ℝ) := by
  rw [covariance_fun_sum_fun_sum' (X := fun j ω => c j * W (t j) ω)
    (Y := fun k ω => d k * W (t' k) ω) (fun j _ => (fvm_memLp hW _).const_mul _)
    (fun k _ => (fvm_memLp hW _).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval]
  push_cast; ring


/-- Time reversal of a Brownian motion at time `s`: `W'(t) = W(s) − W(s − t)` for `t ≤ s` and
`W'(t) = W(t) − W(0)` for `t ≥ s`. -/
def fvm_rev (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ := W (max t s) ω - W (s - t) ω

lemma fvm_rev_nnreal (s t : ℝ≥0) : (max t s : ℝ≥0) = t + (s - t) := by
  rcases le_total t s with h | h
  · rw [max_eq_right h, add_tsub_cancel_of_le h]
  · rw [max_eq_left h, tsub_eq_zero_of_le h, add_zero]

lemma fvm_rev_isPre {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (s : ℝ≥0) :
    IsPreBrownianReal (fvm_rev W s) P := by
  classical
  have hG : IsGaussianProcess (fvm_rev W s) P :=
    hW.isGaussianProcess.of_isGaussianProcess fun t => ⟨{max t s, s - t},
      { toFun x := x ⟨max t s, by simp⟩ - x ⟨s - t, by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp; ring },
      fun ω => by simp [fvm_rev]⟩
  refine hG.isPreBrownianReal_of_covariance (fun t => ?_) (fun t t' htt' => ?_)
  · simp only [fvm_rev]
    rw [integral_sub (hW.integrable_eval _) (hW.integrable_eval _), hW.integral_eval,
      hW.integral_eval, sub_zero]
  · have e : ∀ u : ℝ≥0, fvm_rev W s u =
        fun ω => ∑ j : Fin 2, ![(1:ℝ), -1] j * W (![max u s, s - u] j) ω := by
      intro u; funext ω; simp [fvm_rev, Fin.sum_univ_two]; ring
    rw [e t, e t', fvm_cov_lin hW]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : min (max t s) (max t' s) = max t s := min_eq_left (max_le_max htt' le_rfl)
    have h2 : min (max t s) (s - t') = s - t' :=
      min_eq_right ((tsub_le_self).trans (le_max_right _ _))
    have h3 : min (s - t) (max t' s) = s - t :=
      min_eq_left ((tsub_le_self).trans (le_max_right _ _))
    have h4 : min (s - t) (s - t') = s - t' := min_eq_right (tsub_le_tsub_left htt' _)
    rw [h1, h2, h3, h4, fvm_rev_nnreal s t]
    push_cast; ring

lemma fvm_rev_isBrownian {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (s : ℝ≥0) :
    IsBrownianReal (fvm_rev W s) P where
  toIsPreBrownianReal := fvm_rev_isPre hW.toIsPreBrownianReal s
  cont := hW.cont.mono fun ω hω => by
    simp only [fvm_rev]
    exact (hω.comp (continuous_id.max continuous_const)).sub
      (hω.comp (continuous_const.sub continuous_id))

omit [IsProbabilityMeasure P] in
/-- Finite linear combinations of values of a Gaussian process form a Gaussian process. -/
lemma fvm_gauss_lin {W : ℝ≥0 → Ω → ℝ} (hW : IsGaussianProcess W P) {S : Type*} {n : ℕ}
    (c : S → Fin n → ℝ) (τ : S → Fin n → ℝ≥0) :
    IsGaussianProcess (fun i ω => ∑ j, c i j * W (τ i j) ω) P := by
  classical
  refine hW.of_isGaussianProcess fun i => ⟨Finset.univ.image (τ i),
    LinearMap.toContinuousLinearMap
      { toFun x := ∑ j, c i j * x ⟨τ i j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
        map_smul' r x := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }, fun ω => ?_⟩
  simp

/-- The tent function `h(u) = (2/s) min(u, s − u)`. -/
def fvm_tent (s u : ℝ) : ℝ := 2 / s * min u (s - u)

/-- The midpoint value `ξ = β(s/2) = W(s/2) − W(s)/2` of the Brownian bridge. -/
def fvm_xi (W : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ := W (s / 2).toNNReal ω - W s.toNNReal ω / 2

/-- The Brownian bridge with its midpoint component removed: `β(u) − h(u) ξ`. -/
def fvm_Y (W : ℝ≥0 → Ω → ℝ) (s : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  fvb_br W s ω t - fvm_tent s (fvb_cl s t) * fvm_xi W s ω

lemma fvm_coe_min_toNNReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((min a.toNNReal b.toNNReal : ℝ≥0) : ℝ) = min a b := by
  rw [NNReal.coe_min, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]

/-- **Gaussian splitting of the bridge**: `β − hξ` is independent of `ξ`. -/
lemma fvm_Y_indep_xi {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {s : ℝ} (hs : 0 < s) :
    IndepFun (fun ω t => fvm_Y W s t ω) (fvm_xi W s) P := by
  set cY : ℝ → Fin 3 → ℝ := fun t =>
    ![1, fvm_tent s (fvb_cl s t) / 2 - fvb_cl s t / s, -fvm_tent s (fvb_cl s t)]
  set τY : ℝ → Fin 3 → ℝ≥0 := fun t => ![(fvb_cl s t).toNNReal, s.toNNReal, (s / 2).toNNReal]
  set cX : Fin 3 → ℝ := ![1, -1 / 2, 0]
  set τX : Fin 3 → ℝ≥0 := ![(s / 2).toNNReal, s.toNNReal, s.toNNReal]
  have eY : ∀ t, fvm_Y W s t = fun ω => ∑ j, cY t j * W (τY t j) ω := by
    intro t; funext ω
    simp [cY, τY, fvm_Y, fvb_br, fvm_xi, Fin.sum_univ_three]; ring
  have eX : fvm_xi W s = fun ω => ∑ j, cX j * W (τX j) ω := by
    funext ω; simp [cX, τX, fvm_xi, Fin.sum_univ_three]; ring
  have hG : IsGaussianProcess (Sum.elim (fvm_Y W s) (fun _ : Unit => fvm_xi W s)) P := by
    have := fvm_gauss_lin hW.isGaussianProcess (S := ℝ ⊕ Unit)
      (Sum.elim cY fun _ => cX) (Sum.elim τY fun _ => τX)
    convert this using 1
    funext i; rcases i with t | u
    · simp [eY t]
    · simp [eX]
  have hind := hG.indepFun_of_covariance_eq_zero (X := fvm_Y W s) (Y := fun _ : Unit => fvm_xi W s)
    (fun t => by rw [eY t]; exact Finset.aemeasurable_fun_sum _ fun j _ =>
      (hW.aemeasurable _).const_mul _)
    (fun _ => by rw [eX]; exact Finset.aemeasurable_fun_sum _ fun j _ =>
      (hW.aemeasurable _).const_mul _)
    (fun t _ => by
      rw [eY t, eX, fvm_cov_lin hW]
      have ha := fvb_cl_mem hs.le t
      set a := fvb_cl s t
      simp only [Fin.sum_univ_three, cY, τY, cX, τX, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h2 : (0:ℝ) ≤ s / 2 := by positivity
      rw [fvm_coe_min_toNNReal ha.1 h2, fvm_coe_min_toNNReal ha.1 hs.le,
        fvm_coe_min_toNNReal hs.le h2, fvm_coe_min_toNNReal hs.le hs.le,
        fvm_coe_min_toNNReal h2 h2, fvm_coe_min_toNNReal h2 hs.le, min_self, min_self,
        min_eq_left ha.2, min_eq_right (by linarith : s / 2 ≤ s),
        min_eq_left (by linarith : s / 2 ≤ s)]
      unfold fvm_tent
      rcases le_total a (s / 2) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith : a ≤ s - a)]
        field_simp; ring
      · rw [min_eq_right h, min_eq_right (by linarith : s - a ≤ a)]
        field_simp; ring)
  have : (fvm_xi W s) = (fun f : Unit → ℝ => f ()) ∘ (fun ω (_ : Unit) => fvm_xi W s ω) := rfl
  rw [this]
  exact hind.comp measurable_id (measurable_pi_apply _)

end FV
