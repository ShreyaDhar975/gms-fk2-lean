import FV.Open52Defs
import FV.NearFullScale

/-!
# FV §15: Brownian scaling and time reversal of the killed bridge kernel (`fvq_StmtKDScale`)

The kernel `fvx_KD` is invariant under the combined time reversal `t ↦ (κ - t)/λ` and
space scaling `u ↦ u / √λ` (with endpoints swapped). Proof: change of variables
`z ↦ (i ↦ ((√λ)⁻¹ r_{rev i}, θ_{rev i}))` on the polar product measure, which multiplies the
measure by `(√λ)^{j+1}`; the density picks up the same factor.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace FV

/-- Kernel scaling: `q_{t/λ}(r/√λ, θ, r'/√λ, φ) = λ q_t(r, θ, r', φ)`. -/
lemma fvqa_qpol_scale (ω : ℝ) {lam : ℝ} (hl : 0 < lam) (t r θ r' φ : ℝ) :
    fva_qpol ω (t / lam) ((√lam)⁻¹ * r) θ ((√lam)⁻¹ * r') φ = lam * fva_qpol ω t r θ r' φ := by
  have hs : lam = (√lam) ^ 2 := (Real.sq_sqrt hl.le).symm
  have hs0 : √lam ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  generalize √lam = s at hs hs0 ⊢
  subst hs
  unfold fva_qpol
  have h1 : s⁻¹ * r * (s⁻¹ * r') / (t / s ^ 2) = r * r' / t := by
    rw [div_div_eq_mul_div]; congr 1; field_simp
  have h2 : -((s⁻¹ * r) ^ 2 + (s⁻¹ * r') ^ 2) / (2 * (t / s ^ 2)) =
      -(r ^ 2 + r' ^ 2) / (2 * t) := by
    rw [← mul_div_assoc, div_div_eq_mul_div]; congr 1; field_simp
  have h3 : 2 / (ω * (t / s ^ 2)) = s ^ 2 * (2 / (ω * t)) := by
    rw [mul_div_assoc', div_div_eq_mul_div]; ring
  rw [h1, h2, h3]; ring

lemma fvqa_polar_smul {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ) :
    polarCoord (c • v) = (c * (polarCoord v).1, (polarCoord v).2) := by
  simp only [polarCoord_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext
  · simp only
    rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  · simp only
    have : Complex.equivRealProd.symm (c • v) =
        (c : ℂ) * Complex.equivRealProd.symm v := by
      apply Complex.ext <;> simp
    rw [this, Complex.arg_real_mul _ hc]

lemma fvqa_polarSymm_smul (c : ℝ) (q : ℝ × ℝ) :
    polarCoord.symm (c * q.1, q.2) = c • polarCoord.symm q := by
  simp only [polarCoord_symm_apply, Prod.smul_mk, smul_eq_mul]
  ext <;> simp [mul_assoc]

/-- The change of variables: reverse the index and scale the radius by `s⁻¹`. -/
def fvqa_Phi (s : ℝ) (j : ℕ) (w : Fin (j + 1) → ℝ × ℝ) : Fin (j + 1) → ℝ × ℝ :=
  fun i => (s⁻¹ * (w (Fin.rev i)).1, (w (Fin.rev i)).2)

lemma fvqa_Phi_measurable (s : ℝ) (j : ℕ) : Measurable (fvqa_Phi s j) := by
  unfold fvqa_Phi
  refine Measurable.of_eval fun i => ?_
  have h := measurable_pi_apply (X := fun _ : Fin (j + 1) => ℝ × ℝ) (Fin.rev i)
  exact (measurable_const.mul (measurable_fst.comp h)).prodMk (measurable_snd.comp h)

/-- `fvqa_Phi` as a measurable equivalence (`s ≠ 0`). -/
def fvqa_PhiE {s : ℝ} (hs : s ≠ 0) (j : ℕ) :
    (Fin (j + 1) → ℝ × ℝ) ≃ᵐ (Fin (j + 1) → ℝ × ℝ) where
  toFun := fvqa_Phi s j
  invFun := fvqa_Phi s⁻¹ j
  left_inv w := by
    funext i; simp only [fvqa_Phi, Fin.rev_rev, inv_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  right_inv w := by
    funext i; simp only [fvqa_Phi, Fin.rev_rev, inv_inv]
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  measurable_toFun := fvqa_Phi_measurable s j
  measurable_invFun := fvqa_Phi_measurable s⁻¹ j

lemma fvqa_polar_preimage (ω : ℝ) {s : ℝ} (hs : 0 < s) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    fva2e_polar ω ((fun q : ℝ × ℝ => (s⁻¹ * q.1, q.2)) ⁻¹' A) =
      ENNReal.ofReal s * fva2e_polar ω A := by
  have hm : Measurable (fun q : ℝ × ℝ => (s⁻¹ * q.1, q.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have h := fvn_polar_scale ω s⁻¹ (inv_pos.2 hs) (A.indicator 1)
    (measurable_one.indicator hA)
  rw [inv_inv, lintegral_indicator_one hA] at h
  rw [← h, ← lintegral_indicator_one (hm hA)]
  rfl

lemma fvqa_pi_map (ω : ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (fvx_pi ω j).map (fvqa_Phi s j) = (ENNReal.ofReal s) ^ (j + 1) • fvx_pi ω j := by
  have h1 : Measure.pi (fun _ : Fin (j + 1) => s.toNNReal • fva2e_polar ω) =
      (fvx_pi ω j).map (fvqa_Phi s j) := by
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply (fvqa_Phi_measurable s j) (MeasurableSet.univ_pi hS)]
    have : fvqa_Phi s j ⁻¹' Set.pi univ S =
        Set.pi univ fun i => (fun q : ℝ × ℝ => (s⁻¹ * q.1, q.2)) ⁻¹' S (Fin.rev i) := by
      ext z
      simp only [fvqa_Phi, mem_preimage, Set.mem_pi, mem_univ, forall_const]
      exact ⟨fun h i => by simpa using h (Fin.rev i), fun h i => by simpa using h (Fin.rev i)⟩
    rw [this, Measure.pi_pi]
    simp only [fvqa_polar_preimage ω hs (hS _), smul_apply, ENNReal.smul_def,
      smul_eq_mul]
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)
  have h2 : Measure.pi (fun _ : Fin (j + 1) => s.toNNReal • fva2e_polar ω) =
      (ENNReal.ofReal s) ^ (j + 1) • fvx_pi ω j := by
    refine Measure.pi_eq fun S hS => ?_
    rw [smul_apply, Measure.pi_pi, smul_eq_mul]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← h1, h2]

/-- Interior factor under the change of variables. -/
lemma fvqa_mid (ω κ : ℝ) {lam : ℝ} (hl : 0 < lam) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (w : Fin (j + 1) → ℝ × ℝ) :
    fva2b_mid ω (fun i => (κ - τ (Fin.rev i)) / lam) (fvqa_Phi (√lam) j w) =
      lam ^ j * fva2b_mid ω τ w := by
  unfold fva2b_mid
  rw [show lam ^ j = ∏ _k : Fin j, lam by simp, ← Finset.prod_mul_distrib]
  refine (Fintype.prod_equiv Fin.revPerm _ _ (fun k => ?_)).symm
  simp only [fvqa_Phi, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
  rw [show (κ - τ k.castSucc) / lam - (κ - τ k.succ) / lam = (τ k.succ - τ k.castSucc) / lam by
    ring, fvqa_qpol_scale ω hl, fva2b_qpol_symm]

/-- The main computation, for any homogeneous homeomorphism `e`. -/
theorem fvqa_KD_scale_gen (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (he : ∀ (c : ℝ) (x : ℝ × ℝ), e (c • x) = c • e x)
    (ω : ℝ) (j : ℕ) (τ : Fin (j + 1) → ℝ) (a c κ lam : ℝ) (hl : 0 < lam)
    (F : (Fin (j + 1) → ℝ × ℝ) → ℝ) (x y : ℝ × ℝ) :
    fvx_KD e ω τ a c F x y =
      fvx_KD e ω (fun i => (κ - τ (Fin.rev i)) / lam) ((κ - c) / lam) ((κ - a) / lam)
        (fun u => F fun i => Real.sqrt lam • u (Fin.rev i))
        ((Real.sqrt lam)⁻¹ • y) ((Real.sqrt lam)⁻¹ • x) := by
  set s := √lam with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hl
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hl.le
  have hes : ∀ (c : ℝ) (v : ℝ × ℝ), e.symm (c • v) = c • e.symm v := by
    intro c v; apply e.injective; rw [he, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  unfold fvx_KD fvx_Kc
  set H : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun z =>
    (fun u => F fun i => s • u (Fin.rev i)) (fun i => e.symm (polarCoord.symm (z i))) *
      fvx_brj ω (fun i => (κ - τ (Fin.rev i)) / lam)
        ((polarCoord (e (s⁻¹ • y)), polarCoord (e (s⁻¹ • x))), ((κ - c) / lam, (κ - a) / lam)) z
    with hH
  set L : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun z =>
    (fun i => e.symm (polarCoord.symm (z i))) |> fun u => F u *
      fvx_brj ω τ ((polarCoord (e x), polarCoord (e y)), (a, c)) z with hL
  change ∫ z, L z ∂(fvx_pi ω j) = ∫ z, H z ∂(fvx_pi ω j)
  have hpt : ∀ w, H (fvqa_Phi s j w) = s ^ (j + 1) * L w := by
    intro w
    simp only [hH, hL, fvx_brj]
    rw [he, he, fvqa_polar_smul (inv_pos.2 hs), fvqa_polar_smul (inv_pos.2 hs)]
    have hF : (fun i => s • e.symm (polarCoord.symm (fvqa_Phi s j w (Fin.rev i)))) =
        fun i => e.symm (polarCoord.symm (w i)) := by
      funext i
      simp only [fvqa_Phi, Fin.rev_rev]
      rw [fvqa_polarSymm_smul, hes, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [hF, fvqa_mid ω κ hl τ w]
    simp only [fvqa_Phi, Fin.rev_zero, Fin.rev_last]
    rw [show (κ - τ (Fin.last j)) / lam - (κ - c) / lam = (c - τ (Fin.last j)) / lam by ring,
      show (κ - a) / lam - (κ - τ 0) / lam = (τ 0 - a) / lam by ring,
      show (κ - a) / lam - (κ - c) / lam = (c - a) / lam by ring,
      fvqa_qpol_scale ω hl, fvqa_qpol_scale ω hl, fvqa_qpol_scale ω hl]
    have hP : ∏ i, s⁻¹ * (w (Fin.rev i)).1 = s⁻¹ ^ (j + 1) * ∏ i, (w i).1 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)
    rw [hP, fva2b_qpol_symm ω (c - τ (Fin.last j)) ((polarCoord (e y)).1),
      fva2b_qpol_symm ω (τ 0 - a) (w 0).1,
      fva2b_qpol_symm ω (c - a) ((polarCoord (e y)).1)]
    set A := fva_qpol ω (τ 0 - a) (polarCoord (e x)).1 (polarCoord (e x)).2 (w 0).1 (w 0).2
    set B := fva_qpol ω (c - τ (Fin.last j)) (w (Fin.last j)).1 (w (Fin.last j)).2
      (polarCoord (e y)).1 (polarCoord (e y)).2
    set D := fva_qpol ω (c - a) (polarCoord (e x)).1 (polarCoord (e x)).2
      (polarCoord (e y)).1 (polarCoord (e y)).2
    set M := fva2b_mid ω τ w
    set P := ∏ i, (w i).1
    rw [mul_left_comm (s ^ (j + 1))]; congr 1
    rw [show lam * B * (lam ^ j * M) * (lam * A) = lam * (lam ^ (j + 1) * (A * M * B)) by ring,
      mul_div_mul_left _ _ hl.ne', ← hs2]
    have : (s ^ 2) ^ (j + 1) * s⁻¹ ^ (j + 1) = s ^ (j + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    rw [← this]; ring
  have hint : ∫ z, H z ∂((fvx_pi ω j).map (fvqa_Phi s j)) =
      ∫ w, H (fvqa_Phi s j w) ∂(fvx_pi ω j) :=
    (fvqa_PhiE hs.ne' j).measurableEmbedding.integral_map H
  rw [fvqa_pi_map ω hs j, integral_smul_measure] at hint
  simp only [hpt, integral_const_mul] at hint
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le, smul_eq_mul] at hint
  exact (mul_left_cancel₀ (pow_ne_zero _ hs.ne') hint).symm

lemma fvqa_whiteH_smul (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (c : ℝ)
    (x : ℝ × ℝ) : fvx_whiteH p hp0 hp1 (c • x) = c • fvx_whiteH p hp0 hp1 x := by
  change fvx_white p (c • x) = c • fvx_white p x
  unfold fvx_white
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- **Brownian scaling and time reversal of the killed bridge kernel.** -/
theorem fvqa_KDScale (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    fvq_StmtKDScale p hp0 hp1 := by
  intro j τ a c κ lam hl _ _ _ F _ _ x y _ _ _ _
  exact fvqa_KD_scale_gen _ (fvqa_whiteH_smul p hp0 hp1) _ j τ a c κ lam hl F x y

end FV
