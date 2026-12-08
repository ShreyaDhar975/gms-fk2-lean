import FV.ConesDefs

/-!
# Coupling for Theorem 1.2: auxiliary maps and measurability

* `fvg_cp_Rinv`: the inverse `w ↦ (t ↦ √2 w(1 - t/2))` of `fvg_R`;
* `fvg_cp_W_eq`: `fvt_W n X = fvg_R (fvf_Zn2 n X)`;
* `fvg_cp_measurable_flexMark`: the discrete marks are measurable (they depend only on
  `X_1, …, X_{2n}`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2

/-- `[0,1] → [0,2]`, `s ↦ 2(1-s)`. -/
def fvg_cp_g : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 2) :=
  ⟨fun s => projIcc 0 2 (by norm_num) (2 * (1 - (s : ℝ))), by fun_prop⟩

/-- `[0,2] → [0,1]`, `t ↦ 1 - t/2`. -/
def fvg_cp_h : C(Icc (0 : ℝ) 2, Icc (0 : ℝ) 1) :=
  ⟨fun t => projIcc 0 1 (by norm_num) (1 - (t : ℝ) / 2), by fun_prop⟩

/-- The inverse of `fvg_R`. -/
def fvg_cp_Rinv (w : fvx_E 1) : fvx_E 2 := ((√2 : ℝ) • w).comp fvg_cp_h

lemma fvg_cp_R_eq : fvg_R = fun f : fvx_E 2 => (((√2 : ℝ)⁻¹) • f).comp fvg_cp_g := rfl

lemma fvg_cp_continuous_R : Continuous fvg_R := by
  rw [fvg_cp_R_eq]
  exact (ContinuousMap.continuous_precomp fvg_cp_g).comp (continuous_const_smul _)

lemma fvg_cp_continuous_Rinv : Continuous fvg_cp_Rinv :=
  (ContinuousMap.continuous_precomp fvg_cp_h).comp (continuous_const_smul _)

lemma fvg_cp_Rinv_R (f : fvx_E 2) : fvg_cp_Rinv (fvg_R f) = f := by
  ext1 t
  have h1 : (1 - (t : ℝ) / 2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have h2 : (2 * (1 - (1 - (t : ℝ) / 2))) ∈ Icc (0 : ℝ) 2 := by
    have : 2 * (1 - (1 - (t : ℝ) / 2)) = t := by ring
    rw [this]; exact t.2
  have e : (⟨2 * (1 - (1 - (t : ℝ) / 2)), h2⟩ : Icc (0 : ℝ) 2) = t :=
    Subtype.ext (by simp only; ring)
  simp only [fvg_cp_Rinv, fvg_R, fvg_cp_h, fvx_ev, ContinuousMap.comp_apply,
    ContinuousMap.smul_apply, ContinuousMap.coe_mk, projIcc_of_mem _ h1, projIcc_of_mem _ h2,
    smul_smul, e]
  rw [mul_inv_cancel₀ (by positivity), one_smul]

lemma fvg_cp_R_Rinv (w : fvx_E 1) : fvg_R (fvg_cp_Rinv w) = w := by
  ext1 s
  have h1 : (2 * (1 - (s : ℝ))) ∈ Icc (0 : ℝ) 2 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have h2 : (1 - 2 * (1 - (s : ℝ)) / 2) ∈ Icc (0 : ℝ) 1 := by
    have : 1 - 2 * (1 - (s : ℝ)) / 2 = s := by ring
    rw [this]; exact s.2
  have e : (⟨1 - 2 * (1 - (s : ℝ)) / 2, h2⟩ : Icc (0 : ℝ) 1) = s :=
    Subtype.ext (by simp only; ring)
  simp only [fvg_cp_Rinv, fvg_R, fvg_cp_h, fvx_ev, ContinuousMap.comp_apply,
    ContinuousMap.smul_apply, ContinuousMap.coe_mk, projIcc_of_mem _ h1, projIcc_of_mem _ h2,
    smul_smul, e]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

lemma fvg_cp_Zfull_two (n : ℕ) (X : Seq) (u : ℝ) :
    Zfull (2 * n) X u = (√2)⁻¹ • Zfull n X (2 * u) := by
  unfold Zfull
  rw [← Lmap_smul, smul_smul]
  congr 2
  · push_cast; rw [Real.sqrt_mul (by norm_num), mul_inv]
  · rw [inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      div_inv_eq_mul, div_inv_eq_mul]
    push_cast; ring

lemma fvg_cp_W_eq (n : ℕ) (X : Seq) : fvt_W n X = fvg_R (fvf_Zn2 n X) := by
  ext1 s
  have hs : (1 + -1 * (s : ℝ)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have hs2 : 2 * (1 - (s : ℝ)) ∈ Icc (0 : ℝ) 2 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  simp only [fvt_W, fvg_R, fvf_Zn2, fvx_ev, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    fvt_lin, Zfull_eq, projIcc_of_mem _ hs, projIcc_of_mem _ hs2]
  rw [fvg_cp_Zfull_two]
  congr 2
  show 2 * (1 + -1 * (s : ℝ)) = 2 * (1 - (s : ℝ))
  ring

lemma fvg_cp_measurable_Zn2 (n : ℕ) : Measurable (fvf_Zn2 n) :=
  (ContinuousMap.continuous_precomp fvf_incl02).measurable.comp (measurable_ZnPath_T n 2)

/-! ## Measurability of the discrete marks -/

lemma fvg_cp_cand_sub {n : ℕ} {X X' : Seq} (h : ∀ i : ℤ, 1 ≤ i → i ≤ 2 * (n : ℤ) → X i = X' i) :
    fvt_flexCand n X ⊆ fvt_flexCand n X' := by
  rintro c ⟨a, b, ha, hab, hb, hF, hphi, rfl⟩
  refine ⟨a, b, ha, hab, hb, by rw [← h b (by omega) hb]; exact hF, ?_, ?_⟩
  · rw [fve_ep_phi_eq_some] at hphi ⊢
    rcases hphi with hm | hm
    · exact absurd hm.1 (by omega)
    · exact Or.inr (isMatch_congr (fun k hk1 hk2 => h k (by omega) (by omega)) hm)
  · rw [h a ha (by omega)]

lemma fvg_cp_flexMark_congr {n : ℕ} {X X' : Seq}
    (h : ∀ i : ℤ, 1 ≤ i → i ≤ 2 * (n : ℤ) → X i = X' i) (w : ℝ × ℝ × ℝ) :
    fvt_flexMark n X w = fvt_flexMark n X' w := by
  unfold fvt_flexMark
  rw [Set.Subset.antisymm (fvg_cp_cand_sub h) (fvg_cp_cand_sub fun i h1 h2 => (h i h1 h2).symm)]

/-- Extension of a finite word on `[1,2n]` by `F`. -/
def fvg_cp_ext (n : ℕ) (Z : Finset.Icc (1 : ℤ) (2 * n) → Sym) : Seq := fun i =>
  if h : i ∈ Finset.Icc (1 : ℤ) (2 * n) then Z ⟨i, h⟩ else .flex

lemma fvg_cp_measurable_flexMark (n : ℕ) (w : ℝ × ℝ × ℝ) :
    Measurable fun X : Seq => fvt_flexMark n X w := by
  have hr : Measurable fun X : Seq => fun i : Finset.Icc (1 : ℤ) (2 * n) => X i :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℤ)
  have : (fun X : Seq => fvt_flexMark n X w) =
      (fun Z => fvt_flexMark n (fvg_cp_ext n Z) w) ∘
        (fun X : Seq => fun i : Finset.Icc (1 : ℤ) (2 * n) => X i) := by
    funext X
    refine fvg_cp_flexMark_congr (fun i h1 h2 => ?_) w
    have hi : i ∈ Finset.Icc (1 : ℤ) (2 * n) := Finset.mem_Icc.2 ⟨h1, h2⟩
    simp [fvg_cp_ext, hi]
  rw [this]
  exact (measurable_of_finite _).comp hr

end FV
