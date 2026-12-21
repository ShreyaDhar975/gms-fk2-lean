import FV.Open48Cont3

/-!
# FV results 46/48, eq. `ed-density`: the finite-dimensional density identity

For times `0 < τ₀ < ⋯ < τ_j = a = 1 − δ`, the law of `(√a A⁻¹ y(τ_i/a))_i` under the meander
`y` (restricted to the endpoint box) equals the law of `(A⁻¹ e(τ_i))_i` under the excursion `e`
of duration one, with density `g(last point)` (`fvp_c_fd_eq`).
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

lemma fvp_c_mej_measurable (ω c : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) :
    Measurable (fvp_mej ω c τ) := by
  unfold fvp_mej fva_hpol
  have := fvx_mid_measurable ω τ
  have := fvx_prodw_measurable j
  have h0 : Measurable (fun z : Fin (j + 1) → ℝ × ℝ => z 0) := measurable_pi_apply _
  fun_prop

lemma fvp_c_rho_measurable (ω c δ : ℝ) : Measurable (fvp_c_rho ω c δ) := by
  unfold fvp_c_rho fva_hpol
  fun_prop

/-- The pointwise maps. -/
def fvp_c_P {j : ℕ} (z : Fin (j + 1) → ℝ × ℝ) : Fin (j + 1) → ℝ × ℝ :=
  fun i => polarCoord.symm (z i)

def fvp_c_Psi (e : ℝ × ℝ ≃ₜ ℝ × ℝ) {j : ℕ} (z : Fin (j + 1) → ℝ × ℝ) : Fin (j + 1) → ℝ × ℝ :=
  fun i => e.symm (z i)

def fvp_c_Lam (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (u : ℝ) {j : ℕ} (z : Fin (j + 1) → ℝ × ℝ) :
    Fin (j + 1) → ℝ × ℝ :=
  fun i => u • e.symm (z i)

lemma fvp_c_P_measurable (j : ℕ) : Measurable (fvp_c_P : (Fin (j + 1) → ℝ × ℝ) → _) :=
  Measurable.of_eval fun i => fvx_polarSymm_measurable.comp (measurable_pi_apply i)

lemma fvp_c_Psi_measurable (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (j : ℕ) :
    Measurable (fvp_c_Psi e : (Fin (j + 1) → ℝ × ℝ) → _) :=
  Measurable.of_eval fun i => e.symm.continuous.measurable.comp (measurable_pi_apply i)

lemma fvp_c_Lam_measurable (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (u : ℝ) (j : ℕ) :
    Measurable (fvp_c_Lam e u : (Fin (j + 1) → ℝ × ℝ) → _) :=
  Measurable.of_eval fun i =>
    (measurable_const_smul u).comp (e.symm.continuous.measurable.comp (measurable_pi_apply i))

/-- The density `g(x) = 1_{x/√a ∈ box} ρ(A x)` on the endpoint. -/
def fvp_c_g (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (c δ C : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  {x : ℝ × ℝ | (√(1 - δ))⁻¹ • x ∈ fvp_box (fve_B_sig δ) C}.indicator
    (fun x => ENNReal.ofReal (fvp_c_rho (fvx_omega p) c δ (polarCoord (fvx_whiteH p hp0 hp1 x))))
    x

lemma fvp_c_box_closed (σ C : ℝ) : IsClosed (fvp_box σ C) := isClosed_Icc.prod isClosed_Icc

lemma fvp_c_gset_measurable (δ C : ℝ) :
    MeasurableSet {x : ℝ × ℝ | (√(1 - δ))⁻¹ • x ∈ fvp_box (fve_B_sig δ) C} :=
  (fvp_c_box_closed _ _).measurableSet.preimage (measurable_const_smul _)

lemma fvp_c_g_measurable (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (c δ C : ℝ) :
    Measurable (fvp_c_g p hp0 hp1 c δ C) := by
  unfold fvp_c_g
  refine Measurable.indicator ?_ (fvp_c_gset_measurable δ C)
  exact ((fvp_c_rho_measurable _ c δ).comp (fvx_polarCoord_measurable.comp
    (fvx_whiteH p hp0 hp1).continuous.measurable)).ennreal_ofReal

lemma fvp_c_cw_pos {ω : ℝ} (hω : 0 < ω) : 0 < fva_cw ω := by
  unfold fva_cw
  have : 0 < Gamma (fva_lam ω + 1) := Gamma_pos_of_pos (by unfold fva_lam; positivity)
  positivity

lemma fvp_c_rho_nonneg {ω c δ : ℝ} (hω : 0 < ω) (hc : 0 ≤ c) (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 ω) : 0 ≤ fvp_c_rho ω c δ q := by
  unfold fvp_c_rho
  have := fvp_c_cw_pos hω
  exact div_nonneg (by positivity) (fvp_c_hpol_pos hω hq.1 hq.2).le

lemma fvp_c_D_D {j : ℕ} {s : ℝ} (hs : s ≠ 0) (z : Fin (j + 1) → ℝ × ℝ) :
    fvp_c_D s⁻¹ (fvp_c_D s z) = z := by
  funext i
  simp only [fvp_c_D, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- **The finite-dimensional density identity** (eq. `ed-density`). -/
theorem fvp_c_fd_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (c : ℝ) (hc : 0 < c) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (C : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ)
    (hτ0 : 0 < τ 0) (hτl : τ (Fin.last j) = 1 - δ) :
    ((fvp_meLaw (fvx_omega p) c (fun i => τ i / (1 - δ))).restrict
        {z | (fvx_whiteH p hp0 hp1).symm (z (Fin.last j)) ∈ fvp_box (fve_B_sig δ) C}).map
        (fvp_c_Lam (fvx_whiteH p hp0 hp1) (√(1 - δ))) =
      ((fvx_excLaw (fvx_omega p) 1 τ).map (fvp_c_Psi (fvx_whiteH p hp0 hp1))).withDensity
        (fun z => fvp_c_g p hp0 hp1 c δ C (z (Fin.last j))) := by
  set ω := fvx_omega p with hω_def
  set e := fvx_whiteH p hp0 hp1 with he_def
  set u := √(1 - δ) with hu_def
  have hu : 0 < u := sqrt_pos.2 (by linarith)
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  have hω : 0 < ω := by linarith [pi_pos]
  set Sb := {z : Fin (j + 1) → ℝ × ℝ | e.symm (z (Fin.last j)) ∈ fvp_box (fve_B_sig δ) C}
  have hSb : MeasurableSet Sb := (fvp_c_box_closed _ _).measurableSet.preimage
    (e.symm.continuous.measurable.comp (measurable_pi_apply _))
  have hΛ := fvp_c_Lam_measurable e u j
  have hP := fvp_c_P_measurable j
  have hΨ := fvp_c_Psi_measurable e j
  have hD := fvp_c_D_measurable u j
  have hD' := fvp_c_D_measurable u⁻¹ j
  set m1 : (Fin (j + 1) → ℝ × ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (fvp_mej ω c (fun i => τ i / (1 - δ)) z)
  have hm1 : Measurable m1 := (fvp_c_mej_measurable ω c _).ennreal_ofReal
  set m2 : (Fin (j + 1) → ℝ × ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (fvx_excj ω 1 τ z)
  have hm2 : Measurable m2 := (fvx_excj_measurable ω 1 τ).ennreal_ofReal
  have hg := fvp_c_g_measurable p hp0 hp1 c δ C
  ext A hA
  set T := fvp_c_P ⁻¹' (fvp_c_Lam e u ⁻¹' A ∩ Sb)
  have hT : MeasurableSet T := hP ((hΛ hA).inter hSb)
  have hgA : Measurable (A.indicator fun z : Fin (j + 1) → ℝ × ℝ =>
      fvp_c_g p hp0 hp1 c δ C (z (Fin.last j))) :=
    (hg.comp (measurable_pi_apply _)).indicator hA
  have hPdef : (fun (z : Fin (j + 1) → ℝ × ℝ) (i : Fin (j + 1)) => polarCoord.symm (z i)) =
    fvp_c_P := rfl
  rw [Measure.map_apply hΛ hA, Measure.restrict_apply (hΛ hA), fvp_meLaw, hPdef,
    Measure.map_apply hP ((hΛ hA).inter hSb), withDensity_apply _ hT, withDensity_apply _ hA,
    fvx_excLaw, hPdef, Measure.map_map hΨ hP, ← lintegral_indicator hT, ← lintegral_indicator hA,
    lintegral_map hgA (hΨ.comp hP), fvx_excPolar]
  have eR : ∫⁻ a, A.indicator (fun z : Fin (j + 1) → ℝ × ℝ =>
        fvp_c_g p hp0 hp1 c δ C (z (Fin.last j))) ((fvp_c_Psi e ∘ fvp_c_P) a) ∂((fvx_pi ω j).withDensity m2) =
      ∫⁻ a, m2 a * A.indicator (fun z : Fin (j + 1) → ℝ × ℝ =>
        fvp_c_g p hp0 hp1 c δ C (z (Fin.last j))) (fvp_c_Psi e (fvp_c_P a)) ∂(fvx_pi ω j) :=
    lintegral_withDensity_eq_lintegral_mul _ hm2 (hgA.comp (hΨ.comp hP))
  rw [eR]
  have hTm : Measurable (T.indicator m1) := hm1.indicator hT
  have e1 : ∫⁻ z, T.indicator m1 z ∂(fvx_pi ω j) =
      ENNReal.ofReal u⁻¹ ^ (j + 1) * ∫⁻ z, T.indicator m1 (fvp_c_D u⁻¹ z) ∂(fvx_pi ω j) := by
    conv_lhs => enter [2, z]; rw [← fvp_c_D_D hu.ne' z]
    have e2 : ∫⁻ z, T.indicator m1 (fvp_c_D u⁻¹ z) ∂((fvx_pi ω j).map (fvp_c_D u)) =
        ∫⁻ z, T.indicator m1 (fvp_c_D u⁻¹ (fvp_c_D u z)) ∂(fvx_pi ω j) :=
      lintegral_map (hTm.comp hD') hD
    rw [← e2, fvp_c_pi_map_D ω hu j, lintegral_smul_measure, smul_eq_mul]
  have e3 : ∫⁻ z, ENNReal.ofReal u⁻¹ ^ (j + 1) * T.indicator m1 (fvp_c_D u⁻¹ z) ∂(fvx_pi ω j) =
      ENNReal.ofReal u⁻¹ ^ (j + 1) * ∫⁻ z, T.indicator m1 (fvp_c_D u⁻¹ z) ∂(fvx_pi ω j) :=
    lintegral_const_mul _ (hTm.comp hD')
  rw [e1, ← e3]
  refine lintegral_congr_ae ?_
  filter_upwards [fvx_pi_ae ω j] with z hz
  -- pointwise identity
  have hfact1 : fvp_c_Lam e u (fvp_c_P (fvp_c_D u⁻¹ z)) = fvp_c_Psi e (fvp_c_P z) := by
    funext i
    simp only [fvp_c_Lam, fvp_c_P, fvp_c_Psi, fvp_c_D]
    rw [fvp_c_polarSymm_smul, fvp_c_white_symm_smul, smul_smul, mul_inv_cancel₀ hu.ne',
      one_smul]
  set x := e.symm (polarCoord.symm (z (Fin.last j)))
  have hfact2 : fvp_c_P (fvp_c_D u⁻¹ z) ∈ Sb ↔ u⁻¹ • x ∈ fvp_box (fve_B_sig δ) C := by
    simp only [Sb, mem_ofPred_eq, fvp_c_P, fvp_c_D, x]
    rw [fvp_c_polarSymm_smul, fvp_c_white_symm_smul]
  have hex : e x = polarCoord.symm (z (Fin.last j)) := by simp [x]
  have hpol : polarCoord (e x) = z (Fin.last j) := by
    rw [hex]; exact fvx_polar_symm_W ω hω2 (hz _)
  have hdens := fvp_c_dens_eq ω c δ hω hδ0 hδ1 τ hτ hτ0 hτl z (hz 0).1.le (hz _).1 (hz _).2
  have hρ := fvp_c_rho_nonneg hω hc.le hδ0 (hz (Fin.last j))
  have hlast : fvp_c_Psi e (fvp_c_P z) (Fin.last j) = x := rfl
  have hTiff : fvp_c_D u⁻¹ z ∈ T ↔
      fvp_c_Psi e (fvp_c_P z) ∈ A ∧ u⁻¹ • x ∈ fvp_box (fve_B_sig δ) C := by
    change fvp_c_Lam e u (fvp_c_P (fvp_c_D u⁻¹ z)) ∈ A ∧ fvp_c_P (fvp_c_D u⁻¹ z) ∈ Sb ↔ _
    rw [hfact1, hfact2]
  by_cases h1 : fvp_c_Psi e (fvp_c_P z) ∈ A
  · rw [Set.indicator_of_mem h1, hlast, fvp_c_g]
    by_cases h2 : u⁻¹ • x ∈ fvp_box (fve_B_sig δ) C
    · rw [Set.indicator_of_mem (hTiff.2 ⟨h1, h2⟩),
        Set.indicator_of_mem (show x ∈ {x : ℝ × ℝ | (√(1 - δ))⁻¹ • x ∈
          fvp_box (fve_B_sig δ) C} from h2)]
      change ENNReal.ofReal u⁻¹ ^ (j + 1) *
          ENNReal.ofReal (fvp_mej ω c (fun i => τ i / (1 - δ)) (fvp_c_D u⁻¹ z)) =
        ENNReal.ofReal (fvx_excj ω 1 τ z) * ENNReal.ofReal (fvp_c_rho ω c δ (polarCoord (e x)))
      rw [hpol, ← ENNReal.ofReal_pow (inv_nonneg.2 hu.le), ← ENNReal.ofReal_mul (by positivity),
        hdens, ENNReal.ofReal_mul' hρ]
    · rw [Set.indicator_of_notMem (fun h => h2 (hTiff.1 h).2),
        Set.indicator_of_notMem (show x ∉ {x : ℝ × ℝ | (√(1 - δ))⁻¹ • x ∈
          fvp_box (fve_B_sig δ) C} from h2)]
      simp
  · rw [Set.indicator_of_notMem (fun h => h1 (hTiff.1 h).1), Set.indicator_of_notMem h1]
    simp

end FV
