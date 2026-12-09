import FV.ExcExistFdd2

/-!
# Finite-dimensional distributions of the space-time inversion of the `𝔥`-process

For the `𝔥`-process `Y` (Brownian motion in the quadrant conditioned to stay there, started at
the vertex) and `T > 0`, the space-time inversion in whitened (wedge) coordinates
`X(t) = (1 - t/T) A Y(t/(1 - t/T))` has the finite-dimensional distributions of the Brownian
excursion of duration `T` in the wedge of angle `ω = arccos(-p/(1-p))` (`fvy_X_fdd`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- space-time inversion, in whitened (wedge) Cartesian coordinates -/
def fvy_X (p T : ℝ) (w : PathL) (t : ℝ) : ℝ × ℝ := (1 - t / T) • fvx_white p (w (t / (1 - t / T)))

section coords

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
include hp0 hp1

/-- The two whitening maps coincide. -/
lemma fvy_white_eq : fvx_white p = fva9_T p := by
  have h1p : 0 < 1 - p := by linarith
  have h2p : 0 < 1 - 2 * p := by linarith
  have hcos : cos (fvx_omega p) = -fva9_rho p := fvx_omega_cos p hp0 hp1
  have hsin : sin (fvx_omega p) = fva9_sr p := by
    unfold fvx_omega fva9_sr fva9_rho; rw [sin_arccos, neg_sq]
  have hσ := fva9_sig_pos hp0 hp1
  have hsr := fva9_sr_pos hp0 hp1
  have hk : fvx_wscale p * (fva9_sig p * fva9_sr p) = 1 := by
    unfold fvx_wscale fva9_sig fva9_sr fva9_rho
    have hb : 0 ≤ (1 - p) / 2 := by positivity
    have ha : 0 ≤ 2 * (1 - p) / (1 - 2 * p) := by positivity
    rw [← Real.sqrt_mul hb, ← Real.sqrt_mul ha]
    rw [show 2 * (1 - p) / (1 - 2 * p) * ((1 - p) / 2 * (1 - (p / (1 - p)) ^ 2)) = 1 by
      field_simp; ring]
    exact Real.sqrt_one
  have hs : fvx_wscale p = 1 / (fva9_sig p * fva9_sr p) := by
    rw [eq_div_iff (by positivity)]; exact hk
  funext x
  simp only [fvx_white, fva9_T, Prod.mk.injEq]
  rw [hcos, hsin, hs]
  constructor
  · field_simp; ring
  · field_simp

lemma fvy_white_cart (q : ℝ × ℝ) : fvx_white p (fvn_cart p q) = polarCoord.symm q := by
  rw [fvy_white_eq hp0 hp1, fvn_T_cart hp0 hp1, polarCoord_symm_apply]

end coords

lemma fvy_smul_symm (c : ℝ) (q : ℝ × ℝ) :
    c • polarCoord.symm q = polarCoord.symm (c * q.1, q.2) := by
  simp only [polarCoord_symm_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

lemma fvy_preimage_ind {α β ι : Type*} [Fintype ι] (g : α → ι → β) (A : ι → Set β)
    (F : α → ℝ≥0∞) (z : α) :
    (g ⁻¹' Set.pi univ A).indicator F z = F z * ∏ i, (A i).indicator 1 (g z i) := by
  classical
  by_cases h : ∀ i, g z i ∈ A i
  · rw [indicator_of_mem (by simpa using h)]
    simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [indicator_of_notMem (show z ∉ g ⁻¹' Set.pi univ A from
      fun hm => hi (Set.mem_univ_pi.1 hm i))]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

lemma fvy_u_strictMono {T : ℝ} {j : ℕ} {τ : Fin (j + 1) → ℝ} (hτ : StrictMono τ) (hτ0 : 0 < τ 0)
    (hτT : τ (Fin.last j) < T) : StrictMono (fvy_u T τ) := by
  intro a b hab
  have hT : 0 < T := hτ0.trans (lt_of_le_of_lt (hτ.monotone (Fin.zero_le _)) hτT)
  have hbT : τ b < T := lt_of_le_of_lt (hτ.monotone (Fin.le_last _)) hτT
  have hab' := hτ hab
  have ha0 : 0 < τ a := lt_of_lt_of_le hτ0 (hτ.monotone (Fin.zero_le _))
  have hca := fvy_c_pos hT (hab'.trans hbT)
  have hcb := fvy_c_pos hT hbT
  simp only [fvy_u]
  rw [div_lt_div_iff₀ hca hcb]
  have : τ a * (1 - τ b / T) - τ b * (1 - τ a / T) = τ a - τ b := by ring
  linarith

/-- **Finite-dimensional distributions of the space-time inversion of the `𝔥`-process.** The
law of `(X(τ_0), …, X(τ_j))` is the Brownian excursion law `fvx_excLaw` of duration `T` in the
wedge of angle `fvx_omega p`. -/
theorem fvy_X_fdd (hCK : Imported.WedgeKernelCK) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → PathL}
    (hY : fvn_IsHProc p P' Z P Y) {T : ℝ} (hT : 0 < T) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (hτ : StrictMono τ) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T) :
    P.map (fun ω i => fvy_X p T (Y ω) (τ i)) = fvx_excLaw (fvx_omega p) T τ := by
  set q : ℝ := (p : ℝ)
  have hω : fvx_omega q = fva9_om q := rfl
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  set ω := fva9_om q
  rw [hω]
  set F : Ω → Fin (j + 1) → ℝ × ℝ := fun ω i => fvy_X q T (Y ω) (τ i) with hFdef
  have hwm : Measurable (fvx_white q) := by unfold fvx_white; fun_prop
  have hFm : Measurable F := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (hwm.comp ((continuous_eval_const _).measurable.comp hY.meas)).const_smul (1 - τ i / T)
  have hsym : Measurable fun z : Fin (j + 1) → ℝ × ℝ => fun i => polarCoord.symm (z i) :=
    measurable_pi_iff.2 fun i => fvx_polarSymm_measurable.comp (measurable_pi_apply i)
  have : IsProbabilityMeasure (P.map F) := inferInstance
  -- equality on boxes
  have hbox : ∀ A : Fin (j + 1) → Set (ℝ × ℝ), (∀ i, MeasurableSet (A i)) →
      P.map F (Set.pi univ A) = fvx_excLaw ω T τ (Set.pi univ A) := by
    intro A hA
    have hAm := MeasurableSet.univ_pi hA
    set S : Fin (j + 1) → Set (ℝ × ℝ) := fun i => {x | (1 - τ i / T) • fvx_white q x ∈ A i}
    have hS : ∀ i, MeasurableSet (S i) := fun i => (hwm.const_smul (1 - τ i / T)) (hA i)
    set fE : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞ := fun i z => (A i).indicator 1 (polarCoord.symm z)
    have hfE : ∀ i, Measurable (fE i) := fun i =>
      (measurable_one.indicator (hA i)).comp fvx_polarSymm_measurable
    rw [Measure.map_apply hFm hAm, ← lintegral_indicator_one (hFm hAm)]
    have e1 : ∀ w, (F ⁻¹' Set.pi univ A).indicator (1 : Ω → ℝ≥0∞) w =
        ∏ i, (S i).indicator 1 (Y w (fvy_u T τ i)) := by
      intro w
      rw [fvy_preimage_ind, Pi.one_apply, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : F w i ∈ A i
      · rw [indicator_of_mem h, indicator_of_mem (show Y w (fvy_u T τ i) ∈ S i from h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show Y w (fvy_u T τ i) ∉ S i from h)]
    rw [lintegral_congr e1]
    have hu := fvy_u_strictMono hτ hτ0 hτT
    have h0T : τ 0 < T := lt_of_le_of_lt (hτ.monotone (Fin.zero_le _)) hτT
    have hu0 : 0 < fvy_u T τ 0 := div_pos hτ0 (fvy_c_pos hT h0T)
    rw [fvy_fdd_Y hp0 hp1 hY j _ hu hu0 S hS]
    have e2 : fvy_fY q S = fvy_fs T τ fE := by
      funext i x
      have hmem : fvn_cart q x ∈ S i ↔ polarCoord.symm ((1 - τ i / T) * x.1, x.2) ∈ A i := by
        show (1 - τ i / T) • fvx_white q (fvn_cart q x) ∈ A i ↔ _
        rw [fvy_white_cart hp0 hp1, fvy_smul_symm]
      simp only [fvy_fY, fvy_fs, fE]
      by_cases h : fvn_cart q x ∈ S i
      · rw [indicator_of_mem h, indicator_of_mem (hmem.1 h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hmem.2 h'))]
    rw [e2, fvy_entr_scale hω1 hω2 hT j τ hτ hτ0 hτT fE hfE]
    set H : ℝ × ℝ → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) y.1 y.2 * y.1)
    have hH : Measurable H := by
      simp only [H]; unfold fva2e_g fva_hpol; fun_prop
    rw [← fvy_pi_unfold ω (fvy_KE_measurable ω) (fvy_Lg_measurable ω T _) j τ fE hfE H hH]
    rw [fvx_excLaw, Measure.map_apply hsym hAm, fvx_excPolar, withDensity_apply _ (hsym hAm),
      ← lintegral_indicator (hsym hAm)]
    refine lintegral_congr_ae ?_
    filter_upwards [fvx_pi_ae ω j] with z hz
    rw [fvy_preimage_ind]
    obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
    have hcw := fva2e_cw_pos ω hω0 (by linarith)
    have hTL := Real.rpow_pos_of_pos hT (1 + fva_lam ω)
    obtain ⟨hmid0, hmid⟩ := fvx_mid_ofReal hCK ω hω1 hω2 τ hτ z hz
    have hg0 := fvx_g_nonneg ω hω1 hω2 (τ 0) hτ0 (z 0) (hz 0)
    have hgL := fvx_g_nonneg ω hω1 hω2 (T - τ (Fin.last j)) (by linarith) (z (Fin.last j))
      (hz _)
    have hz0 : 0 < (z 0).1 := (hz 0).1
    have hP0 : 0 ≤ ∏ i : Fin j, (z i.succ).1 :=
      Finset.prod_nonneg fun i _ => (hz _).1.le
    have hPw : ENNReal.ofReal (∏ i : Fin j, (z i.succ).1) = ∏ i : Fin j, fvx_wt (z i.succ) :=
      ENNReal.ofReal_prod_of_nonneg fun i _ => (hz _).1.le
    have hexc : fvx_excj ω T τ z = (T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) (z 0).1
        (z 0).2 * (z 0).1) * fva2b_mid ω τ z * (∏ i : Fin j, (z i.succ).1) *
          fva2e_g ω (T - τ (Fin.last j)) (z (Fin.last j)).1 (z (Fin.last j)).2 := by
      rw [fvx_excj, fva2b_exc_eq_g ω hω1 hω2, Fin.prod_univ_succ]
      ring
    have hC : 0 ≤ T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) (z 0).1 (z 0).2 * (z 0).1 := by
      positivity
    rw [hexc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hC, hmid, hPw]
    simp only [H, fvy_G, fvy_KE, fvy_Lg, Finset.prod_mul_distrib, fvx_midE]
    ring
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro s ⟨A, hA, rfl⟩
    exact hbox A fun i => hA i (mem_univ i)
  · rw [← Set.pi_univ]
    exact hbox _ fun _ => MeasurableSet.univ

end FV
