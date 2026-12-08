import FV.NearFullLaw
import FV.BrownianRecords

/-!
# FV Lemma 11: scale invariance (tex l.1042–1043)

`fvn_scaling`: the law of the process `Y` of Lemma 11 is invariant under
`Y(t) ↦ H^{-1/2} Y(Ht)`. Homogeneity of the kernel, of `𝔥` (degree `λ`) and of the entrance
density, plus Brownian scaling of `Z`, give equality of all window laws; window laws determine
the law (`fvn_law_eq_of_win`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvn_win_sc {H : ℝ} (hH : 0 < H) (t u : ℝ) (w : PathL) :
    fvn_win t u (fva2r_sc H w) = fva2r_sc H (fvn_win (H * t) (H * u) w) := by
  ext v <;>
  · simp only [fvn_win_apply, fva2r_sc_apply]
    congr 3
    rw [mul_add, mul_max_of_nonneg _ _ hH.le, mul_min_of_nonneg _ _ hH.le, mul_zero]

lemma fvn_sc_from {H : ℝ} (y : ℝ × ℝ) (w : PathL) :
    fva2r_sc H (fvn_from y w) = fvn_from ((√H)⁻¹ • y) (fva2r_sc H w) := by
  ext v <;> simp [fvn_from, fva2r_sc_apply, mul_add]

lemma fvn_h_smul {p : ℝ} {c : ℝ} (hc : 0 < c) (x : ℝ × ℝ) :
    fvn_h p (c • x) = c ^ fva_lam (fva9_om p) * fvn_h p x := by
  have hT : fva9_T p (c • x) = c • fva9_T p x := by
    simp only [fva9_T, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
    congr 1 <;> ring
  have hrad : fva9_rad (c • fva9_T p x) = c * fva9_rad (fva9_T p x) := by
    simp only [fva9_rad, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (c * (fva9_T p x).1) ^ 2 + (c * (fva9_T p x).2) ^ 2 =
      c ^ 2 * ((fva9_T p x).1 ^ 2 + (fva9_T p x).2 ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hc.le]
  have hang : fva9_ang (c • fva9_T p x) = fva9_ang (fva9_T p x) := by
    simp only [fva9_ang, hrad, Prod.smul_fst, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc.ne']
  simp only [fvn_h, fvn_pol, fva_hpol, hT, hrad, hang]
  rw [Real.mul_rpow hc.le (by unfold fva9_rad; positivity)]
  ring

/-! ## Scaling of the window laws `Ψ` -/

variable {p : unitInterval} {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

/-- The integrand of `Ψ_u(x, S)`. -/
def fvn_PsiG (p : ℝ) (u : ℝ) (S : Set PathL) (x : ℝ × ℝ) (w : PathL) : ℝ≥0∞ :=
  S.indicator 1 (fvn_win 0 u (fvn_from x w)) * (fvn_StaySet u).indicator 1 (x, w) *
    ENNReal.ofReal (fvn_h p (x + w u))

lemma fvn_measurable_PsiG (p u : ℝ) {S : Set PathL} (hS : MeasurableSet S) (x : ℝ × ℝ) :
    Measurable (fvn_PsiG p u S x) := by
  have hm : Measurable fun w : PathL => (x, w) := measurable_const.prodMk measurable_id
  refine ((Measurable.indicator measurable_const hS).comp
    (((fvn_continuous_win 0 u).comp (fvn_continuous_from.comp
      (continuous_const.prodMk continuous_id))).measurable)).mul
    ((Measurable.indicator measurable_const (fvn_measurableSet_StaySet u)).comp hm) |>.mul ?_
  exact ENNReal.measurable_ofReal.comp ((fvn_measurable_h p).comp
    (measurable_const.add (ContinuousMap.measurable_eval u)))

theorem fvn_Psi_sc (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) [IsProbabilityMeasure P']
    (hZ : IsCorrBM P' p Z) {H : ℝ} (hH : 0 < H) {u : ℝ} (hu : 0 < u) {y : ℝ × ℝ}
    (hy1 : 0 < y.1) (hy2 : 0 < y.2) {S : Set PathL} (hS : MeasurableSet S) :
    fvn_Psi p P' Z (H * u) y (fva2r_sc H ⁻¹' S) = fvn_Psi p P' Z u ((√H)⁻¹ • y) S := by
  set c := (√H)⁻¹ with hc
  have hsH : 0 < √H := Real.sqrt_pos.2 hH
  have hc0 : 0 < c := inv_pos.2 hsH
  set L := fva_lam (fva9_om (p : ℝ))
  set K : ℝ := √H ^ L
  have hK : 0 < K := Real.rpow_pos_of_pos hsH _
  have hKc : K * c ^ L = 1 := by
    rw [← Real.mul_rpow hsH.le hc0.le, hc, mul_inv_cancel₀ hsH.ne', Real.one_rpow]
  -- `𝔥(z) = K 𝔥(c z)`
  have hhom : ∀ z : ℝ × ℝ, fvn_h p z = K * fvn_h p (c • z) := by
    intro z; rw [fvn_h_smul hc0, ← mul_assoc, hKc, one_mul]
  -- pointwise identity of the integrands
  have hpt : ∀ w : PathL,
      (fva2r_sc H ⁻¹' S).indicator 1 (fvn_win 0 (H * u) (fvn_from y w)) *
        (fvn_StaySet (H * u)).indicator 1 (y, w) * ENNReal.ofReal (fvn_h p (y + w (H * u))) =
      ENNReal.ofReal K * fvn_PsiG p u S (c • y) (fva2r_sc H w) := by
    intro w
    have e1 : fvn_win 0 (H * u) (fvn_from y w) ∈ fva2r_sc H ⁻¹' S ↔
        fvn_win 0 u (fvn_from (c • y) (fva2r_sc H w)) ∈ S := by
      rw [mem_preimage, ← fvn_sc_from, fvn_win_sc hH, mul_zero]
    have e2 : (y, w) ∈ fvn_StaySet (H * u) ↔ (c • y, fva2r_sc H w) ∈ fvn_StaySet u := by
      simp only [fvn_StaySet, mem_ofPred_eq, fva2r_sc_apply, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      constructor
      · intro h s hs
        have := h (H * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
        rw [← mul_add, ← mul_add]
        exact ⟨mul_pos hc0 this.1, mul_pos hc0 this.2⟩
      · intro h s hs
        have := h (s / H) ⟨div_nonneg hs.1 hH.le, by rw [div_le_iff₀ hH]; linarith [hs.2]⟩
        rw [mul_div_cancel₀ _ hH.ne', ← mul_add, ← mul_add] at this
        exact ⟨(mul_pos_iff_of_pos_left hc0).1 this.1, (mul_pos_iff_of_pos_left hc0).1 this.2⟩
    have e3 : fvn_h p (y + w (H * u)) = K * fvn_h p (c • y + fva2r_sc H w u) := by
      rw [hhom, fva2r_sc_apply, smul_add]
    simp only [fvn_PsiG]
    rw [e3, ENNReal.ofReal_mul hK.le]
    by_cases h1 : fvn_win 0 (H * u) (fvn_from y w) ∈ fva2r_sc H ⁻¹' S
    · rw [indicator_of_mem h1, indicator_of_mem (e1.1 h1)]
      by_cases h2 : (y, w) ∈ fvn_StaySet (H * u)
      · rw [indicator_of_mem h2, indicator_of_mem (e2.1 h2)]; simp only [Pi.one_apply]; ring
      · rw [indicator_of_notMem h2, indicator_of_notMem (fun h => h2 (e2.2 h))]; simp
    · rw [indicator_of_notMem h1, indicator_of_notMem (fun h => h1 (e1.2 h))]; simp
  have hlaw : P'.map (fun ω => fva2r_sc H (Z ω)) = P'.map Z :=
    fvn_corrBM_map (fva2r_isCorrBM_sc hZ hH) hZ
  have hint : ∫⁻ ω', fvn_PsiG p u S (c • y) (fva2r_sc H (Z ω')) ∂P' =
      ∫⁻ ω', fvn_PsiG p u S (c • y) (Z ω') ∂P' := by
    have hm : Measurable fun ω => fva2r_sc H (Z ω) := (fva2r_continuous_sc H).measurable.comp hZ.1
    calc _ = ∫⁻ w, fvn_PsiG p u S (c • y) w ∂(P'.map fun ω => fva2r_sc H (Z ω)) :=
          (lintegral_map (fvn_measurable_PsiG _ u hS _) hm).symm
      _ = _ := by rw [hlaw, lintegral_map (fvn_measurable_PsiG _ u hS _) hZ.1]
  unfold fvn_Psi
  simp_rw [hpt]
  have hm' : Measurable fun ω' => fvn_PsiG p u S (c • y) (fva2r_sc H (Z ω')) :=
    (fvn_measurable_PsiG _ u hS _).comp ((fva2r_continuous_sc H).measurable.comp hZ.1)
  rw [lintegral_const_mul _ hm', hint, hhom y, ENNReal.ofReal_mul hK.le,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top]
  rfl

/-! ## Scaling of the entrance law -/

lemma fvn_polar_scale (ω a : ℝ) (ha : 0 < a) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, f (a * q.1, q.2) ∂(fva2e_polar ω) = ENNReal.ofReal a⁻¹ * ∫⁻ q, f q ∂(fva2e_polar ω) := by
  unfold fva2e_polar
  rw [lintegral_prod (fun q : ℝ × ℝ => f (a * q.1, q.2)) (hf.comp (by fun_prop)).aemeasurable,
    lintegral_prod f hf.aemeasurable]
  set g : ℝ → ℝ≥0∞ := fun r => ∫⁻ θ, f (r, θ) ∂(volume.restrict (Ioo 0 ω))
  have hg : Measurable g := hf.lintegral_prod_right'
  show ∫⁻ r, g (a * r) ∂(volume.restrict (Ioi 0)) = _ * ∫⁻ r, g r ∂(volume.restrict (Ioi 0))
  rw [← lintegral_map hg (measurable_const_mul a)]
  have hmap : (volume.restrict (Ioi (0:ℝ))).map (a * ·) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ioi 0) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs,
      Measure.restrict_apply (measurable_const_mul a hs), Measure.smul_apply,
      Measure.restrict_apply hs, smul_eq_mul]
    have : (a * ·) ⁻¹' s ∩ Ioi 0 = (a * ·) ⁻¹' (s ∩ Ioi 0) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, mul_pos ha h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, pos_of_mul_pos_right h2 ha.le⟩
    rw [this, Real.volume_preimage_mul_left ha.ne', abs_of_pos (inv_pos.2 ha)]
  rw [hmap, lintegral_smul_measure]
  rfl

lemma fvn_k_scale (ω : ℝ) {H t r θ : ℝ} (hH : 0 < H) (ht : 0 < t) (hr : 0 ≤ r) :
    fvn_k ω (H * t) (√H * r, θ) = H⁻¹ * fvn_k ω t (r, θ) := by
  simp only [fvn_k, fva2e_g, fva_hpol]
  set L := fva_lam ω
  have e1 : (√H * r) ^ L = √H ^ L * r ^ L := Real.mul_rpow (Real.sqrt_nonneg _) hr
  have e2 : (H * t) ^ (-1 - L) = H ^ (-1 - L) * t ^ (-1 - L) := Real.mul_rpow hH.le ht.le
  have e3 : -(√H * r) ^ 2 / (2 * (H * t)) = -r ^ 2 / (2 * t) := by
    rw [mul_pow, Real.sq_sqrt hH.le]; field_simp
  have e4 : H ^ (-1 - L) * (√H ^ L * √H ^ L) = H⁻¹ := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.mul_self_sqrt hH.le,
      ← Real.rpow_add hH, show -1 - L + L = -1 by ring, Real.rpow_neg_one]
  rw [e1, e2, e3, ← e4]
  ring

lemma fvn_cart_smul (p c : ℝ) (q : ℝ × ℝ) : c • fvn_cart p q = fvn_cart p (c * q.1, q.2) := by
  simp only [fvn_cart, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

theorem fvn_entr_scale (ω : ℝ) (p : ℝ) {H t : ℝ} (hH : 0 < H) (ht : 0 < t) (G : ℝ × ℝ → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ q, ENNReal.ofReal (fvn_k ω (H * t) q * q.1) * G ((√H)⁻¹ • fvn_cart p q) ∂(fva2e_polar ω) =
      ∫⁻ q, ENNReal.ofReal (fvn_k ω t q * q.1) * G (fvn_cart p q) ∂(fva2e_polar ω) := by
  have hsH : 0 < √H := Real.sqrt_pos.2 hH
  set F : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (fvn_k ω (H * t) q * q.1) * G ((√H)⁻¹ • fvn_cart p q)
  have hF : Measurable F := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul (hG.comp ?_)
    · unfold fvn_k fva2e_g fva_hpol; fun_prop
    · exact (fvn_measurable_cart p).const_smul ((√H)⁻¹ : ℝ)
  have h := fvn_polar_scale ω (√H) hsH F hF
  have hinv : ENNReal.ofReal √H * ENNReal.ofReal (√H)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hsH.le, mul_inv_cancel₀ hsH.ne', ENNReal.ofReal_one]
  calc ∫⁻ q, F q ∂(fva2e_polar ω) = ENNReal.ofReal √H * ∫⁻ q, F (√H * q.1, q.2) ∂(fva2e_polar ω) := by
        rw [h, ← mul_assoc, hinv, one_mul]
    _ = ∫⁻ q, ENNReal.ofReal √H * F (√H * q.1, q.2) ∂(fva2e_polar ω) :=
        (lintegral_const_mul _ (hF.comp (by fun_prop))).symm
    _ = _ := by
        refine lintegral_congr_ae ((fva2e_polar_ae ω).mono fun q hq => ?_)
        have hq1 : 0 < q.1 := hq.1
        simp only [F]
        rw [fvn_k_scale ω hH ht hq1.le, fvn_cart_smul, show (√H)⁻¹ * (√H * q.1) = q.1 by
          field_simp, ← mul_assoc, ← ENNReal.ofReal_mul hsH.le]
        congr 2
        field_simp
        rw [Real.sq_sqrt hH.le]

/-! ## Window laws and the scaling theorem -/

lemma fvn_winlaw (hY : fvn_IsHProc p P' Z P Y) (hZm : Measurable Z) [SFinite P'] {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) {S : Set PathL} (hS : MeasurableSet S) :
    P ((fun ω => fvn_win t u (Y ω)) ⁻¹' S) = ∫⁻ q, ENNReal.ofReal (fvn_k (fva9_om p) t q * q.1) *
      fvn_Psi p P' Z u (fvn_cart p q) S ∂(fva2e_polar (fva9_om p)) := by
  have := hY.markov t ht u hu univ MeasurableSet.univ S hS
  rw [univ_inter, Measure.restrict_univ] at this
  rw [this]
  exact hY.entr t ht _ (fvn_measurable_Psi (p : ℝ) P' hZm u hS)

/-- **Lemma 11 (scale invariance).** `(H^{-1/2} Y(Ht))_t` has the same law as `Y`. -/
theorem fvn_scaling (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) [IsProbabilityMeasure P']
    [IsProbabilityMeasure P] (hZ : IsCorrBM P' p Z) (hY : fvn_IsHProc p P' Z P Y) {H : ℝ}
    (hH : 0 < H) : P.map (fun ω => fva2r_sc H (Y ω)) = P.map Y := by
  refine fvn_law_eq_of_win ((fva2r_continuous_sc H).measurable.comp hY.meas) hY.meas ?_ ?_ ?_
  · filter_upwards [hY.path] with ω hω v hv
    rw [fva2r_sc_apply, hω.1 _ (mul_nonpos_of_nonneg_of_nonpos hH.le hv), smul_zero]
  · filter_upwards [hY.path] with ω hω using hω.1
  intro t u ht hu S hS
  have hS' : MeasurableSet (fva2r_sc H ⁻¹' S) := (fva2r_continuous_sc H).measurable hS
  have e1 : (fun ω => fvn_win t u (fva2r_sc H (Y ω))) ⁻¹' S =
      (fun ω => fvn_win (H * t) (H * u) (Y ω)) ⁻¹' (fva2r_sc H ⁻¹' S) := by
    ext ω; simp only [mem_preimage, fvn_win_sc hH]
  rw [e1, fvn_winlaw hY hZ.1 (mul_pos hH ht) (mul_pos hH hu) hS',
    fvn_winlaw hY hZ.1 ht hu hS]
  rw [← fvn_entr_scale (fva9_om p) p hH ht _ (fvn_measurable_Psi (p : ℝ) P' hZ.1 u hS)]
  refine lintegral_congr_ae ((fva2e_polar_ae _).mono fun q hq => ?_)
  obtain ⟨h1, h2⟩ := fvn_cart_mem hp0 hp1 (p := (p : ℝ)) (q := q) hq.1 hq.2
  dsimp only
  rw [fvn_Psi_sc hp0 hp1 hZ hH hu h1 h2 hS]

end FV
