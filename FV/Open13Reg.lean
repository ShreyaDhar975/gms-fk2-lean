import FV.ConesExc
import FV.ConesNF

/-!
# FV: almost every unit-time rescaled excursion path is cone-regular (`fvn_ConeReg01`)

Backward cones: `fvg_ex_BM_S` / `fvg_ex_strict_of`. Forward cones: time reversal of Brownian
increments (`fva2r_isCorrBM_rev`) turns forward cones into backward cones.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- Forward strictness + non-return of forward cone intervals inside `(0,h)`. -/
def fvr_PF (h : ℝ) (w : PathL) : Prop :=
  ∀ s t, 0 < s → s < t → t < h → (∀ r ∈ Icc s t, w s ≤ w r) →
    (∀ u ∈ Ioo s t, (w s).1 < (w u).1 ∧ (w s).2 < (w u).2) ∧ w t ≠ w s

lemma fvr_BM_F (hWil : Imported.WilliamsReversal) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h : ℝ) : fvg_ex_BMas p h (fvr_PF h) := by
  intro Ω _ P _ Z hZ
  rcases le_or_gt h 0 with hh | hh
  · exact ae_of_all _ fun ω s t hs hst hth _ => absurd (hs.trans (hst.trans hth)) (not_lt.2 hh)
  have hR' := fva2r_isCorrBM_rev hZ hh.le
  filter_upwards [fva2d_cone_strict hWil hp0 hp1 hR', fva9_nonReturn hWK hRS P p hp0 hp1 _ hR']
    with ω h1 h2
  have hR : ∀ u, 0 ≤ u → u ≤ h → fva2r_revP h (Z ω) u = Z ω (h - u) - Z ω h := by
    intro u hu0 huT
    rw [fva2r_revP_apply, max_eq_left hu0, min_eq_left huT, max_eq_right huT]
    ext <;> simp <;> ring
  intro s t hs hst hth hc
  have e : ∀ r ∈ Icc s t, fvg_stop h (Z ω) r = Z ω r := fun r hr =>
    fvg_ex_stop_eq _ (by linarith [hr.1]) (by linarith [hr.2])
  have es := e s ⟨le_rfl, hst.le⟩
  have hc' : ∀ r ∈ Icc (h - t) (h - s),
      InCone (fva2r_revP h (Z ω)) (h - s) r := fun r hr => by
    have := hc (h - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [e (h - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩, es] at this
    rw [InCone, hR (h - s) (by linarith) (by linarith),
      hR r (by linarith [hr.1]) (by linarith [hr.2]), sub_sub_cancel]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right]
    exact Prod.le_def.1 this
  refine ⟨fun u hu => ?_, ?_⟩
  · have := h1 (h - t) (h - s) (by linarith) (by linarith) hc' (h - u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [hR (h - s) (by linarith) (by linarith), hR (h - u) (by linarith [hu.2])
      (by linarith [hu.1]), sub_sub_cancel, sub_sub_cancel] at this
    rw [e u ⟨hu.1.le, hu.2.le⟩, es]
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this
  · rw [e t ⟨hst.le, le_rfl⟩, es]
    intro heq
    refine h2 h (h - t) (h - s) (by linarith) (by linarith) (by linarith) ?_ hc'
    rw [hR (h - s) (by linarith) (by linarith), hR (h - t) (by linarith) (by linarith),
      sub_sub_cancel, sub_sub_cancel, heq]

lemma fvr_strict_of {f : fvx_E 2}
    (H : ∀ q h : ℚ, 0 < (q : ℝ) → 0 < (h : ℝ) → (q : ℝ) + h < 2 →
      fvr_PF h (fvg_post q h f)) :
    ∀ s t, 0 < s → s < t → t < 2 → (∀ r ∈ Icc s t, fvg_path f s ≤ fvg_path f r) →
      (∀ r ∈ Ioo s t, (fvg_path f s).1 < (fvg_path f r).1 ∧
        (fvg_path f s).2 < (fvg_path f r).2) ∧ fvg_path f t ≠ fvg_path f s := by
  intro s t hs hst ht hc
  obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn hs
  obtain ⟨h, hh1, hh2⟩ := exists_rat_btwn (show t - q < 2 - q by linarith)
  have e : ∀ x : ℝ, (q : ℝ) ≤ x → x ≤ t →
      fvg_post q h f (x - q) = fvg_path f x - fvg_path f q :=
    fun x h0 h1 => fvg_ex_post_eq' f h0 (by linarith)
  obtain ⟨h1, h2⟩ := H q h hq0 (by linarith) (by linarith) (s - q) (t - q) (by linarith)
    (by linarith) hh1 (fun r hr => by
      have hr' : r = (q + r) - q := by ring
      rw [hr', e (q + r) (by linarith [hr.1]) (by linarith [hr.2]), e s (by linarith) hst.le]
      exact sub_le_sub_right (hc _ ⟨by linarith [hr.1], by linarith [hr.2]⟩) _)
  refine ⟨fun r hr => ?_, fun heq => h2 ?_⟩
  · have := h1 (r - q) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [e s (by linarith) hst.le, e r (by linarith [hr.1]) hr.2.le] at this
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this
  · rw [e s (by linarith) hst.le, e t (by linarith) le_rfl, heq]

lemma fvr_smul_le {c : ℝ} (hc : 0 < c) (x y : ℝ × ℝ) : c • x ≤ c • y ↔ x ≤ y := by
  simp only [Prod.le_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_le_mul_iff_of_pos_left hc]

lemma fvr_smul_lt {c : ℝ} (hc : 0 < c) (x y : ℝ) : c • x < c • y ↔ x < y := by
  simp only [smul_eq_mul, mul_lt_mul_iff_of_pos_left hc]

theorem fvr_hreg (hSM : Imported.ExcStrongMarkovAC) (hWil : Imported.WilliamsReversal)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ) :
    ∀ᵐ f ∂μ, fvn_ConeReg01 (fvg_E1 f) := by
  filter_upwards [fvg_ex_winQ hSM hp0 hp1 hμ (fvg_ex_BM_S hWil hWK hRS hp0 hp1),
    fvg_ex_winQ hSM hp0 hp1 hμ (fvr_BM_F hWil hWK hRS hp0 hp1)] with f hB hF
  have hc := fvg_nf_c_pos
  have hne : ∀ x y : ℝ × ℝ, (√2)⁻¹ • x ≠ (√2)⁻¹ • y ↔ x ≠ y := fun x y =>
    (smul_right_injective _ hc.ne').ne_iff
  refine ⟨fun a b ha hab hb hcone => ?_, fun a b ha hab hb hcone => ?_⟩
  · simp only [fvg_E1_apply, fvr_smul_le hc, Prod.smul_fst, Prod.smul_snd, fvr_smul_lt hc,
      hne] at hcone ⊢
    obtain ⟨h1, h2⟩ := fvr_strict_of hF (2 * a) (2 * b) (by linarith) (by linarith)
      (by linarith) (fun r hr => by
        have := hcone (r / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rwa [mul_div_cancel₀ _ two_ne_zero] at this)
    exact ⟨fun s hs => h1 (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, h2⟩
  · simp only [fvg_E1_apply, fvr_smul_le hc, Prod.smul_fst, Prod.smul_snd, fvr_smul_lt hc,
      hne] at hcone ⊢
    obtain ⟨h1, h2⟩ := fvg_ex_strict_of hB (2 * a) (2 * b) (by linarith) (by linarith)
      (by linarith) (fun r hr => by
        have := hcone (r / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rwa [mul_div_cancel₀ _ two_ne_zero] at this)
    exact ⟨fun s hs => h1 (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, h2⟩

end FV
