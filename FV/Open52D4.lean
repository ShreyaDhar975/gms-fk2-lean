import FV.Open52D1

/-!
# FV §14–15 (`fvq_StmtPos`), part 1: positivity of the cutoff kernel

* `fvqd_smallBall`: (from the support theorem `GMS.Imported.BMSupport`) four independent standard
  Brownian motions are simultaneously uniformly `δ`-small on `[0,S]` with positive probability.
* `fvqd_Q_maxV_le`: deterministically, if the four driving motions are `δ`-small on `[0,s]`, then
  `V ≤ max(v,0) + Kδ` along `Q_{s,v}`.
* `fvqd_gcut_pos`: `g_a(s,v) > 0` for `s > 0`, `0 < a`, `v < a`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.PS

lemma fvqd_Lmap_small {a b r : ℝ} (h : ‖Lmap (a, b)‖ < r) : |a| < 2 * r ∧ |b| < 2 * r := by
  simp only [Lmap, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_lt] at h1 h2 ⊢
  rw [abs_lt]
  constructor <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Small-ball positivity** for four independent standard Brownian motions. -/
lemma fvqd_smallBall (hBMS : GMS.Imported.BMSupport) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Fin 4 → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P) (S δ : ℝ) (hδ : 0 < δ) :
    0 < P {ω | ∀ i, ∀ u : ℝ≥0, (u : ℝ) ≤ S → |W i u ω| < δ} := by
  have hα := alpha_pos hp0 hp1
  set T : ℝ := |S| / Sheffield.alpha p + |S| + 1
  have hT0 : 0 ≤ T := by positivity
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT0⟩
  have hpos := hBMS P W hW hWind p hp1 T h0 0 rfl (δ / 2) (half_pos hδ)
  refine hpos.trans_le (measure_mono_ae ?_)
  have hz : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 := ae_all_iff.2 fun i => (hW i).eval_zero_ae_eq_zero
  filter_upwards [ae_Zlimit_eq_ZB W hW p, hz] with ω hZ hz0 hd
  change dist (Zlimit W p T ω) 0 < δ / 2 at hd
  show ∀ i, ∀ u : ℝ≥0, (u : ℝ) ≤ S → |W i u ω| < δ
  have hpt : ∀ t (ht : t ∈ Icc (-T) T), ‖ZB W p ω t‖ < δ / 2 := fun t ht => by
    rw [← hZ T ⟨t, ht⟩]
    have := ContinuousMap.dist_apply_le_dist (f := Zlimit W p T ω) (g := 0) ⟨t, ht⟩
    rw [← dist_zero_right]
    exact this.trans_lt hd
  intro i u hu
  have hu' : (u : ℝ) ≤ |S| := hu.trans (le_abs_self S)
  have hu0 : (0 : ℝ) ≤ u := u.2
  have huT : (u : ℝ) ≤ T := by
    have : 0 ≤ |S| / Sheffield.alpha p := by positivity
    linarith
  have huaT : (u : ℝ) / Sheffield.alpha p ≤ T := by
    have : (u : ℝ) / Sheffield.alpha p ≤ |S| / Sheffield.alpha p := div_le_div_of_nonneg_right hu' hα.le
    linarith [abs_nonneg S]
  have hua0 : 0 ≤ (u : ℝ) / Sheffield.alpha p := by positivity
  have hαu : (Sheffield.alpha p * ((u : ℝ) / Sheffield.alpha p)).toNNReal = u := by
    rw [mul_div_cancel₀ _ hα.ne', Real.toNNReal_coe]
  have hδ2 : 2 * (δ / 2) = δ := by ring
  fin_cases i
  · have h := hpt _ ⟨by linarith, huaT⟩
    simp only [ZB, if_pos hua0, hαu] at h
    have := (fvqd_Lmap_small h).1; rw [hδ2] at this; exact this
  · have h := hpt _ ⟨by linarith, huT⟩
    simp only [ZB, if_pos hu0, Real.toNNReal_coe] at h
    have := (fvqd_Lmap_small h).2; rw [hδ2] at this; exact this
  · rcases eq_or_lt_of_le hu0 with hu00 | hu00
    · have : u = 0 := NNReal.eq hu00.symm
      simp only [Fin.reduceFinMk, Fin.isValue, this, hz0 2, abs_zero]; exact hδ
    · have hneg : ¬ (0 ≤ -((u : ℝ) / Sheffield.alpha p)) := by
        push Not; have : 0 < (u : ℝ) / Sheffield.alpha p := by positivity
        linarith
      have h := hpt (-((u : ℝ) / Sheffield.alpha p)) ⟨by linarith, by linarith⟩
      simp only [ZB, if_neg hneg, neg_neg, hαu] at h
      have := (fvqd_Lmap_small h).1; rw [hδ2] at this; exact this
  · rcases eq_or_lt_of_le hu0 with hu00 | hu00
    · have : u = 0 := NNReal.eq hu00.symm
      simp only [Fin.reduceFinMk, Fin.isValue, this, hz0 3, abs_zero]; exact hδ
    · have hneg : ¬ (0 ≤ -(u : ℝ)) := by push Not; linarith
      have h := hpt (-(u : ℝ)) ⟨by linarith, by linarith⟩
      simp only [ZB, if_neg hneg, neg_neg, Real.toNNReal_coe] at h
      have := (fvqd_Lmap_small h).2; rw [hδ2] at this; exact this

/-- Deterministic bound on `V` along `Q_{s,v}` when the driving motions are small. -/
lemma fvqd_Q_V_le {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type*} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {ω : Ω} {s δ : ℝ} (hs : 0 < s)
    (hsm : ∀ i, ∀ u : ℝ≥0, (u : ℝ) ≤ s → |W i u ω| < δ) (v u : ℝ) :
    (fvb_Q p W s v ω u).2 ≤ max v 0 + 2 * δ * (cJL p * √(sig2 p) + √(sigt2 p)) := by
  set c := fvb_cl s u
  have hc := fvb_cl_mem hs.le u
  have hcs : c / s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hc.1 hs.le, (div_le_one hs).2 hc.2⟩
  have hbr : ∀ i, |fvb_br (W i) s ω u| ≤ 2 * δ := fun i => by
    have h1 := hsm i c.toNNReal (by rw [Real.coe_toNNReal _ hc.1]; exact hc.2)
    have h2 := hsm i s.toNNReal (by rw [Real.coe_toNNReal _ hs.le])
    unfold fvb_br
    have h3 : |c / s * W i s.toNNReal ω| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hcs.1]
      nlinarith [abs_nonneg (W i s.toNNReal ω), hcs.2]
    calc |W i c.toNNReal ω - c / s * W i s.toNNReal ω|
        ≤ |W i c.toNNReal ω| + |c / s * W i s.toNNReal ω| := abs_sub _ _
      _ ≤ 2 * δ := by linarith
  have hsig := Real.sqrt_nonneg (sig2 p)
  have hsigt := Real.sqrt_nonneg (sigt2 p)
  have hcJ := cJL_pos hp0 hp1
  set A := 1 - c / s + √(sig2 p) * fvb_br (W 0) s ω u
  have hR : A ≤ fvb_R p W s ω u := by
    unfold fvb_R
    refine (le_abs_self A).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (√(sig2 p) * fvb_br (W 1) s ω u),
      sq_nonneg (√(sig2 p) * fvb_br (W 2) s ω u)]
  have hA : 1 - c / s - √(sig2 p) * (2 * δ) ≤ A := by
    have := abs_le.1 (hbr 0)
    have : -(√(sig2 p) * (2 * δ)) ≤ √(sig2 p) * fvb_br (W 0) s ω u := by nlinarith
    simp only [A]; linarith
  have h3 : √(sigt2 p) * fvb_br (W 3) s ω u ≤ √(sigt2 p) * (2 * δ) :=
    mul_le_mul_of_nonneg_left (abs_le.1 (hbr 3)).2 hsigt
  have hvl : v * (c / s) ≤ max v 0 := by
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv]; nlinarith [hcs.2]
    · rw [max_eq_right hv]; nlinarith [hcs.1]
  show cJL p * (1 - fvb_R p W s ω u) + ((v - cJL p) * (c / s) + √(sigt2 p) * fvb_br (W 3) s ω u)
    ≤ _
  have : cJL p * (1 - fvb_R p W s ω u) ≤ cJL p * (c / s + √(sig2 p) * (2 * δ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcJ.le
  nlinarith

/-- **`Q_{s,v}[max V ≤ a] > 0`** for `s > 0`, `0 < a`, `v < a`. -/
lemma fvqd_Q_pos (hBMS : GMS.Imported.BMSupport) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Fin 4 → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P) {a s v : ℝ} (hs : 0 < s) (hva : v < a)
    (ha : 0 < a) : 0 < P {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ a} := by
  set K := cJL p * √(sig2 p) + √(sigt2 p)
  have hK : 0 ≤ K := by have := cJL_pos hp0 hp1; positivity
  have hm : 0 < a - max v 0 := by rw [sub_pos]; exact max_lt hva ha
  set δ := (a - max v 0) / (2 * K + 1)
  have hδ : 0 < δ := by positivity
  have hδK : 2 * δ * K ≤ a - max v 0 := by
    have : δ * (2 * K + 1) = a - max v 0 := by simp only [δ]; field_simp
    nlinarith
  refine (fvqd_smallBall hBMS hp0 hp1 hW hWind s δ hδ).trans_le (measure_mono fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω ⊢
  unfold fvb_maxV
  refine csSup_le ((nonempty_Icc.2 hs.le).image _) ?_
  rintro _ ⟨u, -, rfl⟩
  have := fvqd_Q_V_le hp0 hp1 hs hω v u
  linarith

/-- **Positivity of the cutoff kernel.** -/
theorem fvqd_gcut_pos (hBMS : GMS.Imported.BMSupport) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Fin 4 → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P) {a s v : ℝ} (hs : 0 < s) (hva : v < a)
    (ha : 0 < a) : 0 < fvb_gcut p P W a (s, v) := by
  unfold fvb_gcut
  rw [if_pos hs]
  have h1 := fvb_gJL_pos hp0 hp1 hs v
  have h2 := ENNReal.toReal_pos (fvqd_Q_pos hBMS hp0 hp1 hW hWind hs hva ha).ne'
    (measure_ne_top P _)
  positivity

lemma fvqd_gcut_nonneg {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : Fin 4 → ℝ≥0 → Ω → ℝ) (a : ℝ)
    (z : ℝ × ℝ) : 0 ≤ fvb_gcut p P W a z := by
  unfold fvb_gcut
  split_ifs
  · have := gJL_nonneg hp0 hp1 z; positivity
  · exact le_rfl

end FV
