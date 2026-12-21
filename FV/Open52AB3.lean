import FV.Open52AB2
import FV.Open52Defs

/-!
# FV §15, `fvq_StmtBridge`, part 3: coordinates and the killed bridge kernel

* `fvqa_polar_white`: Mathlib polar coordinates of the whitened point agree with the
  arccos-polar coordinates `fvn_pol` on the quadrant.
* `fvqa_KD_cart`: the quadrant bridge kernel `fvx_KD` with end point `fvn_cart q` as an integral
  against the wedge bridge density `fvx_brj` in polar coordinates.
* measurability, bound, positivity and linearity of `fvx_KD` on `D × D`;
* `fvqa_pi_snoc`, `fvqa_chainE_snoc`: splitting off the last point.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## Splitting off the last point -/

lemma fvqa_pi_snoc (ω : ℝ) (n : ℕ) (φ : (Fin (n + 2) → ℝ × ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂(fvx_pi ω (n + 1)) =
      ∫⁻ q, ∫⁻ z', φ (Fin.snoc z' q) ∂(fvx_pi ω n) ∂(fva2e_polar ω) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => fva2e_polar ω)
    (Fin.last (n + 1))
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ × ℝ) (Fin.last (n + 1))
  have hF : ∀ z, φ z = φ (e.symm (e z)) := fun z => by rw [e.symm_apply_apply]
  rw [lintegral_congr hF, hmp.lintegral_comp_emb e.measurableEmbedding (fun x => φ (e.symm x))]
  have hsymm : ∀ x : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ), e.symm x = Fin.snoc x.2 x.1 := by
    intro x; simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [lintegral_congr (fun x => congrArg φ (hsymm x))]
  have hm : Measurable fun x : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) =>
      (Fin.snoc x.2 x.1 : Fin (n + 2) → ℝ × ℝ) := by
    have : (fun x : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) => (Fin.snoc x.2 x.1 : Fin (n + 2) → ℝ × ℝ))
        = fun x => e.symm x := funext fun x => (hsymm x).symm
    rw [this]; exact e.symm.measurable
  exact lintegral_prod (fun x : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) => φ (Fin.snoc x.2 x.1))
    (hφ.comp hm).aemeasurable

lemma fvqa_strictMono_snoc {j : ℕ} {τ : Fin (j + 1) → ℝ} (hτ : StrictMono τ) {T : ℝ}
    (hT : τ (Fin.last j) < T) : StrictMono (Fin.snoc τ T : Fin (j + 2) → ℝ) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa [Fin.succ_last] using hT
  · rw [Fin.succ_castSucc]
    simp only [Fin.snoc_castSucc]
    exact hτ Fin.castSucc_lt_succ

lemma fvqa_chainE_snoc (ω : ℝ) (h : ℝ × ℝ → ℝ≥0∞) {j : ℕ} (τ : Fin (j + 1) → ℝ) (T : ℝ)
    (tl : ℝ × ℝ → ℝ≥0∞) (z' : Fin (j + 1) → ℝ × ℝ) (q : ℝ × ℝ) :
    fvx_chainE ω h (Fin.snoc τ T : Fin (j + 2) → ℝ) tl (Fin.snoc z' q) =
      h (z' 0) * fvx_midE ω τ z' * fvx_Q ω (T - τ (Fin.last j)) (z' (Fin.last j)) q * tl q *
        (∏ i, fvx_wt (z' i)) * fvx_wt q := by
  unfold fvx_chainE fvx_midE
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i => fvx_wt _)]
  have h0 : (Fin.snoc z' q : Fin (j + 2) → ℝ × ℝ) 0 = z' 0 := by
    rw [show (0 : Fin (j + 2)) = (0 : Fin (j + 1)).castSucc from rfl, Fin.snoc_castSucc]
  simp only [h0, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]
  ring

/-! ## Coordinates -/

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

lemma fvqa_polar_white {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    polarCoord (fvx_white p x) = fvn_pol p x := by
  rw [fvy_white_eq hp0 hp1]
  have hmem := fvn_pol_mem hp0 hp1 hx1 hx2
  set v := fva9_T p x with hv
  have hv2 : 0 < v.2 := div_pos hx2 (fva9_sig_pos hp0 hp1)
  suffices h : polarCoord.symm (fvn_pol p x) = v by
    rw [← h, fvx_polar_symm_W _ (fva9_om_lt hp0 hp1) hmem]
  set r := fva9_rad v with hr
  have hr0 : 0 < r := fva9_rad_T_pos hp0 hp1 x hx2
  have hr2 : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by rw [hr, fva9_rad, Real.sq_sqrt (by positivity)]
  have hle : |v.1 / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr0, div_le_one hr0]
    exact Real.abs_le_sqrt (by nlinarith)
  have hv1 : -1 ≤ v.1 / r ∧ v.1 / r ≤ 1 := abs_le.1 hle
  rw [polarCoord_symm_apply]
  simp only [fvn_pol, ← hv, ← hr, fva9_ang]
  ext
  · simp only; rw [Real.cos_arccos hv1.1 hv1.2]; field_simp
  · simp only
    rw [Real.sin_arccos, show 1 - (v.1 / r) ^ 2 = (v.2 / r) ^ 2 by field_simp; linarith,
      Real.sqrt_sq (div_pos hv2 hr0).le]
    field_simp

lemma fvqa_white_symm (q : ℝ × ℝ) :
    (fvx_whiteH p hp0 hp1).symm (polarCoord.symm q) = fvn_cart p q :=
  ((fvx_whiteH p hp0 hp1).symm_apply_eq).2 (fvy_white_cart hp0 hp1 q).symm

lemma fvqa_white_Wc {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) :
    fvx_whiteH p hp0 hp1 x ∈ fvx_Wc (fvx_omega p) :=
  (fvx_whiteH_quadrant p hp0 hp1 x).1 ⟨hx1, hx2⟩

/-! ## The quadrant bridge kernel -/

/-- Shorthand: the quadrant killed bridge kernel. -/
abbrev fvqa_KD {j : ℕ} (ρ : Fin (j + 1) → ℝ) (s₁ s₂ : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) → ℝ)
    (x y : ℝ × ℝ) : ℝ :=
  fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) ρ s₁ s₂ F x y

omit hp0 hp1 in
lemma fvqa_om_eq : fvx_omega (p : ℝ) = fva9_om p := rfl

lemma fvqa_KD_cart {j : ℕ} (ρ : Fin (j + 1) → ℝ) (s₁ s₂ : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) → ℝ)
    {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) {q : ℝ × ℝ} (hq : q ∈ fva2i_W (fva9_om p)) :
    fvqa_KD hp0 hp1 ρ s₁ s₂ F x (fvn_cart p q) =
      ∫ z, F (fun i => fvn_cart p (z i)) *
        fvx_brj (fva9_om p) ρ ((fvn_pol p x, q), (s₁, s₂)) z ∂(fvx_pi (fva9_om p) j) := by
  unfold fvqa_KD fvx_KD fvx_Kc
  have h1 : (fvx_whiteH p hp0 hp1) (fvn_cart p q) = polarCoord.symm q := fvy_white_cart hp0 hp1 q
  have h2 : polarCoord ((fvx_whiteH p hp0 hp1) x) = fvn_pol p x := fvqa_polar_white hp0 hp1 hx1 hx2
  rw [h1, h2, fvx_polar_symm_W _ (fva9_om_lt hp0 hp1) hq]
  simp only [fvqa_white_symm hp0 hp1, fvqa_om_eq]

lemma fvqa_KD_measurable {j : ℕ} (ρ : Fin (j + 1) → ℝ) (s₁ s₂ : ℝ)
    {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF : Measurable F) :
    Measurable fun xy : (ℝ × ℝ) × (ℝ × ℝ) => fvqa_KD hp0 hp1 ρ s₁ s₂ F xy.1 xy.2 := by
  have he : Measurable (fvx_whiteH p hp0 hp1) := (fvx_whiteH p hp0 hp1).continuous.measurable
  have hes : Measurable (fvx_whiteH p hp0 hp1).symm :=
    (fvx_whiteH p hp0 hp1).symm.continuous.measurable
  have hF' : Measurable (fun z : Fin (j + 1) → ℝ × ℝ =>
      F fun i => (fvx_whiteH p hp0 hp1).symm (z i)) :=
    hF.comp (Measurable.of_eval fun i => hes.comp (measurable_pi_apply i))
  have hK := fvx_Kc_measurable (fvx_omega p) ρ s₁ s₂ hF'
  have hw : Measurable fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((fvx_whiteH p hp0 hp1) xy.1, (fvx_whiteH p hp0 hp1) xy.2) :=
    (he.comp measurable_fst).prodMk (he.comp measurable_snd)
  have := hK.comp hw
  unfold fvqa_KD fvx_KD
  exact this

lemma fvqa_KD_bound (hCK : Imported.WedgeKernelCK) {j : ℕ} {ρ : Fin (j + 1) → ℝ}
    (hρ : StrictMono ρ) {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0) (h2 : ρ (Fin.last j) < s₂)
    {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} {C : ℝ} (hC : ∀ u, |F u| ≤ C) {x y : ℝ × ℝ}
    (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    |fvqa_KD hp0 hp1 ρ s₁ s₂ F x y| ≤ C :=
  fvx_Kc_bound hCK (fvx_omega p) (fva9_om_gt hp0 hp1) (fva9_om_lt hp0 hp1) ρ hρ s₁ s₂ h1 h2
    (fun z => hC _) _ _ (fvqa_white_Wc hp0 hp1 hx1 hx2) (fvqa_white_Wc hp0 hp1 hy1 hy2)

lemma fvqa_brj_facts (hCK : Imported.WedgeKernelCK) {j : ℕ} {ρ : Fin (j + 1) → ℝ}
    (hρ : StrictMono ρ) {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0) (h2 : ρ (Fin.last j) < s₂) {x y : ℝ × ℝ}
    (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    (∀ᵐ z ∂(fvx_pi (fvx_omega p) j), 0 ≤ fvx_brj (fvx_omega p) ρ
        ((polarCoord (fvx_whiteH p hp0 hp1 x), polarCoord (fvx_whiteH p hp0 hp1 y)), (s₁, s₂)) z) ∧
      Integrable (fvx_brj (fvx_omega p) ρ
        ((polarCoord (fvx_whiteH p hp0 hp1 x), polarCoord (fvx_whiteH p hp0 hp1 y)), (s₁, s₂)))
        (fvx_pi (fvx_omega p) j) :=
  let h := fvx_brj_mass hCK (fvx_omega p) (fva9_om_gt hp0 hp1) (fva9_om_lt hp0 hp1) ρ hρ _ _ s₁ s₂
    (fvqa_white_Wc hp0 hp1 hx1 hx2).2 (fvqa_white_Wc hp0 hp1 hy1 hy2).2 h1 h2
  ⟨h.1, h.2.1⟩

lemma fvqa_KD_nonneg (hCK : Imported.WedgeKernelCK) {j : ℕ} {ρ : Fin (j + 1) → ℝ}
    (hρ : StrictMono ρ) {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0) (h2 : ρ (Fin.last j) < s₂)
    {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF0 : ∀ u, 0 ≤ F u) {x y : ℝ × ℝ}
    (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    0 ≤ fvqa_KD hp0 hp1 ρ s₁ s₂ F x y := by
  have h := (fvqa_brj_facts hp0 hp1 hCK hρ h1 h2 hx1 hx2 hy1 hy2).1
  unfold fvqa_KD fvx_KD fvx_Kc
  exact integral_nonneg_of_ae (h.mono fun z hz => mul_nonneg (hF0 _) hz)

lemma fvqa_KD_sub (hCK : Imported.WedgeKernelCK) {j : ℕ} {ρ : Fin (j + 1) → ℝ}
    (hρ : StrictMono ρ) {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0) (h2 : ρ (Fin.last j) < s₂)
    {F G : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hFC : ∀ u, |F u| ≤ C) (hGC : ∀ u, |G u| ≤ C) {x y : ℝ × ℝ}
    (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hy1 : 0 < y.1) (hy2 : 0 < y.2) :
    fvqa_KD hp0 hp1 ρ s₁ s₂ (fun u => F u - G u) x y =
      fvqa_KD hp0 hp1 ρ s₁ s₂ F x y - fvqa_KD hp0 hp1 ρ s₁ s₂ G x y := by
  have h := (fvqa_brj_facts hp0 hp1 hCK hρ h1 h2 hx1 hx2 hy1 hy2).2
  have hes := (fvx_whiteH p hp0 hp1).symm.continuous.measurable
  have hm : Measurable fun z : Fin (j + 1) → ℝ × ℝ =>
      fun i => (fvx_whiteH p hp0 hp1).symm (polarCoord.symm (z i)) :=
    Measurable.of_eval fun i => hes.comp (fvx_polarSymm_measurable.comp (measurable_pi_apply i))
  unfold fvqa_KD fvx_KD fvx_Kc
  rw [← integral_sub]
  · congr 1; funext z; ring
  · exact h.bdd_mul (hF.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hFC _)
  · exact h.bdd_mul (hG.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hGC _)

end FV
