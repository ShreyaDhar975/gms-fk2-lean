import FV.Open52AS
import FV.ExcExistPath
import FV.BulkMain

/-!
# FV §15: Brownian scaling + time reversal of the correlated quadrant excursion law

**`fvqg_scale`.** If `E` is the correlated quadrant excursion law of duration one, then
`E ∘ fvf_Φ⁻¹` (`fvf_Φ w (t) = √2 w(1 - t/2)`) is the correlated quadrant excursion law of
duration two. No premise.

Proof.
* `fvqg_excLaw_scale`: scaling of the finite-dimensional excursion laws,
  `(excLaw ω T τ) ∘ (z ↦ s z)⁻¹ = excLaw ω (s²T) (s²τ)` (change of variables `r ↦ s r` on the
  polar product measure, which scales it by `s^{-(j+1)}`, and the pointwise density identity
  `fvqg_excj_scale`);
* time reversal of the fdds: `fvy_fdd_rev` (pure fdd statement, no premise);
* the whitening map is linear (`fvqa_whiteH_smul`), so it commutes with `fvf_Φ`.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

/-- Radial scaling `(r, θ) ↦ (s r, θ)` in every coordinate. -/
def fvqg_Sc (s : ℝ) (j : ℕ) (z : Fin (j + 1) → ℝ × ℝ) : Fin (j + 1) → ℝ × ℝ :=
  fun i => (s * (z i).1, (z i).2)

lemma fvqg_Sc_measurable (s : ℝ) (j : ℕ) : Measurable (fvqg_Sc s j) := by
  unfold fvqg_Sc
  refine Measurable.of_eval fun i => ?_
  have h := measurable_pi_apply (X := fun _ : Fin (j + 1) => ℝ × ℝ) i
  exact (measurable_const.mul (measurable_fst.comp h)).prodMk (measurable_snd.comp h)

lemma fvqg_Sc_Sc {s : ℝ} (hs : s ≠ 0) (j : ℕ) (z : Fin (j + 1) → ℝ × ℝ) :
    fvqg_Sc s j (fvqg_Sc s⁻¹ j z) = z := by
  funext i; simp only [fvqg_Sc]; rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

lemma fvqg_pi_map (ω : ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (fvx_pi ω j).map (fvqg_Sc s⁻¹ j) = (ENNReal.ofReal s) ^ (j + 1) • fvx_pi ω j := by
  have hr : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have : fvqg_Sc s⁻¹ j = fvqa_Phi s j ∘ (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) := by
    funext z i; simp [fvqg_Sc, fvqa_Phi]
  rw [this, ← Measure.map_map (fvqa_Phi_measurable s j) hr, fvy_pi_rev, fvqa_pi_map ω hs j]

lemma fvqg_mul_rpow {s : ℝ} (hs : 0 < s) (r y : ℝ) : (s * r) ^ y = s ^ y * r ^ y := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hs h), Real.rpow_def_of_neg h,
      Real.rpow_def_of_pos hs, Real.log_mul hs.ne' h.ne, add_mul, Real.exp_add]; ring
  · subst h
    by_cases hy : y = 0
    · simp [hy]
    · simp [Real.zero_rpow hy]
  · exact Real.mul_rpow hs.le h.le

lemma fvqg_qpol (ω : ℝ) {s : ℝ} (hs : 0 < s) (t r θ r' φ : ℝ) :
    fva_qpol ω (s ^ 2 * t) (s * r) θ (s * r') φ = (s ^ 2)⁻¹ * fva_qpol ω t r θ r' φ := by
  have h := fvqa_qpol_scale ω (lam := (s ^ 2)⁻¹) (by positivity) t r θ r' φ
  rwa [Real.sqrt_inv, Real.sqrt_sq hs.le, inv_inv, div_inv_eq_mul, mul_comm t] at h

lemma fvqg_mid (ω : ℝ) {s : ℝ} (hs : 0 < s) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (z : Fin (j + 1) → ℝ × ℝ) :
    fva2b_mid ω (fun i => s ^ 2 * τ i) (fvqg_Sc s j z) = ((s ^ 2)⁻¹) ^ j * fva2b_mid ω τ z := by
  unfold fva2b_mid
  rw [show ((s ^ 2)⁻¹) ^ j = ∏ _k : Fin j, (s ^ 2)⁻¹ by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [fvqg_Sc]
  rw [← mul_sub, fvqg_qpol ω hs]

lemma fvqg_key {s L : ℝ} (hs : 0 < s) (j : ℕ) :
    (s ^ 2) ^ (1 + L) * (s ^ 2) ^ (-1 - L) * (s ^ 2) ^ (-1 - L) * s ^ L * s ^ L *
      ((s ^ 2)⁻¹) ^ j * s ^ (j + 1) * s ^ (j + 1) = 1 := by
  have h2 : (0 : ℝ) < s ^ 2 := by positivity
  have e1 : (s ^ 2) ^ (1 + L) * (s ^ 2) ^ (-1 - L) = 1 := by
    rw [← Real.rpow_add h2, show 1 + L + (-1 - L) = 0 by ring, Real.rpow_zero]
  have e2 : s ^ L * s ^ L = (s ^ 2) ^ L := by rw [← Real.mul_rpow hs.le hs.le, sq]
  have e3 : (s ^ 2) ^ (-1 - L) * (s ^ 2) ^ L = (s ^ 2)⁻¹ := by
    rw [← Real.rpow_add h2, show -1 - L + L = -1 by ring, Real.rpow_neg_one]
  rw [mul_assoc ((s ^ 2) ^ (1 + L) * (s ^ 2) ^ (-1 - L) * (s ^ 2) ^ (-1 - L)) (s ^ L),
    e2, e1, one_mul, e3]
  have e4 : s ^ (j + 1) * s ^ (j + 1) = (s ^ 2) ^ (j + 1) := by rw [← mul_pow, sq]
  rw [mul_assoc _ (s ^ (j + 1)), e4, ← pow_succ', ← mul_pow, inv_mul_cancel₀ h2.ne', one_pow]

/-- Pointwise scaling of the excursion density (with area weights). -/
lemma fvqg_excj_scale (ω T : ℝ) {s : ℝ} (hs : 0 < s) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (hT : 0 < T) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T) (z : Fin (j + 1) → ℝ × ℝ) :
    fvx_excj ω (s ^ 2 * T) (fun i => s ^ 2 * τ i) (fvqg_Sc s j z) * s ^ (j + 1) =
      fvx_excj ω T τ z := by
  have hd : 0 < T - τ (Fin.last j) := by linarith
  have h2 : (0 : ℝ) < s ^ 2 := by positivity
  unfold fvx_excj fva2b_exc
  rw [fvqg_mid ω hs]
  have hP : ∏ i, (fvqg_Sc s j z i).1 = s ^ (j + 1) * ∏ i, (z i).1 := by
    simp only [fvqg_Sc]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hP]
  simp only [fvqg_Sc, fva_hpol]
  rw [← mul_sub, Real.mul_rpow h2.le hT.le, Real.mul_rpow h2.le hτ0.le,
    Real.mul_rpow h2.le hd.le, fvqg_mul_rpow hs, fvqg_mul_rpow hs]
  have hexp : -(s * (z 0).1) ^ 2 / (2 * (s ^ 2 * τ 0)) -
      (s * (z (Fin.last j)).1) ^ 2 / (2 * (s ^ 2 * (T - τ (Fin.last j)))) =
      -(z 0).1 ^ 2 / (2 * τ 0) - (z (Fin.last j)).1 ^ 2 / (2 * (T - τ (Fin.last j))) := by
    field_simp
  rw [hexp]
  have hk := fvqg_key (L := fva_lam ω) hs j
  linear_combination (fva_cw ω * T ^ (1 + fva_lam ω) * τ 0 ^ (-1 - fva_lam ω) *
    (T - τ (Fin.last j)) ^ (-1 - fva_lam ω) *
    ((z 0).1 ^ fva_lam ω * sin (fva_lam ω * (z 0).2)) *
    ((z (Fin.last j)).1 ^ fva_lam ω * sin (fva_lam ω * (z (Fin.last j)).2)) *
    exp (-(z 0).1 ^ 2 / (2 * τ 0) - (z (Fin.last j)).1 ^ 2 / (2 * (T - τ (Fin.last j)))) *
    fva2b_mid ω τ z * ∏ i, (z i).1) * hk

/-- Scaling of the polar excursion law. -/
lemma fvqg_excPolar_scale (ω T : ℝ) {s : ℝ} (hs : 0 < s) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (hT : 0 < T) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T) :
    (fvx_excPolar ω T τ).map (fvqg_Sc s j) =
      fvx_excPolar ω (s ^ 2 * T) (fun i => s ^ 2 * τ i) := by
  ext A hA
  have hm := fvqg_Sc_measurable s j
  have hmi := fvqg_Sc_measurable s⁻¹ j
  rw [Measure.map_apply hm hA, fvx_excPolar, fvx_excPolar, withDensity_apply _ (hm hA),
    withDensity_apply _ hA]
  set c : ℝ≥0∞ := ENNReal.ofReal s ^ (j + 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hs).ne'
  have hct : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine (ENNReal.mul_right_inj hc0 hct).1 ?_
  conv_lhs => rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul,
    ← fvqg_pi_map ω hs j, setLIntegral_map (hm hA)
      (fvx_excj_measurable ω T τ).ennreal_ofReal hmi]
  have hpre : fvqg_Sc s⁻¹ j ⁻¹' (fvqg_Sc s j ⁻¹' A) = A := by
    ext y; simp only [mem_preimage, fvqg_Sc_Sc hs.ne']
  rw [hpre, ← lintegral_const_mul _ (fvx_excj_measurable _ _ _).ennreal_ofReal]
  refine setLIntegral_congr_fun hA (fun y _ => ?_)
  have h := fvqg_excj_scale ω T hs τ hT hτ0 hτT (fvqg_Sc s⁻¹ j y)
  rw [fvqg_Sc_Sc hs.ne'] at h
  rw [← h, ENNReal.ofReal_mul' (pow_nonneg hs.le _), ENNReal.ofReal_pow hs.le, mul_comm]

/-- **Scaling of the finite-dimensional excursion laws** (Cartesian). -/
theorem fvqg_excLaw_scale (ω T : ℝ) {s : ℝ} (hs : 0 < s) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (hT : 0 < T) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T) :
    (fvx_excLaw ω T τ).map (fun z i => s • z i) =
      fvx_excLaw ω (s ^ 2 * T) (fun i => s ^ 2 * τ i) := by
  have hp : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => polarCoord.symm (z i)) :=
    Measurable.of_eval fun i => fvx_polarSymm_measurable.comp (measurable_pi_apply _)
  have hsm : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => s • z i) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).const_smul s
  unfold fvx_excLaw
  rw [Measure.map_map hsm hp, ← fvqg_excPolar_scale ω T hs τ hT hτ0 hτT,
    Measure.map_map hp (fvqg_Sc_measurable s j)]
  congr 1
  funext z i
  simp only [Function.comp, fvqg_Sc]
  exact (fvqa_polarSymm_smul s (z i)).symm

lemma fvqg_ev_Φ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (w : fvx_E 1) :
    fvx_ev two_pos t (fvf_Φ w) = Real.sqrt 2 • fvx_ev one_pos (1 - t / 2) w := by
  have h1 : 1 - t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [fvx_ev, fvf_Φ, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    projIcc_of_mem _ ht, projIcc_of_mem _ h1]
  rfl

lemma fvqg_Φ_comm (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (w : fvx_E 1) :
    fvx_Φ (fvx_whiteH p hp0 hp1) 2 (fvf_Φ w) = fvf_Φ (fvx_Φ (fvx_whiteH p hp0 hp1) 1 w) := by
  ext t <;> simp only [fvx_Φ, fvf_Φ, ContinuousMap.comp_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, fvqa_whiteH_smul]

/-- **Brownian scaling + time reversal of the correlated quadrant excursion law.** -/
theorem fvqg_scale (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∀ E : Measure (fvx_E 1), IsProbabilityMeasure E → fvt_IsE p hp0 hp1 E →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (E.map fvf_Φ) := by
  intro E _ hE
  set e := fvx_whiteH p hp0 hp1
  have hE' : fvx_IsExc (fvx_omega p) 1 one_pos (E.map (fvx_Φ e 1)) := hE
  set μ := E.map (fvx_Φ e 1)
  have hcomm : (E.map fvf_Φ).map (fvx_Φ e 2) = μ.map fvf_Φ := by
    rw [Measure.map_map (fvx_Φ_continuous e 2).measurable fvf_Φ_continuous.measurable,
      Measure.map_map fvf_Φ_continuous.measurable (fvx_Φ_continuous e 1).measurable]
    congr 1
    funext w
    exact fvqg_Φ_comm p hp0 hp1 w
  unfold fvx_IsExcD
  rw [hcomm]
  refine ⟨?_, ?_⟩
  · have hms : MeasurableSet {f : fvx_E 2 | fvx_ev two_pos 0 f = 0 ∧ fvx_ev two_pos 2 f = 0} :=
      (measurableSet_eq_fun (fvx_ev_measurable _ _) measurable_const).inter
        (measurableSet_eq_fun (fvx_ev_measurable _ _) measurable_const)
    rw [ae_map_iff fvf_Φ_continuous.aemeasurable hms]
    filter_upwards [hE'.1] with w hw
    rw [fvqg_ev_Φ ⟨le_rfl, by norm_num⟩, fvqg_ev_Φ ⟨by norm_num, le_rfl⟩]
    norm_num [hw.1, hw.2]
  · intro j τ hτ hτ0 hτT
    have hτI : ∀ i, τ i ∈ Icc (0 : ℝ) 2 := fun i =>
      ⟨hτ0.le.trans (hτ.monotone (Fin.zero_le i)),
        ((hτ.monotone (Fin.le_last i)).trans hτT.le)⟩
    have hm1 : Measurable (fun (f : fvx_E 2) i => fvx_ev two_pos (τ i) f) :=
      Measurable.of_eval fun i => fvx_ev_measurable _ _
    have hm2 : Measurable (fun (w : fvx_E 1) i => fvx_ev one_pos (1 - τ i / 2) w) :=
      Measurable.of_eval fun i => fvx_ev_measurable _ _
    have hsm : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => Real.sqrt 2 • z i) :=
      Measurable.of_eval fun i =>
        (continuous_const_smul (Real.sqrt 2)).measurable.comp (measurable_pi_apply i)
    rw [Measure.map_map hm1 fvf_Φ_continuous.measurable]
    have hfun : (fun (f : fvx_E 2) i => fvx_ev two_pos (τ i) f) ∘ fvf_Φ =
        (fun (z : Fin (j + 1) → ℝ × ℝ) i => Real.sqrt 2 • z i) ∘
          (fun (w : fvx_E 1) i => fvx_ev one_pos (1 - τ i / 2) w) := by
      funext w i
      exact fvqg_ev_Φ (hτI i) w
    rw [hfun, ← Measure.map_map hsm hm2]
    have hσ : StrictMono fun i => τ i / 2 := fun a b h => by
      have := hτ h; dsimp only; linarith
    rw [fvy_fdd_rev (fvx_omega p) 1 μ (fun w t => fvx_ev one_pos t w)
      (fun t => fvx_ev_measurable _ t) hE'.2 j (fun i => τ i / 2) hσ
      (by linarith) (by linarith)]
    rw [fvqg_excLaw_scale _ 1 (Real.sqrt_pos.2 two_pos) _ one_pos (by linarith)
      (by linarith)]
    rw [Real.sq_sqrt zero_le_two]
    -- `2 * 1 = 2`, `2 * (τ i / 2) = τ i`
    congr 1
    · norm_num
    · funext i; ring

end FV
