import FV.ExcExist

/-!
# Density of the excursion with respect to the `𝔥`-process on an initial segment (fdd level)

For the correlated quadrant excursion `μ` of duration `T` and the `𝔥`-process `Y` of Lemma 11,
for times `0 < τ₀ < ⋯ < τ_j = b < T`:
`μ(f(τ_i) ∈ S_i ∀ i) = E[∏ 1_{S_i}(Y(τ_i)) ρ_b(Y(b))]` with the bounded weight
`ρ_b(x) = T^{1+λ} (T-b)^{-1-λ} exp(-|A x|²/(2(T-b)))` (`fvr_rho`, `fvr_core`).

* `fvr_markov`, `fvr_fdd_Y`: multi-time law of `Y` with a terminal weight (iterated kernel form).
* `fvr_tele`: the `𝔥`-transform kernel telescopes into the killed kernel.
* `fvr_exc_box`: the excursion multi-time law in iterated kernel form.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## Generic facts on the iterated kernel integral -/

lemma fvr_R_const_mul (ω : ℝ) (K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞) (L : ℝ × ℝ → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : c ≠ ∞) :
    ∀ (j : ℕ) (u : Fin (j + 1) → ℝ) (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞) (q : ℝ × ℝ),
      fvy_R ω K (fun x => c * L x) j u f q = c * fvy_R ω K L j u f q
  | 0, u, f, q => by simp only [fvy_R_zero]; ring
  | j + 1, u, f, q => by
    simp only [fvy_R_succ]
    simp_rw [fvr_R_const_mul ω K L c hc j]
    rw [show (fun q' => K (Fin.tail u 0 - u 0) q q' * (c * fvy_R ω K L j (Fin.tail u) (Fin.tail f) q'))
      = fun q' => c * (K (Fin.tail u 0 - u 0) q q' * fvy_R ω K L j (Fin.tail u) (Fin.tail f) q') from
      funext fun _ => by ring, lintegral_const_mul' _ _ hc]
    ring

lemma fvr_R_congr (ω : ℝ) (K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞) {L L' : ℝ × ℝ → ℝ≥0∞}
    (hL : ∀ q ∈ fva2i_W ω, L q = L' q) :
    ∀ (j : ℕ) (u : Fin (j + 1) → ℝ) (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞) (q : ℝ × ℝ),
      q ∈ fva2i_W ω → fvy_R ω K L j u f q = fvy_R ω K L' j u f q
  | 0, u, f, q, hq => by simp only [fvy_R_zero, hL q hq]
  | j + 1, u, f, q, hq => by
    simp only [fvy_R_succ]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [fva2e_polar_ae ω] with q' hq'
    rw [fvr_R_congr ω K hL j _ _ q' hq']

/-- **Telescoping**: `R[q↑, L](q) 𝔥(q) = R[q, L 𝔥](q)`. -/
lemma fvr_tele (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (L : ℝ × ℝ → ℝ≥0∞) :
    ∀ (j : ℕ) (u : Fin (j + 1) → ℝ) (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞) (q : ℝ × ℝ),
      q ∈ fva2i_W ω →
      fvy_R ω (fvy_KY ω) L j u f q * ENNReal.ofReal (fva_hpol ω q.1 q.2) =
        fvy_R ω (fvy_KE ω) (fun x => L x * ENNReal.ofReal (fva_hpol ω x.1 x.2)) j u f q
  | 0, u, f, q, _ => by simp only [fvy_R_zero]; ring
  | j + 1, u, f, q, hq => by
    simp only [fvy_R_succ]
    rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [fva2e_polar_ae ω] with q' hq'
    rw [← fvr_tele ω hω1 hω2 L j _ _ q' hq']
    have hh := fva2b_hpol_pos ω hω1 hω2 q.1 q.2 hq.1 hq.2
    have hh' := fva2b_hpol_pos ω hω1 hω2 q'.1 q'.2 hq'.1 hq'.2
    have hq1 : 0 < q'.1 := hq'.1
    have key : fvy_KY ω (Fin.tail u 0 - u 0) q q' * ENNReal.ofReal (fva_hpol ω q.1 q.2) =
        fvy_KE ω (Fin.tail u 0 - u 0) q q' * ENNReal.ofReal (fva_hpol ω q'.1 q'.2) := by
      unfold fvy_KY fvy_KE fvx_Q fvx_wt fvn_qupP
      rw [← ENNReal.ofReal_mul' hh.le, mul_assoc (ENNReal.ofReal (fva_qpol _ _ _ _ _ _)),
        ← ENNReal.ofReal_mul hq1.le,
        ← ENNReal.ofReal_mul' (mul_nonneg hq1.le hh'.le)]
      congr 1
      field_simp
    calc fvy_KY ω (Fin.tail u 0 - u 0) q q' * fvy_R ω (fvy_KY ω) L j (Fin.tail u) (Fin.tail f) q' *
          ENNReal.ofReal (fva_hpol ω q.1 q.2)
        = (fvy_KY ω (Fin.tail u 0 - u 0) q q' * ENNReal.ofReal (fva_hpol ω q.1 q.2)) *
            fvy_R ω (fvy_KY ω) L j (Fin.tail u) (Fin.tail f) q' := by ring
      _ = _ := by rw [key]; ring

/-! ## Multi-time law of `Y` with a terminal weight -/

section markov

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

/-- The future function with terminal weight `L`. -/
def fvr_Phi (p : ℝ) (L : ℝ × ℝ → ℝ≥0∞) {j : ℕ} (u : Fin (j + 2) → ℝ)
    (S : Fin (j + 2) → Set (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ q', fvy_KY (fva9_om p) (Fin.tail u 0 - u 0) x q' *
    fvy_R (fva9_om p) (fvy_KY (fva9_om p)) L j (Fin.tail u) (fvy_fY p (Fin.tail S)) q'
      ∂(fva2e_polar (fva9_om p))

lemma fvr_Phi_measurable (p : ℝ) {L : ℝ × ℝ → ℝ≥0∞} (hL : Measurable L) {j : ℕ}
    (u : Fin (j + 2) → ℝ) {S : Fin (j + 2) → Set (ℝ × ℝ)} (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (fvr_Phi p L u S) :=
  Measurable.lintegral_prod_right' ((fvy_KY_measurable _ _).mul
    ((fvy_R_measurable _ (fvy_KY_measurable _) hL _ _ _
      (fvy_fY_measurable p (fun _ => hS _))).comp measurable_snd))

lemma fvr_R_succ_Y (p : ℝ) (L : ℝ × ℝ → ℝ≥0∞) {j : ℕ} (u : Fin (j + 2) → ℝ)
    (S : Fin (j + 2) → Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    fvy_R (fva9_om p) (fvy_KY (fva9_om p)) L (j + 1) u (fvy_fY p S) q =
      (S 0).indicator 1 (fvn_cart p q) * fvr_Phi p L u S q := rfl

include hp0 hp1 in
/-- **Markov induction with a terminal weight `ρ`.** -/
theorem fvr_markov (hY : fvn_IsHProc p P' Z P Y) {ρ : ℝ × ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∀ (j : ℕ) (u : Fin (j + 1) → ℝ), StrictMono u → ∀ ε, 0 < ε → ε < u 0 →
      ∀ B, MeasurableSet[fvn_germSigma Y ε] B →
      ∀ S : Fin (j + 1) → Set (ℝ × ℝ), (∀ i, MeasurableSet (S i)) →
        ∫⁻ ω in B, (∏ i, (S i).indicator 1 (Y ω (u i))) * ρ (Y ω (u (Fin.last j))) ∂P =
          ∫⁻ ω in B, ∫⁻ q, fvy_KY (fva9_om p) (u 0 - ε) (fvn_pol p (Y ω ε)) q *
            fvy_R (fva9_om p) (fvy_KY (fva9_om p)) (fun x => ρ (fvn_cart p x)) j u (fvy_fY p S) q
              ∂(fva2e_polar (fva9_om p)) ∂P := by
  intro j
  induction j with
  | zero =>
    intro u hu ε hε hεu B hB S hS
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, fvy_R_zero, fvy_fY, mul_one, fvy_KY]
    exact hY.trans ε (u 0) hε hεu B hB (fun y => (S 0).indicator 1 y * ρ y)
      ((measurable_one.indicator (hS 0)).mul hρ)
  | succ j ih =>
    intro u hu ε hε hεu B hB S hS
    have hu01 : u 0 < Fin.tail u 0 := hu (Fin.succ_pos 0)
    have hu0 : 0 < u 0 := lt_trans hε hεu
    have hE := fvy_germ_set (Y := Y) hu0 (hS 0)
    have hEm : MeasurableSet {ω | Y ω (u 0) ∈ S 0} := fvn_germSigma_le hY.meas _ _ hE
    have e1 : ∀ ω, (S 0).indicator 1 (Y ω (u 0)) =
        {ω | Y ω (u 0) ∈ S 0}.indicator (1 : Ω → ℝ≥0∞) ω := by
      intro ω; by_cases h : Y ω (u 0) ∈ S 0 <;> simp [h]
    have hlast : u (Fin.last (j + 1)) = Fin.tail u (Fin.last j) := rfl
    simp only [Fin.prod_univ_succ (n := j + 1), hlast, mul_assoc]
    simp_rw [e1]
    rw [fvy_lint_ind _ hEm, Measure.restrict_restrict hEm]
    have hB' : MeasurableSet[fvn_germSigma Y (u 0)] ({ω | Y ω (u 0) ∈ S 0} ∩ B) :=
      hE.inter (fvn_germSigma_mono Y hεu.le B hB)
    have h1 := ih (Fin.tail u) (hu.comp (Fin.strictMono_succ)) (u 0) hu0 hu01 _ hB' (Fin.tail S)
      (fun i => hS _)
    have h1' : ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0} ∩ B,
        (∏ i : Fin (j + 1), (S i.succ).indicator 1 (Y ω (u i.succ))) *
          ρ (Y ω (Fin.tail u (Fin.last j))) ∂P =
        ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0} ∩ B,
          fvr_Phi p (fun x => ρ (fvn_cart p x)) u S (fvn_pol p (Y ω (u 0))) ∂P := h1
    rw [h1', ← Measure.restrict_restrict hEm, ← fvy_lint_ind _ hEm]
    simp_rw [← e1]
    have hf : Measurable fun y => (S 0).indicator 1 y *
        fvr_Phi p (fun x => ρ (fvn_cart p x)) u S (fvn_pol p y) :=
      (measurable_one.indicator (hS 0)).mul ((fvr_Phi_measurable p (hρ.comp (fvn_measurable_cart p))
        u hS).comp (fvn_measurable_pol p))
    rw [hY.trans ε (u 0) hε hεu B hB _ hf]
    refine lintegral_congr fun ω => lintegral_congr_ae ?_
    filter_upwards [fvy_pol_cart_ae hp0 hp1 (fvr_Phi p (fun x => ρ (fvn_cart p x)) u S)] with q hq
    rw [fvr_R_succ_Y, ← hq]
    rfl

include hp0 hp1 in
/-- **Multi-time law of `Y` with a terminal weight.** -/
theorem fvr_fdd_Y (hY : fvn_IsHProc p P' Z P Y) {ρ : ℝ × ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (j : ℕ) (u : Fin (j + 1) → ℝ) (hu : StrictMono u)
    (hu0 : 0 < u 0) (S : Fin (j + 1) → Set (ℝ × ℝ)) (hS : ∀ i, MeasurableSet (S i)) :
    ∫⁻ ω, (∏ i, (S i).indicator 1 (Y ω (u i))) * ρ (Y ω (u (Fin.last j))) ∂P =
      ∫⁻ q, ENNReal.ofReal (fvn_k (fva9_om p) (u 0) q * q.1) *
        fvy_R (fva9_om p) (fvy_KY (fva9_om p)) (fun x => ρ (fvn_cart p x)) j u (fvy_fY p S) q
          ∂(fva2e_polar (fva9_om p)) := by
  cases j with
  | zero =>
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, fvy_R_zero, fvy_fY, mul_one]
    exact hY.entr (u 0) hu0 (fun y => (S 0).indicator 1 y * ρ y)
      ((measurable_one.indicator (hS 0)).mul hρ)
  | succ j =>
    have hu01 : u 0 < Fin.tail u 0 := hu (Fin.succ_pos 0)
    have hE := fvy_germ_set (Y := Y) hu0 (hS 0)
    have hEm : MeasurableSet {ω | Y ω (u 0) ∈ S 0} := fvn_germSigma_le hY.meas _ _ hE
    have e1 : ∀ ω, (S 0).indicator 1 (Y ω (u 0)) =
        {ω | Y ω (u 0) ∈ S 0}.indicator (1 : Ω → ℝ≥0∞) ω := by
      intro ω; by_cases h : Y ω (u 0) ∈ S 0 <;> simp [h]
    have hlast : u (Fin.last (j + 1)) = Fin.tail u (Fin.last j) := rfl
    simp only [Fin.prod_univ_succ (n := j + 1), hlast, mul_assoc]
    simp_rw [e1]
    rw [fvy_lint_ind _ hEm]
    have h1 := fvr_markov hp0 hp1 hY hρ j (Fin.tail u) (hu.comp (Fin.strictMono_succ)) (u 0) hu0
      hu01 _ hE (Fin.tail S) (fun i => hS _)
    have h1' : ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0},
        (∏ i : Fin (j + 1), (S i.succ).indicator 1 (Y ω (u i.succ))) *
          ρ (Y ω (Fin.tail u (Fin.last j))) ∂P =
        ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0},
          fvr_Phi p (fun x => ρ (fvn_cart p x)) u S (fvn_pol p (Y ω (u 0))) ∂P := h1
    rw [h1', ← fvy_lint_ind _ hEm]
    simp_rw [← e1]
    have hf : Measurable fun y => (S 0).indicator 1 y *
        fvr_Phi p (fun x => ρ (fvn_cart p x)) u S (fvn_pol p y) :=
      (measurable_one.indicator (hS 0)).mul ((fvr_Phi_measurable p (hρ.comp (fvn_measurable_cart p))
        u hS).comp (fvn_measurable_pol p))
    rw [hY.entr (u 0) hu0 _ hf]
    refine lintegral_congr_ae ?_
    filter_upwards [fvy_pol_cart_ae hp0 hp1 (fvr_Phi p (fun x => ρ (fvn_cart p x)) u S)] with q hq
    rw [fvr_R_succ_Y, ← hq]

end markov


/-! ## The excursion multi-time law in iterated kernel form -/

/-- The excursion box probabilities as an iterated kernel integral. -/
theorem fvr_exc_box (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {T : ℝ} (hT : 0 < T) (j : ℕ) (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0)
    (hτT : τ (Fin.last j) < T) (A : Fin (j + 1) → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i)) :
    fvx_excLaw ω T τ (Set.pi univ A) =
      ∫⁻ y, ENNReal.ofReal (T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) y.1 y.2 * y.1) *
        fvy_R ω (fvy_KE ω) (fvy_Lg ω T (τ (Fin.last j))) j τ
          (fun i z => (A i).indicator 1 (polarCoord.symm z)) y ∂(fva2e_polar ω) := by
  have hAm := MeasurableSet.univ_pi hA
  have hsym : Measurable fun z : Fin (j + 1) → ℝ × ℝ => fun i => polarCoord.symm (z i) :=
    measurable_pi_iff.2 fun i => fvx_polarSymm_measurable.comp (measurable_pi_apply i)
  set fE : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞ := fun i z => (A i).indicator 1 (polarCoord.symm z)
  have hfE : ∀ i, Measurable (fE i) := fun i =>
    (measurable_one.indicator (hA i)).comp fvx_polarSymm_measurable
  set H : ℝ × ℝ → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) y.1 y.2 * y.1)
  have hH : Measurable H := by
    simp only [H]; unfold fva2e_g fva_hpol; fun_prop
  rw [← fvy_pi_unfold ω (fvy_KE_measurable ω) (fvy_Lg_measurable ω T _) j τ fE hfE H hH]
  rw [fvx_excLaw, Measure.map_apply hsym hAm, fvx_excPolar, withDensity_apply _ (hsym hAm),
    ← lintegral_indicator (hsym hAm)]
  symm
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

/-! ## The density of the excursion with respect to `Y` on `[0,b]` -/

/-- The weight `ρ_b(x) = T^{1+λ} (T-b)^{-1-λ} exp(-|A x|²/(2(T-b)))` (bounded by
`T^{1+λ} (T-b)^{-1-λ}`). -/
def fvr_rho (p T b : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (T ^ (1 + fva_lam (fva9_om p)) * (T - b) ^ (-1 - fva_lam (fva9_om p)) *
    exp (-(fvn_pol p x).1 ^ 2 / (2 * (T - b))))

lemma fvr_rho_measurable (p T b : ℝ) : Measurable (fvr_rho p T b) := by
  unfold fvr_rho
  exact Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp
    ((((measurable_fst.comp (fvn_measurable_pol p)).pow_const 2).neg).div_const _)))

lemma fvr_rho_le (p : ℝ) {T b : ℝ} (hT : 0 < T) (hb : b < T) (x : ℝ × ℝ) :
    fvr_rho p T b x ≤ ENNReal.ofReal (T ^ (1 + fva_lam (fva9_om p)) *
      (T - b) ^ (-1 - fva_lam (fva9_om p))) := by
  unfold fvr_rho
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.rpow_pos_of_pos hT (1 + fva_lam (fva9_om p))
  have h2 := Real.rpow_pos_of_pos (sub_pos.2 hb) (-1 - fva_lam (fva9_om p))
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by linarith)

section core

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

include hp0 hp1 in
/-- **Density of the excursion with respect to `Y` on an initial segment, fdd form.** For
`0 < τ₀ < ⋯ < τ_j = b < T`:
`μ(f(τ_i) ∈ S_i ∀ i) = E[∏ 1_{S_i}(Y(τ_i)) ρ_b(Y(b))]`. -/
theorem fvr_core (hCK : Imported.WedgeKernelCK) (hY : fvn_IsHProc p P' Z P Y) {T : ℝ}
    (hT : 0 < T) {μ : Measure (fvx_E T)}
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) T hT μ) (j : ℕ)
    (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0) (hτT : τ (Fin.last j) < T)
    (S : Fin (j + 1) → Set (ℝ × ℝ)) (hS : ∀ i, MeasurableSet (S i)) :
    μ {f | ∀ i, fvx_ev hT (τ i) f ∈ S i} =
      ∫⁻ ω, (∏ i, (S i).indicator 1 (Y ω (τ i))) *
        fvr_rho p T (τ (Fin.last j)) (Y ω (τ (Fin.last j))) ∂P := by
  set q : ℝ := (p : ℝ)
  have hω : fvx_omega q = fva9_om q := rfl
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  set ω := fva9_om q
  set e := fvx_whiteH q hp0 hp1
  set A : Fin (j + 1) → Set (ℝ × ℝ) := fun i => e.symm ⁻¹' S i
  have hA : ∀ i, MeasurableSet (A i) := fun i => e.symm.continuous.measurable (hS i)
  have hΦ := (fvx_Φ_continuous e T).measurable
  have hev : Measurable (fun g : fvx_E T => fun i => fvx_ev hT (τ i) g) :=
    Measurable.of_eval fun i => fvx_ev_measurable hT _
  have hset : {f | ∀ i, fvx_ev hT (τ i) f ∈ S i} =
      fvx_Φ e T ⁻¹' ((fun g : fvx_E T => fun i => fvx_ev hT (τ i) g) ⁻¹' Set.pi univ A) := by
    ext f
    simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, forall_const, A, fvx_ev_Φ,
      Homeomorph.symm_apply_apply]
  rw [hset, ← Measure.map_apply hΦ (hev (MeasurableSet.univ_pi hA)),
    ← Measure.map_apply hev (MeasurableSet.univ_pi hA), hμ.2 j τ hτ hτ0 hτT, hω,
    fvr_exc_box hCK ω hω1 hω2 hT j τ hτ hτ0 hτT A hA,
    fvr_fdd_Y hp0 hp1 hY (fvr_rho_measurable q T _) j τ hτ hτ0 S hS]
  have hfE : (fun i z => (A i).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm z)) =
      fvy_fY q S := by
    funext i z
    have hc : e.symm (polarCoord.symm z) = fvn_cart q z := by
      rw [← fvy_white_cart hp0 hp1 z]
      exact e.symm_apply_apply _
    rw [show (A i).indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm z) =
        (S i).indicator 1 (e.symm (polarCoord.symm z)) from by
      simp only [Set.indicator, A, Pi.one_apply]; rfl, hc]
    rfl
  rw [hfE]
  refine lintegral_congr_ae ?_
  filter_upwards [fva2e_polar_ae ω] with x hx
  have hxW : x ∈ fva2i_W ω := hx
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  have hTL := Real.rpow_pos_of_pos hT (1 + fva_lam ω)
  set b := τ (Fin.last j)
  have hb : 0 < T - b := by linarith
  set c : ℝ := T ^ (1 + fva_lam ω) / fva_cw ω
  have hc0 : 0 ≤ c := by positivity
  have hh := fva2b_hpol_pos ω hω1 hω2 x.1 x.2 hx.1 hx.2
  have hg := fvx_g_nonneg ω hω1 hω2 (τ 0) hτ0 x hxW
  -- terminal weights
  have hLw : ∀ y ∈ fva2i_W ω, fvr_rho q T b (fvn_cart q y) * ENNReal.ofReal (fva_hpol ω y.1 y.2) =
      ENNReal.ofReal c * fvy_Lg ω T b y := by
    intro y hy
    have hy1 : 0 < y.1 := hy.1
    have hpc := fvn_pol_cart hp0 hp1 hy1 ⟨hy.2.1.le, (hy.2.2.trans hω2).le⟩
    have hhy := fva2b_hpol_pos ω hω1 hω2 y.1 y.2 hy.1 hy.2
    have hTb := Real.rpow_pos_of_pos hb (-1 - fva_lam ω)
    unfold fvr_rho fvy_Lg
    rw [hpc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0]
    congr 1
    simp only [c, fva2e_g]
    field_simp
    rfl
  have h1 := fvr_tele ω hω1 hω2 (fun y => fvr_rho q T b (fvn_cart q y)) j τ (fvy_fY q S) x hxW
  rw [fvr_R_congr ω (fvy_KE ω) hLw j τ _ x hxW, fvr_R_const_mul ω _ _ _ ENNReal.ofReal_ne_top]
    at h1
  have hk : ENNReal.ofReal (fvn_k ω (τ 0) x * x.1) =
      ENNReal.ofReal (fva2e_g ω (τ 0) x.1 x.2 * x.1) * ENNReal.ofReal (fva_hpol ω x.1 x.2) := by
    rw [← ENNReal.ofReal_mul (by have : (0:ℝ) < x.1 := hx.1; positivity)]
    unfold fvn_k; ring_nf
  rw [hk]
  change _ = ENNReal.ofReal (fva2e_g ω (τ 0) x.1 x.2 * x.1) * ENNReal.ofReal (fva_hpol ω x.1 x.2) *
    fvy_R ω (fvy_KY ω) (fun x => fvr_rho q T b (fvn_cart q x)) j τ (fvy_fY q S) x
  rw [mul_assoc (ENNReal.ofReal (fva2e_g ω (τ 0) x.1 x.2 * x.1)),
    mul_comm (ENNReal.ofReal (fva_hpol ω x.1 x.2)), h1,
    show c * fva2e_g ω (τ 0) x.1 x.2 * x.1 = c * (fva2e_g ω (τ 0) x.1 x.2 * x.1) by ring,
    ENNReal.ofReal_mul hc0]
  ring

end core

end FV
