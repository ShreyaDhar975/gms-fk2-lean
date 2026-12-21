import FV.Open48Disc4

/-!
# FV result 46: Proposition `ed-full-ac` (tex l.4524–4568)

`fvp_result46`: every subsequential limit `P` of the rescaled backwards path `B_N` under
`ℰ_N^l` (`N → ∞`, admissible `l`) has, for each `q > 0`, a sub-measure `M ≤ P` of mass
`≥ 1 − q` with `M ≤ C_q E`, `C_q` uniform over the sequence and the boundary lengths.

Proof (paper l.4532–4567).
1. `q` fixes the endpoint-box constant `C` (result 34a; enlarged to `C ≥ 4`, the box grows with
   `C`) and the density constant `K` (result 34b).
2. Per-`δ` domination (`fvp_d_dom`, files `Open48Disc1–4`): the law of `B_N` on the good box
   `B_N^δ(C) ∩ ℰ_N^l`, stopped at `1 − δ`, is asymptotically at most
   `C_q = K C₁/c` times `E` stopped at `1 − δ`, on bounded Lipschitz tests. Here the block path
   is replaced (error `O(N^{−1/2})`, `fvp_d_stopB_Phi`) by the rescaled backwards meander path,
   then by a function of the recent history `X_{−m}⋯X_{−1}` (error `O(N^ν/√N)` off the
   superpolynomially rare event of many flexible orders, `fvp_d_gam_close`), the conditioning on
   `ℰ` is removed by result 34b, the meander theorem (`fvp_d_conv`) passes to `M̂`, the box mass is
   bounded below by `c δ^{1+μ} μ(J > m)` (`fvp_d_Bmass`), and eq. `ed-meander-comparison`
   (`fvp_meander_dom`, constant `C₁ δ^{1+μ}`) compares with `E`.
3. Closing (`fvp_d_ac_close`, the diagonal argument with Lipschitz tests).

**Premises:** `fve_Prem`, `Imported.MeanderEndpointDensity` (for 34a and the box mass),
`Imported.MeanderFdd` (for eq. `ed-meander-comparison`), and `Imported.WedgeKernelCK` (only to
know that the excursion law `E` is a finite measure).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS.XA (PathT)

/-- The correlated excursion law of duration one is a probability measure. -/
lemma fvp_d_E_prob (hCK : Imported.WedgeKernelCK) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {E : Measure (fvx_E 1)} (hE : fvt_IsE p hp0 hp1 E) :
    IsProbabilityMeasure E := by
  obtain ⟨hω1, hω2⟩ := fvx_omega_range p hp0 hp1
  set τ : Fin (0 + 1) → ℝ := fun _ => 1 / 2
  have hτ : StrictMono τ := fun i j hij => by
    have hi := i.2; have hj := j.2
    exact absurd (Fin.lt_def.1 hij) (by omega)
  have h := hE.2 0 τ hτ (by norm_num [τ]) (by norm_num [τ])
  have hev : Measurable fun f : fvx_E 1 => fun i : Fin (0 + 1) => fvx_ev one_pos (τ i) f :=
    measurable_pi_iff.2 fun i => (continuous_eval_const _).measurable
  have hΦ := (fvx_Φ_continuous (fvx_whiteH p hp0 hp1) 1).measurable
  have hpol : Measurable fun z : Fin (0 + 1) → ℝ × ℝ => fun i => polarCoord.symm (z i) :=
    measurable_pi_iff.2 fun i => continuous_polarCoord_symm.measurable.comp (measurable_pi_apply i)
  have hpr := fvx_excPolar_prob hCK (fvx_omega p) hω1 hω2 1 τ hτ (by norm_num [τ])
    (by norm_num [τ])
  constructor
  have h1 := congrArg (fun ν => ν univ) h
  rw [Measure.map_apply hev MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply hΦ MeasurableSet.univ,
    fvx_excLaw, Measure.map_apply hpol MeasurableSet.univ] at h1
  simpa using h1

/-- **Proposition `ed-full-ac`** (result 46). -/
theorem fvp_result46 (hP : fve_Prem) (hMED : Imported.MeanderEndpointDensity)
    (hMF : Imported.MeanderFdd) (hCK : Imported.WedgeKernelCK) {p : unitInterval}
    {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ} (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁ := by
  intro E hE q hq
  have := fvp_d_E_prob hCK hp0 hp1 hE
  by_cases hq1 : 1 ≤ q
  · refine ⟨0, fun N l _ _ P _ => ⟨0, Measure.zero_le _, ?_, by simp⟩⟩
    rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
    exact zero_le
  push Not at hq1
  have hν : ν < 1 / 2 := hpar.2.2.2.1
  -- the meander law and the constants
  obtain ⟨Cc⟩ := hP.SC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hM⟩ := GMS.PS.exists_meanderLaw hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML
    (P' := Cc.P) Cc.B Cc.hB Cc.hind p hp0 hp1
  obtain ⟨-, ⟨cl, hcl0, hcl⟩⟩ := hMED p hp0 hp1 Mhat hM
  obtain ⟨C0, hC0, h34a⟩ := fve_result34a hP hMED hpar hψ q hq
  set C := max C0 4 with hC_def
  have hC4 : 4 ≤ C := le_max_right _ _
  obtain ⟨K, hK, h34b⟩ := fve_result34b hP hpar hψ C (by linarith)
  obtain ⟨C₁, hC₁, hdomM⟩ := fvp_meander_dom hMF p hp0 hp1 Mhat hM E hE (2 * C) (by linarith)
  obtain ⟨cJ, hcJ, hJ⟩ := fve_B_Jn_lower hP hp0 hp1
  have hF := fve_fewF hP hpar
  set c := cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 4 with hc_def
  set Cq := K * C₁ / c with hCq_def
  have hdom := fun δ (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (g : fvx_E 1 →ᵇ ℝ≥0) (Lg : ℝ≥0)
      (hg : LipschitzWith Lg g) (ε : ℝ) (hε : 0 < ε) =>
    fvp_d_dom (ξ := ξ) (ε₀ := ε₀) (ε₁ := ε₁) hp0 hν hF hcJ hJ hM hcl hcl0 hC4 hC₁ hK
      (fun δ hδ0 hδ1 => hdomM δ hδ0 hδ1)
      (fun δ hδ0 hδ1 => by
        obtain ⟨n₀, h⟩ := h34b δ hδ0 hδ1
        exact ⟨n₀, fun n hn l hl hodd A hA => (h n hn l hl hodd A hA).1⟩)
      hδ0 hδ1 g hg hε
  refine ⟨Real.toNNReal Cq, fun N l hN hl P hconv => ?_⟩
  -- the laws `P_j`
  set Ej : ℕ → Set Seq := fun j => fve_E ξ ε₁ (N j) (l j) with hEj
  have hEm : ∀ j, MeasurableSet (Ej j) := fun j => fvu_E_meas ξ ε₁ (N j) (l j)
  have hprob : ∀ j, mu p (Ej j) ≠ 0 →
      IsProbabilityMeasure (((mu p)[|Ej j]).map (fvt_B (N j))) := fun j h => by
    haveI := cond_isProbabilityMeasure (μ := mu p) h
    infer_instance
  let Pn : ℕ → ProbabilityMeasure (fvx_E 1) := fun j =>
    if h : mu p (Ej j) ≠ 0 then ⟨_, hprob j h⟩ else P
  have hPn : ∀ j (h : mu p (Ej j) ≠ 0),
      (Pn j : Measure (fvx_E 1)) = ((mu p)[|Ej j]).map (fvt_B (N j)) := fun j h => by
    have e : Pn j = ⟨_, hprob j h⟩ := dif_pos h
    rw [e]; rfl
  -- eventually `μ(ℰ_j) ≠ 0`
  have hne : ∀ᶠ j in atTop, mu p (Ej j) ≠ 0 := by
    have h1 := hconv (BoundedContinuousFunction.const _ (1 : ℝ))
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
      probReal_univ] at h1
    filter_upwards [h1.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj h0
    rw [cond_eq_zero_of_meas_eq_zero h0] at hj
    simp at hj
  have hPconv : Tendsto Pn atTop (𝓝 P) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    refine (hconv F).congr' (hne.mono fun j hj => ?_)
    dsimp only
    rw [hPn j hj, integral_map (fvt_B_meas _).aemeasurable F.continuous.aestronglyMeasurable]
  -- the sub-measures
  set δs : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1) / 3 with hδs
  have hδ0 : ∀ i, 0 < δs i := fun i => by positivity
  have hδ1 : ∀ i, δs i < 1 / 2 := fun i => by
    have : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    simp only [δs]; linarith
  let Mi : ℕ → ℕ → Measure (fvx_E 1) := fun i j =>
    if mu p (Ej j) ≠ 0 then
      (((mu p)[|Ej j]).restrict (fve_Box ν C (δs i) (N j))).map (fvt_B (N j)) else 0
  have hle : ∀ i j, Mi i j ≤ Pn j := fun i j => by
    by_cases h : mu p (Ej j) ≠ 0
    · simp only [Mi, if_pos h]; rw [hPn j h]
      exact Measure.map_mono Measure.restrict_le_self (fvt_B_meas _)
    · simp only [Mi, if_neg h]; exact Measure.zero_le _
  have hmass : ∀ i, ∀ᶠ j in atTop, ENNReal.ofReal (1 - q) ≤ Mi i j univ := by
    intro i
    obtain ⟨n₀, hn₀⟩ := h34a (δs i) (hδ0 i) (hδ1 i)
    filter_upwards [hne, hN.eventually (eventually_ge_atTop n₀)] with j hj hjN
    simp only [Mi, if_pos hj]
    rw [Measure.map_apply (fvt_B_meas _) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, cond_apply (hEm j)]
    have h1 := hn₀ (N j) hjN (l j) (hl j)
    have h2 : (mu p (Ej j ∩ fve_Box ν C0 (δs i) (N j))).toReal ≤
        (mu p (Ej j ∩ fve_Box ν C (δs i) (N j))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.inter_subset_inter_right _
        (fvp_d_Box_mono (by linarith) (le_max_left _ _))))
    have h3 : ENNReal.ofReal (1 - q) * mu p (Ej j) ≤ mu p (Ej j ∩ fve_Box ν C (δs i) (N j)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (Ej j)),
        ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (Ej j ∩ _)),
        ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal (h1.trans h2)
    calc ENNReal.ofReal (1 - q) = (mu p (Ej j))⁻¹ * (ENNReal.ofReal (1 - q) * mu p (Ej j)) := by
          rw [mul_comm (ENNReal.ofReal _), ← mul_assoc,
            ENNReal.inv_mul_cancel hj (measure_ne_top _ _), one_mul]
      _ ≤ _ := by gcongr
  -- the domination along the sequence
  have hdomi : ∀ i (g : fvx_E 1 →ᵇ ℝ≥0), (∃ K : ℝ≥0, LipschitzWith K g) →
      limsup (fun j => ∫⁻ x, (g (fvt_stop (1 - δs i) x) : ℝ≥0∞) ∂(Mi i j)) atTop ≤
        (Real.toNNReal Cq : ℝ≥0∞) * ∫⁻ x, (g (fvt_stop (1 - δs i) x) : ℝ≥0∞) ∂E := by
    intro i g ⟨Lg, hg⟩
    set IE := ∫⁻ x, (g (fvt_stop (1 - δs i) x) : ℝ≥0∞) ∂E
    have hIE : IE ≠ ⊤ := (fvp_d_lint_stop_lt_top E _ g).ne
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n₀, hn₀⟩ := hdom (δs i) (hδ0 i) (hδ1 i) g Lg hg ε hε
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hN.eventually (eventually_ge_atTop n₀)] with j hjN
    have hmeas := fvt_stop_lint_meas (1 - δs i) g
    have key : ∫⁻ x, (g (fvt_stop (1 - δs i) x) : ℝ≥0∞) ∂(Mi i j) ≤
        ENNReal.ofReal (Cq * IE.toReal + ε) := by
      by_cases h : mu p (Ej j) ≠ 0
      · simp only [Mi, if_pos h]
        rw [lintegral_map hmeas (fvt_B_meas _), ProbabilityTheory.cond, Measure.restrict_smul,
          Measure.restrict_restrict (fvp_d_Box_meas _ _ _ _), lintegral_smul_measure]
        have := hn₀ (N j) hjN (l j) (hl j)
        calc (mu p (Ej j))⁻¹ * ∫⁻ X in fve_Box ν C (δs i) (N j) ∩ Ej j,
              (g (fvt_stop (1 - δs i) (fvt_B (N j) X)) : ℝ≥0∞) ∂(mu p)
            ≤ (mu p (Ej j))⁻¹ * (ENNReal.ofReal (Cq * IE.toReal + ε) * mu p (Ej j)) := by
              gcongr
          _ = ENNReal.ofReal (Cq * IE.toReal + ε) := by
              rw [mul_comm (ENNReal.ofReal _), ← mul_assoc,
                ENNReal.inv_mul_cancel h (measure_ne_top _ _), one_mul]
      · simp only [Mi, if_neg h, lintegral_zero_measure]; exact zero_le
    refine key.trans (le_of_eq ?_)
    have hCq0 : 0 ≤ Cq := by
      have : 0 < c := by positivity
      positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hCq0,
      ENNReal.ofReal_toReal hIE, ENNReal.ofReal_coe_nnreal]
    rfl
  have hδt : Tendsto (fun i => 1 - δs i) atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (3 : ℝ)).const_sub (1 : ℝ)
    simpa [δs] using this
  exact fvp_d_ac_close hPconv E (ENNReal.ofReal_pos.2 (by linarith)) (Real.toNNReal Cq) Mi hle
    hmass (fun i => 1 - δs i) (fun i => by linarith [hδ0 i]) hδt hdomi

end FV
