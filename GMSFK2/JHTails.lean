import GMSFK2.Marginals

/-!
# Lemma `prop-J^H-law`, eqs. `(eqn-J^H-tail)` and `(eqn-d-J^H-tail)`

* `JH_tail`: `n^{1/2} P(J_1^H > n) → a₀ > 0`;
* `LH_tail`: `n P(L_1^H > n) → a₁ > 0` and `n P(L_1^H ≤ −n) → a₂ > 0`.

Route (the paper's): `(J_m^H, L_m^H)` is an iid sum (`qJL_eq_convPow`) converging in law under the
norming `(m², m)` (`JH_law`) to `(τ, −V(−τ))`, whose law has density `gJL` (`Imported.HitJointLaw`).
The marginal tails of `gJL` are `∼ 2Kτ x^{−1/2}` and `∼ (A/a₂) x^{−1}` on both sides (`Marginals`).
`Imported.NormalAttraction` transfers these tails to the summands. Here `a₁ = a₂ = A/a₂`: the
limit `−V(−τ)` is Cauchy (`lintegral_gJL_t`), so the two constants coincide. The paper only claims
that they are positive.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

open PS XA

lemma tsum_nuJL (p : unitInterval) (hLC : Imported.LevelCross) (C : Coupling p)
    (S : Set (ℕ × ℤ)) :
    (∑' z, S.indicator (nuJL p) z) = mu p {X | (JH X 1, LH X 1) ∈ S} := by
  have e : ∀ z, S.indicator (nuJL p) z =
      S.indicator (fun z => (mu p).map (fun X => (JH X 1, LH X 1)) {z}) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mu_JHLH_singleton p le_rfl hLC C z,
        convPow_one]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  simp_rw [e]
  rw [Measure.tsum_indicator_apply_singleton _ S (Set.to_countable S).measurableSet,
    Measure.map_apply (measurable_JHLH 1) (Set.to_countable S).measurableSet]
  rfl

lemma tsum_nuJL_one (p : unitInterval) (hLC : Imported.LevelCross) (C : Coupling p) :
    ∑' z, nuJL p z = 1 := by
  have := tsum_nuJL p hLC C Set.univ
  simp only [Set.indicator_univ, Set.mem_univ, Set.ofPred_true] at this
  rw [this]; simp

lemma aemeasurable_JLlimit (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    AEMeasurable (JLlimit C.B p) C.P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun m => ((measurable_JLpair m).comp (C.hXm _)).aemeasurable) (JH_law_ae hLC C)

/-- Marginal convergence in law, as a convolution sum. -/
lemma conv_marginal (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p)
    (pr : ℝ × ℝ → ℝ) (hpr : Continuous pr) (cz : ℕ × ℤ → ℝ) (s : ℕ → ℝ)
    (hcz : ∀ (m : ℕ) z, pr ((z.1 : ℝ) / (m : ℝ) ^ 2, (z.2 : ℝ) / m) = cz z / s m) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ => ∑' z, (convPow (nuJL p) m z).toReal * f (cz z / s m)) atTop
      (𝓝 (∫ x, f x ∂((C.P.map (JLlimit C.B p)).map pr))) := by
  have hlim := JH_law hLC C (f.compContinuous ⟨pr, hpr⟩)
  rw [integral_map (hpr.measurable.aemeasurable) f.continuous.aestronglyMeasurable,
    integral_map (f := fun z => f (pr z)) (aemeasurable_JLlimit hLC C)
      (f.continuous.comp hpr).aestronglyMeasurable]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have := integral_JHLH p hm hLC C (fun z => f (cz z / s m)) ⟨‖f‖, fun z => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, JLpair]
  rw [← hcz m (JH X m, LH X m)]

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hSC hLC hHJ hNA hp0 hp1

/-- **`(eqn-J^H-tail)`.** `P(J_1^H > n) = (a₀ + o(1)) n^{−1/2}` with `a₀ = 2Kτ > 0`. -/
theorem JH_tail :
    0 < 2 * Ktau p ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) * (mu p {X | n < JH X 1}).toReal) atTop
        (𝓝 (2 * Ktau p)) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  have hmap : C.P.map (JLlimit C.B p) = muG p := hHJ C.P C.B C.hB C.hind p hp0 hp1
  have hK : 0 < Ktau p := by
    have := A_pos hp0 hp1; have := a2_pos hp0 hp1; unfold Ktau; positivity
  refine ⟨by linarith, ?_⟩
  set Q := (C.P.map (JLlimit C.B p)).map Prod.fst
  have hconv : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun m : ℕ => ∑' z, (convPow (nuJL p) m z).toReal *
      f ((fun z : ℕ × ℤ => (z.1 : ℝ)) z / (m : ℝ) ^ (1 / (1 / 2 : ℝ)))) atTop
      (𝓝 (∫ x, f x ∂Q)) := by
    intro f
    have e : ∀ m : ℕ, (m : ℝ) ^ (1 / (1 / 2 : ℝ)) = (m : ℝ) ^ 2 := by
      intro m; rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, rpow_two]
    simp_rw [e]
    exact conv_marginal hLC C Prod.fst continuous_fst (fun z => (z.1 : ℝ)) (fun m => (m : ℝ) ^ 2)
      (fun m z => rfl) f
  have hup : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ) * Q.real (Ioi x)) atTop (𝓝 (2 * Ktau p)) := by
    refine (tendsto_tau_tail (K := Ktau p) (a := a1JL p) hK.le (a1_pos hp0 hp1).le).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Q, measureReal_def, hmap]
    rw [muG_fst_Ioi hp0 hp1 hx, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun t (ht : x < t) => by have : 0 < t := lt_trans hx ht; positivity)]
  have hlow : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ) * Q.real (Iio (-x))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp only [Q, measureReal_def, hmap]
    rw [muG_fst_Iio hp0 hp1 hx]; simp
  have := (hNA (nuJL p) (tsum_nuJL_one p hLC C) (fun z => (z.1 : ℝ)) (Or.inl rfl) (1 / 2)
    (by norm_num) (by norm_num) Q hconv (2 * Ktau p) 0 (by linarith) hup hlow).1
  refine this.congr fun n => ?_
  congr 2
  rw [show (∑' z, if (n : ℝ) < (fun z : ℕ × ℤ => (z.1 : ℝ)) z then nuJL p z else 0) =
      ∑' z, {z : ℕ × ℤ | n < z.1}.indicator (nuJL p) z from tsum_congr fun z => by
    by_cases h : n < z.1
    · rw [if_pos (by dsimp only; exact_mod_cast h), Set.indicator_of_mem (show z ∈ {z : ℕ × ℤ | n < z.1} from h)]
    · rw [if_neg (by dsimp only; exact_mod_cast h),
        Set.indicator_of_notMem (show z ∉ {z : ℕ × ℤ | n < z.1} from h)], tsum_nuJL p hLC C]
  rfl

/-- **`(eqn-d-J^H-tail)`.** `P(L_1^H > n) = (a₁ + o(1)) n^{−1}` and
`P(L_1^H ≤ −n) = (a₂ + o(1)) n^{−1}`, with `a₁ = a₂ = A/a₂ > 0`. -/
theorem LH_tail :
    0 < AJL p / a2JL p ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (mu p {X | (n : ℤ) < LH X 1}).toReal) atTop
        (𝓝 (AJL p / a2JL p)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (mu p {X | LH X 1 ≤ -(n : ℤ)}).toReal) atTop
        (𝓝 (AJL p / a2JL p)) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  have hmap : C.P.map (JLlimit C.B p) = muG p := hHJ C.P C.B C.hB C.hind p hp0 hp1
  have hA := A_pos hp0 hp1; have ha1 := a1_pos hp0 hp1; have ha2 := a2_pos hp0 hp1
  have hc : AJL p / a2JL p > 0 := div_pos hA ha2
  refine ⟨hc, ?_⟩
  set Q := (C.P.map (JLlimit C.B p)).map Prod.snd
  have hconv : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun m : ℕ => ∑' z, (convPow (nuJL p) m z).toReal *
      f ((fun z : ℕ × ℤ => (z.2 : ℝ)) z / (m : ℝ) ^ (1 / (1 : ℝ)))) atTop
      (𝓝 (∫ x, f x ∂Q)) := by
    intro f
    simp_rw [div_one, rpow_one]
    exact conv_marginal hLC C Prod.snd continuous_snd (fun z => (z.2 : ℝ)) (fun m => (m : ℝ))
      (fun m z => rfl) f
  have hup : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Q.real (Ioi x)) atTop (𝓝 (AJL p / a2JL p)) := by
    refine (tendsto_cauchy_tail (c := cJL p) hA.le ha1 ha2).congr' ?_
    filter_upwards [eventually_gt_atTop (cJL p)] with x hx
    simp only [Q, measureReal_def, hmap, rpow_one]
    rw [muG_snd_Ioi hp0 hp1 hx, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun v _ => div_nonneg hA.le (cauchy_den_pos ha1 ha2 _).le)]
  have hlow : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Q.real (Iio (-x))) atTop
      (𝓝 (AJL p / a2JL p)) := by
    refine (tendsto_cauchy_tail (c := -cJL p) hA.le ha1 ha2).congr' ?_
    filter_upwards [eventually_gt_atTop (-cJL p)] with x hx
    simp only [Q, measureReal_def, hmap, rpow_one]
    rw [muG_snd_Iio hp0 hp1 hx, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun v _ => div_nonneg hA.le (cauchy_den_pos ha1 ha2 _).le)]
  obtain ⟨h1, h2⟩ := hNA (nuJL p) (tsum_nuJL_one p hLC C) (fun z => (z.2 : ℝ)) (Or.inr rfl) 1
    one_pos (by norm_num) Q hconv _ _ (by linarith) hup hlow
  have conv1 : ∀ n : ℕ, (∑' z, if (n : ℝ) < (fun z : ℕ × ℤ => (z.2 : ℝ)) z then nuJL p z else 0) =
      mu p {X | (n : ℤ) < LH X 1} := by
    intro n
    rw [show (∑' z, if (n : ℝ) < (fun z : ℕ × ℤ => (z.2 : ℝ)) z then nuJL p z else 0) =
        ∑' z, {z : ℕ × ℤ | (n : ℤ) < z.2}.indicator (nuJL p) z from tsum_congr fun z => by
      by_cases h : (n : ℤ) < z.2
      · rw [if_pos (by dsimp only; exact_mod_cast h),
          Set.indicator_of_mem (show z ∈ {z : ℕ × ℤ | (n : ℤ) < z.2} from h)]
      · rw [if_neg (by dsimp only; exact_mod_cast h),
          Set.indicator_of_notMem (show z ∉ {z : ℕ × ℤ | (n : ℤ) < z.2} from h)],
      tsum_nuJL p hLC C]
    rfl
  have conv2 : ∀ n : ℕ, (∑' z, if (fun z : ℕ × ℤ => (z.2 : ℝ)) z < -(n : ℝ) then nuJL p z else 0) =
      mu p {X | LH X 1 < -(n : ℤ)} := by
    intro n
    rw [show (∑' z, if (fun z : ℕ × ℤ => (z.2 : ℝ)) z < -(n : ℝ) then nuJL p z else 0) =
        ∑' z, {z : ℕ × ℤ | z.2 < -(n : ℤ)}.indicator (nuJL p) z from tsum_congr fun z => by
      by_cases h : z.2 < -(n : ℤ)
      · rw [if_pos (by dsimp only; exact_mod_cast h),
          Set.indicator_of_mem (show z ∈ {z : ℕ × ℤ | z.2 < -(n : ℤ)} from h)]
      · rw [if_neg (by dsimp only; exact_mod_cast h),
          Set.indicator_of_notMem (show z ∉ {z : ℕ × ℤ | z.2 < -(n : ℤ)} from h)],
      tsum_nuJL p hLC C]
    rfl
  refine ⟨?_, ?_⟩
  · refine h1.congr fun n => ?_
    rw [rpow_one, conv1]
  · -- `P(L ≤ −n) = P(L < −(n−1))`
    set a : ℕ → ℝ := fun n => (mu p {X | LH X 1 < -(n : ℤ)}).toReal
    have ha : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 (AJL p / a2JL p)) :=
      h2.congr fun n => by rw [rpow_one, conv2]
    have ha0 : Tendsto a atTop (𝓝 0) := by
      have := ha.div_atTop tendsto_natCast_atTop_atTop
      rw [show (0 : ℝ) = 0 from rfl] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have hb : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a n) atTop (𝓝 (AJL p / a2JL p)) := by
      have := ha.add ha0
      rw [add_zero] at this
      refine this.congr fun n => ?_
      push_cast; ring
    have hset : ∀ n : ℕ, {X | LH X 1 < -(n : ℤ)} = {X | LH X 1 ≤ -((n + 1 : ℕ) : ℤ)} := by
      intro n; ext X; simp only [Set.mem_ofPred_eq]; push_cast; omega
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hb.congr fun n => ?_
    simp only [a, hset n]

end main

end FK2
end GMS
