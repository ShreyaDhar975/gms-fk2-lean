import GMSFK2.IHLaw
import GMSFK2.JHTails

/-!
# Lemma `prop-I^H-law`, weak form and eq. `(eqn-I^H-tail)`

* `tendsto_integral_of_tail`: tail convergence at the non-atoms of the limit implies convergence
  of `∫ f` for bounded continuous `f`. Proof: Mathlib's π-system criterion
  (`IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem`), with the π-system of intervals
  `(a, b]` whose endpoints are non-atoms.
* `IH_weak`: `E f(m^{−2} Ĩ_m^H) → E f(((1−p)/4)² τ)`.
* `IH_tail`: `√n · P(Ĩ_1^H > n) → b₀ = ((1−p)/4) · 2 K_τ > 0`, via `Imported.NormalAttraction`
  as in `JH_tail`. The law of `τ` is the first marginal of `Imported.HitJointLaw`, applied to the
  reflected family `Bs B` (`tauF = tauU (Bs B)` a.s.).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-! ### Tails determine weak convergence -/

theorem tendsto_integral_of_tail {μs : ℕ → Measure ℝ} [hμ : ∀ n, IsProbabilityMeasure (μs n)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ a, ν {a} = 0 → Tendsto (fun n => (μs n).real (Ioi a)) atTop (𝓝 (ν.real (Ioi a))))
    (f : ℝ →ᵇ ℝ) : Tendsto (fun n => ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let μP : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μs n, hμ n⟩
  let νP : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  set S : Set (Set ℝ) := {s | ∃ a b : ℝ, ν {a} = 0 ∧ ν {b} = 0 ∧ s = Ioc a b}
  have hS : IsPiSystem S := by
    rintro s ⟨a, b, ha, hb, rfl⟩ t ⟨c, d, hc, hd, rfl⟩ -
    refine ⟨max a c, min b d, ?_, ?_, Set.Ioc_inter_Ioc⟩
    · rcases max_choice a c with h | h <;> rw [h] <;> assumption
    · rcases min_choice b d with h | h <;> rw [h] <;> assumption
  have hna : ∀ a b : ℝ, a < b → ∃ c ∈ Ioo a b, ν {c} = 0 := fun a b hab => by
    obtain ⟨c, hc, h0⟩ := exists_nonatom (P := ν) (X := id) measurable_id hab
    exact ⟨c, hc, by simpa using h0⟩
  have hdiff : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ), a ≤ b →
      μ.real (Ioc a b) = μ.real (Ioi a) - μ.real (Ioi b) := by
    intro μ _ a b hab
    rw [← measureReal_diff (Ioi_subset_Ioi hab) measurableSet_Ioi]
    congr 1; ext y; simp only [mem_Ioc, mem_diff, mem_Ioi, not_lt]
  have hconv : Tendsto μP atTop (𝓝 νP) := by
    refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
    · rintro s ⟨a, b, -, -, rfl⟩; exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu x hx
      obtain ⟨a, ha, ha0⟩ := hna (x - ε) x (by linarith)
      obtain ⟨b, hb, hb0⟩ := hna x (x + ε) (by linarith)
      refine ⟨Ioc a b, ⟨a, b, ha0, hb0, rfl⟩, Ioc_mem_nhds ha.2 hb.1, fun y hy => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, ha.1, hb.2]
    · rintro s ⟨a, b, ha, hb, rfl⟩
      rw [← NNReal.tendsto_coe]
      simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
      rcases le_or_gt a b with hab | hab
      · simp only [μP, νP, ProbabilityMeasure.coe_mk]
        rw [hdiff ν a b hab]
        exact ((h a ha).sub (h b hb)).congr fun n => (hdiff (μs n) a b hab).symm
      · simp [Ioc_eq_empty_of_le hab.le]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) f

/-! ### `E F(Ĩ_m)` as a convolution sum -/

variable {p : unitInterval}

lemma measurable_ItPair (m : ℕ) : Measurable fun X => (It X m, (0 : ℤ)) :=
  (measurable_It m).prodMk measurable_const

lemma mu_It_singleton (hLC : Imported.LevelCross) (C : Coupling p) {m : ℕ} (hm : 1 ≤ m)
    (z : ℕ × ℤ) : (mu p).map (fun X => (It X m, (0 : ℤ))) {z} = convPow (nuI p) m z := by
  rw [Measure.map_apply (measurable_ItPair m) (measurableSet_singleton z), ← qI_eq_convPow p hm]
  obtain ⟨k, l⟩ := z
  by_cases hl : l = 0
  · subst hl
    simp only [if_true]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [qI_zero]
      have : (fun X => (It X m, (0 : ℤ))) ⁻¹' {((0 : ℕ), (0 : ℤ))} = (HI m)ᶜ := by
        ext X; simp [HI]
      rw [this]
      exact (prob_compl_eq_zero_iff (measurableSet_HI m)).2 (mu_HI_all hLC C hm)
    · have : (fun X => (It X m, (0 : ℤ))) ⁻¹' {(k, (0 : ℤ))} = EI m k := by
        ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, and_true, EI,
          Set.mem_ofPred_eq]; omega
      rw [this]; rfl
  · simp only [if_neg hl]
    have : (fun X => (It X m, (0 : ℤ))) ⁻¹' {(k, l)} = ∅ := by
      ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false, not_and]; exact fun _ h => hl h.symm
    rw [this, measure_empty]

theorem integral_It (hLC : Imported.LevelCross) (C : Coupling p) {m : ℕ} (hm : 1 ≤ m)
    (F : ℕ → ℝ) (hF : ∃ M, ∀ k, |F k| ≤ M) :
    ∫ X, F (It X m) ∂(mu p) = ∑' z, (convPow (nuI p) m z).toReal * F z.1 := by
  obtain ⟨M, hM⟩ := hF
  have hG : Measurable fun z : ℕ × ℤ => F z.1 := measurable_of_countable _
  have h := integral_map (μ := mu p) (f := fun z : ℕ × ℤ => F z.1) (measurable_ItPair m).aemeasurable
    hG.aestronglyMeasurable
  simp only at h
  rw [← h]
  rw [integral_countable (Integrable.of_bound hG.aestronglyMeasurable M
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM z.1))]
  refine tsum_congr fun z => ?_
  rw [measureReal_def, mu_It_singleton hLC C hm z, smul_eq_mul]

lemma tsum_nuI (hLC : Imported.LevelCross) (C : Coupling p) (S : Set (ℕ × ℤ)) :
    (∑' z, S.indicator (nuI p) z) = mu p {X | (It X 1, (0 : ℤ)) ∈ S} := by
  have e : ∀ z, S.indicator (nuI p) z =
      S.indicator (fun z => (mu p).map (fun X => (It X 1, (0 : ℤ))) {z}) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mu_It_singleton hLC C le_rfl z,
        convPow_one]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  simp_rw [e]
  rw [Measure.tsum_indicator_apply_singleton _ S (Set.to_countable S).measurableSet,
    Measure.map_apply (measurable_ItPair 1) (Set.to_countable S).measurableSet]
  rfl

lemma tsum_nuI_one (hLC : Imported.LevelCross) (C : Coupling p) : ∑' z, nuI p z = 1 := by
  have := tsum_nuI hLC C Set.univ
  simp only [Set.indicator_univ, Set.mem_univ, Set.ofPred_true] at this
  rw [this]; simp

/-! ### The law of the forward hitting time -/

lemma tauF_eq_tauU (C : Coupling p) :
    ∀ᵐ ω ∂C.P, tauF C.B p ω = tauU (Bs C.B) p ω := by
  filter_upwards [AO.ae_ZB_Bs C.B C.hB p] with ω hrefl
  have e : ∀ s, ZB (Bs C.B) p ω (-s) = ZB C.B p ω s := fun s => by
    rw [hrefl]; simp [AO.reflZ]
  simp only [tauF, tauU, e]

section tail
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hHJ hp0 hp1 in
lemma aemeasurable_JLlimit_Bs (C : Coupling p) : AEMeasurable (JLlimit (Bs C.B) p) C.P := by
  by_contra hc
  have hmap : C.P.map (JLlimit (Bs C.B) p) = muG p :=
    hHJ C.P (Bs C.B) (hB_s C.hB) (hind_s C.hind) p hp0 hp1
  have hatom : ∃ x, C.P.map (JLlimit (Bs C.B) p) {x} = 1 := by
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hc (IsProbabilityMeasure.ne_zero C.P)]
    exact ⟨_, Measure.dirac_apply_of_mem (Set.mem_singleton _)⟩
  obtain ⟨x, hx⟩ := hatom
  rw [hmap, muG, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure] at hx
  exact zero_ne_one hx

/-- The limit law `law(((1−p)/4)² τ)`, as a marginal of `HitJointLaw`. -/
def QI (p : unitInterval) : Measure ℝ :=
  ((muG p).map Prod.fst).map fun t => ((1 - (p : ℝ)) / 4) ^ 2 * t

include hHJ hp0 hp1 in
lemma QI_apply (C : Coupling p) {E : Set ℝ} (hE : MeasurableSet E) :
    C.P {ω | ((1 - (p : ℝ)) / 4) ^ 2 * tauF C.B p ω ∈ E} = QI p E := by
  have hJ := aemeasurable_JLlimit_Bs hHJ hp0 hp1 C
  have hmap : C.P.map (JLlimit (Bs C.B) p) = muG p :=
    hHJ C.P (Bs C.B) (hB_s C.hB) (hind_s C.hind) p hp0 hp1
  have hc : Measurable fun t : ℝ => ((1 - (p : ℝ)) / 4) ^ 2 * t := measurable_const_mul _
  have hE' : MeasurableSet (Prod.fst ⁻¹' ((fun t : ℝ => ((1 - (p : ℝ)) / 4) ^ 2 * t) ⁻¹' E) :
      Set (ℝ × ℝ)) := measurable_fst (hc hE)
  rw [QI, Measure.map_apply hc hE, Measure.map_apply measurable_fst (hc hE), ← hmap,
    Measure.map_apply_of_aemeasurable hJ hE']
  refine measure_congr ?_
  filter_upwards [tauF_eq_tauU C] with ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, JLlimit, hω]

include hHJ hp0 hp1 in
lemma isProb_QI (C : Coupling p) : IsProbabilityMeasure (QI p) := by
  constructor
  rw [← QI_apply hHJ hp0 hp1 C MeasurableSet.univ]; simp

include hSC hLC hHJ Shi Shi2 hp0 hp1 in
/-- **Lemma `prop-I^H-law`, weak form.** `E f(m^{−2} Ĩ_m^H) → ∫ f d law(((1−p)/4)² τ)`. -/
theorem IH_weak (f : ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ => ∫ X, f ((It X m : ℝ) / (m : ℝ) ^ 2) ∂(mu p)) atTop
      (𝓝 (∫ x, f x ∂(QI p))) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  haveI := isProb_QI hHJ hp0 hp1 C
  have hY : ∀ m : ℕ, Measurable fun X => (It X m : ℝ) / (m : ℝ) ^ 2 := fun m =>
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_It m)).div_const _
  set μs : ℕ → Measure ℝ := fun m => (mu p).map fun X => (It X m : ℝ) / (m : ℝ) ^ 2
  have h := tendsto_integral_of_tail (μs := μs) (ν := QI p) (fun a ha => by
    have ha' : C.P {ω | ((1 - (p : ℝ)) / 4) ^ 2 * tauF C.B p ω = a} = 0 := by
      rw [← ha, ← QI_apply hHJ hp0 hp1 C (measurableSet_singleton a)]; rfl
    have := IH_law hLC Shi Shi2 C hp0 hp1 a ha'
    rw [measureReal_def, ← QI_apply hHJ hp0 hp1 C measurableSet_Ioi]
    refine this.congr fun m => ?_
    simp only [μs, measureReal_def]
    rw [Measure.map_apply (hY m) measurableSet_Ioi]; rfl) f
  refine h.congr fun m => ?_
  exact integral_map (hY m).aemeasurable f.continuous.aestronglyMeasurable

include hSC hLC hHJ hNA Shi Shi2 hp0 hp1 in
/-- **`(eqn-I^H-tail)`.** `P(Ĩ_1^H > n) = (b₀ + o(1)) n^{−1/2}` with
`b₀ = ((1−p)/4) · 2 K_τ > 0`. -/
theorem IH_tail :
    0 < (1 - (p : ℝ)) / 4 * (2 * Ktau p) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) * (mu p {X | n < It X 1}).toReal) atTop
        (𝓝 ((1 - (p : ℝ)) / 4 * (2 * Ktau p))) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  haveI := isProb_QI hHJ hp0 hp1 C
  have hK : 0 < Ktau p := by
    have := A_pos hp0 hp1; have := a2_pos hp0 hp1; unfold Ktau; positivity
  set c : ℝ := (1 - (p : ℝ)) / 4
  have hc : 0 < c := by simp only [c]; linarith
  refine ⟨by positivity, ?_⟩
  have hconv : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun m : ℕ => ∑' z, (convPow (nuI p) m z).toReal *
      f ((fun z : ℕ × ℤ => (z.1 : ℝ)) z / (m : ℝ) ^ (1 / (1 / 2 : ℝ)))) atTop
      (𝓝 (∫ x, f x ∂(QI p))) := by
    intro f
    have e : ∀ m : ℕ, (m : ℝ) ^ (1 / (1 / 2 : ℝ)) = (m : ℝ) ^ 2 := by
      intro m; rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, rpow_two]
    simp_rw [e]
    refine (IH_weak hSC hLC hHJ Shi Shi2 hp0 hp1 f).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact integral_It hLC C hm (fun k => f ((k : ℝ) / (m : ℝ) ^ 2))
      ⟨‖f‖, fun k => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
  have hQ : ∀ x : ℝ, 0 < x → (QI p).real (Ioi x) =
      ∫ t in Ioi (x / c ^ 2), Ktau p * t ^ (-(3 / 2) : ℝ) * exp (-a1JL p / t) := by
    intro x hx
    have hpre : (fun t : ℝ => c ^ 2 * t) ⁻¹' Ioi x = Ioi (x / c ^ 2) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioi]
      rw [div_lt_iff₀ (by positivity), mul_comm]
    rw [measureReal_def, QI, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi, hpre,
      muG_fst_Ioi hp0 hp1 (by positivity), ENNReal.toReal_ofReal]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have : 0 < t := lt_trans (show (0 : ℝ) < x / c ^ 2 by positivity) ht
    positivity
  have hup : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ) * (QI p).real (Ioi x)) atTop
      (𝓝 (c * (2 * Ktau p))) := by
    have hlim := (tendsto_tau_tail (K := Ktau p) (a := a1JL p) hK.le (a1_pos hp0 hp1).le).comp
      (tendsto_id.atTop_div_const (show 0 < c ^ 2 by positivity))
    refine (hlim.const_mul c).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp, id]
    rw [hQ x hx, div_rpow hx.le (by positivity), ← rpow_natCast, ← rpow_mul hc.le]
    norm_num
    field_simp
  have hlow : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ) * (QI p).real (Iio (-x))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have hpre : (fun t : ℝ => c ^ 2 * t) ⁻¹' Iio (-x) = Iio (-(x / c ^ 2)) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Iio]
      rw [neg_div', lt_div_iff₀ (by positivity), mul_comm]
    rw [measureReal_def, QI, Measure.map_apply (measurable_const_mul _) measurableSet_Iio, hpre,
      muG_fst_Iio hp0 hp1 (by positivity)]
    simp
  have := (hNA (nuI p) (tsum_nuI_one hLC C) (fun z => (z.1 : ℝ)) (Or.inl rfl) (1 / 2)
    (by norm_num) (by norm_num) (QI p) hconv (c * (2 * Ktau p)) 0 (by positivity) hup hlow).1
  refine this.congr fun n => ?_
  congr 2
  rw [show (∑' z, if (n : ℝ) < (fun z : ℕ × ℤ => (z.1 : ℝ)) z then nuI p z else 0) =
      ∑' z, {z : ℕ × ℤ | n < z.1}.indicator (nuI p) z from tsum_congr fun z => by
    by_cases h : n < z.1
    · rw [if_pos (by dsimp only; exact_mod_cast h),
        Set.indicator_of_mem (show z ∈ {z : ℕ × ℤ | n < z.1} from h)]
    · rw [if_neg (by dsimp only; exact_mod_cast h),
        Set.indicator_of_notMem (show z ∉ {z : ℕ × ℤ | n < z.1} from h)], tsum_nuI hLC C]
  rfl

end tail

end FK2
end GMS
