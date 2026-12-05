import GMSFK2.JLConv

/-!
# `J_m^H < ∞` a.s.

`P(J_m^H < ∞) = ρ^m`, where `ρ = P(J_1^H < ∞)` (`mu_HJ_pow`). If `ρ < 1`, then for
`f(x, y) = min 1 (max 0 x)` we get `E f(m^{−2}J_m^H, ·) ≤ ρ^m → 0`. But by `JH_law` this tends to
`E f(τ, ·) > 0`, since `τ > 0` a.s. So `ρ = 1`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- `z ↦ min 1 (max 0 z.1)`. -/
def fclip : ℝ × ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min 1 (max 0 z.1), by fun_prop⟩ 1 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;>
      · have h1 := min_le_left 1 (max 0 x.1); have h2 := min_le_left 1 (max 0 y.1)
        have h3 : 0 ≤ min 1 (max 0 x.1) := le_min zero_le_one (le_max_left _ _)
        have h4 : 0 ≤ min 1 (max 0 y.1) := le_min zero_le_one (le_max_left _ _)
        linarith

lemma fclip_apply (z : ℝ × ℝ) : fclip z = min 1 (max 0 z.1) := rfl

lemma fclip_nonneg (z : ℝ × ℝ) : 0 ≤ fclip z := by
  rw [fclip_apply]; exact le_min zero_le_one (le_max_left _ _)

lemma fclip_le_one (z : ℝ × ℝ) : fclip z ≤ 1 := by
  rw [fclip_apply]; exact min_le_left _ _

lemma integrable_fclip_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ × ℝ} (hg : AEStronglyMeasurable (fun x => fclip (g x)) μ) :
    Integrable (fun x => fclip (g x)) μ :=
  Integrable.of_bound hg 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fclip_nonneg _)]; exact fclip_le_one _)

lemma tauU_pos (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ᵐ ω ∂C.P, 0 < tauU C.B p ω := by
  filter_upwards [hLC C.P C.B C.hB C.hind p] with ω hτ
  obtain ⟨τ, hτ0, hτ1, hτb, -⟩ := hτ
  have htau : tauU C.B p ω = τ := by
    refine IsLeast.csInf_eq ⟨⟨hτ0.le, hτ1.ge⟩, fun s hs => ?_⟩
    by_contra hc; push Not at hc
    exact absurd hs.2 (not_le.2 (hτb s hs.1 hc))
  rw [htau]; exact hτ0

/-- **`J_1^H < ∞` a.s.** -/
theorem mu_HJ_one (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    mu p (HJ 1) = 1 := by
  set ρ := mu p (HJ 1)
  have hρ1 : ρ ≤ 1 := prob_le_one
  by_contra hne
  have hlt : ρ < 1 := lt_of_le_of_ne hρ1 hne
  -- upper bound by `ρ^m`
  have hub : ∀ m, 1 ≤ m → ∫ X, fclip (JLpair m X) ∂(mu p) ≤ (ρ ^ m).toReal := by
    intro m hm
    have hHJ : HJ m = (fun X => JH X m) ⁻¹' Set.Ici 1 := rfl
    rw [← mu_HJ_pow p hm, hHJ, ← measureReal_def,
      ← integral_indicator_one ((measurable_JH m) measurableSet_Ici)]
    refine integral_mono (integrable_fclip_comp
      (fclip.continuous.measurable.comp (measurable_JLpair m)).aestronglyMeasurable)
      ((integrable_const 1).indicator
      ((measurable_JH m) measurableSet_Ici)) fun X => ?_
    rw [fclip_apply]
    by_cases h : 1 ≤ JH X m
    · rw [Set.indicator_of_mem (show X ∈ (fun X => JH X m) ⁻¹' Set.Ici 1 from h)]
      exact min_le_left _ _
    · rw [Set.indicator_of_notMem (show X ∉ (fun X => JH X m) ⁻¹' Set.Ici 1 from h)]
      push Not at h
      have : JH X m = 0 := by omega
      simp [JLpair, this]
  have hρm : Tendsto (fun m : ℕ => (ρ ^ m).toReal) atTop (𝓝 0) := by
    simp_rw [ENNReal.toReal_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg
      ((ENNReal.toReal_lt_toReal (hρ1.trans_lt ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 hlt
        |>.trans_eq ENNReal.toReal_one)
  -- the limit is `≤ 0`
  have hlim := JH_law hLC C fclip
  have hle : ∫ ω, fclip (JLlimit C.B p ω) ∂C.P ≤ 0 :=
    le_of_tendsto_of_tendsto' hlim hρm fun m => by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        -- `m = 0`: compare with the bound at `0` trivially via `ρ^0 = 1`
        simp only [pow_zero, ENNReal.toReal_one]
        calc ∫ X, fclip (JLpair 0 X) ∂(mu p) ≤ ∫ X, (1 : ℝ) ∂(mu p) :=
              integral_mono (integrable_fclip_comp
                (fclip.continuous.measurable.comp (measurable_JLpair 0)).aestronglyMeasurable)
                (integrable_const 1) fun X => by
                rw [fclip_apply]; exact min_le_left _ _
          _ = 1 := by simp
      · exact hub m hpos
  -- but it is `> 0`
  have hpos : 0 < ∫ ω, fclip (JLlimit C.B p ω) ∂C.P := by
    have hnn : 0 ≤ᵐ[C.P] fun ω => fclip (JLlimit C.B p ω) := ae_of_all _ fun ω =>
      fclip_nonneg _
    have hpos' : ∀ᵐ ω ∂C.P, 0 < fclip (JLlimit C.B p ω) := by
      filter_upwards [tauU_pos hLC C] with ω hω
      rw [fclip_apply]
      exact lt_min one_pos (lt_max_of_lt_right hω)
    -- the integral of an a.e. positive integrable function is positive
    have hint : Integrable (fun ω => fclip (JLlimit C.B p ω)) C.P := by
      refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
      · -- measurability of the limit as an a.e. limit
        have := JH_law_ae hLC C
        refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun m ω =>
          fclip (JLpair m (C.Xs (m ^ 2) ω))) (fun m => ?_) ?_
        · exact (fclip.continuous.measurable.comp
            ((measurable_JLpair m).comp (C.hXm _))).aestronglyMeasurable
        · filter_upwards [this] with ω hω
          exact (fclip.continuous.tendsto _).comp hω
      · rw [fclip_apply, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
    have : Function.support (fun ω => fclip (JLlimit C.B p ω)) =ᵐ[C.P] (Set.univ : Set C.Ω) := by
      filter_upwards [hpos'] with ω hω
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact hω.ne'
    rw [measure_congr this]; simp
  linarith

end FK2
end GMS
