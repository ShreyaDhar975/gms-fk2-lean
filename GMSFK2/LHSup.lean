import GMSFK2.LBounds
import GMSFK2.JHSup

/-!
# `prop-J^H-sup`, length part: `P(|L_m^H| ≥ R) ≤ C m / R`

`eqn-J^H-sup-length`. The tail inputs come from `LH_tail`, and tightness of `L_m^H/m` from
`conv_marginal`. The conclusion then follows from `iid_length`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Finset Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- A continuous `[0,1]`-valued cutoff: `0` on `|x| ≤ a`, `1` on `|x| ≥ a + 1`. -/
def clip (a : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 (|x| - a)),
      continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))⟩ 1
    (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := min_le_left 1 (max 0 (|x| - a))
      have h2 : 0 ≤ min 1 (max 0 (|x| - a)) := le_min zero_le_one (le_max_left _ _)
      have h3 := min_le_left 1 (max 0 (|y| - a))
      have h4 : 0 ≤ min 1 (max 0 (|y| - a)) := le_min zero_le_one (le_max_left _ _)
      rw [abs_sub_le_iff]; constructor <;> linarith)

lemma clip_apply (a x : ℝ) : clip a x = min 1 (max 0 (|x| - a)) := rfl

lemma clip_nonneg (a x : ℝ) : 0 ≤ clip a x := le_min zero_le_one (le_max_left _ _)

lemma clip_le_one (a x : ℝ) : clip a x ≤ 1 := min_le_left _ _

lemma clip_eq_one {a x : ℝ} (h : a + 1 ≤ |x|) : clip a x = 1 :=
  le_antisymm (clip_le_one a x) (by
    rw [clip_apply]; exact le_min le_rfl (le_max_of_le_right (by linarith)))

lemma clip_eq_zero {a x : ℝ} (h : |x| ≤ a) : clip a x = 0 := by
  rw [clip_apply, max_eq_left (by linarith), min_eq_right zero_le_one]

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hSC hLC hHJ hNA hp0 hp1

lemma nuJL_snd_tail : ∃ C1 : ℝ,
    ∀ j : ℕ, (pmfMeasure (nuJL p) {z | j + 1 ≤ z.2.natAbs}).toReal ≤ C1 / (j + 1) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  obtain ⟨-, hup, hlo⟩ := LH_tail hSC hLC hHJ hNA hp0 hp1
  obtain ⟨D1, hD1⟩ := hup.bddAbove_range
  obtain ⟨D2, hD2⟩ := hlo.bddAbove_range
  have hD1' : ∀ n : ℕ, (n : ℝ) * (mu p {X | (n : ℤ) < LH X 1}).toReal ≤ D1 :=
    fun n => hD1 (Set.mem_range_self n)
  have hD2' : ∀ n : ℕ, (n : ℝ) * (mu p {X | LH X 1 ≤ -(n : ℤ)}).toReal ≤ D2 :=
    fun n => hD2 (Set.mem_range_self n)
  refine ⟨D1 + 1 + D2, fun j => ?_⟩
  have hpos : (0 : ℝ) < j + 1 := by positivity
  rw [pmf_nuJL p hLC C, le_div_iff₀ hpos]
  have hsub : {X | (JH X 1, LH X 1) ∈ {z : ℕ × ℤ | j + 1 ≤ z.2.natAbs}} ⊆
      {X | (j : ℤ) < LH X 1} ∪ {X | LH X 1 ≤ -((j + 1 : ℕ) : ℤ)} := by
    intro X hX
    have hX' : j + 1 ≤ (LH X 1).natAbs := hX
    simp only [Set.mem_union, Set.mem_setOf_eq]
    omega
  have hle : (mu p {X | (JH X 1, LH X 1) ∈ {z : ℕ × ℤ | j + 1 ≤ z.2.natAbs}}).toReal ≤
      (mu p {X | (j : ℤ) < LH X 1}).toReal + (mu p {X | LH X 1 ≤ -((j + 1 : ℕ) : ℤ)}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans (measure_union_le _ _))
  have h1 := hD1' j
  have h2 := hD2' (j + 1)
  have hc : (((j + 1 : ℕ)) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hc] at h2
  have hP1 := toReal_le_one' (μ := mu p) {X | (j : ℤ) < LH X 1}
  nlinarith [mul_le_mul_of_nonneg_right hle hpos.le]

lemma LH_tight : ∃ M : ℝ, ∃ n0 : ℕ, ∀ m : ℕ, n0 ≤ m →
    (iidP (nuJL p)).real {ω | M * m < |SL m ω|} ≤ 1 / 8 := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  set Q := (C.P.map (JLlimit C.B p)).map Prod.snd
  -- tails of `Q`
  set T : ℕ → Set ℝ := fun k => {x | (k : ℝ) < |x|}
  have hTm : ∀ k, MeasurableSet (T k) := fun k =>
    measurableSet_lt measurable_const continuous_abs.measurable
  have hTanti : Antitone T := fun a b hab x hx => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact lt_of_le_of_lt this hx
  have hTinter : ⋂ k, T k = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, not_lt.2 hk⟩
  have hlimT := tendsto_measure_iInter_atTop (μ := Q) (fun k => (hTm k).nullMeasurableSet)
    hTanti ⟨0, measure_ne_top _ _⟩
  rw [hTinter, measure_empty] at hlimT
  have hlimT' : Tendsto (fun k => Q.real (T k)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlimT
    rw [ENNReal.toReal_zero] at this
    exact this
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hlimT'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16
    by norm_num)))
  have hk0' := hk0 k0 le_rfl
  set f := clip (k0 : ℝ)
  have hfQ : ∫ x, f x ∂Q < 1 / 8 := by
    have hle : ∫ x, f x ∂Q ≤ ∫ x, (T k0).indicator 1 x ∂Q := by
      refine integral_mono (f.integrable Q) ((integrable_const (1 : ℝ)).indicator (hTm k0))
        fun x => ?_
      by_cases hx : x ∈ T k0
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact clip_le_one _ _
      · rw [Set.indicator_of_notMem hx, clip_eq_zero (not_lt.1 hx)]
    rw [integral_indicator_one (hTm k0)] at hle
    linarith
  -- convergence of `E f(L_m / m)`
  have hconv := conv_marginal hLC C Prod.snd continuous_snd (fun z => (z.2 : ℝ)) (fun m => (m : ℝ))
    (fun m z => rfl) f
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((hconv.eventually (gt_mem_nhds hfQ)).and
    (eventually_ge_atTop 1))
  refine ⟨k0 + 1, n0, fun m hm => ?_⟩
  obtain ⟨hlt, hm1⟩ := hn0 m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set F : ℕ × ℤ → ℝ := fun z => f ((z.2 : ℝ) / m)
  have hF : ∃ M, ∀ z, |F z| ≤ M := ⟨1, fun z => by
    rw [abs_of_nonneg (clip_nonneg _ _)]; exact clip_le_one _ _⟩
  have hint := integral_JHLH p hm1 hLC C F hF
  have hS : MeasurableSet {z : ℕ × ℤ | ((k0 : ℝ) + 1) * m < |(z.2 : ℝ)|} :=
    (Set.to_countable _).measurableSet
  have e : (iidP (nuJL p)).real {ω | ((k0 : ℝ) + 1) * m < |SL m ω|} =
      (mu p).real {X | (JH X m, LH X m) ∈ {z : ℕ × ℤ | ((k0 : ℝ) + 1) * m < |(z.2 : ℝ)|}} := by
    rw [measureReal_def, measureReal_def, mu_JHLH_iid p hm1 hLC C]; rfl
  rw [e]
  have hpre : MeasurableSet {X | (JH X m, LH X m) ∈ {z : ℕ × ℤ | ((k0 : ℝ) + 1) * m < |(z.2 : ℝ)|}} :=
    (measurable_JHLH m) hS
  rw [← integral_indicator_one hpre]
  have hFi : Integrable (fun X => F (JH X m, LH X m)) (mu p) :=
    Integrable.of_bound ((measurable_of_countable F).comp (measurable_JHLH m)).aestronglyMeasurable
      1 (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg _ _)]; exact clip_le_one _ _)
  refine le_of_lt (lt_of_le_of_lt (integral_mono ((integrable_const (1 : ℝ)).indicator hpre) hFi
    fun X => ?_) (hint ▸ hlt))
  by_cases hX : X ∈ {X | (JH X m, LH X m) ∈ {z : ℕ × ℤ | ((k0 : ℝ) + 1) * m < |(z.2 : ℝ)|}}
  · rw [Set.indicator_of_mem hX, Pi.one_apply]
    have hX' : ((k0 : ℝ) + 1) * m < |(LH X m : ℝ)| := hX
    refine (clip_eq_one ?_).symm.le
    rw [abs_div, Nat.abs_cast, le_div_iff₀ hm0]
    linarith
  · rw [Set.indicator_of_notMem hX]; exact clip_nonneg _ _

/-- **`(eqn-J^H-sup-length)`.** `P(|L_m^H| ≥ R) ≤ C m / R`. -/
theorem LH_sup : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ R : ℝ, 0 < R →
    (mu p).real {X | R ≤ |(LH X m : ℝ)|} ≤ C * m / R := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  obtain ⟨C1, hT⟩ := nuJL_snd_tail hSC hLC hHJ hNA hp0 hp1
  obtain ⟨M, n0, hTight⟩ := LH_tight hSC hLC hHJ hNA hp0 hp1
  obtain ⟨C', hC'⟩ := iid_length (tsum_nuJL_one p hLC C) C1 hT M n0 hTight
  refine ⟨C', fun m hm R hR => ?_⟩
  have e : {X | R ≤ |(LH X m : ℝ)|} = {X | (JH X m, LH X m) ∈ {z : ℕ × ℤ | R ≤ |(z.2 : ℝ)|}} :=
    rfl
  rw [e, measureReal_def, mu_JHLH_iid p hm hLC C, ← measureReal_def]
  exact hC' m R hR

end main

end FK2
end GMS
