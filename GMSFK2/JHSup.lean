import GMSFK2.IIDBounds
import GMSFK2.JHTails

/-!
# `prop-J^H-sup`: tail bounds for `J_m^H`

* `JH_sup_big`: `P(J_m^H ≥ R) ≤ C m R^{-1/2}` (`eqn-J^H-sup-big`).
* `JH_sup_small`: `P(J_m^H ≤ T) ≤ exp(-a m² / T)` (`eqn-J^H-sup-small`, with `T = R^{-1}`).

The paper couples `J_m^H` increments with `1/2`-stable variables. Here we transfer to the iid
model (`mu_JHLH_iid`) and use the elementary bounds of `IIDBounds`. The tail inputs come from
`JH_tail`. The constant `a` depends on `p` through the lower tail constant (the paper's
"universal" is not justified by its own argument).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Finset Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- Events of `(J_m^H, L_m^H)` have the same probability as in the iid model. -/
lemma mu_JHLH_iid (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (hLC : Imported.LevelCross)
    (C : Coupling p) (S : Set (ℕ × ℤ)) :
    mu p {X | (JH X m, LH X m) ∈ S} = iidP (nuJL p) {ω | Ssum m ω ∈ S} := by
  rw [iidP_Ssum_mem (tsum_nuJL_one p hLC C)]
  have e : ∀ z, S.indicator (convPow (nuJL p) m) z =
      S.indicator (fun z => (mu p).map (fun X => (JH X m, LH X m)) {z}) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mu_JHLH_singleton p hm hLC C z]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  simp_rw [e]
  rw [Measure.tsum_indicator_apply_singleton _ S (Set.to_countable S).measurableSet,
    Measure.map_apply (measurable_JHLH m) (Set.to_countable S).measurableSet]
  rfl

lemma pmf_nuJL (p : unitInterval) (hLC : Imported.LevelCross) (C : Coupling p)
    (S : Set (ℕ × ℤ)) : pmfMeasure (nuJL p) S = mu p {X | (JH X 1, LH X 1) ∈ S} := by
  rw [pmfMeasure_apply, tsum_nuJL p hLC C]

lemma nuJL_zero (p : unitInterval) (hLC : Imported.LevelCross) (C : Coupling p) :
    pmfMeasure (nuJL p) {z | z.1 = 0} = 0 := by
  rw [pmf_nuJL p hLC C]
  have hmeas : MeasurableSet (HJ 1) := (measurable_JH 1) measurableSet_Ici
  refine measure_mono_null (fun X hX => ?_) ((prob_compl_eq_zero_iff hmeas).2 (mu_HJ_one hLC C))
  have h0 : JH X 1 = 0 := hX
  show ¬ (1 ≤ JH X 1)
  omega

lemma toReal_le_one' {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (s : Set α) : (μ s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hSC hLC hHJ hNA hp0 hp1

lemma nuJL_upper : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℕ, (pmfMeasure (nuJL p) {z | k + 1 ≤ z.1}).toReal ≤ C / √((k : ℝ) + 1) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  obtain ⟨-, hlim⟩ := JH_tail hSC hLC hHJ hNA hp0 hp1
  obtain ⟨D, hD⟩ := hlim.bddAbove_range
  have hD' : ∀ n : ℕ, √(n : ℝ) * (mu p {X | n < JH X 1}).toReal ≤ D := fun n => by
    have h := hD (Set.mem_range_self n)
    rw [Real.sqrt_eq_rpow]; exact h
  have hD0 : 0 ≤ D := by have := hD' 0; simpa using this
  refine ⟨2 * D + 1, by linarith, fun k => ?_⟩
  have hpos : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [pmf_nuJL p hLC C, le_div_iff₀ hpos]
  have e : {X | (JH X 1, LH X 1) ∈ {z : ℕ × ℤ | k + 1 ≤ z.1}} = {X | k < JH X 1} := by
    ext X; exact Nat.succ_le_iff
  rw [e]
  have hP0 : 0 ≤ (mu p {X | k < JH X 1}).toReal := ENNReal.toReal_nonneg
  have hP1 := toReal_le_one' (μ := mu p) {X | k < JH X 1}
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one]; linarith
  · have h2 : √((k : ℝ) + 1) ≤ 2 * √(k : ℝ) := by
      rw [show (2 : ℝ) * √k = √(4 * k) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact Real.sqrt_le_sqrt (by linarith)
    have := hD' k
    nlinarith [mul_le_mul_of_nonneg_left h2 hP0]

lemma nuJL_lower : ∃ c : ℝ, 0 < c ∧
    ∀ t : ℝ, 1 ≤ t → c / √t ≤ (pmfMeasure (nuJL p) {z | t ≤ (z.1 : ℝ)}).toReal := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  obtain ⟨hK2, hlim⟩ := JH_tail hSC hLC hHJ hNA hp0 hp1
  have hK : 0 < Ktau p := by linarith
  have hev := hlim.eventually (lt_mem_nhds (show Ktau p < 2 * Ktau p by linarith))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  have hn01 : 1 ≤ n0 := (hn0 n0 le_rfl).2
  refine ⟨Ktau p / √(2 * n0), div_pos hK (Real.sqrt_pos.2 (by positivity)), fun t ht => ?_⟩
  have hc1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  set n := n0 * ⌈t⌉₊ with hndef
  have hn : n0 ≤ n := Nat.le_mul_of_pos_right _ hc1
  obtain ⟨hKn, hn1⟩ := hn0 n hn
  rw [← Real.sqrt_eq_rpow] at hKn
  have hceil : t ≤ ⌈t⌉₊ := Nat.le_ceil t
  have hceil2 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn0r : (1 : ℝ) ≤ n0 := by exact_mod_cast hn01
  have hnr : (n : ℝ) = n0 * ⌈t⌉₊ := by rw [hndef]; push_cast; ring
  have htn : t ≤ n := by rw [hnr]; nlinarith
  have hn2 : (n : ℝ) ≤ 2 * n0 * t := by rw [hnr]; nlinarith
  have hmono : (mu p {X | n < JH X 1}).toReal ≤
      (pmfMeasure (nuJL p) {z | t ≤ (z.1 : ℝ)}).toReal := by
    rw [pmf_nuJL p hLC C]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_)
    have : (n : ℝ) < JH X 1 := by exact_mod_cast hX
    show t ≤ ((JH X 1 : ℕ) : ℝ)
    linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have h1 : Ktau p / √(n : ℝ) ≤ (mu p {X | n < JH X 1}).toReal := by
    rw [div_le_iff₀ hsn]; linarith
  have h2 : Ktau p / √(2 * n0) / √t ≤ Ktau p / √(n : ℝ) := by
    rw [div_div, ← Real.sqrt_mul (by positivity)]
    exact div_le_div_of_nonneg_left hK.le hsn (Real.sqrt_le_sqrt hn2)
  linarith

/-- **`(eqn-J^H-sup-big)`.** `P(J_m^H ≥ R) ≤ C m R^{-1/2}`. -/
theorem JH_sup_big : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ R : ℝ, 0 < R →
    (mu p).real {X | R ≤ (JH X m : ℝ)} ≤ C * m / √R := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  obtain ⟨C', hC'0, hC'⟩ := nuJL_upper hSC hLC hHJ hNA hp0 hp1
  refine ⟨2 * C', fun m hm R hR => ?_⟩
  set N := ⌈R⌉₊
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hR).ne'
  have e : {X | R ≤ (JH X m : ℝ)} = {X | (JH X m, LH X m) ∈ {z : ℕ × ℤ | N ≤ z.1}} := by
    ext X; exact (Nat.ceil_le (a := R) (n := JH X m)).symm
  rw [e, measureReal_def, mu_JHLH_iid p hm hLC C, ← measureReal_def]
  refine (iid_big (tsum_nuJL_one p hLC C) C' hC' m N hN).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hR)
    (Real.sqrt_le_sqrt (Nat.le_ceil R))

/-- **`(eqn-J^H-sup-small)`.** `P(J_m^H ≤ T) ≤ exp(-a m² / T)`; with `T = R^{-1}` this is
`exp(-a R m²)`. -/
theorem JH_sup_small : ∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, 1 ≤ m → ∀ T : ℝ, 0 < T →
    (mu p).real {X | (JH X m : ℝ) ≤ T} ≤ exp (-a * (m : ℝ) ^ 2 / T) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  obtain ⟨c, hc, hL⟩ := nuJL_lower hSC hLC hHJ hNA hp0 hp1
  have he1 : exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [exp_zero] at this
  have hb : 0 < (1 - exp (-1)) * c := mul_pos (by linarith) hc
  refine ⟨((1 - exp (-1)) * c) ^ 2 / 4, by positivity, fun m hm T hT => ?_⟩
  have e : {X | (JH X m : ℝ) ≤ T} = {X | (JH X m, LH X m) ∈ {z : ℕ × ℤ | (z.1 : ℝ) ≤ T}} := rfl
  rw [e, measureReal_def, mu_JHLH_iid p hm hLC C, ← measureReal_def]
  exact iid_small (tsum_nuJL_one p hLC C) c hc (nuJL_zero p hLC C) hL m T hT

end main

end FK2
end GMS
