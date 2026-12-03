import GMSFK2.Basic

/-!
# Lemma `prop-subsequence-law`

Let `S_m` be nondecreasing and nonnegative in `m`. Let `N_n` be integer-valued random variables
with `N_n / n → q > 0` a.s., and set `Ŝ_n = S_{N_n}`. If `n^{−α} Ŝ_n → X` in law, then
`m^{−α} S_m → q^{−α} X` in law.

Convergence in law is stated through the tails `P(· > a)` at the continuity points `a` of the
limit (`TailConv`), as in the paper's proof. The paper assumes `(ξ_j)` iid, but the proof uses
only that the partial sums are monotone and nonnegative, which are the hypotheses here.

Helpers:
* `exists_nonatom`: every open interval contains a non-atom of a real random variable;
* `prob_tendsto_zero_of_ae`: events that a.s. fail eventually have probability `→ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace GMS
namespace FK2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Convergence in law of real random variables, through tails at continuity points. -/
def TailConv (P : Measure Ω) (Y : ℕ → Ω → ℝ) (X : Ω → ℝ) : Prop :=
  ∀ a : ℝ, P {ω | X ω = a} = 0 →
    Tendsto (fun n => P.real {ω | a < Y n ω}) atTop (𝓝 (P.real {ω | a < X ω}))

/-- Every open interval contains a non-atom of `X`. -/
lemma exists_nonatom {X : Ω → ℝ} (hX : Measurable X) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, P {ω | X ω = c} = 0 := by
  have hm : ∀ c : ℝ, MeasurableSet {ω | X ω = c} := fun c => hX (measurableSet_singleton c)
  have hd : Pairwise (Function.onFun Disjoint fun c : ℝ => {ω | X ω = c}) := by
    intro c d hcd
    exact Set.disjoint_left.2 fun ω h1 h2 => hcd (h1.symm.trans h2)
  have key := Measure.countable_meas_pos_of_disjoint_iUnion (μ := P) hm hd
  have aux := measure_sdiff_null (s := Ioo a b) (Set.Countable.measure_zero key volume)
  have len_pos : 0 < volume (Ioo a b \ {c | 0 < P {ω | X ω = c}}) := by
    rw [aux, Real.volume_Ioo]; simpa using hab
  obtain ⟨c, hc1, hc2⟩ := nonempty_of_measure_ne_zero len_pos.ne'
  exact ⟨c, hc1, by simpa using hc2⟩

/-- If `E_n` a.s. holds eventually, then `P(E_nᶜ) → 0`. -/
lemma prob_tendsto_zero_of_ae {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ E n) :
    Tendsto (fun n => P.real (E n)ᶜ) atTop (𝓝 0) := by
  have hind : ∀ᵐ ω ∂P, Tendsto (fun n => (E n)ᶜ.indicator (fun _ => (1 : ℝ)) ω) atTop (𝓝 0) := by
    filter_upwards [h] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    simp [Set.indicator_of_notMem (show ω ∉ (E n)ᶜ from fun h => h hn)]
  have := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
    (fun n => (Measurable.indicator measurable_const (hE n).compl).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ (E n)ᶜ <;> simp [hω]) hind
  simp only [integral_zero] at this
  refine this.congr fun n => ?_
  rw [integral_indicator (hE n).compl]
  simp [Measure.real]

/-! ### Tail approximation of the limit -/

/-- The tail `P(X > b)` is approximated from below by tails at non-atoms `t < b`. -/
lemma tail_approx_below {X : Ω → ℝ} (hX : Measurable X) {b : ℝ} (hb : P {ω | X ω = b} = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t < b, P {ω | X ω = t} = 0 ∧ P.real {ω | t < X ω} < P.real {ω | b < X ω} + ε := by
  set A : ℕ → Set Ω := fun k => {ω | b - 1 / ((k : ℝ) + 1) < X ω}
  have hA : Antitone A := by
    intro k l hkl ω hω
    simp only [A, mem_setOf_eq] at hω ⊢
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hInter : (⋂ k, A k) = {ω | b ≤ X ω} := by
    ext ω
    simp only [A, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := h k
      linarith
    · intro h k
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hAm : ∀ k, NullMeasurableSet (A k) P := fun k =>
    (measurableSet_lt measurable_const hX).nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := A) hAm hA ⟨0, measure_ne_top P _⟩
  rw [hInter] at hlim
  have hle : P {ω | b ≤ X ω} = P {ω | b < X ω} := by
    have : {ω | b ≤ X ω} = {ω | b < X ω} ∪ {ω | X ω = b} := by
      ext ω; simp only [mem_setOf_eq, mem_union]; constructor
      · intro h; rcases eq_or_lt_of_le h with e | e
        · exact Or.inr e.symm
        · exact Or.inl e
      · rintro (h | h); exacts [h.le, h.ge]
    rw [this]
    refine le_antisymm ((measure_union_le _ _).trans (by rw [hb, add_zero])) (measure_mono subset_union_left)
  rw [hle] at hlim
  have hlimR : Tendsto (fun k => P.real (A k)) atTop (𝓝 (P.real {ω | b < X ω})) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim
  obtain ⟨k, hk⟩ := (hlimR.eventually (gt_mem_nhds (show P.real {ω | b < X ω} <
    P.real {ω | b < X ω} + ε by linarith))).exists
  obtain ⟨t, ht, hna⟩ := exists_nonatom (P := P) hX (show b - 1 / ((k : ℝ) + 1) < b by
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith)
  refine ⟨t, ht.2, hna, lt_of_le_of_lt ?_ hk⟩
  exact measureReal_mono (fun ω hω => by simp only [A, mem_setOf_eq] at hω ⊢; linarith [ht.1])

/-- The tail `P(X > b)` is approximated from above by tails at non-atoms `t > b`. -/
lemma tail_approx_above {X : Ω → ℝ} (hX : Measurable X) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > b, P {ω | X ω = t} = 0 ∧ P.real {ω | b < X ω} - ε < P.real {ω | t < X ω} := by
  set B : ℕ → Set Ω := fun k => {ω | b + 1 / ((k : ℝ) + 1) < X ω}
  have hB : Monotone B := by
    intro k l hkl ω hω
    simp only [B, mem_setOf_eq] at hω ⊢
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
    linarith
  have hUnion : (⋃ k, B k) = {ω | b < X ω} := by
    ext ω
    simp only [B, mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨k, hk⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨k, by linarith⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) (s := B) hB
  rw [hUnion] at hlim
  have hlimR : Tendsto (fun k => P.real (B k)) atTop (𝓝 (P.real {ω | b < X ω})) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim
  obtain ⟨k, hk⟩ := (hlimR.eventually (lt_mem_nhds (show P.real {ω | b < X ω} - ε <
    P.real {ω | b < X ω} by linarith))).exists
  obtain ⟨t, ht, hna⟩ := exists_nonatom (P := P) hX (show b < b + 1 / ((k : ℝ) + 1) by
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith)
  refine ⟨t, ht.1, hna, lt_of_lt_of_le hk ?_⟩
  exact measureReal_mono (fun ω hω => by simp only [B, mem_setOf_eq] at hω ⊢; linarith [ht.2])

end FK2
end GMS
