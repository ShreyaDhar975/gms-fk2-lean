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

end FK2
end GMS
