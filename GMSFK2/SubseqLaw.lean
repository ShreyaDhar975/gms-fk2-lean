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

/-! ### The lemma -/

/-- A real number `ρ ∈ (0, 1)` with `ρ^α > θ`, for `θ < 1`. -/
lemma exists_rpow_gt {α θ : ℝ} (hα : 0 < α) (hθ : θ < 1) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ θ < ρ ^ α := by
  have hc : ContinuousAt (fun ρ : ℝ => ρ ^ α) 1 := Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
  have hev := hc.eventually (lt_mem_nhds (show θ < (1 : ℝ) ^ α by rw [Real.one_rpow]; exact hθ))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨max (1 / 2) (1 - δ / 2), by positivity, max_lt (by norm_num) (by linarith), hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := le_max_right (1 / 2 : ℝ) (1 - δ / 2); linarith
  · have := max_lt (show (1 / 2 : ℝ) < 1 by norm_num) (show 1 - δ / 2 < 1 by linarith); linarith

/-- A real number `ρ > 1` with `ρ^α < θ`, for `θ > 1`. -/
lemma exists_rpow_lt {α θ : ℝ} (hα : 0 < α) (hθ : 1 < θ) :
    ∃ ρ, 1 < ρ ∧ ρ ^ α < θ := by
  have hc : ContinuousAt (fun ρ : ℝ => ρ ^ α) 1 := Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
  have hev := hc.eventually (gt_mem_nhds (show (1 : ℝ) ^ α < θ by rw [Real.one_rpow]; exact hθ))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨1 + δ / 2, by linarith, hball ?_⟩
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The setting of Lemma `prop-subsequence-law`. -/
structure SubseqSetting (P : Measure Ω) (α q : ℝ) (S : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (X : Ω → ℝ) :
    Prop where
  hα : 0 < α
  hq : 0 < q
  hSm : ∀ m, Measurable (S m)
  hS0 : ∀ m ω, 0 ≤ S m ω
  mono : ∀ ω, Monotone fun m => S m ω
  hNm : ∀ n, Measurable (N n)
  hN : ∀ᵐ ω ∂P, Tendsto (fun n => (N n ω : ℝ) / n) atTop (𝓝 q)
  hX : Measurable X
  conv : TailConv P (fun n ω => (n : ℝ) ^ (-α) * S (N n ω) ω) X

lemma rpow_neg_mul_lt_iff {m a s α : ℝ} (hm : 0 < m) :
    a < m ^ (-α) * s ↔ a * m ^ α < s := by
  rw [Real.rpow_neg hm.le, ← div_eq_inv_mul, lt_div_iff₀ (Real.rpow_pos_of_pos hm α)]

/-- The upper bound. -/
lemma SubseqSetting.upper {α q : ℝ} {S : ℕ → Ω → ℝ} {N : ℕ → Ω → ℕ} {X : Ω → ℝ}
    (H : SubseqSetting P α q S N X) {a t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t)
    (htb : t < a / q ^ (-α)) (hna : P {ω | X ω = t} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, P.real {ω | a < (m : ℝ) ^ (-α) * S m ω} < P.real {ω | t < X ω} + ε := by
  have hα := H.hα
  have hq := H.hq
  set c := q ^ (-α) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hq _
  set b := a / c
  have hb0 : 0 < b := div_pos ha hc0
  obtain ⟨ρ, hρ0, hρ1, hρθ⟩ := exists_rpow_gt hα (show t / b < 1 by rw [div_lt_one hb0]; exact htb)
  set ρ' := (1 + ρ) / 2
  have hρ' : ρ < ρ' := by simp only [ρ']; linarith
  have hρ'1 : ρ' < 1 := by simp only [ρ']; linarith
  have hqρ' : 0 < q * ρ' := by positivity
  set nU : ℕ → ℕ := fun m => ⌈(m : ℝ) / (q * ρ')⌉₊
  have hf1 : Tendsto nU atTop atTop := by
    exact tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop).atTop_div_const hqρ')
  have hf2 : ∀ m : ℕ, (m : ℝ) ≤ q * ρ' * nU m := fun m => by
    have := Nat.le_ceil ((m : ℝ) / (q * ρ'))
    rw [div_le_iff₀ hqρ'] at this
    linarith
  have hf3 : ∀ᶠ m : ℕ in atTop, q * ρ * nU m ≤ m := by
    have hK : 0 < 1 - ρ / ρ' := by rw [sub_pos, div_lt_one (by linarith)]; exact hρ'
    filter_upwards [eventually_ge_atTop ⌈q * ρ / (1 - ρ / ρ')⌉₊] with m hm
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ (m : ℝ) / (q * ρ') by positivity)
    have h2 : q * ρ / (1 - ρ / ρ') ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hK] at h2
    have h3 : q * ρ * (nU m : ℝ) < q * ρ * ((m : ℝ) / (q * ρ') + 1) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h4 : q * ρ * ((m : ℝ) / (q * ρ') + 1) = ρ / ρ' * m + q * ρ := by
      field_simp
    nlinarith
  -- the event `N(nU m) ≥ m`
  set E : ℕ → Set Ω := fun m => {ω | m ≤ N (nU m) ω}
  have hEm : ∀ m, MeasurableSet (E m) := fun m =>
    measurableSet_le measurable_const (H.hNm (nU m))
  have hEae : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∈ E m := by
    filter_upwards [H.hN] with ω hω
    have := (hω.comp hf1).eventually (lt_mem_nhds (show q * ρ' < q by nlinarith))
    filter_upwards [this, hf1.eventually (eventually_ge_atTop 1)] with m hm hm1
    simp only [Function.comp_apply] at hm
    have hn0 : (0 : ℝ) < nU m := by exact_mod_cast hm1
    rw [lt_div_iff₀ hn0] at hm
    simp only [E, mem_setOf_eq]
    have := hf2 m
    exact_mod_cast (show (m : ℝ) ≤ N (nU m) ω by linarith)
  have hEc := prob_tendsto_zero_of_ae (P := P) hEm hEae
  have hconv := (H.conv t hna).comp hf1
  have hsum := hconv.add hEc
  rw [add_zero] at hsum
  filter_upwards [hf3, eventually_ge_atTop 1, hsum.eventually (gt_mem_nhds
    (show P.real {ω | t < X ω} < P.real {ω | t < X ω} + ε by linarith)),
    hf1.eventually (eventually_ge_atTop 1)] with m hm3 hm1 hlt hn1
  refine lt_of_le_of_lt ?_ hlt
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < nU m := by exact_mod_cast hn1
  refine (measureReal_mono (fun ω hω => ?_)).trans (measureReal_union_le _ _)
  simp only [mem_setOf_eq, mem_union, mem_compl_iff, E] at hω ⊢
  by_cases hNm : m ≤ N (nU m) ω
  · left
    have hS := H.mono ω hNm
    simp only at hS
    rw [rpow_neg_mul_lt_iff hm0] at hω
    rw [rpow_neg_mul_lt_iff hn0]
    -- `t n^α < a m^α`
    have hratio : (q * ρ) ^ α ≤ ((m : ℝ) / nU m) ^ α :=
      Real.rpow_le_rpow (by positivity) (by rw [le_div_iff₀ hn0]; linarith) hα.le
    rw [Real.div_rpow hm0.le hn0.le, Real.mul_rpow hq.le hρ0.le] at hratio
    have hnα : 0 < (nU m : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
    rw [le_div_iff₀ hnα] at hratio
    have hcq : c * q ^ α = 1 := by
      rw [hc, ← Real.rpow_add hq]; simp
    have htb' : t < b * ρ ^ α := by
      have := hρθ; rw [div_lt_iff₀ hb0] at this; linarith
    have hbq : b = a * q ^ α := by
      have : q ^ α = 1 / c := by rw [eq_div_iff hc0.ne']; linarith [hcq]
      simp only [b]; rw [this]; ring
    have key : t * (nU m : ℝ) ^ α < a * (m : ℝ) ^ α := by
      calc t * (nU m : ℝ) ^ α < b * ρ ^ α * (nU m : ℝ) ^ α := by
            exact mul_lt_mul_of_pos_right htb' hnα
        _ = a * (q ^ α * ρ ^ α * (nU m : ℝ) ^ α) := by
            rw [hbq]; ring
        _ ≤ a * (m : ℝ) ^ α := mul_le_mul_of_nonneg_left hratio ha.le
    linarith
  · right; exact hNm

end FK2
end GMS
