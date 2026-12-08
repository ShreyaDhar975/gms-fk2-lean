import FV.RenewalMaxGauss

/-!
# Germ events of four-dimensional Brownian motion

The classical premise `FV.Imported.Blumenthal01Fin4` (Blumenthal's 0-1 law for four independent
standard Brownian motions) and its consequence `fvm_germ`: a.s. there are arbitrarily small
rational times `u` at which `|W_i(u)| < √u` for `i < 3` and `W_3(u) > a √u`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV.Imported

/-- **Blumenthal's 0-1 law for four-dimensional Brownian motion** (classical; Mörters–Peres,
*Brownian Motion*, Thm. 2.7; Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*,
Thm. 2.7.17; Revuz–Yor, *Continuous Martingales and Brownian Motion*, Ch. III, Prop. 2.10):
for four independent standard linear Brownian motions `W₀,…,W₃` (i.e. a standard Brownian
motion in `ℝ⁴` started at `0`), the germ σ-algebra `F₀₊ = ⋂_{ε>0} σ(W_i(t) : i, t ≤ ε)` is
trivial. Stated for events determined by the values at rational times: if a measurable
`S ⊆ (Fin 4 → ℚ → ℝ)` depends, for every rational `ε > 0`, only on the coordinates `q ≤ ε`, then
`S` is `σ(coordinates q ≤ ε)`-measurable, so `{(W_i(q⁺))_{i,q} ∈ S} ∈ σ(W_i(t) : t ≤ ε)` for every
`ε > 0` (the coordinates `q < 0` read `W_i(0)`), i.e. it is a germ event, of probability `0` or
`1`. -/
def Blumenthal01Fin4 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Fin 4 → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (W i) P) →
    iIndepFun (fun i ω => fun t => W i t ω) P →
    ∀ S : Set (Fin 4 → ℚ → ℝ), MeasurableSet S →
      (∀ ε : ℚ, 0 < ε → ∀ x y : Fin 4 → ℚ → ℝ, (∀ i, ∀ q : ℚ, q ≤ ε → x i q = y i q) →
        x ∈ S → y ∈ S) →
      P ((fun ω i (q : ℚ) => W i (q : ℝ).toNNReal ω) ⁻¹' S) = 0 ∨
        P ((fun ω i (q : ℚ) => W i (q : ℝ).toNNReal ω) ⁻¹' S) = 1

end FV.Imported

namespace FV

/-- The rational times `1/(n+1)`. -/
def fvm_q (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

lemma fvm_q_pos (n : ℕ) : (0 : ℝ) < (fvm_q n : ℝ) := by
  unfold fvm_q; push_cast; positivity

lemma fvm_q_anti {m n : ℕ} (h : m ≤ n) : fvm_q n ≤ fvm_q m := by
  unfold fvm_q
  have : (m : ℚ) ≤ n := by exact_mod_cast h
  gcongr

lemma fvm_q_tendsto : Tendsto (fun n => (fvm_q n : ℝ)) atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine this.congr fun n => ?_
  simp [fvm_q]

/-- The germ condition at time `q`. -/
def fvm_cond (a : ℝ) (q : ℚ) (x : Fin 4 → ℝ) : Prop :=
  (∀ i : Fin 3, |x i.castSucc| < √(q : ℝ)) ∧ a * √(q : ℝ) < x 3

lemma fvm_measurableSet_cond (a : ℝ) (q : ℚ) : MeasurableSet {x : Fin 4 → ℝ | fvm_cond a q x} := by
  have e : {x : Fin 4 → ℝ | fvm_cond a q x} =
      (⋂ i : Fin 3, {x : Fin 4 → ℝ | |x i.castSucc| < √(q : ℝ)}) ∩
        {x : Fin 4 → ℝ | a * √(q : ℝ) < x 3} := by
    ext x; simp [fvm_cond]
  rw [e]
  exact (MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply 3))

/-- The germ set: the condition holds at infinitely many of the times `1/(n+1)`. -/
def fvm_germSet (a : ℝ) : Set (Fin 4 → ℚ → ℝ) :=
  {x | ∀ m : ℕ, ∃ n, m ≤ n ∧ fvm_cond a (fvm_q n) (fun i => x i (fvm_q n))}

lemma fvm_germSet_eq (a : ℝ) : fvm_germSet a =
    ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : m ≤ n),
      (fun x : Fin 4 → ℚ → ℝ => fun i => x i (fvm_q n)) ⁻¹' {y | fvm_cond a (fvm_q n) y} := by
  ext x; simp [fvm_germSet]

lemma fvm_measurableSet_germSet (a : ℝ) : MeasurableSet (fvm_germSet a) := by
  rw [fvm_germSet_eq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    (Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply i))
      (fvm_measurableSet_cond a _)

lemma fvm_germSet_local (a : ℝ) (ε : ℚ) (hε : 0 < ε) (x y : Fin 4 → ℚ → ℝ)
    (h : ∀ i, ∀ q : ℚ, q ≤ ε → x i q = y i q) (hx : x ∈ fvm_germSet a) : y ∈ fvm_germSet a := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  intro m
  obtain ⟨n, hn, hc⟩ := hx (max m M)
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  have hq : fvm_q n ≤ ε := by
    have := fvm_q_anti ((le_max_right m M).trans hn)
    unfold fvm_q at this ⊢; linarith
  have e : (fun i => y i (fvm_q n)) = fun i => x i (fvm_q n) := by
    funext i; exact (h i _ hq).symm
  rw [e]; exact hc

/-- Gaussian scaling. -/
lemma fvm_gauss_scale {u : ℝ} (hu : 0 < u) {A : Set ℝ} (hA : MeasurableSet A) :
    gaussianReal 0 u.toNNReal {x | x / √u ∈ A} = gaussianReal 0 1 A := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√u)
  have e : (gaussianReal 0 1).map (fun x => √u * x) = gaussianReal 0 u.toNNReal := by
    rw [h]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one, Real.sq_sqrt hu.le,
        Real.coe_toNNReal _ hu.le]
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  have hm : MeasurableSet {x : ℝ | x / √u ∈ A} := (measurable_id.div_const _) hA
  rw [← e, Measure.map_apply (measurable_const_mul _) hm]
  congr 1
  ext y; simp [mul_div_cancel_left₀ _ hsu.ne']

lemma fvm_gauss_pos {A : Set ℝ} (hA : IsOpen A) (hne : A.Nonempty) : 0 < gaussianReal 0 1 A := by
  have := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero
  exact pos_iff_ne_zero.2 fun h => (hA.measure_pos volume hne).ne' (this h)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Germ lemma.** For four independent Brownian motions, a.s. for every `m` there is `n ≥ m`
with `|W_i(u)| < √u` (`i < 3`) and `W_3(u) > a√u` at `u = 1/(n+1)`. -/
theorem fvm_germ (hBlu : Imported.Blumenthal01Fin4) (W : Fin 4 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i, IsBrownianReal (W i) P) (hind : iIndepFun (fun i ω => fun t => W i t ω) P)
    (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ n, m ≤ n ∧
      fvm_cond a (fvm_q n) (fun i => W i ((fvm_q n : ℚ) : ℝ).toNNReal ω) := by
  set R : Ω → Fin 4 → ℚ → ℝ := fun ω i (q : ℚ) => W i (q : ℝ).toNNReal ω
  set E : ℕ → Set Ω := fun n =>
    {ω | fvm_cond a (fvm_q n) (fun i => W i ((fvm_q n : ℚ) : ℝ).toNNReal ω)}
  set c0 : ℝ≥0∞ := gaussianReal 0 1 (Ioo (-1) 1) ^ 3 * gaussianReal 0 1 (Ioi a)
  have hc0 : c0 ≠ 0 := by
    have h1 := fvm_gauss_pos (A := Ioo (-1 : ℝ) 1) isOpen_Ioo ⟨0, by norm_num, by norm_num⟩
    have h2 := fvm_gauss_pos (A := Ioi a) isOpen_Ioi ⟨a + 1, by simp⟩
    exact mul_ne_zero (pow_ne_zero _ h1.ne') h2.ne'
  have hEm : ∀ n, NullMeasurableSet (E n) P := fun n =>
    (AEMeasurable.of_eval fun i => (hW i).aemeasurable _).nullMeasurable
      (fvm_measurableSet_cond a _)
  have hE : ∀ n, P (E n) = c0 := by
    intro n
    set q : ℝ := (fvm_q n : ℝ)
    have hq := fvm_q_pos n
    have hsq : 0 < √q := Real.sqrt_pos.2 hq
    set sets : Fin 4 → Set ℝ := ![{x | x / √q ∈ Ioo (-1) 1}, {x | x / √q ∈ Ioo (-1) 1},
      {x | x / √q ∈ Ioo (-1) 1}, {x | x / √q ∈ Ioi a}]
    have hsets : ∀ i, MeasurableSet (sets i) := by
      intro i; fin_cases i <;> exact (measurable_id.div_const _) (by measurability)
    have hi : iIndepFun (fun i ω => W i q.toNNReal ω) P :=
      hind.comp (fun _ (f : ℝ≥0 → ℝ) => f q.toNNReal) (fun _ => measurable_pi_apply _)
    have hEq : E n = ⋂ i ∈ (Finset.univ : Finset (Fin 4)),
        (fun ω => W i q.toNNReal ω) ⁻¹' sets i := by
      ext ω
      simp only [E, fvm_cond, Fin.forall_fin_succ, mem_setOf_eq, mem_iInter, Finset.mem_univ,
        forall_const, mem_preimage, Fin.forall_fin_two, sets, mem_Ioo, mem_Ioi,
        lt_div_iff₀ hsq, div_lt_iff₀ hsq, abs_lt]
      simp [Fin.forall_fin_succ, q]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩, h7⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
          by linarith⟩
    rw [hEq, iIndepFun_iff_measure_inter_preimage_eq_mul.1 hi _ (fun i _ => hsets i),
      Fin.prod_univ_four]
    have hlaw : ∀ i A, MeasurableSet A → P ((fun ω => W i q.toNNReal ω) ⁻¹' {x | x / √q ∈ A}) =
        gaussianReal 0 1 A := by
      intro i A hA
      rw [← fvm_gauss_scale hq hA]
      exact ((hW i).hasLaw_eval q.toNNReal).measure_eq ((measurable_id.div_const _) hA)
    simp only [sets, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [hlaw _ _ measurableSet_Ioo, hlaw _ _ measurableSet_Ioo, hlaw _ _ measurableSet_Ioo,
      hlaw _ _ measurableSet_Ioi]
    simp only [c0]; ring
  -- the germ event
  have hpre : R ⁻¹' fvm_germSet a = ⋂ m : ℕ, ⋃ n : ℕ, ⋃ (_ : m ≤ n), E n := by
    ext ω; simp [R, E, fvm_germSet]
  have hB : ∀ m, c0 ≤ P (⋃ n : ℕ, ⋃ (_ : m ≤ n), E n) := fun m =>
    (hE m).symm.le.trans (measure_mono (subset_iUnion₂_of_subset m le_rfl subset_rfl))
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (s := fun m => ⋃ n : ℕ, ⋃ (_ : m ≤ n), E n)
    (fun m => NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hEm n)
    (fun m m' hmm' => iUnion₂_mono' fun n hn => ⟨n, hmm'.trans hn, subset_rfl⟩)
    ⟨0, measure_ne_top _ _⟩
  have hge : c0 ≤ P (R ⁻¹' fvm_germSet a) := by
    rw [hpre]; exact ge_of_tendsto' hlim hB
  have h1 : P (R ⁻¹' fvm_germSet a) = 1 := by
    rcases hBlu P W hW hind (fvm_germSet a) (fvm_measurableSet_germSet a)
      (fun ε hε x y h hx => fvm_germSet_local a ε hε x y h hx) with h0 | h1
    · exact absurd (le_zero_iff.1 (h0 ▸ hge)) hc0
    · exact h1
  have hae : ∀ᵐ ω ∂P, R ω ∈ fvm_germSet a := by
    rw [ae_iff]
    have : {ω | ¬ R ω ∈ fvm_germSet a} = (R ⁻¹' fvm_germSet a)ᶜ := rfl
    rw [this, prob_compl_eq_zero_iff₀]
    · exact h1
    · rw [hpre]
      exact NullMeasurableSet.iInter fun m => NullMeasurableSet.iUnion fun n =>
        NullMeasurableSet.iUnion fun _ => hEm n
  filter_upwards [hae] with ω hω
  exact hω

end FV
