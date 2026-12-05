import GMSFK2.GForm
import GMSFK2.JHTails

/-!
# Proposition `prop-J^H-local` (corrected)

`(J_m^H, L_m^H)` is an iid sum (`qJL_eq_convPow`) supported on the coset `{k + l ≡ m (mod 2)}`
(`qJL_parity`). Its minimal lattice is `Λ = {(a, b) : a ≡ b (mod 2)}`, of index 2: the support of
`(J_1^H, L_1^H)` contains `(1,0)`, `(2,1)`, `(2,−1)` (`nuJL_pos_*`). Doney's bivariate local limit
theorem, in its lattice form, gives
`sup_{(k,l)} |m³ P((J_m^H, L_m^H) = (k,l)) − 2·1{k+l+m even} g(k/m², l/m)| → 0` (`JH_local`).

FAITHFULNESS: the paper states this without the factor `2·1{…}`. That version is false (see
PROGRESS_LOG, finding on `prop-J^H-local`). Every later use of `prop-J^H-local` in the paper is an
upper bound `≼ m^{−3}` or a two-sided comparison up to constants, which the corrected form gives.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS

namespace Imported

/-- **Doney's bivariate local limit theorem, lattice form** [doney-bivariate, Thm 1], for summands
whose minimal lattice is `{a ≡ b (mod 2)}` (index `2`) and whose support lies in the odd coset. -/
def DoneyLLT : Prop :=
  ∀ (ν : ℕ × ℤ → ℝ≥0∞), ∑' z, ν z = 1 →
    (∀ z, ν z ≠ 0 → Odd ((z.1 : ℤ) + z.2)) →
    (∃ z₀ : ℕ × ℤ, ν z₀ ≠ 0 ∧ ν (z₀.1 + 1, z₀.2 + 1) ≠ 0 ∧ ν (z₀.1 + 1, z₀.2 - 1) ≠ 0) →
    ∀ g : ℝ × ℝ → ℝ, Continuous g →
    (∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun m : ℕ => ∑' z, (FK2.convPow ν m z).toReal *
        f ((z.1 : ℝ) / (m : ℝ) ^ 2, (z.2 : ℝ) / m)) atTop (𝓝 (∫ z, f z * g z))) →
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ z : ℕ × ℤ,
      |(m : ℝ) ^ 3 * (FK2.convPow ν m z).toReal -
        (if Even ((z.1 : ℤ) + z.2 + m) then 2 else 0) * g ((z.1 : ℝ) / (m : ℝ) ^ 2, (z.2 : ℝ) / m)|
        < ε

end Imported

namespace FK2

open PS XA
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### Three support points -/

lemma mu_coord (p : unitInterval) (i : ℤ) (s : Sym) : mu p {X | X i = s} = symLaw p {s} := by
  have := (measurePreserving_eval_infinitePi (fun _ : ℤ => symLaw p) i)
  rw [show {X : Seq | X i = s} = (fun X : Seq => X i) ⁻¹' {s} by rfl]
  exact this.measure_preimage (measurableSet_singleton s).nullMeasurableSet

lemma mu_two_coords (p : unitInterval) (s t : Sym) :
    mu p {X | X (-2) = s ∧ X (-1) = t} = symLaw p {s} * symLaw p {t} := by
  have hA : DepOn {-2} {X : Seq | X (-2) = s} := fun X X' h => by
    simp only [Set.mem_ofPred_eq, h (-2) (Finset.mem_singleton_self _)]
  have hB : DepOn {-1} {X : Seq | X (-1) = t} := fun X X' h => by
    simp only [Set.mem_ofPred_eq, h (-1) (Finset.mem_singleton_self _)]
  have := indep_inter p (by decide) hA hB
  rw [show {X : Seq | X (-2) = s ∧ X (-1) = t} = {X | X (-2) = s} ∩ {X | X (-1) = t} by rfl, this,
    mu_coord, mu_coord]

lemma symLaw_burger_ne (p : unitInterval) (b : Burger) : symLaw p {.burger b} ≠ 0 := by
  cases b <;> simp [symLaw, Set.indicator]

lemma symLaw_order_ne (p : unitInterval) (hp1 : (p : ℝ) < 1 / 2) (b : Burger) :
    symLaw p {.order b} ≠ 0 := by
  have : (p : ℝ) < 1 := by linarith
  have h' : p < 1 := by
    rw [← Subtype.coe_lt_coe]; simpa using this
  cases b <;> simp [symLaw, Set.indicator] <;> exact h'

lemma seg1 (X : Seq) : segment X (-1) (-1) = [X (-1)] := by
  rw [Sheffield.Proved.segment_eq_range]; simp

lemma seg2 (X : Seq) : segment X (-2) (-1) = [X (-2), X (-1)] := by
  rw [Sheffield.Proved.segment_eq_range]
  simp [List.range_succ]

lemma JL_one_of (X : Seq) {k : ℕ} (hk : 1 ≤ k) (hN : NH X k = 1)
    (hlt : ∀ j, 1 ≤ j → j < k → NH X j ≠ 1) : JH X 1 = k :=
  (JH_eq_iff X 1 k).2 (Or.inr ⟨hk, hN, hlt⟩)

lemma nuJL_pos_10 (p : unitInterval) : nuJL p (1, 0) ≠ 0 := by
  have hsub : {X : Seq | X (-1) = .burger .H} ⊆ EJL 1 1 0 := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX
    have hw : window X (-1) (-1) = ⟨[], [.H]⟩ := by
      simp [window, seg1, hX, reduce, Reduced.step, Reduced.empty]
    have hN : NH X 1 = 1 := by simp [NH, hw, cB]
    have hJ : JH X 1 = 1 := JL_one_of X le_rfl hN fun j hj hjk => by omega
    refine ⟨by omega, hJ, ?_⟩
    simp [LH, hJ, hw, cB, cO]
  intro h0
  have := measure_mono_null hsub h0
  rw [mu_coord] at this
  exact symLaw_burger_ne p _ this

lemma nuJL_pos_21 (p : unitInterval) : nuJL p (2, 1) ≠ 0 := by
  have hsub : {X : Seq | X (-2) = .burger .H ∧ X (-1) = .burger .C} ⊆ EJL 1 2 1 := by
    rintro X ⟨h2, h1⟩
    have hw1 : window X (-1) (-1) = ⟨[], [.C]⟩ := by
      simp [window, seg1, h1, reduce, Reduced.step, Reduced.empty]
    have hw2 : window X (-2) (-1) = ⟨[], [.H, .C]⟩ := by
      simp [window, seg2, h1, h2, reduce, Reduced.step, Reduced.empty]
    have hN : NH X 2 = 1 := by simp [NH, hw2, cB]
    have hJ : JH X 1 = 2 := JL_one_of X (by norm_num) hN fun j hj hjk => by
      have : j = 1 := by omega
      subst this; simp [NH, hw1, cB]
    refine ⟨by omega, hJ, ?_⟩
    simp [LH, hJ, hw2, cB, cO]
  intro h0
  have := measure_mono_null hsub h0
  rw [mu_two_coords, mul_eq_zero] at this
  rcases this with h | h <;> exact symLaw_burger_ne p _ h

lemma nuJL_pos_2m1 (p : unitInterval) (hp1 : (p : ℝ) < 1 / 2) : nuJL p (2, -1) ≠ 0 := by
  have hsub : {X : Seq | X (-2) = .burger .H ∧ X (-1) = .order .C} ⊆ EJL 1 2 (-1) := by
    rintro X ⟨h2, h1⟩
    have hw1 : window X (-1) (-1) = ⟨[.ord .C], []⟩ := by
      simp [window, seg1, h1, reduce, Reduced.step, Reduced.empty, Reduced.fill, extractLast]
    have hw2 : window X (-2) (-1) = ⟨[.ord .C], [.H]⟩ := by
      simp [window, seg2, h1, h2, reduce, Reduced.step, Reduced.empty, Reduced.fill, extractLast,
        Demand.fills]
    have hN : NH X 2 = 1 := by simp [NH, hw2, cB]
    have hJ : JH X 1 = 2 := JL_one_of X (by norm_num) hN fun j hj hjk => by
      have : j = 1 := by omega
      subst this; simp [NH, hw1, cB]
    refine ⟨by omega, hJ, ?_⟩
    simp [LH, hJ, hw2, cB, cO]
  intro h0
  have := measure_mono_null hsub h0
  rw [mu_two_coords, mul_eq_zero] at this
  rcases this with h | h
  · exact symLaw_burger_ne p _ h
  · exact symLaw_order_ne p hp1 _ h

/-! ### The local limit theorem -/

lemma integral_muG {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (f : ℝ × ℝ → ℝ) :
    ∫ z, f z ∂(muG p) = ∫ z, f z * gJL p z := by
  rw [muG, show (fun z => ENNReal.ofReal (gJL p z)) = fun z => ((gJL p z).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul (measurable_gJL.real_toNNReal)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (gJL_nonneg hp0 hp1 z), smul_eq_mul]
  ring

/-- **Proposition `prop-J^H-local` (corrected form).** -/
theorem JH_local (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ),
      |(m : ℝ) ^ 3 * (mu p {X | 1 ≤ JH X m ∧ JH X m = k ∧ LH X m = l}).toReal -
        (if Even ((k : ℤ) + l + m) then 2 else 0) * gJL p ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m)|
        < ε := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  have hmap : C.P.map (JLlimit C.B p) = muG p := hHJ C.P C.B C.hB C.hind p hp0 hp1
  have hpar : ∀ z, nuJL p z ≠ 0 → Odd ((z.1 : ℤ) + z.2) := by
    intro z hz
    by_contra h
    have : ¬ Even ((z.1 : ℤ) + z.2 + ((1 : ℕ) : ℤ)) := by
      push_cast; rw [Int.even_add_one, not_not]; exact Int.not_odd_iff_even.1 h
    exact hz (qJL_parity p le_rfl z.1 z.2 this)
  have hconv : ∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun m : ℕ => ∑' z, (convPow (nuJL p) m z).toReal *
      f ((z.1 : ℝ) / (m : ℝ) ^ 2, (z.2 : ℝ) / m)) atTop (𝓝 (∫ z, f z * gJL p z)) := by
    intro f
    have hlim := JH_law hLC C f
    rw [← integral_map (aemeasurable_JLlimit hLC C) f.continuous.aestronglyMeasurable, hmap,
      integral_muG hp0 hp1] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact integral_JHLH p hm hLC C (fun z => f ((z.1 : ℝ) / (m : ℝ) ^ 2, (z.2 : ℝ) / m))
      ⟨‖f‖, fun z => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
  intro ε hε
  have := hDoney (nuJL p) (tsum_nuJL_one p hLC C) hpar
    ⟨(1, 0), nuJL_pos_10 p, by simpa using nuJL_pos_21 p, by simpa using nuJL_pos_2m1 p hp1⟩
    (gJL p) (continuous_gJL hp0 hp1) hconv ε hε
  filter_upwards [this, eventually_ge_atTop 1] with m hm hm1 k l
  have := hm (k, l)
  rw [← qJL_eq_convPow p hm1 (k, l)] at this
  exact this

end FK2
end GMS
