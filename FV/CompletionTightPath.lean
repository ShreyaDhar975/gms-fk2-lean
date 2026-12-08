import FV.CompletionTightB

/-!
# FV result 37: the meander theorem for path functionals

Versions of `fve_B_conv`, `fve_B_low`, `fve_B_up` for a `K`-Lipschitz `[0,1]`-valued functional
`Φ` of the whole rescaled meander path `Zᵐ = negHalf (Z^m)` (not only of its endpoint).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV

/-- The rescaled path of `X(1−m,0)`, restricted to negative times. -/
def fve_B_Zp (m : ℕ) (X : Seq) : PathT := negHalf (GMS.ZnPath m X 1)

def fve_B_FP (φ : PathT → ℝ) (hc : Continuous φ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) :
    PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ : PathT => φ γ, hc⟩ 1
    (fun x y => by
      rw [Real.dist_eq, abs_le]
      have := h0 x; have := h0 y; have := h1 x
      have := h1 y
      constructor <;> simp <;> linarith)

lemma fve_B_FP_apply (φ : PathT → ℝ) (hc : Continuous φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) (γ : PathT) : fve_B_FP φ hc h0 h1 γ = φ γ := rfl

/-- The meander theorem for a `K`-Lipschitz `[0,1]`-valued function of the endpoint. -/
theorem fve_B_convP {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (φ : PathT → ℝ) (K : ℝ≥0) (hφ : LipschitzWith K φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) :
    Tendsto (fun m : ℕ => (∫ X in Jp m, φ (fve_B_Zp m X) ∂(mu p)) / (mu p (Jp m)).toReal)
      atTop (𝓝 (∫ γ, φ γ ∂Mhat)) := by
  set F := fve_B_FP φ hφ.continuous h0 h1
  set a : ℝ := ((K : ℝ) + 1)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set G : PathT →ᵇ ℝ := a • F
  have hG : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun γ γ' => ?_
    simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.dist_eq,
      F, fve_B_FP_apply]
    rw [← mul_sub, abs_mul, abs_of_pos ha0]
    have h1' : |φ γ - φ γ'| ≤ K * dist γ γ' := by
      rw [← Real.dist_eq]
      exact hφ.dist_le_mul _ _
    have hK : (K : ℝ) * a ≤ 1 := by
      rw [ha, mul_inv_le_iff₀ (by positivity)]; linarith
    calc a * |φ γ - φ γ'| ≤ a * (K * dist γ γ') :=
          mul_le_mul_of_nonneg_left h1' ha0.le
      _ = ((K : ℝ) * a) * dist γ γ' := by ring
      _ ≤ 1 * dist γ γ' := mul_le_mul_of_nonneg_right hK dist_nonneg
      _ = ((1 : ℝ≥0) : ℝ) * dist γ γ' := by simp
  have ht := (hM.2 G hG).const_mul ((K : ℝ) + 1)
  have hGint : ∀ γ : PathT, G γ = a * φ γ := fun γ => by
    simp [G, F, fve_B_FP_apply]
  simp only [hGint, integral_const_mul] at ht
  have e : ((K : ℝ) + 1) * a = 1 := by rw [ha]; field_simp
  have e2 : ((K : ℝ) + 1) * (a * ∫ γ, φ γ ∂Mhat) = ∫ γ, φ γ ∂Mhat := by
    rw [← mul_assoc, e, one_mul]
  rw [e2] at ht
  refine ht.congr fun m => ?_
  simp only [fve_B_Zp]
  rw [mul_div_assoc', ← mul_assoc, e, one_mul]

/-- **Lower bound from the meander theorem.** If `φ(Zᵐ(−1)) > 0` forces the translated word into
`V n`, then eventually `μ(J > m, V) ≥ (∫ φ dM̂ − ε) μ(J > m)`. -/
theorem fve_B_lowP {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (φ : PathT → ℝ) (K : ℝ≥0) (hφ : LipschitzWith K φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) (mf : ℕ → ℕ) (hmf : Tendsto mf atTop atTop) (V : ℕ → Set Seq)
    (hV : ∀ n, MeasurableSet (V n))
    (hsupp : ∀ᶠ n in atTop, ∀ X : Seq, (window X (1 - mf n) 0).burgers = [] →
      (∀ k, Y X k ≠ .flex) → 0 < φ (fve_B_Zp (mf n) X) → tr 1 X ∈ V n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((∫ γ, φ γ ∂Mhat) - ε) * (mu p (fve_B_Jn (mf n))).toReal ≤
      (mu p (fve_B_Jn (mf n) ∩ V n)).toReal := by
  have ht := (fve_B_convP hM φ K hφ h0 h1).comp hmf
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hε)), hsupp] with n hn hs
  simp only [Function.comp] at hn
  set m := mf n
  -- the integral is at most the measure
  have hint : (∫ X in Jp m, φ (fve_B_Zp m X) ∂(mu p)) ≤
      (mu p (fve_B_Jn m ∩ V n)).toReal := by
    have hmeas : MeasurableSet {X | tr 1 X ∈ V n} := measurable_tr 1 (hV n)
    have hle : (∫ X in Jp m, φ (fve_B_Zp m X) ∂(mu p)) ≤
        ∫ X in Jp m, ({X | tr 1 X ∈ V n} : Set Seq).indicator (fun _ => (1 : ℝ)) X ∂(mu p) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun X => h0 _) ?_ ?_
      · exact (integrable_const (1 : ℝ)).indicator hmeas
      · have hae : ∀ᵐ X ∂((mu p).restrict (Jp m)), X ∈ Jp m ∧ ∀ k, Y X k ≠ .flex :=
          (ae_restrict_mem (measurableSet_Jp m)).and (ae_restrict_of_ae (ae_noflex p))
        filter_upwards [hae] with X ⟨hXJ, hXF⟩
        by_cases hpos : 0 < φ (fve_B_Zp m X)
        · have := hs X hXJ hXF hpos
          rw [Set.indicator_of_mem (show X ∈ {X | tr 1 X ∈ V n} from this)]
          exact h1 _
        · rw [not_lt] at hpos
          exact hpos.trans (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    refine hle.trans (le_of_eq ?_)
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, measureReal_restrict_apply hmeas]
    have : {X | tr 1 X ∈ V n} ∩ Jp m = {X | tr 1 X ∈ fve_B_Jn m ∩ V n} := by
      rw [fve_B_Jp_eq]; ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [this, measureReal_def,
      measure_tr_eq p 1 ((fve_B_measurable_Jn m).inter (hV n))]
  rw [fve_B_mu_Jp] at hn
  by_cases h0' : (mu p (fve_B_Jn m)).toReal = 0
  · rw [h0', mul_zero]; exact ENNReal.toReal_nonneg
  · have hpos : 0 < (mu p (fve_B_Jn m)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0')
    rw [lt_div_iff₀ hpos] at hn
    linarith

/-- **Upper bound from the meander theorem** (complement form). If the translated word in `U n`
forces `φ(Zᵐ(−1)) = 1`, then eventually `μ(J > m, U) ≤ (∫ φ dM̂ + ε) μ(J > m)`. -/
theorem fve_B_upP {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (φ : PathT → ℝ) (K : ℝ≥0) (hφ : LipschitzWith K φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) (mf : ℕ → ℕ) (hmf : Tendsto mf atTop atTop) (U : ℕ → Set Seq)
    (hU : ∀ n, MeasurableSet (U n))
    (hsupp : ∀ᶠ n in atTop, ∀ X : Seq, (window X (1 - mf n) 0).burgers = [] →
      (∀ k, Y X k ≠ .flex) → tr 1 X ∈ U n → φ (fve_B_Zp (mf n) X) = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (mu p (fve_B_Jn (mf n) ∩ U n)).toReal ≤
      ((∫ γ, φ γ ∂Mhat) + ε) * (mu p (fve_B_Jn (mf n))).toReal := by
  have hψ : LipschitzWith K (fun z => 1 - φ z) := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.dist_eq, show 1 - φ z - (1 - φ z') = -(φ z - φ z') by ring, abs_neg, ← Real.dist_eq]
    exact hφ.dist_le_mul z z'
  have hl := fve_B_lowP hM (fun z => 1 - φ z) K hψ (fun z => by linarith [h1 z])
    (fun z => by linarith [h0 z]) mf hmf (fun n => (U n)ᶜ) (fun n => (hU n).compl)
    (by
      filter_upwards [hsupp] with n hs X hXJ hXF hpos hXU
      have := hs X hXJ hXF hXU
      linarith) ε hε
  have : IsProbabilityMeasure Mhat := hM.1
  have hInt : Integrable (fun γ : PathT => φ γ) Mhat :=
    (fve_B_FP φ hφ.continuous h0 h1).integrable Mhat
  have hint : ∫ γ, (1 - φ γ) ∂Mhat = 1 - ∫ γ, φ γ ∂Mhat := by
    have := integral_sub (μ := Mhat) (integrable_const (1 : ℝ)) hInt
    simpa using this
  filter_upwards [hl] with n hn
  rw [hint] at hn
  have hsplit : (mu p (fve_B_Jn (mf n) ∩ (U n)ᶜ)).toReal =
      (mu p (fve_B_Jn (mf n))).toReal - (mu p (fve_B_Jn (mf n) ∩ U n)).toReal := by
    have := measureReal_inter_add_sdiff (μ := mu p) (s := fve_B_Jn (mf n)) (hU n)
    simp only [measureReal_def] at this
    rw [show fve_B_Jn (mf n) ∩ (U n)ᶜ = fve_B_Jn (mf n) \ U n from rfl]
    linarith
  rw [hsplit] at hn
  linarith

end FV
