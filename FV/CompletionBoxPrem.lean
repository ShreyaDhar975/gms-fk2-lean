import FV.CompletionBoxSum

/-!
# FV result 34: the meander endpoint and its density premise

* `FV.Imported.MeanderEndpointDensity`: the classical density estimates for the endpoint of the
  quadrant Brownian meander (the only new premise of result 34).
* `fve_B_conv`, `fve_B_low`, `fve_B_up`: the backwards meander theorem `GMS.PS.IsMeanderLaw`
  (GMSI Thm 5.1, `no_burger_conv`) applied to bounded Lipschitz functions of the endpoint
  `Zⁿ(−1)`, turned into lower/upper bounds for `μ(J > m, X(−m,−1) ∈ ·)`.
* `fve_B_count`: on `{X(1−m,0)` has no burgers`}` (and off the null set where some `F` is
  unidentified) the typed order counts satisfy `cO ≤ √m Zᵐ(−1) ≤ cO + cF` (flexible orders!).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV

/-- The time `−1` of `[−1,1]`. -/
def fve_B_e : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num, by norm_num⟩

/-- The endpoint `Zᵐ(−1)` of the backwards path (GMSI `ZnPath`, built from the identified word
`Y`, so flexible orders are counted with their actual type). -/
def fve_B_Zend (m : ℕ) (X : Seq) : ℝ × ℝ := negHalf (GMS.ZnPath m X 1) fve_B_e

namespace Imported

/-- **Density estimates for the endpoint of the quadrant Brownian meander** (imported).

Let `M̂` be the meander law of the backwards meander theorem (any `M̂` with `IsMeanderLaw p M̂`,
i.e. the weak limit of the conditioned laws of `Zⁿ|_{[−1,0]}` given `X(1−n,0)` has no burgers;
it is unique, and by GMSI Thm 5.1 / `GMS.Imported.MeanderLimit` it is the law of the time-reversed
meander of the correlated Brownian motion `Z` of eq. `eqn-bm-cov` in the quadrant, of
duration one). Its endpoint `z = γ(−1)` has the density (Shimura 1985, Thm 2 and §4;
Garbit 2009, Thm 1.1 and §2; Denisov–Wachtel 2015, eq. (2.4)/Lemma 13; cf. tex
eq. `lc-meander-density`)
`f₁(z) = c_p 𝔥(z) e^{−Q(z)/2}`, `z ∈ (0,∞)²`, where `Q` is positive definite and `𝔥` is the
positive harmonic function of the quadrant (homogeneous of degree `2μ`, `μ = coneMu p`),
obtained by mapping the quadrant linearly to a wedge of angle `π/(2μ)` and taking
`r^{2μ} sin(2μθ)`. Hence `𝔥(z) ≤ C min(z₁,z₂) |z|^{2μ−1}` and `𝔥 ≥ c s^{2μ}` on `s·[1,2]²`.
Only the two consequences used in the proof of `lc-endpoint-box` are imported:
1. (thin sets near the vertex) `M̂(|z₁|,|z₂| ≤ r, min(z₁,z₂) ≤ ζ r) ≤ C ζ r^{2+2μ}` for all
   `r > 0`, `ζ ∈ [0,1]` (integrate `C min(z) |z|^{2μ−1}` over a set of area `≤ 2ζr²`);
2. (boxes at the vertex) `M̂(z ∈ (s,2s)²) ≥ c s^{2+2μ}` for `s ∈ (0,1]` (homogeneity). -/
def MeanderEndpointDensity : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ Mhat : Measure PathT,
    GMS.PS.IsMeanderLaw p Mhat →
    (∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ r ζ : ℝ, 0 < r → 0 ≤ ζ → ζ ≤ 1 →
      (Mhat {γ : PathT | |(γ fve_B_e).1| ≤ r ∧ |(γ fve_B_e).2| ≤ r ∧
          min (γ fve_B_e).1 (γ fve_B_e).2 ≤ ζ * r}).toReal ≤
        Cd * ζ * r ^ (2 + 2 * GMS.coneMu p)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      c * s ^ (2 + 2 * GMS.coneMu p) ≤
        (Mhat {γ : PathT | s < (γ fve_B_e).1 ∧ (γ fve_B_e).1 < 2 * s ∧
          s < (γ fve_B_e).2 ∧ (γ fve_B_e).2 < 2 * s}).toReal)

end Imported

/-! ## Test functions of the endpoint -/

/-- `γ ↦ φ(γ(−1))` as a bounded continuous function, for `0 ≤ φ ≤ 1` continuous. -/
def fve_B_F (φ : ℝ × ℝ → ℝ) (hc : Continuous φ) (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) :
    PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ : PathT => φ (γ fve_B_e), hc.comp (continuous_eval_const fve_B_e)⟩ 1
    (fun x y => by
      rw [Real.dist_eq, abs_le]
      have := h0 (x fve_B_e); have := h0 (y fve_B_e); have := h1 (x fve_B_e)
      have := h1 (y fve_B_e)
      constructor <;> simp <;> linarith)

lemma fve_B_F_apply (φ : ℝ × ℝ → ℝ) (hc : Continuous φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) (γ : PathT) : fve_B_F φ hc h0 h1 γ = φ (γ fve_B_e) := rfl

/-- The meander theorem for a `K`-Lipschitz `[0,1]`-valued function of the endpoint. -/
theorem fve_B_conv {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (φ : ℝ × ℝ → ℝ) (K : ℝ≥0) (hφ : LipschitzWith K φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) :
    Tendsto (fun m : ℕ => (∫ X in Jp m, φ (fve_B_Zend m X) ∂(mu p)) / (mu p (Jp m)).toReal)
      atTop (𝓝 (∫ γ, φ (γ fve_B_e) ∂Mhat)) := by
  set F := fve_B_F φ hφ.continuous h0 h1
  set a : ℝ := ((K : ℝ) + 1)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set G : PathT →ᵇ ℝ := a • F
  have hG : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun γ γ' => ?_
    simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.dist_eq,
      F, fve_B_F_apply]
    rw [← mul_sub, abs_mul, abs_of_pos ha0]
    have h1' : |φ (γ fve_B_e) - φ (γ' fve_B_e)| ≤ K * dist γ γ' := by
      rw [← Real.dist_eq]
      exact (hφ.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) K.2)
    have hK : (K : ℝ) * a ≤ 1 := by
      rw [ha, mul_inv_le_iff₀ (by positivity)]; linarith
    calc a * |φ (γ fve_B_e) - φ (γ' fve_B_e)| ≤ a * (K * dist γ γ') :=
          mul_le_mul_of_nonneg_left h1' ha0.le
      _ = ((K : ℝ) * a) * dist γ γ' := by ring
      _ ≤ 1 * dist γ γ' := mul_le_mul_of_nonneg_right hK dist_nonneg
      _ = ((1 : ℝ≥0) : ℝ) * dist γ γ' := by simp
  have ht := (hM.2 G hG).const_mul ((K : ℝ) + 1)
  have hGint : ∀ γ : PathT, G γ = a * φ (γ fve_B_e) := fun γ => by
    simp [G, F, fve_B_F_apply]
  simp only [hGint, integral_const_mul] at ht
  have e : ((K : ℝ) + 1) * a = 1 := by rw [ha]; field_simp
  have e2 : ((K : ℝ) + 1) * (a * ∫ γ, φ (γ fve_B_e) ∂Mhat) = ∫ γ, φ (γ fve_B_e) ∂Mhat := by
    rw [← mul_assoc, e, one_mul]
  rw [e2] at ht
  refine ht.congr fun m => ?_
  simp only [fve_B_Zend]
  rw [mul_div_assoc', ← mul_assoc, e, one_mul]

/-- The event `X(−m,−1)` has no burgers. -/
def fve_B_Jn (m : ℕ) : Set Seq := {X | (window X (-(m : ℤ)) (-1)).burgers = []}

lemma fve_B_Jp_eq (m : ℕ) : Jp m = {X | tr 1 X ∈ fve_B_Jn m} := by
  ext X
  simp only [Jp, fve_B_Jn, Set.mem_ofPred_eq, window_tr]
  rw [show -(m : ℤ) + 1 = 1 - m by ring, show (-1 : ℤ) + 1 = 0 by ring]

lemma fve_B_measurable_Jn (m : ℕ) : MeasurableSet (fve_B_Jn m) :=
  (GMS.depOn_window (a := -(m : ℤ)) (b := -1) (fun r => r.burgers = [])).measurableSet

lemma fve_B_mu_Jp (p : unitInterval) (m : ℕ) : mu p (Jp m) = mu p (fve_B_Jn m) := by
  rw [fve_B_Jp_eq, measure_tr_eq p 1 (fve_B_measurable_Jn m)]

/-- **Lower bound from the meander theorem.** If `φ(Zᵐ(−1)) > 0` forces the translated word into
`V n`, then eventually `μ(J > m, V) ≥ (∫ φ dM̂ − ε) μ(J > m)`. -/
theorem fve_B_low {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (φ : ℝ × ℝ → ℝ) (K : ℝ≥0) (hφ : LipschitzWith K φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) (mf : ℕ → ℕ) (hmf : Tendsto mf atTop atTop) (V : ℕ → Set Seq)
    (hV : ∀ n, MeasurableSet (V n))
    (hsupp : ∀ᶠ n in atTop, ∀ X : Seq, (window X (1 - mf n) 0).burgers = [] →
      (∀ k, Y X k ≠ .flex) → 0 < φ (fve_B_Zend (mf n) X) → tr 1 X ∈ V n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((∫ γ, φ (γ fve_B_e) ∂Mhat) - ε) * (mu p (fve_B_Jn (mf n))).toReal ≤
      (mu p (fve_B_Jn (mf n) ∩ V n)).toReal := by
  have ht := (fve_B_conv hM φ K hφ h0 h1).comp hmf
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hε)), hsupp] with n hn hs
  simp only [Function.comp] at hn
  set m := mf n
  -- the integral is at most the measure
  have hint : (∫ X in Jp m, φ (fve_B_Zend m X) ∂(mu p)) ≤
      (mu p (fve_B_Jn m ∩ V n)).toReal := by
    have hmeas : MeasurableSet {X | tr 1 X ∈ V n} := measurable_tr 1 (hV n)
    have hle : (∫ X in Jp m, φ (fve_B_Zend m X) ∂(mu p)) ≤
        ∫ X in Jp m, ({X | tr 1 X ∈ V n} : Set Seq).indicator (fun _ => (1 : ℝ)) X ∂(mu p) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun X => h0 _) ?_ ?_
      · exact (integrable_const (1 : ℝ)).indicator hmeas
      · have hae : ∀ᵐ X ∂((mu p).restrict (Jp m)), X ∈ Jp m ∧ ∀ k, Y X k ≠ .flex :=
          (ae_restrict_mem (measurableSet_Jp m)).and (ae_restrict_of_ae (ae_noflex p))
        filter_upwards [hae] with X ⟨hXJ, hXF⟩
        by_cases hpos : 0 < φ (fve_B_Zend m X)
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
theorem fve_B_up {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (φ : ℝ × ℝ → ℝ) (K : ℝ≥0) (hφ : LipschitzWith K φ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) (mf : ℕ → ℕ) (hmf : Tendsto mf atTop atTop) (U : ℕ → Set Seq)
    (hU : ∀ n, MeasurableSet (U n))
    (hsupp : ∀ᶠ n in atTop, ∀ X : Seq, (window X (1 - mf n) 0).burgers = [] →
      (∀ k, Y X k ≠ .flex) → tr 1 X ∈ U n → φ (fve_B_Zend (mf n) X) = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (mu p (fve_B_Jn (mf n) ∩ U n)).toReal ≤
      ((∫ γ, φ (γ fve_B_e) ∂Mhat) + ε) * (mu p (fve_B_Jn (mf n))).toReal := by
  have hψ : LipschitzWith K (fun z => 1 - φ z) := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.dist_eq, show 1 - φ z - (1 - φ z') = -(φ z - φ z') by ring, abs_neg, ← Real.dist_eq]
    exact hφ.dist_le_mul z z'
  have hl := fve_B_low hM (fun z => 1 - φ z) K hψ (fun z => by linarith [h1 z])
    (fun z => by linarith [h0 z]) mf hmf (fun n => (U n)ᶜ) (fun n => (hU n).compl)
    (by
      filter_upwards [hsupp] with n hs X hXJ hXF hpos hXU
      have := hs X hXJ hXF hXU
      linarith) ε hε
  have : IsProbabilityMeasure Mhat := hM.1
  have hInt : Integrable (fun γ : PathT => φ (γ fve_B_e)) Mhat :=
    (fve_B_F φ hφ.continuous h0 h1).integrable Mhat
  have hint : ∫ γ, (1 - φ (γ fve_B_e)) ∂Mhat = 1 - ∫ γ, φ (γ fve_B_e) ∂Mhat := by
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

/-! ## Counts versus the endpoint -/

lemma fve_B_seg_tr (m : ℕ) (X : Seq) : fve_B_seg m (tr 1 X) = Sheffield.segment X (1 - m) 0 := by
  unfold fve_B_seg tr
  rw [GMS.segment_shift]
  congr 1 <;> ring

/-- On `X(1−m,0)` burger-free (and all `F` identified), for both types `b`:
`cO_b ≤ √m · Zᵐ(−1)_b ≤ cO_b + cF`. -/
lemma fve_B_count {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (h0 : (window X (1 - m) 0).burgers = []) (b : Burger) :
    (cO (window X (1 - m) 0) b : ℝ) ≤ √(m : ℝ) * crd b (fve_B_Zend m X) ∧
      √(m : ℝ) * crd b (fve_B_Zend m X) ≤ cO (window X (1 - m) 0) b + cF (window X (1 - m) 0) := by
  have hm' : |(-(m : ℤ))| ≤ m := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have e := dB_Zn hm hX hm' b
  have hpt : fve_B_Zend m X = GMS.ZnPath m X 1 ⟨((-(m : ℤ) : ℤ) : ℝ) / m, mem_Icc_div hm hm'⟩ := by
    unfold fve_B_Zend
    rw [negHalf_apply]
    congr 1
    apply Subtype.ext
    simp only [coe_rhoN, fve_B_e]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    push_cast
    rw [neg_div, div_self hm0]; norm_num
  rw [hpt, ← e]
  exact Dm_bounds hX b m h0

end FV
