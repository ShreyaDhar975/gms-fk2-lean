import GMSFK2.NoOrderBounds

/-!
# The step `eqn-KQ-pos` of Proposition `prop-no-order-lower`

The proof of `prop-no-order-lower` (`NoOrderBounds.lean`) uses the display `eqn-KQ-pos`: for
`C > 1`, `δ ∈ (0, 1/2)`, uniformly in `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²`, with
`m = ⌊(1−δ)h⌋`,
`P((K_{n,m}^H, Q_{n,m}^H) ∈ [n − δ²h², n − δ²h²/2] × [c − δh, c + δh] | I > n) ≽ 1`.
The paper attributes this to [GMS, Theorem A.1]. In `NoOrderBounds.lean` the display is the
hypothesis `KQPos p`.

## Main results
* `not_KQPos`: **`KQPos p` as stated is false** (for every `p`). For `C = 16`, `δ = 1/4`,
  `h = c = ⌈8√n⌉` we get `δ²h²/2 ≥ 2n`, so the time window contains no admissible `K ≥ 0`, while
  `P(I > n) > 0`. The paper only needs the case `δ C ≤ 1/8`.
* `KQPos'`: `KQPos` with the extra hypothesis `δ C ≤ 1/2`.
* `KQPos_holds`: `KQPos' p` for `p ∈ (0, 1/2)`.
* `no_order_lower_cond'`, `no_order_lower'`: Proposition `prop-no-order-lower` (both displays)
  with the `KQPos` hypothesis discharged. `no_order_lower_cond_of` is a copy of
  `no_order_lower_cond` that takes `KQPos'`; only the line using the hypothesis changes. The
  original theorems cannot be used, because their hypothesis is false.

## Proof of `KQPos_holds`
1. *Meander limit* (`no_order_conv_ML`). This is GMS `no_order_conv` (Theorem A.1, i.e.
   `thm-no-order-conv`) with the same proof, but it keeps the measure `M̂` produced by
   `Imported.MeanderLimit`, so `M̂` is known to satisfy `IsMeanderLaw`. The conditional laws of
   `negHalf (refl Zⁿ)` given `I > n` converge to `M̂` on bounded `1`-Lipschitz test functions.
2. *Positivity on tubes* (`cond_tube_pos`). The new imported premise `Imported.MeanderSupport`
   gives `M̂(B(f, r)) > 0` for paths `f` in the open quadrant. A Lipschitz bump then gives
   `P(I > n, ‖negHalf (refl Zⁿ) − f‖ < r) ≥ c P(I > n)` for large `n`.
3. *Counts are path values* (`kq_count_eq`). On `I > n`, `N_b(X(1,j)) = √n ·
   (negHalf (refl Zⁿ))_b(−j/n)`. This holds off the null set where some `F` is unmatched.
4. *Locating `K`* (`KH_last`; this is the converse of `KPred_after`). On `I > n` with
   `N_H(X(1,n)) > m ≥ 1`, `K_{n,m}^H > 0` is the last visit of `N_H(X(1,·))` to `m`. This follows
   from `DEquiv`, `KH_spec` and `KPred_after`. So if `N_H(X(1,j₁)) < m` and
   `N_H(X(1,j)) > m` on `[j₂, n]`, then `K ∈ [j₁, j₂)` (`KQ_of_bounds`).
5. *Target path* (`kqTgt`). In forward time `s`, the target is `(α s, y₀ min(2s, 1))` with
   `α = (1−δ)x₀ / (1 − 11δ²x₀²/16)`. Its hamburger coordinate crosses the level `(1−δ)x₀` in the
   middle of the time window `[1 − 3δ²x₀²/4, 1 − 5δ²x₀²/8]`, with margin
   `≥ d = δ²/(32 C³)`. A tube of radius `d/4` forces `KQEv` for every
   `(h/√n, c/√n)` within `d/4` of `(x₀, y₀)` (`KQ_arith`, `KQ_of_close`).
6. *Uniformity*. A compactness cover of `[1/C, C]²` (`kq_finite_good`, the pattern of
   `CornerLower.lean`).

## Imported premises
`Shimura43`, `Shimura2`, `BMSupport`, `MeanderUniform`, `MinCDFCont`, `MeanderLimit` (those of GMS
`no_order_conv`), `SheffieldCoupling` (only to supply Brownian motions), and the new
**`Imported.MeanderSupport`**: the support theorem for the quadrant meander (Shimura 1985;
Garbit 2009). The corollaries also use the premises of `no_order_lower_cond`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS

namespace FK2
namespace Imported

open PS XA

/-- The defining property of the meander law `M̂` in `GMS.Imported.MeanderLimit`, for the
Brownian motions `B`: `∫ F dM̂` is the limit of `E[F(Γ_{z,s}(Z)) | stay]` as `z, s → 0`. -/
def IsMeanderLaw {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (p : unitInterval) (Mhat : Measure PathT) : Prop :=
  ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F → ∀ η : ℝ, 0 < η → ∃ ζ0 : ℝ, 0 < ζ0 ∧
    ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → z.1 ≤ ζ0 → z.2 ≤ ζ0 → ∀ s : ℝ, 0 < s → s ≤ ζ0 →
      |∫ γ in GMS.PS.stayZ z s, F (GMS.PS.negHalf (GMS.PS.Gam z s γ)) ∂(P'.map (Zlimit B p 1))
        - (∫ γ, F γ ∂Mhat) * ((P'.map (Zlimit B p 1)) (GMS.PS.stayZ z s)).toReal| ≤
        η * ((P'.map (Zlimit B p 1)) (GMS.PS.stayZ z s)).toReal

/-- **Support theorem for the Brownian meander in the quadrant** (imported).

Let `Z = Zlimit B p` be the correlated planar Brownian motion of eq. `eqn-bm-cov` (`p ∈ (0,1/2)`)
and let `M̂` be a probability law with the property `IsMeanderLaw` of `GMS.Imported.MeanderLimit`.
Since `P(stay) > 0` for `z` in the open quadrant, that property determines `M̂`: it is the law of
`t ↦ Ẑ(−t)` (`t ∈ [−1,0]`, constant on `[0,1]`), where `Ẑ` is `Z` started at `0` and conditioned to
stay in the quadrant up to time `1` (Shimura's meander). The claim is that `M̂` charges every
open sup-norm ball around a continuous path `f` with `f = 0` on `[0,1]` that lies in the open
quadrant at every time `t ∈ [−1, 0)`.

References: M. Shimura, *Excursions in a cone for two-dimensional Brownian motion*,
J. Math. Kyoto Univ. 25 (1985) 433–443 (construction of the cone meander and its density);
R. Garbit, *Brownian motion conditioned to stay in a cone*, J. Math. Kyoto Univ. 49 (2009)
573–592 (the meander as the weak limit of `Z` started at `z → 0` conditioned on `stay`, and its
description as an `h`-transform). The support statement follows from these: after any time
`ε > 0` the meander is an `h`-transform of Brownian motion killed on leaving the cone (with a
positive density at time `ε`), so the classical support theorem applies on `[ε, 1]`, and the
behaviour on `[0, ε]` is controlled by the scaling of the meander. This is the "positivity of the
meander law on tubes" which [GMS, Theorem A.1] is invoked for in the proof of
`prop-no-order-lower` (display `eqn-KQ-pos`). -/
def MeanderSupport : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    ∀ Mhat : Measure PathT, IsProbabilityMeasure Mhat → IsMeanderLaw P' B p Mhat →
      ∀ f : PathT, (∀ t : Set.Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) → f t = 0) →
        (∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) < 0 → 0 < (f t).1 ∧ 0 < (f t).2) →
        ∀ r : ℝ, 0 < r → 0 < Mhat (Metric.ball f r)

end Imported
end FK2

namespace AO

open XA FS KR Sheffield.Proved.IS
open _root_.GMS.PS

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- `no_order_conv`, keeping the meander law of `Imported.MeanderLimit` (so that it also
satisfies `IsMeanderLaw`). Same proof. -/
theorem no_order_conv_ML (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧
      FK2.Imported.IsMeanderLaw P' (Bs B) p Mhat ∧ ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
          F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
          (mu p {X | (window X 1 n).orders = []}).toReal)
        atTop (𝓝 (∫ γ, F γ ∂Mhat)) := by
  obtain ⟨Mhat, hMp, hML⟩ := ML P' (Bs B) (hB_s hB) (hind_s hind) p hp
  refine ⟨Mhat, hMp, hML, fun F hF => ?_⟩
  set Mh := ∫ γ, F γ ∂Mhat
  have hMh : |Mh| ≤ ‖F‖ := by
    have := norm_integral_le_of_norm_le_const (μ := Mhat) (C := ‖F‖)
      (Eventually.of_forall fun γ => F.norm_coe_le_norm γ)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  obtain ⟨cX, hcX, hX⟩ := X_asymp_noOrder Shi Shi2 B hB hind p hp0 hp 1 one_pos
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (mu p (JnO n)).toReal := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact lt_of_lt_of_le (mul_pos hcX (Real.rpow_pos_of_pos hn0 _)) (hX n hn)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := 6 + 6 * ‖F‖
  have hC : 0 < C := by positivity
  set η := min (1 / 4) (ε / (2 * C))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη : η ≤ 1 / 4 := min_le_left _ _
  have hηC : C * η < ε := by
    have : η ≤ ε / (2 * C) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left this hC.le
    rw [show C * (ε / (2 * C)) = ε / 2 by field_simp] at this
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((nb_keyB Shi Shi2 Sup MU MC B hB hind p hp0 hp F hF Mh
    hMh (fun η hη => hML F hF η hη) hη0 hη).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hk, hn1⟩ := hN n hn
  have hP := hpos n hn1
  rw [Real.dist_eq]
  have e : (∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) / (mu p (JnO n)).toReal - Mh =
      ((∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) - Mh * (mu p (JnO n)).toReal) /
        (mu p (JnO n)).toReal := by field_simp
  show |(∫ X in JnO n, F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) / (mu p (JnO n)).toReal - Mh| < ε
  rw [e, abs_div, abs_of_pos hP, div_lt_iff₀ hP]
  calc _ ≤ C * η * (mu p (JnO n)).toReal := hk
    _ < ε * (mu p (JnO n)).toReal := mul_lt_mul_of_pos_right hηC hP

end AO

namespace FK2

open PS XA AO

/-! ### Conditional tube probabilities -/

/-- A `1`-Lipschitz bump: `max 0 (r − dist γ f)`. -/
def kqBump (f : PathT) (r : ℝ) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ => max 0 (r - dist γ f),
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
    (2 * |r|) (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      have h1 : |max 0 (r - dist x f)| ≤ |r| := by
        rw [abs_le]; constructor
        · linarith [le_max_left 0 (r - dist x f), abs_nonneg r]
        · exact max_le (abs_nonneg r) (by linarith [dist_nonneg (x := x) (y := f), le_abs_self r])
      have h2 : |max 0 (r - dist y f)| ≤ |r| := by
        rw [abs_le]; constructor
        · linarith [le_max_left 0 (r - dist y f), abs_nonneg r]
        · exact max_le (abs_nonneg r) (by linarith [dist_nonneg (x := y) (y := f), le_abs_self r])
      rw [Real.dist_eq]
      calc |max 0 (r - dist x f) - max 0 (r - dist y f)|
          ≤ |max 0 (r - dist x f)| + |max 0 (r - dist y f)| := abs_sub _ _
        _ ≤ 2 * |r| := by linarith)

lemma kqBump_apply (f : PathT) (r : ℝ) (γ : PathT) : kqBump f r γ = max 0 (r - dist γ f) := rfl

lemma kq_abs_max0_sub (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have h1 : max 0 a ≤ max 0 b + |a - b| :=
    max_le (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
      (by linarith [le_max_right 0 b, le_abs_self (a - b)])
  have h2 : max 0 b ≤ max 0 a + |a - b| :=
    max_le (by linarith [le_max_left 0 a, abs_nonneg (a - b)])
      (by linarith [le_max_right 0 a, neg_abs_le (a - b)])
  rw [abs_le]; constructor <;> linarith

lemma kqBump_lip (f : PathT) (r : ℝ) : LipschitzWith 1 (kqBump f r) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [kqBump_apply, kqBump_apply, Real.dist_eq, NNReal.coe_one, one_mul]
  refine (kq_abs_max0_sub _ _).trans ?_
  have := abs_dist_sub_le x y f
  rw [show r - dist x f - (r - dist y f) = -(dist x f - dist y f) by ring, abs_neg]
  exact this

lemma kqBump_nonneg (f : PathT) (r : ℝ) (γ : PathT) : 0 ≤ kqBump f r γ := le_max_left _ _

lemma kqBump_le (f : PathT) {r : ℝ} (hr : 0 < r) (γ : PathT) :
    kqBump f r γ ≤ (Metric.ball f r).indicator (fun _ => r) γ := by
  rw [kqBump_apply]
  by_cases hγ : γ ∈ Metric.ball f r
  · rw [Set.indicator_of_mem hγ]
    exact max_le hr.le (by linarith [dist_nonneg (x := γ) (y := f)])
  · rw [Set.indicator_of_notMem hγ]
    have hd : r ≤ dist γ f := by simpa [Metric.mem_ball] using hγ
    exact max_le le_rfl (by linarith)

lemma kqBump_pos (f : PathT) {r : ℝ} {γ : PathT} (hγ : dist γ f < r) : 0 < kqBump f r γ := by
  rw [kqBump_apply]; exact lt_max_of_lt_right (by linarith)

/-- **Conditional tube probabilities.** If the conditional laws of `negHalf (refl Zⁿ)` given
`I > n` converge to `M̂` and `M̂` charges the ball `B(f, r)`, then
`P(I > n, ‖negHalf (refl Zⁿ) − f‖ < r) ≥ c P(I > n)` for large `n`. -/
theorem cond_tube_pos {p : unitInterval} {Mhat : Measure PathT} [IsProbabilityMeasure Mhat]
    (hconv : ∀ F : PathT →ᵇ ℝ, LipschitzWith 1 F →
      Tendsto (fun n : ℕ => (∫ X in {X | (window X 1 n).orders = []},
          F (negHalf (refl (ZnPath n X 1))) ∂(mu p)) /
          (mu p {X | (window X 1 n).orders = []}).toReal)
        atTop (𝓝 (∫ γ, F γ ∂Mhat)))
    (f : PathT) {r : ℝ} (hr : 0 < r) (hball : 0 < Mhat (Metric.ball f r)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (mu p (JnO n)).toReal ≤
      (mu p (JnO n ∩ {X | dist (negHalf (refl (ZnPath n X 1))) f < r})).toReal := by
  set F := kqBump f r
  set I := ∫ γ, F γ ∂Mhat
  have hIpos : 0 < I := by
    rw [integral_pos_iff_support_of_nonneg (fun γ => kqBump_nonneg f r γ) (F.integrable Mhat)]
    have hsub : Metric.ball f r ⊆ Function.support F := fun γ hγ =>
      (kqBump_pos f (Metric.mem_ball.1 hγ)).ne'
    exact lt_of_lt_of_le hball (measure_mono hsub)
  refine ⟨I / (2 * r), by positivity, ?_⟩
  filter_upwards [(hconv F (kqBump_lip f r)).eventually (lt_mem_nhds (half_lt_self hIpos))]
    with n hn
  set g : Seq → PathT := fun X => negHalf (refl (ZnPath n X 1))
  have hg : Measurable g := measurable_negZnR n
  set S : Set Seq := g ⁻¹' Metric.ball f r
  have hS : MeasurableSet S := hg Metric.isOpen_ball.measurableSet
  have hJm : MeasurableSet (JnO n) := by
    have := measurableSet_Igt n; rwa [Igt_eq] at this
  set a := ∫ X in JnO n, F (g X) ∂(mu p)
  set b := (mu p (JnO n)).toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  change I / 2 < a / b at hn
  have hbpos : 0 < b := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hn; linarith
  have hab : I / 2 * b < a := by rwa [lt_div_iff₀ hbpos] at hn
  have hint : Integrable (fun X => F (g X)) ((mu p).restrict (JnO n)) :=
    Integrable.of_bound (F.continuous.measurable.comp hg).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun X => F.norm_coe_le_norm _)
  have hle : a ≤ r * (mu p (JnO n ∩ S)).toReal := by
    calc a ≤ ∫ X in JnO n, S.indicator (fun _ => r) X ∂(mu p) := by
          refine integral_mono hint ((integrable_const r).indicator hS) fun X => ?_
          have := kqBump_le f hr (g X)
          by_cases hX : X ∈ S
          · rw [Set.indicator_of_mem hX]
            rwa [Set.indicator_of_mem (show g X ∈ Metric.ball f r from hX)] at this
          · rw [Set.indicator_of_notMem hX]
            rwa [Set.indicator_of_notMem (show g X ∉ Metric.ball f r from hX)] at this
      _ = r * (mu p (JnO n ∩ S)).toReal := by
          rw [integral_indicator_const r hS, smul_eq_mul, mul_comm, measureReal_def,
            Measure.restrict_apply hS, Set.inter_comm]
  have : I / (2 * r) * b * r = I / 2 * b := by field_simp
  have h3 : I / (2 * r) * b * r ≤ r * (mu p (JnO n ∩ S)).toReal := by linarith
  have h4 : I / (2 * r) * b ≤ (mu p (JnO n ∩ S)).toReal := by
    rw [mul_comm r] at h3; exact le_of_mul_le_mul_right h3 hr
  exact h4

/-! ### From counts to the event `KQEv` -/

/-- On `I > n`, if `N_H(X(1,n)) > m ≥ 1`, then `K = K_{n,m}^H > 0`, `N_H(X(1,K)) = m`, and
`N_H(X(1,j)) ≥ m + 1` for `j ∈ (K, n]` (`K` is the last visit of `N_H(X(1,·))` to `m`). -/
lemma KH_last {X : Seq} {n m : ℕ} (hI : X ∈ Igt n) (hm : 1 ≤ m)
    (hmn : m < cB (window X 1 n) .H) :
    0 < KH X n m ∧ KH X n m ≤ n - 1 ∧ cB (window X 1 (KH X n m)) .H = m ∧
      ∀ j, KH X n m < j → j ≤ n → m + 1 ≤ cB (window X 1 j) .H := by
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    rw [window_empty X (by norm_num)] at hmn
    simp [cB, Reduced.empty] at hmn
  have hord : (window X 1 n).orders = [] := hI n hn le_rfl
  have hE : X ∈ LocalEvent n (cB (window X 1 n) .H) (cB (window X 1 n) .C) :=
    ⟨hord, rfl, rfl⟩
  rw [DEquiv hm hmn] at hE
  have hK0 := hE.1
  obtain ⟨hKP, hKn⟩ := KH_spec hK0
  exact ⟨hK0, hKn, hKP.2.1, fun j hj hjn => KPred_after hKP hj hjn⟩

/-- **The event `KQEv` from count bounds.** -/
lemma KQ_of_bounds {X : Seq} {n h c m j₁ j₂ : ℕ} {δ : ℝ} (hI : X ∈ Igt n) (hm1 : 1 ≤ m)
    (hm : m = ⌊(1 - δ) * h⌋₊)
    (hj₁ : cB (window X 1 j₁) .H < m) (hj₁n : j₁ ≤ n)
    (hj₂ : ∀ j, j₂ ≤ j → j ≤ n → m < cB (window X 1 j) .H) (hj₂n : j₂ ≤ n)
    (hC : ∀ j, j₁ ≤ j → j ≤ j₂ → (c : ℝ) - δ * h ≤ cB (window X 1 j) .C ∧
      (cB (window X 1 j) .C : ℝ) ≤ c + δ * h)
    (hK1 : (n : ℝ) - δ ^ 2 * (h : ℝ) ^ 2 ≤ j₁) (hK2 : (j₂ : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / 2) :
    X ∈ KQEv n h c δ := by
  obtain ⟨hK0, hKn, hKm, hafter⟩ := KH_last hI hm1 (hj₂ n hj₂n le_rfl)
  set K := KH X n m with hKdef
  have hKj₁ : j₁ ≤ K := by
    by_contra hlt
    push Not at hlt
    have := hafter j₁ hlt hj₁n
    omega
  have hKj₂ : K < j₂ := by
    by_contra hle
    push Not at hle
    have := hj₂ K hle (by omega)
    omega
  have hK1' : (j₁ : ℝ) ≤ K := by exact_mod_cast hKj₁
  have hK2' : (K : ℝ) ≤ j₂ := by exact_mod_cast hKj₂.le
  obtain ⟨hC1, hC2⟩ := hC K hKj₁ hKj₂.le
  show X ∈ Igt n ∧ 0 < KH X n ⌊(1 - δ) * h⌋₊ ∧ _
  rw [← hm]
  refine ⟨hI, hK0, by linarith, by linarith, ?_, ?_⟩
  · unfold QH; exact hC1
  · unfold QH; exact hC2

/-! ### Counts as values of the rescaled path -/

/-- The time `−j/n ∈ [−1, 1]` (projected). -/
def kqT (n j : ℕ) : Set.Icc (-1 : ℝ) 1 := Set.projIcc (-1) 1 (by norm_num) (-((j : ℝ) / n))

lemma coe_kqT {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) : ((kqT n j : Set.Icc (-1 : ℝ) 1) : ℝ) =
    -((j : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (j : ℝ) / n ≤ 1 := by
    rw [div_le_one hn0]; exact_mod_cast hj
  have h2 : 0 ≤ (j : ℝ) / n := by positivity
  unfold kqT
  rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]

/-- On `I > n` (and off the null set where some `F` is unmatched), `N_b(X(1,j)) = √n ·
(negHalf (refl Zⁿ))_b(−j/n)` for `j ≤ n`. -/
lemma kq_count_eq {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n)
    {j : ℕ} (hj : j ≤ n) (b : Burger) :
    (cB (window X 1 j) b : ℝ) = √(n : ℝ) * crd b (negHalf (refl (ZnPath n X 1)) (kqT n j)) := by
  have hm : |((j : ℕ) : ℤ)| ≤ n := by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hj
  have e := dB_Zn hn hX hm b
  have hord : (window X 1 (j : ℤ)).orders = [] := by
    have hI' := hI n hn le_rfl
    exact noOrd_mono X hj hI'
  have e2 := Dm_boundsO hX b j hord
  have hpt : negHalf (refl (ZnPath n X 1)) (kqT n j) =
      ZnPath n X 1 ⟨(((j : ℕ) : ℤ) : ℝ) / n, mem_Icc_div hn hm⟩ := by
    rw [negHalf_apply, refl_apply]
    congr 1
    apply Subtype.ext
    simp only [coe_rhoN, coe_kqT hn hj]
    have : 0 ≤ (j : ℝ) / n := by positivity
    rw [min_eq_left (by linarith)]
    push_cast; ring
  rw [hpt, ← e, e2]

/-- Closeness in sup norm controls each coordinate at each time. -/
lemma kq_crd_close {γ f : PathT} {r : ℝ} (h : dist γ f < r) (t : Set.Icc (-1 : ℝ) 1) (b : Burger) :
    |crd b (γ t) - crd b (f t)| < r :=
  lt_of_le_of_lt ((abs_crd_sub b _ _).trans (ContinuousMap.dist_apply_le_dist t)) h

/-! ### The target path -/

/-- The target path `t ↦ (α s, y₀ min(2s, 1))`, `s = max(−t, 0)`: in forward time `s`, the
hamburger coordinate grows linearly with slope `α` and the cheeseburger coordinate rises to `y₀`
by time `1/2` and then stays there. -/
def kqTgt (α y₀ : ℝ) : PathT :=
  ⟨fun t => (α * max (-(t : ℝ)) 0, y₀ * min (2 * max (-(t : ℝ)) 0) 1), by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_const.mul (continuous_subtype_val.neg.max continuous_const)
    · exact continuous_const.mul ((continuous_const.mul
        (continuous_subtype_val.neg.max continuous_const)).min continuous_const)⟩

lemma kqTgt_zero (α y₀ : ℝ) (t : Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ (t : ℝ)) : kqTgt α y₀ t = 0 := by
  have : max (-(t : ℝ)) 0 = 0 := max_eq_right (by linarith)
  simp only [kqTgt, ContinuousMap.coe_mk, this, mul_zero, min_eq_left (zero_le_one' ℝ)]
  rfl

lemma kqTgt_pos {α y₀ : ℝ} (hα : 0 < α) (hy : 0 < y₀) (t : Set.Icc (-1 : ℝ) 1) (ht : (t : ℝ) < 0) :
    0 < (kqTgt α y₀ t).1 ∧ 0 < (kqTgt α y₀ t).2 := by
  have : max (-(t : ℝ)) 0 = -(t : ℝ) := max_eq_left (by linarith)
  simp only [kqTgt, ContinuousMap.coe_mk, this]
  exact ⟨mul_pos hα (by linarith), mul_pos hy (lt_min (by linarith) one_pos)⟩

lemma kqTgt_H {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (α y₀ : ℝ) :
    crd .H (kqTgt α y₀ (kqT n j)) = α * ((j : ℝ) / n) := by
  have h2 : 0 ≤ (j : ℝ) / n := by positivity
  simp only [crd, kqTgt, ContinuousMap.coe_mk, coe_kqT hn hj, neg_neg, max_eq_left h2]

lemma kqTgt_C {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hj2 : (n : ℝ) ≤ 2 * j) (α y₀ : ℝ) :
    crd .C (kqTgt α y₀ (kqT n j)) = y₀ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : 0 ≤ (j : ℝ) / n := by positivity
  have h3 : 1 ≤ 2 * ((j : ℝ) / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn0]; linarith
  simp only [crd, kqTgt, ContinuousMap.coe_mk, coe_kqT hn hj, neg_neg, max_eq_left h2,
    min_eq_right h3, mul_one]

/-! ### The deterministic step: closeness to the target forces `KQEv` -/

/-- The uniform margin `d = δ²/(32 C³)`. -/
def dK (C δ : ℝ) : ℝ := δ ^ 2 / (32 * C ^ 3)

/-- The slope `α = ℓ₀/ū` with `ℓ₀ = (1−δ)x₀`, `ū = 1 − 11 δ² x₀²/16`. -/
def αK (δ x₀ : ℝ) : ℝ := (1 - δ) * x₀ / (1 - 11 / 16 * (δ ^ 2 * x₀ ^ 2))

lemma kq_floor_bounds {u : ℝ} (hu : 0 ≤ u) : (⌊u⌋₊ : ℝ) ≤ u ∧ u - 1 < ⌊u⌋₊ :=
  ⟨Nat.floor_le hu, by have := Nat.lt_floor_add_one u; linarith⟩

lemma kq_ceil_bounds {u : ℝ} (hu : 0 ≤ u) : u ≤ (⌈u⌉₊ : ℝ) ∧ (⌈u⌉₊ : ℝ) < u + 1 :=
  ⟨Nat.le_ceil u, Nat.ceil_lt_add_one hu⟩

set_option maxHeartbeats 1000000 in
/-- **Arithmetic core.** Count bounds of tube type around the target imply `KQEv`. -/
lemma KQ_arith {C δ x₀ y₀ : ℝ} (hC : 1 < C) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hδC : δ * C ≤ 1 / 2)
    (hx₀ : 1 / C ≤ x₀) (hx₀' : x₀ ≤ C) {n h c : ℕ} (hn : 16 * C ^ 2 ≤ δ ^ 2 * n)
    (hnd : 2 ≤ dK C δ * √(n : ℝ))
    (hx : |(h : ℝ) / √(n : ℝ) - x₀| < dK C δ / 4) (hy : |(c : ℝ) / √(n : ℝ) - y₀| < dK C δ / 4)
    {X : Seq} (hI : X ∈ Igt n)
    (hH : ∀ j : ℕ, j ≤ n →
      |(cB (window X 1 j) .H : ℝ) / √(n : ℝ) - αK δ x₀ * ((j : ℝ) / n)| < dK C δ / 4)
    (hCc : ∀ j : ℕ, j ≤ n → (n : ℝ) ≤ 2 * j →
      |(cB (window X 1 j) .C : ℝ) / √(n : ℝ) - y₀| < dK C δ / 4) :
    X ∈ KQEv n h c δ := by
  have hC0 : 0 < C := by linarith
  set d := dK C δ with hd
  set sn := √(n : ℝ) with hsn
  have hn0 : (0 : ℝ) < n := by
    have : 0 < δ ^ 2 * n := lt_of_lt_of_le (by positivity) hn
    by_contra h0; push Not at h0
    have : δ ^ 2 * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    linarith
  have hsn0 : 0 < sn := Real.sqrt_pos.2 hn0
  have hsq : sn ^ 2 = n := Real.sq_sqrt hn0.le
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by
    have : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC.le
    have : δ ^ 2 * (n : ℝ) ≤ n :=
      mul_le_of_le_one_left hn0.le (pow_le_one₀ hδ0.le (by linarith))
    linarith)
  -- basic sizes
  have hx₀0 : 0 < x₀ := lt_of_lt_of_le (by positivity) hx₀
  have hδx : δ * x₀ ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hx₀' hδ0.le) hδC
  set a₀ := δ ^ 2 * x₀ ^ 2 with ha₀
  have ha₀e : a₀ = (δ * x₀) ^ 2 := by rw [ha₀]; ring
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀4 : a₀ ≤ 1 / 4 := by
    rw [ha₀e]; have := pow_le_pow_left₀ (by positivity) hδx 2; linarith
  set ℓ₀ := (1 - δ) * x₀ with hℓ₀
  have hℓ₀0 : 0 < ℓ₀ := mul_pos (by linarith) hx₀0
  set ub := 1 - 11 / 16 * a₀ with hub
  have hub0 : 1 / 2 ≤ ub := by linarith
  have hub1 : ub ≤ 1 := by linarith
  set α := αK δ x₀ with hα
  have hαe : α = ℓ₀ / ub := rfl
  have hα0 : 0 < α := div_pos hℓ₀0 (by linarith)
  set d₀ := ℓ₀ * a₀ / 16 with hd₀
  -- `d ≤ d₀`
  have hC3 : 0 < C ^ 3 := by positivity
  have hxC : 1 ≤ C * x₀ := by rwa [div_le_iff₀ hC0, mul_comm] at hx₀
  have hxC3 : 1 ≤ (C * x₀) ^ 3 := one_le_pow₀ hxC
  have hdd₀ : d ≤ d₀ := by
    rw [hd, dK, hd₀, hℓ₀, ha₀, div_le_iff₀ (by positivity)]
    have e : (1 - δ) * x₀ * (δ ^ 2 * x₀ ^ 2) / 16 * (32 * C ^ 3) =
        2 * (1 - δ) * δ ^ 2 * (C * x₀) ^ 3 := by ring
    rw [e]
    have h1 : δ ^ 2 ≤ δ ^ 2 * (C * x₀) ^ 3 := le_mul_of_one_le_right (by positivity) hxC3
    have h2 : 1 ≤ 2 * (1 - δ) := by linarith
    have h3 : δ ^ 2 * (C * x₀) ^ 3 ≤ 2 * (1 - δ) * (δ ^ 2 * (C * x₀) ^ 3) :=
      le_mul_of_one_le_left (by positivity) h2
    have e' : 2 * (1 - δ) * δ ^ 2 * (C * x₀) ^ 3 = 2 * (1 - δ) * (δ ^ 2 * (C * x₀) ^ 3) := by ring
    linarith
  have hd0 : 0 < d := by rw [hd, dK]; positivity
  -- `d ≤ x₀ / 128` and `d ≤ δ x₀`
  have hd_small : d ≤ δ * x₀ / 4 := by
    rw [hd, dK, div_le_iff₀ (by positivity)]
    have e : δ * x₀ / 4 * (32 * C ^ 3) = 8 * δ * (C * x₀) * C ^ 2 := by ring
    rw [e]
    have h1 : δ ^ 2 ≤ δ := pow_le_of_le_one hδ0.le (by linarith) (by norm_num)
    have h2 : 1 ≤ C ^ 2 := one_le_pow₀ hC.le
    have h3 : δ ≤ δ * (C * x₀) := le_mul_of_one_le_right hδ0.le hxC
    have h4 : δ * (C * x₀) ≤ δ * (C * x₀) * C ^ 2 := le_mul_of_one_le_right (by positivity) h2
    have e' : 8 * δ * (C * x₀) * C ^ 2 = 8 * (δ * (C * x₀) * C ^ 2) := by ring
    have h5 : 0 ≤ δ * (C * x₀) * C ^ 2 := by positivity
    linarith
  have hdx : d ≤ x₀ / 8 := by
    have : δ * x₀ ≤ 1 / 2 * x₀ := mul_le_mul_of_nonneg_right hδ.le hx₀0.le
    linarith
  set ρ := d / 4 with hρ
  -- `x = h/√n`
  set x := (h : ℝ) / sn with hxdef
  have hhx : (h : ℝ) = x * sn := by rw [hxdef]; field_simp
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hxlo : x₀ - ρ < x := by linarith
  have hxhi : x < x₀ + ρ := by linarith
  have hx0 : 0 < x := by linarith
  -- `x²` bounds
  have hxsq1 : x₀ ^ 2 - x₀ ^ 2 / 16 ≤ x ^ 2 := by
    have h1 : x₀ - x₀ / 32 ≤ x := by linarith
    have h2 : (x₀ - x₀ / 32) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have e : (x₀ - x₀ / 32) ^ 2 = 961 / 1024 * x₀ ^ 2 := by ring
    have := sq_nonneg x₀
    linarith
  have hxsq2 : x ^ 2 ≤ x₀ ^ 2 + x₀ ^ 2 / 8 := by
    have h1 : x ≤ x₀ + x₀ / 32 := by linarith
    have h2 : x ^ 2 ≤ (x₀ + x₀ / 32) ^ 2 := pow_le_pow_left₀ hx0.le h1 2
    have e : (x₀ + x₀ / 32) ^ 2 = 1089 / 1024 * x₀ ^ 2 := by ring
    have := sq_nonneg x₀
    linarith
  have hδh2 : δ ^ 2 * (h : ℝ) ^ 2 = δ ^ 2 * x ^ 2 * n := by rw [hhx, mul_pow, hsq]; ring
  have hδn : 16 ≤ a₀ * n := by
    have : 1 / C ^ 2 ≤ x₀ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hx₀ 2; rwa [div_pow, one_pow] at this
    have h1 : 16 * C ^ 2 * (1 / C ^ 2) = 16 := by field_simp
    have h2 : δ ^ 2 * n * (1 / C ^ 2) ≤ δ ^ 2 * n * x₀ ^ 2 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : 16 * C ^ 2 * (1 / C ^ 2) ≤ δ ^ 2 * n * (1 / C ^ 2) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have e : δ ^ 2 * n * x₀ ^ 2 = δ ^ 2 * x₀ ^ 2 * n := by ring
    rw [ha₀]; linarith
  -- times
  set u₁ := 1 - 3 / 4 * a₀ with hu₁
  set u₂ := 1 - 5 / 8 * a₀ with hu₂
  set j₁ := ⌊u₁ * n⌋₊ with hj₁
  set j₂ := ⌈u₂ * n⌉₊ with hj₂
  obtain ⟨hj₁a, hj₁b⟩ := kq_floor_bounds (show 0 ≤ u₁ * n by
    have : 0 ≤ u₁ := by linarith
    positivity)
  obtain ⟨hj₂a, hj₂b⟩ := kq_ceil_bounds (show 0 ≤ u₂ * n by
    have : 0 ≤ u₂ := by linarith
    positivity)
  have hj₂n : j₂ ≤ n := by
    rw [hj₂]; apply Nat.ceil_le.2
    have : u₂ * n ≤ 1 * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
    linarith
  have hj₁n : j₁ ≤ n := by
    have : (j₁ : ℝ) ≤ n := by
      have : u₁ * n ≤ 1 * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
      linarith
    exact_mod_cast this
  have hj₁₂ : j₁ ≤ j₂ := by
    have : (j₁ : ℝ) ≤ j₂ := by
      have : u₁ * n ≤ u₂ * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
      linarith
    exact_mod_cast this
  have hn64 : 64 ≤ (n : ℝ) := by
    have : a₀ * n ≤ (1 / 4) * n := mul_le_mul_of_nonneg_right ha₀4 hn0.le
    linarith
  have hj₁half : (n : ℝ) ≤ 2 * j₁ := by
    have : (13 / 16) * (n : ℝ) ≤ u₁ * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
    linarith
  -- `m`
  set m := ⌊(1 - δ) * h⌋₊ with hm
  have hmh : (0 : ℝ) ≤ (1 - δ) * h := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  obtain ⟨hm1, hm2⟩ := kq_floor_bounds hmh
  have hsn_big : 4 / δ ≤ sn := by
    rw [div_le_iff₀ hδ0]
    have h1 : (4 * C) ^ 2 ≤ (δ * sn) ^ 2 := by
      rw [mul_pow δ sn, hsq]
      have : (4 * C) ^ 2 = 16 * C ^ 2 := by ring
      linarith
    have h2 : 4 * C ≤ δ * sn := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num)).1 h1
    have := mul_comm sn δ
    linarith
  have hm_one : 1 ≤ m := by
    have h1 : x₀ / 2 ≤ x := by linarith
    have h2 : 1 / C * (4 / δ) ≤ x₀ * sn := mul_le_mul hx₀ hsn_big (by positivity) hx₀0.le
    have h3 : 8 ≤ 1 / C * (4 / δ) := by
      rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]; linarith
    have h4 : (2 : ℝ) ≤ (1 - δ) * h := by
      rw [hhx]
      have h5 : x₀ / 2 * sn ≤ x * sn := mul_le_mul_of_nonneg_right h1 hsn0.le
      have h6 : 4 ≤ x * sn := by linarith
      have h7 : 1 / 2 * (x * sn) ≤ (1 - δ) * (x * sn) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have : (1 - δ) * (x * sn) = (1 - δ) * x * sn := by ring
      linarith
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hsninv : 1 / sn ≤ d / 2 := by
    rw [div_le_iff₀ hsn0]; linarith
  -- scaled level `m / √n`
  have hlev1 : ℓ₀ - ρ - d / 2 < (m : ℝ) / sn := by
    rw [lt_div_iff₀ hsn0]
    have e1 : (1 - δ) * (h : ℝ) = (1 - δ) * x * sn := by rw [hhx]; ring
    have h0 : (1 - δ) * (x₀ - x) ≤ ρ :=
      (mul_le_mul_of_nonneg_left (by linarith : x₀ - x ≤ ρ) (by linarith : 0 ≤ 1 - δ)).trans
        (mul_le_of_le_one_left (by positivity) (by linarith))
    have h1 : ℓ₀ - ρ ≤ (1 - δ) * x := by
      have : ℓ₀ - (1 - δ) * x = (1 - δ) * (x₀ - x) := by rw [hℓ₀]; ring
      linarith
    have h2 : (ℓ₀ - ρ - d / 2) * sn ≤ (1 - δ) * x * sn - 1 := by
      have h3 : 1 ≤ d / 2 * sn := by
        have := hsninv; rw [div_le_iff₀ hsn0] at this; linarith
      have h4 := mul_le_mul_of_nonneg_right h1 hsn0.le
      have e : (ℓ₀ - ρ - d / 2) * sn = (ℓ₀ - ρ) * sn - d / 2 * sn := by ring
      linarith
    linarith
  have hlev2 : (m : ℝ) / sn ≤ ℓ₀ + ρ := by
    rw [div_le_iff₀ hsn0]
    have h1 : (1 - δ) * x ≤ ℓ₀ + ρ := by
      have h0 : (1 - δ) * (x - x₀) ≤ ρ :=
        (mul_le_mul_of_nonneg_left (by linarith : x - x₀ ≤ ρ) (by linarith : 0 ≤ 1 - δ)).trans
          (mul_le_of_le_one_left (by positivity) (by linarith))
      have : (1 - δ) * x - ℓ₀ = (1 - δ) * (x - x₀) := by rw [hℓ₀]; ring
      linarith
    have e1 : (1 - δ) * (h : ℝ) = (1 - δ) * x * sn := by rw [hhx]; ring
    have := mul_le_mul_of_nonneg_right h1 hsn0.le
    linarith
  -- `α u₁ ≤ ℓ₀ − d₀` and `ℓ₀ + d₀ ≤ α u₂`
  have hαu₁ : α * u₁ ≤ ℓ₀ - d₀ := by
    rw [hαe, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : (ℓ₀ - d₀) * ub - ℓ₀ * u₁ = d₀ * (1 - ub) := by
      rw [hd₀, hub, hu₁]; ring
    have : 0 ≤ d₀ * (1 - ub) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hαu₂ : ℓ₀ + d₀ ≤ α * u₂ := by
    rw [hαe, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have : ℓ₀ * u₂ - (ℓ₀ + d₀) * ub = d₀ * (1 - ub) := by
      rw [hd₀, hub, hu₂]; ring
    have : 0 ≤ d₀ * (1 - ub) := mul_nonneg (by positivity) (by linarith)
    linarith
  -- (T1)
  have hT1 : cB (window X 1 j₁) .H < m := by
    have h1 := (abs_lt.1 (hH j₁ hj₁n)).2
    have h2 : α * ((j₁ : ℝ) / n) ≤ α * u₁ := by
      apply mul_le_mul_of_nonneg_left _ hα0.le
      rw [div_le_iff₀ hn0]; exact hj₁a
    have h3 : (cB (window X 1 j₁) .H : ℝ) / sn < (m : ℝ) / sn := by linarith
    have := (div_lt_div_iff_of_pos_right hsn0).1 h3
    exact_mod_cast this
  -- (T2)
  have hT2 : ∀ j, j₂ ≤ j → j ≤ n → m < cB (window X 1 j) .H := by
    intro j hj hjn
    have h1 := (abs_lt.1 (hH j hjn)).1
    have hjR : (j₂ : ℝ) ≤ j := by exact_mod_cast hj
    have h2 : α * u₂ ≤ α * ((j : ℝ) / n) := by
      apply mul_le_mul_of_nonneg_left _ hα0.le
      rw [le_div_iff₀ hn0]; linarith
    have h3 : (m : ℝ) / sn < (cB (window X 1 j) .H : ℝ) / sn := by linarith
    have := (div_lt_div_iff_of_pos_right hsn0).1 h3
    exact_mod_cast this
  -- (T3)
  have hT3 : ∀ j, j₁ ≤ j → j ≤ j₂ → (c : ℝ) - δ * h ≤ cB (window X 1 j) .C ∧
      (cB (window X 1 j) .C : ℝ) ≤ c + δ * h := by
    intro j hj1 hj2
    have hjR : (j₁ : ℝ) ≤ j := by exact_mod_cast hj1
    have hC' := abs_lt.1 (hCc j (hj2.trans hj₂n) (by linarith))
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have hδh : d / 2 * sn ≤ δ * h := by
      rw [hhx]
      have h1 : d / 2 ≤ δ * x := by
        have : δ * x₀ / 2 ≤ δ * x := by
          have h5 := mul_le_mul_of_nonneg_left (by linarith : x₀ / 2 ≤ x) hδ0.le
          have e : δ * x₀ / 2 = δ * (x₀ / 2) := by ring
          linarith
        linarith
      have := mul_le_mul_of_nonneg_right h1 hsn0.le
      linarith
    have hcC : |(cB (window X 1 j) .C : ℝ) / sn - (c : ℝ) / sn| < d / 2 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hsn0, div_lt_iff₀ hsn0] at hcC
    obtain ⟨k1, k2⟩ := abs_lt.1 hcC
    constructor <;> linarith
  -- assemble
  refine KQ_of_bounds hI hm_one hm hT1 hj₁n hT2 hj₂n hT3 ?_ ?_
  · -- `n − δ²h² ≤ j₁`
    rw [hδh2]
    have h1 : δ ^ 2 * (x₀ ^ 2 - x₀ ^ 2 / 16) * n ≤ δ ^ 2 * x ^ 2 * n := by
      apply mul_le_mul_of_nonneg_right _ hn0.le
      exact mul_le_mul_of_nonneg_left hxsq1 (by positivity)
    have e : δ ^ 2 * (x₀ ^ 2 - x₀ ^ 2 / 16) * n = 15 / 16 * (a₀ * n) := by rw [ha₀]; ring
    have e2 : u₁ * n = n - 3 / 4 * (a₀ * n) := by rw [hu₁]; ring
    linarith
  · -- `j₂ ≤ n − δ²h²/2`
    rw [hδh2]
    have h1 : δ ^ 2 * x ^ 2 * n ≤ δ ^ 2 * (x₀ ^ 2 + x₀ ^ 2 / 8) * n := by
      apply mul_le_mul_of_nonneg_right _ hn0.le
      exact mul_le_mul_of_nonneg_left hxsq2 (by positivity)
    have e : δ ^ 2 * (x₀ ^ 2 + x₀ ^ 2 / 8) * n = 9 / 8 * (a₀ * n) := by rw [ha₀]; ring
    have e2 : u₂ * n = n - 5 / 8 * (a₀ * n) := by rw [hu₂]; ring
    linarith

/-- Path closeness to the target forces `KQEv`. -/
lemma KQ_of_close {C δ x₀ y₀ : ℝ} (hC : 1 < C) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hδC : δ * C ≤ 1 / 2) (hx₀ : 1 / C ≤ x₀) (hx₀' : x₀ ≤ C) {n h c : ℕ} (hn1 : 1 ≤ n)
    (hn : 16 * C ^ 2 ≤ δ ^ 2 * n) (hnd : 2 ≤ dK C δ * √(n : ℝ))
    (hx : |(h : ℝ) / √(n : ℝ) - x₀| < dK C δ / 4) (hy : |(c : ℝ) / √(n : ℝ) - y₀| < dK C δ / 4)
    {X : Seq} (hI : X ∈ Igt n) (hX : ∀ k, Y X k ≠ .flex)
    (hcl : dist (negHalf (refl (ZnPath n X 1))) (kqTgt (αK δ x₀) y₀) < dK C δ / 4) :
    X ∈ KQEv n h c δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hval : ∀ j, j ≤ n → ∀ b, (cB (window X 1 j) b : ℝ) / √(n : ℝ) =
      crd b (negHalf (refl (ZnPath n X 1)) (kqT n j)) := by
    intro j hj b
    rw [kq_count_eq hn1 hX hI hj b]; field_simp
  refine KQ_arith hC hδ0 hδ hδC hx₀ hx₀' hn hnd hx hy hI (fun j hj => ?_) (fun j hj hj2 => ?_)
  · have := kq_crd_close hcl (kqT n j) .H
    rwa [kqTgt_H hn1 hj, ← hval j hj] at this
  · have := kq_crd_close hcl (kqT n j) .C
    rwa [kqTgt_C hn1 hj hj2, ← hval j hj] at this

/-- `finite_good` (`CornerLower.lean`), also returning that the center lies in `K`. -/
lemma kq_finite_good {K : Set (ℝ × ℝ)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (Q : ℝ × ℝ → ℝ → ℕ → Prop) (hQ : ∀ z ∈ K, ∃ c > 0, ∃ M, Q z c M)
    (hmono : ∀ z c c' M M', c' ≤ c → M ≤ M' → Q z c M → Q z c' M') :
    ∃ c > 0, ∃ M, ∀ w ∈ K, ∃ z ∈ K, dist w z < ρ ∧ Q z c M := by
  classical
  choose! c hc M hM using hQ
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z ρ)
    (fun z _ => Metric.ball_mem_nhds z hρ)
  refine ⟨if h : t.Nonempty then t.inf' h c else 1, ?_, t.sup M, fun w hw => ?_⟩
  · split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun z hz => hc z (htK z hz)
    · exact one_pos
  · obtain ⟨z, hzt, hwz⟩ := Set.mem_iUnion₂.1 (hcov hw)
    have hne : t.Nonempty := ⟨z, hzt⟩
    refine ⟨z, htK z hzt, Metric.mem_ball.1 hwz, hmono z (c z) _ (M z) _ ?_ (Finset.le_sup hzt)
      (hM z (htK z hzt))⟩
    rw [dite_eq_left hne]; exact Finset.inf'_le c hzt

/-! ### `eqn-KQ-pos` -/

/-- **`eqn-KQ-pos`, corrected**: `KQPos` with the extra hypothesis `δ C ≤ 1/2`. Without it the
statement is false (`not_KQPos`): if `δ² h²/2 > n` the window `[n − δ²h², n − δ²h²/2]` contains
no positive time. In the proof of `prop-no-order-lower` one has `δ = 1/(8(A+1)C²)`, so
`δ C ≤ 1/8`. -/
def KQPos' (p : unitInterval) : Prop :=
  ∀ C : ℝ, 1 < C → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → δ * C ≤ 1 / 2 →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
      (c : ℝ) ≤ C * √(n : ℝ) → c₀ * (mu p (Igt n)).toReal ≤ (mu p (KQEv n h c δ)).toReal

lemma αK_pos {C δ x₀ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hδC : δ * C ≤ 1 / 2)
    (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ C) : 0 < αK δ x₀ := by
  unfold αK
  have hδx : δ * x₀ ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hx₀' hδ0.le) hδC
  have : δ ^ 2 * x₀ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (by positivity) hδx 2
    rw [mul_pow] at this; linarith
  exact div_pos (mul_pos (by linarith) hx₀) (by linarith)

lemma kq_div_sqrt_bounds {C : ℝ} {n : ℕ} (hn : 1 ≤ n) {h : ℕ}
    (h1 : √(n : ℝ) / C ≤ h) (h2 : (h : ℝ) ≤ C * √(n : ℝ)) :
    (h : ℝ) / √(n : ℝ) ∈ Set.Icc (1 / C) C := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  constructor
  · rw [le_div_iff₀ hs, div_mul_eq_mul_div, one_mul]; exact h1
  · rw [div_le_iff₀ hs]; exact h2

section Main

variable (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) (Sup : Imported.BMSupport)
  (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit)
  (MS : Imported.MeanderSupport) (hSC : Imported.SheffieldCoupling)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include Shi Shi2 Sup MU MC ML MS hSC hp0 hp1 in
/-- **`eqn-KQ-pos`** (in the corrected form `KQPos'`). -/
theorem KQPos_holds : KQPos' p := by
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hMp, hMLaw, hconv⟩ :=
    no_order_conv_ML (P' := Cc.P) Shi Shi2 Sup MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp1
  have _ := hMp
  intro C hC δ hδ0 hδ hδC
  have hC0 : 0 < C := by linarith
  set d := dK C δ with hd
  have hd0 : 0 < d := by rw [hd, dK]; positivity
  set K : Set (ℝ × ℝ) := Set.Icc (1 / C) C ×ˢ Set.Icc (1 / C) C with hKdef
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set T : ℝ × ℝ → ℕ → Set Seq := fun z n =>
    {X | dist (negHalf (refl (ZnPath n X 1))) (kqTgt (αK δ z.1) z.2) < d / 4} with hT
  obtain ⟨c₀, hc₀, M, hcov⟩ := kq_finite_good hK (show 0 < d / 4 by positivity)
    (fun z c M => ∀ n : ℕ, M ≤ n → c * (mu p (Igt n)).toReal ≤ (mu p (Igt n ∩ T z n)).toReal)
    (by
      intro z hz
      have hz1 : 0 < z.1 := lt_of_lt_of_le (by positivity) hz.1.1
      have hz2 : 0 < z.2 := lt_of_lt_of_le (by positivity) hz.2.1
      have hα := αK_pos hδ0 hδ hδC hz1 hz.1.2
      have hball := MS Cc.P (Bs Cc.B) (hB_s Cc.hB) (hind_s Cc.hind) p hp0 hp1 Mhat hMp hMLaw
        (kqTgt (αK δ z.1) z.2) (kqTgt_zero _ _) (kqTgt_pos hα hz2) (d / 4) (by positivity)
      obtain ⟨c, hc, hev⟩ := cond_tube_pos hconv _ (by positivity) hball
      obtain ⟨M, hM⟩ := eventually_atTop.1 hev
      refine ⟨c, hc, M, fun n hn => ?_⟩
      have := hM n hn
      rw [← Igt_eq] at this
      exact this)
    (fun z c c' M M' hcc hMM hQ n hn =>
      (mul_le_mul_of_nonneg_right hcc ENNReal.toReal_nonneg).trans (hQ n (hMM.trans hn)))
  set N : ℕ := ⌈16 * C ^ 2 / δ ^ 2 + (2 / d) ^ 2⌉₊ + 1 with hN
  refine ⟨c₀, hc₀, max M N, fun n hn h c hh1 hh2 hc1 hc2 => ?_⟩
  have hnM : M ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := le_trans (by omega) hnN
  have hnR : 16 * C ^ 2 / δ ^ 2 + (2 / d) ^ 2 ≤ n := by
    have := Nat.le_ceil (16 * C ^ 2 / δ ^ 2 + (2 / d) ^ 2)
    have h2 : ((⌈16 * C ^ 2 / δ ^ 2 + (2 / d) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show ⌈16 * C ^ 2 / δ ^ 2 + (2 / d) ^ 2⌉₊ ≤ n by omega)
    linarith
  have hn16 : 16 * C ^ 2 ≤ δ ^ 2 * n := by
    have : 16 * C ^ 2 / δ ^ 2 ≤ n := by linarith [sq_nonneg (2 / d)]
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hnd : 2 ≤ d * √(n : ℝ) := by
    have h1 : (2 / d) ^ 2 ≤ n := by
      have : 0 ≤ 16 * C ^ 2 / δ ^ 2 := by positivity
      linarith
    have h2 : 2 / d ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le h1
    rw [div_le_iff₀ hd0] at h2; linarith
  have hw : ((h : ℝ) / √(n : ℝ), (c : ℝ) / √(n : ℝ)) ∈ K :=
    ⟨kq_div_sqrt_bounds hn1 hh1 hh2, kq_div_sqrt_bounds hn1 hc1 hc2⟩
  obtain ⟨z, hzK, hwz, hQ⟩ := hcov _ hw
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hwz
  refine (hQ n hnM).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [ae_noflex p] with X hX hXs
  exact KQ_of_close hC hδ0 hδ hδC hzK.1.1 hzK.1.2 hn1 hn16 hnd hwz.1 hwz.2 hXs.1 hX hXs.2

end Main

/-! ### The original `KQPos` is false -/

lemma kq_Igt_pos (p : unitInterval) (n : ℕ) : 0 < mu p (Igt n) := by
  have e : {X : Seq | ∀ i ∈ Finset.Icc (1 : ℤ) n, X i = .burger .H} =
      Set.pi (↑(Finset.Icc (1 : ℤ) n)) (fun _ => {Sym.burger .H}) := by
    ext X; simp [Set.mem_pi]
  have hpos : 0 < mu p {X : Seq | ∀ i ∈ Finset.Icc (1 : ℤ) n, X i = .burger .H} := by
    rw [e, mu, Measure.infinitePi_pi (μ := fun _ : ℤ => symLaw p) (s := Finset.Icc (1 : ℤ) n)
      (t := fun _ => {Sym.burger .H}) (fun _ _ => measurableSet_singleton _)]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [Sheffield.Proved.SE.symLaw_singleton]
    simp [symWeight]
  refine lt_of_lt_of_le hpos (measure_mono fun X hX i hi hin => ?_)
  exact (window_allH X (a := 1) (b := i) fun k h1 h2 =>
    hX k (Finset.mem_Icc.2 ⟨h1, by omega⟩)).2

/-- **The step `KQPos` of `NoOrderBounds.lean`, as stated there, is false** (for every `p`):
for `C = 16`, `δ = 1/4` and `h = c = ⌈8√n⌉`, one has `δ²h²/2 ≥ 2n`, so `K ≤ n − δ²h²/2 < 0` is
impossible and `KQEv n h c δ = ∅`, while `P(I > n) > 0`. The corrected form is `KQPos'`. -/
theorem not_KQPos (p : unitInterval) : ¬ KQPos p := by
  intro hK
  obtain ⟨c₀, hc₀, n₀, hb⟩ := hK 16 (by norm_num) (1 / 4) (by norm_num) (by norm_num)
  set n := n₀ + 1 with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  set h := ⌈8 * √(n : ℝ)⌉₊ with hh
  have hh1 : 8 * √(n : ℝ) ≤ h := Nat.le_ceil _
  have hh2 : (h : ℝ) < 8 * √(n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlo : √(n : ℝ) / 16 ≤ h := by linarith
  have hhi : (h : ℝ) ≤ 16 * √(n : ℝ) := by linarith
  have hempty : KQEv n h h (1 / 4) = ∅ := by
    ext X
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, -, hK2, -, -⟩
    have h64 : 64 * (n : ℝ) ≤ (h : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hh1 2
      rw [mul_pow, hsq] at this; linarith
    have : (0 : ℝ) ≤ KH X n ⌊(1 - 1 / 4) * (h : ℝ)⌋₊ := Nat.cast_nonneg _
    nlinarith
  have := hb n (by omega) h h hlo hhi hlo hhi
  rw [hempty, measure_empty, ENNReal.toReal_zero] at this
  have hpos : 0 < (mu p (Igt n)).toReal := ENNReal.toReal_pos (kq_Igt_pos p n).ne' (measure_ne_top _ _)
  have := mul_pos hc₀ hpos
  linarith

section LowerCorr

open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 1600000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- Copy of `no_order_lower_cond` (`NoOrderBounds.lean`) from the corrected hypothesis `KQPos'`
(the original hypothesis `KQPos` is false, `not_KQPos`); only the use of the hypothesis changes.
**Proposition `prop-no-order-lower`, `eqn-no-order-lower-cond`** (conditional on the paper's
step `eqn-KQ-pos`, see `KQPos'`), in product form: since `E_n^{h,c} ⊆ {I > n}`, this is
`P(E_n^{h,c} | I > n) ≥ c₀ n^{−1}`. Parity `Even (n + h + c)` is added (otherwise
`E_n^{h,c} = ∅`); `n ≥ C²` is replaced by `n ≥ n₀(C)` (for small `n` the paper's statement can
fail, e.g. `h + c > n`). -/
theorem no_order_lower_cond_of (hKQ : KQPos' p) (C : ℝ) (hC : 1 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ h c : ℕ,
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      Even (n + h + c) →
        c₀ / n * (mu p (Igt n)).toReal ≤ (mu p (LocalEvent n h c)).toReal := by
  obtain ⟨A, hA, m0, hreg⟩ := JH_local_reg hSC hLC hHJ hNA hDoney hp0 hp1 8 (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨g0, hg0, m0', hlow⟩ := JH_local_lower hSC hLC hHJ hDoney hp0 hp1 8 (by norm_num)
  obtain ⟨CE, -, hCE, -, N1, hEup, -⟩ := ET_bounds hSC hLC hHJ hNA hDoney hp0 hp1 Shi Shi2
  have hC0 : 0 < C := by linarith
  set δ : ℝ := 1 / (8 * (A + 1) * C ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδC : δ * (A + 1) * C ^ 2 = 1 / 8 := by rw [hδ]; field_simp
  have hδ8 : δ ≤ 1 / 8 := by
    have : 1 ≤ (A + 1) * C ^ 2 := by nlinarith
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hδC2 : δ * C ≤ 1 / 2 := by
    have h1 : 1 ≤ (A + 1) * C := by
      have : 1 * 1 ≤ (A + 1) * C := mul_le_mul (by linarith) hC.le (by norm_num) (by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ * C by positivity)
    have e : δ * C * ((A + 1) * C) = δ * (A + 1) * C ^ 2 := by ring
    linarith
  obtain ⟨c₁, hc₁, n₁, hKQn⟩ := hKQ C hC δ hδ0 (by linarith) hδC2
  set E' : ℝ := CE + 1
  have hE' : 0 < E' := by positivity
  set c₂ : ℝ := g0 / (32 * E' * δ ^ 2 * C ^ 2) with hc₂
  set M₁ : ℝ := (max m0 m0' : ℕ) + 2
  set Nr : ℝ := max (C * M₁ / δ) (8 * C * A) with hNr
  refine ⟨c₂ * c₁, by positivity, max n₁ ⌈Nr ^ 2⌉₊, fun n hn h c hh1 hh2 hc1 hc2 hpar => ?_⟩
  set sn := √(n : ℝ) with hsn
  have hNsn : Nr ≤ sn := by
    rw [hsn]; refine Real.le_sqrt_of_sq_le ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hsn0 : 0 < sn := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hNsn
  have hn0 : (0 : ℝ) < n := by
    have := Real.sqrt_pos.1 (hsn ▸ hsn0); exact this
  have hsq : sn ^ 2 = n := Real.sq_sqrt hn0.le
  -- scale facts
  have hδh : M₁ ≤ δ * h := by
    have h1 : C * M₁ / δ ≤ sn := (le_max_left _ _).trans hNsn
    have h2 : sn ≤ C * h := by rw [div_le_iff₀ hC0] at hh1; linarith
    rw [div_le_iff₀ hδ0] at h1
    have h3 : C * M₁ ≤ C * (δ * h) := by
      have := mul_le_mul_of_nonneg_left h2 hδ0.le
      linarith
    exact le_of_mul_le_mul_left h3 hC0
  have hM₁ : (2 : ℝ) ≤ M₁ := by simp only [M₁]; linarith [(Nat.cast_nonneg (max m0 m0') : (0:ℝ) ≤ _)]
  have hδh8 : δ * h ≤ h / 8 := by
    have := mul_le_mul_of_nonneg_right hδ8 (Nat.cast_nonneg (α := ℝ) h); linarith
  have hh16 : (16 : ℝ) ≤ h := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have e1δ : (1 - δ) * h = h - δ * h := by ring
  set m := ⌊(1 - δ) * h⌋₊ with hm
  have hm1 : (m : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by rw [e1δ]; linarith)
  have hm2 : (1 - δ) * h - 1 < m := by have := Nat.lt_floor_add_one ((1 - δ) * h); linarith
  rw [e1δ] at hm1 hm2
  have hmh : m ≤ h := by
    have : (m : ℝ) ≤ h := by linarith [mul_pos hδ0 hh0]
    exact_mod_cast this
  have hm_pos : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hmlt : m < h := by
    have : (m : ℝ) < h := by linarith [mul_pos hδ0 hh0]
    exact_mod_cast this
  set r := h - m with hr
  have hrR : (r : ℝ) = h - m := by rw [hr]; push_cast [Nat.cast_sub hmh]; ring
  have hr1 : δ * h ≤ r := by rw [hrR]; linarith
  have hr2 : (r : ℝ) ≤ 2 * (δ * h) := by rw [hrR]; linarith
  have hrm0 : m0 ≤ r ∧ m0' ≤ r := by
    have : ((max m0 m0' : ℕ) : ℝ) ≤ r := by linarith
    have := (Nat.cast_le (α := ℝ)).1 this
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  have hr0 : (0 : ℝ) < r := by linarith
  -- the good realizations
  set Sx : Set (List Sym) := {x | 0 < x.length ∧ (reduce x).orders = [] ∧ frkh x = m ∧
    (n : ℝ) - δ ^ 2 * (h : ℝ) ^ 2 ≤ x.length ∧ (x.length : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / 2 ∧
    (c : ℝ) - δ * h ≤ frkc x ∧ (frkc x : ℝ) ≤ c + δ * h} with hSx
  have hSxc : Sx.Countable := Set.to_countable _
  set c₃ := ENNReal.ofReal (c₂ / n)
  -- each good realization
  have hper : ∀ x ∈ Sx, c₃ * mu p (AK n m x ∩ Igt n) ≤ mu p (AK n m x ∩ LocalEvent n h c) := by
    rintro x ⟨hx0, hxI, hfm, hK1, hK2, hQ1, hQ2⟩
    by_cases hpos : mu p (AK n m x) = 0
    · have : mu p (AK n m x ∩ Igt n) = 0 := measure_mono_null Set.inter_subset_left hpos
      rw [this, mul_zero]; exact bot_le
    obtain ⟨-, hxn⟩ := AK_good hx0 hpos
    set k := n - x.length with hk
    have hkR : (k : ℝ) = n - x.length := by rw [hk]; push_cast [Nat.cast_sub hxn.le]; ring
    have hk1' : δ ^ 2 * (h : ℝ) ^ 2 / 2 ≤ k := by rw [hkR]; linarith
    have hk2' : (k : ℝ) ≤ δ ^ 2 * (h : ℝ) ^ 2 := by rw [hkR]; linarith
    have hδh2 : (δ * h) ^ 2 = δ ^ 2 * (h : ℝ) ^ 2 := by ring
    have hδhsq : (4 : ℝ) ≤ (δ * h) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (hM₁.trans hδh) 2; linarith
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    set l : ℤ := (c : ℤ) - frkc x with hl
    have hlR : |(l : ℝ)| ≤ δ * h := by
      rw [hl]; push_cast; rw [abs_le]; constructor <;> linarith
    -- parity
    have hparity : Even ((k : ℤ) + l + r) := by
      have hp1 := Sheffield.Proved.SE.parity_reduce x
      rw [hxI, burgers_length] at hp1
      have e1 : (reduce x).burgers.count .H = m := hfm
      have e2 : (reduce x).burgers.count .C = frkc x := rfl
      rw [e1, e2] at hp1
      obtain ⟨a, ha⟩ := hp1
      obtain ⟨b, hb⟩ := hpar
      refine ⟨(b : ℤ) - a, ?_⟩
      rw [hk, hl, hr]
      push_cast [Nat.cast_sub hxn.le, Nat.cast_sub hmh]
      simp only [List.length_nil] at ha
      omega
    -- the local estimates
    have hrsq1 : (r : ℝ) ^ 2 ≤ (2 * (δ * h)) ^ 2 := pow_le_pow_left₀ hr0.le hr2 2
    have hrsq2 : (δ * h) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hr1 2
    have hkb1 : (r : ℝ) ^ 2 / 8 ≤ k := by
      have : (2 * (δ * h)) ^ 2 = 4 * (δ * h) ^ 2 := by ring
      linarith
    have hkb2 : (k : ℝ) ≤ 8 * (r : ℝ) ^ 2 := by
      have : 0 ≤ (r : ℝ) ^ 2 := by positivity
      linarith
    have hlb : |(l : ℝ)| ≤ 8 * r := by linarith
    have hL := hlow r hrm0.2 k l hkb1 hkb2 hlb hparity
    have hR := hreg r hrm0.1 k l hkb1 hkb2 hlb hparity
    -- `A r ≤ 𝔠(x)`
    have hAr : A * r ≤ (frkc x : ℝ) :=
      arith_Ar hA.le hδ0.le hC0 hsn0.le hδC hh2 hc1 hQ1 hr2
    -- numerator
    have hnum : ENNReal.ofReal (g0 / (2 * (r : ℝ) ^ 3)) ≤ mu p (NumEv n h m c x) := by
      refine le_trans ?_ (measure_mono (NumEv_sup (h := h) (m := m) (c := c) hxn hAr))
      have hmp : MeasurePreserving (shiftEquiv ((n : ℤ) + 1)) (mu p) (mu p) :=
        Sheffield.Proved.VC.mp_shiftBy p _
      have e := hmp.measure_preimage_equiv (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x) ∩
        {X | ∀ j ∈ Finset.Icc 1 (n - x.length), ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * r})
      change mu p (shiftBy ((n : ℤ) + 1) ⁻¹' _) = _ at e
      rw [e, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      have : g0 / (2 * (r : ℝ) ^ 3) = (1 - 1 / 2) * (g0 / (r : ℝ) ^ 3) := by ring
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_left hL (by norm_num)) hR
    have hden : mu p (Rn n x) ≤ ENNReal.ofReal (E' / √(k : ℝ)) := by
      rw [mu_Rn p hxn, ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (ET k))]
      refine ENNReal.ofReal_le_ofReal ((hEup k hk1).trans ?_)
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hsk : δ * h / 2 ≤ √(k : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (δ * h / 2) ^ 2 = (δ * h) ^ 2 / 4 := by ring
      rw [this]; linarith
    have hratio : c₃ ≤ mu p (NumEv n h m c x) / mu p (Rn n x) := by
      refine le_trans ?_ (ENNReal.div_le_div hnum hden)
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh2' : (h : ℝ) ^ 2 ≤ C ^ 2 * n := by
        rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ hh0.le hh2 2
      exact arith_ratio hg0 hE' hδ0 hC0 hn0 hh0 hr0 hsk (by exact_mod_cast hk1) hr2 hh2'
    have hD := DFormula1 p (n := n) (h := h) (c := c) (m := m) hm_pos hmlt x hx0 hxI hpos
    rw [← cond_mul_eq_inter (measurableSet_AK hx0) (LocalEvent n h c), hD]
    calc c₃ * mu p (AK n m x ∩ Igt n) ≤ c₃ * mu p (AK n m x) := by
          gcongr; exact Set.inter_subset_left
      _ ≤ _ := mul_le_mul_left hratio _
  -- the KQ event is covered by the good realizations
  have hcov : KQEv n h c δ ⊆ ⋃ x ∈ Sx, AK n m x ∩ Igt n := by
    rintro X ⟨hI, hK0, hK1, hK2, hQ1, hQ2⟩
    obtain ⟨hKP, hKn⟩ := KH_spec hK0
    set K := KH X n m
    have hw : window X 1 K = reduce (pref X K) := by
      have := window_Cyl (mem_Cyl_pref X K); rwa [pref_length] at this
    have hS : pref X K ∈ Sx := by
      refine ⟨by rw [pref_length]; exact hK0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hw]; exact hI K hK0 (by omega)
      · unfold frkh; rw [← hw]; exact hKP.2.1
      · rw [pref_length]; exact hK1
      · rw [pref_length]; exact hK2
      · unfold frkc; rw [← hw]; exact hQ1
      · unfold frkc; rw [← hw]; exact hQ2
    exact Set.mem_biUnion hS ⟨⟨(pref_length X K).symm, mem_Cyl_pref X K⟩, hI⟩
  have hdisj : ∀ (B : Set Seq), Sx.PairwiseDisjoint (fun x => AK n m x ∩ B) := by
    intro B x _ y _ hxy
    exact Set.disjoint_left.2 fun X hx hy => hxy (AK_disj hx.1 hy.1)
  have hmeasB : ∀ (B : Set Seq), MeasurableSet B → ∀ x ∈ Sx, MeasurableSet (AK n m x ∩ B) :=
    fun B hB x hx => (measurableSet_AK hx.1).inter hB
  have hmain : c₃ * mu p (KQEv n h c δ) ≤ mu p (LocalEvent n h c) := by
    calc c₃ * mu p (KQEv n h c δ) ≤ c₃ * mu p (⋃ x ∈ Sx, AK n m x ∩ Igt n) := by
          gcongr
      _ = ∑' x : Sx, c₃ * mu p (AK n m x ∩ Igt n) := by
          rw [measure_biUnion hSxc (hdisj _) (hmeasB _ (measurableSet_Igt n)),
            ENNReal.tsum_mul_left]
      _ ≤ ∑' x : Sx, mu p (AK n m x ∩ LocalEvent n h c) := tsum_le_tsum fun x => hper x x.2
      _ = mu p (⋃ x ∈ Sx, AK n m x ∩ LocalEvent n h c) :=
          (measure_biUnion hSxc (hdisj _) (hmeasB _ (measurableSet_LocalEvent n h c))).symm
      _ ≤ mu p (LocalEvent n h c) := measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
  have hmainR : c₂ / n * (mu p (KQEv n h c δ)).toReal ≤ (mu p (LocalEvent n h c)).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hKQ' := hKQn n ((le_max_left _ _).trans hn) h c hh1 hh2 hc1 hc2
  calc c₂ * c₁ / n * (mu p (Igt n)).toReal = c₂ / n * (c₁ * (mu p (Igt n)).toReal) := by ring
    _ ≤ c₂ / n * (mu p (KQEv n h c δ)).toReal := by gcongr
    _ ≤ _ := hmainR

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- **Proposition `prop-no-order-lower`, `eqn-no-order-lower-cond`**, unconditional (modulo the
imported premises): `c₀ n^{−1} P(I > n) ≤ P(E_n^{h,c})` for `n ≥ n₀(C)`,
`(h,c) ∈ [n^{1/2}/C, C n^{1/2}]²`, `Even (n+h+c)`. -/
theorem no_order_lower_cond' (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (MS : Imported.MeanderSupport)
    (C : ℝ) (hC : 1 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ h c : ℕ,
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      Even (n + h + c) →
        c₀ / n * (mu p (Igt n)).toReal ≤ (mu p (LocalEvent n h c)).toReal :=
  no_order_lower_cond_of hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
    (KQPos_holds Shi Shi2 Sup MU MC ML MS hSC hp0 hp1) C hC

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- **Proposition `prop-no-order-lower`, `eqn-no-order-lower`**, unconditional (modulo the
imported premises): `P(E_n^{h,c}) ≥ c₀ ψ₀(n) n^{−1−μ}`. -/
theorem no_order_lower' (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (MS : Imported.MeanderSupport)
    {ψ₀ : ℝ → ℝ} (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))
    (C : ℝ) (hC : 1 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ h c : ℕ,
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      Even (n + h + c) →
        c₀ * (ψ₀ n * (n : ℝ) ^ (-1 - coneMu p)) ≤ (mu p (LocalEvent n h c)).toReal := by
  obtain ⟨c₀, hc₀, n₀, hb⟩ :=
    no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 Sup MU MC ML MS C hC
  refine ⟨c₀, hc₀, max n₀ 1, fun n hn h c hh1 hh2 hc1 hc2 hpar => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have e : c₀ * (ψ₀ n * (n : ℝ) ^ (-1 - coneMu p)) = c₀ / n * (mu p (Igt n)).toReal := by
    rw [hψ n hn1, show (-1 - coneMu p : ℝ) = -1 + -coneMu p by ring, Real.rpow_add hn0,
      Real.rpow_neg_one]
    field_simp
  rw [e]
  exact hb n ((le_max_left _ _).trans hn) h c hh1 hh2 hc1 hc2 hpar

end LowerCorr

end FK2
end GMS
