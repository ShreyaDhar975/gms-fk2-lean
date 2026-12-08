import FV.CompletionBoxLip
import FV.CompletionBoxB

/-!
# FV result 34: meander estimates for the endpoint counts

For fixed `δ ∈ (0,1/2)`, `m = ⌊(1−δ)n⌋`, `σ = √(δ/(1−δ))` (so `√m σ ≈ √(δn)`), the backwards
meander theorem and the premise `MeanderEndpointDensity` give, for large `n`:
* `fve_B_meander_low`: `μ(J > m, x ∈ box(4) or f(x) > n^ν) ≥ (c/2)(3σ/5)^{2+2μ} μ(J > m)`;
* `fve_B_meander_up`: `μ(J > m, h,c ≤ a_n, h∧c ≤ b_n, f ≤ n^ν) ≤ (C_d (κ/ρ) ρ^{2+2μ} + ε) μ(J > m)`
  whenever `a_n + n^ν ≤ (ρ−w)√m` and `b_n + n^ν ≤ (κ−w)√m`.
Here `x = X_{−m}⋯X_{−1}`; flexible orders are handled through `fve_B_count`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- `σ = √(δ/(1−δ))`. -/
def fve_B_sig (δ : ℝ) : ℝ := √(δ / (1 - δ))

lemma fve_B_sig_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) : 0 < fve_B_sig δ :=
  Real.sqrt_pos.2 (div_pos h0 (by linarith))

lemma fve_B_sig_lt_one {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) : fve_B_sig δ < 1 := by
  unfold fve_B_sig
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]; linarith

/-- Scale facts for large `n`: with `t = √m σ`, `m ≥ 1`, `0.9√(δn) ≤ t ≤ √(δn)`,
`√(δn) ≤ √Δ ≤ (8/5) t`, `n^ν ≤ θ t`. -/
lemma fve_B_scale {δ ν : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hν : ν < 1 / 2) {θ : ℝ}
    (hθ : 0 < θ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 ≤ fve_m δ n ∧ 9 / 10 * √(δ * n) ≤ √(fve_m δ n : ℝ) * fve_B_sig δ ∧
      √(fve_m δ n : ℝ) * fve_B_sig δ ≤ √(δ * n) ∧
      √(δ * n) ≤ √((n - fve_m δ n : ℕ) : ℝ) ∧
      √((n - fve_m δ n : ℕ) : ℝ) ≤ 8 / 5 * (√(fve_m δ n : ℝ) * fve_B_sig δ) ∧
      (n : ℝ) ^ ν ≤ θ * (√(fve_m δ n : ℝ) * fve_B_sig δ) := by
  obtain ⟨N1, hN1⟩ := fve_B_rpow_le (a := 2 * ν) (by linarith) (ε := θ ^ 2 * (81 / 100) * δ)
    (by positivity)
  refine ⟨max N1 (⌈10 / δ⌉₊ + 1), fun n hn => ?_⟩
  have hnN1 : N1 ≤ n := le_of_max_le_left hn
  have hn2 : ⌈10 / δ⌉₊ + 1 ≤ n := le_of_max_le_right hn
  have hδn : 10 ≤ δ * n := by
    have h1 := Nat.le_ceil (10 / δ)
    have h2 : ((⌈10 / δ⌉₊ : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (by omega)
    have : 10 / δ ≤ n := by linarith
    rw [div_le_iff₀ hδ0] at this; linarith
  obtain ⟨hmn, hm1, hm2, hΔ⟩ := fve_B_m_facts hδ0 (by linarith) n
  set m := fve_m δ n
  have hσ2 : fve_B_sig δ ^ 2 = δ / (1 - δ) := Real.sq_sqrt (div_nonneg hδ0.le (by linarith))
  have hσ0 : 0 ≤ fve_B_sig δ := Real.sqrt_nonneg _
  set t := √(m : ℝ) * fve_B_sig δ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 = m * (δ / (1 - δ)) := by
    rw [ht, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hσ2]
  have h1δ : 0 < 1 - δ := by linarith
  -- `δn − 1 < t² ≤ δn`
  have ht2u : t ^ 2 ≤ δ * n := by
    rw [ht2, ← mul_div_assoc, div_le_iff₀ h1δ]; nlinarith
  have ht2l : δ * n - 1 ≤ t ^ 2 := by
    rw [ht2, ← mul_div_assoc, le_div_iff₀ h1δ]
    have : (δ * n - 1) * (1 - δ) ≤ ((1 - δ) * n - 1) * δ := by nlinarith
    nlinarith
  have hu0 : 0 ≤ √(δ * n) := Real.sqrt_nonneg _
  have hu2 : √(δ * n) ^ 2 = δ * n := Real.sq_sqrt (by positivity)
  have hm1' : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by
      have : (0 : ℝ) < m := by
        have h : 0 < t ^ 2 := by linarith
        rw [ht2] at h
        exact pos_of_mul_pos_left h (div_pos hδ0 h1δ).le
      have := Nat.cast_pos.1 this
      exact_mod_cast this
    exact_mod_cast this
  have hA : 9 / 10 * √(δ * n) ≤ t := by
    rw [← pow_le_pow_iff_left₀ (by positivity) ht0 two_ne_zero, mul_pow, hu2]; linarith
  have hB : t ≤ √(δ * n) := by
    rw [← pow_le_pow_iff_left₀ ht0 hu0 two_ne_zero, hu2]; exact ht2u
  set Δ := ((n - m : ℕ) : ℝ)
  have hΔ0 : 0 ≤ Δ := Nat.cast_nonneg _
  have hΔl : δ * n ≤ Δ := by rw [hΔ]; linarith
  have hΔu : Δ ≤ δ * n + 1 := by rw [hΔ]; linarith
  have hC : √(δ * n) ≤ √Δ := Real.sqrt_le_sqrt hΔl
  have hD : √Δ ≤ 8 / 5 * t := by
    rw [← pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero,
      Real.sq_sqrt hΔ0, mul_pow]
    nlinarith
  have hE : (n : ℝ) ^ ν ≤ θ * t := by
    have h0 : 0 ≤ (n : ℝ) ^ ν := by positivity
    rw [← pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_pow]
    have := hN1 n hnN1
    rw [show ν * ((2 : ℕ) : ℝ) = 2 * ν by push_cast; ring]
    have : t ^ 2 ≥ 81 / 100 * (δ * n) := by nlinarith
    nlinarith [sq_nonneg θ]
  exact ⟨hm1', hA, hB, hC, hD, hE⟩

lemma fve_B_m_tendsto {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Tendsto (fun n => fve_m δ n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  refine eventually_atTop.2 ⟨⌈((b : ℝ) + 1) / (1 - δ)⌉₊, fun n hn => ?_⟩
  have h1 := Nat.le_ceil (((b : ℝ) + 1) / (1 - δ))
  have h2 : ((⌈((b : ℝ) + 1) / (1 - δ)⌉₊ : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
  have h3 : ((b : ℝ) + 1) ≤ (1 - δ) * n := by
    rw [div_le_iff₀ (by linarith)] at h1; nlinarith
  obtain ⟨-, -, h4, -⟩ := fve_B_m_facts hδ0 (by linarith) n
  have : (b : ℝ) < fve_m δ n + 1 := by linarith
  have : b < fve_m δ n + 1 := by exact_mod_cast this
  omega

lemma fve_B_crdH (z : ℝ × ℝ) : crd .H z = z.1 := rfl
lemma fve_B_crdC (z : ℝ × ℝ) : crd .C z = z.2 := rfl

lemma fve_B_h_tr (m : ℕ) (X : Seq) :
    fve_h (fve_B_seg m (tr 1 X)) = cO (window X (1 - m) 0) .H := by
  rw [fve_h, fve_B_seg_tr]; rfl
lemma fve_B_c_tr (m : ℕ) (X : Seq) :
    fve_c (fve_B_seg m (tr 1 X)) = cO (window X (1 - m) 0) .C := by
  rw [fve_c, fve_B_seg_tr]; rfl
lemma fve_B_f_tr (m : ℕ) (X : Seq) :
    fve_f (fve_B_seg m (tr 1 X)) = cF (window X (1 - m) 0) := by
  rw [fve_f, fve_B_seg_tr]; rfl
lemma fve_B_b_tr (m : ℕ) (X : Seq) :
    (reduce (fve_B_seg m (tr 1 X))).burgers = (window X (1 - m) 0).burgers := by
  rw [fve_B_seg_tr]; rfl

lemma fve_B_measurable_ev1 : Measurable fun γ : PathT => (γ fve_B_e).1 :=
  (continuous_fst.comp (continuous_eval_const fve_B_e)).measurable
lemma fve_B_measurable_ev2 : Measurable fun γ : PathT => (γ fve_B_e).2 :=
  (continuous_snd.comp (continuous_eval_const fve_B_e)).measurable

/-! ## Lower bound on the reference box -/

/-- The reference box: `X_{−m}⋯X_{−1}` in the box of Proposition `lc-lower` with `C = 4`. -/
def fve_B_Wref (ν δ : ℝ) (n : ℕ) : Set Seq :=
  {X | fve_histBox ν 4 δ n (fve_B_seg (fve_m δ n) X)}

/-- Many flexible orders. -/
def fve_B_Bad (ν δ : ℝ) (n : ℕ) : Set Seq :=
  {X | (n : ℝ) ^ ν < fve_f (fve_B_seg (fve_m δ n) X)}

theorem fve_B_meander_low {p : unitInterval} {Mhat : Measure PathT}
    (hM : GMS.PS.IsMeanderLaw p Mhat) {cl : ℝ}
    (hcl : ∀ s : ℝ, 0 < s → s ≤ 1 → cl * s ^ (2 + 2 * GMS.coneMu p) ≤
        (Mhat {γ : PathT | s < (γ fve_B_e).1 ∧ (γ fve_B_e).1 < 2 * s ∧
          s < (γ fve_B_e).2 ∧ (γ fve_B_e).2 < 2 * s}).toReal) (hcl0 : 0 < cl)
    {δ ν : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hν : ν < 1 / 2) :
    ∀ᶠ n in atTop, (cl * (3 / 5 * fve_B_sig δ) ^ (2 + 2 * GMS.coneMu p) / 2) *
        (mu p (fve_B_Jn (fve_m δ n))).toReal ≤
      (mu p (fve_B_Jn (fve_m δ n) ∩ (fve_B_Wref ν δ n ∪ fve_B_Bad ν δ n))).toReal := by
  set σ := fve_B_sig δ with hσdef
  have hσ : 0 < σ := fve_B_sig_pos hδ0 hδ1
  have hσ1 : σ < 1 := fve_B_sig_lt_one hδ0 hδ1
  set g := fve_B_gBox (σ / 2) (3 * σ / 2) with hgdef
  set φ := fve_B_phi g (σ / 10)
  have hφ := fve_B_phi_lip (fve_B_gBox_L1 (σ / 2) (3 * σ / 2)) (show 0 < σ / 10 by positivity)
  set s := 3 / 5 * σ with hsdef
  set L := cl * s ^ (2 + 2 * GMS.coneMu p)
  have hL0 : 0 < L := by positivity
  -- `∫ φ dM̂ ≥ L`
  have : IsProbabilityMeasure Mhat := hM.1
  set S := {γ : PathT | s < (γ fve_B_e).1 ∧ (γ fve_B_e).1 < 2 * s ∧
          s < (γ fve_B_e).2 ∧ (γ fve_B_e).2 < 2 * s}
  have hSm : MeasurableSet S := by
    simp only [S, Set.setOf_and]
    exact (measurableSet_lt measurable_const fve_B_measurable_ev1).inter
      ((measurableSet_lt fve_B_measurable_ev1 measurable_const).inter
        ((measurableSet_lt measurable_const fve_B_measurable_ev2).inter
          (measurableSet_lt fve_B_measurable_ev2 measurable_const)))
  have hint : L ≤ ∫ γ, φ (γ fve_B_e) ∂Mhat := by
    refine (hcl s (by positivity) (by linarith)).trans ?_
    have hle : ∫ γ, S.indicator (fun _ => (1 : ℝ)) γ ∂Mhat ≤ ∫ γ, φ (γ fve_B_e) ∂Mhat := by
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hSm)
        ((fve_B_F φ hφ.continuous (fun _ => fve_B_clip_nonneg _)
          (fun _ => fve_B_clip_le_one _)).integrable Mhat) fun γ => ?_
      by_cases hγ : γ ∈ S
      · rw [Set.indicator_of_mem hγ]
        obtain ⟨h1, h2, h3, h4⟩ := hγ
        refine le_of_eq (fve_B_clip_one ?_).symm
        rw [le_div_iff₀ (by positivity), one_mul]
        simp only [g, fve_B_gBox, le_min_iff]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rw [Set.indicator_of_notMem hγ]; exact fve_B_clip_nonneg _
    rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one] at hle
    exact hle
  have hlow := fve_B_low hM φ _ hφ (fun _ => fve_B_clip_nonneg _) (fun _ => fve_B_clip_le_one _)
    (fun n => fve_m δ n) (fve_B_m_tendsto hδ0 hδ1) (fun n => fve_B_Wref ν δ n ∪ fve_B_Bad ν δ n)
    (fun n => ((fve_B_depOn_seg (fve_m δ n) (fve_histBox ν 4 δ n)).measurableSet).union
      (fve_B_depOn_seg (fve_m δ n) (fun x => (n : ℝ) ^ ν < fve_f x)).measurableSet)
    ?_ (L / 2) (by positivity)
  · filter_upwards [hlow] with n hn
    have h0 : 0 ≤ (mu p (fve_B_Jn (fve_m δ n))).toReal := ENNReal.toReal_nonneg
    have : L / 2 * (mu p (fve_B_Jn (fve_m δ n))).toReal ≤
        ((∫ γ, φ (γ fve_B_e) ∂Mhat) - L / 2) * (mu p (fve_B_Jn (fve_m δ n))).toReal :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    exact (le_of_eq (by ring)).trans (this.trans hn)
  -- support
  obtain ⟨N, hN⟩ := fve_B_scale hδ0 hδ1 hν (θ := 1 / 10) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn X hXb hXF hpos
  obtain ⟨hm1, hA, hB, -, -, hE⟩ := hN n hn
  set m := fve_m δ n
  have hg := fve_B_clip_pos hpos
  have hg' : 0 < g (fve_B_Zend m X) := by
    have := div_pos_iff.1 hg
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (not_lt.2 (by positivity))
  simp only [g, fve_B_gBox, lt_min_iff] at hg'
  obtain ⟨⟨z1l, z1u⟩, z2l, z2u⟩ := hg'
  by_cases hf : (n : ℝ) ^ ν < fve_f (fve_B_seg m (tr 1 X))
  · exact Or.inr hf
  left
  push Not at hf
  rw [fve_B_f_tr] at hf
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm1)
  obtain ⟨cH1, cH2⟩ := fve_B_count hm1 hXF hXb .H
  obtain ⟨cC1, cC2⟩ := fve_B_count hm1 hXF hXb .C
  rw [fve_B_crdH] at cH1 cH2
  rw [fve_B_crdC] at cC1 cC2
  have hnu0 : 0 ≤ (n : ℝ) ^ ν := by positivity
  have k1 : √(m : ℝ) * (fve_B_Zend m X).1 < √(m : ℝ) * (3 * σ / 2) :=
    mul_lt_mul_of_pos_left (by linarith) hsm
  have k2 : √(m : ℝ) * (σ / 2) < √(m : ℝ) * (fve_B_Zend m X).1 :=
    mul_lt_mul_of_pos_left (by linarith) hsm
  have k3 : √(m : ℝ) * (fve_B_Zend m X).2 < √(m : ℝ) * (3 * σ / 2) :=
    mul_lt_mul_of_pos_left (by linarith) hsm
  have k4 : √(m : ℝ) * (σ / 2) < √(m : ℝ) * (fve_B_Zend m X).2 :=
    mul_lt_mul_of_pos_left (by linarith) hsm
  refine ⟨by rw [fve_B_b_tr]; exact hXb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fve_B_h_tr]; linarith
  · rw [fve_B_h_tr]; linarith
  · rw [fve_B_c_tr]; linarith
  · rw [fve_B_c_tr]; linarith
  · rw [fve_B_f_tr]; linarith

/-! ## Upper bounds on corner strips -/

/-- The counts set `h, c ≤ a`, `h ∧ c ≤ b`, `f ≤ n^ν` for `x = X_{−m}⋯X_{−1}`. -/
def fve_B_U (ν δ : ℝ) (a b : ℝ) (n : ℕ) : Set Seq :=
  {X | (fve_h (fve_B_seg (fve_m δ n) X) : ℝ) ≤ a ∧ (fve_c (fve_B_seg (fve_m δ n) X) : ℝ) ≤ a ∧
    min (fve_h (fve_B_seg (fve_m δ n) X) : ℝ) (fve_c (fve_B_seg (fve_m δ n) X)) ≤ b ∧
    (fve_f (fve_B_seg (fve_m δ n) X) : ℝ) ≤ (n : ℝ) ^ ν}

lemma fve_B_measurable_U (ν δ a b : ℝ) (n : ℕ) : MeasurableSet (fve_B_U ν δ a b n) :=
  (fve_B_depOn_seg (fve_m δ n) (fun x => (fve_h x : ℝ) ≤ a ∧ (fve_c x : ℝ) ≤ a ∧
    min (fve_h x : ℝ) (fve_c x) ≤ b ∧ (fve_f x : ℝ) ≤ (n : ℝ) ^ ν)).measurableSet

theorem fve_B_meander_up {p : unitInterval} {Mhat : Measure PathT}
    (hM : GMS.PS.IsMeanderLaw p Mhat) {Cd : ℝ}
    (hCd : ∀ r ζ : ℝ, 0 < r → 0 ≤ ζ → ζ ≤ 1 →
      (Mhat {γ : PathT | |(γ fve_B_e).1| ≤ r ∧ |(γ fve_B_e).2| ≤ r ∧
          min (γ fve_B_e).1 (γ fve_B_e).2 ≤ ζ * r}).toReal ≤
        Cd * ζ * r ^ (2 + 2 * GMS.coneMu p))
    {δ ν : ℝ} {ρ κ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hκ : 0 ≤ κ)
    (hκρ : κ ≤ ρ) (mf : ℕ → ℕ) (hmf : Tendsto mf atTop atTop) (a b : ℕ → ℝ)
    (hab : ∀ᶠ n in atTop, 1 ≤ mf n ∧ a n + (n : ℝ) ^ ν ≤ (ρ - w) * √(mf n : ℝ) ∧
      b n + (n : ℝ) ^ ν ≤ (κ - w) * √(mf n : ℝ))
    (hmδ : ∀ n, mf n = fve_m δ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (mu p (fve_B_Jn (mf n) ∩ fve_B_U ν δ (a n) (b n) n)).toReal ≤
      (Cd * (κ / ρ) * ρ ^ (2 + 2 * GMS.coneMu p) + ε) * (mu p (fve_B_Jn (mf n))).toReal := by
  set φ := fve_B_phi (fve_B_gUp ρ κ) w
  have hφ := fve_B_phi_lip (fve_B_gUp_L1 ρ κ) hw
  have : IsProbabilityMeasure Mhat := hM.1
  set S := {γ : PathT | |(γ fve_B_e).1| ≤ ρ ∧ |(γ fve_B_e).2| ≤ ρ ∧
          min (γ fve_B_e).1 (γ fve_B_e).2 ≤ κ / ρ * ρ}
  have hSm : MeasurableSet S := by
    simp only [S, Set.setOf_and]
    exact (measurableSet_le fve_B_measurable_ev1.abs measurable_const).inter
      ((measurableSet_le fve_B_measurable_ev2.abs measurable_const).inter
        (measurableSet_le (fve_B_measurable_ev1.min fve_B_measurable_ev2) measurable_const))
  have hint : ∫ γ, φ (γ fve_B_e) ∂Mhat ≤ Cd * (κ / ρ) * ρ ^ (2 + 2 * GMS.coneMu p) := by
    refine le_trans ?_ (hCd ρ (κ / ρ) hρ (by positivity) ((div_le_one hρ).2 hκρ))
    have hle : ∫ γ, φ (γ fve_B_e) ∂Mhat ≤ ∫ γ, S.indicator (fun _ => (1 : ℝ)) γ ∂Mhat := by
      refine integral_mono ((fve_B_F φ hφ.continuous (fun _ => fve_B_clip_nonneg _)
          (fun _ => fve_B_clip_le_one _)).integrable Mhat)
        ((integrable_const (1 : ℝ)).indicator hSm) fun γ => ?_
      by_cases hpos : 0 < φ (γ fve_B_e)
      · have hg := fve_B_clip_pos hpos
        have hg' : 0 < fve_B_gUp ρ κ (γ fve_B_e) := by
          rcases div_pos_iff.1 hg with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd h (not_lt.2 hw.le)
        simp only [fve_B_gUp, lt_min_iff, sub_pos, max_lt_iff] at hg'
        have hmem : γ ∈ S := by
          refine ⟨hg'.1.1.le, hg'.1.2.le, ?_⟩
          rw [div_mul_cancel₀ _ hρ.ne']; exact hg'.2.le
        rw [Set.indicator_of_mem hmem]; exact fve_B_clip_le_one _
      · rw [not_lt] at hpos
        exact hpos.trans (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one] at hle
    exact hle
  have hup := fve_B_up hM φ _ hφ (fun _ => fve_B_clip_nonneg _) (fun _ => fve_B_clip_le_one _)
    mf hmf (fun n => fve_B_U ν δ (a n) (b n) n) (fun n => fve_B_measurable_U _ _ _ _ _) ?_ ε hε
  · filter_upwards [hup] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)
  filter_upwards [hab] with n ⟨hm1, ha, hb⟩ X hXb hXF hXU
  rw [hmδ n] at hm1 ha hb hXb ⊢
  set m := fve_m δ n
  obtain ⟨hh, hc, hmin, hf⟩ := hXU
  rw [fve_B_h_tr] at hh hmin
  rw [fve_B_c_tr] at hc hmin
  rw [fve_B_f_tr] at hf
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm1)
  obtain ⟨cH1, cH2⟩ := fve_B_count hm1 hXF hXb .H
  obtain ⟨cC1, cC2⟩ := fve_B_count hm1 hXF hXb .C
  rw [fve_B_crdH] at cH1 cH2
  rw [fve_B_crdC] at cC1 cC2
  set Z := fve_B_Zend m X
  have hZ1u : Z.1 ≤ ρ - w := by
    refine le_of_mul_le_mul_left ?_ hsm; linarith
  have hZ2u : Z.2 ≤ ρ - w := by
    refine le_of_mul_le_mul_left ?_ hsm; linarith
  have hZ1l : 0 ≤ Z.1 := by
    have : (0 : ℝ) ≤ √(m : ℝ) * Z.1 := le_trans (Nat.cast_nonneg _) cH1
    exact nonneg_of_mul_nonneg_right (by linarith) hsm
  have hZ2l : 0 ≤ Z.2 := by
    have : (0 : ℝ) ≤ √(m : ℝ) * Z.2 := le_trans (Nat.cast_nonneg _) cC1
    exact nonneg_of_mul_nonneg_right (by linarith) hsm
  have hZmin : min Z.1 Z.2 ≤ κ - w := by
    rcases min_le_iff.1 hmin with h | h
    · refine (min_le_left _ _).trans (le_of_mul_le_mul_left ?_ hsm); linarith
    · refine (min_le_right _ _).trans (le_of_mul_le_mul_left ?_ hsm); linarith
  refine fve_B_clip_one ?_
  rw [le_div_iff₀ hw, one_mul]
  simp only [fve_B_gUp, le_min_iff, abs_of_nonneg hZ1l, abs_of_nonneg hZ2l]
  refine ⟨?_, by linarith⟩
  have : max Z.1 Z.2 ≤ ρ - w := max_le hZ1u hZ2u
  linarith

end FV
