import GMSFK2.JHNoF
import GMSFK2.HitConv

/-!
# Lemma `prop-J^H-law`: convergence in law of `(m^{−2} J_m^H, m^{−1} L_m^H)`

Route (the paper's): work on the Skorokhod coupling of Sheffield's Theorem 2.5 (`Coupling p`), where
`Zⁿ → Z` locally uniformly a.s. Along `n = m²`:
* `m^{−1} RW_H(k) ≈ −U(−k/m²)` and `m^{−1} RW_C(k) ≈ −V(−k/m²)` uniformly on `k ≤ T m²`
  (`unifApprox_RW`);
* `J_m^H` is the first `k` with `RW_H(k) ≥ m` (`JH_eq_hitT`), and `L_m^H = RW_C(J_m^H)`
  (`LH_eq_RW`);
* Brownian motion crosses a level immediately after hitting it (`Imported.LevelCross`), so
  `hitT_tendsto` and `val_at_hitT` apply.

SIGN: with GMS's conventions `Zⁿ(−k/n) = n^{−1/2}(d(−k), d^*(−k))`, where `d(−k) = −d(X(−k,−1))`.
The limit of `m^{−1}L_m^H` is `−V(−τ)`, with `τ = inf{t ≥ 0 : U(−t) = −1}`. The paper's `V(−τ)` is a
sign slip: its own proof writes `m^{−1}L_m^H = −m^{−1}∑ d(…)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-! ### The path at lattice times -/

lemma Zfull_lattice {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (j : ℤ) (b : Burger) :
    crd b (Zfull (m ^ 2) X ((j : ℝ) / (m : ℝ) ^ 2)) = (dB X b j : ℝ) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Zfull_apply (by nlinarith) X hX]
  have e : ((m ^ 2 : ℕ) : ℝ) * ((j : ℝ) / (m : ℝ) ^ 2) = (j : ℝ) := by
    push_cast; field_simp
  have hs : √((m ^ 2 : ℕ) : ℝ) = m := by push_cast; exact Real.sqrt_sq hm0.le
  rw [e, linInterp_int, hs]
  cases b <;> simp [crd, Dint, dB_H, dB_C, div_eq_inv_mul]

lemma abs_dB_neg_one (X : Seq) (b : Burger) : |(dB X b (-1) : ℤ)| ≤ 1 := by
  have h := Sheffield.Proved.IS.walk_succ (fun i => val b (Y X i)) (-1)
  have h0 : dB X b 0 = 0 := by simp [dB, walk]
  have e : dB X b (-1) = -val b (Y X 0) := by
    simp only [dB] at h0 ⊢; rw [show (-1 : ℤ) + 1 = 0 by ring] at h; omega
  rw [e, abs_neg]
  generalize Y X 0 = s
  rcases s with b' | b' | _
  · rw [val_burger]; split_ifs <;> simp
  · rw [val_order]; split_ifs <;> simp
  · rw [val_flex]; simp

/-- The scaled reversed walk. -/
def aRW (X : Seq) (b : Burger) (m k : ℕ) : ℝ := (RW X b k : ℝ) / m

lemma aRW_eq {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (k : ℕ) :
    aRW X b m k = (dB X b (-1) : ℝ) / m -
      crd b (Zfull (m ^ 2) X (-((k : ℝ) + 1) / (m : ℝ) ^ 2)) := by
  have := Zfull_lattice hm hX (-1 - (k : ℤ)) b
  push_cast at this
  rw [show (-1 - (k : ℝ)) = -((k : ℝ) + 1) by ring] at this
  rw [this, aRW, RW]
  push_cast; ring

lemma abs_crd_sub (b : Burger) (x y : ℝ × ℝ) : |crd b x - crd b y| ≤ dist x y := by
  rw [Prod.dist_eq, ← Real.dist_eq]
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- **Uniform approximation of the reversed walk.** If `Zⁿ → Z` locally uniformly (with `Z`
continuous) and `Xₙ` has no `F` in `Y`, then `m^{−1} RW_b(k) ≈ −Z_b(−k/m²)` on `k ≤ T m²`. -/
theorem unifApprox_RW {Xs : ℕ → Seq} (hX : ∀ n k, Y (Xs n) k ≠ .flex) {Z : ℝ → ℝ × ℝ}
    (hZ : Continuous Z) (hconv : TendstoLocallyUniformly (fun n => Zfull n (Xs n)) Z atTop)
    (b : Burger) :
    UnifApprox (fun m k => aRW (Xs (m ^ 2)) b m k) (fun t => -crd b (Z (-t))) := by
  intro T ε hε
  set K : Set ℝ := Icc (-(|T| + 1)) 1
  have hK : IsCompact K := isCompact_Icc
  -- uniform convergence on `K`
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hU
  have hU' : ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, dist (Z x) (Zfull (m ^ 2) (Xs (m ^ 2)) x) < ε / 3 :=
    (tendsto_pow_atTop two_ne_zero).eventually (hU (ε / 3) (by linarith))
  -- uniform continuity on `K`
  have hUC := hK.uniformContinuousOn_of_continuous hZ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδ, hδZ⟩ := hUC (ε / 3) (by linarith)
  have hsmall : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) ^ 2 < min δ 1 ∧ 1 / (m : ℝ) < ε / 3 := by
    have h1 : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
      exact this.congr fun m => by simp [Function.comp]
    have h2 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    exact (h1.eventually (gt_mem_nhds (lt_min hδ one_pos))).and
      (h2.eventually (gt_mem_nhds (by linarith)))
  filter_upwards [hU', hsmall, eventually_ge_atTop 1] with m hmU hms hm1 k hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [aRW_eq hm1 (hX _) b k]
  set s := (k : ℝ) / (m : ℝ) ^ 2
  set s' := -((k : ℝ) + 1) / (m : ℝ) ^ 2
  have hs'eq : s' = -s - 1 / (m : ℝ) ^ 2 := by simp only [s, s']; field_simp; ring
  have hs0 : 0 ≤ s := by positivity
  have hsT : s ≤ |T| := by
    simp only [s]; rw [div_le_iff₀ hm2]; nlinarith [le_abs_self T]
  have hmemK : -s ∈ K := ⟨by linarith, by linarith⟩
  have hmemK' : s' ∈ K := ⟨by rw [hs'eq]; linarith [hms.1, min_le_right δ 1], by
    rw [hs'eq]; have : 0 < 1 / (m : ℝ) ^ 2 := by positivity
    linarith⟩
  have e1 : |(dB (Xs (m ^ 2)) b (-1) : ℝ) / m| < ε / 3 := by
    rw [abs_div, abs_of_pos hm0]
    have : |(dB (Xs (m ^ 2)) b (-1) : ℝ)| ≤ 1 := by exact_mod_cast abs_dB_neg_one _ b
    calc |(dB (Xs (m ^ 2)) b (-1) : ℝ)| / m ≤ 1 / m := by gcongr
      _ < ε / 3 := hms.2
  have e2 : |crd b (Z s') - crd b (Zfull (m ^ 2) (Xs (m ^ 2)) s')| < ε / 3 :=
    lt_of_le_of_lt (abs_crd_sub b _ _) (hmU s' hmemK')
  have e3 : |crd b (Z (-s)) - crd b (Z s')| < ε / 3 := by
    refine lt_of_le_of_lt (abs_crd_sub b _ _) (hδZ _ hmemK _ hmemK' ?_)
    rw [Real.dist_eq, hs'eq]
    have : 0 < 1 / (m : ℝ) ^ 2 := by positivity
    rw [abs_of_pos (by linarith)]
    linarith [hms.1, min_le_left δ 1]
  calc |(dB (Xs (m ^ 2)) b (-1) : ℝ) / m - crd b (Zfull (m ^ 2) (Xs (m ^ 2)) s') - -crd b (Z (-s))|
      = |(dB (Xs (m ^ 2)) b (-1) : ℝ) / m +
          (crd b (Z s') - crd b (Zfull (m ^ 2) (Xs (m ^ 2)) s')) +
          (crd b (Z (-s)) - crd b (Z s'))| := by ring_nf
    _ ≤ |(dB (Xs (m ^ 2)) b (-1) : ℝ) / m| +
          |crd b (Z s') - crd b (Zfull (m ^ 2) (Xs (m ^ 2)) s')| +
          |crd b (Z (-s)) - crd b (Z s')| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### `J_m^H` as a threshold-crossing time -/

lemma JH_eq_hitT {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m)
    (h : ∃ k, 1 ≤ aRW X .H m k) : JH X m = hitT (aRW X .H m) ∧ 1 ≤ JH X m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := hitT_spec h
  set T := hitT (aRW X .H m)
  have hge : (m : ℤ) ≤ RW X .H T := by
    have : (m : ℝ) ≤ RW X .H T := by
      have := h1; simp only [aRW] at this; rwa [le_div_iff₀ hm0, one_mul] at this
    exact_mod_cast this
  have hlt : ∀ k < T, RW X .H k < m := by
    intro k hk
    have := h2 k hk
    simp only [aRW] at this
    rw [div_lt_iff₀ hm0, one_mul] at this
    exact_mod_cast this
  have hT1 : 1 ≤ T := by
    by_contra h0; push Not at h0
    have : T = 0 := by omega
    rw [this, RW_zero] at hge; omega
  have hTeq : RW X .H T = m := by
    obtain ⟨j, hj⟩ : ∃ j, T = j + 1 := ⟨T - 1, by omega⟩
    have := abs_le.1 (RW_step X .H j)
    have := hlt j (by omega)
    rw [hj] at hge ⊢; omega
  have hex : ∃ j, RW X .H j = m := ⟨T, hTeq⟩
  have hfind : Nat.find hex = T :=
    (Nat.find_eq_iff hex).2 ⟨hTeq, fun n hn => (hlt n hn).ne⟩
  have := JH_eq_hit hX hm hex
  rw [hfind] at this
  exact ⟨this, this ▸ hT1⟩

lemma exists_NH_of_JH {X : Seq} {m : ℕ} (h : 1 ≤ JH X m) : ∃ j, 1 ≤ j ∧ NH X j = m := by
  by_contra hc
  simp only [JH, dite_eq_right hc] at h
  omega

/-! ### Measurability -/

lemma measurable_NH (j : ℕ) : Measurable fun X => NH X j :=
  PS.measurable_window_fun (fun r => cB r .H) _ _

lemma JH_eq_iff (X : Seq) (m k : ℕ) :
    JH X m = k ↔ (k = 0 ∧ ∀ j, 1 ≤ j → NH X j ≠ m) ∨
      (1 ≤ k ∧ NH X k = m ∧ ∀ j, 1 ≤ j → j < k → NH X j ≠ m) := by
  by_cases hex : ∃ j, 1 ≤ j ∧ NH X j = m
  · obtain ⟨h1, h2, h3⟩ := JH_spec hex
    constructor
    · rintro rfl; exact Or.inr ⟨h1, h2, h3⟩
    · rintro (⟨-, hk⟩ | ⟨hk1, hk2, hk3⟩)
      · obtain ⟨j, hj1, hj2⟩ := hex; exact absurd hj2 (hk j hj1)
      · apply le_antisymm
        · by_contra hc; push Not at hc; exact h3 k hk1 hc hk2
        · by_contra hc; push Not at hc; exact hk3 _ h1 hc h2
  · have h0 : JH X m = 0 := by simp only [JH, dite_eq_right hex]
    push Not at hex
    rw [h0]
    constructor
    · rintro rfl; exact Or.inl ⟨rfl, hex⟩
    · rintro (⟨rfl, -⟩ | ⟨hk1, hk2, -⟩)
      · rfl
      · exact absurd hk2 (hex k hk1)

lemma measurable_JH (m : ℕ) : Measurable fun X => JH X m := by
  have hN : ∀ j, Measurable fun X => NH X j = m := fun j =>
    measurableSet_setOfPred.1 (measurable_NH j (measurableSet_singleton m))
  refine measurable_to_countable' fun k => ?_
  have : (fun X => JH X m) ⁻¹' {k} = {X | (k = 0 ∧ ∀ j, 1 ≤ j → NH X j ≠ m) ∨
      (1 ≤ k ∧ NH X k = m ∧ ∀ j, 1 ≤ j → j < k → NH X j ≠ m)} := by
    ext X; exact JH_eq_iff X m k
  rw [this]
  refine measurableSet_setOfPred.2 (Measurable.or (Measurable.and measurable_const ?_)
    (Measurable.and measurable_const (Measurable.and (hN k) ?_)))
  · exact Measurable.forall fun j => Measurable.imp measurable_const (hN j).not
  · exact Measurable.forall fun j => Measurable.imp measurable_const
      (Measurable.imp measurable_const (hN j).not)

lemma measurable_LH (m : ℕ) : Measurable fun X => LH X m := by
  have hF : ∀ k : ℕ, Measurable fun X : Seq =>
      ((cB (window X (-(k : ℤ)) (-1)) .C : ℤ) - cO (window X (-(k : ℤ)) (-1)) .C) := fun k =>
    PS.measurable_window_fun (fun r => ((cB r .C : ℤ) - cO r .C)) _ _
  have := (measurable_from_prod_countable_right (f := fun q : ℕ × Seq =>
      ((cB (window q.2 (-(q.1 : ℤ)) (-1)) .C : ℤ) - cO (window q.2 (-(q.1 : ℤ)) (-1)) .C))
      hF).comp ((measurable_JH m).prodMk measurable_id)
  exact this

/-- The rescaled pair `(m^{−2} J_m^H, m^{−1} L_m^H)`. -/
def JLpair (m : ℕ) (X : Seq) : ℝ × ℝ := ((JH X m : ℝ) / (m : ℝ) ^ 2, (LH X m : ℝ) / m)

lemma measurable_JLpair (m : ℕ) : Measurable (JLpair m) := by
  unfold JLpair
  refine Measurable.prodMk ?_ ?_
  · exact ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp (measurable_JH m)).div_const _
  · exact ((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp (measurable_LH m)).div_const _

end FK2

/-! ### The Brownian input -/

namespace Imported

/-- **Immediate crossing.** For the two-sided correlated Brownian motion `Z = (U, V)` built from four
independent standard Brownian motions, a.s. the process `t ↦ −U(−t)` (`t ≥ 0`, a nondegenerate
linear Brownian motion started at `0`) hits `1` at some `τ > 0`, stays `< 1` before `τ`, and
exceeds `1` in every right neighbourhood of `τ`. (A Brownian motion is recurrent, and by the strong
Markov property and Blumenthal's 0–1 law it crosses a level immediately after hitting it.) -/
def LevelCross : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' → ∀ p : unitInterval,
      ∀ᵐ ω ∂P', ∃ τ > 0, -XA.crd .H (PS.ZB B p ω (-τ)) = 1 ∧
        (∀ s, 0 ≤ s → s < τ → -XA.crd .H (PS.ZB B p ω (-s)) < 1) ∧
        ∀ ε > 0, ∃ s ∈ Ioo τ (τ + ε), 1 < -XA.crd .H (PS.ZB B p ω (-s))

end Imported

namespace FK2

open PS XA
open scoped BoundedContinuousFunction

/-- `τ = inf{t ≥ 0 : U(−t) = −1}`, as the first time `−U(−t)` reaches `1`. -/
def tauU {Ω' : Type} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (ω : Ω') : ℝ :=
  sInf {s | 0 ≤ s ∧ 1 ≤ -crd .H (ZB B p ω (-s))}

/-- The limit pair `(τ, −V(−τ))`. -/
def JLlimit {Ω' : Type} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) (ω : Ω') : ℝ × ℝ :=
  (tauU B p ω, -crd .C (ZB B p ω (-tauU B p ω)))

/-- **Lemma `prop-J^H-law`, coupling form.** On the Skorokhod coupling, a.s.
`(m^{−2} J_m^H, m^{−1} L_m^H) → (τ, −V(−τ))` for the words `X⁽ᵐ²⁾`. -/
theorem JH_law_ae (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ᵐ ω ∂C.P, Tendsto (fun m : ℕ => JLpair m (C.Xs (m ^ 2) ω)) atTop (𝓝 (JLlimit C.B p ω)) := by
  have hnf : ∀ᵐ ω ∂C.P, ∀ n k, Y (C.Xs n ω) k ≠ .flex := ae_all_iff.2 fun n =>
    ae_of_ae_map (C.hXm n).aemeasurable (by rw [C.hlaw n]; exact ae_noflex p)
  filter_upwards [C.hconv, ae_continuous_ZB C.B C.hB p, hnf, hLC C.P C.B C.hB C.hind p]
    with ω hconv hZ hX hτ
  obtain ⟨τ, hτ0, hτ1, hτb, hτc⟩ := hτ
  have htau : tauU C.B p ω = τ := by
    refine IsLeast.csInf_eq ⟨⟨hτ0.le, hτ1.ge⟩, fun s hs => ?_⟩
    by_contra hc; push Not at hc
    exact absurd hs.2 (not_le.2 (hτb s hs.1 hc))
  have hu : Continuous fun t => -crd .H (ZB C.B p ω (-t)) :=
    (continuous_fst.comp (hZ.comp continuous_neg)).neg
  have hv : Continuous fun t => -crd .C (ZB C.B p ω (-t)) :=
    (continuous_snd.comp (hZ.comp continuous_neg)).neg
  obtain ⟨hex, hJ⟩ := hitT_tendsto hu hτ0 hτb hτc (unifApprox_RW hX hZ hconv .H)
  -- eventually `J_m^H` is the hitting time
  have hev : ∀ᶠ m : ℕ in atTop, JH (C.Xs (m ^ 2) ω) m = hitT (aRW (C.Xs (m ^ 2) ω) .H m) ∧
      1 ≤ JH (C.Xs (m ^ 2) ω) m := by
    filter_upwards [hex, eventually_ge_atTop 1] with m hm hm1
    exact JH_eq_hitT (hX _) hm1 hm
  have hJ' : Tendsto (fun m : ℕ => (JH (C.Xs (m ^ 2) ω) m : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 τ) :=
    hJ.congr' (by filter_upwards [hev] with m hm; rw [hm.1])
  have hL := val_at_hitT hv (unifApprox_RW hX hZ hconv .C) hJ'
  have hL' : Tendsto (fun m : ℕ => (LH (C.Xs (m ^ 2) ω) m : ℝ) / m) atTop
      (𝓝 (-crd .C (ZB C.B p ω (-τ)))) := by
    refine hL.congr' ?_
    filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
    rw [LH_eq_RW (hX _) hm1 (exists_NH_of_JH hm.2)]
    rfl
  unfold JLlimit JLpair
  rw [htau]
  exact hJ'.prodMk_nhds hL'

/-- **Lemma `prop-J^H-law`, eq. `(eqn-J^H-law)`.** `(m^{−2} J_m^H, m^{−1} L_m^H)` converges in law
to `(τ, −V(−τ))`: for every bounded continuous `f`,
`E f(m^{−2} J_m^H, m^{−1} L_m^H) → E f(τ, −V(−τ))`, where the right side is computed on any coupling.
(The sign: see the module docstring.) -/
theorem JH_law (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p)
    (f : ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ => ∫ X, f (JLpair m X) ∂(mu p)) atTop
      (𝓝 (∫ ω, f (JLlimit C.B p ω) ∂C.P)) := by
  have hrw : ∀ m : ℕ, ∫ X, f (JLpair m X) ∂(mu p) = ∫ ω, f (JLpair m (C.Xs (m ^ 2) ω)) ∂C.P := by
    intro m
    rw [← C.hlaw (m ^ 2)]
    exact integral_map (f := fun X => f (JLpair m X)) (C.hXm _).aemeasurable
      (f.continuous.measurable.comp (measurable_JLpair m)).aestronglyMeasurable
  simp_rw [hrw]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun m => ?_)
    (integrable_const _) (fun m => ae_of_all _ fun ω => f.norm_coe_le_norm _) ?_
  · exact (f.continuous.measurable.comp ((measurable_JLpair m).comp (C.hXm _))).aestronglyMeasurable
  · filter_upwards [JH_law_ae hLC C] with ω hω
    exact (f.continuous.tendsto _).comp hω

end FK2
end GMS
