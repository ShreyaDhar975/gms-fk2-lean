import FV.BrownianDip4
import FV.BrownianNonReturn

/-!
# FV §2.4, step (A) of Lemma `lem:cl-level-avoidance`: `fva2_FirstPassageDip`

For the correlated Brownian motion `Z = (U, V)` of `IsCorrBM` (`0 < p < 1/2`, `α = 1 − 2p`),
`U = (B₁ + B₀(α·))/2 = σ β_U` and `V − ρU = s_W β_W` with `ρ = p/(1−p)`, where `β_U`, `β_W` are
*independent* standard Brownian motions (zero cross-covariance of jointly Gaussian processes).
Hence `V(T − h) − V(T) = ρσ (β_U(T − h) − β_U(T)) + s_W (β_W(T − h) − β_W(T))`, and
`fva2d_core` (Williams' reversal for `β_U`, a left dip of `β_W` at the fixed time `T`) gives the
dip of `V` at the left of the first passage time `T`.

Main results:
* `fva2d_firstPassageDip : Imported.WilliamsReversal → fva2_FirstPassageDip`;
* `fva2d_levelAvoid`, `fva2d_cone_strict`: Lemma 7 and Corollary 8 (one-sided), now conditional
  only on the classical premise `FV.Imported.WilliamsReversal`;
* `fva2d_levelAvoid_nonReturn`: Lemmas 7 and 9 together.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

section decomp

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Linear combination `a₁ B₁(t) + a₀ B₀(α t)`. -/
def fva2d_L (B : Fin 4 → ℝ≥0 → Ω → ℝ) (α a1 a0 : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => a1 * B 1 t ω + a0 * B 0 (α * (t : ℝ)).toNNReal ω

lemma fva2d_cov_lin {X1 X0 Y1 Y0 : Ω → ℝ} (h1 : MemLp X1 2 P) (h0 : MemLp X0 2 P)
    (g1 : MemLp Y1 2 P) (g0 : MemLp Y0 2 P) (a1 a0 b1 b0 : ℝ) :
    cov[fun ω => a1 * X1 ω + a0 * X0 ω, fun ω => b1 * Y1 ω + b0 * Y0 ω; P] =
      a1 * b1 * cov[X1, Y1; P] + a1 * b0 * cov[X1, Y0; P] + a0 * b1 * cov[X0, Y1; P] +
        a0 * b0 * cov[X0, Y0; P] := by
  have e1 : (fun ω => a1 * X1 ω + a0 * X0 ω) = (fun ω => a1 * X1 ω) + (fun ω => a0 * X0 ω) := rfl
  have e2 : (fun ω => b1 * Y1 ω + b0 * Y0 ω) = (fun ω => b1 * Y1 ω) + (fun ω => b0 * Y0 ω) := rfl
  rw [e1, e2, covariance_add_left (h1.const_mul a1) (h0.const_mul a0)
      ((g1.const_mul b1).add (g0.const_mul b0)),
    covariance_add_right (h1.const_mul a1) (g1.const_mul b1) (g0.const_mul b0),
    covariance_add_right (h0.const_mul a0) (g1.const_mul b1) (g0.const_mul b0)]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  ring

variable {B : Fin 4 → ℝ≥0 → Ω → ℝ} {α : ℝ}

omit [IsProbabilityMeasure P] in

lemma fva2d_L_gauss (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (a1 a0 b1 b0 : ℝ) :
    IsGaussianProcess (Sum.elim (fva2d_L B α a1 a0) (fva2d_L B α b1 b0)) P := by
  classical
  have hG := fva2d_jointGauss (fun i => (hB i).isGaussianProcess) hind
  refine hG.of_isGaussianProcess fun i => ?_
  rcases i with t | t
  · exact ⟨{(1, t), (0, (α * (t : ℝ)).toNNReal)},
      { toFun x := a1 * x ⟨(1, t), by simp⟩ + a0 * x ⟨(0, (α * (t : ℝ)).toNNReal), by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun ω => by simp [fva2d_L]⟩
  · exact ⟨{(1, t), (0, (α * (t : ℝ)).toNNReal)},
      { toFun x := b1 * x ⟨(1, t), by simp⟩ + b0 * x ⟨(0, (α * (t : ℝ)).toNNReal), by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun ω => by simp [fva2d_L]⟩

lemma fva2d_L_cov (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (hα : 0 ≤ α) (a1 a0 b1 b0 : ℝ) (s t : ℝ≥0) :
    cov[fva2d_L B α a1 a0 s, fva2d_L B α b1 b0 t; P] =
      (a1 * b1 + a0 * b0 * α) * min (s : ℝ) t := by
  have hm : ∀ i u, MemLp (B i u) 2 P := fun i u =>
    ((hB i).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hx : ∀ u v, cov[B 1 u, B 0 v; P] = 0 := fun u v =>
    ((hind.indepFun (show (1 : Fin 4) ≠ 0 by decide)).comp (φ := fun g : ℝ≥0 → ℝ => g u)
      (ψ := fun g : ℝ≥0 → ℝ => g v) (measurable_pi_apply _) (measurable_pi_apply _)).covariance_eq_zero
      (hm 1 u) (hm 0 v)
  have hx' : ∀ u v, cov[B 0 u, B 1 v; P] = 0 := fun u v => by rw [covariance_comm]; exact hx v u
  show cov[fun ω => a1 * B 1 s ω + a0 * B 0 (α * (s : ℝ)).toNNReal ω,
    fun ω => b1 * B 1 t ω + b0 * B 0 (α * (t : ℝ)).toNNReal ω; P] = _
  rw [fva2d_cov_lin (hm 1 _) (hm 0 _) (hm 1 _) (hm 0 _), hx, hx', (hB 1).covariance_eval,
    (hB 0).covariance_eval]
  have : (((min (α * (s : ℝ)).toNNReal (α * (t : ℝ)).toNNReal : ℝ≥0)) : ℝ) = α * min (s : ℝ) t := by
    rw [NNReal.coe_min]
    simp only [Real.coe_toNNReal']
    rw [max_eq_left (mul_nonneg hα (NNReal.coe_nonneg s)),
      max_eq_left (mul_nonneg hα (NNReal.coe_nonneg t))]
    exact (mul_min_of_nonneg _ _ hα).symm
  simp only [NNReal.coe_min] at this ⊢
  rw [this]
  ring

omit [IsProbabilityMeasure P] in
lemma fva2d_L_mean (hB : ∀ i, IsBrownianReal (B i) P) (a1 a0 : ℝ) (t : ℝ≥0) :
    P[fva2d_L B α a1 a0 t] = 0 := by
  show ∫ ω, (a1 * B 1 t ω + a0 * B 0 (α * (t : ℝ)).toNNReal ω) ∂P = 0
  rw [integral_add (((hB 1).integrable_eval _).const_mul a1) (((hB 0).integrable_eval _).const_mul a0),
    integral_const_mul, integral_const_mul, (hB 1).integral_eval, (hB 0).integral_eval]
  ring

lemma fva2d_L_brownian (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (hα : 0 ≤ α) {a1 a0 : ℝ}
    (h1 : a1 * a1 + a0 * a0 * α = 1) : IsBrownianReal (fva2d_L B α a1 a0) P where
  toIsPreBrownianReal := by
    refine IsGaussianProcess.isPreBrownianReal_of_covariance
      ((fva2d_L_gauss hB hind a1 a0 a1 a0).comp_right Sum.inl) (fun t => fva2d_L_mean hB a1 a0 t)
      fun s t hst => ?_
    show cov[fva2d_L B α a1 a0 s, fva2d_L B α a1 a0 t; P] = s
    rw [fva2d_L_cov hB hind hα, h1, one_mul, min_eq_left (by exact_mod_cast hst)]
  cont := by
    filter_upwards [(hB 0).cont, (hB 1).cont] with ω h0 h1
    have : Continuous fun t : ℝ≥0 => (α * (t : ℝ)).toNNReal :=
      continuous_real_toNNReal.comp (continuous_const.mul NNReal.continuous_coe)
    exact (continuous_const.mul h1).add (continuous_const.mul (h0.comp this))

lemma fva2d_L_indep (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (hα : 0 ≤ α) {a1 a0 b1 b0 : ℝ}
    (h0 : a1 * b1 + a0 * b0 * α = 0) :
    IndepFun (fun ω t => fva2d_L B α a1 a0 t ω) (fun ω t => fva2d_L B α b1 b0 t ω) P := by
  have hm : ∀ a1 a0 t, AEMeasurable (fva2d_L B α a1 a0 t) P := fun a1 a0 t =>
    (((hB 1).aemeasurable _).const_mul _).add (((hB 0).aemeasurable _).const_mul _)
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (fva2d_L_gauss hB hind a1 a0 b1 b0)
    (hm a1 a0) (hm b1 b0) fun s t => ?_
  rw [fva2d_L_cov hB hind hα, h0, zero_mul]

end decomp

/-! ## Deterministic rescaling -/

lemma fva2d_minVal_scale {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hfg : ∀ t, f t = c * g t)
    {a b L : ℝ} (h : fva_IsMinVal f a b L) : fva_IsMinVal g a b (L / c) := by
  obtain ⟨⟨y, hy, hfy⟩, h2⟩ := h
  refine ⟨⟨y, hy, ?_⟩, fun z hz => ?_⟩
  · rw [← hfy, hfg]; field_simp
  · rw [div_le_iff₀ hc]; have := h2 z hz; rw [hfg] at this; linarith

lemma fva2d_firstHit_scale {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hfg : ∀ t, f t = c * g t)
    {q L T : ℝ} (h : fva_FirstHit f q L T) : fva_FirstHit g q (L / c) T := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun r hr1 hr2 hr => h3 r hr1 hr2 ?_⟩
  · rw [← h2, hfg]; field_simp
  · rw [hfg, hr]; field_simp

lemma fva2d_alpha_toNNReal {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    (α * ((t.toNNReal : ℝ≥0) : ℝ)).toNNReal = (α * t).toNNReal := by
  rcases le_total t 0 with h | h
  · rw [Real.toNNReal_of_nonpos h, NNReal.coe_zero, mul_zero, Real.toNNReal_zero,
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hα h)]
  · rw [Real.coe_toNNReal _ h]

/-! ## The main theorem -/

/-- **Step (A) of Lemma `lem:cl-level-avoidance`** (the hypothesis `fva2_FirstPassageDip` of
`FV/BrownianAS.lean`), from Williams' time reversal. -/
theorem fva2d_firstPassageDip (hWil : Imported.WilliamsReversal) : fva2_FirstPassageDip := by
  intro p hp0 hp1 Ω _ P _ Z hZ
  obtain ⟨_, B, hB, hind, hrep⟩ := hZ
  set α := Sheffield.alpha (p : ℝ) with hαdef
  have hα : α = 1 - 2 * p := by
    rw [hαdef, Sheffield.alpha, max_eq_left (by linarith)]
  have hα0 : 0 < α := by rw [hα]; linarith
  have hp1' : (p : ℝ) < 1 := by linarith
  set ρ : ℝ := p / (1 - p)
  have hρ0 : 0 < ρ := div_pos hp0 (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set kU : ℝ := 1 / √(1 + α)
  have hsq : 0 < √(1 + α) := Real.sqrt_pos.2 (by linarith)
  have hsq2 : √(1 + α) ^ 2 = 1 + α := Real.sq_sqrt (by linarith)
  set σ : ℝ := √(1 + α) / 2
  have hσ : 0 < σ := by positivity
  set c1 : ℝ := (1 - ρ) / 2
  set c2 : ℝ := (1 + ρ) / 2
  set sW : ℝ := √(c1 ^ 2 + c2 ^ 2 * α)
  have hc1 : 0 < c1 := by simp only [c1]; linarith
  have hsW : 0 < sW := Real.sqrt_pos.2 (by positivity)
  have hsW2 : sW ^ 2 = c1 ^ 2 + c2 ^ 2 * α := Real.sq_sqrt (by positivity)
  have hcα : c1 = c2 * α := by
    simp only [c1, c2, ρ]; rw [hα]; field_simp; ring
  let βU := fva2d_L B α kU kU
  let βW := fva2d_L B α (c1 / sW) (-c2 / sW)
  have hU : IsBrownianReal βU P := fva2d_L_brownian hB hind hα0.le (by
    simp only [kU]; field_simp; exact hsq2.symm)
  have hW : IsBrownianReal βW P := fva2d_L_brownian hB hind hα0.le (by
    field_simp; rw [hsW2])
  have hUW : IndepFun (fun ω t => βU t ω) (fun ω t => βW t ω) P :=
    fva2d_L_indep hB hind hα0.le (by rw [hcα]; field_simp; ring)
  set κ : ℝ := ρ * σ / sW
  have hκ : 0 < κ := by positivity
  have hX : ∀ i : Fin 3, IsBrownianReal (B i.succ) P := fun i => hB _
  have hXi : iIndepFun (fun (i : Fin 3) ω t => B i.succ t ω) P :=
    hind.precomp (Fin.succ_injective _)
  filter_upwards [fva2d_core hWil hU hW hUW hκ hX hXi, hrep] with ω hcore hrep
    b0 b1 q hb0 hb01 hb1q L T hmin hLq hFH ε hε
  -- the coordinates in terms of `β_U`, `β_W`
  have hZ1 : ∀ t, (Z ω t).1 = σ * βU t.toNNReal ω := fun t => by
    rw [hrep t]
    simp only [Lmap, βU, fva2d_L, fva2d_alpha_toNNReal hα0.le, σ, kU]
    field_simp
  have hZ2 : ∀ t, (Z ω t).2 = sW * (κ * βU t.toNNReal ω + βW t.toNNReal ω) := fun t => by
    rw [hrep t]
    simp only [Lmap, βU, βW, fva2d_L, fva2d_alpha_toNNReal hα0.le, σ, kU, κ, c1, c2]
    field_simp
    ring
  have hmin' := fva2d_minVal_scale hσ hZ1 hmin
  have hFH' := fva2d_firstHit_scale hσ hZ1 hFH
  have hLq' : L / σ < βU (q : ℝ).toNNReal ω := by
    rw [div_lt_iff₀ hσ, mul_comm, ← hZ1]; exact hLq
  obtain ⟨s, hs, hlt⟩ := hcore b0 b1 q hb0 hb01 hb1q (L / σ) T hmin' hLq' hFH' ε hε
  refine ⟨s, hs, ?_⟩
  rw [hZ2, hZ2]
  exact mul_lt_mul_of_pos_left hlt hsW

/-- **Lemma `lem:cl-level-avoidance`** (one-sided correlated Brownian motion), conditional only on
the classical premise `Imported.WilliamsReversal`. -/
theorem fva2d_levelAvoid (hWil : Imported.WilliamsReversal) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ b, fva_LevelAvoidOn (Z ω) 0 b :=
  fva2_levelAvoid (fva2d_firstPassageDip hWil) hp0 hp1 hZ

/-- **Corollary `cor:bi-cone-strict`** (one-sided correlated Brownian motion), conditional only on
the classical premise `Imported.WilliamsReversal`. -/
theorem fva2d_cone_strict (hWil : Imported.WilliamsReversal) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 < s → s < t → (∀ r ∈ Icc s t, InCone (Z ω) t r) →
      ∀ u ∈ Ioo s t, (Z ω t).1 < (Z ω u).1 ∧ (Z ω t).2 < (Z ω u).2 :=
  fva2_cone_strict (fva2d_firstPassageDip hWil) hp0 hp1 hZ

/-- **Lemmas 7 and 9 together** (the path inputs of `fva_coneRegCone_of` on windows `(0,b)`). -/
theorem fva2d_levelAvoid_nonReturn (hWil : Imported.WilliamsReversal)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ b, fva_LevelAvoidOn (Z ω) 0 b ∧ fva_NonReturnOn (Z ω) 0 b := by
  filter_upwards [fva2d_levelAvoid hWil hp0 hp1 hZ, fva9_nonReturn hWK hRS P p hp0 hp1 Z hZ]
    with ω h1 h2 b
  exact ⟨h1 b, h2 b⟩

end FV

