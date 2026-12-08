import FV.NearFullH
import FV.NearFullCones

/-!
# FV Lemma 11 (`lem:blc-h-transform`): the process `Y` and the classical premises

* `fvn_Psi p P' Z u y S`: the law of the `𝔥`-transform started at `y ∈ D`, observed on a window
  of length `u`, written through a correlated Brownian motion `Z` (`IsCorrBM`) by the defining
  change of measure: `Ψ_u(y, S) = E[1_S(y + Z|[0,u]) 1{y + Z ∈ D on [0,u]} 𝔥(y + Z(u))] / 𝔥(y)`.
* `fvn_IsHProc`: explicit characterization of "`Y` is the process of Lemma 11": continuous
  paths, `Y = 0` on `(-∞,0]`, `Y ∈ D` on `(0,∞)`; Markov property at every time `t > 0`
  (conditional law of the window after `t` given `σ(Y(s) : s ≤ t)` is `Ψ(Y(t), ·)`); transition
  density `q↑` (polar coordinates); entrance density `k_t` (`eq:blc-h-entrance`).
* Premises `Imported.WedgeKernelPolar` (killed heat kernel of the whitened wedge, equality
  form, polar coordinates) and `Imported.DoobHTransform` (existence of the Doob transform with
  these properties).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- The window of `w` of length `u` after time `t`: `v ↦ w(t + max 0 (min v u))`. -/
def fvn_win (t u : ℝ) (w : PathL) : PathL := w.comp ⟨fun v => t + max 0 (min v u), by fun_prop⟩

lemma fvn_win_apply (t u : ℝ) (w : PathL) (v : ℝ) : fvn_win t u w v = w (t + max 0 (min v u)) :=
  rfl

lemma fvn_continuous_win (t u : ℝ) : Continuous (fvn_win t u) := ContinuousMap.continuous_precomp _

/-- The path `y + w`. -/
def fvn_from (y : ℝ × ℝ) (w : PathL) : PathL := ContinuousMap.const ℝ y + w

lemma fvn_continuous_from : Continuous fun z : (ℝ × ℝ) × PathL => fvn_from z.1 z.2 :=
  (ContinuousMap.continuous_const'.comp continuous_fst).add continuous_snd

/-- `y + w(s) ∈ D` for all `s ∈ [0,u]`. -/
def fvn_StaySet (u : ℝ) : Set ((ℝ × ℝ) × PathL) :=
  {z | ∀ s ∈ Icc 0 u, 0 < z.1.1 + (z.2 s).1 ∧ 0 < z.1.2 + (z.2 s).2}

lemma fvn_measurableSet_StaySet (u : ℝ) : MeasurableSet (fvn_StaySet u) := by
  set K : ℕ → Set ((ℝ × ℝ) × PathL) := fun k =>
    ⋂ s ∈ Icc 0 u, ({z | 1 / ((k : ℝ) + 1) ≤ z.1.1 + (z.2 s).1} ∩
      {z | 1 / ((k : ℝ) + 1) ≤ z.1.2 + (z.2 s).2})
  have hK : ∀ k, IsClosed (K k) := by
    intro k
    refine isClosed_biInter fun s _ => IsClosed.inter (isClosed_le continuous_const ?_)
      (isClosed_le continuous_const ?_)
    · exact (continuous_fst.comp continuous_fst).add
        (continuous_fst.comp (ContinuousEval.continuous_eval.comp (continuous_snd.prodMk continuous_const)))
    · exact (continuous_snd.comp continuous_fst).add
        (continuous_snd.comp (ContinuousEval.continuous_eval.comp (continuous_snd.prodMk continuous_const)))
  have : fvn_StaySet u = ⋃ k, K k := by
    ext z
    simp only [fvn_StaySet, mem_ofPred_eq, mem_iUnion, K, mem_iInter, mem_inter_iff]
    constructor
    · intro h
      have hc : Continuous fun s => z.1 + z.2 s := continuous_const.add z.2.continuous
      obtain ⟨m, hm, hmz⟩ := fvn_min_pos hc (c := 0) (d := u) (fun s hs => h s hs)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hm
      exact ⟨k, fun s hs => ⟨by linarith [(hmz s hs).1, show (z.1 + z.2 s).1 = z.1.1 + (z.2 s).1 from rfl],
        by linarith [(hmz s hs).2, show (z.1 + z.2 s).2 = z.1.2 + (z.2 s).2 from rfl]⟩⟩
    · rintro ⟨k, hk⟩ s hs
      have : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨by linarith [(hk s hs).1], by linarith [(hk s hs).2]⟩
  rw [this]
  exact MeasurableSet.iUnion fun k => (hK k).measurableSet

lemma fvn_measurable_h (p : ℝ) : Measurable (fvn_h p) := by
  have hT : Continuous (fva9_T p) := by unfold fva9_T; fun_prop
  have hrad : Continuous fva9_rad := by unfold fva9_rad; fun_prop
  have hang : Measurable fva9_ang := by
    unfold fva9_ang
    exact Real.continuous_arccos.measurable.comp (measurable_fst.div hrad.measurable)
  unfold fvn_h fvn_pol fva_hpol
  exact ((hrad.measurable.comp hT.measurable).pow_const _).mul
    (Real.measurable_sin.comp (measurable_const.mul (hang.comp hT.measurable)))

/-- The window law of the `𝔥`-transform started at `y`, through a correlated Brownian motion. -/
def fvn_Psi (p : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (Z : Ω' → PathL)
    (u : ℝ) (y : ℝ × ℝ) (S : Set PathL) : ℝ≥0∞ :=
  (∫⁻ ω', S.indicator 1 (fvn_win 0 u (fvn_from y (Z ω'))) *
      (fvn_StaySet u).indicator 1 (y, Z ω') * ENNReal.ofReal (fvn_h p (y + Z ω' u)) ∂P') /
    ENNReal.ofReal (fvn_h p y)

lemma fvn_measurable_Psi (p : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [SFinite P'] {Z : Ω' → PathL} (hZ : Measurable Z) (u : ℝ) {S : Set PathL}
    (hS : MeasurableSet S) : Measurable fun y => fvn_Psi p P' Z u y S := by
  unfold fvn_Psi
  refine Measurable.div ?_ (ENNReal.measurable_ofReal.comp (fvn_measurable_h p))
  refine Measurable.lintegral_prod_right' (f := fun z : (ℝ × ℝ) × Ω' =>
    S.indicator 1 (fvn_win 0 u (fvn_from z.1 (Z z.2))) * (fvn_StaySet u).indicator 1 (z.1, Z z.2) *
      ENNReal.ofReal (fvn_h p (z.1 + Z z.2 u))) ?_
  have hm : Measurable fun z : (ℝ × ℝ) × Ω' => (z.1, Z z.2) := measurable_fst.prodMk (hZ.comp measurable_snd)
  refine ((Measurable.indicator measurable_const hS).comp
    (((fvn_continuous_win 0 u).comp fvn_continuous_from).measurable.comp hm)).mul
    ((Measurable.indicator measurable_const (fvn_measurableSet_StaySet u)).comp hm) |>.mul ?_
  refine ENNReal.measurable_ofReal.comp ((fvn_measurable_h p).comp ?_)
  exact measurable_fst.add ((ContinuousMap.measurable_eval u).comp (hZ.comp measurable_snd))

namespace Imported

/-- **Killed heat kernel of the correlated Brownian motion in the quadrant, in whitened polar
coordinates** (classical; Carslaw–Jaeger, *Conduction of Heat in Solids*, 2nd ed., §14.10;
Bañuelos–Smits, *Brownian motion in cones*, PTRF 108 (1997), eq. (2.6)). `T Z` is a standard
planar Brownian motion (`T = fva9_T p`), `T` maps `D = (0,∞)²` onto the wedge `W` of angle
`ω = fva9_om p`, and the Dirichlet heat kernel of `W` (generator `Δ/2`, density with respect to
`r dr dθ`) is the series `fva_qpol ω`. Hence for `x ∈ D`, `u > 0` and measurable `f ≥ 0`:
`E[1{x + Z(s) ∈ D, s ≤ u} f(x + Z(u))] = ∫_W q_u(pol x, q) f(T⁻¹ q) dq`
(`pol x` the polar coordinates of `T x`, `T⁻¹ q = fvn_cart p q`). This is the equality form
of `Imported.WedgeKernelSeries` after the polar change of variables. -/
def WedgeKernelPolar : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (p : unitInterval) (Z : Ω' → PathL),
    0 < (p : ℝ) → (p : ℝ) < 1 / 2 → IsCorrBM P' p Z →
    ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → ∀ u : ℝ, 0 < u → ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω', (fvn_StaySet u).indicator 1 (x, Z ω') * f (x + Z ω' u) ∂P' =
        ∫⁻ q, ENNReal.ofReal (fva_qpol (fva9_om p) u (fvn_pol p x).1 (fvn_pol p x).2 q.1 q.2 * q.1) *
          f (fvn_cart p q) ∂(fva2e_polar (fva9_om p))

end Imported

/-- **The process conditioned to stay in the quadrant** (characterization). `Z` is a correlated
Brownian motion on `(Ω', P')` used to describe the conditional window laws. -/
structure fvn_IsHProc (p : ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (Z : Ω' → PathL) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → PathL) : Prop where
  meas : Measurable Y
  path : ∀ᵐ ω ∂P, (∀ t ≤ 0, Y ω t = 0) ∧ ∀ t > 0, 0 < (Y ω t).1 ∧ 0 < (Y ω t).2
  /-- Markov property at time `t` (path level), with the `𝔥`-transform window laws. -/
  markov : ∀ t > 0, ∀ u > 0, ∀ B, MeasurableSet[fvn_germSigma Y t] B →
    ∀ S : Set PathL, MeasurableSet S →
      P (B ∩ (fun ω => fvn_win t u (Y ω)) ⁻¹' S) = ∫⁻ ω in B, fvn_Psi p P' Z u (Y ω t) S ∂P
  /-- Transition density `q↑` from time `ε` to time `t`. -/
  trans : ∀ ε t : ℝ, 0 < ε → ε < t → ∀ B, MeasurableSet[fvn_germSigma Y ε] B →
    ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω in B, f (Y ω t) ∂P = ∫⁻ ω in B, ∫⁻ q, ENNReal.ofReal
        (fvn_qupP (fva9_om p) (t - ε) (fvn_pol p (Y ω ε)) q * q.1) * f (fvn_cart p q)
          ∂(fva2e_polar (fva9_om p)) ∂P
  /-- Entrance law `eq:blc-h-entrance`. -/
  entr : ∀ t > 0, ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ ω, f (Y ω t) ∂P = ∫⁻ q, ENNReal.ofReal (fvn_k (fva9_om p) t q * q.1) * f (fvn_cart p q)
      ∂(fva2e_polar (fva9_om p))

namespace Imported

/-- **Existence of the Doob `𝔥`-transform from the vertex** (classical: Doob, *Classical
Potential Theory and Its Probabilistic Counterpart*, Ch. 2.VI and 2.X; for cones: Garbit,
*Brownian motion conditioned to stay in a cone*, J. Math. Kyoto Univ. 49 (2009); Denisov–Wachtel,
*Random walks in cones*, Ann. Probab. 43 (2015), §1; Bañuelos–Smits 1997). Given any correlated
Brownian motion `Z` (`0 < p < 1/2`), there is a process `Y` with continuous paths, started at
the vertex, which is the `𝔥`-transform of `Z` killed outside `D`: its window laws after time
`t` given the past are `Ψ(Y(t), ·)`, its transition density is `q↑ = q 𝔥(y)/𝔥(x)` and its
entrance density is `k_t = g_t 𝔥` (`eq:blc-h-entrance`). (`𝔥` is harmonic for the killed
kernel, `fvn_harmonic`, so these are probability laws.) -/
def DoobHTransform : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (Z : Ω' → PathL),
      IsProbabilityMeasure P' → IsCorrBM P' p Z →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
          ∃ Y : Ω → PathL, fvn_IsHProc p P' Z P Y

end Imported

/-- `Ψ_u(y, ·) ≤ 1`: by harmonicity, the total mass is `1`. -/
theorem fvn_Psi_le_one (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z) {u : ℝ} (hu : 0 < u)
    {y : ℝ × ℝ} (hy1 : 0 < y.1) (hy2 : 0 < y.2) (S : Set PathL) :
    fvn_Psi p P' Z u y S ≤ 1 := by
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  have hhy := fvn_h_pos hp0 hp1 hy1 hy2
  unfold fvn_Psi
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  calc ∫⁻ ω', S.indicator 1 (fvn_win 0 u (fvn_from y (Z ω'))) *
        (fvn_StaySet u).indicator 1 (y, Z ω') * ENNReal.ofReal (fvn_h (p : ℝ) (y + Z ω' u)) ∂P'
      ≤ ∫⁻ ω', (fvn_StaySet u).indicator 1 (y, Z ω') * ENNReal.ofReal (fvn_h (p : ℝ) (y + Z ω' u)) ∂P' := by
        refine lintegral_mono fun ω' => ?_
        have : S.indicator (1 : PathL → ℝ≥0∞) (fvn_win 0 u (fvn_from y (Z ω'))) ≤ 1 :=
          indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
        calc _ = S.indicator (1 : PathL → ℝ≥0∞) (fvn_win 0 u (fvn_from y (Z ω'))) *
              ((fvn_StaySet u).indicator 1 (y, Z ω') * ENNReal.ofReal (fvn_h (p : ℝ) (y + Z ω' u))) := by
              ring
          _ ≤ 1 * ((fvn_StaySet u).indicator 1 (y, Z ω') * ENNReal.ofReal (fvn_h (p : ℝ) (y + Z ω' u))) :=
              by gcongr
          _ = _ := one_mul _
    _ = ∫⁻ q, ENNReal.ofReal (fva_qpol (fva9_om p) u (fvn_pol p y).1 (fvn_pol p y).2 q.1 q.2 * q.1) *
          ENNReal.ofReal (fvn_h p (fvn_cart p q)) ∂(fva2e_polar (fva9_om p)) :=
        hWKP P' p Z hp0 hp1 hZ y hy1 hy2 u hu _ (ENNReal.measurable_ofReal.comp (fvn_measurable_h _))
    _ = ∫⁻ q, ENNReal.ofReal (fva_qpol (fva9_om p) u (fvn_pol p y).1 (fvn_pol p y).2 q.1 q.2 *
          fva_hpol (fva9_om p) q.1 q.2 * q.1) ∂(fva2e_polar (fva9_om p)) := by
        refine lintegral_congr_ae ((fva2e_polar_ae _).mono fun q hq => ?_)
        have hq1 : 0 < q.1 := hq.1
        dsimp only
        rw [fvn_h_cart hp0 hp1 hq1 hq.2, ← ENNReal.ofReal_mul (by
          have := (hCK _ hω1 hω2).1 u hu (fvn_pol p y) q (fvn_pol_mem hp0 hp1 hy1 hy2) hq
          positivity)]
        congr 1; ring
    _ = ENNReal.ofReal (fvn_h p y) :=
        fvn_harmonic hCK _ hω1 hω2 u hu _ (fvn_pol_mem hp0 hp1 hy1 hy2)

end FV
