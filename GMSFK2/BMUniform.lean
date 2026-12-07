import GMSFK2.BMLemmas3
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Gwynne–Sun, FK planar maps II (arXiv 1505.03375), §3.4.1: Lemma `prop-bm-uniform`

Setting as in `BMLemmas3`: `Ẑ = (Û, V̂)` is the correlated Brownian motion conditioned to stay in
the first quadrant for one unit of time. Its law `ρ` on `PathU = C([0,1], ℝ²)` is a hypothesis.
For a level `c`, `τ̂_c = bu_tau c` is the last hit (`lastHit` convention: `τ̂_c = 1` when
`Û(1) ≤ c`, which is the paper's `τ̂ = 0` case). `bu_pre c f = Ẑ(· ∧ τ̂_c)` encodes
`Ẑ|_{[0,τ̂_c]}`, `bu_pt c f = (τ̂_c, Ẑ(τ̂_c))`, and `bu_E c W = {(τ̂_c, V̂(τ̂_c)) ∈ W}`.

## Hypotheses on the objects (not `Imported` premises)
* `hpos`: a.s. `Ẑ(t) ∈ (0,∞)²` for all `t ∈ (0,1]`. This is part of `IsQuadSM`.
* `IsQuadMarkov ρ`: the simple Markov property of `Ẑ` at fixed times `t ∈ (0,1)`. The joint law
  of (pre-`t` path, post-`t` increment path) is (law of pre-`t` path) `⊗ₘ Q(Ẑ(t))` for some Markov
  kernel `Q`. For Shimura's process, `Q(z)` is the conditioned Brownian motion
  `P⁰[· | G^z(1−t)]`. `IsQuadSM` gives the strong Markov property at entrance times, but only
  jointly with `(σ, Ẑ(σ))`, not with the pre-`σ` path, so it cannot be used here.
* `IsBridgeKernel ρ κ`: `κ(t,z) = P_t^z` is the law of `Ẑ|_{[0,t]}` given `Ẑ(t) = z`.
  1. It is a regular conditional law: `law(Ẑ(t), Ẑ(·∧t)) = law(Ẑ(t)) ⊗ₘ κ(t,·)` for
     `t ∈ (0,1]`. This is the paper's definition of `P_t^{u,v}`.
  2. It is weakly continuous on `(0,1] × (0,∞)²`. This is the paper's "depends continuously on
     its parameters".

  `Ẑ^{u,v}` is a path with law `P_1^{u,v} = κ(1,(u,v))`, which is the paper's definition. By
  `bm_tip` this law is `tipLaw ν u v`, but that link is not used.
* The existence of such a `κ` for the quadrant-conditioned law is the single new premise
  **`Imported.QuadBridgeKernel`**: the bridge laws of Shimura's process have a weakly continuous
  version (Shimura 1985, Garbit 2009, paper §1.4.1). Only `bm_uniform_of_quad` uses it.

## The paper's step, proved: the last-exit decomposition (`bu_last_exit`)
For Borel `W ⊆ (a,1) × ℝ` with `a > 0` and Borel `A`:
`P̂((τ̂_c, V̂(τ̂_c)) ∈ W, Ẑ|_{[0,τ̂_c]} ∈ A) = ∫_{(τ̂_c, V̂(τ̂_c)) ∈ W} P_{τ̂_c}^{(c, V̂(τ̂_c))}(A) dP̂`.
That is, the regular conditional law of `Ẑ|_{[0,τ̂_c]}` given `(τ̂_c, V̂(τ̂_c)) = (t,v')` is
`P_t^{c,v'}`, which is the paper's identification. `τ̂_c` is not a stopping time. The proof:
* **Fixed times** (`bu_fixed`). For `t ∈ (0,1)` and an event `S` of `(Ẑ(t), post-t increments)`,
  `E[Φ(Ẑ(·∧t)); S] = E[∫Φ dP_t^{Ẑ(t)}; S]`. This uses Markov (`bu_markov_int`), then the
  disintegration (`bu_disint_int`), then Markov again.
* **Grid** (`bu_grid`). On `{τ̂_c ∈ (k/N, (k+1)/N]}`, the event `{(τ̂_c, V̂(τ̂_c)) ∈ W}` is an event
  of `(Ẑ(k/N), post-k/N increments)` (`bu_B_eq`, via `lastHit_shift`). Applying `bu_fixed` at the
  grid point `bu_gr N τ̂_c` below `τ̂_c` and summing over `k` gives
  `E[F(Ẑ(·∧ gr_N τ̂)); W] = E[∫F dP_{gr_N τ̂}^{Ẑ(gr_N τ̂)}; W]`.
* **Limit** `N → ∞` (`bu_last_exit_lintegral`). This is dominated convergence: `(t,f) ↦ f(·∧t)`
  is continuous, and `(t,z) ↦ ∫F dP_t^z` is continuous at `(τ̂, Ẑ(τ̂)) ∈ (0,1) × (0,∞)²`. Then
  measures are identified by bounded continuous test functions.

## Lemma `prop-bm-uniform` (`bm_uniform`, `bm_uniform_restrict`)
Statement for `C ≥ 1`, `ε > 0`: there is `η ∈ (0,1/2)` such that for all `(u,v) ∈ [1/C,C]²`:
* `d_LP(P_t^{c,v'}, P_1^{u,v}) ≤ ε` for `t ∈ [1−η,1]`, `|c−u| ≤ η`, `|v'−v| ≤ η`.
* For `|c−u| ≤ η` and every Borel window `W ⊆ [1−η,1) × [v−η,v+η]` of positive probability,
  `d_LP(law(Ẑ|_{[0,τ̂_c]} | (τ̂_c, V̂(τ̂_c)) ∈ W), law(Ẑ^{u,v})) ≤ ε`.
* `bm_uniform_restrict`: the same holds for the restrictions to `[0,s]`, for every
  `s ∈ [0, 1−η]`.

Here `d_LP` is Mathlib's Lévy–Prokhorov distance, so these are genuine Prokhorov-distance
statements. The proof has two steps. First, `bu_last_exit` writes the conditional law as a
mixture of the `P_t^{c,v'}` over the window, and Lévy–Prokhorov balls are convex under mixtures.
Second, compactness gives uniform continuity of `P` near `{1} × [1/C,C]²` (`bu_unif_cont`).

**Reading and deviations.**
1. Averaged form (the reading allowed by the task). The paper conditions on the null event
   `{(τ̂, V̂(τ̂)) = (t,v')}`. Here the regular conditional law is identified as a disintegration
   (`bu_last_exit`), and the distance estimate is stated for conditioning on positive-probability
   windows `W`. This is exactly what the proof of `thm-local-conv` uses: "by averaging the
   estimate of Lemma `prop-bm-uniform` over pairs in a small neighbourhood … the conditional law
   of `Ẑ|_{[0,1−A²δ²]}` given `P_{u_δ}^{t,v'}(ζ)` is within `ε` of the law of
   `Ẑ^{u,v}|_{[0,1−A²δ²]}`". Take `c = u_δ = (1−δ)u`,
   `W = [t−ζ, t+ζ] × [v'−ζ, v'+ζ] ∩ ([0,1) × ℝ)` and `s = 1−A²δ²`. The hypotheses then hold once
   `δu, A²δ² + δ, 2Aδ + δ ≤ η`, which is true for small `δ` with `A` fixed. The paper's `δ`
   ties the level shift, the time window and the space window together. Here they are
   decoupled through one `η`, which covers both the lemma's `δ` and the theorem's `Aδ`.
2. Item 2 of the lemma (`Ẑ^{u,v}` conditioned on its own last exit) is not formalized. It is
   not used in the proof of `thm-local-conv`, which only compares items 1 and 3, and it is not
   used anywhere else in the paper.
3. Restriction to `[0,s]` needs `s ≤` the left end of the time window (`s ≤ 1−η`), so that
   `s ≤ τ̂`. The paper's `s = 1−A²δ²` with `t ≥ 1−A²δ²` and `ζ > 0` may have `t−ζ < s`. Downstream
   should take `s` slightly smaller, or enlarge `η` to cover `A²δ² + ζ`. Afterwards it uses
   `eqn-sup-choice-bm` to pass to `[0,1]`.
4. The window is half-open at `1` (`τ̂ < 1`), matching the convention `τ̂ = 1` for the paper's
   `τ̂ = 0`.

No `sorry`, no `axiom`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

open BML

/-! ## Path operations -/

lemma bu_continuous_stopAt : Continuous fun q : ℝ × PathU => stopAt q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun x : (ℝ × PathU) × Set.Icc (0 : ℝ) 1 => at01 (min (x.2 : ℝ) x.1.1) :=
    continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).min
      (continuous_fst.comp continuous_fst))
  exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk h1)

lemma bu_measurable_stopAt (t : ℝ) : Measurable (stopAt t) :=
  (bu_continuous_stopAt.comp (continuous_const.prodMk continuous_id)).measurable

lemma bu_stopAt_one {t : ℝ} (_h0 : 0 ≤ t) (h1 : t ≤ 1) (f : PathU) :
    stopAt t f (at01 1) = f (at01 t) := by
  show f (at01 (min ((at01 1 : Set.Icc (0 : ℝ) 1) : ℝ) t)) = f (at01 t)
  rw [at01_val zero_le_one le_rfl, min_eq_right h1]

lemma bu_measurable_eval1 : Measurable fun g : PathU => g (at01 1) :=
  (continuous_eval_const _).measurable

lemma bu_measurable_post (t : ℝ) : Measurable fun f : PathU => shiftR t (ext01 f) :=
  ((continuous_shiftR.comp (continuous_const.prodMk continuous_id)).comp
    continuous_ext01).measurable

/-! ## The quadrant-conditioned process: Markov property and bridge kernel -/

/-- **Simple Markov property of `Ẑ` at fixed times** (an additional characterizing property of
the quadrant-conditioned law, next to `IsQuadSM`): for each `t ∈ (0,1)`, the conditional law of
the post-`t` increment path `Ẑ(t + ·) − Ẑ(t)` given `Ẑ|_{[0,t]}` depends only on `Ẑ(t)`. Stated
as: the joint law of `(Ẑ(· ∧ t), Ẑ(t + ·) − Ẑ(t))` is the law of `Ẑ(· ∧ t)` composed with a
Markov kernel `Q` evaluated at `Ẑ(t) = Ẑ(· ∧ t)(1)`. For Shimura's process `Q(z)` is the law of
`Z|_{[0,1−t]}` conditioned on `G^z(1−t)` (`[GMS 1502.00546, Lemma 3.1]`, `[Shimura 1985, §3]`);
only the existence of some kernel is used. -/
def IsQuadMarkov (ρ : Measure PathU) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∃ Q : Kernel (ℝ × ℝ) PathL, IsMarkovKernel Q ∧
    ρ.map (fun f => (stopAt t f, shiftR t (ext01 f))) =
      ρ.map (stopAt t) ⊗ₘ Q.comap (fun g : PathU => g (at01 1)) bu_measurable_eval1

/-- A Markov kernel evaluated as a probability measure. -/
def bu_PM {α : Type*} [MeasurableSpace α] (κ : Kernel α PathU) [IsMarkovKernel κ] (q : α) :
    ProbabilityMeasure PathU :=
  ⟨κ q, inferInstance⟩

/-- **The bridge laws `P_t^z`** (paper, before Lemma `prop-bm-uniform`): `κ (t, z)` is the law of
`Ẑ(· ∧ t)` (i.e. of `Ẑ|_{[0,t]}`) given `Ẑ(t) = z`.
1. *Regular conditional law*: for each `t ∈ (0,1]`, the joint law of `(Ẑ(t), Ẑ(· ∧ t))` is the
   law of `Ẑ(t)` composed with `κ(t, ·)` (this is the paper's definition of `P_t^{u,v}`).
2. *Weak continuity* (paper: "from the description of the law `P_t^{u,v}` in Section
   `sec-bm-cond`, this law depends continuously on its parameters"): `(t,z) ↦ κ(t,z)` is
   continuous into `ProbabilityMeasure` (topology of weak convergence) on
   `(0,1] × (0,∞)²`. -/
def IsBridgeKernel (ρ : Measure PathU) (κ : Kernel (ℝ × (ℝ × ℝ)) PathU) [IsMarkovKernel κ] :
    Prop :=
  (∀ t : ℝ, 0 < t → t ≤ 1 →
    ρ.map (fun f => (f (at01 t), stopAt t f)) =
      ρ.map (fun f => f (at01 t)) ⊗ₘ
        κ.comap (fun z => (t, z)) (measurable_const.prodMk measurable_id)) ∧
  ContinuousOn (bu_PM κ) (Ioc 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0))

/-! ## Step 1: fixed times -/

section Fixed

variable {ρ : Measure PathU} [IsProbabilityMeasure ρ]

/-- Markov property, integrated form. -/
lemma bu_markov_int {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {Q : Kernel (ℝ × ℝ) PathL}
    [IsMarkovKernel Q]
    (hQ : ρ.map (fun f => (stopAt t f, shiftR t (ext01 f))) =
      ρ.map (stopAt t) ⊗ₘ Q.comap (fun g : PathU => g (at01 1)) bu_measurable_eval1)
    {Ψ : PathU → ℝ≥0∞} (hΨ : Measurable Ψ) {B : Set ((ℝ × ℝ) × PathL)} (hB : MeasurableSet B) :
    ∫⁻ f in {f | (f (at01 t), shiftR t (ext01 f)) ∈ B}, Ψ (stopAt t f) ∂ρ =
      ∫⁻ f, Ψ (stopAt t f) * Q (f (at01 t)) (Prod.mk (f (at01 t)) ⁻¹' B) ∂ρ := by
  have hpair : Measurable fun f : PathU => (stopAt t f, shiftR t (ext01 f)) :=
    (bu_measurable_stopAt t).prodMk (bu_measurable_post t)
  have hev : Measurable fun f : PathU => (f (at01 t), shiftR t (ext01 f)) :=
    (continuous_eval_const _).measurable.prodMk (bu_measurable_post t)
  set Φ2 : PathU × PathL → ℝ≥0∞ := fun x => Ψ x.1 * B.indicator 1 (x.1 (at01 1), x.2)
  have hΦ2 : Measurable Φ2 :=
    (hΨ.comp measurable_fst).mul ((measurable_one.indicator hB).comp
      ((bu_measurable_eval1.comp measurable_fst).prodMk measurable_snd))
  have hS : MeasurableSet {f : PathU | (f (at01 t), shiftR t (ext01 f)) ∈ B} := hev hB
  have h1 : ∫⁻ f in {f | (f (at01 t), shiftR t (ext01 f)) ∈ B}, Ψ (stopAt t f) ∂ρ =
      ∫⁻ x, Φ2 x ∂(ρ.map (fun f => (stopAt t f, shiftR t (ext01 f)))) := by
    rw [lintegral_map hΦ2 hpair, ← lintegral_indicator hS]
    refine lintegral_congr fun f => ?_
    simp only [Φ2, bu_stopAt_one ht0 ht1]
    by_cases hf : (f (at01 t), shiftR t (ext01 f)) ∈ B
    · rw [indicator_of_mem (show f ∈ {f : PathU | (f (at01 t), shiftR t (ext01 f)) ∈ B} from hf),
        indicator_of_mem hf]
      simp
    · rw [indicator_of_notMem (show f ∉ {f : PathU | (f (at01 t), shiftR t (ext01 f)) ∈ B}
        from hf), indicator_of_notMem hf]
      simp
  have hmk : Measurable fun g : PathU => Q (g (at01 1)) (Prod.mk (g (at01 1)) ⁻¹' B) :=
    (Kernel.measurable_kernel_prodMk_left hB).comp bu_measurable_eval1
  have h2 : ∀ g : PathU, ∫⁻ w, Φ2 (g, w) ∂(Q.comap (fun g : PathU => g (at01 1))
      bu_measurable_eval1 g) = Ψ g * Q (g (at01 1)) (Prod.mk (g (at01 1)) ⁻¹' B) := by
    intro g
    simp only [Φ2, Kernel.comap_apply]
    have hm : Measurable fun w : PathL => B.indicator (1 : (ℝ × ℝ) × PathL → ℝ≥0∞) (g (at01 1), w) :=
      (measurable_one.indicator hB).comp measurable_prodMk_left
    rw [lintegral_const_mul (Ψ g) hm]
    congr 1
    rw [← lintegral_indicator_one (measurable_prodMk_left hB)]
    rfl
  rw [h1, hQ, Measure.lintegral_compProd hΦ2]
  simp_rw [h2]
  rw [lintegral_map (f := fun g => Ψ g * Q (g (at01 1)) (Prod.mk (g (at01 1)) ⁻¹' B))
    (hΨ.mul hmk) (bu_measurable_stopAt t)]
  refine lintegral_congr fun f => ?_
  simp only [bu_stopAt_one ht0 ht1]

/-- Disintegration by the bridge kernel, integrated form. -/
lemma bu_disint_int {t : ℝ} {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : ρ.map (fun f => (f (at01 t), stopAt t f)) =
      ρ.map (fun f => f (at01 t)) ⊗ₘ
        κ.comap (fun z => (t, z)) (measurable_const.prodMk measurable_id))
    {Φ : PathU → ℝ≥0∞} (hΦ : Measurable Φ) {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ f, Φ (stopAt t f) * h (f (at01 t)) ∂ρ =
      ∫⁻ f, (∫⁻ g, Φ g ∂κ (t, f (at01 t))) * h (f (at01 t)) ∂ρ := by
  have hev : Measurable fun f : PathU => f (at01 t) := (continuous_eval_const _).measurable
  have hpair : Measurable fun f : PathU => (f (at01 t), stopAt t f) :=
    hev.prodMk (bu_measurable_stopAt t)
  have hF : Measurable fun y : (ℝ × ℝ) × PathU => Φ y.2 * h y.1 :=
    (hΦ.comp measurable_snd).mul (hh.comp measurable_fst)
  have hG : Measurable fun z : ℝ × ℝ => ∫⁻ g, Φ g ∂κ (t, z) :=
    (hΦ.lintegral_kernel (κ := κ)).comp (measurable_const.prodMk measurable_id)
  have h1 := lintegral_map (μ := ρ) hF hpair
  simp only at h1
  rw [← h1, hκ, Measure.lintegral_compProd hF]
  simp only [Kernel.comap_apply]
  simp_rw [lintegral_mul_const _ hΦ]
  rw [lintegral_map (f := fun z => (∫⁻ g, Φ g ∂κ (t, z)) * h z) (hG.mul hh) hev]

/-- **Fixed-time identity.** For `t ∈ (0,1)` and an event `S` of `(Ẑ(t), Ẑ(t+·) − Ẑ(t))`,
`E[Φ(Ẑ(· ∧ t)); S] = E[∫ Φ dP_t^{Ẑ(t)}; S]`. -/
lemma bu_fixed (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {Φ : PathU → ℝ≥0∞} (hΦ : Measurable Φ) {B : Set ((ℝ × ℝ) × PathL)} (hB : MeasurableSet B) :
    ∫⁻ f in {f | (f (at01 t), shiftR t (ext01 f)) ∈ B}, Φ (stopAt t f) ∂ρ =
      ∫⁻ f in {f | (f (at01 t), shiftR t (ext01 f)) ∈ B}, ∫⁻ g, Φ g ∂κ (t, f (at01 t)) ∂ρ := by
  obtain ⟨Q, hQm, hQ⟩ := hM t ht0 ht1
  have hG : Measurable fun z : ℝ × ℝ => ∫⁻ g, Φ g ∂κ (t, z) :=
    (hΦ.lintegral_kernel (κ := κ)).comp (measurable_const.prodMk measurable_id)
  have hmk : Measurable fun z : ℝ × ℝ => Q z (Prod.mk z ⁻¹' B) :=
    Kernel.measurable_kernel_prodMk_left hB
  have h3 := bu_markov_int ht0.le ht1.le hQ (hG.comp bu_measurable_eval1) hB
  simp only [Function.comp_apply, bu_stopAt_one ht0.le ht1.le] at h3
  rw [bu_markov_int ht0.le ht1.le hQ hΦ hB, bu_disint_int (hκ.1 t ht0 ht1.le) hΦ hmk, h3]

end Fixed

/-! ## The last hit `τ̂_c` and its post-`t` description -/

/-- `τ̂_c`: the last time `t ∈ [0,1]` at which `Û(t) ≤ c` (`lastHit` convention: `τ̂_c = 1` if
`Û(1) ≤ c`). -/
def bu_tau (c : ℝ) (f : PathU) : ℝ := lastHit (fun s => (ext01 f s).1) c 1

/-- `(τ̂_c, Ẑ(τ̂_c))`. -/
def bu_pt (c : ℝ) (f : PathU) : ℝ × (ℝ × ℝ) := (bu_tau c f, ext01 f (bu_tau c f))

/-- `Ẑ|_{[0,τ̂_c]}`, encoded as the stopped path `Ẑ(· ∧ τ̂_c)`. -/
def bu_pre (c : ℝ) (f : PathU) : PathU := stopAt (bu_tau c f) f

/-- The event `{(τ̂_c, V̂(τ̂_c)) ∈ W}`. -/
def bu_E (c : ℝ) (W : Set (ℝ × ℝ)) : Set PathU := {f | (bu_tau c f, (ext01 f (bu_tau c f)).2) ∈ W}

lemma bu_measurable_tau (c : ℝ) : Measurable (bu_tau c) :=
  measurable_lastHit3.comp (measurable_const.prodMk (measurable_const.prodMk
    continuous_ext01.measurable))

lemma bu_measurable_at {s : PathU → ℝ} (hs : Measurable s) :
    Measurable fun f : PathU => ext01 f (s f) :=
  measurable_eval_PathL.comp (continuous_ext01.measurable.prodMk hs)

lemma bu_measurable_pt (c : ℝ) : Measurable (bu_pt c) :=
  (bu_measurable_tau c).prodMk (bu_measurable_at (bu_measurable_tau c))

lemma bu_measurable_stop {s : PathU → ℝ} (hs : Measurable s) :
    Measurable fun f : PathU => stopAt (s f) f :=
  bu_continuous_stopAt.measurable.comp (hs.prodMk measurable_id)

lemma bu_measurable_pre (c : ℝ) : Measurable (bu_pre c) := bu_measurable_stop (bu_measurable_tau c)

lemma bu_measurableSet_E (c : ℝ) {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) :
    MeasurableSet (bu_E c W) :=
  ((bu_measurable_tau c).prodMk (measurable_snd.comp (bu_measurable_at (bu_measurable_tau c)))) hW

/-- The last hit of `c − z₁` by the post-`t` increment path `w` (horizon `1 − t`). -/
def bu_Lpost (c t : ℝ) (p : (ℝ × ℝ) × PathL) : ℝ := lastHit (fun r => (p.2 r).1) (c - p.1.1) (1 - t)

lemma bu_measurable_Lpost (c t : ℝ) : Measurable (bu_Lpost c t) :=
  measurable_lastHit3.comp (((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
    (measurable_const.prodMk measurable_snd)))

lemma bu_Lpost_of_le {c t : ℝ} (ht0 : 0 ≤ t) (f : PathU) (h : t ≤ bu_tau c f) :
    bu_Lpost c t (f (at01 t), shiftR t (ext01 f)) = bu_tau c f - t := by
  have := lastHit_shift (g := fun s => (ext01 f s).1) (u := c) (T := 1) (σ := t)
    (d := (f (at01 t)).1) ht0 h zero_le_one
  unfold bu_Lpost
  exact this

lemma bu_Lpost_of_lt {c t : ℝ} (ht1 : t ≤ 1) (f : PathU) (h : bu_tau c f < t) :
    bu_Lpost c t (f (at01 t), shiftR t (ext01 f)) = 0 := by
  refine le_antisymm ((lastHit_le_iff le_rfl (by linarith)).2 fun s hs hsH => ?_)
    (lastHit_nonneg' _ _ _)
  have key := (lastHit_le_iff (lastHit_nonneg' (fun s => (ext01 f s).1) c 1)
    (lastHit_le_self _ c zero_le_one)).1 le_rfl (t + s) (by unfold bu_tau at h; linarith)
    (by linarith)
  simp only [shiftR_apply, max_eq_left hs.le, Prod.fst_sub, ext01_apply] at key ⊢
  linarith

lemma bu_post_val {c t : ℝ} (f : PathU) (h : t ≤ bu_tau c f) :
    ext01 f (bu_tau c f) = f (at01 t) + shiftR t (ext01 f) (bu_tau c f - t) := by
  simp only [shiftR_apply, max_eq_left (sub_nonneg.2 h), ext01_apply]
  rw [add_sub_cancel, add_sub_cancel]

/-- The post-`t` event corresponding to `{τ̂_c ∈ (t, t+δ], (τ̂_c, V̂(τ̂_c)) ∈ W}`. -/
def bu_B (c t δ : ℝ) (W : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × PathL) :=
  {p | bu_Lpost c t p ∈ Ioc 0 δ ∧ (t + bu_Lpost c t p, p.1.2 + (p.2 (bu_Lpost c t p)).2) ∈ W}

lemma bu_measurableSet_B (c t δ : ℝ) {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) :
    MeasurableSet (bu_B c t δ W) := by
  have hL := bu_measurable_Lpost c t
  have hv : Measurable fun p : (ℝ × ℝ) × PathL => p.2 (bu_Lpost c t p) :=
    measurable_eval_PathL.comp (measurable_snd.prodMk hL)
  exact (hL measurableSet_Ioc).inter
    ((measurable_const.add hL).prodMk ((measurable_snd.comp measurable_fst).add
      (measurable_snd.comp hv)) hW)

lemma bu_B_eq {c t δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (W : Set (ℝ × ℝ)) :
    {f : PathU | (f (at01 t), shiftR t (ext01 f)) ∈ bu_B c t δ W} =
      bu_E c W ∩ {f | bu_tau c f ∈ Ioc t (t + δ)} := by
  ext f
  simp only [bu_B, bu_E, mem_ofPred_eq, mem_inter_iff, mem_Ioc]
  constructor
  · rintro ⟨⟨hL0, hLδ⟩, hW⟩
    rcases lt_or_ge (bu_tau c f) t with hlt | hle
    · rw [bu_Lpost_of_lt ht1 f hlt] at hL0
      exact absurd hL0 (lt_irrefl 0)
    · rw [bu_Lpost_of_le ht0 f hle] at hL0 hLδ hW
      refine ⟨?_, by linarith, by linarith⟩
      rw [bu_post_val f hle]
      simpa using hW
  · rintro ⟨hW, h1, h2⟩
    rw [bu_Lpost_of_le ht0 f h1.le]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [bu_post_val f h1.le] at hW
    simpa using hW

/-! ## Step 2: the grid -/

/-- The grid point `(⌈Ns⌉ − 1)/N` just below `s` (for `s > 0`). -/
def bu_gr (N : ℕ) (s : ℝ) : ℝ := ((⌈(N : ℝ) * s⌉₊ : ℝ) - 1) / N

lemma bu_ceil {N : ℕ} (hN : 0 < N) {k : ℕ} {s : ℝ}
    (hs : s ∈ Ioc ((k : ℝ) / N) ((k : ℝ) / N + 1 / N)) : ⌈(N : ℝ) * s⌉₊ = k + 1 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [Nat.ceil_eq_iff (by omega)]
  have h1 := hs.1
  have h2 := hs.2
  rw [div_lt_iff₀ hN'] at h1
  rw [← add_div, le_div_iff₀ hN'] at h2
  simp only [add_tsub_cancel_right]
  push_cast
  constructor <;> linarith

lemma bu_gr_eq {N : ℕ} (hN : 0 < N) {k : ℕ} {s : ℝ}
    (hs : s ∈ Ioc ((k : ℝ) / N) ((k : ℝ) / N + 1 / N)) : bu_gr N s = k / N := by
  rw [bu_gr, bu_ceil hN hs]
  push_cast
  ring

lemma bu_mem_grid {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) :
    s ∈ Ioc (((⌈(N : ℝ) * s⌉₊ - 1 : ℕ) : ℝ) / N) (((⌈(N : ℝ) * s⌉₊ - 1 : ℕ) : ℝ) / N + 1 / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpos : 0 < ⌈(N : ℝ) * s⌉₊ := Nat.ceil_pos.2 (mul_pos hN' hs)
  rw [Nat.cast_sub hpos, Nat.cast_one]
  have h1 := Nat.ceil_lt_add_one (mul_pos hN' hs).le
  have h2 := Nat.le_ceil ((N : ℝ) * s)
  constructor
  · rw [div_lt_iff₀ hN']; linarith
  · rw [← add_div, le_div_iff₀ hN']; linarith

lemma bu_gr_bounds {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) :
    s - 1 / N ≤ bu_gr N s ∧ bu_gr N s < s := by
  have h := bu_mem_grid hN hs
  rw [bu_gr_eq hN h]
  constructor <;> linarith [h.1, h.2]

section Grid

variable {ρ : Measure PathU} [IsProbabilityMeasure ρ]

/-- **Grid identity.** -/
lemma bu_grid (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {c a : ℝ} {W : Set (ℝ × ℝ)} (hW : MeasurableSet W)
    (hWs : W ⊆ Ioo a 1 ×ˢ univ) {N : ℕ} (hN : 0 < N) (hNa : 1 / (N : ℝ) < a)
    {Φ : PathU → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ f in bu_E c W, Φ (stopAt (bu_gr N (bu_tau c f)) f) ∂ρ =
      ∫⁻ f in bu_E c W, ∫⁻ g, Φ g ∂κ (bu_gr N (bu_tau c f), f (at01 (bu_gr N (bu_tau c f))))
        ∂ρ := by
  set D : ℕ → Set PathU := fun k => {f | bu_tau c f ∈ Ioc ((k : ℝ) / N) ((k : ℝ) / N + 1 / N)}
  have hE := bu_measurableSet_E c hW
  have hmeas : ∀ k, MeasurableSet (bu_E c W ∩ D k) := fun k =>
    hE.inter ((bu_measurable_tau c) measurableSet_Ioc)
  have hτ : ∀ f ∈ bu_E c W, bu_tau c f ∈ Ioo a 1 := fun f hf => (hWs hf).1
  have hEU : bu_E c W = ⋃ k, bu_E c W ∩ D k := by
    ext f
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hf
      have hpos : 0 < bu_tau c f := by
        linarith [(hτ f hf).1, (show (0 : ℝ) < 1 / N by positivity)]
      exact ⟨_, hf, bu_mem_grid hN hpos⟩
    · rintro ⟨k, hf, _⟩
      exact hf
  have hdisj : Pairwise (Function.onFun Disjoint fun k => bu_E c W ∩ D k) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun f hk hl => hkl ?_
    have h1 := bu_ceil hN hk.2
    have h2 := bu_ceil hN hl.2
    omega
  rw [hEU, lintegral_iUnion hmeas hdisj, lintegral_iUnion hmeas hdisj]
  congr 1
  funext k
  have e1 : ∫⁻ f in bu_E c W ∩ D k, Φ (stopAt (bu_gr N (bu_tau c f)) f) ∂ρ =
      ∫⁻ f in bu_E c W ∩ D k, Φ (stopAt ((k : ℝ) / N) f) ∂ρ :=
    setLIntegral_congr_fun (hmeas k) (fun f hf => by simp only [bu_gr_eq hN hf.2])
  have e2 : ∫⁻ f in bu_E c W ∩ D k, ∫⁻ g, Φ g ∂κ (bu_gr N (bu_tau c f),
        f (at01 (bu_gr N (bu_tau c f)))) ∂ρ =
      ∫⁻ f in bu_E c W ∩ D k, ∫⁻ g, Φ g ∂κ ((k : ℝ) / N, f (at01 ((k : ℝ) / N))) ∂ρ :=
    setLIntegral_congr_fun (hmeas k) (fun f hf => by simp only [bu_gr_eq hN hf.2])
  rw [e1, e2]
  by_cases hk : 0 < (k : ℝ) / N ∧ (k : ℝ) / N < 1
  · have hset := bu_B_eq (c := c) (δ := 1 / N) hk.1.le hk.2.le W
    rw [← hset]
    exact bu_fixed hM hκ hk.1 hk.2 hΦ (bu_measurableSet_B c _ _ hW)
  · have hempty : bu_E c W ∩ D k = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun f hf => hk ?_
      have h1 := hτ f hf.1
      have h2 := hf.2
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [hempty, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero_measure]

lemma bu_measurable_gr (N : ℕ) : Measurable (bu_gr N) := by
  unfold bu_gr
  have : Measurable fun s : ℝ => ⌈(N : ℝ) * s⌉₊ :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  have h : Measurable fun s : ℝ => ((⌈(N : ℝ) * s⌉₊ : ℕ) : ℝ) := measurable_from_nat.comp this
  exact (h.sub_const 1).div_const _

lemma bu_tendsto_gr {s : ℝ} (hs : 0 < s) : Tendsto (fun N : ℕ => bu_gr N s) atTop (𝓝 s) := by
  have h1 : Tendsto (fun N : ℕ => s - 1 / (N : ℝ)) atTop (𝓝 s) := by
    have := (tendsto_const_nhds (x := s)).sub tendsto_one_div_atTop_nhds_zero_nat
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN using (bu_gr_bounds hN hs).1
  · filter_upwards [eventually_gt_atTop 0] with N hN using (bu_gr_bounds hN hs).2.le

/-- The continuity region `(0,1] × (0,∞)²`. -/
def bu_R : Set (ℝ × (ℝ × ℝ)) := Ioc 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0)

lemma bu_cont_lintegral {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : ContinuousOn (bu_PM κ) bu_R) (F : PathU →ᵇ ℝ≥0) :
    ContinuousOn (fun q => ∫⁻ g, F g ∂κ q) bu_R := by
  intro x hx
  have := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 (hκ x hx)) F
  exact this

lemma bu_lintegral_le {μ : Measure PathU} [IsProbabilityMeasure μ] (F : PathU →ᵇ ℝ≥0) :
    ∫⁻ g, F g ∂μ ≤ (nndist F 0 : ℝ≥0∞) := by
  calc ∫⁻ g, (F g : ℝ≥0∞) ∂μ ≤ ∫⁻ _, (nndist F 0 : ℝ≥0∞) ∂μ :=
        lintegral_mono fun g => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound F g)
    _ = _ := by simp

/-- **Last-exit decomposition, integrated form.** For `W ⊆ (a,1) × ℝ` (`a > 0`) and bounded
continuous `F ≥ 0`: `E[F(Ẑ|_{[0,τ̂_c]}); (τ̂_c, V̂(τ̂_c)) ∈ W] = E[∫ F dP_{τ̂_c}^{Ẑ(τ̂_c)}; …]`. -/
theorem bu_last_exit_lintegral
    (hpos : ∀ᵐ f ∂ρ, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)
    (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {c a : ℝ} (ha : 0 < a) {W : Set (ℝ × ℝ)} (hW : MeasurableSet W)
    (hWs : W ⊆ Ioo a 1 ×ˢ univ) (F : PathU →ᵇ ℝ≥0) :
    ∫⁻ f in bu_E c W, F (bu_pre c f) ∂ρ = ∫⁻ f in bu_E c W, ∫⁻ g, F g ∂κ (bu_pt c f) ∂ρ := by
  have hE := bu_measurableSet_E c hW
  have hτ : ∀ f ∈ bu_E c W, bu_tau c f ∈ Ioo a 1 := fun f hf => (hWs hf).1
  have hFm : Measurable fun g : PathU => (F g : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp F.continuous.measurable
  have hGm : Measurable fun q => ∫⁻ g, (F g : ℝ≥0∞) ∂κ q := hFm.lintegral_kernel
  have hgrm : ∀ N : ℕ, Measurable fun f => bu_gr N (bu_tau c f) := fun N =>
    (bu_measurable_gr N).comp (bu_measurable_tau c)
  have hfin : ∫⁻ _, (nndist F 0 : ℝ≥0∞) ∂(ρ.restrict (bu_E c W)) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  -- left side
  have hL : Tendsto (fun N : ℕ => ∫⁻ f in bu_E c W, F (stopAt (bu_gr N (bu_tau c f)) f) ∂ρ)
      atTop (𝓝 (∫⁻ f in bu_E c W, F (bu_pre c f) ∂ρ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞))
      (fun N => hFm.comp (bu_measurable_stop (hgrm N)))
      (fun N => Eventually.of_forall fun f =>
        ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound F _)) hfin ?_
    rw [ae_restrict_iff' hE]
    refine Eventually.of_forall fun f hf => ?_
    have hpos : 0 < bu_tau c f := ha.trans (hτ f hf).1
    have hcont : Continuous fun s : ℝ => (F (stopAt s f) : ℝ≥0∞) :=
      (ENNReal.continuous_coe.comp F.continuous).comp
        (bu_continuous_stopAt.comp (continuous_id.prodMk continuous_const))
    exact (hcont.tendsto _).comp (bu_tendsto_gr hpos)
  -- right side
  have hR : Tendsto (fun N : ℕ => ∫⁻ f in bu_E c W, ∫⁻ g, F g ∂κ (bu_gr N (bu_tau c f),
        f (at01 (bu_gr N (bu_tau c f)))) ∂ρ)
      atTop (𝓝 (∫⁻ f in bu_E c W, ∫⁻ g, F g ∂κ (bu_pt c f) ∂ρ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist F 0 : ℝ≥0∞))
      (fun N => hGm.comp ((hgrm N).prodMk (bu_measurable_at (hgrm N))))
      (fun N => Eventually.of_forall fun f => bu_lintegral_le F) hfin ?_
    rw [ae_restrict_iff' hE]
    filter_upwards [hpos] with f hfp hf
    have hτ0 : 0 < bu_tau c f := ha.trans (hτ f hf).1
    have hτ1 : bu_tau c f < 1 := (hτ f hf).2
    have hx : bu_pt c f ∈ bu_R := ⟨⟨hτ0, hτ1.le⟩, (hfp _ hτ0 hτ1.le).1, (hfp _ hτ0 hτ1.le).2⟩
    have hcurve : Continuous fun s : ℝ => (s, f (at01 s)) :=
      continuous_id.prodMk (f.continuous.comp at01C.continuous)
    have hq : Tendsto (fun N : ℕ => (bu_gr N (bu_tau c f), f (at01 (bu_gr N (bu_tau c f)))))
        atTop (𝓝[bu_R] (bu_pt c f)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hcurve.tendsto _).comp (bu_tendsto_gr hτ0), ?_⟩
      have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0, h1.eventually (gt_mem_nhds hτ0)] with N hN hN'
      have hb := bu_gr_bounds hN hτ0
      have hg0 : 0 < bu_gr N (bu_tau c f) := by linarith [hb.1]
      have hg1 : bu_gr N (bu_tau c f) ≤ 1 := by linarith [hb.2]
      exact ⟨⟨hg0, hg1⟩, (hfp _ hg0 hg1).1, (hfp _ hg0 hg1).2⟩
    exact ((bu_cont_lintegral hκ.2 F) _ hx).tendsto.comp hq
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0, h1.eventually (gt_mem_nhds ha)] with N hN hN'
  exact (bu_grid hM hκ hW hWs hN hN' hFm).symm

/-- **Last-exit decomposition (the identification step of Lemma `prop-bm-uniform`).** The regular
conditional law of `Ẑ|_{[0,τ̂_c]}` given `(τ̂_c, V̂(τ̂_c))` is `P_{τ̂_c}^{(c, V̂(τ̂_c))}`, on
`{τ̂_c ∈ (a,1)}`: for every Borel `W ⊆ (a,1) × ℝ` (`a > 0`) and Borel set `A` of paths,
`P̂((τ̂_c, V̂(τ̂_c)) ∈ W, Ẑ|_{[0,τ̂_c]} ∈ A) = ∫_{(τ̂_c, V̂(τ̂_c)) ∈ W} P_{τ̂_c}^{Ẑ(τ̂_c)}(A) dP̂`.
(On this event `Ẑ(τ̂_c) = (c, V̂(τ̂_c))`, `bu_pt_snd_fst`.) -/
theorem bu_last_exit
    (hpos : ∀ᵐ f ∂ρ, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)
    (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {c a : ℝ} (ha : 0 < a) {W : Set (ℝ × ℝ)} (hW : MeasurableSet W)
    (hWs : W ⊆ Ioo a 1 ×ˢ univ) {A : Set PathU} (hA : MeasurableSet A) :
    ρ (bu_E c W ∩ bu_pre c ⁻¹' A) = ∫⁻ f in bu_E c W, κ (bu_pt c f) A ∂ρ := by
  have hE := bu_measurableSet_E c hW
  have hkm : Measurable fun x => (κ x : Measure PathU) := κ.measurable
  have heq : (ρ.restrict (bu_E c W)).map (bu_pre c) =
      ((ρ.restrict (bu_E c W)).map (bu_pt c)).bind κ := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun F => ?_
    have hFm : Measurable fun g : PathU => (F g : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp F.continuous.measurable
    rw [lintegral_map hFm (bu_measurable_pre c), Measure.lintegral_bind hkm.aemeasurable
      hFm.aemeasurable, lintegral_map hFm.lintegral_kernel (bu_measurable_pt c)]
    exact bu_last_exit_lintegral hpos hM hκ ha hW hWs F
  have h1 := congrArg (fun μ : Measure PathU => μ A) heq
  rw [Measure.map_apply (bu_measurable_pre c) hA, Measure.restrict_apply (bu_measurable_pre c hA),
    Measure.bind_apply hA hkm.aemeasurable, lintegral_map (κ.measurable_coe hA)
      (bu_measurable_pt c)] at h1
  rw [inter_comm, h1]

end Grid

/-! ## Lemma `prop-bm-uniform` -/

lemma bu_pt_eq {c : ℝ} {f : PathU} (h0 : 0 < bu_tau c f) (h1 : bu_tau c f < 1) :
    bu_pt c f = (bu_tau c f, (c, (ext01 f (bu_tau c f)).2)) := by
  have hcont : Continuous fun s => (ext01 f s).1 := continuous_fst.comp (ext01 f).continuous
  have := lastHit_valT hcont h0 h1
  simp only [bu_pt]
  congr 1
  ext
  · exact this
  · rfl

/-- Uniform weak continuity of `P_t^{u,v}` near `{1} × [1/C, C]²`, in Lévy–Prokhorov distance. -/
lemma bu_unif_cont {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : ContinuousOn (bu_PM κ) bu_R) {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ u v : ℝ, u ∈ Icc (1 / C) C → v ∈ Icc (1 / C) C →
      ∀ t c v' : ℝ, t ∈ Icc (1 - η) 1 → |c - u| ≤ η → |v' - v| ≤ η →
        levyProkhorovEDist (κ (t, (c, v'))) (κ (1, (u, v))) ≤ ENNReal.ofReal ε := by
  have hC0 : 0 < C := by linarith
  set K : Set (ℝ × (ℝ × ℝ)) :=
    Icc (1 / 2) 1 ×ˢ (Icc (1 / (2 * C)) (2 * C) ×ˢ Icc (1 / (2 * C)) (2 * C))
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hpos2 : 0 < 1 / (2 * C) := by positivity
  have hKR : K ⊆ bu_R := by
    rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩
    exact ⟨⟨by linarith [ht.1], ht.2⟩, by simp only [mem_Ioi]; linarith [hx.1],
      by simp only [mem_Ioi]; linarith [hy.1]⟩
  set φ := fun q => LevyProkhorov.probabilityMeasureHomeomorph (Ω := PathU) (bu_PM κ q)
  have hφ : ContinuousOn φ K :=
    (LevyProkhorov.probabilityMeasureHomeomorph.continuous.comp_continuousOn hκ).mono hKR
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hφ) ε hε
  refine ⟨min (δ / 2) (min (1 / 4) (1 / (2 * C))), by positivity,
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num), ?_⟩
  intro u v hu hv t c v' ht hc hv'
  set η := min (δ / 2) (min (1 / 4) (1 / (2 * C)))
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hCC : 1 / (2 * C) = 1 / C - 1 / (2 * C) := by field_simp; ring
  have hC2 : 1 / (2 * C) ≤ C := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc' := abs_le.1 hc
  have hv'' := abs_le.1 hv'
  have hx : (t, (c, v')) ∈ K := ⟨⟨by linarith [ht.1], ht.2⟩,
    ⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  have hy : ((1 : ℝ), (u, v)) ∈ K := ⟨⟨by norm_num, le_rfl⟩,
    ⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  have hdist : dist (t, (c, v')) ((1 : ℝ), (u, v)) < δ := by
    have h1 : dist t 1 ≤ η := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h2 : dist c u ≤ η := by rw [Real.dist_eq]; exact hc
    have h3 : dist v' v ≤ η := by rw [Real.dist_eq]; exact hv'
    rw [Prod.dist_eq, Prod.dist_eq]
    exact lt_of_le_of_lt (max_le h1 (max_le h2 h3)) (by linarith)
  have hlt := hδK _ hx _ hy hdist
  simp only [φ, LevyProkhorov.dist_probabilityMeasure_def] at hlt
  rw [levyProkhorovDist] at hlt
  have hne : levyProkhorovEDist (κ (t, (c, v'))) (κ (1, (u, v))) ≠ ⊤ :=
    levyProkhorovEDist_ne_top _ _
  calc levyProkhorovEDist (κ (t, (c, v'))) (κ (1, (u, v)))
      = ENNReal.ofReal (levyProkhorovEDist (κ (t, (c, v'))) (κ (1, (u, v)))).toReal :=
        (ENNReal.ofReal_toReal hne).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hlt.le

section Main

variable {ρ : Measure PathU} [IsProbabilityMeasure ρ]

/-- **Lemma `prop-bm-uniform`** (items 1 and 3, in the averaged form used in the proof of
Theorem `thm-local-conv`; see the module docstring). Fix `C ≥ 1` and `ε > 0`. There is
`η ∈ (0, 1/2)` such that for all `(u,v) ∈ [1/C, C]²`:
* (parameters) `d_LP(P_t^{c,v'}, P_1^{u,v}) ≤ ε` whenever `t ∈ [1−η, 1]`, `|c − u| ≤ η`,
  `|v' − v| ≤ η`;
* (conditional law) for every level `c` with `|c − u| ≤ η` and every Borel window
  `W ⊆ [1−η, 1) × [v−η, v+η]` with `P̂((τ̂_c, V̂(τ̂_c)) ∈ W) > 0`, the conditional law of
  `Ẑ|_{[0,τ̂_c]}` given `(τ̂_c, V̂(τ̂_c)) ∈ W` is within Lévy–Prokhorov distance `ε` of the law
  `P_1^{u,v}` of `Ẑ^{u,v}`. -/
theorem bm_uniform
    (hpos : ∀ᵐ f ∂ρ, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)
    (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ u v : ℝ, u ∈ Icc (1 / C) C → v ∈ Icc (1 / C) C →
      (∀ t c v' : ℝ, t ∈ Icc (1 - η) 1 → |c - u| ≤ η → |v' - v| ≤ η →
        levyProkhorovEDist (κ (t, (c, v'))) (κ (1, (u, v))) ≤ ENNReal.ofReal ε) ∧
      (∀ c : ℝ, |c - u| ≤ η → ∀ W : Set (ℝ × ℝ), MeasurableSet W →
        W ⊆ Ico (1 - η) 1 ×ˢ Icc (v - η) (v + η) → ρ (bu_E c W) ≠ 0 →
        levyProkhorovEDist ((ρ[|bu_E c W]).map (bu_pre c)) (κ (1, (u, v))) ≤
          ENNReal.ofReal ε) := by
  obtain ⟨η, hη0, hη1, hunif⟩ := bu_unif_cont hκ.2 hε hC
  refine ⟨η, hη0, hη1, fun u v hu hv => ⟨hunif u v hu hv, ?_⟩⟩
  intro c hc W hW hWs hE0
  have hE := bu_measurableSet_E c hW
  have hWs' : W ⊆ Ioo (1 / 2) 1 ×ˢ univ := fun x hx =>
    ⟨⟨by linarith [(hWs hx).1.1], (hWs hx).1.2⟩, mem_univ _⟩
  have hEtop : ρ (bu_E c W) ≠ ⊤ := measure_ne_top _ _
  -- pointwise closeness on the event
  have hd : ∀ f ∈ bu_E c W, levyProkhorovEDist (κ (bu_pt c f)) (κ (1, (u, v))) ≤
      ENNReal.ofReal ε := by
    intro f hf
    have h1 := (hWs hf).1
    have h2 := (hWs hf).2
    have hτ0 : 0 < bu_tau c f := by linarith [h1.1]
    rw [bu_pt_eq hτ0 h1.2]
    exact hunif u v hu hv _ _ _ ⟨h1.1, h1.2.le⟩ hc
      (abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
  have hkey := fun {A : Set PathU} (hA : MeasurableSet A) =>
    bu_last_exit (c := c) hpos hM hκ (by norm_num : (0 : ℝ) < 1 / 2) hW hWs' hA
  have hm : ∀ B, MeasurableSet B → ((ρ[|bu_E c W]).map (bu_pre c)) B =
      (ρ (bu_E c W))⁻¹ * ∫⁻ f in bu_E c W, κ (bu_pt c f) B ∂ρ := by
    intro B hB
    rw [Measure.map_apply (bu_measurable_pre c) hB, cond_apply hE, hkey hB]
  have hcancel : ∀ x : ℝ≥0∞, (ρ (bu_E c W))⁻¹ * (x * ρ (bu_E c W)) = x := by
    intro x
    rw [mul_comm x, ← mul_assoc, ENNReal.inv_mul_cancel hE0 hEtop, one_mul]
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε' B hε' _ hB => ?_
  have hB' : MeasurableSet (Metric.thickening ε'.toReal B) := Metric.isOpen_thickening.measurableSet
  have hlt : ∀ f ∈ bu_E c W, levyProkhorovEDist (κ (bu_pt c f)) (κ (1, (u, v))) < ε' :=
    fun f hf => lt_of_le_of_lt (hd f hf) hε'
  constructor
  · rw [hm B hB]
    calc (ρ (bu_E c W))⁻¹ * ∫⁻ f in bu_E c W, κ (bu_pt c f) B ∂ρ
        ≤ (ρ (bu_E c W))⁻¹ * ∫⁻ _ in bu_E c W,
            (κ (1, (u, v)) (Metric.thickening ε'.toReal B) + ε') ∂ρ := by
          exact mul_le_mul_right (setLIntegral_mono measurable_const fun f hf =>
            left_measure_le_of_levyProkhorovEDist_lt (hlt f hf) hB) _
      _ = κ (1, (u, v)) (Metric.thickening ε'.toReal B) + ε' := by
          rw [setLIntegral_const, hcancel]
  · rw [hm _ hB']
    have hmeas : Measurable fun f => κ (bu_pt c f) (Metric.thickening ε'.toReal B) :=
      (κ.measurable_coe hB').comp (bu_measurable_pt c)
    calc κ (1, (u, v)) B
        = (ρ (bu_E c W))⁻¹ * ((κ (1, (u, v)) B) * ρ (bu_E c W)) := (hcancel _).symm
      _ = (ρ (bu_E c W))⁻¹ * ∫⁻ _ in bu_E c W, κ (1, (u, v)) B ∂ρ := by rw [setLIntegral_const]
      _ ≤ (ρ (bu_E c W))⁻¹ * ∫⁻ f in bu_E c W,
            (κ (bu_pt c f) (Metric.thickening ε'.toReal B) + ε') ∂ρ := by
          exact mul_le_mul_right (setLIntegral_mono (hmeas.add measurable_const) fun f hf =>
            right_measure_le_of_levyProkhorovEDist_lt (hlt f hf) hB) _
      _ = (ρ (bu_E c W))⁻¹ * ∫⁻ f in bu_E c W, κ (bu_pt c f) (Metric.thickening ε'.toReal B) ∂ρ
            + ε' := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_add, hcancel]

/-! ### Restriction to a fixed interval `[0,s]` (the form used in `thm-local-conv`) -/

lemma bu_lp_map_le {μ ν : Measure PathU} {φ : PathU → PathU} (hφ : LipschitzWith 1 φ) :
    levyProkhorovEDist (μ.map φ) (ν.map φ) ≤ levyProkhorovEDist μ ν := by
  have hφm : Measurable φ := hφ.continuous.measurable
  have hsub : ∀ (r : ℝ) (B : Set PathU), Metric.thickening r (φ ⁻¹' B) ⊆
      φ ⁻¹' Metric.thickening r B := by
    intro r B x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
    have hd : dist (φ x) (φ y) ≤ dist x y := by
      have := hφ.dist_le_mul x y
      rwa [NNReal.coe_one, one_mul] at this
    rw [mem_preimage, Metric.mem_thickening_iff]
    exact ⟨φ y, mem_preimage.1 hy, lt_of_le_of_lt hd hxy⟩
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε _ hB => ?_
  have hB' : MeasurableSet (Metric.thickening ε.toReal B) := Metric.isOpen_thickening.measurableSet
  rw [Measure.map_apply hφm hB, Measure.map_apply hφm hB', Measure.map_apply hφm hB,
    Measure.map_apply hφm hB']
  exact ⟨(left_measure_le_of_levyProkhorovEDist_lt hε (hφm hB)).trans
      (by gcongr; exact hsub _ _),
    (right_measure_le_of_levyProkhorovEDist_lt hε (hφm hB)).trans
      (by gcongr; exact hsub _ _)⟩

lemma bu_lipschitz_stopAt (s : ℝ) : LipschitzWith 1 (stopAt s) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul]
    refine (ContinuousMap.dist_le dist_nonneg).2 fun r => ?_
    have := ContinuousMap.dist_apply_le_dist (f := f) (g := g) (at01 (min (r : ℝ) s))
    exact this

lemma bu_stopAt_stopAt {s τ : ℝ} (hs0 : 0 ≤ s) (hsτ : s ≤ τ) (f : PathU) :
    stopAt s (stopAt τ f) = stopAt s f := by
  ext1 r
  show f (at01 (min ((at01 (min (r : ℝ) s) : Set.Icc (0 : ℝ) 1) : ℝ) τ)) = f (at01 (min (r : ℝ) s))
  have h0 : 0 ≤ min (r : ℝ) s := le_min r.2.1 hs0
  have h1 : min (r : ℝ) s ≤ 1 := (min_le_left _ _).trans r.2.2
  rw [at01_val h0 h1, min_eq_left ((min_le_right _ _).trans hsτ)]

/-- **Lemma `prop-bm-uniform`, restricted to `[0,s]`.** With `η` from `bm_uniform`: for every
`s ∈ [0, 1−η]`, the conditional law of `Ẑ|_{[0,s]}` given `(τ̂_c, V̂(τ̂_c)) ∈ W` is within
Lévy–Prokhorov distance `ε` of the law of `Ẑ^{u,v}|_{[0,s]}` (both encoded as stopped paths). This
is the statement used in the proof of Theorem `thm-local-conv` (with `s = 1 − A²δ²`,
`c = u_δ = (1−δ)u`, `W = P_{u_δ}^{t,v'}(ζ)`). -/
theorem bm_uniform_restrict
    (hpos : ∀ᵐ f ∂ρ, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)
    (hM : IsQuadMarkov ρ) {κ : Kernel (ℝ × (ℝ × ℝ)) PathU} [IsMarkovKernel κ]
    (hκ : IsBridgeKernel ρ κ) {ε : ℝ} (hε : 0 < ε) {C : ℝ} (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ u v : ℝ, u ∈ Icc (1 / C) C → v ∈ Icc (1 / C) C →
      ∀ c : ℝ, |c - u| ≤ η → ∀ W : Set (ℝ × ℝ), MeasurableSet W →
        W ⊆ Ico (1 - η) 1 ×ˢ Icc (v - η) (v + η) → ρ (bu_E c W) ≠ 0 →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 - η →
          levyProkhorovEDist ((ρ[|bu_E c W]).map (stopAt s)) ((κ (1, (u, v))).map (stopAt s)) ≤
            ENNReal.ofReal ε := by
  obtain ⟨η, hη0, hη1, h⟩ := bm_uniform hpos hM hκ hε hC
  refine ⟨η, hη0, hη1, fun u v hu hv c hc W hW hWs hE0 s hs0 hs1 => ?_⟩
  have hE := bu_measurableSet_E c hW
  have heq : (ρ[|bu_E c W]).map (stopAt s) = ((ρ[|bu_E c W]).map (bu_pre c)).map (stopAt s) := by
    rw [Measure.map_map (bu_measurable_stopAt s) (bu_measurable_pre c)]
    refine Measure.map_congr ?_
    filter_upwards [ae_cond_mem hE] with f hf
    exact (bu_stopAt_stopAt hs0 (hs1.trans (hWs hf).1.1) f).symm
  rw [heq]
  exact (bu_lp_map_le (bu_lipschitz_stopAt s)).trans ((h u v hu hv).2 c hc W hW hWs hE0)

end Main

/-! ## Existence of the continuous bridge kernel -/

namespace Imported

/-- **Continuity of the bridge laws of the quadrant-conditioned Brownian motion** (Shimura,
*Excursions in a cone for two-dimensional Brownian motion*, J. Math. Kyoto Univ. 25 (1985), §3;
Garbit, *Brownian motion conditioned to stay in a cone*, J. Math. Kyoto Univ. 49 (2009); the
description of `P_t^{u,v}` in §1.4.1 of the paper / [sphere-constructions, Lemma 3.4]). For the
correlated Brownian motion `Z` of `eqn-bm-cov` and the quadrant-conditioned law `ρ` of `Ẑ`
(`IsQuadSM`, which determines the law; plus its fixed-time Markov property `IsQuadMarkov`), the
regular conditional laws `P_t^z` of `Ẑ|_{[0,t]}` given `Ẑ(t) = z`, `t ∈ (0,1]`, admit a version
which is weakly continuous in `(t,z) ∈ (0,1] × (0,∞)²` (`IsBridgeKernel`). -/
def QuadBridgeKernel : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
      IsCorrBM P p Z → ∀ ρ : Measure PathU, IsQuadSM P Z ρ → IsQuadMarkov ρ →
        ∃ κ : Kernel (ℝ × (ℝ × ℝ)) PathU, ∃ _ : IsMarkovKernel κ, IsBridgeKernel ρ κ

end Imported

/-- **Lemma `prop-bm-uniform`** for the quadrant-conditioned law `ρ` (`IsQuadSM`, `IsQuadMarkov`),
with the bridge laws `P_t^z` supplied by `Imported.QuadBridgeKernel`. -/
theorem bm_uniform_of_quad (hK : Imported.QuadBridgeKernel) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) {ρ : Measure PathU}
    (hρ : IsQuadSM P Z ρ) (hM : IsQuadMarkov ρ) :
    ∃ κ : Kernel (ℝ × (ℝ × ℝ)) PathU, ∃ _ : IsMarkovKernel κ, IsBridgeKernel ρ κ ∧
      ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 1 ≤ C →
        ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ u v : ℝ, u ∈ Icc (1 / C) C → v ∈ Icc (1 / C) C →
          (∀ t c v' : ℝ, t ∈ Icc (1 - η) 1 → |c - u| ≤ η → |v' - v| ≤ η →
            levyProkhorovEDist (κ (t, (c, v'))) (κ (1, (u, v))) ≤ ENNReal.ofReal ε) ∧
          (∀ c : ℝ, |c - u| ≤ η → ∀ W : Set (ℝ × ℝ), MeasurableSet W →
            W ⊆ Ico (1 - η) 1 ×ˢ Icc (v - η) (v + η) → ρ (bu_E c W) ≠ 0 →
            levyProkhorovEDist ((ρ[|bu_E c W]).map (bu_pre c)) (κ (1, (u, v))) ≤
              ENNReal.ofReal ε) := by
  have : IsProbabilityMeasure ρ := hρ.1
  obtain ⟨κ, hκm, hκ⟩ := hK p hp0 hp P Z hZ ρ hρ hM
  have hpos : ∀ᵐ f ∂ρ, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2 := by
    filter_upwards [hρ.2.1] with f hf using hf.2
  exact ⟨κ, hκm, hκ, fun ε hε C hC => bm_uniform hpos hM hκ hε hC⟩

end FK2
end GMS

