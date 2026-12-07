import GMSFK2.BMLemmas2

/-!
# Gwynne–Sun, FK planar maps II (arXiv 1505.03375), §3.4.1: Brownian-motion lemmas, part 3

Setting. `PathL = C(ℝ, ℝ²)` (Borel σ-algebra of the compact-open topology); only `t ≥ 0` matters.
A *correlated Brownian motion* (`IsCorrBM P p Z`) is a measurable `Z : Ω → PathL` with, a.s.,
`Z(t) = Lmap(B₀(αt⁺), B₁(t⁺))` for four independent standard Brownian motions (the construction of
`Zlimit`, `eqn-bm-cov`). Last hits are `lastHit` (convention: `τ_c(H) = H` when `U(H) ≤ c`).

## Done: `E_bound` (the estimate `eqn-last-uncond-E`)
For `b > 0`: `P(E_{c,y}^{ε₁,ε₂}(H)) ≤ K_E ε₁ ε₂` for every correlated BM `Z`, horizon `H > 0`,
level `c ≥ b`, `y ∈ ℝ`, `ε₁, ε₂ > 0`, with the explicit constant
`K_E = 4√2 σ²/(π √(2π) s b²)` (`KE`). Here `E_{c,y}^{ε₁,ε₂}(H)` (`Eset`) is
`{τ_c(H) ∈ [H − ε₁², H), V(τ_c(H)) ∈ [y − ε₂, y + ε₂]}`.
Route: Brownian scaling `Bᵢ ↦ H^{−1/2} Bᵢ(H·)` (`Bsc`, `Zlimit_Bsc`, `lastHit_time_scale`) reduces
to horizon `1`; there `Z_last_hit` (`prop-Z-last-hit`, BMLemmas2) gives the joint law on
`(a,b] × I`; the density is bounded by `w (1−t)^{−1/2}/(π√(2π) s c₀²)` using `e^{−x} ≤ 1/x`
(`density_bound`) and integrated exactly (`lintegral_inv_sqrt_le`). This also settles the general-`T`
use of `prop-Z-last-hit` needed by the paper (only as this upper bound).

## Done: Lemma `prop-last-unconditioned` (`last_unconditioned`)
For `b > 0` there is `K` with `P(E_{u,v}^{ε₁,ε₂}(T) ∩ H_u^ζ(T)) ≤ K ε₁ ε₂ ζ` for every correlated BM,
`T > 0`, `u ≥ 2b`, `v ∈ ℝ`, `ε₁, ε₂, ζ > 0`. `K = K_E(b)(1 + K_w)/b` (`KLU`).
Deviations (documented corrections):
* the window is `[T − ε₁², T)` (with our convention `τ = T` is the paper's `τ = 0` case);
* the paper's `H_b^ζ(T)` is read as `H_u^ζ(T)` (infimum over `[0, τ_u]`), as its proof and
  `prop-bm-last-cond` use it;
* `v ∈ ℝ` (the paper has `v > 0`; `prop-bm-last-cond` applies it with `v − V̂(σ)`, which may be
  negative) and `ε₁, ε₂, ζ > 0` (the paper has `(0,1)`): both are generalizations.
Route: the paper's. `σ = min(T, hitting time of {U ≥ b})` (`bm3_hitT`); deterministically
(`post_mem_Eset`, `lastHit_shift`, `hitT_val_fst`), on `E ∩ H` one has `σ < T`, `U(σ) = b`, the
pre-`σ` path is in `H̃_b^ζ` and the post-`σ` increment is in `E_{u−b, v−V(σ)}^{ε₁,ε₂}(T − σ)`.
Strong Markov (independence) + Fubini (`Measure.prod_apply`, joint measurability of `Eset` in
`(c, y, H, w)`: `measurable_lastHit3`, `isOpen_Bset`) gives `P(E ∩ H) ≤ K_E ε₁ε₂ P(σ<T, H̃)`, and
`P(σ < T, H̃) ≤ ζ/(b+ζ) + K_w ζ/b` (gambler's ruin for the `U`-part, wedge harmonic measure for
the `V`-part — the latter is not a one-dimensional fact, as the previous analysis noted).

## Done: Lemma `prop-bm-last-cond` (`bm_last_cond`, `bm_last_cond_bad`)
The quadrant-conditioned law is characterized by `IsQuadSM P Z ρ` (relative to a reference
correlated BM `Z`; Mathlib has no construction of Brownian motion, so the reference law must be
supplied): `ρ` is a probability law on `C([0,1],ℝ²)`, `Ẑ(0) = 0`, a.s. `Ẑ(t) ∈ (0,∞)²` for all
`t ∈ (0,1]`, and the strong Markov property at first entrance times `σ_F` of closed `F ∌ 0`, in
disintegration form: for Borel `S`,
`P̂((σ, Ẑ(σ), Ẑ(σ+·)−Ẑ(σ)) ∈ S) = ∫ P⁰((σ, Ẑ(σ), Z|_{[0,1−σ]}) ∈ S | G^{Ẑ(σ)}(1−σ)) dP̂`
(`[GMS 1502.00546, Lemma 3.1]`, `[Shimura 1985, §3]`). This is the reading of "regular
conditional law given `Ẑ|_{[0,σ]}`" used here (the conditioning is on positive-probability
events `G`, via `ProbabilityTheory.cond`).
* `bm_last_cond` (`eqn-last-cond`): for `C > 1` there is `K` such that for every such `ρ`,
  `u ≥ 1/C`, `v ∈ ℝ`, `ε₁, ε₂ > 0`: `P̂(τ̂_u ∈ [1−ε₁², 1), V̂(τ̂_u) ∈ [v−ε₂, v+ε₂]) ≤ K ε₁ ε₂`.
* `bm_last_cond_bad` (`eqn-last-cond-bad-event`, `o_ζ(1)` made explicit): for `C > 1`, `b > 0`,
  every such `ρ` and `η > 0` there is `ζ₀ > 0` such that for `ζ ∈ (0, ζ₀]`, `ζ < 1/(2C)`,
  `u ≥ 1/C`, `v ∈ ℝ`, `ε₁, ε₂ > 0`: `P̂(Ê ∩ F_{u,b}(ζ)) ≤ η ε₁ ε₂`. (`ζ₀` depends on `ρ`; the law of
  `Ẑ` is unique, so this is the paper's dependence on `ζ, b, C` only.)
Route: the paper's (`kernel_bound` = `eqn-last-markov0`–`eqn-last-markov`, `sm_bound`), with the
first-part stopping time `σ = ` first time `Û ≥ 1/(2C)` and the second-part `σ = ` first time
`Û ≤ ζ, V̂ ≥ b`; `P̂(σ < 1) → 0` by compactness and the a.s. non-return of `Ẑ` to the boundary
(`Qset_small`). Paper typo fixed: in the proof of `eqn-last-cond` the inclusion is
`Ê ⊆ {τ̂_u > σ}` (the paper writes `{τ̂_u > σ} ⊂ Ê`).

## Imported premises (new here; each a single classical fact, see docstrings)
* `Imported.StrongMarkovHit` — strong Markov property of BM at the bounded hitting time
  `min(T, inf{U ≥ b})` (Mörters–Peres Thm 2.16; Kallenberg Thm 13.11).
* `Imported.GamblersRuin` — `P(U hits b before −ζ) = ζ/(b+ζ)` (Revuz–Yor II.3.8).
* `Imported.WedgeExit` — harmonic measure of a wedge (Burkholder 1977; Bañuelos–Smits 1997).
* `Imported.QuadSurvivalLower` — `P(Z stays in z + quadrant for time 1) ≳ 1 ∧ z₁ ∧ z₂` when
  `z₁ ∨ z₂ ≥ a` (Bañuelos–Smits 1997; the paper's `eqn-last-markov0'`).
Plus (through `E_bound`) the existing `ReflectionMarkov`, `CorrBMDecomp`, `IndepTimeEval`.
The Markov property of `Ẑ` is the hypothesis `IsQuadSM` on the law (not an `Imported` premise).

## Not done: Lemma `prop-bm-uniform`
Its content is (a) the identification, for both `Ẑ` and `Ẑ^{u,v}`, of the regular conditional
law of the pre-`τ̂_{u_δ}` path given `(τ̂_{u_δ}, V̂(τ̂_{u_δ})) = (t,v')` with
`P_t^{u_δ,v'}` (a last-exit decomposition: `τ̂` is not a stopping time), and (b) weak continuity
of `(t,u,v) ↦ P_t^{u,v}`. (b) is a classical-continuity premise; (a) is the paper's own step and
needs a genuine proof (e.g. discretize `τ̂` on a grid `t_k`, apply the simple Markov property of
`Ẑ` at `t_k` together with the disintegration of `Ẑ|_{[0,t_k]}` given `Ẑ(t_k)` by `P_{t_k}^z`,
and pass to the limit with (b)); this infrastructure is not formalized here.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace GMS
namespace FK2

open BML

/-- Continuous paths `ℝ → ℝ²` (compact-open topology, Borel σ-algebra). Only `t ≥ 0` matters. -/
abbrev PathL := C(ℝ, ℝ × ℝ)

/-! ## Deterministic facts about `lastHit` for a general horizon -/

lemma lastHit_nonneg' (f : ℝ → ℝ) (u H : ℝ) : 0 ≤ lastHit f u H :=
  Real.sInf_nonneg fun _ ht => ht.1

lemma lastHit_le_self (f : ℝ → ℝ) (u : ℝ) {H : ℝ} (hH : 0 ≤ H) : lastHit f u H ≤ H :=
  (lastHit_le_iff hH le_rfl).2 fun _ h1 h2 => absurd h2 (not_le.2 h1)

/-- If `f(0) < u` and `f` is continuous, the last-hit time is positive. -/
lemma lastHit_pos {g : ℝ → ℝ} (hg : Continuous g) {u H : ℝ} (h0 : g 0 < u) (hH : 0 < H) :
    0 < lastHit g u H := by
  by_contra hle
  push Not at hle
  have hle0 : lastHit g u H ≤ 0 := hle
  have hright := (lastHit_le_iff le_rfl hH.le).1 hle0
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have : u ≤ g 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hH] with s hs
    exact (hright s hs.1 hs.2.le).le
  linarith

/-- At a last-hit time in `(0,H)`, a continuous path is at the level. -/
lemma lastHit_valT {g : ℝ → ℝ} (hg : Continuous g) {u H : ℝ} (h0 : 0 < lastHit g u H)
    (h1 : lastHit g u H < H) : g (lastHit g u H) = u := by
  set τ := lastHit g u H with hτ
  have hright : ∀ s, τ < s → s ≤ H → u < g s := (lastHit_le_iff h0.le h1.le).1 le_rfl
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hg) τ hlt
    set t' := max (τ - ε / 2) 0
    have ht'0 : 0 ≤ t' := le_max_right _ _
    have ht'τ : t' < τ := max_lt (by linarith) h0
    have : τ ≤ t' := by
      refine (lastHit_le_iff ht'0 (by linarith)).2 fun s hs hs1 => ?_
      rcases le_or_gt s τ with hsτ | hsτ
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_left (τ - ε / 2) 0]
      · exact hright s hsτ hs1
    linarith
  · have hlim : Tendsto g (𝓝[>] τ) (𝓝 (g τ)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with s hs
    exact (hright s hs.1 hs.2.le).le

lemma eq_of_le_iff_Icc {a b H : ℝ} (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H)
    (h : ∀ t ∈ Icc 0 H, a ≤ t ↔ b ≤ t) : a = b :=
  le_antisymm ((h b hb).2 le_rfl) ((h a ha).1 le_rfl)

/-- Shifting the path at a time `σ` before the last hit shifts the last hit. -/
lemma lastHit_shift {g : ℝ → ℝ} {u T σ d : ℝ} (hσ0 : 0 ≤ σ) (hσL : σ ≤ lastHit g u T)
    (hT : 0 ≤ T) :
    lastHit (fun t => g (σ + max t 0) - d) (u - d) (T - σ) = lastHit g u T - σ := by
  set L := lastHit g u T
  have hLT : L ≤ T := lastHit_le_self g u hT
  have hH : 0 ≤ T - σ := by linarith
  set M := lastHit (fun t => g (σ + max t 0) - d) (u - d) (T - σ)
  have hM0 : 0 ≤ M := lastHit_nonneg' _ _ _
  have hMH : M ≤ T - σ := lastHit_le_self _ _ hH
  apply le_antisymm
  · refine (lastHit_le_iff (by linarith) (by linarith)).2 fun s hs hsT => ?_
    have h1 := (lastHit_le_iff (lastHit_nonneg' g u T) hLT).1 le_rfl (σ + s) (by linarith)
      (by linarith)
    have hs0 : max s 0 = s := max_eq_left (by linarith)
    simp only [hs0]
    linarith
  · have hright := (lastHit_le_iff hM0 hMH).1 le_rfl
    have : L ≤ σ + M := by
      refine (lastHit_le_iff (by linarith) (by linarith)).2 fun s hs hsT => ?_
      have := hright (s - σ) (by linarith) (by linarith)
      have hs0 : max (s - σ) 0 = s - σ := max_eq_left (by linarith)
      simp only [hs0, add_sub_cancel] at this
      linarith
    linarith

/-- Brownian time scaling of the last hit. -/
lemma lastHit_time_scale (f : ℝ → ℝ) (c : ℝ) {H : ℝ} (hH : 0 < H) :
    lastHit f c H = H * lastHit (fun s => f (H * s)) c 1 := by
  set L' := lastHit (fun s => f (H * s)) c 1
  have hL'0 : 0 ≤ L' := lastHit_nonneg' _ _ _
  have hL'1 : L' ≤ 1 := lastHit_le_self _ _ zero_le_one
  refine eq_of_le_iff_Icc ⟨lastHit_nonneg' _ _ _, lastHit_le_self _ _ hH.le⟩
    ⟨by positivity, by nlinarith⟩ fun t ht => ?_
  rw [lastHit_le_iff ht.1 ht.2]
  have hiff : H * L' ≤ t ↔ L' ≤ t / H := by rw [le_div_iff₀ hH, mul_comm]
  rw [hiff, lastHit_le_iff (div_nonneg ht.1 hH.le) ((div_le_one hH).2 ht.2)]
  constructor
  · intro h s hs hs1
    exact h (H * s) (by rw [div_lt_iff₀ hH] at hs; linarith) (by nlinarith)
  · intro h s hs hsH
    have := h (s / H) ((div_lt_div_iff_of_pos_right hH).2 hs) ((div_le_one hH).2 hsH)
    rwa [mul_div_cancel₀ _ hH.ne'] at this

/-! ## First-entrance times -/

/-- `σ_F(T)`: the first `t ∈ [0,T]` with `f(t) ∈ F`, or `T` if there is none. -/
def bm3_hitT (F : Set (ℝ × ℝ)) (T : ℝ) (f : ℝ → ℝ × ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ t ≤ T ∧ (f t ∈ F ∨ t = T)}

lemma hitT_bdd (F : Set (ℝ × ℝ)) (T : ℝ) (f : ℝ → ℝ × ℝ) :
    BddBelow {t | 0 ≤ t ∧ t ≤ T ∧ (f t ∈ F ∨ t = T)} := ⟨0, fun _ ht => ht.1⟩

lemma hitT_nonneg (F : Set (ℝ × ℝ)) (T : ℝ) (f : ℝ → ℝ × ℝ) : 0 ≤ bm3_hitT F T f :=
  Real.sInf_nonneg fun _ ht => ht.1

lemma hitT_le {F : Set (ℝ × ℝ)} {T : ℝ} {f : ℝ → ℝ × ℝ} {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (h : f t ∈ F ∨ t = T) : bm3_hitT F T f ≤ t :=
  csInf_le (hitT_bdd F T f) ⟨ht0, htT, h⟩

lemma hitT_le_T {F : Set (ℝ × ℝ)} {T : ℝ} (f : ℝ → ℝ × ℝ) (hT : 0 ≤ T) : bm3_hitT F T f ≤ T :=
  hitT_le hT le_rfl (Or.inr rfl)

lemma hitT_mem {F : Set (ℝ × ℝ)} (hF : IsClosed F) {T : ℝ} {f : ℝ → ℝ × ℝ} (hf : Continuous f)
    (hT : 0 ≤ T) : bm3_hitT F T f ∈ {t | 0 ≤ t ∧ t ≤ T ∧ (f t ∈ F ∨ t = T)} := by
  refine IsClosed.csInf_mem ?_ ⟨T, hT, le_rfl, Or.inr rfl⟩ (hitT_bdd F T f)
  exact (isClosed_le (continuous_const (y := (0:ℝ))) continuous_id).inter
    ((isClosed_le continuous_id (continuous_const (y := T))).inter
      ((hF.preimage hf).union (isClosed_eq continuous_id (continuous_const (y := T)))))

lemma not_mem_of_lt_hitT {F : Set (ℝ × ℝ)} {T : ℝ} {f : ℝ → ℝ × ℝ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < bm3_hitT F T f) (hT : t ≤ T) : f t ∉ F := fun h =>
  absurd (hitT_le ht0 hT (Or.inl h)) (not_le.2 ht)

/-- At an entrance time `σ < T` into a closed set the path is in the set, and if `f(0) ∉ F` then
`σ > 0`. -/
lemma hitT_pos {F : Set (ℝ × ℝ)} (hF : IsClosed F) {T : ℝ} {f : ℝ → ℝ × ℝ} (hf : Continuous f)
    (hT : 0 < T) (h0 : f 0 ∉ F) : 0 < bm3_hitT F T f := by
  obtain ⟨h1, _, h3⟩ := hitT_mem hF hf hT.le
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    rcases h3 with h3 | h3
    · rw [← h] at h3; exact h0 h3
    · rw [← h] at h3; exact hT.ne h3

/-- For `F = {z : b ≤ z.1}`, `f(0).1 < b` and `σ < T`: `f(σ).1 = b`. -/
lemma hitT_val_fst {b T : ℝ} {f : ℝ → ℝ × ℝ} (hf : Continuous f) (hT : 0 < T) (h0 : (f 0).1 < b)
    (hσ : bm3_hitT {z | b ≤ z.1} T f < T) : (f (bm3_hitT {z | b ≤ z.1} T f)).1 = b := by
  have hF : IsClosed {z : ℝ × ℝ | b ≤ z.1} := isClosed_le continuous_const continuous_fst
  set σ := bm3_hitT {z : ℝ × ℝ | b ≤ z.1} T f
  obtain ⟨_, _, h3⟩ := hitT_mem hF hf hT.le
  have hmem : b ≤ (f σ).1 := by
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd h3 hσ.ne
  have hpos : 0 < σ := hitT_pos hF hf hT (by simpa using h0)
  refine le_antisymm ?_ hmem
  have hlim : Tendsto (fun t => (f t).1) (𝓝[<] σ) (𝓝 (f σ).1) :=
    (continuous_fst.comp hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
  have := not_mem_of_lt_hitT ht.1.le ht.2 (by linarith [ht.2])
  simp only [mem_ofPred_eq, not_le] at this
  exact this.le

/-! ## Path operations: stopping and shifting -/

/-- `stopR s w = w(· ∧ s)`. -/
def stopRC : C(ℝ × PathL, PathL) :=
  ContinuousMap.curry ⟨fun q : (ℝ × PathL) × ℝ => q.1.2 (min q.2 q.1.1), by fun_prop⟩

/-- `shiftR s w = w(s + (· ∨ 0)) − w(s)`. -/
def shiftRC : C(ℝ × PathL, PathL) :=
  ContinuousMap.curry ⟨fun q : (ℝ × PathL) × ℝ => q.1.2 (q.1.1 + max q.2 0) - q.1.2 q.1.1,
    by fun_prop⟩

def stopR (s : ℝ) (w : PathL) : PathL := stopRC (s, w)
def shiftR (s : ℝ) (w : PathL) : PathL := shiftRC (s, w)

@[simp] lemma stopR_apply (s : ℝ) (w : PathL) (t : ℝ) : stopR s w t = w (min t s) := rfl
@[simp] lemma shiftR_apply (s : ℝ) (w : PathL) (t : ℝ) :
    shiftR s w t = w (s + max t 0) - w s := rfl

lemma continuous_stopR : Continuous fun q : ℝ × PathL => stopR q.1 q.2 := stopRC.continuous
lemma continuous_shiftR : Continuous fun q : ℝ × PathL => shiftR q.1 q.2 := shiftRC.continuous

/-! ## The events -/

/-- `E_{c,y}^{ε₁,ε₂}(H)`: the last hit `τ_c(H)` of level `c` by the first coordinate before time
`H` lies in `[H − ε₁², H)`, and the second coordinate at that time is in `[y − ε₂, y + ε₂]`.
(The window is half-open at `H`: with our convention `τ_c(H) = H` when `U(H) ≤ c`, which is the
paper's `τ = 0` case.) -/
def Eset (c y ε₁ ε₂ H : ℝ) : Set PathL :=
  {w | lastHit (fun t => (w t).1) c H ∈ Ico (H - ε₁ ^ 2) H ∧
    (w (lastHit (fun t => (w t).1) c H)).2 ∈ Icc (y - ε₂) (y + ε₂)}

/-- `H_c^ζ(H)`: `U ≥ −ζ` on `[0, τ_c(H)]` or `V ≥ −ζ` on `[0, τ_c(H)]`. -/
def Hset (c ζ H : ℝ) : Set PathL :=
  {w | (∀ t, 0 ≤ t → t ≤ lastHit (fun t => (w t).1) c H → -ζ ≤ (w t).1) ∨
    (∀ t, 0 ≤ t → t ≤ lastHit (fun t => (w t).1) c H → -ζ ≤ (w t).2)}

/-- `G^z(H)`: `U ≥ −z₁` and `V ≥ −z₂` on `[0,H]`. -/
def Gset (z : ℝ × ℝ) (H : ℝ) : Set PathL :=
  {w | ∀ t, 0 ≤ t → t ≤ H → -z.1 ≤ (w t).1 ∧ -z.2 ≤ (w t).2}

/-! ## Measurability -/

lemma lastHit_of_neg (f : ℝ → ℝ) (u : ℝ) {H : ℝ} (hH : H < 0) : lastHit f u H = 0 := by
  unfold lastHit
  have : {t | 0 ≤ t ∧ t ≤ H ∧ ∀ s, t < s → s ≤ H → u < f s} = (∅ : Set ℝ) := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  rw [this, Real.sInf_empty]

lemma lastHit_le_max (f : ℝ → ℝ) (u H : ℝ) : lastHit f u H ≤ max H 0 := by
  rcases lt_or_ge H 0 with h | h
  · rw [lastHit_of_neg f u h]; exact le_max_right _ _
  · exact (lastHit_le_self f u h).trans (le_max_left _ _)

lemma isClosed_exists_mem {F : Set (ℝ × ℝ)} (hF : IsClosed F) (K : Set ℝ) (hK : IsCompact K) :
    IsClosed {w : PathL | ∃ t ∈ K, w t ∈ F} := by
  have : {w : PathL | ∃ t ∈ K, w t ∈ F} = {w : PathL | MapsTo w K Fᶜ}ᶜ := by
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, MapsTo, not_forall, not_not, exists_prop]
  rw [this]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK hF.isOpen_compl).isClosed_compl

lemma measurable_hitT {F : Set (ℝ × ℝ)} (hF : IsClosed F) {T : ℝ} (hT : 0 ≤ T) :
    Measurable fun w : PathL => bm3_hitT F T w := by
  refine measurable_of_Iic fun x => ?_
  rcases lt_or_ge x 0 with hx | hx
  · convert MeasurableSet.empty
    ext w
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hx (hitT_nonneg _ _ _)
  rcases le_or_gt T x with hx1 | hx1
  · convert MeasurableSet.univ
    ext w
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    exact (hitT_le_T _ hT).trans hx1
  have hset : (fun w : PathL => bm3_hitT F T w) ⁻¹' Iic x = {w : PathL | ∃ t ∈ Icc 0 x, w t ∈ F} := by
    ext w
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨h1, _, h3⟩ := hitT_mem hF w.continuous hT
      rcases h3 with h3 | h3
      · exact ⟨_, ⟨h1, h⟩, h3⟩
      · exfalso; linarith
    · rintro ⟨t, ht, htF⟩
      exact (hitT_le ht.1 (by linarith [ht.2]) (Or.inl htF)).trans ht.2
  rw [hset]
  exact (isClosed_exists_mem hF _ isCompact_Icc).measurableSet

lemma isOpen_Bset (a : ℝ) :
    IsOpen {q : ℝ × ℝ × PathL | ∀ s, a ≤ s → s ≤ q.2.1 → q.1 < (q.2.2 s).1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨c₀, H₀, w₀⟩ hq
  simp only [mem_ofPred_eq] at hq
  rcases lt_or_ge H₀ a with hHa | hHa
  · have hopen : IsOpen {q : ℝ × ℝ × PathL | q.2.1 < a} :=
      isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds hHa) fun q hq' s hs hsH => ?_
    exact absurd (lt_of_le_of_lt hsH hq') (not_lt.2 hs)
  -- a margin to the right of `H₀`
  have hcont : Continuous fun s => (w₀ s).1 := continuous_fst.comp w₀.continuous
  have hev : ∀ᶠ s in 𝓝 H₀, c₀ < (w₀ s).1 :=
    (isOpen_lt continuous_const hcont).mem_nhds (hq H₀ hHa le_rfl)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set K := Icc a (H₀ + δ / 2)
  have hK : ∀ s ∈ K, c₀ < (w₀ s).1 := by
    intro s hs
    rcases le_or_gt s H₀ with h | h
    · exact hq s hs.1 h
    · refine hball ?_
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2]
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := K)
    ⟨a, le_rfl, by linarith⟩ hcont.continuousOn
  set m := (w₀ s₀).1
  have hm : c₀ < m := hK s₀ hs₀
  set η := (m - c₀) / 2
  have hη : 0 < η := by simp only [η]; linarith
  set N : Set (ℝ × ℝ × PathL) := {q | q.1 < c₀ + η} ∩ {q | q.2.1 < H₀ + δ / 2} ∩
    {q | MapsTo q.2.2 K {z | c₀ + η < z.1}}
  have hN : IsOpen N := by
    refine ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)).inter ?_
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
      (isOpen_lt continuous_const continuous_fst)).preimage (continuous_snd.comp continuous_snd)
  have hqN : (c₀, H₀, w₀) ∈ N := by
    refine ⟨⟨by simp only [mem_ofPred_eq]; linarith, by simp only [mem_ofPred_eq]; linarith⟩, ?_⟩
    intro s hs
    have := hmin hs
    simp only [mem_ofPred_eq] at this ⊢
    simp only [η]
    linarith
  refine Filter.mem_of_superset (hN.mem_nhds hqN) fun q hq' s hs hsH => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq'
  simp only [mem_ofPred_eq] at h1 h2
  have := h3 ⟨hs, by linarith⟩
  simp only [mem_ofPred_eq] at this
  linarith

lemma measurable_lastHit3 :
    Measurable fun q : ℝ × ℝ × PathL => lastHit (fun s => (q.2.2 s).1) q.1 q.2.1 := by
  refine measurable_of_Iic fun x => ?_
  rcases lt_or_ge x 0 with hx | hx
  · convert MeasurableSet.empty
    ext q
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hx (lastHit_nonneg' _ _ _)
  have hset : (fun q : ℝ × ℝ × PathL => lastHit (fun s => (q.2.2 s).1) q.1 q.2.1) ⁻¹' Iic x =
      {q : ℝ × ℝ × PathL | q.2.1 ≤ x} ∪ ({q | x < q.2.1} ∩
        ⋂ n : ℕ, {q : ℝ × ℝ × PathL | ∀ s, x + 1 / ((n : ℝ) + 1) ≤ s → s ≤ q.2.1 →
          q.1 < (q.2.2 s).1}) := by
    ext ⟨c, H, w⟩
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      rcases le_or_gt H x with hH | hH
      · exact Or.inl hH
      · refine Or.inr ⟨hH, fun n s hs hsH => ?_⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact (lastHit_le_iff hx hH.le).1 h s (by linarith) hsH
    · rintro (hH | ⟨hH, h⟩)
      · exact (lastHit_le_max _ _ _).trans (max_le hH hx)
      · refine (lastHit_le_iff hx hH.le).2 fun s hs hsH => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
        exact h n s (by linarith) hsH
  rw [hset]
  refine (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).union
    ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      (MeasurableSet.iInter fun n => (isOpen_Bset _).measurableSet))

lemma measurable_eval_PathL : Measurable fun q : PathL × ℝ => q.1 q.2 :=
  (by fun_prop : Continuous fun q : PathL × ℝ => q.1 q.2).measurable

/-- `E_{c,y}^{ε₁,ε₂}(H)` is jointly measurable in `(c, y, H, w)`. -/
lemma measurableSet_Eset4 (ε₁ ε₂ : ℝ) :
    MeasurableSet {q : ℝ × ℝ × ℝ × PathL | q.2.2.2 ∈ Eset q.1 q.2.1 ε₁ ε₂ q.2.2.1} := by
  set L : ℝ × ℝ × ℝ × PathL → ℝ := fun q => lastHit (fun t => (q.2.2.2 t).1) q.1 q.2.2.1
  have hL : Measurable L := measurable_lastHit3.comp
    (measurable_fst.prodMk ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hval : Measurable fun q : ℝ × ℝ × ℝ × PathL => (q.2.2.2 (L q)).2 :=
    measurable_snd.comp (measurable_eval_PathL.comp
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk hL))
  have hH : Measurable fun q : ℝ × ℝ × ℝ × PathL => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable fun q : ℝ × ℝ × ℝ × PathL => q.2.1 := measurable_fst.comp measurable_snd
  show MeasurableSet {q | L q ∈ Ico (q.2.2.1 - ε₁ ^ 2) q.2.2.1 ∧
    (q.2.2.2 (L q)).2 ∈ Icc (q.2.1 - ε₂) (q.2.1 + ε₂)}
  simp only [mem_Ico, mem_Icc, ofPred_and]
  exact ((measurableSet_le (hH.sub measurable_const) hL).inter (measurableSet_lt hL hH)).inter
    ((measurableSet_le (hy.sub measurable_const) hval).inter
      (measurableSet_le hval (hy.add measurable_const)))

lemma measurableSet_Eset (c y ε₁ ε₂ H : ℝ) : MeasurableSet (Eset c y ε₁ ε₂ H) :=
  (measurableSet_Eset4 ε₁ ε₂).preimage (f := fun w : PathL => ((c, y, H, w) : ℝ × ℝ × ℝ × PathL))
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

lemma isClosed_Gset (z : ℝ × ℝ) (H : ℝ) : IsClosed (Gset z H) := by
  have : Gset z H = ⋂ t ∈ Icc 0 H, {w : PathL | -z.1 ≤ (w t).1 ∧ -z.2 ≤ (w t).2} := by
    ext w; simp [Gset, and_imp]
  rw [this]
  refine isClosed_biInter fun t _ => ?_
  have hc : Continuous fun w : PathL => w t := continuous_eval_const t
  exact (isClosed_le continuous_const hc.fst).inter (isClosed_le continuous_const hc.snd)

/-! ## Analytic estimates for the last-hit density -/

lemma gauss_Icc_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} :
    gaussianReal m v (Icc a b) ≤ ENNReal.ofReal ((b - a) * (√(2 * π * v))⁻¹) := by
  rw [gaussianReal_apply m hv]
  calc ∫⁻ x in Icc a b, gaussianPDF m v x
      ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal ((√(2 * π * v))⁻¹) := by
        refine lintegral_mono fun x => ?_
        rw [gaussianPDF_def]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal_def]
        have h1 : rexp (-(x - m) ^ 2 / (2 * v)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (x - m) ^ 2 / (2 * v) := by positivity
          rw [neg_div]; linarith
        have h2 : 0 ≤ (√(2 * π * v))⁻¹ := by positivity
        nlinarith
    _ = ENNReal.ofReal ((√(2 * π * v))⁻¹) * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ = ENNReal.ofReal ((b - a) * (√(2 * π * v))⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : rexp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le hx ?_
  linarith [Real.add_one_le_exp x]

/-- The joint density of `(τ, V(τ))` integrated over an interval of length `w` is at most
`w / (π √(2π) s c₀²) · (1−t)^{−1/2}`. -/
lemma density_bound {c₀ s w t : ℝ} (hc₀ : 0 < c₀) (hs : 0 < s) (hw : 0 ≤ w) (ht0 : 0 < t)
    (ht1 : t < 1) :
    lastHitDensity c₀ t * (w * (√(2 * π * (s ^ 2 * t)))⁻¹) ≤
      w / (π * √(2 * π) * s * c₀ ^ 2) * (√(1 - t))⁻¹ := by
  unfold lastHitDensity
  have h1t : 0 < 1 - t := by linarith
  have hst : √(t * (1 - t)) = √t * √(1 - t) := Real.sqrt_mul ht0.le _
  have hs2 : √(2 * π * (s ^ 2 * t)) = √(2 * π) * s * √t := by
    rw [show 2 * π * (s ^ 2 * t) = (2 * π) * s ^ 2 * t by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have hexp : rexp (-c₀ ^ 2 / (2 * t)) ≤ 2 * t / c₀ ^ 2 := by
    have hx : 0 < c₀ ^ 2 / (2 * t) := by positivity
    have := exp_neg_le_inv hx
    rw [neg_div]
    calc rexp (-(c₀ ^ 2 / (2 * t))) ≤ 1 / (c₀ ^ 2 / (2 * t)) := this
      _ = 2 * t / c₀ ^ 2 := by field_simp
  rw [hst, hs2]
  have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hst0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hs10 : 0 < √(1 - t) := Real.sqrt_pos.2 h1t
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hE : 0 ≤ rexp (-c₀ ^ 2 / (2 * t)) := (Real.exp_pos _).le
  -- rewrite both sides as `A * exp` and `A * (2t/c₀²)`
  have hL : rexp (-c₀ ^ 2 / (2 * t)) / (2 * π * (√t * √(1 - t))) *
      (w * (√(2 * π) * s * √t)⁻¹) =
      (w / (2 * π * √(2 * π) * s * t * √(1 - t))) * rexp (-c₀ ^ 2 / (2 * t)) := by
    have hD : (2 * π * (√t * √(1 - t))) * (√(2 * π) * s * √t) =
        2 * π * √(2 * π) * s * t * √(1 - t) := by
      linear_combination (2 * π * √(2 * π) * s * √(1 - t)) * hsq
    rw [← hD]
    field_simp
  have hR : w / (π * √(2 * π) * s * c₀ ^ 2) * (√(1 - t))⁻¹ =
      (w / (2 * π * √(2 * π) * s * t * √(1 - t))) * (2 * t / c₀ ^ 2) := by
    field_simp
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

lemma lintegral_inv_sqrt_le {K x y : ℝ} (hK : 0 ≤ K) (hxy : x ≤ y) (hy : y < 1) :
    ∫⁻ t in Ioc x y, ENNReal.ofReal (K * (√(1 - t))⁻¹) ≤ ENNReal.ofReal (2 * K * √(1 - x)) := by
  have hcont : ContinuousOn (fun t => K * (√(1 - t))⁻¹) (Icc x y) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    exact (Real.sqrt_pos.2 (by linarith [ht.2])).ne'
  have hint : IntegrableOn (fun t => K * (√(1 - t))⁻¹) (Ioc x y) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t _ => by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le hxy]
  have hderiv : ∀ t ∈ Ioo x y, HasDerivAt (fun t => -(2 * K) * √(1 - t))
      (K * (√(1 - t))⁻¹) t := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 := (((hasDerivAt_id t).const_sub 1).sqrt h1.ne').const_mul (-(2 * K))
    simp only [id] at h2
    convert h2 using 1
    have hs : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (by fun_prop) hderiv ((hcont.intervalIntegrable_of_Icc hxy))]
  have : 0 ≤ √(1 - y) := Real.sqrt_nonneg _
  nlinarith

/-! ## Correlated Brownian motion as a random continuous path -/

/-- `Z : Ω → C(ℝ,ℝ²)` is (a measurable continuous version of) the correlated Brownian motion of
`eqn-bm-cov`: a.s. `Z(t) = Lmap(B₀(α t⁺), B₁(t⁺))` for all `t`, for four independent standard
Brownian motions `B` (the same construction as `Zlimit`, `α = 1 − 2p`). In particular `Z(t) = 0`
for `t ≤ 0`. -/
def IsCorrBM {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : unitInterval)
    (Z : Ω → PathL) : Prop :=
  Measurable Z ∧ ∃ B : Fin 4 → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (B i) P) ∧
    iIndepFun (fun i ω => fun t => B i t ω) P ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ, Z ω t = Lmap (B 0 (Sheffield.alpha (p : ℝ) * t).toNNReal ω, B 1 t.toNNReal ω)

lemma IsCorrBM.ae_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}
    {Z : Ω → PathL} (hZ : IsCorrBM P p Z) : ∀ᵐ ω ∂P, Z ω 0 = 0 := by
  obtain ⟨_, B, hB, _, hrep⟩ := hZ
  filter_upwards [hrep, (hB 0).eval_zero_ae_eq_zero, (hB 1).eval_zero_ae_eq_zero] with ω h h0 h1
  rw [h 0]
  simp [h0, h1, Lmap]

/-- The rescaled motions `Bᵢ^{(H)}(t) = H^{−1/2} Bᵢ(Ht)`. -/
def Bsc {Ω : Type} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (H : ℝ) : Fin 4 → ℝ≥0 → Ω → ℝ :=
  fun i t ω => (√(H.toNNReal : ℝ))⁻¹ * B i (H.toNNReal * t) ω

lemma Bsc_bm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Fin 4 → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) {H : ℝ} (hH : 0 < H) : ∀ i, IsBrownianReal (Bsc B H i) P :=
  fun i => (hB i).smul (by simpa using hH)

lemma Bsc_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Fin 4 → ℝ≥0 → Ω → ℝ}
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (H : ℝ) :
    iIndepFun (fun i ω => fun t => Bsc B H i t ω) P :=
  hind.comp (fun _ f t => (√(H.toNNReal : ℝ))⁻¹ * f (H.toNNReal * t))
    (fun _ => measurable_scalePath _ _)

/-- **Brownian scaling**: a.s., `Z^{(H)}(s) = H^{−1/2} Z(Hs)` on `[0,1]`, where `Z^{(H)}` is GMS's
`Zlimit` built from `Bsc B H`. -/
lemma Zlimit_Bsc {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {B : Fin 4 → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (p : unitInterval) {Z : Ω → PathL}
    (hrep : ∀ᵐ ω ∂P, ∀ t : ℝ, Z ω t =
      Lmap (B 0 (Sheffield.alpha (p : ℝ) * t).toNNReal ω, B 1 t.toNNReal ω)) {H : ℝ}
    (hH : 0 < H) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Zlimit (Bsc B H) p 1 ω (incl01 (at01 s)) = (√H)⁻¹ • Z ω (H * s) := by
  filter_upwards [Sheffield.Proved.BM.ae_bmRaw_continuous P (Bsc B H) (Bsc_bm hB hH)
    (Sheffield.alpha p) 1, hrep] with ω h1 h2 s hs0 hs1
  simp only [Zlimit, LmapC, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [Sheffield.Proved.BM.bmLimitPath_eq_bmRaw _ _ _ ω h1]
  have e : ((incl01 (at01 s) : Set.Icc (-1 : ℝ) 1) : ℝ) = s := at01_val hs0 hs1
  have hα : 0 ≤ Sheffield.alpha p := le_max_right _ _
  simp only [Sheffield.Proved.BM.bmRaw, e, if_pos hs0, Bsc]
  rw [h2 (H * s), ← Real.toNNReal_mul hH.le, ← Real.toNNReal_mul hH.le,
    Real.coe_toNNReal _ hH.le]
  simp only [Lmap, Prod.smul_mk, smul_eq_mul]
  ext <;> simp only <;> ring_nf

/-- The constant of `E_bound`. -/
def KE (p : unitInterval) (b : ℝ) : ℝ :=
  4 * √2 * sigU p ^ 2 / (π * √(2 * π) * sV p * b ^ 2)

lemma final_ineq {σ s c b w r ε₁ ε₂ : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hb : 0 < b) (hbc : b ≤ c)
    (hr : 0 < r) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hw : w = 2 * ε₂ / r) :
    2 * (w / (π * √(2 * π) * s * (c / r / σ) ^ 2)) * (√2 * ε₁ / r) ≤
      4 * √2 * σ ^ 2 / (π * √(2 * π) * s * b ^ 2) * ε₁ * ε₂ := by
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h1 : 2 * (w / (π * √(2 * π) * s * (c / r / σ) ^ 2)) * (√2 * ε₁ / r) =
      4 * √2 * σ ^ 2 / (π * √(2 * π) * s * c ^ 2) * ε₁ * ε₂ := by
    rw [hw]; field_simp; norm_num
  rw [h1]
  have hcb : b ^ 2 ≤ c ^ 2 := by nlinarith
  have : 4 * √2 * σ ^ 2 / (π * √(2 * π) * s * c ^ 2) ≤
      4 * √2 * σ ^ 2 / (π * √(2 * π) * s * b ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hcb (by positivity)
  have hε : 0 < ε₁ * ε₂ := mul_pos hε₁ hε₂
  nlinarith

/-- **The estimate `eqn-last-uncond-E`** (from `prop-Z-last-hit` and Brownian scaling): for every
`b > 0` there is `K₀` such that for every correlated Brownian motion `Z`, every horizon `H > 0`,
level `c ≥ b`, `y ∈ ℝ` and `ε₁, ε₂ > 0`, `P(E_{c,y}^{ε₁,ε₂}(H)) ≤ K₀ ε₁ ε₂`. -/
theorem E_bound (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
    (hE : Imported.IndepTimeEval) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {b : ℝ} (hb : 0 < b) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
      IsCorrBM P p Z → ∀ c y ε₁ ε₂ H : ℝ, b ≤ c → 0 < ε₁ → 0 < ε₂ → 0 < H →
        P (Z ⁻¹' Eset c y ε₁ ε₂ H) ≤ ENNReal.ofReal (KE p b * ε₁ * ε₂) := by
  intro Ω _ P _ Z hZ c y ε₁ ε₂ H hbc hε₁ hε₂ hH
  have hZ0 := hZ.ae_zero
  obtain ⟨_, B, hB, hind, hrep⟩ := hZ
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  set r := √H with hr_def
  have hr : 0 < r := Real.sqrt_pos.2 hH
  have hσ : 0 < sigU p := Real.sqrt_pos.mpr (by linarith)
  have hsV : 0 < sV p := Real.sqrt_pos.mpr (by
    have : 0 < 1 - 2 * (p : ℝ) := by linarith
    have : 0 < 2 * (1 - (p : ℝ)) := by linarith
    positivity)
  have hBs := Bsc_bm hB hH
  have hinds := Bsc_indep hind H
  have hsc := Zlimit_Bsc P hB p hrep hH
  set c' := c / r with hc'_def
  have hc' : 0 < c' := div_pos hc hr
  set Zl : Ω → ℝ → ℝ × ℝ := fun ω s => Zlimit (Bsc B H) p 1 ω (incl01 (at01 s))
  set τ' : Ω → ℝ := fun ω => lastHit (fun s => (Zl ω s).1) c' 1
  set I' := Icc ((y - ε₂) / r) ((y + ε₂) / r)
  set a₀ := max (1 - 2 * ε₁ ^ 2 / H) 0
  set x : ℕ → ℝ := fun n => max a₀ (1 / ((n : ℝ) + 2))
  set y' : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  set A : ℕ → Set Ω := fun n => {ω | τ' ω ∈ Ioc (x n) (y' n) ∧ (Zl ω (τ' ω)).2 ∈ I'}
  have he : 0 < ε₁ ^ 2 / H := by positivity
  -- Step 1: inclusion
  have hsub : Z ⁻¹' Eset c y ε₁ ε₂ H ≤ᵐ[P] ⋃ n, A n := by
    filter_upwards [hsc, hZ0] with ω hω h0 hmem
    obtain ⟨⟨hL1, hL2⟩, hval⟩ := hmem
    have hτ : lastHit (fun t => (Z ω t).1) c H = H * τ' ω := by
      rw [lastHit_time_scale _ _ hH]
      congr 1
      refine lastHit_congr_scale hr fun s h0 h1 => ?_
      show ((Z ω) (H * s)).1 = r * (Zlimit (Bsc B H) p 1 ω (incl01 (at01 s))).1
      rw [hω s h0.le h1]
      simp only [Prod.smul_fst, smul_eq_mul, ← hr_def]
      field_simp
    have hpos : 0 < lastHit (fun t => (Z ω t).1) c H :=
      lastHit_pos (g := fun t => (Z ω t).1) (continuous_fst.comp (Z ω).continuous)
        (by simp only [h0]; simpa using hc) hH
    rw [hτ] at hL1 hL2 hpos hval
    have hτ0 : 0 < τ' ω := pos_of_mul_pos_right hpos hH.le
    have hτ1 : τ' ω < 1 := by nlinarith
    have hτa : 1 - ε₁ ^ 2 / H ≤ τ' ω := by
      have e : 1 - ε₁ ^ 2 / H = (H - ε₁ ^ 2) / H := by field_simp
      rw [e, div_le_iff₀ hH, mul_comm]; exact hL1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hτ0 (sub_pos.2 hτ1))
    have hn2 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hm1 := min_le_left (τ' ω) (1 - τ' ω)
    have hm2 := min_le_right (τ' ω) (1 - τ' ω)
    have e2 : 2 * ε₁ ^ 2 / H = 2 * (ε₁ ^ 2 / H) := by ring
    have hxa : a₀ < τ' ω := max_lt (by linarith) hτ0
    have hx' : x n < τ' ω := max_lt hxa (by linarith)
    have hy' : τ' ω ≤ y' n := by simp only [y']; linarith
    refine mem_iUnion.2 ⟨n, ⟨hx', hy'⟩, ?_⟩
    have hv := hω (τ' ω) hτ0.le hτ1.le
    have hv2 : (Zl ω (τ' ω)).2 = r⁻¹ * (Z ω (H * τ' ω)).2 := by
      show (Zlimit (Bsc B H) p 1 ω (incl01 (at01 (τ' ω)))).2 = _
      rw [hv]; rfl
    rw [hv2]
    obtain ⟨hv1, hv1'⟩ := hval
    constructor
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hv1 (by positivity)
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hv1' (by positivity)
  -- Step 2: monotone union
  have hmono : Monotone A := by
    intro n m hnm ω ⟨⟨h1, h2⟩, h3⟩
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have e1 : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine ⟨⟨lt_of_le_of_lt (max_le_max le_rfl e1) h1, h2.trans (by simp only [y']; linarith)⟩, h3⟩
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  -- Step 3: each term
  have hxpos : 0 < x n := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hy1 : y' n < 1 := by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [y']; linarith
  by_cases hxy : x n ≤ y' n
  swap
  · have : A n = ∅ := by
      ext ω; simp only [A, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h1 _; exact hxy (h1.1.le.trans h1.2)
    rw [this, measure_empty]; exact bot_le
  have hZL := Z_last_hit hR hD hE P (Bsc B H) hBs hinds p hp0 hp hc' hxpos hxy hy1
    (measurableSet_Icc (a := (y - ε₂) / r) (b := (y + ε₂) / r))
  simp only at hZL
  show P {ω | τ' ω ∈ Ioc (x n) (y' n) ∧ (Zl ω (τ' ω)).2 ∈ I'} ≤ _
  rw [hZL]
  set w := (y + ε₂) / r - (y - ε₂) / r
  have hw : w = 2 * ε₂ / r := by simp only [w]; field_simp; ring
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set c₀ := c' / sigU p
  have hc₀ : 0 < c₀ := div_pos hc' hσ
  set Kc := w / (π * √(2 * π) * sV p * c₀ ^ 2)
  have hKc : 0 ≤ Kc := by positivity
  calc ∫⁻ t in Ioc (x n) (y' n), ENNReal.ofReal (lastHitDensity (c' / sigU p) t) *
        gaussianReal (aOne p * c') (sV p ^ 2 * t).toNNReal I'
      ≤ ∫⁻ t in Ioc (x n) (y' n), ENNReal.ofReal (Kc * (√(1 - t))⁻¹) := by
        refine setLIntegral_mono (by fun_prop) fun t ht => ?_
        have ht0 : 0 < t := hxpos.trans ht.1
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hy1
        have hv : (sV p ^ 2 * t).toNNReal ≠ 0 := by
          simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
        have hg := gauss_Icc_le (aOne p * c') hv (a := (y - ε₂) / r) (b := (y + ε₂) / r)
        rw [Real.coe_toNNReal _ (by positivity)] at hg
        calc ENNReal.ofReal (lastHitDensity (c' / sigU p) t) *
              gaussianReal (aOne p * c') (sV p ^ 2 * t).toNNReal I'
            ≤ ENNReal.ofReal (lastHitDensity c₀ t) *
                ENNReal.ofReal (w * (√(2 * π * (sV p ^ 2 * t)))⁻¹) := by gcongr
          _ = ENNReal.ofReal (lastHitDensity c₀ t * (w * (√(2 * π * (sV p ^ 2 * t)))⁻¹)) := by
              exact (ENNReal.ofReal_mul (by unfold lastHitDensity; positivity)).symm
          _ ≤ ENNReal.ofReal (Kc * (√(1 - t))⁻¹) :=
              ENNReal.ofReal_le_ofReal (density_bound hc₀ hsV hw0 ht0 ht1)
    _ ≤ ENNReal.ofReal (2 * Kc * √(1 - x n)) := lintegral_inv_sqrt_le hKc hxy hy1
    _ ≤ ENNReal.ofReal (KE p b * ε₁ * ε₂) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : √(1 - x n) ≤ √2 * ε₁ / r := by
          have hle : 1 - x n ≤ (√2 * ε₁ / r) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hr_def, Real.sq_sqrt hH.le]
            have : 1 - 2 * ε₁ ^ 2 / H ≤ x n := (le_max_left _ _).trans (le_max_left _ _)
            have e2 : 2 * ε₁ ^ 2 / H = 2 * ε₁ ^ 2 / H := rfl
            linarith
          calc √(1 - x n) ≤ √((√2 * ε₁ / r) ^ 2) := Real.sqrt_le_sqrt hle
            _ = √2 * ε₁ / r := Real.sqrt_sq (by positivity)
        calc 2 * Kc * √(1 - x n) ≤ 2 * Kc * (√2 * ε₁ / r) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ KE p b * ε₁ * ε₂ := final_ineq hσ hsV hb hbc hr hε₁ hε₂ hw

/-! ## Lemma `prop-last-unconditioned` -/

namespace Imported

/-- **Strong Markov property of Brownian motion at a bounded hitting time** (classical; e.g.
Mörters–Peres, *Brownian Motion*, Thm. 2.16; Kallenberg, *Foundations of Modern Probability*,
Thm. 13.11; Revuz–Yor, Ch. III, Thm. 3.7). Let `Z` be the correlated Brownian motion of
`eqn-bm-cov` (a linear image of a planar Brownian motion), `b ∈ ℝ`, `T > 0`, and
`σ = min(T, inf{t ≥ 0 : U(t) ≥ b})` (`bm3_hitT {z | b ≤ z.1} T`), a bounded stopping time. Then the
post-`σ` process `Z(σ + ·) − Z(σ)` is again a correlated Brownian motion of the same law, and it is
independent of the `F_σ`-measurable pair `(σ, Z(· ∧ σ))`. -/
def StrongMarkovHit : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (p : unitInterval)
    (Z : Ω → PathL), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → IsCorrBM P p Z → ∀ b T : ℝ, 0 < T →
      IsCorrBM P p (fun ω => shiftR (bm3_hitT {z | b ≤ z.1} T (Z ω)) (Z ω)) ∧
      IndepFun (fun ω => (bm3_hitT {z | b ≤ z.1} T (Z ω), stopR (bm3_hitT {z | b ≤ z.1} T (Z ω)) (Z ω)))
        (fun ω => shiftR (bm3_hitT {z | b ≤ z.1} T (Z ω)) (Z ω)) P

/-- **Gambler's ruin for Brownian motion** (classical; e.g. Revuz–Yor, *Continuous Martingales
and Brownian Motion*, Ch. II, Prop. 3.8; or optional stopping for the martingale `U(· ∧ σ)`): for a
(scaled) linear Brownian motion `U` from `0` and `b, ζ > 0`, the probability that `U` reaches `b`
before `−ζ` is `ζ/(b + ζ)`. Stated for the first coordinate `U` of the correlated Brownian motion
and a finite horizon (which can only decrease the probability). -/
def GamblersRuin : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (p : unitInterval)
    (Z : Ω → PathL), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → IsCorrBM P p Z → ∀ b ζ T : ℝ, 0 < b →
      0 < ζ → 0 < T →
        P {ω | ∃ t ∈ Icc 0 T, b ≤ (Z ω t).1 ∧ ∀ s ∈ Icc 0 t, -ζ ≤ (Z ω s).1} ≤
          ENNReal.ofReal (ζ / (b + ζ))

/-- **Harmonic measure of a wedge** (classical; for a planar Brownian motion started at a point of
argument `φ` in the wedge `{0 < arg < α}`, `α < 2π`, the probability of leaving through the ray
`{arg = α}` is `φ/α`, since `arg` is harmonic and bounded there; e.g. Burkholder, *Exit times of
Brownian motion, harmonic majorization, and Hardy spaces*, Adv. Math. 26 (1977); Bañuelos–Smits,
*Brownian motion in cones*, PTRF 108 (1997); Port–Stone, *Brownian Motion and Classical Potential
Theory*). Applied, after the linear change of coordinates making `Z` a standard planar Brownian
motion, to the quarter-plane `{U < b, V > −ζ}` (a wedge of angle `< π` with vertex `(b, −ζ)`; the
starting point `0` has angle `O(ζ/b)` from the side `{V = −ζ}`): there is `K = K(p)` such that the
probability that `U` reaches `b` before `V` reaches `−ζ` is at most `K ζ / b`. -/
def WedgeExit : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∃ K : ℝ, 0 < K ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
      IsCorrBM P p Z → ∀ b ζ T : ℝ, 0 < b → 0 < ζ → 0 < T →
        P {ω | ∃ t ∈ Icc 0 T, b ≤ (Z ω t).1 ∧ ∀ s ∈ Icc 0 t, -ζ ≤ (Z ω s).2} ≤
          ENNReal.ofReal (K * ζ / b)

end Imported

/-- The post-`σ` path of a path in `E` is in the shifted `E` (deterministic). -/
lemma post_mem_Eset {f : PathL} {u v ε₁ ε₂ T σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσL : σ ≤ lastHit (fun t => (f t).1) u T) (hT : 0 ≤ T) (hE : f ∈ Eset u v ε₁ ε₂ T) :
    shiftR σ f ∈ Eset (u - (f σ).1) (v - (f σ).2) ε₁ ε₂ (T - σ) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hE
  have hl := lastHit_shift (g := fun t => (f t).1) (d := (f σ).1) hσ0 hσL hT
  have hl' : lastHit (fun t => (shiftR σ f t).1) (u - (f σ).1) (T - σ) =
      lastHit (fun t => (f t).1) u T - σ := by
    rw [← hl]; rfl
  refine ⟨?_, ?_⟩
  · rw [hl']; constructor <;> linarith
  · rw [hl', shiftR_apply, max_eq_left (by linarith), add_sub_cancel]
    simp only [Prod.snd_sub]
    constructor <;> linarith

/-- The constant of Lemma `prop-last-unconditioned`. -/
def KLU (p : unitInterval) (b Kw : ℝ) : ℝ := KE p b * (1 + Kw) / b

/-- **Lemma `prop-last-unconditioned`** (with `H_b^ζ(T)` read as `H_u^ζ(T)`, the window
`[T − ε₁², T)`, and `v ∈ ℝ`). For `b > 0` there is `K` such that for every correlated Brownian
motion `Z`, every `T > 0`, `u ≥ 2b`, `v ∈ ℝ` and `ε₁, ε₂, ζ > 0`,
`P(E_{u,v}^{ε₁,ε₂}(T) ∩ H_u^ζ(T)) ≤ K ε₁ ε₂ ζ`. -/
theorem last_unconditioned (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
    (hE : Imported.IndepTimeEval) (hSM : Imported.StrongMarkovHit) (hGR : Imported.GamblersRuin)
    (hW : Imported.WedgeExit) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → PathL), IsCorrBM P p Z → ∀ T u v ε₁ ε₂ ζ : ℝ, 0 < T → 2 * b ≤ u → 0 < ε₁ →
        0 < ε₂ → 0 < ζ →
          P (Z ⁻¹' (Eset u v ε₁ ε₂ T ∩ Hset u ζ T)) ≤ ENNReal.ofReal (K * ε₁ * ε₂ * ζ) := by
  obtain ⟨Kw, hKw, hWb⟩ := hW p hp0 hp
  have hKE : 0 < KE p b := by
    have hσ : 0 < sigU p := Real.sqrt_pos.mpr (by linarith)
    have hsV : 0 < sV p := Real.sqrt_pos.mpr (by
      have : 0 < 1 - 2 * (p : ℝ) := by linarith
      have : 0 < 2 * (1 - (p : ℝ)) := by linarith
      positivity)
    unfold KE; positivity
  refine ⟨KLU p b Kw, by unfold KLU; positivity, ?_⟩
  intro Ω _ P _ Z hZ T u v ε₁ ε₂ ζ hT hu hε₁ hε₂ hζ
  set Fb : Set (ℝ × ℝ) := {z | b ≤ z.1}
  have hFb : IsClosed Fb := isClosed_le (continuous_const : Continuous fun _ : ℝ × ℝ => b)
    continuous_fst
  set σ : Ω → ℝ := fun ω => bm3_hitT Fb T (Z ω)
  set X : Ω → ℝ × PathL := fun ω => (σ ω, stopR (σ ω) (Z ω))
  set Y : Ω → PathL := fun ω => shiftR (σ ω) (Z ω)
  obtain ⟨hY, hXY⟩ := hSM P p Z hp0 hp hZ b T hT
  have hσm : Measurable σ := (measurable_hitT hFb hT.le).comp hZ.1
  have hXm : Measurable X := hσm.prodMk (continuous_stopR.measurable.comp (hσm.prodMk hZ.1))
  have hYm : Measurable Y := hY.1
  set Htil : Set PathL := {g | (∀ t, 0 ≤ t → -ζ ≤ (g t).1) ∨ (∀ t, 0 ≤ t → -ζ ≤ (g t).2)}
  have hHtil : IsClosed Htil := by
    have h1 : IsClosed {g : PathL | ∀ t, 0 ≤ t → -ζ ≤ (g t).1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_eval_const t).fst)
    have h2 : IsClosed {g : PathL | ∀ t, 0 ≤ t → -ζ ≤ (g t).2} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_eval_const t).snd)
    exact h1.union h2
  set D : Set (ℝ × PathL) := {x | x.1 < T ∧ x.2 ∈ Htil}
  have hDm : MeasurableSet D :=
    (measurableSet_lt measurable_fst measurable_const).inter
      (hHtil.measurableSet.preimage measurable_snd)
  set S : Set ((ℝ × PathL) × PathL) :=
    {q | q.1 ∈ D ∧ q.2 ∈ Eset (u - b) (v - (q.1.2 T).2) ε₁ ε₂ (T - q.1.1)}
  have hS : MeasurableSet S := by
    have hmap : Measurable fun q : (ℝ × PathL) × PathL =>
        ((u - b, v - (q.1.2 T).2, T - q.1.1, q.2) : ℝ × ℝ × ℝ × PathL) := by
      refine measurable_const.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_snd))
      · exact measurable_const.sub (((continuous_eval_const T).snd.measurable).comp
          (measurable_snd.comp measurable_fst))
      · exact measurable_const.sub (measurable_fst.comp measurable_fst)
    exact (hDm.preimage measurable_fst).inter ((measurableSet_Eset4 ε₁ ε₂).preimage hmap)
  -- the deterministic inclusion
  have hsub : Z ⁻¹' (Eset u v ε₁ ε₂ T ∩ Hset u ζ T) ≤ᵐ[P] (fun ω => (X ω, Y ω)) ⁻¹' S := by
    filter_upwards [hZ.ae_zero] with ω h0 ⟨hEω, hHω⟩
    set f := Z ω
    have hu0 : 0 < u := by linarith
    have hf1 : Continuous fun t => (f t).1 := continuous_fst.comp f.continuous
    have hL0 : 0 < lastHit (fun t => (f t).1) u T :=
      lastHit_pos (g := fun t => (f t).1) hf1 (by simp only [f, h0]; simpa using hu0) hT
    have hLT : lastHit (fun t => (f t).1) u T < T := hEω.1.2
    have hfL : (f (lastHit (fun t => (f t).1) u T)).1 = u := lastHit_valT hf1 hL0 hLT
    have hσL : σ ω ≤ lastHit (fun t => (f t).1) u T :=
      hitT_le hL0.le hLT.le (Or.inl (by show b ≤ _; rw [hfL]; linarith))
    have hσT : σ ω < T := lt_of_le_of_lt hσL hLT
    have hfσ : (f (σ ω)).1 = b :=
      hitT_val_fst f.continuous hT (by simp only [f, h0]; simpa using hb) hσT
    have hσ0 : 0 ≤ σ ω := hitT_nonneg _ _ _
    refine ⟨⟨hσT, ?_⟩, ?_⟩
    · rcases hHω with h | h
      · exact Or.inl fun t ht => by
          rw [stopR_apply]
          exact h _ (le_min ht hσ0) ((min_le_right _ _).trans hσL)
      · exact Or.inr fun t ht => by
          rw [stopR_apply]
          exact h _ (le_min ht hσ0) ((min_le_right _ _).trans hσL)
    · have := post_mem_Eset hσ0 hσL hT.le hEω
      rw [hfσ] at this
      show Y ω ∈ Eset (u - b) (v - (stopR (σ ω) f T).2) ε₁ ε₂ (T - σ ω)
      rw [stopR_apply, min_eq_right hσT.le]
      exact this
  -- the strong Markov property (independence) and Fubini
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hXY
  have hsec : ∀ x : ℝ × PathL, (P.map Y) (Prod.mk x ⁻¹' S) ≤
      D.indicator (fun _ => ENNReal.ofReal (KE p b * ε₁ * ε₂)) x := by
    intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      have hsx : Prod.mk x ⁻¹' S = Eset (u - b) (v - (x.2 T).2) ε₁ ε₂ (T - x.1) := by
        ext w; simp only [S, mem_preimage, mem_ofPred_eq, hx, true_and]
      rw [hsx, Measure.map_apply hYm (measurableSet_Eset _ _ _ _ _)]
      exact E_bound hR hD hE hp0 hp hb P Y hY _ _ _ _ _ (by linarith) hε₁ hε₂
          (by linarith [hx.1])
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' S = ∅ := by
        ext w; simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx h.1
      rw [this, measure_empty]
  have hXD : P (X ⁻¹' D) ≤ ENNReal.ofReal ((1 + Kw) * ζ / b) := by
    have hsub2 : X ⁻¹' D ⊆
        {ω | ∃ t ∈ Icc 0 T, b ≤ (Z ω t).1 ∧ ∀ s ∈ Icc 0 t, -ζ ≤ (Z ω s).1} ∪
        {ω | ∃ t ∈ Icc 0 T, b ≤ (Z ω t).1 ∧ ∀ s ∈ Icc 0 t, -ζ ≤ (Z ω s).2} := by
      rintro ω ⟨hσT, hH⟩
      have hσ0 : 0 ≤ σ ω := hitT_nonneg _ _ _
      have hmem : b ≤ (Z ω (σ ω)).1 := by
        obtain ⟨_, _, h3⟩ := hitT_mem hFb (Z ω).continuous hT.le
        rcases h3 with h3 | h3
        · exact h3
        · exact absurd h3 (ne_of_lt hσT)
      rcases hH with h | h
      · refine Or.inl ⟨σ ω, ⟨hσ0, hσT.le⟩, hmem, fun s hs => ?_⟩
        have := h s hs.1
        rwa [stopR_apply, min_eq_left hs.2] at this
      · refine Or.inr ⟨σ ω, ⟨hσ0, hσT.le⟩, hmem, fun s hs => ?_⟩
        have := h s hs.1
        rwa [stopR_apply, min_eq_left hs.2] at this
    calc P (X ⁻¹' D) ≤ _ := measure_mono hsub2
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ζ / (b + ζ)) + ENNReal.ofReal (Kw * ζ / b) :=
          add_le_add (hGR P p Z hp0 hp hZ b ζ T hb hζ hT) (hWb P Z hZ b ζ T hb hζ hT)
      _ = ENNReal.ofReal (ζ / (b + ζ) + Kw * ζ / b) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal ((1 + Kw) * ζ / b) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ζ / (b + ζ) ≤ ζ / b := div_le_div_of_nonneg_left hζ.le hb (by linarith)
          have e : (1 + Kw) * ζ / b = ζ / b + Kw * ζ / b := by ring
          linarith
  calc P (Z ⁻¹' (Eset u v ε₁ ε₂ T ∩ Hset u ζ T))
      ≤ P ((fun ω => (X ω, Y ω)) ⁻¹' S) := measure_mono_ae hsub
    _ = (P.map fun ω => (X ω, Y ω)) S := (Measure.map_apply (hXm.prodMk hYm) hS).symm
    _ = ∫⁻ x, (P.map Y) (Prod.mk x ⁻¹' S) ∂(P.map X) := by rw [hprod, Measure.prod_apply hS]
    _ ≤ ∫⁻ x, D.indicator (fun _ => ENNReal.ofReal (KE p b * ε₁ * ε₂)) x ∂(P.map X) :=
        lintegral_mono hsec
    _ = ENNReal.ofReal (KE p b * ε₁ * ε₂) * P (X ⁻¹' D) := by
        rw [lintegral_indicator_const hDm, Measure.map_apply hXm hDm]
    _ ≤ ENNReal.ofReal (KE p b * ε₁ * ε₂) * ENNReal.ofReal ((1 + Kw) * ζ / b) := by gcongr
    _ = ENNReal.ofReal (KLU p b Kw * ε₁ * ε₂ * ζ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold KLU; ring

/-! ## Lemma `prop-bm-last-cond` -/

/-- `at01` as a continuous map. -/
def at01C : C(ℝ, Set.Icc (0 : ℝ) 1) := ⟨at01, by unfold at01; exact continuous_projIcc⟩

/-- A path on `[0,1]` as a path on `ℝ`, constant on `(−∞,0]` and on `[1,∞)`. -/
def ext01 (f : PathU) : PathL := f.comp at01C

@[simp] lemma ext01_apply (f : PathU) (t : ℝ) : ext01 f t = f (at01 t) := rfl

lemma continuous_ext01 : Continuous ext01 :=
  show Continuous fun f : PathU => f.comp at01C from ContinuousMap.continuous_precomp _

/-- The first entrance time of `Ẑ` into `F` before time `1` (or `1`). -/
def sigF (F : Set (ℝ × ℝ)) (f : PathU) : ℝ := bm3_hitT F 1 (ext01 f)

lemma measurable_sigF {F : Set (ℝ × ℝ)} (hF : IsClosed F) : Measurable (sigF F) :=
  (measurable_hitT hF zero_le_one).comp continuous_ext01.measurable

/-- `ρ` is the law of the correlated Brownian motion `Z` (law `P⁰ = P ∘ Z⁻¹`) conditioned to stay
in the first quadrant for one unit of time (Shimura's process, `[GMS, §3.1]`), in the following
form:
* a probability law on `C([0,1],ℝ²)`, with `Ẑ(0) = 0` and a.s. `Ẑ(t) ∈ (0,∞)²` for all
  `t ∈ (0,1]` (Ẑ does not return to the boundary of the quadrant after time `0`, [Shimura §3]);
* **strong Markov property** at the first entrance time `σ = σ_F` (capped at `1`) of every closed
  set `F ∌ 0` (`[GMS, Lemma 3.1]`, `[Shimura, §3]`): the regular conditional law of the post-`σ`
  increment `Ẑ(σ + ·) − Ẑ(σ)` (on `[0, 1−σ]`, frozen afterwards) given `F_σ` is the law of
  `Z|_{[0,1−σ]}` conditioned on `G^{Ẑ(σ)}(1−σ) = {Z ≥ −Ẑ(σ) on [0,1−σ]}`. It is stated as the
  disintegration identity, for Borel sets `S` of `(σ, Ẑ(σ), post-σ path)`. -/
def IsQuadSM {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → PathL) (ρ : Measure PathU) :
    Prop :=
  IsProbabilityMeasure ρ ∧
  (∀ᵐ f ∂ρ, f (at01 0) = 0 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2) ∧
  ∀ F : Set (ℝ × ℝ), IsClosed F → (0 : ℝ × ℝ) ∉ F →
    ∀ S : Set ((ℝ × (ℝ × ℝ)) × PathL), MeasurableSet S →
      ρ {f | ((sigF F f, ext01 f (sigF F f)), shiftR (sigF F f) (ext01 f)) ∈ S} =
        ∫⁻ f, (P[|Z ⁻¹' Gset (ext01 f (sigF F f)) (1 - sigF F f)])
          {ω | ((sigF F f, ext01 f (sigF F f)), stopR (1 - sigF F f) (Z ω)) ∈ S} ∂ρ

namespace Imported

/-- **Survival lower bound for Brownian motion in a quadrant** (classical cone estimate; e.g.
Bañuelos–Smits, *Brownian motion in cones*, PTRF 108 (1997), Thm. 1.3 and §2, or the explicit
Dirichlet heat kernel of a wedge, Shimura 1985 §3 / DeBlassie 1987; equivalently, for a point at
distance `≥ a` from the corner, comparison with the half-plane, where the reflection principle
gives `P(min_{[0,1]} W > −x) ≍ x ∧ 1`). For the correlated Brownian motion `Z` and `a > 0` there
is `c > 0` such that for `z ∈ [0,∞)²` with `z₁ ∨ z₂ ≥ a`,
`P(U ≥ −z₁, V ≥ −z₂ on [0,1]) ≥ c (1 ∧ z₁ ∧ z₂)` (the paper's `eqn-last-markov0'`). -/
def QuadSurvivalLower : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
      IsCorrBM P p Z → ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 → a ≤ max z.1 z.2 →
        ENNReal.ofReal (c * min 1 (min z.1 z.2)) ≤ P (Z ⁻¹' Gset z 1)

end Imported

lemma lastHit_congr_on {f g : ℝ → ℝ} {u H : ℝ} (h : ∀ s, 0 < s → s ≤ H → f s = g s) :
    lastHit f u H = lastHit g u H := by
  unfold lastHit
  congr 1
  ext t
  simp only [mem_ofPred_eq]
  refine and_congr_right fun ht0 => and_congr_right fun _ => forall_congr' fun s =>
    imp_congr_right fun hts => imp_congr_right fun hs1 => ?_
  rw [h s (by linarith) hs1]

lemma stopR_mem_Eset {w : PathL} {c y ε₁ ε₂ H : ℝ} (hH : 0 ≤ H) :
    stopR H w ∈ Eset c y ε₁ ε₂ H ↔ w ∈ Eset c y ε₁ ε₂ H := by
  have hl : lastHit (fun t => (stopR H w t).1) c H = lastHit (fun t => (w t).1) c H :=
    lastHit_congr_on fun s _ hs => by rw [stopR_apply, min_eq_left hs]
  have hv : stopR H w (lastHit (fun t => (w t).1) c H) = w (lastHit (fun t => (w t).1) c H) := by
    rw [stopR_apply, min_eq_left (lastHit_le_self _ _ hH)]
  simp only [Eset, mem_ofPred_eq, hl, hv]

/-- The conditional-kernel estimate `eqn-last-markov` of the proof. -/
lemma kernel_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → PathL}
    (hZm : Measurable Z) {KA cG bA a : ℝ} (hcG : 0 < cG)
    (hA : ∀ T u v ε₁ ε₂ ζ : ℝ, 0 < T → 2 * bA ≤ u → 0 < ε₁ → 0 < ε₂ → 0 < ζ →
      P (Z ⁻¹' (Eset u v ε₁ ε₂ T ∩ Hset u ζ T)) ≤ ENNReal.ofReal (KA * ε₁ * ε₂ * ζ))
    (hG : ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 → a ≤ max z.1 z.2 →
      ENNReal.ofReal (cG * min 1 (min z.1 z.2)) ≤ P (Z ⁻¹' Gset z 1))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {z : ℝ × ℝ} (hz1 : 0 < z.1) (hz2 : 0 < z.2)
    (hza : a ≤ max z.1 z.2) (hzm : min z.1 z.2 ≤ 1) {u v ε₁ ε₂ : ℝ} (hu : 2 * bA ≤ u - z.1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (P[|Z ⁻¹' Gset z (1 - s)]) {ω | stopR (1 - s) (Z ω) ∈ Eset (u - z.1) (v - z.2) ε₁ ε₂ (1 - s)}
      ≤ ENNReal.ofReal (KA / cG * ε₁ * ε₂) := by
  have hH : 0 < 1 - s := by linarith
  set ζ' := min z.1 z.2
  have hζ' : 0 < ζ' := lt_min hz1 hz2
  rw [cond_apply ((isClosed_Gset _ _).measurableSet.preimage hZm)]
  have hset : {ω | stopR (1 - s) (Z ω) ∈ Eset (u - z.1) (v - z.2) ε₁ ε₂ (1 - s)} =
      Z ⁻¹' Eset (u - z.1) (v - z.2) ε₁ ε₂ (1 - s) := by
    ext ω; exact stopR_mem_Eset hH.le
  rw [hset]
  have hsub : Z ⁻¹' Gset z (1 - s) ∩ Z ⁻¹' Eset (u - z.1) (v - z.2) ε₁ ε₂ (1 - s) ⊆
      Z ⁻¹' (Eset (u - z.1) (v - z.2) ε₁ ε₂ (1 - s) ∩ Hset (u - z.1) ζ' (1 - s)) := by
    rintro ω ⟨hG', hE'⟩
    refine ⟨hE', ?_⟩
    have hLH := lastHit_le_self (fun t => (Z ω t).1) (u - z.1) hH.le
    rcases min_choice z.1 z.2 with h | h
    · refine Or.inl fun t ht0 htL => ?_
      rw [show ζ' = z.1 from h]
      exact (hG' t ht0 (htL.trans hLH)).1
    · refine Or.inr fun t ht0 htL => ?_
      rw [show ζ' = z.2 from h]
      exact (hG' t ht0 (htL.trans hLH)).2
  have hnum := (measure_mono hsub).trans (hA (1 - s) (u - z.1) (v - z.2) ε₁ ε₂ ζ' hH hu hε₁ hε₂ hζ')
  have hden : ENNReal.ofReal (cG * ζ') ≤ P (Z ⁻¹' Gset z (1 - s)) := by
    have h1 := hG z hz1.le hz2.le hza
    rw [min_eq_right hzm] at h1
    refine h1.trans (measure_mono fun ω hω t ht0 ht1 => hω t ht0 (by linarith))
  calc (P (Z ⁻¹' Gset z (1 - s)))⁻¹ *
        P (Z ⁻¹' Gset z (1 - s) ∩ Z ⁻¹' Eset (u - z.1) (v - z.2) ε₁ ε₂ (1 - s))
      ≤ (ENNReal.ofReal (cG * ζ'))⁻¹ * ENNReal.ofReal (KA * ε₁ * ε₂ * ζ') :=
        mul_le_mul' (ENNReal.inv_le_inv.2 hden) hnum
    _ = ENNReal.ofReal ((cG * ζ')⁻¹ * (KA * ε₁ * ε₂ * ζ')) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (KA / cG * ε₁ * ε₂) := by
        congr 1; field_simp

/-- The good set of `(σ, Ẑ(σ), post-σ path)` on which the kernel estimate applies. -/
def Sgood (a bA u v ε₁ ε₂ : ℝ) : Set ((ℝ × (ℝ × ℝ)) × PathL) :=
  {q | q.1.1 < 1 ∧ 0 < q.1.2.1 ∧ 0 < q.1.2.2 ∧ a ≤ max q.1.2.1 q.1.2.2 ∧
    min q.1.2.1 q.1.2.2 ≤ 1 ∧ 2 * bA ≤ u - q.1.2.1 ∧
    q.2 ∈ Eset (u - q.1.2.1) (v - q.1.2.2) ε₁ ε₂ (1 - q.1.1)}

lemma measurableSet_Sgood (a bA u v ε₁ ε₂ : ℝ) : MeasurableSet (Sgood a bA u v ε₁ ε₂) := by
  have hs : Measurable fun q : (ℝ × (ℝ × ℝ)) × PathL => q.1.1 := measurable_fst.comp measurable_fst
  have hz1 : Measurable fun q : (ℝ × (ℝ × ℝ)) × PathL => q.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hz2 : Measurable fun q : (ℝ × (ℝ × ℝ)) × PathL => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hmap : Measurable fun q : (ℝ × (ℝ × ℝ)) × PathL =>
      ((u - q.1.2.1, v - q.1.2.2, 1 - q.1.1, q.2) : ℝ × ℝ × ℝ × PathL) :=
    (measurable_const.sub hz1).prodMk ((measurable_const.sub hz2).prodMk
      ((measurable_const.sub hs).prodMk measurable_snd))
  have hE := (measurableSet_Eset4 ε₁ ε₂).preimage hmap
  simp only [Sgood, ofPred_and]
  exact (measurableSet_lt hs measurable_const).inter
    ((measurableSet_lt measurable_const hz1).inter
    ((measurableSet_lt measurable_const hz2).inter
    ((measurableSet_le measurable_const (hz1.max hz2)).inter
    ((measurableSet_le (hz1.min hz2) measurable_const).inter
    ((measurableSet_le measurable_const (measurable_const.sub hz1)).inter hE)))))

/-- The strong Markov property and the kernel estimate: `P̂((σ, Ẑ(σ), post) ∈ S_good) ≤
(K_A/c_G) ε₁ ε₂ · P̂(σ < 1)`. -/
lemma sm_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → PathL}
    (hZm : Measurable Z) {ρ : Measure PathU} (hρ : IsQuadSM P Z ρ) {F : Set (ℝ × ℝ)}
    (hF : IsClosed F) (h0F : (0 : ℝ × ℝ) ∉ F) {KA cG bA a : ℝ} (hcG : 0 < cG)
    (hA : ∀ T u v ε₁ ε₂ ζ : ℝ, 0 < T → 2 * bA ≤ u → 0 < ε₁ → 0 < ε₂ → 0 < ζ →
      P (Z ⁻¹' (Eset u v ε₁ ε₂ T ∩ Hset u ζ T)) ≤ ENNReal.ofReal (KA * ε₁ * ε₂ * ζ))
    (hG : ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 → a ≤ max z.1 z.2 →
      ENNReal.ofReal (cG * min 1 (min z.1 z.2)) ≤ P (Z ⁻¹' Gset z 1))
    {u v ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ρ {f | ((sigF F f, ext01 f (sigF F f)), shiftR (sigF F f) (ext01 f)) ∈
        Sgood a bA u v ε₁ ε₂} ≤
      ENNReal.ofReal (KA / cG * ε₁ * ε₂) * ρ {f | sigF F f < 1} := by
  rw [hρ.2.2 F hF h0F _ (measurableSet_Sgood _ _ _ _ _ _)]
  have hm : MeasurableSet {f : PathU | sigF F f < 1} :=
    measurableSet_lt (measurable_sigF hF) measurable_const
  rw [← lintegral_indicator_const hm]
  refine lintegral_mono fun f => ?_
  set s := sigF F f
  set z := ext01 f s
  by_cases hq : s < 1 ∧ 0 < z.1 ∧ 0 < z.2 ∧ a ≤ max z.1 z.2 ∧ min z.1 z.2 ≤ 1 ∧
    2 * bA ≤ u - z.1
  · obtain ⟨hs1, hz1, hz2, hza, hzm, hu⟩ := hq
    rw [indicator_of_mem (show f ∈ {f : PathU | sigF F f < 1} from hs1)]
    have hset : {ω | ((s, z), stopR (1 - s) (Z ω)) ∈ Sgood a bA u v ε₁ ε₂} =
        {ω | stopR (1 - s) (Z ω) ∈ Eset (u - z.1) (v - z.2) ε₁ ε₂ (1 - s)} := by
      ext ω
      simp only [Sgood, mem_ofPred_eq, hs1, hz1, hz2, hza, hzm, hu, true_and]
    rw [hset]
    exact kernel_bound hZm hcG hA hG (hitT_nonneg _ _ _) hs1 hz1 hz2 hza hzm hu hε₁ hε₂
  · have hset : {ω | ((s, z), stopR (1 - s) (Z ω)) ∈ Sgood a bA u v ε₁ ε₂} = ∅ := by
      ext ω
      simp only [Sgood, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3, h4, h5, h6, _⟩
      exact hq ⟨h1, h2, h3, h4, h5, h6⟩
    rw [hset, measure_empty]
    exact zero_le'

/-- `Ê_{u,v}^{ε₁,ε₂}`: the last hit `τ̂_u` of level `u` by `Û` before time `1` lies in
`[1 − ε₁², 1)` and `V̂(τ̂_u) ∈ [v − ε₂, v + ε₂]`. -/
def Ehat (u v ε₁ ε₂ : ℝ) : Set PathU := ext01 ⁻¹' Eset u v ε₁ ε₂ 1

/-- `F_{u,b}(ζ)`: some `t ∈ [0, τ̂_u]` has `Û(t) ≤ ζ` and `V̂(t) ≥ b`. -/
def Fbad (u b ζ : ℝ) : Set PathU :=
  {f | ∃ t, 0 ≤ t ∧ t ≤ lastHit (fun t => (f (at01 t)).1) u 1 ∧ (f (at01 t)).1 ≤ ζ ∧
    b ≤ (f (at01 t)).2}

/-- Path facts used for both parts: on `Ê` (for a good path), with `L = τ̂_u`. -/
lemma Ehat_facts {f : PathU} {u v ε₁ ε₂ : ℝ} (hu : 0 < u) (h0 : f (at01 0) = 0)
    (hE : f ∈ Ehat u v ε₁ ε₂) :
    0 < lastHit (fun t => (ext01 f t).1) u 1 ∧ lastHit (fun t => (ext01 f t).1) u 1 < 1 ∧
      (ext01 f (lastHit (fun t => (ext01 f t).1) u 1)).1 = u := by
  have hf1 : Continuous fun t => (ext01 f t).1 := continuous_fst.comp (ext01 f).continuous
  have hL0 : 0 < lastHit (fun t => (ext01 f t).1) u 1 :=
    lastHit_pos (g := fun t => (ext01 f t).1) hf1 (by simp only [ext01_apply, h0]; simpa using hu)
      one_pos
  exact ⟨hL0, hE.1.2, lastHit_valT hf1 hL0 hE.1.2⟩

/-- **Lemma `prop-bm-last-cond`, first part (`eqn-last-cond`).** Fix `C > 1`. There is `K` such
that for every quadrant-conditioned law `ρ` of `Ẑ` (`IsQuadSM`), every `u ≥ 1/C`, `v ∈ ℝ` and
`ε₁, ε₂ > 0`: `P̂((τ̂_u, V̂(τ̂_u)) ∈ [1 − ε₁², 1) × [v − ε₂, v + ε₂]) ≤ K ε₁ ε₂`. -/
theorem bm_last_cond (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
    (hE : Imported.IndepTimeEval) (hSM : Imported.StrongMarkovHit) (hGR : Imported.GamblersRuin)
    (hW : Imported.WedgeExit) (hQ : Imported.QuadSurvivalLower) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 1 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → PathL), IsCorrBM P p Z → ∀ ρ : Measure PathU, IsQuadSM P Z ρ →
        ∀ u v ε₁ ε₂ : ℝ, 1 / C ≤ u → 0 < ε₁ → 0 < ε₂ →
          ρ (Ehat u v ε₁ ε₂) ≤ ENNReal.ofReal (K * ε₁ * ε₂) := by
  have hC0 : 0 < C := by linarith
  set a := 1 / (2 * C)
  have ha : 0 < a := by positivity
  obtain ⟨KA, hKA, hLU⟩ := last_unconditioned hR hD hE hSM hGR hW hp0 hp
    (b := 1 / (4 * C)) (by positivity)
  obtain ⟨cG, hcG, hQS⟩ := hQ p hp0 hp a ha
  refine ⟨KA / cG, by positivity, ?_⟩
  intro Ω _ P _ Z hZ ρ hρ u v ε₁ ε₂ hu hε₁ hε₂
  haveI := hρ.1
  set F : Set (ℝ × ℝ) := {z | a ≤ z.1}
  have hF : IsClosed F := isClosed_le (continuous_const : Continuous fun _ : ℝ × ℝ => a)
    continuous_fst
  have h0F : (0 : ℝ × ℝ) ∉ F := by simp only [F, mem_ofPred_eq, Prod.fst_zero, not_le]; exact ha
  have haC : a < 1 / C := by
    simp only [a]; rw [div_lt_div_iff₀ (by positivity) hC0]; linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hsub : Ehat u v ε₁ ε₂ ≤ᵐ[ρ]
      {f | ((sigF F f, ext01 f (sigF F f)), shiftR (sigF F f) (ext01 f)) ∈
        Sgood a (1 / (4 * C)) u v ε₁ ε₂} := by
    filter_upwards [hρ.2.1] with f ⟨h0, hint⟩ hEf
    obtain ⟨hL0, hL1, hLu⟩ := Ehat_facts hu0 h0 hEf
    set w := ext01 f
    have hw0 : w 0 = 0 := h0
    have hσL : sigF F f ≤ lastHit (fun t => (w t).1) u 1 :=
      hitT_le hL0.le hL1.le (Or.inl (by show a ≤ _; rw [hLu]; linarith))
    have hσ1 : sigF F f < 1 := lt_of_le_of_lt hσL hL1
    have hσ0 : 0 < sigF F f := hitT_pos hF w.continuous one_pos (by rw [hw0]; exact h0F)
    have hz1 : (w (sigF F f)).1 = a :=
      hitT_val_fst w.continuous one_pos (by rw [hw0]; exact ha) hσ1
    have hz2 : 0 < (w (sigF F f)).2 := (hint _ hσ0 hσ1.le).2
    have ha1 : a ≤ 1 := by
      simp only [a]; rw [div_le_one (by positivity)]; linarith
    have hm1 : min (w (sigF F f)).1 (w (sigF F f)).2 ≤ 1 := by
      rw [hz1]; exact (min_le_left _ _).trans ha1
    refine ⟨hσ1, by rw [hz1]; exact ha, hz2, by rw [hz1]; exact le_max_left _ _,
      hm1, ?_, post_mem_Eset (hitT_nonneg _ _ _) hσL zero_le_one hEf⟩
    rw [hz1]
    have : 2 * (1 / (4 * C)) = 1 / C - a := by simp only [a]; field_simp; ring
    linarith
  calc ρ (Ehat u v ε₁ ε₂) ≤ _ := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (KA / cG * ε₁ * ε₂) * ρ {f | sigF F f < 1} :=
        sm_bound hZ.1 hρ hF h0F hcG (hLU P Z hZ) (hQS P Z hZ) hε₁ hε₂
    _ ≤ ENNReal.ofReal (KA / cG * ε₁ * ε₂) * 1 := by gcongr; exact prob_le_one
    _ = ENNReal.ofReal (KA / cG * ε₁ * ε₂) := mul_one _

/-- The closed sets `Q_ζ = {∃ t ∈ [0,1] : Û(t) ≤ ζ, V̂(t) ≥ b}`. -/
def Qset (b ζ : ℝ) : Set PathU := ext01 ⁻¹' {w | ∃ t ∈ Icc (0 : ℝ) 1, w t ∈ {z | z.1 ≤ ζ ∧ b ≤ z.2}}

lemma isClosed_F2 (b ζ : ℝ) : IsClosed {z : ℝ × ℝ | z.1 ≤ ζ ∧ b ≤ z.2} :=
  (isClosed_le continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)

lemma measurableSet_Qset (b ζ : ℝ) : MeasurableSet (Qset b ζ) :=
  ((isClosed_exists_mem (isClosed_F2 b ζ) _ isCompact_Icc).preimage continuous_ext01).measurableSet

/-- `P̂(Q_ζ) → 0` as `ζ → 0`: `Ẑ` does not return to the boundary after time `0`. -/
lemma Qset_small {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → PathL}
    {ρ : Measure PathU} (hρ : IsQuadSM P Z ρ) {b : ℝ} (hb : 0 < b) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ρ (Qset b (1 / ((N : ℝ) + 1))) < ENNReal.ofReal η := by
  haveI := hρ.1
  set Q : ℕ → Set PathU := fun n => Qset b (1 / ((n : ℝ) + 1))
  have hanti : Antitone Q := by
    intro n m hnm f hf
    obtain ⟨t, ht, h1, h2⟩ := hf
    refine ⟨t, ht, le_trans h1 ?_, h2⟩
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hnull : ρ (⋂ n, Q n) = 0 := by
    refine measure_mono_null (t := {f | ¬ (f (at01 0) = 0 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2)}) ?_ (ae_iff.1 hρ.2.1)
    intro f hf ⟨h0, hint⟩
    simp only [mem_iInter] at hf
    set K : ℕ → Set ℝ := fun n => {t | t ∈ Icc (0 : ℝ) 1 ∧ (f (at01 t)).1 ≤ 1 / ((n : ℝ) + 1) ∧
      b ≤ (f (at01 t)).2}
    have hc : Continuous fun t => f (at01 t) := (ext01 f).continuous
    have hKc : ∀ n, IsClosed (K n) := fun n =>
      isClosed_Icc.inter ((isClosed_le (continuous_fst.comp hc) continuous_const).inter
        (isClosed_le continuous_const (continuous_snd.comp hc)))
    obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n t ht => ⟨ht.1, ht.2.1.trans (one_div_le_one_div_of_le (by positivity)
        (by push_cast; linarith)), ht.2.2⟩)
      (fun n => by obtain ⟨t, ht, h1, h2⟩ := hf n; exact ⟨t, ht, h1, h2⟩)
      (isCompact_Icc.of_isClosed_subset (hKc 0) fun t ht => ht.1) hKc
    simp only [mem_iInter] at ht
    obtain ⟨⟨ht0, ht1⟩, _, htb⟩ := ht 0
    have hle : (f (at01 t)).1 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact absurd (ht n).2.1 (not_le.2 hn)
    rcases ht0.lt_or_eq with htp | htz
    · exact absurd (hint t htp ht1).1 (not_lt.2 hle)
    · rw [← htz, h0] at htb
      simp at htb
      linarith
  have hlim := tendsto_measure_iInter_atTop (μ := ρ) (fun n => (measurableSet_Qset _ _).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨N, hN⟩

/-- **Lemma `prop-bm-last-cond`, second part (`eqn-last-cond-bad-event`).** Fix `C > 1` and
`b > 0` (the paper has `b ∈ (0, C^{-1})`). For every quadrant-conditioned law `ρ` and `η > 0`
there is `ζ₀ > 0` such that for `ζ ∈ (0, ζ₀]` with `ζ < 1/(2C)`, all `u ≥ 1/C`, `v ∈ ℝ`,
`ε₁, ε₂ > 0`: `P̂(Ê_{u,v}^{ε₁,ε₂} ∩ F_{u,b}(ζ)) ≤ η ε₁ ε₂` (the paper's `ε₁ ε₂ o_ζ(1)`). -/
theorem bm_last_cond_bad (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
    (hE : Imported.IndepTimeEval) (hSM : Imported.StrongMarkovHit) (hGR : Imported.GamblersRuin)
    (hW : Imported.WedgeExit) (hQ : Imported.QuadSurvivalLower) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 1 < C) {b : ℝ} (hb : 0 < b) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → PathL), IsCorrBM P p Z → ∀ ρ : Measure PathU, IsQuadSM P Z ρ →
        ∀ η : ℝ, 0 < η → ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ → ζ < 1 / (2 * C) →
          ∀ u v ε₁ ε₂ : ℝ, 1 / C ≤ u → 0 < ε₁ → 0 < ε₂ →
            ρ (Ehat u v ε₁ ε₂ ∩ Fbad u b ζ) ≤ ENNReal.ofReal (η * ε₁ * ε₂) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨KA, hKA, hLU⟩ := last_unconditioned hR hD hE hSM hGR hW hp0 hp
    (b := 1 / (4 * C)) (by positivity)
  obtain ⟨cG, hcG, hQS⟩ := hQ p hp0 hp b hb
  intro Ω _ P _ Z hZ ρ hρ η hη
  haveI := hρ.1
  set K₂ := KA / cG
  have hK₂ : 0 < K₂ := by positivity
  obtain ⟨N, hN⟩ := Qset_small hρ hb (div_pos hη hK₂)
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun ζ hζ hζN hζC u v ε₁ ε₂ hu hε₁ hε₂ => ?_⟩
  set F : Set (ℝ × ℝ) := {z | z.1 ≤ ζ ∧ b ≤ z.2}
  have hF : IsClosed F := isClosed_F2 b ζ
  have h0F : (0 : ℝ × ℝ) ∉ F := by
    simp only [F, mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, not_and, not_le]; exact fun _ => hb
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hζ1 : ζ ≤ 1 := by
    have : 1 / (2 * C) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hsub : Ehat u v ε₁ ε₂ ∩ Fbad u b ζ ≤ᵐ[ρ]
      {f | ((sigF F f, ext01 f (sigF F f)), shiftR (sigF F f) (ext01 f)) ∈
        Sgood b (1 / (4 * C)) u v ε₁ ε₂} := by
    filter_upwards [hρ.2.1] with f ⟨h0, hint⟩ ⟨hEf, t, ht0, htL, ht1, ht2⟩
    obtain ⟨hL0, hL1, _⟩ := Ehat_facts hu0 h0 hEf
    set w := ext01 f
    have hw0 : w 0 = 0 := h0
    have hσL : sigF F f ≤ lastHit (fun t => (w t).1) u 1 :=
      (hitT_le (F := F) (f := w) ht0 (htL.trans hL1.le) (Or.inl ⟨ht1, ht2⟩)).trans htL
    have hσ1 : sigF F f < 1 := lt_of_le_of_lt hσL hL1
    have hσ0 : 0 < sigF F f := hitT_pos hF w.continuous one_pos (by rw [hw0]; exact h0F)
    have hzF : w (sigF F f) ∈ F := by
      obtain ⟨_, _, h3⟩ := hitT_mem hF w.continuous zero_le_one
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd h3 hσ1.ne
    obtain ⟨hz1ζ, hz2b⟩ := hzF
    have hz1 : 0 < (w (sigF F f)).1 := (hint _ hσ0 hσ1.le).1
    have hz2 : 0 < (w (sigF F f)).2 := (hint _ hσ0 hσ1.le).2
    refine ⟨hσ1, hz1, hz2, hz2b.trans (le_max_right _ _), (min_le_left _ _).trans
      (hz1ζ.trans hζ1), ?_, post_mem_Eset (hitT_nonneg _ _ _) hσL zero_le_one hEf⟩
    have : 2 * (1 / (4 * C)) = 1 / C - 1 / (2 * C) := by field_simp; ring
    linarith
  have hQsub : {f : PathU | sigF F f < 1} ⊆ Qset b (1 / ((N : ℝ) + 1)) := by
    intro f hf
    have hmem := hitT_mem hF (ext01 f).continuous zero_le_one
    obtain ⟨h1, h2, h3⟩ := hmem
    rcases h3 with h3 | h3
    · exact ⟨_, ⟨h1, h2⟩, h3.1.trans hζN, h3.2⟩
    · exact absurd h3 (ne_of_lt hf)
  calc ρ (Ehat u v ε₁ ε₂ ∩ Fbad u b ζ) ≤ _ := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (K₂ * ε₁ * ε₂) * ρ {f | sigF F f < 1} :=
        sm_bound hZ.1 hρ hF h0F hcG (hLU P Z hZ) (hQS P Z hZ) hε₁ hε₂
    _ ≤ ENNReal.ofReal (K₂ * ε₁ * ε₂) * ENNReal.ofReal (η / K₂) :=
        mul_le_mul' le_rfl ((measure_mono hQsub).trans hN.le)
    _ = ENNReal.ofReal (η * ε₁ * ε₂) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

end FK2
end GMS
