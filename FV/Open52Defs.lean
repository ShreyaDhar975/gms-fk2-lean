import FV.ExcExist
import FV.BulkWeight

/-!
# FV §14–15 (`fvf_Core52`): interface definitions for the proof of the bulk integrated bridge
estimate

Source: `source/finite_volume_proof_reviewed.tex` l.4824–5456.

ROUTE (deviation from the paper, documented). The paper passes through the weighted meander
`Q_{α,y}` (eq. `bulk-Q`) and the Markov bridge property of the Brownian meander. We avoid the
meander: in the exterior conditioning of §15 we additionally reveal the first
`j₀ = ⌊(1-t)M⌋` backwards letters of the selected interval (the prefix `x₀`). Given the
exterior and `x₀`, the rest of the interior is an iid continuation conditioned on `A_M^ℓ`; by
the uniform continuation principle (U7) together with eq. `bulk-local-weight` (Lemma 49 + result
15), its rescaled path converges, weighted by `M^{3/2}`, to a *Brownian motion started from
`z = (H,C)(x₀)/√M` at time `1-t`* weighted by the completion kernel (`fvq_Lam`). The bridge
identity on `[a,c] ⊂ (1-t,t)` is then the simple Markov property of Brownian motion plus the
killed heat kernel (`fvq_StmtBridge`), in the quadrant translated by the barrier
`U > 2√α` (so the barrier error is a translation error of the killed bridge kernel,
`fvq_StmtKDShift`, instead of the path-level estimate eq. `bulk-barrier-small`). Lemma 50 is
used only in the combined form `fvq_StmtCAT` (tower property at `ρ` and U7 in one step).

Conventions.
* `fvq_bp N X` (`PathL`): the backwards rescaled resolved path of `X` read from `-1`:
  `r ↦ -N^{-1/2} D_lin(rN)`, where `D(j) = fvb_D X j` (resolved net burger counts of
  `X_{-j} ⋯ X_{-1}`), linearly interpolated, `0` for `r ≤ 0`, constant for `r ≥ 1`. Before the
  first burger it is `≈ (H_j, C_j)/√N` (typed order counts), up to `F_j/√N`.
* `fvq_X z r₀ w`: the path `r ↦ z + w(r - r₀)` (for a correlated Brownian motion `w = Z ω`,
  `Z = 0` on `(-∞,0]`, this is Brownian motion started from `z` at time `r₀`).
* `fvq_win r₀ f`: `f` frozen outside `[r₀, 1]`.
* `fvq_T α t f = inf{r ≥ t : U(r) ≤ √α}`; `fvq_Gb`: the limiting form of the conditions of
  `A_N^ℓ` after the prefix (no exit of `V`, barrier `U > 2√α` on `[r₀,t]`, box at `t`, passage
  before `1`, `V(T) > b/2`), all strict; `fvq_wt`: the completion weight
  `K_{α,b}(1 - T, V(T) - y)` on `fvq_Gb`.
* `fvq_Lam P' Z G t R b α z y Φ = E[Φ(X) · wt(X)]` with `X = fvq_X z (1-t) (Z ·)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-! ## Brownian side -/

/-- `r ↦ z + w(r - r₀)`. -/
def fvq_X (z : ℝ × ℝ) (r₀ : ℝ) (w : PathL) : PathL :=
  ⟨fun r => z + w (r - r₀), by fun_prop⟩

/-- `f` frozen outside `[r₀, 1]`: `r ↦ f(max r₀ (min r 1))`. -/
def fvq_win (r₀ : ℝ) (f : PathL) : PathL :=
  ⟨fun r => f (max r₀ (min r 1)), by fun_prop⟩

/-- `T = inf{r ≥ t : U(r) ≤ √α}` (junk `0` if there is no such `r`). -/
def fvq_T (α t : ℝ) (f : PathL) : ℝ := sInf {r | t ≤ r ∧ (f r).1 ≤ Real.sqrt α}

/-- The limiting continuation event (strict form of the conditions of `A_N^ℓ` after the
prefix, with `r₀ = 1 - t` the end of the prefix). -/
def fvq_Gb (t R b α r₀ : ℝ) (f : PathL) : Prop :=
  (∃ r, t ≤ r ∧ r < 1 ∧ (f r).1 ≤ Real.sqrt α) ∧
  (∀ r ∈ Icc r₀ (fvq_T α t f), 0 < (f r).2) ∧
  (∀ r ∈ Icc r₀ t, 2 * Real.sqrt α < (f r).1) ∧
  f t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R ∧
  b / 2 < (f (fvq_T α t f)).2

open scoped Classical in
/-- The completion weight `K_{α,b}(1 - T, V(T) - y)` on `fvq_Gb` (`0` off it). -/
def fvq_wt (G : ℝ → ℝ × ℝ → ℝ) (t R b α r₀ y : ℝ) (f : PathL) : ℝ :=
  if fvq_Gb t R b α r₀ f then
    fvf_K G α b (1 - fvq_T α t f) ((f (fvq_T α t f)).2 - y) else 0

/-- `Λ(z, y; Φ) = E[Φ(X) · wt(X)]`, `X = z + Z(· - (1-t))`. -/
def fvq_Lam {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (Z : Ω' → PathL)
    (G : ℝ → ℝ × ℝ → ℝ) (t R b α : ℝ) (z : ℝ × ℝ) (y : ℝ) (Φ : PathL → ℝ) : ℝ :=
  ∫ ω, Φ (fvq_X z (1 - t) (Z ω)) * fvq_wt G t R b α (1 - t) y (fvq_X z (1 - t) (Z ω)) ∂P'

/-! ## Discrete side -/

/-- The backwards rescaled resolved path `r ↦ -N^{-1/2} D_lin(rN)`. -/
def fvq_bp (N : ℕ) (X : Seq) : PathL :=
  ⟨fun r => -((Real.sqrt N)⁻¹ • ∑ k ∈ Finset.range N,
      fvb_clamp ((N : ℝ) * r - k) • (fvb_D X (k + 1) - fvb_D X k)), by
    unfold fvb_clamp; fun_prop⟩

/-- `j₀ = ⌊(1-t)N⌋`, the prefix length. -/
def fvq_j0 (N : ℕ) (t : ℝ) : ℕ := ⌊(1 - t) * N⌋₊

/-- Typed hamburger orders of the reduction of a finite word. -/
def fvq_h (x : List Sym) : ℕ := cO (reduce x) .H
/-- Typed cheeseburger orders of the reduction of a finite word. -/
def fvq_c (x : List Sym) : ℕ := cO (reduce x) .C

/-- The prefix part of `G_N` (conditions on `X_{-j₀} ⋯ X_{-1}` only): no burger through `j₀`,
`C_{σ₀ - 1} ≤ B/2` for `σ₀ = 1 + max{j ≤ j₀ : H_j ≤ k}`, and `F_j ≤ N^ν` for `j ≤ j₀`.
(When `H_j ≥ 2k+2` on `[j₀, m]`, `σ = σ₀`.) -/
def fvq_Gpre (N : ℕ) (t b α ν : ℝ) : Set Seq :=
  {X | (fvq_j0 N t : ℕ∞) < fvf_J X ∧
    (fvf_C X (fvf_sigma X (fvq_j0 N t) (fvf_k N α) - 1) : ℝ) ≤ (fvf_B N b : ℝ) / 2 ∧
    ∀ j ≤ fvq_j0 N t, (fvf_F X j : ℝ) ≤ (N : ℝ) ^ ν}

/-! ## Interface statements -/

/-- **Combined continuation asymptotics (U7 + Lemma 49 + result 15 + tower property).**
For prefixes `x_k` of length `j₀(N_k)` in `G_pre` with `(H,C)(x_k)/√N_k → z`, boundary lengths
`ℓ_k/√N_k → y ∈ (b, 1/b)` (admissible parity), and jointly continuous bounded tests
`Φ(θ_k, ·)`, `θ_k → θ`:
`N^{3/2} E_μ[Φ(θ_k, win(bp)) ; A_N^ℓ | x_k] → Λ(z, y; Φ(θ, win(·)))`. -/
def fvq_StmtCAT (p : unitInterval) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (Z : Ω' → PathL) {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (W : Fin 4 → NNReal → Ω₂ → ℝ) : Prop :=
  ∀ (t R b α ν : ℝ), 1 / 2 < t → t < 1 → 1 < R → 0 < b → b < 1 → 0 < α →
    Real.sqrt α < R⁻¹ / 2 → 1 - GMS.coneMu p < ν → ν < 1 / 2 →
  ∀ (Θ : Type) [TopologicalSpace Θ] (Φ : Θ → PathL → ℝ),
    Continuous (fun q : Θ × PathL => Φ q.1 q.2) → (∃ C, ∀ θ f, |Φ θ f| ≤ C) →
  ∀ (N : ℕ → ℕ) (x : ℕ → List Sym) (ℓ : ℕ → ℕ) (θ : ℕ → Θ) (θ₀ : Θ) (z : ℝ × ℝ) (y : ℝ),
    Tendsto N atTop atTop → Tendsto θ atTop (𝓝 θ₀) →
    (∀ k, (x k).length = fvq_j0 (N k) t) →
    (∀ k, ∀ X ∈ fvf_cyl (fvq_j0 (N k) t) (x k), X ∈ fvq_Gpre (N k) t b α ν) →
    Tendsto (fun k => ((fvq_h (x k) : ℝ) / Real.sqrt (N k),
      (fvq_c (x k) : ℝ) / Real.sqrt (N k))) atTop (𝓝 z) →
    2 * Real.sqrt α < z.1 → 0 < z.2 →
    Tendsto (fun k => (ℓ k : ℝ) / Real.sqrt (N k)) atTop (𝓝 y) → b < y → y < b⁻¹ →
    (∀ k, N k % 2 = (ℓ k + 1) % 2) →
    Tendsto (fun k => (N k : ℝ) ^ (3 / 2 : ℝ) *
        ((∫ X in fvf_A (N k) (ℓ k) t R b α ν ∩ fvf_cyl (fvq_j0 (N k) t) (x k),
            Φ (θ k) (fvq_win (1 - t) (fvq_bp (N k) X)) ∂(mu p)) /
          (mu p (fvf_cyl (fvq_j0 (N k) t) (x k))).toReal))
      atTop (𝓝 (fvq_Lam P' Z (fvb_gcut p P₂ W) t R b α z y
        (fun f => Φ θ₀ (fvq_win (1 - t) f))))

/-- The quadrant `s₀ + D` (open), stayed in on `[s₁, s₂]`. -/
def fvq_stayS (s₀ : ℝ × ℝ) (s₁ s₂ : ℝ) : Set PathL :=
  {f | ∀ r ∈ Icc s₁ s₂, s₀.1 < (f r).1 ∧ s₀.2 < (f r).2}

/-- The killed `Σ`-bridge kernel in the translated quadrant `s₀ + D`. -/
def fvq_KS (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (s₀ : ℝ × ℝ)
    {j : ℕ} (ρ : Fin (j + 1) → ℝ) (s₁ s₂ : ℝ) (F : (Fin (j + 1) → ℝ × ℝ) → ℝ)
    (x y : ℝ × ℝ) : ℝ :=
  fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) ρ s₁ s₂ (fun u => F fun i => s₀ + u i)
    (x - s₀) (y - s₀)

/-- **Bridge identity for Brownian motion with exterior functionals** (simple Markov property
at `s₁, s₂` + killed heat kernel): for `X = z + Z(· - r₀)`, `Ψ₁` depending only on the path up
to `s₁`, `Ψ₂` only on the path from `s₂` on,
`E[Ψ₁(X) 1{X ∈ s₀ + D on [s₁,s₂]} (F(X(ρ)) - K^{s₀+D}F(X(s₁),X(s₂))) h(X(s₁),X(s₂)) Ψ₂(X)] = 0`. -/
def fvq_StmtBridge (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : Ω' → PathL), IsCorrBM P' p Z →
  ∀ (z s₀ : ℝ × ℝ) (r₀ s₁ s₂ : ℝ) (j : ℕ) (ρ : Fin (j + 1) → ℝ), 0 ≤ r₀ → r₀ ≤ s₁ →
    StrictMono ρ → s₁ < ρ 0 → ρ (Fin.last j) < s₂ →
  ∀ F : (Fin (j + 1) → ℝ × ℝ) → ℝ, Measurable F → (∃ C, ∀ u, |F u| ≤ C) →
  ∀ h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable h → (∃ C, ∀ u, |h u| ≤ C) →
  ∀ Ψ₁ Ψ₂ : PathL → ℝ, Measurable Ψ₁ → Measurable Ψ₂ →
    (∃ C, ∀ f, |Ψ₁ f| ≤ C) → (∃ C, ∀ f, |Ψ₂ f| ≤ C) →
    (∀ f f' : PathL, (∀ r ≤ s₁, f r = f' r) → Ψ₁ f = Ψ₁ f') →
    (∀ f f' : PathL, (∀ r, s₂ ≤ r → f r = f' r) → Ψ₂ f = Ψ₂ f') →
    ∫ ω, Ψ₁ (fvq_X z r₀ (Z ω)) *
        (fvq_stayS s₀ s₁ s₂).indicator 1 (fvq_X z r₀ (Z ω)) *
        (F (fun i => fvq_X z r₀ (Z ω) (ρ i)) -
          fvq_KS p hp0 hp1 s₀ ρ s₁ s₂ F (fvq_X z r₀ (Z ω) s₁) (fvq_X z r₀ (Z ω) s₂)) *
        h (fvq_X z r₀ (Z ω) s₁, fvq_X z r₀ (Z ω) s₂) * Ψ₂ (fvq_X z r₀ (Z ω)) ∂P' = 0

/-- **Brownian scaling and time reversal of the killed bridge kernel** (exact, endpoints in
`D`): the bridge on `[a,c]` from `x` to `y`, read backwards from time `κ` with time scale `λ`
and space scale `√λ`, is the bridge on `[(κ-c)/λ, (κ-a)/λ]` from `y/√λ` to `x/√λ`. -/
def fvq_StmtKDScale (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ) (a c κ lam : ℝ), 0 < lam → StrictMono τ → a < τ 0 →
    τ (Fin.last j) < c →
  ∀ F : (Fin (j + 1) → ℝ × ℝ) → ℝ, Measurable F → (∃ C, ∀ u, |F u| ≤ C) →
  ∀ x y : ℝ × ℝ, 0 < x.1 → 0 < x.2 → 0 < y.1 → 0 < y.2 →
    fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F x y =
      fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) (fun i => (κ - τ (Fin.rev i)) / lam)
        ((κ - c) / lam) ((κ - a) / lam) (fun u => F fun i => Real.sqrt lam • u (Fin.rev i))
        ((Real.sqrt lam)⁻¹ • y) ((Real.sqrt lam)⁻¹ • x)

/-- **Translation continuity of the killed bridge kernel** (uniform on compact sets of endpoint
pairs in `D × D`, every bounded measurable `F`): the killed bridge in `w + D` is close to the
one in `D` for small `w`. -/
def fvq_StmtKDShift (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ) (a c : ℝ), StrictMono τ → a < τ 0 → τ (Fin.last j) < c →
  ∀ F : (Fin (j + 1) → ℝ × ℝ) → ℝ, Measurable F → (∃ C, ∀ u, |F u| ≤ C) →
  ∀ K : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact K →
    K ⊆ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) →
  ∀ ε > 0, ∃ η > 0, ∀ w : ℝ × ℝ, ‖w‖ < η → ∀ xy ∈ K,
    |fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c (fun u => F fun i => w + u i)
        (xy.1 - w) (xy.2 - w) -
      fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F xy.1 xy.2| < ε

/-- **Positivity of the limiting completion mass** `Λ(z, y; 1) > 0` (tube argument). -/
def fvq_StmtPos (p : unitInterval) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (Z : Ω' → PathL) {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (W : Fin 4 → NNReal → Ω₂ → ℝ) : Prop :=
  ∀ (t R b α : ℝ), 1 / 2 < t → t < 1 → 1 < R → 0 < b → b < 1 → 0 < α →
    Real.sqrt α < R⁻¹ / 2 →
  ∀ (z : ℝ × ℝ) (y : ℝ), 2 * Real.sqrt α < z.1 → 0 < z.2 → b ≤ y → y ≤ b⁻¹ →
    0 < fvq_Lam P' Z (fvb_gcut p P₂ W) t R b α z y (fun _ => 1)

/-- The regularity hypothesis `hgcont` of `fvf_bulk_local_weight`, for all `α, b > 0`. -/
def fvq_HypGcont (p : unitInterval) {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (W : Fin 4 → NNReal → Ω₂ → ℝ) : Prop :=
  ∀ α b : ℝ, 0 < α → 0 < b →
    fvf_w_Reg (fvb_gcut p P₂ W) (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹)

end FV
