import FV.Open52Defs

/-!
# FV §14–15: the combined continuation asymptotics — statements

Source: `source/finite_volume_proof_reviewed.tex` l.4952–5110 (U7, Lemma 50).

## Discrepancy 1: `fvq_StmtCAT` (FV/Open52Defs.lean) is FALSE as stated
`fvq_StmtCAT` allows test functionals `Φ θ` depending on the whole window `[1-t, 1]` of the
backwards path. On `A_N^ℓ` the discrete path after `ρ` (limit time `T ≥ t`) is conditioned on
the completion event (`X(-N,-1) = c^ℓ H`), so it is *not* asymptotically a free Brownian motion:
e.g. `fvq_bp N X 1 = (-1/√N, ℓ/√N) → (0, y)` deterministically on `A_N^ℓ`, whereas in
`fvq_Lam` the value `X(1) = z + Z(t)` is Gaussian with full support (independent of the
`σ(X|[0,T])`-measurable weight given `X(T)`). Taking `Φ θ f = φ (f 1)` with `φ ≥ 0` continuous
bounded, `φ (0, y) = 0`, `φ > 0` off a small ball around `(0,y)`, the left side of
`fvq_StmtCAT` tends to `0` (the weight `N^{3/2} P[A | x]` is bounded by eq. `bulk-local-weight`)
while the right side is `> 0` whenever `fvq_Lam … (fun _ => 1) > 0` (`fvq_StmtPos`).
Correction (`fvqb_StmtCAT`): tests depending only on the path up to time `t`.

## Discrepancy 2: `fvqb_StmtCAT` is still FALSE (flexible-order budget of the prefix)
`fvq_Gpre` only asks `F_j ≤ N^ν` for `j ≤ j₀`, while `A_N^ℓ ⊆ G_N` asks `F_j ≤ N^ν` for all
`j ≤ m = ⌊tN⌋`. If the prefix has `F_{j₀} = ⌊N^ν⌋` (such prefixes satisfy every hypothesis of
`fvqb_StmtCAT`: put `⌊N^ν⌋` flexible orders at the far end `X_{-j₀} ⋯` of an otherwise typical
order-only prefix), then whenever the fresh symbol `X_{-j₀-1}` is a flexible order (probability
`p/2`, independent of the prefix) one has `F_{j₀+1} = F_{j₀} + 1 > N^ν` (a flexible order at the
left end of a burger-free word is never consumed), so `X ∉ G_N ⊇ A_N^ℓ`. Hence the left side is
at most `(1 - p/2)` times what it would be (more precisely the limit, along such prefixes, of
the left side with `Φ ≡ 1` is `≤ (1 - p/2) Λ(z,y;1) < Λ(z,y;1)`, using `fvq_StmtPos`).
Correction (`fvqb_StmtCAT2`): the prefix uses at most half of the budget,
`F_j ≤ N^ν / 2` for `j ≤ j₀`. (Downstream, prefixes violating this have probability
`O(N^{-A})` for every `A` by eq. `bulk-fresh-F` applied with an exponent `ν' ∈ (1-μ, ν)`,
which is negligible against `P[A_N^ℓ] ≍ N^{-3/2}`.)
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-- **Corrected combined continuation asymptotics (first correction, still false, see the module
docstring).** Identical to `fvq_StmtCAT` except for the extra hypothesis that `Φ θ` depends only
on the path on `(-∞, t]`. -/
def fvqb_StmtCAT (p : unitInterval) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (Z : Ω' → PathL) {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (W : Fin 4 → NNReal → Ω₂ → ℝ) : Prop :=
  ∀ (t R b α ν : ℝ), 1 / 2 < t → t < 1 → 1 < R → 0 < b → b < 1 → 0 < α →
    Real.sqrt α < R⁻¹ / 2 → 1 - GMS.coneMu p < ν → ν < 1 / 2 →
  ∀ (Θ : Type) [TopologicalSpace Θ] (Φ : Θ → PathL → ℝ),
    Continuous (fun q : Θ × PathL => Φ q.1 q.2) → (∃ C, ∀ θ f, |Φ θ f| ≤ C) →
    (∀ θ (f f' : PathL), (∀ r ≤ t, f r = f' r) → Φ θ f = Φ θ f') →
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

/-- The original statement implies the first correction (it has one hypothesis fewer). -/
theorem fvqb_StmtCAT_of {p : unitInterval} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z : Ω' → PathL} {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    {W : Fin 4 → NNReal → Ω₂ → ℝ} (h : fvq_StmtCAT p P' Z P₂ W) :
    fvqb_StmtCAT p P' Z P₂ W := by
  intro t R b α ν h1 h2 h3 h4 h5 h6 h7 h8 h9 Θ _ Φ hΦ hC _
  exact h t R b α ν h1 h2 h3 h4 h5 h6 h7 h8 h9 Θ Φ hΦ hC

/-- **Corrected combined continuation asymptotics (second correction).** Identical to
`fvqb_StmtCAT` except for the extra hypothesis that the prefix uses at most half of the
flexible-order budget: `F_j ≤ N^ν / 2` for `j ≤ j₀`. -/
def fvqb_StmtCAT2 (p : unitInterval) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (Z : Ω' → PathL) {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    (W : Fin 4 → NNReal → Ω₂ → ℝ) : Prop :=
  ∀ (t R b α ν : ℝ), 1 / 2 < t → t < 1 → 1 < R → 0 < b → b < 1 → 0 < α →
    Real.sqrt α < R⁻¹ / 2 → 1 - GMS.coneMu p < ν → ν < 1 / 2 →
  ∀ (Θ : Type) [TopologicalSpace Θ] (Φ : Θ → PathL → ℝ),
    Continuous (fun q : Θ × PathL => Φ q.1 q.2) → (∃ C, ∀ θ f, |Φ θ f| ≤ C) →
    (∀ θ (f f' : PathL), (∀ r ≤ t, f r = f' r) → Φ θ f = Φ θ f') →
  ∀ (N : ℕ → ℕ) (x : ℕ → List Sym) (ℓ : ℕ → ℕ) (θ : ℕ → Θ) (θ₀ : Θ) (z : ℝ × ℝ) (y : ℝ),
    Tendsto N atTop atTop → Tendsto θ atTop (𝓝 θ₀) →
    (∀ k, (x k).length = fvq_j0 (N k) t) →
    (∀ k, ∀ X ∈ fvf_cyl (fvq_j0 (N k) t) (x k), X ∈ fvq_Gpre (N k) t b α ν) →
    (∀ k, ∀ X ∈ fvf_cyl (fvq_j0 (N k) t) (x k), ∀ j ≤ fvq_j0 (N k) t,
      (fvf_F X j : ℝ) ≤ (N k : ℝ) ^ ν / 2) →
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

/-- The first correction implies the second (it has one hypothesis fewer). -/
theorem fvqb_StmtCAT2_of {p : unitInterval} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z : Ω' → PathL} {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    {W : Fin 4 → NNReal → Ω₂ → ℝ} (h : fvqb_StmtCAT p P' Z P₂ W) :
    fvqb_StmtCAT2 p P' Z P₂ W := by
  intro t R b α ν h1 h2 h3 h4 h5 h6 h7 h8 h9 Θ _ Φ hΦ hC hdep N x ℓ θ θ₀ z y hN hθ hx hG _
  exact h t R b α ν h1 h2 h3 h4 h5 h6 h7 h8 h9 Θ Φ hΦ hC hdep N x ℓ θ θ₀ z y hN hθ hx hG

end FV
