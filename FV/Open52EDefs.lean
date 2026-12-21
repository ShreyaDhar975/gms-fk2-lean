import FV.Open52CDefs
import FV.BulkMain

/-!
# FV §15 (`fvf_Core52`), part E: the regularization-probability hypothesis `fvqe_HypReg`

Source: `source/finite_volume_proof_reviewed.tex` l.5262–5456 ("Selecting a long interior
interval", "Regularization of the selected interval").

This file only contains the *statement* `fvqe_HypReg` consumed by the final assembly
`fvqe_core52` (`FV/Open52E.lean`). It is to be proved (part F, `FV/Open52F*.lean`) from
result 48 (`fvt_Stmt48`), Proposition 13 (`∀ duration-2 excursion μ, fvg_Hyp13 p μ`) and
premises, via (C-IV) `fvqc_reg_prob` (`FV/Open52C11.lean`).

## The statement (in words)
Fix `0 < p < 1/2`, a subsequence `ψ` (strictly increasing) along which the laws
`fvf_lawP p _ (ψ k)` of `Zⁿ|_{[0,2]}` under `ℚₙ` converge to some `ν`, test times
`0 < a < c < 2` (forward coordinates of `Zⁿ`, as in `fvf_Core52`), an error probability
`q > 0` and a translation bound `η > 0`. Then there exist

* a window `win` of result 48 with `fvt_WinOK win` (part F may of course choose its centre off
  the lattice, `fvqc_offLattice`; the assembly does not need this),
* `t ∈ (1/2, 1)`, `R > 1`, `b ∈ (0, 1)` (the `b` of the interior event `A_M^ℓ = fvf_A`),
  an exponent `ν' ∈ (1 - coneMu p, 1/2)`,
* a boundary-length cutoff `bl > b` (the regular event asks `ℓ/√M ∈ [bl, bl⁻¹]`; `bl > b` makes
  every limit `y` of `ℓ/√M` satisfy `b < y < b⁻¹`, as required by `fvqb_StmtCAT2`),
* a compact set `K₀ ⊆ D = (0,∞)²` of rescaled prefix positions `(H,C)(x₀)/√M`,
* a compact set `Sθ` of exterior parameters `θ = (w, λ, κ, h)` (`fvqc_Θ`) and `lmin > 0` with,
  for every `θ ∈ Sθ`: `‖w‖ ≤ η`, `λ ≥ lmin`, `(κ - c)/λ > 1 - t` and `(κ - a)/λ < t`
  (i.e. the rescaled test interval `[(κ-c)/λ, (κ-a)/λ]` lies in `(1 - t, t)`),

such that for every `α₁ > 0` there is a barrier parameter `α ∈ (0, α₁)` with
`2√α < u` for all `(u, v) ∈ K₀`, `√α < R⁻¹/2`, and eventually (in `k`)
`ℚ_{ψ k}((fvqc_Reg (ψ k) win t R b α ν' Sθ K₀ bl)ᶜ) < q`.

(In the paper: the geometric cutoffs are chosen first, then a sufficiently small continuity
level `α` from a sequence tending to zero, then `N → ∞`.)

## How the assembly uses it
* `‖w‖ ≤ η` and small `α` (chosen *after* `η`, using `α₁`) make the barrier-shifted translation
  `w + √λ σ_h(2√α, 0)` small, so that `fvqa_KDShift` applies;
* compactness of `K₀`, `[bl, bl⁻¹]`, `Sθ` and `λ ≥ lmin` (so `M = λ n → ∞`) give the
  convergent subsequences fed into `fvqb_CAT`;
* the time conditions make the test functional depend only on the backwards path on
  `[(κ-c)/λ, (κ-a)/λ] ⊂ (1-t, t)`, as `fvqb_StmtCAT2` and the bridge identity require.

This statement is frozen (it is the interface to part F).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace FV

/-- **The regularization-probability hypothesis (C-IV output) consumed by `fvqe_core52`.**
See the module docstring. -/
def fvqe_HypReg (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E 2),
    Tendsto (fun k => fvf_lawP p (hp1.trans (by norm_num)) (ψ k)) atTop (𝓝 ν) →
  ∀ a c : ℝ, 0 < a → a < c → c < 2 → ∀ q : ℝ, 0 < q → ∀ η : ℝ, 0 < η →
  ∃ (win : ℝ × ℝ × ℝ) (t R b ν' bl lmin : ℝ) (K₀ : Set (ℝ × ℝ)) (Sθ : Set fvqc_Θ),
    fvt_WinOK win ∧ 1 / 2 < t ∧ t < 1 ∧ 1 < R ∧ 0 < b ∧ b < 1 ∧ b < bl ∧
    1 - GMS.coneMu p < ν' ∧ ν' < 1 / 2 ∧
    IsCompact K₀ ∧ K₀ ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧
    IsCompact Sθ ∧ 0 < lmin ∧
    (∀ θ ∈ Sθ, ‖θ.1‖ ≤ η ∧ lmin ≤ θ.2.1 ∧ 1 - t < (θ.2.2.1 - c) / θ.2.1 ∧
      (θ.2.2.1 - a) / θ.2.1 < t) ∧
    ∀ α₁ : ℝ, 0 < α₁ → ∃ α : ℝ, 0 < α ∧ α < α₁ ∧
      (∀ z ∈ K₀, 2 * Real.sqrt α < z.1) ∧ Real.sqrt α < R⁻¹ / 2 ∧
      ∀ᶠ k in atTop,
        fvt_Q p (ψ k) (fvqc_Reg (ψ k) win t R b α ν' Sθ K₀ bl)ᶜ < ENNReal.ofReal q

end FV
