import GMSFK2.ConvPow

/-!
# Inputs for the tails in Lemma `prop-J^H-law`

## The joint law of `(τ, −V(−τ))`
With `α = 1 − 2p ∈ (0, 1)`, `u(t) = −U(−t)` and `w(t) = −V(−t)` (`t ≥ 0`) are Brownian motions with
`Var u(1) = Var w(1) = σ² = (1+α)/4` and `Cov(u(1), w(1)) = κ = (1−α)/4`. This follows from
`ZB = Lmap(B²(α|t|), B³(|t|))` for `t < 0`. Write `w = c·u + w̃`, with `c = κ/σ² = (1−α)/(1+α)` and
`w̃` independent of `u`, `Var w̃(1) = σ̃² = α/(1+α)`. For `τ` the hitting time of `1` by `u`, `τ` has
density `(2πσ²)^{−1/2} t^{−3/2} e^{−1/(2σ²t)}`, and given `τ = t`, `w(τ) ∼ N(c, σ̃² t)`. Hence
`(τ, w(τ))` has density
`gJL(t, v) = A t^{−2} exp(−(a₁ + a₂(v − c)²)/t)`, with `A = 1/(2πσσ̃)`, `a₁ = 1/(2σ²)`, `a₂ = 1/(2σ̃²)`.
(The reflection principle and Gaussian conditioning. The paper's proof of `prop-g-form` uses
exactly these facts. `Imported.HitJointLaw` records the resulting statement.)

## Normal domain of attraction (the "elementary theory of stable laws" cited in the paper)
For iid summands with `S_m / m^{1/α} → Q` in law, `α ∈ (0, 2)`, and `Q` with tails
`x^α Q(x, ∞) → cp`, `x^α Q(−∞, −x) → cm`, the summand tails satisfy `n^α P(ξ > n) → cp` and
`n^α P(ξ < −n) → cm` (Gnedenko–Kolmogorov §35; Feller II, XVII.5). Iid sums are expressed by
`convPow`. The real summand is one coordinate of a `ℕ × ℤ`-valued vector.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

/-- `σ² = (1+α)/4`. -/
def sig2 (p : unitInterval) : ℝ := (1 + alpha p) / 4
/-- `σ̃² = α/(1+α)`. -/
def sigt2 (p : unitInterval) : ℝ := alpha p / (1 + alpha p)
/-- `c = (1−α)/(1+α)`. -/
def cJL (p : unitInterval) : ℝ := (1 - alpha p) / (1 + alpha p)
/-- `A = 1/(2π σ σ̃)`. -/
def AJL (p : unitInterval) : ℝ := 1 / (2 * π * √(sig2 p) * √(sigt2 p))
/-- `a₁ = 1/(2σ²)`. -/
def a1JL (p : unitInterval) : ℝ := 1 / (2 * sig2 p)
/-- `a₂ = 1/(2σ̃²)`. -/
def a2JL (p : unitInterval) : ℝ := 1 / (2 * sigt2 p)

/-- The density of `(τ, −V(−τ))`. -/
def gJL (p : unitInterval) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 then AJL p * z.1 ^ (-2 : ℝ) * exp (-(a1JL p + a2JL p * (z.2 - cJL p) ^ 2) / z.1)
  else 0

end FK2

namespace Imported

/-- **Joint law of the hitting time and the other coordinate** (see the module docstring). -/
def HitJointLaw : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' → ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
      P'.map (FK2.JLlimit B p) = volume.withDensity fun z => ENNReal.ofReal (FK2.gJL p z)

/-- **Normal domain of attraction: tails of the summands.** -/
def NormalAttraction : Prop :=
  ∀ (ν : ℕ × ℤ → ℝ≥0∞), ∑' z, ν z = 1 →
    ∀ (coord : ℕ × ℤ → ℝ), (coord = fun z => (z.1 : ℝ)) ∨ (coord = fun z => (z.2 : ℝ)) →
    ∀ α : ℝ, 0 < α → α < 2 → ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q],
    (∀ f : ℝ →ᵇ ℝ, Tendsto (fun m : ℕ => ∑' z, (FK2.convPow ν m z).toReal *
        f (coord z / (m : ℝ) ^ (1 / α))) atTop (𝓝 (∫ x, f x ∂Q))) →
    ∀ cp cm : ℝ, 0 < cp + cm →
    Tendsto (fun x : ℝ => x ^ α * Q.real (Ioi x)) atTop (𝓝 cp) →
    Tendsto (fun x : ℝ => x ^ α * Q.real (Iio (-x))) atTop (𝓝 cm) →
    Tendsto (fun n : ℕ => (n : ℝ) ^ α * (∑' z, if (n : ℝ) < coord z then ν z else 0).toReal)
        atTop (𝓝 cp) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ α * (∑' z, if coord z < -(n : ℝ) then ν z else 0).toReal)
        atTop (𝓝 cm)

end Imported
end GMS
