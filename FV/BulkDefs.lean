import FV.BrownianExcQuad
import GMSFK2.Intro

/-!
# FV §14–15: statement of Theorem 1.1 (`thm:finite-path`)

Source: `source/finite_volume_proof_reviewed.tex` l.149 (statement), l.5262–5456 (proof).

* `fvf_incl02`: the inclusion `[0,2] ↪ [-2,2]`.
* `fvf_Zn2 n X`: the rescaled inventory path `Zⁿ|_{[0,2]}` (`Zⁿ(t) = n^{-1/2} D(nt)`, GMSI
  `GMS.ZnPath`, built from the matched word `Y`), as an element of `C([0,2], ℝ²) = fvx_E 2`.
* **`fvf_StmtThm11 p`** (Theorem 1.1): under `Qₙ = P(· | X(1,2n) = ∅)` (`GMS.FK2.EmptyEvent n`),
  `Zⁿ|_{[0,2]}` converges in law, for the uniform topology on `C([0,2], ℝ²)`, to the correlated
  quadrant excursion of duration `2`: there is a probability measure `μ` on `C([0,2], ℝ²)` which
  is the correlated quadrant excursion law (`fvx_IsExcD` for the whitening homeomorphism
  `fvx_whiteH p`, wedge angle `ω = arccos(-p/(1-p))`; unique by `fvx_IsExcD_unique`) such that
  `E_{Qₙ}[F(Zⁿ|_{[0,2]})] → ∫ F dμ` for every bounded continuous `F`.

The statement also asserts the existence of the excursion law (not independently constructed
elsewhere in FV, see PROGRESS_LOG "FV chunk A: Lemmas 2–4 at path level").
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction

noncomputable section

namespace FV

/-- The inclusion `[0,2] ↪ [-2,2]`. -/
def fvf_incl02 : C(Icc (0 : ℝ) 2, Icc (-2 : ℝ) 2) :=
  ⟨fun t => ⟨t.1, by linarith [t.2.1], t.2.2⟩, by fun_prop⟩

/-- `Zⁿ|_{[0,2]}` as an element of `C([0,2], ℝ²)`. -/
def fvf_Zn2 (n : ℕ) (X : Sheffield.Seq) : fvx_E 2 := (GMS.ZnPath n X 2).comp fvf_incl02

/-- **Theorem 1.1 (`thm:finite-path`), statement.** Under `Qₙ = P(· | X(1,2n) = ∅)`, the law of
`Zⁿ|_{[0,2]}` converges weakly (uniform topology) to the correlated quadrant excursion of
duration `2`. -/
def fvf_StmtThm11 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∃ μ : Measure (fvx_E 2), IsProbabilityMeasure μ ∧
    fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ ∧
    ∀ F : fvx_E 2 →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ X, F (fvf_Zn2 n X) ∂((Sheffield.mu p)[|GMS.FK2.EmptyEvent n]))
        atTop (𝓝 (∫ f, F f ∂μ))

end FV
