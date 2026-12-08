import FV.OuterArcExits
import FV.OuterArcAS

/-!
# FV §6.4: results 22-24 (`lem:outer-forward-exits`, `lem:outer-positive-arc`, `prop:outer-liminf`)

Source: `source/finite_volume_proof_reviewed.tex`, l.2444-2650.

* **Result 22** `fvo_outer_forward_exits` (`FV/OuterArcExits.lean`): for a correlated Brownian
  motion `Z` on `[0,∞)`, a.s. at the right endpoint of every maximal forward cone interval both
  coordinates go below their value there arbitrarily soon (`fvo_ExitProp`).
* **Result 23** `fv_outer_positive_arc` (below): for a two-sided process whose reversed and
  forward increment processes from every rational time are correlated Brownian motions, a.s.,
  for every rational marked time `m` and every loop envelope `[v(σ), σ]` (`IsStart`) of the
  recentred path, there is an outward (`TC`) maximal proper cone interval in the parent's
  direction, and every maximal proper cone interval `[v,i]` has a time `s ∈ (v(σ), v)` with
  `Z(s) < Z(v)` in both coordinates (stronger than the paper's `V(v) − min_{[a,v]} V > 0`).
* **Result 24** `fv_outer_liminf` (below): for the loops `L(θ_{j+bⁿ})` of the root family,
  `liminf n^{-1/2} Len(∂M_n^∞) > 0`, with `Len(∂M^∞)` given by `fvc_outerLen` (GMS I eq.
  `(eqn-nu-discrete)`), under the convergence of GMS I Lemmas 2.10, 2.11, 2.13 as hypothesis
  (`fvo_LoopBubbleConv`).

Premises: `Imported.StrongMarkovStop` (new), `WilliamsReversal`, `GMS.Imported.ConeTimeExists`,
`Blumenthal01`, `WedgeKernelSeries`, `ReflectionSup` (existing).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

/-- **FV Lemma 23** (`lem:outer-positive-arc`). -/
theorem fv_outer_positive_arc (SM : Imported.StrongMarkovStop)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω)))
    (h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))) :
    ∀ᵐ ω ∂P, ∀ m : ℚ, ∀ σ, IsStart (fvo_trans m (Z ω)) σ →
      (∃ t ∈ TC (fvo_trans m (Z ω)) σ,
        bdir (fvo_trans m (Z ω)) t = bdir (fvo_trans m (Z ω)) σ) ∧
      ∀ t, IsMaximalConeTime (fvo_trans m (Z ω)) (Ioo (vZ (fvo_trans m (Z ω)) σ) σ) t →
        ∃ s ∈ Ioo (vZ (fvo_trans m (Z ω)) σ) (vZ (fvo_trans m (Z ω)) t),
          (fvo_trans m (Z ω) s).1 < (fvo_trans m (Z ω) (vZ (fvo_trans m (Z ω)) t)).1 ∧
          (fvo_trans m (Z ω) s).2 < (fvo_trans m (Z ω) (vZ (fvo_trans m (Z ω)) t)).2 :=
  fvo_outer_positive_arc SM hWil CTE Blu hWK hRS hp0 hp1 h2a h2b
    (fun q => fvo_outer_forward_exits SM hWil CTE Blu hp0 hp1 (h2a q))

/-- **FV Proposition 24** (`prop:outer-liminf`). -/
theorem fv_outer_liminf (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → PathL}
    (h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω)))
    (h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))) {Xs : ℕ → Ω → Seq}
    (hX : ∀ᵐ ω ∂P, (∀ n, AllM (Xs n ω)) ∧ (∀ n k, Y (Xs n ω) k ≠ .flex) ∧
      TendstoLocallyUniformly (fun n => Zfull n (Xs n ω)) (Z ω) atTop ∧
      fvo_LoopBubbleConv (Z ω) (fun n => Xs n ω)) :
    ∀ᵐ ω ∂P, ∀ σ : ℤ → ℝ, StartEnum (Z ω) σ → ∃ b : ℕ → ℤ,
      (∀ j : ℤ,
        (∀ᶠ n in atTop, IsFT (Xs n ω) (thetaD (Xs n ω) (j + b n)) ∧
          fdir (Xs n ω) (thetaD (Xs n ω) (j + b n)) = bdir (Z ω) (σ j)) ∧
        Tendsto (fun n => (thetaTD (Xs n ω) (j + b n) : ℝ) / n) atTop (𝓝 (vZ (Z ω) (σ j))) ∧
        ∀ t ∈ TC (Z ω) (σ j), ∃ It : ℕ → ℤ,
          (∀ᶠ n in atTop, It n ∈ LP.Iset (Xs n ω) (j + b n)) ∧
          Tendsto (fun n => (mOf (Xs n ω) (It n) : ℝ) / n) atTop (𝓝 (vZ (Z ω) t))) ∧
      ∀ j : ℤ, ∃ c > 0, ∀ᶠ n in atTop,
        c ≤ (fvc_outerLen (Xs n ω) (thetaD (Xs n ω) (j + b n)) : ℝ) / √(n : ℝ) :=
  fvo_outer_liminf SM hWil CTE Blu hWK hRS hp0 hp1 h2a h2b
    (fun q => fvo_outer_forward_exits SM hWil CTE Blu hp0 hp1 (h2a q)) hX


end FV
