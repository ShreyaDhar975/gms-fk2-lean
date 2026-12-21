import FV.Open52Defs

/-!
# FV §14–15 (`fvqb_CAT`): almost-sure regularity facts of correlated Brownian motion

These are the null-set facts used in the passage to the limit in the combined continuation
asymptotics (`fvqb_CAT`, the paper's "all the defining cutoffs are continuity events",
tex l.5040–5060 and l.5080–5090). Each is stated for an arbitrary correlated Brownian motion
`Z` (`IsCorrBM`, so `Z = 0` on `(-∞,0]`), for the process `U = u + Z.1`, `V = v + Z.2` started
at time `0`. All are TRUE classical facts (references in the docstrings).

`fvqb_HypNullMarg` is proved in `FV/Open52BNullMarg.lean` (Gaussian marginals); the others
are hypotheses of `fvqb_CAT`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.FK2

/-- **No atoms of the coordinates at fixed positive times.** For `s > 0`, `Z(s).1` and `Z(s).2`
are centred Gaussians with positive variance (`IsCorrBM`, `0 ≤ p < 1/2`), hence have no atoms. -/
def fvqb_HypNullMarg (p : unitInterval) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
    IsCorrBM P p Z → ∀ s : ℝ, 0 < s → ∀ c : ℝ,
      P {ω | (Z ω s).1 = c} = 0 ∧ P {ω | (Z ω s).2 = c} = 0

/-- **The running minimum has no atom below the starting point.** For `u > c` and `d > 0`, a.s.
`min_{[0,d]} (u + Z.1) ≠ c` (the minimum of a linear Brownian motion over a fixed interval has a
continuous law on `(-∞, u)`: reflection principle, Mörters–Peres Thm 2.21; this is the
statement `GMS.Imported.MinCDFCont` after scaling and the Markov property). Stated in the
form: if `u + Z.1 ≥ c` on `[0,d]` then `> c` on `[0,d]`. -/
def fvqb_HypNullMin (p : unitInterval) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
    IsCorrBM P p Z → ∀ u c d : ℝ, c < u → 0 < d →
      ∀ᵐ ω ∂P, (∀ s ∈ Icc 0 d, c ≤ u + (Z ω s).1) → ∀ s ∈ Icc 0 d, c < u + (Z ω s).1

/-- **Immediate crossing after the first hitting time after a fixed time `a ≥ 0`.** A.s., if
`r ≥ a` is the first time `≥ a` at which `u + Z.1` equals `c < u` (i.e. `u + Z.1 > c` on
`[a, r)`), then `u + Z.1 < c` at times arbitrarily close to `r` on the right (strong Markov
property at the hitting time + Blumenthal's 0-1 law; Mörters–Peres Thm 2.16, 2.7; cf.
`GMS.Imported.LevelCross`). -/
def fvqb_HypNullCross (p : unitInterval) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
    IsCorrBM P p Z → ∀ u c a : ℝ, c < u → 0 ≤ a →
      ∀ᵐ ω ∂P, ∀ r, a ≤ r → u + (Z ω r).1 = c → (∀ s ∈ Ico a r, c < u + (Z ω s).1) →
        ∀ ε > 0, ∃ s ∈ Ioo r (r + ε), u + (Z ω s).1 < c

/-- **The second coordinate at the first hitting time has no atoms.** A.s., at the first time
`r ≥ a` at which `u + Z.1 = c < u`, `v + Z(r).2 ≠ e` (write `Z.2 = κ Z.1 + W'` with `W'` a
Brownian motion independent of `Z.1`; given the hitting time `r > 0`, `W'(r)` is a
non-degenerate Gaussian; equivalently the hitting distribution of a half-plane has a density). -/
def fvqb_HypNullHitVal (p : unitInterval) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
    IsCorrBM P p Z → ∀ u v c a e : ℝ, c < u → 0 ≤ a →
      ∀ᵐ ω ∂P, ∀ r, a ≤ r → u + (Z ω r).1 = c → (∀ s ∈ Ico a r, c < u + (Z ω s).1) →
        v + (Z ω r).2 ≠ e

/-- **No local minimum at a fixed level.** A.s., every zero of `v + Z.2` at a positive time is
approached by negative values (the local minima of a linear Brownian motion form a countable
set of values each with a continuous law, so none equals the fixed level `0`; e.g.
Mörters–Peres Thm 2.11 and Ex. 2.8; equivalently, for all rational `0 < a < b`,
`min_{[a,b]} (v + Z.2) ≠ 0` a.s.). -/
def fvqb_HypNullLocMin (p : unitInterval) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
    IsCorrBM P p Z → ∀ v : ℝ,
      ∀ᵐ ω ∂P, ∀ r, 0 < r → v + (Z ω r).2 = 0 → ∀ ε > 0, ∃ s ∈ Ioo (r - ε) (r + ε),
        v + (Z ω s).2 < 0

end FV
