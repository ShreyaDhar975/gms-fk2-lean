import FV.ConesDefs

/-!
# FV §16: the pathwise regularity of the excursion used in §16 (results 53, 55, 56)

`fvg_Reg z D S` bundles the almost-sure path properties of the duration-two excursion that the
deterministic arguments of §16 use (`D` a countable set of deterministic times, `S` a countable
set of first-time parameters):
* `cont, zero, two, pos`: continuity, `z(0) = z(2) = 0`, interior positivity;
* `strict`: Corollary 8 + Lemma 9 on `(0,2)` (strictness and non-return of cone intervals);
* `avoid`: Lemma 7 on `(0,2)` (`fva_LevelAvoidOn`);
* `nearFull`: Proposition 13 (cone intervals of almost full duration);
* `recD`: Lemma 10 after each deterministic time `q ∈ D`;
* `notCT`: a deterministic time `q ∈ D` is not a cone time (Lemma 10 reversed);
* `recTau`: Lemma 10 after the first times `τ^{a,r}`, `(a,r) ∈ S` (strong Markov).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- Pathwise regularity of the duration-two excursion path `z`. -/
structure fvg_Reg (z : ℝ → ℝ × ℝ) (D : Set ℝ) (S : Set (ℝ × ℝ)) : Prop where
  cont : Continuous z
  zero : z 0 = 0
  two : z 2 = 0
  pos : ∀ s ∈ Ioo (0 : ℝ) 2, 0 < (z s).1 ∧ 0 < (z s).2
  strict : ∀ s t, 0 < s → s < t → t < 2 → fvg_Cone z s t →
    (∀ r ∈ Ioo s t, (z t).1 < (z r).1 ∧ (z t).2 < (z r).2) ∧ z s ≠ z t
  avoid : fva_LevelAvoidOn z 0 2
  nearFull : ∀ ε > 0, ∃ s t, 0 < s ∧ s < ε ∧ 2 - ε < t ∧ t < 2 ∧ fvg_Cone z s t
  recD : ∀ q ∈ D, 0 < q → q < 2 → ∀ ε > 0, ∃ t ∈ Ioo q (q + ε),
    ∀ s ∈ Ico q t, (z t).1 < (z s).1 ∧ (z t).2 < (z s).2
  notCT : ∀ q ∈ D, 0 < q → q < 2 → ∀ ε > 0, ∃ s ∈ Ioo (q - ε) q,
    (z s).1 < (z q).1 ∧ (z s).2 < (z q).2
  recTau : ∀ ar ∈ S, fvg_tau z 2 ar.1 ar.2 < 2 → ∀ ε > 0,
    ∃ t ∈ Ioo (fvg_tau z 2 ar.1 ar.2) (fvg_tau z 2 ar.1 ar.2 + ε),
      ∀ s ∈ Ico (fvg_tau z 2 ar.1 ar.2) t, (z t).1 < (z s).1 ∧ (z t).2 < (z s).2

end FV
