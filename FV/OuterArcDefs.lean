import FV.BrownianA2
import GMSConeTimes.MapRank

/-!
# FV §6.4 (results 22-24): shared definitions

Source: `source/finite_volume_proof_reviewed.tex`, l.2444-2650.

* `Imported.StrongMarkovStop`: the strong Markov property of the correlated Brownian motion at
  finite stopping times of its natural filtration (classical premise, see its docstring).
* `fvo_FwdCone w s t`: `[s,t]` is a forward cone interval of `w` (l.2450): `w(u) > w(s)`
  coordinatewise for `s < u < t`, `w(t) ≥ w(s)` with equality in a coordinate.
* `fvo_MaxFwd w s t`: a maximal forward cone interval in `[0,∞)`.
* `fvo_ExitProp w`: the conclusion of Lemma 22 (`lem:outer-forward-exits`) for the path `w`.
* `fvo_rev q w`: the reversed increment process `s ↦ w(q - s) - w(q)` (`s ≥ 0`), the `W^q` of
  l.2526.
* `fvo_hit b r L N w`: the first time in `[r, N]` at which the `b`-coordinate is `≤ L`
  (`N` if there is none).
* `fvo_RecordsAt w T`: the conclusion of the stopping-time form of Lemma 10 at the time `T`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

namespace Imported

/-- **Strong Markov property of correlated Brownian motion at finite stopping times**
(classical: Mörters–Peres, *Brownian Motion*, Thm. 2.16; Karatzas–Shreve, *Brownian Motion and
Stochastic Calculus*, Thm. 2.6.15; Revuz–Yor, Ch. III, Thm. 3.7, applied to the planar Brownian
motion `L⁻¹ Z` and then mapped by the linear map `L`).

A path functional `T : C(ℝ, ℝ²) → [0, ∞)` which is Borel measurable and satisfies Galmarino's
condition (whether `T w ≤ t` holds depends only on `w|[0,t]`) defines a finite stopping time
`T(Z)` of the natural filtration `σ(Z(s) : s ≤ t)` of `Z` (Galmarino's test: `{T ≤ t}` is the
preimage of a Borel set under the stopped path `w ↦ w(clamp(·, 0, t))`). For such `T` the
post-`T(Z)` increment process `Z(T + ·) − Z(T)` is again a correlated Brownian motion with the same
`p`; the two auxiliary motions `B₂, B₃` of `IsCorrBM` can be kept, since they are independent of
`Z`. -/
def StrongMarkovStop : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (p : unitInterval)
    (Z : Ω → PathL), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → IsCorrBM P p Z →
    ∀ T : PathL → ℝ, Measurable T → (∀ w, 0 ≤ T w) →
      (∀ (w w' : PathL) (t : ℝ), (∀ s ∈ Icc 0 t, w s = w' s) → T w ≤ t → T w' ≤ t) →
      IsCorrBM P p (fun ω => shiftR (T (Z ω)) (Z ω))

end Imported

/-- `[s,t]` is a forward cone interval of `w` (l.2450-2453). -/
def fvo_FwdCone (w : ℝ → ℝ × ℝ) (s t : ℝ) : Prop :=
  s < t ∧ (∀ u ∈ Ioo s t, (w s).1 < (w u).1 ∧ (w s).2 < (w u).2) ∧
    (w s).1 ≤ (w t).1 ∧ (w s).2 ≤ (w t).2 ∧ ((w t).1 = (w s).1 ∨ (w t).2 = (w s).2)

/-- `[s,t]` is a maximal forward cone interval of `w` in `[0, ∞)`: no forward cone interval
`[s',t'] ⊆ [0,∞)` properly contains it. -/
def fvo_MaxFwd (w : ℝ → ℝ × ℝ) (s t : ℝ) : Prop :=
  0 ≤ s ∧ fvo_FwdCone w s t ∧
    ¬ ∃ s' t', 0 ≤ s' ∧ fvo_FwdCone w s' t' ∧ s' ≤ s ∧ t ≤ t' ∧ (s' < s ∨ t < t')

/-- The conclusion of **Lemma 22** (`lem:outer-forward-exits`) for the path `w`: at the right
endpoint `t` of every maximal forward cone interval, both coordinates go below their values at `t`
arbitrarily soon after `t` (we get one time `u` that works for both coordinates). -/
def fvo_ExitProp (w : ℝ → ℝ × ℝ) : Prop :=
  ∀ s t, fvo_MaxFwd w s t → ∀ ε > 0, ∃ u ∈ Ioo t (t + ε), (w u).1 < (w t).1 ∧ (w u).2 < (w t).2

/-- The reversed increment process `W^q(s) = w(q - s) - w(q)`, `s ≥ 0` (constant for `s ≤ 0`). -/
def fvo_rev (q : ℝ) (w : PathL) : PathL :=
  ⟨fun s => w (q - max s 0) - w q, by fun_prop⟩

@[simp] lemma fvo_rev_apply (q : ℝ) (w : PathL) (s : ℝ) :
    fvo_rev q w s = w (q - max s 0) - w q := rfl

/-- The first time in `[r, N]` at which the `b`-coordinate of `w` is `≤ L` (`N` if none). -/
def fvo_hit (b : Sheffield.Burger) (r L N : ℝ) (w : ℝ → ℝ × ℝ) : ℝ :=
  sInf {u | u ∈ Icc r N ∧ (XA.crd b (w u) ≤ L ∨ u = N)}

/-- The conclusion of the stopping-time form of **Lemma 10** at the time `T`: arbitrarily soon
after `T` there is a simultaneous strict record time `T + u` of both coordinates, below `w(T)`. -/
def fvo_RecordsAt (w : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  ∀ ε > 0, ∃ u ∈ Ioo 0 ε,
    (∀ x ∈ Ico 0 u, (w (T + u)).1 < (w (T + x)).1 ∧ (w (T + u)).2 < (w (T + x)).2) ∧
      (w (T + u)).1 < (w T).1 ∧ (w (T + u)).2 < (w T).2

/-- Strictness of every (two-sided) weak cone time (H1 of GMS I `prop-cone-conv`). -/
def fvo_StrictCone (Z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, IsConeTime Z t → ∀ s ∈ Ioo (vZ Z t) t, (Z t).1 < (Z s).1 ∧ (Z t).2 < (Z s).2

/-- Both coordinates have `liminf = -∞` at `-∞`. -/
def fvo_LowInf (Z : ℝ → ℝ × ℝ) : Prop :=
  (∀ M c : ℝ, ∃ s ≤ c, (Z s).1 < M) ∧ (∀ M c : ℝ, ∃ s ≤ c, (Z s).2 < M)

/-- No cone time returns to its entrance point (Lemma 9, two-sided). -/
def fvo_NonRet (Z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, IsConeTime Z t → Z (vZ Z t) ≠ Z t

/-- Records after all the capped hitting times `fvo_hit b r L N`, `r > 0` rational. -/
def fvo_HitRecords (Z : ℝ → ℝ × ℝ) : Prop :=
  ∀ (b : Sheffield.Burger) (r L : ℚ) (N : ℕ), 0 < r → (r : ℝ) ≤ N →
    fvo_RecordsAt Z (fvo_hit b r L N Z)

/-- The eligible left endpoints in the definition of `A_r` (l.2468): `a ∈ [0,r]` with
`w(u) ≥ w(a)` coordinatewise on `[a, r]`. -/
def fvo_Sset (r : ℝ) (w : ℝ → ℝ × ℝ) : Set ℝ :=
  {a | a ∈ Icc 0 r ∧ ∀ u ∈ Icc a r, (w a).1 ≤ (w u).1 ∧ (w a).2 ≤ (w u).2}

/-- `A_r` (l.2468): the smallest eligible left endpoint. -/
def fvo_A (r : ℝ) (w : ℝ → ℝ × ℝ) : ℝ := sInf (fvo_Sset r w)

/-- `T_r ∧ N` (l.2480): the first `u ∈ [r, N]` at which some coordinate is `≤` its value at `A_r`
(`N` if there is none). -/
def fvo_T (r N : ℝ) (w : ℝ → ℝ × ℝ) : ℝ :=
  sInf {u | u ∈ Icc r N ∧ ((w u).1 ≤ (w (fvo_A r w)).1 ∨ (w u).2 ≤ (w (fvo_A r w)).2 ∨ u = N)}

end FV
