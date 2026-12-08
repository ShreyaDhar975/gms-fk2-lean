import FV.RenewalMaxShift

/-!
# FV §4 `sec:renewal-maximum`: `max V` has no atoms under `Q_{s,v}`

Source: `source/finite_volume_proof_reviewed.tex`, l.1437-1470.

## Main statements
* `FV.fvm_maxV_gt` (in `RenewalMaxEnd.lean`): a.s. `max_{[0,s]} V > max(0, v)` under `Q_{s,v}`.
* `FV.fvb_noAtom`: `P[max_{[0,s]} V = b] = 0` for all `s > 0`, `v`, `b` — exactly the hypothesis
  `hNoAtom` of `FV.renewal_cutoff_LLT`.
* `FV.renewal_cutoff_LLT'`: `renewal_cutoff_LLT` without `hNoAtom`.

## Premises
* One new classical premise `FV.Imported.Blumenthal01Fin4` (Blumenthal's 0-1 law for a standard
  Brownian motion in `ℝ⁴`, `RenewalMaxGerm.lean`).

## Route (deviations from the paper)
* `max V > 0` and `max V > v`: the paper uses absolute continuity of the bridges with respect to
  Brownian motion on initial intervals, and (for `max V > v`) the reversed 4D motion entering a cone.
  Here the bridge is written explicitly as `W(u) − (u/s)W(s)`, so near `u = 0` it differs from the
  driving Brownian motion by a term `O(u)`; a deterministic estimate shows `V(u) > 0` as soon as
  `|W_i(u)| < √u` (`i < 3`) and `W_3(u) > a√u` with `u` small, and by Blumenthal's law this happens
  at arbitrarily small rational times. At `u = s` the same is applied to the time-reversed driving
  motions `W(s) − W(s − ·)` (proved to be Brownian motions, `fvm_rev_isBrownian`).
* No atoms at `b > max(0,v)`: the paper uses the strong Markov property after the first hitting
  of `b`. Here instead the scalar bridge is split as `β = Y + h ξ` with `ξ = β(s/2)` and `h` the tent
  function; `Y` is independent of `ξ` (Gaussian covariance computation, Mathlib's Gaussian-process
  independence criterion) and of the 3D bridge; for fixed `Y` and 3D bridge, `x ↦ max(F + c x h)`
  takes each value `b ≠ max(0,v)` at most once, and `ξ` has no atoms (Fubini).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV

open Sheffield GMS GMS.FK2 GMS.PS GMS.XA

/-- **`max V` has no atoms under `Q_{s,v}`** (FV l.1437-1470): exactly the hypothesis `hNoAtom`
of `renewal_cutoff_LLT`. -/
theorem fvb_noAtom (hBlu : Imported.Blumenthal01Fin4) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₂] (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) :
    ∀ s > 0, ∀ v b : ℝ, P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0 := by
  intro s hs v b
  by_cases hb : b = max 0 v
  · refine measure_mono_null (fun ω (h : fvb_maxV s (fvb_Q p W s v ω) = b) => ?_)
      (ae_iff.1 (fvm_maxV_gt hBlu hp0 hp1 hW hWind hs v))
    show ¬ (max 0 v < fvb_maxV s (fvb_Q p W s v ω))
    rw [h, hb]; exact lt_irrefl _
  · exact fvm_noAtom_off hp0 hp1 hW hWind hs v b hb

/-- **Result 15 (`renewal_cutoff_LLT`) without the no-atom hypothesis.** -/
theorem renewal_cutoff_LLT' (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    (hFP : Imported.FirstPassageBridgePrefix) (hBlu : Imported.Blumenthal01Fin4)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    (S V B : ℝ) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ) (a : ℕ), 1 ≤ k → Even ((k : ℤ) + l + m) →
      (k : ℝ) / (m : ℝ) ^ 2 ≤ S → |(l : ℝ)| / m ≤ V → (a : ℝ) / m ≤ B →
      |(m : ℝ) ^ 3 * (mu p {X | JH X m = k ∧ LH X m = l ∧ NC X (JH X m) ≤ a}).toReal -
        fvb_gcut p P₂ W ((a : ℝ) / m) ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m)| < ε :=
  renewal_cutoff_LLT hSC hLC hHJ hDoney hFP hp0 hp1 P₂ W hW hWind
    (fvb_noAtom hBlu hp0 hp1 P₂ W hW hWind) S V B

end FV
