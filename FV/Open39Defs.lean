import FV.LargeBlockCentered
import GMSConeTimes.LoopThm

/-!
# FV Lemma 39, centred estimate: shared definitions for `FV/Open39*.lean`

Source: `source/finite_volume_proof_reviewed.tex`, l.4040-4124.

* `fvs_RootTypes Z`: root cone times (`RootC`: cone intervals `[v_Z(t), t] ∋ 0`, `v_Z(t) < 0 < t`)
  of both directions (left, `IsLeftConeTime`, and not left) at arbitrarily small and arbitrarily
  large terminal times (l.4058-4073 for small scales).
* `fvs_Shrink Z σ`: the limiting envelopes `[v_Z(σⱼ), σⱼ]` shrink to `0` at the small-scale end.
* `fvs_Shift Z Xs σ bs`: the conclusion of GMS I's `Good.inner_outer` for the index shift `bs`.
* `fvs_Q Z Xs d a e b`: the pathwise event from which the core event follows for large `n`.
* `fvs_CoreL`: `fvl_c_Core` without the upper half of the qualification of `θ₀` (which comes from
  FV Result 21 at scale `D`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

/-- Root cone times of both directions at arbitrarily small and arbitrarily large scales. -/
def fvs_RootTypes (Z : ℝ → ℝ × ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℝ,
    (∃ t, RootC Z t ∧ IsLeftConeTime Z t ∧ t < ε) ∧
    (∃ t, RootC Z t ∧ ¬ IsLeftConeTime Z t ∧ t < ε) ∧
    (∃ t, RootC Z t ∧ IsLeftConeTime Z t ∧ M < t) ∧
    (∃ t, RootC Z t ∧ ¬ IsLeftConeTime Z t ∧ M < t)

/-- Shrinking of the limiting envelopes at the small-scale end of the enumeration. -/
def fvs_Shrink (Z : ℝ → ℝ × ℝ) (σ : ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℤ, -ε < vZ Z (σ j) ∧ σ j < ε

/-- The conclusion of `GMS.LP.Good.inner_outer` for the shift `bs`. -/
def fvs_Shift (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) (σ : ℤ → ℝ) (bs : ℕ → ℤ) : Prop :=
  ∀ j : ℤ, SwitchApprox Z Xs (predC Z (σ j)) (σ j)
      (fun n => iotaD (Xs n) (j + bs n)) (fun n => thetaD (Xs n) (j + bs n)) ∧
    ∀ᶠ n in atTop, (cnt (Xs n) (iotaD (Xs n) (j + bs n)) : ℤ) = j + bs n

/-- The scaled liminf of the outer perimeter of loop `j` (shift `bs`) exceeds `c₀`. -/
def fvs_LenGt (Xs : ℕ → Seq) (bs : ℕ → ℤ) (j : ℤ) (c₀ : ℝ) : Prop :=
  ∃ c > c₀, ∀ᶠ n in atTop, c ≤ (fvc_outerLen (Xs n) (thetaD (Xs n) (j + bs n)) : ℝ) / √(n : ℝ)

/-- **The pathwise event** (l.4087-4119): an enumeration with a shift; two limiting loops
`j₀ < j₁`, `j₀` of hamburger type with liminf perimeter `> a`, the envelope of `j₁` inside
`(-d, d)`; a loop `k` with envelope inside `(-e, e)`; all loops in `[k, j₁]` have liminf
perimeter `> b`. -/
def fvs_Q (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) (d a e b : ℝ) : Prop :=
  ∃ σ : ℤ → ℝ, StartEnum Z σ ∧ ∃ bs : ℕ → ℤ, fvs_Shift Z Xs σ bs ∧
    ∃ j₀ j₁ k : ℤ, j₀ < j₁ ∧ bdir Z (σ j₀) = .H ∧
      -d < vZ Z (σ j₁) ∧ σ j₁ < d ∧ -e < vZ Z (σ k) ∧ σ k < e ∧
      fvs_LenGt Xs bs j₀ a ∧ ∀ j : ℤ, k ≤ j → j ≤ j₁ → fvs_LenGt Xs bs j b

/-- The core event with only the lower qualification bound for `θ₀`. -/
def fvs_CoreL (X : Seq) (D N : ℤ) (r : ℕ) (a b : ℝ) : Prop :=
  ∃ ι₀ θ₀ ι₁ θ₁, fvl_sw X 0 ι₀ θ₀ ∧ fdir X θ₀ = .H ∧
    a * Real.sqrt r ≤ ((fvc_outerLen X θ₀).toNat : ℝ) - 1 ∧
    fvl_sw X 0 ι₁ θ₁ ∧ ι₀ < ι₁ ∧ -D ≤ mOf X θ₁ ∧ θ₁ ≤ D ∧
    ∀ ι θ, fvl_sw X 0 ι θ → ι ≤ ι₁ → ¬ (-N ≤ mOf X θ ∧ θ ≤ N) →
      b * Real.sqrt r ≤ (fvc_outerLen X θ : ℝ) - 1

end FV
