import FV.TransferDefs
import FV.LargeBlockDefs
import FV.Resample

/-!
# FV result 48 (Prop. `fv-transfer`, l.4675-4808): shared definitions

Objects of the proof of Proposition `fv-transfer`:

* `fvu_OscLe w η δ`: the modulus of continuity of `w ∈ C([0,1],ℝ²)` at scale `η` is `≤ δ`.
* `fvu_r ξ n = ⌊n^ξ⌋₊` (`r_n`).
* `fvu_G n ξ a ε a'` = `E_n ∩ {Prop. 38 good event}` (the event `G_{n,q}` of the proof).
* `fvu_b n ξ a X = ι_n(a)`, `fvu_M n ξ a X = M = b - φ(b)`.
* `fvu_V n ξ a X = B_v` (eq. `fv-backward-block`): the normalized backwards path of the
  interior word `v = X_{a₀} ⋯ X_{b-1}`, i.e. `fvt_B M (shiftBy b X)`.
* `fvu_nu p ξ ε M l`: the law of the backwards block path `fvt_B M` under `ℰ_M^l(ε)`
  (the components of the small-boundary mixture).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- The modulus of continuity of `w` at scale `η` is at most `δ`. -/
def fvu_OscLe (w : fvx_E 1) (η δ : ℝ) : Prop :=
  ∀ s t : Icc (0 : ℝ) 1, |(s : ℝ) - t| ≤ η → ‖w s - w t‖ ≤ δ

/-- The origin of `[0,1]`. -/
def fvu_zero : Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- `r_n = ⌊n^ξ⌋₊`. -/
def fvu_r (ξ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ξ⌋₊

/-- The good event `G_{n,q}`: `E_n` together with the good event of Prop. 38. -/
def fvu_G (n : ℕ) (ξ a ε a' : ℝ) : Set Seq :=
  GMS.FK2.EmptyEvent n ∩ {X | fvl_LB (2 * n) (fvu_r ξ n) a ε ξ a' X}

/-- The selected index `b = ι_n(a)`. -/
def fvu_b (n : ℕ) (ξ a : ℝ) (X : Seq) : ℕ := fvl_iota (2 * n) (fvu_r ξ n) a X

/-- `M = b - φ(b)`. -/
def fvu_M (n : ℕ) (ξ a : ℝ) (X : Seq) : ℕ := fvl_m (2 * n) X (fvu_b n ξ a X)

/-- The interior block path `B_v` (eq. `fv-backward-block`). -/
def fvu_V (n : ℕ) (ξ a : ℝ) (X : Seq) : fvx_E 1 :=
  fvt_B (fvu_M n ξ a X) (shiftBy (fvu_b n ξ a X : ℤ) X)

/-- The component law: `fvt_B M` under `ℰ_M^l(ε)`. -/
def fvu_nu (p : unitInterval) (ξ ε : ℝ) (M l : ℕ) : Measure (fvx_E 1) :=
  ((mu p)[|fve_E ξ ε M l]).map (fvt_B M)

/-- Uniform modulus control of the small-boundary block paths (from result 37). -/
def fvu_BlockOsc (p : unitInterval) (ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ l : ℕ,
    fve_lOK ξ ε₀ M l →
      (mu p)[|fve_E ξ ε₁ M l] {X | ¬ fvu_OscLe (fvt_B M X) η δ} ≤ ENNReal.ofReal ε

end FV
