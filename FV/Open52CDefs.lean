import FV.Open52C1
import FV.Open52BDefs
import FV.TransferDefs
import FV.BulkDefs

/-!
# FV §15 (`fvf_Core52`), part C: the discrete selection / decomposition machinery — definitions

Source: `source/finite_volume_proof_reviewed.tex` l.5262–5456 (§15), l.4382–4478 (§11).

This chunk provides the discrete machinery used by the final assembly of `fvf_Core52`
(see the route in `FV/Open52Defs.lean`):

* **(C-I) Structure of the selected interval** (`FV/Open52C2.lean`): the discrete mark
  `fvt_flexMark n X win` of result 48 is realized by a unique flexible-order interval `[a,b]`
  (`X_b = F`, `φ(b) = a`), with normalized endpoints `(1 - b/(2n), 1 - (a-1)/(2n))` and direction
  `1` iff `X_a = H`; the selection is an instance of `SelEvent` of Lemma `lem:er-selected`
  (after a global colour swap for direction `2`).
* **(C-II) Path identity** (`FV/Open52C4.lean`): on the selected interval,
  `Zⁿ(t) = w + √λ • σ(bp(r))`, `w = n^{-1/2} D(b-1)`, `λ = (b-a)/n`, `κ = (b-1)/n`,
  `r = (κ - t)/λ`, `bp = fvq_bp (b-a)` of the embedded interior, `σ` the coordinate swap for
  direction `2`.
* **(C-III) Decomposition** (`FV/Open52C6.lean`): conditioning on the exterior, the
  selected data and the first `j₀` backwards letters of the (embedded) interior reduces any
  estimate of `E_{ℚₙ}[Ξ ; Reg]` to the cell estimates for the iid continuation conditioned on
  `A_M^ℓ` (`fvf_A`), which is the form of `fvqb_StmtCAT2`.

## Conventions
* `win = (a₀, b₀, x)` is a window of result 48 (`fvt_WinOK`). DEVIATION (necessary): the centre
  `x` must avoid the lattice `1 - ℤ/(2n)` (`fvqc_offLattice n x`, e.g. `x` irrational). For
  `x = 1/2` ("the middle index") two flexible-order intervals `[a, n]`, `[n+1, b]` can touch at
  the centre; then the discrete mark `fvt_flexMark` (smallest left end, largest right end) is not
  realized by any interval. Off the lattice, all window candidates are nested
  (`fvqc_nested`), and the mark is the maximal one.
* The direction is a `Bool` `h` (`true`: hamburger type, mark direction `1`). `fvqc_sw h` is the
  identity for `h = true` and the colour swap `swapSeq` for `h = false`. All statements about the
  interior are made for the swapped word `fvqc_sw h X`, in which the selected interval is of
  hamburger type.
* `fvqc_emb h b X = shiftBy b (fvqc_sw h X)`: the interior `X_a ⋯ X_{b-1}` (colour-swapped for
  `h = false`) sits at positions `-M ⋯ -1`, `M = b - a`.
* `fvqc_theta n h a b X = (w, λ, κ, h)`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- The window centre `x` avoids the lattice `1 - ℤ/(2n)`. -/
def fvqc_offLattice (n : ℕ) (x : ℝ) : Prop := ∀ k : ℤ, (k : ℝ) ≠ 2 * n * (1 - x)

/-- The selection condition on a flexible order at `j` with matching data `d`: it is matched
(to `m ≥ 1`) and its normalized interval `[1 - j/(2n), 1 - (m-1)/(2n)]` satisfies the window
condition `a₀ < s ≤ x ≤ e < b₀` of result 48. -/
def fvqc_cond (n : ℕ) (win : ℝ × ℝ × ℝ) (j : ℤ) (d : Option (ℤ × Sym × ℕ)) : Prop :=
  ∃ m s k, d = some (m, s, k) ∧ 1 ≤ m ∧
    fvt_inWin win (1 - (j : ℝ) / (2 * n), 1 - ((m : ℝ) - 1) / (2 * n), 0)

/-- Hamburger-type selection event: `[a,b]` is the maximal flexible-order interval of the
window (the window candidate with the largest `b`), `X_a = H`, reduced length `l`. -/
def fvqc_selH (n : ℕ) (win : ℝ × ℝ × ℝ) (a b : ℤ) (l : ℕ) : Set Seq :=
  SelEvent (2 * n) (fvqc_cond n win) (fun _ _ => True) a b l

/-- Identity (`h = true`) or colour swap (`h = false`). -/
def fvqc_sw (h : Bool) (X : Seq) : Seq := if h then X else swapSeq X

/-- The selection event with direction `h`. -/
def fvqc_sel (n : ℕ) (win : ℝ × ℝ × ℝ) (h : Bool) (a b : ℤ) (l : ℕ) : Set Seq :=
  {X | fvqc_sw h X ∈ fvqc_selH n win a b l}

/-- The embedded (colour-normalized) interior: `X_a ⋯ X_{b-1}` at positions `-(b-a) ⋯ -1`. -/
def fvqc_emb (h : Bool) (b : ℤ) (X : Seq) : Seq := VC.shiftBy b (fvqc_sw h X)

/-- Coordinate swap on `ℝ²` for `h = false`. -/
def fvqc_sig (h : Bool) (v : ℝ × ℝ) : ℝ × ℝ := if h then v else v.swap

/-- The parameter type `θ = (w, λ, κ, h)`. -/
abbrev fvqc_Θ : Type := (ℝ × ℝ) × ℝ × ℝ × Bool

/-- `θ = (w, λ, κ, h)` with `w = n^{-1/2} D(b-1)`, `λ = (b-a)/n`, `κ = (b-1)/n`. -/
def fvqc_theta (n : ℕ) (h : Bool) (a b : ℤ) (X : Seq) : fvqc_Θ :=
  ((Real.sqrt n)⁻¹ • GMS.Dint X (b - 1), ((b : ℝ) - a) / n, ((b : ℝ) - 1) / n, h)

/-- `(d(m), d*(m))`, the integer walk `D(m)`. -/
def fvqc_dpair (X : Seq) (m : ℤ) : ℤ × ℤ := (GMS.dWalk X m, GMS.dStarWalk X m)

/-- The exterior form of `θ`: `w` computed as `n^{-1/2}(D(a-1) + σ_h(1, -l))`. On the regular
event (and when no flexible order is unresolved, `μ`-a.s.) it equals `fvqc_theta`
(`fvqc_theta_eq_thetaE`); unlike `fvqc_theta` it is invariant under every interior replacement,
which is why it is used in the definition of the regular event. -/
def fvqc_thetaE (n : ℕ) (h : Bool) (a b : ℤ) (l : ℕ) (X : Seq) : fvqc_Θ :=
  ((Real.sqrt n)⁻¹ • ((((fvqc_dpair X (a - 1)).1 : ℝ), ((fvqc_dpair X (a - 1)).2 : ℝ)) +
      fvqc_sig h ((1 : ℝ), -(l : ℝ))),
    ((b : ℝ) - a) / n, ((b : ℝ) - 1) / n, h)

/-- Conditions on the first `j₀` backwards letters of the embedded interior `X'`
(prefix-determined): `(H, C)(x₀)/√M ∈ K₀` and `F_j ≤ M^ν / 2` for `j ≤ j₀`. -/
def fvqc_prefOK (M : ℕ) (t ν : ℝ) (K₀ : Set (ℝ × ℝ)) (X' : Seq) : Prop :=
  ((fvq_h (Sheffield.segment X' (-(fvq_j0 M t : ℤ)) (-1)) : ℝ) / Real.sqrt M,
      (fvq_c (Sheffield.segment X' (-(fvq_j0 M t : ℤ)) (-1)) : ℝ) / Real.sqrt M) ∈ K₀ ∧
    ∀ j ≤ fvq_j0 M t, (fvf_F X' j : ℝ) ≤ (M : ℝ) ^ ν / 2

/-- One cell of the regular event (fixed direction, interval and boundary length):
the selection, the empty-word event `E_n`, the exterior condition `θ ∈ Sθ`, the regularized
interior event `A_M^ℓ` (`fvf_A`), the prefix conditions, and `ℓ/√M ∈ [bl, bl⁻¹]`. -/
def fvqc_RegCell (n : ℕ) (win : ℝ × ℝ × ℝ) (t R b α ν : ℝ) (Sθ : Set fvqc_Θ)
    (K₀ : Set (ℝ × ℝ)) (bl : ℝ) (h : Bool) (a b' : ℤ) (l : ℕ) : Set Seq :=
  {X | X ∈ fvqc_sel n win h a b' l ∧ X ∈ EmptyEvent n ∧ fvqc_thetaE n h a b' l X ∈ Sθ ∧
    fvqc_emb h b' X ∈ fvf_A (b' - a).toNat l t R b α ν ∧
    fvqc_prefOK (b' - a).toNat t ν K₀ (fvqc_emb h b' X) ∧
    bl ≤ (l : ℝ) / Real.sqrt ((b' - a).toNat : ℕ) ∧
    (l : ℝ) / Real.sqrt ((b' - a).toNat : ℕ) ≤ bl⁻¹}

/-- **The regular event `Reg_n`.** -/
def fvqc_Reg (n : ℕ) (win : ℝ × ℝ × ℝ) (t R b α ν : ℝ) (Sθ : Set fvqc_Θ)
    (K₀ : Set (ℝ × ℝ)) (bl : ℝ) : Set Seq :=
  ⋃ (h : Bool) (a : ℤ) (b' : ℤ) (l : ℕ), fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l

/-- An admissible cell `(M, ℓ, x₀, θ)`: realized by some `X ∈ Reg_n` without unresolved
flexible orders, with interval length `M = b - a`, boundary length `ℓ`, embedded prefix `x₀` and
parameter `θ = fvqc_theta n h a b X`. -/
def fvqc_Adm (n : ℕ) (win : ℝ × ℝ × ℝ) (t R b α ν : ℝ) (Sθ : Set fvqc_Θ)
    (K₀ : Set (ℝ × ℝ)) (bl : ℝ) (M l : ℕ) (x₀ : List Sym) (θ : fvqc_Θ) : Prop :=
  ∃ (h : Bool) (a b' : ℤ) (X : Seq), X ∈ fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l ∧
    (∀ k, Y X k ≠ .flex) ∧ M = (b' - a).toNat ∧
    x₀ = Sheffield.segment (fvqc_emb h b' X) (-(fvq_j0 M t : ℤ)) (-1) ∧
    θ = fvqc_theta n h a b' X

end FV
