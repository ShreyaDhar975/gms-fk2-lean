import FV.OuterBoundaryTree
import FV.ShieldAtoms
import FV.ShieldWalkSurv

/-!
# FV §6 (results 17-21): shared definitions and interface statements

Source: `source/finite_volume_proof_reviewed.tex`, l.1828-2450.

This file fixes the objects shared by the files `FV/Outer*.lean`:

* **Walks.** `fvc_ps ξ n = ξ 0 + ⋯ + ξ (n-1)`; the ladder functional `fvc_walkB` of
  `FV/OuterBoundaryTree.lean` (`B(s_0,…,s_n)`, l.2196) is applied to such partial sums.
  `fvc_treeBigSeq x` is the event `{∃ n < T, B(S_0,…,S_n) > x}` (`T` = hitting time of `-1`).
* **Backward decorated forest (§6.2, l.1917-2012).** We use the backward atom decomposition
  `fvd_A_atoms` of `FV/ShieldAtomsBase.lean` (reading `X_{-1}, X_{-2}, …`). The paper's walk
  `ζ` for one colour is `fvd_Swalk (fvd_A_atoms X) t` (atoms of the other colour give `0`,
  which the paper retains). The paper uses the cheeseburger coordinate and the records
  `J^C`; we use the hamburger one and `J^H = GMS.FK2.JH` (colour symmetry); the cheeseburger
  version follows by `swapSeq`. Trees are the excursions between successive records:
  tree `k` (0-based) starts at raw time `fvc_J X k` (`J_0 = 0`, `J_k = J_k^H`).
  `fvc_KN X N` (`K_N`) and `fvc_TN X N` (`T_N`) are as in l.1996-2000.
* **Forward blocks (§6.3, l.2128-2228).** `fvc_tau X r` (`τ_r`) is the first `j` with `r`
  flexible orders in `R(X_1 ⋯ X_j)`. Block `r ≥ 1` is `Y_r F` with
  `Y_r = X_{τ_{r-1}+1} ⋯ X_{τ_r - 1}`. `Y_r` is parsed backwards by the atoms of
  `shiftBy τ_r X`; `fvc_blkN X r` is its number of atoms. `B_r^t = B(S^t)` (atom time; the zero
  steps of the other colour do not change `B`), `B_r = B_r^H + B_r^C`, `H_r, C_r` the typed order
  counts of `R(Y_r)`, `Q_r = H_r + C_r + 1`.
* **Outer perimeter (word level).** For an `F`-time `o` (envelope `[φ(o), o]`):
  `GMS.FK.isetO X o` is the set `I` of outward maximal subexcursions (GMSI Lemma 2.8,
  `prop-extra-bubbles-discrete`), `fvc_U X o` the set `U` of GMSI Lemma 2.7, and
  `fvc_outerLen X o` is the right side of GMSI eq. `(eqn-nu-discrete)`:
  `-|X(θ̃,θ)| + Σ_{i∈I} (|X(φ(i),i)| + 1) + 2 #U + 1`.
  `fvc_leftLen`/`fvc_rightLen` are the left/right parts of FV eq. `(outer-positive-sum)`.
  `fvc_rootOK X o`: `o` is an `F`-time with `φ(o) ≤ 0 < o` (the bubble `λ([φ(o),o-1])`
  contains the root edge `λ(0)`) and no outward bubble contains the root edge, i.e.
  `λ(0) ∈ M^∞(L(o))` (`GMS.FK.Minf_eq`). Every loop surrounding the root (`0 ∈ M^in`) is
  `L(o)` for such an `o` (`GMS.FK.surr_classify`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

/-! ## Walks -/

/-- Partial sums `S_n = ξ_0 + ⋯ + ξ_{n-1}`. -/
def fvc_ps (ξ : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, ξ i

/-- `{∃ n < T, B(S_0,…,S_n) > x}` for the walk with increments `ξ`; `n < T` means
`S_m ≥ 0` for `m ≤ n` (`T` = first visit to `-1`; the walks used are skip-free). -/
def fvc_treeBigSeq (x : ℝ) : Set (ℕ → ℤ) :=
  {ξ | ∃ n, (∀ m ≤ n, 0 ≤ fvc_ps ξ m) ∧ x < (fvc_walkB (fvc_ps ξ) n : ℝ)}

/-- **Interface (eq. `fp-tree-max`, l.2245, via Lemma 16).** For an iid walk with step law `ν`
supported on `[-1,∞)`, mean zero (`∑ d ν{d-1} = 1`) and `ν ≠ δ₀`,
`P[max_{n<T} B(S_0,…,S_n) > x] ≤ C/(x+1)`. Proved in `FV/OuterLuk.lean`. -/
def fvc_StmtTreeMax : Prop :=
  ∀ (ν : Measure ℤ) [IsProbabilityMeasure ν], ν {z | z < -1} = 0 →
    (∑' d : ℕ, (d : ℝ≥0∞) * ν {(d : ℤ) - 1}) = 1 → ν {0} ≠ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      ((Measure.infinitePi fun _ : ℕ => ν) (fvc_treeBigSeq x)).toReal ≤ C / (x + 1)

/-- **Interface (`E Ξ = 1`, l.1933-1940, Sheffield Lemma 3.1 / `χ = 2`).** The step law of
eq. `rw-step` has mean zero. Proved in `FV/OuterLuk.lean`. -/
def fvc_StmtXiMean : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    (∑' d : ℕ, (d : ℝ≥0∞) * fvd_stepLaw p {(d : ℤ) - 1}) = 1

/-! ## The backward decorated forest -/

/-- `J_k`: `J_0 = 0`, `J_k = J_k^H` (the `k`-th hamburger record of the backward word). -/
def fvc_J (X : Seq) (k : ℕ) : ℕ := if k = 0 then 0 else GMS.FK2.JH X k

/-- `K_N = inf {k : D_1 + ⋯ + D_k ≥ N}` (l.1996). -/
def fvc_KN (X : Seq) (N : ℕ) : ℕ := sInf {k | N ≤ fvc_J X k}

/-- `T_N = D_1 + ⋯ + D_{K_N}` (l.1997). -/
def fvc_TN (X : Seq) (N : ℕ) : ℕ := fvc_J X (fvc_KN X N)

/-- The first tree of the backward forest of `X` (anchored at `0`, hamburger coordinate) has a
vertex with `B(v) > x`: `∃ n < T, B(S^H_0,…,S^H_n) > x` (l.2239-2245). -/
def fvc_treeBig (X : Seq) (x : ℝ) : Prop :=
  ∃ n, (∀ m ≤ n, 0 ≤ fvd_SH (fvd_A_atoms X) m) ∧
    x < (fvc_walkB (fvd_SH (fvd_A_atoms X)) n : ℝ)

/-! ## Forward blocks -/

/-- `τ_r` exists: some prefix `R(X_1 ⋯ X_j)` has exactly `r` flexible orders. -/
def fvc_tauOK (X : Seq) (r : ℕ) : Prop := ∃ j : ℕ, cF (window X 1 j) = r

/-- `τ_r` (l.2131): the first `j` with `r` flexible orders in `R(X_1 ⋯ X_j)` (`τ_0 = 0`; junk
value `0`). -/
def fvc_tau (X : Seq) (r : ℕ) : ℕ := if h : fvc_tauOK X r then Nat.find h else 0

/-- Raw length `τ_r - τ_{r-1} - 1` of `Y_r`. -/
def fvc_blkLen (X : Seq) (r : ℕ) : ℕ := fvc_tau X r - 1 - fvc_tau X (r - 1)

/-- The word read backwards from `X_{τ_r - 1}`. -/
def fvc_blkSeq (X : Seq) (r : ℕ) : Seq := shiftBy (fvc_tau X r : ℤ) X

/-- Number of backward atoms of `Y_r` (junk `0`). -/
def fvc_blkN (X : Seq) (r : ℕ) : ℕ :=
  if h : ∃ n, fvd_A_time n (fvc_blkSeq X r) = fvc_blkLen X r then Nat.find h else 0

/-- `B_r^t = B(S^{(r),t})` (l.2203) for the colour `t` (`true` = `H`). -/
def fvc_blkBt (X : Seq) (r : ℕ) (t : Bool) : ℤ :=
  fvc_walkB (fvd_Swalk (fvd_A_atoms (fvc_blkSeq X r)) t) (fvc_blkN X r)

/-- `B_r = B_r^H + B_r^C`. -/
def fvc_blkB (X : Seq) (r : ℕ) : ℤ := fvc_blkBt X r true + fvc_blkBt X r false

/-- Typed order counts `H_r`, `C_r` of `R(Y_r)`. -/
def fvc_blkCnt (X : Seq) (r : ℕ) (b : Burger) : ℕ :=
  cO (window X ((fvc_tau X (r - 1) : ℤ) + 1) ((fvc_tau X r : ℤ) - 1)) b

/-- `Q_r = H_r + C_r + 1`. -/
def fvc_blkQ (X : Seq) (r : ℕ) : ℤ := fvc_blkCnt X r .H + fvc_blkCnt X r .C + 1

/-- `γ = 2 - 1/β = 2 - 2μ` (l.2108). -/
def fvc_gamma (p : unitInterval) : ℝ := 2 - 1 / fvd_beta p

/-- **Interface: Lemma 19 (`lem:fp-tails`, l.2229)** for the first block. Proved in
`FV/OuterForward.lean`. -/
def fvc_StmtFpTails (p : unitInterval) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℝ, 1 ≤ x →
    (mu p {X | x < (fvc_blkB X 1 : ℝ)}).toReal ≤ C * x ^ (-fvc_gamma p) ∧
      c * x ^ (-fvc_gamma p) ≤ (mu p {X | x < (fvc_blkCnt X 1 .C : ℝ)}).toReal

/-! ## The outer perimeter (word level) -/

/-- `o` is an `F`-time whose bubble contains the root edge `λ(0)` (`φ(o) ≤ 0 < o`), and no
outward bubble `i ∈ I(o)` contains it (`λ(0) ∈ M^∞(L(o))`). -/
def fvc_rootOK (X : Seq) (o : ℤ) : Prop :=
  IsFT X o ∧ mOf X o ≤ 0 ∧ 0 < o ∧ ∀ i ∈ GMS.FK.isetO X o, ¬ (mOf X i ≤ 0 ∧ 0 < i)

/-- `U` of GMSI Lemma 2.7: orders `u ∈ (φ(o), o)` of the type opposite to the burger at `φ(o)`,
matched before `φ(o)`, not inside any outward bubble `[φ(i), i]`, `i ∈ I(o)`. -/
def fvc_U (X : Seq) (o : ℤ) : Finset ℤ :=
  (Finset.Ioo (mOf X o) o).filter (fun u => X u = .order (fdir X o).swap ∧
    mOf X u < mOf X o ∧ ∀ i ∈ GMS.FK.isetO X o, ¬ (mOf X i < u ∧ u < i))

/-- `Ξ_i = |X(φ(i), i)|`, the reduced length of the bubble of `i`. -/
def fvc_Xi (X : Seq) (i : ℤ) : ℤ := (window X (mOf X i) i).orders.length

/-- `K_env`: the number of reduced orders of the bubble `i` matched before `φ(o)`. -/
def fvc_kk (X : Seq) (o i : ℤ) : ℤ := ((outerOrders X i) ∩ {q | mOf X q < mOf X o}).ncard

/-- The outer perimeter `Len(∂M^∞(L(o)))`, by the formula `(eqn-nu-discrete)` of GMSI
Lemma 2.7. -/
def fvc_outerLen (X : Seq) (o : ℤ) : ℤ :=
  -((window X (mOf X o) o).orders.length : ℤ) +
    ∑ i ∈ GMS.FK.isetO X o, (fvc_Xi X i + 1) + 2 * ((fvc_U X o).card : ℤ) + 1

/-- Left part of `(outer-positive-sum)`: bubbles with terminal index `≤ 0`, orders at `≤ 0`. -/
def fvc_leftLen (X : Seq) (o : ℤ) : ℤ :=
  ∑ i ∈ (GMS.FK.isetO X o).filter (· ≤ 0), (fvc_Xi X i + 1 - fvc_kk X o i) +
    (((fvc_U X o).filter (· ≤ 0)).card : ℤ)

/-- Right part of `(outer-positive-sum)`: bubbles with entrance index `≥ 1`, orders at `≥ 1`. -/
def fvc_rightLen (X : Seq) (o : ℤ) : ℤ :=
  ∑ i ∈ (GMS.FK.isetO X o).filter (fun i => 0 < mOf X i), (fvc_Xi X i + 1 - fvc_kk X o i) +
    (((fvc_U X o).filter (0 < ·)).card : ℤ)

/-- The a.s. regularity of the word used by the deterministic arguments. -/
def fvc_Good (X : Seq) : Prop :=
  GMS.LP.AllM X ∧ (∀ k, Y X k ≠ .flex) ∧ ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X)

end FV
