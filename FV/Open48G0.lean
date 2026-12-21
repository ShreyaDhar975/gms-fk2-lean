import FV.Open48

/-!
# FV result 48, graph property: definitions

Objects for the proof of the graph property `fvp_k_OpenGraph1` (Prop. `fv-transfer`, mark part,
l.4785–4813, with the affine-window stability paragraph l.4600–4661).

* `fvp_g_blockCand M Y`: the flexible-order intervals of the block word `Y_{-M} ⋯ Y_{-1}` (an
  `F` at `j` matched to a burger at `a`, `-M ≤ a < j ≤ -1`), in the backwards block
  normalization of `fvt_B M` (index `k` ↦ time `(-1-k)/M`): the interval `[(-1-j)/M, -a/M]`,
  direction by the type of `Y_a`.
* `fvp_g_blockMark M Y win`: the maximal such interval in the window `win` containing `x`
  (`fvt_markOf`, as for `fvt_flexMark`).
* `fvp_g_c n b`, `fvp_g_d n M`: the affine change of time `s_W = c + d s_V` from the block
  normalization of the interior word `X_{b-M} ⋯ X_{b-1}` to the normalization of `W_n`
  (`c = 1 - (b-1)/(2n)`, `d = M/(2n)`); `fvp_g_affW` transports windows backwards and
  `fvp_g_affM` transports marks forwards (fixing the dummy mark `0`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- The flexible-order intervals of the block `Y_{-M} ⋯ Y_{-1}` in backwards block time. -/
def fvp_g_blockCand (M : ℕ) (Y : Seq) : Set (ℝ × ℝ × ℝ) :=
  {c | ∃ a j : ℤ, -(M : ℤ) ≤ a ∧ a < j ∧ j ≤ -1 ∧ Y j = .flex ∧ IsMatch Y a j ∧
    c = ((-1 - (j : ℝ)) / M, -(a : ℝ) / M, if Y a = .burger .H then 1 else 2)}

/-- **Block mark**: the maximal flexible-order interval of the block in the window. -/
def fvp_g_blockMark (M : ℕ) (Y : Seq) (win : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  fvt_markOf {c | fvt_inWin win c ∧ c ∈ fvp_g_blockCand M Y}

/-- Offset of the affine time change, `c = 1 - (b-1)/(2n)`. -/
def fvp_g_c (n b : ℕ) : ℝ := 1 - ((b : ℝ) - 1) / (2 * n)

/-- Slope of the affine time change, `d = M/(2n)`. -/
def fvp_g_d (n M : ℕ) : ℝ := (M : ℝ) / (2 * n)

/-- A window transported to block time: `(w - c)/d` coordinatewise. -/
def fvp_g_affW (c d : ℝ) (win : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((win.1 - c) / d, (win.2.1 - c) / d, (win.2.2 - c) / d)

/-- A mark transported from block time: `s ↦ c + d s` on the endpoints, the dummy `0` fixed. -/
def fvp_g_affM (c d : ℝ) (m : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if m = 0 then 0 else (c + d * m.1, c + d * m.2.1, m.2.2)

end FV
