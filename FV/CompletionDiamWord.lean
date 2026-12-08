import FV.CompletionDefs

/-!
# FV result 36, deterministic word layer

Deterministic facts used in the proof of Proposition `lc-final-diameter` (tex l.3702-3756) and in
the "approximate-window event" paragraph at the end of the proof of Lemma `lc-compact-buffer`
(tex l.3677-3700):

* subadditivity of reduced length along a split of a backward window (`fve_D_split_len`);
* count bounds for the fresh word `y` between a burger-free history `R(x)` and a burger-free
  reduced word `z = R(yx)` (`fve_D_fresh_counts`): its burger counts are within
  `[h(x) − h(z), h(x) + f(x)]` (resp. `c`), its orders are dominated by those of `z`;
* the resulting deterministic inclusion into the GSII corner event for the shifted fresh word
  (`fve_D_cEv_fresh`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_D_foldl_fill_prefix (os : List Demand) :
    ∀ s : Reduced, s.orders <+: (os.foldl Reduced.fill s).orders := by
  induction os with
  | nil => intro s; exact List.prefix_refl _
  | cons o os ih => intro s; exact (Sheffield.Proved.fill_orders s o).trans (ih _)

lemma fve_D_cO_le_concat (r t : Reduced) (b : Burger) : cO r b ≤ cO (concatR r t) b :=
  (fve_D_foldl_fill_prefix t.orders r).sublist.count_le _

lemma fve_D_cF_le_concat (r t : Reduced) : cF r ≤ cF (concatR r t) :=
  (fve_D_foldl_fill_prefix t.orders r).sublist.count_le _

/-- Count bounds for the fresh word: `r = R(y)`, `t = R(x)` burger-free, `z = R(yx)` burger-free. -/
lemma fve_D_fresh_counts (r t : Reduced) (ht : t.burgers = []) (hz : (concatR r t).burgers = [])
    (b : Burger) :
    cB r b ≤ cO t b + cF t ∧ cO t b ≤ cB r b + cO (concatR r t) b ∧
      cO r b ≤ cO (concatR r t) b ∧ cF r ≤ cF (concatR r t) := by
  obtain ⟨h1, h2⟩ := ep5R_concat_d r t b
  have hcr := fve_D_cO_le_concat r t b
  have htB : cB t b = 0 := by simp [cB, ht]
  have hzB : cB (concatR r t) b = 0 := by simp [cB, hz]
  unfold NoTube.dX at h1 h2
  rw [htB] at h1 h2; rw [hzB] at h1 h2
  have hcr' : (cO r b : ℝ) ≤ cO (concatR r t) b := by exact_mod_cast hcr
  refine ⟨?_, ?_, hcr, fve_D_cF_le_concat r t⟩
  · have : (cB r b : ℝ) ≤ cO t b + cF t := by push_cast at h2; linarith
    exact_mod_cast this
  · have : (cO t b : ℝ) ≤ cB r b + cO (concatR r t) b := by push_cast at h1; linarith
    exact_mod_cast this

/-- Splitting a backward window `X(−j, −m−1)` at `s ∈ [m, j]`. -/
lemma fve_D_split (X : Seq) {m s j : ℕ} (hms : m ≤ s) (hsj : s ≤ j) :
    window X (-(j : ℤ)) (-(m : ℤ) - 1) =
      concatR (window X (-(j : ℤ)) (-(s : ℤ) - 1)) (window X (-(s : ℤ)) (-(m : ℤ) - 1)) := by
  have h := window_concatR X (a := -(j : ℤ)) (c := -(s : ℤ) - 1) (t := -(m : ℤ) - 1)
    (by omega) (by omega)
  rw [show -(s : ℤ) - 1 + 1 = -(s : ℤ) by ring] at h
  exact h

/-- Subadditivity of reduced length along the split. -/
lemma fve_D_split_len (X : Seq) {m s j : ℕ} (hms : m ≤ s) (hsj : s ≤ j) :
    (window X (-(j : ℤ)) (-(m : ℤ) - 1)).length ≤
      (window X (-(j : ℤ)) (-(s : ℤ) - 1)).length + (window X (-(s : ℤ)) (-(m : ℤ) - 1)).length := by
  rw [fve_D_split X hms hsj]; exact cr_concat_le _ _

/-- The empty window. -/
lemma fve_D_window_self (X : Seq) (m : ℕ) : (window X (-(m : ℤ)) (-(m : ℤ) - 1)).length = 0 := by
  have h := window_len_le X (-(m : ℤ)) (-(m : ℤ) - 1)
  have e : (-(m : ℤ) - 1 - -(m : ℤ) + 1).toNat = 0 := by omega
  rw [e] at h; omega

/-- The fresh word after `m`: `Y = ep5R_sh m X`, with `Y(−j,−1) = X(−m−j, −m−1)`. -/
lemma fve_D_window_sh (X : Seq) (m j : ℕ) :
    window (ep5R_sh m X) (-(j : ℤ)) (-1) = window X (-((m + j : ℕ) : ℤ)) (-(m : ℤ) - 1) := by
  have := ep5R_w_sh X m j
  simpa [ep5_w, ep5R_blk] using this

/-- The whole window `X(−s,−1)` is the concatenation of the fresh word and `X(−m,−1)`. -/
lemma fve_D_window_concat (X : Seq) {m s : ℕ} (hms : m ≤ s) :
    window X (-(s : ℤ)) (-1) =
      concatR (window X (-(s : ℤ)) (-(m : ℤ) - 1)) (window X (-(m : ℤ)) (-1)) := by
  have h := window_concatR X (a := -(s : ℤ)) (c := -(m : ℤ) - 1) (t := -1) (by omega) (by omega)
  rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h
  exact h

/-- **Deterministic inclusion into the corner event** (tex l.3677-3700): if `R(x) = X(−m,−1)` and
`z = X(−s,−1)` are burger-free, the time `s − m` lies in the window, `h' ≥ h(x) + f(x)`,
`h' + h(z) ≤ h(x) + r` (and likewise for `c`), and the orders of `z` (typed plus flexible) are at
most `r`, then the fresh word `Y = θ^{−m}X` satisfies the corner-event condition at `s − m`. -/
lemma fve_D_cEv_fresh (X : Seq) {m s n' k' R h' c' : ℕ} (hms : m ≤ s)
    (ht : (window X (-(m : ℤ)) (-1)).burgers = []) (hz : (window X (-(s : ℤ)) (-1)).burgers = [])
    (h1 : 1 ≤ s - m) (hk : n' - k' ≤ s - m) (hn : s - m ≤ n')
    (hH1 : cO (window X (-(m : ℤ)) (-1)) .H + cF (window X (-(m : ℤ)) (-1)) ≤ h')
    (hH2 : h' + cO (window X (-(s : ℤ)) (-1)) .H ≤ cO (window X (-(m : ℤ)) (-1)) .H + R)
    (hC1 : cO (window X (-(m : ℤ)) (-1)) .C + cF (window X (-(m : ℤ)) (-1)) ≤ c')
    (hC2 : c' + cO (window X (-(s : ℤ)) (-1)) .C ≤ cO (window X (-(m : ℤ)) (-1)) .C + R)
    (hOH : cO (window X (-(s : ℤ)) (-1)) .H + cF (window X (-(s : ℤ)) (-1)) ≤ R)
    (hOC : cO (window X (-(s : ℤ)) (-1)) .C + cF (window X (-(s : ℤ)) (-1)) ≤ R) :
    cEv n' k' R h' c' (ep5R_sh m X) (s - m) := by
  have hw : window (ep5R_sh m X) (-((s - m : ℕ) : ℤ)) (-1) =
      window X (-(s : ℤ)) (-(m : ℤ) - 1) := by
    rw [fve_D_window_sh]; congr 2; push_cast [Nat.add_sub_cancel' hms]; ring_nf
  have hzc := fve_D_window_concat X hms
  set r := window X (-(s : ℤ)) (-(m : ℤ) - 1)
  set t := window X (-(m : ℤ)) (-1)
  rw [hzc] at hz hH2 hC2 hOH hOC
  obtain ⟨aH, bH, cH, dH⟩ := fve_D_fresh_counts r t ht hz .H
  obtain ⟨aC, bC, cC, dC⟩ := fve_D_fresh_counts r t ht hz .C
  unfold cEv NH NC
  rw [hw]
  refine ⟨h1, hk, hn, by omega, by omega, by omega, by omega, by omega, by omega⟩

end FV
