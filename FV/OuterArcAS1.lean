import FV.OuterArcLiminfDet
import FV.OuterArcPosDet

/-!
# FV Lemma 23 and Prop. 24: deterministic assembly

Source: `source/finite_volume_proof_reviewed.tex`, l.2500-2650.

* `fvo_trans m w`: the translated path `t ↦ w(m + t) - w(m)`, with the agreement lemmas
  `fvo_trans_shiftR` (`shiftR (m+q) w x = w_m(q+x) - w_m(q)` for `x ≥ 0`), `fvo_trans_rev`
  (the reversed processes of `w_m` are the `fvo_rev (m+q) w`), `fvo_hit_congr`,
  `fvo_RecordsAt_congr` (both functionals only look at `[0, ∞)`).
* `fvo_PathProps w`: the bundle of path properties used by Lemma 23 (continuity, strict cone
  times, `liminf = -∞` at `-∞`, non-return, records after the hitting times, the conclusion of
  Lemma 22 for the reversed processes at rational times).
* `fvo_arc_det`: Lemma 23 for a path with `fvo_PathProps` (existence of an outward maximal proper
  cone time in the direction of the run start, and the positive arc).
* `fvo_LoopBubbleConv`: the conclusion of GMS I Lemmas 2.10, 2.11, 2.13 for the root loop family.
* `fvo_outer_liminf_path`: Prop. 24, pathwise.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS GMS.FK2 GMS.PS GMS.XA GMS.LP

noncomputable section

namespace FV

/-! ### Translated paths -/

/-- The translated path `w_m(t) = w(m + t) - w(m)`. -/
def fvo_trans (m : ℝ) (w : PathL) : ℝ → ℝ × ℝ := fun t => w (m + t) - w m

lemma fvo_trans_continuous (m : ℝ) (w : PathL) : Continuous (fvo_trans m w) := by
  unfold fvo_trans; fun_prop

lemma fvo_trans_shiftR (m q : ℝ) (w : PathL) {x : ℝ} (hx : 0 ≤ x) :
    shiftR (m + q) w x = fvo_trans m w (q + x) - fvo_trans m w q := by
  simp only [shiftR_apply, fvo_trans, max_eq_left hx, add_assoc]
  abel

lemma fvo_trans_shiftR0 (m : ℝ) (w : PathL) {x : ℝ} (hx : 0 ≤ x) :
    shiftR m w x = fvo_trans m w x := by
  simp only [shiftR_apply, fvo_trans, max_eq_left hx]

lemma fvo_trans_rev (m q : ℝ) (w : PathL) :
    (fun s => fvo_trans m w (q - max s 0) - fvo_trans m w q) = ⇑(fvo_rev (m + q) w) := by
  funext s
  simp only [fvo_rev_apply, fvo_trans, add_sub_assoc]
  abel

lemma fvo_trans_zero (w : PathL) (h : w 0 = 0) : fvo_trans 0 w = ⇑w := by
  funext t; simp [fvo_trans, h]

lemma fvo_hit_congr {w w' : ℝ → ℝ × ℝ} (h : ∀ u, 0 ≤ u → w u = w' u) (b : Burger)
    {r : ℝ} (hr : 0 ≤ r) (L N : ℝ) : fvo_hit b r L N w = fvo_hit b r L N w' := by
  unfold fvo_hit
  congr 1
  exact Set.ext fun u => and_congr_right fun hu => by rw [h u (hr.trans hu.1)]

lemma fvo_RecordsAt_congr {w w' : ℝ → ℝ × ℝ} (h : ∀ u, 0 ≤ u → w u = w' u) {T : ℝ}
    (hT : 0 ≤ T) (H : fvo_RecordsAt w T) : fvo_RecordsAt w' T := by
  intro ε hε
  obtain ⟨u, hu, h1, h2⟩ := H ε hε
  have hu0 : 0 ≤ T + u := by linarith [hu.1]
  refine ⟨u, hu, fun x hx => ?_, ?_⟩
  · rw [← h _ hu0, ← h _ (by linarith [hx.1])]; exact h1 x hx
  · rw [← h _ hu0, ← h _ hT]; exact h2

/-! ### The bundle of path properties -/

/-- The path properties used in Lemma 23. -/
def fvo_PathProps (w : ℝ → ℝ × ℝ) : Prop :=
  Continuous w ∧ fvo_StrictCone w ∧ fvo_LowInf w ∧ fvo_NonRet w ∧ fvo_HitRecords w ∧
    ∀ q : ℚ, fvo_ExitProp (fun s => w (q - max s 0) - w q)

/-! ### Lemma 23, deterministic -/

/-- **Lemma 23** (`lem:outer-positive-arc`) for a path with `fvo_PathProps`: a run start `σ`
has an outward maximal proper cone time `t ∈ TC Z σ` in its own direction, and every maximal
proper cone time `t` of `(v_Z(σ), σ)` has a positive arc. -/
theorem fvo_arc_det {Z : ℝ → ℝ × ℝ} (hP : fvo_PathProps Z) {σ : ℝ} (hσ : IsStart Z σ) :
    (∃ t ∈ TC Z σ, bdir Z t = bdir Z σ) ∧
    ∀ t, IsMaximalConeTime Z (Ioo (vZ Z σ) σ) t →
      ∃ s ∈ Ioo (vZ Z σ) (vZ Z t), (Z s).1 < (Z (vZ Z t)).1 ∧ (Z s).2 < (Z (vZ Z t)).2 := by
  obtain ⟨hZ, hS, hL, hN, hHR, hR⟩ := hP
  obtain ⟨⟨hσc, h0, h0'⟩, τ, ⟨-, hτ, hnext⟩, -⟩ := hσ
  refine ⟨?_, fun t ht => fvo_posArc_det hZ hS hL hR hσc ht⟩
  by_cases hl : IsLeftConeTime Z σ
  · have hr : ¬ IsRightConeTime Z σ := by
      rintro ⟨-, h1⟩
      exact hN σ hσc (Prod.ext h1.symm hl.2.symm)
    obtain ⟨t, htm, htr, htu⟩ := fvo_exists_det' hZ hS hL hHR hσc hr h0 h0' hτ hnext
    have htl : IsLeftConeTime Z t := by
      refine ⟨htm.1, ?_⟩
      rcases vZ_boundary hZ htm.1 (fvo_bdd hL t) with h | h
      · exact absurd ⟨htm.1, h.symm⟩ htr
      · exact h.symm
    exact ⟨t, ⟨htm, htu⟩, by simp [bdir, hl, htl]⟩
  · obtain ⟨t, htm, htl, htu⟩ := fvo_exists_det hZ hS hL hHR hσc hl h0 h0' hτ hnext
    exact ⟨t, ⟨htm, htu⟩, by simp [bdir, hl, htl]⟩

/-! ### Prop. 24, pathwise -/

/-- The conclusion of GMS I Lemmas 2.10, 2.11, 2.13 for the root loop family (taken as a
hypothesis: GMS's Lean proof of these lemmas goes through `Good`, which contains the false
hypothesis H4). -/
def fvo_LoopBubbleConv (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  ∀ σ : ℤ → ℝ, StartEnum Z σ → ∃ b : ℕ → ℤ, ∀ j : ℤ,
    (∀ᶠ n in atTop, IsFT (Xs n) (thetaD (Xs n) (j + b n)) ∧
      fdir (Xs n) (thetaD (Xs n) (j + b n)) = bdir Z (σ j)) ∧
    Tendsto (fun n => (thetaTD (Xs n) (j + b n) : ℝ) / n) atTop (𝓝 (vZ Z (σ j))) ∧
    ∀ t ∈ TC Z (σ j), ∃ It : ℕ → ℤ, (∀ᶠ n in atTop, It n ∈ LP.Iset (Xs n) (j + b n)) ∧
      Tendsto (fun n => (mOf (Xs n) (It n) : ℝ) / n) atTop (𝓝 (vZ Z t))

/-- **Prop. 24** (`prop:outer-liminf`), pathwise: along the index shift `bⁿ` of the loop
convergence, every outer boundary length `B_n(θ_{j+bⁿ})` is eventually `≥ c √n`, `c > 0`. -/
theorem fvo_outer_liminf_path {z : ℝ → ℝ × ℝ} (hP : fvo_PathProps z) {Xs : ℕ → Seq}
    (hA : ∀ n, AllM (Xs n)) (hY : ∀ n k, Y (Xs n) k ≠ .flex)
    (hconv : TendstoLocallyUniformly (fun n => Zfull n (Xs n)) z atTop)
    (hC : fvo_LoopBubbleConv z Xs) :
    ∀ σ : ℤ → ℝ, StartEnum z σ → ∃ b : ℕ → ℤ,
      (∀ j : ℤ,
        (∀ᶠ n in atTop, IsFT (Xs n) (thetaD (Xs n) (j + b n)) ∧
          fdir (Xs n) (thetaD (Xs n) (j + b n)) = bdir z (σ j)) ∧
        Tendsto (fun n => (thetaTD (Xs n) (j + b n) : ℝ) / n) atTop (𝓝 (vZ z (σ j))) ∧
        ∀ t ∈ TC z (σ j), ∃ It : ℕ → ℤ, (∀ᶠ n in atTop, It n ∈ LP.Iset (Xs n) (j + b n)) ∧
          Tendsto (fun n => (mOf (Xs n) (It n) : ℝ) / n) atTop (𝓝 (vZ z t))) ∧
      ∀ j : ℤ, ∃ c > 0, ∀ᶠ n in atTop,
        c ≤ (fvc_outerLen (Xs n) (thetaD (Xs n) (j + b n)) : ℝ) / √(n : ℝ) := by
  intro σ E
  obtain ⟨b, hb⟩ := hC σ E
  refine ⟨b, hb, fun j => ?_⟩
  obtain ⟨hft, hth, hTC⟩ := hb j
  obtain ⟨⟨t, htT, -⟩, harc⟩ := fvo_arc_det hP (E.start j)
  obtain ⟨It, hIt, hIv⟩ := hTC t htT
  have hav : vZ z (σ j) < vZ z t :=
    (htT.1.2.1 ⟨le_rfl, (vZ_lt htT.1.1 (fvo_bdd hP.2.2.1 t)).le⟩).1
  obtain ⟨s, hs, hs1, hs2⟩ := harc t htT.1
  refine fvo_liminf_det hP.1 hA hY hconv (bdir z (σ j)) hav
    (o := fun n => thetaD (Xs n) (j + b n)) (i := It) hft ?_ hth hIv
    ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  · filter_upwards [hIt] with n hn
    rwa [GMS.FK.iset_eq'] at hn
  · generalize (bdir z (σ j)).swap = c
    cases c
    · exact hs2
    · exact hs1

end FV
