import FV.Open48G0

/-!
# FV result 48, graph property: deterministic facts on the block mark

* `fvp_g_blockMark_congr`, `fvp_g_blockMark_meas`, `fvp_g_blockMark_mem`: the block mark depends
  only on `Y_{-M}, …, Y_{-1}`, is measurable, and lies in the compact box `fvp_k_box`.
* `fvp_g_affM_dist`, `fvp_g_affW_dist`: the affine transports of marks and windows move points
  by at most `|c| + |d - 1|` (resp. `(|c| + |d-1|)/d`).
* `fvp_g_flexMark_eq`: **main identity** — when the window forces all flexible-order intervals
  of `W_n` into the interior block `X_{b-M} ⋯ X_{b-1}`, the discrete mark of `W_n` is the affine
  transport of the block mark of `θ^b X` in the transported window.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-! ## Locality, measurability, range -/

lemma fvp_g_blockCand_congr {M : ℕ} {Y Y' : Seq}
    (h : ∀ i ∈ Finset.Icc (-(M : ℤ)) (-1), Y i = Y' i) :
    fvp_g_blockCand M Y ⊆ fvp_g_blockCand M Y' := by
  rintro c ⟨a, j, h1, haj, hj, hY, hm, rfl⟩
  have hI : ∀ i, a ≤ i → i ≤ j → Y i = Y' i := fun i h2 h3 =>
    h i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  refine ⟨a, j, h1, haj, hj, by rw [← hI j haj.le le_rfl]; exact hY,
    fve_isMatch_congr hI hm, ?_⟩
  rw [hI a le_rfl haj.le]

lemma fvp_g_blockMark_congr {M : ℕ} {Y Y' : Seq}
    (h : ∀ i ∈ Finset.Icc (-(M : ℤ)) (-1), Y i = Y' i)
    (win : ℝ × ℝ × ℝ) : fvp_g_blockMark M Y win = fvp_g_blockMark M Y' win := by
  have e : fvp_g_blockCand M Y = fvp_g_blockCand M Y' :=
    (fvp_g_blockCand_congr h).antisymm (fvp_g_blockCand_congr fun i hi => (h i hi).symm)
  simp only [fvp_g_blockMark, e]

lemma fvp_g_blockMark_meas (M : ℕ) (win : ℝ × ℝ × ℝ) :
    Measurable fun Y : Seq => fvp_g_blockMark M Y win :=
  fvp_k_meas_of_dep (Finset.Icc (-(M : ℤ)) (-1)) _ fun _ _ h => fvp_g_blockMark_congr h win

lemma fvp_g_blockMark_mem (M : ℕ) (Y : Seq) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) :
    fvp_g_blockMark M Y win ∈ fvp_k_box :=
  fvp_k_markOf_mem hw fun _ hc => hc.1

/-! ## Distances under the affine maps -/

lemma fvp_g_affM_dist (c d : ℝ) {m : ℝ × ℝ × ℝ} (hm : m ∈ fvp_k_box) :
    dist (fvp_g_affM c d m) m ≤ |c| + |d - 1| := by
  unfold fvp_g_affM
  split_ifs with h0
  · rw [h0, dist_self]; positivity
  · simp only [fvp_k_box, mem_prod, mem_Icc] at hm
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, _⟩ := hm
    have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |c + d * s - s| ≤ |c| + |d - 1| := by
      intro s h0 h1
      calc |c + d * s - s| = |c + (d - 1) * s| := by rw [show c + d * s - s = c + (d - 1) * s by ring]
        _ ≤ |c| + |(d - 1) * s| := abs_add_le _ _
        _ ≤ |c| + |d - 1| := by
          rw [abs_mul, abs_of_nonneg h0]
          gcongr
          exact mul_le_of_le_one_right (abs_nonneg _) h1
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
    exact max_le (key _ a0 a1) (max_le (key _ b0 b1) (by positivity))

lemma fvp_g_affW_dist {c d : ℝ} {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) (hd : 0 < d) :
    dist (fvp_g_affW c d win) win ≤ (|c| + |d - 1|) / d := by
  obtain ⟨w0, w1, w2, w3⟩ := hw
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |(s - c) / d - s| ≤ (|c| + |d - 1|) / d := by
    intro s h0 h1
    rw [show (s - c) / d - s = -(c + (d - 1) * s) / d by field_simp; ring, abs_div, abs_neg,
      abs_of_pos hd]
    gcongr
    calc |c + (d - 1) * s| ≤ |c| + |(d - 1) * s| := abs_add_le _ _
      _ ≤ |c| + |d - 1| := by
          rw [abs_mul, abs_of_nonneg h0]
          gcongr
          exact mul_le_of_le_one_right (abs_nonneg _) h1
  simp only [fvp_g_affW]
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (key _ (by linarith) (by linarith))
    (max_le (key _ (by linarith) (by linarith)) (key _ (by linarith) (by linarith)))

/-! ## The affine map on candidates and marks -/

/-- The affine map on candidates: `(s, t, δ) ↦ (c + d s, c + d t, δ)`. -/
def fvp_g_A (c d : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (c + d * x.1, c + d * x.2.1, x.2.2)

lemma fvp_g_inWin_aff {c d : ℝ} (hd : 0 < d) (win x : ℝ × ℝ × ℝ) :
    fvt_inWin (fvp_g_affW c d win) x ↔ fvt_inWin win (fvp_g_A c d x) := by
  simp only [fvt_inWin, fvp_g_affW, fvp_g_A]
  rw [div_lt_iff₀ hd, div_le_iff₀ hd, le_div_iff₀ hd, lt_div_iff₀ hd]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma fvp_g_markOf_image {c d : ℝ} (hd : 0 < d) {C : Set (ℝ × ℝ × ℝ)}
    (hb1 : BddBelow (Prod.fst '' C)) (hb2 : BddAbove ((fun x : ℝ × ℝ × ℝ => x.2.1) '' C)) :
    fvt_markOf (fvp_g_A c d '' C) = fvp_g_affM c d (fvt_markOf C) := by
  have hmono : Monotone fun s : ℝ => c + d * s := fun s t h => by
    simp only; nlinarith
  have hcont : Continuous fun s : ℝ => c + d * s := by fun_prop
  have e1 : Prod.fst '' (fvp_g_A c d '' C) = (fun s => c + d * s) '' (Prod.fst '' C) := by
    rw [image_image, image_image]; rfl
  have e2 : (fun x : ℝ × ℝ × ℝ => x.2.1) '' (fvp_g_A c d '' C) =
      (fun s => c + d * s) '' ((fun x : ℝ × ℝ × ℝ => x.2.1) '' C) := by
    rw [image_image, image_image]; rfl
  have hinj : Function.Injective (fvp_g_A c d) := by
    rintro ⟨s, t, e⟩ ⟨s', t', e'⟩ h
    simp only [fvp_g_A, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hs : s = s' := mul_left_cancel₀ hd.ne' (by linarith)
    have ht : t = t' := mul_left_cancel₀ hd.ne' (by linarith)
    rw [hs, ht, h3]
  unfold fvt_markOf
  by_cases hne : C.Nonempty
  · have hne' : (fvp_g_A c d '' C).Nonempty := hne.image _
    simp only [hne', hne, ↓reduceIte]
    rw [e1, e2,
      ← hmono.map_csInf_of_continuousAt hcont.continuousAt (hne.image _) hb1,
      ← hmono.map_csSup_of_continuousAt hcont.continuousAt (hne.image _) hb2]
    set s0 := sInf (Prod.fst '' C)
    set t0 := sSup ((fun x : ℝ × ℝ × ℝ => x.2.1) '' C)
    have hmem : (c + d * s0, c + d * t0, (1 : ℝ)) ∈ fvp_g_A c d '' C ↔ (s0, t0, (1 : ℝ)) ∈ C := by
      rw [show (c + d * s0, c + d * t0, (1 : ℝ)) = fvp_g_A c d (s0, t0, 1) from rfl]
      exact hinj.mem_set_image
    unfold fvp_g_affM
    by_cases h : (s0, t0, (1 : ℝ)) ∈ C
    · have h' := hmem.2 h
      simp only [h, h', ↓reduceIte]
      have h0 : ¬ ((s0, t0, (1 : ℝ)) : ℝ × ℝ × ℝ) = 0 := fun h0 => by
        have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h0
        norm_num at this
      simp only [h0, ↓reduceIte]
    · have h' : ¬ _ := fun h'' => h (hmem.1 h'')
      simp only [h, h', ↓reduceIte]
      have h0 : ¬ ((s0, t0, (2 : ℝ)) : ℝ × ℝ × ℝ) = 0 := fun h0 => by
        have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h0
        norm_num at this
      simp only [h0, ↓reduceIte]
  · have hne' : ¬ (fvp_g_A c d '' C).Nonempty := by rwa [Set.image_nonempty]
    simp [hne, hne', fvp_g_affM]

/-! ## The main identity -/

lemma fvp_g_A_pt {n M : ℕ} (b : ℕ) (hn : (n : ℝ) ≠ 0) (hM : (M : ℝ) ≠ 0) (a j : ℤ) (e : ℝ) :
    fvp_g_A (fvp_g_c n b) (fvp_g_d n M) ((-1 - (j : ℝ)) / M, -(a : ℝ) / M, e) =
      (1 - ((j + b : ℤ) : ℝ) / (2 * n), 1 - (((a + b : ℤ) : ℝ) - 1) / (2 * n), e) := by
  simp only [fvp_g_A, fvp_g_c, fvp_g_d, Prod.mk.injEq, and_true]
  push_cast
  constructor <;> field_simp <;> ring

theorem fvp_g_flexMark_eq (n M b r : ℕ) (X : Seq) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win)
    (hb : M + 1 ≤ b) (hb2 : b ≤ 2 * n) (hr : 2 * n ≤ M + r)
    (h1 : (r : ℝ) + 1 ≤ 2 * n * win.1) (h2 : (r : ℝ) + 1 ≤ 2 * n * (1 - win.2.1)) :
    fvt_flexMark n X win = fvp_g_affM (fvp_g_c n b) (fvp_g_d n M)
      (fvp_g_blockMark M (shiftBy (b : ℤ) X) (fvp_g_affW (fvp_g_c n b) (fvp_g_d n M) win)) := by
  obtain ⟨w0, w1, w2, w3⟩ := hw
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h1; linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]
    · exact_mod_cast h
  have hrn : (r : ℝ) + 1 < 2 * n := by nlinarith
  have hrn' : r + 1 < 2 * n := by exact_mod_cast hrn
  have hM : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : 0 < fvp_g_d n M := by unfold fvp_g_d; positivity
  set c := fvp_g_c n b
  set d := fvp_g_d n M
  set win' := fvp_g_affW c d win
  have key : {x | fvt_inWin win x ∧ x ∈ fvt_flexCand n X} =
      fvp_g_A c d '' {x | fvt_inWin win' x ∧ x ∈ fvp_g_blockCand M (shiftBy (b : ℤ) X)} := by
    ext x
    constructor
    · rintro ⟨hx, a, j, ha, haj, hj, hXj, hphi, rfl⟩
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + b := ⟨a - b, by ring⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + b := ⟨j - b, by ring⟩
      have hx1 := hx.1
      have hx4 := hx.2.2.2
      have hj1 : ((j' + b : ℤ) : ℝ) < 2 * n * (1 - win.1) := by
        have : ((j' + b : ℤ) : ℝ) / (2 * n) < 1 - win.1 := by linarith
        rwa [div_lt_iff₀ (by positivity), mul_comm] at this
      have hj2 : ((j' + b : ℤ) : ℝ) < ((2 * n - r - 1 : ℤ) : ℝ) := by
        push_cast at hj1 ⊢; nlinarith
      have hj3 := Int.cast_lt.mp hj2
      have ha1 : 2 * n * (1 - win.2.1) < ((a' + b : ℤ) : ℝ) - 1 := by
        have : 1 - win.2.1 < (((a' + b : ℤ) : ℝ) - 1) / (2 * n) := by linarith
        rwa [lt_div_iff₀ (by positivity), mul_comm] at this
      have ha2 : ((r + 2 : ℤ) : ℝ) < ((a' + b : ℤ) : ℝ) := by
        push_cast at ha1 ⊢; linarith
      have ha3 := Int.cast_lt.mp ha2
      refine ⟨((-1 - (j' : ℝ)) / M, -(a' : ℝ) / M,
        if shiftBy (b : ℤ) X a' = .burger .H then 1 else 2),
        ⟨?_, a', j', by omega, by omega, by omega, hXj,
          (Sheffield.Proved.VC.isMatch_shiftBy _ _ _ _).2
            ((fvp_k_phi_some_lt (by omega)).1 hphi), rfl⟩, ?_⟩
      · rw [fvp_g_inWin_aff hd, fvp_g_A_pt b hn.ne' hMr.ne']
        exact hx
      · rw [fvp_g_A_pt b hn.ne' hMr.ne']; rfl
    · rintro ⟨x', ⟨hx', a', j', ha, haj, hj, hYj, hm, rfl⟩, rfl⟩
      refine ⟨(fvp_g_inWin_aff hd win _).1 hx', a' + b, j' + b, by omega, by omega, by omega,
        hYj, (fvp_k_phi_some_lt (by omega)).2
          ((Sheffield.Proved.VC.isMatch_shiftBy _ _ _ _).1 hm), ?_⟩
      rw [fvp_g_A_pt b hn.ne' hMr.ne']; rfl
  unfold fvt_flexMark fvp_g_blockMark
  rw [key]
  refine fvp_g_markOf_image hd ⟨win'.1, ?_⟩ ⟨win'.2.1, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hy.1.1.le
  · rintro _ ⟨y, hy, rfl⟩; exact hy.1.2.2.2.le

end FV
