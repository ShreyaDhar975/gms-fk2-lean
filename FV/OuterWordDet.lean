import FV.OuterWordDet2

/-!
# FV §6: deterministic word combinatorics (results 18, 20, 21)

Source: `source/finite_volume_proof_reviewed.tex`, l.1866-1885 (eq. `outer-positive-sum`),
l.2083-2100, l.2128-2162 (forward blocks), l.2348-2401 (eq. `fp-right-deterministic`),
l.2430-2445 (split into sides); GMSI Lemmas 2.7-2.8.

Main results (this file and `FV/OuterWordDet1.lean`, `FV/OuterWordDet2.lean`):
* `fvc_good_ae` : `∀ᵐ X ∂(mu p), fvc_Good X`;
* `fvc_outer_split` : `outerLen = 1 + leftLen + rightLen` (eq. `outer-positive-sum`, with
  `|X(φ(o),o)| = #U + Σ_{i∈I} k_i`, `fvc_D_len_decomp`);
* `fvc_left_le` : the left pieces are bounded by the walk functional `B` of the backward atoms
  anchored at `1` over `(φ(o), 0]` (an exact union of `n` atoms);
* `fvc_right_le` : `o = τ_r` and the right pieces are bounded by `Σ_{i ≤ r} (B_i + Q_i)`.

Proof route. Everything is reduced to one counting identity (`fvc_D_count`): the letters
`s ≠ burger` of `X(c, r)` are exactly the indices `k ∈ [c, r]` with `X_k = s` and `φ(k) < c`.
Thus `cF(X(1,j))` counts `T ∩ [1, j]`, `T` the `F`-times `> 0` matched at `≤ 0`, so `τ_r` is the
`r`-th element of `T` (l.2156-2162). The surviving amount of an atom is computed from
`fvd_A_core` applied at the atom boundaries (`fvc_D_cO_bdry`, `fvc_D_atom`). For the right side
we use the slightly cruder (but sufficient) per-piece bound `Ξ + 1 - k_env ≤ (Ξ + 1 - K) + K`
and `Σ_{K>0} K = C_r` (eq. `fp-K-sum`), exactly as in the paper. No premise is used; only
`fvc_Good` (no extra a.s. condition was needed).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

variable {X : Seq}

/-! ## The times `τ_r` -/

/-- `N(j) = #{k ∈ [1, j] : X_k = F, φ(k) ≤ 0}`. -/
def fvc_D_N (X : Seq) (j : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) j).filter (fun k => X k = .flex ∧ mOf X k < 1)).card

lemma fvc_D_N_zero : fvc_D_N X 0 = 0 := by simp [fvc_D_N]

lemma fvc_D_N_succ (j : ℕ) : fvc_D_N X (j + 1) =
    fvc_D_N X j + if (X ((j : ℤ) + 1) = .flex ∧ mOf X ((j : ℤ) + 1) < 1) then 1 else 0 := by
  unfold fvc_D_N
  rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring,
    fvc_D_card_split _ (show (1 : ℤ) ≤ j + 1 by omega) (show (j : ℤ) ≤ j + 1 by omega),
    Finset.Icc_self, Finset.filter_singleton]
  split_ifs <;> simp

lemma fvc_D_N_mono {j j' : ℕ} (h : j ≤ j') : fvc_D_N X j ≤ fvc_D_N X j' :=
  Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc le_rfl (by exact_mod_cast h)))

lemma fvc_D_N_ivt : ∀ (J q : ℕ), q ≤ fvc_D_N X J → ∃ j ≤ J, fvc_D_N X j = q
  | 0, q, h => ⟨0, le_rfl, by rw [fvc_D_N_zero] at h ⊢; omega⟩
  | J + 1, q, h => by
    by_cases hq : q ≤ fvc_D_N X J
    · obtain ⟨j, hj, e⟩ := fvc_D_N_ivt J q hq; exact ⟨j, by omega, e⟩
    · refine ⟨J + 1, le_rfl, ?_⟩
      have := fvc_D_N_succ (X := X) J
      split_ifs at this <;> omega

lemma fvc_D_tauOK_iff (hA : AllM X) (r : ℕ) : fvc_tauOK X r ↔ ∃ j : ℕ, fvc_D_N X j = r := by
  unfold fvc_tauOK; simp only [fvc_D_cF hA]; exact Iff.rfl

lemma fvc_D_tau_spec (hA : AllM X) {r : ℕ} (h : fvc_tauOK X r) :
    fvc_D_N X (fvc_tau X r) = r ∧ ∀ j < fvc_tau X r, fvc_D_N X j ≠ r := by
  have hc : ∀ j : ℕ, cF (window X 1 j) = fvc_D_N X j := fun j => fvc_D_cF hA 1 j
  unfold fvc_tau; rw [dif_pos h]
  exact ⟨(hc _).symm.trans (Nat.find_spec h), fun j hj e => Nat.find_min h hj ((hc j).trans e)⟩

lemma fvc_D_tau_le (hA : AllM X) {j q : ℕ} (h : fvc_D_N X j = q) :
    fvc_tauOK X q ∧ fvc_tau X q ≤ j := by
  have ok := (fvc_D_tauOK_iff hA q).2 ⟨j, h⟩
  refine ⟨ok, ?_⟩
  by_contra hlt
  exact (fvc_D_tau_spec hA ok).2 j (by omega) h

lemma fvc_D_tau_prev (hA : AllM X) {q : ℕ} (hq : 1 ≤ q) (h : fvc_tauOK X q) :
    1 ≤ fvc_tau X q ∧ fvc_D_N X (fvc_tau X q - 1) = q - 1 ∧
      X (fvc_tau X q : ℤ) = .flex ∧ mOf X (fvc_tau X q : ℤ) < 1 := by
  obtain ⟨h1, h2⟩ := fvc_D_tau_spec hA h
  obtain ⟨j, hj⟩ : ∃ j, fvc_tau X q = j + 1 := by
    rcases Nat.eq_zero_or_pos (fvc_tau X q) with e | e
    · rw [e, fvc_D_N_zero] at h1; omega
    · exact ⟨fvc_tau X q - 1, by omega⟩
  rw [hj] at h1 ⊢
  have h3 := h2 j (by omega)
  have hs := fvc_D_N_succ (X := X) j
  split_ifs at hs with hP
  · refine ⟨by omega, by rw [show j + 1 - 1 = j by omega]; omega, ?_⟩
    push_cast; exact hP
  · omega

lemma fvc_D_tau_zero (hA : AllM X) : fvc_tau X 0 = 0 := by
  have := (fvc_D_tau_le hA (fvc_D_N_zero (X := X))).2; omega

/-- No time of `T` strictly between `τ_{q-1}` and `τ_q`. -/
lemma fvc_D_between (hA : AllM X) {q : ℕ} (hq : 1 ≤ q) (h : fvc_tauOK X q) {v : ℤ}
    (h1 : (fvc_tau X (q - 1) : ℤ) < v) (h2 : v < fvc_tau X q) :
    ¬ (X v = .flex ∧ mOf X v < 1) := by
  obtain ⟨p1, p2, -, -⟩ := fvc_D_tau_prev hA hq h
  obtain ⟨ok', hle⟩ := fvc_D_tau_le hA p2
  have hN' := (fvc_D_tau_spec hA ok').1
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, v = (j : ℤ) + 1 := ⟨(v - 1).toNat, by omega⟩
  have m1 := fvc_D_N_mono (X := X) (show fvc_tau X (q - 1) ≤ j by omega)
  have m2 := fvc_D_N_mono (X := X) (show j + 1 ≤ fvc_tau X q - 1 by omega)
  have hs := fvc_D_N_succ (X := X) j
  intro hP
  rw [if_pos hP] at hs
  omega

lemma fvc_D_lam {t v : ℤ} (ht : IsFT X t) (hv : IsFT X v) (hmt : mOf X t < 1)
    (hmv : 1 ≤ mOf X v) (htv : t < v) : t < mOf X v := by
  have := ht.lt; have := hv.lt
  rcases GMS.FK.ft_laminar ht hv with (h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Every `F` of the block `Y_q` is matched inside `Y_q`. -/
lemma fvc_D_blk_par (hA : AllM X) {q : ℕ} (hq : 1 ≤ q) (h : fvc_tauOK X q) :
    ∀ v, (fvc_tau X (q - 1) : ℤ) + 1 ≤ v → v ≤ (fvc_tau X q : ℤ) - 1 → X v = .flex →
      (fvc_tau X (q - 1) : ℤ) + 1 ≤ mOf X v := by
  intro v h1 h2 hv
  have hm : 1 ≤ mOf X v := by
    by_contra hc; exact fvc_D_between hA hq h (by omega) (by omega) ⟨hv, by omega⟩
  by_cases hq1 : q - 1 = 0
  · rw [hq1, fvc_D_tau_zero hA]; omega
  · obtain ⟨ok', -⟩ := fvc_D_tau_le hA (fvc_D_tau_prev hA hq h).2.1
    obtain ⟨-, -, t1, t2⟩ := fvc_D_tau_prev hA (show 1 ≤ q - 1 by omega) ok'
    have := fvc_D_lam (fvc_D_flex_isFT hA t1) (fvc_D_flex_isFT hA hv) t2 hm (by omega)
    omega

/-- **The block walk.** The backward parse of `Y_q` is complete, and (eq. `fp-K-sum`,
`fp-C-endpoint`) the surviving amounts of its atoms sum to the typed order count of `R(Y_q)`. -/
lemma fvc_D_blk (hG : fvc_Good X) {q : ℕ} (hq : 1 ≤ q) (h : fvc_tauOK X q) (b : Burger) :
    (fvd_A_time (fvc_blkN X q) (shiftBy (fvc_tau X q : ℤ) X) : ℤ) =
        fvc_tau X q - ((fvc_tau X (q - 1) : ℤ) + 1) ∧
      ∑ j ∈ (Finset.Icc 1 (fvc_blkN X q)).filter (fun j =>
          0 < fvc_k (fvd_Swalk (fvd_A_atoms (fvc_blkSeq X q)) (fvd_A_bool b)) (fvc_blkN X q) j),
        fvc_k (fvd_Swalk (fvd_A_atoms (fvc_blkSeq X q)) (fvd_A_bool b)) (fvc_blkN X q) j =
      fvc_blkCnt X q b := by
  have hA := hG.1
  have hOKs := hG.2.2
  obtain ⟨p1, p2, p3, p4⟩ := fvc_D_tau_prev hA hq h
  obtain ⟨-, hle⟩ := fvc_D_tau_le hA p2
  set c : ℤ := (fvc_tau X (q - 1) : ℤ) + 1
  have hpar := fvc_D_blk_par hA hq h
  obtain ⟨n0, hn0⟩ := fvc_D_parse (hOKs (fvc_tau X q : ℤ)) (c := c) (by omega) hpar
  have hex : ∃ n, fvd_A_time n (fvc_blkSeq X q) = fvc_blkLen X q :=
    ⟨n0, by unfold fvc_blkSeq fvc_blkLen; omega⟩
  have hN : fvd_A_time (fvc_blkN X q) (fvc_blkSeq X q) = fvc_blkLen X q := by
    unfold fvc_blkN; rw [dif_pos hex]; exact Nat.find_spec hex
  have hn : (fvd_A_time (fvc_blkN X q) (shiftBy (fvc_tau X q : ℤ) X) : ℤ) = fvc_tau X q - c := by
    have : fvd_A_time (fvc_blkN X q) (shiftBy (fvc_tau X q : ℤ) X) = fvc_blkLen X q := hN
    rw [this]; unfold fvc_blkLen; omega
  refine ⟨hn, ?_⟩
  -- `R(Y_q)` has no burger
  have hstep : window X c (fvc_tau X q) = (window X c ((fvc_tau X q : ℤ) - 1)).step (X (fvc_tau X q)) := by
    have := window_succ_gen X (a := c) (b := (fvc_tau X q : ℤ) - 1) (by omega)
    rwa [sub_add_cancel] at this
  have hcF : cF (window X c (fvc_tau X q)) = cF (window X c ((fvc_tau X q : ℤ) - 1)) + 1 := by
    rw [fvc_D_cF hA, fvc_D_cF hA, fvc_D_card_split _ (r' := (fvc_tau X q : ℤ) - 1) (by omega) (by omega),
      sub_add_cancel, Finset.Icc_self, Finset.filter_singleton, if_pos ⟨p3, by omega⟩]
    simp
  have hbur : (window X c ((fvc_tau X q : ℤ) - 1)).burgers = [] := by
    by_contra hne
    obtain ⟨⟨y, s'⟩, hys⟩ := Option.ne_none_iff_exists'.1 (GMS.extractLast_flex_ne_none _ hne)
    have : (window X c (fvc_tau X q)).orders = (window X c ((fvc_tau X q : ℤ) - 1)).orders := by
      rw [hstep, p3]; simp [Reduced.step, Reduced.fill, hys]
    unfold cF at hcF; rw [this] at hcF; omega
  obtain ⟨-, hc⟩ := fvd_A_core _ (hOKs (fvc_tau X q : ℤ)) (fvc_blkN X q)
  obtain ⟨hB, hO⟩ := hc b
  have hW : fvd_A_W (shiftBy (fvc_tau X q : ℤ) X) (fvc_blkN X q) = window X c ((fvc_tau X q : ℤ) - 1) := by
    unfold fvd_A_W; rw [Sheffield.Proved.VC.window_shiftBy]; congr 1 <;> omega
  rw [hW] at hB hO
  have hB0 : cB (window X c ((fvc_tau X q : ℤ) - 1)) b = 0 := by simp [cB, hbur]
  rw [hB0] at hB
  push_cast at hB
  set s := fvd_Swalk (fvd_A_atoms (shiftBy (fvc_tau X q : ℤ) X)) (fvd_A_bool b)
  have hnn : ∀ r, r ≤ fvc_blkN X q → 0 ≤ s r := fun r hr => by
    have := fvd_A_M_le s hr; linarith
  have hK := fvc_K_sum s (fvc_blkN X q) (fvd_A_Swalk_zero _ _) hnn
  change ∑ j ∈ (Finset.Icc 1 (fvc_blkN X q)).filter (fun j => 0 < fvc_k s (fvc_blkN X q) j),
    fvc_k s (fvc_blkN X q) j = _
  rw [hK]
  unfold fvc_blkCnt
  linarith

lemma fvc_D_blk_bound (q : ℕ) (b : Burger) :
    fvc_blkBt X q (fvd_A_bool b) + (fvc_blkCnt X q b : ℤ) ≤ fvc_blkB X q + fvc_blkQ X q := by
  have h1 := fvc_D_walkB_nonneg (fvd_Swalk (fvd_A_atoms (fvc_blkSeq X q)) true) (fvc_blkN X q)
  have h2 := fvc_D_walkB_nonneg (fvd_Swalk (fvd_A_atoms (fvc_blkSeq X q)) false) (fvc_blkN X q)
  have h3 : (0 : ℤ) ≤ fvc_blkCnt X q .H := by positivity
  have h4 : (0 : ℤ) ≤ fvc_blkCnt X q .C := by positivity
  unfold fvc_blkB fvc_blkQ
  cases b <;> simp only [fvd_A_bool] <;> unfold fvc_blkBt at * <;> linarith

/-! ## The right side -/

theorem fvc_right_le (hG : fvc_Good X) {o : ℤ} (ho : fvc_rootOK X o) :
    ∃ r, fvc_tauOK X r ∧ (fvc_tau X r : ℤ) = o ∧
      fvc_rightLen X o ≤ ∑ i ∈ Finset.Icc 1 r, (fvc_blkB X i + fvc_blkQ X i) := by
  have hA := hG.1
  have hOKs := hG.2.2
  obtain ⟨hoF, hoa, ho0, -⟩ := ho
  set O := o.toNat with hOdef
  have hOo : (O : ℤ) = o := by omega
  have hNO : fvc_D_N X O = fvc_D_N X (O - 1) + 1 := by
    have := fvc_D_N_succ (X := X) (O - 1)
    rw [show O - 1 + 1 = O by omega] at this
    rw [this, if_pos (by rw [show ((O - 1 : ℕ) : ℤ) + 1 = o by omega]; exact ⟨hoF.1, by omega⟩)]
  set r := fvc_D_N X O with hr
  obtain ⟨hrok, hrle⟩ := fvc_D_tau_le hA hr.symm
  have htr : fvc_tau X r = O := by
    by_contra hne
    have := fvc_D_N_mono (X := X) (show fvc_tau X r ≤ O - 1 by omega)
    have := (fvc_D_tau_spec hA hrok).1
    omega
  refine ⟨r, hrok, by rw [htr, hOo], ?_⟩
  set b' := (fdir X o).swap
  set S := (GMS.FK.isetO X o).filter (fun i => 0 < mOf X i) ∪ (fvc_U X o).filter (0 < ·)
  have hsub : S ⊆ GMS.FK.isetO X o ∪ fvc_U X o :=
    Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold fvc_rightLen
  rw [fvc_D_sum_contr hA _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
  set Sq : ℕ → ℕ → ℤ := fun q => fvd_Swalk (fvd_A_atoms (fvc_blkSeq X q)) (fvd_A_bool b')
  set F : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 r).sigma (fun q =>
    (Finset.Icc 1 (fvc_blkN X q)).filter (fun j => 0 < fvc_k (Sq q) (fvc_blkN X q) j))
  set g : (Σ _ : ℕ, ℕ) → ℤ := fun p => Sq p.1 p.2 - Sq p.1 (p.2 - 1) + 1
  have key : ∀ e, ∃ p : (Σ _ : ℕ, ℕ), e ∈ S → p ∈ F ∧ fvc_D_contr X o e ≤ g p ∧
      (fvd_A_time (p.2 - 1) (shiftBy (fvc_tau X p.1 : ℤ) X) : ℤ) = fvc_tau X p.1 - 1 - e := by
    intro e
    by_cases heS : e ∈ S
    swap; · exact ⟨⟨0, 0⟩, fun h => absurd h heS⟩
    obtain ⟨⟨hl1, hl2, he3⟩, hin, hwit, -, hval⟩ := fvc_D_elem hA hoF (hsub heS)
    have hflex : X e = .flex → 1 ≤ mOf X e ∧ fvc_D_lend X e = mOf X e := by
      intro hF
      refine ⟨?_, by simp [fvc_D_lend, hF]⟩
      rcases Finset.mem_union.1 heS with h | h
      · exact (Finset.mem_filter.1 h).2
      · have := (fvc_D_mem_U (Finset.mem_filter.1 h).1).2.2.1; rw [hF] at this; simp at this
    have hlend1 : 1 ≤ fvc_D_lend X e := by
      by_cases hF : X e = .flex
      · rw [(hflex hF).2]; exact (hflex hF).1
      · have : fvc_D_lend X e = e := by simp [fvc_D_lend, hF]
        rw [this]
        rcases Finset.mem_union.1 heS with h | h
        · exact absurd (fvc_D_mem_I (Finset.mem_filter.1 h).1).1.1.1 hF
        · have := (Finset.mem_filter.1 h).2; omega
    set E := e.toNat with hEdef
    have hEe : (E : ℤ) = e := by omega
    set q := fvc_D_N X E + 1 with hqdef
    have hqr : q ≤ r := by
      have := fvc_D_N_mono (X := X) (show E ≤ O - 1 by omega); omega
    obtain ⟨j0, hj0, hNj0⟩ := fvc_D_N_ivt O q (by omega)
    obtain ⟨hqok, hqle⟩ := fvc_D_tau_le hA hNj0
    have hτq : e < fvc_tau X q := by
      by_contra hc
      have := fvc_D_N_mono (X := X) (show fvc_tau X q ≤ E by omega)
      have := (fvc_D_tau_spec hA hqok).1; omega
    have hq1 : q - 1 = fvc_D_N X E := by omega
    have hτp : (fvc_tau X (q - 1) : ℤ) < fvc_D_lend X e := by
      by_cases hq0 : q - 1 = 0
      · rw [hq0, fvc_D_tau_zero hA]; omega
      · obtain ⟨okp, hlep⟩ := fvc_D_tau_le hA hq1.symm
        obtain ⟨-, -, t1, t2⟩ := fvc_D_tau_prev hA (show 1 ≤ q - 1 by omega) okp
        by_cases hF : X e = .flex
        · obtain ⟨hm1, hl⟩ := hflex hF
          have hne : (fvc_tau X (q - 1) : ℤ) ≠ e := fun h' => by rw [h'] at t2; omega
          rw [hl]
          exact fvc_D_lam (fvc_D_flex_isFT hA t1) (fvc_D_flex_isFT hA hF) t2 hm1 (by omega)
        · have : fvc_D_lend X e = e := by simp [fvc_D_lend, hF]
          have hne : (fvc_tau X (q - 1) : ℤ) ≠ e := fun h' => by rw [h'] at t1; exact hF t1
          omega
    obtain ⟨hn, -⟩ := fvc_D_blk hG (show 1 ≤ q by omega) hqok b'
    have hpar := fvc_D_blk_par hA (show 1 ≤ q by omega) hqok
    have hin' : ∀ v, e < v → v ≤ (fvc_tau X q : ℤ) - 1 → X v = .flex → e < mOf X v := by
      intro v h1 h2 hv
      have hvF := fvc_D_flex_isFT hA hv
      have h3 := hpar v (by omega) h2 hv
      have := hin v hvF (by omega) (by omega)
      by_contra h4; exact this ⟨by omega, h1⟩
    obtain ⟨m, hmn, hm1, hm2, hk⟩ := fvc_D_atom hA hOKs hn (by omega) (by omega) hin' b'
    have hkpos : 0 < fvc_k (Sq q) (fvc_blkN X q) (m + 1) := by
      obtain ⟨k, hk1, hk2, hk3⟩ := hwit
      have hpos : 0 < ((Finset.Icc (fvc_D_lend X e) e).filter (fun k =>
          X k = .order b' ∧ mOf X k < (fvc_tau X (q - 1) : ℤ) + 1)).card :=
        Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk1, hk2, by omega⟩⟩
      have : (0 : ℤ) < max 0 (fvc_k (Sq q) (fvc_blkN X q) (m + 1)) := by
        simp only [Sq, fvc_blkSeq]; rw [hk]; exact_mod_cast hpos
      rcases le_total (fvc_k (Sq q) (fvc_blkN X q) (m + 1)) 0 with h | h
      · rw [max_eq_left h] at this; omega
      · rw [max_eq_right h] at this; exact this
    have hv := hval _ m hm1 hm2
    have hinc : Sq q (m + 1) - Sq q m = fvc_D_xi X e := by
      simp only [Sq, fvc_blkSeq]; rw [fvd_A_Swalk_succ, hv]; simp [b']
    refine ⟨⟨q, m + 1⟩, fun _ => ⟨?_, ?_, by simpa using hm1⟩⟩
    · rw [Finset.mem_sigma]
      refine ⟨Finset.mem_Icc.2 ⟨show 1 ≤ q by omega, hqr⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hkpos⟩
    · simp only [g, Nat.add_sub_cancel]
      have := fvc_D_kq_nonneg X o e
      unfold fvc_D_contr; linarith
  choose J hJ using key
  calc ∑ e ∈ S, fvc_D_contr X o e ≤ ∑ p ∈ F, g p :=
        fvc_D_sum_le _ g J (fun e he => (hJ e he).1)
          (fun e he e' he' hee => by
            have h1 := (hJ e he).2.2
            have h2 := (hJ e' he').2.2
            rw [hee] at h1; omega)
          (fun e he => (hJ e he).2.1)
          (fun p hp => by
            obtain ⟨-, hp2⟩ := Finset.mem_sigma.1 hp
            have := fvc_D_term_pos (Sq p.1) hp2
            have := (Finset.mem_filter.1 hp2).2
            simp only [g]; linarith)
    _ = ∑ q ∈ Finset.Icc 1 r, (fvc_blkBt X q (fvd_A_bool b') + (fvc_blkCnt X q b' : ℤ)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := Finset.mem_Icc.1 hq
        obtain ⟨hqok, -⟩ := fvc_D_tau_le hA (fvc_D_N_ivt O q (by omega)).choose_spec.2
        obtain ⟨-, hK⟩ := fvc_D_blk hG hq'.1 hqok b'
        rw [← hK]
        unfold fvc_blkBt fvc_walkB
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [g, Sq]; ring
    _ ≤ ∑ q ∈ Finset.Icc 1 r, (fvc_blkB X q + fvc_blkQ X q) :=
        Finset.sum_le_sum fun q _ => fvc_D_blk_bound q b'

end FV
