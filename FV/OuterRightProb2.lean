import FV.OuterRightProb1

/-!
# FV §6.3, Prop. 20 (probabilistic half), part 2: the sub-iid structure of the forward blocks

Source: `source/finite_volume_proof_reviewed.tex`, l.2128-2136 ("the `P_i` are iid by the forward
strong Markov property") and l.2296-2346.

* `fvc_P_regen_mu`: the forward strong Markov property at a stopping time `τ` whose events
  `{τ = j} ∩ …` depend on `X_1, …, X_j`, for a post-`τ` event which is a disjoint union of
  events depending on finitely many forward letters.
* `fvc_P_mu_Ev`: `P[τ_r exists, C_i ≤ y ∀ i ≤ r] = P[τ_1 exists, C_1 ≤ y]^r`.
* `fvc_P_mu_Ev_one_add`: `P[τ_1 exists, C_1 ≤ y] + P[C_1 > y] ≤ 1`.
* `fvc_P_B_marginal`: `P[τ_r exists, B_r > x]` is bounded by `P[τ_1 exists, B_1 > x]`
  (via a measurable superset, since `B_1` is only a.s. a function of `X_1, …, X_{τ_1}`:
  the junk values of the backward atoms of non-matched `F`s are avoided on the a.s. event
  `fvc_P_Good`).

Finiteness of `τ_r` is not used (the paper cites GMSI Cor. 6.3 for it); we only prove the
sub-probability statements needed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

noncomputable section

namespace FV

/-! ## Locality -/

lemma fvc_P_c_congr {X X' : Seq} {j : ℕ} (h : ∀ i ∈ Finset.Icc (1 : ℤ) j, X i = X' i) {i : ℕ}
    (hi : i ≤ j) : fvc_P_c X i = fvc_P_c X' i := by
  unfold fvc_P_c
  rw [GMS.FK2.window_congr_Icc (fun k hk => h k (by
    simp only [Finset.mem_Icc] at hk ⊢; omega))]

lemma fvc_P_TJ_congr {X X' : Seq} {r j : ℕ} (hX : fvc_tauOK X r ∧ fvc_tau X r = j)
    (h : ∀ i ∈ Finset.Icc (1 : ℤ) j, X i = X' i) : fvc_tauOK X' r ∧ fvc_tau X' r = j := by
  obtain ⟨h1, h2⟩ := (fvc_P_tau_eq_iff j).1 hX
  refine (fvc_P_tau_eq_iff j).2 ⟨?_, fun k hk => ?_⟩
  · rw [← fvc_P_c_congr h le_rfl]; exact h1
  · rw [← fvc_P_c_congr h hk.le]; exact h2 k hk

/-- On `{τ_r = j}`, the block data `τ_i, H_i, C_i` (`i ≤ r`) only depend on `X_1, …, X_j`. -/
lemma fvc_P_local {X X' : Seq} {r j : ℕ} (hX : fvc_tauOK X r ∧ fvc_tau X r = j)
    (h : ∀ i ∈ Finset.Icc (1 : ℤ) j, X i = X' i) :
    ∀ i ≤ r, (fvc_tauOK X' i ∧ fvc_tau X' i = fvc_tau X i) ∧
      ∀ b, fvc_blkCnt X' i b = fvc_blkCnt X i b := by
  have hT : ∀ i ≤ r, fvc_tauOK X' i ∧ fvc_tau X' i = fvc_tau X i := by
    intro i hi
    have hXi := fvc_P_tauOK_mono hi hX.1
    have hle : fvc_tau X i ≤ j := hX.2 ▸ fvc_P_tau_mono hi hX.1
    exact fvc_P_TJ_congr ⟨hXi, rfl⟩ fun k hk => h k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega)
  intro i hi
  refine ⟨hT i hi, fun b => ?_⟩
  have hle : fvc_tau X i ≤ j := hX.2 ▸ fvc_P_tau_mono hi hX.1
  unfold fvc_blkCnt
  rw [(hT i hi).2, (hT (i - 1) (by omega)).2]
  rw [GMS.FK2.window_congr_Icc (X' := X) (fun k hk => (h k (by
    simp only [Finset.mem_Icc] at hk ⊢; omega)).symm)]

/-- `{τ_r = j}`. -/
def fvc_P_TJ (r j : ℕ) : Set Seq := {X | fvc_tauOK X r ∧ fvc_tau X r = j}

/-- `{τ_r = j, P(i, C_i) for 1 ≤ i ≤ r}`. -/
def fvc_P_EvJ (P : ℕ → ℕ → Prop) (r j : ℕ) : Set Seq :=
  {X | (fvc_tauOK X r ∧ fvc_tau X r = j) ∧ ∀ i ∈ Finset.Icc 1 r, P i (fvc_blkCnt X i .C)}

lemma fvc_P_depOn_symm {T : Finset ℤ} {A : Set Seq}
    (key : ∀ X X' : Seq, (∀ i ∈ T, X i = X' i) → X ∈ A → X' ∈ A) : DepOn T A :=
  fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma fvc_P_dep_TJ (r j : ℕ) : DepOn (Finset.Icc (1 : ℤ) j) (fvc_P_TJ r j) :=
  fvc_P_depOn_symm fun _ _ h hX => fvc_P_TJ_congr hX h

lemma fvc_P_dep_EvJ (P : ℕ → ℕ → Prop) (r j : ℕ) :
    DepOn (Finset.Icc (1 : ℤ) j) (fvc_P_EvJ P r j) := by
  refine fvc_P_depOn_symm fun X X' h ⟨hX, hP⟩ => ⟨fvc_P_TJ_congr hX h, fun i hi => ?_⟩
  have hir : i ≤ r := (Finset.mem_Icc.1 hi).2
  rw [(fvc_P_local hX h i hir).2]; exact hP i hi

lemma fvc_P_TJ_disj (r : ℕ) : Pairwise (Function.onFun Disjoint (fvc_P_TJ r)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  rw [← ha.2, ← hb.2]

lemma fvc_P_EvJ_disj (P : ℕ → ℕ → Prop) (r : ℕ) :
    Pairwise (Function.onFun Disjoint (fvc_P_EvJ P r)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  rw [← ha.1.2, ← hb.1.2]

/-! ## The forward strong Markov property -/

lemma fvc_P_depOn_shift {m j : ℕ} {G : Set Seq} (hG : DepOn (Finset.Icc (1 : ℤ) m) G) :
    DepOn (Finset.Icc ((j : ℤ) + 1) ((j : ℤ) + m)) (shiftBy (j : ℤ) ⁻¹' G) := by
  intro X X' h
  exact hG _ _ fun i hi => h (i + j) (by simp only [Finset.mem_Icc] at hi ⊢; omega)

/-- **Forward strong Markov property.** -/
theorem fvc_P_regen_mu (p : unitInterval) (F G : ℕ → Set Seq)
    (hF : ∀ j : ℕ, DepOn (Finset.Icc (1 : ℤ) (j : ℤ)) (F j))
    (hG : ∀ m : ℕ, DepOn (Finset.Icc (1 : ℤ) (m : ℤ)) (G m))
    (hFd : Pairwise (Function.onFun Disjoint F)) (hGd : Pairwise (Function.onFun Disjoint G)) :
    mu p (⋃ j, F j ∩ shiftBy (j : ℤ) ⁻¹' ⋃ m, G m) = mu p (⋃ j, F j) * mu p (⋃ m, G m) := by
  have hFm := fun j => (hF j).measurableSet
  have hGm := fun m => (hG m).measurableSet
  have hsm : ∀ (j : ℕ) m, MeasurableSet (shiftBy (j : ℤ) ⁻¹' G m) :=
    fun j m => (fvc_P_depOn_shift (j := j) (hG m)).measurableSet
  rw [measure_iUnion, measure_iUnion hFd hFm, measure_iUnion hGd hGm, ← ENNReal.tsum_mul_right]
  · refine tsum_congr fun j => ?_
    rw [Set.preimage_iUnion, Set.inter_iUnion, measure_iUnion, ← ENNReal.tsum_mul_left]
    · refine tsum_congr fun m => ?_
      have hd : Disjoint (Finset.Icc (1 : ℤ) j) (Finset.Icc ((j : ℤ) + 1) ((j : ℤ) + m)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [indep_inter p hd (hF j) (fvc_P_depOn_shift (hG m)),
        (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage (hGm m).nullMeasurableSet]
    · intro a b hab
      exact Disjoint.mono inter_subset_right inter_subset_right ((hGd hab).preimage _)
    · exact fun m => (hFm j).inter (hsm j m)
  · intro a b hab
    exact Disjoint.mono inter_subset_left inter_subset_left (hFd hab)
  · exact fun j => (hFm j).inter ((Sheffield.Proved.VC.mp_shiftBy p _).measurable
      (MeasurableSet.iUnion hGm))

/-! ## The product formula for the order counts -/

/-- `{τ_r exists, C_i ≤ y for 1 ≤ i ≤ r}`. -/
def fvc_P_Ev (y : ℝ) (r : ℕ) : Set Seq :=
  {X | fvc_tauOK X r ∧ ∀ i ∈ Finset.Icc 1 r, (fvc_blkCnt X i .C : ℝ) ≤ y}

lemma fvc_P_Ev_iUnion (y : ℝ) (r : ℕ) :
    fvc_P_Ev y r = ⋃ j, fvc_P_EvJ (fun _ c => (c : ℝ) ≤ y) r j := by
  ext X
  simp only [fvc_P_Ev, fvc_P_EvJ, Set.mem_iUnion, Set.mem_setOf_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨_, ⟨h1, rfl⟩, h2⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩

lemma fvc_P_Ev_succ (y : ℝ) (r : ℕ) :
    fvc_P_Ev y (r + 1) = ⋃ j, fvc_P_EvJ (fun _ c => (c : ℝ) ≤ y) r j ∩
      shiftBy (j : ℤ) ⁻¹' ⋃ m, fvc_P_EvJ (fun _ c => (c : ℝ) ≤ y) 1 m := by
  ext X
  simp only [fvc_P_Ev, fvc_P_EvJ, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, hC⟩
    obtain ⟨hr, hY, -⟩ := fvc_P_succ_data h
    refine ⟨fvc_tau X r, ⟨⟨hr, rfl⟩, fun i hi => hC i ?_⟩, fvc_tau (shiftBy (fvc_tau X r) X) 1,
      ⟨hY, rfl⟩, fun i hi => ?_⟩
    · simp only [Finset.mem_Icc] at hi ⊢; omega
    · obtain rfl : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
      rw [← fvc_P_blkCnt_succ h]
      exact hC (r + 1) (by simp)
  · rintro ⟨j, ⟨⟨hr, rfl⟩, hC⟩, m, ⟨hY, -⟩, hC1⟩
    have h : fvc_tauOK X (r + 1) := (fvc_P_tauOK_shift hr 1).2 hY
    refine ⟨h, fun i hi => ?_⟩
    rcases (show i ≤ r ∨ i = r + 1 by simp only [Finset.mem_Icc] at hi; omega) with hir | rfl
    · exact hC i (by simp only [Finset.mem_Icc] at hi ⊢; omega)
    · rw [fvc_P_blkCnt_succ h]; exact hC1 1 (by simp)

lemma fvc_P_Ev_zero (y : ℝ) : fvc_P_Ev y 0 = Set.univ := by
  ext X; simp [fvc_P_Ev, fvc_P_tauOK_zero]

/-- **Sub-iid product formula** for the order counts `C_i`. -/
theorem fvc_P_mu_Ev (p : unitInterval) (y : ℝ) (r : ℕ) :
    mu p (fvc_P_Ev y r) = mu p (fvc_P_Ev y 1) ^ r := by
  induction r with
  | zero => simp [fvc_P_Ev_zero]
  | succ r ih =>
    rw [fvc_P_Ev_succ, fvc_P_regen_mu p _ _ (fvc_P_dep_EvJ _ r) (fvc_P_dep_EvJ _ 1)
      (fvc_P_EvJ_disj _ r) (fvc_P_EvJ_disj _ 1), ← fvc_P_Ev_iUnion, ← fvc_P_Ev_iUnion, ih,
      pow_succ]

lemma fvc_P_measurableSet_Ev (y : ℝ) (r : ℕ) : MeasurableSet (fvc_P_Ev y r) := by
  rw [fvc_P_Ev_iUnion]; exact MeasurableSet.iUnion fun j => (fvc_P_dep_EvJ _ r j).measurableSet

lemma fvc_P_mu_Ev_one_add (p : unitInterval) (y : ℝ) :
    mu p (fvc_P_Ev y 1) + mu p {X | y < (fvc_blkCnt X 1 .C : ℝ)} ≤ 1 := by
  rw [← measure_union' _ (fvc_P_measurableSet_Ev y 1)]
  · exact prob_le_one
  · refine Set.disjoint_left.2 fun X h1 h2 => ?_
    have := h1.2 1 (by simp)
    simp only [Set.mem_setOf_eq] at h2; linarith

/-! ## The marginal law of `B_r` -/

/-- The a.s. regularity of the backward atoms at all shifts. -/
def fvc_P_Good : Set Seq := {X | ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X)}

lemma fvc_P_ae_Good (p : unitInterval) : ∀ᵐ X ∂(mu p), X ∈ fvc_P_Good := by
  filter_upwards [fvd_A_ae_OK_shift p] with X hX s n
  rw [fvd_A_OKn_iff]
  intro i _
  rw [fvd_A_iterate, fvd_A_shiftBy_shiftBy]; exact hX _

lemma fvc_P_mu_Good_compl (p : unitInterval) : mu p fvc_P_Goodᶜ = 0 :=
  ae_iff.1 (fvc_P_ae_Good p)

lemma fvc_P_sm_congr {s s' : ℕ → ℤ} : ∀ (m j : ℕ), (∀ k, j ≤ k → k ≤ j + m → s k = s' k) →
    fvc_sm s j m = fvc_sm s' j m := by
  intro m
  induction m with
  | zero => intro j h; simp only [fvc_sm]; exact h j le_rfl (by omega)
  | succ m ih =>
    intro j h
    simp only [fvc_sm]
    rw [h j le_rfl (by omega), ih (j + 1) fun k h1 h2 => h k (by omega) (by omega)]

lemma fvc_P_walkB_congr {s s' : ℕ → ℤ} {n : ℕ} (h : ∀ k ≤ n, s k = s' k) :
    fvc_walkB s n = fvc_walkB s' n := by
  have hk : ∀ j ∈ Finset.Icc 1 n, fvc_k s n j = fvc_k s' n j := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    unfold fvc_k fvc_sufMin
    rw [fvc_P_sm_congr (n - j) j fun k _ h2 => h k (by omega), h (j - 1) (by omega)]
  unfold fvc_walkB
  rw [Finset.filter_congr fun j hj => by rw [hk j hj]]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1)
  rw [hk j (Finset.mem_filter.1 hj).1, h j hj'.2, h (j - 1) (by omega)]

lemma fvc_P_Swalk_congr {a a' : ℕ → Bool × ℤ} {n : ℕ} (h : ∀ i < n, a i = a' i) (t : Bool) :
    ∀ k ≤ n, fvd_Swalk a t k = fvd_Swalk a' t k := by
  intro k hk
  unfold fvd_Swalk
  exact Finset.sum_congr rfl fun i hi => by rw [h i (by simp at hi; omega)]

lemma fvc_P_walkB_nonneg (s : ℕ → ℤ) (n : ℕ) : 0 ≤ fvc_walkB s n := by
  unfold fvc_walkB
  refine Finset.sum_nonneg fun j hj => ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  have := fvc_term_nonneg s (Finset.mem_Icc.1 hj1).2 hj2.le
  linarith

lemma fvc_P_blkB_nonneg (X : Seq) (i : ℕ) : 0 ≤ fvc_blkB X i := by
  unfold fvc_blkB fvc_blkBt
  have := fvc_P_walkB_nonneg (fvd_Swalk (fvd_A_atoms (fvc_blkSeq X i)) true) (fvc_blkN X i)
  have := fvc_P_walkB_nonneg (fvd_Swalk (fvd_A_atoms (fvc_blkSeq X i)) false) (fvc_blkN X i)
  omega

/-- The value of `B` for the first `n` atoms of `Z`. -/
def fvc_P_Bval (Z : Seq) (n : ℕ) : ℤ :=
  fvc_walkB (fvd_Swalk (fvd_A_atoms Z) true) n + fvc_walkB (fvd_Swalk (fvd_A_atoms Z) false) n

/-- `{τ_1 = m, B_1 > x}`, with the atoms required to be regular (a local event). -/
def fvc_P_LB (x : ℝ) (m : ℕ) : Set Seq :=
  {Y | (fvc_tauOK Y 1 ∧ fvc_tau Y 1 = m) ∧ ∃ n, fvd_A_OKn n (shiftBy (m : ℤ) Y) ∧
    fvd_A_time n (shiftBy (m : ℤ) Y) = m - 1 ∧ x < (fvc_P_Bval (shiftBy (m : ℤ) Y) n : ℝ)}

/-- `{τ_1 exists, B_1 > x}`. -/
def fvc_P_SB (x : ℝ) : Set Seq := {Y | fvc_tauOK Y 1 ∧ x < (fvc_blkB Y 1 : ℝ)}

lemma fvc_P_dep_LB (x : ℝ) (m : ℕ) : DepOn (Finset.Icc (1 : ℤ) m) (fvc_P_LB x m) := by
  refine fvc_P_depOn_symm fun Y Y' h ⟨hT, n, hOK, htime, hx⟩ => ⟨fvc_P_TJ_congr hT h, n, ?_⟩
  have hZ : ∀ i ∈ Finset.Icc (-((m - 1 : ℕ) : ℤ)) (-1),
      shiftBy (m : ℤ) Y i = shiftBy (m : ℤ) Y' i := by
    intro i hi
    exact h (i + m) (by simp only [Finset.mem_Icc] at hi ⊢; omega)
  obtain ⟨h1, h2, h3⟩ := fvd_A_congr hOK htime hZ
  refine ⟨h1, h2, ?_⟩
  have e : fvc_P_Bval (shiftBy (m : ℤ) Y') n = fvc_P_Bval (shiftBy (m : ℤ) Y) n := by
    unfold fvc_P_Bval
    rw [fvc_P_walkB_congr (fvc_P_Swalk_congr h3 true), fvc_P_walkB_congr
      (fvc_P_Swalk_congr h3 false)]
  rw [e]; exact hx

lemma fvc_P_LB_disj (x : ℝ) : Pairwise (Function.onFun Disjoint (fvc_P_LB x)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  rw [← ha.1.2, ← hb.1.2]

lemma fvc_P_blkLen_one (Y : Seq) : fvc_blkLen Y 1 = fvc_tau Y 1 - 1 := by
  unfold fvc_blkLen; rw [Nat.sub_self, fvc_P_tau_zero]; omega

lemma fvc_P_LB_subset (x : ℝ) : (⋃ m, fvc_P_LB x m) ⊆ fvc_P_SB x := by
  intro Y hY
  simp only [Set.mem_iUnion] at hY
  obtain ⟨m, ⟨h1, h2⟩, n, -, htime, hx⟩ := hY
  refine ⟨h1, ?_⟩
  have hseq : fvc_blkSeq Y 1 = shiftBy (m : ℤ) Y := by rw [fvc_blkSeq, h2]
  have hex : ∃ n, fvd_A_time n (fvc_blkSeq Y 1) = fvc_blkLen Y 1 :=
    ⟨n, by rw [hseq, htime, fvc_P_blkLen_one, h2]⟩
  have hN : fvc_blkN Y 1 = n := by
    rw [fvc_blkN, dif_pos hex]
    apply (fvd_A_time_strictMono (fvc_blkSeq Y 1)).injective
    show fvd_A_time (Nat.find hex) _ = fvd_A_time n _
    rw [Nat.find_spec hex, hseq, htime, fvc_P_blkLen_one, h2]
  have : fvc_blkB Y 1 = fvc_P_Bval (shiftBy (m : ℤ) Y) n := by
    rw [fvc_blkB, fvc_blkBt, fvc_blkBt, hN, hseq]; rfl
  rw [this]; exact hx

lemma fvc_P_SB_sub (x : ℝ) (hx : 0 ≤ x) (r : ℕ) :
    {X | fvc_tauOK X (r + 1) ∧ x < (fvc_blkB X (r + 1) : ℝ)} ∩ fvc_P_Good ⊆
      ⋃ j, fvc_P_TJ r j ∩ shiftBy (j : ℤ) ⁻¹' ⋃ m, fvc_P_LB x m := by
  rintro X ⟨⟨h, hB⟩, hG⟩
  obtain ⟨hr, hY, -⟩ := fvc_P_succ_data h
  set Y := shiftBy (fvc_tau X r) X with hYdef
  rw [fvc_P_blkB_succ h] at hB
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
  refine ⟨fvc_tau X r, ⟨hr, rfl⟩, fvc_tau Y 1, ⟨hY, rfl⟩, ?_⟩
  have hseq : fvc_blkSeq Y 1 = shiftBy (fvc_tau Y 1 : ℤ) Y := rfl
  by_cases hex : ∃ n, fvd_A_time n (fvc_blkSeq Y 1) = fvc_blkLen Y 1
  · refine ⟨Nat.find hex, ?_, ?_, ?_⟩
    · have e : shiftBy (fvc_tau Y 1 : ℤ) Y =
          shiftBy ((fvc_tau Y 1 : ℤ) + fvc_tau X r) X := GMS.FK2.shiftBy_shiftBy _ _ _
      rw [e]; exact hG _ _
    · rw [← hseq, Nat.find_spec hex, fvc_P_blkLen_one]
    · have : fvc_blkB Y 1 = fvc_P_Bval (shiftBy (fvc_tau Y 1 : ℤ) Y) (Nat.find hex) := by
        rw [fvc_blkB, fvc_blkBt, fvc_blkBt, fvc_blkN, dif_pos hex]; rfl
      rw [← this]; exact hB
  · have : fvc_blkB Y 1 = 0 := by
      rw [fvc_blkB, fvc_blkBt, fvc_blkBt, fvc_blkN, dif_neg hex]; simp [fvc_walkB]
    rw [this] at hB; simp at hB; linarith

/-- **Marginal bound**: `{τ_{r+1} exists, B_{r+1} > x}` has a measurable superset of measure
`≤ P[τ_1 exists, B_1 > x]`. -/
theorem fvc_P_B_marginal (p : unitInterval) (x : ℝ) (hx : 0 ≤ x) (r : ℕ) :
    ∃ T : Set Seq, MeasurableSet T ∧
      {X | fvc_tauOK X (r + 1) ∧ x < (fvc_blkB X (r + 1) : ℝ)} ⊆ T ∧
      mu p T ≤ mu p (fvc_P_SB x) := by
  set U := ⋃ j, fvc_P_TJ r j ∩ shiftBy (j : ℤ) ⁻¹' ⋃ m, fvc_P_LB x m
  have hU : MeasurableSet U := MeasurableSet.iUnion fun j => (fvc_P_dep_TJ r j).measurableSet.inter
    ((Sheffield.Proved.VC.mp_shiftBy p _).measurable
      (MeasurableSet.iUnion fun m => (fvc_P_dep_LB x m).measurableSet))
  refine ⟨U ∪ toMeasurable (mu p) fvc_P_Goodᶜ, hU.union (measurableSet_toMeasurable _ _), ?_, ?_⟩
  · intro X hX
    by_cases hG : X ∈ fvc_P_Good
    · exact Or.inl (fvc_P_SB_sub x hx r ⟨hX, hG⟩)
    · exact Or.inr (subset_toMeasurable _ _ hG)
  · calc mu p (U ∪ toMeasurable (mu p) fvc_P_Goodᶜ)
        ≤ mu p U + mu p (toMeasurable (mu p) fvc_P_Goodᶜ) := measure_union_le _ _
      _ = mu p U := by rw [measure_toMeasurable, fvc_P_mu_Good_compl, add_zero]
      _ = mu p (⋃ j, fvc_P_TJ r j) * mu p (⋃ m, fvc_P_LB x m) :=
          fvc_P_regen_mu p _ _ (fvc_P_dep_TJ r) (fvc_P_dep_LB x) (fvc_P_TJ_disj r)
            (fvc_P_LB_disj x)
      _ ≤ 1 * mu p (fvc_P_SB x) := mul_le_mul' prob_le_one (measure_mono (fvc_P_LB_subset x))
      _ = _ := one_mul _

end FV
