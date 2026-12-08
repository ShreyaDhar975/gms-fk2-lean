import FV.OuterForward1

/-!
# FV Lemma 19 (`lem:fp-tails`), part 2: the occupation identity for the first forward block

Source: `source/finite_volume_proof_reviewed.tex`, l.2140-2185 (eqs. `fp-word-law`,
`fp-occupation`).

Main result `fvc_F_occupation` (atom-time form of eq. `fp-occupation`): for every functional
`Ψ n a` of the first `n` atoms,
`P[τ_1 < ∞, the block Y_1 is a union of atoms, Ψ(N_1, atoms of Y_1)]
   = (p/2) ∑_n Q[both atom walks ≥ 0 on [0,n], Ψ(n, ·)]`,
where `Q` is the iid atom law (`fvd_A_law`).  The proof: `{τ_1 = L + 1}` is
`{X_{L+1} = F} ∩ {R(X_1⋯X_L)` has typed orders only`}` (`fvc_F_tau1_iff`), the second event is
read backwards from `X_L` by the atoms of `θ^{L+1} X` and is the event that `L` is an atom
boundary at which both atom walks have stayed `≥ 0` (`fvc_F_core_good`); it is independent of
`X_{L+1}`, and the sum over `L` removes the constraint on the raw length (eq. `fp-word-law`
summed over words, l.2181-2185).

Consequences: `fvc_F_B_le` (for `B_1`) and `fvc_F_C_ge` (for `C_1`, using `C_1 = S^C_{N_1}`,
eq. `fp-C-endpoint`).

*Deviation.* The paper's `fp-occupation` is stated in the own time of one colour, with the
weights `w_n`; we keep the atom time here and pass to own times through the three-sequence
model in `FV/OuterForward3.lean`. Finiteness of `τ_1` (GMSI Cor. 6.3) is not needed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

noncomputable section

namespace FV

/-- `Ψ n a` only depends on the first `n` atoms. -/
def fvc_F_Local (Ψ : ℕ → (ℕ → Bool × ℤ) → Prop) : Prop :=
  ∀ n a a', (∀ i < n, a i = a' i) → (Ψ n a ↔ Ψ n a')

/-- `D_{n,L}`: `n` well-defined atoms of total length `L`, both walks `≥ 0`, and `Ψ`. -/
def fvc_F_D (Ψ : ℕ → (ℕ → Bool × ℤ) → Prop) (n L : ℕ) : Set Seq :=
  {X | fvd_A_OKn n X ∧ fvd_A_time n X = L ∧ fvc_F_good n (fvd_A_atoms X) ∧ Ψ n (fvd_A_atoms X)}

/-- `D_n = ⋃_L D_{n,L}`. -/
def fvc_F_Dn (Ψ : ℕ → (ℕ → Bool × ℤ) → Prop) (n : ℕ) : Set Seq :=
  {X | fvd_A_OKn n X ∧ fvc_F_good n (fvd_A_atoms X) ∧ Ψ n (fvd_A_atoms X)}

/-- The iid atom law. -/
abbrev fvc_F_Q (p : unitInterval) : Measure (ℕ → Bool × ℤ) :=
  Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p)

lemma fvc_F_good_local (n : ℕ) (a a' : ℕ → Bool × ℤ) (h : ∀ i < n, a i = a' i) :
    fvc_F_good n a ↔ fvc_F_good n a' := by
  have hS : ∀ t i, i ≤ n → fvd_Swalk a t i = fvd_Swalk a' t i := by
    intro t i hi
    unfold fvd_Swalk
    exact Finset.sum_congr rfl fun j hj => by rw [h j (by simp at hj; omega)]
  unfold fvc_F_good fvd_SH fvd_SC
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [hS true i hi, hS false i hi]

lemma fvc_F_dep_D {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ) (n L : ℕ) :
    DepOn (Finset.Icc (-(L : ℤ)) (-1)) (fvc_F_D Ψ n L) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(L : ℤ)) (-1), X i = X' i) →
      X ∈ fvc_F_D Ψ n L → X' ∈ fvc_F_D Ψ n L := by
    rintro X X' h ⟨hOK, hL, hg, hp⟩
    obtain ⟨a, b, c⟩ := fvd_A_congr hOK hL h
    have hc : ∀ i < n, fvd_A_atoms X i = fvd_A_atoms X' i := fun i hi => (c i hi).symm
    exact ⟨a, b, (fvc_F_good_local n _ _ hc).1 hg, (hΨ n _ _ hc).1 hp⟩
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma fvc_F_time_inj (X : Seq) {m n : ℕ} (h : fvd_A_time m X = fvd_A_time n X) : m = n :=
  (fvd_A_time_strictMono X).injective h

lemma fvc_F_dep_U {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ) (L : ℕ) :
    DepOn (Finset.Icc (-(L : ℤ)) (-1)) (⋃ n, fvc_F_D Ψ n L) := by
  intro X X' h
  simp only [Set.mem_iUnion]
  exact exists_congr fun n => fvc_F_dep_D hΨ n L X X' h

lemma fvc_F_mu_U (p : unitInterval) {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ)
    (L : ℕ) : mu p (⋃ n, fvc_F_D Ψ n L) = ∑' n, mu p (fvc_F_D Ψ n L) := by
  refine measure_iUnion (fun a b hab => Set.disjoint_left.2 fun X ha hb => hab ?_)
    (fun n => (fvc_F_dep_D hΨ n L).measurableSet)
  exact fvc_F_time_inj X (ha.2.1.trans hb.2.1.symm)

lemma fvc_F_sum_L (p : unitInterval) {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ)
    (n : ℕ) : ∑' L, mu p (fvc_F_D Ψ n L) = mu p (fvc_F_Dn Ψ n) := by
  rw [← measure_iUnion]
  · congr 1
    ext X
    simp only [fvc_F_D, fvc_F_Dn, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨_, h1, rfl, h2, h3⟩⟩
  · intro a b hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    rw [← ha.2.1, ← hb.2.1]
  · exact fun L => (fvc_F_dep_D hΨ n L).measurableSet

lemma fvc_F_meas_set {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ) (n : ℕ) :
    MeasurableSet {a : ℕ → Bool × ℤ | fvc_F_good n a ∧ Ψ n a} := by
  have hf : Measurable fun a : ℕ → Bool × ℤ => decide (fvc_F_good n a ∧ Ψ n a) := by
    refine fvd_A_meas_fin n fun a a' h => ?_
    rw [fvc_F_good_local n a a' h, hΨ n a a' h]
  have : {a : ℕ → Bool × ℤ | fvc_F_good n a ∧ Ψ n a} =
      (fun a : ℕ → Bool × ℤ => decide (fvc_F_good n a ∧ Ψ n a)) ⁻¹' {true} := by
    ext a; simp
  rw [this]; exact hf (measurableSet_singleton _)

lemma fvc_F_mu_Dn (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ) (n : ℕ) :
    mu p (fvc_F_Dn Ψ n) = fvc_F_Q p {a | fvc_F_good n a ∧ Ψ n a} := by
  rw [fvc_F_Q, ← fvd_A_law p hp0 hp, Measure.map_apply fvd_A_measurable_atoms (fvc_F_meas_set hΨ n)]
  refine measure_congr ?_
  filter_upwards [fvd_A_ae_OKn p] with X hX
  simp only [fvc_F_Dn, Set.mem_preimage, Set.mem_ofPred_eq, eq_iff_iff]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hX n, h.1, h.2⟩⟩

/-- A.s. all atoms of all shifts are well defined. -/
lemma fvc_F_ae_G (p : unitInterval) :
    ∀ᵐ X ∂(mu p), ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X) := by
  filter_upwards [fvd_A_ae_OK_shift p] with X hX s n
  rw [fvd_A_OKn_iff]
  intro i _
  rw [fvd_A_iterate, fvd_A_shiftBy_shiftBy]; exact hX _

/-- `P[X_0 = F, D] = (p/2) P[D]` for `D` read from `X_{-L} ⋯ X_{-1}`. -/
lemma fvc_F_mu_FU (p : unitInterval) {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ)
    (L : ℕ) :
    mu p ({X : Seq | X 0 = .flex} ∩ ⋃ n, fvc_F_D Ψ n L) =
      ENNReal.ofReal (p / 2) * ∑' n, mu p (fvc_F_D Ψ n L) := by
  have hd : Disjoint ({0} : Finset ℤ) (Finset.Icc (-(L : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
  have hA : DepOn ({0} : Finset ℤ) {X : Seq | X 0 = .flex} := by
    intro X X' h
    simp only [Set.mem_ofPred_eq]
    rw [h 0 (Finset.mem_singleton_self 0)]
  rw [indep_inter p hd hA (fvc_F_dep_U hΨ L), fvc_F_mu_U p hΨ L, GMS.FK2.mu_coord,
    fvd_A_symLaw_flex]

/-- The `L`-th piece `θ^{-(L+1)} ({X_0 = F} ∩ ⋃_n D_{n,L})`. -/
def fvc_F_P (Ψ : ℕ → (ℕ → Bool × ℤ) → Prop) (L : ℕ) : Set Seq :=
  shiftBy ((L : ℤ) + 1) ⁻¹' ({X : Seq | X 0 = .flex} ∩ ⋃ n, fvc_F_D Ψ n L)

/-- The occupation event for the first block. -/
def fvc_F_E (Ψ : ℕ → (ℕ → Bool × ℤ) → Prop) : Set Seq :=
  {X | fvc_tauOK X 1 ∧ (∃ n, fvd_A_time n (fvc_blkSeq X 1) = fvc_blkLen X 1) ∧
    Ψ (fvc_blkN X 1) (fvd_A_atoms (fvc_blkSeq X 1))}

lemma fvc_F_blk_of_tau {X : Seq} {L : ℕ} (hτ : fvc_tau X 1 = L + 1) :
    fvc_blkSeq X 1 = shiftBy ((L : ℤ) + 1) X ∧ fvc_blkLen X 1 = L := by
  refine ⟨?_, ?_⟩
  · unfold fvc_blkSeq; rw [hτ]; push_cast; rfl
  · unfold fvc_blkLen; simp only [Nat.sub_self, fvc_F_tau0, hτ]; omega

lemma fvc_F_blkN_eq {X : Seq} {L n : ℕ} (hτ : fvc_tau X 1 = L + 1)
    (hn : fvd_A_time n (shiftBy ((L : ℤ) + 1) X) = L) : fvc_blkN X 1 = n := by
  obtain ⟨h1, h2⟩ := fvc_F_blk_of_tau hτ
  have hex : ∃ m, fvd_A_time m (fvc_blkSeq X 1) = fvc_blkLen X 1 := ⟨n, by rw [h1, h2]; exact hn⟩
  unfold fvc_blkN; rw [dif_pos hex]
  have hn' : fvd_A_time n (fvc_blkSeq X 1) = fvc_blkLen X 1 := by rw [h1, h2]; exact hn
  exact fvc_F_time_inj _ ((Nat.find_spec hex).trans hn'.symm)

/-- On a piece, `τ_1 = L + 1`. -/
lemma fvc_F_P_tau {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} {X : Seq}
    (hG : ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X)) {L : ℕ} (hX : X ∈ fvc_F_P Ψ L) :
    (fvc_tauOK X 1 ∧ fvc_tau X 1 = L + 1) ∧ ∃ n, shiftBy ((L : ℤ) + 1) X ∈ fvc_F_D Ψ n L := by
  simp only [fvc_F_P, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_iUnion] at hX
  obtain ⟨hF, n, hD⟩ := hX
  refine ⟨?_, n, hD⟩
  obtain ⟨-, hL, hg, -⟩ := hD
  obtain ⟨hcF, hbur, -⟩ := fvc_F_core_good _ (hG _) n
  rw [hL] at hcF hbur
  rw [fvc_F_tau1_iff, fvc_F_window_shift]
  refine ⟨hcF, hbur.2 hg, ?_⟩
  simpa [shiftBy] using hF

lemma fvc_F_E_iff {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} {X : Seq}
    (hG : ∀ (s : ℤ) (n : ℕ), fvd_A_OKn n (shiftBy s X)) :
    X ∈ fvc_F_E Ψ ↔ ∃ L, X ∈ fvc_F_P Ψ L := by
  constructor
  · rintro ⟨hok, hex, hΨ⟩
    have h1 := fvc_F_tau1_pos hok
    set L := fvc_tau X 1 - 1
    have hτ : fvc_tau X 1 = L + 1 := by omega
    obtain ⟨hcF, hbur, hF⟩ := (fvc_F_tau1_iff X L).1 ⟨hok, hτ⟩
    obtain ⟨e1, e2⟩ := fvc_F_blk_of_tau hτ
    have hex' := hex
    rw [e1, e2] at hex'
    obtain ⟨n, hn⟩ := hex'
    have hN := fvc_F_blkN_eq hτ hn
    rw [hN, e1] at hΨ
    refine ⟨L, ?_⟩
    simp only [fvc_F_P, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion]
    refine ⟨by simpa [shiftBy] using hF, n, hG _ n, hn, ?_, hΨ⟩
    obtain ⟨-, hb, -⟩ := fvc_F_core_good _ (hG ((L : ℤ) + 1)) n
    rw [hn, ← fvc_F_window_shift] at hb
    exact hb.1 hbur
  · rintro ⟨L, hP⟩
    obtain ⟨⟨hok, hτ⟩, n, hD⟩ := fvc_F_P_tau hG hP
    obtain ⟨e1, e2⟩ := fvc_F_blk_of_tau hτ
    obtain ⟨-, hn, -, hΨ⟩ := hD
    refine ⟨hok, ⟨n, by rw [e1, e2]; exact hn⟩, ?_⟩
    rw [fvc_F_blkN_eq hτ hn, e1]; exact hΨ

/-- **Occupation identity** (atom-time form of eq. `fp-occupation`, l.2163-2185). -/
theorem fvc_F_occupation (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ) :
    mu p (fvc_F_E Ψ) =
      ENNReal.ofReal (p / 2) * ∑' n, fvc_F_Q p {a | fvc_F_good n a ∧ Ψ n a} := by
  have hae : fvc_F_E Ψ =ᵐ[mu p] ⋃ L, fvc_F_P Ψ L := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [fvc_F_ae_G p] with X hX
    rw [Set.mem_iUnion]; exact fvc_F_E_iff hX
  have hmeas : ∀ L, MeasurableSet (fvc_F_P Ψ L) := fun L =>
    (fvd_A_measurable_shiftBy _) ((measurableSet_eq_fun (measurable_pi_apply 0)
      measurable_const).inter (fvc_F_dep_U hΨ L).measurableSet)
  have hdisj : Pairwise (Function.onFun (AEDisjoint (mu p)) (fvc_F_P Ψ)) := by
    intro L L' hLL'
    refine measure_mono_null (fun X hX => ?_) (ae_iff.1 (fvc_F_ae_G p))
    simp only [Set.mem_ofPred_eq]
    intro hG
    have h1 := (fvc_F_P_tau hG hX.1).1.2
    have h2 := (fvc_F_P_tau hG hX.2).1.2
    exact hLL' (by omega)
  rw [measure_congr hae, measure_iUnion₀ hdisj fun L => (hmeas L).nullMeasurableSet]
  have hP : ∀ L, mu p (fvc_F_P Ψ L) = ENNReal.ofReal (p / 2) * ∑' n, mu p (fvc_F_D Ψ n L) := by
    intro L
    rw [fvc_F_P, (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
      ((measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
        (fvc_F_dep_U hΨ L).measurableSet).nullMeasurableSet, fvc_F_mu_FU p hΨ L]
  simp_rw [hP]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  congr 1
  refine tsum_congr fun n => ?_
  rw [fvc_F_sum_L p hΨ n, fvc_F_mu_Dn p hp0 hp hΨ n]

/-! ## The two consequences -/

/-- The functional for `B_1 > x`. -/
def fvc_F_PsiB (x : ℝ) (n : ℕ) (a : ℕ → Bool × ℤ) : Prop :=
  x < ((fvc_walkB (fvd_SH a) n + fvc_walkB (fvd_SC a) n : ℤ) : ℝ)

/-- The functional for `C_1 > x`. -/
def fvc_F_PsiC (x : ℝ) (n : ℕ) (a : ℕ → Bool × ℤ) : Prop := x < ((fvd_SC a n : ℤ) : ℝ)

lemma fvc_F_walkB_local (n : ℕ) (a a' : ℕ → Bool × ℤ) (h : ∀ i < n, a i = a' i) (t : Bool) :
    fvc_walkB (fvd_Swalk a t) n = fvc_walkB (fvd_Swalk a' t) n := by
  refine fvc_F_walkB_local' _ _ n fun i hi => ?_
  unfold fvd_Swalk
  exact Finset.sum_congr rfl fun j hj => by rw [h j (by simp at hj; omega)]

lemma fvc_F_PsiB_local (x : ℝ) : fvc_F_Local (fvc_F_PsiB x) := by
  intro n a a' h
  unfold fvc_F_PsiB fvd_SH fvd_SC
  rw [fvc_F_walkB_local n a a' h true, fvc_F_walkB_local n a a' h false]

lemma fvc_F_PsiC_local (x : ℝ) : fvc_F_Local (fvc_F_PsiC x) := by
  intro n a a' h
  unfold fvc_F_PsiC fvd_SC fvd_Swalk
  rw [Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]]

/-- Upper bound for `B_1` through the occupation identity (the junk value of `B_1` when
`τ_1 = ∞` is `0`). -/
theorem fvc_F_B_le (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {x : ℝ}
    (hx : 0 ≤ x) :
    mu p {X | x < (fvc_blkB X 1 : ℝ)} ≤
      ENNReal.ofReal (p / 2) * ∑' n, fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiB x n a} := by
  rw [← fvc_F_occupation p hp0 hp (fvc_F_PsiB_local x)]
  refine measure_mono fun X hX => ?_
  simp only [Set.mem_ofPred_eq] at hX
  have hN : fvc_blkN X 1 ≠ 0 := by
    intro h0
    unfold fvc_blkB fvc_blkBt at hX
    rw [h0] at hX
    simp [fvc_walkB] at hX; linarith
  have hex : ∃ n, fvd_A_time n (fvc_blkSeq X 1) = fvc_blkLen X 1 := by
    by_contra hne
    exact hN (by unfold fvc_blkN; rw [dif_neg hne])
  have hok : fvc_tauOK X 1 := by
    by_contra hne
    have ht : fvc_tau X 1 = 0 := by unfold fvc_tau; rw [dif_neg hne]
    have hl : fvc_blkLen X 1 = 0 := by unfold fvc_blkLen; rw [ht]; simp
    have h0 : ∃ n, fvd_A_time n (fvc_blkSeq X 1) = fvc_blkLen X 1 := ⟨0, by rw [hl]; rfl⟩
    exact hN (by
      unfold fvc_blkN; rw [dif_pos h0]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' h0 (by rw [hl]; rfl)))
  exact ⟨hok, hex, hX⟩

/-- Lower bound for `C_1` through the occupation identity and `C_1 = S^C_{N_1}`. -/
theorem fvc_F_C_ge (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (x : ℝ) :
    ENNReal.ofReal (p / 2) * ∑' n, fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiC x n a} ≤
      mu p {X | x < (fvc_blkCnt X 1 .C : ℝ)} := by
  rw [← fvc_F_occupation p hp0 hp (fvc_F_PsiC_local x)]
  refine measure_mono_ae ?_
  filter_upwards [fvc_F_ae_G p] with X hG hX
  rw [fvc_F_E_iff hG] at hX
  obtain ⟨L, hP⟩ := hX
  obtain ⟨⟨hok, hτ⟩, n, hD⟩ := fvc_F_P_tau hG hP
  obtain ⟨-, hn, hg, hΨ⟩ := hD
  obtain ⟨-, -, hO⟩ := fvc_F_core_good _ (hG ((L : ℤ) + 1)) n
  have hC := (hO hg).1
  rw [hn, ← fvc_F_window_shift] at hC
  have hw : fvc_blkCnt X 1 .C = cO (window X 1 (L : ℤ)) .C := by
    unfold fvc_blkCnt
    simp only [Nat.sub_self, fvc_F_tau0, hτ]
    congr 2 <;> push_cast <;> ring
  rw [hw]
  unfold fvc_F_PsiC at hΨ
  rw [← hC] at hΨ
  exact_mod_cast hΨ

end FV
