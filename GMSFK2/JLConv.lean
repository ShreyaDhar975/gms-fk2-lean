import GMSFK2.Regen

/-!
# The law of `(J_m^H, L_m^H)` is a convolution power

`qJL p m k l = P(J_m^H = k ≥ 1, L_m^H = l)`. By regeneration at `J_m^H` (`Regen.lean`) and
independence of disjoint blocks of the iid sequence:

`qJL p (m+1) K L = ∑_{1 ≤ j < K} ∑_{l'} qJL p m j l' · qJL p 1 (K − j) (L − l')` (`qJL_succ`).

So `(J_m^H, L_m^H)` has the law of a sum of `m` iid copies of `(J_1^H, L_1^H)` (paper: "the words
`X(−J_m^H, −J_{m−1}^H − 1)` are iid").
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy Y_shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-- `{J_m^H = k ≥ 1, L_m^H = l}`. -/
def EJL (m k : ℕ) (l : ℤ) : Set Seq := {X | 1 ≤ JH X m ∧ JH X m = k ∧ LH X m = l}

/-- `P(J_m^H = k ≥ 1, L_m^H = l)`. -/
def qJL (p : unitInterval) (m k : ℕ) (l : ℤ) : ℝ≥0∞ := mu p (EJL m k l)

lemma window_congr_Icc {X X' : Seq} {a b : ℤ} (h : ∀ i ∈ Finset.Icc a b, X i = X' i) :
    window X a b = window X' a b := by
  have := (depOn_window (a := a) (b := b) (fun r => r = window X a b)) X X' h
  exact (this.1 rfl).symm

lemma NH_congr {X X' : Seq} {k : ℕ} (h : ∀ i ∈ Finset.Icc (-(k : ℤ)) (-1), X i = X' i) {j : ℕ}
    (hj : j ≤ k) : NH X j = NH X' j := by
  unfold NH
  rw [window_congr_Icc (fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega))]

lemma depOn_EJL (m k : ℕ) (l : ℤ) : DepOn (Finset.Icc (-(k : ℤ)) (-1)) (EJL m k l) := by
  intro X X' h
  have key : ∀ {X X' : Seq}, (∀ i ∈ Finset.Icc (-(k : ℤ)) (-1), X i = X' i) →
      X ∈ EJL m k l → X' ∈ EJL m k l := by
    intro X X' h ⟨h1, h2, h3⟩
    have hk : 1 ≤ k := h2 ▸ h1
    have hJ : JH X' m = k := by
      have := (JH_eq_iff X m k).1 h2
      rcases this with ⟨hk0, -⟩ | ⟨-, hNk, hlt⟩
      · omega
      · refine (JH_eq_iff X' m k).2 (Or.inr ⟨hk, ?_, fun j hj1 hjk => ?_⟩)
        · rw [← NH_congr h le_rfl]; exact hNk
        · rw [← NH_congr h hjk.le]; exact hlt j hj1 hjk
    refine ⟨hJ ▸ hk, hJ, ?_⟩
    rw [← h3]
    simp only [LH, hJ, h2]
    rw [window_congr_Icc h]
  exact ⟨key h, key fun i hi => (h i hi).symm⟩

/-- The shifted event `{J_1^H(θ^{−j}X) = a, L_1^H(θ^{−j}X) = b}`. -/
def FJL (j a : ℕ) (b : ℤ) : Set Seq := shiftBy (-(j : ℤ)) ⁻¹' EJL 1 a b

lemma depOn_FJL (j a : ℕ) (b : ℤ) :
    DepOn (Finset.Icc (-(j : ℤ) - a) (-(j : ℤ) - 1)) (FJL j a b) := by
  intro X X' h
  refine depOn_EJL 1 a b _ _ fun i hi => ?_
  simp only [shiftBy]
  apply h
  simp only [Finset.mem_Icc] at hi ⊢; omega

lemma disjoint_blocks (j a : ℕ) :
    Disjoint (Finset.Icc (-(j : ℤ)) (-1)) (Finset.Icc (-(j : ℤ) - a) (-(j : ℤ) - 1)) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [Finset.mem_Icc] at h1 h2; omega

lemma mu_FJL (p : unitInterval) (j a : ℕ) (b : ℤ) : mu p (FJL j a b) = qJL p 1 a b :=
  (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
    (depOn_EJL 1 a b).measurableSet.nullMeasurableSet

/-- First hits are ordered: `J_m^H < J_{m+1}^H` when the latter exists. -/
lemma JH_lt_succ {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m)
    (h : 1 ≤ JH X (m + 1)) : 1 ≤ JH X m ∧ JH X m < JH X (m + 1) := by
  set K := JH X (m + 1)
  obtain ⟨hK, hKb⟩ := (JH_hit_iff hX (by omega) K).1 ⟨h, rfl⟩
  obtain ⟨i, hi, hfi⟩ := exists_eq_of_unit_steps (m := (m : ℤ)) (RW X .H) (RW_step X .H) K
    (by rw [RW_zero]; exact_mod_cast Nat.zero_le m) (by rw [hK]; push_cast; linarith)
  have hex : ∃ j, RW X .H j = m := ⟨i, hfi⟩
  set T := Nat.find hex
  have hT : RW X .H T = m := Nat.find_spec hex
  have hTb : ∀ i < T, RW X .H i < m := by
    intro i' hi'
    by_contra hc; push Not at hc
    obtain ⟨i'', hi'', hfi''⟩ := exists_eq_of_unit_steps (RW X .H) (RW_step X .H) i'
      (by rw [RW_zero]; exact_mod_cast Nat.zero_le m) hc
    exact Nat.find_min hex (lt_of_le_of_lt hi'' hi') hfi''
  obtain ⟨hT1, hJT⟩ := (JH_hit_iff hX hm T).2 ⟨hT, hTb⟩
  refine ⟨hJT ▸ hT1, ?_⟩
  rw [hJT]
  have hTi : T ≤ i := Nat.find_min' hex hfi
  have hiK : i ≠ K := by rintro rfl; rw [hK] at hfi; push_cast at hfi; omega
  omega

/-- The decomposition of `{J_{m+1}^H = K, L_{m+1}^H = L}` (a.s.). -/
lemma EJL_succ_iff {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (L : ℤ) :
    X ∈ EJL (m + 1) K L ↔ ∃ j ∈ Finset.Ico 1 K, ∃ l' : ℤ,
      X ∈ EJL m j l' ∧ X ∈ FJL j (K - j) (L - l') := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hJ1, hJlt⟩ := JH_lt_succ hX hm h1
    set J := JH X m
    have hk : 1 ≤ K - J := by omega
    have hJK : JH X (m + 1) = J + (K - J) := by omega
    have hsh := (JH_succ_iff hX hm hJ1 rfl (K - J) hk).1 hJK
    have hL := LH_succ hX hm hJ1 rfl hk hJK
    refine ⟨J, Finset.mem_Ico.2 ⟨hJ1, by omega⟩, LH X m, ⟨hJ1, rfl, rfl⟩, ?_⟩
    refine ⟨hsh ▸ hk, hsh, ?_⟩
    rw [← h3, hL]; ring
  · rintro ⟨j, hj, l', ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
    rw [Finset.mem_Ico] at hj
    subst h2
    have hk : 1 ≤ K - JH X m := by omega
    have hJK := (JH_succ_iff hX hm h1 rfl (K - JH X m) hk).2 h5
    rw [show JH X m + (K - JH X m) = K by omega] at hJK
    have hL := LH_succ hX hm h1 rfl hk (by rw [hJK]; omega)
    refine ⟨by omega, hJK, ?_⟩
    rw [hL, h3, h6]; ring

/-- **Convolution identity.** -/
theorem qJL_succ (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (L : ℤ) :
    qJL p (m + 1) K L =
      ∑ j ∈ Finset.Ico 1 K, ∑' l' : ℤ, qJL p m j l' * qJL p 1 (K - j) (L - l') := by
  have hae : EJL (m + 1) K L =ᵐ[mu p]
      (⋃ j ∈ Finset.Ico 1 K, ⋃ l' : ℤ, EJL m j l' ∩ FJL j (K - j) (L - l')) := by
    filter_upwards [ae_noflex p] with X hX
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact EJL_succ_iff hX hm K L
  unfold qJL
  rw [measure_congr hae, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [measure_iUnion]
    · refine tsum_congr fun l' => ?_
      rw [indep_inter p (disjoint_blocks j (K - j)) (depOn_EJL m j l') (depOn_FJL _ _ _),
        mu_FJL]
      rfl
    · intro a b hab
      refine Set.disjoint_left.2 fun X ha hb => hab ?_
      rw [← ha.1.2.2, ← hb.1.2.2]
    · exact fun l' => (depOn_EJL m j l').measurableSet.inter (depOn_FJL _ _ _).measurableSet
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    simp only [Set.mem_iUnion] at ha hb
    obtain ⟨l1, h1⟩ := ha; obtain ⟨l2, h2⟩ := hb
    rw [← h1.1.2.1, ← h2.1.2.1]
  · exact fun j _ => MeasurableSet.iUnion fun l' =>
      (depOn_EJL m j l').measurableSet.inter (depOn_FJL _ _ _).measurableSet

end FK2
end GMS

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy Y_shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### Total mass: `P(J_m^H < ∞) = P(J_1^H < ∞)^m` -/

/-- `{J_m^H = j ≥ 1}`. -/
def EJ (m j : ℕ) : Set Seq := {X | 1 ≤ JH X m ∧ JH X m = j}

/-- `{J_m^H < ∞}`, i.e. `{J_m^H ≥ 1}` with the junk convention. -/
def HJ (m : ℕ) : Set Seq := {X | 1 ≤ JH X m}

lemma depOn_iUnion {T : Finset ℤ} {ι : Type*} {A : ι → Set Seq} (h : ∀ i, DepOn T (A i)) :
    DepOn T (⋃ i, A i) := by
  intro X X' hX
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => h i X X' hX

lemma EJ_eq (m j : ℕ) : EJ m j = ⋃ l : ℤ, EJL m j l := by
  ext X; simp only [EJ, EJL, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun h => ⟨_, h.1, h.2, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩

lemma depOn_EJ (m j : ℕ) : DepOn (Finset.Icc (-(j : ℤ)) (-1)) (EJ m j) := by
  rw [EJ_eq]; exact depOn_iUnion fun l => depOn_EJL m j l

lemma HJ_eq (m : ℕ) : HJ m = ⋃ j, EJ m j := by
  ext X; simp only [HJ, EJ, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

lemma disj_EJ (m : ℕ) : Pairwise (Function.onFun Disjoint (EJ m)) := by
  intro a b hab
  refine Set.disjoint_left.2 fun X ha hb => hab ?_
  rw [← ha.2, ← hb.2]

lemma mu_HJ (p : unitInterval) (m : ℕ) : mu p (HJ m) = ∑' j, mu p (EJ m j) := by
  rw [HJ_eq, measure_iUnion (disj_EJ m) fun j => (depOn_EJ m j).measurableSet]

theorem mu_HJ_succ (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    mu p (HJ (m + 1)) = mu p (HJ m) * mu p (HJ 1) := by
  have hae : HJ (m + 1) =ᵐ[mu p]
      ⋃ j, ⋃ a, EJ m j ∩ shiftBy (-(j : ℤ)) ⁻¹' EJ 1 a := by
    filter_upwards [ae_noflex p] with X hX
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro h
      obtain ⟨hJ1, hJlt⟩ := JH_lt_succ hX hm h
      have hk : 1 ≤ JH X (m + 1) - JH X m := by omega
      have hsh := (JH_succ_iff hX hm hJ1 rfl _ hk).1 (by omega)
      exact ⟨JH X m, _, ⟨hJ1, rfl⟩, hsh ▸ hk, hsh⟩
    · rintro ⟨j, a, ⟨h1, h2⟩, h3, h4⟩
      subst h2
      have := (JH_succ_iff hX hm h1 rfl a (h4 ▸ h3)).2 h4
      show 1 ≤ JH X (m + 1)
      omega
  rw [measure_congr hae, measure_iUnion, mu_HJ, mu_HJ, ← ENNReal.tsum_mul_right]
  · refine tsum_congr fun j => ?_
    rw [measure_iUnion, ← ENNReal.tsum_mul_left]
    · refine tsum_congr fun a => ?_
      have hd : Disjoint (Finset.Icc (-(j : ℤ)) (-1)) (Finset.Icc (-(j : ℤ) - a) (-(j : ℤ) - 1)) :=
        disjoint_blocks j a
      have hF : DepOn (Finset.Icc (-(j : ℤ) - a) (-(j : ℤ) - 1)) (shiftBy (-(j : ℤ)) ⁻¹' EJ 1 a) := by
        intro X X' h
        refine depOn_EJ 1 a _ _ fun i hi => ?_
        simp only [shiftBy]; apply h
        simp only [Finset.mem_Icc] at hi ⊢; omega
      rw [indep_inter p hd (depOn_EJ m j) hF, (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
        (depOn_EJ 1 a).measurableSet.nullMeasurableSet]
    · intro a b hab
      exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Disjoint.preimage _ (disj_EJ 1 hab))
    · exact fun a => (depOn_EJ m j).measurableSet.inter
        ((depOn_EJ 1 a).measurableSet.preimage (Sheffield.Proved.VC.mp_shiftBy p _).measurable)
  · intro a b hab
    refine Set.disjoint_left.2 fun X ha hb => hab ?_
    simp only [Set.mem_iUnion] at ha hb
    obtain ⟨_, h1⟩ := ha; obtain ⟨_, h2⟩ := hb
    rw [← h1.1.2, ← h2.1.2]
  · exact fun j => MeasurableSet.iUnion fun a => (depOn_EJ m j).measurableSet.inter
      ((depOn_EJ 1 a).measurableSet.preimage (Sheffield.Proved.VC.mp_shiftBy p _).measurable)

theorem mu_HJ_pow (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    mu p (HJ m) = mu p (HJ 1) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · rw [mu_HJ_succ p hpos, ih hpos, pow_succ]

end FK2
end GMS
