import GMSFK2.LongSup
import GMSFK2.JMarg

/-!
# Lemma `prop-J^H-time-reg`

For each `q ∈ (0,1)` there is `A > 0` with
`P(sup_{j ≤ n} |X(-j,-1)| ≤ A √n | E_n) ≥ 1 - q` for all `n ≥ 1`, where
`E_n = {n = J_m^H for some m}`.

**The paper's proof has a gap** (see PROGRESS_LOG): it claims
`P(sup > A√n, J_m = n) ≼ e^{-a A √n / m} m^{-2}`, but the "same argument" only gives
`e^{-a A} m^{-2}`, and summing `m^{-2}` over `m ≤ ε√n` gives `O(1)`, not `O(n^{-1/2})`. The
small-`m` range is a big-jump regime that the paper's estimates do not cover.

**Route used here (no new premise).** Split `E_n` by `m = N_H(X(-n,-1))`.
* `m > ε√n`: block split at `J_{⌊m/2⌋}` (J-only version of `mu_EJL_split`). One block carries the
  sup (`wordlength_back`, `e^{-cA}`), the other the marginal local bound `JH_marg`
  (`K m^{-2}`). Summing `m^{-2}` over `m > ε√n` gives `2/(ε√n)`.
* `m ≤ ε√n`: no sup needed. `E_n` forces `E_{n-b}` on the left block `[-n, -b-1]`
  (orders of a left factor survive), and `N_H` is monotone, so `N_H(X(-b,-1)) ≤ ε√n` on the
  right block `[-b,-1]`, `b = ⌊n/2⌋`. The blocks are independent:
  `P ≤ P(E_{n-b}) · P(J_{M+1} > b) ≤ (C/√n) · (C (ε√n + 1)/√n)`.
* Divide by `P(E_n) ≍ n^{-1/2}` (`JH_time`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### `J`-only events -/

lemma EJ_add_iff {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (K : ℕ) : X ∈ EJ (m + n) K ↔
      ∃ j ∈ Finset.Ico 1 K, X ∈ EJ m j ∧ shiftBy (-(j : ℤ)) X ∈ EJ n (K - j) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj, l', h3, h4⟩ := (EJL_add_iff hX hm n hn K (LH X (m + n))).1 ⟨h1, h2, rfl⟩
    exact ⟨j, hj, ⟨h3.1, h3.2.1⟩, ⟨h4.1, h4.2.1⟩⟩
  · rintro ⟨j, hj, h3, h4⟩
    have := (EJL_add_iff hX hm n hn K (LH X m + LH (shiftBy (-(j : ℤ)) X) n)).2
      ⟨j, hj, LH X m, ⟨h3.1, h3.2, rfl⟩, ⟨h4.1, h4.2, by ring⟩⟩
    exact ⟨this.1, this.2.1⟩

/-- **J-only block split, with an extra event on either block.** -/
theorem mu_EJ_split (p : unitInterval) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (K : ℕ)
    (G : ℕ → Set Seq) (hG : ∀ j : ℕ, DepOn (Finset.Icc (-(j : ℤ)) (-1)) (G j)) (H : Set Seq)
    (hH : ∀ X, ∀ j : ℕ, 1 ≤ j → j < K → X ∈ H → X ∈ G j ∨ shiftBy (-(j : ℤ)) X ∈ G (K - j)) :
    mu p (EJ (m + n) K ∩ H) ≤ ∑ j ∈ Finset.Ico 1 K,
      (mu p (EJ m j ∩ G j) * mu p (EJ n (K - j)) +
        mu p (EJ m j) * mu p (EJ n (K - j) ∩ G (K - j))) := by
  have hae : EJ (m + n) K ∩ H ≤ᵐ[mu p] ⋃ j ∈ Finset.Ico 1 K,
      ((EJ m j ∩ G j) ∩ shiftBy (-(j : ℤ)) ⁻¹' EJ n (K - j) ∪
       EJ m j ∩ shiftBy (-(j : ℤ)) ⁻¹' (EJ n (K - j) ∩ G (K - j))) := by
    filter_upwards [ae_noflex p] with X hX
    intro hXm
    obtain ⟨hE, hXH⟩ := hXm
    obtain ⟨j, hj, h1, h2⟩ := (EJ_add_iff hX hm hn K).1 hE
    show X ∈ ⋃ j ∈ Finset.Ico 1 K, _
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
    refine ⟨j, hj, ?_⟩
    rw [Finset.mem_Ico] at hj
    rcases hH X j hj.1 hj.2 hXH with h | h
    · exact Or.inl ⟨⟨h1, h⟩, h2⟩
    · exact Or.inr ⟨h1, h2, h⟩
  refine (measure_mono_ae hae).trans ?_
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (measure_union_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · rw [indep_inter p (disjoint_blocks j (K - j)) (depOn_inter' (depOn_EJ m j) (hG j))
      (depOn_shift_pre j (K - j) (depOn_EJ n (K - j))),
      mu_shift_pre p j (depOn_EJ n (K - j))]
  · rw [indep_inter p (disjoint_blocks j (K - j)) (depOn_EJ m j)
      (depOn_shift_pre j (K - j) (depOn_inter' (depOn_EJ n (K - j)) (hG (K - j)))),
      mu_shift_pre p j (depOn_inter' (depOn_EJ n (K - j)) (hG (K - j)))]

lemma sum_EJ_le (p : unitInterval) (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f s)
    (G : Set Seq) (hG : MeasurableSet G) : ∑ j ∈ s, mu p (EJ n (f j) ∩ G) ≤ mu p G := by
  have hd : Set.PairwiseDisjoint (↑s : Set ℕ) (fun j => EJ n (f j) ∩ G) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun X hXa hXb => hab (hf ha hb ?_)
    have h1 : JH X n = f a := hXa.1.2
    have h2 : JH X n = f b := hXb.1.2
    exact h1.symm.trans h2
  rw [← measure_biUnion_finset hd fun j _ => (depOn_EJ n _).measurableSet.inter hG]
  exact measure_mono (Set.iUnion₂_subset fun j _ => Set.inter_subset_right)

lemma Hsup_half_bound (p : unitInterval) : ∃ C1 c : ℝ, 0 < C1 ∧ 0 < c ∧ ∀ K : ℕ, 1 ≤ K →
    ∀ R : ℝ, 0 < R → mu p (Hsup K (R / 2)) ≤ ENNReal.ofReal (C1 * exp (-c * R / √(K : ℝ))) := by
  obtain ⟨C1, C2, hC1, hC2, hwl⟩ := wordlength_back p
  refine ⟨C1, C2 / 8, hC1, by positivity, fun K hK R hR => ?_⟩
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hK)
  refine (measure_mono ?_).trans ((hwl (R / (8 * √(K : ℝ))) (by positivity) K hK).trans ?_)
  · rintro X ⟨i, hi, hRi⟩
    refine ⟨i, hi, ?_⟩
    have : 2 * (R / (8 * √(K : ℝ))) * √(K : ℝ) = R / 4 := by field_simp; ring
    rw [this]; linarith
  · apply ENNReal.ofReal_le_ofReal; apply le_of_eq; congr 2; field_simp

lemma inv_sq_scale {K : ℝ} (hK : 0 ≤ K) {a b : ℕ} {c : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (hb : 0 < b) (h : (b : ℝ) ≤ c * a) : K / (a : ℝ) ^ 2 ≤ c ^ 2 * K / (b : ℝ) ^ 2 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_div_iff₀ (pow_pos ha' 2) (pow_pos hb' 2)]
  have h2 : (b : ℝ) ^ 2 ≤ (c * a) ^ 2 := pow_le_pow_left₀ hb'.le h 2
  have := mul_le_mul_of_nonneg_left h2 hK
  nlinarith

/-! ### Small `m`: the independence bound -/

lemma NH_le_self (X : Seq) (j : ℕ) : NH X j ≤ j := by
  induction j with
  | zero => rw [NH_zero]
  | succ j ih => rw [NH_succ]; split_ifs <;> omega

lemma NH_of_JH {X : Seq} {m n : ℕ} (hn : 1 ≤ n) (h : JH X m = n) : NH X n = m := by
  rcases (JH_eq_iff X m n).1 h with ⟨h0, -⟩ | ⟨-, h1, -⟩
  · omega
  · exact h1

lemma window_length_le (X : Seq) (j : ℕ) : (window X (-(j : ℤ)) (-1)).length ≤ j := by
  unfold window
  refine (Sheffield.Proved.Frac.reduce_length_le _).trans (le_of_eq ?_)
  rw [Sheffield.Proved.segment_length]; omega

/-- `E_n = {n = J_m^H for some m ≥ 1}`. -/
def ET (n : ℕ) : Set Seq := {X | ∃ m, 1 ≤ m ∧ JH X m = n}

lemma depOn_ET {n : ℕ} (hn : 1 ≤ n) : DepOn (Finset.Icc (-(n : ℤ)) (-1)) (ET n) := by
  intro X X' h
  constructor
  · rintro ⟨m, hm, hJ⟩
    exact ⟨m, hm, (((depOn_EJ m n) X X' h).1 ⟨by omega, hJ⟩).2⟩
  · rintro ⟨m, hm, hJ⟩
    exact ⟨m, hm, (((depOn_EJ m n) X X' h).2 ⟨by omega, hJ⟩).2⟩

lemma orders_prefix_gen (X : Seq) {a c : ℤ} (hac : a ≤ c + 1) (k : ℕ) :
    (window X a c).orders <+: (window X a (c + k)).orders := by
  induction k with
  | zero => simp only [Nat.cast_zero, add_zero]; exact List.prefix_rfl
  | succ k ih =>
    refine ih.trans ?_
    have := orders_prefix_succ X (a := a) (b := c + k) (by omega)
    rwa [show c + (k : ℤ) + 1 = c + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- `E_{a+b}` forces `E_a` on the left block `[-(a+b), -b-1]`: the orders of a left factor
survive in the reduced word. -/
lemma ET_subset_shift {a b : ℕ} (ha : 1 ≤ a) : ET (a + b) ⊆ shiftBy (-(b : ℤ)) ⁻¹' ET a := by
  intro X hX
  have hn : 1 ≤ a + b := by omega
  obtain ⟨h1, hO, hF⟩ := (JT_iff X hn).1 hX
  show shiftBy (-(b : ℤ)) X ∈ ET a
  refine (JT_iff _ ha).2 ?_
  rw [window_shiftBy]
  have e1 : -(a : ℤ) + 1 + -(b : ℤ) = -((a + b : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e1]
  have hp0 := orders_prefix_gen X (a := -((a + b : ℕ) : ℤ) + 1) (c := -1 + -(b : ℤ))
    (by push_cast; omega) b
  rw [show -1 + -(b : ℤ) + (b : ℤ) = -1 by ring] at hp0
  have hp := hp0.sublist
  refine ⟨?_, ?_, ?_⟩
  · simp only [shiftBy]
    rw [show -(a : ℤ) + -(b : ℤ) = -((a + b : ℕ) : ℤ) by push_cast; ring]; exact h1
  · exact Nat.eq_zero_of_le_zero (le_trans (hp.count_le _) (le_of_eq hO))
  · exact Nat.eq_zero_of_le_zero (le_trans (hp.count_le _) (le_of_eq hF))

lemma depOn_NH_le (b M : ℕ) : DepOn (Finset.Icc (-(b : ℤ)) (-1)) {X | NH X b ≤ M} := by
  intro X X' h
  show NH X b ≤ M ↔ NH X' b ≤ M
  rw [NH_congr h le_rfl]

lemma mu_JH_zero (p : unitInterval) (hLC : Imported.LevelCross) (C : Coupling p) {m : ℕ}
    (hm : 1 ≤ m) : mu p {X | JH X m = 0} = 0 := by
  have e : {X : Seq | JH X m = 0} = {X | (JH X m, LH X m) ∈ {z : ℕ × ℤ | z.1 = 0}} := rfl
  rw [e, mu_JHLH_iid p hm hLC C]
  have hν := tsum_nuJL_one p hLC C
  refine measure_mono_null (fun ω (hω : (Ssum m ω).1 = 0) => ?_)
    ((iidP_coord hν 0 {z | z.1 = 0}).trans (nuJL_zero p hLC C))
  show (ω 0).1 = 0
  rw [Ssum_fst] at hω
  have := Finset.single_le_sum (f := fun i => (ω i).1) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : 0 < m))
  omega

/-- **Small `m`.** `P(E_{a+b}, N_H(X(-(a+b),-1)) ≤ M) ≤ P(E_a) · P(J_{M+1}^H ≥ b + 1)`. -/
lemma small_m (p : unitInterval) (hLC : Imported.LevelCross) (C : Coupling p) {a b M : ℕ}
    (ha : 1 ≤ a) :
    mu p (ET (a + b) ∩ {X | NH X (a + b) ≤ M}) ≤
      mu p (ET a) * mu p {X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} := by
  have hsub : ET (a + b) ∩ {X | NH X (a + b) ≤ M} ⊆
      {X | NH X b ≤ M} ∩ shiftBy (-(b : ℤ)) ⁻¹' ET a := fun X ⟨h1, h2⟩ =>
    ⟨le_trans (NH_mono X (by omega)) h2, ET_subset_shift ha h1⟩
  refine (measure_mono hsub).trans ?_
  rw [indep_inter p (disjoint_blocks b a) (depOn_NH_le b M) (depOn_shift_pre b a (depOn_ET ha)),
    mu_shift_pre p b (depOn_ET ha), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by simp)
  have hae : {X | NH X b ≤ M} ⊆
      {X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} ∪ {X | JH X (M + 1) = 0} := by
    intro X hX
    by_cases h0 : JH X (M + 1) = 0
    · exact Or.inr h0
    left
    show ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)
    by_contra hlt
    push_neg at hlt
    have hk : JH X (M + 1) < b + 1 := by exact_mod_cast hlt
    have hN := NH_of_JH (X := X) (m := M + 1) (by omega) rfl
    have := NH_mono X (show JH X (M + 1) ≤ b by omega)
    have hX' : NH X b ≤ M := hX
    omega
  calc mu p {X | NH X b ≤ M}
      ≤ mu p ({X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} ∪ {X | JH X (M + 1) = 0}) :=
        measure_mono hae
    _ ≤ mu p {X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} + mu p {X | JH X (M + 1) = 0} :=
        measure_union_le _ _
    _ = mu p {X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} := by
        rw [mu_JH_zero p hLC C (by omega : 1 ≤ M + 1), add_zero]

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hSC hLC hHJ hNA hDoney hp0 hp1

lemma JH_marg_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ,
    mu p (EJ n a) ≤ ENNReal.ofReal (K / (n : ℝ) ^ 2) := by
  obtain ⟨K, hK⟩ := JH_marg hSC hLC hHJ hNA hDoney hp0 hp1
  refine ⟨max K 0, le_max_right _ _, fun n hn a => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hn) 2
  refine (measure_mono (show EJ n a ⊆ {X | JH X n = a} from fun X hX => hX.2)).trans ?_
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (div_nonneg (le_max_right _ _) hn0.le)).2 ?_
  exact (hK n hn a).trans (div_le_div_of_nonneg_right (le_max_left _ _) hn0.le)

/-- **J-only sup bound.** `P(J_m^H = k, sup_{i ≤ k} |X(-i,-1)| ≥ R) ≤ K' e^{-cR/√k} m^{-2}`. -/
theorem JH_sup_only : ∃ K' c : ℝ, 0 ≤ K' ∧ 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 1 ≤ k →
    ∀ R : ℝ, 0 < R →
      (mu p (EJ m k ∩ Hsup k R)).toReal ≤ K' * exp (-c * R / √(k : ℝ)) / (m : ℝ) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := JH_marg_le hSC hLC hHJ hNA hDoney hp0 hp1
  obtain ⟨C1, c, hC1, hc, hG⟩ := Hsup_half_bound p
  refine ⟨C1 + 13 * K * C1, c, by positivity, hc, fun m hm k hk R hR => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hE0 := exp_pos (-c * R / √(k : ℝ))
  set e := C1 * exp (-c * R / √(k : ℝ)) with he
  have he0 : 0 ≤ e := by positivity
  have hGk := hG k hk R hR
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by omega
    subst hm1
    have h1 : (mu p (EJ 1 k ∩ Hsup k R)).toReal ≤ e :=
      ENNReal.toReal_le_of_le_ofReal he0
        ((measure_mono (Set.inter_subset_right.trans Hsup_half)).trans hGk)
    simp only [Nat.cast_one, one_pow, div_one]
    have : e ≤ (C1 + 13 * K * C1) * exp (-c * R / √(k : ℝ)) := by
      simp only [he]; nlinarith [mul_nonneg (mul_nonneg hK0 hC1.le) hE0.le]
    linarith
  set m' := m / 2 with hm'
  set n := m - m / 2 with hn
  have hm'1 : 1 ≤ m' := by omega
  have hn1 : 1 ≤ n := by omega
  have hsplit := mu_EJ_split p hm'1 hn1 k (fun j => Hsup j (R / 2)) (fun j => depOn_Hsup j _)
    (Hsup k R) (fun X j hj hjk hH => Hsup_split hj hjk hH)
  rw [show m' + n = m by omega] at hsplit
  set Γs := Hsup k (R / 2)
  have hΓm : MeasurableSet Γs := (depOn_Hsup k _).measurableSet
  have hS : mu p (EJ m k ∩ Hsup k R) ≤ mu p Γs * ENNReal.ofReal (K / (n : ℝ) ^ 2) +
      ENNReal.ofReal (K / (m' : ℝ) ^ 2) * mu p Γs := by
    refine hsplit.trans ?_
    calc ∑ j ∈ Finset.Ico 1 k, (mu p (EJ m' j ∩ Hsup j (R / 2)) * mu p (EJ n (k - j)) +
            mu p (EJ m' j) * mu p (EJ n (k - j) ∩ Hsup (k - j) (R / 2)))
        ≤ ∑ j ∈ Finset.Ico 1 k, (mu p (EJ m' j ∩ Γs) * ENNReal.ofReal (K / (n : ℝ) ^ 2) +
            ENNReal.ofReal (K / (m' : ℝ) ^ 2) * mu p (EJ n (k - j) ∩ Γs)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          gcongr
          · exact Hsup_mono hj.2.le _
          · exact hK n hn1 _
          · exact hK m' hm'1 j
          · exact Hsup_mono (by omega) _
      _ = (∑ j ∈ Finset.Ico 1 k, mu p (EJ m' j ∩ Γs)) * ENNReal.ofReal (K / (n : ℝ) ^ 2) +
            ENNReal.ofReal (K / (m' : ℝ) ^ 2) * ∑ j ∈ Finset.Ico 1 k, mu p (EJ n (k - j) ∩ Γs) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ ≤ mu p Γs * ENNReal.ofReal (K / (n : ℝ) ^ 2) +
            ENNReal.ofReal (K / (m' : ℝ) ^ 2) * mu p Γs := by
          gcongr
          · exact sum_EJ_le p m' _ (fun j => j) (fun a _ b _ h => h) Γs hΓm
          · exact sum_EJ_le p n _ (fun j => k - j)
              (fun a ha b hb h => by
                simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb; simp only at h; omega) Γs hΓm
  have hbn0 : 0 ≤ K / (n : ℝ) ^ 2 := div_nonneg hK0 (sq_nonneg _)
  have hbm0 : 0 ≤ K / (m' : ℝ) ^ 2 := div_nonneg hK0 (sq_nonneg _)
  have hS' : (mu p (EJ m k ∩ Hsup k R)).toReal ≤ e * (K / (n : ℝ) ^ 2) + (K / (m' : ℝ) ^ 2) * e := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hS.trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul he0,
      ENNReal.ofReal_mul hbm0]
    gcongr
  have hbn : K / (n : ℝ) ^ 2 ≤ 2 ^ 2 * K / (m : ℝ) ^ 2 :=
    inv_sq_scale hK0 (by norm_num) (by omega) (by omega) (by
      have : m ≤ 2 * n := by omega
      exact_mod_cast this)
  have hbm : K / (m' : ℝ) ^ 2 ≤ 3 ^ 2 * K / (m : ℝ) ^ 2 :=
    inv_sq_scale hK0 (by norm_num) (by omega) (by omega) (by
      have : m ≤ 3 * m' := by omega
      exact_mod_cast this)
  calc (mu p (EJ m k ∩ Hsup k R)).toReal ≤ e * (K / (n : ℝ) ^ 2) + (K / (m' : ℝ) ^ 2) * e := hS'
    _ ≤ e * (2 ^ 2 * K / (m : ℝ) ^ 2) + (3 ^ 2 * K / (m : ℝ) ^ 2) * e := by gcongr
    _ = 13 * K * C1 * exp (-c * R / √(k : ℝ)) / (m : ℝ) ^ 2 := by simp only [he]; ring
    _ ≤ (C1 + 13 * K * C1) * exp (-c * R / √(k : ℝ)) / (m : ℝ) ^ 2 := by
        gcongr; linarith


lemma ET_bounds (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2) :
    ∃ CE β : ℝ, 0 ≤ CE ∧ 0 < β ∧ ∃ N1 : ℕ,
      (∀ n : ℕ, 1 ≤ n → (mu p (ET n)).toReal ≤ CE / √(n : ℝ)) ∧
      ∀ n : ℕ, N1 ≤ n → β / √(n : ℝ) ≤ (mu p (ET n)).toReal := by
  obtain ⟨hpos, ht⟩ := JH_time hSC hLC hHJ hNA Shi Shi2 hp0 hp1
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds (half_lt_self hpos)))
  refine ⟨max B 0, (1 - (p : ℝ)) / 4 * (2 * Ktau p) / 2, le_max_right _ _, by positivity, N1,
    fun n hn => ?_, fun n hn => ?_⟩
  · have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h : (n : ℝ) ^ (1 / 2 : ℝ) * (mu p (ET n)).toReal ≤ B := hB ⟨n, rfl⟩
    rw [← Real.sqrt_eq_rpow] at h
    rw [le_div_iff₀ hs]
    nlinarith [le_max_left B 0]
  · have h : (1 - (p : ℝ)) / 4 * (2 * Ktau p) / 2 <
        (n : ℝ) ^ (1 / 2 : ℝ) * (mu p (ET n)).toReal := hN1 n hn
    rw [← Real.sqrt_eq_rpow] at h
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h0 | hs
    · rw [← h0, div_zero]; exact ENNReal.toReal_nonneg
    · rw [div_le_iff₀ hs]; linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma `prop-J^H-time-reg`.** For `q ∈ (0,1)` there is `A > 0` such that for all `n ≥ 1`,
`P(sup_{j ≤ n} |X(-j,-1)| ≤ A √n, E_n) ≥ (1 - q) P(E_n)`, `E_n = ET n`. -/
theorem JH_time_reg (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      (1 - q) * (mu p (ET n)).toReal ≤
        (mu p (ET n ∩ {X | ∀ j ∈ Finset.Icc 1 n,
          ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)})).toReal := by
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  obtain ⟨CE, β, hCE, hβ, N1, hEup, hElow⟩ := ET_bounds hSC hLC hHJ hNA hDoney hp0 hp1 Shi Shi2
  obtain ⟨CJ, hCJ⟩ := JH_sup_big hSC hLC hHJ hNA hp0 hp1
  obtain ⟨K', c, hK', hc, hsup⟩ := JH_sup_only hSC hLC hHJ hNA hDoney hp0 hp1
  have hCJ' : 0 ≤ max CJ 0 := le_max_right _ _
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 2 * CE * max CJ 0 := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = q * β / (4 * (D + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = q * β * ε / (8 * (K' + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  obtain ⟨N2, hN2def⟩ : ∃ N2 : ℕ, N2 = ⌈(4 * (D + 1) / (q * β)) ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max (max N1 N2) 2 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max (max (-Real.log t / c) 1) (N : ℝ) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hAdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hAA0 : -Real.log t / c ≤ A := by
    rw [hAdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hAN : (N : ℝ) ≤ A := by rw [hAdef]; exact le_max_right _ _
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA0, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsne : √(n : ℝ) ≠ 0 := hs.ne'
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hPE0 : 0 ≤ (mu p (ET n)).toReal := ENNReal.toReal_nonneg
  rcases Nat.lt_or_ge n N with hnN | hnN
  · -- small `n`: the sup bound holds trivially
    have hnA : (n : ℝ) ≤ A * √(n : ℝ) := by
      have h1 : (n : ℝ) < A := lt_of_lt_of_le (by exact_mod_cast hnN) hAN
      have h2 : (n : ℝ) ≤ A ^ 2 := by nlinarith
      have hsA : √(n : ℝ) ≤ A := by
        rw [← Real.sqrt_sq hA0.le]; exact Real.sqrt_le_sqrt h2
      calc (n : ℝ) = √(n : ℝ) * √(n : ℝ) := hss.symm
        _ ≤ A * √(n : ℝ) := mul_le_mul_of_nonneg_right hsA hs.le
    have hG : ET n ∩ {X | ∀ j ∈ Finset.Icc 1 n,
        ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)} = ET n := by
      refine Set.inter_eq_left.2 fun X _ j hj => ?_
      rw [Finset.mem_Icc] at hj
      have h1 : ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ n := by
        exact_mod_cast (window_length_le X j).trans hj.2
      linarith
    rw [hG]; nlinarith [mul_nonneg hq0.le hPE0]
  -- large `n`
  have hnN1 : N1 ≤ n := le_trans (by rw [hNdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have hnN2 : N2 ≤ n := le_trans (by rw [hNdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)) hnN
  have hn2 : 2 ≤ n := le_trans (by rw [hNdef]; exact le_max_right _ _) hnN
  set s := √(n : ℝ) with hsdef
  set R := A * s with hRdef
  have hRpos : 0 < R := mul_pos hA0 hs
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌊ε * s⌋₊ := ⟨_, rfl⟩
  have hεs : 0 ≤ ε * s := by positivity
  have hM1 : (M : ℝ) ≤ ε * s := by rw [hMdef]; exact Nat.floor_le hεs
  have hM2 : ε * s < (M : ℝ) + 1 := by rw [hMdef]; exact Nat.lt_floor_add_one _
  set b := n / 2 with hbdef
  set a := n - n / 2 with hadef
  have ha1 : 1 ≤ a := by omega
  have hab : a + b = n := by omega
  -- covering of the bad event
  have hcov : ET n ∩ Hsup n R ⊆ (ET n ∩ {X | NH X n ≤ M}) ∪
      ⋃ m ∈ Finset.Ioo M (n + 1), EJ m n ∩ Hsup n R := by
    rintro X ⟨⟨m, hm, hJ⟩, hH⟩
    have hNm := NH_of_JH hn hJ
    by_cases hmM : m ≤ M
    · exact Or.inl ⟨⟨m, hm, hJ⟩, show NH X n ≤ M by omega⟩
    · right
      have := NH_le_self X n
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ioo]
      exact ⟨m, ⟨by omega, by omega⟩, ⟨by omega, hJ⟩, hH⟩
  have hsmall := small_m p hLC Cc (M := M) (b := b) ha1
  rw [hab] at hsmall
  have hT : (mu p (ET n ∩ Hsup n R)).toReal ≤
      (mu p (ET a)).toReal * (mu p).real {X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} +
      ∑ m ∈ Finset.Ioo M (n + 1), (mu p (EJ m n ∩ Hsup n R)).toReal := by
    have h1 := (measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add hsmall (measure_biUnion_finset_le _ _)))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _), ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _), ENNReal.toReal_mul,
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at h2
    exact h2
  -- the small-`m` term
  have hEa := hEup a ha1
  have hJb : (mu p).real {X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} ≤
      max CJ 0 * ((M : ℝ) + 1) / √((b : ℝ) + 1) := by
    have h := hCJ (M + 1) (by omega) ((b : ℝ) + 1) (by positivity)
    push_cast at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.sqrt_nonneg _))
  have hprod : (n : ℝ) / 2 ≤ √(a : ℝ) * √((b : ℝ) + 1) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    have ha2 : (n : ℝ) ≤ 2 * a := by exact_mod_cast (show n ≤ 2 * a by omega)
    have hb2 : (n : ℝ) ≤ 2 * ((b : ℝ) + 1) := by
      have : n ≤ 2 * (b + 1) := by omega
      exact_mod_cast this
    have h3 : ((n : ℝ) / 2) ^ 2 ≤ (a : ℝ) * ((b : ℝ) + 1) := by nlinarith
    calc (n : ℝ) / 2 = √(((n : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √((a : ℝ) * ((b : ℝ) + 1)) := Real.sqrt_le_sqrt h3
  have ha0 : (0 : ℝ) < √(a : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ha1)
  have hb0 : (0 : ℝ) < √((b : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hS1 : (mu p (ET a)).toReal * (mu p).real {X | ((b : ℝ) + 1) ≤ (JH X (M + 1) : ℝ)} ≤
      (D * ε + D / s) / s := by
    calc _ ≤ (CE / √(a : ℝ)) * (max CJ 0 * ((M : ℝ) + 1) / √((b : ℝ) + 1)) :=
          mul_le_mul hEa hJb measureReal_nonneg (by positivity)
      _ = CE * max CJ 0 * ((M : ℝ) + 1) / (√(a : ℝ) * √((b : ℝ) + 1)) := by
          rw [div_mul_div_comm]; ring
      _ ≤ CE * max CJ 0 * ((M : ℝ) + 1) / ((n : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hprod
      _ = D * ((M : ℝ) + 1) / (s * s) := by
          rw [hss, hDdef, div_div_eq_mul_div]; ring
      _ ≤ D * (ε * s + 1) / (s * s) := by gcongr
      _ = (D * ε + D / s) / s := by field_simp
  -- the large-`m` term
  have hexp : exp (-c * A) ≤ t := by
    have h : -Real.log t ≤ A * c := (div_le_iff₀ hc).1 hAA0
    calc exp (-c * A) ≤ exp (Real.log t) := exp_le_exp.2 (by linarith)
      _ = t := exp_log ht0
  have hS2 : ∑ m ∈ Finset.Ioo M (n + 1), (mu p (EJ m n ∩ Hsup n R)).toReal ≤
      (2 * K' * t / ε) / s := by
    calc _ ≤ ∑ m ∈ Finset.Ioo M (n + 1), K' * exp (-c * R / √(n : ℝ)) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum fun m hm => hsup m (by simp only [Finset.mem_Ioo] at hm; omega) n hn R
            hRpos
      _ = K' * exp (-c * A) * ∑ m ∈ Finset.Ioo M (n + 1), ((m : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show -c * R / √(n : ℝ) = -c * A by rw [hRdef, ← hsdef]; field_simp, div_eq_mul_inv]
      _ ≤ K' * t * (2 / ((M : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hK') (sum_Ioo_inv_sq_le M (n + 1))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ K' * t * (2 / (ε * s)) := by
          gcongr
      _ = (2 * K' * t / ε) / s := by field_simp
  -- choice of constants
  have hsx : 4 * (D + 1) / (q * β) ≤ s := by
    have hx : (4 * (D + 1) / (q * β)) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by rw [← hN2def]; exact_mod_cast hnN2)
    rw [hsdef, ← Real.sqrt_sq (by positivity : 0 ≤ 4 * (D + 1) / (q * β))]
    exact Real.sqrt_le_sqrt hx
  have hDs : D / s ≤ q * β / 4 := by
    have h4 : 4 * (D + 1) ≤ s * (q * β) := by rwa [div_le_iff₀ (by positivity)] at hsx
    rw [div_le_iff₀ hs]; nlinarith
  have hDε : D * ε ≤ q * β / 4 := by
    rw [hεdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h := mul_pos hq0 hβ
    linarith [show q * β * (4 * (D + 1)) = D * (q * β) * 4 + 4 * (q * β) by ring]
  have hKt : 2 * K' * t / ε ≤ q * β / 4 := by
    rw [htdef, div_le_iff₀ hε0]
    rw [show 2 * K' * (q * β * ε / (8 * (K' + 1))) = (q * β * ε / 4) * (K' / (K' + 1)) by
      field_simp; ring]
    have : K' / (K' + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hqβε : 0 ≤ q * β * ε / 4 := by positivity
    nlinarith
  have hTq : (mu p (ET n ∩ Hsup n R)).toReal ≤ q * (mu p (ET n)).toReal := by
    have hlow := hElow n hnN1
    have hqβ := mul_pos hq0 hβ
    calc (mu p (ET n ∩ Hsup n R)).toReal ≤ (D * ε + D / s) / s + (2 * K' * t / ε) / s :=
          hT.trans (add_le_add hS1 hS2)
      _ = (D * ε + D / s + 2 * K' * t / ε) / s := by ring
      _ ≤ (q * β) / s := div_le_div_of_nonneg_right (by linarith) hs.le
      _ = q * (β / s) := by ring
      _ ≤ q * (mu p (ET n)).toReal := mul_le_mul_of_nonneg_left hlow hq0.le
  -- conclusion
  have hcov2 : ET n ⊆ (ET n ∩ {X | ∀ j ∈ Finset.Icc 1 n,
      ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)}) ∪ (ET n ∩ Hsup n R) := by
    intro X hX
    by_cases hXG : ∀ j ∈ Finset.Icc 1 n, ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)
    · exact Or.inl ⟨hX, hXG⟩
    · right
      push_neg at hXG
      obtain ⟨j, hj, hlt⟩ := hXG
      exact ⟨hX, j, hj, hlt.le⟩
  have hP0 := (measure_mono (μ := mu p) hcov2).trans (measure_union_le _ _)
  have hP := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top (mu p) _,
    measure_ne_top (mu p) _⟩) hP0
  rw [ENNReal.toReal_add (measure_ne_top (mu p) _) (measure_ne_top (mu p) _)] at hP
  linarith

end main

end FK2
end GMS
