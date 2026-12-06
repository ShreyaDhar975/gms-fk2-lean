import GMSFK2.BlockSplit

/-!
# `prop-J^H-long-exact`, sup part (`eqn-J^H-long-exact-sup`)

`P((J_m^H, L_m^H) = (k,l), sup_{j ≤ J_m^H} |X(-j,-1)| ≥ R) ≤ C exp(-a₁ m²/k - a₁ R/√k) m^{-3}`.

As in the paper: split at `J_{⌊m/2⌋}^H`. The sup event forces a sup `≥ R/2` on one of the two
blocks (subadditivity of reduced length). That block is bounded by `wordlength_back` (Sheffield's
Lemma 3.13), and the other block by the pointwise bound `JH_long_exact`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-- `{sup_{1 ≤ i ≤ k} |X(-i,-1)| ≥ R}`. -/
def Hsup (k : ℕ) (R : ℝ) : Set Seq :=
  {X | ∃ i ∈ Finset.Icc 1 k, R ≤ ((window X (-(i : ℤ)) (-1)).length : ℝ)}

lemma depOn_Hsup (k : ℕ) (R : ℝ) : DepOn (Finset.Icc (-(k : ℤ)) (-1)) (Hsup k R) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(k : ℤ)) (-1), X i = X' i) →
      X ∈ Hsup k R → X' ∈ Hsup k R := by
    rintro X X' h ⟨i, hi, hR⟩
    refine ⟨i, hi, ?_⟩
    rw [← window_congr_Icc fun t ht => h t (by
      simp only [Finset.mem_Icc] at hi ht ⊢; omega)]
    exact hR
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma Hsup_mono {a K : ℕ} (h : a ≤ K) (R : ℝ) : Hsup a R ⊆ Hsup K R := by
  rintro X ⟨i, hi, hR⟩
  exact ⟨i, by simp only [Finset.mem_Icc] at hi ⊢; omega, hR⟩

lemma Hsup_half {k : ℕ} {R : ℝ} : Hsup k R ⊆ Hsup k (R / 2) := by
  rintro X ⟨i, hi, hR⟩
  refine ⟨i, hi, ?_⟩
  have : (0 : ℝ) ≤ ((window X (-(i : ℤ)) (-1)).length : ℝ) := Nat.cast_nonneg _
  by_cases hR0 : 0 ≤ R <;> [linarith; linarith]

lemma window_split_le (X : Seq) {i j : ℕ} (hji : j < i) :
    (window X (-(i : ℤ)) (-1)).length ≤
      (window X (-(i : ℤ)) (-(j : ℤ) - 1)).length + (window X (-(j : ℤ)) (-1)).length := by
  have hseg := Sheffield.Proved.segment_append X (-(i : ℤ)) (-(j : ℤ) - 1) (-1) (by omega) (by omega)
  rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring] at hseg
  unfold window
  rw [hseg, Sheffield.Proved.Blk.reduce_append_eq]
  exact Sheffield.Proved.Frac.concat_length_le _ _

lemma Hsup_split {X : Seq} {K j : ℕ} (hj : 1 ≤ j) (hjK : j < K) {R : ℝ} (hX : X ∈ Hsup K R) :
    X ∈ Hsup j (R / 2) ∨ shiftBy (-(j : ℤ)) X ∈ Hsup (K - j) (R / 2) := by
  obtain ⟨i, hi, hR⟩ := hX
  simp only [Finset.mem_Icc] at hi
  have hnn : ∀ w : Reduced, (0 : ℝ) ≤ (w.length : ℝ) := fun w => Nat.cast_nonneg _
  rcases Nat.lt_or_ge j i with hij | hij
  · have hs := window_split_le X hij
    have hs' : ((window X (-(i : ℤ)) (-1)).length : ℝ) ≤
        ((window X (-(i : ℤ)) (-(j : ℤ) - 1)).length : ℝ) +
          ((window X (-(j : ℤ)) (-1)).length : ℝ) := by exact_mod_cast hs
    by_cases h1 : R / 2 ≤ ((window X (-(j : ℤ)) (-1)).length : ℝ)
    · exact Or.inl ⟨j, by simp only [Finset.mem_Icc]; omega, h1⟩
    · right
      refine ⟨i - j, by simp only [Finset.mem_Icc]; omega, ?_⟩
      rw [window_shiftBy, show -((i - j : ℕ) : ℤ) + -(j : ℤ) = -(i : ℤ) by omega,
        show (-1 : ℤ) + -(j : ℤ) = -(j : ℤ) - 1 by ring]
      linarith
  · left
    refine ⟨i, by simp only [Finset.mem_Icc]; omega, ?_⟩
    by_cases hR0 : 0 ≤ R
    · linarith
    · linarith [hnn (window X (-(i : ℤ)) (-1))]

/-- Sums of measures over the disjoint events `EJL n a b`. -/
lemma sum_EJL_le (p : unitInterval) (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (g : ℤ → ℤ)
    (hf : Set.InjOn f s) (hg : Function.Injective g) (G : Set Seq) (hG : MeasurableSet G) :
    ∑ j ∈ s, ∑' l' : ℤ, mu p (EJL n (f j) (g l') ∩ G) ≤ mu p G := by
  have hm : ∀ j l', MeasurableSet (EJL n (f j) (g l') ∩ G) := fun j l' =>
    (depOn_EJL n _ _).measurableSet.inter hG
  calc ∑ j ∈ s, ∑' l' : ℤ, mu p (EJL n (f j) (g l') ∩ G)
      = ∑ j ∈ s, mu p (⋃ l' : ℤ, EJL n (f j) (g l') ∩ G) := by
        refine Finset.sum_congr rfl fun j _ => (measure_iUnion (fun a b hab =>
          Set.disjoint_left.2 fun X ha hb => hab (hg (by
            rw [← ha.1.2.2, ← hb.1.2.2]))) fun l' => hm j l').symm
    _ = mu p (⋃ j ∈ s, ⋃ l' : ℤ, EJL n (f j) (g l') ∩ G) := by
        refine (measure_biUnion_finset (fun a ha b hb hab => ?_)
          fun j _ => MeasurableSet.iUnion fun l' => hm j l').symm
        refine Set.disjoint_left.2 fun X hXa hXb => hab (hf ha hb ?_)
        simp only [Set.mem_iUnion] at hXa hXb
        obtain ⟨l1, h1⟩ := hXa; obtain ⟨l2, h2⟩ := hXb
        rw [← h1.1.2.1, ← h2.1.2.1]
    _ ≤ mu p G := measure_mono (Set.iUnion₂_subset fun j _ =>
        Set.iUnion_subset fun l' => Set.inter_subset_right)


lemma block_bound {C0 a0 : ℝ} (hC0 : 0 ≤ C0) (ha0 : 0 < a0) {k : ℝ} (hk : 0 < k) {m n : ℕ}
    (hm : 1 ≤ m) (hn : (m : ℝ) / 3 ≤ n) :
    C0 * exp (-a0 * (n : ℝ) ^ 2 / k) / (n : ℝ) ^ 3 ≤
      27 * C0 * exp (-(a0 / 9) * (m : ℝ) ^ 2 / k) / (m : ℝ) ^ 3 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by linarith [show (0 : ℝ) < m / 3 by positivity]
  have h2 : ((m : ℝ) / 3) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  have h3 : ((m : ℝ) / 3) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hn 3
  have he : exp (-a0 * (n : ℝ) ^ 2 / k) ≤ exp (-(a0 / 9) * (m : ℝ) ^ 2 / k) := by
    apply exp_le_exp.2
    rw [div_le_div_iff_of_pos_right hk]
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hE0 := exp_pos (-a0 * (n : ℝ) ^ 2 / k)
  calc C0 * exp (-a0 * (n : ℝ) ^ 2 / k) * (m : ℝ) ^ 3
      ≤ C0 * exp (-(a0 / 9) * (m : ℝ) ^ 2 / k) * (27 * (n : ℝ) ^ 3) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left he hC0) (by nlinarith) (by positivity)
          (by positivity)
    _ = 27 * C0 * exp (-(a0 / 9) * (m : ℝ) ^ 2 / k) * (n : ℝ) ^ 3 := by ring

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hSC hLC hHJ hNA hDoney hp0 hp1

set_option maxHeartbeats 1000000 in
/-- **`(eqn-J^H-long-exact-sup)`.** -/
theorem JH_long_exact_sup : ∃ C a1 : ℝ, 0 < a1 ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 1 ≤ k →
    ∀ l : ℤ, ∀ R : ℝ, 0 < R →
      (mu p (EJL m k l ∩ Hsup k R)).toReal ≤
        C * exp (-a1 * (m : ℝ) ^ 2 / k - a1 * R / √(k : ℝ)) / (m : ℝ) ^ 3 := by
  obtain ⟨C0, a0, ha0, hLE⟩ := JH_long_exact hSC hLC hHJ hNA hDoney hp0 hp1
  obtain ⟨C1, C2, hC1, hC2, hwl⟩ := wordlength_back p
  have hC0 : 0 ≤ C0 := by
    have h := (hLE 1 le_rfl 1 le_rfl 0).1
    have : 0 ≤ (mu p).real {X | JH X 1 = 1 ∧ LH X 1 = 0} := measureReal_nonneg
    simp only [Nat.cast_one, one_pow, div_one] at h; linarith
  have hq : ∀ n : ℕ, 1 ≤ n → ∀ K : ℕ, 1 ≤ K → ∀ a : ℕ, a ≤ K → ∀ b : ℤ,
      qJL p n a b ≤ ENNReal.ofReal (C0 * exp (-a0 * (n : ℝ) ^ 2 / K) / (n : ℝ) ^ 3) := by
    intro n hn K hK a haK b
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; rw [qJL_zero]; exact bot_le
    have h4 := (hLE n hn a ha b).2.2.2
    have hsub : EJL n a b ⊆ {X | JH X n = a ∧ LH X n = b} := fun X hX => ⟨hX.2.1, hX.2.2⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have ha0' : (0 : ℝ) < a := by exact_mod_cast ha
    have hexp : exp (-a0 * (n : ℝ) ^ 2 / a) ≤ exp (-a0 * (n : ℝ) ^ 2 / K) := by
      apply exp_le_exp.2
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) ha0' (by exact_mod_cast haK)
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_
    calc (qJL p n a b).toReal ≤ (mu p).real {X | JH X n = a ∧ LH X n = b} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ C0 * exp (-a0 * (n : ℝ) ^ 2 / a) / (n : ℝ) ^ 3 := h4
      _ ≤ C0 * exp (-a0 * (n : ℝ) ^ 2 / K) / (n : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC0) (by positivity)
  have hG : ∀ K : ℕ, 1 ≤ K → ∀ R : ℝ, 0 < R →
      mu p (Hsup K (R / 2)) ≤ ENNReal.ofReal (C1 * exp (-(C2 / 8) * R / √(K : ℝ))) := by
    intro K hK R hR
    have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hK)
    refine (measure_mono ?_).trans ((hwl (R / (8 * √(K : ℝ))) (by positivity) K hK).trans ?_)
    · rintro X ⟨i, hi, hRi⟩
      refine ⟨i, hi, ?_⟩
      have : 2 * (R / (8 * √(K : ℝ))) * √(K : ℝ) = R / 4 := by field_simp; ring
      rw [this]; linarith
    · apply ENNReal.ofReal_le_ofReal; apply le_of_eq; congr 2; field_simp
  set a1 := min (a0 / 9) (C2 / 8) with ha1
  have ha1p : 0 < a1 := lt_min (by positivity) (by positivity)
  have ha1a : a1 ≤ a0 / 9 := min_le_left _ _
  have ha1c : a1 ≤ C2 / 8 := min_le_right _ _
  clear_value a1
  refine ⟨54 * C0 * C1 + C1 * exp a1, a1, ha1p, fun m hm k hk l R hR => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hRk := hG k hk R hR
  set c := C1 * exp (-(C2 / 8) * R / √(k : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hRa : -(C2 / 8) * R / √(k : ℝ) ≤ -a1 * R / √(k : ℝ) := by
    rw [div_le_div_iff_of_pos_right hsk]
    have : a1 ≤ C2 / 8 := ha1c
    nlinarith
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : m = 1 := by omega
    subst hm1
    have h1 : (mu p (EJL 1 k l ∩ Hsup k R)).toReal ≤ c := by
      refine ENNReal.toReal_le_of_le_ofReal hc0 ?_
      exact (measure_mono (Set.inter_subset_right.trans Hsup_half)).trans hRk
    simp only [Nat.cast_one, one_pow, div_one]
    have hk1 : a1 / k ≤ a1 := div_le_self ha1p.le (by exact_mod_cast hk)
    have hexp : exp (-(C2 / 8) * R / √(k : ℝ)) ≤ exp a1 * exp (-a1 * 1 / k - a1 * R / √(k : ℝ)) := by
      rw [← exp_add]; apply exp_le_exp.2
      have e : -a1 * 1 / k - a1 * R / √(k : ℝ) = -(a1 / k) + -a1 * R / √(k : ℝ) := by ring
      rw [e, ← add_assoc]
      exact le_add_of_nonneg_of_le (sub_nonneg.2 hk1) hRa
    calc (mu p (EJL 1 k l ∩ Hsup k R)).toReal ≤ c := h1
      _ ≤ C1 * (exp a1 * exp (-a1 * 1 / k - a1 * R / √(k : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp hC1.le
      _ ≤ (54 * C0 * C1 + C1 * exp a1) * exp (-a1 * 1 / k - a1 * R / √(k : ℝ)) := by
          have := exp_pos (-a1 * 1 / k - a1 * R / √(k : ℝ))
          nlinarith [mul_nonneg (mul_nonneg hC0 hC1.le) this.le]
  -- `m ≥ 2`
  set m' := m / 2 with hm'
  set n := m - m / 2 with hn
  have hm'1 : 1 ≤ m' := by omega
  have hn1 : 1 ≤ n := by omega
  have hsplit := mu_EJL_split p hm'1 hn1 k l (fun j => Hsup j (R / 2)) (fun a => Hsup a (R / 2))
    (fun j => depOn_Hsup j _) (fun a => depOn_Hsup a _) (Hsup k R)
    (fun X _ j l' hjk h1 _ hH => Hsup_split (h1.2.1 ▸ h1.1) hjk hH)
  rw [show m' + n = m by omega] at hsplit
  set Γs := Hsup k (R / 2)
  have hΓm : MeasurableSet Γs := (depOn_Hsup k _).measurableSet
  set Bn := ENNReal.ofReal (C0 * exp (-a0 * (n : ℝ) ^ 2 / k) / (n : ℝ) ^ 3)
  set Bm := ENNReal.ofReal (C0 * exp (-a0 * (m' : ℝ) ^ 2 / k) / (m' : ℝ) ^ 3)
  have hS : mu p (EJL m k l ∩ Hsup k R) ≤ mu p Γs * Bn + Bm * mu p Γs := by
    refine hsplit.trans ?_
    calc ∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ,
          (mu p (EJL m' j l' ∩ Hsup j (R / 2)) * qJL p n (k - j) (l - l') +
            qJL p m' j l' * mu p (EJL n (k - j) (l - l') ∩ Hsup (k - j) (R / 2)))
        ≤ ∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ,
          (mu p (EJL m' j l' ∩ Γs) * Bn + Bm * mu p (EJL n (k - j) (l - l') ∩ Γs)) := by
          refine Finset.sum_le_sum fun j hj => ENNReal.tsum_le_tsum fun l' => ?_
          rw [Finset.mem_Ico] at hj
          gcongr
          · exact Hsup_mono hj.2.le _
          · exact hq n hn1 k hk (k - j) (by omega) _
          · exact hq m' hm'1 k hk j hj.2.le l'
          · exact Hsup_mono (by omega) _
      _ = (∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ, mu p (EJL m' j l' ∩ Γs)) * Bn +
            Bm * ∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ, mu p (EJL n (k - j) (l - l') ∩ Γs) := by
          simp_rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ ≤ mu p Γs * Bn + Bm * mu p Γs := by
          gcongr
          · exact sum_EJL_le p m' _ (fun j => j) (fun l' => l') (fun a _ b _ h => h)
              (fun a b h => h) Γs hΓm
          · exact sum_EJL_le p n _ (fun j => k - j) (fun l' => l - l')
              (fun a ha b hb h => by
                simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb; simp only at h; omega)
              (fun a b h => by simpa using h) Γs hΓm
  have hbn := block_bound hC0 ha0 hk0 hm (show (m : ℝ) / 3 ≤ n by
    have : m ≤ 3 * n := by omega
    have : (m : ℝ) ≤ 3 * n := by exact_mod_cast this
    linarith)
  have hbm := block_bound hC0 ha0 hk0 hm (show (m : ℝ) / 3 ≤ m' by
    have : m ≤ 3 * m' := by omega
    have : (m : ℝ) ≤ 3 * m' := by exact_mod_cast this
    linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm'0 : (0 : ℝ) < m' := by exact_mod_cast hm'1
  set bn := C0 * exp (-a0 * (n : ℝ) ^ 2 / k) / (n : ℝ) ^ 3
  set bm := C0 * exp (-a0 * (m' : ℝ) ^ 2 / k) / (m' : ℝ) ^ 3
  have hbn0 : 0 ≤ bn := by positivity
  have hbm0 : 0 ≤ bm := by positivity
  have hS' : (mu p (EJL m k l ∩ Hsup k R)).toReal ≤ c * bn + bm * c := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hS.trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc0,
      ENNReal.ofReal_mul hbm0]
    gcongr
  set E := exp (-(a0 / 9) * (m : ℝ) ^ 2 / k)
  have hEa : E * exp (-(C2 / 8) * R / √(k : ℝ)) ≤ exp (-a1 * (m : ℝ) ^ 2 / k - a1 * R / √(k : ℝ)) := by
    rw [← exp_add]; apply exp_le_exp.2
    have h1 : -(a0 / 9) * (m : ℝ) ^ 2 / k ≤ -a1 * (m : ℝ) ^ 2 / k := by
      rw [div_le_div_iff_of_pos_right hk0]
      have : a1 ≤ a0 / 9 := ha1a
      nlinarith [sq_nonneg (m : ℝ)]
    have e : -a1 * (m : ℝ) ^ 2 / k - a1 * R / √(k : ℝ) =
        -a1 * (m : ℝ) ^ 2 / k + -a1 * R / √(k : ℝ) := by ring
    rw [e]; exact add_le_add h1 hRa
  have hE0 : 0 < exp (-a1 * (m : ℝ) ^ 2 / k - a1 * R / √(k : ℝ)) := exp_pos _
  calc (mu p (EJL m k l ∩ Hsup k R)).toReal ≤ c * bn + bm * c := hS'
    _ ≤ c * (27 * C0 * E / (m : ℝ) ^ 3) + (27 * C0 * E / (m : ℝ) ^ 3) * c := by
        gcongr
    _ = 54 * C0 * C1 * (E * exp (-(C2 / 8) * R / √(k : ℝ))) / (m : ℝ) ^ 3 := by
        simp only [hc]; ring
    _ ≤ 54 * C0 * C1 * exp (-a1 * (m : ℝ) ^ 2 / k - a1 * R / √(k : ℝ)) / (m : ℝ) ^ 3 := by
        gcongr
    _ ≤ (54 * C0 * C1 + C1 * exp a1) * exp (-a1 * (m : ℝ) ^ 2 / k - a1 * R / √(k : ℝ)) /
          (m : ℝ) ^ 3 := by
        gcongr
        nlinarith [exp_pos a1]

end main

end FK2
end GMS
