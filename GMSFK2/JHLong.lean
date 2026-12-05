import GMSFK2.IIDSplit
import GMSFK2.LHSup
import GMSFK2.JHLocal

/-!
# `prop-J^H-long-exact`, pointwise part (`eqn-J^H-long-exact`)

`P((J_m^H, L_m^H) = (k,l)) ≼ m^{-3} ∧ k^{-1/2} m^{-2} ∧ |l|^{-1} m^{-2} ∧ e^{-a₀ m²/k} m^{-3}`.

As in the paper: split the `m` iid increments into blocks of sizes `⌊m/2⌋` and `m - ⌊m/2⌋`. Bound
the local probability of one block by `eqn-J^H-upper-basic` (`conv_upper`, from `JH_local`), and the
tail probability of the other by `prop-J^H-sup`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Finset Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

section generic

lemma Ssum_split (m : ℕ) (ω : ℕ → ℕ × ℤ) :
    Ssum m ω = Fsum (Finset.range (m / 2)) ω + Fsum (Ico (m / 2) m) ω := by
  simp only [Ssum, Fsum]
  exact (Finset.sum_range_add_sum_Ico _ (Nat.div_le_self m 2)).symm

lemma disj_split (m : ℕ) : Disjoint (Finset.range (m / 2)) (Ico (m / 2) m) :=
  Finset.disjoint_left.2 fun i hi hj => by simp at hi hj; omega

variable {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1)
include hν

lemma convPow_le_one (j : ℕ) (w : ℕ × ℤ) : convPow ν j w ≤ 1 := by
  haveI := isProb_iidP hν
  rw [← law_Ssum hν]; exact prob_le_one

lemma split_real {s t : Finset ℕ} (hst : Disjoint s t) (A : Set (ℕ × ℤ)) (z : ℕ × ℤ)
    (b : ℝ) (hb0 : 0 ≤ b) (hB : ∀ w, (convPow ν t.card w).toReal ≤ b) :
    (iidP ν).real {ω | Fsum s ω + Fsum t ω = z ∧ Fsum s ω ∈ A} ≤
      (iidP ν).real {ω | Ssum s.card ω ∈ A} * b := by
  haveI := isProb_iidP hν
  have hB' : ∀ w, convPow ν t.card w ≤ ENNReal.ofReal b := fun w =>
    (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top
      (convPow_le_one hν _ w)) hb0).2 (hB w)
  have h := split_le hν hst A z _ hB'
  rw [iidP_Fsum_mem hν] at h
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hb0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) h

/-- One-sided split. -/
lemma conv_split1 (m : ℕ) (z : ℕ × ℤ) (A : Set (ℕ × ℤ))
    (hA : ∀ w1 w2 : ℕ × ℤ, w1 + w2 = z → w1 ∈ A) (b : ℝ) (hb0 : 0 ≤ b)
    (hB : ∀ w, (convPow ν (m - m / 2) w).toReal ≤ b) :
    (convPow ν m z).toReal ≤ (iidP ν).real {ω | Ssum (m / 2) ω ∈ A} * b := by
  haveI := isProb_iidP hν
  rw [← law_Ssum hν, ← measureReal_def]
  have hsub : {ω | Ssum m ω = z} ⊆
      {ω | Fsum (range (m / 2)) ω + Fsum (Ico (m / 2) m) ω = z ∧ Fsum (range (m / 2)) ω ∈ A} := by
    intro ω hω
    have hω' : Ssum m ω = z := hω
    rw [Ssum_split] at hω'
    exact ⟨hω', hA _ _ hω'⟩
  refine (measureReal_mono hsub).trans ?_
  have := split_real hν (disj_split m) A z b hb0 (by rw [Nat.card_Ico]; exact hB)
  rwa [card_range] at this

/-- Two-sided split. -/
lemma conv_split2 (m : ℕ) (z : ℕ × ℤ) (A : Set (ℕ × ℤ))
    (hA : ∀ w1 w2 : ℕ × ℤ, w1 + w2 = z → w1 ∈ A ∨ w2 ∈ A) (b : ℝ) (hb0 : 0 ≤ b)
    (hB1 : ∀ w, (convPow ν (m - m / 2) w).toReal ≤ b)
    (hB2 : ∀ w, (convPow ν (m / 2) w).toReal ≤ b) :
    (convPow ν m z).toReal ≤ ((iidP ν).real {ω | Ssum (m / 2) ω ∈ A} +
      (iidP ν).real {ω | Ssum (m - m / 2) ω ∈ A}) * b := by
  haveI := isProb_iidP hν
  rw [← law_Ssum hν, ← measureReal_def]
  set s := Finset.range (m / 2); set t := Finset.Ico (m / 2) m
  have hsub : {ω | Ssum m ω = z} ⊆ {ω | Fsum s ω + Fsum t ω = z ∧ Fsum s ω ∈ A} ∪
      {ω | Fsum t ω + Fsum s ω = z ∧ Fsum t ω ∈ A} := by
    intro ω hω
    have hω' : Ssum m ω = z := hω
    rw [Ssum_split] at hω'
    rcases hA _ _ hω' with h | h
    · exact Or.inl ⟨hω', h⟩
    · exact Or.inr ⟨by rw [add_comm]; exact hω', h⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := split_real hν (disj_split m) A z b hb0 (by rw [Nat.card_Ico]; exact hB1)
  have h2 := split_real hν (disj_split m).symm A z b hb0 (by rw [card_range]; exact hB2)
  rw [card_range] at h1; rw [Nat.card_Ico] at h2
  linarith

end generic

lemma half_cube_bound {m : ℕ} (hm : 1 ≤ m) (C0 : ℝ) (hC0 : 0 ≤ C0) (j : ℕ) (hj : m ≤ 2 * j + 1) :
    C0 / ((j : ℝ) + 1) ^ 3 ≤ 8 * C0 / (m : ℝ) ^ 3 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (m : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
    have : (m : ℝ) ≤ 2 * j + 1 := by exact_mod_cast hj
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (m : ℝ) ^ 3 ≤ 8 * ((j : ℝ) + 1) ^ 3 := by
    have := pow_le_pow_left₀ hm0.le hj' 3; nlinarith
  nlinarith

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hSC hLC hHJ hDoney hp0 hp1 in
/-- **`(eqn-J^H-upper-basic)`.** `P((J_j^H, L_j^H) = w) ≤ C₀ (j+1)^{-3}`. -/
lemma conv_upper : ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ (j : ℕ) (w : ℕ × ℤ), (convPow (nuJL p) j w).toReal ≤ C0 / ((j : ℝ) + 1) ^ 3 := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  have hν := tsum_nuJL_one p hLC C
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (JH_local hSC hLC hHJ hDoney hp0 hp1 1 one_pos)
  set G := 2 * AJL p / a1JL p ^ 2
  have hG : 0 ≤ G := by have := A_pos hp0 hp1; have := a1_pos hp0 hp1; positivity
  refine ⟨max (8 * (2 * G + 1)) (((m0 : ℝ) + 1) ^ 3), by positivity, fun j w => ?_⟩
  have hle1 : (convPow (nuJL p) j w).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact convPow_le_one hν j w)
  have hP0 : 0 ≤ (convPow (nuJL p) j w).toReal := ENNReal.toReal_nonneg
  have hpos : (0 : ℝ) < ((j : ℝ) + 1) ^ 3 := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hj : m0 ≤ j ∧ 1 ≤ j
  · have h := hm0 j hj.1 w.1 w.2
    have e : (mu p {X | 1 ≤ JH X j ∧ JH X j = w.1 ∧ LH X j = w.2}).toReal =
        (convPow (nuJL p) j w).toReal := by
      rw [← qJL_eq_convPow p hj.2 w]; rfl
    rw [e] at h
    have hg : (if Even ((w.1 : ℤ) + w.2 + j) then (2 : ℝ) else 0) *
        gJL p ((w.1 : ℝ) / (j : ℝ) ^ 2, (w.2 : ℝ) / j) ≤ 2 * G := by
      have := gJL_le_bound hp0 hp1 ((w.1 : ℝ) / (j : ℝ) ^ 2, (w.2 : ℝ) / j)
      split_ifs <;> linarith
    have hlt : (j : ℝ) ^ 3 * (convPow (nuJL p) j w).toReal < 2 * G + 1 := by
      have := (abs_lt.1 h).2; linarith
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.2
    have h8 : ((j : ℝ) + 1) ^ 3 ≤ 8 * (j : ℝ) ^ 3 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ j + 1) (by linarith : (j : ℝ) + 1 ≤ 2 * j) 3]
    calc (convPow (nuJL p) j w).toReal * ((j : ℝ) + 1) ^ 3
        ≤ (convPow (nuJL p) j w).toReal * (8 * (j : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h8 hP0
      _ = 8 * ((j : ℝ) ^ 3 * (convPow (nuJL p) j w).toReal) := by ring
      _ ≤ 8 * (2 * G + 1) := by linarith
      _ ≤ _ := le_max_left _ _
  · have hjm : (j : ℝ) + 1 ≤ (m0 : ℝ) + 1 := by
      have : j ≤ m0 := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    calc (convPow (nuJL p) j w).toReal * ((j : ℝ) + 1) ^ 3 ≤ 1 * ((m0 : ℝ) + 1) ^ 3 :=
          mul_le_mul hle1 (pow_le_pow_left₀ (by positivity) hjm 3) (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact le_max_right _ _

include hSC hLC hHJ hNA hDoney hp0 hp1

set_option maxHeartbeats 1000000 in
/-- **`(eqn-J^H-long-exact)`.** -/
theorem JH_long_exact : ∃ C a0 : ℝ, 0 < a0 ∧ ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 1 ≤ k → ∀ l : ℤ,
    (mu p).real {X | JH X m = k ∧ LH X m = l} ≤ C / (m : ℝ) ^ 3 ∧
    (mu p).real {X | JH X m = k ∧ LH X m = l} ≤ C / (√(k : ℝ) * (m : ℝ) ^ 2) ∧
    (l ≠ 0 → (mu p).real {X | JH X m = k ∧ LH X m = l} ≤ C / (|(l : ℝ)| * (m : ℝ) ^ 2)) ∧
    (mu p).real {X | JH X m = k ∧ LH X m = l} ≤ C * exp (-a0 * (m : ℝ) ^ 2 / k) / (m : ℝ) ^ 3 := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  have hν := tsum_nuJL_one p hLC C
  obtain ⟨C0, hC0, hup⟩ := conv_upper hSC hLC hHJ hDoney hp0 hp1
  obtain ⟨Cb, hCb0, hTb⟩ := nuJL_upper hSC hLC hHJ hNA hp0 hp1
  obtain ⟨c, hc, hL⟩ := nuJL_lower hSC hLC hHJ hNA hp0 hp1
  obtain ⟨C1, hT1⟩ := nuJL_snd_tail hSC hLC hHJ hNA hp0 hp1
  obtain ⟨M, n0, hTight⟩ := LH_tight hSC hLC hHJ hNA hp0 hp1
  obtain ⟨Cl, hCl⟩ := iid_length hν C1 hT1 M n0 hTight
  have hCl0 : 0 ≤ Cl := by
    have h := hCl 1 1 one_pos
    have : 0 ≤ (iidP (nuJL p)).real {ω | 1 ≤ |SL 1 ω|} := measureReal_nonneg
    simp only [Nat.cast_one, mul_one, div_one] at h; linarith
  have he1 : exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [exp_zero] at this
  set a := ((1 - exp (-1)) * c) ^ 2 / 4 with ha
  have ha0 : 0 < a := by
    have : 0 < (1 - exp (-1)) * c := mul_pos (by linarith) hc
    positivity
  set Cd := 8 * C0 * exp (a / 9)
  set C' := C0 + 64 * Cb * C0 + 32 * Cl * C0 + Cd
  refine ⟨C', a / 9, by positivity, fun m hm k hk l => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hCd0 : 0 ≤ Cd := by positivity
  have hCb' : 0 ≤ Cb := hCb0
  -- the probability as a convolution power
  have e : (mu p).real {X | JH X m = k ∧ LH X m = l} = (convPow (nuJL p) m (k, l)).toReal := by
    have hset : {X | JH X m = k ∧ LH X m = l} = (fun X => (JH X m, LH X m)) ⁻¹' {(k, l)} := by
      ext X; simp
    rw [measureReal_def, hset, ← Measure.map_apply (measurable_JHLH m) (measurableSet_singleton _),
      mu_JHLH_singleton p hm hLC C (k, l)]
  rw [e]
  set P := (convPow (nuJL p) m (k, l)).toReal
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  set b := 8 * C0 / (m : ℝ) ^ 3
  have hb0 : 0 ≤ b := by positivity
  have hB1 : ∀ w, (convPow (nuJL p) (m - m / 2) w).toReal ≤ b := fun w =>
    (hup _ w).trans (half_cube_bound hm C0 hC0 _ (by omega))
  have hB2 : ∀ w, (convPow (nuJL p) (m / 2) w).toReal ≤ b := fun w =>
    (hup _ w).trans (half_cube_bound hm C0 hC0 _ (by omega))
  have hPm : P ≤ C0 / (m : ℝ) ^ 3 := by
    refine (hup m (k, l)).trans ?_
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (pow_le_pow_left₀ hm0.le (by linarith) 3)
  have hmC : C0 / (m : ℝ) ^ 3 ≤ C' / (m : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hCb' hC0, mul_nonneg hCl0 hC0]) (by positivity)
  refine ⟨hPm.trans hmC, ?_, ?_, ?_⟩
  · -- `k^{-1/2} m^{-2}`
    set N := (k + 1) / 2
    have hN : 1 ≤ N := by omega
    set A : Set (ℕ × ℤ) := {w | N ≤ w.1}
    have hA : ∀ w1 w2 : ℕ × ℤ, w1 + w2 = (k, l) → w1 ∈ A ∨ w2 ∈ A := by
      intro w1 w2 h
      have := congrArg Prod.fst h; simp only [Prod.fst_add] at this
      by_contra hne; push_neg at hne
      have h1 : ¬ N ≤ w1.1 := hne.1; have h2 : ¬ N ≤ w2.1 := hne.2
      omega
    have hs := conv_split2 hν m (k, l) A hA b hb0 hB1 hB2
    have hbig : ∀ j : ℕ, j ≤ m → (iidP (nuJL p)).real {ω | Ssum j ω ∈ A} ≤ 2 * Cb * m / √(N : ℝ) := by
      intro j hj
      refine (iid_big hν Cb hTb j N hN).trans ?_
      exact div_le_div_of_nonneg_right (by
        have : (j : ℝ) ≤ m := by exact_mod_cast hj
        nlinarith) (Real.sqrt_nonneg _)
    have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have hNk : √(k : ℝ) ≤ 2 * √(N : ℝ) := by
      rw [show (2 : ℝ) * √(N : ℝ) = √(4 * N) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by
        have : k ≤ 4 * N := by omega
        exact_mod_cast this)
    have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    calc P ≤ (2 * Cb * m / √(N : ℝ) + 2 * Cb * m / √(N : ℝ)) * b :=
          hs.trans (mul_le_mul_of_nonneg_right (add_le_add (hbig _ (Nat.div_le_self m 2))
            (hbig _ (Nat.sub_le m _))) hb0)
      _ = 32 * Cb * C0 / (√(N : ℝ) * (m : ℝ) ^ 2) := by
          simp only [b]; field_simp; ring
      _ ≤ 64 * Cb * C0 / (√(k : ℝ) * (m : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h0 : 0 ≤ Cb * C0 := mul_nonneg hCb' hC0
          have := mul_le_mul_of_nonneg_left hNk (mul_nonneg h0 (sq_nonneg (m : ℝ)))
          nlinarith
      _ ≤ C' / (√(k : ℝ) * (m : ℝ) ^ 2) := div_le_div_of_nonneg_right (by
          nlinarith [mul_nonneg hCl0 hC0]) (by positivity)
  · -- `|l|^{-1} m^{-2}`
    intro hl
    have hl0 : (0 : ℝ) < |(l : ℝ)| := abs_pos.2 (by exact_mod_cast hl)
    set A : Set (ℕ × ℤ) := {w | |(l : ℝ)| / 2 ≤ |(w.2 : ℝ)|}
    have hA : ∀ w1 w2 : ℕ × ℤ, w1 + w2 = (k, l) → w1 ∈ A ∨ w2 ∈ A := by
      intro w1 w2 h
      have h2 := congrArg Prod.snd h; simp only [Prod.snd_add] at h2
      have h2' : (w1.2 : ℝ) + w2.2 = l := by exact_mod_cast h2
      by_contra hne; push_neg at hne
      have ha1 : |(w1.2 : ℝ)| < |(l : ℝ)| / 2 := not_le.1 hne.1
      have ha2 : |(w2.2 : ℝ)| < |(l : ℝ)| / 2 := not_le.1 hne.2
      have := abs_add_le (w1.2 : ℝ) w2.2
      rw [h2'] at this; linarith
    have hs := conv_split2 hν m (k, l) A hA b hb0 hB1 hB2
    have hlen : ∀ j : ℕ, j ≤ m → (iidP (nuJL p)).real {ω | Ssum j ω ∈ A} ≤ Cl * m / (|(l : ℝ)| / 2) := by
      intro j hj
      refine (hCl j _ (by positivity)).trans ?_
      exact div_le_div_of_nonneg_right (by
        have : (j : ℝ) ≤ m := by exact_mod_cast hj
        nlinarith) (by positivity)
    calc P ≤ (Cl * m / (|(l : ℝ)| / 2) + Cl * m / (|(l : ℝ)| / 2)) * b :=
          hs.trans (mul_le_mul_of_nonneg_right (add_le_add (hlen _ (Nat.div_le_self m 2))
            (hlen _ (Nat.sub_le m _))) hb0)
      _ = 32 * Cl * C0 / (|(l : ℝ)| * (m : ℝ) ^ 2) := by
          simp only [b]; field_simp; ring
      _ ≤ C' / (|(l : ℝ)| * (m : ℝ) ^ 2) := div_le_div_of_nonneg_right (by
          nlinarith [mul_nonneg hCb' hC0]) (by positivity)
  · -- `e^{-a₀ m²/k} m^{-3}`
    have hexp_pos : 0 < exp (-(a / 9) * (m : ℝ) ^ 2 / k) := exp_pos _
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · -- `m = 1`
      have hm1 : m = 1 := by omega
      subst hm1
      have : exp (a / 9) * exp (-(a / 9) * ((1 : ℕ) : ℝ) ^ 2 / k) ≥ 1 := by
        rw [← exp_add]
        apply one_le_exp
        simp only [Nat.cast_one, one_pow, mul_one]
        have : a / 9 / k ≤ a / 9 := div_le_self (by positivity) (by exact_mod_cast hk)
        rw [neg_div]; linarith
      calc P ≤ C0 / ((1 : ℕ) : ℝ) ^ 3 := hPm
        _ = C0 * 1 := by simp
        _ ≤ C0 * (exp (a / 9) * exp (-(a / 9) * ((1 : ℕ) : ℝ) ^ 2 / k)) :=
            mul_le_mul_of_nonneg_left this hC0
        _ ≤ C' * exp (-(a / 9) * ((1 : ℕ) : ℝ) ^ 2 / k) / ((1 : ℕ) : ℝ) ^ 3 := by
            simp only [Nat.cast_one, one_pow, div_one]
            have : C0 * exp (a / 9) ≤ C' := by
              have h8 : C0 * exp (a / 9) ≤ Cd := by
                simp only [Cd]; nlinarith [exp_pos (a / 9), mul_nonneg hC0 (exp_pos (a/9)).le]
              nlinarith [mul_nonneg hCb' hC0, mul_nonneg hCl0 hC0]
            nlinarith [exp_pos (-(a / 9) / k)]
    · set A : Set (ℕ × ℤ) := {w | (w.1 : ℝ) ≤ k}
      have hA : ∀ w1 w2 : ℕ × ℤ, w1 + w2 = (k, l) → w1 ∈ A := by
        intro w1 w2 h
        have := congrArg Prod.fst h; simp only [Prod.fst_add] at this
        show (w1.1 : ℝ) ≤ k
        exact_mod_cast (show w1.1 ≤ k by omega)
      have hs := conv_split1 hν m (k, l) A hA b hb0 hB1
      have hsm := iid_small hν c hc (nuJL_zero p hLC C) hL (m / 2) k hk0
      have hm3 : (m : ℝ) / 3 ≤ ((m / 2 : ℕ) : ℝ) := by
        have : m ≤ 3 * (m / 2) := by omega
        have : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hexp : exp (-a * ((m / 2 : ℕ) : ℝ) ^ 2 / k) ≤ exp (-(a / 9) * (m : ℝ) ^ 2 / k) := by
        apply exp_le_exp.2
        rw [div_le_div_iff_of_pos_right hk0]
        have : ((m : ℝ) / 3) ^ 2 ≤ ((m / 2 : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm3 2
        nlinarith
      calc P ≤ exp (-(a / 9) * (m : ℝ) ^ 2 / k) * b :=
            hs.trans (mul_le_mul_of_nonneg_right (hsm.trans hexp) hb0)
        _ = 8 * C0 * exp (-(a / 9) * (m : ℝ) ^ 2 / k) / (m : ℝ) ^ 3 := by
            simp only [b]; ring
        _ ≤ C' * exp (-(a / 9) * (m : ℝ) ^ 2 / k) / (m : ℝ) ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ hexp_pos.le
            have : 8 * C0 ≤ Cd := by
              simp only [Cd]
              nlinarith [one_le_exp (show 0 ≤ a / 9 by positivity)]
            nlinarith [mul_nonneg hCb' hC0, mul_nonneg hCl0 hC0]

end main

end FK2
end GMS
