import GMSFK2.JHLong

/-!
# Marginal local bound: `P(J_n^H = a) ≤ K n^{-2}`

`split_le_set`: a set-valued version of `split_le`.
`iid_marg`: in the iid model, `P(S_n.1 = a) ≤ K/n²` uniformly in `a`. Given the joint bound
`P(S_n = z) ≤ C₀/n³` and the length bound `P(|S_n.2| ≥ R) ≤ C_L n/R`, the proof is a strong induction:
`P(S_n.1 = a) ≤ Σ_{|l| ≤ Mn} P(S_n = (a,l)) + P(S_n.1 = a, |S_n.2| > Mn)`, and the second term
splits into two halves.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

section generic
variable {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1)
include hν

theorem split_le_set {s t : Finset ℕ} (hst : Disjoint s t) (A Z : Set (ℕ × ℤ)) (B : ℝ≥0∞)
    (hB : ∀ w, iidP ν {ω | Fsum t ω ∈ {v | w + v ∈ Z}} ≤ B) :
    iidP ν {ω | Fsum s ω + Fsum t ω ∈ Z ∧ Fsum s ω ∈ A} ≤ iidP ν {ω | Fsum s ω ∈ A} * B := by
  haveI := isProb_iidP hν
  have hind := indep_Fsum hν hst
  have hsub : {ω | Fsum s ω + Fsum t ω ∈ Z ∧ Fsum s ω ∈ A} ⊆
      ⋃ w : ℕ × ℤ, ({ω | Fsum s ω ∈ A ∩ {w}} ∩ {ω | Fsum t ω ∈ {v | w + v ∈ Z}}) := by
    intro ω ⟨h1, h2⟩
    exact Set.mem_iUnion.2 ⟨Fsum s ω, ⟨h2, rfl⟩, h1⟩
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  calc iidP ν {ω | Fsum s ω + Fsum t ω ∈ Z ∧ Fsum s ω ∈ A}
      ≤ ∑' w : ℕ × ℤ, iidP ν ({ω | Fsum s ω ∈ A ∩ {w}} ∩ {ω | Fsum t ω ∈ {v | w + v ∈ Z}}) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' w : ℕ × ℤ, iidP ν {ω | Fsum s ω ∈ A ∩ {w}} *
          iidP ν {ω | Fsum t ω ∈ {v | w + v ∈ Z}} := by
        refine tsum_congr fun w => ?_
        exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
          (Set.to_countable _).measurableSet
    _ ≤ ∑' w : ℕ × ℤ, iidP ν {ω | Fsum s ω ∈ A ∩ {w}} * B := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        gcongr
        exact hB w
    _ = iidP ν {ω | Fsum s ω ∈ A} * B := by
        rw [ENNReal.tsum_mul_right]
        congr 1
        rw [show {ω | Fsum s ω ∈ A} = Fsum s ⁻¹' A from rfl,
          ← Measure.map_apply (measurable_Fsum s) hA,
          ← Measure.tsum_indicator_apply_singleton ((iidP ν).map (Fsum s)) A hA]
        refine tsum_congr fun w => ?_
        by_cases hw : w ∈ A
        · rw [Set.indicator_of_mem hw, Measure.map_apply (measurable_Fsum s)
            (measurableSet_singleton w), Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hw)]
          rfl
        · rw [Set.indicator_of_notMem hw]
          have : A ∩ {w} = ∅ := Set.inter_singleton_eq_empty.2 hw
          simp [this]

end generic


section generic2
variable {ν : ℕ × ℤ → ℝ≥0∞} (hν : ∑' z, ν z = 1)
include hν

lemma split_real_set {s t : Finset ℕ} (hst : Disjoint s t) (A Z : Set (ℕ × ℤ)) (b : ℝ)
    (hb0 : 0 ≤ b) (hB : ∀ w, (iidP ν).real {ω | Ssum t.card ω ∈ {v | w + v ∈ Z}} ≤ b) :
    (iidP ν).real {ω | Fsum s ω + Fsum t ω ∈ Z ∧ Fsum s ω ∈ A} ≤
      (iidP ν).real {ω | Ssum s.card ω ∈ A} * b := by
  haveI := isProb_iidP hν
  have hB' : ∀ w, iidP ν {ω | Fsum t ω ∈ {v | w + v ∈ Z}} ≤ ENNReal.ofReal b := fun w => by
    rw [iidP_Fsum_mem hν]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb0).2 (hB w)
  have h := split_le_set hν hst A Z _ hB'
  rw [iidP_Fsum_mem hν] at h
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hb0, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) h

/-- **Marginal local bound in the iid model.** -/
theorem iid_marg (C0 Cl : ℝ) (hC0 : 0 ≤ C0) (hCl : 0 ≤ Cl)
    (hup : ∀ (j : ℕ) (w : ℕ × ℤ), (convPow ν j w).toReal ≤ C0 / ((j : ℝ) + 1) ^ 3)
    (hlen : ∀ (j : ℕ) (R : ℝ), 0 < R → (iidP ν).real {ω | R ≤ |SL j ω|} ≤ Cl * j / R) :
    ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ,
      (iidP ν).real {ω | (Ssum n ω).1 = a} ≤ K / (n : ℝ) ^ 2 := by
  haveI := isProb_iidP hν
  set M : ℕ := ⌈72 * Cl⌉₊ + 1 with hMdef
  have hMe : (M : ℝ) = (⌈72 * Cl⌉₊ : ℝ) + 1 := by rw [hMdef]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [hMe]; linarith [Nat.cast_nonneg (α := ℝ) ⌈72 * Cl⌉₊]
  have hM72 : 72 * Cl ≤ M := by rw [hMe]; linarith [Nat.le_ceil (72 * Cl)]
  set K := 6 * M * C0 + 1 with hK
  have hMpos : (0 : ℝ) < M := by linarith
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hK0' : 0 ≤ 6 * (M : ℝ) * C0 := by positivity
  have hK1 : 1 ≤ K := by linarith
  refine ⟨K, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn a
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have : n = 1 := by omega
    subst this
    simp only [Nat.cast_one, one_pow, div_one]
    exact measureReal_le_one.trans hK1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set n1 := n / 2; set n2 := n - n / 2
  have hn1 : 1 ≤ n1 := by omega
  have hn2' : 1 ≤ n2 := by omega
  have hn1r : (n : ℝ) / 3 ≤ n1 := by
    have : n ≤ 3 * n1 := by omega
    have : (n : ℝ) ≤ 3 * n1 := by exact_mod_cast this
    linarith
  have hn2r : (n : ℝ) / 3 ≤ n2 := by
    have : n ≤ 3 * n2 := by omega
    have : (n : ℝ) ≤ 3 * n2 := by exact_mod_cast this
    linarith
  set Z : Set (ℕ × ℤ) := {w | w.1 = a}
  set A : Set (ℕ × ℤ) := {w | (M * n : ℝ) / 2 < |(w.2 : ℝ)|}
  set I := Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ)
  set s := Finset.range n1; set t := Finset.Ico n1 n
  have hsub : {ω | (Ssum n ω).1 = a} ⊆
      (⋃ l ∈ I, {ω | Ssum n ω = (a, l)}) ∪
        ({ω | Fsum s ω + Fsum t ω ∈ Z ∧ Fsum s ω ∈ A} ∪
          {ω | Fsum t ω + Fsum s ω ∈ Z ∧ Fsum t ω ∈ A}) := by
    intro ω hω
    have hω' : (Ssum n ω).1 = a := hω
    have hsp := Ssum_split n ω
    by_cases hl : |(Ssum n ω).2| ≤ ((M * n : ℕ) : ℤ)
    · left
      refine Set.mem_iUnion₂.2 ⟨(Ssum n ω).2, ?_, ?_⟩
      · simp only [I, Finset.mem_Icc]; exact abs_le.1 hl
      · show Ssum n ω = (a, (Ssum n ω).2)
        ext <;> simp [hω']
    · right
      have hl' : ((M * n : ℕ) : ℝ) < |((Ssum n ω).2 : ℝ)| := by
        have := not_le.1 hl
        exact_mod_cast this
      have h2 : ((Ssum n ω).2 : ℝ) = (Fsum s ω).2 + (Fsum t ω).2 := by
        rw [hsp, Prod.snd_add, Int.cast_add]
      have htri := abs_add_le ((Fsum s ω).2 : ℝ) ((Fsum t ω).2 : ℝ)
      rw [← h2] at htri
      have hZ : Fsum s ω + Fsum t ω ∈ Z := by
        show (Fsum s ω + Fsum t ω).1 = a; rw [← hsp]; exact hω'
      push_cast at hl'
      by_cases h3 : (M * n : ℝ) / 2 < |((Fsum s ω).2 : ℝ)|
      · exact Or.inl ⟨hZ, h3⟩
      · refine Or.inr ⟨by rw [add_comm]; exact hZ, ?_⟩
        show (M * n : ℝ) / 2 < |((Fsum t ω).2 : ℝ)|
        linarith [not_lt.1 h3]
  -- first part
  have hT1 : (iidP ν).real (⋃ l ∈ I, {ω | Ssum n ω = (a, l)}) ≤ 3 * M * C0 / (n : ℝ) ^ 2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hcard : (I.card : ℝ) = 2 * (M * n) + 1 := by
      simp only [I, Int.card_Icc]
      rw [show ((M * n : ℕ) : ℤ) + 1 - -((M * n : ℕ) : ℤ) = ((2 * (M * n) + 1 : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]
      push_cast; ring
    calc ∑ l ∈ I, (iidP ν).real {ω | Ssum n ω = (a, l)}
        ≤ ∑ _l ∈ I, C0 / (n : ℝ) ^ 3 := Finset.sum_le_sum fun l _ => by
          rw [measureReal_def, law_Ssum hν]
          refine (hup n _).trans (div_le_div_of_nonneg_left hC0 (by positivity)
            (pow_le_pow_left₀ hn0.le (by linarith) 3))
      _ = (2 * (M * n) + 1) * (C0 / (n : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ 3 * M * C0 / (n : ℝ) ^ 2 := by
          rw [show (2 * ((M : ℝ) * n) + 1) * (C0 / (n : ℝ) ^ 3) =
            (2 * M * n + 1) * C0 / (n : ℝ) ^ 3 by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have : (2 * M * n + 1 : ℝ) ≤ 3 * M * n := by nlinarith
          have h3 : (2 * M * n + 1 : ℝ) * C0 ≤ 3 * M * n * C0 := mul_le_mul_of_nonneg_right this hC0
          nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 3 * M) hn0.le) hC0]
  -- the block bounds
  have hblock : ∀ j : ℕ, j < n → 1 ≤ j → ∀ w : ℕ × ℤ,
      (iidP ν).real {ω | Ssum j ω ∈ {v | w + v ∈ Z}} ≤ K / (j : ℝ) ^ 2 := by
    intro j hj hj1 w
    have hK0 : 0 ≤ K / (j : ℝ) ^ 2 := by positivity
    by_cases hw : w.1 ≤ a
    · have : {ω | Ssum j ω ∈ {v | w + v ∈ Z}} = {ω | (Ssum j ω).1 = a - w.1} := by
        ext ω; simp only [Set.mem_ofPred_eq, Z, Prod.fst_add]; omega
      rw [this]; exact ih j hj hj1 (a - w.1)
    · have : {ω | Ssum j ω ∈ {v | w + v ∈ Z}} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Z, Prod.fst_add, Set.mem_empty_iff_false,
          iff_false]; omega
      rw [this, measureReal_empty]; exact hK0
  have hAj : ∀ j : ℕ, j ≤ n → (iidP ν).real {ω | Ssum j ω ∈ A} ≤ 2 * Cl / M := by
    intro j hj
    have hsubA : {ω | Ssum j ω ∈ A} ⊆ {ω | (M * n : ℝ) / 2 ≤ |SL j ω|} := by
      intro ω hω
      have hω' : (M * n : ℝ) / 2 < |((Ssum j ω).2 : ℝ)| := hω
      exact hω'.le
    refine (measureReal_mono hsubA).trans
      ((hlen j _ (div_pos (mul_pos hMpos hn0) two_pos)).trans ?_)
    rw [div_le_div_iff₀ (div_pos (mul_pos hMpos hn0) two_pos) hMpos]
    have : (j : ℝ) ≤ n := by exact_mod_cast hj
    nlinarith [mul_nonneg hCl (by positivity : (0:ℝ) ≤ M)]
  have hT2 := split_real_set hν (disj_split n) A Z (K / (n2 : ℝ) ^ 2) (by positivity)
    (fun w => by rw [Nat.card_Ico]; exact hblock n2 (by omega) hn2' w)
  have hT3 := split_real_set hν (disj_split n).symm A Z (K / (n1 : ℝ) ^ 2) (by positivity)
    (fun w => by rw [Finset.card_range]; exact hblock n1 (by omega) hn1 w)
  rw [Finset.card_range] at hT2
  rw [Nat.card_Ico] at hT3
  have hinv1 : K / (n1 : ℝ) ^ 2 ≤ 9 * K / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hn1r 2
    nlinarith
  have hinv2 : K / (n2 : ℝ) ^ 2 ≤ 9 * K / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hn2r 2
    nlinarith
  have hA1 := hAj n1 (by omega)
  have hA2 := hAj n2 (by omega)
  have hP0 : ∀ j, 0 ≤ (iidP ν).real {ω | Ssum j ω ∈ A} := fun _ => measureReal_nonneg
  have hcoef : 2 * Cl / M * (9 * K / (n : ℝ) ^ 2) ≤ K / (4 * (n : ℝ) ^ 2) := by
    rw [show 2 * Cl / M * (9 * K / (n : ℝ) ^ 2) = 18 * Cl * K / (M * (n : ℝ) ^ 2) by
      field_simp; ring, div_le_div_iff₀ (mul_pos hMpos (by positivity)) (by positivity)]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ K) (sq_nonneg (n : ℝ))]
  calc (iidP ν).real {ω | (Ssum n ω).1 = a}
      ≤ (iidP ν).real ((⋃ l ∈ I, {ω | Ssum n ω = (a, l)}) ∪
        ({ω | Fsum s ω + Fsum t ω ∈ Z ∧ Fsum s ω ∈ A} ∪
          {ω | Fsum t ω + Fsum s ω ∈ Z ∧ Fsum t ω ∈ A})) := measureReal_mono hsub
    _ ≤ 3 * M * C0 / (n : ℝ) ^ 2 + ((iidP ν).real {ω | Ssum n1 ω ∈ A} * (K / (n2 : ℝ) ^ 2) +
          (iidP ν).real {ω | Ssum n2 ω ∈ A} * (K / (n1 : ℝ) ^ 2)) := by
        refine (measureReal_union_le _ _).trans (add_le_add hT1 ?_)
        exact (measureReal_union_le _ _).trans (add_le_add hT2 hT3)
    _ ≤ 3 * M * C0 / (n : ℝ) ^ 2 + (2 * Cl / M * (9 * K / (n : ℝ) ^ 2) +
          2 * Cl / M * (9 * K / (n : ℝ) ^ 2)) := by
        gcongr
    _ ≤ 3 * M * C0 / (n : ℝ) ^ 2 + (K / (4 * (n : ℝ) ^ 2) + K / (4 * (n : ℝ) ^ 2)) := by
        gcongr
    _ ≤ K / (n : ℝ) ^ 2 := by
        rw [hK]
        have : (n : ℝ) ^ 2 > 0 := by positivity
        field_simp
        nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ M) hC0]

end generic2


section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hSC hLC hHJ hNA hDoney hp0 hp1

/-- **Marginal local bound** `P(J_n^H = a) ≤ K n^{-2}`. -/
theorem JH_marg : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ a : ℕ,
    (mu p).real {X | JH X n = a} ≤ K / (n : ℝ) ^ 2 := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  have hν := tsum_nuJL_one p hLC C
  obtain ⟨C0, hC0, hup⟩ := conv_upper hSC hLC hHJ hDoney hp0 hp1
  obtain ⟨C1, hT1⟩ := nuJL_snd_tail hSC hLC hHJ hNA hp0 hp1
  obtain ⟨M, n0, hTight⟩ := LH_tight hSC hLC hHJ hNA hp0 hp1
  obtain ⟨Cl, hCl⟩ := iid_length hν C1 hT1 M n0 hTight
  have hCl0 : 0 ≤ Cl := by
    have h := hCl 1 1 one_pos
    have : 0 ≤ (iidP (nuJL p)).real {ω | 1 ≤ |SL 1 ω|} := measureReal_nonneg
    simp only [Nat.cast_one, mul_one, div_one] at h; linarith
  obtain ⟨K, hK⟩ := iid_marg hν C0 Cl hC0 hCl0 hup hCl
  refine ⟨K, fun n hn a => ?_⟩
  have e : {X | JH X n = a} = {X | (JH X n, LH X n) ∈ {z : ℕ × ℤ | z.1 = a}} := rfl
  rw [e, measureReal_def, mu_JHLH_iid p hn hLC C, ← measureReal_def]
  exact hK n hn a

end main

end FK2
end GMS
