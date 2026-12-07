import GMSFK2.CornerLower

/-!
# Lemma `prop-J^H-time-lower`

For `ε > 0` there is `c > 0` with `P(N_c(X(-n,-1)) ≤ ε n^{1/2}, E_n) ≥ c n^{-1/2}` for every
`n ≥ 1`, where `E_n = {n = J_m^H for some m}` (`ET n`).

Route: the paper's. For large `n`, sum `JH_corner_lower` (box constant `4`, `ε/2`) over the
disjoint events `{(J_m, L_m) = (n, l)}` with `m ∈ [s, 2s]`, `s = ⌊√n⌋`, and `s` values of `l ≤ 0`
of the right parity. For small `n`, each probability is positive: the all-hamburger configuration
on `[-n, -1]` lies in the event.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

lemma reduce_allH (w : List Sym) (h : ∀ s ∈ w, s = .burger .H) :
    reduce w = ⟨[], List.replicate w.length .H⟩ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    have h1 := ih (fun s hs => h s (by simp [hs]))
    have h2 := h x (by simp)
    simp only [reduce, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1 ⊢
    rw [h1, h2]
    simp [Reduced.step, List.replicate_succ']

lemma window_allH (X : Seq) {a b : ℤ} (h : ∀ i, a ≤ i → i ≤ b → X i = .burger .H) :
    window X a b = ⟨[], List.replicate (window X a b).burgers.length .H⟩ ∧
      (window X a b).orders = [] := by
  have hw : ∀ s ∈ segment X a b, s = .burger .H := by
    intro s hs
    simp [Sheffield.segment] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact h _ (by omega) (by omega)
  have := reduce_allH _ hw
  unfold window
  rw [this]
  simp

lemma allH_pos (p : unitInterval) (n : ℕ) :
    0 < mu p {X | ∀ i ∈ Finset.Icc (-(n : ℤ)) (-1), X i = .burger .H} := by
  have e : {X : Seq | ∀ i ∈ Finset.Icc (-(n : ℤ)) (-1), X i = .burger .H} =
      Set.pi (↑(Finset.Icc (-(n : ℤ)) (-1))) (fun _ => {Sym.burger .H}) := by
    ext X; simp [Set.mem_pi]
  rw [e, mu, Measure.infinitePi_pi (μ := fun _ : ℤ => symLaw p) (s := Finset.Icc (-(n : ℤ)) (-1))
    (t := fun _ => {Sym.burger .H}) (fun _ _ => measurableSet_singleton _)]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  rw [Sheffield.Proved.SE.symLaw_singleton]
  simp [symWeight]

/-- The all-hamburger configuration lies in the event. -/
lemma allH_sub (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    {X | ∀ i ∈ Finset.Icc (-(n : ℤ)) (-1), X i = .burger .H} ⊆
      ET n ∩ {X | (cB (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ a} := by
  intro X hX
  have hX' : ∀ i, -(n : ℤ) ≤ i → i ≤ -1 → X i = .burger .H := fun i h1 h2 =>
    hX i (Finset.mem_Icc.2 ⟨h1, h2⟩)
  refine ⟨?_, ?_⟩
  · show ∃ m, 1 ≤ m ∧ JH X m = n
    rw [JT_iff X hn]
    obtain ⟨-, ho⟩ := window_allH X (a := -(n : ℤ) + 1) (b := -1) fun i h1 h2 => hX' i (by omega) h2
    refine ⟨hX' _ le_rfl (by omega), ?_, ?_⟩
    · simp [cO, ho]
    · simp [cF, ho]
  · obtain ⟨hw, -⟩ := window_allH X (a := -(n : ℤ)) (b := -1) hX'
    show ((window X (-(n : ℤ)) (-1)).burgers.count .C : ℝ) ≤ a
    rw [hw]
    simp [List.count_replicate, ha]

lemma JH_inj {X : Seq} {m m' n : ℕ} (hn : 1 ≤ n) (h : JH X m = n) (h' : JH X m' = n) : m = m' := by
  rcases (JH_eq_iff X m n).1 h with ⟨h0, -⟩ | ⟨-, h1, -⟩
  · omega
  rcases (JH_eq_iff X m' n).1 h' with ⟨h0, -⟩ | ⟨-, h1', -⟩
  · omega
  rw [← h1, ← h1']

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

/-- The parity-adjusted `l` values. -/
def lz (n m i : ℕ) : ℤ := -(2 * (i : ℤ) + (((n + m) % 2 : ℕ) : ℤ))

set_option maxHeartbeats 1000000 in
include hSC hLC hHJ hNA hDoney hp0 hp1 in
/-- **Lemma `prop-J^H-time-lower`.** -/
theorem JH_time_lower (Sup : Imported.BMSupport) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c / √(n : ℝ) ≤
        (mu p (ET n ∩ {X | (cB (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε * √(n : ℝ)})).toReal := by
  obtain ⟨c1, hc1, m0, hcl⟩ := JH_corner_lower hSC hLC hHJ hNA hDoney hp0 hp1 Sup 4 (ε / 2)
    (by norm_num) (by positivity)
  set P : ℕ → ℝ := fun n =>
    (mu p (ET n ∩ {X | (cB (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε * √(n : ℝ)})).toReal with hP
  set N := max (m0 ^ 2) 1 with hN
  -- small `n`
  have hpos : ∀ n ∈ Finset.Icc 1 N, 0 < P n * √(n : ℝ) := by
    intro n hn
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    refine mul_pos ?_ hsq
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    exact (allH_pos p n).trans_le (measure_mono (allH_sub n hn1 _ (by positivity)))
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_max_right _ _⟩⟩
  set c2 := (Finset.Icc 1 N).inf' hne fun n => P n * √(n : ℝ)
  have hc2 : 0 < c2 := (Finset.lt_inf'_iff hne).2 hpos
  refine ⟨min (c1 / 8) c2, lt_min (by positivity) hc2, fun n hn => ?_⟩
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rcases le_or_gt n N with hnN | hnN
  · have : c2 ≤ P n * √(n : ℝ) := Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hn, hnN⟩)
    rw [div_le_iff₀ hsq]
    exact (min_le_right _ _).trans this
  -- large `n`
  refine le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hsq.le) ?_
  set s := Nat.sqrt n with hs
  have hs0 : m0 ≤ s := Nat.le_sqrt'.2 (by have := le_max_left (m0 ^ 2) 1; omega)
  have hs1 : 1 ≤ s := Nat.le_sqrt'.2 (by simpa using hn)
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have hns : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hsR : (s : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : s ^ 2 ≤ n))
  have hs0R : (0 : ℝ) < s := by exact_mod_cast hs1
  set T : Finset (ℕ × ℕ) := Finset.Icc s (2 * s) ×ˢ Finset.range s with hT
  set A : ℕ × ℕ → Set Seq := fun z => EJL z.1 n (lz n z.1 z.2) ∩
    {X | (cB (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε / 2 * z.1} with hA
  -- each term
  have hterm : ∀ z ∈ T, c1 / (8 * (s : ℝ) ^ 3) ≤ (mu p (A z)).toReal := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hz1
    have hi := Finset.mem_range.1 hz2
    have hmR1 : (s : ℝ) ≤ z.1 := by exact_mod_cast hm1
    have hmR2 : (z.1 : ℝ) ≤ 2 * s := by exact_mod_cast hm2
    have hsnR : (s : ℝ) * s ≤ n := by exact_mod_cast hsn
    have hnsR : (n : ℝ) < (s + 1) * (s + 1) := by exact_mod_cast hns
    have hm0R : (0 : ℝ) < z.1 := lt_of_lt_of_le hs0R hmR1
    have h := hcl z.1 (hs0.trans hm1) n (lz n z.1 z.2) ?_ ?_ ?_ ?_ ?_
    · refine le_trans ?_ h
      have h3 : (z.1 : ℝ) ^ 3 ≤ 8 * (s : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ hm0R.le hmR2 3; nlinarith
      exact div_le_div_of_nonneg_left hc1.le (by positivity) h3
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
    · have h1 : ((s : ℝ) + 1) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ s from by exact_mod_cast hs1]
      have h2 : (s : ℝ) ^ 2 ≤ (z.1 : ℝ) ^ 2 := pow_le_pow_left₀ hs0R.le hmR1 2
      linarith
    · have he : (n + z.1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      simp only [lz]
      generalize (n + z.1) % 2 = e at he ⊢
      push_cast
      have h' : (e : ℝ) ≤ 1 := by exact_mod_cast he
      have hi' : (z.2 : ℝ) + 1 ≤ s := by exact_mod_cast hi
      linarith
    · simp only [lz]
      generalize (n + z.1) % 2 = e
      push_cast
      have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (z.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [Int.even_iff]; simp only [lz]; omega
  -- disjointness and the sum
  have hdisj : Set.PairwiseDisjoint (↑T) A := by
    intro z _ z' _ hzz
    refine Set.disjoint_left.2 fun X hX hX' => hzz ?_
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hX
    obtain ⟨⟨h1', h2', h3'⟩, -⟩ := hX'
    have hm : z.1 = z'.1 := JH_inj hn h2 h2'
    rw [← hm] at h3'
    have : lz n z.1 z.2 = lz n z.1 z'.2 := h3.symm.trans h3'
    simp only [lz] at this
    exact Prod.ext hm (by omega)
  have hmeas : ∀ z ∈ T, MeasurableSet (A z) := fun z _ =>
    (depOn_EJL _ _ _).measurableSet.inter (depOn_cBle n _).measurableSet
  have hsub : (⋃ z ∈ T, A z) ⊆
      ET n ∩ {X | (cB (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε * √(n : ℝ)} := by
    intro X hX
    obtain ⟨z, hz, ⟨h1, h2, -⟩, hc⟩ := Set.mem_iUnion₂.1 hX
    refine ⟨⟨z.1, ?_, h2⟩, ?_⟩
    · exact le_trans hs1 (Finset.mem_Icc.1 (Finset.mem_product.1 hz).1).1
    · have hm2 : (z.1 : ℝ) ≤ 2 * s := by
        exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_product.1 hz).1).2
      rw [Set.mem_ofPred_eq] at hc
      refine le_trans hc ?_
      have := mul_le_mul_of_nonneg_left (show (z.1 : ℝ) ≤ 2 * √(n : ℝ) by linarith)
        (show (0 : ℝ) ≤ ε / 2 by positivity)
      linarith
  have hsum : ∑ z ∈ T, (mu p (A z)).toReal ≤ P n := by
    rw [← ENNReal.toReal_sum (fun z _ => measure_ne_top _ _), ← measure_biUnion_finset hdisj hmeas]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hcard : (s : ℝ) ^ 2 ≤ T.card := by
    rw [hT, Finset.card_product, Nat.card_Icc, Finset.card_range]
    have : s ^ 2 ≤ (2 * s + 1 - s) * s := by
      rw [show 2 * s + 1 - s = s + 1 by omega]; nlinarith
    exact_mod_cast this
  calc c1 / 8 / √(n : ℝ) ≤ c1 / 8 / s := div_le_div_of_nonneg_left (by positivity) hs0R hsR
    _ = (s : ℝ) ^ 2 * (c1 / (8 * (s : ℝ) ^ 3)) := by field_simp
    _ ≤ T.card * (c1 / (8 * (s : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ z ∈ T, c1 / (8 * (s : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ T, (mu p (A z)).toReal := Finset.sum_le_sum hterm
    _ ≤ P n := hsum

end main

end FK2
end GMS
