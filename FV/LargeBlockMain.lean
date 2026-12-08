import FV.LargeBlockRoot
import FV.LargeBlockIdent
import FV.LargeBlockWitness
import FV.LargeBlockGood
import FV.LargeBlockLocal

/-!
# FV §10, Prop 38 (`prop:large-block`): auxiliary steps

* `fvl_m_SA_le`: on a closed, all-matched word, every good position of the full blocks gives a
  label `e ∈ [0,2n)` with `𝒟_n(e;a,b)` (`fvl_good_D` plus locality `fvl_g_A_local`), so
  `#S_n ≤ #𝒟_n` (`fvl_m_cnt`).
* `fvl_m_meas`: `E_n ∩ S` is measurable when `S` depends only on `X_1 ⋯ X_{2n}`.
* `fvl_m_sum_ge`, `fvl_m_reroot_le`: the double counting
  `K · P(E_n, #𝒟_n ≥ K) ≤ Σ_e P(E_n ∩ 𝒟_n(e)) ≤ 2n · P(E_n ∩ 𝒟_n(0))` (Lemma 41).
* `fvl_m_LB`: on `E_n ∩ 𝒟_n(0)`, Lemmas 42 and 43 give the event of Prop 38 with `a' = a/4`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- `#𝒟_n`: the number of labels `e ∈ [0,2n)` satisfying the intrinsic event. -/
def fvl_m_cnt (n r : ℕ) (a b : ℝ) (X : Seq) : ℕ :=
  ((Finset.range (2 * n)).filter (fun e : ℕ => fvl_D (2 * n) X r a b (e : ℤ))).card

/-- `𝒟_n(e)` only depends on `X_1 ⋯ X_{2n}`. -/
lemma fvl_m_D_dep {n r : ℕ} {a b : ℝ} {e : ℤ} (he : e ∈ fvl_E (2 * n)) (X Y : Seq)
    (h : ∀ k : ℤ, 1 ≤ k → k ≤ 2 * (n : ℤ) → X k = Y k) :
    fvl_D (2 * n) X r a b e ↔ fvl_D (2 * n) Y r a b e := by
  have hh : fvl_hat (2 * n) X = fvl_hat (2 * n) Y :=
    fvl_r_hat_eq fun k h1 h2 => h k h1 (by rw [fvl_r_cast] at h2; exact h2)
  rw [← fvl_D_hat X he, hh, fvl_D_hat Y he]

lemma fvl_m_cnt_dep {n r : ℕ} {a b : ℝ} (X Y : Seq)
    (h : ∀ k : ℤ, 1 ≤ k → k ≤ 2 * (n : ℤ) → X k = Y k) :
    fvl_m_cnt n r a b X = fvl_m_cnt n r a b Y := by
  unfold fvl_m_cnt
  congr 1
  exact Finset.filter_congr fun e he =>
    fvl_m_D_dep (fvl_r_mem_E (Finset.mem_range.1 he)) X Y h

/-- Events of `X_1 ⋯ X_{2n}` intersected with `E_n` are measurable. -/
lemma fvl_m_meas {n : ℕ} (S : Set Seq)
    (hS : ∀ X Y : Seq, (∀ k : ℤ, 1 ≤ k → k ≤ 2 * (n : ℤ) → X k = Y k) → (X ∈ S ↔ Y ∈ S)) :
    MeasurableSet (GMS.FK2.EmptyEvent n ∩ S) := by
  have hset : GMS.FK2.EmptyEvent n ∩ S =
      ⋃ w ∈ (GMS.FK2.emptyWords n).filter (fun w => fvl_r_rep w ∈ S),
        {X | segment X 1 (2 * (n : ℤ)) = w} := by
    ext X
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, Finset.mem_filter, exists_prop,
      exists_eq_right']
    rw [fvl_r_mem_C, fvl_r_empty_iff, ← fvl_r_Phi_A S hS X]
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun w _ => GMS.FK2.measurableSet_segment_eq n w

/-- **Good positions are intrinsically good edges**: `#S_n ≤ #𝒟_n` on closed all-matched
words. -/
lemma fvl_m_SA_le {ξ : ℝ} {n : ℕ} {a b : ℝ} (hn : 1 ≤ n) (hr : 2 * fvl_a_rn ξ n < 2 * n)
    {X : Seq} (hX : fvl_closed (2 * n) X) (hA : AllM X) :
    fvl_a_SA ξ n a b X ≤ fvl_m_cnt n (fvl_a_rn ξ n) a b X := by
  set r := fvl_a_rn ξ n with hrdef
  set nb := fvl_a_nb ξ n with hnb
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · have : nb = 0 := by rw [hnb, fvl_a_nb, ← hrdef, hr0, Nat.div_zero]
    simp [fvl_a_SA, ← hnb, this]
  let F : ℕ → Finset ℤ := fun j =>
    (Finset.Ico (1 + (j : ℤ) * r) (1 + (j : ℤ) * r + r)).filter
      (fun k => fvl_A X k (1 + (j : ℤ) * r) (1 + (j : ℤ) * r + r - 1) r a b)
  have hdisj : (↑(Finset.range nb) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    simp only [Function.onFun, F]
    refine Finset.disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_Ico] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : ((i : ℤ) + 1) * r ≤ j * r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      linarith
    · have : ((j : ℤ) + 1) * r ≤ i * r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      linarith
  have hsum : fvl_a_SA ξ n a b X = ((Finset.range nb).biUnion F).card := by
    rw [Finset.card_biUnion hdisj]; rfl
  rw [hsum]
  have hsub : (Finset.range nb).biUnion F ⊆
      ((Finset.range (2 * n)).filter (fun e : ℕ => fvl_D (2 * n) X r a b (e : ℤ))).image
        (fun e : ℕ => (e : ℤ)) := by
    intro k hk
    simp only [Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨j, hj, -, hgood⟩ := hk
    have hjr : (j + 1) * r ≤ 2 * n :=
      (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj)).trans (Nat.div_mul_le_self _ _)
    have hjrZ : ((j : ℤ) + 1) * r ≤ 2 * (n : ℤ) := by exact_mod_cast hjr
    have hs1 : (1 : ℤ) ≤ 1 + (j : ℤ) * r := by have : (0 : ℤ) ≤ j * r := by positivity
                                               linarith
    have ht2 : 1 + (j : ℤ) * r + r - 1 ≤ 2 * (n : ℤ) := by linarith
    have hloc := fvl_g_A_local (X := X) (X' := fvl_hat (2 * n) X) hA (fvl_t_allM hX)
      (k := k) (s := 1 + (j : ℤ) * r) (t := 1 + (j : ℤ) * r + r - 1) (r := r) (a := a) (b := b)
      (fun i hi1 hi2 => (fvl_r_hat_agree X (by linarith) (by rw [fvl_r_cast]; linarith)).symm)
    have hgood' := hloc.1 hgood
    have hmem := fvl_g_A_mem hgood'
    have hD := fvl_good_D hn hr hX hs1 (by linarith) (by linarith) hgood'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    refine ⟨k.toNat, ⟨?_, ?_⟩, ?_⟩
    · have : k < 2 * (n : ℤ) := by linarith [hmem.2]
      omega
    · rw [Int.toNat_of_nonneg (by linarith [hmem.1])]; exact hD
    · exact Int.toNat_of_nonneg (by linarith [hmem.1])
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Double counting: `K · P(E_n, #𝒟_n ≥ K) ≤ Σ_e P(E_n ∩ 𝒟_n(e))`. -/
lemma fvl_m_sum_ge (p : unitInterval) {n r : ℕ} {a b : ℝ} (K : ℝ) :
    ENNReal.ofReal K * mu p (GMS.FK2.EmptyEvent n ∩ {X | K ≤ (fvl_m_cnt n r a b X : ℝ)}) ≤
      ∑ e ∈ Finset.range (2 * n),
        mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_D (2 * n) X r a b (e : ℤ)}) := by
  have hmD : ∀ e ∈ Finset.range (2 * n),
      MeasurableSet (GMS.FK2.EmptyEvent n ∩ {X | fvl_D (2 * n) X r a b (e : ℤ)}) :=
    fun e he => fvl_m_meas _ fun X Y h => fvl_m_D_dep (fvl_r_mem_E (Finset.mem_range.1 he)) X Y h
  have hmG : MeasurableSet (GMS.FK2.EmptyEvent n ∩ {X | K ≤ (fvl_m_cnt n r a b X : ℝ)}) :=
    fvl_m_meas _ fun X Y h => by simp only [mem_ofPred_eq, fvl_m_cnt_dep X Y h]
  rw [← lintegral_indicator_const hmG]
  rw [← Finset.sum_congr rfl fun e he => lintegral_indicator_one (μ := mu p) (hmD e he)]
  rw [← lintegral_finsetSum _ (f := fun (e : ℕ) =>
    (GMS.FK2.EmptyEvent n ∩ {X | fvl_D (2 * n) X r a b (e : ℤ)}).indicator 1)
    fun e he => measurable_one.indicator (hmD e he)]
  refine lintegral_mono fun X => ?_
  by_cases hX : X ∈ GMS.FK2.EmptyEvent n ∩ {X | K ≤ (fvl_m_cnt n r a b X : ℝ)}
  · rw [indicator_of_mem hX]
    have : ∑ e ∈ Finset.range (2 * n),
        (GMS.FK2.EmptyEvent n ∩ {X | fvl_D (2 * n) X r a b (e : ℤ)}).indicator 1 X =
        (fvl_m_cnt n r a b X : ℝ≥0∞) := by
      simp only [indicator_apply, mem_inter_iff, hX.1, true_and, mem_ofPred_eq, Pi.one_apply]
      rw [Finset.sum_boole]; rfl
    rw [this, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hX.2
  · rw [indicator_of_notMem hX]; exact zero_le

/-- Lemma 41 + rerooting: `Σ_e P(E_n ∩ 𝒟_n(e)) ≤ 2n · P(E_n ∩ 𝒟_n(0))`. -/
lemma fvl_m_reroot_le (hR : Imported.SheffieldReroot) (p : unitInterval) {n r : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) :
    ∑ e ∈ Finset.range (2 * n),
        mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_D (2 * n) X r a b (e : ℤ)}) ≤
      (2 * n : ℝ≥0∞) * mu p (GMS.FK2.EmptyEvent n ∩ {Y | fvl_D (2 * n) Y r a b 0}) := by
  have h0 : (0 : ℤ) ∈ fvl_E (2 * n) := by
    have := fvl_r_mem_E (n := n) (e := 0) (by omega); simpa using this
  rw [← fvl_uniform_root hR p hn _ fun X Y h => fvl_m_D_dep h0 X Y h]
  refine Finset.sum_le_sum fun e he => measure_mono ?_
  rintro X ⟨hE, hD⟩
  have hX := (fvl_r_empty_iff X).1 hE
  exact ⟨hE, (fvl_D_reroot hR hn hX (fvl_r_mem_E (Finset.mem_range.1 he))).2 hD⟩

end FV
