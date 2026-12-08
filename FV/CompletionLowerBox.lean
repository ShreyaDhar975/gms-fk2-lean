import FV.CompletionLowerSM

/-!
# FV result 31 (`prop:lc-lower`): the support fact by summing local lower bounds

The "elementary support fact" (tex l.3222-3238) is proved here directly, without the Brownian
functional limit: the hamburger-record event with `(J_m^H, L_m^H)` in a box of size `≍ m² × m`
and few cheeseburgers has probability at least `#(box ∩ parity lattice) · c/m³ ≍ c`, by summing
`GMS.FK2.JH_corner_lower` (Lemma 2.10 of GSII). The cheeseburger-record version follows from the
`H ↔ C` swap invariance of `mu p`.
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal

noncomputable section

namespace FV

/-- The box event. -/
def fve_W_boxP (kl J W : ℕ) (ll : ℤ) (cap : ℝ) : ℕ → ℤ → ℕ → Prop :=
  fun j l c => kl ≤ j ∧ j ≤ kl + 2 * J + 1 ∧ ll ≤ l ∧ l ≤ ll + W ∧ (c : ℝ) ≤ cap

lemma fve_W_EJL_disj {m k k' : ℕ} {l l' : ℤ} (h : (k, l) ≠ (k', l')) (A B : Set Seq) :
    Disjoint (EJL m k l ∩ A) (EJL m k' l' ∩ B) := by
  refine Set.disjoint_left.2 fun X h1 h2 => h ?_
  have a1 := h1.1.2.1; have a2 := h2.1.2.1; have b1 := h1.1.2.2; have b2 := h2.1.2.2
  rw [← a1, ← a2, ← b1, ← b2]

/-- **Summation of the local lower bound over a box.** -/
theorem fve_W_box (p : unitInterval) (m kl J W : ℕ) (ll : ℤ) (ε c0 : ℝ)
    (hlow : ∀ (k : ℕ) (l : ℤ), kl ≤ k → k ≤ kl + 2 * J + 1 → ll ≤ l → l ≤ ll + W →
      Even ((k : ℤ) + l + m) →
      c0 ≤ (mu p (EJL m k l ∩ {X | (cB (window X (-(k : ℤ)) (-1)) .C : ℝ) ≤ ε * m})).toReal) :
    (((W + 1) * J : ℕ) : ℝ) * c0 ≤ (mu p (fve_W_Rec m (fve_W_boxP kl J W ll (ε * m)))).toReal := by
  set e : ℕ → ℕ := fun i => if Even ((kl : ℤ) + (ll + i) + m) then 0 else 1 with he
  set f : ℕ × ℕ → ℕ × ℤ := fun q => (kl + 2 * q.2 + e q.1, ll + q.1) with hf
  set S : Finset (ℕ × ℕ) := Finset.range (W + 1) ×ˢ Finset.range J with hS
  set D : ℕ × ℕ → Set Seq := fun q =>
    EJL m (f q).1 (f q).2 ∩ {X | (cB (window X (-((f q).1 : ℤ)) (-1)) .C : ℝ) ≤ ε * m} with hD
  have he1 : ∀ i, e i ≤ 1 := fun i => by simp only [he]; split_ifs <;> omega
  have hfinj : ∀ q q', f q = f q' → q = q' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [hf, Prod.mk.injEq] at h
    have hi : i = i' := by omega
    subst hi
    have : j = j' := by omega
    rw [this]
  have hdisj : Set.PairwiseDisjoint (↑S : Set (ℕ × ℕ)) D := by
    intro q _ q' _ hqq'
    exact fve_W_EJL_disj (fun h => hqq' (hfinj q q' (by rw [Prod.ext_iff] at h ⊢; exact h))) _ _
  have hmeas : ∀ q ∈ S, MeasurableSet (D q) := fun q _ =>
    (GMS.FK2.depOn_inter' (depOn_EJL m _ _) (GMS.FK2.depOn_cBle _ _)).measurableSet
  have hsub : (⋃ q ∈ S, D q) ⊆ fve_W_Rec m (fve_W_boxP kl J W ll (ε * m)) := by
    intro X hX
    simp only [Set.mem_iUnion, exists_prop] at hX
    obtain ⟨⟨i, j⟩, hq, ⟨⟨h1, h2, h3⟩, h4⟩⟩ := hX
    simp only [hS, Finset.mem_product, Finset.mem_range] at hq
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2]; simp only [hf]; omega
    · rw [h2]; simp only [hf]; have := he1 i; omega
    · rw [h3]; simp only [hf]; omega
    · rw [h3]; simp only [hf]; push_cast; omega
    · simp only [NC]; rw [h2]; exact h4
  have hpar : ∀ i j, Even (((kl + 2 * j + e i : ℕ) : ℤ) + (ll + i) + m) := by
    intro i j
    simp only [he]
    split_ifs with h
    · have : ((kl + 2 * j + 0 : ℕ) : ℤ) + (ll + i) + m = ((kl : ℤ) + (ll + i) + m) + 2 * j := by
        push_cast; ring
      rw [this]; exact h.add (even_two_mul _)
    · have : ((kl + 2 * j + 1 : ℕ) : ℤ) + (ll + i) + m = ((kl : ℤ) + (ll + i) + m) + 1 + 2 * j := by
        push_cast; ring
      rw [this]
      exact (Int.not_even_iff_odd.1 h).add_one.add (even_two_mul _)
  have hlow' : ∀ q ∈ S, c0 ≤ (mu p (D q)).toReal := by
    rintro ⟨i, j⟩ hq
    simp only [hS, Finset.mem_product, Finset.mem_range] at hq
    have := he1 i
    refine hlow _ _ (by simp only [hf]; omega) (by simp only [hf]; omega) (by simp only [hf]; omega)
      (by simp only [hf]; push_cast; omega) (hpar i j)
  calc (((W + 1) * J : ℕ) : ℝ) * c0 = ∑ q ∈ S, c0 := by
        rw [Finset.sum_const, hS, Finset.card_product, Finset.card_range, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ ∑ q ∈ S, (mu p (D q)).toReal := Finset.sum_le_sum hlow'
    _ = (mu p (⋃ q ∈ S, D q)).toReal := by
        rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum fun q _ => measure_ne_top _ _]
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

lemma fve_W_boxP_le {kl J W : ℕ} {ll : ℤ} {cap : ℝ} :
    ∀ j l c, fve_W_boxP kl J W ll cap j l c → j ≤ kl + 2 * J + 1 :=
  fun _ _ _ h => h.2.1

lemma fve_W_mu_swap (p : unitInterval) {N : ℕ} {A : Set Seq}
    (hA : DepOn (Finset.Icc (-(N : ℤ)) (-1)) A) : mu p (swapSeq ⁻¹' A) = mu p A :=
  (Sheffield.measurePreserving_swapSeq p).measure_preimage hA.measurableSet.nullMeasurableSet

end FV
