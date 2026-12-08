import FV.CompletionLowerChain

/-!
# FV result 31 (`prop:lc-lower`): the four-stage lower bound (combinatorial core)

Stage 4 (tex l.3316-3330): after the word `z = X(−T,−1)` produced by the three preparatory stages,
a fresh block read to its `o(z)`-th hamburger record at time exactly `n − T`, with net
cheeseburger count `c(z) − l` and at most `ε₄ o(z)` cheeseburgers. Then `E_n^l` occurs
(`fve_W_final`). The probability of the whole chain is at least `β₄ μ(A₃)`.
-/

open Sheffield MeasureTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal

noncomputable section

namespace FV

/-- `o(w) = h(w) + f(w) + 1`. -/
def fve_W_o (w : List Sym) : ℕ :=
  (reduce w).orders.count (.ord .H) + (reduce w).orders.count .flex + 1

/-- The stage-4 event for the observed word `w`. -/
def fve_W_B4 (n l : ℕ) (ε4 : ℝ) (w : List Sym) : Set Seq :=
  EJL (fve_W_o w) (n - w.length) ((reduce w).orders.count (.ord .C) - l) ∩
    {Y | (cB (window Y (-((n - w.length : ℕ) : ℤ)) (-1)) .C : ℝ) ≤ ε4 * (fve_W_o w : ℝ)}

lemma fve_W_B4_dep (n l : ℕ) (ε4 : ℝ) (w : List Sym) :
    DepOn (Finset.Icc (-((n - w.length : ℕ) : ℤ)) (-1)) (fve_W_B4 n l ε4 w) :=
  GMS.FK2.depOn_inter' (depOn_EJL _ _ _) (GMS.FK2.depOn_cBle _ _)

lemma fve_W_par {n T l cH cC cF : ℕ} (hTn : T < n) (h1 : Even (cH + cC + cF + T))
    (h2 : Odd (n + l)) : Even (((n - T : ℕ) : ℤ) + ((cC : ℤ) - l) + ((cH + cF + 1 : ℕ) : ℤ)) := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨s, hs⟩ := h2
  refine ⟨(s : ℤ) + 1 + r - T - l, ?_⟩
  push_cast [Nat.cast_sub hTn.le]
  omega

set_option maxHeartbeats 1000000 in
/-- **Combinatorial core of Proposition `lc-lower`.** -/
theorem fve_W_core (p : unitInterval) {x : List Sym} {n l n1 K U h1 c1 : ℕ} {ξ ε₁ ε4 : ℝ}
    (β4 : ℝ≥0∞) (hε₁ : 0 < ε₁)
    (hxB : (reduce x).burgers = []) (hU : 1 ≤ U)
    (hf : fve_f x ≤ U) (hh : 2 * U + 1 ≤ fve_h x) (hh1 : h1 = fve_h x - 2 * U) (hl8 : 8 * U ≤ l)
    (hlc : l ≤ fve_c x) (hc1 : c1 = fve_c x - l + 7 * U) (hodd : Odd (n + l))
    (hn1 : x.length + n1 + 2 * K = n) (hKn1 : K ≤ n1) (hK6 : 6 * U ^ 2 + 2 ≤ K)
    (ha : (3 * K : ℝ) ≤ (fve_L ξ n : ℝ) ^ 2 / ε₁)
    (hε4 : ε4 * ((fve_H ξ ε₁ n + 7 * U + 1 : ℕ) : ℝ) ≤ 2 * U) (hε40 : 0 ≤ ε4)
    (H4 : ∀ o k4 : ℕ, ∀ l4 : ℤ, fve_H ξ ε₁ n + U + 1 ≤ o → o ≤ fve_H ξ ε₁ n + 7 * U + 1 →
      K ≤ k4 → k4 ≤ 3 * K → -((5 * U : ℕ) : ℤ) ≤ l4 → l4 ≤ 0 → Even ((k4 : ℤ) + l4 + o) →
      β4 ≤ mu p (EJL o k4 l4 ∩ {Y | (cB (window Y (-(k4 : ℤ)) (-1)) .C : ℝ) ≤ ε4 * o})) :
    β4 * mu p (fve_W_A3 x n1 K U h1 c1 (fve_H ξ ε₁ n)) ≤ mu p (fve_E ξ ε₁ n l ∩ fve_S x) := by
  set Hs := fve_H ξ ε₁ n with hHs
  set A3 := fve_W_A3 x n1 K U h1 c1 Hs with hA3
  set τ := fve_W_t3 x.length h1 U with hτ
  -- data of the word `z` on `A3`
  have hdet : ∀ X ∈ A3, _ := fun X hX =>
    fve_W_A3_det (l := l) hX hxB hU hf hh hh1 hl8 hlc hc1
  have hseg : ∀ X : Seq, reduce (segment X (-(τ X : ℤ)) (-1)) = window X (-(τ X : ℤ)) (-1) :=
    fun X => rfl
  have hlen : ∀ X : Seq, (segment X (-(τ X : ℤ)) (-1)).length = τ X :=
    fun X => fvd_R_segment_length X _
  have hsm := fve_W_sm p (A := A3) (τ := τ) (fve_W_A3_dep x n1 K U h1 c1 Hs)
    (fve_W_B4 n l ε4) (fun w => (fve_W_B4_dep n l ε4 w).measurableSet)
    (fun w => fvd_R_depOn_negDep (fve_W_B4_dep n l ε4 w)) β4 ?_
  · refine le_trans hsm (measure_mono ?_)
    rintro X ⟨hX, hB⟩
    have hd := hdet X hX
    rw [← hτ] at hd
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
    simp only [fve_W_B4, fve_W_o, hseg, hlen] at hB
    obtain ⟨⟨hJ1, hJ2, hJ3⟩, hNC⟩ := hB
    have hTn : τ X < n := by omega
    have hnT : K ≤ n - τ X ∧ n - τ X ≤ 3 * K := by omega
    have hNC' : NC (shiftBy (-(τ X : ℤ)) X) (n - τ X) ≤
        fvd_cf (window X (-(τ X : ℤ)) (-1)).orders := by
      have h1 : (NC (shiftBy (-(τ X : ℤ)) X) (n - τ X) : ℝ) ≤ 2 * U := by
        refine le_trans hNC (le_trans ?_ hε4)
        apply mul_le_mul_of_nonneg_left _ hε40
        exact Nat.cast_le.2 (by omega)
      have h2 : (2 * U : ℝ) ≤ fvd_cf (window X (-(τ X : ℤ)) (-1)).orders := by exact_mod_cast d2
      exact_mod_cast h1.trans h2
    have haT : fve_a ξ ε₁ n ≤ τ X := by
      unfold fve_a
      apply Nat.ceil_le.2
      have : ((n - τ X : ℕ) : ℝ) ≤ 3 * K := by exact_mod_cast hnT.2
      have e : ((n - τ X : ℕ) : ℝ) = n - τ X := by rw [Nat.cast_sub hTn.le]
      linarith
    have hfin := fve_W_final (X := X) (n := n) (T := τ X) (l := l) (a := fve_a ξ ε₁ n) (Hs := Hs)
      hTn haT d0 (by omega) hJ1 hJ2 hJ3 hNC'
    exact ⟨⟨hfin.1, hfin.2.1, hfin.2.2⟩, hX.1.1.1⟩
  · intro X hX
    have hd := hdet X hX
    rw [← hτ] at hd
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := hd
    simp only [fve_W_B4, fve_W_o, hseg, hlen]
    have hTn : τ X < n := by omega
    have hnT : K ≤ n - τ X ∧ n - τ X ≤ 3 * K := by omega
    have hle := fve_W_hf_le (window X (-(τ X : ℤ)) (-1)).orders
    have hpar := fve_W_reduce_parity (segment X (-(τ X : ℤ)) (-1))
    rw [hseg, hlen] at hpar
    have hlenW : (window X (-(τ X : ℤ)) (-1)).length =
        (window X (-(τ X : ℤ)) (-1)).orders.count (.ord .H) +
          (window X (-(τ X : ℤ)) (-1)).orders.count (.ord .C) +
          (window X (-(τ X : ℤ)) (-1)).orders.count .flex := by
      unfold Reduced.length; rw [d0, fve_W_len_dem]; simp
    rw [hlenW] at hpar
    refine H4 _ _ _ (by omega) (by omega) hnT.1 hnT.2 (by push_cast; omega) (by omega) ?_
    exact fve_W_par hTn hpar hodd

end FV
