import FV.CompletionBoxMeander
import FV.CompletionBoxPoly

/-!
# FV result 34, first assertion: ingredients

Parity (`E_n^l = ∅` off the lattice `Odd (n+l)`), the normalizer lower bound
`eq:lc-normalizer` (`fve_B_lowerE`), and the thin-strip bound (`fve_B_strip`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-! ## Parity and lengths -/

lemma fve_B_step_len (r : Reduced) (a : Sym) :
    (r.step a).length = r.length + 1 ∨ (r.step a).length + 1 = r.length := by
  obtain ⟨os, bs⟩ := r
  rcases a with b | b | _
  · left; simp [Reduced.step, Reduced.length]; omega
  all_goals
    simp only [Reduced.step, Reduced.fill]
    split
    · rename_i h
      obtain ⟨l1, l2, h1, h2, -, -⟩ := Sheffield.Proved.extractLast_spec _ _ _ _ h
      right; simp only [Reduced.length] at *; subst h1 h2; simp; omega
    · left; simp [Reduced.length]; omega

lemma fve_B_reduce_len (w : List Sym) :
    Even ((reduce w).length + w.length) ∧ (reduce w).length ≤ w.length := by
  unfold reduce
  have key : ∀ (w : List Sym) (r : Reduced),
      Even ((w.foldl Reduced.step r).length + w.length + r.length) ∧
        (w.foldl Reduced.step r).length ≤ w.length + r.length := by
    intro w
    induction w with
    | nil => intro r; simp
    | cons a w ih =>
      intro r
      rw [List.foldl_cons, List.length_cons]
      obtain ⟨h1, h2⟩ := ih (r.step a)
      rcases fve_B_step_len r a with h | h
      · rw [h] at h1 h2
        refine ⟨?_, by omega⟩
        have e : (List.foldl Reduced.step (r.step a) w).length + (w.length + 1) + r.length =
          (List.foldl Reduced.step (r.step a) w).length + w.length + (r.length + 1) := by ring
        rw [e]; exact h1
      · refine ⟨?_, by omega⟩
        rw [← h]
        have e : (List.foldl Reduced.step (r.step a) w).length + (w.length + 1) +
            ((r.step a).length + 1) =
          (List.foldl Reduced.step (r.step a) w).length + w.length + (r.step a).length + 2 := by
          ring
        rw [e]; exact h1.add (by decide)
  have := key w Reduced.empty
  simpa [Reduced.length, Reduced.empty] using this

/-- `E_n^l` is empty off the parity lattice. -/
lemma fve_B_E_empty {ξ ε₁ : ℝ} {n l : ℕ} (h : ¬ Odd (n + l)) : fve_E ξ ε₁ n l = ∅ := by
  ext X
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hX
  have hw := hX.2.1
  have hp := (fve_B_reduce_len (Sheffield.segment X (-(n : ℤ)) (-1))).1
  have hl : (Sheffield.segment X (-(n : ℤ)) (-1)).length = n := by
    rw [Sheffield.Proved.segment_eq_range, List.length_map, List.length_range]; omega
  have : (reduce (Sheffield.segment X (-(n : ℤ)) (-1))).length = l + 1 := by
    change (window X (-(n : ℤ)) (-1)).length = l + 1
    rw [hw]; simp [fve_target, Reduced.length]
  rw [this, hl] at hp
  apply h
  rw [Nat.odd_iff]; rw [Nat.even_iff] at hp; omega

lemma fve_B_cO_le (x : List Sym) (b : Burger) : cO (reduce x) b ≤ x.length := by
  have h1 := GMS.PS.cB_add_cO_add_cF_le (reduce x) b
  have h2 := (fve_B_reduce_len x).2
  omega

/-! ## The normalizer `eq:lc-normalizer` -/

/-- `μ(E) ≥ c₀ Λ (ℓ σ^{2+2μ} μ(J > m) − μ(f > n^ν))` for large `n`, admissible `l` on the
lattice; `c₀` from Proposition `lc-lower` (`C = 4`), `ℓ = c_l (3/5)^{2+2μ}/2`. -/
theorem fve_B_lowerE {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁)
    {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat) {cl : ℝ} (hcl0 : 0 < cl)
    (hcl : ∀ s : ℝ, 0 < s → s ≤ 1 → cl * s ^ (2 + 2 * GMS.coneMu p) ≤
        (Mhat {γ : PathT | s < (γ fve_B_e).1 ∧ (γ fve_B_e).1 < 2 * s ∧
          s < (γ fve_B_e).2 ∧ (γ fve_B_e).2 < 2 * s}).toReal) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) →
        c₀ * fve_Lam p ψ₀ ξ n (n - fve_m δ n) *
          ((cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 2) * fve_B_sig δ ^ (2 + 2 * GMS.coneMu p) *
              (mu p (fve_B_Jn (fve_m δ n))).toReal - (mu p (fve_B_Bad ν δ n)).toReal) ≤
          (mu p (fve_E ξ ε₁ n l)).toReal := by
  obtain ⟨c₀, hc₀, h31'⟩ := h31 4 (by norm_num)
  refine ⟨c₀, hc₀, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨n31, h31''⟩ := h31' δ hδ0 hδ1
  have hlow := fve_B_meander_low hM hcl hcl0 hδ0 hδ1 (ν := ν) hpar.2.2.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlow
  refine ⟨max N n31, fun n hn l hl hodd => ?_⟩
  set m := fve_m δ n
  set Λ := fve_Lam p ψ₀ ξ n (n - m)
  have hΛ : 0 ≤ Λ := fve_B_Lam_nonneg hψ.1 ξ n _
  have hdep : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (fve_B_Wref ν δ n) :=
    fve_B_depOn_seg m (fve_histBox ν 4 δ n)
  have hsum := (fve_B_sum_real p (E := fve_E ξ ε₁ n l) hdep (mul_nonneg hc₀.le hΛ) zero_le_one
    (fun X hX => ⟨by
      simpa only [mul_assoc] using
        h31'' n (le_of_max_le_right hn) l hl hodd _ (fve_B_seg_length m X) hX, by
      rw [one_mul, ← measureReal_def, ← measureReal_def]
      exact measureReal_mono Set.inter_subset_right⟩)).1
  have hlow' := hN n (le_of_max_le_left hn)
  have hσ := fve_B_sig_pos hδ0 hδ1
  have e : (3 / 5 * fve_B_sig δ) ^ (2 + 2 * GMS.coneMu p) =
      (3 / 5) ^ (2 + 2 * GMS.coneMu p) * fve_B_sig δ ^ (2 + 2 * GMS.coneMu p) :=
    Real.mul_rpow (by norm_num) hσ.le
  rw [e] at hlow'
  -- `μ(J>m ∩ (W ∪ Bad)) ≤ μ(W) + μ(Bad)`
  have hu : (mu p (fve_B_Jn m ∩ (fve_B_Wref ν δ n ∪ fve_B_Bad ν δ n))).toReal ≤
      (mu p (fve_B_Wref ν δ n)).toReal + (mu p (fve_B_Bad ν δ n)).toReal := by
    rw [← measureReal_def, ← measureReal_def, ← measureReal_def]
    exact (measureReal_mono Set.inter_subset_right).trans (measureReal_union_le _ _)
  have hE : (mu p (fve_E ξ ε₁ n l ∩ fve_B_Wref ν δ n)).toReal ≤ (mu p (fve_E ξ ε₁ n l)).toReal := by
    rw [← measureReal_def, ← measureReal_def]; exact measureReal_mono Set.inter_subset_left
  have h1 : (cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 2) * fve_B_sig δ ^ (2 + 2 * GMS.coneMu p) *
      (mu p (fve_B_Jn m)).toReal - (mu p (fve_B_Bad ν δ n)).toReal ≤
      (mu p (fve_B_Wref ν δ n)).toReal := by
    have : cl * ((3 / 5) ^ (2 + 2 * GMS.coneMu p) * fve_B_sig δ ^ (2 + 2 * GMS.coneMu p)) / 2 *
        (mu p (fve_B_Jn m)).toReal = (cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 2) *
        fve_B_sig δ ^ (2 + 2 * GMS.coneMu p) * (mu p (fve_B_Jn m)).toReal := by ring
    linarith
  calc c₀ * Λ * ((cl * (3 / 5) ^ (2 + 2 * GMS.coneMu p) / 2) *
          fve_B_sig δ ^ (2 + 2 * GMS.coneMu p) * (mu p (fve_B_Jn m)).toReal -
          (mu p (fve_B_Bad ν δ n)).toReal)
      ≤ c₀ * Λ * (mu p (fve_B_Wref ν δ n)).toReal :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hc₀.le hΛ)
    _ ≤ _ := hsum.trans hE

end FV
