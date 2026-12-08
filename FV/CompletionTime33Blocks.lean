import FV.CompletionTime33Aux

/-!
# FV chunk D2, result 33: block lemmas

* `fve_T_blocks_cB`: burger counts of the fresh word are at most the sum over consecutive blocks.
* `fve_T_consume`: on `E_n^l`, at least `M − l` type-`b` burgers of the fresh word survive.
* `fve_T_Bj_bound`: the short-record bound for one block with threshold `(M/8)(2/3)^{j+1}`.
* `fve_T_hist_step33`: per-history application of Proposition `lc-time-max`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- Burger counts of `X(−u_k, −N−1)` are at most the sum over the blocks `[−u_{j+1}, −u_j−1]`. -/
lemma fve_T_blocks_cB (X : Seq) (b : Burger) (N : ℕ) (u : ℕ → ℕ) (hu0 : u 0 = N)
    (hu : ∀ j, u j ≤ u (j + 1)) : ∀ k : ℕ,
    cB (reduce (Sheffield.segment X (-(u k : ℤ)) (-(N : ℤ) - 1))) b ≤
      ∑ j ∈ Finset.range k, cB (window X (-(u (j + 1) : ℤ)) (-(u j : ℤ) - 1)) b
  | 0 => by
    rw [hu0]
    have : Sheffield.segment X (-(N : ℤ)) (-(N : ℤ) - 1) = [] := by
      rw [Sheffield.Proved.segment_eq_range, show (-(N : ℤ) - 1 - -(N : ℤ) + 1).toNat = 0 by omega]
      rfl
    rw [this]; simp [reduce, Reduced.empty, cB]
  | k + 1 => by
    have hmono : ∀ j, N ≤ u j := by
      intro j; induction j with
      | zero => omega
      | succ j ih => exact ih.trans (hu j)
    have hs := Sheffield.Proved.segment_append X (-(u (k + 1) : ℤ)) (-(u k : ℤ) - 1)
      (-(N : ℤ) - 1) (by have := hu k; omega) (by have := hmono k; omega)
    rw [hs, show -(u k : ℤ) - 1 + 1 = -(u k : ℤ) by ring, Finset.sum_range_succ]
    have h1 := fve_T_cB_append (Sheffield.segment X (-(u (k + 1) : ℤ)) (-(u k : ℤ) - 1))
      (Sheffield.segment X (-(u k : ℤ)) (-(N : ℤ) - 1)) b
    have h2 := fve_T_blocks_cB X b N u hu0 hu k
    unfold window at *
    omega

/-- On `E_n^l`, the fresh word `X(−n, −N−1)` keeps at least `cO(R(x)) b − l` burgers of type `b`. -/
lemma fve_T_consume {X : Seq} {ξ ε₁ : ℝ} {n l N : ℕ} {x : List Sym} (hxN : x.length = N)
    (hNn : N ≤ n) (hE : X ∈ fve_E ξ ε₁ n l) (hX : X ∈ fve_S x) (b : Burger) :
    cO (reduce x) b ≤ cB (reduce (Sheffield.segment X (-(n : ℤ)) (-(N : ℤ) - 1))) b + l := by
  have hXx : Sheffield.segment X (-(N : ℤ)) (-1) = x := by
    have h := hX; simp only [fve_S, Set.mem_ofPred_eq, hxN] at h; exact h
  have hsplit := fve_T_seg_split X N n hNn
  have h1 := fve_T_cO_append (Sheffield.segment X (-(n : ℤ)) (-(N : ℤ) - 1))
    (Sheffield.segment X (-(N : ℤ)) (-1)) b
  rw [← hsplit, hXx] at h1
  have h2 : cO (reduce (Sheffield.segment X (-(n : ℤ)) (-1))) b ≤ l := by
    have hw : window X (-(n : ℤ)) (-1) = fve_target l := hE.2.1
    unfold window at hw
    rw [hw]
    cases b <;> simp [fve_target, cO, List.count_replicate]
  omega

/-- The short-record bound for block `j` (`j+1` in the paper's indexing). -/
lemma fve_T_Bj_bound {p : unitInterval} {a : ℝ} (ha : 0 < a)
    (hrec : ∀ b : Burger, ∀ m : ℕ, 1 ≤ m → ∀ t : ℕ,
      (mu p {X | m ≤ cB (window X (-(t : ℤ)) (-1)) b}).toReal ≤ Real.exp (-a * (m : ℝ) ^ 2 / t))
    (b : Burger) (M : ℕ) (hM : 1 ≤ M) (Δ : ℝ) (hΔ : 0 < Δ) (j A B : ℕ) (hAB : A ≤ B)
    (hlen0 : (0 : ℝ) < ((B - A : ℕ) : ℝ)) (hlen : ((B - A : ℕ) : ℝ) ≤ Δ / 4 ^ (j + 1) * 4) :
    (mu p {X | (M : ℝ) / 8 * (2 / 3) ^ (j + 1) ≤ cB (window X (-(B : ℤ)) (-(A : ℤ) - 1)) b}).toReal ≤
      Real.exp (-(a / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1)) := by
  set α := (M : ℝ) / 8 * (2 / 3) ^ (j + 1) with hα
  have hα0 : 0 < α := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [hα]; positivity
  set m := ⌈α⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
    rw [hm]; exact (Nat.ceil_pos.2 hα0).ne')
  have hsub : {X : Seq | α ≤ cB (window X (-(B : ℤ)) (-(A : ℤ) - 1)) b} ⊆
      {X | m ≤ cB (window X (-(B : ℤ)) (-(A : ℤ) - 1)) b} := fun X hX => Nat.ceil_le.2 hX
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    ((fve_T_block_record hrec b m hm1 A B hAB).trans (Real.exp_le_exp.2 ?_))
  -- `(a/256) (M²/Δ) (16/9)^{j+1} ≤ a m² / len`
  have hmα : α ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hα0.le (Nat.le_ceil _) 2
  set t := ((B - A : ℕ) : ℝ)
  have key : (a / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1) * t ≤ a * α ^ 2 := by
    have e : α ^ 2 = (M : ℝ) ^ 2 / 64 * (4 / 9) ^ (j + 1) := by
      rw [hα, mul_pow, ← pow_mul, show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, ← pow_mul]; ring
    have e2 : ((16 : ℝ) / 9) ^ (j + 1) = (4 / 9) ^ (j + 1) * 4 ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    have h4 : (0 : ℝ) < 4 ^ (j + 1) := by positivity
    have hX : 0 ≤ (M : ℝ) ^ 2 / Δ := by positivity
    have hq : 0 ≤ ((4 : ℝ) / 9) ^ (j + 1) := by positivity
    calc (a / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1) * t
        ≤ (a / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1) * (Δ / 4 ^ (j + 1) * 4) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = a * α ^ 2 := by rw [e, e2]; field_simp; ring
  have h5 : (a / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1) ≤ a * (m : ℝ) ^ 2 / t := by
    rw [le_div_iff₀ hlen0]; nlinarith
  have e6 : -a * (m : ℝ) ^ 2 / t = -(a * (m : ℝ) ^ 2 / t) := by ring
  have e7 : -(a / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1) =
      -((a / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1)) := by ring
  rw [e6, e7]; linarith

/-- Per-history application of Proposition `lc-time-max` at the end of a block. -/
lemma fve_T_hist_step33 {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₁ ρ₀ CF C32 : ℝ}
    {n l N r : ℕ} {x : List Sym}
    (H32 : ∀ z : List Sym, z.length ≤ n → (n : ℝ) ^ ρ₀ ≤ ((n - z.length : ℕ) : ℝ) →
      (reduce z).burgers = [] → (fve_f z : ℝ) ≤ (CF + 1) * (n : ℝ) ^ ν →
      (mu p (fve_E ξ ε₁ n l ∩ fve_S z)).toReal ≤
        C32 * fve_Lam p ψ₀ ξ n (n - z.length) * (mu p (fve_S z)).toReal)
    (hC32 : 0 < C32) (hΛ0 : 0 ≤ fve_Lam p ψ₀ ξ n r) (hN : x.length = N) (hxf : (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν)
    (hr1 : 1 ≤ r) (hrn : N + r ≤ n) (hρr : (n : ℝ) ^ ρ₀ ≤ r)
    (z : List Sym) (hzlen : z.length = n - r) (hzsub : fve_S z ⊆ fve_S x) :
    (mu p (fve_E ξ ε₁ n l ∩ (fve_T_badF ν n N)ᶜ ∩ fve_S z)).toReal ≤
      (C32 * fve_Lam p ψ₀ ξ n r) * (mu p (fve_S z)).toReal := by
  have hSz0 : 0 ≤ (mu p (fve_S z)).toReal := ENNReal.toReal_nonneg
  have hnr : n - z.length = r := by omega
  by_cases hne : fve_E ξ ε₁ n l ∩ (fve_T_badF ν n N)ᶜ ∩ fve_S z = ∅
  · rw [hne, measure_empty, ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg hC32.le hΛ0) hSz0
  obtain ⟨X, ⟨hXE, hXG⟩, hXz⟩ := Set.nonempty_iff_ne_empty.2 hne
  set Mi := n - r with hMidef
  have hNM : N ≤ Mi := by omega
  have hXz' : Sheffield.segment X (-(Mi : ℤ)) (-1) = z := by
    have h := hXz
    simp only [fve_S, Set.mem_ofPred_eq, hzlen] at h
    exact h
  have hXx : Sheffield.segment X (-(N : ℤ)) (-1) = x := by
    have h := hzsub hXz
    simp only [fve_S, Set.mem_ofPred_eq, hN] at h
    exact h
  have hJ : Jtime X = n := hXE.1
  have hbur : (reduce z).burgers = [] := by
    rw [← hXz']; exact fve_T_burgers_nil_of_lt_J (by omega)
  have hsplit2 := fve_T_seg_split X N Mi hNM
  have hflex : (fve_f z : ℝ) ≤ (CF + 1) * (n : ℝ) ^ ν := by
    have h1 := fve_T_cF_append (Sheffield.segment X (-(Mi : ℤ)) (-(N : ℤ) - 1))
      (Sheffield.segment X (-(N : ℤ)) (-1))
    rw [← hsplit2, hXz', hXx] at h1
    have h2 : (cF (window X (-(Mi : ℤ)) (-(N : ℤ) - 1)) : ℝ) ≤ (n : ℝ) ^ ν := by
      by_contra hc
      push Not at hc
      exact hXG ⟨Mi - N, by omega, by rwa [show N + (Mi - N) = Mi by omega]⟩
    have h3 : (fve_f z : ℝ) ≤ cF (window X (-(Mi : ℤ)) (-(N : ℤ) - 1)) + fve_f x := by
      exact_mod_cast h1
    linarith
  have H := H32 z (by omega) (by rw [hnr]; exact hρr) hbur hflex
  rw [hnr] at H
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (inter_subset_inter_left _ inter_subset_left))).trans H

end FV
