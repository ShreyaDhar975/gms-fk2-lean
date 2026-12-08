import FV.CompletionDiamCorner

/-!
# FV result 36: the deterministic inclusions of the proof of Proposition `lc-final-diameter`

Tex l.3713-3756. Write `σ = π̃`, `m = |x|`, `G` the strip event (all increments in the final strip
`[n−K, n]` have reduced length `≤ S`).

* `fve_D_incl_good`: on `H_n(B) ∩ G`, if the maximum of `|X(−j,−m−1)|` over `m ≤ j ≤ σ` is
  `≤ T`, then the maximum over `m ≤ j ≤ n` is `≤ T + S` (the increments after `σ` lie in the final
  strip; subadditivity).
* `fve_D_incl_bad`: on `H_n(B) ∩ G`, if the maximum over `m ≤ j ≤ σ` exceeds `T ≥ A√n' + S`, then
  the fresh word realizes the approximate-window event but violates the GSII regularity bound
  `A√n'` before its first witness `T_*` (the increments between `T_*` and `σ − m` lie in the final
  strip).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_D_incl_good {ν ξ ε₁ C B : ℝ} {n K F R : ℕ} {T S : ℝ} (x : List Sym)
    (hx : (reduce x).burgers = []) (hfx : (fve_f x : ℝ) ≤ F)
    (hK : (fve_L ξ n : ℝ) ^ 2 / ε₁ ≤ K) (hKΔ : K + 1 ≤ n - x.length)
    (hR1 : B * fve_L ξ n + F ≤ R) (hR2 : B * fve_L ξ n + (C + 2) * (n : ℝ) ^ ν ≤ R)
    (πt : Seq → ℕ) (X : Seq) (hX : X ∈ fve_S x) (hσn : πt X < n)
    (hw : fve_Hbox ν ξ ε₁ C B n (segment X (-(πt X : ℤ)) (-1)))
    (hG : X ∈ fve_D_strip (n - K) n S)
    (hnot : ∀ j, x.length ≤ j → j ≤ πt X →
      ((window X (-(j : ℤ)) (-(x.length : ℤ) - 1)).length : ℝ) ≤ T) :
    ∀ j : ℕ, x.length ≤ j → j ≤ n →
      ((window X (-(j : ℤ)) (-(x.length : ℤ) - 1)).length : ℝ) ≤ T + S := by
  obtain ⟨hmσ, hσK, -⟩ := fve_D_window_event (R := R) X x hX hx hfx hw hσn hK hKΔ hR1 hR2
  intro j hj hjn
  have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg _) (hnot _ le_rfl hmσ.le)
  by_cases hjσ : j ≤ πt X
  · have := hnot j hj hjσ
    have hS : 0 ≤ S := by
      by_cases hK0 : n - K < n
      · exact le_trans (Nat.cast_nonneg _) (hG (n - K) n le_rfl hK0 le_rfl)
      · omega
    linarith
  · push Not at hjσ
    have hsplit := fve_D_split_len X hmσ.le hjσ.le
    have h1 := hG (πt X) j (by omega) hjσ hjn
    have h2 := hnot (πt X) hmσ.le le_rfl
    have : ((window X (-(j : ℤ)) (-(x.length : ℤ) - 1)).length : ℝ) ≤
        ((window X (-(j : ℤ)) (-(πt X : ℤ) - 1)).length : ℝ) +
          ((window X (-(πt X : ℤ)) (-(x.length : ℤ) - 1)).length : ℝ) := by exact_mod_cast hsplit
    linarith

lemma fve_D_incl_bad {ν ξ ε₁ C B : ℝ} {n K F R : ℕ} {T S Ac : ℝ} (x : List Sym)
    (hx : (reduce x).burgers = []) (hfx : (fve_f x : ℝ) ≤ F)
    (hK : (fve_L ξ n : ℝ) ^ 2 / ε₁ ≤ K) (hKΔ : K + 1 ≤ n - x.length)
    (hR1 : B * fve_L ξ n + F ≤ R) (hR2 : B * fve_L ξ n + (C + 2) * (n : ℝ) ^ ν ≤ R)
    (hT : Ac * √((n - x.length + R ^ 2 : ℕ) : ℝ) + S ≤ T)
    (πt : Seq → ℕ) (X : Seq) (hX : X ∈ fve_S x) (hσn : πt X < n)
    (hw : fve_Hbox ν ξ ε₁ C B n (segment X (-(πt X : ℤ)) (-1)))
    (hG : X ∈ fve_D_strip (n - K) n S)
    (hbad : ∃ j, x.length ≤ j ∧ j ≤ πt X ∧
      T < ((window X (-(j : ℤ)) (-(x.length : ℤ) - 1)).length : ℝ)) :
    ep5R_sh x.length X ∈ cornerE (n - x.length + R ^ 2) (R ^ 2 + K) R (fve_h x + F) (fve_c x + F) \
      fve_D_Reg (n - x.length + R ^ 2) (R ^ 2 + K) R (fve_h x + F) (fve_c x + F) Ac := by
  set m := x.length
  obtain ⟨hmσ, hσK, hcEv⟩ := fve_D_window_event (R := R) X x hX hx hfx hw hσn hK hKΔ hR1 hR2
  set Y := ep5R_sh m X
  set n' := n - m + R ^ 2
  set k' := R ^ 2 + K
  have hex : ∃ j, cEv n' k' R (fve_h x + F) (fve_c x + F) Y j := ⟨_, hcEv⟩
  refine ⟨hex, fun hReg => ?_⟩
  obtain ⟨j, hj, hjσ, hlt⟩ := hbad
  set Ts := cornerJ n' k' R (fve_h x + F) (fve_c x + F) Y
  have hTs : Ts = Nat.find hex := by simp only [Ts, cornerJ, hex, ↓reduceDIte]
  have hTsσ : Ts ≤ πt X - m := by rw [hTs]; exact Nat.find_min' hex hcEv
  have hTspec : cEv n' k' R (fve_h x + F) (fve_c x + F) Y Ts := by rw [hTs]; exact Nat.find_spec hex
  have hTs1 : 1 ≤ Ts := hTspec.1
  have hTslo : n' - k' ≤ Ts := hTspec.2.1
  have hS : 0 ≤ S := by
    by_cases hK0 : n - K < n
    · exact le_trans (Nat.cast_nonneg _) (hG (n - K) n le_rfl hK0 le_rfl)
    · omega
  have hsq : 0 ≤ Ac * √(n' : ℝ) := by
    have := hReg 1 le_rfl hTs1; exact le_trans (Nat.cast_nonneg _) this
  -- the regularity bound transferred to `X`
  have hY : ∀ i, 1 ≤ i → i ≤ Ts →
      ((window X (-((m + i : ℕ) : ℤ)) (-(m : ℤ) - 1)).length : ℝ) ≤ Ac * √(n' : ℝ) := by
    intro i hi1 hi2
    rw [← fve_D_window_sh]; exact hReg i hi1 hi2
  by_cases hjT : j - m ≤ Ts
  · rcases Nat.eq_zero_or_pos (j - m) with h0 | h0
    · have hjm : j = m := by omega
      rw [hjm, fve_D_window_self] at hlt
      have : (0 : ℝ) ≤ T := by linarith
      push_cast at hlt; linarith
    · have := hY (j - m) h0 hjT
      rw [show m + (j - m) = j by omega] at this
      linarith
  · push Not at hjT
    have hs1 : m ≤ m + Ts := by omega
    have hs2 : m + Ts ≤ j := by omega
    have hsplit := fve_D_split_len X hs1 hs2
    have h1 := hG (m + Ts) j (by omega) (by omega) (by omega)
    have h2 := hY Ts hTs1 le_rfl
    have : ((window X (-(j : ℤ)) (-(m : ℤ) - 1)).length : ℝ) ≤
        ((window X (-(j : ℤ)) (-((m + Ts : ℕ) : ℤ) - 1)).length : ℝ) +
          ((window X (-((m + Ts : ℕ) : ℤ)) (-(m : ℤ) - 1)).length : ℝ) := by exact_mod_cast hsplit
    linarith

end FV
