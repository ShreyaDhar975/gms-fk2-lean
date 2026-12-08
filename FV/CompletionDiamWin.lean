import FV.CompletionDiamAsym

/-!
# FV result 36: the approximate-window event (end of the proof of Lemma `lc-compact-buffer`)

Tex l.3677-3700. Let `y` be the fresh word between the history `x` (`|x| = m`, `R(x)` burger-free)
and the regularized history `z = R(yx) = X(−π̃,−1)` satisfying the `H_n(B)` box. Then the fresh
word `Y = θ^{−m}X` satisfies the GSII approximate-window event `E_{n',k',r}^{h',c'}` at the time
`π̃ − m`, with right time endpoint `n' = Δ + r²`, window width `k' = r² + K` (`K ≥ κL²`),
burger-count endpoints `h' = h(x) + F`, `c' = c(x) + F` (`F ≥ f(x)`, e.g. `F = ⌈Cn^ν⌉`) and
tolerance `r ≥ BL + max(F, (C+2)n^ν)` (`fve_D_window_event`). This is a deterministic
inclusion. The parameter conditions of GSII Prop. 4.4 for these values are checked in
`fve_D_window_params`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_D_window_hist {X : Seq} {x : List Sym} (hX : X ∈ fve_S x) :
    window X (-(x.length : ℤ)) (-1) = reduce x := by
  unfold window; rw [hX]

/-- **The approximate-window event** (deterministic inclusion, tex l.3677-3700). -/
lemma fve_D_window_event {ν ξ ε₁ C B : ℝ} {n σ K R F : ℕ} (X : Seq) (x : List Sym)
    (hX : X ∈ fve_S x) (hx : (reduce x).burgers = []) (hfx : (fve_f x : ℝ) ≤ F)
    (hw : fve_Hbox ν ξ ε₁ C B n (segment X (-(σ : ℤ)) (-1))) (hσn : σ < n)
    (hK : (fve_L ξ n : ℝ) ^ 2 / ε₁ ≤ K) (hKΔ : K + 1 ≤ n - x.length)
    (hR1 : B * fve_L ξ n + F ≤ R) (hR2 : B * fve_L ξ n + (C + 2) * (n : ℝ) ^ ν ≤ R) :
    x.length < σ ∧ n ≤ σ + K ∧
      cEv (n - x.length + R ^ 2) (R ^ 2 + K) R (fve_h x + F) (fve_c x + F)
        (ep5R_sh x.length X) (σ - x.length) := by
  set m := x.length
  obtain ⟨hzb, -, hhz, -, hcz, -, hfz, -, htime⟩ := hw
  have hlen : (segment X (-(σ : ℤ)) (-1)).length = σ := fvd_R_segment_length X σ
  rw [hlen] at htime
  have hz : reduce (segment X (-(σ : ℤ)) (-1)) = window X (-(σ : ℤ)) (-1) := rfl
  have ht : window X (-(m : ℤ)) (-1) = reduce x := fve_D_window_hist hX
  have hσK : n ≤ σ + K := by
    have : (n : ℝ) ≤ σ + K := by linarith
    exact_mod_cast this
  have hmσ : m < σ := by omega
  refine ⟨hmσ, hσK, ?_⟩
  unfold fve_h fve_c fve_f at *
  rw [hz] at hzb hhz hcz hfz
  rw [← ht] at hx hfx
  have hfxN : cF (window X (-(m : ℤ)) (-1)) ≤ F := by exact_mod_cast hfx
  have hhzN : cO (window X (-(σ : ℤ)) (-1)) .H + F ≤ R := by
    have : (cO (window X (-(σ : ℤ)) (-1)) .H : ℝ) + F ≤ R := by linarith
    exact_mod_cast this
  have hczN : cO (window X (-(σ : ℤ)) (-1)) .C + F ≤ R := by
    have : (cO (window X (-(σ : ℤ)) (-1)) .C : ℝ) + F ≤ R := by linarith
    exact_mod_cast this
  have hOH : cO (window X (-(σ : ℤ)) (-1)) .H + cF (window X (-(σ : ℤ)) (-1)) ≤ R := by
    have : (cO (window X (-(σ : ℤ)) (-1)) .H : ℝ) + cF (window X (-(σ : ℤ)) (-1)) ≤ R := by
      linarith
    exact_mod_cast this
  have hOC : cO (window X (-(σ : ℤ)) (-1)) .C + cF (window X (-(σ : ℤ)) (-1)) ≤ R := by
    have : (cO (window X (-(σ : ℤ)) (-1)) .C : ℝ) + cF (window X (-(σ : ℤ)) (-1)) ≤ R := by
      linarith
    exact_mod_cast this
  have := fve_D_cEv_fresh X (n' := n - m + R ^ 2) (k' := R ^ 2 + K) (R := R)
    (h' := cO (window X (-(m : ℤ)) (-1)) .H + F) (c' := cO (window X (-(m : ℤ)) (-1)) .C + F)
    hmσ.le hx hzb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hOH hOC
  rwa [ht] at this

end FV
