import FV.CompletionUtil

/-!
# FV §14, eq. `bulk-fresh-F` (l.4998–5008)

`P[max_{j ≤ N} N_F(R(w_j)) > N^ν] = O_A(N^{-A})` for `ν ∈ (1-μ, 1/2)`. The fresh segment
`w_j` is realized as `X(-j,-1) = window X (-j) (-1)` under `mu p` (only marginal laws are used,
so the bound is trivially uniform in the fixed prefix `x`). This is `fve_FewF p ν`, proved in
`FV/CompletionUtil.lean` (`fve_fewF`) from the GMSI few-`F` bound and a union bound.
-/

open Sheffield MeasureTheory

namespace FV

/-- **eq. `bulk-fresh-F`.** -/
theorem fvf_bulk_fresh_F (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {ν : ℝ} (hν1 : 1 - GMS.coneMu p < ν) (hν2 : ν < 1 / 2) :
    ∀ A : ℝ, ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (mu p {X | ∃ j : ℕ, j ≤ N ∧ (N : ℝ) ^ ν <
        GMS.XA.cF (window X (-(j : ℤ)) (-1))}).toReal ≤ C * (N : ℝ) ^ (-A) :=
  fve_fewF hP (ξ := ν + 1 / 2) (ε₀ := 1) (ε₁ := 1)
    ⟨hp0, hp1, hν1, hν2, by linarith, by linarith, one_pos, one_pos⟩

end FV
