import FV.Open52AB6

/-!
# FV §15: the bridge identity `fvq_StmtBridge`

**Theorem `fvqa_bridge`.** For `0 < p < 1/2`, under the premises `Imported.WedgeKernelCK`
(positivity and Chapman–Kolmogorov of the wedge kernel series) and
`Imported.WedgeKernelPolar` (the one-time killed density of correlated Brownian motion in the
quadrant), the bridge identity `fvq_StmtBridge p hp0 hp1` holds.

Proof (no further premises; the simple Markov property is proved from Mathlib's weak Markov
property `IsPreBrownianReal.indepFun_shift`, `FV/Open52AB1.lean`):
1. Markov at `s₁` (`fvqa_markov_int`, time `s₁ - r₀` for `Z`): `Ψ₁(X)` is a function of the
   path stopped at `s₁ - r₀`, the rest a function of `X(s₁)` and the increments after it.
2. `fvqa_claimC`: from any starting point `y` at time `s₁`, the conditional expectation of the
   rest vanishes: Markov at `s₂` replaces `Ψ₂` by a bounded measurable function of `X(s₂)`, and
   the bridge identity from a fixed start (`fvqa_D_real`) follows from the multi-time killed
   density (`fvqa_multi`, induction with Markov + `Imported.WedgeKernelPolar`) and the
   definition of the killed bridge density.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- **The bridge identity for Brownian motion with exterior functionals** (`fvq_StmtBridge`). -/
theorem fvqa_bridge (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    fvq_StmtBridge p hp0 hp1 := by
  intro Ω _ P _ Z hZ z s₀ r₀ s₁ s₂ j ρ hr₀ hr₀s₁ hρ h1 h2 F hF ⟨CF, hCF⟩ h hh ⟨Ch, hCh⟩
    Ψ₁ Ψ₂ hΨ₁ hΨ₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hloc₁ hloc₂
  set u₁ := s₁ - r₀ with hu₁
  have hu₁0 : 0 ≤ u₁ := by linarith
  have hXm := fvqa_measurable_X
  set A := fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h
  have hAm : Measurable A := fvqa_A_measurable hp0 hp1 s₀ ρ s₁ s₂ hF hh
  have hAb := fvqa_A_bound hp0 hp1 hCK s₀ hρ h1 h2 hCF hCh
  have hA0 : 0 ≤ (CF + CF) * Ch := (abs_nonneg _).trans (hAb 0)
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hs : s₁ ≤ s₂ := by have := hρ.monotone (Fin.zero_le (Fin.last j)); linarith
  -- the integrand is `Ψ₁(X) · A(X) · Ψ₂(X)`
  have hint : ∀ ω, Ψ₁ (fvq_X z r₀ (Z ω)) *
      (fvq_stayS s₀ s₁ s₂).indicator 1 (fvq_X z r₀ (Z ω)) *
      (F (fun i => fvq_X z r₀ (Z ω) (ρ i)) -
        fvq_KS p hp0 hp1 s₀ ρ s₁ s₂ F (fvq_X z r₀ (Z ω) s₁) (fvq_X z r₀ (Z ω) s₂)) *
      h (fvq_X z r₀ (Z ω) s₁, fvq_X z r₀ (Z ω) s₂) * Ψ₂ (fvq_X z r₀ (Z ω)) =
      Ψ₁ (fvq_X z r₀ (Z ω)) * (A (fvq_X z r₀ (Z ω)) * Ψ₂ (fvq_X z r₀ (Z ω))) := by
    intro ω; simp only [A, fvqa_A]; ring
  simp_rw [hint]
  -- the Markov functional at `u₁`
  set K : PathL × PathL → ℝ := fun sw =>
    Ψ₁ (fvq_X z r₀ sw.1) * (A (fvq_X (z + sw.1 u₁) s₁ sw.2) * Ψ₂ (fvq_X (z + sw.1 u₁) s₁ sw.2))
  have hK : Measurable K := by
    have hY : Measurable fun sw : PathL × PathL => fvq_X (z + sw.1 u₁) s₁ sw.2 :=
      (hXm s₁).comp ((measurable_const.add ((ContinuousMap.measurable_eval u₁).comp
        measurable_fst)).prodMk measurable_snd)
    exact (hΨ₁.comp ((hXm r₀).comp (measurable_const.prodMk measurable_fst))).mul
      ((hAm.comp hY).mul (hΨ₂.comp hY))
  have hKb : ∃ C, ∀ q, |K q| ≤ C := ⟨C₁ * ((CF + CF) * Ch * C₂), fun q => by
    simp only [K, abs_mul]
    have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
    exact mul_le_mul (hC₁ _) (mul_le_mul (hAb _) (hC₂ _) (abs_nonneg _) hA0)
      (by positivity) hC₁0⟩
  have hpt : ∀ ω, Ψ₁ (fvq_X z r₀ (Z ω)) * (A (fvq_X z r₀ (Z ω)) * Ψ₂ (fvq_X z r₀ (Z ω))) =
      K (stopR u₁ (Z ω), shiftR u₁ (Z ω)) := by
    intro ω
    have e1 : Ψ₁ (fvq_X z r₀ (Z ω)) = Ψ₁ (fvq_X z r₀ (stopR u₁ (Z ω))) :=
      hloc₁ _ _ fun r hr => by
        rw [fvqa_X_apply, fvqa_X_apply, stopR_apply, min_eq_left (by linarith)]
    have hfut : ∀ r, s₁ ≤ r → fvq_X z r₀ (Z ω) r =
        fvq_X (z + stopR u₁ (Z ω) u₁) s₁ (shiftR u₁ (Z ω)) r := fun r hr => by
      rw [fvqa_X_apply, fvqa_X_apply, stopR_apply, min_self, shiftR_apply,
        max_eq_left (by linarith), show u₁ + (r - s₁) = r - r₀ by simp only [u₁]; ring]
      abel
    have e2 : A (fvq_X z r₀ (Z ω)) = A (fvq_X (z + stopR u₁ (Z ω) u₁) s₁ (shiftR u₁ (Z ω))) :=
      fvqa_A_local hp0 hp1 s₀ hρ h1 h2 F h fun r hr => hfut r hr.1
    have e3 : Ψ₂ (fvq_X z r₀ (Z ω)) =
        Ψ₂ (fvq_X (z + stopR u₁ (Z ω) u₁) s₁ (shiftR u₁ (Z ω))) :=
      hloc₂ _ _ fun r hr => hfut r (hs.trans hr)
    rw [e1, e2, e3]
  simp_rw [hpt]
  rw [fvqa_markov_int hZ hu₁0 K hK hKb]
  -- the inner expectation vanishes (Claim C for `W = shiftR u₁ Z`)
  have hW : IsCorrBM P p (fun ω => shiftR u₁ (Z ω)) := fva9_isCorrBM_shift hZ hu₁0
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
  simp only [K, Pi.zero_apply]
  rw [integral_const_mul]
  have hC := fvqa_claimC hp0 hp1 hCK hWKP P hW s₀ hρ h1 h2 hF hCF hh hCh hΨ₂ hC₂ hloc₂
    (z + stopR u₁ (Z ω) u₁)
  simp only [A] at hC ⊢
  rw [hC, mul_zero]

end FV
