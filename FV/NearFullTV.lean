import FV.NearFullH

/-!
# FV Lemma 11: total-variation convergence of `q↑_t(x, ·)` to the entrance density

`fvn_tv`: if `x → 0` in `W` (any direction) and `t' → t > 0`, then
`∫_W |q↑_{t'}(x, y) − k_t(y)| dy → 0` (tex l.1047–1053: Lemma 1 and Scheffé's lemma).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

lemma fvn_qup_aesm (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (t : ℝ) (ht : 0 < t) (x : ℝ × ℝ)
    (hx : 0 ≤ x.1) :
    AEStronglyMeasurable (fun q : ℝ × ℝ => fvn_qupP ω t x q * q.1) (fva2e_polar ω) := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have h := fva2e_qpol_aesm ω t x.1 x.2 hL1.le ht hx
  have e : (fun q : ℝ × ℝ => fvn_qupP ω t x q * q.1) = fun q =>
      fva_qpol ω t q.1 q.2 x.1 x.2 * (fva_hpol ω q.1 q.2 / fva_hpol ω x.1 x.2 * q.1) := by
    funext q; simp only [fvn_qupP]; rw [fva2b_qpol_symm]; ring
  rw [e]
  refine h.mul (Measurable.aestronglyMeasurable ?_)
  unfold fva_hpol; fun_prop

/-- **Total-variation convergence** `q↑_{t'}(x, ·) → k_t` as `x → 0` in `W`, `t' → t`. -/
theorem fvn_tv (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {t : ℝ} (ht : 0 < t) {α : Type*} {G : Filter α} [G.IsCountablyGenerated]
    (s : α → ℝ) (X : α → ℝ × ℝ) (hs : Tendsto s G (𝓝 t))
    (hX : ∀ᶠ a in G, X a ∈ fva2i_W ω) (hX1 : Tendsto (fun a => (X a).1) G (𝓝 0)) :
    Tendsto (fun a => ∫ q, |fvn_qupP ω (s a) (X a) q * q.1 - fvn_k ω t q * q.1| ∂(fva2e_polar ω))
      G (𝓝 0) := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hpos := (hCK ω hω1 hω2).1
  have hae := fva2e_polar_ae ω
  have hspos : ∀ᶠ a in G, 0 < s a := hs.eventually (lt_mem_nhds ht)
  have hF0 : ∀ᶠ a in G, ∀ᵐ q ∂(fva2e_polar ω), 0 ≤ fvn_qupP ω (s a) (X a) q * q.1 := by
    filter_upwards [hX, hspos] with a hXa hsa
    filter_upwards [hae] with q hq
    have h1 := hpos (s a) hsa (X a) q hXa hq
    have h2 := fva2b_hpol_pos ω hω1 hω2 _ _ hq.1 hq.2
    have h3 := fva2b_hpol_pos ω hω1 hω2 _ _ hXa.1 hXa.2
    have h4 : 0 < q.1 := hq.1
    simp only [fvn_qupP]; positivity
  have hmass : ∀ᶠ a in G, ∫⁻ q, ENNReal.ofReal (fvn_qupP ω (s a) (X a) q * q.1) ∂(fva2e_polar ω) = 1 := by
    filter_upwards [hX, hspos] with a hXa hsa
    exact fvn_qup_mass hCK ω hω1 hω2 _ hsa _ hXa
  have hFi : ∀ᶠ a in G, Integrable (fun q => fvn_qupP ω (s a) (X a) q * q.1) (fva2e_polar ω) := by
    filter_upwards [hX, hspos, hF0, hmass] with a hXa hsa h0 hm
    refine ⟨fvn_qup_aesm ω hω1 hω2 _ hsa _ hXa.1.le, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, hm]
    exact ENNReal.one_lt_top
  have hk1 := fvn_k_mass ω hω1 hω2 t ht
  have hfi : Integrable (fun q : ℝ × ℝ => fvn_k ω t q * q.1) (fva2e_polar ω) :=
    Integrable.of_integral_ne_zero (by rw [hk1]; exact one_ne_zero)
  refine fva2b_scheffe hFi hF0 ?_ hfi ?_
  · filter_upwards [hFi, hF0, hmass] with a hi h0 hm
    rw [hk1, integral_eq_lintegral_of_nonneg_ae h0 hi.aestronglyMeasurable, hm, ENNReal.toReal_one]
  · filter_upwards [hae] with q hq
    have hq1 : 0 < q.1 := hq.1
    have hhq := fva2b_hpol_pos ω hω1 hω2 _ _ hq.1 hq.2
    have hlim := fva2b_norm_tendsto ω hω1 hω2 s (fun a => (X a).1) (fun a => (X a).2)
      (fun _ => q.1) (fun _ => q.2) t 0 q.1 ht
      (hX.mono fun a h => ⟨h.1, hq1, h.2, hq.2⟩) hs hX1 tendsto_const_nhds
      (by simpa using hX1.mul_const q.1)
    have := hlim.mul_const (fva_hpol ω q.1 q.2 ^ 2 * q.1)
    refine (this.congr' ?_).trans_eq ?_  -- rewrite both sides
    · filter_upwards [hX] with a hXa
      have h3 := fva2b_hpol_pos ω hω1 hω2 _ _ hXa.1 hXa.2
      simp only [fvn_qupP]
      field_simp
    · simp only [fvn_k, fva2e_g]
      ring_nf

end FV
