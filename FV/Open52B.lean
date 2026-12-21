import FV.Open52BDefs
import FV.Open52BNull
import FV.Open52BNullMarg
import FV.Open52B18

/-!
# FV §14–15: the combined continuation asymptotics (`fvf_Core52`, U7 + Lemma 50) — top file

Source: `source/finite_volume_proof_reviewed.tex` l.4952–5110.

**Theorem `fvqb_CAT`.** Under the premises of `fvf_bulk_local_weight` (`Imported.SheffieldCoupling`,
`Imported.LevelCross`, `Imported.HitJointLaw`, `Imported.DoneyLLT`,
`Imported.FirstPassageBridgePrefix`, `Imported.Blumenthal01Fin4`), `fve_Prem` (for eq.
`bulk-fresh-F`), the regularity hypothesis `fvq_HypGcont`, and four null-set facts of
correlated Brownian motion `fvqb_HypNullMin`, `fvqb_HypNullCross`, `fvqb_HypNullHitVal`,
`fvqb_HypNullLocMin` (`FV/Open52BNull.lean`; the fifth, `fvqb_HypNullMarg`, is proved in
`FV/Open52BNullMarg.lean`), the corrected statement
`fvqb_StmtCAT2` holds (`FV/Open52BDefs.lean`; both `fvq_StmtCAT` and the first correction
`fvqb_StmtCAT` are false, see the docstring there).

Proof (files `FV/Open52B1.lean` … `FV/Open52B18.lean`):
1. *Resolution error* (`fvqb_bp_P2`): on `A_N^ℓ` the frozen backwards path is within
   `(N^ν + 1)/√N` of the frozen interpolated typed path `wint P2`, a function of `X_{-ρ} ⋯ X_{-1}`.
2. *Tower property at `ρ`* (`fvqb_tower`, `fvqb_fibre`) and eq. `bulk-local-weight` on each
   history cylinder, then conditioning on the prefix (`fvqb_cond_integral`):
   `|LHS_k - E_μ[Φ(θ_k, wint P2(x_k·X')) K̂(x_k·X')]| ≤ E_μ[osc_k K̂] + 3Cε`
   (`fvqb_discrete_bound`, `fvqb_disc_ev`).
3. *Sheffield's coupling* (`fvqb_walk_approx`, `fvqb_D_cat`, `fvqb_DH_of_coupling`): the fresh word is
   `X_{N_k}` with `N^{-1/2}(-D) → Z_B(-·)` uniformly; on the fresh budget event
   (`fvqb_bad_tendsto`, eq. `bulk-fresh-F`) the hypotheses `fvqb_DH` hold.
4. *Deterministic convergence* (`fvqb_conv_pos`, `fvqb_conv_neg`, `fvqb_integrand_tendsto`):
   under the non-degeneracy facts the shield event `fvqb_SH` holds eventually iff the limit path
   is in `fvq_Gb`, with `ρ/N → T`, `C_ρ/√N → V(T)`, and the kernel is continuous there.
5. *Law identification and dominated convergence* (`fvqb_limit`): the limit path is
   `z + Ẑ(· - (1-t))` with `Ẑ = fvo_rev 0 Z_B` a correlated Brownian motion
   (`fvw_isCorrBM_rev`), whose law is that of `Z` (`fvn_corrBM_map`); the limit functional is
   Borel on `PathL` (`fvqb_meas_wt`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

set_option maxHeartbeats 2000000 in
/-- **The combined continuation asymptotics (corrected statement `fvqb_StmtCAT2`).** -/
theorem fvqb_CAT (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    (hFP : Imported.FirstPassageBridgePrefix) (hBlu : Imported.Blumenthal01Fin4)
    (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hMin : fvqb_HypNullMin p) (hCross : fvqb_HypNullCross p)
    (hHit : fvqb_HypNullHitVal p) (hLoc : fvqb_HypNullLocMin p)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z)
    {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {W : Fin 4 → NNReal → Ω₂ → ℝ} (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) (hgcont : fvq_HypGcont p P₂ W) :
    fvqb_StmtCAT2 p P' Z P₂ W := by
  intro t R b α ν ht1 ht2 hR hb hb1 hα hαR hν1 hν2 Θ _ Φ hΦ hCex hdep N x ℓ θ θ₀ z y hN hθ hx
    hGpre hFpre hz hz1 hz2 hℓ hy1 hy2 hpar
  obtain ⟨C, hC⟩ := hCex
  have hreg := hgcont α b hα hb
  have hvan : ∀ a s v : ℝ, 0 < s → a < v → fvb_gcut p P₂ W a (s, v) = 0 :=
    fun a s v hs hav => fvf_w_gcut_van hW p hs hav
  have hLW := fvf_bulk_local_weight hSC hLC hHJ hDoney hFP hBlu hp0 hp1 P₂ W hW hWind
    (R := R) (ν := ν) hα hb ht1.le hν2 hreg
  obtain ⟨hMk, hRk⟩ := fvqb_limit hSC hP (fvqb_nullMarg p) hMin hCross hHit hLoc hp0 hp1 hZ hreg hvan
    (R := R) ht1 ht2 hα hb hν1 hν2 hΦ hC hdep hN hθ hx hGpre hFpre hz hz1 hz2 hℓ hy2
  obtain ⟨M, hM⟩ := hreg.1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC θ₀ 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / (4 * (3 * C + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  have h3C : 3 * C * ε' ≤ ε / 4 := by
    rw [hε'def, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  filter_upwards [fvqb_disc_ev hp0 (by linarith) hLW hM hvan ht1 ht2 hα hb hΦ hC hdep hN hx hℓ hy2
      hpar ε' hε', Metric.tendsto_nhds.1 hMk (ε / 4) (by linarith),
      Metric.tendsto_nhds.1 hRk (ε / 4) (by linarith)] with k h1 h2 h3
  rw [Real.dist_eq] at h2 h3 ⊢
  rw [sub_zero] at h3
  have := (abs_sub_le _ _ _).trans (add_le_add h1 h2.le)
  have h3' := (le_abs_self _).trans h3.le
  linarith

end FV
