import FV.Open52B16

/-!
# FV §14–15 (`fvqb_CAT`), part 17: the passage to the limit in Sheffield's coupling

`fvqb_limit`: for the conditioned integrands of `fvqb_discrete_bound`,
`E_μ[Φ(θ_k, wint P2(x_k · X')) K̂(x_k · X')] → Λ(z, y; Φ(θ₀, win ·))` and
`E_μ[osc_k(wint P2(x_k · X')) K̂(x_k · X')] → 0`.
Proof: realize `X' = X_{N_k}` in the coupling (`Imported.SheffieldCoupling`); off the fresh budget
event (probability `→ 0`, `fvqb_bad_tendsto`) replace the integrand by its limit; on it, every
subsequence converges pointwise a.s. (`fvqb_DH_of_coupling`, `fvqb_integrand_tendsto`, with the
non-degeneracy facts `fvqb_ND_ae`); dominated convergence; the limit is identified through the
law of the reversed increment process `fvo_rev 0 Z_B` (`fvw_isCorrBM_rev`, `fvqb_law`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

set_option maxHeartbeats 8000000 in
theorem fvqb_limit (hSC : Imported.SheffieldCoupling) (hP : fve_Prem) {p : unitInterval}
    (hMarg : fvqb_HypNullMarg p) (hMin : fvqb_HypNullMin p) (hCross : fvqb_HypNullCross p)
    (hHit : fvqb_HypNullHitVal p) (hLoc : fvqb_HypNullLocMin p)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → PathL} (hZ : IsCorrBM P' p Z)
    {G : ℝ → ℝ × ℝ → ℝ} {t R b α ν : ℝ}
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0)
    (ht1 : 1 / 2 < t) (ht2 : t < 1) (hα : 0 < α) (hb : 0 < b)
    (hν1 : 1 - GMS.coneMu p < ν) (hν2 : ν < 1 / 2)
    {Θ : Type} [TopologicalSpace Θ] {Φ : Θ → PathL → ℝ}
    (hΦ : Continuous (fun q : Θ × PathL => Φ q.1 q.2)) {C : ℝ} (hC : ∀ θ f, |Φ θ f| ≤ C)
    (hdep : ∀ θ (f f' : PathL), (∀ r ≤ t, f r = f' r) → Φ θ f = Φ θ f')
    {N : ℕ → ℕ} {x : ℕ → List Sym} {ℓ : ℕ → ℕ} {θ : ℕ → Θ} {θ₀ : Θ} {z : ℝ × ℝ} {y : ℝ}
    (hN : Tendsto N atTop atTop) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hx : ∀ k, (x k).length = fvq_j0 (N k) t)
    (hGpre : ∀ k, ∀ X ∈ fvf_cyl (fvq_j0 (N k) t) (x k), X ∈ fvq_Gpre (N k) t b α ν)
    (hFpre : ∀ k, ∀ X ∈ fvf_cyl (fvq_j0 (N k) t) (x k), ∀ j ≤ fvq_j0 (N k) t,
      (fvf_F X j : ℝ) ≤ (N k : ℝ) ^ ν / 2)
    (hz : Tendsto (fun k => ((fvq_h (x k) : ℝ) / Real.sqrt (N k),
      (fvq_c (x k) : ℝ) / Real.sqrt (N k))) atTop (𝓝 z))
    (hz1 : 2 * Real.sqrt α < z.1) (hz2 : 0 < z.2)
    (hℓ : Tendsto (fun k => (ℓ k : ℝ) / Real.sqrt (N k)) atTop (𝓝 y)) (hy2 : y < b⁻¹) :
    Tendsto (fun k => ∫ X', Φ (θ k) (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X'))) *
        fvqb_Khat G (N k) (ℓ k) t R b α ν (fvqb_cat (x k) X') ∂(mu p)) atTop
      (𝓝 (fvq_Lam P' Z G t R b α z y (fun f => Φ θ₀ (fvq_win (1 - t) f)))) ∧
    Tendsto (fun k => ∫ X', fvqb_osc (Φ (θ k)) (((N k : ℝ) ^ ν + 1) / Real.sqrt (N k))
        (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X'))) *
        fvqb_Khat G (N k) (ℓ k) t R b α ν (fvqb_cat (x k) X') ∂(mu p)) atTop (𝓝 0) := by
  obtain ⟨Cp⟩ := hSC p hp0 hp1
  obtain ⟨Zv, hZvm, hZv⟩ := fvw_ZB_version (P := Cp.P) Cp.hB p
  set Zt : Cp.Ω → PathL := fun ω => fvo_rev 0 (Zv ω) with hZtdef
  have hZt : IsCorrBM Cp.P p Zt := fvw_isCorrBM_rev Cp.hB Cp.hind hp1 hZvm hZv 0
  have hp1' : (p : ℝ) < 1 := by linarith
  -- integrands
  set gk : ℕ → Seq → ℝ := fun k X' =>
    Φ (θ k) (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X'))) *
      fvqb_Khat G (N k) (ℓ k) t R b α ν (fvqb_cat (x k) X') with hgkdef
  set ok : ℕ → Seq → ℝ := fun k X' =>
    fvqb_osc (Φ (θ k)) (((N k : ℝ) ^ ν + 1) / Real.sqrt (N k))
      (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X'))) *
      fvqb_Khat G (N k) (ℓ k) t R b α ν (fvqb_cat (x k) X') with hokdef
  set Fw : PathL → ℝ := fun w => Φ θ₀ (fvq_win (1 - t) (fvq_X z (1 - t) w)) *
      fvq_wt G t R b α (1 - t) y (fvq_X z (1 - t) w) with hFwdef
  set L : Cp.Ω → ℝ := fun ω => Fw (Zt ω) with hLdef
  set Xk : ℕ → Cp.Ω → Seq := fun k ω => Cp.Xs (N k) ω
  -- bounds
  obtain ⟨M, hM⟩ := hreg.1
  set Kb := (Real.sqrt α)⁻¹ ^ 3 * |M| with hKbdef
  have hKb0 : 0 ≤ Kb := by positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC θ₀ 0)
  have hℓev : ∀ᶠ k in atTop, 1 ≤ N k ∧ (ℓ k : ℝ) ≤ b⁻¹ * Real.sqrt (N k) := by
    filter_upwards [hℓ.eventually (gt_mem_nhds hy2), hN.eventually (eventually_ge_atTop 1)]
      with k hk hk1
    refine ⟨hk1, ?_⟩
    have hk0 : (0 : ℝ) < N k := by exact_mod_cast hk1
    rw [div_lt_iff₀ (Real.sqrt_pos.2 hk0)] at hk
    exact hk.le
  have hgk_bd : ∀ᶠ k in atTop, ∀ X', |gk k X'| ≤ C * Kb := by
    filter_upwards [hℓev] with k hk X'
    rw [hgkdef, abs_mul]
    exact mul_le_mul (hC _ _) (fvqb_Khat_bound hα hb hk.1 hk.2 hM hvan _) (abs_nonneg _) hC0
  have hok_bd : ∀ᶠ k in atTop, ∀ X', |ok k X'| ≤ 2 * C * Kb := by
    filter_upwards [hℓev] with k hk X'
    rw [hokdef, abs_mul]
    have hδ0 : (0 : ℝ) ≤ ((N k : ℝ) ^ ν + 1) / Real.sqrt (N k) := by positivity
    have h1 := fvqb_osc_nonneg (hC (θ k)) hδ0
      (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X')))
    have h2 := fvqb_osc_le (hC (θ k)) hδ0 (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X')))
    rw [abs_of_nonneg h1]
    exact mul_le_mul h2 (fvqb_Khat_bound hα hb hk.1 hk.2 hM hvan _) (abs_nonneg _) (by linarith)
  have hL_bd : ∀ ω, |L ω| ≤ C * Kb := fun ω => by
    rw [hLdef, hFwdef, abs_mul]
    exact mul_le_mul (hC _ _) (fvqb_wt_bound hα hb ht1 hy2 hM hvan _) (abs_nonneg _) hC0
  -- measurability
  have hΦ0 : Continuous (Φ θ₀) := hΦ.comp (continuous_const.prodMk continuous_id)
  have hgk_m : ∀ k, Measurable (gk k) := fun k =>
    fvqb_gk_meas G (N k) (ℓ k) R b α ν ht2.le (x k) (Φ (θ k))
  have hok_m : ∀ k, Measurable (ok k) := fun k =>
    fvqb_gk_meas G (N k) (ℓ k) R b α ν ht2.le (x k)
      (fvqb_osc (Φ (θ k)) (((N k : ℝ) ^ ν + 1) / Real.sqrt (N k)))
  have hFw_m : Measurable Fw := fvqb_Fw_meas hΦ0 hα hb ht1 hy2 hreg hvan z
  have hL_m : Measurable L := hFw_m.comp hZt.1
  have hXk_m : ∀ k, Measurable (Xk k) := fun k => Cp.hXm (N k)
  have hGd_m : ∀ k, MeasurableSet {ω | Xk k ω ∈ fvqb_good (N k) ν} := fun k =>
    hXk_m k (fvqb_good_meas (N k) ν)
  -- a.s. facts
  have E1 : ∀ᵐ ω ∂Cp.P, TendstoLocallyUniformly (fun n => PS.Zfull n (Cp.Xs n ω)) (Zv ω) atTop := by
    filter_upwards [Cp.hconv, hZv] with ω h1 h2
    have : (⇑(Zv ω)) = PS.ZB Cp.B p ω := funext h2
    rw [this]; exact h1
  have E2 : ∀ᵐ ω ∂Cp.P, ∀ n k, Y (Cp.Xs n ω) k ≠ .flex :=
    ae_all_iff.2 fun n => fvqb_ae_of_law (Cp.hXm n) (Cp.hlaw n) (ae_noflex p)
  have E3 : ∀ᵐ ω ∂Cp.P, ∀ k j, Y (fvqb_cat (x k) (Xk k ω)) j ≠ .flex :=
    ae_all_iff.2 fun k => fvqb_ae_of_law (hXk_m k) (Cp.hlaw (N k))
      (fvqb_ae_cat_noflex hp0 hp1' (x k))
  have E4 : ∀ᵐ ω ∂Cp.P, fvqb_ND t R b α (fvq_X z (1 - t) (Zt ω)) :=
    fvqb_ND_ae hMarg hMin hCross hHit hLoc hZt ht1 ht2 hα hz1
  have hmem : ∀ k X', fvqb_cat (x k) X' ∈ fvf_cyl (fvq_j0 (N k) t) (x k) := fun k X' => by
    rw [← hx k]; exact fvqb_cat_mem _ _
  -- pointwise convergence along good subsequences
  have key : ∀ᵐ ω ∂Cp.P, ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ j, Xk (φ j) ω ∈ fvqb_good (N (φ j)) ν) →
      Tendsto (fun j => gk (φ j) (Xk (φ j) ω)) atTop (𝓝 (L ω)) ∧
      Tendsto (fun j => ok (φ j) (Xk (φ j) ω)) atTop (𝓝 0) := by
    filter_upwards [E1, E2, E3, E4] with ω e1 e2 e3 e4 φ hφ hg
    have hφt := hφ.tendsto_atTop
    have hDH := fvqb_DH_of_coupling (b := b) (α := α) ht1 ht2 hν2 e2 e1 (hN.comp hφt)
      (x := x ∘ φ) (z := z) (fun j => hx (φ j)) (fun j => hGpre (φ j) _ (hmem _ _))
      (fun j => hFpre (φ j) _ (hmem _ _)) (fun j => hg j) (fun j => e3 (φ j))
      (hz.comp hφt)
    obtain ⟨N1, N2, N3, N4, N5⟩ := e4
    have hσ : ∀ j, (fvf_C (fvqb_cat ((x ∘ φ) j) (Cp.Xs ((N ∘ φ) j) ω))
        (fvf_sigma (fvqb_cat ((x ∘ φ) j) (Cp.Xs ((N ∘ φ) j) ω)) (fvq_j0 ((N ∘ φ) j) t)
          (fvf_k ((N ∘ φ) j) α) - 1) : ℝ) ≤ (fvf_B ((N ∘ φ) j) b : ℝ) / 2 :=
      fun j => (hGpre (φ j) _ (hmem _ _)).2.1
    have hz2' : 0 < (fvq_X z (1 - t) (fvo_rev 0 (Zv ω)) (1 - t)).2 := by
      rw [fvqb_X_snd]; simp [hz2]
    have hlim := fvqb_integrand_tendsto hΦ hC (hθ.comp hφt) hreg hvan ht1 ht2 hα hb hν2 hDH hσ
      hz2' N1 N2 N3 N4 N5 (hℓ.comp hφt) hy2
    have hLω : L ω = Φ θ₀ (fvqb_wint t (fvq_X z (1 - t) (fvo_rev 0 (Zv ω)))) *
        fvq_wt G t R b α (1 - t) y (fvq_X z (1 - t) (fvo_rev 0 (Zv ω))) := by
      simp only [hLdef, hFwdef, hZtdef]
      rw [fvqb_Phi_win (hdep θ₀) ht2.le]
    rw [hLω]
    exact ⟨hlim.1, hlim.2⟩
  -- the modified integrands
  set g' : ℕ → Cp.Ω → ℝ := fun k ω => if Xk k ω ∈ fvqb_good (N k) ν then gk k (Xk k ω) else L ω
    with hg'def
  set o' : ℕ → Cp.Ω → ℝ := fun k ω => if Xk k ω ∈ fvqb_good (N k) ν then ok k (Xk k ω) else 0
    with ho'def
  have hlim1 : ∀ᵐ ω ∂Cp.P, Tendsto (fun k => g' k ω) atTop (𝓝 (L ω)) := by
    filter_upwards [key] with ω hω
    exact fvqb_subseq_tendsto (a := fun k => gk k (Xk k ω))
      (good := fun k => Xk k ω ∈ fvqb_good (N k) ν) fun φ hφ hg => (hω φ hφ hg).1
  have hlim2 : ∀ᵐ ω ∂Cp.P, Tendsto (fun k => o' k ω) atTop (𝓝 0) := by
    filter_upwards [key] with ω hω
    exact fvqb_subseq_tendsto (a := fun k => ok k (Xk k ω))
      (good := fun k => Xk k ω ∈ fvqb_good (N k) ν) fun φ hφ hg => (hω φ hφ hg).2
  have hg'_m : ∀ k, Measurable (g' k) := fun k =>
    Measurable.ite (hGd_m k) ((hgk_m k).comp (hXk_m k)) hL_m
  have ho'_m : ∀ k, Measurable (o' k) := fun k =>
    Measurable.ite (hGd_m k) ((hok_m k).comp (hXk_m k)) measurable_const
  have hD1 : Tendsto (fun k => ∫ ω, g' k ω ∂Cp.P) atTop (𝓝 (∫ ω, L ω ∂Cp.P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * Kb)
      (Eventually.of_forall fun k => (hg'_m k).aestronglyMeasurable) ?_ (integrable_const _) hlim1
    filter_upwards [hgk_bd] with k hk
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, hg'def]
    dsimp only
    split_ifs
    · exact hk _
    · exact hL_bd ω
  have hD2 : Tendsto (fun k => ∫ ω, o' k ω ∂Cp.P) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := Cp.P) (fun _ => 2 * C * Kb)
      (Eventually.of_forall fun k => (ho'_m k).aestronglyMeasurable) ?_ (integrable_const _) hlim2
    · simpa using this
    filter_upwards [hok_bd] with k hk
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, ho'def]
    dsimp only
    split_ifs
    · exact hk _
    · rw [abs_zero]; positivity
  -- the bad event
  have hbad := (fvqb_bad_tendsto hP hp0 hp1 hν1 hν2).comp hN
  have hbadP : ∀ k, (Cp.P {ω | Xk k ω ∈ fvqb_good (N k) ν}ᶜ).toReal =
      (mu p {X | ¬ ∀ i ≤ N k, (fvf_F X i : ℝ) ≤ (N k : ℝ) ^ ν / 2}).toReal := by
    intro k
    have e : {ω | Xk k ω ∈ fvqb_good (N k) ν}ᶜ = Cp.Xs (N k) ⁻¹' (fvqb_good (N k) ν)ᶜ := rfl
    rw [e, ← Measure.map_apply (Cp.hXm (N k)) (fvqb_good_meas (N k) ν).compl, Cp.hlaw (N k)]
    rfl
  -- the integrals in the coupling
  have hlaw_int : ∀ k (h : Seq → ℝ), Measurable h →
      ∫ X', h X' ∂(mu p) = ∫ ω, h (Xk k ω) ∂Cp.P := fun k h hh => by
    rw [← Cp.hlaw (N k), integral_map (Cp.hXm (N k)).aemeasurable hh.aestronglyMeasurable]
  -- difference bounds
  have hdiff : ∀ (B : ℝ) (u : ℕ → Seq → ℝ) (v : ℕ → Cp.Ω → ℝ) (w : Cp.Ω → ℝ),
      (∀ k, Measurable (u k)) → Measurable w → (∀ᶠ k in atTop, ∀ X', |u k X'| ≤ B / 2) →
      (∀ ω, |w ω| ≤ B / 2) →
      (∀ k ω, v k ω = if Xk k ω ∈ fvqb_good (N k) ν then u k (Xk k ω) else w ω) →
      Tendsto (fun k => ∫ ω, u k (Xk k ω) ∂Cp.P - ∫ ω, v k ω ∂Cp.P) atTop (𝓝 0) := by
    intro B u v w hu hw hub hwb hv
    have hB : ∀ᶠ k in atTop, 0 ≤ B := hub.mono fun k hk => by
      have := (abs_nonneg _).trans (hk (fun _ => .flex)); linarith
    have hup : Tendsto (fun k => B * (mu p {X | ¬ ∀ i ≤ N k, (fvf_F X i : ℝ) ≤
        (N k : ℝ) ^ ν / 2}).toReal) atTop (𝓝 0) := by
      have := hbad.const_mul B; rw [mul_zero] at this; exact this
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [hub, hB] with k hk hB0
    have hvm : Measurable (v k) := by
      have : v k = fun ω => if Xk k ω ∈ fvqb_good (N k) ν then u k (Xk k ω) else w ω :=
        funext (hv k)
      rw [this]; exact Measurable.ite (hGd_m k) ((hu k).comp (hXk_m k)) hw
    have hi1 : Integrable (fun ω => u k (Xk k ω)) Cp.P :=
      Integrable.of_bound ((hu k).comp (hXk_m k)).aestronglyMeasurable (B / 2)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hk _)
    have hi2 : Integrable (v k) Cp.P :=
      Integrable.of_bound hvm.aestronglyMeasurable (B / 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, hv k ω]; split_ifs
          · exact hk _
          · exact hwb ω)
    rw [← integral_sub hi1 hi2, Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    have hind : ∀ ω, |u k (Xk k ω) - v k ω| ≤
        {ω | Xk k ω ∉ fvqb_good (N k) ν}.indicator (fun _ => B) ω := by
      intro ω
      rw [hv k ω]
      by_cases hg : Xk k ω ∈ fvqb_good (N k) ν
      · rw [if_pos hg, sub_self, abs_zero, Set.indicator_of_notMem (by simpa using hg)]
      · rw [if_neg hg, Set.indicator_of_mem (by simpa using hg)]
        have h1 := hk (Xk k ω); have h2 := hwb ω
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
      ((integrable_const B).indicator (hGd_m k).compl) (Eventually.of_forall hind)).trans ?_
    rw [integral_indicator_const _ (hGd_m k).compl, smul_eq_mul, measureReal_def, mul_comm,
      hbadP k]
  constructor
  · -- `M_k → Λ`
    have h1 := hdiff (2 * (C * Kb)) gk g' L hgk_m hL_m
      (hgk_bd.mono fun k hk X' => by linarith [hk X']) (fun ω => by linarith [hL_bd ω])
      (fun k ω => rfl)
    have h2 := h1.add hD1
    rw [zero_add] at h2
    have hΛ : ∫ ω, L ω ∂Cp.P = fvq_Lam P' Z G t R b α z y (fun f => Φ θ₀ (fvq_win (1 - t) f)) :=
      fvqb_law hZt hZ hFw_m
    rw [← hΛ]
    refine h2.congr fun k => ?_
    simp only [sub_add_cancel]
    exact (hlaw_int k (gk k) (hgk_m k)).symm
  · -- `R_k → 0`
    have h1 := hdiff (2 * (2 * C * Kb)) ok o' (fun _ => 0) hok_m measurable_const
      (hok_bd.mono fun k hk X' => by linarith [hk X'])
      (fun ω => by rw [abs_zero]; positivity) (fun k ω => rfl)
    have h2 := h1.add hD2
    rw [zero_add] at h2
    refine h2.congr fun k => ?_
    simp only [sub_add_cancel]
    exact (hlaw_int k (ok k) (hok_m k)).symm

end FV
