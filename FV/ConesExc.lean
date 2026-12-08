import FV.ConesExc1

/-!
# FV §16: the excursion path is almost surely regular (`fvg_Reg`)

`fvg_reg_ae`: almost every path of the duration-two correlated quadrant excursion satisfies
`fvg_Reg` (FV/ConesReg.lean) for a countable set `D` of deterministic times and a countable set
`S` of first-time parameters. The Brownian path properties (Corollary 8, Lemmas 7, 9, 10 and the
time-reversed Lemma 10) are transferred to post-`σ` increment paths through the strong Markov /
absolute continuity premise `Imported.ExcStrongMarkovAC`, with deterministic `σ` (rational
windows, times of `D`) and with the capped first times `max δ (min τ^{a,r} (2 - δ - h))`
(stopping functionals, `fvg_ex_sig_stop`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

namespace Imported

/-- **Interior positivity of the correlated quadrant excursion** (classical; the correlated
quadrant excursion — the h-transform of killed BM, FV §2 l.480–585 — has paths in the open
quadrant at all interior times; Revuz–Yor VIII §3; Garbit 2009). Needed as a separate premise
because the finite-dimensional characterization `fvx_IsExc` only controls countably many times. -/
def ExcPathSupport : Prop :=
  ∀ (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (μ : Measure (fvx_E 2)),
    IsProbabilityMeasure μ → fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ →
    ∀ᵐ f ∂μ, ∀ s ∈ Ioo (0 : ℝ) 2, 0 < (fvg_path f s).1 ∧ 0 < (fvg_path f s).2

end Imported

section

variable (hSM : Imported.ExcStrongMarkovAC) {p : unitInterval} (hp0 : 0 < (p : ℝ))
  (hp1 : (p : ℝ) < 1 / 2) {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
  (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ)
include hSM hμ

lemma fvg_ex_win {q h : ℝ} (hq : 0 < q) (hh : 0 < h) (hqh : q + h < 2) {Φ : PathL → Prop}
    (hΦ : fvg_ex_BMas p h Φ) : ∀ᵐ f ∂μ, Φ (fvg_post q h f) :=
  hSM p hp0 hp1 μ inferInstance hμ (fun _ => q) (min q (2 - q - h)) h
    (lt_min hq (by linarith)) hh ⟨measurable_const, fun _ _ _ _ _ => rfl⟩
    (fun _ => ⟨min_le_left _ _, by linarith [min_le_right q (2 - q - h)]⟩) Φ hΦ

lemma fvg_ex_winQ {Φ : ℝ → PathL → Prop} (hΦ : ∀ h, fvg_ex_BMas p h (Φ h)) :
    ∀ᵐ f ∂μ, ∀ q h : ℚ, 0 < (q : ℝ) → 0 < (h : ℝ) → (q : ℝ) + h < 2 →
      Φ h (fvg_post q h f) := by
  rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro h
  by_cases H : 0 < (q : ℝ) ∧ 0 < (h : ℝ) ∧ (q : ℝ) + h < 2
  · filter_upwards [fvg_ex_win hSM hp0 hp1 hμ H.1 H.2.1 H.2.2 (hΦ h)] with f hf _ _ _
    exact hf
  · exact ae_of_all _ fun f h1 h2 h3 => absurd ⟨h1, h2, h3⟩ H

end

theorem fvg_reg_ae (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ)
    (hNF : ∀ᵐ f ∂μ, ∀ ε > 0, ∃ s t, 0 < s ∧ s < ε ∧ 2 - ε < t ∧ t < 2 ∧
      fvg_Cone (fvg_path f) s t)
    {D : Set ℝ} (hD : D.Countable) {S : Set (ℝ × ℝ)} (hS : S.Countable)
    (hS' : ∀ ar ∈ S, 0 < ar.1 ∧ 0 < ar.2) :
    ∀ᵐ f ∂μ, fvg_Reg (fvg_path f) D S := by
  -- endpoints
  have h02 : ∀ᵐ f ∂μ, fvg_path f 0 = 0 ∧ fvg_path f 2 = 0 := by
    filter_upwards [ae_of_ae_map (fvx_Φ_continuous _ 2).measurable.aemeasurable hμ.1]
      with f hf
    have e := fvx_whiteH_zero (p : ℝ) hp0 hp1
    refine ⟨(fvx_whiteH p hp0 hp1).injective ?_, (fvx_whiteH p hp0 hp1).injective ?_⟩
    · rw [e]; exact hf.1
    · rw [e]; exact hf.2
  -- strictness and level avoidance on rational windows
  have hstr := fvg_ex_winQ hSM hp0 hp1 hμ (fvg_ex_BM_S hWil hWK hRS hp0 hp1)
  have hav := fvg_ex_winQ hSM hp0 hp1 hμ (Φ := fun h w => fva_LevelAvoidOn w 0 h)
    (fvg_ex_BM_A hWil hp0 hp1)
  -- deterministic times
  have hDa : ∀ᵐ f ∂μ, ∀ q ∈ D, 0 < q → q < 2 →
      fvg_ex_PR ((2 - q) / 2) (fvg_post q ((2 - q) / 2) f) ∧
        fvg_ex_PN (q / 2) (fvg_post (q / 2) (q / 2) f) := by
    rw [ae_ball_iff hD]; intro q _
    by_cases H : 0 < q ∧ q < 2
    · filter_upwards [fvg_ex_win hSM hp0 hp1 hμ H.1 (by linarith [H.2]) (by linarith [H.2])
        (fvg_ex_BM_R hWil CTE Blu hp0 hp1 ((2 - q) / 2)),
        fvg_ex_win hSM hp0 hp1 hμ (half_pos H.1) (half_pos H.1) (by linarith [H.2])
        (fvg_ex_BM_N hWil CTE Blu hp0 hp1 (half_pos H.1))] with f h1 h2 _ _
      exact ⟨h1, h2⟩
    · exact ae_of_all _ fun f h1 h2 => absurd ⟨h1, h2⟩ H
  -- first times
  have hSa : ∀ᵐ f ∂μ, ∀ ar ∈ S, ∀ δ h : ℚ, 0 < (δ : ℝ) → 0 < (h : ℝ) → 2 * (δ : ℝ) + h < 2 →
      fvg_ex_PR h (fvg_post (fvg_ex_sig ar.1 ar.2 δ h f) h f) := by
    rw [ae_ball_iff hS]; intro ar har
    rw [ae_all_iff]; intro δ; rw [ae_all_iff]; intro h
    by_cases H : 0 < (δ : ℝ) ∧ 0 < (h : ℝ) ∧ 2 * (δ : ℝ) + h < 2
    · filter_upwards [hSM p hp0 hp1 μ inferInstance hμ (fvg_ex_sig ar.1 ar.2 δ h) δ h H.1 H.2.1
        (fvg_ex_sig_stop (hS' ar har).2.le)
        (fun f => ⟨le_max_left _ _, by
          have : fvg_ex_sig ar.1 ar.2 δ h f ≤ 2 - δ - h :=
            max_le (by linarith [H.2.2]) (min_le_right _ _)
          linarith⟩)
        _ (fvg_ex_BM_R hWil CTE Blu hp0 hp1 h)] with f hf _ _ _
      exact hf
    · exact ae_of_all _ fun f h1 h2 h3 => absurd ⟨h1, h2, h3⟩ H
  filter_upwards [h02, hSupp p hp0 hp1 μ inferInstance hμ, hNF, hstr, hav, hDa, hSa]
    with f hz hpos hnf hst hv hDf hSf
  refine
    { cont := fvx_ev_time_continuous two_pos f
      zero := hz.1
      two := hz.2
      pos := hpos
      strict := fvg_ex_strict_of hst
      avoid := fvg_ex_avoid_of hv
      nearFull := hnf
      recD := fun q hq h0 h2 => fvg_ex_rec_of (by linarith) (hDf q hq h0 h2).1
      notCT := fun q hq h0 h2 => fvg_ex_notCT_of h0 (hDf q hq h0 h2).2
      recTau := ?_ }
  intro ar har hτ ε hε
  set τ := fvg_tau (fvg_path f) 2 ar.1 ar.2 with hτdef
  have hτ0 : 0 < τ := lt_of_lt_of_le
    (lt_min (lt_max_of_lt_left (hS' ar har).1) two_pos) (fvg_ex_tau_ge _ _ _)
  obtain ⟨δ, hδ0, hδ1⟩ := exists_rat_btwn (lt_min hτ0 (show 0 < (2 - τ) / 3 by linarith))
  obtain ⟨h, hh0, hh1⟩ := exists_rat_btwn (show 0 < (2 - τ) / 3 by linarith)
  have hδτ := hδ1.trans_le (min_le_left _ _)
  have hδ2 := hδ1.trans_le (min_le_right _ _)
  have hσ : fvg_ex_sig ar.1 ar.2 δ h f = τ := by
    unfold fvg_ex_sig
    rw [← hτdef, min_eq_left (by linarith), max_eq_right hδτ.le]
  have := hSf ar har δ h hδ0 hh0 (by linarith)
  rw [hσ] at this
  exact fvg_ex_rec_of hh0 this ε hε

end FV
