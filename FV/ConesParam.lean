import FV.ConesExc
import FV.ConesMaxT

/-!
# FV §16: continuity of the first times in the parameters (Lemma 53, `lem:cl-parameter-continuity`)

Source: `source/finite_volume_proof_reviewed.tex` l.5504–5600.

* `fvg_param_det`: deterministic version under `fvg_Reg z D S`: for `(a,r) ∈ S`, `a ∈ D`,
  `a, r ∈ (0,2)`: `max a r < τ^{a,r} < 2` and `(a',r') ↦ τ^{a',r'}` is continuous at `(a,r)`
  (sequentially).
* `fvg_lem53`: the almost-sure version for a countable parameter set `S` (via `fvg_reg_ae`
  with `D = Prod.fst '' S`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- **Lemma 53, deterministic part.** -/
theorem fvg_param_det {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)} (hR : fvg_Reg z D S)
    {a r : ℝ} (har : (a, r) ∈ S) (haD : a ∈ D) (ha : a ∈ Ioo (0:ℝ) 2) (hr : r ∈ Ioo (0:ℝ) 2) :
    max a r < fvg_tau z 2 a r ∧ fvg_tau z 2 a r < 2 ∧
    ∀ aj rj : ℕ → ℝ, Tendsto aj atTop (𝓝 a) → Tendsto rj atTop (𝓝 r) →
      Tendsto (fun j => fvg_tau z 2 (aj j) (rj j)) atTop (𝓝 (fvg_tau z 2 a r)) := by
  set τ := fvg_tau z 2 a r with hτdef
  have hτ2 : τ < 2 := fvg_mx_tau_lt2 hR ha.2 hr.2
  obtain ⟨hτm, hcone⟩ := fvg_ex_tau_mem hR.cont hr.1.le hτ2
  rw [← hτdef] at hτm hcone
  have hτr : r < τ := by
    rcases (le_max_right a r).trans hτm |>.lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : z τ ≤ z (τ - r) := hcone _ ⟨le_rfl, by linarith [hr.1]⟩
      rw [← h, sub_self, hR.zero] at h0
      have hp := hR.pos r hr
      have := (Prod.le_def.1 h0).1
      simp only [Prod.fst_zero] at this
      linarith [hp.1]
  have hτa : a < τ := by
    rcases (le_max_left a r).trans hτm |>.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨s, hs, hs'⟩ := hR.notCT a haD ha.1 ha.2 r hr.1
      have h0 : z τ ≤ z s := hcone s ⟨by rw [← h]; linarith [hs.1], by rw [← h]; exact hs.2.le⟩
      rw [← h] at h0
      exact absurd (Prod.le_def.1 h0).1 (not_le.2 hs'.1)
  refine ⟨max_lt hτa hτr, hτ2, fun aj rj haj hrj => ?_⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun c hc => ?_⟩
  · -- lower semicontinuity
    by_contra hne
    rw [Filter.not_eventually] at hne
    obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop
      (hne.and_eventually (hrj.eventually (lt_mem_nhds hr.1)))
    set T : ℕ → ℝ := fun k => fvg_tau z 2 (aj (φ k)) (rj (φ k)) with hT
    have hTb : ∀ k, T k ≤ b := fun k => not_lt.1 (hP k).1
    have hmem : ∀ k, max (aj (φ k)) (rj (φ k)) ≤ T k ∧
        fvg_Cone z (T k - rj (φ k)) (T k) := fun k =>
      fvg_ex_tau_mem hR.cont (hP k).2.le ((hTb k).trans_lt (hb.trans hτ2))
    have hT02 : ∀ k, T k ∈ Icc (0 : ℝ) 2 := fun k =>
      ⟨(hP k).2.le.trans ((le_max_right _ _).trans (hmem k).1),
        (hTb k).trans (hb.trans hτ2).le⟩
    obtain ⟨t, -, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hT02
    have hφψ : Tendsto (fun k => φ (ψ k)) atTop atTop := (hφ.comp hψ).tendsto_atTop
    have ha' : Tendsto (fun k => aj (φ (ψ k))) atTop (𝓝 a) := haj.comp hφψ
    have hr' : Tendsto (fun k => rj (φ (ψ k))) atTop (𝓝 r) := hrj.comp hφψ
    have htb : t ≤ b := le_of_tendsto hlim (Eventually.of_forall fun k => hTb (ψ k))
    have hat : a ≤ t := le_of_tendsto_of_tendsto ha' hlim
      (Eventually.of_forall fun k => (le_max_left _ _).trans (hmem (ψ k)).1)
    have hrt : r ≤ t := le_of_tendsto_of_tendsto hr' hlim
      (Eventually.of_forall fun k => (le_max_right _ _).trans (hmem (ψ k)).1)
    have hc : fvg_Cone z (t - r) t := by
      refine (fvg_ex_cone_iff hr.1.le).2 fun θ hθ => ?_
      refine le_of_tendsto_of_tendsto ((hR.cont.tendsto t).comp hlim)
        ((hR.cont.tendsto _).comp (hlim.sub (hr'.mul_const θ)))
        (Eventually.of_forall fun k => ?_)
      exact (fvg_ex_cone_iff (hP (ψ k)).2.le).1 (hmem (ψ k)).2 θ hθ
    have := fvg_ex_tau_le z a r (max_le hat hrt) (by linarith) hc
    linarith
  · -- upper semicontinuity
    obtain ⟨t', ht', hrec⟩ := hR.recTau (a, r) har hτ2 (min (c - τ) (2 - τ))
      (lt_min (by linarith) (by linarith))
    dsimp only at ht' hrec
    rw [← hτdef] at ht' hrec
    have ht'c : t' < c := ht'.2.trans_le (by linarith [min_le_left (c - τ) (2 - τ)])
    have ht'2 : t' < 2 := ht'.2.trans_le (by linarith [min_le_right (c - τ) (2 - τ)])
    have hτt : (z t').1 < (z τ).1 ∧ (z t').2 < (z τ).2 := hrec τ ⟨le_rfl, ht'.1⟩
    have hw : z τ ≤ z (τ - r) := hcone _ ⟨le_rfl, by linarith [hr.1]⟩
    have hw1 : (z t').1 < (z (τ - r)).1 := hτt.1.trans_le (Prod.le_def.1 hw).1
    have hw2 : (z t').2 < (z (τ - r)).2 := hτt.2.trans_le (Prod.le_def.1 hw).2
    have hev : ∀ᶠ s in 𝓝 (τ - r), (z t').1 < (z s).1 ∧ (z t').2 < (z s).2 :=
      ((continuous_fst.comp hR.cont).tendsto _ |>.eventually (lt_mem_nhds hw1)).and
        ((continuous_snd.comp hR.cont).tendsto _ |>.eventually (lt_mem_nhds hw2))
    obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 hev
    have hcone' : ∀ s ∈ Icc (τ - r - η / 2) t', z t' ≤ z s := by
      intro s hs
      rcases lt_or_ge s (τ - r) with h | h
      · have := hηP (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1])
        exact Prod.le_def.2 ⟨this.1.le, this.2.le⟩
      rcases lt_or_ge s τ with h' | h'
      · exact Prod.le_def.2 ⟨hτt.1.le, hτt.2.le⟩ |>.trans (hcone s ⟨h, h'.le⟩)
      rcases hs.2.lt_or_eq with h'' | h''
      · have := hrec s ⟨h', h''⟩
        exact Prod.le_def.2 ⟨this.1.le, this.2.le⟩
      · rw [h'']
    filter_upwards [haj.eventually (gt_mem_nhds (hτa.trans ht'.1)),
      hrj.eventually (gt_mem_nhds (show r < r + η / 2 by linarith)),
      hrj.eventually (gt_mem_nhds (hτr.trans ht'.1))] with j h1 h2 h3
    exact (fvg_ex_tau_le z _ _ (max_le h1.le h3.le) ht'2.le fun s hs =>
      hcone' s ⟨by linarith [hs.1, ht'.1], hs.2⟩).trans_lt ht'c

/-- **Lemma 53** (`lem:cl-parameter-continuity`), almost-sure version. -/
theorem fvg_lem53 (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ)
    (hNF : ∀ᵐ f ∂μ, ∀ ε > 0, ∃ s t, 0 < s ∧ s < ε ∧ 2 - ε < t ∧ t < 2 ∧
      fvg_Cone (fvg_path f) s t)
    {S : Set (ℝ × ℝ)} (hS : S.Countable)
    (hS' : ∀ ar ∈ S, ar.1 ∈ Ioo (0:ℝ) 2 ∧ ar.2 ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ f ∂μ, ∀ ar ∈ S, max ar.1 ar.2 < fvg_tau (fvg_path f) 2 ar.1 ar.2 ∧
      fvg_tau (fvg_path f) 2 ar.1 ar.2 < 2 ∧
      ∀ aj rj : ℕ → ℝ, Tendsto aj atTop (𝓝 ar.1) → Tendsto rj atTop (𝓝 ar.2) →
        Tendsto (fun j => fvg_tau (fvg_path f) 2 (aj j) (rj j)) atTop
          (𝓝 (fvg_tau (fvg_path f) 2 ar.1 ar.2)) := by
  filter_upwards [fvg_reg_ae hSM hSupp hWil CTE Blu hWK hRS hp0 hp1 hμ hNF
    (hS.image Prod.fst) hS (fun ar har => ⟨(hS' ar har).1.1, (hS' ar har).2.1⟩)] with f hf
  intro ar har
  exact fvg_param_det hf (by simpa using har) ⟨ar, har, rfl⟩ (hS' ar har).1 (hS' ar har).2

end FV
