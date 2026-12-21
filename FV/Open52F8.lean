import FV.Open52F7
import FV.Open48G1

/-!
# FV §15 (`fvf_Core52`), part F8: the windows, stage 1, and regular marks

* The windows `fvqf_win k = (1/(k+8), 1 - 1/(k+8), √2/2)` (centre off every lattice
  `ℤ/(2n)`, `fvqf_offLattice`), and the countable set `fvqf_D` of their forward coordinates.
* `fvqf_reg_ZP`: on regular paths (`fvg_Reg` for `fvf_Φ w`) the continuum mark of each window
  is a strict forward cone interval and `ẑ` has the properties `fvqf_ZP`.
* `fvqf_st1_ev`: on regular paths, stage 1 (`θ∞ ∈ interior Sθ`) holds for all large windows
  (Proposition 13: cone intervals of almost full duration).
* `fvqf_tendsto_compl`: if a.e. point is eventually in the measurable sets `A k`, then
  `μ (A k)ᶜ → 0`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- The window centre `√2/2` (off every lattice `ℤ/(2n)`). -/
def fvqf_x0 : ℝ := Real.sqrt 2 / 2

/-- The windows. -/
def fvqf_win (k : ℕ) : ℝ × ℝ × ℝ := (1 / ((k : ℝ) + 8), 1 - 1 / ((k : ℝ) + 8), fvqf_x0)

/-- The forward coordinates of the windows (deterministic times of `fvg_Reg`). -/
def fvqf_D : Set ℝ :=
  {2 * (1 - fvqf_x0)} ∪ range (fun k : ℕ => 2 * (1 - 1 / ((k : ℝ) + 8))) ∪
    range (fun k : ℕ => 2 * (1 - (1 - 1 / ((k : ℝ) + 8))))

/-- The exterior parameter set. -/
def fvqf_Sθ (β η : ℝ) : Set fvqc_Θ :=
  Metric.closedBall (0 : ℝ × ℝ) η ×ˢ (Icc (2 - 4 * β) 2 ×ˢ (Icc (2 - 2 * β) 2 ×ˢ univ))

lemma fvqf_x0_bounds : 7 / 10 < fvqf_x0 ∧ fvqf_x0 < 3 / 4 := by
  unfold fvqf_x0
  have h1 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

lemma fvqf_win_ok (k : ℕ) : fvt_WinOK (fvqf_win k) := by
  have hk : (8 : ℝ) ≤ (k : ℝ) + 8 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 : 1 / ((k : ℝ) + 8) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hk
  have h0 : 0 < 1 / ((k : ℝ) + 8) := by positivity
  obtain ⟨hx1, hx2⟩ := fvqf_x0_bounds
  refine ⟨h0, ?_, ?_, ?_⟩ <;> simp only [fvqf_win] <;> linarith

lemma fvqf_win_D (k : ℕ) : 2 * (1 - (fvqf_win k).2.1) ∈ fvqf_D ∧
    2 * (1 - (fvqf_win k).1) ∈ fvqf_D ∧ 2 * (1 - (fvqf_win k).2.2) ∈ fvqf_D :=
  ⟨Or.inr ⟨k, rfl⟩, Or.inl (Or.inr ⟨k, rfl⟩), Or.inl (Or.inl rfl)⟩

lemma fvqf_D_countable : fvqf_D.Countable :=
  ((countable_singleton _).union (countable_range _)).union (countable_range _)

lemma fvqf_offLattice (n : ℕ) (hn : 1 ≤ n) : fvqc_offLattice n fvqf_x0 := by
  intro k hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply irrational_sqrt_two
  refine ⟨(2 * n - k) / n, ?_⟩
  unfold fvqf_x0 at hk
  push_cast
  field_simp
  linarith

lemma fvqf_Sθ_compact (β η : ℝ) : IsCompact (fvqf_Sθ β η) :=
  (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ))

lemma fvqf_Sθ_interior (β η : ℝ) :
    Metric.ball (0 : ℝ × ℝ) η ×ˢ (Ioo (2 - 4 * β) 2 ×ˢ (Ioo (2 - 2 * β) 2 ×ˢ univ)) ⊆
      interior (fvqf_Sθ β η) :=
  interior_maximal (prod_mono Metric.ball_subset_closedBall
      (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self subset_rfl)))
    (Metric.isOpen_ball.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)))

/-! ## Regular marks -/

/-- Regularity of a duration-one path (through `fvf_Φ`). -/
def fvqf_Rg (w : fvx_E 1) : Prop := fvg_Reg (fvg_path (fvf_Φ w)) fvqf_D ∅

theorem fvqf_reg_mark {w : fvx_E 1} (hR : fvqf_Rg w) (k : ℕ) :
    let m := fvt_contMark w (fvqf_win k)
    fvt_inWin (fvqf_win k) m ∧ (m.2.2 = 1 ∨ m.2.2 = 2) ∧ m.1 < m.2.1 ∧ fvqf_ZP (w, m) ∧
      ∀ c : ℝ × ℝ × ℝ, fvt_inWin (fvqf_win k) c → fvt_FwdCone w c.1 c.2.1 c.2.2 →
        m.1 ≤ c.1 ∧ c.2.1 ≤ m.2.1 := by
  intro m
  obtain ⟨h1, h2, h3⟩ := fvqf_win_D k
  have hm : m = fvt_contMark (fvg_R (fvf_Φ w)) (fvqf_win k) := by rw [fvqf_R_Φ]
  obtain ⟨hin, hd, hc, hstr, hne, hmax⟩ := fvqf_mark_struct hR (fvqf_win_ok k) h1 h2 h3 hm
  rw [fvqf_R_Φ] at hc hstr hne hmax
  refine ⟨hin, hd, hc.1, ?_, hmax⟩
  exact fvqf_zhat_props hc.1 hd hc hstr hne

lemma fvqf_reg_zero {w : fvx_E 1} (hR : fvqf_Rg w) : fvx_ev one_pos 0 w = 0 := by
  have h := hR.two
  unfold fvg_path at h
  rw [fvf_ev_Φ w ⟨by norm_num, le_rfl⟩] at h
  norm_num at h
  exact h

/-- **Stage 1** on regular paths, for all large windows. -/
theorem fvqf_st1_ev {w : fvx_E 1} (hR : fvqf_Rg w) {β η : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4)
    (hη : 0 < η) :
    ∀ᶠ k in atTop, fvqf_St1 (fvqf_Sθ β η) (w, fvt_contMark w (fvqf_win k)) := by
  -- continuity at `0`
  have hc : Continuous fun s : ℝ => Real.sqrt 2 • fvx_ev one_pos s w :=
    (continuous_const_smul (Real.sqrt 2)).comp (show Continuous fun s : ℝ => fvx_ev one_pos s w from
      fvqf_eval_cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hc 0 η hη
  have h0 : Real.sqrt 2 • fvx_ev one_pos 0 w = 0 := by rw [fvqf_reg_zero hR, smul_zero]
  obtain ⟨hx1, hx2⟩ := fvqf_x0_bounds
  set ε := min β δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεβ : ε < β := by have := min_le_left β δ; linarith
  have hεδ : ε < δ := by have := min_le_right β δ; linarith
  obtain ⟨s₀, e₀, d₀, hs0, hs0ε, he0ε, he01, hcf⟩ := fvqf_nearFull hR hε0
  rw [fvqf_R_Φ] at hcf
  have hk : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 8)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 8 tendsto_natCast_atTop_atTop)
  filter_upwards [hk.eventually (gt_mem_nhds hs0), hk.eventually (gt_mem_nhds
    (by linarith : (0 : ℝ) < 1 - e₀))] with k hk1 hk2
  obtain ⟨hin, -, -, -, hmax⟩ := fvqf_reg_mark hR k
  have hcand : fvt_inWin (fvqf_win k) (s₀, e₀, d₀) := by
    refine ⟨hk1, ?_, ?_, ?_⟩ <;> simp only [fvqf_win] <;> linarith
  obtain ⟨hm1, hm2⟩ := hmax _ hcand hcf
  obtain ⟨hi1, -, -, hi4⟩ := hin
  set m := fvt_contMark w (fvqf_win k)
  have hi1' : 1 / ((k : ℝ) + 8) < m.1 := hi1
  have hi4' : m.2.1 < 1 - 1 / ((k : ℝ) + 8) := hi4
  have hk0 : 0 < 1 / ((k : ℝ) + 8) := by positivity
  apply fvqf_Sθ_interior
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, mem_univ _⟩
  · have hd : dist m.1 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have := hball m.1 hd
    rw [h0] at this
    exact this
  · show 2 - 4 * β < 2 * (m.2.1 - m.1); linarith
  · show 2 * (m.2.1 - m.1) < 2; linarith
  · show 2 - 2 * β < 2 * (1 - m.1); linarith
  · show 2 * (1 - m.1) < 2; linarith

/-! ## A Borel–Cantelli type limit -/

theorem fvqf_tendsto_compl {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : ℕ → Set X} (hA : ∀ k, MeasurableSet (A k)) (hev : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∈ A k) :
    Tendsto (fun k => μ (A k)ᶜ) atTop (𝓝 0) := by
  set B : ℕ → Set X := fun k => ⋃ j ≥ k, (A j)ᶜ with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    MeasurableSet.biUnion (to_countable _) fun j _ => (hA j).compl
  have hBa : Antitone B := fun k k' hkk' x hx => by
    simp only [hB, mem_iUnion] at hx ⊢
    obtain ⟨j, hj, hx⟩ := hx
    exact ⟨j, hkk'.trans hj, hx⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hBm k).nullMeasurableSet) hBa
    ⟨0, measure_ne_top _ _⟩
  have hnull : μ (⋂ k, B k) = 0 := by
    rw [ae_iff] at hev
    refine measure_mono_null (fun x hx => ?_) hev
    simp only [hB, mem_iInter, mem_iUnion, mem_compl_iff] at hx
    simp only [mem_setOf_eq, eventually_atTop, not_exists, not_forall]
    intro N
    obtain ⟨j, hj, hx⟩ := hx N
    exact ⟨j, hj, hx⟩
  rw [hnull] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun k => measure_mono fun x hx => ?_
  simp only [hB, mem_iUnion]
  exact ⟨k, le_rfl, hx⟩

end FV
