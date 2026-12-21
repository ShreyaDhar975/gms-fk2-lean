import FV.Open52F10
import FV.Open52EDefs
import FV.ShieldWalkAnalytic
import FV.BulkWeightFresh

/-!
# FV §15 (`fvf_Core52`), part F: proof of the regularization-probability hypothesis
`fvqe_HypReg`

Source: `source/finite_volume_proof_reviewed.tex` l.5262–5456 (selection of a long interior
interval and its regularization), with lem:bulk-cone-continuity (l.5180–5260).

`fvqf_HypReg` proves `fvqe_HypReg p` from
* result 48 (`fvt_Stmt48`) and Proposition 13 (`fvg_Hyp13` for every duration-two quadrant
  excursion law), as required;
* the premises of §16's almost-sure regularity (`fvg_reg_ae`, `fvg_hNF`), and `fve_Prem`
  (few `F`, eq. `bulk-fresh-F`);
* `hLB`: the polynomial lower bound for `P(E_n)` (Theorem `thm_empty_prob` of GMS FK2);
* `hE`: existence of the duration-one quadrant excursion law (`fvy_hE`);
* `hScale`: Brownian scaling + time reversal: for the duration-one excursion law `E`,
  `E ∘ fvf_Φ⁻¹` is the duration-two excursion law (classical; not in the library).

Construction (paper's order): window `win = (1/(k₀+8), 1 - 1/(k₀+8), √2/2)` (centre off the
lattice), `β = min(a, 2-c)/8`, `Sθ = B̄(0,η) × [2-4β, 2] × [2-2β, 2] × Bool`, `t` from `a, c, β`,
then `R = m₀ + 2`, `bl = R⁻¹`, `b = bl/2`, `K₀ = [R⁻¹, R]²`, then `α`; exponents
`1 - μ < ν'' < ν' < 1/2`. The probability bound comes from `fvqc_reg_prob` (C-IV) with the
good set `fvqf_G`, the deterministic property `fvqf_hdet` (C-IV-b), and the stage bounds
`fvqf_params`, `fvqf_Gc_le` (C-IV-d).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

lemma fvqf_Q_empty_compl (p : unitInterval) (n : ℕ) : fvt_Q p n (EmptyEvent n)ᶜ = 0 := by
  rw [fvt_Q, cond_apply (fve_ep_meas_empty n), inter_compl_self, measure_empty, mul_zero]

/-- **`fvqe_HypReg` (C-IV output).** -/
theorem fvqf_HypReg (hP : fve_Prem) (hSM : Imported.ExcStrongMarkovAC)
    (hSupp : Imported.ExcPathSupport) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hLB : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (-K) ≤ (mu p (EmptyEvent n)).toReal)
    (hE : ∃ E : Measure (fvx_E 1), IsProbabilityMeasure E ∧ fvt_IsE p hp0 hp1 E)
    (hScale : ∀ E : Measure (fvx_E 1), IsProbabilityMeasure E → fvt_IsE p hp0 hp1 E →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (E.map fvf_Φ))
    (h48 : fvt_Stmt48 p hp0 hp1)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ) :
    fvqe_HypReg p hp0 hp1 := by
  intro ψ hψ ν hlim a c ha hac hc2 q hq η hη
  obtain ⟨E, hEP, hEx⟩ := hE
  obtain ⟨-, hAC, hmk⟩ := h48 E hEx
  have hp : (p : ℝ) < 1 := hp1.trans (by norm_num)
  -- the limit law of `W` and its absolute continuity
  let PW : ProbabilityMeasure (fvx_E 1) := ν.map fvf_Ψ
  have hint_eq : ∀ n (F : fvx_E 2 → ℝ), Continuous F →
      ∫ f, F f ∂(fvf_lawP p hp n : Measure (fvx_E 2)) = ∫ X, F (fvf_Zn2 n X) ∂(fvt_Q p n) :=
    fun n F hF => integral_map (fvf_Zn2_measurable n).aemeasurable hF.aestronglyMeasurable
  have hconvW : fvt_ConvTo (fun j => fvt_Q p (ψ j)) (fun j => fvt_W (ψ j))
      (PW : Measure (fvx_E 1)) := by
    intro F
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
      (F.compContinuous ⟨fvf_Ψ, fvf_Ψ_continuous⟩)
    have h2 : ∫ s, F s ∂(PW : Measure (fvx_E 1)) =
        ∫ f, F (fvf_Ψ f) ∂(ν : Measure (fvx_E 2)) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map fvf_Ψ_continuous.aemeasurable F.continuous.aestronglyMeasurable
    rw [h2]
    refine h1.congr fun j => ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [hint_eq (ψ j) (fun f => F (fvf_Ψ f)) (F.continuous.comp fvf_Ψ_continuous)]
    simp only [fvf_W_eq]
  have hPE : (PW : Measure (fvx_E 1)) ≪ E := hAC ψ hψ PW hconvW
  have hE2 := hScale E hEP hEx
  have hregE := fvqf_ae_Rg hSM hSupp hWil CTE Blu hWK hRS hCK hWKP hp0 hp1 hE2
    (h13 _ ((Measure.isProbabilityMeasure_map_iff fvf_Φ_continuous.measurable.aemeasurable).2
      hEP) hE2)
  have hreg : ∀ᵐ w ∂(PW : Measure (fvx_E 1)), fvqf_Rg w := hPE.ae_le hregE
  -- the parameters `β`, `t`
  set β : ℝ := min a (2 - c) / 8 with hβdef
  have hm1 := min_le_left a (2 - c)
  have hm2 := min_le_right a (2 - c)
  have hβ0 : 0 < β := by have := lt_min ha (by linarith : (0 : ℝ) < 2 - c); positivity
  have hβ4 : β ≤ 1 / 4 := by linarith
  have hd0 : 0 < 2 - 4 * β := by linarith
  set t₀ : ℝ := max (3 / 4) (max ((c + 2 * β) / 2) ((2 - a) / (2 - 4 * β))) with ht₀
  have ht₀1 : t₀ < 1 := by
    refine max_lt (by norm_num) (max_lt (by linarith) ?_)
    rw [div_lt_one hd0]; linarith
  set t : ℝ := (1 + t₀) / 2 with htdef
  have ht₀t : t₀ < t := by linarith
  have ht : 1 / 2 < t := by linarith [le_max_left (3 / 4 : ℝ) (max ((c + 2 * β) / 2)
    ((2 - a) / (2 - 4 * β)))]
  have ht1 : t < 1 := by linarith
  have htc : (c + 2 * β) / 2 < t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht₀t
  have hta : (2 - a) / (2 - 4 * β) < t :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht₀t
  -- stages
  obtain ⟨k₀, m₀, hS1, hS2, hS3⟩ := fvqf_params (PW : Measure (fvx_E 1)) hreg hβ0 hβ4 hη ht
    ht1 hq
  set R : ℝ := (m₀ : ℝ) + 2 with hRdef
  have hR1 : 1 < R := by have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _; linarith
  have hR0 : 0 < R := by linarith
  set bl : ℝ := R⁻¹ with hbldef
  have hbl0 : 0 < bl := inv_pos.2 hR0
  have hbl1 : bl < 1 := inv_lt_one_of_one_lt₀ hR1
  set win := fvqf_win k₀
  -- exponents
  have hμh := fvd_W_coneMu_gt_half hp0 hp1
  set μc := GMS.coneMu p
  set ν'' : ℝ := 1 - μc + (μc - 1 / 2) / 3 with hν''def
  set ν' : ℝ := 1 - μc + 2 * (μc - 1 / 2) / 3 with hν'def
  have hμ1 : μc < 1 := GMS.coneMu_lt_one hp0
  refine ⟨win, t, R, bl / 2, ν', bl, 2 - 4 * β, Icc R⁻¹ R ×ˢ Icc R⁻¹ R, fvqf_Sθ β η,
    fvqf_win_ok k₀, ht, ht1, hR1, by positivity, by linarith, by linarith, by linarith,
    by linarith, isCompact_Icc.prod isCompact_Icc, ?_, fvqf_Sθ_compact _ _, hd0, ?_, ?_⟩
  · rintro z ⟨h1, h2⟩; exact ⟨(inv_pos.2 hR0).trans_le h1.1, (inv_pos.2 hR0).trans_le h2.1⟩
  · rintro ⟨w0, l, k, h⟩ ⟨hw0, hl, hk, -⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hw0
    obtain ⟨hl1, hl2⟩ := hl
    obtain ⟨hk1, hk2⟩ := hk
    simp only
    have hl0 : 0 < l := by linarith
    refine ⟨hw0, hl1, ?_, ?_⟩
    · rw [lt_div_iff₀ hl0]
      have : (1 - t) * l ≤ (1 - t) * 2 := mul_le_mul_of_nonneg_left hl2 (by linarith)
      have : 2 - 2 * t < 2 - 2 * β - c := by
        have := htc; linarith
      nlinarith
    · rw [div_lt_iff₀ hl0]
      have h1 : (2 - a) < t * (2 - 4 * β) := by rwa [div_lt_iff₀ hd0] at hta
      nlinarith
  intro α₁ hα₁
  obtain ⟨α, hα0, hαα, hαR, hS3α⟩ := hS3 α₁ hα₁
  refine ⟨α, hα0, hαα, fun z hz => hαR.trans_le hz.1.1, by linarith, ?_⟩
  -- result 48 for the single window
  obtain ⟨ν₄₈, hconv48, hmarg, hgraph⟩ := hmk 1 (fun _ => win) (fun _ => fvqf_win_ok k₀) ψ hψ
    PW hconvW
  have hFew : fve_FewF p ν'' := fvf_bulk_fresh_F hP hp0 hp1 (by linarith) (by linarith)
  have hconv' : fvt_ConvTo (fun k => fvt_Q p (ψ k)) (fvqf_f ψ win)
      (ν₄₈ : Measure (fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ))) := hconv48
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (q / 8) := ENNReal.ofReal_pos.2 (by linarith)
  have hRP := fvqc_reg_prob p hp hFew hLB ψ hψ.tendsto_atTop (fvqf_f ψ win)
    (fvqf_f_meas ψ win) (ν₄₈ : Measure (fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ))) hconv'
    (fvqf_Reg' win t R (bl / 2) α ν' (fvqf_Sθ β η) (Icc R⁻¹ R ×ˢ Icc R⁻¹ R) bl)
    (fvqf_G (fvqf_Sθ β η) t R (bl / 2) α bl (Icc R⁻¹ R ×ˢ Icc R⁻¹ R))
    (fvqf_hdet (fvqf_win_ok k₀) fvqf_offLattice ht ht1 hα0 (by positivity) (by linarith)
      (by linarith) (by linarith) hψ) hδ
  -- the bound on `ν(Gᶜ)`
  have hgraph' : (ν₄₈ : Measure (fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ)))
      {z | z.2 ≠ fun _ => fvt_contMark z.1 (fvqf_win k₀)} = 0 := hgraph
  have hGc := fvqf_Gc_le (PW : Measure (fvx_E 1)) k₀ _ hmarg hgraph' (β := β) (η := η)
    (R := R) ht hbl0 hα0
  have hnull : (PW : Measure (fvx_E 1)) {w | ¬ fvqf_Rg w} = 0 := ae_iff.1 hreg
  rw [hnull, zero_add] at hGc
  have hsum : (ν₄₈ : Measure (fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ)))
      (fvqf_G (fvqf_Sθ β η) t R (bl / 2) α bl (Icc R⁻¹ R ×ˢ Icc R⁻¹ R))ᶜ + ENNReal.ofReal (q / 8)
      < ENNReal.ofReal q := by
    calc _ ≤ ENNReal.ofReal (q / 4) + ENNReal.ofReal (q / 4) + ENNReal.ofReal (q / 4) +
          ENNReal.ofReal (q / 8) := by
          gcongr
          exact hGc.trans (add_le_add (add_le_add hS1.le hS2.le) hS3α.le)
      _ = ENNReal.ofReal (q / 4 + q / 4 + q / 4 + q / 8) := by
          rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;> positivity
      _ < ENNReal.ofReal q := (ENNReal.ofReal_lt_ofReal_iff hq).2 (by linarith)
  filter_upwards [hRP] with k hk
  have hle : fvt_Q p (ψ k) (fvqc_Reg (ψ k) win t R (bl / 2) α ν' (fvqf_Sθ β η)
      (Icc R⁻¹ R ×ˢ Icc R⁻¹ R) bl)ᶜ ≤ fvt_Q p (ψ k)
      (fvqf_Reg' win t R (bl / 2) α ν' (fvqf_Sθ β η) (Icc R⁻¹ R ×ˢ Icc R⁻¹ R) bl (ψ k))ᶜ := by
    calc _ ≤ fvt_Q p (ψ k) ((fvqf_Reg' win t R (bl / 2) α ν' (fvqf_Sθ β η)
          (Icc R⁻¹ R ×ˢ Icc R⁻¹ R) bl (ψ k))ᶜ ∪ (EmptyEvent (ψ k))ᶜ) := by
          refine measure_mono fun X hX => ?_
          by_cases hXE : X ∈ EmptyEvent (ψ k)
          · left
            simp only [fvqf_Reg', mem_compl_iff, mem_union, not_or, not_not]
            exact ⟨hX, hXE⟩
          · right; exact hXE
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [fvqf_Q_empty_compl, add_zero]
  exact hle.trans_lt (hk.trans hsum)

end FV
