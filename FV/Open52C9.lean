import FV.Open52C8

/-!
# FV §15 (`fvf_Core52`), part C9: (C-IV-a) the extended continuous mapping lemma

**`fvqc_ecm`.** Suppose `fvt_ConvTo μ f P` (weak convergence of the laws of `f n` under the
probability measures `μ n` to the probability measure `P` on a pseudo-metric space `S`), and let
`E n ⊆ Ω`, `G ⊆ S` be arbitrary sets. Assume the *deterministic sequential property*: for every
sequence of indices `m j → ∞` and points `ω j` with `f (m j) (ω j) → s ∈ G`, eventually
`ω j ∈ E (m j)`. Then `limsup_n μ n (E n)ᶜ ≤ P Gᶜ` (outer measures, no measurability of `E n`,
`G` needed).

This is the abstract probabilistic step of (C-IV): it turns the deterministic statement
"(path, marks) → good limit, few `F`, NF ⇒ eventually regular" into
`liminf ℚ_ψ(k)(Reg ∪ Bad) ≥ P(good)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal

noncomputable section

namespace FV

section ECM

variable {Ω S : Type*} [MeasurableSpace Ω] [PseudoMetricSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S]

/-- Packaging a probability measure. -/
def fvqc_pm {T : Type*} [MeasurableSpace T] (ν : Measure T) (h : IsProbabilityMeasure ν) :
    ProbabilityMeasure T := ⟨ν, h⟩

/-- Weak convergence in the `fvt_ConvTo` sense, as convergence of pushforward probability
measures. -/
lemma fvqc_convTo_tendsto (μ : ℕ → Measure Ω) [hμ : ∀ n, IsProbabilityMeasure (μ n)]
    (f : ℕ → Ω → S) (hf : ∀ n, Measurable (f n)) (P : Measure S) [IsProbabilityMeasure P]
    (h : fvt_ConvTo μ f P) :
    ∃ (νs : ℕ → ProbabilityMeasure S) (ν : ProbabilityMeasure S),
      (∀ n, (νs n : Measure S) = (μ n).map (f n)) ∧ (ν : Measure S) = P ∧
      Tendsto νs atTop (𝓝 ν) := by
  refine ⟨fun n => fvqc_pm ((μ n).map (f n))
      ((Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 (hμ n)),
    fvqc_pm P inferInstance, fun n => rfl, rfl, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  refine (h F).congr fun n => ?_
  change ∫ ω, F (f n ω) ∂(μ n) = ∫ s, F s ∂((μ n).map (f n))
  rw [integral_map (hf n).aemeasurable F.continuous.aestronglyMeasurable]

/-- **Extended continuous mapping lemma** (limsup form). -/
theorem fvqc_ecm (μ : ℕ → Measure Ω) [hμ : ∀ n, IsProbabilityMeasure (μ n)]
    (f : ℕ → Ω → S) (hf : ∀ n, Measurable (f n)) (P : Measure S) [IsProbabilityMeasure P]
    (h : fvt_ConvTo μ f P) (E : ℕ → Set Ω) (G : Set S)
    (hdet : ∀ (m : ℕ → ℕ) (ω : ℕ → Ω) (s : S), Tendsto m atTop atTop → s ∈ G →
      Tendsto (fun j => f (m j) (ω j)) atTop (𝓝 s) → ∀ᶠ j in atTop, ω j ∈ E (m j)) :
    limsup (fun n => μ n (E n)ᶜ) atTop ≤ P Gᶜ := by
  set A : ℕ → Set S := fun k => closure (⋃ n ∈ Ici k, f n '' (E n)ᶜ) with hA
  have hAc : ∀ k, IsClosed (A k) := fun k => isClosed_closure
  have hAanti : Antitone A := by
    intro k l hkl
    refine closure_mono ?_
    refine iUnion₂_mono' fun n hn => ⟨n, le_trans hkl hn, le_rfl⟩
  obtain ⟨νs, ν, hνs, hν, hlim⟩ := fvqc_convTo_tendsto μ f hf P h
  -- step 1: for every `k`, `limsup μ n (E n)ᶜ ≤ P (A k)`
  have hstep : ∀ k, limsup (fun n => μ n (E n)ᶜ) atTop ≤ P (A k) := by
    intro k
    have hpm := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hAc k)
    rw [hν] at hpm
    refine le_trans ?_ hpm
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [hνs]
    rw [Measure.map_apply (hf n) (hAc k).measurableSet]
    refine measure_mono fun ω hω => ?_
    exact subset_closure (mem_iUnion₂.2 ⟨n, hn, ω, hω, rfl⟩)
  -- step 2: continuity from above
  have hinter : P (⋂ k, A k) = ⨅ k, P (A k) :=
    hAanti.measure_iInter (fun k => (hAc k).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
  -- step 3: `⋂ A k ⊆ Gᶜ`
  have hsub : (⋂ k, A k) ⊆ Gᶜ := by
    intro s hs hsG
    have hk : ∀ k : ℕ, ∃ n, k ≤ n ∧ ∃ ω, ω ∉ E n ∧ dist (f n ω) s < 1 / ((k : ℝ) + 1) := by
      intro k
      have hsk := mem_iInter.1 hs k
      obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.1 hsk (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨n, hn, ω, hω, rfl⟩ := mem_iUnion₂.1 hy
      exact ⟨n, hn, ω, hω, by rw [dist_comm]; exact hdy⟩
    choose m hm ω hω hd using hk
    have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
    have hconv : Tendsto (fun j => f (m j) (ω j)) atTop (𝓝 s) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun j => dist_nonneg) (fun j => (hd j).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨j, hj⟩ := (hdet m ω s hmt hsG hconv).exists
    exact hω j hj
  calc limsup (fun n => μ n (E n)ᶜ) atTop ≤ ⨅ k, P (A k) := le_iInf hstep
    _ = P (⋂ k, A k) := hinter.symm
    _ ≤ P Gᶜ := measure_mono hsub

/-- **Extended continuous mapping lemma** (eventual form): for every `δ > 0`, eventually
`μ n (E n)ᶜ < P Gᶜ + δ`. -/
theorem fvqc_ecm_ev (μ : ℕ → Measure Ω) [hμ : ∀ n, IsProbabilityMeasure (μ n)]
    (f : ℕ → Ω → S) (hf : ∀ n, Measurable (f n)) (P : Measure S) [IsProbabilityMeasure P]
    (h : fvt_ConvTo μ f P) (E : ℕ → Set Ω) (G : Set S)
    (hdet : ∀ (m : ℕ → ℕ) (ω : ℕ → Ω) (s : S), Tendsto m atTop atTop → s ∈ G →
      Tendsto (fun j => f (m j) (ω j)) atTop (𝓝 s) → ∀ᶠ j in atTop, ω j ∈ E (m j))
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∀ᶠ n in atTop, μ n (E n)ᶜ < P Gᶜ + δ := by
  have hle := fvqc_ecm μ f hf P h E G hdet
  have hlt : P Gᶜ < P Gᶜ + δ := ENNReal.lt_add_right (measure_ne_top _ _) hδ.ne'
  exact eventually_lt_of_limsup_lt (hle.trans_lt hlt)

end ECM

end FV
