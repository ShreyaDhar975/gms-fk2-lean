import FV.Open52C10

/-!
# FV §15 (`fvf_Core52`), part C11: (C-IV) regularization probability, reduction to the
deterministic sequential property

**`fvqc_reg_prob`.** Let `f k : Seq → S` be measurable (for the application: the rescaled
walk and the window marks of `ℚ_{ψ(k)}`), converging in law under `ℚ_{ψ(k)}` to `P`
(`fvt_ConvTo`), with `ψ k → ∞`. Let `Reg n` be any family of sets (for the application:
`fvqc_Reg` with chosen parameters) and `G ⊆ S` (the good set). Assume few `F`
(`fve_FewF p ν`, the polynomial lower bound for `P(E_n)`), and the deterministic sequential
property: whenever `m j → ∞` and `f (m j) (ω j) → s ∈ G`, then eventually `ω j` is regular,
or carries too many `F` (`fvqc_badF2`), or is not NF. Then for every `δ > 0`, eventually
`ℚ_{ψ(k)}(Reg(ψ k))ᶜ < P(Gᶜ) + δ`. In particular, if `P(Gᶜ) ≤ q` then
`liminf_k ℚ_{ψ(k)}(Reg) ≥ 1 − q`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- The non-NF event is `ℚₙ`-null. -/
lemma fvqc_Q_nonNF (p : unitInterval) (n : ℕ) : fvt_Q p n {X | ¬ VC.NF X} = 0 := by
  have h0 : mu p {X | ¬ VC.NF X} = 0 := ae_iff.1 (VC.ae_NF p)
  rw [fvt_Q, cond_apply (fve_ep_meas_empty n)]
  rw [measure_mono_null inter_subset_right h0, mul_zero]

/-- **(C-IV) Regularization probability from the deterministic sequential property.** -/
theorem fvqc_reg_prob (p : unitInterval) (hp : (p : ℝ) < 1) {ν : ℝ} (hFew : fve_FewF p ν)
    (hLB : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (-K) ≤ (mu p (EmptyEvent n)).toReal)
    {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop)
    (f : ℕ → Seq → S) (hf : ∀ k, Measurable (f k)) (P : Measure S) [IsProbabilityMeasure P]
    (hconv : fvt_ConvTo (fun k => fvt_Q p (ψ k)) f P)
    (Reg : ℕ → Set Seq) (G : Set S)
    (hdet : ∀ (m : ℕ → ℕ) (ω : ℕ → Seq) (s : S), Tendsto m atTop atTop → s ∈ G →
      Tendsto (fun j => f (m j) (ω j)) atTop (𝓝 s) →
      ∀ᶠ j in atTop, ω j ∈ Reg (ψ (m j)) ∨ ω j ∈ fvqc_badF2 (ψ (m j)) ν ∨ ¬ VC.NF (ω j))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, fvt_Q p (ψ k) (Reg (ψ k))ᶜ < P Gᶜ + δ := by
  have hprob : ∀ k, IsProbabilityMeasure (fvt_Q p (ψ k)) := fun k =>
    cond_isProbabilityMeasure (fve_ep_u_pos p hp (ψ k))
  set E : ℕ → Set Seq := fun k =>
    Reg (ψ k) ∪ fvqc_badF2 (ψ k) ν ∪ {X | ¬ VC.NF X} with hE
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have hev := fvqc_ecm_ev (fun k => fvt_Q p (ψ k)) f hf P hconv E G (by
    intro m ω s hm hs hc
    filter_upwards [hdet m ω s hm hs hc] with j hj
    rcases hj with hj | hj | hj
    · exact Or.inl (Or.inl hj)
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hj) hδ2
  have hbad := (fvqc_fewF_Q2 p hFew hLB).comp hψ
  have hbad' : ∀ᶠ k in atTop, fvt_Q p (ψ k) (fvqc_badF2 (ψ k) ν) < δ / 2 := by
    rcases eq_or_ne δ ⊤ with rfl | hδt
    · refine Eventually.of_forall fun k => ?_
      have := hprob k
      exact lt_of_lt_of_le (measure_lt_top _ _) (ENNReal.top_div_of_ne_top (by norm_num)).ge
    have hδt2 : δ / 2 ≠ ⊤ := ENNReal.div_ne_top hδt (by norm_num)
    have hpos : 0 < (δ / 2).toReal := ENNReal.toReal_pos hδ2.ne' hδt2
    filter_upwards [hbad.eventually (gt_mem_nhds hpos)] with k hk
    have := hprob k
    rw [← ENNReal.ofReal_toReal (measure_ne_top (fvt_Q p (ψ k)) _),
      ← ENNReal.ofReal_toReal (a := δ / 2) hδt2]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hk
  filter_upwards [hev, hbad'] with k h1 h2
  have hsub : (Reg (ψ k))ᶜ ⊆ (E k)ᶜ ∪ fvqc_badF2 (ψ k) ν ∪ {X | ¬ VC.NF X} := by
    intro X hX
    by_cases hb : X ∈ fvqc_badF2 (ψ k) ν
    · exact Or.inl (Or.inr hb)
    by_cases hn : ¬ VC.NF X
    · exact Or.inr hn
    refine Or.inl (Or.inl ?_)
    rintro ((hr | hr) | hr)
    · exact hX hr
    · exact hb hr
    · exact hn hr
  calc fvt_Q p (ψ k) (Reg (ψ k))ᶜ
      ≤ fvt_Q p (ψ k) ((E k)ᶜ ∪ fvqc_badF2 (ψ k) ν ∪ {X | ¬ VC.NF X}) := measure_mono hsub
    _ ≤ fvt_Q p (ψ k) (E k)ᶜ + fvt_Q p (ψ k) (fvqc_badF2 (ψ k) ν) +
          fvt_Q p (ψ k) {X | ¬ VC.NF X} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = fvt_Q p (ψ k) (E k)ᶜ + fvt_Q p (ψ k) (fvqc_badF2 (ψ k) ν) := by
        rw [fvqc_Q_nonNF, add_zero]
    _ < (P Gᶜ + δ / 2) + δ / 2 := ENNReal.add_lt_add h1 h2
    _ = P Gᶜ + δ := by rw [add_assoc, ENNReal.add_halves]

end FV
