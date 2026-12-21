import FV.Open48G3
import FV.Open48AC

/-!
# FV result 48, graph property: the component statement and its uniform form

* `fvp_g_OpenComp p hp0 hp1 ξ` (**open, paper-internal**): the component graph property. Along
  any admissible sequence `(M_j, l_j)` (`M_j → ∞`, `l_j` admissible) and any windows
  `w_j → win`, every limit `ν` of the joint laws of (block path `fvt_B M_j`, block mark in the
  window `w_j`) under `ℰ_{M_j}^{l_j}` whose path marginal is `≪ E` is carried by the graph of
  `w ↦ fvt_contMark w win`. (Paper: GMSI Cor. 6.8 under the no-burger law as reference,
  transferred by result 47 with the domination of 34a/34b; affine-window stability.)
* `fvp_g_comp_unif`: from `fvp_g_OpenComp`, result 46 and the block modulus: for a closed `F`
  disjoint from the graph and `q > 0`, a uniform thickening `F^δ` has component mass `≤ q` for
  all large admissible components and all windows within `δ` of `win` (Prokhorov argument as in
  `fvp_m_comp`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- **Open (paper-internal): the component graph property** (proof of Prop. `fv-transfer`,
l.4785–4813, component level, with the affine-window stability of l.4600–4661). -/
def fvp_g_OpenComp (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (ξ : ℝ) :
    Prop :=
  ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → ∀ win : ℝ × ℝ × ℝ, fvt_WinOK win →
    ∀ (M l : ℕ → ℕ) (ws : ℕ → ℝ × ℝ × ℝ), Tendsto M atTop atTop →
      (∀ j, fve_lOK ξ ε₀ (M j) (l j)) → Tendsto ws atTop (𝓝 win) →
      ∀ ν : ProbabilityMeasure (fvx_E 1 × (ℝ × ℝ × ℝ)),
        fvt_ConvTo (fun j => (mu p)[|fve_E ξ ε₁ (M j) (l j)]) (fun j => fvp_g_obs (M j) (ws j))
          (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) →
        (∀ E : Measure (fvx_E 1), fvt_IsE p hp0 hp1 E →
          (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))).map Prod.fst ≪ E) →
        (ν : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) {z | z.2 ≠ fvt_contMark z.1 win} = 0

lemma fvp_g_winOK_open : IsOpen {w : ℝ × ℝ × ℝ | fvt_WinOK w} := by
  have h1 : Continuous fun w : ℝ × ℝ × ℝ => w.1 := continuous_fst
  have h2 : Continuous fun w : ℝ × ℝ × ℝ => w.2.1 := continuous_fst.comp continuous_snd
  have h3 : Continuous fun w : ℝ × ℝ × ℝ => w.2.2 := continuous_snd.comp continuous_snd
  show IsOpen ({b : ℝ × ℝ × ℝ | 0 < b.1} ∩ ({b | b.1 < b.2.2} ∩ ({b | b.2.2 < b.2.1} ∩
    {b | b.2.1 < 1})))
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 h3).inter
    ((isOpen_lt h3 h2).inter (isOpen_lt h2 continuous_const)))

/-- Limits of the block path laws are `≪ E` (from result 46). -/
lemma fvp_g_ac_of_46 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {ξ ε₀ ε₁ : ℝ} (h46 : fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁) (M l : ℕ → ℕ)
    (hM : Tendsto M atTop atTop) (hl : ∀ j, fve_lOK ξ ε₀ (M j) (l j))
    (P : ProbabilityMeasure (fvx_E 1))
    (hP : fvt_ConvTo (fun j => (mu p)[|fve_E ξ ε₁ (M j) (l j)]) (fun j => fvt_B (M j))
      (P : Measure (fvx_E 1)))
    (E : Measure (fvx_E 1)) (hE : fvt_IsE p hp0 hp1 E) : (P : Measure (fvx_E 1)) ≪ E := by
  have key : ∀ A : Set (fvx_E 1), MeasurableSet A → E A = 0 → ∀ q : ℝ, 0 < q →
      (P : Measure (fvx_E 1)) A ≤ ENNReal.ofReal q := by
    intro A hA hEA q hq
    obtain ⟨C, hC⟩ := h46 E hE q hq
    obtain ⟨M', hM'P, hM'1, hM'C⟩ := hC M l hM hl P hP
    have h1 := fva_le_eps_add (P : Measure (fvx_E 1)) M' q hM'P hM'1 hA
    have h2 : M' A = 0 := by
      have := Measure.le_iff'.1 hM'C A
      rw [smul_apply, smul_eq_mul, hEA, mul_zero] at this
      exact le_antisymm this bot_le
    rwa [h2, add_zero] at h1
  intro A hEA
  obtain ⟨B, hAB, hB, hEB⟩ := exists_measurable_superset_of_null hEA
  refine measure_mono_null hAB (le_antisymm ?_ bot_le)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have := key B hB hEB ε (by exact_mod_cast hε)
  simpa using this

/-- **Uniform smallness of the components on thickenings of a closed set off the graph.** -/
theorem fvp_g_comp_unif (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {ξ : ℝ} (hC : fvp_g_OpenComp p hp0 hp1 ξ) {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁)
    (h46 : fvt_Stmt46 p hp0 hp1 ξ ε₀ ε₁) (hB : fvu_BlockOsc p ξ ε₀ ε₁)
    {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) {F : Set (fvx_E 1 × (ℝ × ℝ × ℝ))} (hF : IsClosed F)
    (hFb : F ⊆ {z | z.2 ≠ fvt_contMark z.1 win}) {q : ℝ} (hq : 0 < q) :
    ∃ m M₀ : ℕ, ∀ (M l : ℕ) (w : ℝ × ℝ × ℝ), M₀ ≤ M → fve_lOK ξ ε₀ M l →
      dist w win ≤ 1 / ((m : ℝ) + 1) →
      (mu p)[|fve_E ξ ε₁ M l] (fvp_g_obs M w ⁻¹' Metric.thickening (1 / ((m : ℝ) + 1)) F) ≤
        ENNReal.ofReal q := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 fvp_g_winOK_open win hw
  obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hη
  by_contra hcon
  push Not at hcon
  choose Ms ls ws hMs hls hws hgt using fun m : ℕ => hcon (m + m₁) m
  set κ : ℕ → Measure Seq := fun m => (mu p)[|fve_E ξ ε₁ (Ms m) (ls m)] with hκ
  have hne : ∀ m, mu p (fve_E ξ ε₁ (Ms m) (ls m)) ≠ 0 := by
    intro m h0
    have := hgt m
    rw [cond_eq_zero_of_meas_eq_zero h0] at this
    simp at this
  have hκp : ∀ m, IsProbabilityMeasure (κ m) := fun m => cond_isProbabilityMeasure (hne m)
  have hwsOK : ∀ m, fvt_WinOK (ws m) := by
    intro m
    refine hball (Metric.mem_ball.2 (lt_of_le_of_lt (hws m) (lt_of_le_of_lt ?_ hm₁)))
    have : (m₁ : ℝ) ≤ ((m + m₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left m₁ m
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hws_t : Tendsto ws atTop (𝓝 win) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun m => dist_nonneg) hws ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun m => Nat.le_add_right m m₁) tendsto_id)
  let obs : ℕ → Seq → fvx_E 1 × (ℝ × ℝ × ℝ) := fun m => fvp_g_obs (Ms m) (ws m)
  have hobs : ∀ m, Measurable (obs m) := fun m => fvp_g_obs_meas _ _
  let ν : ℕ → ProbabilityMeasure (fvx_E 1 × (ℝ × ℝ × ℝ)) := fun m =>
    ⟨(κ m).map (obs m), inferInstance⟩
  have hT0 : fvt_TightAlong κ (fun m => fvt_B (Ms m)) := by
    refine fvu_tight_of_osc κ _ (fun m => fvu_B_meas _) ?_ ?_
    · intro ε hε
      refine ⟨0, 0, fun n _ => ?_⟩
      simp [fvp_m_B_zero]
    · intro ε δ hε hδ
      obtain ⟨η', hη', M₀, hM₀⟩ := hB ε δ hε hδ
      exact ⟨η', hη', M₀, fun n hn => hM₀ _ (hn.trans (hMs n)) _ (hls n)⟩
  have hT : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E 1 × (ℝ × ℝ × ℝ))) : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) |
        μ ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    obtain ⟨K, hK, hKb⟩ := hT0 ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
    refine ⟨K ×ˢ fvp_k_box, hK.prod fvp_k_box_compact, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    show (κ n).map (obs n) (K ×ˢ fvp_k_box)ᶜ ≤ ε
    rw [Measure.map_apply (hobs n) (hK.prod fvp_k_box_compact).isClosed.measurableSet.compl]
    refine (measure_mono ?_).trans ((hKb n).trans (by rw [ENNReal.ofReal_toReal hεt]))
    intro X hX
    simp only [mem_preimage, mem_compl_iff, mem_prod, not_and_or] at hX
    rcases hX with h | h
    · exact h
    · exact absurd (fvp_g_blockMark_mem _ _ (hwsOK n)) h
  obtain ⟨ν', -, ψ, hψ, hconv⟩ :=
    (isCompact_closure_of_isTightMeasureSet hT).isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  have hN : Tendsto (fun j => Ms (ψ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (hψ.id_le j).trans (hMs _)) tendsto_id
  have hcv : fvt_ConvTo (fun j => (mu p)[|fve_E ξ ε₁ (Ms (ψ j)) (ls (ψ j))])
      (fun j => fvp_g_obs (Ms (ψ j)) (ws (ψ j))) (ν' : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) := by
    intro G
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) G).congr
      fun j => ?_
    show ∫ x, G x ∂((κ (ψ j)).map (obs (ψ j))) = _
    rw [integral_map (hobs _).aemeasurable G.continuous.aestronglyMeasurable]
  have hac : ∀ E : Measure (fvx_E 1), fvt_IsE p hp0 hp1 E →
      (ν' : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))).map Prod.fst ≪ E := by
    intro E hE
    have := fvp_g_ac_of_46 p hp0 hp1 h46 (fun j => Ms (ψ j)) (fun j => ls (ψ j)) hN
      (fun j => hls _) (ν'.map Prod.fst) (fun G => by
        have hG := hcv (G.compContinuous ⟨_, continuous_fst⟩)
        simp only [compContinuous_apply, ContinuousMap.coe_mk] at hG
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map measurable_fst.aemeasurable G.continuous.aestronglyMeasurable]
        exact hG) E hE
    simpa [ProbabilityMeasure.toMeasure_map] using this
  have h0 := hC ε₀ ε₁ hε₀ hε₁ win hw _ _ _ hN (fun j => hls _) (hws_t.comp hψ.tendsto_atTop)
    ν' hcv hac
  have hF0 : (ν' : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) F = 0 := measure_mono_null hFb h0
  have hge : ∀ m0 : ℕ, ENNReal.ofReal q ≤
      (ν' : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) (Metric.cthickening (1 / ((m0 : ℝ) + 1)) F) := by
    intro m0
    set V := Metric.cthickening (1 / ((m0 : ℝ) + 1)) F
    have hev : ∀ᶠ j in atTop, ENNReal.ofReal q ≤
        ((ν ∘ ψ) j : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) V := by
      filter_upwards [eventually_ge_atTop m0] with j hj
      have hlt := (hgt (ψ j)).le
      show ENNReal.ofReal q ≤ (κ (ψ j)).map (obs (ψ j)) V
      rw [Measure.map_apply (hobs _) Metric.isClosed_cthickening.measurableSet]
      refine hlt.trans (measure_mono (preimage_mono ?_))
      refine (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono ?_ F)
      have : (m0 : ℝ) ≤ ((ψ j + m₁ : ℕ) : ℝ) := by
        exact_mod_cast (hj.trans (hψ.id_le j)).trans (Nat.le_add_right _ _)
      gcongr
    calc ENNReal.ofReal q ≤ atTop.limsup fun j =>
          ((ν ∘ ψ) j : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) V :=
          le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv
          Metric.isClosed_cthickening
  have ht : Tendsto (fun m0 : ℕ => (ν' : Measure (fvx_E 1 × (ℝ × ℝ × ℝ)))
      (Metric.cthickening (1 / ((m0 : ℝ) + 1)) F)) atTop
      (𝓝 ((ν' : Measure (fvx_E 1 × (ℝ × ℝ × ℝ))) F)) :=
    (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow := ge_of_tendsto ht (Eventually.of_forall hge)
  rw [hF0] at hlow
  exact absurd (ENNReal.ofReal_pos.2 hq) (not_lt.2 hlow)

end FV
