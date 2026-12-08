import FV.BrownianMeasure
import FV.BrownianExcPath

/-!
# FV §12–§13: measure-theoretic tools (no premises)

* `fvt_le_of_lintegral_le`: on a metric space, finite measures with `∫⁻ g dμ ≤ ∫⁻ g dν` for all
  bounded continuous `g ≥ 0` satisfy `μ ≤ ν`.
* `fvt_le_of_tendsto`: domination `μₙ ≤ c νₙ` passes to weak limits of finite measures.
* `fvt_tight_of_tendsto`: convergent sequences of probability measures on Polish spaces are tight.
* `fvt_stop t w = w(· ∧ t)`, `fvt_sub_limit`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

lemma fvt_le_of_lintegral_le {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : S →ᵇ ℝ≥0, ∫⁻ x, (g x : ℝ≥0∞) ∂μ ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂ν) : μ ≤ ν := by
  have hcl : ∀ F : Set S, IsClosed F → μ F ≤ ν F := by
    intro F hF
    have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed ν hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => h _
  have hms : ∀ A : Set S, MeasurableSet A → μ A ≤ ν A := by
    intro A hA
    rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ A)]
    refine iSup₂_le fun F hF => iSup_le fun hFc => (hcl F hFc).trans (measure_mono hF)
  intro A
  calc μ A ≤ μ (toMeasurable ν A) := measure_mono (subset_toMeasurable ν A)
    _ ≤ ν (toMeasurable ν A) := hms _ (measurableSet_toMeasurable ν A)
    _ = ν A := measure_toMeasurable A

lemma fvt_le_of_tendsto {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {μn νn : ℕ → FiniteMeasure S} {μ ν : FiniteMeasure S} (c : ℝ≥0)
    (hμ : Tendsto μn atTop (𝓝 μ)) (hν : Tendsto νn atTop (𝓝 ν))
    (hle : ∀ᶠ n in atTop, (μn n : Measure S) ≤ (c : ℝ≥0∞) • (νn n : Measure S)) :
    (μ : Measure S) ≤ (c : ℝ≥0∞) • (ν : Measure S) := by
  have : IsFiniteMeasure ((c : ℝ≥0∞) • (ν : Measure S)) := by
    constructor; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  apply fvt_le_of_lintegral_le
  intro g
  have h1 := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hμ) g
  have h2 := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hν) g
  rw [lintegral_smul_measure]
  refine le_of_tendsto_of_tendsto h1 (ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top)) ?_
  filter_upwards [hle] with n hn
  calc ∫⁻ x, (g x : ℝ≥0∞) ∂(μn n : Measure S) ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂((c : ℝ≥0∞) • (νn n : Measure S)) :=
        lintegral_mono' hn le_rfl
    _ = _ := lintegral_smul_measure _ _

/-- A convergent sequence of probability measures on a Polish space is tight. -/
lemma fvt_tight_of_tendsto {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] {μ : ℕ → ProbabilityMeasure S} {μl : ProbabilityMeasure S}
    (h : Tendsto μ atTop (𝓝 μl)) : IsTightMeasureSet (range fun n => (μ n : Measure S)) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable S
  have hK : IsCompact (insert μl (range μ)) := h.isCompact_insert_range
  have hc : IsCompact (closure (range μ)) :=
    hK.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hK.isClosed)
  have := isTightMeasureSet_of_isCompact_closure hc
  refine this.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨μ n, ⟨n, rfl⟩, rfl⟩

/-- `(t, s) ↦ s ∧ t` clamped to `[0,1]`. -/
def fvt_clamp : C(ℝ × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
  ⟨fun q => projIcc 0 1 zero_le_one (min (q.2 : ℝ) q.1),
    continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).min continuous_fst)⟩

/-- The path stopped at time `t`: `s ↦ w(s ∧ t)`. -/
def fvt_stop (t : ℝ) (w : fvx_E 1) : fvx_E 1 := w.comp (fvt_clamp.curry t)

lemma fvt_stop_continuous (t : ℝ) : Continuous (fvt_stop t) :=
  ContinuousMap.continuous_precomp _

lemma fvt_stop_measurable (t : ℝ) : Measurable (fvt_stop t) :=
  (fvt_stop_continuous t).measurable

lemma fvt_stop_one (w : fvx_E 1) : fvt_stop 1 w = w := by
  ext s <;> simp [fvt_stop, fvt_clamp, min_eq_left s.2.2, projIcc_val]

lemma fvt_stop_stop {t t' : ℝ} (h : t ≤ t') (w : fvx_E 1) :
    fvt_stop t (fvt_stop t' w) = fvt_stop t w := by
  ext s <;> simp only [fvt_stop, fvt_clamp, ContinuousMap.comp_apply, ContinuousMap.curry_apply,
      ContinuousMap.coe_mk] <;> congr 2 <;> apply Subtype.ext <;>
    simp only [Set.projIcc] <;> have := s.2.1 <;> have := s.2.2 <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

lemma fvt_stop_tendsto (w : fvx_E 1) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun k => fvt_stop (t k) w) atTop (𝓝 w) := by
  have h1 : Tendsto (fun k => fvt_clamp.curry (t k)) atTop (𝓝 (fvt_clamp.curry 1)) :=
    (fvt_clamp.curry.continuous.tendsto 1).comp ht
  have h2 := ((ContinuousMap.continuous_postcomp w).tendsto _).comp h1
  have e : w.comp (fvt_clamp.curry 1) = w := fvt_stop_one w
  rw [e] at h2
  exact h2

lemma fvt_lim_le_limsup {f : ℕ → ℝ≥0∞} {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {L : ℝ≥0∞}
    (h : Tendsto (f ∘ ψ) atTop (𝓝 L)) : L ≤ limsup f atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hev : ∀ᶠ j in atTop, b < f (ψ j) := h.eventually (lt_mem_nhds hb)
  have hfr : ∃ᶠ n in atTop, b ≤ f n := by
    rw [frequently_atTop]
    intro n
    obtain ⟨j, hj⟩ := (hev.and (eventually_ge_atTop n)).exists
    exact ⟨ψ j, hj.2.trans (hψ.id_le j), hj.1.le⟩
  exact le_limsup_of_frequently_le hfr

/-- Weak subsequential limits of sub-measures of a convergent sequence. -/
lemma fvt_sub_limit {S : Type*} [MetricSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] {Pn : ℕ → ProbabilityMeasure S} {P : ProbabilityMeasure S}
    (hP : Tendsto Pn atTop (𝓝 P)) (Mn : ℕ → Measure S) (hle : ∀ n, Mn n ≤ Pn n) {a : ℝ≥0∞}
    (ha0 : 0 < a) (ha : ∀ n, a ≤ Mn n univ) :
    ∃ (ψ : ℕ → ℕ) (M : Measure S), StrictMono ψ ∧ IsFiniteMeasure M ∧ M ≤ P ∧ a ≤ M univ ∧
      ∀ g : S →ᵇ ℝ≥0, Tendsto (fun j => ∫⁻ x, (g x : ℝ≥0∞) ∂(Mn (ψ j))) atTop
        (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂M)) := by
  have hm1 : ∀ n, Mn n univ ≤ 1 := fun n => (hle n univ).trans prob_le_one
  have hm0 : ∀ n, Mn n univ ≠ 0 := fun n => (ha0.trans_le (ha n)).ne'
  have hmt : ∀ n, Mn n univ ≠ ⊤ := fun n => ((hm1 n).trans_lt ENNReal.one_lt_top).ne
  have ha1 : a ≤ 1 := (ha 0).trans (hm1 0)
  have hat : a ≠ ⊤ := (ha1.trans_lt ENNReal.one_lt_top).ne
  -- normalized measures
  have hprob : ∀ n, IsProbabilityMeasure ((Mn n univ)⁻¹ • Mn n) := fun n =>
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (hm0 n) (hmt n)]⟩
  let ν : ℕ → ProbabilityMeasure S := fun n => ⟨_, hprob n⟩
  have hνle : ∀ n, (ν n : Measure S) ≤ a⁻¹ • (Pn n : Measure S) := by
    intro n A
    show ((Mn n univ)⁻¹ • Mn n) A ≤ (a⁻¹ • (Pn n : Measure S)) A
    simp only [smul_apply, smul_eq_mul]
    gcongr
    · exact ha n
    · exact hle n
  have hPt := fvt_tight_of_tendsto hP
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure S) : Measure S) | μ ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hPt ⊢
    intro ε hε
    obtain ⟨K, hK, hKb⟩ := hPt (a * ε) (ENNReal.mul_pos ha0.ne' hε.ne')
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    calc (ν n : Measure S) Kᶜ ≤ (a⁻¹ • (Pn n : Measure S)) Kᶜ := hνle n _
      _ = a⁻¹ * (Pn n : Measure S) Kᶜ := by rw [smul_apply, smul_eq_mul]
      _ ≤ a⁻¹ * (a * ε) := by gcongr; exact hKb _ ⟨n, rfl⟩
      _ = ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0.ne' hat, one_mul]
  obtain ⟨ν0, -, ψ1, hψ1, hν1⟩ :=
    (isCompact_closure_of_isTightMeasureSet hT).isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  -- masses
  have hbd : ∀ j, (Mn (ψ1 j) univ).toReal ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm1 _)⟩
  obtain ⟨c, hc, ψ2, hψ2, hc2⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (0 : ℝ) 1) hbd
  rw [closure_Icc] at hc
  set ψ := ψ1 ∘ ψ2
  have hmass : Tendsto (fun j => Mn (ψ j) univ) atTop (𝓝 (ENNReal.ofReal c)) := by
    have := (ENNReal.tendsto_ofReal hc2)
    refine this.congr fun j => ?_
    simp [Function.comp, ψ, ENNReal.ofReal_toReal (hmt _)]
  have hνψ : Tendsto (ν ∘ ψ) atTop (𝓝 ν0) := hν1.comp hψ2.tendsto_atTop
  have hac : a.toReal ≤ c := ge_of_tendsto hc2 (Eventually.of_forall fun j =>
    ENNReal.toReal_mono (hmt _) (ha _))
  have hc0 : ENNReal.ofReal c ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact lt_of_lt_of_le (ENNReal.toReal_pos ha0.ne' hat) hac
  have hfin : IsFiniteMeasure (ENNReal.ofReal c • (ν0 : Measure S)) := by
    constructor; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- integral convergence
  have hint : ∀ g : S →ᵇ ℝ≥0, Tendsto (fun j => ∫⁻ x, (g x : ℝ≥0∞) ∂(Mn (ψ j))) atTop
      (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂(ENNReal.ofReal c • (ν0 : Measure S)))) := by
    intro g
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hνψ) g
    have h2 := ENNReal.Tendsto.mul hmass (Or.inl hc0) h1 (Or.inr ENNReal.ofReal_ne_top)
    rw [lintegral_smul_measure, smul_eq_mul]
    refine h2.congr fun j => ?_
    change Mn (ψ j) univ * ∫⁻ x, (g x : ℝ≥0∞) ∂((Mn (ψ j) univ)⁻¹ • Mn (ψ j)) = _
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (hm0 _) (hmt _),
      one_mul]
  refine ⟨ψ, ENNReal.ofReal c • (ν0 : Measure S), hψ1.comp hψ2, hfin, ?_, ?_, ?_⟩
  rotate_left
  · rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hat).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hac
  · exact hint
  · apply fvt_le_of_lintegral_le
    intro g
    have h3 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1
      (hP.comp (hψ1.comp hψ2).tendsto_atTop)) g
    exact le_of_tendsto_of_tendsto' (hint g) h3 fun j => lintegral_mono' (hle _) le_rfl

lemma fvt_stop_lint_meas (t : ℝ) (g : fvx_E 1 →ᵇ ℝ≥0) :
    Measurable fun x => ((g (fvt_stop t x) : ℝ≥0) : ℝ≥0∞) :=
  (ENNReal.continuous_coe.comp (g.continuous.comp (fvt_stop_continuous t))).measurable

lemma fvt_stop_lint_tendsto (μ : Measure (fvx_E 1)) [IsFiniteMeasure μ] (g : fvx_E 1 →ᵇ ℝ≥0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun k => ∫⁻ x, (g (fvt_stop (t k) x) : ℝ≥0∞) ∂μ) atTop
      (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂μ)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist g 0 : ℝ≥0∞))
    (fun k => fvt_stop_lint_meas (t k) g)
    (fun k => ae_of_all _ fun x => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g _))
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    (ae_of_all _ fun x => (ENNReal.continuous_coe.tendsto _).comp
      ((g.continuous.tendsto x).comp (fvt_stop_tendsto x ht)))

/-- **The closing argument of Proposition `ed-full-ac`** (l.4545-4567), abstract form. `P_n → P`;
for each `i`, sub-measures `M^i_n ≤ P_n` of mass eventually `≥ a`, whose integrals of
`g(w(· ∧ t_i))` are asymptotically bounded by `C ∫ g(w(· ∧ t_i)) dE`, `t_i < 1`, `t_i → 1`.
Then there is `M ≤ P`, of mass `≥ a`, with `M ≤ C E`. -/
theorem fvt_ac_close {Pn : ℕ → ProbabilityMeasure (fvx_E 1)} {P : ProbabilityMeasure (fvx_E 1)}
    (hP : Tendsto Pn atTop (𝓝 P)) (E : Measure (fvx_E 1)) [IsFiniteMeasure E] {a : ℝ≥0∞}
    (ha0 : 0 < a) (C : ℝ≥0) (Mi : ℕ → ℕ → Measure (fvx_E 1)) (hle : ∀ i n, Mi i n ≤ Pn n)
    (hmass : ∀ i, ∀ᶠ n in atTop, a ≤ Mi i n univ) (t : ℕ → ℝ) (ht1 : ∀ i, t i < 1)
    (ht : Tendsto t atTop (𝓝 1))
    (hdom : ∀ i (g : fvx_E 1 →ᵇ ℝ≥0),
      limsup (fun n => ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂(Mi i n)) atTop ≤
        C * ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂E) :
    ∃ M : Measure (fvx_E 1), M ≤ P ∧ a ≤ M univ ∧ M ≤ (C : ℝ≥0∞) • E := by
  have ha1 : a ≤ 1 := by
    obtain ⟨n, hn⟩ := (hmass 0).exists
    exact hn.trans ((hle 0 n univ).trans prob_le_one)
  -- step 0: mass bound for every `n`
  let Mi' : ℕ → ℕ → Measure (fvx_E 1) := fun i n => if a ≤ Mi i n univ then Mi i n else Pn n
  have hle' : ∀ i n, Mi' i n ≤ Pn n := fun i n => by
    simp only [Mi']; split_ifs
    · exact hle i n
    · exact le_rfl
  have hmass' : ∀ i n, a ≤ Mi' i n univ := fun i n => by
    simp only [Mi']; split_ifs with h
    · exact h
    · simpa using ha1
  have hev : ∀ i, ∀ᶠ n in atTop, Mi' i n = Mi i n := fun i => (hmass i).mono fun n hn => by
    simp only [Mi', hn, ite_true]
  -- step 1: limits for each `i`
  have step1 : ∀ i, ∃ M : Measure (fvx_E 1), IsFiniteMeasure M ∧ M ≤ P ∧ a ≤ M univ ∧
      ∀ g : fvx_E 1 →ᵇ ℝ≥0, ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂M ≤
        C * ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂E := by
    intro i
    obtain ⟨ψ, M, hψ, hMf, hMP, hMa, hconv⟩ := fvt_sub_limit hP (Mi' i) (hle' i) ha0 (hmass' i)
    refine ⟨M, hMf, hMP, hMa, fun g => ?_⟩
    let g' : fvx_E 1 →ᵇ ℝ≥0 := g.compContinuous ⟨fvt_stop (t i), fvt_stop_continuous _⟩
    have h1 := hconv g'
    have h2 := fvt_lim_le_limsup (f := fun n => ∫⁻ x, (g' x : ℝ≥0∞) ∂(Mi' i n)) hψ h1
    refine h2.trans (le_of_eq_of_le ?_ (hdom i g))
    exact limsup_congr ((hev i).mono fun n hn => by rw [hn]; rfl)
  choose M hMf hMP hMa hMd using step1
  -- step 2: a limit of the `M i`
  obtain ⟨ψ, Mω, hψ, hMfω, hMPω, hMaω, hconvω⟩ :=
    fvt_sub_limit (tendsto_const_nhds (x := P)) M hMP ha0 hMa
  refine ⟨Mω, hMPω, hMaω, ?_⟩
  -- step 3: domination at every `t k`
  have step3 : ∀ k (g : fvx_E 1 →ᵇ ℝ≥0), ∫⁻ x, (g (fvt_stop (t k) x) : ℝ≥0∞) ∂Mω ≤
      C * ∫⁻ x, (g (fvt_stop (t k) x) : ℝ≥0∞) ∂E := by
    intro k g
    let g' : fvx_E 1 →ᵇ ℝ≥0 := g.compContinuous ⟨fvt_stop (t k), fvt_stop_continuous _⟩
    have hlim := hconvω g'
    have hev2 : ∀ᶠ j in atTop, t k ≤ t (ψ j) :=
      ((ht.comp hψ.tendsto_atTop).eventually (lt_mem_nhds (ht1 k))).mono fun j hj => hj.le
    refine le_of_tendsto hlim (hev2.mono fun j hj => ?_)
    have := hMd (ψ j) g'
    simp only [g', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      fvt_stop_stop hj] at this
    exact this
  -- step 4: let `t k → 1`
  have hfinE : IsFiniteMeasure ((C : ℝ≥0∞) • E) := by
    constructor; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  apply fvt_le_of_lintegral_le
  intro g
  rw [lintegral_smul_measure, smul_eq_mul]
  exact le_of_tendsto_of_tendsto' (fvt_stop_lint_tendsto Mω g ht)
    (ENNReal.Tendsto.const_mul (fvt_stop_lint_tendsto E g ht) (Or.inr ENNReal.coe_ne_top))
    (step3 · g)

end FV
