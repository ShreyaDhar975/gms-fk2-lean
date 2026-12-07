import Mathlib

/-!
# FV §2.2: domination and mixtures (Lemmas `lem:bi-domination`, `lem:bi-mixtures`)

Pure measure theory on a metric space `S`.

FAITHFULNESS NOTES.
* `lem:bi-domination` is stated for a metric space `S` with its Borel σ-algebra (the paper: Polish;
  completeness and separability are not needed). The constant `C_ε` is in `ℝ≥0`.
  The "subsequence" is `P ∘ φ` for an arbitrary `φ : ℕ → ℕ` (not even monotone).
* `lem:bi-mixtures`: `S` a separable metric space (the paper: Polish; separability is used for
  sequential compactness of the space of probability measures). A *mixture* of `𝒦ₙ` is
  `Πₙ.bind κₙ` for a probability measure `Πₙ` on some measurable space and a Markov-type kernel
  `κₙ` taking values in `𝒦ₙ` `Πₙ`-a.e. (the paper's `∫ ν Πₙ(dν)` is the case `κ = id`). A
  "component limit" is a weak limit of `νⱼ ∈ 𝒦_{nⱼ}` with `nⱼ → ∞`. `R` may be any measure.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- If `M ≤ P`, `P` a probability measure and `M(S) ≥ 1 − ε`, then `P(B) ≤ ε + M(B)`. -/
lemma fva_le_eps_add {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (M : Measure S) (ε : ℝ) (hMP : M ≤ P) (hM : ENNReal.ofReal (1 - ε) ≤ M univ)
    {B : Set S} (hB : MeasurableSet B) : P B ≤ ENNReal.ofReal ε + M B := by
  have h1 : P B + P Bᶜ = 1 := by rw [measure_add_measure_compl hB, measure_univ]
  have h2 : M B + M Bᶜ = M univ := measure_add_measure_compl hB
  have h3 : M Bᶜ ≤ P Bᶜ := Measure.le_iff'.1 hMP _
  have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (ε + (1 - ε)) := by norm_num
      _ ≤ _ := ENNReal.ofReal_add_le
  have : P B + P Bᶜ ≤ ENNReal.ofReal ε + M B + P Bᶜ := by
    calc P B + P Bᶜ = 1 := h1
      _ ≤ ENNReal.ofReal ε + M univ := h4.trans (by gcongr)
      _ = ENNReal.ofReal ε + M B + M Bᶜ := by rw [← h2, add_assoc]
      _ ≤ _ := by gcongr
  exact ENNReal.le_of_add_le_add_right (measure_ne_top P _) this

/-- The limit part of `lem:bi-domination` for closed sets. -/
lemma fva_dom_closed {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : ℕ → ProbabilityMeasure S) (ε : ℝ) (C : ℝ≥0) (Q : ℕ → ProbabilityMeasure S)
    (M : ℕ → Measure S) (hMP : ∀ n, M n ≤ P n) (hM : ∀ n, ENNReal.ofReal (1 - ε) ≤ M n univ)
    (hMQ : ∀ n, M n ≤ (C : ℝ≥0∞) • (Q n : Measure S)) (φ : ℕ → ℕ) (Pl Ql : ProbabilityMeasure S)
    (hP : Tendsto (P ∘ φ) atTop (𝓝 Pl)) (hQ : Tendsto (Q ∘ φ) atTop (𝓝 Ql))
    {F : Set S} (hF : IsClosed F) (hQF : (Ql : Measure S) F = 0) :
    (Pl : Measure S) F ≤ ENNReal.ofReal ε := by
  have key : ∀ δ : ℝ, 0 < δ → (Pl : Measure S) F ≤
      ENNReal.ofReal ε + (C : ℝ≥0∞) * (Ql : Measure S) (Metric.cthickening δ F) := by
    intro δ hδ
    set U := Metric.thickening δ F
    set V := Metric.cthickening δ F
    have hpt : ∀ k, ((P ∘ φ) k : Measure S) U ≤
        ENNReal.ofReal ε + (C : ℝ≥0∞) * ((Q ∘ φ) k : Measure S) V := by
      intro k
      have hU : MeasurableSet U := Metric.isOpen_thickening.measurableSet
      calc ((P ∘ φ) k : Measure S) U ≤ ENNReal.ofReal ε + M (φ k) U :=
            fva_le_eps_add _ _ ε (hMP _) (hM _) hU
        _ ≤ ENNReal.ofReal ε + (C : ℝ≥0∞) * ((Q ∘ φ) k : Measure S) U := by
            gcongr
            have := Measure.le_iff'.1 (hMQ (φ k)) U
            simpa [smul_apply, smul_eq_mul] using this
        _ ≤ _ := by
            gcongr
            exact Metric.thickening_subset_cthickening δ F
    calc (Pl : Measure S) F ≤ (Pl : Measure S) U :=
          measure_mono (Metric.self_subset_thickening hδ F)
      _ ≤ atTop.liminf fun k => ((P ∘ φ) k : Measure S) U :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP Metric.isOpen_thickening
      _ ≤ atTop.liminf fun k => ENNReal.ofReal ε + (C : ℝ≥0∞) * ((Q ∘ φ) k : Measure S) V :=
          liminf_le_liminf (Eventually.of_forall hpt)
      _ ≤ atTop.limsup fun k => ENNReal.ofReal ε + (C : ℝ≥0∞) * ((Q ∘ φ) k : Measure S) V :=
          liminf_le_limsup
      _ = ENNReal.ofReal ε +
            (C : ℝ≥0∞) * atTop.limsup (fun k => ((Q ∘ φ) k : Measure S) V) := by
          rw [limsup_const_add atTop (fun k => (C : ℝ≥0∞) * ((Q ∘ φ) k : Measure S) V)
            (ENNReal.ofReal ε) (by isBoundedDefault) (by isBoundedDefault),
            ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]
      _ ≤ _ := by
          gcongr
          exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ Metric.isClosed_cthickening
  have hlim : Tendsto (fun δ => ENNReal.ofReal ε + (C : ℝ≥0∞) *
      (Ql : Measure S) (Metric.cthickening δ F)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal ε)) := by
    have h0 : Tendsto (fun δ => (Ql : Measure S) (Metric.cthickening δ F)) (𝓝 0) (𝓝 0) := by
      rw [← hQF]
      exact tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF
    have h1 := (ENNReal.Tendsto.const_mul (h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (Or.inr ENNReal.coe_ne_top) : Tendsto _ _ (𝓝 ((C : ℝ≥0∞) * 0)))
    rw [mul_zero] at h1
    simpa using tendsto_const_nhds.add h1
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)

/-- **Lemma `lem:bi-domination`** (domination of most of a probability measure). Let `Pₙ` be
probability measures on `S`, and suppose that for every `ε > 0` there are `C_ε < ∞`, a tight family
of probability measures `Q_n^ε` and measures `M_n^ε` with `M_n^ε ≤ Pₙ`, `M_n^ε(S) ≥ 1 − ε` and
`M_n^ε ≤ C_ε Q_n^ε`. Then `(Pₙ)` is tight; and for every such choice (for a given `ε`), if along a
subsequence `Pₙ ⇒ P` and `Q_n^ε ⇒ Q^ε`, then `P(A) ≤ ε` for every Borel `A` with `Q^ε(A) = 0`. -/
theorem fva_bi_domination {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : ℕ → ProbabilityMeasure S)
    (hdom : ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ≥0) (Q : ℕ → ProbabilityMeasure S) (M : ℕ → Measure S),
      IsTightMeasureSet (range fun n => (Q n : Measure S)) ∧
      ∀ n, M n ≤ P n ∧ ENNReal.ofReal (1 - ε) ≤ M n univ ∧ M n ≤ (C : ℝ≥0∞) • (Q n : Measure S)) :
    IsTightMeasureSet (range fun n => (P n : Measure S)) ∧
    ∀ (ε : ℝ) (C : ℝ≥0) (Q : ℕ → ProbabilityMeasure S) (M : ℕ → Measure S),
      (∀ n, M n ≤ P n ∧ ENNReal.ofReal (1 - ε) ≤ M n univ ∧
        M n ≤ (C : ℝ≥0∞) • (Q n : Measure S)) →
      ∀ (φ : ℕ → ℕ) (Pl Ql : ProbabilityMeasure S), Tendsto (P ∘ φ) atTop (𝓝 Pl) →
        Tendsto (Q ∘ φ) atTop (𝓝 Ql) → ∀ A : Set S, MeasurableSet A →
          (Ql : Measure S) A = 0 → (Pl : Measure S) A ≤ ENNReal.ofReal ε := by
  refine ⟨?_, ?_⟩
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro η hη
    rcases eq_or_ne η ⊤ with rfl | hηt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    set e := η.toReal
    have he : 0 < e := ENNReal.toReal_pos hη.ne' hηt
    obtain ⟨C, Q, M, hQ, hM⟩ := hdom (e / 2) (by linarith)
    set b : ℝ≥0∞ := ENNReal.ofReal (e / 2) / ((C : ℝ≥0∞) + 1)
    have hb : 0 < b := ENNReal.div_pos (by simp; linarith) (by simp)
    obtain ⟨K, hK, hKQ⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hQ) b hb
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hQn := hKQ _ ⟨n, rfl⟩
    have hCb : (C : ℝ≥0∞) * b ≤ ENNReal.ofReal (e / 2) := by
      calc (C : ℝ≥0∞) * b ≤ ((C : ℝ≥0∞) + 1) * b := by gcongr; exact le_self_add
        _ = ENNReal.ofReal (e / 2) :=
            ENNReal.mul_div_cancel (by simp) (by simp)
    calc (P n : Measure S) Kᶜ ≤ ENNReal.ofReal (e / 2) + M n Kᶜ :=
          fva_le_eps_add _ _ _ (hM n).1 (hM n).2.1 hK.isClosed.measurableSet.compl
      _ ≤ ENNReal.ofReal (e / 2) + (C : ℝ≥0∞) * (Q n : Measure S) Kᶜ := by
          gcongr
          have := Measure.le_iff'.1 (hM n).2.2 Kᶜ
          simpa [smul_apply, smul_eq_mul] using this
      _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := by
          gcongr; exact (by gcongr : (C : ℝ≥0∞) * _ ≤ (C : ℝ≥0∞) * b).trans hCb
      _ = η := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves, ENNReal.ofReal_toReal hηt]
  · intro ε C Q M hM φ Pl Ql hP hQ A hA hQA
    by_contra hlt
    push Not at hlt
    obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) hlt
    have hQF : (Ql : Measure S) F = 0 := measure_mono_null hFA hQA
    have := fva_dom_closed P ε C Q M (fun n => (hM n).1) (fun n => (hM n).2.1)
      (fun n => (hM n).2.2) φ Pl Ql hP hQ hFc hQF
    exact absurd this (not_le.2 hF)

/-- A component of a mixture charging a set: if `Π.bind κ (U) > d` and `κ x ∈ 𝒦` a.e., some
`ν ∈ 𝒦` has `ν(U) > d`. -/
lemma fva_mix_component {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (Pi : Measure X) [IsProbabilityMeasure Pi] (κ : ProbabilityTheory.Kernel X S)
    (K : Set (ProbabilityMeasure S)) (hκ : ∀ᵐ x ∂Pi, ∃ ν ∈ K, κ x = (ν : Measure S))
    {U : Set S} (hUm : MeasurableSet U) {d : ℝ≥0∞} (hU : d < Pi.bind κ U) :
    ∃ ν ∈ K, d < (ν : Measure S) U := by
  by_contra hno
  push Not at hno
  have hle : ∀ᵐ x ∂Pi, κ x U ≤ d := by
    filter_upwards [hκ] with x ⟨ν, hν, hx⟩
    rw [hx]; exact hno ν hν
  have : Pi.bind κ U ≤ d :=
    calc Pi.bind κ U ≤ ∫⁻ x, κ x U ∂Pi := Measure.bind_apply_le κ.measurable.aemeasurable hUm
      _ ≤ ∫⁻ _, d ∂Pi := lintegral_mono_ae hle
      _ = d := by simp
  exact absurd hU (not_lt.2 this)

/-- Core of `lem:bi-mixtures`: closed sets null for all component limits are null for all mixture
limits. -/
lemma fva_mix_closed {S : Type*} [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [BorelSpace S] (K : ℕ → Set (ProbabilityMeasure S))
    (htight : IsTightMeasureSet {μ : Measure S | ∃ n, ∃ ν ∈ K n, (ν : Measure S) = μ})
    (νbar : ℕ → ProbabilityMeasure S)
    (hmix : ∀ n, ∃ (X : Type) (_mX : MeasurableSpace X) (Pi : Measure X)
      (κ : ProbabilityTheory.Kernel X S), IsProbabilityMeasure Pi ∧
      (∀ᵐ x ∂Pi, ∃ ν ∈ K n, κ x = (ν : Measure S)) ∧ (νbar n : Measure S) = Pi.bind κ)
    {F : Set S} (hF : IsClosed F)
    (hcomp : ∀ (m : ℕ → ℕ) (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S),
      Tendsto m atTop atTop → (∀ j, ν j ∈ K (m j)) → Tendsto ν atTop (𝓝 μ) →
        (μ : Measure S) F = 0)
    (φ : ℕ → ℕ) (μbar : ProbabilityMeasure S) (hφ : StrictMono φ)
    (hlim : Tendsto (νbar ∘ φ) atTop (𝓝 μbar)) : (μbar : Measure S) F = 0 := by
  by_contra hne
  set c := (μbar : Measure S) F
  have hc0 : 0 < c := pos_iff_ne_zero.2 hne
  have hct : c ≠ ⊤ := measure_ne_top _ _
  set d := c / 3
  have hd0 : 0 < d := ENNReal.div_pos hne (by simp)
  have h2d : 2 * d < c := by
    have : 2 * d = c * (2 / 3) := by
      simp only [d]; rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    rw [this]
    calc c * (2 / 3) < c * 1 := by
          gcongr
          exact ENNReal.div_lt_of_lt_mul (by norm_num)
      _ = c := mul_one c
  -- step 1: components charging thickenings
  have hstep : ∀ m : ℕ, ∃ k, m ≤ k ∧ ∃ ν ∈ K (φ k),
      d < (ν : Measure S) (Metric.thickening (1 / ((m : ℝ) + 1)) F) := by
    intro m
    set U := Metric.thickening (1 / ((m : ℝ) + 1)) F
    have hU : IsOpen U := Metric.isOpen_thickening
    have h1 : c ≤ atTop.liminf fun k => ((νbar ∘ φ) k : Measure S) U :=
      (measure_mono (Metric.self_subset_thickening (by positivity) F)).trans
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU)
    have hev : ∀ᶠ k in atTop, 2 * d < ((νbar ∘ φ) k : Measure S) U :=
      eventually_lt_of_lt_liminf (h2d.trans_le h1) (by isBoundedDefault)
    obtain ⟨k, hk⟩ := (hev.and (eventually_ge_atTop m)).exists
    obtain ⟨X, _, Pi, κ, hPi, hκ, heq⟩ := hmix (φ k)
    have hlt : d < Pi.bind κ U := by
      rw [← heq]
      calc d < 2 * d := by
            rw [two_mul]
            exact ENNReal.lt_add_right (ENNReal.div_ne_top hct (by norm_num)) hd0.ne'
        _ < _ := hk.1
    exact ⟨k, hk.2, fva_mix_component Pi κ (K (φ k)) hκ hU.measurableSet hlt⟩
  choose kk hkk ν hνK hν using hstep
  -- step 2: Prokhorov
  have hT : IsTightMeasureSet {μ : Measure S | ∃ μ' ∈ range ν, (μ' : Measure S) = μ} :=
    htight.subset (by
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨φ (kk m), ν m, hνK m, rfl⟩)
  have hcpt := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨μ, -, ψ, hψ, hconv⟩ := hcpt.isSeqCompact (fun m => subset_closure ⟨m, rfl⟩)
  have hm : Tendsto (fun j => φ (kk (ψ j))) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    exact (hψ.id_le j).trans ((hkk (ψ j)).trans (hφ.id_le _))
  have hμF := hcomp (fun j => φ (kk (ψ j))) (ν ∘ ψ) μ hm (fun j => hνK (ψ j)) hconv
  -- step 3: the limit charges every closed thickening
  have hge : ∀ m0 : ℕ, d ≤ (μ : Measure S) (Metric.cthickening (1 / ((m0 : ℝ) + 1)) F) := by
    intro m0
    set V := Metric.cthickening (1 / ((m0 : ℝ) + 1)) F
    have hev : ∀ᶠ j in atTop, d ≤ ((ν ∘ ψ) j : Measure S) V := by
      filter_upwards [eventually_ge_atTop m0] with j hj
      refine (hν (ψ j)).le.trans (measure_mono ?_)
      refine (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono ?_ F)
      have : (m0 : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    calc d ≤ atTop.limsup fun j => ((ν ∘ ψ) j : Measure S) V :=
          le_limsup_of_frequently_le hev.frequently (by isBoundedDefault)
      _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv
          Metric.isClosed_cthickening
  have ht : Tendsto (fun m0 : ℕ => (μ : Measure S) (Metric.cthickening (1 / ((m0 : ℝ) + 1)) F))
      atTop (𝓝 ((μ : Measure S) F)) :=
    (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  have := ge_of_tendsto ht (Eventually.of_forall hge)
  rw [hμF] at this
  exact absurd hd0 (not_lt.2 this)

/-- **Lemma `lem:bi-mixtures`** (mixtures of a uniformly tight family). Let `𝒦ₙ` be families of
probability measures on a separable metric space `S` whose union is uniformly tight, and let `ν̄ₙ`
be mixtures of measures in `𝒦ₙ`. (1) If every weak limit of `νⱼ ∈ 𝒦_{nⱼ}`, `nⱼ → ∞`, is absolutely
continuous with respect to a fixed measure `R`, then so is every subsequential limit of `ν̄ₙ`.
(2) If every such component limit gives full mass to a Borel set `G`, so does every mixture limit
(`G` need not be closed). -/
theorem fva_bi_mixtures {S : Type*} [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
    [BorelSpace S] (K : ℕ → Set (ProbabilityMeasure S))
    (htight : IsTightMeasureSet {μ : Measure S | ∃ n, ∃ ν ∈ K n, (ν : Measure S) = μ})
    (νbar : ℕ → ProbabilityMeasure S)
    (hmix : ∀ n, ∃ (X : Type) (_mX : MeasurableSpace X) (Pi : Measure X)
      (κ : ProbabilityTheory.Kernel X S), IsProbabilityMeasure Pi ∧
      (∀ᵐ x ∂Pi, ∃ ν ∈ K n, κ x = (ν : Measure S)) ∧ (νbar n : Measure S) = Pi.bind κ) :
    (∀ R : Measure S,
      (∀ (m : ℕ → ℕ) (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S),
        Tendsto m atTop atTop → (∀ j, ν j ∈ K (m j)) → Tendsto ν atTop (𝓝 μ) →
          (μ : Measure S) ≪ R) →
      ∀ (φ : ℕ → ℕ) (μbar : ProbabilityMeasure S), StrictMono φ →
        Tendsto (νbar ∘ φ) atTop (𝓝 μbar) → (μbar : Measure S) ≪ R) ∧
    (∀ G : Set S, MeasurableSet G →
      (∀ (m : ℕ → ℕ) (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S),
        Tendsto m atTop atTop → (∀ j, ν j ∈ K (m j)) → Tendsto ν atTop (𝓝 μ) →
          (μ : Measure S) Gᶜ = 0) →
      ∀ (φ : ℕ → ℕ) (μbar : ProbabilityMeasure S), StrictMono φ →
        Tendsto (νbar ∘ φ) atTop (𝓝 μbar) → (μbar : Measure S) Gᶜ = 0) := by
  -- a Borel set all of whose closed subsets are null for every component limit
  have gen : ∀ A : Set S, MeasurableSet A →
      (∀ (m : ℕ → ℕ) (ν : ℕ → ProbabilityMeasure S) (μ : ProbabilityMeasure S),
        Tendsto m atTop atTop → (∀ j, ν j ∈ K (m j)) → Tendsto ν atTop (𝓝 μ) →
          (μ : Measure S) A = 0) →
      ∀ (φ : ℕ → ℕ) (μbar : ProbabilityMeasure S), StrictMono φ →
        Tendsto (νbar ∘ φ) atTop (𝓝 μbar) → (μbar : Measure S) A = 0 := by
    intro A hA hcomp φ μbar hφ hlim
    by_contra hne
    obtain ⟨F, hFA, hFc, hF⟩ := hA.exists_lt_isClosed_of_ne_top (measure_ne_top _ _)
      (pos_iff_ne_zero.2 hne)
    have := fva_mix_closed K htight νbar hmix hFc
      (fun m ν μ hm hν hc => measure_mono_null hFA (hcomp m ν μ hm hν hc)) φ μbar hφ hlim
    rw [this] at hF
    exact lt_irrefl _ hF
  refine ⟨fun R hR φ μbar hφ hlim => ?_, fun G hG hcomp => gen Gᶜ hG.compl hcomp⟩
  intro A hRA
  obtain ⟨B, hAB, hB, hRB⟩ := exists_measurable_superset_of_null hRA
  exact measure_mono_null hAB
    (gen B hB (fun m ν μ hm hν hc => hR m ν μ hm hν hc hRB) φ μbar hφ hlim)

end FV
