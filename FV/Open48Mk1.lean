import FV.TransferDefs

/-!
# FV result 48, item (3): the abstract uniqueness / convergence engine

* `fvp_k_graph_unique`: two finite Borel measures on a product of Polish spaces with the same
  first marginal, both carried by the graph of the *same* (arbitrary, possibly non-measurable)
  map `G`, are equal (Lusin–Souslin: `Prod.fst` is injective on a Borel subset of a graph).
* `fvp_k_conv_iff`: `fvt_ConvTo` for measurable maps is weak convergence of the push-forward
  probability measures.
* `fvp_k_engine`: if the first components are tight and converge to `P`, the second components
  take values in a fixed compact set, and every subsequential joint limit is carried by the graph
  of `G`, then the joint laws converge to a law with first marginal `P` carried by that graph
  (paper, proof of Prop. `fv-transfer`, last paragraph: "The first marginal is `P`, which
  determines the joint limit").
* `fvp_k_graph_of_coords`: graph property for a finite family from the graph property of each
  coordinate.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

section graph

variable {S T : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]

lemma fvp_k_graph_aux (G : S → T) (ν : Measure (S × T)) (h : ν {z | z.2 ≠ G z.1} = 0) :
    ∃ M : Set (S × T), MeasurableSet M ∧ ν Mᶜ = 0 ∧ MeasurableSet (Prod.fst '' M) ∧
      ν.map Prod.fst (Prod.fst '' M)ᶜ = 0 ∧
      ∀ A : Set (S × T), MeasurableSet A → MeasurableSet (Prod.fst '' (A ∩ M)) ∧
        ν A = ν.map Prod.fst (Prod.fst '' (A ∩ M)) ∧
        ∀ w ∈ Prod.fst '' M, (w ∈ Prod.fst '' (A ∩ M) ↔ (w, G w) ∈ A) := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null h
  have hMg : ∀ z ∈ Nᶜ, z.2 = G z.1 := fun z hz => by
    by_contra hne; exact hz (hsub hne)
  have hinj : ∀ A : Set (S × T), InjOn Prod.fst (A ∩ Nᶜ) := by
    intro A z hz z' hz' he
    exact Prod.ext he (by rw [hMg z hz.2, hMg z' hz'.2, he])
  have him : ∀ A : Set (S × T), MeasurableSet A → MeasurableSet (Prod.fst '' (A ∩ Nᶜ)) :=
    fun A hA => (hA.inter hN.compl).image_of_measurable_injOn measurable_fst (hinj A)
  have hNc : ν Nᶜᶜ = 0 := by rwa [compl_compl]
  refine ⟨Nᶜ, hN.compl, hNc, by simpa using him univ MeasurableSet.univ, ?_, ?_⟩
  · rw [Measure.map_apply measurable_fst (by simpa using (him univ MeasurableSet.univ).compl)]
    refine measure_mono_null (fun z hz => ?_) hNc
    intro hzN
    exact hz ⟨z, hzN, rfl⟩
  · intro A hA
    refine ⟨him A hA, ?_, ?_⟩
    · rw [Measure.map_apply measurable_fst (him A hA), ← measure_inter_conull (s := A) hNc,
        ← measure_inter_conull (s := Prod.fst ⁻¹' (Prod.fst '' (A ∩ Nᶜ))) hNc]
      congr 1
      ext z
      constructor
      · rintro ⟨hzA, hzN⟩
        exact ⟨⟨z, ⟨hzA, hzN⟩, rfl⟩, hzN⟩
      · rintro ⟨⟨z', hz', he⟩, hzN⟩
        have : z' = z := hinj univ ⟨trivial, hz'.2⟩ ⟨trivial, hzN⟩ he
        exact ⟨this ▸ hz'.1, hzN⟩
    · rintro w ⟨z, hz, rfl⟩
      have hz2 := hMg z hz
      constructor
      · rintro ⟨z', hz', he⟩
        have : z' = z := hinj univ ⟨trivial, hz'.2⟩ ⟨trivial, hz⟩ he
        rw [← hz2]; exact this ▸ hz'.1
      · intro hA'
        refine ⟨z, ⟨?_, hz⟩, rfl⟩
        rw [← hz2] at hA'
        exact hA'

/-- **Uniqueness of graph-carried laws** with a given first marginal. -/
lemma fvp_k_graph_unique (G : S → T) (ν₁ ν₂ : Measure (S × T))
    (hm : ν₁.map Prod.fst = ν₂.map Prod.fst)
    (h₁ : ν₁ {z | z.2 ≠ G z.1} = 0) (h₂ : ν₂ {z | z.2 ≠ G z.1} = 0) : ν₁ = ν₂ := by
  obtain ⟨M₁, -, -, hM₁, hP₁, hA₁⟩ := fvp_k_graph_aux G ν₁ h₁
  obtain ⟨M₂, -, -, hM₂, hP₂, hA₂⟩ := fvp_k_graph_aux G ν₂ h₂
  set P := ν₁.map Prod.fst
  rw [← hm] at hP₂
  have hC : P (Prod.fst '' M₁ ∩ Prod.fst '' M₂)ᶜ = 0 := by
    rw [compl_inter]; exact measure_union_null hP₁ hP₂
  ext A hA
  obtain ⟨-, e₁, i₁⟩ := hA₁ A hA
  obtain ⟨-, e₂, i₂⟩ := hA₂ A hA
  rw [e₁, e₂, ← hm, ← measure_inter_conull (s := Prod.fst '' (A ∩ M₁)) hC,
    ← measure_inter_conull (s := Prod.fst '' (A ∩ M₂)) hC]
  congr 1
  ext w
  constructor
  · rintro ⟨hw, hw1, hw2⟩
    exact ⟨(i₂ w hw2).2 ((i₁ w hw1).1 hw), hw1, hw2⟩
  · rintro ⟨hw, hw1, hw2⟩
    exact ⟨(i₁ w hw1).2 ((i₂ w hw2).1 hw), hw1, hw2⟩

end graph

/-- The law of `f` under a probability measure `μ`, as a `ProbabilityMeasure`. -/
def fvp_k_law {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → S) : ProbabilityMeasure S :=
  ⟨μ.map f, inferInstance⟩

/-- `fvt_ConvTo` for measurable maps is weak convergence of the push-forwards. -/
lemma fvp_k_conv_iff {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (μ : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)]
    (f : ℕ → Ω → S) (hf : ∀ j, Measurable (f j)) (ν : ProbabilityMeasure S) :
    fvt_ConvTo μ f (ν : Measure S) ↔
      Tendsto (fun j => fvp_k_law (μ j) (f j)) atTop (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine forall_congr' fun F => ?_
  have e : ∀ j, ∫ ω, F (f j ω) ∂(μ j) = ∫ s, F s ∂((μ j).map (f j)) := fun j =>
    (integral_map (hf j).aemeasurable F.continuous.aestronglyMeasurable).symm
  simp only [e]
  rfl

section engine

variable {Ω S T : Type*} [MeasurableSpace Ω]
  [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]

/-- **The convergence engine** for item (3). -/
theorem fvp_k_engine (μ : ℕ → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)]
    (f : ℕ → Ω → S) (g : ℕ → Ω → T) (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (K : Set T) (hK : IsCompact K) (hgK : ∀ j ω, g j ω ∈ K)
    (htight : fvt_TightAlong μ f) (P : ProbabilityMeasure S) (hP : fvt_ConvTo μ f (P : Measure S))
    (G : S → T)
    (hgraph : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ν : ProbabilityMeasure (S × T),
      fvt_ConvTo (fun j => μ (ψ j)) (fun j ω => (f (ψ j) ω, g (ψ j) ω)) (ν : Measure (S × T)) →
      (ν : Measure (S × T)) {z | z.2 ≠ G z.1} = 0) :
    ∃ ν : ProbabilityMeasure (S × T),
      fvt_ConvTo μ (fun j ω => (f j ω, g j ω)) (ν : Measure (S × T)) ∧
      (ν : Measure (S × T)).map Prod.fst = P ∧ (ν : Measure (S × T)) {z | z.2 ≠ G z.1} = 0 := by
  set h : ℕ → Ω → S × T := fun j ω => (f j ω, g j ω) with hh
  have hhm : ∀ j, Measurable (h j) := fun j => (hf j).prodMk (hg j)
  let m : ℕ → ProbabilityMeasure (S × T) := fun j => fvp_k_law (μ j) (h j)
  -- tightness
  have hT : IsTightMeasureSet {((ρ : ProbabilityMeasure (S × T)) : Measure (S × T)) |
      ρ ∈ range m} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have key : ∀ ε' : ℝ, 0 < ε' → ∃ L : Set (S × T), IsCompact L ∧
        ∀ j, (m j : Measure (S × T)) Lᶜ ≤ ENNReal.ofReal ε' := by
      intro ε' hε'
      obtain ⟨KS, hKS, hb⟩ := htight ε' hε'
      refine ⟨KS ×ˢ K, hKS.prod hK, fun j => ?_⟩
      show (μ j).map (h j) (KS ×ˢ K)ᶜ ≤ _
      rw [Measure.map_apply (hhm j) (hKS.prod hK).isClosed.measurableSet.compl]
      refine (measure_mono fun ω hω => ?_).trans (hb j)
      intro hfK
      exact hω ⟨hfK, hgK j ω⟩
    by_cases hεt : ε = ⊤
    · obtain ⟨L, hL, -⟩ := key 1 one_pos
      exact ⟨L, hL, fun _ _ => hεt ▸ le_top⟩
    · obtain ⟨L, hL, hb⟩ := key ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
      refine ⟨L, hL, ?_⟩
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      simpa [ENNReal.ofReal_toReal hεt] using hb j
  have hcpt := isCompact_closure_of_isTightMeasureSet hT
  -- every subsequential limit has marginal `P` and is graph-carried
  have hlim : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ν : ProbabilityMeasure (S × T),
      Tendsto (m ∘ ψ) atTop (𝓝 ν) →
      (ν : Measure (S × T)).map Prod.fst = P ∧ (ν : Measure (S × T)) {z | z.2 ≠ G z.1} = 0 := by
    intro ψ hψ ν hν
    refine ⟨?_, hgraph ψ hψ ν ((fvp_k_conv_iff (fun j => μ (ψ j)) (fun j => h (ψ j))
      (fun j => hhm _) ν).2 hν)⟩
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν continuous_fst
    have h2 : Tendsto (fun j => fvp_k_law (μ (ψ j)) (f (ψ j))) atTop (𝓝 P) := by
      have := (fvp_k_conv_iff μ f hf P).1 hP
      exact this.comp hψ.tendsto_atTop
    have e : (fun j => ((m ∘ ψ) j).map Prod.fst) =
        (fun j => fvp_k_law (μ (ψ j)) (f (ψ j))) := by
      funext j
      apply Subtype.ext
      simp only [Function.comp, m]
      show ((μ (ψ j)).map (h (ψ j))).map Prod.fst = _
      rw [Measure.map_map measurable_fst (hhm _)]
      rfl
    rw [e] at h1
    have := tendsto_nhds_unique h1 h2
    rw [← this]
    rfl
  -- one limit point
  obtain ⟨ν₀, -, ψ₀, hψ₀, hν₀⟩ := hcpt.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  obtain ⟨hν₀m, hν₀g⟩ := hlim ψ₀ hψ₀ ν₀ hν₀
  -- the whole sequence converges to `ν₀`
  have hconv : Tendsto m atTop (𝓝 ν₀) := by
    by_contra hnc
    obtain ⟨U, hU, hfreq⟩ : ∃ U ∈ 𝓝 ν₀, ∃ᶠ j in atTop, m j ∉ U := by
      rw [tendsto_def] at hnc
      push Not at hnc
      obtain ⟨U, hU, hn⟩ := hnc
      refine ⟨U, hU, ?_⟩
      rw [← not_eventually]
      intro hev
      exact hn (by simpa [preimage] using hev)
    obtain ⟨ψ₁, hψ₁, hout⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ν, -, ψ₂, hψ₂, hν⟩ :=
      hcpt.isSeqCompact (fun n => subset_closure ⟨ψ₁ n, rfl⟩)
    have hν' : Tendsto (m ∘ (ψ₁ ∘ ψ₂)) atTop (𝓝 ν) := hν
    obtain ⟨hνm, hνg⟩ := hlim _ (hψ₁.comp hψ₂) ν hν'
    have hνe : ν = ν₀ := by
      apply Subtype.ext
      exact fvp_k_graph_unique G _ _ (hνm.trans hν₀m.symm) hνg hν₀g
    rw [hνe] at hν'
    obtain ⟨j, hj⟩ := (hν'.eventually hU).exists
    exact hout (ψ₂ j) hj
  exact ⟨ν₀, (fvp_k_conv_iff μ h hhm ν₀).2 hconv, hν₀m, hν₀g⟩

end engine

/-- Graph property of a finite family from that of every coordinate. -/
lemma fvp_k_graph_of_coords {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {k : ℕ}
    (G : Fin k → S → T) (ν : Measure (S × (Fin k → T)))
    (h : ∀ i, ν.map (fun z => (z.1, z.2 i)) {y | y.2 ≠ G i y.1} = 0) :
    ν {z | z.2 ≠ fun i => G i z.1} = 0 := by
  have hm : ∀ i, Measurable fun z : S × (Fin k → T) => (z.1, z.2 i) := fun i =>
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hi : ∀ i, ν ((fun z : S × (Fin k → T) => (z.1, z.2 i)) ⁻¹' {y | y.2 ≠ G i y.1}) = 0 := by
    intro i
    obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (h i)
    rw [Measure.map_apply (hm i) hN] at hN0
    exact measure_mono_null (preimage_mono hsub) hN0
  refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null hi)
  simp only [mem_iUnion, mem_preimage, mem_ofPred_eq]
  by_contra hall
  push Not at hall
  exact hz (funext hall)

end FV
