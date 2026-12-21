import FV.NearFullLaw

/-!
# FV §15, `fvq_StmtBridge`, part 1: the simple Markov property of correlated Brownian motion

* `fvqa_indep4`: if `a₀ ⊥ f₀`, `a₁ ⊥ f₁` and `(a₀, f₀) ⊥ (a₁, f₁)`, then `(a₀, a₁) ⊥ (f₀, f₁)`.
* `fvqa_indep_stop_shift`: for a correlated Brownian motion `Z` (`IsCorrBM`) and a deterministic
  time `u ≥ 0`, the stopped path `Z(· ∧ u)` and the increment path `Z(u + ·) - Z(u)` are
  independent (from Mathlib's weak Markov property `IsPreBrownianReal.indepFun_shift` for the
  two driving Brownian motions, their independence, and the π-system of finite cylinders).
* `fvqa_markov_int`, `fvqa_markov_lint`: the resulting Fubini form of the Markov property.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- Combining independences: `(a₀, a₁) ⊥ (f₀, f₁)`. -/
lemma fvqa_indep4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β₀ β₁ γ₀ γ₁ : Type*} [MeasurableSpace β₀] [MeasurableSpace β₁] [MeasurableSpace γ₀]
    [MeasurableSpace γ₁] {a₀ : Ω → β₀} {a₁ : Ω → β₁} {f₀ : Ω → γ₀} {f₁ : Ω → γ₁}
    (ha₀ : Measurable a₀) (ha₁ : Measurable a₁) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (h₀ : IndepFun a₀ f₀ P) (h₁ : IndepFun a₁ f₁ P)
    (h₀₁ : IndepFun (fun ω => (a₀ ω, f₀ ω)) (fun ω => (a₁ ω, f₁ ω)) P) :
    IndepFun (fun ω => (a₀ ω, a₁ ω)) (fun ω => (f₀ ω, f₁ ω)) P := by
  rw [IndepFun_iff_Indep]
  set p1 : Set (Set Ω) := {s | ∃ A₀ A₁, MeasurableSet A₀ ∧ MeasurableSet A₁ ∧
    s = a₀ ⁻¹' A₀ ∩ a₁ ⁻¹' A₁}
  set p2 : Set (Set Ω) := {s | ∃ C₀ C₁, MeasurableSet C₀ ∧ MeasurableSet C₁ ∧
    s = f₀ ⁻¹' C₀ ∩ f₁ ⁻¹' C₁}
  have hpi1 : IsPiSystem p1 := by
    rintro _ ⟨A₀, A₁, hA₀, hA₁, rfl⟩ _ ⟨A₀', A₁', hA₀', hA₁', rfl⟩ _
    exact ⟨A₀ ∩ A₀', A₁ ∩ A₁', hA₀.inter hA₀', hA₁.inter hA₁', by ext; simp; tauto⟩
  have hpi2 : IsPiSystem p2 := by
    rintro _ ⟨A₀, A₁, hA₀, hA₁, rfl⟩ _ ⟨A₀', A₁', hA₀', hA₁', rfl⟩ _
    exact ⟨A₀ ∩ A₀', A₁ ∩ A₁', hA₀.inter hA₀', hA₁.inter hA₁', by ext; simp; tauto⟩
  have hg1 : MeasurableSpace.comap (fun ω => (a₀ ω, a₁ ω)) inferInstance = generateFrom p1 := by
    refine le_antisymm ?_ (generateFrom_le ?_)
    · rw [← measurable_iff_comap_le]
      refine Measurable.prodMk (m := generateFrom p1) ?_ ?_
      · intro A hA
        exact measurableSet_generateFrom ⟨A, univ, hA, .univ, by simp⟩
      · intro A hA
        exact measurableSet_generateFrom ⟨univ, A, .univ, hA, by simp⟩
    · rintro _ ⟨A₀, A₁, hA₀, hA₁, rfl⟩
      exact ⟨A₀ ×ˢ A₁, hA₀.prod hA₁, rfl⟩
  have hg2 : MeasurableSpace.comap (fun ω => (f₀ ω, f₁ ω)) inferInstance = generateFrom p2 := by
    refine le_antisymm ?_ (generateFrom_le ?_)
    · rw [← measurable_iff_comap_le]
      refine Measurable.prodMk (m := generateFrom p2) ?_ ?_
      · intro A hA
        exact measurableSet_generateFrom ⟨A, univ, hA, .univ, by simp⟩
      · intro A hA
        exact measurableSet_generateFrom ⟨univ, A, .univ, hA, by simp⟩
    · rintro _ ⟨A₀, A₁, hA₀, hA₁, rfl⟩
      exact ⟨A₀ ×ˢ A₁, hA₀.prod hA₁, rfl⟩
  refine IndepSets.indep (measurable_iff_comap_le.1 (ha₀.prodMk ha₁))
    (measurable_iff_comap_le.1 (hf₀.prodMk hf₁)) hpi1 hpi2 hg1 hg2 ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A₀, A₁, hA₀, hA₁, rfl⟩ ⟨C₀, C₁, hC₀, hC₁, rfl⟩
  have e1 := h₀₁.measure_inter_preimage_eq_mul _ _ (hA₀.prod hC₀) (hA₁.prod hC₁)
  have e2 := h₀₁.measure_inter_preimage_eq_mul _ _ (hA₀.prod MeasurableSet.univ)
    (hA₁.prod MeasurableSet.univ)
  have e3 := h₀₁.measure_inter_preimage_eq_mul _ _ (MeasurableSet.univ.prod hC₀)
    (MeasurableSet.univ.prod hC₁)
  have e4 := h₀.measure_inter_preimage_eq_mul _ _ hA₀ hC₀
  have e5 := h₁.measure_inter_preimage_eq_mul _ _ hA₁ hC₁
  simp only [mk_preimage_prod, preimage_univ, inter_univ, univ_inter] at e1 e2 e3
  have : a₀ ⁻¹' A₀ ∩ a₁ ⁻¹' A₁ ∩ (f₀ ⁻¹' C₀ ∩ f₁ ⁻¹' C₁) =
      a₀ ⁻¹' A₀ ∩ f₀ ⁻¹' C₀ ∩ (a₁ ⁻¹' A₁ ∩ f₁ ⁻¹' C₁) := by ext; simp; tauto
  rw [this, e1, e2, e3, e4, e5]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {Z : Ω → PathL}

lemma fvqa_measurable_stop (u : ℝ) : Measurable (stopR u) :=
  (continuous_stopR.comp (continuous_const.prodMk continuous_id)).measurable

lemma fvqa_measurable_shift (u : ℝ) : Measurable (shiftR u) :=
  (continuous_shiftR.comp (continuous_const.prodMk continuous_id)).measurable

/-- The finite-dimensional independence behind the Markov property. -/
lemma fvqa_indep_fdd [IsProbabilityMeasure P] {B : Fin 4 → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (c₀ c₁ : ℝ≥0) {ι₀ ι₁ κ₀ κ₁ : Type*} [Countable ι₀] [Countable ι₁] [Countable κ₀]
    [Countable κ₁] (s₀ : ι₀ → Iic c₀) (s₁ : ι₁ → Iic c₁) (r₀ : κ₀ → ℝ≥0) (r₁ : κ₁ → ℝ≥0) :
    IndepFun (fun ω => ((fun i => B 0 (s₀ i) ω), (fun i => B 1 (s₁ i) ω)))
      (fun ω => ((fun k => B 0 (c₀ + r₀ k) ω - B 0 c₀ ω),
        (fun k => B 1 (c₁ + r₁ k) ω - B 1 c₁ ω))) P := by
  -- the four vectors and their measurable modifications
  have ma₀ : AEMeasurable (fun ω => fun i => B 0 (s₀ i) ω) P :=
    AEMeasurable.of_eval fun i => (hB 0).aemeasurable _
  have ma₁ : AEMeasurable (fun ω => fun i => B 1 (s₁ i) ω) P :=
    AEMeasurable.of_eval fun i => (hB 1).aemeasurable _
  have mf₀ : AEMeasurable (fun ω => fun k => B 0 (c₀ + r₀ k) ω - B 0 c₀ ω) P :=
    AEMeasurable.of_eval fun k => ((hB 0).aemeasurable _).sub ((hB 0).aemeasurable _)
  have mf₁ : AEMeasurable (fun ω => fun k => B 1 (c₁ + r₁ k) ω - B 1 c₁ ω) P :=
    AEMeasurable.of_eval fun k => ((hB 1).aemeasurable _).sub ((hB 1).aemeasurable _)
  -- the elementary independences
  have i₀ : IndepFun (fun ω => fun i => B 0 (s₀ i) ω)
      (fun ω => fun k => B 0 (c₀ + r₀ k) ω - B 0 c₀ ω) P :=
    ((hB 0).toIsPreBrownianReal.indepFun_shift c₀).symm.comp
      (φ := fun g i => g (s₀ i)) (ψ := fun g k => g (r₀ k))
      (Measurable.of_eval fun _ => measurable_pi_apply _)
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  have i₁ : IndepFun (fun ω => fun i => B 1 (s₁ i) ω)
      (fun ω => fun k => B 1 (c₁ + r₁ k) ω - B 1 c₁ ω) P :=
    ((hB 1).toIsPreBrownianReal.indepFun_shift c₁).symm.comp
      (φ := fun g i => g (s₁ i)) (ψ := fun g k => g (r₁ k))
      (Measurable.of_eval fun _ => measurable_pi_apply _)
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  have i₀₁ : IndepFun
      (fun ω => ((fun i => B 0 (s₀ i) ω), (fun k => B 0 (c₀ + r₀ k) ω - B 0 c₀ ω)))
      (fun ω => ((fun i => B 1 (s₁ i) ω), (fun k => B 1 (c₁ + r₁ k) ω - B 1 c₁ ω))) P :=
    (hind.indepFun (show (0 : Fin 4) ≠ 1 by decide)).comp
      (φ := fun g => ((fun i => g (s₀ i)), (fun k => g (c₀ + r₀ k) - g c₀)))
      (ψ := fun g => ((fun i => g (s₁ i)), (fun k => g (c₁ + r₁ k) - g c₁)))
      ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
        (Measurable.of_eval fun k => (measurable_pi_apply (c₀ + r₀ k)).sub (measurable_pi_apply c₀)))
      ((Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
        (Measurable.of_eval fun k => (measurable_pi_apply (c₁ + r₁ k)).sub (measurable_pi_apply c₁)))
  have j₀ := i₀.congr ma₀.ae_eq_mk mf₀.ae_eq_mk
  have j₁ := i₁.congr ma₁.ae_eq_mk mf₁.ae_eq_mk
  have j₀₁ := i₀₁.congr (ma₀.ae_eq_mk.prodMk mf₀.ae_eq_mk) (ma₁.ae_eq_mk.prodMk mf₁.ae_eq_mk)
  have := fvqa_indep4 ma₀.measurable_mk ma₁.measurable_mk mf₀.measurable_mk mf₁.measurable_mk
    j₀ j₁ j₀₁
  exact this.congr (ma₀.ae_eq_mk.prodMk ma₁.ae_eq_mk).symm
    (mf₀.ae_eq_mk.prodMk mf₁.ae_eq_mk).symm

lemma fvqa_toNNReal_shift {α u x : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    (α * (u + max x 0)).toNNReal = (α * u).toNNReal + (α * x).toNNReal := by
  rw [mul_add, Real.toNNReal_add (by positivity) (by positivity)]
  congr 1
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, mul_zero, Real.toNNReal_zero,
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hx)]
  · rw [max_eq_left hx]

/-- **Simple Markov property (independence form)**: `Z(· ∧ u) ⊥ Z(u + ·) - Z(u)`. -/
theorem fvqa_indep_stop_shift [IsProbabilityMeasure P] (hZ : IsCorrBM P p Z) {u : ℝ}
    (hu : 0 ≤ u) : IndepFun (fun ω => stopR u (Z ω)) (fun ω => shiftR u (Z ω)) P := by
  obtain ⟨hmeas, B, hB, hind, hrep⟩ := hZ
  set α := Sheffield.alpha (p : ℝ) with hαdef
  have hα : 0 ≤ α := le_max_right _ _
  set c₀ : ℝ≥0 := (α * u).toNNReal
  set c₁ : ℝ≥0 := u.toNNReal
  rw [IndepFun_iff_Indep]
  refine IndepSets.indep (p1 := (preimage fun ω => stopR u (Z ω)) '' fvn_cyl)
    (p2 := (preimage fun ω => shiftR u (Z ω)) '' fvn_cyl)
    (measurable_iff_comap_le.1 ((fvqa_measurable_stop u).comp hmeas))
    (measurable_iff_comap_le.1 ((fvqa_measurable_shift u).comp hmeas)) ?_ ?_
    (by rw [show (ContinuousMap.measurableSpace : MeasurableSpace PathL) = generateFrom fvn_cyl
          from fvn_cyl_gen, MeasurableSpace.comap_generateFrom])
    (by rw [show (ContinuousMap.measurableSpace : MeasurableSpace PathL) = generateFrom fvn_cyl
          from fvn_cyl_gen, MeasurableSpace.comap_generateFrom]) ?_
  · have := fvn_cyl_pi.comap (fun ω => stopR u (Z ω))
    convert this using 2
    simp [Set.image, eq_comm]
  · have := fvn_cyl_pi.comap (fun ω => shiftR u (Z ω))
    convert this using 2
    simp [Set.image, eq_comm]
  rw [IndepSets_iff]
  rintro _ _ ⟨S, ⟨F, BS, hBS, rfl⟩, rfl⟩ ⟨T, ⟨G, BT, hBT, rfl⟩, rfl⟩
  -- finite-dimensional representation
  have hs₀ : ∀ x : F, (α * min (x : ℝ) u).toNNReal ∈ Iic c₀ := fun x =>
    Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left (min_le_right _ _) hα)
  have hs₁ : ∀ x : F, (min (x : ℝ) u).toNNReal ∈ Iic c₁ := fun x =>
    Real.toNNReal_le_toNNReal (min_le_right _ _)
  have hI := fvqa_indep_fdd hB hind c₀ c₁ (fun x : F => ⟨_, hs₀ x⟩) (fun x : F => ⟨_, hs₁ x⟩)
    (fun x : G => (α * (x : ℝ)).toNNReal) (fun x : G => (x : ℝ).toNNReal)
  set V : Ω → (F → ℝ × ℝ) := fun ω x =>
    Lmap (B 0 (α * min (x : ℝ) u).toNNReal ω, B 1 (min (x : ℝ) u).toNNReal ω)
  set U : Ω → (G → ℝ × ℝ) := fun ω x =>
    Lmap (B 0 (c₀ + (α * (x : ℝ)).toNNReal) ω - B 0 c₀ ω,
      B 1 (c₁ + (x : ℝ).toNNReal) ω - B 1 c₁ ω)
  have hVU : IndepFun V U P := by
    refine hI.comp (φ := fun v x => Lmap (v.1 x, v.2 x)) (ψ := fun v x => Lmap (v.1 x, v.2 x))
      ?_ ?_
    · exact Measurable.of_eval fun x => continuous_Lmap.measurable.comp
        (((measurable_pi_apply x).comp measurable_fst).prodMk
          ((measurable_pi_apply x).comp measurable_snd))
    · exact Measurable.of_eval fun x => continuous_Lmap.measurable.comp
        (((measurable_pi_apply x).comp measurable_fst).prodMk
          ((measurable_pi_apply x).comp measurable_snd))
  set A : Set (F → ℝ × ℝ) := Set.pi univ fun x => BS x
  set A' : Set (G → ℝ × ℝ) := Set.pi univ fun x => BT x
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun x => hBS x x.2
  have hA' : MeasurableSet A' := MeasurableSet.univ_pi fun x => hBT x x.2
  have eS : (fun ω => stopR u (Z ω)) ⁻¹' {w : PathL | ∀ x ∈ F, w x ∈ BS x} =ᵐ[P] V ⁻¹' A := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hrep] with ω h
    simp only [mem_preimage, mem_ofPred_eq, stopR_apply, A, Set.mem_pi, mem_univ, true_implies,
      V, h, Subtype.forall]
  have eT : (fun ω => shiftR u (Z ω)) ⁻¹' {w : PathL | ∀ x ∈ G, w x ∈ BT x} =ᵐ[P] U ⁻¹' A' := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hrep] with ω h
    have key : ∀ x : ℝ, shiftR u (Z ω) x = Lmap (B 0 (c₀ + (α * x).toNNReal) ω - B 0 c₀ ω,
        B 1 (c₁ + x.toNNReal) ω - B 1 c₁ ω) := by
      intro x
      have e1 : (u + max x 0).toNNReal = u.toNNReal + x.toNNReal := by
        have := fvqa_toNNReal_shift (α := 1) (x := x) zero_le_one hu
        simpa using this
      rw [shiftR_apply, h, h, fvqa_toNNReal_shift hα hu, e1]
      simp only [Lmap, Prod.mk_sub_mk, Prod.mk.injEq, c₀, c₁]
      constructor <;> ring
    simp only [mem_preimage, mem_ofPred_eq, A', Set.mem_pi, mem_univ, true_implies, U, key,
      Subtype.forall]
  rw [measure_congr (eS.inter eT), measure_congr eS, measure_congr eT]
  exact hVU.measure_inter_preimage_eq_mul _ _ hA hA'

/-- **Simple Markov property, Fubini form (bounded real functionals).** -/
theorem fvqa_markov_int [IsProbabilityMeasure P] (hZ : IsCorrBM P p Z) {u : ℝ} (hu : 0 ≤ u)
    (K : PathL × PathL → ℝ) (hK : Measurable K) (hKb : ∃ C, ∀ q, |K q| ≤ C) :
    ∫ ω, K (stopR u (Z ω), shiftR u (Z ω)) ∂P =
      ∫ ω, ∫ ω', K (stopR u (Z ω), shiftR u (Z ω')) ∂P ∂P := by
  have hX : Measurable fun ω => stopR u (Z ω) := (fvqa_measurable_stop u).comp hZ.1
  have hY : Measurable fun ω => shiftR u (Z ω) := (fvqa_measurable_shift u).comp hZ.1
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1
    (fvqa_indep_stop_shift hZ hu)
  obtain ⟨C, hC⟩ := hKb
  have hint : Integrable K ((P.map fun ω => stopR u (Z ω)).prod (P.map fun ω => shiftR u (Z ω))) :=
    Integrable.of_bound hK.aestronglyMeasurable C (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hC q)
  calc ∫ ω, K (stopR u (Z ω), shiftR u (Z ω)) ∂P
      = ∫ q, K q ∂(P.map fun ω => (stopR u (Z ω), shiftR u (Z ω))) :=
        (integral_map (hX.prodMk hY).aemeasurable hK.aestronglyMeasurable).symm
    _ = ∫ s, ∫ w, K (s, w) ∂(P.map fun ω => shiftR u (Z ω)) ∂(P.map fun ω => stopR u (Z ω)) := by
        rw [hmap, integral_prod _ hint]
    _ = ∫ ω, ∫ w, K (stopR u (Z ω), w) ∂(P.map fun ω => shiftR u (Z ω)) ∂P :=
        integral_map hX.aemeasurable
          (hK.stronglyMeasurable.integral_prod_right' (ν := P.map fun ω => shiftR u (Z ω))).aestronglyMeasurable
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        exact integral_map hY.aemeasurable
          (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-- **Simple Markov property, Fubini form (nonnegative functionals).** -/
theorem fvqa_markov_lint [IsProbabilityMeasure P] (hZ : IsCorrBM P p Z) {u : ℝ} (hu : 0 ≤ u)
    (K : PathL × PathL → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ ω, K (stopR u (Z ω), shiftR u (Z ω)) ∂P =
      ∫⁻ ω, ∫⁻ ω', K (stopR u (Z ω), shiftR u (Z ω')) ∂P ∂P := by
  have hX : Measurable fun ω => stopR u (Z ω) := (fvqa_measurable_stop u).comp hZ.1
  have hY : Measurable fun ω => shiftR u (Z ω) := (fvqa_measurable_shift u).comp hZ.1
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1
    (fvqa_indep_stop_shift hZ hu)
  calc ∫⁻ ω, K (stopR u (Z ω), shiftR u (Z ω)) ∂P
      = ∫⁻ q, K q ∂(P.map fun ω => (stopR u (Z ω), shiftR u (Z ω))) :=
        (lintegral_map hK (hX.prodMk hY)).symm
    _ = ∫⁻ s, ∫⁻ w, K (s, w) ∂(P.map fun ω => shiftR u (Z ω)) ∂(P.map fun ω => stopR u (Z ω)) := by
        rw [hmap, lintegral_prod _ hK.aemeasurable]
    _ = ∫⁻ ω, ∫⁻ w, K (stopR u (Z ω), w) ∂(P.map fun ω => shiftR u (Z ω)) ∂P :=
        lintegral_map (hK.lintegral_prod_right') hX
    _ = _ := by
        refine lintegral_congr fun ω => ?_
        exact lintegral_map (hK.comp (measurable_const.prodMk measurable_id)) hY

end FV
