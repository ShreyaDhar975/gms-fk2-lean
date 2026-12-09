import FV.ExcExistRev

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

/-- the reflection `t ↦ T - t` of `[0,T]` -/
def fvy_refl (T : ℝ) : C(Icc (0 : ℝ) T, Icc (0 : ℝ) T) :=
  ⟨fun t => ⟨T - t, by constructor <;> linarith [t.2.1, t.2.2]⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

/-- reversal of paths on [0,T] -/
def fvy_revE (T : ℝ) (f : fvx_E T) : fvx_E T := f.comp (fvy_refl T)

lemma fvy_revE_measurable (T : ℝ) : Measurable (fvy_revE T) :=
  ContinuousMap.measurable_iff_eval.2 fun x => (continuous_eval_const (fvy_refl T x)).measurable

lemma fvy_ev_revE {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) (f : fvx_E T) :
    fvx_ev hT t (fvy_revE T f) = fvx_ev hT (T - t) f := by
  have h2 : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [fvx_ev, fvy_revE, ContinuousMap.comp_apply, projIcc_of_mem _ ht, projIcc_of_mem _ h2]
  rfl

/-- fdds at reversed times -/
lemma fvy_fdd_rev (ω T : ℝ) {α : Type*} [MeasurableSpace α] (Q : Measure α)
    (Y : α → ℝ → ℝ × ℝ) (hY : ∀ t, Measurable fun a => Y a t)
    (hfdd : ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ → 0 < τ 0 → τ (Fin.last j) < T →
      Q.map (fun a i => Y a (τ i)) = fvx_excLaw ω T τ)
    (j : ℕ) (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (h0 : 0 < τ 0)
    (hT : τ (Fin.last j) < T) :
    Q.map (fun a i => Y a (T - τ i)) = fvx_excLaw ω T τ := by
  set σ : Fin (j + 1) → ℝ := fun i => T - τ (Fin.rev i) with hσdef
  have hσ : StrictMono σ := fun a b hab => by
    have := hτ (Fin.rev_lt_rev.2 hab)
    simp only [σ]; linarith
  have hσ0 : 0 < σ 0 := by simp only [σ, Fin.rev_zero]; linarith
  have hσT : σ (Fin.last j) < T := by simp only [σ, Fin.rev_last]; linarith
  have hm1 : Measurable (fun a i => Y a (σ i)) := Measurable.of_eval fun i => hY _
  have hm2 : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have : (fun a i => Y a (T - τ i)) =
      (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) ∘ (fun a i => Y a (σ i)) := by
    funext a i; simp [σ]
  rw [this, ← Measure.map_map hm2 hm1, hfdd j σ hσ hσ0 hσT]
  exact fvy_excLaw_rev ω T τ

/-- rational interior times -/
abbrev fvy_I (T : ℝ) := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < T}

lemma fvy_cyl_eq (ω T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ → ℝ × ℝ) (hXm : ∀ t, Measurable fun o => X o t)
    (hfdd : ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ → 0 < τ 0 → τ (Fin.last j) < T →
      P.map (fun o i => X o (τ i)) = fvx_excLaw ω T τ) :
    P.map (fun o (q : fvy_I T) => X o (q.1 : ℝ)) =
      P.map (fun o (q : fvy_I T) => X o (T - (q.1 : ℝ))) := by
  have hm1 : Measurable (fun o (q : fvy_I T) => X o (q.1 : ℝ)) :=
    Measurable.of_eval fun q => hXm _
  have hm2 : Measurable (fun o (q : fvy_I T) => X o (T - (q.1 : ℝ))) :=
    Measurable.of_eval fun q => hXm _
  haveI : IsProbabilityMeasure (P.map fun o (q : fvy_I T) => X o (q.1 : ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  refine ext_of_generate_finite (measurableCylinders _) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by
      rw [Measure.map_apply hm1 MeasurableSet.univ, Measure.map_apply hm2 MeasurableSet.univ]
      simp)
  intro t ht
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
  rw [Measure.map_apply hm1 (MeasurableSet.cylinder s hS),
    Measure.map_apply hm2 (MeasurableSet.cylinder s hS)]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · congr 1
    ext o
    have : (∅ : Finset (fvy_I T)).restrict (fun q : fvy_I T => X o (q.1 : ℝ)) =
        (∅ : Finset (fvy_I T)).restrict (fun q : fvy_I T => X o (T - (q.1 : ℝ))) :=
      funext fun i => absurd i.2 (Finset.notMem_empty i.1)
    simp only [mem_preimage, mem_cylinder, this]
  obtain ⟨j, hj⟩ : ∃ j, s.card = j + 1 := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  set e := s.orderIsoOfFin hj
  set τ : Fin (j + 1) → ℝ := fun k => (((e k).1.1 : ℚ) : ℝ)
  have hτ : StrictMono τ := fun a b h => by
    have : e a < e b := e.strictMono h
    exact Rat.cast_lt.2 this
  have hτ0 : 0 < τ 0 := (e 0).1.2.1
  have hτT : τ (Fin.last j) < T := (e (Fin.last j)).1.2.2
  set g : (Fin (j + 1) → ℝ × ℝ) → (s → ℝ × ℝ) := fun w i => w (e.symm i)
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
  have hk1 : Measurable (fun o k => X o (τ k)) := Measurable.of_eval fun k => hXm _
  have hk2 : Measurable (fun o k => X o (T - τ k)) := Measurable.of_eval fun k => hXm _
  have e1 : (fun o (q : fvy_I T) => X o (q.1 : ℝ)) ⁻¹' cylinder s S =
      (fun o k => X o (τ k)) ⁻¹' (g ⁻¹' S) := by
    ext o
    simp only [mem_preimage, mem_cylinder]
    have : s.restrict (fun (q : fvy_I T) => X o (q.1 : ℝ)) = g (fun k => X o (τ k)) := by
      funext i; simp [g, τ]
    rw [this]
  have e2 : (fun o (q : fvy_I T) => X o (T - (q.1 : ℝ))) ⁻¹' cylinder s S =
      (fun o k => X o (T - τ k)) ⁻¹' (g ⁻¹' S) := by
    ext o
    simp only [mem_preimage, mem_cylinder]
    have : s.restrict (fun (q : fvy_I T) => X o (T - (q.1 : ℝ))) =
        g (fun k => X o (T - τ k)) := by
      funext i; simp [g, τ]
    rw [this]
  rw [e1, e2, ← Measure.map_apply hk1 (hg hS), ← Measure.map_apply hk2 (hg hS),
    hfdd j τ hτ hτ0 hτT, fvy_fdd_rev ω T P X hXm hfdd j τ hτ hτ0 hτT]

/-- paths vanishing at `0⁺` (on rational times) -/
def fvy_A (T : ℝ) : Set (fvy_I T → ℝ × ℝ) :=
  ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : fvy_I T,
    {v | (q.1 : ℝ) < 1 / ((m : ℝ) + 1) → ‖v q‖ ≤ 1 / ((n : ℝ) + 1)}

lemma fvy_A_meas (T : ℝ) : MeasurableSet (fvy_A T) := by
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => ?_
  by_cases hq : (q.1 : ℝ) < 1 / ((m : ℝ) + 1)
  · simp only [hq, true_implies]
    exact measurableSet_le (measurable_pi_apply q).norm measurable_const
  · simp only [hq, false_implies, setOf_true]
    exact MeasurableSet.univ

lemma fvy_mem_A {T : ℝ} (hT : 0 < T) (x : ℝ → ℝ × ℝ) (hc : ContinuousOn x (Iio T))
    (h0 : x 0 = 0) : (fun q : fvy_I T => x (q.1 : ℝ)) ∈ fvy_A T := by
  have hca : ContinuousAt x 0 := hc.continuousAt (Iio_mem_nhds hT)
  simp only [fvy_A, mem_iInter, mem_iUnion, mem_setOf_eq]
  intro n
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hca (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun q hq => ?_⟩
  have := hd (x := (q.1 : ℝ))
    (by rw [Real.dist_eq, sub_zero, abs_of_pos q.2.1]; exact hq.trans hm)
  rw [h0, dist_zero_right] at this
  exact this.le

lemma fvy_tendsto_of_A {T : ℝ} (hT : 0 < T) (x : ℝ → ℝ × ℝ) (hc : ContinuousOn x (Iio T))
    (hA : (fun q : fvy_I T => x (T - (q.1 : ℝ))) ∈ fvy_A T) :
    Tendsto x (𝓝[<] T) (𝓝 0) := by
  simp only [fvy_A, mem_iInter, mem_iUnion, mem_setOf_eq] at hA
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := hA n
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  refine ⟨min (1 / ((m : ℝ) + 1)) T, lt_min hm0 hT, fun t ht htd => ?_⟩
  rw [mem_Iio] at ht
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith), lt_min_iff] at htd
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hn
  by_contra hcon
  push_neg at hcon
  have hca : ContinuousAt x t := hc.continuousAt (Iio_mem_nhds ht)
  obtain ⟨η, hη, hd⟩ := Metric.continuousAt_iff.1 hca (‖x t‖ - 1 / ((n : ℝ) + 1)) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show max 0 (T - t - η) < min (min (T - t + η) (1 / ((m : ℝ) + 1))) T from by
      refine max_lt (lt_min (lt_min ?_ ?_) ?_) (lt_min (lt_min ?_ ?_) ?_) <;> linarith)
  simp only [max_lt_iff, lt_min_iff] at hq1 hq2
  have hqI : (0 : ℝ) < q ∧ (q : ℝ) < T := ⟨hq1.1, hq2.2⟩
  have h1 := hm ⟨q, hqI⟩ hq2.1.2
  have h2 := hd (x := T - q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h3 := norm_sub_norm_le (x t) (x (T - q))
  rw [dist_eq_norm] at h2
  have h4 : ‖x t - x (T - q)‖ = ‖x (T - q) - x t‖ := norm_sub_rev _ _
  simp only at h1
  linarith

theorem fvy_exists_of_fdd (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) {T : ℝ} (hT : 0 < T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ × ℝ) (hXm : ∀ t, Measurable fun o => X o t)
    (hcont : ∀ o, ContinuousOn (X o) (Iio T)) (h0 : ∀ᵐ o ∂P, X o 0 = 0)
    (hfdd : ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ → 0 < τ 0 → τ (Fin.last j) < T →
      P.map (fun o i => X o (τ i)) = fvx_excLaw ω T τ) :
    ∃ μ : Measure (fvx_E T), IsProbabilityMeasure μ ∧ fvx_IsExc ω T hT μ ∧
      μ.map (fvy_revE T) = μ := by
  classical
  have hm1 : Measurable (fun o (q : fvy_I T) => X o (q.1 : ℝ)) :=
    Measurable.of_eval fun q => hXm _
  have hm2 : Measurable (fun o (q : fvy_I T) => X o (T - (q.1 : ℝ))) :=
    Measurable.of_eval fun q => hXm _
  set G : Set Ω := {o | X o 0 = 0 ∧ (fun q : fvy_I T => X o (T - (q.1 : ℝ))) ∈ fvy_A T}
  have hGm : MeasurableSet G :=
    (measurableSet_eq_fun (hXm 0) measurable_const).inter (hm2 (fvy_A_meas T))
  have hVA : ∀ᵐ o ∂P, (fun q : fvy_I T => X o (q.1 : ℝ)) ∈ fvy_A T :=
    h0.mono fun o ho => fvy_mem_A hT _ (hcont o) ho
  have hVA' : ∀ᵐ o ∂P, (fun q : fvy_I T => X o (T - (q.1 : ℝ))) ∈ fvy_A T := by
    have := (ae_map_iff hm1.aemeasurable (fvy_A_meas T)).2 hVA
    rw [fvy_cyl_eq ω T P X hXm hfdd] at this
    exact (ae_map_iff hm2.aemeasurable (fvy_A_meas T)).1 this
  have hG : ∀ᵐ o ∂P, o ∈ G := by
    filter_upwards [h0, hVA'] with o ho1 ho2 using ⟨ho1, ho2⟩
  set F : Ω → ℝ → ℝ × ℝ := fun o t => if t < T then X o t else 0
  have hFc : ∀ o ∈ G, ContinuousOn (F o) (Icc 0 T) := by
    intro o ho t ht
    rcases lt_or_eq_of_le ht.2 with htT | htT
    · have : X o =ᶠ[𝓝 t] F o := by
        filter_upwards [Iio_mem_nhds htT] with s hs
        simp [F, mem_Iio.1 hs]
      exact (((hcont o).continuousAt (Iio_mem_nhds htT)).congr this).continuousWithinAt
    · rw [htT]
      have hlim := fvy_tendsto_of_A hT (X o) (hcont o) ho.2
      have : ContinuousWithinAt (F o) (Iio T) T := by
        have hFt : F o T = 0 := by simp [F]
        rw [ContinuousWithinAt, hFt]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [F, mem_Iio.1 hs]
      exact (continuousWithinAt_Iio_iff_Iic.1 this).mono Icc_subset_Iic_self
  obtain ⟨Xp, hXpm, hXp⟩ : ∃ Xp : Ω → fvx_E T, Measurable Xp ∧
      ∀ o ∈ G, ∀ t : Icc (0 : ℝ) T, Xp o t = F o t := by
    refine ⟨fun o => if h : o ∈ G then
      ⟨F o ∘ Subtype.val, (hFc o h).comp_continuous continuous_subtype_val (fun t => t.2)⟩
      else 0, ?_, fun o ho t => by simp [ho]⟩
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have hFm : Measurable fun o => F o t := by
      by_cases h : (t : ℝ) < T
      · simp only [F, h, if_true]; exact hXm _
      · simp only [F, h, if_false]; exact measurable_const
    have : (fun o => (if h : o ∈ G then
        (⟨F o ∘ Subtype.val, (hFc o h).comp_continuous continuous_subtype_val
          (fun t => t.2)⟩ : fvx_E T) else 0) t) = G.piecewise (fun o => F o t) (fun _ => 0) := by
      funext o
      by_cases h : o ∈ G <;> simp [h, Set.piecewise]
    rw [this]
    exact hFm.piecewise hGm measurable_const
  set μ := P.map Xp
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hXpm.aemeasurable).2 inferInstance
  have hS : MeasurableSet {f : fvx_E T | fvx_ev hT 0 f = 0 ∧ fvx_ev hT T f = 0} :=
    (measurableSet_eq_fun (fvx_ev_measurable hT 0) measurable_const).inter
      (measurableSet_eq_fun (fvx_ev_measurable hT T) measurable_const)
  have hτI : ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ → 0 < τ 0 → τ (Fin.last j) < T →
      ∀ i, τ i ∈ Icc 0 T ∧ τ i < T := fun j τ hτ hτ0 hτT i =>
    ⟨⟨(hτ0.trans_le (hτ.monotone (Fin.zero_le i))).le,
      ((hτ.monotone (Fin.le_last i)).trans_lt hτT).le⟩,
      (hτ.monotone (Fin.le_last i)).trans_lt hτT⟩
  have hμexc : fvx_IsExc ω T hT μ := by
    refine ⟨?_, ?_⟩
    · rw [ae_map_iff hXpm.aemeasurable hS]
      filter_upwards [hG] with o ho
      simp only [fvx_ev, hXp o ho, projIcc_left, projIcc_right]
      simp [F, ho.1, hT]
    · intro j τ hτ hτ0 hτT
      have hev : Measurable (fun (f : fvx_E T) i => fvx_ev hT (τ i) f) :=
        Measurable.of_eval fun i => fvx_ev_measurable hT _
      rw [Measure.map_map hev hXpm, ← hfdd j τ hτ hτ0 hτT]
      refine Measure.map_congr ?_
      filter_upwards [hG] with o ho
      funext i
      obtain ⟨hi, hi'⟩ := hτI j τ hτ hτ0 hτT i
      simp only [Function.comp_apply, fvx_ev, hXp o ho, projIcc_of_mem _ hi, F, if_pos hi']
  refine ⟨μ, inferInstance, hμexc, ?_⟩
  haveI : IsProbabilityMeasure (μ.map (fvy_revE T)) :=
    (Measure.isProbabilityMeasure_map_iff (fvy_revE_measurable T).aemeasurable).2 inferInstance
  refine fvx_IsExc_unique hT ⟨?_, ?_⟩ hμexc
  · rw [ae_map_iff (fvy_revE_measurable T).aemeasurable hS]
    filter_upwards [hμexc.1] with f hf
    rw [fvy_ev_revE hT ⟨le_rfl, hT.le⟩, fvy_ev_revE hT ⟨hT.le, le_rfl⟩, sub_zero, sub_self]
    exact ⟨hf.2, hf.1⟩
  · intro j τ hτ hτ0 hτT
    have hev : Measurable (fun (f : fvx_E T) i => fvx_ev hT (τ i) f) :=
      Measurable.of_eval fun i => fvx_ev_measurable hT _
    rw [Measure.map_map hev (fvy_revE_measurable T)]
    have : (fun (f : fvx_E T) i => fvx_ev hT (τ i) f) ∘ fvy_revE T =
        fun f i => fvx_ev hT (T - τ i) f := by
      funext f i; exact fvy_ev_revE hT (hτI j τ hτ hτ0 hτT i).1 f
    rw [this]
    exact fvy_fdd_rev ω T μ (fun f t => fvx_ev hT t f) (fun t => fvx_ev_measurable hT t)
      hμexc.2 j τ hτ hτ0 hτT

end FV
