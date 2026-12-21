import FV.Open52B12

/-!
# FV §14–15 (`fvqb_CAT`), part 13: positivity of cylinders, measurability of the limit weight

* `fvqb_cyl_ne_zero`: for `0 < p < 1` every cylinder has positive `μ`-mass;
* `fvqb_meas_T`, `fvqb_meas_Gb`, `fvqb_meas_wt`: the hitting time `T`, the limit event `fvq_Gb`
  and the weight `fvq_wt` are Borel on `PathL = C(ℝ, ℝ²)` (open "maps-to" sets of the
  compact-open topology, countable unions; the kernel is continuous on the relevant open set);
* `fvqb_wt_bound`, `fvqb_Khat_bound`: uniform bounds.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_symLaw_ne_zero {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (s : Sym) :
    symLaw p {s} ≠ 0 := by
  rw [Sheffield.Proved.Frac.symLaw_single]
  apply (ENNReal.ofReal_pos.2 _).ne'
  rcases s with b | b | _
  · simp [symWeight]
  · simp only [symWeight]; linarith
  · simp only [symWeight]; linarith

theorem fvqb_cyl_ne_zero {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (x : List Sym) : mu p (fvf_cyl x.length x) ≠ 0 := by
  set s : Finset ℤ := Finset.Icc (-(x.length : ℤ)) (-1)
  set t : ℤ → Set Sym := fun i => {x.getD (i + x.length).toNat .flex}
  have hcyl : fvf_cyl x.length x = Set.pi (s : Set ℤ) t := by
    ext X
    rw [Set.mem_pi]
    constructor
    · intro hX i hi
      have hi' := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
      exact Set.mem_singleton_iff.2 (fvqb_cyl_coord hX hi'.1 hi'.2)
    · intro h
      have hc := fvqb_cat_mem x X
      simp only [fvf_cyl, Set.mem_ofPred_eq] at hc
      show segment X (-(x.length : ℤ)) (-1) = x
      calc segment X (-(x.length : ℤ)) (-1) = segment (fvqb_cat x X) (-(x.length : ℤ)) (-1) := by
            refine fvqb_seg_eq_iff.2 fun i h1 h2 => ?_
            have := Set.mem_singleton_iff.1 (h i (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩)))
            rw [this]
            unfold fvqb_cat; rw [if_pos ⟨h1, h2⟩]
        _ = x := hc
  rw [hcyl]
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℤ => symLaw p) (s := s) (t := t)
    (fun i _ => measurableSet_singleton _)
  unfold mu
  rw [hpi]
  exact Finset.prod_ne_zero_iff.2 fun i _ => fvqb_symLaw_ne_zero hp0 hp1 _

/-! ## Measurability on path space -/

lemma fvqb_meas_exists_le (a c γ : ℝ) :
    MeasurableSet {f : PathL | ∃ r ∈ Icc a c, (f r).1 ≤ γ} := by
  have h : {f : PathL | ∃ r ∈ Icc a c, (f r).1 ≤ γ} =
      {f : PathL | MapsTo f (Icc a c) {q : ℝ × ℝ | γ < q.1}}ᶜ := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, MapsTo, not_forall, not_lt, exists_prop]
  rw [h]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc
    (isOpen_lt continuous_const continuous_fst)).measurableSet.compl

lemma fvqb_meas_mapsTo (K : Set ℝ) (hK : IsCompact K) {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    MeasurableSet {f : PathL | MapsTo f K U} :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).measurableSet

theorem fvqb_meas_T (α t : ℝ) : Measurable (fvq_T α t) := by
  apply measurable_of_Iic
  intro c
  set Sne := {f : PathL | ∃ r, t ≤ r ∧ (f r).1 ≤ Real.sqrt α}
  have hSne : MeasurableSet Sne := by
    have : Sne = ⋃ n : ℕ, {f : PathL | ∃ r ∈ Icc t (t + n), (f r).1 ≤ Real.sqrt α} := by
      ext f
      simp only [Sne, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨r, hr, hU⟩
        obtain ⟨n, hn⟩ := exists_nat_ge (r - t)
        exact ⟨n, r, ⟨hr, by linarith⟩, hU⟩
      · rintro ⟨n, r, ⟨hr, -⟩, hU⟩
        exact ⟨r, hr, hU⟩
    rw [this]
    exact MeasurableSet.iUnion fun n => fvqb_meas_exists_le _ _ _
  have e : fvq_T α t ⁻¹' Iic c =
      (Sne ∩ {f : PathL | ∃ r ∈ Icc t c, (f r).1 ≤ Real.sqrt α}) ∪
        (Sneᶜ ∩ {_f : PathL | 0 ≤ c}) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_compl_iff, Sne]
    set S := {r | t ≤ r ∧ (f r).1 ≤ Real.sqrt α}
    have hbdd : BddBelow S := ⟨t, fun r hr => hr.1⟩
    by_cases hne : ∃ r, t ≤ r ∧ (f r).1 ≤ Real.sqrt α
    · have hSc : IsClosed S :=
        (isClosed_le continuous_const continuous_id).inter
          (isClosed_le (continuous_fst.comp f.continuous) continuous_const)
      obtain ⟨r₁, hr₁⟩ := hne
      have hmem : fvq_T α t f ∈ S := hSc.csInf_mem ⟨r₁, hr₁⟩ hbdd
      simp only [show (∃ r, t ≤ r ∧ (f r).1 ≤ Real.sqrt α) from ⟨r₁, hr₁⟩, true_and,
        not_true_eq_false, false_and, or_false]
      constructor
      · intro hc
        exact ⟨fvq_T α t f, ⟨hmem.1, hc⟩, hmem.2⟩
      · rintro ⟨r, hr, hU⟩
        exact (csInf_le hbdd ⟨hr.1, hU⟩).trans hr.2
    · have hS : S = ∅ := by
        ext r; simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hne ⟨r, h⟩
      have hT : fvq_T α t f = 0 := by
        show sInf S = 0
        rw [hS, Real.sInf_empty]
      simp only [hne, false_and, not_false_eq_true, true_and, false_or, hT]
  rw [e]
  exact (hSne.inter (fvqb_meas_exists_le _ _ _)).union
    (hSne.compl.inter (MeasurableSet.const _))

lemma fvqb_meas_evalT {τ : PathL → ℝ} (hτ : Measurable τ) : Measurable fun f : PathL => f (τ f) := by
  have hc : Continuous fun q : PathL × ℝ => q.1 q.2 := continuous_eval
  exact hc.measurable.comp (measurable_id.prodMk hτ)

lemma fvqb_pos_extend {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (hpos : ∀ r ∈ Icc a b, 0 < g r) : ∃ η > 0, ∀ r ∈ Icc a (b + η), 0 < g r := by
  rcases lt_or_ge b a with hba | hab
  · refine ⟨(a - b) / 2, by linarith, fun r hr => ?_⟩
    linarith [hr.1, hr.2]
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := a) (b := b)).exists_cthickening_subset_open
    (isOpen_lt continuous_const hg : IsOpen {r | (0 : ℝ) < g r}) (fun r hr => hpos r hr)
  refine ⟨δ, hδ, fun r hr => ?_⟩
  rcases le_or_gt r b with hrb | hrb
  · exact hpos r ⟨hr.1, hrb⟩
  · apply hsub
    apply Metric.mem_cthickening_of_dist_le r b δ (Icc a b) ⟨hab, le_rfl⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hr.2]

theorem fvqb_meas_Gb (t R b α r₀ : ℝ) : MeasurableSet {f : PathL | fvq_Gb t R b α r₀ f} := by
  have h1 : MeasurableSet {f : PathL | ∃ r, t ≤ r ∧ r < 1 ∧ (f r).1 ≤ Real.sqrt α} := by
    have : {f : PathL | ∃ r, t ≤ r ∧ r < 1 ∧ (f r).1 ≤ Real.sqrt α} =
        ⋃ n : ℕ, {f : PathL | ∃ r ∈ Icc t (1 - 1 / ((n : ℝ) + 2)), (f r).1 ≤ Real.sqrt α} := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨r, hr1, hr2, hU⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < 1 - r)
        refine ⟨n, r, ⟨hr1, ?_⟩, hU⟩
        have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · rintro ⟨n, r, ⟨hr1, hr2⟩, hU⟩
        exact ⟨r, hr1, by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                          linarith, hU⟩
    rw [this]
    exact MeasurableSet.iUnion fun n => fvqb_meas_exists_le _ _ _
  have h2 : MeasurableSet {f : PathL | ∀ r ∈ Icc r₀ (fvq_T α t f), 0 < (f r).2} := by
    have : {f : PathL | ∀ r ∈ Icc r₀ (fvq_T α t f), 0 < (f r).2} =
        ⋃ q : ℚ, ({f : PathL | fvq_T α t f < q} ∩
          {f : PathL | MapsTo f (Icc r₀ q) {z : ℝ × ℝ | 0 < z.2}}) := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, MapsTo]
      constructor
      · intro h
        obtain ⟨η, hη, hext⟩ := fvqb_pos_extend (continuous_snd.comp f.continuous) h
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : fvq_T α t f < fvq_T α t f + η)
        exact ⟨q, hq1, fun r hr => hext r ⟨hr.1, hr.2.trans hq2.le⟩⟩
      · rintro ⟨q, hq, hmap⟩ r hr
        exact hmap ⟨hr.1, hr.2.trans hq.le⟩
    rw [this]
    exact MeasurableSet.iUnion fun q => (measurableSet_lt (fvqb_meas_T α t) measurable_const).inter
      (fvqb_meas_mapsTo _ isCompact_Icc (isOpen_lt continuous_const continuous_snd))
  have h3 : MeasurableSet {f : PathL | ∀ r ∈ Icc r₀ t, 2 * Real.sqrt α < (f r).1} :=
    fvqb_meas_mapsTo _ isCompact_Icc (isOpen_lt continuous_const continuous_fst)
  have h4 : MeasurableSet {f : PathL | f t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R} :=
    (ContinuousMap.measurable_eval t) (measurableSet_Ioo.prod measurableSet_Ioo)
  have h5 : MeasurableSet {f : PathL | b / 2 < (f (fvq_T α t f)).2} :=
    measurableSet_lt measurable_const (measurable_snd.comp (fvqb_meas_evalT (fvqb_meas_T α t)))
  have e : {f : PathL | fvq_Gb t R b α r₀ f} =
      {f : PathL | ∃ r, t ≤ r ∧ r < 1 ∧ (f r).1 ≤ Real.sqrt α} ∩
        {f : PathL | ∀ r ∈ Icc r₀ (fvq_T α t f), 0 < (f r).2} ∩
        {f : PathL | ∀ r ∈ Icc r₀ t, 2 * Real.sqrt α < (f r).1} ∩
        {f : PathL | f t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R} ∩
        {f : PathL | b / 2 < (f (fvq_T α t f)).2} := by
    ext f; simp only [fvq_Gb, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
  rw [e]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

/-- The domain of continuity of the kernel used on `fvq_Gb`. -/
def fvqb_KD (b : ℝ) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < 2 ∧ -(2 * (b + b⁻¹)) < q.2}

lemma fvqb_KD_open (b : ℝ) : IsOpen (fvqb_KD b) := by
  have e : fvqb_KD b = {q : ℝ × ℝ | 0 < q.1} ∩ {q | q.1 < 2} ∩ {q | -(2 * (b + b⁻¹)) < q.2} := by
    ext q; simp [fvqb_KD, and_assoc]
  rw [e]
  exact ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
    (isOpen_lt continuous_const continuous_snd)

lemma fvqb_K_contOn {G : ℝ → ℝ × ℝ → ℝ} {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) :
    ContinuousOn (fun q : ℝ × ℝ => fvf_K G α b q.1 q.2) (fvqb_KD b) := by
  intro q hq
  exact fvqb_K_tendsto hα hb hreg hvan (l := 𝓝[fvqb_KD b] q)
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_fst.continuousAt)
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_snd.continuousAt) hq.1 hq.2.1 hq.2.2

theorem fvqb_meas_wt {G : ℝ → ℝ × ℝ → ℝ} {t R b α y : ℝ} (hα : 0 < α) (hb : 0 < b)
    (ht : 1 / 2 < t) (hy2 : y < b⁻¹)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) :
    Measurable (fvq_wt G t R b α (1 - t) y) := by
  set Kp : ℝ × ℝ → ℝ := (fvqb_KD b).piecewise (fun q => fvf_K G α b q.1 q.2) 0
  have hKp : Measurable Kp :=
    (fvqb_K_contOn hα hb hreg hvan).measurable_piecewise continuousOn_const
      (fvqb_KD_open b).measurableSet
  have hmT := fvqb_meas_T α t
  have hpair : Measurable fun f : PathL => (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) :=
    (measurable_const.sub hmT).prodMk
      ((measurable_snd.comp (fvqb_meas_evalT hmT)).sub measurable_const)
  have e : fvq_wt G t R b α (1 - t) y = fun f =>
      if fvq_Gb t R b α (1 - t) f then Kp (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) else 0 := by
    funext f
    unfold fvq_wt
    split_ifs with hG
    · obtain ⟨hex, -, hU2, -, hVT⟩ := hG
      have hUt : Real.sqrt α < (f t).1 := by
        have := hU2 t ⟨by linarith, le_rfl⟩
        have : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
        linarith
      obtain ⟨htT, hT1, -, -⟩ := fvqb_T_props hex hUt
      have hmem : (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) ∈ fvqb_KD b := by
        refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
        simp only
        have : 0 < b⁻¹ := inv_pos.2 hb
        linarith
      simp only [Kp, Set.piecewise_eq_of_mem _ _ _ hmem]
    · rfl
  rw [e]
  exact Measurable.ite (fvqb_meas_Gb t R b α (1 - t)) (hKp.comp hpair) measurable_const

lemma fvqb_meas_win (r₀ : ℝ) : Measurable (fvq_win r₀) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact ContinuousMap.measurable_eval _

/-! ## Bounds -/

lemma fvqb_wt_bound {G : ℝ → ℝ × ℝ → ℝ} {t R b α y : ℝ} (hα : 0 < α) (hb : 0 < b)
    (ht : 1 / 2 < t) (hy2 : y < b⁻¹) {M : ℝ}
    (hM : ∀ a ∈ Icc (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4),
      ∀ s ∈ Ioc 0 (2 * ((Real.sqrt α)⁻¹) ^ 2),
      ∀ v ∈ Icc (-(2 * (b + b⁻¹) * (Real.sqrt α)⁻¹)) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹),
        |G a (s, v)| ≤ M)
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) (f : PathL) :
    |fvq_wt G t R b α (1 - t) y f| ≤ (Real.sqrt α)⁻¹ ^ 3 * |M| := by
  unfold fvq_wt
  split_ifs with hG
  · obtain ⟨hex, -, hU2, -, hVT⟩ := hG
    have hUt : Real.sqrt α < (f t).1 := by
      have := hU2 t ⟨by linarith, le_rfl⟩
      have : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
      linarith
    obtain ⟨htT, -, -, -⟩ := fvqb_T_props hex hUt
    exact fvqb_K_bound hα hb hM hvan (by linarith) (by
      have : 0 < b⁻¹ := inv_pos.2 hb
      linarith)
  · rw [abs_zero]; positivity

lemma fvqb_Khat_bound {G : ℝ → ℝ × ℝ → ℝ} {N ℓ : ℕ} {t R b α ν : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hN : 1 ≤ N) (hℓ : (ℓ : ℝ) ≤ b⁻¹ * Real.sqrt N) {M : ℝ}
    (hM : ∀ a ∈ Icc (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4),
      ∀ s ∈ Ioc 0 (2 * ((Real.sqrt α)⁻¹) ^ 2),
      ∀ v ∈ Icc (-(2 * (b + b⁻¹) * (Real.sqrt α)⁻¹)) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹),
        |G a (s, v)| ≤ M)
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) (X : Seq) :
    |fvqb_Khat G N ℓ t R b α ν X| ≤ (Real.sqrt α)⁻¹ ^ 3 * |M| := by
  unfold fvqb_Khat
  split_ifs with hS
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
    refine fvqb_K_bound hα hb hM hvan (by
      have : (0 : ℝ) ≤ (fvqb_rho N t α X : ℝ) / N := by positivity
      linarith) ?_
    rw [le_div_iff₀ hsq]
    have : (0 : ℝ) ≤ fvf_C X (fvqb_rho N t α X) := Nat.cast_nonneg _
    have : 0 < b⁻¹ := inv_pos.2 hb
    nlinarith
  · rw [abs_zero]; positivity

end FV
