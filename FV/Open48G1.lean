import FV.Open48Mk2

/-!
# FV result 48: measurability of the continuum mark

* `fvp_g_contMark_meas`: for a window `win`, the continuum mark `w ↦ fvt_contMark w win` is
  Borel measurable on `fvx_E 1`.

The candidate set of `w` is a countable union (over `k`) of slices of closed sets
`fvp_g_cm_F win k ⊆ fvx_E 1 × ℝ³` whose second component lies in a fixed compact box; the
projection of such slices to the path space is closed (`isClosedMap_fst_of_compactSpace`).
This gives measurability of non-emptiness, of `sInf` / `sSup` of the endpoints, and of the
direction test.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

/-- The candidate set of the continuum mark. -/
def fvp_g_cm_C (win : ℝ × ℝ × ℝ) (w : fvx_E 1) : Set (ℝ × ℝ × ℝ) :=
  {c | fvt_inWin win c ∧ fvt_FwdCone w c.1 c.2.1 c.2.2}

/-- The closed approximations of the candidate relation. -/
def fvp_g_cm_F (win : ℝ × ℝ × ℝ) (k : ℕ) : Set (fvx_E 1 × (ℝ × ℝ × ℝ)) :=
  {p | win.1 + 1 / ((k : ℝ) + 1) ≤ p.2.1 ∧ p.2.1 ≤ win.2.2 ∧ win.2.2 ≤ p.2.2.1 ∧
    p.2.2.1 ≤ win.2.1 - 1 / ((k : ℝ) + 1) ∧ p.2.1 + 1 / ((k : ℝ) + 1) ≤ p.2.2.1 ∧
    (∀ v ∈ Icc (0 : ℝ) 1,
      (fvx_ev one_pos p.2.1 p.1).1 ≤ (fvx_ev one_pos (p.2.1 + v * (p.2.2.1 - p.2.1)) p.1).1 ∧
      (fvx_ev one_pos p.2.1 p.1).2 ≤ (fvx_ev one_pos (p.2.1 + v * (p.2.2.1 - p.2.1)) p.1).2) ∧
    ((p.2.2.2 = 1 ∧ (fvx_ev one_pos p.2.1 p.1).1 = (fvx_ev one_pos p.2.2.1 p.1).1) ∨
      (p.2.2.2 = 2 ∧ (fvx_ev one_pos p.2.1 p.1).2 = (fvx_ev one_pos p.2.2.1 p.1).2))}

lemma fvp_g_cm_evc {Z : Type*} [TopologicalSpace Z] {f : Z → fvx_E 1} {g : Z → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z => fvx_ev one_pos (g z) (f z) :=
  continuous_eval.comp (hf.prodMk ((continuous_projIcc (h := one_pos.le)).comp hg))

lemma fvp_g_cm_F_closed (win : ℝ × ℝ × ℝ) (k : ℕ) : IsClosed (fvp_g_cm_F win k) := by
  have e1 : Continuous fun p : fvx_E 1 × (ℝ × ℝ × ℝ) => fvx_ev one_pos p.2.1 p.1 :=
    fvp_g_cm_evc continuous_fst (by fun_prop)
  have e2 : Continuous fun p : fvx_E 1 × (ℝ × ℝ × ℝ) => fvx_ev one_pos p.2.2.1 p.1 :=
    fvp_g_cm_evc continuous_fst (by fun_prop)
  have e3 : ∀ v : ℝ, Continuous fun p : fvx_E 1 × (ℝ × ℝ × ℝ) =>
      fvx_ev one_pos (p.2.1 + v * (p.2.2.1 - p.2.1)) p.1 :=
    fun v => fvp_g_cm_evc continuous_fst (by fun_prop)
  unfold fvp_g_cm_F
  simp only [ofPred_and, ofPred_forall, ofPred_or]
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter <|
    (isClosed_le (by fun_prop) (by fun_prop)).inter <|
    (isClosed_le (by fun_prop) (by fun_prop)).inter <|
    (isClosed_le (by fun_prop) (by fun_prop)).inter <|
    (isClosed_le (by fun_prop) (by fun_prop)).inter <| IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    exact (isClosed_le (continuous_fst.comp e1) (continuous_fst.comp (e3 v))).inter
      (isClosed_le (continuous_snd.comp e1) (continuous_snd.comp (e3 v)))
  · exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (continuous_fst.comp e1) (continuous_fst.comp e2))).union
      ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (continuous_snd.comp e1) (continuous_snd.comp e2)))

lemma fvp_g_cm_mem_iff (win : ℝ × ℝ × ℝ) (w : fvx_E 1) (c : ℝ × ℝ × ℝ) :
    c ∈ fvp_g_cm_C win w ↔ ∃ k : ℕ, (w, c) ∈ fvp_g_cm_F win k := by
  obtain ⟨s, t, d⟩ := c
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hst, hcone, hend⟩
    simp only at h1 h2 h3 h4 hst hcone hend
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      (lt_min (lt_min (sub_pos.2 h1) (sub_pos.2 h4)) (sub_pos.2 hst))
    simp only [lt_min_iff] at hk
    refine ⟨k, ?_, h2, h3, ?_, ?_, ?_, hend⟩ <;> simp only
    · linarith
    · linarith
    · linarith
    · intro v hv
      apply hcone
      constructor <;> nlinarith [hv.1, hv.2]
  · rintro ⟨k, h1, h2, h3, h4, h5, hcone, hend⟩
    simp only at h1 h2 h3 h4 h5 hcone hend
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hst : s < t := by linarith
    refine ⟨⟨by simp only; linarith, h2, h3, by simp only; linarith⟩, hst, ?_, hend⟩
    intro u hu
    have hts : (0 : ℝ) < t - s := sub_pos.2 hst
    have := hcone ((u - s) / (t - s))
      ⟨div_nonneg (by linarith [hu.1]) hts.le, (div_le_one hts).2 (by linarith [hu.2])⟩
    rwa [div_mul_cancel₀ _ hts.ne', add_sub_cancel] at this

lemma fvp_g_cm_proj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {F : Set (X × Y)} (hF : IsClosed F) :
    IsClosed {x | ∃ y ∈ K, (x, y) ∈ F} := by
  have := isCompact_iff_compactSpace.mp hK
  have e : {x | ∃ y ∈ K, (x, y) ∈ F} = Prod.fst '' {p : X × K | (p.1, (p.2 : Y)) ∈ F} := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(x, ⟨y, hy⟩), h, rfl⟩
    · rintro ⟨⟨x', y, hy⟩, h, rfl⟩
      exact ⟨y, hy, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _
    (hF.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

lemma fvp_g_cm_slice_closed (win : ℝ × ℝ × ℝ) (k : ℕ) {Z : Set (ℝ × ℝ × ℝ)} (hZ : IsClosed Z) :
    IsClosed {w : fvx_E 1 | ∃ c ∈ Z, (w, c) ∈ fvp_g_cm_F win k} := by
  have e : {w : fvx_E 1 | ∃ c ∈ Z, (w, c) ∈ fvp_g_cm_F win k} =
      {w | ∃ c ∈ Icc win.1 win.2.2 ×ˢ Icc win.2.2 win.2.1 ×ˢ Icc (1 : ℝ) 2,
        (w, c) ∈ fvp_g_cm_F win k ∩ {p | p.2 ∈ Z}} := by
    ext w
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, ?_, h, hc⟩
      obtain ⟨h1, h2, h3, h4, h5, -, hend⟩ := h
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine ⟨⟨by linarith, h2⟩, ⟨h3, by linarith⟩, ?_⟩
      rcases hend with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] <;> norm_num
    · rintro ⟨c, -, h, hc⟩
      exact ⟨c, hc, h⟩
  rw [e]
  exact fvp_g_cm_proj (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    ((fvp_g_cm_F_closed win k).inter (hZ.preimage continuous_snd))

lemma fvp_g_cm_meas_ex (win : ℝ × ℝ × ℝ) {Z : ℕ → Set (ℝ × ℝ × ℝ)} (hZ : ∀ j, IsClosed (Z j)) :
    MeasurableSet {w : fvx_E 1 | ∃ c ∈ fvp_g_cm_C win w, c ∈ ⋃ j, Z j} := by
  have e : {w : fvx_E 1 | ∃ c ∈ fvp_g_cm_C win w, c ∈ ⋃ j, Z j} =
      ⋃ k, ⋃ j, {w : fvx_E 1 | ∃ c ∈ Z j, (w, c) ∈ fvp_g_cm_F win k} := by
    ext w
    simp only [mem_ofPred_eq, fvp_g_cm_mem_iff, mem_iUnion]
    constructor
    · rintro ⟨c, ⟨k, hk⟩, j, hj⟩
      exact ⟨k, j, c, hj, hk⟩
    · rintro ⟨k, j, c, hj, hk⟩
      exact ⟨c, ⟨k, hk⟩, j, hj⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun j =>
    (fvp_g_cm_slice_closed win k (hZ j)).measurableSet

lemma fvp_g_cm_nonempty_meas (win : ℝ × ℝ × ℝ) :
    MeasurableSet {w : fvx_E 1 | (fvp_g_cm_C win w).Nonempty} := by
  have := fvp_g_cm_meas_ex win (Z := fun _ => univ) (fun _ => isClosed_univ)
  simpa [Set.Nonempty] using this

lemma fvp_g_cm_bdd (win : ℝ × ℝ × ℝ) (w : fvx_E 1) :
    BddBelow (Prod.fst '' fvp_g_cm_C win w) ∧
      BddAbove ((fun c : ℝ × ℝ × ℝ => c.2.1) '' fvp_g_cm_C win w) := by
  constructor
  · refine ⟨win.1, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hc.1.1.le
  · refine ⟨win.2.1, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hc.1.2.2.2.le

lemma fvp_g_cm_inf_meas (win : ℝ × ℝ × ℝ) :
    Measurable fun w : fvx_E 1 => sInf (Prod.fst '' fvp_g_cm_C win w) := by
  refine measurable_of_Iio fun a => ?_
  have e : (fun w : fvx_E 1 => sInf (Prod.fst '' fvp_g_cm_C win w)) ⁻¹' Iio a =
      {w | ∃ c ∈ fvp_g_cm_C win w, c ∈ ⋃ j : ℕ, {c : ℝ × ℝ × ℝ | c.1 ≤ a - 1 / ((j : ℝ) + 1)}} ∪
      ({w | (fvp_g_cm_C win w).Nonempty}ᶜ ∩ {_w | 0 < a}) := by
    ext w
    simp only [mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_compl_iff]
    by_cases hne : (fvp_g_cm_C win w).Nonempty
    · rw [csInf_lt_iff (fvp_g_cm_bdd win w).1 (hne.image _)]
      simp only [hne, not_true_eq_false, false_and, or_false, mem_image]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hca⟩
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hca)
        exact ⟨c, hc, j, by linarith⟩
      · rintro ⟨c, hc, j, hj⟩
        have hk : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        exact ⟨c.1, ⟨c, hc, rfl⟩, by linarith⟩
    · rw [not_nonempty_iff_eq_empty.1 hne, image_empty, Real.sInf_empty]
      simp
  rw [e]
  exact (fvp_g_cm_meas_ex win fun j => isClosed_le (by fun_prop) (by fun_prop)).union
    ((fvp_g_cm_nonempty_meas win).compl.inter (MeasurableSet.const _))

lemma fvp_g_cm_sup_meas (win : ℝ × ℝ × ℝ) :
    Measurable fun w : fvx_E 1 => sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' fvp_g_cm_C win w) := by
  refine measurable_of_Ioi fun b => ?_
  have e : (fun w : fvx_E 1 => sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' fvp_g_cm_C win w)) ⁻¹'
      Ioi b =
      {w | ∃ c ∈ fvp_g_cm_C win w, c ∈ ⋃ j : ℕ, {c : ℝ × ℝ × ℝ | b + 1 / ((j : ℝ) + 1) ≤ c.2.1}} ∪
      ({w | (fvp_g_cm_C win w).Nonempty}ᶜ ∩ {_w | b < 0}) := by
    ext w
    simp only [mem_preimage, mem_Ioi, mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_compl_iff]
    by_cases hne : (fvp_g_cm_C win w).Nonempty
    · rw [lt_csSup_iff (fvp_g_cm_bdd win w).2 (hne.image _)]
      simp only [hne, not_true_eq_false, false_and, or_false, mem_image]
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hca⟩
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hca)
        exact ⟨c, hc, j, by linarith⟩
      · rintro ⟨c, hc, j, hj⟩
        have hk : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        exact ⟨c.2.1, ⟨c, hc, rfl⟩, by linarith⟩
    · rw [not_nonempty_iff_eq_empty.1 hne, image_empty, Real.sSup_empty]
      simp
  rw [e]
  exact (fvp_g_cm_meas_ex win fun j => isClosed_le (by fun_prop) (by fun_prop)).union
    ((fvp_g_cm_nonempty_meas win).compl.inter (MeasurableSet.const _))

/-- **Measurability of the continuum mark.** -/
theorem fvp_g_contMark_meas {win : ℝ × ℝ × ℝ} (_hw : fvt_WinOK win) :
    Measurable fun w : fvx_E 1 => fvt_contMark w win := by
  have hS := fvp_g_cm_inf_meas win
  have hT := fvp_g_cm_sup_meas win
  have hM : MeasurableSet {w : fvx_E 1 | (sInf (Prod.fst '' fvp_g_cm_C win w),
      sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' fvp_g_cm_C win w), (1 : ℝ)) ∈ fvp_g_cm_C win w} := by
    have e : {w : fvx_E 1 | (sInf (Prod.fst '' fvp_g_cm_C win w),
        sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' fvp_g_cm_C win w), (1 : ℝ)) ∈ fvp_g_cm_C win w} =
        ⋃ k, (fun w : fvx_E 1 => (w, (sInf (Prod.fst '' fvp_g_cm_C win w),
          sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' fvp_g_cm_C win w), (1 : ℝ)))) ⁻¹'
          fvp_g_cm_F win k := by
      ext w
      simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
      exact fvp_g_cm_mem_iff win w _
    rw [e]
    exact MeasurableSet.iUnion fun k =>
      (measurable_id.prodMk (hS.prodMk (hT.prodMk measurable_const)))
        (fvp_g_cm_F_closed win k).measurableSet
  exact Measurable.ite (fvp_g_cm_nonempty_meas win)
    (hS.prodMk (hT.prodMk (Measurable.ite hM measurable_const measurable_const)))
    measurable_const

end FV
