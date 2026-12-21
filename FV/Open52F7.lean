import FV.Open52F6

/-!
# FV §15 (`fvf_Core52`), part F7: the regularity conditions as measurable stages

For a path `w` and a mark `m = (s, e, d)` put `ẑ = fvqf_zhat w s e (d = 1)`. On regular paths
(`fvqf_mark_struct`) `ẑ` is continuous, `ẑ(0) = 0`, `ẑ > 0` on `(0,1)`, `ẑ(1).1 = 0 < ẑ(1).2`
(`fvqf_zhat_props`). The robust cone condition `fvqf_ConeOK` is split into

* stage 1 (`fvqf_St1`): `θ∞ ∈ interior Sθ` (selected by the window);
* stage 2 (`fvqf_St2`): `bl < v(1) < bl⁻¹`, `ẑ(t), ẑ(1-t) ∈ (R⁻¹, R)²`;
* stage 3 (`fvqf_St3`): the barrier level `α`, in a form quantified over rational split points
  `ρ₁ ≤ 1 - t < t ≤ ρ₂` and closed conditions only, hence measurable.

`fvqf_coneOK_of_st` shows stages 2 + 3 imply `fvqf_ConeOK` (with `K₀ = [R⁻¹, R]²`,
`b = bl/2`); `fvqf_st2_ev`, `fvqf_st3_ev` show they hold eventually along `R → ∞, bl → 0`
resp. `α → 0` under `fvqf_zhat_props`; the `fvqf_meas_*` lemmas give measurability.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- The direction bit of a mark. -/
def fvqf_hb (m : ℝ × ℝ × ℝ) : Bool := decide (m.2.2 = 1)

/-- `ẑ` as a function of the path and the mark. -/
def fvqf_Z (x : fvx_E 1 × (ℝ × ℝ × ℝ)) (r : ℝ) : ℝ × ℝ :=
  fvqf_zhat x.1 x.2.1 x.2.2.1 (fvqf_hb x.2) r

/-- Stage 1: the limiting exterior parameter is interior to `Sθ`. -/
def fvqf_St1 (Sθ : Set fvqc_Θ) (x : fvx_E 1 × (ℝ × ℝ × ℝ)) : Prop :=
  fvqf_thetaLim x.1 x.2.1 x.2.2.1 (fvqf_hb x.2) ∈ interior Sθ

/-- Stage 2: geometric cutoffs. -/
def fvqf_St2 (t R bl : ℝ) (x : fvx_E 1 × (ℝ × ℝ × ℝ)) : Prop :=
  bl < (fvqf_Z x 1).2 ∧ (fvqf_Z x 1).2 < bl⁻¹ ∧
    fvqf_Z x t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R ∧ fvqf_Z x (1 - t) ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R

/-- Stage 3 with fixed rational split points. -/
def fvqf_St3q (t b α : ℝ) (ρ₁ ρ₂ : ℚ) (x : fvx_E 1 × (ℝ × ℝ × ℝ)) : Prop :=
  0 < (ρ₁ : ℝ) ∧ (ρ₁ : ℝ) < 1 - t ∧ t < ρ₂ ∧ (ρ₂ : ℝ) < 1 ∧
    (∀ r ∈ Icc (ρ₁ : ℝ) ρ₂, 3 * Real.sqrt α ≤ (fvqf_Z x r).1) ∧
    (∀ r ∈ Icc (0 : ℝ) ρ₁, (fvqf_Z x r).2 ≤ b / 32) ∧
    (∀ r ∈ Icc (ρ₂ : ℝ) 1, |(fvqf_Z x r).2 - (fvqf_Z x 1).2| ≤ b / 32)

/-- Stage 3: the barrier level. -/
def fvqf_St3 (t b α : ℝ) (x : fvx_E 1 × (ℝ × ℝ × ℝ)) : Prop :=
  ∃ ρ₁ ρ₂ : ℚ, fvqf_St3q t b α ρ₁ ρ₂ x

lemma fvqf_Z_cont (x : fvx_E 1 × (ℝ × ℝ × ℝ)) : Continuous (fvqf_Z x) :=
  fvqf_zhat_cont _ _ _ _

/-! ## Stages 2 + 3 imply the cone condition -/

theorem fvqf_coneOK_of_st {x : fvx_E 1 × (ℝ × ℝ × ℝ)} {t R bl α : ℝ} (ht : 1 / 2 < t)
    (hbl : 0 < bl)
    (hα : 0 < α) (h2 : fvqf_St2 t R bl x) (h3 : fvqf_St3 t (bl / 2) α x) :
    fvqf_ConeOK x.1 x.2.1 x.2.2.1 (fvqf_hb x.2) t R (bl / 2) α bl
      (Icc R⁻¹ R ×ˢ Icc R⁻¹ R) := by
  obtain ⟨h21, h22, h23, h24⟩ := h2
  obtain ⟨ρ₁, ρ₂, hρ1, hρ1t, hρ2t, hρ2, hu, hv0, hv1⟩ := h3
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  change bl < (fvqf_Z x 1).2 ∧ (fvqf_Z x 1).2 < bl⁻¹ ∧ fvqf_Z x t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R ∧
    fvqf_Z x (1 - t) ∈ interior (Icc R⁻¹ R ×ˢ Icc R⁻¹ R) ∧
    (∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α < (fvqf_Z x r).1) ∧
    (∀ r ∈ Icc 0 t, (fvqf_Z x r).1 ≤ 2 * Real.sqrt α → (fvqf_Z x r).2 < bl / 2 / 16) ∧
    (∀ r ∈ Icc t 1, (fvqf_Z x r).1 ≤ 2 * Real.sqrt α → bl / 2 / 2 < (fvqf_Z x r).2) ∧
    (∀ r ∈ Icc t 1, (fvqf_Z x r).1 ≤ 2 * Real.sqrt α →
      ∀ r' ∈ Icc r 1, (fvqf_Z x r).2 - (fvqf_Z x r').2 < bl / 2 / 8)
  have hnot : ∀ r, (fvqf_Z x r).1 ≤ 2 * Real.sqrt α → r ∉ Icc (ρ₁ : ℝ) ρ₂ := fun r hr hm => by
    have := hu r hm; linarith
  refine ⟨h21, h22, h23, ?_, ?_, ?_, ?_, ?_⟩
  · rw [interior_prod_eq, interior_Icc]; exact h24
  · intro r hr
    have := hu r ⟨by linarith [hr.1], by linarith [hr.2]⟩; linarith
  · intro r hr hle
    have hr1 : r < ρ₁ := by
      by_contra h; push Not at h; exact hnot r hle ⟨h, by linarith [hr.2]⟩
    have := hv0 r ⟨hr.1, hr1.le⟩; linarith
  · intro r hr hle
    have hr2 : (ρ₂ : ℝ) < r := by
      by_contra h; push Not at h; exact hnot r hle ⟨by linarith [hr.1], h⟩
    have := hv1 r ⟨hr2.le, hr.2⟩
    rw [abs_le] at this; linarith [this.1]
  · intro r hr hle r' hr'
    have hr2 : (ρ₂ : ℝ) < r := by
      by_contra h; push Not at h; exact hnot r hle ⟨by linarith [hr.1], h⟩
    have h1 := hv1 r ⟨hr2.le, hr.2⟩
    have h2 := hv1 r' ⟨by linarith [hr'.1], hr'.2⟩
    rw [abs_le] at h1 h2; linarith [h1.2, h2.1]

/-! ## `ẑ` on regular marks -/

/-- Properties of `ẑ` for a strict forward cone interval. -/
theorem fvqf_zhat_props {w : fvx_E 1} {s e d : ℝ} (hse : s < e) (hd : d = 1 ∨ d = 2)
    (hc : fvt_FwdCone w s e d)
    (hstr : ∀ u ∈ Ioo s e, (fvx_ev one_pos s w).1 < (fvx_ev one_pos u w).1 ∧
      (fvx_ev one_pos s w).2 < (fvx_ev one_pos u w).2)
    (hne : fvx_ev one_pos s w ≠ fvx_ev one_pos e w) :
    fvqf_zhat w s e (decide (d = 1)) 0 = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 < (fvqf_zhat w s e (decide (d = 1)) r).1 ∧
        0 < (fvqf_zhat w s e (decide (d = 1)) r).2) ∧
      (fvqf_zhat w s e (decide (d = 1)) 1).1 = 0 ∧ 0 < (fvqf_zhat w s e (decide (d = 1)) 1).2 := by
  have hc0 : 0 < (Real.sqrt (e - s))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  set c := (Real.sqrt (e - s))⁻¹
  have hz : ∀ r, fvqf_zhat w s e (decide (d = 1)) r = fvqc_sig (decide (d = 1))
      (c * ((fvx_ev one_pos (s + r * (e - s)) w).1 - (fvx_ev one_pos s w).1),
       c * ((fvx_ev one_pos (s + r * (e - s)) w).2 - (fvx_ev one_pos s w).2)) := fun r => rfl
  have e1 : s + 1 * (e - s) = e := by ring
  have hle := hc.2.1 e ⟨hse.le, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]; simp only [zero_mul, add_zero, sub_self, mul_zero]
    cases decide (d = 1) <;> rfl
  · intro r hr
    have hu : s + r * (e - s) ∈ Ioo s e := ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    have := hstr _ hu
    have p1 := mul_pos hc0 (sub_pos.2 this.1)
    have p2 := mul_pos hc0 (sub_pos.2 this.2)
    rw [hz]
    cases decide (d = 1)
    · exact ⟨p2, p1⟩
    · exact ⟨p1, p2⟩
  · rw [hz, e1]
    rcases hd with rfl | rfl
    · have h1 : (fvx_ev one_pos s w).1 = (fvx_ev one_pos e w).1 := by
        rcases hc.2.2 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · norm_num at h
      have h2 : (fvx_ev one_pos s w).2 ≠ (fvx_ev one_pos e w).2 := fun h2 =>
        hne (Prod.ext h1 h2)
      have h3 : (fvx_ev one_pos s w).2 < (fvx_ev one_pos e w).2 := lt_of_le_of_ne hle.2 h2
      simp only [decide_true, fvqc_sig, if_true]
      exact ⟨by rw [h1, sub_self, mul_zero], mul_pos hc0 (sub_pos.2 h3)⟩
    · have h1 : (fvx_ev one_pos s w).2 = (fvx_ev one_pos e w).2 := by
        rcases hc.2.2 with ⟨h, -⟩ | ⟨-, h⟩
        · norm_num at h
        · exact h
      have h2 : (fvx_ev one_pos s w).1 ≠ (fvx_ev one_pos e w).1 := fun h2 =>
        hne (Prod.ext h2 h1)
      have h3 : (fvx_ev one_pos s w).1 < (fvx_ev one_pos e w).1 := lt_of_le_of_ne hle.1 h2
      have : decide ((2 : ℝ) = 1) = false := by norm_num
      simp only [this, fvqc_sig, Bool.false_eq_true, if_false, Prod.fst_swap, Prod.snd_swap]
      exact ⟨by rw [h1, sub_self, mul_zero], mul_pos hc0 (sub_pos.2 h3)⟩

/-- The properties of `ẑ` used for the stages. -/
def fvqf_ZP (x : fvx_E 1 × (ℝ × ℝ × ℝ)) : Prop :=
  fvqf_Z x 0 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < (fvqf_Z x r).1 ∧ 0 < (fvqf_Z x r).2) ∧
    (fvqf_Z x 1).1 = 0 ∧ 0 < (fvqf_Z x 1).2

/-! ## Eventual validity of the stages -/

theorem fvqf_st2_ev {x : fvx_E 1 × (ℝ × ℝ × ℝ)} (hx : fvqf_ZP x) {t : ℝ} (ht : 1 / 2 < t)
    (ht1 : t < 1) :
    ∀ᶠ k : ℕ in atTop, fvqf_St2 t ((k : ℝ) + 2) ((k : ℝ) + 2)⁻¹ x := by
  obtain ⟨-, hpos, -, hv1⟩ := hx
  have hR : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hRi : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := hR.inv_tendsto_atTop
  have hbox : ∀ y : ℝ × ℝ, 0 < y.1 → 0 < y.2 →
      ∀ᶠ k : ℕ in atTop, y ∈ Ioo ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2) ×ˢ Ioo ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2) := by
    intro y h1 h2
    filter_upwards [hRi.eventually (gt_mem_nhds h1), hRi.eventually (gt_mem_nhds h2),
      hR.eventually_gt_atTop y.1, hR.eventually_gt_atTop y.2] with k a1 a2 a3 a4
    exact ⟨⟨a1, a3⟩, ⟨a2, a4⟩⟩
  have p1 := hpos t ⟨by linarith, ht1⟩
  have p2 := hpos (1 - t) ⟨by linarith, by linarith⟩
  filter_upwards [hRi.eventually (gt_mem_nhds hv1), hR.eventually_gt_atTop (fvqf_Z x 1).2,
    hbox _ p1.1 p1.2, hbox _ p2.1 p2.2] with k a1 a2 a3 a4
  exact ⟨a1, by rw [inv_inv]; exact a2, a3, a4⟩

theorem fvqf_st3_ev {x : fvx_E 1 × (ℝ × ℝ × ℝ)} (hx : fvqf_ZP x) {t : ℝ} (ht : 1 / 2 < t)
    (ht1 : t < 1) {b : ℝ} (hb : 0 < b) {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 0)) :
    ∀ᶠ j in atTop, fvqf_St3 t b (α j) x := by
  obtain ⟨h0, hpos, -, -⟩ := hx
  have hcont := fvqf_Z_cont x
  have hvc : Continuous fun r => (fvqf_Z x r).2 := continuous_snd.comp hcont
  have huc : Continuous fun r => (fvqf_Z x r).1 := continuous_fst.comp hcont
  have hb32 : 0 < b / 32 := by positivity
  -- near `0`
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuous_iff.1 hvc 0 (b / 32) hb32
  obtain ⟨ρ₁, hρ₁a, hρ₁b⟩ := exists_rat_btwn (lt_min hδ₁ (by linarith : (0 : ℝ) < 1 - t))
  -- near `1`
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuous_iff.1 hvc 1 (b / 32) hb32
  obtain ⟨ρ₂, hρ₂a, hρ₂b⟩ := exists_rat_btwn (max_lt (by linarith : 1 - δ₂ < 1) ht1)
  have hρ₁1 : (ρ₁ : ℝ) < 1 - t := hρ₁b.trans_le (min_le_right _ _)
  have hρ₂1 : t < (ρ₂ : ℝ) := (le_max_right _ _).trans_lt hρ₂a
  -- the minimum of `u` on `[ρ₁, ρ₂]`
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : (ρ₁ : ℝ) ≤ ρ₂)) huc.continuousOn
  have hu₀ : 0 < (fvqf_Z x r₀).1 :=
    (hpos r₀ ⟨hρ₁a.trans_le hr₀.1, hr₀.2.trans_lt hρ₂b⟩).1
  have hsq : Tendsto (fun j => 3 * Real.sqrt (α j)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hα
    rw [Real.sqrt_zero] at this
    simpa using this.const_mul 3
  filter_upwards [hsq.eventually (ge_mem_nhds hu₀)] with j hj
  refine ⟨ρ₁, ρ₂, hρ₁a, hρ₁1, hρ₂1, hρ₂b, fun r hr => hj.trans (hmin hr), fun r hr => ?_,
    fun r hr => ?_⟩
  · have hd : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (hρ₁b.trans_le (min_le_left _ _))
    have := hb₁ r hd
    rw [h0, Real.dist_eq] at this
    simp only [Prod.snd_zero, sub_zero] at this
    exact (le_abs_self _).trans this.le
  · have hd : dist r 1 < δ₂ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
      have := (le_max_left _ _).trans_lt hρ₂a
      linarith [hr.1]
    have := hb₂ r hd
    rw [Real.dist_eq] at this
    exact this.le

/-! ## Measurability -/

lemma fvqf_Z_meas (r : ℝ) : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => fvqf_Z x r := by
  have hev : Measurable fun p : fvx_E 1 × ℝ => fvx_ev one_pos p.2 p.1 :=
    fvqf_eval_cont.measurable
  have h1 : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) =>
      fvx_ev one_pos (x.2.1 + r * (x.2.2.1 - x.2.1)) x.1 :=
    hev.comp (measurable_fst.prodMk (by fun_prop))
  have h2 : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => fvx_ev one_pos x.2.1 x.1 :=
    hev.comp (measurable_fst.prodMk (by fun_prop))
  have h3 : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => (Real.sqrt (x.2.2.1 - x.2.1))⁻¹ :=
    (Real.continuous_sqrt.measurable.comp (by fun_prop)).inv
  have h4 : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => (Real.sqrt (x.2.2.1 - x.2.1))⁻¹ •
      (fvx_ev one_pos (x.2.1 + r * (x.2.2.1 - x.2.1)) x.1 - fvx_ev one_pos x.2.1 x.1) :=
    h3.smul (h1.sub h2)
  have hset : MeasurableSet {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_hb x.2 = true} := by
    have : {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_hb x.2 = true} = {x | x.2.2.2 = 1} := by
      ext x; simp [fvqf_hb]
    rw [this]
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have : (fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => fvqf_Z x r) = fun x =>
      if fvqf_hb x.2 = true then (Real.sqrt (x.2.2.1 - x.2.1))⁻¹ •
        (fvx_ev one_pos (x.2.1 + r * (x.2.2.1 - x.2.1)) x.1 - fvx_ev one_pos x.2.1 x.1)
      else ((Real.sqrt (x.2.2.1 - x.2.1))⁻¹ •
        (fvx_ev one_pos (x.2.1 + r * (x.2.2.1 - x.2.1)) x.1 - fvx_ev one_pos x.2.1 x.1)).swap := by
    funext x
    simp only [fvqf_Z, fvqf_zhat, fvqc_sig]
  rw [this]
  exact Measurable.ite hset h4 (measurable_swap.comp h4)

/-- A closed condition on a continuous function holding at the rationals of `[a,b]` holds on
`[a,b]`. -/
lemma fvqf_forall_Icc {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ} (hab : a < b)
    (h : ∀ q : ℚ, (q : ℝ) ∈ Icc a b → g q ≤ c) : ∀ r ∈ Icc a b, g r ≤ c := by
  have hsub : Ioo a b ⊆ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  have hcl : closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) ⊆ {r | g r ≤ c} :=
    closure_minimal (by rintro _ ⟨hr, q, rfl⟩; exact h q (Ioo_subset_Icc_self hr))
      (isClosed_le hg continuous_const)
  intro r hr
  have : r ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hr
  exact hcl (closure_minimal hsub isClosed_closure this)

lemma fvqf_meas_forall {X : Type*} [MeasurableSpace X] {G : X → ℝ → ℝ}
    (hc : ∀ x, Continuous (G x)) (hm : ∀ r, Measurable fun x => G x r) {a b c : ℝ}
    (hab : a < b) : MeasurableSet {x | ∀ r ∈ Icc a b, G x r ≤ c} := by
  have : {x | ∀ r ∈ Icc a b, G x r ≤ c} = ⋂ q : ℚ, {x | (q : ℝ) ∈ Icc a b → G x q ≤ c} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h q hq => h q hq, fun h => fvqf_forall_Icc (hc x) hab h⟩
  rw [this]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc a b
  · simp only [hq, true_implies]
    exact measurableSet_le (hm q) measurable_const
  · simp only [hq, false_implies, setOf_true, MeasurableSet.univ]

lemma fvqf_meas_St3 {t : ℝ} (ht : 1 / 2 < t) (b α : ℝ) :
    MeasurableSet {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_St3 t b α x} := by
  have e : {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_St3 t b α x} =
      ⋃ ρ₁ : ℚ, ⋃ ρ₂ : ℚ, {x | fvqf_St3q t b α ρ₁ ρ₂ x} := by
    ext x; simp only [mem_setOf_eq, mem_iUnion, fvqf_St3]
  rw [e]
  refine MeasurableSet.iUnion fun ρ₁ => MeasurableSet.iUnion fun ρ₂ => ?_
  by_cases hρ : 0 < (ρ₁ : ℝ) ∧ (ρ₁ : ℝ) < 1 - t ∧ t < ρ₂ ∧ (ρ₂ : ℝ) < 1
  · obtain ⟨h1, h2, h3, h4⟩ := hρ
    have hu := fvqf_meas_forall (G := fun x r => 3 * Real.sqrt α - (fvqf_Z x r).1) (c := 0)
      (fun x => continuous_const.sub (continuous_fst.comp (fvqf_Z_cont x)))
      (fun r => measurable_const.sub (measurable_fst.comp (fvqf_Z_meas r)))
      (by linarith : (ρ₁ : ℝ) < ρ₂)
    have hv := fvqf_meas_forall (G := fun x r => (fvqf_Z x r).2) (c := b / 32)
      (fun x => continuous_snd.comp (fvqf_Z_cont x))
      (fun r => measurable_snd.comp (fvqf_Z_meas r)) h1
    have hw := fvqf_meas_forall (G := fun x r => |(fvqf_Z x r).2 - (fvqf_Z x 1).2|)
      (c := b / 32)
      (fun x => ((continuous_snd.comp (fvqf_Z_cont x)).sub continuous_const).abs)
      (fun r => ((measurable_snd.comp (fvqf_Z_meas r)).sub
        (measurable_snd.comp (fvqf_Z_meas 1))).abs) h4
    have e2 : {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_St3q t b α ρ₁ ρ₂ x} =
        {x | ∀ r ∈ Icc (ρ₁ : ℝ) ρ₂, 3 * Real.sqrt α - (fvqf_Z x r).1 ≤ 0} ∩
        {x | ∀ r ∈ Icc (0 : ℝ) ρ₁, (fvqf_Z x r).2 ≤ b / 32} ∩
        {x | ∀ r ∈ Icc (ρ₂ : ℝ) 1, |(fvqf_Z x r).2 - (fvqf_Z x 1).2| ≤ b / 32} := by
      ext x
      simp only [fvqf_St3q, mem_setOf_eq, mem_inter_iff, sub_nonpos]
      exact ⟨fun h => ⟨⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2⟩,
        fun h => ⟨h1, h2, h3, h4, h.1.1, h.1.2, h.2⟩⟩
    rw [e2]
    exact (hu.inter hv).inter hw
  · have : {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_St3q t b α ρ₁ ρ₂ x} = ∅ := by
      ext x
      simp only [fvqf_St3q, mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h => hρ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [this]; exact MeasurableSet.empty

lemma fvqf_meas_St2 (t R bl : ℝ) :
    MeasurableSet {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_St2 t R bl x} := by
  have hb : MeasurableSet (Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R) :=
    (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have e : {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_St2 t R bl x} =
      {x | bl < (fvqf_Z x 1).2} ∩ {x | (fvqf_Z x 1).2 < bl⁻¹} ∩
        ((fun x => fvqf_Z x t) ⁻¹' (Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R)) ∩
        ((fun x => fvqf_Z x (1 - t)) ⁻¹' (Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R)) := by
    ext x; simp only [fvqf_St2, mem_setOf_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  have hv := measurable_snd.comp (fvqf_Z_meas 1)
  exact (((measurableSet_lt measurable_const hv).inter (measurableSet_lt hv measurable_const)).inter
    (fvqf_Z_meas t hb)).inter (fvqf_Z_meas (1 - t) hb)

lemma fvqf_meas_St1 (Sθ : Set fvqc_Θ) :
    MeasurableSet {x : fvx_E 1 × (ℝ × ℝ × ℝ) | fvqf_St1 Sθ x} := by
  have hev : Measurable fun p : fvx_E 1 × ℝ => fvx_ev one_pos p.2 p.1 :=
    fvqf_eval_cont.measurable
  have hh : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => fvqf_hb x.2 := by
    refine measurable_to_countable' fun b => ?_
    have : (fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => fvqf_hb x.2) ⁻¹' {b} =
        {x | decide (x.2.2.2 = 1) = b} := rfl
    rw [this]
    cases b
    · have : {x : fvx_E 1 × (ℝ × ℝ × ℝ) | decide (x.2.2.2 = 1) = false} = {x | x.2.2.2 = 1}ᶜ := by
        ext x; simp
      rw [this]; exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    · have : {x : fvx_E 1 × (ℝ × ℝ × ℝ) | decide (x.2.2.2 = 1) = true} = {x | x.2.2.2 = 1} := by
        ext x; simp
      rw [this]; exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hθ : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) =>
      fvqf_thetaLim x.1 x.2.1 x.2.2.1 (fvqf_hb x.2) := by
    unfold fvqf_thetaLim
    have h1 : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => fvx_ev one_pos x.2.1 x.1 :=
      hev.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (h1.const_smul (Real.sqrt 2)).prodMk
      ((by fun_prop : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => 2 * (x.2.2.1 - x.2.1)).prodMk
        ((by fun_prop : Measurable fun x : fvx_E 1 × (ℝ × ℝ × ℝ) => 2 * (1 - x.2.1)).prodMk hh))
  exact hθ isOpen_interior.measurableSet

end FV
