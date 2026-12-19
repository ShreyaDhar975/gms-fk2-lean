import FV.Open39Defs

/-!
# FV Lemma 39 (root cone times at all scales): deterministic part

* `fvs_C Z t v`: the closed characterization of a left root cone interval `[v, t]`:
  `v < t`, `Z ≥ Z(t)` coordinatewise on `[v, t]` and `V(v) = V(t)`.
* `fvs_C_of_left`, `fvs_left_of_C` (and the swapped versions): under `ConeReg`, `t` is a left
  (resp. non-left) root cone time with `v_Z(t) = v` iff `v < 0 < t` and `fvs_C Z t v`
  (resp. `fvs_C (swap ∘ Z) t v`).
* `fvs_Krat`: a rational-time approximation of "`fvs_C Z t v` for some `(t, v)` in a compact box",
  exact for continuous `Z` (`fvs_Krat_iff`).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

noncomputable section

namespace FV

open GMS GMS.LP

/-- Closed characterization of a left cone interval `[v, t]`. -/
def fvs_C (Z : ℝ → ℝ × ℝ) (t v : ℝ) : Prop :=
  v < t ∧ (∀ s ∈ Icc v t, InCone Z t s) ∧ (Z v).2 = (Z t).2

/-- The coordinate swap of a path. -/
def fvs_sw (Z : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ := fun s => (Z s).swap

lemma fvs_bdd {Z : ℝ → ℝ × ℝ} (hR : ConeReg Z) (t : ℝ) : BddBelow (coneSet Z t) := by
  obtain ⟨s, hs, hlt⟩ := hR.2.2.1 (Z t).1 t
  exact ⟨s, fun t' ht' => (lt_of_mem_coneSet_fst hs hlt ht').le⟩

lemma fvs_C_of_root {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hR : ConeReg Z) {t : ℝ}
    (ht : RootC Z t) : vZ Z t < t ∧ ∀ s ∈ Icc (vZ Z t) t, InCone Z t s :=
  ⟨by linarith [ht.2.1, ht.2.2], inCone_Icc_vZ hZ ht.1 (fvs_bdd hR t)⟩

lemma fvs_C_of_left {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hR : ConeReg Z) {t : ℝ}
    (ht : RootC Z t) (hL : IsLeftConeTime Z t) : fvs_C Z t (vZ Z t) := by
  obtain ⟨h1, h2⟩ := fvs_C_of_root hZ hR ht
  exact ⟨h1, h2, hL.2.symm⟩

lemma fvs_C_of_right {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hR : ConeReg Z) {t : ℝ}
    (ht : RootC Z t) (hL : ¬ IsLeftConeTime Z t) : fvs_C (fvs_sw Z) t (vZ Z t) := by
  obtain ⟨h1, h2⟩ := fvs_C_of_root hZ hR ht
  have hb := vZ_boundary hZ ht.1 (fvs_bdd hR t)
  have h3 : (Z (vZ Z t)).1 = (Z t).1 := by
    rcases hb with h | h
    · exact h
    · exact absurd ⟨ht.1, h.symm⟩ hL
  refine ⟨h1, fun s hs => ?_, h3⟩
  have := h2 s hs
  exact ⟨this.2, this.1⟩

lemma fvs_mem_coneSet {Z : ℝ → ℝ × ℝ} {t v : ℝ} (h : fvs_C Z t v) : v ∈ coneSet Z t :=
  ⟨h.1, h.2.1⟩

lemma fvs_vZ_eq {Z : ℝ → ℝ × ℝ} (hR : ConeReg Z) {t v : ℝ} (hv : v ∈ coneSet Z t)
    (hne : ¬ ((Z t).1 < (Z v).1 ∧ (Z t).2 < (Z v).2)) : vZ Z t = v := by
  have hle : vZ Z t ≤ v := csInf_le (fvs_bdd hR t) hv
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exact absurd (hR.1 t ⟨v, hv⟩ v ⟨h, hv.1⟩) hne

lemma fvs_left_of_C {Z : ℝ → ℝ × ℝ} (hR : ConeReg Z) {t v : ℝ} (hv0 : v < 0) (ht0 : 0 < t)
    (h : fvs_C Z t v) : RootC Z t ∧ IsLeftConeTime Z t ∧ vZ Z t = v := by
  have hv := fvs_mem_coneSet h
  have he : vZ Z t = v := fvs_vZ_eq hR hv fun hh => absurd h.2.2 (ne_of_gt hh.2)
  refine ⟨⟨⟨v, hv⟩, by rw [he]; exact hv0, ht0⟩, ⟨⟨v, hv⟩, ?_⟩, he⟩
  rw [he]; exact h.2.2.symm

lemma fvs_right_of_C {Z : ℝ → ℝ × ℝ} (hR : ConeReg Z) {t v : ℝ} (hv0 : v < 0) (ht0 : 0 < t)
    (h : fvs_C (fvs_sw Z) t v) : RootC Z t ∧ ¬ IsLeftConeTime Z t ∧ vZ Z t = v := by
  have hv : v ∈ coneSet Z t := by
    have := fvs_mem_coneSet h
    rwa [show fvs_sw Z = fun s => (Z s).swap from rfl, coneSet_swap] at this
  have h1 : (Z v).1 = (Z t).1 := h.2.2
  have he : vZ Z t = v := fvs_vZ_eq hR hv fun hh => absurd h1 (ne_of_gt hh.1)
  refine ⟨⟨⟨v, hv⟩, by rw [he]; exact hv0, ht0⟩, fun hL => ?_, he⟩
  have h2 : (Z t).2 = (Z v).2 := by rw [← he]; exact hL.2
  apply hR.2.1 t ⟨v, hv⟩
  rw [he]
  exact Prod.ext h1 h2.symm

/-! ### Scaling -/

lemma fvs_C_scale (Z : ℝ → ℝ × ℝ) {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (t v : ℝ) :
    fvs_C (fun s => k • Z (c * s)) t v ↔ fvs_C Z (c * t) (c * v) := by
  unfold fvs_C InCone
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_le_mul_iff_right₀ hk,
    mul_right_inj' hk.ne']
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by nlinarith, fun s hs => ?_, h3⟩
    have := h2 (s / c) ⟨(le_div_iff₀ hc).2 (by linarith [hs.1]),
      (div_le_iff₀ hc).2 (by linarith [hs.2])⟩
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by nlinarith, fun s hs => h2 (c * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, h3⟩

/-! ### Rational-time approximation on a compact box -/

/-- `fvs_C Z t v` for some `t ∈ [a, b]`, `v ∈ [c, d]`. -/
def fvs_Box (Z : ℝ → ℝ × ℝ) (a b c d : ℝ) : Prop :=
  ∃ t ∈ Icc a b, ∃ v ∈ Icc c d, fvs_C Z t v

/-- The rational-time approximation of `fvs_Box`. -/
def fvs_Krat (z : ℚ → ℝ × ℝ) (a b c d : ℚ) : Prop :=
  ∀ n : ℕ, ∃ t v : ℚ, a ≤ t ∧ t ≤ b ∧ c ≤ v ∧ v ≤ d ∧
    (∀ s : ℚ, v ≤ s → s ≤ t →
      (z t).1 ≤ (z s).1 + 1 / ((n : ℝ) + 1) ∧ (z t).2 ≤ (z s).2 + 1 / ((n : ℝ) + 1)) ∧
    |(z v).2 - (z t).2| ≤ 1 / ((n : ℝ) + 1)

lemma fvs_measurableSet_Krat (a b c d : ℚ) :
    MeasurableSet {z : ℚ → ℝ × ℝ | fvs_Krat z a b c d} := by
  have hc : ∀ (t s : ℚ) (e : ℝ), Measurable fun z : ℚ → ℝ × ℝ =>
      (z t).1 ≤ (z s).1 + e ∧ (z t).2 ≤ (z s).2 + e := fun t s e =>
    (measurableSet_setOfPred.1 (measurableSet_le (measurable_fst.comp (measurable_pi_apply t))
      ((measurable_fst.comp (measurable_pi_apply s)).add_const e))).and
    (measurableSet_setOfPred.1 (measurableSet_le (measurable_snd.comp (measurable_pi_apply t))
      ((measurable_snd.comp (measurable_pi_apply s)).add_const e)))
  have ha : ∀ (t v : ℚ) (e : ℝ), Measurable fun z : ℚ → ℝ × ℝ => |(z v).2 - (z t).2| ≤ e :=
    fun t v e => measurableSet_setOfPred.1 (measurableSet_le
      (((measurable_snd.comp (measurable_pi_apply v)).sub
        (measurable_snd.comp (measurable_pi_apply t))).abs) measurable_const)
  exact measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.exists fun t =>
    Measurable.exists fun v => measurable_const.and (measurable_const.and (measurable_const.and
      (measurable_const.and ((Measurable.forall fun s => measurable_const.imp
        (measurable_const.imp (hc t s _))).and (ha t v _))))))

lemma fvs_Krat_congr {z z' : ℚ → ℝ × ℝ} {a b c d : ℚ} (hca : c ≤ a) (hdb : d ≤ b)
    (h : ∀ q : ℚ, c ≤ q → q ≤ b → z q = z' q) (hz : fvs_Krat z a b c d) :
    fvs_Krat z' a b c d := by
  intro n
  obtain ⟨t, v, h1, h2, h3, h4, h5, h6⟩ := hz n
  have ht := h t (hca.trans h1) h2
  have hv := h v h3 (h4.trans hdb)
  refine ⟨t, v, h1, h2, h3, h4, fun s hs1 hs2 => ?_, ?_⟩
  · rw [← ht, ← h s (h3.trans hs1) (hs2.trans h2)]; exact h5 s hs1 hs2
  · rw [← ht, ← hv]; exact h6

lemma fvs_coord_lt {x y : ℝ × ℝ} {η : ℝ} (h : dist x y < η) :
    |x.1 - y.1| < η ∧ |x.2 - y.2| < η := by
  rw [Prod.dist_eq] at h
  exact ⟨by rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_left _ _) h,
    by rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_right _ _) h⟩

lemma fvs_rat_near {a b x δ : ℝ} (hab : a < b) (hx : x ∈ Icc a b) (hδ : 0 < δ) :
    ∃ q : ℚ, a ≤ q ∧ (q : ℝ) ≤ b ∧ dist (q : ℝ) x < δ := by
  rw [show (∃ q : ℚ, a ≤ q ∧ (q : ℝ) ≤ b ∧ dist (q : ℝ) x < δ) ↔
    ∃ q : ℚ, a ≤ q ∧ (q : ℝ) ≤ b ∧ |(q : ℝ) - x| < δ by simp only [Real.dist_eq]]
  rcases lt_or_eq_of_le hx.2 with h | h
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right x hδ))
    refine ⟨q, by linarith [hx.1], (h2.trans_le (min_le_left _ _)).le, ?_⟩
    rw [abs_lt]; constructor <;> linarith [min_le_right b (x + δ)]
  · subst h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt hab (by linarith : x - δ < x))
    refine ⟨q, (le_max_left _ _).trans h1.le, h2.le, ?_⟩
    rw [abs_lt]; constructor <;> linarith [le_max_right a (x - δ)]

lemma fvs_rat_right {U : Set ℝ} (hU : IsOpen U) {x b : ℝ} (hx : x ∈ U) (hxb : x < b) :
    ∃ q : ℚ, x < q ∧ (q : ℝ) < b ∧ (q : ℝ) ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hxb (lt_add_of_pos_right x hδ))
  refine ⟨q, hq1, hq2.trans_le (min_le_left _ _), hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_right b (x + δ)]

lemma fvs_Krat_of_Box {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a b c d : ℚ} (hab : a < b)
    (hcd : c < d) (h : fvs_Box Z a b c d) : fvs_Krat (fun q : ℚ => Z q) a b c d := by
  obtain ⟨t, ht, v, hv, h1, h2, h3⟩ := h
  intro n
  set η : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hη2 : η + η = 1 / ((n : ℝ) + 1) := by rw [hηdef]; field_simp; ring
  obtain ⟨δ1, hδ1, hc1⟩ := Metric.continuous_iff.1 hZ t η hη
  obtain ⟨δ2, hδ2, hc2⟩ := Metric.continuous_iff.1 hZ v η hη
  obtain ⟨t', ht1, ht2, ht3⟩ := fvs_rat_near (by exact_mod_cast hab) ht hδ1
  obtain ⟨v', hv1, hv2, hv3⟩ := fvs_rat_near (by exact_mod_cast hcd) hv hδ2
  have Ht := fvs_coord_lt (hc1 t' ht3)
  have Hv := fvs_coord_lt (hc2 v' hv3)
  rw [Real.dist_eq] at ht3 hv3
  refine ⟨t', v', by exact_mod_cast ht1, by exact_mod_cast ht2, by exact_mod_cast hv1,
    by exact_mod_cast hv2, fun s hs1 hs2 => ?_, ?_⟩
  · have hs1' : (v' : ℝ) ≤ s := by exact_mod_cast hs1
    have hs2' : (s : ℝ) ≤ t' := by exact_mod_cast hs2
    have key : (Z t).1 ≤ (Z s).1 + η ∧ (Z t).2 ≤ (Z s).2 + η := by
      by_cases hsv : (s : ℝ) < v
      · have := fvs_coord_lt (hc2 s (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [abs_lt.1 hv3]))
        have hin := h2 v ⟨le_rfl, h1.le⟩
        exact ⟨by linarith [abs_lt.1 this.1, hin.1], by linarith [abs_lt.1 this.2, hin.2]⟩
      by_cases hst : t < s
      · have := fvs_coord_lt (hc1 s (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [abs_lt.1 ht3]))
        exact ⟨by linarith [abs_lt.1 this.1], by linarith [abs_lt.1 this.2]⟩
      · have hin := h2 s ⟨not_lt.1 hsv, not_lt.1 hst⟩
        exact ⟨by linarith [hin.1], by linarith [hin.2]⟩
    constructor <;> linarith [abs_lt.1 Ht.1, abs_lt.1 Ht.2, key.1, key.2]
  · show |(Z v').2 - (Z t').2| ≤ 1 / ((n : ℝ) + 1)
    rw [abs_le]; constructor <;> linarith [abs_lt.1 Ht.2, abs_lt.1 Hv.2]

lemma fvs_Box_of_Krat {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a b c d : ℚ} (hda : d < a)
    (h : fvs_Krat (fun q : ℚ => Z q) a b c d) : fvs_Box Z a b c d := by
  choose t v ht1 ht2 hv1 hv2 hts hvt using h
  obtain ⟨p0, hp0, φ, hφ, hlim⟩ := ((isCompact_Icc (a := (a : ℝ)) (b := b)).prod
    (isCompact_Icc (a := (c : ℝ)) (b := d))).tendsto_subseq
    (x := fun n => (((t n : ℚ) : ℝ), ((v n : ℚ) : ℝ)))
    (fun n => ⟨⟨show (a : ℝ) ≤ t n by exact_mod_cast ht1 n, show ((t n : ℚ) : ℝ) ≤ b by
      exact_mod_cast ht2 n⟩, ⟨show (c : ℝ) ≤ v n by exact_mod_cast hv1 n,
      show ((v n : ℚ) : ℝ) ≤ d by exact_mod_cast hv2 n⟩⟩)
  have hT : Tendsto (fun k => ((t (φ k) : ℚ) : ℝ)) atTop (𝓝 p0.1) :=
    (continuous_fst.tendsto _).comp hlim
  have hV : Tendsto (fun k => ((v (φ k) : ℚ) : ℝ)) atTop (𝓝 p0.2) :=
    (continuous_snd.tendsto _).comp hlim
  have hvt0 : p0.2 < p0.1 :=
    lt_of_le_of_lt hp0.2.2 (lt_of_lt_of_le (by exact_mod_cast hda) hp0.1.1)
  have he : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hZt : Tendsto (fun k => Z (t (φ k))) atTop (𝓝 (Z p0.1)) := (hZ.tendsto _).comp hT
  have hZv : Tendsto (fun k => Z (v (φ k))) atTop (𝓝 (Z p0.2)) := (hZ.tendsto _).comp hV
  have hrat : ∀ s : ℚ, p0.2 < s → (s : ℝ) < p0.1 → InCone Z p0.1 s := by
    intro s h1 h2
    have hev : ∀ᶠ k in atTop, ((v (φ k) : ℚ) : ℝ) < s ∧ (s : ℝ) < t (φ k) :=
      (hV.eventually (gt_mem_nhds h1)).and (hT.eventually (lt_mem_nhds h2))
    have hc1 : Tendsto (fun k => (Z s).1 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ((Z s).1 + 0)) :=
      tendsto_const_nhds.add he
    have hc2 : Tendsto (fun k => (Z s).2 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ((Z s).2 + 0)) :=
      tendsto_const_nhds.add he
    rw [add_zero] at hc1 hc2
    constructor
    · refine le_of_tendsto_of_tendsto ((continuous_fst.tendsto _).comp hZt) hc1 ?_
      filter_upwards [hev] with k hk
      exact (hts (φ k) s (by exact_mod_cast hk.1.le) (by exact_mod_cast hk.2.le)).1
    · refine le_of_tendsto_of_tendsto ((continuous_snd.tendsto _).comp hZt) hc2 ?_
      filter_upwards [hev] with k hk
      exact (hts (φ k) s (by exact_mod_cast hk.1.le) (by exact_mod_cast hk.2.le)).2
  refine ⟨p0.1, hp0.1, p0.2, hp0.2, hvt0, fun s hs => ?_, ?_⟩
  · rcases eq_or_lt_of_le hs.2 with hst | hst
    · rw [hst]; exact ⟨le_rfl, le_rfl⟩
    · have key : ∀ ε > 0, (Z p0.1).1 < (Z s).1 + ε ∧ (Z p0.1).2 < (Z s).2 + ε := by
        intro ε hε
        have hU : IsOpen {y : ℝ | (Z y).1 < (Z s).1 + ε ∧ (Z y).2 < (Z s).2 + ε} :=
          (isOpen_lt (continuous_fst.comp hZ) continuous_const).inter
            (isOpen_lt (continuous_snd.comp hZ) continuous_const)
        obtain ⟨q, hq1, hq2, hq3⟩ := fvs_rat_right hU
          (show s ∈ {y : ℝ | (Z y).1 < (Z s).1 + ε ∧ (Z y).2 < (Z s).2 + ε} from
            ⟨by linarith, by linarith⟩) hst
        have := hrat q (lt_of_le_of_lt hs.1 hq1) hq2
        exact ⟨this.1.trans_lt hq3.1, this.2.trans_lt hq3.2⟩
      exact ⟨le_of_forall_pos_lt_add fun ε hε => (key ε hε).1,
        le_of_forall_pos_lt_add fun ε hε => (key ε hε).2⟩
  · have hA : Tendsto (fun k => |(Z (v (φ k))).2 - (Z (t (φ k))).2|) atTop
        (𝓝 |(Z p0.2).2 - (Z p0.1).2|) :=
      (((continuous_snd.tendsto _).comp hZv).sub ((continuous_snd.tendsto _).comp hZt)).abs
    have h0 : |(Z p0.2).2 - (Z p0.1).2| ≤ 0 :=
      le_of_tendsto_of_tendsto hA he (Eventually.of_forall fun k => hvt (φ k))
    have := abs_nonpos_iff.1 h0
    linarith

lemma fvs_Krat_iff {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {a b c d : ℚ} (hab : a < b)
    (hcd : c < d) (hda : d < a) : fvs_Krat (fun q : ℚ => Z q) a b c d ↔ fvs_Box Z a b c d :=
  ⟨fvs_Box_of_Krat hZ hda, fvs_Krat_of_Box hZ hab hcd⟩

end FV
