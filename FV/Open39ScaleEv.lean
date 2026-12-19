import FV.Open39ScaleDet

/-!
# FV Lemma 39 (root cone times at all scales): the events through rational times

* `fvs_G Z ε`: a left root cone interval `[v, t] ⊂ (-ε, ε)` (closed characterization `fvs_C`);
  `fvs_H Z M`: a left root cone interval with `t > M`.
* `fvs_Gq`, `fvs_Hq`: their rational-time versions, exact for continuous paths.
* `fvs_zx α x`: the two-sided path `Lmap (W₀(α·), W₁)` read off from the values `x i q` of four
  processes at rational times (via `limsup` along `⌊(n+1)s⌋/(n+1)`), measurable in `x`, local,
  and equal to `ZB` for continuous Brownian paths.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

noncomputable section

namespace FV

open GMS GMS.LP

/-- A left root cone interval inside `(-ε, ε)`. -/
def fvs_G (Z : ℝ → ℝ × ℝ) (ε : ℝ) : Prop :=
  ∃ t v, -ε < v ∧ v < 0 ∧ 0 < t ∧ t < ε ∧ fvs_C Z t v

/-- A left root cone interval with terminal time `> M`. -/
def fvs_H (Z : ℝ → ℝ × ℝ) (M : ℝ) : Prop := ∃ t v, v < 0 ∧ M < t ∧ fvs_C Z t v

/-- Rational version of `fvs_G`. -/
def fvs_Gq (z : ℚ → ℝ × ℝ) (ε : ℚ) : Prop :=
  ∃ a b c d : ℚ, -ε < c ∧ c < d ∧ d < 0 ∧ 0 < a ∧ a < b ∧ b < ε ∧ fvs_Krat z a b c d

/-- Rational version of `fvs_H`. -/
def fvs_Hq (z : ℚ → ℝ × ℝ) (M : ℚ) : Prop :=
  ∃ a b c d : ℚ, c < d ∧ d < 0 ∧ M < a ∧ a < b ∧ fvs_Krat z a b c d

lemma fvs_Gq_iff {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (ε : ℚ) :
    fvs_Gq (fun q : ℚ => Z q) ε ↔ fvs_G Z ε := by
  constructor
  · rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, hK⟩
    obtain ⟨t, ht, v, hv, hC⟩ := fvs_Box_of_Krat hZ (h3.trans h4) hK
    have h1' : (-ε : ℝ) < c := by exact_mod_cast h1
    have h3' : (d : ℝ) < 0 := by exact_mod_cast h3
    have h4' : (0 : ℝ) < a := by exact_mod_cast h4
    have h6' : (b : ℝ) < ε := by exact_mod_cast h6
    exact ⟨t, v, by linarith [hv.1], by linarith [hv.2], by linarith [ht.1], by linarith [ht.2],
      hC⟩
  · rintro ⟨t, v, h1, h2, h3, h4, hC⟩
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn h1
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn h2
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn h3
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h4
    refine ⟨a, b, c, d, by exact_mod_cast hc1, by exact_mod_cast hc2.trans hd1,
      by exact_mod_cast hd2, by exact_mod_cast ha1, by exact_mod_cast ha2.trans hb1,
      by exact_mod_cast hb2, fvs_Krat_of_Box hZ (by exact_mod_cast ha2.trans hb1)
        (by exact_mod_cast hc2.trans hd1) ⟨t, ⟨ha2.le, hb1.le⟩, v, ⟨hc2.le, hd1.le⟩, hC⟩⟩

lemma fvs_Hq_iff {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) {M : ℚ} (hM : 0 ≤ M) :
    fvs_Hq (fun q : ℚ => Z q) M ↔ fvs_H Z M := by
  constructor
  · rintro ⟨a, b, c, d, h2, h3, h4, h5, hK⟩
    have hda : d < a := by linarith
    obtain ⟨t, ht, v, hv, hC⟩ := fvs_Box_of_Krat hZ hda hK
    have h3' : (d : ℝ) < 0 := by exact_mod_cast h3
    have h4' : (M : ℝ) < a := by exact_mod_cast h4
    exact ⟨t, v, by linarith [hv.2], by linarith [ht.1], hC⟩
  · rintro ⟨t, v, h2, h3, hC⟩
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show v - 1 < v by linarith)
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn h2
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn h3
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + 1 by linarith)
    refine ⟨a, b, c, d, by exact_mod_cast hc2.trans hd1,
      by exact_mod_cast hd2, by exact_mod_cast ha1, by exact_mod_cast ha2.trans hb1,
      fvs_Krat_of_Box hZ (by exact_mod_cast ha2.trans hb1)
        (by exact_mod_cast hc2.trans hd1) ⟨t, ⟨ha2.le, hb1.le⟩, v, ⟨hc2.le, hd1.le⟩, hC⟩⟩

lemma fvs_measurableSet_Gq (ε : ℚ) : MeasurableSet {z : ℚ → ℝ × ℝ | fvs_Gq z ε} :=
  measurableSet_setOfPred.2 (Measurable.exists fun _ => Measurable.exists fun _ =>
    Measurable.exists fun _ => Measurable.exists fun _ => measurable_const.and
      (measurable_const.and (measurable_const.and (measurable_const.and (measurable_const.and
        (measurable_const.and (measurableSet_setOfPred.1 (fvs_measurableSet_Krat _ _ _ _))))))))

lemma fvs_measurableSet_Hq (M : ℚ) : MeasurableSet {z : ℚ → ℝ × ℝ | fvs_Hq z M} :=
  measurableSet_setOfPred.2 (Measurable.exists fun _ => Measurable.exists fun _ =>
    Measurable.exists fun _ => Measurable.exists fun _ => measurable_const.and
      (measurable_const.and (measurable_const.and (measurable_const.and
        (measurableSet_setOfPred.1 (fvs_measurableSet_Krat _ _ _ _))))))

lemma fvs_Gq_mono {z : ℚ → ℝ × ℝ} {ε ε' : ℚ} (h : ε ≤ ε') (hz : fvs_Gq z ε) : fvs_Gq z ε' := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, hK⟩ := hz
  exact ⟨a, b, c, d, by linarith, h2, h3, h4, h5, by linarith, hK⟩

lemma fvs_Gq_local {z z' : ℚ → ℝ × ℝ} {ε : ℚ} (h : ∀ q : ℚ, |q| ≤ ε → z q = z' q)
    (hz : fvs_Gq z ε) : fvs_Gq z' ε := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, hK⟩ := hz
  refine ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, fvs_Krat_congr (by linarith) (by linarith)
    (fun q hq1 hq2 => h q ?_) hK⟩
  rw [abs_le]; constructor <;> linarith

/-- The germ set in path space: left root cone intervals inside `(-ε, ε)` for every `ε`. -/
def fvs_S0 : Set (ℚ → ℝ × ℝ) := {z | ∀ ε : ℚ, 0 < ε → fvs_Gq z ε}

lemma fvs_measurableSet_S0 : MeasurableSet fvs_S0 :=
  measurableSet_setOfPred.2 (Measurable.forall fun _ => measurable_const.imp
    (measurableSet_setOfPred.1 (fvs_measurableSet_Gq _)))

lemma fvs_S0_local {z z' : ℚ → ℝ × ℝ} {ε₀ : ℚ} (h : ∀ q : ℚ, |q| ≤ ε₀ → z q = z' q)
    (hz : z ∈ fvs_S0) (hε₀ : 0 < ε₀) : z' ∈ fvs_S0 := by
  intro ε hε
  exact fvs_Gq_mono (min_le_left ε ε₀) (fvs_Gq_local (fun q hq => h q (hq.trans
    (min_le_right _ _))) (hz _ (lt_min hε hε₀)))

/-! ### Paths from rational-time values -/

/-- The rational times `⌊(n+1)s⌋/(n+1) ≤ s`. -/
def fvs_r (n : ℕ) (s : ℝ) : ℚ := ((⌊((n : ℝ) + 1) * s⌋ : ℤ) : ℚ) / ((n : ℚ) + 1)

lemma fvs_r_cast (n : ℕ) (s : ℝ) :
    ((fvs_r n s : ℚ) : ℝ) = (⌊((n : ℝ) + 1) * s⌋ : ℝ) / ((n : ℝ) + 1) := by
  unfold fvs_r; push_cast; rfl

lemma fvs_r_le (n : ℕ) (s : ℝ) : ((fvs_r n s : ℚ) : ℝ) ≤ s := by
  rw [fvs_r_cast, div_le_iff₀ (by positivity)]
  have := Int.floor_le (((n : ℝ) + 1) * s)
  linarith

lemma fvs_r_gt (n : ℕ) (s : ℝ) : s - 1 / ((n : ℝ) + 1) < ((fvs_r n s : ℚ) : ℝ) := by
  rw [fvs_r_cast]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have := Int.lt_floor_add_one (((n : ℝ) + 1) * s)
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn]
  linarith

lemma fvs_r_tendsto (s : ℝ) : Tendsto (fun n => ((fvs_r n s : ℚ) : ℝ)) atTop (𝓝 s) := by
  have h1 : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => (fvs_r_gt n s).le) (fun n => fvs_r_le n s)

/-- The value at time `s` read off from rational-time values. -/
def fvs_ext (f : ℚ → ℝ) (s : ℝ) : ℝ := limsup (fun n : ℕ => f (fvs_r n s)) atTop

lemma fvs_ext_eq {g : ℝ≥0 → ℝ} (hg : Continuous g) (s : ℝ) :
    fvs_ext (fun q : ℚ => g (q : ℝ).toNNReal) s = g s.toNNReal :=
  (((hg.tendsto _).comp ((continuous_real_toNNReal.tendsto s).comp
    (fvs_r_tendsto s)))).limsup_eq

lemma fvs_ext_local {f f' : ℚ → ℝ} {ε : ℚ} (h : ∀ q : ℚ, q ≤ ε → f q = f' q) {s : ℝ}
    (hs : s ≤ ε) : fvs_ext f s = fvs_ext f' s := by
  unfold fvs_ext
  congr 1
  funext n
  exact h _ (by exact_mod_cast (fvs_r_le n s).trans hs)

lemma fvs_measurable_ext (i : Fin 4) (s : ℝ) :
    Measurable fun x : Fin 4 → ℚ → ℝ => fvs_ext (x i) s :=
  Measurable.limsup fun _ => (measurable_pi_apply _).comp (measurable_pi_apply i)

/-- The two-sided path read off from rational-time values (the formula of `PS.ZB`). -/
def fvs_zx (α : ℝ) (x : Fin 4 → ℚ → ℝ) (t : ℝ) : ℝ × ℝ :=
  Lmap (if 0 ≤ t then (fvs_ext (x 0) (α * t), fvs_ext (x 1) t)
    else (fvs_ext (x 2) (α * -t), fvs_ext (x 3) (-t)))

/-- The path at rational times. -/
def fvs_zq (α : ℝ) (x : Fin 4 → ℚ → ℝ) : ℚ → ℝ × ℝ := fun q => fvs_zx α x q

lemma fvs_measurable_zq (α : ℝ) : Measurable (fvs_zq α) := by
  refine Measurable.of_eval fun q => ?_
  by_cases h : 0 ≤ (q : ℝ)
  · simp only [fvs_zq, fvs_zx, h, ite_true]
    exact continuous_Lmap.measurable.comp
      ((fvs_measurable_ext 0 _).prodMk (fvs_measurable_ext 1 _))
  · simp only [fvs_zq, fvs_zx, h, ite_false]
    exact continuous_Lmap.measurable.comp
      ((fvs_measurable_ext 2 _).prodMk (fvs_measurable_ext 3 _))

lemma fvs_zx_local {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x y : Fin 4 → ℚ → ℝ} {ε : ℚ}
    (h : ∀ i, ∀ q : ℚ, q ≤ ε → x i q = y i q) {t : ℝ} (ht : |t| ≤ ε) :
    fvs_zx α x t = fvs_zx α y t := by
  rw [abs_le] at ht
  unfold fvs_zx
  by_cases h0 : 0 ≤ t
  · simp only [h0, ite_true]
    rw [fvs_ext_local (h 0) (s := α * t) (by nlinarith), fvs_ext_local (h 1) ht.2]
  · simp only [h0, ite_false]
    rw [fvs_ext_local (h 2) (s := α * -t) (by nlinarith), fvs_ext_local (h 3) (by linarith)]

/-- The sample of four processes at rational times. -/
def fvs_R {Ω : Type*} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (ω : Ω) : Fin 4 → ℚ → ℝ :=
  fun i (q : ℚ) => B i (q : ℝ).toNNReal ω

lemma fvs_zx_R {Ω : Type*} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (p : unitInterval) {ω : Ω}
    (hc : ∀ i, Continuous (B i · ω)) (t : ℝ) :
    fvs_zx (Sheffield.alpha (p : ℝ)) (fvs_R B ω) t = PS.ZB B p ω t := by
  unfold fvs_zx PS.ZB fvs_R
  simp only [fvs_ext_eq (hc _)]

end FV
