import FV.Open39ScaleEv
import FV.BrownianRecords
import FV.RenewalMaxGerm

/-!
# FV Lemma 39 (root cone times at all scales): laws, symmetry, scaling, a.s. identification

* `fvs_law`: the law of four independent Brownian motions sampled at rational times is unique.
* `fvs_Bsw`: `(-B₀, B₁, -B₂, B₃)`, whose `ZB` is the coordinate swap of `ZB B` (`fvs_ZB_sw`).
* `fvs_ZB_Bsc`: Brownian scaling `ZB (Bsc B c) p t = c^{-1/2} ZB B p (c t)`.
* `fvs_ae_char`: a.s. the rational-time events `fvs_SL`, `fvs_TM` are the path events.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.LP GMS.FK2

set_option linter.unusedSectionVars false

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma fvs_aemeasurable_R {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P) :
    AEMeasurable (fvs_R B) P :=
  AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun _ =>
    (hB i).toIsPreBrownianReal.aemeasurable _

/-- **Uniqueness of the law** of four independent Brownian motions at rational times. -/
lemma fvs_law {B B' : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (hB' : ∀ i, IsBrownianReal (B' i) P)
    (hind' : iIndepFun (fun i ω => fun t => B' i t ω) P) :
    P.map (fvs_R B) = P.map (fvs_R B') := by
  have hI : ∀ B : Fin 4 → ℝ≥0 → Ω → ℝ, iIndepFun (fun i ω => fun t => B i t ω) P →
      iIndepFun (fun i ω (q : ℚ) => B i (q : ℝ).toNNReal ω) P := fun B h =>
    h.comp (fun _ (g : ℝ≥0 → ℝ) (q : ℚ) => g (q : ℝ).toNNReal)
      (fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)
  have hA : ∀ B : Fin 4 → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (B i) P) →
      ∀ i, AEMeasurable (fun ω (q : ℚ) => B i (q : ℝ).toNNReal ω) P := fun B hB i =>
    AEMeasurable.of_eval fun _ => (hB i).toIsPreBrownianReal.aemeasurable _
  have e1 := (hI B hind).map_fun_eq_pi_map (hA B hB)
  have e2 := (hI B' hind').map_fun_eq_pi_map (hA B' hB')
  rw [show fvs_R B = fun ω i (q : ℚ) => B i (q : ℝ).toNNReal ω from rfl, e1,
    show fvs_R B' = fun ω i (q : ℚ) => B' i (q : ℝ).toNNReal ω from rfl, e2]
  congr 1
  funext i
  exact fva2r_map_eq_bm (hB i).toIsPreBrownianReal (hB' i).toIsPreBrownianReal
    (fun q : ℚ => (q : ℝ).toNNReal)

lemma fvs_prob_eq {B B' : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (hB' : ∀ i, IsBrownianReal (B' i) P)
    (hind' : iIndepFun (fun i ω => fun t => B' i t ω) P) {T : Set (Fin 4 → ℚ → ℝ)}
    (hT : MeasurableSet T) : P (fvs_R B ⁻¹' T) = P (fvs_R B' ⁻¹' T) := by
  rw [← Measure.map_apply_of_aemeasurable (fvs_aemeasurable_R hB) hT,
    ← Measure.map_apply_of_aemeasurable (fvs_aemeasurable_R hB') hT, fvs_law hB hind hB' hind']

/-! ### Symmetry -/

/-- `(-B₀, B₁, -B₂, B₃)`. -/
def fvs_Bsw {Ω : Type*} (B : Fin 4 → ℝ≥0 → Ω → ℝ) : Fin 4 → ℝ≥0 → Ω → ℝ :=
  fun i => if i = 0 ∨ i = 2 then -B i else B i

lemma fvs_Bsw_bm {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P) (i : Fin 4) :
    IsBrownianReal (fvs_Bsw B i) P := by
  unfold fvs_Bsw
  split_ifs
  · exact (hB i).neg
  · exact hB i

lemma fvs_Bsw_indep {B : Fin 4 → ℝ≥0 → Ω → ℝ}
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) :
    iIndepFun (fun i ω => fun t => fvs_Bsw B i t ω) P := by
  have := hind.comp (fun i (g : ℝ≥0 → ℝ) => if i = 0 ∨ i = 2 then -g else g) (fun i => by
    by_cases h : i = 0 ∨ i = 2
    · simp only [h, ite_true]; exact measurable_neg
    · simp only [h, ite_false]; exact measurable_id)
  convert this using 2 with i
  funext ω t
  by_cases h : i = 0 ∨ i = 2
  · simp [fvs_Bsw, h]
  · simp [fvs_Bsw, h]

lemma fvs_ZB_sw {Ω : Type*} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (p : unitInterval) (ω : Ω) :
    PS.ZB (fvs_Bsw B) p ω = fvs_sw (PS.ZB B p ω) := by
  funext t
  have h0 : fvs_Bsw B 0 = -B 0 := by simp [fvs_Bsw]
  have h1 : fvs_Bsw B 1 = B 1 := by simp [fvs_Bsw]
  have h2 : fvs_Bsw B 2 = -B 2 := by simp [fvs_Bsw]
  have h3 : fvs_Bsw B 3 = B 3 := by simp [fvs_Bsw]
  unfold PS.ZB fvs_sw
  rw [h0, h1, h2, h3]
  by_cases ht : 0 ≤ t
  · simp only [ht, ite_true, Lmap, Pi.neg_apply, Prod.swap_prod_mk]
    ext <;> simp <;> ring
  · simp only [ht, ite_false, Lmap, Pi.neg_apply, Prod.swap_prod_mk]
    ext <;> simp <;> ring

/-! ### Scaling -/

lemma fvs_ZB_Bsc {Ω : Type} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (p : unitInterval) (ω : Ω) {c : ℝ}
    (hc : 0 < c) (t : ℝ) :
    PS.ZB (Bsc B c) p ω t = (√c)⁻¹ • PS.ZB B p ω (c * t) := by
  set α := Sheffield.alpha (p : ℝ)
  have e : ∀ u : ℝ, c.toNNReal * u.toNNReal = (c * u).toNNReal := fun u =>
    (Real.toNNReal_mul hc.le).symm
  have e2 : ((c.toNNReal : ℝ)) = c := Real.coe_toNNReal _ hc.le
  have hct : 0 ≤ c * t ↔ 0 ≤ t := ⟨fun h => nonneg_of_mul_nonneg_right h hc, fun h =>
    mul_nonneg hc.le h⟩
  unfold PS.ZB Bsc
  simp only [e, e2, hct]
  by_cases ht : 0 ≤ t
  · simp only [ht, ite_true, Lmap, Prod.smul_mk, smul_eq_mul]
    rw [show c * (α * t) = α * (c * t) by ring]
    ext <;> simp <;> ring
  · simp only [ht, ite_false, Lmap, Prod.smul_mk, smul_eq_mul]
    rw [show c * (α * -t) = α * -(c * t) by ring, show c * -t = -(c * t) by ring]
    ext <;> simp <;> ring

lemma fvs_H_scale (Z : ℝ → ℝ × ℝ) {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (M : ℝ) :
    fvs_H (fun s => k • Z (c * s)) M ↔ fvs_H Z (c * M) := by
  constructor
  · rintro ⟨t, v, h1, h2, h3⟩
    exact ⟨c * t, c * v, by nlinarith, by nlinarith, (fvs_C_scale Z hk hc t v).1 h3⟩
  · rintro ⟨t, v, h1, h2, h3⟩
    refine ⟨t / c, v / c, div_neg_of_neg_of_pos h1 hc, (lt_div_iff₀ hc).2 (by linarith), ?_⟩
    rw [fvs_C_scale Z hk hc, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
    exact h3

/-! ### The rational-time events and the a.s. identification -/

/-- The germ event in sample space. -/
def fvs_SL (α : ℝ) : Set (Fin 4 → ℚ → ℝ) := fvs_zq α ⁻¹' fvs_S0

/-- The large-scale event in sample space. -/
def fvs_TM (α : ℝ) (M : ℚ) : Set (Fin 4 → ℚ → ℝ) := fvs_zq α ⁻¹' {z | fvs_Hq z M}

lemma fvs_measurableSet_SL (α : ℝ) : MeasurableSet (fvs_SL α) :=
  fvs_measurable_zq α fvs_measurableSet_S0

lemma fvs_measurableSet_TM (α : ℝ) (M : ℚ) : MeasurableSet (fvs_TM α M) :=
  fvs_measurable_zq α (fvs_measurableSet_Hq M)

lemma fvs_alpha_le (p : unitInterval) : 0 ≤ Sheffield.alpha (p : ℝ) ∧ Sheffield.alpha (p : ℝ) ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [p.2.1]) zero_le_one⟩

lemma fvs_SL_local (p : unitInterval) (ε : ℚ) (hε : 0 < ε) (x y : Fin 4 → ℚ → ℝ)
    (h : ∀ i, ∀ q : ℚ, q ≤ ε → x i q = y i q) (hx : x ∈ fvs_SL (Sheffield.alpha (p : ℝ))) :
    y ∈ fvs_SL (Sheffield.alpha (p : ℝ)) :=
  fvs_S0_local (fun q hq => fvs_zx_local (fvs_alpha_le p).1 (fvs_alpha_le p).2 h
    (by rw [← Rat.cast_abs]; exact_mod_cast hq)) hx hε

/-- **A.s. identification** of the rational-time events. -/
lemma fvs_ae_char {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (p : unitInterval) :
    ∀ᵐ ω ∂P, Continuous (PS.ZB B p ω) ∧
      (fvs_R B ω ∈ fvs_SL (Sheffield.alpha (p : ℝ)) ↔
        ∀ ε : ℚ, 0 < ε → fvs_G (PS.ZB B p ω) ε) ∧
      ∀ M : ℚ, 0 ≤ M → (fvs_R B ω ∈ fvs_TM (Sheffield.alpha (p : ℝ)) M ↔
        fvs_H (PS.ZB B p ω) M) := by
  filter_upwards [ae_all_iff.2 fun i => (hB i).cont, PS.ae_continuous_ZB B hB p] with ω hc hZ
  have e : fvs_zq (Sheffield.alpha (p : ℝ)) (fvs_R B ω) = fun q : ℚ => PS.ZB B p ω q := by
    funext q; exact fvs_zx_R B p hc q
  refine ⟨hZ, ?_, fun M hM => ?_⟩
  · simp only [fvs_SL, mem_preimage, e, fvs_S0, mem_setOf_eq]
    exact forall₂_congr fun ε _ => fvs_Gq_iff hZ ε
  · simp only [fvs_TM, mem_preimage, e, mem_setOf_eq]
    exact fvs_Hq_iff hZ hM

end FV
