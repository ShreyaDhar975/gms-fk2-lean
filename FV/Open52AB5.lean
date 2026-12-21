import FV.Open52AB4

/-!
# FV §15, `fvq_StmtBridge`, part 5: the bridge identity from a fixed start, real form

`fvqa_D_real`: for bounded measurable `F, H` (any sign), `x ∈ D`,
`E[1{x + W ∈ D on [0,T]} (F(x + W(ρ - s₁)) - K F(x, x + W(T))) H(x + W(T))] = 0`.
Obtained from `fvqa_D_lint` by splitting `F` and `H` into positive and negative parts.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvqa_abs_ind_le {α : Type*} (S : Set α) (y : α) : |S.indicator (1 : α → ℝ) y| ≤ 1 := by
  by_cases h : y ∈ S <;> simp [h]

lemma fvqa_abs_max_le (c : ℝ) : |max c 0| ≤ |c| := by
  rcases le_total c 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

section fixed

variable (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
  {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → PathL}
  (hW : IsCorrBM P p W) {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) {j : ℕ}
  {ρ : Fin (j + 1) → ℝ} (hρ : StrictMono ρ) {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0)
  (h2 : ρ (Fin.last j) < s₂)
include hCK hW hx1 hx2 hρ h1 h2

omit hp0 hp1 hCK hx1 hx2 hρ h1 h2 in
lemma fvqa_meas_I : Measurable fun ω =>
    (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) :=
  (measurable_const.indicator (fvn_measurableSet_StaySet _)).comp
    (measurable_const.prodMk hW.1)

omit hp0 hp1 hCK hx1 hx2 hρ h1 h2 in
lemma fvqa_meas_X : Measurable fun ω => fun i => x + W ω (ρ i - s₁) :=
  Measurable.of_eval fun _ => measurable_const.add ((ContinuousMap.measurable_eval _).comp hW.1)

omit hp0 hp1 hCK hx1 hx2 hρ h1 h2 in
lemma fvqa_meas_Y : Measurable fun ω => x + W ω (s₂ - s₁) :=
  measurable_const.add ((ContinuousMap.measurable_eval _).comp hW.1)

lemma fvqa_int_A {c : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hc : Measurable c) {Cc : ℝ}
    (hcC : ∀ u, |c u| ≤ Cc) {e : ℝ × ℝ → ℝ} (he : Measurable e) {Ce : ℝ} (heC : ∀ y, |e y| ≤ Ce) :
    Integrable (fun ω => (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
      c (fun i => x + W ω (ρ i - s₁)) * e (x + W ω (s₂ - s₁))) P := by
  refine fvqa_int_bdd ((fvqa_meas_I P hW).mul (hc.comp (fvqa_meas_X P hW))
    |>.mul (he.comp (fvqa_meas_Y P hW))) (C := 1 * Cc * Ce) fun ω => ?_
  rw [abs_mul, abs_mul]
  have := fvqa_abs_ind_le (fvn_StaySet (s₂ - s₁)) (x, W ω)
  have h0 : 0 ≤ Cc := (abs_nonneg _).trans (hcC 0)
  gcongr
  exacts [hcC _, heC _]

lemma fvqa_int_K {c : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hc : Measurable c) {Cc : ℝ}
    (hcC : ∀ u, |c u| ≤ Cc) {e : ℝ × ℝ → ℝ} (he : Measurable e) {Ce : ℝ} (heC : ∀ y, |e y| ≤ Ce) :
    Integrable (fun ω => (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
      fvqa_KD hp0 hp1 ρ s₁ s₂ c x (x + W ω (s₂ - s₁)) * e (x + W ω (s₂ - s₁))) P := by
  have hT0 : 0 ≤ s₂ - s₁ := by
    have := hρ.monotone (Fin.zero_le (Fin.last j)); linarith
  have hK := (fvqa_KD_measurable hp0 hp1 ρ s₁ s₂ hc).comp
    ((measurable_const : Measurable fun _ : Ω => x).prodMk (fvqa_meas_Y P hW (x := x) (s₁ := s₁) (s₂ := s₂)))
  refine fvqa_int_bdd (((fvqa_meas_I P hW).mul hK).mul (he.comp (fvqa_meas_Y P hW)))
    (C := Cc * Ce) fun ω => ?_
  have h0 : 0 ≤ Cc := (abs_nonneg _).trans (hcC 0)
  have h0' : 0 ≤ Ce := (abs_nonneg _).trans (heC 0)
  by_cases hm : (x, W ω) ∈ fvn_StaySet (s₂ - s₁)
  · have hy := fvqa_stay_end hm hT0
    simp only [Function.comp, indicator_of_mem hm, Pi.one_apply, one_mul, abs_mul]
    exact mul_le_mul (fvqa_KD_bound hp0 hp1 hCK hρ h1 h2 hcC hx1 hx2 hy.1 hy.2) (heC _)
      (abs_nonneg _) h0
  · simp only [Function.comp, indicator_of_notMem hm, zero_mul, abs_zero]
    positivity

include hWKP in
/-- Nonnegative `F`, `H`. -/
lemma fvqa_D_nn {a : (Fin (j + 1) → ℝ × ℝ) → ℝ} (ha : Measurable a) (ha0 : ∀ u, 0 ≤ a u)
    {Ca : ℝ} (haC : ∀ u, |a u| ≤ Ca) {b : ℝ × ℝ → ℝ} (hb : Measurable b) (hb0 : ∀ y, 0 ≤ b y)
    {Cb : ℝ} (hbC : ∀ y, |b y| ≤ Cb) :
    ∫ ω, (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        a (fun i => x + W ω (ρ i - s₁)) * b (x + W ω (s₂ - s₁)) ∂P =
      ∫ ω, (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁)) * b (x + W ω (s₂ - s₁)) ∂P := by
  have hT0 : 0 ≤ s₂ - s₁ := by
    have := hρ.monotone (Fin.zero_le (Fin.last j)); linarith
  have hK := (fvqa_KD_measurable hp0 hp1 ρ s₁ s₂ ha).comp
    ((measurable_const : Measurable fun _ : Ω => x).prodMk (fvqa_meas_Y P hW (x := x) (s₁ := s₁) (s₂ := s₂)))
  have hKnn : ∀ ω, (x, W ω) ∈ fvn_StaySet (s₂ - s₁) →
      0 ≤ fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁)) := fun ω hm => by
    have hy := fvqa_stay_end hm hT0
    exact fvqa_KD_nonneg hp0 hp1 hCK hρ h1 h2 ha0 hx1 hx2 hy.1 hy.2
  have hindnn : ∀ ω, 0 ≤ (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) :=
    fun ω => indicator_nonneg (fun _ _ => zero_le_one) _
  have hm1 : AEStronglyMeasurable (fun ω =>
      (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        a (fun i => x + W ω (ρ i - s₁)) * b (x + W ω (s₂ - s₁))) P :=
    ((fvqa_meas_I P hW).mul (ha.comp (fvqa_meas_X P hW)) |>.mul
        (hb.comp (fvqa_meas_Y P hW))).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω =>
      (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁)) * b (x + W ω (s₂ - s₁))) P :=
    (((fvqa_meas_I P hW).mul hK).mul (hb.comp (fvqa_meas_Y P hW))).aestronglyMeasurable
  have hn1 : 0 ≤ᵐ[P] (fun ω =>
      (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        a (fun i => x + W ω (ρ i - s₁)) * b (x + W ω (s₂ - s₁))) :=
    Eventually.of_forall fun ω => mul_nonneg (mul_nonneg (hindnn ω) (ha0 _)) (hb0 _)
  have hn2 : 0 ≤ᵐ[P] (fun ω =>
      (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁)) * b (x + W ω (s₂ - s₁))) := by
    refine Eventually.of_forall fun ω => ?_
    by_cases hm : (x, W ω) ∈ fvn_StaySet (s₂ - s₁)
    · exact mul_nonneg (mul_nonneg (hindnn ω) (hKnn ω hm)) (hb0 _)
    · simp [indicator_of_notMem hm]
  rw [integral_eq_lintegral_of_nonneg_ae hn1 hm1, integral_eq_lintegral_of_nonneg_ae hn2 hm2]
  congr 1
  rw [lintegral_congr fun ω => fvqa_ofReal_ind (fun _ => ha0 _) (hb0 _),
    lintegral_congr fun ω => fvqa_ofReal_ind (hKnn ω) (hb0 _)]
  have haC' : ∀ u, a u ≤ Ca := fun u => (le_abs_self _).trans (haC u)
  exact fvqa_D_lint hp0 hp1 hCK hWKP P hW hx1 hx2 hρ h1 h2 ha ha0 haC' hb hb0

include hWKP in
/-- Nonnegative `F`, any `H`. -/
lemma fvqa_D_nn_a {a : (Fin (j + 1) → ℝ × ℝ) → ℝ} (ha : Measurable a) (ha0 : ∀ u, 0 ≤ a u)
    {Ca : ℝ} (haC : ∀ u, |a u| ≤ Ca) {b : ℝ × ℝ → ℝ} (hb : Measurable b)
    {Cb : ℝ} (hbC : ∀ y, |b y| ≤ Cb) :
    ∫ ω, (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        a (fun i => x + W ω (ρ i - s₁)) * b (x + W ω (s₂ - s₁)) ∂P =
      ∫ ω, (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁)) * b (x + W ω (s₂ - s₁)) ∂P := by
  set bp : ℝ × ℝ → ℝ := fun y => max (b y) 0
  set bn : ℝ × ℝ → ℝ := fun y => max (-b y) 0
  have hbp : Measurable bp := hb.max measurable_const
  have hbn : Measurable bn := hb.neg.max measurable_const
  have hbpC : ∀ y, |bp y| ≤ Cb := fun y => (fvqa_abs_max_le _).trans (hbC y)
  have hbnC : ∀ y, |bn y| ≤ Cb := fun y => (fvqa_abs_max_le _).trans (by rw [abs_neg]; exact hbC y)
  have hsplit : ∀ y, b y = bp y - bn y := fun y => (fvqa_posneg (b y)).symm
  have e1 := fvqa_D_nn hp0 hp1 hCK hWKP P hW hx1 hx2 hρ h1 h2 ha ha0 haC hbp
    (fun _ => le_max_right _ _) hbpC
  have e2 := fvqa_D_nn hp0 hp1 hCK hWKP P hW hx1 hx2 hρ h1 h2 ha ha0 haC hbn
    (fun _ => le_max_right _ _) hbnC
  simp_rw [hsplit, mul_sub]
  rw [integral_sub (fvqa_int_A hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 ha haC hbp hbpC)
      (fvqa_int_A hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 ha haC hbn hbnC),
    integral_sub (fvqa_int_K hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 ha haC hbp hbpC)
      (fvqa_int_K hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 ha haC hbn hbnC), e1, e2]

include hWKP in
/-- **The bridge identity from a fixed starting point** (any bounded `F`, `H`). -/
theorem fvqa_D_real {a : (Fin (j + 1) → ℝ × ℝ) → ℝ} (ha : Measurable a)
    {Ca : ℝ} (haC : ∀ u, |a u| ≤ Ca) {b : ℝ × ℝ → ℝ} (hb : Measurable b)
    {Cb : ℝ} (hbC : ∀ y, |b y| ≤ Cb) :
    ∫ ω, (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        (a (fun i => x + W ω (ρ i - s₁)) - fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁))) *
        b (x + W ω (s₂ - s₁)) ∂P = 0 := by
  have hT0 : 0 ≤ s₂ - s₁ := by
    have := hρ.monotone (Fin.zero_le (Fin.last j)); linarith
  set ap : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun u => max (a u) 0
  set an : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun u => max (-a u) 0
  have hap : Measurable ap := ha.max measurable_const
  have han : Measurable an := ha.neg.max measurable_const
  have hapC : ∀ u, |ap u| ≤ Ca := fun u => (fvqa_abs_max_le _).trans (haC u)
  have hanC : ∀ u, |an u| ≤ Ca := fun u => (fvqa_abs_max_le _).trans (by rw [abs_neg]; exact haC u)
  have e1 := fvqa_D_nn_a hp0 hp1 hCK hWKP P hW hx1 hx2 hρ h1 h2 hap (fun _ => le_max_right _ _)
    hapC hb hbC
  have e2 := fvqa_D_nn_a hp0 hp1 hCK hWKP P hW hx1 hx2 hρ h1 h2 han (fun _ => le_max_right _ _)
    hanC hb hbC
  have ha_eq : a = fun u => ap u - an u := funext fun u => (fvqa_posneg (a u)).symm
  have hpt : ∀ ω, (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x, W ω) *
        (a (fun i => x + W ω (ρ i - s₁)) - fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁))) *
        b (x + W ω (s₂ - s₁)) =
      ((fvn_StaySet (s₂ - s₁)).indicator 1 (x, W ω) * ap (fun i => x + W ω (ρ i - s₁)) *
          b (x + W ω (s₂ - s₁)) -
        (fvn_StaySet (s₂ - s₁)).indicator 1 (x, W ω) *
          fvqa_KD hp0 hp1 ρ s₁ s₂ ap x (x + W ω (s₂ - s₁)) * b (x + W ω (s₂ - s₁))) -
      ((fvn_StaySet (s₂ - s₁)).indicator 1 (x, W ω) * an (fun i => x + W ω (ρ i - s₁)) *
          b (x + W ω (s₂ - s₁)) -
        (fvn_StaySet (s₂ - s₁)).indicator 1 (x, W ω) *
          fvqa_KD hp0 hp1 ρ s₁ s₂ an x (x + W ω (s₂ - s₁)) * b (x + W ω (s₂ - s₁))) := by
    intro ω
    by_cases hm : (x, W ω) ∈ fvn_StaySet (s₂ - s₁)
    · have hy := fvqa_stay_end hm hT0
      have hK := fvqa_KD_sub hp0 hp1 hCK hρ h1 h2 hap han hapC hanC hx1 hx2 hy.1 hy.2
      rw [← ha_eq] at hK
      rw [hK]
      have : a (fun i => x + W ω (ρ i - s₁)) = ap (fun i => x + W ω (ρ i - s₁)) -
          an (fun i => x + W ω (ρ i - s₁)) := (fvqa_posneg _).symm
      rw [this]; ring
    · simp [indicator_of_notMem hm]
  simp_rw [hpt]
  rw [integral_sub, integral_sub, integral_sub, e1, e2, sub_self, sub_self, sub_self]
  all_goals first
    | exact fvqa_int_A hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 hap hapC hb hbC
    | exact fvqa_int_A hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 han hanC hb hbC
    | exact fvqa_int_K hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 hap hapC hb hbC
    | exact fvqa_int_K hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 han hanC hb hbC
    | exact (fvqa_int_A hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 hap hapC hb hbC).sub
        (fvqa_int_K hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 hap hapC hb hbC)
    | exact (fvqa_int_A hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 han hanC hb hbC).sub
        (fvqa_int_K hp0 hp1 hCK P hW hx1 hx2 hρ h1 h2 han hanC hb hbC)

end fixed

end FV
