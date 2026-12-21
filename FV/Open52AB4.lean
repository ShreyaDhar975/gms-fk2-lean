import FV.Open52AB3

/-!
# FV §15, `fvq_StmtBridge`, part 4: the bridge identity from a fixed starting point

For a correlated Brownian motion `W`, `x ∈ D`, times `s₁ < ρ₀ < ⋯ < ρ_j < s₂` and
`T = s₂ - s₁`:
`E[1{x + W ∈ D on [0,T]} (F(x + W(ρ - s₁)) - K F(x, x + W(T))) H(x + W(T))] = 0`
(`fvqa_D_real`). Both sides are computed with the multi-time killed density `fvqa_multi`; the
killed bridge density `fvx_brj` is the chain density divided by `q_T(x, y) > 0`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvqa_ofReal_ind {α : Type*} {S : Set α} {y : α} {c d : ℝ} (hc : y ∈ S → 0 ≤ c)
    (hd : 0 ≤ d) :
    ENNReal.ofReal (S.indicator 1 y * c * d) = S.indicator 1 y * ENNReal.ofReal c * ENNReal.ofReal d := by
  by_cases h : y ∈ S
  · simp only [indicator_of_mem h, Pi.one_apply, one_mul]
    exact ENNReal.ofReal_mul (hc h)
  · simp [indicator_of_notMem h]

lemma fvqa_ofReal_key {A m B D w : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m) (hB : 0 ≤ B) (hD : 0 < D)
    (hw : 0 ≤ w) :
    ENNReal.ofReal D * ENNReal.ofReal (A * m * B / D * w) =
      ENNReal.ofReal A * ENNReal.ofReal m * ENNReal.ofReal B * ENNReal.ofReal w := by
  rw [← ENNReal.ofReal_mul hD.le, show D * (A * m * B / D * w) = A * m * B * w by
    field_simp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hA]

lemma fvqa_stay_end {x : ℝ × ℝ} {w : PathL} {T : ℝ} (h : (x, w) ∈ fvn_StaySet T) (hT : 0 ≤ T) :
    0 < (x + w T).1 ∧ 0 < (x + w T).2 :=
  h T ⟨hT, le_rfl⟩

lemma fvqa_posneg (c : ℝ) : max c 0 - max (-c) 0 = c := by
  rcases le_total c 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma fvqa_int_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hC ω)

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

/-- **The bridge identity, nonnegative `ℝ≥0∞` form.** -/
theorem fvqa_D_lint (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → PathL}
    (hW : IsCorrBM P p W) {x : ℝ × ℝ} (hx1 : 0 < x.1) (hx2 : 0 < x.2) {j : ℕ}
    {ρ : Fin (j + 1) → ℝ} (hρ : StrictMono ρ) {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0)
    (h2 : ρ (Fin.last j) < s₂) {a : (Fin (j + 1) → ℝ × ℝ) → ℝ} (ha : Measurable a)
    (ha0 : ∀ u, 0 ≤ a u) {Ca : ℝ} (haC : ∀ u, a u ≤ Ca) {b : ℝ × ℝ → ℝ} (hb : Measurable b)
    (hb0 : ∀ y, 0 ≤ b y) :
    ∫⁻ ω, (fvn_StaySet (s₂ - s₁)).indicator 1 (x, W ω) *
        ENNReal.ofReal (a fun i => x + W ω (ρ i - s₁)) * ENNReal.ofReal (b (x + W ω (s₂ - s₁))) ∂P =
      ∫⁻ ω, (fvn_StaySet (s₂ - s₁)).indicator 1 (x, W ω) *
        ENNReal.ofReal (fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω (s₂ - s₁))) *
          ENNReal.ofReal (b (x + W ω (s₂ - s₁))) ∂P := by
  have hω1 := fva9_om_gt hp0 hp1
  have hω2 := fva9_om_lt hp0 hp1
  obtain ⟨hpos, -⟩ := hCK _ hω1 hω2
  set ω₀ := fva9_om p
  set T := s₂ - s₁ with hT
  have hT0 : 0 < T := by
    have := hρ.monotone (Fin.zero_le (Fin.last j)); simp only [hT]; linarith
  set τ : Fin (j + 1) → ℝ := fun i => ρ i - s₁ with hτdef
  have hτ : StrictMono τ := fun a b hab => by simp only [τ]; linarith [hρ hab]
  have hτl : τ (Fin.last j) < T := by simp only [τ, hT]; linarith
  set t : Fin (j + 2) → ℝ := Fin.snoc τ T with htdef
  have ht := fvqa_strictMono_snoc hτ hτl
  have ht0' : t 0 = ρ 0 - s₁ := by
    simp only [t, show (0 : Fin (j + 2)) = (0 : Fin (j + 1)).castSucc from rfl, Fin.snoc_castSucc, τ]
  have ht0 : 0 < t 0 := by rw [ht0']; linarith
  have htl : t (Fin.last (j + 1)) = T := by simp [t]
  have hxW : fvn_pol p x ∈ fva2i_W ω₀ := fvn_pol_mem hp0 hp1 hx1 hx2
  have hcartm : Measurable (fvn_cart (p : ℝ)) := fvn_measurable_cart p
  -- left side via the `(j+2)`-time density
  set g : (Fin (j + 2) → ℝ × ℝ) → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (a fun i => v i.castSucc) * ENNReal.ofReal (b (v (Fin.last (j + 1))))
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp (ha.comp (Measurable.of_eval fun i =>
      measurable_pi_apply _))).mul (ENNReal.measurable_ofReal.comp (hb.comp
      (measurable_pi_apply _)))
  have hL : ∀ ω, (fvn_StaySet T).indicator 1 (x, W ω) *
      ENNReal.ofReal (a fun i => x + W ω (ρ i - s₁)) * ENNReal.ofReal (b (x + W ω T)) =
      (fvn_StaySet (t (Fin.last (j + 1)))).indicator 1 (x, W ω) * g (fun i => x + W ω (t i)) := by
    intro ω
    simp only [g, htl, t, Fin.snoc_castSucc, Fin.snoc_last, τ]
    ring
  simp_rw [hL]
  rw [fvqa_multi hp0 hp1 hWKP (j + 1) t ht ht0 P W hW x hx1 hx2 g hg]
  -- right side via the one-time density
  set g₂ : (Fin 1 → ℝ × ℝ) → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (fvqa_KD hp0 hp1 ρ s₁ s₂ a x (v 0)) * ENNReal.ofReal (b (v 0))
  have hg₂ : Measurable g₂ := by
    have hK := fvqa_KD_measurable hp0 hp1 ρ s₁ s₂ ha
    exact (ENNReal.measurable_ofReal.comp (hK.comp (measurable_const.prodMk
      (measurable_pi_apply 0)))).mul (ENNReal.measurable_ofReal.comp (hb.comp
      (measurable_pi_apply _)))
  have hR : ∀ ω, (fvn_StaySet T).indicator 1 (x, W ω) *
      ENNReal.ofReal (fvqa_KD hp0 hp1 ρ s₁ s₂ a x (x + W ω T)) * ENNReal.ofReal (b (x + W ω T)) =
      (fvn_StaySet ((fun _ : Fin 1 => T) (Fin.last 0))).indicator 1 (x, W ω) *
        g₂ (fun i => x + W ω ((fun _ : Fin 1 => T) i)) := by
    intro ω; simp only [g₂]; ring
  simp_rw [hR]
  have hsm1 : StrictMono (fun _ : Fin 1 => T) := fun a b hab => by
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b] at hab; exact absurd hab (lt_irrefl _)
  rw [fvqa_multi hp0 hp1 hWKP 0 _ hsm1 hT0 P W hW x hx1 hx2 g₂ hg₂, fvqa_pi_one]
  -- pointwise identification
  have hmc : Measurable (fun z : Fin (j + 2) → ℝ × ℝ =>
      fvx_chainE ω₀ (fvx_Q ω₀ (t 0) (fvn_pol p x)) t 1 z * g (fun i => fvn_cart p (z i))) :=
    (fvx_chainE_measurable ω₀ (fvx_Q_measurable ω₀ measurable_const measurable_const
      measurable_id) t measurable_const).mul
      (hg.comp (Measurable.of_eval fun i => hcartm.comp (measurable_pi_apply i)))
  rw [fvqa_pi_snoc ω₀ j _ hmc]
  refine lintegral_congr_ae ((fva2e_polar_ae ω₀).mono fun q hq => ?_)
  dsimp only
  have hqW : q ∈ fva2i_W ω₀ := hq
  obtain ⟨hb0', hbi, -⟩ := fvx_brj_mass hCK ω₀ hω1 hω2 ρ hρ (fvn_pol p x) q s₁ s₂ hxW hqW h1 h2
  have hcart := fvn_cart_mem hp0 hp1 hq.1 hq.2
  -- the right side
  have hKc := fvqa_KD_cart hp0 hp1 ρ s₁ s₂ a hx1 hx2 hqW
  have hai : Integrable (fun z => a (fun i => fvn_cart p (z i)) *
      fvx_brj ω₀ ρ ((fvn_pol p x, q), (s₁, s₂)) z) (fvx_pi ω₀ j) :=
    hbi.bdd_mul (ha.comp (Measurable.of_eval fun i =>
      hcartm.comp (measurable_pi_apply i))).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha0 _)]; exact haC _)
  have hofr : ENNReal.ofReal (fvqa_KD hp0 hp1 ρ s₁ s₂ a x (fvn_cart p q)) =
      ∫⁻ z, ENNReal.ofReal (a (fun i => fvn_cart p (z i))) *
        ENNReal.ofReal (fvx_brj ω₀ ρ ((fvn_pol p x, q), (s₁, s₂)) z) ∂(fvx_pi ω₀ j) := by
    rw [hKc, ofReal_integral_eq_lintegral_ofReal hai (hb0'.mono fun z hz =>
      mul_nonneg (ha0 _) hz)]
    exact lintegral_congr fun z => ENNReal.ofReal_mul (ha0 _)
  have hm3 : Measurable fun z : Fin (j + 1) → ℝ × ℝ =>
      ENNReal.ofReal (a (fun i => fvn_cart p (z i))) *
        ENNReal.ofReal (fvx_brj ω₀ ρ ((fvn_pol p x, q), (s₁, s₂)) z) :=
    (ENNReal.measurable_ofReal.comp (ha.comp (Measurable.of_eval fun i =>
      hcartm.comp (measurable_pi_apply i)))).mul (ENNReal.measurable_ofReal.comp
      (fvx_brj_measurable ω₀ ρ).of_uncurry_left)
  have hch1 : fvx_chainE ω₀ (fvx_Q ω₀ T (fvn_pol p x)) (fun _ : Fin 1 => T) 1 (fun _ => q) =
      fvx_Q ω₀ T (fvn_pol p x) q * fvx_wt q := by
    simp [fvx_chainE, fvx_midE]
  rw [hch1]
  simp only [g₂, hofr]
  rw [← lintegral_mul_const _ hm3, ← lintegral_const_mul _ (hm3.mul_const _)]
  -- compare the integrands
  refine lintegral_congr_ae ((fvx_pi_ae ω₀ j).mono fun z hz => ?_)
  dsimp only
  rw [ht0', fvqa_chainE_snoc]
  have hcs : (fun i : Fin (j + 1) => fvn_cart p ((Fin.snoc z q : Fin (j + 2) → ℝ × ℝ) i.castSucc))
      = fun i => fvn_cart p (z i) := by funext i; simp
  simp only [g, hcs, Fin.snoc_last, Pi.one_apply, mul_one]
  have hmid : fvx_midE ω₀ τ z = fvx_midE ω₀ ρ z := by
    unfold fvx_midE
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [τ]; congr 1; ring
  have hlast : T - τ (Fin.last j) = s₂ - ρ (Fin.last j) := by simp only [T, τ]; ring
  rw [hmid, hlast]
  -- the bridge density times `q_T`
  obtain ⟨hmid0, hmidE⟩ := fvx_mid_ofReal hCK ω₀ hω1 hω2 ρ hρ z hz
  obtain ⟨hw0, hwE⟩ := fvx_prodw_ofReal z fun i => (hz i).1
  have hA := fvx_q_nonneg hCK ω₀ hω1 hω2 (ρ 0 - s₁) (by linarith) _ _ hxW (hz 0)
  have hB := fvx_q_nonneg hCK ω₀ hω1 hω2 (s₂ - ρ (Fin.last j)) (by linarith) _ _
    (hz (Fin.last j)) hqW
  have hD := hpos T hT0 _ _ hxW hqW
  have hkey := fvqa_ofReal_key hA hmid0 hB hD hw0
  simp only [fvx_wt] at hwE
  simp only [fvx_brj, fvx_Q, fvx_wt]
  rw [← hmidE, ← hwE]
  calc ENNReal.ofReal (fva_qpol ω₀ (ρ 0 - s₁) (fvn_pol p x).1 (fvn_pol p x).2 (z 0).1 (z 0).2) *
        ENNReal.ofReal (fva2b_mid ω₀ ρ z) *
        ENNReal.ofReal (fva_qpol ω₀ (s₂ - ρ (Fin.last j)) (z (Fin.last j)).1 (z (Fin.last j)).2
          q.1 q.2) * ENNReal.ofReal (∏ i, (z i).1) * ENNReal.ofReal q.1 *
        (ENNReal.ofReal (a fun i => fvn_cart p (z i)) * ENNReal.ofReal (b (fvn_cart p q)))
      = ENNReal.ofReal (fva_qpol ω₀ T (fvn_pol p x).1 (fvn_pol p x).2 q.1 q.2) *
          ENNReal.ofReal (fva_qpol ω₀ (ρ 0 - s₁) (fvn_pol p x).1 (fvn_pol p x).2 (z 0).1 (z 0).2 *
            fva2b_mid ω₀ ρ z * fva_qpol ω₀ (s₂ - ρ (Fin.last j)) (z (Fin.last j)).1
              (z (Fin.last j)).2 q.1 q.2 / fva_qpol ω₀ T (fvn_pol p x).1 (fvn_pol p x).2 q.1 q.2 *
            ∏ i, (z i).1) * ENNReal.ofReal q.1 *
          (ENNReal.ofReal (a fun i => fvn_cart p (z i)) * ENNReal.ofReal (b (fvn_cart p q))) := by
        rw [hkey]
    _ = _ := by ring

end FV
