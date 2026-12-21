import FV.Open52AB5

/-!
# FV §15, `fvq_StmtBridge`, part 6: the future functional after `s₁`

`fvqa_A f = 1{f ∈ s₀ + D on [s₁,s₂]} (F(f(ρ)) - K^{s₀+D}F(f(s₁), f(s₂))) h(f(s₁), f(s₂))`.
`fvqa_claimC`: for every correlated Brownian motion `W` and every `y`,
`E[A(X) Ψ₂(X)] = 0` for `X = y + W(· - s₁)` (simple Markov property at `s₂`, then
`fvqa_D_real`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvqa_X_apply (z : ℝ × ℝ) (r₀ : ℝ) (w : PathL) (r : ℝ) : fvq_X z r₀ w r = z + w (r - r₀) :=
  rfl

lemma fvqa_measurable_X (r₀ : ℝ) : Measurable fun q : (ℝ × ℝ) × PathL => fvq_X q.1 r₀ q.2 := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)

lemma fvqa_stayS_X (s₀ y : ℝ × ℝ) (s₁ s₂ : ℝ) (w : PathL) :
    fvq_X y s₁ w ∈ fvq_stayS s₀ s₁ s₂ ↔ (y - s₀, w) ∈ fvn_StaySet (s₂ - s₁) := by
  simp only [fvq_stayS, fvn_StaySet, mem_ofPred_eq, mem_Icc, fvqa_X_apply, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  constructor
  · intro h s hs
    have := h (s₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [show s₁ + s - s₁ = s by ring] at this
    constructor <;> linarith [this.1, this.2]
  · intro h r hr
    have := h (r - s₁) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    constructor <;> linarith [this.1, this.2]

lemma fvqa_measurableSet_stayS (s₀ : ℝ × ℝ) (s₁ s₂ : ℝ) :
    MeasurableSet (fvq_stayS s₀ s₁ s₂) := by
  have : fvq_stayS s₀ s₁ s₂ =
      (fun f : PathL => (f s₁ - s₀, shiftR s₁ f)) ⁻¹' fvn_StaySet (s₂ - s₁) := by
    ext f
    have h := fvqa_stayS_X s₀ (f s₁) s₁ s₂ (shiftR s₁ f)
    have hf : ∀ r ∈ Icc s₁ s₂, fvq_X (f s₁) s₁ (shiftR s₁ f) r = f r := fun r hr => by
      rw [fvqa_X_apply, shiftR_apply, max_eq_left (by linarith [hr.1]),
        show s₁ + (r - s₁) = r by ring]
      abel
    have hiff : fvq_X (f s₁) s₁ (shiftR s₁ f) ∈ fvq_stayS s₀ s₁ s₂ ↔ f ∈ fvq_stayS s₀ s₁ s₂ := by
      simp only [fvq_stayS, mem_ofPred_eq]
      exact forall₂_congr fun r hr => by rw [hf r hr]
    rw [mem_preimage, ← h, hiff]
  rw [this]
  exact (fvn_measurableSet_StaySet _).preimage
    (((ContinuousMap.measurable_eval s₁).sub measurable_const).prodMk
      (fvqa_measurable_shift s₁))

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

/-- The functional on `[s₁, s₂]`. -/
def fvqa_A (s₀ : ℝ × ℝ) {j : ℕ} (ρ : Fin (j + 1) → ℝ) (s₁ s₂ : ℝ)
    (F : (Fin (j + 1) → ℝ × ℝ) → ℝ) (h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (f : PathL) : ℝ :=
  (fvq_stayS s₀ s₁ s₂).indicator 1 f *
    (F (fun i => f (ρ i)) - fvq_KS p hp0 hp1 s₀ ρ s₁ s₂ F (f s₁) (f s₂)) * h (f s₁, f s₂)

lemma fvqa_KS_eq (s₀ : ℝ × ℝ) {j : ℕ} (ρ : Fin (j + 1) → ℝ) (s₁ s₂ : ℝ)
    (F : (Fin (j + 1) → ℝ × ℝ) → ℝ) (x y : ℝ × ℝ) :
    fvq_KS p hp0 hp1 s₀ ρ s₁ s₂ F x y =
      fvqa_KD hp0 hp1 ρ s₁ s₂ (fun u => F fun i => s₀ + u i) (x - s₀) (y - s₀) := rfl

include hp0 hp1

lemma fvqa_A_local (s₀ : ℝ × ℝ) {j : ℕ} {ρ : Fin (j + 1) → ℝ} (hρ : StrictMono ρ) {s₁ s₂ : ℝ}
    (h1 : s₁ < ρ 0) (h2 : ρ (Fin.last j) < s₂) (F : (Fin (j + 1) → ℝ × ℝ) → ℝ)
    (h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) {f f' : PathL} (hff : ∀ r ∈ Icc s₁ s₂, f r = f' r) :
    fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h f = fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h f' := by
  have hs : s₁ ≤ s₂ := by have := hρ.monotone (Fin.zero_le (Fin.last j)); linarith
  have hρi : ∀ i, ρ i ∈ Icc s₁ s₂ := fun i =>
    ⟨(h1.trans_le (hρ.monotone (Fin.zero_le i))).le,
      ((hρ.monotone (Fin.le_last i)).trans_lt h2).le⟩
  have hmem : f ∈ fvq_stayS s₀ s₁ s₂ ↔ f' ∈ fvq_stayS s₀ s₁ s₂ := by
    simp only [fvq_stayS, mem_ofPred_eq]
    exact forall₂_congr fun r hr => by rw [hff r hr]
  have e1 : (fvq_stayS s₀ s₁ s₂).indicator (1 : PathL → ℝ) f =
      (fvq_stayS s₀ s₁ s₂).indicator 1 f' := by
    by_cases hm : f ∈ fvq_stayS s₀ s₁ s₂
    · rw [indicator_of_mem hm, indicator_of_mem (hmem.1 hm)]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt hmem.2 hm)]
  have e2 : (fun i => f (ρ i)) = fun i => f' (ρ i) := funext fun i => hff _ (hρi i)
  unfold fvqa_A
  rw [e1, e2, hff s₁ ⟨le_rfl, hs⟩, hff s₂ ⟨hs, le_rfl⟩]

lemma fvqa_A_measurable (s₀ : ℝ × ℝ) {j : ℕ} (ρ : Fin (j + 1) → ℝ) (s₁ s₂ : ℝ)
    {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF : Measurable F) {h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hh : Measurable h) : Measurable (fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h) := by
  have hF' : Measurable fun u : Fin (j + 1) → ℝ × ℝ => F fun i => s₀ + u i :=
    hF.comp (Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i))
  have hK := fvqa_KD_measurable hp0 hp1 ρ s₁ s₂ hF'
  have e1 := ContinuousMap.measurable_eval (X := ℝ) (Y := ℝ × ℝ) s₁
  have e2 := ContinuousMap.measurable_eval (X := ℝ) (Y := ℝ × ℝ) s₂
  have hKS' := hK.comp ((e1.sub measurable_const).prodMk (e2.sub measurable_const)
    (f := fun f : PathL => f s₁ - s₀) (g := fun f : PathL => f s₂ - s₀))
  have hKS : Measurable fun f : PathL => fvq_KS p hp0 hp1 s₀ ρ s₁ s₂ F (f s₁) (f s₂) := hKS'
  have hI : Measurable fun f : PathL => (fvq_stayS s₀ s₁ s₂).indicator (1 : PathL → ℝ) f :=
    measurable_const.indicator (fvqa_measurableSet_stayS s₀ s₁ s₂)
  have hFm : Measurable fun f : PathL => F (fun i => f (ρ i)) :=
    hF.comp (Measurable.of_eval fun i => ContinuousMap.measurable_eval _)
  have hhm : Measurable fun f : PathL => h (f s₁, f s₂) := hh.comp (e1.prodMk e2)
  have := (hI.mul (hFm.sub hKS)).mul hhm
  exact this

lemma fvqa_A_bound (hCK : Imported.WedgeKernelCK) (s₀ : ℝ × ℝ) {j : ℕ} {ρ : Fin (j + 1) → ℝ}
    (hρ : StrictMono ρ) {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0) (h2 : ρ (Fin.last j) < s₂)
    {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} {CF : ℝ} (hCF : ∀ u, |F u| ≤ CF)
    {h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {Ch : ℝ} (hCh : ∀ u, |h u| ≤ Ch) (f : PathL) :
    |fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h f| ≤ (CF + CF) * Ch := by
  have hs : s₁ ≤ s₂ := by have := hρ.monotone (Fin.zero_le (Fin.last j)); linarith
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  unfold fvqa_A
  by_cases hm : f ∈ fvq_stayS s₀ s₁ s₂
  · rw [indicator_of_mem hm, Pi.one_apply, one_mul, abs_mul]
    have hy1 := hm s₁ ⟨le_rfl, hs⟩
    have hy2 := hm s₂ ⟨hs, le_rfl⟩
    have hK := fvqa_KD_bound hp0 hp1 hCK hρ h1 h2 (F := fun u => F fun i => s₀ + u i)
      (fun u => hCF _) (x := f s₁ - s₀) (y := f s₂ - s₀)
      (by simp only [Prod.fst_sub]; linarith [hy1.1]) (by simp only [Prod.snd_sub]; linarith [hy1.2])
      (by simp only [Prod.fst_sub]; linarith [hy2.1]) (by simp only [Prod.snd_sub]; linarith [hy2.2])
    rw [fvqa_KS_eq]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add (hCF _) hK)) (hCh _) (abs_nonneg _)
      (by linarith)
  · rw [indicator_of_notMem hm, zero_mul, zero_mul, abs_zero]
    positivity

/-- **Claim C**: after the simple Markov property at `s₁`, the conditional expectation of the
future part vanishes from every starting point. -/
theorem fvqa_claimC (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → PathL}
    (hW : IsCorrBM P p W) (s₀ : ℝ × ℝ) {j : ℕ} {ρ : Fin (j + 1) → ℝ} (hρ : StrictMono ρ)
    {s₁ s₂ : ℝ} (h1 : s₁ < ρ 0) (h2 : ρ (Fin.last j) < s₂)
    {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF : Measurable F) {CF : ℝ} (hCF : ∀ u, |F u| ≤ CF)
    {h : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hh : Measurable h) {Ch : ℝ} (hCh : ∀ u, |h u| ≤ Ch)
    {Ψ₂ : PathL → ℝ} (hΨ₂ : Measurable Ψ₂) {C₂ : ℝ} (hC₂ : ∀ f, |Ψ₂ f| ≤ C₂)
    (hloc₂ : ∀ f f' : PathL, (∀ r, s₂ ≤ r → f r = f' r) → Ψ₂ f = Ψ₂ f') (y : ℝ × ℝ) :
    ∫ ω, fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h (fvq_X y s₁ (W ω)) * Ψ₂ (fvq_X y s₁ (W ω)) ∂P = 0 := by
  have hs : s₁ < s₂ := by have := hρ.monotone (Fin.zero_le (Fin.last j)); linarith
  set T := s₂ - s₁ with hT
  have hT0 : 0 < T := by linarith
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hXm := fvqa_measurable_X
  -- the case `y ∉ s₀ + D`
  by_cases hy : s₀.1 < y.1 ∧ s₀.2 < y.2
  swap
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [hW.ae_zero] with ω h0
    have hnot : fvq_X y s₁ (W ω) ∉ fvq_stayS s₀ s₁ s₂ := fun hm => by
      have := hm s₁ ⟨le_rfl, hs.le⟩
      rw [fvqa_X_apply, sub_self, h0, add_zero] at this
      exact hy this
    simp [fvqa_A, indicator_of_notMem hnot]
  -- simple Markov property at time `T` for `W`
  set φ₂ : ℝ × ℝ → ℝ := fun v => ∫ ω', Ψ₂ (fvq_X v s₂ (shiftR T (W ω'))) ∂P
  have hφ₂ : Measurable φ₂ :=
    ((hΨ₂.comp ((hXm s₂).comp (measurable_fst.prodMk ((fvqa_measurable_shift T).comp
      (hW.1.comp measurable_snd))))).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hφ₂C : ∀ v, |φ₂ v| ≤ C₂ := fun v => by
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω' => Ψ₂ (fvq_X v s₂ (shiftR T (W ω')))) (C := C₂)
      (Eventually.of_forall fun ω' => by rw [Real.norm_eq_abs]; exact hC₂ _)
    simpa using this
  set K : PathL × PathL → ℝ := fun sw =>
    fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h (fvq_X y s₁ sw.1) * Ψ₂ (fvq_X (y + sw.1 T) s₂ sw.2)
  have hK : Measurable K :=
    ((fvqa_A_measurable hp0 hp1 s₀ ρ s₁ s₂ hF hh).comp ((hXm s₁).comp
      (measurable_const.prodMk measurable_fst))).mul (hΨ₂.comp ((hXm s₂).comp
      ((measurable_const.add ((ContinuousMap.measurable_eval T).comp measurable_fst)).prodMk
        measurable_snd)))
  have hKb : ∃ C, ∀ q, |K q| ≤ C := ⟨(CF + CF) * Ch * C₂, fun q => by
    simp only [K, abs_mul]
    exact mul_le_mul (fvqa_A_bound hp0 hp1 hCK s₀ hρ h1 h2 hCF hCh _) (hC₂ _) (abs_nonneg _)
      (by have := (abs_nonneg _).trans (fvqa_A_bound hp0 hp1 hCK s₀ hρ h1 h2 hCF hCh 0); linarith)⟩
  have hAstop : ∀ w : PathL, fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h (fvq_X y s₁ (stopR T w)) =
      fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h (fvq_X y s₁ w) := fun w =>
    fvqa_A_local hp0 hp1 s₀ hρ h1 h2 F h fun r hr => by
      rw [fvqa_X_apply, fvqa_X_apply, stopR_apply, min_eq_left (by linarith [hr.2])]
  have hpt : ∀ ω, fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h (fvq_X y s₁ (W ω)) * Ψ₂ (fvq_X y s₁ (W ω)) =
      K (stopR T (W ω), shiftR T (W ω)) := by
    intro ω
    simp only [K, hAstop, stopR_apply, min_self]
    congr 1
    refine hloc₂ _ _ fun r hr => ?_
    rw [fvqa_X_apply, fvqa_X_apply, shiftR_apply, max_eq_left (by linarith),
      show T + (r - s₂) = r - s₁ by simp only [T]; ring]
    abel
  simp_rw [hpt]
  rw [fvqa_markov_int hW hT0.le K hK hKb]
  have hin : ∀ ω, ∫ ω', K (stopR T (W ω), shiftR T (W ω')) ∂P =
      fvqa_A hp0 hp1 s₀ ρ s₁ s₂ F h (fvq_X y s₁ (W ω)) * φ₂ (y + W ω T) := by
    intro ω
    simp only [K, hAstop, stopR_apply, min_self, φ₂]
    exact integral_const_mul _ _
  simp_rw [hin]
  -- reduction to the fixed-start bridge identity
  set x' := y - s₀
  have hx1 : 0 < x'.1 := by simp only [x', Prod.fst_sub]; linarith [hy.1]
  have hx2 : 0 < x'.2 := by simp only [x', Prod.snd_sub]; linarith [hy.2]
  set a : (Fin (j + 1) → ℝ × ℝ) → ℝ := fun u => F fun i => s₀ + u i
  have ha : Measurable a :=
    hF.comp (Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i))
  set b : ℝ × ℝ → ℝ := fun v => h (y, s₀ + v) * φ₂ (s₀ + v)
  have hb : Measurable b := (hh.comp (measurable_const.prodMk (measurable_const.add
    measurable_id))).mul (hφ₂.comp (measurable_const.add measurable_id))
  have hbC : ∀ v, |b v| ≤ Ch * C₂ := fun v => by
    simp only [b, abs_mul]
    exact mul_le_mul (hCh _) (hφ₂C _) (abs_nonneg _) ((abs_nonneg _).trans (hCh 0))
  have hD := fvqa_D_real hp0 hp1 hCK hWKP P hW hx1 hx2 hρ h1 h2 ha (Ca := CF) (fun u => hCF _)
    hb hbC
  rw [← hD]
  refine integral_congr_ae ?_
  filter_upwards [hW.ae_zero] with ω h0
  have hs1 : fvq_X y s₁ (W ω) s₁ = y := by rw [fvqa_X_apply, sub_self, h0, add_zero]
  have hs2 : fvq_X y s₁ (W ω) s₂ = s₀ + (x' + W ω T) := by
    rw [fvqa_X_apply]; simp only [x', T]; abel
  have hind : (fvq_stayS s₀ s₁ s₂).indicator (1 : PathL → ℝ) (fvq_X y s₁ (W ω)) =
      (fvn_StaySet (s₂ - s₁)).indicator (1 : (ℝ × ℝ) × PathL → ℝ) (x', W ω) := by
    by_cases hm : (x', W ω) ∈ fvn_StaySet (s₂ - s₁)
    · rw [indicator_of_mem hm, indicator_of_mem ((fvqa_stayS_X s₀ y s₁ s₂ (W ω)).2 hm)]; rfl
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt (fvqa_stayS_X s₀ y s₁ s₂ (W ω)).1 hm)]
  have hFa : F (fun i => fvq_X y s₁ (W ω) (ρ i)) = a (fun i => x' + W ω (ρ i - s₁)) := by
    simp only [a, fvqa_X_apply, x']
    congr 1; funext i; abel
  simp only [fvqa_A, hind, hFa, hs1, hs2, fvqa_KS_eq, b]
  have hyx : s₀ + (x' + W ω T) = y + W ω T := by simp only [x']; abel
  rw [show y - s₀ = x' from rfl, show s₀ + (x' + W ω T) - s₀ = x' + W ω T by abel, hyx]
  ring

end FV
