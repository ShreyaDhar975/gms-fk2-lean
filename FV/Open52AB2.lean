import FV.Open52AB1
import FV.BrownianExcChain

/-!
# FV §15, `fvq_StmtBridge`, part 2: the multi-time killed density

`fvqa_multi`: for a correlated Brownian motion `W`, a start point `x ∈ D = (0,∞)²` and times
`0 < t₀ < ⋯ < t_n`,
`E[1{x + W ∈ D on [0,t_n]} g(x + W(t₀), …, x + W(t_n))]
  = ∫ q_{t₀}(pol x, z₀) ∏ q_{t_{i+1}-t_i}(z_i, z_{i+1}) g(cart z) ∏ r_i dz`
(chain of whitened polar killed kernels, `fvx_chainE`). Induction on `n`: simple Markov property
at `t₀` (`fvqa_markov_lint`) and the one-time killed density (`Imported.WedgeKernelPolar`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology MeasurableSpace
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- Splitting the stay event at an intermediate time. -/
lemma fvqa_stay_split (x : ℝ × ℝ) (w : PathL) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    (x, w) ∈ fvn_StaySet T ↔
      (x, w) ∈ fvn_StaySet a ∧ (x + w a, shiftR a w) ∈ fvn_StaySet (T - a) := by
  simp only [fvn_StaySet, mem_ofPred_eq, mem_Icc, shiftR_apply, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  constructor
  · intro h
    refine ⟨fun s hs => h s ⟨hs.1, hs.2.trans haT⟩, fun s hs => ?_⟩
    rw [max_eq_left hs.1]
    have := h (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h1, h2⟩ s hs
    rcases le_total s a with hsa | hsa
    · exact h1 s ⟨hs.1, hsa⟩
    · have := h2 (s - a) ⟨by linarith, by linarith [hs.2]⟩
      rw [max_eq_left (by linarith), show a + (s - a) = s by ring] at this
      constructor <;> linarith [this.1, this.2]

lemma fvqa_ind_split (x : ℝ × ℝ) (w : PathL) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    (fvn_StaySet T).indicator (1 : (ℝ × ℝ) × PathL → ℝ≥0∞) (x, w) =
      (fvn_StaySet a).indicator 1 (x, w) *
        (fvn_StaySet (T - a)).indicator 1 (x + w a, shiftR a w) := by
  have h := fvqa_stay_split x w ha haT
  by_cases h1 : (x, w) ∈ fvn_StaySet a <;> by_cases h2 : (x + w a, shiftR a w) ∈ fvn_StaySet (T - a)
  all_goals simp_all [Set.indicator]

/-- The stay event before `a` only depends on the path stopped at `a`. -/
lemma fvqa_stay_stop (x : ℝ × ℝ) (w : PathL) (a : ℝ) :
    (x, stopR a w) ∈ fvn_StaySet a ↔ (x, w) ∈ fvn_StaySet a := by
  simp only [fvn_StaySet, mem_ofPred_eq, mem_Icc, stopR_apply]
  constructor
  · intro h s hs; have := h s hs; rwa [min_eq_left hs.2] at this
  · intro h s hs; rw [min_eq_left hs.2]; exact h s hs

lemma fvqa_measurable_stayInd (u : ℝ) :
    Measurable ((fvn_StaySet u).indicator (1 : (ℝ × ℝ) × PathL → ℝ≥0∞)) :=
  measurable_const.indicator (fvn_measurableSet_StaySet u)

/-- One-point product measure. -/
lemma fvqa_pi_one (ω : ℝ) (φ : (Fin 1 → ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ z, φ z ∂(fvx_pi ω 0) = ∫⁻ q, φ (fun _ => q) ∂(fva2e_polar ω) := by
  have hmp := measurePreserving_funUnique (fva2e_polar ω) (Fin 1)
  set e := MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)
  have hF : ∀ z, φ z = (fun q => φ (fun _ => q)) (e z) := by
    intro z; congr 1; funext i; rw [Fin.fin_one_eq_zero i]; rfl
  rw [lintegral_congr hF]
  exact hmp.lintegral_comp_emb e.measurableEmbedding (fun q => φ (fun _ => q))

lemma fvqa_measurable_cons {α : Type*} [MeasurableSpace α] {n : ℕ} {f : α → ℝ × ℝ}
    {g : α → Fin (n + 1) → ℝ × ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => (Fin.cons (f a) (g a) : Fin (n + 2) → ℝ × ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using hf
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply k).comp hg

lemma fvqa_measurable_cons' (n : ℕ) :
    Measurable fun x : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) =>
      (Fin.cons x.1 x.2 : Fin (n + 2) → ℝ × ℝ) :=
  fvqa_measurable_cons measurable_fst measurable_snd

/-- Splitting off the first point of the product measure. -/
lemma fvqa_pi_cons (ω : ℝ) (n : ℕ) (φ : (Fin (n + 2) → ℝ × ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂(fvx_pi ω (n + 1)) =
      ∫⁻ q, ∫⁻ z', φ (Fin.cons q z') ∂(fvx_pi ω n) ∂(fva2e_polar ω) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => fva2e_polar ω) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ × ℝ) 0
  have hF : ∀ z, φ z = φ (e.symm (e z)) := fun z => by rw [e.symm_apply_apply]
  rw [lintegral_congr hF, hmp.lintegral_comp_emb e.measurableEmbedding (fun x => φ (e.symm x))]
  have hsymm : ∀ x : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ), e.symm x = Fin.cons x.1 x.2 := by
    intro x; simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [lintegral_congr (fun x => congrArg φ (hsymm x))]
  exact lintegral_prod (fun x : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) => φ (Fin.cons x.1 x.2))
    (hφ.comp (fvqa_measurable_cons' n)).aemeasurable

variable {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hp0 hp1

/-- **The multi-time killed density** of correlated Brownian motion in the quadrant. -/
theorem fvqa_multi (hWKP : Imported.WedgeKernelPolar) :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), StrictMono t → 0 < t 0 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → PathL),
      IsCorrBM P p W → ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 →
      ∀ g : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞, Measurable g →
        ∫⁻ ω, (fvn_StaySet (t (Fin.last n))).indicator 1 (x, W ω) *
            g (fun i => x + W ω (t i)) ∂P =
          ∫⁻ z, fvx_chainE (fva9_om p) (fvx_Q (fva9_om p) (t 0) (fvn_pol p x)) t 1 z *
            g (fun i => fvn_cart p (z i)) ∂(fvx_pi (fva9_om p) n) := by
  have hω2 := fva9_om_lt hp0 hp1
  intro n
  induction n with
  | zero =>
    intro t _ ht0 Ω _ P _ W hW x hx1 hx2 g hg
    have h := hWKP P p W hp0 hp1 hW x hx1 hx2 (t 0) ht0 (fun v => g (fun _ => v))
      (hg.comp (Measurable.of_eval fun _ => measurable_id))
    have e1 : ∀ ω, g (fun i => x + W ω (t i)) = g (fun _ => x + W ω (t 0)) := fun ω => by
      congr 1; funext i; rw [Fin.fin_one_eq_zero i]
    simp_rw [e1]
    rw [show Fin.last 0 = 0 from rfl, h, fvqa_pi_one]
    refine lintegral_congr_ae ((fva2e_polar_ae _).mono fun q hq => ?_)
    simp only [fvx_chainE, fvx_midE, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Pi.one_apply, Fin.prod_univ_succ, Fin.prod_univ_zero, fvx_Q, fvx_wt]
    rw [ENNReal.ofReal_mul' (le_of_lt hq.1)]
  | succ n ih =>
    intro t ht ht0 Ω _ P _ W hW x hx1 hx2 g hg
    set ω := fva9_om p
    set t₀ := t 0
    set T := t (Fin.last (n + 1))
    set t' : Fin (n + 1) → ℝ := fun k => t k.succ - t₀ with ht'
    have ht'm : StrictMono t' := fun a b hab => by
      simp only [t']; linarith [ht (Fin.succ_lt_succ_iff.2 hab)]
    have h01 : t₀ < t 1 := ht (by simp)
    have ht'0 : 0 < t' 0 := by simp only [t', Fin.succ_zero_eq_one]; linarith
    have ht'l : t' (Fin.last n) = T - t₀ := by simp only [t', T, Fin.succ_last]
    have hT0 : t₀ ≤ T := ht.monotone (Fin.zero_le _)
    set W' : Ω → PathL := fun ω => shiftR t₀ (W ω)
    have hW' : IsCorrBM P p W' := fva9_isCorrBM_shift hW ht0.le
    -- the future functional
    set Gf : (ℝ × ℝ) × PathL → ℝ≥0∞ := fun vw =>
      (fvn_StaySet (T - t₀)).indicator 1 vw *
        g (Fin.cons vw.1 (fun k => vw.1 + vw.2 (t' k)))
    have hGf : Measurable Gf := by
      refine (fvqa_measurable_stayInd _).mul (hg.comp (fvqa_measurable_cons measurable_fst ?_))
      exact measurable_pi_iff.2 fun k => measurable_fst.add
        ((ContinuousMap.measurable_eval _).comp measurable_snd)
    set ψ : ℝ × ℝ → ℝ≥0∞ := fun v => ∫⁻ ω', Gf (v, W' ω') ∂P
    have hψ : Measurable ψ :=
      (hGf.comp (measurable_fst.prodMk (hW'.1.comp measurable_snd))).lintegral_prod_right'
    -- step 1: Markov at `t₀`
    have hstep1 : ∫⁻ ω, (fvn_StaySet T).indicator 1 (x, W ω) * g (fun i => x + W ω (t i)) ∂P =
        ∫⁻ ω, (fvn_StaySet t₀).indicator 1 (x, W ω) * ψ (x + W ω t₀) ∂P := by
      set K : PathL × PathL → ℝ≥0∞ := fun sw =>
        (fvn_StaySet t₀).indicator 1 (x, sw.1) * Gf (x + sw.1 t₀, sw.2)
      have hK : Measurable K := by
        refine ((fvqa_measurable_stayInd _).comp (measurable_const.prodMk measurable_fst)).mul
          (hGf.comp ((measurable_const.add ((ContinuousMap.measurable_eval _).comp
            measurable_fst)).prodMk measurable_snd))
      have hL : ∀ ω, (fvn_StaySet T).indicator 1 (x, W ω) * g (fun i => x + W ω (t i)) =
          K (stopR t₀ (W ω), shiftR t₀ (W ω)) := by
        intro ω
        have hind : (fvn_StaySet t₀).indicator (1 : (ℝ × ℝ) × PathL → ℝ≥0∞) (x, stopR t₀ (W ω)) =
            (fvn_StaySet t₀).indicator 1 (x, W ω) := by
          by_cases h : (x, W ω) ∈ fvn_StaySet t₀
          · rw [indicator_of_mem h, indicator_of_mem ((fvqa_stay_stop _ _ _).2 h)]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem (mt (fvqa_stay_stop _ _ _).1 h)]
        have hcons : (fun i => x + W ω (t i)) =
            Fin.cons (x + W ω t₀) (fun k => x + W ω t₀ + shiftR t₀ (W ω) (t' k)) := by
          funext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [t₀]
          · have hk : 0 ≤ t' k := (ht'0.trans_le (ht'm.monotone (Fin.zero_le _))).le
            simp only [Fin.cons_succ, shiftR_apply, max_eq_left hk, t']
            rw [show t₀ + (t k.succ - t₀) = t k.succ by ring]
            abel
        simp only [K, Gf, hind, stopR_apply, min_self, fvqa_ind_split x (W ω) ht0.le hT0, hcons]
        ring
      have hR : ∀ ω, (fvn_StaySet t₀).indicator 1 (x, W ω) * ψ (x + W ω t₀) =
          ∫⁻ ω', K (stopR t₀ (W ω), shiftR t₀ (W ω')) ∂P := by
        intro ω
        have hind : (fvn_StaySet t₀).indicator (1 : (ℝ × ℝ) × PathL → ℝ≥0∞) (x, stopR t₀ (W ω)) =
            (fvn_StaySet t₀).indicator 1 (x, W ω) := by
          by_cases h : (x, W ω) ∈ fvn_StaySet t₀
          · rw [indicator_of_mem h, indicator_of_mem ((fvqa_stay_stop _ _ _).2 h)]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem (mt (fvqa_stay_stop _ _ _).1 h)]
        simp only [K, hind, stopR_apply, min_self, ψ, W']
        exact (lintegral_const_mul _ (hGf.comp (measurable_const.prodMk
          ((fvqa_measurable_shift t₀).comp hW.1)))).symm
      simp_rw [hL, hR]
      exact fvqa_markov_lint hW ht0.le K hK
    -- step 2: the one-time killed density at `t₀`
    rw [hstep1, hWKP P p W hp0 hp1 hW x hx1 hx2 t₀ ht0 ψ hψ]
    -- step 3: induction hypothesis
    have hstep3 : ∀ᵐ q ∂(fva2e_polar ω), ψ (fvn_cart p q) =
        ∫⁻ z', fvx_chainE ω (fvx_Q ω (t 1 - t₀) q) (Fin.tail t) 1 z' *
          g (Fin.cons (fvn_cart p q) (fun k => fvn_cart p (z' k))) ∂(fvx_pi ω n) := by
      filter_upwards [fva2e_polar_ae ω] with q hq
      have hc := fvn_cart_mem hp0 hp1 hq.1 hq.2
      have h := ih t' ht'm ht'0 P W' hW' (fvn_cart p q) hc.1 hc.2
        (fun v => g (Fin.cons (fvn_cart p q) v))
        (hg.comp (fvqa_measurable_cons measurable_const measurable_id))
      rw [ht'l] at h
      simp only [ψ, Gf]
      rw [h, fvn_pol_cart hp0 hp1 hq.1 ⟨hq.2.1.le, (hq.2.2.trans hω2).le⟩]
      refine lintegral_congr fun z' => ?_
      have e1 : t' 0 = t 1 - t₀ := by simp [t']
      have e2 : fvx_midE ω t' z' = fvx_midE ω (Fin.tail t) z' := by
        unfold fvx_midE
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        simp only [t', Fin.tail]
        rw [Fin.succ_castSucc]
        ring
      simp only [fvx_chainE, e1, e2]
    rw [lintegral_congr_ae (hstep3.mono fun q hq => by rw [hq])]
    -- step 4: reassemble the chain
    have hmc : Measurable (fun z : Fin (n + 2) → ℝ × ℝ =>
        fvx_chainE ω (fvx_Q ω t₀ (fvn_pol p x)) t 1 z * g (fun i => fvn_cart p (z i))) :=
      (fvx_chainE_measurable ω (fvx_Q_measurable ω measurable_const measurable_const
        measurable_id) t measurable_const).mul
        (hg.comp (Measurable.of_eval fun i => (fvn_measurable_cart p).comp
          (measurable_pi_apply i)))
    rw [fvqa_pi_cons ω n _ hmc]
    refine lintegral_congr_ae ((fva2e_polar_ae ω).mono fun q hq => ?_)
    have hm2 : Measurable (fun z' : Fin (n + 1) → ℝ × ℝ =>
        fvx_chainE ω (fvx_Q ω (t 1 - t₀) q) (Fin.tail t) 1 z' *
          g (Fin.cons (fvn_cart p q) (fun k => fvn_cart p (z' k)))) :=
      (fvx_chainE_measurable ω (fvx_Q_measurable ω measurable_const measurable_const
        measurable_id) _ measurable_const).mul
        (hg.comp (fvqa_measurable_cons measurable_const
          (Measurable.of_eval fun i => (fvn_measurable_cart p).comp (measurable_pi_apply i))))
    dsimp only
    rw [← lintegral_const_mul _ hm2]
    refine lintegral_congr fun z' => ?_
    have hcart : (fun i => fvn_cart p ((Fin.cons q z' : Fin (n + 2) → ℝ × ℝ) i)) =
        Fin.cons (fvn_cart p q) (fun k => fvn_cart p (z' k)) := by
      funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp
    rw [fvx_chainE_cons, hcart]
    simp only [fvx_chainE, fvx_Q, fvx_wt, Pi.one_apply, mul_one, Fin.tail, Fin.succ_zero_eq_one]
    rw [ENNReal.ofReal_mul' (le_of_lt hq.1)]
    ring

end FV
