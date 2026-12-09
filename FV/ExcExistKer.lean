import FV.NearFull
import FV.BrownianExcQuad

/-!
# Finite-dimensional distributions of the `𝔥`-process `Y` (iterated kernel form)

* `fvy_R`: generic iterated kernel integral (backward recursion over the times).
* `fvy_pi_unfold`: the same quantity as an integral over the product measure `fvx_pi`.
* `fvy_fdd_Y`: the multi-time law of `Y` in terms of `fvy_R` with the kernel `q↑`
  and the entrance density `k`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- Generic iterated kernel integral:
`R₀ = f₀ L`, `R_{j+1}(q) = f₀(q) ∫ K_{u₁-u₀}(q, q') R_j(tail)(q') dq'`. -/
def fvy_R (ω : ℝ) (K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞) (L : ℝ × ℝ → ℝ≥0∞) :
    (j : ℕ) → (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ × ℝ → ℝ≥0∞) → ℝ × ℝ → ℝ≥0∞
  | 0, _, f, q => f 0 q * L q
  | j + 1, u, f, q => f 0 q * ∫⁻ q', K (Fin.tail u 0 - u 0) q q' *
      fvy_R ω K L j (Fin.tail u) (Fin.tail f) q' ∂(fva2e_polar ω)

lemma fvy_R_zero (ω : ℝ) (K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞) (L : ℝ × ℝ → ℝ≥0∞)
    (u : Fin 1 → ℝ) (f : Fin 1 → ℝ × ℝ → ℝ≥0∞) (q : ℝ × ℝ) :
    fvy_R ω K L 0 u f q = f 0 q * L q := rfl

lemma fvy_R_succ (ω : ℝ) (K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞) (L : ℝ × ℝ → ℝ≥0∞) (j : ℕ)
    (u : Fin (j + 2) → ℝ) (f : Fin (j + 2) → ℝ × ℝ → ℝ≥0∞) (q : ℝ × ℝ) :
    fvy_R ω K L (j + 1) u f q = f 0 q * ∫⁻ q', K (Fin.tail u 0 - u 0) q q' *
      fvy_R ω K L j (Fin.tail u) (Fin.tail f) q' ∂(fva2e_polar ω) := rfl

lemma fvy_R_measurable (ω : ℝ) {K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞}
    (hK : ∀ t, Measurable (Function.uncurry (K t))) {L : ℝ × ℝ → ℝ≥0∞} (hL : Measurable L) :
    ∀ (j : ℕ) (u : Fin (j + 1) → ℝ) (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      Measurable (fvy_R ω K L j u f)
  | 0, u, f, hf => (hf 0).mul hL
  | j + 1, u, f, hf => by
    have ih := fvy_R_measurable ω hK hL j (Fin.tail u) (Fin.tail f) (fun i => hf _)
    exact (hf 0).mul (Measurable.lintegral_prod_right' (ν := fva2e_polar ω)
      ((hK _).mul (ih.comp measurable_snd)))

/-- The product integrand `∏ K(z_i, z_{i+1}) ∏ f_i(z_i) L(z_j)`. -/
def fvy_G (K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞) (L : ℝ × ℝ → ℝ≥0∞) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞) (z : Fin (j + 1) → ℝ × ℝ) : ℝ≥0∞ :=
  (∏ i : Fin j, K (τ i.succ - τ i.castSucc) (z i.castSucc) (z i.succ)) * (∏ i, f i (z i)) *
    L (z (Fin.last j))

lemma fvy_G_cons (K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞) (L : ℝ × ℝ → ℝ≥0∞) {j : ℕ}
    (τ : Fin (j + 2) → ℝ) (f : Fin (j + 2) → ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ)
    (z' : Fin (j + 1) → ℝ × ℝ) :
    fvy_G K L τ f (Fin.cons p z') =
      f 0 p * K (Fin.tail τ 0 - τ 0) p (z' 0) * fvy_G K L (Fin.tail τ) (Fin.tail f) z' := by
  unfold fvy_G
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => f i _)]
  have hl : (Fin.cons p z' : Fin (j + 2) → ℝ × ℝ) (Fin.last (j + 1)) = z' (Fin.last j) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, hl, Fin.tail, ← Fin.succ_castSucc]
  ring

lemma fvy_G_measurable {K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞}
    (hK : ∀ t, Measurable (Function.uncurry (K t))) {L : ℝ × ℝ → ℝ≥0∞} (hL : Measurable L)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) {f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (fvy_G K L τ f) := by
  unfold fvy_G
  refine ((Finset.measurable_prod _ fun i _ => ?_).mul
    (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply _))).mul
    (hL.comp (measurable_pi_apply _))
  show Measurable (fun z : Fin (j + 1) → ℝ × ℝ =>
    Function.uncurry (K (τ i.succ - τ i.castSucc)) (z i.castSucc, z i.succ))
  exact (hK _).comp ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ))

/-- **Unfolding the product integral** into the iterated kernel integral. -/
theorem fvy_pi_unfold (ω : ℝ) {K : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ≥0∞}
    (hK : ∀ t, Measurable (Function.uncurry (K t))) {L : ℝ × ℝ → ℝ≥0∞} (hL : Measurable L) :
    ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ) (f : Fin (j + 1) → ℝ × ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∀ H : ℝ × ℝ → ℝ≥0∞, Measurable H →
        ∫⁻ z, H (z 0) * fvy_G K L τ f z ∂(fvx_pi ω j) =
          ∫⁻ x, H x * fvy_R ω K L j τ f x ∂(fva2e_polar ω) := by
  intro j
  induction j with
  | zero =>
    intro τ f hf H hH
    have hmp := measurePreserving_funUnique (fva2e_polar ω) (Fin 1)
    have hF : ∀ z : Fin 1 → ℝ × ℝ, H (z 0) * fvy_G K L τ f z =
        (fun x => H x * fvy_R ω K L 0 τ f x) (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ) z) := by
      intro z
      simp [fvy_G, fvy_R, MeasurableEquiv.funUnique, Fin.last]
    rw [lintegral_congr hF]
    exact hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun x => H x * fvy_R ω K L 0 τ f x)
  | succ j ih =>
    intro τ f hf H hH
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 2) => fva2e_polar ω) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 2) => ℝ × ℝ) 0
    have hF : ∀ z, H (z 0) * fvy_G K L τ f z =
        (fun z => H (z 0) * fvy_G K L τ f z) (e.symm (e z)) := fun z => by
      rw [e.symm_apply_apply]
    rw [lintegral_congr (fun z => hF z),
      hmp.lintegral_comp_emb e.measurableEmbedding
        (fun x => (fun z => H (z 0) * fvy_G K L τ f z) (e.symm x))]
    have hsymm : ∀ x : (ℝ × ℝ) × (Fin (j + 1) → ℝ × ℝ), e.symm x = Fin.cons x.1 x.2 := by
      intro x
      simp [e, MeasurableEquiv.piFinSuccAbove]
    simp only [hsymm, Fin.cons_zero, fvy_G_cons]
    have hG := fvy_G_measurable hK hL (Fin.tail τ) (f := Fin.tail f) (fun i => hf _)
    have hm : Measurable (fun b : (ℝ × ℝ) × (Fin (j + 1) → ℝ × ℝ) =>
        H b.1 * (f 0 b.1 * K (Fin.tail τ 0 - τ 0) b.1 (b.2 0) *
          fvy_G K L (Fin.tail τ) (Fin.tail f) b.2)) :=
      (hH.comp measurable_fst).mul ((((hf 0).comp measurable_fst).mul
        ((hK _).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)))).mul
        (hG.comp measurable_snd))
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun p => ?_
    have hK' : Measurable fun x : ℝ × ℝ => K (Fin.tail τ 0 - τ 0) p x :=
      (hK _).comp (measurable_const.prodMk measurable_id)
    have := ih (Fin.tail τ) (Fin.tail f) (fun i => hf _) _ hK'
    simp only [fvy_R_succ]
    rw [← this]
    simp only [mul_assoc]
    have hm1 : Measurable fun y : Fin (j + 1) → ℝ × ℝ =>
        K (Fin.tail τ 0 - τ 0) p (y 0) * fvy_G K L (Fin.tail τ) (Fin.tail f) y :=
      (hK'.comp (measurable_pi_apply 0)).mul hG
    have hm2 : Measurable fun y : Fin (j + 1) → ℝ × ℝ =>
        f 0 p * (K (Fin.tail τ 0 - τ 0) p (y 0) * fvy_G K L (Fin.tail τ) (Fin.tail f) y) :=
      measurable_const.mul hm1
    rw [lintegral_const_mul _ hm2, lintegral_const_mul _ hm1]

/-! ## The `𝔥`-process side -/

/-- The `q↑` kernel with the area weight (polar coordinates). -/
def fvy_KY (ω t : ℝ) (q q' : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (fvn_qupP ω t q q' * q'.1)

lemma fvy_KY_measurable (ω t : ℝ) : Measurable (Function.uncurry (fvy_KY ω t)) := by
  show Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal
    (fva_qpol ω t z.1.1 z.1.2 z.2.1 z.2.2 * fva_hpol ω z.2.1 z.2.2 / fva_hpol ω z.1.1 z.1.2 * z.2.1)
  refine Measurable.ennreal_ofReal ?_
  exact (((fva2i_qpol_measurable ω measurable_const measurable_fst.fst measurable_fst.snd
    measurable_snd.fst measurable_snd.snd).mul ((fvn_measurable_hpol ω).comp measurable_snd)).div
    ((fvn_measurable_hpol ω).comp measurable_fst)).mul measurable_snd.fst

/-- Indicators of the sets `S i` (original coordinates), read in polar coordinates. -/
def fvy_fY (p : ℝ) {j : ℕ} (S : Fin (j + 1) → Set (ℝ × ℝ)) (i : Fin (j + 1)) (q : ℝ × ℝ) :
    ℝ≥0∞ := (S i).indicator 1 (fvn_cart p q)

lemma fvy_fY_measurable (p : ℝ) {j : ℕ} {S : Fin (j + 1) → Set (ℝ × ℝ)}
    (hS : ∀ i, MeasurableSet (S i)) (i : Fin (j + 1)) : Measurable (fvy_fY p S i) :=
  (measurable_one.indicator (hS i)).comp (fvn_measurable_cart p)

lemma fvy_fY_tail (p : ℝ) {j : ℕ} (S : Fin (j + 2) → Set (ℝ × ℝ)) :
    Fin.tail (fvy_fY p S) = fvy_fY p (Fin.tail S) := rfl

lemma fvy_germ_set {Ω : Type*} {Y : Ω → PathL} {t : ℝ} (ht : 0 < t) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) : MeasurableSet[fvn_germSigma Y t] {ω | Y ω t ∈ S} := by
  refine ⟨{w : PathL | w t ∈ S}, (continuous_eval_const t).measurable hS, ?_⟩
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, fvn_stop_apply, min_self, max_eq_right ht.le]

lemma fvy_lint_ind {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {E : Set Ω}
    (hE : MeasurableSet E) (G : Ω → ℝ≥0∞) :
    ∫⁻ ω, E.indicator 1 ω * G ω ∂μ = ∫⁻ ω in E, G ω ∂μ := by
  rw [← lintegral_indicator hE]
  congr 1; funext ω; by_cases h : ω ∈ E <;> simp [h]

section markov

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → PathL}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → PathL}

include hp0 hp1 in
lemma fvy_pol_cart_ae (Φ : ℝ × ℝ → ℝ≥0∞) :
    ∀ᵐ q ∂(fva2e_polar (fva9_om p)), Φ (fvn_pol p (fvn_cart p q)) = Φ q := by
  filter_upwards [fva2e_polar_ae (fva9_om p)] with q hq
  rw [fvn_pol_cart hp0 hp1 hq.1 ⟨hq.2.1.le, (hq.2.2.trans (fva9_om_lt hp0 hp1)).le⟩]

/-- The "future" function `Φ(x) = ∫ q↑_{u₁-u₀}(x, q) R(tail)(q) dq`. -/
def fvy_Phi (p : ℝ) {j : ℕ} (u : Fin (j + 2) → ℝ) (S : Fin (j + 2) → Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    ℝ≥0∞ :=
  ∫⁻ q', fvy_KY (fva9_om p) (Fin.tail u 0 - u 0) x q' *
    fvy_R (fva9_om p) (fvy_KY (fva9_om p)) 1 j (Fin.tail u) (fvy_fY p (Fin.tail S)) q'
      ∂(fva2e_polar (fva9_om p))

lemma fvy_Phi_measurable (p : ℝ) {j : ℕ} (u : Fin (j + 2) → ℝ) {S : Fin (j + 2) → Set (ℝ × ℝ)}
    (hS : ∀ i, MeasurableSet (S i)) : Measurable (fvy_Phi p u S) :=
  Measurable.lintegral_prod_right' ((fvy_KY_measurable _ _).mul
    ((fvy_R_measurable _ (fvy_KY_measurable _) measurable_const _ _ _
      (fvy_fY_measurable p (fun i => hS _))).comp measurable_snd))

lemma fvy_R_succ_Y (p : ℝ) {j : ℕ} (u : Fin (j + 2) → ℝ) (S : Fin (j + 2) → Set (ℝ × ℝ))
    (q : ℝ × ℝ) :
    fvy_R (fva9_om p) (fvy_KY (fva9_om p)) 1 (j + 1) u (fvy_fY p S) q =
      (S 0).indicator 1 (fvn_cart p q) * fvy_Phi p u S q := rfl

include hp0 hp1 in
/-- **Markov induction**: conditional multi-time law of `Y` given the germ σ-field at `ε`. -/
theorem fvy_markov (hY : fvn_IsHProc p P' Z P Y) :
    ∀ (j : ℕ) (u : Fin (j + 1) → ℝ), StrictMono u → ∀ ε, 0 < ε → ε < u 0 →
      ∀ B, MeasurableSet[fvn_germSigma Y ε] B →
      ∀ S : Fin (j + 1) → Set (ℝ × ℝ), (∀ i, MeasurableSet (S i)) →
        ∫⁻ ω in B, ∏ i, (S i).indicator 1 (Y ω (u i)) ∂P =
          ∫⁻ ω in B, ∫⁻ q, fvy_KY (fva9_om p) (u 0 - ε) (fvn_pol p (Y ω ε)) q *
            fvy_R (fva9_om p) (fvy_KY (fva9_om p)) 1 j u (fvy_fY p S) q
              ∂(fva2e_polar (fva9_om p)) ∂P := by
  intro j
  induction j with
  | zero =>
    intro u hu ε hε hεu B hB S hS
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, fvy_R_zero, fvy_fY, Pi.one_apply, mul_one, fvy_KY]
    exact hY.trans ε (u 0) hε hεu B hB _ (measurable_one.indicator (hS 0))
  | succ j ih =>
    intro u hu ε hε hεu B hB S hS
    have hu01 : u 0 < Fin.tail u 0 := hu (Fin.succ_pos 0)
    have hu0 : 0 < u 0 := lt_trans hε hεu
    have hE := fvy_germ_set (Y := Y) hu0 (hS 0)
    have hEm : MeasurableSet {ω | Y ω (u 0) ∈ S 0} := fvn_germSigma_le hY.meas _ _ hE
    have e1 : ∀ ω, (S 0).indicator 1 (Y ω (u 0)) =
        {ω | Y ω (u 0) ∈ S 0}.indicator (1 : Ω → ℝ≥0∞) ω := by
      intro ω; by_cases h : Y ω (u 0) ∈ S 0 <;> simp [h]
    simp only [Fin.prod_univ_succ (n := j + 1)]
    simp_rw [e1]
    rw [fvy_lint_ind _ hEm, Measure.restrict_restrict hEm]
    have hB' : MeasurableSet[fvn_germSigma Y (u 0)] ({ω | Y ω (u 0) ∈ S 0} ∩ B) :=
      hE.inter (fvn_germSigma_mono Y hεu.le B hB)
    have h1 := ih (Fin.tail u) (hu.comp (Fin.strictMono_succ)) (u 0) hu0 hu01 _ hB' (Fin.tail S)
      (fun i => hS _)
    have h1' : ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0} ∩ B,
        ∏ i : Fin (j + 1), (S i.succ).indicator 1 (Y ω (u i.succ)) ∂P =
        ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0} ∩ B, fvy_Phi p u S (fvn_pol p (Y ω (u 0))) ∂P := h1
    rw [h1', ← Measure.restrict_restrict hEm, ← fvy_lint_ind _ hEm]
    simp_rw [← e1]
    have hf : Measurable fun y => (S 0).indicator 1 y * fvy_Phi p u S (fvn_pol p y) :=
      (measurable_one.indicator (hS 0)).mul ((fvy_Phi_measurable p u hS).comp (fvn_measurable_pol p))
    rw [hY.trans ε (u 0) hε hεu B hB _ hf]
    refine lintegral_congr fun ω => lintegral_congr_ae ?_
    filter_upwards [fvy_pol_cart_ae hp0 hp1 (fvy_Phi p u S)] with q hq
    rw [fvy_R_succ_Y, ← hq]
    rfl

include hp0 hp1 in
/-- **Multi-time law of `Y`** (indicator form, iterated kernel integral). -/
theorem fvy_fdd_Y (hY : fvn_IsHProc p P' Z P Y) (j : ℕ) (u : Fin (j + 1) → ℝ) (hu : StrictMono u)
    (hu0 : 0 < u 0) (S : Fin (j + 1) → Set (ℝ × ℝ)) (hS : ∀ i, MeasurableSet (S i)) :
    ∫⁻ ω, ∏ i, (S i).indicator 1 (Y ω (u i)) ∂P =
      ∫⁻ q, ENNReal.ofReal (fvn_k (fva9_om p) (u 0) q * q.1) *
        fvy_R (fva9_om p) (fvy_KY (fva9_om p)) 1 j u (fvy_fY p S) q
          ∂(fva2e_polar (fva9_om p)) := by
  cases j with
  | zero =>
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, fvy_R_zero, fvy_fY, Pi.one_apply, mul_one]
    exact hY.entr (u 0) hu0 _ (measurable_one.indicator (hS 0))
  | succ j =>
    have hu01 : u 0 < Fin.tail u 0 := hu (Fin.succ_pos 0)
    have hE := fvy_germ_set (Y := Y) hu0 (hS 0)
    have hEm : MeasurableSet {ω | Y ω (u 0) ∈ S 0} := fvn_germSigma_le hY.meas _ _ hE
    have e1 : ∀ ω, (S 0).indicator 1 (Y ω (u 0)) =
        {ω | Y ω (u 0) ∈ S 0}.indicator (1 : Ω → ℝ≥0∞) ω := by
      intro ω; by_cases h : Y ω (u 0) ∈ S 0 <;> simp [h]
    simp only [Fin.prod_univ_succ (n := j + 1)]
    simp_rw [e1]
    rw [fvy_lint_ind _ hEm]
    have h1 := fvy_markov hp0 hp1 hY j (Fin.tail u) (hu.comp (Fin.strictMono_succ)) (u 0) hu0 hu01
      _ hE (Fin.tail S) (fun i => hS _)
    have h1' : ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0},
        ∏ i : Fin (j + 1), (S i.succ).indicator 1 (Y ω (u i.succ)) ∂P =
        ∫⁻ ω in {ω | Y ω (u 0) ∈ S 0}, fvy_Phi p u S (fvn_pol p (Y ω (u 0))) ∂P := h1
    rw [h1', ← fvy_lint_ind _ hEm]
    simp_rw [← e1]
    have hf : Measurable fun y => (S 0).indicator 1 y * fvy_Phi p u S (fvn_pol p y) :=
      (measurable_one.indicator (hS 0)).mul ((fvy_Phi_measurable p u hS).comp (fvn_measurable_pol p))
    rw [hY.entr (u 0) hu0 _ hf]
    refine lintegral_congr_ae ?_
    filter_upwards [fvy_pol_cart_ae hp0 hp1 (fvy_Phi p u S)] with q hq
    rw [fvy_R_succ_Y, ← hq]

end markov

end FV
