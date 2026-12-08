import FV.BrownianIdentWeak

/-!
# FV §2, Lemma `lem:bi-corner-bridge` for all `j`: the chain integration lemma

Polar coordinates `(r, θ)` on the wedge, measure `fva2e_polar ω = dr dθ`, area weight `r`
(as in `FV/BrownianEntrance.lean`). Everything here is in `ℝ≥0∞` (Tonelli; no integrability
bookkeeping).

`fvx_chain`: if a time-indexed family of "head" densities `hd s` propagates through the kernel,
`∫ hd s(p) q_{s'-s}(p, w) dp = hd s'(w)` for `w ∈ W`, then integrating the chain
`hd_{τ₀}(z₀) ∏ q_{τ_{i+1}-τ_i}(z_i, z_{i+1}) · tl(z_j)` over `z₀, …, z_{j-1}` (all but the last)
and the last point gives `∫ hd_{τ_j}(p) tl(p) dp`.  This is the paper's "successive applications
of `eq:bi-entrance-semigroup`" (excursion: `hd = g`), resp. of Chapman–Kolmogorov (bridges:
`hd s = q_{s-a}(x, ·)`).
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

/-- `q_t(p, w)` as an `ℝ≥0∞`. -/
def fvx_Q (ω t : ℝ) (p w : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (fva_qpol ω t p.1 p.2 w.1 w.2)

/-- The area weight `r` as an `ℝ≥0∞`. -/
def fvx_wt (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal p.1

/-- `∏_{i<j} q_{τ_{i+1}-τ_i}(z_i, z_{i+1})` in `ℝ≥0∞`. -/
def fvx_midE (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) : ℝ≥0∞ :=
  ∏ i : Fin j, fvx_Q ω (τ i.succ - τ i.castSucc) (z i.castSucc) (z i.succ)

/-- The chain `h(z₀) ∏ q(z_i, z_{i+1}) tl(z_j) ∏ r_i`. -/
def fvx_chainE (ω : ℝ) (h : ℝ × ℝ → ℝ≥0∞) {j : ℕ} (τ : Fin (j + 1) → ℝ) (tl : ℝ × ℝ → ℝ≥0∞)
    (z : Fin (j + 1) → ℝ × ℝ) : ℝ≥0∞ :=
  h (z 0) * fvx_midE ω τ z * tl (z (Fin.last j)) * ∏ i, fvx_wt (z i)

/-- The `j+1`-fold polar product measure. -/
abbrev fvx_pi (ω : ℝ) (j : ℕ) : Measure (Fin (j + 1) → ℝ × ℝ) :=
  Measure.pi fun _ : Fin (j + 1) => fva2e_polar ω

instance (ω : ℝ) : SigmaFinite (fva2e_polar ω) := by unfold fva2e_polar; infer_instance

lemma fvx_Q_measurable (ω : ℝ) {α : Type*} [MeasurableSpace α] {t : α → ℝ} {p w : α → ℝ × ℝ}
    (ht : Measurable t) (hp : Measurable p) (hw : Measurable w) :
    Measurable (fun a => fvx_Q ω (t a) (p a) (w a)) := by
  unfold fvx_Q
  exact (fva2i_qpol_measurable ω ht hp.fst hp.snd hw.fst hw.snd).ennreal_ofReal

lemma fvx_wt_measurable : Measurable fvx_wt := measurable_fst.ennreal_ofReal

lemma fvx_midE_measurable (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) :
    Measurable (fvx_midE ω τ) := by
  unfold fvx_midE
  exact Finset.measurable_prod _ fun i _ =>
    fvx_Q_measurable ω measurable_const (measurable_pi_apply _) (measurable_pi_apply _)

lemma fvx_chainE_measurable (ω : ℝ) {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) {j : ℕ}
    (τ : Fin (j + 1) → ℝ) {tl : ℝ × ℝ → ℝ≥0∞} (htl : Measurable tl) :
    Measurable (fvx_chainE ω h τ tl) := by
  unfold fvx_chainE
  exact (((hh.comp (measurable_pi_apply _)).mul (fvx_midE_measurable ω τ)).mul
    (htl.comp (measurable_pi_apply _))).mul
    (Finset.measurable_prod _ fun i _ => fvx_wt_measurable.comp (measurable_pi_apply _))

/-- A.e. point of the polar product has all coordinates in `W`. -/
lemma fvx_pi_ae (ω : ℝ) (j : ℕ) : ∀ᵐ z ∂(fvx_pi ω j), ∀ i, z i ∈ fva2i_W ω := by
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (i := i)).eventually (fva2e_polar_ae ω)

/-- The chain at `Fin.cons p z'` splits off the first factor. -/
lemma fvx_chainE_cons (ω : ℝ) (h : ℝ × ℝ → ℝ≥0∞) {j : ℕ} (τ : Fin (j + 2) → ℝ)
    (tl : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) (z' : Fin (j + 1) → ℝ × ℝ) :
    fvx_chainE ω h τ tl (Fin.cons p z') =
      (h p * fvx_Q ω (τ 1 - τ 0) p (z' 0) * fvx_wt p) *
        (fvx_midE ω (Fin.tail τ) z' * tl (z' (Fin.last j)) * ∏ i, fvx_wt (z' i)) := by
  unfold fvx_chainE fvx_midE
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => fvx_wt _)]
  have hl : (Fin.cons p z' : Fin (j + 2) → ℝ × ℝ) (Fin.last (j + 1)) = z' (Fin.last j) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have h1 : (Fin.cons p z' : Fin (j + 2) → ℝ × ℝ) 1 = z' 0 := Fin.cons_succ (α := fun _ => ℝ × ℝ) p z' 0
  simp only [h1, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, hl,
    Fin.tail, ← Fin.succ_castSucc]
  ring

/-- **Chain integration lemma** (successive applications of the propagation identity). -/
theorem fvx_chain (ω : ℝ) (a : ℝ) (hd : ℝ → ℝ × ℝ → ℝ≥0∞) (hdm : ∀ s, Measurable (hd s))
    (hprop : ∀ s s', a < s → s < s' → ∀ w ∈ fva2i_W ω,
      ∫⁻ p, hd s p * fvx_Q ω (s' - s) p w * fvx_wt p ∂(fva2e_polar ω) = hd s' w)
    (tl : ℝ × ℝ → ℝ≥0∞) (htl : Measurable tl) :
    ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ → a < τ 0 →
      ∫⁻ z, fvx_chainE ω (hd (τ 0)) τ tl z ∂(fvx_pi ω j) =
        ∫⁻ p, hd (τ (Fin.last j)) p * tl p * fvx_wt p ∂(fva2e_polar ω) := by
  intro j
  induction j with
  | zero =>
    intro τ _ _
    have hmp := measurePreserving_funUnique (fva2e_polar ω) (Fin 1)
    have hF : ∀ z : Fin 1 → ℝ × ℝ, fvx_chainE ω (hd (τ 0)) τ tl z =
        (fun p => hd (τ (Fin.last 0)) p * tl p * fvx_wt p) (MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ) z) := by
      intro z
      simp [fvx_chainE, fvx_midE, MeasurableEquiv.funUnique, Fin.last]
    rw [lintegral_congr hF]
    exact hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun p => hd (τ (Fin.last 0)) p * tl p * fvx_wt p)
  | succ j ih =>
    intro τ hτ ha
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 2) => fva2e_polar ω) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 2) => ℝ × ℝ) 0
    have hF : ∀ z, fvx_chainE ω (hd (τ 0)) τ tl z =
        fvx_chainE ω (hd (τ 0)) τ tl (e.symm (e z)) := fun z => by rw [e.symm_apply_apply]
    rw [lintegral_congr (fun z => hF z),
      hmp.lintegral_comp_emb e.measurableEmbedding (fun x => fvx_chainE ω (hd (τ 0)) τ tl (e.symm x))]
    have hsymm : ∀ x : (ℝ × ℝ) × (Fin (j + 1) → ℝ × ℝ), e.symm x = Fin.cons x.1 x.2 := by
      intro x
      simp [e, MeasurableEquiv.piFinSuccAbove]
    simp_rw [hsymm, fvx_chainE_cons]
    have hA : Measurable (fun x : (ℝ × ℝ) × (Fin (j + 1) → ℝ × ℝ) =>
        hd (τ 0) x.1 * fvx_Q ω (τ 1 - τ 0) x.1 (x.2 0) * fvx_wt x.1) :=
      ((hdm _).comp measurable_fst).mul (fvx_Q_measurable ω measurable_const measurable_fst
        ((measurable_pi_apply 0).comp measurable_snd)) |>.mul (fvx_wt_measurable.comp measurable_fst)
    have hB : Measurable (fun z' : Fin (j + 1) → ℝ × ℝ =>
        fvx_midE ω (Fin.tail τ) z' * tl (z' (Fin.last j)) * ∏ i, fvx_wt (z' i)) :=
      ((fvx_midE_measurable ω _).mul (htl.comp (measurable_pi_apply _))).mul
        (Finset.measurable_prod _ fun i _ => fvx_wt_measurable.comp (measurable_pi_apply _))
    have hm : AEMeasurable (fun b : (ℝ × ℝ) × (Fin (j + 1) → ℝ × ℝ) =>
        hd (τ 0) b.1 * fvx_Q ω (τ 1 - τ 0) b.1 (b.2 0) * fvx_wt b.1 *
        (fvx_midE ω (Fin.tail τ) b.2 * tl (b.2 (Fin.last j)) * ∏ i, fvx_wt (b.2 i)))
        ((fva2e_polar ω).prod (Measure.pi fun _ => fva2e_polar ω)) :=
      (hA.mul (hB.comp measurable_snd)).aemeasurable
    rw [lintegral_prod_symm _ hm]
    have h01 : τ 0 < τ 1 := hτ (by simp)
    have hinner : ∀ᵐ z' ∂(fvx_pi ω j), ∫⁻ p, hd (τ 0) p * fvx_Q ω (τ 1 - τ 0) p (z' 0) * fvx_wt p *
        (fvx_midE ω (Fin.tail τ) z' * tl (z' (Fin.last j)) * ∏ i, fvx_wt (z' i)) ∂(fva2e_polar ω) =
        fvx_chainE ω (hd (Fin.tail τ 0)) (Fin.tail τ) tl z' := by
      filter_upwards [fvx_pi_ae ω j] with z' hz'
      have hA' : Measurable (fun p : ℝ × ℝ =>
          hd (τ 0) p * fvx_Q ω (τ 1 - τ 0) p (z' 0) * fvx_wt p) :=
        ((hdm _).mul (fvx_Q_measurable ω measurable_const measurable_id measurable_const)).mul
          fvx_wt_measurable
      rw [lintegral_mul_const _ hA',
        hprop _ _ ha h01 _ (hz' 0)]
      simp only [fvx_chainE, Fin.tail]
      rw [show ((0 : Fin (j + 1)).succ) = 1 from rfl]
      ring
    rw [lintegral_congr_ae hinner, ih (Fin.tail τ) (fun x y hxy => hτ (Fin.succ_lt_succ_iff.2 hxy))
      (ha.trans h01)]
    simp [Fin.tail, Fin.succ_last]

end FV
