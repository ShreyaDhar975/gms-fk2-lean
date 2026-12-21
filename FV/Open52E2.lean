import FV.Open52E1

/-!
# FV §15 (`fvf_Core52`), part E2: path-space facts for the limiting bridge estimate

* `fvqe_psig h`: the coordinate swap `σ_h` on paths; `fvqe_isCorrBM_psig`: it preserves
  correlated Brownian motions (`fva2_isCorrBM_swap`).
* `fvqe_wt_split`: for `r₀ ≤ s₁ ≤ s₂ ≤ t`, the completion weight factorizes as
  `wt_{r₀} = 1{s₀ + D on [r₀, s₁]} · 1{s₀ + D on [s₁, s₂]} · wt_{s₂}`, `s₀ = (2√α, 0)`;
  `wt_{s₂}` depends only on the path on `[s₂, ∞)` (`fvqe_wt_local`).
* `fvqe_meas_wt`: Borel measurability of `wt_{r₀}` for every `r₀` (proof of `fvqb_meas_wt`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- The coordinate swap `σ_h` as a continuous map. -/
def fvqe_sigC (h : Bool) : C(ℝ × ℝ, ℝ × ℝ) :=
  ⟨fvqc_sig h, fvqe_sig_cont.comp (continuous_const.prodMk continuous_id)⟩

/-- `σ_h` on paths. -/
def fvqe_psig (h : Bool) (f : PathL) : PathL := (fvqe_sigC h).comp f

@[simp] lemma fvqe_psig_apply (h : Bool) (f : PathL) (r : ℝ) :
    fvqe_psig h f r = fvqc_sig h (f r) := rfl

lemma fvqe_psig_psig (h : Bool) (f : PathL) : fvqe_psig h (fvqe_psig h f) = f := by
  ext r <;> simp [fvqc_sig_sig]

lemma fvqe_meas_psig (h : Bool) : Measurable (fvqe_psig h) :=
  (ContinuousMap.continuous_postcomp _).measurable

lemma fvqe_psig_X (h : Bool) (z : ℝ × ℝ) (r₀ : ℝ) (w : PathL) :
    fvqe_psig h (fvq_X z r₀ w) = fvq_X (fvqc_sig h z) r₀ (fvqe_psig h w) := by
  ext r <;> simp [fvqa_X_apply, fvqc_sig_add]

lemma fvqe_isCorrBM_psig {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}
    {Z : Ω → PathL} (hZ : IsCorrBM P p Z) (h : Bool) :
    IsCorrBM P p (fun ω => fvqe_psig h (Z ω)) := by
  cases h
  · have e : (fun ω => fvqe_psig false (Z ω)) = fun ω => fva2_swap (Z ω) := by
      funext ω; ext r <;> rfl
    rw [e]; exact fva2_isCorrBM_swap hZ
  · have e : (fun ω => fvqe_psig true (Z ω)) = Z := by
      funext ω; ext r <;> rfl
    rw [e]; exact hZ

lemma fvqe_stayS_psig (h : Bool) (s₀ : ℝ × ℝ) (s₁ s₂ : ℝ) (f : PathL) :
    fvqe_psig h f ∈ fvq_stayS (fvqc_sig h s₀) s₁ s₂ ↔ f ∈ fvq_stayS s₀ s₁ s₂ := by
  cases h
  · simp only [fvq_stayS, mem_ofPred_eq, fvqe_psig_apply, fvqc_sig, Bool.false_eq_true,
      if_false, Prod.fst_swap, Prod.snd_swap]
    exact forall₂_congr fun _ _ => and_comm
  · simp only [fvq_stayS, mem_ofPred_eq, fvqe_psig_apply, fvqc_sig, if_true]

lemma fvqe_meas_stayS (s₀ : ℝ × ℝ) (s₁ s₂ : ℝ) : MeasurableSet (fvq_stayS s₀ s₁ s₂) := by
  have e : fvq_stayS s₀ s₁ s₂ = {f : PathL | MapsTo f (Icc s₁ s₂) {q | s₀.1 < q.1 ∧ s₀.2 < q.2}} := by
    ext f; simp [fvq_stayS, MapsTo]
  rw [e]
  exact fvqb_meas_mapsTo _ isCompact_Icc ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd))

/-! ## The hitting time and the weight -/

lemma fvqe_T_ge {α t : ℝ} {f : PathL} (hex : ∃ r, t ≤ r ∧ r < 1 ∧ (f r).1 ≤ Real.sqrt α) :
    t ≤ fvq_T α t f := by
  obtain ⟨r, h1, -, h3⟩ := hex
  exact le_csInf ⟨r, h1, h3⟩ fun r hr => hr.1

lemma fvqe_T_congr {α t : ℝ} {f f' : PathL} (h : ∀ r, t ≤ r → f r = f' r) :
    fvq_T α t f = fvq_T α t f' := by
  unfold fvq_T
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h r h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (h r h1).symm ▸ h2⟩⟩

lemma fvqe_Gb_split {t R b α r₀ s₁ s₂ : ℝ} (h01 : r₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h2t : s₂ ≤ t)
    (f : PathL) :
    fvq_Gb t R b α r₀ f ↔ f ∈ fvq_stayS (2 * Real.sqrt α, 0) r₀ s₁ ∧
      f ∈ fvq_stayS (2 * Real.sqrt α, 0) s₁ s₂ ∧ fvq_Gb t R b α s₂ f := by
  constructor
  · rintro ⟨hex, hV, hU, hbox, hVT⟩
    have hT := fvqe_T_ge hex
    refine ⟨fun r hr => ⟨hU r ⟨hr.1, by linarith [hr.2]⟩, hV r ⟨hr.1, by linarith [hr.2]⟩⟩,
      fun r hr => ⟨hU r ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        hV r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩,
      hex, fun r hr => hV r ⟨by linarith [hr.1], hr.2⟩,
      fun r hr => hU r ⟨by linarith [hr.1], hr.2⟩, hbox, hVT⟩
  · rintro ⟨hs1, hs2, hex, hV, hU, hbox, hVT⟩
    refine ⟨hex, fun r hr => ?_, fun r hr => ?_, hbox, hVT⟩
    · rcases le_or_gt r s₁ with h | h
      · exact (hs1 r ⟨hr.1, h⟩).2
      rcases le_or_gt r s₂ with h' | h'
      · exact (hs2 r ⟨h.le, h'⟩).2
      exact hV r ⟨h'.le, hr.2⟩
    · rcases le_or_gt r s₁ with h | h
      · exact (hs1 r ⟨hr.1, h⟩).1
      rcases le_or_gt r s₂ with h' | h'
      · exact (hs2 r ⟨h.le, h'⟩).1
      exact hU r ⟨h'.le, hr.2⟩

open scoped Classical in
/-- **Factorization of the completion weight.** -/
lemma fvqe_wt_split (G : ℝ → ℝ × ℝ → ℝ) {t R b α r₀ s₁ s₂ : ℝ} (y : ℝ) (h01 : r₀ ≤ s₁)
    (h12 : s₁ ≤ s₂) (h2t : s₂ ≤ t) (f : PathL) :
    fvq_wt G t R b α r₀ y f =
      (fvq_stayS (2 * Real.sqrt α, 0) r₀ s₁).indicator 1 f *
        (fvq_stayS (2 * Real.sqrt α, 0) s₁ s₂).indicator 1 f * fvq_wt G t R b α s₂ y f := by
  have hs := fvqe_Gb_split (R := R) (b := b) (α := α) h01 h12 h2t f
  unfold fvq_wt
  by_cases h1 : f ∈ fvq_stayS (2 * Real.sqrt α, 0) r₀ s₁
  · by_cases h2 : f ∈ fvq_stayS (2 * Real.sqrt α, 0) s₁ s₂
    · simp only [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, one_mul]
      by_cases h3 : fvq_Gb t R b α s₂ f
      · rw [if_pos (hs.2 ⟨h1, h2, h3⟩), if_pos h3]
      · rw [if_neg (fun h => h3 (hs.1 h).2.2), if_neg h3]
    · rw [if_neg (fun h => h2 (hs.1 h).2.1), indicator_of_notMem h2]; ring
  · rw [if_neg (fun h => h1 (hs.1 h).1), indicator_of_notMem h1]; ring

lemma fvqe_Gb_congr {t R b α s₂ : ℝ} (h2t : s₂ ≤ t) {f f' : PathL}
    (h : ∀ r, s₂ ≤ r → f r = f' r) (hG : fvq_Gb t R b α s₂ f) : fvq_Gb t R b α s₂ f' := by
  have hT : fvq_T α t f = fvq_T α t f' := fvqe_T_congr fun r hr => h r (h2t.trans hr)
  obtain ⟨hex, hV, hU, hbox, hVT⟩ := hG
  have hTt := fvqe_T_ge hex
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩
  · obtain ⟨r, h1, h2, h3⟩ := hex
    exact ⟨r, h1, h2, h r (h2t.trans h1) ▸ h3⟩
  · rw [← hT] at hr; rw [← h r hr.1]; exact hV r hr
  · rw [← h r hr.1]; exact hU r hr
  · rw [← h t h2t]; exact hbox
  · rw [← hT, ← h _ (h2t.trans hTt)]; exact hVT

open scoped Classical in
/-- `wt_{s₂}` depends only on the path on `[s₂, ∞)`. -/
lemma fvqe_wt_local (G : ℝ → ℝ × ℝ → ℝ) {t R b α s₂ : ℝ} (y : ℝ) (h2t : s₂ ≤ t) {f f' : PathL}
    (h : ∀ r, s₂ ≤ r → f r = f' r) : fvq_wt G t R b α s₂ y f = fvq_wt G t R b α s₂ y f' := by
  unfold fvq_wt
  by_cases hG : fvq_Gb t R b α s₂ f
  · have hG' := fvqe_Gb_congr h2t h hG
    rw [if_pos hG, if_pos hG']
    have hT : fvq_T α t f = fvq_T α t f' := fvqe_T_congr fun r hr => h r (h2t.trans hr)
    rw [← hT, h _ (h2t.trans (fvqe_T_ge hG.1))]
  · have hG' : ¬ fvq_Gb t R b α s₂ f' := fun h' =>
      hG (fvqe_Gb_congr h2t (fun r hr => (h r hr).symm) h')
    rw [if_neg hG, if_neg hG']

lemma fvqe_wt_nonneg {G : ℝ → ℝ × ℝ → ℝ} (hG0 : ∀ a z, 0 ≤ G a z) (t R b : ℝ) {α : ℝ}
    (hα : 0 < α) (r₀ y : ℝ) (f : PathL) : 0 ≤ fvq_wt G t R b α r₀ y f := by
  unfold fvq_wt fvf_K
  split_ifs
  · exact mul_nonneg (by positivity) (hG0 _ _)
  all_goals exact le_rfl

lemma fvqe_wt_le {G : ℝ → ℝ × ℝ → ℝ} {CG : ℝ} (hG0 : ∀ a z, 0 ≤ G a z)
    (hGle : ∀ a z, G a z ≤ CG) (t R b : ℝ) {α : ℝ} (hα0 : 0 < α) (r₀ y : ℝ) (f : PathL) :
    fvq_wt G t R b α r₀ y f ≤ α ^ (-(3 / 2 : ℝ)) * CG := by
  have hCG : 0 ≤ CG := (hG0 0 0).trans (hGle 0 0)
  have hα : 0 ≤ α ^ (-(3 / 2 : ℝ)) := by positivity
  unfold fvq_wt fvf_K
  split_ifs
  · exact mul_le_mul_of_nonneg_left (hGle _ _) hα
  all_goals positivity

/-- Borel measurability of the completion weight, for every `r₀` (the proof of
`fvqb_meas_wt`). -/
theorem fvqe_meas_wt {G : ℝ → ℝ × ℝ → ℝ} {t R b α y : ℝ} (r₀ : ℝ) (hα : 0 < α) (hb : 0 < b)
    (ht : 1 / 2 < t) (hy2 : y ≤ b⁻¹)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) :
    Measurable (fvq_wt G t R b α r₀ y) := by
  classical
  set Kp : ℝ × ℝ → ℝ := (fvqb_KD b).piecewise (fun q => fvf_K G α b q.1 q.2) 0
  have hKp : Measurable Kp :=
    (fvqb_K_contOn hα hb hreg hvan).measurable_piecewise continuousOn_const
      (fvqb_KD_open b).measurableSet
  have hmT := fvqb_meas_T α t
  have hpair : Measurable fun f : PathL => (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) :=
    (measurable_const.sub hmT).prodMk
      ((measurable_snd.comp (fvqb_meas_evalT hmT)).sub measurable_const)
  have e : fvq_wt G t R b α r₀ y = fun f =>
      if fvq_Gb t R b α r₀ f then Kp (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) else 0 := by
    funext f
    unfold fvq_wt
    split_ifs with hG
    · obtain ⟨hex, -, hU2, -, hVT⟩ := hG
      have hTt := fvqe_T_ge hex
      obtain ⟨r₁, hr1t, hr11, hr1U⟩ := hex
      have hT1 : fvq_T α t f < 1 := by
        have : fvq_T α t f ≤ r₁ := csInf_le ⟨t, fun r hr => hr.1⟩ ⟨hr1t, hr1U⟩
        linarith
      have hmem : (1 - fvq_T α t f, (f (fvq_T α t f)).2 - y) ∈ fvqb_KD b := by
        refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
        simp only
        have : 0 < b⁻¹ := inv_pos.2 hb
        linarith
      simp only [Kp, Set.piecewise_eq_of_mem _ _ _ hmem]
    · rfl
  rw [e]
  exact Measurable.ite (fvqb_meas_Gb t R b α r₀) (hKp.comp hpair) measurable_const

end FV
