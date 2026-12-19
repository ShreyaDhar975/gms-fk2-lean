import FV.OpenArcZB
import FV.OuterArc

/-!
# Results 23, 24: recentred paths and marked loop families

* `fvw_Concl23`, `fvw_Hyp24`, `fvw_Concl24`: the conclusion of result 23, the hypothesis `hX`
  and the conclusion of result 24, for one path (and one word sequence).
* `fvw_transP m w`: the recentred path `t ↦ w(m + t) − w(m)` as an element of `PathL`;
  `fvo_rev q (fvw_transP m w) = fvo_rev (m + q) w`, `shiftR q (fvw_transP m w) = shiftR (m + q) w`.
* `fvw_outer_liminf_marked`: result 24 simultaneously for the loop families of the recentred paths
  at all rational marked times `m` (the paper: "the assertion holds simultaneously for the
  countably many loop families around rationally marked times"), each with its own recentred
  word sequence `Xs m` satisfying `hX` relative to the recentred path.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

/-- The conclusion of **result 23** (`lem:outer-positive-arc`) for one path `z`. -/
def fvw_Concl23 (z : PathL) : Prop :=
  ∀ m : ℚ, ∀ σ, IsStart (fvo_trans m z) σ →
      (∃ t ∈ TC (fvo_trans m z) σ, bdir (fvo_trans m z) t = bdir (fvo_trans m z) σ) ∧
      ∀ t, IsMaximalConeTime (fvo_trans m z) (Ioo (vZ (fvo_trans m z) σ) σ) t →
        ∃ s ∈ Ioo (vZ (fvo_trans m z) σ) (vZ (fvo_trans m z) t),
          (fvo_trans m z s).1 < (fvo_trans m z (vZ (fvo_trans m z) t)).1 ∧
          (fvo_trans m z s).2 < (fvo_trans m z (vZ (fvo_trans m z) t)).2

/-- The hypothesis `hX` of **result 24** for one path `Z` and word sequence `Xs`. -/
def fvw_Hyp24 (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  (∀ n, AllM (Xs n)) ∧ (∀ n k, Y (Xs n) k ≠ .flex) ∧
    TendstoLocallyUniformly (fun n => Zfull n (Xs n)) Z atTop ∧ fvo_LoopBubbleConv Z Xs

/-- The conclusion of **result 24** (`prop:outer-liminf`) for one path `Z` and word sequence
`Xs`. -/
def fvw_Concl24 (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) : Prop :=
  ∀ σ : ℤ → ℝ, StartEnum Z σ → ∃ b : ℕ → ℤ,
      (∀ j : ℤ,
        (∀ᶠ n in atTop, IsFT (Xs n) (thetaD (Xs n) (j + b n)) ∧
          fdir (Xs n) (thetaD (Xs n) (j + b n)) = bdir Z (σ j)) ∧
        Tendsto (fun n => (thetaTD (Xs n) (j + b n) : ℝ) / n) atTop (𝓝 (vZ Z (σ j))) ∧
        ∀ t ∈ TC Z (σ j), ∃ It : ℕ → ℤ,
          (∀ᶠ n in atTop, It n ∈ LP.Iset (Xs n) (j + b n)) ∧
          Tendsto (fun n => (mOf (Xs n) (It n) : ℝ) / n) atTop (𝓝 (vZ Z t))) ∧
      ∀ j : ℤ, ∃ c > 0, ∀ᶠ n in atTop,
        c ≤ (fvc_outerLen (Xs n) (thetaD (Xs n) (j + b n)) : ℝ) / √(n : ℝ)

/-- The recentred path `t ↦ w(m + t) − w(m)`. -/
def fvw_transP (m : ℝ) (w : PathL) : PathL := ⟨fvo_trans m w, fvo_trans_continuous m w⟩

@[simp] lemma fvw_transP_apply (m : ℝ) (w : PathL) (t : ℝ) :
    fvw_transP m w t = w (m + t) - w m := rfl

lemma fvw_rev_transP (m q : ℝ) (w : PathL) : fvo_rev q (fvw_transP m w) = fvo_rev (m + q) w := by
  ext s <;> simp only [fvo_rev_apply, fvw_transP_apply, Prod.fst_sub, Prod.snd_sub] <;>
    rw [← add_sub_assoc] <;> abel

lemma fvw_shift_transP (m q : ℝ) (w : PathL) : shiftR q (fvw_transP m w) = shiftR (m + q) w := by
  ext s <;> simp only [shiftR_apply, fvw_transP_apply, Prod.fst_sub, Prod.snd_sub] <;>
    rw [← add_assoc] <;> abel

lemma fvw_measurable_transP (m : ℝ) : Measurable (fun w : PathL => fvw_transP m w) :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    ((continuous_eval_const _).sub (continuous_eval_const _)).measurable

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval}

omit [IsProbabilityMeasure P] in
/-- `h2a`, `h2b` pass to the path recentred at a rational time. -/
lemma fvw_h2_transP {Z : Ω → PathL} (h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω)))
    (h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))) (m : ℚ) :
    (∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (fvw_transP m (Z ω)))) ∧
      ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (fvw_transP m (Z ω))) := by
  refine ⟨fun q => ?_, fun q => ?_⟩
  · simp only [fvw_rev_transP]
    have := h2a (m + q); push_cast at this; exact this
  · simp only [fvw_shift_transP]
    have := h2b (m + q); push_cast at this; exact this

/-- **Result 24 for the marked loop families** (`prop:outer-liminf`, last sentence): for every
rational marked time `m`, the conclusion of result 24 holds for the path recentred at `m` and any
word sequences `Xs m` satisfying `hX` relative to it; simultaneously for all `m`, a.s. -/
theorem fvw_outer_liminf_marked (SM : Imported.StrongMarkovStop)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Z : Ω → PathL}
    (h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω)))
    (h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))) {Xs : ℚ → ℕ → Ω → Seq}
    (hX : ∀ m : ℚ, ∀ᵐ ω ∂P, fvw_Hyp24 (fvo_trans m (Z ω)) (fun n => Xs m n ω)) :
    ∀ᵐ ω ∂P, ∀ m : ℚ, fvw_Concl24 (fvo_trans m (Z ω)) (fun n => Xs m n ω) := by
  rw [ae_all_iff]
  intro m
  obtain ⟨ha, hb⟩ := fvw_h2_transP h2a h2b m
  exact fv_outer_liminf SM hWil CTE Blu hWK hRS hp0 hp1 ha hb (hX m)

end

end FV
