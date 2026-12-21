import FV.Open52B15
import FV.OpenArcZB

/-!
# FV §14–15 (`fvqb_CAT`), part 16: auxiliary facts for the passage to the limit

* `fvqb_gk_meas`: measurability of the conditioned integrands `X' ↦ Ψ(x · X') K̂(x · X')`;
* `fvqb_good_meas`: measurability of the fresh budget event;
* `fvqb_ae_cat_noflex`: a.s. no `F` in `Y(x · X')` for `X' ∼ μ`;
* `fvqb_Fw_meas`, `fvqb_law`: the limit functional is Borel on `PathL`, and its expectation is
  the same for any two correlated Brownian motions (`fvn_corrBM_map`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_m_le (N : ℕ) {t : ℝ} (ht : t ≤ 1) : fvf_m N t ≤ N := fvqb_floor_le_N ht N

lemma fvqb_gk_agree (G : ℝ → ℝ × ℝ → ℝ) {N ℓ : ℕ} {t R b α ν : ℝ} (ht : t ≤ 1)
    (x : List Sym) (Ψ : PathL → ℝ) {X' X'' : Seq} (h : ∀ i ∈ fvqb_TN (N + 1), X' i = X'' i) :
    Ψ (fvqb_wint t (fvqb_P2 N t (fvqb_cat x X'))) * fvqb_Khat G N ℓ t R b α ν (fvqb_cat x X') =
      Ψ (fvqb_wint t (fvqb_P2 N t (fvqb_cat x X''))) *
        fvqb_Khat G N ℓ t R b α ν (fvqb_cat x X'') := by
  have hc := fvqb_cat_agree x h
  have hc' : ∀ i ∈ fvqb_TN N, fvqb_cat x X' i = fvqb_cat x X'' i := fun i hi =>
    hc i (by have := Finset.mem_Icc.1 hi; exact Finset.mem_Icc.2 ⟨by omega, this.2⟩)
  have hm := fvqb_m_le N ht
  rw [fvqb_P2_congr (fun j hj => fvqb_W_of_agree hc j (by omega)),
    fvqb_Khat_agree G ht hc']

lemma fvqb_gk_meas (G : ℝ → ℝ × ℝ → ℝ) (N ℓ : ℕ) {t : ℝ} (R b α ν : ℝ) (ht : t ≤ 1)
    (x : List Sym) (Ψ : PathL → ℝ) :
    Measurable fun X' => Ψ (fvqb_wint t (fvqb_P2 N t (fvqb_cat x X'))) *
      fvqb_Khat G N ℓ t R b α ν (fvqb_cat x X') :=
  fvqb_meas_dep (fvqb_TN (N + 1)) _ fun X' X'' h => fvqb_gk_agree G ht x Ψ h

/-- The fresh flexible budget event. -/
def fvqb_good (N : ℕ) (ν : ℝ) : Set Seq := {X | ∀ i ≤ N, (fvf_F X i : ℝ) ≤ (N : ℝ) ^ ν / 2}

lemma fvqb_good_meas (N : ℕ) (ν : ℝ) : MeasurableSet (fvqb_good N ν) := by
  set g : Seq → ℝ := fun X => if X ∈ fvqb_good N ν then 1 else 0
  have hg : Measurable g := fvqb_meas_dep (fvqb_TN N) g fun X X' h => by
    have : ∀ i ≤ N, fvf_F X i = fvf_F X' i := fun i hi => by
      simp only [fvf_F, fvqb_W_of_agree h i hi]
    have e : (X ∈ fvqb_good N ν) ↔ (X' ∈ fvqb_good N ν) := by
      simp only [fvqb_good, Set.mem_setOf_eq]
      constructor
      · intro H i hi; rw [← this i hi]; exact H i hi
      · intro H i hi; rw [this i hi]; exact H i hi
    simp only [g, e]
  have e : fvqb_good N ν = g ⁻¹' {1} := by
    ext X; simp only [g, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h <;> simp [h]
  rw [e]; exact hg (measurableSet_singleton 1)

lemma fvqb_ae_cat_noflex {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (x : List Sym) : ∀ᵐ X' ∂(mu p), ∀ j, Y (fvqb_cat x X') j ≠ .flex := by
  rw [ae_all_iff]
  intro j
  have hS : MeasurableSet {X : Seq | Y X j = .flex} :=
    Sheffield.Proved.Var.measurable_Y j (measurableSet_singleton _)
  have h0 : mu p {X : Seq | Y X j = .flex} = 0 := by
    have := (ae_all_iff.1 (ae_noflex p)) j
    rw [ae_iff] at this; simpa using this
  have := fvqb_cond_null p x hS h0 (fvqb_cyl_ne_zero hp0 hp1 x)
  rw [ae_iff]; simpa using this

lemma fvqb_ae_of_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}
    {X : Ω → Seq} (hX : Measurable X) (hlaw : P.map X = mu p) {Q : Seq → Prop}
    (h : ∀ᵐ Y ∂(mu p), Q Y) : ∀ᵐ ω ∂P, Q (X ω) := by
  rw [← hlaw] at h
  exact ae_of_ae_map hX.aemeasurable h

/-! ## The limit functional on path space -/

lemma fvqb_meas_X (z : ℝ × ℝ) (r₀ : ℝ) : Measurable fun w : PathL => fvq_X z r₀ w := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  exact measurable_const.add (ContinuousMap.measurable_eval _)

theorem fvqb_Fw_meas {Ψ : PathL → ℝ} (hΨ : Continuous Ψ) {G : ℝ → ℝ × ℝ → ℝ} {t R b α y : ℝ}
    (hα : 0 < α) (hb : 0 < b) (ht : 1 / 2 < t) (hy2 : y < b⁻¹)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) (z : ℝ × ℝ) :
    Measurable fun w : PathL => Ψ (fvq_win (1 - t) (fvq_X z (1 - t) w)) *
      fvq_wt G t R b α (1 - t) y (fvq_X z (1 - t) w) :=
  (hΨ.measurable.comp ((fvqb_meas_win _).comp (fvqb_meas_X z _))).mul
    ((fvqb_meas_wt hα hb ht hy2 hreg hvan).comp (fvqb_meas_X z _))

theorem fvqb_law {p : unitInterval} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : Ω → PathL} {Z' : Ω' → PathL} (hZ : IsCorrBM P p Z) (hZ' : IsCorrBM P' p Z')
    {F : PathL → ℝ} (hF : Measurable F) :
    ∫ ω, F (Z ω) ∂P = ∫ ω, F (Z' ω) ∂P' := by
  rw [← integral_map hZ.1.aemeasurable hF.aestronglyMeasurable,
    ← integral_map hZ'.1.aemeasurable hF.aestronglyMeasurable, fvn_corrBM_map hZ hZ']

end FV
