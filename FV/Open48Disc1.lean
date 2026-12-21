import FV.Open48Cont
import FV.Completion
import FV.Transfer48Mix2
import FV.Transfer48OscB
import FV.BrownianExcIdent

/-!
# FV result 46: generic tools (Lipschitz tests)

* `fvp_d_le_of_lip`: finite measures on a metric space compared on bounded Lipschitz tests.
* `fvp_d_ac_close`: the closing argument of Proposition `ed-full-ac` (`fvt_ac_close`) with the
  domination hypothesis only for bounded Lipschitz tests.
* `fvp_d_conv`: the backwards meander theorem for bounded Lipschitz path functionals, in the
  translated form (`X(−m,−1)` has no burgers, path of `τ_{−1} X`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS.XA (PathT)

lemma fvp_d_le_of_lip {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : S →ᵇ ℝ≥0, (∃ K : ℝ≥0, LipschitzWith K g) →
      ∫⁻ x, (g x : ℝ≥0∞) ∂μ ≤ ∫⁻ x, (g x : ℝ≥0∞) ∂ν) : μ ≤ ν := by
  have hcl : ∀ F : Set S, IsClosed F → μ F ≤ ν F := by
    intro F hF
    have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed ν hF hδ
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
      h _ ⟨_, lipschitzWith_thickenedIndicator (hδ n) F⟩
  have hms : ∀ A : Set S, MeasurableSet A → μ A ≤ ν A := by
    intro A hA
    rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ A)]
    refine iSup₂_le fun F hF => iSup_le fun hFc => (hcl F hFc).trans (measure_mono hF)
  intro A
  calc μ A ≤ μ (toMeasurable ν A) := measure_mono (subset_toMeasurable ν A)
    _ ≤ ν (toMeasurable ν A) := hms _ (measurableSet_toMeasurable ν A)
    _ = ν A := measure_toMeasurable A

lemma fvp_d_stop_lip (t : ℝ) : LipschitzWith 1 (fvt_stop t) := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).2 fun s => ?_
  have := ContinuousMap.dist_apply_le_dist (f := w) (g := w') (fvt_clamp.curry t s)
  exact this

/-- `g ∘ stop_t` as a bounded continuous function. -/
def fvp_d_gstop (t : ℝ) (g : fvx_E 1 →ᵇ ℝ≥0) : fvx_E 1 →ᵇ ℝ≥0 :=
  g.compContinuous ⟨fvt_stop t, fvt_stop_continuous _⟩

lemma fvp_d_gstop_apply (t : ℝ) (g : fvx_E 1 →ᵇ ℝ≥0) (w : fvx_E 1) :
    fvp_d_gstop t g w = g (fvt_stop t w) := rfl

lemma fvp_d_gstop_lip (t : ℝ) {g : fvx_E 1 →ᵇ ℝ≥0} {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzWith K (fvp_d_gstop t g) := by
  have := hg.comp (fvp_d_stop_lip t)
  rw [mul_one] at this
  exact this

/-- **The closing argument of Proposition `ed-full-ac`**, Lipschitz-test form. -/
theorem fvp_d_ac_close {Pn : ℕ → ProbabilityMeasure (fvx_E 1)} {P : ProbabilityMeasure (fvx_E 1)}
    (hP : Tendsto Pn atTop (𝓝 P)) (E : Measure (fvx_E 1)) [IsFiniteMeasure E] {a : ℝ≥0∞}
    (ha0 : 0 < a) (C : ℝ≥0) (Mi : ℕ → ℕ → Measure (fvx_E 1)) (hle : ∀ i n, Mi i n ≤ Pn n)
    (hmass : ∀ i, ∀ᶠ n in atTop, a ≤ Mi i n univ) (t : ℕ → ℝ) (ht1 : ∀ i, t i < 1)
    (ht : Tendsto t atTop (𝓝 1))
    (hdom : ∀ i (g : fvx_E 1 →ᵇ ℝ≥0), (∃ K : ℝ≥0, LipschitzWith K g) →
      limsup (fun n => ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂(Mi i n)) atTop ≤
        C * ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂E) :
    ∃ M : Measure (fvx_E 1), M ≤ P ∧ a ≤ M univ ∧ M ≤ (C : ℝ≥0∞) • E := by
  have ha1 : a ≤ 1 := by
    obtain ⟨n, hn⟩ := (hmass 0).exists
    exact hn.trans ((hle 0 n univ).trans prob_le_one)
  let Mi' : ℕ → ℕ → Measure (fvx_E 1) := fun i n => if a ≤ Mi i n univ then Mi i n else Pn n
  have hle' : ∀ i n, Mi' i n ≤ Pn n := fun i n => by
    simp only [Mi']; split_ifs
    · exact hle i n
    · exact le_rfl
  have hmass' : ∀ i n, a ≤ Mi' i n univ := fun i n => by
    simp only [Mi']; split_ifs with h
    · exact h
    · simpa using ha1
  have hev : ∀ i, ∀ᶠ n in atTop, Mi' i n = Mi i n := fun i => (hmass i).mono fun n hn => by
    simp only [Mi', hn, ite_true]
  have step1 : ∀ i, ∃ M : Measure (fvx_E 1), IsFiniteMeasure M ∧ M ≤ P ∧ a ≤ M univ ∧
      ∀ g : fvx_E 1 →ᵇ ℝ≥0, (∃ K : ℝ≥0, LipschitzWith K g) →
        ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂M ≤
          C * ∫⁻ x, (g (fvt_stop (t i) x) : ℝ≥0∞) ∂E := by
    intro i
    obtain ⟨ψ, M, hψ, hMf, hMP, hMa, hconv⟩ := fvt_sub_limit hP (Mi' i) (hle' i) ha0 (hmass' i)
    refine ⟨M, hMf, hMP, hMa, fun g hg => ?_⟩
    have h1 := hconv (fvp_d_gstop (t i) g)
    have h2 := fvt_lim_le_limsup (f := fun n => ∫⁻ x, (fvp_d_gstop (t i) g x : ℝ≥0∞) ∂(Mi' i n))
      hψ h1
    refine h2.trans (le_of_eq_of_le ?_ (hdom i g hg))
    exact limsup_congr ((hev i).mono fun n hn => by rw [hn]; rfl)
  choose M hMf hMP hMa hMd using step1
  obtain ⟨ψ, Mω, hψ, hMfω, hMPω, hMaω, hconvω⟩ :=
    fvt_sub_limit (tendsto_const_nhds (x := P)) M hMP ha0 hMa
  refine ⟨Mω, hMPω, hMaω, ?_⟩
  have step3 : ∀ k (g : fvx_E 1 →ᵇ ℝ≥0), (∃ K : ℝ≥0, LipschitzWith K g) →
      ∫⁻ x, (g (fvt_stop (t k) x) : ℝ≥0∞) ∂Mω ≤
        C * ∫⁻ x, (g (fvt_stop (t k) x) : ℝ≥0∞) ∂E := by
    intro k g hg
    have hlim := hconvω (fvp_d_gstop (t k) g)
    have hev2 : ∀ᶠ j in atTop, t k ≤ t (ψ j) :=
      ((ht.comp hψ.tendsto_atTop).eventually (lt_mem_nhds (ht1 k))).mono fun j hj => hj.le
    refine le_of_tendsto hlim (hev2.mono fun j hj => ?_)
    obtain ⟨K, hK⟩ := hg
    have := hMd (ψ j) (fvp_d_gstop (t k) g) ⟨K, fvp_d_gstop_lip _ hK⟩
    simp only [fvp_d_gstop_apply, fvt_stop_stop hj] at this
    exact this
  have hfinE : IsFiniteMeasure ((C : ℝ≥0∞) • E) := by
    constructor; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  apply fvp_d_le_of_lip
  intro g hg
  rw [lintegral_smul_measure, smul_eq_mul]
  exact le_of_tendsto_of_tendsto' (fvt_stop_lint_tendsto Mω g ht)
    (ENNReal.Tendsto.const_mul (fvt_stop_lint_tendsto E g ht) (Or.inr ENNReal.coe_ne_top))
    (step3 · g hg)

/-! ## The meander theorem for Lipschitz path functionals -/

/-- The backwards meander theorem for a `K`-Lipschitz bounded functional. -/
theorem fvp_d_conv0 {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (F : PathT →ᵇ ℝ) (K : ℝ≥0) (hF : LipschitzWith K F) :
    Tendsto (fun m : ℕ => (∫ X in GMS.PS.Jp m, F (GMS.PS.negHalf (GMS.ZnPath m X 1)) ∂(mu p)) /
      (mu p (GMS.PS.Jp m)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat)) := by
  set a : ℝ := ((K : ℝ) + 1)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set G : PathT →ᵇ ℝ := a • F
  have hG : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun γ γ' => ?_
    simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos ha0]
    have h1' : |F γ - F γ'| ≤ K * dist γ γ' := by
      rw [← Real.dist_eq]; exact hF.dist_le_mul _ _
    have hK : (K : ℝ) * a ≤ 1 := by
      rw [ha, mul_inv_le_iff₀ (by positivity)]; linarith
    calc a * |F γ - F γ'| ≤ a * (K * dist γ γ') := mul_le_mul_of_nonneg_left h1' ha0.le
      _ = ((K : ℝ) * a) * dist γ γ' := by ring
      _ ≤ 1 * dist γ γ' := mul_le_mul_of_nonneg_right hK dist_nonneg
      _ = ((1 : ℝ≥0) : ℝ) * dist γ γ' := by simp
  have ht := (hM.2 G hG).const_mul ((K : ℝ) + 1)
  have hGint : ∀ γ : PathT, G γ = a * F γ := fun γ => by simp [G]
  simp only [hGint, integral_const_mul] at ht
  have e : ((K : ℝ) + 1) * a = 1 := by rw [ha]; field_simp
  have e2 : ((K : ℝ) + 1) * (a * ∫ γ, F γ ∂Mhat) = ∫ γ, F γ ∂Mhat := by
    rw [← mul_assoc, e, one_mul]
  rw [e2] at ht
  refine ht.congr fun m => ?_
  rw [mul_div_assoc', ← mul_assoc, e, one_mul]

/-- The translation `τ_{−1}` as a measurable equivalence. -/
def fvp_d_trEquiv : Seq ≃ᵐ Seq where
  toFun := GMS.FS.tr (-1)
  invFun := GMS.FS.tr 1
  left_inv X := by funext k; simp [GMS.FS.tr]
  right_inv X := by funext k; simp [GMS.FS.tr]
  measurable_toFun := GMS.FS.measurable_tr _
  measurable_invFun := GMS.FS.measurable_tr _

lemma fvp_d_Jn_pre (m : ℕ) : GMS.FS.tr (-1) ⁻¹' GMS.PS.Jp m = fve_B_Jn m := by
  ext X
  rw [Set.mem_preimage, fve_B_Jp_eq]
  simp only [Set.mem_ofPred_eq]
  have : GMS.FS.tr 1 (GMS.FS.tr (-1) X) = X := by funext k; simp [GMS.FS.tr]
  rw [this]

/-- The meander path of the translated word `τ_{−1} X` (built from `X_{≤ −1}`). -/
def fvp_d_gam (m : ℕ) (X : Seq) : PathT := GMS.PS.negHalf (GMS.ZnPath m (GMS.FS.tr (-1) X) 1)

lemma fvp_d_gam_meas (m : ℕ) : Measurable (fvp_d_gam m) :=
  (ContinuousMap.continuous_precomp _).measurable.comp
    ((GMS.AO.measurable_ZnPath1 m).comp (GMS.FS.measurable_tr _))

/-- **The meander theorem, translated form**: under `μ(· | X(−m,−1)` has no burgers`)`, the
law of the backwards path of `τ_{−1} X` converges (Lipschitz tests). -/
theorem fvp_d_conv {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    (F : PathT →ᵇ ℝ) (K : ℝ≥0) (hF : LipschitzWith K F) :
    Tendsto (fun m : ℕ => (∫ X in fve_B_Jn m, F (fvp_d_gam m X) ∂(mu p)) /
      (mu p (fve_B_Jn m)).toReal) atTop (𝓝 (∫ γ, F γ ∂Mhat)) := by
  refine (fvp_d_conv0 hM F K hF).congr fun m => ?_
  have hmp : MeasurePreserving (GMS.FS.tr (-1)) (mu p) (mu p) := GMS.RW.mp_translate p (-1)
  have := hmp.setIntegral_preimage_emb fvp_d_trEquiv.measurableEmbedding
    (fun X => F (GMS.PS.negHalf (GMS.ZnPath m X 1))) (GMS.PS.Jp m)
  rw [fvp_d_Jn_pre] at this
  rw [fve_B_mu_Jp, ← this]
  rfl

end FV
