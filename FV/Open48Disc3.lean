import FV.Open48Disc2

/-!
# FV result 46: ingredients of the per-`δ` domination

* `fvp_d_func34b`: the density comparison of Proposition `lc-endpoint-box` (result 34b) for
  nonnegative functions of the history `X_{−m}⋯X_{−1}`.
* `fvp_d_FG`: the meander test functional `γ ↦ g(Φ_δ γ) φ_up(γ(−1))`, its Lipschitz bound and
  the comparison of its `M̂`-integral with the excursion (`fvp_MeanderDom`).
* `fvp_d_w`: the history function `w(x)`, the supremum of `g(Φ_δ(path))` over words with recent
  history `x` (or `‖g‖` when the history has too many flexible orders), with the two
  deterministic comparisons `fvp_d_a` (block path ≤ `w`) and `fvp_d_b` (`w` ≤ meander test).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

open GMS.XA (PathT)

/-! ## Function form of result 34b -/

lemma fvp_d_func34b {p : unitInterval} {m : ℕ} {B E : Set Seq} (hB : MeasurableSet B)
    (hE : MeasurableSet E) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ A : Set Seq, DepOn (Finset.Icc (-(m : ℤ)) (-1)) A →
      (mu p (A ∩ B ∩ E)).toReal * (mu p B).toReal ≤
        K * (mu p (A ∩ B)).toReal * (mu p (E ∩ B)).toReal)
    (w : List Sym → ℝ≥0∞) :
    (∫⁻ X in B ∩ E, w (fve_B_seg m X) ∂(mu p)) * mu p B ≤
      ENNReal.ofReal K * (∫⁻ X in B, w (fve_B_seg m X) ∂(mu p)) * mu p (E ∩ B) := by
  rw [fve_B_lintegral_tsum (mu p) m (B ∩ E) (hB.inter hE), fve_B_lintegral_tsum (mu p) m B hB,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hA := h (fve_B_G m x) (fve_B_depOn_seg m (· = x))
  have e1 : fve_B_G m x ∩ B ∩ E = B ∩ E ∩ fve_B_G m x := by ext; simp only [mem_inter_iff]; tauto
  have e2 : fve_B_G m x ∩ B = B ∩ fve_B_G m x := Set.inter_comm _ _
  rw [e1, e2] at hA
  have hA' : mu p (B ∩ E ∩ fve_B_G m x) * mu p B ≤
      ENNReal.ofReal K * mu p (B ∩ fve_B_G m x) * mu p (E ∩ B) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (B ∩ E ∩ fve_B_G m x)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) B),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (B ∩ fve_B_G m x)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (E ∩ B)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hK,
      ← ENNReal.ofReal_mul (mul_nonneg hK ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal hA
  calc w x * mu p (B ∩ E ∩ fve_B_G m x) * mu p B
      = w x * (mu p (B ∩ E ∩ fve_B_G m x) * mu p B) := by rw [mul_assoc]
    _ ≤ w x * (ENNReal.ofReal K * mu p (B ∩ fve_B_G m x) * mu p (E ∩ B)) := by gcongr
    _ = ENNReal.ofReal K * (w x * mu p (B ∩ fve_B_G m x)) * mu p (E ∩ B) := by ring

/-! ## The meander test functional -/

lemma fvp_d_Phi_lip {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : LipschitzWith 1 (fvp_Phi δ) := by
  refine LipschitzWith.of_dist_le_mul fun γ γ' => ?_
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).2 fun s => ?_
  simp only [fvp_Phi, ContinuousMap.coe_mk]
  rw [dist_smul₀, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : √(1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  calc √(1 - δ) * dist (γ _) (γ' _) ≤ 1 * dist γ γ' :=
        mul_le_mul h1 (ContinuousMap.dist_apply_le_dist _) dist_nonneg zero_le_one
    _ = dist γ γ' := one_mul _

lemma fvp_d_phiUp_cont (σ C : ℝ) : Continuous (fvp_d_phiUp σ C) := by
  unfold fvp_d_phiUp fve_B_phi fve_B_clip fve_B_gBox
  fun_prop

lemma fvp_d_g_le (g : fvx_E 1 →ᵇ ℝ≥0) (w : fvx_E 1) : (g w : ℝ) ≤ (nndist g 0 : ℝ) :=
  NNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g w)

/-- The meander test functional `γ ↦ g(Φ_δ γ) φ_up(γ(−1))`. -/
def fvp_d_FG (δ σ C : ℝ) (g : fvx_E 1 →ᵇ ℝ≥0) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ => (g (fvp_Phi δ γ) : ℝ) * fvp_d_phiUp σ C (γ fve_B_e),
      (NNReal.continuous_coe.comp (g.continuous.comp (fvp_c_Phi_continuous δ))).mul
        ((fvp_d_phiUp_cont σ C).comp (continuous_eval_const fve_B_e))⟩ (nndist g 0)
    (fun γ γ' => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have a1 := fvp_d_phiUp_nonneg σ C (γ fve_B_e)
      have a2 := fvp_d_phiUp_le_one σ C (γ fve_B_e)
      have a3 := fvp_d_phiUp_nonneg σ C (γ' fve_B_e)
      have a4 := fvp_d_phiUp_le_one σ C (γ' fve_B_e)
      have b1 := fvp_d_g_le g (fvp_Phi δ γ)
      have b2 := fvp_d_g_le g (fvp_Phi δ γ')
      have b3 : (0 : ℝ) ≤ g (fvp_Phi δ γ) := NNReal.coe_nonneg _
      have b4 : (0 : ℝ) ≤ g (fvp_Phi δ γ') := NNReal.coe_nonneg _
      rw [abs_le]; constructor <;> nlinarith)

lemma fvp_d_FG_apply (δ σ C : ℝ) (g : fvx_E 1 →ᵇ ℝ≥0) (γ : PathT) :
    fvp_d_FG δ σ C g γ = (g (fvp_Phi δ γ) : ℝ) * fvp_d_phiUp σ C (γ fve_B_e) := rfl

lemma fvp_d_FG_nonneg (δ σ C : ℝ) (g : fvx_E 1 →ᵇ ℝ≥0) (γ : PathT) : 0 ≤ fvp_d_FG δ σ C g γ :=
  mul_nonneg (NNReal.coe_nonneg _) (fvp_d_phiUp_nonneg σ C _)

lemma fvp_d_FG_lip {δ σ C : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hσ : 0 < σ) (hC : 0 < C)
    {g : fvx_E 1 →ᵇ ℝ≥0} {Lg : ℝ≥0} (hg : LipschitzWith Lg g) :
    LipschitzWith (Lg + nndist g 0 * Real.toNNReal (1 / (σ / (2 * C)))) (fvp_d_FG δ σ C g) := by
  refine LipschitzWith.of_dist_le_mul fun γ γ' => ?_
  set Lφ := Real.toNNReal (1 / (σ / (2 * C)))
  simp only [fvp_d_FG_apply, Real.dist_eq]
  have hφ := fvp_d_phiUp_lip hσ hC
  have h1 : |(g (fvp_Phi δ γ) : ℝ) - g (fvp_Phi δ γ')| ≤ Lg * dist γ γ' := by
    rw [← NNReal.dist_eq]
    exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa using (fvp_d_Phi_lip hδ0 hδ1).dist_le_mul γ γ') Lg.2)
  have h2 : |fvp_d_phiUp σ C (γ fve_B_e) - fvp_d_phiUp σ C (γ' fve_B_e)| ≤ Lφ * dist γ γ' := by
    rw [← Real.dist_eq]
    exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (ContinuousMap.dist_apply_le_dist _) Lφ.2)
  have a1 := fvp_d_phiUp_nonneg σ C (γ fve_B_e)
  have a2 := fvp_d_phiUp_le_one σ C (γ fve_B_e)
  have b2 := fvp_d_g_le g (fvp_Phi δ γ')
  have b4 : (0 : ℝ) ≤ g (fvp_Phi δ γ') := NNReal.coe_nonneg _
  have e : (g (fvp_Phi δ γ) : ℝ) * fvp_d_phiUp σ C (γ fve_B_e) -
      g (fvp_Phi δ γ') * fvp_d_phiUp σ C (γ' fve_B_e) =
      ((g (fvp_Phi δ γ) : ℝ) - g (fvp_Phi δ γ')) * fvp_d_phiUp σ C (γ fve_B_e) +
      g (fvp_Phi δ γ') * (fvp_d_phiUp σ C (γ fve_B_e) - fvp_d_phiUp σ C (γ' fve_B_e)) := by ring
  rw [e]
  have hd := dist_nonneg (x := γ) (y := γ')
  calc _ ≤ |((g (fvp_Phi δ γ) : ℝ) - g (fvp_Phi δ γ')) * fvp_d_phiUp σ C (γ fve_B_e)| +
        |(g (fvp_Phi δ γ') : ℝ) * (fvp_d_phiUp σ C (γ fve_B_e) - fvp_d_phiUp σ C (γ' fve_B_e))| :=
        abs_add_le _ _
    _ = |(g (fvp_Phi δ γ) : ℝ) - g (fvp_Phi δ γ')| * fvp_d_phiUp σ C (γ fve_B_e) +
        (g (fvp_Phi δ γ') : ℝ) * |fvp_d_phiUp σ C (γ fve_B_e) - fvp_d_phiUp σ C (γ' fve_B_e)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg a1, abs_of_nonneg b4]
    _ ≤ (Lg * dist γ γ') * 1 + (nndist g 0 : ℝ) * (Lφ * dist γ γ') := by
        gcongr
    _ = ((Lg + nndist g 0 * Lφ : ℝ≥0) : ℝ) * dist γ γ' := by push_cast; ring

/-- The endpoint set `γ(−1) ∈ [σ/C', C'σ]²`. -/
def fvp_d_S (σ C' : ℝ) : Set PathT := {γ | γ fve_B_e ∈ fvp_box σ C'}

lemma fvp_d_S_meas (σ C' : ℝ) : MeasurableSet (fvp_d_S σ C') :=
  (isClosed_Icc.prod isClosed_Icc).measurableSet.preimage
    (continuous_eval_const fve_B_e).measurable

lemma fvp_d_lint_stop_lt_top (E : Measure (fvx_E 1)) [IsFiniteMeasure E] (t : ℝ)
    (g : fvx_E 1 →ᵇ ℝ≥0) : ∫⁻ w, (g (fvt_stop t w) : ℝ≥0∞) ∂E < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun w => ENNReal.coe_le_coe.2
    (BoundedContinuousFunction.NNReal.upper_bound g (fvt_stop t w))) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

/-- **The meander integral of the test functional against the excursion.** -/
theorem fvp_d_FG_int {δ σ C Cd : ℝ} (hσ : 0 < σ) (hC : 0 < C) (hCd : 0 ≤ Cd)
    {Mhat : Measure PathT} [IsProbabilityMeasure Mhat] {E : Measure (fvx_E 1)} [IsFiniteMeasure E]
    (hdom : (Mhat.restrict (fvp_d_S σ (2 * C))).map (fvp_Phi δ) ≤
      ENNReal.ofReal Cd • E.map (fvt_stop (1 - δ))) (g : fvx_E 1 →ᵇ ℝ≥0) :
    ∫ γ, fvp_d_FG δ σ C g γ ∂Mhat ≤ Cd * (∫⁻ w, (g (fvt_stop (1 - δ) w) : ℝ≥0∞) ∂E).toReal := by
  have hgm : Measurable fun w : fvx_E 1 => (g w : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp g.continuous).measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fvp_d_FG_nonneg δ σ C g))
    (fvp_d_FG δ σ C g).continuous.aestronglyMeasurable]
  have h1 : ∫⁻ γ, ENNReal.ofReal (fvp_d_FG δ σ C g γ) ∂Mhat ≤
      ∫⁻ γ, (fvp_d_S σ (2 * C)).indicator (fun γ => (g (fvp_Phi δ γ) : ℝ≥0∞)) γ ∂Mhat := by
    refine lintegral_mono fun γ => ?_
    by_cases hpos : 0 < fvp_d_phiUp σ C (γ fve_B_e)
    · have hS : γ ∈ fvp_d_S σ (2 * C) := fvp_d_phiUp_supp hσ hC hpos
      rw [Set.indicator_of_mem hS, fvp_d_FG_apply, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have := fvp_d_phiUp_le_one σ C (γ fve_B_e)
      have : (0 : ℝ) ≤ g (fvp_Phi δ γ) := NNReal.coe_nonneg _
      nlinarith
    · have h0 : fvp_d_phiUp σ C (γ fve_B_e) = 0 :=
        le_antisymm (not_lt.1 hpos) (fvp_d_phiUp_nonneg σ C _)
      rw [fvp_d_FG_apply, h0, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have h2 : ∫⁻ γ, (fvp_d_S σ (2 * C)).indicator (fun γ => (g (fvp_Phi δ γ) : ℝ≥0∞)) γ ∂Mhat ≤
      ENNReal.ofReal Cd * ∫⁻ w, (g (fvt_stop (1 - δ) w) : ℝ≥0∞) ∂E := by
    rw [lintegral_indicator (fvp_d_S_meas σ (2 * C)),
      ← lintegral_map hgm (fvp_c_Phi_continuous δ).measurable]
    refine (lintegral_mono' hdom le_rfl).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, lintegral_map hgm (fvt_stop_measurable _), smul_eq_mul]
  have hfin := fvp_d_lint_stop_lt_top E (1 - δ) g
  calc (∫⁻ γ, ENNReal.ofReal (fvp_d_FG δ σ C g γ) ∂Mhat).toReal
      ≤ (ENNReal.ofReal Cd * ∫⁻ w, (g (fvt_stop (1 - δ) w) : ℝ≥0∞) ∂E).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (h1.trans h2)
    _ = Cd * (∫⁻ w, (g (fvt_stop (1 - δ) w) : ℝ≥0∞) ∂E).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCd]

/-! ## The history function `w` -/

/-- `g(Φ_δ(path of X'))` if the recent history of `X'` has few flexible orders, else `‖g‖`. -/
def fvp_d_F0 (δ ν : ℝ) (N : ℕ) (g : fvx_E 1 →ᵇ ℝ≥0) (X' : Seq) : ℝ≥0∞ :=
  if fvp_d_Pw (fve_m δ N) ((N : ℝ) ^ ν) X' then (g (fvp_Phi δ (fvp_d_gam (fve_m δ N) X')) : ℝ≥0∞)
  else (nndist g 0 : ℝ≥0∞)

/-- The history function: supremum of `fvp_d_F0` over words (all `F` identified) with recent
history `x`. -/
def fvp_d_w (δ ν : ℝ) (N : ℕ) (g : fvx_E 1 →ᵇ ℝ≥0) (x : List Sym) : ℝ≥0∞ :=
  ⨆ (X' : Seq) (_ : (∀ k, Y X' k ≠ .flex) ∧ fve_B_seg (fve_m δ N) X' = x), fvp_d_F0 δ ν N g X'

lemma fvp_d_F0_ge (δ ν : ℝ) (N : ℕ) (g : fvx_E 1 →ᵇ ℝ≥0) (X : Seq) :
    (g (fvp_Phi δ (fvp_d_gam (fve_m δ N) X)) : ℝ≥0∞) ≤ fvp_d_F0 δ ν N g X := by
  unfold fvp_d_F0; split_ifs
  · exact le_rfl
  · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g _)

lemma fvp_d_coe_le {g : fvx_E 1 →ᵇ ℝ≥0} {Lg : ℝ≥0} (hg : LipschitzWith Lg g) {u v : fvx_E 1}
    {c : ℝ} (h : dist u v ≤ c) : (g u : ℝ≥0∞) ≤ (g v : ℝ≥0∞) + ENNReal.ofReal (Lg * c) := by
  have hr : (g u : ℝ) ≤ g v + Lg * c := by
    have := hg.dist_le_mul u v
    rw [NNReal.dist_eq] at this
    have := (le_abs_self _).trans this
    nlinarith [Lg.2]
  calc (g u : ℝ≥0∞) = ENNReal.ofReal (g u) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (g v + Lg * c) := ENNReal.ofReal_le_ofReal hr
    _ = ENNReal.ofReal (g v) + ENNReal.ofReal (Lg * c) :=
        ENNReal.ofReal_add (NNReal.coe_nonneg _) (mul_nonneg Lg.2 (dist_nonneg.trans h))
    _ = _ := by rw [ENNReal.ofReal_coe_nnreal]

/-- **(a)** The stopped block path is controlled by the history function. -/
theorem fvp_d_a {δ ν : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {N : ℕ} (hN : 1 ≤ N)
    (hm : 1 ≤ fve_m δ N) {g : fvx_E 1 →ᵇ ℝ≥0} {Lg : ℝ≥0} (hg : LipschitzWith Lg g) {X : Seq}
    (hX : ∀ k, Y X k ≠ .flex) :
    (g (fvt_stop (1 - δ) (fvt_B N X)) : ℝ≥0∞) ≤
      fvp_d_w δ ν N g (fve_B_seg (fve_m δ N) X) + ENNReal.ofReal (Lg * (2 / √(N : ℝ))) := by
  refine (fvp_d_coe_le hg (fvp_d_stopB_Phi hδ0 hδ1 hN hm hX)).trans ?_
  gcongr
  exact (fvp_d_F0_ge δ ν N g X).trans (le_iSup₂ (f := fun X' (_ : (∀ k, Y X' k ≠ .flex) ∧
    fve_B_seg (fve_m δ N) X' = fve_B_seg (fve_m δ N) X) => fvp_d_F0 δ ν N g X') X ⟨hX, rfl⟩)

/-- **(b)** On the endpoint box, the history function is controlled by the meander test. -/
theorem fvp_d_b {δ ν C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hC : 1 ≤ C) {N : ℕ}
    (hm : 1 ≤ fve_m δ N) {g : fvx_E 1 →ᵇ ℝ≥0} {Lg : ℝ≥0} (hg : LipschitzWith Lg g) {X : Seq}
    (hX : ∀ k, Y X k ≠ .flex)
    (hend : ∀ b : Burger, fve_B_sig δ / C ≤ GMS.XA.crd b (fvp_d_gam (fve_m δ N) X fve_B_e) ∧
        GMS.XA.crd b (fvp_d_gam (fve_m δ N) X fve_B_e) ≤ 3 / 2 * C * fve_B_sig δ) :
    fvp_d_w δ ν N g (fve_B_seg (fve_m δ N) X) ≤
      ENNReal.ofReal (fvp_d_FG δ (fve_B_sig δ) C g (fvp_d_gam (fve_m δ N) X) +
          Lg * ((N : ℝ) ^ ν / √(fve_m δ N : ℝ))) +
        (if fvp_d_Pw (fve_m δ N) ((N : ℝ) ^ ν) X then 0 else (nndist g 0 : ℝ≥0∞)) := by
  set m := fve_m δ N
  refine iSup₂_le fun X' ⟨hX', hseg⟩ => ?_
  have hagree : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), X i = X' i :=
    fve_B_seg_eq_iff.1 hseg.symm
  by_cases hP : fvp_d_Pw m ((N : ℝ) ^ ν) X
  · have hP' := fvp_d_Pw_congr hagree hP
    simp only [hP, ite_true, add_zero]
    unfold fvp_d_F0
    rw [if_pos (show fvp_d_Pw (fve_m δ N) ((N : ℝ) ^ ν) X' from hP')]
    have hσ := fve_B_sig_pos hδ0 hδ1
    have hφ : fvp_d_phiUp (fve_B_sig δ) C (fvp_d_gam m X fve_B_e) = 1 :=
      fvp_d_phiUp_one hσ hC (hend .H).1 (hend .H).2 (hend .C).1 (hend .C).2
    have hd : dist (fvp_Phi δ (fvp_d_gam m X')) (fvp_Phi δ (fvp_d_gam m X)) ≤
        (N : ℝ) ^ ν / √(m : ℝ) := by
      refine ((fvp_d_Phi_lip hδ0.le (by linarith)).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_comm]
      exact fvp_d_gam_close hm (by positivity) hX hX' hagree hP
    refine (fvp_d_coe_le hg hd).trans (le_of_eq ?_)
    rw [fvp_d_FG_apply, hφ, mul_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity)]
  · simp only [hP, ite_false]
    refine le_add_left ?_
    unfold fvp_d_F0
    split_ifs
    · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g _)
    · exact le_rfl

end FV
