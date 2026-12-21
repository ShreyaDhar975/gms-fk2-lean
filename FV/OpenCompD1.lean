import FV.OpenComp0

/-!
# FV result 48, component graph property from the reference: deterministic tools

* `fvz_d_contMark_stop`: the continuum mark in a window `win` with `win.2.1 ≤ T` does not see
  the path after time `T` (`fvt_contMark (fvt_stop T w) win = fvt_contMark w win`).
* `fvz_d_bm_congr`: the block mark (block length `N`) in a window `win` with `win.2.1 N ≤ m`
  depends only on `X_{-m} ⋯ X_{-1}`.
* `fvz_d_toR`: a bounded continuous `ℝ≥0`-function as a real one.
* `fvz_d_w`: the joint history function (path and mark) and its two deterministic comparisons
  `fvz_d_a` (stopped block path ≤ history function) and `fvz_d_b` (history function ≤ reference
  observable), the joint versions of `fvp_d_a`, `fvp_d_b`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

open GMS.XA (PathT)

/-! ## The continuum mark does not see the stopped part -/

lemma fvz_d_ev_stop {T u : ℝ} (hT : 0 ≤ T) (hu : u ≤ T) (w : fvx_E 1) :
    fvx_ev one_pos u (fvt_stop T w) = fvx_ev one_pos u w := by
  simp only [fvx_ev, fvt_stop, fvt_clamp, ContinuousMap.comp_apply, ContinuousMap.curry_apply,
    ContinuousMap.coe_mk]
  congr 1
  apply Subtype.ext
  simp only [Set.projIcc, min_def, max_def]
  split_ifs <;> linarith

lemma fvz_d_fwd_stop {T s t d : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) (w : fvx_E 1) :
    fvt_FwdCone (fvt_stop T w) s t d ↔ fvt_FwdCone w s t d := by
  have e : ∀ u, u ≤ t → fvx_ev one_pos u (fvt_stop T w) = fvx_ev one_pos u w :=
    fun u hu => fvz_d_ev_stop hT (hu.trans ht) w
  unfold fvt_FwdCone
  constructor
  · rintro ⟨hst, h1, h2⟩
    rw [e s hst.le, e t le_rfl] at h2
    refine ⟨hst, fun u hu => ?_, h2⟩
    have := h1 u hu
    rwa [e s hst.le, e u hu.2] at this
  · rintro ⟨hst, h1, h2⟩
    refine ⟨hst, fun u hu => ?_, by rw [e s hst.le, e t le_rfl]; exact h2⟩
    rw [e s hst.le, e u hu.2]
    exact h1 u hu

lemma fvz_d_contMark_stop {T : ℝ} {win : ℝ × ℝ × ℝ} (hT : win.2.1 ≤ T) (h0 : 0 ≤ T)
    (w : fvx_E 1) : fvt_contMark (fvt_stop T w) win = fvt_contMark w win := by
  unfold fvt_contMark
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hc => fvz_d_fwd_stop h0 (hc.2.2.2.le.trans hT) w

/-! ## Locality of the block mark -/

lemma fvz_d_cand_sub {N m : ℕ} {win : ℝ × ℝ × ℝ} (hw : win.2.1 * N ≤ m) {Y Y' : Seq}
    (h : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), Y i = Y' i) :
    {c | fvt_inWin win c ∧ c ∈ fvp_g_blockCand N Y} ⊆
      {c | fvt_inWin win c ∧ c ∈ fvp_g_blockCand N Y'} := by
  rintro c ⟨hc, a, j, h1, haj, hj, hY, hm, rfl⟩
  have hN : (0 : ℝ) < N := by
    have : (0 : ℤ) < N := by omega
    exact_mod_cast this
  have ha : -(m : ℤ) ≤ a := by
    have h2 : -(a : ℝ) / N < win.2.1 := hc.2.2.2
    rw [div_lt_iff₀ hN] at h2
    have : (-(a : ℝ)) < m := by linarith
    have : -a < (m : ℤ) := by exact_mod_cast this
    omega
  have hI : ∀ i, a ≤ i → i ≤ j → Y i = Y' i := fun i h2 h3 =>
    h i (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  exact ⟨hc, a, j, h1, haj, hj, by rw [← hI j haj.le le_rfl]; exact hY,
    fve_isMatch_congr hI hm, by rw [hI a le_rfl haj.le]⟩

lemma fvz_d_bm_congr {N m : ℕ} {win : ℝ × ℝ × ℝ} (hw : win.2.1 * N ≤ m) {Y Y' : Seq}
    (h : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), Y i = Y' i) :
    fvp_g_blockMark N Y win = fvp_g_blockMark N Y' win := by
  unfold fvp_g_blockMark
  congr 1
  exact (fvz_d_cand_sub hw h).antisymm (fvz_d_cand_sub hw fun i hi => (h i hi).symm)

/-! ## Real version of a nonnegative test function -/

/-- A bounded continuous `ℝ≥0`-valued function as a real-valued one. -/
def fvz_d_toR {α : Type*} [TopologicalSpace α] (g : α →ᵇ ℝ≥0) : α →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => (g z : ℝ), NNReal.continuous_coe.comp g.continuous⟩ (nndist g 0)
    (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have a1 := NNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g x)
      have a2 := NNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g y)
      have b1 : (0 : ℝ) ≤ g x := NNReal.coe_nonneg _
      have b2 : (0 : ℝ) ≤ g y := NNReal.coe_nonneg _
      rw [abs_le]; constructor <;> linarith)

@[simp] lemma fvz_d_toR_apply {α : Type*} [TopologicalSpace α] (g : α →ᵇ ℝ≥0) (z : α) :
    fvz_d_toR g z = (g z : ℝ) := rfl

lemma fvz_d_coe_le {α : Type*} [PseudoMetricSpace α] {g : α →ᵇ ℝ≥0} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) {u v : α} {c : ℝ} (h : dist u v ≤ c) :
    (g u : ℝ≥0∞) ≤ (g v : ℝ≥0∞) + ENNReal.ofReal (Lg * c) := by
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

lemma fvz_d_dist_fst {u v : fvx_E 1} (b : ℝ × ℝ × ℝ) :
    dist ((u, b) : fvx_E 1 × (ℝ × ℝ × ℝ)) (v, b) = dist u v := by
  rw [Prod.dist_eq, dist_self]
  exact max_eq_left dist_nonneg

/-! ## The joint history function -/

/-- `g(Φ_δ(path of X'), block mark of X')` if the recent history of `X'` has few flexible
orders, else `1`. -/
def fvz_d_F0 (δ ν : ℝ) (N : ℕ) (win : ℝ × ℝ × ℝ) (g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0)
    (X' : Seq) : ℝ≥0∞ :=
  if fvp_d_Pw (fve_m δ N) ((N : ℝ) ^ ν) X' then
    (g (fvp_Phi δ (fvp_d_gam (fve_m δ N) X'), fvp_g_blockMark N X' win) : ℝ≥0∞)
  else 1

/-- The joint history function: supremum of `fvz_d_F0` over words (all `F` identified) with
recent history `x`. -/
def fvz_d_w (δ ν : ℝ) (N : ℕ) (win : ℝ × ℝ × ℝ) (g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0)
    (x : List Sym) : ℝ≥0∞ :=
  ⨆ (X' : Seq) (_ : (∀ k, Y X' k ≠ .flex) ∧ fve_B_seg (fve_m δ N) X' = x),
    fvz_d_F0 δ ν N win g X'

lemma fvz_d_F0_ge (δ ν : ℝ) (N : ℕ) (win : ℝ × ℝ × ℝ) {g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0}
    (hg1 : ∀ z, g z ≤ 1) (X : Seq) :
    (g (fvp_Phi δ (fvp_d_gam (fve_m δ N) X), fvp_g_blockMark N X win) : ℝ≥0∞) ≤
      fvz_d_F0 δ ν N win g X := by
  unfold fvz_d_F0; split_ifs
  · exact le_rfl
  · exact_mod_cast hg1 _

lemma fvz_d_F0_le (δ ν : ℝ) (N : ℕ) (win : ℝ × ℝ × ℝ) {g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0}
    (hg1 : ∀ z, g z ≤ 1) (X : Seq) : fvz_d_F0 δ ν N win g X ≤ 1 := by
  unfold fvz_d_F0; split_ifs
  · exact_mod_cast hg1 _
  · exact le_rfl

lemma fvz_d_w_le (δ ν : ℝ) (N : ℕ) (win : ℝ × ℝ × ℝ) {g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0}
    (hg1 : ∀ z, g z ≤ 1) (x : List Sym) : fvz_d_w δ ν N win g x ≤ 1 :=
  iSup₂_le fun X' _ => fvz_d_F0_le δ ν N win hg1 X'

/-- **(a)** The stopped block path with the block mark is controlled by the history
function. -/
theorem fvz_d_a {δ ν : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {N : ℕ} (hN : 1 ≤ N)
    (hm : 1 ≤ fve_m δ N) (win : ℝ × ℝ × ℝ) {g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0} {Lg : ℝ≥0}
    (hg : LipschitzWith Lg g) (hg1 : ∀ z, g z ≤ 1) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) :
    (g (fvt_stop (1 - δ) (fvt_B N X), fvp_g_blockMark N X win) : ℝ≥0∞) ≤
      fvz_d_w δ ν N win g (fve_B_seg (fve_m δ N) X) + ENNReal.ofReal (Lg * (2 / √(N : ℝ))) := by
  have hd : dist ((fvt_stop (1 - δ) (fvt_B N X), fvp_g_blockMark N X win) :
      fvx_E 1 × (ℝ × ℝ × ℝ)) (fvp_Phi δ (fvp_d_gam (fve_m δ N) X), fvp_g_blockMark N X win) ≤
      2 / √(N : ℝ) := by
    rw [fvz_d_dist_fst]; exact fvp_d_stopB_Phi hδ0 hδ1 hN hm hX
  refine (fvz_d_coe_le hg hd).trans ?_
  gcongr
  exact (fvz_d_F0_ge δ ν N win hg1 X).trans (le_iSup₂ (f := fun X' (_ : (∀ k, Y X' k ≠ .flex) ∧
    fve_B_seg (fve_m δ N) X' = fve_B_seg (fve_m δ N) X) => fvz_d_F0 δ ν N win g X') X ⟨hX, rfl⟩)

/-- **(b)** The history function is controlled by the reference observable
`g(Φ_δ(path), block mark)`, up to the path error, or by `1` if the history has many flexible
orders. -/
theorem fvz_d_b {δ ν : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {N : ℕ} (hm : 1 ≤ fve_m δ N)
    {win : ℝ × ℝ × ℝ} (hwin : win.2.1 * N ≤ fve_m δ N) {g : fvx_E 1 × (ℝ × ℝ × ℝ) →ᵇ ℝ≥0}
    {Lg : ℝ≥0} (hg : LipschitzWith Lg g) (hg1 : ∀ z, g z ≤ 1) {X : Seq}
    (hX : ∀ k, Y X k ≠ .flex) :
    fvz_d_w δ ν N win g (fve_B_seg (fve_m δ N) X) ≤
      ENNReal.ofReal ((g (fvp_Phi δ (fvp_d_gam (fve_m δ N) X), fvp_g_blockMark N X win) : ℝ) +
          Lg * ((N : ℝ) ^ ν / √(fve_m δ N : ℝ))) +
        (if fvp_d_Pw (fve_m δ N) ((N : ℝ) ^ ν) X then 0 else 1) := by
  set m := fve_m δ N
  refine iSup₂_le fun X' ⟨hX', hseg⟩ => ?_
  have hagree : ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), X i = X' i :=
    fve_B_seg_eq_iff.1 hseg.symm
  by_cases hP : fvp_d_Pw m ((N : ℝ) ^ ν) X
  · have hP' := fvp_d_Pw_congr hagree hP
    simp only [hP, ite_true, add_zero]
    unfold fvz_d_F0
    rw [ite_eq_left (show fvp_d_Pw (fve_m δ N) ((N : ℝ) ^ ν) X' from hP')]
    have hbm : fvp_g_blockMark N X' win = fvp_g_blockMark N X win :=
      (fvz_d_bm_congr hwin hagree).symm
    have hd : dist ((fvp_Phi δ (fvp_d_gam m X'), fvp_g_blockMark N X' win) :
        fvx_E 1 × (ℝ × ℝ × ℝ)) (fvp_Phi δ (fvp_d_gam m X), fvp_g_blockMark N X win) ≤
        (N : ℝ) ^ ν / √(m : ℝ) := by
      rw [hbm, fvz_d_dist_fst]
      refine ((fvp_d_Phi_lip hδ0.le (by linarith)).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_comm]
      exact fvp_d_gam_close hm (by positivity) hX hX' hagree hP
    refine (fvz_d_coe_le hg hd).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity)]
  · simp only [hP, ite_false]
    exact le_add_left (fvz_d_F0_le δ ν N win hg1 X')

end FV
