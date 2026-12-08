import GMSFK2.Endpoint
import GMSFK2.CornerLocal

/-!
# Regularity assertions of `prop-interval-local` and `prop-corner-local`

This file proves assertion 3 of `prop-interval-local` (`item-interval-reg`) and assertion 3 of
`prop-corner-local` (`item-corner-reg`) of Gwynne–Sun, *Scaling limits for the critical
Fortuin–Kasteleyn model on a random planar map II*, together with the tightness statement
`eqn-olP-reg` on which both rest.

## Main results

* `cr_tight` — for `C > 1`, `q > 0` there are `A > 0`, `N` with
  `P(E_n^{h,c} ∩ {∃ j ≤ n, |X(1,j)| > A√n}) ≤ q · P(E_n^{h,c})` for `n ≥ N`,
  `(h,c) ∈ [√n/C, C√n]²` (product form; no parity hypothesis is needed).
* `interval_local_reg` — `item-interval-reg`.
* `corner_local_reg` — `item-corner-reg`.

## Route

`cr_tight` is proved without the exponent `κ`: on `E_n^{h,c}` the time `K` lies in the box of
`prop_no_order_endpoint`; after `K` the forward supremum is controlled by `no_order_reg`; before
`K`, `prop_endpoint_realization` + `ep_cover` give `P(E | A_K(x) ∩ I) ≲ 1/(δ² n)`, compared with
the lower bound `no_order_lower_cond'`; the event `{sup_{j ≤ n} |X(1,j)| > a√n} ∩ {I > n}` is
controlled through the Brownian-meander weak limit `no_order_conv_ML` using a clamped Lipschitz
test function (`cr_meander_tight`).

The interval statement uses the last-renewal decomposition of `CornerLocal`, translation by
`shiftBy (−(m+1))`, and the inequality `|X(−j,−1)| ≤ |X(−m,−j−1)| + |X(−m,−1)|`.
The corner statement sums the interval statement over `{J = j}` via `corner_to_interval`.

## Deviations from the paper (documented fixes)

* **Gap near the axes.** The paper applies `eqn-olP-reg` to counts `h' ∈ [h − r, h + r]` with
  `r ≤ C(h ∧ c)`, which can lie near the axes, outside the range where the tightness statement
  holds. We repair this by splitting: for `r ≤ √n/(2C)` the counts stay in a box and
  `cr_tight` applies; for larger `r` we use meander tightness against the lower bound
  `P(Q_m) ≳ P(I > m)` (`cl_Q_ge`).
* **Generalised interval statement.** The corner argument needs `Ē_{n',k'}` with
  `k' = B r²`, possibly `> n'/2`; so the core statement `cr_interval_gen` is proved under
  `n ≤ D (n − k)` for any fixed `D ≥ 1` (the paper's `k ≤ n/2` is `D = 2`). The comparison
  `P(Ē') ≲ P(E)` is proved directly (`cr_olE_le_cornerE`) since `interval_local_upper` requires
  `2k ≤ n`.
* **Hypotheses dropped.** `interval_local_reg` does not need the paper's `k ≥ 1`, `r ≤ C(h∧c)`,
  `h, c ≥ n^{ξ/2}`; it assumes only `2k ≤ n`, `r ≥ 1` and `(h,c) ∈ [√n/C, C√n]²`.
  `corner_local_reg` takes all of `n,k,r,h,c ≥ m_*`, `k ≤ n`, `C^{-1}k ≤ r² ≤ Ck`,
  `r ≤ C(h∧c)`, `(h,c) ∈ [√n/C, C√n]²`. Window lengths `|X(−j,−1)|` are reduced-word lengths
  (`(window X (-j) (-1)).length`).

## Premises

No new `Imported` premises are introduced. The theorems use the premises already required by
`prop_no_order_endpoint` / `no_order_lower_cond'` / `cl_Q_ge` (`SheffieldCoupling`, `LevelCross`,
`HitJointLaw`, `NormalAttraction`, `DoneyLLT`, `Shimura43`, `Shimura2`, `BMSupport`,
`MeanderUniform`, `MinCDFCont`, `MeanderLimit`, `MeanderSupport`, `MeanderMinNoAtom`,
`MeanderQuadSM`, `CorrBMExists`, `ReflectionMarkov`, `CorrBMDecomp`, `IndepTimeEval`,
`StrongMarkovHit`, `GamblersRuin`, `WedgeExit`, `QuadSurvivalLower`), and `corner_local_reg`
additionally `RenewalTauberian` (via `corner_to_interval`).

## Compilation

Imports only `GMSFK2.Endpoint` and `GMSFK2.CornerLocal`; a few lemmas of `LocalConv` are
copied here with the `cr_` prefix so that the file compiles with
`lake env lean GMSFK2/CornerReg.lean`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace GMS
namespace FK2

open PS XA FS AO
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### Reduced-word lengths under concatenation -/

lemma cr_fill_len (r : Reduced) (o : Demand) : (r.fill o).length ≤ r.length + 1 := by
  unfold Reduced.fill Reduced.length
  rcases h : extractLast o.fills r.burgers with _ | ⟨y, s'⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · have := GMS.extractLast_length o.fills r.burgers h
    simp only; omega

lemma cr_fill_ord (r : Reduced) (o : Demand) :
    r.orders.length + 1 + (r.fill o).burgers.length ≤ (r.fill o).orders.length + r.burgers.length := by
  unfold Reduced.fill
  rcases h : extractLast o.fills r.burgers with _ | ⟨y, s'⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · have := GMS.extractLast_length o.fills r.burgers h
    simp only; omega

lemma cr_fold_len (l : List Demand) : ∀ r : Reduced,
    (l.foldl Reduced.fill r).length ≤ r.length + l.length := by
  induction l with
  | nil => intro r; simp
  | cons o l ih =>
    intro r
    simp only [List.foldl_cons, List.length_cons]
    have := ih (r.fill o)
    have := cr_fill_len r o
    omega

lemma cr_fold_ord (l : List Demand) : ∀ r : Reduced,
    r.orders.length + l.length + (l.foldl Reduced.fill r).burgers.length ≤
      (l.foldl Reduced.fill r).orders.length + r.burgers.length := by
  induction l with
  | nil => intro r; simp
  | cons o l ih =>
    intro r
    simp only [List.foldl_cons, List.length_cons]
    have := ih (r.fill o)
    have := cr_fill_ord r o
    omega

/-- `|r t| ≤ |r| + |t|`. -/
lemma cr_concat_le (r t : Reduced) : (concatR r t).length ≤ r.length + t.length := by
  have := cr_fold_len t.orders r
  unfold concatR Reduced.length at *
  simp only [List.length_append] at *
  omega

/-- `|t| ≤ |r| + |r t|`. -/
lemma cr_right_le (r t : Reduced) : t.length ≤ r.length + (concatR r t).length := by
  have := cr_fold_ord t.orders r
  unfold concatR Reduced.length at *
  simp only [List.length_append] at *
  omega

/-- `|X(1,j)| ≤ |X(1,K)| + |X(K+1,j)|`. -/
lemma cr_win_split_le (X : Seq) {K j : ℕ} (hKj : K ≤ j) :
    (window X 1 j).length ≤ (window X 1 K).length + (window X ((K : ℤ) + 1) j).length := by
  rw [window_concatR X (a := 1) (c := (K : ℤ)) (t := (j : ℤ)) (by omega) (by omega)]
  exact cr_concat_le _ _

/-- `|X(−j,−1)| ≤ |X(−m,−j−1)| + |X(−m,−1)|` for `j ≤ m`. -/
lemma cr_back_le (X : Seq) {j m : ℕ} (hjm : j ≤ m) :
    (window X (-(j : ℤ)) (-1)).length ≤
      (window X (-(m : ℤ)) (-(j : ℤ) - 1)).length + (window X (-(m : ℤ)) (-1)).length := by
  have := window_concatR X (a := -(m : ℤ)) (c := -(j : ℤ) - 1) (t := -1) (by omega) (by omega)
  rw [show -(j : ℤ) - 1 + 1 = -(j : ℤ) by ring] at this
  rw [this]
  exact cr_right_le _ _

/-! ### Copies of discrete-path facts from `LocalConv.lean` (not a built module) -/

open BML in
/-- `Zⁿ|_{[0,1]}` in forward time (= `lcv_Zn`). -/
def cr_Zn (n : ℕ) (X : Seq) : PathU := ep_fwd (negHalf (refl (ZnPath n X 1)))

open BML in
lemma cr_Zn_apply {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (s : Set.Icc (0 : ℝ) 1) :
    cr_Zn n X s = (√(n : ℝ))⁻¹ • linInterp (Dint X) (n * (s : ℝ)) := by
  show negHalf (refl (ZnPath n X 1)) (lcPt s) = _
  rw [negHalf_apply, refl_apply, ZnPath_apply n hn X hX 1]
  congr 3
  show (-(rhoN (lcPt s) : ℝ)) = s
  rw [coe_rhoN, coe_lcPt s.2.1 s.2.2, min_eq_left (by linarith [s.2.1]), neg_neg]

lemma cr_dint {n : ℕ} {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n) (hn : 1 ≤ n)
    {j : ℕ} (hj : j ≤ n) (b : Burger) :
    crd b (Dint X (j : ℤ)) = cB (window X 1 j) b := by
  rw [KR.crd_Dint]
  exact Dm_boundsO hX b j (noOrd_mono X hj (hI n hn le_rfl))

lemma cr_dint_eq {n : ℕ} {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n) (hn : 1 ≤ n)
    {j : ℕ} (hj : j ≤ n) :
    Dint X (j : ℤ) = ((cB (window X 1 j) .H : ℝ), (cB (window X 1 j) .C : ℝ)) := by
  ext
  · exact cr_dint hX hI hn hj .H
  · exact cr_dint hX hI hn hj .C

/-- The no-flex event (= `lcv_NF`). -/
def cr_NF : Set Seq := {X | ∀ k, Y X k ≠ .flex}

lemma cr_NF_ae (p : unitInterval) : (mu p) cr_NFᶜ = 0 := by
  have := ae_noflex p
  rw [ae_iff] at this
  simpa [cr_NF, compl_ofPred] using this

lemma cr_Igt_eq (n : ℕ) : Igt n = {X : Seq | (n : ℕ∞) < Itime X} := by
  ext X
  simp only [Set.mem_ofPred_eq, lt_Itime_iff]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := window_len_le X 1 ((0 : ℕ) : ℤ)
      have h0 : ((((0 : ℕ) : ℤ) - 1 + 1).toNat) = 0 := by omega
      unfold Reduced.length at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    · exact h n hn le_rfl
  · intro h i _ hi
    exact noOrd_mono X hi h

lemma cr_Igt_eq' (n : ℕ) : Igt n = {X : Seq | (window X 1 n).orders = []} := by
  rw [cr_Igt_eq]; ext X; exact lt_Itime_iff X n

/-! ### Word lengths and the path `Zⁿ` -/

/-- `{∃ j ≤ n, |X(1,j)| > s}`. -/
def cr_S (n : ℕ) (s : ℝ) : Set Seq := {X | ∃ j, j ≤ n ∧ s < ((window X 1 j).length : ℝ)}

lemma cr_len_noOrd (w : Reduced) (h : w.orders = []) : w.length = cB w .H + cB w .C := by
  unfold Reduced.length; rw [h, burgers_length_eq]; simp

open BML in
/-- On `{I > n}` without flexible orders, `|X(1,j)| ≤ 2 √n ‖negHalf (refl (ZnPath n X 1))‖`. -/
lemma cr_len_le_norm {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (hI : X ∈ Igt n)
    {j : ℕ} (hj : j ≤ n) :
    ((window X 1 j).length : ℝ) ≤ 2 * √(n : ℝ) * ‖negHalf (refl (ZnPath n X 1))‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hjn : (j : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
  set s : Set.Icc (0 : ℝ) 1 := at01 ((j : ℝ) / n)
  have hsv : (s : ℝ) = (j : ℝ) / n := at01_val hj0 hjn
  have e1 := cr_Zn_apply hn hX s
  have e2 : (n : ℝ) * (s : ℝ) = ((j : ℤ) : ℝ) := by rw [hsv]; push_cast; field_simp
  rw [e2, show linInterp (Dint X) ((j : ℤ) : ℝ) = Dint X j by simp [linInterp],
    cr_dint_eq hX hI hn hj] at e1
  have hle : ‖cr_Zn n X s‖ ≤ ‖negHalf (refl (ZnPath n X 1))‖ :=
    ContinuousMap.norm_coe_le_norm _ _
  rw [e1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs] at hle
  have hmax : ‖(((cB (window X 1 j) .H : ℕ) : ℝ), ((cB (window X 1 j) .C : ℕ) : ℝ))‖ =
      max ((cB (window X 1 j) .H : ℕ) : ℝ) ((cB (window X 1 j) .C : ℕ) : ℝ) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hmax] at hle
  have hle' : max ((cB (window X 1 j) .H : ℕ) : ℝ) ((cB (window X 1 j) .C : ℕ) : ℝ) ≤
      √(n : ℝ) * ‖negHalf (refl (ZnPath n X 1))‖ := by
    rw [inv_mul_le_iff₀ hs] at hle; exact hle
  rw [cr_len_noOrd _ (noOrd_mono X hj (hI n hn le_rfl))]
  push_cast
  have := le_max_left ((cB (window X 1 j) .H : ℕ) : ℝ) ((cB (window X 1 j) .C : ℕ) : ℝ)
  have := le_max_right ((cB (window X 1 j) .H : ℕ) : ℝ) ((cB (window X 1 j) .C : ℕ) : ℝ)
  linarith

/-! ### Tightness of the meander: `P(∃ j ≤ n, |X(1,j)| > a√n | I > n) → 0` uniformly -/

/-- The clamp `γ ↦ min 1 (max 0 (‖γ‖ − a))`. -/
def cr_F (a : ℝ) : PathT →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun γ => min 1 (max 0 (‖γ‖ - a)), by fun_prop⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [min_le_left (1 : ℝ) (max 0 (‖x‖ - a)),
        min_le_left (1 : ℝ) (max 0 (‖y‖ - a)),
        le_min (zero_le_one' ℝ) (le_max_left (0 : ℝ) (‖x‖ - a)),
        le_min (zero_le_one' ℝ) (le_max_left (0 : ℝ) (‖y‖ - a))])

lemma cr_F_apply (a : ℝ) (γ : PathT) : cr_F a γ = min 1 (max 0 (‖γ‖ - a)) := rfl

lemma cr_F_lip (a : ℝ) : LipschitzWith 1 (cr_F a) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [cr_F_apply, cr_F_apply, Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 (‖x‖ - a)) 1 (max 0 (‖y‖ - a))
  have h2 := abs_max_sub_max_le_max (0 : ℝ) (‖x‖ - a) 0 (‖y‖ - a)
  have h3 := abs_norm_sub_norm_le x y
  simp only [sub_self, abs_zero, sub_sub_sub_cancel_right] at h1 h2
  refine h1.trans (max_le (norm_nonneg _) (h2.trans (max_le (norm_nonneg _) h3)))

lemma cr_F_nonneg (a : ℝ) (γ : PathT) : 0 ≤ cr_F a γ := by
  rw [cr_F_apply]; exact le_min zero_le_one (le_max_left _ _)

lemma cr_F_le_ind (a : ℝ) (γ : PathT) :
    cr_F a γ ≤ ({γ : PathT | a < ‖γ‖}.indicator 1) γ := by
  rw [cr_F_apply]
  by_cases h : a < ‖γ‖
  · rw [Set.indicator_of_mem (show γ ∈ {γ : PathT | a < ‖γ‖} from h), Pi.one_apply]
    exact min_le_left _ _
  · rw [Set.indicator_of_notMem (show γ ∉ {γ : PathT | a < ‖γ‖} from h)]
    push Not at h
    rw [max_eq_left (by linarith)]; exact min_le_right _ _

lemma cr_F_eq_one {a : ℝ} {γ : PathT} (h : a + 1 ≤ ‖γ‖) : cr_F a γ = 1 := by
  rw [cr_F_apply, max_eq_right (by linarith), min_eq_left (by linarith)]

section Meander

variable (hSC : Imported.SheffieldCoupling)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hSC hp0 hp1 in
/-- **Tightness of `Zⁿ` given `{I > n}`** (from the weak limit `no_order_conv_ML`, GMS Thm A.1):
for `η > 0` there are `a > 0`, `N` with `P(I > n, ∃ j ≤ n, |X(1,j)| > a√n) ≤ η P(I > n)`
for `n ≥ N`. -/
theorem cr_meander_tight (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (ML : Imported.MeanderLimit) (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      mu p (Igt n ∩ cr_S n (a * √(n : ℝ))) ≤ ENNReal.ofReal η * mu p (Igt n) := by
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hMp, -, hconv⟩ :=
    no_order_conv_ML (P' := Cc.P) Shi Shi2 Sup MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp1
  have := hMp
  -- the level `k`
  set s : ℕ → Set PathT := fun k => {γ | (k : ℝ) < ‖γ‖} with hs
  have hsm : ∀ k, MeasurableSet (s k) := fun k =>
    measurableSet_lt measurable_const continuous_norm.measurable
  have hanti : Antitone s := by
    intro i j hij γ hγ
    simp only [hs, Set.mem_ofPred_eq] at hγ ⊢
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hinter : (⋂ k, s k) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun γ hγ => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖γ‖
    have := Set.mem_iInter.1 hγ k
    simp only [hs, Set.mem_ofPred_eq] at this
    linarith
  have hT := tendsto_measure_iInter_atTop (μ := Mhat) (fun k => (hsm k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hT
  obtain ⟨k, hk⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hη)))).exists
  simp only [Function.comp] at hk
  -- the integral of the clamp
  have hFint : ∫ γ, cr_F k γ ∂Mhat < η := by
    have hle : ∫ γ, cr_F k γ ∂Mhat ≤ ∫ γ, (s k).indicator (1 : PathT → ℝ) γ ∂Mhat :=
      integral_mono ((cr_F k).integrable Mhat) ((integrable_const 1).indicator (hsm k))
        (fun γ => cr_F_le_ind k γ)
    rw [integral_indicator_one (hsm k)] at hle
    have : Mhat.real (s k) < η / 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hk |>.trans_le
        (by rw [ENNReal.toReal_ofReal (by positivity)])
    linarith
  obtain ⟨N, hN⟩ :=
    ((hconv (cr_F k) (cr_F_lip k)).eventually (gt_mem_nhds hFint)).exists_forall_of_atTop
  refine ⟨2 * ((k : ℝ) + 1), by positivity, max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hrat := hN n hnN
  rw [← cr_Igt_eq'] at hrat
  set γn : Seq → PathT := fun X => negHalf (refl (ZnPath n X 1)) with hγn
  have hγm : Measurable γn := measurable_negZnR n
  set T : Set Seq := {X | (k : ℝ) + 1 ≤ ‖γn X‖} with hTdef
  have hTm : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_norm.measurable.comp hγm)
  have hI := measurableSet_Igt n
  have hIpos : 0 < (mu p (Igt n)).toReal :=
    ENNReal.toReal_pos (kq_Igt_pos p n).ne' (measure_ne_top _ _)
  -- `P(I ∩ T) ≤ ∫_I F(γ_n)`
  have hlow : (mu p).real (T ∩ Igt n) ≤ ∫ X in Igt n, cr_F k (γn X) ∂(mu p) := by
    have hint : Integrable (fun X => cr_F k (γn X)) ((mu p).restrict (Igt n)) := by
      refine Integrable.of_bound (C := 1)
        ((cr_F k).continuous.measurable.comp hγm).aestronglyMeasurable
        (Eventually.of_forall fun X => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (cr_F_nonneg _ _), cr_F_apply]; exact min_le_left _ _
    have h1 : ∫ X in Igt n, T.indicator (1 : Seq → ℝ) X ∂(mu p) ≤
        ∫ X in Igt n, cr_F k (γn X) ∂(mu p) := by
      refine integral_mono ((integrable_const 1).indicator hTm) hint fun X => ?_
      by_cases hX : X ∈ T
      · rw [Set.indicator_of_mem hX, cr_F_eq_one hX, Pi.one_apply]
      · rw [Set.indicator_of_notMem hX]; exact cr_F_nonneg _ _
    rw [integral_indicator_one hTm, measureReal_restrict_apply hTm] at h1
    exact h1
  have hlt : (mu p).real (T ∩ Igt n) ≤ η * (mu p (Igt n)).toReal := by
    have := hlow.trans (le_of_lt ((div_lt_iff₀ hIpos).1 hrat))
    linarith
  have hsub : Igt n ∩ cr_S n (2 * ((k : ℝ) + 1) * √(n : ℝ)) ⊆ (T ∩ Igt n) ∪ cr_NFᶜ := by
    rintro X ⟨hXI, j, hj, hjl⟩
    by_cases hF : X ∈ cr_NF
    · left
      refine ⟨?_, hXI⟩
      have h1 := cr_len_le_norm hn1 hF hXI hj
      have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
      show (k : ℝ) + 1 ≤ ‖negHalf (refl (ZnPath n X 1))‖
      by_contra hc
      push Not at hc
      have : 2 * √(n : ℝ) * ‖negHalf (refl (ZnPath n X 1))‖ ≤ 2 * ((k : ℝ) + 1) * √(n : ℝ) := by
        nlinarith
      linarith
    · right; exact hF
  calc mu p (Igt n ∩ cr_S n (2 * ((k : ℝ) + 1) * √(n : ℝ)))
      ≤ mu p (T ∩ Igt n) := by
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [cr_NF_ae p, add_zero]
    _ = ENNReal.ofReal ((mu p).real (T ∩ Igt n)) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (η * (mu p (Igt n)).toReal) := ENNReal.ofReal_le_ofReal hlt
    _ = ENNReal.ofReal η * mu p (Igt n) := by
        rw [ENNReal.ofReal_mul hη.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Meander

/-! ### Sums over realizations of `X_1 … X_K` (copies from `LocalConv.lean`) -/

/-- `AK` restricted to nonempty realizations (= `lcv_AKp`). -/
def cr_AKp (n m : ℕ) (x : List Sym) : Set Seq := {X | 0 < x.length ∧ X ∈ AK n m x}

lemma cr_AKp_meas (n m : ℕ) (x : List Sym) : MeasurableSet (cr_AKp n m x) := by
  by_cases hx : 0 < x.length
  · have : cr_AKp n m x = AK n m x := by ext X; simp [cr_AKp, hx]
    rw [this]; exact measurableSet_AK hx
  · have : cr_AKp n m x = ∅ := by ext X; simp [cr_AKp, hx]
    rw [this]; exact MeasurableSet.empty

lemma cr_AKp_disj (n m : ℕ) : Pairwise (Function.onFun Disjoint (cr_AKp n m)) := by
  intro x y hxy
  exact Set.disjoint_left.2 fun X hx hy => hxy (AK_disj hx.2 hy.2)

lemma cr_mem_AK_pref (X : Seq) (n m : ℕ) : X ∈ AK n m (pref X (KH X n m)) :=
  ⟨by rw [pref_length], mem_Cyl_pref X _⟩

lemma cr_measure_sum (μ : Measure Seq) (n m : ℕ) {T : Set Seq} (hT : MeasurableSet T) :
    ∑' x, μ (T ∩ cr_AKp n m x) ≤ μ T := by
  rw [← measure_iUnion (fun x y hxy => Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    (cr_AKp_disj n m hxy)) (fun x => hT.inter (cr_AKp_meas n m x))]
  exact measure_mono (Set.iUnion_subset fun x => Set.inter_subset_left)

lemma cr_win_AK {n m : ℕ} {x : List Sym} {X X' : Seq} (hX : X ∈ AK n m x) (hX' : X' ∈ AK n m x)
    {j : ℕ} (hj : j ≤ x.length) : window X 1 j = window X' 1 j := by
  apply window_congr_Icc
  intro i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
  have hk : k < x.length := by omega
  rw [hX.2 k hk, hX'.2 k hk]

lemma cr_meas_cond (P : Prop) {S : Set Seq} (hS : MeasurableSet S) :
    MeasurableSet {X | P ∧ X ∈ S} := by
  by_cases hP : P
  · have : {X | P ∧ X ∈ S} = S := by ext X; simp [hP]
    rw [this]; exact hS
  · have : {X | P ∧ X ∈ S} = ∅ := by ext X; simp [hP]
    rw [this]; exact MeasurableSet.empty

lemma cr_hGA {n h c : ℕ} {δ A : ℝ} (hsmall : A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 < n) :
    LocalEvent n h c ∩ ep_U n δ A h c ⊆ LocalEvent n h c ∩
      ⋃ x ∈ {x | InU n δ A h c x.length (frkc x)}, cr_AKp n (mh δ h) x := by
  rintro X ⟨hE, hK1, hK2, hQ⟩
  have hA := cr_mem_AK_pref X n (mh δ h)
  refine ⟨hE, Set.mem_iUnion₂.2 ⟨pref X (KH X n (mh δ h)), ?_, ?_, hA⟩⟩
  · show InU n δ A h c (pref X (KH X n (mh δ h))).length (frkc (pref X (KH X n (mh δ h))))
    rw [pref_length, ← ep_QH_AK hA]
    exact ⟨hK1, hK2, by linarith [(abs_le.1 hQ).1], by linarith [(abs_le.1 hQ).2]⟩
  · rw [pref_length]
    have : (0 : ℝ) < KH X n (mh δ h) := by linarith
    exact_mod_cast this

lemma cr_hFS (p : unitInterval) {n m : ℕ} {E : Set Seq} (hEm : MeasurableSet E)
    {x : List Sym} (hx : 0 < x.length) {R θ : ℝ} (hθ : 0 ≤ θ)
    (h : mu p (AK n m x ∩ E) ≠ 0 →
      1 - θ ≤ ((mu p)[FSupEv n x.length R | AK n m x ∩ E]).toReal) :
    mu p ((E ∩ AK n m x) \ FSupEv n x.length R) ≤ ENNReal.ofReal θ * mu p (E ∩ AK n m x) := by
  have hT : MeasurableSet (AK n m x ∩ E) := (measurableSet_AK hx).inter hEm
  have hS : MeasurableSet (FSupEv n x.length R) := (depOn_FSupEv n x.length R).measurableSet
  rw [Set.inter_comm E]
  by_cases h0 : mu p (AK n m x ∩ E) = 0
  · rw [h0, mul_zero]; exact (measure_mono Set.sdiff_subset).trans h0.le
  have h1 := h h0
  rw [cond_apply hT, ENNReal.toReal_mul, ENNReal.toReal_inv] at h1
  have ht : 0 < (mu p (AK n m x ∩ E)).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have h2 : (1 - θ) * (mu p (AK n m x ∩ E)).toReal ≤
      (mu p (AK n m x ∩ E ∩ FSupEv n x.length R)).toReal := by
    rw [inv_mul_eq_div, le_div_iff₀ ht] at h1; linarith
  have h3 : (mu p (AK n m x ∩ E ∩ FSupEv n x.length R)).toReal +
      (mu p ((AK n m x ∩ E) \ FSupEv n x.length R)).toReal = (mu p (AK n m x ∩ E)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_sdiff₀ _ hS.nullMeasurableSet]
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hθ]
  linarith

lemma cr_ER_le {a₀ : ℝ} (ha₀ : 0 < a₀) (k1 : ℤ) (k2 : ℕ) : ep_ER a₀ k1 k2 ≤ 1 + 2 / a₀ ^ 2 := by
  have hq : ∀ a b : ℕ, (3 / 4 : ℝ) ^ a * (3 / 4) ^ b ≤ 1 := fun a b =>
    mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hc : 0 ≤ 1 + 2 / a₀ ^ 2 := by positivity
  rcases le_or_gt 0 k1 with h | h
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (ep_maj_pos ha₀ a k2).1.trans
      ((mul_le_mul_of_nonneg_left (hq a k2) hc).trans (le_of_eq (mul_one _)))
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, k1 = -((a : ℤ) + 1) := ⟨(-k1 - 1).toNat, by omega⟩
    subst ha
    exact (ep_maj_neg ha₀ a k2).1.trans
      ((mul_le_mul_of_nonneg_left (hq a k2) hc).trans (le_of_eq (mul_one _)))

/-- From a conditional bound to a product bound. -/
lemma cr_wt (p : unitInterval) {n m : ℕ} {E : Set Seq} (hEI : E ⊆ Igt n) {x : List Sym}
    (hx : 0 < x.length) {W : ℝ} (hW : ((mu p)[E | AK n m x ∩ Igt n]).toReal ≤ W) :
    mu p (E ∩ AK n m x) ≤ ENNReal.ofReal W * mu p (AK n m x ∩ Igt n) := by
  have hT : MeasurableSet (AK n m x ∩ Igt n) := (measurableSet_AK hx).inter (measurableSet_Igt n)
  have hs : AK n m x ∩ Igt n ∩ E = E ∩ AK n m x := by
    ext X; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, hEI h1⟩, h1⟩
  by_cases h0 : mu p (AK n m x ∩ Igt n) = 0
  · have : mu p (E ∩ AK n m x) = 0 :=
      le_antisymm ((measure_mono (show E ∩ AK n m x ⊆ AK n m x ∩ Igt n from
        fun X hX => ⟨hX.2, hEI hX.1⟩)).trans h0.le) bot_le
    rw [this]; exact bot_le
  have hc : (mu p)[E | AK n m x ∩ Igt n] ≤ ENNReal.ofReal W := by
    rw [cond_apply hT, hs] at hW ⊢
    have hne : (mu p (AK n m x ∩ Igt n))⁻¹ * mu p (E ∩ AK n m x) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h0) (measure_ne_top _ _)
    exact (ENNReal.le_ofReal_iff_toReal_le hne (ENNReal.toReal_nonneg.trans hW)).2 hW
  rw [cond_apply hT, hs] at hc
  calc mu p (E ∩ AK n m x)
      = mu p (AK n m x ∩ Igt n) * ((mu p (AK n m x ∩ Igt n))⁻¹ * mu p (E ∩ AK n m x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
    _ ≤ mu p (AK n m x ∩ Igt n) * ENNReal.ofReal W := by gcongr
    _ = _ := mul_comm _ _

/-- From a product bound to the conditional form. -/
lemma cr_cond_of (p : unitInterval) {E S : Set Seq} (hEm : MeasurableSet E) (hE0 : mu p E ≠ 0)
    {q : ℝ} (hq : 0 ≤ q) (h : mu p (E ∩ S) ≤ ENNReal.ofReal q * mu p E) :
    1 - q ≤ ((mu p)[Sᶜ | E]).toReal := by
  have he : 0 < (mu p E).toReal := ENNReal.toReal_pos hE0 (measure_ne_top _ _)
  have h1 : (mu p (E ∩ S)).toReal ≤ q * (mu p E).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at this
  have h2 : (mu p E).toReal ≤ (mu p (E ∩ S)).toReal + (mu p (E \ S)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_le_inter_add_sdiff _ _ _)
  rw [cond_apply hEm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← Set.sdiff_eq, inv_mul_eq_div,
    le_div_iff₀ he]
  linarith

/-! ### Backward words and translation -/

/-- `{∃ j ≤ m, |X(−j,−1)| > s}`. -/
def cr_bB (m : ℕ) (s : ℝ) : Set Seq :=
  {X | ∃ j, j ≤ m ∧ s < ((window X (-(j : ℤ)) (-1)).length : ℝ)}

/-- The bad event of `item-interval-reg`: `sup_{j ≤ P̄_{n,k}} |X(−j,−1)| > s`. -/
def cr_BI (n k : ℕ) (s : ℝ) : Set Seq :=
  {X | ∃ j, j ≤ olP X n k ∧ s < ((window X (-(j : ℤ)) (-1)).length : ℝ)}

lemma cr_depOn_bB (m : ℕ) (s : ℝ) : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (cr_bB m s) := by
  intro X X' hXX
  simp only [cr_bB, Set.mem_ofPred_eq]
  exact exists_congr fun j => and_congr_right fun hj => by rw [cl_win_congr hXX hj]

lemma cr_depOn_Qb (r h c m : ℕ) (s : ℝ) :
    DepOn (Finset.Icc (-(m : ℤ)) (-1)) (clQ r h c m ∩ cr_bB m s) := fun X X' hXX => by
  simp only [Set.mem_inter_iff]
  rw [cl_depOn_clQ r h c m X X' hXX, cr_depOn_bB m s X X' hXX]

lemma cr_S_mono {m : ℕ} {s s' : ℝ} (h : s' ≤ s) : cr_S m s ⊆ cr_S m s' := by
  rintro X ⟨j, hj, hl⟩; exact ⟨j, hj, lt_of_le_of_lt h hl⟩

lemma cr_mu_shift (p : unitInterval) (m : ℕ) (T : Set Seq) :
    mu p (shiftBy (-((m : ℤ) + 1)) ⁻¹' T) = mu p T := by
  have hmp : MeasurePreserving (shiftEquiv (-((m : ℤ) + 1))) (mu p) (mu p) :=
    Sheffield.Proved.VC.mp_shiftBy p _
  exact hmp.measure_preimage_equiv T

/-- Translation `X ↦ X_{· − m − 1}`: a backward excursion of `X(−·,−1)` above `s` forces a forward
excursion of `X(1,·)` (for the translate) above `s/2`. -/
lemma cr_shift_incl (r h c m : ℕ) (s : ℝ) :
    clQ r h c m ∩ cr_bB m s ⊆ shiftBy (-((m : ℤ) + 1)) ⁻¹'
      {Y | clCnt r h c (window Y 1 m) ∧ Y ∈ cr_S m (s / 2)} := by
  rintro X ⟨hQ, j, hj, hjl⟩
  have hw : ∀ i : ℕ, window (shiftBy (-((m : ℤ) + 1)) X) 1 i =
      window X (-(m : ℤ)) ((i : ℤ) - m - 1) := by
    intro i; rw [window_shiftBy]; congr 1 <;> ring
  refine ⟨?_, ?_⟩
  · show clCnt r h c (window (shiftBy (-((m : ℤ) + 1)) X) 1 m)
    rw [hw m, show (m : ℤ) - m - 1 = -1 by ring]; exact hQ
  · have h1 := cr_back_le X hj
    have h1' : ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤
        (window X (-(m : ℤ)) (-(j : ℤ) - 1)).length + (window X (-(m : ℤ)) (-1)).length := by
      exact_mod_cast h1
    by_cases hc : s / 2 < ((window X (-(m : ℤ)) (-1)).length : ℝ)
    · refine ⟨m, le_rfl, ?_⟩
      rw [hw m, show (m : ℤ) - m - 1 = -1 by ring]; exact hc
    · push Not at hc
      refine ⟨m - j, by omega, ?_⟩
      rw [hw (m - j), show (((m - j : ℕ) : ℤ) - m - 1) = -(j : ℤ) - 1 by omega]
      linarith

lemma cr_cnt_Igt {r h c m : ℕ} {Y : Seq} (hY : clCnt r h c (window Y 1 m)) : Y ∈ Igt m := by
  rw [cr_Igt_eq']; exact hY.1

lemma cr_clQ_mono (p : unitInterval) {r r' h c m : ℕ} (hr : r ≤ r') :
    mu p (clQ r h c m) ≤ mu p (clQ r' h c m) := by
  refine measure_mono fun X ⟨h0, hH, hC⟩ => ⟨h0, ?_, ?_⟩
  · have : (r : ℤ) ≤ r' := by exact_mod_cast hr
    linarith
  · have : (r : ℤ) ≤ r' := by exact_mod_cast hr
    linarith

lemma cr_sqrt_le (D : ℝ) (hD : 1 ≤ D) {n m : ℕ} (h : (n : ℝ) ≤ D * m) :
    √(n : ℝ) ≤ D * √(m : ℝ) := by
  have hD0 : 0 ≤ D := by linarith
  rw [show D * √(m : ℝ) = √(D ^ 2 * m) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hD0]]
  refine Real.sqrt_le_sqrt ?_
  have : D * (m : ℝ) ≤ D ^ 2 * m := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  linarith

/-! ### The tightness statement behind `eqn-olP-reg` -/

section Tight

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
  (hDoney : Imported.DoneyLLT) (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
  (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit)
  (MS : Imported.MeanderSupport)
  (MMA : Imported.MeanderMinNoAtom) (MQ : Imported.MeanderQuadSM) (CBE : Imported.CorrBMExists)
  (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
  (hIE : Imported.IndepTimeEval) (hSM : Imported.StrongMarkovHit) (hGR : Imported.GamblersRuin)
  (hW : Imported.WedgeExit) (hQ : Imported.QuadSurvivalLower)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 in
/-- **Tightness of `X(1,·)` given `E_n^{h,c}`** (product form, no parity needed): for `C > 1`,
`q > 0` there are `A > 0`, `N` such that for `n ≥ N` and `(h,c) ∈ [√n/C, C√n]²`,
`P(E_n^{h,c}, ∃ j ≤ n, |X(1,j)| > A√n) ≤ q P(E_n^{h,c})`. -/
theorem cr_tight (C : ℝ) (hC : 1 < C) (q : ℝ) (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h c : ℕ,
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      mu p (LocalEvent n h c ∩ cr_S n (A * √(n : ℝ))) ≤
        ENNReal.ofReal q * mu p (LocalEvent n h c) := by
  have hC0 : 0 < C := by linarith
  set θ : ℝ := min (q / 3) (1 / 2) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθq : θ ≤ q / 3 := min_le_left _ _
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨A₀, hA1, δs1, hδs1, hEP⟩ := prop_no_order_endpoint hSC hLC hHJ hNA hDoney Shi Shi2 Sup
    MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 hC (q := θ) hθ0
  have hA0 : 0 < A₀ := by linarith
  obtain ⟨δs2, hδs2, B, hB0, hreg⟩ :=
    no_order_reg hSC hLC hHJ hNA hDoney hp0 hp1 C hC A₀ hA0 θ hθ0 hθ1
  obtain ⟨KE, a0E, hKE, ha0E, hER⟩ := prop_endpoint_realization hSC hLC hHJ hNA hDoney hp0 hp1
    Sup C hC (1 / (2 * C)) (by positivity)
  obtain ⟨c0, hc0, n0L, hlow⟩ :=
    no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 Sup MU MC ML MS C hC
  set δ : ℝ := min (min δs1 δs2) (min (1 / 4) (1 / (2 * A₀ * C ^ 2))) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min hδs1 hδs2) (lt_min (by norm_num) (by positivity))
  have hδ1 : δ ≤ δs1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δs2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ4 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδA : δ ≤ 1 / (2 * A₀ * C ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hAδC : A₀ * δ * C ^ 2 ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδA
    nlinarith
  have hC2 : 1 < C ^ 2 := by nlinarith
  obtain ⟨N1, hN1⟩ := hEP δ hδ0 hδ1
  obtain ⟨NE, hNE⟩ := hER δ hδ0 hδ4
  set cM : ℝ := 1 + 2 / a0E ^ 2 with hcM
  set G : ℝ := KE * cM / (δ ^ 2 * c0) with hGdef
  have hG : 0 ≤ G := by positivity
  set η : ℝ := θ / (G + 1) with hηdef
  have hη : 0 < η := by positivity
  have hGη : G * η ≤ θ := by
    rw [hηdef, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨a, ha, NM, hM⟩ := cr_meander_tight hSC hp0 hp1 Shi Shi2 Sup MU MC ML η hη
  refine ⟨a + B * δ, by positivity, max (max N1 NE) (max n0L (max NM 1)), ?_⟩
  intro n hn h c hh1 hh2 hc1 hc2
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnE : NE ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnL : n0L ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnM : NM ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn1 : 1 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  set E := LocalEvent n h c with hEdef
  by_cases hpar : Even (n + h + c)
  swap
  · have : E = ∅ := Set.eq_empty_of_forall_notMem fun X hX => hpar (ep_LE_parity hX)
    rw [this]; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnR.le
  have hEm : MeasurableSet E := measurableSet_LocalEvent n h c
  have hEI : E ⊆ Igt n := fun X hX => ep_Igt_of_LE hX
  have hi : 0 < (mu p (Igt n)).toReal :=
    ENNReal.toReal_pos (kq_Igt_pos p n).ne' (measure_ne_top _ _)
  have hlowE := hlow n hnL h c hh1 hh2 hc1 hc2 hpar
  have he : 0 < (mu p E).toReal := lt_of_lt_of_le (by positivity) hlowE
  have hh0 : 0 < h := by
    have : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
    exact_mod_cast this
  have hh0' : (0 : ℝ) < h := by exact_mod_cast hh0
  have hnC2 : (n : ℝ) ≤ C ^ 2 * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hh1 hC0.le
    rw [mul_div_cancel₀ _ hC0.ne'] at this
    have h2 := pow_le_pow_left₀ hs.le this 2
    rw [hss, mul_pow] at h2; exact h2
  have hhn : (h : ℝ) ^ 2 ≤ C ^ 2 * n := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg h) hh2 2
    rwa [mul_pow, hss] at this
  have hsmall : A₀ ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 < n := by
    have h1 : A₀ * δ * C < 1 := by nlinarith
    have h2 : A₀ ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ A₀ ^ 2 * δ ^ 2 * (C ^ 2 * n) :=
      mul_le_mul_of_nonneg_left hhn (by positivity)
    have h3 : (A₀ * δ * C) ^ 2 < 1 := by
      have : 0 ≤ A₀ * δ * C := by positivity
      nlinarith
    nlinarith
  set m := mh δ h with hmdef
  set Gd : List Sym → Prop := fun x => InU n δ A₀ h c x.length (frkc x) with hGd
  set R : ℝ := B * δ * √(n : ℝ) with hRdef
  set W : ℝ := KE * cM / (δ ^ 2 * n) with hWdef
  -- facts on good realizations
  have hgx : ∀ x, Gd x → x.length < n ∧ 1 / (2 * C) * √(n : ℝ) ≤ frkc x := by
    intro x hx
    obtain ⟨-, hk2, hl1, -⟩ := hx
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) < δ ^ 2 * (h : ℝ) ^ 2 / A₀ ^ 2 := by positivity
      have : (x.length : ℝ) < n := by linarith
      exact_mod_cast this
    · have e1 : A₀ * δ * h ≤ A₀ * δ * (C * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hh2 (by positivity)
      have e2 : A₀ * δ * (C * √(n : ℝ)) ≤ √(n : ℝ) / (2 * C) := by
        rw [le_div_iff₀ (by positivity)]
        have : A₀ * δ * (C * √(n : ℝ)) * (2 * C) = 2 * (A₀ * δ * C ^ 2) * √(n : ℝ) := by ring
        rw [this]; nlinarith
      have e3 : √(n : ℝ) / C - √(n : ℝ) / (2 * C) = 1 / (2 * C) * √(n : ℝ) := by
        field_simp; ring
      linarith
  have hwt : ∀ x, 0 < x.length → Gd x →
      mu p (E ∩ AK n m x) ≤ ENNReal.ofReal W * mu p (AK n m x ∩ Igt n) := by
    intro x hx hGx
    obtain ⟨hxn, hfr⟩ := hgx x hGx
    obtain ⟨k1, -, hk1b, k2, hk2, hcell⟩ :=
      ep_cover (c := c) hxn hδ0 (by linarith) hC hh0 hnC2
    have hcd := hNE n hnE h c hh1 hh2 hc1 hc2 k1 k2 hk1b hk2 x hcell hfr
    rw [← cr_Igt_eq] at hcd
    refine cr_wt p hEI hx (hcd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cr_ER_le ha0E k1 k2) hKE.le) (by positivity)))
  have hGA : (1 - θ) * (mu p E).toReal ≤
      (mu p (E ∩ ⋃ x ∈ {x | Gd x}, cr_AKp n m x)).toReal :=
    (hN1 n hnN1 h c hh1 hh2 hc1 hc2).1.trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (cr_hGA hsmall)))
  have hFS : ∀ x, Gd x → 0 < x.length →
      mu p ((E ∩ AK n m x) \ FSupEv n x.length R) ≤ ENNReal.ofReal θ * mu p (E ∩ AK n m x) :=
    fun x hGx hx => cr_hFS p hEm hx hθ0.le
      (fun h0 => hreg n hn1 δ hδ0 hδ2 h c hh1 hh2 hc1 hc2 x hGx h0)
  -- the decomposition
  set U := ⋃ x ∈ {x | Gd x}, cr_AKp n m x with hU
  have hUm : MeasurableSet U :=
    MeasurableSet.biUnion (Set.to_countable _) fun x _ => cr_AKp_meas n m x
  set bad : List Sym → Prop := fun x =>
    ∃ X' ∈ AK n m x, ∃ j, j ≤ x.length ∧ a * √(n : ℝ) < ((window X' 1 j).length : ℝ) with hbad
  set D2 : List Sym → Set Seq := fun x =>
    {X | Gd x ∧ X ∈ (E ∩ cr_AKp n m x) \ FSupEv n x.length R} with hD2
  set D3 : List Sym → Set Seq := fun x => {X | (Gd x ∧ bad x) ∧ X ∈ E ∩ cr_AKp n m x} with hD3
  set D3' : List Sym → Set Seq := fun x =>
    {X | (Gd x ∧ bad x) ∧ X ∈ cr_AKp n m x ∩ Igt n} with hD3'
  have hincl : E ∩ cr_S n ((a + B * δ) * √(n : ℝ)) ⊆ (E \ U) ∪ (⋃ x, D2 x) ∪ (⋃ x, D3 x) := by
    rintro X ⟨hXE, j, hjn, hjl⟩
    by_cases hXU : X ∈ U
    swap
    · exact Or.inl (Or.inl ⟨hXE, hXU⟩)
    obtain ⟨x, hGx, hXA⟩ := Set.mem_iUnion₂.1 hXU
    by_cases hXF : X ∈ FSupEv n x.length R
    swap
    · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨x, hGx, ⟨hXE, hXA⟩, hXF⟩))
    refine Or.inr (Set.mem_iUnion.2 ⟨x, ⟨hGx, X, hXA.2, ?_⟩, hXE, hXA⟩)
    have hBR : 0 ≤ B * δ * √(n : ℝ) := by positivity
    by_cases hjx : j ≤ x.length
    · exact ⟨j, hjx, lt_of_le_of_lt (by nlinarith) hjl⟩
    · push Not at hjx
      refine ⟨x.length, le_rfl, ?_⟩
      have h1 := cr_win_split_le X (K := x.length) (j := j) hjx.le
      have h2 := hXF j (Finset.mem_Icc.2 ⟨hjx, hjn⟩)
      have h1' : ((window X 1 j).length : ℝ) ≤ (window X 1 x.length).length +
          (window X ((x.length : ℤ) + 1) j).length := by exact_mod_cast h1
      have : (a + B * δ) * √(n : ℝ) = a * √(n : ℝ) + B * δ * √(n : ℝ) := by ring
      linarith
  -- bound 1
  have hb1 : mu p (E \ U) ≤ ENNReal.ofReal θ * mu p E := by
    have h3 : (mu p (E ∩ U)).toReal + (mu p (E \ U)).toReal = (mu p E).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_inter_add_sdiff₀ _ hUm.nullMeasurableSet]
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hθ0.le]
    linarith
  -- bound 2
  have hb2 : mu p (⋃ x, D2 x) ≤ ENNReal.ofReal θ * mu p E := by
    refine (measure_iUnion_le _).trans ?_
    have hx2 : ∀ x, mu p (D2 x) ≤ ENNReal.ofReal θ * mu p (E ∩ cr_AKp n m x) := by
      intro x
      by_cases hc : Gd x ∧ 0 < x.length
      · have hA : cr_AKp n m x = AK n m x := by ext X; simp [cr_AKp, hc.2]
        have : D2 x = (E ∩ AK n m x) \ FSupEv n x.length R := by
          ext X; simp only [hD2, hA, Set.mem_ofPred_eq, hc.1, true_and]
        rw [this, hA]; exact hFS x hc.1 hc.2
      · have : D2 x = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun X hX => hc ⟨hX.1, hX.2.1.2.1⟩
        rw [this, measure_empty]; exact bot_le
    calc ∑' x, mu p (D2 x) ≤ ∑' x, ENNReal.ofReal θ * mu p (E ∩ cr_AKp n m x) :=
          ENNReal.tsum_le_tsum hx2
      _ = ENNReal.ofReal θ * ∑' x, mu p (E ∩ cr_AKp n m x) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal θ * mu p E := by gcongr; exact cr_measure_sum _ n m hEm
  -- bound 3
  have hb3 : mu p (⋃ x, D3 x) ≤ ENNReal.ofReal W * (ENNReal.ofReal η * mu p (Igt n)) := by
    refine (measure_iUnion_le _).trans ?_
    have hx3 : ∀ x, mu p (D3 x) ≤ ENNReal.ofReal W * mu p (D3' x) := by
      intro x
      by_cases hc : (Gd x ∧ bad x) ∧ 0 < x.length
      · have hA : cr_AKp n m x = AK n m x := by ext X; simp [cr_AKp, hc.2]
        have e1 : D3 x = E ∩ AK n m x := by
          ext X; simp only [hD3, hA, Set.mem_ofPred_eq, hc.1, true_and]
        have e2 : D3' x = AK n m x ∩ Igt n := by
          ext X; simp only [hD3', hA, Set.mem_ofPred_eq, hc.1, true_and]
        rw [e1, e2]; exact hwt x hc.2 hc.1.1
      · have : D3 x = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun X hX => hc ⟨hX.1, hX.2.2.1⟩
        rw [this, measure_empty]; exact bot_le
    have hdisj : Pairwise (Function.onFun Disjoint D3') := fun x y hxy =>
      Set.disjoint_left.2 fun X hX hY =>
        Set.disjoint_left.1 (cr_AKp_disj n m hxy) hX.2.1 hY.2.1
    have hmeas : ∀ x, MeasurableSet (D3' x) := fun x =>
      cr_meas_cond _ ((cr_AKp_meas n m x).inter (measurableSet_Igt n))
    have hsub : (⋃ x, D3' x) ⊆ Igt n ∩ cr_S n (a * √(n : ℝ)) := by
      intro X hX
      obtain ⟨x, ⟨hGx, X', hX', j, hj, hjl⟩, hXA, hXI⟩ := Set.mem_iUnion.1 hX
      refine ⟨hXI, j, ?_, ?_⟩
      · have := (hgx x hGx).1
        omega
      · rwa [cr_win_AK hXA.2 hX' hj]
    calc ∑' x, mu p (D3 x) ≤ ∑' x, ENNReal.ofReal W * mu p (D3' x) := ENNReal.tsum_le_tsum hx3
      _ = ENNReal.ofReal W * ∑' x, mu p (D3' x) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal W * mu p (⋃ x, D3' x) := by rw [measure_iUnion hdisj hmeas]
      _ ≤ ENNReal.ofReal W * mu p (Igt n ∩ cr_S n (a * √(n : ℝ))) := by
          gcongr
      _ ≤ ENNReal.ofReal W * (ENNReal.ofReal η * mu p (Igt n)) := by
          gcongr; exact hM n hnM
  have hWI : ENNReal.ofReal W * (ENNReal.ofReal η * mu p (Igt n)) ≤
      ENNReal.ofReal θ * mu p E := by
    have hW0 : 0 ≤ W := by positivity
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (Igt n)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) E), ← ENNReal.ofReal_mul hη.le,
      ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul hθ0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : W * (mu p (Igt n)).toReal ≤ G * (mu p E).toReal := by
      have e : W * (mu p (Igt n)).toReal = G * (c0 / n * (mu p (Igt n)).toReal) := by
        rw [hWdef, hGdef]; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hlowE hG
    have h2 : W * (η * (mu p (Igt n)).toReal) = η * (W * (mu p (Igt n)).toReal) := by ring
    rw [h2]
    calc η * (W * (mu p (Igt n)).toReal) ≤ η * (G * (mu p E).toReal) :=
          mul_le_mul_of_nonneg_left h1 hη.le
      _ = (G * η) * (mu p E).toReal := by ring
      _ ≤ θ * (mu p E).toReal := mul_le_mul_of_nonneg_right hGη he.le
  calc mu p (E ∩ cr_S n ((a + B * δ) * √(n : ℝ)))
      ≤ mu p ((E \ U) ∪ (⋃ x, D2 x) ∪ (⋃ x, D3 x)) := measure_mono hincl
    _ ≤ mu p (E \ U) + mu p (⋃ x, D2 x) + mu p (⋃ x, D3 x) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal θ * mu p E + ENNReal.ofReal θ * mu p E + ENNReal.ofReal θ * mu p E :=
        add_le_add (add_le_add hb1 hb2) (hb3.trans hWI)
    _ = ENNReal.ofReal (3 * θ) * mu p E := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp only [ENNReal.ofReal_ofNat]; ring
    _ ≤ ENNReal.ofReal q * mu p E := by
        gcongr; linarith

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 in
/-- `(eqn-olP-reg)` for a single last-renewal time `m`, in product form: for `C > 1`, `D ≥ 1`,
`q > 0` there are `A, N` with `P(Q_m ∩ {sup_{j ≤ m} |X(−j,−1)| > A√n}) ≤ q P(Q_m)` for `n ≥ N`,
`m ≤ n ≤ D m`, `(h,c) ∈ [√n/C, C√n]²`, any `r`, where `Q_m = clQ r h c m` (`X(−m,−1)` order free,
counts within `r` of `(h,c)`). -/
theorem cr_interval_core (C D : ℝ) (hC : 1 < C) (hD1 : 1 ≤ D) (q : ℝ) (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m r h c : ℕ, m ≤ n → (n : ℝ) ≤ D * m →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      (mu p (clQ r h c m ∩ cr_bB m (A * √(n : ℝ)))).toReal ≤
        q * (mu p (clQ r h c m)).toReal := by
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith [hD1]
  set ε : ℝ := 1 / (2 * C) with hεdef
  have hε0 : 0 < ε := by positivity
  set C' : ℝ := 2 * C * D with hC'def
  have hC'1 : 1 < C' := by rw [hC'def]; nlinarith
  obtain ⟨A₀, hA₀, N₀, hT⟩ := cr_tight hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE
    hR hD hIE hSM hGR hW hQ hp0 hp1 C' hC'1 q hq
  obtain ⟨c₀, hc₀, n₁, hlow⟩ :=
    no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 Sup MU MC ML MS C' hC'1
  set η : ℝ := q * (ε ^ 2 * c₀ / 8) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨a, ha, NM, hM⟩ := cr_meander_tight hSC hp0 hp1 Shi Shi2 Sup MU MC ML η hη
  set N₁ : ℕ := max N₀ (max n₁ (max NM 1)) with hN₁
  obtain ⟨N, hN⟩ := exists_nat_ge (D * N₁ + 16 * C ^ 2)
  refine ⟨2 * (A₀ + a), by positivity, N, ?_⟩
  intro n hn m r h c hmn hDm hh1 hh2 hc1 hc2
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hmN : N₁ ≤ m := by
    have h1 : D * (N₁ : ℝ) ≤ D * m := by nlinarith
    have : (N₁ : ℝ) ≤ m := le_of_mul_le_mul_left h1 hD0
    exact_mod_cast this
  have hm0 : N₀ ≤ m := le_trans (le_max_left _ _) hmN
  have hm1 : n₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hmN)
  have hmM : NM ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmN))
  have hm1' : 1 ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hmN))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1'
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have hsm := Real.sqrt_nonneg (m : ℝ)
  have hsmn : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hmnR
  have hsnm : √(n : ℝ) ≤ D * √(m : ℝ) := cr_sqrt_le D hD1 hDm
  have hn16 : 16 * C ^ 2 ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ D * N₁ := by positivity
    linarith
  have hεn : 2 ≤ ε * √(n : ℝ) := by
    have h4 : 4 * C ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
    rw [hεdef, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  -- the scale: `A√n/2 ≥ A₀√m, a√m`
  set s := 2 * (A₀ + a) * √(n : ℝ) with hsdef
  have hsA : A₀ * √(m : ℝ) ≤ s / 2 := by
    rw [hsdef]
    have : A₀ * √(m : ℝ) ≤ A₀ * √(n : ℝ) := mul_le_mul_of_nonneg_left hsmn hA₀.le
    nlinarith
  have hsa : a * √(m : ℝ) ≤ s / 2 := by
    rw [hsdef]
    have : a * √(m : ℝ) ≤ a * √(n : ℝ) := mul_le_mul_of_nonneg_left hsmn ha.le
    nlinarith
  -- translation
  set F : Set Seq := {Y | clCnt r h c (window Y 1 m) ∧ Y ∈ cr_S m (s / 2)} with hFdef
  have hshift : mu p (clQ r h c m ∩ cr_bB m s) ≤ mu p F := by
    rw [← cr_mu_shift p m F]; exact measure_mono (cr_shift_incl r h c m s)
  have hQeq := cl_mu_clQ_eq p r h c m
  -- bounds on the box
  have hεC : ε ≤ C := by
    rw [hεdef, div_le_iff₀ (by positivity)]; nlinarith
  have hbox : ∀ x : ℕ, (h : ℝ) - ε * √(n : ℝ) ≤ x → (x : ℝ) ≤ h + ε * √(n : ℝ) →
      √(m : ℝ) / C' ≤ x ∧ (x : ℝ) ≤ C' * √(m : ℝ) := by
    intro x hx1 hx2
    constructor
    · have e1 : √(m : ℝ) / C' ≤ √(n : ℝ) / (2 * C) := by
        rw [hC'def, div_le_div_iff₀ (by positivity) (by positivity)]
        have : √(m : ℝ) * (2 * C) ≤ √(n : ℝ) * (2 * C) := by nlinarith
        nlinarith
      have e2 : √(n : ℝ) / C - ε * √(n : ℝ) = √(n : ℝ) / (2 * C) := by
        rw [hεdef]; field_simp; ring
      linarith
    · have : (x : ℝ) ≤ 2 * C * √(n : ℝ) := by nlinarith
      calc (x : ℝ) ≤ 2 * C * √(n : ℝ) := this
        _ ≤ 2 * C * (D * √(m : ℝ)) := by gcongr
        _ = C' * √(m : ℝ) := by rw [hC'def]; ring
  have hboxc : ∀ x : ℕ, (c : ℝ) - ε * √(n : ℝ) ≤ x → (x : ℝ) ≤ c + ε * √(n : ℝ) →
      √(m : ℝ) / C' ≤ x ∧ (x : ℝ) ≤ C' * √(m : ℝ) := by
    intro x hx1 hx2
    constructor
    · have e1 : √(m : ℝ) / C' ≤ √(n : ℝ) / (2 * C) := by
        rw [hC'def, div_le_div_iff₀ (by positivity) (by positivity)]
        have : √(m : ℝ) * (2 * C) ≤ √(n : ℝ) * (2 * C) := by nlinarith
        nlinarith
      have e2 : √(n : ℝ) / C - ε * √(n : ℝ) = √(n : ℝ) / (2 * C) := by
        rw [hεdef]; field_simp; ring
      linarith
    · have : (x : ℝ) ≤ 2 * C * √(n : ℝ) := by nlinarith
      calc (x : ℝ) ≤ 2 * C * √(n : ℝ) := this
        _ ≤ 2 * C * (D * √(m : ℝ)) := by gcongr
        _ = C' * √(m : ℝ) := by rw [hC'def]; ring
  by_cases hr : (r : ℝ) ≤ ε * √(n : ℝ)
  · -- small `r`: sum over the local events of the box
    set bx : Finset (ℕ × ℕ) := Finset.Icc (h - r) (h + r) ×ˢ Finset.Icc (c - r) (c + r) with hbx
    have hFsub : F ⊆ ⋃ z ∈ bx, LocalEvent m z.1 z.2 ∩ cr_S m (A₀ * √(m : ℝ)) := by
      rintro Y ⟨⟨h0, hH, hCc⟩, hS⟩
      rw [abs_le] at hH hCc
      refine Set.mem_iUnion₂.2 ⟨(cB (window Y 1 m) .H, cB (window Y 1 m) .C), ?_,
        ⟨h0, rfl, rfl⟩, cr_S_mono hsA hS⟩
      simp only [hbx, Finset.mem_product, Finset.mem_Icc]
      omega
    have hLEsub : (⋃ z ∈ bx, LocalEvent m z.1 z.2) ⊆ {Y | clCnt r h c (window Y 1 m)} := by
      intro Y hY
      obtain ⟨z, hz, h0, hH, hCc⟩ := Set.mem_iUnion₂.1 hY
      simp only [hbx, Finset.mem_product, Finset.mem_Icc] at hz
      refine ⟨h0, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> push_cast [hH, hCc] <;> omega
    have hdisj : Set.PairwiseDisjoint (↑bx) fun z : ℕ × ℕ => LocalEvent m z.1 z.2 :=
      fun z _ z' _ hne => cl_LocalEvent_disj (by simpa using hne)
    have hzb : ∀ z ∈ bx, mu p (LocalEvent m z.1 z.2 ∩ cr_S m (A₀ * √(m : ℝ))) ≤
        ENNReal.ofReal q * mu p (LocalEvent m z.1 z.2) := by
      intro z hz
      simp only [hbx, Finset.mem_product, Finset.mem_Icc] at hz
      have hzh1 : (h : ℝ) - ε * √(n : ℝ) ≤ z.1 := by
        have : h ≤ z.1 + r := by omega
        have : (h : ℝ) ≤ z.1 + r := by exact_mod_cast this
        linarith
      have hzh2 : (z.1 : ℝ) ≤ h + ε * √(n : ℝ) := by
        have : z.1 ≤ h + r := hz.1.2
        have : (z.1 : ℝ) ≤ h + r := by exact_mod_cast this
        linarith
      have hzc1 : (c : ℝ) - ε * √(n : ℝ) ≤ z.2 := by
        have : c ≤ z.2 + r := by omega
        have : (c : ℝ) ≤ z.2 + r := by exact_mod_cast this
        linarith
      have hzc2 : (z.2 : ℝ) ≤ c + ε * √(n : ℝ) := by
        have : z.2 ≤ c + r := hz.2.2
        have : (z.2 : ℝ) ≤ c + r := by exact_mod_cast this
        linarith
      obtain ⟨b1, b2⟩ := hbox z.1 hzh1 hzh2
      obtain ⟨b3, b4⟩ := hboxc z.2 hzc1 hzc2
      exact hT m hm0 z.1 z.2 b1 b2 b3 b4
    have hmain : mu p F ≤ ENNReal.ofReal q * mu p (clQ r h c m) := by
      calc mu p F ≤ mu p (⋃ z ∈ bx, LocalEvent m z.1 z.2 ∩ cr_S m (A₀ * √(m : ℝ))) :=
            measure_mono hFsub
        _ ≤ ∑ z ∈ bx, mu p (LocalEvent m z.1 z.2 ∩ cr_S m (A₀ * √(m : ℝ))) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ z ∈ bx, ENNReal.ofReal q * mu p (LocalEvent m z.1 z.2) := Finset.sum_le_sum hzb
        _ = ENNReal.ofReal q * mu p (⋃ z ∈ bx, LocalEvent m z.1 z.2) := by
            rw [← Finset.mul_sum, measure_biUnion_finset hdisj
              (fun z _ => measurableSet_LocalEvent _ _ _)]
        _ ≤ ENNReal.ofReal q * mu p (clQ r h c m) := by
            rw [hQeq]; gcongr
    have := hshift.trans hmain
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le] at h2
  · -- large `r`: the meander bound against `P(Q_m) ≳ P(I > m)`
    push Not at hr
    set ρ : ℕ := ⌊ε * √(n : ℝ)⌋₊ with hρdef
    have hρ1 : (ρ : ℝ) ≤ ε * √(n : ℝ) := Nat.floor_le (by positivity)
    have hρ2 : ε * √(n : ℝ) < ρ + 1 := Nat.lt_floor_add_one _
    have hρr : ρ ≤ r := by
      have : (ρ : ℝ) ≤ r := by linarith
      exact_mod_cast this
    have hρh : ε * √(n : ℝ) / 2 ≤ ρ := by linarith
    set L : ℝ := c₀ / m * (mu p (Igt m)).toReal with hLdef
    have hL0 : 0 ≤ L := by positivity
    have hQlow : (ρ : ℝ) ^ 2 / 2 * L ≤ (mu p (clQ r h c m)).toReal := by
      refine (cl_Q_ge p hL0 fun i hi t ht hpar => ?_).trans
        (ENNReal.toReal_mono (measure_ne_top _ _) (cr_clQ_mono p hρr))
      have hi' : (i : ℝ) ≤ ε * √(n : ℝ) := le_trans (by exact_mod_cast hi) hρ1
      have ht' : (t : ℝ) ≤ ε * √(n : ℝ) := le_trans (by exact_mod_cast ht) hρ1
      obtain ⟨b1, b2⟩ := hbox (h + i) (by push_cast; nlinarith) (by push_cast; linarith)
      obtain ⟨b3, b4⟩ := hboxc (c + t) (by push_cast; nlinarith) (by push_cast; linarith)
      exact hlow m hm1 (h + i) (c + t) b1 b2 b3 b4 hpar
    have hFup : mu p F ≤ ENNReal.ofReal η * mu p (Igt m) := by
      refine le_trans (measure_mono ?_) (hM m hmM)
      rintro Y ⟨hY, hS⟩
      exact ⟨cr_cnt_Igt hY, cr_S_mono hsa hS⟩
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (hshift.trans hFup)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le] at h2
    refine h2.trans ?_
    have hI0 : 0 ≤ (mu p (Igt m)).toReal := ENNReal.toReal_nonneg
    have hρ2' : ε ^ 2 * n / 4 ≤ (ρ : ℝ) ^ 2 := by
      have h0 : 0 ≤ ε * √(n : ℝ) / 2 := by positivity
      have := pow_le_pow_left₀ h0 hρh 2
      have e : (ε * √(n : ℝ) / 2) ^ 2 = ε ^ 2 * n / 4 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      linarith
    have key : ε ^ 2 * c₀ / 8 * (mu p (Igt m)).toReal ≤ (ρ : ℝ) ^ 2 / 2 * L := by
      rw [hLdef]
      have e1 : (ρ : ℝ) ^ 2 / 2 * (c₀ / m * (mu p (Igt m)).toReal) =
          (ρ : ℝ) ^ 2 * c₀ / (2 * m) * (mu p (Igt m)).toReal := by field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ hI0
      rw [le_div_iff₀ (by positivity)]
      have : ε ^ 2 * c₀ / 8 * (2 * m) ≤ ε ^ 2 * c₀ / 8 * (2 * n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : ε ^ 2 * c₀ / 8 * (2 * n) = (ε ^ 2 * n / 4) * c₀ := by ring
      nlinarith
    calc η * (mu p (Igt m)).toReal = q * (ε ^ 2 * c₀ / 8 * (mu p (Igt m)).toReal) := by
          rw [hηdef]; ring
      _ ≤ q * ((ρ : ℝ) ^ 2 / 2 * L) := mul_le_mul_of_nonneg_left key hq.le
      _ ≤ q * (mu p (clQ r h c m)).toReal := mul_le_mul_of_nonneg_left hQlow hq.le

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 in
/-- **`item-interval-reg`, general product form.** For `C > 1`, `D ≥ 1`, `q > 0` there are `A > 0`
and `N` such that for `n ≥ N`, all `k, r` with `n ≤ D (n − k)` and `(h,c) ∈ [√n/C, C√n]²`:
`P(Ē_{n,k,r}^{h,c} ∩ {sup_{j ≤ P̄_{n,k}} |X(−j,−1)| > A√n}) ≤ q P(Ē_{n,k,r}^{h,c})`. -/
theorem cr_interval_gen (C D : ℝ) (hC : 1 < C) (hD1 : 1 ≤ D) (q : ℝ) (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k r h c : ℕ, (n : ℝ) ≤ D * (n - k : ℕ) →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      (mu p (olE n k r h c ∩ cr_BI n k (A * √(n : ℝ)))).toReal ≤
        q * (mu p (olE n k r h c)).toReal := by
  obtain ⟨A, hA, N, hcore⟩ := cr_interval_core hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA
    MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 C D hC hD1 q hq
  refine ⟨A, hA, max N 1, fun n hn k r h c hDk hh1 hh2 hc1 hc2 => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hk : k < n := by
    by_contra hkn
    push Not at hkn
    have : n - k = 0 := by omega
    rw [this] at hDk
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simp at hDk; linarith
  set s := A * √(n : ℝ) with hsdef
  have hsub : olE n k r h c ∩ cr_BI n k s ⊆
      ⋃ j ∈ Finset.range (k + 1), (clQ r h c (n - j) ∩ cr_bB (n - j) s ∩ Bset (n - j) j) := by
    rintro X ⟨hE, i, hi, hil⟩
    have hX := cl_olE_sub hk hE
    obtain ⟨j, hj, hQ, hB⟩ := Set.mem_iUnion₂.1 hX
    simp only [Finset.mem_range] at hj
    have e := cl_olP_eq (k := k) (by omega : j ≤ k) (by omega : j < n) hQ.1 hB
    refine Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, ⟨hQ, i, by rw [← e]; exact hi, hil⟩, hB⟩
  rw [← measureReal_def]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc ∑ j ∈ Finset.range (k + 1), (mu p).real (clQ r h c (n - j) ∩ cr_bB (n - j) s ∩ Bset (n - j) j)
      = ∑ j ∈ Finset.range (k + 1), (mu p (clQ r h c (n - j) ∩ cr_bB (n - j) s)).toReal *
          clv p j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [measureReal_def, cl_mu_B p (cr_depOn_Qb r h c (n - j) s) j, ENNReal.toReal_mul]; rfl
    _ ≤ ∑ j ∈ Finset.range (k + 1), q * (mu p (clQ r h c (n - j))).toReal * clv p j := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [Finset.mem_range] at hj
        refine mul_le_mul_of_nonneg_right ?_ (clv_nonneg p j)
        refine hcore n hnN (n - j) r h c (Nat.sub_le _ _) ?_ hh1 hh2 hc1 hc2
        refine hDk.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        exact_mod_cast (show n - k ≤ n - j by omega)
    _ = q * ∑ j ∈ Finset.range (k + 1), (mu p (clQ r h c (n - j))).toReal * clv p j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ q * (mu p (olE n k r h c)).toReal :=
        mul_le_mul_of_nonneg_left (cl_sum_le_olE p hk) hq.le

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS hp0 hp1 in
/-- `P(Ē_{n,k,r}^{h,c}) > 0` for `n ≥ N`, `k < n`, `r ≥ 1`, `(h,c) ∈ [√n/C, C√n]²`. -/
lemma cr_olE_pos (C : ℝ) (hC : 1 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k r h c : ℕ, k < n → 1 ≤ r →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      0 < (mu p (olE n k r h c)).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨c₀, hc₀, n₁, hlow⟩ :=
    no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 Sup MU MC ML MS (2 * C) (by linarith)
  refine ⟨max n₁ 1, fun n hn k r h c hk hr hh1 hh2 hc1 hc2 => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs1 : 1 ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) hnR.le]; exact_mod_cast hn1
  have hsn := Real.sqrt_nonneg (n : ℝ)
  set L : ℝ := c₀ / n * (mu p (Igt n)).toReal with hLdef
  have hL : 0 < L := by
    have := ENNReal.toReal_pos (kq_Igt_pos p n).ne' (measure_ne_top (mu p) (Igt n))
    positivity
  have hQ : (1 : ℝ) ^ 2 / 2 * L ≤ (mu p (clQ 1 h c n)).toReal := by
    refine cl_Q_ge p hL.le fun i hi t ht hpar => ?_
    have hi' : (i : ℝ) ≤ 1 := by exact_mod_cast hi
    have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    have e1 : √(n : ℝ) / (2 * C) ≤ √(n : ℝ) / C :=
      div_le_div_of_nonneg_left hsn hC0 (by linarith)
    have e2 : 1 ≤ C * √(n : ℝ) := by nlinarith
    refine hlow n (le_trans (le_max_left _ _) hn) (h + i) (c + t) ?_ ?_ ?_ ?_ hpar
    · push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · push_cast; linarith
  have h1 := cl_sum_le_olE (r := r) (h := h) (c := c) p hk
  have h2 : (mu p (clQ r h c (n - 0))).toReal * clv p 0 ≤
      ∑ j ∈ Finset.range (k + 1), (mu p (clQ r h c (n - j))).toReal * clv p j :=
    Finset.single_le_sum (f := fun j => (mu p (clQ r h c (n - j))).toReal * clv p j)
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg (clv_nonneg p j)) (Finset.mem_range.2 (by omega))
  rw [Nat.sub_zero, clv_zero, mul_one] at h2
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (cr_clQ_mono p (h := h) (c := c) (m := n) hr)
  linarith

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 in
/-- **Lemma `prop-interval-local`, assertion 3 (`item-interval-reg`).** For `C > 1` and
`q ∈ (0,1)` there are `A > 0` and `n_*` such that for `n ≥ n_*`, `k ≤ n/2`, `r ≥ 1` and
`(h,c) ∈ [C^{−1} n^{1/2}, C n^{1/2}]²`:
`P(sup_{j ∈ [1, P̄_{n,k}]} |X(−j,−1)| ≤ A n^{1/2} | Ē_{n,k,r}^{h,c}) ≥ 1 − q`.
(The paper's hypotheses `k ≥ 1`, `r ≤ C(h∧c)`, `h,c ≥ n^{ξ/2}` are not needed.) -/
theorem interval_local_reg (C : ℝ) (hC : 1 < C) (q : ℝ) (hq0 : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k r h c : ℕ, 2 * k ≤ n → 1 ≤ r →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      1 - q ≤ ((mu p)[{X | ∀ j, j ≤ olP X n k →
        ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)} | olE n k r h c]).toReal := by
  obtain ⟨A, hA, N, hgen⟩ := cr_interval_gen hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA
    MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 C 2 hC (by norm_num) q hq0
  obtain ⟨N', hpos⟩ := cr_olE_pos hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS hp0 hp1 C hC
  refine ⟨A, hA, max (max N N') 1, fun n hn k r h c hkn hr hh1 hh2 hc1 hc2 => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnN' : N' ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hk : k < n := by omega
  have hDk : (n : ℝ) ≤ 2 * (n - k : ℕ) := by
    rw [Nat.cast_sub hk.le]; have : (2 * k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hset : {X | ∀ j, j ≤ olP X n k → ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)} =
      (cr_BI n k (A * √(n : ℝ)))ᶜ := by
    ext X; simp only [cr_BI, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt]
  rw [hset]
  have h1 := hgen n hnN k r h c hDk hh1 hh2 hc1 hc2
  have he := hpos n hnN' k r h c hk hr hh1 hh2 hc1 hc2
  refine cr_cond_of p (cl_depOn_olE n k r h c).measurableSet
    (ENNReal.toReal_pos_iff.1 he).1.ne' hq0.le ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (olE n k r h c ∩ _)),
    ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (olE n k r h c)), ← ENNReal.ofReal_mul hq0.le]
  exact ENNReal.ofReal_le_ofReal h1

section CornerCmp

variable {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t) (hψsv : IsSlowlyVarying ψ₀)
  (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψpos hψsv hψ in
/-- `P(Ē_{n+Br², Br², Br}^{h,c}) ≤ K P(E_{n,k,r}^{h,c})` in the regime of `item-corner-reg`
(assertions 1 of Lemma `prop-interval-local`, in the form of `cl_clQ_upper`/`cl_olE_le_Vt`,
against assertion 2 of `prop-corner-local`). -/
lemma cr_olE_le_cornerE (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (MS : Imported.MeanderSupport)
    (C : ℝ) (hC : 1 < C) (B : ℕ) (hB1 : 1 ≤ B) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ m₁ : ℕ, ∀ n k r h c : ℕ, m₁ ≤ n → m₁ ≤ k → m₁ ≤ r → m₁ ≤ h →
      m₁ ≤ c → k ≤ n → (k : ℝ) ≤ C * (r : ℝ) ^ 2 → (r : ℝ) ^ 2 ≤ C * k →
      (r : ℝ) ≤ C * (min h c : ℕ) →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      (mu p (olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c)).toReal ≤
        Kc * (mu p (cornerE n k r h c)).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨c₂, hc₂, m₂, hlowC⟩ := corner_local_lower hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψ
    Sup MU MC ML MS C hC
  obtain ⟨K₁, hK₁, hQup⟩ := cl_clQ_upper hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψpos hψsv hψ
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (C ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨Kv, hKv, hsc⟩ := Vt_scale hψpos hψsv hψ R
  set M : ℕ := B * ⌈C⌉₊ + 1 with hMdef
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  set K₀ : ℝ := (K₁ * (B : ℝ) ^ 2 * C ^ 3 * Kv + 4 * (B : ℝ) ^ 2 * C ^ 3) * M with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨K₀ / c₂, by positivity, max m₂ 1, ?_⟩
  intro n k r h c hn hk hr hh hc hkn hkC hrk hrC hh1 hh2 hc1 hc2
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hh1' : 1 ≤ h := le_trans (le_max_right _ _) hh
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hnR.le
  -- the lower bound for `P(E)`
  have hlow := hlowC n k r h c (le_trans (le_max_left _ _) hn) (le_trans (le_max_left _ _) hk)
    (le_trans (le_max_left _ _) hr) (le_trans (le_max_left _ _) hh)
    (le_trans (le_max_left _ _) hc) hkn hkC hrk hrC hh1 hh2 hc1 hc2
  rw [cl_rhs_eq'' hψ hn1 hk1] at hlow
  set T : ℝ := Vt p n / n * clW p k * k with hT
  have hT0 : 0 ≤ T := by have := Vt_nonneg p n; have := clW_pos p k; positivity
  have hE : c₂ * T ≤ (mu p (cornerE n k r h c)).toReal :=
    hlow.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (tildeE_sub_cornerE hh1')))
  suffices hmain : (mu p (olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c)).toReal ≤ K₀ * T by
    refine hmain.trans ?_
    calc K₀ * T = K₀ / c₂ * (c₂ * T) := by field_simp
      _ ≤ K₀ / c₂ * (mu p (cornerE n k r h c)).toReal :=
          mul_le_mul_of_nonneg_left hE (by positivity)
  -- `W(Br²) ≤ M W(k)`
  have hW : clW p (B * r ^ 2) ≤ M * clW p k := by
    refine clW_le_mul p ?_
    have h1 : r ^ 2 ≤ ⌈C⌉₊ * k := by
      have : ((r ^ 2 : ℕ) : ℝ) ≤ ((⌈C⌉₊ * k : ℕ) : ℝ) := by
        push_cast
        exact hrk.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg k))
      exact_mod_cast this
    have h2 : B * r ^ 2 ≤ B * (⌈C⌉₊ * k) := Nat.mul_le_mul_left B h1
    rw [hMdef]
    nlinarith
  have hWk := clW_pos p k
  have hWR : (clW p (B * r ^ 2) : ℝ) ≤ (M : ℝ) * clW p k := hW
  have hVn := Vt_nonneg p n
  set s := min h c with hsdef
  have hs1 : √(n : ℝ) / C ≤ (s : ℝ) := by
    rcases min_choice h c with e | e <;> rw [hsdef, e] <;> assumption
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs1
  have hns : (n : ℝ) ≤ C ^ 2 * (s : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hs1 hC0.le
    rw [mul_div_cancel₀ _ hC0.ne'] at this
    have h2 := pow_le_pow_left₀ hsn this 2
    rw [hss, mul_pow] at h2; exact h2
  have hkk : B * r ^ 2 < n + B * r ^ 2 := by omega
  have hnk : n + B * r ^ 2 - B * r ^ 2 = n := by omega
  have hKpos : 0 ≤ K₁ * (B : ℝ) ^ 2 * C ^ 3 * Kv := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  by_cases hcase : 2 * (B * r) ≤ s
  · -- `2Br ≤ h ∧ c`: the local bound
    have hBr1 : 1 ≤ B * r := Nat.one_le_iff_ne_zero.2 (by positivity)
    refine (cl_olE_le_sum p hkk).trans ?_
    have hVs : Vt p (s ^ 2) ≤ Kv * Vt p n := by
      refine hsc (s ^ 2) n ?_
      have : (n : ℝ) < (2 ^ R * (s ^ 2 + 1) : ℕ) := by
        push_cast
        have : C ^ 2 * (s : ℝ) ^ 2 < 2 ^ R * (s : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hR (by positivity)
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) R]
      exact_mod_cast this
    calc ∑ j ∈ Finset.range (B * r ^ 2 + 1),
          (mu p (clQ (B * r) h c (n + B * r ^ 2 - j))).toReal * clv p j
        ≤ ∑ j ∈ Finset.range (B * r ^ 2 + 1),
            (K₁ * ((B * r : ℕ) : ℝ) ^ 2 * (Vt p (s ^ 2) / (s : ℝ) ^ 2)) * clv p j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hQup _ (B * r) h c hBr1 hcase) (clv_nonneg p j)
      _ = K₁ * ((B * r : ℕ) : ℝ) ^ 2 * (Vt p (s ^ 2) / (s : ℝ) ^ 2) * clW p (B * r ^ 2) := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ K₁ * ((B : ℝ) ^ 2 * (C * k)) * (Kv * Vt p n * (C ^ 2 / n)) * (M * clW p k) := by
          have e1 : ((B * r : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 * (C * k) := by
            push_cast; rw [mul_pow]; exact mul_le_mul_of_nonneg_left hrk (by positivity)
          have e2 : Vt p (s ^ 2) / (s : ℝ) ^ 2 ≤ Kv * Vt p n * (C ^ 2 / n) := by
            rw [div_le_iff₀ (by positivity)]
            have : Kv * Vt p n * (C ^ 2 / n) * (s : ℝ) ^ 2 = Kv * Vt p n * (C ^ 2 * (s : ℝ) ^ 2 / n) := by
              ring
            rw [this]
            have h3 : 1 ≤ C ^ 2 * (s : ℝ) ^ 2 / n := by rw [le_div_iff₀ hnR]; linarith
            calc Vt p (s ^ 2) ≤ Kv * Vt p n := by
                  have := hVs; push_cast at this ⊢; exact this
              _ ≤ Kv * Vt p n * (C ^ 2 * (s : ℝ) ^ 2 / n) := by
                  have : 0 ≤ Kv * Vt p n := by positivity
                  nlinarith
          have hVsn : 0 ≤ Vt p (s ^ 2) / (s : ℝ) ^ 2 := by have := Vt_nonneg p (s ^ 2); positivity
          have h4 := mul_le_mul (mul_le_mul_of_nonneg_left e1 hK₁.le) e2 hVsn (by positivity)
          exact mul_le_mul h4 hWR (clW_pos p _).le (by positivity)
      _ = K₁ * (B : ℝ) ^ 2 * C ^ 3 * Kv * M * T := by rw [hT]; field_simp
      _ ≤ K₀ * T := by
          rw [hK₀]
          have : K₁ * (B : ℝ) ^ 2 * C ^ 3 * Kv * M ≤
              (K₁ * (B : ℝ) ^ 2 * C ^ 3 * Kv + 4 * (B : ℝ) ^ 2 * C ^ 3) * M := by
            have : 0 ≤ 4 * (B : ℝ) ^ 2 * C ^ 3 * M := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right this hT0
  · -- `h ∧ c < 2Br`: `k ≍ n`
    push Not at hcase
    refine (cl_olE_le_Vt p hkk).trans ?_
    rw [hnk]
    have hs2 : (s : ℝ) < 2 * (B * r) := by exact_mod_cast hcase
    have hnk4 : (n : ℝ) ≤ 4 * (B : ℝ) ^ 2 * C ^ 3 * k := by
      have h1 : (s : ℝ) ^ 2 ≤ 4 * (B : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hs0.le hs2.le 2; nlinarith
      have h2 : (r : ℝ) ^ 2 ≤ C * k := hrk
      have h3 : C ^ 2 * (s : ℝ) ^ 2 ≤ C ^ 2 * (4 * (B : ℝ) ^ 2 * (C * k)) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (B : ℝ) ^ 2)
        exact mul_le_mul_of_nonneg_left (h1.trans this) (by positivity)
      nlinarith
    calc Vt p n * clW p (B * r ^ 2) ≤ Vt p n * (M * clW p k) :=
          mul_le_mul_of_nonneg_left hWR hVn
      _ = Vt p n / n * clW p k * n * M := by field_simp
      _ ≤ Vt p n / n * clW p k * (4 * (B : ℝ) ^ 2 * C ^ 3 * k) * M := by
          have : 0 ≤ Vt p n / n * clW p k := by positivity
          gcongr
      _ = 4 * (B : ℝ) ^ 2 * C ^ 3 * M * T := by rw [hT]; ring
      _ ≤ K₀ * T := by
          rw [hK₀]
          have : 4 * (B : ℝ) ^ 2 * C ^ 3 * M ≤
              (K₁ * (B : ℝ) ^ 2 * C ^ 3 * Kv + 4 * (B : ℝ) ^ 2 * C ^ 3) * M := by
            nlinarith
          exact mul_le_mul_of_nonneg_right this hT0

end CornerCmp

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 in
/-- **Proposition `prop-corner-local`, assertion 3 (`item-corner-reg`).** For `C > 1` and
`q ∈ (0,1)` there are `A > 0` and `m_*` such that for `n, k, r, h, c ≥ m_*` with `k ≤ n`,
`C^{−1} k ≤ r² ≤ C k`, `r ≤ C (h∧c)` and `(h,c) ∈ [C^{−1} n^{1/2}, C n^{1/2}]²`:
`P(sup_{j ∈ [1, J_{n,k,r}^{h,c}]} |X(−j,−1)| ≤ A n^{1/2} | E_{n,k,r}^{h,c}) ≥ 1 − q`. -/
theorem corner_local_reg (RT : Imported.RenewalTauberian) (C : ℝ) (hC : 1 < C) (q : ℝ)
    (hq0 : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∃ m₀ : ℕ, ∀ n k r h c : ℕ, m₀ ≤ n → m₀ ≤ k → m₀ ≤ r → m₀ ≤ h → m₀ ≤ c →
      k ≤ n → (k : ℝ) ≤ C * (r : ℝ) ^ 2 → (r : ℝ) ^ 2 ≤ C * k → (r : ℝ) ≤ C * (min h c : ℕ) →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      1 - q ≤ ((mu p)[{X | ∀ j, 1 ≤ j → j ≤ cornerJ n k r h c X →
        ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)} | cornerE n k r h c]).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨ψ₀, hψpos, hψsv, hψ⟩ :=
    I_reg_var_repr (P' := Cc.P) Shi Shi2 Sup MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp1
  obtain ⟨B, hBC, hc2i⟩ := corner_to_interval hSC hLC hHJ hNA hp0 hp1 Shi Shi2 Sup MU MC ML RT
    C hC (1 / 2) (by norm_num)
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ B := by linarith
    exact_mod_cast this
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  obtain ⟨Kc, hKc, m₁, hcmp⟩ := cr_olE_le_cornerE hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
    hψpos hψsv hψ Sup MU MC ML MS C hC B hB1
  set α : ℝ := q / (2 * Kc + 1) with hαdef
  have hα : 0 < α := by positivity
  have hαK : 2 * α * Kc ≤ q := by
    rw [hαdef]
    have : 2 * (q / (2 * Kc + 1)) * Kc = q * (2 * Kc / (2 * Kc + 1)) := by ring
    rw [this]
    have : 2 * Kc / (2 * Kc + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  set D : ℝ := 1 + B * C with hDdef
  have hD1 : 1 ≤ D := by have : 0 ≤ (B : ℝ) * C := by positivity
                         linarith
  set C₁ : ℝ := C * D with hC₁def
  have hC₁ : 1 < C₁ := by rw [hC₁def]; nlinarith
  obtain ⟨A, hA, NI, hI⟩ := cr_interval_gen hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA
    MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 C₁ D hC₁ hD1 α hα
  obtain ⟨NP, hpos⟩ := cr_olE_pos hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS hp0 hp1 C₁ hC₁
  refine ⟨A * D, by positivity, max (max m₁ NI) (max NP 1), ?_⟩
  intro n k r h c hn hk hr hh hc hkn hkC hrk hrC hh1 hh2 hc1 hc2
  have hm₁ : ∀ x, max (max m₁ NI) (max NP 1) ≤ x → m₁ ≤ x := fun x hx =>
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hnI : NI ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnP : NP ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have h1x : ∀ x, max (max m₁ NI) (max NP 1) ≤ x → 1 ≤ x := fun x hx =>
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)
  have hn1 := h1x n hn
  have hr1 := h1x r hr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  set E := cornerE n k r h c with hEdef
  set n' := n + B * r ^ 2 with hn'def
  set k' := B * r ^ 2 with hk'def
  set Eb := olE n' k' (B * r) h c with hEbdef
  have hk'n' : k' < n' := by omega
  have hnk' : n' - k' = n := by omega
  have hcmp' := hcmp n k r h c (hm₁ n hn) (hm₁ k hk) (hm₁ r hr) (hm₁ h hh) (hm₁ c hc) hkn hkC hrk
    hrC hh1 hh2 hc1 hc2
  -- `n' ≤ D n`
  have hn'D : (n' : ℝ) ≤ D * n := by
    have e1 : (n' : ℝ) = n + B * (r : ℝ) ^ 2 := by rw [hn'def, hk'def]; push_cast; ring
    have e2 : (B : ℝ) * (r : ℝ) ^ 2 ≤ B * (C * n) :=
      mul_le_mul_of_nonneg_left (hrk.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hkn)
        hC0.le)) (by positivity)
    rw [e1, hDdef]; nlinarith
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have hsn' : √(n' : ℝ) ≤ D * √(n : ℝ) := cr_sqrt_le D hD1 hn'D
  have hsnn' : √(n : ℝ) ≤ √(n' : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ n' by omega))
  have hb1 : ∀ x : ℝ, √(n : ℝ) / C ≤ x → √(n' : ℝ) / C₁ ≤ x := by
    intro x hx
    refine le_trans ?_ hx
    rw [hC₁def, div_le_div_iff₀ (by positivity) hC0]
    have : √(n' : ℝ) * C ≤ D * √(n : ℝ) * C := mul_le_mul_of_nonneg_right hsn' hC0.le
    nlinarith
  have hb2 : ∀ x : ℝ, x ≤ C * √(n : ℝ) → x ≤ C₁ * √(n' : ℝ) := by
    intro x hx
    refine hx.trans ?_
    rw [hC₁def]
    have : C * √(n : ℝ) ≤ C * √(n' : ℝ) := mul_le_mul_of_nonneg_left hsnn' hC0.le
    have : C * √(n' : ℝ) ≤ C * D * √(n' : ℝ) := by
      have := Real.sqrt_nonneg (n' : ℝ); nlinarith
    linarith
  have hDk : (n' : ℝ) ≤ D * (n' - k' : ℕ) := by rw [hnk']; exact hn'D
  have hIb := hI n' (le_trans hnI (by omega)) k' (B * r) h c hDk (hb1 _ hh1) (hb2 _ hh2)
    (hb1 _ hc1) (hb2 _ hc2)
  have hEbpos := hpos n' (le_trans hnP (by omega)) k' (B * r) h c hk'n'
    (Nat.one_le_iff_ne_zero.2 (by positivity)) (hb1 _ hh1) (hb2 _ hh2) (hb1 _ hc1) (hb2 _ hc2)
  have he : 0 < (mu p E).toReal := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hEm : MeasurableSet E := by
    rw [hEdef, cl_cornerE_eq]
    exact Finset.measurableSet_biUnion _ fun j hj =>
      (cl_depOn_cornerJ n k r h c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).measurableSet
  -- the bad event
  set s : ℝ := A * D * √(n : ℝ) with hsdef
  set Bc : Set Seq := {X | ∃ j, 1 ≤ j ∧ j ≤ cornerJ n k r h c X ∧
    s < ((window X (-(j : ℤ)) (-1)).length : ℝ)} with hBcdef
  have hset : {X | ∀ j, 1 ≤ j → j ≤ cornerJ n k r h c X →
      ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * D * √(n : ℝ)} = Bcᶜ := by
    ext X; simp only [hBcdef, hsdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_and, not_lt]
  rw [hset]
  set S : ℕ → Set Seq := fun j => {X | cornerJ n k r h c X = j} ∩ cr_bB j s with hSdef
  have hSdep : ∀ j, j ≤ n → DepOn (Finset.Icc (-(j : ℤ)) (-1)) (S j) := fun j hj X X' hXX => by
    simp only [hSdef, Set.mem_inter_iff]
    rw [cl_depOn_cornerJ n k r h c hj X X' hXX, cr_depOn_bB j s X X' hXX]
  have hSd : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) S := by
    intro i _ j _ hne
    exact Set.disjoint_left.2 fun X h1 h2 => hne (h1.1.symm.trans h2.1)
  have hSEd : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) fun j => S j ∩ Eb :=
    fun i hi j hj hne => (hSd hi hj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hEbm : MeasurableSet Eb := (cl_depOn_olE _ _ _ _ _).measurableSet
  have hsub1 : E ∩ Bc ⊆ ⋃ j ∈ Finset.range (n + 1), S j := by
    rintro X ⟨hXE, i, hi1, hiJ, hil⟩
    rw [hEdef, cl_cornerE_eq] at hXE
    obtain ⟨j, hj, hJ⟩ := Set.mem_iUnion₂.1 hXE
    exact Set.mem_iUnion₂.2 ⟨j, hj, hJ, i, hJ ▸ hiJ, hil⟩
  have hsub2 : (⋃ j ∈ Finset.range (n + 1), (S j ∩ Eb)) ⊆ Eb ∩ cr_BI n' k' (A * √(n' : ℝ)) := by
    intro X hX
    obtain ⟨j, hj, ⟨hJ, i, hij, hil⟩, hXb⟩ := Set.mem_iUnion₂.1 hX
    simp only [Finset.mem_range] at hj
    refine ⟨hXb, i, ?_, ?_⟩
    · have hP : n' - k' ≤ olP X n' k' ∧ clRen X (olP X n' k') :=
        Nat.findGreatest_of_ne_zero (P := fun j => n' - k' ≤ j ∧ clRen X j) rfl hXb.1.ne'
      omega
    · have : A * √(n' : ℝ) ≤ s := by
        rw [hsdef, mul_assoc]; exact mul_le_mul_of_nonneg_left hsn' hA.le
      linarith
  have hS2 : ∀ j ∈ Finset.range (n + 1), (1 - 1 / 2) * (mu p (S j)).toReal ≤
      (mu p (S j ∩ Eb)).toReal := fun j hj =>
    hc2i n k r h c hr1 hkC j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (S j)
      (hSdep j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) Set.inter_subset_left
  have hsum1 : (mu p (E ∩ Bc)).toReal ≤ ∑ j ∈ Finset.range (n + 1), (mu p (S j)).toReal := by
    rw [← measureReal_def]
    exact (measureReal_mono hsub1 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hsum2 : ∑ j ∈ Finset.range (n + 1), (mu p (S j ∩ Eb)).toReal ≤
      (mu p (Eb ∩ cr_BI n' k' (A * √(n' : ℝ)))).toReal := by
    simp only [← measureReal_def]
    rw [← measureReal_biUnion_finset hSEd (fun j hj =>
      ((hSdep j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).measurableSet).inter hEbm)
      (fun _ _ => measure_ne_top _ _)]
    exact measureReal_mono hsub2 (measure_ne_top _ _)
  have hfin : (mu p (E ∩ Bc)).toReal ≤ q * (mu p E).toReal := by
    have h1 := Finset.sum_le_sum hS2
    rw [← Finset.mul_sum] at h1
    have : (mu p (E ∩ Bc)).toReal ≤ 2 * (α * (Kc * (mu p E).toReal)) := by
      have := mul_le_mul_of_nonneg_left hcmp' hα.le
      linarith
    nlinarith
  refine cr_cond_of p hEm (ENNReal.toReal_pos_iff.1 he).1.ne' hq0.le ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (E ∩ Bc)),
    ← ENNReal.ofReal_toReal (measure_ne_top (mu p) E), ← ENNReal.ofReal_mul hq0.le]
  exact ENNReal.ofReal_le_ofReal hfin

end Tight

end FK2
end GMS
