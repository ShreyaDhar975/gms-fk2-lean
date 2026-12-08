import FV.BrownianDip1

/-!
# FV §2.4, step (A) of Lemma 7 — Brownian germ estimates via Borel–Cantelli

Along the fixed super-exponentially fast scales `h_n = e_n²`, `e_n = 2^{-n²}`:

* `fva2d_bes3_germ`: for a 3-dimensional Brownian motion `X`, a.s. `|X(h_n)| ≤ 6 e_n` for
  infinitely many `n`;
* `fva2d_left_dip`: for a Brownian motion `β`, a fixed time `t > 0`, an infinite set `N ⊆ ℕ`
  and `c > 0`, a.s. `β(t − h_n) − β(t) < −c e_n` for infinitely many `n ∈ N`.

Both follow from the two Borel–Cantelli lemmas (no Blumenthal 0-1 law is needed): the increments
over the disjoint scale-shells are independent with uniformly positive probabilities, while
the remainders are controlled by Chebyshev and `h_{n+1}/h_n ≤ 4^{-(n+1)}`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

/-! ## Scales -/

/-- `e_n = 2^{-n²}`. -/
def fva2d_e (n : ℕ) : ℝ := (1 / 2) ^ (n ^ 2)

/-- `h_n = e_n²`. -/
def fva2d_h (n : ℕ) : ℝ≥0 := ⟨fva2d_e n ^ 2, by positivity⟩

lemma fva2d_e_pos (n : ℕ) : 0 < fva2d_e n := by unfold fva2d_e; positivity

@[simp] lemma fva2d_h_coe (n : ℕ) : ((fva2d_h n : ℝ≥0) : ℝ) = fva2d_e n ^ 2 := rfl

lemma fva2d_h_pos (n : ℕ) : 0 < fva2d_h n := by
  rw [← NNReal.coe_pos, fva2d_h_coe]; have := fva2d_e_pos n; positivity

lemma fva2d_e_succ (n : ℕ) : fva2d_e (n + 1) = fva2d_e n * (1 / 2) ^ (2 * n + 1) := by
  unfold fva2d_e
  rw [← pow_add]; congr 1; ring

lemma fva2d_h_succ_le (n : ℕ) : fva2d_e (n + 1) ^ 2 ≤ fva2d_e n ^ 2 * (1 / 4) ^ (n + 1) := by
  rw [fva2d_e_succ, mul_pow]
  have h1 : ((1 : ℝ) / 2) ^ (2 * n + 1) ≤ (1 / 2) ^ (n + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (((1 : ℝ) / 2) ^ (2 * n + 1)) ^ 2 ≤ ((1 / 2) ^ (n + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (((1 : ℝ) / 2) ^ (n + 1)) ^ 2 = (1 / 4) ^ (n + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have := fva2d_e_pos n
  rw [h3] at h2
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma fva2d_h_succ_le_quarter (n : ℕ) : fva2d_e (n + 1) ^ 2 ≤ fva2d_e n ^ 2 / 4 := by
  have := fva2d_h_succ_le n
  have h : ((1 : ℝ) / 4) ^ (n + 1) ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have := fva2d_e_pos n
  nlinarith

lemma fva2d_h_anti {n m : ℕ} (h : n ≤ m) : fva2d_h m ≤ fva2d_h n := by
  rw [← NNReal.coe_le_coe, fva2d_h_coe, fva2d_h_coe]
  unfold fva2d_e
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

lemma fva2d_tendsto_e : Tendsto fva2d_e atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun n => (fva2d_e_pos n).le) (fun n => ?_) h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

lemma fva2d_tendsto_h : Tendsto (fun n => (fva2d_h n : ℝ)) atTop (𝓝 0) := by
  have := fva2d_tendsto_e.pow 2
  simpa using this

/-! ## Generic tools -/

section tools

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Independent Gaussian processes are jointly Gaussian. -/
lemma fva2d_jointGauss {ι : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsGaussianProcess (B i) P) (hind : iIndepFun (fun i ω t => B i t ω) P) :
    IsGaussianProcess (fun p : ι × ℝ≥0 => B p.1 p.2) P := by
  classical
  refine ⟨fun I => ?_⟩
  let J : Finset ℝ≥0 := I.image Prod.snd
  have hY : HasGaussianLaw (fun ω (i : ι) => J.restrict (B i · ω)) P := by
    refine iIndepFun.hasGaussianLaw (X := fun i ω => J.restrict (B i · ω))
      (fun i => (hB i).hasGaussianLaw J) ?_
    exact hind.comp (fun _ (g : ℝ≥0 → ℝ) => J.restrict g) (fun _ => Finset.measurable_restrict _)
  let L : (ι → J → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun x p := x p.1.1 ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
  have : (fun ω => I.restrict (fun p : ι × ℝ≥0 => B p.1 p.2 ω)) =
      L ∘ (fun ω (i : ι) => J.restrict (B i · ω)) := by
    ext ω p; rfl
  rw [this]
  exact hY.map L

/-- Preimages of measurable sets under independent random variables are independent. -/
lemma fva2d_iIndepSet {β : Type*} [MeasurableSpace β] {Y : ℕ → Ω → β} (h : iIndepFun Y P)
    {A : ℕ → Set β} (hA : ∀ n, MeasurableSet (A n)) : iIndepSet (fun n => Y n ⁻¹' A n) P := by
  rw [iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).1 h) fun n => ?_
  refine MeasurableSpace.generateFrom_le fun s hs => ?_
  rw [Set.mem_singleton_iff] at hs
  exact hs ▸ ⟨A n, hA n, rfl⟩

/-- Positivity of a Gaussian lower tail. -/
lemma fva2d_gauss_pos (C : ℝ) : 0 < gaussianReal 0 1 (Iio (-C)) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) h
  simp at this

/-- Gaussian lower-tail bound, uniform in the variance. -/
lemma fva2d_gauss_lower {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0)
    {y C : ℝ} (hy : y ≤ C * √(v : ℝ)) : gaussianReal 0 1 (Iio (-C)) ≤ P {ω | X ω < -y} := by
  have hsv : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  calc gaussianReal 0 1 (Iio (-C))
      = gaussianReal 0 v (Iio (-(C * √(v : ℝ)))) := by
        rw [hmap, Measure.map_apply (by fun_prop) measurableSet_Iio]
        congr 1
        ext x
        simp only [mem_Iio, mem_preimage]
        constructor
        · intro h; nlinarith
        · intro h; by_contra h'; push Not at h'; nlinarith
    _ = P (X ⁻¹' Iio (-(C * √(v : ℝ)))) := by
        rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iio]
    _ ≤ P {ω | X ω < -y} := measure_mono fun ω h => by
        simp only [mem_preimage, mem_Iio] at h
        simp only [mem_ofPred_eq]; linarith

/-- Chebyshev for a centred Gaussian. -/
lemma fva2d_cheb [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {c : ℝ} (hc : 0 < c) : P {ω | c ≤ |X ω|} ≤ ENNReal.ofReal (v / c ^ 2) := by
  have h1 := meas_ge_le_variance_div_sq (μ := P) hX.hasGaussianLaw.memLp_two hc
  rw [hX.integral_eq, integral_id_gaussianReal, hX.variance_eq, variance_id_gaussianReal] at h1
  simpa using h1

lemma fva2d_tsum_ne_top {u : ℕ → ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, u n ≤ ENNReal.ofReal (K * (1 / 4) ^ n)) : ∑' n, u n ≠ ∞ := by
  have hs : Summable fun n : ℕ => K * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_ne_top

lemma fva2d_tsum_eq_top {u : ℕ → ℝ≥0∞} {S : Set ℕ} (hS : S.Infinite) {κ : ℝ≥0∞} (hκ : κ ≠ 0)
    (h : ∀ n ∈ S, κ ≤ u n) : ∑' n, u n = ∞ := by
  have := hS.to_subtype
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞) = ∑' _ : S, κ := (ENNReal.tsum_const_eq_top_of_ne_zero hκ).symm
    _ ≤ ∑' n : S, u n := tsum_le_tsum fun n => h n n.2
    _ ≤ ∑' n, u n := tsum_comp_le_tsum_of_injective Subtype.val_injective u

lemma fva2d_measurableSet_limsup {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n)) :
    MeasurableSet (limsup s atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hs i

/-- Covariance of two increments of a pre-Brownian motion. -/
lemma fva2d_cov_incr {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (a b c d : ℝ≥0) :
    cov[fun ω => B a ω - B b ω, fun ω => B c ω - B d ω; P] =
      ((min a c : ℝ≥0) : ℝ) - ((min a d : ℝ≥0) : ℝ) - ((min b c : ℝ≥0) : ℝ) +
        ((min b d : ℝ≥0) : ℝ) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm : ∀ t, MemLp (B t) 2 P := fun t => (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  rw [covariance_fun_sub_fun_sub (hm a) (hm b) (hm c) (hm d), hB.covariance_eval,
    hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]

lemma fva2d_cov_shell_anti {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s : ℕ → ℝ≥0}
    (hs : Antitone s) {n m : ℕ} (hnm : n ≠ m) :
    cov[fun ω => B (s n) ω - B (s (n + 1)) ω, fun ω => B (s m) ω - B (s (m + 1)) ω; P] = 0 := by
  rw [fva2d_cov_incr hB]
  rcases lt_or_gt_of_ne hnm with h | h
  · have h1 : s m ≤ s (n + 1) := hs (by omega)
    have h2 : s (m + 1) ≤ s m := hs (by omega)
    have h3 : s (n + 1) ≤ s n := hs (by omega)
    rw [min_eq_right (h1.trans h3), min_eq_right (h2.trans (h1.trans h3)), min_eq_right h1,
      min_eq_right (h2.trans h1)]
    ring
  · have h1 : s n ≤ s (m + 1) := hs (by omega)
    have h2 : s (m + 1) ≤ s m := hs (by omega)
    have h3 : s (n + 1) ≤ s n := hs (by omega)
    rw [min_eq_left (h1.trans h2), min_eq_left h1, min_eq_left (h3.trans (h1.trans h2)),
      min_eq_left (h3.trans h1)]
    ring

lemma fva2d_cov_shell_mono {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s : ℕ → ℝ≥0}
    (hs : Monotone s) {n m : ℕ} (hnm : n ≠ m) :
    cov[fun ω => B (s n) ω - B (s (n + 1)) ω, fun ω => B (s m) ω - B (s (m + 1)) ω; P] = 0 := by
  rw [fva2d_cov_incr hB]
  rcases lt_or_gt_of_ne hnm with h | h
  · have h1 : s (n + 1) ≤ s m := hs (by omega)
    have h2 : s m ≤ s (m + 1) := hs (by omega)
    have h3 : s n ≤ s (n + 1) := hs (by omega)
    rw [min_eq_left (h3.trans h1), min_eq_left (h3.trans (h1.trans h2)), min_eq_left h1,
      min_eq_left (h1.trans h2)]
    ring
  · have h1 : s (m + 1) ≤ s n := hs (by omega)
    have h2 : s m ≤ s (m + 1) := hs (by omega)
    have h3 : s n ≤ s (n + 1) := hs (by omega)
    rw [min_eq_right (h2.trans h1), min_eq_right h1, min_eq_right (h2.trans (h1.trans h3)),
      min_eq_right (h1.trans h3)]
    ring

/-- **Second Borel–Cantelli**, for a.e.-measurable independent random variables. -/
lemma fva2d_bc2 {β : Type*} [MeasurableSpace β] {Y : ℕ → Ω → β} (hY : ∀ n, AEMeasurable (Y n) P)
    (hind : iIndepFun Y P) {A : ℕ → Set β} (hA : ∀ n, MeasurableSet (A n))
    (hsum : ∑' n, P (Y n ⁻¹' A n) = ∞) : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, Y n ω ∈ A n := by
  have hm : ∀ n, Y n =ᵐ[P] (hY n).mk := fun n => (hY n).ae_eq_mk
  have hind' : iIndepFun (fun n => (hY n).mk) P := hind.congr hm
  have := hind.isProbabilityMeasure
  have hs : ∀ n, MeasurableSet ((hY n).mk ⁻¹' A n) := fun n => (hY n).measurable_mk (hA n)
  have heq : ∀ n, P ((hY n).mk ⁻¹' A n) = P (Y n ⁻¹' A n) := fun n =>
    measure_congr (by filter_upwards [hm n] with ω hω; simp [mem_preimage, hω])
  have h1 := measure_limsup_eq_one hs (fva2d_iIndepSet hind' hA) (by simp_rw [heq]; exact hsum)
  have h2 : ∀ᵐ ω ∂P, ω ∈ limsup (fun n => (hY n).mk ⁻¹' A n) atTop := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (fva2d_measurableSet_limsup hs)).2 h1
  filter_upwards [h2, ae_all_iff.2 hm] with ω h2 h3
  rw [mem_limsup_iff_frequently_mem] at h2
  exact h2.mono fun n hn => by simpa [mem_preimage, h3 n] using hn

/-- **First Borel–Cantelli** (no measurability needed). -/
lemma fva2d_bc1 {p : ℕ → Ω → Prop} (h : ∑' n, P {ω | p n ω} ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ¬ p n ω := by
  have := measure_setOfPred_frequently_eq_zero h
  rw [ae_iff]
  simp only [Filter.not_eventually, not_not]
  exact this

lemma fva2d_one_sub_le [IsProbabilityMeasure P] (S : Set Ω) : 1 - P Sᶜ ≤ P S := by
  have : (1 : ℝ≥0∞) ≤ P S + P Sᶜ := by
    rw [← measure_univ (μ := P), ← union_compl_self S]
    exact measure_union_le _ _
  exact tsub_le_iff_right.2 this

end tools

section germ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma fva2d_nndist_le {a b : ℝ≥0} (h : b ≤ a) : ((nndist a.1 b.1 : ℝ≥0) : ℝ) ≤ a.1 := by
  rw [coe_nndist, Real.dist_eq, abs_of_nonneg (by simpa using h)]
  linarith [b.2]

/-- **Germ of the 3-dimensional Bessel process along `h_n`**: a.s. `|X(h_n)| ≤ 6 e_n` i.o. -/
theorem fva2d_bes3_germ {X : Fin 3 → ℝ≥0 → Ω → ℝ} (hX : ∀ i, IsPreBrownianReal (X i) P)
    (hind : iIndepFun (fun i ω t => X i t ω) P) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, √(∑ i, X i (fva2d_h n) ω ^ 2) ≤ 6 * fva2d_e n := by
  classical
  have hG := fva2d_jointGauss (fun i => (hX i).isGaussianProcess) hind
  let D : ℕ → Fin 3 → Ω → ℝ := fun n i ω => X i (fva2d_h n) ω - X i (fva2d_h (n + 1)) ω
  have hmD : ∀ n i, AEMeasurable (D n i) P := fun n i =>
    ((hX i).aemeasurable _).sub ((hX i).aemeasurable _)
  have hmem : ∀ i t, MemLp (X i t) 2 P := fun i t =>
    ((hX i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hindD : iIndepFun (fun n ω i => D n i ω) P := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := D) ?_ hmD ?_
    · refine hG.of_isGaussianProcess fun p => ⟨{(p.2, fva2d_h p.1), (p.2, fva2d_h (p.1 + 1))},
        { toFun x := x ⟨(p.2, fva2d_h p.1), by simp⟩ - x ⟨(p.2, fva2d_h (p.1 + 1)), by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, fun ω => by simp [D]⟩
    · intro n m hnm i j
      by_cases hij : i = j
      · subst hij
        exact fva2d_cov_shell_anti (hX i) (fun a b hab => fva2d_h_anti hab) hnm
      · have h := (hind.indepFun hij).comp
          (φ := fun g : ℝ≥0 → ℝ => g (fva2d_h n) - g (fva2d_h (n + 1)))
          (ψ := fun g : ℝ≥0 → ℝ => g (fva2d_h m) - g (fva2d_h (m + 1))) (by fun_prop) (by fun_prop)
        exact h.covariance_eq_zero ((hmem i _).sub (hmem i _)) ((hmem j _).sub (hmem j _))
  -- the independent events
  let A : ℕ → Set (Fin 3 → ℝ) := fun n => {x | ∀ i, |x i| < 2 * fva2d_e n}
  have hA : ∀ n, MeasurableSet (A n) := fun n => by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
  have hPA : ∀ n, 1 - ENNReal.ofReal (3 / 4) ≤ P ((fun ω i => D n i ω) ⁻¹' A n) := by
    intro n
    refine le_trans ?_ (fva2d_one_sub_le _)
    refine tsub_le_tsub_left ?_ 1
    have hsub : ((fun ω i => D n i ω) ⁻¹' A n)ᶜ ⊆ ⋃ i, {ω | 2 * fva2d_e n ≤ |D n i ω|} := by
      intro ω hω
      simp only [mem_compl_iff, mem_preimage, A, mem_ofPred_eq, not_forall, not_lt] at hω
      obtain ⟨i, hi⟩ := hω
      exact mem_iUnion.2 ⟨i, hi⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have hi : ∀ i, P {ω | 2 * fva2d_e n ≤ |D n i ω|} ≤ ENNReal.ofReal (1 / 4) := by
      intro i
      have he := fva2d_e_pos n
      refine (fva2d_cheb ((hX i).hasLaw_sub _ _) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have := fva2d_nndist_le (a := fva2d_h n) (b := fva2d_h (n + 1)) (fva2d_h_anti (by omega))
      have hh : (fva2d_h n).1 = fva2d_e n ^ 2 := rfl
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hκ : (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 4) ≠ 0 := by
    refine (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have h1 := fva2d_bc2 (Y := fun n ω i => D n i ω) (fun n => AEMeasurable.of_eval (hmD n))
    hindD hA (fva2d_tsum_eq_top Set.infinite_univ hκ fun n _ => hPA n)
  -- the remainders
  have h2 := fva2d_bc1 (P := P) (p := fun n ω => ∃ i, fva2d_e n ≤ |X i (fva2d_h (n + 1)) ω|)
    ?_
  swap
  · refine fva2d_tsum_ne_top (K := 3) (by norm_num) fun n => ?_
    have hsub : {ω | ∃ i, fva2d_e n ≤ |X i (fva2d_h (n + 1)) ω|} =
        ⋃ i, {ω | fva2d_e n ≤ |X i (fva2d_h (n + 1)) ω|} := by ext; simp
    rw [hsub]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hi : ∀ i, P {ω | fva2d_e n ≤ |X i (fva2d_h (n + 1)) ω|} ≤
        ENNReal.ofReal ((1 / 4) ^ n) := by
      intro i
      have he := fva2d_e_pos n
      refine (fva2d_cheb ((hX i).hasLaw_eval _) he).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [fva2d_h_coe, div_le_iff₀ (by positivity)]
      have := fva2d_h_succ_le n
      have h4 : ((1 : ℝ) / 4) ^ (n + 1) ≤ (1 / 4) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      nlinarith [sq_nonneg (fva2d_e n)]
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  filter_upwards [h1, h2] with ω h1 h2
  refine (h1.and_eventually h2).mono fun n ⟨hA', hC⟩ => ?_
  push Not at hC
  simp only [A, mem_ofPred_eq, D] at hA'
  have he := fva2d_e_pos n
  have hb : ∀ i, X i (fva2d_h n) ω ^ 2 ≤ 9 * fva2d_e n ^ 2 := fun i => by
    have h3 := hA' i
    have h4 := hC i
    have : |X i (fva2d_h n) ω| ≤ 3 * fva2d_e n := by
      calc |X i (fva2d_h n) ω| = |(X i (fva2d_h n) ω - X i (fva2d_h (n + 1)) ω) +
          X i (fva2d_h (n + 1)) ω| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 3 * fva2d_e n := by linarith
    rw [← sq_abs]
    nlinarith [abs_nonneg (X i (fva2d_h n) ω)]
  have hsum : ∑ i, X i (fva2d_h n) ω ^ 2 ≤ (6 * fva2d_e n) ^ 2 := by
    calc ∑ i, X i (fva2d_h n) ω ^ 2 ≤ ∑ _i : Fin 3, 9 * fva2d_e n ^ 2 :=
          Finset.sum_le_sum fun i _ => hb i
      _ ≤ (6 * fva2d_e n) ^ 2 := by simp; nlinarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsum⟩

lemma fva2d_nndist_sub_le (t h : ℝ≥0) : ((nndist (t - h).1 t.1 : ℝ≥0) : ℝ) ≤ h.1 := by
  rw [coe_nndist, Real.dist_eq]
  have h1 : ((t - h : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast tsub_le_self
  have h2 : (t : ℝ) ≤ (t - h : ℝ≥0) + h := by exact_mod_cast le_tsub_add
  rw [abs_le]
  constructor <;> simp only [NNReal.val_eq_coe] <;> linarith [h.2]

/-- **A Brownian motion dips at the left of a fixed time** along any infinite set of scales:
a.s. `β(t − h_n) − β(t) < −c e_n` for infinitely many `n ∈ N`. -/
theorem fva2d_left_dip {β : ℝ≥0 → Ω → ℝ} (hβ : IsPreBrownianReal β P) {t : ℝ≥0} (ht : 0 < t)
    {N : Set ℕ} (hN : N.Infinite) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, n ∈ N ∧ β (t - fva2d_h n) ω - β t ω < -(c * fva2d_e n) := by
  classical
  let s : ℕ → ℝ≥0 := fun n => t - fva2d_h n
  have hs : Monotone s := fun a b hab => tsub_le_tsub_left (fva2d_h_anti hab) t
  let J : ℕ → Ω → ℝ := fun n ω => β (s n) ω - β (s (n + 1)) ω
  have hmJ : ∀ n, AEMeasurable (J n) P := fun n => (hβ.aemeasurable _).sub (hβ.aemeasurable _)
  have hindJ : iIndepFun J P := by
    have h0 : iIndepFun (fun n ω (_ : Unit) => J n ω) P := by
      refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := fun n _ => J n) ?_
        (fun n _ => hmJ n) ?_
      · refine hβ.isGaussianProcess.of_isGaussianProcess fun p => ⟨{s p.1, s (p.1 + 1)},
          { toFun x := x ⟨s p.1, by simp⟩ - x ⟨s (p.1 + 1), by simp⟩
            map_add' x y := by simp; abel
            map_smul' c x := by simp; ring }, fun ω => by simp [J]⟩
      · intro n m hnm _ _
        exact fva2d_cov_shell_mono hβ hs hnm
    exact h0.comp (fun _ f => f ()) (fun _ => measurable_pi_apply _)
  -- the good scales
  obtain ⟨n1, hn1⟩ : ∃ n1, ∀ n ≥ n1, fva2d_h n ≤ t := by
    have := (fva2d_tendsto_h.eventually (gt_mem_nhds (show (0 : ℝ) < t from ht)))
    obtain ⟨n1, hn1⟩ := eventually_atTop.1 this
    exact ⟨n1, fun n hn => by have := hn1 n hn; exact_mod_cast this.le⟩
  let N' : Set ℕ := {n | n ∈ N ∧ fva2d_h n ≤ t}
  have hN' : N'.Infinite :=
    (hN.sdiff (Set.finite_lt_nat n1)).mono fun n (hn : n ∈ N \ {i | i < n1}) =>
      ⟨hn.1, hn1 n (not_lt.1 hn.2)⟩
  let A : ℕ → Set ℝ := fun n => if n ∈ N' then Iio (-(2 * c * fva2d_e n)) else ∅
  have hA : ∀ n, MeasurableSet (A n) := fun n => by
    simp only [A]; split_ifs
    · exact measurableSet_Iio
    · exact MeasurableSet.empty
  have hκ : gaussianReal 0 1 (Iio (-(3 * c))) ≠ 0 := (fva2d_gauss_pos _).ne'
  have hPA : ∀ n ∈ N', gaussianReal 0 1 (Iio (-(3 * c))) ≤ P (J n ⁻¹' A n) := by
    intro n hn
    have hnt : fva2d_h n ≤ t := hn.2
    have he := fva2d_e_pos n
    have hq := fva2d_h_succ_le_quarter n
    have hv : ((nndist (s n).1 (s (n + 1)).1 : ℝ≥0) : ℝ) = fva2d_e n ^ 2 - fva2d_e (n + 1) ^ 2 := by
      have h1 : fva2d_h (n + 1) ≤ t := (fva2d_h_anti (by omega)).trans hnt
      rw [coe_nndist, Real.dist_eq]
      simp only [s, NNReal.val_eq_coe, NNReal.coe_sub hnt, NNReal.coe_sub h1, fva2d_h_coe]
      rw [abs_of_nonpos (by nlinarith)]
      ring
    have hv0 : nndist (s n).1 (s (n + 1)).1 ≠ 0 := by
      intro h0
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
      simp only [hv, NNReal.coe_zero] at this
      nlinarith
    have hsq : 2 * fva2d_e n / 3 ≤ √((nndist (s n).1 (s (n + 1)).1 : ℝ≥0) : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [hv]; nlinarith)
    have hy : 2 * c * fva2d_e n ≤ 3 * c * √((nndist (s n).1 (s (n + 1)).1 : ℝ≥0) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 3 * c by positivity)
      linarith
    have := fva2d_gauss_lower (hβ.hasLaw_sub (s n) (s (n + 1))) hv0 hy
    have hset : J n ⁻¹' A n = {ω | (β (s n) - β (s (n + 1))) ω < -(2 * c * fva2d_e n)} := by
      ext ω; simp [A, hn, J]
    rw [hset]
    exact this
  have h1 := fva2d_bc2 hmJ hindJ hA (fva2d_tsum_eq_top hN' hκ hPA)
  -- the remainders
  have h2 := fva2d_bc1 (P := P)
    (p := fun n ω => c * fva2d_e n ≤ |β (s (n + 1)) ω - β t ω|) ?_
  swap
  · refine fva2d_tsum_ne_top (K := 1 / c ^ 2) (by positivity) fun n => ?_
    have he := fva2d_e_pos n
    refine (fva2d_cheb (hβ.hasLaw_sub (s (n + 1)) t) (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h3 := fva2d_nndist_sub_le t (fva2d_h (n + 1))
    have hh : (fva2d_h (n + 1)).1 = fva2d_e (n + 1) ^ 2 := rfl
    have h4 := fva2d_h_succ_le n
    have h5 : ((1 : ℝ) / 4) ^ (n + 1) ≤ (1 / 4) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [div_le_iff₀ (by positivity)]
    have : 1 / c ^ 2 * (1 / 4) ^ n * (c * fva2d_e n) ^ 2 = (1 / 4) ^ n * fva2d_e n ^ 2 := by
      field_simp
    rw [this]
    nlinarith [sq_nonneg (fva2d_e n)]
  filter_upwards [h1, h2] with ω h1 h2
  refine (h1.and_eventually h2).mono fun n ⟨hA', hC⟩ => ?_
  push Not at hC
  have hn : n ∈ N' := by
    by_contra hn
    simp [A, hn] at hA'
  simp only [A, hn, ite_true, mem_Iio, J] at hA'
  refine ⟨hn.1, ?_⟩
  have := (abs_lt.1 hC).2
  show β (s n) ω - β t ω < _
  linarith

end germ

end FV
