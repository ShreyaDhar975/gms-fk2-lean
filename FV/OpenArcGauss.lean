import FV.BrownianDip2

/-!
# Two-sided shifts of four independent Brownian motions (for results 23, 24)

Four independent standard Brownian motions `B 0, …, B 3` define two two-sided Brownian motions
`V a` (`a : Fin 2`): `V a x = B a x` for `x ≥ 0` and `V a x = B (a + 2) (-x)` for `x < 0`
(`fvw_V`). For centres `c a` and choices `(a i, e i)` (`e i = ±1`) of a two-sided motion and a
direction, pairwise distinct, the four processes `s ↦ V (a i) (c + e i s) − V (a i) c` are again
four independent standard Brownian motions (`fvw_B'_bm`, `fvw_B'_indep`).

Proof: everything is a centred Gaussian process (`fva2d_jointGauss`), the covariance of the
two-sided motion is `(|x| + |y| − |x − y|)/2` (`fvw_covV`), which is translation invariant in
the sense of `fvw_k_shift`; independence from vanishing covariances.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

section

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Index of the positive half of the two-sided motion `a`. -/
def fvw_pos (a : Fin 2) : Fin 4 := if a = 0 then 0 else 1
/-- Index of the negative half of the two-sided motion `a`. -/
def fvw_neg (a : Fin 2) : Fin 4 := if a = 0 then 2 else 3

lemma fvw_pos_inj {a b : Fin 2} (h : fvw_pos a = fvw_pos b) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [fvw_pos]
lemma fvw_neg_inj {a b : Fin 2} (h : fvw_neg a = fvw_neg b) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [fvw_neg]
lemma fvw_pos_ne_neg (a b : Fin 2) : fvw_pos a ≠ fvw_neg b := by
  fin_cases a <;> fin_cases b <;> simp [fvw_pos, fvw_neg]

/-- The index `(i, |x|)` of the sample of `V a x`. -/
def fvw_idx (a : Fin 2) (x : ℝ) : Fin 4 × ℝ≥0 :=
  if 0 ≤ x then (fvw_pos a, x.toNNReal) else (fvw_neg a, (-x).toNNReal)

/-- The two-sided motions. -/
def fvw_V (B : Fin 4 → ℝ≥0 → Ω → ℝ) (a : Fin 2) (x : ℝ) (ω : Ω) : ℝ :=
  B (fvw_idx a x).1 (fvw_idx a x).2 ω

lemma fvw_V_eq (B : Fin 4 → ℝ≥0 → Ω → ℝ) (a : Fin 2) (x : ℝ) (ω : Ω) :
    fvw_V B a x ω = if 0 ≤ x then B (fvw_pos a) x.toNNReal ω else B (fvw_neg a) (-x).toNNReal ω := by
  unfold fvw_V fvw_idx; split_ifs <;> rfl

/-- The covariance kernel of the two-sided Brownian motion. -/
def fvw_k (x y : ℝ) : ℝ := (|x| + |y| - |x - y|) / 2

lemma fvw_k_shift (c u v : ℝ) :
    fvw_k (c + u) (c + v) - fvw_k (c + u) c - fvw_k c (c + v) + fvw_k c c = fvw_k u v := by
  unfold fvw_k
  have h1 : c + u - (c + v) = u - v := by ring
  have h2 : c + u - c = u := by ring
  have h3 : c - (c + v) = -v := by ring
  rw [h1, h2, h3, sub_self, abs_neg, abs_zero]
  ring

lemma fvw_k_same {e : ℝ} (he : e = 1 ∨ e = -1) (s t : ℝ≥0) :
    fvw_k (e * s) (e * t) = (min s t : ℝ≥0) := by
  have habs : ∀ x : ℝ, |e * x| = |x| := fun x => by
    rcases he with rfl | rfl <;> simp
  unfold fvw_k
  rw [habs, habs, ← mul_sub, habs, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg, NNReal.coe_min]
  rcases le_total (s : ℝ) t with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring

lemma fvw_k_opp {e : ℝ} (he : e = 1 ∨ e = -1) (s t : ℝ≥0) :
    fvw_k (e * s) (-e * t) = 0 := by
  have habs : ∀ x : ℝ, |e * x| = |x| := fun x => by
    rcases he with rfl | rfl <;> simp
  unfold fvw_k
  have : e * (s : ℝ) - -(e * t) = e * (s + t) := by ring
  rw [habs, neg_mul, abs_neg, habs, this, habs, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg,
    abs_of_nonneg (by positivity)]
  ring

variable {B : Fin 4 → ℝ≥0 → Ω → ℝ}

lemma fvw_memLp (hB : ∀ i, IsPreBrownianReal (B i) P) (i : Fin 4) (t : ℝ≥0) :
    MemLp (B i t) 2 P :=
  ((hB i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

lemma fvw_covG (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (i j : Fin 4) (s t : ℝ≥0) :
    cov[B i s, B j t; P] = if i = j then ((min s t : ℝ≥0) : ℝ) else 0 := by
  split_ifs with h
  · subst h; exact (hB i).covariance_eval s t
  · have hI : IndepFun (B i s) (B j t) P :=
      (hind.indepFun h).comp (φ := fun g : ℝ≥0 → ℝ => g s) (ψ := fun g : ℝ≥0 → ℝ => g t)
        (measurable_pi_apply s) (measurable_pi_apply t)
    exact hI.covariance_eq_zero (fvw_memLp hB i s) (fvw_memLp hB j t)

lemma fvw_covV (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (a b : Fin 2) (x y : ℝ) :
    cov[fvw_V B a x, fvw_V B b y; P] = if a = b then fvw_k x y else 0 := by
  unfold fvw_V fvw_idx
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [hx, hy, ite_true, ite_false]
    <;> rw [fvw_covG hB hind]
  · by_cases hab : a = b
    · subst hab
      simp only [ite_true, NNReal.coe_min, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy, fvw_k,
        abs_of_nonneg hx, abs_of_nonneg hy]
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
      · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
    · simp only [hab, ite_false, if_neg (fun h => hab (fvw_pos_inj h))]
  · have : (fvw_pos a = fvw_neg b) = False := eq_false (fvw_pos_ne_neg a b)
    simp only [this, ite_false]
    split_ifs
    · unfold fvw_k
      rw [abs_of_nonneg hx, abs_of_neg (not_le.1 hy), abs_of_nonneg (by linarith [not_le.1 hy])]
      ring
    · rfl
  · have : (fvw_neg a = fvw_pos b) = False := eq_false (fvw_pos_ne_neg b a).symm
    simp only [this, ite_false]
    split_ifs
    · unfold fvw_k
      rw [abs_of_neg (not_le.1 hx), abs_of_nonneg hy, abs_of_nonpos (by linarith [not_le.1 hx])]
      ring
    · rfl
  · have hx' : 0 ≤ -x := by linarith [not_le.1 hx]
    have hy' : 0 ≤ -y := by linarith [not_le.1 hy]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, NNReal.coe_min, Real.coe_toNNReal _ hx', Real.coe_toNNReal _ hy', fvw_k,
        abs_of_neg (not_le.1 hx), abs_of_neg (not_le.1 hy)]
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
    · simp only [hab, ite_false, if_neg (fun h => hab (fvw_neg_inj h))]

/-- The new processes: `B' i s = V (a i) (c (a i) + e i s) − V (a i) (c (a i))`. -/
def fvw_B' (B : Fin 4 → ℝ≥0 → Ω → ℝ) (a : Fin 4 → Fin 2) (e : Fin 4 → ℝ) (c : Fin 2 → ℝ)
    (i : Fin 4) (s : ℝ≥0) (ω : Ω) : ℝ :=
  fvw_V B (a i) (c (a i) + e i * s) ω - fvw_V B (a i) (c (a i)) ω

lemma fvw_B'_gauss (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (a : Fin 4 → Fin 2) (e : Fin 4 → ℝ)
    (c : Fin 2 → ℝ) :
    IsGaussianProcess (fun q : Fin 4 × ℝ≥0 => fvw_B' B a e c q.1 q.2) P := by
  classical
  have hG := fva2d_jointGauss (fun i => (hB i).isGaussianProcess) hind
  refine hG.of_isGaussianProcess fun q => ?_
  set g1 := fvw_idx (a q.1) (c (a q.1) + e q.1 * q.2)
  set g2 := fvw_idx (a q.1) (c (a q.1))
  exact ⟨{g1, g2},
    { toFun x := x ⟨g1, by simp⟩ - x ⟨g2, by simp⟩
      map_add' x y := by simp; abel
      map_smul' r x := by simp; ring }, fun ω => rfl⟩

lemma fvw_V_memLp (hB : ∀ i, IsPreBrownianReal (B i) P) (a : Fin 2) (x : ℝ) :
    MemLp (fvw_V B a x) 2 P := fvw_memLp hB _ _

lemma fvw_cov_B' (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (a : Fin 4 → Fin 2) (e : Fin 4 → ℝ)
    (c : Fin 2 → ℝ) (i j : Fin 4) (s t : ℝ≥0) :
    cov[fvw_B' B a e c i s, fvw_B' B a e c j t; P] =
      if a i = a j then fvw_k (e i * s) (e j * t) else 0 := by
  have := (hB 0).isGaussianProcess.isProbabilityMeasure
  unfold fvw_B'
  rw [covariance_fun_sub_fun_sub (fvw_V_memLp hB _ _) (fvw_V_memLp hB _ _) (fvw_V_memLp hB _ _)
    (fvw_V_memLp hB _ _), fvw_covV hB hind, fvw_covV hB hind, fvw_covV hB hind, fvw_covV hB hind]
  split_ifs with h
  · rw [h, fvw_k_shift]
  · ring

/-- Admissible choices of a motion and a direction. -/
def fvw_Adm (a : Fin 4 → Fin 2) (e : Fin 4 → ℝ) : Prop :=
  (∀ i, e i = 1 ∨ e i = -1) ∧ ∀ i j, i ≠ j → a i = a j → e j = -e i

lemma fvw_B'_pre (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) {a : Fin 4 → Fin 2} {e : Fin 4 → ℝ}
    (he : fvw_Adm a e) (c : Fin 2 → ℝ) (i : Fin 4) :
    IsPreBrownianReal (fvw_B' B a e c i) P := by
  have := (hB 0).isGaussianProcess.isProbabilityMeasure
  refine ((fvw_B'_gauss hB hind a e c).comp_right (fun s => (i, s))).isPreBrownianReal_of_covariance
    (fun t => ?_) (fun s t hst => ?_)
  · show ∫ ω, (fvw_V B (a i) _ ω - fvw_V B (a i) _ ω) ∂P = 0
    rw [integral_sub ((fvw_V_memLp hB _ _).integrable one_le_two)
      ((fvw_V_memLp hB _ _).integrable one_le_two)]
    simp only [fvw_V, (hB _).integral_eval, sub_self]
  · show cov[fvw_B' B a e c i s, fvw_B' B a e c i t; P] = s
    rw [fvw_cov_B' hB hind, if_pos rfl, fvw_k_same (he.1 i), min_eq_left hst]

lemma fvw_B'_indep (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) {a : Fin 4 → Fin 2} {e : Fin 4 → ℝ}
    (he : fvw_Adm a e) (c : Fin 2 → ℝ) :
    iIndepFun (fun i ω t => fvw_B' B a e c i t ω) P := by
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun _ => ℝ≥0)
    (X := fun i s => fvw_B' B a e c i s)
    ((fvw_B'_gauss hB hind a e c).comp_right (fun q : (_ : Fin 4) × ℝ≥0 => (q.1, q.2)))
    (fun i s => (fvw_B'_pre hB hind he c i).aemeasurable s) (fun i j hij s t => ?_)
  rw [fvw_cov_B' hB hind]
  split_ifs with h
  · rw [he.2 i j hij h, fvw_k_opp (he.1 i)]
  · rfl

lemma fvw_V_cont {ω : Ω} (hc : ∀ i, Continuous (B i · ω)) (h0 : ∀ i, B i 0 ω = 0) (a : Fin 2) :
    Continuous (fun x => fvw_V B a x ω) := by
  simp only [fvw_V_eq]
  refine Continuous.if_le ((hc _).comp continuous_real_toNNReal)
    ((hc _).comp (continuous_real_toNNReal.comp continuous_neg)) continuous_const continuous_id
    fun x hx => ?_
  subst hx; simp [h0]

lemma fvw_B'_bm (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) {a : Fin 4 → Fin 2} {e : Fin 4 → ℝ}
    (he : fvw_Adm a e) (c : Fin 2 → ℝ) (i : Fin 4) :
    IsBrownianReal (fvw_B' B a e c i) P where
  toIsPreBrownianReal := fvw_B'_pre (fun i => (hB i).toIsPreBrownianReal) hind he c i
  cont := by
    filter_upwards [ae_all_iff.2 fun i => (hB i).cont,
      ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero] with ω hc h0
    unfold fvw_B'
    have := fvw_V_cont hc h0 (a i)
    fun_prop

end

end FV
