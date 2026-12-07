import GMSFK2.DSetup
import GMSFK2.Intro
import GMSFK2.JHLong
import GMSFK2.TimeLower

/-!
# Section 3.2: bounds for `P(E_n^{h,c})`

Lemma `prop-I-burger-sup`, Proposition `prop-no-order-upper`, and Proposition
`prop-no-order-lower` (both displays). The last is proved **conditionally on the paper's
intermediate step `eqn-KQ-pos`** (`KQPos`), which is not proved here (see below).

## The function `ψ₀`
`ψ₀` is "the slowly varying function of Lemma `prop-I-reg-var`". Every theorem takes an arbitrary
`ψ₀` with `P(I > n) = ψ₀(n) n^{−μ}` for `n ≥ 1` (`μ = coneMu p`), plus, where needed, `ψ₀ > 0` and
slow variation. `I_reg_var_repr` (`Intro.lean`) provides such a `ψ₀`. Implicit constants are
`∃ K` placed before `∀ n h c` (resp. `∀ m`). `Vt p n = P(I > n)`. From the slow variation of `ψ₀`
at integers we get the doubling bound `Vt_scale`: `V(n) ≤ K_R V(y)` whenever `y < 2^R (n+1)`.

## Main results
* `I_burger_sup` (Lemma `prop-I-burger-sup`): `∃ K > 0, ∀ m ≥ 1,
  P(sup_{i ∈ [1,I]} N_H(X(1,i)) ∧ N_C(X(1,i)) ≥ m) ≤ K ψ₀(m²) m^{−2μ}`. The event is `BSup m`,
  with `I = Itime X ∈ ℕ∞` and `i ≤ I`. No imported premises.
  *Route (simpler than the paper's).* Let `T` be the first time with `N_H ∧ N_C ≥ m`. On the event,
  `T < I` (`noOrd_of_le_Itime`: at time `I` itself the unmatched order finds no burger of its type,
  so the minimum there is `0`). Given `X_1 … X_T` (`GT m t`, a `[1,t]`-event), if the next
  `N = ⌊m²/2^R⌋` letters reduce to a word of length `< m` (`ShE`, probability `≥ 1/2` uniformly by
  Sheffield's Lemma 3.13 `Sheffield.wordlength`), then `X(1, T+N)` has no orders (`foldB`). Hence
  `P(sup ≥ m) ≤ 2 P(I > N) ≤ 2K P(I > m²)`. No dyadic decomposition is needed.
* `no_order_upper` (Proposition `prop-no-order-upper`): `∃ K > 0, ∀ n h c, 1 ≤ h → 1 ≤ c →
  P(E_n^{h,c}) ≤ K ψ₀((h∧c)²) (h∧c)^{−2−2μ}`. This is the paper's proof:
  - `Q_or`: on `E_n^{h,c}` either `Q_{n,⌊h/2⌋}^H ≥ ⌊c/2⌋` or the H/C-swapped word satisfies the
    same with `(c, h)`. The paper's `K^C` is `K^H` of `swapSeq X` (`measurePreserving_swapSeq`).
  - `F_bound`: decomposition over realizations `x` of `X_1 … X_K`, `DFormula1`. The ratio is bounded
    by `ratio_bound`: the numerator by `eqn-J^H-long-exact` (`JH_long_exact`, `k^{-1/2} r^{-2}`), and
    the denominator `P(R_n(x)) = P(E_{n−|x|})` (`mu_Rn`) from below by `≍ k^{-1/2}`
    (`ET_bounds` + `allH_pos`). The union of realizations is contained in `BSup`.
  Premises: those of `JH_long_exact` (`SheffieldCoupling`, `LevelCross`, `HitJointLaw`,
  `NormalAttraction`, `DoneyLLT`) and of `JH_time` (`Shimura43`, `Shimura2`).
* `no_order_lower_cond` / `no_order_lower` (Proposition `prop-no-order-lower`, conditional on
  `KQPos`). For `C > 1` there are `c₀ > 0` and `n₀` such that for `n ≥ n₀`,
  `(h,c) ∈ [n^{1/2}/C, C n^{1/2}]²` with `Even (n+h+c)`:
  `c₀ n^{−1} P(I > n) ≤ P(E_n^{h,c})`. This is `eqn-no-order-lower-cond` in product form, since
  `E_n^{h,c} ⊆ {I > n}`. Also `c₀ ψ₀(n) n^{−1−μ} ≤ P(E_n^{h,c})`. The paper's route:
  `eqn-J^H-D-lower` from `JH_local_lower` + `JH_local_reg` (box constant 8, `q = 1/2`), `DFormula1`,
  and the numerator containment `NumEv_sup`, summed over realizations with `(K,Q)` in the box.

## Deviations from the paper
* `prop-no-order-upper`: `h, c ≥ 1` (`(h,c) ∈ ℕ²` with `ℕ = {1,2,…}`; for `h ∧ c = 0` the
  right-hand side is `0` in Lean's `rpow` convention).
* `prop-no-order-lower`:
  - parity `Even (n + h + c)` is added. Otherwise `E_n^{h,c} = ∅`; this is the same parity issue as
    in the earlier lemmas.
  - `n ≥ C²` is replaced by `n ≥ n₀(C)`. For small `n` the paper's statement is false: for example
    `n = C²`, `h = c = C√n = n` gives `h + c > n`, so `E_n^{h,c} = ∅`.
  - The choice `δ = 1/(8(A+1)C²)` replaces the paper's "`Aδ ≤ (2C)^{−1}`". The paper's
    `r_h^δ = ⌊δh⌋` is replaced by `r = h − ⌊(1−δ)h⌋ ∈ [δh, δh+1)`, which is what
    `prop-J^H-D-equiv` actually uses.
* **Not proved: `eqn-KQ-pos`** (`KQPos`), the claim
  `P((K_{n,m}^H, Q_{n,m}^H) ∈ [n−δ²h², n−δ²h²/2] × [c−δh, c+δh] | I > n) ≽ 1` uniformly in
  `(h,c) ∈ [n^{1/2}/C, C n^{1/2}]²`, which the paper attributes to [GMS, Theorem A.1]. It is a
  hypothesis of `no_order_lower*`. It is **not** an `Imported.*` premise, because it is a step of
  the paper's own proof. Deriving it needs three things not yet in the project:
  1. positivity of the meander law `M̂` of `no_order_conv` on tube-type open sets. The imported
     `MeanderLimit` gives no support information about `M̂`;
  2. a portmanteau/discretization argument identifying `{(K,Q) ∈ box}` with path events: on
     `I > n`, `K_{n,m}^H` is the last visit of `N_H(X(1,·))` to `m`. This needs the converse of
     `KPred_after`;
  3. uniformity in `(h/√n, c/√n)` over a compact set.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)


/-! ### Words -/

lemma count_add_count_le {α : Type*} [DecidableEq α] (l : List α) {a b : α} (hab : a ≠ b) :
    l.count a + l.count b ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    by_cases hxa : x = a
    · subst hxa; simp [hab]; omega
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]; omega
      · simp [hxa, hxb]; omega

lemma cO_cF_le_length (t : Reduced) (b : Burger) : cO t b + cF t ≤ t.orders.length :=
  count_add_count_le t.orders (by simp)

lemma window_len_le (X : Seq) (a b : ℤ) : (window X a b).length ≤ (b - a + 1).toNat := by
  unfold window
  refine (Sheffield.Proved.Frac.reduce_length_le _).trans (le_of_eq ?_)
  rw [Sheffield.Proved.segment_length]

lemma concatR_noOrd {r t : Reduced} (hr : r.orders = [])
    (h : ∀ b, cO t b + cF t ≤ cB r b) : (concatR r t).orders = [] := by
  show (t.orders.foldl Reduced.fill r).orders = []
  rw [foldB _ _ (h .H) (h .C), hr]

lemma cB_concatR_le (r t : Reduced) (b : Burger) : cB (concatR r t) b ≤ cB r b + cB t b := by
  have := foldA b t.orders r
  simp only [concatR, cB, List.count_append] at this ⊢
  omega

/-- `min(N_H, N_C)(X(1,i))`. -/
def minC (X : Seq) (i : ℕ) : ℕ := min (cB (window X 1 i) .H) (cB (window X 1 i) .C)

/-- The event `sup_{i ∈ [1, I]} (N_H(X(1,i)) ∧ N_C(X(1,i))) ≥ m` of Lemma `prop-I-burger-sup`. -/
def BSup (m : ℕ) : Set Seq :=
  {X | ∃ i : ℕ, 1 ≤ i ∧ (i : ℕ∞) ≤ Itime X ∧ m ≤ minC X i}

/-- If `i ≤ I` and `X(1,i)` has burgers of both types, then `X(1,i)` has no orders (at time `I`
itself the unmatched order finds no burger of its type). -/
lemma noOrd_of_le_Itime {X : Seq} {i : ℕ} (hi : 1 ≤ i) (hI : (i : ℕ∞) ≤ Itime X)
    (hb : ∀ b, 1 ≤ cB (window X 1 i) b) : (window X 1 i).orders = [] := by
  have h0 : (window X 1 ((i - 1 : ℕ) : ℤ)).orders = [] := by
    rw [← lt_Itime_iff]
    have : ((i - 1 : ℕ) : ℕ∞) + 1 ≤ Itime X := by
      rw [show ((i - 1 : ℕ) : ℕ∞) + 1 = (i : ℕ∞) by norm_cast; omega]; exact hI
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).1 this
  have hw := window_concatR X (a := 1) (c := ((i - 1 : ℕ) : ℤ)) (t := i) (by omega) (by omega)
  rw [show ((i - 1 : ℕ) : ℤ) + 1 = i by omega] at hw
  have hlen := window_len_le X i i
  rw [show ((i : ℤ) - i + 1).toNat = 1 by omega] at hlen
  rw [hw]
  refine concatR_noOrd h0 (fun b => ?_)
  have h1 := cO_cF_le_length (window X i i) b
  by_cases ht : (window X i i).orders = []
  · simp [cO, cF, ht]
  · have hl : 1 ≤ (window X i i).orders.length := List.length_pos_iff.2 ht
    have hb0 : cB (window X i i) b = 0 := by
      have : (window X i i).burgers = [] := by
        unfold Reduced.length at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      simp [cB, this]
    have h2 := cB_concatR_le (window X 1 ((i - 1 : ℕ) : ℤ)) (window X i i) b
    rw [← hw] at h2
    have h3 := hb b
    unfold Reduced.length at hlen
    omega

/-- `{T_m = t, T_m < I}` with `T_m` the first time with `min(N_H, N_C) ≥ m`. -/
def GT (m t : ℕ) : Set Seq :=
  {X | (window X 1 t).orders = [] ∧ m ≤ minC X t ∧ ∀ t' < t, minC X t' < m}

lemma depOn_GT (m t : ℕ) : DepOn (Finset.Icc 1 (t : ℤ)) (GT m t) := by
  intro X X' h
  have hw : ∀ t' ≤ t, window X 1 t' = window X' 1 t' := fun t' ht' =>
    window_congr_Icc (fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega))
  simp only [GT, minC, Set.mem_ofPred_eq]
  rw [hw t le_rfl]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun t' ht' => ?_⟩
  · rw [← hw t' ht'.le]; exact h3 t' ht'
  · rw [hw t' ht'.le]; exact h3 t' ht'

lemma GT_disj (m : ℕ) : Pairwise (Function.onFun Disjoint (GT m)) := by
  intro t t' htt'
  refine Set.disjoint_left.2 fun X h1 h2 => ?_
  rcases lt_or_gt_of_ne htt' with h | h
  · exact absurd h1.2.1 (not_le.2 (h2.2.2 t h))
  · exact absurd h2.2.1 (not_le.2 (h1.2.2 t' h))

lemma BSup_sub (m : ℕ) (hm : 1 ≤ m) : BSup m ⊆ ⋃ t, GT m t := by
  rintro X ⟨i, hi, hI, hmi⟩
  have hb : ∀ b, 1 ≤ cB (window X 1 i) b := by
    intro b; unfold minC at hmi
    rcases burger_cases b with rfl | rfl <;> omega
  have hO := noOrd_of_le_Itime hi hI hb
  have hex : ∃ t, m ≤ minC X t := ⟨i, hmi⟩
  have hti : Nat.find hex ≤ i := Nat.find_min' hex hmi
  exact Set.mem_iUnion.2 ⟨Nat.find hex, noOrd_mono X hti hO, Nat.find_spec hex,
    fun t' ht' => not_le.1 (Nat.find_min hex ht')⟩

/-- `|X(t+1, t+N)| < m`. -/
def ShE (m N t : ℕ) : Set Seq := {X | (window X ((t : ℤ) + 1) ((t : ℤ) + N)).length < m}

lemma depOn_ShE (m N t : ℕ) : DepOn (Finset.Icc ((t : ℤ) + 1) ((t : ℤ) + N)) (ShE m N t) :=
  depOn_window (fun r => r.length < m)

lemma mu_ShE (p : unitInterval) (m N t : ℕ) : mu p (ShE m N t) = mu p (ShE m N 0) := by
  have e : ShE m N t = shiftBy (t : ℤ) ⁻¹' ShE m N 0 := by
    ext X
    simp only [ShE, Set.mem_ofPred_eq, Set.mem_preimage, window_shiftBy]
    rw [show ((0 : ℕ) : ℤ) + 1 + t = t + 1 by push_cast; ring,
      show ((0 : ℕ) : ℤ) + N + t = t + N by push_cast; ring]
  rw [e]
  exact (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
    (depOn_ShE m N 0).measurableSet.nullMeasurableSet

lemma GT_ShE_sub (m N t : ℕ) : GT m t ∩ ShE m N t ⊆ Igt N := by
  rintro X ⟨⟨hO, hm, -⟩, hS⟩
  have hw := window_concatR X (a := 1) (c := (t : ℤ)) (t := (t : ℤ) + N) (by omega) (by omega)
  have hO' : (window X 1 ((t + N : ℕ) : ℤ)).orders = [] := by
    push_cast
    rw [hw]
    refine concatR_noOrd hO (fun b => ?_)
    have h1 := cO_cF_le_length (window X ((t : ℤ) + 1) ((t : ℤ) + N)) b
    have h2 : (window X ((t : ℤ) + 1) ((t : ℤ) + N)).orders.length ≤
        (window X ((t : ℤ) + 1) ((t : ℤ) + N)).length := by
      unfold Reduced.length; omega
    simp only [ShE, Set.mem_ofPred_eq] at hS
    unfold minC at hm
    rcases burger_cases b with rfl | rfl <;> omega
  intro i hi hin
  exact noOrd_mono X (by omega) hO'

/-- The core of Lemma `prop-I-burger-sup`: strong Markov property at `T_m` and survival for `N`
more steps with probability `≥ 1/2`. -/
lemma BSup_le (p : unitInterval) (m N : ℕ) (hm : 1 ≤ m) (hSh : 2⁻¹ ≤ mu p (ShE m N 0)) :
    mu p (BSup m) ≤ 2 * mu p (Igt N) := by
  have hdisj : ∀ t, Disjoint (Finset.Icc 1 (t : ℤ)) (Finset.Icc ((t : ℤ) + 1) ((t : ℤ) + N)) :=
    fun t => Finset.disjoint_left.2 fun a ha hb => by
      simp only [Finset.mem_Icc] at ha hb; omega
  have h1 : ∀ t, mu p (GT m t) * 2⁻¹ ≤ mu p (GT m t ∩ ShE m N t) := by
    intro t
    rw [indep_inter p (hdisj t) (depOn_GT m t) (depOn_ShE m N t), mu_ShE]
    gcongr
  have h2 : ∑' t, mu p (GT m t ∩ ShE m N t) ≤ mu p (Igt N) := by
    rw [← measure_iUnion]
    · exact measure_mono (Set.iUnion_subset fun t => GT_ShE_sub m N t)
    · intro t t' htt'
      exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left (GT_disj m htt')
    · exact fun t => ((depOn_GT m t).measurableSet.inter (depOn_ShE m N t).measurableSet)
  have h3 : (∑' t, mu p (GT m t)) * 2⁻¹ ≤ mu p (Igt N) := by
    rw [← ENNReal.tsum_mul_right]
    exact (tsum_le_tsum (fun t => h1 t)).trans h2
  calc mu p (BSup m) ≤ mu p (⋃ t, GT m t) := measure_mono (BSup_sub m hm)
    _ ≤ ∑' t, mu p (GT m t) := measure_iUnion_le _
    _ = 2 * ((∑' t, mu p (GT m t)) * 2⁻¹) := by
        rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    _ ≤ 2 * mu p (Igt N) := by gcongr

/-- Uniform lower bound for the survival event, from Sheffield's Lemma 3.13. -/
lemma ShE_half (p : unitInterval) : ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → 2⁻¹ ≤ mu p (ShE m (m ^ 2 / 2 ^ R) 0) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hwl⟩ := Sheffield.wordlength p
  set a : ℝ := |Real.log (2 * C₁)| / C₂ + 1 with ha
  have ha0 : 0 < a := by positivity
  have hexp : C₁ * Real.exp (-C₂ * a) ≤ 1 / 2 := by
    have : -C₂ * a ≤ -Real.log (2 * C₁) := by
      have e : -C₂ * a = -(|Real.log (2 * C₁)|) - C₂ := by
        rw [ha]; field_simp; ring
      rw [e]
      have := le_abs_self (Real.log (2 * C₁)); linarith
    have h2 := Real.exp_le_exp.2 this
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
    calc C₁ * Real.exp (-C₂ * a) ≤ C₁ * (2 * C₁)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (a ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨R, fun m hm => ?_⟩
  set N := m ^ 2 / 2 ^ R with hN
  have hmeas : MeasurableSet (ShE m N 0) := (depOn_ShE m N 0).measurableSet
  rcases Nat.eq_zero_or_pos N with h0 | hN1
  · have : ShE m N 0 = Set.univ := by
      ext X
      simp only [ShE, Set.mem_ofPred_eq, Set.mem_univ, iff_true, h0]
      rw [window_empty X (by push_cast)]
      simp [Reduced.length, Reduced.empty]; omega
    rw [this, measure_univ]; exact ENNReal.inv_le_one.2 (by norm_num)
  · have hsub : (ShE m N 0)ᶜ ⊆ {X | ∃ i ∈ Finset.Icc 1 N, a * Real.sqrt N <
        ((window X 1 i).length : ℝ)} := by
      intro X hX
      simp only [ShE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hX
      refine ⟨N, Finset.mem_Icc.2 ⟨hN1, le_rfl⟩, ?_⟩
      have hX' : (m : ℝ) ≤ ((window X 1 N).length : ℝ) := by
        have : ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
        rw [this, show ((0 : ℕ) : ℤ) + N = N by push_cast; ring] at hX
        exact_mod_cast hX
      have hNm : (N : ℝ) * 2 ^ R ≤ (m : ℝ) ^ 2 := by
        have := Nat.div_mul_le_self (m ^ 2) (2 ^ R)
        exact_mod_cast this
      have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
      have hs0 := Real.sqrt_nonneg (N : ℝ)
      have hlt : a * Real.sqrt N < m := by
        by_contra hc
        push Not at hc
        have hm0 : (0 : ℝ) ≤ m := by positivity
        have : (m : ℝ) ^ 2 ≤ (a * Real.sqrt N) ^ 2 := pow_le_pow_left₀ hm0 hc 2
        rw [mul_pow, hsq] at this
        have : a ^ 2 * N < 2 ^ R * N := mul_lt_mul_of_pos_right hR (by linarith)
        nlinarith
      linarith
    have hc := (measure_mono hsub).trans (hwl a ha0 N hN1)
    have hc' : mu p (ShE m N 0)ᶜ ≤ 2⁻¹ := by
      refine hc.trans ?_
      have : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [← this]
      exact ENNReal.ofReal_le_ofReal hexp
    rw [← compl_compl (ShE m N 0), prob_compl_eq_one_sub hmeas.compl]
    calc (2 : ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - mu p (ShE m N 0)ᶜ := tsub_le_tsub_left hc' 1


/-! ### Tools for Proposition `prop-no-order-upper` -/

/-- `R_n(x)` is the translate of `E_{n−|x|} = {n − |x| = J_r^H for some r}`. -/
lemma mu_Rn (p : unitInterval) {n : ℕ} {x : List Sym} (hxn : x.length < n) :
    mu p (Rn n x) = mu p (ET (n - x.length)) := by
  have e : Rn n x = shiftBy ((n : ℤ) + 1) ⁻¹' ET (n - x.length) := by
    ext X
    simp only [Rn, ET, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, hex, hJ⟩
      exact ⟨r, hr, by rw [JHn_JH hex]; omega⟩
    · rintro ⟨r, hr, hJ⟩
      have hex := (ex_iff X n r).2 (by omega)
      refine ⟨r, hr, hex, ?_⟩
      have := JHn_JH hex
      omega
  rw [e]
  exact (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
    (depOn_ET (by omega : 1 ≤ n - x.length)).measurableSet.nullMeasurableSet

lemma NumEv_sub {n h m c : ℕ} {x : List Sym} :
    NumEv n h m c x ⊆ EJLn n (h - m) (n - x.length - 1) ((c : ℤ) - frkc x) := by
  rintro X ⟨⟨hex, hJ⟩, hL, -⟩
  exact ⟨hex, hJ, hL⟩

lemma measurableSet_AK {n m : ℕ} {x : List Sym} (hx0 : 0 < x.length) :
    MeasurableSet (AK n m x) := by
  by_cases hc : frkh x = m ∧ x.length < n
  · rw [AK_eq hx0 hc.2 hc.1]
    exact (depOn_Cyl x).measurableSet.inter (depOn_Rn hc.2).measurableSet
  · have : AK n m x = ∅ := by
      ext X
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hX => hc (AK_cases hX hx0)
    rw [this]; exact MeasurableSet.empty

lemma AK_disj {n m : ℕ} {x y : List Sym} {X : Seq} (hx : X ∈ AK n m x) (hy : X ∈ AK n m y) :
    x = y := by
  obtain ⟨hKx, hCx⟩ := hx
  obtain ⟨hKy, hCy⟩ := hy
  have hl : x.length = y.length := by omega
  refine List.ext_getElem hl fun i hi1 hi2 => ?_
  rw [← hCx i hi1, ← hCy i hi2]

/-- The realization `X_1 … X_k`. -/
def pref (X : Seq) (k : ℕ) : List Sym := List.ofFn fun i : Fin k => X ((i : ℤ) + 1)

lemma pref_length (X : Seq) (k : ℕ) : (pref X k).length = k := List.length_ofFn

lemma mem_Cyl_pref (X : Seq) (k : ℕ) : X ∈ Cyl (pref X k) := by
  intro i hi
  simp [pref]

/-- `(D1)`: after `K_{n,m}^H`, the hamburger count stays `≥ m + 1` up to time `n`. -/
lemma KPred_after {X : Seq} {n m K : ℕ} (hK : KPred X n m K) {j : ℕ} (hKj : K < j)
    (hjn : j ≤ n) : m + 1 ≤ cB (window X 1 j) .H := by
  obtain ⟨-, hNH, hS⟩ := hK
  obtain ⟨hw, hO, hF, hBH⟩ := split_surv hKj hS hjn
  have := (concat_counts (window X 1 K) _ hO hF).1
  rw [← hw] at this
  omega

lemma cB_swapR (r : Reduced) (b : Burger) : cB (Sheffield.Proved.Var.swapR r) b.swap = cB r b := by
  unfold cB Sheffield.Proved.Var.swapR
  exact List.count_map_of_injective _ _ Sheffield.Proved.Var.bswap_injective _

lemma cB_swap_H (X : Seq) (a b : ℤ) :
    cB (window (swapSeq X) a b) .H = cB (window X a b) .C := by
  rw [Sheffield.Proved.Var.window_swap]; exact cB_swapR _ .C

lemma cB_swap_C (X : Seq) (a b : ℤ) :
    cB (window (swapSeq X) a b) .C = cB (window X a b) .H := by
  rw [Sheffield.Proved.Var.window_swap]; exact cB_swapR _ .H

lemma LocalEvent_swap {n h c : ℕ} {X : Seq} :
    swapSeq X ∈ LocalEvent n c h ↔ X ∈ LocalEvent n h c := by
  simp only [LocalEvent, Set.mem_ofPred_eq, cB_swap_H, cB_swap_C]
  rw [Sheffield.Proved.Var.window_swap]
  simp only [Sheffield.Proved.Var.swapR, List.map_eq_nil_iff]
  tauto

/-- The case distinction in the proof of `prop-no-order-upper`: on `E_n^{h,c}`, either
`Q_{n,⌊h/2⌋}^H ≥ ⌊c/2⌋` or (for the H/C-swapped word) `Q_{n,⌊c/2⌋}^C ≥ ⌊h/2⌋`. -/
lemma Q_or {n h c : ℕ} (hh : 2 ≤ h) (hc : 2 ≤ c) {X : Seq} (hE : X ∈ LocalEvent n h c) :
    c / 2 ≤ QH X n (h / 2) ∨ h / 2 ≤ QH (swapSeq X) n (c / 2) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨h1, h2⟩ := hneg
  have hY : swapSeq X ∈ LocalEvent n c h := LocalEvent_swap.2 hE
  have hE' := hE
  rw [DEquiv (m := h / 2) (by omega) (by omega)] at hE'
  have hY' := hY
  rw [DEquiv (m := c / 2) (by omega) (by omega)] at hY'
  obtain ⟨hK1, hK2⟩ := KH_spec hE'.1
  obtain ⟨hK1', hK2'⟩ := KH_spec hY'.1
  set K := KH X n (h / 2)
  set K' := KH (swapSeq X) n (c / 2)
  have eQ : QH X n (h / 2) = cB (window X 1 K) .C := rfl
  have eQ' : QH (swapSeq X) n (c / 2) = cB (window X 1 K') .H := by
    unfold QH; exact cB_swap_C X 1 K'
  have hA := hK1.2.1
  have hA' : cB (window X 1 K') .C = c / 2 := by rw [← cB_swap_H]; exact hK1'.2.1
  rcases lt_trichotomy K K' with hlt | heq | hgt
  · have := KPred_after hK1 hlt (by omega)
    omega
  · rw [← heq] at eQ'; omega
  · have := KPred_after hK1' hgt (by omega)
    rw [cB_swap_H] at this
    omega

/-! ### Regular variation of `V(n) = P(I > n)` -/

/-- `V(n) = P(I > n)`. -/
def Vt (p : unitInterval) (n : ℕ) : ℝ := (mu p (Igt n)).toReal

lemma Vt_le_one (p : unitInterval) (n : ℕ) : Vt p n ≤ 1 := by
  unfold Vt
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma Vt_nonneg (p : unitInterval) (n : ℕ) : 0 ≤ Vt p n := ENNReal.toReal_nonneg

lemma Vt_anti (p : unitInterval) {n n' : ℕ} (h : n ≤ n') : Vt p n' ≤ Vt p n :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Igt_anti h))

lemma Vt_zero (p : unitInterval) : Vt p 0 = 1 := by
  have : Igt 0 = Set.univ := by
    ext X; simp only [Igt, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i hi hin; omega
  simp [Vt, this]

section RV

variable {p : unitInterval} {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t) (hψsv : IsSlowlyVarying ψ₀)
  (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))

include hψpos hψ in
lemma Vt_pos {n : ℕ} : 0 < Vt p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Vt_zero]; exact one_pos
  · unfold Vt; rw [hψ n hn]
    exact mul_pos (hψpos _) (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

include hψpos hψsv hψ in
/-- One doubling step: `V(n) ≤ K V(2n)` for all `n`. -/
lemma Vt_double : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, Vt p n ≤ K * Vt p (2 * n) := by
  have hlim := (hψsv 2 two_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  set n₂ := max n₁ 1 with hn₂
  have hV2 : 0 < Vt p (2 * n₂) := Vt_pos hψpos hψ
  set D : ℝ := 2 * 2 ^ (coneMu p) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨max 1 (max D (1 / Vt p (2 * n₂))), le_max_left _ _, fun n => ?_⟩
  rcases lt_or_ge n n₂ with hlt | hge
  · have h1 : Vt p (2 * n₂) ≤ Vt p (2 * n) := Vt_anti p (by omega)
    calc Vt p n ≤ 1 := Vt_le_one p n
      _ = (1 / Vt p (2 * n₂)) * Vt p (2 * n₂) := by field_simp
      _ ≤ (1 / Vt p (2 * n₂)) * Vt p (2 * n) := by gcongr
      _ ≤ max 1 (max D (1 / Vt p (2 * n₂))) * Vt p (2 * n) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Vt_nonneg p _)
  · have hn1 : 1 ≤ n := by omega
    have hr := hn₁ n (by omega)
    simp only [Function.comp] at hr
    have hψn := hψpos (n : ℝ)
    have hψ2n := hψpos (2 * (n : ℝ))
    have hr' : ψ₀ n / 2 < ψ₀ (2 * n) := by
      rw [lt_div_iff₀ hψn] at hr; linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e1 : Vt p n = ψ₀ n * (n : ℝ) ^ (-coneMu p) := hψ n hn1
    have e2 : Vt p (2 * n) = ψ₀ (2 * n) * (2 * (n : ℝ)) ^ (-coneMu p) := by
      unfold Vt; rw [hψ (2 * n) (by omega)]; push_cast; ring_nf
    have e3 : (2 * (n : ℝ)) ^ (-coneMu p) = 2 ^ (-coneMu p) * (n : ℝ) ^ (-coneMu p) :=
      Real.mul_rpow (by norm_num) hn0.le
    have e4 : (2 : ℝ) ^ (coneMu p) * 2 ^ (-coneMu p) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hnμ : 0 < (n : ℝ) ^ (-coneMu p) := Real.rpow_pos_of_pos hn0 _
    have key : Vt p n ≤ D * Vt p (2 * n) := by
      rw [e1, e2, e3]
      have : D * (ψ₀ (2 * n) * (2 ^ (-coneMu p) * (n : ℝ) ^ (-coneMu p))) =
          2 * ψ₀ (2 * n) * (n : ℝ) ^ (-coneMu p) * (2 ^ (coneMu p) * 2 ^ (-coneMu p)) := by
        rw [hD]; ring
      rw [this, e4, mul_one]
      have : ψ₀ n ≤ 2 * ψ₀ (2 * n) := by linarith
      exact mul_le_mul_of_nonneg_right this hnμ.le
    calc Vt p n ≤ D * Vt p (2 * n) := key
      _ ≤ max 1 (max D (1 / Vt p (2 * n₂))) * Vt p (2 * n) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Vt_nonneg p _)

include hψpos hψsv hψ in
/-- `V(n) ≤ K_R V(2^R n)`. -/
lemma Vt_pow (R : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, Vt p n ≤ K * Vt p (2 ^ R * n) := by
  obtain ⟨K₁, hK₁, h₁⟩ := Vt_double hψpos hψsv hψ
  induction R with
  | zero => exact ⟨1, le_rfl, fun n => by simp⟩
  | succ R ih =>
    obtain ⟨K, hK, hR⟩ := ih
    refine ⟨K * K₁, one_le_mul_of_one_le_of_one_le hK hK₁, fun n => ?_⟩
    calc Vt p n ≤ K * Vt p (2 ^ R * n) := hR n
      _ ≤ K * (K₁ * Vt p (2 * (2 ^ R * n))) := by gcongr; exact h₁ _
      _ = K * K₁ * Vt p (2 ^ (R + 1) * n) := by rw [pow_succ]; ring_nf

include hψpos hψsv hψ in
/-- `V(n) ≤ K V(y)` whenever `y < 2^R (n + 1)`. -/
lemma Vt_scale (R : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ n y : ℕ, y < 2 ^ R * (n + 1) → Vt p n ≤ K * Vt p y := by
  obtain ⟨K, hK, hR⟩ := Vt_pow hψpos hψsv hψ (R + 1)
  have hV : 0 < Vt p (2 ^ R) := Vt_pos hψpos hψ
  refine ⟨max K (1 / Vt p (2 ^ R)), le_max_of_le_left hK, fun n y hy => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : Vt p (2 ^ R) ≤ Vt p y := Vt_anti p (by omega)
    calc Vt p 0 ≤ 1 := Vt_le_one p 0
      _ = (1 / Vt p (2 ^ R)) * Vt p (2 ^ R) := by field_simp
      _ ≤ (1 / Vt p (2 ^ R)) * Vt p y := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Vt_nonneg p _)
  · have h1 : Vt p (2 ^ (R + 1) * n) ≤ Vt p y := Vt_anti p (by rw [pow_succ]; nlinarith)
    calc Vt p n ≤ K * Vt p (2 ^ (R + 1) * n) := hR n
      _ ≤ K * Vt p y := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Vt_nonneg p _)

include hψ in
lemma Vt_sq {m : ℕ} (hm : 1 ≤ m) :
    Vt p (m ^ 2) = ψ₀ ((m : ℝ) ^ 2) * (m : ℝ) ^ (-2 * coneMu p) := by
  unfold Vt
  rw [hψ _ (Nat.one_le_pow _ _ hm)]
  push_cast
  congr 1
  rw [show -2 * coneMu p = 2 * (-coneMu p) by ring, Real.rpow_mul (by positivity), Real.rpow_two]

include hψpos hψsv hψ in
/-- Lemma `prop-I-burger-sup`, in terms of `V(n) = P(I > n)`: `P(sup ≥ m) ≤ K P(I > m²)`. -/
lemma BSup_Vt : ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, (mu p (BSup m)).toReal ≤ K * Vt p (m ^ 2) := by
  obtain ⟨R, hR⟩ := ShE_half p
  obtain ⟨K, hK, hs⟩ := Vt_scale hψpos hψsv hψ R
  refine ⟨2 * K, by linarith, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (mu p (BSup 0)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    rw [show (0 : ℕ) ^ 2 = 0 by norm_num, Vt_zero]; linarith
  · have h1 := BSup_le p m (m ^ 2 / 2 ^ R) hm (hR m hm)
    have h2 : Vt p (m ^ 2 / 2 ^ R) ≤ K * Vt p (m ^ 2) :=
      hs _ _ (Nat.lt_mul_div_succ _ (by positivity))
    have h3 : (mu p (BSup m)).toReal ≤ 2 * Vt p (m ^ 2 / 2 ^ R) := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
    calc (mu p (BSup m)).toReal ≤ 2 * Vt p (m ^ 2 / 2 ^ R) := h3
      _ ≤ 2 * (K * Vt p (m ^ 2)) := by linarith
      _ = 2 * K * Vt p (m ^ 2) := by ring

include hψpos hψsv hψ in
/-- **Lemma `prop-I-burger-sup`.** There is `K` (depending only on `p`, through `ψ₀`) such that for
every `m ≥ 1`, `P(sup_{i ∈ [1, I]} (N_H(X(1,i)) ∧ N_C(X(1,i))) ≥ m) ≤ K ψ₀(m²) m^{−2μ}`. -/
theorem I_burger_sup : ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m →
    (mu p (BSup m)).toReal ≤ K * (ψ₀ ((m : ℝ) ^ 2) * (m : ℝ) ^ (-2 * coneMu p)) := by
  obtain ⟨K, hK, h⟩ := BSup_Vt hψpos hψsv hψ
  exact ⟨K, by linarith, fun m hm => by rw [← Vt_sq hψ hm]; exact h m⟩

end RV

/-! ### Proposition `prop-no-order-upper` -/

section Upper

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- `P(E_k) ≥ β k^{−1/2}` for every `k ≥ 1` (Lemma `prop-J^H-time` and positivity). -/
lemma ET_lower_all :
    ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k → ENNReal.ofReal (β / √(k : ℝ)) ≤ mu p (ET k) := by
  obtain ⟨CE, β, -, hβ, N1, -, hlow⟩ := ET_bounds hSC hLC hHJ hNA hDoney hp0 hp1 Shi Shi2
  set f : ℕ → ℝ := fun k => √(k : ℝ) * (mu p (ET k)).toReal with hf
  have hfpos : ∀ k, 1 ≤ k → 0 < f k := by
    intro k hk
    have h0 : 0 < mu p (ET k) :=
      lt_of_lt_of_le (allH_pos p k)
        (measure_mono ((allH_sub k hk 0 le_rfl).trans Set.inter_subset_left))
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hk))
      (ENNReal.toReal_pos h0.ne' (measure_ne_top _ _))
  obtain ⟨k₀, hk₀, hmin⟩ := (Finset.Icc 1 (max N1 1)).exists_min_image f
    ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_max_right _ _⟩⟩
  refine ⟨min β (f k₀), lt_min hβ (hfpos k₀ (Finset.mem_Icc.1 hk₀).1), fun k hk => ?_⟩
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  rcases le_or_gt N1 k with hN | hN
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hs.le).trans (hlow k hN)
  · have := hmin k (Finset.mem_Icc.2 ⟨hk, by omega⟩)
    rw [div_le_iff₀ hs]
    calc min β (f k₀) ≤ f k := (min_le_right _ _).trans this
      _ = (mu p (ET k)).toReal * √(k : ℝ) := by simp only [hf]; ring

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- The ratio in `eqn-burgers-even-ratio` is `≼ h^{−2}`: numerator by `eqn-J^H-long-exact`,
denominator by Lemma `prop-J^H-time`. -/
lemma ratio_bound : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ n h c m : ℕ, ∀ x : List Sym, x.length < n →
    1 ≤ h - m → h ≤ 2 * (h - m) →
    mu p (NumEv n h m c x) / mu p (Rn n x) ≤ ENNReal.ofReal (K₁ / (h : ℝ) ^ 2) := by
  obtain ⟨C, a0, -, hJL⟩ := JH_long_exact hSC hLC hHJ hNA hDoney hp0 hp1
  obtain ⟨β, hβ, hET⟩ := ET_lower_all hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
  have hC : 0 ≤ C := by
    have := (hJL 1 le_rfl 1 le_rfl 0).1
    simp only [Nat.cast_one, one_pow, div_one] at this
    exact measureReal_nonneg.trans this
  refine ⟨4 * C / β, by positivity, fun n h c m x hxn hr hhr => ?_⟩
  set r := h - m with hr'
  set k := n - x.length with hk
  have hk1 : 1 ≤ k := by omega
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  -- numerator
  have hnum : mu p (NumEv n h m c x) ≤ ENNReal.ofReal (C / (√(k : ℝ) * (r : ℝ) ^ 2)) := by
    refine (measure_mono NumEv_sub).trans ?_
    rw [mu_EJLn, show n - x.length - 1 + 1 = k by omega]
    have hb := (hJL r hr k hk1 ((c : ℤ) - frkc x)).2.1
    have hsub : EJL r k ((c : ℤ) - frkc x) ⊆
        {X | JH X r = k ∧ LH X r = (c : ℤ) - frkc x} := fun X hX => ⟨hX.2.1, hX.2.2⟩
    unfold qJL
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (measureReal_nonneg.trans hb)]
    exact hb
  have hden : ENNReal.ofReal (β / √(k : ℝ)) ≤ mu p (Rn n x) := by
    rw [mu_Rn p hxn]; exact hET k hk1
  calc mu p (NumEv n h m c x) / mu p (Rn n x)
      ≤ ENNReal.ofReal (C / (√(k : ℝ) * (r : ℝ) ^ 2)) / ENNReal.ofReal (β / √(k : ℝ)) :=
        ENNReal.div_le_div hnum hden
    _ = ENNReal.ofReal (C / (√(k : ℝ) * (r : ℝ) ^ 2) / (β / √(k : ℝ))) :=
        (ENNReal.ofReal_div_of_pos (by positivity)).symm
    _ ≤ ENNReal.ofReal (4 * C / β / (h : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hh0 : (0 : ℝ) < h := by
          have : 1 ≤ h := by omega
          exact_mod_cast this
        have hhr' : (h : ℝ) ≤ 2 * r := by exact_mod_cast hhr
        have e : C / (√(k : ℝ) * (r : ℝ) ^ 2) / (β / √(k : ℝ)) = C / (β * (r : ℝ) ^ 2) := by
          field_simp
        rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : (h : ℝ) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC hβ.le)
        nlinarith

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- The two reductions `eqn-no-order-upper-reduce` and `eqn-no-order-upper-reduce'`, combined:
`P(E_n^{h,c}, Q_{n,⌊h/2⌋}^H ≥ ⌊c/2⌋) ≤ K₁ h^{−2} P(sup_{[1,I]} (N_H ∧ N_C) ≥ ⌊h/2⌋ ∧ ⌊c/2⌋)`. -/
lemma F_bound : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ n h c : ℕ, 2 ≤ h → 2 ≤ c →
    mu p (LocalEvent n h c ∩ {X | c / 2 ≤ QH X n (h / 2)}) ≤
      ENNReal.ofReal (K₁ / (h : ℝ) ^ 2) * mu p (BSup (min (h / 2) (c / 2))) := by
  obtain ⟨K₁, hK₁, hrat⟩ := ratio_bound hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
  refine ⟨K₁, hK₁, fun n h c hh hc => ?_⟩
  set mh := h / 2 with hmh
  set c₀ := ENNReal.ofReal (K₁ / (h : ℝ) ^ 2)
  set Sx : Set (List Sym) := {x | 0 < x.length ∧ (reduce x).orders = [] ∧ c / 2 ≤ frkc x}
  have hSxc : Sx.Countable := Set.to_countable _
  -- Step 1: decomposition according to the realization `x` of `X_1 … X_{K_{n,⌊h/2⌋}^H}`.
  have h1 : LocalEvent n h c ∩ {X | c / 2 ≤ QH X n mh} ⊆
      ⋃ x ∈ Sx, AK n mh x ∩ LocalEvent n h c := by
    rintro X ⟨hE, hQ⟩
    have hE' := hE
    rw [DEquiv (m := mh) (by omega) (by omega)] at hE'
    obtain ⟨hK0, hKI, -⟩ := hE'
    set K := KH X n mh
    have hw : window X 1 K = reduce (pref X K) := by
      have := window_Cyl (mem_Cyl_pref X K); rwa [pref_length] at this
    have hS : pref X K ∈ Sx := by
      refine ⟨by rw [pref_length]; exact hK0, ?_, ?_⟩
      · rw [← hw]; exact (lt_Itime_iff X K).1 hKI
      · simp only [Set.mem_ofPred_eq] at hQ
        unfold frkc; rw [← hw]; exact hQ
    exact Set.mem_biUnion hS ⟨⟨(pref_length X K).symm, mem_Cyl_pref X K⟩, hE⟩
  -- Step 2: each realization.
  have h2 : ∀ x ∈ Sx, mu p (AK n mh x ∩ LocalEvent n h c) ≤ mu p (AK n mh x) * c₀ := by
    rintro x ⟨hx0, hxI, -⟩
    by_cases hpos : mu p (AK n mh x) = 0
    · rw [hpos, zero_mul]
      exact le_of_le_of_eq (measure_mono Set.inter_subset_left) hpos
    · obtain ⟨-, hxn⟩ := AK_good hx0 hpos
      have hD := DFormula1 p (n := n) (h := h) (c := c) (m := mh) (by omega) (by omega) x hx0 hxI hpos
      have hr1 : 1 ≤ h - mh := by omega
      have hr2 : h ≤ 2 * (h - mh) := by omega
      have hR := hrat n h c mh x hxn hr1 hr2
      rw [← cond_mul_eq_inter (measurableSet_AK hx0), hD, mul_comm]
      exact mul_le_mul_right hR _
  -- Step 3: the realizations are disjoint, and `0 < K < I` with `Q ≥ ⌊c/2⌋` forces the sup event.
  have h3 : ⋃ x ∈ Sx, AK n mh x ⊆ BSup (min mh (c / 2)) := by
    intro X hX
    simp only [Set.mem_iUnion] at hX
    obtain ⟨x, ⟨hx0, hxI, hxc⟩, hXA⟩ := hX
    obtain ⟨hfm, -⟩ := AK_cases hXA hx0
    have hw : window X 1 x.length = reduce x := window_Cyl hXA.2
    refine ⟨x.length, hx0, ?_, ?_⟩
    · exact ((lt_Itime_iff X _).2 (by rw [hw]; exact hxI)).le
    · unfold minC; rw [hw]
      unfold frkh at hfm; unfold frkc at hxc
      omega
  have hdisj : Sx.PairwiseDisjoint (AK n mh) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.2 fun X hx hy => hxy (AK_disj hx hy)
  calc mu p (LocalEvent n h c ∩ {X | c / 2 ≤ QH X n mh})
      ≤ mu p (⋃ x ∈ Sx, AK n mh x ∩ LocalEvent n h c) := measure_mono h1
    _ ≤ ∑' x : Sx, mu p (AK n mh x ∩ LocalEvent n h c) := measure_biUnion_le _ hSxc _
    _ ≤ ∑' x : Sx, mu p (AK n mh x) * c₀ := tsum_le_tsum fun x => h2 x x.2
    _ = (∑' x : Sx, mu p (AK n mh x)) * c₀ := ENNReal.tsum_mul_right
    _ = mu p (⋃ x ∈ Sx, AK n mh x) * c₀ := by
        rw [measure_biUnion hSxc hdisj fun x hx => measurableSet_AK hx.1]
    _ ≤ mu p (BSup (min mh (c / 2))) * c₀ := by gcongr
    _ = c₀ * mu p (BSup (min mh (c / 2))) := mul_comm _ _

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- **Proposition `prop-no-order-upper`.** With `ψ₀` as in Lemma `prop-I-reg-var`, there is `K`
(depending only on `p`) such that for every `n` and `(h, c) ∈ ℕ²` (`h, c ≥ 1`),
`P(E_n^{h,c}) ≤ K ψ₀((h ∧ c)²) (h ∧ c)^{−2−2μ}`. -/
theorem no_order_upper {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t) (hψsv : IsSlowlyVarying ψ₀)
    (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n h c : ℕ, 1 ≤ h → 1 ≤ c →
      (mu p (LocalEvent n h c)).toReal ≤
        K * (ψ₀ (((min h c : ℕ) : ℝ) ^ 2) * ((min h c : ℕ) : ℝ) ^ (-2 - 2 * coneMu p)) := by
  obtain ⟨K₁, hK₁, hF⟩ := F_bound hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
  obtain ⟨KA, hKA, hA⟩ := BSup_Vt hψpos hψsv hψ
  obtain ⟨KS, hKS, hS⟩ := Vt_scale hψpos hψsv hψ 4
  have hV1 : 0 < Vt p 1 := Vt_pos hψpos hψ
  set K₀ := max (2 * K₁ * KA * KS) (1 / Vt p 1) with hK₀
  have hK₀0 : 0 ≤ K₀ := le_max_of_le_right (by positivity)
  refine ⟨K₀ + 1, by positivity, fun n h c hh hc => ?_⟩
  set s := min h c with hs
  have hs1 : 1 ≤ s := le_min hh hc
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have htarget : ψ₀ ((s : ℝ) ^ 2) * (s : ℝ) ^ (-2 - 2 * coneMu p) =
      Vt p (s ^ 2) / (s : ℝ) ^ 2 := by
    rw [Vt_sq hψ hs1, show (-2 - 2 * coneMu p : ℝ) = -2 + -2 * coneMu p by ring,
      Real.rpow_add hs0, Real.rpow_neg hs0.le, Real.rpow_two]
    field_simp
  rw [htarget]
  have hVs : 0 < Vt p (s ^ 2) := Vt_pos hψpos hψ
  have hprob : (mu p (LocalEvent n h c)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  suffices key : (mu p (LocalEvent n h c)).toReal ≤ K₀ * (Vt p (s ^ 2) / (s : ℝ) ^ 2) by
    calc _ ≤ _ := key
      _ ≤ (K₀ + 1) * (Vt p (s ^ 2) / (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  by_cases h2 : 2 ≤ h ∧ 2 ≤ c
  · obtain ⟨hh2, hc2⟩ := h2
    set m' := min (h / 2) (c / 2) with hm'
    have hsub : LocalEvent n h c ⊆ (LocalEvent n h c ∩ {X | c / 2 ≤ QH X n (h / 2)}) ∪
        swapSeq ⁻¹' (LocalEvent n c h ∩ {X | h / 2 ≤ QH X n (c / 2)}) := by
      intro X hX
      rcases Q_or hh2 hc2 hX with hq | hq
      · exact Or.inl ⟨hX, hq⟩
      · exact Or.inr ⟨LocalEvent_swap.2 hX, hq⟩
    have hswap : mu p (swapSeq ⁻¹' (LocalEvent n c h ∩ {X | h / 2 ≤ QH X n (c / 2)})) =
        mu p (LocalEvent n c h ∩ {X | h / 2 ≤ QH X n (c / 2)}) :=
      (Sheffield.measurePreserving_swapSeq p).measure_preimage_emb
        Sheffield.Proved.Var.measurableEmbedding_swap _
    have hcm : min (c / 2) (h / 2) = m' := min_comm _ _
    have hE : mu p (LocalEvent n h c) ≤
        (ENNReal.ofReal (K₁ / (h : ℝ) ^ 2) + ENNReal.ofReal (K₁ / (c : ℝ) ^ 2)) *
          mu p (BSup m') := by
      calc mu p (LocalEvent n h c)
          ≤ mu p ((LocalEvent n h c ∩ {X | c / 2 ≤ QH X n (h / 2)}) ∪
              swapSeq ⁻¹' (LocalEvent n c h ∩ {X | h / 2 ≤ QH X n (c / 2)})) := measure_mono hsub
        _ ≤ mu p (LocalEvent n h c ∩ {X | c / 2 ≤ QH X n (h / 2)}) +
              mu p (swapSeq ⁻¹' (LocalEvent n c h ∩ {X | h / 2 ≤ QH X n (c / 2)})) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (K₁ / (h : ℝ) ^ 2) * mu p (BSup m') +
              ENNReal.ofReal (K₁ / (c : ℝ) ^ 2) * mu p (BSup m') := by
            rw [hswap]
            refine add_le_add (hF n h c hh2 hc2) ?_
            have := hF n c h hc2 hh2
            rwa [hcm] at this
        _ = _ := (add_mul _ _ _).symm
    have hE' : (mu p (LocalEvent n h c)).toReal ≤
        (K₁ / (h : ℝ) ^ 2 + K₁ / (c : ℝ) ^ 2) * (mu p (BSup m')).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) (measure_ne_top _ _)) hE
      rwa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
    have hsh : (s : ℝ) ≤ h := by exact_mod_cast min_le_left h c
    have hsc : (s : ℝ) ≤ c := by exact_mod_cast min_le_right h c
    have hhc : K₁ / (h : ℝ) ^ 2 + K₁ / (c : ℝ) ^ 2 ≤ 2 * K₁ / (s : ℝ) ^ 2 := by
      have a1 : K₁ / (h : ℝ) ^ 2 ≤ K₁ / (s : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hK₁ (by positivity) (pow_le_pow_left₀ hs0.le hsh 2)
      have a2 : K₁ / (c : ℝ) ^ 2 ≤ K₁ / (s : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hK₁ (by positivity) (pow_le_pow_left₀ hs0.le hsc 2)
      have : 2 * K₁ / (s : ℝ) ^ 2 = K₁ / (s : ℝ) ^ 2 + K₁ / (s : ℝ) ^ 2 := by ring
      linarith
    have hB : (mu p (BSup m')).toReal ≤ KA * Vt p (m' ^ 2) := hA m'
    have hsm : s ≤ 2 * m' + 1 := by omega
    have hV : Vt p (m' ^ 2) ≤ KS * Vt p (s ^ 2) := by
      refine hS _ _ ?_
      have : s ^ 2 ≤ (2 * m' + 1) ^ 2 := Nat.pow_le_pow_left hsm 2
      nlinarith
    have hB0 : 0 ≤ (mu p (BSup m')).toReal := ENNReal.toReal_nonneg
    calc (mu p (LocalEvent n h c)).toReal
        ≤ (K₁ / (h : ℝ) ^ 2 + K₁ / (c : ℝ) ^ 2) * (mu p (BSup m')).toReal := hE'
      _ ≤ (2 * K₁ / (s : ℝ) ^ 2) * (KA * (KS * Vt p (s ^ 2))) := by
          apply mul_le_mul hhc (hB.trans (mul_le_mul_of_nonneg_left hV (by linarith))) hB0
            (by positivity)
      _ = (2 * K₁ * KA * KS) * (Vt p (s ^ 2) / (s : ℝ) ^ 2) := by ring
      _ ≤ K₀ * (Vt p (s ^ 2) / (s : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hs1' : s = 1 := by omega
    rw [hs1']
    simp only [Nat.cast_one, one_pow, div_one]
    calc (mu p (LocalEvent n h c)).toReal ≤ 1 := hprob
      _ = (1 / Vt p 1) * Vt p 1 := by field_simp
      _ ≤ K₀ * Vt p 1 := mul_le_mul_of_nonneg_right (le_max_right _ _) hV1.le

end Upper

/-! ### Proposition `prop-no-order-lower`, conditional on the step `eqn-KQ-pos` -/

/-- The event of `eqn-KQ-pos`: `I > n` and, with `m = ⌊(1−δ)h⌋`,
`(K_{n,m}^H, Q_{n,m}^H) ∈ [n − δ²h², n − δ²h²/2] × [c − δh, c + δh]` (and `K_{n,m}^H > 0`). -/
def KQEv (n h c : ℕ) (δ : ℝ) : Set Seq :=
  {X | X ∈ Igt n ∧ 0 < KH X n ⌊(1 - δ) * h⌋₊ ∧
    (n : ℝ) - δ ^ 2 * (h : ℝ) ^ 2 ≤ KH X n ⌊(1 - δ) * h⌋₊ ∧
    (KH X n ⌊(1 - δ) * h⌋₊ : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / 2 ∧
    (c : ℝ) - δ * h ≤ QH X n ⌊(1 - δ) * h⌋₊ ∧ (QH X n ⌊(1 - δ) * h⌋₊ : ℝ) ≤ c + δ * h}

/-- **The step `eqn-KQ-pos` of the paper's proof of `prop-no-order-lower`** (NOT proved here, and
not an imported result: the paper derives it from [GMS, Theorem A.1]; see the module docstring
for what is missing). For `C > 1`, `δ ∈ (0, 1/2)`:
`P((K, Q) ∈ box, I > n) ≥ c₀ P(I > n)` for `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²`, `n` large. -/
def KQPos (p : unitInterval) : Prop :=
  ∀ C : ℝ, 1 < C → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
      (c : ℝ) ≤ C * √(n : ℝ) → c₀ * (mu p (Igt n)).toReal ≤ (mu p (KQEv n h c δ)).toReal

lemma burgers_length (l : List Burger) : l.length = l.count .H + l.count .C := by
  induction l with
  | nil => simp
  | cons b l ih => rcases burger_cases b with rfl | rfl <;> simp [ih] <;> omega

lemma measurableSet_LocalEvent (n h c : ℕ) : MeasurableSet (LocalEvent n h c) :=
  (depOn_window (a := 1) (b := n)
    (fun r => r.orders = [] ∧ cB r .H = h ∧ cB r .C = c)).measurableSet

lemma measurableSet_Igt (n : ℕ) : MeasurableSet (Igt n) := by
  rw [Igt_eq]; exact (depOn_window (a := 1) (b := n) (fun r => r.orders = [])).measurableSet

/-- The numerator event contains the translate of `{(J_r, L_r) = (k, l), sup_{j ≤ k} |X(−j,−1)| ≤ R}`
when `R ≤ 𝔠(x)`. -/
lemma NumEv_sup {n h m c : ℕ} {x : List Sym} (hxn : x.length < n) {R : ℝ}
    (hR : R ≤ (frkc x : ℝ)) :
    shiftBy ((n : ℤ) + 1) ⁻¹' (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x) ∩
      {X | ∀ j ∈ Finset.Icc 1 (n - x.length), ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ R}) ⊆
      NumEv n h m c x := by
  rintro X ⟨⟨h1, h2, h3⟩, hsup⟩
  have hex := (ex_iff X n (h - m)).2 h1
  have hJ := JHn_JH hex
  refine ⟨⟨hex, by omega⟩, by rw [LHn_LH hex]; exact h3, ?_⟩
  have hs := hsup (n - x.length) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  rw [window_shiftBy] at hs
  have hw : window X (-((n - x.length : ℕ) : ℤ) + ((n : ℤ) + 1)) (-1 + ((n : ℤ) + 1)) =
      window X ((n : ℤ) - JHn X n (h - m)) n := by
    congr 1 <;> push_cast [Nat.cast_sub hxn.le] <;> omega
  rw [hw] at hs
  have hc : cO (window X ((n : ℤ) - JHn X n (h - m)) n) .C ≤
      (window X ((n : ℤ) - JHn X n (h - m)) n).length := by
    unfold cO Reduced.length
    exact (List.count_le_length).trans (Nat.le_add_right _ _)
  have : ((cO (window X ((n : ℤ) - JHn X n (h - m)) n) .C : ℕ) : ℝ) ≤ frkc x := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    linarith
  exact_mod_cast this

lemma arith_Ar {A δ C sn h c r Q : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hC : 0 < C) (hsn : 0 ≤ sn)
    (hδC : δ * (A + 1) * C ^ 2 = 1 / 8) (hh : h ≤ C * sn) (hc : sn / C ≤ c)
    (hQ : c - δ * h ≤ Q) (hr : r ≤ 2 * (δ * h)) : A * r ≤ Q := by
  have k1 : (2 * A + 1) * δ * C ^ 2 ≤ 1 / 4 := by
    have e : (2 * A + 1) * δ * C ^ 2 = 2 * (δ * (A + 1) * C ^ 2) - δ * C ^ 2 := by ring
    have : 0 ≤ δ * C ^ 2 := by positivity
    rw [e, hδC]; linarith
  have hsC : 0 ≤ sn / C := by positivity
  have e2 : (2 * A + 1) * δ * C * sn = ((2 * A + 1) * δ * C ^ 2) * (sn / C) := by
    field_simp
  have k2 : (2 * A + 1) * δ * C * sn ≤ sn / C / 4 := by
    rw [e2]; have := mul_le_mul_of_nonneg_right k1 hsC; linarith
  have k3 : A * r ≤ 2 * A * δ * (C * sn) := by
    have := mul_le_mul_of_nonneg_left hr hA
    have h2 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * A * δ by positivity)
    linarith
  have k4 : δ * h ≤ δ * (C * sn) := mul_le_mul_of_nonneg_left hh hδ
  have e3 : 2 * A * δ * (C * sn) + δ * (C * sn) = (2 * A + 1) * δ * C * sn := by ring
  linarith

lemma arith_ratio {g0 E' δ C n h r k : ℝ} (hg0 : 0 < g0) (hE' : 0 < E') (hδ : 0 < δ)
    (_hC : 0 < C) (_hn : 0 < n) (hh : 0 < h) (hr0 : 0 < r) (hsk : δ * h / 2 ≤ √k) (hk : 0 < k)
    (hr2 : r ≤ 2 * (δ * h)) (hh2 : h ^ 2 ≤ C ^ 2 * n) :
    g0 / (32 * E' * δ ^ 2 * C ^ 2) / n ≤ g0 / (2 * r ^ 3) / (E' / √k) := by
  have hsk0 : 0 < √k := Real.sqrt_pos.2 hk
  have hdh : 0 < δ * h := mul_pos hδ hh
  have e1 : g0 / (2 * r ^ 3) / (E' / √k) = g0 * √k / (2 * r ^ 3 * E') := by field_simp
  have hr3 : r ^ 3 ≤ (2 * (δ * h)) ^ 3 := pow_le_pow_left₀ hr0.le hr2 3
  have step1 : g0 * (δ * h / 2) / (2 * (2 * (δ * h)) ^ 3 * E') ≤ g0 * √k / (2 * r ^ 3 * E') := by
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsk hg0.le) (by positivity)
    have := mul_le_mul_of_nonneg_right hr3 (show 0 ≤ 2 * E' by positivity)
    linarith
  have e2 : g0 * (δ * h / 2) / (2 * (2 * (δ * h)) ^ 3 * E') = g0 / (32 * E' * δ ^ 2 * h ^ 2) := by
    field_simp; ring
  have step2 : g0 / (32 * E' * δ ^ 2 * C ^ 2) / n ≤ g0 / (32 * E' * δ ^ 2 * h ^ 2) := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hg0.le (by positivity)
    have := mul_le_mul_of_nonneg_left hh2 (show 0 ≤ 32 * E' * δ ^ 2 by positivity)
    linarith
  rw [e1]; rw [e2] at step1; linarith

section Lower

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 1600000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- **Proposition `prop-no-order-lower`, `eqn-no-order-lower-cond`** (conditional on the paper's
step `eqn-KQ-pos`, see `KQPos`), in product form: since `E_n^{h,c} ⊆ {I > n}`, this is
`P(E_n^{h,c} | I > n) ≥ c₀ n^{−1}`. Parity `Even (n + h + c)` is added (otherwise
`E_n^{h,c} = ∅`); `n ≥ C²` is replaced by `n ≥ n₀(C)` (for small `n` the paper's statement can
fail, e.g. `h + c > n`). -/
theorem no_order_lower_cond (hKQ : KQPos p) (C : ℝ) (hC : 1 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ h c : ℕ,
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      Even (n + h + c) →
        c₀ / n * (mu p (Igt n)).toReal ≤ (mu p (LocalEvent n h c)).toReal := by
  obtain ⟨A, hA, m0, hreg⟩ := JH_local_reg hSC hLC hHJ hNA hDoney hp0 hp1 8 (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨g0, hg0, m0', hlow⟩ := JH_local_lower hSC hLC hHJ hDoney hp0 hp1 8 (by norm_num)
  obtain ⟨CE, -, hCE, -, N1, hEup, -⟩ := ET_bounds hSC hLC hHJ hNA hDoney hp0 hp1 Shi Shi2
  have hC0 : 0 < C := by linarith
  set δ : ℝ := 1 / (8 * (A + 1) * C ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδC : δ * (A + 1) * C ^ 2 = 1 / 8 := by rw [hδ]; field_simp
  have hδ8 : δ ≤ 1 / 8 := by
    have : 1 ≤ (A + 1) * C ^ 2 := by nlinarith
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨c₁, hc₁, n₁, hKQn⟩ := hKQ C hC δ hδ0 (by linarith)
  set E' : ℝ := CE + 1
  have hE' : 0 < E' := by positivity
  set c₂ : ℝ := g0 / (32 * E' * δ ^ 2 * C ^ 2) with hc₂
  set M₁ : ℝ := (max m0 m0' : ℕ) + 2
  set Nr : ℝ := max (C * M₁ / δ) (8 * C * A) with hNr
  refine ⟨c₂ * c₁, by positivity, max n₁ ⌈Nr ^ 2⌉₊, fun n hn h c hh1 hh2 hc1 hc2 hpar => ?_⟩
  set sn := √(n : ℝ) with hsn
  have hNsn : Nr ≤ sn := by
    rw [hsn]; refine Real.le_sqrt_of_sq_le ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hsn0 : 0 < sn := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hNsn
  have hn0 : (0 : ℝ) < n := by
    have := Real.sqrt_pos.1 (hsn ▸ hsn0); exact this
  have hsq : sn ^ 2 = n := Real.sq_sqrt hn0.le
  -- scale facts
  have hδh : M₁ ≤ δ * h := by
    have h1 : C * M₁ / δ ≤ sn := (le_max_left _ _).trans hNsn
    have h2 : sn ≤ C * h := by rw [div_le_iff₀ hC0] at hh1; linarith
    rw [div_le_iff₀ hδ0] at h1
    have h3 : C * M₁ ≤ C * (δ * h) := by
      have := mul_le_mul_of_nonneg_left h2 hδ0.le
      linarith
    exact le_of_mul_le_mul_left h3 hC0
  have hM₁ : (2 : ℝ) ≤ M₁ := by simp only [M₁]; linarith [(Nat.cast_nonneg (max m0 m0') : (0:ℝ) ≤ _)]
  have hδh8 : δ * h ≤ h / 8 := by
    have := mul_le_mul_of_nonneg_right hδ8 (Nat.cast_nonneg (α := ℝ) h); linarith
  have hh16 : (16 : ℝ) ≤ h := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have e1δ : (1 - δ) * h = h - δ * h := by ring
  set m := ⌊(1 - δ) * h⌋₊ with hm
  have hm1 : (m : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by rw [e1δ]; linarith)
  have hm2 : (1 - δ) * h - 1 < m := by have := Nat.lt_floor_add_one ((1 - δ) * h); linarith
  rw [e1δ] at hm1 hm2
  have hmh : m ≤ h := by
    have : (m : ℝ) ≤ h := by linarith [mul_pos hδ0 hh0]
    exact_mod_cast this
  have hm_pos : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hmlt : m < h := by
    have : (m : ℝ) < h := by linarith [mul_pos hδ0 hh0]
    exact_mod_cast this
  set r := h - m with hr
  have hrR : (r : ℝ) = h - m := by rw [hr]; push_cast [Nat.cast_sub hmh]; ring
  have hr1 : δ * h ≤ r := by rw [hrR]; linarith
  have hr2 : (r : ℝ) ≤ 2 * (δ * h) := by rw [hrR]; linarith
  have hrm0 : m0 ≤ r ∧ m0' ≤ r := by
    have : ((max m0 m0' : ℕ) : ℝ) ≤ r := by linarith
    have := (Nat.cast_le (α := ℝ)).1 this
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  have hr0 : (0 : ℝ) < r := by linarith
  -- the good realizations
  set Sx : Set (List Sym) := {x | 0 < x.length ∧ (reduce x).orders = [] ∧ frkh x = m ∧
    (n : ℝ) - δ ^ 2 * (h : ℝ) ^ 2 ≤ x.length ∧ (x.length : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / 2 ∧
    (c : ℝ) - δ * h ≤ frkc x ∧ (frkc x : ℝ) ≤ c + δ * h} with hSx
  have hSxc : Sx.Countable := Set.to_countable _
  set c₃ := ENNReal.ofReal (c₂ / n)
  -- each good realization
  have hper : ∀ x ∈ Sx, c₃ * mu p (AK n m x ∩ Igt n) ≤ mu p (AK n m x ∩ LocalEvent n h c) := by
    rintro x ⟨hx0, hxI, hfm, hK1, hK2, hQ1, hQ2⟩
    by_cases hpos : mu p (AK n m x) = 0
    · have : mu p (AK n m x ∩ Igt n) = 0 := measure_mono_null Set.inter_subset_left hpos
      rw [this, mul_zero]; exact bot_le
    obtain ⟨-, hxn⟩ := AK_good hx0 hpos
    set k := n - x.length with hk
    have hkR : (k : ℝ) = n - x.length := by rw [hk]; push_cast [Nat.cast_sub hxn.le]; ring
    have hk1' : δ ^ 2 * (h : ℝ) ^ 2 / 2 ≤ k := by rw [hkR]; linarith
    have hk2' : (k : ℝ) ≤ δ ^ 2 * (h : ℝ) ^ 2 := by rw [hkR]; linarith
    have hδh2 : (δ * h) ^ 2 = δ ^ 2 * (h : ℝ) ^ 2 := by ring
    have hδhsq : (4 : ℝ) ≤ (δ * h) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (hM₁.trans hδh) 2; linarith
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    set l : ℤ := (c : ℤ) - frkc x with hl
    have hlR : |(l : ℝ)| ≤ δ * h := by
      rw [hl]; push_cast; rw [abs_le]; constructor <;> linarith
    -- parity
    have hparity : Even ((k : ℤ) + l + r) := by
      have hp1 := Sheffield.Proved.SE.parity_reduce x
      rw [hxI, burgers_length] at hp1
      have e1 : (reduce x).burgers.count .H = m := hfm
      have e2 : (reduce x).burgers.count .C = frkc x := rfl
      rw [e1, e2] at hp1
      obtain ⟨a, ha⟩ := hp1
      obtain ⟨b, hb⟩ := hpar
      refine ⟨(b : ℤ) - a, ?_⟩
      rw [hk, hl, hr]
      push_cast [Nat.cast_sub hxn.le, Nat.cast_sub hmh]
      simp only [List.length_nil] at ha
      omega
    -- the local estimates
    have hrsq1 : (r : ℝ) ^ 2 ≤ (2 * (δ * h)) ^ 2 := pow_le_pow_left₀ hr0.le hr2 2
    have hrsq2 : (δ * h) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hr1 2
    have hkb1 : (r : ℝ) ^ 2 / 8 ≤ k := by
      have : (2 * (δ * h)) ^ 2 = 4 * (δ * h) ^ 2 := by ring
      linarith
    have hkb2 : (k : ℝ) ≤ 8 * (r : ℝ) ^ 2 := by
      have : 0 ≤ (r : ℝ) ^ 2 := by positivity
      linarith
    have hlb : |(l : ℝ)| ≤ 8 * r := by linarith
    have hL := hlow r hrm0.2 k l hkb1 hkb2 hlb hparity
    have hR := hreg r hrm0.1 k l hkb1 hkb2 hlb hparity
    -- `A r ≤ 𝔠(x)`
    have hAr : A * r ≤ (frkc x : ℝ) :=
      arith_Ar hA.le hδ0.le hC0 hsn0.le hδC hh2 hc1 hQ1 hr2
    -- numerator
    have hnum : ENNReal.ofReal (g0 / (2 * (r : ℝ) ^ 3)) ≤ mu p (NumEv n h m c x) := by
      refine le_trans ?_ (measure_mono (NumEv_sup (h := h) (m := m) (c := c) hxn hAr))
      have hmp : MeasurePreserving (shiftEquiv ((n : ℤ) + 1)) (mu p) (mu p) :=
        Sheffield.Proved.VC.mp_shiftBy p _
      have e := hmp.measure_preimage_equiv (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x) ∩
        {X | ∀ j ∈ Finset.Icc 1 (n - x.length), ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * r})
      change mu p (shiftBy ((n : ℤ) + 1) ⁻¹' _) = _ at e
      rw [e, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      have : g0 / (2 * (r : ℝ) ^ 3) = (1 - 1 / 2) * (g0 / (r : ℝ) ^ 3) := by ring
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_left hL (by norm_num)) hR
    have hden : mu p (Rn n x) ≤ ENNReal.ofReal (E' / √(k : ℝ)) := by
      rw [mu_Rn p hxn, ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (ET k))]
      refine ENNReal.ofReal_le_ofReal ((hEup k hk1).trans ?_)
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hsk : δ * h / 2 ≤ √(k : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (δ * h / 2) ^ 2 = (δ * h) ^ 2 / 4 := by ring
      rw [this]; linarith
    have hratio : c₃ ≤ mu p (NumEv n h m c x) / mu p (Rn n x) := by
      refine le_trans ?_ (ENNReal.div_le_div hnum hden)
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh2' : (h : ℝ) ^ 2 ≤ C ^ 2 * n := by
        rw [← hsq, ← mul_pow]; exact pow_le_pow_left₀ hh0.le hh2 2
      exact arith_ratio hg0 hE' hδ0 hC0 hn0 hh0 hr0 hsk (by exact_mod_cast hk1) hr2 hh2'
    have hD := DFormula1 p (n := n) (h := h) (c := c) (m := m) hm_pos hmlt x hx0 hxI hpos
    rw [← cond_mul_eq_inter (measurableSet_AK hx0) (LocalEvent n h c), hD]
    calc c₃ * mu p (AK n m x ∩ Igt n) ≤ c₃ * mu p (AK n m x) := by
          gcongr; exact Set.inter_subset_left
      _ ≤ _ := mul_le_mul_left hratio _
  -- the KQ event is covered by the good realizations
  have hcov : KQEv n h c δ ⊆ ⋃ x ∈ Sx, AK n m x ∩ Igt n := by
    rintro X ⟨hI, hK0, hK1, hK2, hQ1, hQ2⟩
    obtain ⟨hKP, hKn⟩ := KH_spec hK0
    set K := KH X n m
    have hw : window X 1 K = reduce (pref X K) := by
      have := window_Cyl (mem_Cyl_pref X K); rwa [pref_length] at this
    have hS : pref X K ∈ Sx := by
      refine ⟨by rw [pref_length]; exact hK0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hw]; exact hI K hK0 (by omega)
      · unfold frkh; rw [← hw]; exact hKP.2.1
      · rw [pref_length]; exact hK1
      · rw [pref_length]; exact hK2
      · unfold frkc; rw [← hw]; exact hQ1
      · unfold frkc; rw [← hw]; exact hQ2
    exact Set.mem_biUnion hS ⟨⟨(pref_length X K).symm, mem_Cyl_pref X K⟩, hI⟩
  have hdisj : ∀ (B : Set Seq), Sx.PairwiseDisjoint (fun x => AK n m x ∩ B) := by
    intro B x _ y _ hxy
    exact Set.disjoint_left.2 fun X hx hy => hxy (AK_disj hx.1 hy.1)
  have hmeasB : ∀ (B : Set Seq), MeasurableSet B → ∀ x ∈ Sx, MeasurableSet (AK n m x ∩ B) :=
    fun B hB x hx => (measurableSet_AK hx.1).inter hB
  have hmain : c₃ * mu p (KQEv n h c δ) ≤ mu p (LocalEvent n h c) := by
    calc c₃ * mu p (KQEv n h c δ) ≤ c₃ * mu p (⋃ x ∈ Sx, AK n m x ∩ Igt n) := by
          gcongr
      _ = ∑' x : Sx, c₃ * mu p (AK n m x ∩ Igt n) := by
          rw [measure_biUnion hSxc (hdisj _) (hmeasB _ (measurableSet_Igt n)),
            ENNReal.tsum_mul_left]
      _ ≤ ∑' x : Sx, mu p (AK n m x ∩ LocalEvent n h c) := tsum_le_tsum fun x => hper x x.2
      _ = mu p (⋃ x ∈ Sx, AK n m x ∩ LocalEvent n h c) :=
          (measure_biUnion hSxc (hdisj _) (hmeasB _ (measurableSet_LocalEvent n h c))).symm
      _ ≤ mu p (LocalEvent n h c) := measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
  have hmainR : c₂ / n * (mu p (KQEv n h c δ)).toReal ≤ (mu p (LocalEvent n h c)).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hKQ' := hKQn n ((le_max_left _ _).trans hn) h c hh1 hh2 hc1 hc2
  calc c₂ * c₁ / n * (mu p (Igt n)).toReal = c₂ / n * (c₁ * (mu p (Igt n)).toReal) := by ring
    _ ≤ c₂ / n * (mu p (KQEv n h c δ)).toReal := by gcongr
    _ ≤ _ := hmainR

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- **Proposition `prop-no-order-lower`, `eqn-no-order-lower`** (conditional on `eqn-KQ-pos`):
`P(E_n^{h,c}) ≥ c₀ ψ₀(n) n^{−1−μ}`. -/
theorem no_order_lower (hKQ : KQPos p) {ψ₀ : ℝ → ℝ}
    (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))
    (C : ℝ) (hC : 1 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ h c : ℕ,
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      Even (n + h + c) →
        c₀ * (ψ₀ n * (n : ℝ) ^ (-1 - coneMu p)) ≤ (mu p (LocalEvent n h c)).toReal := by
  obtain ⟨c₀, hc₀, n₀, hb⟩ := no_order_lower_cond hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hKQ C hC
  refine ⟨c₀, hc₀, max n₀ 1, fun n hn h c hh1 hh2 hc1 hc2 hpar => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have e : c₀ * (ψ₀ n * (n : ℝ) ^ (-1 - coneMu p)) = c₀ / n * (mu p (Igt n)).toReal := by
    rw [hψ n hn1, show (-1 - coneMu p : ℝ) = -1 + -coneMu p by ring, Real.rpow_add hn0,
      Real.rpow_neg_one]
    field_simp
  rw [e]
  exact hb n ((le_max_left _ _).trans hn) h c hh1 hh2 hc1 hc2 hpar

end Lower

end FK2
end GMS
