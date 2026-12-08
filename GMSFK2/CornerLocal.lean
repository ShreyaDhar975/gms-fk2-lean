import GMSFK2.KQPos
import GMSFK2.IntervalRegVar
import GMSFK2.CornerLower
import GMSFK2.BlockSplit
import GMSFK2.JHFinite
import GMSFK2.JTime

/-!
# §4.2: local estimates with few orders

Lemma `prop-interval-local` (assertions 1, 2), Lemma `prop-corner-to-interval` and Proposition
`prop-corner-local` (assertions 1, 2) of Gwynne–Sun (arXiv 1505.03375, tex l.1887–2099).
The two regularity assertions (`item-interval-reg`, `item-corner-reg`) are proved in
`GMSFK2/CornerReg.lean` (`interval_local_reg`, `corner_local_reg`); the "Blocked" note below is historical.

## Notation
* `clRen X i`: `X(−i,−1)` contains no orders (`i = 0` allowed: the empty word).
* `clv p j = P(P > j)`, `clW p k = ∑_{j=0}^{k} P(P > j)`, so `ψ₂(k) k^μ = W(k)` (`cl_psi2_eq`) with
  `ψ₂ = psi2 p` of `IntervalRegVar.lean`. `Vt p n = P(I > n) = ψ₀(n) n^{−μ}`, where `ψ₀` is any
  function with this representation (as in `NoOrderBounds.lean`; `I_reg_var_repr` provides one).
* `olP X n k = P̄_{n,k}` (`Nat.findGreatest`), `olE n k r h c = Ē_{n,k,r}^{h,c}`.
* `cEv n k r h c X j` is `(eqn-corner-local-event)` at `j ∈ ℕ = {1,2,…}`; `cornerE = E_{n,k,r}^{h,c}`,
  `cornerJ = J_{n,k,r}^{h,c}` (`n+1` if none); `tildeE = Ẽ_{n,k,r}^{h,c}`
  (`eqn-corner-local-event-J^H`, with `J_h^H` required to exist). `tildeE_sub_cornerE` is the
  paper's `Ẽ ⊆ E`.

## Results
* `interval_local_upper` (assertion 1, corrected, see Deviations), `interval_local_lower`
  (assertion 2).
* `corner_to_interval` (`prop-corner-to-interval`): for every `j ≤ n` and every event `S` determined
  by `X_{−j} … X_{−1}` with `S ⊆ {J = j}`, `P(S ∩ Ē_{n+Br²,Br²,Br}^{h,c}) ≥ (1−q) P(S)`;
  `corner_to_interval_real` is the paper's conditional form for realizations `x` of
  `X_{−J} … X_{−1}` with positive probability.
* `corner_local_upper` (assertion 1), `corner_local_lower` (assertion 2).
Implicit constants are explicit `∃` placed before the universally quantified parameters.

## Earlier results used
* `prop-no-order-upper` (`no_order_upper`) and `prop-no-order-lower` (`no_order_lower_cond'`) —
  through the bounds on `P(Q_m)` (`cl_clQ_upper`, `cl_Q_ge`).
* `prop-I-reg-var` (via the `ψ₀`-representation and `Vt_scale`), `prop-P-reg-var`
  (`P_reg_var_repr`), the last-renewal decomposition behind `prop-P-interval-reg-var`
  (`Bset`, `orders_shift`, `measure_Bset`, `measure_NoOrdE_back` of `IntervalRegVar.lean`).
  The asymptotic statement `P_interval_reg_var` itself is not needed: exact sums over the last
  renewal time give the bounds for all `k`.
* `eqn-J^H-sup-big` (`JH_sup_big`), `J_m^H < ∞` a.s. (`mu_HJ_one`), the backward form of
  Sheffield's Lemma 3.13 (`wordlength_back`), `prop-J^H-corner-lower` (`JH_corner_lower`),
  and the deterministic `J`-time facts (`JH_eq_iff`, `JT_iff`, `NH_mono`, `concatR_noOrd`).

## Deviations from the paper (minimal, with reasons)
* `prop-interval-local`: the hypothesis `h, c ≥ n^{ξ/2}` is dropped. `ξ` is not defined in §4.2,
  and the proofs do not use the hypothesis.
* **Assertion 1 of `prop-interval-local` is false as stated**. It needs the extra hypothesis
  `2r ≤ h ∧ c ∨ (h ∧ c)² ≤ C n`. Counterexample: `h = c = r = n`, `k = ⌊n/2⌋`. Then
  `|N_H − h| ≤ r` always holds, so `Ē = {P̄ > 0}` has probability `≥ P(I > n) W(k)`, while the
  right side is `≍ P(I > n²) W(k)`, and `P(I > n)/P(I > n²) → ∞`. The paper's proof sums
  `prop-no-order-upper` over `h' ∈ [0 ∨ (h−r), h+r]`, where `h'` can be close to `0`. When
  `2r ≤ h∧c` the paper's route works (`cl_clQ_upper`); when `(h∧c)² ≤ C n` we use
  `P(Ē) ≤ P(I > n−k) W(k)`. In both cases the bound holds for all `n` (no `n_*`). Assertion 2
  needs no parity hypothesis: the sum is over parity-admissible `(h',c')` only.
* `prop-corner-to-interval`: the hypotheses `k ≤ n`, `r² ≤ C k`, `r ≤ C(h∧c)` are unused and
  dropped. Route changes:
  - the Dynkin–Lamperti step is replaced by the elementary renewal bound
    `P(no renewal in [a,b]) · P(P > a) ≤ P(P > b−a)` (`cl_noRen_bound`) together with
    `prop-P-reg-var` (`clv_ratio`);
  - "at least `r` burgers of each type" uses `eqn-J^H-sup-big` and H/C symmetry instead of
    [Sheffield, Thm 2.5];
  - **gap repaired**: `Ē_{n+Br²,…}` concerns the *last* renewal in `[n, n+Br²]`, which can lie
    beyond `|x| + B₁r²`. So the word-length sup must be controlled up to `|x| + (B+B₀)r²`, not
    `|x| + B₁r²`. `B` is chosen with `B₂² ≥ 4a²(2B₁ + B₂ + 1)` (backward Lemma 3.13).
* `prop-corner-local`, assertion 1: the hypothesis `r ≤ C(h∧c)` is unused and dropped. Route:
  `P(E) ≤ 2 P(Ē_{n+Br²,Br²,Br})` (corner-to-interval with `q = 1/2`). If `2Br ≤ h∧c` we use the
  interval bound; otherwise `(h∧c)² < 4B²C n` and `P(Ē) ≤ P(I > n) W(Br²)`. The interval
  assertion 1 is never applied with `k ≤ n/2`, which may fail here.
* `prop-corner-local`, assertion 2. **The paper's argument is repaired**: its stopping time
  `P̲* = P̲_{n−r², r², r/8}^{h−r/8, c−r/8}` does not work, for three reasons:
  1. its window `[n−2r², n−r²]` can start before `n−k`;
  2. its count box allows `N_H = h`, so `J_h^H` may already have happened;
  3. `X(−P̲*,−1)` may contain many orders, and then the continuation cannot be controlled.
  Also `h − r/8` can be negative.

  Instead we take `ρ = ⌊min(r,h,c)/8⌋` and let `j` be the first *order-free* time in
  `[n−⌊k/2⌋, n−⌊k/4⌋]` with counts within `ρ` of `(h−2ρ, c−2ρ)`. This is a backward stopping time,
  and its probability is bounded below by `interval_local_lower`. The continuation is bounded
  below by summing `prop-J^H-corner-lower` over a box of `(J, L)` (`clT_lower`), and the
  regeneration at an order-free time is deterministic (`cl_tilde_det`).
* `ℕ = {1, 2, …}`: `j ≥ 1` in `cEv`; `r, h, c ≥ 1` where needed.

## (Historical, now resolved in CornerReg.lean) Blocked: assertions `item-interval-reg` and `item-corner-reg`
`item-interval-reg` is the paper's `(eqn-olP-reg)`, which it takes from **Theorem `thm-local-conv`**
(not yet proved). The precise input needed is the following tightness statement. For each `C > 1`
and `q ∈ (0,1)` there are `A > 0` and `n_*` such that, for all `m ≥ n_*` and
`(h,c) ∈ [m^{1/2}/C, C m^{1/2}]²` with `Even (m+h+c)`,
`P(sup_{j ≤ m} |X(1,j)| ≤ A m^{1/2} | E_m^{h,c}) ≥ 1 − q`.
By translation and the last-renewal decomposition, this gives `item-interval-reg` (with `2C` in
place of `C`). `item-corner-reg` is deduced from `item-interval-reg` plus the results proved here.

## Imported premises
No new premises. The following existing ones are used:
* `SheffieldCoupling`, `LevelCross`, `HitJointLaw`, `NormalAttraction`, `DoneyLLT`, `Shimura43`,
  `Shimura2` (through `no_order_upper`, `JH_sup_big`, `JH_corner_lower`);
* `BMSupport`, `MeanderUniform`, `MinCDFCont`, `MeanderLimit`, `MeanderSupport` (through
  `no_order_lower_cond'`);
* `RenewalTauberian` (through `P_reg_var_repr`).
Axioms: standard only.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA FS AO
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### Renewal quantities -/

/-- `v(j) = P(P > j)`. -/
def clv (p : unitInterval) (j : ℕ) : ℝ := (mu p (Pgt j)).toReal

/-- `W(k) = ∑_{j=0}^{k} P(P > j)`, so that `ψ₂(k) k^μ = W(k)` for `k ≥ 1`. -/
def clW (p : unitInterval) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), clv p j

section Basic

variable (p : unitInterval)

lemma clv_nonneg (j : ℕ) : 0 ≤ clv p j := ENNReal.toReal_nonneg

lemma clv_le_one (j : ℕ) : clv p j ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma clv_anti {i j : ℕ} (h : i ≤ j) : clv p j ≤ clv p i :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Pgt_anti h))

lemma clv_zero : clv p 0 = 1 := by
  have : Pgt 0 = Set.univ := by
    ext X; simp only [Pgt, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro j hj1 hj2; push_cast at hj2; omega
  simp [clv, this]

lemma clW_mono {k k' : ℕ} (h : k ≤ k') : clW p k ≤ clW p k' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun j _ _ => clv_nonneg p j

lemma cl_one_le_clW (k : ℕ) : 1 ≤ clW p k := by
  have := clW_mono p (Nat.zero_le k)
  simpa [clW, clv_zero] using this

lemma clW_pos (k : ℕ) : 0 < clW p k := lt_of_lt_of_le one_pos (cl_one_le_clW p k)

/-- Block bound: `∑_{j < M(t+1)} v(j) ≤ M ∑_{j ≤ t} v(j)`. -/
lemma clW_block (t M : ℕ) :
    ∑ j ∈ Finset.range (M * (t + 1)), clv p j ≤ M * clW p t := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show (M + 1) * (t + 1) = M * (t + 1) + (t + 1) by ring, Finset.sum_range_add]
    have h2 : ∑ x ∈ Finset.range (t + 1), clv p (M * (t + 1) + x) ≤ clW p t :=
      Finset.sum_le_sum fun x _ => clv_anti p (by omega)
    push_cast
    linarith

lemma clW_le_mul {t M K : ℕ} (hK : K + 1 ≤ M * (t + 1)) :
    clW p K ≤ M * clW p t := by
  refine le_trans ?_ (clW_block p t M)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun j _ _ => clv_nonneg p j

/-- `ψ₂(k) k^μ = W(k)` for `k ≥ 1`. -/
lemma cl_psi2_eq {k : ℕ} (hk : 1 ≤ k) :
    psi2 p k = clW p k * (k : ℝ) ^ (-coneMu p) := by
  unfold psi2 sumPsi
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [max_eq_left hk1, show -(1 - (1 - coneMu p)) = -coneMu p by ring, Nat.floor_natCast]
  congr 1
  have hgm : Measurable fun s : ℝ => clv p ⌊s⌋₊ :=
    (measurable_from_nat (f := clv p)).comp Nat.measurable_floor
  have hii : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s : ℝ => (mu p (Pgt ⌊s⌋₊)).toReal) volume a b := fun a b ha hab =>
    iiOfBdd (B := 1) hgm (fun x _ => by
      rw [abs_of_nonneg (clv_nonneg p _)]; exact clv_le_one p _) ha hab
  have key : ∀ K : ℕ, ∫ s in (0 : ℝ)..(K : ℝ), (mu p (Pgt ⌊s⌋₊)).toReal =
      ∑ j ∈ Finset.range K, clv p j := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      rw [Finset.sum_range_succ, ← ih, Nat.cast_succ,
        ← intervalIntegral.integral_add_adjacent_intervals (hii _ _ le_rfl hK)
          (hii _ _ hK (by linarith))]
      congr 1
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (g := fun _ => clv p K) (fun s hs => by
          have hs0 : (0 : ℝ) ≤ s := le_trans hK hs.1.le
          show clv p ⌊s⌋₊ = clv p K
          rw [(Nat.floor_eq_iff hs0).2 ⟨hs.1.le, hs.2⟩]),
        setIntegral_const, measureReal_def, Real.volume_Ioo]
      simp
  have := key (k + 1)
  push_cast at this
  rw [this]; rfl

/-! ### Renewal times (times `i` with `X(−i,−1)` free of orders) -/

/-- `X(−i,−1)` contains no orders. -/
def clRen (X : Seq) (i : ℕ) : Prop := (window X (-(i : ℤ)) (-1)).orders = []

lemma clRen_zero (X : Seq) : clRen X 0 := by
  unfold clRen; rw [PS.window_empty X (by norm_num)]; rfl

lemma cl_orders_shift {X : Seq} {i : ℕ} (h0 : clRen X i) {l : ℤ} (hl : 1 ≤ l) :
    (window X (-l + -(i : ℤ)) (-1)).orders =
      (window X (-l + -(i : ℤ)) (-1 + -(i : ℤ))).orders := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · exact orders_shift hi h0 hl

lemma cl_disj_B (i j : ℕ) :
    Disjoint (Finset.Icc (-(i : ℤ)) (-1)) (Finset.Icc (-(j : ℤ) + -(i : ℤ)) (-1 + -(i : ℤ))) := by
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  simp only [Finset.mem_Icc] at hx hy
  omega

lemma cl_mu_B {i : ℕ} {A : Set Seq} (hA : DepOn (Finset.Icc (-(i : ℤ)) (-1)) A) (j : ℕ) :
    mu p (A ∩ Bset i j) = mu p A * mu p (Pgt j) := by
  rw [indep_inter p (cl_disj_B i j) hA (depOn_Bset _ _), measure_Bset]

lemma cl_mu_NoOrd (i : ℕ) : mu p (NoOrdE (-(i : ℤ)) (-1)) = mu p (Igt i) := by
  rw [measure_NoOrdE_back, Igt_eq]; rfl

/-- No renewal in `[a, b]`. -/
def clNoRen (a b : ℕ) : Set Seq := {X | ∀ j, a ≤ j → j ≤ b → ¬ clRen X j}

lemma cl_clNoRen_sub {a b : ℕ} (ha : 1 ≤ a) :
    clNoRen a b ⊆ ⋃ i ∈ Finset.range a, (NoOrdE (-(i : ℤ)) (-1) ∩ Bset i (b - i)) := by
  intro X hX
  set i := Nat.findGreatest (fun i => clRen X i) (a - 1) with hi_def
  have hi : clRen X i :=
    Nat.findGreatest_spec (P := fun i => clRen X i) (Nat.zero_le _) (clRen_zero X)
  have hia : i ≤ a - 1 := Nat.findGreatest_le _
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨i, by omega, hi, fun l hl1 hl2 hl => ?_⟩
  rw [← cl_orders_shift hi hl1] at hl
  obtain ⟨l', rfl⟩ : ∃ l' : ℕ, l = l' := ⟨l.toNat, by omega⟩
  have e : -(l' : ℤ) + -(i : ℤ) = -((i + l' : ℕ) : ℤ) := by push_cast; ring
  rw [e] at hl
  by_cases hlt : i + l' ≤ a - 1
  · exact Nat.findGreatest_is_greatest (P := fun i => clRen X i) (by omega) hlt hl
  · exact hX (i + l') (by omega) (by omega) hl

lemma cl_sum_Vt_le (a : ℕ) :
    (∑ i ∈ Finset.range a, Vt p i * clv p (a - 1 - i)) ≤ 1 := by
  set D : ℕ → Set Seq := fun i => NoOrdE (-(i : ℤ)) (-1) ∩ Bset i (a - 1 - i) with hD
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range a)) D := by
    intro i hi i' hi' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    have key : ∀ i i', i < i' → i' < a → ∀ X, X ∈ D i → X ∈ D i' → False := by
      intro i i' hlt hi' X hX hX'
      have hB := hX.2 ((i' : ℤ) - i) (by omega) (by omega)
      rw [← cl_orders_shift hX.1 (by omega)] at hB
      apply hB
      have e : -((i' : ℤ) - i) + -(i : ℤ) = -(i' : ℤ) := by ring
      rw [e]; exact hX'.1
    refine Set.disjoint_left.2 fun X hX hX' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i i' h hi' X hX hX'
    · exact key i' i h hi X hX' hX
  have hm : ∀ i ∈ Finset.range a, MeasurableSet (D i) := fun i _ =>
    (depOn_NoOrdE _ _).measurableSet.inter (depOn_Bset _ _).measurableSet
  have h1 := measureReal_biUnion_finset hdisj hm (μ := mu p)
  have h2 : (mu p).real (⋃ i ∈ Finset.range a, D i) ≤ 1 := measureReal_le_one
  rw [h1] at h2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h2
  simp only [hD, measureReal_def]
  rw [cl_mu_B p (depOn_NoOrdE _ _), ENNReal.toReal_mul, cl_mu_NoOrd]; rfl

/-- `P(no renewal in [a, b]) · v(a) ≤ v(b − a)`. -/
lemma cl_noRen_bound {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (mu p (clNoRen a b)).toReal * clv p a ≤ clv p (b - a) := by
  have h1 : (mu p (clNoRen a b)).toReal ≤
      ∑ i ∈ Finset.range a, Vt p i * clv p (b - i) := by
    rw [← measureReal_def]
    refine (measureReal_mono (cl_clNoRen_sub ha) (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)))
    rw [measureReal_def, cl_mu_B p (depOn_NoOrdE _ _), ENNReal.toReal_mul, cl_mu_NoOrd]; rfl
  have h2 : ∑ i ∈ Finset.range a, Vt p i * clv p (b - i) ≤
      (∑ i ∈ Finset.range a, Vt p i) * clv p (b - a) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_range] at hi
    exact mul_le_mul_of_nonneg_left (clv_anti p (by omega)) (Vt_nonneg p i)
  have h3 : (∑ i ∈ Finset.range a, Vt p i) * clv p a ≤ 1 := by
    refine le_trans ?_ (cl_sum_Vt_le p a)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_range] at hi
    exact mul_le_mul_of_nonneg_left (clv_anti p (by omega)) (Vt_nonneg p i)
  have hva := clv_nonneg p a
  have hvb := clv_nonneg p (b - a)
  have hS : 0 ≤ ∑ i ∈ Finset.range a, Vt p i := Finset.sum_nonneg fun i _ => Vt_nonneg p i
  calc (mu p (clNoRen a b)).toReal * clv p a
      ≤ ((∑ i ∈ Finset.range a, Vt p i) * clv p (b - a)) * clv p a :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hva
    _ = ((∑ i ∈ Finset.range a, Vt p i) * clv p a) * clv p (b - a) := by ring
    _ ≤ 1 * clv p (b - a) := mul_le_mul_of_nonneg_right h3 hvb
    _ = clv p (b - a) := one_mul _

/-- From `P(P > n) = ψ₁(n) n^{−(1−μ)}` with `ψ₁` slowly varying: for every `ε > 0` there is `M` with
`P(P > M a) ≤ ε P(P > a)` for all `a ≥ 1`. (This replaces the Dynkin–Lamperti theorem.) -/
lemma clv_ratio {ψ₁ : ℝ → ℝ} (hψ₁pos : ∀ t, 0 < ψ₁ t) (hψ₁sv : IsSlowlyVarying ψ₁)
    (hψ₁ : ∀ n : ℕ, 1 ≤ n → clv p n = ψ₁ n * (n : ℝ) ^ (-(1 - coneMu p)))
    (hμ1 : coneMu p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ a : ℕ, 1 ≤ a → clv p (M * a) ≤ ε * clv p a := by
  have hβ : 0 < 1 - coneMu p := by linarith
  -- `M₀^{−(1−μ)} ≤ ε/2`
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - coneMu p))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hT.eventually (ge_mem_nhds (half_pos hε)))
  set M₀ := max M₁ 1 with hM₀
  have hM₀1 : 1 ≤ M₀ := le_max_right _ _
  have hM₀ε : (M₀ : ℝ) ^ (-(1 - coneMu p)) ≤ ε / 2 := hM₁ M₀ (le_max_left _ _)
  have hlim := (hψ₁sv M₀ (by exact_mod_cast hM₀1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  set n₁ := max n₂ 1 with hn₁
  have hn₁1 : 1 ≤ n₁ := le_max_right _ _
  have hbig : ∀ a : ℕ, n₁ ≤ a → clv p (M₀ * a) ≤ ε * clv p a := by
    intro a ha
    have ha1 : 1 ≤ a := hn₁1.trans ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hr := hn₂ a ((le_max_left _ _).trans ha)
    simp only [Function.comp] at hr
    have hψa := hψ₁pos a
    have hr' : ψ₁ (M₀ * a) ≤ 2 * ψ₁ a := by
      rw [div_lt_iff₀ hψa] at hr; linarith
    rw [hψ₁ _ (Nat.one_le_iff_ne_zero.2 (by positivity)), hψ₁ a ha1]
    push_cast
    rw [Real.mul_rpow (by positivity) ha0.le]
    have hpa : 0 < (a : ℝ) ^ (-(1 - coneMu p)) := Real.rpow_pos_of_pos ha0 _
    have hpM : 0 ≤ (M₀ : ℝ) ^ (-(1 - coneMu p)) := by positivity
    calc ψ₁ (M₀ * a) * ((M₀ : ℝ) ^ (-(1 - coneMu p)) * (a : ℝ) ^ (-(1 - coneMu p)))
        ≤ (2 * ψ₁ a) * ((ε / 2) * (a : ℝ) ^ (-(1 - coneMu p))) := by
          apply mul_le_mul hr' (mul_le_mul_of_nonneg_right hM₀ε hpa.le) (by positivity)
            (by positivity)
      _ = ε * (ψ₁ a * (a : ℝ) ^ (-(1 - coneMu p))) := by ring
  refine ⟨M₀ * n₁, Nat.one_le_iff_ne_zero.2 (by positivity), fun a ha => ?_⟩
  rcases le_or_gt n₁ a with h | h
  · calc clv p (M₀ * n₁ * a) ≤ clv p (M₀ * a) := clv_anti p (by
        simpa using Nat.mul_le_mul_right a (Nat.mul_le_mul_left M₀ hn₁1))
      _ ≤ ε * clv p a := hbig a h
  · calc clv p (M₀ * n₁ * a) ≤ clv p (M₀ * n₁) := clv_anti p (Nat.le_mul_of_pos_right _ ha)
      _ ≤ ε * clv p n₁ := hbig n₁ le_rfl
      _ ≤ ε * clv p a := mul_le_mul_of_nonneg_left (clv_anti p h.le) hε.le

/-! ### The last renewal time `P̄_{n,k}` and the event `Ē_{n,k,r}^{h,c}` -/

/-- `P̄_{n,k}`: the largest `j ∈ [n−k, n]` with `X(−j,−1)` free of orders (`0` if there is none). -/
def olP (X : Seq) (n k : ℕ) : ℕ := Nat.findGreatest (fun j => n - k ≤ j ∧ clRen X j) n

/-- The event `Ē_{n,k,r}^{h,c}` of Lemma `prop-interval-local`. -/
def olE (n k r h c : ℕ) : Set Seq :=
  {X | 0 < olP X n k ∧ |(NH X (olP X n k) : ℤ) - h| ≤ r ∧ |(NC X (olP X n k) : ℤ) - c| ≤ r}

/-- The count predicate: no orders, and counts within `r` of `(h, c)`. -/
def clCnt (r h c : ℕ) (w : Reduced) : Prop :=
  w.orders = [] ∧ |(cB w .H : ℤ) - h| ≤ r ∧ |(cB w .C : ℤ) - c| ≤ r

/-- `X(−i,−1)` satisfies the count predicate. -/
def clQ (r h c i : ℕ) : Set Seq := {X | clCnt r h c (window X (-(i : ℤ)) (-1))}

lemma cl_depOn_clQ (r h c i : ℕ) : DepOn (Finset.Icc (-(i : ℤ)) (-1)) (clQ r h c i) :=
  depOn_window _

lemma cl_olE_sub {n k r h c : ℕ} (hk : k < n) :
    olE n k r h c ⊆ ⋃ j ∈ Finset.range (k + 1), (clQ r h c (n - j) ∩ Bset (n - j) j) := by
  intro X ⟨hpos, hH, hC⟩
  set M := olP X n k with hM
  have hPM : n - k ≤ M ∧ clRen X M := Nat.findGreatest_of_ne_zero hM.symm hpos.ne'
  have hMn : M ≤ n := Nat.findGreatest_le n
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨n - M, by omega, ?_, ?_⟩
  · rw [show n - (n - M) = M by omega]
    exact ⟨hPM.2, hH, hC⟩
  · rw [show n - (n - M) = M by omega]
    intro l hl1 hl2 hl
    rw [← cl_orders_shift hPM.2 hl1] at hl
    obtain ⟨l', rfl⟩ : ∃ l' : ℕ, l = l' := ⟨l.toNat, by omega⟩
    have e : -(l' : ℤ) + -(M : ℤ) = -((M + l' : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hl
    exact Nat.findGreatest_is_greatest (P := fun j => n - k ≤ j ∧ clRen X j)
      (show M < M + l' by omega) (by omega) ⟨by omega, hl⟩

lemma cl_olP_eq {X : Seq} {n k j : ℕ} (hj : j ≤ k) (hjn : j < n) (hR : clRen X (n - j))
    (hB : X ∈ Bset (n - j) j) : olP X n k = n - j := by
  unfold olP
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun _ => ⟨by omega, hR⟩, fun m hm1 hm2 hm => ?_⟩
  obtain ⟨-, hm3⟩ := hm
  have := hB ((m : ℤ) - (n - j : ℕ)) (by omega) (by omega)
  rw [← cl_orders_shift hR (by omega)] at this
  apply this
  rw [show -((m : ℤ) - (n - j : ℕ)) + -((n - j : ℕ) : ℤ) = -(m : ℤ) by ring]
  exact hm3

lemma cl_sub_olE {n k r h c j : ℕ} (hj : j ≤ k) (hjn : j < n) :
    clQ r h c (n - j) ∩ Bset (n - j) j ⊆ olE n k r h c := by
  intro X ⟨⟨h0, hH, hC⟩, hB⟩
  have e := cl_olP_eq hj hjn h0 hB
  refine ⟨by omega, ?_, ?_⟩ <;> simp only [NH, NC, e] <;> assumption

lemma cl_mu_clQ_B (r h c i j : ℕ) :
    (mu p (clQ r h c i ∩ Bset i j)).toReal = (mu p (clQ r h c i)).toReal * clv p j := by
  rw [cl_mu_B p (cl_depOn_clQ _ _ _ _), ENNReal.toReal_mul]; rfl

/-- Upper decomposition: `P(Ē) ≤ ∑_{j ≤ k} P(Q_{n−j}) v(j)`. -/
lemma cl_olE_le_sum {n k r h c : ℕ} (hk : k < n) :
    (mu p (olE n k r h c)).toReal ≤
      ∑ j ∈ Finset.range (k + 1), (mu p (clQ r h c (n - j))).toReal * clv p j := by
  rw [← measureReal_def]
  refine (measureReal_mono (cl_olE_sub hk) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)))
  rw [measureReal_def, cl_mu_clQ_B]

/-- Lower decomposition: `P(Ē) ≥ ∑_{j ≤ k} P(Q_{n−j}) v(j)`. -/
lemma cl_sum_le_olE {n k r h c : ℕ} (hk : k < n) :
    ∑ j ∈ Finset.range (k + 1), (mu p (clQ r h c (n - j))).toReal * clv p j ≤
      (mu p (olE n k r h c)).toReal := by
  set D : ℕ → Set Seq := fun j => clQ r h c (n - j) ∩ Bset (n - j) j with hD
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1))) D := by
    intro i hi i' hi' hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
    refine Set.disjoint_left.2 fun X hX hX' => hne ?_
    have e1 := cl_olP_eq (k := k) (by omega) (by omega) hX.1.1 hX.2
    have e2 := cl_olP_eq (k := k) (by omega) (by omega) hX'.1.1 hX'.2
    omega
  have hm : ∀ j ∈ Finset.range (k + 1), MeasurableSet (D j) := fun j _ =>
    (cl_depOn_clQ _ _ _ _).measurableSet.inter (depOn_Bset _ _).measurableSet
  have h1 := measureReal_biUnion_finset hdisj hm (μ := mu p)
  have hsub : (⋃ j ∈ Finset.range (k + 1), D j) ⊆ olE n k r h c := by
    intro X hX
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hX
    obtain ⟨j, hj, hX⟩ := hX
    exact cl_sub_olE (by omega) (by omega) hX
  rw [← measureReal_def]
  refine le_trans (le_of_eq ?_) (measureReal_mono hsub (measure_ne_top _ _))
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [measureReal_def, cl_mu_clQ_B]

lemma cl_mu_clQ_eq (r h c m : ℕ) :
    mu p (clQ r h c m) = mu p {X | clCnt r h c (window X 1 m)} := by
  have e := measure_window_shift (p := p) (clCnt r h c) 1 (m : ℤ) (-(m : ℤ) - 1)
  rw [show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by ring,
    show (m : ℤ) + (-(m : ℤ) - 1) = -1 by ring] at e
  exact e

lemma cl_mu_clQ_le_Vt (r h c m : ℕ) : (mu p (clQ r h c m)).toReal ≤ Vt p m := by
  unfold Vt; rw [← cl_mu_NoOrd]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => hX.1)

lemma cl_clCnt_sub (r h c m : ℕ) :
    {X : Seq | clCnt r h c (window X 1 m)} ⊆
      ⋃ h' ∈ Finset.Icc (h - r) (h + r), ⋃ c' ∈ Finset.Icc (c - r) (c + r), LocalEvent m h' c' := by
  intro X ⟨h0, hH, hC⟩
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
  rw [abs_le] at hH hC
  exact ⟨_, ⟨by omega, by omega⟩, _, ⟨by omega, by omega⟩, h0, rfl, rfl⟩

/-- `P(Ē) ≤ P(I > n−k) W(k)`. -/
lemma cl_olE_le_Vt {n k r h c : ℕ} (hk : k < n) :
    (mu p (olE n k r h c)).toReal ≤ Vt p (n - k) * clW p k := by
  refine (cl_olE_le_sum p hk).trans ?_
  rw [clW, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [Finset.mem_range] at hj
  exact mul_le_mul_of_nonneg_right ((cl_mu_clQ_le_Vt p _ _ _ _).trans (Vt_anti p (by omega)))
    (clv_nonneg p j)

end Basic

/-! ### Lemma `prop-interval-local`, assertions 1 and 2 -/

section Interval

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
  {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t) (hψsv : IsSlowlyVarying ψ₀)
  (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))

include hψ in
lemma cl_target_eq {s : ℕ} (hs : 1 ≤ s) :
    ψ₀ ((s : ℝ) ^ 2) * (s : ℝ) ^ (-2 - 2 * coneMu p) = Vt p (s ^ 2) / (s : ℝ) ^ 2 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Vt_sq hψ hs, show (-2 - 2 * coneMu p : ℝ) = -2 + -2 * coneMu p by ring,
    Real.rpow_add hs0, Real.rpow_neg hs0.le, Real.rpow_two]
  field_simp

include hψ in
lemma cl_Vt_eq {n : ℕ} (hn : 1 ≤ n) :
    ψ₀ n * (n : ℝ) ^ (-1 - coneMu p) = Vt p n / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Vt
  rw [hψ n hn, show (-1 - coneMu p : ℝ) = -1 + -coneMu p by ring, Real.rpow_add hn0,
    Real.rpow_neg_one]
  field_simp

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψpos hψsv hψ in
/-- `P(X(−m,−1)` order free with counts within `r` of `(h,c)`) `≤ K r² P(I > s²)/s²`,
`s = h ∧ c`, provided `2r ≤ s`. From Proposition `prop-no-order-upper`. -/
lemma cl_clQ_upper : ∃ K : ℝ, 0 < K ∧ ∀ m r h c : ℕ, 1 ≤ r → 2 * r ≤ min h c →
    (mu p (clQ r h c m)).toReal ≤
      K * (r : ℝ) ^ 2 * (Vt p ((min h c) ^ 2) / ((min h c : ℕ) : ℝ) ^ 2) := by
  obtain ⟨K, hK, hup⟩ := no_order_upper hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψpos hψsv hψ
  obtain ⟨K₂, hK₂, hsc⟩ := Vt_scale hψpos hψsv hψ 2
  refine ⟨9 * (K * K₂ * 4), by positivity, fun m r h c hr hrs => ?_⟩
  set s := min h c with hs
  have hs1 : 1 ≤ s := by omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  set s₀ := s - r with hs₀
  have hs₀1 : 1 ≤ s₀ := by omega
  have hs₀0 : (0 : ℝ) < s₀ := by exact_mod_cast hs₀1
  have hss₀ : s ≤ 2 * s₀ := by omega
  set T := K * K₂ * 4 * (Vt p (s ^ 2) / (s : ℝ) ^ 2) with hT
  have hterm : ∀ h' ∈ Finset.Icc (h - r) (h + r), ∀ c' ∈ Finset.Icc (c - r) (c + r),
      (mu p (LocalEvent m h' c')).toReal ≤ T := by
    intro h' hh' c' hc'
    simp only [Finset.mem_Icc] at hh' hc'
    have hh'1 : 1 ≤ h' := by omega
    have hc'1 : 1 ≤ c' := by omega
    have hs' : s₀ ≤ min h' c' := by omega
    have hs'1 : 1 ≤ min h' c' := hs₀1.trans hs'
    have h1 := hup m h' c' hh'1 hc'1
    rw [cl_target_eq hψ hs'1] at h1
    have hs'0 : (0 : ℝ) < ((min h' c' : ℕ) : ℝ) := by exact_mod_cast hs'1
    have hs's : (s₀ : ℝ) ≤ ((min h' c' : ℕ) : ℝ) := by exact_mod_cast hs'
    have a1 : Vt p ((min h' c') ^ 2) ≤ Vt p (s₀ ^ 2) := Vt_anti p (Nat.pow_le_pow_left hs' 2)
    have a2 : Vt p (s₀ ^ 2) ≤ K₂ * Vt p (s ^ 2) := hsc _ _ (by nlinarith)
    have a3 : 1 / ((min h' c' : ℕ) : ℝ) ^ 2 ≤ 1 / (s₀ : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hs₀0.le hs's 2)
    have a4 : 1 / (s₀ : ℝ) ^ 2 ≤ 4 / (s : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (s : ℝ) ≤ 2 * s₀ := by exact_mod_cast hss₀
      nlinarith
    have hV0 := Vt_nonneg p ((min h' c') ^ 2)
    have hV1 := Vt_nonneg p (s ^ 2)
    calc (mu p (LocalEvent m h' c')).toReal
        ≤ K * (Vt p ((min h' c') ^ 2) * (1 / ((min h' c' : ℕ) : ℝ) ^ 2)) := by
          rw [mul_one_div]; exact h1
      _ ≤ K * ((K₂ * Vt p (s ^ 2)) * (4 / (s : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (a1.trans a2) (a3.trans a4)
            (by positivity) (by positivity)) hK.le
      _ = T := by rw [hT]; ring
  have hT0 : 0 ≤ T := by
    rw [hT]; have := Vt_nonneg p (s ^ 2); have : (0:ℝ) ≤ K₂ := by linarith
    positivity
  rw [cl_mu_clQ_eq, ← measureReal_def]
  refine (measureReal_mono (cl_clCnt_sub r h c m) (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hc1 : ∀ h' ∈ Finset.Icc (h - r) (h + r),
      (mu p).real (⋃ c' ∈ Finset.Icc (c - r) (c + r), LocalEvent m h' c') ≤ (2 * r + 1) * T := by
    intro h' hh'
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c' hc' => (hterm h' hh' c' hc')).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    gcongr
    have : c + r + 1 - (c - r) ≤ 2 * r + 1 := by omega
    exact_mod_cast this
  refine (Finset.sum_le_sum hc1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hcard : ((h + r + 1 - (h - r) : ℕ) : ℝ) ≤ 2 * r + 1 := by
    have : h + r + 1 - (h - r) ≤ 2 * r + 1 := by omega
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  calc ((h + r + 1 - (h - r) : ℕ) : ℝ) * ((2 * r + 1) * T) ≤ (2 * r + 1) * ((2 * r + 1) * T) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (9 * (r : ℝ) ^ 2) * T := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hT0
    _ = 9 * (K * K₂ * 4) * (r : ℝ) ^ 2 * (Vt p (s ^ 2) / (s : ℝ) ^ 2) := by rw [hT]; ring

include hψ in
lemma cl_rhs_eq {s k r : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ψ₀ ((s : ℝ) ^ 2) * psi2 p k * (s : ℝ) ^ (-2 - 2 * coneMu p) * (r : ℝ) ^ 2 *
      (k : ℝ) ^ coneMu p = (Vt p (s ^ 2) / (s : ℝ) ^ 2) * clW p k * (r : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cl_psi2_eq p hk, ← cl_target_eq hψ hs]
  have : (k : ℝ) ^ (-coneMu p) * (k : ℝ) ^ coneMu p = 1 := by
    rw [← Real.rpow_add hk0, neg_add_cancel, Real.rpow_zero]
  calc _ = ψ₀ ((s : ℝ) ^ 2) * (s : ℝ) ^ (-2 - 2 * coneMu p) * clW p k * (r : ℝ) ^ 2 *
        ((k : ℝ) ^ (-coneMu p) * (k : ℝ) ^ coneMu p) := by ring
    _ = _ := by rw [this, mul_one]

include hψ in
lemma cl_rhs_eq' {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ψ₀ n * psi2 p k * (n : ℝ) ^ (-1 - coneMu p) * (r : ℝ) ^ 2 * (k : ℝ) ^ coneMu p =
      (Vt p n / n) * clW p k * (r : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cl_psi2_eq p hk, ← cl_Vt_eq hψ hn]
  have : (k : ℝ) ^ (-coneMu p) * (k : ℝ) ^ coneMu p = 1 := by
    rw [← Real.rpow_add hk0, neg_add_cancel, Real.rpow_zero]
  calc _ = ψ₀ n * (n : ℝ) ^ (-1 - coneMu p) * clW p k * (r : ℝ) ^ 2 *
        ((k : ℝ) ^ (-coneMu p) * (k : ℝ) ^ coneMu p) := by ring
    _ = _ := by rw [this, mul_one]

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψpos hψsv hψ in
/-- **Lemma `prop-interval-local`, assertion 1** (corrected; see the module docstring).
`P(Ē_{n,k,r}^{h,c}) ≤ K ψ₀((h∧c)²) ψ₂(k) (h∧c)^{−2−2μ} r² k^μ` for `k ∈ [1, n/2]`,
`r ∈ [1, C(h∧c)]`, provided `2r ≤ h∧c` or `(h∧c)² ≤ C n`. -/
theorem interval_local_upper (C : ℝ) (hC : 1 < C) : ∃ K : ℝ, 0 < K ∧ ∀ n k r h c : ℕ,
    1 ≤ k → 2 * k ≤ n → 1 ≤ r → (r : ℝ) ≤ C * (min h c : ℕ) → 1 ≤ h → 1 ≤ c →
    (2 * r ≤ min h c ∨ ((min h c : ℕ) : ℝ) ^ 2 ≤ C * n) →
    (mu p (olE n k r h c)).toReal ≤ K * (ψ₀ (((min h c : ℕ) : ℝ) ^ 2) * psi2 p k *
      ((min h c : ℕ) : ℝ) ^ (-2 - 2 * coneMu p) * (r : ℝ) ^ 2 * (k : ℝ) ^ coneMu p) := by
  obtain ⟨K₁, hK₁, hQ⟩ := cl_clQ_upper hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψpos hψsv hψ
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (2 * C) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨Kv, hKv, hsc⟩ := Vt_scale hψpos hψsv hψ R
  refine ⟨K₁ + 4 * Kv, by positivity, fun n k r h c hk hkn hr _ hh hc hcase => ?_⟩
  set s := min h c with hs
  have hs1 : 1 ≤ s := le_min hh hc
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  rw [cl_rhs_eq hψ hs1 hk]
  have hkn' : k < n := by omega
  have hW := clW_pos p k
  have hV := Vt_nonneg p (s ^ 2)
  set core := Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p k * (r : ℝ) ^ 2 with hcore
  have hcore0 : 0 ≤ core := by positivity
  suffices h : (mu p (olE n k r h c)).toReal ≤ K₁ * core ∨
      (mu p (olE n k r h c)).toReal ≤ 4 * Kv * core by
    rcases h with h | h
    · exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hcore0)
    · exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hcore0)
  by_cases h2r : 2 * r ≤ s
  · left
    refine (cl_olE_le_sum p hkn').trans ?_
    calc ∑ j ∈ Finset.range (k + 1), (mu p (clQ r h c (n - j))).toReal * clv p j
        ≤ ∑ j ∈ Finset.range (k + 1),
            (K₁ * (r : ℝ) ^ 2 * (Vt p (s ^ 2) / (s : ℝ) ^ 2)) * clv p j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hQ _ r h c hr h2r) (clv_nonneg p j)
      _ = K₁ * core := by rw [← Finset.mul_sum, hcore, clW]; ring
  · right
    have hsq : ((s : ℕ) : ℝ) ^ 2 ≤ C * n := hcase.resolve_left h2r
    have hlt : s ^ 2 < 2 ^ R * (n - k + 1) := by
      have h1 : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkn'.le]; have : (2 * k : ℝ) ≤ n := by exact_mod_cast hkn
        linarith
      have h2 : ((s ^ 2 : ℕ) : ℝ) < ((2 ^ R * (n - k + 1) : ℕ) : ℝ) := by
        push_cast
        have hnk : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (2 : ℝ) ^ R * ((n - k : ℕ) : ℝ) ≥ 2 * C * ((n - k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hR.le hnk
        have h2R : (0 : ℝ) < 2 ^ R := by positivity
        nlinarith
      exact_mod_cast h2
    have hVn := hsc (n - k) (s ^ 2) hlt
    have hr2 : (s : ℝ) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by
      have : s ≤ 2 * r := by omega
      have : (s : ℝ) ≤ 2 * r := by exact_mod_cast this
      nlinarith
    refine (cl_olE_le_Vt p hkn').trans ?_
    calc Vt p (n - k) * clW p k ≤ (Kv * Vt p (s ^ 2)) * clW p k :=
          mul_le_mul_of_nonneg_right hVn hW.le
      _ = Kv * (Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p k * (s : ℝ) ^ 2) := by
          field_simp
      _ ≤ Kv * (Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p k * (4 * (r : ℝ) ^ 2)) := by
          gcongr
      _ = 4 * Kv * core := by rw [hcore]; ring

lemma cl_sqrt_le_two {m n : ℕ} (h : n ≤ 4 * m) : √(n : ℝ) ≤ 2 * √(m : ℝ) := by
  have e : (2 : ℝ) * √(m : ℝ) = √(4 * (m : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e]; exact Real.sqrt_le_sqrt (by exact_mod_cast h)

lemma cl_LocalEvent_disj {m a b a' b' : ℕ} (h : (a, b) ≠ (a', b')) :
    Disjoint (LocalEvent m a b) (LocalEvent m a' b') := by
  refine Set.disjoint_left.2 fun X hX hX' => h ?_
  rw [← hX.2.1, ← hX.2.2, ← hX'.2.1, ← hX'.2.2]

/-- Lower bound for `P(Q_m)` by `≥ r²/2` parity-admissible local events in `[h,h+r]×[c,c+r]`. -/
lemma cl_Q_ge (p : unitInterval) {m r h c : ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i ≤ r, ∀ t ≤ r, Even (m + (h + i) + (c + t)) →
      L ≤ (mu p (LocalEvent m (h + i) (c + t))).toReal) :
    (r : ℝ) ^ 2 / 2 * L ≤ (mu p (clQ r h c m)).toReal := by
  set e : ℕ → ℕ := fun i => if Even (m + (h + i) + c) then 0 else 1 with he
  have hpar : ∀ i t, Even (m + (h + i) + (c + (2 * t + e i))) := by
    intro i t
    simp only [he]
    split_ifs with h1
    · rw [Nat.even_iff] at h1 ⊢; omega
    · rw [Nat.even_iff] at h1 ⊢; omega
  have he1 : ∀ i, e i ≤ 1 := fun i => by simp only [he]; split_ifs <;> omega
  set U : ℕ → Set Seq := fun i =>
    ⋃ t ∈ Finset.range ((r + 1) / 2), LocalEvent m (h + i) (c + (2 * t + e i)) with hU
  have hUm : ∀ i ∈ Finset.range (r + 1), MeasurableSet (U i) := fun i _ =>
    Finset.measurableSet_biUnion _ fun t _ => measurableSet_LocalEvent _ _ _
  have hUd : Set.PairwiseDisjoint (↑(Finset.range (r + 1))) U := by
    intro i _ i' _ hne
    simp only [hU]
    refine Set.disjoint_iUnion₂_left.2 fun t _ => Set.disjoint_iUnion₂_right.2 fun t' _ =>
      cl_LocalEvent_disj fun heq => hne ?_
    simp only [Prod.mk.injEq] at heq; omega
  have hsub : (⋃ i ∈ Finset.range (r + 1), U i) ⊆ {X : Seq | clCnt r h c (window X 1 m)} := by
    intro X hX
    simp only [hU, Set.mem_iUnion, Finset.mem_range, exists_prop] at hX
    obtain ⟨i, hi, t, ht, h0, hH, hC⟩ := hX
    have := he1 i
    refine ⟨h0, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> push_cast [hH, hC] <;> omega
  have hUi : ∀ i ∈ Finset.range (r + 1), (((r + 1) / 2 : ℕ) : ℝ) * L ≤ (mu p).real (U i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have hd : Set.PairwiseDisjoint (↑(Finset.range ((r + 1) / 2)))
        (fun t => LocalEvent m (h + i) (c + (2 * t + e i))) := by
      intro t _ t' _ hne
      exact cl_LocalEvent_disj fun heq => hne (by simp only [Prod.mk.injEq] at heq; omega)
    rw [hU, measureReal_biUnion_finset hd (fun t _ => measurableSet_LocalEvent _ _ _)
      (fun _ _ => measure_ne_top _ _)]
    have : ∀ t ∈ Finset.range ((r + 1) / 2), L ≤ (mu p).real (LocalEvent m (h + i) (c + (2 * t + e i))) := by
      intro t ht
      simp only [Finset.mem_range] at ht
      have := he1 i
      exact hL i (by omega) _ (by omega) (hpar i t)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum this)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [cl_mu_clQ_eq, ← measureReal_def]
  refine le_trans ?_ (measureReal_mono hsub (measure_ne_top _ _))
  rw [measureReal_biUnion_finset hUd hUm (fun _ _ => measure_ne_top _ _)]
  refine le_trans ?_ (Finset.sum_le_sum hUi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : r ≤ 2 * ((r + 1) / 2) := by omega
  have h1' : (r : ℝ) ≤ 2 * (((r + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have : (r : ℝ) ^ 2 / 2 ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1) / 2 : ℕ) : ℝ) := by
    push_cast; nlinarith
  calc (r : ℝ) ^ 2 / 2 * L ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1) / 2 : ℕ) : ℝ) * L :=
        mul_le_mul_of_nonneg_right this hL0
    _ = _ := by ring

include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψ in
/-- **Lemma `prop-interval-local`, assertion 2.** For `C > 1` there are `c₀ > 0`, `n_*` with
`P(Ē_{n,k,r}^{h,c}) ≥ c₀ ψ₀(n) ψ₂(k) n^{−1−μ} r² k^μ` for `n ≥ n_*`, `k ∈ [1, n/2]`,
`r ∈ [1, C(h∧c)]`, `(h,c) ∈ [C^{−1}n^{1/2}, C n^{1/2}]²`. -/
theorem interval_local_lower (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (MS : Imported.MeanderSupport)
    (C : ℝ) (hC : 1 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k r h c : ℕ,
      1 ≤ k → 2 * k ≤ n → 1 ≤ r → (r : ℝ) ≤ C * (min h c : ℕ) →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      c₀ * (ψ₀ n * psi2 p k * (n : ℝ) ^ (-1 - coneMu p) * (r : ℝ) ^ 2 * (k : ℝ) ^ coneMu p) ≤
        (mu p (olE n k r h c)).toReal := by
  have hC0 : 0 < C := by linarith
  set C' := 2 * (1 + C) * C with hC'
  have hC'1 : 1 < C' := by rw [hC']; nlinarith
  have hCC' : C ≤ C' := by rw [hC']; nlinarith
  obtain ⟨c₀, hc₀, n₁, hb⟩ :=
    no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 Sup MU MC ML MS C' hC'1
  refine ⟨c₀ / 2, by positivity, max (2 * n₁) 2, fun n hn k r h c hk hkn hr hrC hh1 hh2 hc1 hc2
    => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [cl_rhs_eq' hψ hn1 hk]
  have hkn' : k < n := by omega
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have hmin : ((min h c : ℕ) : ℝ) ≤ h := by exact_mod_cast min_le_left h c
  have hminc : ((min h c : ℕ) : ℝ) ≤ c := by exact_mod_cast min_le_right h c
  set L := c₀ / n * Vt p n with hL
  have hL0 : 0 ≤ L := by have := Vt_nonneg p n; positivity
  have hQ : ∀ j ≤ k, (r : ℝ) ^ 2 / 2 * L ≤ (mu p (clQ r h c (n - j))).toReal := by
    intro j hj
    set m := n - j with hm
    have hm1 : n₁ ≤ m := by omega
    have hm1' : 1 ≤ m := by omega
    have hmn : m ≤ n := by omega
    have h4 : n ≤ 4 * m := by omega
    have hsm : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
    have hsm2 := cl_sqrt_le_two h4
    refine cl_Q_ge p hL0 fun i hi t ht hpar => ?_
    have hb' := hb m hm1 (h + i) (c + t) ?_ ?_ ?_ ?_ hpar
    · refine le_trans ?_ (by simpa [Vt] using hb')
      have hVm : Vt p n ≤ Vt p m := Vt_anti p hmn
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1'
      calc L = c₀ / n * Vt p n := rfl
        _ ≤ c₀ / m * Vt p m := by
          apply mul_le_mul (div_le_div_of_nonneg_left hc₀.le hm0 (by exact_mod_cast hmn)) hVm
            (Vt_nonneg p n) (by positivity)
    · have : √(m : ℝ) / C' ≤ √(n : ℝ) / C := div_le_div₀ hsn hsm hC0 hCC'
      push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
      push_cast
      calc (h : ℝ) + i ≤ h + C * h := by nlinarith
        _ = (1 + C) * h := by ring
        _ ≤ (1 + C) * (C * √(n : ℝ)) := by gcongr
        _ ≤ (1 + C) * (C * (2 * √(m : ℝ))) := by gcongr
        _ = C' * √(m : ℝ) := by rw [hC']; ring
    · have : √(m : ℝ) / C' ≤ √(n : ℝ) / C := div_le_div₀ hsn hsm hC0 hCC'
      push_cast; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · have ht' : (t : ℝ) ≤ r := by exact_mod_cast ht
      push_cast
      calc (c : ℝ) + t ≤ c + C * c := by nlinarith
        _ = (1 + C) * c := by ring
        _ ≤ (1 + C) * (C * √(n : ℝ)) := by gcongr
        _ ≤ (1 + C) * (C * (2 * √(m : ℝ))) := by gcongr
        _ = C' * √(m : ℝ) := by rw [hC']; ring
  refine le_trans ?_ (cl_sum_le_olE p hkn')
  calc c₀ / 2 * (Vt p n / n * clW p k * (r : ℝ) ^ 2)
      = ∑ j ∈ Finset.range (k + 1), ((r : ℝ) ^ 2 / 2 * L) * clv p j := by
        rw [← Finset.mul_sum, hL]; simp only [clW]; field_simp
    _ ≤ _ := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hQ j (by simp only [Finset.mem_range] at hj; omega))
          (clv_nonneg p j)

end Interval

/-! ### The events `E_{n,k,r}^{h,c}` and `Ẽ_{n,k,r}^{h,c}`, deterministic facts -/

/-- The condition `(eqn-corner-local-event)` at time `j ∈ ℕ = {1, 2, …}`. -/
def cEv (n k r h c : ℕ) (X : Seq) (j : ℕ) : Prop :=
  1 ≤ j ∧ n - k ≤ j ∧ j ≤ n ∧ h - r ≤ NH X j ∧ NH X j ≤ h ∧ c - r ≤ NC X j ∧ NC X j ≤ c ∧
    cO (window X (-(j : ℤ)) (-1)) .H + cF (window X (-(j : ℤ)) (-1)) ≤ r ∧
    cO (window X (-(j : ℤ)) (-1)) .C + cF (window X (-(j : ℤ)) (-1)) ≤ r

/-- The event `E_{n,k,r}^{h,c}`. -/
def cornerE (n k r h c : ℕ) : Set Seq := {X | ∃ j, cEv n k r h c X j}

/-- `J_{n,k,r}^{h,c}`: the smallest `j` for which `(eqn-corner-local-event)` holds, `n+1` if none. -/
def cornerJ (n k r h c : ℕ) (X : Seq) : ℕ :=
  if hx : ∃ j, cEv n k r h c X j then Nat.find hx else n + 1

/-- The event `Ẽ_{n,k,r}^{h,c}` (`eqn-corner-local-event-J^H`); `J_h^H` is required to exist. -/
def tildeE (n k r h c : ℕ) : Set Seq :=
  {X | 1 ≤ JH X h ∧ n - k ≤ JH X h ∧ JH X h ≤ n ∧ (c : ℤ) - r ≤ LH X h ∧ LH X h ≤ c ∧
    NC X (JH X h) ≤ c}

lemma cl_depOn_mono {T T' : Finset ℤ} {A : Set Seq} (hA : DepOn T A) (hT : T ⊆ T') : DepOn T' A :=
  fun X X' h => hA X X' fun i hi => h i (hT hi)

lemma cl_win_congr {X X' : Seq} {L i : ℕ} (h : ∀ m ∈ Finset.Icc (-(L : ℤ)) (-1), X m = X' m)
    (hi : i ≤ L) : window X (-(i : ℤ)) (-1) = window X' (-(i : ℤ)) (-1) :=
  window_congr_Icc fun m hm => h m (by simp only [Finset.mem_Icc] at hm ⊢; omega)

lemma cl_cEv_congr {n k r h c L : ℕ} {X X' : Seq}
    (hXX : ∀ m ∈ Finset.Icc (-(L : ℤ)) (-1), X m = X' m)
    {i : ℕ} (hi : i ≤ L) : cEv n k r h c X i ↔ cEv n k r h c X' i := by
  unfold cEv NH NC; rw [cl_win_congr hXX hi]

lemma cl_cornerJ_eq_iff {n k r h c j : ℕ} {X : Seq} (hj : j ≤ n) :
    cornerJ n k r h c X = j ↔ cEv n k r h c X j ∧ ∀ i < j, ¬ cEv n k r h c X i := by
  unfold cornerJ
  split_ifs with hx
  · rw [Nat.find_eq_iff]
  · push Not at hx
    constructor
    · intro h; omega
    · rintro ⟨h1, -⟩; exact absurd h1 (hx j)

lemma cl_depOn_cornerJ (n k r h c : ℕ) {j : ℕ} (hj : j ≤ n) :
    DepOn (Finset.Icc (-(j : ℤ)) (-1)) {X | cornerJ n k r h c X = j} := by
  intro X X' hXX
  simp only [Set.mem_ofPred_eq, cl_cornerJ_eq_iff hj]
  rw [cl_cEv_congr hXX le_rfl]
  refine and_congr_right' (forall₂_congr fun i hi => ?_)
  rw [cl_cEv_congr hXX hi.le]

lemma cl_cornerE_eq (n k r h c : ℕ) :
    cornerE n k r h c = ⋃ j ∈ Finset.range (n + 1), {X | cornerJ n k r h c X = j} := by
  ext X
  simp only [cornerE, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, hj⟩
    have hx : ∃ j, cEv n k r h c X j := ⟨j, hj⟩
    have hs := Nat.find_spec hx
    refine ⟨Nat.find hx, by have := hs.2.2.1; omega, ?_⟩
    simp only [cornerJ, hx, ↓reduceDIte]
  · rintro ⟨j, hj, hJ⟩
    exact ⟨j, ((cl_cornerJ_eq_iff (by omega)).1 hJ).1⟩

/-- Backward concatenation at a time `j ≥ 1`. -/
lemma cl_win_concat (X : Seq) {j : ℕ} (hj : 1 ≤ j) (i : ℕ) :
    window X (-((j + i : ℕ) : ℤ)) (-1) =
      concatR (window (shiftBy (-(j : ℤ)) X) (-(i : ℤ)) (-1)) (window X (-(j : ℤ)) (-1)) := by
  rw [window_split_back X (a := -((j + i : ℕ) : ℤ)) (c := -(j : ℤ)) (by push_cast; omega)
    (by omega), reduce_append_concatR, window_shiftBy]
  unfold window
  congr 2
  · push_cast; ring_nf

lemma cl_NC_eq_NH_swap (X : Seq) (j : ℕ) : NC X j = NH (swapSeq X) j := by
  unfold NC NH; rw [cB_swap_H]

lemma cl_NC_mono (X : Seq) : Monotone (NC X) := fun i j h => by
  rw [cl_NC_eq_NH_swap, cl_NC_eq_NH_swap]; exact NH_mono _ h

/-- `concatR` with an order-free right factor just appends burgers. -/
lemma cl_concatR_noOrd_right (y x : Reduced) (hx : x.orders = []) :
    concatR y x = ⟨y.orders, y.burgers ++ x.burgers⟩ := by
  simp [concatR, hx]

/-- The deterministic step of Lemma `prop-corner-to-interval`. -/
lemma cl_c2i_det {n k r h c j a b N B B2 : ℕ} {X : Seq} (hE : cEv n k r h c X j)
    (hka : k ≤ a) (hbB : b ≤ B * r ^ 2) (hN : B * r ^ 2 + k ≤ N) (hB2 : B2 + 1 ≤ B)
    (G1 : r ≤ NH (shiftBy (-(j : ℤ)) X) a ∧ r ≤ NC (shiftBy (-(j : ℤ)) X) a)
    (G2 : ∃ i, a ≤ i ∧ i ≤ b ∧ clRen (shiftBy (-(j : ℤ)) X) i)
    (G3 : ∀ i, 1 ≤ i → i ≤ N → (window (shiftBy (-(j : ℤ)) X) (-(i : ℤ)) (-1)).length ≤ B2 * r) :
    X ∈ olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c := by
  set Y := shiftBy (-(j : ℤ)) X with hY
  obtain ⟨hj1, hjk, hjn, hh1, hh2, hc1, hc2, hoH, hoC⟩ := hE
  obtain ⟨i, hai, hib, hRi⟩ := G2
  have hwi := cl_win_concat X hj1 i
  rw [← hY] at hwi
  have hmH : NH Y a ≤ NH Y i := NH_mono Y hai
  have hmC : NC Y a ≤ NC Y i := cl_NC_mono Y hai
  have hRji : clRen X (j + i) := by
    unfold clRen; rw [hwi]
    refine concatR_noOrd hRi fun b' => ?_
    have e1 : NH Y i = cB (window Y (-(i : ℤ)) (-1)) .H := rfl
    have e2 : NC Y i = cB (window Y (-(i : ℤ)) (-1)) .C := rfl
    cases b' <;> omega
  set M := olP X (n + B * r ^ 2) (B * r ^ 2) with hM
  have hnk : n + B * r ^ 2 - B * r ^ 2 = n := Nat.add_sub_cancel n _
  have hle : j + i ≤ M := Nat.le_findGreatest (by omega) ⟨by omega, hRji⟩
  have hMn : M ≤ n + B * r ^ 2 := Nat.findGreatest_le _
  have hjM : j ≤ M := by omega
  have hwM := cl_win_concat X hj1 (M - j)
  rw [← hY] at hwM
  rw [show j + (M - j) = M by omega] at hwM
  have hlen : (window Y (-((M - j : ℕ) : ℤ)) (-1)).length ≤ B2 * r := by
    rcases Nat.eq_zero_or_pos (M - j) with h0 | hpos
    · rw [h0, PS.window_empty Y (by norm_num)]; simp [Reduced.length, Reduced.empty]
    · exact G3 _ hpos (by omega)
  have hBr : B2 * r + r ≤ B * r := by
    have := Nat.mul_le_mul_right r hB2; rw [add_mul, one_mul] at this; exact this
  have hjH : NH X j ≤ NH X M := NH_mono X hjM
  have hjC : NC X j ≤ NC X M := cl_NC_mono X hjM
  have hMH : NH X M ≤ B2 * r + h := by
    have h1 : NH X M = cB (window X (-(M : ℤ)) (-1)) .H := rfl
    rw [h1, hwM]
    refine (cB_concatR_le _ _ _).trans ?_
    have := cB_le_length (window Y (-((M - j : ℕ) : ℤ)) (-1)) .H
    have h2 : cB (window X (-(j : ℤ)) (-1)) .H = NH X j := rfl
    omega
  have hMC : NC X M ≤ B2 * r + c := by
    have h1 : NC X M = cB (window X (-(M : ℤ)) (-1)) .C := rfl
    rw [h1, hwM]
    refine (cB_concatR_le _ _ _).trans ?_
    have := cB_le_length (window Y (-((M - j : ℕ) : ℤ)) (-1)) .C
    have h2 : cB (window X (-(j : ℤ)) (-1)) .C = NC X j := rfl
    omega
  show 0 < M ∧ |(NH X M : ℤ) - h| ≤ ((B * r : ℕ) : ℤ) ∧ |(NC X M : ℤ) - c| ≤ ((B * r : ℕ) : ℤ)
  refine ⟨by omega, ?_, ?_⟩
  · rw [abs_le]
    generalize B2 * r = u at hBr hMH
    generalize B * r = w at hBr
    constructor <;> omega
  · rw [abs_le]
    generalize B2 * r = u at hBr hMC
    generalize B * r = w at hBr
    constructor <;> omega

section C2I

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hSC hLC hHJ hNA hp0 hp1 in
/-- `P(N_H(X(−a,−1)) < r or N_C(X(−a,−1)) < r) ≤ 2K r (a+1)^{−1/2}`, from `eqn-J^H-sup-big`. -/
lemma cl_G1_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ r a : ℕ, 1 ≤ r →
    (mu p).real {X | NH X a < r ∨ NC X a < r} ≤ 2 * (K * r / √((a : ℝ) + 1)) := by
  obtain ⟨CJ, hJ⟩ := JH_sup_big hSC hLC hHJ hNA hp0 hp1
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  have h1 := mu_HJ_one hLC Cc
  refine ⟨max CJ 0, le_max_right _ _, fun r a hr => ?_⟩
  have hHJr : mu p (HJ r)ᶜ = 0 := by
    have hm : MeasurableSet (HJ r) := measurable_JH r measurableSet_Ici
    rw [prob_compl_eq_zero_iff hm, mu_HJ_pow p hr, h1, one_pow]
  have hsub : {X : Seq | NH X a < r} ⊆ {X | ((a : ℝ) + 1) ≤ (JH X r : ℝ)} ∪ (HJ r)ᶜ := by
    intro X hX
    by_cases hX' : X ∈ HJ r
    · left
      have hex : ∃ j, 1 ≤ j ∧ NH X j = r := by
        by_contra hne
        have : JH X r = 0 := by simp only [JH, dite_eq_right_iff]; exact fun h => absurd h hne
        exact absurd hX' (by simp [HJ, this])
      obtain ⟨-, h2, -⟩ := JH_spec hex
      have : a + 1 ≤ JH X r := by
        by_contra hc
        have := NH_mono X (show JH X r ≤ a by omega)
        simp only [Set.mem_ofPred_eq] at hX
        omega
      show ((a : ℝ) + 1) ≤ (JH X r : ℝ)
      exact_mod_cast this
    · exact Or.inr hX'
  have hH : (mu p).real {X : Seq | NH X a < r} ≤ max CJ 0 * r / √((a : ℝ) + 1) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def (s := (HJ r)ᶜ), hHJr, ENNReal.toReal_zero, add_zero]
    refine (hJ r hr _ (by positivity)).trans ?_
    gcongr
    exact le_max_left _ _
  have hC : (mu p).real {X : Seq | NC X a < r} = (mu p).real {X : Seq | NH X a < r} := by
    have e : {X : Seq | NC X a < r} = swapSeq ⁻¹' {X : Seq | NH X a < r} := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_preimage, cl_NC_eq_NH_swap]
    rw [e, measureReal_def, measureReal_def,
      (Sheffield.measurePreserving_swapSeq p).measure_preimage_emb
        Sheffield.Proved.Var.measurableEmbedding_swap]
  have e2 : {X : Seq | NH X a < r ∨ NC X a < r} = {X | NH X a < r} ∪ {X | NC X a < r} := by
    ext X; simp
  rw [e2]
  refine (measureReal_union_le _ _).trans ?_
  rw [hC]; linarith

lemma cl_depOn_G1 (r a : ℕ) :
    DepOn (Finset.Icc (-(a : ℤ)) (-1)) {X : Seq | r ≤ NH X a ∧ r ≤ NC X a} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq, NH, NC]
  rw [cl_win_congr h le_rfl]

lemma cl_depOn_noRen (a b : ℕ) : DepOn (Finset.Icc (-(b : ℤ)) (-1)) (clNoRen a b) := by
  intro X X' h
  simp only [clNoRen, clRen, Set.mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hib => ?_
  rw [cl_win_congr h hib]

lemma cl_depOn_G3 (N : ℕ) (R : ℕ) :
    DepOn (Finset.Icc (-(N : ℤ)) (-1))
      {X : Seq | ∀ i, 1 ≤ i → i ≤ N → (window X (-(i : ℤ)) (-1)).length ≤ R} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hiN => ?_
  rw [cl_win_congr h hiN]

set_option maxHeartbeats 1000000 in
include hSC hLC hHJ hNA hp0 hp1 in
/-- **Lemma `prop-corner-to-interval`.** For `C > 1`, `q ∈ (0,1)` there is `B ≥ C` such that
for all `n, k, r, h, c` with `r ≥ 1`, `k ≤ C r²`, every `j ≤ n` and every event `S` determined by
`X_{−j} … X_{−1}` and contained in `{J_{n,k,r}^{h,c} = j}` (e.g. `S = {X_{−J} … X_{−1} = x}` for a
realization `x` with `|x| = j`, see `corner_to_interval_real`):
`P(S ∩ Ē_{n+Br², Br², Br}^{h,c}) ≥ (1 − q) P(S)`. -/
theorem corner_to_interval (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian)
    (C : ℝ) (hC : 1 < C) (q : ℝ) (hq0 : 0 < q) :
    ∃ B : ℕ, C ≤ B ∧ ∀ n k r h c : ℕ, 1 ≤ r → (k : ℝ) ≤ C * (r : ℝ) ^ 2 →
      ∀ j : ℕ, j ≤ n → ∀ S : Set Seq, DepOn (Finset.Icc (-(j : ℤ)) (-1)) S →
        S ⊆ {X | cornerJ n k r h c X = j} →
        (1 - q) * (mu p S).toReal ≤
          (mu p (S ∩ olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c)).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨K1, hK1, hG1⟩ := cl_G1_bound hSC hLC hHJ hNA hp0 hp1
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨ψ₁, hψ₁pos, hψ₁sv, hψ₁⟩ :=
    P_reg_var_repr (P' := Cc.P) Shi Shi2 Sup MU MC ML RT Cc.B Cc.hB Cc.hind p hp0 hp1
  have hμ1 : coneMu p < 1 := coneMu_lt_one hp0
  obtain ⟨M, hM1, hMv⟩ := clv_ratio p hψ₁pos hψ₁sv hψ₁ hμ1 (ε := q / 4) (by positivity)
  have hvpos : ∀ a : ℕ, 1 ≤ a → 0 < clv p a := fun a ha => by
    unfold clv; rw [hψ₁ a ha]; exact mul_pos (hψ₁pos _) (Real.rpow_pos_of_pos (by exact_mod_cast ha) _)
  -- `B₀`
  obtain ⟨B0, hB0⟩ := exists_nat_ge (max C ((8 * K1 / q) ^ 2))
  have hB0C : C ≤ B0 := (le_max_left _ _).trans hB0
  have hB0K : (8 * K1 / q) ^ 2 ≤ B0 := (le_max_right _ _).trans hB0
  have hB01 : 1 ≤ B0 := by
    have : (1 : ℝ) ≤ B0 := by linarith
    exact_mod_cast this
  -- word length constants
  obtain ⟨C1, C2, hC1, hC2, hwl⟩ := wordlength_back p
  set a' := (|Real.log (q / (4 * C1))| + 1) / C2 with ha'
  have ha'0 : 0 < a' := by positivity
  have hwl' : C1 * Real.exp (-C2 * a') ≤ q / 4 := by
    have e : -C2 * a' = -(|Real.log (q / (4 * C1))| + 1) := by rw [ha']; field_simp
    rw [e]
    have h1 : -(|Real.log (q / (4 * C1))| + 1) ≤ Real.log (q / (4 * C1)) := by
      have := neg_abs_le (Real.log (q / (4 * C1))); linarith
    have h2 : Real.exp (-(|Real.log (q / (4 * C1))| + 1)) ≤ q / (4 * C1) := by
      calc _ ≤ Real.exp (Real.log (q / (4 * C1))) := Real.exp_le_exp.2 h1
        _ = q / (4 * C1) := Real.exp_log (by positivity)
    calc C1 * Real.exp (-(|Real.log (q / (4 * C1))| + 1)) ≤ C1 * (q / (4 * C1)) := by gcongr
      _ = q / 4 := by field_simp
  set B1 := B0 * (1 + M) with hB1
  obtain ⟨B2', hB2'⟩ := exists_nat_ge (4 * a' ^ 2 * (2 * (B1 : ℝ) + 2))
  set B2 := B2' + 1 with hB2
  set B := max B1 (B2 + 1) with hB
  have hB1B : B1 ≤ B := le_max_left _ _
  have hB2B : B2 + 1 ≤ B := le_max_right _ _
  have hBsum : B ≤ B1 + B2 + 1 := max_le (by omega) (by omega)
  have hB0B1 : B0 ≤ B1 := by rw [hB1]; nlinarith
  refine ⟨B, hB0C.trans (by exact_mod_cast hB0B1.trans hB1B), fun n k r h c hr hkC j hjn S hS hSJ => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set a := B0 * r ^ 2 with ha
  set b := B1 * r ^ 2 with hb
  set N := (B + B0) * r ^ 2 with hN
  set L := max b N with hL
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hab : a ≤ b := Nat.mul_le_mul_right _ hB0B1
  have hba : b - a = M * a := by
    rw [hb, ha, hB1]
    have : B0 * (1 + M) * r ^ 2 = B0 * r ^ 2 + M * (B0 * r ^ 2) := by ring
    omega
  have hka : k ≤ a := by
    have : (k : ℝ) ≤ (a : ℝ) := by
      rw [ha]; push_cast
      exact hkC.trans (mul_le_mul_of_nonneg_right hB0C (by positivity))
    exact_mod_cast this
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  -- the three good events for the shifted word
  set G1 := {X : Seq | r ≤ NH X a ∧ r ≤ NC X a} with hG1def
  set G2 := (clNoRen a b)ᶜ with hG2def
  set G3 := {X : Seq | ∀ i, 1 ≤ i → i ≤ N → (window X (-(i : ℤ)) (-1)).length ≤ B2 * r}
    with hG3def
  set G := G1 ∩ G2 ∩ G3 with hGdef
  have hGdep : DepOn (Finset.Icc (-(L : ℤ)) (-1)) G := by
    have hsub : ∀ t : ℕ, t ≤ L → Finset.Icc (-(t : ℤ)) (-1) ⊆ Finset.Icc (-(L : ℤ)) (-1) :=
      fun t ht => Finset.Icc_subset_Icc (by omega) le_rfl
    refine depOn_inter' (depOn_inter' (cl_depOn_mono (cl_depOn_G1 r a) (hsub a (by omega)))
      ?_) (cl_depOn_mono (cl_depOn_G3 N _) (hsub N (le_max_right _ _)))
    have h2 := cl_depOn_mono (cl_depOn_noRen a b) (hsub b (le_max_left _ _))
    exact fun X X' hXX => not_congr (h2 X X' hXX)
  -- `P(Gᶜ) ≤ 3q/4`
  have hP1 : (mu p).real G1ᶜ ≤ q / 4 := by
    have e : G1ᶜ = {X : Seq | NH X a < r ∨ NC X a < r} := by
      ext X; simp only [hG1def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
    rw [e]
    refine (hG1 r a hr).trans ?_
    have hsa : (B0 : ℝ).sqrt * r ≤ √((a : ℝ) + 1) := by
      rw [← Real.sqrt_sq hr0.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by rw [ha]; push_cast; linarith)
    have hsB : 8 * K1 / q ≤ √(B0 : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ 8 * K1 / q by positivity)]
      exact Real.sqrt_le_sqrt hB0K
    have hsB0 : 0 < √(B0 : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hB01)
    calc 2 * (K1 * r / √((a : ℝ) + 1)) ≤ 2 * (K1 * r / (√(B0 : ℝ) * r)) := by
          gcongr
      _ = 2 * K1 / √(B0 : ℝ) := by field_simp
      _ ≤ q / 4 := by
          rw [div_le_iff₀ hsB0]
          have : q / 4 * (8 * K1 / q) = 2 * K1 := by field_simp; ring
          nlinarith
  have hP2 : (mu p).real G2ᶜ ≤ q / 4 := by
    rw [hG2def, compl_compl, measureReal_def]
    have h1 := cl_noRen_bound p ha1 hab
    rw [hba] at h1
    have h2 := hMv a ha1
    have hva := hvpos a ha1
    have : (mu p (clNoRen a b)).toReal * clv p a ≤ q / 4 * clv p a := h1.trans h2
    exact le_of_mul_le_mul_right this hva
  have hP3 : (mu p).real G3ᶜ ≤ q / 4 := by
    have hlen : 2 * a' * √(N : ℝ) ≤ B2 * r := by
      have hB2r : (4 * a' ^ 2 * (2 * (B1 : ℝ) + 2)) ≤ B2 := by
        rw [hB2]; push_cast; linarith
      have hB2one : (1 : ℝ) ≤ B2 := by rw [hB2]; push_cast; linarith [(Nat.cast_nonneg B2' : (0:ℝ) ≤ B2')]
      have hNle : (N : ℝ) ≤ (2 * B1 + B2 + 1) * (r : ℝ) ^ 2 := by
        rw [hN]; push_cast
        have : (B : ℝ) + B0 ≤ 2 * B1 + B2 + 1 := by
          have h1 : (B : ℝ) ≤ B1 + B2 + 1 := by exact_mod_cast hBsum
          have h2 : (B0 : ℝ) ≤ B1 := by exact_mod_cast hB0B1
          linarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have hsq : (2 * a' * √(N : ℝ)) ^ 2 ≤ ((B2 : ℝ) * r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hA : 0 ≤ 4 * a' ^ 2 := by positivity
        calc (2 * a') ^ 2 * (N : ℝ) ≤ 4 * a' ^ 2 * ((2 * B1 + B2 + 1) * (r : ℝ) ^ 2) := by
              rw [show (2 * a') ^ 2 = 4 * a' ^ 2 by ring]
              exact mul_le_mul_of_nonneg_left hNle hA
          _ ≤ ((B2 : ℝ) * r) ^ 2 := by
              have : 4 * a' ^ 2 * (2 * B1 + B2 + 1) ≤ (B2 : ℝ) ^ 2 := by
                have e1 : 4 * a' ^ 2 * (2 * B1 + B2 + 1) ≤ 4 * a' ^ 2 * (2 * B1 + 2) * B2 := by
                  have : (2 * (B1 : ℝ) + B2 + 1) ≤ (2 * B1 + 2) * B2 := by
                    have : (0 : ℝ) ≤ B1 := Nat.cast_nonneg _
                    nlinarith
                  calc 4 * a' ^ 2 * (2 * B1 + B2 + 1) ≤ 4 * a' ^ 2 * ((2 * B1 + 2) * B2) :=
                        mul_le_mul_of_nonneg_left this hA
                    _ = _ := by ring
                have e2 : 4 * a' ^ 2 * (2 * B1 + 2) * (B2 : ℝ) ≤ (B2 : ℝ) * B2 :=
                  mul_le_mul_of_nonneg_right hB2r (by linarith)
                nlinarith
              calc 4 * a' ^ 2 * ((2 * B1 + B2 + 1) * (r : ℝ) ^ 2)
                  = (4 * a' ^ 2 * (2 * B1 + B2 + 1)) * (r : ℝ) ^ 2 := by ring
                _ ≤ (B2 : ℝ) ^ 2 * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
                _ = _ := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    have hsub : G3ᶜ ⊆ {X : Seq | ∃ i ∈ Finset.Icc 1 N, 2 * a' * Real.sqrt N <
        ((window X (-(i : ℤ)) (-1)).length : ℝ)} := by
      intro X hX
      simp only [hG3def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hX
      obtain ⟨i, hi1, hiN, hlt⟩ := hX
      refine ⟨i, Finset.mem_Icc.2 ⟨hi1, hiN⟩, lt_of_le_of_lt hlen ?_⟩
      exact_mod_cast hlt
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hwl a' ha'0 N hN1)).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact hwl'
  have hPG : 1 - q ≤ (mu p).real G := by
    have hm : MeasurableSet G := hGdep.measurableSet
    have e := measureReal_add_measureReal_compl (μ := mu p) hm
    rw [probReal_univ] at e
    have hc : Gᶜ ⊆ G1ᶜ ∪ G2ᶜ ∪ G3ᶜ := by
      intro X hX
      simp only [hGdef, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hX
      simp only [Set.mem_union, Set.mem_compl_iff]
      tauto
    have h3 : (mu p).real Gᶜ ≤ q / 4 + q / 4 + q / 4 :=
      (measureReal_mono hc (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
          (add_le_add hP1 hP2)) hP3))
    linarith
  -- independence and the deterministic step
  have hind : mu p (S ∩ shiftBy (-(j : ℤ)) ⁻¹' G) = mu p S * mu p G := by
    rw [indep_inter p (disjoint_blocks j L) hS (depOn_shift_pre j L hGdep),
      mu_shift_pre p j hGdep]
  have hdet : S ∩ shiftBy (-(j : ℤ)) ⁻¹' G ⊆ S ∩ olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c := by
    rintro X ⟨hXS, hXG⟩
    refine ⟨hXS, ?_⟩
    have hJ := hSJ hXS
    simp only [Set.mem_ofPred_eq] at hJ
    have hE := ((cl_cornerJ_eq_iff hjn).1 hJ).1
    obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hXG
    refine cl_c2i_det hE hka (Nat.mul_le_mul_right _ hB1B)
      (by rw [hN, add_mul]; exact Nat.add_le_add_left (hka.trans (le_of_eq ha)) _) hB2B hg1
      ?_ hg3
    simp only [hG2def, clNoRen, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hg2
    obtain ⟨i, h1, h2, h3⟩ := hg2
    exact ⟨i, h1, h2, h3⟩
  have hmono := ENNReal.toReal_mono (measure_ne_top (mu p) _) (measure_mono hdet)
  rw [hind, ENNReal.toReal_mul] at hmono
  refine le_trans ?_ hmono
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by rw [← measureReal_def]; exact hPG) ENNReal.toReal_nonneg

/-- The realization `X_{−j} … X_{−1}`. -/
def bwin (X : Seq) (j : ℕ) : List Sym := List.ofFn fun i : Fin j => X (-(j : ℤ) + i)

/-- The event `{X_{−J} … X_{−1} = x}`, `J = J_{n,k,r}^{h,c}`. -/
def AReal (n k r h c : ℕ) (x : List Sym) : Set Seq :=
  {X | cornerJ n k r h c X = x.length ∧ bwin X x.length = x}

lemma cl_depOn_AReal (n k r h c : ℕ) {x : List Sym} (hx : x.length ≤ n) :
    DepOn (Finset.Icc (-(x.length : ℤ)) (-1)) (AReal n k r h c x) := by
  intro X X' hXX
  have e : bwin X x.length = bwin X' x.length := by
    unfold bwin; congr 1; funext i
    exact hXX _ (by simp only [Finset.mem_Icc]; omega)
  have e2 := cl_depOn_cornerJ n k r h c hx X X' hXX
  simp only [AReal, Set.mem_ofPred_eq] at e2 ⊢
  rw [e, e2]

include hSC hLC hHJ hNA hp0 hp1 in
/-- **Lemma `prop-corner-to-interval`, conditional form.** For every realization `x` of
`X_{−J} … X_{−1}` (`J = J_{n,k,r}^{h,c} ≤ n`, i.e. `E_{n,k,r}^{h,c}` occurs) with positive
probability: `P(Ē_{n+Br², Br², Br}^{h,c} | X_{−J} … X_{−1} = x) ≥ 1 − q`. -/
theorem corner_to_interval_real (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian)
    (C : ℝ) (hC : 1 < C) (q : ℝ) (hq0 : 0 < q) :
    ∃ B : ℕ, C ≤ B ∧ ∀ n k r h c : ℕ, 1 ≤ r → (k : ℝ) ≤ C * (r : ℝ) ^ 2 →
      ∀ x : List Sym, x.length ≤ n → mu p (AReal n k r h c x) ≠ 0 →
        1 - q ≤ ((mu p)[olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c |
          AReal n k r h c x]).toReal := by
  obtain ⟨B, hB, hmain⟩ := corner_to_interval hSC hLC hHJ hNA hp0 hp1 Shi Shi2 Sup MU MC ML RT
    C hC q hq0
  refine ⟨B, hB, fun n k r h c hr hk x hx hpos => ?_⟩
  have hdep := cl_depOn_AReal n k r h c hx
  have h1 := hmain n k r h c hr hk x.length hx _ hdep (fun X hX => hX.1)
  rw [cond_apply hdep.measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hp : 0 < (mu p (AReal n k r h c x)).toReal :=
    ENNReal.toReal_pos hpos (measure_ne_top _ _)
  rw [inv_mul_eq_div, le_div_iff₀ hp]
  exact h1

end C2I

lemma cl_olP_congr {X X' : Seq} {n k : ℕ} (h : ∀ m ∈ Finset.Icc (-(n : ℤ)) (-1), X m = X' m) :
    olP X n k = olP X' n k := by
  have hP : ∀ j ≤ n, (n - k ≤ j ∧ clRen X j) ↔ (n - k ≤ j ∧ clRen X' j) := fun j hj => by
    unfold clRen; rw [cl_win_congr h hj]
  have e : olP X n k = olP X n k := rfl
  unfold olP at e ⊢
  rw [Nat.findGreatest_eq_iff] at e
  symm
  rw [Nat.findGreatest_eq_iff]
  refine ⟨e.1, fun h0 => (hP _ e.1).1 (e.2.1 h0), fun m hm1 hm2 hm => e.2.2 hm1 hm2 ((hP m hm2).2 hm)⟩

lemma cl_depOn_olE (n k r h c : ℕ) : DepOn (Finset.Icc (-(n : ℤ)) (-1)) (olE n k r h c) := by
  intro X X' hXX
  have e := cl_olP_congr (k := k) hXX
  have hle : olP X n k ≤ n := Nat.findGreatest_le n
  simp only [olE, Set.mem_ofPred_eq, NH, NC]
  rw [e, cl_win_congr hXX (e ▸ hle)]

lemma cl_concat_counts {X : Seq} {j : ℕ} (hj1 : 1 ≤ j) (hR : clRen X j) (i : ℕ) :
    (∀ b', cB (window X (-((j + i : ℕ) : ℤ)) (-1)) b' =
      cB (window (shiftBy (-(j : ℤ)) X) (-(i : ℤ)) (-1)) b' + cB (window X (-(j : ℤ)) (-1)) b') ∧
    (∀ b', cO (window X (-((j + i : ℕ) : ℤ)) (-1)) b' =
      cO (window (shiftBy (-(j : ℤ)) X) (-(i : ℤ)) (-1)) b') := by
  rw [cl_win_concat X hj1 i, cl_concatR_noOrd_right _ _ hR]
  exact ⟨fun b' => by simp [cB, List.count_append], fun b' => by simp [cO]⟩

/-- The deterministic step for `Ẽ`: an order-free `X(−j,−1)` with `a < h` hamburgers followed by a
block with `(J_{h−a}^H, L_{h−a}^H) = (κ, l)`. -/
lemma cl_tilde_det {n k r h c j a b κ : ℕ} {l : ℤ} {X : Seq}
    (hj1 : 1 ≤ j) (hR : clRen X j) (ha : NH X j = a) (hb : NC X j = b) (hah : a < h)
    (hjk : n - k ≤ j) (hjn : j + κ ≤ n)
    (hY : shiftBy (-(j : ℤ)) X ∈ EJL (h - a) κ l)
    (hNC : cB (window (shiftBy (-(j : ℤ)) X) (-(κ : ℤ)) (-1)) .C + b ≤ c)
    (hl1 : (c : ℤ) - r ≤ b + l) (hl2 : (b : ℤ) + l ≤ c) : X ∈ tildeE n k r h c := by
  set Y := shiftBy (-(j : ℤ)) X with hYdef
  obtain ⟨hJ1, hJ, hL⟩ := hY
  have hκ1 : 1 ≤ κ := hJ ▸ hJ1
  obtain ⟨-, hNY, hNY'⟩ := ((JH_eq_iff Y (h - a) κ).1 hJ).resolve_left (fun h0 => by omega)
  have hsum : ∀ i, NH X (j + i) = NH Y i + a := fun i => by
    have := (cl_concat_counts hj1 hR i).1 .H
    simp only [NH, ← hYdef] at this ⊢
    rw [this, ← ha]; rfl
  have hJX : JH X h = j + κ := by
    refine (JH_eq_iff X h (j + κ)).2 (Or.inr ⟨by omega, ?_, fun i hi1 hi2 => ?_⟩)
    · rw [hsum, hNY]; omega
    · rcases le_or_gt i j with hij | hij
      · have := NH_mono X hij; omega
      · obtain ⟨i', rfl⟩ : ∃ i', i = j + i' := ⟨i - j, by omega⟩
        rw [hsum]
        have := hNY' i' (by omega) (by omega)
        omega
  have hcC := (cl_concat_counts hj1 hR κ).1 .C
  have hoC := (cl_concat_counts hj1 hR κ).2 .C
  rw [← hYdef] at hcC hoC
  have hbC : cB (window X (-(j : ℤ)) (-1)) .C = b := hb
  have hLX : LH X h = b + l := by
    unfold LH
    rw [hJX, hcC, hoC, hbC, ← hL]
    unfold LH
    rw [hJ]; push_cast; ring
  refine ⟨by omega, by omega, by omega, by rw [hLX]; exact hl1, by rw [hLX]; exact hl2, ?_⟩
  rw [hJX]
  show cB (window X (-((j + κ : ℕ) : ℤ)) (-1)) .C ≤ c
  rw [hcC, hbC]; exact hNC

/-- Parity correction for the continuation block. -/
def clE (m κ : ℕ) : ℕ := if Even (κ + m) then 0 else 1

/-- The continuation event: `(J_m^H, L_m^H) ∈ [L₀, 2L₀] × [−m, 0]` (`L₀ = ⌊m²/D⌋ + 1`), with
`N_C(X(−J_m^H,−1)) ≤ m/3`. -/
def clT (m D : ℕ) : Set Seq :=
  ⋃ κ ∈ Finset.Icc (m ^ 2 / D + 1) (2 * (m ^ 2 / D + 1)), ⋃ t ∈ Finset.range (m / 2),
    EJL m κ (-((2 * t + clE m κ : ℕ) : ℤ)) ∩
      {X | (cB (window X (-(κ : ℤ)) (-1)) .C : ℝ) ≤ 1 / 3 * m}

lemma cl_depOn_clT (m D K : ℕ) (hK : 2 * (m ^ 2 / D + 1) ≤ K) :
    DepOn (Finset.Icc (-(K : ℤ)) (-1)) (clT m D) := by
  have h1 : ∀ κ ∈ Finset.Icc (m ^ 2 / D + 1) (2 * (m ^ 2 / D + 1)), ∀ t : ℕ,
      DepOn (Finset.Icc (-(K : ℤ)) (-1)) (EJL m κ (-((2 * t + clE m κ : ℕ) : ℤ)) ∩
        {X | (cB (window X (-(κ : ℤ)) (-1)) .C : ℝ) ≤ 1 / 3 * m}) := by
    intro κ hκ t
    simp only [Finset.mem_Icc] at hκ
    have hsub : Finset.Icc (-(κ : ℤ)) (-1) ⊆ Finset.Icc (-(K : ℤ)) (-1) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    refine depOn_inter' (cl_depOn_mono (depOn_EJL _ _ _) hsub) ?_
    intro X X' hXX
    simp only [Set.mem_ofPred_eq]
    rw [cl_win_congr hXX (by omega : κ ≤ K)]
  intro X X' hXX
  simp only [clT, Set.mem_iUnion, exists_prop]
  exact exists_congr fun κ => and_congr_right fun hκ => exists_congr fun t =>
    and_congr_right fun _ => h1 κ hκ t X X' hXX

lemma cl_EJL_disj {m κ κ' : ℕ} {l l' : ℤ} (h : (κ, l) ≠ (κ', l')) :
    Disjoint (EJL m κ l) (EJL m κ' l') := by
  refine Set.disjoint_left.2 fun X h1 h2 => h ?_
  rw [← h1.2.1, ← h1.2.2, ← h2.2.1, ← h2.2.2]

section TLower

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hSC hLC hHJ hNA hDoney hp0 hp1 in
/-- `P(T_m) ≥ c' > 0` for `m ≥ m₀`, from Lemma `prop-J^H-corner-lower`. -/
lemma cl_clT_lower (Sup : Imported.BMSupport) (D : ℕ) (hD : 1 ≤ D) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → c' ≤ (mu p (clT m D)).toReal := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨c, hc, m0, hcl⟩ := JH_corner_lower hSC hLC hHJ hNA hDoney hp0 hp1 Sup ((D : ℝ) + 4)
    (1 / 3) (by linarith) (by norm_num)
  refine ⟨c / (3 * D), by positivity, max m0 3, fun m hm => ?_⟩
  have hm3 : 3 ≤ m := (le_max_right _ _).trans hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set L0 := m ^ 2 / D + 1 with hL0
  set F : ℕ → ℕ → Set Seq := fun κ t => EJL m κ (-((2 * t + clE m κ : ℕ) : ℤ)) ∩
      {X | (cB (window X (-(κ : ℤ)) (-1)) .C : ℝ) ≤ 1 / 3 * m} with hF
  have hterm : ∀ κ ∈ Finset.Icc L0 (2 * L0), ∀ t ∈ Finset.range (m / 2),
      c / (m : ℝ) ^ 3 ≤ (mu p).real (F κ t) := by
    intro κ hκ t ht
    simp only [Finset.mem_Icc] at hκ
    simp only [Finset.mem_range] at ht
    have he : clE m κ ≤ 1 := by unfold clE; split_ifs <;> omega
    have hκ1 : (m : ℝ) ^ 2 / ((D : ℝ) + 4) ≤ κ := by
      have h1 : (m : ℝ) ^ 2 / ((D : ℝ) + 4) ≤ (m : ℝ) ^ 2 / D :=
        div_le_div_of_nonneg_left (by positivity) hD0 (by linarith)
      have h2 : (m : ℝ) ^ 2 / D < ((m ^ 2 / D : ℕ) : ℝ) + 1 := by
        have := Nat.lt_div_mul_add (a := m ^ 2) (b := D) (by omega)
        rw [div_lt_iff₀ hD0]
        have : ((m ^ 2 : ℕ) : ℝ) < ((m ^ 2 / D * D + D : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      have h3 : ((m ^ 2 / D : ℕ) : ℝ) + 1 ≤ κ := by exact_mod_cast hκ.1
      linarith
    have hκ2 : (κ : ℝ) ≤ ((D : ℝ) + 4) * (m : ℝ) ^ 2 := by
      have h1 : m ^ 2 / D ≤ m ^ 2 := Nat.div_le_self _ _
      have h2 : κ ≤ 2 * (m ^ 2 + 1) := by omega
      have h3 : (κ : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 1) := by exact_mod_cast h2
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hl1 : -(((D : ℝ) + 4) * m) ≤ ((-((2 * t + clE m κ : ℕ) : ℤ) : ℤ) : ℝ) := by
      have : 2 * t + clE m κ ≤ m := by omega
      have : ((2 * t + clE m κ : ℕ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at this ⊢; nlinarith
    have hl2 : ((-((2 * t + clE m κ : ℕ) : ℤ) : ℤ) : ℝ) ≤ 1 / 3 * m / 2 := by
      push_cast; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have : (0 : ℝ) ≤ clE m κ := Nat.cast_nonneg _
      nlinarith
    have hpar : Even ((κ : ℤ) + -((2 * t + clE m κ : ℕ) : ℤ) + m) := by
      unfold clE
      split_ifs with h1
      · obtain ⟨u, hu⟩ := h1; exact ⟨u - t, by push_cast; omega⟩
      · rw [Nat.not_even_iff_odd] at h1
        obtain ⟨u, hu⟩ := h1; exact ⟨u - t, by push_cast; omega⟩
    have := hcl m ((le_max_left _ _).trans hm) κ _ hκ1 hκ2 hl1 hl2 hpar
    rw [measureReal_def]
    convert this using 3
  have hFm : ∀ κ t, MeasurableSet (F κ t) := fun κ t =>
    (depOn_inter' (depOn_EJL m κ _) (by
      intro X X' hXX; simp only [Set.mem_ofPred_eq]; rw [cl_win_congr hXX le_rfl])).measurableSet
  have hUd : Set.PairwiseDisjoint (↑(Finset.Icc L0 (2 * L0)))
      (fun κ => ⋃ t ∈ Finset.range (m / 2), F κ t) := by
    intro κ _ κ' _ hne
    refine Set.disjoint_iUnion₂_left.2 fun t _ => Set.disjoint_iUnion₂_right.2 fun t' _ =>
      (cl_EJL_disj fun heq => hne ?_).mono Set.inter_subset_left Set.inter_subset_left
    simp only [Prod.mk.injEq] at heq; exact heq.1
  have hUi : ∀ κ ∈ Finset.Icc L0 (2 * L0), ((m / 2 : ℕ) : ℝ) * (c / (m : ℝ) ^ 3) ≤
      (mu p).real (⋃ t ∈ Finset.range (m / 2), F κ t) := by
    intro κ hκ
    have hd : Set.PairwiseDisjoint (↑(Finset.range (m / 2))) (F κ) := by
      intro t _ t' _ hne
      refine (cl_EJL_disj fun heq => hne ?_).mono Set.inter_subset_left Set.inter_subset_left
      simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at heq; omega
    rw [measureReal_biUnion_finset hd (fun t _ => hFm κ t) (fun _ _ => measure_ne_top _ _)]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (hterm κ hκ))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hclT : clT m D = ⋃ κ ∈ Finset.Icc L0 (2 * L0), ⋃ t ∈ Finset.range (m / 2), F κ t := rfl
  rw [hclT, ← measureReal_def, measureReal_biUnion_finset hUd
    (fun κ _ => Finset.measurableSet_biUnion _ fun t _ => hFm κ t) (fun _ _ => measure_ne_top _ _)]
  refine le_trans ?_ (Finset.sum_le_sum hUi)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : (m : ℝ) ^ 2 / D ≤ ((2 * L0 + 1 - L0 : ℕ) : ℝ) := by
    have e : 2 * L0 + 1 - L0 = m ^ 2 / D + 2 := by omega
    rw [e]
    have := Nat.lt_div_mul_add (a := m ^ 2) (b := D) (by omega)
    rw [div_le_iff₀ hD0]
    have : ((m ^ 2 : ℕ) : ℝ) < ((m ^ 2 / D * D + D : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; nlinarith
  have hhalf : (m : ℝ) / 3 ≤ ((m / 2 : ℕ) : ℝ) := by
    have : m ≤ 3 * (m / 2) := by omega
    have : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hc3 : 0 ≤ c / (m : ℝ) ^ 3 := by positivity
  calc c / (3 * D) = ((m : ℝ) ^ 2 / D) * ((m : ℝ) / 3 * (c / (m : ℝ) ^ 3)) := by
        field_simp
    _ ≤ ((2 * L0 + 1 - L0 : ℕ) : ℝ) * (((m / 2 : ℕ) : ℝ) * (c / (m : ℝ) ^ 3)) := by
        gcongr

end TLower

/-- `X(−J_m^H,−1)` contains no hamburger orders and no flexible orders. -/
lemma cl_JH_window_orders {X : Seq} {m : ℕ} (hm : 1 ≤ m) (hJ : 1 ≤ JH X m) :
    cO (window X (-(JH X m : ℤ)) (-1)) .H = 0 ∧ cF (window X (-(JH X m : ℤ)) (-1)) = 0 := by
  obtain ⟨hX, hO, hF⟩ := (JT_iff X hJ).1 ⟨m, hm, rfl⟩
  rw [FS.window_cons X (by omega), hX]
  set r0 := window X (-(JH X m : ℤ) + 1) (-1)
  have hn := (FS.extractFirst_none_iff_counts r0 .H).2 ⟨hO, hF⟩
  simp only [Reduced.stepLeft, hn]
  exact ⟨hO, hF⟩

/-- `Ẽ_{n,k,r}^{h,c} ⊆ E_{n,k,r}^{h,c}` (stated just before Proposition `prop-corner-local`). -/
lemma tildeE_sub_cornerE {n k r h c : ℕ} (hh : 1 ≤ h) : tildeE n k r h c ⊆ cornerE n k r h c := by
  intro X ⟨hJ1, hJk, hJn, hL1, hL2, hNC⟩
  have hex : ∃ j, 1 ≤ j ∧ NH X j = h := by
    by_contra hne
    have : JH X h = 0 := by simp only [JH, dite_eq_right_iff]; exact fun h' => absurd h' hne
    omega
  obtain ⟨-, hNH, -⟩ := JH_spec hex
  obtain ⟨hOH, hF⟩ := cl_JH_window_orders hh hJ1
  refine ⟨JH X h, hJ1, hJk, hJn, by omega, by omega, ?_, hNC, by omega, ?_⟩
  · have hL : LH X h = (NC X (JH X h) : ℤ) - cO (window X (-(JH X h : ℤ)) (-1)) .C := rfl
    omega
  · have hL : LH X h = (NC X (JH X h) : ℤ) - cO (window X (-(JH X h : ℤ)) (-1)) .C := rfl
    omega

/-! ### Proposition `prop-corner-local` -/

lemma cl_pow_lower {k R C μ : ℝ} (hk : 0 < k) (hR : 0 < R) (hC : 1 < C) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hRk : R ≤ C * k) : R / C ^ 2 ≤ R ^ (-μ) * k ^ (1 + μ) := by
  have hC0 : 0 < C := by linarith
  have e : R ^ (-μ) * k ^ (1 + μ) = k * (k / R) ^ μ := by
    rw [Real.rpow_add hk, Real.rpow_one, Real.div_rpow hk.le hR.le, Real.rpow_neg hR.le]
    field_simp
  rw [e]
  have h1 : 1 / C ≤ k / R := by
    rw [div_le_div_iff₀ hC0 hR]; linarith
  have h2 : (1 / C) ^ μ ≤ (k / R) ^ μ := Real.rpow_le_rpow (by positivity) h1 hμ0
  have h3 : 1 / C ≤ (1 / C) ^ μ := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := 1 / C) (by positivity)
      (by rw [div_le_one hC0]; linarith) hμ1
    rwa [Real.rpow_one] at this
  have h4 : R / C ≤ k := by rw [div_le_iff₀ hC0]; linarith
  calc R / C ^ 2 = (R / C) * (1 / C) := by ring
    _ ≤ k * (k / R) ^ μ := mul_le_mul h4 (h3.trans h2) (by positivity) hk.le

section CornerMain

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
  (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
  {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t) (hψsv : IsSlowlyVarying ψ₀)
  (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))

include hSC hLC hHJ hNA hp0 hp1 Shi Shi2 Sup MU MC ML RT in
/-- `P(E_{n,k,r}^{h,c}) ≤ 2 P(Ē_{n+Br², Br², Br}^{h,c})` (from `prop-corner-to-interval`, `q = 1/2`). -/
lemma cl_cornerE_le_olE (C : ℝ) (hC : 1 < C) :
    ∃ B : ℕ, C ≤ B ∧ ∀ n k r h c : ℕ, 1 ≤ r → (k : ℝ) ≤ C * (r : ℝ) ^ 2 →
      (mu p (cornerE n k r h c)).toReal ≤
        2 * (mu p (olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c)).toReal := by
  obtain ⟨B, hB, hmain⟩ := corner_to_interval hSC hLC hHJ hNA hp0 hp1 Shi Shi2 Sup MU MC ML RT
    C hC (1 / 2) (by norm_num)
  refine ⟨B, hB, fun n k r h c hr hk => ?_⟩
  set O := olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c
  set S : ℕ → Set Seq := fun j => {X | cornerJ n k r h c X = j} with hS
  have hSd : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) S := by
    intro i _ j _ hne
    exact Set.disjoint_left.2 fun X h1 h2 => hne (h1.symm.trans h2)
  have hSm : ∀ j ∈ Finset.range (n + 1), MeasurableSet (S j) := fun j hj =>
    (cl_depOn_cornerJ n k r h c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).measurableSet
  have hSOd : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) fun j => S j ∩ O :=
    fun i hi j hj hne => (hSd hi hj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hOm : MeasurableSet O := (cl_depOn_olE _ _ _ _ _).measurableSet
  have hsum : ∑ j ∈ Finset.range (n + 1), (mu p (S j ∩ O)).toReal ≤ (mu p O).toReal := by
    simp only [← measureReal_def]
    rw [← measureReal_biUnion_finset hSOd (fun j hj => (hSm j hj).inter hOm)
      (fun _ _ => measure_ne_top _ _)]
    exact measureReal_mono (Set.iUnion₂_subset fun j _ => Set.inter_subset_right)
      (measure_ne_top _ _)
  have hE : (mu p (cornerE n k r h c)).toReal = ∑ j ∈ Finset.range (n + 1), (mu p (S j)).toReal := by
    rw [cl_cornerE_eq, ← measureReal_def, measureReal_biUnion_finset hSd hSm
      (fun _ _ => measure_ne_top _ _)]
    rfl
  have hj : ∀ j ∈ Finset.range (n + 1), (1 - 1 / 2) * (mu p (S j)).toReal ≤
      (mu p (S j ∩ O)).toReal := fun j hj =>
    hmain n k r h c hr hk j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (S j)
      (cl_depOn_cornerJ n k r h c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) le_rfl
  have := (Finset.sum_le_sum hj).trans hsum
  rw [← Finset.mul_sum, ← hE] at this
  linarith

set_option maxHeartbeats 1000000 in
include hSC hLC hHJ hNA hDoney hp0 hp1 Shi Shi2 Sup MU MC ML RT hψpos hψsv hψ in
/-- **Proposition `prop-corner-local`, assertion 1.** For `C > 1` there is `K` (depending only on
`C`, and on `p`) such that for `n, k, r, h, c ∈ ℕ` with `k ≤ n`, `C^{−1}k ≤ r² ≤ C k`
(and `r ≤ C(h∧c)`, which is not needed):
`P(E_{n,k,r}^{h,c}) ≤ K ψ₀((h∧c)²) ψ₂(r²) (h∧c)^{−2−2μ} k^{1+μ}`. -/
theorem corner_local_upper (C : ℝ) (hC : 1 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ n k r h c : ℕ, 1 ≤ r → 1 ≤ h → 1 ≤ c → k ≤ n →
      (k : ℝ) ≤ C * (r : ℝ) ^ 2 → (r : ℝ) ^ 2 ≤ C * k →
      (mu p (cornerE n k r h c)).toReal ≤ K * (ψ₀ (((min h c : ℕ) : ℝ) ^ 2) *
        psi2 p ((r : ℝ) ^ 2) * ((min h c : ℕ) : ℝ) ^ (-2 - 2 * coneMu p) *
          (k : ℝ) ^ (1 + coneMu p)) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨B, hB, hcmp⟩ := cl_cornerE_le_olE hSC hLC hHJ hNA Shi Shi2 Sup MU MC ML RT hp0 hp1 C hC
  obtain ⟨K₁, hK₁, hQ⟩ := cl_clQ_upper hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψpos hψsv hψ
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (4 * (B : ℝ) ^ 2 * C) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨Kv, hKv, hsc⟩ := Vt_scale hψpos hψsv hψ R
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB1' : 1 ≤ B := by exact_mod_cast hB1
  set K₀ := 2 * K₁ * (B : ℝ) ^ 3 + 8 * Kv * (B : ℝ) ^ 3 with hK₀
  refine ⟨C ^ 2 * K₀, by positivity, fun n k r h c hr hh hc hkn hkC hrk => ?_⟩
  set s := min h c with hs
  have hs1 : 1 ≤ s := le_min hh hc
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk0; simp at hk0
    · exact h0
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  have hps : psi2 p ((r : ℝ) ^ 2) = clW p (r ^ 2) * ((r : ℝ) ^ 2) ^ (-coneMu p) := by
    have := cl_psi2_eq p hr2; push_cast at this; exact this
  rw [hps]
  have htgt := cl_target_eq hψ hs1
  have hW := clW_pos p (r ^ 2)
  have hV := Vt_nonneg p (s ^ 2)
  set core := Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p (r ^ 2) * (r : ℝ) ^ 2 with hcore
  have hcore0 : 0 ≤ core := by positivity
  -- the target is at least `core / C²`
  have hlow : core / C ^ 2 ≤ ψ₀ ((s : ℝ) ^ 2) * (clW p (r ^ 2) * ((r : ℝ) ^ 2) ^ (-coneMu p)) *
      (s : ℝ) ^ (-2 - 2 * coneMu p) * (k : ℝ) ^ (1 + coneMu p) := by
    have hpw := cl_pow_lower hk0 (by positivity : (0 : ℝ) < (r : ℝ) ^ 2) hC
      (coneMu_pos hp0).le (coneMu_lt_one hp0).le hrk
    calc core / C ^ 2 = Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p (r ^ 2) * ((r : ℝ) ^ 2 / C ^ 2) := by
          rw [hcore]; ring
      _ ≤ Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p (r ^ 2) *
            (((r : ℝ) ^ 2) ^ (-coneMu p) * (k : ℝ) ^ (1 + coneMu p)) := by gcongr
      _ = _ := by rw [← htgt]; ring
  suffices hmain : (mu p (cornerE n k r h c)).toReal ≤ K₀ * core by
    calc _ ≤ K₀ * core := hmain
      _ = C ^ 2 * K₀ * (core / C ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  refine (hcmp n k r h c hr hkC).trans ?_
  have hkn' : B * r ^ 2 < n + B * r ^ 2 := by omega
  have hWB : clW p (B * r ^ 2) ≤ B * clW p (r ^ 2) :=
    clW_le_mul p (by nlinarith)
  by_cases h2r : 2 * (B * r) ≤ s
  · have hBr : 1 ≤ B * r := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h1 := (cl_olE_le_sum p hkn' (r := B * r) (h := h) (c := c)).trans
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (hQ (n + B * r ^ 2 - j) (B * r) h c hBr h2r) (clv_nonneg p j))
    rw [← Finset.mul_sum] at h1
    change _ ≤ _ * clW p (B * r ^ 2) at h1
    calc 2 * (mu p (olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c)).toReal
        ≤ 2 * (K₁ * ((B * r : ℕ) : ℝ) ^ 2 * (Vt p (s ^ 2) / (s : ℝ) ^ 2) * clW p (B * r ^ 2)) := by
          gcongr
      _ ≤ 2 * (K₁ * ((B * r : ℕ) : ℝ) ^ 2 * (Vt p (s ^ 2) / (s : ℝ) ^ 2) * (B * clW p (r ^ 2))) := by
          gcongr
      _ = (2 * K₁ * (B : ℝ) ^ 3) * core := by rw [hcore]; push_cast; ring
      _ ≤ K₀ * core := by
          gcongr; rw [hK₀]; have : 0 ≤ 8 * Kv * (B : ℝ) ^ 3 := by positivity
          linarith
  · have hs2 : (s : ℝ) < 2 * B * r := by
      have : s < 2 * (B * r) := by omega
      have : (s : ℝ) < ((2 * (B * r) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hlt : s ^ 2 < 2 ^ R * (n + 1) := by
      have h1 : (s : ℝ) ^ 2 < 4 * (B : ℝ) ^ 2 * C * n + 1 := by
        have hkn'' : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have : (s : ℝ) ^ 2 ≤ (2 * B * r) ^ 2 := by nlinarith
        have : ((2 * B * r) : ℝ) ^ 2 = 4 * (B : ℝ) ^ 2 * (r : ℝ) ^ 2 := by ring
        have h4 : 4 * (B : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤ 4 * (B : ℝ) ^ 2 * (C * n) := by
          have := hrk.trans (mul_le_mul_of_nonneg_left hkn'' hC0.le)
          exact mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith
      have h2 : 4 * (B : ℝ) ^ 2 * C * n + 1 ≤ (2 : ℝ) ^ R * (n + 1) := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h1' : (1 : ℝ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
        nlinarith
      have : ((s ^ 2 : ℕ) : ℝ) < ((2 ^ R * (n + 1) : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hVn := hsc n (s ^ 2) hlt
    have h1 := cl_olE_le_Vt p hkn' (r := B * r) (h := h) (c := c)
    rw [Nat.add_sub_cancel] at h1
    have hsr : (s : ℝ) ^ 2 ≤ 4 * (B : ℝ) ^ 2 * (r : ℝ) ^ 2 := by nlinarith
    calc 2 * (mu p (olE (n + B * r ^ 2) (B * r ^ 2) (B * r) h c)).toReal
        ≤ 2 * (Vt p n * clW p (B * r ^ 2)) := by gcongr
      _ ≤ 2 * ((Kv * Vt p (s ^ 2)) * (B * clW p (r ^ 2))) := by
          have := (clW_pos p (B * r ^ 2)).le
          gcongr
      _ = 2 * Kv * B * (Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p (r ^ 2) * (s : ℝ) ^ 2) := by
          field_simp
      _ ≤ 2 * Kv * B * (Vt p (s ^ 2) / (s : ℝ) ^ 2 * clW p (r ^ 2) *
            (4 * (B : ℝ) ^ 2 * (r : ℝ) ^ 2)) := by gcongr
      _ = (8 * Kv * (B : ℝ) ^ 3) * core := by rw [hcore]; ring
      _ ≤ K₀ * core := by
          gcongr; rw [hK₀]; have : 0 ≤ 2 * K₁ * (B : ℝ) ^ 3 := by positivity
          linarith

/-- `2(⌊m²/D⌋ + 1) ≤ ⌊k/4⌋` when `m ≤ 3ρ`, `8ρ ≤ r`, `r² ≤ C k`, `D ≥ 4C`, `ρ ≥ 3C`. -/
lemma cl_kappa_fit {m ρ r k D : ℕ} {C : ℝ} (hC : 1 < C) (hm : m ≤ 3 * ρ) (hρr : 8 * ρ ≤ r)
    (hrk : (r : ℝ) ^ 2 ≤ C * k) (hD : 4 * C ≤ D) (hρ : 3 * C ≤ ρ) :
    2 * (m ^ 2 / D + 1) ≤ k / 4 := by
  have hC0 : 0 < C := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have h1 : ((m ^ 2 / D : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 / D := by
    have := Nat.cast_div_le (α := ℝ) (m := m ^ 2) (n := D); push_cast at this; exact this
  have hm' : (m : ℝ) ≤ 3 * ρ := by exact_mod_cast hm
  have hρr' : 8 * (ρ : ℝ) ≤ r := by exact_mod_cast hρr
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have h2 : (m : ℝ) ^ 2 / D ≤ 9 * (ρ : ℝ) ^ 2 / (4 * C) := by
    rw [div_le_div_iff₀ hD0 (by positivity)]
    have : (m : ℝ) ^ 2 ≤ 9 * (ρ : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith
  have h3 : 64 * (ρ : ℝ) ^ 2 ≤ C * k := by nlinarith
  have h4 : (k : ℝ) ≤ 4 * ((k / 4 : ℕ) : ℝ) + 3 := by
    have : k ≤ 4 * (k / 4) + 3 := by omega
    exact_mod_cast this
  have h5 : (C : ℝ) / 4 ≤ (ρ : ℝ) ^ 2 := by nlinarith
  have key : 2 * ((m ^ 2 / D : ℕ) : ℝ) + 2 ≤ ((k / 4 : ℕ) : ℝ) := by
    have e1 : 2 * ((m ^ 2 / D : ℕ) : ℝ) ≤ 9 * (ρ : ℝ) ^ 2 / (2 * C) := by
      have : 9 * (ρ : ℝ) ^ 2 / (2 * C) = 2 * (9 * (ρ : ℝ) ^ 2 / (4 * C)) := by field_simp; ring
      rw [this]; linarith
    have e2 : 16 * (ρ : ℝ) ^ 2 / C ≤ (k : ℝ) / 4 := by
      rw [div_le_div_iff₀ hC0 (by norm_num)]; nlinarith
    have e3 : 9 * (ρ : ℝ) ^ 2 / (2 * C) + 11 / 4 ≤ 16 * (ρ : ℝ) ^ 2 / C := by
      have : 16 * (ρ : ℝ) ^ 2 / C - 9 * (ρ : ℝ) ^ 2 / (2 * C) = 23 * (ρ : ℝ) ^ 2 / (2 * C) := by
        field_simp; ring
      have : 11 / 4 ≤ 23 * (ρ : ℝ) ^ 2 / (2 * C) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    linarith
  have : ((2 * (m ^ 2 / D + 1) : ℕ) : ℝ) ≤ ((k / 4 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- The first-passage predicate used for `Ẽ`. -/
def clF (n₁ k₁ ρ h₁ c₁ : ℕ) (X : Seq) (j : ℕ) : Prop :=
  n₁ - k₁ ≤ j ∧ j ≤ n₁ ∧ clRen X j ∧ |(NH X j : ℤ) - h₁| ≤ ρ ∧ |(NC X j : ℤ) - c₁| ≤ ρ

lemma cl_clF_congr {n₁ k₁ ρ h₁ c₁ L : ℕ} {X X' : Seq}
    (hXX : ∀ m ∈ Finset.Icc (-(L : ℤ)) (-1), X m = X' m) {i : ℕ} (hi : i ≤ L) :
    clF n₁ k₁ ρ h₁ c₁ X i ↔ clF n₁ k₁ ρ h₁ c₁ X' i := by
  unfold clF clRen NH NC; rw [cl_win_congr hXX hi]

/-- `S_{j,a,b}`: `j` is the first time with `clF`, and `(N_H, N_C)(X(−j,−1)) = (a, b)`. -/
def clS (n₁ k₁ ρ h₁ c₁ j a b : ℕ) : Set Seq :=
  {X | (clF n₁ k₁ ρ h₁ c₁ X j ∧ ∀ i < j, ¬ clF n₁ k₁ ρ h₁ c₁ X i) ∧ NH X j = a ∧ NC X j = b}

lemma cl_depOn_clS (n₁ k₁ ρ h₁ c₁ j a b : ℕ) :
    DepOn (Finset.Icc (-(j : ℤ)) (-1)) (clS n₁ k₁ ρ h₁ c₁ j a b) := by
  intro X X' hXX
  simp only [clS, Set.mem_ofPred_eq]
  rw [cl_clF_congr hXX le_rfl, NH_congr hXX le_rfl, NC, NC, cl_win_congr hXX le_rfl]
  refine and_congr_left' (and_congr_right' (forall₂_congr fun i hi => ?_))
  rw [cl_clF_congr hXX hi.le]

include hψ in
lemma cl_rhs_eq'' {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ψ₀ n * psi2 p k * (n : ℝ) ^ (-1 - coneMu p) * (k : ℝ) ^ (1 + coneMu p) =
      (Vt p n / n) * clW p k * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cl_psi2_eq p hk, ← cl_Vt_eq hψ hn, Real.rpow_add hk0, Real.rpow_one]
  have : (k : ℝ) ^ (-coneMu p) * (k : ℝ) ^ coneMu p = 1 := by
    rw [← Real.rpow_add hk0, neg_add_cancel, Real.rpow_zero]
  calc _ = ψ₀ n * (n : ℝ) ^ (-1 - coneMu p) * clW p k * k *
        ((k : ℝ) ^ (-coneMu p) * (k : ℝ) ^ coneMu p) := by ring
    _ = _ := by rw [this, mul_one]

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney hp0 hp1 Shi Shi2 hψ in
/-- **Proposition `prop-corner-local`, assertion 2.** For `C > 1` there are `c₂ > 0` and `m_*` such
that for `n, k, r, h, c ≥ m_*` with `k ≤ n`, `C^{−1}k ≤ r² ≤ C k`, `r ≤ C(h∧c)` and
`(h,c) ∈ [C^{−1}n^{1/2}, C n^{1/2}]²`: `P(Ẽ_{n,k,r}^{h,c}) ≥ c₂ ψ₀(n) ψ₂(k) n^{−1−μ} k^{1+μ}`. -/
theorem corner_local_lower (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (MS : Imported.MeanderSupport)
    (C : ℝ) (hC : 1 < C) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ m₀ : ℕ, ∀ n k r h c : ℕ, m₀ ≤ n → m₀ ≤ k → m₀ ≤ r → m₀ ≤ h →
      m₀ ≤ c → k ≤ n → (k : ℝ) ≤ C * (r : ℝ) ^ 2 → (r : ℝ) ^ 2 ≤ C * k →
      (r : ℝ) ≤ C * (min h c : ℕ) →
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      c₂ * (ψ₀ n * psi2 p k * (n : ℝ) ^ (-1 - coneMu p) * (k : ℝ) ^ (1 + coneMu p)) ≤
        (mu p (tildeE n k r h c)).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨c₀, hc₀, nI, hI⟩ := interval_local_lower hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 hψ
    Sup MU MC ML MS (2 * C) (by linarith)
  obtain ⟨D', hD'⟩ := exists_nat_ge (4 * C)
  set D := D' + 1 with hDdef
  have hD : 4 * C ≤ D := by rw [hDdef]; push_cast; linarith
  have hD1 : 1 ≤ D := by omega
  obtain ⟨c', hc', mT, hT⟩ := cl_clT_lower hSC hLC hHJ hNA hDoney hp0 hp1 Sup D hD1
  obtain ⟨R3, hR3⟩ := exists_nat_ge (3 * C)
  set ρ₀ := max mT (max 3 R3) with hρ₀
  obtain ⟨Rr, hRr⟩ := exists_nat_ge (8 * C * ((ρ₀ : ℝ) + 1))
  set c₂ := c' * c₀ / (5 * 256 * C ^ 3) with hc₂
  refine ⟨c₂, by positivity, max (2 * nI + 8) (max Rr 4), fun n k r h c hn hk hr hh hc hkn hkC
    hrk hrC hh1 hh2 hc1 hc2 => ?_⟩
  have hn8 : 2 * nI + 8 ≤ n := (le_max_left _ _).trans hn
  have hk4 : 4 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hrR : Rr ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hr0 : (0 : ℝ) < r := by
    have : 1 ≤ r := by
      have : (1 : ℝ) ≤ Rr := by
        have : (1 : ℝ) ≤ 8 * C * ((ρ₀ : ℝ) + 1) := by
          have : (0 : ℝ) ≤ ρ₀ := Nat.cast_nonneg _
          nlinarith
        linarith
      have : 1 ≤ Rr := by exact_mod_cast this
      omega
    exact_mod_cast this
  -- the radius `ρ`
  set ρ := min r (min h c) / 8 with hρdef
  have hρr : 8 * ρ ≤ r := by have := Nat.div_mul_le_self (min r (min h c)) 8; omega
  have hρh : 8 * ρ ≤ h := by have := Nat.div_mul_le_self (min r (min h c)) 8; omega
  have hρc : 8 * ρ ≤ c := by have := Nat.div_mul_le_self (min r (min h c)) 8; omega
  have hmin_lt : min r (min h c) < 8 * (ρ + 1) := by
    have := Nat.lt_div_mul_add (a := min r (min h c)) (b := 8) (by norm_num); omega
  have hminR : (r : ℝ) / C ≤ ((min r (min h c) : ℕ) : ℝ) := by
    have e : ((min r (min h c) : ℕ) : ℝ) = min (r : ℝ) (((min h c) : ℕ) : ℝ) := by push_cast; rfl
    rw [e]
    refine le_min (div_le_self hr0.le hC.le) ?_
    rw [div_le_iff₀ hC0]; linarith
  have hρlow : (r : ℝ) / C < 8 * ((ρ : ℝ) + 1) := by
    have h8 : ((min r (min h c) : ℕ) : ℝ) < 8 * ((ρ : ℝ) + 1) := by
      have := (Nat.cast_lt (α := ℝ)).2 hmin_lt; push_cast at this ⊢; linarith
    exact lt_of_le_of_lt hminR h8
  have hρρ₀ : ρ₀ ≤ ρ := by
    have h1 : 8 * ((ρ₀ : ℝ) + 1) ≤ (r : ℝ) / C := by
      rw [le_div_iff₀ hC0]
      have : (Rr : ℝ) ≤ r := by exact_mod_cast hrR
      nlinarith
    have : (ρ₀ : ℝ) < ρ + 1 := by linarith
    have : ρ₀ < ρ + 1 := by exact_mod_cast this
    omega
  have hρ3 : 3 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρρ₀
  have hρT : mT ≤ ρ := (le_max_left _ _).trans hρρ₀
  have hR3ρ : R3 ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρρ₀
  have hρC : 3 * C ≤ ρ := hR3.trans (by exact_mod_cast hR3ρ)
  have hρ1 : 1 ≤ ρ := by omega
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ1
  have hρsq : (k : ℝ) ≤ 256 * C ^ 3 * (ρ : ℝ) ^ 2 := by
    have h1 : (r : ℝ) < 16 * C * ρ := by
      have : (r : ℝ) / C < 16 * ρ := by
        have : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
        linarith
      rwa [div_lt_iff₀ hC0, mul_comm, ← mul_assoc, mul_comm C] at this
    have h2 : (r : ℝ) ^ 2 ≤ (16 * C * ρ) ^ 2 := by nlinarith
    nlinarith
  -- the auxiliary window
  set n₁ := n - k / 4 with hn₁
  set k₁ := k / 2 - k / 4 with hk₁
  set h₁ := h - 2 * ρ with hh₁
  set c₁ := c - 2 * ρ with hc₁
  have hn₁I : nI ≤ n₁ := by omega
  have hn₁1 : 1 ≤ n₁ := by omega
  have hk₁1 : 1 ≤ k₁ := by omega
  have hk₁n : 2 * k₁ ≤ n₁ := by omega
  have hn4 : n ≤ 4 * n₁ := by omega
  have hsn₁ : √(n₁ : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n₁ ≤ n))
  have hsn2 := cl_sqrt_le_two hn4
  have hbox : ∀ x : ℕ, 8 * ρ ≤ x → √(n : ℝ) / C ≤ x → (x : ℝ) ≤ C * √(n : ℝ) →
      √(n₁ : ℝ) / (2 * C) ≤ ((x - 2 * ρ : ℕ) : ℝ) ∧ ((x - 2 * ρ : ℕ) : ℝ) ≤ 2 * C * √(n₁ : ℝ) := by
    intro x hx h1 h2
    have e : ((x - 2 * ρ : ℕ) : ℝ) = x - 2 * ρ := by push_cast [Nat.cast_sub (by omega : 2 * ρ ≤ x)]; ring
    have hx' : 8 * (ρ : ℝ) ≤ x := by exact_mod_cast hx
    rw [e]
    constructor
    · have : √(n₁ : ℝ) / (2 * C) ≤ √(n : ℝ) / (2 * C) := by gcongr
      have : √(n : ℝ) / (2 * C) ≤ 3 / 4 * (√(n : ℝ) / C) := by
        rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith [Real.sqrt_nonneg (n : ℝ)]
      linarith
    · have : C * √(n : ℝ) ≤ 2 * C * √(n₁ : ℝ) := by nlinarith
      linarith
  obtain ⟨hh₁a, hh₁b⟩ := hbox h hρh hh1 hh2
  obtain ⟨hc₁a, hc₁b⟩ := hbox c hρc hc1 hc2
  have hρm : (ρ : ℝ) ≤ 2 * C * ((min h₁ c₁ : ℕ) : ℝ) := by
    have : ρ ≤ min h₁ c₁ := le_min (by omega) (by omega)
    have : (ρ : ℝ) ≤ ((min h₁ c₁ : ℕ) : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) ≤ ((min h₁ c₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hA := hI n₁ hn₁I k₁ ρ h₁ c₁ hk₁1 hk₁n hρ1 hρm hh₁a hh₁b hc₁a hc₁b
  rw [cl_rhs_eq' hψ hn₁1 hk₁1] at hA
  -- decomposition by the first good time
  set I := Finset.Icc (n₁ - k₁) n₁ ×ˢ (Finset.Icc (h₁ - ρ) (h₁ + ρ) ×ˢ Finset.Icc (c₁ - ρ) (c₁ + ρ))
    with hIdef
  set Sf : ℕ × ℕ × ℕ → Set Seq := fun z => clS n₁ k₁ ρ h₁ c₁ z.1 z.2.1 z.2.2 with hSf
  set Uf : ℕ × ℕ × ℕ → Set Seq := fun z =>
    Sf z ∩ shiftBy (-(z.1 : ℤ)) ⁻¹' clT (h - z.2.1) D with hUf
  have hcover : olE n₁ k₁ ρ h₁ c₁ ⊆ ⋃ z ∈ I, Sf z := by
    intro X ⟨hpos, hH, hC'⟩
    have hPM := Nat.findGreatest_of_ne_zero (P := fun j => n₁ - k₁ ≤ j ∧ clRen X j) rfl hpos.ne'
    have hex : ∃ j, clF n₁ k₁ ρ h₁ c₁ X j :=
      ⟨olP X n₁ k₁, hPM.1, Nat.findGreatest_le _, hPM.2, hH, hC'⟩
    have hs := Nat.find_spec hex
    obtain ⟨hs1, hs2, -, hs4, hs5⟩ := hs
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(Nat.find hex, NH X (Nat.find hex), NC X (Nat.find hex)), ?_, ?_⟩
    · simp only [hIdef, Finset.mem_product, Finset.mem_Icc]
      rw [abs_le] at hs4 hs5
      refine ⟨⟨hs1, hs2⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact ⟨⟨Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩, rfl, rfl⟩
  have hSd : Set.PairwiseDisjoint (↑I) Sf := by
    intro z _ z' _ hne
    refine Set.disjoint_left.2 fun X h1 h2 => hne ?_
    obtain ⟨⟨hF1, hF1'⟩, ha1, hb1⟩ := h1
    obtain ⟨⟨hF2, hF2'⟩, ha2, hb2⟩ := h2
    have hj : z.1 = z'.1 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact hF2' _ hlt hF1
      · exact hF1' _ hlt hF2
    have : z.2.1 = z'.2.1 := by rw [← ha1, ← ha2, hj]
    have : z.2.2 = z'.2.2 := by rw [← hb1, ← hb2, hj]
    ext <;> assumption
  have hUd : Set.PairwiseDisjoint (↑I) Uf := fun z hz z' hz' hne =>
    (hSd hz hz' hne).mono Set.inter_subset_left Set.inter_subset_left
  -- facts for an index
  have hidx : ∀ z ∈ I, ρ ≤ h - z.2.1 ∧ h - z.2.1 ≤ 3 * ρ ∧ z.2.1 < h ∧ c - 3 * ρ ≤ z.2.2 ∧
      z.2.2 + ρ ≤ c ∧ n - k ≤ z.1 ∧ z.1 + k / 4 ≤ n ∧ 1 ≤ z.1 := by
    intro z hz
    simp only [hIdef, Finset.mem_product, Finset.mem_Icc] at hz
    omega
  have hfit : ∀ z ∈ I, 2 * ((h - z.2.1) ^ 2 / D + 1) ≤ k / 4 := fun z hz =>
    cl_kappa_fit hC (hidx z hz).2.1 hρr hrk hD hρC
  have hUdep : ∀ z ∈ I, DepOn (Finset.Icc (-(z.1 : ℤ)) (-1)) (Sf z) ∧
      DepOn (Finset.Icc (-(z.1 : ℤ) - n) (-(z.1 : ℤ) - 1))
        (shiftBy (-(z.1 : ℤ)) ⁻¹' clT (h - z.2.1) D) := fun z hz =>
    ⟨cl_depOn_clS _ _ _ _ _ _ _ _, depOn_shift_pre _ _ (cl_depOn_clT _ _ _ (by
      have := hfit z hz; omega))⟩
  have hUm : ∀ z ∈ I, MeasurableSet (Uf z) := fun z hz =>
    (hUdep z hz).1.measurableSet.inter (hUdep z hz).2.measurableSet
  have hUP : ∀ z ∈ I, c' * (mu p (Sf z)).toReal ≤ (mu p (Uf z)).toReal := by
    intro z hz
    simp only [hUf]
    rw [indep_inter p (disjoint_blocks z.1 n) (hUdep z hz).1 (hUdep z hz).2,
      mu_shift_pre p z.1 (cl_depOn_clT _ _ n (by have := hfit z hz; omega)), ENNReal.toReal_mul,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (hT _ (hρT.trans (hidx z hz).1)) ENNReal.toReal_nonneg
  have hUsub : (⋃ z ∈ I, Uf z) ⊆ tildeE n k r h c := by
    intro X hX
    simp only [Set.mem_iUnion, exists_prop] at hX
    obtain ⟨z, hz, ⟨⟨hF, -⟩, ha, hb⟩, hY⟩ := hX
    obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8⟩ := hidx z hz
    simp only [Set.mem_preimage, clT, Set.mem_iUnion, exists_prop, Finset.mem_Icc,
      Finset.mem_range] at hY
    obtain ⟨κ, ⟨hκ1, hκ2⟩, t, ht, hE, hNC⟩ := hY
    have he : clE (h - z.2.1) κ ≤ 1 := by unfold clE; split_ifs <;> omega
    have hfz := hfit z hz
    have hNC' : cB (window (shiftBy (-(z.1 : ℤ)) X) (-(κ : ℤ)) (-1)) .C ≤ ρ := by
      have : (cB (window (shiftBy (-(z.1 : ℤ)) X) (-(κ : ℤ)) (-1)) .C : ℝ) ≤ ρ := by
        refine hNC.trans ?_
        have : ((h - z.2.1 : ℕ) : ℝ) ≤ 3 * ρ := by exact_mod_cast hi2
        linarith
      exact_mod_cast this
    refine cl_tilde_det hi8 hF.2.2.1 ha hb hi3 hi6 (by omega) hE (by omega) ?_ ?_
    · have : 2 * t + clE (h - z.2.1) κ ≤ h - z.2.1 := by omega
      push_cast; omega
    · push_cast; omega
  -- assemble
  have hW5 : clW p k ≤ 5 * clW p k₁ := by
    have := clW_le_mul p (t := k₁) (M := 5) (K := k) (by omega); push_cast at this; exact this
  have hVn : Vt p n / n ≤ Vt p n₁ / n₁ := by
    have hn₁0 : (0 : ℝ) < n₁ := by exact_mod_cast hn₁1
    apply div_le_div₀ (Vt_nonneg p _) (Vt_anti p (by omega)) hn₁0 (by exact_mod_cast (by omega : n₁ ≤ n))
  rw [cl_rhs_eq'' hψ hn1 hk1]
  have hfinal : c' * (mu p (olE n₁ k₁ ρ h₁ c₁)).toReal ≤ (mu p (tildeE n k r h c)).toReal := by
    have h1 : (mu p (olE n₁ k₁ ρ h₁ c₁)).toReal ≤ ∑ z ∈ I, (mu p (Sf z)).toReal := by
      rw [← measureReal_def]
      refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
      refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
      rfl
    have h2 : c' * ∑ z ∈ I, (mu p (Sf z)).toReal ≤ ∑ z ∈ I, (mu p (Uf z)).toReal := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hUP
    have h3 : ∑ z ∈ I, (mu p (Uf z)).toReal ≤ (mu p (tildeE n k r h c)).toReal := by
      have := measureReal_biUnion_finset hUd hUm (μ := mu p) (fun _ _ => measure_ne_top _ _)
      simp only [measureReal_def] at this
      rw [← this, ← measureReal_def]
      exact measureReal_mono hUsub (measure_ne_top _ _)
    calc c' * (mu p (olE n₁ k₁ ρ h₁ c₁)).toReal ≤ c' * ∑ z ∈ I, (mu p (Sf z)).toReal :=
          mul_le_mul_of_nonneg_left h1 hc'.le
      _ ≤ _ := h2.trans h3
  refine le_trans ?_ hfinal
  have hV0 : 0 ≤ Vt p n / n := by have := Vt_nonneg p n; positivity
  have hW0 := (clW_pos p k).le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hV1 : 0 ≤ Vt p n₁ / n₁ := by have := Vt_nonneg p n₁; positivity
  have hW1 := (clW_pos p k₁).le
  calc c₂ * (Vt p n / n * clW p k * k)
      ≤ c₂ * (Vt p n₁ / n₁ * (5 * clW p k₁) * (256 * C ^ 3 * (ρ : ℝ) ^ 2)) := by
        gcongr
    _ = c' * (c₀ * (Vt p n₁ / n₁ * clW p k₁ * (ρ : ℝ) ^ 2)) := by
        rw [hc₂]; field_simp
    _ ≤ c' * (mu p (olE n₁ k₁ ρ h₁ c₁)).toReal := mul_le_mul_of_nonneg_left hA hc'.le

end CornerMain

end FK2
end GMS
