import GMSFK2.CornerLower

/-!
# Section 5.2 ("Some preliminary estimates"): `prop-few-F-H`, `prop-few-F-orders`, `prop-no-tube`

`o^∞_m(m)` is formalized as `∀ k, ∃ C, ∀ m ≥ 1, P ≤ C m^{−k}`. The paper's `N_H` (bold) is
`cO · .H` (hamburger orders) and `N_F` is `cF`; `d(x) = N_H(x) − N_{H-ord}(x)`,
`d*(x) = N_C(x) − N_{C-ord}(x)` for the reduced word `x` (`NoTube.dX`).

## Main results
* `FewFH.few_F_orders` (Lemma `prop-few-F-orders`): for `ν > μ'`,
  `P(∃ k ≥ m, N_F(X(1, Ĩ_k^H)) ≥ k^{2ν}) = o^∞(m)`, with `Ĩ_k^H = It X k` (`ItRenew.lean`).
* `FewFH.few_F_H` (eq. `eqn-few-F-H`) and `FewFH.few_F_H'` (eq. `eqn-few-F-H'`, `∨` read as `max`).
* `NoTube.no_tube` (Lemma `prop-no-tube`, with a constant prefactor; see below).

Premises: only existing imports, `Imported.Shimura43`, `Imported.Shimura2` (GMS), the support
theorem `Imported.BMSupport` and Sheffield's Theorem 2.5 as `Imported.SheffieldCoupling`
(both already used in GMS / `CornerLower.lean`). No new `Imported` premise.

## Route for `prop-few-F-orders` and `prop-few-F-H`
The paper's proof of `prop-few-F-orders` uses the renewal structure "in the index `k`" of the
burger-free times among the times `Ĩ_k^H`, and GMS `prop-few-renewal`. We formalize this
abstractly: a `BCount` is a block count `c a n X` that splits additively at burger-free times
(`BCount.split`). `Qi B j K` is the event "at least `j` burger-free times occur before the count
exceeds `K`". `measure_Qs_le` (splitting at the first burger-free time, independence of disjoint
blocks, stationarity) gives `P(Qi j K) ≤ P(Qi 1 K)^j`, and `few_Q` is the analogue of
`prop-few-renewal`. Since `N_F(X(1,·))` increases only at burger-free times
(`count_flex_le_Mc`), `N_F(X(1,n)) ≤ #`burger-free times in `[1,n]`.
* `cG` counts hamburger-free times (`cGf 0 (Ĩ_k) = k`, `cGf_It`): this gives
  `prop-few-F-orders`.
* `cGO` counts hamburger-free times followed by a hamburger order; `cGo 0 n = N_{H-ord}(X(1,n))`
  exactly (`NOH_eq_cGo`). This gives `(eqn-few-F-H)` *directly*, without the paper's detour through
  Hoeffding's inequality and `prop-few-F-orders`, and `(eqn-few-F-H')` follows by translation, a
  split at `N_{H-ord} ≥ n^{η/2}`, and a union bound over `j`.
* The needed lower bound `P(Qi 1 K ᶜ) ≥ K^{−2μ'+o(1)}` (the paper's `(eqn-big-I_M)`) comes from
  GMS Lemma `prop-X-asymp'` with its regularity conditions (`X_asymp'_full`): on `R'_n(C)` with
  `C⁻¹√n ≥ K+2` there is no burger-free time up to `n` and at least `K+2` hamburger orders, hence
  more than `K` counted times before the first burger-free time (`RC_cG`, `RC_cGO`).

## `prop-no-tube`: deviations
1. **The statement needs a constant prefactor.** As printed,
   `P(G_n(r)) ≤ e^{−a₀ n/r²} + o^∞_n(n)` is false when `n/r²` is small: for `r = √(n/ε)`,
   Sheffield's Lemma 3.13 gives `P(G_n(r)) ≥ 1 − C₁ e^{−C₂/(2√ε)}`, while the right side tends to
   `e^{−a₀ ε} ≈ 1 − a₀ε` as `n → ∞`, and `e^{−c/√ε} ≪ ε`. We prove
   `P(G_n(r)) ≤ C₀ e^{−a₀ n/r²} + C_k n^{−k}` with `C₀ = e^q`. This is the form the paper's own
   proof yields (`(1−q)^{⌊r^{−2}n⌋ − …}`), and it has the same two regimes noted after the lemma.
2. **The exit argument is repaired.** The paper's block event `E_n^k(r)ᶜ` only asks that
   `|d|` and `|d*|` both reach `3r+2` inside the block. Its containment argument controls only the
   coordinate that is small at the start of the block: the other coordinate of the start point is
   arbitrary and can cancel the block's increment. We instead require the block increment to reach
   *each of the four quadrants* `{σ d ≥ 4s+2, τ d* ≥ 4s+2}` (`Blk0`). Then, whatever the signs of the
   start point, some quadrant moves both coordinates away from `0` (`not_Blk`, `coord_arith`).
   Positive probability of `Blk0` for large `s` uses a continuous target path visiting the four
   quadrants (`fQ`), the support theorem, and Sheffield's invariance principle (`tube_pos`,
   `blk_of_close`).
3. The `F`-control: instead of GMS Corollary 6.2 (exponent `1−μ`) we use GMS `prop-few-F`
   (`few_F_of_shimura`) with `ν₁ ∈ (μ', 1/2)`, translated to `X(−a,−1)` and summed over `a ≤ n`
   (`Fgood_bound`). Only `ν₁ < 1/2` matters. `d` of the reduced words is compared with the
   additive `Y`-walk via `AO.dB_seg_bounds` (`d_b − N_F ≤ Δ_b ≤ d_b`). The paper leaves this step
   implicit.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA RW RW.IntervalEvents
open Sheffield.Proved.IS (DepOn indep_inter)

namespace FewFH

variable {p : unitInterval}

/-! ### Counting functionals that regenerate at burger-free times -/

/-- A block counting functional `c a n X` (a count attached to the `n` letters after position
`a`) that regenerates at the burger-free times of `noBurgerEvents`. -/
structure BCount (p : unitInterval) where
  c : ℕ → ℕ → Seq → ℕ
  dep : ∀ a n (X X' : Seq), (∀ i ∈ (noBurgerEvents p).D a n, X i = X' i) → c a n X = c a n X'
  shift : ∀ a n X, c a n X = c 0 n ((noBurgerEvents p).T a X)
  split : ∀ X i k, 1 ≤ i → X ∈ (noBurgerEvents p).Ev 0 i → c 0 (i + k) X = c 0 i X + c i k X

variable (B : BCount p)

local notation "E" => noBurgerEvents p

/-- At least `j` burger-free times by some time `n ≤ N` at which the count is at most `K`. -/
def Qs (a N j K : ℕ) : Set Seq := {X | ∃ n ≤ N, j ≤ (E).Mc a n X ∧ B.c a n X ≤ K}

/-- The untruncated event. -/
def Qi (j K : ℕ) : Set Seq := {X | ∃ n, j ≤ (E).Mc 0 n X ∧ B.c 0 n X ≤ K}

lemma Mc_congr {a n : ℕ} {X X' : Seq} (h : ∀ i ∈ (E).D a n, X i = X' i) :
    (E).Mc a n X = (E).Mc a n X' := by
  unfold Mc
  refine Finset.sum_congr rfl fun k hk => ?_
  have := (E).dep a k X X' (fun i hi => h i ((E).monoK a k n (Finset.mem_Icc.1 hk).2 hi))
  simp only [this]

lemma depOn_Qs (a N j K : ℕ) : DepOn ((E).D a N) (Qs B a N j K) := by
  intro X X' h
  have h' : ∀ n ≤ N, ∀ i ∈ (E).D a n, X i = X' i := fun n hn i hi =>
    h i ((E).monoK a n N hn hi)
  simp only [Qs, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    exact ⟨n, hn, (Mc_congr (h' n hn)) ▸ h1, (B.dep a n X X' (h' n hn)) ▸ h2⟩
  · rintro ⟨n, hn, h1, h2⟩
    exact ⟨n, hn, (Mc_congr (h' n hn)).symm ▸ h1, (B.dep a n X X' (h' n hn)).symm ▸ h2⟩

lemma Qs_shift (a N j K : ℕ) : Qs B a N j K = (E).T a ⁻¹' Qs B 0 N j K := by
  ext X
  simp only [Qs, Set.mem_preimage, Set.mem_ofPred_eq, (E).Mc_shift a, B.shift a]

lemma measure_Qs (a N j K : ℕ) : mu p (Qs B a N j K) = mu p (Qs B 0 N j K) := by
  rw [Qs_shift]
  exact ((E).mp a).measure_preimage (depOn_Qs B 0 N j K).measurableSet.nullMeasurableSet

lemma one_le_Mc {X : Seq} {i : ℕ} (hi : 1 ≤ i) (hX : X ∈ (E).Ev 0 i) : 1 ≤ (E).Mc 0 i X := by
  unfold Mc
  have hmem : i ∈ Finset.Icc 1 i := Finset.mem_Icc.2 ⟨hi, le_rfl⟩
  calc 1 = (if X ∈ (E).Ev 0 i then 1 else 0) := by simp [hX]
    _ ≤ _ := Finset.single_le_sum (f := fun k => if X ∈ (E).Ev 0 k then 1 else 0)
          (fun k _ => Nat.zero_le _) hmem

lemma depOn_firstc (i K : ℕ) :
    DepOn ((E).D 0 i) ((E).first i ∩ {X | B.c 0 i X ≤ K}) := by
  refine depOn_inter ((E).dep_first i) ?_
  intro X X' h
  simp only [Set.mem_ofPred_eq, B.dep 0 i X X' h]

/-- **`P(Q_N(j+1,K)) ≤ P(Q(1,K)) P(Q_N(j,K))`, iterated.** -/
theorem measure_Qs_le (K : ℕ) : ∀ j N : ℕ, mu p (Qs B 0 N j K) ≤ mu p (Qi B 1 K) ^ j := by
  intro j
  induction j with
  | zero => intro N; simp only [pow_zero]; exact prob_le_one
  | succ j ih =>
    intro N
    have hcover : Qs B 0 N (j + 1) K ⊆
        ⋃ i ∈ Finset.Ico 1 (N + 1), ((E).first i ∩ {X | B.c 0 i X ≤ K}) ∩ Qs B i N j K := by
      rintro X ⟨n, hnN, hMc, hc⟩
      have hex : ∃ k ∈ Finset.Icc 1 n, X ∈ (E).Ev 0 k := by
        by_contra hne
        push Not at hne
        have : (E).Mc 0 n X = 0 := by
          unfold Mc; exact Finset.sum_eq_zero fun k hk => by simp [hne k hk]
        omega
      obtain ⟨k, hk, hXk⟩ := hex
      have hk' := Finset.mem_Icc.1 hk
      rw [(E).Ev_eq_biUnion hk'.1] at hXk
      simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at hXk
      obtain ⟨i, hi, hXi, -⟩ := hXk
      have hin : i ≤ n := by omega
      have hMc' := (E).Mc_le_of_first (n := n) hi.1 hin hXi
      have hsplit := B.split X i (n - i) hi.1 hXi.1
      rw [show i + (n - i) = n by omega] at hsplit
      simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨i, ⟨hi.1, by omega⟩, ⟨hXi, by omega⟩, n - i, by omega, by omega, by omega⟩
    have hdisj : (↑(Finset.Ico 1 (N + 1)) : Set ℕ).PairwiseDisjoint
        (fun i => (E).first i ∩ {X | B.c 0 i X ≤ K}) := by
      intro i hi i' hi' hii'
      have h1 := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi)).1
      have h1' := (Finset.mem_Ico.1 (Finset.mem_coe.1 hi')).1
      rcases lt_or_gt_of_ne hii' with h | h
      · exact ((E).first_disjoint h1 h).mono Set.inter_subset_left Set.inter_subset_left
      · exact (((E).first_disjoint h1' h).mono Set.inter_subset_left Set.inter_subset_left).symm
    have hsub : (⋃ i ∈ Finset.Ico 1 (N + 1), (E).first i ∩ {X | B.c 0 i X ≤ K}) ⊆ Qi B 1 K := by
      intro X hX
      simp only [Set.mem_iUnion, Finset.mem_Ico, exists_prop] at hX
      obtain ⟨i, hi, hXi, hc⟩ := hX
      exact ⟨i, one_le_Mc hi.1 hXi.1, hc⟩
    calc mu p (Qs B 0 N (j + 1) K)
        ≤ mu p (⋃ i ∈ Finset.Ico 1 (N + 1),
            ((E).first i ∩ {X | B.c 0 i X ≤ K}) ∩ Qs B i N j K) := measure_mono hcover
      _ ≤ ∑ i ∈ Finset.Ico 1 (N + 1),
            mu p (((E).first i ∩ {X | B.c 0 i X ≤ K}) ∩ Qs B i N j K) :=
          measure_biUnion_finset_le _ _
      _ = ∑ i ∈ Finset.Ico 1 (N + 1),
            mu p ((E).first i ∩ {X | B.c 0 i X ≤ K}) * mu p (Qs B 0 N j K) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [indep_inter p ((E).disj i N) (depOn_firstc B i K) (depOn_Qs B i N j K),
            measure_Qs]
      _ = (∑ i ∈ Finset.Ico 1 (N + 1), mu p ((E).first i ∩ {X | B.c 0 i X ≤ K})) *
            mu p (Qs B 0 N j K) := (Finset.sum_mul _ _ _).symm
      _ = mu p (⋃ i ∈ Finset.Ico 1 (N + 1), (E).first i ∩ {X | B.c 0 i X ≤ K}) *
            mu p (Qs B 0 N j K) := by
          rw [measure_biUnion_finset hdisj fun i _ =>
            (depOn_firstc B i K).measurableSet]
      _ ≤ mu p (Qi B 1 K) * mu p (Qi B 1 K) ^ j := by
          exact mul_le_mul' (measure_mono hsub) (ih N)
      _ = mu p (Qi B 1 K) ^ (j + 1) := by rw [pow_succ']

lemma Qi_eq_iUnion (j K : ℕ) : Qi B j K = ⋃ N, Qs B 0 N j K := by
  ext X
  simp only [Qi, Qs, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, h1, h2⟩; exact ⟨n, n, le_rfl, h1, h2⟩
  · rintro ⟨N, n, -, h1, h2⟩; exact ⟨n, h1, h2⟩

lemma measurableSet_Qi (j K : ℕ) : MeasurableSet (Qi B j K) := by
  rw [Qi_eq_iUnion]
  exact MeasurableSet.iUnion fun N => (depOn_Qs B 0 N j K).measurableSet

theorem measure_Qi_le (j K : ℕ) : mu p (Qi B j K) ≤ mu p (Qi B 1 K) ^ j := by
  rw [Qi_eq_iUnion]
  have hmono : Monotone fun N => Qs B 0 N j K := by
    intro N N' hNN' X ⟨n, hn, h1, h2⟩
    exact ⟨n, hn.trans hNN', h1, h2⟩
  rw [hmono.measure_iUnion]
  exact iSup_le fun N => measure_Qs_le B K j N

/-- `P(Q(j,K)) ≤ exp(−j·P(Q(1,K)ᶜ))`. -/
theorem measure_Qi_le_exp (j K : ℕ) :
    mu p (Qi B j K) ≤ ENNReal.ofReal (exp (-(j * (mu p (Qi B 1 K)ᶜ).toReal))) := by
  set q := (mu p (Qi B 1 K)ᶜ).toReal
  have hq : (mu p (Qi B 1 K)).toReal = 1 - q := by
    have h := prob_compl_eq_one_sub (μ := mu p) (measurableSet_Qi B 1 K)
    have h2 : mu p (Qi B 1 K) = 1 - mu p (Qi B 1 K)ᶜ := by
      rw [prob_compl_eq_one_sub (measurableSet_Qi B 1 K),
        ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rw [h2, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    have : (mu p (Qi B 1 K)).toReal ≥ 0 := ENNReal.toReal_nonneg
    linarith
  calc mu p (Qi B j K) ≤ mu p (Qi B 1 K) ^ j := measure_Qi_le B j K
    _ = ENNReal.ofReal ((1 - q) ^ j) := by
        rw [← hq, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal]
        exact ENNReal.pow_ne_top (measure_ne_top _ _)
    _ ≤ ENNReal.ofReal (exp (-(j * q))) :=
        ENNReal.ofReal_le_ofReal (GMS.Renewal.one_sub_pow_le_exp hq0 hq1 j)

/-- **Few-renewal estimate in the count variable** (cf. GMS `prop-few-renewal`): if
`P(Q(1,K)ᶜ) ≥ K^{−β+o(1)}` then for `ν > β`, `P(∃ K ≥ m, Q(⌈K^ν⌉, K)) = o^∞(m)`. -/
theorem few_Q (β ν : ℝ) (hν : β < ν)
    (hlow : ∀ ε > 0, ∃ c > 0, ∀ K : ℕ, 1 ≤ K →
      c * (K : ℝ) ^ (-β - ε) ≤ (mu p (Qi B 1 K)ᶜ).toReal)
    (k : ℕ) : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      mu p {X | ∃ K ≥ m, X ∈ Qi B ⌈(K : ℝ) ^ ν⌉₊ K} ≤
        ENNReal.ofReal (C * (m : ℝ) ^ (-(k : ℝ))) := by
  set ε := (ν - β) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set β' := β + ε with hβ'
  have hδ0 : 0 < ν - β' := by rw [hβ', hε]; linarith
  obtain ⟨c, hc, hcP⟩ := hlow ε hε0
  obtain ⟨C, -, hC⟩ := GMS.Renewal.tsum_exp_rpow_le c (ν - β') hc hδ0 k
  refine ⟨C, fun m hm => ?_⟩
  obtain ⟨hsum, hbound⟩ := hC m hm
  have hEi : ∀ K : ℕ, 1 ≤ K →
      mu p (Qi B ⌈(K : ℝ) ^ ν⌉₊ K) ≤ ENNReal.ofReal (exp (-(c * (K : ℝ) ^ (ν - β')))) := by
    intro K hK
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    refine (measure_Qi_le_exp B _ K).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hcq : c * (K : ℝ) ^ (-β') ≤ (mu p (Qi B 1 K)ᶜ).toReal := by
      have := hcP K hK; rwa [show -β - ε = -β' by rw [hβ']; ring] at this
    have hm' : (K : ℝ) ^ ν ≤ (⌈(K : ℝ) ^ ν⌉₊ : ℝ) := Nat.le_ceil _
    calc c * (K : ℝ) ^ (ν - β') = c * (K : ℝ) ^ (-β') * (K : ℝ) ^ ν := by
          rw [Real.rpow_sub hK0, Real.rpow_neg hK0.le]; field_simp
      _ ≤ (mu p (Qi B 1 K)ᶜ).toReal * (⌈(K : ℝ) ^ ν⌉₊ : ℝ) := by
          gcongr
      _ = (⌈(K : ℝ) ^ ν⌉₊ : ℝ) * (mu p (Qi B 1 K)ᶜ).toReal := by ring
  have hsub : {X | ∃ K ≥ m, X ∈ Qi B ⌈(K : ℝ) ^ ν⌉₊ K} ⊆
      ⋃ K : ℕ, (if m ≤ K then Qi B ⌈(K : ℝ) ^ ν⌉₊ K else ∅) := by
    rintro X ⟨K, hK, h⟩
    refine Set.mem_iUnion.mpr ⟨K, ?_⟩
    rw [if_pos hK]; exact h
  calc mu p {X | ∃ K ≥ m, X ∈ Qi B ⌈(K : ℝ) ^ ν⌉₊ K}
      ≤ ∑' K : ℕ, mu p (if m ≤ K then Qi B ⌈(K : ℝ) ^ ν⌉₊ K else ∅) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' K : ℕ, ENNReal.ofReal (if m ≤ K then exp (-(c * (K : ℝ) ^ (ν - β'))) else 0) := by
        refine ENNReal.tsum_le_tsum fun K => ?_
        split_ifs with hK
        · exact hEi K (le_trans hm hK)
        · simp
    _ = ENNReal.ofReal (∑' K : ℕ, if m ≤ K then exp (-(c * (K : ℝ) ^ (ν - β'))) else 0) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun K => by split_ifs <;> positivity) hsum).symm
    _ ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-(k : ℝ))) := ENNReal.ofReal_le_ofReal hbound


/-! ### The two counting functionals -/

lemma window_T (X : Seq) (a : ℕ) (x y : ℤ) :
    window ((E).T a X) x y = window X (x + a) (y + a) := by
  show reduce (Sheffield.segment (fun n => X (n + (a : ℤ))) x y) = _
  rw [segment_shift]; rfl

/-- A burger-free prefix does not interact with what follows (window form). -/
lemma burgers_split {X : Seq} {i : ℕ} (hX : (window X 1 i).burgers = []) (l : ℕ) :
    (window X 1 ((i : ℤ) + l)).burgers = (window X ((i : ℤ) + 1) ((i : ℤ) + l)).burgers := by
  rw [window, Sheffield.Proved.segment_append X 1 i (i + l) (by omega) (by omega),
    reduce_append_noBurgers hX]
  rfl

lemma cB_split {X : Seq} {i : ℕ} (hX : X ∈ (E).Ev 0 i) (l : ℕ) :
    cB (window X 1 ((i : ℤ) + l)) .H = cB (window X ((i : ℤ) + 1) ((i : ℤ) + l)) .H := by
  rw [mem_nb0] at hX
  simp only [cB, burgers_split hX l]

/-- `c a n X = #{k ∈ [1,n] : X(a+1, a+k)` has no hamburgers`}`. -/
def cGf (a n : ℕ) (X : Seq) : ℕ :=
  ∑ k ∈ Finset.range n, if cB (window X ((a : ℤ) + 1) ((a : ℤ) + (k : ℤ) + 1)) .H = 0 then 1 else 0

/-- `c a n X = #{k ∈ [0,n−1] : X(a+1, a+k)` has no hamburgers and `X_{a+k+1} = H-order}`. -/
def cGo (a n : ℕ) (X : Seq) : ℕ :=
  ∑ k ∈ Finset.range n, if cB (window X ((a : ℤ) + 1) ((a : ℤ) + (k : ℤ))) .H = 0 ∧
    X ((a : ℤ) + (k : ℤ) + 1) = .order .H then 1 else 0

/-- Hamburger-free times as a `BCount`. -/
def cG : BCount p where
  c := cGf
  dep a n X X' h := by
    unfold cGf
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [window_congr (X := X) (X' := X') fun i hi => h i (by
      simp only [noBurgerEvents, Finset.mem_Icc] at hi ⊢; omega)]
  shift a n X := by
    unfold cGf
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [window_T]; push_cast
    rw [show (1 : ℤ) + a = a + 1 by ring, show (0 : ℤ) + k + 1 + a = a + k + 1 by ring]
  split X i k hi hX := by
    unfold cGf
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have := cB_split hX (l + 1)
    push_cast at this ⊢
    rw [show (0 : ℤ) + (i + l) + 1 = i + (l + 1) by ring,
      show (i : ℤ) + l + 1 = i + (l + 1) by ring, this]

/-- Hamburger-free times followed by a hamburger order, as a `BCount`. -/
def cGO : BCount p where
  c := cGo
  dep a n X X' h := by
    unfold cGo
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [window_congr (X := X) (X' := X') fun i hi => h i (by
      simp only [noBurgerEvents, Finset.mem_Icc] at hi ⊢; omega)]
    rw [h ((a : ℤ) + k + 1) (by simp only [noBurgerEvents, Finset.mem_Icc]; omega)]
  shift a n X := by
    unfold cGo
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [window_T]
    show _ = (if cB (window X (((0 : ℕ) : ℤ) + 1 + a) (((0 : ℕ) : ℤ) + k + a)) .H = 0 ∧
      X (((0 : ℕ) : ℤ) + k + 1 + a) = .order .H then 1 else 0)
    push_cast
    rw [show (1 : ℤ) + a = a + 1 by ring, show (0 : ℤ) + k + a = a + k by ring,
      show (0 : ℤ) + k + 1 + a = a + k + 1 by ring]
  split X i k hi hX := by
    unfold cGo
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have := cB_split hX l
    push_cast at this ⊢
    simp only [zero_add]
    rw [this]

/-! ### Links with the paper's quantities -/

lemma NOH_eq_cGo (X : Seq) (n : ℕ) : NOH X n = cGo 0 n X := by
  induction n with
  | zero => simp [NOH_zero, cGo]
  | succ n ih =>
    rw [NOH_succ, ih]
    unfold cGo
    rw [Finset.sum_range_succ]
    congr 1
    simp only [NHf, Nat.cast_zero, zero_add]
    by_cases h1 : X ((n : ℤ) + 1) = .order .H <;> by_cases h2 : cB (window X 1 n) .H = 0 <;>
      simp [h1, h2]

lemma cGo_le (X : Seq) (n : ℕ) : cGo 0 n X ≤ 1 + cGf 0 n X := by
  rcases n with _ | n
  · simp [cGo]
  rw [cGo, Finset.sum_range_succ']
  have h1 : ∑ k ∈ Finset.range n,
      (if cB (window X (((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ))) .H = 0 ∧
        X (((0 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) + 1) = .order .H then 1 else 0) ≤ cGf 0 (n + 1) X := by
    rw [cGf, Finset.sum_range_succ]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine Finset.sum_le_sum fun k _ => ?_
    have e : (((0 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) = ((0 : ℕ) : ℤ) + (k : ℤ) + 1 := by push_cast; ring
    rw [e]
    split_ifs with ha hb <;> simp_all
  have h2 : (if cB (window X (((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ))) .H = 0 ∧
      X (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + 1) = .order .H then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  omega

lemma cGf_mono (X : Seq) : Monotone fun n => cGf 0 n X :=
  monotone_nat_of_le_succ fun n => by
    simp only [cGf, Finset.sum_range_succ]; omega

lemma cGf_It (X : Seq) : ∀ k, (k = 0 ∨ 1 ≤ It X k) → cGf 0 (It X k) X = k := by
  intro k
  induction k with
  | zero => intro _; simp [It, cGf]
  | succ k ih =>
    intro hv
    have hv' : 1 ≤ It X (k + 1) := by omega
    obtain ⟨hm, hlt, hz, hnz⟩ := It_succ_spec X k hv'
    set t := It X k
    set t' := It X (k + 1)
    obtain ⟨d, hd⟩ : ∃ d, t' = t + (d + 1) := ⟨t' - t - 1, by omega⟩
    rw [hd, cGf, Finset.sum_range_add, ← cGf, ih hm, Finset.sum_range_succ]
    have hzero : ∀ l ∈ Finset.range d,
        (if cB (window X (((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) + ((t + l : ℕ) : ℤ) + 1)) .H = 0
          then 1 else 0) = 0 := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      have := hnz (t + l + 1) (by omega) (by omega)
      simp only [NHf] at this
      rw [if_neg]
      push_cast at this ⊢
      simpa [add_assoc] using this
    rw [Finset.sum_eq_zero hzero]
    have hlast : cB (window X (((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) + ((t + d : ℕ) : ℤ) + 1)) .H = 0 := by
      have := hz; rw [hd] at this; simp only [NHf] at this
      push_cast at this ⊢; simpa [add_assoc] using this
    rw [if_pos hlast]

lemma cF_le_Mc (X : Seq) (n : ℕ) : cF (window X 1 n) ≤ (E).Mc 0 n X :=
  count_flex_le_Mc p X n

/-! ### The lower bound `P(Q(1,K)ᶜ) ≥ K^{−2μ'+o(1)}` -/

lemma not_mem_Qi_of_RC {C : ℝ} {n K : ℕ} {X : Seq} (hX : X ∈ RCfull C n)
    (hc : ∀ n' ≥ n, K < B.c 0 n' X) : X ∉ Qi B 1 K := by
  rintro ⟨n', h1, h2⟩
  by_cases hn : n ≤ n'
  · have := hc n' hn; omega
  · have : (E).Mc 0 n' X = 0 := by
      unfold Mc
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_Icc.1 hk
      rw [if_neg]
      rw [mem_nb0]
      exact hX.1 k (Finset.mem_Icc.2 ⟨hk'.1, by omega⟩)
    omega

lemma NOH_ge_of_RC {C : ℝ} {n K : ℕ} {X : Seq} (hX : X ∈ RCfull C n)
    (hCK : C * ((K : ℝ) + 2) ≤ √(n : ℝ)) (hC : 0 < C) : K + 2 ≤ NOH X n := by
  have h := hX.2.1 .H
  have : ((K : ℝ) + 2) ≤ C⁻¹ * √(n : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ hC]; linarith
  have h' : ((K + 2 : ℕ) : ℝ) ≤ (NOH X n : ℝ) := by
    push_cast; unfold NOH; linarith
  exact_mod_cast h'

lemma RC_cG {C : ℝ} {n K : ℕ} (hCK : C * ((K : ℝ) + 2) ≤ √(n : ℝ)) (hC : 0 < C) :
    RCfull C n ⊆ (Qi (cG (p := p)) 1 K)ᶜ := by
  intro X hX
  refine not_mem_Qi_of_RC _ hX fun n' hn' => ?_
  have h1 := NOH_ge_of_RC hX hCK hC
  have h2 := cGo_le X n
  have h3 := cGf_mono X hn'
  rw [← NOH_eq_cGo] at h2
  show K < cGf 0 n' X
  simp only at h3
  omega

lemma RC_cGO {C : ℝ} {n K : ℕ} (hCK : C * ((K : ℝ) + 2) ≤ √(n : ℝ)) (hC : 0 < C) :
    RCfull C n ⊆ (Qi (cGO (p := p)) 1 K)ᶜ := by
  intro X hX
  refine not_mem_Qi_of_RC _ hX fun n' hn' => ?_
  have h1 := NOH_ge_of_RC hX hCK hC
  have h3 := NOH_mono X hn'
  show K < cGo 0 n' X
  rw [← NOH_eq_cGo]
  omega

/-- `(A K²)^{−x} = A^{−x} K^{−2x}`. -/
lemma rpow_AK2 {A K x : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) :
    (A * K ^ 2) ^ (-x) = A ^ (-x) * K ^ (-(2 * x)) := by
  rw [Real.mul_rpow hA (by positivity)]
  congr 1
  rw [show K ^ 2 = K ^ ((2 : ℕ) : ℝ) by norm_cast, ← Real.rpow_mul hK]
  congr 1; push_cast; ring

section lower

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The hypothesis of `few_Q`, with `β = 2μ'`, from Lemma `prop-X-asymp'` (GMS). -/
theorem hlow_of_RC (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport)
    (Bm : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (Bm i) P')
    (hind : iIndepFun (fun i ω => fun t => Bm i t ω) P') (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2)
    (hsub : ∀ C : ℝ, 0 < C → ∀ n K : ℕ, C * ((K : ℝ) + 2) ≤ √(n : ℝ) →
      RCfull C n ⊆ (Qi B 1 K)ᶜ) :
    ∀ ε > 0, ∃ c > 0, ∀ K : ℕ, 1 ≤ K →
      c * (K : ℝ) ^ (-(2 * coneMu' p) - ε) ≤ (mu p (Qi B 1 K)ᶜ).toReal := by
  obtain ⟨C₀, hC₀, hfull⟩ := X_asymp'_full Shi Shi2 Sup Bm hB hind p hp0 hp
  intro ε hε
  obtain ⟨c, hc, hev⟩ := hfull C₀ le_rfl (ε / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  set A : ℝ := N₀ + 9 * C₀ ^ 2 + 2
  have hA : 0 < A := by positivity
  set x := coneMu' p + ε / 2
  have hx : 0 ≤ x := by have := coneMu'_nonneg (p := (p : ℝ)); positivity
  refine ⟨c * A ^ (-x), by positivity, fun K hK => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set n : ℕ := N₀ + ⌈C₀ ^ 2 * ((K : ℝ) + 2) ^ 2⌉₊ + 1
  have hnN : N₀ ≤ n := by omega
  have hceil := Nat.le_ceil (C₀ ^ 2 * ((K : ℝ) + 2) ^ 2)
  have hceil' := Nat.ceil_lt_add_one (show 0 ≤ C₀ ^ 2 * ((K : ℝ) + 2) ^ 2 by positivity)
  have hn_cast : (n : ℝ) = N₀ + ⌈C₀ ^ 2 * ((K : ℝ) + 2) ^ 2⌉₊ + 1 := by push_cast [n]; ring
  have hn1 : (C₀ ^ 2 * ((K : ℝ) + 2) ^ 2) ≤ n := by
    rw [hn_cast]; have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _; linarith
  have hsq : C₀ * ((K : ℝ) + 2) ≤ √(n : ℝ) := by
    rw [show C₀ * ((K : ℝ) + 2) = √((C₀ * ((K : ℝ) + 2)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hnA : (n : ℝ) ≤ A * (K : ℝ) ^ 2 := by
    rw [hn_cast]
    have hK2 : ((K : ℝ) + 2) ^ 2 ≤ 9 * (K : ℝ) ^ 2 := by nlinarith
    have h1 : (N₀ : ℝ) ≤ N₀ * (K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    have h2 : C₀ ^ 2 * ((K : ℝ) + 2) ^ 2 ≤ 9 * C₀ ^ 2 * (K : ℝ) ^ 2 := by
      nlinarith [sq_nonneg C₀]
    have h3 : (3 : ℝ) ≤ 2 * (K : ℝ) ^ 2 + 1 := by nlinarith
    simp only [A]
    nlinarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < C₀ ^ 2 * ((K : ℝ) + 2) ^ 2 := by positivity
    linarith
  have hP := hN₀ n hnN
  have hP' : (mu p (RCfull C₀ n)).toReal ≤ (mu p (Qi B 1 K)ᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hsub C₀ hC₀ n K hsq))
  have hpow : (A * (K : ℝ) ^ 2) ^ (-x) ≤ (n : ℝ) ^ (-coneMu' p - ε / 2) := by
    rw [show -coneMu' p - ε / 2 = -x by simp only [x]; ring]
    exact Real.rpow_le_rpow_of_nonpos hn0 hnA (by linarith)
  rw [rpow_AK2 hA.le (Nat.cast_nonneg K)] at hpow
  rw [show -(2 * coneMu' p) - ε = -(2 * x) by simp only [x]; ring]
  calc c * A ^ (-x) * (K : ℝ) ^ (-(2 * x)) = c * (A ^ (-x) * (K : ℝ) ^ (-(2 * x))) := by ring
    _ ≤ c * (n : ℝ) ^ (-coneMu' p - ε / 2) := mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ _ := hP.trans hP'

end lower


/-- `exp(−a n^δ) ≤ C n^{−k}`. -/
lemma exp_rpow_le (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → exp (-(a * (n : ℝ) ^ δ)) ≤ C * (n : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := GMS.Renewal.tsum_exp_rpow_le a δ ha hδ k
  refine ⟨C, hC0, fun n hn => ?_⟩
  obtain ⟨hs, hb⟩ := hC n hn
  have h1 : (if n ≤ n then exp (-(a * (n : ℝ) ^ δ)) else 0) ≤
      ∑' i : ℕ, (if n ≤ i then exp (-(a * (i : ℝ) ^ δ)) else 0) := by
    have := hs.sum_le_tsum {n} (fun i _ => by split_ifs <;> positivity)
    simpa using this
  rw [if_pos le_rfl] at h1
  exact h1.trans hb

section main

/-- **Lemma `prop-few-F-orders`.** For `ν > μ'`,
`P(∃ k ≥ m, N_F(X(1, Ĩ_k^H)) ≥ k^{2ν}) = o^∞_m(m)`. -/
theorem few_F_orders (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (ν : ℝ) (hν : coneMu' p < ν) (k : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      mu p {X | ∃ k' ≥ m, (k' : ℝ) ^ (2 * ν) ≤ cF (window X 1 (It X k'))} ≤
        ENNReal.ofReal (C * (m : ℝ) ^ (-(k : ℝ))) := by
  obtain ⟨Cc⟩ := hSC p hp0 hp
  have hlow := hlow_of_RC (cG (p := p)) Shi Shi2 Sup Cc.B Cc.hB Cc.hind hp0 hp
    (fun C hC n K h => RC_cG h hC)
  obtain ⟨C, hC⟩ := few_Q (cG (p := p)) (2 * coneMu' p) (2 * ν) (by linarith) hlow k
  refine ⟨C, fun m hm => le_trans (measure_mono ?_) (hC m hm)⟩
  rintro X ⟨k', hk', h⟩
  refine ⟨k', hk', It X k', ?_, ?_⟩
  · exact le_trans (Nat.ceil_le.2 h) (cF_le_Mc X _)
  · show cGf 0 (It X k') X ≤ k'
    have hF : 0 < cF (window X 1 (It X k')) := by
      have hk0 : (0 : ℝ) < (k' : ℝ) ^ (2 * ν) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k' by omega)) _
      exact_mod_cast hk0.trans_le h
    have hv : 1 ≤ It X k' := by
      by_contra h0
      have : It X k' = 0 := by omega
      rw [this, window_one_zero'] at hF
      simp [cF, Reduced.empty] at hF
    rw [cGf_It X k' (Or.inr hv)]

/-- **Lemma `prop-few-F-H`, eq. `(eqn-few-F-H)`.** For `ν > μ'`,
`P(∃ n ∈ ℕ, N_{H-ord}(X(1,n)) ≥ m and N_F(X(1,n)) ≥ N_{H-ord}(X(1,n))^{2ν}) = o^∞_m(m)`. -/
theorem few_F_H (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (ν : ℝ) (hν : coneMu' p < ν) (k : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      mu p {X | ∃ n : ℕ, m ≤ cO (window X 1 n) .H ∧
          ((cO (window X 1 n) .H : ℕ) : ℝ) ^ (2 * ν) ≤ cF (window X 1 n)} ≤
        ENNReal.ofReal (C * (m : ℝ) ^ (-(k : ℝ))) := by
  obtain ⟨Cc⟩ := hSC p hp0 hp
  have hlow := hlow_of_RC (cGO (p := p)) Shi Shi2 Sup Cc.B Cc.hB Cc.hind hp0 hp
    (fun C hC n K h => RC_cGO h hC)
  obtain ⟨C, hC⟩ := few_Q (cGO (p := p)) (2 * coneMu' p) (2 * ν) (by linarith) hlow k
  refine ⟨C, fun m hm => le_trans (measure_mono ?_) (hC m hm)⟩
  rintro X ⟨n, hn, h⟩
  refine ⟨NOH X n, hn, n, ?_, ?_⟩
  · refine le_trans ?_ (cF_le_Mc X n)
    exact Nat.ceil_le.2 h
  · show cGo 0 n X ≤ NOH X n
    rw [NOH_eq_cGo]

/-- **Lemma `prop-few-F-H`, eq. `(eqn-few-F-H')`.** For `ν > μ'` and `η > 0`,
`P(∃ j ∈ [1,n], N_F(X(−j,−1)) ≥ N_{H-ord}(X(−j,−1))^{2ν} ∨ n^η) = o^∞_n(n)`. -/
theorem few_F_H' (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (ν : ℝ) (hν : coneMu' p < ν)
    (η : ℝ) (hη : 0 < η) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ j ∈ Finset.Icc 1 n,
          max (((cO (window X (-(j : ℤ)) (-1)) .H : ℕ) : ℝ) ^ (2 * ν)) ((n : ℝ) ^ η) ≤
            cF (window X (-(j : ℤ)) (-1))} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := by
  -- the two pieces
  obtain ⟨KA, hKA⟩ := exists_nat_ge (2 * ((k : ℝ) + 1) / η)
  obtain ⟨CA, hCA⟩ := few_F_H Shi Shi2 Sup hSC hp0 hp ν hν KA
  obtain ⟨Cc⟩ := hSC p hp0 hp
  have hlow := hlow_of_RC (cGO (p := p)) Shi Shi2 Sup Cc.B Cc.hB Cc.hind hp0 hp
    (fun C hC n K h => RC_cGO h hC)
  have hμ2 : 2 * coneMu' p < 1 := by linarith [KR.coneMu'_lt_half hp0 hp]
  set ε := (1 - 2 * coneMu' p) / 2 with hεd
  have hε : 0 < ε := by rw [hεd]; linarith
  obtain ⟨c, hc, hcq⟩ := hlow ε hε
  obtain ⟨CB, hCB0, hCB⟩ := exp_rpow_le (c / 2) (η / 2) (by positivity) (by positivity) (k + 1)
  set CA' := max CA 0
  refine ⟨CA' + CB, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m₀ : ℕ := ⌈(n : ℝ) ^ (η / 2)⌉₊
  have hnh1 : (1 : ℝ) ≤ (n : ℝ) ^ (η / 2) := Real.one_le_rpow hn1 (by positivity)
  have hm₀ge : (n : ℝ) ^ (η / 2) ≤ m₀ := Nat.le_ceil _
  have hm₀1 : 1 ≤ m₀ := by
    have : (1 : ℝ) ≤ m₀ := hnh1.trans hm₀ge
    exact_mod_cast this
  have hm₀le : (m₀ : ℝ) ≤ 2 * (n : ℝ) ^ (η / 2) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (η / 2) by positivity)
    linarith
  set A : Set Seq := {X | ∃ t : ℕ, m₀ ≤ cO (window X 1 t) .H ∧
          ((cO (window X 1 t) .H : ℕ) : ℝ) ^ (2 * ν) ≤ cF (window X 1 t)}
  set Bq : Set Seq := Qi (cGO (p := p)) ⌈(n : ℝ) ^ η⌉₊ m₀
  -- bound for `A`
  have hA : mu p A ≤ ENNReal.ofReal (CA' * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
    refine (hCA m₀ hm₀1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hm₀0 : (0 : ℝ) < m₀ := by exact_mod_cast hm₀1
    have h1 : (m₀ : ℝ) ^ (-(KA : ℝ)) ≤ ((n : ℝ) ^ (η / 2)) ^ (-(KA : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hm₀ge (by simp)
    have h2 : ((n : ℝ) ^ (η / 2)) ^ (-(KA : ℝ)) ≤ (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_mul hn0.le]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [div_le_iff₀ hη] at hKA
      push_cast; nlinarith
    calc CA * (m₀ : ℝ) ^ (-(KA : ℝ)) ≤ CA' * (m₀ : ℝ) ^ (-(KA : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ CA' * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (le_max_right _ _)
  -- bound for `B`
  have hBq : mu p Bq ≤ ENNReal.ofReal (CB * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
    refine (measure_Qi_le_exp _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ (hCB n hn)
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hq := hcq m₀ hm₀1
    have hm₀0 : (0 : ℝ) < m₀ := by exact_mod_cast hm₀1
    have hm1 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀1
    have hpow : (m₀ : ℝ) ^ (-(1 : ℝ)) ≤ (m₀ : ℝ) ^ (-(2 * coneMu' p) - ε) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by rw [hεd]; linarith)
    rw [Real.rpow_neg_one] at hpow
    have hq' : c * (m₀ : ℝ)⁻¹ ≤ (mu p (Qi (cGO (p := p)) 1 m₀)ᶜ).toReal :=
      le_trans (mul_le_mul_of_nonneg_left hpow hc.le) hq
    have hj : (n : ℝ) ^ η ≤ (⌈(n : ℝ) ^ η⌉₊ : ℝ) := Nat.le_ceil _
    have hsplit : (n : ℝ) ^ η = (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) := by
      rw [← Real.rpow_add hn0]; ring_nf
    have hinv : (2 * (n : ℝ) ^ (η / 2))⁻¹ ≤ (m₀ : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hm₀0]; exact hm₀le
    calc c / 2 * (n : ℝ) ^ (η / 2)
        = (n : ℝ) ^ η * (c * (2 * (n : ℝ) ^ (η / 2))⁻¹) := by
          rw [hsplit]; field_simp
      _ ≤ (⌈(n : ℝ) ^ η⌉₊ : ℝ) * (mu p (Qi (cGO (p := p)) 1 m₀)ᶜ).toReal := by
          refine mul_le_mul hj ?_ (by positivity) (by positivity)
          exact le_trans (mul_le_mul_of_nonneg_left hinv hc.le) hq'
  -- per-`j` bound
  have hj : ∀ j ∈ Finset.Icc 1 n,
      mu p {X | max (((cO (window X (-(j : ℤ)) (-1)) .H : ℕ) : ℝ) ^ (2 * ν)) ((n : ℝ) ^ η) ≤
            cF (window X (-(j : ℤ)) (-1))} ≤
        ENNReal.ofReal ((CA' + CB) * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
    intro j _
    rw [measure_window_back p
      (fun r => max (((cO r .H : ℕ) : ℝ) ^ (2 * ν)) ((n : ℝ) ^ η) ≤ cF r) j]
    have hsub : {X : Seq | max (((cO (window X 1 j) .H : ℕ) : ℝ) ^ (2 * ν)) ((n : ℝ) ^ η) ≤
        cF (window X 1 j)} ⊆ A ∪ Bq := by
      intro X hX
      simp only [Set.mem_ofPred_eq, max_le_iff] at hX
      by_cases hm : m₀ ≤ cO (window X 1 j) .H
      · exact Or.inl ⟨j, hm, hX.1⟩
      · right
        refine ⟨j, ?_, ?_⟩
        · exact le_trans (Nat.ceil_le.2 hX.2) (cF_le_Mc X j)
        · show cGo 0 j X ≤ m₀
          rw [← NOH_eq_cGo]; unfold NOH; omega
    calc _ ≤ mu p (A ∪ Bq) := measure_mono hsub
      _ ≤ mu p A + mu p Bq := measure_union_le _ _
      _ ≤ ENNReal.ofReal (CA' * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) +
            ENNReal.ofReal (CB * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := add_le_add hA hBq
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hsub : {X | ∃ j ∈ Finset.Icc 1 n,
          max (((cO (window X (-(j : ℤ)) (-1)) .H : ℕ) : ℝ) ^ (2 * ν)) ((n : ℝ) ^ η) ≤
            cF (window X (-(j : ℤ)) (-1))} ⊆
      ⋃ j ∈ Finset.Icc 1 n, {X | max (((cO (window X (-(j : ℤ)) (-1)) .H : ℕ) : ℝ) ^ (2 * ν))
          ((n : ℝ) ^ η) ≤ cF (window X (-(j : ℤ)) (-1))} := by
    rintro X ⟨j, hj, h⟩
    exact Set.mem_biUnion hj h
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.Icc 1 n, _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 n,
          ENNReal.ofReal ((CA' + CB) * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := Finset.sum_le_sum hj
    _ = ENNReal.ofReal ((n : ℝ) * ((CA' + CB) * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n + 1 - 1 = n by omega,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal ((CA' + CB) * (n : ℝ) ^ (-(k : ℝ))) := by
        congr 1
        have : (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = (n : ℝ) ^ (-(k : ℝ)) * (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; push_cast; ring_nf
        rw [this]; field_simp

end main

end FewFH

/-! ## Lemma `prop-no-tube` -/

namespace NoTube

variable {p : unitInterval}

/-- `d_b(x) = N_b(x) − N_{b-order}(x)` (`d` for `b = H`, `d*` for `b = C`). -/
def dX (r : Reduced) (b : Burger) : ℝ := (cB r b : ℝ) - cO r b

/-- The event `G_n(r)` of Lemma `prop-no-tube`. -/
def Tube (n : ℕ) (r : ℝ) : Set Seq :=
  {X | ∀ j ∈ Finset.Icc 1 n,
    min |dX (window X (-(j : ℤ)) (-1)) .H| |dX (window X (-(j : ℤ)) (-1)) .C| ≤ r}

/-- One-sided corrected values: `d_b` (for `σ = true`) and `N_F − d_b` (for `σ = false`). -/
def Ev (σ : Bool) (r : Reduced) (b : Burger) : ℝ := if σ then dX r b else (cF r : ℝ) - dX r b

/-- The block event: within `s²` steps (reading backward), the walk reaches each of the four
quadrants `{σ d ≥ 4s+2, τ d* ≥ 4s+2}` (up to the `F`-correction). -/
def Blk0 (s : ℕ) : Set Seq :=
  {X | ∀ σ τ : Bool, ∃ j ∈ Finset.Icc 1 (s ^ 2),
    (4 * s + 2 : ℝ) ≤ Ev σ (window X (-(j : ℤ)) (-1)) .H ∧
      (4 * s + 2 : ℝ) ≤ Ev τ (window X (-(j : ℤ)) (-1)) .C}

/-- The block event for the block `[−a−s², −a−1]`. -/
def Blk (s a : ℕ) : Set Seq := {X | (fun m : ℤ => X (m + (-(a : ℤ)))) ∈ Blk0 s}

/-- No more than `s` flexible orders in `X(−a,−1)`, `a ∈ [1,n]`. -/
def Fgood (n s : ℕ) : Set Seq := {X | ∀ a ∈ Finset.Icc 1 n, cF (window X (-(a : ℤ)) (-1)) ≤ s}

/-! ### Deterministic facts -/

lemma abs_dB_neg_one {X : Seq} (b : Burger) : |(dB X b (-1) : ℝ)| ≤ 1 := by
  have h := Sheffield.Proved.IS.walk_succ (fun i => val b (Y X i)) (-1)
  have h0 : dB X b 0 = 0 := by simp [dB, walk]
  simp only [dB] at h h0
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, h0] at h
  have e' : dB X b (-1) = -val b (Y X 0) := by
    simp only [dB]; linarith
  have e : (dB X b (-1) : ℝ) = -(val b (Y X 0) : ℝ) := by
    rw [e']; push_cast; ring
  rw [e, abs_neg]; exact abs_val_le b _

/-- Sandwich for backward windows: `d_b − N_F ≤ Δ_b ≤ d_b`, `Δ_b = D_b(−1−a) ... `. -/
lemma seg_bounds {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (a k : ℕ) :
    dX (window X (-((a + k : ℕ) : ℤ)) (-(a : ℤ) - 1)) b -
        cF (window X (-((a + k : ℕ) : ℤ)) (-(a : ℤ) - 1)) ≤
      dB X b (-(a : ℤ) - 1) - dB X b (-((a + k : ℕ) : ℤ) - 1) ∧
    (dB X b (-(a : ℤ) - 1) - dB X b (-((a + k : ℕ) : ℤ) - 1) : ℝ) ≤
      dX (window X (-((a + k : ℕ) : ℤ)) (-(a : ℤ) - 1)) b := by
  have h := AO.dB_seg_bounds hX b (-((a + k : ℕ) : ℤ)) k
  rw [show -((a + k : ℕ) : ℤ) + k - 1 = -(a : ℤ) - 1 by push_cast; ring] at h
  exact h

lemma cF_mono_left (X : Seq) {a j : ℕ} :
    cF (window X (-((a + j : ℕ) : ℤ)) (-(a : ℤ) - 1)) ≤ cF (window X (-((a + j : ℕ) : ℤ)) (-1)) := by
  have hp := AO.orders_prefix_gen X (a := -((a + j : ℕ) : ℤ)) (k := -(a : ℤ) - 1) (k' := -1)
    (by push_cast; omega) (by omega)
  exact hp.sublist.count_le _

/-- Per-coordinate arithmetic of the exit argument. -/
lemma coord_arith {s dv Dv cv du Du cu dw Dw cw : ℝ} (hcv : cv ≤ s) (hcu : cu ≤ s)
    (hcw : cw ≤ s) (hv1 : dv - cv ≤ Dv) (hv2 : Dv ≤ dv) (hu1 : du - cu ≤ Du) (hu2 : Du ≤ du)
    (hw1 : dw - cw ≤ Dw) (hw2 : Dw ≤ dw) (hDw : Dw = Du + Dv)
    (hE : 4 * s + 2 ≤ (if 0 ≤ dv then du else cu - du)) : s < |dw| := by
  split_ifs at hE with h
  · have : s < dw := by linarith
    exact lt_of_lt_of_le this (le_abs_self _)
  · have : dw < -s := by linarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs dw)

lemma Ev_decide (P : Prop) (r : Reduced) (b : Burger) :
    Ev (decide P) r b = if P then dX r b else (cF r : ℝ) - dX r b := by
  by_cases h : P <;> simp [Ev, h]

lemma window_shift_neg (X : Seq) (a : ℕ) (x y : ℤ) :
    window (fun m : ℤ => X (m + (-(a : ℤ)))) x y = window X (x - a) (y - a) := by
  show reduce (Sheffield.segment (fun m : ℤ => X (m + (-(a : ℤ)))) x y) = _
  rw [segment_shift, ← sub_eq_add_neg, ← sub_eq_add_neg]; rfl

/-- **The exit argument** (`eqn-sup-and-F-contain`, corrected): on `G_n(r) ∩ F_n`, no block
event occurs. -/
theorem not_Blk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {n s K : ℕ} {r : ℝ} (hrs : r ≤ s)
    (hKn : K * s ^ 2 ≤ n) (hT : X ∈ Tube n r) (hF : X ∈ Fgood n s) {k : ℕ} (hk : k < K) :
    X ∉ Blk s (k * s ^ 2) := by
  intro hB
  set a := k * s ^ 2 with ha
  set v := window X (-(a : ℤ)) (-1)
  obtain ⟨j, hj, hEH, hEC⟩ := hB (decide (0 ≤ dX v .H)) (decide (0 ≤ dX v .C))
  have hj' := Finset.mem_Icc.1 hj
  rw [window_shift_neg] at hEH hEC
  have hak : a + j ≤ n := by
    have : a + j ≤ (k + 1) * s ^ 2 := by rw [ha]; nlinarith
    exact this.trans ((Nat.mul_le_mul_right _ (by omega)).trans hKn)
  have hu : window X (-(j : ℤ) - a) (-1 - a) = window X (-((a + j : ℕ) : ℤ)) (-(a : ℤ) - 1) := by
    congr 1 <;> push_cast <;> ring
  rw [hu] at hEH hEC
  set u := window X (-((a + j : ℕ) : ℤ)) (-(a : ℤ) - 1)
  set w := window X (-((a + j : ℕ) : ℤ)) (-1)
  -- flexible order bounds
  have hcv : (cF v : ℝ) ≤ s := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · have : v = Reduced.empty := by
        simp only [v, h0, Nat.cast_zero, neg_zero]; exact window_empty X (by norm_num)
      rw [this]; simp [cF, Reduced.empty]
    · exact_mod_cast hF a (Finset.mem_Icc.2 ⟨h0, by omega⟩)
  have hcw : (cF w : ℝ) ≤ s := by
    exact_mod_cast hF (a + j) (Finset.mem_Icc.2 ⟨by omega, hak⟩)
  have hcu : (cF u : ℝ) ≤ s := le_trans (by exact_mod_cast cF_mono_left X) hcw
  -- sandwiches
  have hv := fun b => seg_bounds hX b 0 a
  have huu := fun b => seg_bounds hX b a j
  have hww := fun b => seg_bounds hX b 0 (a + j)
  simp only [Nat.cast_zero, neg_zero, zero_sub, zero_add] at hv hww
  have key : ∀ b : Burger, 4 * (s : ℝ) + 2 ≤
      (if 0 ≤ dX v b then dX u b else (cF u : ℝ) - dX u b) → (s : ℝ) < |dX w b| := by
    intro b hE
    have h1 := hv b
    have h2 := huu b
    have h3 := hww b
    refine coord_arith hcv hcu hcw h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 ?_ hE
    ring
  have kH := key .H (by rw [← Ev_decide]; exact hEH)
  have kC := key .C (by rw [← Ev_decide]; exact hEC)
  have := hT (a + j) (Finset.mem_Icc.2 ⟨by omega, hak⟩)
  have hmin : (s : ℝ) < min |dX w .H| |dX w .C| := lt_min kH kC
  linarith


/-! ### The target path visiting the four quadrants -/

/-- `clamp y = max(−1, min(1, y))`. -/
def clampQ (y : ℝ) : ℝ := max (-1) (min 1 y)

lemma clampQ_of_ge {y : ℝ} (h : 1 ≤ y) : clampQ y = 1 := by
  unfold clampQ; rw [min_eq_left h]; norm_num

lemma clampQ_of_le {y : ℝ} (h : y ≤ -1) : clampQ y = -1 := by
  unfold clampQ; rw [min_eq_right (by linarith)]; exact max_eq_left h

/-- First coordinate profile: `+1` on `[1/5, 1/2]`, `−1` on `[3/5, ∞)`. -/
def uQ (x : ℝ) : ℝ := clampQ (min (5 * x) (11 - 20 * x))

/-- Second coordinate profile: `+1` on `[1/5, 3/10] ∪ [4/5, 9/10]`, `−1` on `[2/5, 7/10]`. -/
def vQ (x : ℝ) : ℝ := clampQ (min (5 * x) (20 * |x - 11 / 20| - 4))

lemma continuous_clampQ : Continuous clampQ :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The target path on `[−1, 1]`. -/
def fQ : C(Set.Icc (-1 : ℝ) 1, ℝ × ℝ) :=
  ⟨fun t => (10 * uQ (-min (t : ℝ) 0), 10 * vQ (-min (t : ℝ) 0)), by
    have hm : Continuous fun t : Set.Icc (-1 : ℝ) 1 => -min (t : ℝ) 0 :=
      (continuous_subtype_val.min continuous_const).neg
    refine Continuous.prodMk ?_ ?_
    · exact continuous_const.mul (continuous_clampQ.comp
        (((continuous_const.mul hm)).min (continuous_const.sub (continuous_const.mul hm))))
    · exact continuous_const.mul (continuous_clampQ.comp
        (((continuous_const.mul hm)).min
          (((continuous_const.mul ((hm.sub continuous_const).abs))).sub continuous_const)))⟩

lemma fQ_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) : fQ ⟨0, h0⟩ = 0 := by
  have h1 : uQ 0 = 0 := by
    unfold uQ clampQ; norm_num
  have h2 : vQ 0 = 0 := by
    unfold vQ clampQ; rw [abs_of_neg (by norm_num)]; norm_num
  simp only [fQ, ContinuousMap.coe_mk, min_self, neg_zero, h1, h2, mul_zero]
  rfl

/-- Profile values on the four plateaus. -/
lemma plateau (σ τ : Bool) : ∃ c : ℝ, 1 / 5 ≤ c ∧ c ≤ 4 / 5 ∧ ∀ x, c ≤ x → x ≤ c + 1 / 10 →
    uQ x = (if σ then -1 else 1) ∧ vQ x = (if τ then -1 else 1) := by
  cases σ <;> cases τ
  · refine ⟨1 / 5, by norm_num, by norm_num, fun x h1 h2 => ⟨?_, ?_⟩⟩
    · simp only [uQ, Bool.false_eq_true, if_false]
      exact clampQ_of_ge (le_min (by linarith) (by linarith))
    · simp only [vQ, Bool.false_eq_true, if_false]
      refine clampQ_of_ge (le_min (by linarith) ?_)
      rw [abs_of_neg (by linarith)]; linarith
  · refine ⟨2 / 5, by norm_num, by norm_num, fun x h1 h2 => ⟨?_, ?_⟩⟩
    · simp only [uQ, Bool.false_eq_true, if_false]
      exact clampQ_of_ge (le_min (by linarith) (by linarith))
    · simp only [vQ, if_true]
      refine clampQ_of_le ((min_le_right _ _).trans ?_)
      rw [abs_of_neg (by linarith)]; linarith
  · refine ⟨4 / 5, by norm_num, le_rfl, fun x h1 h2 => ⟨?_, ?_⟩⟩
    · simp only [uQ, if_true]
      exact clampQ_of_le ((min_le_right _ _).trans (by linarith))
    · simp only [vQ, Bool.false_eq_true, if_false]
      refine clampQ_of_ge (le_min (by linarith) ?_)
      rw [abs_of_pos (by linarith)]; linarith
  · refine ⟨3 / 5, by norm_num, by norm_num, fun x h1 h2 => ⟨?_, ?_⟩⟩
    · simp only [uQ, if_true]
      exact clampQ_of_le ((min_le_right _ _).trans (by linarith))
    · simp only [vQ, if_true]
      refine clampQ_of_le ((min_le_right _ _).trans ?_)
      have : |x - 11 / 20| ≤ 3 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith

/-- A lattice time in each plateau. -/
lemma lattice_pt {s : ℕ} (hs : 4 ≤ s) {c : ℝ} (hc1 : 1 / 5 ≤ c) (hc2 : c ≤ 4 / 5) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ s ^ 2 ∧ c ≤ ((k : ℝ) + 1) / (s : ℝ) ^ 2 ∧
      ((k : ℝ) + 1) / (s : ℝ) ^ 2 ≤ c + 1 / 10 := by
  have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hs2 : (16 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
  set N := ⌈c * (s : ℝ) ^ 2⌉₊
  have hN1 := Nat.le_ceil (c * (s : ℝ) ^ 2)
  have hN2 := Nat.ceil_lt_add_one (show 0 ≤ c * (s : ℝ) ^ 2 by positivity)
  have hN3 : (3 : ℝ) < N := by nlinarith
  have hN3' : 3 < N := by exact_mod_cast hN3
  refine ⟨N - 1, by omega, ?_, ?_, ?_⟩
  · have : (N : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
    have : N ≤ s ^ 2 := by exact_mod_cast this
    omega
  · rw [le_div_iff₀ hpos]
    have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact hN1
  · rw [div_le_iff₀ hpos]
    have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; nlinarith

/-- One coordinate of the tube argument. -/
lemma coord_good {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {s k : ℕ} (hs : 1 ≤ s) (b : Burger)
    (σ : Bool) {w : ℝ} (hw : w = if σ then -1 else 1)
    (hclose : |(dB X b (-1 - (k : ℤ)) : ℝ) / s - 10 * w| < 1) :
    (4 * s + 2 : ℝ) ≤ Ev σ (window X (-(k : ℤ)) (-1)) b := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hb := seg_bounds hX b 0 k
  simp only [Nat.cast_zero, neg_zero, zero_sub, zero_add] at hb
  rw [show -(k : ℤ) - 1 = -1 - k by ring] at hb
  have h1 := abs_dB_neg_one (X := X) b
  have h2 : |(dB X b (-1 - (k : ℤ)) : ℝ) - 10 * w * s| < s := by
    have : (dB X b (-1 - (k : ℤ)) : ℝ) - 10 * w * s =
        s * ((dB X b (-1 - (k : ℤ)) : ℝ) / s - 10 * w) := by field_simp
    rw [this, abs_mul, abs_of_pos hs0]
    nlinarith
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  cases σ
  · simp only [Ev, Bool.false_eq_true, if_false] at hw ⊢
    rw [hw] at h2a h2b
    push_cast at hb
    linarith [hb.1]
  · simp only [Ev, if_true] at hw ⊢
    rw [hw] at h2a h2b
    push_cast at hb
    linarith [hb.2]

/-- **Closeness to `fQ` forces the block event.** -/
theorem blk_of_close {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {s : ℕ} (hs : 4 ≤ s)
    (h : dist (ZnPath (s ^ 2) X 1) fQ < 1) : X ∈ Blk0 s := by
  intro σ τ
  have hs1 : 1 ≤ s := by omega
  obtain ⟨c, hc1, hc2, hpl⟩ := plateau σ τ
  obtain ⟨k, hk1, hks, hkc1, hkc2⟩ := lattice_pt hs hc1 hc2
  obtain ⟨hu, hv⟩ := hpl _ hkc1 hkc2
  have hpos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
  have hmem : (((-1 - (k : ℤ) : ℤ)) : ℝ) / (s : ℝ) ^ 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have hk' : ((k : ℝ) + 1) / (s : ℝ) ^ 2 ≤ 1 := by linarith
    have hk0 : 0 ≤ ((k : ℝ) + 1) / (s : ℝ) ^ 2 := by positivity
    have e : (((-1 - (k : ℤ) : ℤ)) : ℝ) / (s : ℝ) ^ 2 = -(((k : ℝ) + 1) / (s : ℝ) ^ 2) := by
      push_cast; ring
    rw [e]
    exact ⟨by linarith, by linarith⟩
  have hx : -min ((((-1 - (k : ℤ) : ℤ)) : ℝ) / (s : ℝ) ^ 2) 0 = ((k : ℝ) + 1) / (s : ℝ) ^ 2 := by
    rw [min_eq_left (div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) hpos.le)]
    push_cast; ring
  refine ⟨k, Finset.mem_Icc.2 ⟨hk1, hks⟩, ?_, ?_⟩
  · have hl := lattice_close hs1 hX h (-1 - (k : ℤ)) hmem .H
    simp only [crd, fQ, ContinuousMap.coe_mk] at hl
    rw [hx, hu] at hl
    exact coord_good hX hs1 .H σ rfl hl
  · have hl := lattice_close hs1 hX h (-1 - (k : ℤ)) hmem .C
    simp only [crd, fQ, ContinuousMap.coe_mk] at hl
    rw [hx, hv] at hl
    exact coord_good hX hs1 .C τ rfl hl


/-! ### Independence of the blocks -/

lemma depOn_Blk0 (s : ℕ) : DepOn (Finset.Icc (-((s ^ 2 : ℕ) : ℤ)) (-1)) (Blk0 s) := by
  intro X X' h
  have hw : ∀ j ∈ Finset.Icc 1 (s ^ 2), window X (-(j : ℤ)) (-1) = window X' (-(j : ℤ)) (-1) :=
    fun j hj => window_congr fun i hi => h i (by
      have := Finset.mem_Icc.1 hj
      simp only [Finset.mem_Icc] at hi ⊢; omega)
  simp only [Blk0, Set.mem_ofPred_eq]
  constructor
  · intro H σ τ
    obtain ⟨j, hj, h1, h2⟩ := H σ τ
    exact ⟨j, hj, hw j hj ▸ h1, hw j hj ▸ h2⟩
  · intro H σ τ
    obtain ⟨j, hj, h1, h2⟩ := H σ τ
    exact ⟨j, hj, (hw j hj).symm ▸ h1, (hw j hj).symm ▸ h2⟩

lemma depOn_Blk (s a : ℕ) :
    DepOn (Finset.Icc (-((s ^ 2 : ℕ) : ℤ) + -(a : ℤ)) (-1 + -(a : ℤ))) (Blk s a) :=
  XA.depOn_translate (depOn_Blk0 s)

lemma measure_Blk_compl (s a : ℕ) : mu p (Blk s a)ᶜ = mu p (Blk0 s)ᶜ := by
  have : (Blk s a)ᶜ = (fun (X : Seq) (m : ℤ) => X (m + (-(a : ℤ)))) ⁻¹' (Blk0 s)ᶜ := rfl
  rw [this]
  exact (mp_translate p (-(a : ℤ))).measure_preimage
    (depOn_Blk0 s).measurableSet.compl.nullMeasurableSet

/-- No block event in the first `K` blocks. -/
def Inone (s K : ℕ) : Set Seq := ⋂ k ∈ Finset.range K, (Blk s (k * s ^ 2))ᶜ

lemma Inone_succ (s K : ℕ) : Inone s (K + 1) = (Blk s (K * s ^ 2))ᶜ ∩ Inone s K := by
  simp only [Inone, Finset.range_add_one, Finset.set_biInter_insert]

lemma depOn_Inone (s K : ℕ) : DepOn (Finset.Icc (-((K * s ^ 2 : ℕ) : ℤ)) (-1)) (Inone s K) := by
  induction K with
  | zero =>
    intro X X' _
    simp [Inone]
  | succ K ih =>
    rw [Inone_succ]
    refine depOn_inter (depOn_mono (depOn_compl (depOn_Blk s _)) ?_) (depOn_mono ih ?_)
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      push_cast at hx ⊢
      constructor <;> nlinarith [hx.1, hx.2, sq_nonneg (s : ℤ)]
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      push_cast at hx ⊢
      constructor <;> nlinarith [hx.1, hx.2, sq_nonneg (s : ℤ)]

theorem measure_Inone (s K : ℕ) : mu p (Inone s K) = (mu p (Blk0 s)ᶜ) ^ K := by
  induction K with
  | zero => simp [Inone]
  | succ K ih =>
    rw [Inone_succ]
    have hdisj : Disjoint (Finset.Icc (-((s ^ 2 : ℕ) : ℤ) + -((K * s ^ 2 : ℕ) : ℤ))
        (-1 + -((K * s ^ 2 : ℕ) : ℤ))) (Finset.Icc (-((K * s ^ 2 : ℕ) : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_Icc] at hx hx'
      omega
    rw [indep_inter p hdisj (depOn_compl (depOn_Blk s _)) (depOn_Inone s K),
      measure_Blk_compl, ih, pow_succ']

/-! ### The block estimate (Sheffield's Theorem 2.5 and the support theorem) -/

theorem blk_pos (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ q : ℝ, 0 < q ∧ ∃ s₀ : ℕ, 4 ≤ s₀ ∧ ∀ s ≥ s₀, q ≤ (mu p (Blk0 s)).toReal := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, hev⟩ := tube_pos Sup hSC hp0 hp (T := 1) one_pos fQ h0 (fQ_zero h0) one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨c, hc, max N 4, le_max_right _ _, fun s hs => ?_⟩
  have hs4 : 4 ≤ s := le_trans (le_max_right _ _) hs
  have hsN : N ≤ s ^ 2 := by
    have : N ≤ s := le_trans (le_max_left _ _) hs
    nlinarith
  refine (hN _ hsN).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [ae_noflex p] with X hX hd
  exact blk_of_close hX hs4 hd

/-! ### Few flexible orders in the backward words -/

lemma Mc_le (X : Seq) (a : ℕ) : (noBurgerEvents p).Mc 0 a X ≤ a := by
  unfold Mc
  calc _ ≤ ∑ k ∈ Finset.Icc 1 a, 1 := Finset.sum_le_sum fun k _ => by split_ifs <;> omega
    _ = a := by simp

lemma cF_le_self (q : unitInterval) (X : Seq) (a : ℕ) : cF (window X 1 a) ≤ a :=
  (count_flex_le_Mc q X a).trans (Mc_le (p := q) X a)

section fgood

theorem Fgood_bound (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (hSC : Imported.SheffieldCoupling) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {ν₁ : ℝ} (hν₁ : coneMu' p < ν₁) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p (Fgood n ⌈(n : ℝ) ^ ν₁⌉₊)ᶜ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := by
  have hν0 : 0 < ν₁ := lt_of_le_of_lt coneMu'_nonneg hν₁
  obtain ⟨K', hK'⟩ := exists_nat_ge (((k : ℝ) + 1) / ν₁)
  obtain ⟨Cc⟩ := hSC p hp0 hp
  obtain ⟨C₁, hC₁⟩ := few_F_of_shimura Shi Shi2 Cc.B Cc.hB Cc.hind p hp0 hp ν₁ hν₁ K'
  set C := max C₁ 0
  refine ⟨C, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set m₁ := ⌈(n : ℝ) ^ ν₁⌉₊
  have hnm : (n : ℝ) ^ ν₁ ≤ m₁ := Nat.le_ceil _
  have hnp1 : (1 : ℝ) ≤ (n : ℝ) ^ ν₁ := Real.one_le_rpow hn1 hν0.le
  have hm1 : 1 ≤ m₁ := by exact_mod_cast hnp1.trans hnm
  have hper : ∀ a ∈ Finset.Icc 1 n, mu p {X | m₁ < cF (window X (-(a : ℤ)) (-1))} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) := by
    intro a ha
    have ha' := Finset.mem_Icc.1 ha
    rw [measure_window_back p (fun r => m₁ < cF r) a]
    have hsub : {X : Seq | m₁ < cF (window X 1 a)} ⊆
        {X | ∃ i ≥ m₁, (i : ℝ) ^ ν₁ ≤ (window X 1 i).orders.count .flex} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX
      refine ⟨a, by have := cF_le_self p X a; omega, ?_⟩
      have h1 : (a : ℝ) ^ ν₁ ≤ (n : ℝ) ^ ν₁ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ha'.2) hν0.le
      have h2 : (m₁ : ℝ) < cF (window X 1 a) := by exact_mod_cast hX
      show (a : ℝ) ^ ν₁ ≤ (cF (window X 1 a) : ℝ)
      linarith
    refine (measure_mono hsub).trans ((hC₁ m₁ hm1).trans (ENNReal.ofReal_le_ofReal ?_))
    have hm0 : (0 : ℝ) < m₁ := by exact_mod_cast hm1
    have h1 : (m₁ : ℝ) ^ (-(K' : ℝ)) ≤ ((n : ℝ) ^ ν₁) ^ (-(K' : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnm (by simp)
    have h2 : ((n : ℝ) ^ ν₁) ^ (-(K' : ℝ)) ≤ (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_mul hn0.le]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [div_le_iff₀ hν0] at hK'
      push_cast; nlinarith
    calc C₁ * (m₁ : ℝ) ^ (-(K' : ℝ)) ≤ C * (m₁ : ℝ) ^ (-(K' : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (le_max_right _ _)
  have hsub : (Fgood n m₁)ᶜ ⊆ ⋃ a ∈ Finset.Icc 1 n, {X | m₁ < cF (window X (-(a : ℤ)) (-1))} := by
    intro X hX
    simp only [Fgood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨a, ha, h⟩ := hX
    exact Set.mem_biUnion ha h
  calc mu p (Fgood n m₁)ᶜ ≤ _ := measure_mono hsub
    _ ≤ ∑ a ∈ Finset.Icc 1 n, _ := measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ Finset.Icc 1 n, ENNReal.ofReal (C * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hper
    _ = ENNReal.ofReal ((n : ℝ) * (C * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)))) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show n + 1 - 1 = n by omega,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (C * (n : ℝ) ^ (-(k : ℝ))) := by
        congr 1
        have : (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = (n : ℝ) ^ (-(k : ℝ)) * (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; push_cast; ring_nf
        rw [this]; field_simp

end fgood


/-! ### Assembly -/

lemma exp_split {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hy : 0 < y) :
    exp (-(A / (x + y))) ≤ exp (-(A / (2 * x))) + exp (-(A / (2 * y))) := by
  rcases le_total y x with h | h
  · have h1 : A / (2 * x) ≤ A / (x + y) :=
      div_le_div_of_nonneg_left hA (by positivity) (by linarith)
    have := Real.exp_le_exp.2 (neg_le_neg h1)
    linarith [Real.exp_pos (-(A / (2 * y)))]
  · have h1 : A / (2 * y) ≤ A / (x + y) :=
      div_le_div_of_nonneg_left hA (by positivity) (by linarith)
    have := Real.exp_le_exp.2 (neg_le_neg h1)
    linarith [Real.exp_pos (-(A / (2 * x)))]

lemma Fgood_mono {n s s' : ℕ} (h : s ≤ s') : Fgood n s ⊆ Fgood n s' :=
  fun _ hX a ha => (hX a ha).trans h

/-- `s² ≤ 4r² + M²` for `s = max ⌈r⌉ M`, `M ≥ 1`. -/
lemma s_sq_le {r : ℝ} (hr : 0 < r) {M : ℕ} (hM : 1 ≤ M) :
    ((max ⌈r⌉₊ M : ℕ) : ℝ) ^ 2 ≤ 4 * r ^ 2 + (M : ℝ) ^ 2 := by
  rcases le_total ⌈r⌉₊ M with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]
    rcases eq_or_lt_of_le h with h' | h'
    · rw [← h']; nlinarith
    · have h2 : 2 ≤ ⌈r⌉₊ := by omega
      have hlt := Nat.ceil_lt_add_one hr.le
      have h2' : (2 : ℝ) ≤ ⌈r⌉₊ := by exact_mod_cast h2
      have hr1 : 1 < r := by linarith
      have : (⌈r⌉₊ : ℝ) ≤ 2 * r := by linarith
      have h0 : (0 : ℝ) ≤ ⌈r⌉₊ := Nat.cast_nonneg _
      nlinarith

/-- **Lemma `prop-no-tube`** (with a constant prefactor `C₀`, see the module docstring):
there are `a₀ > 0`, `C₀ > 0` depending only on `p` such that for every `k` there is `C` with
`P(sup_{j ∈ [1,n]} |d(X(−j,−1))| ∧ |d*(X(−j,−1))| ≤ r) ≤ C₀ e^{−a₀ r^{−2} n} + C n^{−k}`
for all `n ≥ 1` and `r > 0`. -/
theorem no_tube (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 < r →
      mu p (Tube n r) ≤
        ENNReal.ofReal (C₀ * exp (-(a₀ * n / r ^ 2)) + C * (n : ℝ) ^ (-(k : ℝ))) := by
  obtain ⟨q, hq, s₀, hs₀, hblk⟩ := blk_pos Sup hSC hp0 hp
  have hμ := KR.coneMu'_lt_half hp0 hp
  set ν₁ := (coneMu' p + 1 / 2) / 2 with hν₁d
  have hν₁ : coneMu' p < ν₁ := by rw [hν₁d]; linarith
  have hν₁2 : ν₁ < 1 / 2 := by rw [hν₁d]; linarith
  have hν₁0 : 0 < ν₁ := lt_of_le_of_lt coneMu'_nonneg hν₁
  refine ⟨q / 8, by positivity, exp q, exp_pos q, fun k => ?_⟩
  obtain ⟨CF, hCF⟩ := Fgood_bound Shi Shi2 hSC hp0 hp hν₁ k
  set D : ℝ := (s₀ : ℝ) + 2
  have hD : 0 < D := by positivity
  obtain ⟨CE, hCE0, hCE⟩ := FewFH.exp_rpow_le (q / (2 * D ^ 2)) (1 - 2 * ν₁) (by positivity)
    (by linarith) k
  refine ⟨max CF 0 + exp q * CE, fun n hn r hr => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set M : ℕ := max s₀ ⌈(n : ℝ) ^ ν₁⌉₊
  set s : ℕ := max ⌈r⌉₊ M
  set K : ℕ := n / s ^ 2
  have hM1 : 1 ≤ M := le_trans (by omega) (le_max_left _ _)
  have hMs : M ≤ s := le_max_right _ _
  have hs₀s : s₀ ≤ s := le_trans (le_max_left _ _) hMs
  have hs1 : 1 ≤ s := by omega
  have hrs : r ≤ s := (Nat.le_ceil r).trans (by exact_mod_cast le_max_left _ _)
  have hKn : K * s ^ 2 ≤ n := Nat.div_mul_le_self n (s ^ 2)
  -- covering
  have hcover : Tube n r ⊆ (Inone s K ∪ (Fgood n s)ᶜ) ∪ {X | ¬ ∀ k, Y X k ≠ .flex} := by
    intro X hT
    by_cases hX : ∀ k, Y X k ≠ .flex
    · by_cases hF : X ∈ Fgood n s
      · left; left
        simp only [Inone, Set.mem_iInter]
        intro k hk
        exact not_Blk hX hrs hKn hT hF (Finset.mem_range.1 hk)
      · left; right; exact hF
    · right; exact hX
  -- the three pieces
  have hP1 : mu p (Inone s K) ≤ ENNReal.ofReal (exp (-(K * q))) := by
    have hc : (mu p (Blk0 s)ᶜ).toReal ≤ 1 - q := by
      rw [measure_compl (depOn_Blk0 s).measurableSet (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith [hblk s hs₀s]
    have hq1 : q ≤ 1 := (hblk s hs₀s).trans (ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one))
    rw [measure_Inone, ← ENNReal.ofReal_toReal (ENNReal.pow_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_pow]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ ENNReal.toReal_nonneg hc K).trans ?_)
    exact GMS.Renewal.one_sub_pow_le_exp hq.le hq1 K
  have hP2 : mu p (Fgood n s)ᶜ ≤ ENNReal.ofReal (max CF 0 * (n : ℝ) ^ (-(k : ℝ))) := by
    have hsub : (Fgood n s)ᶜ ⊆ (Fgood n ⌈(n : ℝ) ^ ν₁⌉₊)ᶜ :=
      Set.compl_subset_compl.2 (Fgood_mono (le_trans (le_max_right _ _) hMs))
    refine (measure_mono hsub).trans ((hCF n hn).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hP3 : mu p {X : Seq | ¬ ∀ k, Y X k ≠ .flex} = 0 := ae_iff.1 (ae_noflex p)
  -- the real inequality
  have hs0 : (0 : ℝ) < (s : ℝ) ^ 2 := by have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
                                         positivity
  have hK : (n : ℝ) / (s : ℝ) ^ 2 < K + 1 := by
    have h1 := Nat.div_add_mod n (s ^ 2)
    have h2 := Nat.mod_lt n (show 0 < s ^ 2 by positivity)
    have h3 : n < s ^ 2 * (K + 1) := by
      have : s ^ 2 * K + n % s ^ 2 = n := h1
      nlinarith
    rw [div_lt_iff₀ hs0]
    have : (n : ℝ) < ((s ^ 2 * (K + 1) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this; linarith
  have hM0 : (0 : ℝ) < (M : ℝ) ^ 2 := by have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
                                         positivity
  have hss : (s : ℝ) ^ 2 ≤ 4 * r ^ 2 + (M : ℝ) ^ 2 := s_sq_le hr hM1
  have hMD : (M : ℝ) ≤ D * (n : ℝ) ^ ν₁ := by
    have hnp1 : (1 : ℝ) ≤ (n : ℝ) ^ ν₁ := Real.one_le_rpow hn1 hν₁0.le
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ ν₁ by positivity)
    have : (M : ℝ) ≤ s₀ + (n : ℝ) ^ ν₁ + 1 := by
      simp only [M, Nat.cast_max]
      refine max_le ?_ ?_
      · linarith
      · have : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
        linarith
    have : (s₀ : ℝ) + (n : ℝ) ^ ν₁ + 1 ≤ D * (n : ℝ) ^ ν₁ := by
      simp only [D]; have : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
      nlinarith
    linarith
  have hE1 : exp (-(K * q)) ≤ exp q * exp (-(q * n / (s : ℝ) ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : q * n / (s : ℝ) ^ 2 = q * ((n : ℝ) / (s : ℝ) ^ 2) := by ring
    rw [this]; nlinarith
  have hE2 : exp (-(q * n / (s : ℝ) ^ 2)) ≤ exp (-(q * n / (4 * r ^ 2 + (M : ℝ) ^ 2))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (by positivity) hs0 hss
  have hE3 := exp_split (A := q * n) (by positivity) (show 0 < 4 * r ^ 2 by positivity) hM0
  have hE4 : exp (-(q * n / (2 * (4 * r ^ 2)))) = exp (-(q / 8 * n / r ^ 2)) := by
    congr 2; field_simp; ring
  have hE5 : exp (-(q * n / (2 * (M : ℝ) ^ 2))) ≤ CE * (n : ℝ) ^ (-(k : ℝ)) := by
    refine le_trans ?_ (hCE n hn)
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hM2 : (M : ℝ) ^ 2 ≤ D ^ 2 * (n : ℝ) ^ (2 * ν₁) := by
      have : (n : ℝ) ^ (2 * ν₁) = ((n : ℝ) ^ ν₁) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf
      rw [this]
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      nlinarith
    have hsplit : (n : ℝ) = (n : ℝ) ^ (2 * ν₁) * (n : ℝ) ^ (1 - 2 * ν₁) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hpos : 0 < (n : ℝ) ^ (2 * ν₁) := by positivity
    calc q / (2 * D ^ 2) * (n : ℝ) ^ (1 - 2 * ν₁)
        = q * n / (2 * (D ^ 2 * (n : ℝ) ^ (2 * ν₁))) := by
          have hk : (n : ℝ) ^ (2 * ν₁) * (n : ℝ) ^ (1 - 2 * ν₁) = n := hsplit.symm
          rw [eq_div_iff (by positivity)]
          calc q / (2 * D ^ 2) * (n : ℝ) ^ (1 - 2 * ν₁) * (2 * (D ^ 2 * (n : ℝ) ^ (2 * ν₁)))
              = q * ((n : ℝ) ^ (2 * ν₁) * (n : ℝ) ^ (1 - 2 * ν₁)) := by field_simp
            _ = q * n := by rw [hk]
      _ ≤ q * n / (2 * (M : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hreal : exp (-(K * q)) + max CF 0 * (n : ℝ) ^ (-(k : ℝ)) ≤
      exp q * exp (-(q / 8 * n / r ^ 2)) + (max CF 0 + exp q * CE) * (n : ℝ) ^ (-(k : ℝ)) := by
    have hq0 : 0 < exp q := exp_pos q
    have : exp (-(K * q)) ≤ exp q * (exp (-(q / 8 * n / r ^ 2)) + CE * (n : ℝ) ^ (-(k : ℝ))) := by
      refine hE1.trans (mul_le_mul_of_nonneg_left ?_ hq0.le)
      refine hE2.trans (hE3.trans ?_)
      rw [hE4]; linarith
    nlinarith
  calc mu p (Tube n r) ≤ mu p ((Inone s K ∪ (Fgood n s)ᶜ) ∪ {X | ¬ ∀ k, Y X k ≠ .flex}) :=
        measure_mono hcover
    _ ≤ mu p (Inone s K) + mu p (Fgood n s)ᶜ + mu p {X : Seq | ¬ ∀ k, Y X k ≠ .flex} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (exp (-(K * q))) + ENNReal.ofReal (max CF 0 * (n : ℝ) ^ (-(k : ℝ))) + 0 := by
        rw [hP3]; exact add_le_add (add_le_add hP1 hP2) le_rfl
    _ = ENNReal.ofReal (exp (-(K * q)) + max CF 0 * (n : ℝ) ^ (-(k : ℝ))) := by
        rw [add_zero, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show q / 8 * n / r ^ 2 = q / 8 * (n : ℝ) / r ^ 2 from rfl]
        exact hreal

end NoTube

end FK2
end GMS
