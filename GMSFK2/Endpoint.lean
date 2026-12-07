import GMSFK2.LastConv
import GMSFK2.BMLemmas3
import GMSFK2.NoOrderReg
import GMSFK2.TimeLower
import GMSFK2.LongSup

/-!
# GMS FK II, §3.6: proof of Proposition `prop-no-order-endpoint`

This file formalizes Section 3.6 ("Proof of Proposition prop-no-order-endpoint") of
Gwynne–Mao–Sun, *Scaling limits for the critical Fortuin–Kasteleyn model on a random planar map
II* (`source/arxiv/gms-fk2-final.tex`, lines ~1373–1787).

## Main results

* `prop_K_uniform` (`eqn-K-uniform`) and `prop_K_uniform_zeta` (`eqn-K-uniform-zeta`);
* `prop_endpoint_realization` (`eqn-endpoint-realization`);
* `prop_bdy_regularity` (with the `Q^C` half `ep_bdy_C`);
* `prop_no_order_endpoint` (with the core estimate `ep_no_order_endpoint_core`).

The implicit constants of the paper are explicit existentials, quantified in the paper's order of
dependence. `o_n(1)` and `o_ζ(1)` are explicit `ε`–`N` statements: `η` and `∃ N` for `o_n(1)`,
`α` and `∃ ζ₀` for `o_ζ(1)`.

## Premises

No `sorry` or `axiom` is used. The results depend on the `Imported` premises of the lemmas they
use:
* from `last_conv` and `KQPos`: `SheffieldCoupling`, `Shimura43`, `Shimura2`, `BMSupport`,
  `MeanderUniform`, `MinCDFCont`, `MeanderLimit`, `MeanderMinNoAtom`, `MeanderSupport`;
* from `bm_last_cond(_bad)`: `ReflectionMarkov`, `CorrBMDecomp`, `IndepTimeEval`,
  `StrongMarkovHit`, `GamblersRuin`, `WedgeExit`, `QuadSurvivalLower`;
* from the `J^H` estimates and `no_order_lower_cond'`: `LevelCross`, `HitJointLaw`,
  `NormalAttraction`, `DoneyLLT`.

Two new standard facts are introduced; each has a docstring with a citation:
* `Imported.CorrBMExists`: a correlated Brownian motion (`IsCorrBM`) exists on some probability
  space.
* `Imported.MeanderQuadSM`: the strong Markov property of the quadrant meander (GMS I Lemma 3.1;
  Shimura 1985 §3). It says that the forward-time law of the meander `M̂` is a quadrant-conditioned
  law (`IsQuadSM`), which is the hypothesis of `bm_last_cond`.

`prop-bm-uniform` is not used.

## Deviations from the paper (and why)

1. **Orders versus burgers in `eqn-R_n(x)-lower`.** The paper quotes `prop-J^H-time-lower`, which
   bounds the cheeseburger *burger* count. The denominator of `DFormula2` needs cheeseburger
   *orders*. `ep_time_lower_ord` proves the needed version by summing `JH_corner_lower` over
   `l ≥ 0`.
2. **The cell cover.** In the paper, the bands `k₂ < 𝕜_δ` end at `2^{𝕜_δ−1}δh` and the top band
   starts at `2^{𝕜_δ}δh`, so `(2^{𝕜_δ−1}δh, 2^{𝕜_δ}δh)` is not covered. `ep_cellP` starts the top
   band at `2^{𝕜_δ−1}δh`; `ep_cover` shows the cells then cover every `(r, l)` with `r < n`, with
   `k₁ ∈ [−⌈δh⌉, 𝕜_δ]`.
3. **`prop-K-uniform` is stated for boxes**
   (`ep_box = {n − K ≤ (2^{k₁}δh)², |Q − c| ≤ 2^{k₂}δh}`), which contain the cells, for all
   `k₁ ≤ 𝕜_δ`, `k₂ ≤ 𝕜_δ`. The paper's argument, via `prop-bm-last-cond`, only controls bounded
   windows for `V̂`, so the unbounded top band `k₂ = 𝕜_δ` is not covered. In the proofs of
   `prop-bdy-regularity` and `prop-no-order-endpoint`, the top band is handled differently. Its
   cells are disjoint and their total mass is at most `P(I > n)`. The endpoint ratio there is
   `O(δ³)·δ^{−2}n^{−1}` (`ep_top`). Together these give a contribution `O(δ) P(I>n)/n`, which is
   absorbed by choosing `δ_*` small.
4. **The F-event.** `eqn-K-uniform-zeta` writes `F^H_{n,m_c^δ}(ζ)`, which is a typo for
   `F^H_{n,b}(ζ)` (`ep_F`). There, `b` is the parameter of the lemma.
5. **`prop-endpoint-realization`.** It holds with the explicit `δ_* = 1/4`. It needs no
   positivity hypothesis on the realization, because the conditional probability is `0` otherwise.
6. **`Q^C`, `K^C`** are `Q^H`, `K^H` of the `H`/`C`-swapped word (`swapSeq`, which is measure
   preserving), as in `NoOrderBounds`.
7. **Parity and conditional forms.**
   * `prop_bdy_regularity` and the core of `prop_no_order_endpoint` are stated multiplicatively,
     `P(E, bad) ≤ q P(E)`. These hold for all `(h, c)`, since `E_n^{h,c} = ∅` unless
     `n + h + c` is even (`ep_LE_parity`).
   * The conditional form `P(· | E) ≥ 1 − q` of `prop_no_order_endpoint` is stated under
     `Even (n + h + c)`. Otherwise the conditioning event is empty.
   * `n ≥ n_*` thresholds are explicit.
8. **Limit objects.** The meander `M̂` is the law from `last_conv` (in reversed time); `ep_fwd`
   converts it to forward time, which is where `bm_last_cond` applies.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### `prop-J^H-time-lower` with cheeseburger *orders* -/

/-- The nonnegative parity-adjusted `l` values. -/
def ep_lz (n m i : ℕ) : ℤ := 2 * (i : ℤ) + (((n + m) % 2 : ℕ) : ℤ)

lemma ep_depOn_cOle (j : ℕ) (a : ℝ) :
    DepOn (Finset.Icc (-(j : ℤ)) (-1)) {X | (cO (window X (-(j : ℤ)) (-1)) .C : ℝ) ≤ a} := by
  intro X X' h
  show _ ≤ a ↔ _ ≤ a
  rw [window_congr_Icc h]

lemma ep_allH_sub (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    {X | ∀ i ∈ Finset.Icc (-(n : ℤ)) (-1), X i = .burger .H} ⊆
      ET n ∩ {X | (cO (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ a} := by
  intro X hX
  refine ⟨(allH_sub n hn 0 le_rfl hX).1, ?_⟩
  have hX' : ∀ i, -(n : ℤ) ≤ i → i ≤ -1 → X i = .burger .H := fun i h1 h2 =>
    hX i (Finset.mem_Icc.2 ⟨h1, h2⟩)
  obtain ⟨-, ho⟩ := window_allH X (a := -(n : ℤ)) (b := -1) hX'
  show ((window X (-(n : ℤ)) (-1)).orders.count (.ord .C) : ℝ) ≤ a
  rw [ho]; simpa using ha

section tl
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 1000000 in
include hSC hLC hHJ hNA hDoney hp0 hp1 in
/-- `prop-J^H-time-lower` for the cheeseburger **orders** of `X(−n,−1)` (the form needed in the
proof of `prop-endpoint-realization`, display `eqn-R_n(x)-lower`): for `ε > 0` there is `c > 0`
with `c n^{−1/2} ≤ P(E_n, N_{c-order}(X(−n,−1)) ≤ ε n^{1/2})` for all `n ≥ 1`. Same route as
`JH_time_lower`, summing `JH_corner_lower` over `l ≥ 0` (then `L = N_c − N_{c-order} ≥ 0`). -/
theorem ep_time_lower_ord (Sup : Imported.BMSupport) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c / √(n : ℝ) ≤
        (mu p (ET n ∩ {X | (cO (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε * √(n : ℝ)})).toReal := by
  obtain ⟨c1, hc1, m0, hcl⟩ := JH_corner_lower hSC hLC hHJ hNA hDoney hp0 hp1 Sup 4 (ε / 2)
    (by norm_num) (by positivity)
  set P : ℕ → ℝ := fun n =>
    (mu p (ET n ∩ {X | (cO (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε * √(n : ℝ)})).toReal with hP
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / ε)
  set N := max (max (m0 ^ 2) (M ^ 2)) 1 with hN
  have hpos : ∀ n ∈ Finset.Icc 1 N, 0 < P n * √(n : ℝ) := by
    intro n hn
    have hn1 := (Finset.mem_Icc.1 hn).1
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    refine mul_pos ?_ hsq
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    exact (allH_pos p n).trans_le (measure_mono (ep_allH_sub n hn1 _ (by positivity)))
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, le_max_right _ _⟩⟩
  set c2 := (Finset.Icc 1 N).inf' hne fun n => P n * √(n : ℝ)
  have hc2 : 0 < c2 := (Finset.lt_inf'_iff hne).2 hpos
  refine ⟨min (ε * c1 / 256) c2, lt_min (by positivity) hc2, fun n hn => ?_⟩
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rcases le_or_gt n N with hnN | hnN
  · have : c2 ≤ P n * √(n : ℝ) := Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hn, hnN⟩)
    rw [div_le_iff₀ hsq]
    exact (min_le_right _ _).trans this
  refine le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hsq.le) ?_
  set s := Nat.sqrt n with hs
  have hs0 : m0 ≤ s := Nat.le_sqrt'.2 (by
    have := le_max_left (m0 ^ 2) (M ^ 2); have := le_max_left (max (m0 ^ 2) (M ^ 2)) 1; omega)
  have hsM : M ≤ s := Nat.le_sqrt'.2 (by
    have := le_max_right (m0 ^ 2) (M ^ 2); have := le_max_left (max (m0 ^ 2) (M ^ 2)) 1; omega)
  have hs1 : 1 ≤ s := Nat.le_sqrt'.2 (by simpa using hn)
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have hns : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hsR : (s : ℝ) ≤ √(n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : s ^ 2 ≤ n))
  have hs0R : (0 : ℝ) < s := by exact_mod_cast hs1
  have hMR : 16 / ε < s := lt_of_lt_of_le hM (by exact_mod_cast hsM)
  have hεs : 16 < ε * s := by rw [div_lt_iff₀ hε] at hMR; linarith
  set s' := ⌊ε * s / 8⌋₊ with hs'
  have hs'1 : (s' : ℝ) ≤ ε * s / 8 := Nat.floor_le (by positivity)
  have hs'2 : ε * s / 8 - 1 < s' := Nat.sub_one_lt_floor _
  set T : Finset (ℕ × ℕ) := Finset.Icc s (2 * s) ×ˢ Finset.range s' with hT
  set A : ℕ × ℕ → Set Seq := fun z => EJL z.1 n (ep_lz n z.1 z.2) ∩
    {X | (cB (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε / 2 * z.1} with hA
  have hterm : ∀ z ∈ T, c1 / (8 * (s : ℝ) ^ 3) ≤ (mu p (A z)).toReal := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hz1
    have hi := Finset.mem_range.1 hz2
    have hmR1 : (s : ℝ) ≤ z.1 := by exact_mod_cast hm1
    have hmR2 : (z.1 : ℝ) ≤ 2 * s := by exact_mod_cast hm2
    have hsnR : (s : ℝ) * s ≤ n := by exact_mod_cast hsn
    have hnsR : (n : ℝ) < (s + 1) * (s + 1) := by exact_mod_cast hns
    have hm0R : (0 : ℝ) < z.1 := lt_of_lt_of_le hs0R hmR1
    have h := hcl z.1 (hs0.trans hm1) n (ep_lz n z.1 z.2) ?_ ?_ ?_ ?_ ?_
    · refine le_trans ?_ h
      have h3 : (z.1 : ℝ) ^ 3 ≤ 8 * (s : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ hm0R.le hmR2 3; nlinarith
      exact div_le_div_of_nonneg_left hc1.le (by positivity) h3
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
    · have h1 : ((s : ℝ) + 1) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ s from by exact_mod_cast hs1]
      have h2 : (s : ℝ) ^ 2 ≤ (z.1 : ℝ) ^ 2 := pow_le_pow_left₀ hs0R.le hmR1 2
      linarith
    · simp only [ep_lz]
      generalize (n + z.1) % 2 = e
      push_cast
      have : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (z.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have he : (n + z.1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      simp only [ep_lz]
      generalize (n + z.1) % 2 = e at he ⊢
      push_cast
      have h' : (e : ℝ) ≤ 1 := by exact_mod_cast he
      have hi' : (z.2 : ℝ) + 1 ≤ s' := by exact_mod_cast hi
      have : ε * s ≤ ε * z.1 := mul_le_mul_of_nonneg_left hmR1 hε.le
      linarith
    · rw [Int.even_iff]; simp only [ep_lz]; omega
  have hdisj : Set.PairwiseDisjoint (↑T) A := by
    intro z _ z' _ hzz
    refine Set.disjoint_left.2 fun X hX hX' => hzz ?_
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hX
    obtain ⟨⟨h1', h2', h3'⟩, -⟩ := hX'
    have hm : z.1 = z'.1 := JH_inj hn h2 h2'
    rw [← hm] at h3'
    have : ep_lz n z.1 z.2 = ep_lz n z.1 z'.2 := h3.symm.trans h3'
    simp only [ep_lz] at this
    exact Prod.ext hm (by omega)
  have hmeas : ∀ z ∈ T, MeasurableSet (A z) := fun z _ =>
    (depOn_EJL _ _ _).measurableSet.inter (depOn_cBle n _).measurableSet
  have hsub : (⋃ z ∈ T, A z) ⊆
      ET n ∩ {X | (cO (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε * √(n : ℝ)} := by
    intro X hX
    obtain ⟨z, hz, ⟨h1, h2, h3⟩, hc⟩ := Set.mem_iUnion₂.1 hX
    refine ⟨⟨z.1, ?_, h2⟩, ?_⟩
    · exact le_trans hs1 (Finset.mem_Icc.1 (Finset.mem_product.1 hz).1).1
    · have hm2 : (z.1 : ℝ) ≤ 2 * s := by
        exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_product.1 hz).1).2
      rw [Set.mem_ofPred_eq] at hc
      have hL : (cO (window X (-(n : ℤ)) (-1)) .C : ℤ) ≤ cB (window X (-(n : ℤ)) (-1)) .C := by
        have e := h3
        unfold LH at e
        rw [h2] at e
        have : 0 ≤ ep_lz n z.1 z.2 := by simp only [ep_lz]; positivity
        omega
      have hL' : (cO (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ cB (window X (-(n : ℤ)) (-1)) .C := by
        exact_mod_cast hL
      show (cO (window X (-(n : ℤ)) (-1)) .C : ℝ) ≤ ε * √(n : ℝ)
      refine hL'.trans (le_trans hc ?_)
      have := mul_le_mul_of_nonneg_left (show (z.1 : ℝ) ≤ 2 * √(n : ℝ) by linarith)
        (show (0 : ℝ) ≤ ε / 2 by positivity)
      linarith
  have hsum : ∑ z ∈ T, (mu p (A z)).toReal ≤ P n := by
    rw [← ENNReal.toReal_sum (fun z _ => measure_ne_top _ _), ← measure_biUnion_finset hdisj hmeas]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hcard : (s : ℝ) * (ε * s / 16) ≤ T.card := by
    rw [hT, Finset.card_product, Nat.card_Icc, Finset.card_range]
    rw [show 2 * s + 1 - s = s + 1 by omega]
    push_cast
    have : ε * s / 16 ≤ (s' : ℝ) := by linarith
    nlinarith
  calc ε * c1 / 256 / √(n : ℝ) ≤ ε * c1 / 256 / s :=
        div_le_div_of_nonneg_left (by positivity) hs0R hsR
    _ ≤ (s : ℝ) * (ε * s / 16) * (c1 / (8 * (s : ℝ) ^ 3)) := by
        rw [div_le_iff₀ hs0R]; field_simp; nlinarith
    _ ≤ T.card * (c1 / (8 * (s : ℝ) ^ 3)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ z ∈ T, c1 / (8 * (s : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ T, (mu p (A z)).toReal := Finset.sum_le_sum hterm
    _ ≤ P n := hsum

end tl

/-! ### Notation of §3.6 -/

/-- `𝕜_δ = 𝕜_δ(C)`: the smallest `k ∈ ℕ` with `2^k δ ≥ 2C` (junk `0` if there is none). -/
def ep_kk (δ C : ℝ) : ℕ := if h : ∃ k : ℕ, 2 * C ≤ (2 : ℝ) ^ k * δ then Nat.find h else 0

lemma ep_kk_spec {δ C : ℝ} (hδ : 0 < δ) :
    2 * C ≤ (2 : ℝ) ^ (ep_kk δ C) * δ ∧ ∀ k < ep_kk δ C, (2 : ℝ) ^ k * δ < 2 * C := by
  have hex : ∃ k : ℕ, 2 * C ≤ (2 : ℝ) ^ k * δ := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * C / δ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, by rw [div_lt_iff₀ hδ] at hk; linarith⟩
  have e : ep_kk δ C = Nat.find hex := by simp only [ep_kk, dite_eq_left hex]
  rw [e]
  exact ⟨Nat.find_spec hex, fun k hk => not_le.1 (Nat.find_min hex hk)⟩

/-- The paper's cells `𝒰_n^{k₁,k₂}(δ,h,c)` (`kk = 𝕜_δ`): `n − r ∈ [2^{2(k₁−1)}δ²h², 2^{2k₁}δ²h²]`
and `|l − c| ∈ [0, δh]` (`k₂ = 0`), `[2^{k₂−1}δh, 2^{k₂}δh]` (`1 ≤ k₂ < 𝕜_δ`),
`[2^{𝕜_δ−1}δh, ∞)` (`k₂ = 𝕜_δ`; the paper writes `[2^{𝕜_δ}δh, ∞)`, which leaves the gap
`(2^{𝕜_δ−1}δh, 2^{𝕜_δ}δh)` uncovered, so the top band is started at `2^{𝕜_δ−1}δh`). -/
def ep_cellP (n : ℕ) (δ : ℝ) (h c kk : ℕ) (k1 : ℤ) (k2 : ℕ) (r l : ℕ) : Prop :=
  (2 : ℝ) ^ (2 * (k1 - 1)) * δ ^ 2 * (h : ℝ) ^ 2 ≤ (n : ℝ) - r ∧
    (n : ℝ) - r ≤ (2 : ℝ) ^ (2 * k1) * δ ^ 2 * (h : ℝ) ^ 2 ∧
    (k2 = 0 → |(l : ℝ) - c| ≤ δ * h) ∧
    (1 ≤ k2 → k2 < kk → (2 : ℝ) ^ ((k2 : ℤ) - 1) * δ * h ≤ |(l : ℝ) - c| ∧
      |(l : ℝ) - c| ≤ (2 : ℝ) ^ (k2 : ℤ) * δ * h) ∧
    (k2 = kk → (2 : ℝ) ^ ((kk : ℤ) - 1) * δ * h ≤ |(l : ℝ) - c|)

/-- The right side of `eqn-endpoint-realization`, without the factor `δ^{−2} n^{−1}`. -/
def ep_ER (a₀ : ℝ) (k1 : ℤ) (k2 : ℕ) : ℝ :=
  if 0 ≤ k1 then (2 : ℝ) ^ (-3 * k1) * exp (-a₀ * (2 : ℝ) ^ (-2 * k1 + 2 * (k2 : ℤ)))
  else (2 : ℝ) ^ k1 * exp (-a₀ * (2 : ℝ) ^ (-2 * k1) - a₀ * (2 : ℝ) ^ (-k1 + (k2 : ℤ)))

/-! ### The ratio formula and its denominator -/

lemma ep_KH_le (X : Seq) (n m : ℕ) : KH X n m ≤ n - 1 := Nat.findGreatest_le _

lemma ep_cond_zero_of_len {p : unitInterval} {n h c m : ℕ} (hm : 1 ≤ m) (hmh : m < h) :
    (mu p)[LocalEvent n h c | AK n m [] ∩ {X | (n : ℕ∞) < Itime X}] = 0 := by
  rw [cond_apply' (measurableSet_LocalEvent n h c)]
  have : AK n m [] ∩ {X | (n : ℕ∞) < Itime X} ∩ LocalEvent n h c = ∅ := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hK, -⟩, hE⟩
    rw [DEquiv hm hmh] at hE
    have := hE.1
    have hK' := hK.1
    simp only [List.length_nil] at hK'
    omega
  rw [this, measure_empty, mul_zero]

lemma ep_shift_cO {X : Seq} {n k : ℕ} :
    cO (window (shiftBy ((n : ℤ) + 1) X) (-(k : ℤ)) (-1)) .C =
      cO (window X ((n : ℤ) + 1 - k) n) .C := by
  rw [window_shiftBy]; congr 2 <;> ring

/-- `eqn-R_n(x)-lower`: the denominator of `eqn-x-h-c-prob-I` is `≥ c (n − |x|)^{−1/2}` when
`𝔠(x) ≥ ζ n^{1/2}`. -/
lemma ep_den_lower {p : unitInterval} {n : ℕ} {x : List Sym} (hxn : x.length < n) {ζ c : ℝ}
    (hζ : 0 ≤ ζ) (hfc : ζ * √(n : ℝ) ≤ frkc x)
    (hTL : c / √((n - x.length : ℕ) : ℝ) ≤ (mu p (ET (n - x.length) ∩
      {X | (cO (window X (-((n - x.length : ℕ) : ℤ)) (-1)) .C : ℝ) ≤
        ζ * √((n - x.length : ℕ) : ℝ)})).toReal) :
    c / √((n - x.length : ℕ) : ℝ) ≤ (mu p (DenEv n x)).toReal := by
  refine hTL.trans ?_
  rw [← mu_shift p n]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  rintro X ⟨hET, hc⟩
  refine ⟨Rn_of_shift hxn hET, ?_⟩
  simp only [Set.mem_ofPred_eq] at hc
  rw [ep_shift_cO] at hc
  have hw : window X ((n : ℤ) + 1 - ((n - x.length : ℕ) : ℤ)) n =
      window X ((x.length : ℤ) + 1) n := by congr 1; push_cast [Nat.cast_sub hxn.le]; ring
  rw [hw] at hc
  show cO (window X ((x.length : ℤ) + 1) n) .C ≤ frkc x
  have hk : √((n - x.length : ℕ) : ℝ) ≤ √(n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n x.length)
  have : (cO (window X ((x.length : ℤ) + 1) n) .C : ℝ) ≤ frkc x :=
    hc.trans ((mul_le_mul_of_nonneg_left hk hζ).trans hfc)
  exact_mod_cast this

/-- The ratio bound behind `prop-endpoint-realization`: for a realization `x` with `|x| > 0`,
`P(E_n^{h,c} | X_1…X_K = x, I > n) ≤ P((J_r,L_r) = (n − |x|, c − 𝔠(x))) / P(denominator)`. -/
lemma ep_cond_le {p : unitInterval} {n h c m : ℕ} (hm : 1 ≤ m) (hmh : m < h) {x : List Sym}
    (hx0 : 0 < x.length) {B D : ℝ} (hD : 0 < D)
    (hnum : x.length < n → (mu p (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x))).toReal ≤ B)
    (hden : x.length < n → D ≤ (mu p (DenEv n x)).toReal) (hB : 0 ≤ B) :
    ((mu p)[LocalEvent n h c | AK n m x ∩ {X | (n : ℕ∞) < Itime X}]).toReal ≤ B / D := by
  by_cases hpos : mu p (AK n m x ∩ {X | (n : ℕ∞) < Itime X}) = 0
  · rw [cond_eq_zero_of_meas_eq_zero hpos]; simp only [FunLike.coe_zero, Pi.zero_apply,
      ENNReal.toReal_zero]; positivity
  obtain ⟨X0, hX0, -⟩ := nonempty_of_measure_ne_zero hpos
  have hxn' : x.length ≤ n := by have := ep_KH_le X0 n m; rw [hX0.1] at this; omega
  obtain ⟨hxI, hfm, hAK⟩ := real_of_pos_I hx0 hxn' hpos
  obtain ⟨-, hxn⟩ := AK_good hx0 hAK
  rw [DFormula2 p hm hmh x hx0 hxI hAK, ENNReal.toReal_div]
  have hD' := hden hxn
  have hnum' := (ENNReal.toReal_mono (measure_ne_top _ _) (mu_NumEv_le p (h := h) (m := m)
    (c := c) hxn)).trans (hnum hxn)
  change (mu p (NumEv n h m c x)).toReal / (mu p (DenEv n x)).toReal ≤ B / D
  calc (mu p (NumEv n h m c x)).toReal / (mu p (DenEv n x)).toReal
      ≤ B / (mu p (DenEv n x)).toReal := div_le_div_of_nonneg_right hnum' ENNReal.toReal_nonneg
    _ ≤ B / D := div_le_div_of_nonneg_left hB hD hD'

/-! ### Bounds for `g`, `J`, `L` used in `prop-endpoint-realization` -/

/-- The bound for `g` used for `k₁ ≥ 0` (with `y = 2^{k₁}`, `z = 2^{k₂}`): if
`y²/16 ≤ t ≤ y²`, `y ≥ 1`, and `|v| ≥ z/4` unless `z < 2`, then
`g(t,v) ≤ G₀ y^{−4} exp(−a' z²/y²)`. -/
lemma ep_g_bound {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∃ G₀ a' : ℝ, 0 < G₀ ∧ 0 < a' ∧ ∀ y z t v : ℝ, 1 ≤ y → y ^ 2 / 16 ≤ t → t ≤ y ^ 2 →
      (z < 2 ∨ z / 4 ≤ |v|) → 0 ≤ z →
        gJL p (t, v) ≤ G₀ * (y ^ 4)⁻¹ * exp (-a' * (z ^ 2 / y ^ 2)) := by
  have hA := A_pos hp0 hp1; have ha1 := a1_pos hp0 hp1; have ha2 := a2_pos hp0 hp1
  set c := cJL p
  set a' := a2JL p / 32 with ha'
  refine ⟨256 * AJL p * exp (16 * a2JL p * c ^ 2 + 4 * a'), a', by positivity, by positivity,
    fun y z t v hy ht1 ht2 hzv hz0 => ?_⟩
  have hy0 : 0 < y := by linarith
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have ht16 : 1 / 16 ≤ t := le_trans (by linarith) ht1
  rw [gJL_pos_t ht0, Real.rpow_neg ht0.le, Real.rpow_two]
  -- the exponent
  have hexp : -(a1JL p + a2JL p * (v - c) ^ 2) / t ≤
      16 * a2JL p * c ^ 2 + 4 * a' + -a' * (z ^ 2 / y ^ 2) := by
    have h1 : -(a1JL p + a2JL p * (v - c) ^ 2) / t ≤ -(a2JL p * (v - c) ^ 2) / t := by
      apply div_le_div_of_nonneg_right _ ht0.le; linarith
    refine h1.trans ?_
    rcases hzv with hz2 | hzv
    · have hq : z ^ 2 / y ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have : -(a2JL p * (v - c) ^ 2) / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (v - c)]) ht0.le
      have : 0 ≤ 16 * a2JL p * c ^ 2 := by positivity
      nlinarith
    · have hv2 : z ^ 2 / 16 ≤ v ^ 2 := by
        have : (z / 4) ^ 2 ≤ |v| ^ 2 := pow_le_pow_left₀ (by positivity) hzv 2
        rw [sq_abs] at this; nlinarith
      have hvc : v ^ 2 / 2 - c ^ 2 ≤ (v - c) ^ 2 := by nlinarith [sq_nonneg (v - 2 * c)]
      -- -(a₂ (v-c)²)/t ≤ -(a₂ (v²/2 - c²))/t = -a₂ v²/(2t) + a₂ c²/t
      have e1 : -(a2JL p * (v - c) ^ 2) / t ≤ -(a2JL p * (v ^ 2 / 2 - c ^ 2)) / t :=
        div_le_div_of_nonneg_right (by nlinarith) ht0.le
      have e2 : -(a2JL p * (v ^ 2 / 2 - c ^ 2)) / t =
          -(a2JL p * v ^ 2 / 2) / t + a2JL p * c ^ 2 / t := by ring
      have e3 : a2JL p * c ^ 2 / t ≤ 16 * a2JL p * c ^ 2 := by
        rw [div_le_iff₀ ht0]; nlinarith [mul_nonneg ha2.le (sq_nonneg c)]
      have e4 : -(a2JL p * v ^ 2 / 2) / t ≤ -a' * (z ^ 2 / y ^ 2) := by
        rw [ha']
        have hq : z ^ 2 / y ^ 2 ≤ 16 * v ^ 2 / t := by
          rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith [sq_nonneg z]
        have : a2JL p * v ^ 2 / 2 / t = a2JL p / 32 * (16 * v ^ 2 / t) := by ring
        rw [neg_div, this]
        nlinarith
      have : 0 ≤ 4 * a' := by positivity
      linarith
  have hexp' := Real.exp_le_exp.2 hexp
  rw [Real.exp_add] at hexp'
  have ht2' : (t ^ 2)⁻¹ ≤ 256 * (y ^ 4)⁻¹ := by
    rw [← one_div, ← one_div, div_le_iff₀ (by positivity)]
    have : y ^ 4 / 256 ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) ht1 2; nlinarith
    rw [show 256 * (1 / y ^ 4) * t ^ 2 = 256 * t ^ 2 / y ^ 4 by ring, le_div_iff₀ (by positivity)]
    linarith
  calc AJL p * (t ^ 2)⁻¹ * exp (-(a1JL p + a2JL p * (v - c) ^ 2) / t)
      ≤ AJL p * (256 * (y ^ 4)⁻¹) * (exp (16 * a2JL p * c ^ 2 + 4 * a') *
          exp (-a' * (z ^ 2 / y ^ 2))) := by gcongr
    _ = _ := by ring

/-- `(J_m, L_m) = (k, l)` forces `sup_{j ≤ k} |X(−j,−1)| ≥ |l|`. -/
lemma ep_EJL_Hsup {m k : ℕ} (hk : 1 ≤ k) (l : ℤ) : EJL m k l ⊆ Hsup k |(l : ℝ)| := by
  rintro X ⟨-, hJ, hL⟩
  refine ⟨k, Finset.mem_Icc.2 ⟨hk, le_rfl⟩, ?_⟩
  unfold LH at hL
  rw [hJ] at hL
  set w := window X (-(k : ℤ)) (-1)
  have h1 : cB w .C ≤ w.burgers.length := List.count_le_length
  have h2 : cO w .C ≤ w.orders.length := List.count_le_length
  have hl : |(l : ℝ)| ≤ (cB w .C : ℝ) + cO w .C := by
    rw [← hL]; push_cast
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg (cB w .C) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (cO w .C) : (0 : ℝ) ≤ _)]
  have : ((cB w .C : ℕ) : ℝ) + cO w .C ≤ w.length := by
    unfold Reduced.length; push_cast; exact_mod_cast (by omega : cB w .C + cO w .C ≤ _)
  linarith

/-- `ep_ER` in the variables `y = 2^{k₁}`, `z = 2^{k₂}`. -/
lemma ep_ER_eq (a₀ : ℝ) (k1 : ℤ) (k2 : ℕ) :
    ep_ER a₀ k1 k2 = if 0 ≤ k1 then (((2 : ℝ) ^ k1) ^ 3)⁻¹ *
        exp (-a₀ * (((2 : ℝ) ^ k2) ^ 2 / ((2 : ℝ) ^ k1) ^ 2))
      else (2 : ℝ) ^ k1 * exp (-a₀ / ((2 : ℝ) ^ k1) ^ 2 - a₀ * ((2 : ℝ) ^ k2 / (2 : ℝ) ^ k1)) := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have e1 : (2 : ℝ) ^ (-3 * k1) = (((2 : ℝ) ^ k1) ^ 3)⁻¹ := by
    rw [show -3 * k1 = k1 * (-3 : ℤ) by ring, zpow_mul, zpow_neg]; norm_cast
  have e2 : (2 : ℝ) ^ (-2 * k1 + 2 * (k2 : ℤ)) = ((2 : ℝ) ^ k2) ^ 2 / ((2 : ℝ) ^ k1) ^ 2 := by
    rw [zpow_add₀ h2, show -2 * k1 = k1 * (-2 : ℤ) by ring, zpow_mul, zpow_neg,
      show 2 * (k2 : ℤ) = ((k2 * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
    generalize (2 : ℝ) ^ k1 = y
    generalize (2 : ℝ) ^ k2 = z
    rw [zpow_ofNat]; ring
  have e3 : (2 : ℝ) ^ (-2 * k1) = 1 / ((2 : ℝ) ^ k1) ^ 2 := by
    rw [show -2 * k1 = k1 * (-2 : ℤ) by ring, zpow_mul, zpow_neg, one_div]; norm_cast
  have e4 : (2 : ℝ) ^ (-k1 + (k2 : ℤ)) = (2 : ℝ) ^ k2 / (2 : ℝ) ^ k1 := by
    rw [zpow_add₀ h2, zpow_neg, zpow_natCast]; ring
  unfold ep_ER
  rw [e1, e2, e3, e4]
  congr 2
  ring_nf

lemma ep_ER_nonneg (a₀ : ℝ) (k1 : ℤ) (k2 : ℕ) : 0 ≤ ep_ER a₀ k1 k2 := by
  unfold ep_ER; split_ifs <;> positivity

lemma ep_zpow2 (k : ℤ) : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
  rw [mul_comm, zpow_mul]; norm_cast

lemma ep_zpow2' (k : ℤ) : (2 : ℝ) ^ (2 * (k - 1)) = ((2 : ℝ) ^ k) ^ 2 / 4 := by
  rw [ep_zpow2, zpow_sub₀ two_ne_zero, zpow_one]; ring

/-- The cell conditions in the variables `y = 2^{k₁}`, `z = 2^{k₂}`. -/
lemma ep_cell_conv {n : ℕ} {δ : ℝ} {h c kk : ℕ} {k1 : ℤ} {k2 : ℕ} {r l : ℕ}
    (hcell : ep_cellP n δ h c kk k1 k2 r l) (hk2 : k2 ≤ kk) (hδh : 0 ≤ δ * h) :
    ((2 : ℝ) ^ k1) ^ 2 / 4 * (δ * h) ^ 2 ≤ (n : ℝ) - r ∧
      (n : ℝ) - r ≤ ((2 : ℝ) ^ k1) ^ 2 * (δ * h) ^ 2 ∧
      (1 ≤ k2 → (2 : ℝ) ^ k2 / 2 * (δ * h) ≤ |(l : ℝ) - c|) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hcell
  rw [ep_zpow2'] at h1; rw [ep_zpow2] at h2
  refine ⟨by nlinarith, by nlinarith, fun hk2' => ?_⟩
  rcases lt_or_eq_of_le hk2 with hlt | heq
  · have := (h4 hk2' hlt).1
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast] at this
    linarith
  · have := h5 heq
    rw [← heq, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast] at this
    linarith

/-- `r = h − m_h^δ` facts: `1 ≤ m_h^δ < h` and `δh ≤ r < δh + 1`, for `δ ≤ 1/2`, `h ≥ 2`. -/
lemma ep_r_facts {δ : ℝ} {h : ℕ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hh : (2 : ℝ) ≤ h) :
    1 ≤ mh δ h ∧ mh δ h < h ∧ ((h - mh δ h : ℕ) : ℝ) = h - mh δ h ∧
      δ * h ≤ ((h - mh δ h : ℕ) : ℝ) ∧ ((h - mh δ h : ℕ) : ℝ) < δ * h + 1 := by
  have e1δ : (1 - δ) * h = h - δ * h := by ring
  have hm1 : (mh δ h : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by nlinarith)
  have hm2 : (1 - δ) * h - 1 < mh δ h := by
    have := Nat.lt_floor_add_one ((1 - δ) * h); unfold mh; linarith
  rw [e1δ] at hm1 hm2
  have hdh : 0 < δ * h := by positivity
  have hmh : mh δ h < h := by
    have : (mh δ h : ℝ) < h := by linarith
    exact_mod_cast this
  have hm1' : 1 ≤ mh δ h := by
    have : (1 : ℝ) ≤ (1 - δ) * h := by nlinarith
    exact Nat.le_floor (by push_cast; linarith)
  have hrR : ((h - mh δ h : ℕ) : ℝ) = h - mh δ h := by push_cast [Nat.cast_sub hmh.le]; ring
  exact ⟨hm1', hmh, hrR, by rw [hrR]; linarith, by rw [hrR]; linarith⟩

/-- The last arithmetic step of `prop-endpoint-realization`. -/
lemma ep_arith_fin {Bn r δ h k y n C cT : ℝ} (hBn : 0 ≤ Bn) (hδ : 0 < δ) (hh : 0 < h)
    (hr : δ * h ≤ r) (hk0 : 0 < k) (hk : k ≤ y ^ 2 * (δ * h) ^ 2) (hy : 0 ≤ y) (hn0 : 0 < n)
    (hC : 0 < C) (hhn : √n / C ≤ h) (hcT : 0 < cT) :
    Bn / r ^ 3 / (cT / √k) ≤ C ^ 2 / cT * (Bn * y) / (δ ^ 2 * n) := by
  have hdh : 0 < δ * h := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le hdh hr
  have hsk : √k ≤ y * (δ * h) := by
    rw [show y * (δ * h) = √((y * (δ * h)) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsn : 0 < √n := Real.sqrt_pos.2 hn0
  have hnh : n ≤ C ^ 2 * h ^ 2 := by
    rw [div_le_iff₀ hC] at hhn
    have := pow_le_pow_left₀ hsn.le hhn 2
    rw [Real.sq_sqrt hn0.le] at this; nlinarith
  have hr3 : (δ * h) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hdh.le hr 3
  rw [div_div_eq_mul_div]
  calc Bn / r ^ 3 * √k / cT ≤ Bn / (δ * h) ^ 3 * (y * (δ * h)) / cT := by
        gcongr
    _ = Bn * y / (cT * (δ ^ 2 * h ^ 2)) := by field_simp
    _ ≤ Bn * y / (cT * (δ ^ 2 * (n / C ^ 2))) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]; linarith
    _ = C ^ 2 / cT * (Bn * y) / (δ ^ 2 * n) := by field_simp

section er
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney hp0 hp1 in
/-- **Lemma `prop-endpoint-realization`.** Fix `C > 1`, `ζ > 0`. There are `K, a₀ > 0` such that
for every `δ ∈ (0, 1/4]` there is `n_*` with: for `n ≥ n_*`, `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²`,
`k₁ ≤ 𝕜_δ`, `k₂ ∈ [0, 𝕜_δ]`, and every word `x` with `(|x|, 𝔠(x)) ∈ 𝒰_n^{k₁,k₂}(δ,h,c)` and
`𝔠(x) ≥ ζ n^{1/2}`:
`P(E_n^{h,c} | X_1…X_{K_{n,m_h^δ}^H} = x, I > n) ≤ K · ER(k₁,k₂) δ^{−2} n^{−1}`, where `ER` is the
right side of `eqn-endpoint-realization` (`ep_ER`). -/
theorem prop_endpoint_realization (Sup : Imported.BMSupport) (C : ℝ) (hC : 1 < C) (ζ : ℝ)
    (hζ : 0 < ζ) :
    ∃ K a₀ : ℝ, 0 < K ∧ 0 < a₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
        (c : ℝ) ≤ C * √(n : ℝ) →
      ∀ (k1 : ℤ) (k2 : ℕ), k1 ≤ ep_kk δ C → k2 ≤ ep_kk δ C → ∀ x : List Sym,
        ep_cellP n δ h c (ep_kk δ C) k1 k2 x.length (frkc x) → ζ * √(n : ℝ) ≤ frkc x →
        ((mu p)[LocalEvent n h c | AK n (mh δ h) x ∩ {X | (n : ℕ∞) < Itime X}]).toReal ≤
          K * ep_ER a₀ k1 k2 / (δ ^ 2 * n) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨cT, hcT, hTL⟩ := ep_time_lower_ord hSC hLC hHJ hNA hDoney hp0 hp1 Sup ζ hζ
  obtain ⟨G₀, a', hG₀, ha', hg⟩ := ep_g_bound hp0 hp1
  obtain ⟨C₁, a₁, ha₁, hLS⟩ := JH_long_exact_sup hSC hLC hHJ hNA hDoney hp0 hp1
  obtain ⟨C₂, a₂, ha₂, hLE⟩ := JH_long_exact hSC hLC hHJ hNA hDoney hp0 hp1
  set K := C ^ 2 / cT * (3 * G₀ + |C₁| + |C₂| + 1) with hK
  set a₀ := min a' (min (a₁ / 2) (a₂ / 2)) with ha₀
  have ha₀1 : a₀ ≤ a' := min_le_left _ _
  have ha₀2 : a₀ ≤ a₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₀3 : a₀ ≤ a₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha₀0 : 0 < a₀ := lt_min ha' (lt_min (by positivity) (by positivity))
  refine ⟨K, a₀, by positivity, ha₀0, fun δ hδ0 hδ4 => ?_⟩
  set kk := ep_kk δ C
  set β := G₀ * ((((2 : ℝ) ^ kk) ^ 4)⁻¹ * exp (-a' * ((2 : ℝ) ^ kk) ^ 2)) with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (JH_local hSC hLC hHJ hDoney hp0 hp1 β hβ0)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C * ((m₀ : ℝ) + 1) / δ + 2 * C) ^ 2)
  refine ⟨N + 1, fun n hn h c hh1 hh2 hc1 hc2 k1 k2 hk1 hk2 x hcell hfc => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsnN : C * ((m₀ : ℝ) + 1) / δ + 2 * C < √(n : ℝ) := by
    rw [show C * ((m₀ : ℝ) + 1) / δ + 2 * C = √((C * ((m₀ : ℝ) + 1) / δ + 2 * C) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n)))
  have hhbig : ((m₀ : ℝ) + 1) / δ + 2 < h := by
    have : (C * ((m₀ : ℝ) + 1) / δ + 2 * C) / C < h :=
      lt_of_lt_of_le (div_lt_div_of_pos_right hsnN hC0) hh1
    rwa [show (C * ((m₀ : ℝ) + 1) / δ + 2 * C) / C = ((m₀ : ℝ) + 1) / δ + 2 by
      field_simp] at this
  have hh2' : (2 : ℝ) ≤ h := by
    have : 0 ≤ ((m₀ : ℝ) + 1) / δ := by positivity
    linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hδh1 : (m₀ : ℝ) + 1 ≤ δ * h := by
    have := (div_lt_iff₀' hδ0).1 (show ((m₀ : ℝ) + 1) / δ < h by linarith); linarith
  obtain ⟨hm1, hmh, hrR, hr1, hr2⟩ := ep_r_facts hδ0 (by linarith) hh2'
  set m := mh δ h
  set r := h - m
  have hdh : 0 < δ * h := by positivity
  have hr2' : (r : ℝ) ≤ 2 * (δ * h) := by linarith
  have hrm0 : m₀ ≤ r := by
    have : (m₀ : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le hdh hr1
  -- the empty realization
  rcases Nat.eq_zero_or_pos x.length with hx | hx0
  · rw [List.length_eq_zero_iff.1 hx, ep_cond_zero_of_len hm1 hmh, ENNReal.toReal_zero]
    have := ep_ER_nonneg a₀ k1 k2; positivity
  -- cell facts
  obtain ⟨hT1, hT2, hV⟩ := ep_cell_conv hcell hk2 hdh.le
  set y := (2 : ℝ) ^ k1 with hy
  set z := (2 : ℝ) ^ k2 with hz
  have hy0 : 0 < y := by positivity
  have hz1 : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hxn : x.length < n := by
    have : (0 : ℝ) < n - x.length := lt_of_lt_of_le (by positivity) hT1
    have : (x.length : ℝ) < n := by linarith
    exact_mod_cast this
  set k := n - x.length with hkdef
  have hkR : (k : ℝ) = n - x.length := by rw [hkdef, Nat.cast_sub hxn.le]
  have hk1' : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1'
  set l : ℤ := (c : ℤ) - frkc x with hl
  have hlR : (l : ℝ) = c - frkc x := by push_cast [hl]; ring
  have hlabs : 1 ≤ k2 → z / 2 * (δ * h) ≤ |(l : ℝ)| := fun hk => by
    rw [hlR, abs_sub_comm]; exact hV hk
  have hTk1 : y ^ 2 / 4 * (δ * h) ^ 2 ≤ k := by rw [hkR]; exact hT1
  have hTk2 : (k : ℝ) ≤ y ^ 2 * (δ * h) ^ 2 := by rw [hkR]; exact hT2
  have hD : 0 < cT / √(k : ℝ) := div_pos hcT (Real.sqrt_pos.2 hk0)
  have hden : x.length < n → cT / √(k : ℝ) ≤ (mu p (DenEv n x)).toReal := fun hxn =>
    ep_den_lower hxn hζ.le hfc (hTL k hk1')
  have hfin := fun Bn hBn => ep_arith_fin (Bn := Bn) (r := r) (k := k) (y := y) (C := C)
    (cT := cT) hBn hδ0 hh0 hr1 hk0 hTk2 hy0.le hn0 hC0 hh1 hcT
  have hKpos : 0 ≤ C ^ 2 / cT := by positivity
  by_cases hk1s : 0 ≤ k1
  · -- `k₁ ≥ 0`: the local limit theorem
    have hy1 : 1 ≤ y := one_le_zpow₀ (by norm_num) hk1s
    have hykk : y ≤ (2 : ℝ) ^ kk := by
      rw [hy, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hk1
    have hzkk : z ≤ (2 : ℝ) ^ kk := pow_le_pow_right₀ (by norm_num) hk2
    set Gb := G₀ * (y ^ 4)⁻¹ * exp (-a' * (z ^ 2 / y ^ 2)) with hGb
    have hβGb : β ≤ Gb := by
      rw [hβ, hGb, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hG₀.le
      · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le hykk 4)
      · apply Real.exp_le_exp.2
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        refine mul_le_mul_of_nonneg_left ?_ ha'.le
        calc z ^ 2 / y ^ 2 ≤ z ^ 2 := div_le_self (by positivity) (by nlinarith)
          _ ≤ ((2 : ℝ) ^ kk) ^ 2 := pow_le_pow_left₀ (by positivity) hzkk 2
    have hgt : gJL p ((k : ℝ) / (r : ℝ) ^ 2, (l : ℝ) / r) ≤ Gb := by
      refine hg y z _ _ hy1 ?_ ?_ ?_ (by positivity)
      · rw [le_div_iff₀ (by positivity)]
        have : (r : ℝ) ^ 2 ≤ 4 * (δ * h) ^ 2 := by nlinarith
        nlinarith
      · rw [div_le_iff₀ (by positivity)]
        have : (δ * h) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hdh.le hr1 2
        nlinarith
      · rcases Nat.eq_zero_or_pos k2 with h0 | h1
        · left; rw [hz, h0]; norm_num
        · right
          rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]
          have := hlabs h1
          nlinarith
    have hnum : x.length < n → (mu p (EJL r k l)).toReal ≤ 3 * Gb / (r : ℝ) ^ 3 := fun _ => by
      have h1 := hm₀ r hrm0 k l
      have hP2 : (r : ℝ) ^ 3 * (mu p (EJL r k l)).toReal -
          (if Even ((k : ℤ) + l + r) then (2 : ℝ) else 0) *
            gJL p ((k : ℝ) / (r : ℝ) ^ 2, (l : ℝ) / r) < β := (abs_lt.1 h1).2
      have hg0 := gJL_nonneg hp0 hp1 ((k : ℝ) / (r : ℝ) ^ 2, (l : ℝ) / r)
      have he : (if Even ((k : ℤ) + l + r) then (2 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
      rw [le_div_iff₀ (by positivity), mul_comm]
      linarith [mul_le_mul_of_nonneg_right he hg0]
    refine (ep_cond_le hm1 hmh hx0 hD hnum hden (by positivity)).trans ?_
    refine (hfin _ (by positivity)).trans ?_
    rw [ep_ER_eq, if_pos hk1s]
    rw [← hy, ← hz]
    have hexp : exp (-a' * (z ^ 2 / y ^ 2)) ≤ exp (-a₀ * (z ^ 2 / y ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith [div_nonneg (sq_nonneg z) (sq_nonneg y)])
    have e : 3 * Gb * y = 3 * G₀ * ((y ^ 3)⁻¹ * exp (-a' * (z ^ 2 / y ^ 2))) := by
      rw [hGb]; field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hK, mul_assoc (C ^ 2 / cT)]
    refine mul_le_mul_of_nonneg_left ?_ hKpos
    have : 3 * G₀ ≤ 3 * G₀ + |C₁| + |C₂| + 1 := by
      have := abs_nonneg C₁; have := abs_nonneg C₂; linarith
    have h3 : (y ^ 3)⁻¹ * exp (-a' * (z ^ 2 / y ^ 2)) ≤ (y ^ 3)⁻¹ * exp (-a₀ * (z ^ 2 / y ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    calc 3 * G₀ * ((y ^ 3)⁻¹ * exp (-a' * (z ^ 2 / y ^ 2)))
        ≤ 3 * G₀ * ((y ^ 3)⁻¹ * exp (-a₀ * (z ^ 2 / y ^ 2))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  · -- `k₁ < 0`: `eqn-J^H-long-exact-sup`
    push Not at hk1s
    have hyh : y ≤ 1 / 2 := by
      rw [hy, show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hrk : 1 / y ^ 2 ≤ (r : ℝ) ^ 2 / k := by
      rw [div_le_div_iff₀ (by positivity) hk0]
      have : (δ * h) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hdh.le hr1 2
      nlinarith
    have hsk : √(k : ℝ) ≤ y * (δ * h) := by
      rw [show y * (δ * h) = √((y * (δ * h)) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsk0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    set E2 := exp (-a₀ / y ^ 2 - a₀ * (z / y)) with hE2
    have hgoal : ∀ Cc : ℝ, 0 ≤ Cc → Cc ≤ 3 * G₀ + |C₁| + |C₂| + 1 →
        (x.length < n → (mu p (EJL r k l)).toReal ≤ Cc * E2 / (r : ℝ) ^ 3) →
        ((mu p)[LocalEvent n h c | AK n m x ∩ {X | (n : ℕ∞) < Itime X}]).toReal ≤
          K * ep_ER a₀ k1 k2 / (δ ^ 2 * n) := by
      intro Cc hCc0 hCc hnum
      refine (ep_cond_le hm1 hmh hx0 hD hnum hden (by positivity)).trans ?_
      refine (hfin _ (by positivity)).trans ?_
      rw [ep_ER_eq, if_neg (not_le.2 hk1s), ← hy, ← hz]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hK, mul_assoc (C ^ 2 / cT)]
      refine mul_le_mul_of_nonneg_left ?_ hKpos
      rw [show Cc * E2 * y = Cc * (y * E2) by ring]
      exact mul_le_mul_of_nonneg_right hCc (by positivity)
    rcases Nat.eq_zero_or_pos k2 with hk20 | hk21
    · -- `k₂ = 0`: the bound `e^{−a₀ m²/k}`
      refine hgoal |C₂| (abs_nonneg _) (by have := abs_nonneg C₁; linarith) fun _ => ?_
      have hz' : z = 1 := by rw [hz, hk20]; norm_num
      have h4 := (hLE r (by omega) k hk1' l).2.2.2
      have hsub : EJL r k l ⊆ {X | JH X r = k ∧ LH X r = l} := fun X hX => ⟨hX.2.1, hX.2.2⟩
      have hmono : (mu p (EJL r k l)).toReal ≤ (mu p).real {X | JH X r = k ∧ LH X r = l} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      refine hmono.trans (h4.trans ?_)
      rw [div_le_div_iff_of_pos_right (by positivity)]
      have hE : exp (-a₂ * (r : ℝ) ^ 2 / k) ≤ E2 := by
        rw [hE2]; apply Real.exp_le_exp.2
        rw [hz', mul_div_assoc]
        have h1y : 1 / y ≤ 1 / y ^ 2 := by
          rw [div_le_div_iff₀ hy0 (by positivity)]; nlinarith
        have : a₀ * (1 / y) ≤ a₀ * (1 / y ^ 2) := mul_le_mul_of_nonneg_left h1y ha₀0.le
        have : a₂ * (1 / y ^ 2) ≤ a₂ * ((r : ℝ) ^ 2 / k) := mul_le_mul_of_nonneg_left hrk ha₂.le
        have : 2 * a₀ * (1 / y ^ 2) ≤ a₂ * (1 / y ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [show -a₀ / y ^ 2 = -(a₀ * (1 / y ^ 2)) by ring, show a₀ * (1 / y) = a₀ * (1 / y) by rfl]
        linarith
      calc C₂ * exp (-a₂ * (r : ℝ) ^ 2 / k) ≤ |C₂| * exp (-a₂ * (r : ℝ) ^ 2 / k) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₂| * E2 := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
    · -- `k₂ ≥ 1`: the bound `e^{−a₁ m²/k − a₁ R/√k}`
      refine hgoal |C₁| (abs_nonneg _) (by have := abs_nonneg C₂; linarith) fun _ => ?_
      have hl0 : 0 < |(l : ℝ)| := lt_of_lt_of_le (by positivity) (hlabs hk21)
      have h5 := hLS r (by omega) k hk1' l |(l : ℝ)| hl0
      rw [Set.inter_eq_left.2 (ep_EJL_Hsup hk1' l)] at h5
      refine h5.trans ?_
      rw [div_le_div_iff_of_pos_right (by positivity)]
      have hE : exp (-a₁ * (r : ℝ) ^ 2 / k - a₁ * |(l : ℝ)| / √(k : ℝ)) ≤ E2 := by
        rw [hE2]; apply Real.exp_le_exp.2
        have hlk : z / (2 * y) ≤ |(l : ℝ)| / √(k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hsk0]
          have := hlabs hk21
          nlinarith
        have e1 : a₁ * (1 / y ^ 2) ≤ a₁ * ((r : ℝ) ^ 2 / k) := mul_le_mul_of_nonneg_left hrk ha₁.le
        have e2 : a₁ * (z / (2 * y)) ≤ a₁ * (|(l : ℝ)| / √(k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlk ha₁.le
        have e3 : a₀ * (1 / y ^ 2) ≤ a₁ * (1 / y ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e4 : a₀ * (z / y) ≤ a₁ * (z / (2 * y)) := by
          rw [show a₁ * (z / (2 * y)) = a₁ / 2 * (z / y) by field_simp]
          exact mul_le_mul_of_nonneg_right ha₀2 (by positivity)
        have : -a₁ * (r : ℝ) ^ 2 / k - a₁ * |(l : ℝ)| / √(k : ℝ) =
            -(a₁ * ((r : ℝ) ^ 2 / k)) - a₁ * (|(l : ℝ)| / √(k : ℝ)) := by ring
        rw [this, show -a₀ / y ^ 2 = -(a₀ * (1 / y ^ 2)) by ring]
        linarith
      calc C₁ * exp (-a₁ * (r : ℝ) ^ 2 / k - a₁ * |(l : ℝ)| / √(k : ℝ))
          ≤ |C₁| * exp (-a₁ * (r : ℝ) ^ 2 / k - a₁ * |(l : ℝ)| / √(k : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₁| * E2 := mul_le_mul_of_nonneg_left hE (abs_nonneg _)

end er

/-! ### The meander in forward time -/

/-- A path `γ ∈ PathT` (the meander in reversed time, as in `last_conv`) read in forward time:
`s ↦ γ(−s)`, `s ∈ [0,1]`. -/
def ep_fwd (γ : PathT) : PathU :=
  ⟨fun s => γ (lcPt s), γ.continuous.comp (continuous_lcPt.comp continuous_subtype_val)⟩

lemma continuous_ep_fwd : Continuous ep_fwd := by
  have : Continuous fun γ : PathT => γ.comp ⟨fun s : Set.Icc (0 : ℝ) 1 => lcPt s,
      continuous_lcPt.comp continuous_subtype_val⟩ := ContinuousMap.continuous_precomp _
  exact this

lemma ep_ext01_fwd (γ : PathT) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ext01 (ep_fwd γ) s = γ (lcPt s) := by
  simp only [ext01_apply, ep_fwd, ContinuousMap.coe_mk]
  rw [show ((at01 s : Set.Icc (0 : ℝ) 1) : ℝ) = s from at01_val h0 h1]

namespace Imported

/-- **Existence of the correlated Brownian motion as a random continuous path** (classical:
Wiener's theorem / Kolmogorov–Chentsov gives standard Brownian motions with continuous paths,
and `Z(t) = Lmap(B₀(αt⁺), B₁(t⁺))` is then a measurable map into `C(ℝ, ℝ²)`; e.g.
Mörters–Peres, *Brownian Motion*, Thm 1.3). For `p ∈ (0, 1/2)` there is a probability space
carrying a correlated Brownian motion `Z` in the sense of `IsCorrBM`. -/
def CorrBMExists : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ Z : Ω → PathL, IsCorrBM P p Z

/-- **Strong Markov property of the quadrant meander** (`[GMS, FK I, arXiv 1502.00546,
Lemma 3.1]`; Shimura, *Excursions in a cone for two-dimensional Brownian motion*, J. Math.
Kyoto Univ. 25 (1985), §3; Garbit 2009). Let `M̂` be the meander law of
`GMS.Imported.MeanderLimit` (characterised by `IsMeanderLaw`: the law of `t ↦ Ẑ(−t)`, where
`Ẑ` is the correlated Brownian motion of `eqn-bm-cov` started at `0` and conditioned to stay in
the open first quadrant up to time `1`). Then its forward-time law `ρ = M̂ ∘ ep_fwd⁻¹` on
`C([0,1], ℝ²)` has the properties `IsQuadSM` relative to any correlated Brownian motion `Z`:
`Ẑ(0) = 0`, `Ẑ(t) ∈ (0,∞)²` for `t ∈ (0,1]` a.s., and at the first entrance time `σ` of any
closed `F ∌ 0` the conditional law of `Ẑ(σ + ·) − Ẑ(σ)` given `F_σ` is that of `Z` on
`[0, 1−σ]` conditioned to stay in `−Ẑ(σ) + [0,∞)²`. (This is the Markov property used in the
paper's proof of `prop-bm-last-cond`, where it is cited from `[GMS, Lemma 3.1]` and
`[Shimura, §3]`.) -/
def MeanderQuadSM : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' →
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    ∀ Mhat : Measure PathT, IsProbabilityMeasure Mhat → IsMeanderLaw P' B p Mhat →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
        IsCorrBM P p Z → IsQuadSM P Z (Mhat.map ep_fwd)

end Imported

/-! ### `τ̂` and `lastHit` -/

lemma ep_lcTau_lt_one {u : ℝ} {γ : PathT} (h : u < lcU γ 1) : lcTau u γ < 1 := by
  rw [lcTau_of_lt h]
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const (continuous_lcU γ)) 1 (show (1 : ℝ) ∈ {s | u < lcU γ s} from h)
  set a := max 0 (1 - d / 2)
  have ha1 : a < 1 := max_lt one_pos (by linarith)
  refine lt_of_le_of_lt ((lc_sSup_le_iff (le_max_left _ _) γ).2 fun s hs hs1 => ?_) ha1
  have : s ∈ Metric.ball (1 : ℝ) d := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    have := le_max_right 0 (1 - d / 2); linarith
  exact hball this

lemma ep_lastHit_fwd {u : ℝ} (γ : PathT) :
    lastHit (fun t => (ext01 (ep_fwd γ) t).1) u 1 = lastHit (lcU γ) u 1 :=
  lastHit_congr_on fun s hs0 hs1 => by
    simp only [lcU]; rw [ep_ext01_fwd γ hs0.le hs1]

/-- On `{Û(1) > u}`, the event `{τ̂_u ≥ 1 − ε₁², |V̂(τ̂_u) − v| ≤ ε₂}` is contained in `Ê`. -/
lemma ep_mem_Ehat {u v ε₁ ε₂ : ℝ} {γ : PathT} (h : u < lcU γ 1)
    (h1 : 1 - ε₁ ^ 2 ≤ lcTau u γ) (h2 : |lcV γ (lcTau u γ) - v| ≤ ε₂) :
    ep_fwd γ ∈ Ehat u v ε₁ ε₂ := by
  have hL := lcTau_eq_lastHit h
  have hlt := ep_lcTau_lt_one h
  have h0 := lcTau_nonneg u γ
  show ext01 (ep_fwd γ) ∈ Eset u v ε₁ ε₂ 1
  simp only [Eset, Set.mem_ofPred_eq, ep_lastHit_fwd, ← hL]
  rw [ep_ext01_fwd γ h0 hlt.le]
  refine ⟨⟨h1, hlt⟩, ?_, ?_⟩ <;> [skip; skip] <;> (rw [abs_le] at h2; simp only [lcV] at h2; linarith)

/-! ### Mass bounds for the meander -/

lemma ep_isClosed_exists_Icc {a b c : ℝ} {g : PathT × ℝ → ℝ} (hg : Continuous g) :
    IsClosed {γ : PathT | ∃ s ∈ Icc a b, c ≤ g (γ, s)} := by
  have hS : IsClosed {q : PathT × Set.Icc a b | c ≤ g (q.1, (q.2 : ℝ))} :=
    isClosed_le continuous_const (hg.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have := isClosedMap_fst_of_compactSpace _ hS
  convert this using 1
  ext γ
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨s, hs, h⟩; exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, h⟩; exact ⟨s, hs, h⟩

lemma ep_measurableSet_supV (a b c : ℝ) :
    MeasurableSet {γ : PathT | ∃ s ∈ Icc a b, c ≤ |lcV γ s|} :=
  (ep_isClosed_exists_Icc (g := fun q => |lcV q.1 q.2|) continuous_lcV2.abs).measurableSet

/-- Tightness of `sup |V̂|`. -/
lemma ep_tail_V (M : Measure PathT) [IsProbabilityMeasure M] {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ M {γ | ∃ s ∈ Icc (0 : ℝ) 1, R ≤ |lcV γ s|} < ENNReal.ofReal η := by
  set T : ℕ → Set PathT := fun k => {γ | ∃ s ∈ Icc (0 : ℝ) 1, ((k : ℝ) + 1) ≤ |lcV γ s|}
  have hanti : Antitone T := by
    intro k k' hkk γ ⟨s, hs, h⟩
    have : (k : ℝ) ≤ k' := by exact_mod_cast hkk
    exact ⟨s, hs, by linarith⟩
  have hempty : (⋂ k, T k) = ∅ := by
    ext γ
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((continuous_lcV2.comp (continuous_const.prodMk continuous_id)).continuousOn
        (f := fun s => lcV γ s))
    obtain ⟨k, hk⟩ := exists_nat_gt B
    refine ⟨k, fun ⟨s, hs, h⟩ => ?_⟩
    have := hB s hs
    rw [Real.norm_eq_abs] at this
    linarith
  have hlim := tendsto_measure_iInter_atTop (μ := M)
    (fun k => (ep_measurableSet_supV 0 1 _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨(k : ℝ) + 1, by positivity, hk⟩

/-- `ρ = M̂ ∘ ep_fwd⁻¹`-a.s. facts pulled back to `M̂`: `γ(0) = 0`. -/
lemma ep_ae_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → PathL}
    {M : Measure PathT} (hρ : IsQuadSM P Z (M.map ep_fwd)) :
    M {γ | (γ (lcPt 0)) ≠ 0} = 0 := by
  have hm : MeasurableSet {f : PathU | f (at01 0) ≠ 0} :=
    (isClosed_eq (continuous_eval_const _) continuous_const).isOpen_compl.measurableSet
  have h0 : (M.map ep_fwd) {f : PathU | f (at01 0) ≠ 0} = 0 :=
    measure_mono_null (fun f hf => by
      simp only [Set.mem_ofPred_eq] at hf ⊢; exact fun h => hf h.1) (ae_iff.1 hρ.2.1)
  rw [Measure.map_apply continuous_ep_fwd.measurable hm] at h0
  refine measure_mono_null (fun γ hγ => ?_) h0
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ep_fwd, ContinuousMap.coe_mk]
  rw [show ((at01 0 : Set.Icc (0 : ℝ) 1) : ℝ) = 0 from at01_val le_rfl zero_le_one]
  exact hγ

/-- Small initial oscillation of `V̂`. -/
lemma ep_small_time {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → PathL}
    {M : Measure PathT} [IsProbabilityMeasure M] (hρ : IsQuadSM P Z (M.map ep_fwd)) {b η : ℝ}
    (hb : 0 < b) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ M {γ | ∃ s ∈ Icc (0 : ℝ) ε, b ≤ |lcV γ s|} < ENNReal.ofReal η := by
  set T : ℕ → Set PathT := fun k => {γ | ∃ s ∈ Icc (0 : ℝ) (1 / ((k : ℝ) + 1)), b ≤ |lcV γ s|}
  have hanti : Antitone T := by
    intro k k' hkk γ ⟨s, hs, h⟩
    refine ⟨s, ⟨hs.1, hs.2.trans ?_⟩, h⟩
    have : (k : ℝ) ≤ k' := by exact_mod_cast hkk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsub : (⋂ k, T k) ⊆ {γ | (γ (lcPt 0)) ≠ 0} := by
    intro γ hγ h0
    simp only [Set.mem_iInter] at hγ
    choose s hs hb' using hγ
    have hs0 : Tendsto s atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (hs k).1) (fun k => (hs k).2)
    have hc : Tendsto (fun k => |lcV γ (s k)|) atTop (𝓝 (|lcV γ 0|)) :=
      ((continuous_lcV2.comp (continuous_const.prodMk continuous_id)).abs.tendsto 0).comp hs0
    have hle : b ≤ |lcV γ 0| := ge_of_tendsto' hc hb'
    have : lcV γ 0 = 0 := by simp only [lcV, h0, Prod.snd_zero]
    rw [this, abs_zero] at hle
    linarith
  have hnull : M (⋂ k, T k) = 0 := measure_mono_null hsub (ep_ae_zero hρ)
  have hlim := tendsto_measure_iInter_atTop (μ := M)
    (fun k => (ep_measurableSet_supV 0 _ _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity,
    by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hk⟩

/-! ### The box estimates for the meander (from `prop-bm-last-cond`) -/

section bmbox
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → PathL}
  {M : Measure PathT} [IsProbabilityMeasure M]

lemma ep_lcV_zero {γ : PathT} (h : γ (lcPt 0) = 0) : lcV γ 0 = 0 := by
  simp only [lcV, h, Prod.snd_zero]

/-- The box bound: `M̂(τ̂_u ≥ 1 − a, w₀ ≤ |V̂(τ̂_u) − v₀| ≤ w) ≤ K √a w + 1{a ≥ 1, |v₀| ≤ w}`. -/
lemma ep_bm_box (hρ : IsQuadSM P Z (M.map ep_fwd)) {K u : ℝ}
    (hK : ∀ v ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ →
      (M.map ep_fwd) (Ehat u v ε₁ ε₂) ≤ ENNReal.ofReal (K * ε₁ * ε₂))
    {a v₀ w₀ w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    M {γ | 1 - a ≤ lcTau u γ ∧ w₀ ≤ |lcV γ (lcTau u γ) - v₀| ∧ |lcV γ (lcTau u γ) - v₀| ≤ w} ≤
      ENNReal.ofReal (K * √a * w) + (if 1 ≤ a ∧ |v₀| ≤ w then 1 else 0) := by
  set S1 : Set PathT := ep_fwd ⁻¹' Ehat u v₀ √a w
  set S2 : Set PathT := {γ | 1 ≤ a ∧ |v₀| ≤ w}
  set S3 : Set PathT := {γ | (γ (lcPt 0)) ≠ 0}
  have hsub : {γ | 1 - a ≤ lcTau u γ ∧ w₀ ≤ |lcV γ (lcTau u γ) - v₀| ∧
      |lcV γ (lcTau u γ) - v₀| ≤ w} ⊆ S1 ∪ S2 ∪ S3 := by
    rintro γ ⟨h1, -, h3⟩
    by_cases hu : u < lcU γ 1
    · left; left
      exact ep_mem_Ehat hu (by rw [Real.sq_sqrt ha.le]; exact h1) h3
    · push Not at hu
      by_cases h0 : γ (lcPt 0) = 0
      · left; right
        rw [lcTau_of_le hu] at h1 h3
        rw [ep_lcV_zero h0, zero_sub, abs_neg] at h3
        exact ⟨by linarith, h3⟩
      · right; exact h0
  have hS1 : M S1 ≤ ENNReal.ofReal (K * √a * w) := by
    have hm : MeasurableSet (Ehat u v₀ √a w) :=
      (measurableSet_Eset u v₀ √a w 1).preimage continuous_ext01.measurable
    rw [← Measure.map_apply continuous_ep_fwd.measurable hm]
    exact hK v₀ √a w (Real.sqrt_pos.2 ha) hw
  have hS2 : M S2 ≤ if 1 ≤ a ∧ |v₀| ≤ w then 1 else 0 := by
    split_ifs with hc
    · exact prob_le_one
    · have : S2 = ∅ := Set.eq_empty_of_forall_notMem (fun γ hγ => hc hγ)
      rw [this, measure_empty]
  calc _ ≤ M (S1 ∪ S2 ∪ S3) := measure_mono hsub
    _ ≤ M S1 + M S2 + M S3 := (measure_union_le _ _).trans (add_le_add_left
        (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (K * √a * w) + (if 1 ≤ a ∧ |v₀| ≤ w then 1 else 0) + 0 := by
        gcongr; exact (ep_ae_zero hρ).le
    _ = _ := add_zero _

/-- The box bound with the bad event `F`: for `ζ' < u`, the meander mass of
`{τ̂_u ≥ 1 − a, |V̂(τ̂_u) − v₀| ≤ w, ∃ s ∈ [0,1], s ≤ τ̂_u + e, Û(s) ≤ ζ', V̂(s) ≥ b'}` is at most
`ρ(Ê_{u,v₀}^{√a,w} ∩ F_{u,b'}(ζ')) + M̂(∃ s ≤ e : |V̂(s)| ≥ b')`. -/
lemma ep_bm_boxF (hρ : IsQuadSM P Z (M.map ep_fwd)) {u a v₀ w e ζ' b' : ℝ} (ha : 0 < a)
    (hζu : ζ' < u) :
    M {γ | 1 - a ≤ lcTau u γ ∧ |lcV γ (lcTau u γ) - v₀| ≤ w ∧
        ∃ s ∈ Icc (0 : ℝ) 1, s ≤ lcTau u γ + e ∧ lcU γ s ≤ ζ' ∧ b' ≤ lcV γ s} ≤
      (M.map ep_fwd) (Ehat u v₀ √a w ∩ Fbad u b' ζ') +
        M {γ | ∃ s ∈ Icc (0 : ℝ) e, b' ≤ |lcV γ s|} := by
  set S1 : Set PathT := ep_fwd ⁻¹' (Ehat u v₀ √a w ∩ Fbad u b' ζ')
  set S2 : Set PathT := {γ | ∃ s ∈ Icc (0 : ℝ) e, b' ≤ |lcV γ s|}
  have hsub : {γ | 1 - a ≤ lcTau u γ ∧ |lcV γ (lcTau u γ) - v₀| ≤ w ∧
      ∃ s ∈ Icc (0 : ℝ) 1, s ≤ lcTau u γ + e ∧ lcU γ s ≤ ζ' ∧ b' ≤ lcV γ s} ⊆ S1 ∪ S2 := by
    rintro γ ⟨h1, h3, s, hs, hse, hsU, hsV⟩
    by_cases hu : u < lcU γ 1
    · left
      refine ⟨ep_mem_Ehat hu (by rw [Real.sq_sqrt ha.le]; exact h1) h3, s, hs.1, ?_, ?_, ?_⟩
      · have hL := lcTau_eq_lastHit hu
        have : lastHit (fun t => (ep_fwd γ (at01 t)).1) u 1 = lcTau u γ := by
          rw [hL]; exact ep_lastHit_fwd γ
        rw [this]
        by_contra hlt
        push Not at hlt
        have hτ := lcTau_of_lt hu
        have := (lc_sSup_le_iff (lcTau_nonneg u γ) γ).1 (by rw [← hτ]) s hlt hs.2
        linarith
      · have := ep_ext01_fwd γ hs.1 hs.2
        simp only [ext01_apply] at this
        rw [this]; exact hsU
      · have := ep_ext01_fwd γ hs.1 hs.2
        simp only [ext01_apply] at this
        rw [this]; exact hsV
    · push Not at hu
      right
      rw [lcTau_of_le hu, zero_add] at hse
      refine ⟨s, ⟨hs.1, hse⟩, hsV.trans (le_abs_self _)⟩
  calc _ ≤ M (S1 ∪ S2) := measure_mono hsub
    _ ≤ M S1 + M S2 := measure_union_le _ _
    _ ≤ _ := add_le_add_left (Measure.le_map_apply continuous_ep_fwd.aemeasurable _) _

end bmbox

section ku_all
open AO
/-! ### Transfer from the Brownian limit to the discrete conditional law -/

lemma ep_dist_fst_le (γ γ' : PathT) (s : ℝ) : |lcU γ s - lcU γ' s| ≤ dist γ γ' := by
  have h1 := ContinuousMap.dist_apply_le_dist (f := γ) (g := γ') (lcPt s)
  have h2 : |lcU γ s - lcU γ' s| ≤ dist (γ (lcPt s)) (γ' (lcPt s)) := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  linarith

lemma ep_dist_snd_le (γ γ' : PathT) (s : ℝ) : |lcV γ s - lcV γ' s| ≤ dist γ γ' := by
  have h1 := ContinuousMap.dist_apply_le_dist (f := γ) (g := γ') (lcPt s)
  have h2 : |lcV γ s - lcV γ' s| ≤ dist (γ (lcPt s)) (γ' (lcPt s)) := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  linarith

/-- Components of the sup distance on `PathT × ℝ × ℝ`. -/
lemma ep_dist_triple {y y' : PathT × ℝ × ℝ} {d : ℝ} (h : dist y y' < d) :
    dist y.1 y'.1 < d ∧ |y.2.1 - y'.2.1| < d ∧ |y.2.2 - y'.2.2| < d := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
  exact ⟨lt_of_le_of_lt (le_max_left _ _) h,
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h,
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) h⟩

variable {p : unitInterval}

/-- **Discrete transfer.** If the Lévy–Prokhorov distance of `lcLaw p n m` to the limit is at most
`ε`, then for any discrete event `S` whose triple (on `{I > n}`, off a null set) lies in `A`, and any
measurable `A' ⊇ thickening (2ε) A`, `P(S | I > n) ≤ M̂(Ψ_u⁻¹ A') + 2ε`. -/
lemma ep_disc_transfer {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {Mhat : Measure PathT}
    [IsProbabilityMeasure Mhat] {ε : ℝ} (hε : 0 < ε)
    (hLP : levyProkhorovDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) ≤ ε)
    {S : Set Seq} {A A' : Set (PathT × ℝ × ℝ)} (hA' : MeasurableSet A')
    (hSA : ∀ X ∈ S, X ∈ Igt n → (∀ k, Y X k ≠ .flex) →
      (negHalf (refl (ZnPath n X 1)), (KH X n m : ℝ) / n, (QH X n m : ℝ) / √(n : ℝ)) ∈ A)
    (hth : Metric.thickening (2 * ε) A ⊆ A') :
    ((mu p)[|Igt n]) S ≤ Mhat (lcPsi ((m : ℝ) / √(n : ℝ)) ⁻¹' A') + ENNReal.ofReal (2 * ε) := by
  set u := (m : ℝ) / √(n : ℝ)
  set Ψ : Seq → PathT × ℝ × ℝ := fun X => lcPsi u (negHalf (refl (ZnPath n X 1)))
  have hΨ : Measurable Ψ := (measurable_lcPsi u).comp (measurable_negZnR n)
  have hae : ∀ᵐ X ∂((mu p)[|Igt n]), X ∈ S → X ∈ Ψ ⁻¹' A := by
    filter_upwards [ae_cond_mem (measurableSet_Igt n),
      cond_absolutelyContinuous.ae_le (ae_noflex p)] with X hI hX hS
    have := hSA X hS hI hX
    rw [lc_triple_eq hn hm hX hI] at this
    exact this
  have hlaw : ((mu p)[|Igt n]).map Ψ = lcLaw p n m := by
    rw [lcLaw_eq hn hm, lcCondPath, Measure.map_map (measurable_lcPsi _) (measurable_negZnR n)]
    rfl
  have hE : levyProkhorovEDist (lcLaw p n m) (Mhat.map (lcPsi u)) < ENNReal.ofReal (2 * ε) := by
    rw [lcLaw_eq hn hm]
    rw [lcLaw_eq hn hm] at hLP
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (lt_of_le_of_lt hLP (by linarith))
  have hLPb := left_measure_le_of_levyProkhorovEDist_lt hE (B := closure A) isClosed_closure.measurableSet
  rw [ENNReal.toReal_ofReal (by linarith), Metric.thickening_closure] at hLPb
  calc ((mu p)[|Igt n]) S ≤ ((mu p)[|Igt n]) (Ψ ⁻¹' A) := measure_mono_ae hae
    _ ≤ (((mu p)[|Igt n]).map Ψ) A := Measure.le_map_apply hΨ.aemeasurable A
    _ = lcLaw p n m A := by rw [hlaw]
    _ ≤ lcLaw p n m (closure A) := measure_mono subset_closure
    _ ≤ (Mhat.map (lcPsi u)) (Metric.thickening (2 * ε) A) + ENNReal.ofReal (2 * ε) := hLPb
    _ ≤ (Mhat.map (lcPsi u)) A' + ENNReal.ofReal (2 * ε) := by gcongr
    _ = _ := by rw [Measure.map_apply (measurable_lcPsi u) hA']

/-! ### Elementary estimates for `prop-K-uniform` -/

lemma ep_sqrt_add_sq_le {X t : ℝ} (hX : 0 ≤ X) (ht : 0 ≤ t) : √(X ^ 2 + t ^ 2) ≤ X + t := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg hX ht]

lemma ep_kk_le {δ C : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hC : 1 < C) :
    (2 : ℝ) ^ (ep_kk δ C) * δ ≤ 4 * C := by
  obtain ⟨-, hmin⟩ := ep_kk_spec (C := C) hδ
  rcases Nat.eq_zero_or_pos (ep_kk δ C) with h0 | hpos
  · rw [h0, pow_zero]; linarith
  · have := hmin (ep_kk δ C - 1) (by omega)
    have e : (2 : ℝ) ^ (ep_kk δ C) = 2 * 2 ^ (ep_kk δ C - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; linarith

lemma ep_zpow_kk_le {δ C : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hC : 1 < C) {k : ℤ}
    (hk : k ≤ ep_kk δ C) : (2 : ℝ) ^ k * δ ≤ 4 * C := by
  have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((ep_kk δ C : ℕ) : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
  rw [zpow_natCast] at h1
  have := ep_kk_le hδ hδ2 hC
  nlinarith

/-- `m_h^δ ∈ [√n/(4C), 4C√n]` and `m_h^δ ≥ 1` once `n ≥ 16C²`. -/
lemma ep_mh_range {δ C : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hC : 1 < C) {n h : ℕ}
    (hn : 16 * C ^ 2 ≤ n) (hh1 : √(n : ℝ) / C ≤ h) (hh2 : (h : ℝ) ≤ C * √(n : ℝ)) :
    √(n : ℝ) / (4 * C) ≤ mh δ h ∧ (mh δ h : ℝ) ≤ 4 * C * √(n : ℝ) ∧ 1 ≤ mh δ h := by
  have hC0 : 0 < C := by linarith
  have hsn : 4 * C ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  have hsn0 : 0 < √(n : ℝ) := by linarith
  have hfl := Nat.lt_floor_add_one ((1 - δ) * h)
  have hfl2 : (mh δ h : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith)
  have hm : (mh δ h : ℝ) = ⌊(1 - δ) * h⌋₊ := rfl
  have e1 : √(n : ℝ) / C = 4 * (√(n : ℝ) / (4 * C)) := by field_simp
  have e2 : 1 ≤ √(n : ℝ) / (4 * C) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hlow : √(n : ℝ) / (4 * C) ≤ mh δ h := by
    rw [hm]; nlinarith
  refine ⟨hlow, ?_, ?_⟩
  · have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  · have : (1 : ℝ) ≤ mh δ h := e2.trans hlow
    exact_mod_cast this

/-- The real inequality behind `prop-K-uniform`. -/
lemma ep_ku_real {K C x y X1 w v₀ t : ℝ} (hK : 0 ≤ K) (hC : 1 < C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx4 : x ≤ 4 * C) (hy4 : y ≤ 4 * C) (hX0 : 0 ≤ X1) (hX1 : X1 ≤ x * C) (hw0 : 0 ≤ w)
    (hw1 : w ≤ y * C) (hv : 1 / C ≤ v₀) (ht : 0 < t) (ht1 : t ≤ 1) (htC : t ≤ 1 / (2 * C)) :
    K * √(X1 ^ 2 + t ^ 2) * (w + t ^ 2) +
        (if 1 ≤ X1 ^ 2 + t ^ 2 ∧ |v₀| ≤ w + t ^ 2 then 1 else 0) + t ^ 2 ≤
      (K * C ^ 2 + 4 * C ^ 3) * (x * y) + t * (K * (8 * C ^ 2 + 1) + 1) := by
  have hC0 : 0 < C := by linarith
  have htt : t ^ 2 ≤ t := by nlinarith
  have hs := ep_sqrt_add_sq_le hX0 ht.le
  have hXw : X1 * w ≤ C ^ 2 * (x * y) := by
    have := mul_le_mul hX1 hw1 hw0 (by positivity)
    nlinarith
  have hX4 : X1 ≤ 4 * C ^ 2 := by nlinarith
  have hw4 : w ≤ 4 * C ^ 2 := by nlinarith
  have hprod : (X1 + t) * (w + t ^ 2) ≤ C ^ 2 * (x * y) + t * (8 * C ^ 2 + 1) := by
    have a1 : X1 * t ^ 2 ≤ 4 * C ^ 2 * t := by
      have := mul_le_mul hX4 htt (by positivity) (by positivity); linarith
    have a2 : t * w ≤ t * (4 * C ^ 2) := mul_le_mul_of_nonneg_left hw4 ht.le
    have a3 : t * t ^ 2 ≤ t := by nlinarith
    nlinarith
  have h1 : K * √(X1 ^ 2 + t ^ 2) * (w + t ^ 2) ≤ K * (C ^ 2 * (x * y) + t * (8 * C ^ 2 + 1)) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans hprod
  have h2 : (if 1 ≤ X1 ^ 2 + t ^ 2 ∧ |v₀| ≤ w + t ^ 2 then (1 : ℝ) else 0) ≤ 4 * C ^ 3 * (x * y) := by
    split_ifs with hc
    · obtain ⟨hc1, hc2⟩ := hc
      have ht2 : t ^ 2 ≤ 1 / (2 * C) := htt.trans htC
      have hC2 : 1 / (2 * C) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hxC : 1 / 2 ≤ x * C := by
        by_contra hlt; push Not at hlt
        have : X1 ^ 2 < 1 / 4 := by nlinarith
        linarith
      have hv0 : 0 < v₀ := lt_of_lt_of_le (by positivity) hv
      rw [abs_of_pos hv0] at hc2
      have hyC : 1 / (2 * C) ≤ y * C := by
        have e : 1 / C = 2 * (1 / (2 * C)) := by field_simp
        linarith
      have := mul_le_mul hxC hyC (by positivity) (by positivity)
      have e2 : 1 / 2 * (1 / (2 * C)) * (4 * C) = 1 := by field_simp; norm_num
      have : 1 ≤ x * C * (y * C) * (4 * C) := by
        rw [← e2]; exact mul_le_mul_of_nonneg_right this (by positivity)
      nlinarith
    · positivity
  nlinarith

/-! ### `prop-K-uniform` -/

/-- The box `{n − K ≤ (2^{k₁}δh)², |Q − c| ≤ 2^{k₂}δh}` (with `K = K_{n,m_h^δ}^H`,
`Q = Q_{n,m_h^δ}^H`); it contains the paper's cells `U_n^{k₁,k₂'}(δ,h,c)` for all `k₂' ≤ k₂`. -/
def ep_box (n : ℕ) (δ : ℝ) (h c : ℕ) (k1 : ℤ) (k2 : ℕ) : Set Seq :=
  {X | (n : ℝ) - ((2 : ℝ) ^ k1 * δ * h) ^ 2 ≤ KH X n (mh δ h) ∧
    |(QH X n (mh δ h) : ℝ) - c| ≤ (2 : ℝ) ^ k2 * δ * h}

lemma ep_isClosed_exists_Icc' {T : Type*} [TopologicalSpace T] {a b : ℝ} {g : T × ℝ → ℝ}
    (hg : Continuous g) : IsClosed {y : T | ∃ s ∈ Icc a b, 0 ≤ g (y, s)} := by
  have hS : IsClosed {q : T × Set.Icc a b | 0 ≤ g (q.1, (q.2 : ℝ))} :=
    isClosed_le continuous_const (hg.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have := isClosedMap_fst_of_compactSpace _ hS
  convert this using 1
  ext γ
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨s, hs, h⟩; exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, h⟩; exact ⟨s, hs, h⟩

lemma ep_isClosed_Fset (e ζ' b' : ℝ) :
    IsClosed {q : PathT × ℝ × ℝ | ∃ s ∈ Icc (0 : ℝ) 1, s ≤ q.2.1 + e ∧ lcU q.1 s ≤ ζ' ∧
      b' ≤ lcV q.1 s} := by
  have hg : Continuous fun z : (PathT × ℝ × ℝ) × ℝ =>
      min (z.1.2.1 + e - z.2) (min (ζ' - lcU z.1.1 z.2) (lcV z.1.1 z.2 - b')) := by
    have hU : Continuous fun z : (PathT × ℝ × ℝ) × ℝ => lcU z.1.1 z.2 :=
      continuous_lcU2.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hV : Continuous fun z : (PathT × ℝ × ℝ) × ℝ => lcV z.1.1 z.2 :=
      continuous_lcV2.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact (((continuous_fst.comp (continuous_snd.comp continuous_fst)).add continuous_const).sub
      continuous_snd).min ((continuous_const.sub hU).min (hV.sub continuous_const))
  convert ep_isClosed_exists_Icc' (a := 0) (b := 1) hg using 1
  ext q
  simp only [Set.mem_ofPred_eq, le_min_iff, sub_nonneg]

lemma ep_Fbad_mono {u b b' ζ ζ' : ℝ} (hb : b' ≤ b) (hζ : ζ ≤ ζ') :
    Fbad u b ζ ⊆ Fbad u b' ζ' := fun f ⟨t, h0, h1, h2, h3⟩ =>
  ⟨t, h0, h1, h2.trans hζ, hb.trans h3⟩

lemma ep_ku_real2 {K C x y X1 w t : ℝ} (hK : 0 ≤ K) (hC : 1 < C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx4 : x ≤ 4 * C) (hy4 : y ≤ 4 * C) (hX0 : 0 ≤ X1) (hX1 : X1 ≤ x * C) (hw0 : 0 ≤ w)
    (hw1 : w ≤ y * C) (ht : 0 < t) (ht1 : t ≤ 1) :
    K * √(X1 ^ 2 + t ^ 2) * (w + t ^ 2) + t ^ 2 ≤
      K * C ^ 2 * (x * y) + t * (K * (8 * C ^ 2 + 1) + 1) := by
  have hC0 : 0 < C := by linarith
  have htt : t ^ 2 ≤ t := by nlinarith
  have hs := ep_sqrt_add_sq_le hX0 ht.le
  have hXw : X1 * w ≤ C ^ 2 * (x * y) := by
    have := mul_le_mul hX1 hw1 hw0 (by positivity)
    nlinarith
  have hX4 : X1 ≤ 4 * C ^ 2 := by nlinarith
  have hw4 : w ≤ 4 * C ^ 2 := by nlinarith
  have hprod : (X1 + t) * (w + t ^ 2) ≤ C ^ 2 * (x * y) + t * (8 * C ^ 2 + 1) := by
    have a1 : X1 * t ^ 2 ≤ 4 * C ^ 2 * t := by
      have := mul_le_mul hX4 htt (by positivity) (by positivity); linarith
    have a2 : t * w ≤ t * (4 * C ^ 2) := mul_le_mul_of_nonneg_left hw4 ht.le
    have a3 : t * t ^ 2 ≤ t := by nlinarith
    nlinarith
  have h1 : K * √(X1 ^ 2 + t ^ 2) * (w + t ^ 2) ≤ K * (C ^ 2 * (x * y) + t * (8 * C ^ 2 + 1)) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans hprod
  nlinarith

/-- The event `F_{n,b}^H(ζ)`: some `i ∈ [1, K_{n,m_h^δ}^H]` has `N_C(X(1,i)) ≥ b n^{1/2}` and
`N_H(X(1,i)) ≤ ζ n^{1/2}`. -/
def ep_F (n : ℕ) (δ : ℝ) (h : ℕ) (b ζ : ℝ) : Set Seq :=
  {X | ∃ i : ℕ, 1 ≤ i ∧ i ≤ KH X n (mh δ h) ∧ b * √(n : ℝ) ≤ cB (window X 1 i) .C ∧
    (cB (window X 1 i) .H : ℝ) ≤ ζ * √(n : ℝ)}

section ku
variable (Shi : GMS.Imported.Shimura43) (Shi2 : GMS.Imported.Shimura2)
  (Sup : GMS.Imported.BMSupport) (MU : GMS.Imported.MeanderUniform)
  (MC : GMS.Imported.MinCDFCont) (ML : GMS.Imported.MeanderLimit)
  (MMA : Imported.MeanderMinNoAtom) (hSC : GMS.Imported.SheffieldCoupling)
  (MQ : Imported.MeanderQuadSM) (CBE : Imported.CorrBMExists)

include Shi Shi2 Sup MU MC ML MMA hSC MQ CBE in
/-- The limit law of `last_conv`, together with a correlated Brownian motion `Z` for which its
forward-time law is a quadrant-conditioned law (`IsQuadSM`). -/
lemma ep_setup (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∃ Mhat : Measure PathT, IsProbabilityMeasure Mhat ∧
      (∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 1 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ,
        √(n : ℝ) / C ≤ m → (m : ℝ) ≤ C * √(n : ℝ) →
        levyProkhorovDist (lcLaw p n m) (Mhat.map (lcPsi ((m : ℝ) / √(n : ℝ)))) ≤ ε) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : Ω → PathL), IsCorrBM P p Z ∧ IsQuadSM P Z (Mhat.map ep_fwd) := by
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hMp, hMLaw, hconv⟩ :=
    no_order_conv_ML (P' := Cc.P) Shi Shi2 Sup MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp1
  obtain ⟨Ω, mΩ, P, hP, Z, hZ⟩ := CBE p hp0 hp1
  refine ⟨Mhat, hMp, fun ε hε C hC => last_conv_of hconv (fun u hu a h1 h2 =>
    MMA Cc.P (Bs Cc.B) (hB_s Cc.hB) (hind_s Cc.hind) p hp0 hp1 Mhat hMp hMLaw u hu a h1 h2) hε hC,
    Ω, mΩ, P, hP, Z, hZ, MQ Cc.P (Bs Cc.B) (hB_s Cc.hB) (hind_s Cc.hind) p hp0 hp1 Mhat hMp hMLaw
      P Z hZ⟩

variable (hR : Imported.ReflectionMarkov) (hD : Imported.CorrBMDecomp)
    (hE : Imported.IndepTimeEval) (hSM : Imported.StrongMarkovHit) (hGR : Imported.GamblersRuin)
    (hW : Imported.WedgeExit) (hQ : Imported.QuadSurvivalLower)

include Shi Shi2 Sup MU MC ML MMA hSC MQ CBE hR hD hE hSM hGR hW hQ in
/-- **Lemma `prop-K-uniform`, first display (`eqn-K-uniform`).** Fix `C > 1`. There is `K`
(depending only on `C`, `p`) such that for every `δ ∈ (0, 1/2)` and `η > 0` there is `N` with: for
`n ≥ N`, `h, c ∈ [n^{1/2}/C, C n^{1/2}]`, `k₁ ≤ 𝕜_δ`, `k₂ ≤ 𝕜_δ`,
`P((K, Q) ∈ box(k₁,k₂) | I > n) ≤ K 2^{k₁+k₂} δ² + η`, where `box(k₁, k₂) ⊇ U_n^{k₁,k₂}(δ,h,c)` is
`ep_box` (the `o_n(1)` is the explicit `η`). -/
theorem prop_K_uniform (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 1 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
      ∀ k1 : ℤ, k1 ≤ ep_kk δ C → ∀ k2 : ℕ, k2 ≤ ep_kk δ C →
        (((mu p)[|Igt n]) (ep_box n δ h c k1 k2)).toReal ≤
          K * ((2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2) + η := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Mhat, hMp, hLP, Ω, mΩ, P, hP, Z, hZ, hρ⟩ :=
    ep_setup Shi Shi2 Sup MU MC ML MMA hSC MQ CBE hp0 hp1
  obtain ⟨K, hK, hKb⟩ := bm_last_cond hR hD hE hSM hGR hW hQ hp0 hp1 (C := 4 * C) (by linarith)
  refine ⟨K * C ^ 2 + 4 * C ^ 3, by positivity, fun δ hδ hδ2 η hη => ?_⟩
  set D := K * (8 * C ^ 2 + 1) + 1 with hDdef
  have hD0 : 0 < D := by positivity
  set t := min (min 1 (1 / (2 * C))) (η / (2 * D)) with ht
  have ht0 : 0 < t := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have htC : t ≤ 1 / (2 * C) := (min_le_left _ _).trans (min_le_right _ _)
  have htη : t * D ≤ η / 2 := by
    have := min_le_right (min 1 (1 / (2 * C))) (η / (2 * D))
    rw [← ht] at this
    calc t * D ≤ η / (2 * D) * D := mul_le_mul_of_nonneg_right this hD0.le
      _ = η / 2 := by field_simp
  obtain ⟨N₁, hN₁⟩ := hLP (t ^ 2 / 2) (by positivity) (4 * C) (by linarith)
  refine ⟨max N₁ ⌈16 * C ^ 2⌉₊, fun n hn h c hh1 hh2 hc1 k1 hk1 k2 hk2 => ?_⟩
  have hn16 : 16 * C ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  obtain ⟨hm1, hm2, hm3⟩ := ep_mh_range hδ hδ2 hC hn16 hh1 hh2
  set m := mh δ h with hmdef
  set u := (m : ℝ) / √(n : ℝ) with hudef
  have hu : 1 / (4 * C) ≤ u := by
    rw [hudef, le_div_iff₀ hsn]
    calc 1 / (4 * C) * √(n : ℝ) = √(n : ℝ) / (4 * C) := by ring
      _ ≤ m := hm1
  set x := (2 : ℝ) ^ k1 * δ with hx
  set y := (2 : ℝ) ^ k2 * δ with hy
  set X1 := x * h / √(n : ℝ) with hX1
  set w := y * h / √(n : ℝ) with hw
  set v₀ := (c : ℝ) / √(n : ℝ) with hv₀
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn0.le
  set A : Set (PathT × ℝ × ℝ) := {q | 1 - X1 ^ 2 ≤ q.2.1 ∧ |q.2.2 - v₀| ≤ w}
  set A' : Set (PathT × ℝ × ℝ) := {q | 1 - (X1 ^ 2 + t ^ 2) ≤ q.2.1 ∧ |q.2.2 - v₀| ≤ w + t ^ 2}
  have hA' : MeasurableSet A' := by
    apply IsClosed.measurableSet
    exact (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
      (isClosed_le (((continuous_snd.comp continuous_snd).sub continuous_const).abs)
        continuous_const)
  have hSA : ∀ X ∈ ep_box n δ h c k1 k2, X ∈ Igt n → (∀ k, Y X k ≠ .flex) →
      (negHalf (refl (ZnPath n X 1)), (KH X n m : ℝ) / n, (QH X n m : ℝ) / √(n : ℝ)) ∈ A := by
    rintro X ⟨h1, h2⟩ - -
    refine ⟨?_, ?_⟩
    · show 1 - X1 ^ 2 ≤ (KH X n m : ℝ) / n
      rw [hX1, div_pow, hsq, le_div_iff₀ hn0, sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
      have : (x * h) ^ 2 = ((2 : ℝ) ^ k1 * δ * h) ^ 2 := rfl
      linarith
    · show |(QH X n m : ℝ) / √(n : ℝ) - v₀| ≤ w
      rw [hv₀, hw, ← sub_div, abs_div, abs_of_pos hsn]
      exact div_le_div_of_nonneg_right h2 hsn.le
  have hth : Metric.thickening (2 * (t ^ 2 / 2)) A ⊆ A' := by
    intro q hq
    rw [Metric.mem_thickening_iff] at hq
    obtain ⟨q', ⟨hq1, hq2⟩, hd⟩ := hq
    obtain ⟨-, d2, d3⟩ := ep_dist_triple hd
    rw [abs_lt] at d2 d3
    refine ⟨by linarith, ?_⟩
    have := abs_le.1 hq2
    rw [abs_le]; constructor <;> linarith
  have hm1' : √(n : ℝ) / (4 * C) ≤ m := hm1
  have hLPn := hN₁ n (le_of_max_le_left hn) m hm1' hm2
  have key := ep_disc_transfer hn1 hm3 (by positivity) hLPn hA' hSA hth
  rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring] at key
  have hbox := ep_bm_box hρ (u := u) (K := K)
    (fun v ε₁ ε₂ h1 h2 => hKb P Z hZ _ hρ u v ε₁ ε₂ hu h1 h2)
    (a := X1 ^ 2 + t ^ 2) (v₀ := v₀) (w₀ := 0) (w := w + t ^ 2) (by positivity) (by positivity)
  have hpre : Mhat (lcPsi u ⁻¹' A') ≤ Mhat {γ | 1 - (X1 ^ 2 + t ^ 2) ≤ lcTau u γ ∧
      0 ≤ |lcV γ (lcTau u γ) - v₀| ∧ |lcV γ (lcTau u γ) - v₀| ≤ w + t ^ 2} :=
    measure_mono fun γ hγ => ⟨hγ.1, abs_nonneg _, hγ.2⟩
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hx4 : x ≤ 4 * C := ep_zpow_kk_le hδ hδ2 hC hk1
  have hy4 : y ≤ 4 * C := by
    have := ep_zpow_kk_le hδ hδ2 hC (k := (k2 : ℤ)) (by exact_mod_cast hk2)
    rwa [zpow_natCast] at this
  have hhn : (h : ℝ) / √(n : ℝ) ≤ C := by rw [div_le_iff₀ hsn]; exact hh2
  have hX0 : 0 ≤ X1 := by positivity
  have hXC : X1 ≤ x * C := by
    rw [hX1, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhn hx0
  have hwC : w ≤ y * C := by
    rw [hw, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhn hy0
  have hv : 1 / C ≤ v₀ := by
    rw [hv₀, le_div_iff₀ hsn, one_div_mul_eq_div]; exact hc1
  have hreal := ep_ku_real hK.le hC hx0 hy0 hx4 hy4 hX0 hXC (by positivity) hwC hv ht0 ht1 htC
  have hat : (if 1 ≤ X1 ^ 2 + t ^ 2 ∧ |v₀| ≤ w + t ^ 2 then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (if 1 ≤ X1 ^ 2 + t ^ 2 ∧ |v₀| ≤ w + t ^ 2 then 1 else 0) := by
    split_ifs <;> simp
  have htot : ((mu p)[|Igt n]) (ep_box n δ h c k1 k2) ≤ ENNReal.ofReal
      (K * √(X1 ^ 2 + t ^ 2) * (w + t ^ 2) +
        (if 1 ≤ X1 ^ 2 + t ^ 2 ∧ |v₀| ≤ w + t ^ 2 then 1 else 0) + t ^ 2) := by
    refine key.trans ?_
    rw [ENNReal.ofReal_add (by split_ifs <;> positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity), ← hat]
    gcongr
    exact hpre.trans hbox
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) htot).trans ?_
  have exy : x * y = (2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2 := by rw [hx, hy]; ring
  rw [← exy]
  nlinarith

set_option maxHeartbeats 1000000 in
include Shi Shi2 Sup MU MC ML MMA hSC MQ CBE hR hD hE hSM hGR hW hQ in
/-- **Lemma `prop-K-uniform`, second display (`eqn-K-uniform-zeta`).** Fix `C > 1` and `b > 0`.
For every `α > 0` (the `o_ζ(1)`) there is `ζ₀ > 0` such that for `ζ ∈ (0, ζ₀]`, `δ ∈ (0,1/2)` and
`η > 0` (the `o_n(1)`) there is `N` with: for `n ≥ N`, `h, c ∈ [n^{1/2}/C, C n^{1/2}]`,
`k₁, k₂ ≤ 𝕜_δ`, `P((K,Q) ∈ box(k₁,k₂), F_{n,b}^H(ζ) | I > n) ≤ α 2^{k₁+k₂} δ² + η`. -/
theorem prop_K_uniform_zeta (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 1 < C)
    {b : ℝ} (hb : 0 < b) :
    ∀ α : ℝ, 0 < α → ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
      ∀ k1 : ℤ, k1 ≤ ep_kk δ C → ∀ k2 : ℕ, k2 ≤ ep_kk δ C →
        (((mu p)[|Igt n]) (ep_box n δ h c k1 k2 ∩ ep_F n δ h b ζ)).toReal ≤
          α * ((2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2) + η := by
  have hC0 : 0 < C := by linarith
  obtain ⟨Mhat, hMp, hLP, Ω, mΩ, P, hP, Z, hZ, hρ⟩ :=
    ep_setup Shi Shi2 Sup MU MC ML MMA hSC MQ CBE hp0 hp1
  intro α hα
  set α' := α / C ^ 2 with hα'
  have hα'0 : 0 < α' := by positivity
  obtain ⟨ζ₁, hζ₁, hbad⟩ := bm_last_cond_bad hR hD hE hSM hGR hW hQ hp0 hp1 (C := 4 * C)
    (by linarith) (b := b / 2) (by positivity) P Z hZ _ hρ α' hα'0
  refine ⟨min (ζ₁ / 2) (1 / (32 * C)), by positivity, fun ζ hζ hζ0 δ hδ hδ2 η hη => ?_⟩
  have hζa : ζ ≤ ζ₁ / 2 := hζ0.trans (min_le_left _ _)
  have hζb : ζ ≤ 1 / (32 * C) := hζ0.trans (min_le_right _ _)
  obtain ⟨εs, hεs, hεs1, hsmall⟩ := ep_small_time hρ (b := b / 2) (η := η / 4) (by positivity)
    (by positivity)
  set D := α' * (8 * C ^ 2 + 1) + 1 with hDdef
  have hD0 : 0 < D := by positivity
  set t := min (min (min 1 (b / 2)) (min ζ εs)) (η / (2 * D)) with ht
  have ht0 : 0 < t := lt_min (lt_min (lt_min one_pos (by positivity)) (lt_min hζ hεs))
    (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have htb : t ≤ b / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have htζ : t ≤ ζ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htε : t ≤ εs := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htt : t ^ 2 ≤ t := by nlinarith
  have htη : t * D ≤ η / 2 := by
    have := min_le_right (min (min 1 (b / 2)) (min ζ εs)) (η / (2 * D))
    rw [← ht] at this
    calc t * D ≤ η / (2 * D) * D := mul_le_mul_of_nonneg_right this hD0.le
      _ = η / 2 := by field_simp
  obtain ⟨N₁, hN₁⟩ := hLP (t ^ 2 / 2) (by positivity) (4 * C) (by linarith)
  refine ⟨max N₁ ⌈16 * C ^ 2⌉₊, fun n hn h c hh1 hh2 hc1 k1 hk1 k2 hk2 => ?_⟩
  have hn16 : 16 * C ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  obtain ⟨hm1, hm2, hm3⟩ := ep_mh_range hδ hδ2 hC hn16 hh1 hh2
  set m := mh δ h with hmdef
  set u := (m : ℝ) / √(n : ℝ) with hudef
  have hu : 1 / (4 * C) ≤ u := by
    rw [hudef, le_div_iff₀ hsn]
    calc 1 / (4 * C) * √(n : ℝ) = √(n : ℝ) / (4 * C) := by ring
      _ ≤ m := hm1
  set x := (2 : ℝ) ^ k1 * δ with hx
  set y := (2 : ℝ) ^ k2 * δ with hy
  set X1 := x * h / √(n : ℝ) with hX1
  set w := y * h / √(n : ℝ) with hw
  set v₀ := (c : ℝ) / √(n : ℝ) with hv₀
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn0.le
  set A : Set (PathT × ℝ × ℝ) := {q | 1 - X1 ^ 2 ≤ q.2.1 ∧ |q.2.2 - v₀| ≤ w ∧
    ∃ s ∈ Icc (0 : ℝ) 1, s ≤ q.2.1 + 0 ∧ lcU q.1 s ≤ ζ ∧ b ≤ lcV q.1 s}
  set A' : Set (PathT × ℝ × ℝ) := {q | 1 - (X1 ^ 2 + t ^ 2) ≤ q.2.1 ∧
    |q.2.2 - v₀| ≤ w + t ^ 2 ∧
    ∃ s ∈ Icc (0 : ℝ) 1, s ≤ q.2.1 + t ^ 2 ∧ lcU q.1 s ≤ ζ + t ^ 2 ∧ b - t ^ 2 ≤ lcV q.1 s}
  have hA' : MeasurableSet A' := by
    apply IsClosed.measurableSet
    exact (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
      ((isClosed_le (((continuous_snd.comp continuous_snd).sub continuous_const).abs)
        continuous_const).inter (ep_isClosed_Fset _ _ _))
  have hSA : ∀ X ∈ ep_box n δ h c k1 k2 ∩ ep_F n δ h b ζ, X ∈ Igt n → (∀ k, Y X k ≠ .flex) →
      (negHalf (refl (ZnPath n X 1)), (KH X n m : ℝ) / n, (QH X n m : ℝ) / √(n : ℝ)) ∈ A := by
    rintro X ⟨⟨h1, h2⟩, i, hi1, hiK, hiC, hiH⟩ hI hX
    have hKn : KH X n m ≤ n := (ep_KH_le X n m).trans (Nat.sub_le _ _)
    have hin : i ≤ n := hiK.trans hKn
    obtain ⟨hlU, hlV⟩ := lc_lattice hn1 hX hI hin
    refine ⟨?_, ?_, (i : ℝ) / n, ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩
    · show 1 - X1 ^ 2 ≤ (KH X n m : ℝ) / n
      rw [hX1, div_pow, hsq, le_div_iff₀ hn0, sub_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
      have : (x * h) ^ 2 = ((2 : ℝ) ^ k1 * δ * h) ^ 2 := rfl
      linarith
    · show |(QH X n m : ℝ) / √(n : ℝ) - v₀| ≤ w
      rw [hv₀, hw, ← sub_div, abs_div, abs_of_pos hsn]
      exact div_le_div_of_nonneg_right h2 hsn.le
    · rw [div_le_one hn0]; exact_mod_cast hin
    · show (i : ℝ) / n ≤ (KH X n m : ℝ) / n + 0
      rw [add_zero]; exact div_le_div_of_nonneg_right (by exact_mod_cast hiK) hn0.le
    · show lcU (negHalf (refl (ZnPath n X 1))) ((i : ℝ) / n) ≤ ζ
      rw [hlU, div_le_iff₀ hsn]; exact hiH
    · show b ≤ lcV (negHalf (refl (ZnPath n X 1))) ((i : ℝ) / n)
      rw [hlV, le_div_iff₀ hsn]; exact hiC
  have hth : Metric.thickening (2 * (t ^ 2 / 2)) A ⊆ A' := by
    intro q hq
    rw [Metric.mem_thickening_iff] at hq
    obtain ⟨q', ⟨hq1, hq2, s, hs, hs1, hs2, hs3⟩, hd⟩ := hq
    obtain ⟨d1, d2, d3⟩ := ep_dist_triple hd
    rw [abs_lt] at d2 d3
    have e1 := abs_le.1 (ep_dist_fst_le q.1 q'.1 s)
    have e2 := abs_le.1 (ep_dist_snd_le q.1 q'.1 s)
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring] at d1 d2 d3
    refine ⟨by linarith, ?_, s, hs, by linarith, by linarith, by linarith⟩
    have := abs_le.1 hq2
    rw [abs_le]; constructor <;> linarith
  have hm1' : √(n : ℝ) / (4 * C) ≤ m := hm1
  have hLPn := hN₁ n (le_of_max_le_left hn) m hm1' hm2
  have key := ep_disc_transfer hn1 hm3 (by positivity) hLPn hA' hSA hth
  rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring] at key
  have hζu : ζ + t ^ 2 < u := by
    have : 1 / (32 * C) < 1 / (4 * C) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have : 1 / (32 * C) * 2 < 1 / (4 * C) := by
      rw [show 1 / (32 * C) * 2 = 1 / (16 * C) by field_simp; norm_num]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hbox := ep_bm_boxF hρ (u := u) (a := X1 ^ 2 + t ^ 2) (v₀ := v₀) (w := w + t ^ 2)
    (e := t ^ 2) (ζ' := ζ + t ^ 2) (b' := b - t ^ 2) (by positivity) hζu
  have hpre : Mhat (lcPsi u ⁻¹' A') ≤ Mhat {γ | 1 - (X1 ^ 2 + t ^ 2) ≤ lcTau u γ ∧
      |lcV γ (lcTau u γ) - v₀| ≤ w + t ^ 2 ∧ ∃ s ∈ Icc (0 : ℝ) 1, s ≤ lcTau u γ + t ^ 2 ∧
        lcU γ s ≤ ζ + t ^ 2 ∧ b - t ^ 2 ≤ lcV γ s} :=
    measure_mono fun γ hγ => hγ
  have hE1 : (Mhat.map ep_fwd) (Ehat u v₀ √(X1 ^ 2 + t ^ 2) (w + t ^ 2) ∩
      Fbad u (b - t ^ 2) (ζ + t ^ 2)) ≤
      ENNReal.ofReal (α' * √(X1 ^ 2 + t ^ 2) * (w + t ^ 2)) := by
    refine (measure_mono (Set.inter_subset_inter_right _
      (ep_Fbad_mono (b' := b / 2) (ζ' := 2 * ζ) (by linarith) (by linarith)))).trans ?_
    refine hbad (2 * ζ) (by positivity) (by linarith) ?_ u v₀ _ _ hu (by positivity) (by positivity)
    have : 1 / (32 * C) * 2 < 1 / (2 * (4 * C)) := by
      rw [show 1 / (32 * C) * 2 = 1 / (16 * C) by field_simp; norm_num]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hE2 : Mhat {γ | ∃ s ∈ Icc (0 : ℝ) (t ^ 2), b - t ^ 2 ≤ |lcV γ s|} ≤
      ENNReal.ofReal (η / 4) := by
    refine le_trans (measure_mono ?_) hsmall.le
    rintro γ ⟨s, hs, hsV⟩
    exact ⟨s, ⟨hs.1, hs.2.trans (htt.trans htε)⟩, le_trans (by linarith) hsV⟩
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hx4 : x ≤ 4 * C := ep_zpow_kk_le hδ hδ2 hC hk1
  have hy4 : y ≤ 4 * C := by
    have := ep_zpow_kk_le hδ hδ2 hC (k := (k2 : ℤ)) (by exact_mod_cast hk2)
    rwa [zpow_natCast] at this
  have hhn : (h : ℝ) / √(n : ℝ) ≤ C := by rw [div_le_iff₀ hsn]; exact hh2
  have hX0 : 0 ≤ X1 := by positivity
  have hXC : X1 ≤ x * C := by
    rw [hX1, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhn hx0
  have hwC : w ≤ y * C := by
    rw [hw, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhn hy0
  have hreal := ep_ku_real2 hα'0.le hC hx0 hy0 hx4 hy4 hX0 hXC (by positivity) hwC ht0 ht1
  have htot : ((mu p)[|Igt n]) (ep_box n δ h c k1 k2 ∩ ep_F n δ h b ζ) ≤ ENNReal.ofReal
      (α' * √(X1 ^ 2 + t ^ 2) * (w + t ^ 2) + η / 4 + t ^ 2) := by
    refine key.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    exact hpre.trans (hbox.trans (add_le_add hE1 hE2))
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) htot).trans ?_
  have exy : x * y = (2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2 := by rw [hx, hy]; ring
  have eα : α' * C ^ 2 = α := by rw [hα']; field_simp
  rw [← exy, ← eα]
  nlinarith

end ku

end ku_all

section sums_all
open AO

variable {p : unitInterval}

/-- **Ratio decomposition.** If `P(E | X_1…X_K = y, I > n) ≤ B` for every realization `y ∈ G`, then
`P(E, X_1…X_K ∈ G) ≤ B · P(X_1…X_K ∈ G, I > n)`. -/
lemma ep_ratio_le {n h c m : ℕ} {G : Set (List Sym)} (hG : ∀ y ∈ G, 0 < y.length) {B : ℝ≥0∞}
    (hB : ∀ y ∈ G, (mu p)[LocalEvent n h c | AK n m y ∩ {X | (n : ℕ∞) < Itime X}] ≤ B) :
    mu p (LocalEvent n h c ∩ ⋃ y ∈ G, AK n m y) ≤
      B * mu p ((⋃ y ∈ G, AK n m y) ∩ {X | (n : ℕ∞) < Itime X}) := by
  set I : Set Seq := {X | (n : ℕ∞) < Itime X}
  have hI : MeasurableSet I := measurableSet_Iev n
  have hc : G.Countable := Set.to_countable _
  have e1 : LocalEvent n h c ∩ ⋃ y ∈ G, AK n m y = ⋃ y ∈ G, (AK n m y ∩ I) ∩ LocalEvent n h c := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hE, y, hy, hA⟩; exact ⟨y, hy, ⟨hA, LocalEvent_sub_Iev n h c hE⟩, hE⟩
    · rintro ⟨y, hy, ⟨hA, -⟩, hE⟩; exact ⟨hE, y, hy, hA⟩
  have e2 : (⋃ y ∈ G, AK n m y) ∩ I = ⋃ y ∈ G, (AK n m y ∩ I) := Set.iUnion₂_inter _ _
  have hdisj : G.PairwiseDisjoint fun y => AK n m y ∩ I := by
    intro y _ z _ hyz
    exact Set.disjoint_left.2 fun X hx hz => hyz (AK_disj hx.1 hz.1)
  rw [e1, e2, measure_biUnion hc hdisj fun y hy => (measurableSet_AK (hG y hy)).inter hI,
    ← ENNReal.tsum_mul_left]
  refine (measure_biUnion_le _ hc _).trans (ENNReal.tsum_le_tsum fun y => ?_)
  rw [← cond_mul_eq_inter ((measurableSet_AK (hG y y.2)).inter hI) _ (mu p)]
  gcongr; exact hB y y.2

/-! ### The `H`/`C` symmetry and the reduction in `prop-bdy-regularity` -/

lemma ep_Igt_of_LE {n h c : ℕ} {X : Seq} (hE : X ∈ LocalEvent n h c) : X ∈ Igt n :=
  fun _ _ hin => noOrd_mono X hin hE.1

/-- `eqn-bdy-reg-reduce`, pointwise. On `E_n^{h,c}`, if `Q_{n,m_c}^C < ζ n^{1/2} ≤ m_h` (with
`Q^C` the `Q^H` of the swapped word), then `Q_{n,m_h}^H ≥ m_c` and `F_{n,b}^H(ζ)` occurs for any
`b` with `b n^{1/2} ≤ m_c`. -/
lemma ep_bdy_reduce {n h c mH mC : ℕ} {X : Seq} (hE : X ∈ LocalEvent n h c) (hmH : 1 ≤ mH)
    (hmHh : mH < h) (hmC : 1 ≤ mC) (hmCc : mC < c) {ζ b : ℝ}
    (hQ : (QH (swapSeq X) n mC : ℝ) < ζ * √(n : ℝ)) (hζ : ζ * √(n : ℝ) ≤ mH)
    (hb : b * √(n : ℝ) ≤ mC) :
    mC ≤ QH X n mH ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ KH X n mH ∧ b * √(n : ℝ) ≤ cB (window X 1 i) .C ∧
      (cB (window X 1 i) .H : ℝ) ≤ ζ * √(n : ℝ) := by
  have hY : swapSeq X ∈ LocalEvent n c h := LocalEvent_swap.2 hE
  have hIX := ep_Igt_of_LE hE
  have hIY := ep_Igt_of_LE hY
  have hXh : cB (window X 1 n) .H = h := hE.2.1
  have hYc : cB (window (swapSeq X) 1 n) .H = c := hY.2.1
  obtain ⟨hK0, hKn, hKm, hKa⟩ := KH_last hIX hmH (by omega)
  obtain ⟨hK0', hKn', hKm', hKa'⟩ := KH_last hIY hmC (by omega)
  set K := KH X n mH
  set K' := KH (swapSeq X) n mC
  have eQ' : QH (swapSeq X) n mC = cB (window X 1 K') .H := by
    unfold QH; exact cB_swap_C X 1 K'
  have hC' : cB (window X 1 K') .C = mC := by rw [← cB_swap_H]; exact hKm'
  rw [eQ'] at hQ
  have hKK : K' ≤ K := by
    by_contra hlt; push Not at hlt
    have := hKa K' hlt (by omega)
    have : ((mH + 1 : ℕ) : ℝ) ≤ cB (window X 1 K') .H := by exact_mod_cast this
    push_cast at this
    linarith
  refine ⟨?_, K', hK0', hKK, by rw [hC']; exact hb, hQ.le⟩
  show mC ≤ cB (window X 1 K) .C
  rcases hKK.lt_or_eq with hlt | heq
  · have := hKa' K hlt (by omega)
    rw [cB_swap_H] at this
    omega
  · rw [← heq, hC']

/-- `E_n^{h,c} = ∅` unless `n + h + c` is even. -/
lemma ep_LE_parity {n h c : ℕ} {X : Seq} (hE : X ∈ LocalEvent n h c) : Even (n + h + c) := by
  have hw : window X 1 n = reduce (pref X n) := by
    have := window_Cyl (mem_Cyl_pref X n); rwa [pref_length] at this
  have hp1 := Sheffield.Proved.SE.parity_reduce (pref X n)
  rw [← hw, hE.1, burgers_length, pref_length] at hp1
  have e1 : (window X 1 n).burgers.count .H = h := hE.2.1
  have e2 : (window X 1 n).burgers.count .C = c := hE.2.2
  rw [e1, e2] at hp1
  simpa [add_assoc] using hp1

/-! ### Summability of the endpoint weights -/

lemma ep_exp_le2 {y : ℝ} (hy : 0 < y) : exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 2
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  linarith

lemma ep_exp_le6 {y : ℝ} (hy : 0 < y) : exp (-y) ≤ 6 / y ^ 3 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 3
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
  linarith

lemma ep_pow_cmp {b d : ℕ} {r₁ r₂ s₁ s₂ : ℝ} (h1 : 0 ≤ r₁) (h1' : r₁ ≤ s₁) (h2 : 0 ≤ r₂)
    (h2' : r₂ ≤ s₂) : r₁ ^ b * r₂ ^ d ≤ s₁ ^ b * s₂ ^ d :=
  mul_le_mul (pow_le_pow_left₀ h1 h1' b) (pow_le_pow_left₀ h2 h2' d) (by positivity)
    (by positivity [h1.trans h1'])

/-- Majorant of the weights for `k₁ = a ≥ 0`: both `ER(a, b)` and `2^{a+b} ER(a, b)` are at most
`c (3/4)^a (3/4)^b`. -/
lemma ep_maj_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (a b : ℕ) :
    ep_ER a₀ a b ≤ (1 + 2 / a₀ ^ 2) * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) ∧
      (2 : ℝ) ^ a * 2 ^ b * ep_ER a₀ a b ≤ (1 + 2 / a₀ ^ 2) * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) := by
  rw [ep_ER_eq, if_pos (by positivity), zpow_natCast]
  set Y : ℝ := 2 ^ a with hY
  set Z : ℝ := 2 ^ b with hZ
  have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
  set E := exp (-a₀ * (Z ^ 2 / Y ^ 2))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hc : 1 ≤ 1 + 2 / a₀ ^ 2 := by have : 0 ≤ 2 / a₀ ^ 2 := by positivity
                                     linarith
  have hW : Y * Z * ((Y ^ 3)⁻¹ * E) = Z / Y ^ 2 * E := by field_simp
  have hER : (Y ^ 3)⁻¹ * E ≤ Y * Z * ((Y ^ 3)⁻¹ * E) := by
    have : 0 ≤ (Y ^ 3)⁻¹ * E := by positivity
    nlinarith [one_le_mul_of_one_le_of_one_le hY1 hZ1]
  suffices hWb : Z / Y ^ 2 * E ≤ (1 + 2 / a₀ ^ 2) * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) by
    rw [hW] at hER; exact ⟨hER.trans hWb, by rw [hW]; exact hWb⟩
  rcases le_or_gt b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ a₀ * (Z ^ 2 / Y ^ 2) := by positivity
      linarith)
    have e1 : Z / Y ^ 2 = (1 / 2 : ℝ) ^ b * (1 / 4 : ℝ) ^ d := by
      rw [hY, hZ, pow_add, show (1 / 4 : ℝ) = 1 / 2 ^ 2 by norm_num]
      simp only [one_div_pow, ← pow_mul]; field_simp; ring
    have e2 : (3 / 4 : ℝ) ^ (b + d) * (3 / 4 : ℝ) ^ b = (9 / 16 : ℝ) ^ b * (3 / 4 : ℝ) ^ d := by
      rw [pow_add, show (9 / 16 : ℝ) = 3 / 4 * (3 / 4) by norm_num, mul_pow]; ring
    calc Z / Y ^ 2 * E ≤ Z / Y ^ 2 * 1 := mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = (1 / 2 : ℝ) ^ b * (1 / 4 : ℝ) ^ d := by rw [mul_one, e1]
      _ ≤ (9 / 16 : ℝ) ^ b * (3 / 4 : ℝ) ^ d := ep_pow_cmp (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
      _ ≤ _ := by rw [e2]; exact le_mul_of_one_le_left (by positivity) hc
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have hz : 0 < a₀ * (Z ^ 2 / Y ^ 2) := by positivity
    have hE2 : E ≤ 2 / (a₀ * (Z ^ 2 / Y ^ 2)) ^ 2 := by
      have := ep_exp_le2 hz; rwa [neg_mul_eq_neg_mul] at this
    have e1 : Z / Y ^ 2 * (2 / (a₀ * (Z ^ 2 / Y ^ 2)) ^ 2) =
        2 / a₀ ^ 2 * ((1 / 2 : ℝ) ^ a * (1 / 8 : ℝ) ^ (d + 1)) := by
      rw [hY, hZ, show a + d + 1 = a + (d + 1) by ring, pow_add, show (1 / 8 : ℝ) = 1 / 2 ^ 3 by
        norm_num]
      simp only [one_div_pow, ← pow_mul]; field_simp; ring
    have e2 : (3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ (a + d + 1) =
        (9 / 16 : ℝ) ^ a * (3 / 4 : ℝ) ^ (d + 1) := by
      rw [show a + d + 1 = a + (d + 1) by ring, pow_add,
        show (9 / 16 : ℝ) = 3 / 4 * (3 / 4) by norm_num, mul_pow]; ring
    calc Z / Y ^ 2 * E ≤ Z / Y ^ 2 * (2 / (a₀ * (Z ^ 2 / Y ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = 2 / a₀ ^ 2 * ((1 / 2 : ℝ) ^ a * (1 / 8 : ℝ) ^ (d + 1)) := e1
      _ ≤ 2 / a₀ ^ 2 * ((9 / 16 : ℝ) ^ a * (3 / 4 : ℝ) ^ (d + 1)) := by
          gcongr ?_ * ?_
          exact ep_pow_cmp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := by
          rw [e2]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- For `k₁ < 0`: `exp(−a₀/Y² − a₀ Z/Y) ≤ exp(−a₀ Z)` where `Y = 2^{k₁} ≤ 1`. -/
lemma ep_exp_negk {a₀ Y Z : ℝ} (ha₀ : 0 < a₀) (hY0 : 0 < Y) (hY1 : Y ≤ 1) (hZ : 0 ≤ Z) :
    exp (-a₀ / Y ^ 2 - a₀ * (Z / Y)) ≤ exp (-(a₀ * Z)) := by
  apply Real.exp_le_exp.2
  have h1 : 0 ≤ a₀ / Y ^ 2 := by positivity
  have h2 : Z ≤ Z / Y := le_div_self hZ hY0 hY1
  have h3 : a₀ * Z ≤ a₀ * (Z / Y) := mul_le_mul_of_nonneg_left h2 ha₀.le
  have : -a₀ / Y ^ 2 = -(a₀ / Y ^ 2) := neg_div _ _
  linarith

/-- Majorant of the weights for `k₁ = −(a+1) < 0`. -/
lemma ep_maj_neg {a₀ : ℝ} (ha₀ : 0 < a₀) (a b : ℕ) :
    ep_ER a₀ (-((a : ℤ) + 1)) b ≤ (1 + 2 / a₀ ^ 2) * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) ∧
      (2 : ℝ) ^ (-((a : ℤ) + 1)) * 2 ^ b * ep_ER a₀ (-((a : ℤ) + 1)) b ≤
        (1 + 2 / a₀ ^ 2) * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) := by
  rw [ep_ER_eq, if_neg (by omega)]
  have eY : (2 : ℝ) ^ (-((a : ℤ) + 1)) = ((2 : ℝ) ^ (a + 1))⁻¹ := by
    rw [zpow_neg, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [eY]
  set G : ℝ := 2 ^ (a + 1) with hG
  set Z : ℝ := 2 ^ b with hZ
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hY0 : 0 < G⁻¹ := by positivity
  have hY1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hG1
  have hE := (ep_exp_negk ha₀ hY0 hY1 (by positivity : (0 : ℝ) ≤ Z)).trans
    (ep_exp_le2 (by positivity : 0 < a₀ * Z))
  set E := exp (-a₀ / G⁻¹ ^ 2 - a₀ * (Z / G⁻¹))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hc : 2 / a₀ ^ 2 ≤ 1 + 2 / a₀ ^ 2 := by linarith
  have hc0 : 0 ≤ 2 / a₀ ^ 2 := by positivity
  have e1 : G⁻¹ * (2 / (a₀ * Z) ^ 2) = 2 / a₀ ^ 2 * ((1 / 2 : ℝ) ^ (a + 1) * (1 / 4 : ℝ) ^ b) := by
    rw [hG, hZ, show (1 / 4 : ℝ) = 1 / 2 ^ 2 by norm_num]
    simp only [one_div_pow, ← pow_mul]; field_simp; ring
  have e2 : G⁻¹ * Z * (G⁻¹ * (2 / (a₀ * Z) ^ 2)) =
      2 / a₀ ^ 2 * ((1 / 4 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ b) := by
    rw [hG, hZ, show (1 / 4 : ℝ) = 1 / 2 ^ 2 by norm_num]
    simp only [one_div_pow, ← pow_mul]; field_simp; ring
  have p1 : (1 / 2 : ℝ) ^ (a + 1) * (1 / 4 : ℝ) ^ b ≤ (3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b := by
    rw [pow_succ]
    have := ep_pow_cmp (b := a) (d := b) (r₁ := 1 / 2) (s₁ := 3 / 4) (r₂ := 1 / 4) (s₂ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ b := by positivity
    nlinarith
  have p2 : (1 / 4 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ b ≤ (3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b := by
    rw [pow_succ]
    have := ep_pow_cmp (b := a) (d := b) (r₁ := 1 / 4) (s₁ := 3 / 4) (r₂ := 1 / 2) (s₂ := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h0 : 0 ≤ (1 / 4 : ℝ) ^ a * (1 / 2 : ℝ) ^ b := by positivity
    nlinarith
  have hM : 0 ≤ (3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b := by positivity
  constructor
  · calc G⁻¹ * E ≤ G⁻¹ * (2 / (a₀ * Z) ^ 2) := mul_le_mul_of_nonneg_left hE hY0.le
      _ = _ := e1
      _ ≤ 2 / a₀ ^ 2 * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) := mul_le_mul_of_nonneg_left p1 hc0
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hM
  · calc G⁻¹ * Z * (G⁻¹ * E) ≤ G⁻¹ * Z * (G⁻¹ * (2 / (a₀ * Z) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hY0.le) (by positivity)
      _ = _ := e2
      _ ≤ 2 / a₀ ^ 2 * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) := mul_le_mul_of_nonneg_left p2 hc0
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hM

/-- The top band `k₂ = 𝕜_δ`: `ER(k₁, 𝕜_δ) ≤ (2/a₀² + 6/a₀³) δ³` when `2 ≤ 2^{𝕜_δ} δ`. -/
lemma ep_top {a₀ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) {kk : ℕ} (hkk : 2 ≤ (2 : ℝ) ^ kk * δ)
    {k1 : ℤ} (hk1 : k1 ≤ kk) : ep_ER a₀ k1 kk ≤ (2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ ^ 3 := by
  rw [ep_ER_eq]
  set Z : ℝ := 2 ^ kk with hZ
  have hZ0 : 0 < Z := by positivity
  have hZδ3 : 8 ≤ Z ^ 3 * δ ^ 3 := by
    rw [← mul_pow]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hkk 3]
  have hc1 : 0 ≤ 2 / a₀ ^ 2 := by positivity
  have hc2 : 0 ≤ 6 / a₀ ^ 3 := by positivity
  split_ifs with h0
  · set Y : ℝ := 2 ^ k1 with hY
    have hY0 : 0 < Y := by positivity
    have hYZ : Y ≤ Z := by
      rw [hY, hZ, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hk1
    have hz : 0 < a₀ * (Z ^ 2 / Y ^ 2) := by positivity
    have hE2 : exp (-a₀ * (Z ^ 2 / Y ^ 2)) ≤ 2 / (a₀ * (Z ^ 2 / Y ^ 2)) ^ 2 := by
      have := ep_exp_le2 hz; rwa [neg_mul_eq_neg_mul] at this
    have e1 : (Y ^ 3)⁻¹ * (2 / (a₀ * (Z ^ 2 / Y ^ 2)) ^ 2) = 2 / a₀ ^ 2 * (Y / Z ^ 4) := by
      field_simp
    have hYZ4 : Y / Z ^ 4 ≤ δ ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
      nlinarith
    calc (Y ^ 3)⁻¹ * exp (-a₀ * (Z ^ 2 / Y ^ 2)) ≤ (Y ^ 3)⁻¹ * (2 / (a₀ * (Z ^ 2 / Y ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = 2 / a₀ ^ 2 * (Y / Z ^ 4) := e1
      _ ≤ 2 / a₀ ^ 2 * δ ^ 3 := mul_le_mul_of_nonneg_left hYZ4 hc1
      _ ≤ _ := by nlinarith [pow_pos hδ 3]
  · push Not at h0
    set Y : ℝ := 2 ^ k1 with hY
    have hY0 : 0 < Y := by positivity
    have hY1 : Y ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h0.le
    have hE := (ep_exp_negk ha₀ hY0 hY1 hZ0.le).trans (ep_exp_le6 (by positivity : 0 < a₀ * Z))
    have e1 : 6 / (a₀ * Z) ^ 3 = 6 / a₀ ^ 3 * (1 / Z ^ 3) := by field_simp
    have hZ3 : 1 / Z ^ 3 ≤ δ ^ 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc Y * exp (-a₀ / Y ^ 2 - a₀ * (Z / Y)) ≤ 1 * (6 / (a₀ * Z) ^ 3) :=
          mul_le_mul hY1 hE (by positivity) zero_le_one
      _ = 6 / a₀ ^ 3 * (1 / Z ^ 3) := by rw [one_mul, e1]
      _ ≤ 6 / a₀ ^ 3 * δ ^ 3 := mul_le_mul_of_nonneg_left hZ3 hc2
      _ ≤ _ := by nlinarith [pow_pos hδ 3]

/-! ### The cells cover all realizations -/

lemma ep_kk_pos {δ C : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hC : 1 < C) : 1 ≤ ep_kk δ C := by
  obtain ⟨h1, -⟩ := ep_kk_spec (C := C) hδ
  by_contra h0; push Not at h0
  have : ep_kk δ C = 0 := by omega
  rw [this, pow_zero] at h1; linarith

lemma ep_four_zpow (k : ℤ) : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
  rw [zpow_mul]; norm_num

/-- Every `(r, l)` with `r < n` lies in some cell `(k₁, k₂)`, `−⌈δh⌉ ≤ k₁ ≤ 𝕜_δ`, `k₂ ≤ 𝕜_δ`. -/
lemma ep_cover {n h c r l : ℕ} (hr : r < n) {δ C : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hC : 1 < C) (hh : 0 < h) (hn : (n : ℝ) ≤ C ^ 2 * (h : ℝ) ^ 2) :
    ∃ k1 : ℤ, -((⌈δ * h⌉₊ : ℕ) : ℤ) ≤ k1 ∧ k1 ≤ ep_kk δ C ∧
      ∃ k2 : ℕ, k2 ≤ ep_kk δ C ∧ ep_cellP n δ h c (ep_kk δ C) k1 k2 r l := by
  have hC0 : 0 < C := by linarith
  set kk := ep_kk δ C
  have hkk1 := ep_kk_pos hδ hδ2 hC
  obtain ⟨hkkC, -⟩ := ep_kk_spec (C := C) hδ
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set D := δ * h with hD
  have hD0 : 0 < D := by positivity
  have hnr : (1 : ℝ) ≤ (n : ℝ) - r := by
    have : r + 1 ≤ n := hr
    have : ((r + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  set X := ((n : ℝ) - r) / D ^ 2 with hX
  have hX0 : 0 < X := by positivity
  obtain ⟨j, hj1, hj2⟩ := exists_mem_Ioc_zpow hX0 (by norm_num : (1 : ℝ) < 4)
  have hDsq : δ ^ 2 * (h : ℝ) ^ 2 = D ^ 2 := by rw [hD]; ring
  have hlo : (4 : ℝ) ^ j * D ^ 2 < (n : ℝ) - r := by rwa [hX, lt_div_iff₀ (by positivity)] at hj1
  have hhi : (n : ℝ) - r ≤ (4 : ℝ) ^ (j + 1) * D ^ 2 := by
    rwa [hX, div_le_iff₀ (by positivity)] at hj2
  refine ⟨j + 1, ?_, ?_, ?_⟩
  · -- lower range
    by_contra hlt; push Not at hlt
    set L := ⌈δ * h⌉₊
    have hL : D ≤ (L : ℝ) := Nat.le_ceil _
    have hL2 : (L : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self
    have h4 : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ (-(L : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4' : (4 : ℝ) ^ (-(L : ℤ)) * D ^ 2 < 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity), mul_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 L, pow_mul]
      exact pow_lt_pow_left₀ (hL.trans_lt hL2) hD0.le (by norm_num)
    nlinarith [pow_pos hD0 2]
  · -- upper range
    have hXC : X ≤ C ^ 2 / δ ^ 2 := by
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n : ℝ) - r ≤ n := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
                                   linarith
      rw [hD]; nlinarith
    have h4kk : C ^ 2 / δ ^ 2 < (4 : ℝ) ^ (kk : ℤ) := by
      rw [zpow_natCast, div_lt_iff₀ (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        mul_comm 2 kk, pow_mul]
      nlinarith
    have : (4 : ℝ) ^ j < (4 : ℝ) ^ (kk : ℤ) := hj1.trans_le hXC |>.trans h4kk
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).1 this
    omega
  · -- the `l` coordinate
    have hc1 : (2 : ℝ) ^ (2 * ((j + 1) - 1)) * δ ^ 2 * (h : ℝ) ^ 2 ≤ (n : ℝ) - r := by
      rw [show j + 1 - 1 = j by ring, ep_four_zpow, mul_assoc, hDsq]; exact hlo.le
    have hc2 : (n : ℝ) - r ≤ (2 : ℝ) ^ (2 * (j + 1)) * δ ^ 2 * (h : ℝ) ^ 2 := by
      rw [ep_four_zpow, mul_assoc, hDsq]; exact hhi
    by_cases hl : |(l : ℝ) - c| ≤ δ * h
    · exact ⟨0, Nat.zero_le _, hc1, hc2, fun _ => hl, fun h1 => absurd h1 (by norm_num),
        fun h0 => absurd h0.symm (by omega)⟩
    · push Not at hl
      set Z := |(l : ℝ) - c| / D with hZ
      have hZ1 : 1 < Z := by rw [hZ, one_lt_div hD0]; exact hl
      obtain ⟨j₂, hj₂1, hj₂2⟩ := exists_mem_Ioc_zpow (by linarith : 0 < Z)
        (by norm_num : (1 : ℝ) < 2)
      have hj₂0 : 0 ≤ j₂ := by
        by_contra hneg; push Not at hneg
        have : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [zpow_zero] at this; linarith
      have hlo2 : (2 : ℝ) ^ j₂ * D < |(l : ℝ) - c| := by rwa [hZ, lt_div_iff₀ hD0] at hj₂1
      have hhi2 : |(l : ℝ) - c| ≤ (2 : ℝ) ^ (j₂ + 1) * D := by rwa [hZ, div_le_iff₀ hD0] at hj₂2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = j₂ + 1 := ⟨(j₂ + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
      have ht1 : 1 ≤ t := by omega
      by_cases htk : t < kk
      · refine ⟨t, htk.le, hc1, hc2, fun h0 => absurd h0 (by omega), fun _ _ => ⟨?_, ?_⟩,
          fun h0 => absurd h0 (by omega)⟩
        · rw [ht, show j₂ + 1 - 1 = j₂ by ring, mul_assoc]; exact hlo2.le
        · rw [ht, mul_assoc]; exact hhi2
      · push Not at htk
        refine ⟨kk, le_rfl, hc1, hc2, fun h0 => absurd h0 (by omega),
          fun _ h => absurd h (lt_irrefl _), fun _ => ?_⟩
        have : (2 : ℝ) ^ ((kk : ℤ) - 1) ≤ (2 : ℝ) ^ j₂ :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [mul_assoc]
        nlinarith

/-! ### Geometric sums and prefix events -/

lemma ep_geom_le (N : ℕ) : ∑ a ∈ Finset.range N, (3 / 4 : ℝ) ^ a ≤ 4 := by
  rw [geom_sum_eq (by norm_num)]
  have : 0 ≤ (3 / 4 : ℝ) ^ N := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

lemma ep_double_le {N₁ N₂ : ℕ} {f : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ a b, f a b ≤ c * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b)) :
    ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, f a b ≤ 16 * c := by
  calc ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, f a b ≤
        ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, c * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hf a b
    _ = c * ((∑ a ∈ Finset.range N₁, (3 / 4 : ℝ) ^ a) * ∑ b ∈ Finset.range N₂, (3 / 4 : ℝ) ^ b) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ ≤ c * (4 * 4) := by
        gcongr
        all_goals first
          | exact ep_geom_le _
          | exact Finset.sum_nonneg fun _ _ => by positivity
    _ = 16 * c := by ring

/-- On `AK n m y`, the window `X(1, i)`, `i ≤ |y|`, is determined by `y`. -/
lemma ep_window_AK {n m : ℕ} {y : List Sym} {X X' : Seq} (hX : X ∈ AK n m y) (hX' : X' ∈ AK n m y)
    {i : ℕ} (hi : i ≤ y.length) : window X 1 i = window X' 1 i := by
  apply window_congr_Icc
  intro j hj
  simp only [Finset.mem_Icc] at hj
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
  have hk : k < y.length := by omega
  rw [hX.2 k hk, hX'.2 k hk]

lemma ep_F_AK {n : ℕ} {δ : ℝ} {h : ℕ} {b ζ : ℝ} {y : List Sym} {X X' : Seq}
    (hX : X ∈ AK n (mh δ h) y) (hX' : X' ∈ AK n (mh δ h) y) (hF : X ∈ ep_F n δ h b ζ) :
    X' ∈ ep_F n δ h b ζ := by
  obtain ⟨i, hi1, hiK, hiC, hiH⟩ := hF
  have hK : KH X n (mh δ h) = KH X' n (mh δ h) := hX.1.trans hX'.1.symm
  have hiy : i ≤ y.length := hX.1 ▸ hiK
  rw [ep_window_AK hX hX' hiy] at hiC hiH
  exact ⟨i, hi1, hK ▸ hiK, hiC, hiH⟩

lemma ep_QH_AK {n m : ℕ} {y : List Sym} {X : Seq} (hX : X ∈ AK n m y) :
    QH X n m = frkc y := by
  unfold QH frkc; rw [hX.1, window_Cyl hX.2]

/-- The per-cell ratio bound: if every `y ∈ G` has conditional probability at most `B` and
`⋃_{y ∈ G} AK y ⊆ S`, then `P(E ∩ ⋃_G AK) ≤ B · P(I > n) · P(S | I > n)`. -/
lemma ep_cell_bound {n h c m : ℕ} {G : Set (List Sym)} (hG : ∀ y ∈ G, 0 < y.length) {B : ℝ}
    (hB : ∀ y ∈ G, ((mu p)[LocalEvent n h c | AK n m y ∩ {X | (n : ℕ∞) < Itime X}]).toReal ≤ B)
    {S : Set Seq} (hS : ∀ y ∈ G, AK n m y ⊆ S) :
    mu p (LocalEvent n h c ∩ ⋃ y ∈ G, AK n m y) ≤
      ENNReal.ofReal B * (mu p (Igt n) * ((mu p)[|Igt n]) S) := by
  have hB' : ∀ y ∈ G, (mu p)[LocalEvent n h c | AK n m y ∩ {X | (n : ℕ∞) < Itime X}] ≤
      ENNReal.ofReal B := fun y hy => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hB y hy)
  refine (ep_ratio_le hG hB').trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have eI : {X : Seq | (n : ℕ∞) < Itime X} = Igt n := by
    ext X; rw [Set.mem_ofPred_eq, lt_Itime_iff, Igt_eq]; rfl
  rw [eI, cond_apply (measurableSet_Igt n), ← mul_assoc, ENNReal.mul_inv_cancel
    (kq_Igt_pos p n).ne' (measure_ne_top _ _), one_mul, Set.inter_comm]
  exact measure_mono (Set.inter_subset_inter_right _ (Set.iUnion₂_subset hS))

end sums_all

section bdy_all
open AO
variable {p : unitInterval}

/-- The words of `G` in the cell `(k₁, k₂)`. -/
def ep_Gc (n : ℕ) (δ : ℝ) (h c kk : ℕ) (G : Set (List Sym)) (k1 : ℤ) (k2 : ℕ) : Set (List Sym) :=
  {y | y ∈ G ∧ ep_cellP n δ h c kk k1 k2 y.length (frkc y)}

set_option maxHeartbeats 1000000 in
/-- **The cell sum.** Decompose `P(E ∩ {X_1…X_K ∈ G})` over the cells, bound each cell by
(endpoint realization) × (cell probability given `I > n`), and the top band `k₂ = 𝕜_δ` at once. -/
lemma ep_cell_sum {n h c : ℕ} {δ C a₀ KE ζE β η : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hC : 1 < C) (ha₀ : 0 < a₀) (hKE : 0 < KE) (hh : 0 < h)
    (hn : (n : ℝ) ≤ C ^ 2 * (h : ℝ) ^ 2) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (bad : ℤ → ℕ → Prop) (G : Set (List Sym))
    (hG : ∀ y ∈ G, 0 < y.length ∧ y.length < n ∧ ζE * √(n : ℝ) ≤ frkc y)
    (hGbad : ∀ y ∈ G, ∀ k1 k2, ep_cellP n δ h c (ep_kk δ C) k1 k2 y.length (frkc y) →
      k2 < ep_kk δ C → bad k1 k2)
    (hE : ∀ k1 : ℤ, k1 ≤ ep_kk δ C → ∀ k2 : ℕ, k2 ≤ ep_kk δ C → ∀ y : List Sym,
      ep_cellP n δ h c (ep_kk δ C) k1 k2 y.length (frkc y) → ζE * √(n : ℝ) ≤ frkc y →
      ((mu p)[LocalEvent n h c | AK n (mh δ h) y ∩ {X | (n : ℕ∞) < Itime X}]).toReal ≤
        KE * ep_ER a₀ k1 k2 / (δ ^ 2 * n))
    (S : ℤ → ℕ → Set Seq)
    (hS : ∀ y ∈ G, ∀ k1 k2, ep_cellP n δ h c (ep_kk δ C) k1 k2 y.length (frkc y) →
      k2 < ep_kk δ C → AK n (mh δ h) y ⊆ S k1 k2)
    (hP : ∀ k1 : ℤ, k1 ≤ ep_kk δ C → ∀ k2 : ℕ, k2 < ep_kk δ C →
      (((mu p)[|Igt n]) (S k1 k2)).toReal ≤ β * ((2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2) + η) :
    (mu p (LocalEvent n h c ∩ ⋃ y ∈ G, AK n (mh δ h) y)).toReal ≤
      KE * (mu p (Igt n)).toReal / n *
        (∑ a ∈ Finset.range (ep_kk δ C + 1), ∑ b ∈ Finset.range (ep_kk δ C),
            (if bad a b then β * ((2 : ℝ) ^ (a : ℤ) * 2 ^ b * ep_ER a₀ a b) +
              η / δ ^ 2 * ep_ER a₀ a b else 0) +
          ∑ a ∈ Finset.range ⌈δ * h⌉₊, ∑ b ∈ Finset.range (ep_kk δ C),
            (if bad (-((a : ℤ) + 1)) b then
              β * ((2 : ℝ) ^ (-((a : ℤ) + 1)) * 2 ^ b * ep_ER a₀ (-((a : ℤ) + 1)) b) +
              η / δ ^ 2 * ep_ER a₀ (-((a : ℤ) + 1)) b else 0) +
          (2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ) := by
  set kk := ep_kk δ C with hkk
  set L := ⌈δ * h⌉₊ with hL
  set m := mh δ h
  set E := LocalEvent n h c
  set V := (mu p (Igt n)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hER0 := ep_ER_nonneg a₀
  set g : ℤ → ℕ → ℝ := fun k1 b => KE * V / n * (if bad k1 b then
    β * ((2 : ℝ) ^ k1 * 2 ^ b * ep_ER a₀ k1 b) + η / δ ^ 2 * ep_ER a₀ k1 b else 0) with hg
  have hg0 : ∀ k1 b, 0 ≤ g k1 b := fun k1 b => by
    simp only [hg]
    apply mul_nonneg (by positivity)
    split_ifs
    · exact add_nonneg (mul_nonneg hβ (mul_nonneg (by positivity) (hER0 _ _)))
        (mul_nonneg (by positivity) (hER0 _ _))
    · exact le_rfl
  -- the per-cell bound
  have hterm : ∀ k1 : ℤ, k1 ≤ kk → ∀ k2 : ℕ, k2 < kk →
      mu p (E ∩ ⋃ y ∈ ep_Gc n δ h c kk G k1 k2, AK n m y) ≤ ENNReal.ofReal (g k1 k2) := by
    intro k1 hk1 k2 hk2
    by_cases hb : bad k1 k2
    · have hc := ep_cell_bound (p := p) (n := n) (h := h) (c := c) (m := m)
        (G := ep_Gc n δ h c kk G k1 k2) (fun y hy => (hG y hy.1).1)
        (B := KE * ep_ER a₀ k1 k2 / (δ ^ 2 * n))
        (fun y hy => hE k1 hk1 k2 hk2.le y hy.2 (hG y hy.1).2.2) (S := S k1 k2)
        (fun y hy => hS y hy.1 k1 k2 hy.2 hk2)
      refine hc.trans ?_
      have hPk := hP k1 hk1 k2 hk2
      have hcS : ((mu p)[|Igt n]) (S k1 k2) ≤
          ENNReal.ofReal (β * ((2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2) + η) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ (S k1 k2))]
        exact ENNReal.ofReal_le_ofReal hPk
      have hVe : mu p (Igt n) = ENNReal.ofReal V := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [hVe]
      have hB0 : 0 ≤ KE * ep_ER a₀ k1 k2 / (δ ^ 2 * n) := by
        have := hER0 k1 k2; positivity
      calc ENNReal.ofReal (KE * ep_ER a₀ k1 k2 / (δ ^ 2 * n)) *
            (ENNReal.ofReal V * ((mu p)[|Igt n]) (S k1 k2)) ≤
          ENNReal.ofReal (KE * ep_ER a₀ k1 k2 / (δ ^ 2 * n)) *
            (ENNReal.ofReal V * ENNReal.ofReal (β * ((2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2) + η)) := by
            gcongr
        _ = ENNReal.ofReal (KE * ep_ER a₀ k1 k2 / (δ ^ 2 * n) *
            (V * (β * ((2 : ℝ) ^ k1 * 2 ^ k2 * δ ^ 2) + η))) := by
            rw [ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul hV0]
        _ = ENNReal.ofReal (g k1 k2) := by
            congr 1
            simp only [hg, if_pos hb]
            rcases Nat.eq_zero_or_pos n with h0 | hpos
            · simp [h0]
            · have : (n : ℝ) ≠ 0 := by positivity
              field_simp
    · have hempty : ep_Gc n δ h c kk G k1 k2 = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => hb (hGbad y hy.1 k1 k2 hy.2 hk2)
      rw [hempty]
      simp
  -- the top band
  set Gtop : Set (List Sym) := {y | y ∈ G ∧ ∃ k1 : ℤ, k1 ≤ kk ∧
    ep_cellP n δ h c kk k1 kk y.length (frkc y)} with hGtop
  have htop : mu p (E ∩ ⋃ y ∈ Gtop, AK n m y) ≤
      ENNReal.ofReal (KE * V / n * ((2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ)) := by
    obtain ⟨hkkC, -⟩ := ep_kk_spec (C := C) hδ
    have hkk2 : 2 ≤ (2 : ℝ) ^ kk * δ := by linarith
    have hc := ep_cell_bound (p := p) (n := n) (h := h) (c := c) (m := m) (G := Gtop)
      (fun y hy => (hG y hy.1).1) (B := KE * ((2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ ^ 3) / (δ ^ 2 * n))
      (fun y hy => by
        obtain ⟨hyG, k1, hk1, hcell⟩ := hy
        refine (hE k1 hk1 kk le_rfl y hcell (hG y hyG).2.2).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (ep_top ha₀ hδ hkk2 hk1) hKE.le)
      (S := Set.univ) (fun _ _ => Set.subset_univ _)
    refine hc.trans ?_
    have hVe : mu p (Igt n) = ENNReal.ofReal V := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hB0 : 0 ≤ KE * ((2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ ^ 3) / (δ ^ 2 * n) := by positivity
    calc ENNReal.ofReal (KE * ((2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ ^ 3) / (δ ^ 2 * n)) *
          (mu p (Igt n) * ((mu p)[|Igt n]) Set.univ) ≤
        ENNReal.ofReal (KE * ((2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ ^ 3) / (δ ^ 2 * n)) *
          (ENNReal.ofReal V * 1) := by
          rw [hVe]; gcongr; exact prob_le_one
      _ = ENNReal.ofReal (KE * V / n * ((2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ)) := by
          rw [mul_one, ← ENNReal.ofReal_mul hB0]
          congr 1
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · simp [h0]
          · have : (n : ℝ) ≠ 0 := by positivity
            field_simp
  -- the cover
  have hcov : E ∩ ⋃ y ∈ G, AK n m y ⊆
      ((⋃ a ∈ Finset.range (kk + 1), ⋃ b ∈ Finset.range kk,
          E ∩ ⋃ y ∈ ep_Gc n δ h c kk G a b, AK n m y) ∪
        (⋃ a ∈ Finset.range L, ⋃ b ∈ Finset.range kk,
          E ∩ ⋃ y ∈ ep_Gc n δ h c kk G (-((a : ℤ) + 1)) b, AK n m y)) ∪
        (E ∩ ⋃ y ∈ Gtop, AK n m y) := by
    rintro X ⟨hXE, hXU⟩
    simp only [Set.mem_iUnion, exists_prop] at hXU
    obtain ⟨y, hyG, hXy⟩ := hXU
    obtain ⟨k1, hk1L, hk1kk, k2, hk2, hcell⟩ :=
      ep_cover (c := c) (l := frkc y) (hG y hyG).2.1 hδ hδ2 hC hh hn
    rcases hk2.lt_or_eq with hlt | heq
    · left
      by_cases hk0 : 0 ≤ k1
      · left
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_range, Set.mem_inter_iff]
        refine ⟨k1.toNat, by omega, k2, hlt, hXE, y, ⟨hyG, ?_⟩, hXy⟩
        rwa [Int.toNat_of_nonneg hk0]
      · right
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_range, Set.mem_inter_iff]
        refine ⟨(-k1 - 1).toNat, by omega, k2, hlt, hXE, y, ⟨hyG, ?_⟩, hXy⟩
        rwa [show -(((-k1 - 1).toNat : ℤ) + 1) = k1 by omega]
    · right
      subst heq
      refine ⟨hXE, ?_⟩
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨y, ⟨hyG, k1, hk1kk, hcell⟩, hXy⟩
  have hsum1 : mu p (⋃ a ∈ Finset.range (kk + 1), ⋃ b ∈ Finset.range kk,
      E ∩ ⋃ y ∈ ep_Gc n δ h c kk G a b, AK n m y) ≤
      ENNReal.ofReal (∑ a ∈ Finset.range (kk + 1), ∑ b ∈ Finset.range kk, g a b) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hg0 _ _]
    refine Finset.sum_le_sum fun a ha => (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => hg0 _ _]
    refine Finset.sum_le_sum fun b hb => hterm a ?_ b (Finset.mem_range.1 hb)
    have := Finset.mem_range.1 ha; omega
  have hsum2 : mu p (⋃ a ∈ Finset.range L, ⋃ b ∈ Finset.range kk,
      E ∩ ⋃ y ∈ ep_Gc n δ h c kk G (-((a : ℤ) + 1)) b, AK n m y) ≤
      ENNReal.ofReal (∑ a ∈ Finset.range L, ∑ b ∈ Finset.range kk, g (-((a : ℤ) + 1)) b) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hg0 _ _]
    refine Finset.sum_le_sum fun a ha => (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => hg0 _ _]
    exact Finset.sum_le_sum fun b hb => hterm _ (by omega) b (Finset.mem_range.1 hb)
  have htotal : mu p (E ∩ ⋃ y ∈ G, AK n m y) ≤ ENNReal.ofReal
      (∑ a ∈ Finset.range (kk + 1), ∑ b ∈ Finset.range kk, g a b +
        ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range kk, g (-((a : ℤ) + 1)) b +
        KE * V / n * ((2 / a₀ ^ 2 + 6 / a₀ ^ 3) * δ)) := by
    have h1 : 0 ≤ ∑ a ∈ Finset.range (kk + 1), ∑ b ∈ Finset.range kk, g a b :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg0 _ _
    have h2 : 0 ≤ ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range kk, g (-((a : ℤ) + 1)) b :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg0 _ _
    rw [ENNReal.ofReal_add (add_nonneg h1 h2) (by positivity), ENNReal.ofReal_add h1 h2]
    calc mu p (E ∩ ⋃ y ∈ G, AK n m y) ≤ _ := measure_mono hcov
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hsum1 hsum2) htop
  refine (ENNReal.toReal_le_of_le_ofReal ?_ htotal).trans (le_of_eq ?_)
  · have h1 : 0 ≤ ∑ a ∈ Finset.range (kk + 1), ∑ b ∈ Finset.range kk, g a b :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg0 _ _
    have h2 : 0 ≤ ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range kk, g (-((a : ℤ) + 1)) b :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg0 _ _
    positivity
  · simp only [hg, mul_add, Finset.mul_sum]

/-- The sum of the cell weights, for any set of bad cells. -/
lemma ep_sum_le {a₀ β η' : ℝ} (ha₀ : 0 < a₀) (hβ : 0 ≤ β) (hη' : 0 ≤ η') (N₁ N₂ : ℕ)
    (bad : ℤ → ℕ → Prop) :
    ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂,
        (if bad a b then β * ((2 : ℝ) ^ (a : ℤ) * 2 ^ b * ep_ER a₀ a b) + η' * ep_ER a₀ a b
          else 0) ≤ 16 * ((1 + 2 / a₀ ^ 2) * (β + η')) ∧
    ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂,
        (if bad (-((a : ℤ) + 1)) b then
          β * ((2 : ℝ) ^ (-((a : ℤ) + 1)) * 2 ^ b * ep_ER a₀ (-((a : ℤ) + 1)) b) +
          η' * ep_ER a₀ (-((a : ℤ) + 1)) b else 0) ≤ 16 * ((1 + 2 / a₀ ^ 2) * (β + η')) := by
  have hc : 0 ≤ (1 + 2 / a₀ ^ 2) * (β + η') := by positivity
  constructor
  · refine ep_double_le hc fun a b => ?_
    obtain ⟨h1, h2⟩ := ep_maj_pos ha₀ a b
    rw [zpow_natCast]
    have hM : 0 ≤ (3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b := by positivity
    split_ifs
    · nlinarith [mul_le_mul_of_nonneg_left h2 hβ, mul_le_mul_of_nonneg_left h1 hη']
    · positivity
  · refine ep_double_le hc fun a b => ?_
    obtain ⟨h1, h2⟩ := ep_maj_neg ha₀ a b
    have hM : 0 ≤ (3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b := by positivity
    split_ifs
    · nlinarith [mul_le_mul_of_nonneg_left h2 hβ, mul_le_mul_of_nonneg_left h1 hη']
    · positivity

/-- Realizations in a cell with `k₂ < 𝕜_δ` lie in the box `ep_box`. -/
lemma ep_AK_sub_box {n : ℕ} {δ : ℝ} {h c kk : ℕ} {k1 : ℤ} {k2 : ℕ} {y : List Sym}
    (hcell : ep_cellP n δ h c kk k1 k2 y.length (frkc y)) (hk2 : k2 < kk) :
    AK n (mh δ h) y ⊆ ep_box n δ h c k1 k2 := by
  intro X hX
  obtain ⟨-, h2, h3, h4, -⟩ := hcell
  refine ⟨?_, ?_⟩
  · rw [hX.1]
    rw [ep_zpow2] at h2
    have : ((2 : ℝ) ^ k1 * δ * h) ^ 2 = ((2 : ℝ) ^ k1) ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by ring
    linarith
  · rw [ep_QH_AK hX]
    rcases Nat.eq_zero_or_pos k2 with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact h3 h0
    · have := (h4 hpos hk2).2
      rwa [zpow_natCast] at this

section bdy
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

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ in
/-- **`prop-bdy-regularity`, the `Q^C` half.** For `C > 1`, `q > 0` there are `ζ > 0`, `δ₁ > 0`
such that for `δ ∈ (0, δ₁]` there is `N` with: for `n ≥ N` and `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²`,
`P(E_n^{h,c}, Q_{n,m_c^δ}^C < ζ n^{1/2}) ≤ q P(E_n^{h,c})`, where `Q_{n,m}^C` is `Q_{n,m}^H` of the
`H`/`C`-swapped word. -/
theorem ep_bdy_C (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 1 < C) {q : ℝ}
    (hq : 0 < q) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
        (c : ℝ) ≤ C * √(n : ℝ) →
        (mu p (LocalEvent n h c ∩ {X | (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)})).toReal ≤
          q * (mu p (LocalEvent n h c)).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨KE, a₀, hKE, ha₀, hERz⟩ := prop_endpoint_realization hSC hLC hHJ hNA hDoney hp0 hp1
    Sup C hC (1 / (4 * C)) (by positivity)
  obtain ⟨c₀, hc₀, n₀, hlow⟩ := no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
    Sup MU MC ML MS C hC
  set cM := 1 + 2 / a₀ ^ 2 with hcM
  set cT := 2 / a₀ ^ 2 + 6 / a₀ ^ 3 with hcT
  have hcM0 : 0 < cM := by positivity
  have hcT0 : 0 < cT := by positivity
  set α := q * c₀ / (3 * KE * (32 * cM)) with hα
  have hα0 : 0 < α := by positivity
  obtain ⟨ζ₀, hζ₀, hKz⟩ := prop_K_uniform_zeta Shi Shi2 Sup MU MC ML MMA hSC MQ CBE hR hD hIE hSM
    hGR hW hQ hp0 hp1 hC (b := 1 / (4 * C)) (by positivity) α hα0
  set ζ := min ζ₀ (1 / (4 * C)) with hζdef
  have hζ0 : 0 < ζ := lt_min hζ₀ (by positivity)
  set δ₁ := min (1 / 4) (q * c₀ / (3 * KE * cT)) with hδ₁
  refine ⟨ζ, hζ0, δ₁, lt_min (by norm_num) (by positivity), fun δ hδ hδ1 => ?_⟩
  have hδ4 : δ ≤ 1 / 4 := hδ1.trans (min_le_left _ _)
  have hδT : δ ≤ q * c₀ / (3 * KE * cT) := hδ1.trans (min_le_right _ _)
  have hδ2 : δ < 1 / 2 := by linarith
  obtain ⟨NE, hNE⟩ := hERz δ hδ hδ4
  set η := q * c₀ * δ ^ 2 / (3 * KE * (32 * cM)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨NK, hNK⟩ := hKz ζ hζ0 (min_le_left _ _) δ hδ hδ2 η hη0
  refine ⟨max (max NE NK) (max n₀ ⌈16 * C ^ 2⌉₊), fun n hn h c hh1 hh2 hc1 hc2 => ?_⟩
  have hnE : NE ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnK : NK ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn16 : 16 * C ^ 2 ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hsn : 4 * C ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  have hsn0 : 0 < √(n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n := by
    have := Real.sqrt_pos.1 hsn0; exact this
  obtain ⟨hmh1, -, hmh3⟩ := ep_mh_range hδ hδ2 hC hn16 hh1 hh2
  obtain ⟨hmc1, -, hmc3⟩ := ep_mh_range hδ hδ2 hC hn16 hc1 hc2
  have hh4 : (4 : ℝ) ≤ h := by
    rw [div_le_iff₀ hC0] at hh1
    have : 4 * C ≤ (h : ℝ) * C := by linarith
    nlinarith
  have hc4 : (4 : ℝ) ≤ c := by
    rw [div_le_iff₀ hC0] at hc1
    have : 4 * C ≤ (c : ℝ) * C := by linarith
    nlinarith
  have hmhh : mh δ h < h := (ep_r_facts hδ (by linarith) (by linarith)).2.1
  have hmcc : mh δ c < c := (ep_r_facts hδ (by linarith) (by linarith)).2.1
  have hhpos : 0 < h := by
    have : (0 : ℝ) < h := by linarith
    exact_mod_cast this
  have hnCh : (n : ℝ) ≤ C ^ 2 * (h : ℝ) ^ 2 := by
    have h1 : √(n : ℝ) ≤ C * h := by rw [div_le_iff₀ hC0] at hh1; linarith
    have h2 := Real.sq_sqrt hnpos.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  -- parity
  by_cases hpar : ¬ Even (n + h + c)
  · have hemp : LocalEvent n h c = ∅ :=
      Set.eq_empty_of_forall_notMem fun X hX => hpar (ep_LE_parity hX)
    simp [hemp]
  push Not at hpar
  set b := 1 / (4 * C) with hb
  set m := mh δ h with hm
  set G : Set (List Sym) := {y | 0 < y.length ∧ y.length < n ∧ b * √(n : ℝ) ≤ frkc y ∧
    ∃ X ∈ AK n m y, X ∈ ep_F n δ h b ζ} with hG
  have hb4 : b * √(n : ℝ) = √(n : ℝ) / (4 * C) := by rw [hb]; ring
  -- reduction
  have hred : LocalEvent n h c ∩ {X | (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)} ⊆
      LocalEvent n h c ∩ ⋃ y ∈ G, AK n m y := by
    rintro X ⟨hXE, hXQ⟩
    have hζm : ζ * √(n : ℝ) ≤ m := by
      have : ζ * √(n : ℝ) ≤ 1 / (4 * C) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hsn0.le
      have e : 1 / (4 * C) * √(n : ℝ) = √(n : ℝ) / (4 * C) := by ring
      linarith
    obtain ⟨hQm, hF⟩ := ep_bdy_reduce hXE hmh3 hmhh hmc3 hmcc hXQ hζm (by rw [hb4]; exact hmc1)
    have hIX := ep_Igt_of_LE hXE
    obtain ⟨hK0, hKn, -, -⟩ := KH_last hIX hmh3 (by rw [hXE.2.1]; exact hmhh)
    refine ⟨hXE, ?_⟩
    simp only [Set.mem_iUnion, exists_prop]
    set K := KH X n m
    have hXA : X ∈ AK n m (pref X K) := ⟨by rw [pref_length], mem_Cyl_pref X K⟩
    refine ⟨pref X K, ⟨by rw [pref_length]; exact hK0, by rw [pref_length]; omega, ?_,
      X, hXA, hF⟩, hXA⟩
    rw [← ep_QH_AK hXA, hb4]
    exact le_trans hmc1 (by exact_mod_cast hQm)
  -- the cell sum
  have hsum := ep_cell_sum (p := p) (n := n) (h := h) (c := c) hδ hδ2 hC ha₀ hKE hhpos hnCh
    hα0.le hη0.le (fun _ _ => True) G (ζE := b)
    (fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩) (fun _ _ _ _ _ _ => trivial)
    (fun k1 hk1 k2 hk2 y hcell hy => hNE n hnE h c hh1 hh2 hc1 hc2 k1 k2 hk1 hk2 y hcell hy)
    (fun k1 k2 => ep_box n δ h c k1 k2 ∩ ep_F n δ h b ζ)
    (fun y hy k1 k2 hcell hk2 => by
      obtain ⟨-, -, -, X, hXA, hXF⟩ := hy
      exact fun X' hX' => ⟨ep_AK_sub_box hcell hk2 hX', ep_F_AK hXA hX' hXF⟩)
    (fun k1 hk1 k2 hk2 => hNK n hnK h c hh1 hh2 hc1 k1 hk1 k2 hk2.le)
  obtain ⟨hs1, -⟩ := ep_sum_le ha₀ hα0.le (div_nonneg hη0.le (sq_nonneg δ)) (ep_kk δ C + 1)
    (ep_kk δ C) (fun _ _ => True)
  obtain ⟨-, hs2⟩ := ep_sum_le ha₀ hα0.le (div_nonneg hη0.le (sq_nonneg δ)) ⌈δ * h⌉₊
    (ep_kk δ C) (fun _ _ => True)
  have hlowE := hlow n hn0 h c hh1 hh2 hc1 hc2 hpar
  set V := (mu p (Igt n)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hηδ : η / δ ^ 2 = q * c₀ / (3 * KE * (32 * cM)) := by
    rw [hη]; field_simp
  have hfin : KE * V / n * (16 * (cM * (α + η / δ ^ 2)) + 16 * (cM * (α + η / δ ^ 2)) + cT * δ) ≤
      q * (c₀ / n * V) := by
    rw [hηδ, ← hα]
    have e1 : KE * (32 * cM * (2 * α)) = 2 * (q * c₀) / 3 := by rw [hα]; field_simp
    have e2 : KE * cT * δ ≤ q * c₀ / 3 := by
      have := mul_le_mul_of_nonneg_left hδT (by positivity : 0 ≤ KE * cT)
      have e : KE * cT * (q * c₀ / (3 * KE * cT)) = q * c₀ / 3 := by field_simp
      linarith
    have : KE * (16 * (cM * (α + α)) + 16 * (cM * (α + α)) + cT * δ) ≤ q * c₀ := by
      have : 16 * (cM * (α + α)) + 16 * (cM * (α + α)) = 32 * cM * (2 * α) := by ring
      nlinarith
    have hVn : 0 ≤ V / n := by positivity
    calc KE * V / n * (16 * (cM * (α + α)) + 16 * (cM * (α + α)) + cT * δ) =
        V / n * (KE * (16 * (cM * (α + α)) + 16 * (cM * (α + α)) + cT * δ)) := by ring
      _ ≤ V / n * (q * c₀) := mul_le_mul_of_nonneg_left this hVn
      _ = q * (c₀ / n * V) := by ring
  calc (mu p (LocalEvent n h c ∩ {X | (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)})).toReal
      ≤ (mu p (LocalEvent n h c ∩ ⋃ y ∈ G, AK n m y)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hred)
    _ ≤ _ := hsum
    _ ≤ KE * V / n * (16 * (cM * (α + η / δ ^ 2)) + 16 * (cM * (α + η / δ ^ 2)) + cT * δ) := by
        gcongr
        all_goals (simp only [if_true] at hs1 hs2 ⊢; first | exact hs1 | exact hs2)
    _ ≤ q * (c₀ / n * V) := hfin
    _ ≤ q * (mu p (LocalEvent n h c)).toReal := mul_le_mul_of_nonneg_left hlowE hq.le

lemma ep_swap_meas (S : Set Seq) : mu p (swapSeq ⁻¹' S) = mu p S :=
  (Sheffield.measurePreserving_swapSeq p).measure_preimage_emb
    Sheffield.Proved.Var.measurableEmbedding_swap _

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ in
/-- **Lemma `prop-bdy-regularity`.** For `C > 1`, `q > 0` there are `ζ > 0` and `δ_* > 0` such
that for `δ ∈ (0, δ_*]` there is `n_*` with: for `n ≥ n_*` and `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²`,
`P(Q_{n,m_h^δ}^H ∧ Q_{n,m_c^δ}^C < ζ n^{1/2}, E_n^{h,c}) ≤ q P(E_n^{h,c})`, i.e. (when
`P(E_n^{h,c}) > 0`) `P(Q^H ∧ Q^C ≥ ζ n^{1/2} | E_n^{h,c}) ≥ 1 − q`. Here
`Q_{n,m}^C := Q_{n,m}^H ∘ swapSeq`. -/
theorem prop_bdy_regularity (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 1 < C)
    {q : ℝ} (hq : 0 < q) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
        (c : ℝ) ≤ C * √(n : ℝ) →
        (mu p (LocalEvent n h c ∩ {X | (QH X n (mh δ h) : ℝ) < ζ * √(n : ℝ) ∨
            (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)})).toReal ≤
          q * (mu p (LocalEvent n h c)).toReal := by
  obtain ⟨ζ, hζ, δ₁, hδ₁, hb⟩ := ep_bdy_C hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ
    CBE hR hD hIE hSM hGR hW hQ hp0 hp1 hC (q := q / 2) (by positivity)
  refine ⟨ζ, hζ, δ₁, hδ₁, fun δ hδ hδ1 => ?_⟩
  obtain ⟨N, hN⟩ := hb δ hδ hδ1
  refine ⟨N, fun n hn h c hh1 hh2 hc1 hc2 => ?_⟩
  have hA := hN n hn h c hh1 hh2 hc1 hc2
  have hB := hN n hn c h hc1 hc2 hh1 hh2
  have hEs : LocalEvent n h c = swapSeq ⁻¹' LocalEvent n c h := by
    ext X; exact LocalEvent_swap.symm
  have hEq : mu p (LocalEvent n c h) = mu p (LocalEvent n h c) := by
    rw [hEs, ep_swap_meas]
  have hBs : LocalEvent n h c ∩ {X | (QH X n (mh δ h) : ℝ) < ζ * √(n : ℝ)} =
      swapSeq ⁻¹' (LocalEvent n c h ∩
        {X | (QH (swapSeq X) n (mh δ h) : ℝ) < ζ * √(n : ℝ)}) := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Sheffield.Proved.Var.swapSeq_swapSeq]
    rw [LocalEvent_swap]
  have hsub : LocalEvent n h c ∩ {X | (QH X n (mh δ h) : ℝ) < ζ * √(n : ℝ) ∨
      (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)} ⊆
      (LocalEvent n h c ∩ {X | (QH X n (mh δ h) : ℝ) < ζ * √(n : ℝ)}) ∪
        (LocalEvent n h c ∩ {X | (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)}) := by
    rintro X ⟨hX, h1 | h2⟩
    · exact Or.inl ⟨hX, h1⟩
    · exact Or.inr ⟨hX, h2⟩
  have hfin : ∀ S : Set Seq, (mu p S) ≠ ⊤ := fun S => measure_ne_top _ _
  calc _ ≤ (mu p ((LocalEvent n h c ∩ {X | (QH X n (mh δ h) : ℝ) < ζ * √(n : ℝ)}) ∪
        (LocalEvent n h c ∩ {X | (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)}))).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)
    _ ≤ (mu p (LocalEvent n h c ∩ {X | (QH X n (mh δ h) : ℝ) < ζ * √(n : ℝ)})).toReal +
        (mu p (LocalEvent n h c ∩ {X | (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)})).toReal :=
        measureReal_union_le _ _
    _ ≤ q / 2 * (mu p (LocalEvent n h c)).toReal + q / 2 * (mu p (LocalEvent n h c)).toReal := by
        gcongr
        · rw [hBs, ep_swap_meas, ← hEq]; exact hB
    _ = _ := by ring

end bdy

end bdy_all

section final_all
open AO
variable {p : unitInterval}

lemma ep_geom_le' (N : ℕ) : ∑ a ∈ Finset.range N, (7 / 8 : ℝ) ^ a ≤ 8 := by
  rw [geom_sum_eq (by norm_num)]
  have : 0 ≤ (7 / 8 : ℝ) ^ N := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

lemma ep_tail_cmp {M a b : ℕ} (h : M ≤ a + 1 ∨ M ≤ b + 1) :
    (3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b ≤ (6 / 7 : ℝ) ^ (M - 1) * ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) := by
  have e : ∀ k : ℕ, (3 / 4 : ℝ) ^ k = (7 / 8 : ℝ) ^ k * (6 / 7 : ℝ) ^ k := fun k => by
    rw [← mul_pow]; norm_num
  rw [e a, e b]
  have h1 : ∀ k : ℕ, (6 / 7 : ℝ) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ∀ k : ℕ, M ≤ k + 1 → (6 / 7 : ℝ) ^ k ≤ (6 / 7 : ℝ) ^ (M - 1) := fun k hk =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have p1 : 0 ≤ (7 / 8 : ℝ) ^ a := by positivity
  have p2 : 0 ≤ (7 / 8 : ℝ) ^ b := by positivity
  have p3 : 0 ≤ (6 / 7 : ℝ) ^ a := by positivity
  have p4 : 0 ≤ (6 / 7 : ℝ) ^ b := by positivity
  have p5 : 0 ≤ (7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b := by positivity
  rcases h with ha | hb
  · have := h2 a ha
    have h4 := h1 b
    calc (7 / 8 : ℝ) ^ a * (6 / 7 : ℝ) ^ a * ((7 / 8 : ℝ) ^ b * (6 / 7 : ℝ) ^ b) =
        ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) * ((6 / 7 : ℝ) ^ a * (6 / 7 : ℝ) ^ b) := by ring
      _ ≤ ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) * ((6 / 7 : ℝ) ^ (M - 1) * 1) := by
          gcongr
      _ = _ := by ring
  · have := h2 b hb
    have h4 := h1 a
    calc (7 / 8 : ℝ) ^ a * (6 / 7 : ℝ) ^ a * ((7 / 8 : ℝ) ^ b * (6 / 7 : ℝ) ^ b) =
        ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) * ((6 / 7 : ℝ) ^ a * (6 / 7 : ℝ) ^ b) := by ring
      _ ≤ ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) * (1 * (6 / 7 : ℝ) ^ (M - 1)) := by
          gcongr
      _ = _ := by ring

lemma ep_double_le' {N₁ N₂ : ℕ} {f : ℕ → ℕ → ℝ} {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hf : ∀ a b, f a b ≤ c * ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) +
      c' * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b)) :
    ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, f a b ≤ 64 * c + 16 * c' := by
  have hs : ∀ (r : ℝ) (B : ℝ), 0 ≤ r → (∀ N, ∑ a ∈ Finset.range N, r ^ a ≤ B) →
      ∀ d, 0 ≤ d → ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, d * (r ^ a * r ^ b) ≤ d * (B * B) :=
    fun r B hr hB d hd => by
      have e : ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, d * (r ^ a * r ^ b) =
          d * ((∑ a ∈ Finset.range N₁, r ^ a) * ∑ b ∈ Finset.range N₂, r ^ b) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      rw [e]
      have h1 : 0 ≤ ∑ a ∈ Finset.range N₁, r ^ a := Finset.sum_nonneg fun _ _ => by positivity
      have h2 : 0 ≤ ∑ a ∈ Finset.range N₂, r ^ a := Finset.sum_nonneg fun _ _ => by positivity
      gcongr
      · exact h1.trans (hB _)
      · exact hB _
      · exact hB _
  calc ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, f a b ≤
      ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, (c * ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) +
        c' * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hf a b
    _ = ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, c * ((7 / 8 : ℝ) ^ a * (7 / 8 : ℝ) ^ b) +
        ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂, c' * ((3 / 4 : ℝ) ^ a * (3 / 4 : ℝ) ^ b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib
    _ ≤ c * (8 * 8) + c' * (4 * 4) := add_le_add (hs _ _ (by norm_num) ep_geom_le' c hc)
        (hs _ _ (by norm_num) ep_geom_le c' hc')
    _ = 64 * c + 16 * c' := by ring

/-- The sum of the weights over the bad cells. -/
lemma ep_sum_bad {a₀ β η' : ℝ} (ha₀ : 0 < a₀) (hβ : 0 ≤ β) (hη' : 0 ≤ η') (N₁ N₂ M : ℕ)
    (bad : ℤ → ℕ → Prop) (hbad : ∀ a b : ℕ, bad (a : ℤ) b → M ≤ a + 1 ∨ M ≤ b + 1)
    (hbad' : ∀ a b : ℕ, bad (-((a : ℤ) + 1)) b → M ≤ a + 1 ∨ M ≤ b + 1) :
    ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂,
        (if bad a b then β * ((2 : ℝ) ^ (a : ℤ) * 2 ^ b * ep_ER a₀ a b) + η' * ep_ER a₀ a b
          else 0) ≤
        64 * ((1 + 2 / a₀ ^ 2) * β * (6 / 7 : ℝ) ^ (M - 1)) + 16 * ((1 + 2 / a₀ ^ 2) * η') ∧
    ∑ a ∈ Finset.range N₁, ∑ b ∈ Finset.range N₂,
        (if bad (-((a : ℤ) + 1)) b then
          β * ((2 : ℝ) ^ (-((a : ℤ) + 1)) * 2 ^ b * ep_ER a₀ (-((a : ℤ) + 1)) b) +
          η' * ep_ER a₀ (-((a : ℤ) + 1)) b else 0) ≤
        64 * ((1 + 2 / a₀ ^ 2) * β * (6 / 7 : ℝ) ^ (M - 1)) + 16 * ((1 + 2 / a₀ ^ 2) * η') := by
  have hcM : 0 ≤ 1 + 2 / a₀ ^ 2 := by positivity
  have hc : 0 ≤ (1 + 2 / a₀ ^ 2) * β * (6 / 7 : ℝ) ^ (M - 1) := by positivity
  have hc' : 0 ≤ (1 + 2 / a₀ ^ 2) * η' := by positivity
  constructor
  · refine ep_double_le' hc hc' fun a b => ?_
    obtain ⟨h1, h2⟩ := ep_maj_pos ha₀ a b
    rw [zpow_natCast]
    split_ifs with hb
    · have ht := ep_tail_cmp (hbad a b hb)
      have e1 := mul_le_mul_of_nonneg_left h2 hβ
      have e2 := mul_le_mul_of_nonneg_left h1 hη'
      have e3 := mul_le_mul_of_nonneg_left ht (mul_nonneg hcM hβ)
      nlinarith
    · positivity
  · refine ep_double_le' hc hc' fun a b => ?_
    obtain ⟨h1, h2⟩ := ep_maj_neg ha₀ a b
    split_ifs with hb
    · have ht := ep_tail_cmp (hbad' a b hb)
      have e1 := mul_le_mul_of_nonneg_left h2 hβ
      have e2 := mul_le_mul_of_nonneg_left h1 hη'
      have e3 := mul_le_mul_of_nonneg_left ht (mul_nonneg hcM hβ)
      nlinarith
    · positivity

/-- `𝒰_n^δ(A,h,c)` (`eqn-h-c-nghd`) as an event for `(K_{n,m_h^δ}^H, Q_{n,m_h^δ}^H)`. -/
def ep_U (n : ℕ) (δ A : ℝ) (h c : ℕ) : Set Seq :=
  {X | (n : ℝ) - A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ KH X n (mh δ h) ∧
    (KH X n (mh δ h) : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2 ∧
    |(QH X n (mh δ h) : ℝ) - c| ≤ A * δ * h}

/-- A cell with `1 − M ≤ k₁ ≤ M`, `k₂ ≤ M` (and `k₂ < 𝕜_δ`) lies in `𝒰_n^δ(2^M, h, c)`. -/
lemma ep_cell_in_U {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {h c kk M : ℕ} {k1 : ℤ} {k2 : ℕ} {r l : ℕ}
    (hcell : ep_cellP n δ h c kk k1 k2 r l) (hk2 : k2 < kk) (h1 : 1 - (M : ℤ) ≤ k1)
    (h2 : k1 ≤ M) (h3 : k2 ≤ M) :
    (n : ℝ) - ((2 : ℝ) ^ M) ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ r ∧
      (r : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / ((2 : ℝ) ^ M) ^ 2 ∧
      |(l : ℝ) - c| ≤ (2 : ℝ) ^ M * δ * h := by
  obtain ⟨c1, c2, c3, c4, -⟩ := hcell
  have hdh : 0 ≤ δ ^ 2 * (h : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ (2 * k1) ≤ ((2 : ℝ) ^ M) ^ 2 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have := mul_le_mul_of_nonneg_right this hdh
    nlinarith
  · have : (((2 : ℝ) ^ M) ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * (k1 - 1)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    have := mul_le_mul_of_nonneg_right this hdh
    rw [div_eq_inv_mul]
    nlinarith
  · have hA : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
    have hdh' : 0 ≤ δ * h := by positivity
    rcases Nat.eq_zero_or_pos k2 with h0 | hpos
    · have := c3 h0
      nlinarith
    · have := (c4 hpos hk2).2
      rw [zpow_natCast] at this
      have : (2 : ℝ) ^ k2 ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) h3
      nlinarith

section final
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

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ in
/-- The core of `prop-no-order-endpoint`: `P(E_n^{h,c}, (K,Q) ∉ 𝒰_n^δ(A,h,c)) ≤ q P(E_n^{h,c})`. -/
theorem ep_no_order_endpoint_core (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {C : ℝ}
    (hC : 1 < C) {q : ℝ} (hq : 0 < q) :
    ∃ A : ℝ, 1 < A ∧ ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
        (c : ℝ) ≤ C * √(n : ℝ) →
        (mu p (LocalEvent n h c \ ep_U n δ A h c)).toReal ≤ q * (mu p (LocalEvent n h c)).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨ζ, hζ, δ₁, hδ₁, hbdy⟩ := prop_bdy_regularity hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML
    MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 hC (q := q / 2) (by positivity)
  obtain ⟨KE, a₀, hKE, ha₀, hERz⟩ := prop_endpoint_realization hSC hLC hHJ hNA hDoney hp0 hp1
    Sup C hC ζ hζ
  obtain ⟨c₀, hc₀, n₀, hlow⟩ := no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
    Sup MU MC ML MS C hC
  obtain ⟨K', hK', hKu⟩ := prop_K_uniform Shi Shi2 Sup MU MC ML MMA hSC MQ CBE hR hD hIE hSM hGR
    hW hQ hp0 hp1 hC
  set cM := 1 + 2 / a₀ ^ 2 with hcM
  set cT := 2 / a₀ ^ 2 + 6 / a₀ ^ 3 with hcT
  have hcM0 : 0 < cM := by positivity
  have hcT0 : 0 < cT := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < q * c₀ / (6 * (KE * (128 * cM * K')))) (by norm_num : (6 / 7 : ℝ) < 1)
  set M := M₀ + 1 with hMdef
  set A : ℝ := (2 : ℝ) ^ M with hA
  have hA1 : 1 < A := one_lt_pow₀ (by norm_num) (by omega)
  set δs := min (min δ₁ (1 / 4)) (q * c₀ / (6 * KE * cT)) with hδs
  refine ⟨A, hA1, δs, lt_min (lt_min hδ₁ (by norm_num)) (by positivity), fun δ hδ hδ1 => ?_⟩
  have hδb : δ ≤ δ₁ := hδ1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 / 4 := hδ1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδT : δ ≤ q * c₀ / (6 * KE * cT) := hδ1.trans (min_le_right _ _)
  have hδ2 : δ < 1 / 2 := by linarith
  obtain ⟨NE, hNE⟩ := hERz δ hδ hδ4
  set η := q * c₀ * δ ^ 2 / (6 * KE * (32 * cM)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨NK, hNK⟩ := hKu δ hδ hδ2 η hη0
  obtain ⟨NB, hNB⟩ := hbdy δ hδ hδb
  refine ⟨max (max NE NK) (max NB (max n₀ ⌈16 * C ^ 2⌉₊)), fun n hn h c hh1 hh2 hc1 hc2 => ?_⟩
  have hnE : NE ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnK : NK ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnB : NB ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hn))
  have hnc : ⌈16 * C ^ 2⌉₊ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn16 : 16 * C ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have hsn : 4 * C ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  have hsn0 : 0 < √(n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n := Real.sqrt_pos.1 hsn0
  obtain ⟨hmh1, -, hmh3⟩ := ep_mh_range hδ hδ2 hC hn16 hh1 hh2
  have hh4 : (4 : ℝ) ≤ h := by
    rw [div_le_iff₀ hC0] at hh1
    have : 4 * C ≤ (h : ℝ) * C := by linarith
    nlinarith
  have hmhh : mh δ h < h := (ep_r_facts hδ (by linarith) (by linarith)).2.1
  have hhpos : 0 < h := by
    have : (0 : ℝ) < h := by linarith
    exact_mod_cast this
  have hnCh : (n : ℝ) ≤ C ^ 2 * (h : ℝ) ^ 2 := by
    have h1 : √(n : ℝ) ≤ C * h := by rw [div_le_iff₀ hC0] at hh1; linarith
    have h2 := Real.sq_sqrt hnpos.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  by_cases hpar : ¬ Even (n + h + c)
  · have hemp : LocalEvent n h c = ∅ :=
      Set.eq_empty_of_forall_notMem fun X hX => hpar (ep_LE_parity hX)
    simp [hemp]
  push Not at hpar
  set m := mh δ h with hm
  set E := LocalEvent n h c with hEdef
  set G : Set (List Sym) := {y | 0 < y.length ∧ y.length < n ∧ ζ * √(n : ℝ) ≤ frkc y ∧
    ¬ ((n : ℝ) - A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ y.length ∧
      (y.length : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2 ∧ |(frkc y : ℝ) - c| ≤ A * δ * h)} with hG
  set B1 := E ∩ {X | (QH X n (mh δ h) : ℝ) < ζ * √(n : ℝ) ∨
    (QH (swapSeq X) n (mh δ c) : ℝ) < ζ * √(n : ℝ)} with hB1
  have hsplit : E \ ep_U n δ A h c ⊆ B1 ∪ (E ∩ ⋃ y ∈ G, AK n m y) := by
    rintro X ⟨hXE, hXU⟩
    by_cases hQ1 : (QH X n m : ℝ) < ζ * √(n : ℝ)
    · exact Or.inl ⟨hXE, Or.inl hQ1⟩
    · right
      push Not at hQ1
      have hIX := ep_Igt_of_LE hXE
      obtain ⟨hK0, hKn, -, -⟩ := KH_last hIX hmh3 (by rw [hXE.2.1]; exact hmhh)
      refine ⟨hXE, ?_⟩
      simp only [Set.mem_iUnion, exists_prop]
      set K := KH X n m
      have hXA : X ∈ AK n m (pref X K) := ⟨by rw [pref_length], mem_Cyl_pref X K⟩
      have hQf := ep_QH_AK hXA
      have hlen : (pref X K).length = K := pref_length X K
      refine ⟨pref X K, ⟨by rw [hlen]; exact hK0, by rw [hlen]; omega, by rw [← hQf]; exact hQ1,
        ?_⟩, hXA⟩
      rw [hlen, ← hQf]
      exact hXU
  -- the bad cells
  set bad : ℤ → ℕ → Prop := fun k1 k2 => ¬ (1 - (M : ℤ) ≤ k1 ∧ k1 ≤ M ∧ k2 ≤ M) with hbad
  have hsum := ep_cell_sum (p := p) (n := n) (h := h) (c := c) hδ hδ2 hC ha₀ hKE hhpos hnCh
    hK'.le hη0.le bad G (ζE := ζ)
    (fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩)
    (fun y hy k1 k2 hcell hk2 hgood => hy.2.2.2 (by
      obtain ⟨g1, g2, g3⟩ := hgood
      exact ep_cell_in_U hδ hcell hk2 g1 g2 g3))
    (fun k1 hk1 k2 hk2 y hcell hy => hNE n hnE h c hh1 hh2 hc1 hc2 k1 k2 hk1 hk2 y hcell hy)
    (fun k1 k2 => ep_box n δ h c k1 k2)
    (fun y _ k1 k2 hcell hk2 => ep_AK_sub_box hcell hk2)
    (fun k1 hk1 k2 hk2 => hNK n hnK h c hh1 hh2 hc1 k1 hk1 k2 hk2.le)
  have hbadP : ∀ a b : ℕ, bad (a : ℤ) b → M ≤ a + 1 ∨ M ≤ b + 1 := by
    intro a b hb
    by_contra hcon; push Not at hcon
    exact hb ⟨by omega, by omega, by omega⟩
  have hbadN : ∀ a b : ℕ, bad (-((a : ℤ) + 1)) b → M ≤ a + 1 ∨ M ≤ b + 1 := by
    intro a b hb
    by_contra hcon; push Not at hcon
    exact hb ⟨by omega, by omega, by omega⟩
  obtain ⟨hs1, -⟩ := ep_sum_bad ha₀ hK'.le (div_nonneg hη0.le (sq_nonneg δ)) (ep_kk δ C + 1)
    (ep_kk δ C) M bad hbadP hbadN
  obtain ⟨-, hs2⟩ := ep_sum_bad ha₀ hK'.le (div_nonneg hη0.le (sq_nonneg δ)) ⌈δ * h⌉₊
    (ep_kk δ C) M bad hbadP hbadN
  have hlowE := hlow n hn0 h c hh1 hh2 hc1 hc2 hpar
  set V := (mu p (Igt n)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hMM : M - 1 = M₀ := by omega
  rw [hMM] at hs1 hs2
  have hηδ : η / δ ^ 2 = q * c₀ / (6 * KE * (32 * cM)) := by rw [hη]; field_simp
  set R := 64 * (cM * K' * (6 / 7 : ℝ) ^ M₀) + 16 * (cM * (η / δ ^ 2)) with hR
  have hfin : KE * V / n * (R + R + cT * δ) ≤ q / 2 * (c₀ / n * V) := by
    have e1 : KE * (2 * (64 * (cM * K' * (6 / 7 : ℝ) ^ M₀))) ≤ q * c₀ / 6 := by
      have := mul_le_mul_of_nonneg_left hM₀.le (by positivity : 0 ≤ KE * (128 * cM * K'))
      have e : KE * (128 * cM * K') * (q * c₀ / (6 * (KE * (128 * cM * K')))) = q * c₀ / 6 := by
        field_simp
      nlinarith
    have e2 : KE * (2 * (16 * (cM * (η / δ ^ 2)))) = q * c₀ / 6 := by
      rw [hηδ]; field_simp; ring
    have e3 : KE * (cT * δ) ≤ q * c₀ / 6 := by
      have := mul_le_mul_of_nonneg_left hδT (by positivity : 0 ≤ KE * cT)
      have e : KE * cT * (q * c₀ / (6 * KE * cT)) = q * c₀ / 6 := by field_simp
      nlinarith
    have : KE * (R + R + cT * δ) ≤ q / 2 * c₀ := by
      have : KE * (R + R + cT * δ) = KE * (2 * (64 * (cM * K' * (6 / 7 : ℝ) ^ M₀))) +
          KE * (2 * (16 * (cM * (η / δ ^ 2)))) + KE * (cT * δ) := by rw [hR]; ring
      linarith
    have hVn : 0 ≤ V / n := by positivity
    calc KE * V / n * (R + R + cT * δ) = V / n * (KE * (R + R + cT * δ)) := by ring
      _ ≤ V / n * (q / 2 * c₀) := mul_le_mul_of_nonneg_left this hVn
      _ = q / 2 * (c₀ / n * V) := by ring
  have hpart2 : (mu p (E ∩ ⋃ y ∈ G, AK n m y)).toReal ≤ q / 2 * (mu p E).toReal := by
    refine hsum.trans ?_
    refine le_trans ?_ (hfin.trans (mul_le_mul_of_nonneg_left hlowE (by positivity)))
    gcongr
    all_goals first | exact hs1 | exact hs2
  have hpart1 : (mu p B1).toReal ≤ q / 2 * (mu p E).toReal := hNB n hnB h c hh1 hh2 hc1 hc2
  calc (mu p (E \ ep_U n δ A h c)).toReal ≤ (mu p (B1 ∪ (E ∩ ⋃ y ∈ G, AK n m y))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsplit)
    _ ≤ (mu p B1).toReal + (mu p (E ∩ ⋃ y ∈ G, AK n m y)).toReal := measureReal_union_le _ _
    _ ≤ q / 2 * (mu p E).toReal + q / 2 * (mu p E).toReal := add_le_add hpart1 hpart2
    _ = q * (mu p E).toReal := by ring

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ in
/-- **Proposition `prop-no-order-endpoint`.** For `C > 1` and `q ∈ (0,1)` there are `A > 1` and
`δ_* > 0` (depending only on `C`, `q`, `p`) such that for each `δ ∈ (0, δ_*]` there is `n_*` with:
for `n ≥ n_*` and `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²`,
`(1 − q) P(E_n^{h,c}) ≤ P(E_n^{h,c}, (K_{n,m_h^δ}^H, Q_{n,m_h^δ}^H) ∈ 𝒰_n^δ(A,h,c))`, and, when
`n + h + c` is even (otherwise `E_n^{h,c} = ∅`),
`P((K_{n,m_h^δ}^H, Q_{n,m_h^δ}^H) ∈ 𝒰_n^δ(A,h,c) | E_n^{h,c}) ≥ 1 − q`. -/
theorem prop_no_order_endpoint (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {C : ℝ}
    (hC : 1 < C) {q : ℝ} (hq : 0 < q) :
    ∃ A : ℝ, 1 < A ∧ ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ h c : ℕ, √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c →
        (c : ℝ) ≤ C * √(n : ℝ) →
        (1 - q) * (mu p (LocalEvent n h c)).toReal ≤
            (mu p (LocalEvent n h c ∩ ep_U n δ A h c)).toReal ∧
          (Even (n + h + c) → 1 - q ≤ ((mu p)[ep_U n δ A h c | LocalEvent n h c]).toReal) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨A, hA, δs, hδs, hcore⟩ := ep_no_order_endpoint_core hSC hLC hHJ hNA hDoney Shi Shi2 Sup
    MU MC ML MS MMA MQ CBE hR hD hIE hSM hGR hW hQ hp0 hp1 hC hq
  obtain ⟨c₀, hc₀, n₀, hlow⟩ := no_order_lower_cond' hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1
    Sup MU MC ML MS C hC
  refine ⟨A, hA, δs, hδs, fun δ hδ hδ1 => ?_⟩
  obtain ⟨N, hN⟩ := hcore δ hδ hδ1
  refine ⟨max N (max n₀ 1), fun n hn h c hh1 hh2 hc1 hc2 => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hc := hN n hnN h c hh1 hh2 hc1 hc2
  set E := LocalEvent n h c
  set U := ep_U n δ A h c
  have hsplit : (mu p E).toReal ≤ (mu p (E ∩ U)).toReal + (mu p (E \ U)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by finiteness) (measure_le_inter_add_sdiff _ _ _)
  have hmult : (1 - q) * (mu p E).toReal ≤ (mu p (E ∩ U)).toReal := by linarith
  refine ⟨hmult, fun hpar => ?_⟩
  have hlowE := hlow n hn0 h c hh1 hh2 hc1 hc2 hpar
  have hV : 0 < (mu p (Igt n)).toReal :=
    ENNReal.toReal_pos (kq_Igt_pos p n).ne' (measure_ne_top _ _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hE0 : mu p E ≠ 0 := by
    intro h0
    have : (mu p E).toReal = 0 := by rw [h0]; rfl
    have : 0 < c₀ / n * (mu p (Igt n)).toReal := by positivity
    linarith
  exact cond_ge_of (measurableSet_LocalEvent n h c) hE0 hmult

end final

end final_all

end FK2
end GMS
