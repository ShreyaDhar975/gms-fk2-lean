import FV.LargeBlockAmpCore
import GMSFK2.Basic

/-!
# FV §10: the generic amplification lemma (Lemma `lem:lb-amplification`, l.4138-4168)

Blocks of length `r_n = ⌊n^ξ⌋₊`, `[1 + j r_n, (j+1) r_n]` for `j < ⌊2n / r_n⌋`;
`S_n X = Σ_j cnt X (1 + j r_n) r_n`.

* `fvl_a_amp`: `P[S_n < (1-u)(1-2u)(2n - r_n)] ≤ exp(-c n^{1-ξ})` eventually.
* `fvl_a_amp_cond`: the same event intersected with any `E n` of polynomially bounded below
  probability has probability `≤ n^{-A} P[E n]` eventually, for every `A`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.LP
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

/-- The block length `r_n = ⌊n^ξ⌋₊`. -/
def fvl_a_rn (ξ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ ξ⌋₊

/-- The number of full blocks `⌊2n / r_n⌋`. -/
def fvl_a_nb (ξ : ℝ) (n : ℕ) : ℕ := 2 * n / fvl_a_rn ξ n

/-- The block start `1 + j r`. -/
def fvl_a_st (j r : ℕ) : ℤ := 1 + (j : ℤ) * r

/-- `S_n X = Σ_{j < ⌊2n/r_n⌋} cnt X (1 + j r_n) r_n`. -/
def fvl_a_S (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) (ξ : ℝ) (n : ℕ) (X : Seq) : ℕ :=
  ∑ j ∈ Finset.range (fvl_a_nb ξ n), fvl_a_cnt G X (fvl_a_st j (fvl_a_rn ξ n)) (fvl_a_rn ξ n)

lemma fvl_a_div_lt (N r : ℕ) (hr : 0 < r) : N < r * (N / r + 1) := by
  have h1 := Nat.div_add_mod N r
  have h2 := Nat.mod_lt N hr
  rw [mul_add, mul_one]; omega

lemma fvl_a_blk_disj {r : ℕ} (hr : 1 ≤ r) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (fvl_a_blk (fvl_a_st i r) r) (fvl_a_blk (fvl_a_st j r) r) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [fvl_a_blk, fvl_a_st, Finset.mem_Icc] at hx hy
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : ((i : ℤ) + 1) * r ≤ j * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    linarith
  · have : ((j : ℤ) + 1) * r ≤ i * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    linarith

/-- Deterministic step: on `AllM`, few bad blocks give the lower bound on `S_n`. -/
lemma fvl_a_S_ge {G : ℕ → Seq → ℤ → ℤ → ℤ → Prop} (hG : fvl_a_Local G) {u : ℝ}
    (hu1 : u < 1) {ξ : ℝ} {n : ℕ} (hr : 1 ≤ fvl_a_rn ξ n)
    (hrn : fvl_a_rn ξ n ≤ 2 * n) {X : Seq} (hX : AllM X)
    (hB : ∑ j ∈ Finset.range (fvl_a_nb ξ n),
      (fvl_a_bad G u (fvl_a_st j (fvl_a_rn ξ n)) (fvl_a_rn ξ n)).indicator (fun _ => (1 : ℝ)) X
        < 2 * u * fvl_a_nb ξ n) :
    (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n) ≤ (fvl_a_S G ξ n X : ℝ) := by
  set r := fvl_a_rn ξ n
  set m := fvl_a_nb ξ n
  set B := ∑ j ∈ Finset.range m,
      (fvl_a_bad G u (fvl_a_st j r) r).indicator (fun _ => (1 : ℝ)) X
  have hterm : ∀ j ∈ Finset.range m,
      (1 - (fvl_a_bad G u (fvl_a_st j r) r).indicator (fun _ => (1 : ℝ)) X) * ((1 - u) * r) ≤
        (fvl_a_cnt G X (fvl_a_st j r) r : ℝ) := by
    intro j _
    by_cases hb : X ∈ fvl_a_bad G u (fvl_a_st j r) r
    · simp [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hb]
      simpa using fvl_a_cnt_of_not_bad hG hX hb
  have hS : (m - B) * ((1 - u) * r) ≤ (fvl_a_S G ξ n X : ℝ) := by
    have := Finset.sum_le_sum hterm
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at this
    simpa [fvl_a_S] using this
  have hmr : (2 * n : ℝ) - r ≤ r * m := by
    have : 2 * n < r * (m + 1) := fvl_a_div_lt (2 * n) r (by omega)
    have : (2 * n : ℝ) < r * (m + 1) := by exact_mod_cast this
    linarith
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hrn' : (r : ℝ) ≤ 2 * n := by exact_mod_cast hrn
  have h1 : (1 - u) * (1 - 2 * u) * (r * m) ≤ (m - B) * ((1 - u) * r) := by
    have : (1 - 2 * u) * m ≤ m - B := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ (1 - u) * r by nlinarith)]
  rcases le_or_gt 0 (1 - 2 * u) with hu | hu
  · have : (1 - u) * (1 - 2 * u) * (2 * n - r) ≤ (1 - u) * (1 - 2 * u) * (r * m) :=
      mul_le_mul_of_nonneg_left hmr (by nlinarith)
    linarith
  · have : (1 - u) * (1 - 2 * u) * (2 * n - r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
    linarith [show (0 : ℝ) ≤ fvl_a_S G ξ n X from by positivity]

/-- Asymptotics of the block parameters. -/
lemma fvl_a_eventually {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (r₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, max r₀ 1 ≤ fvl_a_rn ξ n ∧ fvl_a_rn ξ n ≤ 2 * n ∧
      (n : ℝ) ^ (1 - ξ) ≤ fvl_a_nb ξ n := by
  have ht : Tendsto (fun n : ℕ => fvl_a_rn ξ n) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hξ0).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (max r₀ 1), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hr1 : 1 ≤ fvl_a_rn ξ n := le_of_max_le_right hn
  have hrle : (fvl_a_rn ξ n : ℝ) ≤ (n : ℝ) ^ ξ := Nat.floor_le (by positivity)
  have hxi : (n : ℝ) ^ ξ ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1' hξ1.le
  refine ⟨hn, ?_, ?_⟩
  · have : (fvl_a_rn ξ n : ℝ) ≤ 2 * n := by linarith
    exact_mod_cast this
  · set r := fvl_a_rn ξ n
    have hlt : 2 * n < r * (fvl_a_nb ξ n + 1) := fvl_a_div_lt (2 * n) r (by omega)
    have hlt' : (2 * n : ℝ) < r * (fvl_a_nb ξ n + 1) := by exact_mod_cast hlt
    have hsplit : (n : ℝ) ^ (1 - ξ) * (n : ℝ) ^ ξ = n := by
      rw [← Real.rpow_add (by positivity)]; simp
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ξ) := Real.one_le_rpow hn1' (by linarith)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have : 2 * (n : ℝ) ^ (1 - ξ) * r ≤ 2 * n := by
      calc 2 * (n : ℝ) ^ (1 - ξ) * r ≤ 2 * (n : ℝ) ^ (1 - ξ) * (n : ℝ) ^ ξ :=
            mul_le_mul_of_nonneg_left hrle (by positivity)
        _ = 2 * n := by rw [mul_assoc, hsplit]
    have : 2 * (n : ℝ) ^ (1 - ξ) < fvl_a_nb ξ n + 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith

/-- **Amplification (generic, Lemma `lem:lb-amplification`, first part).** -/
theorem fvl_a_amp (p : unitInterval) (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) (hG : fvl_a_Local G)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r₀ : ℕ)
    (hL : ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - u) ≤ mu p {X | (1 - u) * r ≤ (fvl_a_cnt G X s r : ℝ)})
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      mu p {X | (fvl_a_S G ξ n X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)} ≤
        ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ (1 - ξ))) := by
  refine ⟨2 * u ^ 2, by positivity, ?_⟩
  filter_upwards [fvl_a_eventually hξ0 hξ1 r₀] with n ⟨hn, hrn, hm⟩
  set r := fvl_a_rn ξ n
  set m := fvl_a_nb ξ n
  have hr1 : 1 ≤ r := le_of_max_le_right hn
  set D : ℕ → Set Seq := fun j => fvl_a_bad G u (fvl_a_st j r) r
  have hD : iIndepSet D (mu p) :=
    fvl_a_iIndepSet p (T := fun j => fvl_a_blk (fvl_a_st j r) r) (fvl_a_blk_disj hr1)
      fun j => fvl_a_bad_depOn G u _ r
  have hH := fvl_a_hoeffding p hD (fun j => fvl_a_bad_meas G u _ r) hu0.le
    (fun j => fvl_a_bad_le p G _ r (hL r (le_of_max_le_left hn) _)) m
  have hsub : {X | (fvl_a_S G ξ n X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - r)} ⊆
      {X | 2 * u * m ≤ ∑ j ∈ Finset.range m, (D j).indicator (fun _ => (1 : ℝ)) X} ∪
        {X | AllM X}ᶜ := by
    intro X hX
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_le,
      not_not] at hc hX
    exact absurd (fvl_a_S_ge hG hu1 hr1 hrn hc.2 hc.1) (not_le.2 hX)
  have hnull : mu p {X | AllM X}ᶜ = 0 := GMS.LP.ae_allM p
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 * m))) + 0 := by rw [hnull]; gcongr
    _ ≤ _ := by
        rw [add_zero]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : 0 ≤ 2 * u ^ 2 := by positivity
        nlinarith

/-- `exp(-c n^β)` is eventually below `C n^{-K}`. -/
lemma fvl_a_exp_le_pow {c β C : ℝ} (hc : 0 < c) (hβ : 0 < β) (hC : 0 < C) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c * (n : ℝ) ^ β) ≤ C * (n : ℝ) ^ (-K) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / β) c hc).comp
    ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (gt_mem_nhds hC), eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp_apply] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [← Real.rpow_mul hn0.le, show β * (K / β) = K by field_simp] at hn
  have hK : 0 < (n : ℝ) ^ K := Real.rpow_pos_of_pos hn0 K
  rw [Real.rpow_neg hn0.le]
  rw [show C * ((n : ℝ) ^ K)⁻¹ = C / (n : ℝ) ^ K by ring, le_div_iff₀ hK]
  linarith

/-- **Amplification under conditioning (generic, Lemma `lem:lb-amplification`, second part).**
For any events `E n` with polynomially bounded below probability. -/
theorem fvl_a_amp_cond (p : unitInterval) (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop)
    (hG : fvl_a_Local G) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r₀ : ℕ)
    (hL : ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - u) ≤ mu p {X | (1 - u) * r ≤ (fvl_a_cnt G X s r : ℝ)})
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (E : ℕ → Set Seq)
    (hE : ∃ κ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-κ) ≤ (mu p (E n)).toReal)
    (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      mu p (E n ∩ {X | (fvl_a_S G ξ n X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)})
        ≤ ENNReal.ofReal ((n : ℝ) ^ (-A)) * mu p (E n) := by
  obtain ⟨c, hc, ha⟩ := fvl_a_amp p G hG hu0 hu1 r₀ hL hξ0 hξ1
  obtain ⟨κ, C, hC, hEn⟩ := hE
  filter_upwards [ha, hEn, fvl_a_exp_le_pow hc (by linarith : 0 < 1 - ξ) hC (A + κ),
    eventually_ge_atTop 1] with n h1 h2 h3 hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc _ ≤ _ := measure_mono Set.inter_subset_right
    _ ≤ _ := h1
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (-A) * (mu p (E n)).toReal) := by
        refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
        rw [neg_add, Real.rpow_add hn0]
        have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn0.le (-A))
        linarith
    _ = _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hn0.le _),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The polynomial lower bound on `P[E_n]` from the conclusion form of
`GMS.FK2.thm_empty_prob`. -/
lemma fvl_a_poly_of_empty (p : unitInterval) (μ : ℝ) (P : ℝ → ℕ → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (-1 - 2 * μ - ε) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal ∧ P ε n) :
    ∃ κ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-κ) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  refine ⟨2 + 2 * μ, 1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [one_mul, show -(2 + 2 * μ) = -1 - 2 * μ - 1 by ring]
  exact (hN n hn).1

/-- **Amplification under `Q_n`.** -/
theorem fvl_a_amp_Q (p : unitInterval) (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop)
    (hG : fvl_a_Local G) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (r₀ : ℕ)
    (hL : ∀ r : ℕ, r₀ ≤ r → ∀ s : ℤ,
      ENNReal.ofReal (1 - u) ≤ mu p {X | (1 - u) * r ≤ (fvl_a_cnt G X s r : ℝ)})
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hE : ∃ κ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-κ) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal)
    (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      mu p (GMS.FK2.EmptyEvent n ∩
          {X | (fvl_a_S G ξ n X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)})
        ≤ ENNReal.ofReal ((n : ℝ) ^ (-A)) * mu p (GMS.FK2.EmptyEvent n) :=
  fvl_a_amp_cond p G hG hu0 hu1 r₀ hL hξ0 hξ1 _ hE A

end FV
