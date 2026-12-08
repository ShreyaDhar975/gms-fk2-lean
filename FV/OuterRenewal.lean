import Mathlib

/-!
# FV §6.2: abstract renewal bounds (Lemma 17 and the Wald-type bound of Prop. 18)

Source: `source/finite_volume_proof_reviewed.tex`, l.1996-2081 (Lemma 17 `lem:outer-raw-overshoot`,
the bound `E K_N ≤ C √N`, Prop. 18 `prop:outer-one-anchor`).

Setting: a probability space `(Ω, P)` with renewal times `J : ℕ → Ω → ℕ`, `J 0 = 0`, `J k`
a.s. nondecreasing in `k`, and a generic gap variable `D` (the law of `J_1`). The renewal
structure enters only through the **split identity**
`P{J_k = n, J_{k+1} - J_k ∈ S} = P{J_k = n} P{D ∈ S}` (and, for the block functionals,
`P({J_k = n} ∩ E_{k,n}) = P{J_k = n} P(E_0)`).

Main results:
* `fvc_R_EK_le`: `E K_N = ∑_k P{J_k < N} ≤ P{D ≥ N}⁻¹`, hence `≤ √N / c` if
  `P{D ≥ N} ≥ c N^{-1/2}` (`fvc_R_EK_sqrt`).
* `fvc_R_overshoot_abs` (Lemma 17): `T_N / N` is tight, given `c N^{-1/2} ≤ P{D ≥ N}` and
  `P{D > x} ≤ C x^{-1/2}`.
* `fvc_R_max_abs`: the Wald-type bound
  `P(⋃_k ⋃_{n<N} {J_k = n} ∩ E_{k,n}) ≤ (∑_k P{J_k < N}) P(E_0)`.
* `fvc_R_tail_of_tendsto`: two-sided `n^{-1/2}` tail bounds from `n^{1/2} f(n) → a > 0`.

Deviation from the paper: instead of `φ_N = E e^{-D/N}` we use `P{J_k < N} ≤ P{D < N}^k`
(each of the first `k` gaps is `< N`), which gives `E K_N ≤ 1/P{D ≥ N}` directly.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace FV

section Renewal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (J : ℕ → Ω → ℕ)

/-- `K_N = inf {k : J_k ≥ N}`. -/
def fvc_R_K (N : ℕ) (ω : Ω) : ℕ := sInf {k | N ≤ J k ω}

/-- `T_N = J_{K_N}`. -/
def fvc_R_T (N : ℕ) (ω : Ω) : ℕ := J (fvc_R_K J N ω) ω

variable {P J}

lemma fvc_R_sum_eq {k : ℕ} (hJm : Measurable (J k)) (N : ℕ) :
    P {ω | J k ω < N} = ∑ n ∈ Finset.range N, P {ω | J k ω = n} := by
  have e : {ω | J k ω < N} = ⋃ n ∈ Finset.range N, {ω | J k ω = n} := by
    ext ω; simp
  rw [e, measure_biUnion_finset]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun ω h1 h2 => hab (h1.symm.trans h2)
  · intro n _; exact hJm (measurableSet_singleton n)

/-- One renewal step: `P{J_{k+1} < N} ≤ P{J_k < N} P{D < N}`. -/
lemma fvc_R_step {D : Ω → ℕ} {k : ℕ} (hJm : Measurable (J k))
    (hmono : ∀ᵐ ω ∂P, J k ω ≤ J (k + 1) ω)
    (hsplit : ∀ (n : ℕ) (S : Set ℕ), P ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ S}) =
      P {ω | J k ω = n} * P {ω | D ω ∈ S}) (N : ℕ) :
    P {ω | J (k + 1) ω < N} ≤ P {ω | J k ω < N} * P {ω | D ω < N} := by
  calc P {ω | J (k + 1) ω < N}
      ≤ P (⋃ n ∈ Finset.range N,
          ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ Set.Iio N})) := by
        refine measure_mono_ae ?_
        filter_upwards [hmono] with ω hω h
        change J (k + 1) ω < N at h
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range,
          Set.mem_Iio, exists_prop]
        exact ⟨J k ω, by omega, rfl, by omega⟩
    _ ≤ ∑ n ∈ Finset.range N,
          P ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ Set.Iio N}) :=
        measure_biUnion_finset_le _ _
    _ = ∑ n ∈ Finset.range N, P {ω | J k ω = n} * P {ω | D ω < N} := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hsplit n]; rfl
    _ = P {ω | J k ω < N} * P {ω | D ω < N} := by
        rw [← Finset.sum_mul, fvc_R_sum_eq hJm]

variable [IsProbabilityMeasure P]

/-- `P{J_k < N} ≤ P{D < N}^k`. -/
lemma fvc_R_geom {D : Ω → ℕ} (hJm : ∀ k, Measurable (J k))
    (hmono : ∀ k, ∀ᵐ ω ∂P, J k ω ≤ J (k + 1) ω)
    (hsplit : ∀ (k n : ℕ) (S : Set ℕ), P ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ S}) =
      P {ω | J k ω = n} * P {ω | D ω ∈ S}) (N : ℕ) (k : ℕ) :
    P {ω | J k ω < N} ≤ P {ω | D ω < N} ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact prob_le_one
  | succ k ih =>
    calc P {ω | J (k + 1) ω < N} ≤ P {ω | J k ω < N} * P {ω | D ω < N} :=
          fvc_R_step (hJm k) (hmono k) (hsplit k) N
      _ ≤ P {ω | D ω < N} ^ k * P {ω | D ω < N} := by gcongr
      _ = _ := (pow_succ _ _).symm

/-- **`E K_N ≤ 1 / P{D ≥ N}`** (l.2018-2024, via the geometric bound). -/
theorem fvc_R_EK_le {D : Ω → ℕ} (hD : Measurable D) (hJm : ∀ k, Measurable (J k))
    (hmono : ∀ k, ∀ᵐ ω ∂P, J k ω ≤ J (k + 1) ω)
    (hsplit : ∀ (k n : ℕ) (S : Set ℕ), P ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ S}) =
      P {ω | J k ω = n} * P {ω | D ω ∈ S}) (N : ℕ) :
    ∑' k, P {ω | J k ω < N} ≤ (P {ω | N ≤ D ω})⁻¹ := by
  calc ∑' k, P {ω | J k ω < N} ≤ ∑' k, P {ω | D ω < N} ^ k :=
        tsum_le_tsum fun k => fvc_R_geom hJm hmono hsplit N k
    _ = (1 - P {ω | D ω < N})⁻¹ := ENNReal.tsum_geometric _
    _ = (P {ω | N ≤ D ω})⁻¹ := by
        have hms : MeasurableSet {ω | D ω < N} := hD measurableSet_Iio
        rw [← prob_compl_eq_one_sub hms]
        congr 2; ext ω; simp

/-- **`E K_N ≤ √N / c`.** -/
theorem fvc_R_EK_sqrt {D : Ω → ℕ} (hD : Measurable D) (hJm : ∀ k, Measurable (J k))
    (hmono : ∀ k, ∀ᵐ ω ∂P, J k ω ≤ J (k + 1) ω)
    (hsplit : ∀ (k n : ℕ) (S : Set ℕ), P ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ S}) =
      P {ω | J k ω = n} * P {ω | D ω ∈ S}) {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N)
    (hlow : ENNReal.ofReal (c / Real.sqrt N) ≤ P {ω | N ≤ D ω}) :
    ∑' k, P {ω | J k ω < N} ≤ ENNReal.ofReal (Real.sqrt N / c) := by
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine (fvc_R_EK_le hD hJm hmono hsplit N).trans ?_
  calc (P {ω | N ≤ D ω})⁻¹ ≤ (ENNReal.ofReal (c / Real.sqrt N))⁻¹ := ENNReal.inv_le_inv.2 hlow
    _ = ENNReal.ofReal (Real.sqrt N / c) := by
        rw [← ENNReal.ofReal_inv_of_pos (div_pos hc hsN), inv_div]

/-- **Lemma 17 (abstract): `T_N/N` is tight.** -/
theorem fvc_R_overshoot_abs (hJ0 : ∀ ω, J 0 ω = 0) {D : Ω → ℕ} (hD : Measurable D)
    (hJm : ∀ k, Measurable (J k))
    (hmono : ∀ k, ∀ᵐ ω ∂P, J k ω ≤ J (k + 1) ω)
    (hsplit : ∀ (k n : ℕ) (S : Set ℕ), P ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ S}) =
      P {ω | J k ω = n} * P {ω | D ω ∈ S})
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal (c / Real.sqrt N) ≤ P {ω | N ≤ D ω})
    (hup : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      P {ω | x < (D ω : ℝ)} ≤ ENNReal.ofReal (C / Real.sqrt x)) :
    ∀ ε > 0, ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
      P {ω | A * N < (fvc_R_T J N ω : ℝ)} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨c, hc, hlow⟩ := hlow
  obtain ⟨C, hC, hup⟩ := hup
  set a := C / (c * ε) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨2 + a ^ 2, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := (1 + a ^ 2) * N with hx
  have hx1 : 1 ≤ x := by nlinarith [sq_nonneg a]
  -- the covering
  have hcov : {ω | (2 + a ^ 2) * N < (fvc_R_T J N ω : ℝ)} ⊆
      ⋃ k, ⋃ n ∈ Finset.range N,
        ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ {m : ℕ | x < (m : ℝ)}}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, fvc_R_T, fvc_R_K] at hω
    set S := {k | N ≤ J k ω} with hS
    have hne : S.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      rw [hem, Nat.sInf_empty, hJ0] at hω
      simp at hω; nlinarith [sq_nonneg a]
    have hmem : N ≤ J (sInf S) ω := Nat.sInf_mem hne
    have hK0 : sInf S ≠ 0 := by
      intro h0; rw [h0, hJ0] at hmem; omega
    obtain ⟨k, hk⟩ : ∃ k, sInf S = k + 1 := ⟨sInf S - 1, by omega⟩
    have hkS : k ∉ S := Nat.notMem_of_lt_sInf (by omega)
    simp only [hS, Set.mem_ofPred_eq, not_le] at hkS
    rw [hk] at hmem hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range,
      exists_prop]
    refine ⟨k, J k ω, hkS, rfl, ?_⟩
    rw [Nat.cast_sub (by omega)]
    have : (J k ω : ℝ) < N := by exact_mod_cast hkS
    rw [hx]; nlinarith
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  have hsa : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsa' : a ≤ Real.sqrt (1 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  calc P {ω | (2 + a ^ 2) * N < (fvc_R_T J N ω : ℝ)}
      ≤ P (⋃ k, ⋃ n ∈ Finset.range N,
        ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ {m : ℕ | x < (m : ℝ)}})) :=
        measure_mono hcov
    _ ≤ ∑' k, P (⋃ n ∈ Finset.range N,
        ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ {m : ℕ | x < (m : ℝ)}})) :=
        measure_iUnion_le _
    _ ≤ ∑' k, ∑ n ∈ Finset.range N,
        P ({ω | J k ω = n} ∩ {ω | J (k + 1) ω - J k ω ∈ {m : ℕ | x < (m : ℝ)}}) :=
        tsum_le_tsum fun k => measure_biUnion_finset_le _ _
    _ = ∑' k, P {ω | J k ω < N} * P {ω | x < (D ω : ℝ)} := by
        refine tsum_congr fun k => ?_
        simp_rw [hsplit k]
        rw [← Finset.sum_mul, fvc_R_sum_eq (hJm k)]; rfl
    _ = (∑' k, P {ω | J k ω < N}) * P {ω | x < (D ω : ℝ)} := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (Real.sqrt N / c) * ENNReal.ofReal (C / Real.sqrt x) := by
        gcongr
        · exact fvc_R_EK_sqrt hD hJm hmono hsplit hc hN (hlow N hN)
        · exact hup x hx1
    _ = ENNReal.ofReal (Real.sqrt N / c * (C / Real.sqrt x)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [hx, Real.sqrt_mul (by positivity)]
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        have : C = a * (c * ε) := by rw [ha]; field_simp
        rw [this]
        have h1 : Real.sqrt N * (a * (c * ε)) ≤ Real.sqrt N * (Real.sqrt (1 + a ^ 2) * (c * ε)) :=
          by gcongr
        nlinarith

omit [IsProbabilityMeasure P] in
/-- **Wald-type bound** (l.2072-2081): if the block functional of the block started at `J_k = n`
splits off with the law of the first block's, then the union over the blocks started before
`N` has probability at most `E K_N · P(E_0)`. -/
theorem fvc_R_max_abs (hJm : ∀ k, Measurable (J k)) (E : ℕ → ℕ → Set Ω) (E0 : Set Ω)
    (hE : ∀ k n, P ({ω | J k ω = n} ∩ E k n) = P {ω | J k ω = n} * P E0) (N : ℕ) :
    P (⋃ k, ⋃ n ∈ Finset.range N, ({ω | J k ω = n} ∩ E k n)) ≤
      (∑' k, P {ω | J k ω < N}) * P E0 := by
  calc P (⋃ k, ⋃ n ∈ Finset.range N, ({ω | J k ω = n} ∩ E k n))
      ≤ ∑' k, P (⋃ n ∈ Finset.range N, ({ω | J k ω = n} ∩ E k n)) := measure_iUnion_le _
    _ ≤ ∑' k, ∑ n ∈ Finset.range N, P ({ω | J k ω = n} ∩ E k n) :=
        tsum_le_tsum fun k => measure_biUnion_finset_le _ _
    _ = ∑' k, P {ω | J k ω < N} * P E0 := by
        refine tsum_congr fun k => ?_
        simp_rw [hE k]
        rw [← Finset.sum_mul, fvc_R_sum_eq (hJm k)]
    _ = _ := ENNReal.tsum_mul_right

end Renewal

/-! ## Tail bounds from an asymptotic -/

/-- From `n^{1/2} f(n) → a > 0` (`f` antitone, `0 ≤ f ≤ 1`): `f(N) ≥ c N^{-1/2}` for `N ≥ 1`
and `f(⌊x⌋) ≤ C x^{-1/2}` for real `x ≥ 1`. -/
theorem fvc_R_tail_of_tendsto {f : ℕ → ℝ} (hf : Antitone f) (hf1 : ∀ n, f n ≤ 1) {a : ℝ}
    (ha : 0 < a) (h : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) * f n) atTop (𝓝 a)) :
    (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c / Real.sqrt N ≤ f N) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → f ⌊x⌋₊ ≤ C / Real.sqrt x) := by
  have hev := h.eventually (Ioo_mem_nhds (show a / 2 < a by linarith) (show a < 2 * a by linarith))
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 hev
  set n0 := max n1 1 with hn0
  have hn0' : ∀ n, n0 ≤ n → a / 2 < Real.sqrt n * f n ∧ Real.sqrt n * f n < 2 * a := by
    intro n hn
    have := hn1 n (le_trans (le_max_left _ _) hn)
    rw [← Real.sqrt_eq_rpow] at this
    exact this
  have hn01 : (1 : ℝ) ≤ n0 := by exact_mod_cast le_max_right n1 1
  have hs0 : 1 ≤ Real.sqrt n0 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn01
  refine ⟨⟨a / (2 * Real.sqrt n0), by positivity, fun N hN => ?_⟩,
    ⟨4 * a + Real.sqrt n0, by positivity, fun x hx => ?_⟩⟩
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsN : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN'
    rw [div_le_iff₀ (by positivity)]
    rcases le_or_gt n0 N with hle | hlt
    · have := (hn0' N hle).1
      rw [div_le_iff₀ (by positivity)]
      have hu : 0 ≤ Real.sqrt N * f N := by linarith
      have := mul_le_mul_of_nonneg_left hs0 hu
      nlinarith
    · have h0 := (hn0' n0 le_rfl).1
      have hmono : f n0 ≤ f N := hf hlt.le
      have hf0 : 0 < f n0 := by
        by_contra hneg; push Not at hneg; nlinarith [Real.sqrt_nonneg n0]
      rw [div_le_iff₀ (by positivity)]
      have h1 : Real.sqrt n0 * f n0 ≤ Real.sqrt n0 * f N := by gcongr
      have h2 : f N ≤ f N * Real.sqrt N := le_mul_of_one_le_right (by linarith) hsN
      have h3 : Real.sqrt n0 * f N ≤ Real.sqrt n0 * (f N * Real.sqrt N) := by gcongr
      nlinarith
  · set n := ⌊x⌋₊ with hn
    have hn1' : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
    have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxn : x < n + 1 := Nat.lt_floor_add_one x
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
    rw [le_div_iff₀ hsx]
    rcases le_or_gt n0 n with hle | hlt
    · have h2 := (hn0' n hle).2
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
      have hsq : Real.sqrt x ≤ 2 * Real.sqrt n := by
        rw [show (2 : ℝ) * Real.sqrt n = Real.sqrt (4 * n) by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hfn : 0 ≤ f n ∨ f n < 0 := le_or_gt 0 (f n)
      rcases hfn with hfn | hfn
      · nlinarith [Real.sqrt_nonneg n0, Real.sqrt_nonneg n]
      · nlinarith [Real.sqrt_nonneg n0]
    · have hxle : x ≤ n0 := by
        have : (n : ℝ) + 1 ≤ n0 := by exact_mod_cast hlt
        linarith
      have : Real.sqrt x ≤ Real.sqrt n0 := Real.sqrt_le_sqrt hxle
      have := hf1 n
      rcases le_or_gt 0 (f n) with hfn | hfn
      · nlinarith [Real.sqrt_nonneg n0]
      · nlinarith [Real.sqrt_nonneg n0]

end FV
