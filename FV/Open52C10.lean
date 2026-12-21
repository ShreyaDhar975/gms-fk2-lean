import FV.Open52C9
import FV.EndpointCount
import FV.CompletionDefs

/-!
# FV §15 (`fvf_Core52`), part C10: (C-IV-c) few flexible orders under `ℚₙ`

**`fvqc_fewF_Q`.** If `fve_FewF p ν` (superpolynomial bound on
`P[∃ j ≤ N, F(X(−j,−1)) > N^ν]`, proved as `fve_fewF` from `fve_Prem`) and `P(E_n)` has a
polynomial lower bound (supplied by `GMS.FK2.thm_empty_prob`), then
`ℚₙ[∃ b ∈ [1,2n], ∃ j ≤ 2n, F(X(b−j, b−1)) > (2n)^ν] → 0`.

**`fvqc_fewF_Q2`, `fvqc_F_emb_le`.** The two-colour version `fvqc_badF2 = badF ∪ sw⁻¹ badF`
also has `ℚₙ`-probability `→ 0`, and off it every prefix count of every embedded word
satisfies `F(emb_h,b(X), j) ≤ (2n)^ν` for `b ∈ [1,2n]`, `j ≤ 2n` (these are the counts in
`fvqc_prefOK`).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- The bad event for few `F` under `ℚₙ`: some window `X(b−j, b−1)` with `b ∈ [1,2n]`,
`j ≤ 2n` carries more than `(2n)^ν` flexible orders. -/
def fvqc_badF (n : ℕ) (ν : ℝ) : Set Seq :=
  {X | ∃ b : ℤ, 1 ≤ b ∧ b ≤ 2 * n ∧ ∃ j : ℕ, j ≤ 2 * n ∧
    (((2 * n : ℕ) : ℝ)) ^ ν < cF (window X (-(j : ℤ) + b) (-1 + b))}

/-- The fixed-`b` slice of the bad event is the preimage under `shiftBy b` of the event of
`fve_FewF` at level `2n`. -/
lemma fvqc_badF_eq (n : ℕ) (ν : ℝ) :
    fvqc_badF n ν = ⋃ b ∈ Finset.Icc (1 : ℤ) (2 * n), VC.shiftBy b ⁻¹'
      {X | ∃ j : ℕ, j ≤ 2 * n ∧ (((2 * n : ℕ) : ℝ)) ^ ν < cF (window X (-(j : ℤ)) (-1))} := by
  ext X
  simp only [fvqc_badF, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, mem_preimage,
    GMS.FK2.window_shiftBy, exists_prop]
  constructor
  · rintro ⟨b, h1, h2, j, hj, hF⟩
    exact ⟨b, ⟨h1, h2⟩, j, hj, hF⟩
  · rintro ⟨b, ⟨h1, h2⟩, j, hj, hF⟩
    exact ⟨b, h1, h2, j, hj, hF⟩

/-- Outer measure is not increased by preimages under a measure-preserving map. -/
lemma fvqc_preimage_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {T : α → β} (hT : MeasurePreserving T μ ν) (S : Set β) :
    μ (T ⁻¹' S) ≤ ν S := by
  calc μ (T ⁻¹' S) ≤ μ (T ⁻¹' toMeasurable ν S) :=
        measure_mono (preimage_mono (subset_toMeasurable ν S))
    _ = ν (toMeasurable ν S) := hT.measure_preimage (measurableSet_toMeasurable ν S).nullMeasurableSet
    _ = ν S := measure_toMeasurable S

/-- `μ(badF n ν) ≤ 2n · μ[∃ j ≤ 2n, F(X(−j,−1)) > (2n)^ν]`. -/
lemma fvqc_badF_le (p : unitInterval) (n : ℕ) (ν : ℝ) :
    mu p (fvqc_badF n ν) ≤ (2 * n : ℕ) * mu p
      {X | ∃ j : ℕ, j ≤ 2 * n ∧ (((2 * n : ℕ) : ℝ)) ^ ν < cF (window X (-(j : ℤ)) (-1))} := by
  rw [fvqc_badF_eq]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun b _ => fvqc_preimage_le (VC.mp_shiftBy p b) _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  simp only [Int.card_Icc, add_sub_cancel_right]
  norm_cast

/-- **(C-IV-c) Few `F` under `ℚₙ`.** -/
theorem fvqc_fewF_Q (p : unitInterval) {ν : ℝ} (hFew : fve_FewF p ν)
    (hLB : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (-K) ≤ (mu p (EmptyEvent n)).toReal) :
    Tendsto (fun n => (fvt_Q p n (fvqc_badF n ν)).toReal) atTop (𝓝 0) := by
  obtain ⟨K, N, hN⟩ := hLB
  obtain ⟨C, hC⟩ := hFew (K + 2)
  set D : ℝ := 2 * |C| * (2 : ℝ) ^ (-(K + 2))
  refine squeeze_zero' (Eventually.of_forall fun n => ENNReal.toReal_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat D)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hE := hN n hnN
  have hEpos : 0 < (mu p (EmptyEvent n)).toReal := lt_of_lt_of_le (by positivity) hE
  have hEne : mu p (EmptyEvent n) ≠ 0 := by
    intro h0; rw [h0] at hEpos; simp at hEpos
  -- `ℚₙ(bad) ≤ μ(bad) / μ(E_n)`
  have h1 : (fvt_Q p n (fvqc_badF n ν)).toReal ≤
      (mu p (fvqc_badF n ν)).toReal / (mu p (EmptyEvent n)).toReal := by
    rw [fvt_Q, cond_apply (fve_ep_meas_empty n), ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
    gcongr
    · exact measure_ne_top _ _
    · exact inter_subset_right
  -- `μ(bad) ≤ 2n · C (2n)^{−(K+2)}`
  have h2n : 1 ≤ 2 * n := by omega
  have hC' := hC (2 * n) h2n
  have h2 : (mu p (fvqc_badF n ν)).toReal ≤ ((2 * n : ℕ) : ℝ) * (|C| *
      (((2 * n : ℕ) : ℝ)) ^ (-(K + 2))) := by
    have := fvqc_badF_le p n ν
    have h' := ENNReal.toReal_mono (by
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) this
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h'
    refine h'.trans ?_
    gcongr
    exact hC'.trans (by gcongr; exact le_abs_self C)
  have hpow : (((2 * n : ℕ) : ℝ)) ^ (-(K + 2)) = (2 : ℝ) ^ (-(K + 2)) * (n : ℝ) ^ (-(K + 2)) := by
    push_cast
    exact Real.mul_rpow (by norm_num) hnpos.le
  have hK : (n : ℝ) ^ (-(K + 2)) * (n : ℝ) ^ K = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_add hnpos, show -(K + 2) + K = (-1 : ℝ) + (-1) by ring,
      Real.rpow_add hnpos, Real.rpow_neg_one]
  have hEinv : ((mu p (EmptyEvent n)).toReal)⁻¹ ≤ (n : ℝ) ^ K := by
    have : ((n : ℝ) ^ (-K))⁻¹ = (n : ℝ) ^ K := by
      rw [← Real.rpow_neg hnpos.le, neg_neg]
    rw [← this]
    exact inv_anti₀ (by positivity) hE
  calc (fvt_Q p n (fvqc_badF n ν)).toReal
      ≤ (mu p (fvqc_badF n ν)).toReal / (mu p (EmptyEvent n)).toReal := h1
    _ ≤ (((2 * n : ℕ) : ℝ) * (|C| * (((2 * n : ℕ) : ℝ)) ^ (-(K + 2)))) * (n : ℝ) ^ K := by
        rw [div_eq_mul_inv]
        gcongr
    _ = D / n := by
        rw [hpow]
        have : (((2 * n : ℕ) : ℝ)) = 2 * n := by push_cast; ring
        rw [this]
        simp only [D]
        field_simp
        rw [mul_assoc _ ((n : ℝ) ^ (-(K + 2))), hK]
        field_simp

/-- The two-colour bad event. -/
def fvqc_badF2 (n : ℕ) (ν : ℝ) : Set Seq := fvqc_badF n ν ∪ fvqc_sw false ⁻¹' fvqc_badF n ν

/-- Off `badF2`, the prefix counts of all embedded words are at most `(2n)^ν`. -/
lemma fvqc_F_emb_le {n : ℕ} {ν : ℝ} {X : Seq} (hX : X ∉ fvqc_badF2 n ν) (h : Bool) {b : ℤ}
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * n) {j : ℕ} (hj : j ≤ 2 * n) :
    (fvf_F (fvqc_emb h b X) j : ℝ) ≤ (((2 * n : ℕ) : ℝ)) ^ ν := by
  unfold fvf_F
  rw [fvqc_W_emb]
  by_contra hlt
  push Not at hlt
  apply hX
  have hw : window (fvqc_sw h X) (b - j) (b - 1) = window (fvqc_sw h X) (-(j : ℤ) + b) (-1 + b) := by
    congr 1 <;> ring
  rw [hw] at hlt
  cases h
  · exact Or.inr ⟨b, hb1, hb2, j, hj, hlt⟩
  · exact Or.inl ⟨b, hb1, hb2, j, hj, hlt⟩

/-- **(C-IV-c), two colours.** -/
theorem fvqc_fewF_Q2 (p : unitInterval) {ν : ℝ} (hFew : fve_FewF p ν)
    (hLB : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (-K) ≤ (mu p (EmptyEvent n)).toReal) :
    Tendsto (fun n => (fvt_Q p n (fvqc_badF2 n ν)).toReal) atTop (𝓝 0) := by
  have h1 := fvqc_fewF_Q p hFew hLB
  have hsw : ∀ n, fvt_Q p n (fvqc_sw false ⁻¹' fvqc_badF n ν) ≤ fvt_Q p n (fvqc_badF n ν) := by
    intro n
    rw [fvt_Q, cond_apply (fve_ep_meas_empty n), cond_apply (fve_ep_meas_empty n)]
    refine mul_le_mul_right ?_ _
    have : EmptyEvent n ∩ fvqc_sw false ⁻¹' fvqc_badF n ν =
        fvqc_sw false ⁻¹' (EmptyEvent n ∩ fvqc_badF n ν) := by
      ext X
      simp only [mem_inter_iff, mem_preimage, fvqc_empty_sw]
    rw [this]
    exact fvqc_preimage_le (fvqc_mp_sw p false) _
  have h2 : ∀ n, (fvt_Q p n (fvqc_badF2 n ν)).toReal ≤ 2 * (fvt_Q p n (fvqc_badF n ν)).toReal := by
    intro n
    have : IsFiniteMeasure (fvt_Q p n) := by unfold fvt_Q; infer_instance
    have hle : fvt_Q p n (fvqc_badF2 n ν) ≤ 2 * fvt_Q p n (fvqc_badF n ν) := by
      refine (measure_union_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add le_rfl (hsw n)
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this
  have h3 : Tendsto (fun n => 2 * (fvt_Q p n (fvqc_badF n ν)).toReal) atTop (𝓝 0) := by
    simpa using h1.const_mul 2
  exact squeeze_zero (fun n => ENNReal.toReal_nonneg) h2 h3

end FV
