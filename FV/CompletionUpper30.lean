import FV.CompletionUpperM

/-!
# FV result 30: Proposition `completion-upper` (l.2987)

`fve_completion_upper : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁`.

Assembly (l.2995-3139): the regularized time `π̃` of Proposition `shield-regularize` with
`ε₂ = ε₁/2`, `M = 2`; `E_n^l ∩ S_x` splits into the shells `E ∩ T_k` and the
flexible-order exception (`fve_FewF` with `A = 8`, independent of the history `x`); the shells are
bounded by `fve_U_shell_kernel` and `fve_U_shell`; the exponential series converges; the
exceptional term is absorbed by `Λ_n ≥ c₀ n^{-7}`.

Remark: the paper restricts the shells to `k + 1 ≤ η m/L` so that `r ≤ C₀(h∧c)`; the
formalized GSII bound `corner_local_upper` has no such hypothesis, so no truncation is needed.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- The fresh-word flexible-order exception. -/
def fve_U_bad (ν : ℝ) (n : ℕ) : Set Seq :=
  {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))}

lemma fve_U_bad_meas (ν : ℝ) (n : ℕ) : MeasurableSet (fve_U_bad ν n) := by
  have e : fve_U_bad ν n = ⋃ j, ⋃ (_ : j ≤ n),
      {X : Seq | (fun r : Reduced => (n : ℝ) ^ ν < cF r) (reduce (segment X (-(j : ℤ)) (-1)))} := by
    ext X; simp [fve_U_bad, window]
  rw [e]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    fve_U_seg_meas _ _ reduce (fun r => (n : ℝ) ^ ν < cF r)

lemma fve_U_bad_negDep (ν : ℝ) (n : ℕ) : fvd_R_NegDep (fve_U_bad ν n) := by
  intro X X' h
  simp only [fve_U_bad, mem_setOf_eq]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [fvd_R_window_congr (X := X) (X' := X') (fun i hi => h i (by
    simp only [Finset.mem_Icc] at hi; omega))]

lemma fve_U_summable {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ 6 * exp (-c * k) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 6 hc)
  have e : (fun k : ℕ => ((k : ℝ) + 1) ^ 6 * exp (-c * k)) =
      fun k : ℕ => exp c * (((k + 1 : ℕ) : ℝ) ^ 6 * exp (-c * ((k + 1 : ℕ) : ℝ))) := by
    funext k
    push_cast
    rw [show -c * ((k : ℝ) + 1) = -c * k + -c by ring, exp_add]
    have : exp c * exp (-c) = 1 := by rw [← exp_add]; simp
    calc ((k : ℝ) + 1) ^ 6 * exp (-c * k) = ((k : ℝ) + 1) ^ 6 * exp (-c * k) * (exp c * exp (-c)) := by
          rw [this, mul_one]
      _ = _ := by ring
  rw [e]
  exact h.mul_left _

set_option maxHeartbeats 1600000 in
/-- **Proposition `completion-upper`** (result 30). -/
theorem fve_completion_upper {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₀ ε₁ : ℝ} (hP : fve_Prem)
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν) : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁ := by
  intro ξb hξb hξb1 CF hCF
  have hpar' := hpar
  obtain ⟨hp0, hp1, hν1, hν2, hξν, hξ1, hε₀, hε₁⟩ := hpar'
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  have hμh : 1 / 2 < GMS.coneMu p := by linarith
  have hν0 : 0 ≤ ν := by linarith
  have hξ0 : 0 < ξ := by linarith
  obtain ⟨Creg, -, L₀, hreg⟩ := fvd_shield_regularize hP.SC hP.LC hP.RWT hP.Harris hP.Gap hp0 hp1
    (ε₁ := ε₁) (ε₂ := ε₁ / 2) (M := 2) (by linarith) (by linarith) (by norm_num)
  obtain ⟨K, c, hK, hc, hker⟩ := fve_U_shell_kernel (ν := ν) hP hpar
  obtain ⟨KS, hKS, t₀, hshell⟩ := fve_U_shell hP hpar hψ hPot0 hPot2 (by linarith : (0 : ℝ) ≤ CF)
  obtain ⟨c₀, hc₀, tΛ, htΛ, hΛ⟩ := fve_U_Lam_lower ξ hψ hPot0 hPot2 hp0 hμh
  obtain ⟨C8, hC8⟩ := hF 8
  have hC80 : 0 ≤ C8 := by
    have h := hC8 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact le_trans ENNReal.toReal_nonneg h
  obtain ⟨n₁, hn₁⟩ := fve_U_L_ge_of hξ0 (max L₀ (max 1 (max t₀ tΛ)))
  obtain ⟨n₂, hn₂⟩ := fve_U_L_large hν0 (by linarith : ν < ξ / 2) (2 * CF + 1) 1
  set Ssum := ∑' k : ℕ, ((k : ℝ) + 1) ^ 6 * exp (-c * k)
  have hS0' : 0 ≤ Ssum := tsum_nonneg fun k => by positivity
  set K' := K * (2 + 4 * max Creg 1)
  have hK'0 : 0 < K' := by
    have : 0 ≤ max Creg 1 := le_trans zero_le_one (le_max_right _ _); positivity
  refine ⟨K' * KS * Ssum + C8 / c₀ + 1, by positivity, max (max n₁ n₂) 1,
    fun n hn l hl x hx hxb hm hfx => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : 1 ≤ n := le_trans (le_max_right _ _) hn
  set L := fve_L ξ n with hLdef
  have hLK := hn₁ n hn1
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLK
  have hLL₀ : L₀ ≤ L := le_trans (le_max_left _ _) hLK
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have ht₀ : t₀ ≤ L ^ 2 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _) |>.trans hLK) hLsq
  have htΛ' : tΛ ≤ L ^ 2 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _) |>.trans hLK) hLsq
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnu0 : 0 ≤ (n : ℝ) ^ ν := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLν : (CF + 1) * (n : ℝ) ^ ν + fve_U_F CF ν n ≤ L := by
    have h := hn₂ n hn2
    have : (fve_U_F CF ν n : ℝ) < CF * (n : ℝ) ^ ν + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) hnu0)
    have : CF * (n : ℝ) ^ ν ≤ 2 * CF * (n : ℝ) ^ ν := by nlinarith
    linarith
  set m := min (fve_h x) (fve_c x) with hmdef
  have hLm : L ≤ m := by
    have h1 : (L : ℝ) ≤ (n : ℝ) ^ (ξ / 2) := fve_U_L_le ξ n
    have h2 : (n : ℝ) ^ (ξ / 2) ≤ (n : ℝ) ^ (ξb / 2) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have : (L : ℝ) ≤ m := le_trans (le_trans h1 h2) hm
    exact_mod_cast this
  have hlL : (l : ℝ) ≤ L / ε₀ := hl.2
  -- `m < n`
  have hmn : m ≤ n := by
    have h1 : m ≤ fve_h x := min_le_left _ _
    have h2 : fve_h x ≤ (reduce x).orders.length := List.count_le_length
    have h3 : (reduce x).orders.length ≤ (reduce x).length := by
      simp only [Reduced.length]; omega
    have h4 := Sheffield.Proved.Frac.reduce_length_le x
    have : (x.length : ℝ) < n := by
      have : 0 ≤ (L : ℝ) ^ 2 / ε₁ := by positivity
      linarith
    have : x.length < n := by exact_mod_cast this
    omega
  have hm1 : 1 ≤ m := le_trans hL1 hLm
  -- the regularized time
  obtain ⟨πt, hπt⟩ := hreg L hLL₀ (fve_a ξ ε₁ n)
  -- the decomposition
  set N := x.length
  have hcover : fve_E ξ ε₁ n l ∩ fve_S x ⊆ (⋃ k, fve_E ξ ε₁ n l ∩ fve_U_T ν ξ ε₁ CF n l x k) ∪
      (fve_S x ∩ shiftBy (-(N : ℤ)) ⁻¹' fve_U_bad ν n) := by
    rintro X ⟨hE, hSx⟩
    obtain ⟨hJn, -, hπJ⟩ := id hE
    have hπn : fve_U_pi ξ ε₁ n X < n := hJn ▸ hπJ
    by_cases hfp : (fve_U_fp ξ ε₁ n X : ℝ) ≤ (CF + 1) * (n : ℝ) ^ ν
    · left
      exact mem_iUnion.2 ⟨_, hE, ⟨hπJ, hπn, hSx, hfp⟩, rfl⟩
    · right
      refine ⟨hSx, ?_⟩
      push Not at hfp
      have hNa := fve_U_a_gt hx
      have haj := fve_U_pi_ge hπJ
      have hNj : N ≤ fve_U_pi ξ ε₁ n X := by omega
      have hZ := fvd_R_J_lt hπJ
      have hRx : window X (-(N : ℤ)) (-1) = reduce x := by
        simp only [window]; rw [show segment X (-(N : ℤ)) (-1) = x from hSx]
      have hR : (window X (-(N : ℤ)) (-1)).burgers = [] := by rw [hRx]; exact hxb
      obtain ⟨-, -, -, -, h5⟩ := fve_U_split_counts hNj hZ hR .H
      rw [fvd_R_window_shift X hNj, hRx] at h5
      refine ⟨fve_U_pi ξ ε₁ n X - N, by omega, ?_⟩
      have e1 : (fve_U_fp ξ ε₁ n X) = (window X (-(fve_U_pi ξ ε₁ n X : ℤ)) (-1)).orders.count .flex := rfl
      have h5' : (fve_U_fp ξ ε₁ n X : ℝ) ≤
          (window (shiftBy (-(N : ℤ)) X) (-((fve_U_pi ξ ε₁ n X - N : ℕ) : ℤ)) (-1)).orders.count .flex
            + fve_f x := by rw [e1]; exact_mod_cast h5
      show (n : ℝ) ^ ν < ((window (shiftBy (-(N : ℤ)) X) (-((fve_U_pi ξ ε₁ n X - N : ℕ) : ℤ)) (-1)).orders.count .flex : ℕ)
      have : CF * (n : ℝ) ^ ν + (n : ℝ) ^ ν = (CF + 1) * (n : ℝ) ^ ν := by ring
      linarith
  -- the shells
  set Q := ψ₀ (((m ^ 2 : ℕ)) : ℝ) * psi2 p ((L : ℝ) ^ 2) * ((m : ℕ) : ℝ) ^ (-2 - 2 * GMS.coneMu p) *
    (L : ℝ) ^ (2 + 2 * GMS.coneMu p)
  have hQ0 : 0 ≤ Q := by
    have := hψ.1 (((m ^ 2 : ℕ)) : ℝ)
    have : 0 < psi2 p ((L : ℝ) ^ 2) := by
      have := fve_U_psi2_pos p (k := L ^ 2) (by nlinarith); push_cast at this; exact this
    positivity
  set Sx := (mu p (fve_S x)).toReal
  have hSx0 : 0 ≤ Sx := ENNReal.toReal_nonneg
  set b : ℕ → ℝ := fun k => K' / (L : ℝ) ^ 3 * KS * Q * Sx * (((k : ℝ) + 1) ^ 6 * exp (-c * k))
  have hb0 : ∀ k, 0 ≤ b k := fun k => by positivity
  have hbk : ∀ k, mu p (fve_E ξ ε₁ n l ∩ fve_U_T ν ξ ε₁ CF n l x k) ≤ ENNReal.ofReal (b k) := by
    intro k
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hker CF n l k x πt Creg 2 hπt le_rfl hL1 hx hlL
    have h2 := hshell n l k x ht₀ hL1 hLν hLm hlL hx hxb hfx
    have hexp : 0 ≤ K' / (L : ℝ) ^ 3 * exp (-c * k) := by positivity
    calc _ ≤ K' / (L : ℝ) ^ 3 * exp (-c * k) * (mu p (fve_U_T ν ξ ε₁ CF n l x k)).toReal := h1
      _ ≤ K' / (L : ℝ) ^ 3 * exp (-c * k) * (KS * ((k : ℝ) + 1) ^ 6 * Q * Sx) :=
          mul_le_mul_of_nonneg_left h2 hexp
      _ = b k := by simp only [b]; ring
  have hsum : Summable b := by
    have := (fve_U_summable hc).mul_left (K' / (L : ℝ) ^ 3 * KS * Q * Sx)
    exact this
  have htsum : ∑' k, b k = K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum := tsum_mul_left
  -- the exception
  have hbad : mu p (fve_S x ∩ shiftBy (-(N : ℤ)) ⁻¹' fve_U_bad ν n) ≤
      ENNReal.ofReal (Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ)))) := by
    rw [fvd_R_indep p N (A := fve_S x) (fvd_R_segDep x) (fve_U_bad_meas ν n) (fve_U_bad_negDep ν n),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fve_S x)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fve_U_bad ν n)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (hC8 n hn0) hSx0
  have htot : mu p (fve_E ξ ε₁ n l ∩ fve_S x) ≤
      ENNReal.ofReal (K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum + Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ)))) := by
    calc mu p (fve_E ξ ε₁ n l ∩ fve_S x)
        ≤ mu p (⋃ k, fve_E ξ ε₁ n l ∩ fve_U_T ν ξ ε₁ CF n l x k) +
          mu p (fve_S x ∩ shiftBy (-(N : ℤ)) ⁻¹' fve_U_bad ν n) :=
          le_trans (measure_mono hcover) (measure_union_le _ _)
      _ ≤ ∑' k, ENNReal.ofReal (b k) + ENNReal.ofReal (Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ)))) :=
          add_le_add (le_trans (measure_iUnion_le _) (ENNReal.tsum_le_tsum hbk)) hbad
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hsum, htsum,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) htot
  -- comparison with `Λ_n(m)`
  have hLam : fve_Lam p ψ₀ ξ n (m ^ 2) = Q / (L : ℝ) ^ 3 := by
    unfold fve_Lam
    simp only [Q]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rw [show (((m ^ 2 : ℕ)) : ℝ) = ((m : ℕ) : ℝ) ^ 2 by push_cast; ring]
    rw [fve_U_sq_rpow hm0]
    have e : (L : ℝ) ^ (2 * GMS.coneMu p - 1) = (L : ℝ) ^ (2 + 2 * GMS.coneMu p) / (L : ℝ) ^ 3 := by
      rw [show 2 * GMS.coneMu p - 1 = (2 + 2 * GMS.coneMu p) - (3 : ℕ) by push_cast; ring,
        Real.rpow_sub hL0, Real.rpow_natCast]
    rw [e, show 2 * (-1 - GMS.coneMu p) = -2 - 2 * GMS.coneMu p by ring]
    push_cast
    ring
  have hΛlow := hΛ n (m ^ 2) (le_trans htΛ' (Nat.pow_le_pow_left hLm 2))
    (Nat.pow_le_pow_left hmn 2) htΛ' (fve_U_L_sq_le hξ0 hξ1.le n)
  have hn8 : C8 * (n : ℝ) ^ (-(8 : ℝ)) ≤ C8 / c₀ * fve_Lam p ψ₀ ξ n (m ^ 2) := by
    have hnpos : (0 : ℝ) < n := by linarith
    have e : (n : ℝ) ^ (-(8 : ℝ)) = 1 / (n : ℝ) ^ 8 := by
      rw [Real.rpow_neg hnpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e]
    have h7 : 1 / (n : ℝ) ^ 8 ≤ 1 / (n : ℝ) ^ 7 := by
      apply one_div_le_one_div_of_le (by positivity)
      calc (n : ℝ) ^ 7 = (n : ℝ) ^ 7 * 1 := by ring
        _ ≤ (n : ℝ) ^ 7 * n := by gcongr
        _ = (n : ℝ) ^ 8 := by ring
    have : 1 / (n : ℝ) ^ 7 ≤ fve_Lam p ψ₀ ξ n (m ^ 2) / c₀ := by
      rw [le_div_iff₀ hc₀]; calc 1 / (n : ℝ) ^ 7 * c₀ = c₀ / (n : ℝ) ^ 7 := by ring
        _ ≤ _ := hΛlow
    calc C8 * (1 / (n : ℝ) ^ 8) ≤ C8 * (fve_Lam p ψ₀ ξ n (m ^ 2) / c₀) :=
          mul_le_mul_of_nonneg_left (le_trans h7 this) hC80
      _ = _ := by ring
  have hΛ0 : 0 ≤ fve_Lam p ψ₀ ξ n (m ^ 2) := by rw [hLam]; positivity
  calc (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal
      ≤ K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum + Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ))) := hreal
    _ ≤ K' * KS * Ssum * fve_Lam p ψ₀ ξ n (m ^ 2) * Sx +
          Sx * (C8 / c₀ * fve_Lam p ψ₀ ξ n (m ^ 2)) := by
        have : K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum =
            K' * KS * Ssum * fve_Lam p ψ₀ ξ n (m ^ 2) * Sx := by rw [hLam]; ring
        rw [this]
        gcongr
    _ ≤ (K' * KS * Ssum + C8 / c₀ + 1) * fve_Lam p ψ₀ ξ n (m ^ 2) * Sx := by
        have : 0 ≤ fve_Lam p ψ₀ ξ n (m ^ 2) * Sx := mul_nonneg hΛ0 hSx0
        nlinarith

end FV
