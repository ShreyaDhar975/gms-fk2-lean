import FV.CompletionTimeMeas

/-!
# FV chunk D2, results 32–33: analytic facts about `Λ_n`

* `fve_T_lam_cmp`: Potter comparison `Λ_n(√s) ≤ C (t/s₀)^{2+μ} Λ_n(√t)` for `t₀ ≤ s₀ ≤ s`,
  `s₀ ≤ t` (this covers both "the actual minimum count exceeds the lower bound" and the
  dyadic loss of the paper).
* `fve_T_lam_lower`: `Λ_n(√t) ≥ c n^{−5}` for `t₀ ≤ t ≤ n` and large `n`.
* elementary eventual inequalities for powers of `n` and for `L = ⌊n^{ξ/2}⌋`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- `x^{−1−μ} = y^{−1−μ} (y/x)^{1+μ}`. -/
lemma fve_T_rpow_shift {x y μ : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ (-1 - μ) = y ^ (-1 - μ) * (y / x) ^ (1 + μ) := by
  rw [show -1 - μ = -(1 + μ) by ring, Real.rpow_neg hx.le, Real.rpow_neg hy.le,
    Real.div_rpow hy.le hx.le]
  have h1 : 0 < x ^ (1 + μ) := Real.rpow_pos_of_pos hx _
  have h2 : 0 < y ^ (1 + μ) := Real.rpow_pos_of_pos hy _
  field_simp

lemma fve_T_lam_eq (p : unitInterval) (ψ₀ : ℝ → ℝ) (ξ : ℝ) (n s : ℕ) :
    fve_Lam p ψ₀ ξ n s = (ψ₀ s * (s : ℝ) ^ (-1 - GMS.coneMu p)) *
      (psi2 p ((fve_L ξ n : ℝ) ^ 2) * (fve_L ξ n : ℝ) ^ (2 * GMS.coneMu p - 1)) := by
  unfold fve_Lam; ring

/-- **Potter comparison for `Λ_n`.** -/
theorem fve_T_lam_cmp {p : unitInterval} {ψ₀ : ℝ → ℝ} (hpos : ∀ t, 0 < ψ₀ t)
    (hPot : fve_Potter ψ₀) (hμ0 : 0 < GMS.coneMu p) (h2pos : ∀ t, 0 < psi2 p t) (ξ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ n s s₀ t : ℕ, t₀ ≤ s₀ → s₀ ≤ s → s₀ ≤ t →
      fve_Lam p ψ₀ ξ n s ≤ C * ((t : ℝ) / s₀) ^ (2 + GMS.coneMu p) * fve_Lam p ψ₀ ξ n t := by
  set μ := GMS.coneMu p
  obtain ⟨C, hC, a₀, ha₀⟩ := hPot 1 one_pos
  refine ⟨C, hC, max a₀ 1, le_max_right _ _, fun n s s₀ t hs₀ hs ht => ?_⟩
  have hs₀1 : 1 ≤ s₀ := le_trans (le_max_right _ _) hs₀
  have hs₀a : a₀ ≤ s₀ := le_trans (le_max_left _ _) hs₀
  have hs0r : (0 : ℝ) < s₀ := by exact_mod_cast hs₀1
  have hsr : (0 : ℝ) < s := by exact_mod_cast (le_trans hs₀1 hs)
  have htr : (0 : ℝ) < t := by exact_mod_cast (le_trans hs₀1 ht)
  rw [fve_T_lam_eq, fve_T_lam_eq]
  set K := psi2 p ((fve_L ξ n : ℝ) ^ 2) * (fve_L ξ n : ℝ) ^ (2 * μ - 1)
  have hK : 0 ≤ K := mul_nonneg (h2pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hψt := (hpos t).le
  have hts0 : 1 ≤ (t : ℝ) / s₀ := by rw [le_div_iff₀ hs0r, one_mul]; exact_mod_cast ht
  have hg : ψ₀ s * (s : ℝ) ^ (-1 - μ) ≤
      C * ((t : ℝ) / s₀) ^ (2 + μ) * (ψ₀ t * (t : ℝ) ^ (-1 - μ)) := by
    rw [fve_T_rpow_shift hsr htr]
    have htpos : 0 ≤ (t : ℝ) ^ (-1 - μ) := by positivity
    rcases le_or_gt s t with hst | hts
    · have h1 := (ha₀ s t (le_trans hs₀a hs) hst).2
      rw [Real.rpow_one] at h1
      have e : ((t : ℝ) / s) * ((t : ℝ) / s) ^ (1 + μ) = ((t : ℝ) / s) ^ (2 + μ) := by
        rw [show (2 : ℝ) + μ = 1 + (1 + μ) by ring, Real.rpow_add (by positivity : (0:ℝ) < t / s) 1 (1 + μ),
          Real.rpow_one]
      have h3 : ((t : ℝ) / s) ^ (2 + μ) ≤ ((t : ℝ) / s₀) ^ (2 + μ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        exact div_le_div_of_nonneg_left htr.le hs0r (by exact_mod_cast hs)
      have hq : 0 ≤ ((t : ℝ) / s) ^ (1 + μ) := by positivity
      calc ψ₀ s * ((t : ℝ) ^ (-1 - μ) * ((t : ℝ) / s) ^ (1 + μ))
          ≤ (C * ((t : ℝ) / s) * ψ₀ t) * ((t : ℝ) ^ (-1 - μ) * ((t : ℝ) / s) ^ (1 + μ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C * (((t : ℝ) / s) * ((t : ℝ) / s) ^ (1 + μ)) * (ψ₀ t * (t : ℝ) ^ (-1 - μ)) := by ring
        _ ≤ C * ((t : ℝ) / s₀) ^ (2 + μ) * (ψ₀ t * (t : ℝ) ^ (-1 - μ)) := by
            rw [e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by linarith))
              (by positivity)
    · have h1 := (ha₀ t s (le_trans hs₀a ht) hts.le).1
      rw [Real.rpow_one] at h1
      have hts' : (t : ℝ) / s ≤ 1 := by rw [div_le_one hsr]; exact_mod_cast hts.le
      have e : ((s : ℝ) / t) * ((t : ℝ) / s) ^ (1 + μ) = ((t : ℝ) / s) ^ μ := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
        field_simp
      have h3 : ((t : ℝ) / s) ^ μ ≤ ((t : ℝ) / s₀) ^ (2 + μ) :=
        le_trans (Real.rpow_le_one (by positivity) hts' hμ0.le)
          (Real.one_le_rpow hts0 (by linarith))
      calc ψ₀ s * ((t : ℝ) ^ (-1 - μ) * ((t : ℝ) / s) ^ (1 + μ))
          ≤ (C * ((s : ℝ) / t) * ψ₀ t) * ((t : ℝ) ^ (-1 - μ) * ((t : ℝ) / s) ^ (1 + μ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C * (((s : ℝ) / t) * ((t : ℝ) / s) ^ (1 + μ)) * (ψ₀ t * (t : ℝ) ^ (-1 - μ)) := by ring
        _ ≤ C * ((t : ℝ) / s₀) ^ (2 + μ) * (ψ₀ t * (t : ℝ) ^ (-1 - μ)) := by
            rw [e]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by linarith))
              (by positivity)
  calc ψ₀ s * (s : ℝ) ^ (-1 - μ) * K
      ≤ (C * ((t : ℝ) / s₀) ^ (2 + μ) * (ψ₀ t * (t : ℝ) ^ (-1 - μ))) * K :=
        mul_le_mul_of_nonneg_right hg hK
    _ = _ := by ring

/-! ## Eventual inequalities -/

/-- `K n^a ≤ n^b` eventually, for `a < b`. -/
lemma fve_T_ev_pow {a b : ℝ} (hab : a < b) (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.2 hab)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.eventually (eventually_ge_atTop K))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn))
  have h1 : K ≤ (n : ℝ) ^ (b - a) := hn₀ n (le_trans (le_max_left _ _) hn)
  calc K * (n : ℝ) ^ a ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn1]; ring_nf

/-- `n^a ≥ K` eventually, for `a > 0`. -/
lemma fve_T_ev_pow_ge {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ (n : ℝ) ^ a := by
  obtain ⟨n₀, h⟩ := fve_T_ev_pow ha K
  exact ⟨n₀, fun n hn => by simpa using h n hn⟩

lemma fve_T_L_le (ξ : ℝ) (n : ℕ) : (fve_L ξ n : ℝ) ≤ (n : ℝ) ^ (ξ / 2) :=
  Nat.floor_le (by positivity)

lemma fve_T_L_sq_le {ξ : ℝ} (n : ℕ) : (fve_L ξ n : ℝ) ^ 2 ≤ (n : ℝ) ^ ξ := by
  have h := fve_T_L_le ξ n
  have h0 : (0 : ℝ) ≤ fve_L ξ n := Nat.cast_nonneg _
  calc (fve_L ξ n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (ξ / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = (n : ℝ) ^ ξ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

lemma fve_T_L_large {ξ : ℝ} (hξ : 0 < ξ) (K : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ fve_L ξ n := by
  obtain ⟨n₀, h⟩ := fve_T_ev_pow_ge (half_pos hξ) (K : ℝ)
  exact ⟨n₀, fun n hn => Nat.le_floor (h n hn)⟩

/-- **Lower bound for `Λ_n`.** -/
theorem fve_T_lam_lower {p : unitInterval} {ψ₀ : ℝ → ℝ} {ξ : ℝ} (hpos : ∀ t, 0 < ψ₀ t)
    (hPot : fve_Potter ψ₀) (hμ0 : 0 < GMS.coneMu p) (hμ1 : GMS.coneMu p < 1)
    (h2pos : ∀ t, 0 < psi2 p t) (hPot2 : fve_Potter (psi2 p)) (hξ : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ t₀ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℕ, t₀ ≤ t → t ≤ n →
      c * (n : ℝ) ^ (-5 : ℝ) ≤ fve_Lam p ψ₀ ξ n t := by
  set μ := GMS.coneMu p
  obtain ⟨C₁, hC₁, a₁, ha₁⟩ := hPot 1 one_pos
  obtain ⟨C₂, hC₂, a₂, ha₂⟩ := hPot2 1 one_pos
  set t₁ := max a₁ 1
  set t₂ := max a₂ 1
  obtain ⟨n₁, hn₁⟩ := fve_T_L_large hξ t₂
  set c₁ := ψ₀ t₁ * t₁ / C₁
  set c₂ := psi2 p t₂ * t₂ / C₂
  have hc₁ : 0 < c₁ := by have := hpos t₁; positivity
  have hc₂ : 0 < c₂ := by have := h2pos t₂; positivity
  -- generic lower bound `ψ(t) ≥ c/t`
  have hlow : ∀ (ψ : ℝ → ℝ) (C : ℝ) (a : ℕ), 1 ≤ C →
      (∀ s t : ℕ, a ≤ s → s ≤ t → ψ t ≤ C * ((t : ℝ) / s) ^ (1 : ℝ) * ψ s ∧
        ψ s ≤ C * ((t : ℝ) / s) ^ (1 : ℝ) * ψ t) →
      ∀ t : ℕ, max a 1 ≤ t → ψ (max a 1 : ℕ) * (max a 1 : ℕ) / C / t ≤ ψ t := by
    intro ψ C a hC h t ht
    have h1 := (h (max a 1) t (le_max_left _ _) ht).2
    rw [Real.rpow_one] at h1
    have hm : (0 : ℝ) < (max a 1 : ℕ) := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right a 1))
    have htr : (0 : ℝ) < t := lt_of_lt_of_le hm (by exact_mod_cast ht)
    rw [div_div, div_le_iff₀ (by positivity)]
    calc ψ (max a 1 : ℕ) * (max a 1 : ℕ) ≤ C * ((t : ℝ) / (max a 1 : ℕ)) * ψ t * (max a 1 : ℕ) :=
          mul_le_mul_of_nonneg_right h1 hm.le
      _ = ψ t * (C * t) := by field_simp
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, t₁, max n₁ 1, fun n hn t ht htn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : t₂ ≤ fve_L ξ n := hn₁ n (le_trans (le_max_left _ _) hn)
  set L := fve_L ξ n
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL2 : t₂ ≤ L ^ 2 := le_trans hL (by nlinarith)
  have hLsq : (L : ℝ) ^ 2 ≤ n := by
    have := fve_T_L_sq_le (ξ := ξ) n
    exact this.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hnr hξ1.le)
  have hLn : (L : ℝ) ≤ n := le_trans (by nlinarith) hLsq
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast (le_trans (le_max_right _ _) ht)
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  -- the four factors
  have f1 : c₁ * (n : ℝ) ^ (-1 : ℝ) ≤ ψ₀ t := by
    have := hlow ψ₀ C₁ a₁ hC₁ ha₁ t ht
    refine le_trans ?_ this
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) htn'
  have f2 : c₂ * (n : ℝ) ^ (-1 : ℝ) ≤ psi2 p ((L : ℝ) ^ 2) := by
    have := hlow (psi2 p) C₂ a₂ hC₂ ha₂ (L ^ 2) hL2
    have e2 : ((L ^ 2 : ℕ) : ℝ) = (L : ℝ) ^ 2 := by push_cast; rfl
    rw [e2] at this
    refine le_trans ?_ this
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hc₂.le (by positivity) hLsq
  have f3 : (n : ℝ) ^ (-2 : ℝ) ≤ (t : ℝ) ^ (-1 - μ) := by
    calc (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-1 - μ) :=
          Real.rpow_le_rpow_of_exponent_le hnr (by linarith)
      _ ≤ (t : ℝ) ^ (-1 - μ) := Real.rpow_le_rpow_of_nonpos (by linarith) htn' (by linarith)
  have f4 : (n : ℝ) ^ (-1 : ℝ) ≤ (L : ℝ) ^ (2 * μ - 1) := by
    calc (n : ℝ) ^ (-1 : ℝ) ≤ (L : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hLn (by norm_num)
      _ ≤ (L : ℝ) ^ (2 * μ - 1) := Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
  have e : (n : ℝ) ^ (-5 : ℝ) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-2 : ℝ) *
      (n : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num
  rw [e]
  unfold fve_Lam
  have g1 : 0 ≤ c₁ * (n : ℝ) ^ (-1 : ℝ) := by positivity
  have g2 : 0 ≤ c₂ * (n : ℝ) ^ (-1 : ℝ) := by positivity
  have g3 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := by positivity
  calc c₁ * c₂ * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-1 : ℝ))
      = (c₁ * (n : ℝ) ^ (-1 : ℝ)) * (c₂ * (n : ℝ) ^ (-1 : ℝ)) * (n : ℝ) ^ (-2 : ℝ) *
          (n : ℝ) ^ (-1 : ℝ) := by ring
    _ ≤ ψ₀ t * psi2 p ((L : ℝ) ^ 2) * (t : ℝ) ^ (-1 - μ) * (L : ℝ) ^ (2 * μ - 1) := by
      have k1 := mul_le_mul f1 f2 g2 (hpos _).le
      have k0 : 0 ≤ ψ₀ t * psi2 p ((L : ℝ) ^ 2) := mul_nonneg (hpos _).le (h2pos _).le
      have k2 := mul_le_mul k1 f3 g3 k0
      have k3 : 0 ≤ ψ₀ t * psi2 p ((L : ℝ) ^ 2) * (t : ℝ) ^ (-1 - μ) :=
        mul_nonneg k0 (Real.rpow_nonneg (by linarith) _)
      exact mul_le_mul k2 f4 (Real.rpow_nonneg hn0.le _) k3

end FV
