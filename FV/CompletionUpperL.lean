import FV.CompletionDefs

/-!
# FV results 30 / 35: scale lemmas

* `fve_U_Lam_lower`: `Λ_n(√s) ≥ c₀ n^{-7}` for `t₀ ≤ s ≤ n²` (the claimed bound "is bounded below
  by some negative power of `n`", l.3133-3137).
* `fve_U_L_large`, `fve_U_L_le`: elementary asymptotics of `L = ⌊n^{ξ/2}⌋`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_U_psi2_pos (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) : 0 < psi2 p k := by
  rw [cl_psi2_eq p hk]
  exact mul_pos (clW_pos p k) (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)

/-- Potter lower bound `ψ(s) ≥ a/s` for `s ≥ t₀`. -/
lemma fve_U_potter_lower {ψ : ℝ → ℝ} (hP : fve_Potter ψ) (hpos : ∀ k : ℕ, 1 ≤ k → 0 < ψ k) :
    ∃ a : ℝ, 0 < a ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ s : ℕ, t₀ ≤ s → a / s ≤ ψ s := by
  obtain ⟨C, hC, t₁, h⟩ := hP 1 one_pos
  set t₀ := max t₁ 1
  have ht1 : 1 ≤ t₀ := le_max_right _ _
  have hψt := hpos t₀ ht1
  have ht0 : (0 : ℝ) < t₀ := by exact_mod_cast ht1
  refine ⟨ψ t₀ * t₀ / C, by positivity, t₀, ht1, fun s hs => ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (le_trans ht1 hs)
  have h' := (h t₀ s (le_max_left _ _) hs).2
  rw [Real.rpow_one] at h'
  have e : C * ((s : ℝ) / t₀) * ψ s * t₀ = C * s * ψ s := by field_simp
  have h2 : ψ t₀ * t₀ ≤ C * s * ψ s := by
    rw [← e]; exact mul_le_mul_of_nonneg_right h' ht0.le
  rw [div_le_iff₀ hs0, div_le_iff₀ (by linarith)]
  linarith

/-- **Polynomial lower bound for `Λ_n`**: `Λ_n(√s) ≥ c₀ n^{-7}` for `t₀ ≤ s ≤ n²`. -/
lemma fve_U_Lam_lower {p : unitInterval} {ψ₀ : ℝ → ℝ} (ξ : ℝ) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hp0 : 0 < (p : ℝ))
    (hμ : 1 / 2 < GMS.coneMu p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ n s : ℕ, t₀ ≤ s → s ≤ n ^ 2 →
      t₀ ≤ fve_L ξ n ^ 2 → fve_L ξ n ^ 2 ≤ n → c₀ / (n : ℝ) ^ 7 ≤ fve_Lam p ψ₀ ξ n s := by
  obtain ⟨a₀, ha₀, t₁, ht₁, h₀⟩ := fve_U_potter_lower hPot0 (fun k _ => hψ.1 k)
  obtain ⟨a₂, ha₂, t₂, ht₂, h₂⟩ := fve_U_potter_lower hPot2 (fun k hk => fve_U_psi2_pos p hk)
  have hμ1 := GMS.coneMu_lt_one hp0
  refine ⟨a₀ * a₂, by positivity, max t₁ t₂, le_trans ht₁ (le_max_left _ _),
    fun n s hs hsn hL hLn => ?_⟩
  set L := fve_L ξ n
  set μ := GMS.coneMu p
  have hs1 : 1 ≤ s := le_trans ht₁ (le_trans (le_max_left _ _) hs)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hn1' : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hsn; omega
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have hsn' : (s : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hsn
  have hL1 : 1 ≤ L ^ 2 := le_trans ht₁ (le_trans (le_max_left _ _) hL)
  have hL1' : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hL1; simp at hL1
    · exact h
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hL2n : ((L ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hLn
  have hL2pos : (0 : ℝ) < ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hL1
  have f1 : a₀ / (n : ℝ) ^ 2 ≤ ψ₀ s :=
    le_trans (div_le_div_of_nonneg_left ha₀.le hsR hsn') (h₀ s (le_trans (le_max_left _ _) hs))
  have f2 : a₂ / n ≤ psi2 p ((L : ℝ) ^ 2) := by
    have := h₂ (L ^ 2) (le_trans (le_max_right _ _) hL)
    push_cast at this hL2n hL2pos
    exact le_trans (div_le_div_of_nonneg_left ha₂.le hL2pos hL2n) this
  have f3 : ((n : ℝ) ^ 4)⁻¹ ≤ (s : ℝ) ^ (-1 - μ) := by
    have e : ((n : ℝ) ^ 4)⁻¹ = ((n : ℝ) ^ 2) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]; ring
    rw [e]
    calc ((n : ℝ) ^ 2) ^ (-2 : ℝ) ≤ ((n : ℝ) ^ 2) ^ (-1 - μ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
      _ ≤ (s : ℝ) ^ (-1 - μ) := Real.rpow_le_rpow_of_nonpos hsR hsn' (by linarith)
  have f4 : (1 : ℝ) ≤ (L : ℝ) ^ (2 * μ - 1) := Real.one_le_rpow hLR (by linarith)
  have hψs := hψ.1 s
  have hp2 : 0 < psi2 p ((L : ℝ) ^ 2) := by
    have := fve_U_psi2_pos p hL1; push_cast at this; exact this
  unfold fve_Lam
  calc a₀ * a₂ / (n : ℝ) ^ 7 = a₀ / (n : ℝ) ^ 2 * (a₂ / n) * ((n : ℝ) ^ 4)⁻¹ * 1 := by
        field_simp
    _ ≤ ψ₀ s * psi2 p ((L : ℝ) ^ 2) * (s : ℝ) ^ (-1 - μ) * (L : ℝ) ^ (2 * μ - 1) := by
        apply mul_le_mul _ f4 zero_le_one (by positivity)
        apply mul_le_mul _ f3 (by positivity) (by positivity)
        exact mul_le_mul f1 f2 (by positivity) hψs.le

/-! ## Asymptotics of `L` -/

lemma fve_U_L_le (ξ : ℝ) (n : ℕ) : (fve_L ξ n : ℝ) ≤ (n : ℝ) ^ (ξ / 2) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma fve_U_L_ge (ξ : ℝ) (n : ℕ) : (n : ℝ) ^ (ξ / 2) - 1 ≤ (fve_L ξ n : ℝ) := by
  have := Nat.lt_floor_add_one ((n : ℝ) ^ (ξ / 2)); unfold fve_L; linarith

/-- `A n^ν + B ≤ L` for all large `n` (as `ν < ξ/2`). -/
lemma fve_U_L_large {ν ξ : ℝ} (hν : 0 ≤ ν) (hνξ : ν < ξ / 2) (A B : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ ν + B ≤ fve_L ξ n := by
  -- `n^{ξ/2} / n^ν → ∞`
  have hlim : Tendsto (fun x : ℝ => x ^ (ξ / 2 - ν)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 hlim) (|A| + |B| + 2) |>.exists_forall_of_atTop
  refine ⟨⌈max M 1⌉₊, fun n hn => ?_⟩
  have hn1 : (max M 1 : ℝ) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn0 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hn1
  have hb := hM n (le_trans (le_max_left _ _) hn1)
  have hnu : 1 ≤ (n : ℝ) ^ ν := Real.one_le_rpow hn0 hν
  have hsplit : (n : ℝ) ^ (ξ / 2) = (n : ℝ) ^ (ξ / 2 - ν) * (n : ℝ) ^ ν := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hL := fve_U_L_ge ξ n
  have hA : A * (n : ℝ) ^ ν ≤ |A| * (n : ℝ) ^ ν :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hB : B ≤ |B| * (n : ℝ) ^ ν := by nlinarith [le_abs_self B, abs_nonneg B]
  have : (|A| + |B| + 2) * (n : ℝ) ^ ν ≤ (n : ℝ) ^ (ξ / 2) := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hb (by linarith)
  nlinarith

/-- `L → ∞`. -/
lemma fve_U_L_ge_of {ξ : ℝ} (hξ : 0 < ξ) (K : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → K ≤ fve_L ξ n := by
  obtain ⟨n₀, h⟩ := fve_U_L_large le_rfl (by linarith : (0 : ℝ) < ξ / 2) 0 K
  exact ⟨n₀, fun n hn => by have := h n hn; simp at this; exact_mod_cast this⟩

lemma fve_U_L_sq_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ : ξ ≤ 1) (n : ℕ) : fve_L ξ n ^ 2 ≤ n := by
  have h1 := fve_U_L_le ξ n
  have h0 : (0 : ℝ) ≤ fve_L ξ n := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h2 : (fve_L ξ 0 : ℝ) ≤ 0 := by
      have := h1; rw [Nat.cast_zero, Real.zero_rpow (by linarith)] at this; exact this
    have : fve_L ξ 0 = 0 := by exact_mod_cast le_antisymm h2 h0
    simp [this]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
    have : ((fve_L ξ n : ℝ)) ^ 2 ≤ n :=
      calc ((fve_L ξ n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ (ξ / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = (n : ℝ) ^ ξ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn hξ
        _ = n := Real.rpow_one _
    exact_mod_cast this

end FV
