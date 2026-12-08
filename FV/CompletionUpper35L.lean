import FV.CompletionUpper

/-!
# FV result 35: scale lemmas

`fve_U5_L_small`: `A n^{ξ/2} ≤ √(δn)` for large `n` (`ξ < 1`).
`fve_U5_lam_cmp`: `Λ_n(√s) ≤ C_P R³ Λ_n(√s')` for comparable `s, s'` (Potter, `κ = 1`).
-/

open Sheffield MeasureTheory Filter Topology Set Real
open GMS.PS GMS.XA GMS.FK2

noncomputable section

namespace FV

lemma fve_U5_L_small {ξ δ : ℝ} (hξ1 : ξ < 1) (hδ : 0 < δ) (A : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ (ξ / 2) ≤ √(δ * n) := by
  have hlim : Tendsto (fun x : ℝ => x ^ ((1 - ξ) / 2)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 hlim) (|A| / √δ) |>.exists_forall_of_atTop
  refine ⟨⌈max M 1⌉₊, fun n hn => ?_⟩
  have hn1 : (max M 1 : ℝ) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hb := hM n (le_trans (le_max_left _ _) hn1)
  have hsd : 0 < √δ := Real.sqrt_pos.2 hδ
  have e : √(δ * n) = √δ * ((n : ℝ) ^ ((1 - ξ) / 2) * (n : ℝ) ^ (ξ / 2)) := by
    rw [Real.sqrt_mul hδ.le, Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_add' hn0 (by ring_nf; norm_num)]
    ring_nf
  rw [e]
  have hp : 0 ≤ (n : ℝ) ^ (ξ / 2) := Real.rpow_nonneg hn0 _
  have h1 : |A| ≤ √δ * (n : ℝ) ^ ((1 - ξ) / 2) := by
    rw [div_le_iff₀ hsd] at hb; linarith
  calc A * (n : ℝ) ^ (ξ / 2) ≤ |A| * (n : ℝ) ^ (ξ / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self A) hp
    _ ≤ √δ * (n : ℝ) ^ ((1 - ξ) / 2) * (n : ℝ) ^ (ξ / 2) := mul_le_mul_of_nonneg_right h1 hp
    _ = _ := by ring

lemma fve_U5_lam_cmp {p : unitInterval} {ψ₀ : ℝ → ℝ} {ξ : ℝ} (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hp0 : 0 < (p : ℝ)) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∃ t₀ : ℕ, ∀ (n s s' : ℕ) (R : ℝ), 1 ≤ R → 1 ≤ fve_L ξ n →
      t₀ ≤ s → t₀ ≤ s' → 1 ≤ s → (s : ℝ) ≤ R * s' → (s' : ℝ) ≤ R * s →
      fve_Lam p ψ₀ ξ n s ≤ Cp * R ^ 3 * fve_Lam p ψ₀ ξ n s' := by
  obtain ⟨Cp, hCp1, t₀, hP⟩ := hPot0 1 one_pos
  refine ⟨Cp, by linarith, t₀, fun n s s' R hR hL hs hs' hs1 hss hs's => ?_⟩
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs'0 : (0 : ℝ) < s' := by
    by_contra h; push Not at h
    have : R * (s' : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hψs : ψ₀ s ≤ Cp * R * ψ₀ s' := by
    rcases le_total s s' with h | h
    · have := (hP s s' hs h).2
      rw [Real.rpow_one] at this
      have hr : (s' : ℝ) / s ≤ R := by rw [div_le_iff₀ hs0]; linarith
      have := hψ.1 (s' : ℝ)
      calc ψ₀ s ≤ Cp * ((s' : ℝ) / s) * ψ₀ s' := by assumption
        _ ≤ Cp * R * ψ₀ s' := by gcongr
    · have := (hP s' s hs' h).1
      rw [Real.rpow_one] at this
      have hr : (s : ℝ) / s' ≤ R := by rw [div_le_iff₀ hs'0]; linarith
      have := hψ.1 (s' : ℝ)
      calc ψ₀ s ≤ Cp * ((s : ℝ) / s') * ψ₀ s' := by assumption
        _ ≤ Cp * R * ψ₀ s' := by gcongr
  have hμ0 := (GMS.coneMu_pos hp0).le
  have hμ1 := GMS.coneMu_lt_one hp0
  have hpow : (s : ℝ) ^ (-1 - GMS.coneMu p) ≤ R ^ 2 * (s' : ℝ) ^ (-1 - GMS.coneMu p) := by
    have h1 : (s' : ℝ) / R ≤ s := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -1 - GMS.coneMu p ≤ 0)
    have e : ((s' : ℝ) / R) ^ (-1 - GMS.coneMu p) = R ^ (1 + GMS.coneMu p) * (s' : ℝ) ^ (-1 - GMS.coneMu p) := by
      rw [Real.div_rpow hs'0.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith)]
      ring_nf
    have h3 : R ^ (1 + GMS.coneMu p) ≤ R ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR (by push_cast; linarith)
    rw [e] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hW : 0 ≤ psi2 p ((fve_L ξ n : ℝ) ^ 2) * (fve_L ξ n : ℝ) ^ (2 * GMS.coneMu p - 1) := by
    have := fve_U_psi2_pos p (k := fve_L ξ n ^ 2) (Nat.one_le_pow _ _ (by omega))
    push_cast at this
    positivity
  have hψ0 := hψ.1 (s : ℝ)
  have hψ0' := hψ.1 (s' : ℝ)
  unfold fve_Lam
  calc ψ₀ s * psi2 p ((fve_L ξ n : ℝ) ^ 2) * (s : ℝ) ^ (-1 - GMS.coneMu p) *
        (fve_L ξ n : ℝ) ^ (2 * GMS.coneMu p - 1)
      = ψ₀ s * (s : ℝ) ^ (-1 - GMS.coneMu p) *
        (psi2 p ((fve_L ξ n : ℝ) ^ 2) * (fve_L ξ n : ℝ) ^ (2 * GMS.coneMu p - 1)) := by ring
    _ ≤ (Cp * R * ψ₀ s') * (R ^ 2 * (s' : ℝ) ^ (-1 - GMS.coneMu p)) *
        (psi2 p ((fve_L ξ n : ℝ) ^ 2) * (fve_L ξ n : ℝ) ^ (2 * GMS.coneMu p - 1)) := by
        gcongr
    _ = _ := by ring

end FV
