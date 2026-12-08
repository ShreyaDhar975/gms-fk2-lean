import FV.CompletionDiamLam

/-!
# FV result 36, asymptotic parameter facts

Elementary "for all sufficiently large `n`" facts about `L = ⌊n^{ξ/2}⌋`, `Δ = n − ⌊(1−δ)n⌋` and
the strip error used in Proposition `lc-final-diameter` (tex l.3702-3756) and in the
approximate-window paragraph (tex l.3689-3700).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_D_ev_rpow_ge {β : ℝ} (hβ : 0 < β) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ β :=
  ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M

lemma fve_D_L_le (ξ : ℝ) (n : ℕ) : (fve_L ξ n : ℝ) ≤ (n : ℝ) ^ (ξ / 2) :=
  Nat.floor_le (by positivity)

lemma fve_D_L_ge (ξ : ℝ) (n : ℕ) : (n : ℝ) ^ (ξ / 2) - 1 ≤ fve_L ξ n := by
  have := Nat.lt_floor_add_one ((n : ℝ) ^ (ξ / 2)); unfold fve_L; linarith

lemma fve_D_ev_L_ge {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ) : ∀ᶠ n : ℕ in atTop, T ≤ fve_L ξ n := by
  filter_upwards [fve_D_ev_rpow_ge (by linarith : 0 < ξ / 2) (T + 1)] with n hn
  have := fve_D_L_ge ξ n; linarith

/-- `C' n^ν + 1 ≤ L` eventually, for `0 ≤ ν < ξ/2`. -/
lemma fve_D_ev_nu {ν ξ : ℝ} (hν : 0 ≤ ν) (hνξ : ν < ξ / 2) {C' : ℝ} (_hC' : 0 ≤ C') :
    ∀ᶠ n : ℕ in atTop, C' * (n : ℝ) ^ ν + 1 ≤ fve_L ξ n := by
  filter_upwards [fve_D_ev_rpow_ge (by linarith : 0 < ξ / 2 - ν) (C' + 2),
    eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1 : 1 ≤ (n : ℝ) ^ ν := Real.one_le_rpow hn1' hν
  have e : (n : ℝ) ^ (ξ / 2) = (n : ℝ) ^ ν * (n : ℝ) ^ (ξ / 2 - ν) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have := fve_D_L_ge ξ n
  nlinarith

/-- `K' L ≤ √(δ n)` eventually, for `ξ < 1`. -/
lemma fve_D_ev_sqrt {ξ : ℝ} (hξ1 : ξ < 1) {δ : ℝ} (hδ : 0 < δ) (K' : ℝ) :
    ∀ᶠ n : ℕ in atTop, K' * fve_L ξ n ≤ √(δ * n) := by
  filter_upwards [fve_D_ev_rpow_ge (by linarith : 0 < (1 - ξ) / 2) (|K'| / √δ)] with n hn
  have hsδ : 0 < √δ := Real.sqrt_pos.2 hδ
  have hL := fve_D_L_le ξ n
  have hL0 : (0 : ℝ) ≤ fve_L ξ n := Nat.cast_nonneg _
  have e : √(δ * n) = √δ * ((n : ℝ) ^ (ξ / 2) * (n : ℝ) ^ ((1 - ξ) / 2)) := by
    rw [Real.sqrt_mul hδ.le, Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_add' (Nat.cast_nonneg _)
      (by ring_nf; norm_num)]
    ring_nf
  rw [e]
  have h1 : |K'| ≤ √δ * (n : ℝ) ^ ((1 - ξ) / 2) := by
    rw [div_le_iff₀ hsδ] at hn; linarith
  have h2 : 0 ≤ (n : ℝ) ^ (ξ / 2) := by positivity
  calc K' * fve_L ξ n ≤ |K'| * fve_L ξ n := mul_le_mul_of_nonneg_right (le_abs_self _) hL0
    _ ≤ (√δ * (n : ℝ) ^ ((1 - ξ) / 2)) * (n : ℝ) ^ (ξ / 2) := mul_le_mul h1 hL hL0 (by positivity)
    _ = _ := by ring

/-- `L² ≤ n^ξ`. -/
lemma fve_D_L_sq_le (ξ : ℝ) (n : ℕ) : (fve_L ξ n : ℝ) ^ 2 ≤ (n : ℝ) ^ ξ := by
  have h := fve_D_L_le ξ n
  have e : (n : ℝ) ^ ξ = ((n : ℝ) ^ (ξ / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  rw [e]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2

/-- `L²/ε₁ + 2 ≤ δ n` eventually, for `0 ≤ ξ < 1`. -/
lemma fve_D_ev_time {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {δ ε₁ : ℝ} (hδ : 0 < δ) (hε : 0 < ε₁) :
    ∀ᶠ n : ℕ in atTop, (fve_L ξ n : ℝ) ^ 2 / ε₁ + 2 ≤ δ * n := by
  filter_upwards [fve_D_ev_rpow_ge (by linarith : 0 < 1 - ξ) ((1 / ε₁ + 2) / δ),
    eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1 : 1 ≤ (n : ℝ) ^ ξ := Real.one_le_rpow hn1' hξ0
  have hL := fve_D_L_sq_le ξ n
  have e : (n : ℝ) = (n : ℝ) ^ ξ * (n : ℝ) ^ (1 - ξ) := by
    rw [← Real.rpow_add (by linarith)]; simp
  rw [div_le_iff₀ hδ] at hn
  have h2 : (fve_L ξ n : ℝ) ^ 2 / ε₁ ≤ (n : ℝ) ^ ξ / ε₁ := div_le_div_of_nonneg_right hL hε.le
  have h3 : (n : ℝ) ^ ξ / ε₁ = 1 / ε₁ * (n : ℝ) ^ ξ := by ring
  have h4 : 0 ≤ 1 / ε₁ := by positivity
  calc (fve_L ξ n : ℝ) ^ 2 / ε₁ + 2 ≤ (1 / ε₁ + 2) * (n : ℝ) ^ ξ := by nlinarith
    _ ≤ δ * (n : ℝ) ^ (1 - ξ) * (n : ℝ) ^ ξ := by nlinarith
    _ = δ * n := by
        conv_rhs => rw [e]
        ring

/-- Bounds on `Δ = n − ⌊(1−δ)n⌋`. -/
lemma fve_D_Delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    fve_m δ n ≤ n ∧ δ * n ≤ ((n - fve_m δ n : ℕ) : ℝ) ∧ ((n - fve_m δ n : ℕ) : ℝ) ≤ δ * n + 1 := by
  have h0 : 0 ≤ (1 - δ) * n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; nlinarith
  have h1 : (fve_m δ n : ℝ) ≤ (1 - δ) * n := Nat.floor_le h0
  have h2 : (1 - δ) * n < fve_m δ n + 1 := Nat.lt_floor_add_one _
  have h3 : fve_m δ n ≤ n := by
    have : (fve_m δ n : ℝ) ≤ n := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; nlinarith
    exact_mod_cast this
  refine ⟨h3, ?_, ?_⟩ <;> rw [Nat.cast_sub h3] <;> nlinarith

/-- `K = ⌈L²/ε₁⌉` satisfies `K + 1 ≤ (1/ε₁ + 2) n^ξ` for `n ≥ 1`. -/
lemma fve_D_K_le {ξ ε₁ : ℝ} (hξ0 : 0 ≤ ξ) (hε : 0 < ε₁) {n : ℕ} (hn1 : 1 ≤ n) :
    ((⌈(fve_L ξ n : ℝ) ^ 2 / ε₁⌉₊ : ℕ) : ℝ) + 1 ≤ (1 / ε₁ + 2) * (n : ℝ) ^ ξ := by
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hξn : 1 ≤ (n : ℝ) ^ ξ := Real.one_le_rpow hn1' hξ0
  have hK : ((⌈(fve_L ξ n : ℝ) ^ 2 / ε₁⌉₊ : ℕ) : ℝ) ≤ (fve_L ξ n : ℝ) ^ 2 / ε₁ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hL2 := fve_D_L_sq_le ξ n
  have : (fve_L ξ n : ℝ) ^ 2 / ε₁ ≤ (n : ℝ) ^ ξ / ε₁ := div_le_div_of_nonneg_right hL2 hε.le
  have e : (n : ℝ) ^ ξ / ε₁ = 1 / ε₁ * (n : ℝ) ^ ξ := by ring
  have h4 : 0 ≤ 1 / ε₁ := by positivity
  nlinarith

/-- **The strip error is superpolynomially small**: for every `η > 0`, eventually, for every
`K ≥ 1` with `K + 1 ≤ A n^ξ`: `(K+1)² C₁ exp(−C₂ √(δn)/(2√K)) ≤ η n^{−4}`. -/
lemma fve_D_ev_strip {ξ : ℝ} (_hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) {δ A : ℝ} (hδ : 0 < δ) (hA0 : 0 < A)
    {C₁ C₂ η : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, 1 ≤ K → (K : ℝ) + 1 ≤ A * (n : ℝ) ^ ξ →
      ((K + 1 : ℕ) : ℝ) ^ 2 * (C₁ * Real.exp (-(C₂ * (√(δ * n) / (2 * √(K : ℝ)))))) ≤
        η / (n : ℝ) ^ 4 := by
  set c : ℝ := C₂ * (√δ / (2 * √A)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨M, hM, hexp⟩ := fve_D_exp_poly (by linarith : 0 < (1 - ξ) / 2) hc0 7
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop ⌈(A ^ 2 * C₁ * M) / η⌉₊] with n hn1 hnbig K hK1 hKA
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hξn' : (n : ℝ) ^ ξ ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1' hξ1.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hK0
  have hsA : 0 < √A := Real.sqrt_pos.2 hA0
  -- the exponent
  have hsqK : √(K : ℝ) ≤ √A * (n : ℝ) ^ (ξ / 2) := by
    rw [show (n : ℝ) ^ (ξ / 2) = √((n : ℝ) ^ ξ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf, ← Real.sqrt_mul hA0.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqn : √(δ * n) = √δ * ((n : ℝ) ^ (ξ / 2) * (n : ℝ) ^ ((1 - ξ) / 2)) := by
    rw [Real.sqrt_mul hδ.le, Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_add' (Nat.cast_nonneg _)
      (by ring_nf; norm_num)]
    ring_nf
  have hnξ : 0 < (n : ℝ) ^ (ξ / 2) := by positivity
  have hexpo : c * (n : ℝ) ^ ((1 - ξ) / 2) ≤ C₂ * (√(δ * n) / (2 * √(K : ℝ))) := by
    rw [hc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC₂.le
    rw [hsqn, le_div_iff₀ (by positivity)]
    calc √δ / (2 * √A) * (n : ℝ) ^ ((1 - ξ) / 2) * (2 * √(K : ℝ))
        ≤ √δ / (2 * √A) * (n : ℝ) ^ ((1 - ξ) / 2) * (2 * (√A * (n : ℝ) ^ (ξ / 2))) := by
          gcongr
      _ = √δ * ((n : ℝ) ^ (ξ / 2) * (n : ℝ) ^ ((1 - ξ) / 2)) := by field_simp
  have hE : Real.exp (-(C₂ * (√(δ * n) / (2 * √(K : ℝ))))) ≤ M * (n : ℝ) ^ (-(7 : ℝ)) :=
    le_trans (Real.exp_le_exp.2 (by linarith)) (hexp n hn1')
  have e7 : (n : ℝ) ^ (-(7 : ℝ)) = ((n : ℝ) ^ 7)⁻¹ := by
    rw [Real.rpow_neg hn0.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e7] at hE
  have hK2 : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ A ^ 2 * (n : ℝ) ^ 2 := by
    push_cast
    have : (K : ℝ) + 1 ≤ A * n := hKA.trans (mul_le_mul_of_nonneg_left hξn' hA0.le)
    calc ((K : ℝ) + 1) ^ 2 ≤ (A * n) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have hbig : A ^ 2 * C₁ * M / η ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hnbig)
  rw [div_le_iff₀ hη] at hbig
  calc ((K + 1 : ℕ) : ℝ) ^ 2 * (C₁ * Real.exp (-(C₂ * (√(δ * n) / (2 * √(K : ℝ))))))
      ≤ (A ^ 2 * (n : ℝ) ^ 2) * (C₁ * (M * ((n : ℝ) ^ 7)⁻¹)) := by
        gcongr
    _ = A ^ 2 * C₁ * M / (n : ℝ) / (n : ℝ) ^ 4 := by field_simp
    _ ≤ η / (n : ℝ) ^ 4 := by
        gcongr
        rw [div_le_iff₀ hn0]; linarith

end FV
