import FV.CompletionBoxA1

/-!
# FV result 34, first assertion: the strip and shell bounds

* `fve_B_strip`: thin strip `M < R√Δ`, `h ∧ c ≤ ζ√Δ` (Proposition `lc-time-max`, result 32,
  and the meander thin-set bound);
* `fve_B_shells`: large endpoint `M ≥ R√Δ` (Lemma `lc-fast`, result 33, summed over dyadic
  shells `2^k R√Δ ≤ M < 2^{k+1} R√Δ`, and the meander small-ball bound), tex l.3543-3580.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-! ## Real estimates for the shell weights -/

lemma fve_B_ak1 {c R Cd θ₁ a : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (hCd : 0 ≤ Cd) (hθ0 : 0 ≤ θ₁)
    (hθ : θ₁ ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ 4) (k : ℕ) :
    Real.exp (-(c * (4 ^ k * R ^ 2))) * (Cd * (2 ^ (k + 3) * R) ^ a + θ₁) ≤
      24 * (4096 * Cd + 1) / (c ^ 4 * R ^ 4) * (1 / 16) ^ k := by
  set y : ℝ := 4 ^ k * R ^ 2 with hy
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hy0 : 0 < y := by linarith
  have hexp := fve_B_exp_le hc hy0
  have hb1 : (1 : ℝ) ≤ 2 ^ (k + 3) * R := by
    have : (1 : ℝ) ≤ 2 ^ (k + 3) := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow : (2 ^ (k + 3) * R) ^ a ≤ 4096 * y ^ 2 := by
    calc (2 ^ (k + 3) * R) ^ a ≤ (2 ^ (k + 3) * R) ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 ha
      _ = 4096 * y ^ 2 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hy]
          rw [pow_succ, pow_succ, pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring
  have hsum : Cd * (2 ^ (k + 3) * R) ^ a + θ₁ ≤ (4096 * Cd + 1) * y ^ 2 := by
    have : 1 ≤ y ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hpow hCd]
  have hy2 : y ^ 2 = 16 ^ k * R ^ 4 := by
    rw [hy, mul_pow, ← pow_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm k 2]
    norm_num
    left; rw [pow_mul]; norm_num
  have hE0 : 0 ≤ Real.exp (-(c * y)) := (Real.exp_pos _).le
  calc Real.exp (-(c * y)) * (Cd * (2 ^ (k + 3) * R) ^ a + θ₁)
      ≤ (24 / (c * y) ^ 4) * ((4096 * Cd + 1) * y ^ 2) :=
        mul_le_mul hexp hsum (by positivity) (by positivity)
    _ = 24 * (4096 * Cd + 1) / (c ^ 4 * y ^ 2) := by field_simp
    _ = 24 * (4096 * Cd + 1) / (c ^ 4 * R ^ 4) * (1 / 16) ^ k := by
        rw [hy2, one_div_pow]; field_simp

lemma fve_B_ak2 {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) (k : ℕ) :
    Real.exp (-(c * (4 ^ k * R ^ 2))) ≤ 24 / c ^ 4 * ((1 / 16) ^ k * (1 / 16) ^ k) := by
  set y : ℝ := 4 ^ k * R ^ 2 with hy
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy4 : (4 : ℝ) ^ k * 4 ^ k * (4 ^ k * 4 ^ k) ≤ y ^ 4 := by
    rw [hy]
    have : (1 : ℝ) ≤ (R ^ 2) ^ 4 := one_le_pow₀ hR2
    have h0 : (0 : ℝ) ≤ 4 ^ k * 4 ^ k * (4 ^ k * 4 ^ k) := by positivity
    nlinarith
  refine (fve_B_exp_le hc hy0).trans ?_
  rw [mul_pow, div_le_iff₀ (by positivity)]
  have e : 24 / c ^ 4 * ((1 / 16) ^ k * (1 / 16) ^ k) * (c ^ 4 * y ^ 4) =
      24 * (y ^ 4 / (4 ^ k * 4 ^ k * (4 ^ k * 4 ^ k))) := by
    have : (16 : ℝ) ^ k = 4 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
    rw [one_div_pow, this]; field_simp
  rw [e]
  have : 1 ≤ y ^ 4 / (4 ^ k * 4 ^ k * (4 ^ k * 4 ^ k)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-! ## The thin strip -/

lemma fve_B_depOn_Jn (m : ℕ) : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (fve_B_Jn m) :=
  GMS.depOn_window (a := -(m : ℤ)) (b := -1) (fun r => r.burgers = [])

lemma fve_B_depOn_U (ν δ a b : ℝ) (n : ℕ) :
    DepOn (Finset.Icc (-(fve_m δ n : ℤ)) (-1)) (fve_B_U ν δ a b n) :=
  fve_B_depOn_seg (fve_m δ n) (fun x => (fve_h x : ℝ) ≤ a ∧ (fve_c x : ℝ) ≤ a ∧
    min (fve_h x : ℝ) (fve_c x) ≤ b ∧ (fve_f x : ℝ) ≤ (n : ℝ) ^ ν)

/-- `n^ρ ≤ Δ` for large `n` (`ρ < 1`). -/
lemma fve_B_rho_le {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hρ : ρ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ ρ ≤ ((n - fve_m δ n : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := fve_B_rpow_le hρ hδ0
  refine ⟨N, fun n hn => (hN n hn).trans ?_⟩
  obtain ⟨-, h1, -, h3⟩ := fve_B_m_facts hδ0 (by linarith) n
  rw [h3]; linarith

theorem fve_B_strip {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (h32 : fve_Stmt32 p ψ₀ ν ξ ε₀ ε₁)
    {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat) {Cd : ℝ}
    (hCd : ∀ r ζ : ℝ, 0 < r → 0 ≤ ζ → ζ ≤ 1 →
      (Mhat {γ : PathT | |(γ fve_B_e).1| ≤ r ∧ |(γ fve_B_e).2| ≤ r ∧
          min (γ fve_B_e).1 (γ fve_B_e).2 ≤ ζ * r}).toReal ≤
        Cd * ζ * r ^ (2 + 2 * GMS.coneMu p)) :
    ∃ C32 : ℝ, 0 < C32 ∧ ∀ R ζ θ₁ : ℝ, 1 ≤ R → 0 < ζ → ζ ≤ 1 → 0 < θ₁ →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, fve_lOK ξ ε₀ n l →
        (mu p (fve_E ξ ε₁ n l ∩ (fve_B_Jn (fve_m δ n) ∩
            fve_B_U ν δ (R * √((n - fve_m δ n : ℕ) : ℝ)) (ζ * √((n - fve_m δ n : ℕ) : ℝ)) n))).toReal ≤
          C32 * fve_Lam p ψ₀ ξ n (n - fve_m δ n) *
            ((Cd * (ζ / R) * (4 * R) ^ (2 + 2 * GMS.coneMu p) + θ₁) *
              fve_B_sig δ ^ (2 + 2 * GMS.coneMu p) * (mu p (fve_B_Jn (fve_m δ n))).toReal) := by
  obtain ⟨-, -, -, hν2, -, hξ1, -, -⟩ := hpar
  obtain ⟨C32, hC32, n32, h32'⟩ := h32 ((ξ + 1) / 2) (by linarith) (by linarith) 1 le_rfl
  refine ⟨C32, hC32, fun R ζ θ₁ hR hζ0 hζ1 hθ₁ δ hδ0 hδ1 => ?_⟩
  set σ := fve_B_sig δ with hσdef
  have hσ : 0 < σ := fve_B_sig_pos hδ0 hδ1
  set a := 2 + 2 * GMS.coneMu p
  obtain ⟨Ns, hNs⟩ := fve_B_scale hδ0 hδ1 hν2 (θ := ζ / 10) (by positivity)
  have hab : ∀ᶠ n in atTop, 1 ≤ fve_m δ n ∧
      R * √((n - fve_m δ n : ℕ) : ℝ) + (n : ℝ) ^ ν ≤ (4 * R * σ - ζ * σ) * √(fve_m δ n : ℝ) ∧
      ζ * √((n - fve_m δ n : ℕ) : ℝ) + (n : ℝ) ^ ν ≤ (4 * ζ * σ - ζ * σ) * √(fve_m δ n : ℝ) := by
    filter_upwards [eventually_ge_atTop Ns] with n hn
    obtain ⟨hm1, -, -, -, hD, hE⟩ := hNs n hn
    set t := √(fve_m δ n : ℝ) * σ
    have e1 : (4 * R * σ - ζ * σ) * √(fve_m δ n : ℝ) = (4 * R - ζ) * t := by ring
    have e2 : (4 * ζ * σ - ζ * σ) * √(fve_m δ n : ℝ) = 3 * ζ * t := by ring
    have ht : 0 ≤ t := by positivity
    have k1 := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ R)
    have k2 := mul_le_mul_of_nonneg_left hD hζ0.le
    have k3 : ζ * t ≤ R * t := mul_le_mul_of_nonneg_right (by linarith) ht
    refine ⟨hm1, ?_, ?_⟩
    · rw [e1]; nlinarith
    · rw [e2]; nlinarith
  have hup := fve_B_meander_up hM hCd (ρ := 4 * R * σ) (κ := 4 * ζ * σ) (w := ζ * σ)
    (by positivity) (by positivity) (by positivity) (by nlinarith) (fun n => fve_m δ n)
    (fve_B_m_tendsto hδ0 hδ1) _ _ hab (fun _ => rfl) (θ₁ * σ ^ a) (by positivity)
  obtain ⟨Nu, hNu⟩ := eventually_atTop.1 hup
  obtain ⟨Nr, hNr⟩ := fve_B_rho_le hδ0 hδ1 (ρ := (ξ + 1) / 2) (by linarith)
  refine ⟨max (max Nu Nr) n32, fun n hn l hl => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnu, hnr⟩, hn32⟩ := hn
  set m := fve_m δ n
  set Δ := ((n - m : ℕ) : ℝ)
  set Λ := fve_Lam p ψ₀ ξ n (n - m)
  have hΛ : 0 ≤ Λ := fve_B_Lam_nonneg hψ.1 ξ n _
  have hdep := fve_B_depOn_inter (fve_B_depOn_Jn m) (fve_B_depOn_U ν δ (R * √Δ) (ζ * √Δ) n)
  have hsum := (fve_B_sum_real p (E := fve_E ξ ε₁ n l) hdep le_rfl (by positivity : 0 ≤ C32 * Λ)
    (fun X hX => ⟨by simp, by
      have hx := fve_B_seg_length m X
      have := h32' n hn32 l hl (fve_B_seg m X) (by rw [hx]; exact (fve_B_m_facts hδ0
        (by linarith) n).1) (by rw [hx]; exact hNr n hnr) hX.1 (by
          have := hX.2.2.2.2; simpa using this)
      rw [hx] at this
      simpa only [mul_assoc] using this⟩)).2
  have hU := hNu n hnu
  have e : Cd * (4 * ζ * σ / (4 * R * σ)) * (4 * R * σ) ^ a + θ₁ * σ ^ a =
      (Cd * (ζ / R) * (4 * R) ^ a + θ₁) * σ ^ a := by
    rw [Real.mul_rpow (by positivity) hσ.le]
    have : 4 * ζ * σ / (4 * R * σ) = ζ / R := by field_simp
    rw [this]; ring
  rw [e] at hU
  calc _ ≤ C32 * Λ * (mu p (fve_B_Jn m ∩ fve_B_U ν δ (R * √Δ) (ζ * √Δ) n)).toReal := hsum
    _ ≤ C32 * Λ * ((Cd * (ζ / R) * (4 * R) ^ a + θ₁) * σ ^ a * (mu p (fve_B_Jn m)).toReal) :=
        mul_le_mul_of_nonneg_left hU (by positivity)

end FV
