import FV.CompletionUpper35K
import FV.CompletionUpper35L

/-!
# FV result 35: Lemma `lc-compact-buffer` (l.3605-3700)

`fve_compact_buffer : fve_Stmt35 p ν ξ ε₀ ε₁`.

(a) `E_n^l ∩ S_x \ H_n(B)` splits into the shells `E ∩ (T_k \ H_n(B))` (bounded by
`fve_U5_shell_kernel` and `fve_U_shell`) and the flexible-order exception (`fve_FewF`, `A = 8`).
The shell sum is `≤ K (e^{-c(B-1/ε₀)} + 4/B) Λ_n(m)`, `m = h(x) ∧ c(x) ≍ √(δn)`, and
`Λ_n(m) ≤ C_P (2C²)³ Λ_n(√Δ)` (Potter); `B` is chosen (independently of `δ`) so that this is
`≤ (q c/2) Λ_n(√Δ)`, and the exception is `≤ (q c/2) Λ_n(√Δ)` for large `n` since
`Λ_n ≥ c₀ n^{-7}`. Result 31 (`h31`) gives `P[E | x] ≥ c Λ_n(√Δ)`.
(b) is `fve_compact_buffer_b` for the same `B`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

set_option maxHeartbeats 3200000 in
/-- **Lemma `lc-compact-buffer`** (result 35). -/
theorem fve_compact_buffer {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₀ ε₁ : ℝ} (hP : fve_Prem)
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν) (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁) :
    fve_Stmt35 p ν ξ ε₀ ε₁ := by
  intro ε₂ hε₂ hε₂₁ Creg C hC q hq
  have hpar' := hpar
  obtain ⟨hp0, hp1, hν1, hν2, hξν, hξ1, hε₀, hε₁⟩ := hpar'
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  have hμh : 1 / 2 < GMS.coneMu p := by linarith
  have hν0 : 0 ≤ ν := by linarith
  have hξ0 : 0 < ξ := by linarith
  have he : 0 < ε₁ - ε₂ := by linarith
  obtain ⟨c31, hc31, h31C⟩ := h31 C hC
  obtain ⟨K5, c5, hK5, hc5, hker⟩ := fve_U5_shell_kernel (ν := ν) hP hpar hε₂ hε₂₁
  obtain ⟨KS, hKS, t₀, hshell⟩ := fve_U_shell hP hpar hψ hPot0 hPot2 (by linarith : (0 : ℝ) ≤ C)
  obtain ⟨c₀, hc₀, tΛ, htΛ, hΛ⟩ := fve_U_Lam_lower ξ hψ hPot0 hPot2 hp0 hμh
  obtain ⟨Cp, hCp, tP, hcmp⟩ := fve_U5_lam_cmp (ξ := ξ) hψ hPot0 hp0
  obtain ⟨C8, hC8⟩ := hF 8
  have hC80 : 0 ≤ C8 := by
    have h := hC8 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact le_trans ENNReal.toReal_nonneg h
  set Ssum := ∑' k : ℕ, ((k : ℝ) + 1) ^ 6 * exp (-c5 * k)
  have hS0 : 0 ≤ Ssum := tsum_nonneg fun k => by positivity
  set Cs := 1 + 8 * max Creg 1
  have hmx : 0 ≤ max Creg 1 := le_trans zero_le_one (le_max_right _ _)
  have hCs : 0 < Cs := by positivity
  set R := 2 * C ^ 2
  have hR1 : 1 ≤ R := by nlinarith
  set M0 := K5 * Cs * KS * Ssum * Cp * R ^ 3 + 1
  have hM0 : 0 < M0 := by positivity
  set εs := q * c31 / (2 * M0)
  have hεs : 0 < εs := by positivity
  have hεsM : εs * M0 = q * c31 / 2 := by
    simp only [εs]; rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  set B := 2 + 1 / (ε₁ - ε₂) + 8 / εs + 1 / ε₀ + 2 / (c5 * εs)
  have hp1' : 0 ≤ 1 / (ε₁ - ε₂) := by positivity
  have hp2' : 0 ≤ 8 / εs := by positivity
  have hp3' : 0 ≤ 1 / ε₀ := by positivity
  have hp4' : 0 ≤ 2 / (c5 * εs) := by positivity
  have hB2 : 2 ≤ B := by linarith
  have hB1 : 1 < B := by linarith
  have hBe : 1 / (ε₁ - ε₂) ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hηB : exp (-c5 * (B - 1 / ε₀)) + 4 / B ≤ εs := by
    have ht : 2 / εs ≤ c5 * (B - 1 / ε₀) := by
      have : 2 / (c5 * εs) ≤ B - 1 / ε₀ := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      rw [div_le_iff₀ hεs]; nlinarith
    have htpos : 0 < c5 * (B - 1 / ε₀) := lt_of_lt_of_le (by positivity) ht
    have h1 : exp (-c5 * (B - 1 / ε₀)) ≤ εs / 2 := by
      have hx := add_one_le_exp (c5 * (B - 1 / ε₀))
      have e : exp (-c5 * (B - 1 / ε₀)) = 1 / exp (c5 * (B - 1 / ε₀)) := by
        rw [eq_div_iff (exp_pos _).ne', ← Real.exp_add]; simp [neg_mul]
      rw [e, div_le_iff₀ (exp_pos _)]
      rw [div_le_iff₀ hεs] at ht
      nlinarith
    have h2 : 4 / B ≤ εs / 2 := by
      have : 8 / εs ≤ B := by linarith
      rw [div_le_iff₀ hεs] at this
      rw [div_le_iff₀ hB0]; nlinarith
    linarith
  obtain ⟨CB, hCB, nb, hb⟩ := fve_compact_buffer_b (ν := ν) hP hpar ε₂ Creg C hC B hB1
  refine ⟨B, hB1, CB, hCB, fun δ hδ hδ2 => ?_⟩
  obtain ⟨n31, hn31⟩ := h31C δ hδ hδ2
  obtain ⟨n₁, hn₁⟩ := fve_U_L_ge_of hξ0 (max ⌈B⌉₊ (max 1 (max t₀ (max tΛ tP))))
  obtain ⟨n₂, hn₂⟩ := fve_U_L_large hν0 (by linarith : ν < ξ / 2) (2 * C + 1) 1
  obtain ⟨n₃, hn₃⟩ := fve_U5_L_small hξ1 hδ (C + 2 / ε₁)
  set n₄ := ⌈2 * C8 / (q * c31 * c₀)⌉₊
  refine ⟨max (max (max n31 nb) (max n₁ n₂)) (max n₃ (max n₄ 1)),
    fun n hn πt hπt l hl hodd => ⟨?_, hb n (by omega) πt hπt l⟩⟩
  intro x hxl hbox
  have hn31' : n31 ≤ n := by omega
  have hn1 : n₁ ≤ n := by omega
  have hn2 : n₂ ≤ n := by omega
  have hn3 : n₃ ≤ n := by omega
  have hn4 : n₄ ≤ n := by omega
  have hn0 : 1 ≤ n := by omega
  have h31x := hn31 n hn31' l hl hodd x hxl hbox
  obtain ⟨hxb, hh1, hh2, hc1, hc2, hfx⟩ := hbox
  set L := fve_L ξ n with hLdef
  have hLK := hn₁ n hn1
  have hLB : ⌈B⌉₊ ≤ L := le_trans (le_max_left _ _) hLK
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLK
  have hLt₀ : t₀ ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hLK
  have hLtΛ : tΛ ≤ L := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hLK
  have hLtP : tP ≤ L := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hLK
  have hLsq : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hBL : B ≤ (L : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast hLB)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnpos : (0 : ℝ) < n := by linarith
  have hnu0 : 0 ≤ (n : ℝ) ^ ν := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLν : (C + 1) * (n : ℝ) ^ ν + fve_U_F C ν n ≤ L := by
    have h := hn₂ n hn2
    have : (fve_U_F C ν n : ℝ) < C * (n : ℝ) ^ ν + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) hnu0)
    have : C * (n : ℝ) ^ ν ≤ 2 * C * (n : ℝ) ^ ν := by nlinarith
    linarith
  -- the scales
  set A := C + 2 / ε₁
  have hA1 : C ≤ A := by have : 0 ≤ 2 / ε₁ := by positivity
                         linarith
  have hA0 : 0 < A := by linarith
  have hAε : 2 ≤ A ^ 2 * ε₁ := by
    have h1 : 2 / ε₁ ≤ A := by linarith
    have h2 : 1 ≤ A := by linarith
    rw [div_le_iff₀ hε₁] at h1
    calc (2 : ℝ) ≤ A * ε₁ := h1
      _ ≤ A * (A * ε₁) := le_mul_of_one_le_left (by positivity) h2
      _ = A ^ 2 * ε₁ := by ring
  have hδn0 : 0 ≤ δ * n := by positivity
  have hsq := hn₃ n hn3
  have hLA : (L : ℝ) * A ≤ √(δ * n) := by
    have := fve_U_L_le ξ n
    calc (L : ℝ) * A ≤ (n : ℝ) ^ (ξ / 2) * A := mul_le_mul_of_nonneg_right this hA0.le
      _ = A * (n : ℝ) ^ (ξ / 2) := mul_comm _ _
      _ ≤ _ := hsq
  have hLA2 : (L : ℝ) ^ 2 * A ^ 2 ≤ δ * n := by
    have := pow_le_pow_left₀ (by positivity) hLA 2
    rw [Real.sq_sqrt hδn0, mul_pow] at this; exact this
  have hL2δ : (L : ℝ) ^ 2 / ε₁ ≤ δ * n / 2 := by
    rw [div_le_iff₀ hε₁]
    have h1 := mul_le_mul_of_nonneg_left hAε (sq_nonneg (L : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hLA2 hε₁.le
    linarith
  have hL2δ' : (L : ℝ) ^ 2 ≤ δ * n := by
    have : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * A ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))
    linarith
  have hδn1 : 1 ≤ δ * n := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hLR
    linarith
  set m := min (fve_h x) (fve_c x) with hmdef
  have hmR : (m : ℝ) = min (fve_h x : ℝ) (fve_c x : ℝ) := by rw [hmdef, Nat.cast_min]
  have hmlow : √(δ * n) / C ≤ m := by rw [hmR]; exact le_min hh1 hc1
  have hmup : (m : ℝ) ≤ C * √(δ * n) := by rw [hmR]; exact le_trans (min_le_left _ _) hh2
  have hC0 : 0 < C := by linarith
  have hLm : L ≤ m := by
    have h1 : (L : ℝ) ≤ √(δ * n) / A := by rw [le_div_iff₀ hA0]; exact hLA
    have h2 : √(δ * n) / A ≤ √(δ * n) / C :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hC0 hA1
    have : (L : ℝ) ≤ m := le_trans (le_trans h1 h2) hmlow
    exact_mod_cast this
  have hlL : (l : ℝ) ≤ L / ε₀ := hl.2
  -- the history length
  have hmδ : (fve_m δ n : ℝ) ≤ (1 - δ) * n :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have e1δ : (1 - δ) * (n : ℝ) = n - δ * n := by ring
  have hmδ' : (1 - δ) * n < (fve_m δ n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hx : (x.length : ℝ) < n - ((L : ℝ) ^ 2) / ε₁ := by
    rw [hxl]; linarith
  have hmδn : fve_m δ n ≤ n := by
    have : (fve_m δ n : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set Δ := n - fve_m δ n with hΔdef
  have hΔR : (Δ : ℝ) = n - fve_m δ n := by rw [hΔdef, Nat.cast_sub hmδn]
  have hΔlo : δ * n ≤ Δ := by rw [hΔR]; linarith
  have hΔhi : (Δ : ℝ) ≤ 2 * (δ * n) := by rw [hΔR]; linarith
  -- comparison of the scales
  have hm2R : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
  have hsqδ : √(δ * n) ^ 2 = δ * n := Real.sq_sqrt hδn0
  have hm2lo : δ * n ≤ C ^ 2 * (m : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hmlow hC0.le
    rw [mul_div_cancel₀ _ hC0.ne'] at h
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [hsqδ, mul_pow] at this; exact this
  have hm2hi : (m : ℝ) ^ 2 ≤ C ^ 2 * (δ * n) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hmup 2
    rw [mul_pow, hsqδ] at this; exact this
  have hLΔ : L ^ 2 ≤ Δ := by
    have : ((L ^ 2 : ℕ) : ℝ) ≤ Δ := by push_cast; linarith
    exact_mod_cast this
  have hLm2 : L ≤ m ^ 2 := le_trans hLm (Nat.le_self_pow two_ne_zero m)
  have hRΔ : (m : ℝ) ^ 2 ≤ R * Δ := by
    have := mul_nonneg (sq_nonneg C) (Nat.cast_nonneg (α := ℝ) Δ)
    have h2 := mul_le_mul_of_nonneg_left hΔlo (sq_nonneg C)
    simp only [R]; linarith
  have hRm : (Δ : ℝ) ≤ R * (m : ℝ) ^ 2 := by simp only [R]; linarith
  have hcmpΛ := hcmp n (m ^ 2) Δ R hR1 hL1 (le_trans hLtP hLm2) (le_trans hLtP (le_trans hLsq hLΔ))
    (le_trans hL1 hLm2) (by rw [hm2R]; exact hRΔ) (by rw [hm2R]; exact hRm)
  have hΔn2 : Δ ≤ n ^ 2 := le_trans (Nat.sub_le _ _) (Nat.le_self_pow two_ne_zero n)
  have hΛlow := hΛ n Δ (le_trans hLtΛ (le_trans hLsq hLΔ)) hΔn2 (le_trans hLtΛ hLsq)
    (fve_U_L_sq_le hξ0 hξ1.le n)
  -- the decomposition
  set N := x.length
  set HB := fve_HB ν ξ ε₁ C B n πt
  have hcover : (fve_E ξ ε₁ n l ∩ fve_S x) \ HB ⊆
      (⋃ k, fve_E ξ ε₁ n l ∩ (fve_U_T ν ξ ε₁ C n l x k \ HB)) ∪
      (fve_S x ∩ shiftBy (-(N : ℤ)) ⁻¹' fve_U_bad ν n) := by
    rintro X ⟨⟨hE, hSx⟩, hXH⟩
    obtain ⟨hJn, -, hπJ⟩ := id hE
    have hπn : fve_U_pi ξ ε₁ n X < n := hJn ▸ hπJ
    by_cases hfp : (fve_U_fp ξ ε₁ n X : ℝ) ≤ (C + 1) * (n : ℝ) ^ ν
    · left
      exact mem_iUnion.2 ⟨_, hE, ⟨⟨hπJ, hπn, hSx, hfp⟩, rfl⟩, hXH⟩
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
      have : C * (n : ℝ) ^ ν + (n : ℝ) ^ ν = (C + 1) * (n : ℝ) ^ ν := by ring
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
  set η4 := exp (-c5 * (B - 1 / ε₀)) + 4 / B
  have hη40 : 0 ≤ η4 := by positivity
  set K' := K5 * Cs * η4
  set b : ℕ → ℝ := fun k => K' / (L : ℝ) ^ 3 * KS * Q * Sx * (((k : ℝ) + 1) ^ 6 * exp (-c5 * k))
  have hb0 : ∀ k, 0 ≤ b k := fun k => by positivity
  have hbk : ∀ k, mu p (fve_E ξ ε₁ n l ∩ (fve_U_T ν ξ ε₁ C n l x k \ HB)) ≤ ENNReal.ofReal (b k) := by
    intro k
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hker C B n l k x πt Creg hπt hB2 hBe hBL hL1 hx hlL
    have h2 := hshell n l k x (le_trans hLt₀ hLsq) hL1 hLν hLm hlL hx hxb hfx
    have hexp : 0 ≤ K' / (L : ℝ) ^ 3 * exp (-c5 * k) := by positivity
    calc _ ≤ K' / (L : ℝ) ^ 3 * exp (-c5 * k) * (mu p (fve_U_T ν ξ ε₁ C n l x k)).toReal := by
          refine le_trans h1 (le_of_eq ?_); simp only [K', Cs, η4]; ring
      _ ≤ K' / (L : ℝ) ^ 3 * exp (-c5 * k) * (KS * ((k : ℝ) + 1) ^ 6 * Q * Sx) :=
          mul_le_mul_of_nonneg_left h2 hexp
      _ = b k := by simp only [b]; ring
  have hsum : Summable b := (fve_U_summable hc5).mul_left (K' / (L : ℝ) ^ 3 * KS * Q * Sx)
  have htsum : ∑' k, b k = K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum := tsum_mul_left
  have hbad : mu p (fve_S x ∩ shiftBy (-(N : ℤ)) ⁻¹' fve_U_bad ν n) ≤
      ENNReal.ofReal (Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ)))) := by
    rw [fvd_R_indep p N (A := fve_S x) (fvd_R_segDep x) (fve_U_bad_meas ν n) (fve_U_bad_negDep ν n),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fve_S x)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fve_U_bad ν n)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (hC8 n hn0) hSx0
  have htot : mu p ((fve_E ξ ε₁ n l ∩ fve_S x) \ HB) ≤
      ENNReal.ofReal (K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum + Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ)))) := by
    calc mu p ((fve_E ξ ε₁ n l ∩ fve_S x) \ HB)
        ≤ mu p (⋃ k, fve_E ξ ε₁ n l ∩ (fve_U_T ν ξ ε₁ C n l x k \ HB)) +
          mu p (fve_S x ∩ shiftBy (-(N : ℤ)) ⁻¹' fve_U_bad ν n) :=
          le_trans (measure_mono hcover) (measure_union_le _ _)
      _ ≤ ∑' k, ENNReal.ofReal (b k) + ENNReal.ofReal (Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ)))) :=
          add_le_add (le_trans (measure_iUnion_le _) (ENNReal.tsum_le_tsum hbk)) hbad
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hsum, htsum,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) htot
  -- comparison with `Λ_n(√Δ)`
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
  set ΛΔ := fve_Lam p ψ₀ ξ n Δ
  have hΛΔ0 : 0 ≤ ΛΔ := le_trans (by positivity) hΛlow
  have hshells : K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum ≤ q * c31 / 2 * ΛΔ * Sx := by
    have e : K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum =
        η4 * (K5 * Cs * KS * Ssum) * fve_Lam p ψ₀ ξ n (m ^ 2) * Sx := by
      rw [hLam]; simp only [K']; ring
    rw [e]
    have hK : 0 ≤ K5 * Cs * KS * Ssum := by positivity
    calc η4 * (K5 * Cs * KS * Ssum) * fve_Lam p ψ₀ ξ n (m ^ 2) * Sx
        ≤ η4 * (K5 * Cs * KS * Ssum) * (Cp * R ^ 3 * ΛΔ) * Sx := by gcongr
      _ = η4 * (K5 * Cs * KS * Ssum * Cp * R ^ 3) * ΛΔ * Sx := by ring
      _ ≤ εs * M0 * ΛΔ * Sx := by
          gcongr
          · linarith
      _ = _ := by rw [hεsM]
  have hn8 : C8 * (n : ℝ) ^ (-(8 : ℝ)) ≤ q * c31 / 2 * ΛΔ := by
    have e : (n : ℝ) ^ (-(8 : ℝ)) = 1 / (n : ℝ) ^ 8 := by
      rw [Real.rpow_neg hnpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [e]
    have hn4R : 2 * C8 / (q * c31 * c₀) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn4)
    rw [div_le_iff₀ (by positivity)] at hn4R
    have h7 : c₀ / (n : ℝ) ^ 7 ≤ ΛΔ := hΛlow
    have hn7 : 0 < (n : ℝ) ^ 7 := by positivity
    rw [div_le_iff₀ hn7] at h7
    have e8 : (n : ℝ) ^ 8 = (n : ℝ) * (n : ℝ) ^ 7 := by ring
    rw [mul_one_div, div_le_iff₀ (by positivity), e8]
    have hq0 : 0 ≤ q * c31 / 2 := by positivity
    calc C8 ≤ q * c31 * c₀ * n / 2 := by linarith
      _ ≤ q * c31 / 2 * (ΛΔ * (n : ℝ) ^ 7) * n := by nlinarith
      _ = _ := by ring
  have hbadE : (mu p ((fve_E ξ ε₁ n l ∩ fve_S x) \ HB)).toReal ≤
      q * (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal := by
    have := mul_le_mul_of_nonneg_left hn8 hSx0
    calc _ ≤ K' / (L : ℝ) ^ 3 * KS * Q * Sx * Ssum + Sx * (C8 * (n : ℝ) ^ (-(8 : ℝ))) := hreal
      _ ≤ q * c31 / 2 * ΛΔ * Sx + Sx * (q * c31 / 2 * ΛΔ) := add_le_add hshells this
      _ = q * (c31 * ΛΔ * Sx) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h31x hq.le
  have hsplit : (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ≤
      (mu p (fve_E ξ ε₁ n l ∩ fve_S x ∩ HB)).toReal + (mu p ((fve_E ξ ε₁ n l ∩ fve_S x) \ HB)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_le_inter_add_diff _ _ _)
  linarith

end FV
