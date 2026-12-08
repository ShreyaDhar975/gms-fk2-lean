import FV.CompletionBoxSum

/-!
# FV result 34, second assertion: density bounds on the endpoint box

Proposition `lc-endpoint-box` (tex l.3503-3515, proof l.3597-3602). On the box
`B = B_n^δ(C)`, the lower bound `eq:lc-lower` (result 31) and the bulk bound
`eq:lc-bulk-input` (result 30) give `c_C Λ_n(√Δ) ≤ P[E_n^l | x] ≤ C_C Λ_n(√Δ)` for every history
`x` in the box; summing over history words (`fve_B_sum_real`) gives the two-sided density bounds
(`fve_lc_endpoint_box_b`). The comparison `Λ_n(h ∧ c) ≍ Λ_n(√Δ)` uses Potter's bound for `ψ₀`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-! ## Elementary analysis -/

/-- For `a < 1` and `ε > 0`, eventually `n^a ≤ ε n`. -/
lemma fve_B_rpow_le {a : ℝ} (ha : a < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ a ≤ ε * n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).comp tendsto_natCast_atTop_atTop |>.congr
      (fun n => by simp [neg_sub])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := hN n (by omega)
  have : (n : ℝ) ^ a = (n : ℝ) ^ (a - 1) * n := by
    rw [← Real.rpow_add_one hn0.ne']; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right h1.le hn0.le

lemma fve_B_psi2_nonneg (p : unitInterval) (t : ℝ) : 0 ≤ psi2 p t := by
  unfold psi2 sumPsi
  refine mul_nonneg (intervalIntegral.integral_nonneg (by positivity) fun _ _ => ?_) ?_
  · exact ENNReal.toReal_nonneg
  · exact Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _

lemma fve_B_Lam_nonneg {p : unitInterval} {ψ₀ : ℝ → ℝ} (hψ : ∀ t, 0 < ψ₀ t) (ξ : ℝ) (n s : ℕ) :
    0 ≤ fve_Lam p ψ₀ ξ n s := by
  unfold fve_Lam
  have := fve_B_psi2_nonneg p ((fve_L ξ n : ℝ) ^ 2)
  have := (hψ s).le
  positivity

/-- `Λ_n(√s) ≤ C_p D^{2+μ} Λ_n(√t)` for comparable `s, t` beyond the Potter threshold. -/
lemma fve_B_lam_cmp {p : unitInterval} (hp0 : 0 < (p : ℝ)) {ψ₀ : ℝ → ℝ} (hψ : ∀ t, 0 < ψ₀ t) (hpot : fve_Potter ψ₀)
    (ξ : ℝ) : ∃ Cp : ℝ, 1 ≤ Cp ∧ ∃ t₀ : ℕ, ∀ (n s t : ℕ) (D : ℝ), 1 ≤ D → t₀ ≤ s → t₀ ≤ t →
      0 < s → 0 < t → (s : ℝ) ≤ D * t → (t : ℝ) ≤ D * s →
      fve_Lam p ψ₀ ξ n s ≤ Cp * D * D ^ (1 + GMS.coneMu p) * fve_Lam p ψ₀ ξ n t := by
  obtain ⟨Cp, hCp, t₀, hP⟩ := hpot 1 one_pos
  refine ⟨Cp, hCp, t₀, fun n s t D hD hs ht hs0 ht0 hst hts => ?_⟩
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hψ' : ψ₀ s ≤ Cp * D * ψ₀ t := by
    rcases le_total s t with h | h
    · have := (hP s t hs h).2
      rw [Real.rpow_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
        (hψ t).le)
      rw [div_le_iff₀ hs0']; linarith
    · have := (hP t s ht h).1
      rw [Real.rpow_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
        (hψ t).le)
      rw [div_le_iff₀ ht0']; linarith
  have hpow : (s : ℝ) ^ (-1 - GMS.coneMu p) ≤ D ^ (1 + GMS.coneMu p) * (t : ℝ) ^ (-1 - GMS.coneMu p) := by
    have hμ : 0 ≤ GMS.coneMu p := (GMS.coneMu_pos hp0).le
    have hts' : (t : ℝ) / D ≤ s := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : (s : ℝ) ^ (-1 - GMS.coneMu p) ≤ ((t : ℝ) / D) ^ (-1 - GMS.coneMu p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hts' (by linarith)
    rw [Real.div_rpow ht0'.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith),
      show -(-1 - GMS.coneMu p) = 1 + GMS.coneMu p by ring] at h1
    linarith
  unfold fve_Lam
  set P := psi2 p ((fve_L ξ n : ℝ) ^ 2)
  set Q := (fve_L ξ n : ℝ) ^ (2 * GMS.coneMu p - 1)
  have hP0 : 0 ≤ P := fve_B_psi2_nonneg p _
  have hQ0 : 0 ≤ Q := by positivity
  have e1 : ψ₀ s * P * (s : ℝ) ^ (-1 - GMS.coneMu p) * Q =
      (ψ₀ s * (s : ℝ) ^ (-1 - GMS.coneMu p)) * (P * Q) := by ring
  have e2 : Cp * D * D ^ (1 + GMS.coneMu p) * (ψ₀ t * P * (t : ℝ) ^ (-1 - GMS.coneMu p) * Q) =
      ((Cp * D * ψ₀ t) * (D ^ (1 + GMS.coneMu p) * (t : ℝ) ^ (-1 - GMS.coneMu p))) * (P * Q) := by
    ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hP0 hQ0)
  exact mul_le_mul hψ' hpow (by positivity) (by have := hψ t; positivity)

/-! ## Per-history two-sided bound on the box -/

/-- Facts about `m = ⌊(1−δ)n⌋` and `Δ = n − m`. -/
lemma fve_B_m_facts {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    fve_m δ n ≤ n ∧ (fve_m δ n : ℝ) ≤ (1 - δ) * n ∧ (1 - δ) * n - 1 < fve_m δ n ∧
      ((n - fve_m δ n : ℕ) : ℝ) = n - fve_m δ n := by
  have h0 : 0 ≤ (1 - δ) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  have h1 : (fve_m δ n : ℝ) ≤ (1 - δ) * n := Nat.floor_le h0
  have h2 : (1 - δ) * (n : ℝ) - 1 < fve_m δ n := by
    have := Nat.lt_floor_add_one ((1 - δ) * (n : ℝ)); unfold fve_m; linarith
  have h3 : fve_m δ n ≤ n := by
    have : (fve_m δ n : ℝ) ≤ n := by
      have : δ * (n : ℝ) ≥ 0 := mul_nonneg hδ0.le (Nat.cast_nonneg n)
      linarith
    exact_mod_cast this
  exact ⟨h3, h1, h2, Nat.cast_sub h3⟩

lemma fve_B_L_sq_le (ξ : ℝ) (n : ℕ) : ((fve_L ξ n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ξ := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (ξ / 2) := by positivity
  have h1 : (fve_L ξ n : ℝ) ≤ (n : ℝ) ^ (ξ / 2) := Nat.floor_le h0
  calc ((fve_L ξ n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ (ξ / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    _ = (n : ℝ) ^ ξ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

/-- **Two-sided per-history bound** on the box of Proposition `lc-lower`:
`c Λ_n(√Δ) ≤ P[E_n^l | x] ≤ K₁ Λ_n(√Δ)`, with `c, K₁` depending only on `C`
(tex l.3597-3601). -/
theorem fve_B_perword {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (h30 : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁) (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁) (C : ℝ) (hC : 1 < C) :
    ∃ c K₁ : ℝ, 0 < c ∧ 0 ≤ K₁ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) → ∀ x : List Sym, x.length = fve_m δ n →
        fve_histBox ν C δ n x →
        c * fve_Lam p ψ₀ ξ n (n - fve_m δ n) * (mu p (fve_S x)).toReal ≤
            (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ∧
          (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ≤
            K₁ * fve_Lam p ψ₀ ξ n (n - fve_m δ n) * (mu p (fve_S x)).toReal := by
  obtain ⟨hp0, -, -, -, -, hξ1, -, hε₁⟩ := hpar
  obtain ⟨c, hc, h31'⟩ := h31 C hC
  set ξb := (ξ + 1) / 2 with hξb
  obtain ⟨C30, hC30, n30, h30'⟩ := h30 ξb (by linarith) (by linarith) C hC.le
  obtain ⟨Cp, hCp, t₀, hcmp⟩ := fve_B_lam_cmp hp0 hψ.1 hPot0 ξ
  set μ' := GMS.coneMu p
  set D : ℝ := 2 * C ^ 2 with hD
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  refine ⟨c, C30 * (Cp * D * D ^ (1 + μ')), hc, by positivity, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨n31, h31''⟩ := h31' δ hδ0 hδ1
  obtain ⟨N1, hN1⟩ := fve_B_rpow_le hξ1 (ε := ε₁ * δ / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := fve_B_rpow_le (a := ξb) (by linarith) (ε := δ / C ^ 2) (by positivity)
  set N3 := ⌈((t₀ : ℝ) + 1) * C ^ 2 / δ⌉₊ with hN3
  refine ⟨max (max n31 n30) (max (max N1 N2) (N3 + 1)),
    fun n hn l hl hodd x hx hbox => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn31, hn30⟩, ⟨hnN1, hnN2⟩, hn3⟩ := hn
  refine ⟨h31'' n hn31 l hl hodd x hx hbox, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδn : ((t₀ : ℝ) + 1) * C ^ 2 ≤ δ * n := by
    have h1 : ((t₀ : ℝ) + 1) * C ^ 2 / δ ≤ n := by
      have := Nat.le_ceil (((t₀ : ℝ) + 1) * C ^ 2 / δ)
      have h2 : ((N3 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (by omega)
      linarith
    rw [div_le_iff₀ hδ0] at h1; linarith
  have hδn1 : (t₀ : ℝ) + 1 ≤ δ * n := by
    have := mul_le_mul_of_nonneg_left hC2 (by positivity : (0 : ℝ) ≤ (t₀ : ℝ) + 1)
    linarith
  obtain ⟨hmn, hm1, hm2, hΔ⟩ := fve_B_m_facts hδ0 (by linarith) n
  obtain ⟨hb0, hh1, hh2, hc1, hc2, hf⟩ := hbox
  -- the minimum of the typed counts
  set mn := min (fve_h x) (fve_c x) with hmn_def
  have hmn_cast : (mn : ℝ) = min (fve_h x : ℝ) (fve_c x) := Nat.cast_min _ _
  have hmn1 : √(δ * n) / C ≤ mn := by rw [hmn_cast]; exact le_min hh1 hc1
  have hmn2 : (mn : ℝ) ≤ C * √(δ * n) := by rw [hmn_cast]; exact (min_le_left _ _).trans hh2
  have hsq : (√(δ * n) / C) ^ 2 = δ * n / C ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hsq2 : (C * √(δ * n)) ^ 2 = C ^ 2 * (δ * n) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hs1 : δ * n / C ^ 2 ≤ ((mn ^ 2 : ℕ) : ℝ) := by
    push_cast; rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hmn1 2
  have hs2 : ((mn ^ 2 : ℕ) : ℝ) ≤ C ^ 2 * (δ * n) := by
    push_cast; rw [← hsq2]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmn2 2
  have hs3 : (t₀ : ℝ) + 1 ≤ δ * n / C ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  -- bulk bound
  have hlen : (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁ := by
    rw [hx]
    have h1 := (fve_B_L_sq_le ξ n).trans (hN1 n hnN1)
    have h2 : ((fve_L ξ n : ℝ) ^ 2) / ε₁ ≤ δ * n / 2 := by
      rw [div_le_iff₀ hε₁]; linarith
    linarith
  have hmin : (n : ℝ) ^ (ξb / 2) ≤ (mn : ℕ) := by
    refine le_trans ?_ hmn1
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), hsq,
      ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, le_div_iff₀ (by positivity)]
    have := hN2 n hnN2
    rw [show ξb / 2 * ((2 : ℕ) : ℝ) = ξb by push_cast; ring]
    rw [le_div_iff₀ (by positivity)] at *
    calc (n : ℝ) ^ ξb * C ^ 2 ≤ δ / C ^ 2 * n * C ^ 2 := by gcongr
      _ = δ * n := by field_simp
  have hup := h30' n hn30 l hl x hlen hb0 hmin (by simpa using hf)
  -- comparison of `Λ`
  set t := n - fve_m δ n with ht
  have ht1 : δ * n ≤ (t : ℝ) := by rw [hΔ]; linarith
  have ht2 : (t : ℝ) ≤ 2 * (δ * n) := by rw [hΔ]; linarith
  have hcm := hcmp n (mn ^ 2) t D hD1
    (by exact_mod_cast (show (t₀ : ℝ) ≤ ((mn ^ 2 : ℕ) : ℝ) by linarith))
    (by exact_mod_cast (show (t₀ : ℝ) ≤ (t : ℝ) by linarith))
    (by exact_mod_cast (show (0 : ℝ) < ((mn ^ 2 : ℕ) : ℝ) by
      have : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg _; linarith))
    (by exact_mod_cast (show (0 : ℝ) < (t : ℝ) by
      have : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg _; linarith))
    (by
      rw [hD]
      have h1 := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ C ^ 2)
      have h2 : (0 : ℝ) ≤ C ^ 2 * t := by positivity
      linarith)
    (by
      rw [hD]
      have e : 2 * C ^ 2 * (δ * n / C ^ 2) = 2 * (δ * n) := by field_simp
      have h1 := mul_le_mul_of_nonneg_left hs1 (by positivity : (0 : ℝ) ≤ 2 * C ^ 2)
      linarith)
  have hS0 : 0 ≤ (mu p (fve_S x)).toReal := ENNReal.toReal_nonneg
  calc (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal
      ≤ C30 * fve_Lam p ψ₀ ξ n (mn ^ 2) * (mu p (fve_S x)).toReal := hup
    _ ≤ C30 * (Cp * D * D ^ (1 + μ') * fve_Lam p ψ₀ ξ n t) * (mu p (fve_S x)).toReal := by
        gcongr
    _ = C30 * (Cp * D * D ^ (1 + μ')) * fve_Lam p ψ₀ ξ n t * (mu p (fve_S x)).toReal := by ring

/-! ## The density bounds -/

lemma fve_B_depOn_inter {T : Finset ℤ} {A W : Set Seq} (hA : DepOn T A) (hW : DepOn T W) :
    DepOn T (A ∩ W) := fun X X' h => and_congr (hA X X' h) (hW X X' h)

/-- The box set `W` defined by the history alone (no condition on `J`). -/
def fve_B_W (ν C δ : ℝ) (n : ℕ) : Set Seq :=
  {X | fve_histBox ν C δ n (fve_B_seg (fve_m δ n) X)}

lemma fve_B_Box_eq (ν C δ : ℝ) (n : ℕ) :
    fve_Box ν C δ n = fve_B_W ν C δ n ∩ {X | fve_m δ n < Jtime X} := by
  ext X; simp only [fve_Box, fve_B_W, fve_B_seg, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

lemma fve_B_W_noB {ν C δ : ℝ} {n : ℕ} {X : Seq} (h : X ∈ fve_B_W ν C δ n) :
    (window X (-(fve_m δ n : ℤ)) (-1)).burgers = [] := h.1

/-- **Proposition `lc-endpoint-box`, second assertion** (result 34, l.3511-3515 and
l.3597-3602): two-sided density bounds, `K` depending only on `C`. -/
theorem fve_lc_endpoint_box_b {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν)
    (h30 : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁) (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁) :
    fve_Stmt34b p ν ξ ε₀ ε₁ := by
  intro C hC
  obtain ⟨c, K₁, hc, hK₁, hpw⟩ := fve_B_perword hpar hψ hPot0 h30 h31 C hC
  refine ⟨max 1 (K₁ / c), le_max_left _ _, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hpw δ hδ0 hδ1
  refine ⟨max n₀ 1, fun n hn l hl hodd A hA => ?_⟩
  have hn0 : n₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  set m := fve_m δ n with hm
  set E := fve_E ξ ε₁ n l
  set W := fve_B_W ν C δ n
  set Λ := fve_Lam p ψ₀ ξ n (n - m)
  set K := max 1 (K₁ / c) with hK
  have hΛ : 0 ≤ Λ := fve_B_Lam_nonneg hψ.1 ξ n _
  have hmn : m < n := by
    obtain ⟨-, h1, -, -⟩ := fve_B_m_facts hδ0 (by linarith) n
    have : (0 : ℝ) < δ * n := mul_pos hδ0 (by exact_mod_cast hn1)
    have : (m : ℝ) < n := by linarith
    exact_mod_cast this
  -- the sets
  have hWdep : DepOn (Finset.Icc (-(m : ℤ)) (-1)) W :=
    fve_B_depOn_seg m (fun x => fve_histBox ν C δ n x)
  have hAW : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (A ∩ W) := fve_B_depOn_inter hA hWdep
  have hBox : fve_Box ν C δ n = W ∩ {X | m < Jtime X} := fve_B_Box_eq ν C δ n
  have hEJ : E ⊆ {X | m < Jtime X} := fun X hX => by
    have : Jtime X = n := hX.1
    simp only [Set.mem_ofPred_eq, this]; exact hmn
  have e1 : (mu p (fve_Box ν C δ n)).toReal = (mu p W).toReal := by
    rw [hBox, fve_B_ae_eq p (fun X hX => fve_B_W_noB hX)]
  have e2 : (mu p (A ∩ fve_Box ν C δ n)).toReal = (mu p (A ∩ W)).toReal := by
    rw [hBox, ← Set.inter_assoc, fve_B_ae_eq p (W := A ∩ W) (fun X (hX : X ∈ A ∩ W) => fve_B_W_noB hX.2)]
  have e3 : E ∩ fve_Box ν C δ n = E ∩ W := by
    rw [hBox]; ext X
    simp only [Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hEJ h.1⟩⟩
  have e4 : A ∩ fve_Box ν C δ n ∩ E = E ∩ (A ∩ W) := by
    rw [hBox]; ext X
    simp only [Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.2, h.1.1, h.1.2.1⟩, fun h => ⟨⟨h.2.1, h.2.2, hEJ h.1⟩, h.1⟩⟩
  rw [e1, e2, e3, e4]
  have hbd : ∀ V : Set Seq, V ⊆ W → DepOn (Finset.Icc (-(m : ℤ)) (-1)) V →
      c * Λ * (mu p V).toReal ≤ (mu p (E ∩ V)).toReal ∧
        (mu p (E ∩ V)).toReal ≤ K₁ * Λ * (mu p V).toReal := by
    intro V hVW hV
    have := fve_B_sum_real p (E := E) hV (mul_nonneg hc.le hΛ) (mul_nonneg hK₁ hΛ)
      (fun X hX => hn₀ n hn0 l hl hodd _ (fve_B_seg_length m X) (hVW hX))
    simpa only [mul_assoc] using this
  obtain ⟨hWl, hWu⟩ := hbd W le_rfl hWdep
  obtain ⟨hAl, hAu⟩ := hbd (A ∩ W) Set.inter_subset_right hAW
  have hK1 : K₁ ≤ K * c := by
    have : K₁ / c ≤ K := le_max_right _ _
    rwa [div_le_iff₀ hc] at this
  have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  have hW0 : 0 ≤ (mu p W).toReal := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ (mu p (A ∩ W)).toReal := ENNReal.toReal_nonneg
  have hP0 : 0 ≤ Λ * (mu p (A ∩ W)).toReal * (mu p W).toReal := by positivity
  constructor
  · calc (mu p (E ∩ (A ∩ W))).toReal * (mu p W).toReal
        ≤ (K₁ * Λ * (mu p (A ∩ W)).toReal) * (mu p W).toReal :=
          mul_le_mul_of_nonneg_right hAu hW0
      _ = K₁ * (Λ * (mu p (A ∩ W)).toReal * (mu p W).toReal) := by ring
      _ ≤ (K * c) * (Λ * (mu p (A ∩ W)).toReal * (mu p W).toReal) :=
          mul_le_mul_of_nonneg_right hK1 hP0
      _ = K * (mu p (A ∩ W)).toReal * (c * Λ * (mu p W).toReal) := by ring
      _ ≤ K * (mu p (A ∩ W)).toReal * (mu p (E ∩ W)).toReal :=
          mul_le_mul_of_nonneg_left hWl (mul_nonneg hK0 hA0)
  · calc (mu p (A ∩ W)).toReal * (mu p (E ∩ W)).toReal
        ≤ (mu p (A ∩ W)).toReal * (K₁ * Λ * (mu p W).toReal) :=
          mul_le_mul_of_nonneg_left hWu hA0
      _ = K₁ * (Λ * (mu p (A ∩ W)).toReal * (mu p W).toReal) := by ring
      _ ≤ (K * c) * (Λ * (mu p (A ∩ W)).toReal * (mu p W).toReal) :=
          mul_le_mul_of_nonneg_right hK1 hP0
      _ = K * (c * Λ * (mu p (A ∩ W)).toReal) * (mu p W).toReal := by ring
      _ ≤ K * (mu p (E ∩ (A ∩ W))).toReal * (mu p W).toReal :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAl hK0) hW0

end FV
