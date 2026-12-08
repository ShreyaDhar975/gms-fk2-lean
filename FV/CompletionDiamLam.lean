import FV.CompletionDiamProb

/-!
# FV result 36, scale comparisons

* `fve_D_Lam_lower`: the scale `Λ_n(√s)` is polynomially bounded below (`≥ c₀ n^{−4}`); this is
  the "polynomial lower bound" by which superpolynomially small errors are divided
  (tex l.3742-3756);
* `fve_D_corner_cmp`: the GSII corner-window bound with parameters `h', c' ≍ √Δ`, `r = R₀L`,
  `k' ≤ D L²` is `≤ K₂ Λ_n(√Δ) L³` (tex l.3695-3700; Potter's bound absorbs the slowly varying
  factors).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_D_psi2_pos (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) : 0 < psi2 p k := by
  rw [cl_psi2_eq p hk]
  exact mul_pos (clW_pos p k) (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)

/-- Potter lower bound `ψ(s) ≥ a/s` for `s ≥ t₀`. -/
lemma fve_D_potter_lower {ψ : ℝ → ℝ} (hP : fve_Potter ψ) (hpos : ∀ k : ℕ, 1 ≤ k → 0 < ψ k) :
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

lemma fve_D_rpow_neg_two {n : ℝ} (hn : 0 < n) : n ^ (-2 : ℝ) = (n ^ 2)⁻¹ := by
  rw [Real.rpow_neg hn.le, Real.rpow_two]

/-- **Polynomial lower bound for `Λ_n`.** -/
lemma fve_D_Lam_lower {p : unitInterval} {ψ₀ : ℝ → ℝ} (ξ : ℝ) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hp0 : 0 < (p : ℝ))
    (hμ : 1 / 2 < GMS.coneMu p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ n s : ℕ, t₀ ≤ s → s ≤ n → t₀ ≤ fve_L ξ n ^ 2 →
      fve_L ξ n ^ 2 ≤ n → c₀ / (n : ℝ) ^ 4 ≤ fve_Lam p ψ₀ ξ n s := by
  obtain ⟨a₀, ha₀, t₁, ht₁, h₀⟩ := fve_D_potter_lower hPot0 (fun k _ => hψ.1 k)
  obtain ⟨a₂, ha₂, t₂, ht₂, h₂⟩ := fve_D_potter_lower hPot2 (fun k hk => fve_D_psi2_pos p hk)
  have hμ1 := GMS.coneMu_lt_one hp0
  refine ⟨a₀ * a₂, by positivity, max t₁ t₂, le_trans ht₁ (le_max_left _ _),
    fun n s hs hsn hL hLn => ?_⟩
  set L := fve_L ξ n
  set μ := GMS.coneMu p
  have hs1 : 1 ≤ s := le_trans ht₁ (le_trans (le_max_left _ _) hs)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (le_trans hs1 hsn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans hs1 hsn)
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have hL1 : 1 ≤ L ^ 2 := le_trans ht₁ (le_trans (le_max_left _ _) hL)
  have hL1' : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h] at hL1; simp at hL1
    · exact h
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1'
  have hL2n : ((L ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hLn
  have hL2pos : (0 : ℝ) < ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hL1
  -- the four factors
  have f1 : a₀ / n ≤ ψ₀ s :=
    le_trans (div_le_div_of_nonneg_left ha₀.le hsR hsn') (h₀ s (le_trans (le_max_left _ _) hs))
  have f2 : a₂ / n ≤ psi2 p ((L : ℝ) ^ 2) := by
    have := h₂ (L ^ 2) (le_trans (le_max_right _ _) hL)
    push_cast at this hL2n hL2pos
    exact le_trans (div_le_div_of_nonneg_left ha₂.le hL2pos hL2n) this
  have f3 : ((n : ℝ) ^ 2)⁻¹ ≤ (s : ℝ) ^ (-1 - μ) := by
    rw [← fve_D_rpow_neg_two hnR]
    calc (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-1 - μ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ ≤ (s : ℝ) ^ (-1 - μ) := Real.rpow_le_rpow_of_nonpos hsR hsn' (by linarith)
  have f4 : (1 : ℝ) ≤ (L : ℝ) ^ (2 * μ - 1) := Real.one_le_rpow hLR (by linarith)
  have hψs := hψ.1 s
  have hp2 : 0 < psi2 p ((L : ℝ) ^ 2) := by
    have := fve_D_psi2_pos p hL1; push_cast at this; exact this
  unfold fve_Lam
  calc a₀ * a₂ / (n : ℝ) ^ 4 = a₀ / n * (a₂ / n) * ((n : ℝ) ^ 2)⁻¹ * 1 := by
        field_simp
    _ ≤ ψ₀ s * psi2 p ((L : ℝ) ^ 2) * (s : ℝ) ^ (-1 - μ) * (L : ℝ) ^ (2 * μ - 1) := by
        apply mul_le_mul _ f4 zero_le_one (by positivity)
        apply mul_le_mul _ f3 (by positivity) (by positivity)
        exact mul_le_mul f1 f2 (by positivity) hψs.le

/-- Two-sided Potter comparison of `ψ(u)` and `ψ(v)` for comparable arguments. -/
lemma fve_D_potter_cmp {ψ : ℝ → ℝ} (hP : fve_Potter ψ) (hpos : ∀ t, 0 < ψ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ t₀ : ℕ, ∀ u v : ℕ, t₀ ≤ u → t₀ ≤ v → ∀ K : ℝ, 1 ≤ K →
      (u : ℝ) ≤ K * v → (v : ℝ) ≤ K * u → ψ u ≤ C * K * ψ v := by
  obtain ⟨C, hC, t₀, h⟩ := hP 1 one_pos
  refine ⟨C, hC, max t₀ 1, fun u v hu hv K hK huv hvu => ?_⟩
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (le_trans (le_max_right _ _) hu)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (le_trans (le_max_right _ _) hv)
  have hψv := hpos v
  rcases le_total u v with h1 | h1
  · have := (h u v (le_trans (le_max_left _ _) hu) h1).2
    rw [Real.rpow_one] at this
    have hr : (v : ℝ) / u ≤ K := by rw [div_le_iff₀ hu0]; exact hvu
    calc ψ u ≤ C * ((v : ℝ) / u) * ψ v := this
      _ ≤ C * K * ψ v := by gcongr
  · have := (h v u (le_trans (le_max_left _ _) hv) h1).1
    rw [Real.rpow_one] at this
    have hr : (u : ℝ) / v ≤ K := by rw [div_le_iff₀ hv0]; exact huv
    calc ψ u ≤ C * ((u : ℝ) / v) * ψ v := this
      _ ≤ C * K * ψ v := by gcongr

/-- **Comparison of the corner-window bound with `Λ_n(√Δ) L³`** (tex l.3695-3700). -/
lemma fve_D_corner_cmp {p : unitInterval} {ψ₀ : ℝ → ℝ} (ξ : ℝ) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hp0 : 0 < (p : ℝ))
    {Cu : ℝ} (hCu : 1 ≤ Cu) (R₀ : ℕ) (hR₀ : 1 ≤ R₀) {D : ℝ} (hD : 1 ≤ D) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∃ t₀ : ℕ, ∀ n Δ u k : ℕ, t₀ ≤ Δ → t₀ ≤ u ^ 2 →
      t₀ ≤ fve_L ξ n ^ 2 → 1 ≤ fve_L ξ n →
      (Δ : ℝ) ≤ Cu ^ 2 * (u : ℝ) ^ 2 → (u : ℝ) ^ 2 ≤ Cu ^ 2 * Δ →
      (k : ℝ) ≤ D * (fve_L ξ n : ℝ) ^ 2 →
      ψ₀ ((u : ℝ) ^ 2) * psi2 p (((R₀ * fve_L ξ n : ℕ) : ℝ) ^ 2) *
          (u : ℝ) ^ (-2 - 2 * GMS.coneMu p) * (k : ℝ) ^ (1 + GMS.coneMu p) ≤
        K₂ * (fve_Lam p ψ₀ ξ n Δ * (fve_L ξ n : ℝ) ^ 3) := by
  obtain ⟨C₀, hC₀, t₀, h₀⟩ := fve_D_potter_cmp hPot0 hψ.1
  obtain ⟨C₂, hC₂, t₂, h₂⟩ := hPot2 1 one_pos
  set μ := GMS.coneMu p
  have hμ0 := GMS.coneMu_pos hp0
  have hC₀0 : (0 : ℝ) < C₀ := by linarith
  have hC₂0 : (0 : ℝ) < C₂ := by linarith
  have hCu0 : (0 : ℝ) < Cu := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  refine ⟨C₀ * Cu ^ 2 * (C₂ * (R₀ : ℝ) ^ 2) * (Cu ^ 2) ^ (1 + μ) * D ^ (1 + μ), by positivity,
    max (max t₀ t₂) 1, fun n Δ u k hΔ hu hL hL1 hΔu huΔ hk => ?_⟩
  set L := fve_L ξ n
  have hΔ1 : 1 ≤ Δ := le_trans (le_max_right _ _) hΔ
  have hu1 : 1 ≤ u ^ 2 := le_trans (le_max_right _ _) hu
  have hΔR : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  have hu1' : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu1; simp at hu1
    · exact h
  have huR : (0 : ℝ) < u := by exact_mod_cast hu1'
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  have hR0 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  -- (a) the slowly varying factor `ψ₀`
  have fa : ψ₀ ((u : ℝ) ^ 2) ≤ C₀ * Cu ^ 2 * ψ₀ Δ := by
    have := h₀ (u ^ 2) Δ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hΔ) (Cu ^ 2) (one_le_pow₀ hCu)
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this; exact this
  -- (b) the renewal-window factor `ψ₂`
  have fb : psi2 p (((R₀ * L : ℕ) : ℝ) ^ 2) ≤ C₂ * (R₀ : ℝ) ^ 2 * psi2 p ((L : ℝ) ^ 2) := by
    have hle : L ^ 2 ≤ (R₀ * L) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hR₀) 2
    have := (h₂ (L ^ 2) ((R₀ * L) ^ 2)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) hle).1
    rw [Real.rpow_one] at this
    have e : (((R₀ * L) ^ 2 : ℕ) : ℝ) / ((L ^ 2 : ℕ) : ℝ) = (R₀ : ℝ) ^ 2 := by
      push_cast; field_simp
    rw [e] at this; push_cast at this ⊢; exact this
  -- (c) the power of `h ∧ c`
  have fc : (u : ℝ) ^ (-2 - 2 * μ) ≤ (Cu ^ 2) ^ (1 + μ) * (Δ : ℝ) ^ (-1 - μ) := by
    have e1 : (u : ℝ) ^ (-2 - 2 * μ) = ((u : ℝ) ^ (2 : ℝ)) ^ (-1 - μ) := by
      rw [← Real.rpow_mul huR.le]; ring_nf
    have hlow : (Δ : ℝ) / Cu ^ 2 ≤ (u : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two, div_le_iff₀ (by positivity)]; linarith
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < Δ / Cu ^ 2) hlow
      (by linarith : -1 - μ ≤ 0)
    rw [e1]; refine h1.trans (le_of_eq ?_)
    rw [Real.div_rpow hΔR.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      show -(-1 - μ) = 1 + μ by ring]
    ring
  -- (d) the window width
  have fd : (k : ℝ) ^ (1 + μ) ≤ D ^ (1 + μ) * ((L : ℝ) ^ (2 * μ - 1) * (L : ℝ) ^ 3) := by
    have h1 : (k : ℝ) ^ (1 + μ) ≤ (D * (L : ℝ) ^ 2) ^ (1 + μ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hk (by linarith)
    refine h1.trans (le_of_eq ?_)
    rw [Real.mul_rpow hD0.le (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (L : ℝ) 3, ← Real.rpow_add (by linarith), ← Real.rpow_two,
      ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; ring
  have hA := hψ.1 ((u : ℝ) ^ 2)
  have hB : 0 ≤ psi2 p (((R₀ * L : ℕ) : ℝ) ^ 2) := by
    have h1 : 1 ≤ (R₀ * L) ^ 2 := Nat.one_le_pow _ _ (Nat.mul_pos hR₀ hL1)
    have := fve_D_psi2_pos p h1; push_cast at this ⊢; exact this.le
  have hψΔ := hψ.1 (Δ : ℝ)
  have hp2 : 0 < psi2 p ((L : ℝ) ^ 2) := by
    have := fve_D_psi2_pos p (Nat.one_le_pow 2 L hL1); push_cast at this; exact this
  unfold fve_Lam
  calc _ ≤ (C₀ * Cu ^ 2 * ψ₀ Δ) * (C₂ * (R₀ : ℝ) ^ 2 * psi2 p ((L : ℝ) ^ 2)) *
        ((Cu ^ 2) ^ (1 + μ) * (Δ : ℝ) ^ (-1 - μ)) *
        (D ^ (1 + μ) * ((L : ℝ) ^ (2 * μ - 1) * (L : ℝ) ^ 3)) := by
        apply mul_le_mul _ fd (by positivity) (by positivity)
        apply mul_le_mul _ fc (by positivity) (by positivity)
        exact mul_le_mul fa fb hB (by positivity)
    _ = _ := by ring

end FV
