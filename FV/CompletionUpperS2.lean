import FV.CompletionUpperS

/-!
# FV result 30: eq. `upper-shell` (l.3062-3124)

`fve_U_shell`: `μ(T_k) ≤ K_S (k+1)^6 ψ₀(m²) ψ₂(L²) m^{-2-2μ} L^{2+2μ} μ(S_x)`, from the shell
inclusion, independence of the fresh word, `GMS.FK2.corner_local_upper` and Potter's bounds.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_U_cornerE_negDep (n k r h c : ℕ) : fvd_R_NegDep (cornerE n k r h c) := by
  intro X X' hXX
  simp only [cornerE, mem_setOf_eq]
  refine exists_congr fun i => cl_cEv_congr (L := i) (fun m hm => hXX m ?_) le_rfl
  simp only [Finset.mem_Icc] at hm; omega

lemma fve_U_cornerE_meas (n k r h c : ℕ) : MeasurableSet (cornerE n k r h c) := by
  have e : cornerE n k r h c = ⋃ i, {X | cEv n k r h c X i} := by
    ext X; simp [cornerE]
  rw [e]
  refine MeasurableSet.iUnion fun i => Sheffield.Proved.IS.DepOn.measurableSet
    (T := Finset.Icc (-(i : ℤ)) (-1)) fun X X' h => ?_
  simp only [mem_setOf_eq]
  exact cl_cEv_congr h le_rfl

/-- `((a:ℝ)^2)^e = a^(2e)` for `a ≥ 0`. -/
lemma fve_U_sq_rpow {a : ℝ} (ha : 0 ≤ a) (e : ℝ) : (a ^ 2) ^ e = a ^ (2 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

set_option maxHeartbeats 1600000 in
/-- **eq. `upper-shell`.** -/
theorem fve_U_shell {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ} (hP : fve_Prem)
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (hPot2 : fve_Potter (psi2 p)) {CF : ℝ} (hCF : 0 ≤ CF) :
    ∃ KS : ℝ, 0 < KS ∧ ∃ t₀ : ℕ, ∀ (n l k : ℕ) (x : List Sym), t₀ ≤ fve_L ξ n ^ 2 →
      1 ≤ fve_L ξ n → (CF + 1) * (n : ℝ) ^ ν + fve_U_F CF ν n ≤ fve_L ξ n →
      fve_L ξ n ≤ min (fve_h x) (fve_c x) → (l : ℝ) ≤ fve_L ξ n / ε₀ →
      (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁ → (reduce x).burgers = [] →
      (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν →
      (mu p (fve_U_T ν ξ ε₁ CF n l x k)).toReal ≤
        KS * ((k : ℝ) + 1) ^ 6 * (ψ₀ (((min (fve_h x) (fve_c x)) ^ 2 : ℕ) : ℝ) *
          psi2 p ((fve_L ξ n : ℝ) ^ 2) *
          ((min (fve_h x) (fve_c x) : ℕ) : ℝ) ^ (-2 - 2 * GMS.coneMu p) *
          (fve_L ξ n : ℝ) ^ (2 + 2 * GMS.coneMu p)) * (mu p (fve_S x)).toReal := by
  obtain ⟨hp0, hp1, hν1, hν2, hξν, hξ1, hε₀, hε₁⟩ := hpar
  set μ := GMS.coneMu p with hμdef
  have hμ0 : 0 ≤ μ := (GMS.coneMu_pos hp0).le
  have hμ1 : μ < 1 := GMS.coneMu_lt_one hp0
  set Cc : ℝ := 2 + 1 / ε₁ with hCc
  set Cr : ℝ := 2 + 1 / ε₀ with hCr
  have hCc1 : 1 < Cc := by have : 0 < 1 / ε₁ := by positivity
                           linarith
  have hCr1 : 1 ≤ Cr := by have : 0 < 1 / ε₀ := by positivity
                           linarith
  obtain ⟨Kc, hKc, hcorner⟩ := corner_local_upper hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi
    hP.Shi2 hP.Sup hP.MU hP.MC hP.ML hP.RT hp0 hp1 hψ.1 hψ.2.1 hψ.2.2 Cc hCc1
  obtain ⟨Cp0, hCp0, t0, hP0⟩ := hPot0 1 one_pos
  obtain ⟨Cp2, hCp2, t2, hP2⟩ := hPot2 1 one_pos
  refine ⟨Kc * (4 * Cp0) * (Cp2 * Cr ^ 2) * (Cc * Cr ^ 2) ^ 2, by positivity, max t0 t2,
    fun n l k x ht hL1 hLν hLm hlL hx hxb hfx => ?_⟩
  set L := fve_L ξ n with hLdef
  set m := min (fve_h x) (fve_c x) with hm
  set F := fve_U_F CF ν n with hF
  set r := fve_U_r ε₀ L k with hr
  set w₀ := fve_U_w0 ε₁ L with hw₀
  set N := x.length with hN
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  -- the measure step
  have hsub : fve_U_T ν ξ ε₁ CF n l x k ⊆ fve_S x ∩ shiftBy (-(N : ℤ)) ⁻¹'
      cornerE (n - N + r ^ 2) (r ^ 2 + w₀) r (fve_h x + F) (fve_c x + F) :=
    fun X hX => ⟨hX.1.2.2.1, fve_U_T_sub_corner hε₀ hε₁ hCF hx hxb hfx hlL hLν hL1 hX⟩
  have hind := fvd_R_indep p N (A := fve_S x)
    (S := cornerE (n - N + r ^ 2) (r ^ 2 + w₀) r (fve_h x + F) (fve_c x + F)) (fvd_R_segDep x)
    (fve_U_cornerE_meas _ _ _ _ _) (fve_U_cornerE_negDep _ _ _ _ _)
  have hμT : (mu p (fve_U_T ν ξ ε₁ CF n l x k)).toReal ≤ (mu p (fve_S x)).toReal *
      (mu p (cornerE (n - N + r ^ 2) (r ^ 2 + w₀) r (fve_h x + F) (fve_c x + F))).toReal := by
    rw [← ENNReal.toReal_mul, ← hind]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  -- numerics on `r`, `w₀`, `m`
  have hrr : ((k : ℝ) + 1 / ε₀ + 1) * L ≤ r := Nat.le_ceil _
  have hrr' : (r : ℝ) < ((k : ℝ) + 1 / ε₀ + 1) * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hεL : 0 ≤ 1 / ε₀ * (L : ℝ) := by positivity
  have hkL : 0 ≤ (k : ℝ) * L := by positivity
  have hLr : (L : ℝ) ≤ r := by linarith
  have hr1 : 1 ≤ r := by exact_mod_cast (le_trans hLR hLr)
  have hrR : (1 : ℝ) ≤ r := le_trans hLR hLr
  have hrCr : (r : ℝ) ≤ Cr * ((k : ℝ) + 1) * L := by
    have : ((k : ℝ) + 1 / ε₀ + 1) * L + 1 ≤ Cr * ((k : ℝ) + 1) * L := by
      have e : Cr * ((k : ℝ) + 1) * L = 2 * k * L + 1 / ε₀ * k * L + 2 * L + 1 / ε₀ * L := by
        rw [hCr]; ring
      have : 0 ≤ 1 / ε₀ * k * L := by positivity
      rw [e]; nlinarith
    linarith
  have hw0le : (w₀ : ℝ) < (L : ℝ) ^ 2 / ε₁ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hw0n : w₀ ≤ n - N := by
    have h1 : (L : ℝ) ^ 2 / ε₁ < n - N := by linarith
    have hNn : N ≤ n := by
      have : (N : ℝ) < n := by have : 0 ≤ (L : ℝ) ^ 2 / ε₁ := by positivity
                               linarith
      exact_mod_cast this.le
    have : (L : ℝ) ^ 2 / ε₁ ≤ ((n - N : ℕ) : ℝ) := by push_cast [hNn]; linarith
    exact Nat.ceil_le.2 this
  have hk'r : ((r ^ 2 + w₀ : ℕ) : ℝ) ≤ Cc * (r : ℝ) ^ 2 := by
    push_cast
    have hL2r : (L : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ hL0.le hLr 2
    have h1 : (L : ℝ) ^ 2 / ε₁ ≤ 1 / ε₁ * (r : ℝ) ^ 2 := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left hL2r (by positivity)
    have h2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    rw [hCc]; nlinarith
  have hm1 : 1 ≤ m := le_trans hL1 hLm
  have hFL : (F : ℝ) ≤ L := by
    have : 0 ≤ (CF + 1) * (n : ℝ) ^ ν := mul_nonneg (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have hmm : min (fve_h x + F) (fve_c x + F) = m + F := min_add_add_right _ _ _
  have hmR : (L : ℝ) ≤ m := by exact_mod_cast hLm
  have hm0 : (0 : ℝ) < m := by linarith
  -- the corner bound
  have hC := hcorner (n - N + r ^ 2) (r ^ 2 + w₀) r (fve_h x + F) (fve_c x + F) hr1
    (by omega) (by omega) (by omega) hk'r (by push_cast; nlinarith)
  rw [hmm] at hC
  -- Potter for ψ₀
  have hpot0 : ψ₀ (((m + F : ℕ) : ℝ) ^ 2) ≤ 4 * Cp0 * ψ₀ (((m ^ 2 : ℕ)) : ℝ) := by
    have ht0 : t0 ≤ m ^ 2 := le_trans (le_trans (le_max_left _ _) ht)
      (Nat.pow_le_pow_left hLm 2)
    have h := (hP0 (m ^ 2) ((m + F) ^ 2) ht0 (Nat.pow_le_pow_left (by omega) 2)).1
    rw [Real.rpow_one] at h
    push_cast at h ⊢
    have hratio : ((m : ℝ) + F) ^ 2 / (m : ℝ) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hψm := hψ.1 ((m : ℝ) ^ 2)
    calc ψ₀ (((m : ℝ) + F) ^ 2) ≤ Cp0 * (((m : ℝ) + F) ^ 2 / (m : ℝ) ^ 2) * ψ₀ ((m : ℝ) ^ 2) := h
      _ ≤ Cp0 * 4 * ψ₀ ((m : ℝ) ^ 2) := by gcongr
      _ = 4 * Cp0 * ψ₀ ((m : ℝ) ^ 2) := by ring
  -- Potter for ψ₂
  have hpot2 : psi2 p ((r : ℝ) ^ 2) ≤ Cp2 * Cr ^ 2 * ((k : ℝ) + 1) ^ 2 * psi2 p ((L : ℝ) ^ 2) := by
    have ht2 : t2 ≤ L ^ 2 := le_trans (le_max_right _ _) ht
    have hLr' : L ≤ r := by exact_mod_cast hLr
    have h := (hP2 (L ^ 2) (r ^ 2) ht2 (Nat.pow_le_pow_left hLr' 2)).1
    rw [Real.rpow_one] at h
    push_cast at h
    have hratio : (r : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ Cr ^ 2 * ((k : ℝ) + 1) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by positivity) hrCr 2
      nlinarith
    have hψL : 0 < psi2 p ((L : ℝ) ^ 2) := by
      have := fve_U_psi2_pos p (k := L ^ 2) (by nlinarith); push_cast at this; exact this
    calc psi2 p ((r : ℝ) ^ 2) ≤ Cp2 * ((r : ℝ) ^ 2 / (L : ℝ) ^ 2) * psi2 p ((L : ℝ) ^ 2) := h
      _ ≤ Cp2 * (Cr ^ 2 * ((k : ℝ) + 1) ^ 2) * psi2 p ((L : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  -- powers
  have hpowm : (((m + F : ℕ) : ℝ)) ^ (-2 - 2 * μ) ≤ (m : ℝ) ^ (-2 - 2 * μ) :=
    Real.rpow_le_rpow_of_nonpos hm0 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) F])
      (by linarith)
  have hpowk : (((r ^ 2 + w₀ : ℕ) : ℝ)) ^ (1 + μ) ≤
      (Cc * Cr ^ 2) ^ 2 * ((k : ℝ) + 1) ^ 4 * (L : ℝ) ^ (2 + 2 * μ) := by
    have hb : (((r ^ 2 + w₀ : ℕ) : ℝ)) ≤ (Cc * Cr ^ 2 * ((k : ℝ) + 1) ^ 2) * (L : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hrCr 2
      have hCc0 : 0 ≤ Cc := by linarith
      calc (((r ^ 2 + w₀ : ℕ) : ℝ)) ≤ Cc * (r : ℝ) ^ 2 := hk'r
        _ ≤ Cc * (Cr * ((k : ℝ) + 1) * L) ^ 2 := mul_le_mul_of_nonneg_left this hCc0
        _ = _ := by ring
    have h1 := Real.rpow_le_rpow (by positivity) hb (by linarith : 0 ≤ 1 + μ)
    rw [Real.mul_rpow (by positivity) (by positivity), fve_U_sq_rpow hL0.le] at h1
    have hA : (Cc * Cr ^ 2 * ((k : ℝ) + 1) ^ 2) ^ (1 + μ) ≤
        (Cc * Cr ^ 2 * ((k : ℝ) + 1) ^ 2) ^ (2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le _ (by linarith)
      have : 1 ≤ Cr ^ 2 := one_le_pow₀ hCr1
      have : 1 ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have : 1 ≤ Cc * Cr ^ 2 := by nlinarith
      nlinarith
    rw [Real.rpow_two] at hA
    have e : 2 * (1 + μ) = 2 + 2 * μ := by ring
    rw [e] at h1
    calc _ ≤ (Cc * Cr ^ 2 * ((k : ℝ) + 1) ^ 2) ^ (1 + μ) * (L : ℝ) ^ (2 + 2 * μ) := h1
      _ ≤ (Cc * Cr ^ 2 * ((k : ℝ) + 1) ^ 2) ^ 2 * (L : ℝ) ^ (2 + 2 * μ) := by gcongr
      _ = _ := by ring
  -- assemble
  have hψ0 := hψ.1 (((m ^ 2 : ℕ)) : ℝ)
  have hψ2 : 0 < psi2 p ((r : ℝ) ^ 2) := by
    have := fve_U_psi2_pos p (k := r ^ 2) (by nlinarith); push_cast at this; exact this
  have hS0 : 0 ≤ (mu p (fve_S x)).toReal := ENNReal.toReal_nonneg
  have hψmF := hψ.1 (((m + F : ℕ) : ℝ) ^ 2)
  have hψL2 : 0 < psi2 p ((L : ℝ) ^ 2) := by
    have := fve_U_psi2_pos p (k := L ^ 2) (by nlinarith); push_cast at this; exact this
  have hmpow := Real.rpow_pos_of_pos hm0 (-2 - 2 * μ)
  have hCp00 : 0 ≤ Cp0 := by linarith
  have hCp20 : 0 ≤ Cp2 := by linarith
  calc (mu p (fve_U_T ν ξ ε₁ CF n l x k)).toReal
      ≤ (mu p (fve_S x)).toReal * (Kc * (ψ₀ (((m + F : ℕ) : ℝ) ^ 2) * psi2 p ((r : ℝ) ^ 2) *
          (((m + F : ℕ) : ℝ)) ^ (-2 - 2 * μ) * (((r ^ 2 + w₀ : ℕ) : ℝ)) ^ (1 + μ))) :=
        le_trans hμT (mul_le_mul_of_nonneg_left hC hS0)
    _ ≤ (mu p (fve_S x)).toReal * (Kc * ((4 * Cp0 * ψ₀ (((m ^ 2 : ℕ)) : ℝ)) *
          (Cp2 * Cr ^ 2 * ((k : ℝ) + 1) ^ 2 * psi2 p ((L : ℝ) ^ 2)) *
          (m : ℝ) ^ (-2 - 2 * μ) *
          ((Cc * Cr ^ 2) ^ 2 * ((k : ℝ) + 1) ^ 4 * (L : ℝ) ^ (2 + 2 * μ)))) := by
        gcongr
    _ = _ := by ring

end FV
