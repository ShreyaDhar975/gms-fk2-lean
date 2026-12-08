import FV.ShieldRegPiT

/-!
# FV §7.2: the numerical part of Proposition `shield-regularize` (l.2878-2893)
-/

open Real

noncomputable section

namespace FV

/-- The choice of the trial index `k` (l.2885-2893). -/
lemma fvd_R_analytic {M δ b : ℝ} {A : ℕ} (hM : 0 < M) (hA : 2 * M ≤ A) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hb : 0 < b) {L K : ℕ} (hL : 1 ≤ L)
    (hKL : b * L / 2 ^ (K + 1) < Real.sqrt L) {ζ : ℝ} (hζ : 1 / (L : ℝ) ≤ ζ) :
    1 ≤ (2 / δ) ^ M * ζ ^ M ∨
      ∃ k ≤ K, ζ < δ / 2 ^ k ∧ ((1 / 2 : ℝ) ^ A) ^ k ≤ ((4 / δ) ^ A + (2 / b) ^ A) * ζ ^ M := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ
  have hMA : M ≤ A := by linarith
  by_cases hz : δ / 2 ≤ ζ
  · left
    rw [← Real.mul_rpow (by positivity) hζ0.le]
    apply Real.one_le_rpow _ hM.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  right
  push Not at hz
  have hζ1 : ζ ≤ 1 := by linarith
  set r := δ / (2 * ζ)
  have hr1 : 1 < r := by rw [lt_div_iff₀ (by positivity)]; linarith
  set n := ⌊r⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hr1.le)
  set k₁ := Nat.log 2 n
  have h2k : 2 ^ k₁ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn2 : n < 2 ^ (k₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2kr : (2 : ℝ) ^ k₁ ≤ r :=
    le_trans (by exact_mod_cast h2k) (Nat.floor_le (by linarith))
  have hr2 : r < (2 : ℝ) ^ (k₁ + 1) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one r) (by exact_mod_cast hn2)
  have hζk : ζ < δ / 2 ^ k₁ := by
    rw [lt_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ k₁ * (2 * ζ) ≤ δ := by
      have := mul_le_mul_of_nonneg_right h2kr (show 0 ≤ 2 * ζ by positivity)
      simpa [r, div_mul_cancel₀ δ (show 2 * ζ ≠ 0 by positivity)] using this
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k₁]
  have hhalf : ∀ k : ℕ, ((1 / 2 : ℝ) ^ A) ^ k = ((1 / 2 : ℝ) ^ k) ^ A := by
    intro k; rw [← pow_mul, ← pow_mul, mul_comm]
  have hzA : ζ ^ A ≤ ζ ^ M := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hζ0 hζ1 hMA
  have hpos1 : 0 ≤ (4 / δ) ^ A := by positivity
  have hpos2 : 0 ≤ (2 / b) ^ A := by positivity
  have hzM : 0 ≤ ζ ^ M := by positivity
  rcases le_or_gt k₁ K with hk | hk
  · refine ⟨k₁, hk, hζk, ?_⟩
    have hk1 : (1 / 2 : ℝ) ^ k₁ ≤ 4 / δ * ζ := by
      have : (1 / 2 : ℝ) ^ k₁ = 2 / 2 ^ (k₁ + 1) := by
        rw [pow_succ, one_div_pow]; field_simp
      rw [this, div_le_iff₀ (by positivity)]
      have : 4 / δ * ζ * r = 2 := by simp only [r]; field_simp; ring
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k₁ + 1)]
    rw [hhalf]
    calc ((1 / 2 : ℝ) ^ k₁) ^ A ≤ (4 / δ * ζ) ^ A := pow_le_pow_left₀ (by positivity) hk1 A
      _ = (4 / δ) ^ A * ζ ^ A := mul_pow _ _ _
      _ ≤ (4 / δ) ^ A * ζ ^ M := mul_le_mul_of_nonneg_left hzA hpos1
      _ ≤ _ := by nlinarith
  · refine ⟨K, le_rfl, lt_of_lt_of_le hζk ?_, ?_⟩
    · exact div_le_div_of_nonneg_left hδ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hk.le)
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
    have hK1 : (1 / 2 : ℝ) ^ K ≤ 2 / b * (Real.sqrt L)⁻¹ := by
      have e : (1 / 2 : ℝ) ^ K = 2 / 2 ^ (K + 1) := by rw [pow_succ, one_div_pow]; field_simp
      rw [e]
      rw [div_lt_iff₀ (by positivity)] at hKL
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have : 2 / b * (Real.sqrt L)⁻¹ * 2 ^ (K + 1) * (b * Real.sqrt L) = 2 * 2 ^ (K + 1) := by
        field_simp
      have h2 : b * L = b * Real.sqrt L * Real.sqrt L := by rw [mul_assoc, hsq]
      rw [h2] at hKL
      have hbs : 0 < b * Real.sqrt L := by positivity
      have : 2 * (b * Real.sqrt L) ≤ 2 / b * (Real.sqrt L)⁻¹ * 2 ^ (K + 1) * (b * Real.sqrt L) := by
        rw [this]
        nlinarith [mul_lt_mul_of_pos_left hKL hbs]
      nlinarith
    have hLA : (L : ℝ) ^ M ≤ Real.sqrt L ^ A := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
    have hLz : ((L : ℝ) ^ M)⁻¹ ≤ ζ ^ M := by
      rw [← Real.inv_rpow (by linarith)]
      exact Real.rpow_le_rpow (by positivity) (by rw [inv_eq_one_div]; exact hζ) hM.le
    rw [hhalf]
    calc ((1 / 2 : ℝ) ^ K) ^ A ≤ (2 / b * (Real.sqrt L)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) hK1 A
      _ = (2 / b) ^ A * (Real.sqrt L ^ A)⁻¹ := by rw [mul_pow, inv_pow]
      _ ≤ (2 / b) ^ A * ((L : ℝ) ^ M)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ hpos2
          exact inv_anti₀ (by positivity) hLA
      _ ≤ (2 / b) ^ A * ζ ^ M := mul_le_mul_of_nonneg_left hLz hpos2
      _ ≤ _ := by nlinarith

lemma fvd_R_geom (c : ℝ) : ∀ K : ℕ, ∑ i ∈ Finset.range K, c / 2 ^ (i + 1) = c - c / 2 ^ K := by
  intro K
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring

/-- `b = min{ε₂/2, 1/2}`. -/
def fvd_R_b (ε₂ : ℝ) : ℝ := min (ε₂ / 2) (1 / 2)

/-- `δ = min{1/4, ηb/4}`. -/
def fvd_R_δ (η ε₂ : ℝ) : ℝ := min (1 / 4) (η * fvd_R_b ε₂ / 4)

/-- `K`: the largest `k ≤ L` with `b L 2^{-k} ≥ L^{1/2}`. -/
def fvd_R_K (b : ℝ) (L : ℕ) : ℕ := Nat.findGreatest (fun k => Real.sqrt L ≤ b * L / 2 ^ k) L

/-- The parameters work for all large `L` (l.2829-2836). -/
lemma fvd_R_params {ε₁ ε₂ η : ℝ} (h2 : 0 < ε₂) (h12 : ε₂ < ε₁) (hη : 0 < η) (h₀ : ℕ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      1 ≤ L ∧ fvd_R_Good ⌈ε₁ * L⌉₊ (fvd_R_b ε₂) (fvd_R_δ η ε₂) η h₀ L (fvd_R_K (fvd_R_b ε₂) L) ∧
      fvd_R_b ε₂ * L / 2 ^ (fvd_R_K (fvd_R_b ε₂) L + 1) < Real.sqrt L ∧
      (fvd_R_mk (fvd_R_b ε₂) L (fvd_R_K (fvd_R_b ε₂) L) : ℝ) ≤ ε₂ * L := by
  set b := fvd_R_b ε₂
  have hb0 : 0 < b := lt_min (by linarith) (by norm_num)
  have hb2 : b ≤ ε₂ / 2 := min_le_left _ _
  have hb1 : b ≤ 1 / 2 := min_le_right _ _
  set δ := fvd_R_δ η ε₂
  have hδη : δ ≤ η * b / 4 := min_le_right _ _
  refine ⟨max 4 (max ((h₀ + 1) ^ 2) ⌈4 / b ^ 2⌉₊), fun L hL => ?_⟩
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL
  have hLh : (h₀ + 1) ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLb : ⌈4 / b ^ 2⌉₊ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  set sL := Real.sqrt L
  have hsq : sL * sL = L := Real.mul_self_sqrt (by linarith)
  have hs2 : 2 ≤ sL := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hLr
  have hsh : ((h₀ : ℝ) + 1) ≤ sL := by
    apply Real.le_sqrt_of_sq_le; exact_mod_cast hLh
  have hsb : 2 / b ≤ sL := by
    apply Real.le_sqrt_of_sq_le
    have := (Nat.le_ceil (4 / b ^ 2)).trans (show (⌈4 / b ^ 2⌉₊ : ℝ) ≤ L by exact_mod_cast hLb)
    rw [div_pow]; norm_num; exact this
  have hP1 : sL ≤ b * L / 2 ^ 1 := by
    rw [← hsq, pow_one, le_div_iff₀ (by norm_num)]
    have : 2 ≤ b * sL := by rwa [div_le_iff₀ hb0, mul_comm] at hsb
    nlinarith
  have hPL : ¬ sL ≤ b * L / 2 ^ L := by
    push Not
    have h1 : (L : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self
    have : b * L / 2 ^ L < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  set K := fvd_R_K b L
  have hL1 : 1 ≤ L := by omega
  have hPK : sL ≤ b * L / 2 ^ K :=
    Nat.findGreatest_spec (P := fun k => Real.sqrt L ≤ b * L / 2 ^ k) (m := 1) hL1 hP1
  have hK1 : 1 ≤ K := Nat.le_findGreatest (P := fun k => Real.sqrt L ≤ b * L / 2 ^ k) hL1 hP1
  have hKle : K ≤ L := Nat.findGreatest_le L
  have hKne : K ≠ L := fun h => hPL (h ▸ hPK)
  have hPK1 : ¬ sL ≤ b * L / 2 ^ (K + 1) :=
    Nat.findGreatest_is_greatest (P := fun k => Real.sqrt L ≤ b * L / 2 ^ k) (Nat.lt_succ_self K) (by omega)
  push Not at hPK1
  have hmk : (fvd_R_mk b L K : ℝ) ≤ b * L - b * L / 2 ^ K := by
    rw [← fvd_R_geom, fvd_R_mk, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => Nat.floor_le (by positivity)
  have hmk' : (fvd_R_mk b L K : ℝ) < b * L := by
    have : 0 < b * L / 2 ^ K := by positivity
    linarith
  have hbL : b * L ≤ ε₂ / 2 * L := mul_le_mul_of_nonneg_right hb2 (by linarith)
  refine ⟨hL1, ⟨?_, fun k hk1 hkK => ?_⟩, hPK1, by nlinarith⟩
  · have : (fvd_R_mk b L K : ℝ) < ⌈ε₁ * L⌉₊ := by
      have := Nat.le_ceil (ε₁ * L)
      have : ε₂ / 2 * L < ε₁ * L := by nlinarith
      linarith
    exact_mod_cast this
  · have hy : sL ≤ b * L / 2 ^ k := hPK.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hkK))
    have hfl : ((h₀ + 1 : ℕ) : ℝ) ≤ b * L / 2 ^ k := by push_cast; linarith
    have hfl' := Nat.le_floor hfl
    refine ⟨by unfold fvd_R_dk; omega, by unfold fvd_R_dk; omega, ?_⟩
    have hlt := Nat.lt_floor_add_one (b * L / 2 ^ k)
    have hhalf : b * L / 2 ^ k / 2 ≤ (fvd_R_dk b L k : ℝ) := by unfold fvd_R_dk; linarith
    calc δ * L / 2 ^ k ≤ η * b / 4 * L / 2 ^ k := by gcongr
      _ ≤ η * (b * L / 2 ^ k / 2) := by
          rw [show η * (b * L / 2 ^ k / 2) = 2 * (η * b / 4 * L / 2 ^ k) by ring]
          have : 0 ≤ η * b / 4 * L / 2 ^ k := by positivity
          linarith
      _ ≤ η * fvd_R_dk b L k := mul_le_mul_of_nonneg_left hhalf hη.le

end FV
