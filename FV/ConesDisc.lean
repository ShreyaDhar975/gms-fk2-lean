import FV.ConesReg

/-!
# FV §16: the discrete link between flexible orders and cone intervals of `Zⁿ`

Source: `source/finite_volume_proof_reviewed.tex` l.5687–5935 (proof of Theorem 1.2, discrete
observation after Definition `def-cone-time`).

* `fvg_disc_link`: if `X_i = F` is matched to the `b`-burger at `m ≥ 0`, then `Zⁿ` has a cone
  on `[m/n, (i-1)/n]`, `v_{Zⁿ}((i-1)/n) = m/n` and the `b`-coordinate agrees at both times
  (also in the degenerate case `i = m + 1`).
* `fvg_Zn_cont`, `fvg_Zn_zero`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA
open XA FS KR Sheffield.Proved.IS

lemma fvg_Zn_cont (n : ℕ) (X : Seq) : Continuous (fvg_Zn n X) := continuous_Zfull n X

lemma fvg_Zn_zero {n : ℕ} (hn : 1 ≤ n) (X : Seq) : fvg_Zn n X 0 = 0 := Zfull_zero hn X

/-- **Discrete link** (flexible orders ↔ cone intervals of `Zⁿ`). -/
theorem fvg_disc_link {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m i : ℤ}
    (hm0 : 0 ≤ m) (hmi : IsMatch X m i) (hF : X i = .flex) {b : Burger}
    (hb : X m = .burger b) :
    fvg_Cone (fvg_Zn n X) ((m : ℝ) / n) (((i : ℝ) - 1) / n) ∧
      fvg_v (fvg_Zn n X) (((i : ℝ) - 1) / n) = (m : ℝ) / n ∧
      crd b (fvg_Zn n X ((m : ℝ) / n)) = crd b (fvg_Zn n X (((i : ℝ) - 1) / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hlt : m < i := hmi.1
  set Z := Zfull n X with hZ
  set t : ℝ := (((i - 1 : ℤ) : ℝ)) / n with ht
  have ht' : ((i : ℝ) - 1) / n = t := by simp only [t]; push_cast; ring
  rw [ht']
  set v : ℝ := (m : ℝ) / n
  have hvt : v ≤ t := by
    simp only [v, t]
    rw [div_le_div_iff_of_pos_right hn0]
    have : (m : ℤ) ≤ i - 1 := by omega
    exact_mod_cast this
  have hv0 : 0 ≤ v := div_nonneg (by exact_mod_cast hm0) hn0.le
  have hcone : fvg_Cone (fvg_Zn n X) v t := by
    intro s hs
    have key : ∀ c, crd c (Z t) ≤ crd c (Z s) := by
      intro c
      simp only [Z, t]
      rw [Zfull_grid hn hX, Zfull_apply hn X hX, PS.crd_smul, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left (linInterp_crd_ge (k1 := m) (k2 := i - 1)
        (fun k hk1 hk2 => by rw [crd_Dint]; exact_mod_cast cone_of_match hX hmi hF c hk1 hk2)
        ?_ ?_) (by positivity)
      · have := hs.1; simp only [v] at this; rw [div_le_iff₀ hn0] at this; linarith
      · have := hs.2; simp only [t] at this; rw [le_div_iff₀ hn0] at this; push_cast at this ⊢
        linarith
    exact Prod.le_def.mpr ⟨key .H, key .C⟩
  have hwalk := walk_match_eq hX hmi hF hb
  have hlow : ∀ s ∈ {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone (fvg_Zn n X) s t}, v ≤ s := by
    rintro t' ⟨-, -, hc⟩
    by_contra hlt'
    push Not at hlt'
    set s := (max t' (((m - 1 : ℤ) : ℝ) / n) + v) / 2
    have hm1v : ((m - 1 : ℤ) : ℝ) / n < v := by
      simp only [v]; rw [div_lt_div_iff_of_pos_right hn0]; push_cast; linarith
    have hs1 : max t' (((m - 1 : ℤ) : ℝ) / n) < s := by
      simp only [s]; have := max_lt hlt' hm1v; linarith
    have hs2 : s < v := by simp only [s]; have := max_lt hlt' hm1v; linarith
    have hin := hc s ⟨by linarith [le_max_left t' (((m - 1 : ℤ) : ℝ) / n)], by linarith⟩
    have hcb : crd b (Z t) ≤ crd b (Z s) := by
      have := Prod.le_def.mp hin
      cases b
      · exact this.2
      · exact this.1
    have hns1 : ((m - 1 : ℤ) : ℝ) < n * s := by
      have := (le_max_right t' _).trans_lt hs1
      rw [div_lt_iff₀ hn0] at this; linarith
    have hns2 : n * s < m := by
      have := hs2; simp only [v] at this; rw [lt_div_iff₀ hn0] at this; linarith
    have hfl : ⌊(n : ℝ) * s⌋ = m - 1 := by
      rw [Int.floor_eq_iff]; push_cast at hns1 ⊢; constructor <;> linarith
    have hfr : Int.fract ((n : ℝ) * s) = n * s - (m - 1) := by
      rw [Int.fract, hfl]; push_cast; ring
    have hval : crd b (Z s) = (√(n : ℝ))⁻¹ * ((dB X b m : ℝ) - (1 - (n * s - (m - 1)))) := by
      simp only [Z]
      rw [Zfull_apply hn X hX, PS.crd_smul]
      unfold linInterp
      rw [crd_add, PS.crd_smul, PS.crd_smul, hfl, hfr, crd_Dint, crd_Dint,
        show m - 1 + 1 = m by ring]
      have h1 : (dB X b (m - 1) : ℝ) = dB X b m - 1 := by
        have := hwalk.2; push_cast [← this]; ring
      rw [h1]; ring
    have htv : crd b (Z t) = (√(n : ℝ))⁻¹ * (dB X b m : ℝ) := by
      simp only [Z, t]
      rw [Zfull_grid hn hX, hwalk.1, div_eq_inv_mul]
    have hfrpos : 0 < 1 - (n * s - (m - 1)) := by linarith
    rw [hval, htv] at hcb
    have := mul_lt_mul_of_pos_left (show (dB X b m : ℝ) - (1 - (n * s - (m - 1))) <
      (dB X b m : ℝ) by linarith) (inv_pos.2 hsq)
    linarith
  refine ⟨hcone, IsLeast.csInf_eq ⟨⟨hv0, hvt, hcone⟩, hlow⟩, ?_⟩
  simp only [fvg_Zn, v, t]
  rw [Zfull_grid hn hX, Zfull_grid hn hX, hwalk.1]

end FV
