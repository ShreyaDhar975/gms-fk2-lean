import FV.ExcExistKer

/-!
# Space-time inversion of the `𝔥`-process: algebraic identities

Pointwise scaling identities for the kernel `q`, the `𝔥`-transform `q↑`, the entrance density
`k` and the functions `g`, used for the space-time inversion `X(τ) = c Y(τ/c)`, `c = 1 - τ/T`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvy_rpow_m1 {x : ℝ} (hx : 0 < x) (L : ℝ) : x ^ (-1 - L) = x⁻¹ * (x ^ L)⁻¹ := by
  rw [show -1 - L = -(1 + L) by ring, Real.rpow_neg hx.le, Real.rpow_add hx, Real.rpow_one,
    mul_inv]

lemma fvy_mul_rpow_inv {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (L : ℝ) :
    (c⁻¹ * r) ^ L = (c ^ L)⁻¹ * r ^ L := by
  rw [Real.mul_rpow (inv_nonneg.2 hc.le) hr, Real.inv_rpow hc.le]

/-- Space-time scaling of the killed kernel. -/
lemma fvy_qpol_scale {ω : ℝ} (hω : 0 < ω) {T c0 c1 : ℝ} (hT : 0 < T) (hc1 : 0 < c1) (h01 : c1 < c0)
    (r θ s φ : ℝ) :
    fva_qpol ω (T * (c0 - c1) / (c0 * c1)) (c0⁻¹ * r) θ (c1⁻¹ * s) φ =
      c0 * c1 * exp (r ^ 2 / (2 * c0 * T)) * exp (-(s ^ 2 / (2 * c1 * T))) *
        fva_qpol ω (T * (c0 - c1)) r θ s φ := by
  have hc0 : 0 < c0 := hc1.trans h01
  have hd : 0 < c0 - c1 := by linarith
  have hd' : c0 - c1 ≠ 0 := hd.ne'
  unfold fva_qpol
  have harg : c0⁻¹ * r * (c1⁻¹ * s) / (T * (c0 - c1) / (c0 * c1)) = r * s / (T * (c0 - c1)) := by
    field_simp
  have hexp : -((c0⁻¹ * r) ^ 2 + (c1⁻¹ * s) ^ 2) / (2 * (T * (c0 - c1) / (c0 * c1))) =
      r ^ 2 / (2 * c0 * T) + -(s ^ 2 / (2 * c1 * T)) +
        -(r ^ 2 + s ^ 2) / (2 * (T * (c0 - c1))) := by
    field_simp; ring
  have h2 : 2 / (ω * (T * (c0 - c1) / (c0 * c1))) = c0 * c1 * (2 / (ω * (T * (c0 - c1)))) := by
    field_simp
  rw [harg, hexp, exp_add, exp_add, h2]
  ring

/-- One step of the inversion identity (c-form). -/
lemma fvy_step_real_c {ω : ℝ} (hω1 : π / 2 < ω) (hω2 : ω < π) {T c0 c1 r θ s φ : ℝ}
    (hT : 0 < T) (hc1 : 0 < c1) (h01 : c1 < c0) (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 ω) (hφ : φ ∈ Ioo 0 ω) :
    c1⁻¹ * (fvn_qupP ω (T * (c0 - c1) / (c0 * c1)) (c0⁻¹ * r, θ) (c1⁻¹ * s, φ) * (c1⁻¹ * s)) *
        fva2e_g ω (T * c0) r θ =
      fva_qpol ω (T * (c0 - c1)) r θ s φ * (s * fva2e_g ω (T * c1) s φ) := by
  have hc0 : 0 < c0 := hc1.trans h01
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hθs : 0 < sin (fva_lam ω * θ) := by
    have := fva2b_hpol_pos ω hω1 hω2 1 θ one_pos hθ
    simpa [fva_hpol] using this
  have hφs : 0 < sin (fva_lam ω * φ) := by
    have := fva2b_hpol_pos ω hω1 hω2 1 φ one_pos hφ
    simpa [fva_hpol] using this
  unfold fvn_qupP
  simp only
  rw [fvy_qpol_scale hω0 hT hc1 h01]
  unfold fva2e_g fva_hpol
  set L := fva_lam ω
  rw [fvy_mul_rpow_inv hc0 hr.le, fvy_mul_rpow_inv hc1 hs.le, fvy_rpow_m1 (mul_pos hT hc0),
    fvy_rpow_m1 (mul_pos hT hc1), Real.mul_rpow hT.le hc0.le, Real.mul_rpow hT.le hc1.le,
    show -r ^ 2 / (2 * (T * c0)) = -(r ^ 2 / (2 * c0 * T)) by ring,
    show -s ^ 2 / (2 * (T * c1)) = -(s ^ 2 / (2 * c1 * T)) by ring, exp_neg (r ^ 2 / (2 * c0 * T))]
  have h1 : 0 < r ^ L := Real.rpow_pos_of_pos hr L
  have h2 : 0 < s ^ L := Real.rpow_pos_of_pos hs L
  have h3 : 0 < c0 ^ L := Real.rpow_pos_of_pos hc0 L
  have h4 : 0 < c1 ^ L := Real.rpow_pos_of_pos hc1 L
  have h5 : 0 < T ^ L := Real.rpow_pos_of_pos hT L
  have h6 := exp_pos (r ^ 2 / (2 * c0 * T))
  field_simp

/-- One step of the inversion identity (time form). -/
lemma fvy_step_real {ω : ℝ} (hω1 : π / 2 < ω) (hω2 : ω < π) {T τ0 τ1 r θ s φ : ℝ}
    (hτ0 : 0 < τ0) (h01 : τ0 < τ1) (h1T : τ1 < T) (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Ioo 0 ω) (hφ : φ ∈ Ioo 0 ω) :
    (1 - τ1 / T)⁻¹ * (fvn_qupP ω (τ1 / (1 - τ1 / T) - τ0 / (1 - τ0 / T))
        ((1 - τ0 / T)⁻¹ * r, θ) ((1 - τ1 / T)⁻¹ * s, φ) * ((1 - τ1 / T)⁻¹ * s)) *
        fva2e_g ω (T - τ0) r θ =
      fva_qpol ω (τ1 - τ0) r θ s φ * (s * fva2e_g ω (T - τ1) s φ) := by
  have hT : 0 < T := by linarith
  have hc1 : 0 < 1 - τ1 / T := by rw [sub_pos, div_lt_one hT]; exact h1T
  have hc01 : 1 - τ1 / T < 1 - τ0 / T := by
    have := div_lt_div_of_pos_right h01 hT; linarith
  have e1 : τ1 / (1 - τ1 / T) - τ0 / (1 - τ0 / T) =
      T * ((1 - τ0 / T) - (1 - τ1 / T)) / ((1 - τ0 / T) * (1 - τ1 / T)) := by
    have : T - τ0 ≠ 0 := by linarith
    have : T - τ1 ≠ 0 := by linarith
    rw [show 1 - τ1 / T = (T - τ1) / T by field_simp, show 1 - τ0 / T = (T - τ0) / T by field_simp]
    field_simp; ring
  have e2 : τ1 - τ0 = T * ((1 - τ0 / T) - (1 - τ1 / T)) := by field_simp; ring
  have e3 : T - τ0 = T * (1 - τ0 / T) := by field_simp
  have e4 : T - τ1 = T * (1 - τ1 / T) := by field_simp
  rw [e1, e2, e3, e4]
  exact fvy_step_real_c hω1 hω2 hT hc1 hc01 hr hs hθ hφ

/-- The entrance identity. -/
lemma fvy_entr_real {ω : ℝ} (hω1 : π / 2 < ω) (hω2 : ω < π) {T τ0 r θ : ℝ}
    (hτ0 : 0 < τ0) (h0T : τ0 < T) (hr : 0 < r) (hθ : θ ∈ Ioo 0 ω) :
    (1 - τ0 / T)⁻¹ * (fvn_k ω (τ0 / (1 - τ0 / T)) ((1 - τ0 / T)⁻¹ * r, θ) * ((1 - τ0 / T)⁻¹ * r)) =
      T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω τ0 r θ * r * fva2e_g ω (T - τ0) r θ := by
  have hT : 0 < T := by linarith
  have hc0 : 0 < 1 - τ0 / T := by rw [sub_pos, div_lt_one hT]; exact h0T
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  have hθs : 0 < sin (fva_lam ω * θ) := by
    have := fva2b_hpol_pos ω hω1 hω2 1 θ one_pos hθ
    simpa [fva_hpol] using this
  have e3 : T - τ0 = T * (1 - τ0 / T) := by field_simp
  set c0 := 1 - τ0 / T with hc0def
  have hexp : exp (-(c0⁻¹ * r) ^ 2 / (2 * (τ0 / c0))) =
      exp (-r ^ 2 / (2 * τ0)) * exp (-r ^ 2 / (2 * (T * c0))) := by
    rw [← exp_add]; congr 1
    rw [← e3]
    have : T - τ0 ≠ 0 := by linarith
    rw [hc0def]
    field_simp
    ring
  unfold fvn_k fva2e_g fva_hpol
  simp only
  rw [hexp, e3]
  set L := fva_lam ω
  rw [fvy_mul_rpow_inv hc0 hr.le, fvy_rpow_m1 (div_pos hτ0 hc0), fvy_rpow_m1 hτ0,
    fvy_rpow_m1 (mul_pos hT hc0), Real.mul_rpow hT.le hc0.le, Real.div_rpow hτ0.le hc0.le,
    Real.rpow_add hT, Real.rpow_one]
  have h1 : 0 < r ^ L := Real.rpow_pos_of_pos hr L
  have h3 : 0 < c0 ^ L := Real.rpow_pos_of_pos hc0 L
  have h5 : 0 < T ^ L := Real.rpow_pos_of_pos hT L
  have h6 : 0 < τ0 ^ L := Real.rpow_pos_of_pos hτ0 L
  field_simp

end FV
