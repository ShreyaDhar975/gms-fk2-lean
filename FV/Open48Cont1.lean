import FV.Open48Defs

/-!
# FV results 46/48, eq. `ed-meander-comparison`: analytic helpers

* `fvp_c_lam`: `λ = π/ω = 2μ`.
* scaling of the whitening map and of polar coordinates;
* `fvp_c_qpol_scale`: Brownian scaling of the killed kernel;
* `fvp_c_box_bound`: the uniform bound of the density ratio on the endpoint box.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

/-- `π − arctan(√(1−2p)/p) = arccos(−p/(1−p))`. -/
lemma fvp_c_omega_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    fvx_omega p = π - GMS.coneAngle p := by
  unfold fvx_omega GMS.coneAngle
  rw [arccos_neg, arctan_eq_arccos (by positivity)]
  congr 2
  have h1p : 0 < 1 - p := by linarith
  have h1 : 1 + (√(1 - 2 * p) / p) ^ 2 = ((1 - p) / p) ^ 2 := by
    rw [div_pow, sq_sqrt (by linarith)]; field_simp; ring
  rw [h1, sqrt_sq (by positivity), inv_div]

/-- `λ = 2μ`. -/
lemma fvp_c_lam (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    fva_lam (fvx_omega p) = 2 * GMS.coneMu p := by
  have hω := fvp_c_omega_eq p hp0 hp1
  have hpos : 0 < fvx_omega p := by linarith [(fvx_omega_range p hp0 hp1).1, pi_pos]
  unfold fva_lam GMS.coneMu
  rw [← hω]
  field_simp

lemma fvp_c_white_smul (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (c : ℝ) (x : ℝ × ℝ) :
    fvx_whiteH p hp0 hp1 (c • x) = c • fvx_whiteH p hp0 hp1 x := by
  change fvx_white p (c • x) = c • fvx_white p x
  ext <;> simp [fvx_white] <;> ring

lemma fvp_c_white_symm_smul (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (c : ℝ) (y : ℝ × ℝ) :
    (fvx_whiteH p hp0 hp1).symm (c • y) = c • (fvx_whiteH p hp0 hp1).symm y := by
  apply (fvx_whiteH p hp0 hp1).injective
  rw [Homeomorph.apply_symm_apply, fvp_c_white_smul, Homeomorph.apply_symm_apply]

lemma fvp_c_polar_smul {t : ℝ} (ht : 0 < t) (y : ℝ × ℝ) :
    polarCoord (t • y) = (t * (polarCoord y).1, (polarCoord y).2) := by
  simp only [polarCoord_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 1
  · rw [show (t * y.1) ^ 2 + (t * y.2) ^ 2 = t ^ 2 * (y.1 ^ 2 + y.2 ^ 2) by ring,
      sqrt_mul (by positivity), sqrt_sq ht.le]
  · have : Complex.equivRealProd.symm (t • y) =
        (t : ℂ) * Complex.equivRealProd.symm y := by
      apply Complex.ext <;> simp
    rw [this, Complex.arg_real_mul _ ht]

lemma fvp_c_polarSymm_smul (t r θ : ℝ) :
    polarCoord.symm (t * r, θ) = t • polarCoord.symm (r, θ) := by
  ext <;> simp [polarCoord_symm_apply] <;> ring

lemma fvp_c_hpol_pos {ω r θ : ℝ} (hω : 0 < ω) (hr : 0 < r) (hθ : θ ∈ Ioo 0 ω) :
    0 < fva_hpol ω r θ := by
  unfold fva_hpol fva_lam
  refine mul_pos (rpow_pos_of_pos hr _) (sin_pos_of_pos_of_lt_pi (by
    have := hθ.1; positivity) ?_)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hω]
  exact mul_lt_mul_of_pos_left hθ.2 pi_pos

/-- **Brownian scaling of the killed kernel**: `q_{t/a}(r/√a, θ; s/√a, φ) = a q_t(r,θ; s,φ)`. -/
lemma fvp_c_qpol_scale (ω : ℝ) {u : ℝ} (hu : 0 < u) {t : ℝ} (ht : 0 < t) (r θ s φ : ℝ) :
    fva_qpol ω (t / u ^ 2) (u⁻¹ * r) θ (u⁻¹ * s) φ = u ^ 2 * fva_qpol ω t r θ s φ := by
  unfold fva_qpol
  have h1 : u⁻¹ * r * (u⁻¹ * s) / (t / u ^ 2) = r * s / t := by field_simp
  have h2 : -((u⁻¹ * r) ^ 2 + (u⁻¹ * s) ^ 2) / (2 * (t / u ^ 2)) = -(r ^ 2 + s ^ 2) / (2 * t) := by
    field_simp
  rw [h1, h2]
  rcases eq_or_ne ω 0 with h | h
  · simp [h]
  · rw [show 2 / (ω * (t / u ^ 2)) = u ^ 2 * (2 / (ω * t)) by field_simp]
    ring


def fvp_c_D (s : ℝ) {j : ℕ} (z : Fin (j + 1) → ℝ × ℝ) : Fin (j + 1) → ℝ × ℝ :=
  fun i => (s * (z i).1, (z i).2)

def fvp_c_rho (ω c δ : ℝ) (q : ℝ × ℝ) : ℝ :=
  c / fva_cw ω * √(1 - δ) ^ fva_lam ω * δ ^ (1 + fva_lam ω) * exp (q.1 ^ 2 / (2 * δ)) /
    fva_hpol ω q.1 q.2

lemma fvp_c_upow {u : ℝ} (hu : 0 < u) (j : ℕ) (L : ℝ) :
    (u⁻¹) ^ (j + 1) * (u⁻¹) ^ (j + 1) * (u ^ 2) ^ j * (u⁻¹) ^ L / (u ^ 2) ^ (-1 - L) = u ^ L := by
  have h1 : (u⁻¹) ^ (j + 1) = u ^ (-((j : ℝ) + 1)) := by
    rw [rpow_neg hu.le, show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      inv_pow]
  have h2 : (u ^ 2) ^ j = u ^ (2 * (j : ℝ)) := by
    rw [← pow_mul, show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  have h3 : (u⁻¹) ^ L = u ^ (-L) := by rw [inv_rpow hu.le, rpow_neg hu.le]
  have h4 : (u ^ 2) ^ (-1 - L) = u ^ (2 * (-1 - L)) := by
    rw [← rpow_two, ← rpow_mul hu.le]
  rw [h1, h2, h3, h4, ← rpow_add hu, ← rpow_add hu, ← rpow_add hu, ← rpow_sub hu]
  congr 1; ring

lemma fvp_c_mid_scale (ω : ℝ) {u : ℝ} (hu : 0 < u) {j : ℕ} (τ : Fin (j + 1) → ℝ)
    (hτ : StrictMono τ) (z : Fin (j + 1) → ℝ × ℝ) :
    fva2b_mid ω (fun i => τ i / u ^ 2) (fvp_c_D u⁻¹ z) = (u ^ 2) ^ j * fva2b_mid ω τ z := by
  have h : ∀ i : Fin j, fva_qpol ω (τ i.succ / u ^ 2 - τ i.castSucc / u ^ 2)
      (u⁻¹ * (z i.castSucc).1) (z i.castSucc).2 (u⁻¹ * (z i.succ).1) (z i.succ).2 =
      u ^ 2 * fva_qpol ω (τ i.succ - τ i.castSucc) (z i.castSucc).1 (z i.castSucc).2
        (z i.succ).1 (z i.succ).2 := fun i => by
    rw [← sub_div]; exact fvp_c_qpol_scale ω hu (sub_pos.2 (hτ Fin.castSucc_lt_succ)) _ _ _ _
  simp only [fva2b_mid, fvp_c_D, h, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **The density ratio** (eq. `ed-density`): the scaled meander density divided by the
excursion density is `ρ(z_j)`. -/
lemma fvp_c_dens_eq (ω c δ : ℝ) (hω : 0 < ω) (hδ0 : 0 < δ) (hδ1 : δ < 1) {j : ℕ}
    (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0) (hτl : τ (Fin.last j) = 1 - δ)
    (z : Fin (j + 1) → ℝ × ℝ) (hz0 : 0 ≤ (z 0).1) (hzl : 0 < (z (Fin.last j)).1)
    (hzθ : (z (Fin.last j)).2 ∈ Ioo 0 ω) :
    (√(1 - δ))⁻¹ ^ (j + 1) * fvp_mej ω c (fun i => τ i / (1 - δ)) (fvp_c_D (√(1 - δ))⁻¹ z) =
      fvx_excj ω 1 τ z * fvp_c_rho ω c δ (z (Fin.last j)) := by
  set u := √(1 - δ) with hu_def
  have hu : 0 < u := sqrt_pos.2 (by linarith)
  have hu2 : u ^ 2 = 1 - δ := sq_sqrt (by linarith)
  set L := fva_lam ω
  have hτ' : (fun i => τ i / (1 - δ)) = fun i => τ i / u ^ 2 := by rw [hu2]
  have hmid := fvp_c_mid_scale ω hu τ hτ z
  have hprod : ∏ i, (fvp_c_D u⁻¹ z i).1 = (u⁻¹) ^ (j + 1) * ∏ i, (z i).1 := by
    simp only [fvp_c_D]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hh0 : fva_hpol ω (u⁻¹ * (z 0).1) (z 0).2 = (u⁻¹) ^ L * fva_hpol ω (z 0).1 (z 0).2 := by
    unfold fva_hpol; rw [mul_rpow (by positivity) hz0]; ring
  have hex : -(u⁻¹ * (z 0).1) ^ 2 / (2 * (τ 0 / u ^ 2)) = -(z 0).1 ^ 2 / (2 * τ 0) := by
    field_simp
  have hpow : (τ 0 / u ^ 2) ^ (-1 - L) = τ 0 ^ (-1 - L) / (u ^ 2) ^ (-1 - L) :=
    div_rpow hτ0.le (by positivity) _
  have eL : (u⁻¹) ^ (j + 1) * fvp_mej ω c (fun i => τ i / (1 - δ)) (fvp_c_D u⁻¹ z) =
      c * τ 0 ^ (-1 - L) * fva_hpol ω (z 0).1 (z 0).2 * exp (-(z 0).1 ^ 2 / (2 * τ 0)) *
        fva2b_mid ω τ z * (∏ i, (z i).1) * u ^ L := by
    rw [hτ', fvp_mej, hmid, hprod]
    simp only [fvp_c_D]
    rw [hh0, hex, hpow, ← fvp_c_upow hu j L]
    ring
  have hcw : fva_cw ω ≠ 0 := by
    unfold fva_cw
    have : 0 < Gamma (L + 1) := Gamma_pos_of_pos (by unfold L fva_lam; positivity)
    positivity
  have hhl : fva_hpol ω (z (Fin.last j)).1 (z (Fin.last j)).2 ≠ 0 :=
    (fvp_c_hpol_pos hω hzl hzθ).ne'
  have hδp : δ ^ (-1 - L) * δ ^ (1 + L) = 1 := by
    rw [← rpow_add hδ0]; simp
  have hexp : exp (-(z 0).1 ^ 2 / (2 * τ 0) - (z (Fin.last j)).1 ^ 2 / (2 * (1 - τ (Fin.last j))))
      * exp ((z (Fin.last j)).1 ^ 2 / (2 * δ)) = exp (-(z 0).1 ^ 2 / (2 * τ 0)) := by
    rw [← exp_add, hτl]; congr 1; ring
  rw [eL]
  unfold fvx_excj fva2b_exc fvp_c_rho
  rw [one_rpow, hτl, show (1 : ℝ) - (1 - δ) = δ by ring] at *
  calc _ = c * τ 0 ^ (-1 - L) * fva_hpol ω (z 0).1 (z 0).2 * exp (-(z 0).1 ^ 2 / (2 * τ 0)) *
        fva2b_mid ω τ z * (∏ i, (z i).1) * u ^ L * (fva_cw ω / fva_cw ω) *
        (δ ^ (-1 - L) * δ ^ (1 + L)) *
        (fva_hpol ω (z (Fin.last j)).1 (z (Fin.last j)).2 /
          fva_hpol ω (z (Fin.last j)).1 (z (Fin.last j)).2) := by
          rw [div_self hcw, div_self hhl, hδp]; ring
    _ = _ := by
      rw [← hexp]
      ring

end FV
