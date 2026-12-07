import Mathlib

/-!
# FV §2, Lemma `lem:bi-corner`: the killed heat kernel of a wedge at its vertex

Wedge `W = {(r cos θ, r sin θ) : r > 0, 0 < θ < ω}` with `π/2 < ω < π`, `λ = π/ω`,
`h(r,θ) = r^λ sin(λθ)`, `c_ω = 2^{1-λ}/(ω Γ(λ+1))`.

The killed heat kernel is *defined* here by its Dirichlet eigenfunction series
(eq. `eq:bi-kernel-series`); that this series is the transition density of planar Brownian
motion killed on leaving `W` is the classical fact `FV.Imported.WedgeKernelSeries`
(see `FV/Brownian.lean`). Everything in this file is real analysis about the series.
-/

open Real

noncomputable section

namespace FV

/-- `λ = π/ω`. -/
def fva_lam (ω : ℝ) : ℝ := π / ω

/-- The modified Bessel function `I_a(z) = ∑_j (z/2)^{a+2j} / (j! Γ(a+j+1))` (for `z ≥ 0`). -/
def fva_besselI (a z : ℝ) : ℝ :=
  ∑' j : ℕ, (z / 2) ^ (a + 2 * j) / ((j.factorial : ℝ) * Gamma (a + j + 1))

/-- The killed heat kernel of `W` in polar coordinates, `x = (r,θ)`, `y = (s,φ)`
(eq. `eq:bi-kernel-series`):
`q_t(x,y) = (2/(ωt)) e^{-(r²+s²)/(2t)} ∑_{k≥1} I_{kλ}(rs/t) sin(kλθ) sin(kλφ)`. -/
def fva_qpol (ω t r θ s φ : ℝ) : ℝ :=
  2 / (ω * t) * exp (-(r ^ 2 + s ^ 2) / (2 * t)) *
    ∑' k : ℕ, fva_besselI ((k + 1) * fva_lam ω) (r * s / t) *
      sin ((k + 1) * fva_lam ω * θ) * sin ((k + 1) * fva_lam ω * φ)

/-- `c_ω = 2^{1-λ}/(ω Γ(λ+1))`. -/
def fva_cw (ω : ℝ) : ℝ := 2 ^ (1 - fva_lam ω) / (ω * Gamma (fva_lam ω + 1))

/-- `h(r,θ) = r^λ sin(λθ)`. -/
def fva_hpol (ω r θ : ℝ) : ℝ := r ^ fva_lam ω * sin (fva_lam ω * θ)

/-- The leading term `c_ω t^{-1-λ} e^{-(r²+s²)/(2t)} h(x) h(y)` of Lemma `lem:bi-corner`. -/
def fva_qlead (ω t r θ s φ : ℝ) : ℝ :=
  fva_cw ω * t ^ (-1 - fva_lam ω) * exp (-(r ^ 2 + s ^ 2) / (2 * t)) *
    fva_hpol ω r θ * fva_hpol ω s φ

lemma fva_abs_sin_nat_mul_le (x : ℝ) (hx : 0 ≤ sin x) (k : ℕ) :
    |sin (k * x)| ≤ k * sin x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : sin (((k + 1 : ℕ) : ℝ) * x) = sin (k * x) * cos x + cos (k * x) * sin x := by
      rw [← sin_add]; congr 1; push_cast; ring
    rw [h]
    calc |sin (k * x) * cos x + cos (k * x) * sin x|
        ≤ |sin (k * x) * cos x| + |cos (k * x) * sin x| := abs_add_le _ _
      _ ≤ k * sin x + sin x := by
        gcongr
        · rw [abs_mul]
          calc |sin (↑k * x)| * |cos x| ≤ |sin (↑k * x)| * 1 := by
                gcongr; exact abs_cos_le_one x
            _ ≤ k * sin x := by rw [mul_one]; exact ih
        · rw [abs_mul, abs_of_nonneg hx]
          calc |cos (↑k * x)| * sin x ≤ 1 * sin x := by
                gcongr; exact abs_cos_le_one _
            _ = sin x := one_mul _
      _ = ((k + 1 : ℕ) : ℝ) * sin x := by push_cast; ring

lemma fva_gamma_le (a : ℝ) (ha : 1 ≤ a) (j : ℕ) :
    1 ≤ Gamma (a + 1) ∧ Gamma (a + 1) ≤ (j.factorial : ℝ) * Gamma (a + j + 1) := by
  have h2 : (2:ℝ) ∈ Set.Ici 2 := Set.mem_Ici.mpr le_rfl
  have ha1 : a + 1 ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by linarith)
  have haj : a + j + 1 ∈ Set.Ici (2:ℝ) := Set.mem_Ici.mpr (by have := j.cast_nonneg (α := ℝ); linarith)
  refine ⟨?_, ?_⟩
  · calc (1:ℝ) = Gamma 2 := Real.Gamma_two.symm
      _ ≤ Gamma (a + 1) := Real.Gamma_strictMonoOn_Ici.monotoneOn h2 ha1 (by linarith)
  · have hmono : Gamma (a + 1) ≤ Gamma (a + j + 1) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn ha1 haj (by have := j.cast_nonneg (α := ℝ); linarith)
    have hpos : 0 < Gamma (a + j + 1) := Real.Gamma_pos_of_pos (by have := j.cast_nonneg (α := ℝ); linarith)
    have hf : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
    calc Gamma (a + 1) ≤ Gamma (a + j + 1) := hmono
      _ ≤ (j.factorial : ℝ) * Gamma (a + j + 1) := le_mul_of_one_le_left hpos.le hf

lemma fva_rpow_split (z a : ℝ) (hz : 0 < z) (j : ℕ) :
    (z / 2) ^ (a + 2 * (j:ℝ)) = (z / 2) ^ a * ((z / 2) ^ 2) ^ j := by
  have hz2 : 0 < z / 2 := by positivity
  rw [Real.rpow_add hz2, Real.rpow_mul hz2.le, Real.rpow_natCast, Real.rpow_two]

lemma fva_besselI_bounds (a z : ℝ) (ha : 1 ≤ a) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ fva_besselI a z - (z / 2) ^ a / Gamma (a + 1) ∧
    fva_besselI a z - (z / 2) ^ a / Gamma (a + 1) ≤
      4 / 3 * ((z / 2) ^ a / Gamma (a + 1)) * (z / 2) ^ 2 := by
  set B := (z / 2) ^ a / Gamma (a + 1) with hB
  set q := (z / 2) ^ 2 with hq
  have hG := fva_gamma_le a ha
  have hGpos : 0 < Gamma (a + 1) := by linarith [(hG 0).1]
  have hB0 : 0 ≤ B := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 4 := by
    rw [hq]; have : z / 2 ≤ 1 / 2 := by linarith
    calc (z/2)^2 ≤ (1/2)^2 := by gcongr
      _ = 1/4 := by norm_num
  set f : ℕ → ℝ := fun j => (z / 2) ^ (a + 2 * j) / ((j.factorial : ℝ) * Gamma (a + j + 1)) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    simp only [hf]
    have : 0 < Gamma (a + j + 1) := Real.Gamma_pos_of_pos (by have := j.cast_nonneg (α := ℝ); linarith)
    positivity
  have hfle : ∀ j, f j ≤ B * q ^ j := fun j => by
    simp only [hf, hB]
    rw [fva_rpow_split z a hz j, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) hGpos (hG j).2
  have hgeo : Summable (fun j : ℕ => B * q ^ j) :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left B
  have hsum : Summable f := Summable.of_nonneg_of_le hf0 hfle hgeo
  have hI : fva_besselI a z = f 0 + ∑' j, f (j + 1) := hsum.tsum_eq_zero_add
  have hf00 : f 0 = B := by simp [hf, hB]
  have hsum1 : Summable (fun j => f (j + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hle1 : ∀ j, f (j + 1) ≤ B * q * (1 / 4) ^ j := fun j => by
    calc f (j + 1) ≤ B * q ^ (j + 1) := hfle _
      _ = B * q * q ^ j := by ring
      _ ≤ B * q * (1 / 4) ^ j := by gcongr
  have hgeo2 : Summable (fun j : ℕ => B * q * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail : ∑' j, f (j + 1) ≤ B * q * (4 / 3) := by
    calc ∑' j, f (j + 1) ≤ ∑' j : ℕ, B * q * (1 / 4 : ℝ) ^ j :=
          Summable.tsum_le_tsum hle1 hsum1 hgeo2
      _ = B * q * (4 / 3) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have htail0 : 0 ≤ ∑' j, f (j + 1) := tsum_nonneg (fun j => hf0 _)
  have hI' : fva_besselI a z = B + ∑' j, f (j + 1) := by rw [hI, hf00]
  constructor
  · rw [hI']; linarith
  · rw [hI']; linarith

lemma fva_besselI_le (a z : ℝ) (ha : 1 ≤ a) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ fva_besselI a z ∧ fva_besselI a z ≤ 2 * (z / 2) ^ a := by
  obtain ⟨h1, h2⟩ := fva_besselI_bounds a z ha hz hz1
  have hG := (fva_gamma_le a ha 0).1
  have hGpos : 0 < Gamma (a + 1) := by linarith
  have hp : 0 ≤ (z / 2) ^ a := by positivity
  have hB : (z / 2) ^ a / Gamma (a + 1) ≤ (z / 2) ^ a := div_le_self hp hG
  have hB0 : 0 ≤ (z / 2) ^ a / Gamma (a + 1) := by positivity
  have hq1 : (z / 2) ^ 2 ≤ 1 / 4 := by
    have : z / 2 ≤ 1 / 2 := by linarith
    calc (z/2)^2 ≤ (1/2)^2 := by gcongr
      _ = 1/4 := by norm_num
  have := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ 4 / 3 * ((z / 2) ^ a / Gamma (a + 1)))
  constructor <;> nlinarith

lemma fva_term_bound (L z u v : ℝ) (hL : 1 ≤ L) (hz : 0 < z) (hz1 : z ≤ 1)
    (hu : 0 ≤ sin u) (hv : 0 ≤ sin v) (m : ℕ) (hm : 1 ≤ m) :
    |fva_besselI (m * L) z * sin (m * u) * sin (m * v)| ≤
      2 * ((z / 2) ^ L) ^ m * (m : ℝ) ^ 2 * (sin u * sin v) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 1 ≤ (m:ℝ) * L := by nlinarith
  obtain ⟨h0, h1⟩ := fva_besselI_le _ z ha hz hz1
  have hpow : (z / 2) ^ ((m:ℝ) * L) = ((z / 2) ^ L) ^ m := by
    rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hpow] at h1
  rw [abs_mul, abs_mul, abs_of_nonneg h0]
  have s1 := fva_abs_sin_nat_mul_le u hu m
  have s2 := fva_abs_sin_nat_mul_le v hv m
  calc fva_besselI (m * L) z * |sin (m * u)| * |sin (m * v)|
      ≤ (2 * ((z / 2) ^ L) ^ m) * (m * sin u) * (m * sin v) := by gcongr
    _ = _ := by ring

/-- **Lemma `lem:bi-corner`** (the killed heat kernel at the vertex). There are `C, δ > 0` such
that for all `t > 0`, radii `r, s > 0` and angles `θ, φ ∈ (0, ω)` with `rs/t ≤ δ`,
`|q_t(x,y) − c_ω t^{-1-λ} e^{-(r²+s²)/(2t)} h(x) h(y)| ≤ C (rs/t)^{min(2,λ)} · (that leading term)`.
This is the paper's `q = lead · (1 + O((|x||y|/t)^{min(2,λ)}))`, uniformly in the angles. -/
theorem fva_bi_corner (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t r s θ φ : ℝ, 0 < t → 0 < r → 0 < s →
      θ ∈ Set.Ioo 0 ω → φ ∈ Set.Ioo 0 ω → r * s / t ≤ δ →
      |fva_qpol ω t r θ s φ - fva_qlead ω t r θ s φ| ≤
        C * (r * s / t) ^ min 2 (fva_lam ω) * fva_qlead ω t r θ s φ := by
  set L := fva_lam ω with hLdef
  have hω0 : 0 < ω := by linarith [pi_pos]
  have hL1 : 1 < L := by rw [hLdef, fva_lam, lt_div_iff₀ hω0]; linarith
  have hL2 : L < 2 := by rw [hLdef, fva_lam, div_lt_iff₀ hω0]; linarith
  have hLω : L * ω = π := by rw [hLdef, fva_lam]; field_simp
  have hmin : min 2 L = L := min_eq_right hL2.le
  set g : ℕ → ℝ := fun n => ((n:ℝ) + 2) ^ 2 * (1 / 2) ^ n with hg
  have hgs : Summable g := by
    have h := (summable_nat_add_iff 2).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1/2:ℝ)) (by norm_num))
    have := h.mul_left 4
    refine this.congr (fun n => ?_)
    simp only [hg]; push_cast; ring
  set K := ∑' n, g n with hK
  have hK0 : 0 ≤ K := tsum_nonneg (fun n => by simp only [hg]; positivity)
  have hGL : 0 < Gamma (L + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨4/3 + 2 * K * Gamma (L + 1), 1, by positivity, one_pos, ?_⟩
  intro t r s θ φ ht hr hs hθ hφ hz1
  rw [hmin]
  have hlead : fva_qlead ω t r θ s φ = 2 / (ω * t) * exp (-(r ^ 2 + s ^ 2) / (2 * t)) *
      ((r * s / t / 2) ^ L / Gamma (L + 1)) * (sin (L * θ) * sin (L * φ)) := by
    simp only [fva_qlead, fva_cw, fva_hpol]
    rw [← hLdef]
    rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (by positivity) ht.le,
      Real.mul_rpow hr.le hs.le, show (-1 - L) = -(1 + L) by ring, Real.rpow_neg ht.le,
      Real.rpow_add ht, Real.rpow_one, Real.rpow_sub two_pos, Real.rpow_one]
    have : 0 < t ^ L := by positivity
    have : 0 < (2:ℝ) ^ L := by positivity
    field_simp
  set z := r * s / t with hz
  have hz0 : 0 < z := by positivity
  set u := L * θ with hu_def
  set v := L * φ with hv_def
  have hu : 0 < sin u := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hθ.1)
    (by rw [← hLω]; exact mul_lt_mul_of_pos_left hθ.2 (by linarith))
  have hv : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hφ.1)
    (by rw [← hLω]; exact mul_lt_mul_of_pos_left hφ.2 (by linarith))
  set P := sin u * sin v with hP_def
  set A := 2 / (ω * t) * exp (-(r ^ 2 + s ^ 2) / (2 * t)) with hA_def
  set B := (z / 2) ^ L / Gamma (L + 1) with hB_def
  set w := (z / 2) ^ L with hw_def
  set T : ℕ → ℝ := fun k => fva_besselI ((k + 1) * L) z * sin ((k + 1) * L * θ) *
    sin ((k + 1) * L * φ) with hT_def
  have hq : fva_qpol ω t r θ s φ = A * ∑' k, T k := rfl
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 2 := by
    calc w ≤ (z / 2) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hL1.le
      _ ≤ 1 / 2 := by rw [Real.rpow_one]; linarith
  have hT1 : ∀ n : ℕ, |T (n + 1)| ≤ 2 * P * w ^ 2 * g n := fun n => by
    have e1 : (((n + 1 : ℕ) : ℝ) + 1) * L = ((n + 2 : ℕ) : ℝ) * L := by push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℝ) * L * θ = ((n + 2 : ℕ) : ℝ) * u := by
      rw [hu_def]; ring
    have e3 : ((n + 2 : ℕ) : ℝ) * L * φ = ((n + 2 : ℕ) : ℝ) * v := by
      rw [hv_def]; ring
    have hb := fva_term_bound L z u v hL1.le hz0 hz1 hu.le hv.le (n + 2) (by omega)
    dsimp only [T]
    rw [e1, e2, e3]
    refine hb.trans ?_
    calc 2 * w ^ (n + 2) * (((n + 2 : ℕ) : ℝ)) ^ 2 * (sin u * sin v)
        = 2 * P * w ^ 2 * (((n:ℝ) + 2) ^ 2 * w ^ n) := by push_cast; ring
      _ ≤ 2 * P * w ^ 2 * (((n:ℝ) + 2) ^ 2 * (1 / 2) ^ n) := by gcongr
  have hgs' : Summable (fun n => 2 * P * w ^ 2 * g n) := hgs.mul_left _
  have hTs1 : Summable (fun n => T (n + 1)) :=
    Summable.of_norm_bounded hgs' (fun n => by rw [Real.norm_eq_abs]; exact hT1 n)
  have hTs : Summable T := (summable_nat_add_iff 1).mp hTs1
  have hS : ∑' k, T k = T 0 + ∑' n, T (n + 1) := hTs.tsum_eq_zero_add
  have hT0 : T 0 = fva_besselI L z * P := by
    simp only [T, P, u, v, Nat.cast_zero, zero_add, one_mul]; ring
  set R := ∑' n, T (n + 1) with hR_def
  have hR : |R| ≤ 2 * P * w ^ 2 * K := by
    have hn : Summable (fun n => ‖T (n + 1)‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _)
        (fun n => by rw [Real.norm_eq_abs]; exact hT1 n) hgs'
    calc |R| = ‖R‖ := (Real.norm_eq_abs R).symm
      _ ≤ ∑' n, ‖T (n + 1)‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' n, 2 * P * w ^ 2 * g n :=
          Summable.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact hT1 n) hn hgs'
      _ = 2 * P * w ^ 2 * K := by rw [tsum_mul_left]
  obtain ⟨hb1, hb2⟩ := fva_besselI_bounds L z hL1.le hz0 hz1
  have hA : 0 < A := by positivity
  have hP : 0 < P := mul_pos hu hv
  have hB0 : 0 ≤ B := by positivity
  have hzL : 0 ≤ z ^ L := by positivity
  have hzz : (z / 2) ^ 2 ≤ z ^ L := by
    calc (z / 2) ^ 2 ≤ z ^ 2 := by gcongr; linarith
      _ = z ^ (2:ℝ) := (Real.rpow_two z).symm
      _ ≤ z ^ L := Real.rpow_le_rpow_of_exponent_ge hz0 hz1 hL2.le
  have hwz : w ≤ z ^ L := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hwB : w = Gamma (L + 1) * B := by rw [hB_def]; field_simp
  have hdiff : fva_qpol ω t r θ s φ - fva_qlead ω t r θ s φ =
      A * ((fva_besselI L z - B) * P + R) := by
    rw [hq, hS, hT0, hlead]; ring
  rw [hdiff, abs_mul, abs_of_pos hA, hlead]
  have e1 : |(fva_besselI L z - B) * P| ≤ 4 / 3 * B * (z / 2) ^ 2 * P := by
    rw [abs_mul, abs_of_nonneg hb1, abs_of_pos hP]; gcongr
  have e2 : 4 / 3 * B * (z / 2) ^ 2 * P ≤ 4 / 3 * B * z ^ L * P := by gcongr
  have e3 : 2 * P * w ^ 2 * K ≤ 2 * K * Gamma (L + 1) * z ^ L * B * P := by
    have : w ^ 2 ≤ Gamma (L + 1) * B * z ^ L := by
      rw [sq]
      calc w * w ≤ w * z ^ L := by gcongr
        _ = Gamma (L + 1) * B * z ^ L := by rw [hwB]
    calc 2 * P * w ^ 2 * K ≤ 2 * P * (Gamma (L + 1) * B * z ^ L) * K := by gcongr
      _ = _ := by ring
  have h1 : |(fva_besselI L z - B) * P + R| ≤ (4 / 3 + 2 * K * Gamma (L + 1)) * z ^ L * B * P := by
    calc _ ≤ |(fva_besselI L z - B) * P| + |R| := abs_add_le _ _
      _ ≤ 4 / 3 * B * z ^ L * P + 2 * K * Gamma (L + 1) * z ^ L * B * P := by linarith
      _ = _ := by ring
  calc A * |(fva_besselI L z - B) * P + R|
      ≤ A * ((4 / 3 + 2 * K * Gamma (L + 1)) * z ^ L * B * P) := by gcongr
    _ = _ := by ring

end FV
