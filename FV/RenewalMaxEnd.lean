import FV.RenewalMaxGerm

/-!
# The endpoint estimates: `max V > 0` and `max V > v` under `Q_{s,v}`

Deterministic small-time estimates for the explicit bridge construction `fvb_Q`, combined with
the germ lemma `fvm_germ` (Blumenthal) for the driving Brownian motions (at time `0`) and for
their time reversals at time `s` (at time `s`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV

lemma fvm_ev_small {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), f u ≤ b := by
  have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at this
  exact this.eventually (ge_mem_nhds hb)

lemma fvm_sqrt_le1 {x y z : ℝ} (hx : 1 / 2 ≤ x) :
    √(x ^ 2 + y ^ 2 + z ^ 2) ≤ x + 2 * (y ^ 2 + z ^ 2) := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg (y ^ 2 + z ^ 2)]

lemma fvm_sqrt_le2 (x y z : ℝ) : √(x ^ 2 + y ^ 2 + z ^ 2) ≤ |x| + |y| + |z| := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs x, sq_abs y, sq_abs z, abs_nonneg x, abs_nonneg y, abs_nonneg z,
    mul_nonneg (abs_nonneg x) (abs_nonneg y), mul_nonneg (abs_nonneg x) (abs_nonneg z),
    mul_nonneg (abs_nonneg y) (abs_nonneg z)]

lemma fvm_sq_bound {σ w q S u : ℝ} (hw : w ^ 2 ≤ u) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (σ * (w - q * S)) ^ 2 ≤ 2 * σ ^ 2 * u + 2 * σ ^ 2 * q * S ^ 2 := by
  have h1 : (w - q * S) ^ 2 ≤ 2 * (w ^ 2 + q ^ 2 * S ^ 2) := by
    nlinarith [sq_nonneg (w + q * S)]
  have h2 : q ^ 2 * S ^ 2 ≤ q * S ^ 2 := by
    have : q ^ 2 ≤ q := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg S)
  have h3 : (w - q * S) ^ 2 ≤ 2 * u + 2 * q * S ^ 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg σ)
  rw [mul_pow]; linarith

lemma fvm_sq_le_of_abs {w su : ℝ} (h : |w| < su) : w ^ 2 ≤ su ^ 2 :=
  (sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2).le

/-- Deterministic estimate at the initial end. -/
lemma fvm_end0_det {ρ σ c s v a S0 S1 S2 S3 : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hc : 0 < c)
    (hs : 0 < s) (ha : c * a = 3 * ρ * σ + 2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ s ∧ ∀ w0 w1 w2 w3 : ℝ, |w0| < √u → |w1| < √u → |w2| < √u →
      a * √u < w3 →
      0 < ρ * (1 - √((1 - u / s + σ * (w0 - u / s * S0)) ^ 2 + (σ * (w1 - u / s * S1)) ^ 2 +
        (σ * (w2 - u / s * S2)) ^ 2)) + ((v - ρ) * (u / s) + c * (w3 - u / s * S3)) := by
  have e1 := fvm_ev_small (f := fun u => u / s) (by fun_prop) (by simp) (by norm_num : (0:ℝ) < 1 / 8)
  have e2 := fvm_ev_small (f := fun u => σ * √u) (by fun_prop) (by simp)
    (by norm_num : (0:ℝ) < 1 / 8)
  have e3 := fvm_ev_small (f := fun u => σ * (u / s) * |S0|) (by fun_prop) (by simp)
    (by norm_num : (0:ℝ) < 1 / 8)
  have e4 := fvm_ev_small (f := fun u => (|ρ * σ * S0 + v - c * S3| / s + 8 * ρ * σ ^ 2 +
    4 * ρ * σ ^ 2 * (S1 ^ 2 + S2 ^ 2) / s) * √u) (by fun_prop) (by simp) one_pos
  filter_upwards [self_mem_nhdsWithin, e1, e2, e3, e4] with u hu h1 h2 h3 h4
  have hu : 0 < u := hu
  have hq0 : 0 < u / s := div_pos hu hs
  have hus : u ≤ s := by
    have : u / s ≤ 1 := by linarith
    rwa [div_le_one hs] at this
  refine ⟨hus, ?_⟩
  intro w0 w1 w2 w3 hw0 hw1 hw2 hw3
  generalize hq : u / s = q at *
  generalize hL : |ρ * σ * S0 + v - c * S3| = L at *
  have hsu0 : 0 < √u := Real.sqrt_pos.2 hu
  have hsu2 : √u ^ 2 = u := Real.sq_sqrt hu.le
  generalize √u = su at *
  have hw1' : w1 ^ 2 ≤ u := hsu2 ▸ fvm_sq_le_of_abs hw1
  have hw2' : w2 ^ 2 ≤ u := hsu2 ▸ fvm_sq_le_of_abs hw2
  have hS0 : -(σ * q * |S0|) ≤ σ * q * S0 := by
    have h1 := neg_abs_le S0
    have h2 : 0 ≤ σ * q := by positivity
    nlinarith
  have hS0' : σ * q * S0 ≤ σ * q * |S0| := by
    have h1 := le_abs_self S0
    have h2 : 0 ≤ σ * q := by positivity
    nlinarith
  have hw0a := abs_lt.1 hw0
  have hσw0 : -(σ * su) ≤ σ * w0 := by nlinarith
  have hx : 1 / 2 ≤ 1 - q + σ * (w0 - q * S0) := by
    have : σ * (w0 - q * S0) = σ * w0 - σ * q * S0 := by ring
    linarith
  have hR := fvm_sqrt_le1 (y := σ * (w1 - q * S1)) (z := σ * (w2 - q * S2)) hx
  have hy := fvm_sq_bound (σ := σ) (S := S1) hw1' hq0.le (by linarith)
  have hz := fvm_sq_bound (σ := σ) (S := S2) hw2' hq0.le (by linarith)
  generalize √((1 - q + σ * (w0 - q * S0)) ^ 2 + (σ * (w1 - q * S1)) ^ 2 +
    (σ * (w2 - q * S2)) ^ 2) = R at *
  generalize (σ * (w1 - q * S1)) ^ 2 = Y at *
  generalize (σ * (w2 - q * S2)) ^ 2 = Z at *
  have hρR := mul_le_mul_of_nonneg_left hR hρ.le
  have hLq : -(q * L) ≤ q * (ρ * σ * S0 + v - c * S3) := by
    have := neg_abs_le (ρ * σ * S0 + v - c * S3)
    rw [hL] at this; nlinarith
  have h2 : c * a * su < c * w3 := by have := mul_lt_mul_of_pos_left hw3 hc; linarith
  rw [ha] at h2
  have h3 : ρ * σ * w0 ≤ ρ * σ * su := by
    have : 0 ≤ ρ * σ := by positivity
    exact mul_le_mul_of_nonneg_left hw0a.2.le this
  have hYZ : 2 * ρ * (Y + Z) ≤ ρ * (8 * σ ^ 2 * u + 4 * σ ^ 2 * q * (S1 ^ 2 + S2 ^ 2)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hy hz) hρ.le
    linarith
  have hK : (L / s + 8 * ρ * σ ^ 2 + 4 * ρ * σ ^ 2 * (S1 ^ 2 + S2 ^ 2) / s) * u =
      q * L + ρ * (8 * σ ^ 2 * u + 4 * σ ^ 2 * q * (S1 ^ 2 + S2 ^ 2)) := by
    rw [← hq]; field_simp; ring
  have hKu : (L / s + 8 * ρ * σ ^ 2 + 4 * ρ * σ ^ 2 * (S1 ^ 2 + S2 ^ 2) / s) * u ≤ su := by
    have := mul_le_mul_of_nonneg_right h4 hsu0.le
    calc _ = (L / s + 8 * ρ * σ ^ 2 + 4 * ρ * σ ^ 2 * (S1 ^ 2 + S2 ^ 2) / s) * su * su := by
          rw [← hsu2]; ring
      _ ≤ 1 * su := this
      _ = su := one_mul _
  have hρσ : 0 ≤ ρ * σ * su := by positivity
  linarith

/-- Deterministic estimate at the terminal end (`t = s − u`, `w_i` the reversed increments). -/
lemma fvm_endS_det {ρ σ c s a S0 S1 S2 S3 v : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hc : 0 < c)
    (hs : 0 < s) (ha : c * a = 3 * ρ * σ + 2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), u < s ∧ ∀ w0 w1 w2 w3 : ℝ, |w0| < √u → |w1| < √u → |w2| < √u →
      a * √u < -w3 →
      v < ρ * (1 - √((1 - (1 - u / s) + σ * (-w0 + u / s * S0)) ^ 2 + (σ * (-w1 + u / s * S1)) ^ 2 +
        (σ * (-w2 + u / s * S2)) ^ 2)) + ((v - ρ) * (1 - u / s) + c * (-w3 + u / s * S3)) := by
  have e1 := fvm_ev_small (f := fun u => u / s) (by fun_prop) (by simp) (by norm_num : (0:ℝ) < 1 / 2)
  have e4 := fvm_ev_small (f := fun u => ((ρ + ρ * σ * (|S0| + |S1| + |S2|) + |v - ρ| +
    c * |S3|) / s) * √u) (by fun_prop) (by simp) one_pos
  filter_upwards [self_mem_nhdsWithin, e1, e4] with u hu h1 h4
  have hu : 0 < u := hu
  have hq0 : 0 < u / s := div_pos hu hs
  have hus : u < s := by
    have : u / s < 1 := by linarith
    rwa [div_lt_one hs] at this
  refine ⟨hus, ?_⟩
  intro w0 w1 w2 w3 hw0 hw1 hw2 hw3
  have hK : (ρ + ρ * σ * (|S0| + |S1| + |S2|) + |v - ρ| + c * |S3|) / s * u =
      u / s * (ρ + ρ * σ * (|S0| + |S1| + |S2|) + |v - ρ| + c * |S3|) := by ring
  generalize hq : u / s = q at *
  rw [show (1:ℝ) - (1 - q) = q by ring]
  generalize hM : ρ + ρ * σ * (|S0| + |S1| + |S2|) + |v - ρ| + c * |S3| = M at *
  have hsu0 : 0 < √u := Real.sqrt_pos.2 hu
  have hsu2 : √u ^ 2 = u := Real.sq_sqrt hu.le
  generalize √u = su at *
  have habs : ∀ w S : ℝ, |w| < su → |σ * (-w + q * S)| ≤ σ * su + σ * q * |S| := by
    intro w S hw
    rw [abs_mul, abs_of_pos hσ]
    have : |-w + q * S| ≤ |w| + q * |S| := by
      calc |-w + q * S| ≤ |-w| + |q * S| := abs_add_le _ _
        _ = |w| + q * |S| := by rw [abs_neg, abs_mul, abs_of_pos hq0]
    have h' := mul_le_mul_of_nonneg_left this hσ.le
    have h'' := mul_le_mul_of_nonneg_left hw.le hσ.le
    linarith
  have hx : |q + σ * (-w0 + q * S0)| ≤ q + (σ * su + σ * q * |S0|) := by
    calc |q + σ * (-w0 + q * S0)| ≤ |q| + |σ * (-w0 + q * S0)| := abs_add_le _ _
      _ ≤ q + (σ * su + σ * q * |S0|) := by rw [abs_of_pos hq0]; linarith [habs w0 S0 hw0]
  have hy := habs w1 S1 hw1
  have hz := habs w2 S2 hw2
  have hR := fvm_sqrt_le2 (q + σ * (-w0 + q * S0)) (σ * (-w1 + q * S1)) (σ * (-w2 + q * S2))
  generalize √((q + σ * (-w0 + q * S0)) ^ 2 + (σ * (-w1 + q * S1)) ^ 2 +
    (σ * (-w2 + q * S2)) ^ 2) = R at *
  have hRb : ρ * R ≤ ρ * (q + 3 * σ * su + σ * q * (|S0| + |S1| + |S2|)) := by
    apply mul_le_mul_of_nonneg_left _ hρ.le; linarith
  have hvr : -(q * |v - ρ|) ≤ -((v - ρ) * q) := by
    have h1 := le_abs_self (v - ρ)
    nlinarith
  have hS3 : -(c * q * |S3|) ≤ c * (q * S3) := by
    have h1 := neg_abs_le S3
    have h2 : 0 ≤ c * q := by positivity
    nlinarith
  have hw3' : c * a * su < c * -w3 := by have := mul_lt_mul_of_pos_left hw3 hc; linarith
  rw [ha] at hw3'
  have hKu' : M / s * u ≤ su := by
    have := mul_le_mul_of_nonneg_right h4 hsu0.le
    calc _ = M / s * su * su := by rw [← hsu2]; ring
      _ ≤ 1 * su := this
      _ = su := one_mul _
  have hqM : q * M = ρ * q + ρ * σ * q * (|S0| + |S1| + |S2|) + q * |v - ρ| + c * q * |S3| := by
    rw [← hM]; ring
  have : 0 ≤ ρ * σ * su := by positivity
  linarith

section Prob

open GMS GMS.FK2

variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

lemma fvm_tendsto_q : Tendsto (fun n => (fvm_q n : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨fvm_q_tendsto, Eventually.of_forall fun n => fvm_q_pos n⟩

lemma fvm_le_maxV {s : ℝ} {f : ℝ → ℝ × ℝ} (hf : Continuous f) {u : ℝ} (hu : u ∈ Icc 0 s) :
    (f u).2 ≤ fvb_maxV s f :=
  le_csSup ((isCompact_Icc.image (continuous_snd.comp hf)).bddAbove) ⟨u, hu, rfl⟩

/-- `max V > 0` a.s. under `Q_{s,v}` (the initial end). -/
theorem fvm_ae_pos (hBlu : Imported.Blumenthal01Fin4) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) {s : ℝ} (hs : 0 < s) (v : ℝ) :
    ∀ᵐ ω ∂P₂, ∃ u ∈ Icc 0 s, 0 < (fvb_Q p W s v ω u).2 := by
  have hρ := cJL_pos hp0 hp1
  have hσ : 0 < √(sig2 p) := Real.sqrt_pos.2 (sig2_pos hp0 hp1)
  have hc : 0 < √(sigt2 p) := Real.sqrt_pos.2 (sigt2_pos hp0 hp1)
  set a := (3 * cJL p * √(sig2 p) + 2) / √(sigt2 p)
  have ha : √(sigt2 p) * a = 3 * cJL p * √(sig2 p) + 2 := by
    simp only [a]; field_simp
  filter_upwards [fvm_germ hBlu W hW hWind a] with ω hω
  have hdet := fvm_end0_det (v := v) (S0 := W 0 s.toNNReal ω) (S1 := W 1 s.toNNReal ω)
    (S2 := W 2 s.toNNReal ω) (S3 := W 3 s.toNNReal ω) hρ hσ hc hs ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (fvm_tendsto_q.eventually hdet)
  obtain ⟨n, hn, hc1, hc2⟩ := hω N
  obtain ⟨hus, hineq⟩ := hN n hn
  set u : ℝ := (fvm_q n : ℝ)
  have hu0 := fvm_q_pos n
  refine ⟨u, ⟨hu0.le, hus⟩, ?_⟩
  have hcl : fvb_cl s u = u := fvb_cl_of_mem ⟨hu0.le, hus⟩
  have := hineq (W 0 u.toNNReal ω) (W 1 u.toNNReal ω) (W 2 u.toNNReal ω) (W 3 u.toNNReal ω)
    (hc1 0) (hc1 1) (hc1 2) hc2
  simpa only [fvb_Q, fvb_R, fvb_br, hcl] using this

/-- Reversed driving motions, the last one negated. -/
def fvm_W2 (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (s : ℝ≥0) (i : Fin 4) (t : ℝ≥0) (ω : Ω₂) : ℝ :=
  if i = 3 then -fvm_rev (W i) s t ω else fvm_rev (W i) s t ω

lemma fvm_W2_brownian (hW : ∀ i, IsBrownianReal (W i) P₂) (s : ℝ≥0) (i : Fin 4) :
    IsBrownianReal (fvm_W2 W s i) P₂ := by
  by_cases h : i = 3
  · subst h
    have e : fvm_W2 W s 3 = -fvm_rev (W 3) s := by funext t ω; simp [fvm_W2]
    rw [e]; exact (fvm_rev_isBrownian (hW 3) s).neg
  · have e : fvm_W2 W s i = fvm_rev (W i) s := by funext t ω; simp [fvm_W2, h]
    rw [e]; exact fvm_rev_isBrownian (hW i) s

lemma fvm_W2_indep (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) (s : ℝ≥0) :
    iIndepFun (fun i ω => fun t => fvm_W2 W s i t ω) P₂ := by
  have := hWind.comp (fun i (f : ℝ≥0 → ℝ) => fun t =>
      if i = 3 then -(f (max t s) - f (s - t)) else f (max t s) - f (s - t))
    (fun i => by by_cases h : i = 3 <;> simp only [h, ite_true, ite_false] <;> fun_prop)
  exact this

/-- `max V > v` a.s. under `Q_{s,v}` (the terminal end, via time reversal at `s`). -/
theorem fvm_ae_gt_end (hBlu : Imported.Blumenthal01Fin4) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) {s : ℝ} (hs : 0 < s) (v : ℝ) :
    ∀ᵐ ω ∂P₂, ∃ u ∈ Icc 0 s, v < (fvb_Q p W s v ω u).2 := by
  have hρ := cJL_pos hp0 hp1
  have hσ : 0 < √(sig2 p) := Real.sqrt_pos.2 (sig2_pos hp0 hp1)
  have hc : 0 < √(sigt2 p) := Real.sqrt_pos.2 (sigt2_pos hp0 hp1)
  set a := (3 * cJL p * √(sig2 p) + 2) / √(sigt2 p)
  have ha : √(sigt2 p) * a = 3 * cJL p * √(sig2 p) + 2 := by
    simp only [a]; field_simp
  filter_upwards [fvm_germ hBlu (fvm_W2 W s.toNNReal) (fvm_W2_brownian hW _)
    (fvm_W2_indep hWind _) a] with ω hω
  have hdet := fvm_endS_det (v := v) (S0 := W 0 s.toNNReal ω) (S1 := W 1 s.toNNReal ω)
    (S2 := W 2 s.toNNReal ω) (S3 := W 3 s.toNNReal ω) hρ hσ hc hs ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (fvm_tendsto_q.eventually hdet)
  obtain ⟨n, hn, hc1, hc2⟩ := hω N
  obtain ⟨hus, hineq⟩ := hN n hn
  set u : ℝ := (fvm_q n : ℝ)
  have hu0 := fvm_q_pos n
  refine ⟨s - u, ⟨by linarith, by linarith⟩, ?_⟩
  have hcl : fvb_cl s (s - u) = s - u := fvb_cl_of_mem ⟨by linarith, by linarith⟩
  have hmax : max u.toNNReal s.toNNReal = s.toNNReal :=
    max_eq_right (Real.toNNReal_le_toNNReal hus.le)
  have hsub : s.toNNReal - u.toNNReal = (s - u).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hus.le), Real.coe_toNNReal _ hs.le,
      Real.coe_toNNReal _ hu0.le, Real.coe_toNNReal _ (by linarith)]
  set w : Fin 4 → ℝ := fun i => W i s.toNNReal ω - W i (s - u).toNNReal ω
  have hw : ∀ i, fvm_rev (W i) s.toNNReal u.toNNReal ω = w i := by
    intro i; simp only [fvm_rev, hmax, hsub, w]
  have hbr : ∀ i, fvb_br (W i) s ω (s - u) = -w i + u / s * W i s.toNNReal ω := by
    intro i; simp only [fvb_br, hcl, w]; field_simp; ring
  have hq : fvb_cl s (s - u) / s = 1 - u / s := by rw [hcl]; field_simp
  have h0 := hc1 0
  have h1 := hc1 1
  have h2 := hc1 2
  simp only [fvm_W2, Fin.isValue] at h0 h1 h2 hc2
  simp only [Fin.castSucc_zero, show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl] at h0 h1 h2
  simp only [show ((0 : Fin 4) = 3) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
    show ((2 : Fin 4) = 3) = False by decide, ite_false, ite_true, hw] at h0 h1 h2 hc2
  have := hineq (w 0) (w 1) (w 2) (w 3) h0 h1 h2 hc2
  simpa only [fvb_Q, fvb_R, hbr, hq] using this

/-- **`max V > max(0, v)` a.s. under `Q_{s,v}`.** -/
theorem fvm_maxV_gt (hBlu : Imported.Blumenthal01Fin4) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂) {s : ℝ} (hs : 0 < s) (v : ℝ) :
    ∀ᵐ ω ∂P₂, max 0 v < fvb_maxV s (fvb_Q p W s v ω) := by
  filter_upwards [fvm_ae_pos hBlu hp0 hp1 hW hWind hs v, fvm_ae_gt_end hBlu hp0 hp1 hW hWind hs v,
    fvb_ae_good hW] with ω h1 h2 hg
  have hc := fvb_Q_cont p hg hs.ne' v
  obtain ⟨u1, hu1, hv1⟩ := h1
  obtain ⟨u2, hu2, hv2⟩ := h2
  exact max_lt (hv1.trans_le (fvm_le_maxV hc hu1)) (hv2.trans_le (fvm_le_maxV hc hu2))

end Prob

end FV
