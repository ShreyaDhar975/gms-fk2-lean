import FV.Open52F1

/-!
# FV §15 (`fvf_Core52`), part F2: (C-IV-b) uniform convergence of the normalized interior

Along a sequence of words whose backwards paths `W_n` converge uniformly to `w` and whose
selected intervals have normalized endpoints converging to `s < e`, the typed order counts of
the embedded interior, `M^{-1/2} (H, C)(X')_{κ(r)}` for any index function with
`|κ(r) - rM| ≤ 1`, converge uniformly on `[0,1]` to the normalized interval path
`ẑ(r) = σ_h((e-s)^{-1/2}(w(s + r(e-s)) - w(s)))` (`fvqf_unif`). Ingredients: the dictionary
`fvqf_T_emb` (C-II), the integer-time identity `fvqf_W_int`, few `F` (`F ≤ c_n`, `c_n/√n → 0`).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- The normalized interval path `ẑ(r) = σ_h((e-s)^{-1/2}(w(s + r(e-s)) - w(s)))`. -/
def fvqf_zhat (w : fvx_E 1) (s e : ℝ) (h : Bool) (r : ℝ) : ℝ × ℝ :=
  fvqc_sig h ((Real.sqrt (e - s))⁻¹ •
    (fvx_ev one_pos (s + r * (e - s)) w - fvx_ev one_pos s w))

lemma fvqf_norm_sig (h : Bool) (v : ℝ × ℝ) : ‖fvqc_sig h v‖ = ‖v‖ := by
  cases h
  · simp only [fvqc_sig, Bool.false_eq_true, ↓reduceIte, Prod.norm_def, Prod.fst_swap,
      Prod.snd_swap, max_comm]
  · simp [fvqc_sig]

lemma fvqf_norm_ev_le (x : ℝ) (f : fvx_E 1) : ‖fvx_ev one_pos x f‖ ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm f _

lemma fvqf_dist_ev_le (x : ℝ) (f g : fvx_E 1) :
    ‖fvx_ev one_pos x f - fvx_ev one_pos x g‖ ≤ dist f g := by
  rw [dist_eq_norm]
  exact ContinuousMap.norm_coe_le_norm (f - g) _

lemma fvqf_ev_unifCont (w : fvx_E 1) : UniformContinuous fun x => fvx_ev one_pos x w :=
  (CompactSpace.uniformContinuous_of_continuous w.continuous).comp
    (LipschitzWith.projIcc (zero_le_one' ℝ)).uniformContinuous

/-- **Deterministic estimate** for one word. -/
lemma fvqf_est {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hNF : ∀ k, Y X k ≠ .flex) {h : Bool} {a b : ℤ}
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2 * n) {l : ℕ}
    (hE : fvqc_emb h b X ∈ fvf_hatE (b - a).toNat l) {c : ℝ}
    (hF : ∀ k ≤ (b - a).toNat, (fvf_F (fvqc_emb h b X) k : ℝ) ≤ c)
    (w : fvx_E 1) (s e : ℝ) {k : ℕ} (hk : k ≤ (b - a).toNat) (r : ℝ) :
    ‖(Real.sqrt ((b - a).toNat : ℕ))⁻¹ • fvqb_T (fvqc_emb h b X) k - fvqf_zhat w s e h r‖ ≤
      (c + 1) / Real.sqrt ((b - a).toNat : ℕ) +
      |Real.sqrt ((2 * n : ℕ) : ℝ) / Real.sqrt ((b - a).toNat : ℕ) - (Real.sqrt (e - s))⁻¹| *
        (2 * ‖fvt_W n X‖) +
      (Real.sqrt (e - s))⁻¹ * (2 * dist (fvt_W n X) w +
        ‖fvx_ev one_pos (1 - ((b - 1 - k : ℤ) : ℝ) / (2 * n)) w -
          fvx_ev one_pos (s + r * (e - s)) w‖ +
        ‖fvx_ev one_pos (1 - ((b - 1 : ℤ) : ℝ) / (2 * n)) w - fvx_ev one_pos s w‖) := by
  set M := (b - a).toNat with hM
  have hM1 : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hM0
  have h2n : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hs2n : 0 < Real.sqrt ((2 * n : ℕ) : ℝ) := Real.sqrt_pos.2 h2n
  set W := fvt_W n X with hWdef
  set m1 : ℤ := b - 1 - k with hm1
  set m0 : ℤ := b - 1 with hm0
  have hMk : ((M : ℕ) : ℤ) = b - a := by omega
  have hDm : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * n →
      GMS.Dint X m = Real.sqrt ((2 * n : ℕ) : ℝ) • fvx_ev one_pos (1 - (m : ℝ) / (2 * n)) W := by
    intro m h0 h1
    rw [hWdef, fvqf_W_int hn hNF h0 h1, smul_smul, mul_inv_cancel₀ hs2n.ne', one_smul]
  have hD1 := hDm m1 (by omega) (by omega)
  have hD0 := hDm m0 (by omega) (by omega)
  set P := fvqc_sig h (fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) W -
    fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) W) with hP
  set Q := fvqc_sig h (fvx_ev one_pos (s + r * (e - s)) w - fvx_ev one_pos s w) with hQ
  set g := Real.sqrt ((2 * n : ℕ) : ℝ) / Real.sqrt (M : ℝ) with hg
  set g' := (Real.sqrt (e - s))⁻¹ with hg'
  have hmain : (Real.sqrt (M : ℝ))⁻¹ • fvqc_sig h (GMS.Dint X m1 - GMS.Dint X m0) = g • P := by
    rw [hD1, hD0, ← smul_sub, fvqc_sig_smul, smul_smul, hP, hg]
    congr 1; ring
  have hz : fvqf_zhat w s e h r = g' • Q := by
    rw [fvqf_zhat, fvqc_sig_smul]
  have hT := fvqf_T_emb hE hNF hk
  have e1 : (Real.sqrt (M : ℝ))⁻¹ • fvqb_T (fvqc_emb h b X) k - fvqf_zhat w s e h r =
      (Real.sqrt (M : ℝ))⁻¹ • (fvqb_T (fvqc_emb h b X) k -
        fvqc_sig h (GMS.Dint X m1 - GMS.Dint X m0)) + ((g - g') • P + g' • (P - Q)) := by
    rw [smul_sub, hmain, hz, sub_smul, smul_sub]; abel
  rw [e1]
  have hg'0 : 0 ≤ g' := inv_nonneg.2 (Real.sqrt_nonneg _)
  have b1 : ‖(Real.sqrt (M : ℝ))⁻¹ • (fvqb_T (fvqc_emb h b X) k -
      fvqc_sig h (GMS.Dint X m1 - GMS.Dint X m0))‖ ≤ (c + 1) / Real.sqrt M := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsM, inv_mul_eq_div]
    gcongr
    exact hT.trans (by linarith [hF k hk])
  have b2 : ‖(g - g') • P‖ ≤ |g - g'| * (2 * ‖W‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    rw [hP, fvqf_norm_sig]
    refine (norm_sub_le _ _).trans ?_
    linarith [fvqf_norm_ev_le (1 - (m1 : ℝ) / (2 * n)) W,
      fvqf_norm_ev_le (1 - (m0 : ℝ) / (2 * n)) W]
  have b3 : ‖g' • (P - Q)‖ ≤ g' * (2 * dist W w +
      ‖fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) w - fvx_ev one_pos (s + r * (e - s)) w‖ +
      ‖fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) w - fvx_ev one_pos s w‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hg'0]
    gcongr
    rw [hP, hQ, ← fvqc_sig_sub, fvqf_norm_sig]
    have d1 := fvqf_dist_ev_le (1 - (m1 : ℝ) / (2 * n)) W w
    have d0 := fvqf_dist_ev_le (1 - (m0 : ℝ) / (2 * n)) W w
    have : fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) W - fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) W -
        (fvx_ev one_pos (s + r * (e - s)) w - fvx_ev one_pos s w) =
        (fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) W - fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) w) +
        (fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) w - fvx_ev one_pos (s + r * (e - s)) w) -
        (fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) W - fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) w) -
        (fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) w - fvx_ev one_pos s w) := by abel
    rw [this]
    set A1 := fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) W - fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) w
    set A2 := fvx_ev one_pos (1 - (m1 : ℝ) / (2 * n)) w - fvx_ev one_pos (s + r * (e - s)) w
    set A3 := fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) W - fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) w
    set A4 := fvx_ev one_pos (1 - (m0 : ℝ) / (2 * n)) w - fvx_ev one_pos s w
    have n1 := norm_sub_le (A1 + A2 - A3) A4
    have n2 := norm_sub_le (A1 + A2) A3
    have n3 := norm_add_le A1 A2
    linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add b1 (norm_add_le _ _)
    _ ≤ _ := by linarith [b2, b3]

section Unif

variable {n : ℕ → ℕ} {a b : ℕ → ℤ} {s e : ℝ}

lemma fvqf_M_cast {a b : ℤ} (hab : a < b) : (((b - a).toNat : ℕ) : ℝ) = (b : ℝ) - a := by
  have : (((b - a).toNat : ℕ) : ℤ) = b - a := by omega
  exact_mod_cast this

lemma fvqf_inv2n (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => (1 : ℝ) / (2 * n j)) atTop (𝓝 0) := by
  have : Tendsto (fun j => (2 * (n j : ℝ))) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop two_pos
  refine this.inv_tendsto_atTop.congr fun j => ?_
  simp [one_div]

/-- `M/(2n) → e - s`. -/
lemma fvqf_lam_tendsto (hn : Tendsto n atTop atTop) (hab : ∀ j, a j < b j)
    (hs : Tendsto (fun j => 1 - (b j : ℝ) / (2 * n j)) atTop (𝓝 s))
    (he : Tendsto (fun j => 1 - ((a j : ℝ) - 1) / (2 * n j)) atTop (𝓝 e)) :
    Tendsto (fun j => (((b j - a j).toNat : ℕ) : ℝ) / (2 * n j)) atTop (𝓝 (e - s)) := by
  have h := (he.sub hs).sub (fvqf_inv2n hn)
  rw [sub_zero] at h
  refine h.congr fun j => ?_
  rw [fvqf_M_cast (hab j)]
  ring

/-- `√(2n)/√M → (e-s)^{-1/2}`. -/
lemma fvqf_g_tendsto (hn : Tendsto n atTop atTop) (hab : ∀ j, a j < b j) (hse : s < e)
    (hs : Tendsto (fun j => 1 - (b j : ℝ) / (2 * n j)) atTop (𝓝 s))
    (he : Tendsto (fun j => 1 - ((a j : ℝ) - 1) / (2 * n j)) atTop (𝓝 e)) :
    Tendsto (fun j => Real.sqrt ((2 * n j : ℕ) : ℝ) / Real.sqrt (((b j - a j).toNat : ℕ) : ℝ))
      atTop (𝓝 (Real.sqrt (e - s))⁻¹) := by
  have h1 := ((fvqf_lam_tendsto hn hab hs he).sqrt).inv₀
    (Real.sqrt_pos.2 (by linarith)).ne'
  refine h1.congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with j hj
  have h1n : (1 : ℝ) ≤ n j := by exact_mod_cast hj
  have h2n : (0 : ℝ) < 2 * n j := by linarith
  rw [Real.sqrt_div' _ h2n.le, inv_div]
  push_cast; rfl

/-- `√n/√M` is eventually bounded. -/
lemma fvqf_ratio_bdd (hn : Tendsto n atTop atTop) (hab : ∀ j, a j < b j) (hse : s < e)
    (hs : Tendsto (fun j => 1 - (b j : ℝ) / (2 * n j)) atTop (𝓝 s))
    (he : Tendsto (fun j => 1 - ((a j : ℝ) - 1) / (2 * n j)) atTop (𝓝 e)) :
    Tendsto (fun j => Real.sqrt (n j : ℝ) / Real.sqrt (((b j - a j).toNat : ℕ) : ℝ))
      atTop (𝓝 ((Real.sqrt (e - s))⁻¹ / Real.sqrt 2)) := by
  refine ((fvqf_g_tendsto hn hab hse hs he).div_const (Real.sqrt 2)).congr fun j => ?_
  have : Real.sqrt 2 ≠ 0 := by positivity
  push_cast
  rw [Real.sqrt_mul (by norm_num)]
  field_simp

/-- **(C-IV-b) Uniform convergence of the normalized interior counts.** -/
theorem fvqf_unif (hn : Tendsto n atTop atTop) {X : ℕ → Seq}
    (hNF : ∀ j k, Y (X j) k ≠ .flex) {h : Bool} (ha : ∀ j, 1 ≤ a j) (hab : ∀ j, a j < b j)
    (hb : ∀ j, b j ≤ 2 * n j) {l : ℕ → ℕ}
    (hE : ∀ j, fvqc_emb h (b j) (X j) ∈ fvf_hatE (b j - a j).toNat (l j)) {c : ℕ → ℝ}
    (hF : ∀ j, ∀ k ≤ (b j - a j).toNat, (fvf_F (fvqc_emb h (b j) (X j)) k : ℝ) ≤ c j)
    (hc : Tendsto (fun j => c j / Real.sqrt (n j)) atTop (𝓝 0)) (hse : s < e)
    (hs : Tendsto (fun j => 1 - (b j : ℝ) / (2 * n j)) atTop (𝓝 s))
    (he : Tendsto (fun j => 1 - ((a j : ℝ) - 1) / (2 * n j)) atTop (𝓝 e))
    {w : fvx_E 1} (hW : Tendsto (fun j => fvt_W (n j) (X j)) atTop (𝓝 w))
    (κ : ℕ → ℝ → ℕ)
    (hκ : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, κ j r ≤ (b j - a j).toNat ∧
      |(κ j r : ℝ) - r * (b j - a j).toNat| ≤ 1) :
    TendstoUniformlyOn (fun j r => (Real.sqrt ((b j - a j).toNat : ℕ))⁻¹ •
        fvqb_T (fvqc_emb h (b j) (X j)) (κ j r)) (fvqf_zhat w s e h) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set K := (Real.sqrt (e - s))⁻¹ with hK
  have hK0 : 0 ≤ K := inv_nonneg.2 (Real.sqrt_nonneg _)
  set ε' := ε / (16 * (K + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuous_iff.1 (fvqf_ev_unifCont w) ε' hε'0
  -- the error terms
  have hcM : Tendsto (fun j => (c j + 1) / Real.sqrt (((b j - a j).toNat : ℕ) : ℝ)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun j => c j / Real.sqrt (n j) + 1 / Real.sqrt (n j)) atTop (𝓝 0) := by
      have : Tendsto (fun j => 1 / Real.sqrt (n j : ℝ)) atTop (𝓝 0) := by
        refine (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp hn))).congr fun j => ?_
        simp [one_div]
      simpa using hc.add this
    have h2 := h1.mul (fvqf_ratio_bdd hn hab hse hs he)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have : 0 < Real.sqrt (n j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hj)
    field_simp
  have hg := fvqf_g_tendsto hn hab hse hs he
  have hA : Tendsto (fun j => 1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) atTop (𝓝 s) := by
    have := hs.add (fvqf_inv2n hn)
    rw [add_zero] at this
    refine this.congr fun j => ?_
    push_cast; ring
  have hlam := fvqf_lam_tendsto hn hab hs he
  have hev1 := hcM.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
  have hev2 : ∀ᶠ j in atTop, |Real.sqrt ((2 * n j : ℕ) : ℝ) /
      Real.sqrt (((b j - a j).toNat : ℕ) : ℝ) - K| * (2 * (‖w‖ + 1)) < ε / 4 := by
    have h0 : Tendsto (fun j => |Real.sqrt ((2 * n j : ℕ) : ℝ) /
        Real.sqrt (((b j - a j).toNat : ℕ) : ℝ) - K| * (2 * (‖w‖ + 1))) atTop (𝓝 0) := by
      have := ((hg.sub_const K).abs).mul_const (2 * (‖w‖ + 1))
      rwa [sub_self, abs_zero, zero_mul] at this
    exact h0.eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ j in atTop, dist (fvt_W (n j) (X j)) w < ε' :=
    (Metric.tendsto_nhds.1 hW) ε' hε'0
  have hev4 : ∀ᶠ j in atTop, ‖fvt_W (n j) (X j)‖ ≤ ‖w‖ + 1 := by
    filter_upwards [(Metric.tendsto_nhds.1 hW) 1 one_pos] with j hj
    have := norm_le_norm_add_norm_sub' (fvt_W (n j) (X j)) w
    rw [← dist_eq_norm] at this
    linarith
  have hev5 : ∀ᶠ j in atTop, |(1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) - s| +
      1 / (2 * n j) + |(((b j - a j).toNat : ℕ) : ℝ) / (2 * n j) - (e - s)| < δ := by
    have h0 : Tendsto (fun j => |(1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) - s| +
        1 / (2 * n j) + |(((b j - a j).toNat : ℕ) : ℝ) / (2 * n j) - (e - s)|) atTop
        (𝓝 0) := by
      have := ((hA.sub_const s).abs.add (fvqf_inv2n hn)).add ((hlam.sub_const (e - s)).abs)
      simpa using this
    exact h0.eventually (gt_mem_nhds hδ)
  filter_upwards [hev1, hev2, hev3, hev4, hev5, hn.eventually_ge_atTop 1] with
    j h1 h2 h3 h4 h5 hn1 r hr
  rw [dist_comm, dist_eq_norm]
  obtain ⟨hk, hkr⟩ := hκ j r hr
  have hest := fvqf_est hn1 (hNF j) (ha j) (hab j) (hb j) (hE j) (hF j) w s e hk r
  have hn1' : (1 : ℝ) ≤ n j := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < 2 * n j := by linarith
  -- time errors
  have ht1 : dist (1 - ((b j - 1 - (κ j r : ℕ) : ℤ) : ℝ) / (2 * n j)) (s + r * (e - s)) < δ := by
    rw [Real.dist_eq]
    have e1 : (1 - ((b j - 1 - (κ j r : ℕ) : ℤ) : ℝ) / (2 * n j)) - (s + r * (e - s)) =
        ((1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) - s) +
          ((κ j r : ℝ) - r * (((b j - a j).toNat : ℕ) : ℝ)) / (2 * n j) +
          r * ((((b j - a j).toNat : ℕ) : ℝ) / (2 * n j) - (e - s)) := by
      push_cast; field_simp; ring
    rw [e1]
    have q1 : |((κ j r : ℝ) - r * (((b j - a j).toNat : ℕ) : ℝ)) / (2 * n j)| ≤ 1 / (2 * n j) := by
      rw [abs_div, abs_of_pos hn0]
      gcongr
    have q2 : |r * ((((b j - a j).toNat : ℕ) : ℝ) / (2 * n j) - (e - s))| ≤
        |(((b j - a j).toNat : ℕ) : ℝ) / (2 * n j) - (e - s)| := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2
    have a1 := abs_add_le (((1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) - s) +
          ((κ j r : ℝ) - r * (((b j - a j).toNat : ℕ) : ℝ)) / (2 * n j))
      (r * ((((b j - a j).toNat : ℕ) : ℝ) / (2 * n j) - (e - s)))
    have a2 := abs_add_le ((1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) - s)
      (((κ j r : ℝ) - r * (((b j - a j).toNat : ℕ) : ℝ)) / (2 * n j))
    linarith
  have ht0 : dist (1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) s < δ := by
    rw [Real.dist_eq]
    have := abs_nonneg ((((b j - a j).toNat : ℕ) : ℝ) / (2 * n j) - (e - s))
    have : (0 : ℝ) ≤ 1 / (2 * (n j : ℝ)) := by positivity
    linarith
  have w1 := hUC ht1
  have w0 := hUC ht0
  rw [dist_eq_norm] at w1 w0
  have hsplit : K * (2 * dist (fvt_W (n j) (X j)) w + ε' + ε') ≤ ε / 4 := by
    have : K * (2 * dist (fvt_W (n j) (X j)) w + ε' + ε') ≤ K * (4 * ε') := by
      gcongr; linarith
    refine this.trans ?_
    rw [hε']
    have hK1 : 0 < K + 1 := by linarith
    rw [show K * (4 * (ε / (16 * (K + 1)))) = ε / 4 * (K / (K + 1)) by field_simp; ring]
    have : K / (K + 1) ≤ 1 := by rw [div_le_one hK1]; linarith
    nlinarith
  have hb2 : |Real.sqrt ((2 * n j : ℕ) : ℝ) / Real.sqrt (((b j - a j).toNat : ℕ) : ℝ) - K| *
      (2 * ‖fvt_W (n j) (X j)‖) ≤ ε / 4 := by
    refine le_trans ?_ h2.le
    gcongr
  have hb3 : K * (2 * dist (fvt_W (n j) (X j)) w +
      ‖fvx_ev one_pos (1 - ((b j - 1 - (κ j r : ℕ) : ℤ) : ℝ) / (2 * n j)) w -
          fvx_ev one_pos (s + r * (e - s)) w‖ +
      ‖fvx_ev one_pos (1 - ((b j - 1 : ℤ) : ℝ) / (2 * n j)) w - fvx_ev one_pos s w‖) ≤ ε / 4 := by
    refine le_trans ?_ hsplit
    gcongr
  have : ((n j : ℕ) : ℝ) * 2 = ((2 * n j : ℕ) : ℝ) := by push_cast; ring
  push_cast at hest hb2 hb3 ⊢
  linarith

end Unif

end FV
