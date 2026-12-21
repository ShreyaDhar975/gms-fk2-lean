import FV.Open52B11

/-!
# FV §14–15 (`fvqb_CAT`), part 12: convergence of the integrands

`fvqb_integrand_tendsto`: along a sequence of words satisfying `fvqb_DH` (and the prefix condition
on `σ`), for a limit path with the non-degeneracy properties `N1`–`N5`,
`Φ(θ_n, wint P2_n) K̂_n → Φ(θ₀, wint f) wt(f)` and `osc_n K̂_n → 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_norm_le_of {a b : ℝ × ℝ} {δ : ℝ} (h1 : |a.1 - b.1| ≤ δ) (h2 : |a.2 - b.2| ≤ δ) :
    ‖a - b‖ ≤ δ := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨h1, h2⟩

/-- The frozen interpolated typed path is uniformly close to the frozen limit path. -/
lemma fvqb_P2_close {N : ℕ} (hN : 0 < N) {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) {X : Seq}
    {f : PathL} {δ : ℝ}
    (happ : ∀ j, fvq_j0 N t ≤ j → j ≤ fvf_m N t + 1 → ∀ r ∈ Icc (1 - t) t,
      |(j : ℝ) / N - r| ≤ 1 / N → ‖(Real.sqrt N)⁻¹ • fvqb_T X j - f r‖ ≤ δ) (r : ℝ) :
    dist (fvqb_wint t (fvqb_P2 N t X) r) (fvqb_wint t f r) ≤ δ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [fvqb_wint_apply]
  set r' := max (1 - t) (min r t) with hr'def
  have hr' : r' ∈ Icc (1 - t) t := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  set x := (N : ℝ) * r' with hxdef
  have hx0 : 0 ≤ x := by have := hr'.1; positivity
  have hxm : x < (fvf_m N t + 1 : ℕ) := by
    push_cast
    have := Nat.lt_floor_add_one (t * N)
    have : x ≤ t * N := by simp only [hxdef]; nlinarith [hr'.2]
    unfold fvf_m; linarith
  have hfl : ⌊x⌋₊ < fvf_m N t + 1 := (Nat.floor_lt hx0).2 hxm
  simp only [fvqb_P2, ContinuousMap.coe_mk]
  rw [fvb_sum_formula (fvqb_T X) (fvqb_T_zero X) hx0, min_eq_left hfl.le, if_pos hfl]
  set k := ⌊x⌋₊
  set c := fvb_clamp (x - k)
  have hc0 := fvb_clamp_nonneg (x - k)
  have hc1 := fvb_clamp_le_one (x - k)
  have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hk2 : x < k + 1 := Nat.lt_floor_add_one x
  have hj0 : fvq_j0 N t ≤ k := Nat.floor_mono (by nlinarith [hr'.1])
  have hkr : |(k : ℝ) / N - r'| ≤ 1 / N := by
    have e : (k : ℝ) / N - r' = ((k : ℝ) - x) / N := by simp only [hxdef]; field_simp
    rw [e, abs_div, abs_of_pos hN0]
    apply div_le_div_of_nonneg_right _ hN0.le
    rw [abs_le]; constructor <;> linarith
  have hkr' : |((k + 1 : ℕ) : ℝ) / N - r'| ≤ 1 / N := by
    have e : ((k + 1 : ℕ) : ℝ) / N - r' = ((k : ℝ) + 1 - x) / N := by
      simp only [hxdef]; push_cast; field_simp
    rw [e, abs_div, abs_of_pos hN0]
    apply div_le_div_of_nonneg_right _ hN0.le
    rw [abs_le]; constructor <;> linarith
  have a1 := happ k hj0 (by omega) r' hr' hkr
  have a2 := happ (k + 1) (by omega) (by omega) r' hr' hkr'
  rw [dist_eq_norm]
  have e : (Real.sqrt N)⁻¹ • (fvqb_T X k + c • (fvqb_T X (k + 1) - fvqb_T X k)) - f r' =
      (1 - c) • ((Real.sqrt N)⁻¹ • fvqb_T X k - f r') +
        c • ((Real.sqrt N)⁻¹ • fvqb_T X (k + 1) - f r') := by
    simp only [smul_sub, smul_add, sub_smul, one_smul, smul_comm c (Real.sqrt N)⁻¹]; abel
  rw [e]
  calc ‖(1 - c) • ((Real.sqrt N)⁻¹ • fvqb_T X k - f r') +
        c • ((Real.sqrt N)⁻¹ • fvqb_T X (k + 1) - f r')‖
      ≤ ‖(1 - c) • ((Real.sqrt N)⁻¹ • fvqb_T X k - f r')‖ +
        ‖c • ((Real.sqrt N)⁻¹ • fvqb_T X (k + 1) - f r')‖ := norm_add_le _ _
    _ = (1 - c) * ‖(Real.sqrt N)⁻¹ • fvqb_T X k - f r'‖ +
        c * ‖(Real.sqrt N)⁻¹ • fvqb_T X (k + 1) - f r'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hc0]
    _ ≤ (1 - c) * δ + c * δ :=
        add_le_add (mul_le_mul_of_nonneg_left a1 (by linarith))
          (mul_le_mul_of_nonneg_left a2 hc0)
    _ = δ := by ring

set_option maxHeartbeats 4000000 in
theorem fvqb_integrand_tendsto {Θ : Type} [TopologicalSpace Θ] {Φ : Θ → PathL → ℝ}
    (hΦ : Continuous (fun q : Θ × PathL => Φ q.1 q.2)) {C : ℝ} (hC : ∀ θ f, |Φ θ f| ≤ C)
    {θ : ℕ → Θ} {θ₀ : Θ} (hθ : Tendsto θ atTop (𝓝 θ₀))
    {G : ℝ → ℝ × ℝ → ℝ} {t R b α ν : ℝ}
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0)
    (ht1 : 1 / 2 < t) (ht2 : t < 1) (hα : 0 < α) (hb : 0 < b) (hν : ν < 1 / 2)
    {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq} (h : fvqb_DH t ν f N X)
    (hσ : ∀ n, (fvf_C (X n) (fvf_sigma (X n) (fvq_j0 (N n) t) (fvf_k (N n) α) - 1) : ℝ) ≤
      (fvf_B (N n) b : ℝ) / 2)
    (hz2 : 0 < (f (1 - t)).2)
    (N1 : (∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α ≤ (f r).1) →
      ∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α < (f r).1)
    (N2 : (f t).1 ≠ R⁻¹ ∧ (f t).1 ≠ R ∧ (f t).2 ≠ R⁻¹ ∧ (f t).2 ≠ R ∧ (f 1).1 ≠ Real.sqrt α)
    (N3 : ∀ r, t ≤ r → (f r).1 = Real.sqrt α → (∀ s ∈ Ico t r, Real.sqrt α < (f s).1) →
      ∀ ε > 0, ∃ s ∈ Ioo r (r + ε), (f s).1 < Real.sqrt α)
    (N4 : ∀ r, t ≤ r → (f r).1 = Real.sqrt α → (∀ s ∈ Ico t r, Real.sqrt α < (f s).1) →
      (f r).2 ≠ 0 ∧ (f r).2 ≠ b / 2)
    (N5 : ∀ r, 1 - t < r → (f r).2 = 0 → ∀ ε > 0, ∃ s ∈ Ioo (r - ε) (r + ε), (f s).2 < 0)
    {ℓ : ℕ → ℕ} {y : ℝ} (hℓ : Tendsto (fun n => (ℓ n : ℝ) / Real.sqrt (N n)) atTop (𝓝 y))
    (hy2 : y < b⁻¹) :
    Tendsto (fun n => Φ (θ n) (fvqb_wint t (fvqb_P2 (N n) t (X n))) *
        fvqb_Khat G (N n) (ℓ n) t R b α ν (X n)) atTop
      (𝓝 (Φ θ₀ (fvqb_wint t f) * fvq_wt G t R b α (1 - t) y f)) ∧
    Tendsto (fun n => fvqb_osc (Φ (θ n)) (((N n : ℝ) ^ ν + 1) / Real.sqrt (N n))
        (fvqb_wint t (fvqb_P2 (N n) t (X n))) * fvqb_Khat G (N n) (ℓ n) t R b α ν (X n)) atTop
      (𝓝 0) := by
  by_cases hG : fvq_Gb t R b α (1 - t) f
  · obtain ⟨hex, -, hU2, -, hVT⟩ := id hG
    have hUt : Real.sqrt α < (f t).1 := by
      have := hU2 t ⟨by linarith, le_rfl⟩
      have : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
      linarith
    obtain ⟨htT, hT1, hUT, hbelow⟩ := fvqb_T_props hex hUt
    have hcross := N3 _ htT.le hUT (fun s hs => hbelow s hs.1 hs.2)
    have hpos := fvqb_conv_pos h hν ht1 ht2 hα hσ hG hcross
    have hSHev : ∀ᶠ n in atTop, fvqb_SH (N n) t R b α ν (X n) :=
      (hpos 1 one_pos).mono fun n hn => hn.1
    have hρ : Tendsto (fun n => (fvqb_rho (N n) t α (X n) : ℝ) / N n) atTop
        (𝓝 (fvq_T α t f)) :=
      Metric.tendsto_nhds.2 fun ε hε => (hpos ε hε).mono fun n hn => by
        rw [Real.dist_eq]; exact hn.2.1
    have hCρ : Tendsto (fun n => (fvf_C (X n) (fvqb_rho (N n) t α (X n)) : ℝ) /
        Real.sqrt (N n)) atTop (𝓝 (f (fvq_T α t f)).2) :=
      Metric.tendsto_nhds.2 fun ε hε => (hpos ε hε).mono fun n hn => by
        rw [Real.dist_eq]; exact hn.2.2
    have hK := fvqb_K_tendsto hα hb hreg hvan
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hρ) (hCρ.sub hℓ)
      (by linarith) (by linarith) (by
        have : 0 < b⁻¹ := inv_pos.2 hb
        linarith)
    have hKhat : Tendsto (fun n => fvqb_Khat G (N n) (ℓ n) t R b α ν (X n)) atTop
        (𝓝 (fvq_wt G t R b α (1 - t) y f)) := by
      rw [fvq_wt, if_pos hG]
      refine hK.congr' ?_
      filter_upwards [hSHev] with n hn
      rw [fvqb_Khat, if_pos hn, sub_div]
    -- uniform convergence of the frozen paths
    have hP2 : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r,
        dist (fvqb_wint t (fvqb_P2 (N n) t (X n)) r) (fvqb_wint t f r) < ε := by
      intro ε hε
      obtain ⟨η, hη, henv⟩ := h.env hν (δ := ε / 2) (by linarith)
      filter_upwards [henv, hSHev] with n hen hSH r
      obtain ⟨hN1, h1N, -, happ⟩ := hen
      have hm1 := fvqb_SH_m_lt ht1.le ht2.le hSH
      obtain ⟨-, hρJ, hρN, -, -, -⟩ := fvqb_SH_facts ht2.le hSH
      refine lt_of_le_of_lt (fvqb_P2_close hN1 ht1.le ht2.le (δ := ε / 2) (fun j hj0 hjm r hr hjr =>
        ?_) r) (by linarith)
      have hjN : j ≤ N n := by omega
      have hjJ : (j : ℕ∞) < fvf_J (X n) := lt_of_le_of_lt (by exact_mod_cast (hjm.trans hm1)) hρJ
      have := happ j hj0 hjN hjJ r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (hjr.trans h1N)
      have hN0 : (0 : ℝ) < N n := by exact_mod_cast hN1
      apply fvqb_norm_le_of
      · rw [fvqb_T_fst, fvqb_div_sqrt hN1]; exact this.1
      · rw [fvqb_T_snd, fvqb_div_sqrt hN1]; exact this.2
    have hΦ' : Tendsto (fun n => Φ (θ n) (fvqb_wint t (fvqb_P2 (N n) t (X n)))) atTop
        (𝓝 (Φ θ₀ (fvqb_wint t f))) :=
      (hΦ.tendsto (θ₀, fvqb_wint t f)).comp (hθ.prodMk_nhds (fvqb_tendsto_of_unif hP2))
    refine ⟨hΦ'.mul hKhat, ?_⟩
    have hδ : Tendsto (fun n => ((N n : ℝ) ^ ν + 1) / Real.sqrt (N n)) atTop (𝓝 0) := by
      have h1 := (fvqb_nu_small hν).comp h.hN
      have h2 : Tendsto (fun n => 1 / Real.sqrt (N n)) atTop (𝓝 0) := by
        have := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp h.hN))
        exact this.congr fun n => by simp [Function.comp]
      have := h1.add h2
      rw [add_zero] at this
      exact this.congr fun n => by simp [Function.comp, add_div]
    have hosc := fvqb_osc_tendsto hΦ hC hθ hδ (fun n => by positivity) hP2
    have := hosc.mul hKhat
    rwa [zero_mul] at this
  · have hev : ∀ᶠ n in atTop, ¬ fvqb_SH (N n) t R b α ν (X n) := by
      by_contra hc
      rw [not_eventually] at hc
      exact hG (fvqb_conv_neg h hν ht1 ht2 hα hz2 N1 N2 N3 N4 N5
        (hc.mono fun n hn => not_not.1 hn))
    have hK0 : ∀ᶠ n in atTop, fvqb_Khat G (N n) (ℓ n) t R b α ν (X n) = 0 :=
      hev.mono fun n hn => by rw [fvqb_Khat, if_neg hn]
    rw [fvq_wt, if_neg hG, mul_zero]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hK0] with n hn
      rw [hn, mul_zero]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hK0] with n hn
      rw [hn, mul_zero]

end FV
