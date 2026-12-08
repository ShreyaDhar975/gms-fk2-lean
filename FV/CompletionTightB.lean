import FV.CompletionBoxA

/-!
# FV result 37, part (b): few flexible orders under `E_n^l`

Proposition `lc-conditioned-tightness` (tex l.3758-3804), the flexible-order part
(l.3762-3769): `P[∃ j ≤ n, f(X(−j,−1)) > ε√n | E_n^l] ≤ q`. From the polynomial normalizer
`μ(E_n^l) ≥ c n^{−6}` (`fve_B_E_poly`, a consequence of `eq:lc-normalizer`) and the
superpolynomial bound `fve_FewF`, since `n^ν ≤ ε√n` eventually (`ν < 1/2`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- Polynomial normalizer: `μ(E_n^l) ≥ c n^{−6}` on the parity lattice. -/
theorem fve_B_E_poly {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν)
    (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁) (hMED : Imported.MeanderEndpointDensity) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) →
      c * (n : ℝ) ^ (-6 : ℝ) ≤ (mu p (fve_E ξ ε₁ n l)).toReal := by
  have hpar' := hpar
  obtain ⟨hp0, hp, -, hν2, -, -, -, -⟩ := hpar'
  obtain ⟨Cc⟩ := hP.SC p hp0 hp
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hM⟩ := GMS.PS.exists_meanderLaw hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML
    (P' := Cc.P) Cc.B Cc.hB Cc.hind p hp0 hp
  have hψ2 : ∀ t, 0 < psi2 p t :=
    (P_interval_reg_var (p := p) (P' := Cc.P) hP.Shi hP.Shi2 hP.Sup hP.MU hP.MC hP.ML hP.RT Cc.B Cc.hB
      Cc.hind hp0 hp ψ₀ hψ.2.2).1
  obtain ⟨-, ⟨cl, hcl0, hcl⟩⟩ := hMED p hp0 hp Mhat hM
  obtain ⟨c₀, hc₀, hlowE⟩ := fve_B_lowerE hpar hψ h31 hM hcl0 hcl
  obtain ⟨cΛ, hcΛ, NΛ, hΛlow⟩ := fve_B_Lam_lower hpar hψ hPot0 hPot2 hψ2
  obtain ⟨cJ, hcJ, hJlow⟩ := fve_B_Jn_lower hP hp0 hp
  obtain ⟨CF, hCF⟩ := hF 8
  set δ : ℝ := 1 / 4
  have hδ0 : (0 : ℝ) < δ := by norm_num
  have hδ1 : δ < 1 / 2 := by norm_num
  set a := 2 + 2 * GMS.coneMu p
  set ℓ := cl * (3 / 5) ^ a / 2
  have hℓ0 : 0 < ℓ := by positivity
  set S := fve_B_sig δ ^ a
  have hS : 0 < S := by have := fve_B_sig_pos hδ0 hδ1; positivity
  set k := ℓ * S * cJ
  have hk : 0 < k := by positivity
  refine ⟨c₀ * cΛ * (k / 2), by positivity, ?_⟩
  obtain ⟨nL, hnL⟩ := hlowE δ hδ0 hδ1
  obtain ⟨n4, hn4⟩ := fve_B_scale hδ0 hδ1 hν2 (θ := 1 / 10) (by norm_num)
  obtain ⟨n6, hn6⟩ := exists_nat_gt (2 * |CF| / k + 4 * NΛ)
  refine ⟨max (max nL n4) (max n6 1), fun n hn l hl hodd => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnL', hn4'⟩, hn6', hn1⟩ := hn
  set m := fve_m δ n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hm1, -⟩ := hn4 n hn4'
  obtain ⟨hmn, hm1', -, hΔeq⟩ := fve_B_m_facts hδ0 (hδ1.trans (by norm_num)) n
  have hnbig : 2 * |CF| / k + 4 * NΛ < n := lt_of_lt_of_le hn6 (by exact_mod_cast hn6')
  have hCFa : 0 ≤ |CF| := abs_nonneg _
  have h4N : 4 * (NΛ : ℝ) < n := by have : 0 ≤ 2 * |CF| / k := by positivity
                                    linarith
  have hNΔ : NΛ ≤ n - m := by
    have : (NΛ : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [hΔeq]; have : (m : ℝ) ≤ (1 - 1 / 4) * n := hm1'; linarith
    exact_mod_cast this
  have hΛl := hΛlow n (by exact_mod_cast (by linarith : (NΛ : ℝ) ≤ n)) (n - m) hNΔ (Nat.sub_le _ _)
  have hJl : cJ * (n : ℝ) ^ (-2 : ℝ) ≤ (mu p (fve_B_Jn m)).toReal := hJlow m n hm1 hmn
  have hBF : (mu p (fve_B_Bad ν δ n)).toReal ≤ |CF| * (n : ℝ) ^ (-8 : ℝ) := by
    have hsub : fve_B_Bad ν δ n ⊆ {X | ∃ j : ℕ, j ≤ n ∧
        (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} := fun X hX => ⟨m, hmn, hX⟩
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      ((hCF n hn1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have r3 : (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
  have hinv : |CF| * (n : ℝ)⁻¹ ≤ k / 2 := by
    have h1 : 2 * |CF| / k < n := by have : (0 : ℝ) ≤ 4 * NΛ := by positivity
                                     linarith
    rw [div_lt_iff₀ hk] at h1
    rw [← div_eq_mul_inv, div_le_iff₀ hn0]; linarith
  have hn2p : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := by positivity
  have hB : (mu p (fve_B_Bad ν δ n)).toReal ≤ k / 2 * (n : ℝ) ^ (-2 : ℝ) :=
    calc _ ≤ |CF| * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹) :=
          hBF.trans (mul_le_mul_of_nonneg_left r3 hCFa)
      _ = (|CF| * (n : ℝ)⁻¹) * (n : ℝ) ^ (-2 : ℝ) := by ring
      _ ≤ k / 2 * (n : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right hinv hn2p
  have hG : k / 2 * (n : ℝ) ^ (-2 : ℝ) ≤
      ℓ * S * (mu p (fve_B_Jn m)).toReal - (mu p (fve_B_Bad ν δ n)).toReal := by
    have := mul_le_mul_of_nonneg_left hJl (by positivity : (0 : ℝ) ≤ ℓ * S)
    have e : ℓ * S * (cJ * (n : ℝ) ^ (-2 : ℝ)) = k * (n : ℝ) ^ (-2 : ℝ) := by ring
    linarith
  have e6 : (n : ℝ) ^ (-6 : ℝ) = (n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  refine le_trans ?_ (hnL n hnL' l hl hodd)
  have hk2 : 0 ≤ k / 2 * (n : ℝ) ^ (-2 : ℝ) := by positivity
  calc c₀ * cΛ * (k / 2) * (n : ℝ) ^ (-6 : ℝ)
      = c₀ * (cΛ * (n : ℝ) ^ (-4 : ℝ)) * (k / 2 * (n : ℝ) ^ (-2 : ℝ)) := by rw [e6]; ring
    _ ≤ c₀ * fve_Lam p ψ₀ ξ n (n - m) * (k / 2 * (n : ℝ) ^ (-2 : ℝ)) := by
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by
        exact mul_nonneg hc₀.le (fve_B_Lam_nonneg hψ.1 ξ n (n - m)))

/-- `n^ν ≤ ε √n` eventually, for `ν < 1/2`. -/
lemma fve_B_nu_sqrt {ν : ℝ} (hν : ν < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ ν ≤ ε * √(n : ℝ) := by
  obtain ⟨N, hN⟩ := fve_B_rpow_le (a := 2 * ν) (by linarith) (pow_pos hε 2)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have e : (n : ℝ) ^ (2 * ν) = ((n : ℝ) ^ ν) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hn0]; norm_num
  rw [e] at h
  have : (n : ℝ) ^ ν ≤ √(ε ^ 2 * n) := Real.le_sqrt_of_sq_le h
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le] at this

/-- Under `E_n^l`, flexible-order counts above `n^ν` are rare. -/
theorem fve_B_fewF_E {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν)
    (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁) (hMED : Imported.MeanderEndpointDensity) :
    ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, fve_lOK ξ ε₀ n l →
      (mu p (fve_E ξ ε₁ n l ∩ {X | ∃ j : ℕ, j ≤ n ∧
          (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))})).toReal ≤
        q * (mu p (fve_E ξ ε₁ n l)).toReal := by
  intro q hq
  obtain ⟨c, hc, nE, hE⟩ := fve_B_E_poly hP hpar hψ hPot0 hPot2 hF h31 hMED
  obtain ⟨CF, hCF⟩ := hF 7
  obtain ⟨n6, hn6⟩ := exists_nat_gt (|CF| / (q * c))
  refine ⟨max nE (max n6 1), fun n hn l hl => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hnE, hn6', hn1⟩ := hn
  by_cases hodd : ¬ Odd (n + l)
  · rw [fve_B_E_empty hodd]; simp
  push Not at hodd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)).trans ?_
  refine (hCF n hn1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hE n hnE l hl hodd) hq.le)
  have e7 : (n : ℝ) ^ (-7 : ℝ) = (n : ℝ) ^ (-6 : ℝ) * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; norm_num
  have h1 : |CF| * (n : ℝ)⁻¹ ≤ q * c := by
    have h1 : |CF| / (q * c) < n := lt_of_lt_of_le hn6 (by exact_mod_cast hn6')
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [← div_eq_mul_inv, div_le_iff₀ hn0]; linarith
  have hp6 : 0 ≤ (n : ℝ) ^ (-6 : ℝ) := by positivity
  calc CF * (n : ℝ) ^ (-7 : ℝ) ≤ |CF| * (n : ℝ) ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = (|CF| * (n : ℝ)⁻¹) * (n : ℝ) ^ (-6 : ℝ) := by rw [e7]; ring
    _ ≤ (q * c) * (n : ℝ) ^ (-6 : ℝ) := mul_le_mul_of_nonneg_right h1 hp6
    _ = q * (c * (n : ℝ) ^ (-6 : ℝ)) := by ring

/-- **Proposition `lc-conditioned-tightness`, part (b)** (result 37, l.3762-3769). -/
theorem fve_lc_tightness_b {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν)
    (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁) (hMED : Imported.MeanderEndpointDensity) :
    ∀ q : ℝ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ,
      fve_lOK ξ ε₀ n l →
      (mu p (fve_E ξ ε₁ n l ∩ {X | ∃ j : ℕ, j ≤ n ∧
          ε * √(n : ℝ) < (cF (window X (-(j : ℤ)) (-1)) : ℝ)})).toReal ≤
        q * (mu p (fve_E ξ ε₁ n l)).toReal := by
  intro q hq ε hε
  obtain ⟨n₀, h₀⟩ := fve_B_fewF_E hP hpar hψ hPot0 hPot2 hF h31 hMED q hq
  obtain ⟨N1, hN1⟩ := fve_B_nu_sqrt hpar.2.2.2.1 hε
  refine ⟨max n₀ N1, fun n hn l hl => ?_⟩
  have hsub : fve_E ξ ε₁ n l ∩ {X | ∃ j : ℕ, j ≤ n ∧
      ε * √(n : ℝ) < (cF (window X (-(j : ℤ)) (-1)) : ℝ)} ⊆
      fve_E ξ ε₁ n l ∩ {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} := by
    rintro X ⟨hX, j, hj, h⟩
    exact ⟨hX, j, hj, lt_of_le_of_lt (hN1 n (le_of_max_le_right hn)) h⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (h₀ n (le_of_max_le_left hn) l hl)

end FV
