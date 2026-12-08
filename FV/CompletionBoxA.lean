import FV.CompletionBoxA3

/-!
# FV result 34, first assertion: `P[B_n^δ(C) | E_n^l] ≥ 1 − q`

Proposition `lc-endpoint-box`, eq. `lc-endpoint-box` (tex l.3503-3596), with `C` independent of
`δ`. Proof as in the paper: the normalizer `eq:lc-normalizer` (`fve_B_lowerE`), the large
endpoint (`fve_B_shells`, Lemma `lc-fast`), the thin strip (`fve_B_strip`, Proposition
`lc-time-max`), and superpolynomially rare flexible orders (`fve_FewF`), all with the common factor
`Λ_n(√Δ) σ^{2+2μ} μ(J > m)`, `σ^{2+2μ} = (δ/(1−δ))^{1+μ}` (the paper's `δ^{1+μ}`).

**Extra hypothesis:** the new classical premise `FV.Imported.MeanderEndpointDensity` (density
of the meander endpoint, eq. `lc-meander-density`). No parity hypothesis is needed: off the
lattice `E_n^l = ∅` (`fve_B_E_empty`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- Polynomial lower bound for `μ(J > m)`: `μ(J > m) ≥ c n^{−2}`, `1 ≤ m ≤ n`. -/
lemma fve_B_Jn_lower (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      c * (n : ℝ) ^ (-2 : ℝ) ≤ (mu p (fve_B_Jn m)).toReal := by
  obtain ⟨Cc⟩ := hP.SC p hp0 hp
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨c, hc, h⟩ := GMS.XA.X_asymp_noBurger (P' := Cc.P) hP.Shi hP.Shi2 Cc.B Cc.hB Cc.hind p
    hp0 hp 1 one_pos
  refine ⟨c, hc, fun m n hm hmn => ?_⟩
  refine le_trans ?_ (h m hm)
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-GMS.coneMu p - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm.trans hmn) (by linarith)
  have h2 : (n : ℝ) ^ (-GMS.coneMu p - 1) ≤ (m : ℝ) ^ (-GMS.coneMu p - 1) :=
    Real.rpow_le_rpow_of_nonpos hm0 (Nat.cast_le.2 hmn) (by linarith)
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hc.le

set_option maxHeartbeats 2000000 in
/-- **Proposition `lc-endpoint-box`, first assertion** (result 34, eq. `lc-endpoint-box`). -/
theorem fve_lc_endpoint_box_a {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀)
    (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν)
    (h30 : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁) (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁)
    (h32 : fve_Stmt32 p ψ₀ ν ξ ε₀ ε₁) (h33 : fve_Stmt33 p ψ₀ ν ξ ε₀ ε₁)
    (hMED : Imported.MeanderEndpointDensity) :
    fve_Stmt34a p ν ξ ε₀ ε₁ := by
  have hpar' := hpar
  obtain ⟨hp0, hp, hμν, hν2, hνξ, hξ1, -, -⟩ := hpar'
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
  -- the meander law and its endpoint density
  obtain ⟨Cc⟩ := hP.SC p hp0 hp
  let _ := Cc.mΩ
  have _ := Cc.prob
  obtain ⟨Mhat, hM⟩ := GMS.PS.exists_meanderLaw hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML
    (P' := Cc.P) Cc.B Cc.hB Cc.hind p hp0 hp
  have hψ2 : ∀ t, 0 < psi2 p t :=
    (P_interval_reg_var (p := p) (P' := Cc.P) hP.Shi hP.Shi2 hP.Sup hP.MU hP.MC hP.ML hP.RT Cc.B Cc.hB
      Cc.hind hp0 hp ψ₀ hψ.2.2).1
  obtain ⟨⟨Cd, hCd0, hCd⟩, ⟨cl, hcl0, hcl⟩⟩ := hMED p hp0 hp Mhat hM
  obtain ⟨c₀, hc₀, hlowE⟩ := fve_B_lowerE hpar hψ h31 hM hcl0 hcl
  obtain ⟨C32, hC32, hstrip⟩ := fve_B_strip hpar hψ h32 hM hCd
  obtain ⟨C33, c33, hC33, hc33, hshell⟩ := fve_B_shells hpar hψ h33 hM hCd0 hCd
  obtain ⟨cΛ, hcΛ, NΛ, hΛlow⟩ := fve_B_Lam_lower hpar hψ hPot0 hPot2 hψ2
  obtain ⟨cJ, hcJ, hJlow⟩ := fve_B_Jn_lower hP hp0 hp
  obtain ⟨CF, hCF⟩ := hF 8
  set a := 2 + 2 * GMS.coneMu p with ha
  set ℓ := cl * (3 / 5) ^ a / 2 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  intro q hq
  set T := q * c₀ * ℓ / 10 with hT
  have hT0 : 0 < T := by positivity
  set KD := 24 * (4096 * Cd + 1) / c33 ^ 4 with hKD
  have hKD0 : 0 ≤ KD := by positivity
  set R := 1 + 2 * C33 * KD / T with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ 2 * C33 * KD / T := by positivity
                         linarith
  set θ₂ := T / (2 * C33) with hθ₂
  set X := C32 * Cd * (4 * R) ^ a / R with hX
  have hX0 : 0 ≤ X := by positivity
  set ζ := min 1 (T / (X + 1)) with hζ
  have hζ0 : 0 < ζ := lt_min one_pos (by positivity)
  have hζ1 : ζ ≤ 1 := min_le_left _ _
  set θ₁ := T / C32 with hθ₁
  set C := 2 * R + 1 / ζ + 1 with hC
  have hC1 : 1 < C := by have : 0 < 1 / ζ := by positivity
                         linarith
  refine ⟨C, hC1, fun δ hδ0 hδ1 => ?_⟩
  set σ := fve_B_sig δ
  have hσ : 0 < σ := fve_B_sig_pos hδ0 hδ1
  set S := σ ^ a
  have hS : 0 < S := by positivity
  obtain ⟨nL, hnL⟩ := hlowE δ hδ0 hδ1
  obtain ⟨n2, hn2⟩ := hstrip R ζ θ₁ hR1 hζ0 hζ1 (by positivity) δ hδ0 hδ1
  obtain ⟨n3, hn3⟩ := hshell R θ₂ hR1 (by positivity) δ hδ0 hδ1
  obtain ⟨n4, hn4⟩ := fve_B_scale hδ0 hδ1 hν2 (θ := 1 / 10) (by norm_num)
  obtain ⟨n5, hn5⟩ := exists_nat_gt ((NΛ : ℝ) / δ)
  -- the smallness of `1/n`
  set η := min 1 (min (T / 2 * cΛ * cJ * S / (|CF| + C33 + 1)) (ℓ / 2 * S * cJ / (|CF| + 1)))
  have hη0 : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨n6, hn6⟩ := exists_nat_gt (1 / η)
  refine ⟨max (max (max nL n2) (max n3 n4)) (max (max n5 n6) (max NΛ 1)), fun n hn l hl => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hnL', hn2'⟩, hn3', hn4'⟩, ⟨hn5', hn6'⟩, hnΛ, hn1⟩ := hn
  by_cases hodd : ¬ Odd (n + l)
  · rw [fve_B_E_empty hodd]; simp
  push Not at hodd
  set m := fve_m δ n with hm
  set Δ := ((n - m : ℕ) : ℝ) with hΔ
  set Λ := fve_Lam p ψ₀ ξ n (n - m)
  set μJ := (mu p (fve_B_Jn m)).toReal
  set E := fve_E ξ ε₁ n l
  set B := (mu p (fve_B_Bad ν δ n)).toReal
  have hΛ0 : 0 ≤ Λ := fve_B_Lam_nonneg hψ.1 ξ n _
  have hμJ0 : 0 ≤ μJ := ENNReal.toReal_nonneg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hm1, -, hB, hCs, hD, -⟩ := hn4 n hn4'
  obtain ⟨hmn, hm1', -, hΔeq⟩ := fve_B_m_facts hδ0 (by linarith) n
  have hδnΔ : δ * n ≤ Δ := by linarith
  -- polynomial bounds
  have hNΔ : NΛ ≤ n - m := by
    have h1 : (NΛ : ℝ) < δ * n := by
      have := hn5; rw [div_lt_iff₀ hδ0] at this
      have h2 : (n5 : ℝ) ≤ n := by exact_mod_cast hn5'
      nlinarith
    have : (NΛ : ℝ) ≤ ((n - m : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hΛl : cΛ * (n : ℝ) ^ (-4 : ℝ) ≤ Λ := hΛlow n hnΛ (n - m) hNΔ (Nat.sub_le _ _)
  have hJl : cJ * (n : ℝ) ^ (-2 : ℝ) ≤ μJ := hJlow m n hm1 hmn
  set N := Λ * S * μJ with hNdef
  have hN0 : 0 ≤ N := by positivity
  have e6 : (n : ℝ) ^ (-6 : ℝ) = (n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hNl : cΛ * cJ * S * (n : ℝ) ^ (-6 : ℝ) ≤ N := by
    rw [e6, hNdef]
    have := mul_le_mul hΛl hJl (by positivity) hΛ0
    calc cΛ * cJ * S * ((n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (-2 : ℝ))
        = (cΛ * (n : ℝ) ^ (-4 : ℝ)) * (cJ * (n : ℝ) ^ (-2 : ℝ)) * S := by ring
      _ ≤ Λ * μJ * S := mul_le_mul_of_nonneg_right this hS.le
      _ = Λ * S * μJ := by ring
  have hinv : (n : ℝ)⁻¹ < η := by
    have h1 : 1 / η < n := lt_of_lt_of_le hn6 (by exact_mod_cast hn6')
    rw [div_lt_iff₀ hη0] at h1
    rw [inv_lt_iff_one_lt_mul₀ hn0]; linarith
  have hinv0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have r1 : (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-6 : ℝ) * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
  have r2 : (n : ℝ) * (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-6 : ℝ) * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]
    have : (n : ℝ) * (n : ℝ) ^ (-8 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + -8) := by
      rw [Real.rpow_add hn0, Real.rpow_one]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
  have r3 : (n : ℝ) ^ (-8 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
  have hn6p : 0 ≤ (n : ℝ) ^ (-6 : ℝ) := by positivity
  have hn2p : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := by positivity
  have hBF : B ≤ |CF| * (n : ℝ) ^ (-8 : ℝ) := by
    have hsub : fve_B_Bad ν δ n ⊆ {X | ∃ j : ℕ, j ≤ n ∧
        (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} := fun X hX => ⟨m, hmn, hX⟩
    have := hCF n hn1
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have hη1 : η * (|CF| + C33 + 1) ≤ T / 2 * cΛ * cJ * S := by
    have : η ≤ T / 2 * cΛ * cJ * S / (|CF| + C33 + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hη2 : η * (|CF| + 1) ≤ ℓ / 2 * S * cJ := by
    have : η ≤ ℓ / 2 * S * cJ / (|CF| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hCFa : 0 ≤ |CF| := abs_nonneg _
  have P1 : B ≤ T / 2 * N := by
    have h1 : |CF| * (n : ℝ)⁻¹ ≤ T / 2 * cΛ * cJ * S := by
      have : |CF| * (n : ℝ)⁻¹ ≤ |CF| * η := mul_le_mul_of_nonneg_left hinv.le hCFa
      have e : η * (|CF| + C33 + 1) = |CF| * η + η * (C33 + 1) := by ring
      have := mul_nonneg hη0.le (by linarith : (0 : ℝ) ≤ C33 + 1)
      linarith
    calc B ≤ |CF| * ((n : ℝ) ^ (-6 : ℝ) * (n : ℝ)⁻¹) :=
          hBF.trans (mul_le_mul_of_nonneg_left r1 hCFa)
      _ = (|CF| * (n : ℝ)⁻¹) * (n : ℝ) ^ (-6 : ℝ) := by ring
      _ ≤ (T / 2 * cΛ * cJ * S) * (n : ℝ) ^ (-6 : ℝ) := mul_le_mul_of_nonneg_right h1 hn6p
      _ = T / 2 * (cΛ * cJ * S * (n : ℝ) ^ (-6 : ℝ)) := by ring
      _ ≤ T / 2 * N := mul_le_mul_of_nonneg_left hNl (by positivity)
  have P2 : C33 * n * (n : ℝ) ^ (-8 : ℝ) ≤ T / 2 * N := by
    have h1 : C33 * (n : ℝ)⁻¹ ≤ T / 2 * cΛ * cJ * S := by
      have : C33 * (n : ℝ)⁻¹ ≤ C33 * η := mul_le_mul_of_nonneg_left hinv.le hC33.le
      have e : η * (|CF| + C33 + 1) = C33 * η + η * (|CF| + 1) := by ring
      have := mul_nonneg hη0.le (by linarith : (0 : ℝ) ≤ |CF| + 1)
      linarith
    calc C33 * n * (n : ℝ) ^ (-8 : ℝ) = C33 * ((n : ℝ) * (n : ℝ) ^ (-8 : ℝ)) := by ring
      _ ≤ C33 * ((n : ℝ) ^ (-6 : ℝ) * (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left r2 hC33.le
      _ = (C33 * (n : ℝ)⁻¹) * (n : ℝ) ^ (-6 : ℝ) := by ring
      _ ≤ (T / 2 * cΛ * cJ * S) * (n : ℝ) ^ (-6 : ℝ) := mul_le_mul_of_nonneg_right h1 hn6p
      _ = T / 2 * (cΛ * cJ * S * (n : ℝ) ^ (-6 : ℝ)) := by ring
      _ ≤ T / 2 * N := mul_le_mul_of_nonneg_left hNl (by positivity)
  have P3 : B ≤ ℓ / 2 * S * μJ := by
    have h1 : |CF| * (n : ℝ)⁻¹ ≤ ℓ / 2 * S * cJ := by
      have : |CF| * (n : ℝ)⁻¹ ≤ |CF| * η := mul_le_mul_of_nonneg_left hinv.le hCFa
      have e : η * (|CF| + 1) = |CF| * η + η := by ring
      linarith
    calc B ≤ |CF| * ((n : ℝ) ^ (-2 : ℝ) * (n : ℝ)⁻¹) :=
          hBF.trans (mul_le_mul_of_nonneg_left r3 hCFa)
      _ = (|CF| * (n : ℝ)⁻¹) * (n : ℝ) ^ (-2 : ℝ) := by ring
      _ ≤ (ℓ / 2 * S * cJ) * (n : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right h1 hn2p
      _ = ℓ / 2 * S * (cJ * (n : ℝ) ^ (-2 : ℝ)) := by ring
      _ ≤ ℓ / 2 * S * μJ := mul_le_mul_of_nonneg_left hJl (by positivity)
  -- the lower bound `μ(E) ≥ c₀ (ℓ/2) N`
  have hEl : c₀ * (ℓ / 2) * N ≤ (mu p E).toReal := by
    refine le_trans ?_ (hnL n hnL' l hl hodd)
    have : ℓ / 2 * S * μJ ≤ ℓ * S * μJ - B := by linarith
    calc c₀ * (ℓ / 2) * N = c₀ * Λ * (ℓ / 2 * S * μJ) := by rw [hNdef]; ring
      _ ≤ c₀ * Λ * (ℓ * S * μJ - B) := mul_le_mul_of_nonneg_left this (by positivity)
  -- the three bad pieces
  set V3 := fve_B_Jn m ∩ fve_B_U ν δ (R * √Δ) (ζ * √Δ) n
  have hS3 := hn2 n hn2' l hl
  have hS2 := hn3 n hn3' l hl
  have hcover : E \ fve_Box ν C δ n ⊆
      (E ∩ fve_B_Bad ν δ n ∪ E ∩ fve_B_V2 ν δ R n) ∪ E ∩ V3 := by
    rintro X ⟨hXE, hXB⟩
    have hJ : Jtime X = n := hXE.1
    have hmJ : m < Jtime X := by
      rw [hJ]
      have : (m : ℝ) < n := by have := mul_pos hδ0 hn0; linarith
      exact_mod_cast this
    have hb : (window X (-(m : ℤ)) (-1)).burgers = [] := fvd_R_J_lt hmJ
    have hnb : ¬ fve_histBox ν C δ n (fve_B_seg m X) := fun h => hXB ⟨hmJ, h⟩
    set x := fve_B_seg m X
    by_cases hf : (n : ℝ) ^ ν < fve_f x
    · exact Or.inl (Or.inl ⟨hXE, hf⟩)
    push Not at hf
    by_cases hMx : R * √Δ ≤ max (fve_h x : ℝ) (fve_c x)
    · exact Or.inl (Or.inr ⟨hXE, hb, hf, hMx⟩)
    push Not at hMx
    have hh : (fve_h x : ℝ) < R * √Δ := lt_of_le_of_lt (le_max_left _ _) hMx
    have hc : (fve_c x : ℝ) < R * √Δ := lt_of_le_of_lt (le_max_right _ _) hMx
    by_cases hmin : min (fve_h x : ℝ) (fve_c x) ≤ ζ * √Δ
    · exact Or.inr ⟨hXE, hb, hh.le, hc.le, hmin, hf⟩
    exfalso
    push Not at hmin
    apply hnb
    set u := √(δ * n)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hCζ : 1 / C ≤ ζ := by
      rw [div_le_iff₀ (by linarith)]
      have e : ζ * C = (2 * R + 1) * ζ + 1 := by rw [hC]; field_simp; ring
      have h2 : 0 ≤ (2 * R + 1) * ζ := by positivity
      linarith
    have hlow : u / C ≤ ζ * √Δ := by
      have h1 : u / C = (1 / C) * u := by ring
      rw [h1]
      calc 1 / C * u ≤ ζ * u := mul_le_mul_of_nonneg_right hCζ hu0
        _ ≤ ζ * √Δ := mul_le_mul_of_nonneg_left hCs hζ0.le
    have hup : R * √Δ ≤ C * u := by
      have h1 : √Δ ≤ 8 / 5 * u := hD.trans (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ R)
      have h3 : 8 / 5 * R * u ≤ C * u := mul_le_mul_of_nonneg_right (by
        have : 0 < 1 / ζ := by positivity
        linarith) hu0
      linarith
    have hmh := lt_of_lt_of_le hmin (min_le_left (fve_h x : ℝ) (fve_c x))
    have hmc := lt_of_lt_of_le hmin (min_le_right (fve_h x : ℝ) (fve_c x))
    refine ⟨hb, by linarith, by linarith, by linarith, by linarith, ?_⟩
    have : (n : ℝ) ^ ν ≤ C * (n : ℝ) ^ ν := by
      have : 0 ≤ (n : ℝ) ^ ν := by positivity
      exact le_mul_of_one_le_left this hC1.le
    linarith
  -- assemble
  have hnum : (mu p (E \ fve_Box ν C δ n)).toReal ≤ 5 * T * N := by
    have h1 : (mu p (E \ fve_Box ν C δ n)).toReal ≤
        (mu p (E ∩ fve_B_Bad ν δ n)).toReal + (mu p (E ∩ fve_B_V2 ν δ R n)).toReal +
          (mu p (E ∩ V3)).toReal := by
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)).trans ?_
      have a1 := measureReal_union_le (μ := mu p) (E ∩ fve_B_Bad ν δ n ∪ E ∩ fve_B_V2 ν δ R n)
        (E ∩ V3)
      have a2 := measureReal_union_le (μ := mu p) (E ∩ fve_B_Bad ν δ n) (E ∩ fve_B_V2 ν δ R n)
      simp only [measureReal_def] at a1 a2
      linarith
    have hB1 : (mu p (E ∩ fve_B_Bad ν δ n)).toReal ≤ B :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
    have hD' : 24 * (4096 * Cd + 1) / (c33 ^ 4 * R ^ 4) = KD / R ^ 4 := by
      rw [hKD]; field_simp
    rw [hD'] at hS2
    have hR4 : R ≤ R ^ 4 := by
      have : 1 ≤ R ^ 3 := one_le_pow₀ hR1
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * R ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = R ^ 4 := by ring
    have hKDR : 2 * C33 * (KD / R ^ 4) ≤ T := by
      have hRp : 0 < R ^ 4 := by positivity
      rw [show 2 * C33 * (KD / R ^ 4) = 2 * C33 * KD / R ^ 4 by ring, div_le_iff₀ hRp]
      have : 2 * C33 * KD / T ≤ R := by rw [hR]; linarith
      rw [div_le_iff₀ hT0] at this
      have := mul_le_mul_of_nonneg_right hR4 hT0.le
      linarith
    have hθ₂' : 2 * C33 * θ₂ = T := by rw [hθ₂]; field_simp
    have hζX : ζ * X ≤ T := by
      have h1 : ζ ≤ T / (X + 1) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      have e : ζ * (X + 1) = ζ * X + ζ := by ring
      linarith
    have hstr : C32 * (Cd * (ζ / R) * (4 * R) ^ a + θ₁) = ζ * X + T := by
      rw [hX, hθ₁]; field_simp
    have e2 : C33 * Λ * (2 * (KD / R ^ 4 + θ₂) * S * μJ) =
        (2 * C33 * (KD / R ^ 4) + 2 * C33 * θ₂) * N := by rw [hNdef]; ring
    have e3 : C32 * Λ * ((Cd * (ζ / R) * (4 * R) ^ a + θ₁) * S * μJ) =
        (C32 * (Cd * (ζ / R) * (4 * R) ^ a + θ₁)) * N := by rw [hNdef]; ring
    rw [e2] at hS2
    rw [e3, hstr] at hS3
    have k1 : (2 * C33 * (KD / R ^ 4) + 2 * C33 * θ₂) * N ≤ (T + T) * N :=
      mul_le_mul_of_nonneg_right (by linarith) hN0
    have k2 : (ζ * X + T) * N ≤ (T + T) * N := mul_le_mul_of_nonneg_right (by linarith) hN0
    linarith
  have hsplit : (mu p E).toReal ≤ (mu p (E ∩ fve_Box ν C δ n)).toReal +
      (mu p (E \ fve_Box ν C δ n)).toReal := by
    have := measureReal_union_le (μ := mu p) (E ∩ fve_Box ν C δ n) (E \ fve_Box ν C δ n)
    simp only [measureReal_def] at this
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) this
    intro X hX
    by_cases h : X ∈ fve_Box ν C δ n
    · exact Or.inl ⟨hX, h⟩
    · exact Or.inr ⟨hX, h⟩
  have hfin : 5 * T * N ≤ q * (mu p E).toReal := by
    have : 5 * T * N = q * (c₀ * (ℓ / 2) * N) := by rw [hT]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hEl hq.le
  linarith

end FV
