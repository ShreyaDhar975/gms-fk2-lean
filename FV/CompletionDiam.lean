import FV.CompletionDiamIncl

/-!
# FV result 36: Proposition `lc-final-diameter` (tex l.3702-3756)

`fve_lc_final_diameter`: for `C > 1`, `q > 0` there is `A > 0` (independent of `δ`) such that for
`δ ∈ (0,1/2)`, large `n`, admissible `l` on the parity lattice and every history `x` (`|x| = m`)
in the box of Proposition `lc-lower`:
`P[max_{m ≤ j ≤ n} |X(−j,−m−1)| ≤ A√(δn) | x, E_n^l] ≥ 1 − q` (statement `fve_Stmt36`).

Proof (as in the paper, with explicit constants):
* the regularized time `π̃` with buffer exponent `3` (Prop. `shield-regularize`, `ε₂ = ε₁/2`),
  Lemma `lc-compact-buffer` (result 35) with `q/3`, and Proposition `lc-lower` (result 31);
* `E ∩ S_x ∩ H_n(B) ⊆ (E ∩ S_x ∩ good) ∪ (S_x ∖ G) ∪ (E ∩ D)` (`fve_D_incl_good`), where `G` is the
  final-strip event and `D` the event "large maximum before `σ = π̃`", which is determined by the
  observed regularized history;
* `D ⊆ (S_x ∖ G) ∪ (S_x ∩ θ^{−m}{window event without regularity})` (`fve_D_incl_bad`);
* `μ(S_x ∖ G)` is superpolynomially small times `μ(S_x)` (eq. `lc-small-strip`, translate form,
  `fve_D_strip_bound`, `fve_D_ev_strip`); the fresh word is independent of `x`; the window
  event without regularity has probability `≤ q' K₃ Λ_n(√Δ) L³` (`fve_D_bad_bound`, from GSII
  Prop. 4.4 items 1 and 3);
* `μ(E ∩ D) ≤ C_B L^{−3} μ(D)` (`fve_D_regsum` with the last assertion of result 35);
* divide by the lower bound `μ(E ∩ S_x) ≥ c Λ_n(√Δ) μ(S_x)` of result 31, with
  `Λ_n(√Δ) ≥ c₀ n^{−4}` (`fve_D_Lam_lower`).

The hypotheses `hF` (few flexible orders) and `h30` of the task signature are not needed: the
flexible-order control enters through the `H_n(B)` box of result 35 and the box of the history.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_D_real_union (p : unitInterval) (A B : Set Seq) :
    (mu p (A ∪ B)).toReal ≤ (mu p A).toReal + (mu p B).toReal := by
  rw [← ENNReal.toReal_add (by finiteness) (by finiteness)]
  exact ENNReal.toReal_mono (by finiteness) (measure_union_le A B)

lemma fve_D_real_mono (p : unitInterval) {A B : Set Seq} (h : A ⊆ B) :
    (mu p A).toReal ≤ (mu p B).toReal :=
  ENNReal.toReal_mono (by finiteness) (measure_mono h)

variable {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Proposition `lc-final-diameter`** (result 36, tex l.3702-3756). -/
theorem fve_lc_final_diameter (hP : fve_Prem) (hpar : fve_Params p ν ξ ε₀ ε₁)
    (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀) (hPot2 : fve_Potter (psi2 p))
    (_hF : fve_FewF p ν) (_h30 : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁) (h31 : fve_Stmt31 p ψ₀ ν ξ ε₀ ε₁)
    (h35 : fve_Stmt35 p ν ξ ε₀ ε₁) : fve_Stmt36 p ν ξ ε₀ ε₁ := by
  obtain ⟨hp0, hp1, hμν, hν2, hνξ, hξ1, hε₀, hε₁⟩ := hpar
  intro C hC q hq
  have hμ1 := GMS.coneMu_lt_one hp0
  have hμ2 : 1 / 2 < GMS.coneMu p := by linarith
  have hν0 : 0 < ν := by linarith
  have hξ0 : 0 < ξ := by linarith
  have hC0 : 0 < C := by linarith
  -- the regularized time (buffer exponent 3, `ε₂ = ε₁/2`)
  obtain ⟨Creg, -, L₀, hregz⟩ := fvd_shield_regularize hP.SC hP.LC hP.RWT hP.Harris hP.Gap hp0
    hp1 (ε₁ := ε₁) (ε₂ := ε₁ / 2) (M := 3) (by positivity) (by linarith) (by norm_num)
  obtain ⟨B, hB, CB, hCB, h35'⟩ := h35 (ε₁ / 2) (by positivity) (by linarith) Creg C hC (q / 3)
    (by positivity)
  obtain ⟨c31, hc31, h31'⟩ := h31 C hC
  set R₀ : ℕ := ⌈B⌉₊ + 1 with hR₀def
  have hR₀ : 1 ≤ R₀ := by omega
  have hR₀B : B + 1 ≤ (R₀ : ℝ) := by
    rw [hR₀def]; push_cast; linarith [Nat.le_ceil B]
  obtain ⟨K₃, hK₃, hbad⟩ := fve_D_bad_bound hP hp0 hp1 ξ hψ hPot0 hPot2 hε₁ (C₀ := 2 * C)
    (by linarith) R₀ hR₀
  obtain ⟨c₀, hc₀, tΛ, -, hΛ⟩ := fve_D_Lam_lower ξ hψ hPot0 hPot2 hp0 hμ2
  set q' : ℝ := q * c31 / (6 * CB * K₃) with hq'
  have hq'0 : 0 < q' := by positivity
  obtain ⟨Ac, hAc, T₀, hbad'⟩ := hbad q' hq'0
  obtain ⟨C₁s, C₂s, hC₁s, hC₂s, hstrip⟩ := fve_D_strip_bound p
  refine ⟨4 * Ac + 2, by positivity, fun δ hδ hδ2 => ?_⟩
  obtain ⟨n35, h35δ⟩ := h35' δ hδ hδ2
  obtain ⟨n31, h31δ⟩ := h31' δ hδ hδ2
  set η : ℝ := q * c31 * c₀ / (6 * (1 + CB)) with hη
  have hη0 : 0 < η := by positivity
  have hev := ((((((eventually_ge_atTop (max (max n35 n31) 1)).and
    (fve_D_ev_L_ge hξ0 ((max (max L₀ T₀) tΛ : ℕ) : ℝ))).and
    (fve_D_ev_nu hν0.le (by linarith : ν < ξ / 2) (by linarith : (0 : ℝ) ≤ C + 2))).and
    (fve_D_ev_sqrt hξ1 hδ (4 * C * R₀))).and
    (fve_D_ev_time hξ0.le hξ1 hδ hε₁)).and
    (fve_D_ev_strip hξ0.le hξ1 hδ (by positivity : (0 : ℝ) < 1 / ε₁ + 2) hC₁s hC₂s hη0))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn l hl hlpar x hxm hbox => ?_⟩
  obtain ⟨⟨⟨⟨⟨hn1, hLbig⟩, hLnu⟩, hLsq⟩, hLtime⟩, hLstrip⟩ := hn₀ n hn
  -- notation and elementary facts
  set L := fve_L ξ n with hLdef
  set m := fve_m δ n with hmdef
  set Δ := n - m with hΔdef
  set K := ⌈(L : ℝ) ^ 2 / ε₁⌉₊ with hKdef
  set F := ⌈C * (n : ℝ) ^ ν⌉₊ with hFdef
  set R := R₀ * L with hRdef
  have hn35 : n35 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn1
  have hn31 : n31 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn1
  have hn1' : 1 ≤ n := le_trans (le_max_right _ _) hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have hLbigN : max (max L₀ T₀) tΛ ≤ L := by exact_mod_cast hLbig
  have hL₀ : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbigN
  have hT₀ : T₀ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbigN
  have htΛ : tΛ ≤ L := le_trans (le_max_right _ _) hLbigN
  have hνpos : 0 ≤ (n : ℝ) ^ ν := by positivity
  have hCnu : 0 ≤ (C + 2) * (n : ℝ) ^ ν := mul_nonneg (by linarith) hνpos
  have hL1R : (1 : ℝ) ≤ L := by linarith
  have hL1 : 1 ≤ L := by exact_mod_cast hL1R
  obtain ⟨hmn, hΔlo, hΔhi⟩ := fve_D_Delta hδ (by linarith : δ < 1) n
  have hδn : 0 < δ * n := by positivity
  have hsδn : 0 < √(δ * n) := Real.sqrt_pos.2 hδn
  have hK1 : (L : ℝ) ^ 2 / ε₁ ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ (L : ℝ) ^ 2 / ε₁ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK1N : 1 ≤ K := by
    have : (0 : ℝ) < (L : ℝ) ^ 2 / ε₁ := by positivity
    exact Nat.one_le_iff_ne_zero.2 (fun h => by rw [h] at hK1; push_cast at hK1; linarith)
  have hKΔR : (K : ℝ) + 1 ≤ Δ := by
    linarith
  have hKΔ : K + 1 ≤ n - x.length := by
    rw [hxm]; exact_mod_cast hKΔR
  have hFR : (F : ℝ) ≤ C * (n : ℝ) ^ ν + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hFL : F ≤ L := by
    have : (F : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hRR : (R : ℝ) = R₀ * L := by rw [hRdef]; push_cast; ring
  have hR1 : B * L + F ≤ (R : ℝ) := by
    rw [hRR]; have : (F : ℝ) ≤ L := by exact_mod_cast hFL
    have := mul_le_mul_of_nonneg_right hR₀B (Nat.cast_nonneg (α := ℝ) L)
    linarith
  have hR2 : B * L + (C + 2) * (n : ℝ) ^ ν ≤ (R : ℝ) := by
    rw [hRR]
    have := mul_le_mul_of_nonneg_right hR₀B (Nat.cast_nonneg (α := ℝ) L)
    linarith
  have hsΔ1 : √(δ * n) ≤ √(Δ : ℝ) := Real.sqrt_le_sqrt hΔlo
  have hsΔ2 : √(Δ : ℝ) ≤ 2 * √(δ * n) := by
    have e4 : √(4 * (δ * n)) = 2 * √(δ * n) := by
      rw [Real.sqrt_mul' _ hδn.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← e4]
    apply Real.sqrt_le_sqrt; linarith
  obtain ⟨hxb, hh1, hh2, hc1, hc2, hfx⟩ := hbox
  have hfxF : (fve_f x : ℝ) ≤ F := le_trans hfx (Nat.le_ceil _)
  -- the regularized time and results 35, 31
  obtain ⟨πt, hπt⟩ := hregz L hL₀ (fve_a ξ ε₁ n)
  obtain ⟨h35a, h35b⟩ := h35δ n hn35 πt hπt l hl hlpar
  have hA35 := h35a x hxm ⟨hxb, hh1, hh2, hc1, hc2, hfx⟩
  have hA31 := h31δ n hn31 l hl hlpar x hxm ⟨hxb, hh1, hh2, hc1, hc2, hfx⟩
  -- the sets
  set E := fve_E ξ ε₁ n l
  set Sx := fve_S x
  set Gs := fve_D_strip (n - K) n (√(δ * n))
  set n' := Δ + R ^ 2
  set k' := R ^ 2 + K
  set Bad := cornerE n' k' R (fve_h x + F) (fve_c x + F) \
    fve_D_Reg n' k' R (fve_h x + F) (fve_c x + F) Ac
  set T2 : ℝ := (4 * Ac + 1) * √(δ * n)
  set SJ : Set Seq := {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X}
  set D2 : Set Seq := {X | X ∈ SJ ∧ X ∈ Sx ∧ πt X < n ∧
    fve_Hbox ν ξ ε₁ C B n (segment X (-(πt X : ℤ)) (-1)) ∧
    ∃ j, x.length ≤ j ∧ j ≤ πt X ∧ T2 < ((window X (-(j : ℤ)) (-(x.length : ℤ) - 1)).length : ℝ)}
  set Good : Set Seq := {X | ∀ j : ℕ, m ≤ j → j ≤ n →
    ((window X (-(j : ℤ)) (-(m : ℤ) - 1)).length : ℝ) ≤ (4 * Ac + 2) * √(δ * n)}
  -- the corner bound
  have hΔeq : n - x.length = Δ := by rw [hxm]
  have hhx1 : √(Δ : ℝ) / (2 * C) ≤ fve_h x := by
    refine le_trans ?_ hh1
    rw [div_le_div_iff₀ (by positivity) hC0]
    have := mul_le_mul_of_nonneg_right hsΔ2 hC0.le; linarith
  have hcx1 : √(Δ : ℝ) / (2 * C) ≤ fve_c x := by
    refine le_trans ?_ hc1
    rw [div_le_div_iff₀ (by positivity) hC0]
    have := mul_le_mul_of_nonneg_right hsΔ2 hC0.le; linarith
  have hCΔ := mul_le_mul_of_nonneg_left hsΔ1 hC0.le
  have hCΔ0 : 0 ≤ C * √(Δ : ℝ) := by positivity
  have hhx2 : (fve_h x : ℝ) ≤ 2 * C * √(Δ : ℝ) := by linarith
  have hcx2 : (fve_c x : ℝ) ≤ 2 * C * √(Δ : ℝ) := by linarith
  obtain ⟨hBadP, hAc2⟩ := hbad' n Δ K F (fve_h x) (fve_c x) hT₀ hK1N hK2
    (by have : (K : ℝ) ≤ Δ := by linarith
        exact_mod_cast this) hFL
    (by linarith) hhx1 hhx2 hcx1 hcx2
  -- (M2) the strip
  have hstripx := hstrip x (n - K) n (by omega) (by omega) (√(δ * n)) hsδn
  rw [show n - (n - K) = K by omega] at hstripx
  have hεG := hLstrip K hK1N (fve_D_K_le hξ0.le hε₁ hn1')
  set εG : ℝ := ((K + 1 : ℕ) : ℝ) ^ 2 * (C₁s * Real.exp (-(C₂s * (√(δ * n) / (2 * √(K : ℝ))))))
  have hεG0 : 0 ≤ εG := by positivity
  -- (M3) fresh word without regularity
  have hM3 : (mu p (Sx ∩ ep5R_sh x.length ⁻¹' Bad)).toReal ≤
      (mu p Sx).toReal * (q' * K₃ * (fve_Lam p ψ₀ ξ n Δ * (L : ℝ) ^ 3)) := by
    have h1 := fve_D_hist_fresh p x (fve_D_depOn_bad n' k' R (fve_h x + F) (fve_c x + F) Ac)
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_mul] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    exact hBadP
  -- the deterministic inclusions
  have hT2 : Ac * √(n' : ℝ) + √(δ * n) ≤ T2 := by
    have : Ac * √(n' : ℝ) ≤ 2 * Ac * √(Δ : ℝ) := by
      exact hAc2
    have h2 := mul_le_mul_of_nonneg_left hsΔ2 (by positivity : (0 : ℝ) ≤ 2 * Ac)
    linarith
  have hD2sub : D2 ⊆ (Sx ∩ Gsᶜ) ∪ (Sx ∩ ep5R_sh x.length ⁻¹' Bad) := by
    rintro X ⟨-, hX, hσ, hw, hj⟩
    by_cases hG : X ∈ Gs
    · right
      have := fve_D_incl_bad x hxb hfxF hK1 hKΔ hR1 hR2 (by rw [hΔeq]; exact hT2) πt X hX hσ hw hG hj
      rw [hΔeq] at this
      exact ⟨hX, this⟩
    · left; exact ⟨hX, hG⟩
  have hHBsub : E ∩ Sx ∩ fve_HB ν ξ ε₁ C B n πt ⊆ ((E ∩ Sx ∩ Good) ∪ (Sx ∩ Gsᶜ)) ∪ (E ∩ D2) := by
    rintro X ⟨⟨hE, hX⟩, hπ, hσ, hw⟩
    by_cases hG : X ∈ Gs
    · by_cases hD : X ∈ D2
      · right; exact ⟨hE, hD⟩
      · left; left
        refine ⟨⟨hE, hX⟩, ?_⟩
        have hnot : ∀ j, x.length ≤ j → j ≤ πt X →
            ((window X (-(j : ℤ)) (-(x.length : ℤ) - 1)).length : ℝ) ≤ T2 := by
          intro j hj1 hj2
          by_contra hc
          push Not at hc
          exact hD ⟨hπ, hX, hσ, hw, j, hj1, hj2, hc⟩
        have := fve_D_incl_good x hxb hfxF hK1 hKΔ hR1 hR2 πt X hX hσ hw hG hnot
        intro j hj1 hj2
        rw [← hxm] at hj1 ⊢
        have h := this j hj1 hj2
        linarith
    · left; right; exact ⟨hX, hG⟩
  -- (M4) completion bound for `D2` (determined by the observed regularized history)
  have hReg := hπt.2.2.1
  have hM4 : (mu p (E ∩ D2)).toReal ≤ CB * (L : ℝ) ^ (-3 : ℝ) * (mu p D2).toReal := by
    apply fve_D_regsum p hReg E D2 (fun X hX => hX.1) _ (by positivity)
    · intro X hX
      exact h35b _ hX.2.2.2.1
    · intro X hX X' hX' hseg
      obtain ⟨-, hXS, hσ, hw, j, hj1, hj2, hlt⟩ := hX
      have hτ : πt X' = πt X := by
        rw [← fvd_R_segment_length X' (πt X'), hseg, fvd_R_segment_length]
      rw [hτ] at hseg
      have hagree := (fvd_R_segment_eq_iff (πt X)).1 hseg
      obtain ⟨hmσ, -, -⟩ := fve_D_window_event (R := R) X x hXS hxb hfxF hw hσ hK1 hKΔ hR1 hR2
      refine ⟨hX', ?_, by rw [hτ]; exact hσ, by rw [hτ, hseg]; exact hw, j, hj1,
        by rw [hτ]; exact hj2, ?_⟩
      · exact (fvd_R_segDep x X' X (fun i hi => hagree i (by
          simp only [Finset.mem_Icc] at hi ⊢; omega))).2 hXS
      · rw [window_congr_Icc (fun i hi => hagree i (by
          simp only [Finset.mem_Icc] at hi ⊢; omega))]
        exact hlt
  -- the scale
  have hL2n : L ^ 2 ≤ n := by
    have h1 := fve_D_L_sq_le ξ n
    have h2 : (n : ℝ) ^ ξ ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hnR hξ1.le
    exact_mod_cast h1.trans h2
  have hLΔ : L ^ 2 ≤ Δ := by
    have hCR : (1 : ℝ) ≤ 4 * C * R₀ := by
      have := mul_le_mul (by linarith : (1 : ℝ) ≤ 4 * C) (by exact_mod_cast hR₀ : (1 : ℝ) ≤ R₀)
        zero_le_one (by linarith)
      linarith
    have h1 : (L : ℝ) ≤ √(δ * n) :=
      le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hCR) hLsq
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt hδn.le] at h2
    exact_mod_cast h2.trans hΔlo
  have hΛ0 := hΛ n Δ (le_trans htΛ (le_trans (Nat.le_self_pow (by norm_num) L) hLΔ))
    (by omega) (le_trans htΛ (Nat.le_self_pow (by norm_num) L)) hL2n
  set Λ := fve_Lam p ψ₀ ξ n Δ
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hΛpos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ0
  -- final computation
  set PS := (mu p Sx).toReal
  set PE := (mu p (E ∩ Sx)).toReal
  set PG := (mu p (E ∩ Sx ∩ Good)).toReal
  have hPS : 0 ≤ PS := ENNReal.toReal_nonneg
  have hPE : 0 ≤ PE := ENNReal.toReal_nonneg
  have hM6 := (fve_D_real_mono p hHBsub).trans ((fve_D_real_union p _ _).trans
    (add_le_add (fve_D_real_union p _ _) le_rfl))
  have hM5 := (fve_D_real_mono p hD2sub).trans (fve_D_real_union p _ _)
  have hL3 : (L : ℝ) ^ (-3 : ℝ) * (L : ℝ) ^ 3 = 1 := by
    rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp
  have hL3le : (L : ℝ) ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1R (by norm_num)
  have hL30 : 0 ≤ (L : ℝ) ^ (-3 : ℝ) := by positivity
  have hstripx' : (mu p (Sx ∩ Gsᶜ)).toReal ≤ εG * PS := hstripx
  have hq'K : CB * q' * K₃ = q * c31 / 6 := by rw [hq']; field_simp
  have hεGΛ : (1 + CB) * εG ≤ q * c31 / 6 * Λ := by
    have h1 : εG ≤ η / (n : ℝ) ^ 4 := hεG
    have h2 : (1 + CB) * (η / (n : ℝ) ^ 4) = q * c31 / 6 * (c₀ / (n : ℝ) ^ 4) := by
      rw [hη]; field_simp
    calc (1 + CB) * εG ≤ (1 + CB) * (η / (n : ℝ) ^ 4) := by gcongr
      _ = _ := h2
      _ ≤ q * c31 / 6 * Λ := by gcongr
  -- assemble
  have hD2b : (mu p (E ∩ D2)).toReal ≤ CB * εG * PS + q * c31 / 6 * Λ * PS := by
    have h1 : (mu p D2).toReal ≤ εG * PS + PS * (q' * K₃ * (Λ * (L : ℝ) ^ 3)) := by
      linarith
    calc (mu p (E ∩ D2)).toReal ≤ CB * (L : ℝ) ^ (-3 : ℝ) * (mu p D2).toReal := hM4
      _ ≤ CB * (L : ℝ) ^ (-3 : ℝ) * (εG * PS + PS * (q' * K₃ * (Λ * (L : ℝ) ^ 3))) := by
          gcongr
      _ = CB * (L : ℝ) ^ (-3 : ℝ) * εG * PS +
            (CB * q' * K₃) * Λ * PS * ((L : ℝ) ^ (-3 : ℝ) * (L : ℝ) ^ 3) := by ring
      _ ≤ CB * 1 * εG * PS + (CB * q' * K₃) * Λ * PS * 1 := by
          rw [hL3]; gcongr
      _ = _ := by rw [hq'K]; ring
  have hfin : (1 - q / 3) * PE ≤ PG + (q / 3) * PE := by
    have h1 : (1 - q / 3) * PE ≤ PG + εG * PS + (mu p (E ∩ D2)).toReal := by linarith [hA35, hM6, hstripx']
    have h2 : (1 + CB) * εG * PS ≤ q * c31 / 6 * Λ * PS := mul_le_mul_of_nonneg_right hεGΛ hPS
    have h3 : c31 * Λ * PS ≤ PE := hA31
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ q / 3)
    linarith
  linarith [mul_nonneg hq.le hPE]

end FV
