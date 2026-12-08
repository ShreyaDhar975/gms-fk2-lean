import FV.LargeBlockMain
import GMSFK2.EmptyProb

/-!
# FV §10, Proposition 38 (`prop:large-block`, l.3846-3862; proof l.4208-4253, l.4366-4381)

For every `q > 0` there are `a, ε, a' > 0` such that for all large `n`,
`P(E_n ∩ LB_n) ≥ (1 - q) P(E_n)` (i.e. `Q_n[LB_n] ≥ 1 - q`), where `LB_n = fvl_LB` is the
event: `i = ι_n(a) > 0`, the shifted word `X_{φ(i)} ⋯ X_{i-1}` satisfies `ℰ_m^l(ε)` and
`a' m^{ξ/2} ≤ l ≤ a'^{-1} m^{ξ/2}` (`r_n = ⌊n^ξ⌋`).

Proof.
1. Amplification (Lemma 40, `fvl_a_amp_A_Q`, with Lemma 39 `fvl_l_local`, `η = u`): outside
   `Q_n`-probability `n^{-1}`, `#S_n ≥ K := (1-u)(1-2u)(2n - r_n)`; on the a.s. set `AllM`,
   `#S_n ≤ #𝒟_n` (`fvl_m_SA_le`, via `fvl_g_A_local` and `fvl_good_D`).
2. Double counting and the uniform root (Lemma 41): `K · P(E_n, #𝒟_n ≥ K) ≤
   Σ_e P(E_n ∩ 𝒟_n(e)) ≤ 2n P(E_n ∩ 𝒟_n(0))` (`fvl_m_sum_ge`, `fvl_m_reroot_le`).
3. On `E_n ∩ 𝒟_n(0)`, Lemmas 42 and 43 give `LB_n` with `a' = a/4` (`fvl_m_LB`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- Step 3: Lemmas 42 and 43 at the root. -/
lemma fvl_m_LB {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → 2 ≤ (n : ℝ) ^ ξ →
      ⌊(n : ℝ) ^ ξ⌋₊ < n →
      ∀ X : Seq, fvl_closed (2 * n) X → fvl_D (2 * n) X ⌊(n : ℝ) ^ ξ⌋₊ a b 0 →
        fvl_LB (2 * n) ⌊(n : ℝ) ^ ξ⌋₊ a ε ξ (a / 4) X := by
  obtain ⟨ε, hε, n₀, hW⟩ := fvl_witness hb hξ0 hξ1
  refine ⟨ε, hε, n₀, fun n hn hn1 hy2 hrn X hX hD => ?_⟩
  obtain ⟨i0, i1, hI, hOK, hpos, hF1, hd1, hm, hlt, hN1, hN2, hbl, hmax⟩ :=
    fvl_reroot_ident hn1 (by omega) hX hD
  have hc : ((i0.toNat : ℕ) : ℤ) = i0 := Int.toNat_of_nonneg hpos.le
  obtain ⟨-, -, hF0, hd0, hN0, hq, -⟩ := hOK
  rw [hc] at hF0 hd0 hN0 hq
  have hEm := hW n hn (fvl_hat (2 * n) X) i0 i1 (fvl_t_allM hX) hF0 hd0 hF1 hd1 hm hlt hmax
    hN1 hN2 hbl
  unfold fvl_LB fvl_m
  rw [hI]
  refine ⟨by omega, hEm, ?_⟩
  set r := ⌊(n : ℝ) ^ ξ⌋₊ with hr
  set m := (i0 - mOf (fvl_hat (2 * n) X) i0).toNat with hmdef
  set l := fvl_ell (fvl_hat (2 * n) X) i0 with hl
  have hmZ : (m : ℤ) = i0 - mOf (fvl_hat (2 * n) X) i0 := by rw [hmdef]; push_cast at hN0; omega
  have hnm : n ≤ m := by push_cast at hN0 hN2; omega
  have hm2 : m ≤ 2 * n := by push_cast at hN0 hN2; omega
  obtain ⟨hq1, hq2⟩ := hq
  push_cast at hq1 hq2
  rw [add_sub_cancel_right] at hq1 hq2
  set y := (n : ℝ) ^ ξ with hy
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr1 : (r : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hr2 : y - 1 < r := Nat.sub_one_lt_floor y
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set v := (m : ℝ) ^ (ξ / 2) with hv
  have hv0 : 0 ≤ v := by positivity
  have hvsq : v ^ 2 = (m : ℝ) ^ ξ := fvl_w_rpow_sq hm0 ξ
  have hym : y ≤ (m : ℝ) ^ ξ := Real.rpow_le_rpow hn0 (by exact_mod_cast hnm) hξ0.le
  have hm2y : (m : ℝ) ^ ξ ≤ 2 * y := by
    calc (m : ℝ) ^ ξ ≤ ((2 : ℝ) * n) ^ ξ :=
          Real.rpow_le_rpow hm0 (by exact_mod_cast hm2) hξ0.le
      _ = 2 ^ ξ * y := Real.mul_rpow (by norm_num) hn0
      _ ≤ 2 ^ (1 : ℝ) * y := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ1.le) (by linarith)
      _ = 2 * y := by rw [Real.rpow_one]
  have hs0 := Real.sqrt_nonneg (r : ℝ)
  have hss := Real.sq_sqrt hr0
  have hsv : Real.sqrt r ≤ v := by
    rw [← Real.sqrt_sq hv0]; exact Real.sqrt_le_sqrt (by rw [hvsq]; linarith)
  have hvs : v ≤ 4 * Real.sqrt r := by nlinarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  refine ⟨by nlinarith, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have : (l : ℝ) * a ≤ Real.sqrt r := by rwa [le_div_iff₀ ha] at hq2
  nlinarith

/-- **Proposition 38 (`prop:large-block`)**, in the unnormalized form
`(1 - q) P(E_n) ≤ P(E_n ∩ LB_n)` (i.e. `Q_n[LB_n] ≥ 1 - q`), given the centered local estimate
`fvl_l_Centered p` (Lemma 39) and a polynomial lower bound on `P(E_n)`. -/
theorem fvl_large_block (hR : Imported.SheffieldReroot) (p : unitInterval) (hp0 : 0 < (p:ℝ))
    (hp1 : (p:ℝ) < 1/2) (hC : fvl_l_Centered p)
    (hE : ∃ κ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      C * (n:ℝ) ^ (-κ) ≤ (mu p (GMS.FK2.EmptyEvent n)).toReal)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ q > 0, ∃ a ε a' : ℝ, 0 < a ∧ 0 < ε ∧ 0 < a' ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 - q) * mu p (GMS.FK2.EmptyEvent n) ≤
        mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_LB (2*n) ⌊(n:ℝ)^ξ⌋₊ a ε ξ a' X}) := by
  intro q hq
  set q' := min q (1 / 2) with hq'
  have hq'0 : 0 < q' := lt_min hq (by norm_num)
  have hq'1 : q' ≤ 1 / 2 := min_le_right _ _
  have hq'q : q' ≤ q := min_le_left _ _
  set u := q' / 8 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by linarith
  obtain ⟨a, b, ha, hb, r₀, hL⟩ := fvl_l_local p hC u hu0
  obtain ⟨ε, hε, n₀, hLB⟩ := fvl_m_LB hξ0 hξ1 ha hb
  have hamp := fvl_a_amp_A_Q p a b (fvl_g_a_Local a b) hu0 hu1 r₀ hL hξ0 hξ1 hE 1
  refine ⟨a, ε, a / 4, ha, hε, by positivity, ?_⟩
  have ht1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ξ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ => (n : ℝ) ^ ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hamp, eventually_ge_atTop (max n₀ 1), ht1.eventually_ge_atTop (16 / q'),
    ht2.eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 / q')]
    with n hA hn h1 h2 h3
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hry : (⌊(n : ℝ) ^ ξ⌋₊ : ℝ) ≤ (n : ℝ) ^ ξ := Nat.floor_le (by positivity)
  have hyn : (n : ℝ) ^ ξ * (16 / q') ≤ n := by
    have : (n : ℝ) ^ ξ * (n : ℝ) ^ (1 - ξ) = n := by
      rw [← Real.rpow_add hnpos]; simp
    calc (n : ℝ) ^ ξ * (16 / q') ≤ (n : ℝ) ^ ξ * (n : ℝ) ^ (1 - ξ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = n := this
  have hrq : (fvl_a_rn ξ n : ℝ) * 16 ≤ q' * n := by
    have : (n : ℝ) ^ ξ * 16 ≤ q' * n := by
      have e : (n : ℝ) ^ ξ * 16 = (n : ℝ) ^ ξ * (16 / q') * q' := by field_simp
      rw [e]; nlinarith
    unfold fvl_a_rn; linarith
  have hrn : fvl_a_rn ξ n < n := by
    have : (fvl_a_rn ξ n : ℝ) < n := by nlinarith
    exact_mod_cast this
  set E := GMS.FK2.EmptyEvent n with hEdef
  set r := fvl_a_rn ξ n with hrdef
  set K : ℝ := (1 - u) * (1 - 2 * u) * (2 * n - r) with hK
  set G := {X | K ≤ (fvl_m_cnt n r a b X : ℝ)} with hG
  set B := {X | (fvl_a_SA ξ n a b X : ℝ) < (1 - u) * (1 - 2 * u) * (2 * n - fvl_a_rn ξ n)}
    with hB
  set A := {Y | fvl_D (2 * n) Y r a b 0} with hAdef
  -- step 1
  have step1 : mu p E ≤ mu p (E ∩ G) + ENNReal.ofReal ((n : ℝ) ^ (-(1 : ℝ))) * mu p E := by
    have hnull : mu p {X | AllM X}ᶜ = 0 := GMS.LP.ae_allM p
    calc mu p E ≤ mu p ((E ∩ G) ∪ (E ∩ B) ∪ {X | AllM X}ᶜ) := by
          refine measure_mono fun X hX => ?_
          by_cases hAM : AllM X
          · by_cases hXB : X ∈ B
            · exact Or.inl (Or.inr ⟨hX, hXB⟩)
            · refine Or.inl (Or.inl ⟨hX, ?_⟩)
              have h := fvl_m_SA_le (ξ := ξ) (a := a) (b := b) hn1 (by omega)
                ((fvl_r_empty_iff X).1 hX) hAM
              simp only [hB, mem_ofPred_eq, not_lt] at hXB
              simp only [hG, mem_ofPred_eq]
              exact hXB.trans (by exact_mod_cast h)
          · exact Or.inr hAM
      _ ≤ mu p (E ∩ G) + mu p (E ∩ B) + mu p {X | AllM X}ᶜ :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ _ := by rw [hnull, add_zero]; gcongr
  -- step 2
  have step2 : ENNReal.ofReal K * mu p (E ∩ G) ≤ (2 * n : ℝ≥0∞) * mu p (E ∩ A) :=
    (fvl_m_sum_ge p K).trans (fvl_m_reroot_le hR p hn1)
  -- step 3
  have step3 : E ∩ A ⊆ E ∩ {X | fvl_LB (2*n) ⌊(n:ℝ)^ξ⌋₊ a ε ξ (a / 4) X} :=
    fun X ⟨hX, hD⟩ => ⟨hX, hLB n (le_of_max_le_left hn) hn1 h2 hrn X
      ((fvl_r_empty_iff X).1 hX) hD⟩
  -- real inequalities
  have hfE : mu p E ≠ ∞ := measure_ne_top _ _
  have hfG : mu p (E ∩ G) ≠ ∞ := measure_ne_top _ _
  have hfA : mu p (E ∩ A) ≠ ∞ := measure_ne_top _ _
  have hd : 2 * (r : ℝ) ≤ 2 * n := by have : (r : ℝ) < n := by exact_mod_cast hrn
                                      linarith
  have hc : 1 - 3 * u ≤ (1 - u) * (1 - 2 * u) := by nlinarith
  have hKb : (1 - q' / 2) * (2 * n) ≤ K := by
    have hd' : 2 * (n : ℝ) - q' * n / 16 ≤ 2 * n - r := by linarith
    calc (1 - q' / 2) * (2 * n) ≤ (1 - 3 * u) * (2 * n - q' * n / 16) := by
          rw [hu]; nlinarith
      _ ≤ K := mul_le_mul hc hd' (by nlinarith) (by nlinarith)
  have hK0 : 0 ≤ K := le_trans (by nlinarith) hKb
  have s1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfG,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfE⟩) step1
  rw [ENNReal.toReal_add hfG (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfE),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.rpow_neg_one] at s1
  have s2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)) hfA) step2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at s2
  rw [show (2 * (n : ℝ≥0∞)).toReal = 2 * n by simp] at s2
  set eμ := (mu p E).toReal
  set gμ := (mu p (E ∩ G)).toReal
  set αμ := (mu p (E ∩ A)).toReal
  have he0 : 0 ≤ eμ := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ gμ := ENNReal.toReal_nonneg
  have ht : (n : ℝ)⁻¹ ≤ q' / 16 := by
    rw [inv_le_iff_one_le_mul₀ hnpos]
    have := (div_le_iff₀ hq'0).1 h3
    linarith
  have ht0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hga : (1 - q' / 2) * gμ ≤ αμ := by
    have h' : (2 * n) * ((1 - q' / 2) * gμ) ≤ (2 * n) * αμ := by
      have := mul_le_mul_of_nonneg_right hKb hg0
      nlinarith
    exact le_of_mul_le_mul_left h' (by positivity)
  have hge : (1 - (n : ℝ)⁻¹) * eμ ≤ gμ := by linarith
  have hfin : (1 - q') * eμ ≤ αμ := by
    have h4 := mul_le_mul_of_nonneg_left hge (show 0 ≤ 1 - q' / 2 by linarith)
    have h5 : (1 - q') ≤ (1 - q' / 2) * (1 - (n : ℝ)⁻¹) := by nlinarith
    calc (1 - q') * eμ ≤ ((1 - q' / 2) * (1 - (n : ℝ)⁻¹)) * eμ :=
          mul_le_mul_of_nonneg_right h5 he0
      _ = (1 - q' / 2) * ((1 - (n : ℝ)⁻¹) * eμ) := by ring
      _ ≤ (1 - q' / 2) * gμ := h4
      _ ≤ αμ := hga
  calc ENNReal.ofReal (1 - q) * mu p E ≤ ENNReal.ofReal (1 - q') * mu p E := by
        gcongr
    _ = ENNReal.ofReal ((1 - q') * eμ) := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hfE]
    _ ≤ ENNReal.ofReal αμ := ENNReal.ofReal_le_ofReal hfin
    _ = mu p (E ∩ A) := ENNReal.ofReal_toReal hfA
    _ ≤ _ := measure_mono step3

/-- **Proposition 38** with the polynomial lower bound on `P(E_n)` supplied by
`GMS.FK2.thm_empty_prob` (from its imported premises). -/
theorem fvl_large_block' (hR : Imported.SheffieldReroot)
    (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
    (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)
    (hDoney : GMS.Imported.DoneyLLT) (Shi : GMS.Imported.Shimura43)
    (Shi2 : GMS.Imported.Shimura2) (Sup : GMS.Imported.BMSupport)
    (MU : GMS.Imported.MeanderUniform) (MC : GMS.Imported.MinCDFCont)
    (ML : GMS.Imported.MeanderLimit) (RT : GMS.Imported.RenewalTauberian)
    (NotMin : GMS.Imported.BMNotAtMin) (hM : GMS.FK2.Imported.ZMarkovHeatKernel)
    (p : unitInterval) (hp0 : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1/2) (hC : fvl_l_Centered p)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ q > 0, ∃ a ε a' : ℝ, 0 < a ∧ 0 < ε ∧ 0 < a' ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 - q) * mu p (GMS.FK2.EmptyEvent n) ≤
        mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_LB (2*n) ⌊(n:ℝ)^ξ⌋₊ a ε ξ a' X}) :=
  fvl_large_block hR p hp0 hp1 hC
    (fvl_a_poly_of_empty p _ _ (GMS.FK2.thm_empty_prob hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU
      MC ML RT NotMin hM p hp0 hp1)) hξ0 hξ1

end FV
