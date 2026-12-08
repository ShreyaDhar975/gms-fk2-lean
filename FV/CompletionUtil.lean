import FV.CompletionDefs

/-!
# FV chunk D2: shared utilities (Potter bounds for `ψ₀`, `ψ₂`; few flexible orders)

* `fve_potter_psi0`: Potter's bound on naturals for `ψ₀` (from `P[I > n]` antitone and slow
  variation along `n ↦ 2n`, iterated dyadically).
* `fve_potter_psi2`: the same for `ψ₂ = psi2 p` (`ψ₂(k) k^μ = ∑_{j ≤ k} P(P > j)` is monotone).
* `fve_fewF`: `P[∃ j ≤ n, f(X(−j,−1)) > n^ν] = O(n^{−A})` (from GMSI Cor 6.2 `few_F_optimal`
  for forward windows, translation invariance and a union bound).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-! ## Generic Potter bound on naturals -/

/-- Slow variation along `a ↦ 2a` on naturals, with any ratio `r > 1`. -/
lemma fve_T_sv_two {ψ : ℝ → ℝ} (hpos : ∀ t, 0 < ψ t) (hsv : IsSlowlyVarying ψ) {r : ℝ}
    (hr : 1 < r) : ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ψ ((2 * a : ℕ) : ℝ) ≤ r * ψ a ∧ ψ a ≤ r * ψ ((2 * a : ℕ) : ℝ) := by
  have hr0 : 0 < r := by linarith
  have h1 : 1 / r < 1 := by rw [div_lt_one hr0]; exact hr
  have hev := (hsv 2 two_pos).eventually (Ioo_mem_nhds h1 hr)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨⌈T⌉₊, fun a ha => ?_⟩
  have haT : T ≤ (a : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast ha)
  obtain ⟨hlo, hhi⟩ := hT a haT
  have hpa := hpos a
  have e : ((2 * a : ℕ) : ℝ) = 2 * (a : ℝ) := by push_cast; ring
  rw [e]
  rw [div_lt_iff₀ hpa] at hhi
  rw [lt_div_iff₀ hpa, div_mul_eq_mul_div, div_lt_iff₀ hr0] at hlo
  constructor <;> nlinarith

/-- **Generic Potter bound**: a positive slowly varying `ψ` which is locally comparable on
dyadic ranges `a ≤ b ≤ 2a` satisfies `fve_Potter ψ`. -/
theorem fve_T_potter_of {ψ : ℝ → ℝ} (hpos : ∀ t, 0 < ψ t) (hsv : IsSlowlyVarying ψ) (D : ℝ)
    (a₁ : ℕ) (hloc : ∀ a b : ℕ, a₁ ≤ a → a ≤ b → b ≤ 2 * a →
      ψ b ≤ D * ψ a ∧ ψ a ≤ D * ψ b) : fve_Potter ψ := by
  intro κ hκ
  have h2κ : 1 < (2 : ℝ) ^ κ := Real.one_lt_rpow (by norm_num) hκ
  obtain ⟨a₂, ha₂⟩ := fve_T_sv_two hpos hsv h2κ
  have hiter : ∀ i : ℕ, ∀ s : ℕ, a₂ ≤ s →
      ψ ((2 ^ i * s : ℕ) : ℝ) ≤ ((2 : ℝ) ^ κ) ^ i * ψ s ∧
        ψ s ≤ ((2 : ℝ) ^ κ) ^ i * ψ ((2 ^ i * s : ℕ) : ℝ) := by
    intro i s hs
    induction i with
    | zero => simp
    | succ i ih =>
      have hle : a₂ ≤ 2 ^ i * s := le_trans hs (Nat.le_mul_of_pos_left _ (by positivity))
      obtain ⟨h1, h2⟩ := ha₂ _ hle
      rw [show 2 ^ (i + 1) * s = 2 * (2 ^ i * s) by ring, pow_succ]
      have hq : 0 ≤ ((2 : ℝ) ^ κ) ^ i := by positivity
      have hq' : 0 < (2 : ℝ) ^ κ := by positivity
      constructor
      · calc ψ ((2 * (2 ^ i * s) : ℕ) : ℝ) ≤ 2 ^ κ * ψ ((2 ^ i * s : ℕ) : ℝ) := h1
          _ ≤ 2 ^ κ * (((2 : ℝ) ^ κ) ^ i * ψ s) := mul_le_mul_of_nonneg_left ih.1 hq'.le
          _ = _ := by ring
      · calc ψ s ≤ ((2 : ℝ) ^ κ) ^ i * ψ ((2 ^ i * s : ℕ) : ℝ) := ih.2
          _ ≤ ((2 : ℝ) ^ κ) ^ i * (2 ^ κ * ψ ((2 * (2 ^ i * s) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hq
          _ = _ := by ring
  have hD : 0 ≤ D := by
    obtain ⟨h, -⟩ := hloc (max a₁ 1) (max a₁ 1) (le_max_left _ _) le_rfl (by omega)
    have := hpos (max a₁ 1 : ℕ)
    nlinarith
  refine ⟨max D 1, le_max_right _ _, max (max a₁ a₂) 1, fun s t hs hst => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  have hsa₁ : a₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hsa₂ : a₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  set i := Nat.log 2 (t / s) with hi
  have hpos' : 0 < t / s := Nat.div_pos hst (by omega)
  have hlo : 2 ^ i ≤ t / s := Nat.pow_log_le_self 2 hpos'.ne'
  have hhi : t / s < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have ha_le : 2 ^ i * s ≤ t := le_trans (Nat.mul_le_mul_right s hlo) (Nat.div_mul_le_self t s)
  have ht_le : t ≤ 2 * (2 ^ i * s) := by
    have h1 : t < (t / s + 1) * s := by
      have := Nat.lt_div_mul_add (a := t) (b := s) (by omega)
      linarith
    have h2 : (t / s + 1) * s ≤ 2 ^ (i + 1) * s := Nat.mul_le_mul_right s hhi
    rw [pow_succ] at h2; nlinarith
  obtain ⟨hl1, hl2⟩ := hloc (2 ^ i * s) t (le_trans hsa₁ (Nat.le_mul_of_pos_left _ (by positivity)))
    ha_le ht_le
  obtain ⟨hd1, hd2⟩ := hiter i s hsa₂
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs1
  have hpow : ((2 : ℝ) ^ κ) ^ i ≤ ((t : ℝ) / s) ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    apply Real.rpow_le_rpow (by positivity) _ hκ.le
    rw [le_div_iff₀ hsr]; exact_mod_cast ha_le
  have hq : 0 ≤ ((2 : ℝ) ^ κ) ^ i := by positivity
  have hψs := (hpos s).le
  have hψt := (hpos t).le
  have hψa := (hpos ((2 ^ i * s : ℕ) : ℝ)).le
  have hDm : D ≤ max D 1 := le_max_left _ _
  constructor
  · calc ψ t ≤ D * ψ ((2 ^ i * s : ℕ) : ℝ) := hl1
      _ ≤ D * (((2 : ℝ) ^ κ) ^ i * ψ s) := mul_le_mul_of_nonneg_left hd1 hD
      _ ≤ max D 1 * (((t : ℝ) / s) ^ κ * ψ s) :=
        mul_le_mul hDm (mul_le_mul_of_nonneg_right hpow hψs) (by positivity) (by positivity)
      _ = _ := by ring
  · calc ψ s ≤ ((2 : ℝ) ^ κ) ^ i * ψ ((2 ^ i * s : ℕ) : ℝ) := hd2
      _ ≤ ((2 : ℝ) ^ κ) ^ i * (D * ψ t) := mul_le_mul_of_nonneg_left hl2 hq
      _ ≤ ((t : ℝ) / s) ^ κ * (max D 1 * ψ t) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_right hDm hψt) (by positivity) (by positivity)
      _ = _ := by ring

/-- Local comparability, case `ψ = U·G` with `U` antitone, `G` monotone, `G(2a) ≤ 2G(a)`. -/
lemma fve_T_loc_anti {ψ : ℝ → ℝ} (hpos : ∀ t, 0 < ψ t) (hsv : IsSlowlyVarying ψ)
    (U G : ℕ → ℝ) (hU0 : ∀ n, 1 ≤ n → 0 ≤ U n) (hG0 : ∀ n, 1 ≤ n → 0 ≤ G n)
    (hU : ∀ a b, 1 ≤ a → a ≤ b → U b ≤ U a) (hG : ∀ a b, 1 ≤ a → a ≤ b → G a ≤ G b)
    (hG2 : ∀ a, 1 ≤ a → G (2 * a) ≤ 2 * G a) (hψ : ∀ n : ℕ, 1 ≤ n → ψ n = U n * G n) :
    ∃ a₁ : ℕ, ∀ a b : ℕ, a₁ ≤ a → a ≤ b → b ≤ 2 * a → ψ b ≤ 4 * ψ a ∧ ψ a ≤ 4 * ψ b := by
  obtain ⟨a₀, ha₀⟩ := fve_T_sv_two hpos hsv (r := 2) (by norm_num)
  refine ⟨max a₀ 1, fun a b ha hab hb2 => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have hb1 : 1 ≤ b := le_trans ha1 hab
  have h2a : 1 ≤ 2 * a := by omega
  have hψa := hpos a
  have hψb := hpos b
  rw [hψ a ha1, hψ b hb1]
  have e := (ha₀ a (le_trans (le_max_left _ _) ha)).2
  rw [hψ a ha1, hψ (2 * a) h2a] at e
  have u1 := hU a b ha1 hab
  have u2 := hU b (2 * a) hb1 hb2
  have g1 := hG b (2 * a) hb1 hb2
  have g2 := hG2 a ha1
  have g3 := hG a b ha1 hab
  have := hU0 a ha1; have := hU0 b hb1; have := hU0 (2 * a) h2a
  have := hG0 a ha1; have := hG0 b hb1; have := hG0 (2 * a) h2a
  constructor
  · calc U b * G b ≤ U a * G (2 * a) := mul_le_mul u1 g1 (by assumption) (hU0 a ha1)
      _ ≤ U a * (2 * G a) := mul_le_mul_of_nonneg_left g2 (hU0 a ha1)
      _ ≤ 4 * (U a * G a) := by nlinarith [mul_nonneg (hU0 a ha1) (hG0 a ha1)]
  · calc U a * G a ≤ 2 * (U (2 * a) * G (2 * a)) := e
      _ ≤ 2 * (U b * (2 * G a)) := by
          have := mul_le_mul u2 g2 (hG0 _ h2a) (hU0 b hb1); linarith
      _ ≤ 4 * (U b * G b) := by
          have := mul_le_mul_of_nonneg_left g3 (hU0 b hb1); nlinarith

/-- Local comparability, case `ψ = U·G` with `U` monotone, `G` antitone, `G(a) ≤ 2G(2a)`. -/
lemma fve_T_loc_mono {ψ : ℝ → ℝ} (hpos : ∀ t, 0 < ψ t) (hsv : IsSlowlyVarying ψ)
    (U G : ℕ → ℝ) (hU0 : ∀ n, 1 ≤ n → 0 ≤ U n) (hG0 : ∀ n, 1 ≤ n → 0 ≤ G n)
    (hU : ∀ a b, 1 ≤ a → a ≤ b → U a ≤ U b) (hG : ∀ a b, 1 ≤ a → a ≤ b → G b ≤ G a)
    (hG2 : ∀ a, 1 ≤ a → G a ≤ 2 * G (2 * a)) (hψ : ∀ n : ℕ, 1 ≤ n → ψ n = U n * G n) :
    ∃ a₁ : ℕ, ∀ a b : ℕ, a₁ ≤ a → a ≤ b → b ≤ 2 * a → ψ b ≤ 4 * ψ a ∧ ψ a ≤ 4 * ψ b := by
  obtain ⟨a₀, ha₀⟩ := fve_T_sv_two hpos hsv (r := 2) (by norm_num)
  refine ⟨max a₀ 1, fun a b ha hab hb2 => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have hb1 : 1 ≤ b := le_trans ha1 hab
  have h2a : 1 ≤ 2 * a := by omega
  rw [hψ a ha1, hψ b hb1]
  have e := (ha₀ a (le_trans (le_max_left _ _) ha)).1
  rw [hψ a ha1, hψ (2 * a) h2a] at e
  have u1 := hU a b ha1 hab
  have u2 := hU b (2 * a) hb1 hb2
  have g1 := hG b (2 * a) hb1 hb2
  have g2 := hG2 a ha1
  have g3 := hG a b ha1 hab
  have := hU0 a ha1; have := hU0 b hb1; have := hU0 (2 * a) h2a
  have := hG0 a ha1; have := hG0 b hb1; have := hG0 (2 * a) h2a
  constructor
  · calc U b * G b ≤ U (2 * a) * G a := mul_le_mul u2 g3 (hG0 b hb1) (hU0 _ h2a)
      _ ≤ U (2 * a) * (2 * G (2 * a)) := mul_le_mul_of_nonneg_left g2 (hU0 _ h2a)
      _ = 2 * (U (2 * a) * G (2 * a)) := by ring
      _ ≤ 2 * (2 * (U a * G a)) := by linarith
      _ = 4 * (U a * G a) := by ring
  · calc U a * G a ≤ U b * (2 * G (2 * a)) := mul_le_mul u1 g2 (hG0 a ha1) (hU0 b hb1)
      _ ≤ U b * (2 * G b) := by
          have := mul_le_mul_of_nonneg_left g1 (hU0 b hb1); nlinarith
      _ ≤ 4 * (U b * G b) := by nlinarith [mul_nonneg (hU0 b hb1) (hG0 b hb1)]

/-! ## Potter for `ψ₀` and `ψ₂` -/

lemma fve_T_mu_bounds {p : unitInterval} (hp0 : 0 < (p : ℝ)) :
    0 < GMS.coneMu p ∧ GMS.coneMu p < 1 := ⟨GMS.coneMu_pos hp0, GMS.coneMu_lt_one hp0⟩

/-- **Potter's bound for `ψ₀`**. -/
theorem fve_potter_psi0 {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) : fve_Potter ψ₀ := by
  obtain ⟨hμ0, hμ1⟩ := fve_T_mu_bounds hpar.1
  set μ := GMS.coneMu p
  obtain ⟨hpos, hsv, hrep⟩ := hψ
  obtain ⟨a₁, ha₁⟩ := fve_T_loc_anti hpos hsv (fun n => (mu p (Igt n)).toReal)
    (fun n => (n : ℝ) ^ μ) (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => by positivity)
    (fun a b _ hab => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Igt_anti hab)))
    (fun a b _ hab => Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) hμ0.le)
    (fun a _ => by
      push_cast
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have : (2 : ℝ) ^ μ ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hμ1.le
      exact mul_le_mul_of_nonneg_right this (by positivity))
    (fun n hn => by
      show ψ₀ n = (mu p (Igt n)).toReal * (n : ℝ) ^ μ
      rw [hrep n hn, mul_assoc, ← Real.rpow_add (by exact_mod_cast hn), neg_add_cancel,
        Real.rpow_zero, mul_one])
  exact fve_T_potter_of hpos hsv 4 a₁ ha₁

/-- `ψ₂` is positive and slowly varying (from `P_interval_reg_var`, with the four Brownian
motions supplied by `CorrBMExists`). -/
lemma fve_T_psi2_sv (hP : fve_Prem) {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) :
    (∀ t, 0 < psi2 p t) ∧ IsSlowlyVarying (psi2 p) := by
  obtain ⟨Ω, _, P, hPr, Z, -, B, hB, hind, -⟩ := hP.CBE p hpar.1 hpar.2.1
  obtain ⟨h1, h2, -⟩ := P_interval_reg_var (p := p) hP.Shi hP.Shi2 hP.Sup hP.MU hP.MC hP.ML hP.RT
    B hB hind hpar.1 hpar.2.1 ψ₀ hψ.2.2
  exact ⟨h1, h2⟩

/-- **Potter's bound for `ψ₂`**. -/
theorem fve_potter_psi2 (hP : fve_Prem) {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) : fve_Potter (psi2 p) := by
  obtain ⟨hμ0, hμ1⟩ := fve_T_mu_bounds hpar.1
  set μ := GMS.coneMu p
  obtain ⟨hpos, hsv⟩ := fve_T_psi2_sv hP hpar hψ
  obtain ⟨a₁, ha₁⟩ := fve_T_loc_mono hpos hsv (fun n => clW p n)
    (fun n => (n : ℝ) ^ (-μ)) (fun n _ => (clW_pos p n).le) (fun _ _ => by positivity)
    (fun a b _ hab => clW_mono p hab)
    (fun a b ha hab => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ha) (by exact_mod_cast hab)
      (by linarith))
    (fun a ha => by
      push_cast
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-μ) := by
        rw [Real.rpow_neg (by norm_num)]
        have h2 : (2 : ℝ) ^ μ ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hμ1.le
        have h3 : 0 < (2 : ℝ) ^ μ := by positivity
        rw [le_mul_inv_iff₀ h3]; linarith
      have h4 : 0 ≤ (a : ℝ) ^ (-μ) := by positivity
      nlinarith)
    (fun n hn => cl_psi2_eq p hn)
  exact fve_T_potter_of hpos hsv 4 a₁ ha₁

/-! ## Few flexible orders in backward prefixes -/

lemma fve_T_cF_le_len (w : List Sym) : cF (reduce w) ≤ w.length := by
  have h1 := GMS.PS.cB_add_cO_add_cF_le (reduce w) .H
  have h2 := Sheffield.Proved.Frac.reduce_length_le w
  omega

lemma fve_T_segment_length (X : Seq) (j : ℕ) : (Sheffield.segment X (-(j : ℤ)) (-1)).length = j := by
  simp [Sheffield.segment]

/-- **Few flexible orders**: `P[∃ j ≤ n, f(X(−j,−1)) > n^ν] = O(n^{−A})`. -/
theorem fve_fewF (hP : fve_Prem) {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) : fve_FewF p ν := by
  obtain ⟨hμ0, hμ1⟩ := fve_T_mu_bounds hpar.1
  have hν : 0 < ν := by linarith [hpar.2.2.1]
  obtain ⟨Ω, _, P, hPr, Z, -, B, hB, hind, -⟩ := hP.CBE p hpar.1 hpar.2.1
  intro A
  obtain ⟨k, hk⟩ := exists_nat_ge ((|A| + 1) / ν)
  obtain ⟨C, hC⟩ := GMS.few_F_optimal hP.Shi hP.Shi2 hP.Sup hP.NotMin hP.MU hP.MC hP.ML B hB hind
    p hpar.1 hpar.2.1 ν hpar.2.2.1 k
  have hkν : |A| + 1 ≤ ν * k := by rwa [div_le_iff₀ hν, mul_comm] at hk
  refine ⟨2 * max C 0, fun n hn => ?_⟩
  set S : ℕ → Set Seq := fun j =>
    {Y | ∃ i ≥ j, (i : ℝ) ^ ν ≤ (window Y 1 i).orders.count .flex}
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- each `j`
  have hj : ∀ j ∈ Finset.range (n + 1),
      mu p {X | (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} ≤
        ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-(ν * k))) := by
    intro j hjn
    have hjn' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hjn)
    by_cases hjs : (j : ℝ) < (n : ℝ) ^ ν
    · have : {X : Seq | (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} = ∅ := by
        ext X
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have h1 := fve_T_cF_le_len (segment X (-(j : ℤ)) (-1))
        rw [fve_T_segment_length] at h1
        unfold window; exact le_trans (by exact_mod_cast h1) hjs.le
      rw [this, measure_empty]; exact zero_le
    push Not at hjs
    have hj1 : 1 ≤ j := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ ν := Real.one_le_rpow hnr hν.le
      exact_mod_cast this.trans hjs
    have hsub : {X : Seq | (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} ⊆
        (shiftEquiv (-((j : ℤ) + 1))) ⁻¹' S j := by
      intro X hX
      simp only [mem_ofPred_eq] at hX
      refine ⟨j, le_rfl, ?_⟩
      show (j : ℝ) ^ ν ≤ ((window (Sheffield.Proved.VC.shiftBy (-((j : ℤ) + 1)) X) 1 j).orders.count
        .flex : ℝ)
      rw [window_shiftBy, show (1 : ℤ) + -((j : ℤ) + 1) = -(j : ℤ) by ring,
        show (j : ℤ) + -((j : ℤ) + 1) = -1 by ring]
      have : (j : ℝ) ^ ν ≤ (n : ℝ) ^ ν :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hjn') hν.le
      exact this.trans hX.le
    have hmp : MeasurePreserving (shiftEquiv (-((j : ℤ) + 1))) (mu p) (mu p) :=
      Sheffield.Proved.VC.mp_shiftBy p _
    calc _ ≤ mu p ((shiftEquiv (-((j : ℤ) + 1))) ⁻¹' S j) := measure_mono hsub
      _ = mu p (S j) := hmp.measure_preimage_equiv _
      _ ≤ ENNReal.ofReal (C * (j : ℝ) ^ (-(k : ℝ))) := hC j hj1
      _ ≤ ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-(ν * k))) := by
        apply ENNReal.ofReal_le_ofReal
        have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have e : (n : ℝ) ^ (-(ν * k)) = ((n : ℝ) ^ ν) ^ (-(k : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]; ring_nf
        rw [e]
        have h1 : (j : ℝ) ^ (-(k : ℝ)) ≤ ((n : ℝ) ^ ν) ^ (-(k : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hjs (by simp)
        have h0 : 0 ≤ (j : ℝ) ^ (-(k : ℝ)) := by positivity
        calc C * (j : ℝ) ^ (-(k : ℝ)) ≤ max C 0 * (j : ℝ) ^ (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) h0
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  have hU : {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} ⊆
      ⋃ j ∈ Finset.range (n + 1), {X | (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} := by
    rintro X ⟨j, hj, h⟩
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨j, by omega, h⟩
  have hM : mu p {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))} ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-(ν * k))) := by
    refine (measure_mono hU).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum hj).trans ?_
    simp
  have hc0 : 0 ≤ max C 0 * (n : ℝ) ^ (-(ν * k)) := by positivity
  have hbd : ((n + 1 : ℕ) : ℝ) * (max C 0 * (n : ℝ) ^ (-(ν * k))) ≤
      2 * max C 0 * (n : ℝ) ^ (-A) := by
    have e1 : (n : ℝ) * (n : ℝ) ^ (-(ν * k)) = (n : ℝ) ^ (1 - ν * k) := by
      rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_neg (by positivity)]
      rfl
    have e2 : (n : ℝ) ^ (1 - ν * k) ≤ (n : ℝ) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hnr (by linarith [neg_abs_le A, le_abs_self A])
    have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
    have hx : 0 ≤ (n : ℝ) ^ (-(ν * k)) := by positivity
    have hC0 := le_max_right C 0
    calc ((n + 1 : ℕ) : ℝ) * (max C 0 * (n : ℝ) ^ (-(ν * k)))
        ≤ (2 * n) * (max C 0 * (n : ℝ) ^ (-(ν * k))) := mul_le_mul_of_nonneg_right hn2 hc0
      _ = 2 * max C 0 * ((n : ℝ) * (n : ℝ) ^ (-(ν * k))) := by ring
      _ ≤ 2 * max C 0 * (n : ℝ) ^ (-A) := by
        rw [e1]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
  calc (mu p {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))}).toReal
      ≤ (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-(ν * k)))).toReal :=
        ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hM
    _ = ((n + 1 : ℕ) : ℝ) * (max C 0 * (n : ℝ) ^ (-(ν * k))) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ENNReal.toReal_natCast]
    _ ≤ _ := hbd

end FV
