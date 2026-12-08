import FV.CompletionDiamWin

/-!
# FV result 36: GSII Prop. 4.4 (upper bound and regularity) for the approximate-window event

For the parameters of the approximate-window paragraph (tex l.3689-3700): `n' = Δ + r²`,
`k' = r² + K`, `h' = h + F`, `c' = c + F`, `r = R₀L`, we check all hypotheses of
`GMS.FK2.corner_local_upper` and `GMS.FK2.corner_local_reg` (`k' ≍ r²`, `r ≤ C'(h'∧c')`,
`h', c' ∈ [√n'/C', C'√n']`, all `≥ m₀`), with `C'` independent of `δ`, and obtain
(`fve_D_bad_bound`): the event "the fresh word realizes the window event and its reduced length
before the first witness exceeds `A√n'`" has probability `≤ q' K₃ Λ_n(√Δ) L³`, where `K₃` does
not depend on `q'` (tex l.3724-3733).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- The regularity event of GSII Prop. 4.4 item 3 (as in `GMS.FK2.corner_local_reg`). -/
def fve_D_Reg (n k r h c : ℕ) (A : ℝ) : Set Seq :=
  {X | ∀ j, 1 ≤ j → j ≤ cornerJ n k r h c X → ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ A * √(n : ℝ)}

lemma fve_D_cEv_le {n k r h c : ℕ} {X : Seq} {j : ℕ} (hj : cEv n k r h c X j) : j ≤ n := hj.2.2.1

lemma fve_D_cornerJ_congr {n k r h c : ℕ} {X X' : Seq}
    (hXX : ∀ i ∈ Finset.Icc (-(n : ℤ)) (-1), X i = X' i) :
    cornerJ n k r h c X = cornerJ n k r h c X' := by
  have hiff : ∀ j, cEv n k r h c X j ↔ cEv n k r h c X' j := by
    intro j
    constructor
    · intro hj; exact (cl_cEv_congr hXX (fve_D_cEv_le hj)).1 hj
    · intro hj; exact (cl_cEv_congr hXX (fve_D_cEv_le hj)).2 hj
  have hfun : (fun j => cEv n k r h c X j) = (fun j => cEv n k r h c X' j) := funext fun j =>
    propext (hiff j)
  unfold cornerJ
  simp only [hfun]

lemma fve_D_cornerJ_le (n k r h c : ℕ) (X : Seq) : cornerJ n k r h c X ≤ n + 1 := by
  unfold cornerJ
  split_ifs with hx
  · have := fve_D_cEv_le (Nat.find_spec hx); omega
  · exact le_rfl

lemma fve_D_depOn_cornerE (n k r h c : ℕ) :
    DepOn (Finset.Icc (-(n : ℤ)) (-1)) (cornerE n k r h c) := by
  intro X X' hXX
  simp only [cornerE, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, (cl_cEv_congr hXX (fve_D_cEv_le hj)).1 hj⟩
  · rintro ⟨j, hj⟩; exact ⟨j, (cl_cEv_congr hXX (fve_D_cEv_le hj)).2 hj⟩

lemma fve_D_depOn_Reg (n k r h c : ℕ) (A : ℝ) :
    DepOn (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (-1)) (fve_D_Reg n k r h c A) := by
  intro X X' hXX
  have hJ : cornerJ n k r h c X = cornerJ n k r h c X' :=
    fve_D_cornerJ_congr fun i hi => hXX i (by simp only [Finset.mem_Icc] at hi ⊢; push_cast; omega)
  simp only [fve_D_Reg, Set.mem_ofPred_eq, hJ]
  have hw : ∀ j, j ≤ cornerJ n k r h c X' →
      window X (-(j : ℤ)) (-1) = window X' (-(j : ℤ)) (-1) := by
    intro j hj
    have := fve_D_cornerJ_le n k r h c X'
    exact cl_win_congr hXX (by omega)
  constructor
  · intro H j h1 h2; rw [← hw j h2]; exact H j h1 h2
  · intro H j h1 h2; rw [hw j h2]; exact H j h1 h2

lemma fve_D_depOn_bad (n k r h c : ℕ) (A : ℝ) :
    DepOn (Finset.Icc (-((n + 1 : ℕ) : ℤ)) (-1)) (cornerE n k r h c \ fve_D_Reg n k r h c A) := by
  intro X X' hXX
  have h1 := cl_depOn_mono (fve_D_depOn_cornerE n k r h c)
    (T' := Finset.Icc (-((n + 1 : ℕ) : ℤ)) (-1))
    (by intro i; simp only [Finset.mem_Icc]; push_cast; omega) X X' hXX
  have h2 := fve_D_depOn_Reg n k r h c A X X' hXX
  simp only [Set.mem_diff, h1, h2]

/-- From a conditional lower bound to an upper bound for the complement. -/
lemma fve_D_cond_bad (p : unitInterval) {E R : Set Seq} (hE : MeasurableSet E)
    (hR : MeasurableSet R) {q : ℝ} (h : 1 - q ≤ ((mu p)[R | E]).toReal) :
    (mu p (E \ R)).toReal ≤ q * (mu p E).toReal := by
  have hsum := measure_inter_add_sdiff (μ := mu p) E hR
  have hsumR : (mu p (E ∩ R)).toReal + (mu p (E \ R)).toReal = (mu p E).toReal := by
    rw [← ENNReal.toReal_add (by finiteness) (by finiteness), hsum]
  by_cases h0 : mu p E = 0
  · have : mu p (E \ R) = 0 := measure_mono_null Set.diff_subset h0
    rw [this, h0]; simp
  · rw [cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv] at h
    have hpos : 0 < (mu p E).toReal := ENNReal.toReal_pos h0 (by finiteness)
    rw [inv_mul_eq_div, le_div_iff₀ hpos] at h
    linarith

set_option maxHeartbeats 1000000 in
/-- **GSII Prop. 4.4 (items 1 and 3) for the approximate-window event** (tex l.3689-3700,
l.3724-3733). `C₀` is the comparability constant of `h, c` with `√Δ`. -/
theorem fve_D_bad_bound (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {ψ₀ : ℝ → ℝ} (ξ : ℝ) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (hPot2 : fve_Potter (psi2 p)) {ε₁ : ℝ} (hε : 0 < ε₁) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (R₀ : ℕ)
    (hR₀ : 1 ≤ R₀) :
    ∃ K₃ : ℝ, 0 < K₃ ∧ ∀ q' : ℝ, 0 < q' → ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℕ, ∀ n Δ K F h c : ℕ,
      T₀ ≤ fve_L ξ n → 1 ≤ K → (K : ℝ) ≤ (fve_L ξ n : ℝ) ^ 2 / ε₁ + 1 → K ≤ Δ →
      F ≤ fve_L ξ n → 2 * C₀ * R₀ * (fve_L ξ n : ℝ) ≤ √(Δ : ℝ) →
      √(Δ : ℝ) / C₀ ≤ h → (h : ℝ) ≤ C₀ * √(Δ : ℝ) → √(Δ : ℝ) / C₀ ≤ c → (c : ℝ) ≤ C₀ * √(Δ : ℝ) →
      (mu p (cornerE (Δ + (R₀ * fve_L ξ n) ^ 2) ((R₀ * fve_L ξ n) ^ 2 + K) (R₀ * fve_L ξ n)
          (h + F) (c + F) \ fve_D_Reg (Δ + (R₀ * fve_L ξ n) ^ 2) ((R₀ * fve_L ξ n) ^ 2 + K)
          (R₀ * fve_L ξ n) (h + F) (c + F) A)).toReal ≤
        q' * K₃ * (fve_Lam p ψ₀ ξ n Δ * (fve_L ξ n : ℝ) ^ 3) ∧
      A * √((Δ + (R₀ * fve_L ξ n) ^ 2 : ℕ) : ℝ) ≤ 2 * A * √(Δ : ℝ) := by
  set C' : ℝ := 2 * C₀ + 2 + 1 / ε₁ with hC'
  have hε' : 0 < 1 / ε₁ := by positivity
  have hC'1 : 1 < C' := by rw [hC']; linarith
  obtain ⟨Kc, hKc, hup⟩ := corner_local_upper hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2
    hP.Sup hP.MU hP.MC hP.ML hP.RT hp0 hp1 hψ.1 hψ.2.1 hψ.2.2 C' hC'1
  have hR0R : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  set D : ℝ := (R₀ : ℝ) ^ 2 + 1 / ε₁ + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; have := sq_nonneg (R₀ : ℝ); linarith
  obtain ⟨K₂, hK₂, t₀, hcmp⟩ := fve_D_corner_cmp ξ hψ hPot0 hPot2 hp0
    (by linarith : (1 : ℝ) ≤ C₀ + 1) R₀ hR₀ hD1
  refine ⟨Kc * K₂, by positivity, fun q' hq' => ?_⟩
  obtain ⟨A, hA, m₀, hreg⟩ := corner_local_reg hP.SC hP.LC hP.HJ hP.NA hP.Doney hP.Shi hP.Shi2
    hP.Sup hP.MU hP.MC hP.ML hP.MS hP.MMA hP.MQ hP.CBE hP.RM hP.CBD hP.ITE hP.SMH hP.GR hP.WE
    hP.QSL hp0 hp1 hP.RT C' hC'1 q' hq'
  refine ⟨A, hA, max (max m₀ t₀) 1, fun n Δ K F h c hT hK1 hKL hKΔ hFL hRL hh1 hh2 hc1 hc2 => ?_⟩
  set L := fve_L ξ n
  set r := R₀ * L
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hT
  have hLm : m₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hLt : t₀ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hrR : (r : ℝ) = R₀ * L := by push_cast [r]; ring
  have hr1 : L ≤ r := Nat.le_mul_of_pos_left _ hR₀
  have hrR1 : (L : ℝ) ≤ r := by exact_mod_cast hr1
  have hsΔ0 : 0 ≤ √(Δ : ℝ) := Real.sqrt_nonneg _
  have hC₀0 : 0 < C₀ := by linarith
  -- basic comparisons
  have hrs' : 2 * C₀ * r ≤ √(Δ : ℝ) := by
    rw [hrR]; have e : 2 * C₀ * ((R₀ : ℝ) * L) = 2 * C₀ * R₀ * L := by ring
    rw [e]; exact hRL
  have hCL : 2 * C₀ * L ≤ 2 * C₀ * r := mul_le_mul_of_nonneg_left hrR1 (by positivity)
  have hC0L : 0 ≤ C₀ * (L : ℝ) := by positivity
  have hLs : (L : ℝ) ≤ √(Δ : ℝ) / (2 * C₀) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hrs : (r : ℝ) ≤ √(Δ : ℝ) / (2 * C₀) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hΔsq : ((√(Δ : ℝ)) ^ 2) = Δ := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr2 : (r : ℝ) ^ 2 ≤ Δ / 4 := by
    have h1 : (r : ℝ) ≤ √(Δ : ℝ) / 2 := hrs.trans (div_le_div_of_nonneg_left hsΔ0 (by norm_num)
      (by linarith))
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, hΔsq] at this; linarith
  have hL2 : (L : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hrR1 2
  have hn'R : ((Δ + r ^ 2 : ℕ) : ℝ) = Δ + (r : ℝ) ^ 2 := by push_cast; ring
  have hk'R : ((r ^ 2 + K : ℕ) : ℝ) = (r : ℝ) ^ 2 + K := by push_cast; ring
  have hsn'1 : √(Δ : ℝ) ≤ √((Δ + r ^ 2 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by rw [hn'R]; linarith [sq_nonneg (r : ℝ)])
  have hsn'2 : √((Δ + r ^ 2 : ℕ) : ℝ) ≤ 2 * √(Δ : ℝ) := by
    rw [show 2 * √(Δ : ℝ) = √(4 * Δ) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by rw [hn'R]; linarith)
  have hFR : (F : ℝ) ≤ L := by exact_mod_cast hFL
  have hLΔ : (L : ℝ) ≤ √(Δ : ℝ) := hLs.trans (div_le_self hsΔ0 (by linarith))
  have hhR : (L : ℝ) ≤ h := by
    refine le_trans ?_ hh1
    rw [le_div_iff₀ hC₀0]; linarith
  have hcR : (L : ℝ) ≤ c := by
    refine le_trans ?_ hc1
    rw [le_div_iff₀ hC₀0]; linarith
  -- the parameter conditions of GSII Prop. 4.4
  have hr2one : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (hLR.trans hrR1)
  have hL2one : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hLR
  have hKr : (K : ℝ) ≤ (r : ℝ) ^ 2 / ε₁ + (r : ℝ) ^ 2 := by
    have := div_le_div_of_nonneg_right hL2 hε.le; linarith
  have hkC : (((r ^ 2 + K : ℕ)) : ℝ) ≤ C' * (r : ℝ) ^ 2 := by
    rw [hk'R]
    have e : C' * (r : ℝ) ^ 2 = 2 * (C₀ * (r : ℝ) ^ 2) + 2 * (r : ℝ) ^ 2 + (r : ℝ) ^ 2 / ε₁ := by
      rw [hC']; ring
    have : 0 ≤ C₀ * (r : ℝ) ^ 2 := by positivity
    rw [e]; linarith
  have hrk : (r : ℝ) ^ 2 ≤ C' * (((r ^ 2 + K : ℕ)) : ℝ) := by
    have h1 : (1 : ℝ) * (((r ^ 2 + K : ℕ)) : ℝ) ≤ C' * (((r ^ 2 + K : ℕ)) : ℝ) :=
      mul_le_mul_of_nonneg_right hC'1.le (Nat.cast_nonneg _)
    rw [hk'R] at h1 ⊢; have : (0 : ℝ) ≤ K := Nat.cast_nonneg _; linarith
  have hrr2 : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
  have hu := hup (Δ + r ^ 2) (r ^ 2 + K) r (h + F) (c + F) (le_trans hL1 hr1)
    (by have : L ≤ h := by exact_mod_cast hhR
        omega)
    (by have : L ≤ c := by exact_mod_cast hcR
        omega)
    (by rw [Nat.add_comm Δ]; exact Nat.add_le_add_left hKΔ _)
    hkC hrk
  have hmin1 : √(Δ : ℝ) / C₀ ≤ ((min (h + F) (c + F) : ℕ) : ℝ) := by
    rw [Nat.cast_min]; push_cast; refine le_min ?_ ?_ <;> linarith
  have hmin2 : ((min (h + F) (c + F) : ℕ) : ℝ) ≤ (C₀ + 1) * √(Δ : ℝ) := by
    rw [Nat.cast_min]; push_cast
    exact (min_le_left _ _).trans (by linarith)
  have hcon := hreg (Δ + r ^ 2) (r ^ 2 + K) r (h + F) (c + F)
    (by have : m₀ ≤ L := hLm; have : L ≤ r := hr1; linarith)
    (by have : m₀ ≤ L := hLm; have : L ≤ r := hr1; linarith)
    (le_trans hLm hr1)
    (by have : L ≤ h := by exact_mod_cast hhR
        omega)
    (by have : L ≤ c := by exact_mod_cast hcR
        omega)
    (by rw [Nat.add_comm Δ]; exact Nat.add_le_add_left hKΔ _)
    hkC hrk
    (by
      have h1 : (r : ℝ) ≤ ((min (h + F) (c + F) : ℕ) : ℝ) := by
        refine le_trans hrs (le_trans ?_ hmin1)
        exact div_le_div_of_nonneg_left hsΔ0 hC₀0 (by linarith)
      have h2 : 0 ≤ ((min (h + F) (c + F) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hC'1.le h2
      linarith)
    (by
      calc √((Δ + r ^ 2 : ℕ) : ℝ) / C' ≤ 2 * √(Δ : ℝ) / (2 * C₀) :=
            div_le_div₀ (by positivity) hsn'2 (by positivity) (by rw [hC']; linarith)
        _ = √(Δ : ℝ) / C₀ := by field_simp
        _ ≤ _ := by push_cast; linarith)
    (by
      rw [Nat.cast_add]
      calc (h : ℝ) + F ≤ (C₀ + 1) * √(Δ : ℝ) := by linarith
        _ ≤ C' * √((Δ + r ^ 2 : ℕ) : ℝ) := by
            apply mul_le_mul (by rw [hC']; linarith) hsn'1 hsΔ0 (by linarith))
    (by
      calc √((Δ + r ^ 2 : ℕ) : ℝ) / C' ≤ 2 * √(Δ : ℝ) / (2 * C₀) :=
            div_le_div₀ (by positivity) hsn'2 (by positivity) (by rw [hC']; linarith)
        _ = √(Δ : ℝ) / C₀ := by field_simp
        _ ≤ _ := by push_cast; linarith)
    (by
      rw [Nat.cast_add]
      calc (c : ℝ) + F ≤ (C₀ + 1) * √(Δ : ℝ) := by linarith
        _ ≤ C' * √((Δ + r ^ 2 : ℕ) : ℝ) := by
            apply mul_le_mul (by rw [hC']; linarith) hsn'1 hsΔ0 (by linarith))
  have hbad := fve_D_cond_bad p (fve_D_depOn_cornerE _ _ _ _ _).measurableSet
    (fve_D_depOn_Reg (Δ + r ^ 2) (r ^ 2 + K) r (h + F) (c + F) A).measurableSet hcon
  -- comparison with `Λ_n(√Δ) L³`
  set u := min (h + F) (c + F)
  have hu1 : (L : ℝ) ≤ u := by
    rw [Nat.cast_min]; push_cast; refine le_min ?_ ?_ <;> linarith
  have huN : L ≤ u := by exact_mod_cast hu1
  have hΔL : (L : ℝ) ^ 2 ≤ Δ := by
    have := pow_le_pow_left₀ (by positivity) hLΔ 2; rwa [hΔsq] at this
  have hΔLN : L ^ 2 ≤ Δ := by exact_mod_cast hΔL
  have hcm := hcmp n Δ u (r ^ 2 + K)
    (le_trans (le_trans hLt (Nat.le_self_pow (by norm_num) L)) hΔLN)
    (le_trans hLt (le_trans huN (Nat.le_self_pow (by norm_num) u)))
    (le_trans hLt (Nat.le_self_pow (by norm_num) L)) hL1
    (by
      have h1 : √(Δ : ℝ) ≤ C₀ * u := by rw [← div_le_iff₀' hC₀0]; exact hmin1
      have := pow_le_pow_left₀ hsΔ0 h1 2
      rw [hΔsq] at this
      have : (C₀ * u) ^ 2 ≤ ((C₀ + 1) * u) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) u]) 2
      have e : ((C₀ + 1) * (u : ℝ)) ^ 2 = (C₀ + 1) ^ 2 * (u : ℝ) ^ 2 := by ring
      linarith)
    (by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hmin2 2
      rw [mul_pow, hΔsq] at this; exact this)
    (by
      rw [hk'R, hD]
      have hr2' : (r : ℝ) ^ 2 = (R₀ : ℝ) ^ 2 * (L : ℝ) ^ 2 := by rw [hrR]; ring
      have e : ((R₀ : ℝ) ^ 2 + 1 / ε₁ + 1) * (L : ℝ) ^ 2 =
          (R₀ : ℝ) ^ 2 * (L : ℝ) ^ 2 + (L : ℝ) ^ 2 / ε₁ + (L : ℝ) ^ 2 := by ring
      rw [hr2', e]; linarith)
  refine ⟨?_, ?_⟩
  · calc _ ≤ q' * (mu p (cornerE (Δ + r ^ 2) (r ^ 2 + K) r (h + F) (c + F))).toReal := hbad
      _ ≤ q' * (Kc * (ψ₀ ((u : ℝ) ^ 2) * psi2 p ((r : ℝ) ^ 2) * (u : ℝ) ^ (-2 - 2 * GMS.coneMu p) *
          (((r ^ 2 + K : ℕ)) : ℝ) ^ (1 + GMS.coneMu p))) := mul_le_mul_of_nonneg_left hu hq'.le
      _ ≤ q' * (Kc * (K₂ * (fve_Lam p ψ₀ ξ n Δ * (L : ℝ) ^ 3))) := by
          gcongr
      _ = _ := by ring
  · have := mul_le_mul_of_nonneg_left hsn'2 hA.le; linarith

end FV
