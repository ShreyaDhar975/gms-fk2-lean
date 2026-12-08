import FV.CompletionTightOsc

/-!
# FV result 37: discrete oscillation events and the meander

* `fve_B_cO_diff`: `|cO_b(X(−j,−1)) − cO_b(X(−k,−1))| ≤ |X(−j,−k−1)|` for `k ≤ j`;
* `fve_B_UU`: the event (a function of `X_{−m}⋯X_{−1}`) that some `i, j ≤ m`, `|i − j| ≤ ηn`
  have `|Δh| + |Δc| > θ` while all `f(X(−i,−1)) ≤ F`;
* `fve_B_UU_small`: by the meander theorem and `fve_B_osc_small`, `μ(J > m, UU) ≤ τ μ(J > m)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV

lemma fve_B_run_count (d : Demand) (s : List Burger) (x : List Demand) :
    (fvd_R_run s x).2.count d ≤ x.count d ∧ x.count d ≤ (fvd_R_run s x).2.count d + s.length := by
  induction x generalizing s with
  | nil => simp [fvd_R_run]
  | cons o os ih =>
    rcases hext : extractLast o.fills s with _ | ⟨c, s'⟩
    · simp only [fvd_R_run, hext]
      obtain ⟨h1, h2⟩ := ih s
      simp only [List.count_cons]; constructor <;> split_ifs <;> omega
    · simp only [fvd_R_run, hext]
      obtain ⟨h1, h2⟩ := ih s'
      obtain ⟨l1, l2, hs, hs', -, -⟩ := Sheffield.Proved.extractLast_spec _ s c s' hext
      have hl : s'.length + 1 = s.length := by rw [hs, hs']; simp; omega
      simp only [List.count_cons]; constructor <;> split_ifs <;> omega

lemma fve_B_cO_diff (X : Seq) {k j : ℕ} (hkj : k ≤ j) (b : Burger) :
    |(cO (window X (-(j : ℤ)) (-1)) b : ℝ) - cO (window X (-(k : ℤ)) (-1)) b| ≤
      (window X (-(j : ℤ)) (-(k : ℤ) - 1)).length := by
  have e := fvd_R_window_split X hkj
  set w := window X (-(j : ℤ)) (-(k : ℤ) - 1)
  set x := (window X (-(k : ℤ)) (-1)).orders
  have hj : cO (window X (-(j : ℤ)) (-1)) b = w.orders.count (.ord b) +
      (fvd_R_run w.burgers x).2.count (.ord b) := by
    rw [e]; simp [cO, List.count_append]
  have hk : cO (window X (-(k : ℤ)) (-1)) b = x.count (.ord b) := rfl
  obtain ⟨h1, h2⟩ := fve_B_run_count (.ord b) w.burgers x
  have h3 : w.orders.count (.ord b) ≤ w.orders.length := List.count_le_length
  have hL : w.length = w.orders.length + w.burgers.length := rfl
  rw [hj, hk, hL, abs_le]
  push_cast
  constructor
  · have : (x.count (.ord b) : ℝ) ≤ (fvd_R_run w.burgers x).2.count (.ord b) + w.burgers.length := by
      exact_mod_cast h2
    have : (0 : ℝ) ≤ w.orders.count (.ord b) := by positivity
    have : (0 : ℝ) ≤ w.orders.length := by positivity
    linarith
  · have : ((fvd_R_run w.burgers x).2.count (.ord b) : ℝ) ≤ x.count (.ord b) := by exact_mod_cast h1
    have : (w.orders.count (.ord b) : ℝ) ≤ w.orders.length := by exact_mod_cast h3
    have : (0 : ℝ) ≤ w.burgers.length := by positivity
    linarith

/-- Typed oscillation of the counts `(h_i, c_i)` of `X(−i,−1)`. -/
def fve_B_dHC (X : Seq) (i j : ℕ) : ℝ :=
  |(cO (window X (-(i : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j : ℤ)) (-1)) .H| +
    |(cO (window X (-(i : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j : ℤ)) (-1)) .C|

/-- The discrete oscillation event on `X_{−m}⋯X_{−1}`, with few flexible orders. -/
def fve_B_UU (F θ ηt : ℝ) (m : ℕ) : Set Seq :=
  {X | (∀ i : ℕ, i ≤ m → (cF (window X (-(i : ℤ)) (-1)) : ℝ) ≤ F) ∧
    ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ ((i : ℝ) - j) ≤ ηt ∧ ((j : ℝ) - i) ≤ ηt ∧ θ < fve_B_dHC X i j}

lemma fve_B_window_eq {m i : ℕ} (hi : i ≤ m) {X X' : Seq}
    (h : ∀ k ∈ Finset.Icc (-(m : ℤ)) (-1), X k = X' k) :
    window X (-(i : ℤ)) (-1) = window X' (-(i : ℤ)) (-1) := by
  have := GMS.depOn_window (a := -(i : ℤ)) (b := -1) (fun r => r = window X (-(i : ℤ)) (-1)) X X'
    (fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega))
  simp only [Set.mem_ofPred_eq] at this
  exact (this.1 trivial).symm

lemma fve_B_depOn_UU (F θ ηt : ℝ) (m : ℕ) :
    DepOn (Finset.Icc (-(m : ℤ)) (-1)) (fve_B_UU F θ ηt m) := by
  intro X X' h
  have hw : ∀ i, i ≤ m → window X (-(i : ℤ)) (-1) = window X' (-(i : ℤ)) (-1) :=
    fun i hi => fve_B_window_eq hi h
  simp only [fve_B_UU, fve_B_dHC, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf, i, j, hi, hj, h1, h2, h3⟩
    exact ⟨fun k hk => by rw [← hw k hk]; exact hf k hk, i, j, hi, hj, h1, h2,
      by rw [← hw i hi, ← hw j hj]; exact h3⟩
  · rintro ⟨hf, i, j, hi, hj, h1, h2, h3⟩
    exact ⟨fun k hk => by rw [hw k hk]; exact hf k hk, i, j, hi, hj, h1, h2,
      by rw [hw i hi, hw j hj]; exact h3⟩

/-- The rescaled path at the grid time `−i/m`. -/
lemma fve_B_Zp_pt {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (b : Burger) :
    ∃ s : Icc (-1 : ℝ) 1, (s : ℝ) = -(i : ℝ) / m ∧
      (dB X b (-(i : ℤ)) : ℝ) = √(m : ℝ) * crd b (fve_B_Zp m X s) := by
  have hm' : |(-(i : ℤ))| ≤ m := by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hi
  refine ⟨⟨((-(i : ℤ) : ℤ) : ℝ) / m, mem_Icc_div hm hm'⟩, by push_cast; ring, ?_⟩
  rw [dB_Zn hm hX hm' b]
  unfold fve_B_Zp
  rw [negHalf_apply]
  congr 3
  apply Subtype.ext
  simp only [coe_rhoN]
  have : ((-(i : ℤ) : ℤ) : ℝ) / m ≤ 0 := by
    have : ((-(i : ℤ) : ℤ) : ℝ) ≤ 0 := by push_cast; simp
    exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
  exact (min_eq_left this).symm

/-- Count bounds at grid times: `h_i ≤ √m Zᵐ(−i/m)_b ≤ h_i + f_i` (after the shift `tr 1`). -/
lemma fve_B_pt_bounds {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (h0 : (window X (1 - m) 0).burgers = []) :
    ∃ s : Icc (-1 : ℝ) 1, (s : ℝ) = -(i : ℝ) / m ∧ ∀ b : Burger,
      (cO (window (tr 1 X) (-(i : ℤ)) (-1)) b : ℝ) ≤ √(m : ℝ) * crd b (fve_B_Zp m X s) ∧
      √(m : ℝ) * crd b (fve_B_Zp m X s) ≤
        cO (window (tr 1 X) (-(i : ℤ)) (-1)) b + cF (window (tr 1 X) (-(i : ℤ)) (-1)) := by
  obtain ⟨s, hs, -⟩ := fve_B_Zp_pt hm hi hX .H
  refine ⟨s, hs, fun b => ?_⟩
  obtain ⟨s', hs', e⟩ := fve_B_Zp_pt hm hi hX b
  have hss : s' = s := Subtype.ext (hs'.trans hs.symm)
  subst hss
  have hw : window (tr 1 X) (-(i : ℤ)) (-1) = window X (1 - i) 0 := by
    rw [window_tr]; congr 1 <;> ring
  have hb : (window X (1 - (i : ℤ)) 0).burgers = [] := by
    have h0' : (window (tr 1 X) (-(m : ℤ)) (-1)).burgers = [] := by
      rw [window_tr]; rw [show -(m : ℤ) + 1 = 1 - m by ring, show (-1 : ℤ) + 1 = 0 by ring]
      exact h0
    by_contra hne
    rw [← hw] at hne
    exact fve_B_burgers_mono hi hne h0'
  rw [hw, ← e]
  exact Dm_bounds hX b i hb

/-- **Support lemma**: the discrete oscillation forces a macroscopic modulus of `Zᵐ`. -/
lemma fve_B_supp {m : ℕ} (hm : 1 ≤ m) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (h0 : (window X (1 - m) 0).burgers = []) {F θ ηt h a : ℝ} (ha : 0 < a)
    (hηt : ηt ≤ h * m) (hθ : 4 * a * √(m : ℝ) ≤ θ - 2 * F) (hY : tr 1 X ∈ fve_B_UU F θ ηt m) :
    fve_B_Phi h a (fve_B_Zp m X) = 1 := by
  obtain ⟨hf, i, j, hi, hj, h1, h2, h3⟩ := hY
  obtain ⟨s, hs, hbs⟩ := fve_B_pt_bounds hm hi hX h0
  obtain ⟨t, ht, hbt⟩ := fve_B_pt_bounds hm hj hX h0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  refine fve_B_Phi_one ha ?_
  have hst : |(s : ℝ) - t| ≤ h := by
    rw [hs, ht, abs_le]
    constructor
    · rw [show -(i : ℝ) / m - -(j : ℝ) / m = ((j : ℝ) - i) / m by ring, le_div_iff₀ hm0]; linarith
    · rw [show -(i : ℝ) / m - -(j : ℝ) / m = ((j : ℝ) - i) / m by ring, div_le_iff₀ hm0]; linarith
  refine le_trans ?_ (fve_B_le_osc _ s t hst)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  set Z := fve_B_Zp m X
  have fi := hf i hi
  have fj := hf j hj
  obtain ⟨a1, a2⟩ := hbs .H
  obtain ⟨b1, b2⟩ := hbt .H
  obtain ⟨c1, c2⟩ := hbs .C
  obtain ⟨d1, d2⟩ := hbt .C
  simp only [fve_B_crdH, fve_B_crdC] at a1 a2 b1 b2 c1 c2 d1 d2
  unfold fve_B_dHC at h3
  have hF0 : (0 : ℝ) ≤ cF (window (tr 1 X) (-(i : ℤ)) (-1)) := by positivity
  have e1 : |√(m : ℝ) * (Z s).1 - √(m : ℝ) * (Z t).1| = √(m : ℝ) * |(Z s).1 - (Z t).1| := by
    rw [← mul_sub, abs_mul, abs_of_pos hsm]
  have e2 : |√(m : ℝ) * (Z s).2 - √(m : ℝ) * (Z t).2| = √(m : ℝ) * |(Z s).2 - (Z t).2| := by
    rw [← mul_sub, abs_mul, abs_of_pos hsm]
  have kH : |(cO (window (tr 1 X) (-(i : ℤ)) (-1)) .H : ℝ) - cO (window (tr 1 X) (-(j : ℤ)) (-1)) .H|
      ≤ √(m : ℝ) * |(Z s).1 - (Z t).1| + F := by
    rw [← e1, abs_sub_le_iff]
    constructor <;> linarith [le_abs_self (√(m : ℝ) * (Z s).1 - √(m : ℝ) * (Z t).1),
        neg_abs_le (√(m : ℝ) * (Z s).1 - √(m : ℝ) * (Z t).1)]
  have kC : |(cO (window (tr 1 X) (-(i : ℤ)) (-1)) .C : ℝ) - cO (window (tr 1 X) (-(j : ℤ)) (-1)) .C|
      ≤ √(m : ℝ) * |(Z s).2 - (Z t).2| + F := by
    rw [← e2, abs_sub_le_iff]
    constructor <;> linarith [le_abs_self (√(m : ℝ) * (Z s).2 - √(m : ℝ) * (Z t).2),
        neg_abs_le (√(m : ℝ) * (Z s).2 - √(m : ℝ) * (Z t).2)]
  set M := max |(Z s).1 - (Z t).1| |(Z s).2 - (Z t).2|
  have m1 : √(m : ℝ) * |(Z s).1 - (Z t).1| ≤ √(m : ℝ) * M :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hsm.le
  have m2 : √(m : ℝ) * |(Z s).2 - (Z t).2| ≤ √(m : ℝ) * M :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hsm.le
  have : √(m : ℝ) * (2 * a) ≤ √(m : ℝ) * M := by linarith
  exact le_of_mul_le_mul_left this hsm

/-- **The discrete oscillation event is rare under `J > m`** (meander theorem plus tightness of
the meander law). -/
theorem fve_B_UU_small {p : unitInterval} {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat)
    {ν δ : ℝ} (hν : ν < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    {τ : ℝ} (hτ : 0 < τ) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      (mu p (fve_B_Jn (fve_m δ n) ∩
          fve_B_UU ((n : ℝ) ^ ν) (ε * √(n : ℝ) / 2) (η * n) (fve_m δ n))).toReal ≤
        τ * (mu p (fve_B_Jn (fve_m δ n))).toReal := by
  have : IsProbabilityMeasure Mhat := hM.1
  set a := ε / 16
  have ha : 0 < a := by positivity
  obtain ⟨h, hh, hint⟩ := fve_B_osc_small Mhat ha (half_pos hτ)
  refine ⟨h / 2, half_pos hh, ?_⟩
  have hup := fve_B_upP hM (fve_B_Phi h a) _ (fve_B_Phi_lip hh.le ha)
    (fun _ => fve_B_clip_nonneg _) (fun _ => fve_B_clip_le_one _) (fun n => fve_m δ n)
    (fve_B_m_tendsto hδ0 hδ1)
    (fun n => fve_B_UU ((n : ℝ) ^ ν) (ε * √(n : ℝ) / 2) (h / 2 * n) (fve_m δ n))
    (fun n => (fve_B_depOn_UU _ _ _ _).measurableSet) ?_ (τ / 2) (half_pos hτ)
  · filter_upwards [hup] with n hn
    refine hn.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)
  -- support
  obtain ⟨N1, hN1⟩ := fve_B_nu_sqrt hν (show 0 < ε / 8 by positivity)
  obtain ⟨N4, hN4⟩ := fve_B_scale hδ0 hδ1 hν (θ := 1 / 10) (by norm_num)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / (1 / 2 - δ))
  filter_upwards [eventually_ge_atTop (max N1 (max N4 N2))] with n hn X hXb hXF hY
  simp only [max_le_iff] at hn
  obtain ⟨hn1, hn4, hn2⟩ := hn
  obtain ⟨hm1, -⟩ := hN4 n hn4
  obtain ⟨hmn, -, hm2, -⟩ := fve_B_m_facts hδ0 (by linarith) n
  have hδ' : 0 < 1 / 2 - δ := by linarith
  have hn2' : 1 / (1 / 2 - δ) < n := lt_of_lt_of_le hN2 (by exact_mod_cast hn2)
  rw [div_lt_iff₀ hδ'] at hn2'
  refine fve_B_supp hm1 hXF hXb ha ?_ ?_ hY
  · have : (n : ℝ) ≤ 2 * fve_m δ n := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ h / 2 by positivity)
    linarith
  · have hsq : √(fve_m δ n : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
    have := hN1 n hn1
    have : 4 * a * √(fve_m δ n : ℝ) ≤ 4 * a * √(n : ℝ) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have e : 4 * a = ε / 4 := by ring
    rw [e] at this ⊢
    linarith

end FV
