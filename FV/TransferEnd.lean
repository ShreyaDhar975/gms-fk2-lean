import FV.TransferDefs
import GMSConeTimes.AppNBPath
import SheffieldHamburger.Proofs.Tails
import SheffieldHamburger.Proofs.VarianceChain

open Sheffield MeasureTheory

/-!
# End errors (eq. `fv-end-errors`, l.4745)

With `r = ⌊n^ξ⌋₊`, `P[∃ j, k ≤ r+2, η√n < ‖D(j)‖ + ‖D(2n-k) - D(2n)‖] ≤ C n^{-A}`.
Deterministically (on the a.s. event of no flexible orders) increments of `D` over `[s, s+i]`
are bounded by the reduced length of `X(s+1, s+i)`; the prefix-length tail `Sheffield.wordlength`
and translation invariance then give a stretched-exponential bound `2 C₁ exp(-c n^{(1-ξ)/2})`.
-/

namespace FV

lemma fvt_e_seg {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (s : ℤ) (i : ℕ) :
    ‖GMS.Dint X (s + i) - GMS.Dint X s‖ ≤ ((window X (s + 1) (s + i)).length : ℝ) := by
  have key : ∀ b : Burger, |(GMS.XA.dB X b (s + i) : ℝ) - GMS.XA.dB X b s| ≤
      ((window X (s + 1) (s + i)).length : ℝ) := by
    intro b
    have h := GMS.AO.dB_seg_bounds hX b (s + 1) i
    rw [show s + 1 + (i : ℤ) - 1 = s + i by ring, show s + 1 - 1 = s by ring] at h
    have h3 := GMS.PS.cB_add_cO_add_cF_le (window X (s + 1) (s + i)) b
    have h3' : (GMS.XA.cB (window X (s + 1) (s + i)) b : ℝ) + GMS.XA.cO (window X (s + 1) (s + i)) b +
      GMS.XA.cF (window X (s + 1) (s + i)) ≤ (window X (s + 1) (s + i)).length := by exact_mod_cast h3
    have : (0 : ℝ) ≤ GMS.XA.cB (window X (s + 1) (s + i)) b := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ GMS.XA.cO (window X (s + 1) (s + i)) b := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ GMS.XA.cF (window X (s + 1) (s + i)) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have := key .H
    simpa [GMS.Dint, GMS.XA.dB_H, Real.norm_eq_abs] using this
  · have := key .C
    simpa [GMS.Dint, GMS.XA.dB_C, Real.norm_eq_abs] using this

/-- The bad event: some prefix of `X(s+1, s+m)` is longer than `b`. -/
def fvt_e_G (m : ℕ) (b : ℝ) (s : ℤ) : Set Seq :=
  {X | ∃ i ∈ Finset.Icc 1 m, b < ((window X (s + 1) (s + i)).length : ℝ)}

lemma fvt_e_preimage_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) (S : Set α) : μ (f ⁻¹' S) ≤ μ S := by
  calc μ (f ⁻¹' S) ≤ μ (f ⁻¹' toMeasurable μ S) :=
        measure_mono (Set.preimage_mono (subset_toMeasurable μ S))
    _ = μ (toMeasurable μ S) :=
        hf.measure_preimage (measurableSet_toMeasurable μ S).nullMeasurableSet
    _ = μ S := measure_toMeasurable S

lemma fvt_e_G_le (p : unitInterval) (m : ℕ) (b : ℝ) (s : ℤ) :
    mu p (fvt_e_G m b s) ≤ mu p (fvt_e_G m b 0) := by
  have : fvt_e_G m b s = Sheffield.Proved.VC.shiftBy s ⁻¹' fvt_e_G m b 0 := by
    ext X
    simp only [fvt_e_G, Set.mem_ofPred_eq, Set.mem_preimage, window,
      Sheffield.Proved.VC.segment_shiftBy]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [show (0 : ℤ) + 1 + s = s + 1 by ring, show (0 : ℤ) + i + s = s + i by ring]
  rw [this]
  exact fvt_e_preimage_le (Sheffield.Proved.VC.mp_shiftBy p s) _


lemma fvt_e_Dint_zero (X : Seq) : GMS.Dint X 0 = 0 := by
  have h1 := GMS.XA.dB_zero X .H
  have h2 := GMS.XA.dB_zero X .C
  simp only [GMS.XA.dB_H, GMS.XA.dB_C] at h1 h2
  simp [GMS.Dint, h1, h2]

lemma fvt_e_incr {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} {b : ℝ} (hb : 0 ≤ b) {s : ℤ}
    (hG : X ∉ fvt_e_G m b s) {i : ℕ} (hi : i ≤ m) :
    ‖GMS.Dint X (s + i) - GMS.Dint X s‖ ≤ b := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simpa using hb
  refine (fvt_e_seg hX s i).trans ?_
  by_contra hc
  exact hG ⟨i, Finset.mem_Icc.2 ⟨hi0, hi⟩, lt_of_not_ge hc⟩

/-- The probabilistic estimate: the event is controlled by two prefix-length events. -/
lemma fvt_e_prob (p : unitInterval) (C₁ C₂ : ℝ)
    (hW : ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n →
      mu p {X | ∃ i ∈ Finset.Icc 1 n, a * Real.sqrt n < ((window X 1 i).length : ℝ)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)))
    (η : ℝ) (hη : 0 < η) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (r : ℕ) (hr : r + 2 = m) :
    mu p {X | ∃ j k : ℕ, j ≤ r + 2 ∧ k ≤ r + 2 ∧
      η * √(n : ℝ) < ‖GMS.Dint X j‖ +
        ‖GMS.Dint X (2 * (n : ℤ) - k) - GMS.Dint X (2 * (n : ℤ))‖} ≤
      2 * ENNReal.ofReal (C₁ * Real.exp (-C₂ * (η * √(n : ℝ) / (3 * √(m : ℝ))))) := by
  set a := η * √(n : ℝ) / (3 * √(m : ℝ)) with ha
  have hmpos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hnpos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hapos : 0 < a := by positivity
  set b := a * √(m : ℝ) with hb
  have hb3 : 3 * b = η * √(n : ℝ) := by
    rw [hb, ha]; field_simp
  have hb0 : 0 ≤ b := by positivity
  set s : ℤ := 2 * (n : ℤ) - m
  have hsub : {X | ∃ j k : ℕ, j ≤ r + 2 ∧ k ≤ r + 2 ∧
      η * √(n : ℝ) < ‖GMS.Dint X j‖ +
        ‖GMS.Dint X (2 * (n : ℤ) - k) - GMS.Dint X (2 * (n : ℤ))‖} ⊆
      fvt_e_G m b 0 ∪ fvt_e_G m b s ∪ {X | ¬ ∀ k, Y X k ≠ .flex} := by
    intro X hX
    by_contra hc
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hc
    obtain ⟨⟨h0, hs⟩, hfl⟩ := hc
    obtain ⟨j, k, hj, hk, hlt⟩ := hX
    rw [hr] at hj hk
    have e1 : ‖GMS.Dint X j‖ ≤ b := by
      have := fvt_e_incr hfl hb0 h0 hj
      simpa [fvt_e_Dint_zero] using this
    have e2 := fvt_e_incr hfl hb0 hs (Nat.sub_le m k)
    have e3 := fvt_e_incr hfl hb0 hs (le_refl m)
    have q1 : s + ((m - k : ℕ) : ℤ) = 2 * (n : ℤ) - k := by
      simp only [s]; push_cast [Nat.cast_sub hk]; ring
    have q2 : s + (m : ℤ) = 2 * (n : ℤ) := by simp only [s]; ring
    rw [q1] at e2
    rw [q2] at e3
    have e4 : ‖GMS.Dint X (2 * (n : ℤ) - k) - GMS.Dint X (2 * (n : ℤ))‖ ≤ 2 * b := by
      calc _ = ‖(GMS.Dint X (2 * (n : ℤ) - k) - GMS.Dint X s) -
            (GMS.Dint X (2 * (n : ℤ)) - GMS.Dint X s)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ ≤ b + b := add_le_add e2 e3
        _ = 2 * b := by ring
    linarith
  have hnull : mu p {X | ¬ ∀ k, Y X k ≠ .flex} = 0 := by
    have := GMS.XA.ae_noflex p
    rwa [ae_iff] at this
  have hG0 : mu p (fvt_e_G m b 0) ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) := by
    have := hW a hapos m hm
    convert this using 2
    ext X
    simp [fvt_e_G, hb]
  calc _ ≤ mu p (fvt_e_G m b 0 ∪ fvt_e_G m b s ∪ {X | ¬ ∀ k, Y X k ≠ .flex}) := measure_mono hsub
    _ ≤ mu p (fvt_e_G m b 0) + mu p (fvt_e_G m b s) + mu p {X | ¬ ∀ k, Y X k ≠ .flex} :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) + ENNReal.ofReal (C₁ * Real.exp (-C₂ * a)) + 0 := by
        rw [hnull]
        gcongr
        exact (fvt_e_G_le p m b s).trans hG0
    _ = _ := by rw [add_zero, two_mul]

lemma fvt_e_asym (ξ : ℝ) (hξ : ξ < 1) (C₂ η : ℝ) (hC₂ : 0 < C₂) (hη : 0 < η) (A : ℝ) :
    ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      Real.exp (-C₂ * (η * √(n : ℝ) / (3 * √((⌊(n : ℝ) ^ ξ⌋₊ + 2 : ℕ) : ℝ)))) ≤
        K * (n : ℝ) ^ (-A) := by
  set ξ' := max ξ 0
  have hξ' : ξ' < 1 := max_lt hξ one_pos
  set δ := (1 - ξ') / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set c := C₂ * η / (3 * √3) with hc
  have hcpos : 0 < c := by positivity
  set N := ⌈A / δ⌉₊
  refine ⟨(N.factorial : ℝ) / c ^ N, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set m : ℕ := ⌊(n : ℝ) ^ ξ⌋₊ + 2
  have hm0 : (0 : ℝ) < m := by positivity
  -- m ≤ 3 n^{ξ'}
  have hm3 : (m : ℝ) ≤ 3 * (n : ℝ) ^ ξ' := by
    have h1 : (⌊(n : ℝ) ^ ξ⌋₊ : ℝ) ≤ (n : ℝ) ^ ξ := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ ξ ≤ (n : ℝ) ^ ξ' := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ξ' := Real.one_le_rpow hn1 (le_max_right _ _)
    simp only [m]; push_cast; linarith
  have hx0 : 0 < (n : ℝ) ^ δ := by positivity
  have hkey : (n : ℝ) ^ δ * √(m : ℝ) ≤ √3 * √(n : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hm0.le, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have : (n : ℝ) ^ (δ * ((2 : ℕ) : ℝ)) * (n : ℝ) ^ ξ' = n := by
      rw [← Real.rpow_add hn0]; rw [hδ]; push_cast
      rw [show (1 - ξ') / 2 * 2 + ξ' = 1 by ring, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hn0 (δ * ((2 : ℕ) : ℝ))]
  -- step 1
  have hstep1 : c * (n : ℝ) ^ δ ≤ C₂ * (η * √(n : ℝ) / (3 * √(m : ℝ))) := by
    have hm' : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
    have h3 : 0 < √(3 : ℝ) := by positivity
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [show C₂ * (η * √(n : ℝ) / (3 * √(m : ℝ))) * (3 * √3) =
      C₂ * η * (√3 * √(n : ℝ)) / √(m : ℝ) by field_simp]
    rw [le_div_iff₀ hm', mul_assoc]
    exact mul_le_mul_of_nonneg_left hkey (by positivity)
  have hexp : Real.exp (-C₂ * (η * √(n : ℝ) / (3 * √(m : ℝ)))) ≤
      Real.exp (-(c * (n : ℝ) ^ δ)) := Real.exp_le_exp.2 (by linarith)
  refine hexp.trans ?_
  have hfac := Real.pow_div_factorial_le_exp (x := c * (n : ℝ) ^ δ) (le_of_lt (mul_pos hcpos hx0)) N
  have hpos : 0 < (c * (n : ℝ) ^ δ) ^ N := by positivity
  have hF : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [Real.exp_neg]
  have h1 : (Real.exp (c * (n : ℝ) ^ δ))⁻¹ ≤ (N.factorial : ℝ) / (c * (n : ℝ) ^ δ) ^ N := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]; exact hfac
  refine h1.trans ?_
  rw [mul_pow, ← div_div, div_eq_mul_inv _ (((n : ℝ) ^ δ) ^ N)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]
  apply Real.rpow_le_rpow_of_exponent_le hn1
  have : A / δ ≤ N := Nat.le_ceil _
  rw [div_le_iff₀ hδpos] at this
  linarith


theorem fvt_endErr (p : unitInterval) (ξ : ℝ) (hξ1 : ξ < 1) : fvt_StmtEndErr p ξ := by
  intro η hη A
  obtain ⟨C₁, C₂, hC₁, hC₂, hW⟩ := Sheffield.wordlength p
  obtain ⟨K, hK⟩ := fvt_e_asym ξ hξ1 C₂ η hC₂ hη A
  refine ⟨2 * C₁ * K, fun n hn => ?_⟩
  have hm : 1 ≤ ⌊(n : ℝ) ^ ξ⌋₊ + 2 := by omega
  have h := fvt_e_prob p C₁ C₂ hW η hη n _ hn hm ⌊(n : ℝ) ^ ξ⌋₊ rfl
  have hfin : (2 : ENNReal) * ENNReal.ofReal (C₁ * Real.exp (-C₂ * (η * √(n : ℝ) /
      (3 * √((⌊(n : ℝ) ^ ξ⌋₊ + 2 : ℕ) : ℝ))))) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hfin h).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  have := hK n hn
  have h2 := mul_le_mul_of_nonneg_left this hC₁.le
  linarith

end FV
