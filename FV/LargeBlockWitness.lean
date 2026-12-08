import FV.LargeBlockWitnessCore

/-!
# FV Lemma `lem:lb-witness` (l.4317-4365)

`fvl_witness_core` (in `FV.LargeBlockWitnessCore`) is the deterministic statement. Here:
`fvl_witness`, the asymptotic version. With `N = 2n`, `r = ⌊n^ξ⌋₊`, the area bounds
`N ≤ (i₁ − φ(i₁)) + r` and `i₀ − φ(i₀) ≤ N` and the perimeter bound `ℓ(i₁) ≥ b √r` imply the
numerical shield requirements for `ε = min (1/4) (b/4)` and all large `n`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

lemma fvl_w_rpow_sq {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) : (x ^ (ξ / 2)) ^ 2 = x ^ ξ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem fvl_witness {b ξ : ℝ} (hb : 0 < b) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (X : Seq) (i0 i1 : ℤ), AllM X →
      IsFT X i0 → fdir X i0 = .H → IsFT X i1 → fdir X i1 = .C →
      mOf X i0 < mOf X i1 → i1 < i0 →
      (∀ j, IsFT X j → fdir X j = .C → mOf X i0 < mOf X j → j < i0 →
        i0 - mOf X i0 ≤ 2 * (j - mOf X j) → j ≤ i1) →
      ((2 * n : ℕ) : ℤ) ≤ (i1 - mOf X i1) + (⌊(n : ℝ) ^ ξ⌋₊ : ℕ) →
      i0 - mOf X i0 ≤ ((2 * n : ℕ) : ℤ) →
      b * Real.sqrt (⌊(n : ℝ) ^ ξ⌋₊ : ℕ) ≤ (fvl_ell X i1 : ℝ) →
      shiftBy i0 X ∈ fvl_Eml ξ ε (i0 - mOf X i0).toNat (fvl_ell X i0) := by
  set ε := min (1 / 4 : ℝ) (b / 4) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ b / 4 := min_le_right _ _
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ξ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ht.eventually_ge_atTop 2).and (eventually_ge_atTop 2))
  refine ⟨ε, hε, n₀, fun n hn X i0 i1 hA h0 hd0 h1 hd1 hn1 hn2 hmax hN1 hN2 hell => ?_⟩
  obtain ⟨hw2, hn2'⟩ := hn₀ n hn
  set w := (n : ℝ) ^ (ξ / 2) with hw
  set y := (n : ℝ) ^ ξ with hy
  set r := ⌊y⌋₊ with hr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hwy : w ^ 2 = y := fvl_w_rpow_sq hn0 ξ
  have hy4 : 4 ≤ y := by nlinarith
  have hr1 : (r : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hr2 : y - 1 < r := Nat.sub_one_lt_floor y
  have hyn : y < n := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (x := (n : ℝ)) (by exact_mod_cast hn2') hξ1
    rwa [Real.rpow_one] at h
  have hrn : r < n := by exact_mod_cast (show (r : ℝ) < n by linarith)
  set a0 := mOf X i0
  set a1 := mOf X i1
  have hai1 := h1.lt
  push_cast at hN1 hN2
  have hbig : i0 - a0 < 2 * (i1 - a1) := by omega
  set m := (i0 - a0).toNat with hm
  have hmZ : (m : ℤ) = i0 - a0 := by rw [hm]; omega
  have hnm : n ≤ m := by omega
  have hm2 : m ≤ 2 * n := by omega
  have hdr : a1 - a0 ≤ (r : ℤ) := by omega
  set v := (m : ℝ) ^ (ξ / 2) with hv
  set L := ⌊v⌋₊ with hL
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hvw : w ≤ v := Real.rpow_le_rpow hn0 (by exact_mod_cast hnm) (by linarith)
  have hL1 : v - 1 < L := Nat.sub_one_lt_floor v
  have hL2 : (L : ℝ) ≤ v := Nat.floor_le (by positivity)
  have hvsq : v ^ 2 ≤ 2 * y := by
    rw [hv, fvl_w_rpow_sq hm0 ξ]
    calc (m : ℝ) ^ ξ ≤ ((2 : ℝ) * n) ^ ξ :=
          Real.rpow_le_rpow hm0 (by exact_mod_cast hm2) hξ0.le
      _ = 2 ^ ξ * y := Real.mul_rpow (by norm_num) hn0
      _ ≤ 2 ^ (1 : ℝ) * y := by
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ1.le) (by linarith)
      _ = 2 * y := by rw [Real.rpow_one]
  apply fvl_witness_core hA h0 hd0 h1 hd1 hn1 hn2 hbig hmax hε
  · -- the earliest shielding time
    rw [le_div_iff₀ hε]
    have hdr' : ((a1 - a0 : ℤ) : ℝ) ≤ y := le_trans (by exact_mod_cast hdr) hr1
    have hLw : w / 2 ≤ (L : ℝ) := by linarith
    have hLsq : y / 4 ≤ (L : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hLw 2
      nlinarith
    have hy0 : 0 ≤ y := by linarith
    calc ((a1 - a0 : ℤ) : ℝ) * ε ≤ y * ε := mul_le_mul_of_nonneg_right hdr' hε.le
      _ ≤ y * (1 / 4) := mul_le_mul_of_nonneg_left hε1 hy0
      _ ≤ (L : ℝ) ^ 2 := by linarith
  · -- the hamburger-order buffer
    refine Nat.ceil_le.2 (le_trans ?_ hell)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero), mul_pow, mul_pow,
      Real.sq_sqrt hr0]
    have hLs : (L : ℝ) ^ 2 ≤ 2 * y := le_trans (pow_le_pow_left₀ hL0 hL2 2) hvsq
    have hε3 : ε ^ 2 ≤ b ^ 2 / 16 := by nlinarith
    calc ε ^ 2 * (L : ℝ) ^ 2 ≤ (b ^ 2 / 16) * (2 * y) :=
          mul_le_mul hε3 hLs (by positivity) (by positivity)
      _ ≤ b ^ 2 * r := by nlinarith

end FV
