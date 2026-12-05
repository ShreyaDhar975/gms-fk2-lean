import GMSFK2.JHLaw

/-!
# Regeneration at `J_m^H`

Deterministic part of "the words `X(−J_m^H, −J_{m−1}^H − 1)` are iid" (proof of
`prop-J^H-local`). With `X' = θ^{−J} X` (`X'(i) = X(i − J)`), `J = J_m^H`:
* `RW X b (J + k) = RW X b J + RW X' b k` (`RW_shift`);
* `J_{m+1}^H(X) = J + J_1^H(X')` and `L_{m+1}^H(X) = L_m^H(X) + L_1^H(X')` (`JH_succ`, `LH_succ`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy Y_shiftBy)

lemma RW_succ (X : Seq) (b : Burger) (k : ℕ) :
    RW X b (k + 1) = RW X b k + val b (Y X (-1 - (k : ℤ))) := by
  have h := Sheffield.Proved.IS.walk_succ (fun i => val b (Y X i)) (-1 - (k : ℤ) - 1)
  rw [show -1 - (k : ℤ) - 1 + 1 = -1 - (k : ℤ) by ring] at h
  simp only [RW, dB]
  rw [show -1 - ((k + 1 : ℕ) : ℤ) = -1 - (k : ℤ) - 1 by push_cast; ring, h]; ring

lemma RW_eq_sum (X : Seq) (b : Burger) (k : ℕ) :
    RW X b k = ∑ i ∈ Finset.range k, val b (Y X (-1 - (i : ℤ))) := by
  induction k with
  | zero => simp [RW_zero]
  | succ k ih => rw [RW_succ, ih, Finset.sum_range_succ]

/-- **The walk restarts at `J`.** -/
lemma RW_shift (X : Seq) (b : Burger) (J k : ℕ) :
    RW X b (J + k) = RW X b J + RW (shiftBy (-(J : ℤ)) X) b k := by
  rw [RW_eq_sum, RW_eq_sum, RW_eq_sum, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Y_shiftBy]
  congr 2; push_cast; ring

lemma noflex_shift {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (s : ℤ) :
    ∀ k, Y (shiftBy s X) k ≠ .flex := fun k => by rw [Y_shiftBy]; exact hX _

/-- Hitting characterisation of `J_m^H` with existence. -/
lemma JH_hit_iff {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    (1 ≤ J ∧ JH X m = J) ↔ (RW X .H J = m ∧ ∀ i < J, RW X .H i < m) := by
  constructor
  · rintro ⟨hJ1, rfl⟩
    have hex' : ∃ j, 1 ≤ j ∧ NH X j = m := exists_NH_of_JH hJ1
    -- `RW` reaches `m` at `J` since `NH X J = m` is the running maximum
    obtain ⟨h1, h2, h3⟩ := JH_spec hex'
    have hle : ∀ i ≤ JH X m, RW X .H i ≤ m := fun i hi => by
      have := RW_le_cB hX .H hi; unfold NH at h2; rw [h2] at this; exact this
    -- the walk attains its running maximum `m` at some `i ≤ J`
    have hhit : ∃ i ≤ JH X m, RW X .H i = m := by
      by_contra hc; push Not at hc
      have := cB_le_of_RW hX .H (JH X m) (m - 1) (by omega) fun i hi => by
        have := hle i hi; have := hc i hi; omega
      unfold NH at h2; omega
    have hex : ∃ j, RW X .H j = m := by obtain ⟨i, -, hi⟩ := hhit; exact ⟨i, hi⟩
    have hJ := JH_eq_hit hX hm hex
    refine ⟨by rw [hJ]; exact Nat.find_spec hex, fun i hi => ?_⟩
    rw [hJ] at hi
    have hne := Nat.find_min hex hi
    by_contra hc; push Not at hc
    obtain ⟨i', hi', hfi'⟩ := exists_eq_of_unit_steps (RW X .H) (RW_step X .H) i
      (by rw [RW_zero]; exact_mod_cast Nat.zero_le m) hc
    exact Nat.find_min hex (lt_of_le_of_lt hi' hi) hfi'
  · rintro ⟨h1, h2⟩
    have hex : ∃ j, RW X .H j = m := ⟨J, h1⟩
    have hJ := JH_eq_hit hX hm hex
    have hfind : Nat.find hex = J := (Nat.find_eq_iff hex).2 ⟨h1, fun n hn => (h2 n hn).ne⟩
    refine ⟨?_, hJ.trans hfind⟩
    by_contra h0; push Not at h0
    have : J = 0 := by omega
    rw [this, RW_zero] at h1; omega

/-- **Regeneration of `J^H`.** If `J_m^H(X) = J ≥ 1`, then for `k ≥ 1`,
`J_{m+1}^H(X) = J + k ↔ J_1^H(θ^{−J}X) = k`. -/
theorem JH_succ_iff {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m J : ℕ} (hm : 1 ≤ m)
    (hJ1 : 1 ≤ J) (hJ : JH X m = J) (k : ℕ) (hk : 1 ≤ k) :
    JH X (m + 1) = J + k ↔ JH (shiftBy (-(J : ℤ)) X) 1 = k := by
  have hX' := noflex_shift hX (-(J : ℤ))
  obtain ⟨hJm, hJb⟩ := (JH_hit_iff hX hm J).1 ⟨hJ1, hJ⟩
  have e1 : (1 ≤ J + k ∧ JH X (m + 1) = J + k) ↔
      (RW X .H (J + k) = ((m + 1 : ℕ) : ℤ) ∧ ∀ i < J + k, RW X .H i < ((m + 1 : ℕ) : ℤ)) :=
    JH_hit_iff hX (by omega) (J + k)
  have e2 : (1 ≤ k ∧ JH (shiftBy (-(J : ℤ)) X) 1 = k) ↔
      (RW (shiftBy (-(J : ℤ)) X) .H k = ((1 : ℕ) : ℤ) ∧
        ∀ i < k, RW (shiftBy (-(J : ℤ)) X) .H i < ((1 : ℕ) : ℤ)) :=
    JH_hit_iff hX' le_rfl k
  have key : (RW X .H (J + k) = ((m + 1 : ℕ) : ℤ) ∧ ∀ i < J + k, RW X .H i < ((m + 1 : ℕ) : ℤ)) ↔
      (RW (shiftBy (-(J : ℤ)) X) .H k = ((1 : ℕ) : ℤ) ∧
        ∀ i < k, RW (shiftBy (-(J : ℤ)) X) .H i < ((1 : ℕ) : ℤ)) := by
    rw [RW_shift, hJm]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, fun i hi => ?_⟩
      have := h2 (J + i) (by omega)
      rw [RW_shift, hJm] at this; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, fun i hi => ?_⟩
      rcases lt_or_ge i J with hiJ | hiJ
      · have := hJb i hiJ; linarith
      · obtain ⟨d, rfl⟩ : ∃ d, i = J + d := ⟨i - J, by omega⟩
        rw [RW_shift, hJm]
        have := h2 d (by omega); linarith
  constructor
  · intro h
    exact (e2.2 (key.1 (e1.1 ⟨by omega, h⟩))).2
  · intro h
    exact (e1.2 (key.2 (e2.1 ⟨hk, h⟩))).2

/-- **Regeneration of `L^H`.** -/
theorem LH_succ {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m J k : ℕ} (hm : 1 ≤ m)
    (hJ1 : 1 ≤ J) (hJ : JH X m = J) (hk : 1 ≤ k) (hJ' : JH X (m + 1) = J + k) :
    LH X (m + 1) = LH X m + LH (shiftBy (-(J : ℤ)) X) 1 := by
  have hX' := noflex_shift hX (-(J : ℤ))
  have hk' := (JH_succ_iff hX hm hJ1 hJ k hk).1 hJ'
  rw [LH_eq_RW hX (by omega) (exists_NH_of_JH (by omega)),
    LH_eq_RW hX hm (exists_NH_of_JH (by omega)),
    LH_eq_RW hX' le_rfl (exists_NH_of_JH (by omega)), hJ', hJ, hk', RW_shift]

end FK2
end GMS
