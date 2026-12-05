import GMSFK2.JLConv

/-!
# Parity of `(J_m^H, L_m^H)`

Every non-`F` symbol changes `RW_H + RW_C` by `±1`, so `RW_H(k) + RW_C(k) ≡ k (mod 2)`. At `J_m^H`,
`RW_H = m` and `RW_C = L_m^H`, so `J_m^H ≡ m + L_m^H (mod 2)` (`JH_LH_parity`). So
`P(J_m^H = k, L_m^H = l) = 0` unless `k + l + m` is even (`qJL_parity`). This is the reason for the
factor `2` in the corrected local limit theorem (see PROGRESS_LOG).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

lemma val_add_val_odd (s : Sym) (hs : s ≠ .flex) : Odd (val .H s + val .C s) := by
  rcases s with b | b | _
  · cases b <;> simp [val_burger]
  · cases b <;> simp [val_order]
  · exact absurd rfl hs

lemma RW_add_parity {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (k : ℕ) :
    Even (RW X .H k + RW X .C k + k) := by
  induction k with
  | zero => simp [RW_zero]
  | succ k ih =>
    rw [RW_succ, RW_succ]
    have := val_add_val_odd _ (hX (-1 - (k : ℤ)))
    have e : RW X .H k + val .H (Y X (-1 - (k : ℤ))) + (RW X .C k + val .C (Y X (-1 - (k : ℤ)))) +
        ((k + 1 : ℕ) : ℤ) = (RW X .H k + RW X .C k + k) +
          (val .H (Y X (-1 - (k : ℤ))) + val .C (Y X (-1 - (k : ℤ))) + 1) := by push_cast; ring
    rw [e]
    exact ih.add (this.add_one)

/-- **`J_m^H + L_m^H + m` is even.** -/
theorem JH_LH_parity {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m)
    (hJ : 1 ≤ JH X m) : Even ((JH X m : ℤ) + LH X m + m) := by
  obtain ⟨hJm, -⟩ := (JH_hit_iff hX hm (JH X m)).1 ⟨hJ, rfl⟩
  rw [LH_eq_RW hX hm (exists_NH_of_JH hJ)]
  have := RW_add_parity hX (JH X m)
  rw [hJm] at this
  have e : (JH X m : ℤ) + RW X .C (JH X m) + m = (m + RW X .C (JH X m) + JH X m) := by ring
  rw [e]; exact this

theorem qJL_parity (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (l : ℤ)
    (h : ¬ Even ((k : ℤ) + l + m)) : qJL p m k l = 0 := by
  have h0 := ae_iff.1 (ae_noflex p)
  refine measure_mono_null (fun X hX' => ?_) h0
  intro hX
  obtain ⟨h1, h2, h3⟩ := hX'
  have := JH_LH_parity hX hm h1
  rw [h2, h3] at this
  exact h this

end FK2
end GMS
