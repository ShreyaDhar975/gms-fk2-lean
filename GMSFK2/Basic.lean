import GMSConeTimes

/-!
# Gwynne–Sun, "Scaling limits for the critical Fortuin–Kasteleyn model on a random planar map II:
local estimates and empty reduced word exponent" (arXiv 1505.03375): basic objects

* `NH X j`: the number of hamburgers in `X(−j, −1)`. (`NC` is the cheeseburger count.)
* `JH X m`: `J_m^H = inf {j ≥ 1 : N_H(X(−j, −1)) = m}`, the `m`-th time a hamburger is added to
  the stack when the word is read backward (junk value `0` if there is no such time).
* `LH X m`: `L_m^H = d^*(X(−J_m^H, −1))`, the number of cheeseburgers minus the number of
  cheeseburger orders in `X(−J_m^H, −1)`.
* `LocalEvent n h c`: the event `E_n^{h,c}` of Definition `def-local-event`: `X(1, n)` contains no
  orders, `h` hamburgers and `c` cheeseburgers.
* `EmptyEvent n`: the event `X(1, 2n) = ∅` of Theorem `thm-empty-prob`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- `N_H(X(−j, −1))`. -/
def NH (X : Seq) (j : ℕ) : ℕ := cB (window X (-(j : ℤ)) (-1)) .H

/-- `N_C(X(−j, −1))`. -/
def NC (X : Seq) (j : ℕ) : ℕ := cB (window X (-(j : ℤ)) (-1)) .C

/-- `J_m^H`: the least `j ≥ 1` with `N_H(X(−j, −1)) = m` (junk value `0`). -/
def JH (X : Seq) (m : ℕ) : ℕ := if h : ∃ j, 1 ≤ j ∧ NH X j = m then Nat.find h else 0

/-- `L_m^H = d^*(X(−J_m^H, −1))`. -/
def LH (X : Seq) (m : ℕ) : ℤ :=
  (cB (window X (-(JH X m : ℤ)) (-1)) .C : ℤ) - cO (window X (-(JH X m : ℤ)) (-1)) .C

/-- The event `E_n^{h,c}` (Definition `def-local-event`). -/
def LocalEvent (n h c : ℕ) : Set Seq :=
  {X | (window X 1 n).orders = [] ∧ cB (window X 1 n) .H = h ∧ cB (window X 1 n) .C = c}

/-- The event `X(1, 2n) = ∅` (Theorem `thm-empty-prob`). -/
def EmptyEvent (n : ℕ) : Set Seq := {X | window X 1 (2 * n) = Reduced.empty}

lemma JH_spec {X : Seq} {m : ℕ} (h : ∃ j, 1 ≤ j ∧ NH X j = m) :
    1 ≤ JH X m ∧ NH X (JH X m) = m ∧ ∀ j, 1 ≤ j → j < JH X m → NH X j ≠ m := by
  have e : JH X m = Nat.find h := by simp only [JH, dif_pos h]
  rw [e]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj hlt hj' => ?_⟩
  exact Nat.find_min h hlt ⟨hj, hj'⟩

end FK2
end GMS
