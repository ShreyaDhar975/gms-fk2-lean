import FV.LargeBlockRoot1
import FV.EndpointCount

/-!
# FV §10, Lemma `lem:lb-uniform-root`: rooted decorated maps are rigid

The triangle graph of the finite map of a closed word is connected "from the root":
for `k ∈ [0, N-1)`, `k + 1 ∈ {π k, π (partner k)}` (`fvl_r_succ`). Hence an automorphism of
the decorated map fixing the root triangle `0` is the identity on `fvl_E N` (`fvl_r_rigid`).
-/

open Sheffield Sheffield.Proved Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

/-- On a closed word, a burger of `[1, N)` is matched inside `[1, N]`. -/
lemma fvl_r_match_le {Y : Seq} {n : ℕ} (hE : window Y 1 (2 * (n : ℤ)) = Reduced.empty)
    {j o : ℤ} (hj1 : 1 ≤ j) (hj2 : j < 2 * (n : ℤ)) (h : IsMatch Y j o) : o ≤ 2 * (n : ℤ) := by
  by_contra ho
  obtain ⟨-, b, -, -, hall⟩ := h
  have hb := hall (2 * (n : ℤ)) hj2 (by omega)
  have hseg := segment_append Y 1 (j - 1) (2 * (n : ℤ)) (by omega) (by omega)
  rw [show j - 1 + 1 = j by ring] at hseg
  have hsuf := burgers_suffix_reduce_append (segment Y 1 (j - 1)) (segment Y j (2 * (n : ℤ)))
  rw [← hseg] at hsuf
  have : b ∈ (window Y 1 (2 * (n : ℤ))).burgers := hsuf.subset hb
  rw [hE] at this
  simp [Reduced.empty] at this

lemma fvl_r_mod_self {M z : ℤ} (h0 : 0 ≤ z) (h1 : z < M) : z % M = z :=
  Int.emod_eq_of_lt h0 h1

/-- `k + 1 ∈ {π k, π (partner k)}` for `k ∈ [0, N - 1)`. -/
theorem fvl_r_succ {n : ℕ} {X : Seq} (hX : fvl_closed (2 * n) X) {k : ℤ} (hk0 : 0 ≤ k)
    (hk : k + 1 < 2 * (n : ℤ)) :
    fvl_nx (2 * n) X k = k + 1 ∨ fvl_nx (2 * n) X (fvl_pt (2 * n) X k) = k + 1 := by
  set Y := fvl_hat (2 * n) X with hYdef
  have hE : window Y 1 (2 * (n : ℤ)) = Reduced.empty := by
    have := (fvl_closed_hat (N := 2 * n) X).2 hX
    unfold fvl_closed at this
    exact_mod_cast this
  unfold fvl_nx fvl_pt
  rw [← hYdef]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  unfold GMS.FK.loopNext GMS.FK.partner
  by_cases hc : Y (k + 1) = .flex ∨ FictB Y (k + 1)
  swap
  · left; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact fvl_r_mod_self (by omega) (by omega)
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  rcases hc with hfl | ⟨⟨b, hb⟩, hfl⟩
  · rcases hp : phi Y (k + 1) with _ | m
    · left
      simp only [mate, hp, Option.getD_none]
      exact fvl_r_mod_self (by omega) (by omega)
    · right
      have hM := fve_ep_phi_flex hfl hp
      have hm1 := fve_ep_internal (n := n) hE (by omega) (by omega) hM
      have hmlt := hM.1
      have hmate : mate Y (k + 1) = m := by simp [mate, hp]
      rw [hmate, show (m - 1) % (2 * (n : ℤ)) = m - 1 from fvl_r_mod_self (by omega) (by omega)]
      have hpm : phi Y m = some (k + 1) := fve_ep_phi_eq_some.2 (Or.inl hM)
      have hmm : mate Y m = k + 1 := by simp [mate, hpm]
      obtain ⟨β, hβ⟩ := fve_ep_isMatch_left hM
      have hc' : Y (m - 1 + 1) = .flex ∨ FictB Y (m - 1 + 1) := by
        rw [show m - 1 + 1 = m by ring]
        exact Or.inr ⟨⟨β, hβ⟩, by rw [hmm]; exact hfl⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), show m - 1 + 1 = m by ring, hmm]
      exact fvl_r_mod_self (by omega) (by omega)
  · rcases hp : phi Y (k + 1) with _ | o
    · exfalso
      simp only [mate, hp, Option.getD_none] at hfl
      rw [hb] at hfl; cases hfl
    · right
      have hM : IsMatch Y (k + 1) o := by
        rcases fve_ep_phi_eq_some.1 hp with h | h
        · exact h
        · exact absurd hb (fve_ep_isMatch_right h b)
      have hle := fvl_r_match_le hE (by omega) hk hM
      have hlt := hM.1
      have hmate : mate Y (k + 1) = o := by simp [mate, hp]
      rw [hmate] at hfl ⊢
      rw [show (o - 1) % (2 * (n : ℤ)) = o - 1 from fvl_r_mod_self (by omega) (by omega)]
      have hpo : phi Y o = some (k + 1) := fve_ep_phi_eq_some.2 (Or.inr hM)
      have hoo : mate Y o = k + 1 := by simp [mate, hpo]
      have hc' : Y (o - 1 + 1) = .flex ∨ FictB Y (o - 1 + 1) := by
        rw [show o - 1 + 1 = o by ring]; exact Or.inl hfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), show o - 1 + 1 = o by ring, hoo]
      exact fvl_r_mod_self (by omega) (by omega)

/-- **Rigidity**: an automorphism of the decorated map of a closed word fixing the root
triangle `0` is the identity on the triangle labels. -/
theorem fvl_r_rigid {n : ℕ} {X : Seq} (hX : fvl_closed (2 * n) X) {α : ℤ → ℤ}
    (hα : fvl_Iso (2 * n) X X α) (h0 : α 0 = 0) : ∀ x ∈ fvl_E (2 * n), α x = x := by
  have key : ∀ k : ℕ, (k : ℤ) < 2 * (n : ℤ) → α k = k := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have hk' : (k : ℤ) ∈ fvl_E (2 * n) := ⟨by omega, by push_cast; omega⟩
      have ihk := ih (by omega)
      push_cast
      rcases fvl_r_succ hX (k := k) (by omega) (by push_cast at hk; omega) with h | h
      · rw [← h, hα.nx _ hk', ihk]
      · rw [← h, hα.nx _ (fvl_r_pt_mem X hk'), hα.pt _ hk', ihk]
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have := key x.toNat (by push_cast at h2; omega)
  rwa [Int.toNat_of_nonneg h1] at this

end FV
