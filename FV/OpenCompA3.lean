import FV.OpenCompA2

/-!
# `fvz_detConv`, part 3: identification of a block mark

For a word `W` with a maximal flexible-order time `(m₀, i₀)` of a reference window
`(α' n, β' n)` containing `an`, and a block window `(w₁, w₂, w₃)` (block length `N`) satisfying
explicit numerical compatibility conditions, the block mark of `τ_1 W` is the block interval
of `(m₀, i₀)` (`fvz_a_blockMark`): every block candidate is nested in it (laminarity
`excursion_laminar` and maximality `maxF_contains`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS

lemma fvz_a_isMatch_tr (W : Seq) (a j : ℤ) :
    IsMatch (GMS.FS.tr 1 W) a j ↔ IsMatch W (a + 1) (j + 1) :=
  Sheffield.Proved.VC.isMatch_shiftBy 1 W a j

/-- **Identification of the block mark.** -/
theorem fvz_a_blockMark {N n : ℕ} (hN : 0 < N) {W : Seq} {α' β' a : ℝ} {m0 i0 : ℤ}
    {w1 w2 w3 : ℝ} (hmax : IsMaxFT n W α' β' m0 i0) (ha : (m0 : ℝ) ≤ a * n ∧ a * n ≤ i0)
    (hw1 : 0 < w1) (hw2 : w2 ≤ 1)
    (c1 : α' * n ≤ 1 - w2 * N) (c2 : -w1 * N ≤ β' * n)
    (c3 : (m0 : ℝ) ≤ -w3 * N) (c4 : 1 - w3 * N ≤ i0)
    (c5 : 1 - w2 * N < m0) (c6 : (i0 : ℝ) < -w1 * N) :
    fvp_g_blockMark N (GMS.FS.tr 1 W) (w1, w2, w3) =
      (-(i0 : ℝ) / N, (1 - (m0 : ℝ)) / N, if W m0 = .burger .H then 1 else 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set Y := GMS.FS.tr 1 W
  set C := {c | fvt_inWin (w1, w2, w3) c ∧ c ∈ fvp_g_blockCand N Y}
  -- every candidate is nested in `(m0, i0)`
  have hnest : ∀ a' j : ℤ, Y j = .flex → IsMatch Y a' j →
      fvt_inWin (w1, w2, w3) ((-1 - (j : ℝ)) / N, -(a' : ℝ) / N,
        if Y a' = .burger .H then 1 else 2) → m0 ≤ a' + 1 ∧ j + 1 ≤ i0 := by
    intro a' j hF hM hw
    obtain ⟨d1, d2, d3, d4⟩ := hw
    simp only at d1 d2 d3 d4
    rw [lt_div_iff₀ hN0] at d1
    rw [div_lt_iff₀ hN0] at d4
    rw [div_le_iff₀ hN0] at d2
    rw [le_div_iff₀ hN0] at d3
    set m := a' + 1
    set i := j + 1
    have hFT : FT W m i := ⟨hF, (fvz_a_isMatch_tr W a' j).1 hM⟩
    have hm : (m : ℝ) = a' + 1 := by simp [m]
    have hi : (i : ℝ) = j + 1 := by simp [i]
    have e1 : (i : ℝ) < -w1 * N := by rw [hi]; linarith
    have e2 : -w3 * N ≤ (i : ℝ) := by rw [hi]; linarith
    have e3 : (m : ℝ) ≤ 1 - w3 * N := by rw [hm]; linarith
    have e4 : 1 - w2 * N < (m : ℝ) := by rw [hm]; linarith
    have hIn : InNI n α' β' m i := ⟨by linarith, by linarith⟩
    rcases excursion_laminar hmax.1.2 hmax.1.1 hFT.2 hFT.1 with (h | h) | h | ⟨h1, h2⟩
    · exfalso
      have : (i0 : ℝ) < m := by exact_mod_cast h
      linarith
    · exfalso
      have : (i : ℝ) < m0 := by exact_mod_cast h
      linarith
    · exact h
    · have h1' : (m : ℝ) ≤ m0 := by exact_mod_cast h1
      have h2' : (i0 : ℝ) ≤ i := by exact_mod_cast h2
      exact maxF_contains hFT hIn ⟨by linarith, by linarith⟩ hmax ha
  have hcand : ∀ c ∈ C, -(i0 : ℝ) / N ≤ c.1 ∧ c.2.1 ≤ (1 - (m0 : ℝ)) / N := by
    rintro c ⟨hw, a', j, -, -, -, hF, hM, rfl⟩
    obtain ⟨e1, e2⟩ := hnest a' j hF hM hw
    have e1' : (m0 : ℝ) ≤ a' + 1 := by exact_mod_cast e1
    have e2' : (j : ℝ) + 1 ≤ i0 := by exact_mod_cast e2
    simp only
    constructor
    · rw [div_le_div_iff_of_pos_right hN0]; linarith
    · rw [div_le_div_iff_of_pos_right hN0]; linarith
  -- the candidate of `(m0, i0)`
  have hmi := hmax.1.2.1
  have hYm : Y (m0 - 1) = W m0 := by show W (m0 - 1 + 1) = W m0; rw [sub_add_cancel]
  have hmemd : ∀ d : ℝ, d = (if W m0 = .burger .H then 1 else 2) →
      ((-(i0 : ℝ) / N, (1 - (m0 : ℝ)) / N, d) : ℝ × ℝ × ℝ) ∈ C := by
    intro d hd
    refine ⟨⟨?_, ?_, ?_, ?_⟩, m0 - 1, i0 - 1, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · simp only; rw [lt_div_iff₀ hN0]; linarith
    · simp only; rw [div_le_iff₀ hN0]; linarith
    · simp only; rw [le_div_iff₀ hN0]; linarith
    · simp only; rw [div_lt_iff₀ hN0]; linarith
    · have : (-(N : ℤ) : ℝ) < m0 := by push_cast; nlinarith
      have : -(N : ℤ) < m0 := by exact_mod_cast this
      omega
    · have : (i0 : ℝ) < 0 := by nlinarith
      have : i0 < 0 := by exact_mod_cast this
      omega
    · show W (i0 - 1 + 1) = .flex; rw [sub_add_cancel]; exact hmax.1.1
    · rw [fvz_a_isMatch_tr, sub_add_cancel, sub_add_cancel]; exact hmax.1.2
    · rw [hYm, hd]; push_cast; ring_nf
  have hc0 := hmemd _ rfl
  have hne : C.Nonempty := ⟨_, hc0⟩
  have hinf : sInf (Prod.fst '' C) = -(i0 : ℝ) / N :=
    IsLeast.csInf_eq ⟨⟨_, hc0, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact (hcand c hc).1⟩
  have hsup : sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' C) = (1 - (m0 : ℝ)) / N :=
    IsGreatest.csSup_eq ⟨⟨_, hc0, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact (hcand c hc).2⟩
  show fvt_markOf C = _
  unfold fvt_markOf
  rw [if_pos hne, hinf, hsup]
  congr 2
  by_cases h : W m0 = .burger .H
  · rw [if_pos h, if_pos (hmemd 1 (by rw [if_pos h]))]
  · rw [if_neg h, if_neg]
    rintro ⟨-, a', j, -, -, -, -, -, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, e2, e3⟩ := he
    have ha' : (a' : ℝ) = m0 - 1 := by
      have := (div_left_inj' hN0.ne').mp e2; linarith
    have ha'' : a' = m0 - 1 := by exact_mod_cast ha'
    subst ha''
    rw [hYm, if_neg h] at e3
    norm_num at e3

end FV
