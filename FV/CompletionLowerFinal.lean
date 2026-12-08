import FV.CompletionLowerStep

/-!
# FV result 31 (`prop:lc-lower`): the final completion block (deterministic part)

Given a burger-free word `z = X(−T,−1)` with order word `O`, followed (backwards) by a fresh block
stopped at its `o(z)`-th hamburger record at time `n − T`, with net cheeseburger count
`c(z) − l` and at most `c_f(z)` cheeseburgers: then `J = n`, `X(−n,−1) = h c^l` and `T` is a
shielding witness (tex l.3316-3330).
-/

open Sheffield MeasureTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)

noncomputable section

namespace FV

lemma fve_W_Jtime_eq {X : Seq} {n : ℕ} (hn : 1 ≤ n) (hne : (window X (-(n : ℤ)) (-1)).burgers ≠ [])
    (hlt : ∀ j, 1 ≤ j → j < n → (window X (-(j : ℤ)) (-1)).burgers = []) : Jtime X = n := by
  have hmem : n ∈ {j : ℕ | 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []} := ⟨hn, hne⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hs := Nat.sInf_mem ⟨n, hmem⟩
  by_contra hc; push Not at hc
  exact hs.2 (hlt _ hs.1 hc)

lemma fve_W_nil_of_le {X : Seq} {j T : ℕ} (hjT : j ≤ T)
    (hP : (window X (-(T : ℤ)) (-1)).burgers = []) : (window X (-(j : ℤ)) (-1)).burgers = [] := by
  obtain ⟨t, ht⟩ := fvd_R_burgers_suffix X hjT
  rw [hP] at ht
  exact List.append_eq_nil_iff.1 ht.symm |>.2

/-- Absorbing a pre-record block: no burgers survive. -/
lemma fve_W_absorb {s : List Burger} {O : List Demand} (hC : s.count .C ≤ fvd_cf O)
    (hH : s.count .H ≤ O.count (.ord .H) + O.count .flex) : (fvd_R_run s O).1 = [] := by
  have hok := fvd_R_shieldOK_of_count_C hC
  have hCn := fvd_R_C_not_mem_of_shieldOK hok
  refine fvd_R_nil_of_count (List.count_eq_zero.2 hCn) ?_
  by_contra h0
  have hHm : Burger.H ∈ (fvd_R_run s O).1 := List.count_pos_iff.1 (by omega)
  have := fvd_R_count_H_eq_of_shieldOK hok hHm
  omega

/-- **The final block.** -/
theorem fve_W_final {X : Seq} {n T l a Hs : ℕ} (hTn : T < n) (haT : a ≤ T)
    (hP : (window X (-(T : ℤ)) (-1)).burgers = [])
    (hHs : Hs ≤ fvd_hf (window X (-(T : ℤ)) (-1)).orders)
    (hJ : 1 ≤ JH (shiftBy (-(T : ℤ)) X) ((window X (-(T : ℤ)) (-1)).orders.count (.ord .H) +
        (window X (-(T : ℤ)) (-1)).orders.count .flex + 1))
    (hk : JH (shiftBy (-(T : ℤ)) X) ((window X (-(T : ℤ)) (-1)).orders.count (.ord .H) +
        (window X (-(T : ℤ)) (-1)).orders.count .flex + 1) = n - T)
    (hL : LH (shiftBy (-(T : ℤ)) X) ((window X (-(T : ℤ)) (-1)).orders.count (.ord .H) +
        (window X (-(T : ℤ)) (-1)).orders.count .flex + 1) =
        ((window X (-(T : ℤ)) (-1)).orders.count (.ord .C) : ℤ) - l)
    (hNC : NC (shiftBy (-(T : ℤ)) X) (n - T) ≤ fvd_cf (window X (-(T : ℤ)) (-1)).orders) :
    Jtime X = n ∧ window X (-(n : ℤ)) (-1) = fve_target l ∧ fvd_R_pi a Hs X < Jtime X := by
  set O := (window X (-(T : ℤ)) (-1)).orders with hO
  set o := O.count (.ord .H) + O.count .flex + 1 with ho
  set Y := shiftBy (-(T : ℤ)) X with hY
  obtain ⟨r1, r2, r3, r4⟩ := fve_W_recH (Y := Y) (by omega) hJ
  rw [hk] at r1 r2 r3 r4
  set R := window Y (-((n - T : ℕ) : ℤ)) (-1) with hR
  have hw := fve_W_block X T (n - T)
  rw [← hY, ← hR, ← hO, hP, List.append_nil, Nat.add_sub_cancel' hTn.le] at hw
  -- the final run
  have hok : fvd_shieldOK R.burgers O = true := fvd_R_shieldOK_of_count_C (by rw [r3]; exact hNC)
  have hCn := fvd_R_C_not_mem_of_shieldOK hok
  have hHle := fvd_R_count_H_le R.burgers O
  rw [r2] at hHle
  have hHm : Burger.H ∈ (fvd_R_run R.burgers O).1 := List.count_pos_iff.1 (by omega)
  have hHeq := fvd_R_count_H_eq_of_shieldOK hok hHm
  rw [r2] at hHeq
  have hc1 : (fvd_R_run R.burgers O).1.count .H = 1 := by rw [ho] at hHeq; omega
  have hs1 : (fvd_R_run R.burgers O).1 = [Burger.H] := by
    have hlen := fve_W_len_bur (fvd_R_run R.burgers O).1
    rw [List.count_eq_zero.2 hCn, hc1] at hlen
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hlen
    rw [hb] at hHm ⊢; simp at hHm; rw [hHm]
  have hu := fve_W_run_H_mem R.burgers O hHm
  have hlenu := fve_W_len_run R.burgers O
  rw [hs1, fve_W_len_dem O, fve_W_len_bur R.burgers, r2, r3] at hlenu
  simp only [List.length_singleton] at hlenu
  rw [ho] at hlenu
  obtain ⟨a1, -, -⟩ := fve_W_allC_count r1
  have hcfC : fvd_cf O ≤ O.count (.ord .C) := by
    unfold fvd_cf fvd_pre
    exact (List.takeWhile_prefix _).sublist.count_le _
  have hwin : window X (-(n : ℤ)) (-1) = fve_target l := by
    rw [hw, hs1]
    unfold fve_target
    congr 1
    apply List.eq_replicate_iff.2
    refine ⟨?_, fun o hmem => ?_⟩
    · rw [List.length_append, ← a1]
      have : ((R.orders.count (.ord .C)) : ℤ) + (fvd_R_run R.burgers O).2.length = l := by
        rw [r4, hL]; push_cast; omega
      omega
    · rcases List.mem_append.1 hmem with h | h
      · exact r1 _ h
      · exact hu _ h
  have hJt : Jtime X = n := by
    refine fve_W_Jtime_eq (by omega) (by rw [hwin]; simp [fve_target]) fun j hj1 hjn => ?_
    by_cases hjT : j ≤ T
    · exact fve_W_nil_of_le hjT hP
    · obtain ⟨j', rfl⟩ : ∃ j', j = T + j' := ⟨j - T, by omega⟩
      have hw' := fve_W_block X T j'
      rw [← hY, ← hO, hP, List.append_nil] at hw'
      rw [hw']
      simp only
      apply fve_W_absorb
      · have : NC Y j' ≤ NC Y (n - T) := GMS.FK2.cl_NC_mono Y (by omega)
        exact this.trans hNC
      · have := fvd_R_NH_lt_of_lt_JH (X := Y) (m := o) (j := j') (by omega) hJ (by rw [hk]; omega)
        rw [fvd_R_NH_eq] at this; omega
  refine ⟨hJt, hwin, ?_⟩
  have hcond : fvd_R_cond a Hs X T := by
    refine ⟨haT, hHs, ?_⟩
    rw [hJt, fvd_R_window_shift X hTn.le]
    exact hok
  exact lt_of_le_of_lt (fvd_R_pi_le_of (by rw [hJt]; exact hTn) hcond) (by rw [hJt]; exact hTn)

end FV
