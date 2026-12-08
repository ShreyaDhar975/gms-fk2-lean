import FV.BulkShieldDet

/-!
# FV §14, Lemma `lem:bulk-shield`: the word identity for the fresh continuation

`fvf_fresh_iff`: if `X(-r,-1) = c^a Q` (no burgers, `B < a`), `r < J`, `r < N`, then with the
fresh word `X' = X(· - r)` (`IS.shiftBy (-r) X`) and `o = hf(Q) + 1`:
`J = N ∧ X_{-N} = H ∧ X(-N,-1) = c^ℓ H ∧ N_C(X(-N,-r-1)) ≤ B` iff
`J_o^H(X') = N - r ∧ L_o^H(X') = (a + #c(Q)) - ℓ ∧ N_C(X'(-J_o^H,-1)) ≤ B`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open GMS.XA GMS.FK2
open scoped Classical

noncomputable section

namespace FV

lemma fvf_V_succ (X : Seq) (r i : ℕ) :
    fvf_W (IS.shiftBy (-(r : ℤ)) X) (i + 1) =
      Reduced.stepLeft (X (-((r + (i + 1) : ℕ) : ℤ))) (fvf_W (IS.shiftBy (-(r : ℤ)) X) i) := by
  rw [fvf_W_succ]; congr 1; simp only [IS.shiftBy]; congr 1; push_cast; ring

lemma fvf_Z_succ (X : Seq) (r i : ℕ) :
    fvf_W X (r + (i + 1)) =
      Reduced.stepLeft (X (-((r + (i + 1) : ℕ) : ℤ))) (fvf_W X (r + i)) :=
  fvf_W_succ X (r + i)

lemma fvf_inv2_all (X : Seq) (r a : ℕ) (Q : List Demand)
    (h0 : fvf_W X r = ⟨List.replicate a (.ord .C) ++ Q, []⟩) :
    ∀ i, cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) i) .C ≤ a →
      cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) i) .H ≤ fvf_hf Q →
      fvf_Inv2 a (fvf_hf Q) (Q.count (.ord .C)) (fvf_W (IS.shiftBy (-(r : ℤ)) X) i)
        (fvf_W X (r + i))
  | 0, _, _ => ⟨Q, by simp [fvf_W_zero, h0, Reduced.empty, cB],
      by simp [fvf_W_zero, Reduced.empty, cB], rfl⟩
  | i + 1, hc, hh => by
    rw [fvf_V_succ] at hc hh ⊢
    rw [fvf_Z_succ]
    exact fvf_inv2_step _ _ _ _ _ _ (fvf_inv2_all X r a Q h0 i
      ((fvf_cB_stepLeft_le _ _ _).trans hc) ((fvf_cB_stepLeft_le _ _ _).trans hh)) hc hh

lemma fvf_below (Y : Seq) (o' M : ℕ)
    (hM : ∀ j, 1 ≤ j → j ≤ M → cB (fvf_W Y j) .H ≠ o' + 1) :
    ∀ i ≤ M, cB (fvf_W Y i) .H ≤ o' := by
  intro i hi
  induction i with
  | zero => simp [fvf_W_zero, Reduced.empty, cB]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := fvf_cB_succ Y .H i
    have h3 := hM (i + 1) (by omega) hi
    omega

theorem fvf_fresh_iff (X : Seq) {N r a ℓ B : ℕ} {Q : List Demand} (hrN : r < N) (hBa : B < a)
    (h0 : fvf_W X r = ⟨List.replicate a (.ord .C) ++ Q, []⟩)
    (hJr : (r : ℕ∞) < fvf_J X) :
    (fvf_J X = N ∧ X (-(N : ℤ)) = .burger .H ∧
        fvf_W X N = ⟨List.replicate ℓ (.ord .C), [.H]⟩ ∧
        cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) (N - r)) .C ≤ B) ↔
      (JH (IS.shiftBy (-(r : ℤ)) X) (fvf_hf Q + 1) = N - r ∧
        LH (IS.shiftBy (-(r : ℤ)) X) (fvf_hf Q + 1) = ((a + Q.count (.ord .C) : ℕ) : ℤ) - ℓ ∧
        NC (IS.shiftBy (-(r : ℤ)) X) (JH (IS.shiftBy (-(r : ℤ)) X) (fvf_hf Q + 1)) ≤ B) := by
  obtain ⟨n', rfl⟩ : ∃ n', N = r + (n' + 1) := ⟨N - r - 1, by omega⟩
  rw [show r + (n' + 1) - r = n' + 1 by omega]
  set o' := fvf_hf Q
  have hbr := (fvf_J_lt_iff X r).1 hJr
  have hinv := fvf_inv2_all X r a Q h0
  constructor
  · rintro ⟨hJ, hXN, hWN, hc⟩
    have hcb : ∀ i ≤ n' + 1, cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) i) .C ≤ B := fun i hi =>
      (fvf_cB_mono (IS.shiftBy (-(r : ℤ)) X) .C hi).trans hc
    obtain ⟨-, hbN, hbelow⟩ := (fvf_J_eq_iff X _).1 hJ
    have hex : ∃ j, 1 ≤ j ∧ j ≤ n' + 1 ∧ cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) j) .H = o' + 1 := by
      by_contra hne
      push Not at hne
      have hb := fvf_below (IS.shiftBy (-(r : ℤ)) X) o' (n' + 1) (fun j h1 h2 => hne j h1 h2) (n' + 1) le_rfl
      obtain ⟨Q', hZ, -⟩ := hinv (n' + 1) ((hcb _ le_rfl).trans hBa.le) hb
      exact hbN (by rw [hZ])
    obtain ⟨j0, hj01, hj0n, hj0⟩ := hex
    have hex' : ∃ j, 1 ≤ j ∧ NH (IS.shiftBy (-(r : ℤ)) X) j = o' + 1 := ⟨j0, hj01, hj0⟩
    obtain ⟨hJH1, hNHo, hmin⟩ := JH_spec hex'
    have hJ0 : JH (IS.shiftBy (-(r : ℤ)) X) (o' + 1) ≤ j0 := by
      by_contra hlt; exact hmin j0 hj01 (by omega) hj0
    obtain ⟨i, hi⟩ : ∃ i, JH (IS.shiftBy (-(r : ℤ)) X) (o' + 1) = i + 1 := ⟨JH (IS.shiftBy (-(r : ℤ)) X) (o' + 1) - 1, by omega⟩
    rw [hi] at hNHo hmin hJ0
    have hbi := fvf_below (IS.shiftBy (-(r : ℤ)) X) o' i (fun j h1 h2 => hmin j h1 (by omega)) i le_rfl
    have hinvi := hinv i ((hcb i (by omega)).trans hBa.le) hbi
    have hhi : cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) i) .H = o' := by
      have := fvf_cB_succ (IS.shiftBy (-(r : ℤ)) X) .H i; rw [fvf_NH_eq] at hNHo; omega
    have hNHo' : cB (Reduced.stepLeft (X (-((r + (i + 1) : ℕ) : ℤ))) (fvf_W (IS.shiftBy (-(r : ℤ)) X) i)) .H = o' + 1 := by
      rw [← fvf_V_succ]; exact hNHo
    obtain ⟨-, hord, hcc, hZ⟩ := fvf_final _ _ _ _ _ _ hinvi hhi hNHo'
    rw [← fvf_V_succ] at hord hcc
    rw [← fvf_Z_succ] at hZ
    have hin : n' = i := by
      by_contra hne
      have := hbelow (r + (i + 1)) (by omega) (by omega)
      rw [hZ] at this; simp at this
    subst hin
    rw [hZ] at hWN
    have hL := congrArg (fun z : Reduced => z.orders.length) hWN
    simp only [List.length_replicate] at hL
    have hca : cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) n') .C ≤ a := (hcb n' (by omega)).trans hBa.le
    refine ⟨hi, ?_, ?_⟩
    · rw [LH, hi]
      change ((cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) (n' + 1)) .C : ℕ) : ℤ) - ((fvf_W (IS.shiftBy (-(r : ℤ)) X) (n' + 1)).orders.count (.ord .C) : ℕ)
        = _
      rw [hord, hcc, ← hL]
      push_cast
      omega
    · rw [hi]; exact hcb _ le_rfl
  · rintro ⟨hJH, hLH, hNC⟩
    have hex : ∃ j, 1 ≤ j ∧ NH (IS.shiftBy (-(r : ℤ)) X) j = o' + 1 := by
      by_contra hne; rw [JH, dif_neg hne] at hJH; omega
    obtain ⟨-, hNHo, hmin⟩ := JH_spec hex
    rw [hJH] at hNHo hmin hNC
    have hcb : ∀ i ≤ n' + 1, cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) i) .C ≤ B := fun i hi =>
      (fvf_cB_mono (IS.shiftBy (-(r : ℤ)) X) .C hi).trans hNC
    have hbl := fvf_below (IS.shiftBy (-(r : ℤ)) X) o' n' (fun j h1 h2 => hmin j h1 (by omega))
    have hinvi := hinv n' ((hcb n' (by omega)).trans hBa.le) (hbl n' le_rfl)
    have hhi : cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) n') .H = o' := by
      have := fvf_cB_succ (IS.shiftBy (-(r : ℤ)) X) .H n'; have := hbl n' le_rfl; rw [fvf_NH_eq] at hNHo; omega
    have hNHo' : cB (Reduced.stepLeft (X (-((r + (n' + 1) : ℕ) : ℤ))) (fvf_W (IS.shiftBy (-(r : ℤ)) X) n')) .H =
        o' + 1 := by
      rw [← fvf_V_succ]; exact hNHo
    obtain ⟨hs, hord, hcc, hZ⟩ := fvf_final _ _ _ _ _ _ hinvi hhi hNHo'
    rw [← fvf_V_succ] at hord hcc
    rw [← fvf_Z_succ] at hZ
    have hca : cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) n') .C ≤ a := (hcb n' (by omega)).trans hBa.le
    refine ⟨?_, hs, ?_, hcb _ le_rfl⟩
    · rw [fvf_J_eq_iff]
      refine ⟨by omega, by rw [hZ]; simp, fun j hj1 hj2 => ?_⟩
      rcases Nat.lt_or_ge r j with hrj | hrj
      · obtain ⟨i, rfl⟩ : ∃ i, j = r + i := ⟨j - r, by omega⟩
        obtain ⟨Q', hZ', -⟩ := hinv i ((hcb i (by omega)).trans hBa.le) (hbl i (by omega))
        rw [hZ']
      · exact hbr j hj1 hrj
    · rw [hZ]
      congr 2
      rw [LH, hJH] at hLH
      change ((cB (fvf_W (IS.shiftBy (-(r : ℤ)) X) (n' + 1)) .C : ℕ) : ℤ) - ((fvf_W (IS.shiftBy (-(r : ℤ)) X) (n' + 1)).orders.count (.ord .C) : ℕ)
        = _ at hLH
      rw [hord, hcc] at hLH
      push_cast at hLH
      omega

end FV
