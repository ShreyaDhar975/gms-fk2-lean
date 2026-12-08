import FV.ShieldWalkBase

/-! # FV §5: the race event and the gap through the three-sequence model
(eqs. `rw-reflection`, `rw-survival`) -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FV

/-! ## Deterministic helper lemmas -/

lemma fvd_W_cT_succ (b : ℕ → Bool) (n : ℕ) :
    fvd_W_cT b (n + 1) = fvd_W_cT b n + (if b n = true then 1 else 0) := by
  unfold fvd_W_cT
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

lemma fvd_W_cF_succ (b : ℕ → Bool) (n : ℕ) :
    fvd_W_cF b (n + 1) = fvd_W_cF b n + (if b n = false then 1 else 0) := by
  unfold fvd_W_cF
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

lemma fvd_W_R_cT_add_cF (b : ℕ → Bool) (n : ℕ) : fvd_W_cT b n + fvd_W_cF b n = n := by
  induction n with
  | zero => simp [fvd_W_cT, fvd_W_cF]
  | succ n ih =>
    rw [fvd_W_cT_succ, fvd_W_cF_succ]
    cases b n <;> simp <;> omega

lemma fvd_W_R_cF_mono (b : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : fvd_W_cF b m ≤ fvd_W_cF b n := by
  unfold fvd_W_cF
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma fvd_W_cF_ivt (b : ℕ → Bool) (n : ℕ) :
    ∀ k ≤ fvd_W_cF b n, ∃ j ≤ n, fvd_W_cF b j = k := by
  induction n with
  | zero => intro k hk; exact ⟨0, le_rfl, by simp [fvd_W_cF] at hk ⊢; omega⟩
  | succ n ih =>
    intro k hk
    by_cases hkn : k ≤ fvd_W_cF b n
    · obtain ⟨j, hj, hj'⟩ := ih k hkn; exact ⟨j, by omega, hj'⟩
    · refine ⟨n + 1, le_rfl, ?_⟩
      have := fvd_W_cF_succ b n
      split_ifs at this <;> omega

lemma fvd_W_SH_Phi (b : ℕ → Bool) (y z : ℕ → ℤ) (n : ℕ) :
    fvd_SH (fvd_W_Phi ((b, y), z)) n = fvd_W_Z y (fvd_W_cT b n) := by
  induction n with
  | zero => simp [fvd_SH, fvd_Swalk, fvd_W_Z, fvd_W_cT]
  | succ n ih =>
    have e : fvd_SH (fvd_W_Phi ((b, y), z)) (n + 1) = fvd_SH (fvd_W_Phi ((b, y), z)) n +
        (if b n = true then y (fvd_W_cT b n) else 0) := by
      simp only [fvd_SH, fvd_Swalk, Finset.sum_range_succ, fvd_W_Phi]
      cases b n <;> simp
    rw [e, ih, fvd_W_cT_succ]
    cases b n <;> simp [fvd_W_Z, Finset.sum_range_succ]

lemma fvd_W_SC_Phi (b : ℕ → Bool) (y z : ℕ → ℤ) (n : ℕ) :
    fvd_SC (fvd_W_Phi ((b, y), z)) n = fvd_W_Z z (fvd_W_cF b n) := by
  induction n with
  | zero => simp [fvd_SC, fvd_Swalk, fvd_W_Z, fvd_W_cF]
  | succ n ih =>
    have e : fvd_SC (fvd_W_Phi ((b, y), z)) (n + 1) = fvd_SC (fvd_W_Phi ((b, y), z)) n +
        (if b n = false then z (fvd_W_cF b n) else 0) := by
      simp only [fvd_SC, fvd_Swalk, Finset.sum_range_succ, fvd_W_Phi]
      cases b n <;> simp
    rw [e, ih, fvd_W_cF_succ]
    cases b n <;> simp [fvd_W_Z, Finset.sum_range_succ]

/-- Skip-free walk: at its first passage below `-h` it equals `-h`. -/
lemma fvd_W_Z_hit_eq {y : ℕ → ℤ} (hy : ∀ i, -1 ≤ y i) {h : ℕ}
    (hx : ∃ k, fvd_W_Z y k ≤ -(h : ℤ)) :
    fvd_W_Z y (fvd_W_hit y h) = -(h : ℤ) ∧ ∀ k < fvd_W_hit y h, -(h : ℤ) < fvd_W_Z y k := by
  classical
  have e : fvd_W_hit y h = Nat.find hx := by unfold fvd_W_hit; rw [dite_eq_left_of_eq_true (eq_true hx)]
  have hs := Nat.find_spec hx
  have hmin : ∀ k < Nat.find hx, -(h : ℤ) < fvd_W_Z y k := fun k hk =>
    lt_of_not_ge (Nat.find_min hx hk)
  rw [e]
  refine ⟨?_, hmin⟩
  rcases hN : Nat.find hx with _ | m
  · rw [hN] at hs; simp [fvd_W_Z] at hs ⊢; omega
  · rw [hN] at hs hmin
    have h1 := hmin m (by omega)
    have h2 : fvd_W_Z y (m + 1) = fvd_W_Z y m + y m := by simp [fvd_W_Z, Finset.sum_range_succ]
    have := hy m
    omega

lemma fvd_W_R_pos_spec {b : ℕ → Bool} (hb : ∀ k, ∃ n, k ≤ fvd_W_cT b n) (k : ℕ) :
    fvd_W_cT b (fvd_W_pos b k) = k ∧ (∀ n < fvd_W_pos b k, fvd_W_cT b n < k) ∧
      ∀ n, k ≤ fvd_W_cT b n → fvd_W_pos b k ≤ n := by
  classical
  have e : fvd_W_pos b k = Nat.find (hb k) := by unfold fvd_W_pos; rw [dite_eq_left_of_eq_true (eq_true (hb k))]
  have hs := Nat.find_spec (hb k)
  have hmin : ∀ n < Nat.find (hb k), fvd_W_cT b n < k := fun n hn =>
    lt_of_not_ge (Nat.find_min (hb k) hn)
  rw [e]
  refine ⟨?_, hmin, fun n hn => Nat.find_min' _ hn⟩
  rcases hN : Nat.find (hb k) with _ | m
  · rw [hN] at hs; simp [fvd_W_cT] at hs ⊢; omega
  · rw [hN] at hs hmin
    have h1 := hmin m (by omega)
    have h2 := fvd_W_cT_succ b m
    split_ifs at h2 <;> omega

/-- The first atom time with `S^H = -h` is `pos b (hit y h)`. -/
lemma fvd_W_atom_first {b : ℕ → Bool} {y z : ℕ → ℤ} (hb : ∀ k, ∃ n, k ≤ fvd_W_cT b n)
    (hy : ∀ i, -1 ≤ y i) {h : ℕ} (hx : ∃ k, fvd_W_Z y k ≤ -(h : ℤ)) :
    fvd_SH (fvd_W_Phi ((b, y), z)) (fvd_W_pos b (fvd_W_hit y h)) = -(h : ℤ) ∧
      (∀ j < fvd_W_pos b (fvd_W_hit y h), -(h : ℤ) < fvd_SH (fvd_W_Phi ((b, y), z)) j) ∧
      ∀ n, fvd_SH (fvd_W_Phi ((b, y), z)) n = -(h : ℤ) → fvd_W_pos b (fvd_W_hit y h) ≤ n := by
  classical
  obtain ⟨hZ, hZmin⟩ := fvd_W_Z_hit_eq hy hx
  obtain ⟨hP, hPmin, hPle⟩ := fvd_W_R_pos_spec hb (fvd_W_hit y h)
  refine ⟨?_, ?_, ?_⟩
  · rw [fvd_W_SH_Phi, hP, hZ]
  · intro j hj; rw [fvd_W_SH_Phi]; exact hZmin _ (hPmin j hj)
  · intro n hn
    rw [fvd_W_SH_Phi] at hn
    apply hPle
    have e : fvd_W_hit y h = Nat.find hx := by unfold fvd_W_hit; rw [dite_eq_left_of_eq_true (eq_true hx)]
    rw [e]; exact Nat.find_min' _ hn.le


/-- eq. `rw-survival`: `{J_h^H < J_c^C} = {τ_c > N_h}` in the three-sequence model. -/
theorem fvd_W_race_iff {b : ℕ → Bool} {y z : ℕ → ℤ} (hb : ∀ k, ∃ n, k ≤ fvd_W_cT b n)
    (hy : ∀ i, -1 ≤ y i) (h c : ℕ) :
    fvd_race (fvd_W_Phi ((b, y), z)) h c ↔
      (∃ k, fvd_W_Z y k ≤ -(h : ℤ)) ∧ z ∈ fvd_W_surv c (fvd_W_N b (fvd_W_hit y h)) := by
  classical
  constructor
  · rintro ⟨n, -, hn, hC⟩
    have hx : ∃ k, fvd_W_Z y k ≤ -(h : ℤ) := ⟨_, ((fvd_W_SH_Phi b y z n) ▸ hn).le⟩
    obtain ⟨-, -, hle⟩ := fvd_W_atom_first (z := z) hb hy hx
    have hPn := hle n hn
    refine ⟨hx, fun k hk => ?_⟩
    obtain ⟨j, hj, rfl⟩ := fvd_W_cF_ivt b _ k hk
    have := hC j (hj.trans hPn)
    rwa [fvd_W_SC_Phi] at this
  · rintro ⟨hx, hs⟩
    obtain ⟨hP, hPmin, -⟩ := fvd_W_atom_first (z := z) hb hy hx
    refine ⟨_, hPmin, hP, fun j hj => ?_⟩
    rw [fvd_W_SC_Phi]
    exact hs _ (fvd_W_R_cF_mono b hj)

/-- eq. `rw-reflection`: `O_h = S_{N_h} - min_{j ≤ N_h} S_j`. -/
theorem fvd_W_gapO_eq {b : ℕ → Bool} {y z : ℕ → ℤ} (hb : ∀ k, ∃ n, k ≤ fvd_W_cT b n)
    (hy : ∀ i, -1 ≤ y i) (h : ℕ) (hx : ∃ k, fvd_W_Z y k ≤ -(h : ℤ)) :
    fvd_gapO (fvd_W_Phi ((b, y), z)) h = fvd_W_D z (fvd_W_N b (fvd_W_hit y h)) := by
  classical
  obtain ⟨hP, -, hle⟩ := fvd_W_atom_first (z := z) hb hy hx
  obtain ⟨P, hPdef⟩ : ∃ P, P = fvd_W_pos b (fvd_W_hit y h) := ⟨_, rfl⟩
  rw [← hPdef] at hP hle
  have hH : fvd_hitH (fvd_W_Phi ((b, y), z)) h = P := by
    have hex : ∃ n, fvd_SH (fvd_W_Phi ((b, y), z)) n = -(h : ℤ) := ⟨P, hP⟩
    unfold fvd_hitH
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact le_antisymm (Nat.find_min' _ hP) (hle _ (Nat.find_spec hex))
  unfold fvd_gapO fvd_W_D fvd_W_N
  rw [← hPdef]
  simp only [hH]
  rw [fvd_W_SC_Phi]
  congr 1
  simp only [fvd_W_SC_Phi]
  apply le_antisymm
  · refine Finset.le_inf' _ _ (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    obtain ⟨j, hj, rfl⟩ := fvd_W_cF_ivt b P k (by omega)
    exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  · refine Finset.le_inf' _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (fvd_W_R_cF_mono b (by omega))))

end FV
