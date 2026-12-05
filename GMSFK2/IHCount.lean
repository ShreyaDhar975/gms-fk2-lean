import GMSFK2.ItFinite

/-!
# Hamburger orders at the renewal times `Ĩ_k^H` (Lemma `prop-I^H-law`, deterministic part)

`NOH X i` is the number of hamburger orders of `X(1,i)` and `IH X n = I_n^H` is the first `i` with
`NOH X i ≥ n`.
* `NOH_succ`: `NOH(i+1) = NOH(i) + 1{X_{i+1} = H-order, X(1,i) has no hamburger}`.
* `NOH_It_succ`: `NOH(Ĩ_{k+1}) = NOH(Ĩ_k) + ξ_k`, with `ξ_k = 1{X_{Ĩ_k + 1} = H-order}`.
* `It_Tn`: `I_n^H = Ĩ_{T_n}`, where `T_n` is the first `k` with `NOH(Ĩ_k) ≥ n`, i.e. the index of
  the `n`-th success among the `ξ`'s. (The paper's `Ĩ_{N_m} = I_m^H` is corrected here; see
  PROGRESS_LOG.)
* `NOH_le_Y`, `NOH_ge_Y`: `NOH(i)` is between `−min_{j ≤ i} d_H(j) − N_F(X(1,i))` and
  `−min_{j ≤ i} d_H(j)`, in the form needed for the hitting-time sandwich.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-- The number of hamburger orders of `X(1,i)`. -/
def NOH (X : Seq) (i : ℕ) : ℕ := cO (window X 1 i) .H

lemma window_one_zero' (X : Seq) : window X 1 ((0 : ℕ) : ℤ) = Reduced.empty :=
  window_empty X (by norm_num)

lemma NOH_zero (X : Seq) : NOH X 0 = 0 := by
  unfold NOH; rw [window_one_zero']; rfl

lemma NHf_zero' (X : Seq) : NHf X 0 = 0 := by
  unfold NHf; rw [window_one_zero']; rfl

lemma window_succ' (X : Seq) (i : ℕ) :
    window X 1 ((i + 1 : ℕ) : ℤ) = Reduced.step (window X 1 (i : ℤ)) (X ((i : ℤ) + 1)) := by
  rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring]
  exact window_succ_gen X (by omega)

/-- **One step of the order count.** -/
lemma NOH_succ (X : Seq) (i : ℕ) :
    NOH X (i + 1) = NOH X i +
      (if X ((i : ℤ) + 1) = .order .H ∧ NHf X i = 0 then 1 else 0) := by
  unfold NOH NHf
  rw [window_succ']
  generalize window X 1 (i : ℤ) = r
  rcases hx : X ((i : ℤ) + 1) with b | b | _
  · simp [Reduced.step, cO]
  · simp only [Reduced.step]
    rcases XA.fill_cases r (.ord b) with ⟨y, hy, hord, hcb⟩ | ⟨hcb, hord, -⟩
    · rw [cO, hord]
      cases b
      · simp [cO]
      · simp only [Demand.fills, beq_iff_eq] at hy
        subst hy
        have := hcb .H
        have hne : cB r .H ≠ 0 := by simp at this; omega
        simp [hne, cO]
    · rw [cO, hord, List.count_append]
      cases b
      · simp [cO]
      · have := hcb .H (by simp [Demand.fills])
        simp [this, cO]
  · simp only [Reduced.step]
    rcases XA.fill_cases r .flex with ⟨y, -, hord, -⟩ | ⟨-, hord, -⟩
    · simp [cO, hord]
    · simp [cO, hord, List.count_append]

/-- After an `H`-order at a time with no hamburgers there are still no hamburgers. -/
lemma NHf_succ_zero (X : Seq) (i : ℕ) (h0 : NHf X i = 0) (hH : X ((i : ℤ) + 1) = .order .H) :
    NHf X (i + 1) = 0 := by
  unfold NHf at h0 ⊢
  rw [window_succ', hH]
  simp only [Reduced.step]
  rcases XA.fill_cases (window X 1 (i : ℤ)) (.ord .H) with ⟨y, hy, -, hcb⟩ | ⟨-, -, hb⟩
  · simp only [Demand.fills, beq_iff_eq] at hy
    subst hy
    have := hcb .H; simp at this; omega
  · unfold cB at h0 ⊢; rw [hb]; exact h0

lemma NOH_succ_le (X : Seq) (i : ℕ) : NOH X (i + 1) ≤ NOH X i + 1 := by
  rw [NOH_succ]; split_ifs <;> omega

lemma NOH_mono (X : Seq) : Monotone (NOH X) :=
  monotone_nat_of_le_succ fun i => by rw [NOH_succ]; omega

lemma NOH_le (X : Seq) (i : ℕ) : NOH X i ≤ i := by
  induction i with
  | zero => rw [NOH_zero]
  | succ i ih => have := NOH_succ_le X i; omega

/-- No change of the order count on a stretch without zeros. -/
lemma NOH_const {X : Seq} {a b : ℕ} (hab : a ≤ b) (h : ∀ i, a < i → i < b → NHf X i ≠ 0) :
    NOH X b = NOH X (a + 1) ∨ b = a := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · right; rfl
  left
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by ring, NOH_succ]
    have hz : NHf X (a + 1 + d) ≠ 0 := h _ (by omega) (by omega)
    rw [if_neg (by tauto)]
    simp only [add_zero]
    exact ih (by omega) (fun i h1 h2 => h i h1 (by omega)) (by omega)

/-- `ξ_k = 1{X_{Ĩ_k + 1} = H-order}`. -/
def xiI (X : Seq) (k : ℕ) : ℕ := if X ((It X k : ℤ) + 1) = .order .H then 1 else 0

/-- **The count at consecutive renewal times.** -/
lemma NOH_It_succ (X : Seq) (k : ℕ) (hv : 1 ≤ It X (k + 1)) :
    NOH X (It X (k + 1)) = NOH X (It X k) + xiI X k := by
  obtain ⟨hk, hlt, -, hgap⟩ := It_succ_spec X k hv
  have hz : NHf X (It X k) = 0 := by
    rcases It_valid X k hk with h | h
    · rw [h]; exact NHf_zero' X
    · exact h
  rcases NOH_const (a := It X k) (b := It X (k + 1)) hlt.le hgap with h | h
  · rw [h, NOH_succ, xiI]
    congr 1
    by_cases hH : X ((It X k : ℤ) + 1) = .order .H
    · simp [hH, hz]
    · simp [hH]
  · omega

lemma It_strictMono {X : Seq} (hv : ∀ k, 1 ≤ k → 1 ≤ It X k) : StrictMono (It X) :=
  strictMono_nat_of_lt_succ fun k => (It_succ_spec X k (hv _ (by omega))).2.1

/-- `NOH(Ĩ_k) = ∑_{j<k} ξ_j`. -/
lemma NOH_It_eq_sum {X : Seq} (hv : ∀ k, 1 ≤ k → 1 ≤ It X k) (k : ℕ) :
    NOH X (It X k) = ∑ j ∈ Finset.range k, xiI X j := by
  induction k with
  | zero => simp [It, NOH_zero]
  | succ k ih => rw [NOH_It_succ X k (hv _ (by omega)), ih, Finset.sum_range_succ]

/-- **Every zero is a renewal time.** -/
lemma exists_It_eq (X : Seq) {i : ℕ} (hi : 1 ≤ i) (hz : NHf X i = 0) :
    ∃ k, 1 ≤ k ∧ It X k = i := by
  suffices H : ∀ g m, i - It X m = g → (m = 0 ∨ 1 ≤ It X m) → It X m < i →
      ∃ k, 1 ≤ k ∧ It X k = i by
    exact H _ 0 rfl (Or.inl rfl) (by simp [It]; omega)
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro m hg hm hlt
    have hex : ∃ i', It X m < i' ∧ NHf X i' = 0 := ⟨i, hlt, hz⟩
    have hng : ¬ (m ≠ 0 ∧ It X m = 0) := by omega
    have hK : It X (m + 1) = Nat.find hex := by
      simp only [It, if_neg hng]; exact dite_eq_left hex
    have hK1 : It X m < It X (m + 1) := by rw [hK]; exact (Nat.find_spec hex).1
    have hK2 : It X (m + 1) ≤ i := by rw [hK]; exact Nat.find_min' hex ⟨hlt, hz⟩
    rcases Nat.eq_or_lt_of_le hK2 with heq | hlt'
    · exact ⟨m + 1, by omega, heq⟩
    · exact ih (i - It X (m + 1)) (by omega) (m + 1) rfl (Or.inr (by omega)) hlt'

/-- `I_n^H`: the first `i` with at least `n` hamburger orders in `X(1,i)` (junk `0`). -/
def IH (X : Seq) (n : ℕ) : ℕ := if h : ∃ i, n ≤ NOH X i then Nat.find h else 0

lemma IH_spec {X : Seq} {n : ℕ} (h : ∃ i, n ≤ NOH X i) :
    n ≤ NOH X (IH X n) ∧ ∀ i < IH X n, NOH X i < n := by
  have e : IH X n = Nat.find h := by simp only [IH]; exact dite_eq_left h
  rw [e]; exact ⟨Nat.find_spec h, fun i hi => lt_of_not_ge (Nat.find_min h hi)⟩

lemma IH_le {X : Seq} {n i : ℕ} (h : n ≤ NOH X i) : IH X n ≤ i := by
  have hex : ∃ i, n ≤ NOH X i := ⟨i, h⟩
  have e : IH X n = Nat.find hex := by simp only [IH]; exact dite_eq_left hex
  rw [e]; exact Nat.find_min' hex h

/-- `I_n^H` is a zero. -/
lemma IH_zero {X : Seq} {n : ℕ} (hn : 1 ≤ n) (h : ∃ i, n ≤ NOH X i) :
    1 ≤ IH X n ∧ NHf X (IH X n) = 0 := by
  obtain ⟨h1, h2⟩ := IH_spec h
  rcases Nat.eq_zero_or_pos (IH X n) with h0 | hpos
  · rw [h0, NOH_zero] at h1; omega
  obtain ⟨j, hj⟩ : ∃ j, IH X n = j + 1 := ⟨IH X n - 1, by omega⟩
  have hlt := h2 j (by omega)
  rw [hj, NOH_succ] at h1
  have hc : X ((j : ℤ) + 1) = .order .H ∧ NHf X j = 0 := by
    by_contra hc; rw [if_neg hc] at h1; omega
  exact ⟨by omega, hj ▸ NHf_succ_zero X j hc.2 hc.1⟩

/-- `T_n`: the first `k` with `NOH(Ĩ_k) ≥ n` (junk `0`). -/
def Tn (X : Seq) (n : ℕ) : ℕ := if h : ∃ k, n ≤ NOH X (It X k) then Nat.find h else 0

/-- **`I_n^H = Ĩ_{T_n}`.** -/
theorem It_Tn {X : Seq} (hv : ∀ k, 1 ≤ k → 1 ≤ It X k) {n : ℕ} (hn : 1 ≤ n)
    (h : ∃ i, n ≤ NOH X i) : It X (Tn X n) = IH X n := by
  obtain ⟨hI1, hIz⟩ := IH_zero hn h
  obtain ⟨k, -, hk⟩ := exists_It_eq X hI1 hIz
  have hex : ∃ k, n ≤ NOH X (It X k) := ⟨k, hk ▸ (IH_spec h).1⟩
  have e : Tn X n = Nat.find hex := by simp only [Tn]; exact dite_eq_left hex
  have h1 : n ≤ NOH X (It X (Tn X n)) := e ▸ Nat.find_spec hex
  have h2 : Tn X n ≤ k := e ▸ Nat.find_min' hex (hk ▸ (IH_spec h).1)
  have hmono := (It_strictMono hv).monotone h2
  rw [hk] at hmono
  exact le_antisymm hmono (IH_le h1)

/-- `T_n` is the first `k` with `∑_{j<k} ξ_j ≥ n`. -/
lemma Tn_eq {X : Seq} (hv : ∀ k, 1 ≤ k → 1 ≤ It X k) (n : ℕ) :
    Tn X n = if h : ∃ k, n ≤ ∑ j ∈ Finset.range k, xiI X j then Nat.find h else 0 := by
  simp only [Tn, NOH_It_eq_sum hv]

/-! ### Comparison with the `Y`-walk -/

/-- While `d_H > −n` on `[0, i]`, `X(1,i)` has fewer than `n` hamburger orders. -/
lemma NOH_lt_of_walk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {n i : ℕ}
    (h : ∀ j ≤ i, -(n : ℤ) < dB X .H j) : NOH X i < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := h 0 (Nat.zero_le _); simp only [Nat.cast_zero, dB_zero] at this; simp at this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := AO.cO_le_of_walk hX .H i ((n : ℝ) - 1) (by linarith) fun k hk0 hki => by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
    have := h j (by exact_mod_cast hki)
    have : (-(n : ℤ) : ℝ) + 1 ≤ (dB X .H j : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  unfold NOH
  have : (cO (window X 1 i) .H : ℝ) < n := by linarith
  exact_mod_cast this

/-- `NOH(i) ≥ −d_H(i) − N_F(X(1,i))`. -/
lemma NOH_ge_of_walk {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (i : ℕ) :
    -dB X .H i - cF (window X 1 i) ≤ NOH X i := by
  have h1 := cO_Y_le_window X 1 i .H
  have hw := flex_not_mem_seg X hX 1 (1 + i - 1)
  rw [show (1 : ℤ) + i - 1 = i by ring] at hw
  have h2 := cB_sub_cO .H (segment (Y X) 1 i) hw
  have h3 := sum_seg X .H 1 i
  rw [show (1 : ℤ) + i - 1 = i by ring, show (1 : ℤ) - 1 = 0 by ring, dB_zero, sub_zero] at h3
  rw [h3] at h2
  unfold NOH
  have : (0 : ℤ) ≤ cB (reduce (segment (Y X) 1 i)) .H := by positivity
  have h1' : (cO (reduce (segment (Y X) 1 i)) .H : ℤ) ≤ cO (window X 1 i) .H + cF (window X 1 i) := by
    exact_mod_cast h1
  omega

end FK2
end GMS
