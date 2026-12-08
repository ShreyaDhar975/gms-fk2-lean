import FV.ShieldWalkBase

/-! # FV §5: Harris' inequality for the walk and monotonicity of `F_n` (eq. `rw-Harris`) -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FV

/-! ## Finite-dimensional reduction -/

/-- Extension by `0` of a vector `Fin n → ℤ` to a sequence. -/
def fvd_W_H_ext (n : ℕ) (v : Fin n → ℤ) : ℕ → ℤ := fun i => if h : i < n then v ⟨i, h⟩ else 0

lemma fvd_W_Z_ext (s : ℕ → ℤ) {k n : ℕ} (hk : k ≤ n) :
    fvd_W_Z (fvd_W_H_ext n (fun i : Fin n => s i)) k = fvd_W_Z s k := by
  unfold fvd_W_Z
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  simp only [fvd_W_H_ext, dite_eq_left (show i < n by omega)]

lemma fvd_W_D_ext (s : ℕ → ℤ) (n : ℕ) :
    fvd_W_D (fvd_W_H_ext n (fun i : Fin n => s i)) n = fvd_W_D s n := by
  unfold fvd_W_D
  rw [fvd_W_Z_ext s le_rfl]
  congr 1
  refine Finset.inf'_congr _ rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  exact fvd_W_Z_ext s (by omega)

lemma fvd_W_ext_mono {n : ℕ} {v w : Fin n → ℤ} (h : v ≤ w) : fvd_W_H_ext n v ≤ fvd_W_H_ext n w := by
  intro i
  simp only [fvd_W_H_ext]
  split_ifs
  · exact h _
  · exact le_rfl

lemma fvd_W_Z_mono {s t : ℕ → ℤ} (h : s ≤ t) (k : ℕ) : fvd_W_Z s k ≤ fvd_W_Z t k :=
  Finset.sum_le_sum (fun i _ => h i)

lemma fvd_W_Z_sub (s : ℕ → ℤ) {k n : ℕ} (hk : k ≤ n) :
    fvd_W_Z s n - fvd_W_Z s k = ∑ i ∈ Finset.Ico k n, s i := by
  unfold fvd_W_Z
  rw [← Finset.sum_range_add_sum_Ico s hk]
  ring

/-- `D s n` is increasing in the increments. -/
lemma fvd_W_D_mono {s t : ℕ → ℤ} (h : s ≤ t) (n : ℕ) : fvd_W_D s n ≤ fvd_W_D t n := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := n))
    (fvd_W_Z s)
  have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
  unfold fvd_W_D
  rw [hkeq]
  have h1 : (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fvd_W_Z t) ≤
      fvd_W_Z t k := Finset.inf'_le _ hk
  have h2 : fvd_W_Z s n - fvd_W_Z s k ≤ fvd_W_Z t n - fvd_W_Z t k := by
    rw [fvd_W_Z_sub s hkn, fvd_W_Z_sub t hkn]
    exact Finset.sum_le_sum (fun i _ => h i)
  omega

lemma fvd_W_D_lt_iff (s : ℕ → ℤ) (n : ℕ) (x : ℝ) :
    (fvd_W_D s n : ℝ) < x ↔ ∀ k ≤ n, ((fvd_W_Z s n - fvd_W_Z s k : ℤ) : ℝ) < x := by
  constructor
  · intro h k hk
    refine lt_of_le_of_lt ?_ h
    have : (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fvd_W_Z s) ≤
        fvd_W_Z s k := Finset.inf'_le _ (Finset.mem_range.2 (by omega))
    unfold fvd_W_D
    exact_mod_cast (by omega)
  · intro h
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := n))
      (fvd_W_Z s)
    have hkn : k ≤ n := by rw [Finset.mem_range] at hk; omega
    unfold fvd_W_D
    rw [hkeq]
    exact h k hkn

/-- eq. `rw-Harris` (cross-multiplied): `{τ_c > n}` is increasing and `{S_n - min S < x}`
decreasing in the increments. -/
theorem fvd_W_harris (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hH : FV.Imported.HarrisProduct) (c n : ℕ) (x : ℝ) :
    (fvd_W_Pw p) (fvd_W_surv c n ∩ {s | (fvd_W_D s n : ℝ) < x}) ≤
      (fvd_W_Pw p) (fvd_W_surv c n) * (fvd_W_Pw p) {s | (fvd_W_D s n : ℝ) < x} := by
  set A : Set (Fin n → ℤ) := {v | fvd_W_H_ext n v ∈ fvd_W_surv c n} with hA
  set B : Set (Fin n → ℤ) := {v | (fvd_W_D (fvd_W_H_ext n v) n : ℝ) < x} with hB
  have eA : fvd_W_surv c n = {s | (fun i : Fin n => s i) ∈ A} := by
    ext s
    simp only [hA, fvd_W_surv, Set.mem_ofPred_eq]
    exact forall₂_congr (fun k hk => by rw [fvd_W_Z_ext s hk])
  have eB : {s : ℕ → ℤ | (fvd_W_D s n : ℝ) < x} = {s | (fun i : Fin n => s i) ∈ B} := by
    ext s
    simp only [hB, Set.mem_ofPred_eq, fvd_W_D_ext]
  have eAB : fvd_W_surv c n ∩ {s | (fvd_W_D s n : ℝ) < x} =
      {s | (fun i : Fin n => s i) ∈ A ∩ B} := by
    rw [eA, eB]; rfl
  rw [eAB, eA, eB]
  unfold fvd_W_Pw
  rw [fvd_W_init, fvd_W_init, fvd_W_init]
  refine hH (fvd_stepLaw p) n A B ?_ ?_
  · intro v w hvw hv
    simp only [hA, fvd_W_surv, Set.mem_ofPred_eq] at hv ⊢
    intro k hk
    exact lt_of_lt_of_le (hv k hk) (fvd_W_Z_mono (fvd_W_ext_mono hvw) k)
  · intro v w hvw hw
    simp only [hB, Set.mem_ofPred_eq] at hw ⊢
    exact lt_of_le_of_lt (by exact_mod_cast fvd_W_D_mono (fvd_W_ext_mono hvw) n) hw

/-! ## Time reversal -/

lemma fvd_W_Z_rev {n : ℕ} (v : Fin n → ℤ) {j : ℕ} (hj : j ≤ n) :
    fvd_W_Z (fvd_W_H_ext n (fun i => v (Fin.rev i))) j =
      fvd_W_Z (fvd_W_H_ext n v) n - fvd_W_Z (fvd_W_H_ext n v) (n - j) := by
  induction j with
  | zero => simp [fvd_W_Z]
  | succ j ih =>
    have ih := ih (by omega)
    have e1 : fvd_W_Z (fvd_W_H_ext n (fun i => v (Fin.rev i))) (j + 1) =
        fvd_W_Z (fvd_W_H_ext n (fun i => v (Fin.rev i))) j + v ⟨n - 1 - j, by omega⟩ := by
      unfold fvd_W_Z
      rw [Finset.sum_range_succ]
      congr 1
      simp only [fvd_W_H_ext, dite_eq_left (show j < n by omega)]
      congr 1
      ext; simp only [Fin.val_rev]; omega
    have e2 : fvd_W_Z (fvd_W_H_ext n v) (n - j) =
        fvd_W_Z (fvd_W_H_ext n v) (n - (j + 1)) + v ⟨n - 1 - j, by omega⟩ := by
      unfold fvd_W_Z
      rw [show n - j = n - (j + 1) + 1 by omega, Finset.sum_range_succ]
      congr 1
      simp only [fvd_W_H_ext, dite_eq_left (show n - (j + 1) < n by omega)]
      congr 1
      ext; simp only; omega
    rw [e1, ih, e2]
    ring

lemma fvd_W_pi_rev (μ : Measure ℤ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun v : Fin n → ℤ => fun i => v (Fin.rev i)) =
      Measure.pi (fun _ : Fin n => μ) := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w)]
  have : (fun v : Fin n → ℤ => fun i => v (Fin.rev i)) ⁻¹' {w} = {fun i => w (Fin.rev i)} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    constructor
    · intro h i; rw [← h, Fin.rev_rev]
    · intro h i; rw [h, Fin.rev_rev]
  rw [this, Measure.pi_singleton, Measure.pi_singleton]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

/-- `P[D_n < x] = P[max_{k ≤ n} S_k < x]` (time reversal). -/
lemma fvd_W_D_eq_max (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (n : ℕ) (x : ℝ) :
    (fvd_W_Pw p) {s | (fvd_W_D s n : ℝ) < x} =
      (fvd_W_Pw p) {s | ∀ k ≤ n, (fvd_W_Z s k : ℝ) < x} := by
  set A : Set (Fin n → ℤ) := {v | (fvd_W_D (fvd_W_H_ext n v) n : ℝ) < x} with hA
  set B : Set (Fin n → ℤ) := {v | ∀ k ≤ n, (fvd_W_Z (fvd_W_H_ext n v) k : ℝ) < x} with hB
  have eA : {s : ℕ → ℤ | (fvd_W_D s n : ℝ) < x} = {s | (fun i : Fin n => s i) ∈ A} := by
    ext s
    simp only [hA, Set.mem_ofPred_eq, fvd_W_D_ext]
  have eB : {s : ℕ → ℤ | ∀ k ≤ n, (fvd_W_Z s k : ℝ) < x} =
      {s | (fun i : Fin n => s i) ∈ B} := by
    ext s
    simp only [hB, Set.mem_ofPred_eq]
    exact forall₂_congr (fun k hk => by rw [fvd_W_Z_ext s hk])
  have eAB : A = (fun v : Fin n → ℤ => fun i => v (Fin.rev i)) ⁻¹' B := by
    ext v
    simp only [hA, hB, Set.mem_ofPred_eq, Set.mem_preimage, fvd_W_D_lt_iff]
    constructor
    · intro h k hk
      rw [fvd_W_Z_rev v hk]
      exact h _ (by omega)
    · intro h k hk
      have := h (n - k) (by omega)
      rw [fvd_W_Z_rev v (by omega), show n - (n - k) = k by omega] at this
      exact this
  rw [eA, eB]
  unfold fvd_W_Pw
  rw [fvd_W_init, fvd_W_init, eAB, ← Measure.map_apply (measurable_of_countable _)
    (Set.Countable.measurableSet (Set.to_countable B)), fvd_W_pi_rev]

/-- `F_n(x) = P[S_n - min_{j ≤ n} S_j < x]` is nonincreasing in `n` (time reversal:
`S_n - min S =d max_{j≤n} S_j`). -/
theorem fvd_W_F_anti (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    (fvd_W_Pw p) {s | (fvd_W_D s n : ℝ) < x} ≤ (fvd_W_Pw p) {s | (fvd_W_D s m : ℝ) < x} := by
  rw [fvd_W_D_eq_max, fvd_W_D_eq_max]
  exact measure_mono (fun s hs k hk => hs k (le_trans hk hmn))

end FV
