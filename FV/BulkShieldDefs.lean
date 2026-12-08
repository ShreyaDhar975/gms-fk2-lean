import FV.Resample

/-!
# FV §14: the U6 definitions (`finite_volume_proof_reviewed.tex` l.4824–4868)

See `FV/BulkShield.lean` for the documentation of conventions. All quantities refer to the word
`X` read backwards from `-1`: `fvf_W X j = X(-j,-1)` (empty for `j = 0`).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory
open GMS.XA GMS.FK2
open scoped Classical

noncomputable section

namespace FV

/-- `X(-j,-1)`, the reduced word of `X_{-j} ⋯ X_{-1}` (`= ∅` for `j = 0`). -/
def fvf_W (X : Seq) (j : ℕ) : Reduced := window X (-(j : ℤ)) (-1)

/-- `H_j`: typed hamburger orders of `X(-j,-1)`. -/
def fvf_H (X : Seq) (j : ℕ) : ℕ := cO (fvf_W X j) .H
/-- `C_j`: typed cheeseburger orders of `X(-j,-1)`. -/
def fvf_C (X : Seq) (j : ℕ) : ℕ := cO (fvf_W X j) .C
/-- `F_j`: flexible orders of `X(-j,-1)`. -/
def fvf_F (X : Seq) (j : ℕ) : ℕ := cF (fvf_W X j)

/-- `J`: the first `j ≥ 1` such that `X(-j,-1)` contains a burger; `⊤` if there is none. -/
def fvf_J (X : Seq) : ℕ∞ :=
  if h : ∃ j : ℕ, 1 ≤ j ∧ (fvf_W X j).burgers ≠ [] then (Nat.find h : ℕ∞) else ⊤

/-- `m = ⌊tN⌋`. -/
def fvf_m (N : ℕ) (t : ℝ) : ℕ := ⌊t * N⌋₊
/-- `k = ⌊√(αN)⌋`. -/
def fvf_k (N : ℕ) (α : ℝ) : ℕ := ⌊Real.sqrt (α * N)⌋₊
/-- `B = ⌊b√N/8⌋`. -/
def fvf_B (N : ℕ) (b : ℝ) : ℕ := ⌊b * Real.sqrt N / 8⌋₊

/-- `σ = 1 + max{0 ≤ j ≤ m : H_j ≤ k}` (the set contains `0` since `H_0 = 0`). -/
def fvf_sigma (X : Seq) (m k : ℕ) : ℕ := Nat.findGreatest (fun j => fvf_H X j ≤ k) m + 1

/-- The defining predicate of `ρ`: `j = N`, or `j ≥ m` with `H_j ≤ k`, or `j ≥ 1` with a burger
in `X(-j,-1)`. -/
def fvf_rhoP (X : Seq) (N m k : ℕ) (j : ℕ) : Prop :=
  j = N ∨ (m ≤ j ∧ fvf_H X j ≤ k) ∨ (1 ≤ j ∧ (fvf_W X j).burgers ≠ [])

lemma fvf_rhoP_ex (X : Seq) (N m k : ℕ) : ∃ j, fvf_rhoP X N m k j := ⟨N, Or.inl rfl⟩

/-- `ρ = J ∧ N ∧ inf{j ≥ m : H_j ≤ k}`, realized as the least `j` satisfying `fvf_rhoP`. -/
def fvf_rho (X : Seq) (N m k : ℕ) : ℕ := Nat.find (fvf_rhoP_ex X N m k)

/-- The event `G_N`. The minimum over `⌊(1-t)N⌋ ≤ j ≤ m` is written as a `∀`. -/
def fvf_G (N : ℕ) (t R b α ν : ℝ) : Set Seq :=
  {X | (fvf_m N t : ℕ∞) < fvf_J X ∧
    (R⁻¹ * Real.sqrt N ≤ fvf_H X (fvf_m N t) ∧ (fvf_H X (fvf_m N t) : ℝ) ≤ R * Real.sqrt N) ∧
    (R⁻¹ * Real.sqrt N ≤ fvf_C X (fvf_m N t) ∧ (fvf_C X (fvf_m N t) : ℝ) ≤ R * Real.sqrt N) ∧
    (∀ j, ⌊(1 - t) * N⌋₊ ≤ j → j ≤ fvf_m N t → 2 * fvf_k N α + 2 ≤ fvf_H X j) ∧
    (fvf_C X (fvf_sigma X (fvf_m N t) (fvf_k N α) - 1) : ℝ) ≤ (fvf_B N b : ℝ) / 2 ∧
    (∀ j ≤ fvf_m N t, (fvf_F X j : ℝ) ≤ (N : ℝ) ^ ν)}

/-- The event `Ê_N^ℓ`: `J = N`, `X_{-N}` is a hamburger, and `X(-N,-1) = c^ℓ H`. -/
def fvf_hatE (N ℓ : ℕ) : Set Seq :=
  {X | fvf_J X = N ∧ X (-(N : ℤ)) = .burger .H ∧
    fvf_W X N = ⟨List.replicate ℓ (.ord .C), [.H]⟩}

/-- The terminal shield conditions `eq:bulk-terminal-shield`. -/
def fvf_shield (N : ℕ) (t b α ν : ℝ) : Set Seq :=
  {X | ((fvf_rho X N (fvf_m N t) (fvf_k N α) : ℕ) : ℕ∞) < fvf_J X ∧
    b / 2 * Real.sqrt N ≤ fvf_C X (fvf_rho X N (fvf_m N t) (fvf_k N α)) ∧
    (fvf_F X (fvf_rho X N (fvf_m N t) (fvf_k N α)) : ℝ) ≤ 2 * (N : ℝ) ^ ν ∧
    cB (window X (-((fvf_J X).toNat : ℤ)) (-(fvf_rho X N (fvf_m N t) (fvf_k N α) : ℤ) - 1)) .C
      ≤ fvf_B N b}

/-- `A_N^ℓ = Ê_N^ℓ ∩ G_N ∩ {terminal shield}`. -/
def fvf_A (N ℓ : ℕ) (t R b α ν : ℝ) : Set Seq :=
  fvf_hatE N ℓ ∩ fvf_G N t R b α ν ∩ fvf_shield N t b α ν

/-! ## Basic facts -/

lemma fvf_W_zero (X : Seq) : fvf_W X 0 = Reduced.empty := by
  unfold fvf_W; exact IS.window_empty X (by simp)

lemma fvf_W_succ (X : Seq) (j : ℕ) :
    fvf_W X (j + 1) = Reduced.stepLeft (X (-((j + 1 : ℕ) : ℤ))) (fvf_W X j) := by
  unfold fvf_W
  rw [IS.window_succ_left X (by omega)]
  congr 2; push_cast; ring

lemma fvf_H_zero (X : Seq) : fvf_H X 0 = 0 := by simp [fvf_H, fvf_W_zero, cO, Reduced.empty]

lemma fvf_J_lt_iff (X : Seq) (r : ℕ) :
    (r : ℕ∞) < fvf_J X ↔ ∀ j, 1 ≤ j → j ≤ r → (fvf_W X j).burgers = [] := by
  unfold fvf_J
  split_ifs with h
  · rw [Nat.cast_lt]
    constructor
    · intro hr j hj hjr
      by_contra hb
      exact absurd (Nat.find_min' h ⟨hj, hb⟩) (by omega)
    · intro H
      by_contra hr
      have := Nat.find_spec h
      exact this.2 (H _ this.1 (by omega))
  · simp only [true_iff, ENat.natCast_lt_top]
    intro j hj _
    by_contra hb
    exact h ⟨j, hj, hb⟩

lemma fvf_J_eq_iff (X : Seq) (n : ℕ) :
    fvf_J X = n ↔ 1 ≤ n ∧ (fvf_W X n).burgers ≠ [] ∧
      ∀ j, 1 ≤ j → j < n → (fvf_W X j).burgers = [] := by
  unfold fvf_J
  split_ifs with h
  · rw [Nat.cast_inj]
    constructor
    · rintro rfl
      exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj hjn => by
        by_contra hb; exact Nat.find_min h hjn ⟨hj, hb⟩⟩
    · rintro ⟨h1, h2, h3⟩
      apply le_antisymm (Nat.find_min' h ⟨h1, h2⟩)
      by_contra hlt
      exact (Nat.find_spec h).2 (h3 _ (Nat.find_spec h).1 (by omega))
  · simp only [ENat.top_ne_natCast, false_iff]
    rintro ⟨h1, h2, -⟩
    exact h ⟨n, h1, h2⟩

/-! ## `extractFirst` -/

lemma fvf_ef_of {α : Type*} (P : α → Bool) (l1 : List α) (x : α) (l2 : List α)
    (hx : P x = true) (h1 : ∀ y ∈ l1, P y = false) :
    extractFirst P (l1 ++ x :: l2) = some (x, l1 ++ l2) := by
  induction l1 with
  | nil => simp [extractFirst, hx]
  | cons a l ih =>
    have ha : P a = false := h1 a (by simp)
    simp only [List.cons_append, extractFirst, ha, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun y hy => h1 y (by simp [hy]))]

lemma fvf_ef_none {α : Type*} (P : α → Bool) :
    ∀ l : List α, (∀ y ∈ l, P y = false) → extractFirst P l = none
  | [], _ => rfl
  | a :: l, h => by
    simp only [extractFirst, h a (by simp), Bool.false_eq_true, ↓reduceIte]
    rw [fvf_ef_none P l (fun y hy => h y (by simp [hy]))]

/-- `extractFirst` on an append whose left part has no match. -/
lemma fvf_ef_append_none {α : Type*} (P : α → Bool) (l1 l2 : List α)
    (h1 : ∀ y ∈ l1, P y = false) :
    extractFirst P (l1 ++ l2) = (extractFirst P l2).map (fun q => (q.1, l1 ++ q.2)) := by
  rcases h : extractFirst P l2 with _ | ⟨x, l'⟩
  · apply fvf_ef_none
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h1 y hy
    · exact extractFirst_none P l2 h y hy
  · obtain ⟨u, v, rfl, rfl, hx, hu⟩ := extractFirst_spec P l2 x l' h
    rw [← List.append_assoc, fvf_ef_of P (l1 ++ u) x v hx (by
      intro y hy; rcases List.mem_append.1 hy with hy | hy
      · exact h1 y hy
      · exact hu y hy)]
    simp

lemma fvf_ef_append_some {α : Type*} (P : α → Bool) (l1 l2 : List α) (x : α) (l1' : List α)
    (h : extractFirst P l1 = some (x, l1')) :
    extractFirst P (l1 ++ l2) = some (x, l1' ++ l2) := by
  obtain ⟨u, v, rfl, rfl, hx, hu⟩ := extractFirst_spec P l1 x l1' h
  rw [List.append_assoc, List.cons_append, fvf_ef_of P u x _ hx hu, List.append_assoc]

/-! ## Monotonicity of burger counts under backward extension -/

lemma fvf_cB_stepLeft_le (s : Sym) (r : Reduced) (b : Burger) :
    cB r b ≤ cB (Reduced.stepLeft s r) b := by
  unfold cB
  exact (stepLeft_burgers s r).sublist.count_le b

lemma fvf_cB_stepLeft_succ (s : Sym) (r : Reduced) (b : Burger) :
    cB (Reduced.stepLeft s r) b ≤ cB r b + 1 := by
  unfold cB
  rcases s with b' | b' | _
  · simp only [Reduced.stepLeft]
    split
    · simp
    · simp only [List.count_cons]; split <;> omega
  · simp [Reduced.stepLeft]
  · simp [Reduced.stepLeft]

lemma fvf_cB_mono (X : Seq) (b : Burger) {i j : ℕ} (h : i ≤ j) :
    cB (fvf_W X i) b ≤ cB (fvf_W X j) b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [fvf_W_succ]; exact ih.trans (fvf_cB_stepLeft_le _ _ _)

lemma fvf_cB_succ (X : Seq) (b : Burger) (j : ℕ) :
    cB (fvf_W X (j + 1)) b ≤ cB (fvf_W X j) b + 1 := by
  rw [fvf_W_succ]; exact fvf_cB_stepLeft_succ _ _ _

lemma fvf_NH_eq (X : Seq) (j : ℕ) : NH X j = cB (fvf_W X j) .H := rfl
lemma fvf_NC_eq (X : Seq) (j : ℕ) : NC X j = cB (fvf_W X j) .C := rfl

end FV
