import FV.CompletionUtil

/-!
# FV chunk D2, results 32–33: deterministic word facts

* `fve_T_cF_append`: `f(R(uv)) ≤ f(R(u)) + f(R(v))`.
* `fve_T_cO_append`: `cO(R(v)) b ≤ cO(R(uv)) b + cB(R(u)) b` (typed orders of the right word
  can only be consumed by burgers of the same type of the left word).
* `fve_T_cB_append`: burger counts are subadditive under concatenation.
* `fve_T_burgers_nil_of_lt_J`: prefixes shorter than `J` are burger-free.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_T_fill_cF (s : Reduced) (o : Demand) :
    cF (s.fill o) ≤ cF s + (if o = .flex then 1 else 0) := by
  rcases fill_cases s o with ⟨y, -, ho, -⟩ | ⟨-, ho, -⟩
  · simp only [cF, ho]; omega
  · simp only [cF, ho, List.count_append, List.count_singleton]
    split_ifs <;> simp_all

lemma fve_T_fold_cF (os : List Demand) : ∀ s : Reduced,
    cF (os.foldl Reduced.fill s) ≤ cF s + os.count .flex := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons]
    have h1 := ih (s.fill o)
    have h2 := fve_T_fill_cF s o
    by_cases h : o = .flex
    · subst h; simp only [if_true] at h2; simp; omega
    · rw [if_neg h] at h2; simp [h]; omega

/-- `f(R(uv)) ≤ f(R(u)) + f(R(v))`. -/
theorem fve_T_cF_append (u v : List Sym) :
    cF (reduce (u ++ v)) ≤ cF (reduce u) + cF (reduce v) := by
  rw [reduce_uv]
  exact fve_T_fold_cF _ _

lemma fve_T_fill_cO (s : Reduced) (o : Demand) (b : Burger) :
    cO s b + (if o = .ord b then 1 else 0) + cB (s.fill o) b ≤ cO (s.fill o) b + cB s b := by
  rcases fill_cases s o with ⟨y, hy, ho, hc⟩ | ⟨-, ho, hb⟩
  · have hcb := hc b
    simp only [cO, ho]
    by_cases h1 : o = .ord b
    · subst h1
      have hyb := (fills_ord b y).1 hy
      rw [if_pos hyb] at hcb
      rw [if_pos rfl]; omega
    · rw [if_neg h1]
      have : 0 ≤ (if y = b then 1 else 0) := Nat.zero_le _
      omega
  · simp only [cO, cB, ho, hb, List.count_append, List.count_singleton]
    split_ifs <;> simp_all

lemma fve_T_fold_cO (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cO s b + os.count (.ord b) + cB (os.foldl Reduced.fill s) b ≤
      cO (os.foldl Reduced.fill s) b + cB s b := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons]
    have h1 := ih (s.fill o)
    have h2 := fve_T_fill_cO s o b
    have e : (if o = .ord b then 1 else 0) = (if (o == .ord b) = true then 1 else 0) := by
      simp
    rw [e] at h2
    omega

/-- Typed orders of `R(v)` survive in `R(uv)` unless consumed by same-type burgers of `R(u)`. -/
theorem fve_T_cO_append (u v : List Sym) (b : Burger) :
    cO (reduce v) b ≤ cO (reduce (u ++ v)) b + cB (reduce u) b := by
  have h := fve_T_fold_cO b (reduce v).orders (reduce u)
  have e : cO (reduce (u ++ v)) b = cO ((reduce v).orders.foldl Reduced.fill (reduce u)) b := by
    rw [reduce_uv]; rfl
  rw [e]
  have : cO (reduce v) b = (reduce v).orders.count (.ord b) := rfl
  omega

lemma fve_T_fill_cB (s : Reduced) (o : Demand) (b : Burger) : cB (s.fill o) b ≤ cB s b := by
  rcases fill_cases s o with ⟨y, -, -, hc⟩ | ⟨-, -, hb⟩
  · have := hc b; omega
  · simp [cB, hb]

lemma fve_T_fold_cB (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cB (os.foldl Reduced.fill s) b ≤ cB s b := by
  induction os with
  | nil => intro s; simp
  | cons o os ih => intro s; exact (ih _).trans (fve_T_fill_cB s o b)

/-- Burger counts are subadditive under concatenation. -/
theorem fve_T_cB_append (u v : List Sym) (b : Burger) :
    cB (reduce (u ++ v)) b ≤ cB (reduce u) b + cB (reduce v) b := by
  rw [reduce_uv]
  simp only [cB, List.count_append]
  have := fve_T_fold_cB b (reduce v).orders (reduce u)
  simp only [cB] at this
  omega

/-- Prefixes shorter than `J` are burger-free. -/
lemma fve_T_burgers_nil_of_lt_J {X : Seq} {j : ℕ} (hj : j < Jtime X) :
    (window X (-(j : ℤ)) (-1)).burgers = [] := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [window, Sheffield.segment, reduce, Reduced.empty]
  by_contra h
  have : Jtime X ≤ j := Nat.sInf_le ⟨hj0, h⟩
  omega

/-- Splitting a backward segment. -/
lemma fve_T_seg_split (X : Seq) (a b : ℕ) (hab : a ≤ b) :
    segment X (-(b : ℤ)) (-1) = segment X (-(b : ℤ)) (-(a : ℤ) - 1) ++ segment X (-(a : ℤ)) (-1) := by
  have := Sheffield.Proved.segment_append X (-(b : ℤ)) (-(a : ℤ) - 1) (-1) (by omega) (by omega)
  rw [this, show -(a : ℤ) - 1 + 1 = -(a : ℤ) by ring]

lemma fve_T_seg_length (X : Seq) (a b : ℤ) (h : a ≤ b + 1) :
    (segment X a b).length = (b - a + 1).toNat := by
  simp [Sheffield.segment]

end FV
