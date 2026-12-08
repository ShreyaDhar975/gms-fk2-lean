import FV.OuterDefs

/-!
# FV eq. `(fp-tree-max)`: the Lukasiewicz correspondence and the per-tree tail

Source: `source/finite_volume_proof_reviewed.tex`, l.2005-2012 (per-tree step of Prop. 18) and
eq. `(fp-tree-max)`, l.2239-2245.

Main result: `fvc_treeMax : fvc_StmtTreeMax`: for an iid walk with step law `ν` supported on
`[-1,∞)`, with `∑_d d ν{d-1} = 1` (mean zero) and `ν ≠ δ₀`,
`P[∃ n < T, B(S_0,…,S_n) > x] ≤ C/(x+1)`.

Route (the paper's):
* `fvc_L_wF`/`fvc_L_wT`: the Lukasiewicz word (degrees in depth-first order) of a plane
  forest/tree in the first-child/next-sibling encoding of `FV/OuterBoundaryTree.lean`.
  It is injective and prefix-free (`fvc_L_wF_inj`), and the GW weight `fvc_W p t` is the product
  of `p` over the word (`fvc_L_W_eq`).
* The walk with increments `d - 1` along the word of a tree stays `≥ 0` before its end and ends
  at `-1` (`fvc_L_tree_walk`), so the cylinders of tree words are disjoint, have
  `ν^{⊗ℕ}`-probability `fvc_W p t` with `p d = ν{d-1}`, and by `fvc_total_mass` they cover a
  full-measure set (`T < ∞` a.s.).
* **Deterministic identity** (`fvc_L_walkB_tree`, l.2007: "at the vertex visited just after
  time `n`, `B(S_0..S_n)` is exactly the ancestral functional"): if the increments follow the
  word of `t` and `n < |t|`, then `fvc_walkB (fvc_ps ξ) n = Bf t v` for some vertex `v` of `t`.
* Lemma 16 (`fvc_B_tail_real`) then gives the bound.

No deviations from the paper.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace FV

open fvc_Forest

/-! ## Lukasiewicz words -/

/-- Lukasiewicz word of a forest: the numbers of children in depth-first order. -/
def fvc_L_wF : fvc_Forest → List ℕ
  | .nil => []
  | .cons k r => (k.len :: fvc_L_wF k) ++ fvc_L_wF r

/-- Lukasiewicz word of the tree with root-children `t`. -/
def fvc_L_wT (t : fvc_Tree) : List ℕ := t.len :: fvc_L_wF t

lemma fvc_L_wF_nil : fvc_L_wF .nil = [] := rfl

lemma fvc_L_wF_cons (k r : fvc_Forest) : fvc_L_wF (.cons k r) = fvc_L_wT k ++ fvc_L_wF r := rfl

lemma fvc_L_wF_append (a b : fvc_Forest) :
    fvc_L_wF (a.append b) = fvc_L_wF a ++ fvc_L_wF b := by
  induction a with
  | nil => rfl
  | cons k r _ ih => rw [cons_append, fvc_L_wF_cons, fvc_L_wF_cons, ih, List.append_assoc]

/-- Injectivity and prefix-freeness of forest words (forests with the same number of trees). -/
lemma fvc_L_wF_inj : ∀ (F G : fvc_Forest) (a b : List ℕ), F.len = G.len →
    fvc_L_wF F ++ a = fvc_L_wF G ++ b → F = G ∧ a = b := by
  intro F
  induction F with
  | nil =>
    intro G a b hl h
    cases G with
    | nil => exact ⟨rfl, by simpa [fvc_L_wF] using h⟩
    | cons _ _ => simp at hl
  | cons k r ihk ihr =>
    intro G a b hl h
    cases G with
    | nil => simp at hl
    | cons k' r' =>
      simp only [fvc_L_wF, List.cons_append, List.append_assoc, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨rfl, h3⟩ := ihk k' _ _ h1 h2
      simp only [len_cons] at hl
      obtain ⟨rfl, rfl⟩ := ihr r' a b (by omega) h3
      exact ⟨rfl, rfl⟩

lemma fvc_L_wT_prefix {t t' : fvc_Tree} {c : List ℕ} (h : fvc_L_wT t ++ c = fvc_L_wT t') :
    t = t' := by
  have := fvc_L_wF_inj (.cons t .nil) (.cons t' .nil) c [] rfl (by
    rw [fvc_L_wF_cons, fvc_L_wF_cons, fvc_L_wF_nil]; simpa using h)
  simpa using this.1

lemma fvc_L_wT_inj : Function.Injective fvc_L_wT := fun t t' h =>
  fvc_L_wT_prefix (c := []) (by simpa using h)

instance fvc_L_countable : Countable fvc_Tree := fvc_L_wT_inj.countable

/-! ## GW weight as a product over the word -/

lemma fvc_L_wf_eq (p : ℕ → ℝ≥0∞) (F : fvc_Forest) :
    fvc_wf p F = ((fvc_L_wF F).map p).prod := by
  induction F with
  | nil => rfl
  | cons k r ihk ihr =>
    rw [fvc_L_wF_cons, fvc_wf_cons, fvc_W, ihk, ihr, fvc_L_wT]
    simp [List.prod_append, mul_assoc]

lemma fvc_L_W_eq (p : ℕ → ℝ≥0∞) (t : fvc_Tree) :
    fvc_W p t = ((fvc_L_wT t).map p).prod := by
  rw [fvc_W, fvc_L_wf_eq, fvc_L_wT]; simp

lemma fvc_L_prod_getD (f : ℕ → ℝ≥0∞) (w : List ℕ) :
    ∏ i ∈ Finset.range w.length, f (w.getD i 0) = (w.map f).prod := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, ← ih]
    simp [mul_comm]

/-! ## Words and increment sequences -/

/-- The increments `ξ` follow the word `w` (`ξ_i = w_i - 1` for `i < |w|`). -/
def fvc_L_agr (ξ : ℕ → ℤ) (w : List ℕ) : Prop := ∀ i < w.length, ξ i = (w.getD i 0 : ℤ) - 1

/-- Shifted increments. -/
def fvc_L_sh (ξ : ℕ → ℤ) (a : ℕ) : ℕ → ℤ := fun i => ξ (a + i)

lemma fvc_L_agr_append {ξ : ℕ → ℤ} {u v : List ℕ} (h : fvc_L_agr ξ (u ++ v)) :
    fvc_L_agr ξ u ∧ fvc_L_agr (fvc_L_sh ξ u.length) v := by
  constructor
  · intro i hi
    rw [h i (by simp; omega), List.getD_append _ _ _ _ hi]
  · intro i hi
    rw [fvc_L_sh, h _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
    congr 3; omega

lemma fvc_L_agr_cons {ξ : ℕ → ℤ} {d : ℕ} {w : List ℕ} (h : fvc_L_agr ξ (d :: w)) :
    ξ 0 = (d : ℤ) - 1 ∧ fvc_L_agr (fvc_L_sh ξ 1) w := by
  have := fvc_L_agr_append (u := [d]) (v := w) h
  exact ⟨by simpa using this.1 0 (by simp), this.2⟩

lemma fvc_L_ps_add (ξ : ℕ → ℤ) (a r : ℕ) :
    fvc_ps ξ (a + r) = fvc_ps ξ a + fvc_ps (fvc_L_sh ξ a) r := by
  simp [fvc_ps, fvc_L_sh, Finset.sum_range_add]

lemma fvc_L_ps_one (ξ : ℕ → ℤ) : fvc_ps ξ 1 = ξ 0 := by simp [fvc_ps]

lemma fvc_L_ps_zero (ξ : ℕ → ℤ) : fvc_ps ξ 0 = 0 := by simp [fvc_ps]

/-! ## The walk along a word -/

/-- Forest walk facts: final value `-#trees`, strictly above it before, and every position is
followed by a strictly lower one. -/
def fvc_L_FW (F : fvc_Forest) : Prop :=
  ∀ ξ, fvc_L_agr ξ (fvc_L_wF F) →
    fvc_ps ξ (fvc_L_wF F).length = -(F.len : ℤ) ∧
    (∀ r < (fvc_L_wF F).length, -(F.len : ℤ) < fvc_ps ξ r) ∧
    (∀ m < (fvc_L_wF F).length, ∃ r, m < r ∧ r ≤ (fvc_L_wF F).length ∧ fvc_ps ξ r < fvc_ps ξ m)

lemma fvc_L_tree_of_FW {k : fvc_Forest} (hk : fvc_L_FW k) {ξ : ℕ → ℤ}
    (hξ : fvc_L_agr ξ (fvc_L_wT k)) :
    fvc_ps ξ (fvc_L_wT k).length = -1 ∧ ∀ r < (fvc_L_wT k).length, 0 ≤ fvc_ps ξ r := by
  obtain ⟨h0, h1⟩ := fvc_L_agr_cons hξ
  obtain ⟨hA, hB, -⟩ := hk _ h1
  have e : ∀ r, fvc_ps ξ (1 + r) = ξ 0 + fvc_ps (fvc_L_sh ξ 1) r := fun r => by
    rw [fvc_L_ps_add, fvc_L_ps_one]
  simp only [fvc_L_wT, List.length_cons] at hA hB ⊢
  refine ⟨?_, fun r hr => ?_⟩
  · rw [add_comm, e, hA, h0]; ring
  · rcases r with _ | r
    · simp [fvc_L_ps_zero]
    · rw [add_comm, e, h0]
      have := hB r (by omega)
      linarith

lemma fvc_L_FW_all (F : fvc_Forest) : fvc_L_FW F := by
  induction F with
  | nil =>
    intro ξ _
    simp [fvc_L_wF, fvc_L_ps_zero]
  | cons k r ihk ihr =>
    intro ξ hξ
    rw [fvc_L_wF_cons] at hξ ⊢
    obtain ⟨hk, hr⟩ := fvc_L_agr_append hξ
    obtain ⟨tA, tB⟩ := fvc_L_tree_of_FW ihk hk
    obtain ⟨rA, rB, rC⟩ := ihr _ hr
    set L := (fvc_L_wT k).length
    have e : ∀ x, fvc_ps ξ (L + x) = -1 + fvc_ps (fvc_L_sh ξ L) x := fun x => by
      rw [fvc_L_ps_add, tA]
    simp only [List.length_append, len_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, fun x hx => ?_, fun m hm => ?_⟩
    · rw [e, rA]; ring
    · by_cases hxL : x < L
      · have := tB x hxL; linarith
      · obtain ⟨y, rfl⟩ : ∃ y, x = L + y := ⟨x - L, by omega⟩
        rw [e]
        have := rB y (by omega); linarith
    · by_cases hmL : m < L
      · refine ⟨L, hmL, by omega, ?_⟩
        have := tB m hmL
        rw [show L = L + 0 by rfl, e, fvc_L_ps_zero]; linarith
      · obtain ⟨y, rfl⟩ : ∃ y, m = L + y := ⟨m - L, by omega⟩
        obtain ⟨r1, h1, h2, h3⟩ := rC y (by omega)
        refine ⟨L + r1, by omega, by omega, ?_⟩
        rw [e, e]; linarith

/-- The walk along a tree word stays `≥ 0` before its end and ends at `-1`. -/
lemma fvc_L_tree_walk (t : fvc_Tree) {ξ : ℕ → ℤ} (hξ : fvc_L_agr ξ (fvc_L_wT t)) :
    fvc_ps ξ (fvc_L_wT t).length = -1 ∧ ∀ r < (fvc_L_wT t).length, 0 ≤ fvc_ps ξ r :=
  fvc_L_tree_of_FW (fvc_L_FW_all t) hξ

/-- Splitting a forest at the tree containing position `m` of its word. -/
lemma fvc_L_split : ∀ (F : fvc_Forest) (m : ℕ), m < (fvc_L_wF F).length →
    ∃ A k B, F = A.append (.cons k B) ∧ (fvc_L_wF A).length ≤ m ∧
      m < (fvc_L_wF A).length + (fvc_L_wT k).length := by
  intro F
  induction F with
  | nil => intro m hm; simp [fvc_L_wF] at hm
  | cons k r _ ihr =>
    intro m hm
    rw [fvc_L_wF_cons, List.length_append] at hm
    by_cases hmk : m < (fvc_L_wT k).length
    · exact ⟨.nil, k, r, rfl, by simp [fvc_L_wF], by simpa [fvc_L_wF] using hmk⟩
    · obtain ⟨A, k', B, hF, h1, h2⟩ := ihr (m - (fvc_L_wT k).length) (by omega)
      refine ⟨.cons k A, k', B, by rw [hF, cons_append], ?_, ?_⟩ <;>
        simp only [fvc_L_wF_cons, List.length_append] <;> omega

/-! ## Shift invariance of the walk functional -/

/-- The summand of `fvc_walkB`. -/
def fvc_L_g (s : ℕ → ℤ) (n j : ℕ) : ℤ :=
  if 0 < fvc_k s n j then s j - s (j - 1) + 1 - fvc_k s n j else 0

lemma fvc_L_walkB_range (s : ℕ → ℤ) (n : ℕ) :
    fvc_walkB s n = ∑ i ∈ Finset.range n, fvc_L_g s n (i + 1) := by
  rw [fvc_walkB, Finset.sum_filter, fvc_sum_Icc_eq_range]; rfl

lemma fvc_L_sm_shift {s s' : ℕ → ℤ} {c : ℕ} (hs : ∀ r, s (c + r) = s c + s' r) :
    ∀ m j, fvc_sm s (c + j) m = s c + fvc_sm s' j m := by
  intro m
  induction m with
  | zero => intro j; simp [fvc_sm, hs]
  | succ m ih =>
    intro j
    simp only [fvc_sm]
    rw [show c + j + 1 = c + (j + 1) by omega, ih, hs, min_add_add_left]

lemma fvc_L_g_shift {s s' : ℕ → ℤ} {c : ℕ} (hs : ∀ r, s (c + r) = s c + s' r) {n j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ n) : fvc_L_g s (c + n) (c + j) = fvc_L_g s' n j := by
  have hk : fvc_k s (c + n) (c + j) = fvc_k s' n j := by
    simp only [fvc_k, fvc_sufMin]
    rw [show c + n - (c + j) = n - j by omega, fvc_L_sm_shift hs,
      show c + j - 1 = c + (j - 1) by omega, hs]
    ring
  simp only [fvc_L_g, hk]
  rw [show c + j - 1 = c + (j - 1) by omega, hs, hs]
  congr 1; ring

lemma fvc_L_sum_shift {s s' : ℕ → ℤ} {c : ℕ} (hs : ∀ r, s (c + r) = s c + s' r) (n : ℕ) :
    ∑ i ∈ Finset.range n, fvc_L_g s (c + n) (c + i + 1) = fvc_walkB s' n := by
  rw [fvc_L_walkB_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [add_assoc, fvc_L_g_shift hs (by omega) (by omega)]

/-! ## The deterministic identity: walk functional = ancestral functional -/

lemma fvc_L_walkB_zero (s : ℕ → ℤ) : fvc_walkB s 0 = 0 := by
  simp [fvc_walkB]

/-- **l.2007**: if the increments follow the Lukasiewicz word of `t` and `n < |t|`, then
`B(S_0,…,S_n)` is the ancestral functional `Bf` of a vertex of `t` (the vertex explored at step
`n+1`). -/
theorem fvc_L_walkB_tree : ∀ (N : ℕ) (t : fvc_Tree), t.size < N → ∀ ξ : ℕ → ℤ,
    fvc_L_agr ξ (fvc_L_wT t) → ∀ n < (fvc_L_wT t).length,
      ∃ v, t.valid v ∧ fvc_walkB (fvc_ps ξ) n = (t.Bf v : ℤ) := by
  intro N
  induction N with
  | zero => intro t ht; omega
  | succ N ih =>
    intro t ht ξ hξ n hn
    rcases n with _ | n
    · exact ⟨[], trivial, by simp [fvc_L_walkB_zero, Bf]⟩
    obtain ⟨hξ0, hξ1⟩ := fvc_L_agr_cons hξ
    have hn' : n < (fvc_L_wF t).length := by simp [fvc_L_wT] at hn; omega
    obtain ⟨A, k, B, rfl, hA1, hA2⟩ := fvc_L_split t n hn'
    set a := (fvc_L_wF A).length with ha
    rw [fvc_L_wF_append, fvc_L_wF_cons] at hξ1
    obtain ⟨hAg, hkB⟩ := fvc_L_agr_append hξ1
    obtain ⟨hkg, -⟩ := fvc_L_agr_append hkB
    set ξ1 := fvc_L_sh ξ 1
    set ξ2 := fvc_L_sh ξ1 a
    set n' := n - a with hn'def
    have hsize : k.size < N := by
      simp only [size_append, size_cons] at ht; omega
    obtain ⟨v', hv', hB'⟩ := ih k hsize ξ2 hkg n' (by omega)
    have hlen : (A.append (.cons k B)).len = A.len + B.len + 1 := by
      simp [len_append]; omega
    have hnth : (A.append (.cons k B)).nth A.len = k := by
      rw [nth_append, if_neg (lt_irrefl _), Nat.sub_self]; rfl
    refine ⟨A.len :: v', ⟨by omega, by rw [hnth]; exact hv'⟩, ?_⟩
    -- walk facts
    obtain ⟨fA, fB, fC⟩ := fvc_L_FW_all A ξ1 hAg
    obtain ⟨-, tk⟩ := fvc_L_tree_walk k hkg
    set s := fvc_ps ξ
    have e1 : ∀ x, s (1 + x) = ξ 0 + fvc_ps ξ1 x := fun x => by
      simp only [s]; rw [fvc_L_ps_add, fvc_L_ps_one]
    have e2 : ∀ y, fvc_ps ξ1 (a + y) = -(A.len : ℤ) + fvc_ps ξ2 y := fun y => by
      rw [fvc_L_ps_add, fA]
    rw [hlen] at hξ0
    push_cast at hξ0
    have hsA : ∀ x ≤ a, (B.len : ℤ) ≤ s (1 + x) := by
      intro x hx
      rw [e1, hξ0]
      rcases Nat.lt_or_ge x a with h | h
      · have := fB x h; linarith
      · rw [show x = a by omega, fA]; linarith
    have hsk : ∀ y ≤ n', (B.len : ℤ) ≤ s (1 + a + y) := by
      intro y hy
      rw [add_assoc, e1, e2, hξ0]
      have := tk y (by omega); linarith
    have hs1a : s (1 + a) = B.len := by
      rw [e1, hξ0, fA]; ring
    have hshift : ∀ r, s ((1 + a) + r) = s (1 + a) + fvc_ps ξ2 r := fun r => by
      rw [add_assoc, e1, e1, e2, fA]; ring
    have hN : n + 1 = (1 + a) + n' := by omega
    rw [fvc_L_walkB_range, hN, Finset.sum_range_add, fvc_L_sum_shift hshift, hB',
      Finset.sum_range_add, Finset.sum_range_one]
    -- the middle part vanishes
    have hmid : ∑ x ∈ Finset.range a, fvc_L_g s (1 + a + n') (1 + x + 1) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_range] at hx
      obtain ⟨r1, h1, h2, h3⟩ := fC x hx
      have hle := (fvc_sufMin_spec s (n := 1 + a + n') (j := 1 + x + 1) (by omega)).1 (1 + r1)
        (by omega) (by omega)
      have hlt : s (1 + r1) < s (1 + x) := by rw [e1, e1]; linarith
      have : fvc_k s (1 + a + n') (1 + x + 1) < 0 := by
        simp only [fvc_k, show 1 + x + 1 - 1 = 1 + x by omega]; linarith
      simp only [fvc_L_g, if_neg (not_lt.2 this.le)]
    rw [hmid, add_zero]
    -- the first step
    have hk1 : fvc_k s (1 + a + n') (0 + 1) = B.len := by
      simp only [fvc_k, zero_add, Nat.sub_self]
      rw [show s 0 = 0 from fvc_L_ps_zero ξ, sub_zero]
      obtain ⟨hle, r, hr1, hr2, hre⟩ := fvc_sufMin_spec s (n := 1 + a + n') (j := 1) (by omega)
      apply le_antisymm
      · have := hle (1 + a) (by omega) (by omega); rw [hs1a] at this; exact this
      · rw [← hre]
        obtain ⟨x, rfl⟩ : ∃ x, r = 1 + x := ⟨r - 1, by omega⟩
        rcases le_or_gt x a with h | h
        · exact hsA x h
        · obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by omega⟩
          rw [← add_assoc]; exact hsk y (by omega)
    have hs10 : s (0 + 1) - s (0 + 1 - 1) = A.len + B.len := by
      simp only [zero_add, Nat.sub_self]
      rw [show s 1 = ξ 0 from fvc_L_ps_one ξ, show s 0 = 0 from fvc_L_ps_zero ξ, hξ0]; ring
    simp only [fvc_L_g, hk1, hs10, Bf, hnth, hlen]
    rw [show A.len + B.len + 1 - (A.len + 1) = B.len by omega]
    by_cases hB : 0 < B.len
    · rw [if_pos (by exact_mod_cast hB), if_pos hB]; push_cast; ring
    · rw [if_neg (by exact_mod_cast hB), if_neg hB]; simp

/-! ## The probabilistic part -/

/-- Cylinder of a tree word. -/
def fvc_L_cyl (t : fvc_Tree) : Set (ℕ → ℤ) := {ξ | fvc_L_agr ξ (fvc_L_wT t)}

lemma fvc_L_cyl_eq (t : fvc_Tree) : fvc_L_cyl t =
    Set.pi (↑(Finset.range (fvc_L_wT t).length))
      (fun i => {((fvc_L_wT t).getD i 0 : ℤ) - 1}) := by
  ext ξ
  simp [fvc_L_cyl, fvc_L_agr, Set.mem_pi]

lemma fvc_L_cyl_ms (t : fvc_Tree) : MeasurableSet (fvc_L_cyl t) := by
  rw [fvc_L_cyl_eq]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

lemma fvc_L_cyl_prob (ν : Measure ℤ) [IsProbabilityMeasure ν] (t : fvc_Tree) :
    (Measure.infinitePi fun _ : ℕ => ν) (fvc_L_cyl t) =
      fvc_W (fun d => ν {(d : ℤ) - 1}) t := by
  rw [fvc_L_cyl_eq, Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (fun _ _ => measurableSet_singleton _),
    fvc_L_prod_getD (fun d => ν {(d : ℤ) - 1}), fvc_L_W_eq]

lemma fvc_L_agr_prefix {ξ : ℕ → ℤ} {u u' : List ℕ} (h : fvc_L_agr ξ u) (h' : fvc_L_agr ξ u')
    (hl : u.length ≤ u'.length) : u ++ u'.drop u.length = u' := by
  conv_rhs => rw [← List.take_append_drop u.length u']
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  have e1 := h i h1
  have e2 := h' i (by omega)
  rw [List.getD_eq_getElem _ _ h1] at e1
  rw [List.getD_eq_getElem _ _ (by omega)] at e2
  rw [List.getElem_take]
  omega

lemma fvc_L_cyl_disj : Pairwise (Function.onFun Disjoint fvc_L_cyl) := by
  intro t t' htt
  refine Set.disjoint_left.2 fun ξ h h' => htt ?_
  rcases le_total (fvc_L_wT t).length (fvc_L_wT t').length with hl | hl
  · exact fvc_L_wT_prefix (fvc_L_agr_prefix h h' hl)
  · exact (fvc_L_wT_prefix (fvc_L_agr_prefix h' h hl)).symm

/-- **Eq. `(fp-tree-max)`** (l.2239-2245, per-tree step of Prop. 18). -/
theorem fvc_treeMax : fvc_StmtTreeMax := by
  classical
  intro ν _ hlow hcrit hne
  set p : ℕ → ℝ≥0∞ := fun d => ν {(d : ℤ) - 1} with hpdef
  set μ := Measure.infinitePi fun _ : ℕ => ν
  have hp1 : ∑' d, p d = 1 := by
    have hU : (⋃ d : ℕ, ({(d : ℤ) - 1} : Set ℤ)) = {z | -1 ≤ z} := by
      ext z; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨d, rfl⟩; omega
      · intro hz; exact ⟨(z + 1).toNat, by omega⟩
    rw [hpdef, ← measure_iUnion (fun i j hij => by
        simp only [Function.onFun, Set.disjoint_singleton]; omega)
      (fun _ => measurableSet_singleton _), hU]
    refine (prob_compl_eq_zero_iff (measurableSet_le measurable_const measurable_id)).1 ?_
    convert hlow using 2
    ext z; simp
  have hpm : ∑' d : ℕ, (d : ℝ≥0∞) * p d = 1 := hcrit
  have hnd := fvc_nondeg_of_ne_one hpm (p := p) (by simpa [hpdef] using hne)
  obtain ⟨C, hC⟩ := fvc_B_tail_real hp1 hpm hnd
  refine ⟨C + 1, by positivity, fun x hx => ?_⟩
  set bad : fvc_Tree → Prop := fun t => ∃ v, t.valid v ∧ x < (t.Bf v : ℝ)
  have hU1 : μ (⋃ t, fvc_L_cyl t) = 1 := by
    rw [measure_iUnion fvc_L_cyl_disj fvc_L_cyl_ms]
    simp_rw [μ, fvc_L_cyl_prob]
    exact fvc_total_mass hp1 hpm hnd
  have hN : μ (⋃ t, fvc_L_cyl t)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iUnion fvc_L_cyl_ms)).2 hU1
  have hsub : fvc_treeBigSeq x ⊆
      (⋃ t, if bad t then fvc_L_cyl t else ∅) ∪ (⋃ t, fvc_L_cyl t)ᶜ := by
    rintro ξ ⟨n, hnn, hxn⟩
    by_cases hξ : ξ ∈ ⋃ t, fvc_L_cyl t
    · left
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hξ
      obtain ⟨hend, -⟩ := fvc_L_tree_walk t ht
      have hn : n < (fvc_L_wT t).length := by
        by_contra hc
        have := hnn _ (not_lt.1 hc); omega
      obtain ⟨v, hv, hBv⟩ := fvc_L_walkB_tree _ t (Nat.lt_succ_self _) ξ ht n hn
      refine Set.mem_iUnion.2 ⟨t, ?_⟩
      have hbad : bad t := ⟨v, hv, by rw [hBv] at hxn; exact_mod_cast hxn⟩
      rw [if_pos hbad]; exact ht
    · right; exact hξ
  have key : μ (fvc_treeBigSeq x) ≤ gwProb p bad := by
    calc μ (fvc_treeBigSeq x)
        ≤ μ ((⋃ t, if bad t then fvc_L_cyl t else ∅) ∪ (⋃ t, fvc_L_cyl t)ᶜ) := measure_mono hsub
      _ ≤ μ (⋃ t, if bad t then fvc_L_cyl t else ∅) + μ (⋃ t, fvc_L_cyl t)ᶜ :=
          measure_union_le _ _
      _ ≤ ∑' t, μ (if bad t then fvc_L_cyl t else ∅) := by
          rw [hN, add_zero]; exact measure_iUnion_le _
      _ = gwProb p bad := by
          unfold gwProb
          refine tsum_congr fun t => ?_
          split_ifs
          · exact fvc_L_cyl_prob ν t
          · simp
  have hfin : (C : ℝ≥0∞) / ENNReal.ofReal (x + 1) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.coe_ne_top (by simp; linarith)
  calc (μ (fvc_treeBigSeq x)).toReal
      ≤ ((C : ℝ≥0∞) / ENNReal.ofReal (x + 1)).toReal :=
        ENNReal.toReal_mono hfin (key.trans (hC x hx))
    _ = C / (x + 1) := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith)]; rfl
    _ ≤ (C + 1) / (x + 1) := by
        gcongr; linarith

end FV
