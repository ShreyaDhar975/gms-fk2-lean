import Mathlib

/-!
# Lemma 16 (`lem:outer-depth`): height and ancestral-functional tails of critical GW trees

Formalization of Lemma 16 of `source/finite_volume_proof_reviewed.tex` (l. 1880-2010),
together with the deterministic walk identities of Section 6 (`eq:fp-K-sum`,
the walk form of `eq:outer-mirror-bound`).

## Encoding of plane trees

We use the classical "first child / next sibling" encoding: a *plane forest* is either empty,
or a first tree (given by the forest of its root's children) followed by the remaining forest.
A *plane tree* is identified with the forest of its root's children (`fvc_Tree := fvc_Forest`).
This is a bijection between finite plane trees and finite plane forests; it avoids nested
inductives.  A vertex of a tree `t` is a path `v : List ℕ` of (0-based) child indices starting
from the root; the paper's 1-based index is `j(u,v) = i + 1`.

## Galton–Watson weight

For an offspring law `p : ℕ → ℝ≥0∞` the GW weight of a tree is the product over its vertices of
`p (number of children)`.  The GW law is this weight on the type of finite trees; we prove that
the total mass is `1` for critical (`∑ p = 1`, `∑ d p d = 1`) nondegenerate
(`∃ d ≥ 2, p d ≠ 0`) laws.  **No finite-variance assumption is made anywhere.**
-/

open scoped ENNReal
open Classical
set_option linter.deprecated false

namespace FV

/-- Plane forests (first-child/next-sibling encoding). -/
inductive fvc_Forest : Type
  | nil : fvc_Forest
  | cons (kids : fvc_Forest) (rest : fvc_Forest) : fvc_Forest
  deriving DecidableEq

/-- A plane tree, identified with the forest of the children of its root. -/
abbrev fvc_Tree := fvc_Forest

namespace fvc_Forest

/-- Number of trees in the forest (= number of children of the root of the tree). -/
def len : fvc_Forest → ℕ
  | nil => 0
  | cons _ r => r.len + 1

/-- Number of vertices of the forest. -/
def size : fvc_Forest → ℕ
  | nil => 0
  | cons k r => k.size + r.size + 1

/-- Concatenation of forests. -/
def append : fvc_Forest → fvc_Forest → fvc_Forest
  | nil, b => b
  | cons k r, b => cons k (append r b)

/-- `nth F i` is the `i`-th (0-based) tree of `F` (as the forest of its root's children);
`nil` if out of range. -/
def nth : fvc_Forest → ℕ → fvc_Forest
  | nil, _ => nil
  | cons k _, 0 => k
  | cons _ r, i + 1 => nth r i

/-- Height of the tree whose root has children forest `F` (number of edges of a longest
root-to-leaf path; `0` for the one-vertex tree). -/
def hgt : fvc_Forest → ℕ
  | nil => 0
  | cons k r => max (hgt k + 1) (hgt r)

/-- Plane mirror: reverse the order of the children at every vertex. -/
def mirror : fvc_Forest → fvc_Forest
  | nil => nil
  | cons k r => append (mirror r) (cons (mirror k) nil)

/-- Validity of a vertex path `v` in the tree with root-children `F`. -/
def valid : fvc_Forest → List ℕ → Prop
  | _, [] => True
  | F, i :: v => i < F.len ∧ valid (F.nth i) v

/-- `R(v) = ∑_{u ≺ v} (d(u) - j(u,v))` (Lukasiewicz height). -/
def Rf : fvc_Forest → List ℕ → ℕ
  | _, [] => 0
  | F, i :: v => (F.len - (i + 1)) + Rf (F.nth i) v

/-- `L(v) = ∑_{u ≺ v} (j(u,v) - 1)`. -/
def Lf : fvc_Forest → List ℕ → ℕ
  | _, [] => 0
  | F, i :: v => i + Lf (F.nth i) v

/-- Ancestral ladder functional `B(v) = ∑_{u ≺ v, d(u) - j(u,v) > 0} j(u,v)`. -/
def Bf : fvc_Forest → List ℕ → ℕ
  | _, [] => 0
  | F, i :: v => (if 0 < F.len - (i + 1) then i + 1 else 0) + Bf (F.nth i) v

/-- Path map induced by mirroring. -/
def mpath : fvc_Forest → List ℕ → List ℕ
  | _, [] => []
  | F, i :: v => (F.len - 1 - i) :: mpath (F.nth i) v

/-- Every tree in the forest satisfies `P`. -/
def allP (P : fvc_Forest → Prop) : fvc_Forest → Prop
  | nil => True
  | cons k r => P k ∧ allP P r

end fvc_Forest

open fvc_Forest

section Weights

variable (p : ℕ → ℝ≥0∞)

/-- GW weight of a forest: product over all its vertices of `p (#children)`. -/
noncomputable def fvc_wf : fvc_Forest → ℝ≥0∞
  | .nil => 1
  | .cons k r => p k.len * fvc_wf k * fvc_wf r

/-- GW weight of a tree (root children `t`). -/
noncomputable def fvc_W (t : fvc_Tree) : ℝ≥0∞ := p t.len * fvc_wf p t

/-- GW probability of an event on trees. -/
noncomputable def gwProb (E : fvc_Tree → Prop) : ℝ≥0∞ :=
  ∑' t, if E t then fvc_W p t else 0

/-- Offspring generating function. -/
noncomputable def fvc_gen (s : ℝ≥0∞) : ℝ≥0∞ := ∑' d, p d * s ^ d

/-- Sum of `φ` over forests with exactly `m` trees. -/
noncomputable def lenSum (m : ℕ) (φ : fvc_Forest → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' F, if F.len = m then φ F else 0

end Weights

/-! ### Basic summation lemmas -/

lemma fvc_tsum_split (φ : fvc_Forest → ℝ≥0∞) :
    ∑' F, φ F = φ .nil + ∑' k, ∑' r, φ (.cons k r) := by
  rw [ENNReal.tsum_eq_add_tsum_ite .nil]
  congr 1
  rw [← ENNReal.tsum_prod (f := fun k r => φ (.cons k r))]
  have hinj : Function.Injective (fun q : fvc_Forest × fvc_Forest => fvc_Forest.cons q.1 q.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [fvc_Forest.cons.injEq] at h
    rw [h.1, h.2]
  rw [← hinj.tsum_eq]
  · apply tsum_congr
    rintro ⟨a, b⟩
    simp
  · intro F hF
    cases F with
    | nil => simp at hF
    | cons a b => exact ⟨(a, b), rfl⟩

lemma fvc_lenSum_zero (φ : fvc_Forest → ℝ≥0∞) : lenSum 0 φ = φ .nil := by
  unfold lenSum
  rw [fvc_tsum_split]
  simp [len]

lemma fvc_lenSum_succ (m : ℕ) (φ : fvc_Forest → ℝ≥0∞) :
    lenSum (m + 1) φ = ∑' k, lenSum m (fun r => φ (.cons k r)) := by
  unfold lenSum
  rw [fvc_tsum_split]
  simp [len]

lemma fvc_tsum_by_len (φ : fvc_Forest → ℝ≥0∞) : ∑' F, φ F = ∑' m, lenSum m φ := by
  unfold lenSum
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro F
  rw [tsum_eq_single F.len]
  · simp
  · intro m hm; simp [Ne.symm hm]

lemma fvc_lenSum_mono {m : ℕ} {φ ψ : fvc_Forest → ℝ≥0∞} (h : ∀ F, F.len = m → φ F ≤ ψ F) :
    lenSum m φ ≤ lenSum m ψ := by
  unfold lenSum
  apply ENNReal.tsum_le_tsum
  intro F
  split_ifs with hF
  · exact h F hF
  · exact le_rfl

lemma fvc_lenSum_congr {m : ℕ} {φ ψ : fvc_Forest → ℝ≥0∞} (h : ∀ F, F.len = m → φ F = ψ F) :
    lenSum m φ = lenSum m ψ :=
  le_antisymm (fvc_lenSum_mono fun F hF => (h F hF).le)
    (fvc_lenSum_mono fun F hF => (h F hF).ge)

lemma fvc_lenSum_mul_left (m : ℕ) (a : ℝ≥0∞) (φ : fvc_Forest → ℝ≥0∞) :
    lenSum m (fun F => a * φ F) = a * lenSum m φ := by
  unfold lenSum
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro F
  split_ifs <;> simp

/-! ### Structural lemmas -/

namespace fvc_Forest

@[simp] lemma len_nil : (nil : fvc_Forest).len = 0 := rfl
@[simp] lemma len_cons (k r : fvc_Forest) : (cons k r).len = r.len + 1 := rfl
@[simp] lemma size_nil : (nil : fvc_Forest).size = 0 := rfl
@[simp] lemma size_cons (k r : fvc_Forest) : (cons k r).size = k.size + r.size + 1 := rfl
@[simp] lemma nil_append (b : fvc_Forest) : append nil b = b := rfl
@[simp] lemma cons_append (k r b : fvc_Forest) : append (cons k r) b = cons k (append r b) := rfl

lemma len_append (a b : fvc_Forest) : (append a b).len = a.len + b.len := by
  induction a with
  | nil => simp
  | cons k r _ ih => simp [ih]; omega

lemma size_append (a b : fvc_Forest) : (append a b).size = a.size + b.size := by
  induction a with
  | nil => simp
  | cons k r _ ih => simp [ih]; omega

lemma append_nil (a : fvc_Forest) : append a nil = a := by
  induction a with
  | nil => rfl
  | cons k r _ ih => simp [ih]

lemma append_assoc (a b c : fvc_Forest) : append (append a b) c = append a (append b c) := by
  induction a with
  | nil => rfl
  | cons k r _ ih => simp [ih]

lemma nth_append (a b : fvc_Forest) (i : ℕ) :
    (append a b).nth i = if i < a.len then a.nth i else b.nth (i - a.len) := by
  induction a generalizing i with
  | nil => simp
  | cons k r _ ih =>
    cases i with
    | zero => simp [nth]
    | succ i =>
      simp only [cons_append, nth, ih, len_cons]
      by_cases h : i < r.len
      · simp [h]
      · have h' : ¬ i + 1 < r.len + 1 := by omega
        simp [h, h']

@[simp] lemma len_mirror (F : fvc_Forest) : F.mirror.len = F.len := by
  induction F with
  | nil => rfl
  | cons k r _ ih => simp [mirror, len_append, ih]

lemma mirror_single (k : fvc_Forest) : (cons k nil).mirror = cons k.mirror nil := rfl

lemma mirror_append (a b : fvc_Forest) : (append a b).mirror = append b.mirror a.mirror := by
  induction a with
  | nil => simp [mirror, append_nil]
  | cons k r _ ih => simp [mirror, ih, append_assoc]

lemma mirror_mirror (F : fvc_Forest) : F.mirror.mirror = F := by
  induction F with
  | nil => rfl
  | cons k r ihk ihr => simp [mirror, mirror_append, ihk, ihr]

lemma nth_mirror (F : fvc_Forest) (i : ℕ) (hi : i < F.len) :
    F.mirror.nth i = (F.nth (F.len - 1 - i)).mirror := by
  induction F generalizing i with
  | nil => simp at hi
  | cons k r _ ihr =>
    simp only [mirror, nth_append, len_mirror, len_cons] at hi ⊢
    by_cases h : i < r.len
    · rw [if_pos h, ihr i h]
      have : r.len + 1 - 1 - i = (r.len - 1 - i) + 1 := by omega
      rw [this]; rfl
    · rw [if_neg h]
      have h1 : i - r.len = 0 := by omega
      have h2 : r.len + 1 - 1 - i = 0 := by omega
      rw [h1, h2]; rfl

lemma allP_append (P : fvc_Forest → Prop) (a b : fvc_Forest) :
    allP P (append a b) ↔ allP P a ∧ allP P b := by
  induction a with
  | nil => simp [allP]
  | cons k r _ ih => simp [allP, ih, and_assoc]

end fvc_Forest

section WeightLemmas

variable (p : ℕ → ℝ≥0∞)

@[simp] lemma fvc_wf_nil : fvc_wf p .nil = 1 := rfl

lemma fvc_wf_cons (k r : fvc_Forest) : fvc_wf p (.cons k r) = fvc_W p k * fvc_wf p r := rfl

lemma fvc_wf_append (a b : fvc_Forest) :
    fvc_wf p (a.append b) = fvc_wf p a * fvc_wf p b := by
  induction a with
  | nil => simp
  | cons k r _ ih => simp only [cons_append, fvc_wf_cons, ih, mul_assoc]

lemma fvc_wf_mirror (F : fvc_Forest) : fvc_wf p F.mirror = fvc_wf p F := by
  induction F with
  | nil => rfl
  | cons k r ihk ihr =>
    simp only [mirror, fvc_wf_append, ihr, fvc_wf_cons, fvc_W, len_mirror, ihk, fvc_wf_nil]
    ring

lemma fvc_W_mirror (t : fvc_Tree) : fvc_W p t.mirror = fvc_W p t := by
  simp [fvc_W, fvc_wf_mirror]

/-- Splitting a forest of `d + j` trees into its first `d` trees and the remaining `j`. -/
lemma fvc_lenSum_append (d j : ℕ) (ψ : fvc_Forest → ℝ≥0∞) :
    lenSum d (fun k => fvc_wf p k * lenSum j (fun r => fvc_wf p r * ψ (k.append r))) =
      lenSum (d + j) (fun G => fvc_wf p G * ψ G) := by
  induction d generalizing ψ with
  | zero => simp [fvc_lenSum_zero]
  | succ d ih =>
    rw [fvc_lenSum_succ, show d + 1 + j = (d + j) + 1 by omega, fvc_lenSum_succ]
    apply tsum_congr
    intro a
    have := ih (fun G => ψ (.cons a G))
    simp only [fvc_wf_cons, cons_append, mul_assoc, fvc_lenSum_mul_left] at this ⊢
    rw [this]

/-- The mass of forests of `d` trees all satisfying `P` is the `d`-th power of the tree mass. -/
lemma fvc_lenSum_allP (P : fvc_Tree → Prop) (d : ℕ) :
    lenSum d (fun F => if allP P F then fvc_wf p F else 0) = (gwProb p P) ^ d := by
  induction d with
  | zero => simp [fvc_lenSum_zero, allP]
  | succ d ih =>
    rw [fvc_lenSum_succ, pow_succ, mul_comm, ← ih]
    conv_rhs => rw [gwProb, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro k
    rw [← fvc_lenSum_mul_left]
    apply fvc_lenSum_congr
    intro F _
    by_cases hk : P k <;> by_cases hF : allP P F <;> simp [allP, hk, hF, fvc_wf_cons]

/-- Decomposition of a tree sum according to the root degree. -/
lemma fvc_tree_sum (φ : fvc_Forest → ℝ≥0∞) :
    ∑' t, fvc_W p t * φ t = ∑' d, p d * lenSum d (fun F => fvc_wf p F * φ F) := by
  rw [fvc_tsum_by_len]
  apply tsum_congr
  intro d
  rw [← fvc_lenSum_mul_left]
  apply fvc_lenSum_congr
  intro F hF
  simp [fvc_W, hF, mul_assoc]

end WeightLemmas

/-! ### Part (a): the height tail -/

lemma fvc_hgt_lt_succ_iff (F : fvc_Forest) (h : ℕ) :
    F.hgt < h + 1 ↔ allP (fun k => k.hgt < h) F := by
  induction F with
  | nil => simp [hgt, allP]
  | cons k r _ ihr =>
    simp only [hgt, allP, ← ihr]
    omega

lemma fvc_gwProb_add_compl (p : ℕ → ℝ≥0∞) (E : fvc_Tree → Prop) :
    gwProb p E + gwProb p (fun t => ¬ E t) = ∑' t, fvc_W p t := by
  unfold gwProb
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro t
  by_cases h : E t <;> simp [h]

lemma fvc_gwProb_mono (p : ℕ → ℝ≥0∞) {E E' : fvc_Tree → Prop} (h : ∀ t, E t → E' t) :
    gwProb p E ≤ gwProb p E' := by
  unfold gwProb
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases hE : E t
  · simp [hE, h t hE]
  · simp [hE]

lemma fvc_gwProb_or_le (p : ℕ → ℝ≥0∞) (E E' : fvc_Tree → Prop) :
    gwProb p (fun t => E t ∨ E' t) ≤ gwProb p E + gwProb p E' := by
  unfold gwProb
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases h1 : E t <;> by_cases h2 : E' t <;> simp [h1, h2]

/-- `Z_h = P[#generations ≤ h] = P[height < h]`. -/
noncomputable def fvc_Z (p : ℕ → ℝ≥0∞) (h : ℕ) : ℝ≥0∞ := gwProb p (fun t => t.hgt < h)

lemma fvc_Z_zero (p : ℕ → ℝ≥0∞) : fvc_Z p 0 = 0 := by
  simp [fvc_Z, gwProb]

/-- The branching recursion `Z_{h+1} = f(Z_h)`. -/
lemma fvc_Z_succ (p : ℕ → ℝ≥0∞) (h : ℕ) : fvc_Z p (h + 1) = fvc_gen p (fvc_Z p h) := by
  have h1 : fvc_Z p (h + 1) = ∑' t, fvc_W p t *
      (if allP (fun k => k.hgt < h) t then 1 else 0) := by
    unfold fvc_Z gwProb
    apply tsum_congr
    intro t
    simp only [fvc_hgt_lt_succ_iff]
    split_ifs <;> simp
  rw [h1, fvc_tree_sum, fvc_gen]
  apply tsum_congr
  intro d
  congr 1
  rw [fvc_Z, ← fvc_lenSum_allP]
  apply fvc_lenSum_congr
  intro F _
  by_cases hF : allP (fun k => k.hgt < h) F <;> simp [hF]

section Critical

variable {p : ℕ → ℝ≥0∞} (hp1 : ∑' d, p d = 1) (hpm : ∑' d : ℕ, (d : ℝ≥0∞) * p d = 1)

include hp1 in
lemma fvc_p_le_one (d : ℕ) : p d ≤ 1 := hp1 ▸ ENNReal.le_tsum d

lemma fvc_gen_mono {s s' : ℝ≥0∞} (h : s ≤ s') : fvc_gen p s ≤ fvc_gen p s' := by
  unfold fvc_gen
  apply ENNReal.tsum_le_tsum
  intro d
  gcongr

include hp1 in
lemma fvc_gen_one : fvc_gen p 1 = 1 := by simp [fvc_gen, hp1]

include hp1 in
lemma fvc_Z_le_one (h : ℕ) : fvc_Z p h ≤ 1 := by
  induction h with
  | zero => simp [fvc_Z_zero]
  | succ h ih =>
    rw [fvc_Z_succ, ← fvc_gen_one hp1]
    exact fvc_gen_mono ih

include hp1 in
lemma fvc_total_le_one : ∑' t, fvc_W p t ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ t ∈ s, fvc_W p t
      = ∑ t ∈ s, (if t.hgt < s.sup hgt + 1 then fvc_W p t else 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        have : t.hgt ≤ s.sup hgt := Finset.le_sup (f := hgt) ht
        simp [Nat.lt_succ_of_le this]
    _ ≤ ∑' t, (if t.hgt < s.sup hgt + 1 then fvc_W p t else 0) := ENNReal.sum_le_tsum _
    _ = fvc_Z p (s.sup hgt + 1) := by
        unfold fvc_Z gwProb; exact tsum_congr fun t => by split_ifs <;> rfl
    _ ≤ 1 := fvc_Z_le_one hp1 _

/-- Real inequality: for `0 ≤ q ≤ 1` and `d ≥ 2`, `(1-q)^d ≥ 1 - d q + q^2`
(convexity remainder; valid on all of `[0,1]`). -/
lemma fvc_real_pow_ineq {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ d : ℕ, 2 ≤ d → 1 + q ^ 2 ≤ (1 - q) ^ d + d * q := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ d hd ih =>
    have h1 : 0 ≤ 1 - q := by linarith
    have h2 : q ^ 3 ≤ d * q ^ 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) _hq0]
    have h3 := mul_le_mul_of_nonneg_left ih h1
    push_cast
    rw [pow_succ (1 - q) d]
    nlinarith

lemma fvc_real_bern {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (d : ℕ) :
    1 ≤ (1 - q) ^ d + d * q := by
  have := one_add_mul_le_pow (a := -q) (by linarith) d
  have e : (1 : ℝ) + -q = 1 - q := by ring
  rw [e] at this
  linarith

lemma fvc_enn_ineq {q : ℝ≥0∞} (hq : q ≤ 1) (d D : ℕ) (hD : 2 ≤ D) :
    1 + (if d = D then q ^ 2 else 0) ≤ (1 - q) ^ d + (d : ℝ≥0∞) * q := by
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  set r := q.toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hq
    simpa using this
  have hq' : q = ENNReal.ofReal r := (ENNReal.ofReal_toReal hqt).symm
  have hsub : 1 - q = ENNReal.ofReal (1 - r) := by
    rw [hq', ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one]
  have e1 : (1 - q) ^ d + (d : ℝ≥0∞) * q = ENNReal.ofReal ((1 - r) ^ d + d * r) := by
    have h1r : 0 ≤ 1 - r := by linarith
    rw [ENNReal.ofReal_add (pow_nonneg h1r _) (by positivity),
      ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ← hsub, ← hq']
  rw [e1]
  split_ifs with hd
  · have e2 : 1 + q ^ 2 = ENNReal.ofReal (1 + r ^ 2) := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow hr0, ← hq']
    rw [e2]
    apply ENNReal.ofReal_le_ofReal
    exact fvc_real_pow_ineq hr0 hr1 d (hd ▸ hD)
  · rw [add_zero, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact fvc_real_bern hr0 hr1 d

include hp1 hpm in
/-- Key inequality `f(1-q) ≥ 1 - q + c q^2` on `[0,1]` with `c = p D`, `D ≥ 2`,
written without subtraction.  Only criticality is used, no variance assumption. -/
lemma fvc_gen_ineq {q : ℝ≥0∞} (hq : q ≤ 1) (D : ℕ) (hD : 2 ≤ D) :
    1 + p D * q ^ 2 ≤ fvc_gen p (1 - q) + q := by
  calc 1 + p D * q ^ 2
      = ∑' d, p d * (1 + if d = D then q ^ 2 else 0) := by
        simp only [mul_add, mul_one, ENNReal.tsum_add, hp1, mul_ite, mul_zero,
          tsum_ite_eq]
    _ ≤ ∑' d, p d * ((1 - q) ^ d + (d : ℝ≥0∞) * q) := by
        apply ENNReal.tsum_le_tsum
        intro d
        exact mul_le_mul' le_rfl (fvc_enn_ineq hq d D hD)
    _ = ∑' d, p d * (1 - q) ^ d + ∑' d : ℕ, q * ((d : ℝ≥0∞) * p d) := by
        rw [← ENNReal.tsum_add]
        apply tsum_congr
        intro d
        ring
    _ = fvc_gen p (1 - q) + q := by
        rw [ENNReal.tsum_mul_left, hpm, mul_one, fvc_gen]

/-- The reciprocal trick: `Q_{h+1} + c Q_h^2 ≤ Q_h`, `Q_0 ≤ 1` gives `Q_h (1 + c h) ≤ 1`. -/
lemma fvc_recip {Q : ℕ → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hQ0 : ∀ h, 0 ≤ Q h)
    (hQ1 : Q 0 ≤ 1) (hrec : ∀ h, Q (h + 1) + c * Q h ^ 2 ≤ Q h) :
    ∀ h : ℕ, Q h * (1 + c * h) ≤ 1 := by
  intro h
  induction h with
  | zero => simpa using hQ1
  | succ h ih =>
    set u := Q h
    set A := 1 + c * h
    have hA : 1 ≤ A := by
      have : 0 ≤ c * h := by positivity
      linarith
    have hu0 : 0 ≤ u := hQ0 h
    have hu1 : u ≤ 1 := by nlinarith
    have hcu : c * u ≤ 1 := by nlinarith
    have h1 : Q (h + 1) ≤ u - c * u ^ 2 := by linarith [hrec h]
    have hAc : 0 ≤ A + c := by linarith
    have e : (1 + c * ((h + 1 : ℕ) : ℝ)) = A + c := by push_cast; ring
    rw [e]
    have h2 : Q (h + 1) * (A + c) ≤ (u - c * u ^ 2) * (A + c) :=
      mul_le_mul_of_nonneg_right h1 hAc
    have h3 : c * u * (1 - u * A) ≤ 1 - u * A :=
      by nlinarith [mul_le_mul_of_nonneg_right hcu (by linarith : (0:ℝ) ≤ 1 - u * A)]
    nlinarith [sq_nonneg (c * u)]

lemma fvc_ofReal_div_succ (a : ℝ) (h : ℕ) :
    ENNReal.ofReal (a / (h + 1)) = ENNReal.ofReal a / ((h : ℝ≥0∞) + 1) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

include hp1 hpm in
/-- Real form of the main estimate: `(1 - Z_h) (1 + c h) ≤ 1` with `c = (p D).toReal`. -/
lemma fvc_Q_bound (D : ℕ) (hD : 2 ≤ D) (hpD : p D ≠ 0) (h : ℕ) :
    (1 - (fvc_Z p h).toReal) * (1 + (p D).toReal * h) ≤ 1 := by
  have hpDt : p D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (fvc_p_le_one hp1 D)
  have hc0 : 0 < (p D).toReal := ENNReal.toReal_pos hpD hpDt
  have hc1 : (p D).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (fvc_p_le_one hp1 D)
  have hZt : ∀ h, fvc_Z p h ≠ ⊤ := fun h =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (fvc_Z_le_one hp1 h)
  have hZ1 : ∀ h, (fvc_Z p h).toReal ≤ 1 := fun h => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (fvc_Z_le_one hp1 h)
  apply fvc_recip (Q := fun h => 1 - (fvc_Z p h).toReal) hc0 hc1
  · intro h; linarith [hZ1 h]
  · simp [fvc_Z_zero]
  · intro h
    show (1 - (fvc_Z p (h+1)).toReal) + (p D).toReal * (1 - (fvc_Z p h).toReal) ^ 2 ≤
      1 - (fvc_Z p h).toReal
    have key := fvc_gen_ineq hp1 hpm (q := 1 - fvc_Z p h) tsub_le_self D hD
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top (fvc_Z_le_one hp1 h), ← fvc_Z_succ] at key
    have hsubt : (1 : ℝ≥0∞) - fvc_Z p h ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hZt (h+1), hsubt⟩) key
    rw [ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top hpDt (ENNReal.pow_ne_top hsubt)),
      ENNReal.toReal_add (hZt _) hsubt, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le (fvc_Z_le_one hp1 h) ENNReal.one_ne_top] at this
    simp only [ENNReal.toReal_one] at this
    linarith

include hp1 hpm in
lemma fvc_one_sub_Z_le (D : ℕ) (hD : 2 ≤ D) (hpD : p D ≠ 0) (h : ℕ) :
    1 - fvc_Z p h ≤ ENNReal.ofReal (1 / (p D).toReal) / ((h : ℝ≥0∞) + 1) := by
  have hpDt : p D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (fvc_p_le_one hp1 D)
  have hc0 : 0 < (p D).toReal := ENNReal.toReal_pos hpD hpDt
  have hc1 : (p D).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (fvc_p_le_one hp1 D)
  have hZ := fvc_Z_le_one hp1 h
  rw [← fvc_ofReal_div_succ, ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.toReal_sub_of_le hZ ENNReal.one_ne_top, ENNReal.toReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hb := fvc_Q_bound hp1 hpm D hD hpD h
  set c := (p D).toReal
  set z := (fvc_Z p h).toReal
  have hh : (0 : ℝ) ≤ h := by positivity
  rw [div_div, le_div_iff₀ (by positivity)]
  have : c * (h + 1) ≤ 1 + c * h := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (by
    have : z ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hZ
    linarith : (0:ℝ) ≤ 1 - z)]

include hp1 in
lemma fvc_tail_le_one_sub_Z (h : ℕ) :
    gwProb p (fun t => h ≤ t.hgt) ≤ 1 - fvc_Z p h := by
  have e : gwProb p (fun t => h ≤ t.hgt) = gwProb p (fun t => ¬ t.hgt < h) := by
    unfold gwProb; exact tsum_congr fun t => by simp only [not_lt]; split_ifs <;> rfl
  rw [e]
  apply ENNReal.le_sub_of_add_le_left
    (ne_top_of_le_ne_top ENNReal.one_ne_top (fvc_Z_le_one hp1 h))
  rw [fvc_Z, fvc_gwProb_add_compl]
  exact fvc_total_le_one hp1

include hp1 hpm in
/-- **Lemma 16, first assertion** (`lem:outer-depth`, height tail).
For a critical (`∑ p = 1`, `∑ d p_d = 1`) nondegenerate (`p_D > 0` for some `D ≥ 2`)
offspring law, `P[H ≥ h] ≤ C/(h+1)` for all `h`, where `H` is the height of the GW tree.

No finite variance assumption is made (cf. FV_PLAN issue 12): the inequality
`f(1-q) ≥ 1 - q + c q^2` on `[0,1]` holds for *every* critical nondegenerate law, with
`c = p_D` for any `D ≥ 2` with `p_D > 0`, because `(1-q)^D ≥ 1 - D q + q^2` on `[0,1]`
(`fvc_real_pow_ineq`) and `(1-q)^d ≥ 1 - d q` for all `d` (Bernoulli).  The proof then
runs the branching recursion `q_{h+1} = 1 - f(1 - q_h) ≤ q_h - c q_h^2` and the reciprocal
trick (`fvc_recip`), giving the explicit constant `C = 1/p_D`. -/
theorem fvc_height_tail (hnd : ∃ D, 2 ≤ D ∧ p D ≠ 0) :
    ∃ C : NNReal, ∀ h : ℕ,
      gwProb p (fun t => h ≤ t.hgt) ≤ (C : ℝ≥0∞) / ((h : ℝ≥0∞) + 1) := by
  obtain ⟨D, hD, hpD⟩ := hnd
  refine ⟨Real.toNNReal (1 / (p D).toReal), fun h => ?_⟩
  exact (fvc_tail_le_one_sub_Z hp1 h).trans (fvc_one_sub_Z_le hp1 hpm D hD hpD h)

include hp1 hpm in
/-- The GW weight is a probability measure on finite plane trees: total mass `1`
(critical nondegenerate case; `Z_h ↑ 1`, the least fixed point of `f` on `[0,1]`). -/
theorem fvc_total_mass (hnd : ∃ D, 2 ≤ D ∧ p D ≠ 0) : ∑' t, fvc_W p t = 1 := by
  obtain ⟨D, hD, hpD⟩ := hnd
  refine le_antisymm (fvc_total_le_one hp1) ?_
  set C : NNReal := Real.toNNReal (1 / (p D).toReal)
  have key : ∀ h : ℕ, 1 ≤ ∑' t, fvc_W p t + (C : ℝ≥0∞) / ((h : ℝ≥0∞) + 1) := by
    intro h
    have h1 := fvc_one_sub_Z_le hp1 hpm D hD hpD h
    have h2 : fvc_Z p h ≤ ∑' t, fvc_W p t := by
      unfold fvc_Z gwProb
      apply ENNReal.tsum_le_tsum
      intro t; split_ifs <;> simp
    calc (1 : ℝ≥0∞) ≤ fvc_Z p h + (1 - fvc_Z p h) := le_add_tsub
      _ ≤ _ := add_le_add h2 h1
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨h, hh⟩ := exists_nat_gt ((C : ℝ) / ε)
  refine (key h).trans (add_le_add le_rfl ?_)
  apply ENNReal.div_le_of_le_mul
  have : (C : ℝ) ≤ ε * ((h : ℝ) + 1) := by
    rw [div_lt_iff₀ (by exact_mod_cast hε)] at hh
    nlinarith [hε.le]
  have : C ≤ ε * ((h : NNReal) + 1) := by exact_mod_cast this
  exact_mod_cast this

include hpm in
/-- Nondegeneracy in the form `p 1 ≠ 1` implies some `D ≥ 2` has `p D > 0`. -/
lemma fvc_nondeg_of_ne_one (h1 : p 1 ≠ 1) : ∃ D, 2 ≤ D ∧ p D ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  apply h1
  rw [← hpm, tsum_eq_single 1]
  · simp
  · intro d hd
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d <;> simp_all
    · simp [hcon d h]

end Critical

/-! ### Part (b): the ancestral functionals `R`, `L`, `B` -/

namespace fvc_Forest

/-- `eq:outer-mirror-bound`: `B(v) ≤ L(v) + |v|` (deterministic). -/
lemma B_le_L_add_depth (F : fvc_Forest) (v : List ℕ) : F.Bf v ≤ F.Lf v + v.length := by
  induction v generalizing F with
  | nil => simp [Bf]
  | cons i w ih =>
    have := ih (F.nth i)
    simp only [Bf, Lf, List.length_cons]
    split_ifs <;> omega

lemma hgt_nth (F : fvc_Forest) (i : ℕ) (hi : i < F.len) : (F.nth i).hgt + 1 ≤ F.hgt := by
  induction F generalizing i with
  | nil => simp at hi
  | cons k r _ ihr =>
    cases i with
    | zero => simp [nth, hgt]
    | succ i =>
      simp only [len_cons] at hi
      have := ihr i (by omega)
      simp only [nth, hgt]
      omega

/-- The depth of a vertex is at most the height. -/
lemma length_le_hgt (F : fvc_Forest) (v : List ℕ) (hv : F.valid v) : v.length ≤ F.hgt := by
  induction v generalizing F with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := hv
    have := ih _ hw
    have := hgt_nth F i hi
    simp only [List.length_cons]
    omega

/-- Mirroring maps vertices to vertices and exchanges `R` and `L`. -/
lemma mirror_path (F : fvc_Forest) (v : List ℕ) (hv : F.valid v) :
    F.mirror.valid (F.mpath v) ∧ F.mirror.Rf (F.mpath v) = F.Lf v ∧
      F.mirror.Lf (F.mpath v) = F.Rf v := by
  induction v generalizing F with
  | nil => simp [valid, mpath, Rf, Lf]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := hv
    obtain ⟨h1, h2, h3⟩ := ih _ hw
    have hn : F.mirror.nth (F.len - 1 - i) = (F.nth i).mirror := by
      rw [nth_mirror F _ (by omega)]
      congr 2
      omega
    simp only [mpath, valid, Rf, Lf, len_mirror, hn]
    refine ⟨⟨by omega, h1⟩, ?_, ?_⟩
    · rw [h2]; congr 1; omega
    · rw [h3]; congr 1; omega

lemma exists_L_imp_mirror_R (F : fvc_Forest) (y : ℕ) (h : ∃ v, F.valid v ∧ y ≤ F.Lf v) :
    ∃ v, F.mirror.valid v ∧ y ≤ F.mirror.Rf v := by
  obtain ⟨v, hv, hy⟩ := h
  obtain ⟨h1, h2, _⟩ := mirror_path F v hv
  exact ⟨_, h1, h2 ▸ hy⟩

/-- `max_v L(t) = max_v R(mirror t)`: the events coincide. -/
lemma exists_L_iff_mirror_R (F : fvc_Forest) (y : ℕ) :
    (∃ v, F.valid v ∧ y ≤ F.Lf v) ↔ ∃ v, F.mirror.valid v ∧ y ≤ F.mirror.Rf v := by
  refine ⟨exists_L_imp_mirror_R F y, ?_⟩
  rintro ⟨v, hv, hy⟩
  obtain ⟨h1, _, h3⟩ := mirror_path F.mirror v hv
  rw [mirror_mirror] at h1 h3
  exact ⟨_, h1, h3 ▸ hy⟩

/-- Some non-root vertex `v` of the tree with root-children `F` has `R(v) ≥ x`.
For a forest, the paths `i :: w` are the vertices of the `i`-th tree and `Rf F (i :: w)` is
the forest Lukasiewicz height `(#later trees) + R_tree(w)`. -/
def reach (F : fvc_Forest) (x : ℕ) : Prop := ∃ v, v ≠ [] ∧ F.valid v ∧ x ≤ F.Rf v

lemma not_reach_nil (x : ℕ) : ¬ reach nil x := by
  rintro ⟨v, hv, hval, _⟩
  cases v with
  | nil => exact hv rfl
  | cons i w => exact absurd hval.1 (by simp)

/-- One exploration step of the Lukasiewicz walk: exploring the first root of the forest
`cons k r` (value `len r`) replaces it by its children, giving the forest `k ++ r`. -/
lemma reach_cons (k r : fvc_Forest) (x : ℕ) (h : reach (cons k r) x) :
    x ≤ r.len ∨ reach (append k r) x := by
  obtain ⟨v, hv, hval, hx⟩ := h
  cases v with
  | nil => exact absurd rfl hv
  | cons i w =>
    obtain ⟨hi, hw⟩ := hval
    simp only [len_cons] at hi
    cases i with
    | zero =>
      simp only [Rf, len_cons, nth] at hx hw
      cases w with
      | nil => left; simp [Rf] at hx; omega
      | cons j w' =>
        right
        obtain ⟨hj, hw'⟩ := hw
        have hn : (append k r).nth j = k.nth j := by rw [nth_append, if_pos hj]
        refine ⟨j :: w', by simp, ⟨by rw [len_append]; omega, hn ▸ hw'⟩, ?_⟩
        simp only [Rf, hn, len_append] at hx ⊢
        omega
    | succ i =>
      right
      simp only [Rf, len_cons, nth] at hx hw
      have hn : (append k r).nth (k.len + i) = r.nth i := by
        rw [nth_append, if_neg (by omega)]; congr 1; omega
      refine ⟨(k.len + i) :: w, by simp, ⟨by rw [len_append]; omega, hn ▸ hw⟩, ?_⟩
      simp only [Rf, hn, len_append]
      omega

lemma allP_true (F : fvc_Forest) : allP (fun _ => True) F := by
  induction F with
  | nil => trivial
  | cons k r _ ih => exact ⟨trivial, ih⟩

end fvc_Forest

section Ancestral

variable {p : ℕ → ℝ≥0∞} (hp1 : ∑' d, p d = 1) (hpm : ∑' d : ℕ, (d : ℝ≥0∞) * p d = 1)

include hp1 in
lemma fvc_lenSum_wf_le_one (m : ℕ) : lenSum m (fun F => fvc_wf p F) ≤ 1 := by
  have := fvc_lenSum_allP p (fun _ => True) m
  have e : lenSum m (fun F => fvc_wf p F) =
      lenSum m (fun F => if allP (fun _ => True) F then fvc_wf p F else 0) :=
    fvc_lenSum_congr fun F _ => by simp [allP_true]
  rw [e, this]
  apply pow_le_one₀ (bot_le)
  have : gwProb p (fun _ => True) = ∑' t, fvc_W p t := by simp [gwProb]
  rw [this]
  exact fvc_total_le_one hp1

include hp1 hpm in
/-- Truncated (by size) form of the Lukasiewicz/optional-stopping bound for a forest of `m`
iid GW trees: `P_m[some vertex has forest-R ≥ x] ≤ m/(x+1)`. Proved by induction on the size
bound using `∑ p_d (d + m - 1) = m` (the discrete optional stopping step). -/
lemma fvc_reach_trunc (x : ℕ) :
    ∀ n m : ℕ, lenSum m (fun F => if reach F x ∧ F.size ≤ n then fvc_wf p F else 0) ≤
      (m : ℝ≥0∞) / ((x : ℝ≥0∞) + 1) := by
  intro n
  induction n with
  | zero =>
    intro m
    have : lenSum m (fun F => if reach F x ∧ F.size ≤ 0 then fvc_wf p F else 0) = 0 := by
      unfold lenSum
      apply ENNReal.tsum_eq_zero.2
      intro F
      cases F with
      | nil => simp [not_reach_nil]
      | cons k r => simp
    rw [this]; exact bot_le
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      rw [fvc_lenSum_zero]; simp [not_reach_nil]
    | succ j =>
      by_cases hxj : x ≤ j
      · calc _ ≤ lenSum (j + 1) (fun F => fvc_wf p F) := by
              apply fvc_lenSum_mono; intro F _; split_ifs <;> simp
          _ ≤ 1 := fvc_lenSum_wf_le_one hp1 _
          _ ≤ _ := by
              rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
              exact_mod_cast (by omega : x + 1 ≤ j + 1)
      · simp only [not_le] at hxj
        rw [fvc_lenSum_succ]
        calc _ ≤ ∑' k, fvc_W p k * lenSum j (fun r => fvc_wf p r *
                (if reach (k.append r) x ∧ (k.append r).size ≤ n then 1 else 0)) := by
              apply ENNReal.tsum_le_tsum
              intro k
              rw [← fvc_lenSum_mul_left]
              apply fvc_lenSum_mono
              intro r hr
              split_ifs with h1 h2
              · simp [fvc_wf_cons]
              · exfalso
                rcases reach_cons k r x h1.1 with h | h
                · omega
                · apply h2; refine ⟨h, ?_⟩
                  have := h1.2; simp only [size_cons] at this
                  rw [size_append]; omega
              · exact bot_le
              · exact bot_le
          _ = ∑' d, p d * lenSum (d + j) (fun G => fvc_wf p G *
                (if reach G x ∧ G.size ≤ n then 1 else 0)) := by
              rw [fvc_tree_sum]
              apply tsum_congr
              intro d
              congr 1
              exact fvc_lenSum_append p d j (fun G => if reach G x ∧ G.size ≤ n then 1 else 0)
          _ ≤ ∑' d, p d * (((d + j : ℕ) : ℝ≥0∞) / ((x : ℝ≥0∞) + 1)) := by
              apply ENNReal.tsum_le_tsum
              intro d
              apply mul_le_mul' le_rfl
              refine le_trans (le_of_eq ?_) (ih (d + j))
              apply fvc_lenSum_congr
              intro G _
              split_ifs <;> simp
          _ = ((j + 1 : ℕ) : ℝ≥0∞) / ((x : ℝ≥0∞) + 1) := by
              simp only [div_eq_mul_inv, ← mul_assoc]
              rw [ENNReal.tsum_mul_right]
              congr 1
              have : ∀ d : ℕ, p d * ((d + j : ℕ) : ℝ≥0∞) = (d : ℝ≥0∞) * p d + (j : ℝ≥0∞) * p d :=
                fun d => by push_cast; ring
              simp only [this, ENNReal.tsum_add, ENNReal.tsum_mul_left, hpm, hp1]
              push_cast; ring

include hp1 hpm in
lemma fvc_reach_bound (x m : ℕ) :
    lenSum m (fun F => if reach F x then fvc_wf p F else 0) ≤
      (m : ℝ≥0∞) / ((x : ℝ≥0∞) + 1) := by
  unfold lenSum
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ F ∈ s, (if F.len = m then (if reach F x then fvc_wf p F else 0) else 0)
      ≤ ∑ F ∈ s, (if F.len = m then
          (if reach F x ∧ F.size ≤ s.sup size then fvc_wf p F else 0) else 0) := by
        apply Finset.sum_le_sum
        intro F hF
        have : F.size ≤ s.sup size := Finset.le_sup (f := size) hF
        split_ifs <;> simp_all
    _ ≤ ∑' F, (if F.len = m then
          (if reach F x ∧ F.size ≤ s.sup size then fvc_wf p F else 0) else 0) :=
        ENNReal.sum_le_tsum _
    _ ≤ _ := fvc_reach_trunc hp1 hpm x _ m

include hp1 hpm in
/-- **Lukasiewicz-height bound**: `P[max_v R(v) ≥ x] ≤ 1/(x+1)`.  Here `R(v)` is the
Lukasiewicz height of `v`, so this is the paper's `P[max_{n<T} S_n ≥ x] ≤ (x+1)^{-1}`,
proved by a discrete optional-stopping induction instead of martingale + Fatou. -/
theorem fvc_R_tail (x : ℕ) :
    gwProb p (fun t => ∃ v, t.valid v ∧ x ≤ t.Rf v) ≤ 1 / ((x : ℝ≥0∞) + 1) := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx
    calc _ ≤ ∑' t, fvc_W p t := by
            unfold gwProb; apply ENNReal.tsum_le_tsum; intro t; split_ifs <;> simp
      _ ≤ 1 := fvc_total_le_one hp1
      _ = _ := by simp
  · calc _ ≤ gwProb p (fun t => reach t x) := by
            apply fvc_gwProb_mono
            rintro t ⟨v, hv, hxv⟩
            cases v with
            | nil => simp [Rf] at hxv; omega
            | cons i w => exact ⟨i :: w, by simp, hv, hxv⟩
      _ = ∑' t, fvc_W p t * (if reach t x then 1 else 0) := by
            unfold gwProb; exact tsum_congr fun t => by split_ifs <;> simp
      _ = ∑' d, p d * lenSum d (fun F => if reach F x then fvc_wf p F else 0) := by
            rw [fvc_tree_sum]
            apply tsum_congr; intro d; congr 1
            apply fvc_lenSum_congr; intro F _; split_ifs <;> simp
      _ ≤ ∑' d, p d * ((d : ℝ≥0∞) / ((x : ℝ≥0∞) + 1)) := by
            apply ENNReal.tsum_le_tsum; intro d
            exact mul_le_mul' le_rfl (fvc_reach_bound hp1 hpm x d)
      _ = 1 / ((x : ℝ≥0∞) + 1) := by
            have hs : ∑' d : ℕ, p d * (d : ℝ≥0∞) = 1 := by
              rw [← hpm]; exact tsum_congr fun d => mul_comm (p d) (d : ℝ≥0∞)
            simp only [div_eq_mul_inv, ← mul_assoc]
            rw [ENNReal.tsum_mul_right, hs]

/-- Mirror invariance of the GW law. -/
lemma fvc_gwProb_mirror (E : fvc_Tree → Prop) :
    gwProb p (fun t => E t.mirror) = gwProb p E := by
  unfold gwProb
  let e : fvc_Tree ≃ fvc_Tree :=
    ⟨mirror, mirror, fun t => mirror_mirror t, fun t => mirror_mirror t⟩
  rw [← e.tsum_eq]
  apply tsum_congr
  intro t
  simp only [e, Equiv.coe_fn_mk, mirror_mirror, fvc_W_mirror]

include hp1 hpm in
/-- `P[max_v L(v) ≥ y] ≤ 1/(y+1)`, by mirror invariance from `fvc_R_tail`. -/
theorem fvc_L_tail (y : ℕ) :
    gwProb p (fun t => ∃ v, t.valid v ∧ y ≤ t.Lf v) ≤ 1 / ((y : ℝ≥0∞) + 1) := by
  calc _ = gwProb p (fun t => ∃ v, t.mirror.valid v ∧ y ≤ t.mirror.Rf v) := by
          unfold gwProb; exact tsum_congr fun t => by
            simp only [exists_L_iff_mirror_R]
    _ = gwProb p (fun t => ∃ v, t.valid v ∧ y ≤ t.Rf v) :=
          fvc_gwProb_mirror (E := fun t => ∃ v, t.valid v ∧ y ≤ t.Rf v)
    _ ≤ _ := fvc_R_tail hp1 hpm y

lemma fvc_div_le_two_div (a : ℝ≥0∞) {b c : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (hcb : c ≤ 2 * b) : a / b ≤ 2 * a / c := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)]
  calc a / b * c ≤ a / b * (2 * b) := mul_le_mul' le_rfl hcb
    _ = 2 * a := by rw [mul_comm (2 : ℝ≥0∞) b, ← mul_assoc, ENNReal.div_mul_cancel hb0 hbt, mul_comm]

include hp1 hpm in
/-- **Lemma 16, second assertion** (`lem:outer-depth`): for the ancestral ladder functional
`B(v) = ∑_{u ≺ v, d(u)-j(u,v) > 0} j(u,v)`,
`P[max_v B(v) > x] ≤ C/(x+1)` for all `x ∈ ℕ`. Proof: `B ≤ L + |v|`, the mirror bound on
`L` and the height tail. No variance assumption. -/
theorem fvc_B_tail (hnd : ∃ D, 2 ≤ D ∧ p D ≠ 0) :
    ∃ C : NNReal, ∀ x : ℕ,
      gwProb p (fun t => ∃ v, t.valid v ∧ x < t.Bf v) ≤ (C : ℝ≥0∞) / ((x : ℝ≥0∞) + 1) := by
  obtain ⟨C₀, hC₀⟩ := fvc_height_tail hp1 hpm hnd
  refine ⟨2 * (1 + C₀), fun x => ?_⟩
  set y := x / 2 + 1
  calc _ ≤ gwProb p (fun t => (∃ v, t.valid v ∧ y ≤ t.Lf v) ∨ y ≤ t.hgt) := by
          apply fvc_gwProb_mono
          rintro t ⟨v, hv, hx⟩
          have h1 := B_le_L_add_depth t v
          have h2 := length_le_hgt t v hv
          by_cases hL : y ≤ t.Lf v
          · exact Or.inl ⟨v, hv, hL⟩
          · right; omega
    _ ≤ _ := fvc_gwProb_or_le p _ _
    _ ≤ 1 / ((y : ℝ≥0∞) + 1) + (C₀ : ℝ≥0∞) / ((y : ℝ≥0∞) + 1) :=
          add_le_add (fvc_L_tail hp1 hpm y) (hC₀ y)
    _ = (1 + (C₀ : ℝ≥0∞)) / ((y : ℝ≥0∞) + 1) := by rw [ENNReal.div_add_div_same]
    _ ≤ 2 * (1 + (C₀ : ℝ≥0∞)) / ((x : ℝ≥0∞) + 1) := by
          apply fvc_div_le_two_div _ (by simp) (by simp) (by simp) (by simp)
          exact_mod_cast (by omega : x + 1 ≤ 2 * (y + 1))
    _ = _ := by push_cast; rfl

include hp1 hpm in
/-- Real-`x` form of `fvc_B_tail`: `P[max_v B(v) > x] ≤ C/(x+1)` for all real `x ≥ 0`. -/
theorem fvc_B_tail_real (hnd : ∃ D, 2 ≤ D ∧ p D ≠ 0) :
    ∃ C : NNReal, ∀ x : ℝ, 0 ≤ x →
      gwProb p (fun t => ∃ v, t.valid v ∧ x < (t.Bf v : ℝ)) ≤
        (C : ℝ≥0∞) / ENNReal.ofReal (x + 1) := by
  obtain ⟨C, hC⟩ := fvc_B_tail hp1 hpm hnd
  refine ⟨2 * C, fun x hx => ?_⟩
  set n := ⌊x⌋₊
  have hn1 : x < n + 1 := Nat.lt_floor_add_one x
  have hn0 : (n : ℝ) ≤ x := Nat.floor_le hx
  calc _ ≤ gwProb p (fun t => ∃ v, t.valid v ∧ n < t.Bf v) := by
          apply fvc_gwProb_mono
          rintro t ⟨v, hv, hxv⟩
          exact ⟨v, hv, by exact_mod_cast hn0.trans_lt hxv⟩
    _ ≤ (C : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := hC n
    _ ≤ 2 * (C : ℝ≥0∞) / ENNReal.ofReal (x + 1) := by
          apply fvc_div_le_two_div _ (by simp) (by simp) (by simp; linarith) (by simp)
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          linarith
    _ = _ := by push_cast; rfl

end Ancestral

/-! ### Part (c): deterministic walk identities (Section 6) -/

section Walk

/-- `fvc_sm s j m = min_{j ≤ r ≤ j + m} s r`. -/
def fvc_sm (s : ℕ → ℤ) : ℕ → ℕ → ℤ
  | j, 0 => s j
  | j, m + 1 => min (s j) (fvc_sm s (j + 1) m)

/-- Suffix minimum `M_j = min_{j ≤ r ≤ n} s_r`. -/
def fvc_sufMin (s : ℕ → ℤ) (n j : ℕ) : ℤ := fvc_sm s j (n - j)

/-- `k_j = min_{j ≤ r ≤ n} s_r - s_{j-1}`. -/
def fvc_k (s : ℕ → ℤ) (n j : ℕ) : ℤ := fvc_sufMin s n j - s (j - 1)

/-- The walk functional `B(s_0,…,s_n) = ∑_{1 ≤ j ≤ n, k_j > 0} (s_j - s_{j-1} + 1 - k_j)`. -/
def fvc_walkB (s : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 0 < fvc_k s n j), (s j - s (j - 1) + 1 - fvc_k s n j)

lemma fvc_sm_spec (s : ℕ → ℤ) (j m : ℕ) :
    (∀ r, j ≤ r → r ≤ j + m → fvc_sm s j m ≤ s r) ∧
      ∃ r, j ≤ r ∧ r ≤ j + m ∧ s r = fvc_sm s j m := by
  induction m generalizing j with
  | zero =>
    refine ⟨fun r h1 h2 => ?_, j, le_rfl, by simp, rfl⟩
    have : r = j := by omega
    subst this; simp [fvc_sm]
  | succ m ih =>
    obtain ⟨h1, r0, hr0, hr0', hr0e⟩ := ih (j + 1)
    refine ⟨fun r ha hb => ?_, ?_⟩
    · simp only [fvc_sm]
      rcases Nat.eq_or_lt_of_le ha with h | h
      · subst h; exact min_le_left _ _
      · exact (min_le_right _ _).trans (h1 r h (by omega))
    · simp only [fvc_sm]
      rcases le_total (s j) (fvc_sm s (j + 1) m) with h | h
      · exact ⟨j, le_rfl, by omega, (min_eq_left h).symm⟩
      · exact ⟨r0, by omega, by omega, by rw [min_eq_right h, hr0e]⟩

/-- Characterization of the suffix minimum. -/
lemma fvc_sufMin_spec (s : ℕ → ℤ) {n j : ℕ} (hj : j ≤ n) :
    (∀ r, j ≤ r → r ≤ n → fvc_sufMin s n j ≤ s r) ∧
      ∃ r, j ≤ r ∧ r ≤ n ∧ s r = fvc_sufMin s n j := by
  have := fvc_sm_spec s j (n - j)
  rw [show j + (n - j) = n by omega] at this
  exact this

lemma fvc_sufMin_pred (s : ℕ → ℤ) {n j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ n) :
    fvc_sufMin s n (j - 1) = min (s (j - 1)) (fvc_sufMin s n j) := by
  unfold fvc_sufMin
  rw [show n - (j - 1) = (n - j) + 1 by omega, fvc_sm, show j - 1 + 1 = j by omega]

lemma fvc_sum_Icc_eq_range (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Positive parts of `k_j` telescope: `∑_{k_j > 0} k_j = s_n - min_{0 ≤ r ≤ n} s_r`. -/
lemma fvc_K_sum_general (s : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 0 < fvc_k s n j), fvc_k s n j =
      s n - fvc_sufMin s n 0 := by
  rw [Finset.sum_filter, fvc_sum_Icc_eq_range]
  have key : ∀ i ∈ Finset.range n, (if 0 < fvc_k s n (i + 1) then fvc_k s n (i + 1) else 0) =
      fvc_sufMin s n (i + 1) - fvc_sufMin s n i := by
    intro i hi
    have hi' : i + 1 ≤ n := by simp at hi; omega
    have := fvc_sufMin_pred s (j := i + 1) (by omega) hi'
    simp only [Nat.add_sub_cancel] at this
    unfold fvc_k
    simp only [Nat.add_sub_cancel]
    rw [this]
    split_ifs with h
    · rw [min_eq_left (by omega)]
    · rw [min_eq_right (by omega)]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub (fun i => fvc_sufMin s n i)]
  simp [fvc_sufMin, fvc_sm]

/-- **`eq:fp-K-sum`**: for a finite path with `s_0 = 0` and `s ≥ 0` on `[0,n]`,
`∑_{j : k_j > 0} k_j = s_n`.  (Skip-freeness is not needed for this identity.) -/
theorem fvc_K_sum (s : ℕ → ℤ) (n : ℕ) (h0 : s 0 = 0) (hnn : ∀ r, r ≤ n → 0 ≤ s r) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 0 < fvc_k s n j), fvc_k s n j = s n := by
  rw [fvc_K_sum_general]
  obtain ⟨h1, r, _, hr, hre⟩ := fvc_sufMin_spec s (Nat.zero_le n)
  have : fvc_sufMin s n 0 = 0 := le_antisymm (h0 ▸ h1 0 le_rfl (Nat.zero_le n))
    (hre ▸ hnn r hr)
  rw [this, sub_zero]

/-- Each term with `k_j ≥ 0` (indeed every `j ≤ n`) has `s_j - s_{j-1} - k_j ≥ 0`. -/
theorem fvc_term_nonneg (s : ℕ → ℤ) {n j : ℕ} (hj : j ≤ n) (_hk : 0 ≤ fvc_k s n j) :
    0 ≤ s j - s (j - 1) - fvc_k s n j := by
  have := (fvc_sufMin_spec s hj).1 j le_rfl hj
  unfold fvc_k; linarith

/-- **Walk form of `eq:outer-mirror-bound`**: for a skip-free path (increments `≥ -1`),
`B(s) ≤ ∑_{k_j ≥ 0} (s_j - s_{j-1} - k_j) + #{j : k_j ≥ 0}`. -/
theorem fvc_walkB_le (s : ℕ → ℤ) (n : ℕ)
    (hstep : ∀ j, 1 ≤ j → j ≤ n → -1 ≤ s j - s (j - 1)) :
    fvc_walkB s n ≤
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 0 ≤ fvc_k s n j),
          (s j - s (j - 1) - fvc_k s n j) +
        (((Finset.Icc 1 n).filter (fun j => 0 ≤ fvc_k s n j)).card : ℤ) := by
  unfold fvc_walkB
  rw [Finset.natCast_card_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  simp only [Finset.mem_Icc] at hj
  have hs := hstep j hj.1 hj.2
  by_cases h1 : 0 < fvc_k s n j
  · simp [h1, h1.le]; linarith
  · by_cases h2 : 0 ≤ fvc_k s n j
    · have : fvc_k s n j = 0 := by omega
      simp [this]; linarith
    · simp only [h1, h2, if_false]; rfl

end Walk

end FV
