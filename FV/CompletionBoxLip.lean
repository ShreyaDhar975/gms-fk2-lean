import FV.CompletionBoxPrem

/-!
# FV result 34: Lipschitz test functions of the endpoint

Clipped piecewise-linear functions of `z ∈ ℝ²` (sup metric): a box bump `fve_B_phiBox` and a
corner-strip bump `fve_B_phiUp`, with their Lipschitz constants and support properties.
-/

open Sheffield MeasureTheory Filter Topology Set
open scoped NNReal

noncomputable section

namespace FV

/-- `1`-Lipschitz in the sup metric of `ℝ²`. -/
def fve_B_L1 (f : ℝ × ℝ → ℝ) : Prop := ∀ z z' : ℝ × ℝ, |f z - f z'| ≤ dist z z'

lemma fve_B_L1_fst : fve_B_L1 (fun z => z.1) := fun z z' => by
  rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _

lemma fve_B_L1_snd : fve_B_L1 (fun z => z.2) := fun z z' => by
  rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _

lemma fve_B_L1_add_const {f : ℝ × ℝ → ℝ} (hf : fve_B_L1 f) (c : ℝ) :
    fve_B_L1 (fun z => f z + c) := fun z z' => by
  rw [show f z + c - (f z' + c) = f z - f z' by ring]; exact hf z z'

lemma fve_B_L1_const_sub {f : ℝ × ℝ → ℝ} (hf : fve_B_L1 f) (c : ℝ) :
    fve_B_L1 (fun z => c - f z) := fun z z' => by
  rw [show c - f z - (c - f z') = -(f z - f z') by ring, abs_neg]; exact hf z z'

lemma fve_B_L1_abs {f : ℝ × ℝ → ℝ} (hf : fve_B_L1 f) : fve_B_L1 (fun z => |f z|) :=
  fun z z' => (abs_abs_sub_abs_le_abs_sub _ _).trans (hf z z')

lemma fve_B_min_sub (a b c d : ℝ) : |min a b - min c d| ≤ max |a - c| |b - d| := by
  have h1 := abs_le.1 (le_max_left |a - c| |b - d|)
  have h2 := abs_le.1 (le_max_right |a - c| |b - d|)
  rw [abs_le]
  rcases min_cases a b with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases min_cases c d with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e1, e2] <;> constructor <;> linarith

lemma fve_B_L1_min {f g : ℝ × ℝ → ℝ} (hf : fve_B_L1 f) (hg : fve_B_L1 g) :
    fve_B_L1 (fun z => min (f z) (g z)) := fun z z' =>
  (fve_B_min_sub _ _ _ _).trans (max_le (hf z z') (hg z z'))

lemma fve_B_L1_max {f g : ℝ × ℝ → ℝ} (hf : fve_B_L1 f) (hg : fve_B_L1 g) :
    fve_B_L1 (fun z => max (f z) (g z)) := fun z z' => by
  have e : ∀ u v : ℝ, max u v = -min (-u) (-v) := fun u v => by
    rw [min_neg_neg, neg_neg]
  show |max (f z) (g z) - max (f z') (g z')| ≤ dist z z'
  rw [e (f z), e (f z'), show -min (-f z) (-g z) - -min (-f z') (-g z') =
    -(min (-f z) (-g z) - min (-f z') (-g z')) by ring, abs_neg]
  refine (fve_B_min_sub _ _ _ _).trans (max_le ?_ ?_)
  · rw [show -f z - -f z' = -(f z - f z') by ring, abs_neg]; exact hf z z'
  · rw [show -g z - -g z' = -(g z - g z') by ring, abs_neg]; exact hg z z'

/-- `clip t = max 0 (min 1 t)`. -/
def fve_B_clip (t : ℝ) : ℝ := max 0 (min 1 t)

lemma fve_B_clip_nonneg (t : ℝ) : 0 ≤ fve_B_clip t := le_max_left _ _

lemma fve_B_clip_le_one (t : ℝ) : fve_B_clip t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma fve_B_clip_pos {t : ℝ} (h : 0 < fve_B_clip t) : 0 < t := by
  unfold fve_B_clip at h
  by_contra hc; push Not at hc
  have : min 1 t ≤ 0 := (min_le_right _ _).trans hc
  rw [max_eq_left this] at h; exact lt_irrefl _ h

lemma fve_B_clip_one {t : ℝ} (h : 1 ≤ t) : fve_B_clip t = 1 := by
  unfold fve_B_clip; rw [min_eq_left h, max_eq_right zero_le_one]

lemma fve_B_clip_lip (s t : ℝ) : |fve_B_clip s - fve_B_clip t| ≤ |s - t| := by
  unfold fve_B_clip
  have h1 := fve_B_min_sub 1 s 1 t
  have h2 : |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |min 1 s - min 1 t| := by
    have := fve_B_min_sub 0 (-min 1 s) 0 (-min 1 t)
    rw [show max 0 (min 1 s) = -min 0 (-min 1 s) by rw [show (0:ℝ) = -0 by simp, min_neg_neg]; simp,
      show max 0 (min 1 t) = -min 0 (-min 1 t) by rw [show (0:ℝ) = -0 by simp, min_neg_neg]; simp]
    rw [show -min 0 (-min 1 s) - -min 0 (-min 1 t) = -(min 0 (-min 1 s) - min 0 (-min 1 t)) by ring,
      abs_neg]
    refine this.trans (max_le (by simp) ?_)
    rw [show -min 1 s - -min 1 t = -(min 1 s - min 1 t) by ring, abs_neg]
  refine h2.trans (h1.trans (max_le (by simp) le_rfl))

/-- `φ = clip(g/w)`. -/
def fve_B_phi (g : ℝ × ℝ → ℝ) (w : ℝ) (z : ℝ × ℝ) : ℝ := fve_B_clip (g z / w)

lemma fve_B_phi_lip {g : ℝ × ℝ → ℝ} (hg : fve_B_L1 g) {w : ℝ} (hw : 0 < w) :
    LipschitzWith (Real.toNNReal (1 / w)) (fve_B_phi g w) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  refine (fve_B_clip_lip _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have := hg z z'
  rw [one_div, mul_comm, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  exact this

/-- The box function `g(z) = min(z₁−a, b−z₁, z₂−a, b−z₂)`. -/
def fve_B_gBox (a b : ℝ) (z : ℝ × ℝ) : ℝ := min (min (z.1 - a) (b - z.1)) (min (z.2 - a) (b - z.2))

lemma fve_B_gBox_L1 (a b : ℝ) : fve_B_L1 (fve_B_gBox a b) := by
  unfold fve_B_gBox
  refine fve_B_L1_min (fve_B_L1_min ?_ (fve_B_L1_const_sub fve_B_L1_fst b))
    (fve_B_L1_min ?_ (fve_B_L1_const_sub fve_B_L1_snd b))
  · simpa [sub_eq_add_neg] using fve_B_L1_add_const fve_B_L1_fst (-a)
  · simpa [sub_eq_add_neg] using fve_B_L1_add_const fve_B_L1_snd (-a)

/-- The corner-strip function `g(z) = min(ρ − max(|z₁|,|z₂|), κ − min(z₁,z₂))`. -/
def fve_B_gUp (ρ κ : ℝ) (z : ℝ × ℝ) : ℝ := min (ρ - max |z.1| |z.2|) (κ - min z.1 z.2)

lemma fve_B_gUp_L1 (ρ κ : ℝ) : fve_B_L1 (fve_B_gUp ρ κ) := by
  unfold fve_B_gUp
  exact fve_B_L1_min (fve_B_L1_const_sub (fve_B_L1_max (fve_B_L1_abs fve_B_L1_fst)
    (fve_B_L1_abs fve_B_L1_snd)) ρ) (fve_B_L1_const_sub (fve_B_L1_min fve_B_L1_fst fve_B_L1_snd) κ)

end FV
