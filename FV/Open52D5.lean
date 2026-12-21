import FV.Open52D4
import FV.Open52B13

/-!
# FV §14–15 (`fvq_StmtPos`), part 2: the deterministic tube

An explicit piecewise linear path `X₀ = (U₀, V₀)` on `[1-t, 1]` (from `z` at time `1-t` to
`(1,1)` at time `t`; then `U₀` decreases linearly through `√α` at `T₀ = t + d`, while `V₀` moves
to `v* = (5b/8 + y)/2` by time `t + d/2` and stays there), and `η > 0` such that every path
`η`-close to `X₀` on `[1-t, 1]` lies in `fvq_Gb`, with `T < 1` and `b/2 < V(T) < y + b/8`
(`fvqd_tube`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvqd_cl_nonpos {x : ℝ} (h : x ≤ 0) : fvb_clamp x = 0 := by
  unfold fvb_clamp; rw [min_eq_left (by linarith), max_eq_left h]
lemma fvqd_cl_ge {x : ℝ} (h : 1 ≤ x) : fvb_clamp x = 1 := by
  unfold fvb_clamp; rw [min_eq_right h, max_eq_right zero_le_one]
lemma fvqd_cl_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : fvb_clamp x = x := by
  unfold fvb_clamp; rw [min_eq_left h1, max_eq_right h0]
lemma fvqd_cl_bd (x : ℝ) : 0 ≤ fvb_clamp x ∧ fvb_clamp x ≤ 1 := by
  unfold fvb_clamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- The `U`-coordinate of the tube centre. -/
def fvqd_U0 (z : ℝ × ℝ) (t r : ℝ) : ℝ :=
  z.1 + (1 - z.1) * fvb_clamp ((r - (1 - t)) / (2 * t - 1)) - 2 * fvb_clamp ((r - t) / (1 - t))

/-- `d = (1-t)(1-√α)/2` (so `U₀(t + d) = √α`). -/
def fvqd_d (t α : ℝ) : ℝ := (1 - t) * (1 - Real.sqrt α) / 2

/-- `v* = (5b/8 + y)/2`. -/
def fvqd_vs (b y : ℝ) : ℝ := (5 * b / 8 + y) / 2

/-- The `V`-coordinate of the tube centre. -/
def fvqd_V0 (z : ℝ × ℝ) (t α b y r : ℝ) : ℝ :=
  z.2 + (1 - z.2) * fvb_clamp ((r - (1 - t)) / (2 * t - 1)) +
    (fvqd_vs b y - 1) * fvb_clamp ((r - t) / (fvqd_d t α / 2))

lemma fvqd_U0_cont (z : ℝ × ℝ) (t : ℝ) : Continuous (fvqd_U0 z t) := by
  unfold fvqd_U0 fvb_clamp; fun_prop

lemma fvqd_V0_cont (z : ℝ × ℝ) (t α b y : ℝ) : Continuous (fvqd_V0 z t α b y) := by
  unfold fvqd_V0 fvb_clamp; fun_prop

section
variable {t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1)
include ht1 ht2

lemma fvqd_cl1_early {r : ℝ} (hr : r ≤ t) : fvb_clamp ((r - t) / (1 - t)) = 0 :=
  fvqd_cl_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma fvqd_cl0_late {r : ℝ} (hr : t ≤ r) : fvb_clamp ((r - (1 - t)) / (2 * t - 1)) = 1 :=
  fvqd_cl_ge (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma fvqd_cl0_bd {r : ℝ} (hr : 1 - t ≤ r) :
    fvb_clamp ((r - (1 - t)) / (2 * t - 1)) ∈ Icc (0 : ℝ) 1 := fvqd_cl_bd _

lemma fvqd_U0_early (z : ℝ × ℝ) {r : ℝ} (hr : r ≤ t) :
    min z.1 1 ≤ fvqd_U0 z t r := by
  unfold fvqd_U0
  rw [fvqd_cl1_early ht1 ht2 hr]
  obtain ⟨h0, h1⟩ := fvqd_cl_bd ((r - (1 - t)) / (2 * t - 1))
  rcases le_total z.1 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

lemma fvqd_U0_late (z : ℝ × ℝ) {r : ℝ} (hr : t ≤ r) (hr1 : r ≤ 1) :
    fvqd_U0 z t r = 1 - 2 * ((r - t) / (1 - t)) := by
  unfold fvqd_U0
  rw [fvqd_cl0_late ht1 ht2 hr, fvqd_cl_mem (div_nonneg (by linarith) (by linarith))
    ((div_le_one (by linarith)).2 (by linarith))]
  ring

end

theorem fvqd_tube {t R b α y : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) (hR : 1 < R) (hb : 0 < b)
    (hα : 0 < α) (hαR : Real.sqrt α < R⁻¹ / 2) {z : ℝ × ℝ} (hz1 : 2 * Real.sqrt α < z.1)
    (hz2 : 0 < z.2) (hby : b ≤ y) :
    ∃ η > 0, ∀ X : PathL, (∀ r ∈ Icc (1 - t) 1, |(X r).1 - fvqd_U0 z t r| < η ∧
        |(X r).2 - fvqd_V0 z t α b y r| < η) →
      fvq_Gb t R b α (1 - t) X ∧ fvq_T α t X < 1 ∧ (X (fvq_T α t X)).2 - y < b / 8 := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hRi : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hRi0 : 0 < R⁻¹ := inv_pos.2 (by linarith)
  have hs1 : Real.sqrt α < 1 / 2 := by linarith
  set L := 1 - t with hL
  have hL0 : 0 < L := by linarith
  set d := fvqd_d t α with hd
  have hd0 : 0 < d := by simp only [hd, fvqd_d]; nlinarith
  have hdL : 2 * d / L = 1 - Real.sqrt α := by simp only [hd, fvqd_d, ← hL]; field_simp
  set vs := fvqd_vs b y with hvs
  set m1 := min z.1 1
  have hm1 : 2 * Real.sqrt α < m1 := lt_min hz1 (by linarith)
  set m2 := min (min z.2 1) vs
  have hvs0 : 0 < vs := by simp only [hvs, fvqd_vs]; linarith
  have hm2 : 0 < m2 := lt_min (lt_min hz2 one_pos) hvs0
  set h := (y - 3 * b / 8) / 2
  have hh : 0 < h := by simp only [h]; linarith
  set η := min (min (min ((m1 - 2 * Real.sqrt α) / 2) ((1 - R⁻¹) / 2))
    (min ((R - 1) / 2) ((1 - Real.sqrt α) / 4))) (min (m2 / 2) (h / 2))
  have hη1 : η ≤ (m1 - 2 * Real.sqrt α) / 2 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 : η ≤ (1 - R⁻¹) / 2 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη3 : η ≤ (R - 1) / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η ≤ (1 - Real.sqrt α) / 4 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη5 : η ≤ m2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη6 : η ≤ h / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη0 : 0 < η := by
    refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min ?_ ?_) <;> linarith
  refine ⟨η, hη0, fun X hX => ?_⟩
  -- the centre on `[t, 1]`
  have hU0l : ∀ r, t ≤ r → r ≤ 1 → fvqd_U0 z t r = 1 - 2 * ((r - t) / L) := fun r h1 h2 =>
    fvqd_U0_late ht1 ht2 z h1 h2
  have hV0lo : ∀ r ∈ Icc (1 - t) 1, m2 ≤ fvqd_V0 z t α b y r := by
    intro r hr
    unfold fvqd_V0
    obtain ⟨a0, a1⟩ := fvqd_cl_bd ((r - (1 - t)) / (2 * t - 1))
    obtain ⟨b0, b1⟩ := fvqd_cl_bd ((r - t) / (fvqd_d t α / 2))
    rcases le_total r t with hrt | hrt
    · rw [fvqd_cl_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith) :
        (r - t) / (fvqd_d t α / 2) ≤ 0)]
      have : min z.2 1 ≤ z.2 + (1 - z.2) * fvb_clamp ((r - (1 - t)) / (2 * t - 1)) := by
        rcases le_total z.2 1 with hz | hz
        · rw [min_eq_left hz]; nlinarith
        · rw [min_eq_right hz]; nlinarith
      have := min_le_left (min z.2 1) vs
      linarith
    · rw [fvqd_cl0_late ht1 ht2 hrt]
      have : min 1 vs ≤ 1 + (vs - 1) * fvb_clamp ((r - t) / (fvqd_d t α / 2)) := by
        rcases le_total 1 vs with hz | hz
        · rw [min_eq_left hz]; nlinarith
        · rw [min_eq_right hz]; nlinarith
      have : m2 ≤ min 1 vs := min_le_min (min_le_right _ _) le_rfl
      linarith
  have hV0late : ∀ r, t + d / 2 ≤ r → fvqd_V0 z t α b y r = vs := by
    intro r hr
    unfold fvqd_V0
    rw [fvqd_cl0_late ht1 ht2 (by linarith), fvqd_cl_ge (by rw [le_div_iff₀ (by linarith)]; linarith)]
    ring
  -- (3) the barrier on `[1-t, t]`
  have h3 : ∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α < (X r).1 := by
    intro r hr
    have h1 := (hX r ⟨hr.1, by linarith [hr.2]⟩).1
    have h2 := fvqd_U0_early ht1 ht2 z hr.2
    rw [abs_lt] at h1
    linarith [h1.1]
  -- (4) the box at `t`
  have hU0t : fvqd_U0 z t t = 1 := by rw [hU0l t le_rfl ht2.le]; simp
  have hV0t : fvqd_V0 z t α b y t = 1 := by
    unfold fvqd_V0
    rw [fvqd_cl0_late ht1 ht2 le_rfl, fvqd_cl_nonpos (by simp)]
    ring
  have hXt := hX t ⟨by linarith, ht2.le⟩
  rw [hU0t, hV0t, abs_lt, abs_lt] at hXt
  have h4 : X t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R :=
    ⟨⟨by linarith [hXt.1.1], by linarith [hXt.1.2]⟩, ⟨by linarith [hXt.2.1], by linarith [hXt.2.2]⟩⟩
  -- (1) the passage
  set r₁ := t + 5 * d / 4
  have hr₁ : r₁ < 1 := by
    have : 5 * d / 4 < L := by
      have : d = L * (1 - Real.sqrt α) / 2 := by simp only [hd, fvqd_d, ← hL]
      rw [this]; nlinarith
    simp only [r₁]; linarith
  have hUr₁ : (X r₁).1 < Real.sqrt α := by
    have h1 := (hX r₁ ⟨by simp only [r₁]; linarith, hr₁.le⟩).1
    rw [hU0l r₁ (by simp only [r₁]; linarith) hr₁.le, abs_lt] at h1
    have : 2 * ((r₁ - t) / L) = 5 / 4 * (1 - Real.sqrt α) := by
      rw [← hdL]; simp only [r₁]; field_simp; ring
    linarith [h1.2]
  have hex : ∃ r, t ≤ r ∧ r < 1 ∧ (X r).1 ≤ Real.sqrt α :=
    ⟨r₁, by simp only [r₁]; linarith, hr₁, hUr₁.le⟩
  have hUt : Real.sqrt α < (X t).1 := by linarith [h3 t ⟨by linarith, le_rfl⟩]
  obtain ⟨htT, hT1, hUT, hbef⟩ := fvqb_T_props hex hUt
  set T := fvq_T α t X
  have hTr₁ : T ≤ r₁ := by
    by_contra hc
    push Not at hc
    have := hbef r₁ (by simp only [r₁]; linarith) hc
    linarith
  have hTlo : t + 3 * d / 4 < T := by
    by_contra hc
    push Not at hc
    have h1 := (hX T ⟨by linarith, hT1.le⟩).1
    rw [hU0l T htT.le hT1.le, abs_lt] at h1
    have : 2 * ((T - t) / L) ≤ 3 / 4 * (1 - Real.sqrt α) := by
      rw [← hdL]
      have e1 : 2 * ((T - t) / L) = 2 * (T - t) / L := by ring
      have e2 : 3 / 4 * (2 * d / L) = (3 / 4 * (2 * d)) / L := by ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith [h1.1]
  -- (2), (5)
  have h2 : ∀ r ∈ Icc (1 - t) T, 0 < (X r).2 := by
    intro r hr
    have hr' : r ∈ Icc (1 - t) 1 := ⟨hr.1, hr.2.trans hT1.le⟩
    have h1 := (hX r hr').2
    have := hV0lo r hr'
    rw [abs_lt] at h1
    linarith [h1.1]
  have hVT := (hX T ⟨by linarith, hT1.le⟩).2
  rw [hV0late T (by linarith), abs_lt] at hVT
  have hvsh1 : vs - h = b / 2 := by simp only [hvs, fvqd_vs, h]; ring
  have hvsh2 : vs + h = y + b / 8 := by simp only [hvs, fvqd_vs, h]; ring
  refine ⟨⟨hex, h2, h3, h4, by linarith [hVT.1]⟩, hT1, by linarith [hVT.2]⟩

end FV
