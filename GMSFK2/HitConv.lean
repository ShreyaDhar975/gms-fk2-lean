import Mathlib

/-!
# Convergence of discrete hitting times

The deterministic core of Lemma `prop-J^H-law`. Let `u` be continuous, with `u < 1` on `[0, τ)`, and
suppose `u` exceeds `1` in every right neighbourhood of `τ` (it "crosses the level immediately").
Let `a m k` be sequences that converge to `u(k/m²)` uniformly on `k ≤ T m²`, for each `T`. Then the
first index `k` with `1 ≤ a m k`, divided by `m²`, converges to `τ`. Also, values of a second
uniformly convergent family at that time converge to `v(τ)`.
-/

open Filter Topology Set
open scoped Classical

noncomputable section

namespace GMS
namespace FK2

/-- The first `k` with `1 ≤ a k` (junk `0`). -/
def hitT (a : ℕ → ℝ) : ℕ := if h : ∃ k, 1 ≤ a k then Nat.find h else 0

lemma hitT_spec {a : ℕ → ℝ} (h : ∃ k, 1 ≤ a k) :
    1 ≤ a (hitT a) ∧ ∀ k < hitT a, a k < 1 := by
  have e : hitT a = Nat.find h := by simp only [hitT]; exact dite_eq_left h
  rw [e]
  exact ⟨Nat.find_spec h, fun k hk => lt_of_not_ge (Nat.find_min h hk)⟩

/-- Uniform approximation of `u(k/m²)` by `a m k` on `k ≤ T m²`. -/
def UnifApprox (a : ℕ → ℕ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ T * (m : ℝ) ^ 2 →
    |a m k - u (k / (m : ℝ) ^ 2)| < ε

/-- **Hitting times converge.** -/
theorem hitT_tendsto {u : ℝ → ℝ} (hu : Continuous u) {τ : ℝ} (hτ : 0 < τ)
    (hbelow : ∀ s, 0 ≤ s → s < τ → u s < 1)
    (hcross : ∀ ε > 0, ∃ s ∈ Ioo τ (τ + ε), 1 < u s)
    {a : ℕ → ℕ → ℝ} (ha : UnifApprox a u) :
    (∀ᶠ m : ℕ in atTop, ∃ k, 1 ≤ a m k) ∧
      Tendsto (fun m : ℕ => (hitT (a m) : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 τ) := by
  -- upper bound: eventually some `k ≤ (τ + ε) m²` has `1 ≤ a m k`
  have hup : ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∃ k : ℕ, 1 ≤ a m k ∧ (k : ℝ) / (m : ℝ) ^ 2 < τ + ε := by
    intro ε hε
    obtain ⟨s, ⟨hs1, hs2⟩, hus⟩ := hcross ε hε
    set δ := (u s - 1) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    obtain ⟨η, hη, hηu⟩ := Metric.continuous_iff.1 hu s δ hδpos
    -- `1/m² < min η (τ + ε − s)` eventually
    have hsmall : ∀ᶠ m : ℕ in atTop, 1 / (m : ℝ) ^ 2 < min η (τ + ε - s) := by
      have ht : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
        have := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ)))
        exact this.congr fun m => by simp [Function.comp]
      exact ht.eventually (gt_mem_nhds (lt_min hη (by linarith)))
    filter_upwards [hsmall, ha (τ + ε) δ hδpos, eventually_gt_atTop 0] with m hm hmA hm0
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    set k := ⌈s * (m : ℝ) ^ 2⌉₊
    have hk1 : s * (m : ℝ) ^ 2 ≤ k := Nat.le_ceil _
    have hs0 : 0 < s := by linarith
    have hk2 : (k : ℝ) < s * (m : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hks1 : s ≤ (k : ℝ) / (m : ℝ) ^ 2 := by rw [le_div_iff₀ hm2]; exact hk1
    have hks2 : (k : ℝ) / (m : ℝ) ^ 2 < s + 1 / (m : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hm2, add_mul, one_div, inv_mul_cancel₀ hm2.ne']; exact hk2
    have hdist : dist ((k : ℝ) / (m : ℝ) ^ 2) s < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left η (τ + ε - s)]
    have hu1 : 1 + δ < u ((k : ℝ) / (m : ℝ) ^ 2) := by
      have := hηu _ hdist
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).1
      rw [hδ] at this ⊢; linarith
    have hkT : (k : ℝ) ≤ (τ + ε) * (m : ℝ) ^ 2 := by
      have : (k : ℝ) / (m : ℝ) ^ 2 < τ + ε := by
        linarith [min_le_right η (τ + ε - s)]
      rw [div_lt_iff₀ hm2] at this; linarith
    have := hmA k hkT
    refine ⟨k, ?_, by linarith [min_le_right η (τ + ε - s)]⟩
    have := (abs_lt.1 this).1
    linarith
  have hex : ∀ᶠ m : ℕ in atTop, ∃ k, 1 ≤ a m k := by
    filter_upwards [hup 1 one_pos] with m hm
    obtain ⟨k, hk, -⟩ := hm
    exact ⟨k, hk⟩
  refine ⟨hex, ?_⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · -- lower bound
    rcases lt_or_ge b 0 with hb0 | hb0
    · filter_upwards with m
      exact lt_of_lt_of_le hb0 (by positivity)
    obtain ⟨x, hx, hxmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_isMaxOn
      (nonempty_Icc.2 hb0) hu.continuousOn
    have hM : u x < 1 := hbelow x hx.1 (lt_of_le_of_lt hx.2 hb)
    set δ := 1 - u x
    have hδ : 0 < δ := by simp only [δ]; linarith
    filter_upwards [hex, ha b δ hδ, eventually_gt_atTop 0] with m hm hmA hm0
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have h1 := (hitT_spec hm).1
    rw [lt_div_iff₀ hm2]
    by_contra hc
    push Not at hc
    have := hmA _ (by linarith)
    have hmem : (hitT (a m) : ℝ) / (m : ℝ) ^ 2 ∈ Icc 0 b :=
      ⟨by positivity, by rw [div_le_iff₀ hm2]; linarith⟩
    have hmx : u ((hitT (a m) : ℝ) / (m : ℝ) ^ 2) ≤ u x := hxmax hmem
    have := (abs_lt.1 ‹|a m (hitT (a m)) - u _| < δ›).2
    simp only [δ] at *
    linarith
  · -- upper bound
    filter_upwards [hup (b - τ) (by linarith), eventually_gt_atTop 0] with m hmk hm0
    obtain ⟨k, hk1, hk2⟩ := hmk
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have hle : hitT (a m) ≤ k := by
      by_contra hc
      push Not at hc
      exact absurd hk1 (not_le.2 ((hitT_spec ⟨k, hk1⟩).2 k hc))
    calc (hitT (a m) : ℝ) / (m : ℝ) ^ 2 ≤ (k : ℝ) / (m : ℝ) ^ 2 := by
          gcongr
      _ < b := by linarith

/-- **Values at the hitting time converge.** -/
theorem val_at_hitT {v : ℝ → ℝ} (hv : Continuous v) {τ : ℝ} {b : ℕ → ℕ → ℝ}
    (hb : UnifApprox b v) {J : ℕ → ℕ}
    (hJ : Tendsto (fun m : ℕ => (J m : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 τ)) :
    Tendsto (fun m => b m (J m)) atTop (𝓝 (v τ)) := by
  have hvJ : Tendsto (fun m : ℕ => v ((J m : ℝ) / (m : ℝ) ^ 2)) atTop (𝓝 (v τ)) :=
    (hv.tendsto τ).comp hJ
  rw [Metric.tendsto_atTop] at hvJ ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hvJ (ε / 2) (by linarith)
  have hJb : ∀ᶠ m : ℕ in atTop, (J m : ℝ) / (m : ℝ) ^ 2 < τ + 1 :=
    hJ.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((hJb.and (hb (τ + 1) (ε / 2) (by linarith))).and (eventually_gt_atTop 0))
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  obtain ⟨⟨h1, h2⟩, h0⟩ := hN₂ m (le_of_max_le_right hm)
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h3 := h2 (J m) (by rw [div_lt_iff₀ hm2] at h1; linarith)
  have h4 := hN₁ m (le_of_max_le_left hm)
  rw [Real.dist_eq] at h4 ⊢
  calc |b m (J m) - v τ| ≤ |b m (J m) - v ((J m : ℝ) / (m : ℝ) ^ 2)| +
        |v ((J m : ℝ) / (m : ℝ) ^ 2) - v τ| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h3 h4
    _ = ε := by ring

end FK2
end GMS
