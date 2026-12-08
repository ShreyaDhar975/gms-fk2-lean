import FV.BulkWeightComb
import FV.RenewalMax

/-!
# FV §14, eq. `bulk-local-weight`: real-analysis inputs

* `fvf_w_Reg G a1 a2 S V`: boundedness and uniform continuity of `(a,s,v) ↦ G a (s,v)` on the box
  `[a1,a2] × (0,S] × [-V,V]` (used as an explicit hypothesis for `G = fvb_gcut`).
* `fvf_w_approx`: the perturbation estimate `λ³ y ≈ c³ G(bc/8, (uc², wc))`.
* `fvf_w_lam`: `√N / (⌊√(αN)⌋ + F + 1) → 1/√α` uniformly in `F ≤ 2N^ν` (`ν < 1/2`).
* `fvf_w_beta`: `⌊b√N/8⌋ / √N → b/8`.
* `fvf_w_gcut_van`: `g_a(s,v) = 0` for `s > 0`, `v > a` (since `V(s) = v` under `Q_{s,v}`).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- Bounded and uniformly continuous on `[a1,a2] × (0,S] × [-V,V]`. -/
def fvf_w_Reg (G : ℝ → ℝ × ℝ → ℝ) (a1 a2 S V : ℝ) : Prop :=
  (∃ M, ∀ a ∈ Icc a1 a2, ∀ s ∈ Ioc 0 S, ∀ v ∈ Icc (-V) V, |G a (s, v)| ≤ M) ∧
  ∀ ε > 0, ∃ δ > 0, ∀ a ∈ Icc a1 a2, ∀ a' ∈ Icc a1 a2, ∀ s ∈ Ioc 0 S, ∀ s' ∈ Ioc 0 S,
    ∀ v ∈ Icc (-V) V, ∀ v' ∈ Icc (-V) V, |a - a'| < δ → |s - s'| < δ → |v - v'| < δ →
      |G a (s, v) - G a' (s', v')| < ε

set_option maxHeartbeats 800000 in
lemma fvf_w_approx {G : ℝ → ℝ × ℝ → ℝ} {c b D : ℝ} (hc : 0 < c) (hb : 0 < b) (hD : 0 ≤ D)
    (hreg : fvf_w_Reg G (b * c / 16) (b * c / 4) (2 * c ^ 2) (2 * D * c)) :
    ∀ ε > 0, ∃ η > 0, ∀ l β y u w : ℝ, |l - c| < η → |β - b / 8| < η → 0 < u → u ≤ 1 →
      |w| ≤ D → |y - G (β * l) (u * l ^ 2, w * l)| < η →
        |l ^ 3 * y - c ^ 3 * G (b * c / 8) (u * c ^ 2, w * c)| < ε := by
  intro ε hε
  obtain ⟨⟨M, hM⟩, hU⟩ := hreg
  have hc3 : 0 < c ^ 3 := by positivity
  obtain ⟨δ, hδ, hδU⟩ := hU (ε / (3 * (c ^ 3 + 1))) (by positivity)
  have hM0 : 0 ≤ M := by
    have := hM (b * c / 8) ⟨by nlinarith, by nlinarith⟩ (c ^ 2) ⟨by positivity, by nlinarith⟩ 0
      ⟨by nlinarith, by nlinarith⟩
    exact (abs_nonneg _).trans this
  set η := min (min (c / 4) (min δ (b * c / 16) / (2 * c + b / 8 + 1)))
    (min (min (δ / (3 * c + 1)) (δ / (D + 1)))
      (min (ε / (3 * (4 * c ^ 2) * (M + 1))) (ε / (6 * (c ^ 3 + 1))))) with hη
  have hη0 : 0 < η := by
    simp only [hη, lt_min_iff]
    refine ⟨⟨by positivity, div_pos (lt_min hδ (by positivity)) (by positivity)⟩,
      ⟨⟨by positivity, by positivity⟩, ⟨by positivity, by positivity⟩⟩⟩
  have e1 : η ≤ c / 4 := by simp only [hη]; exact (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η ≤ min δ (b * c / 16) / (2 * c + b / 8 + 1) := by
    simp only [hη]; exact (min_le_left _ _).trans (min_le_right _ _)
  have e3 : η ≤ δ / (3 * c + 1) := by
    simp only [hη]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e4 : η ≤ δ / (D + 1) := by
    simp only [hη]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e5 : η ≤ ε / (3 * (4 * c ^ 2) * (M + 1)) := by
    simp only [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e6 : η ≤ ε / (6 * (c ^ 3 + 1)) := by
    simp only [hη]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value η
  clear hη
  refine ⟨η, hη0, ?_⟩
  intro l β y u w hl₀ hβ hu0 hu1 hw hy
  have hl := abs_lt.1 hl₀
  rw [abs_lt] at hβ
  have hl1 : 3 * c / 4 < l := by linarith
  have hl2 : l < 5 * c / 4 := by linarith
  have hl0 : 0 < l := by linarith
  have hwD := abs_le.1 hw
  -- the `a` argument
  have hmd : min δ (b * c / 16) ≤ δ := min_le_left _ _
  have hmb : min δ (b * c / 16) ≤ b * c / 16 := min_le_right _ _
  have e2' : η * (2 * c + b / 8 + 1) ≤ min δ (b * c / 16) := by
    rwa [le_div_iff₀ (by positivity)] at e2
  have ha : |β * l - b * c / 8| < min δ (b * c / 16) := by
    have : β * l - b * c / 8 = (β - b / 8) * l + b / 8 * (l - c) := by ring
    rw [this, abs_lt]
    constructor <;> nlinarith
  have ha' := abs_lt.1 ha
  have hA1 : β * l ∈ Icc (b * c / 16) (b * c / 4) := ⟨by linarith, by linarith⟩
  have hA0 : b * c / 8 ∈ Icc (b * c / 16) (b * c / 4) := ⟨by nlinarith, by nlinarith⟩
  -- the `s` argument
  have e3' : η * (3 * c + 1) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at e3
  have hs : |u * l ^ 2 - u * c ^ 2| < δ := by
    have : u * l ^ 2 - u * c ^ 2 = u * ((l - c) * (l + c)) := by ring
    rw [this]
    calc |u * ((l - c) * (l + c))| = u * (|l - c| * (l + c)) := by
          rw [abs_mul, abs_mul, abs_of_pos hu0, abs_of_pos (by linarith : 0 < l + c)]
      _ ≤ 1 * (|l - c| * (3 * c)) := by
          gcongr
          linarith
      _ < δ := by nlinarith [abs_nonneg (l - c)]
  have hS1 : u * l ^ 2 ∈ Ioc 0 (2 * c ^ 2) := ⟨by positivity, by nlinarith⟩
  have hS0 : u * c ^ 2 ∈ Ioc 0 (2 * c ^ 2) := ⟨by positivity, by nlinarith⟩
  -- the `v` argument
  have e4' : η * (D + 1) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at e4
  have hv : |w * l - w * c| < δ := by
    have : w * l - w * c = w * (l - c) := by ring
    rw [this, abs_lt]
    constructor <;> nlinarith
  have hV1 : w * l ∈ Icc (-(2 * D * c)) (2 * D * c) := ⟨by nlinarith, by nlinarith⟩
  have hV0 : w * c ∈ Icc (-(2 * D * c)) (2 * D * c) := ⟨by nlinarith, by nlinarith⟩
  have hG := hδU _ hA1 _ hA0 _ hS1 _ hS0 _ hV1 _ hV0 (ha.trans_le hmd) hs hv
  have hG1 := hM _ hA1 _ hS1 _ hV1
  have hl3 : l ^ 3 ≤ 2 * c ^ 3 := by nlinarith [pow_le_pow_left₀ hl0.le hl2.le 3]
  have hl3' : |l ^ 3 - c ^ 3| ≤ η * (4 * c ^ 2) := by
    have : l ^ 3 - c ^ 3 = (l - c) * (l ^ 2 + l * c + c ^ 2) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < l ^ 2 + l * c + c ^ 2)]
    have : l ^ 2 + l * c + c ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    exact mul_le_mul hl₀.le this (by positivity) hη0.le
  have e5' : η * (3 * (4 * c ^ 2) * (M + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at e5
  have e6' : η * (6 * (c ^ 3 + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at e6
  have t1 : |l ^ 3 * (y - G (β * l) (u * l ^ 2, w * l))| ≤ 2 * c ^ 3 * η := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < l ^ 3)]
    exact mul_le_mul hl3 hy.le (abs_nonneg _) (by positivity)
  have t2 : |(l ^ 3 - c ^ 3) * G (β * l) (u * l ^ 2, w * l)| ≤ η * (4 * c ^ 2) * M := by
    rw [abs_mul]; exact mul_le_mul hl3' hG1 (abs_nonneg _) (by positivity)
  have t3 : |c ^ 3 * (G (β * l) (u * l ^ 2, w * l) - G (b * c / 8) (u * c ^ 2, w * c))| ≤
      c ^ 3 * (ε / (3 * (c ^ 3 + 1))) := by
    rw [abs_mul, abs_of_pos hc3]; exact mul_le_mul_of_nonneg_left hG.le hc3.le
  have t3' : c ^ 3 * (ε / (3 * (c ^ 3 + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsplit : l ^ 3 * y - c ^ 3 * G (b * c / 8) (u * c ^ 2, w * c) =
      l ^ 3 * (y - G (β * l) (u * l ^ 2, w * l)) + (l ^ 3 - c ^ 3) * G (β * l) (u * l ^ 2, w * l) +
        c ^ 3 * (G (β * l) (u * l ^ 2, w * l) - G (b * c / 8) (u * c ^ 2, w * c)) := by ring
  rw [hsplit]
  refine (abs_add_three _ _ _).trans_lt ?_
  nlinarith

lemma fvf_w_rpow_tend {y : ℝ} (hy : 0 < y) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-y)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop

lemma fvf_w_sqrt_eq (N : ℕ) : Real.sqrt N = (N : ℝ) ^ (1 / 2 : ℝ) :=
  Real.sqrt_eq_rpow _

/-- `√N / (⌊√(αN)⌋ + F + 1) → 1/√α`, uniformly in `F ≤ 2N^ν`. -/
lemma fvf_w_lam {α ν : ℝ} (hα : 0 < α) (hν : ν < 1 / 2) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ F : ℕ, (F : ℝ) ≤ 2 * (N : ℝ) ^ ν →
      |Real.sqrt N / ((fvf_k N α + F + 1 : ℕ) : ℝ) - (Real.sqrt α)⁻¹| < η := by
  intro η hη
  set q := Real.sqrt α with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hα
  obtain ⟨θ, hθ, hθc⟩ := Metric.continuousAt_iff.1 (continuousAt_inv₀ hq0.ne') η hη
  have hT : Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ (-(1 / 2 - ν)) + (N : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have := ((fvf_w_rpow_tend (y := 1 / 2 - ν) (by linarith)).const_mul 2).add
      (fvf_w_rpow_tend (y := 1 / 2) (by norm_num))
    simpa using this
  filter_upwards [hT.eventually (gt_mem_nhds hθ), eventually_ge_atTop 1] with N hN hN1 F hF
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hk : Real.sqrt (α * N) = q * Real.sqrt N := Real.sqrt_mul hα.le _
  have hk1 : (fvf_k N α : ℝ) ≤ q * Real.sqrt N := by
    rw [← hk]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hk2 : q * Real.sqrt N < fvf_k N α + 1 := by rw [← hk]; exact Nat.lt_floor_add_one _
  have he : (2 * (N : ℝ) ^ ν + 1) / Real.sqrt N =
      2 * (N : ℝ) ^ (-(1 / 2 - ν)) + (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show -(1 / 2 - ν) = ν - 1 / 2 by ring, Real.rpow_sub hNpos, Real.rpow_neg hNpos.le,
      fvf_w_sqrt_eq]
    field_simp
  set o : ℝ := ((fvf_k N α + F + 1 : ℕ) : ℝ) with ho
  have ho' : o = fvf_k N α + F + 1 := by rw [ho]; push_cast; ring
  have h1 : q < o / Real.sqrt N := by
    rw [lt_div_iff₀ hsN]; rw [ho']; have : (0 : ℝ) ≤ F := Nat.cast_nonneg _; linarith
  have h2 : o / Real.sqrt N ≤ q + (2 * (N : ℝ) ^ ν + 1) / Real.sqrt N := by
    rw [div_le_iff₀ hsN, add_mul, div_mul_cancel₀ _ hsN.ne', ho']; linarith
  have hd : dist (o / Real.sqrt N) q < θ := by
    rw [Real.dist_eq, abs_lt]; rw [he] at h2; constructor <;> linarith
  have := hθc hd
  rw [Real.dist_eq, inv_div] at this
  exact this

/-- `⌊b√N/8⌋ / √N → b/8`. -/
lemma fvf_w_beta {b : ℝ} (hb : 0 < b) :
    ∀ η > 0, ∀ᶠ N : ℕ in atTop, |(fvf_B N b : ℝ) / Real.sqrt N - b / 8| < η := by
  intro η hη
  filter_upwards [(fvf_w_rpow_tend (y := 1 / 2) (by norm_num)).eventually (gt_mem_nhds hη),
    eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  rw [Real.rpow_neg hNpos.le, ← fvf_w_sqrt_eq] at hN
  have h1 : (fvf_B N b : ℝ) ≤ b * Real.sqrt N / 8 := Nat.floor_le (by positivity)
  have h2 : b * Real.sqrt N / 8 < fvf_B N b + 1 := Nat.lt_floor_add_one _
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hsN]
    have : η * Real.sqrt N > 1 := by
      have := mul_lt_mul_of_pos_right hN hsN
      rwa [inv_mul_cancel₀ hsN.ne'] at this
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hsN]; nlinarith

/-- `g_a(s,v) = 0` for `s > 0`, `v > a`: under `Q_{s,v}`, `V(s) = v`, so `max V ≥ v > a`
(on continuous paths, i.e. a.s.). -/
lemma fvf_w_gcut_van {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ} (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval)
    {a s v : ℝ} (hs : 0 < s) (hav : a < v) : fvb_gcut p P₂ W a (s, v) = 0 := by
  unfold fvb_gcut
  simp only [hs, ↓reduceIte]
  have h0 : P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ a} = 0 := by
    have hae := fvb_ae_good hW
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro ω hω hg
    simp only [Set.mem_ofPred_eq] at hω hg
    have := fvm_le_maxV (fvb_Q_cont p hg hs.ne' v) (u := s) ⟨hs.le, le_rfl⟩
    have hv : (fvb_Q p W s v ω s).2 = v := by
      simp [fvb_Q, fvb_R, fvb_br, fvb_cl, hs.le, hs.ne']
    linarith
  simp [h0]


end FV
