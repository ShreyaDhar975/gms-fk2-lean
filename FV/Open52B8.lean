import FV.Open52B7

/-!
# FV §14–15 (`fvqb_CAT`), part 8: deterministic tools for the convergence of the weight

`fvqb_DH`: the hypotheses on a sequence of words `X n` (lengths `N n → ∞`) and a limit path `f`:
no `F` in `Y`, uniform approximation `N^{-1/2}(-D_j) ≈ f(j/N)` on `j₀ ≤ j ≤ N`, the flexible budget
`F_j ≤ N^ν` (`j ≤ N`), no burger through the prefix, and `f` frozen before `1 - t`.
* `fvqb_DH.hTU`: the typed counts `N^{-1/2}(H_j, C_j)` approximate `f` uniformly before `J`;
* `fvqb_J_gt`: if `-D` stays nonnegative after the prefix, there is no burger;
* `fvqb_K_tendsto`: continuity of the kernel `K_{α,b}` (regularity and vanishing of `G`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-- The hypotheses of the deterministic convergence of the weight. -/
structure fvqb_DH (t ν : ℝ) (f : PathL) (N : ℕ → ℕ) (X : ℕ → Seq) : Prop where
  hN : Tendsto N atTop atTop
  hX : ∀ n k, Y (X n) k ≠ .flex
  hD : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, fvq_j0 (N n) t ≤ j → j ≤ N n →
    ‖(Real.sqrt (N n))⁻¹ • (-fvb_D (X n) j) - f (j / N n)‖ ≤ δ
  hF : ∀ n, ∀ j ≤ N n, (fvf_F (X n) j : ℝ) ≤ (N n : ℝ) ^ ν
  hJ0 : ∀ n, (fvq_j0 (N n) t : ℕ∞) < fvf_J (X n)
  hpre : ∀ r ≤ 1 - t, f r = f (1 - t)

lemma fvqb_burgers_nil {X : Seq} {j : ℕ} (h : (j : ℕ∞) < fvf_J X) :
    (fvf_W X j).burgers = [] := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [fvf_W_zero, Reduced.empty]
  · exact (fvf_J_lt_iff X j).1 h j hj le_rfl

lemma fvqb_nu_small {ν : ℝ} (hν : ν < 1 / 2) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ ν / Real.sqrt N) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := 1 / 2 - ν) (by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp, Real.sqrt_eq_rpow]
  rw [← Real.rpow_sub hN0]; congr 1; ring

lemma fvqb_unif (f : PathL) :
    ∀ δ > 0, ∃ η > 0, ∀ r ∈ Icc (-1 : ℝ) 2, ∀ r' ∈ Icc (-1 : ℝ) 2, |r - r'| ≤ η →
      ‖f r - f r'‖ ≤ δ := by
  intro δ hδ
  have hUC := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨η, hη, h⟩ := hUC δ hδ
  refine ⟨η / 2, by positivity, fun r hr r' hr' hrr => ?_⟩
  have := h r hr r' hr' (by rw [Real.dist_eq]; linarith)
  rw [dist_eq_norm] at this; exact this.le

lemma fvqb_DH.hT {t ν : ℝ} {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq} (h : fvqb_DH t ν f N X)
    (hν : ν < 1 / 2) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, fvq_j0 (N n) t ≤ j → j ≤ N n → (j : ℕ∞) < fvf_J (X n) →
      ‖(Real.sqrt (N n))⁻¹ • fvqb_T (X n) j - f (j / N n)‖ ≤ δ := by
  intro δ hδ
  have hs := (fvqb_nu_small hν).comp h.hN
  filter_upwards [h.hD (δ / 2) (by linarith), hs.eventually (ge_mem_nhds (by linarith : (0:ℝ) < δ / 2)),
    h.hN.eventually (eventually_ge_atTop 1)] with n hD hsn hN1 j hj0 hjN hjJ
  have hN0 : (0 : ℝ) < N n := by exact_mod_cast hN1
  have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hN0
  have hDT := fvqb_DT_norm (h.hX n) j (fvqb_burgers_nil hjJ)
  have e : (Real.sqrt (N n))⁻¹ • fvqb_T (X n) j - f (j / N n) =
      ((Real.sqrt (N n))⁻¹ • (-fvb_D (X n) j) - f (j / N n)) +
        (Real.sqrt (N n))⁻¹ • (fvb_D (X n) j + fvqb_T (X n) j) := by
    rw [smul_add, smul_neg]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(Real.sqrt (N n))⁻¹ • (fvb_D (X n) j + fvqb_T (X n) j)‖ ≤ δ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsq)]
    calc (Real.sqrt (N n))⁻¹ * ‖fvb_D (X n) j + fvqb_T (X n) j‖
        ≤ (Real.sqrt (N n))⁻¹ * (N n : ℝ) ^ ν :=
          mul_le_mul_of_nonneg_left (hDT.trans (h.hF n j hjN)) (inv_pos.2 hsq).le
      _ = (N n : ℝ) ^ ν / Real.sqrt (N n) := by rw [div_eq_inv_mul]
      _ ≤ δ / 2 := hsn
  have h1 := hD j hj0 hjN
  linarith

lemma fvqb_jN_mem {N j : ℕ} (hjN : j ≤ N) : (j : ℝ) / N ∈ Icc (-1 : ℝ) 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ (j : ℝ) / N := by positivity
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ hN0]; have : (j : ℝ) ≤ N := by exact_mod_cast hjN
  linarith

/-- Uniform version of `hT`, with the time `j/N` replaced by any nearby `r`. -/
lemma fvqb_DH.hTU {t ν : ℝ} {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq} (h : fvqb_DH t ν f N X)
    (hν : ν < 1 / 2) :
    ∀ δ > 0, ∃ η > 0, ∀ᶠ n in atTop, ∀ j, fvq_j0 (N n) t ≤ j → j ≤ N n →
      (j : ℕ∞) < fvf_J (X n) → ∀ r ∈ Icc (-1 : ℝ) 2, |(j : ℝ) / N n - r| ≤ η →
      ‖(Real.sqrt (N n))⁻¹ • fvqb_T (X n) j - f r‖ ≤ δ := by
  intro δ hδ
  obtain ⟨η, hη, hU⟩ := fvqb_unif f (δ / 2) (by linarith)
  refine ⟨η, hη, ?_⟩
  filter_upwards [h.hT hν (δ / 2) (by linarith)] with n hn j hj0 hjN hjJ r hr hjr
  have h1 := hn j hj0 hjN hjJ
  have h2 := hU _ (fvqb_jN_mem hjN) r hr hjr
  calc ‖(Real.sqrt (N n))⁻¹ • fvqb_T (X n) j - f r‖
      = ‖((Real.sqrt (N n))⁻¹ • fvqb_T (X n) j - f (j / N n)) + (f (j / N n) - f r)‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
    _ = δ := by ring

lemma fvqb_T_fst (c : ℝ) (X : Seq) (j : ℕ) : (c • fvqb_T X j).1 = c * fvf_H X j := rfl
lemma fvqb_T_snd (c : ℝ) (X : Seq) (j : ℕ) : (c • fvqb_T X j).2 = c * fvf_C X j := rfl

lemma fvqb_fst_le {a b : ℝ × ℝ} {δ : ℝ} (h : ‖a - b‖ ≤ δ) : |a.1 - b.1| ≤ δ :=
  (le_of_eq (Real.norm_eq_abs _).symm).trans ((norm_fst_le (a - b)).trans h)
lemma fvqb_snd_le {a b : ℝ × ℝ} {δ : ℝ} (h : ‖a - b‖ ≤ δ) : |a.2 - b.2| ≤ δ :=
  (le_of_eq (Real.norm_eq_abs _).symm).trans ((norm_snd_le (a - b)).trans h)

/-! ## Burgers -/

lemma fvqb_J_gt {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {j₀ j : ℕ} (h0 : (j₀ : ℕ∞) < fvf_J X)
    (h : ∀ i, j₀ < i → i ≤ j → ∀ b, 0 ≤ -(RW X b i : ℝ)) : (j : ℕ∞) < fvf_J X := by
  by_contra hc
  push_neg at hc
  have hne : fvf_J X ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top j) hc
  obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hn'] at h0 hc
  have h1 : j₀ < n' := by exact_mod_cast h0
  have h2 : n' ≤ j := by exact_mod_cast hc
  obtain ⟨b, hb⟩ := fvqb_RW_at_J hX hn'.symm
  linarith [h n' h1 h2 b]

lemma fvqb_neg_D_crd (X : Seq) (c : ℝ) (b : Burger) (i : ℕ) :
    crd b (c • (-fvb_D X i)) = c * (-(RW X b i : ℝ)) := by
  cases b <;> simp [crd, fvb_D]

/-- If `f` stays at distance `≥ c` from the axes on `[1-t, s]`, then eventually there is no
burger through `sN`. -/
lemma fvqb_DH.J_gt {t ν : ℝ} {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq} (h : fvqb_DH t ν f N X)
    {s c : ℝ} (hc : 0 < c) (hs : 1 - t ≤ s)
    (hf : ∀ r ∈ Icc (1 - t) s, c ≤ (f r).1 ∧ c ≤ (f r).2) :
    ∀ᶠ n in atTop, ∀ j ≤ N n, (j : ℝ) / N n ≤ s → (j : ℕ∞) < fvf_J (X n) := by
  filter_upwards [h.hD (c / 2) (by linarith), h.hN.eventually (eventually_ge_atTop 1)]
    with n hD hN1 j hjN hjs
  have hN0 : (0 : ℝ) < N n := by exact_mod_cast hN1
  have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hN0
  refine fvqb_J_gt (h.hX n) (h.hJ0 n) fun i hi0 hij b => ?_
  have hiN : i ≤ N n := hij.trans hjN
  have hD' := hD i hi0.le hiN
  have his : (i : ℝ) / N n ≤ s := by
    refine le_trans ?_ hjs
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hN0.le
  have hfi : f (i / N n) = f (max (i / N n) (1 - t)) := by
    rcases le_total ((i : ℝ) / N n) (1 - t) with hle | hle
    · rw [max_eq_right hle, h.hpre _ hle]
    · rw [max_eq_left hle]
  have hmem : max ((i : ℝ) / N n) (1 - t) ∈ Icc (1 - t) s := ⟨le_max_right _ _, max_le his hs⟩
  have hcb : c ≤ crd b (f (i / N n)) := by
    rw [hfi]; cases b
    · exact (hf _ hmem).2
    · exact (hf _ hmem).1
  have hb0 := abs_crd_sub b ((Real.sqrt (N n))⁻¹ • (-fvb_D (X n) i)) (f (i / N n))
  rw [dist_eq_norm] at hb0
  have hb := (abs_le.1 (hb0.trans hD')).1
  rw [fvqb_neg_D_crd] at hb
  have : 0 < (Real.sqrt (N n))⁻¹ * (-(RW (X n) b i : ℝ)) := by linarith
  exact (pos_of_mul_pos_right this (inv_pos.2 hsq).le).le

/-! ## `ρ` -/

lemma fvqb_rho_le_of {X : Seq} {N m k j : ℕ} (h : fvf_rhoP X N m k j) : fvf_rho X N m k ≤ j :=
  Nat.find_min' _ h

lemma fvqb_rho_ge_of {X : Seq} {N m k j : ℕ} (h : ∀ i < j, ¬ fvf_rhoP X N m k i) :
    j ≤ fvf_rho X N m k := by
  by_contra hc
  push_neg at hc
  exact h _ hc (Nat.find_spec (fvf_rhoP_ex X N m k))

lemma fvqb_rho_spec {X : Seq} {N m k : ℕ} (hN : fvf_rho X N m k < N)
    (hJ : (fvf_rho X N m k : ℕ∞) < fvf_J X) :
    m ≤ fvf_rho X N m k ∧ fvf_H X (fvf_rho X N m k) ≤ k := by
  rcases Nat.find_spec (fvf_rhoP_ex X N m k) with h | h | h
  · exact absurd h (by unfold fvf_rho at hN; omega)
  · exact h
  · exact absurd (fvqb_burgers_nil hJ) h.2

/-! ## Continuity of the kernel -/

theorem fvqb_K_tendsto {G : ℝ → ℝ × ℝ → ℝ} {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0)
    {ι : Type*} {l : Filter ι} {r d : ι → ℝ} {r₀ d₀ : ℝ} (hr : Tendsto r l (𝓝 r₀))
    (hd : Tendsto d l (𝓝 d₀)) (hr0 : 0 < r₀) (hr1 : r₀ < 2) (hd0 : -(2 * (b + b⁻¹)) < d₀) :
    Tendsto (fun i => fvf_K G α b (r i) (d i)) l (𝓝 (fvf_K G α b r₀ d₀)) := by
  set c := (Real.sqrt α)⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hα)
  have hrpos : ∀ᶠ i in l, 0 < r i := hr.eventually (lt_mem_nhds hr0)
  rcases lt_or_ge (b / 8) d₀ with hd8 | hd8
  · -- vanishing region
    have hK0 : fvf_K G α b r₀ d₀ = 0 := by
      rw [fvf_w_K_eq G hα hr0, hvan _ _ _ (by positivity) (by nlinarith), mul_zero]
    rw [hK0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrpos, hd.eventually (lt_mem_nhds hd8)] with i hi hdi
    rw [fvf_w_K_eq G hα hi, hvan _ _ _ (by positivity) (by nlinarith), mul_zero]
  · obtain ⟨-, hU⟩ := hreg
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδU⟩ := hU (ε / c ^ 3) (by positivity)
    have hbb : b / 8 < 2 * (b + b⁻¹) := by
      have : 0 < b⁻¹ := inv_pos.2 hb
      linarith
    have hr' : Tendsto (fun i => r i * c ^ 2) l (𝓝 (r₀ * c ^ 2)) := hr.mul_const _
    have hd' : Tendsto (fun i => d i * c) l (𝓝 (d₀ * c)) := hd.mul_const _
    filter_upwards [hrpos, hr.eventually (gt_mem_nhds hr1),
      hd.eventually (lt_mem_nhds hd0), hd.eventually (gt_mem_nhds (hd8.trans_lt hbb)),
      Metric.tendsto_nhds.1 hr' δ hδ, Metric.tendsto_nhds.1 hd' δ hδ] with i h1 h2 h3 h4 h5 h6
    rw [fvf_w_K_eq G hα h1, fvf_w_K_eq G hα hr0, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
    have ha : b * c / 8 ∈ Icc (b * c / 16) (b * c / 4) :=
      ⟨by nlinarith [mul_pos hb hc], by nlinarith [mul_pos hb hc]⟩
    have key := hδU _ ha _ ha (r i * c ^ 2) ⟨by positivity, by nlinarith [sq_nonneg c]⟩
      (r₀ * c ^ 2) ⟨by positivity, by nlinarith [sq_nonneg c]⟩
      (d i * c) ⟨by nlinarith, by nlinarith⟩ (d₀ * c) ⟨by nlinarith, by nlinarith⟩
      (by simp [hδ]) (by rw [← Real.dist_eq]; exact h5) (by rw [← Real.dist_eq]; exact h6)
    calc c ^ 3 * |G (b * c / 8) (r i * c ^ 2, d i * c) - G (b * c / 8) (r₀ * c ^ 2, d₀ * c)|
        < c ^ 3 * (ε / c ^ 3) := mul_lt_mul_of_pos_left key (by positivity)
      _ = ε := by field_simp

end FV
