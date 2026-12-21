import FV.Open52B1

/-!
# FV §14–15 (`fvqb_CAT`), part 2: the typed path and the oscillation functional

* `fvqb_P2 N t X`: the rescaled typed-count path `r ↦ N^{-1/2} (H, C)_lin(rN)` (interpolation
  truncated at `m + 1`, so it only depends on `X_{-m-1} ⋯ X_{-1}`).
* `fvqb_wint t f`: `f` frozen outside `[1-t, t]`; tests depending on `(-∞, t]` only see
  `fvqb_wint t f` through `fvq_win (1-t) f` (`fvqb_Phi_win`).
* `fvqb_bp_P2`: the resolution error `‖wint(bp) - wint(P2)‖ ≤ max_{j ≤ m+1} F_j / √N`.
* `fvqb_osc`: the oscillation of a test over a uniform ball; `fvqb_osc_tendsto`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-- The rescaled typed-count path (interpolation truncated at `m + 1`). -/
def fvqb_P2 (N : ℕ) (t : ℝ) (X : Seq) : PathL :=
  ⟨fun r => (Real.sqrt N)⁻¹ • ∑ k ∈ Finset.range (fvf_m N t + 1),
      fvb_clamp ((N : ℝ) * r - k) • (fvqb_T X (k + 1) - fvqb_T X k), by
    unfold fvb_clamp; fun_prop⟩

/-- `f` frozen outside `[1-t, t]`. -/
def fvqb_wint (t : ℝ) (f : PathL) : PathL := ⟨fun r => f (max (1 - t) (min r t)), by fun_prop⟩

@[simp] lemma fvqb_wint_apply (t : ℝ) (f : PathL) (r : ℝ) :
    fvqb_wint t f r = f (max (1 - t) (min r t)) := rfl

lemma fvqb_Phi_win {Φ : PathL → ℝ} {t : ℝ}
    (hdep : ∀ f f' : PathL, (∀ r ≤ t, f r = f' r) → Φ f = Φ f') (ht : t ≤ 1) (f : PathL) :
    Φ (fvq_win (1 - t) f) = Φ (fvqb_wint t f) := by
  apply hdep
  intro r hr
  simp only [fvq_win, fvqb_wint_apply, ContinuousMap.coe_mk]
  rw [min_eq_left (hr.trans ht), min_eq_left hr]

/-- Norm bound for the interpolation sum. -/
lemma fvqb_interp_norm {E : ℕ → ℝ × ℝ} (hE : E 0 = 0) {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hxn : x < n) {M : ℝ} (hM : ∀ j ≤ n, ‖E j‖ ≤ M) :
    ‖∑ k ∈ Finset.range n, fvb_clamp (x - k) • (E (k + 1) - E k)‖ ≤ M := by
  rw [fvb_sum_formula E hE hx n]
  have hfl : ⌊x⌋₊ < n := (Nat.floor_lt hx).2 hxn
  rw [min_eq_left hfl.le, if_pos hfl]
  set c := fvb_clamp (x - ⌊x⌋₊)
  have hc0 := fvb_clamp_nonneg (x - ⌊x⌋₊)
  have hc1 := fvb_clamp_le_one (x - ⌊x⌋₊)
  have e : E ⌊x⌋₊ + c • (E (⌊x⌋₊ + 1) - E ⌊x⌋₊) = (1 - c) • E ⌊x⌋₊ + c • E (⌊x⌋₊ + 1) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  calc ‖(1 - c) • E ⌊x⌋₊ + c • E (⌊x⌋₊ + 1)‖
      ≤ ‖(1 - c) • E ⌊x⌋₊‖ + ‖c • E (⌊x⌋₊ + 1)‖ := norm_add_le _ _
    _ = (1 - c) * ‖E ⌊x⌋₊‖ + c * ‖E (⌊x⌋₊ + 1)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hc0]
    _ ≤ (1 - c) * M + c * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hM _ hfl.le) (by linarith))
          (mul_le_mul_of_nonneg_left (hM _ hfl) hc0)
    _ = M := by ring

lemma fvqb_sum_trunc {N m : ℕ} (hmN : m + 1 ≤ N) {x : ℝ} (hx : x < m + 1) (v : ℕ → ℝ × ℝ) :
    ∑ k ∈ Finset.range N, fvb_clamp (x - k) • v k =
      ∑ k ∈ Finset.range (m + 1), fvb_clamp (x - k) • v k := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hmN)
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  have : x - k ≤ 0 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at this; linarith
  rw [fvb_clamp_of_le_zero this, zero_smul]

/-- **Resolution error**: on a burger-free window through `m+1`, the frozen backwards path and the
frozen typed path are within `max F / √N`. -/
lemma fvqb_bp_P2 {N : ℕ} {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1)
    (hmN : fvf_m N t + 1 ≤ N) {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (hJ : ∀ j ≤ fvf_m N t + 1, (fvf_W X j).burgers = []) {M : ℝ}
    (hF : ∀ j ≤ fvf_m N t + 1, (fvf_F X j : ℝ) ≤ M) (r : ℝ) :
    dist (fvqb_wint t (fvq_bp N X) r) (fvqb_wint t (fvqb_P2 N t X) r) ≤
      M / Real.sqrt N := by
  set r' := max (1 - t) (min r t)
  have hr0 : 0 ≤ r' := le_trans (by linarith) (le_max_left _ _)
  have hrt : r' ≤ t := max_le (by linarith) (min_le_right _ _)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hx0 : 0 ≤ (N : ℝ) * r' := mul_nonneg hN0 hr0
  have hxm : (N : ℝ) * r' < (fvf_m N t : ℝ) + 1 := by
    have h1 : (N : ℝ) * r' ≤ t * N := by nlinarith
    have h2 := Nat.lt_floor_add_one (t * (N : ℝ))
    unfold fvf_m; linarith
  set E : ℕ → ℝ × ℝ := fun j => fvb_D X j + fvqb_T X j with hEdef
  have hE0 : E 0 = 0 := by simp [hEdef, fvb_D_zero, fvqb_T_zero]
  have hEM : ∀ j ≤ fvf_m N t + 1, ‖E j‖ ≤ M := fun j hj =>
    (fvqb_DT_norm hX j (hJ j hj)).trans (hF j hj)
  simp only [fvqb_wint_apply, fvq_bp, fvqb_P2, ContinuousMap.coe_mk]
  rw [fvqb_sum_trunc hmN (by exact_mod_cast hxm), dist_eq_norm]
  have key : -((Real.sqrt N)⁻¹ • ∑ k ∈ Finset.range (fvf_m N t + 1),
        fvb_clamp ((N : ℝ) * r' - k) • (fvb_D X (k + 1) - fvb_D X k)) -
      (Real.sqrt N)⁻¹ • ∑ k ∈ Finset.range (fvf_m N t + 1),
        fvb_clamp ((N : ℝ) * r' - k) • (fvqb_T X (k + 1) - fvqb_T X k) =
      -((Real.sqrt N)⁻¹ • ∑ k ∈ Finset.range (fvf_m N t + 1),
        fvb_clamp ((N : ℝ) * r' - k) • (E (k + 1) - E k)) := by
    have hk : ∀ k ∈ Finset.range (fvf_m N t + 1), fvb_clamp ((N : ℝ) * r' - k) • (E (k + 1) - E k) =
        fvb_clamp ((N : ℝ) * r' - k) • (fvb_D X (k + 1) - fvb_D X k) +
          fvb_clamp ((N : ℝ) * r' - k) • (fvqb_T X (k + 1) - fvqb_T X k) := by
      intro k _
      rw [← smul_add]; congr 1; simp only [hEdef]; abel
    rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, smul_add]
    abel
  rw [key, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
    div_eq_inv_mul]
  gcongr
  exact fvqb_interp_norm hE0 hx0 (by exact_mod_cast hxm) hEM

/-! ## Oscillation -/

/-- The oscillation of `Φ` over the uniform `δ`-ball around `h`. -/
def fvqb_osc (Φ : PathL → ℝ) (δ : ℝ) (h : PathL) : ℝ :=
  sSup ((fun g => |Φ g - Φ h|) '' {g : PathL | ∀ r, dist (g r) (h r) ≤ δ})

lemma fvqb_osc_bdd {Φ : PathL → ℝ} {C : ℝ} (hC : ∀ f, |Φ f| ≤ C) (δ : ℝ) (h : PathL) :
    BddAbove ((fun g => |Φ g - Φ h|) '' {g : PathL | ∀ r, dist (g r) (h r) ≤ δ}) := by
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨g, -, rfl⟩
  have h1 := hC g; have h2 := hC h
  rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma fvqb_osc_ge {Φ : PathL → ℝ} {C : ℝ} (hC : ∀ f, |Φ f| ≤ C) {δ : ℝ} {h g : PathL}
    (hg : ∀ r, dist (g r) (h r) ≤ δ) : |Φ g - Φ h| ≤ fvqb_osc Φ δ h :=
  le_csSup (fvqb_osc_bdd hC δ h) ⟨g, hg, rfl⟩

lemma fvqb_osc_nonneg {Φ : PathL → ℝ} {C : ℝ} (hC : ∀ f, |Φ f| ≤ C) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : PathL) : 0 ≤ fvqb_osc Φ δ h := by
  have := fvqb_osc_ge hC (δ := δ) (h := h) (g := h) (fun r => by simp [hδ])
  simpa using this

lemma fvqb_osc_le {Φ : PathL → ℝ} {C : ℝ} (hC : ∀ f, |Φ f| ≤ C) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : PathL) : fvqb_osc Φ δ h ≤ 2 * C := by
  refine csSup_le ⟨_, h, (fun r => by simp [hδ]), rfl⟩ ?_
  rintro _ ⟨g, -, rfl⟩
  have h1 := hC g; have h2 := hC h
  rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Uniform convergence implies convergence in `PathL`. -/
lemma fvqb_tendsto_of_unif {g : ℕ → PathL} {g₀ : PathL}
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∀ r, dist (g k r) (g₀ r) < ε) : Tendsto g atTop (𝓝 g₀) := by
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  apply TendstoUniformly.tendstoLocallyUniformly
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h ε hε] with k hk r
  rw [dist_comm]; exact hk r

lemma fvqb_osc_tendsto {Θ : Type} [TopologicalSpace Θ] {Φ : Θ → PathL → ℝ}
    (hΦ : Continuous (fun q : Θ × PathL => Φ q.1 q.2)) {C : ℝ} (hC : ∀ θ f, |Φ θ f| ≤ C)
    {θ : ℕ → Θ} {θ₀ : Θ} (hθ : Tendsto θ atTop (𝓝 θ₀)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ k, 0 ≤ δ k) {h : ℕ → PathL} {h₀ : PathL}
    (hh : ∀ ε > 0, ∀ᶠ k in atTop, ∀ r, dist (h k r) (h₀ r) < ε) :
    Tendsto (fun k => fvqb_osc (Φ (θ k)) (δ k) (h k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- near-maximizers
  have hex : ∀ k, ∃ g : PathL, (∀ r, dist (g r) (h k r) ≤ δ k) ∧
      fvqb_osc (Φ (θ k)) (δ k) (h k) - ε / 2 < |Φ (θ k) g - Φ (θ k) (h k)| := by
    intro k
    obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
      (⟨_, h k, (fun r => by simp [hδ0 k]), rfl⟩ :
        ((fun g => |Φ (θ k) g - Φ (θ k) (h k)|) ''
          {g : PathL | ∀ r, dist (g r) (h k r) ≤ δ k}).Nonempty)
      (show fvqb_osc (Φ (θ k)) (δ k) (h k) - ε / 2 < fvqb_osc (Φ (θ k)) (δ k) (h k) by linarith)
    exact ⟨g, hg, hlt⟩
  choose g hg1 hg2 using hex
  have hgt : Tendsto g atTop (𝓝 h₀) := by
    apply fvqb_tendsto_of_unif
    intro η hη
    filter_upwards [hh (η / 2) (by linarith),
      (hδ.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2)))] with k hk hdk r
    calc dist (g k r) (h₀ r) ≤ dist (g k r) (h k r) + dist (h k r) (h₀ r) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := by linarith [hg1 k r, hk r]
      _ = η := by ring
  have hht : Tendsto h atTop (𝓝 h₀) := fvqb_tendsto_of_unif hh
  have h1 : Tendsto (fun k => Φ (θ k) (g k)) atTop (𝓝 (Φ θ₀ h₀)) :=
    (hΦ.tendsto (θ₀, h₀)).comp (hθ.prodMk_nhds hgt)
  have h2 : Tendsto (fun k => Φ (θ k) (h k)) atTop (𝓝 (Φ θ₀ h₀)) :=
    (hΦ.tendsto (θ₀, h₀)).comp (hθ.prodMk_nhds hht)
  have h3 := (h1.sub h2)
  rw [sub_self, Metric.tendsto_atTop] at h3
  obtain ⟨K, hK⟩ := h3 (ε / 2) (by linarith)
  refine ⟨K, fun k hk => ?_⟩
  have := hK k hk
  rw [Real.dist_eq, sub_zero] at this
  have hnn := fvqb_osc_nonneg (hC (θ k)) (hδ0 k) (h k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [hg2 k]

end FV
