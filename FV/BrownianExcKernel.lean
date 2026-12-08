import FV.BrownianExcPathId

/-!
# FV §2: weak continuity of the killed-bridge kernel (all `j`) and cutoffs

* `fvx_Kp_continuousAt`: for bounded measurable `f` on `W^{j+1}` (polar coordinates), the
  `j+1`-time killed-bridge kernel `(x, y) ↦ ∫ f · bridge(x, y)` is continuous at every point of
  `W × W` (paper l.613–627: weak continuity of `K_{a,c}` in its endpoints; here even
  strong-Feller). Proof: pointwise continuity of the kernel series + Scheffé.
* `fvx_Kc_continuousAt`, `fvx_Kc_bound`, `fvx_Kc_measurable`: the Cartesian kernel `fvx_Kc`.
* `fvx_cut`: continuous compactly supported cutoffs `0 ≤ g_m ≤ 1` with support in an open set
  `U` and `g_m → 1` on `U` (used to let "the compact supports of `g` increase to `D²`").
-/

open Real MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal
noncomputable section
namespace FV

/-- The polar `j+1`-time bridge kernel with fixed bridge times `a < b`. -/
def fvx_Kp (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ) (f : (Fin (j + 1) → ℝ × ℝ) → ℝ)
    (xy : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∫ z, f z * fvx_brj ω τ (xy, (a, b)) z ∂(fvx_pi ω j)

/-- **Weak (indeed strong-Feller) continuity of the killed-bridge kernel, every `j`.** -/
theorem fvx_Kp_continuousAt (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) {f : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) (xy₀ : (ℝ × ℝ) × (ℝ × ℝ)) (h₀ : xy₀ ∈ fva2i_W ω ×ˢ fva2i_W ω) :
    ContinuousAt (fvx_Kp ω τ a b f) xy₀ := by
  obtain ⟨hpos, -⟩ := hCK ω hω1 hω2
  have hτl : τ 0 ≤ τ (Fin.last j) := hτ.monotone (Fin.zero_le _)
  have hev : ∀ᶠ xy in 𝓝 xy₀, xy ∈ fva2i_W ω ×ˢ fva2i_W ω := (fva2i_WW_open ω).mem_nhds h₀
  have hm := hev.mono fun xy hxy =>
    fvx_brj_mass hCK ω hω1 hω2 τ hτ xy.1 xy.2 a b hxy.1 hxy.2 ha hb
  have m₀ := fvx_brj_mass hCK ω hω1 hω2 τ hτ xy₀.1 xy₀.2 a b h₀.1 h₀.2 ha hb
  have hlim : ∀ᵐ z ∂(fvx_pi ω j), Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      fvx_brj ω τ ((xy.1, xy.2), (a, b)) z) (𝓝 xy₀)
      (𝓝 (fvx_brj ω τ ((xy₀.1, xy₀.2), (a, b)) z)) := by
    filter_upwards [fvx_pi_ae ω j] with z hz
    have hd := hpos (b - a) (by linarith) xy₀.1 xy₀.2 h₀.1 h₀.2
    have tx1 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.1.1) (𝓝 xy₀) (𝓝 xy₀.1.1) :=
      continuous_fst.fst.tendsto xy₀
    have tx2 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.1.2) (𝓝 xy₀) (𝓝 xy₀.1.2) :=
      continuous_fst.snd.tendsto xy₀
    have ty1 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.2.1) (𝓝 xy₀) (𝓝 xy₀.2.1) :=
      continuous_snd.fst.tendsto xy₀
    have ty2 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.2.2) (𝓝 xy₀) (𝓝 xy₀.2.2) :=
      continuous_snd.snd.tendsto xy₀
    have c1 := fva2i_qpol_tendsto ω hω1 hω2 (τ 0 - a) (by linarith) h₀.1.1 (hz 0).1 tx1 tx2
      (tendsto_const_nhds (x := (z 0).1)) (tendsto_const_nhds (x := (z 0).2))
    have c2 := fva2i_qpol_tendsto ω hω1 hω2 (b - τ (Fin.last j)) (by linarith)
      (hz (Fin.last j)).1 h₀.2.1 (tendsto_const_nhds (x := (z (Fin.last j)).1))
      (tendsto_const_nhds (x := (z (Fin.last j)).2)) ty1 ty2
    have c3 := fva2i_qpol_tendsto ω hω1 hω2 (b - a) (by linarith) h₀.1.1 h₀.2.1 tx1 tx2 ty1 ty2
    exact ((((c1.mul_const (fva2b_mid ω τ z)).mul c2).div c3 hd.ne').mul_const
      (∏ i, (z i).1))
  have hS := fva2b_scheffe (l := 𝓝 xy₀) (hm.mono fun xy h => h.2.1) (hm.mono fun xy h => h.1)
    (hm.mono fun xy h => by rw [h.2.2, m₀.2.2]) m₀.2.1 hlim
  exact fva2i_tendsto_integral_of_L1 (hm.mono fun xy h => h.2.1) m₀.2.1 hS
    hf.aestronglyMeasurable hC

lemma fvx_Kc_eq (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ)
    (F : (Fin (j + 1) → ℝ × ℝ) → ℝ) (x y : ℝ × ℝ) :
    fvx_Kc ω τ a b F x y =
      fvx_Kp ω τ a b (fun z => F fun i => polarCoord.symm (z i)) (polarCoord x, polarCoord y) :=
  rfl

/-- Continuity of the Cartesian kernel on `W × W`. -/
theorem fvx_Kc_continuousAt (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ z, |F z| ≤ C) (p₀ : (ℝ × ℝ) × (ℝ × ℝ)) (h₀ : p₀ ∈ fvx_Wc ω ×ˢ fvx_Wc ω) :
    ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fvx_Kc ω τ a b F p.1 p.2) p₀ := by
  have hK := fvx_Kp_continuousAt hCK ω hω1 hω2 τ hτ a b ha hb
    (hF.comp (fvx_polarSymm_pi_measurable j)) (fun z => hC _) (polarCoord p₀.1, polarCoord p₀.2)
    ⟨h₀.1.2, h₀.2.2⟩
  have hin : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (polarCoord p.1, polarCoord p.2)) p₀ :=
    ((polarCoord.continuousAt h₀.1.1).comp continuousAt_fst).prodMk
      ((polarCoord.continuousAt h₀.2.1).comp continuousAt_snd)
  exact ContinuousAt.comp (g := fvx_Kp ω τ a b (fun z => F fun i => polarCoord.symm (z i)))
    (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => (polarCoord p.1, polarCoord p.2)) hK hin

lemma fvx_Kc_bound (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    (x y : ℝ × ℝ) (hx : x ∈ fvx_Wc ω) (hy : y ∈ fvx_Wc ω) : |fvx_Kc ω τ a b F x y| ≤ C := by
  obtain ⟨h0, hi, h1⟩ := fvx_brj_mass hCK ω hω1 hω2 τ hτ (polarCoord x) (polarCoord y) a b
    hx.2 hy.2 ha hb
  unfold fvx_Kc
  have : ‖∫ z, F (fun i => polarCoord.symm (z i)) *
      fvx_brj ω τ ((polarCoord x, polarCoord y), (a, b)) z ∂(fvx_pi ω j)‖ ≤ ∫ z, C * fvx_brj ω τ ((polarCoord x, polarCoord y), (a, b)) z
      ∂(fvx_pi ω j) :=
    norm_integral_le_of_norm_le (hi.const_mul C) (h0.mono fun z hz => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_right (hC _) hz)
  rwa [integral_const_mul, h1, mul_one, Real.norm_eq_abs] at this

lemma fvx_Kc_measurable (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ)
    {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF : Measurable F) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fvx_Kc ω τ a b F p.1 p.2) := by
  have hw : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
      (((polarCoord q.1.1, polarCoord q.1.2), (a, b)), q.2)) :=
    (((fvx_polarCoord_measurable.comp measurable_fst.fst).prodMk
      (fvx_polarCoord_measurable.comp measurable_fst.snd)).prodMk measurable_const).prodMk
      measurable_snd
  have hb := Measurable.comp (g := Function.uncurry (fvx_brj ω τ))
    (f := fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
      (((polarCoord q.1.1, polarCoord q.1.2), (a, b)), q.2)) (fvx_brj_measurable ω τ) hw
  have hF' : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
      F (fun i => polarCoord.symm (q.2 i))) :=
    hF.comp ((fvx_polarSymm_pi_measurable j).comp measurable_snd)
  have h : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
      F (fun i => polarCoord.symm (q.2 i)) *
        fvx_brj ω τ ((polarCoord q.1.1, polarCoord q.1.2), (a, b)) q.2) :=
    hF'.mul hb
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- `(K F) · g` is continuous when `g` is continuous with support in `W × W`. -/
lemma fvx_Kcg_continuous (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) {F : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ z, |F z| ≤ C) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hg : Continuous g)
    (hgW : tsupport g ⊆ fvx_Wc ω ×ˢ fvx_Wc ω) :
    Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fvx_Kc ω τ a b F p.1 p.2 * g p) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases h : p ∈ fvx_Wc ω ×ˢ fvx_Wc ω
  · exact (fvx_Kc_continuousAt hCK ω hω1 hω2 τ hτ a b ha hb hF hC p h).mul hg.continuousAt
  · have hx : p ∉ tsupport g := fun hx => h (hgW hx)
    have hz : ∀ᶠ q in 𝓝 p, fvx_Kc ω τ a b F q.1 q.2 * g q = 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx) fun q hq => by
        rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hz] with q hq using hq.symm

/-! ### Cutoffs exhausting an open set -/

/-- `g_m(x) = clamp(m · d(x, Uᶜ) − 1) · clamp(m − ‖x‖)`. -/
def fvx_cut {X : Type*} [NormedAddCommGroup X] (U : Set X) (m : ℕ) (x : X) : ℝ :=
  min 1 (max 0 (m * infDist x Uᶜ - 1)) * min 1 (max 0 (m - ‖x‖))

variable {X : Type*} [NormedAddCommGroup X]

lemma fvx_cut_continuous (U : Set X) (m : ℕ) : Continuous (fvx_cut U m) := by
  unfold fvx_cut
  have := continuous_infDist_pt (Uᶜ : Set X)
  fun_prop

lemma fvx_cut_mem (U : Set X) (m : ℕ) (x : X) : 0 ≤ fvx_cut U m x ∧ fvx_cut U m x ≤ 1 := by
  unfold fvx_cut
  have h1 : 0 ≤ min 1 (max 0 ((m:ℝ) * infDist x Uᶜ - 1)) := le_min zero_le_one (le_max_left _ _)
  have h2 : 0 ≤ min 1 (max 0 ((m:ℝ) - ‖x‖)) := le_min zero_le_one (le_max_left _ _)
  have h3 := min_le_left 1 (max 0 ((m:ℝ) * infDist x Uᶜ - 1))
  have h4 := min_le_left 1 (max 0 ((m:ℝ) - ‖x‖))
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

/-- The compact set carrying the support. -/
def fvx_cutK (U : Set X) (m : ℕ) : Set X := {x | 1 ≤ (m : ℝ) * infDist x Uᶜ} ∩ closedBall 0 m

lemma fvx_cutK_compact [ProperSpace X] (U : Set X) (m : ℕ) : IsCompact (fvx_cutK U m) :=
  (isCompact_closedBall 0 (m : ℝ)).of_isClosed_subset
    ((isClosed_le continuous_const
      (continuous_const.mul (continuous_infDist_pt _))).inter isClosed_closedBall)
    inter_subset_right

lemma fvx_cutK_sub (U : Set X) (m : ℕ) : fvx_cutK U m ⊆ U := by
  intro x hx
  by_contra h
  have : infDist x Uᶜ = 0 := infDist_zero_of_mem h
  have h2 := hx.1
  simp only [mem_ofPred_eq, this, mul_zero] at h2
  norm_num at h2

lemma fvx_cut_tsupport [ProperSpace X] (U : Set X) (m : ℕ) : tsupport (fvx_cut U m) ⊆ fvx_cutK U m := by
  refine closure_minimal (fun x hx => ?_) (fvx_cutK_compact U m).isClosed
  simp only [Function.mem_support, fvx_cut] at hx
  have ha : min 1 (max 0 ((m:ℝ) * infDist x Uᶜ - 1)) ≠ 0 := left_ne_zero_of_mul hx
  have hb : min 1 (max 0 ((m:ℝ) - ‖x‖)) ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨?_, ?_⟩
  · by_contra h'
    simp only [mem_ofPred_eq, not_le] at h'
    exact ha (by rw [max_eq_left (by linarith), min_eq_right zero_le_one])
  · rw [mem_closedBall, dist_zero_right]
    by_contra h'
    exact hb (by rw [max_eq_left (by linarith), min_eq_right zero_le_one])

lemma fvx_cut_hasCompactSupport [ProperSpace X] (U : Set X) (m : ℕ) : HasCompactSupport (fvx_cut U m) :=
  (fvx_cutK_compact U m).of_isClosed_subset (isClosed_tsupport _) (fvx_cut_tsupport U m)

lemma fvx_cut_tsupport_sub [ProperSpace X] (U : Set X) (m : ℕ) : tsupport (fvx_cut U m) ⊆ U :=
  (fvx_cut_tsupport U m).trans (fvx_cutK_sub U m)

lemma fvx_cut_tendsto {U : Set X} (hU : IsOpen U) (hne : (Uᶜ).Nonempty) {x : X} (hx : x ∈ U) :
    Tendsto (fun m : ℕ => fvx_cut U m x) atTop (𝓝 1) := by
  have hd : 0 < infDist x Uᶜ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / infDist x Uᶜ + ‖x‖ + 1)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 ≤ (m : ℝ) * infDist x Uᶜ - 1 := by
    have : 2 / infDist x Uᶜ ≤ m := by linarith [norm_nonneg x]
    have := (div_le_iff₀ hd).1 this
    linarith
  have : 0 ≤ 2 / infDist x Uᶜ := by positivity
  have h2 : 1 ≤ (m : ℝ) - ‖x‖ := by linarith
  unfold fvx_cut
  rw [max_eq_right (by linarith), min_eq_left h1, max_eq_right (by linarith), min_eq_left h2,
    mul_one]

end FV
