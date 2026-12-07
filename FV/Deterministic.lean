import Mathlib

/-!
# FV Lemma `lem:bulk-cone-continuity` (Continuity at a strict cone endpoint), Section 14

Source: `source/finite_volume_proof_reviewed.tex`, l.5182-5240. Result 51 of `source/FV_PLAN.md`.

The path `z = (u, v)` on `[0,1]` is encoded by two real functions `u v : ℝ → ℝ`, continuous on
`[0,1]` (`StrictConeEnd u v y`: `z(0) = 0`, `z(1) = (0,y)`, `y > 0`, `u, v > 0` on `(0,1)`).
For `t ∈ (1/2,1)` the passage functionals are
`s_q = sup{r ∈ [0,t] : u(r) ≤ q}` (`sPass u t q`) and `r_q = inf{r ∈ [t,1] : u(r) ≤ q}`
(`rPass u t q`).

* `bulk_cone_limits`: as `q ↓ 0`, `s_q → 0`, `r_q → 1`, `v(s_q) → 0`, `v(r_q) → y`, the terminal
  drawdown `max_{[r_q,1]} (v(r_q) - v)` tends to `0` (stated as: for every `ε > 0`, eventually
  `v(r_q) - v(r) < ε` for all `r ∈ [r_q,1]`; the maximum is `≥ 0`, attained at `r = r_q`), and
  `min_{[1-t,t]} u > 0`.
* `bulk_cone_strict`: if `b ∈ (0,1)` and `y ∈ [b, b⁻¹]`, then for all small `q > 0` the four
  strict conditions hold: the barrier `2q < min_{[1-t,t]} u`, `v(s_q) < b/16`, `v(r_q) > b/2` and
  terminal drawdown `< b/8`.
* `bulk_cone_perturb`: outside a countable set of levels `q`, `s_q` and `r_q` are continuous under
  joint uniform perturbation of `z` (on `[0,1]`) and of `q`; so are the transverse coordinates
  `v_n(s_n)`, `v_n(r_n)`, and the strict drawdown and barrier conditions persist.
* `bulk_cone_strict_persist`: the combination ("therefore the same strict conditions persist for
  uniformly convergent approximations at any such fixed level").

Interpretation choices (documented deviations):
* The paper's "hamburger barrier" (the discrete condition `min H_j ≥ 2k+2` on `[(1-t)N, tN]` with
  `k ≈ √(αN)`, l.4845) is rendered in the continuum as `2q < u(r)` for all `r ∈ [1-t, t]`.
* "Continuous under uniform perturbations of `z` and of `q`" is stated sequentially: for every
  sequence `(u_n, v_n) → (u, v)` uniformly on `[0,1]` and `q_n → q`. The perturbed paths need not
  satisfy the endpoint/positivity hypotheses; the passage times are still defined (as `sSup`/`sInf`
  of the analogous sets) and the conclusions hold eventually.
* The paper's assertion `q < u(t)` is kept as a hypothesis of the perturbation statement; it is not
  needed by the proof.
-/

open Set Filter Topology Metric

noncomputable section

namespace FV

/-- `z = (u,v)` is the normalized strict cone interval of the lemma. -/
structure StrictConeEnd (u v : ℝ → ℝ) (y : ℝ) : Prop where
  cu : ContinuousOn u (Icc 0 1)
  cv : ContinuousOn v (Icc 0 1)
  u0 : u 0 = 0
  v0 : v 0 = 0
  u1 : u 1 = 0
  v1 : v 1 = y
  ypos : 0 < y
  pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < u r ∧ 0 < v r

/-- `{r ∈ [0,t] : u(r) ≤ q}`. -/
def passSetS (u : ℝ → ℝ) (t q : ℝ) : Set ℝ := Icc 0 t ∩ u ⁻¹' Iic q

/-- `{r ∈ [t,1] : u(r) ≤ q}`. -/
def passSetR (u : ℝ → ℝ) (t q : ℝ) : Set ℝ := Icc t 1 ∩ u ⁻¹' Iic q

/-- `s_q = sup{r ≤ t : u(r) ≤ q}`. -/
def sPass (u : ℝ → ℝ) (t q : ℝ) : ℝ := sSup (passSetS u t q)

/-- `r_q = inf{r ≥ t : u(r) ≤ q}`. -/
def rPass (u : ℝ → ℝ) (t q : ℝ) : ℝ := sInf (passSetR u t q)

section Basic

variable {u v : ℝ → ℝ} {y t : ℝ}

lemma fve_bddS (u : ℝ → ℝ) (t q : ℝ) : BddAbove (passSetS u t q) := ⟨t, fun _ h => h.1.2⟩

lemma fve_bddR (u : ℝ → ℝ) (t q : ℝ) : BddBelow (passSetR u t q) := ⟨t, fun _ h => h.1.1⟩

lemma fve_sPass_mem_Icc {u : ℝ → ℝ} {t q : ℝ} {r : ℝ} (hr : r ∈ passSetS u t q) :
    r ≤ sPass u t q ∧ sPass u t q ∈ Icc 0 t :=
  ⟨le_csSup (fve_bddS u t q) hr,
    ⟨hr.1.1.trans (le_csSup (fve_bddS u t q) hr), csSup_le ⟨r, hr⟩ fun _ h => h.1.2⟩⟩

lemma fve_rPass_mem_Icc {u : ℝ → ℝ} {t q : ℝ} {r : ℝ} (hr : r ∈ passSetR u t q) :
    rPass u t q ≤ r ∧ rPass u t q ∈ Icc t 1 :=
  ⟨csInf_le (fve_bddR u t q) hr,
    ⟨le_csInf ⟨r, hr⟩ fun _ h => h.1.1, (csInf_le (fve_bddR u t q) hr).trans hr.1.2⟩⟩

lemma fve_zero_memS (h : StrictConeEnd u v y) (ht0 : 0 ≤ t) {q : ℝ} (hq : 0 ≤ q) :
    (0 : ℝ) ∈ passSetS u t q := ⟨⟨le_rfl, ht0⟩, by simp [h.u0, hq]⟩

lemma fve_one_memR (h : StrictConeEnd u v y) (ht1 : t ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    (1 : ℝ) ∈ passSetR u t q := ⟨⟨ht1, le_rfl⟩, by simp [h.u1, hq]⟩

lemma fve_u_nonneg (h : StrictConeEnd u v y) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ u r := by
  rcases eq_or_lt_of_le hr.1 with rfl | h0
  · rw [h.u0]
  rcases eq_or_lt_of_le hr.2 with rfl | h1
  · rw [h.u1]
  exact (h.pos r ⟨h0, h1⟩).1.le

lemma fve_min_pos (h : StrictConeEnd u v y) {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    ∃ δ > 0, ∀ r ∈ Icc a b, δ ≤ u r := by
  obtain ⟨r0, hr0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (h.cu.mono (Icc_subset_Icc ha.le hb.le))
  exact ⟨u r0, (h.pos r0 ⟨by linarith [hr0.1], by linarith [hr0.2]⟩).1, fun r hr => hmin hr⟩

lemma fve_closedS (h : StrictConeEnd u v y) (ht1 : t ≤ 1) (q : ℝ) : IsClosed (passSetS u t q) :=
  (h.cu.mono (Icc_subset_Icc le_rfl ht1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

lemma fve_closedR (h : StrictConeEnd u v y) (ht0 : 0 ≤ t) (q : ℝ) : IsClosed (passSetR u t q) :=
  (h.cu.mono (Icc_subset_Icc ht0 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

/-- `s_q` is small for small `q`. -/
lemma fve_s_small (h : StrictConeEnd u v y) (ht1 : t < 1) {ε : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) :
    ∃ δ > 0, ∀ q, 0 ≤ q → q < δ → sPass u t q ≤ ε := by
  obtain ⟨δ, hδ, hmin⟩ := fve_min_pos h hε ht1 hεt
  refine ⟨δ, hδ, fun q hq hqδ => csSup_le ⟨0, fve_zero_memS h (by linarith) hq⟩ fun r hr => ?_⟩
  by_contra hc
  push Not at hc
  have := hmin r ⟨hc.le, hr.1.2⟩
  have := hr.2
  simp only [mem_preimage, mem_Iic] at this
  linarith

/-- `r_q` is close to `1` for small `q`. -/
lemma fve_r_large (h : StrictConeEnd u v y) (ht0 : 0 < t) {ε : ℝ} (hε : 0 < ε) (hεt : ε ≤ 1 - t) :
    ∃ δ > 0, ∀ q, 0 ≤ q → q < δ → 1 - ε ≤ rPass u t q := by
  obtain ⟨δ, hδ, hmin⟩ := fve_min_pos h ht0 (by linarith : 1 - ε < 1) (by linarith)
  refine ⟨δ, hδ, fun q hq hqδ => le_csInf ⟨1, fve_one_memR h (by linarith) hq⟩ fun r hr => ?_⟩
  by_contra hc
  push Not at hc
  have := hmin r ⟨hr.1.1, hc.le⟩
  have := hr.2
  simp only [mem_preimage, mem_Iic] at this
  linarith

end Basic

/-! ## Limits as `q ↓ 0` -/

section Limits

variable {u v : ℝ → ℝ} {y t : ℝ}

lemma fve_tendsto_s (h : StrictConeEnd u v y) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (sPass u t) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := fve_s_small h ht1 (lt_min (half_pos hε) ht0) (min_le_right _ _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
  have h1 := hs q hq.1.le hq.2
  have h0 := (fve_sPass_mem_Icc (fve_zero_memS h ht0.le hq.1.le)).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith [min_le_left (ε / 2) t]

lemma fve_tendsto_r (h : StrictConeEnd u v y) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (rPass u t) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hr⟩ := fve_r_large h ht0 (lt_min (half_pos hε) (by linarith : 0 < 1 - t))
    (min_le_right _ _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
  have h1 := hr q hq.1.le hq.2
  have h0 := (fve_rPass_mem_Icc (fve_one_memR h ht1.le hq.1.le)).2.2
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith [min_le_left (ε / 2) (1 - t)]

lemma fve_tendsto_s_within (h : StrictConeEnd u v y) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (sPass u t) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨fve_tendsto_s h ht0 ht1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  have := (fve_sPass_mem_Icc (fve_zero_memS h ht0.le (le_of_lt hq))).2
  exact ⟨this.1, this.2.trans ht1.le⟩

lemma fve_tendsto_r_within (h : StrictConeEnd u v y) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (rPass u t) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨fve_tendsto_r h ht0 ht1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  have := (fve_rPass_mem_Icc (fve_one_memR h ht1.le (le_of_lt hq))).2
  exact ⟨ht0.le.trans this.1, this.2⟩

/-- **Lemma `lem:bulk-cone-continuity`, first part.** -/
theorem bulk_cone_limits (h : StrictConeEnd u v y) (ht0 : 1 / 2 < t) (ht1 : t < 1) :
    Tendsto (sPass u t) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (rPass u t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun q => v (sPass u t q)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun q => v (rPass u t q)) (𝓝[>] 0) (𝓝 y) ∧
    (∀ ε > 0, ∀ᶠ q in 𝓝[>] 0, ∀ r ∈ Icc (rPass u t q) 1, v (rPass u t q) - v r < ε) ∧
    (∃ c > 0, ∀ r ∈ Icc (1 - t) t, c ≤ u r) := by
  have ht0' : 0 < t := by linarith
  have hvs : Tendsto (fun q => v (sPass u t q)) (𝓝[>] 0) (𝓝 0) := by
    have := (h.cv 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp (fve_tendsto_s_within h ht0' ht1)
    rwa [h.v0] at this
  have hvr : Tendsto (fun q => v (rPass u t q)) (𝓝[>] 0) (𝓝 y) := by
    have := (h.cv 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp (fve_tendsto_r_within h ht0' ht1)
    rwa [h.v1] at this
  refine ⟨fve_tendsto_s h ht0' ht1, fve_tendsto_r h ht0' ht1, hvs, hvr, ?_,
    fve_min_pos h (by linarith) ht1 (by linarith)⟩
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (h.cv 1 ⟨zero_le_one, le_rfl⟩) (ε / 2)
    (half_pos hε)
  have hev : ∀ᶠ q in 𝓝[>] (0 : ℝ), 1 - δ < rPass u t q :=
    (fve_tendsto_r h ht0' ht1).eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hq0
  intro r hr
  have hmem := (fve_rPass_mem_Icc (fve_one_memR h ht1.le (le_of_lt hq0))).2
  have h1 := hcont (x := rPass u t q) ⟨by linarith [hmem.1], hmem.2⟩
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hmem.2])
  have h2 := hcont (x := r) ⟨by linarith [hmem.1, hr.1], hr.2⟩
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  rw [Real.dist_eq, abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Lemma `lem:bulk-cone-continuity`, consequence.** If `y ∈ [b, b⁻¹]` then for all sufficiently
small `q > 0` the barrier `2q < u` on `[1-t,t]`, the early cutoff `v(s_q) < b/16`, the terminal
lower bound `v(r_q) > b/2` and the final drawdown cutoff `< b/8` hold strictly. -/
theorem bulk_cone_strict (h : StrictConeEnd u v y) (ht0 : 1 / 2 < t) (ht1 : t < 1) {b : ℝ}
    (hb0 : 0 < b) (hby : b ≤ y) :
    ∀ᶠ q in 𝓝[>] 0, (∀ r ∈ Icc (1 - t) t, 2 * q < u r) ∧ v (sPass u t q) < b / 16 ∧
      b / 2 < v (rPass u t q) ∧ ∀ r ∈ Icc (rPass u t q) 1, v (rPass u t q) - v r < b / 8 := by
  obtain ⟨-, -, hvs, hvr, hdd, c, hc, hmin⟩ := bulk_cone_limits h ht0 ht1
  have hq : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < c / 2 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (half_pos hc)) fun q (hq : q ∈ Ioo 0 (c / 2)) => hq.2
  filter_upwards [hq, hvs.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < b / 16)),
    hvr.eventually (lt_mem_nhds (by linarith : b / 2 < y)), hdd (b / 8) (by linarith)]
    with q h1 h2 h3 h4
  exact ⟨fun r hr => by linarith [hmin r hr], h2, h3, h4⟩

end Limits

/-! ## Continuity under perturbation, outside countably many levels -/

section Perturb

variable {u v : ℝ → ℝ} {y t : ℝ}

lemma fve_s_mono (h : StrictConeEnd u v y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Monotone (sPass u t) := by
  intro q q' hqq'
  have hempty : ∀ q : ℝ, q < 0 → passSetS u t q = ∅ := by
    intro q hq
    ext r
    simp only [passSetS, mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
      not_and, not_le]
    intro hr
    linarith [fve_u_nonneg h ⟨hr.1, hr.2.trans ht1⟩]
  rcases lt_or_ge q 0 with hq | hq
  · rw [sPass, hempty q hq, Real.sSup_empty]
    rcases lt_or_ge q' 0 with hq' | hq'
    · rw [sPass, hempty q' hq', Real.sSup_empty]
    · exact (fve_sPass_mem_Icc (fve_zero_memS h ht0 hq')).2.1
  · exact csSup_le_csSup (fve_bddS u t q') ⟨0, fve_zero_memS h ht0 hq⟩
      (fun r hr => ⟨hr.1, le_trans hr.2 hqq'⟩)

lemma fve_r_anti (h : StrictConeEnd u v y) (ht1 : t ≤ 1) :
    Antitone (fun q => rPass u t (max q 0)) := by
  intro q q' hqq'
  exact csInf_le_csInf (fve_bddR u t _) ⟨1, fve_one_memR h ht1 (le_max_right _ _)⟩
    (fun r hr => ⟨hr.1, le_trans hr.2 (max_le_max hqq' le_rfl)⟩)

lemma fve_unif_ev {un : ℕ → ℝ → ℝ} {u : ℝ → ℝ} (hu : TendstoUniformlyOn un u atTop (Icc 0 1))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) 1, |un n r - u r| < η := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu η hη] with n hn r hr
  rw [← Real.dist_eq, dist_comm]; exact hn r hr

lemma fve_s_core (h : StrictConeEnd u v y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q η : ℝ} (_hη : 0 < η)
    (hηq : η < q) {un : ℕ → ℝ → ℝ} {qn : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) 1, |un n r - u r| < η / 2)
    (hq : ∀ᶠ n in atTop, |qn n - q| < η / 2) :
    ∀ᶠ n in atTop, sPass u t (q - η) ≤ sPass (un n) t (qn n) ∧
      sPass (un n) t (qn n) ≤ sPass u t (q + η) ∧ sPass (un n) t (qn n) ∈ Icc 0 t := by
  have hmem : sPass u t (q - η) ∈ passSetS u t (q - η) :=
    (fve_closedS h ht1 _).csSup_mem ⟨0, fve_zero_memS h ht0 (by linarith)⟩ (fve_bddS u t _)
  filter_upwards [hu, hq] with n hun hqn
  rw [abs_lt] at hqn
  have hrn : sPass u t (q - η) ∈ passSetS (un n) t (qn n) := by
    refine ⟨hmem.1, ?_⟩
    have h1 := hmem.2
    have h2 := (abs_lt.1 (hun _ ⟨hmem.1.1, hmem.1.2.trans ht1⟩)).2
    simp only [mem_preimage, mem_Iic] at h1 ⊢
    linarith
  obtain ⟨hle, hIcc⟩ := fve_sPass_mem_Icc hrn
  refine ⟨hle, csSup_le ⟨_, hrn⟩ fun r hr => le_csSup (fve_bddS u t _) ⟨hr.1, ?_⟩, hIcc⟩
  have h1 := hr.2
  have h2 := (abs_lt.1 (hun r ⟨hr.1.1, hr.1.2.trans ht1⟩)).1
  simp only [mem_preimage, mem_Iic] at h1 ⊢
  linarith

lemma fve_r_core (h : StrictConeEnd u v y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {q η : ℝ} (_hη : 0 < η)
    (hηq : η < q) {un : ℕ → ℝ → ℝ} {qn : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) 1, |un n r - u r| < η / 2)
    (hq : ∀ᶠ n in atTop, |qn n - q| < η / 2) :
    ∀ᶠ n in atTop, rPass u t (q + η) ≤ rPass (un n) t (qn n) ∧
      rPass (un n) t (qn n) ≤ rPass u t (q - η) ∧ rPass (un n) t (qn n) ∈ Icc t 1 := by
  have hmem : rPass u t (q - η) ∈ passSetR u t (q - η) :=
    (fve_closedR h ht0 _).csInf_mem ⟨1, fve_one_memR h ht1 (by linarith)⟩ (fve_bddR u t _)
  filter_upwards [hu, hq] with n hun hqn
  rw [abs_lt] at hqn
  have hrn : rPass u t (q - η) ∈ passSetR (un n) t (qn n) := by
    refine ⟨hmem.1, ?_⟩
    have h1 := hmem.2
    have h2 := (abs_lt.1 (hun _ ⟨ht0.trans hmem.1.1, hmem.1.2⟩)).2
    simp only [mem_preimage, mem_Iic] at h1 ⊢
    linarith
  obtain ⟨hle, hIcc⟩ := fve_rPass_mem_Icc hrn
  refine ⟨le_csInf ⟨_, hrn⟩ fun r hr => csInf_le (fve_bddR u t _) ⟨hr.1, ?_⟩, hle, hIcc⟩
  have h1 := hr.2
  have h2 := (abs_lt.1 (hun r ⟨ht0.trans hr.1.1, hr.1.2⟩)).1
  simp only [mem_preimage, mem_Iic] at h1 ⊢
  linarith

/-- The exceptional levels: discontinuities of the monotone maps `q ↦ s_q`, `q ↦ r_{q ∨ 0}`. -/
def passExceptional (u : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {q | ¬ ContinuousAt (sPass u t) q} ∪ {q | ¬ ContinuousAt (fun q => rPass u t (max q 0)) q}

lemma passExceptional_countable (h : StrictConeEnd u v y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (passExceptional u t).Countable :=
  (fve_s_mono h ht0 ht1).countable_not_continuousAt.union
    (fve_r_anti h ht1).countable_not_continuousAt

/-- **Lemma `lem:bulk-cone-continuity`, second part.** Except for the countably many levels in
`passExceptional u t`, both passage functionals are continuous under joint uniform perturbation of
`z` and of `q`; so are their transverse coordinates, and the strict terminal-drawdown and barrier
conditions persist. -/
theorem bulk_cone_perturb (h : StrictConeEnd u v y) (ht0 : 1 / 2 < t) (ht1 : t < 1)
    {q : ℝ} (hq0 : 0 < q) (_hqt : q < u t) (hqC : q ∉ passExceptional u t)
    {un vn : ℕ → ℝ → ℝ} {qn : ℕ → ℝ}
    (hu : TendstoUniformlyOn un u atTop (Icc 0 1)) (hv : TendstoUniformlyOn vn v atTop (Icc 0 1))
    (hq : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => sPass (un n) t (qn n)) atTop (𝓝 (sPass u t q)) ∧
    Tendsto (fun n => rPass (un n) t (qn n)) atTop (𝓝 (rPass u t q)) ∧
    Tendsto (fun n => vn n (sPass (un n) t (qn n))) atTop (𝓝 (v (sPass u t q))) ∧
    Tendsto (fun n => vn n (rPass (un n) t (qn n))) atTop (𝓝 (v (rPass u t q))) ∧
    (∀ c, (∀ r ∈ Icc (rPass u t q) 1, v (rPass u t q) - v r < c) →
      ∀ᶠ n in atTop, ∀ r ∈ Icc (rPass (un n) t (qn n)) 1,
        vn n (rPass (un n) t (qn n)) - vn n r < c) ∧
    ((∀ r ∈ Icc (1 - t) t, 2 * q < u r) →
      ∀ᶠ n in atTop, ∀ r ∈ Icc (1 - t) t, 2 * qn n < un n r) := by
  have ht0' : 0 ≤ t := by linarith
  have ht1' : t ≤ 1 := ht1.le
  simp only [passExceptional, mem_union, mem_ofPred_eq, not_or, not_not] at hqC
  obtain ⟨hcs, hcr⟩ := hqC
  have hqev : ∀ η > 0, ∀ᶠ n in atTop, |qn n - q| < η := fun η hη => by
    filter_upwards [Metric.tendsto_nhds.1 hq η hη] with n hn
    rwa [← Real.dist_eq]
  -- convergence of `s`
  have hsconv : Tendsto (fun n => sPass (un n) t (qn n)) atTop (𝓝 (sPass u t q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hcs ε hε
    set η := min (δ / 2) (q / 2) with hηdef
    have hη : 0 < η := lt_min (half_pos hδ) (half_pos hq0)
    have hηq : η < q := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hq0)
    have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have h1 := hcont (x := q - η) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have h2 := hcont (x := q + η) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h1 h2
    filter_upwards [fve_s_core h ht0' ht1' hη hηq (fve_unif_ev hu (half_pos hη))
      (hqev _ (half_pos hη))] with n hn
    obtain ⟨hl, hr, -⟩ := hn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- convergence of `r`
  have hrconv : Tendsto (fun n => rPass (un n) t (qn n)) atTop (𝓝 (rPass u t q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hcr ε hε
    set η := min (δ / 2) (q / 2) with hηdef
    have hη : 0 < η := lt_min (half_pos hδ) (half_pos hq0)
    have hηq : η < q := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hq0)
    have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have h1 := hcont (x := q - η) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have h2 := hcont (x := q + η) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    rw [max_eq_left (by linarith), max_eq_left hq0.le] at h1
    rw [max_eq_left (by linarith), max_eq_left hq0.le] at h2
    rw [Real.dist_eq, abs_lt] at h1 h2
    filter_upwards [fve_r_core h ht0' ht1' hη hηq (fve_unif_ev hu (half_pos hη))
      (hqev _ (half_pos hη))] with n hn
    obtain ⟨hl, hr, -⟩ := hn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- the passage times eventually lie in `[0,1]`
  have hsIn : ∀ᶠ n in atTop, sPass (un n) t (qn n) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [fve_s_core h ht0' ht1' (half_pos hq0) (half_lt_self hq0)
      (fve_unif_ev hu (half_pos (half_pos hq0))) (hqev _ (half_pos (half_pos hq0)))]
      with n hn
    exact ⟨hn.2.2.1, hn.2.2.2.trans ht1'⟩
  have hrIn : ∀ᶠ n in atTop, rPass (un n) t (qn n) ∈ Icc t 1 := by
    filter_upwards [fve_r_core h ht0' ht1' (half_pos hq0) (half_lt_self hq0)
      (fve_unif_ev hu (half_pos (half_pos hq0))) (hqev _ (half_pos (half_pos hq0)))]
      with n hn
    exact hn.2.2
  have hsq : sPass u t q ∈ Icc (0 : ℝ) 1 := by
    have := (fve_sPass_mem_Icc (fve_zero_memS h ht0' hq0.le)).2
    exact ⟨this.1, this.2.trans ht1'⟩
  have hrq : rPass u t q ∈ Icc t 1 := (fve_rPass_mem_Icc (fve_one_memR h ht1' hq0.le)).2
  have hrq' : rPass u t q ∈ Icc (0 : ℝ) 1 := ⟨ht0'.trans hrq.1, hrq.2⟩
  have hvs := hv.tendsto_comp (h.cv _ hsq) (tendsto_nhdsWithin_iff.2 ⟨hsconv, hsIn⟩)
  have hvr := hv.tendsto_comp (h.cv _ hrq')
    (tendsto_nhdsWithin_iff.2 ⟨hrconv, hrIn.mono fun n hn => ⟨ht0'.trans hn.1, hn.2⟩⟩)
  refine ⟨hsconv, hrconv, hvs, hvr, ?_, ?_⟩
  · -- persistence of the strict terminal drawdown condition
    intro c hc
    set rq := rPass u t q
    obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hrq.2)
      (f := fun r => v rq - v r)
      ((continuousOn_const.sub h.cv).mono (Icc_subset_Icc (ht0'.trans hrq.1) le_rfl))
    set c' := v rq - v r0
    have hc' : c' < c := hc r0 hr0
    have hc'0 : 0 ≤ c' := by
      have := hmax (show rq ∈ Icc rq 1 from ⟨le_rfl, hrq.2⟩)
      simp only [mem_ofPred_eq, sub_self] at this
      exact this
    set γ := c - c'
    have hγ : 0 < γ := by simp only [γ]; linarith
    obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous h.cv) (γ / 4) (by linarith)
    filter_upwards [fve_unif_ev hv (by linarith : 0 < γ / 4), hrIn,
      Metric.tendsto_nhds.1 hrconv ρ hρ] with n hvn hrn hdist
    intro r hr
    set rn := rPass (un n) t (qn n)
    have hrn01 : rn ∈ Icc (0 : ℝ) 1 := ⟨ht0'.trans hrn.1, hrn.2⟩
    have hr01 : r ∈ Icc (0 : ℝ) 1 := ⟨hrn01.1.trans hr.1, hr.2⟩
    have e1 := (abs_lt.1 (hvn rn hrn01))
    have e2 := (abs_lt.1 (hvn r hr01))
    rcases le_or_gt rq r with hle | hlt
    · have h3 := huc rn hrn01 rq hrq' hdist
      rw [Real.dist_eq, abs_lt] at h3
      have h4 : v rq - v r ≤ c' := hmax (show r ∈ Icc rq 1 from ⟨hle, hr.2⟩)
      linarith [h3.1, h3.2, e1.1, e1.2, e2.1, e2.2]
    · have hd : dist r rn < ρ := by
        rw [Real.dist_eq, abs_lt] at hdist ⊢
        constructor <;> linarith [hr.1]
      have h3 := huc r hr01 rn hrn01 hd
      rw [Real.dist_eq, abs_lt] at h3
      linarith [h3.1, h3.2, e1.1, e1.2, e2.1, e2.2]
  · -- persistence of the barrier
    intro hbar
    have ht' : 1 - t ≤ t := by linarith
    obtain ⟨r0, hr0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht')
      (h.cu.mono (Icc_subset_Icc (by linarith) ht1'))
    have hm0 := hbar r0 hr0
    set m := u r0 - 2 * q
    have hm : 0 < m := by simp only [m]; linarith
    filter_upwards [fve_unif_ev hu (by linarith : 0 < m / 2), hqev _ (by linarith : 0 < m / 4)]
      with n hun hqn r hr
    have e1 := abs_lt.1 (hun r ⟨by linarith [hr.1], hr.2.trans ht1'⟩)
    have e2 := abs_lt.1 hqn
    have e3 : u r0 ≤ u r := hmin hr
    simp only [m] at e1 e2
    linarith [e1.1, e2.2]

/-- **Lemma `lem:bulk-cone-continuity`, final assertion.** If `y ∈ [b, b⁻¹]`, then for all
sufficiently small non-exceptional levels `q > 0`, the four strict conditions hold for every
uniformly convergent approximation `(u_n, v_n, q_n) → (u, v, q)`, for all large `n`. -/
theorem bulk_cone_strict_persist (h : StrictConeEnd u v y) (ht0 : 1 / 2 < t) (ht1 : t < 1)
    {b : ℝ} (hb0 : 0 < b) (hby : b ≤ y) :
    ∀ᶠ q in 𝓝[>] 0, q ∉ passExceptional u t →
      ∀ (un vn : ℕ → ℝ → ℝ) (qn : ℕ → ℝ), TendstoUniformlyOn un u atTop (Icc 0 1) →
        TendstoUniformlyOn vn v atTop (Icc 0 1) → Tendsto qn atTop (𝓝 q) →
        ∀ᶠ n in atTop, (∀ r ∈ Icc (1 - t) t, 2 * qn n < un n r) ∧
          vn n (sPass (un n) t (qn n)) < b / 16 ∧ b / 2 < vn n (rPass (un n) t (qn n)) ∧
          ∀ r ∈ Icc (rPass (un n) t (qn n)) 1,
            vn n (rPass (un n) t (qn n)) - vn n r < b / 8 := by
  have hut : 0 < u t := (h.pos t ⟨by linarith, ht1⟩).1
  have hsmall : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < u t :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hut) fun q (hq : q ∈ Ioo 0 (u t)) => hq.2
  filter_upwards [bulk_cone_strict h ht0 ht1 hb0 hby, hsmall, self_mem_nhdsWithin]
    with q hall hqt hq0 hqC un vn qn hu hv hqn
  obtain ⟨hbar, hs, hr, hdd⟩ := hall
  obtain ⟨-, -, hvs, hvr, hdd', hbar'⟩ := bulk_cone_perturb h ht0 ht1 hq0 hqt hqC hu hv hqn
  filter_upwards [hbar' hbar, hvs.eventually (gt_mem_nhds hs), hvr.eventually (lt_mem_nhds hr),
    hdd' _ hdd] with n h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Perturb

end FV
