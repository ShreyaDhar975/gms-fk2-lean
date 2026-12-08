import FV.BrownianExcChain

/-!
# FV §2, Lemma `lem:bi-corner-bridge` for every number of observation times

* `fvx_exc_mass`: the `j+1`-time excursion density `eq:bi-excursion-density` (area weights
  included) is a probability density on `W^{j+1}` (joint Fubini–Tonelli normalization, for
  every `j`; by `fvx_chain` and the entrance law `fva2e_entrance`).
* `fvx_brj_mass`: the `j+1`-time killed-bridge density `eq:bi-bridge-density`, with arbitrary
  start/end times `a < τ₀`, `τ_j < b` and endpoints `x, y ∈ W`, is a probability density
  (by `fvx_chain` and Chapman–Kolmogorov, premise `Imported.WedgeKernelCK`).
* `fvx_tv_times`: **Lemma `lem:bi-corner-bridge` for all `j`**, including its final assertion:
  as `x, y → 0` in `W`, `a → 0`, `b → T`, the bridge densities converge to the excursion
  density in total variation (`L¹`). (Scheffé `fva2b_scheffe` + pointwise
  `fva2b_bridge_tendsto_times`.)
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

/-- The `j+1`-time excursion density with area weights. -/
def fvx_excj (ω T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) : ℝ :=
  fva2b_exc ω T τ z * ∏ i, (z i).1

/-- The `j+1`-time killed-bridge density with area weights, parameters
`w = ((x, y), (a, b))`: bridge from `x` at time `a` to `y` at time `b`. -/
def fvx_brj (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
    (z : Fin (j + 1) → ℝ × ℝ) : ℝ :=
  fva_qpol ω (τ 0 - w.2.1) w.1.1.1 w.1.1.2 (z 0).1 (z 0).2 * fva2b_mid ω τ z *
    fva_qpol ω (w.2.2 - τ (Fin.last j)) (z (Fin.last j)).1 (z (Fin.last j)).2 w.1.2.1 w.1.2.2 /
    fva_qpol ω (w.2.2 - w.2.1) w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 * ∏ i, (z i).1

lemma fvx_mid_measurable (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) :
    Measurable (fva2b_mid ω τ) := by
  unfold fva2b_mid
  exact Finset.measurable_prod _ fun i _ => fva2i_qpol_measurable ω measurable_const
    (measurable_pi_apply _).fst (measurable_pi_apply _).snd (measurable_pi_apply _).fst
    (measurable_pi_apply _).snd

lemma fvx_prodw_measurable (j : ℕ) : Measurable (fun z : Fin (j + 1) → ℝ × ℝ => ∏ i, (z i).1) :=
  Finset.measurable_prod _ fun _ _ => (measurable_pi_apply _).fst

lemma fvx_excj_measurable (ω T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) :
    Measurable (fvx_excj ω T τ) := by
  unfold fvx_excj fva2b_exc fva_hpol
  have := fvx_mid_measurable ω τ
  have := fvx_prodw_measurable j
  have h0 : Measurable (fun z : Fin (j + 1) → ℝ × ℝ => z 0) := measurable_pi_apply _
  have hl : Measurable (fun z : Fin (j + 1) → ℝ × ℝ => z (Fin.last j)) := measurable_pi_apply _
  fun_prop

/-- Jointly measurable in the parameters and the points. -/
lemma fvx_brj_measurable (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) :
    Measurable (Function.uncurry (fvx_brj ω τ)) := by
  unfold fvx_brj Function.uncurry
  have hm : Measurable (fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
    fva2b_mid ω τ q.2) := (fvx_mid_measurable ω τ).comp measurable_snd
  have hp : Measurable (fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
    ∏ i, (q.2 i).1) := (fvx_prodw_measurable j).comp measurable_snd
  have h0 : Measurable (fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
    q.2 0) := (measurable_pi_apply _).comp measurable_snd
  have hl : Measurable (fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × (Fin (j + 1) → ℝ × ℝ) =>
    q.2 (Fin.last j)) := (measurable_pi_apply _).comp measurable_snd
  fun_prop

/-- A nonnegative measurable function with `∫⁻ ofReal f = 1` is integrable with integral `1`. -/
lemma fvx_of_lintegral_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hm : Measurable f) (h0 : ∀ᵐ a ∂μ, 0 ≤ f a) (h1 : ∫⁻ a, ENNReal.ofReal (f a) ∂μ = 1) :
    Integrable f μ ∧ ∫ a, f a ∂μ = 1 := by
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 (by rw [h1]; simp)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable, h1]
  simp

lemma fvx_g_nonneg (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (s : ℝ) (hs : 0 < s) (p : ℝ × ℝ)
    (hp : p ∈ fva2i_W ω) : 0 ≤ fva2e_g ω s p.1 p.2 := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have := fva2e_cw_pos ω hω0 (by linarith)
  have := fva2b_hpol_pos ω hω1 hω2 p.1 p.2 hp.1 hp.2
  have := Real.rpow_nonneg hs.le (-1 - fva_lam ω)
  unfold fva2e_g; positivity

lemma fvx_q_nonneg (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (t : ℝ) (ht : 0 < t) (p w : ℝ × ℝ) (hp : p ∈ fva2i_W ω) (hw : w ∈ fva2i_W ω) :
    0 ≤ fva_qpol ω t p.1 p.2 w.1 w.2 :=
  ((hCK ω hω1 hω2).1 t ht p w hp hw).le

lemma fvx_mid_ofReal (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (z : Fin (j + 1) → ℝ × ℝ)
    (hz : ∀ i, z i ∈ fva2i_W ω) :
    0 ≤ fva2b_mid ω τ z ∧ ENNReal.ofReal (fva2b_mid ω τ z) = fvx_midE ω τ z := by
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin j)), 0 ≤ fva_qpol ω (τ i.succ - τ i.castSucc)
      (z i.castSucc).1 (z i.castSucc).2 (z i.succ).1 (z i.succ).2 := fun i _ =>
    fvx_q_nonneg hCK ω hω1 hω2 _ (sub_pos.2 (hτ (by exact Fin.castSucc_lt_succ))) _ _ (hz _) (hz _)
  exact ⟨Finset.prod_nonneg hf, ENNReal.ofReal_prod_of_nonneg hf⟩

lemma fvx_prodw_ofReal {j : ℕ} (z : Fin (j + 1) → ℝ × ℝ) (hz : ∀ i, 0 < (z i).1) :
    0 ≤ ∏ i, (z i).1 ∧ ENNReal.ofReal (∏ i, (z i).1) = ∏ i, fvx_wt (z i) :=
  ⟨Finset.prod_nonneg fun i _ => (hz i).le,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (hz i).le⟩

/-! ### The excursion densities -/

/-- **Normalization of `eq:bi-excursion-density`, every `j`** (in `ℝ≥0∞`). -/
theorem fvx_exc_lintegral (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0)
    (hτT : τ (Fin.last j) < T) :
    ∫⁻ z, ENNReal.ofReal (fvx_excj ω T τ z) ∂(fvx_pi ω j) = 1 := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  have hT0 : 0 < T := hτ0.trans_le ((hτ.monotone (Fin.zero_le _)).trans hτT.le)
  set C := T ^ (1 + fva_lam ω) / fva_cw ω with hC
  have hC0 : 0 ≤ C := div_nonneg (Real.rpow_nonneg hT0.le _) hcw.le
  have hTl : 0 < T - τ (Fin.last j) := sub_pos.2 hτT
  set hd : ℝ → ℝ × ℝ → ℝ≥0∞ := fun s p => ENNReal.ofReal (fva2e_g ω s p.1 p.2) with hhd
  set tl : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (fva2e_g ω (T - τ (Fin.last j)) p.1 p.2)
  have hgm : ∀ s, Measurable (fun p : ℝ × ℝ => fva2e_g ω s p.1 p.2) := fun s => by
    unfold fva2e_g fva_hpol; fun_prop
  have hae : ∀ᵐ z ∂(fvx_pi ω j), ENNReal.ofReal (fvx_excj ω T τ z) =
      ENNReal.ofReal C * fvx_chainE ω (hd (τ 0)) τ tl z := by
    filter_upwards [fvx_pi_ae ω j] with z hz
    obtain ⟨hm0, hm⟩ := fvx_mid_ofReal hCK ω hω1 hω2 τ hτ z hz
    obtain ⟨hp0, hp⟩ := fvx_prodw_ofReal z fun i => (hz i).1
    have hg0 := fvx_g_nonneg ω hω1 hω2 (τ 0) hτ0 (z 0) (hz 0)
    have hgl := fvx_g_nonneg ω hω1 hω2 _ hTl (z (Fin.last j)) (hz _)
    unfold fvx_excj
    rw [fva2b_exc_eq_g ω hω1 hω2, ← hC, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), hm, hp]
    simp only [fvx_chainE, hhd, tl]
    ring
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (fvx_chainE_measurable ω
    ((hgm _).ennreal_ofReal) τ (hgm _).ennreal_ofReal)]
  have hprop : ∀ s s', 0 < s → s < s' → ∀ w ∈ fva2i_W ω,
      ∫⁻ p, hd s p * fvx_Q ω (s' - s) p w * fvx_wt p ∂(fva2e_polar ω) = hd s' w := by
    intro s s' hs hss w hw
    have hi := fva2e_entrance_integrable ω hω1 hω2 s (s' - s) w.1 w.2 hs (sub_pos.2 hss) hw.1.le
    have hnn : 0 ≤ᵐ[fva2e_polar ω] fun p : ℝ × ℝ =>
        fva2e_g ω s p.1 p.2 * fva_qpol ω (s' - s) p.1 p.2 w.1 w.2 * p.1 := by
      filter_upwards [fva2e_polar_ae ω] with p hp
      have := fvx_g_nonneg ω hω1 hω2 s hs p hp
      have := fvx_q_nonneg hCK ω hω1 hω2 (s' - s) (sub_pos.2 hss) p w hp hw
      have : 0 < p.1 := hp.1
      simp only [Pi.zero_apply]; positivity
    have e := ofReal_integral_eq_lintegral_ofReal hi hnn
    rw [fva2e_entrance ω hω1 hω2 s (s' - s) w.1 w.2 hs (sub_pos.2 hss) hw.1.le,
      show s + (s' - s) = s' by ring] at e
    simp only [hhd]
    rw [e]
    refine lintegral_congr_ae ?_
    filter_upwards [fva2e_polar_ae ω] with p hp
    have hg := fvx_g_nonneg ω hω1 hω2 s hs p hp
    have := fvx_q_nonneg hCK ω hω1 hω2 (s' - s) (sub_pos.2 hss) p w hp hw
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hg]
    rfl
  rw [fvx_chain ω 0 hd (fun s => (hgm s).ennreal_ofReal) hprop tl (hgm _).ennreal_ofReal j τ hτ hτ0]
  -- the one-time normalization
  have hτl0 : 0 < τ (Fin.last j) := hτ0.trans_le (hτ.monotone (Fin.zero_le _))
  have h1 := fva2e_exc1_norm ω hω1 hω2 T _ hτl0 hτT
  have hi1 := fva2b_exc1_integrable ω hω1 hω2 T _ hτl0 hτT
  have hn1 := fva2i_exc1w_nonneg ω hω1 hω2 T _ hτl0 hτT
  have e := ofReal_integral_eq_lintegral_ofReal hi1 hn1
  rw [h1, ENNReal.ofReal_one] at e
  have hmm : Measurable (fun p => hd (τ (Fin.last j)) p * tl p * fvx_wt p) :=
    (((hgm _).ennreal_ofReal).mul (hgm _).ennreal_ofReal).mul fvx_wt_measurable
  rw [e, ← lintegral_const_mul _ hmm]
  refine lintegral_congr_ae ?_
  filter_upwards [fva2e_polar_ae ω] with p hp
  have hg0 := fvx_g_nonneg ω hω1 hω2 _ hτl0 p hp
  have hgl := fvx_g_nonneg ω hω1 hω2 _ hTl p hp
  have hr : 0 < p.1 := hp.1
  have ex : fva2e_exc1 ω T (τ (Fin.last j)) p.1 p.2 =
      C * fva2e_g ω (τ (Fin.last j)) p.1 p.2 * fva2e_g ω (T - τ (Fin.last j)) p.1 p.2 := by
    rw [← fva2b_exc_one, fva2b_exc_eq_g ω hω1 hω2]
    simp [fva2b_mid, hC]
  rw [ex, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp only [hhd, tl, fvx_wt]
  ring

/-- **The excursion density `eq:bi-excursion-density` is a probability density for every `j`.** -/
theorem fvx_exc_mass (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0)
    (hτT : τ (Fin.last j) < T) :
    (∀ᵐ z ∂(fvx_pi ω j), 0 ≤ fvx_excj ω T τ z) ∧ Integrable (fvx_excj ω T τ) (fvx_pi ω j) ∧
      ∫ z, fvx_excj ω T τ z ∂(fvx_pi ω j) = 1 := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  have hT0 : 0 < T := hτ0.trans_le ((hτ.monotone (Fin.zero_le _)).trans hτT.le)
  have hTl : 0 < T - τ (Fin.last j) := sub_pos.2 hτT
  have h0 : ∀ᵐ z ∂(fvx_pi ω j), 0 ≤ fvx_excj ω T τ z := by
    filter_upwards [fvx_pi_ae ω j] with z hz
    obtain ⟨hm0, -⟩ := fvx_mid_ofReal hCK ω hω1 hω2 τ hτ z hz
    obtain ⟨hp0, -⟩ := fvx_prodw_ofReal z fun i => (hz i).1
    have hg0 := fvx_g_nonneg ω hω1 hω2 (τ 0) hτ0 (z 0) (hz 0)
    have hgl := fvx_g_nonneg ω hω1 hω2 _ hTl (z (Fin.last j)) (hz _)
    have := Real.rpow_nonneg hT0.le (1 + fva_lam ω)
    unfold fvx_excj
    rw [fva2b_exc_eq_g ω hω1 hω2]
    positivity
  exact ⟨h0, fvx_of_lintegral_one (fvx_excj_measurable ω T τ) h0
    (fvx_exc_lintegral hCK ω hω1 hω2 T τ hτ hτ0 hτT)⟩

/-! ### The bridge densities -/

/-- **The killed-bridge density `eq:bi-bridge-density` is a probability density for every `j`**
(endpoints `x, y ∈ W`, start time `a < τ₀`, end time `b > τ_j`). -/
theorem fvx_brj_mass (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (x y : ℝ × ℝ) (a b : ℝ)
    (hx : x ∈ fva2i_W ω) (hy : y ∈ fva2i_W ω) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) :
    (∀ᵐ z ∂(fvx_pi ω j), 0 ≤ fvx_brj ω τ ((x, y), (a, b)) z) ∧
      Integrable (fvx_brj ω τ ((x, y), (a, b))) (fvx_pi ω j) ∧
      ∫ z, fvx_brj ω τ ((x, y), (a, b)) z ∂(fvx_pi ω j) = 1 := by
  obtain ⟨hpos, hck⟩ := hCK ω hω1 hω2
  have hτl : τ 0 ≤ τ (Fin.last j) := hτ.monotone (Fin.zero_le _)
  have hab : a < b := by linarith
  set D := fva_qpol ω (b - a) x.1 x.2 y.1 y.2 with hD
  have hD0 : 0 < D := hpos _ (by linarith) x y hx hy
  set hd : ℝ → ℝ × ℝ → ℝ≥0∞ := fun s p => ENNReal.ofReal (fva_qpol ω (s - a) x.1 x.2 p.1 p.2)
    with hhd
  set tl : ℝ × ℝ → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (fva_qpol ω (b - τ (Fin.last j)) p.1 p.2 y.1 y.2 / D) with htl
  have hqm : ∀ s, Measurable (fun p : ℝ × ℝ => fva_qpol ω (s - a) x.1 x.2 p.1 p.2) := fun s =>
    fva2i_qpol_measurable ω measurable_const measurable_const measurable_const measurable_fst
      measurable_snd
  have htlm : Measurable (fun p : ℝ × ℝ => fva_qpol ω (b - τ (Fin.last j)) p.1 p.2 y.1 y.2 / D) :=
    (fva2i_qpol_measurable ω measurable_const measurable_fst measurable_snd measurable_const
      measurable_const).div_const _
  have hnn : ∀ z : Fin (j + 1) → ℝ × ℝ, (∀ i, z i ∈ fva2i_W ω) →
      0 ≤ fva_qpol ω (τ 0 - a) x.1 x.2 (z 0).1 (z 0).2 ∧
      0 ≤ fva_qpol ω (b - τ (Fin.last j)) (z (Fin.last j)).1 (z (Fin.last j)).2 y.1 y.2 / D :=
    fun z hz => ⟨(hpos _ (by linarith) x _ hx (hz 0)).le,
      div_nonneg (hpos _ (by linarith) _ y (hz _) hy).le hD0.le⟩
  have hae : ∀ᵐ z ∂(fvx_pi ω j), ENNReal.ofReal (fvx_brj ω τ ((x, y), (a, b)) z) =
      fvx_chainE ω (hd (τ 0)) τ tl z := by
    filter_upwards [fvx_pi_ae ω j] with z hz
    obtain ⟨hm0, hm⟩ := fvx_mid_ofReal hCK ω hω1 hω2 τ hτ z hz
    obtain ⟨hp0, hp⟩ := fvx_prodw_ofReal z fun i => (hz i).1
    obtain ⟨h1, h2⟩ := hnn z hz
    unfold fvx_brj
    simp only
    rw [← hD, mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), hm, hp]
    simp only [fvx_chainE, hhd, htl]
  have h0 : ∀ᵐ z ∂(fvx_pi ω j), 0 ≤ fvx_brj ω τ ((x, y), (a, b)) z := by
    filter_upwards [fvx_pi_ae ω j] with z hz
    obtain ⟨hm0, -⟩ := fvx_mid_ofReal hCK ω hω1 hω2 τ hτ z hz
    obtain ⟨hp0, -⟩ := fvx_prodw_ofReal z fun i => (hz i).1
    obtain ⟨h1, h2⟩ := hnn z hz
    unfold fvx_brj
    simp only
    rw [← hD, mul_div_assoc]
    positivity
  have hprop : ∀ s s', a < s → s < s' → ∀ v ∈ fva2i_W ω,
      ∫⁻ p, hd s p * fvx_Q ω (s' - s) p v * fvx_wt p ∂(fva2e_polar ω) = hd s' v := by
    intro s s' hs hss v hv
    have hi := fva2i_ck_integrable hCK ω hω1 hω2 (s - a) (s' - s) (by linarith) (by linarith) x v
      hx hv
    have hnn' : 0 ≤ᵐ[fva2e_polar ω] fun p : ℝ × ℝ =>
        fva_qpol ω (s - a) x.1 x.2 p.1 p.2 * fva_qpol ω (s' - s) p.1 p.2 v.1 v.2 * p.1 := by
      filter_upwards [fva2e_polar_ae ω] with p hp
      have := (hpos (s - a) (by linarith) x p hx hp).le
      have := (hpos (s' - s) (by linarith) p v hp hv).le
      have : 0 < p.1 := hp.1
      simp only [Pi.zero_apply]; positivity
    have e := ofReal_integral_eq_lintegral_ofReal hi hnn'
    rw [hck _ _ (by linarith) (by linarith) x v hx hv, show s - a + (s' - s) = s' - a by ring] at e
    simp only [hhd]
    rw [e]
    refine lintegral_congr_ae ?_
    filter_upwards [fva2e_polar_ae ω] with p hp
    have hq1 := (hpos (s - a) (by linarith) x p hx hp).le
    have := (hpos (s' - s) (by linarith) p v hp hv).le
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hq1]
    rfl
  have hL : ∫⁻ z, ENNReal.ofReal (fvx_brj ω τ ((x, y), (a, b)) z) ∂(fvx_pi ω j) = 1 := by
    rw [lintegral_congr_ae hae, fvx_chain ω a hd (fun s => (hqm s).ennreal_ofReal) hprop tl
      htlm.ennreal_ofReal j τ hτ ha]
    have hi := fva2i_ck_integrable hCK ω hω1 hω2 (τ (Fin.last j) - a) (b - τ (Fin.last j))
      (by linarith) (by linarith) x y hx hy
    have hnn' : 0 ≤ᵐ[fva2e_polar ω] fun p : ℝ × ℝ => fva_qpol ω (τ (Fin.last j) - a) x.1 x.2 p.1 p.2 *
        fva_qpol ω (b - τ (Fin.last j)) p.1 p.2 y.1 y.2 * p.1 / D := by
      filter_upwards [fva2e_polar_ae ω] with p hp
      have := (hpos (τ (Fin.last j) - a) (by linarith) x p hx hp).le
      have := (hpos (b - τ (Fin.last j)) (by linarith) p y hp hy).le
      have : 0 < p.1 := hp.1
      simp only [Pi.zero_apply]; positivity
    have e := ofReal_integral_eq_lintegral_ofReal (hi.div_const D) hnn'
    rw [integral_div, hck _ _ (by linarith) (by linarith) x y hx hy,
      show τ (Fin.last j) - a + (b - τ (Fin.last j)) = b - a by ring, ← hD, div_self hD0.ne',
      ENNReal.ofReal_one] at e
    rw [e]
    refine lintegral_congr_ae ?_
    filter_upwards [fva2e_polar_ae ω] with p hp
    have h1 := (hpos (τ (Fin.last j) - a) (by linarith) x p hx hp).le
    have h2 := (hpos (b - τ (Fin.last j)) (by linarith) p y hp hy).le
    have : 0 < p.1 := hp.1
    rw [show fva_qpol ω (τ (Fin.last j) - a) x.1 x.2 p.1 p.2 *
        fva_qpol ω (b - τ (Fin.last j)) p.1 p.2 y.1 y.2 * p.1 / D =
        fva_qpol ω (τ (Fin.last j) - a) x.1 x.2 p.1 p.2 *
        (fva_qpol ω (b - τ (Fin.last j)) p.1 p.2 y.1 y.2 / D) * p.1 by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1]
    rfl
  have hm : Measurable (fvx_brj ω τ ((x, y), (a, b))) :=
    (fvx_brj_measurable ω τ).of_uncurry_left
  exact ⟨h0, fvx_of_lintegral_one hm h0 hL⟩

/-! ### Total variation convergence for every `j` -/

/-- **Lemma `lem:bi-corner-bridge`, every `j`, with its final assertion, in total variation.**
For fixed observation times `0 < τ₀ < ⋯ < τ_j < T`, as the endpoints `x, y → 0` in `W` (any
directions) and the bridge start/end times `a → 0`, `b → T`, the bridge densities converge in
`L¹(W^{j+1})` to the excursion density (which is a probability density, `fvx_exc_mass`). -/
theorem fvx_tv_times (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (hτ0 : 0 < τ 0)
    (hτT : τ (Fin.last j) < T) :
    Tendsto (fun w => ∫ z, |fvx_brj ω τ w z - fvx_excj ω T τ z| ∂(fvx_pi ω j))
      (fva2i_L ω T) (𝓝 0) := by
  have hm : ∀ᶠ w in fva2i_L ω T, (∀ᵐ z ∂(fvx_pi ω j), 0 ≤ fvx_brj ω τ w z) ∧
      Integrable (fvx_brj ω τ w) (fvx_pi ω j) ∧ ∫ z, fvx_brj ω τ w z ∂(fvx_pi ω j) = 1 :=
    Filter.mem_of_superset (fva2i_G_mem ω T (τ 0) (τ (Fin.last j)) hτ0 hτT) fun w hw =>
      fvx_brj_mass hCK ω hω1 hω2 τ hτ w.1.1 w.1.2 w.2.1 w.2.2 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  obtain ⟨-, hei, he1⟩ := fvx_exc_mass hCK ω hω1 hω2 T τ hτ hτ0 hτT
  refine fva2b_scheffe (hm.mono fun w h => h.2.1) (hm.mono fun w h => h.1)
    (hm.mono fun w h => by rw [h.2.2, he1]) hei ?_
  filter_upwards [fvx_pi_ae ω j] with z hz
  have h := fva2b_bridge_tendsto_times ω hω1 hω2 T τ z hτ0 (hτ.monotone (Fin.zero_le _)) hτT
    (hz 0) (hz _)
  exact h.mul_const _

end FV
