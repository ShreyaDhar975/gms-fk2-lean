import FV.BrownianExcKernel

/-!
# `fvq_StmtKDShift`, part 1: polar change of variables for the killed-bridge kernel

* `fvqa_lintegral_pi_prod`, `fvqa_pi_withDensity`: products of densities on `Measure.pi`.
* `fvqa_map_polar`, `fvqa_map_polar_pi`: the area-weighted polar measure on the wedge is the
  image of planar Lebesgue measure restricted to `W` (coordinatewise).
* `fvqa_k`: the Cartesian (Lebesgue) killed-bridge density, `fvqa_Kc_eq`: `fvx_Kc` as a
  Lebesgue integral against it, `fvqa_k_mass`: it is a probability density.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

theorem fvqa_lintegral_pi_prod {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (f : Fin n → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → E => ∏ i, f i.succ (y i))
      (hf 0).aemeasurable, ih (fun i => μ i.succ) (fun i => f i.succ)
      (fun i => hf _)]
    · exact (Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply _)).aemeasurable

theorem fvqa_pi_withDensity {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, SigmaFinite (μ i)] (f : Fin n → E → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine (Measure.pi_eq (μ := fun i => (μ i).withDensity (f i)) fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    fvqa_lintegral_pi_prod _ _ hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

lemma fvqa_polar_eq (ω : ℝ) : fva2e_polar ω = volume.restrict (fva2i_W ω) := by
  rw [fva2e_polar, Measure.prod_restrict, Measure.volume_eq_prod]

lemma fvqa_symm_mem (ω : ℝ) {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    polarCoord.symm p ∈ fvx_Wc ω ↔ p ∈ fva2i_W ω := by
  have h1 := polarCoord.map_target hp
  have h2 := polarCoord.right_inv hp
  simp only [fvx_Wc, mem_inter_iff, mem_preimage, h2]
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

theorem fvqa_map_polar (ω : ℝ) (hω2 : ω < π) :
    ((fva2e_polar ω).withDensity fun p => ENNReal.ofReal p.1).map polarCoord.symm =
      volume.restrict (fvx_Wc ω) := by
  ext s hs
  have hWc : MeasurableSet (fvx_Wc ω) := (fvx_Wc_open ω).measurableSet
  have hT : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hW : MeasurableSet (fva2i_W ω) := measurableSet_Ioi.prod measurableSet_Ioo
  have hps := fvx_polarSymm_measurable hs
  rw [Measure.map_apply fvx_polarSymm_measurable hs, withDensity_apply _ hps,
    Measure.restrict_apply hs, fvqa_polar_eq, Measure.restrict_restrict hps,
    ← lintegral_indicator_one (hs.inter hWc), ← lintegral_comp_polarCoord_symm]
  have hsub : polarCoord.symm ⁻¹' s ∩ fva2i_W ω =
      (polarCoord.symm ⁻¹' s ∩ fva2i_W ω) ∩ polarCoord.target :=
    (inter_eq_left.2 (fun p (hp : p ∈ polarCoord.symm ⁻¹' s ∩ fva2i_W ω) =>
      fvx_W_target ω hω2 hp.2)).symm
  rw [hsub, ← Measure.restrict_restrict (hps.inter hW), ← lintegral_indicator (hps.inter hW)]
  refine setLIntegral_congr_fun hT (fun p hp => ?_)
  have hm := fvqa_symm_mem ω hp
  classical
  rw [smul_eq_mul, Set.indicator_apply, Set.indicator_apply]
  simp only [Pi.one_apply, mem_inter_iff, mem_preimage, hm]
  split_ifs <;> simp

/-- Coordinatewise polar change of variables, measure form. -/
theorem fvqa_map_polar_pi (ω : ℝ) (hω2 : ω < π) (j : ℕ) :
    ((fvx_pi ω j).withDensity fun z => ∏ i, ENNReal.ofReal (z i).1).map
        (fun z i => polarCoord.symm (z i)) =
      volume.restrict (univ.pi fun _ : Fin (j + 1) => fvx_Wc ω) := by
  have h1 := fvqa_pi_withDensity (fun _ : Fin (j + 1) => fva2e_polar ω)
    (fun _ p => ENNReal.ofReal p.1) (fun _ => measurable_fst.ennreal_ofReal)
  rw [fvx_pi, ← h1]
  have : ∀ _ : Fin (j + 1), SigmaFinite
      (((fva2e_polar ω).withDensity fun p => ENNReal.ofReal p.1).map polarCoord.symm) :=
    fun _ => by rw [fvqa_map_polar ω hω2]; infer_instance
  rw [Measure.pi_map_pi (hμ := this) (fun _ => fvx_polarSymm_measurable.aemeasurable)]
  simp_rw [fvqa_map_polar ω hω2]
  rw [volume_pi, Measure.restrict_pi_pi]

lemma fvqa_wprod_measurable (j : ℕ) :
    Measurable (fun z : Fin (j + 1) → ℝ × ℝ => ∏ i, ENNReal.ofReal (z i).1) :=
  Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).fst.ennreal_ofReal

/-- Coordinatewise polar change of variables, integral form. -/
theorem fvqa_cv_integral (ω : ℝ) (hω2 : ω < π) (j : ℕ) {g : (Fin (j + 1) → ℝ × ℝ) → ℝ}
    (hg : Measurable g) :
    ∫ z, g (fun i => polarCoord.symm (z i)) * ∏ i, (z i).1 ∂(fvx_pi ω j) =
      ∫ u in univ.pi (fun _ => fvx_Wc ω), g u := by
  rw [← fvqa_map_polar_pi ω hω2 j, integral_map (fvx_polarSymm_pi_measurable j).aemeasurable
    hg.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
    (fvqa_wprod_measurable j) (ae_of_all _ fun z =>
      ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [fvx_pi_ae ω j] with z hz
  rw [ENNReal.toReal_prod, smul_eq_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (ENNReal.toReal_ofReal (hz i).1.le).symm

/-- The Cartesian killed-bridge density (off the wedge product). -/
def fvqa_k0 (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ) (x y : ℝ × ℝ)
    (u : Fin (j + 1) → ℝ × ℝ) : ℝ :=
  fvx_brj ω τ ((polarCoord x, polarCoord y), (a, b)) (fun i => polarCoord (u i)) /
    ∏ i, (polarCoord (u i)).1

/-- The Cartesian killed-bridge density (w.r.t. Lebesgue measure on `(ℝ²)^{j+1}`). -/
def fvqa_k (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ) (x y : ℝ × ℝ) :
    (Fin (j + 1) → ℝ × ℝ) → ℝ :=
  (univ.pi fun _ => fvx_Wc ω).indicator (fvqa_k0 ω τ a b x y)

lemma fvqa_k0_measurable (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ) (x y : ℝ × ℝ) :
    Measurable (fvqa_k0 ω τ a b x y) := by
  unfold fvqa_k0
  have h1 : Measurable (fun u : Fin (j + 1) → ℝ × ℝ =>
      fvx_brj ω τ ((polarCoord x, polarCoord y), (a, b)) (fun i => polarCoord (u i))) :=
    (fvx_brj_measurable ω τ).comp (f := fun u : Fin (j + 1) → ℝ × ℝ =>
      (((polarCoord x, polarCoord y), (a, b)), fun i => polarCoord (u i)))
      (measurable_const.prodMk (fvx_polar_pi_measurable j))
  exact h1.div (Finset.measurable_prod _ fun i _ =>
    (fvx_polarCoord_measurable.comp (measurable_pi_apply i)).fst)

lemma fvqa_WW_meas (ω : ℝ) (j : ℕ) :
    MeasurableSet (univ.pi fun _ : Fin (j + 1) => fvx_Wc ω) :=
  MeasurableSet.univ_pi fun _ => (fvx_Wc_open ω).measurableSet

/-- `fvx_Kc` as a Lebesgue integral against the Cartesian density. -/
theorem fvqa_Kc_eq (ω : ℝ) (hω2 : ω < π) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ)
    {H : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hH : Measurable H) (x y : ℝ × ℝ) :
    fvx_Kc ω τ a b H x y = ∫ u, H u * fvqa_k ω τ a b x y u := by
  have h := fvqa_cv_integral ω hω2 j (g := fun u => H u * fvqa_k0 ω τ a b x y u)
    (hH.mul (fvqa_k0_measurable ω τ a b x y))
  rw [← integral_indicator (fvqa_WW_meas ω j)] at h
  simp_rw [Set.indicator_mul_right] at h
  rw [fvqa_k, ← h, fvx_Kc]
  refine integral_congr_ae ?_
  filter_upwards [fvx_pi_ae ω j] with z hz
  have hz' : (fun i => polarCoord (polarCoord.symm (z i))) = z :=
    funext fun i => polarCoord.right_inv (fvx_W_target ω hω2 (hz i))
  have hp : ∏ i, (z i).1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hz i).1.ne'
  have hz'' : ∀ i, polarCoord (polarCoord.symm (z i)) = z i := fun i => congrFun hz' i
  simp only [fvqa_k0, hz'']
  rw [mul_assoc, div_mul_cancel₀ _ hp]

lemma fvqa_brj_nonneg (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) (x y : ℝ × ℝ) (hx : x ∈ fva2i_W ω) (hy : y ∈ fva2i_W ω)
    (z : Fin (j + 1) → ℝ × ℝ) (hz : ∀ i, z i ∈ fva2i_W ω) :
    0 ≤ fvx_brj ω τ ((x, y), (a, b)) z := by
  have hτl : τ 0 ≤ τ (Fin.last j) := hτ.monotone (Fin.zero_le _)
  unfold fvx_brj
  have h1 := fvx_q_nonneg hCK ω hω1 hω2 (τ 0 - a) (by linarith) x (z 0) hx (hz 0)
  have h2 := fvx_q_nonneg hCK ω hω1 hω2 (b - τ (Fin.last j)) (by linarith) (z (Fin.last j)) y
    (hz _) hy
  have h3 := fvx_q_nonneg hCK ω hω1 hω2 (b - a) (by linarith) x y hx hy
  have h4 := (fvx_mid_ofReal hCK ω hω1 hω2 τ hτ z hz).1
  have h5 : 0 ≤ ∏ i, (z i).1 := Finset.prod_nonneg fun i _ => (hz i).1.le
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg h1 h4) h2) h3) h5

lemma fvqa_k_nonneg (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) (x y : ℝ × ℝ) (hx : x ∈ fvx_Wc ω) (hy : y ∈ fvx_Wc ω)
    (u : Fin (j + 1) → ℝ × ℝ) : 0 ≤ fvqa_k ω τ a b x y u := by
  unfold fvqa_k
  by_cases hu : u ∈ univ.pi fun _ : Fin (j + 1) => fvx_Wc ω
  · rw [indicator_of_mem hu]
    have hu' : ∀ i, polarCoord (u i) ∈ fva2i_W ω := fun i => (hu i (mem_univ _)).2
    exact div_nonneg (fvqa_brj_nonneg hCK ω hω1 hω2 τ hτ a b ha hb _ _ hx.2 hy.2 _ hu')
      (Finset.prod_nonneg fun i _ => (hu' i).1.le)
  · rw [indicator_of_notMem hu]

/-- The Cartesian density is a probability density. -/
lemma fvqa_k_mass (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) (x y : ℝ × ℝ) (hx : x ∈ fvx_Wc ω) (hy : y ∈ fvx_Wc ω) :
    Integrable (fvqa_k ω τ a b x y) ∧ ∫ u, fvqa_k ω τ a b x y u = 1 := by
  have h := fvqa_Kc_eq ω hω2 τ a b (H := fun _ => (1 : ℝ)) measurable_const x y
  have m := fvx_brj_mass hCK ω hω1 hω2 τ hτ _ _ a b hx.2 hy.2 ha hb
  simp only [one_mul] at h
  rw [fvx_Kc] at h
  simp only [one_mul] at h
  rw [m.2.2] at h
  exact ⟨Integrable.of_integral_ne_zero (by rw [← h]; norm_num), h.symm⟩

end FV
