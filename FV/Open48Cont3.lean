import FV.Open48Cont1

/-!
# FV results 46/48, eq. `ed-meander-comparison`: radial scaling and the box bound

* `fvp_c_pi_map_D`: radial scaling `r ↦ s r` of the polar product measure multiplies it by
  `s^{-(j+1)}`.
* `fvp_c_box_bound`: on the endpoint box, the density ratio is `O(δ^{1+λ/2})`.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

lemma fvp_c_D_measurable (s : ℝ) (j : ℕ) :
    Measurable (fvp_c_D s : (Fin (j + 1) → ℝ × ℝ) → Fin (j + 1) → ℝ × ℝ) := by
  unfold fvp_c_D
  exact Measurable.of_eval fun i =>
    ((measurable_const.mul (measurable_pi_apply i).fst)).prodMk (measurable_pi_apply i).snd

lemma fvp_c_polar_D1 (ω : ℝ) {s : ℝ} (hs : 0 < s) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    fva2e_polar ω ((fun q : ℝ × ℝ => (s * q.1, q.2)) ⁻¹' A) =
      ENNReal.ofReal s⁻¹ * fva2e_polar ω A := by
  have hm : Measurable (fun q : ℝ × ℝ => (s * q.1, q.2)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have key : (fva2e_polar ω).map (fun q : ℝ × ℝ => (s * q.1, q.2)) =
      (Real.toNNReal s⁻¹ • volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 ω)) := by
    symm
    refine Measure.prod_eq fun B₁ B₂ hB₁ hB₂ => ?_
    rw [Measure.map_apply hm (hB₁.prod hB₂)]
    have : (fun q : ℝ × ℝ => (s * q.1, q.2)) ⁻¹' (B₁ ×ˢ B₂) = ((fun x => s * x) ⁻¹' B₁) ×ˢ B₂ := by
      ext q; simp
    rw [this, fva2e_polar, Measure.prod_prod, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.restrict_apply (measurable_const_mul s hB₁), Measure.restrict_apply hB₁]
    have h2 : (fun x => s * x) ⁻¹' B₁ ∩ Ioi 0 = (fun x => s * x) ⁻¹' (B₁ ∩ Ioi 0) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, mul_pos hs h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, pos_of_mul_pos_right h2 hs.le⟩
    rw [h2, Real.volume_preimage_mul_left hs.ne', abs_of_pos (inv_pos.2 hs)]
    rfl
  have := congrArg (fun m => m A) key
  rw [Measure.map_apply hm hA] at this
  rw [this, Measure.prod_smul_left, smul_apply, ENNReal.smul_def, smul_eq_mul, fva2e_polar]
  rfl

/-- **Radial scaling of the polar product measure.** -/
lemma fvp_c_pi_map_D (ω : ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (fvx_pi ω j).map (fvp_c_D s) = ENNReal.ofReal s⁻¹ ^ (j + 1) • fvx_pi ω j := by
  set c := ENNReal.ofReal s⁻¹
  have hc0 : c ≠ 0 := by simp [c, hs]
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : fvx_pi ω j = (c⁻¹ ^ (j + 1)) • (fvx_pi ω j).map (fvp_c_D s) := by
    refine Measure.pi_eq fun B hB => ?_
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (fvp_c_D_measurable s j) (MeasurableSet.univ_pi hB)]
    have : fvp_c_D s ⁻¹' Set.pi univ B =
        Set.pi univ fun i => (fun q : ℝ × ℝ => (s * q.1, q.2)) ⁻¹' B i := by
      ext z; simp [fvp_c_D, Set.mem_pi]
    rw [this, Measure.pi_pi]
    simp only [fvp_c_polar_D1 ω hs (hB _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hc0 hcT, one_pow, one_mul]
  conv_rhs => rw [key]
  rw [smul_smul, ← mul_pow, ENNReal.mul_inv_cancel hc0 hcT, one_pow, one_smul]

/-- The compact set of normalized endpoints `[1/C, C]²`. -/
lemma fvp_c_K_bound (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (C : ℝ) (hC : 1 < C) :
    ∃ K : ℝ, ∀ u ∈ Icc (1 / C) C ×ˢ Icc (1 / C) C,
      exp ((polarCoord (fvx_whiteH p hp0 hp1 u)).1 ^ 2 / 2) /
        fva_hpol (fvx_omega p) (polarCoord (fvx_whiteH p hp0 hp1 u)).1
          (polarCoord (fvx_whiteH p hp0 hp1 u)).2 ≤ K := by
  set ω := fvx_omega p
  set e := fvx_whiteH p hp0 hp1
  have hω : 0 < ω := by linarith [(fvx_omega_range p hp0 hp1).1, pi_pos]
  set S := Icc (1 / C) C ×ˢ Icc (1 / C) C
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hC0 : 0 < 1 / C := by positivity
  have hmaps : ∀ u ∈ S, e u ∈ fvx_Wc ω := fun u hu =>
    (fvx_whiteH_quadrant p hp0 hp1 u).1 ⟨lt_of_lt_of_le hC0 hu.1.1, lt_of_lt_of_le hC0 hu.2.1⟩
  have hP : ContinuousOn (fun u => polarCoord (e u)) S :=
    polarCoord.continuousOn.comp e.continuous.continuousOn (fun u hu => (hmaps u hu).1)
  have hW : ∀ u ∈ S, polarCoord (e u) ∈ Ioi 0 ×ˢ Ioo 0 ω := fun u hu => (hmaps u hu).2
  have hF : ContinuousOn (fun u => exp ((polarCoord (e u)).1 ^ 2 / 2) /
      fva_hpol ω (polarCoord (e u)).1 (polarCoord (e u)).2) S := by
    unfold fva_hpol
    refine ContinuousOn.div ?_ ?_ fun u hu => (fvp_c_hpol_pos hω (hW u hu).1 (hW u hu).2).ne'
    · exact continuous_exp.comp_continuousOn ((hP.fst.pow 2).div_const 2)
    · refine ContinuousOn.mul (hP.fst.rpow_const fun u hu => Or.inl (hW u hu).1.ne') ?_
      exact continuous_sin.comp_continuousOn (continuousOn_const.mul hP.snd)
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn hF
  exact ⟨K, fun u hu => (le_abs_self _).trans (hK u hu)⟩

/-- **The box bound**: for `x` with `x/√(1−δ) ∈ [σ/C, Cσ]²` (`σ = √(δ/(1−δ))`), the density
ratio `(1−δ)^{λ/2} δ^{1+λ} e^{|Ax|²/(2δ)} / h(Ax)` is at most `K δ^{1+λ/2}`. -/
lemma fvp_c_box_bound (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (C : ℝ) (hC : 1 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x : ℝ × ℝ,
      (√(1 - δ))⁻¹ • x ∈ fvp_box (fve_B_sig δ) C →
      √(1 - δ) ^ fva_lam (fvx_omega p) * δ ^ (1 + fva_lam (fvx_omega p)) *
        exp ((polarCoord (fvx_whiteH p hp0 hp1 x)).1 ^ 2 / (2 * δ)) /
        fva_hpol (fvx_omega p) (polarCoord (fvx_whiteH p hp0 hp1 x)).1
          (polarCoord (fvx_whiteH p hp0 hp1 x)).2 ≤
        K * δ ^ (1 + fva_lam (fvx_omega p) / 2) := by
  set ω := fvx_omega p
  set e := fvx_whiteH p hp0 hp1
  set L := fva_lam ω
  have hω : 0 < ω := by linarith [(fvx_omega_range p hp0 hp1).1, pi_pos]
  have hL : 0 ≤ L := by unfold L fva_lam; positivity
  obtain ⟨K, hK⟩ := fvp_c_K_bound p hp0 hp1 C hC
  have hC0 : 0 < C := by linarith
  refine ⟨max K 0, le_max_right _ _, fun δ hδ0 hδ1 x hx => ?_⟩
  set a := 1 - δ
  have ha : 0 < a := by unfold a; linarith
  have hsa : 0 < √a := sqrt_pos.2 ha
  have hsd : 0 < √δ := sqrt_pos.2 hδ0
  set u := (√δ)⁻¹ • x with hu_def
  have hxu : x = √δ • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ hsd.ne', one_smul]
  have hσ : fve_B_sig δ = √δ / √a := by unfold fve_B_sig; rw [sqrt_div hδ0.le]
  -- `u ∈ [1/C, C]²`
  have hcoord : ∀ v : ℝ, (√a)⁻¹ * v ∈ Icc (fve_B_sig δ / C) (C * fve_B_sig δ) →
      (√δ)⁻¹ * v ∈ Icc (1 / C) C := by
    intro v hv
    rw [hσ] at hv
    obtain ⟨h1, h2⟩ := hv
    have e1 : (√δ)⁻¹ * v = ((√a)⁻¹ * v) * (√a / √δ) := by field_simp
    rw [e1]
    constructor
    · calc 1 / C = (√δ / √a / C) * (√a / √δ) := by field_simp
        _ ≤ _ := by gcongr
    · calc _ ≤ (C * (√δ / √a)) * (√a / √δ) := by gcongr
        _ = C := by field_simp
  have huS : u ∈ Icc (1 / C) C ×ˢ Icc (1 / C) C :=
    ⟨hcoord x.1 hx.1, hcoord x.2 hx.2⟩
  have hmaps : e u ∈ fvx_Wc ω := (fvx_whiteH_quadrant p hp0 hp1 u).1
    ⟨lt_of_lt_of_le (by positivity) huS.1.1, lt_of_lt_of_le (by positivity) huS.2.1⟩
  set R := (polarCoord (e u)).1
  set Θ := (polarCoord (e u)).2
  have hR : 0 < R := hmaps.2.1
  have hpos : 0 < fva_hpol ω R Θ := fvp_c_hpol_pos hω hR hmaps.2.2
  have hpe : polarCoord (e x) = (√δ * R, Θ) := by
    rw [hxu, fvp_c_white_smul, fvp_c_polar_smul hsd]
  rw [hpe]
  simp only
  have hh : fva_hpol ω (√δ * R) Θ = δ ^ (L / 2) * fva_hpol ω R Θ := by
    unfold fva_hpol
    simp only [L]
    rw [mul_rpow hsd.le hR.le, sqrt_eq_rpow, ← rpow_mul hδ0.le]
    ring_nf
  have hex : (√δ * R) ^ 2 / (2 * δ) = R ^ 2 / 2 := by
    rw [mul_pow, sq_sqrt hδ0.le]; field_simp
  rw [hh, hex]
  have hdp : δ ^ (1 + L) = δ ^ (1 + L / 2) * δ ^ (L / 2) := by
    rw [← rpow_add hδ0]; ring_nf
  have hF := hK u huS
  have hF0 : 0 ≤ exp (R ^ 2 / 2) / fva_hpol ω R Θ := by positivity
  have ha1 : √a ^ L ≤ 1 := rpow_le_one hsa.le (sqrt_le_one.2 (by unfold a; linarith)) hL
  have hδL : 0 < δ ^ (L / 2) := rpow_pos_of_pos hδ0 _
  calc √a ^ L * δ ^ (1 + L) * exp (R ^ 2 / 2) / (δ ^ (L / 2) * fva_hpol ω R Θ)
      = √a ^ L * δ ^ (1 + L / 2) * (exp (R ^ 2 / 2) / fva_hpol ω R Θ) := by
        rw [hdp]; field_simp
    _ ≤ 1 * δ ^ (1 + L / 2) * max K 0 := by
        gcongr
        exact hF.trans (le_max_left _ _)
    _ = max K 0 * δ ^ (1 + L / 2) := by ring

end FV
