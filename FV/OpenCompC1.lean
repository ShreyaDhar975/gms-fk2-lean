import FV.OpenComp0

/-!
# FV `fvp_g_OpenComp`: convergence of the reference block paths

`fvz_c_path`: if `Zⁿ[Xs n] → Zh` uniformly on compacts of `(-∞,0]`, then the rescaled backwards
meander paths of the histories of length `m = ⌊(1-δ)N⌋₊`, read in the reference coupling at
index `n = ⌊θN⌋₊`, converge to `fvz_U θ δ Zh` in `C([0,1],ℝ²)`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.PS

lemma fvz_c_Zfull_scale {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (X : Seq) (t : ℝ) :
    Zfull m X t = √((n : ℝ) / m) • Zfull n X (t * m / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Zfull_eq_lin hm, Zfull_eq_lin hn, ← Lmap_smul, smul_smul]
  congr 2
  · rw [Real.sqrt_div' _ hm0.le]
    field_simp
  · field_simp

lemma fvz_c_Phi_apply (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) (X : Seq)
    (s : Icc (0 : ℝ) 1) :
    fvp_Phi δ (fvp_d_gam m (GMS.FS.tr 1 X)) s =
      √(1 - δ) • Zfull m X (-(min (s : ℝ) (1 - δ)) / (1 - δ)) := by
  have h1 : 0 < 1 - δ := by linarith
  have hr0 : 0 ≤ min (s : ℝ) (1 - δ) := le_min s.2.1 h1.le
  have hr1 : min (s : ℝ) (1 - δ) / (1 - δ) ≤ 1 := by
    rw [div_le_one h1]; exact min_le_right _ _
  have hr0' : 0 ≤ min (s : ℝ) (1 - δ) / (1 - δ) := div_nonneg hr0 h1.le
  have etr : GMS.FS.tr (-1) (GMS.FS.tr 1 X) = X := by funext k; simp [GMS.FS.tr]
  simp only [fvp_Phi, fvp_d_gam, ContinuousMap.coe_mk, etr]
  congr 1
  rw [negHalf_apply, Zfull_eq]
  congr 1
  have hmem : -(min (s : ℝ) (1 - δ) / (1 - δ)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [XA.rhoN, fvp_negT, ContinuousMap.coe_mk, projIcc_of_mem _ hmem]
  rw [min_eq_left (by linarith)]
  ring

lemma fvz_c_U_apply {θ δ : ℝ} {Zh : ℝ → ℝ × ℝ} (hZ : Continuous Zh) (s : Icc (0 : ℝ) 1) :
    fvz_U θ δ Zh s = √θ • Zh (-(min (s : ℝ) (1 - δ)) / θ) := by
  simp [fvz_U, hZ]

/-- **Convergence of the reference block paths.** -/
theorem fvz_c_path {Xs : ℕ → Seq} {Zh : ℝ → ℝ × ℝ} (hZ : Continuous Zh)
    (h1 : ∀ T : ℝ, TendstoUniformlyOn (fun n => Zfull n (Xs n)) Zh atTop (Icc (-T) 0))
    {θ δ : ℝ} (hθ : 0 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => fvp_Phi δ (fvp_d_gam (fve_m δ (N j)) (GMS.FS.tr 1 (Xs ⌊θ * N j⌋₊))))
      atTop (𝓝 (fvz_U θ δ Zh)) := by
  have h1δ : 0 < 1 - δ := by linarith
  set n : ℕ → ℕ := fun j => ⌊θ * N j⌋₊ with hn_def
  set m : ℕ → ℕ := fun j => ⌊(1 - δ) * N j⌋₊ with hm_def
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hnN : Tendsto (fun j => (n j : ℝ) / N j) atTop (𝓝 θ) :=
    (tendsto_nat_floor_mul_div_atTop hθ.le).comp hNr
  have hmN : Tendsto (fun j => (m j : ℝ) / N j) atTop (𝓝 (1 - δ)) :=
    (tendsto_nat_floor_mul_div_atTop h1δ.le).comp hNr
  have hnT : Tendsto n atTop atTop :=
    (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop' hθ)).comp hNr
  have hmT : Tendsto m atTop atTop :=
    (tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop' h1δ)).comp hNr
  -- the scalars
  have hev1 : ∀ᶠ j in atTop, 1 ≤ n j ∧ 1 ≤ m j :=
    (hnT.eventually_ge_atTop 1).and (hmT.eventually_ge_atTop 1)
  have hNpos : ∀ᶠ j in atTop, (0 : ℝ) < N j :=
    hNr.eventually_gt_atTop 0
  set c : ℕ → ℝ := fun j => √(1 - δ) * √((n j : ℝ) / m j) with hc_def
  set k : ℕ → ℝ := fun j => (m j : ℝ) / ((1 - δ) * n j) with hk_def
  have hnm : Tendsto (fun j => (n j : ℝ) / m j) atTop (𝓝 (θ / (1 - δ))) := by
    refine (hnN.div hmN h1δ.ne').congr' ?_
    filter_upwards [hNpos] with j hj
    simp only [Pi.div_apply]
    field_simp
  have hc : Tendsto c atTop (𝓝 √θ) := by
    have h2 : Tendsto c atTop (𝓝 (√(1 - δ) * √(θ / (1 - δ)))) :=
      tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp hnm)
    rwa [Real.sqrt_div' _ h1δ.le, mul_div_cancel₀ _ (Real.sqrt_pos.2 h1δ).ne'] at h2
  have hk : Tendsto k atTop (𝓝 (1 / θ)) := by
    have h2 : Tendsto (fun j => 1 / ((1 - δ) * ((n j : ℝ) / m j))) atTop
        (𝓝 (1 / ((1 - δ) * (θ / (1 - δ))))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul hnm)
        (by rw [mul_div_cancel₀ _ h1δ.ne']; exact hθ.ne')
    rw [mul_div_cancel₀ _ h1δ.ne'] at h2
    refine h2.congr fun j => ?_
    simp only [k]
    rcases eq_or_ne (n j : ℝ) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (m j : ℝ) 0 with h0' | h0'
    · simp [h0']
    field_simp
  -- uniform continuity and bound of `Zh` on `[-T,0]`
  set T : ℝ := 2 / θ + 1 with hT
  have hTpos : 0 < T := by positivity
  have hKc : IsCompact (Icc (-T) 0) := isCompact_Icc
  have huc := hKc.uniformContinuousOn_of_continuous hZ.continuousOn
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hZ.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose the auxiliary tolerances
  have hsθ : 0 < √θ := Real.sqrt_pos.2 hθ
  set ε' : ℝ := ε / (4 * (√θ + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'0
  have hUc := Metric.tendstoUniformlyOn_iff.1 (h1 T) ε' hε'0
  have hcB : ∀ᶠ j in atTop, |c j - √θ| * (|B| + 1) < ε / 4 := by
    have : Tendsto (fun j => |c j - √θ| * (|B| + 1)) atTop (𝓝 (|√θ - √θ| * (|B| + 1))) :=
      ((hc.sub tendsto_const_nhds).abs).mul_const _
    rw [sub_self, abs_zero, zero_mul] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hcle : ∀ᶠ j in atTop, c j ≤ √θ + 1 :=
    hc.eventually (ge_mem_nhds (by linarith))
  have hkη : ∀ᶠ j in atTop, |k j - 1 / θ| < η :=
    (Metric.tendsto_nhds.1 hk) η hη
  have hkle : ∀ᶠ j in atTop, k j ≤ 2 / θ :=
    hk.eventually (ge_mem_nhds (by
      rw [div_lt_div_iff_of_pos_right hθ]; norm_num))
  have hk0 : ∀ᶠ j in atTop, 0 ≤ k j := Eventually.of_forall fun j => by
    simp only [k]; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hev1.and (hcB.and (hcle.and (hkη.and (hkle.and
    (hk0.and (hnT.eventually hUc)))))))
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨⟨hn1, hm1⟩, hcBj, hclej, hkηj, hklej, hk0j, hUj⟩ := hJ j hj
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (show (0 : ℝ) ≤ 3 * (ε / 4) by positivity)).2
    fun s => ?_) (by linarith : 3 * (ε / 4) < ε)
  set r : ℝ := min (s : ℝ) (1 - δ)
  have hr0 : 0 ≤ r := le_min s.2.1 h1δ.le
  have hr1 : r ≤ 1 := (min_le_left _ _).trans s.2.2
  set t : ℝ := -r / θ
  set tj : ℝ := -r * k j
  have htI : t ∈ Icc (-T) 0 := by
    refine ⟨?_, ?_⟩
    · simp only [t, hT]
      rw [neg_div, neg_le_neg_iff]
      calc r / θ ≤ 1 / θ := div_le_div_of_nonneg_right hr1 hθ.le
        _ ≤ 2 / θ + 1 := by
          have : 1 / θ ≤ 2 / θ := div_le_div_of_nonneg_right (by norm_num) hθ.le
          linarith
    · simp only [t]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le
  have htjI : tj ∈ Icc (-T) 0 := by
    refine ⟨?_, ?_⟩
    · simp only [tj, hT]
      have : r * k j ≤ 2 / θ := by
        calc r * k j ≤ 1 * (2 / θ) := mul_le_mul hr1 hklej hk0j zero_le_one
          _ = 2 / θ := one_mul _
      linarith
    · simp only [tj]; nlinarith
  have hdt : dist tj t < η := by
    rw [Real.dist_eq]
    have e : tj - t = -r * (k j - 1 / θ) := by simp only [tj, t]; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg hr0]
    calc r * |k j - 1 / θ| ≤ 1 * |k j - 1 / θ| :=
          mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ < η := by rw [one_mul]; exact hkηj
  -- the value of the block path
  have eL : fvp_Phi δ (fvp_d_gam (fve_m δ (N j)) (GMS.FS.tr 1 (Xs (n j)))) s =
      c j • Zfull (n j) (Xs (n j)) tj := by
    rw [fvz_c_Phi_apply δ hδ0 hδ1, fve_m, fvz_c_Zfull_scale hn1 hm1, smul_smul]
    congr 2
    have hn0 : (0 : ℝ) < n j := by exact_mod_cast hn1
    simp only [tj, k, r, m]
    field_simp
  rw [eL, fvz_c_U_apply hZ]
  have hZtj : ‖Zh tj‖ ≤ |B| := (hB tj htjI).trans (le_abs_self B)
  have e3 : c j • Zfull (n j) (Xs (n j)) tj - √θ • Zh t =
      c j • (Zfull (n j) (Xs (n j)) tj - Zh tj) + (c j - √θ) • Zh tj + √θ • (Zh tj - Zh t) := by
    simp only [smul_sub, sub_smul]; abel
  have hc0 : 0 ≤ c j := by simp only [c]; positivity
  rw [dist_eq_norm, e3]
  have hA : ‖c j • (Zfull (n j) (Xs (n j)) tj - Zh tj)‖ ≤ ε / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hc0]
    have := (hUj tj htjI).le
    rw [dist_comm, dist_eq_norm] at this
    calc c j * ‖Zfull (n j) (Xs (n j)) tj - Zh tj‖ ≤ (√θ + 1) * ε' :=
          mul_le_mul hclej this (norm_nonneg _) (by positivity)
      _ ≤ ε / 4 := by
          rw [hε']; field_simp; nlinarith [hε]
  have hB' : ‖(c j - √θ) • Zh tj‖ ≤ ε / 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |c j - √θ| * ‖Zh tj‖ ≤ |c j - √θ| * (|B| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ ε / 4 := hcBj.le
  have hC : ‖√θ • (Zh tj - Zh t)‖ ≤ ε / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hsθ.le]
    have := (hηu tj htjI t htI hdt).le
    rw [dist_eq_norm] at this
    calc √θ * ‖Zh tj - Zh t‖ ≤ (√θ + 1) * ε' :=
          mul_le_mul (by linarith) this (norm_nonneg _) (by positivity)
      _ ≤ ε / 4 := by
          rw [hε']; field_simp; nlinarith [hε]
  calc _ ≤ ‖c j • (Zfull (n j) (Xs (n j)) tj - Zh tj)‖ + ‖(c j - √θ) • Zh tj‖ +
        ‖√θ • (Zh tj - Zh t)‖ := norm_add₃_le
    _ ≤ 3 * (ε / 4) := by linarith

end FV
