import FV.CompletionTightPath

/-!
# FV result 37: the modulus of continuity of the meander

`fve_B_osc h γ = sup {‖γ s − γ t‖ : |s − t| ≤ h}` on `C([-1,1], ℝ²)` is `2`-Lipschitz, and for a
single probability measure `M̂` the expected clipped modulus `∫ Φ_{h,a} dM̂ → 0` as `h → 0`
(uniform continuity of each path on the compact interval and dominated convergence). This is
the tightness input of Proposition `lc-conditioned-tightness`; no new premise.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV

/-- Pairs of times at distance `≤ h`. -/
def fve_B_pairs (h : ℝ) : Type :=
  {st : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 // |(st.1 : ℝ) - st.2| ≤ h}

/-- The modulus of continuity at scale `h`. -/
def fve_B_osc (h : ℝ) (γ : PathT) : ℝ :=
  ⨆ st : fve_B_pairs h, dist (γ st.1.1) (γ st.1.2)

lemma fve_B_pairs_nonempty {h : ℝ} (hh : 0 ≤ h) : Nonempty (fve_B_pairs h) :=
  ⟨⟨(fve_B_e, fve_B_e), by simpa using hh⟩⟩

lemma fve_B_dist_le (γ : PathT) (s t : Icc (-1 : ℝ) 1) : dist (γ s) (γ t) ≤ 2 * dist γ 0 := by
  have h1 : dist (γ s) 0 ≤ dist γ 0 := by
    simpa using ContinuousMap.dist_apply_le_dist (f := γ) (g := 0) s
  have h2 : dist (γ t) 0 ≤ dist γ 0 := by
    simpa using ContinuousMap.dist_apply_le_dist (f := γ) (g := 0) t
  have := dist_triangle (γ s) 0 (γ t)
  rw [dist_comm 0] at this
  linarith

lemma fve_B_osc_bdd (h : ℝ) (γ : PathT) :
    BddAbove (Set.range fun st : fve_B_pairs h => dist (γ st.1.1) (γ st.1.2)) :=
  ⟨2 * dist γ 0, by rintro _ ⟨st, rfl⟩; exact fve_B_dist_le γ _ _⟩

lemma fve_B_le_osc {h : ℝ} (γ : PathT) (s t : Icc (-1 : ℝ) 1) (hst : |(s : ℝ) - t| ≤ h) :
    dist (γ s) (γ t) ≤ fve_B_osc h γ :=
  le_ciSup (f := fun st : fve_B_pairs h => dist (γ st.1.1) (γ st.1.2)) (fve_B_osc_bdd h γ)
    ⟨(s, t), hst⟩

lemma fve_B_osc_le {h : ℝ} (hh : 0 ≤ h) (γ γ' : PathT) :
    fve_B_osc h γ ≤ fve_B_osc h γ' + 2 * dist γ γ' := by
  have := fve_B_pairs_nonempty hh
  refine ciSup_le fun st => ?_
  have h1 : dist (γ st.1.1) (γ' st.1.1) ≤ dist γ γ' := ContinuousMap.dist_apply_le_dist _
  have h2 : dist (γ' st.1.2) (γ st.1.2) ≤ dist γ γ' := by
    rw [dist_comm γ γ']; exact ContinuousMap.dist_apply_le_dist _
  have h3 := fve_B_le_osc γ' st.1.1 st.1.2 st.2
  have h4 := dist_triangle4 (γ st.1.1) (γ' st.1.1) (γ' st.1.2) (γ st.1.2)
  linarith

lemma fve_B_osc_lip {h : ℝ} (hh : 0 ≤ h) (γ γ' : PathT) :
    |fve_B_osc h γ - fve_B_osc h γ'| ≤ 2 * dist γ γ' := by
  have h1 := fve_B_osc_le hh γ γ'
  have h2 := fve_B_osc_le hh γ' γ
  rw [dist_comm γ' γ] at h2
  rw [abs_le]; constructor <;> linarith

/-- The clipped modulus `Φ_{h,a}(γ) = clip((osc_h γ − a)/a)`. -/
def fve_B_Phi (h a : ℝ) (γ : PathT) : ℝ := fve_B_clip ((fve_B_osc h γ - a) / a)

lemma fve_B_Phi_lip {h a : ℝ} (hh : 0 ≤ h) (ha : 0 < a) :
    LipschitzWith (Real.toNNReal (2 / a)) (fve_B_Phi h a) := by
  refine LipschitzWith.of_dist_le_mul fun γ γ' => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  refine (fve_B_clip_lip _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos ha, sub_sub_sub_cancel_right, div_le_iff₀ ha]
  have := fve_B_osc_lip hh γ γ'
  calc |fve_B_osc h γ - fve_B_osc h γ'| ≤ 2 * dist γ γ' := this
    _ = 2 / a * dist γ γ' * a := by field_simp

lemma fve_B_Phi_one {h a : ℝ} (ha : 0 < a) {γ : PathT} (hγ : 2 * a ≤ fve_B_osc h γ) :
    fve_B_Phi h a γ = 1 :=
  fve_B_clip_one (by rw [le_div_iff₀ ha]; linarith)

/-- **Tightness of a single probability measure**: `∫ Φ_{h,a} dM̂ ≤ τ` for some `h > 0`. -/
theorem fve_B_osc_small (Mhat : Measure PathT) [IsProbabilityMeasure Mhat] {a : ℝ} (ha : 0 < a)
    {τ : ℝ} (hτ : 0 < τ) : ∃ h : ℝ, 0 < h ∧ ∫ γ, fve_B_Phi h a γ ∂Mhat ≤ τ := by
  set hk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hk0 : ∀ k, 0 < hk k := fun k => by positivity
  have hlim : Tendsto (fun k => ∫ γ, fve_B_Phi (hk k) a γ ∂Mhat) atTop (𝓝 (∫ _γ, (0 : ℝ) ∂Mhat)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const 1) (fun k => Eventually.of_forall fun γ => ?_) (Eventually.of_forall
        fun γ => ?_)
    · exact (fve_B_Phi_lip (hk0 k).le ha).continuous.aestronglyMeasurable
    · rw [Real.norm_eq_abs]; unfold fve_B_Phi
      rw [abs_of_nonneg (fve_B_clip_nonneg _)]; exact fve_B_clip_le_one _
    · -- uniform continuity of `γ`
      have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
      have hu := CompactSpace.uniformContinuous_of_continuous γ.continuous
      obtain ⟨d, hd, hdγ⟩ := Metric.uniformContinuous_iff.1 hu a ha
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun k hk' => ?_⟩)
      have hkd : hk k < d := by
        have h1 : 1 / d < (k : ℝ) + 1 := by
          have : (N : ℝ) ≤ k := by exact_mod_cast hk'
          linarith
        rw [div_lt_iff₀ hd] at h1
        simp only [hk]; rw [div_lt_iff₀ (by positivity)]; linarith
      have hosc : fve_B_osc (hk k) γ ≤ a := by
        have := fve_B_pairs_nonempty (hk0 k).le
        refine ciSup_le fun st => (hdγ ?_).le
        rw [Subtype.dist_eq, Real.dist_eq]; exact lt_of_le_of_lt st.2 hkd
      symm
      have : (fve_B_osc (hk k) γ - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      show fve_B_clip _ = 0
      unfold fve_B_clip
      rw [min_eq_right (by linarith), max_eq_left this]
  rw [integral_zero] at hlim
  obtain ⟨k, hk'⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hτ))
  exact ⟨hk k, hk0 k, (hk' k le_rfl).le⟩

end FV
