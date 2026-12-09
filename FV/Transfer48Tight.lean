import FV.Transfer48Osc
import FV.Transfer48Mix

/-!
# FV result 48, item (1): tightness of `W_n` under `ℚ_n`

Proof of Prop. `fv-transfer` (l.4689-4766): on the good event `G_{n,q}` of Prop. 38, the law of
the interior block path `B_v = fvu_V` is a mixture of the small-boundary laws `fvu_nu`
(`fvu_mixture`, from Lemma `er-selected`), whose moduli of continuity are uniformly controlled
(`fvu_blockOsc_of_37`, from result 37). The coupling eq. `fv-path-coupling` (`fvu_Coupling`)
transfers this control to `W_n`, and `fvu_tight_of_osc` (Arzelà–Ascoli) gives tightness.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- **Eq. `fv-path-coupling`** (l.4760): `‖W_n - B_v‖_∞ → 0` in `ℚ_n`-probability on
`G_{n,q}`. -/
def fvu_Coupling (p : unitInterval) (ξ a ε a' : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun n => fvt_Q p n (fvu_G n ξ a ε a' ∩
    {X | ∃ s, δ < ‖fvt_W n X s - fvu_V n ξ a X s‖})) atTop (𝓝 0)

/-- The conclusion of Prop. 38 (`fvl_large_block'`), with `r_n = ⌊n^ξ⌋₊`. -/
def fvu_Hyp38 (p : unitInterval) (ξ : ℝ) : Prop :=
  ∀ q > 0, ∃ a ε a' : ℝ, 0 < a ∧ 0 < ε ∧ 0 < a' ∧ ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (1 - q) * mu p (GMS.FK2.EmptyEvent n) ≤
      mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_LB (2*n) ⌊(n:ℝ)^ξ⌋₊ a ε ξ a' X})

lemma fvu_V_zero (n : ℕ) (ξ a : ℝ) (X : Seq) : fvu_V n ξ a X fvu_zero = 0 := by
  have h0 : ((fvt_lin 0 (-1) fvu_zero : Icc (-1 : ℝ) 1) : ℝ) = 0 := by
    simp only [fvt_lin, fvu_zero, ContinuousMap.coe_mk, mul_zero, add_zero]
    exact congrArg Subtype.val (Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩)
  simp only [fvu_V, fvt_B, ContinuousMap.comp_apply, GMS.ZnPath, GMS.LmapC,
    ContinuousMap.coe_mk, rescaledPath, h0, zero_div, interpSum, clamp01, Aint, Dwalk, Cwalk,
    walk]
  simp [GMS.Lmap]

lemma fvu_W_meas (n : ℕ) : Measurable (fvt_W n) :=
  (ContinuousMap.compRightContinuousMap (ℝ × ℝ) (fvt_lin 1 (-1))).continuous.measurable.comp
    (GMS.PS.measurable_ZnPath_T (2 * n) 1)

lemma fvu_lOK_of {ξ a' : ℝ} (hξ : 0 ≤ ξ) (ha : 0 < a') {M l : ℕ} (hM : 1 ≤ M)
    (h1 : a' * (M : ℝ) ^ (ξ / 2) ≤ l) (h2 : (l : ℝ) ≤ (M : ℝ) ^ (ξ / 2) / a') :
    fve_lOK ξ (a' / 2) M l := by
  have hx : 1 ≤ (M : ℝ) ^ (ξ / 2) := Real.one_le_rpow (by exact_mod_cast hM) (by linarith)
  have hL : ((fve_L ξ M : ℕ) : ℝ) ≤ (M : ℝ) ^ (ξ / 2) := Nat.floor_le (by linarith)
  have hL2 : (M : ℝ) ^ (ξ / 2) < (fve_L ξ M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL1 : (1 : ℝ) ≤ fve_L ξ M := by
    have : 1 ≤ fve_L ξ M := Nat.le_floor (by exact_mod_cast hx)
    exact_mod_cast this
  constructor
  · nlinarith
  · rw [div_div_eq_mul_div, le_div_iff₀ ha]
    rw [le_div_iff₀ ha] at h2
    nlinarith

lemma fvu_r_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (n : ℕ) : fvu_r ξ n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fvu_r, Real.zero_rpow hξ0.ne']
  · apply Nat.floor_le_of_le
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (n : ℝ) ^ ξ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le this hξ1
      _ = n := Real.rpow_one _

/-- The mixture bound: if every admissible component gives `A` mass `≤ c`, then
`μ(G ∩ {B_v ∈ A}) ≤ c μ(G)`. -/
lemma fvu_mix_bound (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) (ξ a ε a' : ℝ)
    {A : Set (fvx_E 1)} (hA : MeasurableSet A) (c : ℝ≥0∞)
    (hc : ∀ M l : ℕ, 2 * n ≤ M + fvu_r ξ n → 1 ≤ M → a' * (M : ℝ) ^ (ξ / 2) ≤ l →
      (l : ℝ) ≤ (M : ℝ) ^ (ξ / 2) / a' → mu p (fve_E ξ ε M l) ≠ 0 →
      fvu_nu p ξ ε M l A ≤ c) :
    mu p (fvu_G n ξ a ε a' ∩ fvu_V n ξ a ⁻¹' A) ≤ c * mu p (fvu_G n ξ a ε a') := by
  obtain ⟨s, w, hs, heq⟩ := fvu_mixture p n hn ξ a ε a'
  have hV := fvu_V_meas n ξ a
  have key : ∀ B : Set (fvx_E 1), MeasurableSet B →
      mu p (fvu_G n ξ a ε a' ∩ fvu_V n ξ a ⁻¹' B) = ∑ k ∈ s, w k * fvu_nu p ξ ε k.1 k.2 B := by
    intro B hB
    have := congrArg (fun m : Measure (fvx_E 1) => m B) heq
    simp only [Measure.map_apply hV hB, Measure.restrict_apply (hV hB),
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at this
    rw [inter_comm]; exact this
  have hone : ∀ k ∈ s, fvu_nu p ξ ε k.1 k.2 univ = 1 := by
    intro k hk
    have := (hs k hk).2.2.2.2.2
    haveI := cond_isProbabilityMeasure (μ := mu p) this
    rw [fvu_nu, Measure.map_apply (fvu_B_meas _) MeasurableSet.univ, preimage_univ]
    exact measure_univ
  rw [key A hA, show fvu_G n ξ a ε a' = fvu_G n ξ a ε a' ∩ fvu_V n ξ a ⁻¹' univ by simp,
    key univ MeasurableSet.univ, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hs k hk
  rw [hone k hk, mul_one, mul_comm]
  gcongr
  exact hc _ _ h1 h2 h4 h5 h6

/-- `ℚ_n(G ∩ T) ≤ μ(E_n)⁻¹ μ(G ∩ T)` (as `G ⊆ E_n`). -/
lemma fvu_Q_G (p : unitInterval) (n : ℕ) (ξ a ε a' : ℝ) (T : Set Seq) :
    fvt_Q p n (fvu_G n ξ a ε a' ∩ T) =
      (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p (fvu_G n ξ a ε a' ∩ T) := by
  rw [fvt_Q, cond_apply (fve_ep_meas_empty n)]
  congr 2
  ext X; simp only [mem_inter_iff, fvu_G, mem_setOf_eq]; tauto

/-- `ℚ_n(G^c) ≤ q` under the conclusion of Prop. 38. -/
lemma fvu_Q_Gc (p : unitInterval) {n : ℕ} {ξ a ε a' q : ℝ}
    (h : ENNReal.ofReal (1 - q) * mu p (GMS.FK2.EmptyEvent n) ≤
      mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_LB (2*n) ⌊(n:ℝ)^ξ⌋₊ a ε ξ a' X})) :
    fvt_Q p n (fvu_G n ξ a ε a')ᶜ ≤ ENNReal.ofReal q := by
  set E := GMS.FK2.EmptyEvent n
  by_cases hE : mu p E = 0
  · rw [fvt_Q, cond_apply (fve_ep_meas_empty n),
      measure_mono_null inter_subset_left hE, mul_zero]
    exact bot_le
  have hG := fvu_G_meas n ξ a ε a'
  have hfin : fvt_Q p n univ ≤ 1 := by
    rw [fvt_Q]; haveI := cond_isProbabilityMeasure (μ := mu p) hE; exact prob_le_one
  have hGq : ENNReal.ofReal (1 - q) ≤ fvt_Q p n (fvu_G n ξ a ε a') := by
    have := fvu_Q_G p n ξ a ε a' univ
    rw [inter_univ] at this
    rw [this]
    have hEt : mu p E ≠ ⊤ := measure_ne_top _ _
    calc ENNReal.ofReal (1 - q) = (mu p E)⁻¹ * (ENNReal.ofReal (1 - q) * mu p E) := by
          rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hE hEt, one_mul]
      _ ≤ _ := by gcongr; exact h
  haveI : IsFiniteMeasure (fvt_Q p n) := by rw [fvt_Q]; infer_instance
  rw [measure_compl hG (measure_ne_top _ _)]
  calc fvt_Q p n univ - fvt_Q p n (fvu_G n ξ a ε a') ≤ 1 - ENNReal.ofReal (1 - q) :=
        tsub_le_tsub hfin hGq
    _ ≤ ENNReal.ofReal q := by
        rw [tsub_le_iff_right]
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (q + (1 - q)) := by simp
          _ ≤ _ := ENNReal.ofReal_add_le

/-- **Result 48, item (1)** (tightness), from Prop. 38 (`h38`), the block modulus (`hB`, i.e.
result 37 via `fvu_blockOsc_of_37`) and the coupling eq. `fv-path-coupling` (`hC`). -/
theorem fvu_tight (p : unitInterval) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (h38 : fvu_Hyp38 p ξ)
    (hB : ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → 0 < ε₁ → fvu_BlockOsc p ξ ε₀ ε₁)
    (hC : ∀ a ε a' : ℝ, 0 < a → 0 < ε → 0 < a' → fvu_Coupling p ξ a ε a') :
    fvt_TightAlong (fvt_Q p) fvt_W := by
  haveI : ∀ n, IsFiniteMeasure (fvt_Q p n) := fun n => by rw [fvt_Q]; infer_instance
  refine fvu_tight_of_osc (fvt_Q p) fvt_W fvu_W_meas ?_ ?_
  · intro ε hε
    obtain ⟨a, ε₁, a', ha, hε₁, ha', hev⟩ := h38 (ε / 2) (by linarith)
    have hc := ENNReal.tendsto_nhds_zero.1 (hC a ε₁ a' ha hε₁ ha' 1 one_pos)
      (ENNReal.ofReal (ε / 2)) (by simp; linarith)
    obtain ⟨n₀, hn₀⟩ := (hev.and hc).exists_forall_of_atTop
    refine ⟨1, n₀, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hn₀ n hn
    have hsub : {X | 1 < ‖fvt_W n X fvu_zero‖} ⊆ (fvu_G n ξ a ε₁ a')ᶜ ∪
        (fvu_G n ξ a ε₁ a' ∩ {X | ∃ s, 1 < ‖fvt_W n X s - fvu_V n ξ a X s‖}) := by
      intro X hX
      by_cases hG : X ∈ fvu_G n ξ a ε₁ a'
      · right; refine ⟨hG, fvu_zero, ?_⟩
        rw [fvu_V_zero, sub_zero]; exact hX
      · left; exact hG
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (fvu_Q_Gc p h1) h2
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  · intro ε δ hε hδ
    obtain ⟨a, ε₁, a', ha, hε₁, ha', hev⟩ := h38 (ε / 3) (by linarith)
    obtain ⟨η, hη, M₀, hM₀⟩ := hB (a' / 2) ε₁ (by linarith) hε₁ (ε / 3) (δ / 3) (by linarith)
      (by linarith)
    have hc := ENNReal.tendsto_nhds_zero.1 (hC a ε₁ a' ha hε₁ ha' (δ / 3) (by linarith))
      (ENNReal.ofReal (ε / 3)) (by simp; linarith)
    obtain ⟨n₀, hn₀⟩ := (hev.and hc).exists_forall_of_atTop
    refine ⟨η, hη, max n₀ (max M₀ 1), fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hn₀ n (le_of_max_le_left hn)
    have hnM : M₀ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
    have hn1 : 1 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    set G := fvu_G n ξ a ε₁ a'
    set A : Set (fvx_E 1) := {w | ¬ fvu_OscLe w η (δ / 3)}
    have hA : MeasurableSet A := (fvu_oa_osc_closed η (δ / 3)).measurableSet.compl
    have hsub : {X | ¬ fvu_OscLe (fvt_W n X) η δ} ⊆ Gᶜ ∪ (G ∩ fvu_V n ξ a ⁻¹' A) ∪
        (G ∩ {X | ∃ s, δ / 3 < ‖fvt_W n X s - fvu_V n ξ a X s‖}) := by
      intro X hX
      by_contra hc
      simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_preimage, mem_setOf_eq, A,
        not_or, not_and, not_not, not_exists, not_lt] at hc
      obtain ⟨⟨hG, hO⟩, hD⟩ := hc
      have hG' : X ∈ G := hG
      apply hX
      intro s t hst
      have e1 := hD hG' s
      have e2 := hD hG' t
      have e3 := hO hG' s t hst
      calc ‖fvt_W n X s - fvt_W n X t‖ ≤ ‖fvt_W n X s - fvu_V n ξ a X s‖ +
            ‖fvu_V n ξ a X s - fvu_V n ξ a X t‖ + ‖fvu_V n ξ a X t - fvt_W n X t‖ := by
            have := norm_sub_le_norm_sub_add_norm_sub (fvt_W n X s) (fvu_V n ξ a X s)
              (fvt_W n X t)
            have h' := norm_sub_le_norm_sub_add_norm_sub (fvu_V n ξ a X s) (fvu_V n ξ a X t)
              (fvt_W n X t)
            linarith
        _ ≤ δ / 3 + δ / 3 + δ / 3 := by
            rw [norm_sub_rev (fvu_V n ξ a X t)]; linarith
        _ = δ := by ring
    have hmix : fvt_Q p n (G ∩ fvu_V n ξ a ⁻¹' A) ≤ ENNReal.ofReal (ε / 3) := by
      rw [fvu_Q_G]
      have hb := fvu_mix_bound p hn1 ξ a ε₁ a' hA (ENNReal.ofReal (ε / 3))
        (fun M l h1 h2 h4 h5 h6 => by
          rw [fvu_nu, Measure.map_apply (fvu_B_meas _) hA]
          refine hM₀ M ?_ l (fvu_lOK_of hξ0.le ha' h2 h4 h5)
          have := fvu_r_le hξ0 hξ1.le n
          omega)
      have hGE : mu p G ≤ mu p (GMS.FK2.EmptyEvent n) := measure_mono inter_subset_left
      calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p (G ∩ fvu_V n ξ a ⁻¹' A)
          ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * (ENNReal.ofReal (ε / 3) * mu p G) := by gcongr
        _ ≤ ENNReal.ofReal (ε / 3) := by
            rw [mul_comm (ENNReal.ofReal _), ← mul_assoc]
            by_cases hE : mu p (GMS.FK2.EmptyEvent n) = 0
            · have : mu p G = 0 := le_antisymm (hGE.trans hE.le) bot_le
              simp [this]
            calc (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p G * ENNReal.ofReal (ε / 3)
                ≤ (mu p (GMS.FK2.EmptyEvent n))⁻¹ * mu p (GMS.FK2.EmptyEvent n) *
                    ENNReal.ofReal (ε / 3) := by gcongr
              _ = _ := by rw [ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul]
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ fvt_Q p n Gᶜ + fvt_Q p n (G ∩ fvu_V n ξ a ⁻¹' A) + _ :=
          add_le_add_left (measure_union_le _ _) _
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
          add_le_add (add_le_add (fvu_Q_Gc p h1) hmix) h2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

end FV
