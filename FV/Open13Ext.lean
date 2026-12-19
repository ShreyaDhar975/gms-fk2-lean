import FV.Open13Fdd

/-!
# Laws on `C([0,1], ℝ²)` vanishing at `0` are determined by cylinders ending at time `1`
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- The point `0` of `[0,1]`. -/
def fvr_z0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

/-- The point `1` of `[0,1]`. -/
def fvr_o1 : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- Two finite measures on `C([0,1], ℝ²)` with `g 0 = 0` a.s. that agree on the cylinders
`{g | g(τ_i) ∈ S_i}` for strictly increasing times `0 < τ₀ < ⋯ < τ_j = 1` are equal. -/
theorem fvr_ext1 {m m' : Measure (fvx_E 1)} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h0 : ∀ᵐ g ∂m, g fvr_z0 = 0) (h0' : ∀ᵐ g ∂m', g fvr_z0 = 0)
    (hcyl : ∀ (j : ℕ) (τ : Fin (j + 1) → Icc (0 : ℝ) 1), StrictMono τ → 0 < (τ 0 : ℝ) →
      τ (Fin.last j) = fvr_o1 → ∀ S : Fin (j + 1) → Set (ℝ × ℝ), (∀ i, MeasurableSet (S i)) →
        m {g | ∀ i, g (τ i) ∈ S i} = m' {g | ∀ i, g (τ i) ∈ S i}) : m = m' := by
  classical
  have huniv : m univ = m' univ := by
    have h := hcyl 0 (fun _ => fvr_o1) (fun a b hab => absurd hab (by
      rw [Fin.lt_def]; omega)) (by simp [fvr_o1]) rfl (fun _ => univ)
      (fun _ => MeasurableSet.univ)
    simpa using h
  refine ext_of_generate_finite _ (fvx_measurableSpace_eq 1)
    (isPiSystem_piiUnionInter _ (fun x => @MeasurableSpace.isPiSystem_measurableSet (fvx_E 1)
      ((inferInstance : MeasurableSpace (ℝ × ℝ)).comap fun f : fvx_E 1 => f x)) univ) ?_ huniv
  rintro s ⟨F, -, Fs, hF, rfl⟩
  choose! B hBm hBF using fun x (hx : x ∈ F) => (MeasurableSpace.measurableSet_comap.1 (hF x hx))
  have hs : (⋂ x ∈ F, Fs x) = ⋂ x ∈ F, (fun f : fvx_E 1 => f x) ⁻¹' B x := by
    refine iInter₂_congr fun x hx => (hBF x hx).symm
  rw [hs]
  set F' := F.filter fun x : Icc (0 : ℝ) 1 => 0 < (x : ℝ)
  set c : Prop := ∀ x ∈ F, ¬ 0 < (x : ℝ) → (0 : ℝ × ℝ) ∈ B x
  have hred : ∀ κ : Measure (fvx_E 1), (∀ᵐ g ∂κ, g fvr_z0 = 0) →
      κ (⋂ x ∈ F, (fun f : fvx_E 1 => f x) ⁻¹' B x) =
        κ (if c then ⋂ x ∈ F', (fun f : fvx_E 1 => f x) ⁻¹' B x else ∅) := by
    intro κ hκ
    refine measure_congr ?_
    filter_upwards [hκ] with f hf
    have hend : ∀ x : Icc (0 : ℝ) 1, ¬ 0 < (x : ℝ) → f x = 0 := by
      intro x hx
      have : x = fvr_z0 := Subtype.ext (le_antisymm (not_lt.1 hx) x.2.1)
      rw [this]; exact hf
    by_cases hc : c
    · simp only [hc, ite_true, mem_iInter, mem_preimage, F', Finset.mem_filter]
      constructor
      · intro h x hx; exact h x hx.1
      · intro h x hx
        by_cases hi : 0 < (x : ℝ)
        · exact h x ⟨hx, hi⟩
        · rw [hend x hi]; exact hc x hx hi
    · simp only [hc, ite_false, mem_empty_iff_false, iff_false, mem_iInter, mem_preimage,
        not_forall]
      simp only [c, not_forall] at hc
      obtain ⟨x, hx, hi, hB0⟩ := hc
      exact ⟨x, hx, by rw [hend x hi]; exact hB0⟩
  rw [hred m h0, hred m' h0']
  by_cases hc : c
  swap
  · simp [hc]
  simp only [hc, ite_true]
  -- add the time `1`
  set G := insert fvr_o1 F'
  set B' : Icc (0 : ℝ) 1 → Set (ℝ × ℝ) := fun x => if x ∈ F' then B x else univ
  have hG : (⋂ x ∈ F', (fun f : fvx_E 1 => f x) ⁻¹' B x) =
      ⋂ x ∈ G, (fun f : fvx_E 1 => f x) ⁻¹' B' x := by
    ext f
    simp only [mem_iInter, mem_preimage, G, Finset.mem_insert, B']
    constructor
    · rintro h x (rfl | hx)
      · by_cases h1 : fvr_o1 ∈ F'
        · rw [if_pos h1]; exact h _ h1
        · rw [if_neg h1]; trivial
      · rw [if_pos hx]; exact h x hx
    · intro h x hx
      have := h x (Or.inr hx)
      rwa [if_pos hx] at this
  rw [hG]
  have hne : G.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨j, hj⟩ : ∃ j, G.card = j + 1 := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  set e := G.orderEmbOfFin hj
  have he : ∀ i, e i ∈ G := fun i => G.orderEmbOfFin_mem hj i
  have hpos : ∀ x ∈ G, 0 < (x : ℝ) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [fvr_o1]
    · exact (Finset.mem_filter.1 hx).2
  have hlast : e (Fin.last j) = fvr_o1 := by
    have h := G.orderEmbOfFin_last hj (Nat.succ_pos j)
    have : (⟨j + 1 - 1, Nat.sub_lt (Nat.succ_pos j) (Nat.succ_pos 0)⟩ : Fin (j + 1)) =
      Fin.last j := Fin.ext (by simp)
    rw [this] at h
    rw [h]
    refine le_antisymm ?_ (G.le_max' _ (Finset.mem_insert_self _ _))
    exact Finset.max'_le _ _ _ fun y _ => Subtype.coe_le_coe.1 y.2.2
  have hset : (⋂ x ∈ G, (fun f : fvx_E 1 => f x) ⁻¹' B' x) =
      {g : fvx_E 1 | ∀ i, g (e i) ∈ B' (e i)} := by
    ext f
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    constructor
    · intro h i; exact h _ (he i)
    · intro h x hx
      obtain ⟨i, rfl⟩ : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact h i
  rw [hset]
  refine hcyl j (fun i => e i) e.strictMono (hpos _ (he 0)) hlast (fun i => B' (e i)) fun i => ?_
  simp only [B']
  split_ifs with h
  · exact hBm _ (Finset.mem_filter.1 h).1
  · exact MeasurableSet.univ

end FV
