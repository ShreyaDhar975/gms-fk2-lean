import FV.BrownianExcPath

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

lemma fvy_pi_rev (ω : ℝ) (j : ℕ) :
    (fvx_pi ω j).map (fun z i => z (Fin.rev i)) = fvx_pi ω j := by
  have hm : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) ⁻¹' Set.pi univ s =
      Set.pi univ fun i => s (Fin.rev i) := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const]
    exact ⟨fun h i => by simpa using h (Fin.rev i), fun h i => by simpa using h (Fin.rev i)⟩
  rw [this, Measure.pi_pi]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

lemma fvy_mid_rev (ω T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) :
    fva2b_mid ω (fun i => T - τ (Fin.rev i)) z = fva2b_mid ω τ (fun i => z (Fin.rev i)) := by
  unfold fva2b_mid
  refine (Fintype.prod_equiv Fin.revPerm _ _ (fun k => ?_)).symm
  simp only [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
  rw [fva2b_qpol_symm, show T - τ k.castSucc - (T - τ k.succ) = τ k.succ - τ k.castSucc by ring]

lemma fvy_excj_rev (ω T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) :
    fvx_excj ω T (fun i => T - τ (Fin.rev i)) z = fvx_excj ω T τ (fun i => z (Fin.rev i)) := by
  unfold fvx_excj fva2b_exc
  rw [fvy_mid_rev]
  have hp : ∏ i, (z i).1 = ∏ i, (z (Fin.rev i)).1 :=
    (Fintype.prod_equiv Fin.revPerm _ _ (fun i => by simp)).symm
  rw [hp]
  simp only [Fin.rev_zero, Fin.rev_last, sub_sub_cancel]
  rw [show (-(z 0).1 ^ 2 / (2 * (T - τ (Fin.last j))) - (z (Fin.last j)).1 ^ 2 / (2 * τ 0)) =
    (-(z (Fin.last j)).1 ^ 2 / (2 * τ 0) - (z 0).1 ^ 2 / (2 * (T - τ (Fin.last j)))) by ring]
  ring

theorem fvy_excLaw_rev (ω T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) :
    (fvx_excLaw ω T fun i => T - τ (Fin.rev i)).map (fun z i => z (Fin.rev i)) =
      fvx_excLaw ω T τ := by
  have hm : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hp : Measurable (fun (z : Fin (j + 1) → ℝ × ℝ) i => polarCoord.symm (z i)) :=
    Measurable.of_eval fun i => fvx_polarSymm_measurable.comp (measurable_pi_apply _)
  unfold fvx_excLaw
  rw [Measure.map_map hm hp]
  have : (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) ∘
      (fun (z : Fin (j + 1) → ℝ × ℝ) i => polarCoord.symm (z i)) =
      (fun (z : Fin (j + 1) → ℝ × ℝ) i => polarCoord.symm (z i)) ∘
        (fun (z : Fin (j + 1) → ℝ × ℝ) i => z (Fin.rev i)) := rfl
  rw [this, ← Measure.map_map hp hm]
  congr 1
  ext s hs
  rw [Measure.map_apply hm hs, fvx_excPolar, fvx_excPolar, withDensity_apply _ (hm hs),
    withDensity_apply _ hs]
  conv_rhs => rw [← fvy_pi_rev ω j]
  rw [setLIntegral_map hs ((fvx_excj_measurable ω T τ).ennreal_ofReal) hm]
  refine setLIntegral_congr_fun (hm hs) (fun z _ => ?_)
  rw [fvy_excj_rev]

end FV
