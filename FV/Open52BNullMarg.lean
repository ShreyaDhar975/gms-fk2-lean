import FV.Open52BNull

/-!
# FV §14–15 (`fvqb_CAT`): the marginal null-set fact `fvqb_HypNullMarg` is a theorem

`fvqb_nullMarg`: for a correlated Brownian motion `Z = Lmap(B⁰(α·), B¹(·))` and `s > 0`, the
coordinates `Z(s).1 = (B¹(s) + B⁰(αs))/2`, `Z(s).2 = (B¹(s) - B⁰(αs))/2` have no atoms:
`B¹(s)` is a non-degenerate Gaussian independent of `B⁰(αs)`, so the joint law is a product
measure under which every line `{v + a u = c}` is null (Tonelli).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

lemma fvqb_null_lin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hind : IndepFun U V P)
    (hVat : ∀ x, P.map V {x} = 0) (a c : ℝ) : P {ω | V ω + a * U ω = c} = 0 := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hind
  set S := {q : ℝ × ℝ | q.2 + a * q.1 = c} with hSdef
  have hS : MeasurableSet S :=
    (isClosed_eq (continuous_snd.add (continuous_const.mul continuous_fst))
      continuous_const).measurableSet
  have e : P {ω | V ω + a * U ω = c} = P.map (fun ω => (U ω, V ω)) S := by
    rw [Measure.map_apply_of_aemeasurable (hU.prodMk hV) hS]; rfl
  rw [e, hmap, Measure.prod_apply hS]
  have h0 : ∀ u, (P.map V) (Prod.mk u ⁻¹' S) = 0 := fun u => by
    have e2 : Prod.mk u ⁻¹' S = {c - a * u} := by
      ext v
      simp only [hSdef, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [e2]; exact hVat _
  simp [h0]

theorem fvqb_nullMarg (p : unitInterval) : fvqb_HypNullMarg p := by
  intro Ω _ P _ Z hZ s hs c
  obtain ⟨-, B, hB, hind, hrep⟩ := hZ
  set U : Ω → ℝ := fun ω => B 0 (Sheffield.alpha (p : ℝ) * s).toNNReal ω
  set V : Ω → ℝ := fun ω => B 1 s.toNNReal ω
  have hU : AEMeasurable U P := (hB 0).toIsPreBrownianReal.aemeasurable _
  have hV : AEMeasurable V P := (hB 1).toIsPreBrownianReal.aemeasurable _
  have hUV : IndepFun U V P :=
    (hind.indepFun (show (0 : Fin 4) ≠ 1 by decide)).comp (measurable_pi_apply _)
      (measurable_pi_apply _)
  have hVlaw := (hB 1).toIsPreBrownianReal.hasLaw_eval s.toNNReal
  have hs0 : s.toNNReal ≠ 0 := by simpa using hs
  have hVat : ∀ x, P.map V {x} = 0 := fun x => by
    have : P.map V = gaussianReal 0 s.toNNReal := hVlaw.map_eq
    rw [this]
    haveI := nullSingletonClass_gaussianReal (μ := 0) hs0
    exact measure_singleton x
  have hZs : ∀ᵐ ω ∂P, Z ω s = ((V ω + U ω) / 2, (V ω - U ω) / 2) := by
    filter_upwards [hrep] with ω h
    rw [h s]; rfl
  constructor
  · have h1 := fvqb_null_lin hU hV hUV hVat 1 (2 * c)
    have hset : {ω | (Z ω s).1 = c} =ᵐ[P] {ω | V ω + 1 * U ω = 2 * c} := by
      filter_upwards [hZs] with ω h
      show ((Z ω s).1 = c) ↔ (V ω + 1 * U ω = 2 * c)
      rw [h]
      constructor <;> intro e <;> simp only at e ⊢ <;> linarith
    rw [measure_congr hset]; exact h1
  · have h1 := fvqb_null_lin hU hV hUV hVat (-1) (2 * c)
    have hset : {ω | (Z ω s).2 = c} =ᵐ[P] {ω | V ω + (-1) * U ω = 2 * c} := by
      filter_upwards [hZs] with ω h
      show ((Z ω s).2 = c) ↔ (V ω + (-1) * U ω = 2 * c)
      rw [h]
      constructor <;> intro e <;> simp only at e ⊢ <;> linarith
    rw [measure_congr hset]; exact h1

end FV
