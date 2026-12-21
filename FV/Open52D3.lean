import FV.Open52D2
import FV.BrownianDip

/-!
# FV §14–15: the null-set fact `fvqb_HypNullHitVal`

Write `U = σ β_U`, `V = s_W (κ β_U + β_W)` with independent standard Brownian motions
`β_U, β_W` (as in `fva2d_firstPassageDip`). At the first hitting time `r ≥ a` of the level
`c - u` by `U`, `β_U(r) = (c-u)/σ` is fixed, so `v + V(r) = e` forces `β_W(r) = κ'` for a fixed
`κ'`. The hitting time is a measurable functional of the rational values of `β_U`
(`fva2d_hitQ`, capped at `M ∈ ℕ`), independent of `β_W`; given it (Fubini,
`fva2_null_of_indep`), `β_W(t) = κ'` is null for `t > 0` (Gaussian, no atoms).
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-- The measurable set of `(y, x)` (rational values of `β_W`, `β_U`) with surrogate hitting time
`H = hitQ x ℓ a M > 0` and `evQ y H = κ'`. -/
def fvqd_SH (ℓ a κ' : ℝ) (M : ℕ) : Set ((ℚ → ℝ) × (ℚ → ℝ)) :=
  {z | 0 < fva2d_hitQ z.2 ℓ a M ∧ fva2d_evQ z.1 (fva2d_hitQ z.2 ℓ a M) = κ'}

lemma fvqd_measurableSet_SH (ℓ a κ' : ℝ) (M : ℕ) : MeasurableSet (fvqd_SH ℓ a κ' M) := by
  have hH : Measurable fun z : (ℚ → ℝ) × (ℚ → ℝ) => fva2d_hitQ z.2 ℓ a M :=
    fva2d_measurable_hitQ (X := fun z : (ℚ → ℝ) × (ℚ → ℝ) => z.2)
      (fun r => (measurable_pi_apply r).comp measurable_snd) measurable_const a M
  have hE : Measurable fun z : (ℚ → ℝ) × (ℚ → ℝ) => fva2d_evQ z.1 (fva2d_hitQ z.2 ℓ a M) :=
    fva2d_measurable_evQ measurable_fst hH
  have := (measurableSet_lt (measurable_const (a := (0:ℝ))) hH).inter
    (measurableSet_eq_fun hE (measurable_const (a := κ')))
  exact this

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma fvqd_SH_null {βU βW : ℝ≥0 → Ω → ℝ} (hU : IsBrownianReal βU P) (hW : IsBrownianReal βW P)
    (hUW : IndepFun (fun ω t => βU t ω) (fun ω t => βW t ω) P) (ℓ a κ' : ℝ) (M : ℕ) :
    P {ω | (fva2d_pathQ βW ω, fva2d_pathQ βU ω) ∈ fvqd_SH ℓ a κ' M} = 0 := by
  have hind : IndepFun (fva2d_pathQ βW) (fva2d_pathQ βU) P :=
    hUW.symm.comp (φ := fun g : ℝ≥0 → ℝ => fun r : ℚ => g (r : ℝ).toNNReal)
      (ψ := fun g : ℝ≥0 → ℝ => fun r : ℚ => g (r : ℝ).toNNReal)
      (Measurable.of_eval fun r => measurable_pi_apply _)
      (Measurable.of_eval fun r => measurable_pi_apply _)
  refine fva2_null_of_indep (fva2d_aemeasurable_pathQ hW.toIsPreBrownianReal)
    (fva2d_aemeasurable_pathQ hU.toIsPreBrownianReal) hind (fvqd_measurableSet_SH ℓ a κ' M)
    fun x => ?_
  set t := fva2d_hitQ x ℓ a M
  by_cases ht : 0 < t
  · have hlaw := hW.toIsPreBrownianReal.hasLaw_eval t.toNNReal
    have ht0 : t.toNNReal ≠ 0 := by simpa using ht
    have hat : P {ω | βW t.toNNReal ω = κ'} = 0 := by
      have e : P {ω | βW t.toNNReal ω = κ'} = (P.map (βW t.toNNReal)) {κ'} := by
        rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _)]; rfl
      rw [e, hlaw.map_eq]
      haveI := nullSingletonClass_gaussianReal (μ := 0) ht0
      exact measure_singleton _
    refine measure_mono_null_ae ?_ hat
    filter_upwards [hW.cont] with ω hc hω
    obtain ⟨-, h2⟩ := hω
    have := fva2d_evQ_eq (f := fun s : ℝ => βW s.toNNReal ω)
      (hc.comp continuous_real_toNNReal) t
    change fva2d_evQ (fun r : ℚ => βW (r : ℝ).toNNReal ω) t = κ' at h2
    rw [this, max_eq_left ht.le] at h2
    exact h2
  · refine measure_mono_null (fun ω hω => ?_) measure_empty
    exact ht hω.1

end

/-- **`fvqb_HypNullHitVal`** (for `0 < p < 1/2`; no premises). -/
theorem fvqd_nullHitVal {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    fvqb_HypNullHitVal p := by
  intro Ω _ P _ Z hZ u v c a e hcu ha
  have hmarg : ∀ᵐ ω ∂P, 0 < a → (Z ω a).1 ≠ c - u := by
    by_cases ha0 : 0 < a
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (fvqb_nullMarg p P Z hZ a ha0 (c - u)).1]
        with ω h _ using h
    · exact Eventually.of_forall fun ω h => absurd h ha0
  have h0 := hZ.ae_zero
  obtain ⟨_, B, hB, hind, hrep⟩ := hZ
  set α := Sheffield.alpha (p : ℝ) with hαdef
  have hα : α = 1 - 2 * p := by
    rw [hαdef, Sheffield.alpha, max_eq_left (by linarith)]
  have hα0 : 0 < α := by rw [hα]; linarith
  have hp1' : (p : ℝ) < 1 := by linarith
  set ρ : ℝ := p / (1 - p)
  set kU : ℝ := 1 / √(1 + α)
  have hsq : 0 < √(1 + α) := Real.sqrt_pos.2 (by linarith)
  have hsq2 : √(1 + α) ^ 2 = 1 + α := Real.sq_sqrt (by linarith)
  set σ : ℝ := √(1 + α) / 2
  have hσ : 0 < σ := by positivity
  set c1 : ℝ := (1 - ρ) / 2
  set c2 : ℝ := (1 + ρ) / 2
  set sW : ℝ := √(c1 ^ 2 + c2 ^ 2 * α)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hc1 : 0 < c1 := by simp only [c1]; linarith
  have hsW : 0 < sW := Real.sqrt_pos.2 (by positivity)
  have hsW2 : sW ^ 2 = c1 ^ 2 + c2 ^ 2 * α := Real.sq_sqrt (by positivity)
  have hcα : c1 = c2 * α := by
    simp only [c1, c2, ρ]; rw [hα]; field_simp; ring
  let βU := fva2d_L B α kU kU
  let βW := fva2d_L B α (c1 / sW) (-c2 / sW)
  have hU : IsBrownianReal βU P := fva2d_L_brownian hB hind hα0.le (by
    simp only [kU]; field_simp; exact hsq2.symm)
  have hW : IsBrownianReal βW P := fva2d_L_brownian hB hind hα0.le (by
    field_simp; rw [hsW2])
  have hUW : IndepFun (fun ω t => βU t ω) (fun ω t => βW t ω) P :=
    fva2d_L_indep hB hind hα0.le (by rw [hcα]; field_simp; ring)
  set κ : ℝ := ρ * σ / sW
  set ℓ : ℝ := (c - u) / σ
  set κ' : ℝ := (e - v) / sW - κ * ℓ
  have hnull : ∀ᵐ ω ∂P, ∀ M : ℕ,
      (fva2d_pathQ βW ω, fva2d_pathQ βU ω) ∉ fvqd_SH ℓ a κ' M :=
    ae_all_iff.2 fun M => measure_eq_zero_iff_ae_notMem.1 (fvqd_SH_null hU hW hUW ℓ a κ' M)
  filter_upwards [hnull, hrep, hU.cont, hW.cont, h0, hmarg] with ω hn hrep hcU hcW h0 hm
    r har hr hbef
  have hZ1 : ∀ t, (Z ω t).1 = σ * βU t.toNNReal ω := fun t => by
    rw [hrep t]
    simp only [Lmap, βU, fva2d_L, fva2d_alpha_toNNReal hα0.le, σ, kU]
    field_simp
  have hZ2 : ∀ t, (Z ω t).2 = sW * (κ * βU t.toNNReal ω + βW t.toNNReal ω) := fun t => by
    rw [hrep t]
    simp only [Lmap, βU, βW, fva2d_L, fva2d_alpha_toNNReal hα0.le, σ, kU, κ, c1, c2]
    field_simp
    ring
  intro hve
  have hUr : βU r.toNNReal ω = ℓ := by
    simp only [ℓ]; rw [eq_div_iff hσ.ne', mul_comm, ← hZ1]; linarith
  -- `r > a`
  have hra : a < r := by
    rcases eq_or_lt_of_le har with hra | hra
    · exfalso
      have heq : (Z ω a).1 = c - u := by rw [hra]; linarith
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · rw [← ha0, h0] at heq; simp at heq; linarith
      · exact hm ha0 heq
    · exact hra
  set f : ℝ → ℝ := fun t => βU t.toNNReal ω
  have hf : Continuous f := hcU.comp continuous_real_toNNReal
  have hpos : ∀ s, a ≤ s → s < r → ℓ < f s := fun s hs1 hs2 => by
    have := hbef s ⟨hs1, hs2⟩
    simp only [f, ℓ]; rw [div_lt_iff₀ hσ, mul_comm, ← hZ1]; linarith
  have hfirst : fva2d_IsFirst f ℓ a r := ⟨har, hUr, hpos⟩
  obtain ⟨M, hM⟩ := exists_nat_ge r
  have hhit : fva2d_hit f ℓ a M = r := fva2d_hit_eq hf hM (hpos a le_rfl hra) hfirst
  apply hn M
  have hhitQ : fva2d_hitQ (fva2d_pathQ βU ω) ℓ a M = r := by
    rw [← hhit, fva2d_hit_eq_hitQ]; rfl
  refine ⟨by rw [hhitQ]; exact ha.trans_lt hra, ?_⟩
  rw [hhitQ]
  have := fva2d_evQ_eq (f := fun s : ℝ => βW s.toNNReal ω) (hcW.comp continuous_real_toNNReal) r
  change fva2d_evQ (fun r : ℚ => βW (r : ℝ).toNNReal ω) r = κ'
  rw [this, max_eq_left (ha.trans har)]
  have h2 := hZ2 r
  rw [hUr] at h2
  simp only [κ']
  rw [eq_sub_iff_add_eq, eq_div_iff hsW.ne']
  linarith

end FV
