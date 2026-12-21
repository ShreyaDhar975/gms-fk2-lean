import FV.OpenComp0
import FV.OpenArcZB
import FV.BrownianA2

/-!
# FV result 48, `fvp_g_OpenComp`: the real window endpoints are a.s. not cone data

* `fvz_b_realPts_of` (deterministic): for a continuous cone-regular path, if `α` is not a right
  local minimum and `β` not a left local minimum of either coordinate, then no cone time equals
  `β` and no cone entrance equals `α`.
* `fvz_b_ZB_nlm` (probabilistic): at a fixed time `τ`, a.s. GMS I's two-sided correlated Brownian
  motion `ZB` goes strictly below `ZB(τ)` in both coordinates arbitrarily soon after and before
  `τ` (records of the shifted / reversed correlated Brownian motion, `fva_records`).
* `fvz_realPts_ae`: the combination for the conditioned limit path `extUp (C.Zh ω)` and real
  endpoints `α < β < -1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2

/-- **Deterministic part.** -/
theorem fvz_b_realPts_of {Z : ℝ → ℝ × ℝ} (hZ : Continuous Z) (hreg : ConeReg Z) {α β : ℝ}
    (hf : fvz_NLMf Z α) (hb : fvz_NLMb Z β) : fvz_RealPts Z α β := by
  intro s hs
  constructor
  · intro hsb
    subst hsb
    obtain ⟨t', ht', hc⟩ := hs
    obtain ⟨⟨r, hr, hlt⟩, -⟩ := hb (s - t') (by linarith)
    exact absurd (hc r ⟨by linarith [hr.1], hr.2.le⟩).1 (not_le.2 hlt)
  · intro hv
    obtain ⟨u, hu, hU⟩ := hreg.2.2.1 (Z s).1 s
    have hbdd : BddBelow (coneSet Z s) :=
      ⟨u, fun t' ht' => (lt_of_mem_coneSet_fst hu hU ht').le⟩
    have hvs := vZ_lt hs hbdd
    have hin := inCone_Icc_vZ hZ hs hbdd
    have hbd := vZ_boundary hZ hs hbdd
    rw [hv] at hvs hin hbd
    rcases hbd with h | h
    · obtain ⟨⟨r, hr, hlt⟩, -⟩ := hf (s - α) (by linarith)
      have := (hin r ⟨hr.1.le, by linarith [hr.2]⟩).1
      linarith
    · obtain ⟨-, ⟨r, hr, hlt⟩⟩ := hf (s - α) (by linarith)
      have := (hin r ⟨hr.1.le, by linarith [hr.2]⟩).2
      linarith

/-- **Probabilistic part.** At a fixed time `τ`, a.s. `ZB` goes strictly below `ZB(τ)` (both
coordinates at once) arbitrarily soon after and arbitrarily soon before `τ`. -/
theorem fvz_b_ZB_nlm (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω t => B i t ω) P) (τ : ℝ) :
    ∀ᵐ ω ∂P, (∀ ε > 0, ∃ t ∈ Ioo 0 ε, (ZB B p ω (τ + t)).1 < (ZB B p ω τ).1 ∧
        (ZB B p ω (τ + t)).2 < (ZB B p ω τ).2) ∧
      (∀ ε > 0, ∃ t ∈ Ioo 0 ε, (ZB B p ω (τ - t)).1 < (ZB B p ω τ).1 ∧
        (ZB B p ω (τ - t)).2 < (ZB B p ω τ).2) := by
  obtain ⟨Z, hZm, hZ⟩ := fvw_ZB_version hB p
  filter_upwards [fva_records hWil CTE Blu hp0 hp1 (fvw_isCorrBM_shift hB hind hp1 hZm hZ τ),
    fva_records hWil CTE Blu hp0 hp1 (fvw_isCorrBM_rev hB hind hp1 hZm hZ τ), hZ]
    with ω h1 h2 h3
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨t, ht, -, a, b⟩ := h1 ε hε
    simp only [shiftR_apply, max_eq_left ht.1.le, Prod.fst_sub, Prod.snd_sub, sub_neg] at a b
    rw [h3, h3] at a b
    exact ⟨t, ht, a, b⟩
  · obtain ⟨t, ht, -, a, b⟩ := h2 ε hε
    simp only [fvo_rev_apply, max_eq_left ht.1.le, Prod.fst_sub, Prod.snd_sub, sub_neg] at a b
    rw [h3, h3] at a b
    exact ⟨t, ht, a, b⟩

/-- **The real window endpoints are a.s. not cone data** of the conditioned limit path. -/
theorem fvz_realPts_ae (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (C : GMS.CondCoupling p) {α β : ℝ} (hαβ : α < β) (hβ : β < -1) :
    ∀ᵐ ω ∂C.P, GMS.ConeReg (GMS.PS.extUp (C.Zh ω)) →
      fvz_RealPts (GMS.PS.extUp (C.Zh ω)) α β := by
  filter_upwards [fvz_b_ZB_nlm hWil CTE Blu hp0 hp1 C.hB C.hind (α + 1),
    fvz_b_ZB_nlm hWil CTE Blu hp0 hp1 C.hB C.hind (β + 1), ae_continuous_ZB C.B C.hB p]
    with ω hA hBt hc hreg
  set c := C.M ω ⟨-1, by norm_num, by norm_num⟩
  have hE : ∀ t ≤ -1, extUp (C.Zh ω) t = c + ZB C.B p ω (t + 1) := fun t ht => by
    rw [extUp_of_nonpos _ (by linarith)]
    exact Zhat_of_le ht
  have hZc : Continuous (extUp (C.Zh ω)) := continuous_extUp (continuous_Zhat _ hc)
  refine fvz_b_realPts_of hZc hreg (fun ε hε => ?_) (fun ε hε => ?_)
  · have hε' : 0 < min ε (-1 - α) := lt_min hε (by linarith)
    obtain ⟨t, ht, h1, h2⟩ := hA.1 _ hε'
    have htε := ht.2.trans_le (min_le_left _ _)
    have ht1 := ht.2.trans_le (min_le_right _ _)
    have eα := hE α (by linarith)
    have er := hE (α + t) (by linarith)
    rw [show α + t + 1 = α + 1 + t by ring] at er
    refine ⟨⟨α + t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩,
      ⟨α + t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩⟩
    · rw [eα, er]; simp only [Prod.fst_add]; linarith
    · rw [eα, er]; simp only [Prod.snd_add]; linarith
  · obtain ⟨t, ht, h1, h2⟩ := hBt.2 _ hε
    have eβ := hE β hβ.le
    have er := hE (β - t) (by linarith [ht.1])
    rw [show β - t + 1 = β + 1 - t by ring] at er
    refine ⟨⟨β - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
      ⟨β - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩
    · rw [eβ, er]; simp only [Prod.fst_add]; linarith
    · rw [eβ, er]; simp only [Prod.snd_add]; linarith

end FV
