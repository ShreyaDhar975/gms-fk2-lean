import FV.NearFullCones

/-!
# FV Proposition 13 (`prop:blc-near-full`, tex l.1145–1194), probabilistic part

`fvn_nearFull_of`: for a random path `Z` on `[0,1]` (the excursion of duration one) with
* `Z(0) = Z(1) = 0`, `Z(s) ∈ D` for `0 < s < 1` (a.s.),
* a.s. cone regularity on `(0,1)` (forward and backward strictness, no return to the vertex;
  Corollary 8 and Lemma 9 transferred by local absolute continuity),
* `Law(Z|_{[0,1/2]}) ≪ Law(Y|_{[0,1/2]})` for a path `Y` satisfying the conclusion of
  Lemma 12 (tex l.1155–1161),
* invariance of the law under time reversal `t ↦ 1 - t` (tex l.1188–1192),

almost surely, for every `ε > 0`, there are strict forward and strict backward cone intervals
`[a,b]` with `0 < a < ε`, `1 - ε < b < 1`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-- The event `G_δ` only depends on the path on `[0, ε]` for `δ ≤ ε`. -/
lemma fvn_G_stop {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) (w : PathL) :
    fvn_stop ε w ∈ fvn_G δ ↔ w ∈ fvn_G δ := by
  simp only [fvn_G, fvn_A, mem_iInter, mem_iUnion]
  have key : ∀ t ∈ Icc (0:ℝ) δ, fvn_stop ε w t = w t := fun t ht => by
    rw [fvn_stop_apply, min_eq_left (ht.2.trans hδε), max_eq_right ht.1]
  refine forall_congr' fun n => exists_congr fun k => ?_
  have hle : δ / ((n : ℝ) + 2) ≤ δ := fvn_le_frac hδ n
  rw [fvn_mem_C_iff hle, fvn_mem_C_iff hle]
  refine exists_congr fun a => and_congr_right fun ha => forall_congr' fun s =>
    imp_congr_right fun hs => ?_
  have ha0 : 0 ≤ a := le_trans (by positivity) ha.1
  rw [key a ⟨ha0, ha.2.trans hle⟩, key s ⟨ha0.trans hs.1, hs.2⟩]

/-- Time reversal on `[0,1]`: `t ↦ w(1 - t)`. -/
def fvn_rev (w : PathL) : PathL := w.comp ⟨fun t => 1 - t, by fun_prop⟩

lemma fvn_continuous_rev : Continuous fvn_rev := ContinuousMap.continuous_precomp _

/-- Cone regularity of a path on `(0,1)`: forward and backward cone strictness
(Corollary 8 and its time reversal) and absence of returns to the vertex (Lemma 9 and its
time reversal), for weak cone intervals `[a,b] ⊂ (0,1)`. -/
def fvn_ConeReg01 (z : ℝ → ℝ × ℝ) : Prop :=
  (∀ a b, 0 < a → a < b → b < 1 → (∀ s ∈ Icc a b, z a ≤ z s) →
      (∀ s ∈ Ioo a b, (z a).1 < (z s).1 ∧ (z a).2 < (z s).2) ∧ z b ≠ z a) ∧
  (∀ a b, 0 < a → a < b → b < 1 → (∀ s ∈ Icc a b, z b ≤ z s) →
      (∀ s ∈ Ioo a b, (z b).1 < (z s).1 ∧ (z b).2 < (z s).2) ∧ z a ≠ z b)

/-- **Proposition `prop:blc-near-full`** for any random path `Z` with the listed properties. -/
theorem fvn_nearFull_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → PathL} (hZ : Measurable Z)
    (hpath : ∀ᵐ ω ∂P, Z ω 0 = 0 ∧ Z ω 1 = 0 ∧ ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (Z ω s).1 ∧ 0 < (Z ω s).2)
    (hreg : ∀ᵐ ω ∂P, fvn_ConeReg01 (Z ω))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Y : Ω' → PathL} (hY : Measurable Y)
    (hYc : ∀ᵐ ω ∂P', fvn_ConesTo (Y ω) (1 / 2))
    (hac : P.map (fun ω => fvn_stop (1 / 2) (Z ω)) ≪ P'.map (fun ω => fvn_stop (1 / 2) (Y ω)))
    (hrev : P.map (fun ω => fvn_rev (Z ω)) = P.map Z) :
    ∀ᵐ ω ∂P, ∀ ε > 0,
      (∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictFwd (Z ω) a b) ∧
      (∃ a b, 0 < a ∧ a < ε ∧ 1 - ε < b ∧ b < 1 ∧ fvn_StrictBwd (Z ω) a b) := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hGm := (fvn_measurableSet_G (1 / 2)).compl
  have hmZ : Measurable fun ω => fvn_stop (1 / 2) (Z ω) := (fvn_continuous_stop _).measurable.comp hZ
  have hmY : Measurable fun ω => fvn_stop (1 / 2) (Y ω) := (fvn_continuous_stop _).measurable.comp hY
  -- transfer of Lemma 12 from `Y` to `Z`
  have hYnull : P'.map (fun ω => fvn_stop (1 / 2) (Y ω)) (fvn_G (1 / 2))ᶜ = 0 := by
    rw [Measure.map_apply hmY hGm]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hYc)
    simp only [mem_preimage, mem_compl_iff, fvn_G_stop hh le_rfl] at hω
    exact fun h => hω (fvn_G_of_conesTo hh h)
  have hZnull := hac hYnull
  rw [Measure.map_apply hmZ hGm] at hZnull
  have hZG : ∀ᵐ ω ∂P, Z ω ∈ fvn_G (1 / 2) := by
    rw [ae_iff]; refine measure_mono_null (fun ω hω => ?_) hZnull
    simp only [mem_preimage, mem_compl_iff, fvn_G_stop hh le_rfl]; exact hω
  -- the reversed path
  have hmR : Measurable fun ω => fvn_rev (Z ω) := fvn_continuous_rev.measurable.comp hZ
  have hRG : ∀ᵐ ω ∂P, fvn_rev (Z ω) ∈ fvn_G (1 / 2) := by
    rw [ae_iff]
    have : P ((fun ω => fvn_rev (Z ω)) ⁻¹' (fvn_G (1 / 2))ᶜ) = 0 := by
      rw [← Measure.map_apply hmR hGm, hrev, Measure.map_apply hZ hGm]
      rw [ae_iff] at hZG; exact hZG
    exact this
  filter_upwards [hpath, hreg, hZG, hRG] with ω hp hr hG hR ε hε
  obtain ⟨h0, h1, hD⟩ := hp
  obtain ⟨aj, haj0, hajt, hc⟩ := fvn_conesTo_of_G hh hG
  obtain ⟨cj, hcj0, hcjt, hc'⟩ := fvn_conesTo_of_G hh hR
  refine ⟨fvn_nearFull_fwd_det (Z ω).continuous h0 h1 hD (fun a b ha hab hb hc => (hr.1 a b ha hab hb hc).1)
    (fun a b ha hab hb hc => (hr.1 a b ha hab hb hc).2) haj0 hajt hc ε hε, ?_⟩
  -- backward intervals from the cone origins of the reversed path
  have hbj1 : ∀ j, 1 - cj j < 1 := fun j => by linarith [hcj0 j]
  have hbjt : Tendsto (fun j => 1 - cj j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hcjt
  refine fvn_nearFull_bwd_det (Z ω).continuous h0 h1 hD (fun a b ha hab hb hc => (hr.2 a b ha hab hb hc).1)
    (fun a b ha hab hb hc => (hr.2 a b ha hab hb hc).2) hbj1 hbjt (fun j s hs => ?_) ε hε
  have := hc' j (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa [fvn_rev, show (1:ℝ) - (1 - s) = s by ring] using this

end FV
