import FV.OpenArcMarked
import GMSConeTimes.ConeLimit4b

/-!
# Results 23, 24 for GMS I's two-sided Brownian motion `ZB` (hypotheses `h2a`, `h2b` discharged)

Source: `source/finite_volume_proof_reviewed.tex`, l.2444-2650; GMS I eq. `(eqn-bm-cov)`.

For four independent standard Brownian motions `B` (as in GMS I's `Coupling`) and
`p ∈ (0, 1/2)`, GMS I's two-sided correlated Brownian motion `ZB B p` has a measurable continuous
version (`fvw_ZB_version`), and for every version the reversed and forward increment processes
from every time are correlated Brownian motions (`fvw_isCorrBM_rev`, `fvw_isCorrBM_shift`;
explicit two-sided shifts of `B`, Gaussian covariance computation in `FV/OpenArcGauss.lean`).
Hence:

* `fv_outer_positive_arc_ZB`: **result 23** for `ZB B p` with no `h2a`/`h2b`.
* `fv_outer_liminf_ZB`: **result 24** for `ZB B p` with no `h2a`/`h2b`.
* `fv_outer_liminf_marked_ZB`: **result 24** simultaneously for the loop families of the paths
  recentred at all rational marked times, each with its own word sequences.
* `fv_outer_liminf_coupling`: **result 24** for GMS I's coupling `C` of Theorem 1.13: the
  conditions `AllM`, no flexible orders and locally uniform convergence of `hX` are proved
  (`fvw_coupling_hyp`), only `fvo_LoopBubbleConv` (GMS I Lemmas 2.10/2.11/2.13) remains a
  hypothesis.

Premises (unchanged from results 23/24): `Imported.StrongMarkovStop`, `WilliamsReversal`,
`GMS.Imported.ConeTimeExists`, `Blumenthal01`, `WedgeKernelSeries`, `ReflectionSup`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : unitInterval} {B : Fin 4 → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma fvw_version_ext {Z : Ω → PathL} (hZ : ∀ᵐ ω ∂P, ∀ t, Z ω t = PS.ZB B p ω t) :
    ∀ᵐ ω ∂P, ⇑(Z ω) = PS.ZB B p ω :=
  hZ.mono fun _ h => funext h

/-- **FV Lemma 23 for `ZB`** (`lem:outer-positive-arc`): a.s. `ZB B p ω` is continuous and
satisfies the conclusion of result 23. -/
theorem fv_outer_positive_arc_ZB (SM : Imported.StrongMarkovStop)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω t => B i t ω) P) :
    ∀ᵐ ω ∂P, ∃ hc : Continuous (PS.ZB B p ω), fvw_Concl23 ⟨PS.ZB B p ω, hc⟩ := by
  obtain ⟨Z, hZm, hZ⟩ := fvw_ZB_version hB p
  have h := fv_outer_positive_arc SM hWil CTE Blu hWK hRS hp0 hp1
    (fun q => fvw_isCorrBM_rev hB hind hp1 hZm hZ q)
    (fun q => fvw_isCorrBM_shift hB hind hp1 hZm hZ q)
  filter_upwards [h, fvw_version_ext hZ] with ω h e
  have hc : Continuous (PS.ZB B p ω) := e ▸ (Z ω).continuous
  have hz : (⟨PS.ZB B p ω, hc⟩ : PathL) = Z ω := ContinuousMap.ext fun t => (congrFun e t).symm
  exact ⟨hc, hz ▸ h⟩

/-- **FV Proposition 24 for `ZB`** (`prop:outer-liminf`), root loop family. -/
theorem fv_outer_liminf_ZB (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω t => B i t ω) P)
    {Xs : ℕ → Ω → Seq} (hX : ∀ᵐ ω ∂P, fvw_Hyp24 (PS.ZB B p ω) (fun n => Xs n ω)) :
    ∀ᵐ ω ∂P, fvw_Concl24 (PS.ZB B p ω) (fun n => Xs n ω) := by
  obtain ⟨Z, hZm, hZ⟩ := fvw_ZB_version hB p
  have h := fv_outer_liminf SM hWil CTE Blu hWK hRS hp0 hp1
    (fun q => fvw_isCorrBM_rev hB hind hp1 hZm hZ q)
    (fun q => fvw_isCorrBM_shift hB hind hp1 hZm hZ q) (Xs := Xs)
    (by filter_upwards [hX, fvw_version_ext hZ] with ω h e; rw [e]; exact h)
  filter_upwards [h, fvw_version_ext hZ] with ω h e
  rw [← e]; exact h

/-- **FV Proposition 24 for `ZB`, marked loop families**: for all rational marked times `m`
simultaneously, the conclusion of result 24 holds for the recentred path
`t ↦ ZB(m + t) − ZB(m)` and word sequences `Xs m` satisfying `hX` relative to it. -/
theorem fv_outer_liminf_marked_ZB (SM : Imported.StrongMarkovStop)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω t => B i t ω) P)
    {Xs : ℚ → ℕ → Ω → Seq}
    (hX : ∀ m : ℚ, ∀ᵐ ω ∂P,
      fvw_Hyp24 (fun t => PS.ZB B p ω (m + t) - PS.ZB B p ω m) (fun n => Xs m n ω)) :
    ∀ᵐ ω ∂P, ∀ m : ℚ,
      fvw_Concl24 (fun t => PS.ZB B p ω (m + t) - PS.ZB B p ω m) (fun n => Xs m n ω) := by
  obtain ⟨Z, hZm, hZ⟩ := fvw_ZB_version hB p
  have htr : ∀ᵐ ω ∂P, ∀ m : ℝ,
      fvo_trans m (Z ω) = fun t => PS.ZB B p ω (m + t) - PS.ZB B p ω m := by
    filter_upwards [fvw_version_ext hZ] with ω e m
    funext t; simp only [fvo_trans, e]
  have h := fvw_outer_liminf_marked SM hWil CTE Blu hWK hRS hp0 hp1
    (fun q => fvw_isCorrBM_rev hB hind hp1 hZm hZ q)
    (fun q => fvw_isCorrBM_shift hB hind hp1 hZm hZ q) (Xs := Xs)
    (fun m => by filter_upwards [hX m, htr] with ω h e; rw [e]; exact h)
  filter_upwards [h, htr] with ω h e m
  rw [← e]; exact h m

end

/-- GMS I's coupling of Theorem 1.13 satisfies the conditions of `hX` other than
`fvo_LoopBubbleConv`: a.s. every word is fully matched, has no flexible orders, and
`Zⁿ(Xⁿ) → ZB` locally uniformly. -/
lemma fvw_coupling_hyp {p : unitInterval} (C : Coupling p) :
    ∀ᵐ ω ∂C.P, (∀ n, AllM (C.Xs n ω)) ∧ (∀ n k, Y (C.Xs n ω) k ≠ .flex) ∧
      TendstoLocallyUniformly (fun n => Zfull n (C.Xs n ω)) (PS.ZB C.B p ω) atTop := by
  have hA : ∀ᵐ ω ∂C.P, ∀ n, AllM (C.Xs n ω) := by
    rw [ae_all_iff]
    intro n
    have h := ae_allM p
    rw [← C.hlaw n] at h
    exact ae_of_ae_map (C.hXm n).aemeasurable h
  filter_upwards [hA, ae_noflex_all C, C.hconv] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **FV Proposition 24 for GMS I's coupling `C`** (`prop:outer-liminf`): only the loop/bubble
convergence of GMS I Lemmas 2.10/2.11/2.13 (`fvo_LoopBubbleConv`) is assumed. -/
theorem fv_outer_liminf_coupling (SM : Imported.StrongMarkovStop)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (C : Coupling p)
    (hL : ∀ᵐ ω ∂C.P, fvo_LoopBubbleConv (PS.ZB C.B p ω) (fun n => C.Xs n ω)) :
    ∀ᵐ ω ∂C.P, fvw_Concl24 (PS.ZB C.B p ω) (fun n => C.Xs n ω) := by
  refine fv_outer_liminf_ZB SM hWil CTE Blu hWK hRS hp0 hp1 C.hB C.hind ?_
  filter_upwards [fvw_coupling_hyp C, hL] with ω h hL
  exact ⟨h.1, h.2.1, h.2.2, hL⟩

end FV
