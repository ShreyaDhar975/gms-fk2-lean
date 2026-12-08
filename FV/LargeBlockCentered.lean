import FV.LargeBlockCenteredTransfer
import FV.LargeBlockLocalMarkov
import FV.OuterUpper
import FV.OuterArc

/-!
# FV §10, Lemma 39 (`lem:lb-local`): the centered estimate `(lb-centered-local)`

Paper l.4040-4124. Files:
* `FV/LargeBlockCenteredOrder.lean` (step (i)): switch pairs `fvl_sw X 0 ι θ` are
  root-surrounding loops (`fvl_c_rootOK`, needed for FV Result 21), they are the GMS pairs
  `(iotaD X j, thetaD X j)` (`fvl_c_sw_iota`, `fvl_c_iota_sw`), and they are nested.
* `FV/LargeBlockCenteredDet.lean`: the deterministic selection step `fvl_c_A_of_core`
  (core event + Result 21's good event ⟹ `fvl_A`).
* `FV/LargeBlockCenteredTransfer.lean`: locality of the core event, transfer to a coupling.
* below: `fvl_c_centered`, `fvl_l_Centered p` from Result 21, the coupling `fvl_c_Coupling13`
  (GMSI Theorem 1.13 + Lemmas 2.10-2.13), Result 24 and the remaining probabilistic claim
  `fvl_c_Remaining` (see its docstring).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

/-- **(H1) The coupling of GMSI Theorem 1.13**, with the loop/bubble convergence of GMSI Lemmas
2.10, 2.11, 2.13 (`fvo_LoopBubbleConv`): a probability space carrying a two-sided correlated
Brownian motion `Z` (hypotheses `h2a`, `h2b` of FV Result 24) and measurable words `Xs n` of
law `mu p`, satisfying hypothesis `hX` of FV Result 24 (`fv_outer_liminf`). -/
def fvl_c_Coupling13 (p : unitInterval) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (Z : Ω → PathL) (Xs : ℕ → Ω → Seq),
    (∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω))) ∧
    (∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))) ∧
    (∀ n, Measurable (Xs n)) ∧ (∀ n, P.map (Xs n) = mu p) ∧
    (∀ᵐ ω ∂P, (∀ n, AllM (Xs n ω)) ∧ (∀ n k, Y (Xs n ω) k ≠ .flex) ∧
      TendstoLocallyUniformly (fun n => Zfull n (Xs n ω)) (Z ω) atTop ∧
      fvo_LoopBubbleConv (Z ω) (fun n => Xs n ω))

/-- The probabilistic core bound on a coupling at scale `r = n` (l.4087-4119): for every
`d, u > 0` and every constant `A` (that of FV Result 21) there are `a, b > 0` and scales
`N r ≥ 1` (in the paper `N r = ⌈e r⌉`, `2 A √e < a`) with `A √(N r) < a √r + 1` such that the
core event `fvl_c_Core (Xs r) ⌈d r⌉ (N r) r a b` fails with probability `≤ u` for large `r`. -/
def fvl_c_CoreProb {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Xs : ℕ → Ω → Seq) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ u : ℝ, 0 < u → ∀ A : ℝ, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∃ r₀ : ℕ, ∃ N : ℕ → ℕ, ∀ r : ℕ, r₀ ≤ r → 1 ≤ N r ∧
      A * Real.sqrt (N r) < a * Real.sqrt r + 1 ∧
      P {ω | ¬ fvl_c_Core (Xs r ω) (⌈d * r⌉₊ : ℤ) (N r : ℤ) r a b} ≤ ENNReal.ofReal u

/-- **The remaining sub-claim** (NOT a cited result; to be proved): on any coupling as in
`fvl_c_Coupling13`, given the conclusion of FV Result 24, the core bound `fvl_c_CoreProb` holds.
Its proof (l.4087-4119) needs: the small-scale shrinking of the limiting envelopes (l.4053-4073,
GMSI Prop 1.9 + 0-1 law), convergence of the right envelope endpoints `thetaD/n → σ_j`,
`b n → ∞` (GMSI Lemma 2.10 (2.7)) and consecutiveness of the indices `j + b n`, so that via
`fvl_c_sw_iota`/`fvl_c_iota_sw` the switch pairs up to `ι₁` are the `θ_{j+b n}`, `j ≤ j₁`; the
liminf of Result 24 for the finitely many indices in `[k₋, j₁]`; and a.s.-eventual ⟹
probability bounds. -/
def fvl_c_Remaining (p : unitInterval) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (Z : Ω → PathL) (Xs : ℕ → Ω → Seq),
    (∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω))) →
    (∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))) →
    (∀ n, Measurable (Xs n)) → (∀ n, P.map (Xs n) = mu p) →
    (∀ᵐ ω ∂P, (∀ n, AllM (Xs n ω)) ∧ (∀ n k, Y (Xs n ω) k ≠ .flex) ∧
      TendstoLocallyUniformly (fun n => Zfull n (Xs n ω)) (Z ω) atTop ∧
      fvo_LoopBubbleConv (Z ω) (fun n => Xs n ω)) →
    (∀ᵐ ω ∂P, ∀ σ : ℤ → ℝ, StartEnum (Z ω) σ → ∃ b : ℕ → ℤ,
      (∀ j : ℤ,
        (∀ᶠ n in atTop, IsFT (Xs n ω) (thetaD (Xs n ω) (j + b n)) ∧
          fdir (Xs n ω) (thetaD (Xs n ω) (j + b n)) = bdir (Z ω) (σ j)) ∧
        Tendsto (fun n => (thetaTD (Xs n ω) (j + b n) : ℝ) / n) atTop (𝓝 (vZ (Z ω) (σ j))) ∧
        ∀ t ∈ TC (Z ω) (σ j), ∃ It : ℕ → ℤ,
          (∀ᶠ n in atTop, It n ∈ LP.Iset (Xs n ω) (j + b n)) ∧
          Tendsto (fun n => (mOf (Xs n ω) (It n) : ℝ) / n) atTop (𝓝 (vZ (Z ω) t))) ∧
      ∀ j : ℤ, ∃ c > 0, ∀ᶠ n in atTop,
        c ≤ (fvc_outerLen (Xs n ω) (thetaD (Xs n ω) (j + b n)) : ℝ) / √(n : ℝ)) →
    fvl_c_CoreProb P Xs

/-- The centered estimate from the core bound on a coupling and FV Result 21. -/
theorem fvl_c_centered_of_core (hT : FV.Imported.ReducedWalkTail)
    (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
    (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → Seq}
    (hXm : ∀ n, Measurable (Xs n)) (hlaw : ∀ n, P.map (Xs n) = mu p)
    (hCP : fvl_c_CoreProb P Xs) : fvl_l_Centered p := by
  intro d hd u hu
  obtain ⟨A, hA⟩ := fvc_outer_full_upper hT hSC hLC hHJ hNA hp0 hp1 (u / 2) (by positivity)
  obtain ⟨a, b, ha, hb, r₀, N, hN⟩ := hCP d hd (u / 2) (by positivity) A
  refine ⟨a, b, ha, hb, r₀, fun r hr => ?_⟩
  obtain ⟨hN1, hNA', hPr⟩ := hN r hr
  set D : ℤ := (⌈d * r⌉₊ : ℤ)
  set Bad := {X : Seq | ∃ o : ℤ, fvc_rootOK (Sheffield.Proved.VC.shiftBy 0 X) o ∧
    -((N r : ℕ) : ℤ) ≤ mOf (Sheffield.Proved.VC.shiftBy 0 X) o ∧ o ≤ (N r : ℕ) ∧
    A * Real.sqrt (N r : ℕ) < (fvc_outerLen (Sheffield.Proved.VC.shiftBy 0 X) o : ℝ)}
  have hsub : {X | ¬ fvl_A X 0 (-D) D r a b} ⊆
      {X | ¬ fvl_c_Core X D (N r : ℤ) r a b} ∪ Bad := by
    intro X hX
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨hC, hB⟩ := hc
    have h0 : Sheffield.Proved.VC.shiftBy 0 X = X :=
      funext fun i => by simp [Sheffield.Proved.VC.shiftBy]
    have hS : fvl_c_Small X (N r) A := by
      intro o ho h1 h2
      by_contra h3
      push Not at h3
      exact hB ⟨o, by rw [h0]; exact ho, by rw [h0]; exact h1, h2, by rw [h0]; exact h3⟩
    exact hX (fvl_c_A_of_core ha hC hS hNA')
  have hT' : mu p {X | ¬ fvl_c_Core X D (N r : ℤ) r a b} ≤
      P {ω | ¬ fvl_c_Core (Xs r ω) D (N r : ℤ) r a b} :=
    fvl_c_transfer p (hXm r) (hlaw r) (Finset.Icc (-D) D) _
      (fun X X' hA hA' h hC => fvl_c_Core_of hA hA'
        (fun j h1 h2 => h j (Finset.mem_Icc.2 ⟨h1, h2⟩)) hC)
  calc mu p {X | ¬ fvl_A X 0 (-D) D r a b}
      ≤ mu p ({X | ¬ fvl_c_Core X D (N r : ℤ) r a b} ∪ Bad) := measure_mono hsub
    _ ≤ mu p {X | ¬ fvl_c_Core X D (N r : ℤ) r a b} + mu p Bad := measure_union_le _ _
    _ ≤ ENNReal.ofReal (u / 2) + ENNReal.ofReal (u / 2) := add_le_add (hT'.trans hPr) (hA _ hN1 0)
    _ = ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- **Lemma 39, centered estimate `(lb-centered-local)`** from FV Results 21 and 24, the
coupling (H1) `fvl_c_Coupling13` and the remaining sub-claim `fvl_c_Remaining`. -/
theorem fvl_c_centered (hT : FV.Imported.ReducedWalkTail)
    (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
    (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)
    (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (H1 : fvl_c_Coupling13 p) (hRem : fvl_c_Remaining p) : fvl_l_Centered p := by
  obtain ⟨Ω, mΩ, P, hP, Z, Xs, h2a, h2b, hXm, hlaw, hX⟩ := H1
  exact fvl_c_centered_of_core hT hSC hLC hHJ hNA hp0 hp1 hXm hlaw
    (hRem Ω mΩ P hP Z Xs h2a h2b hXm hlaw hX
      (fv_outer_liminf SM hWil CTE Blu hWK hRS hp0 hp1 h2a h2b hX))

end FV
