import FV.OuterOneAnchorEnd
import FV.OuterWordDet
import FV.OuterRightProb3
import FV.OuterForward
import FV.OuterLuk
import FV.OuterXi

/-!
# FV §6, results 17-21: the uniform upper bound for the outer perimeter

Source: `source/finite_volume_proof_reviewed.tex`, l.1828-2450. Top file of the `FV/Outer*.lean`
development (see `FV/OuterDefs.lean` for all objects and conventions).

Main results:
* `fvc_raw_overshoot` (Result 17, `lem:outer-raw-overshoot`, `FV/OuterOneAnchor.lean`);
* `fvc_one_anchor`, `fvc_one_anchor_endpoint` (Result 18, `prop:outer-one-anchor`,
  `FV/OuterOneAnchor.lean`, `FV/OuterOneAnchorEnd.lean`);
* `fvc_fp_tails` (Result 19, `lem:fp-tails`, `FV/OuterForward.lean`);
* `fvc_fp_right_upper` (Result 20, `prop:fp-right-upper`): below, from the deterministic bound
  `fvc_right_le` (`FV/OuterWordDet*.lean`) and the block-count argument
  `fvc_fp_blocksum_tight` (`FV/OuterRightProb*.lean`);
* `fvc_outer_full_upper` (Result 21, `prop:outer-full-upper`): below.

The interfaces `fvc_StmtTreeMax`, `fvc_StmtXiMean`, `fvc_StmtFpTails` are discharged here by
`fvc_treeMax`, `fvc_xiMean`, `fvc_fp_tails`.

FAITHFULNESS / DEVIATIONS.
* The outer perimeter is the word-level quantity `fvc_outerLen X o` given by the formula
  `(eqn-nu-discrete)` of GMSI Lemma 2.7 for the loop `L(o)` with envelope `[φ(o), o]`. The
  map-level identity `Len(∂M^∞(L(o))) = fvc_outerLen X o` is GMSI Lemma 2.7, which is not
  formalized in `gms-cone-times-lean` (only the area formula `card_Minf` is); FV uses only the
  word formula.
* The supremum over loops surrounding the root is taken over all `F`-times `o` with
  `fvc_rootOK X o` (`λ(0)` lies in `M^∞(L(o))`), which contains every loop with `0 ∈ M^in`
  (FV_PLAN issue 6; `GMS.FK.surr_classify`, `GMS.FK.Minf_eq`); this is a stronger statement.
  "Tight" is stated as: `∀ ε > 0, ∃ A, ∀ N ≥ 1, P(sup > A √N) ≤ ε`.
* FV results 8, 9 (cone regularity) listed in FV_PLAN for Result 21 are not used: the proof of
  `prop:outer-full-upper` (l.2430-2445) does not use them.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

/-- Preimages under a measure-preserving map, for arbitrary (possibly non-measurable) sets. -/
lemma fvc_U_preimage_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) (S : Set α) : μ (f ⁻¹' S) ≤ μ S := by
  calc μ (f ⁻¹' S) ≤ μ (f ⁻¹' toMeasurable μ S) :=
        measure_mono (preimage_mono (subset_toMeasurable μ S))
    _ = μ (toMeasurable μ S) :=
        hf.measure_preimage (measurableSet_toMeasurable μ S).nullMeasurableSet
    _ = μ S := measure_toMeasurable S

section main
variable (hT : FV.Imported.ReducedWalkTail)
  (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
  (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hT hp0 hp1 in
/-- **Result 20 (`prop:fp-right-upper`, l.2404).** The right-hand contributions to the outer
boundary lengths of all root-surrounding loops whose envelope ends at `o ≤ N` are
`O_P(√N)`, uniformly over the loops. -/
theorem fvc_fp_right_upper :
    ∀ ε > 0, ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
      mu p {X | ∃ o : ℤ, fvc_rootOK X o ∧ o ≤ N ∧ A * Real.sqrt N < (fvc_rightLen X o : ℝ)}
        ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨A, hA⟩ := fvc_fp_blocksum_tight hp0 hp1
    (fvc_fp_tails hT fvc_treeMax fvc_xiMean hp0 hp1) ε hε
  refine ⟨A, fun N hN => ?_⟩
  have hG : mu p {X | ¬ fvc_Good X} = 0 := by
    have := fvc_good_ae p; rwa [ae_iff] at this
  refine le_trans (measure_mono (t := {X | ¬ fvc_Good X} ∪ {X | ∃ r : ℕ, fvc_tauOK X r ∧
      fvc_tau X r ≤ N ∧ A * Real.sqrt N < ∑ i ∈ Finset.Icc 1 r,
        ((fvc_blkB X i : ℝ) + fvc_blkQ X i)}) ?_) ?_
  · rintro X ⟨o, ho, hoN, hlt⟩
    by_cases hg : fvc_Good X
    · right
      obtain ⟨r, hr, hro, hle⟩ := fvc_right_le hg ho
      refine ⟨r, hr, by exact_mod_cast hro ▸ hoN, lt_of_lt_of_le hlt ?_⟩
      have : (fvc_rightLen X o : ℝ) ≤ ((∑ i ∈ Finset.Icc 1 r, (fvc_blkB X i + fvc_blkQ X i) : ℤ) : ℝ) := by
        exact_mod_cast hle
      simpa using this
    · left; exact hg
  · calc mu p ({X | ¬ fvc_Good X} ∪ _) ≤ mu p {X | ¬ fvc_Good X} + mu p _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε := by rw [hG, zero_add]; exact hA N hN

include hT hSC hLC hHJ hNA hp0 hp1 in
/-- **Result 21 (`prop:outer-full-upper`, l.2417)** at root `0`. -/
theorem fvc_outer_full_upper0 :
    ∀ ε > 0, ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
      mu p {X | ∃ o : ℤ, fvc_rootOK X o ∧ -(N : ℤ) ≤ mOf X o ∧ o ≤ N ∧
        A * Real.sqrt N < (fvc_outerLen X o : ℝ)} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨R, hR⟩ := fvc_one_anchor_endpoint fvc_treeMax fvc_xiMean hSC hLC hHJ hNA hp0 hp1
    (ε / 3) hε3
  obtain ⟨A, hA⟩ := fvc_fp_right_upper hT hp0 hp1 (ε / 3) hε3
  refine ⟨R + A + 1, fun N hN => ?_⟩
  have hG : mu p {X | ¬ fvc_Good X} = 0 := by
    have := fvc_good_ae p; rwa [ae_iff] at this
  set L : Bool → Set Seq := fun t => {X | ∃ n, fvd_A_time n (shiftBy 1 X) ≤ N ∧
      R * Real.sqrt N < (fvc_walkB (fvd_Swalk (fvd_A_atoms (shiftBy 1 X)) t) n : ℝ)}
  set Rt := {X | ∃ o : ℤ, fvc_rootOK X o ∧ o ≤ N ∧ A * Real.sqrt N < (fvc_rightLen X o : ℝ)}
  have hsq : (1 : ℝ) ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hsub : {X | ∃ o : ℤ, fvc_rootOK X o ∧ -(N : ℤ) ≤ mOf X o ∧ o ≤ N ∧
      (R + A + 1) * Real.sqrt N < (fvc_outerLen X o : ℝ)} ⊆
      ((({X | ¬ fvc_Good X} ∪ L true) ∪ L false) ∪ Rt) := by
    rintro X ⟨o, ho, hNo, hoN, hlt⟩
    by_cases hg : fvc_Good X
    · by_contra hc
      simp only [Set.mem_union, not_or] at hc
      obtain ⟨⟨⟨-, hLt⟩, hLf⟩, hRt⟩ := hc
      obtain ⟨n, hn, hle⟩ := fvc_left_le hg ho
      have hnN : fvd_A_time n (shiftBy 1 X) ≤ N := by rw [hn]; omega
      have hwl : (fvc_walkB (fvd_Swalk (fvd_A_atoms (shiftBy 1 X))
          (fvd_A_bool (fdir X o).swap)) n : ℝ) ≤ R * Real.sqrt N := by
        cases hb : fvd_A_bool (fdir X o).swap
        · by_contra h; push_neg at h; exact hLf ⟨n, hnN, h⟩
        · by_contra h; push_neg at h; exact hLt ⟨n, hnN, h⟩
      have hr : (fvc_rightLen X o : ℝ) ≤ A * Real.sqrt N := by
        by_contra h; push_neg at h; exact hRt ⟨o, ho, hoN, h⟩
      have hsplit := fvc_outer_split hg ho
      have hl : (fvc_leftLen X o : ℝ) ≤ (fvc_walkB (fvd_Swalk (fvd_A_atoms (shiftBy 1 X))
          (fvd_A_bool (fdir X o).swap)) n : ℝ) := by exact_mod_cast hle
      have hsp : (fvc_outerLen X o : ℝ) = 1 + fvc_leftLen X o + fvc_rightLen X o := by
        exact_mod_cast hsplit
      linarith [hsq, hwl, hr, hl, hsp, hlt]
    · left; left; left; exact hg
  calc _ ≤ mu p ((({X | ¬ fvc_Good X} ∪ L true) ∪ L false) ∪ Rt) := measure_mono hsub
    _ ≤ mu p {X | ¬ fvc_Good X} + mu p (L true) + mu p (L false) + mu p Rt := by
        have h1 := measure_union_le (μ := mu p) (({X | ¬ fvc_Good X} ∪ L true) ∪ L false) Rt
        have h2 := measure_union_le (μ := mu p) ({X | ¬ fvc_Good X} ∪ L true) (L false)
        have h3 := measure_union_le (μ := mu p) {X | ¬ fvc_Good X} (L true)
        calc _ ≤ _ := h1
          _ ≤ _ := add_le_add_left (h2.trans (add_le_add_left h3 _)) _
    _ ≤ 0 + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
        rw [hG]
        gcongr
        · exact hR N hN 1 true
        · exact hR N hN 1 false
        · exact hA N hN
    _ = ENNReal.ofReal ε := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

include hT hSC hLC hHJ hNA hp0 hp1 in
/-- **Result 21 (`prop:outer-full-upper`, l.2417).** In the infinite iid word, for the root cut
at the deterministic raw index `s`: the outer perimeters of all loops surrounding the root whose
outer `F`-excursion envelopes `[φ(o), o]` lie in `[-N, N]` (relative to `s`) are
`O_P(√N)` uniformly. (Root `s` means the word `shiftBy s X`.) -/
theorem fvc_outer_full_upper :
    ∀ ε > 0, ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ s : ℤ,
      mu p {X | ∃ o : ℤ, fvc_rootOK (shiftBy s X) o ∧ -(N : ℤ) ≤ mOf (shiftBy s X) o ∧
        o ≤ N ∧ A * Real.sqrt N < (fvc_outerLen (shiftBy s X) o : ℝ)} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨A, hA⟩ := fvc_outer_full_upper0 hT hSC hLC hHJ hNA hp0 hp1 ε hε
  refine ⟨A, fun N hN s => ?_⟩
  exact (fvc_U_preimage_le (Sheffield.Proved.VC.mp_shiftBy p s) _).trans (hA N hN)

end main

end FV
