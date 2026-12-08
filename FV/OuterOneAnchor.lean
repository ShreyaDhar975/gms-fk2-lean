import FV.OuterOneAnchorBase

/-!
# FV §6.2, word level (part 2): Lemma 17 and Proposition 18 (one anchor)

Source: `source/finite_volume_proof_reviewed.tex`, l.1917-2081.

Main results (anchor `0`, hamburger coordinate; `J_k = fvc_J X k`):
* `fvc_EK_word`: `E K_N ≤ C √N` (the intermediate claim of l.2018-2024).
* `fvc_raw_overshoot` (**Lemma 17**, `lem:outer-raw-overshoot`): `T_N / N` is tight.
* `fvc_R_tree_tail`: `P[max_{v} B(v) > x] ≤ C/(x+1)` for the first tree of the backward forest,
  from the interface `fvc_StmtTreeMax` (Lemma 16, eq. `fp-tree-max`) applied to the law
  `ν` of the hamburger increment `ζ` of an atom (`ν = ½ δ₀ + ½ · stepLaw`; mean zero by the
  interface `fvc_StmtXiMean`).
* `fvc_one_anchor` (**Proposition 18**, first assertion): `N^{-1/2} max_{v in the first K_N
  trees} B(v)` is tight.

**Deviation (proof route).** The paper proves Prop. 18 by mirroring the forest, comparing
`R(v)`, `L(v)` with the range of the resolved inventory walk (Sheffield's invariance
principle) and bounding heights via a Wald identity. We instead apply the Wald-type bound
directly to the per-tree maximum of `B`: the tree started at `J_k = n < N` is the first tree of
`θ^{-n} X`, independent of `{J_k = n}` (`fvc_R_split`), so
`P(∃ k < K_N, max_{tree k} B > R√N) ≤ E K_N · P(max_{tree 0} B > R√N) ≤ C√N · C'/(R√N) = C''/R`
(`FV/OuterRenewal.lean`, `fvc_R_max_abs`). This uses Lemma 16's bound on `max B` per tree
(`fvc_StmtTreeMax`), exactly as the paper does for the heights at l.2072-2081. In
`fvc_EK_word`/Lemma 17 we use `P{J_k < N} ≤ P{D < N}^k` instead of `φ_N = E e^{-D/N}`.
The paper's cheeseburger records `J^C` are replaced by `J^H` (colour symmetry; see
`FV/OuterDefs.lean`); the cheeseburger statement is the `t = false` case of
`fvc_one_anchor_endpoint` in `FV/OuterOneAnchorEnd.lean`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

/-! ## The law of the hamburger increment of an atom -/

/-- `ν`, the law of `ζ = (if type = H then increment else 0)` of one atom. -/
def fvc_R_nu (p : unitInterval) : Measure ℤ := (fvd_atomLaw p).map fvc_R_zeta

lemma fvc_R_coin_single (t : Bool) :
    ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) {t} = 1 / 2 := by
  cases t <;> simp

lemma fvc_R_nu_single (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (w : ℤ) :
    fvc_R_nu p {w} = (1 / 2 : ℝ≥0∞) * fvd_stepLaw p {w} + (if w = 0 then 1 / 2 else 0) := by
  have hprob := fvd_A_stepLaw_isProb p hp0 hp1
  unfold fvc_R_nu
  rw [Measure.map_apply fvc_R_meas_zeta (measurableSet_singleton w)]
  by_cases hw : w = 0
  · subst hw
    have e : fvc_R_zeta ⁻¹' {0} = {(true, (0 : ℤ))} ∪ ({false} ×ˢ Set.univ) := by
      ext ⟨b, z⟩; cases b <;> simp [fvc_R_zeta]
    rw [e, measure_union (by simp) (by measurability), fvd_A_atomLaw_single, fvd_atomLaw,
      Measure.prod_prod, fvc_R_coin_single, measure_univ]
    simp
  · have e : fvc_R_zeta ⁻¹' {w} = {(true, w)} := by
      ext ⟨b, z⟩; cases b <;> simp [fvc_R_zeta, Ne.symm hw, eq_comm]
    rw [e, fvd_A_atomLaw_single, if_neg hw, add_zero]

lemma fvc_R_stepLaw_low (p : unitInterval) : fvd_stepLaw p {z : ℤ | z < -1} = 0 := by
  have hms : MeasurableSet {z : ℤ | z < -1} := (Set.to_countable _).measurableSet
  simp only [fvd_stepLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hms, Measure.sum_apply _ hms]
  have h1 : Set.indicator {z : ℤ | z < -1} (1 : ℤ → ℝ≥0∞) (-1) = 0 :=
    Set.indicator_of_notMem (by simp) _
  have h2 : Set.indicator {z : ℤ | z < -1} (1 : ℤ → ℝ≥0∞) 1 = 0 :=
    Set.indicator_of_notMem (by simp) _
  rw [h1, h2, mul_zero, mul_zero, add_zero, zero_add]
  refine ENNReal.tsum_eq_zero.2 fun k => ?_
  rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]

lemma fvc_R_nu_low (p : unitInterval) : fvc_R_nu p {z : ℤ | z < -1} = 0 := by
  unfold fvc_R_nu
  rw [Measure.map_apply fvc_R_meas_zeta (Set.to_countable _).measurableSet]
  refine measure_mono_null (t := Set.univ ×ˢ {z : ℤ | z < -1}) ?_ ?_
  · rintro ⟨b, z⟩ h
    cases b <;> simp_all [fvc_R_zeta]
  · rw [fvd_atomLaw, Measure.prod_prod, fvc_R_stepLaw_low, mul_zero]

lemma fvc_R_nu_mean (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hmean : (∑' d : ℕ, (d : ℝ≥0∞) * fvd_stepLaw p {(d : ℤ) - 1}) = 1) :
    (∑' d : ℕ, (d : ℝ≥0∞) * fvc_R_nu p {(d : ℤ) - 1}) = 1 := by
  simp_rw [fvc_R_nu_single p hp0 hp1, mul_add]
  rw [ENNReal.tsum_add]
  have e1 : ∀ d : ℕ, (d : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * fvd_stepLaw p {(d : ℤ) - 1}) =
      (1 / 2 : ℝ≥0∞) * ((d : ℝ≥0∞) * fvd_stepLaw p {(d : ℤ) - 1}) := fun d => by ring
  have e2 : ∀ d : ℕ, (d : ℝ≥0∞) * (if (d : ℤ) - 1 = 0 then (1 / 2 : ℝ≥0∞) else 0) =
      if d = 1 then (1 / 2 : ℝ≥0∞) else 0 := by
    intro d
    by_cases hd : d = 1
    · subst hd; simp
    · rw [if_neg (by omega), if_neg hd, mul_zero]
  simp_rw [e1, e2]
  rw [ENNReal.tsum_mul_left, hmean, tsum_ite_eq, mul_one, ENNReal.add_halves]

lemma fvc_R_nu_zero_ne (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    fvc_R_nu p {0} ≠ 1 := by
  have hprobA := fvd_A_atomLaw_isProb p hp0 hp1
  have : IsProbabilityMeasure (fvc_R_nu p) :=
    by unfold fvc_R_nu; infer_instance
  intro h1
  have hm1 : 0 < fvc_R_nu p {-1} := by
    rw [fvc_R_nu_single p hp0 hp1, fvd_A_stepLaw_single p hp0, if_pos rfl]
    have : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
    refine lt_of_lt_of_le ?_ le_self_add
    refine ENNReal.mul_pos (by norm_num) ?_
    exact (lt_of_lt_of_le this (le_self_add.trans le_self_add)).ne'
  have hu : fvc_R_nu p ({0} ∪ {-1}) = fvc_R_nu p {0} + fvc_R_nu p {-1} :=
    measure_union (by simp) (measurableSet_singleton _)
  have hle : fvc_R_nu p ({0} ∪ {-1}) ≤ 1 := prob_le_one
  rw [hu, h1] at hle
  have : fvc_R_nu p {-1} ≤ 0 :=
    (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa using hle)
  exact absurd hm1 (not_lt.2 this)

/-! ## The per-tree tail -/

section tree
variable (hTree : fvc_StmtTreeMax) (hXi : fvc_StmtXiMean)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
include hTree hXi hp0 hp1

/-- **Per-tree tail** (eq. `fp-tree-max` for the first tree of the backward forest). -/
theorem fvc_R_tree_tail : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    mu p {X | fvc_treeBig X x} ≤ ENNReal.ofReal (C / (x + 1)) := by
  have hp1' : (p : ℝ) < 1 := by linarith
  have hA := fvd_A_atomLaw_isProb p hp0 hp1'
  have : IsProbabilityMeasure (fvc_R_nu p) :=
    by unfold fvc_R_nu; infer_instance
  obtain ⟨C, hC, hb⟩ := hTree (fvc_R_nu p) (fvc_R_nu_low p)
    (fvc_R_nu_mean p hp0 hp1' (hXi p hp0 hp1)) (fvc_R_nu_zero_ne p hp0 hp1')
  refine ⟨C, hC, fun x hx => ?_⟩
  have hT := fvc_R_ms_treeBigSeq x
  have e : mu p {X | fvc_treeBig X x} =
      (Measure.infinitePi fun _ : ℕ => fvc_R_nu p) (fvc_treeBigSeq x) := by
    rw [fvc_R_treeBig_eq, ← Measure.map_apply fvd_A_measurable_atoms (fvc_R_meas_zmap hT),
      fvd_A_law p hp0 hp1, ← Measure.map_apply fvc_R_meas_zmap hT,
      Measure.infinitePi_map_pi (μ := fun _ : ℕ => fvd_atomLaw p) (f := fun _ => fvc_R_zeta) (fun _ => fvc_R_meas_zeta)]
    rfl
  rw [e, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hb x hx)

end tree

/-! ## `E K_N`, Lemma 17, Proposition 18 -/

section main
variable (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
  (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hSC hLC hp0 hp1 in
lemma fvc_R_hJ : mu p (GMS.FK2.HJ 1) = 1 := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  exact GMS.FK2.mu_HJ_one hLC C

include hSC hLC hHJ hNA hp0 hp1

/-- `∑_k P{J_k < N} ≤ √N / c`. -/
theorem fvc_R_EK_sum : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    ∑' k, mu p {X | fvc_J X k < N} ≤ ENNReal.ofReal (Real.sqrt N / c) := by
  have hJ := fvc_R_hJ hSC hLC hp0 hp1
  obtain ⟨⟨c, hc, hlow⟩, -⟩ := fvc_R_D_tails hSC hLC hHJ hNA hp0 hp1
  refine ⟨c, hc, fun N hN => ?_⟩
  exact fvc_R_EK_sqrt (P := mu p) (J := fun k X => fvc_J X k) (D := fun X => GMS.FK2.JH X 1)
    (GMS.FK2.measurable_JH 1) fvc_R_measurable_J
    (fun k => (fvc_R_gap_ae p hJ).mono fun X hX => (hX k).1.le)
    (fvc_R_gap_split p hJ) hc hN (hlow N hN)

/-- **`E K_N ≤ C √N`** (l.2018-2024). -/
theorem fvc_EK_word : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∫⁻ X, (fvc_KN X N : ℝ≥0∞) ∂(mu p) ≤ ENNReal.ofReal (C * Real.sqrt N) := by
  obtain ⟨c, hc, h⟩ := fvc_R_EK_sum hSC hLC hHJ hNA hp0 hp1
  refine ⟨1 / c, by positivity, fun N hN => ?_⟩
  have hms : ∀ k, MeasurableSet {X : Seq | fvc_J X k < N} :=
    fun k => fvc_R_measurable_J k measurableSet_Iio
  calc ∫⁻ X, (fvc_KN X N : ℝ≥0∞) ∂(mu p)
      ≤ ∫⁻ X, ∑' k, {X : Seq | fvc_J X k < N}.indicator 1 X ∂(mu p) := by
        refine lintegral_mono fun X => ?_
        calc (fvc_KN X N : ℝ≥0∞) = ∑ k ∈ Finset.range (fvc_KN X N), (1 : ℝ≥0∞) := by simp
          _ ≤ ∑ k ∈ Finset.range (fvc_KN X N), {X : Seq | fvc_J X k < N}.indicator 1 X := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hlt : fvc_J X k < N := by
                have := Nat.notMem_of_lt_sInf (Finset.mem_range.1 hk)
                simpa using this
              rw [Set.indicator_of_mem (show X ∈ {X : Seq | fvc_J X k < N} from hlt)]; rfl
          _ ≤ _ := ENNReal.sum_le_tsum _
    _ = ∑' k, mu p {X | fvc_J X k < N} := by
        rw [lintegral_tsum fun k => (measurable_one.indicator (hms k)).aemeasurable]
        exact tsum_congr fun k => lintegral_indicator_one (hms k)
    _ ≤ ENNReal.ofReal (Real.sqrt N / c) := h N hN
    _ = ENNReal.ofReal (1 / c * Real.sqrt N) := by congr 1; ring

/-- **Lemma 17 (`lem:outer-raw-overshoot`)**: `T_N/N` is tight. -/
theorem fvc_raw_overshoot : ∀ ε > 0, ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
    mu p {X | A * N < (fvc_TN X N : ℝ)} ≤ ENNReal.ofReal ε := by
  have hJ := fvc_R_hJ hSC hLC hp0 hp1
  obtain ⟨hlow, hup⟩ := fvc_R_D_tails hSC hLC hHJ hNA hp0 hp1
  exact fvc_R_overshoot_abs (P := mu p) (J := fun k X => fvc_J X k)
    (D := fun X => GMS.FK2.JH X 1) fvc_R_J_zero (GMS.FK2.measurable_JH 1) fvc_R_measurable_J
    (fun k => (fvc_R_gap_ae p hJ).mono fun X hX => (hX k).1.le)
    (fvc_R_gap_split p hJ) hlow hup

/-- The covering set: some tree started at `J_k = n < N` has `max B > x`. -/
def fvc_R_F (N : ℕ) (x : ℝ) : Set Seq :=
  ⋃ k, ⋃ n ∈ Finset.range N,
    ({X | fvc_J X k = n} ∩ shiftBy (-(n : ℤ)) ⁻¹' {X | fvc_treeBig X x})

omit hSC hLC hHJ hNA hp0 hp1 in
lemma fvc_R_F_meas (N : ℕ) (x : ℝ) : MeasurableSet (fvc_R_F N x) :=
  MeasurableSet.iUnion fun k => Finset.measurableSet_biUnion _ fun n _ =>
    (fvc_R_measurable_J k (measurableSet_singleton n)).inter
      ((fvd_A_measurable_shiftBy _) (fvc_R_ms_treeBig x))

omit hSC hLC hHJ hNA hp0 hp1 in
lemma fvc_R_F_of {X : Seq} {N k : ℕ} {x : ℝ} (hk : fvc_J X k < N)
    (h : fvc_treeBig (shiftBy (-(fvc_J X k : ℤ)) X) x) : X ∈ fvc_R_F N x := by
  simp only [fvc_R_F, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Finset.mem_range, exists_prop]
  exact ⟨k, fvc_J X k, hk, rfl, h⟩

/-- The bound on the covering set. -/
theorem fvc_R_F_bound (hTree : fvc_StmtTreeMax) (hXi : fvc_StmtXiMean) :
    ∀ ε > 0, ∃ R : ℝ, 0 < R ∧ ∀ N : ℕ, 1 ≤ N →
      mu p (fvc_R_F N (R * Real.sqrt N)) ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hJ := fvc_R_hJ hSC hLC hp0 hp1
  obtain ⟨c, hc, hEK⟩ := fvc_R_EK_sum hSC hLC hHJ hNA hp0 hp1
  obtain ⟨C, hC, hT⟩ := fvc_R_tree_tail hTree hXi hp0 hp1
  refine ⟨C / (c * ε), by positivity, fun N hN => ?_⟩
  set R := C / (c * ε) with hR
  have hR0 : 0 < R := by positivity
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hx : 0 ≤ R * Real.sqrt N := by positivity
  calc mu p (fvc_R_F N (R * Real.sqrt N))
      ≤ (∑' k, mu p {X | fvc_J X k < N}) * mu p {X | fvc_treeBig X (R * Real.sqrt N)} :=
        fvc_R_max_abs (P := mu p) (J := fun k X => fvc_J X k) fvc_R_measurable_J
          (fun _ n => shiftBy (-(n : ℤ)) ⁻¹' {X | fvc_treeBig X (R * Real.sqrt N)}) _
          (fun k n => fvc_R_split p hJ k n (fvc_R_ms_treeBig _) (fvc_R_depNeg_treeBig _)) N
    _ ≤ ENNReal.ofReal (Real.sqrt N / c) * ENNReal.ofReal (C / (R * Real.sqrt N + 1)) := by
        gcongr
        · exact hEK N hN
        · exact hT _ hx
    _ = ENNReal.ofReal (Real.sqrt N / c * (C / (R * Real.sqrt N + 1))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        have hCe : C = R * (c * ε) := by rw [hR]; field_simp
        rw [hCe]
        have : 0 ≤ c * ε := by positivity
        nlinarith [mul_pos hR0 hsN]

/-- **Proposition 18 (`prop:outer-one-anchor`), first assertion.** -/
theorem fvc_one_anchor (hTree : fvc_StmtTreeMax) (hXi : fvc_StmtXiMean) :
    ∀ ε > 0, ∃ R : ℝ, ∀ N : ℕ, 1 ≤ N →
      mu p {X | ∃ k < fvc_KN X N,
        fvc_treeBig (shiftBy (-(fvc_J X k : ℤ)) X) (R * Real.sqrt N)} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨R, -, hR⟩ := fvc_R_F_bound hSC hLC hHJ hNA hp0 hp1 hTree hXi ε hε
  refine ⟨R, fun N hN => le_trans (measure_mono ?_) (hR N hN)⟩
  rintro X ⟨k, hk, h⟩
  have hlt : fvc_J X k < N := by
    have := Nat.notMem_of_lt_sInf hk
    simpa using this
  exact fvc_R_F_of hlt h

end main

end FV
