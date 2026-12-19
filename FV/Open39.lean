import FV.Open39Prob
import FV.Open39Scale
import FV.LargeBlock

/-!
# FV Lemma 39 (`lem:lb-local`): the centred estimate `(lb-centered-local)` — proved

Source: `source/finite_volume_proof_reviewed.tex`, l.4040-4124.

* `fvl_l_centered_holds`: `fvl_l_Centered p`, from GMS I's coupling (Theorem 1.13 =
  `GMS.PS.thm_cone_limit` + `Good`, `GMS.LP.ae_good`), FV Results 21 and 24, and the paper's own
  argument: small/large-scale root cone times of both types (`fvs_rootTypes_ae`, Blumenthal's
  0-1 law, coordinate symmetry, Brownian scaling), the enumeration of the run starts with
  shrinking envelopes (`fvs_startEnum`), `b n → ∞`/consecutiveness via `cnt` and the discrete
  selection (`fvs_core_eventually`), and the choice of constants (`fvs_coreL_prob`).
* `fvl_large_block_holds`: FV Result 38 (`fvl_large_block'`) without the hypothesis `hC`.
* `fvs_loopBubbleConv`, `fvl_c_coupling13_holds`: GMS I Lemmas 2.10, 2.11, 2.13 in the form
  `fvo_LoopBubbleConv` from `Good`, and the coupling `fvl_c_Coupling13`.

Hypothesis `fvs_H2 p` (NOT a premise; being proved elsewhere, cf. `FV/OpenArc*`): the increment
processes of GMS I's two-sided `ZB` after/before rational times are correlated Brownian motions
(hypotheses `h2a`, `h2b` of FV Results 23/24), for a continuous version of `ZB`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

/-- **Hypotheses `h2a`, `h2b` of FV Results 23/24 for GMS I's `ZB`**: for four independent
Brownian motions, some continuous version `Z` of `ZB B p` has correlated-Brownian increment
processes after and (reversed) before every rational time. -/
def fvs_H2 (p : unitInterval) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (B i) P) →
    iIndepFun (fun i ω => fun t => B i t ω) P →
    ∃ Z : Ω → PathL, (∀ᵐ ω ∂P, ⇑(Z ω) = ZB B p ω) ∧
      (∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω))) ∧
      (∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω)))

/-- **GMS I Lemmas 2.10, 2.11, 2.13** (`fvo_LoopBubbleConv`) from `Good`. -/
theorem fvs_loopBubbleConv {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq} (G : Good Z Xs) :
    fvo_LoopBubbleConv Z Xs := by
  classical
  intro σ E
  obtain ⟨bs, hbs⟩ := G.inner_outer E
  refine ⟨bs, fun j => ?_⟩
  obtain ⟨SA, -⟩ := hbs j
  refine ⟨?_, SA.limQm, fun t ht => ?_⟩
  · filter_upwards [SA.ev] with n h
    exact ⟨h.2.1.1.1, h.2.2.2⟩
  · obtain ⟨It, M⟩ := G.max_approx (E.start j) SA ht.1
    refine ⟨It, ?_, M.limm⟩
    filter_upwards [M.ev, G.class_I (E.start j) SA ht.1 M] with n h1 h2
    rw [iset_eq (Xs n) (j + bs n) Xs (fun n => thetaD (Xs n) (j + bs n)) n rfl rfl,
      Finset.mem_filter, mem_maxS]
    exact ⟨h1, h2.2 ht.2⟩

section main

variable (Shi : GMS.Imported.Shimura43) (Shi2 : GMS.Imported.Shimura2)
  (Sup : GMS.Imported.BMSupport) (NotMin : GMS.Imported.BMNotAtMin)
  (MU : GMS.Imported.MeanderUniform) (MC : GMS.Imported.MinCDFCont)
  (ML : GMS.Imported.MeanderLimit) (CTE : GMS.Imported.ConeTimeExists)
  (SC : GMS.Imported.SheffieldCoupling) (RC : GMS.Imported.Recouple)
  (CR : GMS.Imported.ConeRegular) (MR : GMS.Imported.MaximalRegular)
  (LR : GMS.Imported.LoopRegular)
  (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
  (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
  (hRS : Imported.ReflectionSup) (Blu4 : Imported.Blumenthal01Fin4)

include Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- GMS I's coupling (Theorem 1.13) with a.s. `Good`, `fvo_PathProps` and `fvs_RootTypes`. -/
theorem fvs_coupling {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (H2 : fvs_H2 p) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Ω → PathL) (Xs : ℕ → Ω → Seq), (∀ n, Measurable (Xs n)) ∧
      (∀ n, P.map (Xs n) = mu p) ∧
      (∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω))) ∧
      (∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))) ∧
      ∀ᵐ ω ∂P, Good (Z ω) (fun n => Xs n ω) ∧ fvo_PathProps (Z ω) ∧ fvs_RootTypes (Z ω) := by
  obtain ⟨C, hC⟩ := thm_cone_limit Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR p hp0 hp1
  have hC' : ConeLimitConcl C := by
    filter_upwards [hC] with ω h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨Z, hZ, h2a, h2b⟩ := H2 C.P C.B C.hB C.hind
  refine ⟨C.Ω, C.mΩ, C.P, C.prob, Z, C.Xs, C.hXm, C.hlaw, h2a, h2b, ?_⟩
  have hEx : ∀ q : ℚ, ∀ᵐ ω ∂C.P, fvo_ExitProp (fvo_rev q (Z ω)) := fun q =>
    fvo_outer_forward_exits SM hWil CTE Blu hp0 hp1 (h2a q)
  filter_upwards [ae_good CR MR LR hp0 hp1 C hC', hZ,
    fvo_ae_pathProps SM hWil CTE Blu hWK hRS hp0 hp1 h2a h2b hEx,
    fvs_rootTypes_ae Blu4 CR MR C.P C.B C.hB C.hind hp0 hp1] with ω hG hZω hPP hR
  rw [← hZω] at hG hR
  refine ⟨hG, ?_, hR⟩
  have h0 := hPP 0
  rw [Rat.cast_zero, fvo_trans_zero (Z ω) (fvo_zero_of_conv (Z ω).continuous hG.conv)] at h0
  exact h0

include Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 in
/-- **The coupling (H1) `fvl_c_Coupling13`** (GMS I Theorem 1.13 with Lemmas 2.10-2.13). -/
theorem fvl_c_coupling13_holds {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (H2 : fvs_H2 p) : fvl_c_Coupling13 p := by
  obtain ⟨Ω, mΩ, P, hP, Z, Xs, hXm, hlaw, h2a, h2b, h0⟩ :=
    fvs_coupling Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 hp0 hp1 H2
  refine ⟨Ω, mΩ, P, hP, Z, Xs, h2a, h2b, hXm, hlaw, ?_⟩
  filter_upwards [h0] with ω h
  exact ⟨h.1.allm, h.1.noflex, h.1.conv, fvs_loopBubbleConv h.1⟩

variable (hT : FV.Imported.ReducedWalkTail) (hLC : GMS.Imported.LevelCross)
  (hHJ : GMS.Imported.HitJointLaw) (hNA : GMS.Imported.NormalAttraction)

lemma fvs_small_of {X : Seq} {M : ℕ} {A : ℝ}
    (h : X ∉ {X : Seq | ∃ o : ℤ, fvc_rootOK (Sheffield.Proved.VC.shiftBy 0 X) o ∧
      -(M : ℤ) ≤ mOf (Sheffield.Proved.VC.shiftBy 0 X) o ∧ o ≤ M ∧
      A * Real.sqrt M < (fvc_outerLen (Sheffield.Proved.VC.shiftBy 0 X) o : ℝ)}) :
    fvl_c_Small X M A := by
  have h0 : Sheffield.Proved.VC.shiftBy 0 X = X :=
    funext fun i => by simp [Sheffield.Proved.VC.shiftBy]
  intro o ho h1 h2
  by_contra h3
  push Not at h3
  exact h ⟨o, by rw [h0]; exact ho, by rw [h0]; exact h1, h2, by rw [h0]; exact h3⟩

include Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 hT hLC hHJ hNA in
/-- **Lemma 39, centred estimate `(lb-centered-local)`**, unconditionally (given the premises
and the hypothesis `fvs_H2`). -/
theorem fvl_l_centered_holds {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (H2 : fvs_H2 p) : fvl_l_Centered p := by
  intro d hd u hu
  obtain ⟨A, hA⟩ := fvc_outer_full_upper hT SC hLC hHJ hNA hp0 hp1 (u / 4) (by positivity)
  set K := |A| + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨Ω, mΩ, P, hP, Z, Xs, hXm, hlaw, -, -, h0⟩ :=
    fvs_coupling Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 hp0 hp1 H2
  have h0' : ∀ᵐ ω ∂P, Good (⇑(Z ω)) (fun n => Xs n ω) ∧ fvo_PathProps (⇑(Z ω)) ∧
      fvs_RootTypes (⇑(Z ω)) := h0
  have hsd : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨a, b, ha, haM, hb, hev⟩ := fvs_coreL_prob p (Z := fun ω => ⇑(Z ω)) hXm hlaw h0' hd
    (half_pos hu) (amax := 1 / (K * Real.sqrt (2 * d))) (by positivity)
    (fun a => (a / K) ^ 2 / 2) (fun a ha => by positivity)
  set e := (a / K) ^ 2 / 2 with he_def
  have he : 0 < e := by positivity
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop
    (⌈1 / d⌉₊ + ⌈1 / e⌉₊ + 1)))
  refine ⟨a, b, ha, hb, r₀, fun r hr => ?_⟩
  obtain ⟨hC, hrl⟩ := hr₀ r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrd : 1 ≤ d * r := by
    have : 1 / d ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1/d⌉₊ ≤ r by omega))
    rwa [div_le_iff₀ hd, mul_comm] at this
  have hre : 1 ≤ e * r := by
    have : 1 / e ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1/e⌉₊ ≤ r by omega))
    rwa [div_le_iff₀ he, mul_comm] at this
  set D := ⌈d * r⌉₊ with hDdef
  set N := ⌈e * r⌉₊ with hNdef
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
  have hD2 : (D : ℝ) ≤ 2 * d * r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ d * r by positivity); linarith
  have hN2 : (N : ℝ) ≤ 2 * e * r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ e * r by positivity); linarith
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hAabs : A ≤ |A| := le_abs_self A
  -- numerical conditions
  have hAD : A * Real.sqrt D ≤ Real.sqrt r / a + 1 := by
    have h1 : Real.sqrt D ≤ Real.sqrt (2 * d) * Real.sqrt r := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
    have h2 : a * (K * Real.sqrt (2 * d)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).1 haM; linarith
    have h3 : K * Real.sqrt (2 * d) * Real.sqrt r ≤ Real.sqrt r / a := by
      rw [le_div_iff₀ ha]; nlinarith
    have h4 : A * Real.sqrt D ≤ K * Real.sqrt D := by
      have := Real.sqrt_nonneg (D : ℝ); nlinarith [abs_nonneg A]
    have h5 : K * Real.sqrt D ≤ K * (Real.sqrt (2 * d) * Real.sqrt r) :=
      mul_le_mul_of_nonneg_left h1 hK0.le
    nlinarith
  have hAN : A * Real.sqrt N < a * Real.sqrt r + 1 := by
    have h1 : Real.sqrt N ≤ a / K * Real.sqrt r := by
      have h2e : 2 * e = (a / K) ^ 2 := by rw [he_def]; ring
      rw [← Real.sqrt_sq (show 0 ≤ a / K by positivity), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by rw [← h2e]; linarith)
    have h4 : A * Real.sqrt N ≤ |A| * Real.sqrt N := by
      have := Real.sqrt_nonneg (N : ℝ); nlinarith
    have h5 : |A| * Real.sqrt N ≤ |A| * (a / K * Real.sqrt r) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
    have h6 : |A| * (a / K * Real.sqrt r) ≤ a * Real.sqrt r := by
      have : |A| * (a / K) ≤ a := by
        rw [mul_div_assoc', div_le_iff₀ hK0]; nlinarith
      nlinarith
    linarith
  -- the bad sets of Result 21
  set Bad : ℕ → Set Seq := fun M => {X | ∃ o : ℤ, fvc_rootOK (Sheffield.Proved.VC.shiftBy 0 X) o ∧
    -(M : ℤ) ≤ mOf (Sheffield.Proved.VC.shiftBy 0 X) o ∧ o ≤ M ∧
    A * Real.sqrt M < (fvc_outerLen (Sheffield.Proved.VC.shiftBy 0 X) o : ℝ)}
  have hsub : {X | ¬ fvl_A X 0 (-(D : ℤ)) (D : ℤ) r a b} ⊆
      ({X | ¬ fvs_CoreL X (D : ℤ) (N : ℤ) r a b} ∪ Bad D) ∪ Bad N := by
    intro X hX
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    obtain ⟨⟨hCL, hBD⟩, hBN⟩ := hc
    exact hX (fvl_c_A_of_core ha (fvs_core_of_coreL ha hCL (fvs_small_of hBD) hAD)
      (fvs_small_of hBN) hAN)
  calc mu p {X | ¬ fvl_A X 0 (-(D : ℤ)) (D : ℤ) r a b}
      ≤ mu p (({X | ¬ fvs_CoreL X (D : ℤ) (N : ℤ) r a b} ∪ Bad D) ∪ Bad N) := measure_mono hsub
    _ ≤ mu p {X | ¬ fvs_CoreL X (D : ℤ) (N : ℤ) r a b} + mu p (Bad D) + mu p (Bad N) :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (u / 2) + ENNReal.ofReal (u / 4) + ENNReal.ofReal (u / 4) :=
        add_le_add (add_le_add hC (hA D hD1 0)) (hA N hN1 0)
    _ = ENNReal.ofReal u := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

variable (hR : Imported.SheffieldReroot) (hDoney : GMS.Imported.DoneyLLT)
  (RT : GMS.Imported.RenewalTauberian) (hM : GMS.FK2.Imported.ZMarkovHeatKernel)

include Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS Blu4 hT hLC hHJ hNA
  hR hDoney RT hM in
/-- **FV Result 38** (`fvl_large_block'`) without the hypothesis `hC`. -/
theorem fvl_large_block_holds (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (H2 : fvs_H2 p) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ q > 0, ∃ a ε a' : ℝ, 0 < a ∧ 0 < ε ∧ 0 < a' ∧ ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (1 - q) * mu p (GMS.FK2.EmptyEvent n) ≤
        mu p (GMS.FK2.EmptyEvent n ∩ {X | fvl_LB (2*n) ⌊(n:ℝ)^ξ⌋₊ a ε ξ a' X}) :=
  fvl_large_block' hR SC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT NotMin hM p hp0 hp1
    (fvl_l_centered_holds Shi Shi2 Sup NotMin MU MC ML CTE SC RC CR MR LR SM hWil Blu hWK hRS
      Blu4 hT hLC hHJ hNA hp0 hp1 H2) hξ0 hξ1

end main

end FV
