import FV.OuterArcAS1
import FV.OuterArcMeas
import FV.OuterArcRec

/-!
# FV Lemma 23 (`lem:outer-positive-arc`) and Prop. 24 (`prop:outer-liminf`), almost surely

Source: `source/finite_volume_proof_reviewed.tex`, l.2500-2650.

**Setting.** `Z : Ω → PathL` is a two-sided path process on a probability space with
* `h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω))` (the reversed increments from each
  rational time are correlated Brownian motions),
* `h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω))` (the forward increments from each
  rational time are correlated Brownian motions),
* `hEx : ∀ q : ℚ, ∀ᵐ ω ∂P, fvo_ExitProp (fvo_rev q (Z ω))` (the conclusion of Lemma 22,
  `lem:outer-forward-exits`, for the reversed processes; it is proved in `FV/OuterArcExits.lean`
  and is taken here as a hypothesis so that this file does not depend on it).

Premises: `Imported.StrongMarkovStop`, `Imported.WilliamsReversal`, `GMS.Imported.ConeTimeExists`,
`Imported.Blumenthal01`, `Imported.WedgeKernelSeries`, `Imported.ReflectionSup` (all pre-existing).

**Main results.** With `fvo_trans m w = fun t => w (m + t) - w m`:
* `fvo_ae_pathProps` (task 1): a.s., for every rational `m`, `fvo_PathProps (fvo_trans m (Z ω))`,
  i.e. continuity, `fvo_StrictCone` (from Cor. 8 for `shiftR (m+q) Z`), `fvo_LowInf` (from
  `fvo_recurrent` for `fvo_rev r Z`), `fvo_NonRet` (from Lemma 9 for `shiftR (m+q) Z`),
  `fvo_HitRecords` (from `StrongMarkovStop` at `T = fvo_hit b r L N` and the records lemma
  `fva2r_records_after` for `shiftR m Z`), and the Lemma 22 conclusion for all reversed processes
  `s ↦ w_m(q - max s 0) - w_m(q) = fvo_rev (m+q) Z` (from `hEx`).
* `fvo_outer_positive_arc` (**Lemma 23**): a.s., for every rational `m` and every run start `σ` of
  `w_m = fvo_trans m (Z ω)` (`GMS.LP.IsStart`): some `t ∈ TC w_m σ` has `bdir w_m t = bdir w_m σ`,
  and every maximal proper cone time `t` of `(v(σ), σ)` has a positive arc: some
  `s ∈ (v(σ), v(t))` with `w_m(s) < w_m(v(t))` in both coordinates.
* `fvo_outer_liminf` (**Prop. 24**): under the extra a.s. hypotheses `∀ n, AllM (Xs n ω)`,
  `∀ n k, Y (Xs n ω) k ≠ .flex`, `Zfull n (Xs n ω) → Z ω` locally uniformly and
  `fvo_LoopBubbleConv (Z ω) (Xs · ω)`: a.s., for every enumeration `σ` of the run starts there is an
  index shift `bⁿ` with the convergence facts of `fvo_LoopBubbleConv`, and for every `j` some
  `c > 0` with `c ≤ B_n(θ_{j+bⁿ}) / √n` eventually (`B_n = fvc_outerLen`); in particular
  `liminf n^{-1/2} B_n > 0`.

**Deviations.**
* Lemma 23 is stated for the translates `fvo_trans m (Z ω)`, `m ∈ ℚ` (as requested); the
  deterministic version `fvo_arc_det` (`FV/OuterArcAS1.lean`) holds for any path with
  `fvo_PathProps`.
* `fvo_LoopBubbleConv` (the conclusion of GMS I Lemmas 2.10, 2.11, 2.13) is a hypothesis, because
  GMS's Lean proof of it goes through `Good`, which contains the false hypothesis H4.
* In Prop. 24 the path properties are used at `m = 0`; `Z ω 0 = 0` is derived from the
  convergence `Zfull n (Xs n ω) → Z ω` (`Zfull n X 0 = 0`), so `fvo_trans 0 (Z ω) = Z ω`.
* Prop. 24 is proved in the form `∃ c > 0, eventually c ≤ B_n/√n` (which gives `liminf > 0`).
No GMS lemma with hypotheses `ConeReg`, `Good` or `Imported.ConeRegular` is used, nor
`Imported.QuadBridgeKernel`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS GMS.FK2 GMS.PS GMS.XA GMS.LP

noncomputable section

namespace FV

/-! ### Deterministic transfers to the translated paths -/

lemma fvo_strict_of {z : PathL} {m : ℝ}
    (h : ∀ q : ℚ, ∀ s t : ℝ, 0 < s → s < t → (∀ r ∈ Icc s t, InCone (shiftR (m + q) z) t r) →
      ∀ u ∈ Ioo s t, (shiftR (m + q) z t).1 < (shiftR (m + q) z u).1 ∧
        (shiftR (m + q) z t).2 < (shiftR (m + q) z u).2) :
    fvo_StrictCone (fvo_trans m z) := by
  intro t ht s hs
  obtain ⟨t', ht', ht's⟩ : ∃ t' ∈ coneSet (fvo_trans m z) t, t' < s := by
    by_cases hb : BddBelow (coneSet (fvo_trans m z) t)
    · exact exists_lt_of_csInf_lt ht hs.1
    · exact not_bddBelow_iff.1 hb s
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ht's
  have hW : ∀ x : ℝ, 0 ≤ x → shiftR (m + q) z x = fvo_trans m z (q + x) - fvo_trans m z q :=
    fun x hx => fvo_trans_shiftR m q z hx
  have hst : s < t := hs.2
  have htq : (q : ℝ) + (t - q) = t := by ring
  have hsq : (q : ℝ) + (s - q) = s := by ring
  have key := h q ((s - q) / 2) (t - q) (by linarith) (by linarith) (fun r hr => by
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hc := ht'.2 (q + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    unfold InCone at hc ⊢
    rw [hW _ (by linarith), hW r hr0, htq]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right]
    exact hc) (s - q) ⟨by linarith, by linarith⟩
  rw [hW _ (by linarith), hW _ (by linarith), htq, hsq] at key
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using key

lemma fvo_lowInf_of {z : PathL} (m : ℝ)
    (h : ∀ r : ℚ, (∀ M : ℝ, ∃ u ≥ 0, (fvo_rev r z u).1 < M) ∧
      (∀ M : ℝ, ∃ u ≥ 0, (fvo_rev r z u).2 < M)) :
    fvo_LowInf (fvo_trans m z) := by
  constructor
  · intro M c
    obtain ⟨r, hr⟩ := exists_rat_lt (m + c)
    obtain ⟨u, hu, hlt⟩ := (h r).1 (M + (z m).1 - (z r).1)
    refine ⟨r - u - m, by linarith, ?_⟩
    rw [fvo_rev_apply, max_eq_left hu] at hlt
    have e : m + ((r : ℝ) - u - m) = r - u := by ring
    simp only [fvo_trans, e, Prod.fst_sub] at hlt ⊢
    linarith
  · intro M c
    obtain ⟨r, hr⟩ := exists_rat_lt (m + c)
    obtain ⟨u, hu, hlt⟩ := (h r).2 (M + (z m).2 - (z r).2)
    refine ⟨r - u - m, by linarith, ?_⟩
    rw [fvo_rev_apply, max_eq_left hu] at hlt
    have e : m + ((r : ℝ) - u - m) = r - u := by ring
    simp only [fvo_trans, e, Prod.snd_sub] at hlt ⊢
    linarith

lemma fvo_nonRet_of {z : PathL} {m : ℝ} (hL : fvo_LowInf (fvo_trans m z))
    (h : ∀ q : ℚ, ∀ b : ℝ, fva_NonReturnOn (shiftR (m + q) z) 0 b) :
    fvo_NonRet (fvo_trans m z) := by
  intro t ht heq
  have hb := fvo_bdd hL t
  have hvt := vZ_lt ht hb
  have hin := inCone_Icc_vZ (fvo_trans_continuous m z) ht hb
  obtain ⟨q, hq⟩ := exists_rat_lt (vZ (fvo_trans m z) t)
  have hW : ∀ x : ℝ, 0 ≤ x → shiftR (m + q) z x = fvo_trans m z (q + x) - fvo_trans m z q :=
    fun x hx => fvo_trans_shiftR m q z hx
  have htq : (q : ℝ) + (t - q) = t := by ring
  have hvq : (q : ℝ) + (vZ (fvo_trans m z) t - q) = vZ (fvo_trans m z) t := by ring
  refine h q (t - q + 1) (vZ (fvo_trans m z) t - q) (t - q) (by linarith) (by linarith)
    (by linarith) ?_ ?_
  · rw [hW _ (by linarith), hW _ (by linarith), htq, hvq, heq]
  · intro u hu
    have hc := hin (q + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    unfold InCone at hc ⊢
    rw [hW _ (by linarith), hW u (by linarith [hu.1]), htq]
    simpa only [Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right] using hc

lemma fvo_hitRecords_of {z : PathL} {m : ℝ}
    (h : ∀ (b : Burger) (r L : ℚ) (N : ℕ), 0 < r → (r : ℝ) ≤ N →
      fvo_RecordsAt (shiftR m z) (fvo_hit b r L N (shiftR m z))) :
    fvo_HitRecords (fvo_trans m z) := by
  intro b r L N hr hrN
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr.le
  have hag : ∀ u : ℝ, 0 ≤ u → (shiftR m z) u = fvo_trans m z u :=
    fun u hu => fvo_trans_shiftR0 m z hu
  rw [← fvo_hit_congr hag b hr0 L N]
  exact fvo_RecordsAt_congr hag (fvo_hit_nonneg b hr0 hrN _) (h b r L N hr hrN)

lemma fvo_exit_of {z : PathL} {m : ℚ} (h : ∀ q : ℚ, fvo_ExitProp (fvo_rev q z)) :
    ∀ q : ℚ, fvo_ExitProp (fun s => fvo_trans m z (q - max s 0) - fvo_trans m z q) := by
  intro q
  rw [fvo_trans_rev]
  have := h (m + q)
  rwa [Rat.cast_add] at this

/-! ### Task 1: the almost sure path properties -/

theorem fvo_ae_pathProps (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → PathL}
    (h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω)))
    (h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω)))
    (hEx : ∀ q : ℚ, ∀ᵐ ω ∂P, fvo_ExitProp (fvo_rev q (Z ω))) :
    ∀ᵐ ω ∂P, ∀ m : ℚ, fvo_PathProps (fvo_trans m (Z ω)) := by
  have hC8 : ∀ᵐ ω ∂P, ∀ r : ℚ, ∀ s t : ℝ, 0 < s → s < t →
      (∀ x ∈ Icc s t, InCone (shiftR r (Z ω)) t x) →
      ∀ u ∈ Ioo s t, (shiftR r (Z ω) t).1 < (shiftR r (Z ω) u).1 ∧
        (shiftR r (Z ω) t).2 < (shiftR r (Z ω) u).2 :=
    ae_all_iff.2 fun r => fva2d_cone_strict hWil hp0 hp1 (h2b r)
  have hRec : ∀ᵐ ω ∂P, ∀ r : ℚ, (∀ M : ℝ, ∃ u ≥ 0, (fvo_rev r (Z ω) u).1 < M) ∧
      (∀ M : ℝ, ∃ u ≥ 0, (fvo_rev r (Z ω) u).2 < M) :=
    ae_all_iff.2 fun r => fvo_recurrent hWil CTE Blu hp0 hp1 (h2a r)
  have hNR : ∀ᵐ ω ∂P, ∀ r : ℚ, ∀ b : ℝ, fva_NonReturnOn (shiftR r (Z ω)) 0 b :=
    ae_all_iff.2 fun r => fva9_nonReturn hWK hRS P p hp0 hp1 _ (h2b r)
  have hHR1 : ∀ (m : ℚ) (b : Burger) (r L : ℚ) (N : ℕ), ∀ᵐ ω ∂P, 0 < r → (r : ℝ) ≤ N →
      fvo_RecordsAt (shiftR m (Z ω)) (fvo_hit b r L N (shiftR m (Z ω))) := by
    intro m b r L N
    by_cases hc : 0 < r ∧ (r : ℝ) ≤ N
    · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast hc.1.le
      have hT := SM P p (fun ω => shiftR m (Z ω)) hp0 hp1 (h2b m)
        (fun w : PathL => fvo_hit b r L N w) (fvo_hit_measurable b r L N)
        (fvo_hit_nonneg b hr0 hc.2) (fvo_hit_galmarino b hr0 hc.2)
      filter_upwards [fva2r_records_after (fva2d_firstPassageDip hWil) CTE Blu hp0 hp1
        (Z := fun ω => shiftR m (Z ω)) (fun ω => fvo_hit b r L N (shiftR m (Z ω))) hT]
        with ω hω _ _
      exact hω
    · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ hc
  have hHR : ∀ᵐ ω ∂P, ∀ (m r L : ℚ) (N : ℕ),
      (0 < r → (r : ℝ) ≤ N →
        fvo_RecordsAt (shiftR m (Z ω)) (fvo_hit .C r L N (shiftR m (Z ω)))) ∧
      (0 < r → (r : ℝ) ≤ N →
        fvo_RecordsAt (shiftR m (Z ω)) (fvo_hit .H r L N (shiftR m (Z ω)))) := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro L
    rw [ae_all_iff]; intro N
    exact (hHR1 m .C r L N).and (hHR1 m .H r L N)
  have hE : ∀ᵐ ω ∂P, ∀ q : ℚ, fvo_ExitProp (fvo_rev q (Z ω)) := ae_all_iff.2 hEx
  filter_upwards [hC8, hRec, hNR, hHR, hE] with ω h1 h2 h3 h4 h5 m
  have hL := fvo_lowInf_of (m : ℝ) h2
  refine ⟨fvo_trans_continuous _ _, fvo_strict_of fun q => ?_, hL,
    fvo_nonRet_of hL fun q => ?_, fvo_hitRecords_of ?_, fvo_exit_of h5⟩
  · have := h1 (m + q)
    rwa [Rat.cast_add] at this
  · have := h3 (m + q)
    rwa [Rat.cast_add] at this
  · intro b r L N hr hrN
    cases b
    · exact (h4 m r L N).1 hr hrN
    · exact (h4 m r L N).2 hr hrN

/-! ### Lemma 23 -/

/-- **Lemma 23** (`lem:outer-positive-arc`), almost surely, for all rational translates
`w_m = fvo_trans m (Z ω)` of the two-sided path. -/
theorem fvo_outer_positive_arc (SM : Imported.StrongMarkovStop)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω)))
    (h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω)))
    (hEx : ∀ q : ℚ, ∀ᵐ ω ∂P, fvo_ExitProp (fvo_rev q (Z ω))) :
    ∀ᵐ ω ∂P, ∀ m : ℚ, ∀ σ, IsStart (fvo_trans m (Z ω)) σ →
      (∃ t ∈ TC (fvo_trans m (Z ω)) σ,
        bdir (fvo_trans m (Z ω)) t = bdir (fvo_trans m (Z ω)) σ) ∧
      ∀ t, IsMaximalConeTime (fvo_trans m (Z ω)) (Ioo (vZ (fvo_trans m (Z ω)) σ) σ) t →
        ∃ s ∈ Ioo (vZ (fvo_trans m (Z ω)) σ) (vZ (fvo_trans m (Z ω)) t),
          (fvo_trans m (Z ω) s).1 < (fvo_trans m (Z ω) (vZ (fvo_trans m (Z ω)) t)).1 ∧
          (fvo_trans m (Z ω) s).2 < (fvo_trans m (Z ω) (vZ (fvo_trans m (Z ω)) t)).2 := by
  filter_upwards [fvo_ae_pathProps SM hWil CTE Blu hWK hRS hp0 hp1 h2a h2b hEx] with ω h m σ hσ
  exact fvo_arc_det (h m) hσ

/-! ### Prop. 24 -/

lemma fvo_zero_of_conv {Xs : ℕ → Seq} {z : ℝ → ℝ × ℝ} (hz : Continuous z)
    (hconv : TendstoLocallyUniformly (fun n => Zfull n (Xs n)) z atTop) : z 0 = 0 := by
  have h1 : Tendsto (fun n => Zfull n (Xs n) 0) atTop (𝓝 (z 0)) :=
    hconv.tendsto_comp hz.continuousAt tendsto_const_nhds
  have h2 : Tendsto (fun n => Zfull n (Xs n) 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (Zfull_zero hn (Xs n)).symm)
  exact tendsto_nhds_unique h1 h2

/-- **Prop. 24** (`prop:outer-liminf`), almost surely. -/
theorem fvo_outer_liminf (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → PathL}
    (h2a : ∀ q : ℚ, IsCorrBM P p (fun ω => fvo_rev q (Z ω)))
    (h2b : ∀ q : ℚ, IsCorrBM P p (fun ω => shiftR q (Z ω)))
    (hEx : ∀ q : ℚ, ∀ᵐ ω ∂P, fvo_ExitProp (fvo_rev q (Z ω))) {Xs : ℕ → Ω → Seq}
    (hX : ∀ᵐ ω ∂P, (∀ n, AllM (Xs n ω)) ∧ (∀ n k, Y (Xs n ω) k ≠ .flex) ∧
      TendstoLocallyUniformly (fun n => Zfull n (Xs n ω)) (Z ω) atTop ∧
      fvo_LoopBubbleConv (Z ω) (fun n => Xs n ω)) :
    ∀ᵐ ω ∂P, ∀ σ : ℤ → ℝ, StartEnum (Z ω) σ → ∃ b : ℕ → ℤ,
      (∀ j : ℤ,
        (∀ᶠ n in atTop, IsFT (Xs n ω) (thetaD (Xs n ω) (j + b n)) ∧
          fdir (Xs n ω) (thetaD (Xs n ω) (j + b n)) = bdir (Z ω) (σ j)) ∧
        Tendsto (fun n => (thetaTD (Xs n ω) (j + b n) : ℝ) / n) atTop (𝓝 (vZ (Z ω) (σ j))) ∧
        ∀ t ∈ TC (Z ω) (σ j), ∃ It : ℕ → ℤ,
          (∀ᶠ n in atTop, It n ∈ LP.Iset (Xs n ω) (j + b n)) ∧
          Tendsto (fun n => (mOf (Xs n ω) (It n) : ℝ) / n) atTop (𝓝 (vZ (Z ω) t))) ∧
      ∀ j : ℤ, ∃ c > 0, ∀ᶠ n in atTop,
        c ≤ (fvc_outerLen (Xs n ω) (thetaD (Xs n ω) (j + b n)) : ℝ) / √(n : ℝ) := by
  filter_upwards [fvo_ae_pathProps SM hWil CTE Blu hWK hRS hp0 hp1 h2a h2b hEx, hX]
    with ω h ⟨hA, hY, hconv, hC⟩
  have h0 := h 0
  rw [Rat.cast_zero, fvo_trans_zero (Z ω) (fvo_zero_of_conv (Z ω).continuous hconv)] at h0
  exact fvo_outer_liminf_path h0 hA hY hconv hC

end FV
