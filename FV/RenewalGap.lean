import FV.RenewalGapFub
import FV.ShieldReg

/-!
# Positivity of the Brownian gap (`fvd_BrownianGapPos`)

For the inventory Brownian motion `w = (U, V)` (`fvb_w B p`) and `τ = inf{t : U(t) = 1}`, a.s.
`V(τ) < max_{[0,τ]} V`.

Route: the prefix-density premise `Imported.FirstPassageBridgePrefix`, integrated over the
endpoint `(s, v)` against `ds dv` (`fvm_fubini`), and the limit `a → 1⁻` (`fvm_limit_id`) give
`E[G(w^{τ})] = ∫ g(s,v) E[G(Q_{s,v})] ds dv` for bounded continuous `G` on `C([0,T])`. Applied to
`G = Φ_k = clamp(1 − k·gap_T)` and letting `k → ∞`, the right side is at most the tail
`∫_{s > T} g`, because `Q_{s,v}` has a strictly positive gap a.s. for `s ≤ T` (`fvm_maxV_gt`).
Letting `T → ∞` gives the claim.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {B : Fin 4 → ℝ≥0 → Ω' → ℝ}

lemma fvm_gJL_zero {p : unitInterval} {z : ℝ × ℝ} (hz : z.1 ≤ 0) : gJL p z = 0 := by
  unfold gJL; rw [if_neg (not_lt.2 hz)]

/-- **The identity at `a = 1`**: `E[G(w^τ)] = ∫ g(z) E[G(Q_z)] dz`. -/
theorem fvm_limit_id (hLC : GMS.Imported.LevelCross) (hHJ : GMS.Imported.HitJointLaw)
    (hFP : Imported.FirstPassageBridgePrefix) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') {T : ℝ} (hT : 0 < T)
    (G : fvb_Path T →ᵇ ℝ) :
    AEStronglyMeasurable (fun z => gJL p z *
        ∫ ω, G (fvb_toPath T (fvb_Q p B z.1 z.2 ω)) ∂P') volume ∧
      ∫ z, gJL p z * ∫ ω, G (fvb_toPath T (fvb_Q p B z.1 z.2 ω)) ∂P' =
        ∫ ω, G (fvb_toPath T (fvb_stop 1 (fvb_w B p ω))) ∂P' := by
  set a : ℕ → ℝ := fun n => 1 - (1 / 2) * (1 / ((n : ℝ) + 1)) with ha
  have ha0 : ∀ n, 0 < a n := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    simp only [ha]; linarith
  have ha1 : ∀ n, a n < 1 := fun n => by
    simp only [ha]; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hat : Tendsto a atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ha1⟩
    have := tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ))
    simpa [ha] using this
  obtain ⟨hgi, -⟩ := fvm_gJL_prob hHJ hp0 hp1 P' B hB hind
  have hF := fun n => fvm_fubini hLC hHJ hFP hp0 hp1 hB hind hT G (ha0 n) (ha1 n) (P' := P')
  set r : ℕ → ℝ × ℝ → ℝ := fun n z =>
    gJL p z * ∫ ω, G (fvb_toPath T (fvb_stop (a n) (fvb_Q p B z.1 z.2 ω))) ∂P' with hr
  have hlim : ∀ z, Tendsto (fun n => r n z) atTop
      (𝓝 (gJL p z * ∫ ω, G (fvb_toPath T (fvb_Q p B z.1 z.2 ω)) ∂P')) := by
    intro z
    rcases lt_or_ge 0 z.1 with hz | hz
    · exact ((fvm_Q_stop_conv hFP P' B hB hind hp0 hp1 hB hind hz z.2 hT G).comp hat).const_mul _
    · simp only [r, fvm_gJL_zero hz, zero_mul]; exact tendsto_const_nhds
  have haesm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).1)
    (Eventually.of_forall hlim)
  refine ⟨haesm, ?_⟩
  have h1 : Tendsto (fun n => ∫ z, r n z) atTop
      (𝓝 (∫ z, gJL p z * ∫ ω, G (fvb_toPath T (fvb_Q p B z.1 z.2 ω)) ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G‖ * gJL p z) (fun n => (hF n).1)
      (hgi.const_mul _) (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall hlim)
    simp only [r, norm_mul, Real.norm_eq_abs, abs_of_nonneg (gJL_nonneg hp0 hp1 z)]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (gJL_nonneg hp0 hp1 z)
    have := norm_integral_le_of_norm_le_const (μ := P') (C := ‖G‖)
      (f := fun ω => G (fvb_toPath T (fvb_stop (a n) (fvb_Q p B z.1 z.2 ω))))
      (Eventually.of_forall fun ω => G.norm_coe_le_norm _)
    simpa [Real.norm_eq_abs] using this
  have h2 : Tendsto (fun n => ∫ z, r n z) atTop
      (𝓝 (∫ ω, G (fvb_toPath T (fvb_stop 1 (fvb_w B p ω))) ∂P')) := by
    have : (fun n => ∫ z, r n z) =
        fun n => ∫ ω, G (fvb_toPath T (fvb_stop (a n) (fvb_w B p ω))) ∂P' :=
      funext fun n => (hF n).2
    rw [this]
    exact (fvm_w_stop_conv hLC hB hind p G).comp hat
  exact tendsto_nhds_unique h1 h2

/-! ### The gap functional on path space -/

/-- `gap_T(f) = max_{[0,T]} V − V(T)`. -/
def fvm_gapP {T : ℝ} (hT : 0 < T) (f : fvb_Path T) : ℝ :=
  fvb_maxVP f - (f ⟨T, hT.le, le_rfl⟩).2

lemma fvm_gapP_cont {T : ℝ} (hT : 0 < T) : Continuous (fvm_gapP hT) :=
  (fvb_maxVP_cont hT.le).sub (continuous_snd.comp (continuous_eval_const _))

lemma fvm_clamp_mem (x : ℝ) : 0 ≤ max 0 (min 1 x) ∧ max 0 (min 1 x) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `Φ_k = max(0, min(1, 1 − k·gap_T))`. -/
def fvm_Phi {T : ℝ} (hT : 0 < T) (k : ℕ) : fvb_Path T →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f => max 0 (min 1 (1 - k * fvm_gapP hT f)))
    (continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul (fvm_gapP_cont hT))))) 1
    (fun f => by
      obtain ⟨h0, h1⟩ := fvm_clamp_mem (1 - k * fvm_gapP hT f)
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)

lemma fvm_Phi_apply {T : ℝ} (hT : 0 < T) (k : ℕ) (f : fvb_Path T) :
    fvm_Phi hT k f = max 0 (min 1 (1 - k * fvm_gapP hT f)) := rfl

lemma fvm_Phi_mem {T : ℝ} (hT : 0 < T) (k : ℕ) (f : fvb_Path T) :
    0 ≤ fvm_Phi hT k f ∧ fvm_Phi hT k f ≤ 1 := fvm_clamp_mem _

lemma fvm_Phi_norm {T : ℝ} (hT : 0 < T) (k : ℕ) (f : fvb_Path T) : ‖fvm_Phi hT k f‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (fvm_Phi_mem hT k f).1]; exact (fvm_Phi_mem hT k f).2

lemma fvm_Phi_one {T : ℝ} (hT : 0 < T) (k : ℕ) {f : fvb_Path T} (h : fvm_gapP hT f ≤ 0) :
    fvm_Phi hT k f = 1 := by
  rw [fvm_Phi_apply]
  have : 1 ≤ 1 - k * fvm_gapP hT f := by
    have : (k : ℝ) * fvm_gapP hT f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg h
    linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

lemma fvm_Phi_tendsto {T : ℝ} (hT : 0 < T) {f : fvb_Path T} (h : 0 < fvm_gapP hT f) :
    Tendsto (fun k => fvm_Phi hT k f) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈1 / fvm_gapP hT f⌉₊] with k hk
  have hk' : 1 / fvm_gapP hT f ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have : 1 ≤ (k : ℝ) * fvm_gapP hT f := by rwa [div_le_iff₀ h] at hk'
  rw [fvm_Phi_apply, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- On `{τ ≤ T, V(τ) = max_{[0,τ]} V}` the stopped path has zero gap. -/
lemma fvm_gap_w {f : ℝ → ℝ × ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 < T)
    (hτ : fvb_tau 1 f ≤ T) (hg : fvb_maxV (fvb_tau 1 f) f ≤ (f (fvb_tau 1 f)).2) :
    fvm_gapP hT (fvb_toPath T (fvb_stop 1 f)) ≤ 0 := by
  have hc := fvm_stop_cont hf 1
  have hbdd : BddAbove ((fun u => (f u).2) '' Icc 0 (fvb_tau 1 f)) :=
    (isCompact_Icc.image (continuous_snd.comp hf)).bddAbove
  have h0 := fvb_tau_nonneg 1 f
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  have h1 : (fvb_toPath T (fvb_stop 1 f) ⟨T, hT.le, le_rfl⟩).2 = (f (fvb_tau 1 f)).2 := by
    rw [fvb_toPath_apply hc]; simp only [fvb_stop, min_eq_right hτ]
  have h2 : fvb_maxVP (fvb_toPath T (fvb_stop 1 f)) ≤ fvb_maxV (fvb_tau 1 f) f := by
    unfold fvb_maxVP
    refine ciSup_le fun u => ?_
    rw [fvb_toPath_apply hc]
    exact le_csSup hbdd ⟨min u (fvb_tau 1 f), ⟨le_min u.2.1 h0, min_le_right _ _⟩, rfl⟩
  unfold fvm_gapP; rw [h1]; linarith

lemma fvm_Q_end {Ω₂ : Type} [MeasurableSpace Ω₂] (p : unitInterval) (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) {s : ℝ} (hs : 0 < s)
    (v : ℝ) (ω : Ω₂) {T : ℝ} (hsT : s ≤ T) : (fvb_Q p W s v ω T).2 = v := by
  rw [← fvb_Q_cl p W hs.le, fvb_cl_of_le hs.le hsT]
  simp [fvb_Q, fvb_R, fvb_br, fvb_cl_of_le hs.le le_rfl, hs.ne']

/-- `Q_{s,v}` has strictly positive gap on `[0,T]`, `s ≤ T`. -/
lemma fvm_gap_Q_pos (hBlu : Imported.Blumenthal01Fin4) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') {T : ℝ} (hT : 0 < T) {s : ℝ}
    (hs : 0 < s) (hsT : s ≤ T) (v : ℝ) :
    ∀ᵐ ω ∂P', 0 < fvm_gapP hT (fvb_toPath T (fvb_Q p B s v ω)) := by
  filter_upwards [fvm_maxV_gt hBlu hp0 hp1 hB hind hs v, fvb_ae_good hB] with ω h1 hg
  unfold fvm_gapP
  rw [fvb_maxVP_Q_path p hg v hs hsT, fvb_toPath_apply (fvb_Q_cont p hg hs.ne' v),
    fvm_Q_end p B hs v ω hsT]
  linarith [le_max_right 0 v]

/-! ### The bound for fixed `T` -/

/-- `t(T) = ∫_{s > T} g`. -/
def fvm_tail (p : unitInterval) (T : ℝ) : ℝ :=
  ∫ z, {z : ℝ × ℝ | T < z.1}.indicator (gJL p) z

lemma fvm_bound_T (hLC : GMS.Imported.LevelCross) (hHJ : GMS.Imported.HitJointLaw)
    (hFP : Imported.FirstPassageBridgePrefix) (hBlu : Imported.Blumenthal01Fin4)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    {T : ℝ} (hT : 0 < T) :
    P'.real {ω | ∀ k : ℕ, 1 ≤ fvm_Phi hT k (fvb_toPath T (fvb_stop 1 (fvb_w B p ω)))} ≤
      fvm_tail p T := by
  obtain ⟨hgi, -⟩ := fvm_gJL_prob hHJ hp0 hp1 P' B hB hind
  have hmT : MeasurableSet {z : ℝ × ℝ | z.1 ≤ T} := measurableSet_le measurable_fst measurable_const
  have hmT' : MeasurableSet {z : ℝ × ℝ | T < z.1} := measurableSet_lt measurable_const measurable_fst
  set I : ℕ → ℝ × ℝ → ℝ := fun k z => ∫ ω, fvm_Phi hT k (fvb_toPath T (fvb_Q p B z.1 z.2 ω)) ∂P'
    with hI
  have hI01 : ∀ k z, 0 ≤ I k z ∧ I k z ≤ 1 := fun k z => by
    constructor
    · exact integral_nonneg fun ω => (fvm_Phi_mem hT k _).1
    · have := norm_integral_le_of_norm_le_const (μ := P') (C := 1)
        (f := fun ω => fvm_Phi hT k (fvb_toPath T (fvb_Q p B z.1 z.2 ω)))
        (Eventually.of_forall fun ω => fvm_Phi_norm hT k _)
      simp only [probReal_univ, mul_one] at this
      exact (le_abs_self _).trans this
  have hgI : ∀ k z, ‖gJL p z * I k z‖ ≤ gJL p z := fun k z => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gJL_nonneg hp0 hp1 z),
      abs_of_nonneg (hI01 k z).1]
    exact mul_le_of_le_one_right (gJL_nonneg hp0 hp1 z) (hI01 k z).2
  have hint : ∀ k, Integrable (fun z => gJL p z * I k z) :=
    fun k => hgi.mono' (fvm_limit_id hLC hHJ hFP hp0 hp1 hB hind hT (fvm_Phi hT k)).1
      (Eventually.of_forall (hgI k))
  set F : ℕ → ℝ × ℝ → ℝ := fun k => {z : ℝ × ℝ | z.1 ≤ T}.indicator (fun z => gJL p z * I k z)
    with hFdef
  -- the bound for each `k`
  have hk : ∀ k : ℕ, P'.real {ω | ∀ k : ℕ,
      1 ≤ fvm_Phi hT k (fvb_toPath T (fvb_stop 1 (fvb_w B p ω)))} ≤ (∫ z, F k z) + fvm_tail p T := by
    intro k
    have hY := ((fvm_Phi hT k).continuous.measurable.comp_aemeasurable
      (fvm_aemeas_stopw hLC hB hind p one_pos T))
    have hYi : Integrable (fun ω => fvm_Phi hT k (fvb_toPath T (fvb_stop 1 (fvb_w B p ω)))) P' :=
      (integrable_const (1 : ℝ)).mono' hY.aestronglyMeasurable (Eventually.of_forall fun ω => fvm_Phi_norm hT k _)
    have hM := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (fvm_Phi_mem hT k _).1) hYi 1
    rw [one_mul, ← (fvm_limit_id hLC hHJ hFP hp0 hp1 hB hind hT (fvm_Phi hT k)).2] at hM
    refine le_trans (measureReal_mono ?_) (hM.trans ?_)
    · intro ω hω; exact hω k
    unfold fvm_tail
    refine (integral_mono (hint k) (((hint k).indicator hmT).add (hgi.indicator hmT'))
      fun z => ?_).trans (integral_add ((hint k).indicator hmT) (hgi.indicator hmT')).le
    simp only [Pi.add_apply, indicator, mem_setOf_eq]
    by_cases hz : z.1 ≤ T
    · rw [if_pos hz, if_neg (not_lt.2 hz), add_zero]
    · rw [if_neg hz, if_pos (not_le.1 hz), zero_add]
      have := hgI k z
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
  -- `∫ F k → 0`
  have hF0 : Tendsto (fun k => ∫ z, F k z) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume) (gJL p) (F := F) (f := 0)
      (fun k => ((hint k).indicator hmT).aestronglyMeasurable) hgi
      (fun k => Eventually.of_forall fun z => by
        simp only [hFdef, indicator]
        split_ifs
        · exact hgI k z
        · rw [norm_zero]; exact gJL_nonneg hp0 hp1 z)
      (Eventually.of_forall fun z => ?_)
    · simpa using this
    simp only [hFdef, indicator, Pi.zero_apply]
    split_ifs with hz
    · rcases le_or_gt z.1 0 with hz0 | hz0
      · simp only [fvm_gJL_zero hz0, zero_mul]; exact tendsto_const_nhds
      · rw [show (0 : ℝ) = gJL p z * 0 by ring]
        refine Tendsto.const_mul _ ?_
        have hDCT := tendsto_integral_of_dominated_convergence (μ := P') (fun _ => (1 : ℝ))
          (F := fun k ω => fvm_Phi hT k (fvb_toPath T (fvb_Q p B z.1 z.2 ω))) (f := 0)
          (fun k => ((fvm_Phi hT k).continuous.measurable.comp_aemeasurable
            (fvb_aemeas_Q hB p T hz0.ne' z.2)).aestronglyMeasurable) (integrable_const _)
          (fun k => Eventually.of_forall fun ω => fvm_Phi_norm hT k _)
          ((fvm_gap_Q_pos hBlu hp0 hp1 hB hind hT hz0 hz z.2).mono fun ω hω =>
            fvm_Phi_tendsto hT hω)
        simpa using hDCT
    · exact tendsto_const_nhds
  have := ge_of_tendsto' (hF0.add_const (fvm_tail p T)) hk
  rwa [zero_add] at this

lemma fvm_tail_tendsto (hHJ : GMS.Imported.HitJointLaw) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') :
    Tendsto (fun m : ℕ => fvm_tail p m) atTop (𝓝 0) := by
  obtain ⟨hgi, -⟩ := fvm_gJL_prob hHJ hp0 hp1 P' B hB hind
  have := tendsto_integral_of_dominated_convergence (μ := volume) (gJL p)
    (F := fun (m : ℕ) => {z : ℝ × ℝ | (m : ℝ) < z.1}.indicator (gJL p)) (f := 0)
    (fun m => (hgi.indicator (measurableSet_lt measurable_const measurable_fst)).aestronglyMeasurable)
    hgi
    (fun m => Eventually.of_forall fun z => by
      simp only [indicator]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (gJL_nonneg hp0 hp1 z)]
      · rw [norm_zero]; exact gJL_nonneg hp0 hp1 z)
    (Eventually.of_forall fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈z.1⌉₊] with m hm
      have : z.1 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      simp only [indicator, mem_setOf_eq, if_neg (not_lt.2 this), Pi.zero_apply])
  simpa [fvm_tail] using this

/-- **Brownian gap positivity** (FV §4), from the prefix-density premise. -/
theorem fvm_gapPos (hLC : GMS.Imported.LevelCross) (hHJ : GMS.Imported.HitJointLaw)
    (hFP : Imported.FirstPassageBridgePrefix) (hBlu : Imported.Blumenthal01Fin4) :
    fvd_BrownianGapPos := by
  intro Ω' _ P' _ B hB hind p hp0 hp1
  set A : ℕ → Set Ω' := fun n => {ω | Continuous (fvb_w B p ω) ∧ fvb_tau 1 (fvb_w B p ω) ≤ n ∧
    fvb_maxV (fvb_tau 1 (fvb_w B p ω)) (fvb_w B p ω) ≤
      (fvb_w B p ω (fvb_tau 1 (fvb_w B p ω))).2} with hA
  have hA0 : ∀ n, P' (A n) = 0 := by
    intro n
    have hle : ∀ m : ℕ, n ≤ m → 1 ≤ m → P'.real (A n) ≤ fvm_tail p m := by
      intro m hnm hm
      have hT : (0 : ℝ) < m := by exact_mod_cast hm
      refine (measureReal_mono fun ω hω => ?_).trans
        (fvm_bound_T hLC hHJ hFP hBlu hp0 hp1 hB hind hT)
      obtain ⟨hc, hτ, hg⟩ := hω
      intro k
      rw [fvm_Phi_one hT k (fvm_gap_w hc hT (hτ.trans (by exact_mod_cast hnm)) hg)]
    have h0 : P'.real (A n) ≤ 0 :=
      ge_of_tendsto (fvm_tail_tendsto hHJ hp0 hp1 hB hind)
        ((eventually_ge_atTop (max n 1)).mono fun m hm =>
          hle m ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm))
    exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)
  have hnull : ∀ᵐ ω ∂P', ∀ n, ω ∉ A n :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hA0 n)
  filter_upwards [hnull, fvm_w_cont hB p] with ω hω hc
  obtain ⟨n, hn⟩ := exists_nat_ge (fvb_tau 1 (fvb_w B p ω))
  have := hω n
  simp only [hA, mem_setOf_eq, not_and, not_le] at this
  exact this hc hn

/-! ### Corollaries without the `hGap` hypothesis -/

theorem fvd_rw_gap' (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
    (hT : Imported.ReducedWalkTail) (hH : Imported.HarrisProduct)
    (hHJ : GMS.Imported.HitJointLaw) (hFP : Imported.FirstPassageBridgePrefix)
    (hBlu : Imported.Blumenthal01Fin4) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) : fvd_GapBound p :=
  fvd_rw_gap hSC hLC hT hH (fvm_gapPos hLC hHJ hFP hBlu) hp0 hp

theorem fvd_shield_regularize' (hSC : GMS.Imported.SheffieldCoupling)
    (hLC : GMS.Imported.LevelCross) (hT : Imported.ReducedWalkTail)
    (hH : Imported.HarrisProduct) (hHJ : GMS.Imported.HitJointLaw)
    (hFP : Imported.FirstPassageBridgePrefix) (hBlu : Imported.Blumenthal01Fin4)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {ε₁ ε₂ M : ℝ} (h2 : 0 < ε₂)
    (h12 : ε₂ < ε₁) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : ℕ, ∃ πt : Seq → ℕ,
      fvd_R_IsRegularized p a ⌈ε₁ * L⌉₊ ε₂ L C M πt :=
  fvd_shield_regularize hSC hLC hT hH (fvm_gapPos hLC hHJ hFP hBlu) hp0 hp h2 h12 hM

theorem fvd_shield_inverse' (hSC : GMS.Imported.SheffieldCoupling)
    (hLC : GMS.Imported.LevelCross) (hT : Imported.ReducedWalkTail)
    (hH : Imported.HarrisProduct) (hHJ : GMS.Imported.HitJointLaw)
    (hFP : Imported.FirstPassageBridgePrefix) (hBlu : Imported.Blumenthal01Fin4)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {ε₁ ε₂ : ℝ} (h2 : 0 < ε₂)
    (h12 : ε₂ < ε₁) {s : ℝ} (hs : 0 < s) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ a : ℕ, ∃ πt : Seq → ℕ,
      (∃ C : ℝ, fvd_R_IsRegularized p a ⌈ε₁ * L⌉₊ ε₂ L C (s + 1) πt) ∧
      ∀ w : List Sym,
        ∫⁻ X, (fvd_R_G a ⌈ε₁ * L⌉₊ w).indicator
            (fun X => ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ s)) X ∂(mu p) ≤
          ENNReal.ofReal Cs * mu p (fvd_R_G a ⌈ε₁ * L⌉₊ w) :=
  fvd_shield_inverse hSC hLC hT hH (fvm_gapPos hLC hHJ hFP hBlu) hp0 hp h2 h12 hs

end FV
