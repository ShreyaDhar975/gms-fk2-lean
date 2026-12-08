import FV.RenewalGapQ

/-!
# The inventory Brownian motion `w` stopped at `τ_a`: measurability and `a ↑ 1`
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {B : Fin 4 → ℝ≥0 → Ω' → ℝ}

lemma fvm_w_eval (hB : ∀ i, IsBrownianReal (B i) P') (p : unitInterval) (t : ℝ) :
    AEMeasurable (fun ω => fvb_w B p ω t) P' := by
  have hm : ∀ i x, AEMeasurable (B i x) P' := fun i x => (hB i).aemeasurable x
  unfold fvb_w ZB Lmap crd
  split_ifs <;> fun_prop

lemma fvm_w_cont (hB : ∀ i, IsBrownianReal (B i) P') (p : unitInterval) :
    ∀ᵐ ω ∂P', Continuous (fvb_w B p ω) := by
  filter_upwards [ae_continuous_ZB B hB p] with ω hω
  unfold fvb_w crd
  exact ((continuous_fst.comp (hω.comp continuous_neg)).neg).prodMk
    ((continuous_snd.comp (hω.comp continuous_neg)).neg)

lemma fvm_aemeas_toPath_w (hB : ∀ i, IsBrownianReal (B i) P') (p : unitInterval) (T : ℝ) :
    AEMeasurable (fun ω => fvb_toPath T (fvb_w B p ω)) P' :=
  fvb_aemeas_toPath P' T _ (fvm_w_cont hB p) (fvm_w_eval hB p)

lemma fvm_toPath_proj {f : ℝ → ℝ × ℝ} (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T) {u : ℝ}
    (hu : u ∈ Icc 0 T) : fvb_toPath T f (projIcc 0 T hT u) = f u := by
  rw [fvb_toPath_apply hf, projIcc_of_mem hT hu]

/-- On paths hitting level `a` by time `T`, the hitting time is the path-space one. -/
lemma fvm_tau_eq_tauP {f : ℝ → ℝ × ℝ} (hf : Continuous f) (a : ℝ) {T : ℝ} (hT : 0 ≤ T) {u0 : ℝ}
    (hu0 : u0 ∈ Icc 0 T) (ha : a ≤ (f u0).1) :
    fvb_tau a f = fvb_tauP a T hT (fvb_toPath T f) := by
  unfold fvb_tau fvb_tauP
  set S1 := {u | 0 ≤ u ∧ a ≤ (f u).1}
  set S2 := {u | 0 ≤ u ∧ a ≤ (fvb_toPath T f (projIcc 0 T hT u)).1}
  have hb1 : BddBelow S1 := ⟨0, fun _ h => h.1⟩
  have hb2 : BddBelow S2 := ⟨0, fun _ h => h.1⟩
  have h1 : u0 ∈ S1 := ⟨hu0.1, ha⟩
  have h2 : u0 ∈ S2 := ⟨hu0.1, by rw [fvm_toPath_proj hf hT hu0]; exact ha⟩
  apply le_antisymm
  · refine le_csInf ⟨u0, h2⟩ fun y hy => ?_
    rcases le_or_gt y T with hyT | hyT
    · exact csInf_le hb1 ⟨hy.1, by rw [← fvm_toPath_proj hf hT ⟨hy.1, hyT⟩]; exact hy.2⟩
    · exact (csInf_le hb1 h1).trans (hu0.2.trans hyT.le)
  · refine le_csInf ⟨u0, h1⟩ fun y hy => ?_
    rcases le_or_gt y T with hyT | hyT
    · exact csInf_le hb2 ⟨hy.1, by rw [fvm_toPath_proj hf hT ⟨hy.1, hyT⟩]; exact hy.2⟩
    · exact (csInf_le hb2 h2).trans (hu0.2.trans hyT.le)

/-- A.s. `w` hits every level `a > 0`. -/
lemma fvm_w_hits (hLC : Imported.LevelCross) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P', ∃ u, 0 ≤ u ∧ a ≤ (fvb_w B p ω u).1 := by
  filter_upwards [fvb_levelCross_a hLC P' B hB hind p ha] with ω h
  obtain ⟨τ, hτ, h1, _⟩ := h
  exact ⟨τ, hτ.le, h1.ge⟩

lemma fvm_tauP_eventually {f : ℝ → ℝ × ℝ} (hf : Continuous f) (a : ℝ) {u0 : ℝ} (hu0 : 0 ≤ u0)
    (ha : a ≤ (f u0).1) : ∀ᶠ n : ℕ in atTop,
      fvb_tauP a n (Nat.cast_nonneg n) (fvb_toPath n f) = fvb_tau a f := by
  filter_upwards [eventually_ge_atTop ⌈u0⌉₊] with n hn
  exact (fvm_tau_eq_tauP hf a _ ⟨hu0, (Nat.le_ceil u0).trans (by exact_mod_cast hn)⟩ ha).symm

lemma fvm_aemeas_tau (hLC : Imported.LevelCross) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) {a : ℝ} (ha : 0 < a) :
    AEMeasurable (fun ω => fvb_tau a (fvb_w B p ω)) P' := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) ω => fvb_tauP a n (Nat.cast_nonneg n) (fvb_toPath n (fvb_w B p ω)))
    (fun n => (fvb_measurable_tauP a _).comp_aemeasurable (fvm_aemeas_toPath_w hB p n)) ?_
  filter_upwards [fvm_w_cont hB p, fvm_w_hits hLC hB hind p ha] with ω hc ⟨u0, hu0, hau⟩
  exact tendsto_const_nhds.congr' (EventuallyEq.symm (fvm_tauP_eventually hc a hu0 hau))

lemma fvm_stopEval_eq {f : ℝ → ℝ × ℝ} (hf : Continuous f) (a : ℝ) {n : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hτ : fvb_tau a f ≤ n) (htau : fvb_tauP a n (Nat.cast_nonneg n) (fvb_toPath n f) =
      fvb_tau a f) :
    fvb_stopEval a n (Nat.cast_nonneg n) t (fvb_toPath n f) = fvb_stop a f t := by
  unfold fvb_stopEval fvb_stop
  rw [htau, fvm_toPath_proj hf _ ⟨le_min ht (fvb_tau_nonneg a f), (min_le_right _ _).trans hτ⟩]

lemma fvm_aemeas_xa (hLC : Imported.LevelCross) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) {a : ℝ} (ha : 0 < a) :
    AEMeasurable (fun ω => (fvb_w B p ω (fvb_tau a (fvb_w B p ω))).2) P' := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) ω => (fvb_stopEval a n (Nat.cast_nonneg n) n
      (fvb_toPath n (fvb_w B p ω))).2)
    (fun n => (measurable_snd.comp (fvb_measurable_stopEval a _ _)).comp_aemeasurable
      (fvm_aemeas_toPath_w hB p n)) ?_
  filter_upwards [fvm_w_cont hB p, fvm_w_hits hLC hB hind p ha] with ω hc ⟨u0, hu0, hau⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fvm_tauP_eventually hc a hu0 hau,
    eventually_ge_atTop ⌈fvb_tau a (fvb_w B p ω)⌉₊] with n hn hn2
  have hτn : fvb_tau a (fvb_w B p ω) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  rw [fvm_stopEval_eq (t := (n : ℝ)) hc a (Nat.cast_nonneg n) hτn hn]
  simp only [fvb_stop, min_eq_right hτn]

lemma fvm_stop_cont {f : ℝ → ℝ × ℝ} (hf : Continuous f) (a : ℝ) : Continuous (fvb_stop a f) :=
  hf.comp (continuous_id.min continuous_const)

lemma fvm_aemeas_stopw (hLC : Imported.LevelCross) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) {a : ℝ} (ha : 0 < a)
    (T : ℝ) : AEMeasurable (fun ω => fvb_toPath T (fvb_stop a (fvb_w B p ω))) P' := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) ω => fvb_toPath T (fun t => fvb_stopEval a n (Nat.cast_nonneg n) t
      (fvb_toPath n (fvb_w B p ω)))) (fun n => ?_) ?_
  · refine fvb_aemeas_toPath P' T _ (Eventually.of_forall fun ω => ?_) fun t =>
      (fvb_measurable_stopEval a _ t).comp_aemeasurable (fvm_aemeas_toPath_w hB p n)
    unfold fvb_stopEval
    exact (fvb_toPath n (fvb_w B p ω)).continuous.comp
      (continuous_projIcc.comp (continuous_id.min continuous_const))
  filter_upwards [fvm_w_cont hB p, fvm_w_hits hLC hB hind p ha] with ω hc ⟨u0, hu0, hau⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fvm_tauP_eventually hc a hu0 hau,
    eventually_ge_atTop ⌈fvb_tau a (fvb_w B p ω)⌉₊] with n hn hn2
  have hτn : fvb_tau a (fvb_w B p ω) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  have hc2 : Continuous fun t => fvb_stopEval a n (Nat.cast_nonneg n) t
      (fvb_toPath n (fvb_w B p ω)) := by
    unfold fvb_stopEval
    exact (fvb_toPath n (fvb_w B p ω)).continuous.comp
      (continuous_projIcc.comp (continuous_id.min continuous_const))
  ext t <;>
  · rw [fvb_toPath_apply hc2, fvb_toPath_apply (fvm_stop_cont hc a),
      fvm_stopEval_eq hc a t.2.1 hτn hn]

/-- If `f` first reaches `1` at `τ₀` (and stays `< 1` before), then `fvb_tau 1 f = τ₀`. -/
lemma fvm_tau_one_eq {f : ℝ → ℝ × ℝ} (hf : Continuous f) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (h1 : (f τ0).1 = 1) (hb : ∀ u, 0 ≤ u → u < τ0 → (f u).1 < 1) : fvb_tau 1 f = τ0 := by
  apply le_antisymm (fvb_tau_le hτ0.le h1.ge)
  by_contra hc; push_neg at hc
  have := fvb_tau_mem hf hτ0.le h1.ge
  linarith [hb _ (fvb_tau_nonneg 1 f) hc]

/-- Pathwise: if `f` stays `< 1` on `[0,τ₀)` and `(f τ₀).1 = 1`, then `τ_a → τ₀` as `a ↑ 1`. -/
lemma fvm_tau_tendsto {f : ℝ → ℝ × ℝ} (hc : Continuous f) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hfs : (f τ0).1 = 1) (hU : ∀ u, 0 ≤ u → u < τ0 → (f u).1 < 1) :
    Tendsto (fun a => fvb_tau a f) (𝓝[<] 1) (𝓝 τ0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun a => lt_of_lt_of_le hb0 (fvb_tau_nonneg a f)
    · obtain ⟨u1, hu1, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).exists_isMaxOn
        ⟨0, le_rfl, hb0⟩ (continuous_fst.comp hc).continuousOn
      have hlt : (f u1).1 < 1 := hU u1 hu1.1 (lt_of_le_of_lt hu1.2 hb)
      filter_upwards [Ioo_mem_nhdsLT hlt] with a ha
      by_contra hcon; push_neg at hcon
      have hm := fvb_tau_mem hc hτ0.le (show a ≤ (f τ0).1 by rw [hfs]; exact ha.2.le)
      have h0 := fvb_tau_nonneg a f
      have := hmax (show fvb_tau a f ∈ Icc 0 b from ⟨h0, hcon⟩)
      change (f (fvb_tau a f)).1 ≤ (f u1).1 at this
      linarith [ha.1]
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact lt_of_le_of_lt (fvb_tau_le hτ0.le (by rw [hfs]; exact le_of_lt ha)) hb

lemma fvm_stop_tendsto {f : ℝ → ℝ × ℝ} (hc : Continuous f) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hfs : (f τ0).1 = 1) (hU : ∀ u, 0 ≤ u → u < τ0 → (f u).1 < 1) (T : ℝ) :
    Tendsto (fun a => fvb_toPath T (fvb_stop a f)) (𝓝[<] 1)
      (𝓝 (fvb_toPath T (fvb_stop 1 f))) := by
  have hτ := fvm_tau_tendsto hc hτ0 hfs hU
  let Φ : C(ℝ × Icc (0:ℝ) T, ℝ × ℝ) :=
    ⟨fun x => f (min (x.2 : ℝ) x.1), hc.comp (by fun_prop)⟩
  have hΦ : ∀ a, Φ.curry (fvb_tau a f) = fvb_toPath T (fvb_stop a f) := by
    intro a; ext t <;>
    · rw [fvb_toPath_apply (fvm_stop_cont hc a)]; rfl
  have h2 := (Φ.curry.continuous.tendsto τ0).comp hτ
  rw [← fvm_tau_one_eq hc hτ0 hfs hU, hΦ] at h2
  exact h2.congr fun a => by simp only [Function.comp_apply, hΦ]

/-- `E[F(w stopped at τ_a)] → E[F(w stopped at τ)]` as `a ↑ 1`. -/
theorem fvm_w_stop_conv (hLC : Imported.LevelCross) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) {T : ℝ}
    (F : fvb_Path T →ᵇ ℝ) :
    Tendsto (fun a => ∫ ω, F (fvb_toPath T (fvb_stop a (fvb_w B p ω))) ∂P') (𝓝[<] 1)
      (𝓝 (∫ ω, F (fvb_toPath T (fvb_stop 1 (fvb_w B p ω))) ∂P')) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact (F.continuous.measurable.comp_aemeasurable
      (fvm_aemeas_stopw hLC hB hind p ha.1 T)).aestronglyMeasurable
  · exact Eventually.of_forall fun a => Eventually.of_forall fun ω => F.norm_coe_le_norm _
  · filter_upwards [fvm_w_cont hB p, fvb_levelCross_a hLC P' B hB hind p one_pos] with ω hc h
    obtain ⟨τ0, hτ0, h1, hb, _⟩ := h
    exact (F.continuous.tendsto _).comp (fvm_stop_tendsto hc hτ0 h1 hb T)

end FV
