import FV.BrownianIdentKernel

/-!
# FV §2, Proposition `prop:bi-identification`: identification by interior bridges

Finite-dimensional form, in polar coordinates on the wedge `W` (as in `FV/BrownianBridge.lean`;
area measure `r dr dθ`, implemented by the weight `p.1` and `fva2e_polar ω`).

* `fva2i_tv_one_times`, `fva2i_tv_two_times`: the final assertion of Lemma
  `lem:bi-corner-bridge` in total variation — the bridge densities converge in `L¹` to the
  excursion density when the endpoints tend to the vertex **and** the bridge start/end times
  tend to `0` and `T` (`j = 1, 2`). (Scheffé + `fva2b_bridge_tendsto_times`; nonnegativity and
  mass one of the bridge densities now *derived* from the premise `Imported.WedgeKernelCK`.)
* `fva2i_ident_core`: the abstract bounded-convergence argument of the proof.
* `fva2i_identification_one`, `fva2i_identification_two`: **Proposition
  `prop:bi-identification`** at one and two interior times: under the rational interior bridge
  condition, the law of `Z(t)` (resp. `(Z(t₂), Z(t₁))`) has the excursion density
  `eq:bi-excursion-density`.

Deviations from the paper's formulation (documented):
* fdd-level statement: we identify the one- and two-dimensional distributions (as integrals of
  bounded measurable test functions), not the law on path space (the last sentence of the
  paper's proof, "continuity determines the law on path space", is not formalized).
* the process takes values in polar coordinates `(r, θ)`; the hypotheses "a.s. continuous paths
  with `Z(0) = Z(T) = 0`" are used only through their consequence `|Z(s)| → 0` as `s ↓ 0` and
  as `s ↑ T` (hypotheses `h0`, `hT` on the radial coordinate), which is all the proof uses.
* the bridge condition (`fva2i_BridgeCond1/2`) is the defining identity of the conditional
  law given `(Z(s), Z(u))` for rational `s < u`, tested against bounded measurable `f`, `g`.
No `sorry`, no axioms; one premise `Imported.WedgeKernelCK` (see `FV/BrownianIdentKernel.lean`).
-/

open Real MeasureTheory Set Filter Topology
noncomputable section
namespace FV

/-! ### Total variation with variable bridge times -/

/-- Parameters `w = ((x, y), (a, b))`: endpoints tend to the vertex, start `a → 0`, end `b → T`. -/
abbrev fva2i_L (ω T : ℝ) : Filter (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :=
  fva2b_vfilter ω ×ˢ (𝓝 0 ×ˢ 𝓝 T)

instance fva2i_L_cg (ω T : ℝ) : (fva2i_L ω T).IsCountablyGenerated := by
  unfold fva2i_L; infer_instance

lemma fva2i_L_neBot (ω T : ℝ) (hω : 0 < ω) : (fva2i_L ω T).NeBot := by
  have := fva2b_vfilter_neBot ω hω
  unfold fva2i_L; infer_instance

/-- Good parameters for observation times in `[t₁, t₂]`: endpoints in `W`, `a < t₁`, `t₂ < b`. -/
def fva2i_G (ω t₁ t₂ : ℝ) : Set (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :=
  {w | w.1.1 ∈ fva2i_W ω ∧ w.1.2 ∈ fva2i_W ω ∧ w.2.1 < t₁ ∧ t₂ < w.2.2}

lemma fva2i_G_mem (ω T t₁ t₂ : ℝ) (h0 : 0 < t₁) (hT : t₂ < T) :
    fva2i_G ω t₁ t₂ ∈ fva2i_L ω T := by
  have h1 : ∀ᶠ w in fva2i_L ω T, w.1.1 ∈ fva2i_W ω ∧ w.1.2 ∈ fva2i_W ω :=
    tendsto_fst.eventually ((fva2b_vfilter_pos ω).mono fun xy h =>
      (⟨⟨h.1, h.2.2.1⟩, ⟨h.2.1, h.2.2.2⟩⟩ : xy.1 ∈ fva2i_W ω ∧ xy.2 ∈ fva2i_W ω))
  have h2 : ∀ᶠ w in fva2i_L ω T, w.2.1 < t₁ :=
    (tendsto_fst.comp tendsto_snd).eventually (gt_mem_nhds h0)
  have h3 : ∀ᶠ w in fva2i_L ω T, t₂ < w.2.2 :=
    (tendsto_snd.comp tendsto_snd).eventually (lt_mem_nhds hT)
  filter_upwards [h1, h2, h3] with w a b c using ⟨a.1, a.2, b, c⟩

/-- **Lemma `lem:bi-corner-bridge`, final assertion, `j = 1`, in total variation**: as
`x, y → 0` in `W`, `a → 0`, `b → T`, the bridge density `q_{t-a}(x,·) q_{b-t}(·,y)/q_{b-a}(x,y)`
converges in `L¹(W, dz)` to the excursion density. -/
theorem fva2i_tv_one_times (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T t : ℝ) (ht : 0 < t) (htT : t < T) :
    Tendsto (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      ∫ p, |fva2i_br1 ω w.2.1 w.2.2 t w.1.1 w.1.2 p * p.1 - fva2e_exc1 ω T t p.1 p.2 * p.1|
        ∂(fva2e_polar ω)) (fva2i_L ω T) (𝓝 0) := by
  have hm : ∀ᶠ w in fva2i_L ω T,
      (∀ᵐ p ∂(fva2e_polar ω), 0 ≤ fva2i_br1 ω w.2.1 w.2.2 t w.1.1 w.1.2 p * p.1) ∧
      Integrable (fun p => fva2i_br1 ω w.2.1 w.2.2 t w.1.1 w.1.2 p * p.1) (fva2e_polar ω) ∧
      ∫ p, fva2i_br1 ω w.2.1 w.2.2 t w.1.1 w.1.2 p * p.1 ∂(fva2e_polar ω) = 1 :=
    Filter.mem_of_superset (fva2i_G_mem ω T t t ht htT) fun w hw =>
      fva2i_br1_mass hCK ω hω1 hω2 _ _ t hw.2.2.1 hw.2.2.2 _ _ hw.1 hw.2.1
  refine fva2b_scheffe (hm.mono fun w h => h.2.1) (hm.mono fun w h => h.1)
    (hm.mono fun w h => by rw [h.2.2, fva2e_exc1_norm ω hω1 hω2 T t ht htT])
    (fva2b_exc1_integrable ω hω1 hω2 T t ht htT) ?_
  filter_upwards [fva2e_polar_ae ω] with p hp
  have h := fva2b_bridge_tendsto_times ω hω1 hω2 T (fun _ : Fin 1 => t) (fun _ => p) ht le_rfl
    htT ⟨hp.1, hp.2⟩ ⟨hp.1, hp.2⟩
  rw [fva2b_exc_one] at h
  have h' := h.mul_const p.1
  simpa [fva2i_br1, fva2b_mid] using h'

/-- **Lemma `lem:bi-corner-bridge`, final assertion, `j = 2`, in total variation** (densities on
`v = (z₂, z₁) ∈ W × W` with area weights, as in `fva2b_tv_two`). -/
theorem fva2i_tv_two_times (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (h12 : t₁ < t₂) (h2T : t₂ < T) :
    Integrable (fva2b_exc2w ω T t₁ t₂) (fva2b_polar2 ω) ∧ Tendsto (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      ∫ v, |fva2i_br2w ω w.2.1 w.2.2 t₁ t₂ w.1.1 w.1.2 v - fva2b_exc2w ω T t₁ t₂ v|
        ∂(fva2b_polar2 ω)) (fva2i_L ω T) (𝓝 0) := by
  obtain ⟨hω0, -, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have := fva2i_L_neBot ω T hω0
  have hm : ∀ᶠ w in fva2i_L ω T,
      (∀ᵐ v ∂(fva2b_polar2 ω), 0 ≤ fva2i_br2w ω w.2.1 w.2.2 t₁ t₂ w.1.1 w.1.2 v) ∧
      Integrable (fva2i_br2w ω w.2.1 w.2.2 t₁ t₂ w.1.1 w.1.2) (fva2b_polar2 ω) ∧
      ∫ v, fva2i_br2w ω w.2.1 w.2.2 t₁ t₂ w.1.1 w.1.2 v ∂(fva2b_polar2 ω) = 1 :=
    Filter.mem_of_superset (fva2i_G_mem ω T t₁ t₂ ht₁ h2T) fun w hw =>
      fva2i_br2w_mass hCK ω hω1 hω2 _ _ t₁ t₂ hw.2.2.1 h12 hw.2.2.2 _ _ hw.1 hw.2.1
  have hlim : ∀ᵐ v ∂(fva2b_polar2 ω), Tendsto (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      fva2i_br2w ω w.2.1 w.2.2 t₁ t₂ w.1.1 w.1.2 v) (fva2i_L ω T)
      (𝓝 (fva2b_exc2w ω T t₁ t₂ v)) := by
    filter_upwards [fva2b_polar2_ae ω] with v hv
    have h := fva2b_bridge_tendsto_times ω hω1 hω2 T ![t₁, t₂] ![v.2, v.1] (by simpa using ht₁)
      (by simpa using h12.le) (by simpa using h2T) (by simpa using hv.2) (by simpa using hv.1)
    have h' := h.mul_const (v.2.1 * v.1.1)
    unfold fva2b_exc2w
    refine h'.congr fun w => ?_
    simp [fva2i_br2w, fva2b_mid]
  obtain ⟨hmeas, h0⟩ := fva2b_lim_aesm_nonneg (l := fva2i_L ω T)
    (hm.mono fun w h => ⟨h.2.1.aestronglyMeasurable, h.1⟩) hlim
  obtain ⟨hfi, hf1⟩ := fva2b_exc2_norm ω hω1 hω2 T t₁ t₂ ht₁ h12 h2T hmeas h0
  exact ⟨hfi, fva2b_scheffe (hm.mono fun w h => h.2.1) (hm.mono fun w h => h.1)
    (hm.mono fun w h => by rw [h.2.2, hf1]) hfi hlim⟩

/-! ### The bounded-convergence argument -/

/-- **Abstract core of the proof of `prop:bi-identification`.** Observation `X` with values in
`(α, ν)`; parameters `w ∈ Q` (endpoints and bridge times), kernel densities `D w` w.r.t. `ν`,
a probability density for `w ∈ G`; `D w → e` in `L¹(ν)` along `L`. If a.s. the random
parameters `w k` lie in `G` and tend to `L`, and `E f(X) = E ∫ f D(w k)` for all `k`, then
`E f(X) = ∫ f e dν`. -/
theorem fva2i_ident_core {Ω α Q : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace Q] (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure α) [SFinite ν]
    {L : Filter Q} (D : Q → α → ℝ) (hD : Measurable (Function.uncurry D)) (e : α → ℝ)
    (he : Integrable e ν) (G : Set Q)
    (hG : ∀ w ∈ G, (∀ᵐ a ∂ν, 0 ≤ D w a) ∧ Integrable (D w) ν ∧ ∫ a, D w a ∂ν = 1)
    (hTV : Tendsto (fun w => ∫ a, |D w a - e a| ∂ν) L (𝓝 0))
    (X : Ω → α) (w : ℕ → Ω → Q) (hw : ∀ k, Measurable (w k))
    (hwG : ∀ k, ∀ᵐ o ∂P, w k o ∈ G) (hwL : ∀ᵐ o ∂P, Tendsto (fun k => w k o) atTop L)
    (f : α → ℝ) (hf : Measurable f) (hfC : ∃ C, ∀ a, |f a| ≤ C)
    (hcond : ∀ k, ∫ o, f (X o) ∂P = ∫ o, (∫ a, f a * D (w k o) a ∂ν) ∂P) :
    ∫ o, f (X o) ∂P = ∫ a, f a * e a ∂ν := by
  obtain ⟨C, hC⟩ := hfC
  set Φ : Q → ℝ := fun w => ∫ a, f a * D w a ∂ν with hΦ
  set c := ∫ a, f a * e a ∂ν
  have hΦm : StronglyMeasurable Φ := by
    have : StronglyMeasurable (fun q : Q × α => f q.2 * D q.1 q.2) :=
      ((hf.comp measurable_snd).mul hD).stronglyMeasurable
    exact this.integral_prod_right'
  have hfm : AEStronglyMeasurable f ν := hf.aestronglyMeasurable
  have hb : ∀ᵐ a ∂ν, ‖f a‖ ≤ C := ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hC a
  have hbd : ∀ w ∈ G, ‖Φ w‖ ≤ C := by
    intro w hw
    obtain ⟨h0, hi, h1⟩ := hG w hw
    have : ‖Φ w‖ ≤ ∫ a, C * D w a ∂ν :=
      norm_integral_le_of_norm_le (hi.const_mul C) (h0.mono fun a ha => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_right (hC a) ha)
    rwa [integral_const_mul, h1, mul_one] at this
  have hdiff : ∀ w ∈ G, ‖Φ w - c‖ ≤ C * ∫ a, |D w a - e a| ∂ν := by
    intro w hw
    obtain ⟨h0, hi, h1⟩ := hG w hw
    have i1 : Integrable (fun a => f a * D w a) ν := hi.bdd_mul hfm hb
    have i2 : Integrable (fun a => f a * e a) ν := he.bdd_mul hfm hb
    have i3 : Integrable (fun a => C * |D w a - e a|) ν := ((hi.sub he).abs).const_mul C
    rw [hΦ, ← integral_sub i1 i2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le i3 (ae_of_all _ fun a => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC a) (abs_nonneg _)
  have hallG : ∀ᵐ o ∂P, ∀ k, w k o ∈ G := ae_all_iff.2 hwG
  have hlim : ∀ᵐ o ∂P, Tendsto (fun k => Φ (w k o)) atTop (𝓝 c) := by
    filter_upwards [hallG, hwL] with o hG' hL'
    have h := (hTV.comp hL').const_mul C
    rw [mul_zero] at h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => hdiff _ (hG' k)) h
  have hDCT := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k o => Φ (w k o)) (f := fun _ => c) (fun _ => C)
    (fun k => (hΦm.comp_measurable (hw k)).aestronglyMeasurable) (integrable_const C)
    (fun k => (hwG k).mono fun o ho => hbd _ ho) hlim
  simp only [integral_const, probReal_univ, one_smul] at hDCT
  exact tendsto_nhds_unique tendsto_const_nhds (hDCT.congr fun k => (hcond k).symm)

/-! ### Rational times approaching `0` and `T` -/

lemma fva2i_seq_lo (t : ℝ) (ht : 0 < t) :
    ∃ s : ℕ → ℚ, (∀ k, 0 < (s k : ℝ) ∧ (s k : ℝ) < t) ∧
      Tendsto (fun k => (s k : ℝ)) atTop (𝓝[>] 0) := by
  have : ∀ k : ℕ, ∃ q : ℚ, (0:ℝ) < q ∧ (q:ℝ) < min t (1 / ((k:ℝ) + 1)) := fun k =>
    exists_rat_btwn (lt_min ht (by positivity))
  choose s hs using this
  refine ⟨s, fun k => ⟨(hs k).1, (hs k).2.trans_le (min_le_left _ _)⟩, ?_⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hs k).1⟩
  exact squeeze_zero (fun k => (hs k).1.le) (fun k => ((hs k).2.trans_le (min_le_right _ _)).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma fva2i_seq_hi (t T : ℝ) (htT : t < T) :
    ∃ u : ℕ → ℚ, (∀ k, t < (u k : ℝ) ∧ (u k : ℝ) < T) ∧
      Tendsto (fun k => (u k : ℝ)) atTop (𝓝[<] T) := by
  have : ∀ k : ℕ, ∃ q : ℚ, max t (T - 1 / ((k:ℝ) + 1)) < q ∧ (q:ℝ) < T := fun k =>
    exists_rat_btwn (max_lt htT (by have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
                                    linarith))
  choose u hu using this
  refine ⟨u, fun k => ⟨(le_max_left _ _).trans_lt (hu k).1, (hu k).2⟩, ?_⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hu k).2⟩
  have hlo : Tendsto (fun k : ℕ => T - 1 / ((k:ℝ) + 1)) atTop (𝓝 T) := by
    simpa using (tendsto_const_nhds (x := T)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun k => ((le_max_right _ _).trans_lt (hu k).1).le) (fun k => (hu k).2.le)

/-- The random bridge parameters `((Z(s_k), Z(u_k)), (s_k, u_k))`. -/
def fva2i_wseq {Ω : Type*} (Z : ℝ → Ω → ℝ × ℝ) (s u : ℕ → ℚ) (k : ℕ) (o : Ω) :
    ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) :=
  ((Z (s k) o, Z (u k) o), ((s k : ℝ), (u k : ℝ)))

lemma fva2i_wseq_measurable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ → Ω → ℝ × ℝ}
    (hZ : ∀ t, Measurable (Z t)) (s u : ℕ → ℚ) (k : ℕ) : Measurable (fva2i_wseq Z s u k) :=
  ((hZ _).prodMk (hZ _)).prodMk measurable_const

/-- Choice of rational `s_k ↓ 0`, `u_k ↑ T` with `s_k < t₁ ≤ t₂ < u_k`; a.s. the random bridge
parameters lie in the good set and tend to the vertex filter (by `Z(s) ∈ W` a.s. and the
radial limits at `0` and `T`). -/
lemma fva2i_seq_setup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ω T t₁ t₂ : ℝ)
    (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) (h2T : t₂ < T) (Z : ℝ → Ω → ℝ × ℝ)
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0)) :
    ∃ s u : ℕ → ℚ, (∀ k, 0 < (s k : ℝ) ∧ (s k : ℝ) < t₁) ∧ (∀ k, t₂ < (u k : ℝ) ∧ (u k : ℝ) < T) ∧
      (∀ k, ∀ᵐ o ∂P, fva2i_wseq Z s u k o ∈ fva2i_G ω t₁ t₂) ∧
      (∀ᵐ o ∂P, Tendsto (fun k => fva2i_wseq Z s u k o) atTop (fva2i_L ω T)) := by
  obtain ⟨s, hs, hsl⟩ := fva2i_seq_lo t₁ ht₁
  obtain ⟨u, hu, hul⟩ := fva2i_seq_hi t₂ T h2T
  have hsW : ∀ k, ∀ᵐ o ∂P, Z (s k) o ∈ fva2i_W ω := fun k =>
    hW _ ⟨(hs k).1, by linarith [(hs k).2]⟩
  have huW : ∀ k, ∀ᵐ o ∂P, Z (u k) o ∈ fva2i_W ω := fun k =>
    hW _ ⟨by linarith [(hu k).1], (hu k).2⟩
  refine ⟨s, u, hs, hu, fun k => ?_, ?_⟩
  · filter_upwards [hsW k, huW k] with o h1 h2
    exact ⟨h1, h2, (hs k).2, (hu k).1⟩
  · filter_upwards [ae_all_iff.2 hsW, ae_all_iff.2 huW, h0, hT] with o h1 h2 h3 h4
    have hsz : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 0) := tendsto_nhdsWithin_iff.1 hsl |>.1
    have huz : Tendsto (fun k => (u k : ℝ)) atTop (𝓝 T) := tendsto_nhdsWithin_iff.1 hul |>.1
    have hx : Tendsto (fun k => Z (s k) o) atTop ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Ioo 0 ω)) := by
      have A : Tendsto (fun k => (Z (s k) o).1) atTop (𝓝[>] (0:ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨h3.comp hsl, Eventually.of_forall fun k => (h1 k).1⟩
      have B : Tendsto (fun k => (Z (s k) o).2) atTop (𝓟 (Ioo 0 ω)) :=
        tendsto_principal.2 (Eventually.of_forall fun k => (h1 k).2)
      exact A.prodMk B
    have hy : Tendsto (fun k => Z (u k) o) atTop ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Ioo 0 ω)) := by
      have A : Tendsto (fun k => (Z (u k) o).1) atTop (𝓝[>] (0:ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨h4.comp hul, Eventually.of_forall fun k => (h2 k).1⟩
      have B : Tendsto (fun k => (Z (u k) o).2) atTop (𝓟 (Ioo 0 ω)) :=
        tendsto_principal.2 (Eventually.of_forall fun k => (h2 k).2)
      exact A.prodMk B
    exact (hx.prodMk hy).prodMk (hsz.prodMk huz)

/-! ### Proposition `prop:bi-identification`, one interior time -/

/-- The **interior bridge condition at one time** (rational `0 < s < u < T`): for bounded
measurable `f`, `g`,
`E[f(Z t) g(Z s, Z u)] = E[(∫_W f(z) q_{t-s}(Z s,z) q_{u-t}(z,Z u)/q_{u-s}(Z s,Z u) dz) g(Z s, Z u)]`,
i.e. the conditional law of `Z(t)` given `(Z(s), Z(u))` is the killed-bridge marginal
`eq:bi-bridge-density` (time interval translated). -/
def fva2i_BridgeCond1 {Ω : Type*} [MeasurableSpace Ω] (ω T : ℝ) (P : Measure Ω)
    (Z : ℝ → Ω → ℝ × ℝ) : Prop :=
  ∀ s u : ℚ, 0 < (s : ℝ) → (u : ℝ) < T → ∀ t : ℝ, (s : ℝ) < t → t < u →
    ∀ f : ℝ × ℝ → ℝ, Measurable f → (∃ C, ∀ z, |f z| ≤ C) →
    ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable g → (∃ C, ∀ z, |g z| ≤ C) →
      ∫ o, f (Z t o) * g (Z s o, Z u o) ∂P =
        ∫ o, (∫ p, f p * (fva2i_br1 ω s u t (Z s o) (Z u o) p * p.1) ∂(fva2e_polar ω)) *
          g (Z s o, Z u o) ∂P

/-- **Proposition `prop:bi-identification`, one interior time, for a single test function.**
If `E f(Z t) = E ∫ f(z) bridge_{s,u}(Z s, Z u; t, z) dz` for all rational `0 < s < t < u < T`
(the bridge condition with `g ≡ 1`, for this `f`), then `E f(Z t) = ∫_W f e_t`. -/
theorem fva2i_ident_one_gen (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0)) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hfC : ∃ C, ∀ z, |f z| ≤ C)
    (hcond : ∀ s u : ℚ, 0 < (s : ℝ) → (u : ℝ) < T → (s : ℝ) < t → t < u →
      ∫ o, f (Z t o) ∂P =
        ∫ o, (∫ p, f p * (fva2i_br1 ω s u t (Z s o) (Z u o) p * p.1) ∂(fva2e_polar ω)) ∂P) :
    ∫ o, f (Z t o) ∂P = ∫ p, f p * (fva2e_exc1 ω T t p.1 p.2 * p.1) ∂(fva2e_polar ω) := by
  obtain ⟨s, u, hs, hu, hwG, hwL⟩ :=
    fva2i_seq_setup P ω T t t ht.1 le_rfl ht.2 Z hW h0 hT
  set D : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ × ℝ → ℝ :=
    fun w p => fva2i_br1 ω w.2.1 w.2.2 t w.1.1 w.1.2 p * p.1 with hDdef
  have hD : Measurable (Function.uncurry D) := fva2i_br1_measurable ω t
  set e : ℝ × ℝ → ℝ := fun p => fva2e_exc1 ω T t p.1 p.2 * p.1 with he
  have hTV : Tendsto (fun w => ∫ a, |D w a - e a| ∂(fva2e_polar ω)) (fva2i_L ω T) (𝓝 0) :=
    fva2i_tv_one_times hCK ω hω1 hω2 T t ht.1 ht.2
  have hG : ∀ w ∈ fva2i_G ω t t, (∀ᵐ a ∂(fva2e_polar ω), 0 ≤ D w a) ∧
      Integrable (D w) (fva2e_polar ω) ∧ ∫ a, D w a ∂(fva2e_polar ω) = 1 :=
    fun w hw => fva2i_br1_mass hCK ω hω1 hω2 _ _ t hw.2.2.1 hw.2.2.2 _ _ hw.1 hw.2.1
  have hei : Integrable e (fva2e_polar ω) := fva2b_exc1_integrable ω hω1 hω2 T t ht.1 ht.2
  have key := fva2i_ident_core P (fva2e_polar ω) D hD e hei _ hG hTV (fun o => Z t o)
    (fva2i_wseq Z s u) (fva2i_wseq_measurable hZ s u) hwG hwL f hf hfC
  exact key (fun k => hcond (s k) (u k) (hs k).1 (by linarith [(hu k).2]) (hs k).2 (hu k).1)

/-- **Proposition `prop:bi-identification`, one interior time.** Let `Z` (polar coordinates) be a
process with measurable coordinates, `Z(s) ∈ W` a.s. for each `s ∈ (0,T)`, `|Z(s)| → 0` a.s. as
`s ↓ 0` and as `s ↑ T` (consequence of continuity and `Z(0) = Z(T) = 0`), satisfying the rational
interior bridge condition. Then for every `t ∈ (0,T)` the law of `Z(t)` has the excursion density
`eq:bi-excursion-density`: `E f(Z t) = ∫_W f(z) e_t(z) dz` for all bounded measurable `f`. -/
theorem fva2i_identification_one (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0))
    (hB : fva2i_BridgeCond1 ω T P Z) (t : ℝ) (ht : t ∈ Ioo 0 T)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hfC : ∃ C, ∀ z, |f z| ≤ C) :
    ∫ o, f (Z t o) ∂P = ∫ p, f p * (fva2e_exc1 ω T t p.1 p.2 * p.1) ∂(fva2e_polar ω) := by
  refine fva2i_ident_one_gen hCK ω hω1 hω2 T P Z hZ hW h0 hT t ht f hf hfC
    (fun s u hs hu hst htu => ?_)
  have h := hB s u hs hu t hst htu f hf hfC (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
  simp only [mul_one] at h
  exact h

/-! ### Proposition `prop:bi-identification`, two interior times -/

/-- The **interior bridge condition at two times** `s < t₁ < t₂ < u` (`s, u` rational), with
the pair observed as `(Z t₂, Z t₁)` (ordering convention of `fva2b_bridge2w`). -/
def fva2i_BridgeCond2 {Ω : Type*} [MeasurableSpace Ω] (ω T : ℝ) (P : Measure Ω)
    (Z : ℝ → Ω → ℝ × ℝ) : Prop :=
  ∀ s u : ℚ, 0 < (s : ℝ) → (u : ℝ) < T → ∀ t₁ t₂ : ℝ, (s : ℝ) < t₁ → t₁ < t₂ → t₂ < u →
    ∀ f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable f → (∃ C, ∀ z, |f z| ≤ C) →
    ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Measurable g → (∃ C, ∀ z, |g z| ≤ C) →
      ∫ o, f (Z t₂ o, Z t₁ o) * g (Z s o, Z u o) ∂P =
        ∫ o, (∫ v, f v * fva2i_br2w ω s u t₁ t₂ (Z s o) (Z u o) v ∂(fva2b_polar2 ω)) *
          g (Z s o, Z u o) ∂P

/-- **Proposition `prop:bi-identification`, two interior times**: the joint law of
`(Z(t₂), Z(t₁))` has the two-time excursion density `eq:bi-excursion-density` (w.r.t. area
measure on `W × W`; `fva2b_exc2w` includes the area weights). -/
theorem fva2i_identification_two (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0))
    (hB : fva2i_BridgeCond2 ω T P Z) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (h12 : t₁ < t₂) (h2T : t₂ < T)
    (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hf : Measurable f) (hfC : ∃ C, ∀ z, |f z| ≤ C) :
    ∫ o, f (Z t₂ o, Z t₁ o) ∂P = ∫ v, f v * fva2b_exc2w ω T t₁ t₂ v ∂(fva2b_polar2 ω) := by
  obtain ⟨s, u, hs, hu, hwG, hwL⟩ :=
    fva2i_seq_setup P ω T t₁ t₂ ht₁ h12.le h2T Z hW h0 hT
  obtain ⟨he, hTV⟩ := fva2i_tv_two_times hCK ω hω1 hω2 T t₁ t₂ ht₁ h12 h2T
  set D : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun w v => fva2i_br2w ω w.2.1 w.2.2 t₁ t₂ w.1.1 w.1.2 v with hDdef
  have hD : Measurable (Function.uncurry D) := fva2i_br2w_measurable ω t₁ t₂
  have hTV' : Tendsto (fun w => ∫ a, |D w a - fva2b_exc2w ω T t₁ t₂ a| ∂(fva2b_polar2 ω))
      (fva2i_L ω T) (𝓝 0) := hTV
  have hG : ∀ w ∈ fva2i_G ω t₁ t₂, (∀ᵐ a ∂(fva2b_polar2 ω), 0 ≤ D w a) ∧
      Integrable (D w) (fva2b_polar2 ω) ∧ ∫ a, D w a ∂(fva2b_polar2 ω) = 1 :=
    fun w hw => fva2i_br2w_mass hCK ω hω1 hω2 _ _ t₁ t₂ hw.2.2.1 h12 hw.2.2.2 _ _ hw.1 hw.2.1
  have key := fva2i_ident_core P (fva2b_polar2 ω) D hD _ he _ hG hTV'
    (fun o => (Z t₂ o, Z t₁ o)) (fva2i_wseq Z s u) (fva2i_wseq_measurable hZ s u) hwG hwL f hf hfC
  refine key (fun k => ?_)
  have h := hB (s k) (u k) (hs k).1 (by linarith [(hu k).2]) t₁ t₂ (hs k).2 h12 (hu k).1 f hf hfC
    (fun _ => 1) measurable_const ⟨1, fun _ => by norm_num⟩
  simp only [mul_one] at h
  exact h

end FV

