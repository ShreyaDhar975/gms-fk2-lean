import FV.BrownianAS
import FV.BrownianNonReturn
import GMSConeTimes.CLDefs

/-!
# FV §2.4: Lemma `lem:blc-records` (immediate simultaneous records)

For a correlated Brownian motion `Z = (Z₁, Z₂)` (`IsCorrBM P p Z`, `p ∈ (0, 1/2)`):

* `fva2r_records`: a.s. for every `ε > 0` there is `t ∈ (0, ε)` with `Zᵢ(s) > Zᵢ(t)` for
  `0 ≤ s < t` and `Zᵢ(t) < 0`, `i = 1, 2`;
* `fva2r_records_after`: the same after a random time `σ` whose post-`σ` increment process is a
  correlated Brownian motion (the strong Markov property at a finite stopping time);
* `fva2r_records_rev`: on `[0, T]`, a.s. times `a < T` arbitrarily close to `T` with
  `Zᵢ(s) > Zᵢ(a)` for `a < s ≤ T`.

**Route (deviation from the paper).** The paper deduces the weak statement from the discrete model
(GMS I Prop. 1.9 `late_F` and Thm. 1.8 via the Sheffield coupling). We give a purely Brownian proof:
1. (`fva2r_pos`) GMS I's premise `GMS.Imported.ConeTimeExists` (a `π/2`-cone time `t ≥ 2` with cone
   interval `[t−1, t]`) gives a rational `q ∈ (t−1, t−1/2)` such that the increment process after
   `q` (`fva9_isCorrBM_shift`) has a weak cone time in `[1/2, 1]` with cone interval `⊇ [0, t−q]`;
   by countable subadditivity this has positive probability `c` for some fixed `q`.
2. (`fva2r_law`, `fva2r_isCorrBM_sc`) The law of a correlated Brownian motion at rational times is
   determined by `p` (Mathlib's projective-limit uniqueness for pre-Brownian motions plus
   independence), and Brownian scaling preserves `IsCorrBM`; the event is expressed exactly through
   rational times (`fva2r_Krat_iff`, compactness). Hence for every `k` the probability of a weak cone
   time in `[1/(2(k+1)), 1/(k+1)]` with cone interval `⊇ [0,t]` is `c`.
3. The `limsup` of these events is a germ event (`fva2r_germ_local`) of probability `≥ c > 0`, hence
   of probability one by Blumenthal's 0-1 law (`Imported.Blumenthal01`): `fva2r_weak`.
4. Strictness: given such `t` and a smaller such `t₂`, Corollary 8 (`fva2_cone_strict`, on
   `[r, t]`, `0 < r < t₂`) gives `Zᵢ(u) > Zᵢ(t)` on `(0, t)`, and `Zᵢ(t) < Zᵢ(t₂) ≤ Zᵢ(0) = 0`
   (this replaces the paper's "immediate negative oscillation" and two-sided extension).
5. Reversal (`fva2r_isCorrBM_rev`): `R(u) = Z(T−u) − Z(T)` on `[0,T]`, continued by the increments
   after `T`, is a correlated Brownian motion (Gaussian process with covariance `min`, via
   `IsGaussianProcess.isPreBrownianReal_of_covariance`).

**Premises** (used as hypotheses only): `GMS.Imported.ConeTimeExists` (GMS I, existing),
`FV.Imported.Blumenthal01` (new, classical). **Conditional hypothesis** (NOT a premise):
`hDip : fva2_FirstPassageDip` (the unproved step of Lemma 7, entering through Corollary 8; only
the strict forms need it, `fva2r_weak` does not).
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## Laws of Brownian motions sampled at countably many times -/

/-- Finite-dimensional laws of a pre-Brownian motion sampled at the times `c t`. -/
lemma fva2r_fdd {T : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (c : T → ℝ≥0) (I : Finset T) :
    P.map (fun ω => I.restrict (fun t => X (c t) ω)) =
      (BrownianReal.projectiveFamily (I.image c)).map
        (fun (y : (I.image c) → ℝ) (i : I) => y ⟨c i, Finset.mem_image_of_mem c i.2⟩) := by
  have hg : Measurable
      (fun (y : (I.image c) → ℝ) (i : I) => y ⟨c i, Finset.mem_image_of_mem c i.2⟩) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [← (hX.hasLaw (I.image c)).map_eq,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hX.hasLaw (I.image c)).aemeasurable]
  rfl

/-- Two (pre-)Brownian motions, possibly on different spaces, sampled at the countably many times
`c t`, have the same law on the product space. -/
lemma fva2r_map_eq_bm {T : Type*} [Countable T] {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℝ≥0 → Ω → ℝ} {X' : ℝ≥0 → Ω' → ℝ}
    (hX : IsPreBrownianReal X P) (hX' : IsPreBrownianReal X' P') (c : T → ℝ≥0) :
    P.map (fun ω t => X (c t) ω) = P'.map (fun ω t => X' (c t) ω) := by
  have hA : AEMeasurable (fun ω t => X (c t) ω) P :=
    AEMeasurable.of_eval fun t => hX.aemeasurable (c t)
  have hA' : AEMeasurable (fun ω t => X' (c t) ω) P' :=
    AEMeasurable.of_eval fun t => hX'.aemeasurable (c t)
  have h1 := isProjectiveLimit_map (X := fun t ω => X (c t) ω) hA
  have h2 := isProjectiveLimit_map (X := fun t ω => X' (c t) ω) hA'
  have e : (fun I : Finset T => P.map (fun ω => I.restrict (fun t => X (c t) ω))) =
      fun I => P'.map (fun ω => I.restrict (fun t => X' (c t) ω)) := by
    funext I; rw [fva2r_fdd hX, fva2r_fdd hX']
  rw [e] at h1
  exact h1.unique h2

/-! ## The law of a correlated Brownian motion at rational times -/

/-- The path at rational times. -/
def fva2r_rat (w : PathL) : ℚ → ℝ × ℝ := fun q => w q

lemma fva2r_measurable_rat : Measurable fva2r_rat :=
  Measurable.of_eval fun q => (continuous_eval_const (q : ℝ)).measurable

/-- `(y₀, y₁) ↦ Lmap (y₀, y₁)` pointwise. -/
def fva2r_G (y : (ℚ → ℝ) × (ℚ → ℝ)) : ℚ → ℝ × ℝ := fun q => Lmap (y.1 q, y.2 q)

lemma fva2r_measurable_G : Measurable fva2r_G :=
  Measurable.of_eval fun q => continuous_Lmap.measurable.comp
    (((measurable_pi_apply q).comp measurable_fst).prodMk
      ((measurable_pi_apply q).comp measurable_snd))

lemma fva2r_law_aux {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} {Z : Ω → PathL} (B : Fin 4 → ℝ≥0 → Ω → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    (hrep : ∀ᵐ ω ∂P, ∀ t : ℝ, Z ω t =
      Lmap (B 0 (Sheffield.alpha (p : ℝ) * t).toNNReal ω, B 1 t.toNNReal ω))
    {S : Set (ℚ → ℝ × ℝ)} (hS : MeasurableSet S) :
    P (fva2r_rat ∘ Z ⁻¹' S) =
      ((P.map fun ω (q : ℚ) => B 0 ((fun q : ℚ => (Sheffield.alpha (p : ℝ) * q).toNNReal) q) ω).prod
        (P.map fun ω (q : ℚ) => B 1 ((fun q : ℚ => (q : ℝ).toNNReal) q) ω)) (fva2r_G ⁻¹' S) := by
  set c0 : ℚ → ℝ≥0 := fun q => (Sheffield.alpha (p : ℝ) * q).toNNReal
  set c1 : ℚ → ℝ≥0 := fun q => (q : ℝ).toNNReal
  set Y0 : Ω → ℚ → ℝ := fun ω q => B 0 (c0 q) ω
  set Y1 : Ω → ℚ → ℝ := fun ω q => B 1 (c1 q) ω
  have hY0 : AEMeasurable Y0 P := AEMeasurable.of_eval fun q => (hB 0).aemeasurable _
  have hY1 : AEMeasurable Y1 P := AEMeasurable.of_eval fun q => (hB 1).aemeasurable _
  have hI : IndepFun Y0 Y1 P :=
    (hind.indepFun (show (0 : Fin 4) ≠ 1 by decide)).comp
      (φ := fun g : ℝ≥0 → ℝ => fun q => g (c0 q)) (ψ := fun g : ℝ≥0 → ℝ => fun q => g (c1 q))
      (Measurable.of_eval fun q => measurable_pi_apply _)
      (Measurable.of_eval fun q => measurable_pi_apply _)
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hY0 hY1).1 hI,
    Measure.map_apply_of_aemeasurable (hY0.prodMk hY1) (fva2r_measurable_G hS)]
  apply measure_congr
  filter_upwards [hrep] with ω h
  change (fva2r_rat (Z ω) ∈ S) ↔ (fva2r_G (Y0 ω, Y1 ω) ∈ S)
  have : fva2r_rat (Z ω) = fva2r_G (Y0 ω, Y1 ω) := by
    funext q
    simp only [fva2r_rat, fva2r_G, h, Y0, Y1, c0, c1]
  rw [this]

/-- **The law of a correlated Brownian motion at rational times is determined by `p`.** -/
lemma fva2r_law {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {p : unitInterval}
    {Z : Ω → PathL} {Z' : Ω' → PathL} (hZ : IsCorrBM P p Z) (hZ' : IsCorrBM P' p Z')
    {S : Set (ℚ → ℝ × ℝ)} (hS : MeasurableSet S) :
    P (fva2r_rat ∘ Z ⁻¹' S) = P' (fva2r_rat ∘ Z' ⁻¹' S) := by
  obtain ⟨hm, B, hB, hind, hrep⟩ := hZ
  obtain ⟨hm', B', hB', hind', hrep'⟩ := hZ'
  rw [fva2r_law_aux B hB hind hrep hS, fva2r_law_aux B' hB' hind' hrep' hS,
    fva2r_map_eq_bm (hB 0).toIsPreBrownianReal (hB' 0).toIsPreBrownianReal,
    fva2r_map_eq_bm (hB 1).toIsPreBrownianReal (hB' 1).toIsPreBrownianReal]

/-! ## Brownian scaling -/

/-- The rescaled path `t ↦ H^{-1/2} w(Ht)`. -/
def fva2r_sc (H : ℝ) (w : PathL) : PathL :=
  (√H)⁻¹ • w.comp ⟨fun t => H * t, by fun_prop⟩

@[simp] lemma fva2r_sc_apply (H : ℝ) (w : PathL) (t : ℝ) : fva2r_sc H w t = (√H)⁻¹ • w (H * t) :=
  rfl

lemma fva2r_continuous_sc (H : ℝ) : Continuous (fva2r_sc H) :=
  (ContinuousMap.continuous_precomp (Z := ℝ × ℝ)
    (⟨fun t => H * t, by fun_prop⟩ : C(ℝ, ℝ))).const_smul (√H)⁻¹

/-- **Brownian scaling**: `t ↦ H^{-1/2} Z(Ht)` is again a correlated Brownian motion. -/
lemma fva2r_isCorrBM_sc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}
    {Z : Ω → PathL} (hZ : IsCorrBM P p Z) {H : ℝ} (hH : 0 < H) :
    IsCorrBM P p (fun ω => fva2r_sc H (Z ω)) := by
  obtain ⟨hm, B, hB, hind, hrep⟩ := hZ
  refine ⟨(fva2r_continuous_sc H).measurable.comp hm, Bsc B H, Bsc_bm hB hH, Bsc_indep hind H, ?_⟩
  filter_upwards [hrep] with ω h t
  have hα : 0 ≤ Sheffield.alpha (p : ℝ) := le_max_right _ _
  rw [fva2r_sc_apply, h]
  have e1 : (Sheffield.alpha (p : ℝ) * (H * t)).toNNReal =
      H.toNNReal * (Sheffield.alpha (p : ℝ) * t).toNNReal := by
    rw [← Real.toNNReal_mul hH.le]; ring_nf
  have e2 : (H * t).toNNReal = H.toNNReal * t.toNNReal := Real.toNNReal_mul hH.le
  have e3 : ((H.toNNReal : ℝ)) = H := Real.coe_toNNReal _ hH.le
  simp only [Bsc, e1, e2, e3, Lmap, Prod.smul_mk, smul_eq_mul]
  ext <;> ring

/-! ## Deterministic part: weak cone intervals starting at `0`, through rational times -/

/-- `w` has a weak cone time `t ∈ [a,b]` whose cone interval contains `[0,t]`. -/
def fva2r_K (w : ℝ → ℝ × ℝ) (a b : ℝ) : Prop := ∃ t ∈ Icc a b, ∀ s ∈ Icc 0 t, InCone w t s

/-- The rational-time approximation of `fva2r_K`. -/
def fva2r_Krat (x : ℚ → ℝ × ℝ) (a b : ℚ) : Prop :=
  ∀ j : ℕ, ∃ t : ℚ, a ≤ t ∧ t ≤ b ∧ ∀ s : ℚ, 0 ≤ s → s ≤ t →
    (x t).1 ≤ (x s).1 + 1 / ((j : ℝ) + 1) ∧ (x t).2 ≤ (x s).2 + 1 / ((j : ℝ) + 1)

lemma fva2r_measurableSet_Krat (a b : ℚ) : MeasurableSet {x : ℚ → ℝ × ℝ | fva2r_Krat x a b} := by
  have hc : ∀ (t s : ℚ) (c : ℝ), Measurable fun x : ℚ → ℝ × ℝ =>
      (x t).1 ≤ (x s).1 + c ∧ (x t).2 ≤ (x s).2 + c := fun t s c =>
    (measurableSet_setOfPred.1 (measurableSet_le (measurable_fst.comp (measurable_pi_apply t))
      ((measurable_fst.comp (measurable_pi_apply s)).add_const c))).and
    (measurableSet_setOfPred.1 (measurableSet_le (measurable_snd.comp (measurable_pi_apply t))
      ((measurable_snd.comp (measurable_pi_apply s)).add_const c)))
  exact measurableSet_setOfPred.2 (Measurable.forall fun j => Measurable.exists fun t =>
    measurable_const.and (measurable_const.and (Measurable.forall fun s =>
      measurable_const.imp (measurable_const.imp (hc t s _)))))

lemma fva2r_rat_left {U : Set ℝ} (hU : IsOpen U) {x a : ℝ} (hx : x ∈ U) (hax : a < x) :
    ∃ q : ℚ, a < q ∧ (q : ℝ) < x ∧ (q : ℝ) ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hax (sub_lt_self x hδ))
  refine ⟨q, (le_max_left _ _).trans_lt hq1, hq2, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [le_max_right a (x - δ)]

lemma fva2r_rat_right {U : Set ℝ} (hU : IsOpen U) {x b : ℝ} (hx : x ∈ U) (hxb : x < b) :
    ∃ q : ℚ, x < q ∧ (q : ℝ) < b ∧ (q : ℝ) ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hxb (lt_add_of_pos_right x hδ))
  refine ⟨q, hq1, hq2.trans_le (min_le_left _ _), hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_right b (x + δ)]

lemma fva2r_open_lt (w : PathL) (x : ℝ) (ε : ℝ) :
    IsOpen {y : ℝ | (w y).1 < (w x).1 + ε ∧ (w y).2 < (w x).2 + ε} :=
  (isOpen_lt (continuous_fst.comp w.continuous) continuous_const).inter
    (isOpen_lt (continuous_snd.comp w.continuous) continuous_const)

/-- The rational approximation is exact for continuous paths. -/
lemma fva2r_Krat_iff (w : PathL) (a b : ℚ) :
    fva2r_Krat (fva2r_rat w) a b ↔ fva2r_K w a b := by
  constructor
  · intro h
    choose t hta htb hts using h
    obtain ⟨t0, ht0, φ, hφ, hlim⟩ := (isCompact_Icc (a := (a : ℝ)) (b := b)).tendsto_subseq
      (x := fun j => ((t j : ℚ) : ℝ)) fun j => ⟨by exact_mod_cast hta j, by exact_mod_cast htb j⟩
    refine ⟨t0, ht0, ?_⟩
    have hrat : ∀ s : ℚ, 0 ≤ s → (s : ℝ) < t0 → InCone w t0 s := by
      intro s hs0 hst
      have hev : ∀ᶠ k in atTop, (s : ℝ) < t (φ k) := (hlim.eventually (Ioi_mem_nhds hst))
      have hw : Tendsto (fun k => w (t (φ k))) atTop (𝓝 (w t0)) :=
        (w.continuous.tendsto t0).comp hlim
      have he : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have h1 := ((continuous_fst.tendsto _).comp hw)
      have h2 := ((continuous_snd.tendsto _).comp hw)
      have hc1 : Tendsto (fun k => (w s).1 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ((w s).1 + 0)) :=
        tendsto_const_nhds.add he
      have hc2 : Tendsto (fun k => (w s).2 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ((w s).2 + 0)) :=
        tendsto_const_nhds.add he
      rw [add_zero] at hc1 hc2
      constructor
      · refine le_of_tendsto_of_tendsto h1 hc1 ?_
        filter_upwards [hev] with k hk
        exact (hts (φ k) s hs0 (by exact_mod_cast hk.le)).1
      · refine le_of_tendsto_of_tendsto h2 hc2 ?_
        filter_upwards [hev] with k hk
        exact (hts (φ k) s hs0 (by exact_mod_cast hk.le)).2
    intro s hs
    rcases eq_or_lt_of_le hs.2 with hst | hst
    · rw [hst]; exact ⟨le_rfl, le_rfl⟩
    · have key : ∀ ε > 0, (w t0).1 < (w s).1 + ε ∧ (w t0).2 < (w s).2 + ε := by
        intro ε hε
        obtain ⟨q, hq1, hq2, hq3⟩ := fva2r_rat_right (fva2r_open_lt w s ε)
          (show s ∈ {y : ℝ | (w y).1 < (w s).1 + ε ∧ (w y).2 < (w s).2 + ε} from
            ⟨by linarith, by linarith⟩) hst
        have := hrat q (by exact_mod_cast (hs.1.trans hq1.le)) hq2
        exact ⟨this.1.trans_lt hq3.1, this.2.trans_lt hq3.2⟩
      exact ⟨le_of_forall_pos_lt_add fun ε hε => (key ε hε).1,
        le_of_forall_pos_lt_add fun ε hε => (key ε hε).2⟩
  · rintro ⟨t0, ht0, hc⟩ j
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hfin : ∀ q : ℚ, (a : ℝ) ≤ q → (q : ℝ) ≤ t0 →
        (w q).1 < (w t0).1 + ε ∧ (w q).2 < (w t0).2 + ε →
        ∃ t : ℚ, a ≤ t ∧ t ≤ b ∧ ∀ s : ℚ, 0 ≤ s → s ≤ t →
          (fva2r_rat w t).1 ≤ (fva2r_rat w s).1 + ε ∧
            (fva2r_rat w t).2 ≤ (fva2r_rat w s).2 + ε := by
      intro q hq1 hq2 hq3
      refine ⟨q, by exact_mod_cast hq1, by exact_mod_cast hq2.trans ht0.2, fun s hs0 hsq => ?_⟩
      have := hc s ⟨by exact_mod_cast hs0, (show (s : ℝ) ≤ q by exact_mod_cast hsq).trans hq2⟩
      simp only [fva2r_rat]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rcases eq_or_lt_of_le ht0.1 with h | h
    · exact hfin a le_rfl h.le (by rw [← h]; exact ⟨by linarith, by linarith⟩)
    · obtain ⟨q, hq1, hq2, hq3⟩ := fva2r_rat_left (fva2r_open_lt w t0 ε)
        (show t0 ∈ {y : ℝ | (w y).1 < (w t0).1 + ε ∧ (w y).2 < (w t0).2 + ε} from
          ⟨by linarith, by linarith⟩) h
      exact hfin q hq1.le hq2.le hq3

/-- Scaling of `fva2r_K`. -/
lemma fva2r_K_sc (w : PathL) {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    fva2r_K (fva2r_sc H w) a b ↔ fva2r_K w (H * a) (H * b) := by
  have hc : ∀ t s : ℝ, InCone (fva2r_sc H w) t s ↔ InCone w (H * t) (H * s) := by
    intro t s
    have hk : 0 < (√H)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hH)
    simp only [InCone, fva2r_sc_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_le_mul_iff_right₀ hk]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨H * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, fun s hs => ?_⟩
    have := (hc t (s / H)).1 (h (s / H) ⟨div_nonneg hs.1 hH.le,
      (div_le_iff₀ hH).2 (by linarith [hs.2])⟩)
    rwa [mul_div_cancel₀ _ hH.ne'] at this
  · rintro ⟨t, ht, h⟩
    refine ⟨t / H, ⟨(le_div_iff₀ hH).2 (by linarith [ht.1]),
      (div_le_iff₀ hH).2 (by linarith [ht.2])⟩, fun s hs => (hc _ _).2 ?_⟩
    rw [mul_div_cancel₀ _ hH.ne']
    exact h (H * s) ⟨by nlinarith [hs.1], by
      have := hs.2; rw [le_div_iff₀ hH] at this; linarith⟩

/-- The germ set: rational approximations of weak cone times `t ∈ [1/(2(k+1)), 1/(k+1)]` with
cone interval containing `[0,t]`, for infinitely many `k`. -/
def fva2r_germ : Set (ℚ → ℝ × ℝ) :=
  {x | ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ fva2r_Krat x (1 / (2 * ((k : ℚ) + 1))) (1 / ((k : ℚ) + 1))}

lemma fva2r_measurableSet_germ : MeasurableSet fva2r_germ :=
  measurableSet_setOfPred.2 (Measurable.forall fun _ => Measurable.exists fun _ =>
    measurable_const.and (measurableSet_setOfPred.1 (fva2r_measurableSet_Krat _ _)))

lemma fva2r_Krat_local {x y : ℚ → ℝ × ℝ} {a b : ℚ} (h : ∀ q : ℚ, q ≤ b → x q = y q)
    (hx : fva2r_Krat x a b) : fva2r_Krat y a b := by
  intro j
  obtain ⟨t, h1, h2, h3⟩ := hx j
  refine ⟨t, h1, h2, fun s hs0 hst => ?_⟩
  rw [← h t h2, ← h s (hst.trans h2)]
  exact h3 s hs0 hst

lemma fva2r_germ_local {x y : ℚ → ℝ × ℝ} {ε : ℚ} (hε : 0 < ε) (h : ∀ q : ℚ, q ≤ ε → x q = y q)
    (hx : x ∈ fva2r_germ) : y ∈ fva2r_germ := by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  intro m
  obtain ⟨k, hk, hK⟩ := hx (max m M)
  refine ⟨k, (le_max_left _ _).trans hk, fva2r_Krat_local (fun q hq => h q ?_) hK⟩
  have : (1 : ℚ) / ((k : ℚ) + 1) ≤ 1 / ((M : ℚ) + 1) := by
    gcongr; exact_mod_cast (le_max_right _ _).trans hk
  linarith

/-! ## The premise: Blumenthal's 0-1 law -/

namespace Imported

/-- **Blumenthal's 0-1 law** (classical; Mörters–Peres, *Brownian Motion*, Thm. 2.7;
Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*, Thm. 2.7.17; Revuz–Yor, Ch. III,
Prop. 2.10): the germ σ-algebra `F₀₊ = ⋂_{ε>0} σ(Z(s) : s ≤ ε)` of a (linear image of a)
planar Brownian motion started at `0` is trivial. Stated for the correlated Brownian motion
`Z = Lmap(B₀(α·), B₁)` (`IsCorrBM`, any `p`) and events determined by the values at rational
times: if a measurable `S ⊆ (ℚ → ℝ²)` depends, for every rational `ε > 0`, only on the
coordinates `q ≤ ε`, then `S` is in `σ(Z(q) : q ≤ ε)` for every `ε`, hence `{Z|_ℚ ∈ S} ∈ F₀₊`
(the coordinates `q < 0` are a.s. `0`), so `P(Z|_ℚ ∈ S) ∈ {0, 1}`. -/
def Blumenthal01 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (p : unitInterval)
    (Z : Ω → PathL), IsCorrBM P p Z → ∀ S : Set (ℚ → ℝ × ℝ), MeasurableSet S →
      (∀ ε : ℚ, 0 < ε → ∀ x y : ℚ → ℝ × ℝ, (∀ q : ℚ, q ≤ ε → x q = y q) → x ∈ S → y ∈ S) →
      P (fva2r_rat ∘ Z ⁻¹' S) = 0 ∨ P (fva2r_rat ∘ Z ⁻¹' S) = 1

end Imported

/-! ## Weak simultaneous records -/

/-- From `Imported.ConeTimeExists`: some increment process after a rational time has, with
positive probability, a weak cone time in `[1/2, 1]` whose cone interval contains `[0, t]`. -/
lemma fva2r_pos (CTE : GMS.Imported.ConeTimeExists) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∃ q : ℚ, 0 ≤ q ∧ P {ω | fva2r_K (shiftR q (Z ω)) (1 / 2) 1} ≠ 0 := by
  obtain ⟨hm, B, hB, hind, hrep⟩ := hZ
  have hae : ∀ᵐ ω ∂P, ∃ q : ℚ, 0 ≤ q ∧ fva2r_K (shiftR q (Z ω)) (1 / 2) 1 := by
    filter_upwards [CTE P B hB hind p hp0 hp1 2 1 one_pos, hrep] with ω hne h
    obtain ⟨t, ht2, hc⟩ := hne
    have hZB : ∀ s : ℝ, 0 ≤ s → GMS.PS.ZB B p ω s = Z ω s := by
      intro s hs; rw [h s]; simp only [GMS.PS.ZB, hs, ite_true]
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - 1 < t - 1 / 2 by linarith)
    refine ⟨q, by exact_mod_cast (show (0 : ℝ) ≤ q by linarith), t - q,
      ⟨by linarith, by linarith⟩, fun s hs => ?_⟩
    have hcs := hc (q + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [InCone] at hcs ⊢
    rw [hZB _ (by linarith), hZB _ (by linarith [hs.1])] at hcs
    simp only [shiftR_apply, max_eq_left hs.1, max_eq_left (show (0 : ℝ) ≤ t - q by linarith),
      add_sub_cancel, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right]
    exact hcs
  by_contra hcon
  push Not at hcon
  have hnull : P (⋃ q : ℚ, {ω | 0 ≤ q ∧ fva2r_K (shiftR q (Z ω)) (1 / 2) 1}) = 0 := by
    refine measure_iUnion_null fun q => ?_
    by_cases hq : 0 ≤ q
    · refine measure_mono_null (fun ω hω => hω.2) (hcon q hq)
    · simp [hq]
  have : ∀ᵐ ω ∂P, False := by
    filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hnull] with ω h1 h2
    exact h2 (mem_iUnion.2 h1)
  simpa using (ae_iff.1 this)

/-- **Weak simultaneous records at arbitrarily small times** (conditional on the premises
`ConeTimeExists` of GMS I and Blumenthal's 0-1 law): a.s. for every `ε > 0` there is
`t ∈ (0, ε]` with `Z(s) ≥ Z(t)` coordinatewise for `0 ≤ s ≤ t`. -/
theorem fva2r_weak (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ t ∈ Ioc 0 ε, ∀ s ∈ Icc 0 t, InCone (Z ω) t s := by
  obtain ⟨q, hq, hpos⟩ := fva2r_pos CTE hp0 hp1 hZ
  have hZq := fva9_isCorrBM_shift hZ (u := q) (by exact_mod_cast hq)
  set c := P {ω | fva2r_K (shiftR q (Z ω)) (1 / 2) 1}
  have hm : Measurable (fva2r_rat ∘ Z) := fva2r_measurable_rat.comp hZ.1
  -- the events `A k`: a weak cone time in `[1/(2(k+1)), 1/(k+1)]`
  set a : ℕ → ℚ := fun k => 1 / (2 * ((k : ℚ) + 1))
  set b : ℕ → ℚ := fun k => 1 / ((k : ℚ) + 1)
  set A : ℕ → Set Ω := fun k => fva2r_rat ∘ Z ⁻¹' {x | fva2r_Krat x (a k) (b k)}
  have hA : ∀ k, P (A k) = c := by
    intro k
    set H : ℝ := 1 / ((k : ℝ) + 1)
    have hH : 0 < H := by positivity
    have e1 : A k = fva2r_rat ∘ (fun ω => fva2r_sc H (Z ω)) ⁻¹'
        {x | fva2r_Krat x (1 / 2) 1} := by
      ext ω
      simp only [A, mem_preimage, Function.comp_apply, mem_ofPred_eq, fva2r_Krat_iff,
        fva2r_K_sc _ hH]
      have ha : ((a k : ℚ) : ℝ) = H * ((1 / 2 : ℚ) : ℝ) := by
        simp only [a, H]; push_cast; field_simp
      have hb : ((b k : ℚ) : ℝ) = H * ((1 : ℚ) : ℝ) := by
        simp only [b, H]; push_cast; ring
      rw [ha, hb]
    have e2 : {ω | fva2r_K (shiftR q (Z ω)) (1 / 2) 1} =
        fva2r_rat ∘ (fun ω => shiftR q (Z ω)) ⁻¹' {x | fva2r_Krat x (1 / 2) 1} := by
      ext ω
      simp only [mem_preimage, Function.comp_apply, mem_ofPred_eq, fva2r_Krat_iff]
      norm_num
    rw [e1, fva2r_law (fva2r_isCorrBM_sc hZ hH) hZq (fva2r_measurableSet_Krat _ _), ← e2]
  -- the germ event has probability at least `c > 0`, hence probability one
  set s : ℕ → Set Ω := fun m => ⋃ k, ⋃ (_ : m ≤ k), A k
  have hs : fva2r_rat ∘ Z ⁻¹' fva2r_germ = ⋂ m, s m := by
    ext ω; simp [fva2r_germ, s, A, a, b]
  have hsm : ∀ m, MeasurableSet (s m) := fun m =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      hm (fva2r_measurableSet_Krat _ _)
  have hanti : Antitone s := fun m m' hmm' ω hω => by
    simp only [s, mem_iUnion] at hω ⊢
    obtain ⟨k, hk, h⟩ := hω
    exact ⟨k, hmm'.trans hk, h⟩
  have hge : c ≤ P (fva2r_rat ∘ Z ⁻¹' fva2r_germ) := by
    rw [hs, hanti.measure_iInter (fun m => (hsm m).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun m => ?_
    rw [← hA m]
    exact measure_mono (subset_iUnion₂_of_subset m le_rfl subset_rfl)
  have h1 : P (fva2r_rat ∘ Z ⁻¹' fva2r_germ) = 1 := by
    rcases Blu P p Z hZ fva2r_germ fva2r_measurableSet_germ
      (fun ε hε x y h hx => fva2r_germ_local hε h hx) with h0 | h1
    · exact absurd (le_antisymm (h0 ▸ hge) zero_le) hpos
    · exact h1
  have hae : ∀ᵐ ω ∂P, fva2r_rat (Z ω) ∈ fva2r_germ := by
    have := (ae_iff_measure_eq (p := fun ω => fva2r_rat (Z ω) ∈ fva2r_germ)
      (hm fva2r_measurableSet_germ).nullMeasurableSet).2 (by rw [measure_univ (μ := P)]; exact h1)
    exact this
  filter_upwards [hae] with ω hω ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk, hK⟩ := hω M
  obtain ⟨t, ht, hc⟩ := (fva2r_Krat_iff (Z ω) _ _).1 hK
  have hkM : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
    gcongr
  refine ⟨t, ⟨lt_of_lt_of_le (by positivity) ht.1, ?_⟩, hc⟩
  have := ht.2
  push_cast at this
  linarith [hM]

/-! ## Lemma `lem:blc-records` -/

/-- **Lemma `lem:blc-records`** (immediate simultaneous records). For a correlated Brownian motion
`Z = (Z₁, Z₂)` (`IsCorrBM`, `p ∈ (0, 1/2)`), almost surely there are arbitrarily small `t > 0`
with `Zᵢ(s) > Zᵢ(t)` for `0 ≤ s < t` and `Zᵢ(t) < 0`, `i = 1, 2`.
Premises: `GMS.Imported.ConeTimeExists` (GMS I), `Imported.Blumenthal01`. Conditional on
`hDip : fva2_FirstPassageDip` (the unproved step of Lemma 7, through Corollary 8). -/
theorem fva2r_records (hDip : fva2_FirstPassageDip) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ t ∈ Ioo 0 ε,
      (∀ s ∈ Ico 0 t, (Z ω t).1 < (Z ω s).1 ∧ (Z ω t).2 < (Z ω s).2) ∧
        (Z ω t).1 < 0 ∧ (Z ω t).2 < 0 := by
  filter_upwards [fva2r_weak CTE Blu hp0 hp1 hZ, fva2_cone_strict hDip hp0 hp1 hZ, hZ.ae_zero]
    with ω hw hs h0 ε hε
  obtain ⟨t, ht, hct⟩ := hw (ε / 2) (by positivity)
  obtain ⟨t2, ht2, hct2⟩ := hw (t / 2) (by linarith [ht.1])
  -- strictness on `(0, t)` from Corollary 8 applied to `[r, t]`, `0 < r`
  have hin : ∀ u ∈ Ioo 0 t, (Z ω t).1 < (Z ω u).1 ∧ (Z ω t).2 < (Z ω u).2 := by
    intro u hu
    have hr : 0 < min u t2 / 2 := by have := lt_min hu.1 ht2.1; positivity
    have hru : min u t2 / 2 < u := by linarith [min_le_left u t2, lt_min hu.1 ht2.1]
    exact hs (min u t2 / 2) t hr (hru.trans hu.2)
      (fun r hr' => hct r ⟨hr.le.trans hr'.1, hr'.2⟩) u ⟨hru, hu.2⟩
  have h2 := hin t2 ⟨ht2.1, by linarith [ht2.2, ht.1]⟩
  have h02 := hct2 0 ⟨le_rfl, ht2.1.le⟩
  simp only [InCone, h0, Prod.fst_zero, Prod.snd_zero] at h02
  have hneg1 : (Z ω t).1 < 0 := h2.1.trans_le h02.1
  have hneg2 : (Z ω t).2 < 0 := h2.2.trans_le h02.2
  refine ⟨t, ⟨ht.1, by linarith [ht.2]⟩, fun s hs' => ?_, hneg1, hneg2⟩
  rcases eq_or_lt_of_le hs'.1 with h | h
  · rw [← h, h0]; exact ⟨hneg1, hneg2⟩
  · exact hin s ⟨h, hs'.2⟩

/-- **Lemma `lem:blc-records`, after a random time** (e.g. a finite stopping time `σ`, for which
the hypothesis `hσ` — the post-`σ` increment process is again a correlated Brownian motion — is
the strong Markov property): a.s. there are arbitrarily small `t > 0` with
`Zᵢ(σ + s) > Zᵢ(σ + t)` for `0 ≤ s < t` and `Zᵢ(σ + t) < Zᵢ(σ)`. -/
theorem fva2r_records_after (hDip : fva2_FirstPassageDip) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (σ : Ω → ℝ) (hσ : IsCorrBM P p (fun ω => shiftR (σ ω) (Z ω))) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ t ∈ Ioo 0 ε,
      (∀ s ∈ Ico 0 t, (Z ω (σ ω + t)).1 < (Z ω (σ ω + s)).1 ∧
        (Z ω (σ ω + t)).2 < (Z ω (σ ω + s)).2) ∧
        (Z ω (σ ω + t)).1 < (Z ω (σ ω)).1 ∧ (Z ω (σ ω + t)).2 < (Z ω (σ ω)).2 := by
  filter_upwards [fva2r_records hDip CTE Blu hp0 hp1 hσ] with ω h ε hε
  obtain ⟨t, ht, h1, h2, h3⟩ := h ε hε
  have e : ∀ s, 0 ≤ s → shiftR (σ ω) (Z ω) s = Z ω (σ ω + s) - Z ω (σ ω) := fun s hs => by
    rw [shiftR_apply, max_eq_left hs]
  rw [e t ht.1.le] at h1 h2 h3
  simp only [Prod.fst_sub, Prod.snd_sub, sub_neg] at h2 h3
  refine ⟨t, ht, fun s hs => ?_, h2, h3⟩
  have := h1 s hs
  rw [e s hs.1] at this
  simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this

/-! ## Time reversal -/

lemma fva2r_cov_expand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A B C D E F : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hC : MemLp C 2 P)
    (hD : MemLp D 2 P) (hE : MemLp E 2 P) (hF : MemLp F 2 P) :
    cov[fun ω => A ω + B ω - 2 * C ω, fun ω => D ω + E ω - 2 * F ω; P] =
      (cov[A, D; P] + cov[A, E; P] - 2 * cov[A, F; P]) +
        (cov[B, D; P] + cov[B, E; P] - 2 * cov[B, F; P]) -
          2 * (cov[C, D; P] + cov[C, E; P] - 2 * cov[C, F; P]) := by
  have e1 : (fun ω => A ω + B ω - 2 * C ω) = A + B - (fun ω => 2 * C ω) := rfl
  have e2 : (fun ω => D ω + E ω - 2 * F ω) = D + E - (fun ω => 2 * F ω) := rfl
  have hC2 : MemLp (fun ω => 2 * C ω) 2 P := hC.const_mul 2
  have hF2 : MemLp (fun ω => 2 * F ω) 2 P := hF.const_mul 2
  rw [e1, e2, covariance_sub_left (hA.add hB) hC2 ((hD.add hE).sub hF2),
    covariance_add_left hA hB ((hD.add hE).sub hF2), covariance_const_mul_left,
    covariance_sub_right hA (hD.add hE) hF2, covariance_sub_right hB (hD.add hE) hF2,
    covariance_sub_right hC (hD.add hE) hF2,
    covariance_add_right hA hD hE, covariance_add_right hB hD hE, covariance_add_right hC hD hE,
    covariance_const_mul_right, covariance_const_mul_right, covariance_const_mul_right]

/-- Time reversal at `S`, continued by the increments after `S`. -/
def fva2r_revB {Ω : Type*} (S : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun v ω => X (S - min v S) ω + X (max v S) ω - 2 * X S ω

lemma fva2r_revB_pre {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) (S : ℝ≥0) : IsPreBrownianReal (fva2r_revB S X) P := by
  have hP := hX.isGaussianProcess.isProbabilityMeasure
  have hL : ∀ t, MemLp (X t) 2 P := fun t => (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hI : ∀ t, Integrable (X t) P := fun t => (hX.isGaussianProcess.hasGaussianLaw_eval t).integrable
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun v => ?_) (fun s t hst => ?_)
  · classical
    exact hX.isGaussianProcess.of_isGaussianProcess fun v => ⟨{S - min v S, max v S, S},
      { toFun x := x ⟨S - min v S, by simp⟩ + x ⟨max v S, by simp⟩ - 2 * x ⟨S, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, by simp [fva2r_revB]⟩
  · simp only [fva2r_revB]
    rw [integral_sub (f := fun x => X (S - min v S) x + X (max v S) x) (g := fun x => 2 * X S x)
      ((hI _).add (hI _)) ((hI _).const_mul 2), integral_add (hI _) (hI _),
      integral_const_mul, hX.integral_eval, hX.integral_eval, hX.integral_eval]
    ring
  · show cov[fun ω => X (S - min s S) ω + X (max s S) ω - 2 * X S ω,
      fun ω => X (S - min t S) ω + X (max t S) ω - 2 * X S ω; P] = s
    rw [fva2r_cov_expand (hL _) (hL _) (hL _) (hL _) (hL _) (hL _)]
    simp only [hX.covariance_eval]
    have hA : S - min s S ≤ S := tsub_le_self
    have hA' : S - min t S ≤ S := tsub_le_self
    have hAA : S - min t S ≤ S - min s S := tsub_le_tsub_left (min_le_min_right S hst) S
    have hBB : max s S ≤ max t S := max_le_max_right S hst
    rw [min_eq_right hAA, min_eq_left (hA.trans (le_max_right _ _)), min_eq_left hA,
      min_eq_right (hA'.trans (le_max_right _ _)), min_eq_left hBB,
      min_eq_right (le_max_right s S), min_eq_right hA', min_eq_left (le_max_right t S), min_self]
    have h1 := min_add_max s S
    have h2 : ((S - min s S : ℝ≥0) : ℝ) = S - min s S := NNReal.coe_sub (min_le_right _ _)
    have h3 : ((min s S + max s S : ℝ≥0) : ℝ) = s + S := by rw [h1]; push_cast; ring
    push_cast at h3
    rw [h2]
    push_cast
    linarith

lemma fva2r_revB_bm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (S : ℝ≥0) : IsBrownianReal (fva2r_revB S X) P where
  toIsPreBrownianReal := fva2r_revB_pre hX.toIsPreBrownianReal S
  cont := by
    filter_upwards [hX.cont] with ω h
    simp only [fva2r_revB]
    fun_prop

lemma fva2r_nn1 {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (u : ℝ) :
    (c * (T - min (max u 0) T)).toNNReal = (c * T).toNNReal - min (c * u).toNNReal (c * T).toNNReal := by
  rcases le_total u 0 with hu | hu
  · have : (c * u).toNNReal = 0 := Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hu)
    rw [max_eq_right hu, min_eq_left hT, sub_zero, this, zero_min, tsub_zero]
  rcases le_total u T with huT | huT
  · have hle := mul_le_mul_of_nonneg_left huT hc
    rw [max_eq_left hu, min_eq_left huT, min_eq_left (Real.toNNReal_le_toNNReal hle)]
    apply NNReal.eq
    rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hle), Real.coe_toNNReal _ (mul_nonneg hc hT),
      Real.coe_toNNReal _ (mul_nonneg hc hu), Real.coe_toNNReal _ (by nlinarith)]
    ring
  · rw [max_eq_left hu, min_eq_right huT, sub_self, mul_zero, Real.toNNReal_zero,
      min_eq_right (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left huT hc)), tsub_self]

lemma fva2r_nn2 {c T : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    (c * max u T).toNNReal = max (c * u).toNNReal (c * T).toNNReal := by
  rw [mul_max_of_nonneg _ _ hc]
  exact Monotone.map_max (fun _ _ h => Real.toNNReal_mono h)

/-- The reversed path at `T`: `R(u) = w(T − u) − w(T)` for `0 ≤ u ≤ T`, continued by
`R(T) + w(u) − w(T)` for `u ≥ T` (and `R(u) = 0` for `u ≤ 0`). -/
def fva2r_revP (T : ℝ) (w : PathL) : PathL :=
  w.comp ⟨fun u => T - min (max u 0) T, by fun_prop⟩ + w.comp ⟨fun u => max u T, by fun_prop⟩ -
    ContinuousMap.const ℝ ((2 : ℝ) • w T)

@[simp] lemma fva2r_revP_apply (T : ℝ) (w : PathL) (u : ℝ) :
    fva2r_revP T w u = w (T - min (max u 0) T) + w (max u T) - (2 : ℝ) • w T := rfl

lemma fva2r_continuous_revP (T : ℝ) : Continuous (fva2r_revP T) :=
  ((ContinuousMap.continuous_precomp (Z := ℝ × ℝ)
      (⟨fun u => T - min (max u 0) T, by fun_prop⟩ : C(ℝ, ℝ))).add
    (ContinuousMap.continuous_precomp (Z := ℝ × ℝ) (⟨fun u => max u T, by fun_prop⟩ : C(ℝ, ℝ)))).sub
    (ContinuousMap.continuous_const'.comp ((continuous_eval_const T).const_smul (2 : ℝ)))

/-- **Time reversal of Brownian increments**: the reversed path at `T ≥ 0` of a correlated Brownian
motion is again a correlated Brownian motion. -/
lemma fva2r_isCorrBM_rev {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}
    {Z : Ω → PathL} (hZ : IsCorrBM P p Z) {T : ℝ} (hT : 0 ≤ T) :
    IsCorrBM P p (fun ω => fva2r_revP T (Z ω)) := by
  obtain ⟨hm, B, hB, hind, hrep⟩ := hZ
  set α := Sheffield.alpha (p : ℝ) with hαdef
  have hα : 0 ≤ α := le_max_right _ _
  let c : Fin 4 → ℝ≥0 := fun i => if i = 0 then (α * T).toNNReal else T.toNNReal
  refine ⟨(fva2r_continuous_revP T).measurable.comp hm, fun i => fva2r_revB (c i) (B i),
    fun i => fva2r_revB_bm (hB i) (c i), ?_, ?_⟩
  · exact hind.comp (fun i g v => g (c i - min v (c i)) + g (max v (c i)) - 2 * g (c i))
      (fun i => Measurable.of_eval fun v => by fun_prop)
  · filter_upwards [hrep] with ω h u
    have e1 := fva2r_nn1 hα hT u
    have e2 := fva2r_nn2 (T := T) hα u
    have e3 := fva2r_nn1 zero_le_one hT u
    have e4 := fva2r_nn2 (T := T) zero_le_one u
    simp only [one_mul] at e3 e4
    rw [fva2r_revP_apply, h, h, h, e1, e2, e3, e4]
    simp only [fva2r_revB, c, Lmap, ite_true, show (1 : Fin 4) ≠ 0 by decide, ite_false]
    ext <;> simp <;> ring

/-- **Lemma `lem:blc-records`, reversed form**: on a fixed interval `[0, T]`, a.s. there are times
`a < T` arbitrarily close to `T` with `Zᵢ(s) > Zᵢ(a)` for `a < s ≤ T`, `i = 1, 2`. -/
theorem fva2r_records_rev (hDip : fva2_FirstPassageDip) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∃ a ∈ Ioo (T - ε) T, 0 < a ∧
      ∀ s ∈ Ioc a T, (Z ω a).1 < (Z ω s).1 ∧ (Z ω a).2 < (Z ω s).2 := by
  filter_upwards [fva2r_records hDip CTE Blu hp0 hp1 (fva2r_isCorrBM_rev hZ hT.le)] with ω h ε hε
  obtain ⟨t, ht, h1, -⟩ := h (min ε T) (lt_min hε hT)
  have htT : t < T := ht.2.trans_le (min_le_right _ _)
  have hR : ∀ u, 0 ≤ u → u ≤ T → fva2r_revP T (Z ω) u = Z ω (T - u) - Z ω T := by
    intro u hu0 huT
    rw [fva2r_revP_apply, max_eq_left hu0, min_eq_left huT, max_eq_right huT]
    ext <;> simp <;> ring
  refine ⟨T - t, ⟨by linarith [ht.2.trans_le (min_le_left _ _)], by linarith [ht.1]⟩,
    by linarith, fun s hs => ?_⟩
  have := h1 (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [hR t ht.1.le htT.le, hR (T - s) (by linarith [hs.2]) (by linarith [hs.1])] at this
  simp only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right, sub_sub_cancel] at this
  exact this


end FV
