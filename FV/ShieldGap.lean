import FV.ShieldDefs

/-!
# FV chunk D1: the unconditioned gap estimate (eq. `rw-unconditioned-gap`)

Source: `source/finite_volume_proof_reviewed.tex`, §5, eq. `rw-unconditioned-gap`
(l.1768-1800) and subsection "The Brownian gap is positive" (l.1814-1827).

We prove `FV.fvd_UncondGap p`: for every `ε > 0` there are `δ > 0` and `m₀` with
`P[O_m ≤ δ m] ≤ ε` for `m ≥ m₀`, where `O_m` is the number of cheeseburger orders of
`X(−J_m^H, −1)`.

Route (the paper's). On `{Y has no F}`, `X(−J_m^H,−1)` has no `F` (`cF_JH_window`), so
`L_m^H = N_C − O_m = RW_C(J_m^H)` (`LH_eq_RW`), while `N_C ≥ RW_C(i)` for every `i ≤ J_m^H`
(`RW_le_cB`). Hence `O_m ≥ RW_C(i) − RW_C(J_m^H)` for all `i ≤ J_m^H`
(`fvd_G_RW_sub_le_OW`). On the Skorokhod coupling (`Coupling p`), along `n = m²`,
`m^{−1}RW_C(k) ≈ −V(−k/m²)` uniformly (`unifApprox_RW`) and `m^{−2}J_m^H → τ` (as in
`JH_law_ae`). So a.s. `liminf m^{−1}O_m ≥ −V(−s) − (−V(−τ))` for every `s ∈ [0,τ)`, i.e.
`liminf m^{−1} O_m ≥ G := sup_{s ≤ τ}(−V(−s)) − (−V(−τ))` (`fvd_G_eventually`). Only this lower
half of the convergence `O_m/m → G` is needed. With `P[G > 0] = 1`
(`fvd_BrownianGapPos`, proved in FV §4) and continuity of measure, `P[O_m ≤ δ m] ≤ ε` for
small `δ` and large `m`.

SIGN: as in `JHLaw.lean`, the paper's `V(s)` (forward, `τ = inf{t : U(t) = 1}`) corresponds to
`−V(−s)` here, with `τ` the first time `−U(−·)` reaches `1` (`GMS.FK2.tauU`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- **The Brownian gap is positive** (FV l.1814-1827, via the first-passage bridge law
`Q_{s,v}` of §4, sec. `renewal-maximum`, l.1437-1470). For the two-sided correlated Brownian
motion `Z = (U, V) = PS.ZB B p` built from four independent standard Brownian motions, a.s.
`G = sup_{0 ≤ s ≤ τ} (−V(−s)) − (−V(−τ)) > 0`, where `τ = GMS.FK2.tauU B p` is the first time
`−U(−·)` reaches `1`. (This is the paper's `sup_{s≤τ} V(s) > V(τ)`, in the sign conventions of
`GMS.Imported.LevelCross`.) This is a result of the FV paper proved in another chunk; here it
is an explicit hypothesis. -/
def fvd_BrownianGapPos : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' → ∀ p : unitInterval, 0 < (p : ℝ) →
      (p : ℝ) < 1 / 2 →
      ∀ᵐ ω ∂P', -crd .C (ZB B p ω (-tauU B p ω)) <
        sSup ((fun s => -crd .C (ZB B p ω (-s))) '' Icc 0 (tauU B p ω))

/-! ### Deterministic part -/

/-- `O_m ≥ RW_C(i) − RW_C(J_m^H)` for `i ≤ J_m^H` (on `{Y has no F}`). -/
lemma fvd_G_RW_sub_le_OW {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m)
    (hex : ∃ j, 1 ≤ j ∧ NH X j = m) {i : ℕ} (hi : i ≤ JH X m) :
    RW X .C i - RW X .C (JH X m) ≤ (fvd_OW X m : ℤ) := by
  have h1 := RW_le_cB hX .C hi
  have h2 := LH_eq_RW hX hm hex
  simp only [LH] at h2
  unfold fvd_OW
  omega

lemma fvd_G_measurable_OW (m : ℕ) : Measurable fun X => fvd_OW X m := by
  have hF : ∀ k : ℕ, Measurable fun X : Seq => cO (window X (-(k : ℤ)) (-1)) .C := fun k =>
    GMS.PS.measurable_window_fun (fun r => cO r .C) _ _
  exact (measurable_from_prod_countable_right (f := fun q : ℕ × Seq =>
      cO (window q.2 (-(q.1 : ℤ)) (-1)) .C) hF).comp ((measurable_JH m).prodMk measurable_id)

lemma fvd_G_floor_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ => (⌊s * (m : ℝ) ^ 2⌋₊ : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 s) := by
  have h1 : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (two_ne_zero)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact this.congr fun m => by simp [Function.comp]
  have hlow : Tendsto (fun m : ℕ => s - 1 / (m : ℝ) ^ 2) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      positivity
    have := Nat.lt_floor_add_one (s * (m : ℝ) ^ 2)
    have e : s - 1 / (m : ℝ) ^ 2 = (s * (m : ℝ) ^ 2 - 1) / (m : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hm2.le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      positivity
    rw [div_le_iff₀ hm2]
    exact Nat.floor_le (by positivity)

/-- **Lower half of `O_m/m → G`.** On a path along which `Zⁿ → Z` locally uniformly and `−U(−·)`
crosses `1` immediately at `τ`, for every `s ∈ [0, τ)` and `δ < (−V(−s)) − (−V(−τ))`,
eventually `δ m < O_m` for the words `X⁽ᵐ²⁾`. -/
theorem fvd_G_eventually {Xs : ℕ → Seq} (hX : ∀ n k, Y (Xs n) k ≠ .flex) {Z : ℝ → ℝ × ℝ}
    (hZ : Continuous Z) (hconv : TendstoLocallyUniformly (fun n => Zfull n (Xs n)) Z atTop)
    {τ : ℝ} (hτ0 : 0 < τ) (hτb : ∀ s, 0 ≤ s → s < τ → -crd .H (Z (-s)) < 1)
    (hτc : ∀ ε > 0, ∃ s ∈ Ioo τ (τ + ε), 1 < -crd .H (Z (-s)))
    {s : ℝ} (hs0 : 0 ≤ s) (hsτ : s < τ) {δ : ℝ}
    (hδ : δ < -crd .C (Z (-s)) - -crd .C (Z (-τ))) :
    ∀ᶠ m : ℕ in atTop, δ * m < (fvd_OW (Xs (m ^ 2)) m : ℝ) := by
  have hu : Continuous fun t => -crd .H (Z (-t)) :=
    (continuous_fst.comp (hZ.comp continuous_neg)).neg
  have hv : Continuous fun t => -crd .C (Z (-t)) :=
    (continuous_snd.comp (hZ.comp continuous_neg)).neg
  obtain ⟨hex, hJ⟩ := hitT_tendsto hu hτ0 hτb hτc (unifApprox_RW hX hZ hconv .H)
  have hev : ∀ᶠ m : ℕ in atTop, JH (Xs (m ^ 2)) m = hitT (aRW (Xs (m ^ 2)) .H m) ∧
      1 ≤ JH (Xs (m ^ 2)) m := by
    filter_upwards [hex, eventually_ge_atTop 1] with m hm hm1
    exact JH_eq_hitT (hX _) hm1 hm
  have hJ' : Tendsto (fun m : ℕ => (JH (Xs (m ^ 2)) m : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 τ) :=
    hJ.congr' (by filter_upwards [hev] with m hm; rw [hm.1])
  have hLJ := val_at_hitT hv (unifApprox_RW hX hZ hconv .C) hJ'
  have hI := fvd_G_floor_tendsto hs0
  have hLI := val_at_hitT hv (unifApprox_RW hX hZ hconv .C) hI
  have hdiff := hLI.sub hLJ
  have hgap : ∀ᶠ m : ℕ in atTop, δ < aRW (Xs (m ^ 2)) .C m ⌊s * (m : ℝ) ^ 2⌋₊ -
      aRW (Xs (m ^ 2)) .C m (JH (Xs (m ^ 2)) m) :=
    hdiff.eventually (lt_mem_nhds hδ)
  have hord : ∀ᶠ m : ℕ in atTop, (⌊s * (m : ℝ) ^ 2⌋₊ : ℝ) / (m : ℝ) ^ 2 <
      (JH (Xs (m ^ 2)) m : ℝ) / (m : ℝ) ^ 2 :=
    ((hI.sub hJ').eventually (gt_mem_nhds (sub_neg.2 hsτ))).mono fun m hm => by
      linarith [hm]
  filter_upwards [hev, hgap, hord, eventually_ge_atTop 1] with m hm hmg hmo hm1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hle : ⌊s * (m : ℝ) ^ 2⌋₊ ≤ JH (Xs (m ^ 2)) m := by
    have := (div_lt_div_iff_of_pos_right hm2).1 hmo
    exact_mod_cast this.le
  have key := fvd_G_RW_sub_le_OW (hX (m ^ 2)) hm1 (exists_NH_of_JH hm.2) hle
  have key' : ((RW (Xs (m ^ 2)) .C ⌊s * (m : ℝ) ^ 2⌋₊ : ℤ) : ℝ) -
      (RW (Xs (m ^ 2)) .C (JH (Xs (m ^ 2)) m) : ℝ) ≤ (fvd_OW (Xs (m ^ 2)) m : ℝ) := by
    exact_mod_cast key
  simp only [aRW] at hmg
  rw [← sub_div, lt_div_iff₀ hm0] at hmg
  linarith

/-! ### The probabilistic conclusion -/

/-- **eq. `rw-unconditioned-gap`, consequence used in §5** (FV l.1768-1800, l.1814-1827):
`P[O_m ≤ δ m] ≤ ε` for small `δ` and large `m`. Hypotheses: `GMS.Imported.LevelCross`, the
Brownian gap positivity `fvd_BrownianGapPos` (FV §4), and a Skorokhod coupling `Coupling p`. -/
theorem fvd_uncondGap_of_coupling (hLC : GMS.Imported.LevelCross)
    (hGap : fvd_BrownianGapPos) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (C : GMS.Coupling p) : fvd_UncondGap p := by
  intro ε hε
  -- the events `F j = {∀ m ≥ j, m/(j+1) < O_m(X⁽ᵐ²⁾)}`
  set F : ℕ → Set C.Ω := fun j =>
    {ω | ∀ m : ℕ, j ≤ m → (1 / ((j : ℝ) + 1)) * m < (fvd_OW (C.Xs (m ^ 2) ω) m : ℝ)} with hFdef
  have hmeasO : ∀ m : ℕ, Measurable fun ω => (fvd_OW (C.Xs (m ^ 2) ω) m : ℝ) := fun m =>
    (measurable_from_top.comp (fvd_G_measurable_OW m)).comp (C.hXm _)
  have hFm : ∀ j, MeasurableSet (F j) := fun j => by
    refine measurableSet_setOfPred.2 (Measurable.forall fun m => Measurable.imp measurable_const
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hmeasO m))))
  have hFmono : Monotone F := by
    intro j j' hjj' ω hω m hm
    refine lt_of_le_of_lt ?_ (hω m (le_trans hjj' hm))
    have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
    gcongr
  -- a.s. `ω ∈ ⋃ j, F j`
  have hnf : ∀ᵐ ω ∂C.P, ∀ n k, Y (C.Xs n ω) k ≠ .flex := ae_all_iff.2 fun n =>
    ae_of_ae_map (C.hXm n).aemeasurable (by rw [C.hlaw n]; exact ae_noflex p)
  have hae : ∀ᵐ ω ∂C.P, ω ∈ ⋃ j, F j := by
    filter_upwards [C.hconv, ae_continuous_ZB C.B C.hB p, hnf, hLC C.P C.B C.hB C.hind p,
      hGap C.P C.B C.hB C.hind p hp0 hp1] with ω hconv hZ hX hτ hG
    obtain ⟨τ, hτ0, hτ1, hτb, hτc⟩ := hτ
    have htau : tauU C.B p ω = τ := by
      refine IsLeast.csInf_eq ⟨⟨hτ0.le, hτ1.ge⟩, fun s hs => ?_⟩
      by_contra hc; push Not at hc
      exact absurd hs.2 (not_le.2 (hτb s hs.1 hc))
    rw [htau] at hG
    obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((nonempty_Icc.2 hτ0.le).image _) hG
    have hsτ : s < τ := lt_of_le_of_ne hs.2 (by rintro rfl; exact lt_irrefl _ hlt)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    have hev := fvd_G_eventually hX hZ hconv hτ0 hτb hτc hs.1 hsτ hk
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine mem_iUnion.2 ⟨max k N, fun m hm => lt_of_le_of_lt ?_ (hN m (le_trans
      (le_max_right _ _) hm))⟩
    have : (k : ℝ) ≤ (max k N : ℕ) := by exact_mod_cast le_max_left k N
    gcongr
  -- `P[(F j)ᶜ] → 0`
  have hlim : Tendsto (fun j => C.P (F j)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := C.P) (s := fun j => (F j)ᶜ)
      (fun j => (hFm j).compl.nullMeasurableSet) (fun _ _ h => compl_subset_compl.2 (hFmono h))
      ⟨0, measure_ne_top _ _⟩
    have h0 : C.P (⋂ j, (F j)ᶜ) = 0 := by
      rw [← compl_iUnion]
      exact ae_iff.1 hae
    rw [h0] at h
    exact h
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨1 / ((j : ℝ) + 1), by positivity, j, fun m hm => ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans ?_ hj.le)
  have hS : MeasurableSet {X : Seq | (fvd_OW X m : ℝ) ≤ 1 / ((j : ℝ) + 1) * m} :=
    measurableSet_le (measurable_from_top.comp (fvd_G_measurable_OW m)) measurable_const
  rw [← C.hlaw (m ^ 2), Measure.map_apply (C.hXm _) hS]
  refine measure_mono fun ω hω hωF => ?_
  have h1 := hωF m hm
  have h2 : (fvd_OW (C.Xs (m ^ 2) ω) m : ℝ) ≤ 1 / ((j : ℝ) + 1) * m := hω
  linarith

/-- **`FV.fvd_UncondGap`** from the GMS Skorokhod-coupling premise. -/
theorem fvd_uncondGap (hSC : GMS.Imported.SheffieldCoupling) (hLC : GMS.Imported.LevelCross)
    (hGap : fvd_BrownianGapPos) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) : fvd_UncondGap p :=
  fvd_uncondGap_of_coupling hLC hGap hp0 hp1 (hSC p hp0 hp1).some

end FV
