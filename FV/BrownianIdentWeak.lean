import FV.BrownianIdent

/-!
# FV §2, Lemma `lem:bi-integrated`: weak continuity of the bridge kernel and the integrated
bridge criterion (finite-dimensional form, wedge `W` in polar coordinates)

* `fva2i_K1_continuousAt` — **weak continuity of the killed-bridge kernel in its endpoints**
  (paper l.613–627), proven (not imported) at the one-time marginal level: for bounded measurable
  `f`, `(x,y) ↦ ∫_W f(z) q_{t-a}(x,z) q_{b-t}(z,y)/q_{b-a}(x,y) dz` is continuous on `W × W`
  (continuity of the series `fva_qpol` + Scheffé; even strong-Feller, `f` need not be continuous);
  `fva2i_K2_continuousAt`: the same for two-time marginals.
* `fva2i_integrated_one` — **Lemma `lem:bi-integrated`, finite-dimensional form**: if the laws
  of `((Zₙ(a), Zₙ(c)), Zₙ(t))` converge weakly to those of the limit `Z` and the integrated
  bridge identity `eq:bi-integrated` holds asymptotically for bounded continuous `f` and
  compactly supported continuous `g` on `W × W`, then `Z` satisfies the hypotheses of
  `fva2i_ident_one_gen`, hence its one-dimensional laws are the excursion laws
  (`fva2i_integrated_one_law`: `P.map (Z t) = e_t · area`).
* `fva2i_identification_one_law`: measure form of Prop. `prop:bi-identification` (`j = 1`).

Deviations (documented): wedge `W` in polar coordinates instead of the quadrant `D` with
covariance `Σ` (the whitening map is the identity here); finite-dimensional test functions
`f(Z(t))` in place of path functionals on `[a,c]`; the weak convergence of the path laws is used
only through the convergence of the three-dimensional marginals (continuous mapping), which is
taken as the hypothesis `hconv`; the conclusion is the identification of the one-time marginals
(via Prop. `prop:bi-identification`), tested against bounded continuous functions.
-/

open Real MeasureTheory Set Filter Topology BoundedContinuousFunction
noncomputable section
namespace FV

/-- `L¹` convergence of densities implies convergence of integrals of a bounded function. -/
lemma fva2i_tendsto_integral_of_L1 {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    {l : Filter ι} {F : ι → α → ℝ} {F0 : α → ℝ} (hFi : ∀ᶠ i in l, Integrable (F i) ν)
    (hF0 : Integrable F0 ν) (hL1 : Tendsto (fun i => ∫ a, |F i a - F0 a| ∂ν) l (𝓝 0))
    {f : α → ℝ} (hf : AEStronglyMeasurable f ν) {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    Tendsto (fun i => ∫ a, f a * F i a ∂ν) l (𝓝 (∫ a, f a * F0 a ∂ν)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := hL1.const_mul C
  rw [mul_zero] at h
  have hb : ∀ᵐ a ∂ν, ‖f a‖ ≤ C := ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hC a
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) (hFi.mono fun i hi => ?_) h
  have i1 : Integrable (fun a => f a * F i a) ν := hi.bdd_mul hf hb
  have i2 : Integrable (fun a => f a * F0 a) ν := hF0.bdd_mul hf hb
  have i3 : Integrable (fun a => C * |F i a - F0 a|) ν := ((hi.sub hF0).abs).const_mul C
  rw [← integral_sub i1 i2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le i3 (ae_of_all _ fun a => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC a) (abs_nonneg _)

/-- The one-time killed-bridge kernel `K_{a,b} f (x,y) = ∫_W f(z) bridge(x,y; t, z) dz`. -/
def fva2i_K1 (ω a b t : ℝ) (f : ℝ × ℝ → ℝ) (xy : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∫ p, f p * (fva2i_br1 ω a b t xy.1 xy.2 p * p.1) ∂(fva2e_polar ω)

lemma fva2i_K1_measurable (ω a b t : ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Measurable (fva2i_K1 ω a b t f) := by
  have h : Measurable (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      f q.2 * (fva2i_br1 ω a b t q.1.1 q.1.2 q.2 * q.2.1)) := by
    unfold fva2i_br1; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma fva2i_K1_bound (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    (a b t : ℝ) (hat : a < t) (htb : t < b) {f : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (xy : (ℝ × ℝ) × (ℝ × ℝ)) (hxy : xy ∈ fva2i_W ω ×ˢ fva2i_W ω) :
    |fva2i_K1 ω a b t f xy| ≤ C := by
  obtain ⟨h0, hi, h1⟩ := fva2i_br1_mass hCK ω hω1 hω2 a b t hat htb xy.1 xy.2 hxy.1 hxy.2
  have : ‖fva2i_K1 ω a b t f xy‖ ≤ ∫ p, C * (fva2i_br1 ω a b t xy.1 xy.2 p * p.1)
      ∂(fva2e_polar ω) :=
    norm_integral_le_of_norm_le (hi.const_mul C) (h0.mono fun p hp => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (hC p) hp)
  rwa [integral_const_mul, h1, mul_one, Real.norm_eq_abs] at this

lemma fva2i_WW_open (ω : ℝ) : IsOpen (fva2i_W ω ×ˢ fva2i_W ω) :=
  (isOpen_Ioi.prod isOpen_Ioo).prod (isOpen_Ioi.prod isOpen_Ioo)

/-- **Weak continuity of the killed-bridge kernel in its endpoints** (paper, l.613–627), at the
one-time marginal level: for bounded measurable `f`, `K_{a,b} f` is continuous at every
`(x₀, y₀) ∈ W × W`. Proof: the bridge density is continuous in `(x,y)` pointwise (continuity of
the kernel series, `fva2i_qpol_tendsto`, and `q_{b-a}(x₀,y₀) > 0`), it is a probability density,
so Scheffé gives `L¹` continuity. -/
theorem fva2i_K1_continuousAt (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (a b t : ℝ) (hat : a < t) (htb : t < b) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) (xy₀ : (ℝ × ℝ) × (ℝ × ℝ))
    (h₀ : xy₀ ∈ fva2i_W ω ×ˢ fva2i_W ω) :
    ContinuousAt (fva2i_K1 ω a b t f) xy₀ := by
  obtain ⟨hpos, -⟩ := hCK ω hω1 hω2
  have hev : ∀ᶠ xy in 𝓝 xy₀, xy ∈ fva2i_W ω ×ˢ fva2i_W ω := (fva2i_WW_open ω).mem_nhds h₀
  have hm := hev.mono fun xy hxy =>
    fva2i_br1_mass hCK ω hω1 hω2 a b t hat htb xy.1 xy.2 hxy.1 hxy.2
  have m₀ := fva2i_br1_mass hCK ω hω1 hω2 a b t hat htb xy₀.1 xy₀.2 h₀.1 h₀.2
  have hlim : ∀ᵐ p ∂(fva2e_polar ω), Tendsto
      (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => fva2i_br1 ω a b t xy.1 xy.2 p * p.1) (𝓝 xy₀)
      (𝓝 (fva2i_br1 ω a b t xy₀.1 xy₀.2 p * p.1)) := by
    filter_upwards [fva2e_polar_ae ω] with p hp
    have hd := hpos (b - a) (by linarith) xy₀.1 xy₀.2 h₀.1 h₀.2
    have tx1 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.1.1) (𝓝 xy₀) (𝓝 xy₀.1.1) :=
      continuous_fst.fst.tendsto xy₀
    have tx2 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.1.2) (𝓝 xy₀) (𝓝 xy₀.1.2) :=
      continuous_fst.snd.tendsto xy₀
    have ty1 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.2.1) (𝓝 xy₀) (𝓝 xy₀.2.1) :=
      continuous_snd.fst.tendsto xy₀
    have ty2 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.2.2) (𝓝 xy₀) (𝓝 xy₀.2.2) :=
      continuous_snd.snd.tendsto xy₀
    have c1 := fva2i_qpol_tendsto ω hω1 hω2 (t - a) (by linarith) h₀.1.1 hp.1 tx1 tx2
      (tendsto_const_nhds (x := p.1)) (tendsto_const_nhds (x := p.2))
    have c2 := fva2i_qpol_tendsto ω hω1 hω2 (b - t) (by linarith) hp.1 h₀.2.1
      (tendsto_const_nhds (x := p.1)) (tendsto_const_nhds (x := p.2)) ty1 ty2
    have c3 := fva2i_qpol_tendsto ω hω1 hω2 (b - a) (by linarith) h₀.1.1 h₀.2.1 tx1 tx2 ty1 ty2
    exact ((c1.mul c2).div c3 hd.ne').mul_const p.1
  have hS := fva2b_scheffe (l := 𝓝 xy₀) (hm.mono fun xy h => h.2.1) (hm.mono fun xy h => h.1)
    (hm.mono fun xy h => by rw [h.2.2, m₀.2.2]) m₀.2.1 hlim
  exact fva2i_tendsto_integral_of_L1 (hm.mono fun xy h => h.2.1) m₀.2.1 hS
    hf.aestronglyMeasurable hC


/-- The two-time killed-bridge kernel (pairs `v = (z₂, z₁)`, area weights in `fva2i_br2w`). -/
def fva2i_K2 (ω a b t₁ t₂ : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (xy : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∫ v, f v * fva2i_br2w ω a b t₁ t₂ xy.1 xy.2 v ∂(fva2b_polar2 ω)

/-- **Weak continuity of the killed-bridge kernel, two-time marginals**: for bounded measurable
`f` on `W × W`, `K f` is continuous at every `(x₀, y₀) ∈ W × W`. -/
theorem fva2i_K2_continuousAt (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (a b t₁ t₂ : ℝ) (hat : a < t₁) (h12 : t₁ < t₂) (htb : t₂ < b)
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (xy₀ : (ℝ × ℝ) × (ℝ × ℝ)) (h₀ : xy₀ ∈ fva2i_W ω ×ˢ fva2i_W ω) :
    ContinuousAt (fva2i_K2 ω a b t₁ t₂ f) xy₀ := by
  obtain ⟨hpos, -⟩ := hCK ω hω1 hω2
  have hev : ∀ᶠ xy in 𝓝 xy₀, xy ∈ fva2i_W ω ×ˢ fva2i_W ω := (fva2i_WW_open ω).mem_nhds h₀
  have hm := hev.mono fun xy hxy =>
    fva2i_br2w_mass hCK ω hω1 hω2 a b t₁ t₂ hat h12 htb xy.1 xy.2 hxy.1 hxy.2
  have m₀ := fva2i_br2w_mass hCK ω hω1 hω2 a b t₁ t₂ hat h12 htb xy₀.1 xy₀.2 h₀.1 h₀.2
  have hlim : ∀ᵐ v ∂(fva2b_polar2 ω), Tendsto
      (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => fva2i_br2w ω a b t₁ t₂ xy.1 xy.2 v) (𝓝 xy₀)
      (𝓝 (fva2i_br2w ω a b t₁ t₂ xy₀.1 xy₀.2 v)) := by
    filter_upwards [fva2b_polar2_ae ω] with v hv
    have hd := hpos (b - a) (by linarith) xy₀.1 xy₀.2 h₀.1 h₀.2
    have tx1 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.1.1) (𝓝 xy₀) (𝓝 xy₀.1.1) :=
      continuous_fst.fst.tendsto xy₀
    have tx2 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.1.2) (𝓝 xy₀) (𝓝 xy₀.1.2) :=
      continuous_fst.snd.tendsto xy₀
    have ty1 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.2.1) (𝓝 xy₀) (𝓝 xy₀.2.1) :=
      continuous_snd.fst.tendsto xy₀
    have ty2 : Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.2.2) (𝓝 xy₀) (𝓝 xy₀.2.2) :=
      continuous_snd.snd.tendsto xy₀
    have c1 := fva2i_qpol_tendsto ω hω1 hω2 (t₁ - a) (by linarith) h₀.1.1 hv.2.1 tx1 tx2
      (tendsto_const_nhds (x := v.2.1)) (tendsto_const_nhds (x := v.2.2))
    have c2 := fva2i_qpol_tendsto ω hω1 hω2 (b - t₂) (by linarith) hv.1.1 h₀.2.1
      (tendsto_const_nhds (x := v.1.1)) (tendsto_const_nhds (x := v.1.2)) ty1 ty2
    have c3 := fva2i_qpol_tendsto ω hω1 hω2 (b - a) (by linarith) h₀.1.1 h₀.2.1 tx1 tx2 ty1 ty2
    exact ((((c1.mul_const (fva_qpol ω (t₂ - t₁) v.2.1 v.2.2 v.1.1 v.1.2)).mul c2).div c3
      hd.ne').mul_const (v.2.1 * v.1.1))
  have hS := fva2b_scheffe (l := 𝓝 xy₀) (hm.mono fun xy h => h.2.1) (hm.mono fun xy h => h.1)
    (hm.mono fun xy h => by rw [h.2.2, m₀.2.2]) m₀.2.1 hlim
  exact fva2i_tendsto_integral_of_L1 (hm.mono fun xy h => h.2.1) m₀.2.1 hS
    hf.aestronglyMeasurable hC

/-- With a continuous `g` supported in `W × W`, `(K f) · g` (extended by zero) is continuous. -/
lemma fva2i_K1g_continuous (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (a b t : ℝ) (hat : a < t) (htb : t < b) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) {g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hg : Continuous g) (hgW : tsupport g ⊆ fva2i_W ω ×ˢ fva2i_W ω) :
    Continuous (fun xy => fva2i_K1 ω a b t f xy * g xy) := by
  refine continuous_iff_continuousAt.2 fun xy => ?_
  by_cases h : xy ∈ fva2i_W ω ×ˢ fva2i_W ω
  · exact (fva2i_K1_continuousAt hCK ω hω1 hω2 a b t hat htb hf hC xy h).mul hg.continuousAt
  · have hx : xy ∉ tsupport g := fun hx => h (hgW hx)
    have hz : ∀ᶠ z in 𝓝 xy, fva2i_K1 ω a b t f z * g z = 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx) fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hz] with z hz using hz.symm

/-! ### Cutoffs exhausting `W × W` -/

/-- `clamp x = max 0 (min 1 x)`. -/
def fva2i_clamp (x : ℝ) : ℝ := max 0 (min 1 x)

lemma fva2i_clamp_cont : Continuous fva2i_clamp := by
  unfold fva2i_clamp; fun_prop

lemma fva2i_clamp_mem (x : ℝ) : 0 ≤ fva2i_clamp x ∧ fva2i_clamp x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma fva2i_clamp_pos {x : ℝ} (h : fva2i_clamp x ≠ 0) : 0 < x := by
  unfold fva2i_clamp at h
  by_contra hx
  push Not at hx
  exact h (max_eq_left (min_le_of_right_le hx))

lemma fva2i_clamp_one {x : ℝ} (h : 1 ≤ x) : fva2i_clamp x = 1 := by
  unfold fva2i_clamp; rw [min_eq_left h, max_eq_right zero_le_one]

/-- Cutoff on `W`: `1` on `[2/(m+1), m] × [2/(m+1), ω - 2/(m+1)]`, supported in
`[1/(m+1), m+1] × [1/(m+1), ω - 1/(m+1)]`. -/
def fva2i_cut (ω : ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  fva2i_clamp ((m + 1) * p.1 - 1) * fva2i_clamp ((m + 1) * p.2 - 1) *
    fva2i_clamp ((m + 1) * (ω - p.2) - 1) * fva2i_clamp ((m : ℝ) + 1 - p.1)

/-- Cutoff on `W × W`. -/
def fva2i_cut2 (ω : ℝ) (m : ℕ) (xy : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  fva2i_cut ω m xy.1 * fva2i_cut ω m xy.2

lemma fva2i_cut_cont (ω : ℝ) (m : ℕ) : Continuous (fva2i_cut ω m) := by
  have := fva2i_clamp_cont
  unfold fva2i_cut; fun_prop

lemma fva2i_cut2_cont (ω : ℝ) (m : ℕ) : Continuous (fva2i_cut2 ω m) := by
  have := fva2i_cut_cont ω m
  unfold fva2i_cut2; fun_prop

lemma fva2i_cut_mem (ω : ℝ) (m : ℕ) (p : ℝ × ℝ) : 0 ≤ fva2i_cut ω m p ∧ fva2i_cut ω m p ≤ 1 := by
  obtain ⟨a0, a1⟩ := fva2i_clamp_mem ((m + 1) * p.1 - 1)
  obtain ⟨b0, b1⟩ := fva2i_clamp_mem ((m + 1) * p.2 - 1)
  obtain ⟨c0, c1⟩ := fva2i_clamp_mem ((m + 1) * (ω - p.2) - 1)
  obtain ⟨d0, d1⟩ := fva2i_clamp_mem ((m : ℝ) + 1 - p.1)
  unfold fva2i_cut
  refine ⟨by positivity, ?_⟩
  calc _ ≤ (1:ℝ) * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- The compact set carrying the cutoff. -/
def fva2i_Kset (ω : ℝ) (m : ℕ) : Set (ℝ × ℝ) :=
  Icc (1 / ((m:ℝ) + 1)) ((m:ℝ) + 1) ×ˢ Icc (1 / ((m:ℝ) + 1)) (ω - 1 / ((m:ℝ) + 1))

lemma fva2i_cut_support (ω : ℝ) (m : ℕ) : Function.support (fva2i_cut ω m) ⊆ fva2i_Kset ω m := by
  intro p hp
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  simp only [Function.mem_support, fva2i_cut, ne_eq, mul_eq_zero, not_or] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
  have e1 := fva2i_clamp_pos h1
  have e2 := fva2i_clamp_pos h2
  have e3 := fva2i_clamp_pos h3
  have e4 := fva2i_clamp_pos h4
  refine ⟨⟨?_, by linarith⟩, ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hm]; linarith
  · rw [div_le_iff₀ hm]; linarith
  · have : 1 / ((m:ℝ) + 1) ≤ ω - p.2 := by rw [div_le_iff₀ hm]; linarith
    linarith

lemma fva2i_Kset_sub (ω : ℝ) (m : ℕ) : fva2i_Kset ω m ⊆ fva2i_W ω := by
  intro p hp
  have hm : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
  exact ⟨lt_of_lt_of_le hm hp.1.1, lt_of_lt_of_le hm hp.2.1, by linarith [hp.2.2]⟩

lemma fva2i_cut2_tsupport (ω : ℝ) (m : ℕ) :
    tsupport (fva2i_cut2 ω m) ⊆ fva2i_Kset ω m ×ˢ fva2i_Kset ω m := by
  refine closure_minimal (fun xy hxy => ?_)
    ((isClosed_Icc.prod isClosed_Icc).prod (isClosed_Icc.prod isClosed_Icc))
  simp only [Function.mem_support, fva2i_cut2, ne_eq, mul_eq_zero, not_or] at hxy
  exact ⟨fva2i_cut_support ω m hxy.1, fva2i_cut_support ω m hxy.2⟩

lemma fva2i_cut2_hasCompactSupport (ω : ℝ) (m : ℕ) : HasCompactSupport (fva2i_cut2 ω m) :=
  IsCompact.of_isClosed_subset ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)) (isClosed_tsupport _) (fva2i_cut2_tsupport ω m)

lemma fva2i_cut2_tsupport_W (ω : ℝ) (m : ℕ) :
    tsupport (fva2i_cut2 ω m) ⊆ fva2i_W ω ×ˢ fva2i_W ω :=
  (fva2i_cut2_tsupport ω m).trans (prod_mono (fva2i_Kset_sub ω m) (fva2i_Kset_sub ω m))

lemma fva2i_cut_eventually_one (ω : ℝ) (p : ℝ × ℝ) (hp : p ∈ fva2i_W ω) :
    ∀ᶠ m : ℕ in atTop, fva2i_cut ω m p = 1 := by
  have h1 : 0 < p.1 := hp.1
  have h2 : 0 < p.2 := hp.2.1
  have h3 : 0 < ω - p.2 := by linarith [hp.2.2]
  have hM := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hM.eventually_ge_atTop (2 / p.1), hM.eventually_ge_atTop (2 / p.2),
    hM.eventually_ge_atTop (2 / (ω - p.2)), hM.eventually_ge_atTop (p.1)] with m m1 m2 m3 m4
  have k1 : 1 ≤ ((m:ℝ) + 1) * p.1 - 1 := by
    have := (div_le_iff₀ h1).1 m1; nlinarith
  have k2 : 1 ≤ ((m:ℝ) + 1) * p.2 - 1 := by
    have := (div_le_iff₀ h2).1 m2; nlinarith
  have k3 : 1 ≤ ((m:ℝ) + 1) * (ω - p.2) - 1 := by
    have := (div_le_iff₀ h3).1 m3; nlinarith
  have k4 : 1 ≤ (m:ℝ) + 1 - p.1 := by linarith
  unfold fva2i_cut
  rw [fva2i_clamp_one k1, fva2i_clamp_one k2, fva2i_clamp_one k3, fva2i_clamp_one k4]
  norm_num

lemma fva2i_cut2_tendsto (ω : ℝ) (xy : (ℝ × ℝ) × (ℝ × ℝ)) (h : xy ∈ fva2i_W ω ×ˢ fva2i_W ω) :
    Tendsto (fun m => fva2i_cut2 ω m xy) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fva2i_cut_eventually_one ω xy.1 h.1, fva2i_cut_eventually_one ω xy.2 h.2]
    with m h1 h2
  rw [fva2i_cut2, h1, h2, mul_one]


/-! ### Measure-level form of the identification -/

/-- If `E f(Y) = ∫ f e dν` for all bounded continuous `f` (with `e ≥ 0` integrable), then the
law of `Y` is `e · ν`. -/
lemma fva2i_law_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ × ℝ) (hY : Measurable Y) (ν : Measure (ℝ × ℝ)) (e : ℝ × ℝ → ℝ)
    (he : Integrable e ν) (hem : Measurable e) (he0 : ∀ᵐ p ∂ν, 0 ≤ e p)
    (h : ∀ f : ℝ × ℝ →ᵇ ℝ, ∫ o, f (Y o) ∂P = ∫ p, f p * e p ∂ν) :
    P.map Y = ν.withDensity (fun p => ENNReal.ofReal (e p)) := by
  have := isFiniteMeasure_withDensity_ofReal he.2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hY.aemeasurable f.continuous.aestronglyMeasurable, h f,
    integral_withDensity_eq_integral_toReal_smul hem.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (he0.mono fun p hp => ?_)
  simp only [ENNReal.toReal_ofReal hp, smul_eq_mul]
  ring

lemma fva2i_exc1w_measurable (ω T t : ℝ) :
    Measurable (fun p : ℝ × ℝ => fva2e_exc1 ω T t p.1 p.2 * p.1) := by
  unfold fva2e_exc1 fva_hpol; fun_prop

lemma fva2i_exc1w_nonneg (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t : ℝ) (ht : 0 < t)
    (htT : t < T) : ∀ᵐ p ∂(fva2e_polar ω), 0 ≤ fva2e_exc1 ω T t p.1 p.2 * p.1 := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  filter_upwards [fva2e_polar_ae ω] with p hp
  have h1 : 0 < p.1 := hp.1
  have a1 := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ T) (1 + fva_lam ω)
  have a2 := Real.rpow_nonneg ht.le (-1 - fva_lam ω)
  have a3 := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ T - t) (-1 - fva_lam ω)
  unfold fva2e_exc1
  positivity

/-- **Proposition `prop:bi-identification`, one time, measure form**: the law of `Z(t)` is the
excursion marginal `e_t(z) dz` (in polar coordinates: density `e_t(r,θ) r` w.r.t. `dr dθ`). -/
theorem fva2i_identification_one_law (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0))
    (hB : fva2i_BridgeCond1 ω T P Z) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    P.map (Z t) = (fva2e_polar ω).withDensity
      (fun p => ENNReal.ofReal (fva2e_exc1 ω T t p.1 p.2 * p.1)) :=
  fva2i_law_eq P (Z t) (hZ t) _ _ (fva2b_exc1_integrable ω hω1 hω2 T t ht.1 ht.2)
    (fva2i_exc1w_measurable ω T t) (fva2i_exc1w_nonneg ω hω1 hω2 T t ht.1 ht.2) fun f =>
    fva2i_identification_one hCK ω hω1 hω2 T P Z hZ hW h0 hT hB t ht f f.continuous.measurable
      ⟨‖f‖, fun z => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm z⟩

/-! ### Lemma `lem:bi-integrated`, finite-dimensional form -/

/-- Passage to the limit in `eq:bi-integrated` (continuous mapping + weak continuity): if the
laws of `((Zₙ(a), Zₙ(c)), Zₙ(t))` converge weakly to that of `((Z(a), Z(c)), Z(t))` and the
integrated identity holds asymptotically for `f` and a continuous `g` supported in `W × W`,
then it holds exactly for the limit. -/
theorem fva2i_integrated_limit (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (a c t : ℝ) (hat : a < t) (htc : t < c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] (Pn : ∀ n, Measure (Ωn n))
    (Xn : ∀ n, Ωn n → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
    (hconv : ∀ F : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun n => ∫ o, F (Xn n o) ∂(Pn n)) atTop (𝓝 (∫ o, F (X o) ∂P)))
    (f : ℝ × ℝ →ᵇ ℝ) (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hgW : tsupport g ⊆ fva2i_W ω ×ˢ fva2i_W ω)
    (hn : Tendsto (fun n => ∫ o, (f (Xn n o).2 - fva2i_K1 ω a c t f (Xn n o).1) * g (Xn n o).1
      ∂(Pn n)) atTop (𝓝 0)) :
    ∫ o, (f (X o).2 - fva2i_K1 ω a c t f (X o).1) * g (X o).1 ∂P = 0 := by
  obtain ⟨Cg, hCg⟩ := hg.bounded_above_of_compact_support hgs
  have hfC : ∀ z, |f z| ≤ ‖f‖ := fun z => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm z
  have hKg := fva2i_K1g_continuous hCK ω hω1 hω2 a c t hat htc f.continuous.measurable hfC hg hgW
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  set H : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ :=
    fun v => (f v.2 - fva2i_K1 ω a c t f v.1) * g v.1 with hH
  have hHc : Continuous H := by
    have e : H = fun v => f v.2 * g v.1 - fva2i_K1 ω a c t f v.1 * g v.1 := by
      funext v; simp only [hH]; ring
    rw [e]
    exact ((f.continuous.comp continuous_snd).mul (hg.comp continuous_fst)).sub
      (hKg.comp continuous_fst)
  have hHb : ∀ v, ‖H v‖ ≤ ‖f‖ * Cg + ‖f‖ * Cg := by
    intro v
    have e : H v = f v.2 * g v.1 - fva2i_K1 ω a c t f v.1 * g v.1 := by simp only [hH]; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (hCg _) (norm_nonneg _) (norm_nonneg _)
    · by_cases hv : v.1 ∈ fva2i_W ω ×ˢ fva2i_W ω
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (fva2i_K1_bound hCK ω hω1 hω2 a c t hat htc hfC v.1 hv) (hCg _)
          (norm_nonneg _) (norm_nonneg _)
      · have : g v.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hv (hgW h))
        rw [this, mul_zero, norm_zero]
        positivity
  set HB := BoundedContinuousFunction.ofNormedAddCommGroup H hHc _ hHb
  have hlim := hconv HB
  simp only [HB, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hlim
  exact tendsto_nhds_unique hlim hn

/-- From the limit identity for all cutoffs `g` to the bridge condition with `g ≡ 1`
(bounded convergence; the endpoints of the limit lie in `W × W` a.s.). -/
theorem fva2i_integrated_remove_g (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (a c t : ℝ) (hat : a < t) (htc : t < c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (hX : Measurable X)
    (hXW : ∀ᵐ o ∂P, (X o).1 ∈ fva2i_W ω ×ˢ fva2i_W ω)
    (f : ℝ × ℝ →ᵇ ℝ)
    (hid : ∀ m : ℕ, ∫ o, (f (X o).2 - fva2i_K1 ω a c t f (X o).1) * fva2i_cut2 ω m (X o).1 ∂P = 0) :
    ∫ o, f (X o).2 ∂P = ∫ o, fva2i_K1 ω a c t f (X o).1 ∂P := by
  have hfC : ∀ z, |f z| ≤ ‖f‖ := fun z => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm z
  have hKm := fva2i_K1_measurable ω a c t f.continuous.measurable
  have hm1 : Measurable (fun o => f (X o).2) := f.continuous.measurable.comp hX.snd
  have hm2 : Measurable (fun o => fva2i_K1 ω a c t f (X o).1) := hKm.comp hX.fst
  have hb2 : ∀ᵐ o ∂P, ‖fva2i_K1 ω a c t f (X o).1‖ ≤ ‖f‖ := hXW.mono fun o ho => by
    rw [Real.norm_eq_abs]; exact fva2i_K1_bound hCK ω hω1 hω2 a c t hat htc hfC _ ho
  have i1 : Integrable (fun o => f (X o).2) P :=
    Integrable.of_bound hm1.aestronglyMeasurable ‖f‖ (ae_of_all _ fun o => f.norm_coe_le_norm _)
  have i2 : Integrable (fun o => fva2i_K1 ω a c t f (X o).1) P :=
    Integrable.of_bound hm2.aestronglyMeasurable ‖f‖ hb2
  have hDCT := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun m o => (f (X o).2 - fva2i_K1 ω a c t f (X o).1) * fva2i_cut2 ω m (X o).1)
    (f := fun o => f (X o).2 - fva2i_K1 ω a c t f (X o).1) (fun _ => ‖f‖ + ‖f‖)
    (fun m => ((hm1.sub hm2).mul ((fva2i_cut2_cont ω m).measurable.comp hX.fst)).aestronglyMeasurable)
    (integrable_const _)
    (fun m => hb2.mono fun o ho => by
      obtain ⟨c0, c1⟩ : 0 ≤ fva2i_cut2 ω m (X o).1 ∧ fva2i_cut2 ω m (X o).1 ≤ 1 := by
        obtain ⟨a0, a1⟩ := fva2i_cut_mem ω m (X o).1.1
        obtain ⟨b0, b1⟩ := fva2i_cut_mem ω m (X o).1.2
        exact ⟨mul_nonneg a0 b0, by unfold fva2i_cut2; nlinarith⟩
      rw [norm_mul, Real.norm_eq_abs (fva2i_cut2 ω m (X o).1), abs_of_nonneg c0]
      calc ‖f (X o).2 - fva2i_K1 ω a c t f (X o).1‖ * fva2i_cut2 ω m (X o).1
          ≤ ‖f (X o).2 - fva2i_K1 ω a c t f (X o).1‖ * 1 := by gcongr
        _ ≤ ‖f‖ + ‖f‖ := by
          rw [mul_one]; exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) ho))
    (hXW.mono fun o ho => by
      have := (fva2i_cut2_tendsto ω _ ho).const_mul (f (X o).2 - fva2i_K1 ω a c t f (X o).1)
      simpa using this)
  have h0 : ∫ o, (f (X o).2 - fva2i_K1 ω a c t f (X o).1) ∂P = 0 :=
    tendsto_nhds_unique hDCT (by simp only [hid]; exact tendsto_const_nhds)
  rw [integral_sub i1 i2, sub_eq_zero] at h0
  exact h0

/-- **Lemma `lem:bi-integrated`, finite-dimensional form (one interior time).**
Hypotheses on the limit process `Z` (polar coordinates): measurable coordinates, `Z(s) ∈ W` a.s.
for `s ∈ (0,T)`, `|Z(s)| → 0` a.s. at `0` and `T` (from the endpoint assumption and continuity).
`hconv`: for rational `0 < a < c < T` and `t ∈ (a,c)` the laws of `((Zₙ(a), Zₙ(c)), Zₙ(t))`
converge weakly to that of `((Z(a), Z(c)), Z(t))` (continuous mapping from path-space weak
convergence along the subsequence). `hint`: the integrated bridge identity `eq:bi-integrated`
holds asymptotically for bounded continuous `f` and continuous compactly supported `g` with
support in `W × W`. Conclusion: the one-time laws of `Z` are those of the excursion,
`E f(Z t) = ∫_W f e_t` for all bounded continuous `f` (identifying the law of `Z(t)`). -/
theorem fva2i_integrated_one (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0))
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] (Pn : ∀ n, Measure (Ωn n))
    (Zn : ∀ n, ℝ → Ωn n → ℝ × ℝ)
    (hconv : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ t : ℝ, (a : ℝ) < t → t < c →
      ∀ F : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun n => ∫ o, F ((Zn n a o, Zn n c o), Zn n t o) ∂(Pn n)) atTop
          (𝓝 (∫ o, F ((Z a o, Z c o), Z t o) ∂P)))
    (hint : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ t : ℝ, (a : ℝ) < t → t < c →
      ∀ f : ℝ × ℝ →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g → HasCompactSupport g →
        tsupport g ⊆ fva2i_W ω ×ˢ fva2i_W ω →
        Tendsto (fun n => ∫ o, (f (Zn n t o) - fva2i_K1 ω a c t f (Zn n a o, Zn n c o)) *
          g (Zn n a o, Zn n c o) ∂(Pn n)) atTop (𝓝 0))
    (t : ℝ) (ht : t ∈ Ioo 0 T) (f : ℝ × ℝ →ᵇ ℝ) :
    ∫ o, f (Z t o) ∂P = ∫ p, f p * (fva2e_exc1 ω T t p.1 p.2 * p.1) ∂(fva2e_polar ω) := by
  have hfC : ∀ z, |f z| ≤ ‖f‖ := fun z => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm z
  refine fva2i_ident_one_gen hCK ω hω1 hω2 T P Z hZ hW h0 hT t ht f f.continuous.measurable
    ⟨_, hfC⟩ (fun a c ha hc hat htc => ?_)
  have hX : Measurable (fun o => ((Z a o, Z c o), Z t o)) :=
    ((hZ _).prodMk (hZ _)).prodMk (hZ _)
  have hXW : ∀ᵐ o ∂P, (Z a o, Z c o) ∈ fva2i_W ω ×ˢ fva2i_W ω := by
    filter_upwards [hW a ⟨ha, by linarith [ht.2]⟩, hW c ⟨by linarith [ht.1], hc⟩] with o h1 h2
    exact ⟨h1, h2⟩
  have hid : ∀ m : ℕ, ∫ o, (f (Z t o) - fva2i_K1 ω a c t f (Z a o, Z c o)) *
      fva2i_cut2 ω m (Z a o, Z c o) ∂P = 0 := fun m =>
    fva2i_integrated_limit hCK ω hω1 hω2 a c t hat htc P (fun o => ((Z a o, Z c o), Z t o)) Pn
      (fun n o => ((Zn n a o, Zn n c o), Zn n t o)) (hconv a c ha hc t hat htc) f
      (fva2i_cut2 ω m) (fva2i_cut2_cont ω m) (fva2i_cut2_hasCompactSupport ω m)
      (fva2i_cut2_tsupport_W ω m)
      (hint a c ha hc t hat htc f _ (fva2i_cut2_cont ω m) (fva2i_cut2_hasCompactSupport ω m)
        (fva2i_cut2_tsupport_W ω m))
  exact fva2i_integrated_remove_g hCK ω hω1 hω2 a c t hat htc P
    (fun o => ((Z a o, Z c o), Z t o)) hX hXW f hid

/-- **Lemma `lem:bi-integrated`, finite-dimensional form, measure version**: every
subsequential limit `Z` (in the sense of `fva2i_integrated_one`) has the excursion marginal
`e_t(z) dz` as the law of `Z(t)`, for every `t ∈ (0,T)`. -/
theorem fva2i_integrated_one_law (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) (T : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℝ → Ω → ℝ × ℝ) (hZ : ∀ t, Measurable (Z t))
    (hW : ∀ s ∈ Ioo 0 T, ∀ᵐ o ∂P, Z s o ∈ fva2i_W ω)
    (h0 : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[>] 0) (𝓝 0))
    (hT : ∀ᵐ o ∂P, Tendsto (fun s => (Z s o).1) (𝓝[<] T) (𝓝 0))
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] (Pn : ∀ n, Measure (Ωn n))
    (Zn : ∀ n, ℝ → Ωn n → ℝ × ℝ)
    (hconv : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ t : ℝ, (a : ℝ) < t → t < c →
      ∀ F : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun n => ∫ o, F ((Zn n a o, Zn n c o), Zn n t o) ∂(Pn n)) atTop
          (𝓝 (∫ o, F ((Z a o, Z c o), Z t o) ∂P)))
    (hint : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < T → ∀ t : ℝ, (a : ℝ) < t → t < c →
      ∀ f : ℝ × ℝ →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g → HasCompactSupport g →
        tsupport g ⊆ fva2i_W ω ×ˢ fva2i_W ω →
        Tendsto (fun n => ∫ o, (f (Zn n t o) - fva2i_K1 ω a c t f (Zn n a o, Zn n c o)) *
          g (Zn n a o, Zn n c o) ∂(Pn n)) atTop (𝓝 0))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    P.map (Z t) = (fva2e_polar ω).withDensity
      (fun p => ENNReal.ofReal (fva2e_exc1 ω T t p.1 p.2 * p.1)) :=
  fva2i_law_eq P (Z t) (hZ t) _ _ (fva2b_exc1_integrable ω hω1 hω2 T t ht.1 ht.2)
    (fva2i_exc1w_measurable ω T t) (fva2i_exc1w_nonneg ω hω1 hω2 T t ht.1 ht.2) fun f =>
    fva2i_integrated_one hCK ω hω1 hω2 T P Z hZ hW h0 hT Pn Zn hconv hint t ht f

end FV

