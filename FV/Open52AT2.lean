import FV.Open52AT1

/-!
# `fvq_StmtKDShift`, part 2: translation continuity of the wedge kernel `fvx_Kc`

* `fvqa_scheffe`: Scheffé's lemma, one-sided form (only `(f - F_n)⁺ → 0` is needed).
* `fvqa_shift_tendsto`: `K(G(w + ·), x - w, y - w) → K(G, x₀, y₀)` jointly as
  `(w, x, y) → (0, x₀, y₀)` (Cartesian density + translation invariance of Lebesgue measure).
* `fvqa_shift_unif`: uniformly on compact subsets of `W × W`.
-/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace FV

/-- Scheffé's lemma, one-sided form. -/
theorem fvqa_scheffe {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℝ} {f : α → ℝ}
    (hFi : ∀ᶠ n in l, Integrable (F n) μ) (hF0 : ∀ᶠ n in l, ∀ᵐ a ∂μ, 0 ≤ F n a)
    (hFint : ∀ᶠ n in l, ∫ a, F n a ∂μ = ∫ a, f a ∂μ)
    (hfi : Integrable f μ) (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => max (f a - F n a) 0) l (𝓝 0)) :
    Tendsto (fun n => ∫ a, |F n a - f a| ∂μ) l (𝓝 0) := by
  have hpos : Tendsto (fun n => ∫ a, max (f a - F n a) 0 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := l)
      (F := fun n a => max (f a - F n a) 0) (f := fun _ => (0:ℝ)) (fun a => |f a|)
      (hFi.mono fun n hn => ((hfi.sub hn).sup (integrable_zero _ _ μ)).aestronglyMeasurable)
      (hF0.mono fun n hn => hn.mono fun a ha => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (f a)]) (abs_nonneg _))
      hfi.abs hlim
    simpa using h
  have heq : ∀ᶠ n in l, ∫ a, |F n a - f a| ∂μ = 2 * ∫ a, max (f a - F n a) 0 ∂μ := by
    filter_upwards [hFi, hFint] with n hn hn'
    have hpt : ∀ a, |F n a - f a| = (F n a - f a) + 2 * max (f a - F n a) 0 := by
      intro a
      rcases le_total (F n a) (f a) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [hpt]
    have i1 : Integrable (fun a => F n a - f a) μ := hn.sub hfi
    have i2 : Integrable (fun a => 2 * max (f a - F n a) 0) μ :=
      ((hfi.sub hn).sup (integrable_zero _ _ μ)).const_mul 2
    rw [integral_add i1 i2, integral_sub hn hfi, hn', integral_const_mul]
    ring
  have := hpos.const_mul 2
  rw [mul_zero] at this
  exact this.congr' (heq.mono fun n hn => hn.symm)

/-- Joint continuity of the bridge density in endpoints and points. -/
lemma fvqa_brj_tendsto (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π)
    {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) {α : Type*} {L : Filter α} {X Y : α → ℝ × ℝ}
    {Z : α → Fin (j + 1) → ℝ × ℝ} {X₀ Y₀ : ℝ × ℝ} {Z₀ : Fin (j + 1) → ℝ × ℝ}
    (hX : Tendsto X L (𝓝 X₀)) (hY : Tendsto Y L (𝓝 Y₀))
    (hZ : ∀ i, Tendsto (fun t => Z t i) L (𝓝 (Z₀ i)))
    (hX₀ : X₀ ∈ fva2i_W ω) (hY₀ : Y₀ ∈ fva2i_W ω) (hZ₀ : ∀ i, Z₀ i ∈ fva2i_W ω) :
    Tendsto (fun t => fvx_brj ω τ ((X t, Y t), (a, b)) (Z t)) L
      (𝓝 (fvx_brj ω τ ((X₀, Y₀), (a, b)) Z₀)) := by
  obtain ⟨hpos, -⟩ := hCK ω hω1 hω2
  have hτl : τ 0 ≤ τ (Fin.last j) := hτ.monotone (Fin.zero_le _)
  have f1 : ∀ {g : α → ℝ × ℝ} {g₀ : ℝ × ℝ}, Tendsto g L (𝓝 g₀) →
      Tendsto (fun t => (g t).1) L (𝓝 g₀.1) := fun h => (continuous_fst.tendsto _).comp h
  have f2 : ∀ {g : α → ℝ × ℝ} {g₀ : ℝ × ℝ}, Tendsto g L (𝓝 g₀) →
      Tendsto (fun t => (g t).2) L (𝓝 g₀.2) := fun h => (continuous_snd.tendsto _).comp h
  have hd := hpos (b - a) (by linarith) X₀ Y₀ hX₀ hY₀
  have c1 := fva2i_qpol_tendsto ω hω1 hω2 (τ 0 - a) (by linarith) hX₀.1 (hZ₀ 0).1
    (f1 hX) (f2 hX) (f1 (hZ 0)) (f2 (hZ 0))
  have c2 := fva2i_qpol_tendsto ω hω1 hω2 (b - τ (Fin.last j)) (by linarith) (hZ₀ _).1 hY₀.1
    (f1 (hZ (Fin.last j))) (f2 (hZ (Fin.last j))) (f1 hY) (f2 hY)
  have c3 := fva2i_qpol_tendsto ω hω1 hω2 (b - a) (by linarith) hX₀.1 hY₀.1
    (f1 hX) (f2 hX) (f1 hY) (f2 hY)
  have cm : Tendsto (fun t => fva2b_mid ω τ (Z t)) L (𝓝 (fva2b_mid ω τ Z₀)) := by
    unfold fva2b_mid
    exact tendsto_finsetProd _ fun i _ => fva2i_qpol_tendsto ω hω1 hω2 _
      (sub_pos.2 (hτ (by exact Fin.castSucc_lt_succ))) (hZ₀ _).1 (hZ₀ _).1
      (f1 (hZ _)) (f2 (hZ _)) (f1 (hZ _)) (f2 (hZ _))
  have cp : Tendsto (fun t => ∏ i, (Z t i).1) L (𝓝 (∏ i, (Z₀ i).1)) :=
    tendsto_finsetProd _ fun i _ => f1 (hZ i)
  unfold fvx_brj
  exact (((c1.mul cm).mul c2).div c3 hd.ne').mul cp

lemma fvqa_shift_meas {j : ℕ} {G : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hG : Measurable G) (w : ℝ × ℝ) :
    Measurable (fun u : Fin (j + 1) → ℝ × ℝ => G fun i => w + u i) :=
  hG.comp (Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply i))

/-- The translated kernel as an integral against the translated Cartesian density. -/
lemma fvqa_Kc_shift_eq (ω : ℝ) (hω2 : ω < π) {j : ℕ} (τ : Fin (j + 1) → ℝ) (a b : ℝ)
    {G : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hG : Measurable G) (w x y : ℝ × ℝ) :
    fvx_Kc ω τ a b (fun u => G fun i => w + u i) (x - w) (y - w) =
      ∫ v, G v * fvqa_k ω τ a b (x - w) (y - w) (fun i => v i - w) := by
  rw [fvqa_Kc_eq ω hω2 τ a b (fvqa_shift_meas hG w),
    ← integral_sub_right_eq_self (μ := volume) _ (fun _ : Fin (j + 1) => w)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [Pi.sub_apply, add_sub_cancel]
  rfl

/-- **Joint translation continuity** of the wedge kernel at `(0, x₀, y₀)`. -/
theorem fvqa_shift_tendsto (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) {G : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ z, |G z| ≤ C) (p₀ : (ℝ × ℝ) × (ℝ × ℝ)) (hp₀ : p₀ ∈ fvx_Wc ω ×ˢ fvx_Wc ω) :
    Tendsto (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        fvx_Kc ω τ a b (fun u => G fun i => q.1 + u i) (q.2.1 - q.1) (q.2.2 - q.1))
      (𝓝 ((0 : ℝ × ℝ), p₀)) (𝓝 (fvx_Kc ω τ a b G p₀.1 p₀.2)) := by
  set l := 𝓝 ((0 : ℝ × ℝ), p₀) with hl
  set Fq : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → (Fin (j + 1) → ℝ × ℝ) → ℝ := fun q v =>
    fvqa_k ω τ a b (q.2.1 - q.1) (q.2.2 - q.1) (fun i => v i - q.1) with hFq
  set k₀ := fvqa_k ω τ a b p₀.1 p₀.2 with hk₀
  have hx : Tendsto (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.1 - q.1) l (𝓝 p₀.1) := by
    have := ((continuous_fst.comp continuous_snd).tendsto ((0 : ℝ × ℝ), p₀)).sub
      (continuous_fst.tendsto ((0 : ℝ × ℝ), p₀))
    simpa using this
  have hy : Tendsto (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.2 - q.1) l (𝓝 p₀.2) := by
    have := ((continuous_snd.comp continuous_snd).tendsto ((0 : ℝ × ℝ), p₀)).sub
      (continuous_fst.tendsto ((0 : ℝ × ℝ), p₀))
    simpa using this
  have hev : ∀ᶠ q in l, q.2.1 - q.1 ∈ fvx_Wc ω ∧ q.2.2 - q.1 ∈ fvx_Wc ω :=
    (hx.eventually ((fvx_Wc_open ω).mem_nhds hp₀.1)).and
      (hy.eventually ((fvx_Wc_open ω).mem_nhds hp₀.2))
  have hmass : ∀ᶠ q in l, Integrable (Fq q) ∧ ∫ v, Fq q v = 1 ∧ ∀ v, 0 ≤ Fq q v := by
    filter_upwards [hev] with q hq
    obtain ⟨m1, m2⟩ := fvqa_k_mass hCK ω hω1 hω2 τ hτ a b ha hb _ _ hq.1 hq.2
    refine ⟨m1.comp_sub_right (fun _ => q.1), ?_, fun v =>
      fvqa_k_nonneg hCK ω hω1 hω2 τ hτ a b ha hb _ _ hq.1 hq.2 _⟩
    rw [← m2]
    exact integral_sub_right_eq_self (μ := volume) _ (fun _ : Fin (j + 1) => q.1)
  have m₀ := fvqa_k_mass hCK ω hω1 hω2 τ hτ a b ha hb _ _ hp₀.1 hp₀.2
  have hlim : ∀ v, Tendsto (fun q => max (k₀ v - Fq q v) 0) l (𝓝 0) := by
    intro v
    by_cases hv : v ∈ univ.pi fun _ : Fin (j + 1) => fvx_Wc ω
    · have hvi : ∀ i, v i ∈ fvx_Wc ω := fun i => hv i (mem_univ i)
      have hti : ∀ i, Tendsto (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => v i - q.1) l
          (𝓝 (v i)) := fun i => by
        have := (tendsto_const_nhds (x := v i) (f := l)).sub
          (continuous_fst.tendsto (((0 : ℝ × ℝ), p₀) : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))))
        simpa using this
      have hevi : ∀ᶠ q in l, (fun i => v i - q.1) ∈ univ.pi fun _ : Fin (j + 1) => fvx_Wc ω := by
        have : ∀ᶠ q in l, ∀ i, v i - q.1 ∈ fvx_Wc ω :=
          eventually_all.2 fun i => (hti i).eventually ((fvx_Wc_open ω).mem_nhds (hvi i))
        exact this.mono fun q hq i _ => hq i
      have hT : Tendsto (fun q => Fq q v) l (𝓝 (k₀ v)) := by
        rw [hk₀, fvqa_k, indicator_of_mem hv]
        refine Tendsto.congr' (hevi.mono fun q hq => (indicator_of_mem hq _).symm) ?_
        unfold fvqa_k0
        have hpx := (polarCoord.continuousAt hp₀.1.1).tendsto.comp hx
        have hpy := (polarCoord.continuousAt hp₀.2.1).tendsto.comp hy
        have hpz : ∀ i, Tendsto (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
            polarCoord (v i - q.1)) l (𝓝 (polarCoord (v i))) := fun i =>
          (polarCoord.continuousAt (hvi i).1).tendsto.comp (hti i)
        have hbrj := fvqa_brj_tendsto hCK ω hω1 hω2 τ hτ a b ha hb hpx hpy hpz hp₀.1.2 hp₀.2.2
          (fun i => (hvi i).2)
        have hden : Tendsto (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
            ∏ i, (polarCoord (v i - q.1)).1) l (𝓝 (∏ i, (polarCoord (v i)).1)) :=
          tendsto_finsetProd _ fun i _ => (continuous_fst.tendsto _).comp (hpz i)
        exact hbrj.div hden (Finset.prod_ne_zero_iff.2 fun i _ => (hvi i).2.1.ne')
      have := (tendsto_const_nhds (x := k₀ v)).sub hT |>.max (tendsto_const_nhds (x := (0:ℝ)))
      simpa using this
    · have h0 : k₀ v = 0 := by rw [hk₀, fvqa_k, indicator_of_notMem hv]
      refine tendsto_const_nhds.congr' (hmass.mono fun q hq => ?_)
      show (0 : ℝ) = max (k₀ v - Fq q v) 0
      rw [h0, zero_sub, max_eq_right (by linarith [hq.2.2 v])]
  have hL1 := fvqa_scheffe (hmass.mono fun q h => h.1) (hmass.mono fun q h => ae_of_all _ h.2.2)
    (hmass.mono fun q h => by rw [h.2.1, m₀.2]) m₀.1 (ae_of_all _ hlim)
  have := fva2i_tendsto_integral_of_L1 (hmass.mono fun q h => h.1) m₀.1 hL1
    hG.aestronglyMeasurable hC
  rw [fvqa_Kc_eq ω hω2 τ a b hG p₀.1 p₀.2]
  exact this.congr fun q => (fvqa_Kc_shift_eq ω hω2 τ a b hG q.1 q.2.1 q.2.2).symm

/-- **Translation continuity of the wedge kernel, uniform on compacts of `W × W`.** -/
theorem fvqa_shift_unif (hCK : Imported.WedgeKernelCK) (ω : ℝ) (hω1 : π / 2 < ω)
    (hω2 : ω < π) {j : ℕ} (τ : Fin (j + 1) → ℝ) (hτ : StrictMono τ) (a b : ℝ) (ha : a < τ 0)
    (hb : τ (Fin.last j) < b) {G : (Fin (j + 1) → ℝ × ℝ) → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ z, |G z| ≤ C) {K : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K)
    (hKW : K ⊆ fvx_Wc ω ×ˢ fvx_Wc ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), ∀ p ∈ K,
      |fvx_Kc ω τ a b (fun u => G fun i => w + u i) (p.1 - w) (p.2 - w) -
        fvx_Kc ω τ a b G p.1 p.2| < ε := by
  refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
  have T := fvqa_shift_tendsto hCK ω hω1 hω2 τ hτ a b ha hb hG hC p (hKW hp)
  have h1 := (Metric.tendsto_nhds.1 T) (ε / 2) (by linarith)
  have hg : Tendsto (fun z : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => ((0 : ℝ × ℝ), z.2))
      (𝓝 ((0 : ℝ × ℝ), p)) (𝓝 ((0 : ℝ × ℝ), p)) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ (by simp)
  have h2 := hg.eventually h1
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [zero_add, sub_zero, Real.dist_eq] at hz1 hz2
  rw [abs_sub_lt_iff] at hz1 hz2 ⊢
  constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]

end FV
