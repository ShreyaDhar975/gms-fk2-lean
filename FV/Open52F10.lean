import FV.Open52F9

/-!
# FV §15 (`fvf_Core52`), part F10: the good set `G`, the deterministic input `hdet` of
`fvqc_reg_prob`, and the bound on `P(Gᶜ)`

`S = C([0,1]) × (Fin 1 → ℝ³)` (path, mark of the single window). `fvqf_G` is the set of points
whose mark `(s, e, d)` has `d ∈ {1,2}`, `s < e`, `θ∞ ∈ interior Sθ` and the robust cone
condition `fvqf_ConeOK`.

* `fvqf_hdet`: the deterministic sequential property in the form required by
  `fvqc_reg_prob`, with `Reg n = fvqc_Reg n … ∪ (E_n)ᶜ` (from `fvqf_det_all` by extraction).
* `fvqf_Gc_le`: if `ν` has first marginal `PW` and is carried by the graph of the continuum mark,
  then `ν(Gᶜ)` is bounded by the failure probabilities of regularity and of the three stages.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- The good set. -/
def fvqf_G (Sθ : Set fvqc_Θ) (t R b α bl : ℝ) (K₀ : Set (ℝ × ℝ)) :
    Set (fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ)) :=
  {z | ((z.2 0).2.2 = 1 ∨ (z.2 0).2.2 = 2) ∧ (z.2 0).1 < (z.2 0).2.1 ∧
    fvqf_thetaLim z.1 (z.2 0).1 (z.2 0).2.1 (fvqf_hb (z.2 0)) ∈ interior Sθ ∧
    fvqf_ConeOK z.1 (z.2 0).1 (z.2 0).2.1 (fvqf_hb (z.2 0)) t R b α bl K₀}

/-- The observable: path and mark. -/
def fvqf_f (ψ : ℕ → ℕ) (win : ℝ × ℝ × ℝ) (k : ℕ) (X : Seq) : fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ) :=
  (fvt_W (ψ k) X, fun _ => fvt_flexMark (ψ k) X win)

lemma fvqf_f_meas (ψ : ℕ → ℕ) (win : ℝ × ℝ × ℝ) (k : ℕ) : Measurable (fvqf_f ψ win k) := by
  have hW : Measurable (fvt_W (ψ k)) := by
    have : fvt_W (ψ k) = fun X => fvf_Ψ (fvf_Zn2 (ψ k) X) := funext (fvf_W_eq (ψ k))
    rw [this]
    exact fvf_Ψ_continuous.measurable.comp (fvf_Zn2_measurable _)
  exact hW.prodMk (measurable_pi_iff.2 fun _ => fvg_cp_measurable_flexMark _ _)

/-- The regular event extended by the complement of `E_n` (a `ℚ_n`-null set). -/
def fvqf_Reg' (win : ℝ × ℝ × ℝ) (t R b α ν : ℝ) (Sθ : Set fvqc_Θ) (K₀ : Set (ℝ × ℝ)) (bl : ℝ)
    (n : ℕ) : Set Seq :=
  fvqc_Reg n win t R b α ν Sθ K₀ bl ∪ (EmptyEvent n)ᶜ

/-- **`hdet` for `fvqc_reg_prob`.** -/
theorem fvqf_hdet {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win)
    (hoff : ∀ n, 1 ≤ n → fvqc_offLattice n win.2.2) {t R b α ν ν'' bl : ℝ}
    {Sθ : Set fvqc_Θ} {K₀ : Set (ℝ × ℝ)} (ht : 1 / 2 < t) (ht1 : t < 1) (hα : 0 < α)
    (hb : 0 < b) (hν0 : 0 ≤ ν) (hνν : ν'' < ν) (hν''2 : ν'' < 1 / 2) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    ∀ (m : ℕ → ℕ) (ω : ℕ → Seq) (s : fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ)),
      Tendsto m atTop atTop → s ∈ fvqf_G Sθ t R b α bl K₀ →
      Tendsto (fun j => fvqf_f ψ win (m j) (ω j)) atTop (𝓝 s) →
      ∀ᶠ j in atTop, ω j ∈ fvqf_Reg' win t R b α ν Sθ K₀ bl (ψ (m j)) ∨
        ω j ∈ fvqc_badF2 (ψ (m j)) ν'' ∨ ¬ VC.NF (ω j) := by
  intro m ω s hm hs hconv
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hne
  simp only [not_or, not_not] at hφP
  obtain ⟨hd, hse, hθ, hOK⟩ := hs
  have hφt := hφ.tendsto_atTop
  have hn : Tendsto (fun j => ψ (m (φ j))) atTop atTop :=
    hψ.tendsto_atTop.comp (hm.comp hφt)
  have hc := hconv.comp hφt
  have hW : Tendsto (fun j => fvt_W (ψ (m (φ j))) (ω (φ j))) atTop (𝓝 s.1) :=
    (continuous_fst.tendsto s).comp hc
  have hmk : Tendsto (fun j => fvt_flexMark (ψ (m (φ j))) (ω (φ j)) win) atTop
      (𝓝 ((s.2 0).1, (s.2 0).2.1, (s.2 0).2.2)) :=
    ((continuous_apply 0).comp continuous_snd |>.tendsto s).comp hc
  have hReg := fvqf_det_all (n := fun j => ψ (m (φ j))) (ω := fun j => ω (φ j)) hw hoff
    (Sθ := Sθ) (K₀ := K₀) ht ht1 hα hb hν0 hνν hν''2 hn (fun j => (hφP j).2.2)
    (fun j => by
      have := (hφP j).1
      simp only [fvqf_Reg', mem_union, mem_compl_iff, not_or, not_not] at this
      exact this.2)
    (fun j => (hφP j).2.1) hse hd hOK hθ hW hmk
  obtain ⟨j, hj⟩ := hReg.exists
  have := (hφP j).1
  simp only [fvqf_Reg', mem_union, not_or] at this
  exact this.1 hj

/-- **The bound on `ν(Gᶜ)`.** -/
theorem fvqf_Gc_le (PW : Measure (fvx_E 1)) (k₀ : ℕ)
    (ν : Measure (fvx_E 1 × (Fin 1 → ℝ × ℝ × ℝ)))
    (hmarg : ν.map Prod.fst = PW)
    (hgraph : ν {z | z.2 ≠ fun _ => fvt_contMark z.1 (fvqf_win k₀)} = 0)
    {β η t R bl α : ℝ} (ht : 1 / 2 < t) (hbl : 0 < bl) (hα : 0 < α) :
    ν (fvqf_G (fvqf_Sθ β η) t R (bl / 2) α bl (Icc R⁻¹ R ×ˢ Icc R⁻¹ R))ᶜ ≤
      PW {w | ¬ fvqf_Rg w} +
      PW {w | ¬ fvqf_St1 (fvqf_Sθ β η) (w, fvt_contMark w (fvqf_win k₀))} +
      PW {w | ¬ fvqf_St2 t R bl (w, fvt_contMark w (fvqf_win k₀))} +
      PW {w | fvqf_St2 t R bl (w, fvt_contMark w (fvqf_win k₀)) ∧
        ¬ fvqf_St3 t (bl / 2) α (w, fvt_contMark w (fvqf_win k₀))} := by
  set cm := fun w : fvx_E 1 => fvt_contMark w (fvqf_win k₀)
  set Bad : Set (fvx_E 1) := {w | ¬ fvqf_Rg w} ∪
      {w | ¬ fvqf_St1 (fvqf_Sθ β η) (w, cm w)} ∪ {w | ¬ fvqf_St2 t R bl (w, cm w)} ∪
      {w | fvqf_St2 t R bl (w, cm w) ∧ ¬ fvqf_St3 t (bl / 2) α (w, cm w)} with hBad
  have hsub : (fvqf_G (fvqf_Sθ β η) t R (bl / 2) α bl (Icc R⁻¹ R ×ˢ Icc R⁻¹ R))ᶜ ⊆
      {z | z.2 ≠ fun _ => cm z.1} ∪ Prod.fst ⁻¹' Bad := by
    intro z hz
    by_contra hcon
    simp only [mem_union, mem_setOf_eq, not_or, not_not, mem_preimage, hBad,
      not_and, not_not] at hcon
    obtain ⟨hz2, ⟨⟨hR, h1⟩, h2⟩, h3⟩ := hcon
    apply hz
    have hm : z.2 0 = cm z.1 := by rw [hz2]
    obtain ⟨-, hd, hse, -, -⟩ := fvqf_reg_mark hR k₀
    have hx : ((z.1, z.2 0) : fvx_E 1 × (ℝ × ℝ × ℝ)) = (z.1, cm z.1) := by rw [hm]
    refine ⟨by rw [hm]; exact hd, by rw [hm]; exact hse, ?_, ?_⟩
    · have := h1; rw [← hx] at this; exact this
    · have h3' := h3 h2
      rw [← hx] at h2 h3'
      exact fvqf_coneOK_of_st ht hbl hα h2 h3'
  calc ν (fvqf_G (fvqf_Sθ β η) t R (bl / 2) α bl (Icc R⁻¹ R ×ˢ Icc R⁻¹ R))ᶜ
      ≤ ν ({z | z.2 ≠ fun _ => cm z.1} ∪ Prod.fst ⁻¹' Bad) := measure_mono hsub
    _ ≤ ν {z | z.2 ≠ fun _ => cm z.1} + ν (Prod.fst ⁻¹' Bad) := measure_union_le _ _
    _ = ν (Prod.fst ⁻¹' Bad) := by rw [hgraph, zero_add]
    _ ≤ (ν.map Prod.fst) Bad := Measure.le_map_apply measurable_fst.aemeasurable _
    _ = PW Bad := by rw [hmarg]
    _ ≤ _ := by
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measure_union_le _ _

end FV
