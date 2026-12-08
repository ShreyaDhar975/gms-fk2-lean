import FV.BulkDefs
import FV.TransferDefs
import FV.EndpointCount

/-!
# FV §15: proof of Theorem 1.1 (`thm:finite-path`) from Proposition 48 and the bulk
integrated bridge estimate

Source: `source/finite_volume_proof_reviewed.tex` l.5262–5456.

* `fvf_Φ`, `fvf_Ψ`: the homeomorphism `C([0,1]) ≅ C([0,2])`, `Φ w (t) = √2 w(1 - t/2)`,
  `Ψ z (s) = z(2 - 2s)/√2`; `fvf_Zn2_eq`: the exact identity `Zⁿ(t) = √2 Wₙ(1 - t/2)`
  (l.5450), valid for every word.
* `fvf_law p n`: the law of `Zⁿ|_{[0,2]}` under `ℚₙ`; `fvf_lawP` as a probability measure.
* `fvf_Core52 p`: the bulk integrated bridge estimate of §15 (l.5276–5445): along every
  subsequence on which the laws of `Zⁿ` converge, the integrated bridge expression
  `eq:bi-integrated` (finite-dimensional test functionals, quadrant killed `Σ`-bridge kernel
  `fvx_KD`) tends to `0`.
* **`fv_thm_finite_path_of_core`**: Theorem 1.1 from Lemma 4 (`fvx_integrated_quadrant`),
  Proposition 48 (`fvt_Stmt48`, hypothesis), existence of the duration-one excursion law
  (hypothesis), and `fvf_Core52`.

The remaining steps of the paper's proof are proved here: tightness of `Zⁿ` from that of `Wₙ`
(continuous image), interior positivity of every subsequential limit (`P ≪ 𝖤` from result 48
and interior positivity of the excursion marginals), convergence of the endpoints to `0` in
probability (portmanteau + `P ≪ 𝖤`; no discrete identity `D(2n) = 0` is needed), the
passage from subsequential to full-sequence statements (Prokhorov), and the final weak
convergence. Since the integrated criterion is applied directly to `Zⁿ` on `[0,2]`, the
paper's last step ("reversibility of the excursion and Brownian scaling", l.5452) is not
needed. DEVIATION: the bulk estimate is stated in the forward coordinates of `Zⁿ` (time
`[0,2]`), not the backwards coordinates of `Wₙ`; the two are equivalent by the exact identity
`fvf_Zn2_eq` together with time-reversal symmetry and Brownian scaling of the killed bridge
kernel (not formalized).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal

noncomputable section

namespace FV

/-- `t ↦ 1 - t/2`, `[0,2] → [0,1]`. -/
def fvf_rev21 : C(Icc (0 : ℝ) 2, Icc (0 : ℝ) 1) :=
  ⟨fun t => ⟨1 - t.1 / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩

/-- `s ↦ 2 - 2s`, `[0,1] → [0,2]`. -/
def fvf_rev12 : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 2) :=
  ⟨fun s => ⟨2 - 2 * s.1, by constructor <;> linarith [s.2.1, s.2.2]⟩, by fun_prop⟩

/-- `Φ w (t) = √2 w(1 - t/2)`. -/
def fvf_Φ (w : fvx_E 1) : fvx_E 2 := Real.sqrt 2 • w.comp fvf_rev21

/-- `Ψ z (s) = z(2 - 2s)/√2`. -/
def fvf_Ψ (z : fvx_E 2) : fvx_E 1 := (Real.sqrt 2)⁻¹ • z.comp fvf_rev12

lemma fvf_Φ_continuous : Continuous fvf_Φ :=
  (continuous_const_smul _).comp (ContinuousMap.continuous_precomp fvf_rev21)

lemma fvf_Ψ_continuous : Continuous fvf_Ψ :=
  (continuous_const_smul _).comp (ContinuousMap.continuous_precomp fvf_rev12)

lemma fvf_sqrt2 : Real.sqrt 2 ≠ 0 := by positivity

lemma fvf_ΦΨ (z : fvx_E 2) : fvf_Φ (fvf_Ψ z) = z := by
  ext t <;>
  · simp only [fvf_Φ, fvf_Ψ, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ fvf_sqrt2, one_mul]
    congr 2
    apply Subtype.ext
    simp [fvf_rev21, fvf_rev12]; ring

lemma fvf_ΨΦ (w : fvx_E 1) : fvf_Ψ (fvf_Φ w) = w := by
  ext t <;>
  · simp only [fvf_Φ, fvf_Ψ, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ fvf_sqrt2, one_mul]
    congr 2
    apply Subtype.ext
    simp [fvf_rev21, fvf_rev12]; ring

lemma fvf_ev_Φ (w : fvx_E 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    fvx_ev two_pos s (fvf_Φ w) = Real.sqrt 2 • fvx_ev one_pos (1 - s / 2) w := by
  have h1 : 1 - s / 2 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hs.1, hs.2]
  simp only [fvx_ev, fvf_Φ, ContinuousMap.smul_apply, ContinuousMap.comp_apply]
  congr 2
  apply Subtype.ext
  simp [fvf_rev21, projIcc_of_mem _ hs, projIcc_of_mem _ h1]

/-- The exact identity `Zⁿ(t) = √2 Wₙ(1 - t/2)` (l.5450). -/
lemma fvf_Zn2_eq (n : ℕ) (X : Sheffield.Seq) : fvf_Zn2 n X = fvf_Φ (fvt_W n X) := by
  have key : ∀ t : Icc (0 : ℝ) 2, fvf_Zn2 n X t = fvf_Φ (fvt_W n X) t := by
    intro t
    simp only [fvf_Zn2, fvf_Φ, fvt_W, GMS.ZnPath, ContinuousMap.comp_apply,
      ContinuousMap.smul_apply, GMS.LmapC, ContinuousMap.coe_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Sheffield.rescaledPath, GMS.Lmap]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : (Real.sqrt (n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hn0)
    have e2 : (Real.sqrt ((2 * n : ℕ) : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (by push_cast; positivity))
    rw [Sheffield.rescaledPath_apply _ e1, Sheffield.rescaledPath_apply _ e2, GMS.Lmap_smul,
      GMS.Lmap_smul, smul_smul]
    have ht : ((fvt_lin 1 (-1) (fvf_rev21 t) : Icc (-1 : ℝ) 1) : ℝ) = (t : ℝ) / 2 := by
      have : (t : ℝ) / 2 ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [t.2.1, t.2.2]
      simp only [fvt_lin, fvf_rev21, ContinuousMap.coe_mk]
      rw [show (1 : ℝ) + -1 * (1 - (t : ℝ) / 2) = t / 2 by ring, projIcc_of_mem _ this]
    have hs2 : Real.sqrt ((2 * n : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt n := by
      push_cast; exact Real.sqrt_mul (by norm_num) _
    rw [ht, hs2]
    congr 1
    · field_simp
    · congr 1
      simp only [fvf_incl02, ContinuousMap.coe_mk, inv_pow, Real.sq_sqrt hn0.le,
        mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      field_simp
  exact ContinuousMap.ext key

lemma fvf_W_eq (n : ℕ) (X : Sheffield.Seq) : fvt_W n X = fvf_Ψ (fvf_Zn2 n X) := by
  rw [fvf_Zn2_eq, fvf_ΨΦ]

lemma fvf_Zn2_measurable (n : ℕ) : Measurable (fvf_Zn2 n) :=
  (ContinuousMap.continuous_precomp fvf_incl02).measurable.comp
    ((ContinuousMap.continuous_postcomp GMS.LmapC).measurable.comp
      (Sheffield.Proved.BM.measurable_rescaledPath _ 2))

/-- The law of `Zⁿ|_{[0,2]}` under `ℚₙ`. -/
def fvf_law (p : unitInterval) (n : ℕ) : Measure (fvx_E 2) := (fvt_Q p n).map (fvf_Zn2 n)

lemma fvf_law_prob (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) :
    IsProbabilityMeasure (fvf_law p n) := by
  have : IsProbabilityMeasure (fvt_Q p n) := cond_isProbabilityMeasure (fve_ep_u_pos p hp n)
  exact (Measure.isProbabilityMeasure_map_iff (fvf_Zn2_measurable n).aemeasurable).2 inferInstance

/-- The law of `Zⁿ|_{[0,2]}` under `ℚₙ`, as a probability measure. -/
def fvf_lawP (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) : ProbabilityMeasure (fvx_E 2) :=
  ⟨fvf_law p n, fvf_law_prob p hp n⟩

/-- **The bulk integrated bridge estimate of §15** (l.5276–5445; uses results 44, 45, 49, 50,
51, 13, U7, U8): along every subsequence on which the laws of `Zⁿ` under `ℚₙ` converge, the
integrated bridge expression `eq:bi-integrated` tends to `0`, for rational `0 < a < c < 2`,
bounded continuous finite-dimensional functionals `F` of `Z|_{[a,c]}`, and continuous
compactly supported `g` on `D × D`. (Forward coordinates; see the module docstring.) -/
def fvf_Core52 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E 2),
    Tendsto (fun k => fvf_lawP p (hp1.trans (by norm_num)) (ψ k)) atTop (𝓝 ν) →
    ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < 2 → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ),
      StrictMono τ → (a : ℝ) < τ 0 → τ (Fin.last j) < c →
      ∀ F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g →
        HasCompactSupport g →
        tsupport g ⊆ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) →
        Tendsto (fun k => ∫ f, (F (fun i => fvx_ev two_pos (τ i) f) -
          fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F (fvx_ev two_pos a f)
            (fvx_ev two_pos c f)) * g (fvx_ev two_pos a f, fvx_ev two_pos c f)
              ∂(fvf_law p (ψ k))) atTop (𝓝 0)

/-- Subsequence principle: for a tight sequence of laws, a sequence converges to `L` as soon
as it does along every subsequence on which the laws converge. -/
lemma fvf_tendsto_of_subseq {β : Type*} [TopologicalSpace β] (μn : ℕ → ProbabilityMeasure (fvx_E 2))
    (htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E 2)) : Measure (fvx_E 2)) | μ ∈ range μn})
    (a : ℕ → β) (L : β)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E 2),
      Tendsto (μn ∘ ψ) atTop (𝓝 ν) → Tendsto (a ∘ ψ) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  by_contra hne
  obtain ⟨U, hU, hfr⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
  obtain ⟨φ, hφ, hφU⟩ := extraction_of_frequently_atTop hfr
  have hK : IsCompact (closure (range μn)) := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ν, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := μn ∘ φ)
    (fun n => subset_closure (mem_range_self _))
  have := h (φ ∘ ψ) (hφ.comp hψ) ν hlim
  obtain ⟨k, hk⟩ := (this.eventually hU).exists
  exact hφU (ψ k) hk

/-- Interior marginals and endpoints of the duration-one quadrant excursion. -/
lemma fvf_E_props {p : unitInterval} {hp0 : 0 < (p : ℝ)} {hp1 : (p : ℝ) < 1 / 2}
    {E : Measure (fvx_E 1)} (hE : fvt_IsE p hp0 hp1 E) :
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ᵐ w ∂E, fvx_ev one_pos s w ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∧
      ∀ᵐ w ∂E, fvx_ev one_pos 0 w = 0 ∧ fvx_ev one_pos 1 w = 0 := by
  set e := fvx_whiteH p hp0 hp1
  have hmΦ : Measurable (fvx_Φ e 1) := (fvx_Φ_continuous e 1).measurable
  have he0 : ∀ x, e x = 0 → x = 0 := fun x hx => by
    rw [← fvx_whiteH_zero p hp0 hp1] at hx; exact e.injective hx
  constructor
  · intro s hs
    have hω2 := (fvx_omega_range p hp0 hp1).2
    let τ : Fin 1 → ℝ := fun _ => s
    have hτ : StrictMono τ := fun i j hij => absurd hij (by simp [Subsingleton.elim i j])
    have hlaw := hE.2 0 τ hτ hs.1 hs.2
    have hmev : Measurable fun f : fvx_E 1 => fun i : Fin 1 => fvx_ev one_pos (τ i) f :=
      Measurable.of_eval fun i => fvx_ev_measurable one_pos _
    have hset : MeasurableSet {z : Fin 1 → ℝ × ℝ | z 0 ∈ fvx_Wc (fvx_omega p)} :=
      (fvx_Wc_open _).measurableSet.preimage (measurable_pi_apply 0)
    -- the excursion marginal is carried by `W`
    have hexc : ∀ᵐ z ∂(fvx_excLaw (fvx_omega p) 1 τ), z 0 ∈ fvx_Wc (fvx_omega p) := by
      have hm : Measurable (fun z : Fin 1 → ℝ × ℝ => fun i => polarCoord.symm (z i)) :=
        Measurable.of_eval fun i => fvx_polarSymm_measurable.comp (measurable_pi_apply i)
      rw [fvx_excLaw, ae_map_iff hm.aemeasurable hset]
      have hac : fvx_excPolar (fvx_omega p) 1 τ ≪ fvx_pi (fvx_omega p) 0 :=
        withDensity_absolutelyContinuous _ _
      filter_upwards [hac.ae_le (fvx_pi_ae (fvx_omega p) 0)] with z hz
      exact ⟨polarCoord.map_target (fvx_W_target _ hω2 (hz 0)),
        by rw [mem_preimage, fvx_polar_symm_W _ hω2 (hz 0)]; exact hz 0⟩
    rw [← hlaw, ae_map_iff hmev.aemeasurable hset] at hexc
    have := ae_of_ae_map hmΦ.aemeasurable hexc
    filter_upwards [this] with w hw
    have hw' : e (fvx_ev one_pos s w) ∈ fvx_Wc (fvx_omega p) := by
      simpa [τ, fvx_ev_Φ] using hw
    exact (fvx_whiteH_quadrant p hp0 hp1 _).2 hw'
  · have := ae_of_ae_map hmΦ.aemeasurable hE.1
    filter_upwards [this] with w hw
    rw [fvx_ev_Φ, fvx_ev_Φ] at hw
    exact ⟨he0 _ hw.1, he0 _ hw.2⟩

/-- **Theorem 1.1 (`thm:finite-path`)** from Lemma 4, Proposition 48, existence of the
duration-one excursion, and the bulk integrated bridge estimate `fvf_Core52`. -/
theorem fv_thm_finite_path_of_core (hCK : Imported.WedgeKernelCK) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (h48 : fvt_Stmt48 p hp0 hp1)
    (hE : ∃ E : Measure (fvx_E 1), IsProbabilityMeasure E ∧ fvt_IsE p hp0 hp1 E)
    (hcore : fvf_Core52 p hp0 hp1) : fvf_StmtThm11 p hp0 hp1 := by
  obtain ⟨E, -, hEx⟩ := hE
  obtain ⟨hT, hAC, -⟩ := h48 E hEx
  obtain ⟨hEint, hEend⟩ := fvf_E_props hEx
  have hp : (p : ℝ) < 1 := hp1.trans (by norm_num)
  set μn : ℕ → ProbabilityMeasure (fvx_E 2) := fvf_lawP p hp with hμn
  have hint_eq : ∀ n (F : fvx_E 2 → ℝ), Continuous F →
      ∫ f, F f ∂(μn n : Measure (fvx_E 2)) = ∫ X, F (fvf_Zn2 n X) ∂(fvt_Q p n) := fun n F hF =>
    integral_map (fvf_Zn2_measurable n).aemeasurable hF.aestronglyMeasurable
  -- tightness
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (fvx_E 2)) : Measure (fvx_E 2)) | μ ∈ range μn} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    obtain ⟨K, hK, hKle⟩ := hT ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
    refine ⟨fvf_Φ '' K, hK.image fvf_Φ_continuous, ?_⟩
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    have hKc : MeasurableSet (fvf_Φ '' K)ᶜ :=
      (hK.image fvf_Φ_continuous).isClosed.measurableSet.compl
    change fvf_law p n (fvf_Φ '' K)ᶜ ≤ ε
    rw [fvf_law, Measure.map_apply (fvf_Zn2_measurable n) hKc]
    refine (measure_mono ?_).trans ((hKle n).trans (ENNReal.ofReal_toReal hεt).le)
    intro X hX hWK
    apply hX
    rw [fvf_Zn2_eq]
    exact mem_image_of_mem _ hWK
  -- subsequential limits: `ν = Φ_* P` with `P ≪ E`
  have hlimP : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E 2),
      Tendsto (μn ∘ ψ) atTop (𝓝 ν) →
      ∀ S : Set (fvx_E 2), MeasurableSet S → E (fvf_Φ ⁻¹' S) = 0 → (ν : Measure (fvx_E 2)) S = 0 := by
    intro ψ hψ ν hlim S hS hES
    let P : ProbabilityMeasure (fvx_E 1) := ν.map fvf_Ψ
    have hconv : fvt_ConvTo (fun j => fvt_Q p (ψ j)) (fun j => fvt_W (ψ j))
        (P : Measure (fvx_E 1)) := by
      intro F
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
        (F.compContinuous ⟨fvf_Ψ, fvf_Ψ_continuous⟩)
      have h2 : ∫ s, F s ∂(P : Measure (fvx_E 1)) =
          ∫ f, F (fvf_Ψ f) ∂(ν : Measure (fvx_E 2)) := by
        rw [ProbabilityMeasure.toMeasure_map]; exact integral_map fvf_Ψ_continuous.aemeasurable F.continuous.aestronglyMeasurable
      rw [h2]
      refine h1.congr fun j => ?_
      simp only [Function.comp, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk]
      rw [hint_eq (ψ j) (fun f => F (fvf_Ψ f)) (F.continuous.comp fvf_Ψ_continuous)]
      simp only [fvf_W_eq]
    have hPE : (P : Measure (fvx_E 1)) ≪ E := hAC ψ hψ P hconv
    have hν : (ν : Measure (fvx_E 2)) = (P : Measure (fvx_E 1)).map fvf_Φ := by
      change _ = ((ν : Measure (fvx_E 2)).map fvf_Ψ).map fvf_Φ
      rw [Measure.map_map fvf_Φ_continuous.measurable fvf_Ψ_continuous.measurable]
      have : fvf_Φ ∘ fvf_Ψ = id := funext fvf_ΦΨ
      rw [this, Measure.map_id]
    rw [hν, Measure.map_apply fvf_Φ_continuous.measurable hS]
    exact hPE hES
  -- interior positivity
  have hsupp : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ ν : ProbabilityMeasure (fvx_E 2),
      Tendsto (μn ∘ ψ) atTop (𝓝 ν) →
      ∀ s ∈ Ioo 0 2, ∀ᵐ f ∂(ν : Measure (fvx_E 2)),
        fvx_ev two_pos s f ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    intro ψ hψ ν hlim s hs
    have hmS : MeasurableSet {f : fvx_E 2 | fvx_ev two_pos s f ∉ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)} :=
      ((isOpen_Ioi.prod isOpen_Ioi).measurableSet.preimage (fvx_ev_measurable two_pos s)).compl
    rw [ae_iff]
    refine hlimP ψ hψ ν hlim _ hmS ?_
    have hs' : 1 - s / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hs.1, hs.2]
    have := hEint _ hs'
    rw [ae_iff] at this
    refine measure_mono_null (fun w hw => ?_) this
    simp only [mem_preimage, mem_ofPred_eq] at hw ⊢
    rw [fvf_ev_Φ w (Ioo_subset_Icc_self hs)] at hw
    intro h; apply hw
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩ <;> simp only [mem_Ioi, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · exact mul_pos (Real.sqrt_pos.2 two_pos) h1
    · exact mul_pos (Real.sqrt_pos.2 two_pos) h2
  -- endpoints
  have hend : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μn n : Measure (fvx_E 2))
      {f | ε < ‖fvx_ev two_pos 0 f‖ ∨ ε < ‖fvx_ev two_pos 2 f‖}) atTop (𝓝 0) := by
    intro ε hε
    refine fvf_tendsto_of_subseq μn htight _ _ fun ψ hψ ν hlim => ?_
    set C : Set (fvx_E 2) := {f | ε ≤ ‖fvx_ev two_pos 0 f‖ ∨ ε ≤ ‖fvx_ev two_pos 2 f‖}
    have hC : IsClosed C :=
      (isClosed_le continuous_const (continuous_norm.comp (fvx_ev_continuous two_pos 0))).union
        (isClosed_le continuous_const (continuous_norm.comp (fvx_ev_continuous two_pos 2)))
    have hνC : (ν : Measure (fvx_E 2)) C = 0 := by
      refine hlimP ψ hψ ν hlim C hC.measurableSet ?_
      have h0 := hEend
      rw [ae_iff] at h0
      refine measure_mono_null (fun w hw => ?_) h0
      simp only [mem_preimage, C, mem_ofPred_eq] at hw
      rw [fvf_ev_Φ w (left_mem_Icc.2 zero_le_two), fvf_ev_Φ w (right_mem_Icc.2 zero_le_two),
        show (1 : ℝ) - 0 / 2 = 1 by norm_num, show (1 : ℝ) - 2 / 2 = 0 by norm_num] at hw
      intro h
      rw [h.1, h.2, smul_zero, norm_zero] at hw
      rcases hw with hw | hw <;> linarith
    have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hC
    rw [hνC] at hls
    refine tendsto_of_le_liminf_of_limsup_le bot_le ?_
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun k => measure_mono ?_)) hls
    intro f hf
    rcases hf with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  -- integrated identity
  have hint : ∀ a c : ℚ, 0 < (a : ℝ) → (c : ℝ) < 2 → ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ),
      StrictMono τ → (a : ℝ) < τ 0 → τ (Fin.last j) < c →
      ∀ F : (Fin (j + 1) → ℝ × ℝ) →ᵇ ℝ, ∀ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous g →
        HasCompactSupport g →
        tsupport g ⊆ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) →
        Tendsto (fun n => ∫ f, (F (fun i => fvx_ev two_pos (τ i) f) -
          fvx_KD (fvx_whiteH p hp0 hp1) (fvx_omega p) τ a c F (fvx_ev two_pos a f)
            (fvx_ev two_pos c f)) * g (fvx_ev two_pos a f, fvx_ev two_pos c f)
              ∂(μn n : Measure (fvx_E 2))) atTop (𝓝 0) :=
    fun a c ha hc j τ hτ haτ hτc F g hg hgc hgs =>
      fvf_tendsto_of_subseq μn htight _ _ fun ψ hψ ν hlim =>
        hcore ψ hψ ν hlim a c ha hc j τ hτ haτ hτc F g hg hgc hgs
  obtain ⟨μ, hμE, hμlim⟩ :=
    fvx_integrated_quadrant hCK p hp0 hp1 2 two_pos μn htight hend hsupp hint
  refine ⟨μ, μ.prop, hμE, fun F => ?_⟩
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμlim) F
  exact this.congr fun n => hint_eq n F F.continuous

end FV
