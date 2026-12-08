import FV.ConesCoupA

/-!
# Coupling for Theorem 1.2 (Skorokhod representation with marks)

`fvg_coupling`: from Theorem 1.1 (`fvf_StmtThm11`), Prop. 48 (`fvt_Stmt48`) and the
Skorokhod transfer premise, a coupling of `Xⁿ ~ ℚ_n` and the duration-two excursion with
uniform convergence of `Zⁿ` and convergence of the discrete marks for all windows whose
forward coordinates lie in a given countable set `D`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2

/-- The convergence `fvt_W n ⇒ μ ∘ R⁻¹` under `ℚ_n`, from Theorem 1.1. -/
lemma fvg_cp_convW {p : unitInterval} {μ : Measure (fvx_E 2)}
    (hconv : ∀ F : fvx_E 2 →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ X, F (fvf_Zn2 n X) ∂((mu p)[|EmptyEvent n])) atTop
        (𝓝 (∫ f, F f ∂μ))) :
    fvt_ConvTo (fun j => fvt_Q p j) (fun j => fvt_W j) (μ.map fvg_R) := by
  intro F
  have h := hconv (F.compContinuous ⟨fvg_R, fvg_cp_continuous_R⟩)
  rw [integral_map fvg_cp_continuous_R.aemeasurable F.continuous.aestronglyMeasurable]
  simpa [fvt_Q, fvg_cp_W_eq] using h

theorem fvg_coupling (hSk : Imported.SkorokhodTransfer) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) (h11 : fvf_StmtThm11 p hp0 hp1) (h48 : fvt_Stmt48 p hp0 hp1)
    (hE1 : ∃ E, fvt_IsE p hp0 hp1 E) {D : Set ℝ} (hD : D.Countable) :
    ∃ μ : Measure (fvx_E 2), IsProbabilityMeasure μ ∧
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
        ∃ (Xs : ℕ → Ω → Seq) (e : Ω → fvx_E 2), (∀ n, Measurable (Xs n)) ∧ Measurable e ∧
          (∀ n, P.map (Xs n) = (mu p)[|EmptyEvent n]) ∧ P.map e = μ ∧
          ∀ᵐ ω ∂P, (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
              dist (fvg_Zn n (Xs n ω) t) (fvg_path (e ω) t) < ε) ∧
            ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
              2 * (1 - w.2.2) ∈ D →
              Tendsto (fun n => fvt_flexMark n (Xs n ω) w) atTop
                (𝓝 (fvt_contMark (fvg_R (e ω)) w)) := by
  obtain ⟨μ, hμP, hμE, hconv⟩ := h11
  obtain ⟨E, hE⟩ := hE1
  refine ⟨μ, hμP, hμE, ?_⟩
  -- the windows
  set w0 : ℝ × ℝ × ℝ := (1 / 4, 3 / 4, 1 / 2) with hw0
  have hw0ok : fvt_WinOK w0 := by
    simp only [hw0, fvt_WinOK]; norm_num
  set Wset : Set (ℝ × ℝ × ℝ) := {w | fvt_WinOK w ∧ 2 * (1 - w.1) ∈ D ∧ 2 * (1 - w.2.1) ∈ D ∧
    2 * (1 - w.2.2) ∈ D} with hWset
  have hWc : (insert w0 Wset).Countable := by
    refine Countable.insert _ (((hD.prod (hD.prod hD)).image
      fun x : ℝ × ℝ × ℝ => (1 - x.1 / 2, 1 - x.2.1 / 2, 1 - x.2.2 / 2)).mono ?_)
    rintro ⟨a, b, c⟩ ⟨-, ha, hb, hc⟩
    refine ⟨(2 * (1 - a), 2 * (1 - b), 2 * (1 - c)), ⟨ha, hb, hc⟩, ?_⟩
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  obtain ⟨win, hwin⟩ := hWc.exists_eq_range (insert_nonempty _ _)
  have hwinok : ∀ k, fvt_WinOK (win k) := by
    intro k
    have : win k ∈ insert w0 Wset := hwin ▸ mem_range_self k
    rcases this with h | h
    · rw [h]; exact hw0ok
    · exact h.1
  -- the limit law of `W`
  have hPR : IsProbabilityMeasure (μ.map fvg_R) := inferInstance
  let PR : ProbabilityMeasure (fvx_E 1) := ⟨μ.map fvg_R, hPR⟩
  have hW : fvt_ConvTo (fun j => fvt_Q p j) (fun j => fvt_W j) (PR : Measure (fvx_E 1)) :=
    fvg_cp_convW hconv
  have hRm : Measurable fvg_R := fvg_cp_continuous_R.measurable
  have hRim : Measurable fvg_cp_Rinv := fvg_cp_continuous_Rinv.measurable
  -- application of the Skorokhod transfer
  have hν : ∀ n, IsProbabilityMeasure ((mu p)[|EmptyEvent n]) := fun n =>
    cond_isProbabilityMeasure (fve_ep_u_pos p (by linarith) n)
  have hk : ∀ k : ℕ, ∃ ρ : Measure (fvx_E 2 × (Fin k → ℝ × ℝ × ℝ)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = μ ∧
      ρ {z | z.2 ≠ fun i : Fin k => fvt_contMark (fvg_R z.1) (win i)} = 0 ∧
      ∀ F : fvx_E 2 × (Fin k → ℝ × ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun n => ∫ X, F (fvf_Zn2 n X, fun i : Fin k => fvt_flexMark n X (win i))
          ∂((mu p)[|EmptyEvent n])) atTop (𝓝 (∫ z, F z ∂ρ)) := by
    intro k
    obtain ⟨ν, hνc, hνm, hνg⟩ := (h48 E hE).2.2 k (fun i => win i) (fun i => hwinok i)
      (fun j => j) strictMono_id PR hW
    set Φ : fvx_E 1 × (Fin k → ℝ × ℝ × ℝ) → fvx_E 2 × (Fin k → ℝ × ℝ × ℝ) :=
      Prod.map fvg_cp_Rinv id with hΦ
    have hΦc : Continuous Φ := fvg_cp_continuous_Rinv.prodMap continuous_id
    have hΦm : Measurable Φ := hΦc.measurable
    refine ⟨(ν : Measure _).map Φ, inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hΦm]
      have : (Prod.fst ∘ Φ) = fvg_cp_Rinv ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map hRim measurable_fst, hνm]
      show (μ.map fvg_R).map fvg_cp_Rinv = μ
      rw [Measure.map_map hRim hRm]
      have : fvg_cp_Rinv ∘ fvg_R = id := funext fvg_cp_Rinv_R
      rw [this, Measure.map_id]
    · set T := {z : fvx_E 1 × (Fin k → ℝ × ℝ × ℝ) |
        z.2 ≠ fun i : Fin k => fvt_contMark z.1 (win i)}
      set T' := toMeasurable (ν : Measure _) T
      have hT0 : (ν : Measure _) T' = 0 := by rw [measure_toMeasurable]; exact hνg
      have hsub : {z : fvx_E 2 × (Fin k → ℝ × ℝ × ℝ) |
          z.2 ≠ fun i : Fin k => fvt_contMark (fvg_R z.1) (win i)} ⊆
          Prod.map fvg_R id ⁻¹' T' := fun z hz => subset_toMeasurable _ T hz
      refine measure_mono_null hsub ?_
      rw [Measure.map_apply hΦm ((measurableSet_toMeasurable _ _).preimage
        (hRm.prodMap measurable_id)), ← Set.preimage_comp]
      have : Prod.map fvg_R id ∘ Φ = id := by funext z; simp only [hΦ, Function.comp_apply, Prod.map, fvg_cp_R_Rinv, id]
      rw [this, Set.preimage_id]; exact hT0
    · intro F
      have h := hνc (F.compContinuous ⟨Φ, hΦc⟩)
      rw [integral_map hΦm.aemeasurable F.continuous.aestronglyMeasurable]
      refine Tendsto.congr (fun n => ?_) h
      congr 1
      funext X
      simp [hΦ, fvg_cp_W_eq, fvg_cp_Rinv_R]
  obtain ⟨Ω, mΩ, P, hP, Xs, ξ, hXs, hξ, hXlaw, hξlaw, hae⟩ :=
    hSk (fvx_E 2) (ℝ × ℝ × ℝ) (fun n => (mu p)[|EmptyEvent n]) fvf_Zn2
      (fun k n X => fvt_flexMark n X (win k)) μ (fun k f => fvt_contMark (fvg_R f) (win k))
      hν hμP fvg_cp_measurable_Zn2 (fun k n => fvg_cp_measurable_flexMark n (win k)) hk
  refine ⟨Ω, mΩ, P, hP, Xs, ξ, hXs, hξ, hXlaw, hξlaw, ?_⟩
  filter_upwards [hae] with ω ⟨h1, h2⟩
  refine ⟨fun ε hε => ?_, fun w hw1 hw2 hw3 hw4 => ?_⟩
  · filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with n hn t ht
    have e1 : fvg_Zn n (Xs n ω) t = fvf_Zn2 n (Xs n ω) ⟨t, ht⟩ := by
      simp only [fvg_Zn, fvf_Zn2, ContinuousMap.comp_apply]
      rw [Zfull_eq]; rfl
    have e2 : fvg_path (ξ ω) t = ξ ω ⟨t, ht⟩ := by
      simp only [fvg_path, fvx_ev, projIcc_of_mem _ ht]
    rw [e1, e2]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hn
  · have : w ∈ range win := hwin ▸ mem_insert_of_mem _ ⟨hw1, hw2, hw3, hw4⟩
    obtain ⟨k, rfl⟩ := this
    exact h2 k

end FV
