import FV.BrownianA2

/-! # Recurrence of the coordinates of a correlated Brownian motion

For a correlated Brownian motion `Z = (Z₁, Z₂)` (`IsCorrBM P p Z`, `p ∈ (0, 1/2)`), almost surely
`inf_{u ≥ 0} Zᵢ(u) = −∞` for `i = 1, 2` (`fvo_recurrent`).

Proof: by Brownian scaling (`fva2r_isCorrBM_sc`) and uniqueness of the law at rational times
(`fva2r_law`), `P(inf_{u≥0} Z₁(u) ≥ −M) = P(inf_{u≥0} Z₁(u) ≥ −M/(k+1))` for all `k`; letting
`k → ∞` this equals `P(inf_{u≥0} Z₁(u) ≥ 0) = 0` (by `fva_records`). The second coordinate follows
by the coordinate swap (`fva2_isCorrBM_swap`). -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-- Paths (at rational times) whose first coordinate stays `≥ −M` on `[0, ∞)`. -/
def fvo_E (M : ℝ) : Set (ℚ → ℝ × ℝ) := ⋂ q : ℚ, ⋂ (_ : (0 : ℚ) ≤ q), {x | -M ≤ (x q).1}

lemma fvo_measurableSet_E (M : ℝ) : MeasurableSet (fvo_E M) :=
  MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const ((measurable_pi_apply q).fst)

lemma fvo_E_iff (w : PathL) (M : ℝ) :
    fva2r_rat w ∈ fvo_E M ↔ ∀ t : ℝ, 0 ≤ t → -M ≤ (w t).1 := by
  simp only [fvo_E, mem_iInter, mem_ofPred_eq, fva2r_rat]
  constructor
  · intro h t ht
    by_contra hlt
    push Not at hlt
    have hU : IsOpen {y : ℝ | (w y).1 < -M} :=
      isOpen_lt (continuous_fst.comp w.continuous) continuous_const
    obtain ⟨q, hq1, -, hq3⟩ := fva2r_rat_right hU (x := t) hlt (lt_add_one t)
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (ht.trans hq1.le)
    exact absurd (h q hq0) (not_le.2 hq3)
  · intro h q hq
    exact h q (by exact_mod_cast hq)

lemma fvo_sc_iff (w : PathL) {H : ℝ} (hH : 0 < H) (M : ℝ) :
    (∀ t : ℝ, 0 ≤ t → -M ≤ (fva2r_sc H w t).1) ↔ ∀ t : ℝ, 0 ≤ t → -(M * √H) ≤ (w t).1 := by
  have hs : 0 < √H := Real.sqrt_pos.2 hH
  have key : ∀ y : ℝ, -M ≤ (√H)⁻¹ * y ↔ -(M * √H) ≤ y := by
    intro y
    rw [le_inv_mul_iff₀ hs]
    constructor <;> intro h <;> linarith
  simp only [fva2r_sc_apply, Prod.smul_fst, smul_eq_mul, key]
  constructor
  · intro h t ht
    have := h (t / H) (div_nonneg ht hH.le)
    rwa [mul_div_cancel₀ t hH.ne'] at this
  · intro h t ht
    exact h (H * t) (mul_nonneg hH.le ht)

/-- Recurrence of the first coordinate. -/
lemma fvo_rec1 (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ M : ℝ, ∃ u ≥ 0, (Z ω u).1 < M := by
  have hm : Measurable (fva2r_rat ∘ Z) := fva2r_measurable_rat.comp hZ.1
  set A : ℝ → Set Ω := fun M => fva2r_rat ∘ Z ⁻¹' fvo_E M with hAdef
  have hAiff : ∀ M ω, ω ∈ A M ↔ ∀ t : ℝ, 0 ≤ t → -M ≤ (Z ω t).1 :=
    fun M ω => fvo_E_iff (Z ω) M
  have h0 : P (A 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [fva_records hWil CTE Blu hp0 hp1 hZ] with ω hω hA
    obtain ⟨t, ht, -, h1, -⟩ := hω 1 one_pos
    have := (hAiff 0 ω).1 hA t ht.1.le
    linarith
  have hsc : ∀ (M : ℝ) (k : ℕ), P (A (M / ((k : ℝ) + 1))) = P (A M) := by
    intro M k
    set H : ℝ := (1 / ((k : ℝ) + 1)) ^ 2
    have hH : 0 < H := by positivity
    have hsH : √H = 1 / ((k : ℝ) + 1) := Real.sqrt_sq (by positivity)
    have e : A (M / ((k : ℝ) + 1)) =
        fva2r_rat ∘ (fun ω => fva2r_sc H (Z ω)) ⁻¹' fvo_E M := by
      ext ω
      rw [hAiff, mem_preimage, Function.comp_apply, fvo_E_iff, fvo_sc_iff _ hH, hsH,
        mul_one_div]
    rw [e, fva2r_law (fva2r_isCorrBM_sc hZ hH) hZ (fvo_measurableSet_E M)]
  have hn : ∀ n : ℕ, P (A n) = 0 := by
    intro n
    have hanti : Antitone (fun k : ℕ => A ((n : ℝ) / ((k : ℝ) + 1))) := by
      intro k k' hkk' ω hω
      simp only at hω ⊢
      rw [hAiff] at hω ⊢
      intro t ht
      have h1 := hω t ht
      have h2 : (n : ℝ) / ((k' : ℝ) + 1) ≤ n / ((k : ℝ) + 1) := by
        gcongr
      linarith
    have hI : ⋂ k : ℕ, A ((n : ℝ) / ((k : ℝ) + 1)) ⊆ A 0 := by
      intro ω hω
      rw [mem_iInter] at hω
      rw [hAiff]
      intro t ht
      have hle : ∀ k : ℕ, -((n : ℝ) * (1 / ((k : ℝ) + 1))) ≤ (Z ω t).1 := fun k => by
        rw [mul_one_div]; exact (hAiff _ ω).1 (hω k) t ht
      have htend := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (n : ℝ)).neg
      have := le_of_tendsto' htend hle
      simpa using this
    have hsm : ∀ k : ℕ, MeasurableSet (A ((n : ℝ) / ((k : ℝ) + 1))) :=
      fun k => hm (fvo_measurableSet_E _)
    have heq : P (⋂ k : ℕ, A ((n : ℝ) / ((k : ℝ) + 1))) = P (A n) := by
      rw [hanti.measure_iInter (fun k => (hsm k).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
      simp only [hsc]
      exact iInf_const
    exact le_antisymm (heq ▸ (measure_mono hI).trans h0.le) zero_le
  have hae : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∉ A n :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hn n)
  filter_upwards [hae] with ω hω M
  obtain ⟨n, hnM⟩ := exists_nat_ge (-M)
  have := hω n
  rw [hAiff] at this
  push Not at this
  obtain ⟨t, ht, hlt⟩ := this
  exact ⟨t, ht, by linarith⟩

/-- **Recurrence**: almost surely both coordinates of a correlated Brownian motion take
arbitrarily negative values on `[0, ∞)`. -/
theorem fvo_recurrent (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, (∀ M : ℝ, ∃ u ≥ 0, (Z ω u).1 < M) ∧ (∀ M : ℝ, ∃ u ≥ 0, (Z ω u).2 < M) := by
  filter_upwards [fvo_rec1 hWil CTE Blu hp0 hp1 hZ,
    fvo_rec1 hWil CTE Blu hp0 hp1 (fva2_isCorrBM_swap hZ)] with ω h1 h2
  exact ⟨h1, fun M => by
    obtain ⟨u, hu, h⟩ := h2 M
    exact ⟨u, hu, by simpa [fva2_swap] using h⟩⟩

end FV
