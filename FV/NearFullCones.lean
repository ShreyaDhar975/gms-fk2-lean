import FV.NearFullDet
import FV.BrownianRecords

/-!
# FV Lemma 12 (`lem:blc-entrance-cones`, tex l.1088–1143): scaling and zero–one part

For a random continuous path `Y` with `Y(0) = 0`, `Y(t) ∈ D = (0,∞)²` for `t > 0`, which is
invariant in law under Brownian scaling and has a trivial completed germ σ-field (the
conclusions of Lemma `lem:blc-h-transform`), and which has, uniformly in `R ≥ 2`, probability
`≥ c > 0` of a forward cone origin in `(0,2]` whose weak cone interval reaches `R` (the bound
derived in the paper from Lemma 10 and `eq:blc-shifted-survival`), we prove: almost surely,
for every `T > 0` there are cone origins `a_j → 0` with `Y(s) ≥ Y(a_j)` on `[a_j, T]`.

The events are Borel: `fvn_C α ε T` is closed (projection along the compact parameter
`a ∈ [α, ε]`), exactly as in the paper.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## Stopped paths and the germ σ-fields -/

/-- The path stopped at time `ε` (and frozen at its value at `0` for negative times). -/
def fvn_stop (ε : ℝ) (w : PathL) : PathL := w.comp ⟨fun t => max 0 (min t ε), by fun_prop⟩

lemma fvn_stop_apply (ε : ℝ) (w : PathL) (t : ℝ) : fvn_stop ε w t = w (max 0 (min t ε)) := rfl

lemma fvn_continuous_stop (ε : ℝ) : Continuous (fvn_stop ε) :=
  ContinuousMap.continuous_precomp _

/-- The germ σ-field at time `ε`: `σ(Y(s) : s ≤ ε)` (as the σ-field of the stopped path). -/
def fvn_germSigma {Ω : Type*} (Y : Ω → PathL) (ε : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => fvn_stop ε (Y ω)) inferInstance

/-- **Triviality of the completed germ σ-field** `⋂_{ε>0} σ(Y(s) : s ≤ ε)^P`: every set which,
for every `ε > 0`, agrees `P`-a.e. with a set of `σ(Y(s) : s ≤ ε)`, has probability `0` or `1`. -/
def fvn_GermTrivial {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → PathL) : Prop :=
  ∀ A : Set Ω, (∀ ε > 0, ∃ B, MeasurableSet[fvn_germSigma Y ε] B ∧ A =ᵐ[P] B) →
    P A = 0 ∨ P A = 1

/-! ## The cone events -/

/-- Forward cone origins `a ∈ [α, ε]` whose weak cone interval reaches `T`
(`s = a + u (T - a)`, `u ∈ [0,1]`). -/
def fvn_C (α ε T : ℝ) : Set PathL :=
  {w | ∃ a ∈ Icc α ε, ∀ u ∈ Icc (0 : ℝ) 1, w a ≤ w (a + u * (T - a))}

lemma fvn_isClosed_C (α ε T : ℝ) : IsClosed (fvn_C α ε T) := by
  set K : Set (Icc α ε × PathL) :=
    ⋂ u ∈ Icc (0 : ℝ) 1, {p | p.2 p.1 ≤ p.2 (p.1 + u * (T - p.1))} with hK
  have hKc : IsClosed K := by
    refine isClosed_biInter fun u _ => isClosed_le ?_ ?_
    · exact ContinuousEval.continuous_eval.comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    · exact ContinuousEval.continuous_eval.comp (continuous_snd.prodMk
        ((continuous_subtype_val.comp continuous_fst).add
          (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))))
  have : fvn_C α ε T = Prod.snd '' K := by
    ext w
    simp only [fvn_C, hK, mem_ofPred_eq, mem_image, mem_iInter, Prod.exists, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h⟩
    · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h⟩
  rw [this]
  exact isClosedMap_snd_of_compactSpace _ hKc

lemma fvn_mem_C_iff {α ε T : ℝ} (hεT : ε ≤ T) (w : PathL) :
    w ∈ fvn_C α ε T ↔ ∃ a ∈ Icc α ε, ∀ s ∈ Icc a T, w a ≤ w s := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, fun s hs => ?_⟩
    rcases eq_or_lt_of_le (ha.2.trans hεT) with hT | hT
    · have : s = a := le_antisymm (hs.2.trans hT.ge) hs.1
      rw [this]
    · have := h ((s - a) / (T - a)) ⟨div_nonneg (by linarith [hs.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hs.2])⟩
      rwa [div_mul_cancel₀ _ (by linarith : T - a ≠ 0), add_sub_cancel] at this
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, fun u hu => h _ ⟨?_, ?_⟩⟩
    · have : 0 ≤ u * (T - a) := mul_nonneg hu.1 (by linarith [ha.2]); linarith
    · have : u * (T - a) ≤ 1 * (T - a) :=
        mul_le_mul_of_nonneg_right hu.2 (by linarith [ha.2])
      linarith

/-- Cone origins in `(0, ε]` reaching `T`. -/
def fvn_A (ε T : ℝ) : Set PathL := ⋃ k : ℕ, fvn_C (ε / ((k : ℝ) + 1)) ε T

lemma fvn_measurableSet_A (ε T : ℝ) : MeasurableSet (fvn_A ε T) :=
  MeasurableSet.iUnion fun _ => (fvn_isClosed_C _ _ _).measurableSet

lemma fvn_mem_A_iff {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (w : PathL) :
    w ∈ fvn_A ε T ↔ ∃ a ∈ Ioc 0 ε, ∀ s ∈ Icc a T, w a ≤ w s := by
  simp only [fvn_A, mem_iUnion, fvn_mem_C_iff hεT]
  constructor
  · rintro ⟨k, a, ha, h⟩
    exact ⟨a, ⟨lt_of_lt_of_le (by positivity) ha.1, ha.2⟩, h⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (ε / a)
    refine ⟨k, a, ⟨?_, ha.2⟩, h⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ha.1] at hk
    nlinarith [ha.1]

/-- The event `G_T`: cone origins accumulating at `0` whose intervals reach `T`. -/
def fvn_G (T : ℝ) : Set PathL := ⋂ n : ℕ, fvn_A (T / ((n : ℝ) + 2)) T

lemma fvn_measurableSet_G (T : ℝ) : MeasurableSet (fvn_G T) :=
  MeasurableSet.iInter fun _ => fvn_measurableSet_A _ _

/-- The pathwise property of Lemma 12 for one horizon `T`. -/
def fvn_ConesTo (w : ℝ → ℝ × ℝ) (T : ℝ) : Prop :=
  ∃ aj : ℕ → ℝ, (∀ j, 0 < aj j) ∧ Tendsto aj atTop (𝓝 0) ∧
    ∀ j, ∀ s ∈ Icc (aj j) T, w (aj j) ≤ w s

lemma fvn_le_frac {T : ℝ} (hT : 0 < T) (n : ℕ) : T / ((n : ℝ) + 2) ≤ T :=
  div_le_self hT.le (by linarith [n.cast_nonneg (α := ℝ)])

lemma fvn_conesTo_of_G {T : ℝ} (hT : 0 < T) {w : PathL} (hw : w ∈ fvn_G T) :
    fvn_ConesTo w T := by
  have h : ∀ n : ℕ, ∃ a ∈ Ioc 0 (T / ((n : ℝ) + 2)), ∀ s ∈ Icc a T, w a ≤ w s := fun n =>
    (fvn_mem_A_iff (by positivity) (fvn_le_frac hT n) w).1 (mem_iInter.1 hw n)
  choose aj haj hc using h
  refine ⟨aj, fun j => (haj j).1, ?_, hc⟩
  have hu : Tendsto (fun n : ℕ => T / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop T
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => (haj j).1.le) (fun j => (haj j).2)

lemma fvn_G_of_conesTo {T : ℝ} (hT : 0 < T) {w : PathL} (hw : fvn_ConesTo w T) :
    w ∈ fvn_G T := by
  obtain ⟨aj, h0, ht, hc⟩ := hw
  refine mem_iInter.2 fun n => (fvn_mem_A_iff (by positivity) (fvn_le_frac hT n) w).2 ?_
  have hev : ∀ᶠ j in atTop, aj j < T / ((n : ℝ) + 2) :=
    ht (Iio_mem_nhds (show (0:ℝ) < T / ((n : ℝ) + 2) by positivity))
  obtain ⟨j, hj⟩ := hev.exists
  exact ⟨aj j, ⟨h0 j, le_of_lt hj⟩, hc j⟩

lemma fvn_conesTo_mono {w : ℝ → ℝ × ℝ} {T T' : ℝ} (hTT : T' ≤ T) (h : fvn_ConesTo w T) :
    fvn_ConesTo w T' := by
  obtain ⟨aj, h0, ht, hc⟩ := h
  exact ⟨aj, h0, ht, fun j s hs => hc j s ⟨hs.1, hs.2.trans hTT⟩⟩

/-! ## Scaling -/

lemma fvn_sc_preimage_C {H : ℝ} (hH : 0 < H) (α ε T : ℝ) :
    fva2r_sc H ⁻¹' fvn_C α ε T = fvn_C (H * α) (H * ε) (H * T) := by
  have hk : 0 < (√H)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hH)
  have hle : ∀ x y : ℝ × ℝ, (√H)⁻¹ • x ≤ (√H)⁻¹ • y ↔ x ≤ y := fun x y => by
    simp only [Prod.le_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_le_mul_iff_right₀ hk]
  ext w
  simp only [mem_preimage, fvn_C, mem_ofPred_eq, fva2r_sc_apply, hle]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨H * a, ⟨mul_le_mul_of_nonneg_left ha.1 hH.le, mul_le_mul_of_nonneg_left ha.2 hH.le⟩,
      fun u hu => ?_⟩
    have := h u hu
    rwa [show H * (a + u * (T - a)) = H * a + u * (H * T - H * a) by ring] at this
  · rintro ⟨a, ha, h⟩
    refine ⟨a / H, ⟨(le_div_iff₀' hH).2 ha.1, (div_le_iff₀' hH).2 ha.2⟩, fun u hu => ?_⟩
    have := h u hu
    rwa [show H * (a / H + u * (T - a / H)) = a + u * (H * T - a) by field_simp,
      show H * (a / H) = a by field_simp]

lemma fvn_sc_preimage_A {H : ℝ} (hH : 0 < H) (ε T : ℝ) :
    fva2r_sc H ⁻¹' fvn_A ε T = fvn_A (H * ε) (H * T) := by
  simp only [fvn_A, preimage_iUnion, fvn_sc_preimage_C hH, mul_div_assoc]

/-! ## Lemma 12 -/

/-- **Lemma `lem:blc-entrance-cones`** (from the conclusions of Lemma `lem:blc-h-transform` and
the uniform positive lower bound `hc` of the paper's proof). Almost surely, for every `T > 0`,
there are times `a_j > 0`, `a_j → 0`, with `Y(s) ≥ Y(a_j)` for `a_j ≤ s ≤ T`. -/
theorem fvn_entrance_cones_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → PathL} (hY : Measurable Y)
    (hpath : ∀ᵐ ω ∂P, Y ω 0 = 0 ∧ ∀ t > 0, 0 < (Y ω t).1 ∧ 0 < (Y ω t).2)
    (hsc : ∀ H : ℝ, 0 < H → P.map (fun ω => fva2r_sc H (Y ω)) = P.map Y)
    (hgerm : fvn_GermTrivial P Y)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ R : ℝ, 2 ≤ R → ENNReal.ofReal c ≤ P (Y ⁻¹' fvn_A 2 R)) :
    ∀ᵐ ω ∂P, ∀ T > 0, fvn_ConesTo (Y ω) T := by
  -- scaling identity
  have hscA : ∀ H : ℝ, 0 < H → ∀ ε T : ℝ,
      P (Y ⁻¹' fvn_A ε T) = P (Y ⁻¹' fvn_A (H * ε) (H * T)) := by
    intro H hH ε T
    have hm : Measurable fun ω => fva2r_sc H (Y ω) := (fva2r_continuous_sc H).measurable.comp hY
    rw [← Measure.map_apply hY (fvn_measurableSet_A _ _), ← hsc H hH,
      Measure.map_apply hm (fvn_measurableSet_A _ _), ← fvn_sc_preimage_A hH]
    rfl
  -- lower bound for `G_T`
  have hGc : ∀ T : ℝ, 0 < T → ENNReal.ofReal c ≤ P (Y ⁻¹' fvn_G T) := by
    intro T hT
    have hn : ∀ n : ℕ, ENNReal.ofReal c ≤ P (Y ⁻¹' fvn_A (T / ((n : ℝ) + 2)) T) := by
      intro n
      have hn2 : (0:ℝ) < (n : ℝ) + 2 := by positivity
      set ε := T / ((n : ℝ) + 2)
      have hε : 0 < ε := by positivity
      rw [hscA (2 / ε) (by positivity), show 2 / ε * ε = 2 by field_simp]
      refine hc _ ?_
      rw [show 2 / ε * T = 2 * ((n : ℝ) + 2) by simp only [ε]; field_simp]
      linarith [n.cast_nonneg (α := ℝ)]
    have hanti : Antitone fun n : ℕ => Y ⁻¹' fvn_A (T / ((n : ℝ) + 2)) T := by
      intro m n hmn ω hω
      simp only [mem_preimage] at hω ⊢
      obtain ⟨a, ha, h⟩ := (fvn_mem_A_iff (by positivity) (fvn_le_frac hT n) _).1 hω
      refine (fvn_mem_A_iff (by positivity) (fvn_le_frac hT m) _).2 ⟨a, ⟨ha.1, ha.2.trans ?_⟩, h⟩
      exact div_le_div_of_nonneg_left hT.le (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ n + 2))
    rw [fvn_G, preimage_iInter, hanti.measure_iInter
      (fun n => (hY (fvn_measurableSet_A _ _)).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hn
  -- zero–one law
  have hG1 : ∀ T : ℝ, 0 < T → P (Y ⁻¹' fvn_G T) = 1 := by
    intro T hT
    have hA : ∀ ε > 0, ∃ B, MeasurableSet[fvn_germSigma Y ε] B ∧ Y ⁻¹' fvn_G T =ᵐ[P] B := by
      intro ε hε
      set δ := min ε T
      have hδ : 0 < δ := lt_min hε hT
      refine ⟨Y ⁻¹' fvn_G δ, ?_, ?_⟩
      · have hloc : Y ⁻¹' fvn_G δ = (fun ω => fvn_stop ε (Y ω)) ⁻¹' fvn_G δ := by
          ext ω
          simp only [mem_preimage, fvn_G, fvn_A, mem_iInter, mem_iUnion]
          have hδε : δ ≤ ε := min_le_left _ _
          have key : ∀ t ∈ Icc (0:ℝ) δ, fvn_stop ε (Y ω) t = Y ω t := fun t ht => by
            rw [fvn_stop_apply, min_eq_left (ht.2.trans hδε), max_eq_right ht.1]
          refine forall_congr' fun n => exists_congr fun k => ?_
          have hle : δ / ((n : ℝ) + 2) ≤ δ := fvn_le_frac hδ n
          rw [fvn_mem_C_iff hle, fvn_mem_C_iff hle]
          refine exists_congr fun a => and_congr_right fun ha => forall_congr' fun s =>
            imp_congr_right fun hs => ?_
          have ha0 : 0 ≤ a := le_trans (by positivity) ha.1
          rw [key a ⟨ha0, ha.2.trans hle⟩, key s ⟨ha0.trans hs.1, hs.2⟩]
        rw [hloc]
        exact ⟨_, fvn_measurableSet_G δ, rfl⟩
      · filter_upwards [hpath] with ω hω
        simp only [eq_iff_iff, mem_preimage]  -- `A =ᵐ B` as pointwise iff
        constructor
        · intro h
          exact fvn_G_of_conesTo hδ (fvn_conesTo_mono (min_le_right _ _) (fvn_conesTo_of_G hT h))
        · intro h
          obtain ⟨aj, h0, ht, hcδ⟩ := fvn_conesTo_of_G hδ h
          obtain ⟨N, hN⟩ := fvn_cone_extend (Y ω).continuous hω.1 hω.2 hδ ht hcδ
          refine fvn_G_of_conesTo hT ⟨fun j => aj (j + N), fun j => h0 _,
            ht.comp (tendsto_add_atTop_nat N), fun j => hN (j + N) (by omega)⟩
    -- all horizons simultaneously
    rcases hgerm (Y ⁻¹' fvn_G T) hA with h | h
    · exfalso
      have := hGc T hT
      rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      linarith
    · exact h
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, Y ω ∈ fvn_G ((n : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    have hm := hY (fvn_measurableSet_G ((n : ℝ) + 1))
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hm).2 (hG1 _ (by positivity))
  filter_upwards [hall] with ω hω T hT
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact fvn_conesTo_mono (by linarith) (fvn_conesTo_of_G (by positivity) (hω n))

end FV
