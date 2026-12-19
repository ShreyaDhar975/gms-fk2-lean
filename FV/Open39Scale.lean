import FV.Open39ScaleLaw

/-!
# FV Lemma 39: root cone times of both directions at all scales

Source: `source/finite_volume_proof_reviewed.tex`, l.4053-4073.

**Main result** `fvs_rootTypes_ae`: for GMS I's two-sided correlated Brownian motion `ZB B p`
(`p ∈ (0, 1/2)`), a.s. there are root cone times (`RootC`: `v_Z(t) < 0 < t`) of both directions
(left, `IsLeftConeTime`, and not left) with arbitrarily small and arbitrarily large `t`.

Proof (following the paper, with the large-scale half added by Brownian scaling):
1. (`fvs_root_exists`) GMS I's `MaximalRegular` (with `α = -ε`, `a = 0`, `β = ε`) gives, for every
   rational `ε`, a root cone time with cone interval inside `(-ε, ε)`; by `ConeReg` it is either
   left (`fvs_C`) or right (`fvs_C` of the swapped path).
2. The event "left root cone intervals inside `(-ε, ε)` for all `ε`" is a.s. a germ event of the
   four driving motions at rational times (`fvs_SL`, `fvs_ae_char`), hence of probability `0` or
   `1` by `FV.Imported.Blumenthal01Fin4`.
3. Swapping the coordinates of `ZB` amounts to `B ↦ (-B₀, B₁, -B₂, B₃)` (`fvs_ZB_sw`), which has
   the same law (`fvs_law`); with 1 (pigeonhole, `fvs_pigeon`) both directions occur a.s.
   (`fvs_small`).
4. (`fvs_large`) By Brownian scaling (`fvs_ZB_Bsc`) and uniqueness of the law, the probability of
   a left root cone time with `t > M` does not depend on the rational `M > 0`; it increases to
   `1` as `M ↓ 0` by 3, so it is `1`.

**Premises**: `FV.Imported.Blumenthal01Fin4` (existing, classical), `GMS.Imported.ConeRegular`,
`GMS.Imported.MaximalRegular` (GMS I, existing).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.LP GMS.FK2

lemma fvs_G_mono {Z : ℝ → ℝ × ℝ} {ε ε' : ℝ} (h : ε ≤ ε') (hz : fvs_G Z ε) : fvs_G Z ε' := by
  obtain ⟨t, v, h1, h2, h3, h4, h5⟩ := hz
  exact ⟨t, v, by linarith, h2, h3, by linarith, h5⟩

lemma fvs_H_anti {Z : ℝ → ℝ × ℝ} {M M' : ℝ} (h : M' ≤ M) (hz : fvs_H Z M) : fvs_H Z M' := by
  obtain ⟨t, v, h1, h2, h3⟩ := hz
  exact ⟨t, v, h1, by linarith, h3⟩

lemma fvs_pigeon {Z Z' : ℝ → ℝ × ℝ} (h : ∀ ε : ℚ, 0 < ε → fvs_G Z ε ∨ fvs_G Z' ε) :
    (∀ ε : ℚ, 0 < ε → fvs_G Z ε) ∨ (∀ ε : ℚ, 0 < ε → fvs_G Z' ε) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨ε1, h1, n1⟩, ⟨ε2, h2, n2⟩⟩ := hc
  rcases h (min ε1 ε2) (lt_min h1 h2) with hh | hh
  · exact n1 (fvs_G_mono (Rat.cast_le.2 (min_le_left ε1 ε2)) hh)
  · exact n2 (fvs_G_mono (Rat.cast_le.2 (min_le_right ε1 ε2)) hh)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Root cone times at every small scale** (from GMS I's maximal cone times). -/
lemma fvs_root_exists (CR : GMS.Imported.ConeRegular) (MR : GMS.Imported.MaximalRegular)
    {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ ε : ℚ, 0 < ε →
      fvs_G (PS.ZB B p ω) ε ∨ fvs_G (fvs_sw (PS.ZB B p ω)) ε := by
  filter_upwards [CR P B hB hind p hp0 hp, MR P B hB hind p hp0 hp,
    PS.ae_continuous_ZB B hB p] with ω hR hM hZ
  intro ε hε
  dsimp only at hM
  obtain ⟨t, hmax, ⟨hv, ht⟩, -⟩ := hM.1 (-ε) 0 ε (by linarith) hε
  push_cast at hmax hv ht
  have hroot : RootC (PS.ZB B p ω) t := ⟨hmax.1, hv, ht⟩
  have hvt : vZ (PS.ZB B p ω) t ≤ t := by linarith
  have h1 := hmax.2.1 ⟨le_rfl, hvt⟩
  have h2 := hmax.2.1 ⟨hvt, le_rfl⟩
  by_cases hL : IsLeftConeTime (PS.ZB B p ω) t
  · exact Or.inl ⟨t, _, h1.1, hv, ht, h2.2, fvs_C_of_left hZ hR hroot hL⟩
  · exact Or.inr ⟨t, _, h1.1, hv, ht, h2.2, fvs_C_of_right hZ hR hroot hL⟩

/-- **Small scales**: both directions occur at arbitrarily small scales, a.s. -/
theorem fvs_small (Blu4 : Imported.Blumenthal01Fin4) (CR : GMS.Imported.ConeRegular)
    (MR : GMS.Imported.MaximalRegular) {B : Fin 4 → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω => fun t => B i t ω) P)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    (∀ᵐ ω ∂P, ∀ ε : ℚ, 0 < ε → fvs_G (PS.ZB B p ω) ε) ∧
      (∀ᵐ ω ∂P, ∀ ε : ℚ, 0 < ε → fvs_G (fvs_sw (PS.ZB B p ω)) ε) := by
  set α := Sheffield.alpha (p : ℝ)
  have hB' := fvs_Bsw_bm hB
  have hind' := fvs_Bsw_indep hind
  have hN : ∀ B : Fin 4 → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (B i) P) →
      NullMeasurableSet (fvs_R B ⁻¹' fvs_SL α) P := fun B hB =>
    (fvs_aemeasurable_R hB).nullMeasurable (fvs_measurableSet_SL α)
  have heq : P (fvs_R B ⁻¹' fvs_SL α) = P (fvs_R (fvs_Bsw B) ⁻¹' fvs_SL α) :=
    fvs_prob_eq hB hind hB' hind' (fvs_measurableSet_SL α)
  have h01 := Blu4 P B hB hind (fvs_SL α) (fvs_measurableSet_SL α)
    (fun ε hε x y h hx => fvs_SL_local p ε hε x y h hx)
  have hc := fvs_ae_char hB p
  have hc' := fvs_ae_char hB' p
  have hor : ∀ᵐ ω ∂P, fvs_R B ω ∈ fvs_SL α ∨ fvs_R (fvs_Bsw B) ω ∈ fvs_SL α := by
    filter_upwards [hc, hc', fvs_root_exists CR MR hB hind hp0 hp] with ω h1 h2 h3
    rw [h1.2.1, h2.2.1, fvs_ZB_sw]
    exact fvs_pigeon h3
  have h1 : P (fvs_R B ⁻¹' fvs_SL α) = 1 := by
    rcases h01 with h0 | h1
    · exfalso
      have a1 := measure_eq_zero_iff_ae_notMem.1 h0
      have a2 := measure_eq_zero_iff_ae_notMem.1 (heq ▸ h0)
      have hF : ∀ᵐ ω ∂P, False := by
        filter_upwards [a1, a2, hor] with ω h1 h2 h3
        exact h3.elim h1 h2
      have := ae_iff.1 hF
      simp at this
    · exact h1
  have ae1 : ∀ᵐ ω ∂P, ω ∈ fvs_R B ⁻¹' fvs_SL α :=
    (ae_mem_iff_measure_eq (hN B hB)).2 (by rw [h1, measure_univ])
  have ae2 : ∀ᵐ ω ∂P, ω ∈ fvs_R (fvs_Bsw B) ⁻¹' fvs_SL α :=
    (ae_mem_iff_measure_eq (hN _ hB')).2 (by rw [← heq, h1, measure_univ])
  refine ⟨?_, ?_⟩
  · filter_upwards [ae1, hc] with ω h hc
    exact hc.2.1.1 h
  · filter_upwards [ae2, hc'] with ω h hc
    rw [← fvs_ZB_sw]
    exact hc.2.1.1 h

/-- **Large scales**: if left root cone intervals occur at all small scales a.s., then left root
cone times with arbitrarily large terminal times occur a.s. (Brownian scaling). -/
theorem fvs_large {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) {p : unitInterval}
    (hsmall : ∀ᵐ ω ∂P, ∀ ε : ℚ, 0 < ε → fvs_G (PS.ZB B p ω) ε) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, fvs_H (PS.ZB B p ω) n := by
  set α := Sheffield.alpha (p : ℝ)
  set T : ℚ → Set Ω := fun M => fvs_R B ⁻¹' fvs_TM α M with hTdef
  have hc := fvs_ae_char hB p
  have hNT : ∀ M, NullMeasurableSet (T M) P := fun M =>
    (fvs_aemeasurable_R hB).nullMeasurable (fvs_measurableSet_TM α M)
  have hsc : ∀ M : ℚ, 0 < M → P (T M) = P (T 1) := by
    intro M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hBs := Bsc_bm hB hM'
    have hinds := Bsc_indep hind (M : ℝ)
    have hcs := fvs_ae_char hBs p
    simp only [hTdef]
    rw [fvs_prob_eq hB hind hBs hinds (fvs_measurableSet_TM α 1)]
    apply measure_congr
    filter_upwards [hc, hcs] with ω h1 h2
    change (fvs_R B ω ∈ fvs_TM α M) ↔ (fvs_R (Bsc B M) ω ∈ fvs_TM α 1)
    rw [h1.2.2 M hM.le, h2.2.2 1 zero_le_one]
    have e : PS.ZB (Bsc B M) p ω = fun s => (√(M : ℝ))⁻¹ • PS.ZB B p ω (M * s) :=
      funext (fvs_ZB_Bsc B p ω hM')
    rw [e, fvs_H_scale _ (inv_pos.2 (Real.sqrt_pos.2 hM')) hM', Rat.cast_one, mul_one]
  set A : ℕ → Set Ω := fun n => T (1 / ((n : ℚ) + 1)) with hAdef
  have hApos : ∀ n : ℕ, (0 : ℚ) < 1 / ((n : ℚ) + 1) := fun n => by positivity
  have hmono : Monotone A := by
    intro m n hmn ω hω
    obtain ⟨a, b, c, d, h1, h2, h3, h4, hK⟩ := hω
    refine ⟨a, b, c, d, h1, h2, lt_of_le_of_lt ?_ h3, h4, hK⟩
    have : (m : ℚ) ≤ n := by exact_mod_cast hmn
    gcongr
  have hU := tendsto_measure_iUnion_atTop (μ := P) hmono
  have hconst : (P ∘ A) = fun _ => P (T 1) := by
    funext n; exact hsc _ (hApos n)
  rw [hconst] at hU
  have hUeq : P (⋃ n, A n) = P (T 1) := (tendsto_nhds_unique tendsto_const_nhds hU).symm
  have hUae : ∀ᵐ ω ∂P, ω ∈ ⋃ n, A n := by
    filter_upwards [hsmall, hc] with ω h1 h2
    obtain ⟨t, v, -, hv, ht, -, hC⟩ := h1 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    refine mem_iUnion.2 ⟨n, ?_⟩
    show fvs_R B ω ∈ fvs_TM α (1 / ((n : ℚ) + 1))
    rw [h2.2.2 _ (hApos n).le]
    exact ⟨t, v, hv, by push_cast; exact hn, hC⟩
  have hU1 : P (⋃ n, A n) = 1 := by
    rw [← measure_univ (μ := P)]
    exact (ae_mem_iff_measure_eq (NullMeasurableSet.iUnion fun n => hNT _)).1 hUae
  have hT1 : P (T 1) = 1 := hUeq ▸ hU1
  have hall : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ T ((n : ℚ) + 1) := fun n =>
    (ae_mem_iff_measure_eq (hNT _)).2 (by rw [hsc _ (by positivity), hT1, measure_univ])
  filter_upwards [ae_all_iff.2 hall, hc] with ω h hc n
  have := (hc.2.2 ((n : ℚ) + 1) (by positivity)).1 (h n)
  exact fvs_H_anti (by push_cast; linarith) this

/-- **FV Lemma 39, root cone times at all scales** (l.4058-4073 and the large-scale analogue):
a.s. root cone times of both directions with arbitrarily small and arbitrarily large `t`. -/
theorem fvs_rootTypes_ae (Blu4 : Imported.Blumenthal01Fin4) (CR : GMS.Imported.ConeRegular)
    (MR : GMS.Imported.MaximalRegular) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Fin 4 → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) :
    ∀ᵐ ω ∂P, fvs_RootTypes (GMS.PS.ZB B p ω) := by
  obtain ⟨hL, hR⟩ := fvs_small Blu4 CR MR hB hind hp0 hp
  have hB' := fvs_Bsw_bm hB
  have hind' := fvs_Bsw_indep hind
  have hR' : ∀ᵐ ω ∂P, ∀ ε : ℚ, 0 < ε → fvs_G (PS.ZB (fvs_Bsw B) p ω) ε := by
    filter_upwards [hR] with ω h
    rwa [fvs_ZB_sw]
  filter_upwards [CR P B hB hind p hp0 hp, hL, hR, fvs_large hB hind hL,
    fvs_large hB' hind' hR'] with ω hreg h1 h2 h3 h4
  rw [fvs_ZB_sw] at h4
  intro ε hε M
  obtain ⟨ε', hε'0, hε'⟩ := exists_rat_btwn hε
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨t, v, -, hv, ht, htε, hC⟩ := h1 ε' (by exact_mod_cast hε'0)
    obtain ⟨hr, hl, -⟩ := fvs_left_of_C hreg hv ht hC
    exact ⟨t, hr, hl, htε.trans hε'⟩
  · obtain ⟨t, v, -, hv, ht, htε, hC⟩ := h2 ε' (by exact_mod_cast hε'0)
    obtain ⟨hr, hl, -⟩ := fvs_right_of_C hreg hv ht hC
    exact ⟨t, hr, hl, htε.trans hε'⟩
  · obtain ⟨t, v, hv, hnt, hC⟩ := h3 n
    obtain ⟨hr, hl, -⟩ := fvs_left_of_C hreg hv (lt_of_le_of_lt (Nat.cast_nonneg n) hnt) hC
    exact ⟨t, hr, hl, hn.trans hnt⟩
  · obtain ⟨t, v, hv, hnt, hC⟩ := h4 n
    obtain ⟨hr, hl, -⟩ := fvs_right_of_C hreg hv (lt_of_le_of_lt (Nat.cast_nonneg n) hnt) hC
    exact ⟨t, hr, hl, hn.trans hnt⟩

end FV
