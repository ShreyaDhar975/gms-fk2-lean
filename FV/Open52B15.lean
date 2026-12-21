import FV.Open52B14
import FV.Open52BNull

/-!
# FV §14–15 (`fvqb_CAT`), part 15: subsequences, non-degeneracy, the fresh flexible budget

* `fvqb_subseq_tendsto`: a sequence modified off a "good" set converges if it converges along
  every subsequence of good indices;
* `fvqb_ND`: the non-degeneracy properties `N1`–`N5` of a limit path; `fvqb_ND_ae`: they hold
  a.s. for `z + Z(· - (1-t))`, `Z` a correlated Brownian motion, under the null-set facts
  `fvqb_HypNull*` (`FV/Open52BNull.lean`);
* `fvqb_bad_tendsto`: `μ(∃ i ≤ N, F_i > N^ν/2) → 0` (eq. `bulk-fresh-F` with `ν' ∈ (1-μ, ν)`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_subseq_tendsto {a : ℕ → ℝ} {L : ℝ} {good : ℕ → Prop}
    (H : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ j, good (φ j)) → Tendsto (a ∘ φ) atTop (𝓝 L)) :
    Tendsto (fun k => if good k then a k else L) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  by_contra hc
  push_neg at hc
  obtain ⟨ε, hε, hK⟩ := hc
  have hfreq : ∃ᶠ k in atTop, good k ∧ ε ≤ dist (a k) L := by
    rw [frequently_atTop]
    intro K
    obtain ⟨k, hk, hd⟩ := hK K
    refine ⟨k, hk, ?_⟩
    by_cases hg : good k
    · rw [if_pos hg] at hd; exact ⟨hg, hd⟩
    · rw [if_neg hg, dist_self] at hd; linarith
  obtain ⟨φ, hφ, hφg⟩ := extraction_of_frequently_atTop hfreq
  have := Metric.tendsto_atTop.1 (H φ hφ fun j => (hφg j).1) ε hε
  obtain ⟨J, hJ⟩ := this
  have h1 := hJ J le_rfl
  have h2 := (hφg J).2
  simp only [Function.comp] at h1
  linarith

/-- The non-degeneracy properties of a limit path used in `fvqb_integrand_tendsto`. -/
def fvqb_ND (t R b α : ℝ) (f : PathL) : Prop :=
  ((∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α ≤ (f r).1) →
      ∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α < (f r).1) ∧
    ((f t).1 ≠ R⁻¹ ∧ (f t).1 ≠ R ∧ (f t).2 ≠ R⁻¹ ∧ (f t).2 ≠ R ∧ (f 1).1 ≠ Real.sqrt α) ∧
    (∀ r, t ≤ r → (f r).1 = Real.sqrt α → (∀ s ∈ Ico t r, Real.sqrt α < (f s).1) →
      ∀ ε > 0, ∃ s ∈ Ioo r (r + ε), (f s).1 < Real.sqrt α) ∧
    (∀ r, t ≤ r → (f r).1 = Real.sqrt α → (∀ s ∈ Ico t r, Real.sqrt α < (f s).1) →
      (f r).2 ≠ 0 ∧ (f r).2 ≠ b / 2) ∧
    (∀ r, 1 - t < r → (f r).2 = 0 → ∀ ε > 0, ∃ s ∈ Ioo (r - ε) (r + ε), (f s).2 < 0)

lemma fvqb_X_fst (z : ℝ × ℝ) (r₀ : ℝ) (w : PathL) (r : ℝ) :
    (fvq_X z r₀ w r).1 = z.1 + (w (r - r₀)).1 := rfl
lemma fvqb_X_snd (z : ℝ × ℝ) (r₀ : ℝ) (w : PathL) (r : ℝ) :
    (fvq_X z r₀ w r).2 = z.2 + (w (r - r₀)).2 := rfl

lemma fvqb_ae_ne {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ} {c : ℝ}
    (h : P {ω | g ω = c} = 0) : ∀ᵐ ω ∂P, g ω ≠ c := by
  rw [ae_iff]; simpa using h

theorem fvqb_ND_ae {p : unitInterval} (hMarg : fvqb_HypNullMarg p) (hMin : fvqb_HypNullMin p)
    (hCross : fvqb_HypNullCross p) (hHit : fvqb_HypNullHitVal p) (hLoc : fvqb_HypNullLocMin p)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) {t R b α : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) (hα : 0 < α)
    {z : ℝ × ℝ} (hz1 : 2 * Real.sqrt α < z.1) :
    ∀ᵐ ω ∂P, fvqb_ND t R b α (fvq_X z (1 - t) (Z ω)) := by
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hd : 0 < 2 * t - 1 := by linarith
  have h1 := hMin P Z hZ z.1 (2 * Real.sqrt α) (2 * t - 1) hz1 hd
  have hM1 := fvqb_ae_ne (hMarg P Z hZ (2 * t - 1) hd (R⁻¹ - z.1)).1
  have hM2 := fvqb_ae_ne (hMarg P Z hZ (2 * t - 1) hd (R - z.1)).1
  have hM3 := fvqb_ae_ne (hMarg P Z hZ (2 * t - 1) hd (R⁻¹ - z.2)).2
  have hM4 := fvqb_ae_ne (hMarg P Z hZ (2 * t - 1) hd (R - z.2)).2
  have hM5 := fvqb_ae_ne (hMarg P Z hZ t (by linarith) (Real.sqrt α - z.1)).1
  have h3 := hCross P Z hZ z.1 (Real.sqrt α) (2 * t - 1) (by linarith) hd.le
  have h4a := hHit P Z hZ z.1 z.2 (Real.sqrt α) (2 * t - 1) 0 (by linarith) hd.le
  have h4b := hHit P Z hZ z.1 z.2 (Real.sqrt α) (2 * t - 1) (b / 2) (by linarith) hd.le
  have h5 := hLoc P Z hZ z.2
  filter_upwards [h1, hM1, hM2, hM3, hM4, hM5, h3, h4a, h4b, h5] with ω e1 m1 m2 m3 m4 m5 e3 e4a e4b e5
  have hs : ∀ r, r - (1 - t) + (1 - t) = r := fun r => by ring
  have hs' : ∀ s, s + (1 - t) - (1 - t) = s := fun s => by ring
  refine ⟨fun H r hr => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr hU hb ε hε => ?_, fun r hr hU hb => ?_,
    fun r hr hV ε hε => ?_⟩
  · rw [fvqb_X_fst]
    refine e1 (fun s hs0 => ?_) (r - (1 - t)) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have := H (s + (1 - t)) ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
    rwa [fvqb_X_fst, hs'] at this
  · rw [fvqb_X_fst, show t - (1 - t) = 2 * t - 1 by ring]
    intro h; apply m1; linarith
  · rw [fvqb_X_fst, show t - (1 - t) = 2 * t - 1 by ring]
    intro h; apply m2; linarith
  · rw [fvqb_X_snd, show t - (1 - t) = 2 * t - 1 by ring]
    intro h; apply m3; linarith
  · rw [fvqb_X_snd, show t - (1 - t) = 2 * t - 1 by ring]
    intro h; apply m4; linarith
  · rw [fvqb_X_fst, show (1 : ℝ) - (1 - t) = t by ring]
    intro h; apply m5; linarith
  · rw [fvqb_X_fst] at hU
    obtain ⟨s, hs1, hs2⟩ := e3 (r - (1 - t)) (by linarith) hU (fun s hs0 => by
      have := hb (s + (1 - t)) ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
      rwa [fvqb_X_fst, hs'] at this) ε hε
    refine ⟨s + (1 - t), ⟨by linarith [hs1.1], by linarith [hs1.2]⟩, ?_⟩
    rw [fvqb_X_fst, hs']; exact hs2
  · rw [fvqb_X_fst] at hU
    have hb' : ∀ s ∈ Ico (2 * t - 1) (r - (1 - t)), Real.sqrt α < z.1 + (Z ω s).1 :=
      fun s hs0 => by
        have := hb (s + (1 - t)) ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
        rwa [fvqb_X_fst, hs'] at this
    rw [fvqb_X_snd]
    exact ⟨e4a _ (by linarith) hU hb', e4b _ (by linarith) hU hb'⟩
  · rw [fvqb_X_snd] at hV
    obtain ⟨s, hs1, hs2⟩ := e5 (r - (1 - t)) (by linarith) hV ε hε
    refine ⟨s + (1 - t), ⟨by linarith [hs1.1], by linarith [hs1.2]⟩, ?_⟩
    rw [fvqb_X_snd, hs']; exact hs2

/-! ## The fresh flexible budget -/

theorem fvqb_bad_tendsto (hP : fve_Prem) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {ν : ℝ} (hν1 : 1 - GMS.coneMu p < ν) (hν2 : ν < 1 / 2) :
    Tendsto (fun N : ℕ => (mu p {X | ¬ ∀ i ≤ N, (fvf_F X i : ℝ) ≤ (N : ℝ) ^ ν / 2}).toReal)
      atTop (𝓝 0) := by
  set ν' := (ν + (1 - GMS.coneMu p)) / 2 with hν'def
  have hν'1 : 1 - GMS.coneMu p < ν' := by simp only [hν'def]; linarith
  have hν'2 : ν' < ν := by simp only [hν'def]; linarith
  obtain ⟨C, hC⟩ := fvf_bulk_fresh_F hP hp0 hp1 hν'1 (by linarith) 1
  -- `N^{ν'} ≤ N^ν / 2` eventually
  have hpow : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ν' ≤ (N : ℝ) ^ ν / 2 := by
    have h := (tendsto_rpow_atTop (by linarith : 0 < ν - ν')).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1] with N hN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    simp only [Function.comp] at hN
    have e : (N : ℝ) ^ ν = (N : ℝ) ^ (ν - ν') * (N : ℝ) ^ ν' := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [e]
    have : (0 : ℝ) ≤ (N : ℝ) ^ ν' := by positivity
    nlinarith
  have hup : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1) one_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun N => ENNReal.toReal_nonneg) ?_
  filter_upwards [hpow, eventually_ge_atTop 1] with N hN hN1
  refine le_trans ?_ (hC N hN1)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X hX => ?_)
  simp only [Set.mem_setOf_eq, not_forall, not_le, exists_prop] at hX ⊢
  obtain ⟨i, hi, hF⟩ := hX
  exact ⟨i, hi, lt_of_le_of_lt hN hF⟩

end FV
