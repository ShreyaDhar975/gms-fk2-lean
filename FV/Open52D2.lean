import FV.Open52BNullMarg
import FV.BrownianAS

/-!
# FV §14–15: three of the Brownian null-set facts of `FV/Open52BNull.lean`

* `fvqd_L_null`: for a coordinate `f = (B₁ + D)/2` (`D ⊥ B₁`) and rationals `0 < q < q'`, the
  minimum of `f` over `[q, q']` a.s. differs from a fixed level `L` (the increment `B₁(q) - B₁(0)`
  is independent of everything else entering the minimum and has no atom; same technique as
  `fva2_B_null`).
* `fvqd_ratMin`: for a correlated Brownian motion, a.s. no rational-interval minimum (in `(0,∞)`)
  of either coordinate equals `L`.
* Deterministic reductions + `fvqb_nullMarg` give `fvqd_nullMin`, `fvqd_nullCross`,
  `fvqd_nullLocMin` (no premises, every `p`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

section generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B1 : ℝ≥0 → Ω → ℝ} {D : ℝ → Ω → ℝ}

/-- A rational-interval minimum of `(B₁ + D)/2` a.s. avoids the fixed level `L`. -/
lemma fvqd_L_null (hB : IsPreBrownianReal B1 P) (hD : ∀ r, AEMeasurable (D r) P)
    (hind : IndepFun (fun ω (t : ℝ≥0) => B1 t ω) (fun ω (r : ℚ) => D r ω) P)
    {q q' : ℚ} (h0 : 0 < q) (hqq : q < q') (L : ℝ) :
    P {ω | fva2_rinf (fun t => (B1 t.toNNReal ω + D t ω) / 2) q q' = L ∧
      BddBelow (range fun r : {r : ℚ // q ≤ r ∧ r ≤ q'} =>
        (B1 (r : ℝ).toNNReal ω + D r ω) / 2)} = 0 := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast h0
  set qn := (q : ℝ).toNNReal
  have hne : qn ≠ 0 := by simpa [qn] using hq0
  have : Nonempty {r : ℚ // q ≤ r ∧ r ≤ q'} := ⟨⟨q, le_rfl, hqq.le⟩⟩
  let hh : {r : ℚ // q ≤ r ∧ r ≤ q'} → (ℚ ⊕ ℚ → ℝ) × (ℚ → ℝ) → ℝ := fun r x =>
    (x.1 (Sum.inl 0) + x.1 (Sum.inr ((r : ℚ) - q)) + x.2 r) / 2
  let S : Set ((ℝ × (ℚ ⊕ ℚ → ℝ)) × (ℚ → ℝ)) :=
    {x | ⨅ r, (x.1.1 / 2 + hh r (x.1.2, x.2)) = L ∧
      BddBelow (range fun r => x.1.1 / 2 + hh r (x.1.2, x.2))}
  have hmh : ∀ r, Measurable fun x : (ℝ × (ℚ ⊕ ℚ → ℝ)) × (ℚ → ℝ) =>
      x.1.1 / 2 + hh r (x.1.2, x.2) := fun r => by
    simp only [hh]
    fun_prop
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (Measurable.iInf hmh) measurable_const).inter
      (fva2_measurableSet_bdd hmh)
  let Y : Ω → ℝ := fun ω => B1 qn ω - B1 0 ω
  let Gc : Ω → ℚ ⊕ ℚ → ℝ := fun ω => fva2_Gq (B1 · ω) 0 qn
  let Wd : Ω → ℚ → ℝ := fun ω r => D r ω
  have hset : {ω | fva2_rinf (fun t => (B1 t.toNNReal ω + D t ω) / 2) q q' = L ∧
      BddBelow (range fun r : {r : ℚ // q ≤ r ∧ r ≤ q'} =>
        (B1 (r : ℝ).toNNReal ω + D r ω) / 2)} = {ω | ((Y ω, Gc ω), Wd ω) ∈ S} := by
    ext ω
    have e2 : (fun r : {r : ℚ // q ≤ r ∧ r ≤ q'} =>
        (fun t : ℝ => (B1 t.toNNReal ω + D t ω) / 2) (r : ℝ)) =
        fun r => Y ω / 2 + hh r (Gc ω, Wd ω) := by
      funext r
      have hrq : (q : ℝ) ≤ r := by exact_mod_cast r.2.1
      have hadd : qn + (((r : ℚ) - q : ℚ) : ℝ).toNNReal = ((r : ℚ) : ℝ).toNNReal := by
        rw [← Real.toNNReal_add hq0.le (by push_cast; linarith)]
        congr 1; push_cast; ring
      have hmin : min (((0 : ℚ) : ℝ)).toNNReal (0 : ℝ≥0) = 0 := by simp
      simp only [Gc, Wd, Y, hh, fva2_Gq, Sum.elim_inl, Sum.elim_inr, hmin, hadd]
      ring
    simp only [fva2_rinf, mem_ofPred_eq, S]
    rw [e2]
  rw [hset]
  have hmY : AEMeasurable Y P := (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hmG : AEMeasurable Gc P := by
    refine AEMeasurable.of_eval fun i => ?_
    rcases i with r | r
    · exact hB.aemeasurable _
    · exact (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hmW : AEMeasurable Wd P := AEMeasurable.of_eval (f := Wd) fun r => hD (r : ℝ)
  have hind1 : IndepFun (fun ω => (Y ω, Gc ω)) Wd P :=
    hind.comp (φ := fun g : ℝ≥0 → ℝ => (g qn - g 0, fva2_Gq g 0 qn)) (ψ := id)
      ((by fun_prop : Measurable fun g : ℝ≥0 → ℝ => g qn - g 0).prodMk
        (fva2_measurable_Gq 0 qn))
      measurable_id
  have hind2 : IndepFun Y Gc P := by
    have h := (fva2_indep_incr hB (zero_le (a := qn))).comp (φ := fun f : Unit → ℝ => f ())
      (ψ := fun G : ℝ≥0 ⊕ ℝ≥0 → ℝ => fun i : ℚ ⊕ ℚ =>
        G (Sum.map (fun r : ℚ => (r : ℝ).toNNReal) (fun r : ℚ => (r : ℝ).toNNReal) i))
      (measurable_pi_apply (X := fun _ : Unit => ℝ) ())
      (Measurable.of_eval fun i => measurable_pi_apply _)
    have heq : Gc = (fun G : ℝ≥0 ⊕ ℝ≥0 → ℝ => fun i : ℚ ⊕ ℚ =>
        G (Sum.map (fun r : ℚ => (r : ℝ).toNNReal) (fun r : ℚ => (r : ℝ).toNNReal) i)) ∘
        (fun ω i => fva2_G B1 0 qn i ω) := by
      funext ω i; rcases i with r | r <;> rfl
    rw [heq]; exact h
  refine fva2_null_of_indep (hmY.prodMk hmG) hmW hind1 hS fun d => ?_
  have hS' : MeasurableSet {x : ℝ × (ℚ ⊕ ℚ → ℝ) | (x, d) ∈ S} := measurable_prodMk_right hS
  refine fva2_null_of_indep hmY hmG hind2 hS' fun g => ?_
  refine measure_mono_null (fun ω hω => ?_) (fva2_incr_atom hB hne
    (2 * (L - ⨅ r, hh r (g, d))))
  obtain ⟨h1, h2⟩ := hω
  simp only at h1 h2
  rw [fva2_ciInf_const_add _ _ h2] at h1
  show Y ω = _
  linarith

/-- A.s., no rational-interval minimum of `f` in `(0,∞)` equals `L`. -/
lemma fvqd_L_ae (hB : IsPreBrownianReal B1 P) (hD : ∀ r, AEMeasurable (D r) P)
    (hind : IndepFun (fun ω (t : ℝ≥0) => B1 t ω) (fun ω (r : ℚ) => D r ω) P)
    {f : Ω → ℝ → ℝ} (hfc : ∀ ω, Continuous (f ω))
    (hrep : ∀ᵐ ω ∂P, ∀ t, f ω t = (B1 t.toNNReal ω + D t ω) / 2) (L : ℝ) :
    ∀ᵐ ω ∂P, ∀ q q' : ℚ, (0 : ℝ) < q → q < q' → ¬ fva_IsMinVal (f ω) q q' L := by
  refine ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
  by_cases h : (0 : ℝ) < q ∧ q < q'
  · have hn := measure_eq_zero_iff_ae_notMem.1
      (fvqd_L_null hB hD hind (by exact_mod_cast h.1) h.2 L)
    filter_upwards [hn, hrep] with ω h1 h2 _ _ hL
    have hfe : f ω = fun t => (B1 t.toNNReal ω + D t ω) / 2 := funext h2
    apply h1
    refine ⟨?_, ⟨L, ?_⟩⟩
    · rw [← hfe, fva2_rinf_eq (hfc ω) h.2 hL]
    · rintro _ ⟨r, rfl⟩
      have := hL.2 r ⟨by exact_mod_cast r.2.1, by exact_mod_cast r.2.2⟩
      rw [h2] at this
      exact this
  · filter_upwards with ω h1 h2
    exact absurd ⟨h1, h2⟩ h

end generic

/-- **Rational-interval minima avoid a fixed level** (both coordinates of a correlated Brownian
motion). -/
theorem fvqd_ratMin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} {Z : Ω → PathL} (hZ : IsCorrBM P p Z) (L : ℝ) :
    ∀ᵐ ω ∂P, ∀ q q' : ℚ, (0 : ℝ) < q → q < q' →
      ¬ fva_IsMinVal (fun r => (Z ω r).1) q q' L ∧ ¬ fva_IsMinVal (fun r => (Z ω r).2) q q' L := by
  obtain ⟨_, B, hB, hind, hrep⟩ := hZ
  have hcoord : ∀ ε : ℝ, ∀ f : Ω → ℝ → ℝ, (∀ ω, Continuous (f ω)) →
      (∀ᵐ ω ∂P, ∀ t, f ω t = (B 1 t.toNNReal ω + ε * B 0 (Sheffield.alpha (p : ℝ) * t).toNNReal ω) / 2) →
      ∀ᵐ ω ∂P, ∀ q q' : ℚ, (0 : ℝ) < q → q < q' → ¬ fva_IsMinVal (f ω) q q' L := by
    intro ε f hfc hr
    have hind' : IndepFun (fun ω (t : ℝ≥0) => B 1 t ω)
        (fun ω (r : ℚ) => ε * B 0 (Sheffield.alpha (p : ℝ) * r).toNNReal ω) P :=
      (hind.indepFun (show (1 : Fin 4) ≠ 0 by decide)).comp (φ := id)
        (ψ := fun g : ℝ≥0 → ℝ => fun r : ℚ => ε * g (Sheffield.alpha (p : ℝ) * r).toNNReal)
        measurable_id (Measurable.of_eval fun r => by fun_prop)
    exact fvqd_L_ae (D := fun t ω => ε * B 0 (Sheffield.alpha (p : ℝ) * t).toNNReal ω)
      (hB 1).toIsPreBrownianReal (fun r => ((hB 0).aemeasurable _).const_mul ε) hind' hfc hr L
  have h1 := hcoord 1 (fun ω r => (Z ω r).1) (fun ω => continuous_fst.comp (Z ω).continuous) (by
      filter_upwards [hrep] with ω h t
      rw [h t]; simp only [Lmap]; ring)
  have h2 := hcoord (-1) (fun ω r => (Z ω r).2) (fun ω => continuous_snd.comp (Z ω).continuous)
    (by
      filter_upwards [hrep] with ω h t
      rw [h t]; simp only [Lmap]; ring)
  filter_upwards [h1, h2] with ω h1 h2 q q' hq hqq
  exact ⟨h1 q q' hq hqq, h2 q q' hq hqq⟩

/-- **`fvqb_HypNullMin`** (no premises). -/
theorem fvqd_nullMin (p : unitInterval) : fvqb_HypNullMin p := by
  intro Ω _ P _ Z hZ u c d hcu hd
  have hmarg := (fvqb_nullMarg p P Z hZ d hd (c - u)).1
  filter_upwards [fvqd_ratMin hZ (c - u), hZ.ae_zero,
    measure_eq_zero_iff_ae_notMem.1 hmarg] with ω hR h0 hm hle s hs
  by_contra hns
  push Not at hns
  have heq : (Z ω s).1 = c - u := by linarith [hle s hs]
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [h0] at heq; simp at heq; linarith
  have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  rcases eq_or_lt_of_le hs.2 with hsd | hsd
  · exact hm (show (Z ω d).1 = c - u by rw [← hsd]; exact heq)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hs0'
    obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn hsd
    refine (hR q q' hq1 (by exact_mod_cast hq2.trans hq'1)).1 ⟨⟨s, ⟨hq2.le, hq'1.le⟩, heq⟩,
      fun y hy => ?_⟩
    have := hle y ⟨hq1.le.trans hy.1, hy.2.trans hq'2.le⟩
    linarith

/-- **`fvqb_HypNullCross`** (no premises). -/
theorem fvqd_nullCross (p : unitInterval) : fvqb_HypNullCross p := by
  intro Ω _ P _ Z hZ u c a hcu ha
  have hmarg : ∀ᵐ ω ∂P, 0 < a → (Z ω a).1 ≠ c - u := by
    by_cases ha0 : 0 < a
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (fvqb_nullMarg p P Z hZ a ha0 (c - u)).1]
        with ω h _ using h
    · exact Eventually.of_forall fun ω h => absurd h ha0
  filter_upwards [fvqd_ratMin hZ (c - u), hZ.ae_zero, hmarg] with ω hR h0 hm r har hr hbef ε hε
  by_contra hno
  push Not at hno
  have heq : (Z ω r).1 = c - u := by linarith
  rcases eq_or_lt_of_le har with hra | hra
  · subst hra
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0; rw [h0] at heq; simp at heq; linarith
    · exact hm ha0 heq
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hra
    obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show r < r + ε by linarith)
    refine (hR q q' (ha.trans_lt hq1) (by exact_mod_cast hq2.trans hq'1)).1
      ⟨⟨r, ⟨hq2.le, hq'1.le⟩, heq⟩, fun y hy => ?_⟩
    rcases lt_trichotomy y r with hy' | rfl | hy'
    · have := hbef y ⟨hq1.le.trans hy.1, hy'⟩
      linarith
    · exact heq.ge
    · have := hno y ⟨hy', hy.2.trans_lt hq'2⟩
      linarith

/-- **`fvqb_HypNullLocMin`** (no premises). -/
theorem fvqd_nullLocMin (p : unitInterval) : fvqb_HypNullLocMin p := by
  intro Ω _ P _ Z hZ v
  filter_upwards [fvqd_ratMin hZ (-v)] with ω hR r hr hz ε hε
  by_contra hno
  push Not at hno
  have heq : (Z ω r).2 = -v := by linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (r - ε) < r from
    max_lt hr (by linarith))
  obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show r < r + ε by linarith)
  refine (hR q q' ((le_max_left _ _).trans_lt hq1) (by exact_mod_cast hq2.trans hq'1)).2
    ⟨⟨r, ⟨hq2.le, hq'1.le⟩, heq⟩, fun y hy => ?_⟩
  have := hno y ⟨(le_max_right _ _).trans_lt (hq1.trans_le hy.1), hy.2.trans_lt hq'2⟩
  linarith

end FV
