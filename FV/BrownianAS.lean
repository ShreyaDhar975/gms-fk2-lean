import GMSFK2.BMLemmas3
import FV.BrownianCone

/-!
# FV §2.4: Lemma `lem:cl-level-avoidance` (7) and Corollary `cor:bi-cone-strict` (8), almost surely

For a correlated Brownian motion `Z = (U, V)` (`IsCorrBM`), on windows `(0, b)`:

* **(C)** a.s. `U(q₁) ≠ U(q₂)` for rationals `0 < q₁ < q₂` (`fva2_C_null`): the `B₁`-increment
  is Gaussian with positive variance and independent of the `B₀`-part (Fubini, `fva2_null_of_indep`).
* **(B)** a.s. `min_{[b₀,b₁]} U ≠ min_{[q,q']} U` for rationals `0 < b₀ < b₁ < q < q'`
  (`fva2_B_null`): the increment `B₁(q) − B₁(b₁)` is independent of everything else entering the two
  minima (Gaussian covariance criterion, `fva2_indep_incr`), and has no atoms. Deterministically
  (`fva2_B_det`) this gives that `U` goes below `L` immediately after the first hit `T` of `L`
  (no strong Markov property is needed). Minima are computed over rationals (`fva2_rinf`).
* Second coordinate: `V = (B₁ − B₀(α·))/2` is handled by the same generic lemma (`D = −B₀(α·)`);
  for (A), by the coordinate swap `fva2_isCorrBM_swap` (`B₀ ↦ −B₀`).
* **(A)** is reduced (deterministically, `fva2_A_det1/2`) to `fva2_FirstPassageDip`, the paper's
  claim that `V` dips below `V(T_L)` arbitrarily close to the left of `T_L`. **This step is NOT
  proved here**; `fva2_FirstPassageDip` is an explicit hypothesis of the final theorems, not a
  premise in `FV.Imported`.

Main results: `fva2_CB_corr` (unconditional), `fva2_levelAvoid`, `fva2_cone_strict`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-! ## Probabilistic tools -/

/-- Fubini for an independent pair: if every fibre `{(X, w) ∈ S}` is null, so is `{(X, W) ∈ S}`. -/
lemma fva2_null_of_indep {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {W : Ω → β}
    (hX : AEMeasurable X P) (hW : AEMeasurable W P) (hind : IndepFun X W P)
    {S : Set (α × β)} (hS : MeasurableSet S) (hfib : ∀ w, P {ω | (X ω, w) ∈ S} = 0) :
    P {ω | (X ω, W ω) ∈ S} = 0 := by
  have h1 : P {ω | (X ω, W ω) ∈ S} = (P.map fun ω => (X ω, W ω)) S := by
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hW) hS]; rfl
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hX hW).1 hind, Measure.prod_apply_symm hS]
  have h2 : ∀ w, (P.map X) ((fun x => (x, w)) ⁻¹' S) = 0 := fun w => by
    rw [Measure.map_apply_of_aemeasurable hX (measurable_prodMk_right hS)]
    exact hfib w
  simp [h2]

/-- A non-degenerate Brownian increment has no atoms. -/
lemma fva2_incr_atom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≠ t) (c : ℝ) :
    P {ω | B s ω - B t ω = c} = 0 := by
  have hL := hB.hasLaw_sub s t
  have hv : nndist s.1 t.1 ≠ 0 := by
    rw [ne_eq, nndist_eq_zero]; exact fun h => hst (NNReal.eq h)
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have : P {ω | B s ω - B t ω = c} = (P.map (B s - B t)) {c} := by
    rw [Measure.map_apply_of_aemeasurable hL.aemeasurable (measurableSet_singleton c)]; rfl
  rw [this, hL.map_eq]
  exact measure_singleton c


/-- The pieces of `B1` used in step (B). -/
def fva2_G {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (b q : ℝ≥0) : ℝ≥0 ⊕ ℝ≥0 → Ω → ℝ :=
  Sum.elim (fun r ω => B (min r b) ω) (fun r ω => B (q + r) ω - B q ω)

/-- **Independent increments**: for `b ≤ q`, `B q − B b` is independent of `(B (r ∧ b))_r` together
with `(B (q + r) − B q)_r`. -/
lemma fva2_indep_incr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {b q : ℝ≥0} (hbq : b ≤ q) :
    IndepFun (fun ω (_ : Unit) => B q ω - B b ω) (fun ω i => fva2_G B b q i ω) P := by
  have mX t := hB.aemeasurable t
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm : ∀ t, MemLp (B t) 2 P := fun t => (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun _ ω => B q ω - B b ω)
    (Y := fva2_G B b q)
  · apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (u | r | r)
    · exact ⟨{q, b},
        { toFun x := x ⟨q, by simp⟩ - x ⟨b, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, by simp⟩
    · exact ⟨{min r b},
        { toFun x := x ⟨min r b, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp [fva2_G]⟩
    · exact ⟨{q + r, q},
        { toFun x := x ⟨q + r, by simp⟩ - x ⟨q, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, by simp [fva2_G]⟩
  · intro _; exact (mX q).sub (mX b)
  · rintro (r | r)
    · exact mX _
    · exact (mX _).sub (mX q)
  · rintro _ (r | r)
    · simp only [fva2_G, Sum.elim_inl]
      rw [covariance_fun_sub_left (hm q) (hm b) (hm _), hB.covariance_eval, hB.covariance_eval,
        min_eq_right ((min_le_right r b).trans hbq), min_eq_right (min_le_right r b), sub_self]
    · simp only [fva2_G, Sum.elim_inr]
      rw [covariance_fun_sub_fun_sub (hm q) (hm b) (hm _) (hm q),
        hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
        min_eq_left (le_add_right le_rfl), min_self, min_eq_left (hbq.trans (le_add_right le_rfl)),
        min_eq_left hbq]
      simp


/-! ## Deterministic parts of (B), (C) -/

/-- Infimum of `f` over the rationals of `[b₀, b₁]`. -/
def fva2_rinf (f : ℝ → ℝ) (b0 b1 : ℚ) : ℝ := ⨅ r : {r : ℚ // b0 ≤ r ∧ r ≤ b1}, f r

lemma fva2_rinf_eq {f : ℝ → ℝ} (hf : Continuous f) {b0 b1 : ℚ} (h01 : b0 < b1) {L : ℝ}
    (hL : fva_IsMinVal f b0 b1 L) : fva2_rinf f b0 b1 = L := by
  have : Nonempty {r : ℚ // b0 ≤ r ∧ r ≤ b1} := ⟨⟨b0, le_rfl, h01.le⟩⟩
  have h01' : (b0 : ℝ) < b1 := by exact_mod_cast h01
  have hlow : ∀ r : {r : ℚ // b0 ≤ r ∧ r ≤ b1}, L ≤ f r := fun r =>
    hL.2 r ⟨by exact_mod_cast r.2.1, by exact_mod_cast r.2.2⟩
  have hbdd : BddBelow (range fun r : {r : ℚ // b0 ≤ r ∧ r ≤ b1} => f r) :=
    ⟨L, by rintro _ ⟨r, rfl⟩; exact hlow r⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_ciInf hlow)
  obtain ⟨y, hy, hfy⟩ := hL.1
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf y ε hε
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (b0 : ℝ) (y - δ) < min (b1 : ℝ) (y + δ) from
    max_lt (lt_min h01' (by linarith [hy.1]) ) (lt_min (by linarith [hy.2]) (by linarith)))
  have hb0r : (b0 : ℝ) ≤ r := (le_max_left _ _).trans hr1.le
  have hrb1 : (r : ℝ) ≤ b1 := hr2.le.trans (min_le_left _ _)
  have hd : dist (r : ℝ) y < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (b0 : ℝ) (y - δ), min_le_right (b1 : ℝ) (y + δ)]
  have h1 := hball r hd
  rw [Real.dist_eq, hfy, abs_lt] at h1
  have h2 := ciInf_le hbdd ⟨r, by exact_mod_cast hb0r, by exact_mod_cast hrb1⟩
  unfold fva2_rinf
  linarith [h1.2]

/-- **(B), deterministic step.** If no rational interval minimum `min_{[b₀,b₁]} f` equals a later
rational interval minimum `min_{[q,q']} f`, then `f` goes below `L` right after the first hit `T`. -/
lemma fva2_B_det {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ b0 b1 q q' : ℚ, a < b0 → b0 < b1 → b1 < q → q < q' → ∀ L,
      fva_IsMinVal f b0 b1 L → ¬ fva_IsMinVal f q q' L) :
    ∀ b0 b1 q : ℚ, ∀ L T : ℝ, a < b0 → b0 < b1 → b1 < q → fva_IsMinVal f b0 b1 L →
      L < f q → fva_FirstHit f q L T → T < b → ∀ ε > 0, ∃ r ∈ Ioo T (T + ε), f r < L := by
  intro b0 b1 q L T hab0 hb01 hb1q hmin hLq hFH _ ε hε
  by_contra hno
  push Not at hno
  obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn (show T < T + ε by linarith)
  refine h b0 b1 q q' hab0 hb01 hb1q (by exact_mod_cast hFH.1.trans_lt hq'1) L hmin
    ⟨⟨T, ⟨hFH.1, hq'1.le⟩, hFH.2.1⟩, fun y hy => ?_⟩
  rcases lt_trichotomy y T with hy' | rfl | hy'
  · by_contra hlt
    push Not at hlt
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hy.1 hf.continuousOn ⟨hlt.le, hLq.le⟩
    exact hFH.2.2 z hz.1 (hz.2.trans_lt hy') hfz
  · exact hFH.2.1.ge
  · exact hno y ⟨hy', hy.2.trans_lt hq'2⟩

/-- **(C), deterministic step.** -/
lemma fva2_C_det {f : ℝ → ℝ} {a b : ℝ} (h : ∀ q1 q2 : ℚ, a < q1 → q1 < q2 → f q1 ≠ f q2) :
    ∀ c d : ℚ, a < c → c < d → (d : ℝ) < b →
      ∃ q1 q2 : ℚ, (c : ℝ) < q1 ∧ (q1 : ℝ) < d ∧ (c : ℝ) < q2 ∧ (q2 : ℝ) < d ∧ f q1 ≠ f q2 := by
  intro c d hac hcd _
  have hcd' : (c : ℝ) < d := by exact_mod_cast hcd
  have hq : (2 * c + d) / 3 < (c + 2 * d) / 3 := by linarith
  refine ⟨(2 * c + d) / 3, (c + 2 * d) / 3, ?_, ?_, ?_, ?_, h _ _ ?_ hq⟩
  all_goals push_cast
  all_goals linarith

/-! ## (C), probabilistic step -/

section generic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B1 : ℝ≥0 → Ω → ℝ} {D : ℝ → Ω → ℝ}

lemma fva2_C_null (hB : IsPreBrownianReal B1 P) (hD : ∀ r, AEMeasurable (D r) P)
    (hind : IndepFun (fun ω (t : ℝ≥0) => B1 t ω) (fun ω (r : ℚ) => D r ω) P)
    {q1 q2 : ℚ} (h0 : 0 ≤ q1) (h12 : q1 < q2) :
    P {ω | B1 (q1 : ℝ).toNNReal ω + D q1 ω = B1 (q2 : ℝ).toNNReal ω + D q2 ω} = 0 := by
  have hne : (q2 : ℝ).toNNReal ≠ (q1 : ℝ).toNNReal := by
    intro h
    have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [Real.coe_toNNReal', ] at h'
    have : (q1 : ℝ) < q2 := by exact_mod_cast h12
    have : (0 : ℝ) ≤ q1 := by exact_mod_cast h0
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h'
    linarith
  let S : Set (ℝ × (ℚ → ℝ)) := {p | p.1 = p.2 q1 - p.2 q2}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun measurable_fst
      (((measurable_pi_apply q1).comp measurable_snd).sub ((measurable_pi_apply q2).comp measurable_snd))
  have hset : {ω | B1 (q1 : ℝ).toNNReal ω + D q1 ω = B1 (q2 : ℝ).toNNReal ω + D q2 ω} =
      {ω | ((B1 (q2 : ℝ).toNNReal ω - B1 (q1 : ℝ).toNNReal ω), fun r : ℚ => D r ω) ∈ S} := by
    ext ω; simp only [mem_ofPred_eq, S]; constructor <;> intro h <;> linarith
  rw [hset]
  refine fva2_null_of_indep ((hB.aemeasurable _).sub (hB.aemeasurable _))
    (AEMeasurable.of_eval (f := fun ω (r : ℚ) => D r ω) fun r => hD (r : ℝ))
    (hind.comp (φ := fun g : ℝ≥0 → ℝ => g (q2 : ℝ).toNNReal - g (q1 : ℝ).toNNReal) (ψ := id)
      ((measurable_pi_apply _).sub (measurable_pi_apply _)) measurable_id) hS fun w => ?_
  exact fva2_incr_atom hB hne _

lemma fva2_ciInf_const_add {ι : Type*} [Nonempty ι] (c : ℝ) (g : ι → ℝ)
    (hb : BddBelow (range fun i => c + g i)) : ⨅ i, (c + g i) = c + ⨅ i, g i := by
  obtain ⟨M, hM⟩ := hb
  have hb' : BddBelow (range g) := ⟨M - c, by
    rintro _ ⟨i, rfl⟩; have := hM ⟨i, rfl⟩; simp only at this; linarith⟩
  have hb : BddBelow (range fun i => c + g i) := ⟨M, hM⟩
  have h1 : (⨅ i, (c + g i)) - c ≤ ⨅ i, g i := le_ciInf fun i => by linarith [ciInf_le hb i]
  have h2 : c + ⨅ i, g i ≤ ⨅ i, (c + g i) := le_ciInf fun i => by linarith [ciInf_le hb' i]
  linarith

lemma fva2_measurableSet_bdd {δ ι : Type*} [MeasurableSpace δ] [Countable ι] {F : ι → δ → ℝ}
    (hF : ∀ i, Measurable (F i)) : MeasurableSet {x | BddBelow (range fun i => F i x)} := by
  have : {x | BddBelow (range fun i => F i x)} = ⋃ n : ℕ, ⋂ i, {x | -(n : ℝ) ≤ F i x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨M, hM⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (-M)
      exact ⟨n, fun i => by have := hM ⟨i, rfl⟩; simp only at this; linarith⟩
    · rintro ⟨n, hn⟩
      exact ⟨-(n : ℝ), by rintro _ ⟨i, rfl⟩; exact hn i⟩
  rw [this]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (hF i)

/-- The `B₁`-pieces of step (B), on rational indices. -/
def fva2_Gq (g : ℝ≥0 → ℝ) (b q : ℝ≥0) : ℚ ⊕ ℚ → ℝ :=
  Sum.elim (fun r => g (min (r : ℝ).toNNReal b)) (fun r => g (q + (r : ℝ).toNNReal) - g q)

lemma fva2_measurable_Gq (b q : ℝ≥0) : Measurable fun g : ℝ≥0 → ℝ => fva2_Gq g b q := by
  refine Measurable.of_eval fun i => ?_
  rcases i with r | r
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- The rational-interval-minimum event of step (B). -/
def fva2_Bev (B1 : ℝ≥0 → Ω → ℝ) (D : ℝ → Ω → ℝ) (b0 b1 q q' : ℚ) : Set Ω :=
  {ω | fva2_rinf (fun t => (B1 t.toNNReal ω + D t ω) / 2) b0 b1 =
      fva2_rinf (fun t => (B1 t.toNNReal ω + D t ω) / 2) q q' ∧
    BddBelow (range fun r : {r : ℚ // q ≤ r ∧ r ≤ q'} => (B1 (r : ℝ).toNNReal ω + D r ω) / 2)}

/-- **(B), probabilistic step**: two rational-interval minima are a.s. different. -/
lemma fva2_B_null (hB : IsPreBrownianReal B1 P) (hD : ∀ r, AEMeasurable (D r) P)
    (hind : IndepFun (fun ω (t : ℝ≥0) => B1 t ω) (fun ω (r : ℚ) => D r ω) P)
    {b0 b1 q q' : ℚ} (h0 : 0 ≤ b0) (h01 : b0 < b1) (h1q : b1 < q) (hqq : q < q') :
    P (fva2_Bev B1 D b0 b1 q q') = 0 := by
  classical
  have hq0 : (0 : ℝ) ≤ q := by
    have : (0 : ℚ) ≤ q := by linarith
    exact_mod_cast this
  have hb10 : (0 : ℝ) ≤ b1 := by
    have : (0 : ℚ) ≤ b1 := by linarith
    exact_mod_cast this
  have hb1q : (b1 : ℝ) < q := by exact_mod_cast h1q
  set bn := (b1 : ℝ).toNNReal
  set qn := (q : ℝ).toNNReal
  have hbq : bn ≤ qn := Real.toNNReal_le_toNNReal hb1q.le
  have hne : qn ≠ bn := by
    intro h
    have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [qn, bn, Real.coe_toNNReal _ hq0, Real.coe_toNNReal _ hb10] at h'
    linarith
  have : Nonempty {r : ℚ // q ≤ r ∧ r ≤ q'} := ⟨⟨q, le_rfl, hqq.le⟩⟩
  -- the measurable functionals
  let Φ1 : (ℚ ⊕ ℚ → ℝ) × (ℚ → ℝ) → ℝ := fun x =>
    ⨅ r : {r : ℚ // b0 ≤ r ∧ r ≤ b1}, (x.1 (Sum.inl r) + x.2 r) / 2
  let hh : {r : ℚ // q ≤ r ∧ r ≤ q'} → (ℚ ⊕ ℚ → ℝ) × (ℚ → ℝ) → ℝ := fun r x =>
    (x.1 (Sum.inl b1) + x.1 (Sum.inr ((r : ℚ) - q)) + x.2 r) / 2
  let S : Set ((ℝ × (ℚ ⊕ ℚ → ℝ)) × (ℚ → ℝ)) :=
    {x | Φ1 (x.1.2, x.2) = ⨅ r, (x.1.1 / 2 + hh r (x.1.2, x.2)) ∧
      BddBelow (range fun r => x.1.1 / 2 + hh r (x.1.2, x.2))}
  have hmΦ : Measurable fun x : (ℝ × (ℚ ⊕ ℚ → ℝ)) × (ℚ → ℝ) => Φ1 (x.1.2, x.2) := by
    refine Measurable.iInf fun r => ?_
    fun_prop
  have hmh : ∀ r, Measurable fun x : (ℝ × (ℚ ⊕ ℚ → ℝ)) × (ℚ → ℝ) =>
      x.1.1 / 2 + hh r (x.1.2, x.2) := fun r => by
    simp only [hh]
    fun_prop
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun hmΦ (Measurable.iInf hmh)).inter (fva2_measurableSet_bdd hmh)
  -- the random variables
  let Y : Ω → ℝ := fun ω => B1 qn ω - B1 bn ω
  let Gc : Ω → ℚ ⊕ ℚ → ℝ := fun ω => fva2_Gq (B1 · ω) bn qn
  let Wd : Ω → ℚ → ℝ := fun ω r => D r ω
  -- the event as a preimage
  have hset : fva2_Bev B1 D b0 b1 q q' = {ω | ((Y ω, Gc ω), Wd ω) ∈ S} := by
    ext ω
    have e1 : (fun r : {r : ℚ // b0 ≤ r ∧ r ≤ b1} =>
        (fun t : ℝ => (B1 t.toNNReal ω + D t ω) / 2) (r : ℝ)) =
        fun r : {r : ℚ // b0 ≤ r ∧ r ≤ b1} => (Gc ω (Sum.inl (r : ℚ)) + Wd ω r) / 2 := by
      funext r
      have hr : ((r : ℚ) : ℝ).toNNReal ≤ bn :=
        Real.toNNReal_le_toNNReal (by exact_mod_cast r.2.2)
      simp only [Gc, Wd, fva2_Gq, Sum.elim_inl, min_eq_left hr]
    have e2 : (fun r : {r : ℚ // q ≤ r ∧ r ≤ q'} =>
        (fun t : ℝ => (B1 t.toNNReal ω + D t ω) / 2) (r : ℝ)) =
        fun r => Y ω / 2 + hh r (Gc ω, Wd ω) := by
      funext r
      have hrq : (q : ℝ) ≤ r := by exact_mod_cast r.2.1
      have hadd : qn + (((r : ℚ) - q : ℚ) : ℝ).toNNReal = ((r : ℚ) : ℝ).toNNReal := by
        rw [← Real.toNNReal_add hq0 (by push_cast; linarith)]
        congr 1; push_cast; ring
      have hmin : min ((b1 : ℚ) : ℝ).toNNReal bn = bn := min_self _
      simp only [Gc, Wd, Y, hh, fva2_Gq, Sum.elim_inl, Sum.elim_inr, hmin, hadd]
      ring
    simp only [fva2_Bev, fva2_rinf, mem_ofPred_eq, S, Φ1]
    rw [e1, e2]
  rw [hset]
  have hmY : AEMeasurable Y P := (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hmG : AEMeasurable Gc P := by
    refine AEMeasurable.of_eval fun i => ?_
    rcases i with r | r
    · exact hB.aemeasurable _
    · exact (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hmW : AEMeasurable Wd P := AEMeasurable.of_eval (f := Wd) fun r => hD (r : ℝ)
  -- outer independence: `(Y, Gc) ⊥ D`
  have hind1 : IndepFun (fun ω => (Y ω, Gc ω)) Wd P :=
    hind.comp (φ := fun g : ℝ≥0 → ℝ => (g qn - g bn, fva2_Gq g bn qn)) (ψ := id)
      ((by fun_prop : Measurable fun g : ℝ≥0 → ℝ => g qn - g bn).prodMk
        (fva2_measurable_Gq bn qn))
      measurable_id
  -- inner independence: `Y ⊥ Gc`
  have hind2 : IndepFun Y Gc P := by
    have h := (fva2_indep_incr hB hbq).comp (φ := fun f : Unit → ℝ => f ())
      (ψ := fun G : ℝ≥0 ⊕ ℝ≥0 → ℝ => fun i : ℚ ⊕ ℚ =>
        G (Sum.map (fun r : ℚ => (r : ℝ).toNNReal) (fun r : ℚ => (r : ℝ).toNNReal) i))
      (measurable_pi_apply (X := fun _ : Unit => ℝ) ()) (Measurable.of_eval fun i => measurable_pi_apply _)
    have heq : Gc = (fun G : ℝ≥0 ⊕ ℝ≥0 → ℝ => fun i : ℚ ⊕ ℚ =>
        G (Sum.map (fun r : ℚ => (r : ℝ).toNNReal) (fun r : ℚ => (r : ℝ).toNNReal) i)) ∘
        (fun ω i => fva2_G B1 bn qn i ω) := by
      funext ω i; rcases i with r | r <;> rfl
    rw [heq]; exact h
  refine fva2_null_of_indep (hmY.prodMk hmG) hmW hind1 hS fun d => ?_
  have hS' : MeasurableSet {x : ℝ × (ℚ ⊕ ℚ → ℝ) | (x, d) ∈ S} := measurable_prodMk_right hS
  refine fva2_null_of_indep hmY hmG hind2 hS' fun g => ?_
  refine measure_mono_null (fun ω hω => ?_) (fva2_incr_atom hB hne
    (2 * (Φ1 (g, d) - ⨅ r, hh r (g, d))))
  obtain ⟨h1, h2⟩ := hω
  simp only at h1 h2
  rw [fva2_ciInf_const_add _ _ h2] at h1
  show Y ω = _
  linarith

/-- **(C) and (B) almost surely**, for a coordinate `f = (B₁ + D)/2` with `D ⊥ B₁`. -/
lemma fva2_CB_generic (hB : IsPreBrownianReal B1 P) (hD : ∀ r, AEMeasurable (D r) P)
    (hind : IndepFun (fun ω (t : ℝ≥0) => B1 t ω) (fun ω (r : ℚ) => D r ω) P)
    {f : Ω → ℝ → ℝ} (hfc : ∀ᵐ ω ∂P, Continuous (f ω))
    (hrep : ∀ᵐ ω ∂P, ∀ t, f ω t = (B1 t.toNNReal ω + D t ω) / 2) :
    ∀ᵐ ω ∂P, (∀ q1 q2 : ℚ, (0 : ℝ) < q1 → q1 < q2 → f ω q1 ≠ f ω q2) ∧
      (∀ b0 b1 q q' : ℚ, (0 : ℝ) < b0 → b0 < b1 → b1 < q → q < q' → ∀ L,
        fva_IsMinVal (f ω) b0 b1 L → ¬ fva_IsMinVal (f ω) q q' L) := by
  refine (ae_all_iff.2 fun q1 => ae_all_iff.2 fun q2 => ?_).and
    (ae_all_iff.2 fun b0 => ae_all_iff.2 fun b1 => ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_)
  · by_cases h : 0 < q1 ∧ q1 < q2
    · have hn := measure_eq_zero_iff_ae_notMem.1 (fva2_C_null hB hD hind h.1.le h.2)
      filter_upwards [hn, hrep] with ω h1 h2 _ _ heq
      rw [h2, h2] at heq
      exact h1 (show _ = _ by linarith)
    · filter_upwards with ω h1 h2
      exact absurd ⟨by exact_mod_cast h1, h2⟩ h
  · by_cases h : 0 < b0 ∧ b0 < b1 ∧ b1 < q ∧ q < q'
    · have hn := measure_eq_zero_iff_ae_notMem.1
        (fva2_B_null hB hD hind h.1.le h.2.1 h.2.2.1 h.2.2.2)
      filter_upwards [hn, hrep, hfc] with ω h1 h2 h3 _ _ _ _ L hL1 hL2
      have hfe : f ω = fun t => (B1 t.toNNReal ω + D t ω) / 2 := funext h2
      apply h1
      refine ⟨?_, ⟨L, ?_⟩⟩
      · rw [← hfe, fva2_rinf_eq h3 h.2.1 hL1, fva2_rinf_eq h3 h.2.2.2 hL2]
      · rintro _ ⟨r, rfl⟩
        have := hL2.2 r ⟨by exact_mod_cast r.2.1, by exact_mod_cast r.2.2⟩
        rw [h2] at this
        exact this
    · filter_upwards with ω h1 h2 h3 h4
      exact absurd ⟨by exact_mod_cast h1, h2, h3, h4⟩ h

end generic


/-! ## (C) and (B) for the correlated Brownian motion -/

/-- The `(C)` and `(B)` conjuncts of `fva_ABC` for the coordinate `f` on `(a,b)`. -/
def fva2_CB (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ c d : ℚ, a < c → c < d → (d : ℝ) < b →
      ∃ q1 q2 : ℚ, (c : ℝ) < q1 ∧ (q1 : ℝ) < d ∧ (c : ℝ) < q2 ∧ (q2 : ℝ) < d ∧ f q1 ≠ f q2) ∧
  (∀ b0 b1 q : ℚ, ∀ L T : ℝ, a < b0 → b0 < b1 → b1 < q → fva_IsMinVal f b0 b1 L →
      L < f q → fva_FirstHit f q L T → T < b → ∀ ε > 0, ∃ r ∈ Ioo T (T + ε), f r < L)

lemma fva2_CB_coord {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin 4 → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsBrownianReal (B i) P)
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P) (α ε : ℝ)
    {f : Ω → ℝ → ℝ} (hfc : ∀ ω, Continuous (f ω))
    (hrep : ∀ᵐ ω ∂P, ∀ t, f ω t = (B 1 t.toNNReal ω + ε * B 0 (α * t).toNNReal ω) / 2) :
    ∀ᵐ ω ∂P, ∀ b, fva2_CB (f ω) 0 b := by
  have hind' : IndepFun (fun ω (t : ℝ≥0) => B 1 t ω)
      (fun ω (r : ℚ) => ε * B 0 (α * r).toNNReal ω) P :=
    (hind.indepFun (show (1 : Fin 4) ≠ 0 by decide)).comp (φ := id)
      (ψ := fun g : ℝ≥0 → ℝ => fun r : ℚ => ε * g (α * r).toNNReal) measurable_id
      (Measurable.of_eval fun r => by fun_prop)
  have h := fva2_CB_generic (D := fun t ω => ε * B 0 (α * t).toNNReal ω) (hB 1).toIsPreBrownianReal
    (fun r => ((hB 0).aemeasurable _).const_mul ε) hind' (Filter.Eventually.of_forall hfc) hrep
  filter_upwards [h] with ω hω b
  exact ⟨fva2_C_det hω.1, fva2_B_det (hfc ω) hω.2⟩

/-- **(C), (B) for both coordinates of a correlated Brownian motion**, almost surely, on every
window `(0,b)`. -/
theorem fva2_CB_corr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ b, fva2_CB (fun r => (Z ω r).1) 0 b ∧ fva2_CB (fun r => (Z ω r).2) 0 b := by
  obtain ⟨_, B, hB, hind, hrep⟩ := hZ
  have h1 := fva2_CB_coord hB hind (Sheffield.alpha (p : ℝ)) 1
    (f := fun ω r => (Z ω r).1) (fun ω => continuous_fst.comp (Z ω).continuous) (by
      filter_upwards [hrep] with ω h t
      rw [h t]; simp only [Lmap]; ring)
  have h2 := fva2_CB_coord hB hind (Sheffield.alpha (p : ℝ)) (-1)
    (f := fun ω r => (Z ω r).2) (fun ω => continuous_snd.comp (Z ω).continuous) (by
      filter_upwards [hrep] with ω h t
      rw [h t]; simp only [Lmap]; ring)
  filter_upwards [h1, h2] with ω h1 h2 b
  exact ⟨h1 b, h2 b⟩


/-! ## Symmetry: swapping the coordinates of a correlated Brownian motion -/

/-- The coordinate swap `(U, V) ↦ (V, U)` on paths. -/
def fva2_swap (w : PathL) : PathL := (ContinuousMap.mk Prod.swap continuous_swap).comp w

/-- Swapping the coordinates of a correlated Brownian motion gives a correlated Brownian motion
(with `B₀` replaced by `−B₀`). -/
lemma fva2_isCorrBM_swap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}
    {Z : Ω → PathL} (hZ : IsCorrBM P p Z) : IsCorrBM P p (fun ω => fva2_swap (Z ω)) := by
  obtain ⟨hm, B, hB, hind, hrep⟩ := hZ
  refine ⟨(ContinuousMap.continuous_postcomp _).measurable.comp hm,
    fun i => if i = 0 then -B 0 else B i, fun i => ?_, ?_, ?_⟩
  · by_cases h : i = 0
    · simp only [h, ite_true]; exact (hB 0).neg
    · simp only [h, ite_false]; exact hB i
  · have := hind.comp (fun i (g : ℝ≥0 → ℝ) => if i = 0 then -g else g) (fun i => by
      by_cases h : i = 0
      · simp only [h, ite_true]; exact measurable_neg
      · simp only [h, ite_false]; exact measurable_id)
    convert this using 2 with i
    funext ω t
    by_cases h : i = 0
    · simp [h]
    · simp [h]
  · filter_upwards [hrep] with ω h t
    simp only [fva2_swap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h t, Lmap,
      ite_true, Pi.neg_apply, Prod.swap_prod_mk]
    ext <;> simp; ring

/-! ## (A): first passage to an earlier minimum level is not a weak cone time -/

/-- The **unproved remaining step** of the proof of Lemma 7 (the paper's claim "`T_L` cannot be a
weak cone time", in the form actually established there): for rationals `0 < b₀ < b₁ < q`, the
level `L = min_{[b₀,b₁]} U` and the first hit `T` of `L` after `q` (where `U(q) > L`), the *other*
coordinate takes values below `V(T)` arbitrarily close to `T` from the left. -/
def fva2_DipProp (Z : ℝ → ℝ × ℝ) : Prop :=
  ∀ b0 b1 q : ℚ, (0 : ℝ) < b0 → b0 < b1 → b1 < q → ∀ L T : ℝ,
    fva_IsMinVal (fun r => (Z r).1) b0 b1 L → L < (Z q).1 → fva_FirstHit (fun r => (Z r).1) q L T →
    ∀ ε > 0, ∃ s ∈ Ioo (T - ε) T, (Z s).2 < (Z T).2

/-- **NOT a premise: the unproved step (A)** of Lemma `lem:cl-level-avoidance`, stated for every
correlated Brownian motion with parameter `p ∈ (0, 1/2)` (for `p ≥ 1/2`, `α = 0` and
`U = V`, so the property fails; the restriction is essential). (Its proof in the paper uses the Markov property at
the rational time `q`, the first-passage/time-reversal representation `U(T−s) − U(T) = |B³(s)|`,
`V(T−s) − V(T) = ρ|B³(s)| + W(s)`, and Blumenthal's 0-1 law; none of this is formalized here.) -/
def fva2_FirstPassageDip : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → PathL),
    IsCorrBM P p Z → ∀ᵐ ω ∂P, fva2_DipProp (Z ω)

/-- The `(A)` conjunct of `fva_ABC` for the first coordinate, from `fva2_DipProp`. -/
lemma fva2_A_det1 {Z : ℝ → ℝ × ℝ} (h : fva2_DipProp Z) (b : ℝ) :
    ∀ b0 b1 q : ℚ, ∀ L T : ℝ, 0 < (b0 : ℝ) → b0 < b1 → b1 < q →
      fva_IsMinVal (fun r => (Z r).1) b0 b1 L → L < (Z q).1 →
      fva_FirstHit (fun r => (Z r).1) q L T → T < b → ¬ fva_ConeIn Z 0 T := by
  rintro b0 b1 q L T h0 h01 h1q hL hLq hFH - ⟨t', -, ht'T, hc⟩
  obtain ⟨s, hs, hlt⟩ := h b0 b1 q h0 h01 h1q L T hL hLq hFH (T - t') (by linarith)
  have := (hc s ⟨by linarith [hs.1], hs.2.le⟩).2
  linarith

/-- The `(A)` conjunct of `fva_ABC` for the second coordinate, from `fva2_DipProp` of the
swapped path. -/
lemma fva2_A_det2 {Z : ℝ → ℝ × ℝ} (h : fva2_DipProp fun t => (Z t).swap) (b : ℝ) :
    ∀ b0 b1 q : ℚ, ∀ L T : ℝ, 0 < (b0 : ℝ) → b0 < b1 → b1 < q →
      fva_IsMinVal (fun r => (Z r).2) b0 b1 L → L < (Z q).2 →
      fva_FirstHit (fun r => (Z r).2) q L T → T < b → ¬ fva_ConeIn Z 0 T := by
  rintro b0 b1 q L T h0 h01 h1q hL hLq hFH - ⟨t', -, ht'T, hc⟩
  obtain ⟨s, hs, hlt⟩ := h b0 b1 q h0 h01 h1q L T hL hLq hFH (T - t') (by linarith)
  have := (hc s ⟨by linarith [hs.1], hs.2.le⟩).1
  simp only [Prod.snd_swap] at hlt
  linarith

/-! ## Lemma 7 and Corollary 8 -/

/-- **Lemma `lem:cl-level-avoidance`** (one-sided correlated Brownian motion, windows in `(0,∞)`),
conditional on the unproved step `fva2_FirstPassageDip` (NOT a premise; see its docstring).
Steps (B) and (C) are fully proved here (`fva2_CB_corr`). -/
theorem fva2_levelAvoid (hDip : fva2_FirstPassageDip) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ b, fva_LevelAvoidOn (Z ω) 0 b := by
  filter_upwards [fva2_CB_corr hZ, hDip p hp0 hp1 P Z hZ, hDip p hp0 hp1 P _ (fva2_isCorrBM_swap hZ)]
    with ω hCB hA1 hA2 b
  exact fva_avoid_of_ABC (Z ω).continuous ⟨(hCB b).1.1, (hCB b).1.2, fva2_A_det1 hA1 b⟩
    ⟨(hCB b).2.1, (hCB b).2.2, fva2_A_det2 hA2 b⟩

/-- **Corollary `cor:bi-cone-strict`** (one-sided correlated Brownian motion), conditional on the
unproved step `fva2_FirstPassageDip`. -/
theorem fva2_cone_strict (hDip : fva2_FirstPassageDip) {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 < s → s < t → (∀ r ∈ Icc s t, InCone (Z ω) t r) →
      ∀ u ∈ Ioo s t, (Z ω t).1 < (Z ω u).1 ∧ (Z ω t).2 < (Z ω u).2 := by
  filter_upwards [fva2_levelAvoid hDip hp0 hp1 hZ] with ω h s t hs hst hc
  exact fva_cone_strict_of_avoid (h (t + 1)) hs hst (by linarith) hc


end FV
