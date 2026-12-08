import GMSConeTimes.LoopWord
import Mathlib.Probability.Moments.SubGaussian

/-!
# FV §10: amplification over blocks, the probabilistic core (Lemma `lem:lb-amplification`)

Generic setting: `G r X k s t` is a predicate (position `k`, interval `[s,t]`, scale `r`) which is
local under `AllM`: on all-matched words it depends only on the letters in `[s,t]`.
`fvl_a_cnt G X s r` is the number of `k ∈ [s, s+r)` with `G r X k s (s+r-1)`.

* `fvl_a_iIndepSet`: events depending on pairwise disjoint finite coordinate sets are independent.
* `fvl_a_bad`: the bad-block event, a function of the block's coordinates only, which agrees with
  `cnt < (1-u) r` on `AllM`.
* `fvl_a_hoeffding`: Hoeffding for the number of bad blocks among `m` blocks of length `r`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.LP
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

/-- Locality of `G` under `AllM`. -/
def fvl_a_Local (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ (r : ℕ) (X X' : Seq) (k s t : ℤ), AllM X → AllM X' →
    (∀ j, s ≤ j → j ≤ t → X j = X' j) → (G r X k s t ↔ G r X' k s t)

/-- The number of good positions of the block `[s, s+r-1]`. -/
def fvl_a_cnt (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) (X : Seq) (s : ℤ) (r : ℕ) : ℕ :=
  ((Finset.Ico s (s + r)).filter (fun k => G r X k s (s + r - 1))).card

/-- The block `[s, s+r-1]` as a finset. -/
def fvl_a_blk (s : ℤ) (r : ℕ) : Finset ℤ := Finset.Icc s (s + r - 1)

/-- The bad-block event: no all-matched word agreeing with `X` on the block has
`(1-u) r` good positions. -/
def fvl_a_bad (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) (u : ℝ) (s : ℤ) (r : ℕ) : Set Seq :=
  {X | ¬ ∃ X', AllM X' ∧ (∀ i ∈ fvl_a_blk s r, X' i = X i) ∧
    (1 - u) * r ≤ (fvl_a_cnt G X' s r : ℝ)}

lemma fvl_a_bad_depOn (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) (u : ℝ) (s : ℤ) (r : ℕ) :
    Sheffield.Proved.IS.DepOn (fvl_a_blk s r) (fvl_a_bad G u s r) := by
  intro X Y h
  simp only [fvl_a_bad, Set.mem_ofPred_eq]
  refine not_congr ⟨fun ⟨X', h1, h2, h3⟩ => ⟨X', h1, fun i hi => (h2 i hi).trans (h i hi), h3⟩,
    fun ⟨X', h1, h2, h3⟩ => ⟨X', h1, fun i hi => (h2 i hi).trans (h i hi).symm, h3⟩⟩

lemma fvl_a_bad_meas (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) (u : ℝ) (s : ℤ) (r : ℕ) :
    MeasurableSet (fvl_a_bad G u s r) := (fvl_a_bad_depOn G u s r).measurableSet

/-- On `AllM`, a word outside the bad event has `(1-u) r` good positions. -/
lemma fvl_a_cnt_of_not_bad {G : ℕ → Seq → ℤ → ℤ → ℤ → Prop} (hG : fvl_a_Local G) {u : ℝ}
    {s : ℤ} {r : ℕ} {X : Seq} (hX : AllM X) (h : X ∉ fvl_a_bad G u s r) :
    (1 - u) * r ≤ (fvl_a_cnt G X s r : ℝ) := by
  simp only [fvl_a_bad, Set.mem_ofPred_eq, not_not] at h
  obtain ⟨X', h1, h2, h3⟩ := h
  have : fvl_a_cnt G X' s r = fvl_a_cnt G X s r := by
    unfold fvl_a_cnt
    congr 1
    refine Finset.filter_congr fun k _ => hG r X' X k s _ h1 hX fun j hj1 hj2 => h2 j
      (by simp only [fvl_a_blk, Finset.mem_Icc]; omega)
  rwa [this] at h3

/-- The bad event has probability at most `u` when the good event has probability `≥ 1-u`. -/
lemma fvl_a_bad_le (p : unitInterval) (G : ℕ → Seq → ℤ → ℤ → ℤ → Prop) {u : ℝ} (s : ℤ) (r : ℕ)
    (h : ENNReal.ofReal (1 - u) ≤ mu p {X | (1 - u) * r ≤ (fvl_a_cnt G X s r : ℝ)}) :
    mu p (fvl_a_bad G u s r) ≤ ENNReal.ofReal u := by
  have hsub : {X | (1 - u) * r ≤ (fvl_a_cnt G X s r : ℝ)} ∩ {X | AllM X} ⊆
      (fvl_a_bad G u s r)ᶜ := by
    rintro X ⟨h1, h2⟩ hb
    exact hb ⟨X, h2, fun _ _ => rfl, h1⟩
  have hnull : mu p {X | AllM X}ᶜ = 0 := GMS.LP.ae_allM p
  have h1 : ENNReal.ofReal (1 - u) ≤ mu p (fvl_a_bad G u s r)ᶜ :=
    h.trans ((measure_inter_conull hnull).symm.le.trans (measure_mono hsub))
  rw [prob_compl_eq_one_sub (fvl_a_bad_meas G u s r)] at h1
  have hfin : mu p (fvl_a_bad G u s r) ≠ ∞ := measure_ne_top _ _
  have hle : (mu p (fvl_a_bad G u s r)).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  rw [← ENNReal.ofReal_toReal hfin] at h1 ⊢
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg] at h1
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h1
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Events depending on pairwise disjoint finite coordinate sets are independent. -/
lemma fvl_a_iIndepSet (p : unitInterval) {T : ℕ → Finset ℤ}
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) {A : ℕ → Set Seq}
    (hA : ∀ i, Sheffield.Proved.IS.DepOn (T i) (A i)) : iIndepSet A (mu p) := by
  rw [iIndepSet_iff_meas_biInter fun i => (hA i).measurableSet]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih]
    refine Sheffield.Proved.IS.indep_inter p (S := T a) (T := s.biUnion T) ?_ (hA a) ?_
    · exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hT a j (fun h => ha (h ▸ hj))
    · intro X X' h
      simp only [Set.mem_iInter]
      exact forall₂_congr fun j hj =>
        hA j X X' fun i hi => h i (Finset.mem_biUnion.2 ⟨j, hj, hi⟩)

/-- Hoeffding: among independent events `D j` (`j < m`) of probability `≤ u`, the number that
occur is `≥ 2um` with probability at most `exp(-2u²m)`. -/
lemma fvl_a_hoeffding (p : unitInterval) {D : ℕ → Set Seq} (hD : iIndepSet D (mu p))
    (hDm : ∀ j, MeasurableSet (D j)) {u : ℝ} (hu : 0 ≤ u)
    (hDu : ∀ j, mu p (D j) ≤ ENNReal.ofReal u) (m : ℕ) :
    mu p {X | 2 * u * m ≤ ∑ j ∈ Finset.range m, (D j).indicator (fun _ => (1 : ℝ)) X} ≤
      ENNReal.ofReal (Real.exp (-(2 * u ^ 2 * m))) := by
  set f : ℕ → Seq → ℝ := fun j => (D j).indicator (fun _ => (1 : ℝ)) with hf_def
  have hf : iIndepFun f (mu p) := hD.iIndepFun_indicator
  have hfm : ∀ j, Measurable (f j) := fun j => measurable_const.indicator (hDm j)
  have hint : ∀ j, (mu p)[f j] = (mu p).real (D j) := fun j => by
    simp [f, integral_indicator (hDm j)]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun j => (mu p)[f j] := ⟨_, rfl⟩
  have hsm : ∀ j, Measurable (fun x : ℝ => x - c j) := fun j => measurable_id.sub_const _
  have hg := hf.comp (β := fun _ => ℝ) (γ := fun _ => ℝ) (fun j (x : ℝ) => x - c j) hsm
  have hsub : ∀ j < m, HasSubgaussianMGF ((fun j (x : ℝ) => x - c j) j ∘ f j)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (mu p) := fun j _ => by
    have := hasSubgaussianMGF_of_mem_Icc (μ := mu p) (a := 0) (b := 1) (hfm j).aemeasurable
      (Filter.Eventually.of_forall fun X => by
        simp only [f, Set.indicator, Set.mem_Icc]; split_ifs <;> norm_num)
    rw [hc]; exact this
  have hH := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hg hsub (ε := u * m) (by positivity)
  have hbu : ∀ j, (mu p).real (D j) ≤ u := fun j => by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hu (hDu j)
  have hincl : {X | 2 * u * m ≤ ∑ j ∈ Finset.range m, f j X} ⊆
      {X | u * m ≤ ∑ j ∈ Finset.range m, ((fun j (x : ℝ) => x - c j) j ∘ f j) X} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Finset.sum_sub_distrib, hc, hint] at hX ⊢
    have : ∑ j ∈ Finset.range m, (mu p).real (D j) ≤ ∑ j ∈ Finset.range m, u :=
      Finset.sum_le_sum fun j _ => hbu j
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hc4 : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext; simp; norm_num
  rw [hc4] at hH
  calc mu p {X | 2 * u * m ≤ ∑ j ∈ Finset.range m, f j X}
      ≤ mu p {X | u * m ≤ ∑ j ∈ Finset.range m, ((fun j (x : ℝ) => x - c j) j ∘ f j) X} :=
        measure_mono hincl
    _ = ENNReal.ofReal ((mu p).real
          {X | u * m ≤ ∑ j ∈ Finset.range m, ((fun j (x : ℝ) => x - c j) j ∘ f j) X}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * u ^ 2 * m))) := by
        refine ENNReal.ofReal_le_ofReal (hH.trans (le_of_eq ?_))
        congr 1
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm; simp
        · have : (m : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp
          ring

end FV
