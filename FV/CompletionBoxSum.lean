import FV.CompletionDefs

/-!
# FV result 34: summation over history words

Summation lemmas used for Proposition `lc-endpoint-box` (tex l.3497-3603): an event `V`
depending only on `X_{−m}⋯X_{−1}` is the disjoint countable union of the history events
`S_x`, `|x| = m`, `S_x ⊆ V`, so per-history bounds `P[E | x] ≤ w(x)` (resp. `≥`) integrate to
`μ(E ∩ V) ≤ ∫_V w` (resp. `≥`). Also: `{J > m} = {X(−m,−1)` has no burgers`}` up to the null set
`{J = ∞}` (`J` is `0` there by the `sInf ∅` convention).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- The backward segment `X_{−m}⋯X_{−1}`. -/
def fve_B_seg (m : ℕ) (X : Seq) : List Sym := segment X (-(m : ℤ)) (-1)

lemma fve_B_seg_length (m : ℕ) (X : Seq) : (fve_B_seg m X).length = m := by
  rw [fve_B_seg, Sheffield.Proved.segment_eq_range, List.length_map, List.length_range]; omega

lemma fve_B_seg_apply (m : ℕ) (X : Seq) (i : ℕ) (hi : i < m) :
    (fve_B_seg m X)[i]'(by rw [fve_B_seg_length]; exact hi) = X (-(m : ℤ) + i) := by
  simp only [fve_B_seg, Sheffield.Proved.segment_eq_range, List.getElem_map, List.getElem_range]

lemma fve_B_seg_eq_iff {m : ℕ} {X X' : Seq} :
    fve_B_seg m X = fve_B_seg m X' ↔ ∀ i ∈ Finset.Icc (-(m : ℤ)) (-1), X i = X' i := by
  constructor
  · intro h i hi
    simp only [Finset.mem_Icc] at hi
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < m ∧ i = -(m : ℤ) + k := ⟨(i + m).toNat, by omega, by omega⟩
    have e1 := fve_B_seg_apply m X k hk
    have e2 := fve_B_seg_apply m X' k hk
    rw [← e1, ← e2]
    simp only [h]
  · intro h
    unfold fve_B_seg
    rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range]
    refine List.map_congr_left fun l hl => h _ ?_
    have := List.mem_range.1 hl
    simp only [Finset.mem_Icc]; omega

lemma fve_B_depOn_seg (m : ℕ) (P : List Sym → Prop) :
    DepOn (Finset.Icc (-(m : ℤ)) (-1)) {X | P (fve_B_seg m X)} := by
  intro X X' h
  simp only [Set.mem_ofPred_eq, fve_B_seg_eq_iff.2 h]

/-- `{X | X_{−m}⋯X_{−1} = x}`. -/
def fve_B_G (m : ℕ) (x : List Sym) : Set Seq := {X | fve_B_seg m X = x}

lemma fve_B_G_eq_S {m : ℕ} {x : List Sym} (hx : x.length = m) : fve_B_G m x = fve_S x := by
  ext X; simp [fve_B_G, fve_S, fve_B_seg, hx]

lemma fve_B_measurable_G (m : ℕ) (x : List Sym) : MeasurableSet (fve_B_G m x) :=
  (fve_B_depOn_seg m (· = x)).measurableSet

lemma fve_B_G_disj (m : ℕ) : Pairwise (Function.onFun Disjoint (fve_B_G m)) := by
  intro x y hxy
  refine Set.disjoint_left.2 fun X h1 h2 => hxy ?_
  simp only [fve_B_G, Set.mem_ofPred_eq] at h1 h2
  rw [← h1, ← h2]

lemma fve_B_iUnion_G (m : ℕ) (V : Set Seq) : V = ⋃ x, V ∩ fve_B_G m x := by
  ext X; simp only [Set.mem_iUnion, Set.mem_inter_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- `μ(E ∩ V) = ∑_x μ(E ∩ V ∩ G_x)`, with no measurability assumption on `E`. -/
lemma fve_B_measure_tsum (μ : Measure Seq) (m : ℕ) (E V : Set Seq) (hV : MeasurableSet V) :
    μ (E ∩ V) = ∑' x, μ (E ∩ (V ∩ fve_B_G m x)) := by
  have hm : ∀ x, MeasurableSet (V ∩ fve_B_G m x) := fun x => hV.inter (fve_B_measurable_G m x)
  have hd : Pairwise (Function.onFun Disjoint fun x => V ∩ fve_B_G m x) := fun x y hxy =>
    ((fve_B_G_disj m hxy).mono Set.inter_subset_right Set.inter_subset_right)
  rw [← Measure.restrict_apply' hV]
  conv_lhs => rw [fve_B_iUnion_G m V]
  rw [Measure.restrict_iUnion hd hm, Measure.sum_apply_of_countable]
  refine tsum_congr fun x => ?_
  rw [Measure.restrict_apply' (hm x)]

lemma fve_B_lintegral_tsum (μ : Measure Seq) (m : ℕ) (V : Set Seq) (hV : MeasurableSet V)
    (w : List Sym → ℝ≥0∞) :
    ∫⁻ X in V, w (fve_B_seg m X) ∂μ = ∑' x, w x * μ (V ∩ fve_B_G m x) := by
  have hm : ∀ x, MeasurableSet (V ∩ fve_B_G m x) := fun x => hV.inter (fve_B_measurable_G m x)
  have hd : Pairwise (Function.onFun Disjoint fun x => V ∩ fve_B_G m x) := fun x y hxy =>
    ((fve_B_G_disj m hxy).mono Set.inter_subset_right Set.inter_subset_right)
  conv_lhs => rw [fve_B_iUnion_G m V]
  rw [lintegral_iUnion hm hd]
  refine tsum_congr fun x => ?_
  rw [setLIntegral_congr_fun (hm x) (g := fun _ => w x) (fun X hX => by rw [hX.2])]
  rw [setLIntegral_const]

/-- On a nonempty piece, `V ∩ G_x = S_x` and `x` is the segment of a point of `V`. -/
lemma fve_B_piece {m : ℕ} {V : Set Seq} (hV : DepOn (Finset.Icc (-(m : ℤ)) (-1)) V)
    {x : List Sym} (hne : (V ∩ fve_B_G m x).Nonempty) :
    ∃ X ∈ V, fve_B_seg m X = x ∧ V ∩ fve_B_G m x = fve_S x := by
  obtain ⟨X, hXV, hXG⟩ := hne
  have hx : x.length = m := by rw [← hXG]; exact fve_B_seg_length m X
  refine ⟨X, hXV, hXG, ?_⟩
  rw [← fve_B_G_eq_S hx]
  refine Set.inter_eq_right.2 fun X' hX' => ?_
  have : fve_B_seg m X = fve_B_seg m X' := by rw [hXG]; exact hX'.symm
  exact (hV X X' (fve_B_seg_eq_iff.1 this)).1 hXV

/-- **Summation, upper form.** -/
theorem fve_B_sum_upper (μ : Measure Seq) {m : ℕ} {E V : Set Seq}
    (hV : DepOn (Finset.Icc (-(m : ℤ)) (-1)) V) (w : List Sym → ℝ≥0∞)
    (h : ∀ X ∈ V, μ (E ∩ fve_S (fve_B_seg m X)) ≤ w (fve_B_seg m X) * μ (fve_S (fve_B_seg m X))) :
    μ (E ∩ V) ≤ ∫⁻ X in V, w (fve_B_seg m X) ∂μ := by
  rw [fve_B_measure_tsum μ m E V hV.measurableSet, fve_B_lintegral_tsum μ m V hV.measurableSet]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hne : (V ∩ fve_B_G m x).Nonempty
  · obtain ⟨X, hXV, rfl, he⟩ := fve_B_piece hV hne
    rw [he]; exact h X hXV
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **Summation, lower form.** -/
theorem fve_B_sum_lower (μ : Measure Seq) {m : ℕ} {E V : Set Seq}
    (hV : DepOn (Finset.Icc (-(m : ℤ)) (-1)) V) (w : List Sym → ℝ≥0∞)
    (h : ∀ X ∈ V, w (fve_B_seg m X) * μ (fve_S (fve_B_seg m X)) ≤ μ (E ∩ fve_S (fve_B_seg m X))) :
    ∫⁻ X in V, w (fve_B_seg m X) ∂μ ≤ μ (E ∩ V) := by
  rw [fve_B_measure_tsum μ m E V hV.measurableSet, fve_B_lintegral_tsum μ m V hV.measurableSet]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hne : (V ∩ fve_B_G m x).Nonempty
  · obtain ⟨X, hXV, rfl, he⟩ := fve_B_piece hV hne
    rw [he]; exact h X hXV
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp

/-- Real-valued constant-weight form: if `a μ(S_x) ≤ μ(E ∩ S_x) ≤ b μ(S_x)` for the segments of
points of `V`, then `a μ(V) ≤ μ(E ∩ V) ≤ b μ(V)`. -/
theorem fve_B_sum_real (p : unitInterval) {m : ℕ} {E V : Set Seq}
    (hV : DepOn (Finset.Icc (-(m : ℤ)) (-1)) V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ X ∈ V, a * (mu p (fve_S (fve_B_seg m X))).toReal ≤
        (mu p (E ∩ fve_S (fve_B_seg m X))).toReal ∧
      (mu p (E ∩ fve_S (fve_B_seg m X))).toReal ≤ b * (mu p (fve_S (fve_B_seg m X))).toReal) :
    a * (mu p V).toReal ≤ (mu p (E ∩ V)).toReal ∧
      (mu p (E ∩ V)).toReal ≤ b * (mu p V).toReal := by
  have hU := fve_B_sum_upper (mu p) hV (fun _ => ENNReal.ofReal b) (fun X hX => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (E ∩ _)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fve_S _)), ← ENNReal.ofReal_mul hb]
    exact ENNReal.ofReal_le_ofReal (h X hX).2)
  have hL := fve_B_sum_lower (mu p) (E := E) hV (fun _ => ENNReal.ofReal a) (fun X hX => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mu p) (E ∩ _)),
      ← ENNReal.ofReal_toReal (measure_ne_top (mu p) (fve_S _)), ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (h X hX).1)
  rw [setLIntegral_const] at hU hL
  constructor
  · have := ENNReal.toReal_mono (measure_ne_top _ _) hL
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hU
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at this

/-! ## `J > m` versus "no burgers in `X(−m,−1)`" -/

lemma fve_B_burgers_mono {X : Seq} {t j : ℕ} (h : t ≤ j)
    (ht : (window X (-(t : ℤ)) (-1)).burgers ≠ []) : (window X (-(j : ℤ)) (-1)).burgers ≠ [] := by
  rw [fvd_R_bsplit X h]; simp [ht]

/-- If `X(−m,−1)` has no burgers and `J < ∞`, then `J > m`. -/
lemma fve_B_lt_J {X : Seq} {m : ℕ} (h0 : (window X (-(m : ℤ)) (-1)).burgers = [])
    (hfin : ∃ j : ℕ, 1 ≤ j ∧ (window X (-(j : ℤ)) (-1)).burgers ≠ []) : m < Jtime X := by
  have hJ1 : 1 ≤ Jtime X := by
    obtain ⟨j, hj1, hj⟩ := hfin
    unfold Jtime
    exact le_csInf ⟨j, hj1, hj⟩ fun k hk => hk.1
  by_contra hc; push Not at hc
  exact fve_B_burgers_mono hc (fvd_R_J_mem hJ1) h0

/-- `{J > m} ⊆ W` and `W \ {J > m}` is null for `W ⊆ {X(−m,−1)` has no burgers`}`. -/
lemma fve_B_ae_eq (p : unitInterval) {m : ℕ} {W : Set Seq}
    (hW : ∀ X ∈ W, (window X (-(m : ℤ)) (-1)).burgers = []) :
    mu p (W ∩ {X | m < Jtime X}) = mu p W := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  refine measure_mono_ae ?_
  filter_upwards [Sheffield.Jtime_finite_ae p] with X hX hXW
  exact ⟨hXW, fve_B_lt_J (hW X hXW) hX⟩

end FV
