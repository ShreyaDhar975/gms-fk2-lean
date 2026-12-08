import FV.ShieldRegCore

/-!
# FV §7: the conditional-law identity, eq. `shield-probability`, Corollary `shield-RN`

* `fvd_R_identity`: a regular pair `(E, τ)` satisfies the cross-multiplied conditional-law
  identity `μ{E, X_{-τ}⋯X_{-1} = w, θ^{-τ}X ∈ B} μ(F) = μ{E, X_{-τ}⋯X_{-1} = w} μ(B ∩ F)`,
  `F = F_{o(x)}(x)`, `x` the orders of `w`.
* `fvd_R_step_bound`: summing the identity over observed words.
* `fvd_R_shield_probability`: eq. `shield-probability` (l.2742) from eq. `rw-race`.
* `fvd_R_RN`: Corollary `shield-RN` (l.2903).
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- The event `{X ∈ E, X_{-τ}⋯X_{-1} = w, θ^{-τ}X ∈ B}`. -/
def fvd_R_EwB (E : Set Seq) (τ : Seq → ℕ) (w : List Sym) (B : Set Seq) : Set Seq :=
  {X | X ∈ E ∧ Sheffield.segment X (-(τ X : ℤ)) (-1) = w ∧ shiftBy (-(τ X : ℤ)) X ∈ B}

lemma fvd_R_EwB_eq (E : Set Seq) (τ : Seq → ℕ) (w : List Sym) (B : Set Seq) :
    fvd_R_EwB E τ w B = fvd_R_Ew E τ w ∩ shiftBy (-(w.length : ℤ)) ⁻¹' B := by
  ext X
  simp only [fvd_R_EwB, fvd_R_Ew, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hn : τ X = w.length := by rw [← h2, fvd_R_segment_length]
    rw [hn] at h3; exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hn : τ X = w.length := by rw [← h2, fvd_R_segment_length]
    rw [← hn] at h3; exact ⟨h1, h2, h3⟩

/-- **The conditional-law identity** for a regular pair, cross-multiplied. -/
theorem fvd_R_identity (p : unitInterval) {E : Set Seq} {τ : Seq → ℕ} (hE : fvd_R_Regular E τ)
    (w : List Sym) {B : Set Seq} (hB : MeasurableSet B) (hBd : fvd_R_NegDep B) :
    mu p (fvd_R_EwB E τ w B) * mu p (fvd_R_FF (reduce w).orders) =
      mu p (fvd_R_Ew E τ w) * mu p (B ∩ fvd_R_FF (reduce w).orders) := by
  rw [fvd_R_EwB_eq]
  rcases fvd_R_Ew_eq hE w with h | h
  · simp [h]
  · rw [h, Set.inter_assoc, ← Set.preimage_inter,
      fvd_R_indep p _ (fvd_R_segDep w) ((fvd_R_FF_measurable _).inter hB)
        ((fvd_R_FF_negDep _).inter hBd),
      fvd_R_indep p _ (fvd_R_segDep w) (fvd_R_FF_measurable _) (fvd_R_FF_negDep _),
      Set.inter_comm B]
    ring

/-- `D ⊆ E` is determined by the observed word at `τ`. -/
def fvd_R_Determined (E D : Set Seq) (τ : Seq → ℕ) : Prop :=
  D ⊆ E ∧ ∀ X ∈ D, ∀ X' ∈ E, τ X' = τ X →
    (∀ i ∈ Finset.Icc (-(τ X : ℤ)) (-1), X' i = X i) → X' ∈ D

lemma fvd_R_D_Ew {E D : Set Seq} {τ : Seq → ℕ} (hD : fvd_R_Determined E D τ) (w : List Sym) :
    D ∩ fvd_R_Ew E τ w = ∅ ∨ D ∩ fvd_R_Ew E τ w = fvd_R_Ew E τ w := by
  by_cases hne : (D ∩ fvd_R_Ew E τ w).Nonempty
  · right
    obtain ⟨X₀, hX₀D, hX₀E, hX₀w⟩ := hne
    refine Set.inter_eq_right.2 fun X ⟨hXE, hXw⟩ => hD.2 X₀ hX₀D X hXE ?_ ?_
    · rw [← fvd_R_segment_length X (τ X), hXw, ← hX₀w, fvd_R_segment_length]
    · have hn : τ X = τ X₀ := by
        rw [← fvd_R_segment_length X (τ X), hXw, ← hX₀w, fvd_R_segment_length]
      rw [← hn]
      intro i hi
      exact ((fvd_R_segment_eq_iff (τ X)).1 (by rw [hXw, ← hX₀w, hn])) i hi
  · left; exact Set.not_nonempty_iff_eq_empty.1 hne

lemma fvd_R_Ew_disjoint (E : Set Seq) (τ : Seq → ℕ) :
    Pairwise (Function.onFun Disjoint (fun w => fvd_R_Ew E τ w)) := by
  intro w w' hww'
  rw [Function.onFun, Set.disjoint_left]
  rintro X ⟨-, h1⟩ ⟨-, h2⟩
  exact hww' (h1.symm.trans h2)

lemma fvd_R_iUnion_Ew {E A : Set Seq} (τ : Seq → ℕ) (hA : A ⊆ E) :
    A = ⋃ w, A ∩ fvd_R_Ew E τ w := by
  ext X
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  exact ⟨fun h => ⟨_, h, hA h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- **Summing the conditional-law identity over observed words.** If `D` is determined by the
observed word at `τ`, and for every observed order word `x` the set `B x` has conditional
probability at most `q` under `F_{o(x)}(x)`, then `μ{D, θ^{-τ}X ∈ B(x)} ≤ q μ(D)`. -/
theorem fvd_R_step_bound (p : unitInterval) {E D : Set Seq} {τ : Seq → ℕ}
    (hE : fvd_R_Regular E τ) (hD : fvd_R_Determined E D τ) (B : List Demand → Set Seq)
    (hBm : ∀ x, MeasurableSet (B x)) (hBd : ∀ x, fvd_R_NegDep (B x)) (q : ℝ≥0∞)
    (hF : ∀ X ∈ D, mu p (fvd_R_FF (fvd_R_obs X (τ X))) ≠ 0)
    (hq : ∀ X ∈ D, mu p (B (fvd_R_obs X (τ X)) ∩ fvd_R_FF (fvd_R_obs X (τ X))) ≤
      q * mu p (fvd_R_FF (fvd_R_obs X (τ X)))) :
    mu p {X | X ∈ D ∧ shiftBy (-(τ X : ℤ)) X ∈ B (fvd_R_obs X (τ X))} ≤ q * mu p D := by
  set A := {X | X ∈ D ∧ shiftBy (-(τ X : ℤ)) X ∈ B (fvd_R_obs X (τ X))}
  have hAD : A ⊆ D := fun X h => h.1
  have hpiece : ∀ w, mu p (A ∩ fvd_R_Ew E τ w) ≤ q * mu p (D ∩ fvd_R_Ew E τ w) := by
    intro w
    rcases fvd_R_D_Ew hD w with h | h
    · have : A ∩ fvd_R_Ew E τ w = ∅ := Set.subset_eq_empty
        (Set.inter_subset_inter_left _ hAD) h
      rw [this]; simp
    · obtain hne | hne := (fvd_R_Ew E τ w).eq_empty_or_nonempty
      · rw [hne]; simp
      obtain ⟨X₀, hX₀E, hX₀w⟩ := hne
      have hX₀D : X₀ ∈ D := by
        have : X₀ ∈ D ∩ fvd_R_Ew E τ w := by rw [h]; exact ⟨hX₀E, hX₀w⟩
        exact this.1
      have hobs : fvd_R_obs X₀ (τ X₀) = (reduce w).orders := by
        simp only [fvd_R_obs, window, hX₀w]
      have hAE : A ∩ fvd_R_Ew E τ w = fvd_R_EwB E τ w (B (reduce w).orders) := by
        ext X
        simp only [A, fvd_R_EwB, fvd_R_Ew, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨-, hB⟩, hXE, hXw⟩
          have : fvd_R_obs X (τ X) = (reduce w).orders := by
            simp only [fvd_R_obs, window, hXw]
          rw [this] at hB; exact ⟨hXE, hXw, hB⟩
        · rintro ⟨hXE, hXw, hB⟩
          have : fvd_R_obs X (τ X) = (reduce w).orders := by
            simp only [fvd_R_obs, window, hXw]
          have hXD : X ∈ D := by
            have : X ∈ D ∩ fvd_R_Ew E τ w := by rw [h]; exact ⟨hXE, hXw⟩
            exact this.1
          rw [← this] at hB; exact ⟨⟨hXD, hB⟩, hXE, hXw⟩
      rw [hAE, h]
      have hid := fvd_R_identity p hE w (hBm (reduce w).orders) (hBd _)
      have hF0 := hF X₀ hX₀D
      have hq0 := hq X₀ hX₀D
      rw [hobs] at hF0 hq0
      have hFt : mu p (fvd_R_FF (reduce w).orders) ≠ ⊤ := measure_ne_top _ _
      have : mu p (fvd_R_EwB E τ w (B (reduce w).orders)) * mu p (fvd_R_FF (reduce w).orders) ≤
          (q * mu p (fvd_R_Ew E τ w)) * mu p (fvd_R_FF (reduce w).orders) := by
        rw [hid, mul_comm q, mul_assoc]
        gcongr
      exact (ENNReal.mul_le_mul_iff_left hF0 hFt).1 this
  have hmeasA : ∀ w, MeasurableSet (A ∩ fvd_R_Ew E τ w) := by
    intro w
    rcases fvd_R_D_Ew hD w with h | h
    · rw [Set.subset_eq_empty (Set.inter_subset_inter_left _ hAD) h]; exact MeasurableSet.empty
    · have hAE : A ∩ fvd_R_Ew E τ w = fvd_R_Ew E τ w ∩
          shiftBy (-(w.length : ℤ)) ⁻¹' B (reduce w).orders := by
        rw [← fvd_R_EwB_eq]
        ext X
        simp only [A, fvd_R_EwB, fvd_R_Ew, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨-, hB⟩, hXE, hXw⟩
          have : fvd_R_obs X (τ X) = (reduce w).orders := by
            simp only [fvd_R_obs, window, hXw]
          rw [this] at hB; exact ⟨hXE, hXw, hB⟩
        · rintro ⟨hXE, hXw, hB⟩
          have : fvd_R_obs X (τ X) = (reduce w).orders := by
            simp only [fvd_R_obs, window, hXw]
          have hXD : X ∈ D := by
            have : X ∈ D ∩ fvd_R_Ew E τ w := by rw [h]; exact ⟨hXE, hXw⟩
            exact this.1
          rw [← this] at hB; exact ⟨⟨hXD, hB⟩, hXE, hXw⟩
      rw [hAE]
      exact (fvd_R_Ew_measurable hE w).inter
        ((Sheffield.Proved.VC.mp_shiftBy p _).measurable (hBm _))
  have hmeasD : ∀ w, MeasurableSet (D ∩ fvd_R_Ew E τ w) := by
    intro w
    rcases fvd_R_D_Ew hD w with h | h <;> rw [h]
    · exact MeasurableSet.empty
    · exact fvd_R_Ew_measurable hE w
  calc mu p A = ∑' w, mu p (A ∩ fvd_R_Ew E τ w) := by
        conv_lhs => rw [fvd_R_iUnion_Ew τ (hAD.trans hD.1)]
        exact measure_iUnion (fun w w' hww' => ((fvd_R_Ew_disjoint E τ hww').mono
          Set.inter_subset_right Set.inter_subset_right)) hmeasA
    _ ≤ ∑' w, q * mu p (D ∩ fvd_R_Ew E τ w) := ENNReal.tsum_le_tsum hpiece
    _ = q * mu p D := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        conv_rhs => rw [fvd_R_iUnion_Ew τ hD.1]
        exact (measure_iUnion (fun w w' hww' => ((fvd_R_Ew_disjoint E τ hww').mono
          Set.inter_subset_right Set.inter_subset_right)) hmeasD).symm

/-! ## eq. `shield-probability` -/

lemma fvd_R_NC_zero (X : Seq) : GMS.FK2.NC X 0 = 0 := by
  simp [GMS.FK2.NC, GMS.XA.cB]
  rfl

/-- Before `J_c^C` (`c ≥ 1`), `N_C < c`. -/
lemma fvd_R_NC_lt_of_lt_JC {X : Seq} {c j : ℕ} (hc : 1 ≤ c) (_hJ : 1 ≤ fvd_JC X c)
    (hj : j < fvd_JC X c) : GMS.FK2.NC X j < c := by
  by_contra hcon; push Not at hcon
  obtain ⟨i, hi, hi'⟩ := fvd_R_ivt (fun j => GMS.FK2.NC X j)
    (fun j => by simp only [fvd_R_NC_eq]; exact fvd_R_count_succ_le X j .C)
    (v := c) (k := j) (by simp [fvd_R_NC_zero]) hcon
  have hi0 : 1 ≤ i := by
    by_contra h0; have : i = 0 := by omega
    subst this; simp [fvd_R_NC_zero] at hi'; omega
  have hex : ∃ j, 1 ≤ j ∧ GMS.FK2.NC X j = c := ⟨i, hi0, hi'⟩
  have : fvd_JC X c ≤ i := by
    simp only [fvd_JC, dif_pos hex]; exact Nat.find_min' hex ⟨hi0, hi'⟩
  omega

/-- `{J_{o(x)}^H < J_{c_f(x)+1}^C} ⊆ F_{o(x)}(x)` (l.2747). -/
lemma fvd_R_race_sub_F (x : List Demand) :
    fvd_raceW (fvd_o x) (fvd_cf x + 1) ⊆ fvd_R_FF x := by
  rintro W ⟨h1, h2, h3⟩
  have ho : fvd_o x ≠ 0 := by simp [fvd_o]
  refine ⟨Or.inr h1, ?_⟩
  apply fvd_R_shieldOK_of_count_C
  have := fvd_R_NC_lt_of_lt_JC (by omega) h2 h3
  simp only [fvd_Wm, if_neg ho]
  rw [fvd_R_NC_eq] at this
  omega

/-- **eq. `shield-probability`** (l.2742): `P[F_{o(x)}(x)] ≥ c min{1, (c_f(x)+1)/o(x)}`
for every order word `x`, with `c > 0` depending only on `p`. -/
theorem fvd_R_shield_probability (p : unitInterval) (hR : fvd_RaceBound p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : List Demand,
      c * min 1 (((fvd_cf x : ℝ) + 1) / fvd_o x) ≤ (mu p (fvd_Fm (fvd_o x) x)).toReal := by
  obtain ⟨c₁, C₁, hc₁, -, hR⟩ := hR
  refine ⟨c₁, hc₁, fun x => ?_⟩
  have ho : 1 ≤ fvd_o x := by simp [fvd_o]
  have h := (hR (fvd_o x) (fvd_cf x + 1) ho (by omega)).1
  push_cast at h
  exact h.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fvd_R_race_sub_F x)))

lemma fvd_R_FF_pos (p : unitInterval) (hR : fvd_RaceBound p) (x : List Demand) :
    mu p (fvd_R_FF x) ≠ 0 := by
  obtain ⟨c, hc, h⟩ := fvd_R_shield_probability p hR
  have hpos : 0 < c * min 1 (((fvd_cf x : ℝ) + 1) / fvd_o x) := by
    have : (0 : ℝ) < fvd_o x := by simp [fvd_o]; positivity
    positivity
  intro h0
  have := h x
  simp only [fvd_R_FF] at h0
  rw [h0] at this; simp at this; linarith

lemma fvd_R_max_mul_min {t : ℝ} (ht : 0 < t) : max 1 (1 / t) * min 1 t = 1 := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h, max_eq_right (by rw [le_div_iff₀ ht]; linarith)]; field_simp
  · rw [min_eq_left h, max_eq_left (by rw [div_le_iff₀ ht]; linarith)]; ring

/-- **Corollary `shield-RN`** (l.2903), word-level form: the conditional law given `F_{o(x)}(x)`
has density at most `C max{1, o(x)/(c_f(x)+1)}` with respect to the fresh law:
`μ(B ∩ F) ≤ C max{1, o(x)/(c_f(x)+1)} μ(B) μ(F)`, `F = F_{o(x)}(x)`. -/
theorem fvd_R_RN_word (p : unitInterval) (hR : fvd_RaceBound p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : List Demand) (B : Set Seq),
      (mu p (B ∩ fvd_Fm (fvd_o x) x)).toReal ≤
        C * max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) * (mu p B).toReal *
          (mu p (fvd_Fm (fvd_o x) x)).toReal := by
  obtain ⟨c, hc, h⟩ := fvd_R_shield_probability p hR
  refine ⟨1 / c, by positivity, fun x B => ?_⟩
  have ho : (0 : ℝ) < fvd_o x := by simp [fvd_o]; positivity
  have ht : (0 : ℝ) < ((fvd_cf x : ℝ) + 1) / fvd_o x := by positivity
  have hmm := fvd_R_max_mul_min ht
  rw [one_div_div] at hmm
  have hB : (mu p (B ∩ fvd_Fm (fvd_o x) x)).toReal ≤ (mu p B).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have hF := h x
  have hBn : 0 ≤ (mu p B).toReal := ENNReal.toReal_nonneg
  have hmx : 0 ≤ max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) := le_trans zero_le_one (le_max_left _ _)
  calc (mu p (B ∩ fvd_Fm (fvd_o x) x)).toReal ≤ (mu p B).toReal := hB
    _ = 1 / c * max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) * (mu p B).toReal *
          (c * min 1 (((fvd_cf x : ℝ) + 1) / fvd_o x)) := by
        have hc1 : 1 / c * c = 1 := one_div_mul_cancel hc.ne'
        linear_combination (-(mu p B).toReal) * hmm - (mu p B).toReal *
          (max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) * min 1 (((fvd_cf x : ℝ) + 1) / fvd_o x)) * hc1
    _ ≤ _ := by gcongr

/-- **Corollary `shield-RN`** (l.2903) for a regular pair `(E, τ)` (e.g. `(π < J, π̃)`): for every
observed word `w` and every event `B` of the unread word,
`μ{E, X_{-τ}⋯X_{-1} = w, θ^{-τ}X ∈ B} ≤ C max{1, o(x)/(c_f(x)+1)} μ(B) μ{E, X_{-τ}⋯X_{-1} = w}`,
`x` the orders of `w`. -/
theorem fvd_R_RN (p : unitInterval) (hR : fvd_RaceBound p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Set Seq) (τ : Seq → ℕ), fvd_R_Regular E τ →
      ∀ (w : List Sym) (B : Set Seq), MeasurableSet B → fvd_R_NegDep B →
        (mu p (fvd_R_EwB E τ w B)).toReal ≤
          C * max 1 ((fvd_o (reduce w).orders : ℝ) / (fvd_cf (reduce w).orders + 1)) *
            (mu p B).toReal * (mu p (fvd_R_Ew E τ w)).toReal := by
  obtain ⟨C, hC, h⟩ := fvd_R_RN_word p hR
  refine ⟨C, hC, fun E τ hE w B hB hBd => ?_⟩
  set x := (reduce w).orders
  have hid := congrArg ENNReal.toReal (fvd_R_identity p hE w hB hBd)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hid
  have hF0 : 0 < (mu p (fvd_R_FF x)).toReal :=
    ENNReal.toReal_pos (fvd_R_FF_pos p hR x) (measure_ne_top _ _)
  have h1 := h x B
  rw [Set.inter_comm] at hid
  simp only [fvd_R_FF] at hid hF0
  have hE0 : 0 ≤ (mu p (fvd_R_Ew E τ w)).toReal := ENNReal.toReal_nonneg
  have : (mu p (fvd_R_EwB E τ w B)).toReal * (mu p (fvd_Fm (fvd_o x) x)).toReal ≤
      (C * max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) * (mu p B).toReal *
        (mu p (fvd_R_Ew E τ w)).toReal) * (mu p (fvd_Fm (fvd_o x) x)).toReal := by
    rw [hid, Set.inter_comm]
    calc (mu p (fvd_R_Ew E τ w)).toReal * (mu p (B ∩ fvd_Fm (fvd_o x) x)).toReal
        ≤ (mu p (fvd_R_Ew E τ w)).toReal * (C * max 1 ((fvd_o x : ℝ) / (fvd_cf x + 1)) *
            (mu p B).toReal * (mu p (fvd_Fm (fvd_o x) x)).toReal) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hF0

end FV
