import FV.CompletionDefs

/-!
# FV results 30 / 35: measure-theoretic plumbing

* `fve_U_pi_measurable`, `fve_U_G_meas`: measurability of `π` and of `{π < J, X_{-π}⋯X_{-1} = v}`.
* `fve_U_det_meas`: a set determined by the observed word at a regular time is measurable.
* `fve_U_varStep`: summing the conditional-law kernel bound over observed words, with a
  kernel depending on the observed word (generalizes `fvd_R_step_bound`).
* `fve_U_unionG`: integrating over a set determined by the word at `π`, given bounds on each
  `{π < J, X_{-π}⋯X_{-1} = v}` ("condition first on the word at `π`", l.3046).
* `fve_U_moment`: Corollary `shield-inverse` for an arbitrary regularized time (from item (4)
  of `fvd_R_IsRegularized` and `fvd_R_moment`).
-/

open Sheffield MeasureTheory ProbabilityTheory Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## Measurability of `π` -/

/-- The defining condition of `π` with `J` replaced by a parameter. -/
def fve_U_condJ (a H J : ℕ) (X : Seq) (j : ℕ) : Prop :=
  a ≤ j ∧ H ≤ fvd_hf (fvd_R_obs X j) ∧
    fvd_shieldOK (window X (-(J : ℤ)) (-(j : ℤ) - 1)).burgers (fvd_R_obs X j) = true

/-- `π` with `J` replaced by a parameter. -/
def fve_U_piJ (a H J : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j, j < J ∧ fve_U_condJ a H J X j then Nat.find h else J

lemma fve_U_pi_eq (a H : ℕ) (X : Seq) : fvd_R_pi a H X = fve_U_piJ a H (Jtime X) X := rfl

lemma fve_U_seg_meas {β : Type*} (A B : ℤ) (f : List Sym → β) (P : β → Prop) :
    MeasurableSet {X : Seq | P (f (segment X A B))} :=
  measurableSet_setOfPred.2
    (Sheffield.Proved.Var.measurable_segN id Sheffield.Proved.Var.measurable_coord A _
      (fun w => P (f w)))

lemma fve_U_condJ_meas (a H J j : ℕ) : MeasurableSet {X | fve_U_condJ a H J X j} := by
  have e : {X | fve_U_condJ a H J X j} = {X | a ≤ j} ∩
      {X | H ≤ fvd_hf (reduce (segment X (-(j : ℤ)) (-1))).orders} ∩
      ⋃ s : List Burger, ⋃ o : List Demand,
        {X | (reduce (segment X (-(J : ℤ)) (-(j : ℤ) - 1))).burgers = s} ∩
          {X | (reduce (segment X (-(j : ℤ)) (-1))).orders = o} ∩
          {X | fvd_shieldOK s o = true} := by
    ext X
    simp only [fve_U_condJ, fvd_R_obs, window, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, _, _, ⟨rfl, rfl⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, s, o, ⟨hs, ho⟩, h3⟩; subst hs ho; exact ⟨h1, h2, h3⟩
  rw [e]
  refine ((MeasurableSet.const _).inter (fve_U_seg_meas _ _ (fun w => (reduce w).orders)
    (fun o => H ≤ fvd_hf o))).inter (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun o =>
      ((fve_U_seg_meas _ _ (fun w => (reduce w).burgers) (fun b => b = s)).inter
        (fve_U_seg_meas _ _ (fun w => (reduce w).orders) (fun b => b = o))).inter
        (MeasurableSet.const _))

lemma fve_U_piJ_meas (a H J : ℕ) : Measurable (fve_U_piJ a H J) := by
  apply measurable_to_countable'
  intro z
  have e : fve_U_piJ a H J ⁻¹' {z} =
      {X | z < J ∧ fve_U_condJ a H J X z ∧ ∀ i < z, ¬ fve_U_condJ a H J X i} ∪
        {X | z = J ∧ ∀ i < J, ¬ fve_U_condJ a H J X i} := by
    ext X
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, fve_U_piJ]
    split_ifs with h
    · rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact Or.inl ⟨h1, h2, fun i hi hc => h3 i hi ⟨by omega, hc⟩⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h2⟩)
        · exact ⟨⟨h1, h2⟩, fun i hi hc => h3 i hi hc.2⟩
        · obtain ⟨j, hj, hc⟩ := h; exact absurd hc (h2 j hj)
    · push Not at h
      constructor
      · rintro rfl; exact Or.inr ⟨rfl, h⟩
      · rintro (⟨h1, h2, -⟩ | ⟨rfl, -⟩)
        · exact absurd h2 (h z h1)
        · rfl
  rw [e]
  have hc : ∀ i, Measurable fun X => fve_U_condJ a H J X i :=
    fun i => measurableSet_setOfPred.1 (fve_U_condJ_meas a H J i)
  refine MeasurableSet.union (measurableSet_setOfPred.2 ?_) (measurableSet_setOfPred.2 ?_)
  · exact measurable_const.and ((hc z).and
      (Measurable.forall fun i => measurable_const.imp (hc i).not))
  · exact measurable_const.and (Measurable.forall fun i => measurable_const.imp (hc i).not)

lemma fve_U_pi_measurable (a H : ℕ) : Measurable (fvd_R_pi a H) := by
  have : fvd_R_pi a H = fun X => fve_U_piJ a H (Jtime X) X := funext (fve_U_pi_eq a H)
  rw [this]
  exact Sheffield.Proved.Var.measurable_comp_J _ (fve_U_piJ_meas a H)

lemma fve_U_G_meas (a H : ℕ) (v : List Sym) : MeasurableSet (fvd_R_G a H v) := by
  have e : fvd_R_G a H v = {X | fvd_R_pi a H X < Jtime X} ∩ fvd_R_pi a H ⁻¹' {v.length} ∩
      {X | segment X (-(v.length : ℤ)) (-1) = v} := by
    ext X
    simp only [fvd_R_G, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have : fvd_R_pi a H X = v.length := by rw [← h2, fvd_R_segment_length]
      exact ⟨⟨h1, this⟩, by rw [← this]; exact h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by rw [h2]; exact h3⟩
  rw [e]
  exact ((measurableSet_lt (fve_U_pi_measurable a H) Sheffield.Proved.Var.measurable_Jtime).inter
    (fve_U_pi_measurable a H (measurableSet_singleton _))).inter
    (fve_U_seg_meas _ _ id (fun w => w = v))

/-! ## Sets determined by the observed word at a regular time -/

lemma fve_U_det_meas {E D : Set Seq} {τ : Seq → ℕ} (hE : fvd_R_Regular E τ)
    (hD : fvd_R_Determined E D τ) : MeasurableSet D := by
  rw [fvd_R_iUnion_Ew τ hD.1]
  refine MeasurableSet.iUnion fun w => ?_
  rcases fvd_R_D_Ew hD w with h | h <;> rw [h]
  · exact MeasurableSet.empty
  · exact fvd_R_Ew_measurable hE w

/-- **Summing the conditional-law kernel over observed words**, with a kernel `g` depending on
the observed word. -/
theorem fve_U_varStep (p : unitInterval) {E D : Set Seq} {τ : Seq → ℕ}
    (hE : fvd_R_Regular E τ) (hD : fvd_R_Determined E D τ) (B : List Sym → Set Seq)
    (g : List Sym → ℝ≥0∞)
    (hg : ∀ w, (D ∩ fvd_R_Ew E τ w).Nonempty →
      mu p (fvd_R_EwB E τ w (B w)) ≤ g w * mu p (fvd_R_Ew E τ w))
    {A : Set Seq}
    (hA : ∀ X ∈ A, X ∈ D ∧ shiftBy (-(τ X : ℤ)) X ∈ B (segment X (-(τ X : ℤ)) (-1))) :
    mu p A ≤ ∫⁻ X in D, g (segment X (-(τ X : ℤ)) (-1)) ∂(mu p) := by
  have hAD : A ⊆ D := fun X h => (hA X h).1
  have hmeasD : ∀ w, MeasurableSet (D ∩ fvd_R_Ew E τ w) := by
    intro w
    rcases fvd_R_D_Ew hD w with h | h <;> rw [h]
    · exact MeasurableSet.empty
    · exact fvd_R_Ew_measurable hE w
  have hpiece : ∀ w, mu p (A ∩ fvd_R_Ew E τ w) ≤
      ∫⁻ X in D ∩ fvd_R_Ew E τ w, g (segment X (-(τ X : ℤ)) (-1)) ∂(mu p) := by
    intro w
    rcases fvd_R_D_Ew hD w with h | h
    · have : A ∩ fvd_R_Ew E τ w = ∅ := Set.eq_empty_of_subset
        (Set.inter_subset_inter_left _ hAD) h
      rw [this]; simp
    · have hne : (D ∩ fvd_R_Ew E τ w).Nonempty ∨ fvd_R_Ew E τ w = ∅ := by
        rcases (fvd_R_Ew E τ w).eq_empty_or_nonempty with h' | h'
        · exact Or.inr h'
        · exact Or.inl (by rw [h]; exact h')
      rcases hne with hne | hne
      · calc mu p (A ∩ fvd_R_Ew E τ w) ≤ mu p (fvd_R_EwB E τ w (B w)) := by
              apply measure_mono
              rintro X ⟨hXA, hXE, hXw⟩
              have := (hA X hXA).2
              rw [hXw] at this
              exact ⟨hXE, hXw, this⟩
          _ ≤ g w * mu p (fvd_R_Ew E τ w) := hg w hne
          _ = ∫⁻ X in D ∩ fvd_R_Ew E τ w, g (segment X (-(τ X : ℤ)) (-1)) ∂(mu p) := by
              rw [setLIntegral_congr_fun (hmeasD w) (g := fun _ => g w)
                (fun X hX => by rw [hX.2.2]), setLIntegral_const, h]
      · rw [hne]; simp
  calc mu p A ≤ ∑' w, mu p (A ∩ fvd_R_Ew E τ w) := by
        conv_lhs => rw [fvd_R_iUnion_Ew τ (hAD.trans hD.1)]
        exact measure_iUnion_le _
    _ ≤ ∑' w, ∫⁻ X in D ∩ fvd_R_Ew E τ w, g (segment X (-(τ X : ℤ)) (-1)) ∂(mu p) :=
        tsum_le_tsum hpiece
    _ = ∫⁻ X in D, g (segment X (-(τ X : ℤ)) (-1)) ∂(mu p) := by
        conv_rhs => rw [fvd_R_iUnion_Ew τ hD.1]
        exact (lintegral_iUnion hmeasD (fun w w' hww' => ((fvd_R_Ew_disjoint E τ hww').mono
          Set.inter_subset_right Set.inter_subset_right)) _).symm

/-! ## Sets determined by the word at `π` -/

/-- `T ⊆ {π < J}` is determined by the observed word at `π`. -/
def fve_U_DetPi (a H : ℕ) (T : Set Seq) : Prop :=
  T ⊆ {X | fvd_R_pi a H X < Jtime X} ∧
    ∀ X ∈ T, ∀ X', fvd_R_pi a H X' < Jtime X' →
      segment X' (-(fvd_R_pi a H X' : ℤ)) (-1) = segment X (-(fvd_R_pi a H X : ℤ)) (-1) → X' ∈ T

lemma fve_U_DetPi_G {a H : ℕ} {T : Set Seq} (hT : fve_U_DetPi a H T) (v : List Sym) :
    T ∩ fvd_R_G a H v = ∅ ∨ T ∩ fvd_R_G a H v = fvd_R_G a H v := by
  by_cases hne : (T ∩ fvd_R_G a H v).Nonempty
  · right
    obtain ⟨X₀, hX₀T, -, hX₀v⟩ := hne
    exact Set.inter_eq_right.2 fun X ⟨hX1, hX2⟩ =>
      hT.2 X₀ hX₀T X hX1 (by rw [hX2, hX₀v])
  · left; exact Set.not_nonempty_iff_eq_empty.1 hne

lemma fve_U_iUnion_G {a H : ℕ} {T : Set Seq} (hT : T ⊆ {X | fvd_R_pi a H X < Jtime X}) :
    T = ⋃ v, T ∩ fvd_R_G a H v := by
  ext X
  simp only [mem_iUnion, mem_inter_iff]
  exact ⟨fun h => ⟨_, h, hT h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

lemma fve_U_DetPi_meas {a H : ℕ} {T : Set Seq} (hT : fve_U_DetPi a H T) : MeasurableSet T := by
  rw [fve_U_iUnion_G hT.1]
  refine MeasurableSet.iUnion fun v => ?_
  rcases fve_U_DetPi_G hT v with h | h <;> rw [h]
  · exact MeasurableSet.empty
  · exact fve_U_G_meas a H v

lemma fve_U_G_disj (a H : ℕ) : Pairwise (Function.onFun Disjoint (fun v => fvd_R_G a H v)) := by
  intro v v' hvv'
  rw [Function.onFun, Set.disjoint_left]
  rintro X ⟨-, h1⟩ ⟨-, h2⟩
  exact hvv' (h1.symm.trans h2)

/-- **Condition first on the word at `π`.** -/
theorem fve_U_unionG (p : unitInterval) {a H : ℕ} {T : Set Seq} (hT : fve_U_DetPi a H T)
    (F : Seq → ℝ≥0∞) (K : ℝ≥0∞)
    (hF : ∀ v, ∫⁻ X in fvd_R_G a H v, F X ∂(mu p) ≤ K * mu p (fvd_R_G a H v)) :
    ∫⁻ X in T, F X ∂(mu p) ≤ K * mu p T := by
  have hmeas : ∀ v, MeasurableSet (T ∩ fvd_R_G a H v) := by
    intro v
    rcases fve_U_DetPi_G hT v with h | h <;> rw [h]
    · exact MeasurableSet.empty
    · exact fve_U_G_meas a H v
  have hdisj : Pairwise (Function.onFun Disjoint (fun v => T ∩ fvd_R_G a H v)) :=
    fun v v' h => ((fve_U_G_disj a H h).mono Set.inter_subset_right Set.inter_subset_right)
  calc ∫⁻ X in T, F X ∂(mu p) ≤ ∑' v, ∫⁻ X in T ∩ fvd_R_G a H v, F X ∂(mu p) := by
        conv_lhs => rw [fve_U_iUnion_G hT.1]
        exact lintegral_iUnion_le _ _
    _ ≤ ∑' v, K * mu p (T ∩ fvd_R_G a H v) := by
        refine tsum_le_tsum fun v => ?_
        rcases fve_U_DetPi_G hT v with h | h <;> rw [h]
        · simp
        · exact hF v
    _ = K * mu p T := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hmeas, ← fve_U_iUnion_G hT.1]

/-! ## Inverse-buffer moments for an arbitrary regularized time -/

/-- Lowering the buffer exponent in item (4). -/
lemma fve_U_buffer_lower (p : unitInterval) {a H L : ℕ} {C M M' : ℝ} {πt : Seq → ℕ}
    (hM' : 0 ≤ M') (hMM : M' ≤ M) (w : List Sym)
    (h4 : ∀ ζ : ℝ, 1 / (L : ℝ) ≤ ζ →
      (mu p {X | X ∈ fvd_R_G a H w ∧ (fvd_cf (fvd_R_obs X (πt X)) : ℝ) ≤ ζ * L}).toReal ≤
        C * ζ ^ M * (mu p (fvd_R_G a H w)).toReal) (hL : 1 ≤ L) :
    ∀ ζ : ℝ, 1 / (L : ℝ) ≤ ζ →
      (mu p {X | X ∈ fvd_R_G a H w ∧ (fvd_cf (fvd_R_obs X (πt X)) : ℝ) ≤ ζ * L}).toReal ≤
        max C 1 * ζ ^ M' * (mu p (fvd_R_G a H w)).toReal := by
  intro ζ hζ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ
  have hG : 0 ≤ (mu p (fvd_R_G a H w)).toReal := ENNReal.toReal_nonneg
  rcases le_or_gt ζ 1 with h1 | h1
  · have hpow : ζ ^ M ≤ ζ ^ M' := Real.rpow_le_rpow_of_exponent_ge hζ0 h1 hMM
    have hzM : 0 ≤ ζ ^ M := Real.rpow_nonneg hζ0.le _
    calc _ ≤ C * ζ ^ M * (mu p (fvd_R_G a H w)).toReal := h4 ζ hζ
      _ ≤ max C 1 * ζ ^ M * (mu p (fvd_R_G a H w)).toReal := by
          gcongr; exact le_max_left _ _
      _ ≤ max C 1 * ζ ^ M' * (mu p (fvd_R_G a H w)).toReal := by
          gcongr
  · have hpow : 1 ≤ ζ ^ M' := Real.one_le_rpow h1.le hM'
    calc _ ≤ (mu p (fvd_R_G a H w)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun X (h : X ∈ {X | X ∈ fvd_R_G a H w ∧ _}) => h.1)
      _ = 1 * 1 * (mu p (fvd_R_G a H w)).toReal := by ring
      _ ≤ max C 1 * ζ ^ M' * (mu p (fvd_R_G a H w)).toReal := by
          gcongr
          exact le_max_right _ _

/-- **Corollary `shield-inverse` at an arbitrary regularized time** (as in the proof of
`fvd_shield_inverse_of`): for `0 < s`, `s + 1 ≤ M`, uniformly over the word `v` at `π`,
`∫_{G_v} (L/(c_f(X(-π̃,-1))+1))^s ≤ C_s μ(G_v)`. -/
theorem fve_U_moment (p : unitInterval) {a H L : ℕ} {ε₂ C M : ℝ} {πt : Seq → ℕ}
    (hreg : fvd_R_IsRegularized p a H ε₂ L C M πt) {s : ℝ} (hs : 0 < s) (hsM : s + 1 ≤ M)
    (hL : 1 ≤ L) (v : List Sym) :
    ∫⁻ X in fvd_R_G a H v,
        ENNReal.ofReal (((L : ℝ) / (fvd_cf (fvd_R_obs X (πt X)) + 1)) ^ s) ∂(mu p) ≤
      ENNReal.ofReal (1 + 2 ^ (s + 1) * max C 1) * mu p (fvd_R_G a H v) := by
  unfold fvd_R_IsRegularized at hreg
  rw [← lintegral_indicator (fve_U_G_meas a H v)]
  exact fvd_R_moment (mu p) hs (le_trans zero_le_one (le_max_right _ _)) hL _
    (fun X => fvd_cf (fvd_R_obs X (πt X)))
    (fve_U_buffer_lower p (by linarith) hsM v (fun ζ hζ => hreg.2.2.2.2 ζ hζ v) hL)

end FV
