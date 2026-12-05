import GMSFK2.IHCount

/-!
# The successes `ξ_k` are iid, and `T_n / n → 4/(1−p)` (Lemma `prop-I^H-law`, step 2b)

`ξ_k = 1{X_{Ĩ_k + 1} = H-order}`. `{Ĩ_k = t}` depends on `X_1 … X_t`, and `X_{t+1}` is independent
of it (`mu_inter_Exi`, strong Markov at `Ĩ_k`). Hence the `ξ_k` are pairwise independent with
`P(ξ_k = 1) = (1−p)/4`, and the strong law of large numbers gives `∑_{j<k} ξ_j / k → (1−p)/4`.
Since `T_n` is the first passage of these partial sums to `n`, `T_n / n → 4/(1−p)` a.s.
(`ae_Tn_tendsto`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.IS (shiftBy DepOn indep_inter)

/-! ### Generic facts about indicators -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma indepFun_indicator_of_mul {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : μ (A ∩ B) = μ A * μ B) :
    IndepFun (A.indicator fun _ => (1 : ℝ)) (B.indicator fun _ => (1 : ℝ)) μ := by
  have hI : IndepSet A B μ := (indepSet_iff_measure_inter_eq_mul hA hB μ).2 h
  have mA : Measurable[MeasurableSpace.generateFrom {A}] (A.indicator fun _ => (1 : ℝ)) :=
    Measurable.indicator measurable_const (MeasurableSpace.measurableSet_generateFrom rfl)
  have mB : Measurable[MeasurableSpace.generateFrom {B}] (B.indicator fun _ => (1 : ℝ)) :=
    Measurable.indicator measurable_const (MeasurableSpace.measurableSet_generateFrom rfl)
  exact indep_of_indep_of_le hI mA.comap_le mB.comap_le

lemma identDistrib_indicator {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : μ A = μ B) :
    IdentDistrib (A.indicator fun _ => (1 : ℝ)) (B.indicator fun _ => (1 : ℝ)) μ μ where
  aemeasurable_fst := (measurable_const.indicator hA).aemeasurable
  aemeasurable_snd := (measurable_const.indicator hB).aemeasurable
  map_eq := by
    ext s hs
    rw [Measure.map_apply (measurable_const.indicator hA) hs,
      Measure.map_apply (measurable_const.indicator hB) hs,
      Set.indicator_const_preimage_eq_union, Set.indicator_const_preimage_eq_union]
    split_ifs <;> simp [h, prob_compl_eq_one_sub hA, prob_compl_eq_one_sub hB]

end Generic

/-- **First passage of a unit-step counting sequence.** -/
lemma tendsto_first_passage {s : ℕ → ℕ} (h0 : s 0 = 0) (hstep : ∀ k, s (k + 1) ≤ s k + 1)
    {q : ℝ} (hq : 0 < q) (h : Tendsto (fun k => (s k : ℝ) / k) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => ((if hh : ∃ k, n ≤ s k then Nat.find hh else 0 : ℕ) : ℝ) / n) atTop
      (𝓝 q⁻¹) := by
  have hsk : ∀ k, s k ≤ k := fun k => by
    induction k with
    | zero => rw [h0]
    | succ k ih => have := hstep k; omega
  have hex : ∀ n, ∃ k, n ≤ s k := by
    intro n
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hq)))
    set k := max K (⌈2 * (n : ℝ) / q⌉₊ + 1)
    have hk := hK k (le_max_left _ _)
    have hk0 : (0 : ℝ) < k := by
      have : 1 ≤ k := le_trans (by omega) (le_max_right _ _); exact_mod_cast this
    rw [lt_div_iff₀ hk0] at hk
    have h2 : 2 * (n : ℝ) / q < k := by
      have := Nat.le_ceil (2 * (n : ℝ) / q)
      have hle : ⌈2 * (n : ℝ) / q⌉₊ + 1 ≤ k := le_max_right _ _
      have : ((⌈2 * (n : ℝ) / q⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hle
      push_cast at this; linarith
    rw [div_lt_iff₀ hq] at h2
    refine ⟨k, ?_⟩
    have : (n : ℝ) < s k := by nlinarith
    exact_mod_cast this.le
  set T : ℕ → ℕ := fun n => if hh : ∃ k, n ≤ s k then Nat.find hh else 0 with hT
  have hTe : ∀ n, T n = Nat.find (hex n) := fun n => by simp only [hT]; exact dite_eq_left (hex n)
  have hTn : ∀ n, 1 ≤ n → s (T n) = n := by
    intro n hn
    rw [hTe]
    have h1 := Nat.find_spec (hex n)
    have hpos : 1 ≤ Nat.find (hex n) := by
      by_contra hc; push Not at hc
      have : Nat.find (hex n) = 0 := by omega
      rw [this, h0] at h1; omega
    obtain ⟨j, hj⟩ : ∃ j, Nat.find (hex n) = j + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
    have h2 := Nat.find_min (hex n) (show j < Nat.find (hex n) by omega)
    rw [hj] at h1 ⊢
    have := hstep j
    omega
  have hTge : ∀ n, n ≤ T n := fun n => by
    rw [hTe]; exact le_trans (Nat.find_spec (hex n)) (hsk _)
  have hTt : Tendsto T atTop atTop := tendsto_atTop_mono hTge tendsto_id
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / T n) atTop (𝓝 q) :=
    (h.comp hTt).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp, hTn n hn])
  have h2 := h1.inv₀ hq.ne'
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [hT, inv_div]

/-! ### The successes -/

/-- `{ξ_k = 1}`. -/
def Exi (k : ℕ) : Set Seq := {X | X ((It X k : ℤ) + 1) = .order .H}

lemma measurable_It (k : ℕ) : Measurable fun X => It X k := by
  refine measurable_to_countable' fun t => ?_
  rcases t with _ | t
  · have : (fun X => It X k) ⁻¹' {0} = (HI k)ᶜ := by
      ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, HI, Set.mem_compl_iff,
        Set.mem_ofPred_eq]; omega
    rw [this]; exact (measurableSet_HI k).compl
  · have : (fun X => It X k) ⁻¹' {t + 1} = EI k (t + 1) := by
      ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, EI, Set.mem_ofPred_eq]; omega
    rw [this]; exact (depOn_EI k _).measurableSet

lemma measurableSet_coord (i : ℤ) (s : Sym) : MeasurableSet {X : Seq | X i = s} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

lemma measurableSet_Exi (k : ℕ) : MeasurableSet (Exi k) := by
  have : Exi k = ⋃ t : ℕ, {X | It X k = t} ∩ {X | X ((t : ℤ) + 1) = .order .H} := by
    ext X; simp [Exi]
  rw [this]
  exact MeasurableSet.iUnion fun t =>
    (measurable_It k (measurableSet_singleton t)).inter (measurableSet_coord _ _)

lemma depOn_coord (i : ℤ) (s : Sym) : DepOn {i} {X : Seq | X i = s} := fun X X' h => by
  simp only [Set.mem_ofPred_eq]; rw [h i (Finset.mem_singleton_self i)]

lemma ae_HI (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) (k : ℕ) :
    ∀ᵐ X ∂(mu p), k = 0 ∨ X ∈ HI k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · exact ae_of_all _ fun _ => Or.inl h
  · have : (mu p) (HI k)ᶜ = 0 := (prob_compl_eq_zero_iff (measurableSet_HI k)).2 (mu_HI_all hLC C h)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with X hX
    right; simpa using hX

/-- **Strong Markov property at `Ĩ_k`.** -/
theorem mu_inter_Exi (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) {k : ℕ}
    (hk : 1 ≤ k) {A : Set Seq}
    (hA : ∀ t : ℕ, DepOn (Finset.Icc (1 : ℤ) t) (A ∩ EI k t)) :
    mu p (A ∩ Exi k) = mu p A * symLaw p {.order .H} := by
  have hHI := ae_HI hLC C k
  have hae : A ∩ Exi k =ᵐ[mu p] ⋃ t : ℕ, (A ∩ EI k t) ∩ {X | X ((t : ℤ) + 1) = .order .H} := by
    filter_upwards [hHI] with X hX
    rcases hX with h | hX
    · omega
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Exi, EI, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, he⟩; exact ⟨_, ⟨ha, hX, rfl⟩, he⟩
    · rintro ⟨t, ⟨ha, -, rfl⟩, he⟩; exact ⟨ha, he⟩
  have hA' : A =ᵐ[mu p] ⋃ t : ℕ, A ∩ EI k t := by
    filter_upwards [hHI] with X hX
    rcases hX with h | hX
    · omega
    simp only [Set.mem_iUnion, Set.mem_inter_iff, EI, Set.mem_ofPred_eq]
    exact ⟨fun ha => ⟨_, ha, hX, rfl⟩, fun ⟨_, ha, _⟩ => ha⟩
  have hdisj : ∀ (B : ℕ → Set Seq), Pairwise (Function.onFun Disjoint fun t : ℕ => A ∩ EI k t ∩ B t) :=
    fun B a b hab => Set.disjoint_left.2 fun X ha hb => hab (ha.1.2.2.symm.trans hb.1.2.2)
  have hdisj' : Pairwise (Function.onFun Disjoint fun t : ℕ => A ∩ EI k t) :=
    fun a b hab => Set.disjoint_left.2 fun X ha hb => hab (ha.2.2.symm.trans hb.2.2)
  rw [measure_congr hae, measure_iUnion (hdisj _) fun t =>
      ((hA t).measurableSet).inter (measurableSet_coord _ _),
    measure_congr hA', measure_iUnion hdisj' fun t => (hA t).measurableSet,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun t => ?_
  have hd : Disjoint (Finset.Icc (1 : ℤ) t) {(t : ℤ) + 1} := by
    rw [Finset.disjoint_singleton_right]; simp
  rw [indep_inter p hd (hA t) (depOn_coord _ _), mu_coord]

lemma It_lt_of {X : Seq} {j : ℕ} : ∀ d : ℕ, 1 ≤ It X (j + 1 + d) →
    (j = 0 ∨ 1 ≤ It X j) ∧ It X j < It X (j + 1 + d) := by
  intro d
  induction d with
  | zero => intro h; exact ⟨(It_succ_spec X j h).1, (It_succ_spec X j h).2.1⟩
  | succ d ih =>
    intro h
    have hs := It_succ_spec X (j + 1 + d) h
    have h1 : 1 ≤ It X (j + 1 + d) := by rcases hs.1 with h' | h' <;> omega
    exact ⟨(ih h1).1, lt_trans (ih h1).2 hs.2.1⟩

lemma depOn_Exi_EI {j k : ℕ} (hjk : j < k) (t : ℕ) :
    DepOn (Finset.Icc (1 : ℤ) t) (Exi j ∩ EI k t) := by
  have one : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (1 : ℤ) t, X i = X' i) →
      X ∈ Exi j ∩ EI k t → X' ∈ Exi j ∩ EI k t := by
    intro X X' h ⟨hx, he⟩
    have he' : X' ∈ EI k t := (depOn_EI k t X X' h).1 he
    obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - j - 1, by omega⟩
    obtain ⟨hj, hlt⟩ := It_lt_of d he.1
    rw [he.2] at hlt
    have hIj : It X' j = It X j := by
      rcases hj with rfl | hj
      · simp [It]
      · exact It_congr j (It X j) X X' (fun i hi => h i (by
          simp only [Finset.mem_Icc] at hi ⊢; omega)) hj rfl
    refine ⟨?_, he'⟩
    simp only [Exi, Set.mem_ofPred_eq] at hx ⊢
    rw [hIj, ← h _ (by simp only [Finset.mem_Icc]; omega)]
    exact hx
  intro X X' h
  exact ⟨one X X' h, one X' X fun i hi => (h i hi).symm⟩

lemma Exi_zero : Exi 0 = {X | X 1 = .order .H} := by
  ext X; simp [Exi, It]

theorem mu_Exi (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) (k : ℕ) :
    mu p (Exi k) = symLaw p {.order .H} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Exi_zero]; exact mu_coord p 1 _
  · have := mu_inter_Exi hLC C hk fun t => by
      rw [Set.univ_inter]; exact depOn_EI k t
    rwa [Set.univ_inter, measure_univ, one_mul] at this

theorem mu_Exi_inter (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) {j k : ℕ}
    (hjk : j < k) : mu p (Exi j ∩ Exi k) = mu p (Exi j) * mu p (Exi k) := by
  rw [mu_inter_Exi hLC C (by omega) (depOn_Exi_EI hjk), mu_Exi hLC C k]

/-! ### The strong law -/

/-- `ξ_k` as a real random variable. -/
def xiR (k : ℕ) : Seq → ℝ := (Exi k).indicator fun _ => (1 : ℝ)

lemma xiR_eq (X : Seq) (k : ℕ) : xiR k X = (xiI X k : ℝ) := by
  simp only [xiR, xiI, Set.indicator, Exi, Set.mem_ofPred_eq]
  split_ifs with h <;> simp [h]

lemma symLaw_orderH (p : unitInterval) :
    symLaw p {.order .H} = ENNReal.ofReal ((1 - (p : ℝ)) / 4) := by
  simp [symLaw, Set.indicator]

theorem ae_xi_slln (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ᵐ X ∂(mu p), Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, xiR i X) / n) atTop
      (𝓝 ((1 - (p : ℝ)) / 4)) := by
  have hint : Integrable (xiR 0) (mu p) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_Exi 0)
  have hindep : Pairwise fun i j => IndepFun (xiR i) (xiR j) (mu p) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact indepFun_indicator_of_mul (measurableSet_Exi i) (measurableSet_Exi j)
        (mu_Exi_inter hLC C h)
    · refine indepFun_indicator_of_mul (measurableSet_Exi i) (measurableSet_Exi j) ?_
      rw [Set.inter_comm, mu_Exi_inter hLC C h, mul_comm]
  have hident : ∀ i, IdentDistrib (xiR i) (xiR 0) (mu p) (mu p) := fun i =>
    identDistrib_indicator (measurableSet_Exi i) (measurableSet_Exi 0)
      (by rw [mu_Exi hLC C, mu_Exi hLC C])
  have hE : ∫ X, xiR 0 X ∂(mu p) = (1 - (p : ℝ)) / 4 := by
    rw [xiR, show (fun _ : Seq => (1 : ℝ)) = 1 from rfl, integral_indicator_one (measurableSet_Exi 0), measureReal_def, mu_Exi hLC C,
      symLaw_orderH, ENNReal.toReal_ofReal]
    have := p.2.2; linarith
  have := strong_law_ae_real xiR hint hindep hident
  rw [hE] at this
  exact this

/-- `Ĩ_k < ∞` for all `k ≥ 1`, a.s. -/
lemma ae_valid (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ᵐ X ∂(mu p), ∀ k, 1 ≤ k → 1 ≤ It X k := by
  rw [ae_all_iff]; intro k
  filter_upwards [ae_HI hLC C k] with X hX hk
  rcases hX with h | h
  · omega
  · exact h

/-- **`T_n / n → 4/(1−p)` a.s.** -/
theorem ae_Tn_tendsto (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p)
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ X ∂(mu p), Tendsto (fun n : ℕ => (Tn X n : ℝ) / n) atTop (𝓝 (4 / (1 - (p : ℝ)))) := by
  filter_upwards [ae_xi_slln hLC C, ae_valid hLC C] with X hX hv
  have hq : 0 < (1 - (p : ℝ)) / 4 := by linarith
  set s : ℕ → ℕ := fun k => ∑ j ∈ Finset.range k, xiI X j
  have hs : Tendsto (fun k => (s k : ℝ) / k) atTop (𝓝 ((1 - (p : ℝ)) / 4)) :=
    hX.congr fun k => by simp only [s]; push_cast; simp_rw [xiR_eq]
  have := tendsto_first_passage (s := s) (by simp [s]) (fun k => by
    simp only [s, Finset.sum_range_succ]; unfold xiI; split_ifs <;> omega) hq hs
  rw [inv_div] at this
  refine this.congr fun n => ?_
  rw [Tn_eq hv]

end FK2
end GMS
