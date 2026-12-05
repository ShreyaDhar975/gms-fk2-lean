import GMSFK2.IHConv
import GMSFK2.SubseqLaw

/-!
# Lemma `prop-I^H-law`, eq. `(eqn-I^H-law)` (tail form)

`m^{−2} Ĩ_m^H → ((1−p)/4)² τ` in law, with `τ = inf{t ≥ 0 : U(t) = −1}`.

Route: `prop-subsequence-law` on `Seq × Ω_C` (the word, and an independent copy of the Brownian
motion carrying `τ`), with `S_m = Ĩ_m^H`, `N_n = T_n` (`T_n / n → 4/(1−p)`, `ae_Tn_tendsto`),
`S_{N_n} = I_n^H` (`It_Tn`), and `n^{−2} I_n^H → τ` in law (`ae_IH_tendsto` with
`tailConv_of_ae`). The output constant is `(4/(1−p))^{−2} = ((1−p)/4)²`. The paper writes
`(4/(1−p))²`, which is inverted; see PROGRESS_LOG.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-! ### Generic: a.s. convergence gives `TailConv` -/

theorem tailConv_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Yn : ℕ → Ω → ℝ} (hY : ∀ n, Measurable (Yn n)) {X : Ω → ℝ} (hX : Measurable X)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Yn n ω) atTop (𝓝 (X ω))) : TailConv P Yn X := by
  intro a ha
  have hne : ∀ᵐ ω ∂P, X ω ≠ a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ha] with ω hω
    exact hω
  have hmY : ∀ n, MeasurableSet {ω | a < Yn n ω} := fun n => measurableSet_lt measurable_const (hY n)
  have hmX : MeasurableSet {ω | a < X ω} := measurableSet_lt measurable_const hX
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
    (F := fun n ω => {ω | a < Yn n ω}.indicator (fun _ => (1 : ℝ)) ω)
    (f := fun ω => {ω | a < X ω}.indicator (fun _ => (1 : ℝ)) ω)
    (fun n => (measurable_const.indicator (hmY n)).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ {ω | a < Yn n ω} <;> simp [hω]) (by
      filter_upwards [h, hne] with ω hω hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.1 hω).2 a hlt] with n hn
        simp [Set.indicator, not_lt.2 hn.le, not_lt.2 hlt.le]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.1 hω).1 a hgt] with n hn
        simp [Set.indicator, hn, hgt])
  have e : ∀ s, MeasurableSet s → ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real s :=
    fun s hs => integral_indicator_one hs
  simp only at hlim
  rw [e _ hmX] at hlim
  exact hlim.congr fun n => e _ (hmY n)

/-! ### Measurability -/

lemma measurable_NOH (i : ℕ) : Measurable fun X => NOH X i :=
  PS.measurable_window_fun (fun r => cO r .H) _ _

lemma find_eq_iff' {f : ℕ → ℕ} (n t : ℕ) :
    (if h : ∃ i, n ≤ f i then Nat.find h else 0) = t ↔
      ((∃ i, n ≤ f i) ∧ n ≤ f t ∧ ∀ i < t, ¬ n ≤ f i) ∨ ((¬ ∃ i, n ≤ f i) ∧ t = 0) := by
  by_cases h : ∃ i, n ≤ f i
  · rw [dif_pos h, Nat.find_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨-, h1, h2⟩ | ⟨h', -⟩)
      · exact ⟨h1, h2⟩
      · exact absurd h h'
  · rw [dif_neg h]
    constructor
    · rintro rfl; exact Or.inr ⟨h, rfl⟩
    · rintro (⟨h', -⟩ | ⟨-, rfl⟩)
      · exact absurd h' h
      · rfl

lemma measurable_find_nat {f : ℕ → Seq → ℕ} (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    Measurable fun X => if h : ∃ i, n ≤ f i X then Nat.find h else 0 := by
  have hP : ∀ i, Measurable fun X => n ≤ f i X := fun i =>
    measurableSet_setOfPred.1 ((hf i) measurableSet_Ici)
  refine measurable_to_countable' fun t => ?_
  have : (fun X => if h : ∃ i, n ≤ f i X then Nat.find h else 0) ⁻¹' {t} =
      {X | ((∃ i, n ≤ f i X) ∧ n ≤ f t X ∧ ∀ i < t, ¬ n ≤ f i X) ∨
        ((¬ ∃ i, n ≤ f i X) ∧ t = 0)} := by
    ext X; exact find_eq_iff' (f := fun i => f i X) n t
  rw [this]
  refine measurableSet_setOfPred.2 (Measurable.or (Measurable.and (Measurable.exists hP)
    (Measurable.and (hP t) ?_)) (Measurable.and (Measurable.exists hP).not measurable_const))
  exact Measurable.forall fun i => Measurable.imp measurable_const (hP i).not

lemma measurable_IH (n : ℕ) : Measurable fun X => IH X n :=
  measurable_find_nat (f := fun i X => NOH X i) measurable_NOH n

lemma measurable_NOH_It (k : ℕ) : Measurable fun X => NOH X (It X k) :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × Seq => NOH q.2 q.1)
    fun i => measurable_NOH i).comp ((measurable_It k).prodMk measurable_id)

lemma measurable_Tn (n : ℕ) : Measurable fun X => Tn X n :=
  measurable_find_nat (f := fun k X => NOH X (It X k)) measurable_NOH_It n

/-- `{Ĩ_k < ∞ for all k ≥ 1}`. -/
def Valid : Set Seq := {X | ∀ k, 1 ≤ k → 1 ≤ It X k}

lemma measurableSet_Valid : MeasurableSet Valid :=
  measurableSet_setOfPred.2 (Measurable.forall fun k => Measurable.imp measurable_const
    (measurableSet_setOfPred.1 ((measurable_It k) measurableSet_Ici)))

/-! ### Unboundedness of the success counts -/

lemma exists_ge_of_tendsto_div {s : ℕ → ℕ} {q : ℝ} (hq : 0 < q)
    (h : Tendsto (fun k => (s k : ℝ) / k) atTop (𝓝 q)) (n : ℕ) : ∃ k, n ≤ s k := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hq)))
  set k := max K (⌈2 * (n : ℝ) / q⌉₊ + 1)
  have hk := hK k (le_max_left _ _)
  have hle : ⌈2 * (n : ℝ) / q⌉₊ + 1 ≤ k := le_max_right _ _
  have hk0 : (0 : ℝ) < k := by
    have : 1 ≤ k := le_trans (by omega) hle; exact_mod_cast this
  rw [lt_div_iff₀ hk0] at hk
  have h2 : 2 * (n : ℝ) / q < k := by
    have := Nat.le_ceil (2 * (n : ℝ) / q)
    have : ((⌈2 * (n : ℝ) / q⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hle
    push_cast at this; linarith
  rw [div_lt_iff₀ hq] at h2
  refine ⟨k, ?_⟩
  have : (n : ℝ) < s k := by nlinarith
  exact_mod_cast this.le

/-- A.s. the word is valid and `I_n^H = Ĩ_{T_n}` for all `n ≥ 1`. -/
lemma ae_It_Tn (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p)
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ X ∂(mu p), X ∈ Valid ∧ ∀ n, 1 ≤ n → It X (Tn X n) = IH X n := by
  filter_upwards [ae_xi_slln hLC C, ae_valid hLC C] with X hX hv
  refine ⟨hv, fun n hn => It_Tn hv hn ?_⟩
  have hq : 0 < (1 - (p : ℝ)) / 4 := by linarith
  have hs : Tendsto (fun k => ((∑ j ∈ Finset.range k, xiI X j : ℕ) : ℝ) / k) atTop
      (𝓝 ((1 - (p : ℝ)) / 4)) :=
    hX.congr fun k => by push_cast; simp_rw [xiR_eq]
  obtain ⟨k, hk⟩ := exists_ge_of_tendsto_div hq hs n
  exact ⟨It X k, by rw [NOH_It_eq_sum hv]; exact hk⟩

/-! ### Assembly -/

variable {p : unitInterval}

lemma prod_fst_set {C : Coupling p} (A : Set Seq) :
    {x : Seq × C.Ω | x.1 ∈ A} = A ×ˢ (univ : Set C.Ω) := by ext x; simp

lemma prod_snd_set {C : Coupling p} (A : Set C.Ω) :
    {x : Seq × C.Ω | x.2 ∈ A} = (univ : Set Seq) ×ˢ A := by ext x; simp

lemma rpow_neg_two_mul (n : ℕ) (y : ℝ) : (n : ℝ) ^ (-(2 : ℝ)) * y = y / (n : ℝ) ^ 2 := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, div_eq_inv_mul]

/-- **Lemma `prop-I^H-law`, eq. `(eqn-I^H-law)`.** For every `a` that is not an atom of
`((1−p)/4)² τ`, `P(m^{−2} Ĩ_m^H > a) → P(((1−p)/4)² τ > a)`. -/
theorem IH_law (hLC : Imported.LevelCross) (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (C : Coupling p) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (a : ℝ)
    (ha : C.P {ω | ((1 - (p : ℝ)) / 4) ^ 2 * tauF C.B p ω = a} = 0) :
    Tendsto (fun m : ℕ => (mu p).real {X | a < (It X m : ℝ) / (m : ℝ) ^ 2}) atTop
      (𝓝 (C.P.real {ω | a < ((1 - (p : ℝ)) / 4) ^ 2 * tauF C.B p ω})) := by
  have hp1 : (p : ℝ) < 1 := by linarith
  -- a measurable version of `τ`
  have hτae : AEMeasurable (tauF C.B p) C.P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n =>
      ((((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        ((measurable_IH n).comp (C.hXm (n ^ 2)))).div_const _).aemeasurable))
      (ae_IH_tendsto hLC Shi Shi2 C hp0 hp)
  set τ' := hτae.mk with hτ'
  have hτ'm : Measurable τ' := hτae.measurable_mk
  have hτeq : tauF C.B p =ᵐ[C.P] τ' := hτae.ae_eq_mk
  set PP : Measure (Seq × C.Ω) := (mu p).prod C.P
  set q : ℝ := 4 / (1 - (p : ℝ))
  have hq : 0 < q := by simp only [q]; apply div_pos <;> linarith
  set S : ℕ → Seq × C.Ω → ℝ := fun m x => if x.1 ∈ Valid then (It x.1 m : ℝ) else 0
  set N : ℕ → Seq × C.Ω → ℕ := fun n x => Tn x.1 n
  set Xl : Seq × C.Ω → ℝ := fun x => τ' x.2
  have hfst : ∀ (E : Set Seq), PP {x | x.1 ∈ E} = mu p E := fun E => by
    rw [prod_fst_set, Measure.prod_prod, measure_univ, mul_one]
  have hsnd : ∀ (E : Set C.Ω), PP {x | x.2 ∈ E} = C.P E := fun E => by
    rw [prod_snd_set, Measure.prod_prod, measure_univ, one_mul]
  have lift : ∀ {Q : Seq → Prop}, (∀ᵐ X ∂(mu p), Q X) → ∀ᵐ x ∂PP, Q x.1 := fun {Q} hQ => by
    rw [ae_iff] at hQ ⊢
    exact (hfst {X | ¬ Q X}).trans hQ
  have hcast : ∀ {f : Seq → ℕ}, Measurable f → Measurable fun X => (f X : ℝ) := fun hf =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hf
  have hValid := ae_It_Tn hLC C hp1
  -- transfer through the coupling
  have htransfer : ∀ (f : Seq → ℝ), Measurable f → ∀ b : ℝ, ∀ n : ℕ,
      C.P.real {ω | b < f (C.Xs n ω)} = (mu p).real {X | b < f X} := by
    intro f hf b n
    rw [measureReal_def, measureReal_def, ← C.hlaw n,
      Measure.map_apply (C.hXm n) (measurableSet_lt measurable_const hf)]
    rfl
  have H : SubseqSetting PP 2 q S N Xl :=
    { hα := by norm_num
      hq := hq
      hSm := fun m => Measurable.ite (measurable_fst measurableSet_Valid)
        ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
          ((measurable_It m).comp measurable_fst)) measurable_const
      hS0 := fun m x => by simp only [S]; split_ifs <;> positivity
      mono := fun x => by
        by_cases hx : x.1 ∈ Valid
        · intro a b hab
          have := (It_strictMono hx).monotone hab
          simp only [S, if_pos hx]; exact_mod_cast this
        · intro a b _; simp [S, hx]
      hNm := fun n => (measurable_Tn n).comp measurable_fst
      hN := lift (ae_Tn_tendsto hLC C hp1)
      hX := hτ'm.comp measurable_snd
      conv := by
        intro b hb
        have hb' : C.P {ω | τ' ω = b} = 0 := by rw [← hsnd]; exact hb
        have hR : PP.real {x | b < Xl x} = C.P.real {ω | b < τ' ω} := by
          rw [measureReal_def, measureReal_def, ← hsnd]; rfl
        rw [hR]
        have hT := tailConv_of_ae (P := C.P)
          (Yn := fun n ω => (IH (C.Xs (n ^ 2) ω) n : ℝ) / (n : ℝ) ^ 2)
          (fun n => ((hcast (measurable_IH n)).comp (C.hXm _)).div_const _) hτ'm (by
            filter_upwards [ae_IH_tendsto hLC Shi Shi2 C hp0 hp, hτeq] with ω h1 h2
            rwa [← h2]) b hb'
        refine hT.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [htransfer (fun X => (IH X n : ℝ) / (n : ℝ) ^ 2)
          ((hcast (measurable_IH n)).div_const _) b (n ^ 2), measureReal_def, measureReal_def,
          ← hfst]
        congr 1
        refine measure_congr ?_
        filter_upwards [lift hValid] with x hx
        simp only [S, N, if_pos hx.1, hx.2 n hn, rpow_neg_two_mul] }
  have hc : q ^ (-(2 : ℝ)) = ((1 - (p : ℝ)) / 4) ^ 2 := by
    rw [Real.rpow_neg hq.le, Real.rpow_two, ← inv_pow, inv_div]
  have ha' : PP {x | q ^ (-(2 : ℝ)) * Xl x = a} = 0 := by
    rw [show {x : Seq × C.Ω | q ^ (-(2 : ℝ)) * Xl x = a} =
      {x | x.2 ∈ {ω | ((1 - (p : ℝ)) / 4) ^ 2 * τ' ω = a}} by ext x; simp [Xl, hc], hsnd]
    rw [← ha]
    refine measure_congr ?_
    filter_upwards [hτeq] with ω hω
    simp only [Set.mem_ofPred_eq, hω]
  have hsub := subsequence_law H a ha'
  have hR : PP.real {x | a < q ^ (-(2 : ℝ)) * Xl x} =
      C.P.real {ω | a < ((1 - (p : ℝ)) / 4) ^ 2 * tauF C.B p ω} := by
    rw [measureReal_def, measureReal_def,
      show {x : Seq × C.Ω | a < q ^ (-(2 : ℝ)) * Xl x} =
        {x | x.2 ∈ {ω | a < ((1 - (p : ℝ)) / 4) ^ 2 * τ' ω}} by ext x; simp [Xl, hc], hsnd]
    congr 1
    refine measure_congr ?_
    filter_upwards [hτeq] with ω hω
    simp only [Set.mem_ofPred_eq, hω]
  rw [hR] at hsub
  refine hsub.congr fun m => ?_
  rw [measureReal_def, measureReal_def, show {x : Seq × C.Ω | a < (m : ℝ) ^ (-(2 : ℝ)) * S m x} =
    {x | x.1 ∈ {X | a < (m : ℝ) ^ (-(2 : ℝ)) * (if X ∈ Valid then (It X m : ℝ) else 0)}} from rfl,
    hfst]
  congr 1
  refine measure_congr ?_
  filter_upwards [hValid] with X hX
  simp only [if_pos hX.1, rpow_neg_two_mul, Set.mem_ofPred_eq]

end FK2
end GMS
