import FV.ShieldWalkThin
import FV.ShieldWalkRace
import FV.ShieldWalkCoin
import FV.ShieldWalkSurv

/-! # FV §5: eq. `rw-race`, `P[J_h^H < J_c^C] ≍ min(1, c/h)`, in the abstract atom model -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FV

/-- `{T_h < ∞}`: the walk reaches `-h`. -/
def fvd_W_hitE (h : ℕ) : Set (ℕ → ℤ) := {y | ∃ k, fvd_W_Z y k ≤ -(h : ℤ)}

lemma fvd_W_measurableSet_hitE (h : ℕ) : MeasurableSet (fvd_W_hitE h) := by
  have : fvd_W_hitE h = ⋃ k, {y | fvd_W_Z y k ≤ -(h : ℤ)} := by
    ext y; simp [fvd_W_hitE]
  rw [this]
  exact MeasurableSet.iUnion fun k => measurableSet_le (fvd_W_measurable_Z k) measurable_const

lemma fvd_W_measurable_Swalk (b : Bool) (n : ℕ) :
    Measurable (fun a : ℕ → Bool × ℤ => fvd_Swalk a b n) := by
  unfold fvd_Swalk
  exact Finset.measurable_sum _ (fun i _ =>
    (measurable_of_countable (fun q : Bool × ℤ => if q.1 = b then q.2 else 0)).comp
      (measurable_pi_apply i))

lemma fvd_W_measurableSet_race (h c : ℕ) :
    MeasurableSet {a : ℕ → Bool × ℤ | fvd_race a h c} := by
  have : {a : ℕ → Bool × ℤ | fvd_race a h c} =
      ⋃ n, ((⋂ j ∈ Finset.range n, {a | -(h : ℤ) < fvd_SH a j}) ∩ {a | fvd_SH a n = -(h : ℤ)} ∩
        ⋂ j ∈ Finset.range (n + 1), {a | -(c : ℤ) < fvd_SC a j}) := by
    ext a
    simp only [fvd_race, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨n, h1, h2, h3⟩; exact ⟨n, ⟨h1, h2⟩, h3⟩
    · rintro ⟨n, ⟨h1, h2⟩, h3⟩; exact ⟨n, h1, h2, h3⟩
  rw [this]
  refine MeasurableSet.iUnion fun n => ?_
  refine ((MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_).inter ?_).inter
    (MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_)
  · exact measurableSet_lt measurable_const (fvd_W_measurable_Swalk true j)
  · exact measurableSet_eq_fun (fvd_W_measurable_Swalk true n) measurable_const
  · exact measurableSet_lt measurable_const (fvd_W_measurable_Swalk false j)

/-- The race event in the three-sequence model. -/
def fvd_W_R (h c : ℕ) : Set (((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ)) :=
  {ω | ω.1.2 ∈ fvd_W_hitE h ∧ ω.2 ∈ fvd_W_surv c (fvd_W_clock h ω.1)}

lemma fvd_W_measurableSet_R (h c : ℕ) : MeasurableSet (fvd_W_R h c) := by
  have : fvd_W_R h c = ⋃ n : ℕ,
      ({x : (ℕ → Bool) × (ℕ → ℤ) | x.2 ∈ fvd_W_hitE h ∧ fvd_W_clock h x = n} ×ˢ
        fvd_W_surv c n) := by
    ext ω
    simp only [fvd_W_R, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, ⟨h1, rfl⟩, h2⟩
    · rintro ⟨n, ⟨h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩
  rw [this]
  refine MeasurableSet.iUnion fun n => MeasurableSet.prod ?_ (fvd_W_measurableSet_surv c n)
  exact ((fvd_W_measurableSet_hitE h).preimage measurable_snd).inter
    (fvd_W_measurable_clock h (measurableSet_singleton n))

/-- Almost surely the coins have infinitely many heads and the `H`-increments are skip-free. -/
lemma fvd_W_P3_ae_good (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] :
    ∀ᵐ ω ∂(fvd_W_P3 p), (∀ k, ∃ n, k ≤ fvd_W_cT ω.1.1 n) ∧ ω.1.2 ∈ fvd_W_good := by
  have h1 : ∀ᵐ x ∂(fvd_W_Pc p), (∀ k, ∃ n, k ≤ fvd_W_cT x.1 n) :=
    (Measure.quasiMeasurePreserving_fst).ae fvd_W_Pb_ae_pos
  have h2 : ∀ᵐ x ∂(fvd_W_Pc p), x.2 ∈ fvd_W_good :=
    (Measure.quasiMeasurePreserving_snd).ae (fvd_W_Pw_good p)
  have h12 : ∀ᵐ x ∂(fvd_W_Pc p), (∀ k, ∃ n, k ≤ fvd_W_cT x.1 n) ∧ x.2 ∈ fvd_W_good := by
    filter_upwards [h1, h2] with x hx1 hx2 using ⟨hx1, hx2⟩
  exact (Measure.quasiMeasurePreserving_fst).ae h12

/-- The atom-model probability of an event, through the thinning. -/
lemma fvd_W_P_eq (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    {E : Set (ℕ → Bool × ℤ)} (hE : MeasurableSet E) :
    Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) E = fvd_W_P3 p (fvd_W_Phi ⁻¹' E) := by
  rw [← fvd_W_thin p, Measure.map_apply fvd_W_measurable_Phi hE]

/-- `P[J_h^H < J_c^C] = E[1{T_h < ∞} P[τ_c > N_h]]` (eq. `rw-survival` + independence of the
clock and `S^C`). -/
lemma fvd_W_race_lintegral (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (h c : ℕ) :
    Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c} =
      ∫⁻ x, (fvd_W_Pw p) {z | x.2 ∈ fvd_W_hitE h ∧ z ∈ fvd_W_surv c (fvd_W_clock h x)}
        ∂(fvd_W_Pc p) := by
  rw [fvd_W_P_eq p (fvd_W_measurableSet_race h c)]
  have hae : fvd_W_Phi ⁻¹' {a | fvd_race a h c} =ᵐ[fvd_W_P3 p] fvd_W_R h c := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [fvd_W_P3_ae_good p] with ω ⟨hb, hy⟩
    obtain ⟨⟨b, y⟩, z⟩ := ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, fvd_W_R, fvd_W_hitE, fvd_W_clock]
    exact fvd_W_race_iff hb hy h c
  rw [measure_congr hae, fvd_W_P3, Measure.prod_apply (fvd_W_measurableSet_R h c)]
  rfl

lemma fvd_W_beta_bounds {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    0 < fvd_beta p ∧ fvd_beta p ≤ 1 :=
  ⟨by linarith [fvd_W_beta_gt hp0 hp], (fvd_W_beta_lt hp0 hp).le⟩

lemma fvd_W_toReal_le_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {s : Set α} {x : ℝ}
    (hx : (μ s).toReal ≤ x) : μ s ≤ ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ s)]; exact ENNReal.ofReal_le_ofReal hx

lemma fvd_W_min_le {K x : ℝ} (hx : 0 ≤ x) : min 1 (K * x) ≤ max 1 K * min 1 x := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    calc min 1 (K * x) ≤ K * x := min_le_right _ _
      _ ≤ max 1 K * x := mul_le_mul_of_nonneg_right (le_max_right _ _) hx
  · rw [min_eq_left h, mul_one]; exact (min_le_left _ _).trans (le_max_left _ _)

/-- `E[(N_h+1)^{-β}] ≤ 10 E[(T_h+1)^{-β}]` (eq. `rw-negative-moment`, via the coins). -/
lemma fvd_W_clock_negmoment (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (h : ℕ) :
    ∫⁻ x, ENNReal.ofReal (fvd_W_g β (fvd_W_clock h x)) ∂(fvd_W_Pc p) ≤
      ENNReal.ofReal 10 * ∫⁻ y, ENNReal.ofReal (fvd_W_g β (fvd_W_hit y h)) ∂(fvd_W_Pw p) := by
  have hmeasg : Measurable (fun x : (ℕ → Bool) × (ℕ → ℤ) =>
      ENNReal.ofReal (fvd_W_g β (fvd_W_clock h x))) :=
    (measurable_from_nat (f := fun n => ENNReal.ofReal (fvd_W_g β n))).comp
      (fvd_W_measurable_clock h)
  have hm2 : Measurable (fun y : ℕ → ℤ => ENNReal.ofReal (fvd_W_g β (fvd_W_hit y h))) :=
    (measurable_from_nat (f := fun n => ENNReal.ofReal (fvd_W_g β n))).comp
      (fvd_W_measurable_hit h)
  rw [fvd_W_Pc, lintegral_prod_symm' _ hmeasg, ← lintegral_const_mul _ hm2]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact fvd_W_coin_negmoment hβ0 hβ1 (fvd_W_hit y h)

/-- Upper half of eq. `rw-race`: `P[J_h^H < J_c^C] ≤ C₁ min(1, c/h)`. -/
theorem fvd_W_race_upper (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ h c : ℕ, 1 ≤ h → 1 ≤ c →
      (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c}).toReal ≤
        C₁ * min 1 ((c : ℝ) / h) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hsb⟩ := fvd_W_survival_bound p hp0 hp hT
  obtain ⟨C, hC, hneg⟩ := fvd_W_hit_negmoment p hp0 hp hT
  obtain ⟨hβ0, hβ1⟩ := fvd_W_beta_bounds hp0 hp
  refine ⟨max 1 (C₀ * (10 * C)), by positivity, fun h c hh hc => ?_⟩
  have hmeasg : Measurable (fun x : (ℕ → Bool) × (ℕ → ℤ) =>
      ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_clock h x))) :=
    (measurable_from_nat (f := fun n => ENNReal.ofReal (fvd_W_g (fvd_beta p) n))).comp
      (fvd_W_measurable_clock h)
  have h1 : ∫⁻ x, (fvd_W_Pw p) {z | x.2 ∈ fvd_W_hitE h ∧ z ∈ fvd_W_surv c (fvd_W_clock h x)}
        ∂(fvd_W_Pc p) ≤
      ∫⁻ x, ENNReal.ofReal (C₀ * c) * ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_clock h x))
        ∂(fvd_W_Pc p) := by
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (measure_mono (show {z | x.2 ∈ fvd_W_hitE h ∧ z ∈ fvd_W_surv c (fvd_W_clock h x)}
      ⊆ fvd_W_surv c (fvd_W_clock h x) from fun z hz => hz.2)).trans
      (fvd_W_toReal_le_ofReal ?_)
    exact (hsb c _ hc).2
  rw [lintegral_const_mul _ hmeasg] at h1
  have h2 := fvd_W_clock_negmoment p hβ0 hβ1 h
  have h3 : ENNReal.ofReal 10 * ∫⁻ y, ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_hit y h))
      ∂(fvd_W_Pw p) ≤ ENNReal.ofReal (10 * (C / h)) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (hneg h hh) _
  have key : Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c} ≤
      ENNReal.ofReal (C₀ * c * (10 * (C / h))) := by
    rw [fvd_W_race_lintegral, ENNReal.ofReal_mul (by positivity)]
    exact h1.trans (mul_le_mul_right (h2.trans h3) _)
  have hle1 : (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hleK : (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c}).toReal ≤
      C₀ * (10 * C) * ((c : ℝ) / h) := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) key).trans (le_of_eq ?_)
    ring
  exact (le_min hle1 hleK).trans (fvd_W_min_le (by positivity))

/-- Choice of the clock threshold `K ≍ h^{1/β}`. -/
lemma fvd_W_K_choice {β C₀ : ℝ} (hβ0 : 0 < β) (hC₀ : 0 < C₀) :
    ∃ A : ℝ, 0 < A ∧ A ≤ 1 ∧ ∀ h : ℕ, 1 ≤ h → ∃ K : ℕ,
      C₀ * h * fvd_W_g β K ≤ 1 / 2 ∧ A / h ≤ fvd_W_g β (5 * K + 5) := by
  set B : ℝ := max 1 ((2 * C₀) ^ β⁻¹)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := by linarith
  have hBβ : 2 * C₀ ≤ B ^ β := by
    calc 2 * C₀ = ((2 * C₀) ^ β⁻¹) ^ β := (Real.rpow_inv_rpow (by positivity) hβ0.ne').symm
      _ ≤ B ^ β := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hβ0.le
  refine ⟨(5 * B + 11) ^ (-β), by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith), fun h hh => ?_⟩
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set x : ℝ := (h : ℝ) ^ β⁻¹
  have hx1 : 1 ≤ x := Real.one_le_rpow hh' (inv_nonneg.2 hβ0.le)
  have hxβ : x ^ β = h := Real.rpow_inv_rpow (by positivity) hβ0.ne'
  refine ⟨⌈B * x⌉₊, ?_, ?_⟩
  · have hK : B * x ≤ (⌈B * x⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
    have h1 : fvd_W_g β ⌈B * x⌉₊ ≤ (B * x) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hK (by linarith)
    rw [Real.rpow_neg (by positivity), Real.mul_rpow hB0.le (by positivity), hxβ] at h1
    have h2 : C₀ * h * fvd_W_g β ⌈B * x⌉₊ ≤ C₀ * h * (B ^ β * h)⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    rw [mul_inv, ← mul_assoc]
    have hBp : 0 < B ^ β := by positivity
    rw [show C₀ * h * (B ^ β)⁻¹ * (h : ℝ)⁻¹ = C₀ / B ^ β by field_simp]
    rw [div_le_iff₀ hBp]; linarith
  · have hc : (⌈B * x⌉₊ : ℝ) < B * x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hK : ((5 * ⌈B * x⌉₊ + 5 : ℕ) : ℝ) + 1 ≤ (5 * B + 11) * x := by
      push_cast; nlinarith
    have h1 : ((5 * B + 11) * x) ^ (-β) ≤ fvd_W_g β (5 * ⌈B * x⌉₊ + 5) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hK (by linarith)
    refine le_trans (le_of_eq ?_) h1
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity) (x := x), hxβ,
      div_eq_mul_inv]

/-- Lower half of eq. `rw-race`: `P[J_h^H < J_c^C] ≥ c₁ min(1, c/h)`. -/
theorem fvd_W_race_lower (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ h c : ℕ, 1 ≤ h → 1 ≤ c →
      c₁ * min 1 ((c : ℝ) / h) ≤
        (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c}).toReal := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hsb⟩ := fvd_W_survival_bound p hp0 hp hT
  obtain ⟨hβ0, hβ1⟩ := fvd_W_beta_bounds hp0 hp
  obtain ⟨A, hA0, hA1, hK⟩ := fvd_W_K_choice (β := fvd_beta p) hβ0 hC₀
  refine ⟨3 / 8 * (c₀ * A), by positivity, fun h c hh hc => ?_⟩
  obtain ⟨K, hK1, hK2⟩ := hK h hh
  set M := 5 * K + 5
  -- the two factors
  have hy : (1 : ℝ) / 2 ≤ ((fvd_W_Pw p) (fvd_W_surv h K)ᶜ).toReal := by
    rw [prob_compl_eq_one_sub (fvd_W_measurableSet_surv h K), ENNReal.toReal_sub_of_le
      prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have := (hsb h K hh).2
    linarith
  have hb : (3 : ℝ) / 4 ≤ (fvd_W_Pb {b | fvd_W_N b K ≤ M}).toReal := by
    have hl := fvd_W_N_large K K M le_rfl (by omega)
    have hset : {b | fvd_W_N b K ≤ M} = {b | M < fvd_W_N b K}ᶜ := by
      ext b; simp
    have hms : MeasurableSet {b : ℕ → Bool | M < fvd_W_N b K} :=
      measurableSet_lt measurable_const (fvd_W_measurable_N K)
    rw [hset, prob_compl_eq_one_sub hms, ENNReal.toReal_sub_of_le prob_le_one
      ENNReal.one_ne_top, ENNReal.toReal_one]
    have h4 : ((K : ℝ) + (M : ℝ)) / ((M : ℝ) - K) ^ 2 ≤ 1 / 4 := by
      have hM : (M : ℝ) = 5 * K + 5 := by simp [M]
      have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
      rw [hM, div_le_iff₀ (by nlinarith)]
      nlinarith
    linarith
  have hz : c₀ * A * min 1 ((c : ℝ) / h) ≤ ((fvd_W_Pw p) (fvd_W_surv c M)).toReal := by
    refine le_trans ?_ (hsb c M hc).1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc₀.le
    have hcg : A * ((c : ℝ) / h) ≤ c * fvd_W_g (fvd_beta p) M := by
      have : A * ((c : ℝ) / h) = c * (A / h) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hK2 (by positivity)
    rcases le_total ((c : ℝ) / h) 1 with h1 | h1
    · rw [min_eq_right h1]; exact le_min (by nlinarith) hcg
    · rw [min_eq_left h1, mul_one]
      refine le_min hA1 (le_trans ?_ hcg)
      nlinarith
  -- the integral
  set E : Set ((ℕ → Bool) × (ℕ → ℤ)) := {b | fvd_W_N b K ≤ M} ×ˢ (fvd_W_surv h K)ᶜ
  have hE : MeasurableSet E :=
    (measurableSet_le (fvd_W_measurable_N K) measurable_const).prod
      (fvd_W_measurableSet_surv h K).compl
  have hint : E.indicator (fun _ => (fvd_W_Pw p) (fvd_W_surv c M)) ≤ᵐ[fvd_W_Pc p]
      fun x => (fvd_W_Pw p) {z | x.2 ∈ fvd_W_hitE h ∧ z ∈ fvd_W_surv c (fvd_W_clock h x)} := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst).ae fvd_W_Pb_ae_pos] with x hxb
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hhit, hle⟩ := fvd_W_hit_le_iff.2 hx2
      refine measure_mono fun z hz => ⟨hhit, fvd_W_surv_anti ?_ hz⟩
      exact (fvd_W_N_mono hxb hle).trans hx1
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hmain := lintegral_mono_ae hint
  rw [lintegral_indicator_const hE, ← fvd_W_race_lintegral, fvd_W_Pc, Measure.prod_prod] at hmain
  have hfin : Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c} ≠ ⊤ :=
    measure_ne_top _ _
  have := ENNReal.toReal_mono hfin hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
  refine le_trans ?_ this
  have hpos : 0 ≤ c₀ * A * min 1 ((c : ℝ) / h) :=
    mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  calc 3 / 8 * (c₀ * A) * min 1 ((c : ℝ) / h) = (c₀ * A * min 1 ((c : ℝ) / h)) * (3 / 4 * (1 / 2))
        := by ring
    _ ≤ ((fvd_W_Pw p) (fvd_W_surv c M)).toReal *
        ((fvd_W_Pb {b | fvd_W_N b K ≤ M}).toReal * ((fvd_W_Pw p) (fvd_W_surv h K)ᶜ).toReal) :=
        mul_le_mul hz (mul_le_mul hb hy (by norm_num) ENNReal.toReal_nonneg) (by norm_num)
          ENNReal.toReal_nonneg

/-- **eq. `rw-race`** in the abstract atom model: `P[J_h^H < J_c^C] ≍ min(1, c/h)`. -/
theorem fvd_W_race (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ h c : ℕ, 1 ≤ h → 1 ≤ c →
      c₁ * min 1 ((c : ℝ) / h) ≤
          (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c}).toReal ∧
        (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c}).toReal ≤
          C₁ * min 1 ((c : ℝ) / h) := by
  obtain ⟨c₁, hc₁, hl⟩ := fvd_W_race_lower p hp0 hp hT
  obtain ⟨C₁, hC₁, hu⟩ := fvd_W_race_upper p hp0 hp hT
  exact ⟨c₁, C₁, hc₁, hC₁, fun h c hh hc => ⟨hl h c hh hc, hu h c hh hc⟩⟩

end FV
