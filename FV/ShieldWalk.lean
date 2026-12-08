import FV.ShieldWalkSmall
import FV.ShieldWalkHarris

/-!
# FV §5: the random clock — eqs. `rw-race` and `rw-gap` in the abstract atom model

Main results (atom space `ℕ → Bool × ℤ`, `P = infinitePi (fvd_atomLaw p)`):
* `fvd_W_race` (eq. `rw-race`, proved in `FV/ShieldWalkW1.lean`):
  `P[J_h^H < J_c^C] ≍ min(1, c/h)`;
* `fvd_W_gap` (eq. `rw-gap`): `P[J_h^H < J_c^C, O_h < δh] ≤ ε P[J_h^H < J_c^C]`, `h ≥ h₀`.

File order: ShieldWalkBase → ShieldWalkAnalytic, ShieldWalkCoin, ShieldWalkThin, ShieldWalkRace,
ShieldWalkHarris → ShieldWalkSurv (needs Analytic) → ShieldWalkW1 → ShieldWalkSmall → ShieldWalk.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FV

/-! ## Measurability of the atom-level gap -/

lemma fvd_W_measurable_hitH (h : ℕ) : Measurable (fun a : ℕ → Bool × ℤ => fvd_hitH a h) := by
  unfold fvd_hitH
  classical
  exact fvd_W_measurable_find (fun a n => fvd_SH a n = -(h : ℤ))
    (fun n => measurableSet_eq_fun (fvd_W_measurable_Swalk true n) measurable_const)

lemma fvd_W_measurable_gapO (h : ℕ) : Measurable (fun a : ℕ → Bool × ℤ => fvd_gapO a h) := by
  have hG : ∀ n : ℕ, Measurable (fun a : ℕ → Bool × ℤ => fvd_SC a n -
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fvd_SC a)) := by
    intro n
    have hinf : Measurable (fun a : ℕ → Bool × ℤ =>
        (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fvd_SC a)) := by
      have : (fun a : ℕ → Bool × ℤ => (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
          (fvd_SC a)) = (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
            (fun k a => fvd_SC a k) := by
        ext a; rw [Finset.inf'_apply]
      rw [this]
      refine Finset.inf'_induction _ _ (fun f hf g hg => ?_)
        (fun k _ => fvd_W_measurable_Swalk false k)
      exact (measurable_of_countable (fun q : ℤ × ℤ => q.1 ⊓ q.2)).comp (hf.prodMk hg)
    exact (measurable_of_countable (fun q : ℤ × ℤ => q.1 - q.2)).comp
      ((fvd_W_measurable_Swalk false n).prodMk hinf)
  have h2 : Measurable (fun a : ℕ → Bool × ℤ => (a, fvd_hitH a h)) :=
    measurable_id.prodMk (fvd_W_measurable_hitH h)
  exact (measurable_from_prod_countable_left (f := fun q : (ℕ → Bool × ℤ) × ℕ =>
    fvd_SC q.1 q.2 - (Finset.range (q.2 + 1)).inf' Finset.nonempty_range_add_one (fvd_SC q.1))
    (fun n => hG n)).comp h2

/-! ## A general conditioning formula -/

lemma fvd_W_P3_ae_good' (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) (h : ℕ) :
    ∀ᵐ ω ∂(fvd_W_P3 p), (∀ k, ∃ n, k ≤ fvd_W_cT ω.1.1 n) ∧ ω.1.2 ∈ fvd_W_good ∧
      ω.1.2 ∈ fvd_W_hitE h := by
  have h3 : ∀ᵐ ω ∂(fvd_W_P3 p), ω.1.2 ∈ fvd_W_hitE h :=
    (Measure.quasiMeasurePreserving_fst).ae
      ((Measure.quasiMeasurePreserving_snd).ae (fvd_W_hit_ae p hp0 hp hT h))
  filter_upwards [fvd_W_P3_ae_good p, h3] with ω h1 h2 using ⟨h1.1, h1.2, h2⟩

/-- If, on typical configurations, an atom event is `{S^C-path ∈ S(N_h)}`, then its probability
is `E[P_w(S(N_h))]` (independence of the clock and `S^C`). -/
lemma fvd_W_P_gen (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) (h : ℕ)
    (S : ℕ → Set (ℕ → ℤ)) (hS : ∀ n, MeasurableSet (S n)) (A : Set (ℕ → Bool × ℤ))
    (hA : MeasurableSet A)
    (hiff : ∀ b y z, (∀ k, ∃ n, k ≤ fvd_W_cT b n) → y ∈ fvd_W_good → y ∈ fvd_W_hitE h →
      (fvd_W_Phi ((b, y), z) ∈ A ↔ z ∈ S (fvd_W_N b (fvd_W_hit y h)))) :
    Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) A =
      ∫⁻ x, (fvd_W_Pw p) (S (fvd_W_clock h x)) ∂(fvd_W_Pc p) := by
  rw [fvd_W_P_eq p hA]
  set R : Set (((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ)) := {ω | ω.2 ∈ S (fvd_W_clock h ω.1)}
  have hR : MeasurableSet R := by
    have : R = ⋃ n : ℕ, ((fvd_W_clock h ⁻¹' {n}) ×ˢ S n) := by
      ext ω
      simp only [R, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h1 => ⟨_, rfl, h1⟩, fun ⟨n, h1, h2⟩ => h1 ▸ h2⟩
    rw [this]
    exact MeasurableSet.iUnion fun n =>
      (fvd_W_measurable_clock h (measurableSet_singleton n)).prod (hS n)
  have hae : fvd_W_Phi ⁻¹' A =ᵐ[fvd_W_P3 p] R := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [fvd_W_P3_ae_good' p hp0 hp hT h] with ω ⟨hb, hy, hhit⟩
    obtain ⟨⟨b, y⟩, z⟩ := ω
    exact hiff b y z hb hy hhit
  rw [measure_congr hae, fvd_W_P3, Measure.prod_apply hR]
  rfl

/-! ## The clock is `≲ h^{1/β}` with probability `≥ 3/8` (eq. `rw-clock-upper`) -/

/-- eq. `rw-clock-upper` in the form used: `P[N_m ≤ M] ≥ 3/8` with `(M+1)^{-β} ≥ A/m`. -/
theorem fvd_W_clock_upper (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ A : ℝ, 0 < A ∧ A ≤ 1 ∧ ∀ m : ℕ, 1 ≤ m → ∃ M : ℕ,
      A / m ≤ fvd_W_g (fvd_beta p) M ∧ 3 / 8 ≤ ((fvd_W_Pc p) {x | fvd_W_clock m x ≤ M}).toReal := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hsb⟩ := fvd_W_survival_bound p hp0 hp hT
  obtain ⟨hβ0, hβ1⟩ := fvd_W_beta_bounds hp0 hp
  obtain ⟨A, hA0, hA1, hK⟩ := fvd_W_K_choice (β := fvd_beta p) hβ0 hC₀
  refine ⟨A, hA0, hA1, fun m hm => ?_⟩
  obtain ⟨K, hK1, hK2⟩ := hK m hm
  refine ⟨5 * K + 5, hK2, ?_⟩
  set M := 5 * K + 5
  have hy : (1 : ℝ) / 2 ≤ ((fvd_W_Pw p) (fvd_W_surv m K)ᶜ).toReal := by
    rw [prob_compl_eq_one_sub (fvd_W_measurableSet_surv m K), ENNReal.toReal_sub_of_le
      prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have := (hsb m K hm).2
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
  set E : Set ((ℕ → Bool) × (ℕ → ℤ)) := {b | fvd_W_N b K ≤ M} ×ˢ (fvd_W_surv m K)ᶜ
  have hsub : E ≤ᵐ[fvd_W_Pc p] {x | fvd_W_clock m x ≤ M} := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst).ae fvd_W_Pb_ae_pos] with x hxb hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨-, hle⟩ := fvd_W_hit_le_iff.2 hx2
    exact (fvd_W_N_mono hxb hle).trans hx1
  have hmono := measure_mono_ae hsub
  rw [fvd_W_Pc, Measure.prod_prod] at hmono
  have := ENNReal.toReal_mono (measure_ne_top _ _) hmono
  rw [ENNReal.toReal_mul] at this
  refine le_trans ?_ this
  calc (3 : ℝ) / 8 = 3 / 4 * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul hb hy (by norm_num) ENNReal.toReal_nonneg

lemma fvd_W_g_strictAnti {β : ℝ} (hβ : 0 < β) {m n : ℕ} (h : m < n) :
    fvd_W_g β n < fvd_W_g β m := by
  unfold fvd_W_g
  exact Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 1)
    (by linarith)

/-! ## eq. `rw-gap` -/

lemma fvd_W_measurable_cast {α : Type*} [MeasurableSpace α] {f : α → ℤ} (hf : Measurable f) :
    Measurable (fun a => (f a : ℝ)) :=
  (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hf

/-- The real inequality `min(C₀cε₁/h, ε₁) ≤ ε₁ max(1,C₀) min(1, c/h)`. -/
lemma fvd_W_min_aux {C₀ ε₁ c h : ℝ} (hε : 0 ≤ ε₁) (hc : 0 ≤ c) (hh : 0 < h) :
    min (C₀ * c * (ε₁ / h)) ε₁ ≤ ε₁ * max 1 C₀ * min 1 (c / h) := by
  rcases le_total (c / h) 1 with h1 | h1
  · rw [min_eq_right h1]
    have e : C₀ * c * (ε₁ / h) = C₀ * ε₁ * (c / h) := by ring
    refine (min_le_left _ _).trans (e.le.trans ?_)
    have : 0 ≤ c / h := by positivity
    have : C₀ * ε₁ ≤ ε₁ * max 1 C₀ := by nlinarith [le_max_right 1 C₀]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [min_eq_left h1, mul_one]
    refine (min_le_right _ _).trans ?_
    nlinarith [le_max_left 1 C₀]

/-- **eq. `rw-gap`** in the abstract atom model (cross-multiplied): for every `ε > 0` there
are `δ > 0` and `h₀` with `P[J_h^H < J_c^C, O_h < δh] ≤ ε P[J_h^H < J_c^C]` for `h ≥ h₀`,
`c ≥ 1`. The unconditioned gap estimate `hUG` (eq. `rw-unconditioned-gap`) is a premise. -/
theorem fvd_W_gap (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail)
    (hH : FV.Imported.HarrisProduct)
    (hUG : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p)
        {a | (fvd_gapO a m : ℝ) ≤ δ * m}).toReal ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ h₀ : ℕ, ∀ h c : ℕ, h₀ ≤ h → 1 ≤ c →
      (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p)
          {a | fvd_race a h c ∧ (fvd_gapO a h : ℝ) < δ * h}).toReal ≤
        ε * (Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p) {a | fvd_race a h c}).toReal := by
  intro ε hε
  obtain ⟨c₁, hc₁, hlow⟩ := fvd_W_race_lower p hp0 hp hT
  obtain ⟨c₀, C₀, hc₀, hC₀, hsb⟩ := fvd_W_survival_bound p hp0 hp hT
  obtain ⟨hβ0, hβ1⟩ := fvd_W_beta_bounds hp0 hp
  set K0 : ℝ := max 1 C₀
  have hK0 : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε₁ : ℝ := ε * c₁ / (2 * K0)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨L, hL1, h₁, hsc⟩ := fvd_W_small_clock p hp0 hp hT ε₁ hε₁
  obtain ⟨A, hA0, hA1, hcu⟩ := fvd_W_clock_upper p hp0 hp hT
  obtain ⟨δ', hδ', m₀, hug⟩ := hUG (3 * ε / 16) (by positivity)
  have hL0 : 0 < L := by linarith
  refine ⟨δ' * A / (4 * L), by positivity,
    max h₁ (⌈4 * L * ((m₀ : ℝ) + 1) / A⌉₊ + ⌈L⌉₊), fun h c hh hc => ?_⟩
  have hh₁ : h₁ ≤ h := (le_max_left _ _).trans hh
  have hh2 : 4 * L * ((m₀ : ℝ) + 1) / A ≤ h ∧ L ≤ h := by
    have : ⌈4 * L * ((m₀ : ℝ) + 1) / A⌉₊ + ⌈L⌉₊ ≤ h := (le_max_right _ _).trans hh
    have e1 := Nat.le_ceil (4 * L * ((m₀ : ℝ) + 1) / A)
    have e2 := Nat.le_ceil L
    have e3 : ((⌈4 * L * ((m₀ : ℝ) + 1) / A⌉₊ + ⌈L⌉₊ : ℕ) : ℝ) ≤ h := by exact_mod_cast this
    rw [Nat.cast_add] at e3
    constructor <;> linarith [(Nat.cast_nonneg ⌈L⌉₊ : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg ⌈4 * L * ((m₀ : ℝ) + 1) / A⌉₊ : (0 : ℝ) ≤ _)]
  obtain ⟨hhA, hhL⟩ := hh2
  have hhpos : (0 : ℝ) < h := by linarith
  -- the comparison level `m`
  set m := ⌊A * h / (2 * L)⌋₊
  have hq : (m₀ : ℝ) + 1 ≤ A * h / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ hA0] at hhA; linarith
  have hmlow : A * h / (4 * L) ≤ m := by
    have hfl : A * h / (2 * L) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have e : A * h / (2 * L) = 2 * (A * h / (4 * L)) := by field_simp; ring
    have : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
    linarith
  have hmup : (m : ℝ) ≤ A * h / (2 * L) := Nat.floor_le (by positivity)
  have hm₀ : m₀ ≤ m := by
    have : (m₀ : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith [(m₀.cast_nonneg : (0 : ℝ) ≤ m₀)]
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by linarith
  obtain ⟨n₀, hn1, hn2⟩ := fvd_W_n0_exists hβ0 hβ1 hL1 h hhL
  obtain ⟨M, hM1, hM2⟩ := hcu m hm1
  have hMn : M ≤ n₀ := by
    by_contra hcon
    have hlt := fvd_W_g_strictAnti hβ0 (lt_of_not_ge hcon)
    have e1 : fvd_W_g (fvd_beta p) n₀ ≤ 2 * L / h := by
      rw [le_div_iff₀ hhpos]; linarith
    have e2 : 2 * L / h ≤ A / m := by
      rw [div_le_div_iff₀ hhpos hmpos]
      rw [le_div_iff₀ (by positivity)] at hmup
      linarith
    linarith
  set x : ℝ := δ' * A / (4 * L) * h
  have hx : x ≤ δ' * m := by
    have : x = δ' * (A * h / (4 * L)) := by simp only [x]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hmlow hδ'.le
  -- representations
  set P := Measure.infinitePi (fun _ : ℕ => fvd_atomLaw p)
  have hrace : P {a | fvd_race a h c} =
      ∫⁻ y, (fvd_W_Pw p) (fvd_W_surv c (fvd_W_clock h y)) ∂(fvd_W_Pc p) := by
    refine fvd_W_P_gen p hp0 hp hT h (fun n => fvd_W_surv c n)
      (fun n => fvd_W_measurableSet_surv c n) _ (fvd_W_measurableSet_race h c) ?_
    intro b y z hb hy hhit
    show fvd_race _ h c ↔ _
    rw [fvd_W_race_iff hb hy]
    exact ⟨fun h' => h'.2, fun h' => ⟨hhit, h'⟩⟩
  have hgapr : P {a | fvd_race a h c ∧ (fvd_gapO a h : ℝ) < x} =
      ∫⁻ y, (fvd_W_Pw p) (fvd_W_surv c (fvd_W_clock h y) ∩
        {z | (fvd_W_D z (fvd_W_clock h y) : ℝ) < x}) ∂(fvd_W_Pc p) := by
    refine fvd_W_P_gen p hp0 hp hT h (fun n => fvd_W_surv c n ∩ {z | (fvd_W_D z n : ℝ) < x})
      (fun n => (fvd_W_measurableSet_surv c n).inter (measurableSet_lt
        (fvd_W_measurable_cast (fvd_W_measurable_D n)) measurable_const)) _
      ((fvd_W_measurableSet_race h c).inter (measurableSet_lt
        (fvd_W_measurable_cast (fvd_W_measurable_gapO h)) measurable_const)) ?_
    intro b y z hb hy hhit
    show fvd_race _ h c ∧ _ ↔ _
    rw [fvd_W_race_iff hb hy, fvd_W_gapO_eq hb hy h hhit]
    exact ⟨fun h' => ⟨h'.1.2, h'.2⟩, fun h' => ⟨⟨hhit, h'.1⟩, h'.2⟩⟩
  have hugr : P {a | (fvd_gapO a m : ℝ) ≤ δ' * m} =
      ∫⁻ y, (fvd_W_Pw p) {z | (fvd_W_D z (fvd_W_clock m y) : ℝ) ≤ δ' * m} ∂(fvd_W_Pc p) := by
    refine fvd_W_P_gen p hp0 hp hT m (fun n => {z | (fvd_W_D z n : ℝ) ≤ δ' * m})
      (fun n => measurableSet_le (fvd_W_measurable_cast (fvd_W_measurable_D n))
        measurable_const) _
      (measurableSet_le (fvd_W_measurable_cast (fvd_W_measurable_gapO m)) measurable_const) ?_
    intro b y z hb hy hhit
    show (fvd_gapO _ m : ℝ) ≤ _ ↔ _
    rw [fvd_W_gapO_eq hb hy m hhit]
    rfl
  -- the clock-compare bound on `F_{n₀}(x)` (eq. `rw-clock-compare`)
  set F := (fvd_W_Pw p) {z | (fvd_W_D z n₀ : ℝ) < x}
  have hFle : F.toReal ≤ ε / 2 := by
    have hmeas1 : MeasurableSet {y : (ℕ → Bool) × (ℕ → ℤ) | fvd_W_clock m y ≤ M} :=
      measurableSet_le (fvd_W_measurable_clock m) measurable_const
    have hpt : {y : (ℕ → Bool) × (ℕ → ℤ) | fvd_W_clock m y ≤ M}.indicator (fun _ => F) ≤
        fun y => (fvd_W_Pw p) {z | (fvd_W_D z (fvd_W_clock m y) : ℝ) ≤ δ' * m} := by
      intro y
      by_cases hy : fvd_W_clock m y ≤ M
      · rw [Set.indicator_of_mem hy]
        refine (fvd_W_F_anti p (hy.trans hMn) x).trans (measure_mono fun z hz => ?_)
        exact le_trans (le_of_lt hz) hx
      · rw [Set.indicator_of_notMem hy]; exact bot_le
    have h1 := lintegral_mono (μ := fvd_W_Pc p) hpt
    rw [lintegral_indicator_const hmeas1, ← hugr] at h1
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul] at h2
    have h3 := hug m hm₀
    have h4 : F.toReal * (3 / 8) ≤ 3 * ε / 16 :=
      le_trans (mul_le_mul_of_nonneg_left hM2 ENNReal.toReal_nonneg) (h2.trans h3)
    linarith
  -- splitting according to `N_h < n₀`
  set G : Set ((ℕ → Bool) × (ℕ → ℤ)) := {y | fvd_W_clock h y < n₀}
  have hG : MeasurableSet G := measurableSet_lt (fvd_W_measurable_clock h) measurable_const
  have hf : Measurable (fun y : (ℕ → Bool) × (ℕ → ℤ) =>
      (fvd_W_Pw p) (fvd_W_surv c (fvd_W_clock h y))) :=
    (measurable_from_nat (f := fun n => (fvd_W_Pw p) (fvd_W_surv c n))).comp
      (fvd_W_measurable_clock h)
  set T1 := ∫⁻ y, G.indicator (fun y => (fvd_W_Pw p) (fvd_W_surv c (fvd_W_clock h y))) y
    ∂(fvd_W_Pc p)
  have hsplit : P {a | fvd_race a h c ∧ (fvd_gapO a h : ℝ) < x} ≤ T1 + P {a | fvd_race a h c} * F := by
    rw [hgapr, hrace, ← lintegral_mul_const _ hf, ← lintegral_add_left (hf.indicator hG)]
    refine lintegral_mono fun y => ?_
    by_cases hy : fvd_W_clock h y < n₀
    · rw [Set.indicator_of_mem (show y ∈ G from hy)]
      exact (measure_mono Set.inter_subset_left).trans le_self_add
    · rw [Set.indicator_of_notMem (show y ∉ G from hy), zero_add]
      refine (fvd_W_harris p hH c _ x).trans ?_
      gcongr
      exact fvd_W_F_anti p (le_of_not_gt hy) x
  -- bounds on `T1` (eqs. `rw-small-negative`, `rw-small-clock`)
  obtain ⟨hsc1, hsc2⟩ := hsc h n₀ hh₁ hn1 hn2
  have hT1a : T1 ≤ ENNReal.ofReal (C₀ * c) * ENNReal.ofReal (ε₁ / h) := by
    refine le_trans ?_ (mul_le_mul_right hsc1 _)
    have hgm : Measurable (G.indicator
        (fun y => ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_clock h y)))) :=
      ((measurable_from_nat (f := fun n =>
        ENNReal.ofReal (fvd_W_g (fvd_beta p) n))).comp (fvd_W_measurable_clock h)).indicator hG
    rw [← lintegral_const_mul _ hgm]
    refine lintegral_mono fun y => ?_
    by_cases hy : fvd_W_clock h y < n₀
    · rw [Set.indicator_of_mem (show y ∈ G from hy), Set.indicator_of_mem (show y ∈ G from hy),
        ← ENNReal.ofReal_mul (by positivity)]
      exact fvd_W_toReal_le_ofReal (hsb c _ hc).2
    · rw [Set.indicator_of_notMem (show y ∉ G from hy),
        Set.indicator_of_notMem (show y ∉ G from hy), mul_zero]
  have hT1b : T1 ≤ (fvd_W_Pc p) G := by
    rw [← lintegral_indicator_one hG]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ G
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; exact prob_le_one
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hT1fin : T1 ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) hT1b
  have hT1r : T1.toReal ≤ ε / 2 * (P {a | fvd_race a h c}).toReal := by
    have ea : T1.toReal ≤ C₀ * c * (ε₁ / h) := by
      rw [← ENNReal.ofReal_mul (by positivity)] at hT1a
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hT1a
    have eb : T1.toReal ≤ ε₁ := (ENNReal.toReal_mono (measure_ne_top _ _) hT1b).trans hsc2
    have ec := (le_min ea eb).trans (fvd_W_min_aux hε₁.le (Nat.cast_nonneg c) hhpos)
    have hh1 : 1 ≤ h := by exact_mod_cast (show (1 : ℝ) ≤ h by linarith)
    have ed := hlow h c hh1 hc
    have ee : ε₁ * K0 * min 1 ((c : ℝ) / h) = ε / 2 * (c₁ * min 1 ((c : ℝ) / h)) := by
      simp only [ε₁]; field_simp
    rw [ee] at ec
    exact ec.trans (mul_le_mul_of_nonneg_left ed (by positivity))
  -- conclusion
  have hfin1 : P {a | fvd_race a h c} * F ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hfinal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hT1fin, hfin1⟩) hsplit
  rw [ENNReal.toReal_add hT1fin hfin1, ENNReal.toReal_mul] at hfinal
  have hPr : 0 ≤ (P {a | fvd_race a h c}).toReal := ENNReal.toReal_nonneg
  have : (P {a | fvd_race a h c}).toReal * F.toReal ≤
      (P {a | fvd_race a h c}).toReal * (ε / 2) := mul_le_mul_of_nonneg_left hFle hPr
  show (P {a | fvd_race a h c ∧ (fvd_gapO a h : ℝ) < x}).toReal ≤ _
  linarith

end FV
