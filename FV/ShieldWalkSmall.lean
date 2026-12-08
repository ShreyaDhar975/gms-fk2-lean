import FV.ShieldWalkW1

/-! # FV §5: the small-clock estimates (eqs. `rw-small-negative`, `rw-small-clock`) -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace FV

/-! ## Elementary facts about `g` -/

lemma fvd_W_S_g_scale {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {c : ℝ} (hc : 1 ≤ c) {a b : ℕ}
    (hab : (b : ℝ) + 1 ≤ c * ((a : ℝ) + 1)) : fvd_W_g β a ≤ c * fvd_W_g β b := by
  unfold fvd_W_g
  have ha : (0:ℝ) < (a:ℝ) + 1 := by positivity
  have hc0 : (0:ℝ) < c := by linarith
  have h1 : (c * ((a:ℝ) + 1)) ^ (-β) ≤ ((b:ℝ) + 1) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hab (by linarith)
  rw [Real.mul_rpow hc0.le ha.le] at h1
  have h2 : c ^ (-1:ℝ) ≤ c ^ (-β) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  rw [Real.rpow_neg_one] at h2
  have h3 : 0 ≤ ((a:ℝ) + 1) ^ (-β) := by positivity
  calc ((a:ℝ) + 1) ^ (-β) = c * (c⁻¹ * ((a:ℝ) + 1) ^ (-β)) := by field_simp
    _ ≤ c * (c ^ (-β) * ((a:ℝ) + 1) ^ (-β)) := by gcongr
    _ ≤ c * ((b:ℝ) + 1) ^ (-β) := by gcongr

lemma fvd_W_S_g_small {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k, K ≤ k → fvd_W_g β k ≤ δ := by
  have h1 : Tendsto (fun k : ℕ => ((k:ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_neg_atTop hβ).comp h1
  have h3 := h2.eventually (Iic_mem_nhds hδ)
  obtain ⟨K, hK⟩ := eventually_atTop.1 h3
  exact ⟨K, fun k hk => hK k hk⟩

lemma fvd_W_S_qg_le {β q : ℝ} (hβ : 0 ≤ β) (hq1 : q ≤ 1) (n : ℕ) : q * fvd_W_g β n ≤ 1 := by
  calc q * fvd_W_g β n ≤ 1 * 1 :=
        mul_le_mul hq1 (fvd_W_g_le_one hβ n) (fvd_W_g_pos _ _).le zero_le_one
    _ = 1 := one_mul 1

lemma fvd_W_S_d_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ fvd_W_g β n - fvd_W_g β (n + 1) :=
  sub_nonneg.2 (fvd_W_g_anti hβ (Nat.le_succ n))

/-- Choice of the cutoff `n₀` on the `g`-scale: `L ≤ h g(n₀) ≤ 2L`. -/
lemma fvd_W_n0_exists {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {L : ℝ} (hL : 1 ≤ L) (h : ℕ)
    (hLh : L ≤ h) : ∃ n₀ : ℕ, L ≤ h * fvd_W_g β n₀ ∧ h * fvd_W_g β n₀ ≤ 2 * L := by
  classical
  have hh : (0:ℝ) < h := by linarith
  obtain ⟨K, hK⟩ := fvd_W_S_g_small hβ0 (show 0 < L / (2 * h) by positivity)
  have hex : ∃ n, (h:ℝ) * fvd_W_g β n < L := ⟨K, by
    have := hK K le_rfl
    calc (h:ℝ) * fvd_W_g β K ≤ h * (L / (2 * h)) := by gcongr
      _ = L / 2 := by field_simp
      _ < L := by linarith⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    simp [fvd_W_g] at this
    linarith
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨m, not_lt.1 (Nat.find_min hex (show m < Nat.find hex by omega)), ?_⟩
  have hs := Nat.find_spec hex
  rw [hm] at hs
  have := fvd_W_S_g_scale hβ0.le hβ1 (c := 2) (by norm_num) (a := m) (b := m + 1)
    (by push_cast; linarith)
  calc (h:ℝ) * fvd_W_g β m ≤ h * (2 * fvd_W_g β (m + 1)) := by gcongr
    _ = 2 * (h * fvd_W_g β (m + 1)) := by ring
    _ ≤ 2 * L := by linarith

/-! ## Summation by parts -/

lemma fvd_W_S_pointwise {β : ℝ} (hβ : 0 ≤ β) (n₀ N : ℕ) :
    (if N < n₀ then ENNReal.ofReal (fvd_W_g β N) else 0) ≤
      (if N < n₀ then ENNReal.ofReal (fvd_W_g β n₀) else 0) +
      ∑ n ∈ Finset.range n₀,
        (if N ≤ n then ENNReal.ofReal (fvd_W_g β n - fvd_W_g β (n + 1)) else 0) := by
  induction n₀ with
  | zero => simp
  | succ k ih =>
    have hsplit : ENNReal.ofReal (fvd_W_g β k) = ENNReal.ofReal (fvd_W_g β (k + 1)) +
        ENNReal.ofReal (fvd_W_g β k - fvd_W_g β (k + 1)) := by
      rw [← ENNReal.ofReal_add (fvd_W_g_pos _ _).le (fvd_W_S_d_nonneg hβ k)]
      ring_nf
    rw [Finset.sum_range_succ]
    rcases lt_trichotomy N k with hN | hN | hN
    · have h1 : N < k + 1 := by omega
      simp only [hN, h1, hN.le, ↓reduceIte] at ih ⊢
      calc ENNReal.ofReal (fvd_W_g β N) ≤ _ := ih
        _ = _ := by rw [hsplit]; ring
    · subst hN
      have h1 : N < N + 1 := by omega
      simp only [h1, le_refl, ↓reduceIte]
      rw [hsplit]
      gcongr
      exact le_add_self
    · have h1 : ¬ N < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      exact bot_le

lemma fvd_W_S_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℕ}
    (hf : Measurable f) {β : ℝ} (hβ : 0 ≤ β) (n₀ : ℕ) :
    ∫⁻ x, {x | f x < n₀}.indicator (fun x => ENNReal.ofReal (fvd_W_g β (f x))) x ∂μ ≤
      ENNReal.ofReal (fvd_W_g β n₀) * μ {x | f x < n₀} +
      ∑ n ∈ Finset.range n₀,
        ENNReal.ofReal (fvd_W_g β n - fvd_W_g β (n + 1)) * μ {x | f x ≤ n} := by
  have hA : MeasurableSet {x | f x < n₀} := hf measurableSet_Iio
  have hB : ∀ n : ℕ, MeasurableSet {x | f x ≤ n} := fun n => hf measurableSet_Iic
  calc _ ≤ ∫⁻ x, ({x | f x < n₀}.indicator (fun _ => ENNReal.ofReal (fvd_W_g β n₀)) x +
        ∑ n ∈ Finset.range n₀, {x | f x ≤ n}.indicator
          (fun _ => ENNReal.ofReal (fvd_W_g β n - fvd_W_g β (n + 1))) x) ∂μ := by
        refine lintegral_mono fun x => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        exact fvd_W_S_pointwise hβ n₀ (f x)
    _ = _ := by
        rw [lintegral_add_left (measurable_const.indicator hA),
          lintegral_finsetSum _ (fun n _ => measurable_const.indicator (hB n)),
          lintegral_indicator_const hA]
        congr 1
        exact Finset.sum_congr rfl fun n _ => lintegral_indicator_const (hB n) _

/-! ## The tail of the clock -/

/-- The bound on `P[N_h ≤ n]`. -/
def fvd_W_S_bd (β q C₂ : ℝ) (h n : ℕ) : ℝ :=
  (1 - q * fvd_W_g β n) ^ h + C₂ / ((h:ℝ) + 1) ^ 2 + if h / 3 ≤ n then 3 / (h:ℝ) else 0

lemma fvd_W_S_bd_nonneg {β q C₂ : ℝ} (hβ : 0 ≤ β) (hq1 : q ≤ 1) (hC₂ : 0 ≤ C₂) (h n : ℕ) :
    0 ≤ fvd_W_S_bd β q C₂ h n := by
  unfold fvd_W_S_bd
  have := fvd_W_S_qg_le hβ hq1 n
  have h1 : 0 ≤ (1 - q * fvd_W_g β n) ^ h := pow_nonneg (by linarith) _
  have h2 : 0 ≤ C₂ / ((h:ℝ) + 1) ^ 2 := by positivity
  have h3 : 0 ≤ (if h / 3 ≤ n then 3 / (h:ℝ) else 0) := by split_ifs <;> positivity
  linarith

lemma fvd_W_S_tail (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ q C₂ : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 ≤ C₂ ∧ ∀ h n : ℕ, 1 ≤ h →
      fvd_W_Pc p {x | fvd_W_clock h x ≤ n} ≤
        ENNReal.ofReal (fvd_W_S_bd (fvd_beta p) q C₂ h n) := by
  obtain ⟨q₀, hq0, hq1, hpow⟩ := fvd_W_hit_le_pow p hp0 hp hT
  obtain ⟨C₂, hC₂, hsmall⟩ := fvd_W_N_small2
  obtain ⟨hβ0, hβ1⟩ := fvd_W_beta_bounds hp0 hp
  refine ⟨q₀ / 3, C₂, by positivity, by linarith, hC₂.le, fun h n hh => ?_⟩
  have hae : ∀ᵐ x ∂(fvd_W_Pb.prod (fvd_W_Pw p)), (∀ k, ∃ n, k ≤ fvd_W_cT x.1 n) ∧
      x.2 ∈ fvd_W_good ∧ ∃ n, fvd_W_Z x.2 n ≤ -(h : ℤ) := by
    have h1 : ∀ᵐ x ∂(fvd_W_Pb.prod (fvd_W_Pw p)), (∀ k, ∃ n, k ≤ fvd_W_cT x.1 n) :=
      (Measure.quasiMeasurePreserving_fst).ae fvd_W_Pb_ae_pos
    have h2 : ∀ᵐ x ∂(fvd_W_Pb.prod (fvd_W_Pw p)), x.2 ∈ fvd_W_good :=
      (Measure.quasiMeasurePreserving_snd).ae (fvd_W_Pw_good p)
    have h3 : ∀ᵐ x ∂(fvd_W_Pb.prod (fvd_W_Pw p)), ∃ n, fvd_W_Z x.2 n ≤ -(h : ℤ) :=
      (Measure.quasiMeasurePreserving_snd).ae (fvd_W_hit_ae p hp0 hp hT h)
    filter_upwards [h1, h2, h3] with x a b c using ⟨a, b, c⟩
  have hbd0 := fvd_W_S_bd_nonneg (C₂ := C₂) hβ0.le (show q₀ / 3 ≤ 1 by linarith) hC₂.le h n
  have hE : 0 ≤ (1 - q₀ / 3 * fvd_W_g (fvd_beta p) n) ^ h :=
    pow_nonneg (by linarith [fvd_W_S_qg_le hβ0.le (show q₀ / 3 ≤ 1 by linarith) n]) _
  have hc : 0 ≤ C₂ / ((h:ℝ) + 1) ^ 2 := by positivity
  have hhpos : (0:ℝ) < h := by exact_mod_cast hh
  rw [fvd_W_Pc]
  by_cases h3n : 3 * n ≤ h
  · have hsub : {x | fvd_W_clock h x ≤ n} ≤ᵐ[fvd_W_Pb.prod (fvd_W_Pw p)]
        ({b | fvd_W_N b h ≤ n} ×ˢ (univ : Set (ℕ → ℤ))) := by
      refine hae.mono fun x ⟨hb, hg, hx⟩ (hxs : x ∈ {x | fvd_W_clock h x ≤ n}) => ?_
      refine ⟨?_, trivial⟩
      exact (fvd_W_N_mono hb (fvd_W_hit_spec hg hx).1).trans hxs
    calc _ ≤ _ := measure_mono_ae hsub
      _ = fvd_W_Pb {b | fvd_W_N b h ≤ n} := by rw [Measure.prod_prod, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (C₂ / ((h:ℝ) + 1) ^ 2) := fvd_W_toReal_le_ofReal (hsmall h n h3n)
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold fvd_W_S_bd
        have h3 : 0 ≤ (if h / 3 ≤ n then 3 / (h:ℝ) else 0) := by split_ifs <;> positivity
        linarith
  · have hn : 1 ≤ n := by omega
    have hsub : {x | fvd_W_clock h x ≤ n} ≤ᵐ[fvd_W_Pb.prod (fvd_W_Pw p)]
        (((univ : Set (ℕ → Bool)) ×ˢ (fvd_W_surv h (3 * n))ᶜ) ∪
          ({b | fvd_W_N b (3 * n) ≤ n} ×ˢ (univ : Set (ℕ → ℤ)))) := by
      refine hae.mono fun x ⟨hb, _, hx⟩ (hxs : x ∈ {x | fvd_W_clock h x ≤ n}) => ?_
      by_cases hs : x.2 ∈ fvd_W_surv h (3 * n)
      · right
        refine ⟨?_, trivial⟩
        have : 3 * n < fvd_W_hit x.2 h := by
          by_contra hcon
          exact (fvd_W_hit_le_iff.1 ⟨hx, not_lt.1 hcon⟩) hs
        exact (fvd_W_N_mono hb this.le).trans hxs
      · left
        exact ⟨trivial, hs⟩
    have hP1 : fvd_W_Pw p (fvd_W_surv h (3 * n))ᶜ ≤
        ENNReal.ofReal ((1 - q₀ / 3 * fvd_W_g (fvd_beta p) n) ^ h) := by
      refine fvd_W_toReal_le_ofReal ((hpow h (3 * n)).trans ?_)
      have hsc := fvd_W_S_g_scale hβ0.le hβ1 (c := 3) (by norm_num) (a := n) (b := 3 * n)
        (by push_cast; linarith)
      refine pow_le_pow_left₀ ?_ ?_ h
      · linarith [fvd_W_S_qg_le hβ0.le hq1 (3 * n)]
      · nlinarith
    have hP2 : fvd_W_Pb {b | fvd_W_N b (3 * n) ≤ n} ≤ ENNReal.ofReal (3 / (h:ℝ)) := by
      refine fvd_W_toReal_le_ofReal ((fvd_W_N_small (3 * n) (3 * n) n le_rfl (by omega)).trans ?_)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have e : (((3 * n : ℕ) : ℝ) + n) / (((3 * n : ℕ) : ℝ) - n) ^ 2 = 1 / n := by
        push_cast; field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) hhpos]
      have : (h:ℝ) < 3 * n := by exact_mod_cast (not_le.1 h3n)
      linarith
    calc _ ≤ _ := measure_mono_ae hsub
      _ ≤ _ := measure_union_le _ _
      _ = fvd_W_Pw p (fvd_W_surv h (3 * n))ᶜ + fvd_W_Pb {b | fvd_W_N b (3 * n) ≤ n} := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
      _ ≤ ENNReal.ofReal ((1 - q₀ / 3 * fvd_W_g (fvd_beta p) n) ^ h) +
          ENNReal.ofReal (3 / (h:ℝ)) := add_le_add hP1 hP2
      _ = ENNReal.ofReal ((1 - q₀ / 3 * fvd_W_g (fvd_beta p) n) ^ h + 3 / (h:ℝ)) :=
        (ENNReal.ofReal_add hE (by positivity)).symm
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold fvd_W_S_bd
        simp only [show h / 3 ≤ n by omega, ↓reduceIte]
        linarith

/-! ## The real estimates -/

lemma fvd_W_S_P1 {β q L : ℝ} (hβ : 0 ≤ β) (hq0 : 0 < q) (hq1 : q ≤ 1) (hL : 0 < L) {h n₀ : ℕ}
    (hLg : L ≤ h * fvd_W_g β n₀) :
    (h:ℝ) * (fvd_W_g β n₀ * (1 - q * fvd_W_g β n₀) ^ h) ≤ 2 / (q ^ 2 * L) := by
  obtain ⟨x, hx⟩ : ∃ x, x = q * fvd_W_g β n₀ := ⟨_, rfl⟩
  have hg0 := fvd_W_g_pos β n₀
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact fvd_W_S_qg_le hβ hq1 n₀
  have key := fvd_W_pow_mul_sq_le_two hx0 hx1 h
  have hy : q * L ≤ h * x := by
    have := mul_le_mul_of_nonneg_left hLg hq0.le
    rw [hx]; linarith
  have hy0 : 0 < (h:ℝ) * x := lt_of_lt_of_le (by positivity) hy
  have h1 : (1 - x) ^ h * (h * x) ≤ 2 / (q * L) := by
    have : (1 - x) ^ h * (h * x) ≤ 2 / (h * x) := by
      rw [le_div_iff₀ hy0]
      calc (1 - x) ^ h * (h * x) * (h * x) = (1 - x) ^ h * ((h:ℝ) * x) ^ 2 := by ring
        _ ≤ 2 := key
    exact this.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hy)
  calc (h:ℝ) * (fvd_W_g β n₀ * (1 - q * fvd_W_g β n₀) ^ h) = ((1 - x) ^ h * (h * x)) / q := by
        rw [hx]; field_simp
    _ ≤ (2 / (q * L)) / q := by gcongr
    _ = 2 / (q ^ 2 * L) := by field_simp

lemma fvd_W_S_P2 {β q L : ℝ} (hβ : 0 ≤ β) (hq0 : 0 < q) (hq1 : q ≤ 1) (hL : 0 < L) {h n₀ : ℕ}
    (hLg : L ≤ h * fvd_W_g β n₀) :
    (h:ℝ) * ∑ n ∈ Finset.range n₀, (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - q * fvd_W_g β n) ^ h
      ≤ 1 / (q ^ 2 * L) := by
  have ht := fvd_W_telescope hβ hq0 hq1 h n₀
  obtain ⟨x, hx⟩ : ∃ x, x = q * fvd_W_g β n₀ := ⟨_, rfl⟩
  have hg0 := fvd_W_g_pos β n₀
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact fvd_W_S_qg_le hβ hq1 n₀
  rw [← hx] at ht
  have h1 : (h:ℝ) * ((1 - x) ^ (h + 1) / (q * ((h:ℝ) + 1))) ≤ (1 - x) ^ h / q := by
    rw [pow_succ]
    have hh1 : (h:ℝ) / ((h:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hE : 0 ≤ (1 - x) ^ h := pow_nonneg (by linarith) _
    calc (h:ℝ) * ((1 - x) ^ h * (1 - x) / (q * ((h:ℝ) + 1))) =
          ((1 - x) ^ h / q) * ((1 - x) * ((h:ℝ) / ((h:ℝ) + 1))) := by field_simp
      _ ≤ ((1 - x) ^ h / q) * 1 :=
          mul_le_mul_of_nonneg_left ((mul_le_mul (by linarith) hh1 (by positivity)
            zero_le_one).trans (le_of_eq (one_mul 1))) (by positivity)
      _ = _ := mul_one _
  have h2 : (1 - x) ^ h ≤ Real.exp (-((h:ℝ) * x)) := fvd_W_one_sub_pow_le_exp hx1 h
  have h3 : Real.exp (-((h:ℝ) * x)) ≤ Real.exp (-(q * L)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hLg hq0.le
    rw [hx]; linarith
  have h4 : Real.exp (-(q * L)) ≤ 1 / (q * L) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (q * L)])
  calc (h:ℝ) * ∑ n ∈ Finset.range n₀,
        (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - q * fvd_W_g β n) ^ h
        ≤ (h:ℝ) * ((1 - x) ^ (h + 1) / (q * ((h:ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ ≤ (1 - x) ^ h / q := h1
    _ ≤ (1 / (q * L)) / q := by gcongr; exact h2.trans (h3.trans h4)
    _ = 1 / (q ^ 2 * L) := by field_simp

lemma fvd_W_S_sum_d {β : ℝ} (n₀ : ℕ) :
    fvd_W_g β n₀ + ∑ n ∈ Finset.range n₀, (fvd_W_g β n - fvd_W_g β (n + 1)) = 1 := by
  rw [Finset.sum_range_sub']
  have : fvd_W_g β 0 = 1 := by simp [fvd_W_g]
  rw [this]; ring

lemma fvd_W_S_P4 {β : ℝ} (a : ℝ) (m n₀ : ℕ) :
    fvd_W_g β n₀ * (if m ≤ n₀ then a else 0) +
      ∑ n ∈ Finset.range n₀, (fvd_W_g β n - fvd_W_g β (n + 1)) * (if m ≤ n then a else 0) =
      if m ≤ n₀ then a * fvd_W_g β m else 0 := by
  induction n₀ with
  | zero =>
    by_cases h0 : m ≤ 0
    · obtain rfl : m = 0 := by omega
      simp; ring
    · simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h1 : m ≤ k
    · have h2 : m ≤ k + 1 := by omega
      simp only [h1, h2, ↓reduceIte] at ih ⊢
      linear_combination ih
    · by_cases h2 : m ≤ k + 1
      · obtain rfl : m = k + 1 := by omega
        simp only [h1, le_refl, ↓reduceIte, mul_zero, zero_add, add_zero] at ih ⊢
        linear_combination ih
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_add, add_zero] at ih ⊢
        exact ih

lemma fvd_W_S_real {β : ℝ} (hβ0 : 0 < β) {q C₂ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hC₂ : 0 ≤ C₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ h₁ : ℕ, 1 ≤ h₁ ∧ ∀ h n₀ : ℕ, h₁ ≤ h → L ≤ h * fvd_W_g β n₀ →
      (h:ℝ) * (fvd_W_g β n₀ * fvd_W_S_bd β q C₂ h n₀ +
        ∑ n ∈ Finset.range n₀, (fvd_W_g β n - fvd_W_g β (n + 1)) * fvd_W_S_bd β q C₂ h n) ≤ ε := by
  obtain ⟨K, hK⟩ := fvd_W_S_g_small hβ0 (show 0 < ε / 9 by positivity)
  refine ⟨max 1 (9 / (q ^ 2 * ε)), le_max_left _ _, max (max 1 (3 * K)) ⌈3 * C₂ / ε⌉₊,
    le_trans (le_max_left _ _) (le_max_left _ _), fun h n₀ hh hLg => ?_⟩
  set L := max 1 (9 / (q ^ 2 * ε)) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hh1 : 1 ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hh
  have hhK : K ≤ h / 3 := by
    have : 3 * K ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hh
    omega
  have hhC : (⌈3 * C₂ / ε⌉₊ : ℝ) ≤ h := by exact_mod_cast le_trans (le_max_right _ _) hh
  have hhpos : (0:ℝ) < h := by exact_mod_cast hh1
  have hh1' : (1:ℝ) ≤ h := by exact_mod_cast hh1
  -- decomposition
  set c : ℝ := C₂ / ((h:ℝ) + 1) ^ 2 with hc
  have hdec : fvd_W_g β n₀ * fvd_W_S_bd β q C₂ h n₀ +
      ∑ n ∈ Finset.range n₀, (fvd_W_g β n - fvd_W_g β (n + 1)) * fvd_W_S_bd β q C₂ h n =
      (fvd_W_g β n₀ * (1 - q * fvd_W_g β n₀) ^ h +
        ∑ n ∈ Finset.range n₀, (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - q * fvd_W_g β n) ^ h) +
      c * (fvd_W_g β n₀ + ∑ n ∈ Finset.range n₀, (fvd_W_g β n - fvd_W_g β (n + 1))) +
      (fvd_W_g β n₀ * (if h / 3 ≤ n₀ then 3 / (h:ℝ) else 0) +
        ∑ n ∈ Finset.range n₀,
          (fvd_W_g β n - fvd_W_g β (n + 1)) * (if h / 3 ≤ n then 3 / (h:ℝ) else 0)) := by
    simp only [fvd_W_S_bd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hc]; ring_nf
  rw [hdec, fvd_W_S_sum_d, fvd_W_S_P4, mul_add, mul_add, mul_add]
  have hP1 := fvd_W_S_P1 hβ0.le hq0 hq1 hL0 hLg
  have hP2 := fvd_W_S_P2 hβ0.le hq0 hq1 hL0 hLg
  have hP3 : (h:ℝ) * (c * 1) ≤ ε / 3 := by
    have e1 : (h:ℝ) * (c * 1) ≤ C₂ / h := by
      rw [hc, mul_one, mul_div_assoc', div_le_div_iff₀ (by positivity) hhpos]
      nlinarith [mul_nonneg hC₂ (by positivity : (0:ℝ) ≤ 2 * h + 1)]
    have e2 : C₂ / h ≤ ε / 3 := by
      rw [div_le_div_iff₀ hhpos (by norm_num)]
      have := (Nat.le_ceil (3 * C₂ / ε)).trans hhC
      rw [div_le_iff₀ hε] at this
      linarith
    linarith
  have hP4 : (h:ℝ) * (if h / 3 ≤ n₀ then 3 / (h:ℝ) * fvd_W_g β (h / 3) else 0) ≤ ε / 3 := by
    split_ifs
    · have := hK (h / 3) hhK
      have e : (h:ℝ) * (3 / (h:ℝ) * fvd_W_g β (h / 3)) = 3 * fvd_W_g β (h / 3) := by
        field_simp
      rw [e]; linarith
    · rw [mul_zero]; positivity
  have hLq : 2 / (q ^ 2 * L) + 1 / (q ^ 2 * L) ≤ ε / 3 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h9 : 9 / (q ^ 2 * ε) ≤ L := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h9
    nlinarith
  linarith

/-! ## Main theorem -/

/-- eqs. `rw-small-negative` and `rw-small-clock`: for `n₀` with `h g(n₀) ≥ L` (i.e.
`n₀ ≲ η h^{1/β}`, `η ≍ L^{-1/β}`), `h E[(N_h+1)^{-β}; N_h < n₀] ≤ ε` and `P[N_h < n₀] ≤ ε`. -/
theorem fvd_W_small_clock (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧ ∃ h₁ : ℕ, ∀ h n₀ : ℕ, h₁ ≤ h →
      L ≤ h * fvd_W_g (fvd_beta p) n₀ → h * fvd_W_g (fvd_beta p) n₀ ≤ 2 * L →
      ∫⁻ x, {x | fvd_W_clock h x < n₀}.indicator
          (fun x => ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_clock h x))) x ∂(fvd_W_Pc p) ≤
        ENNReal.ofReal (ε / h) ∧
      ((fvd_W_Pc p) {x | fvd_W_clock h x < n₀}).toReal ≤ ε := by
  intro ε hε
  obtain ⟨q, C₂, hq0, hq1, hC₂, htail⟩ := fvd_W_S_tail p hp0 hp hT
  obtain ⟨hβ0, hβ1⟩ := fvd_W_beta_bounds hp0 hp
  obtain ⟨L, hL1, h₁, hh₁, hreal⟩ := fvd_W_S_real hβ0 hq0 hq1 hC₂ hε
  refine ⟨L, hL1, h₁, fun h n₀ hh hLg _ => ?_⟩
  have hh1 : 1 ≤ h := hh₁.trans hh
  have hhpos : (0:ℝ) < h := by exact_mod_cast hh1
  have hint := fvd_W_S_lintegral_le (fvd_W_Pc p) (fvd_W_measurable_clock h) hβ0.le n₀
  have hbd := fvd_W_S_bd_nonneg (q := q) (C₂ := C₂) hβ0.le hq1 hC₂ h
  have hd := fvd_W_S_d_nonneg hβ0.le (β := fvd_beta p)
  have hgpos := fvd_W_g_pos (fvd_beta p) n₀
  have hmain : ∫⁻ x, {x | fvd_W_clock h x < n₀}.indicator
      (fun x => ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_clock h x))) x ∂(fvd_W_Pc p) ≤
      ENNReal.ofReal (ε / h) := by
    refine hint.trans ?_
    calc _ ≤ ENNReal.ofReal (fvd_W_g (fvd_beta p) n₀) *
          ENNReal.ofReal (fvd_W_S_bd (fvd_beta p) q C₂ h n₀) +
          ∑ n ∈ Finset.range n₀,
            ENNReal.ofReal (fvd_W_g (fvd_beta p) n - fvd_W_g (fvd_beta p) (n + 1)) *
            ENNReal.ofReal (fvd_W_S_bd (fvd_beta p) q C₂ h n) := by
          gcongr with n hn
          · exact (measure_mono (Set.ofPred_subset_ofPred.2 fun x hx => le_of_lt hx)).trans
              (htail h n₀ hh1)
          · exact htail h n hh1
      _ = ENNReal.ofReal (fvd_W_g (fvd_beta p) n₀ * fvd_W_S_bd (fvd_beta p) q C₂ h n₀ +
          ∑ n ∈ Finset.range n₀, (fvd_W_g (fvd_beta p) n - fvd_W_g (fvd_beta p) (n + 1)) *
            fvd_W_S_bd (fvd_beta p) q C₂ h n) := by
          rw [ENNReal.ofReal_add (mul_nonneg hgpos.le (hbd n₀))
              (Finset.sum_nonneg fun n _ => mul_nonneg (hd n) (hbd n)),
            ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (hd n) (hbd n)),
            ENNReal.ofReal_mul hgpos.le]
          congr 1
          exact Finset.sum_congr rfl fun n _ => (ENNReal.ofReal_mul (hd n)).symm
      _ ≤ ENNReal.ofReal (ε / h) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hhpos]
          have := hreal h n₀ hh hLg
          linarith
  refine ⟨hmain, ?_⟩
  have hA : MeasurableSet {x | fvd_W_clock h x < n₀} :=
    fvd_W_measurable_clock h measurableSet_Iio
  have hlow : ENNReal.ofReal (fvd_W_g (fvd_beta p) n₀) * (fvd_W_Pc p) {x | fvd_W_clock h x < n₀}
      ≤ ∫⁻ x, {x | fvd_W_clock h x < n₀}.indicator
        (fun x => ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_clock h x))) x ∂(fvd_W_Pc p) := by
    rw [← lintegral_indicator_const hA]
    refine lintegral_mono fun x => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hx
    · exact ENNReal.ofReal_le_ofReal (fvd_W_g_anti hβ0.le hx.le)
    · exact le_rfl
  have h2 := hlow.trans hmain
  have h3 : fvd_W_g (fvd_beta p) n₀ * ((fvd_W_Pc p) {x | fvd_W_clock h x < n₀}).toReal ≤
      ε / h := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hgpos.le,
      ENNReal.toReal_ofReal (by positivity)] at this
  have hP0 : 0 ≤ ((fvd_W_Pc p) {x | fvd_W_clock h x < n₀}).toReal := ENNReal.toReal_nonneg
  rw [le_div_iff₀ hhpos] at h3
  have e1 := mul_le_mul_of_nonneg_left hL1 hP0
  have e2 := mul_le_mul_of_nonneg_left hLg hP0
  linarith

end FV
