import GMSFK2.IHTail

/-!
# Lemma `prop-J^H-time`

`P(n = J_m^H for some m) = (b₁ + o(1)) n^{−1/2}` with `b₁ = b₀ = ((1−p)/4) · 2 K_τ > 0`.

The paper's route, made precise:
* `JT_iff`: `n = J_m^H` for some `m ≥ 1` iff `X_{−n} = H` and `X(−n+1, −1)` has no hamburger
  orders and no flexible orders (`N_H` gains `1` exactly then, `NH_succ`).
* `noZero_iff`: `X(1, i)` contains a hamburger for every `i ∈ [1, n]` iff `X_1 = H` and
  `X(2, n)` has no hamburger orders and no flexible orders.
* The two events are translates (`shiftBy (−(n+1))`), so they have the same probability, and the
  second is `{Ĩ_1^H > n}` a.s. Then `IH_tail` applies.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-! ### Prepending a symbol -/

lemma cB_stepLeft (x : Sym) (r : Reduced) :
    cB (Reduced.stepLeft x r) .H =
      cB r .H + (if x = .burger .H ∧ cO r .H = 0 ∧ cF r = 0 then 1 else 0) := by
  rcases x with b | b | _
  · simp only [Reduced.stepLeft]
    rcases h : extractFirst (fun o : Demand => o.fills b) r.orders with _ | ⟨o, os'⟩
    · have hc := (FS.extractFirst_none_iff_counts r b).1 h
      cases b
      · simp [cB]
      · simp [cB, hc]
    · have hc : ¬ (cO r b = 0 ∧ cF r = 0) := fun hc' => by
        rw [(FS.extractFirst_none_iff_counts r b).2 hc'] at h; cases h
      cases b
      · simp [cB]
      · simp only [cB]
        rw [if_neg (by simpa using hc)]; rfl
  · simp [Reduced.stepLeft, cB]
  · simp [Reduced.stepLeft, cB]

/-- `N_H` gains `1` at step `j + 1` iff `X_{−j−1} = H` survives. -/
lemma NH_succ (X : Seq) (j : ℕ) :
    NH X (j + 1) = NH X j + (if X (-((j + 1 : ℕ) : ℤ)) = .burger .H ∧
      cO (window X (-(j : ℤ)) (-1)) .H = 0 ∧ cF (window X (-(j : ℤ)) (-1)) = 0 then 1 else 0) := by
  unfold NH
  rw [FS.window_cons X (by omega), show -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) by push_cast; ring,
    cB_stepLeft]

lemma NH_mono (X : Seq) : Monotone (NH X) :=
  monotone_nat_of_le_succ fun j => by rw [NH_succ]; omega

/-- **`J`-times.** -/
theorem JT_iff (X : Seq) {n : ℕ} (hn : 1 ≤ n) :
    (∃ m, 1 ≤ m ∧ JH X m = n) ↔ X (-(n : ℤ)) = .burger .H ∧
      cO (window X (-(n : ℤ) + 1) (-1)) .H = 0 ∧ cF (window X (-(n : ℤ) + 1) (-1)) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have e : -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) := by push_cast; ring
  rw [e]
  have hs := NH_succ X j
  constructor
  · rintro ⟨m, hm, hJ⟩
    rcases (JH_eq_iff X m (j + 1)).1 hJ with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · omega
    have hne : NH X j ≠ m := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, NH_zero]; omega
      · exact h2 j hpos (by omega)
    by_contra hc
    rw [if_neg hc] at hs
    omega
  · intro hc
    rw [if_pos hc] at hs
    refine ⟨NH X (j + 1), by omega, (JH_eq_iff X _ _).2 (Or.inr ⟨by omega, rfl, fun i hi1 hi2 => ?_⟩)⟩
    have := NH_mono X (show i ≤ j by omega)
    omega

/-! ### No zero of `N_H(X(1, ·))` on `[1, n]` -/

lemma NHf_eq (X : Seq) {i : ℕ} (hi : 1 ≤ i) :
    NHf X i = cB (window X 2 i) .H + (if X 1 = .burger .H ∧ cO (window X 2 i) .H = 0 ∧
      cF (window X 2 i) = 0 then 1 else 0) := by
  unfold NHf
  rw [FS.window_cons X (by omega), show (1 : ℤ) + 1 = 2 by norm_num, cB_stepLeft]

lemma orders_prefix_succ (X : Seq) {a b : ℤ} (h : a ≤ b + 1) :
    (window X a b).orders <+: (window X a (b + 1)).orders := by
  rw [window_succ_gen X h]
  generalize window X a b = r
  rcases X (b + 1) with c | c | _
  · exact List.prefix_rfl
  · rcases XA.fill_cases r (.ord c) with ⟨-, -, hord, -⟩ | ⟨-, hord, -⟩
    · simp only [Reduced.step]; rw [hord]
    · simp only [Reduced.step]; rw [hord]; exact List.prefix_append _ _
  · rcases XA.fill_cases r .flex with ⟨-, -, hord, -⟩ | ⟨-, hord, -⟩
    · simp only [Reduced.step]; rw [hord]
    · simp only [Reduced.step]; rw [hord]; exact List.prefix_append _ _

lemma orders_prefix (X : Seq) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (window X 2 i).orders <+: (window X 2 j).orders := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j hj ih =>
    refine ih.trans ?_
    have := orders_prefix_succ X (a := 2) (b := j) (by omega)
    rwa [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring]

lemma window_two_one (X : Seq) : window X 2 ((1 : ℕ) : ℤ) = Reduced.empty :=
  window_empty X (by norm_num)

/-- **`X(1, i)` has a hamburger for all `i ∈ [1, n]`.** -/
theorem noZero_iff (X : Seq) {n : ℕ} (hn : 1 ≤ n) :
    (∀ i, 1 ≤ i → i ≤ n → NHf X i ≠ 0) ↔
      X 1 = .burger .H ∧ cO (window X 2 n) .H = 0 ∧ cF (window X 2 n) = 0 := by
  constructor
  · intro h
    have h1 := h 1 le_rfl hn
    rw [NHf_eq X le_rfl, window_two_one] at h1
    have hX1 : X 1 = .burger .H := by
      by_contra hc
      simp [hc, cB, Reduced.empty] at h1
    refine ⟨hX1, ?_⟩
    suffices H : ∀ i, 1 ≤ i → i ≤ n → cO (window X 2 i) .H = 0 ∧ cF (window X 2 i) = 0 from
      H n hn le_rfl
    intro i hi1
    induction i, hi1 using Nat.le_induction with
    | base => intro _; rw [window_two_one]; exact ⟨rfl, rfl⟩
    | succ i hi ih =>
      intro hin
      obtain ⟨hO, hF⟩ := ih (by omega)
      have hz := h (i + 1) (by omega) hin
      rw [NHf_eq X (by omega)] at hz
      have hw : window X 2 ((i + 1 : ℕ) : ℤ) = Reduced.step (window X 2 i) (X ((i : ℤ) + 1)) := by
        rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring]
        exact window_succ_gen X (by omega)
      rw [hw] at hz ⊢
      generalize window X 2 (i : ℤ) = r at hO hF hz ⊢
      generalize X ((i : ℤ) + 1) = x at hz ⊢
      rcases x with c | c | _
      · exact ⟨hO, hF⟩
      · simp only [Reduced.step] at hz ⊢
        rcases XA.fill_cases r (.ord c) with ⟨-, -, hord, -⟩ | ⟨hcb, hord, hbur⟩
        · simp only [cO, cF, hord]; exact ⟨hO, hF⟩
        · cases c
          · simp only [cO, cF, hord, List.count_append]; simp [cO, cF] at hO hF; simp [hO, hF]
          · exfalso
            have h0 : cB r .H = 0 := hcb .H (by simp [Demand.fills])
            have : cO (r.fill (.ord .H)) .H = 1 := by
              simp only [cO, hord, List.count_append]; simp [cO] at hO; simp [hO]
            have hb : cB (r.fill (.ord .H)) .H = 0 := by unfold cB; rw [hbur]; exact h0
            simp [this, hb] at hz
      · simp only [Reduced.step] at hz ⊢
        rcases XA.fill_cases r .flex with ⟨-, -, hord, -⟩ | ⟨hcb, hord, hbur⟩
        · simp only [cO, cF, hord]; exact ⟨hO, hF⟩
        · exfalso
          have h0 : cB r .H = 0 := hcb .H (by simp [Demand.fills])
          have : cF (r.fill .flex) = 1 := by
            simp only [cF, hord, List.count_append]; simp [cF] at hF; simp [hF]
          have hb : cB (r.fill .flex) .H = 0 := by unfold cB; rw [hbur]; exact h0
          simp [this, hb] at hz
  · rintro ⟨hX1, hO, hF⟩ i hi1 hin
    have hp := (orders_prefix X hi1 hin).sublist
    have hO' : cO (window X 2 i) .H = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (hp.count_le _) (le_of_eq hO))
    have hF' : cF (window X 2 i) = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (hp.count_le _) (le_of_eq hF))
    rw [NHf_eq X hi1, if_pos ⟨hX1, hO', hF'⟩]
    omega

/-! ### The probability -/

/-- `{X_1 = H, X(2, n) has no H- or F-orders}`. -/
def FT (n : ℕ) : Set Seq :=
  {X | X 1 = .burger .H ∧ cO (window X 2 n) .H = 0 ∧ cF (window X 2 n) = 0}

lemma measurableSet_FT (n : ℕ) : MeasurableSet (FT n) :=
  (measurableSet_coord 1 _).inter
    (measurableSet_setOfPred.2 (Measurable.and
      (measurableSet_setOfPred.1 (PS.measurable_window_fun (fun r => cO r .H) 2 n
        (measurableSet_singleton 0)))
      (measurableSet_setOfPred.1 (PS.measurable_window_fun (fun r => cF r) 2 n
        (measurableSet_singleton 0)))))

lemma window_shiftBy (X : Seq) (s a b : ℤ) :
    window (Sheffield.Proved.VC.shiftBy s X) a b = window X (a + s) (b + s) := by
  unfold window; rw [Sheffield.Proved.VC.segment_shiftBy]

lemma JT_eq_preimage {n : ℕ} (hn : 1 ≤ n) :
    {X : Seq | ∃ m, 1 ≤ m ∧ JH X m = n} =
      Sheffield.Proved.VC.shiftBy (-((n : ℤ) + 1)) ⁻¹' FT n := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, FT, window_shiftBy]
  rw [JT_iff X hn]
  simp only [Sheffield.Proved.VC.shiftBy]
  rw [show (1 : ℤ) + -((n : ℤ) + 1) = -(n : ℤ) by ring,
    show (2 : ℤ) + -((n : ℤ) + 1) = -(n : ℤ) + 1 by ring,
    show (n : ℤ) + -((n : ℤ) + 1) = -1 by ring]

lemma mu_JT (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) :
    mu p {X : Seq | ∃ m, 1 ≤ m ∧ JH X m = n} = mu p (FT n) := by
  rw [JT_eq_preimage hn]
  exact (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
    (measurableSet_FT n).nullMeasurableSet

lemma mu_FT (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) {n : ℕ}
    (hn : 1 ≤ n) : mu p (FT n) = mu p {X | n < It X 1} := by
  refine measure_congr ?_
  filter_upwards [ae_valid hLC C] with X hv
  have hv1 := hv 1 le_rfl
  have hex : ∃ i, It X 0 < i ∧ NHf X i = 0 := by
    have := It_succ_spec X 0 hv1
    exact ⟨It X 1, this.2.1, this.2.2.1⟩
  have hI : It X 1 = Nat.find hex := by
    have hng : ¬ ((0 : ℕ) ≠ 0 ∧ It X 0 = 0) := by simp
    simp only [It, if_neg hng]; exact dite_eq_left hex
  simp only [FT, Set.mem_ofPred_eq]
  rw [← noZero_iff X hn, hI]
  constructor
  · intro h
    by_contra hc; push Not at hc
    have := Nat.find_spec hex
    exact h _ (by simpa [It] using this.1) hc this.2
  · intro h i hi1 hin hz
    have := Nat.find_min' hex ⟨by simp only [It]; omega, hz⟩
    omega

/-- **Lemma `prop-J^H-time`.** `√n · P(n = J_m^H for some m ≥ 1) → b₁ = ((1−p)/4)·2K_τ > 0`. -/
theorem JH_time (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction)
    (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    0 < (1 - (p : ℝ)) / 4 * (2 * Ktau p) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) *
        (mu p {X : Seq | ∃ m, 1 ≤ m ∧ JH X m = n}).toReal) atTop
        (𝓝 ((1 - (p : ℝ)) / 4 * (2 * Ktau p))) := by
  obtain ⟨C⟩ := hSC p hp0 hp1
  obtain ⟨hpos, ht⟩ := IH_tail hSC hLC hHJ hNA Shi Shi2 hp0 hp1
  refine ⟨hpos, ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [mu_JT p hn, mu_FT hLC C hn]

end FK2
end GMS
