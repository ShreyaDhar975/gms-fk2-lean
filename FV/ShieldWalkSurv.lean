import FV.ShieldWalkAnalytic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-! # FV §5 random clock: the walk `S` and its hitting times (eq. `rw-survival-bound`) -/

noncomputable section

namespace FV

/-- Skip-free paths: all increments `≥ -1`. -/
def fvd_W_good : Set (ℕ → ℤ) := {s | ∀ i, -1 ≤ s i}

lemma fvd_W_Pw_good (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] :
    ∀ᵐ s ∂(fvd_W_Pw p), s ∈ fvd_W_good := by
  have h1 : ∀ i, ∀ᵐ s ∂(fvd_W_Pw p), -1 ≤ s i := by
    intro i
    rw [ae_iff]
    have hm : (fvd_W_Pw p).map (fun s => s i) = fvd_stepLaw p :=
      Measure.infinitePi_map_eval _ i
    have := fvd_W_stepLaw_lt p
    rw [← hm, Measure.map_apply (measurable_pi_apply i)
      (Set.Countable.measurableSet (Set.to_countable _))] at this
    simpa [not_le] using this
  have := ae_all_iff.2 h1
  exact this

lemma fvd_W_Z_zero (s : ℕ → ℤ) : fvd_W_Z s 0 = 0 := by simp [fvd_W_Z]

lemma fvd_W_Z_succ (s : ℕ → ℤ) (n : ℕ) : fvd_W_Z s (n + 1) = fvd_W_Z s n + s n := by
  simp [fvd_W_Z, Finset.sum_range_succ]

lemma fvd_W_Z_ge {s : ℕ → ℤ} (hs : s ∈ fvd_W_good) (n : ℕ) : -(n : ℤ) ≤ fvd_W_Z s n := by
  induction n with
  | zero => simp [fvd_W_Z_zero]
  | succ n ih => rw [fvd_W_Z_succ]; have := hs n; push_cast; omega

/-- The shifted sequence. -/
def fvd_W_sh (m : ℕ) (s : ℕ → ℤ) : ℕ → ℤ := fun i => s (m + i)

lemma fvd_W_Z_sh (m : ℕ) (s : ℕ → ℤ) (j : ℕ) :
    fvd_W_Z (fvd_W_sh m s) j = fvd_W_Z s (m + j) - fvd_W_Z s m := by
  simp [fvd_W_Z, fvd_W_sh, Finset.sum_range_add]

lemma fvd_W_hit_spec {s : ℕ → ℤ} (hs : s ∈ fvd_W_good) {h : ℕ}
    (hx : ∃ n, fvd_W_Z s n ≤ -(h : ℤ)) :
    h ≤ fvd_W_hit s h ∧ fvd_W_Z s (fvd_W_hit s h) = -(h : ℤ) := by
  classical
  have e : fvd_W_hit s h = Nat.find hx := by
    unfold fvd_W_hit; rw [dite_cond_eq_true (eq_true hx)]
  rw [e]
  have h1 := Nat.find_spec hx
  have h2 := fvd_W_Z_ge hs (Nat.find hx)
  refine ⟨by omega, ?_⟩
  rcases hk : Nat.find hx with _ | k
  · rw [hk, fvd_W_Z_zero] at h1; rw [fvd_W_Z_zero]; omega
  · have h3 := Nat.find_min hx (show k < Nat.find hx by omega)
    rw [hk, fvd_W_Z_succ] at h1; rw [fvd_W_Z_succ]
    have := hs k
    omega

lemma fvd_W_hit_le_iff {s : ℕ → ℤ} {h n : ℕ} :
    ((∃ k, fvd_W_Z s k ≤ -(h : ℤ)) ∧ fvd_W_hit s h ≤ n) ↔ s ∉ fvd_W_surv h n := by
  classical
  simp only [fvd_W_surv, Set.mem_ofPred_eq, not_forall, not_lt, exists_prop]
  constructor
  · rintro ⟨hx, hn⟩
    unfold fvd_W_hit at hn; rw [dite_cond_eq_true (eq_true hx)] at hn
    exact ⟨_, hn, Nat.find_spec hx⟩
  · rintro ⟨k, hk, hz⟩
    have hx : ∃ k, fvd_W_Z s k ≤ -(h : ℤ) := ⟨k, hz⟩
    refine ⟨hx, ?_⟩
    unfold fvd_W_hit; rw [dite_cond_eq_true (eq_true hx)]
    exact (Nat.find_le hz).trans hk

lemma fvd_W_surv_anti {c m n : ℕ} (h : m ≤ n) : fvd_W_surv c n ⊆ fvd_W_surv c m :=
  fun _ hs k hk => hs k (hk.trans h)

lemma fvd_W_surv_zero (n : ℕ) : fvd_W_surv 0 n = ∅ := by
  ext s; simp only [fvd_W_surv, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨0, Nat.zero_le _, by simp [fvd_W_Z_zero]⟩

/-! ## Markov property for events depending on finitely many coordinates -/

/-- `A` depends only on the first `k` coordinates. -/
def fvd_W_dep (k : ℕ) (A : Set (ℕ → ℤ)) : Prop :=
  ∀ s t : ℕ → ℤ, (∀ i < k, s i = t i) → (s ∈ A ↔ t ∈ A)

def fvd_W_ext {k : ℕ} (v : Fin k → ℤ) : ℕ → ℤ := fun i => if h : i < k then v ⟨i, h⟩ else 0

lemma fvd_W_dep_iff {k : ℕ} {A : Set (ℕ → ℤ)} (hA : fvd_W_dep k A) (s : ℕ → ℤ) :
    s ∈ A ↔ (fun i : Fin k => s i) ∈ {v : Fin k → ℤ | fvd_W_ext v ∈ A} := by
  simp only [Set.mem_ofPred_eq]
  exact hA _ _ (fun i hi => by simp [fvd_W_ext, hi])

lemma fvd_W_init' (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] {k : ℕ}
    {A : Set (ℕ → ℤ)} (hA : fvd_W_dep k A) :
    fvd_W_Pw p A = Measure.pi (fun _ : Fin k => fvd_stepLaw p) {v | fvd_W_ext v ∈ A} := by
  rw [← fvd_W_init]
  congr 1
  ext s; exact fvd_W_dep_iff hA s

lemma fvd_W_markov' (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] {k m : ℕ}
    {A B : Set (ℕ → ℤ)} (hA : fvd_W_dep k A) (hB : fvd_W_dep m B) :
    (fvd_W_Pw p).real {s | s ∈ A ∧ fvd_W_sh k s ∈ B} = (fvd_W_Pw p).real A * (fvd_W_Pw p).real B := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_mul, fvd_W_init' p hA, fvd_W_init' p hB, ← fvd_W_markov]
  congr 2
  ext s
  simp only [Set.mem_ofPred_eq]
  rw [fvd_W_dep_iff hA s, fvd_W_dep_iff hB (fvd_W_sh k s)]
  rfl

lemma fvd_W_dep_surv (c n : ℕ) : fvd_W_dep n (fvd_W_surv c n) := by
  intro s t hst
  have : ∀ k ≤ n, fvd_W_Z s k = fvd_W_Z t k := by
    intro k hk
    unfold fvd_W_Z
    exact Finset.sum_congr rfl (fun i hi => hst i (by simp at hi; omega))
  simp only [fvd_W_surv, Set.mem_ofPred_eq]
  exact forall_congr' fun k => imp_congr_right fun hk => by rw [this k hk]

lemma fvd_W_dep_compl {k : ℕ} {A : Set (ℕ → ℤ)} (hA : fvd_W_dep k A) : fvd_W_dep k Aᶜ :=
  fun s t h => not_congr (hA s t h)

/-- `{τ_1 = m}`. -/
def fvd_W_E (m : ℕ) : Set (ℕ → ℤ) := {s | (∀ j < m, -1 < fvd_W_Z s j) ∧ fvd_W_Z s m ≤ -1}

lemma fvd_W_dep_E (m : ℕ) : fvd_W_dep m (fvd_W_E m) := by
  intro s t hst
  have : ∀ k ≤ m, fvd_W_Z s k = fvd_W_Z t k := by
    intro k hk
    unfold fvd_W_Z
    exact Finset.sum_congr rfl (fun i hi => hst i (by simp at hi; omega))
  simp only [fvd_W_E, Set.mem_ofPred_eq]
  rw [this m le_rfl]
  exact and_congr_left' (forall_congr' fun k => imp_congr_right fun hk => by rw [this k hk.le])

lemma fvd_W_measurableSet_E (m : ℕ) : MeasurableSet (fvd_W_E m) := by
  change MeasurableSet ({s : ℕ → ℤ | ∀ j < m, -1 < fvd_W_Z s j} ∩ {s | fvd_W_Z s m ≤ -1})
  refine MeasurableSet.inter ?_ (measurableSet_le (fvd_W_measurable_Z m) measurable_const)
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun k => ?_)
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun _ => measurableSet_lt measurable_const (fvd_W_measurable_Z k))

lemma fvd_W_E_disj (n : ℕ) : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint fvd_W_E := by
  intro a _ b _ hab
  refine Set.disjoint_left.2 fun s ha hb => ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact absurd ha.2 (not_le.2 (hb.1 a h))
  · exact absurd hb.2 (not_le.2 (ha.1 b h))

lemma fvd_W_E_union (n : ℕ) : (⋃ m ∈ Finset.range (n + 1), fvd_W_E m) = (fvd_W_surv 1 n)ᶜ := by
  classical
  ext s
  simp only [Set.mem_iUnion, Finset.mem_range, fvd_W_E, fvd_W_surv, Set.mem_ofPred_eq,
    Set.mem_compl_iff, not_forall, not_lt, exists_prop, Nat.cast_one]
  constructor
  · rintro ⟨m, hm, -, hz⟩; exact ⟨m, by omega, hz⟩
  · rintro ⟨k, hk, hz⟩
    have hx : ∃ k, fvd_W_Z s k ≤ -1 := ⟨k, hz⟩
    refine ⟨Nat.find hx, by have := Nat.find_le (h := hx) hz; omega, fun j hj => ?_, Nat.find_spec hx⟩
    exact not_le.1 (Nat.find_min hx hj)

lemma fvd_W_E_Z {s : ℕ → ℤ} (hs : s ∈ fvd_W_good) {m : ℕ} (h : s ∈ fvd_W_E m) :
    fvd_W_Z s m = -1 := by
  obtain ⟨h1, h2⟩ := h
  rcases m with _ | m
  · rw [fvd_W_Z_zero] at h2; omega
  · have := h1 m (by omega); rw [fvd_W_Z_succ] at h2 ⊢; have := hs m; omega


/-! ## Renewal inequalities -/

lemma fvd_W_real_le_of_good (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    {A B : Set (ℕ → ℤ)} (hAB : ∀ s ∈ fvd_W_good, s ∈ A → s ∈ B) :
    (fvd_W_Pw p).real A ≤ (fvd_W_Pw p).real B := by
  simp only [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  exact (fvd_W_Pw_good p).mono fun s hs h => hAB s hs h

lemma fvd_W_first_E {s : ℕ → ℤ} {k : ℕ} (hz : fvd_W_Z s k ≤ -1) :
    ∃ m ≤ k, s ∈ fvd_W_E m := by
  classical
  have hx : ∃ k, fvd_W_Z s k ≤ -1 := ⟨k, hz⟩
  exact ⟨Nat.find hx, Nat.find_le (h := hx) hz,
    fun j hj => not_le.1 (Nat.find_min hx hj), Nat.find_spec hx⟩

lemma fvd_W_E_lt {s : ℕ → ℤ} {m k : ℕ} (hE : s ∈ fvd_W_E m) (hz : fvd_W_Z s k ≤ -1) :
    m ≤ k := by
  by_contra h
  exact absurd hz (not_le.2 (hE.1 k (by omega)))

/-- `P[τ_{c+1} ≤ n] ≤ P[τ_1 ≤ n] P[τ_c ≤ n]`. -/
lemma fvd_W_compl_step (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (c n : ℕ) :
    (fvd_W_Pw p).real (fvd_W_surv (c + 1) n)ᶜ ≤
      (fvd_W_Pw p).real (fvd_W_surv 1 n)ᶜ * (fvd_W_Pw p).real (fvd_W_surv c n)ᶜ := by
  calc (fvd_W_Pw p).real (fvd_W_surv (c + 1) n)ᶜ
      ≤ (fvd_W_Pw p).real (⋃ m ∈ Finset.range (n + 1),
          {s | s ∈ fvd_W_E m ∧ fvd_W_sh m s ∈ (fvd_W_surv c n)ᶜ}) := by
        refine fvd_W_real_le_of_good p fun s hs hsc => ?_
        simp only [fvd_W_surv, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt,
          exists_prop] at hsc
        obtain ⟨k, hk, hz⟩ := hsc
        obtain ⟨m, hmk, hE⟩ := fvd_W_first_E (s := s) (k := k) (by push_cast at hz; omega)
        have hZm := fvd_W_E_Z hs hE
        refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (by omega), hE, ?_⟩
        simp only [fvd_W_surv, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt,
          exists_prop]
        refine ⟨k - m, by omega, ?_⟩
        rw [fvd_W_Z_sh, Nat.add_sub_cancel' hmk]
        push_cast at hz ⊢; omega
    _ ≤ ∑ m ∈ Finset.range (n + 1), (fvd_W_Pw p).real
          {s | s ∈ fvd_W_E m ∧ fvd_W_sh m s ∈ (fvd_W_surv c n)ᶜ} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ m ∈ Finset.range (n + 1), (fvd_W_Pw p).real (fvd_W_E m) *
          (fvd_W_Pw p).real (fvd_W_surv c n)ᶜ :=
        Finset.sum_congr rfl fun m _ =>
          fvd_W_markov' p (fvd_W_dep_E m) (fvd_W_dep_compl (fvd_W_dep_surv c n))
    _ = _ := by
        rw [← Finset.sum_mul, ← measureReal_biUnion_finset (fvd_W_E_disj _)
          (fun m _ => fvd_W_measurableSet_E m), fvd_W_E_union]

lemma fvd_W_compl_le_pow (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (c n : ℕ) :
    (fvd_W_Pw p).real (fvd_W_surv c n)ᶜ ≤ ((fvd_W_Pw p).real (fvd_W_surv 1 n)ᶜ) ^ c := by
  induction c with
  | zero => simp [fvd_W_surv_zero]
  | succ c ih =>
    calc _ ≤ _ := fvd_W_compl_step p c n
      _ ≤ _ := mul_le_mul_of_nonneg_left ih measureReal_nonneg
      _ = _ := by ring

/-- `P[τ_{c+1} > n] ≤ P[τ_1 > n] + ∑_{m ≤ n} P[τ_1 = m] P[τ_c > n - m]`. -/
lemma fvd_W_surv_step (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (c n : ℕ) :
    (fvd_W_Pw p).real (fvd_W_surv (c + 1) n) ≤ (fvd_W_Pw p).real (fvd_W_surv 1 n) +
      ∑ m ∈ Finset.range (n + 1), (fvd_W_Pw p).real (fvd_W_E m) *
          (fvd_W_Pw p).real (fvd_W_surv c (n - m)) := by
  calc (fvd_W_Pw p).real (fvd_W_surv (c + 1) n)
      ≤ (fvd_W_Pw p).real (fvd_W_surv 1 n ∪ ⋃ m ∈ Finset.range (n + 1),
          {s | s ∈ fvd_W_E m ∧ fvd_W_sh m s ∈ fvd_W_surv c (n - m)}) := by
        refine fvd_W_real_le_of_good p fun s hs hsc => ?_
        by_cases h1 : s ∈ fvd_W_surv 1 n
        · exact Or.inl h1
        right
        have h1' := h1
        simp only [fvd_W_surv, Set.mem_ofPred_eq, not_forall, not_lt, exists_prop] at h1'
        obtain ⟨k, hk, hz⟩ := h1'
        obtain ⟨m, hmk, hE⟩ := fvd_W_first_E (s := s) (k := k) (by push_cast at hz; omega)
        have hZm := fvd_W_E_Z hs hE
        refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (by omega), hE, ?_⟩
        intro j hj
        rw [fvd_W_Z_sh]
        have := hsc (m + j) (by omega)
        push_cast at this ⊢; omega
    _ ≤ (fvd_W_Pw p).real (fvd_W_surv 1 n) + (fvd_W_Pw p).real (⋃ m ∈ Finset.range (n + 1),
          {s | s ∈ fvd_W_E m ∧ fvd_W_sh m s ∈ fvd_W_surv c (n - m)}) :=
        measureReal_union_le _ _
    _ ≤ _ := by
        gcongr
        refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun m _ =>
          fvd_W_markov' p (fvd_W_dep_E m) (fvd_W_dep_surv c (n - m))

lemma fvd_W_conv_sum (a b : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), a m * b (n - m) =
      ∑ m ∈ Finset.range N, a m * ∑ j ∈ Finset.range (N - m), b j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : ∑ m ∈ Finset.range (N + 1), a m * ∑ j ∈ Finset.range (N + 1 - m), b j =
        ∑ m ∈ Finset.range (N + 1), (a m * ∑ j ∈ Finset.range (N - m), b j + a m * b (N - m)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [show N + 1 - m = (N - m) + 1 by omega, Finset.sum_range_succ, mul_add]
    rw [e1, Finset.sum_add_distrib, Finset.sum_range_succ (fun m => a m * ∑ j ∈ _, b j)]
    simp

lemma fvd_W_sum_E_le (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (N : ℕ) :
    ∑ m ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_E m) ≤ 1 := by
  rw [← measureReal_biUnion_finset (fvd_W_E_disj _) (fun m _ => fvd_W_measurableSet_E m)]
  exact measureReal_le_one

/-- `U_c(N) ≤ c U_1(N)` with `U_c(N) = ∑_{n<N} P[τ_c > n]`. -/
lemma fvd_W_U_le (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (c N : ℕ) :
    ∑ n ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_surv c n) ≤
      c * ∑ n ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_surv 1 n) := by
  induction c with
  | zero => simp [fvd_W_surv_zero]
  | succ c ih =>
    set U1 := ∑ n ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_surv 1 n)
    set Uc := ∑ n ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_surv c n)
    have hUc : ∀ m ∈ Finset.range N,
        ∑ j ∈ Finset.range (N - m), (fvd_W_Pw p).real (fvd_W_surv c j) ≤ Uc := fun m _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N m))
        (fun _ _ _ => measureReal_nonneg)
    calc ∑ n ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_surv (c + 1) n)
        ≤ ∑ n ∈ Finset.range N, ((fvd_W_Pw p).real (fvd_W_surv 1 n) +
            ∑ m ∈ Finset.range (n + 1), (fvd_W_Pw p).real (fvd_W_E m) *
              (fvd_W_Pw p).real (fvd_W_surv c (n - m))) :=
          Finset.sum_le_sum fun n _ => fvd_W_surv_step p c n
      _ = U1 + ∑ m ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_E m) *
            ∑ j ∈ Finset.range (N - m), (fvd_W_Pw p).real (fvd_W_surv c j) := by
          rw [Finset.sum_add_distrib, fvd_W_conv_sum (fun m => (fvd_W_Pw p).real (fvd_W_E m))
            (fun j => (fvd_W_Pw p).real (fvd_W_surv c j))]
      _ ≤ U1 + ∑ m ∈ Finset.range N, (fvd_W_Pw p).real (fvd_W_E m) * Uc := by
          gcongr with m hm
          exact hUc m hm
      _ ≤ U1 + 1 * Uc := by
          rw [← Finset.sum_mul]
          gcongr
          exact fvd_W_sum_E_le p N
      _ ≤ _ := by push_cast; nlinarith

/-- `(n+1) P[τ_c > n] ≤ c ∑_{j ≤ n} P[τ_1 > j]`. -/
lemma fvd_W_surv_mul_le (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (c n : ℕ) :
    ((n : ℝ) + 1) * (fvd_W_Pw p).real (fvd_W_surv c n) ≤
      c * ∑ j ∈ Finset.range (n + 1), (fvd_W_Pw p).real (fvd_W_surv 1 j) := by
  refine le_trans ?_ (fvd_W_U_le p c (n + 1))
  have : ((n : ℝ) + 1) * (fvd_W_Pw p).real (fvd_W_surv c n) =
      ∑ j ∈ Finset.range (n + 1), (fvd_W_Pw p).real (fvd_W_surv c n) := by simp
  rw [this]
  exact Finset.sum_le_sum fun j hj =>
    measureReal_mono (fvd_W_surv_anti (by simp at hj; omega))

lemma fvd_W_surv_one (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (n : ℕ) :
    fvd_W_Pw p (fvd_W_surv 1 n) = Measure.pi (fun _ : Fin n => fvd_stepLaw p) (fvd_survive n) := by
  rw [fvd_W_Pw, ← fvd_W_init]
  congr 1
  ext s
  simp only [fvd_W_surv, fvd_survive, Set.mem_ofPred_eq, Nat.cast_one]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have : (∑ i : Fin n, if (i : ℕ) < k then s i else 0) = fvd_W_Z s k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then s i else 0) n, ← Finset.sum_filter]
    unfold fvd_W_Z
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; omega


/-! ## Main estimates -/

lemma fvd_W_q_bounds (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < C₁ ∧ ∀ n : ℕ,
      c₁ * fvd_W_g (fvd_beta p) n ≤ (fvd_W_Pw p).real (fvd_W_surv 1 n) ∧
      (fvd_W_Pw p).real (fvd_W_surv 1 n) ≤ C₁ * fvd_W_g (fvd_beta p) n := by
  obtain ⟨c, C, hc, hC, hb⟩ := hT p hp0 hp
  refine ⟨min c 1, C, lt_min hc one_pos, min_le_right _ _, hC, fun n => ?_⟩
  have hg := fvd_W_g_pos (fvd_beta p) n
  rw [measureReal_def, fvd_W_surv_one]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hg.le) (hb n).1, (hb n).2⟩

/-- `P[τ_h ≤ n] ≤ P[T ≤ n]^h ≤ (1 - q₀ (n+1)^{-β})^h`. -/
theorem fvd_W_hit_le_pow (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ h n : ℕ,
      ((fvd_W_Pw p) (fvd_W_surv h n)ᶜ).toReal ≤ (1 - q₀ * fvd_W_g (fvd_beta p) n) ^ h := by
  obtain ⟨c₁, C₁, hc₁, hc₁1, -, hb⟩ := fvd_W_q_bounds p hp0 hp hT
  refine ⟨c₁, hc₁, hc₁1, fun h n => ?_⟩
  refine (fvd_W_compl_le_pow p h n).trans (pow_le_pow_left₀ measureReal_nonneg ?_ h)
  rw [probReal_compl_eq_one_sub (fvd_W_measurableSet_surv 1 n)]
  linarith [(hb n).1]

/-- eq. `rw-survival-bound`: `P[τ_c > n] ≍ min(1, c (n+1)^{-β})`. -/
theorem fvd_W_survival_bound (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ c n : ℕ, 1 ≤ c →
      c₀ * min 1 ((c : ℝ) * fvd_W_g (fvd_beta p) n) ≤ ((fvd_W_Pw p) (fvd_W_surv c n)).toReal ∧
      ((fvd_W_Pw p) (fvd_W_surv c n)).toReal ≤ C₀ * c * fvd_W_g (fvd_beta p) n := by
  obtain ⟨c₁, C₁, hc₁, hc₁1, hC₁, hb⟩ := fvd_W_q_bounds p hp0 hp hT
  set β := fvd_beta p
  have hβ0 : 0 < β := lt_trans (by norm_num) (fvd_W_beta_gt hp0 hp)
  have hβ1 : β < 1 := fvd_W_beta_lt hp0 hp
  refine ⟨c₁ / 2, C₁ / (1 - β), by positivity, div_pos hC₁ (by linarith), fun c n _ => ⟨?_, ?_⟩⟩
  · -- lower bound
    have hg := fvd_W_g_pos β n
    set q := (fvd_W_Pw p).real (fvd_W_surv 1 n)
    have hq1 : q ≤ 1 := measureReal_le_one
    have hq0 : 0 ≤ q := measureReal_nonneg
    have h1 : (fvd_W_Pw p).real (fvd_W_surv c n) ≥ 1 - (1 - q) ^ c := by
      have := fvd_W_compl_le_pow p c n
      rw [probReal_compl_eq_one_sub (fvd_W_measurableSet_surv c n),
        probReal_compl_eq_one_sub (fvd_W_measurableSet_surv 1 n)] at this
      linarith
    have h2 := fvd_W_one_sub_pow_ge hq0 hq1 c
    have h3 : c₁ * min 1 ((c : ℝ) * fvd_W_g β n) ≤ min 1 ((c : ℝ) * q) := by
      rw [mul_min_of_nonneg _ _ hc₁.le]
      refine min_le_min (by linarith) ?_
      have := (hb n).1
      have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      nlinarith
    change c₁ / 2 * _ ≤ (fvd_W_Pw p).real (fvd_W_surv c n)
    linarith
  · -- upper bound
    change (fvd_W_Pw p).real (fvd_W_surv c n) ≤ _
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsum : ∑ j ∈ Finset.range (n + 1), (fvd_W_Pw p).real (fvd_W_surv 1 j) ≤
        C₁ * (((n : ℝ) + 1) * fvd_W_g β n / (1 - β)) := by
      calc _ ≤ ∑ j ∈ Finset.range (n + 1), C₁ * fvd_W_g β j :=
            Finset.sum_le_sum fun j _ => (hb j).2
        _ = C₁ * ∑ j ∈ Finset.range (n + 1), fvd_W_g β j := by rw [Finset.mul_sum]
        _ ≤ C₁ * (((n : ℝ) + 1) ^ (1 - β) / (1 - β)) :=
            mul_le_mul_of_nonneg_left (fvd_W_sum_g_le hβ0 hβ1 n) hC₁.le
        _ = _ := by
            rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_one]; rfl
    have key := fvd_W_surv_mul_le p c n
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have : ((n : ℝ) + 1) * (fvd_W_Pw p).real (fvd_W_surv c n) ≤
        ((n : ℝ) + 1) * (C₁ / (1 - β) * c * fvd_W_g β n) := by
      refine key.trans ((mul_le_mul_of_nonneg_left hsum hc0).trans (le_of_eq ?_))
      field_simp
    exact le_of_mul_le_mul_left this hn

/-- The walk a.s. reaches `-h`. -/
lemma fvd_W_hit_ae (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) (h : ℕ) :
    ∀ᵐ s ∂(fvd_W_Pw p), ∃ n, fvd_W_Z s n ≤ -(h : ℤ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact Filter.Eventually.of_forall fun s => ⟨0, by simp [fvd_W_Z_zero]⟩
  obtain ⟨c₀, C₀, -, -, hb⟩ := fvd_W_survival_bound p hp0 hp hT
  have hβ0 : 0 < fvd_beta p := lt_trans (by norm_num) (fvd_W_beta_gt hp0 hp)
  rw [ae_iff]
  set A := {s : ℕ → ℤ | ¬∃ n, fvd_W_Z s n ≤ -(h : ℤ)}
  have hA : ∀ n, (fvd_W_Pw p).real A ≤ C₀ * h * fvd_W_g (fvd_beta p) n := fun n =>
    le_trans (measureReal_mono (s₂ := fvd_W_surv h n) fun s hs k _ => not_le.1 fun hk => hs ⟨k, hk⟩) (hb h n hh).2
  have ht : Tendsto (fun n : ℕ => C₀ * h * fvd_W_g (fvd_beta p) n) atTop (nhds (C₀ * h * 0)) := by
    refine tendsto_const_nhds.mul ?_
    exact (tendsto_rpow_neg_atTop hβ0).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [mul_zero] at ht
  have h0 : (fvd_W_Pw p).real A ≤ 0 := ge_of_tendsto' ht hA
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)

lemma fvd_W_g_min_eq {β : ℝ} (τ M : ℕ) :
    fvd_W_g β (min τ M) = fvd_W_g β M + ∑ n ∈ Finset.range M,
      (if τ ≤ n then fvd_W_g β n - fvd_W_g β (n + 1) else 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    by_cases hτ : τ ≤ M
    · have e1 : min τ M = τ := min_eq_left hτ
      have e2 : min τ (M + 1) = τ := min_eq_left (by omega)
      rw [e1] at ih; rw [e2, if_pos hτ]
      have : fvd_W_g β M + ∑ n ∈ Finset.range M,
          (if τ ≤ n then fvd_W_g β n - fvd_W_g β (n + 1) else 0) = fvd_W_g β τ := ih.symm
      linarith
    · have e1 : min τ M = M := min_eq_right (by omega)
      have e2 : min τ (M + 1) = M + 1 := min_eq_right (by omega)
      rw [e1] at ih; rw [e2, if_neg hτ]
      linarith

/-- Negative moment of the hitting time: `E[(τ_h+1)^{-β}] ≤ C/h`. -/
theorem fvd_W_hit_negmoment (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hT : FV.Imported.ReducedWalkTail) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
      ∫⁻ s, ENNReal.ofReal (fvd_W_g (fvd_beta p) (fvd_W_hit s h)) ∂(fvd_W_Pw p) ≤
        ENNReal.ofReal (C / h) := by
  obtain ⟨q₀, hq₀, hq₀1, hq⟩ := fvd_W_hit_le_pow p hp0 hp hT
  set β := fvd_beta p
  have hβ : 1 / 2 < β := fvd_W_beta_gt hp0 hp
  have hβ0 : 0 ≤ β := by linarith
  refine ⟨1 + 1 / q₀, by positivity, fun h hh => ?_⟩
  set M := (h + 1) ^ 2
  have hb : ∀ n, 0 ≤ fvd_W_g β n - fvd_W_g β (n + 1) := fun n =>
    sub_nonneg.2 (fvd_W_g_anti hβ0 (Nat.le_succ n))
  -- pointwise bound
  have hpt : ∀ᵐ s ∂(fvd_W_Pw p), ENNReal.ofReal (fvd_W_g β (fvd_W_hit s h)) ≤
      ENNReal.ofReal (fvd_W_g β M) + ∑ n ∈ Finset.range M,
        (fvd_W_surv h n)ᶜ.indicator (fun _ => ENNReal.ofReal (fvd_W_g β n - fvd_W_g β (n + 1))) s := by
    filter_upwards [fvd_W_hit_ae p hp0 hp hT h] with s hx
    have h1 : fvd_W_g β (fvd_W_hit s h) ≤ fvd_W_g β M + ∑ n ∈ Finset.range M,
        (if fvd_W_hit s h ≤ n then fvd_W_g β n - fvd_W_g β (n + 1) else 0) := by
      rw [← fvd_W_g_min_eq]; exact fvd_W_g_anti hβ0 (min_le_left _ _)
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (fvd_W_g_pos β M).le
      (Finset.sum_nonneg fun n _ => by split_ifs <;> simp [hb n]),
      ENNReal.ofReal_sum_of_nonneg (fun n _ => by split_ifs <;> simp [hb n])]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hiff : fvd_W_hit s h ≤ n ↔ s ∈ (fvd_W_surv h n)ᶜ := by
      rw [Set.mem_compl_iff, ← fvd_W_hit_le_iff]; exact ⟨fun h' => ⟨hx, h'⟩, fun h' => h'.2⟩
    by_cases hn : fvd_W_hit s h ≤ n
    · rw [if_pos hn, Set.indicator_of_mem (hiff.1 hn)]
    · rw [if_neg hn, Set.indicator_of_notMem (fun h' => hn (hiff.2 h')), ENNReal.ofReal_zero]
  -- real bound
  have hgM : fvd_W_g β M ≤ 1 / ((h : ℝ) + 1) := by
    have hM : (((h : ℝ) + 1) ^ 2) ≤ (M : ℝ) + 1 := by simp [M]
    have h1 : (h : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ β := by
      calc (h : ℝ) + 1 = (((h : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
        _ ≤ ((M : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hM (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]) hβ.le
    unfold fvd_W_g
    rw [Real.rpow_neg (by positivity), one_div]
    exact inv_anti₀ (by positivity) h1
  have hT2 := fvd_W_telescope hβ0 hq₀ hq₀1 h M
  have hx1 : (1 - q₀ * fvd_W_g β M) ^ (h + 1) ≤ 1 := by
    have := fvd_W_g_le_one hβ0 M
    have := fvd_W_g_pos β M
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hreal : fvd_W_g β M + ∑ n ∈ Finset.range M,
      (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - q₀ * fvd_W_g β n) ^ h ≤ (1 + 1 / q₀) / h := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    have h3 : (1 - q₀ * fvd_W_g β M) ^ (h + 1) / (q₀ * ((h : ℝ) + 1)) ≤
        1 / (q₀ * ((h : ℝ) + 1)) := div_le_div_of_nonneg_right hx1 (by positivity)
    have h4 : 1 / ((h : ℝ) + 1) + 1 / (q₀ * ((h : ℝ) + 1)) = (1 + 1 / q₀) / ((h : ℝ) + 1) := by
      field_simp
    have h5 : (1 + 1 / q₀) / ((h : ℝ) + 1) ≤ (1 + 1 / q₀) / h :=
      div_le_div_of_nonneg_left (by positivity) hh' (by linarith)
    linarith
  calc ∫⁻ s, ENNReal.ofReal (fvd_W_g β (fvd_W_hit s h)) ∂(fvd_W_Pw p)
      ≤ ∫⁻ s, (ENNReal.ofReal (fvd_W_g β M) + ∑ n ∈ Finset.range M,
        (fvd_W_surv h n)ᶜ.indicator (fun _ => ENNReal.ofReal (fvd_W_g β n - fvd_W_g β (n + 1))) s)
          ∂(fvd_W_Pw p) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (fvd_W_g β M) + ∑ n ∈ Finset.range M,
        ENNReal.ofReal (fvd_W_g β n - fvd_W_g β (n + 1)) * (fvd_W_Pw p) (fvd_W_surv h n)ᶜ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_finsetSum _ (fun n _ =>
          measurable_const.indicator (fvd_W_measurableSet_surv h n).compl)]
      congr 1
      exact Finset.sum_congr rfl fun n _ =>
        lintegral_indicator_const (fvd_W_measurableSet_surv h n).compl _
    _ ≤ ENNReal.ofReal (fvd_W_g β M) + ∑ n ∈ Finset.range M,
        ENNReal.ofReal (fvd_W_g β n - fvd_W_g β (n + 1)) *
          ENNReal.ofReal ((1 - q₀ * fvd_W_g β n) ^ h) := by
      gcongr with n hn
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hq h n)
    _ = ENNReal.ofReal (fvd_W_g β M + ∑ n ∈ Finset.range M,
        (fvd_W_g β n - fvd_W_g β (n + 1)) * (1 - q₀ * fvd_W_g β n) ^ h) := by
      have hpow : ∀ n, 0 ≤ (1 - q₀ * fvd_W_g β n) := fun n => by
        have := fvd_W_g_le_one hβ0 n
        have := fvd_W_g_pos β n
        nlinarith
      rw [ENNReal.ofReal_add (fvd_W_g_pos β M).le
        (Finset.sum_nonneg fun n _ => mul_nonneg (hb n) (pow_nonneg (hpow n) h)),
        ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (hb n) (pow_nonneg (hpow n) h))]
      congr 1
      exact Finset.sum_congr rfl fun n _ => (ENNReal.ofReal_mul (hb n)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end FV
