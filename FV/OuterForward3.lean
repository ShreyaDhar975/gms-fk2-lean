import FV.OuterForward2

/-!
# FV Lemma 19 (`lem:fp-tails`), part 3: from atom time to own time

Source: `source/finite_volume_proof_reviewed.tex`, l.2163-2194 (eqs. `fp-occupation`,
`fp-weight`), l.1580-1600 (the reduced walks interleaved by fair coins).

Through the three-sequence model `fvd_W_Phi` (coins `b`, `H`-increments `y`, `C`-increments `z`;
`fvd_W_thin`), the `n`-th term of the occupation identity of `FV/OuterForward2.lean` is
`∑_{k ≤ n} P[#C-atoms among n = k] · P[T > n-k] · E[F(z_0..z_k); T > k]`
(`fvc_F_term_C`, `fvc_F_term_H`, `fvc_F_term_SC`); this is the coin interleaving of l.2181-2184.
`B` is computed in own time by `fvc_F_walkB_comp`.

`fvc_F_coin_split` replaces eq. `fp-weight` (`w_n ≍ (n+1)^{-β}`): by the Chernoff bound for the
coins, the term is at most `min(Ag(m),U) min(Ag(m),V) + 2 e^{-n/8} U V`, `m = ⌊n/4⌋`, if the two
factors are bounded by `A g` and by `U`, `V` (`g(n) = (n+1)^{-β}`); `fvc_F_coin_half` gives the
matching lower bound (at least half of the coin mass has `≥ n/4` `C`-atoms).

*Deviation.* We never form the weights `w_n` of eq. `fp-weight`; the per-`n` bounds above are what
the proof of Lemma 19 uses (only `w_n ≤ C(n+1)^{-β}` for the upper and `w_n ≥ c(n+1)^{-β}` for
the lower tail are needed, and both are replaced by these bounds).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## The three-sequence product formula -/

lemma fvc_F_cF_le (b : ℕ → Bool) (n : ℕ) : fvd_W_cF b n ≤ n := by
  have := fvd_W_R_cT_add_cF b n; omega

lemma fvc_F_meas_cF (n k : ℕ) : MeasurableSet {b : ℕ → Bool | fvd_W_cF b n = k} :=
  fvd_W_measurable_cF n (measurableSet_singleton k)

/-- `P3[y ∈ A_{n - N}, z ∈ B_N] = ∑_{k ≤ n} P[N = k] P[A_{n-k}] P[B_k]`, `N = #C-coins`. -/
lemma fvc_F_P3_split (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (n : ℕ)
    (A B : ℕ → Set (ℕ → ℤ)) (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B j)) :
    fvd_W_P3 p {ω | ω.1.2 ∈ A (n - fvd_W_cF ω.1.1 n) ∧ ω.2 ∈ B (fvd_W_cF ω.1.1 n)} =
      ∑ k ∈ Finset.range (n + 1), fvd_W_Pb {b | fvd_W_cF b n = k} * fvd_W_Pw p (A (n - k)) *
        fvd_W_Pw p (B k) := by
  have hset : {ω : ((ℕ → Bool) × (ℕ → ℤ)) × (ℕ → ℤ) |
      ω.1.2 ∈ A (n - fvd_W_cF ω.1.1 n) ∧ ω.2 ∈ B (fvd_W_cF ω.1.1 n)} =
      ⋃ k ∈ Finset.range (n + 1), ({b | fvd_W_cF b n = k} ×ˢ A (n - k)) ×ˢ B k := by
    ext ⟨⟨b, y⟩, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, by have := fvc_F_cF_le b n; omega, ⟨rfl, h1⟩, h2⟩
    · rintro ⟨k, -, ⟨rfl, h1⟩, h2⟩; exact ⟨h1, h2⟩
  rw [hset, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [fvd_W_P3, fvd_W_Pc, Measure.prod_prod, Measure.prod_prod]
  · intro k _ k' _ hkk'
    refine Set.disjoint_left.2 fun ω h1 h2 => hkk' ?_
    exact h1.1.1.symm.trans h2.1.1
  · intro k _
    exact ((fvc_F_meas_cF n k).prod (hA _)).prod (hB _)

lemma fvc_F_cT_eq (b : ℕ → Bool) (n : ℕ) : fvd_W_cT b n = n - fvd_W_cF b n := by
  have := fvd_W_R_cT_add_cF b n; omega

lemma fvc_F_cT_step (b : ℕ → Bool) (j : ℕ) :
    fvd_W_cT b (j + 1) = fvd_W_cT b j ∨ fvd_W_cT b (j + 1) = fvd_W_cT b j + 1 := by
  rw [fvd_W_cT_succ]; split_ifs <;> simp

lemma fvc_F_cFc_step (b : ℕ → Bool) (j : ℕ) :
    fvd_W_cF b (j + 1) = fvd_W_cF b j ∨ fvd_W_cF b (j + 1) = fvd_W_cF b j + 1 := by
  rw [fvd_W_cF_succ]; split_ifs <;> simp

lemma fvc_F_cT_zero (b : ℕ → Bool) : fvd_W_cT b 0 = 0 := by simp [fvd_W_cT]
lemma fvc_F_cFc_zero (b : ℕ → Bool) : fvd_W_cF b 0 = 0 := by simp [fvd_W_cF]

/-- `∀ i ≤ n, 0 ≤ s (φ i)` iff `s ∈ surv 1 (φ n)` (as `φ` takes all values in `[0, φ n]`). -/
lemma fvc_F_surv_comp (s : ℕ → ℤ) (φ : ℕ → ℕ) (h0 : φ 0 = 0)
    (hφ : ∀ j, φ (j + 1) = φ j ∨ φ (j + 1) = φ j + 1) (n : ℕ) :
    (∀ i ≤ n, 0 ≤ fvd_W_Z s (φ i)) ↔ s ∈ fvd_W_surv 1 (φ n) := by
  simp only [fvd_W_surv, Set.mem_ofPred_eq, Nat.cast_one]
  constructor
  · intro h k hk
    obtain ⟨r, -, hr, e⟩ := fvc_F_phi_ivt φ hφ (Nat.zero_le n) k (by omega) hk
    have := h r hr; rw [e] at this; omega
  · intro h i hi
    have := h (φ i) (fvc_F_phi_mono φ hφ hi); omega

lemma fvc_F_good_Phi (b : ℕ → Bool) (y z : ℕ → ℤ) (n : ℕ) :
    fvc_F_good n (fvd_W_Phi ((b, y), z)) ↔
      y ∈ fvd_W_surv 1 (fvd_W_cT b n) ∧ z ∈ fvd_W_surv 1 (fvd_W_cF b n) := by
  rw [← fvc_F_surv_comp y _ (fvc_F_cT_zero b) (fvc_F_cT_step b),
    ← fvc_F_surv_comp z _ (fvc_F_cFc_zero b) (fvc_F_cFc_step b)]
  unfold fvc_F_good
  simp only [fvd_W_SH_Phi, fvd_W_SC_Phi]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

lemma fvc_F_SH_fun (b : ℕ → Bool) (y z : ℕ → ℤ) :
    fvd_SH (fvd_W_Phi ((b, y), z)) = fun i => fvd_W_Z y (fvd_W_cT b i) :=
  funext fun i => fvd_W_SH_Phi b y z i

lemma fvc_F_SC_fun (b : ℕ → Bool) (y z : ℕ → ℤ) :
    fvd_SC (fvd_W_Phi ((b, y), z)) = fun i => fvd_W_Z z (fvd_W_cF b i) :=
  funext fun i => fvd_W_SC_Phi b y z i

lemma fvc_F_walkB_SH (b : ℕ → Bool) (y z : ℕ → ℤ) (n : ℕ) :
    fvc_walkB (fvd_SH (fvd_W_Phi ((b, y), z))) n = fvc_walkB (fvd_W_Z y) (fvd_W_cT b n) := by
  rw [fvc_F_SH_fun]
  exact fvc_F_walkB_comp (fvd_W_Z y) _ (fvc_F_cT_zero b) (fvc_F_cT_step b) n

lemma fvc_F_walkB_SC (b : ℕ → Bool) (y z : ℕ → ℤ) (n : ℕ) :
    fvc_walkB (fvd_SC (fvd_W_Phi ((b, y), z))) n = fvc_walkB (fvd_W_Z z) (fvd_W_cF b n) := by
  rw [fvc_F_SC_fun]
  exact fvc_F_walkB_comp (fvd_W_Z z) _ (fvc_F_cFc_zero b) (fvc_F_cFc_step b) n

/-! ## The own-time quantities -/

/-- `P[T > j]`. -/
def fvc_F_h (p : unitInterval) (j : ℕ) : ℝ := (fvd_W_Pw p).real (fvd_W_surv 1 j)

/-- The event `{T > k, B(S_0,…,S_k) > x}`. -/
def fvc_F_EB (x : ℝ) (k : ℕ) : Set (ℕ → ℤ) :=
  fvd_W_surv 1 k ∩ {z | x < ((fvc_walkB (fvd_W_Z z) k : ℤ) : ℝ)}

/-- The event `{T > k, S_k > x}`. -/
def fvc_F_EC (x : ℝ) (k : ℕ) : Set (ℕ → ℤ) := fvd_W_surv 1 k ∩ {z | x < ((fvd_W_Z z k : ℤ) : ℝ)}

lemma fvc_F_meas_Z (k : ℕ) (P : ℤ → Prop) : MeasurableSet {z : ℕ → ℤ | P (fvd_W_Z z k)} :=
  fvd_W_measurable_Z k (Set.to_countable {i : ℤ | P i}).measurableSet

lemma fvc_F_meas_walkB (k : ℕ) (P : ℤ → Prop) :
    MeasurableSet {z : ℕ → ℤ | P (fvc_walkB (fvd_W_Z z) k)} := by
  have hm : Measurable fun z : ℕ → ℤ => fvc_walkB (fvd_W_Z z) k := by
    have : (fun z : ℕ → ℤ => fvc_walkB (fvd_W_Z z) k) =
        (fun v : Fin (k + 1) → ℤ => fvc_walkB (fun i => if h : i < k + 1 then v ⟨i, h⟩ else 0) k) ∘
          (fun z i => fvd_W_Z z i.1) := by
      funext z
      simp only [Function.comp]
      refine fvc_F_walkB_local' (fvd_W_Z z) _ k fun i hi => ?_
      simp [show i < k + 1 by omega]
    rw [this]
    exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun i => fvd_W_measurable_Z _)
  exact hm (Set.to_countable {i : ℤ | P i}).measurableSet

lemma fvc_F_meas_EB (x : ℝ) (k : ℕ) : MeasurableSet (fvc_F_EB x k) :=
  (fvd_W_measurableSet_surv 1 k).inter (fvc_F_meas_walkB k fun i => x < ((i : ℤ) : ℝ))

lemma fvc_F_meas_EC (x : ℝ) (k : ℕ) : MeasurableSet (fvc_F_EC x k) :=
  (fvd_W_measurableSet_surv 1 k).inter (fvc_F_meas_Z k fun i => x < ((i : ℤ) : ℝ))

/-- General own-time formula for an occupation term. -/
lemma fvc_F_term_gen (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)]
    {Ψ : ℕ → (ℕ → Bool × ℤ) → Prop} (hΨ : fvc_F_Local Ψ) (n : ℕ)
    (A B : ℕ → Set (ℕ → ℤ)) (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B j))
    (hiff : ∀ b y z, (fvc_F_good n (fvd_W_Phi ((b, y), z)) ∧ Ψ n (fvd_W_Phi ((b, y), z))) ↔
      (y ∈ A (n - fvd_W_cF b n) ∧ z ∈ B (fvd_W_cF b n))) :
    (fvc_F_Q p {a | fvc_F_good n a ∧ Ψ n a}).toReal =
      ∑ k ∈ Finset.range (n + 1), (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal *
        (fvd_W_Pw p (A (n - k))).toReal * (fvd_W_Pw p (B k)).toReal := by
  rw [fvc_F_Q, fvd_W_P_eq p (fvc_F_meas_set hΨ n)]
  have hset : fvd_W_Phi ⁻¹' {a | fvc_F_good n a ∧ Ψ n a} =
      {ω | ω.1.2 ∈ A (n - fvd_W_cF ω.1.1 n) ∧ ω.2 ∈ B (fvd_W_cF ω.1.1 n)} := by
    ext ⟨⟨b, y⟩, z⟩
    exact hiff b y z
  rw [hset, fvc_F_P3_split p n A B hA hB, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  · intro k _
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (measure_ne_top _ _)

/-- Term for `B^C > x`. -/
lemma fvc_F_term_C (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (x : ℝ) (n : ℕ) :
    (fvc_F_Q p {a | fvc_F_good n a ∧ x < ((fvc_walkB (fvd_SC a) n : ℤ) : ℝ)}).toReal =
      ∑ k ∈ Finset.range (n + 1), (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal *
        fvc_F_h p (n - k) * (fvd_W_Pw p (fvc_F_EB x k)).toReal := by
  have hΨ : fvc_F_Local fun n a => x < ((fvc_walkB (fvd_SC a) n : ℤ) : ℝ) := by
    intro n a a' h
    change x < ((fvc_walkB (fvd_Swalk a false) n : ℤ) : ℝ) ↔
      x < ((fvc_walkB (fvd_Swalk a' false) n : ℤ) : ℝ)
    rw [fvc_F_walkB_local n a a' h false]
  refine fvc_F_term_gen p hΨ n (fun j => fvd_W_surv 1 j) (fvc_F_EB x)
    (fun j => fvd_W_measurableSet_surv 1 j) (fvc_F_meas_EB x) fun b y z => ?_
  rw [fvc_F_good_Phi, fvc_F_walkB_SC, ← fvc_F_cT_eq]
  simp only [fvc_F_EB, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Term for `B^H > x`. -/
lemma fvc_F_term_H (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (x : ℝ) (n : ℕ) :
    (fvc_F_Q p {a | fvc_F_good n a ∧ x < ((fvc_walkB (fvd_SH a) n : ℤ) : ℝ)}).toReal =
      ∑ k ∈ Finset.range (n + 1), (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal *
        (fvd_W_Pw p (fvc_F_EB x (n - k))).toReal * fvc_F_h p k := by
  have hΨ : fvc_F_Local fun n a => x < ((fvc_walkB (fvd_SH a) n : ℤ) : ℝ) := by
    intro n a a' h
    change x < ((fvc_walkB (fvd_Swalk a true) n : ℤ) : ℝ) ↔
      x < ((fvc_walkB (fvd_Swalk a' true) n : ℤ) : ℝ)
    rw [fvc_F_walkB_local n a a' h true]
  refine fvc_F_term_gen p hΨ n (fvc_F_EB x) (fun j => fvd_W_surv 1 j)
    (fvc_F_meas_EB x) (fun j => fvd_W_measurableSet_surv 1 j) fun b y z => ?_
  rw [fvc_F_good_Phi, fvc_F_walkB_SH, ← fvc_F_cT_eq]
  simp only [fvc_F_EB, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- Term for `C_1 = S^C_n > x`. -/
lemma fvc_F_term_SC (p : unitInterval) [IsProbabilityMeasure (fvd_stepLaw p)] (x : ℝ) (n : ℕ) :
    (fvc_F_Q p {a | fvc_F_good n a ∧ fvc_F_PsiC x n a}).toReal =
      ∑ k ∈ Finset.range (n + 1), (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal *
        fvc_F_h p (n - k) * (fvd_W_Pw p (fvc_F_EC x k)).toReal := by
  refine fvc_F_term_gen p (fvc_F_PsiC_local x) n (fun j => fvd_W_surv 1 j) (fvc_F_EC x)
    (fun j => fvd_W_measurableSet_surv 1 j) (fvc_F_meas_EC x) fun b y z => ?_
  rw [fvc_F_good_Phi, ← fvc_F_cT_eq]
  simp only [fvc_F_PsiC, fvd_W_SC_Phi, fvc_F_EC, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-! ## Coin bounds -/

lemma fvc_F_sum_P_ite (n : ℕ) (T : ℕ → Prop) [DecidablePred T] :
    ∑ k ∈ Finset.range (n + 1), (if T k then (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal else 0) =
      (fvd_W_Pb {b | T (fvd_W_cF b n)}).toReal := by
  rw [← Finset.sum_filter]
  have := sum_measureReal_preimage_singleton (μ := fvd_W_Pb)
    ((Finset.range (n + 1)).filter T) (f := fun b => fvd_W_cF b n)
    (fun k _ => fvc_F_meas_cF n k)
  simp only [measureReal_def] at this
  refine this.trans ?_
  congr 2
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.coe_filter, Finset.mem_range,
    Set.mem_setOf_eq]
  have := fvc_F_cF_le b n
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma fvc_F_exp_bound (n m : ℕ) (hm : 4 * m ≤ n) (hn : 0 < n) :
    exp (-((n : ℝ) - 2 * m) ^ 2 / (2 * n)) ≤ exp (-(n : ℝ) / 8) := by
  apply exp_le_exp.2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : (4 : ℝ) * m ≤ n := by exact_mod_cast hm
  have hd : (n : ℝ) / 2 ≤ n - 2 * m := by linarith
  have hsq : ((n : ℝ) / 2) ^ 2 ≤ ((n : ℝ) - 2 * m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hd 2
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- Chernoff: few `C`-coins. -/
lemma fvc_F_coin_low (n : ℕ) :
    (fvd_W_Pb {b | fvd_W_cF b n ≤ n / 4}).toReal ≤ exp (-(n : ℝ) / 8) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, zero_div, exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  exact (fvd_W_chernoff_le n (n / 4) (by omega)).trans
    (fvc_F_exp_bound n (n / 4) (by omega) hn)

/-- Chernoff: many `C`-coins. -/
lemma fvc_F_coin_high (n : ℕ) :
    (fvd_W_Pb {b | n - n / 4 ≤ fvd_W_cF b n}).toReal ≤ exp (-(n : ℝ) / 8) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, zero_div, exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  refine (fvd_W_chernoff_ge n (n - n / 4) (by omega)).trans ?_
  have e : (2 * ((n - n / 4 : ℕ) : ℝ) - n) = (n : ℝ) - 2 * ((n / 4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; ring
  rw [e]
  exact fvc_F_exp_bound n (n / 4) (by omega) hn

/-- **Coin split** (replaces eq. `fp-weight`, upper half). -/
lemma fvc_F_coin_split {β A U V : ℝ} (hβ : 0 ≤ β) (hA : 0 ≤ A) (u v : ℕ → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j) (huU : ∀ j, u j ≤ U) (hvV : ∀ j, v j ≤ V)
    (huA : ∀ j, u j ≤ A * fvd_W_g β j) (hvA : ∀ j, v j ≤ A * fvd_W_g β j) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal * u (n - k) * v k ≤
      min (A * fvd_W_g β (n / 4)) U * min (A * fvd_W_g β (n / 4)) V +
        2 * exp (-(n : ℝ) / 8) * (U * V) := by
  set m := n / 4
  set P : ℕ → ℝ := fun k => (fvd_W_Pb {b | fvd_W_cF b n = k}).toReal
  set cm := min (A * fvd_W_g β m) U * min (A * fvd_W_g β m) V
  have hU : 0 ≤ U := (hu0 0).trans (huU 0)
  have hV : 0 ≤ V := (hv0 0).trans (hvV 0)
  have hP0 : ∀ k, 0 ≤ P k := fun k => ENNReal.toReal_nonneg
  have hterm : ∀ k ∈ Finset.range (n + 1), P k * u (n - k) * v k ≤
      P k * cm + U * V * ((if k ≤ m then P k else 0) + (if n - m ≤ k then P k else 0)) := by
    intro k hk
    by_cases hmid : m < k ∧ k < n - m
    · have h1 : u (n - k) ≤ min (A * fvd_W_g β m) U :=
        le_min ((huA _).trans (mul_le_mul_of_nonneg_left
          (fvd_W_g_anti hβ (by omega)) hA)) (huU _)
      have h2 : v k ≤ min (A * fvd_W_g β m) V :=
        le_min ((hvA _).trans (mul_le_mul_of_nonneg_left
          (fvd_W_g_anti hβ (by omega)) hA)) (hvV _)
      have : P k * u (n - k) * v k ≤ P k * cm := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hv0 _) (le_min
          (by have := fvd_W_g_pos β m; positivity) hU)) (hP0 k)
      have : 0 ≤ U * V * ((if k ≤ m then P k else 0) + (if n - m ≤ k then P k else 0)) := by
        have := hP0 k; split_ifs <;> positivity
      linarith
    · have hcm : 0 ≤ P k * cm := mul_nonneg (hP0 k) (mul_nonneg
        (le_min (by have := fvd_W_g_pos β m; positivity) hU)
        (le_min (by have := fvd_W_g_pos β m; positivity) hV))
      have hb : P k * u (n - k) * v k ≤ P k * (U * V) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (huU _) (hvV _) (hv0 _) hU) (hP0 k)
      have : P k ≤ (if k ≤ m then P k else 0) + (if n - m ≤ k then P k else 0) := by
        have := hP0 k
        by_cases h1 : k ≤ m
        · rw [if_pos h1]; split_ifs <;> linarith
        · have h2 : n - m ≤ k := by omega
          rw [if_neg h1, if_pos h2]; linarith
      nlinarith [mul_nonneg hU hV]
  refine (Finset.sum_le_sum hterm).trans ?_
  have q1 : ∑ k ∈ Finset.range (n + 1), (if k ≤ m then P k else 0) =
      (fvd_W_Pb {b | fvd_W_cF b n ≤ m}).toReal := fvc_F_sum_P_ite n (· ≤ m)
  have q2 : ∑ k ∈ Finset.range (n + 1), (if n - m ≤ k then P k else 0) =
      (fvd_W_Pb {b | n - m ≤ fvd_W_cF b n}).toReal := fvc_F_sum_P_ite n (n - m ≤ ·)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, q1, q2]
  have hsum : ∑ k ∈ Finset.range (n + 1), P k ≤ 1 := by
    have := fvc_F_sum_P_ite n (fun _ => True)
    simp only [if_true, Set.setOf_true, measure_univ, ENNReal.toReal_one] at this
    exact this.le
  have hcm0 : 0 ≤ cm := mul_nonneg
    (le_min (by have := fvd_W_g_pos β m; positivity) hU)
    (le_min (by have := fvd_W_g_pos β m; positivity) hV)
  have e1 := fvc_F_coin_low n
  have e2 := fvc_F_coin_high n
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  have : ∑ k ∈ Finset.range (n + 1), P k * cm ≤ cm := by
    rw [← Finset.sum_mul]; nlinarith
  nlinarith

/-- **Coin lower bound**: at least half of the coin mass has `≥ M` `C`-coins if `4M ≤ n`,
`n ≥ 8`. -/
lemma fvc_F_coin_half (n M : ℕ) (hM : 4 * M ≤ n) (h8 : 8 ≤ n) :
    1 / 2 ≤ (fvd_W_Pb {b | M ≤ fvd_W_cF b n}).toReal := by
  have hc : {b : ℕ → Bool | M ≤ fvd_W_cF b n} = {b | fvd_W_cF b n < M}ᶜ := by
    ext b; simp
  rw [hc, ← measureReal_def, probReal_compl_eq_one_sub
    (show MeasurableSet {b : ℕ → Bool | fvd_W_cF b n < M} from
      fvd_W_measurable_cF n measurableSet_Iio)]
  have hsub : (fvd_W_Pb {b | fvd_W_cF b n < M}).toReal ≤
      (fvd_W_Pb {b | fvd_W_cF b n ≤ n / 4}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun b hb => by
      simp only [Set.mem_ofPred_eq] at hb ⊢; omega)
  have h1 := fvc_F_coin_low n
  have h2 : exp (-(n : ℝ) / 8) ≤ exp (-1) :=
    exp_le_exp.2 (by have : (8 : ℝ) ≤ n := by exact_mod_cast h8
                     linarith)
  have h3 : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
  rw [measureReal_def]
  linarith

end FV
