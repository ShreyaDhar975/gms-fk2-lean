import FV.OuterRightProb2

/-!
# FV §6.3, Prop. 20 (probabilistic half), part 3: tightness of `∑_{i ≤ K_N^+} (B_i + Q_i)`

Source: `source/finite_volume_proof_reviewed.tex`, l.2296-2346.

* `fvc_P_sum_rpow`: `∑_{t=1}^{n} t^{-γ} ≤ n^{1-γ}/(1-γ)` for `0 < γ < 1`.
* **eq. `fp-sum-tail`** (`fvc_P_sum_tail`): with `Z_i = B_i 1{τ_i exists}`,
  `P[∑_{i ≤ r} Z_i > x] ≤ r (C x^{-γ} (1 + 1/(1-γ)) + 1/x)` for `x ≥ 1` (truncation at `⌊x⌋`
  and Markov's inequality applied to `∑_i ∑_{t < ⌊x⌋} 1{Z_i > t}`).
* **eq. `fp-number-tight`** (`fvc_P_number_bound`): the paper's bound
  `P[max_{i ≤ r} C_i ≤ y, τ_r exists] ≤ (1 - c y^{-γ})^r ≤ exp(-c r y^{-γ})`.
* The maximal inequality for the simple random walk `A_j = cntW(X_1 ⋯ X_j)` is the Azuma bound
  `Sheffield.Proved.Cbound` (already in the Sheffield library), `P[max_{j ≤ N} |A_j| ≥ R√N] ≤
  2 e^{-R+1/2}`.
* `fvc_P_inclusion`: the deterministic combination of eqs. `fp-simple-walk`,
  `fp-boundary-sum-tight`, `fp-order-sum-tight`.
* **Main theorem** `fvc_fp_blocksum_tight`.

Deviation (simplification of the route): instead of first proving tightness of `K_N^+` and then
combining, we bound directly: on `{max_{j≤N}|A_j| < R√N}`, any `r` with `τ_r ≤ N` has
`∑_{i≤r} Q_i = -A_{τ_r} < R√N`; if `r ≥ r_0 = ⌈a N^{γ/2}⌉` then all `C_i ≤ R√N` for `i ≤ r_0`
(probability `≤ exp(-c a R^{-γ})`), and if `r < r_0` then `∑_{i ≤ r_0} Z_i > (A - R)√N`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

noncomputable section

namespace FV

/-! ## An elementary sum bound -/

lemma fvc_P_rpow_diff {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {t : ℝ} (ht : 1 ≤ t) :
    (1 - γ) * t ^ (-γ) ≤ t ^ (1 - γ) - (t - 1) ^ (1 - γ) := by
  have ht0 : 0 < t := by linarith
  have hs : -1 ≤ -1 / t := by
    rw [neg_div, neg_le_neg_iff, div_le_one ht0]; exact ht
  have hb := rpow_one_add_le_one_add_mul_self hs (show (0 : ℝ) ≤ 1 - γ by linarith)
    (show 1 - γ ≤ 1 by linarith)
  have e1 : t - 1 = t * (1 + -1 / t) := by field_simp; ring
  have e2 : (t - 1) ^ (1 - γ) = t ^ (1 - γ) * (1 + -1 / t) ^ (1 - γ) := by
    rw [e1, Real.mul_rpow ht0.le (by linarith [hs])]
  have e3 : t ^ (1 - γ) = t * t ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_one]
  have hpos : 0 < t ^ (1 - γ) := Real.rpow_pos_of_pos ht0 _
  have h4 : t ^ (1 - γ) * (1 + -1 / t) ^ (1 - γ) ≤ t ^ (1 - γ) * (1 + (1 - γ) * (-1 / t)) :=
    mul_le_mul_of_nonneg_left hb hpos.le
  have e4 : t ^ (1 - γ) * (1 + (1 - γ) * (-1 / t)) = t ^ (1 - γ) - (1 - γ) * t ^ (-γ) := by
    rw [e3]; field_simp; ring
  rw [e2]; linarith

lemma fvc_P_sum_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, ((t : ℝ) + 1) ^ (-γ) ≤ (n : ℝ) ^ (1 - γ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  induction n with
  | zero => simp [Real.zero_rpow h1γ.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hd := fvc_P_rpow_diff hγ0 hγ1 (t := (n : ℝ) + 1) (by linarith [n.cast_nonneg (α := ℝ)])
    rw [add_sub_cancel_right] at hd
    push_cast
    rw [le_div_iff₀ h1γ] at ih ⊢
    rw [add_mul]; nlinarith

/-! ## eq. `fp-sum-tail` -/

/-- `Z_i = B_i 1{τ_i exists}` (as a natural number; `B_i ≥ 0`). -/
def fvc_P_Z (X : Seq) (i : ℕ) : ℕ := if fvc_tauOK X i then (fvc_blkB X i).toNat else 0

lemma fvc_P_Z_eq {X : Seq} {i : ℕ} (h : fvc_tauOK X i) :
    (fvc_P_Z X i : ℝ) = (fvc_blkB X i : ℝ) := by
  have h0 := fvc_P_blkB_nonneg X i
  simp only [fvc_P_Z, if_pos h]
  have : ((fvc_blkB X i).toNat : ℤ) = fvc_blkB X i := Int.toNat_of_nonneg h0
  exact_mod_cast this

lemma fvc_P_Z_tail (p : unitInterval) {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (hi : 1 ≤ i) :
    ∃ T, MeasurableSet T ∧ {X | x < (fvc_P_Z X i : ℝ)} ⊆ T ∧ mu p T ≤ mu p (fvc_P_SB x) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨T, hT, hsub, hmu⟩ := fvc_P_B_marginal p x hx k
  refine ⟨T, hT, ?_, hmu⟩
  intro X hX
  simp only [Set.mem_setOf_eq] at hX
  apply hsub
  by_cases h : fvc_tauOK X (k + 1)
  · exact ⟨h, by rw [← fvc_P_Z_eq h]; exact hX⟩
  · simp only [fvc_P_Z, if_neg h, Nat.cast_zero] at hX; linarith

lemma fvc_P_SB_le {p : unitInterval} {C γ : ℝ}
    (hB : ∀ x : ℝ, 1 ≤ x → (mu p {X | x < (fvc_blkB X 1 : ℝ)}).toReal ≤ C * x ^ (-γ))
    {x : ℝ} (hx : 1 ≤ x) : mu p (fvc_P_SB x) ≤ ENNReal.ofReal (C * x ^ (-γ)) :=
  (measure_mono (s := fvc_P_SB x) (t := {X | x < (fvc_blkB X 1 : ℝ)})
    fun X hX => hX.2).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (le_trans ENNReal.toReal_nonneg (hB x hx))).2 (hB x hx))

lemma fvc_P_sum_SB {p : unitInterval} {C γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hC : 0 ≤ C)
    (hB : ∀ x : ℝ, 1 ≤ x → (mu p {X | x < (fvc_blkB X 1 : ℝ)}).toReal ≤ C * x ^ (-γ))
    (M : ℕ) :
    ∑ t ∈ Finset.range M, mu p (fvc_P_SB t) ≤
      ENNReal.ofReal (1 + C * (M : ℝ) ^ (1 - γ) / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  rcases M with _ | n
  · simp
  · rw [Finset.sum_range_succ']
    have hs : ∑ t ∈ Finset.range n, mu p (fvc_P_SB ((t + 1 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (C * ((n + 1 : ℕ) : ℝ) ^ (1 - γ) / (1 - γ)) := by
      calc ∑ t ∈ Finset.range n, mu p (fvc_P_SB ((t + 1 : ℕ) : ℝ))
          ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (C * ((t : ℝ) + 1) ^ (-γ)) :=
            Finset.sum_le_sum fun t _ => by
              have := fvc_P_SB_le hB (x := ((t + 1 : ℕ) : ℝ)) (by push_cast; linarith [t.cast_nonneg (α := ℝ)])
              push_cast at this ⊢; exact this
        _ = ENNReal.ofReal (∑ t ∈ Finset.range n, C * ((t : ℝ) + 1) ^ (-γ)) :=
            (ENNReal.ofReal_sum_of_nonneg fun t _ => by positivity).symm
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [← Finset.mul_sum, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ((fvc_P_sum_rpow hγ0 hγ1 n).trans ?_) hC
            apply div_le_div_of_nonneg_right _ h1γ.le
            exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) h1γ.le
    calc _ ≤ ENNReal.ofReal (C * ((n + 1 : ℕ) : ℝ) ^ (1 - γ) / (1 - γ)) + ENNReal.ofReal 1 :=
          add_le_add hs (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) zero_le_one, add_comm]

/-- **eq. `fp-sum-tail`** (truncation and Markov). -/
theorem fvc_P_sum_tail (p : unitInterval) {C γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hC : 0 ≤ C)
    (hB : ∀ x : ℝ, 1 ≤ x → (mu p {X | x < (fvc_blkB X 1 : ℝ)}).toReal ≤ C * x ^ (-γ))
    {x : ℝ} (hx : 1 ≤ x) (r : ℕ) :
    mu p {X | x < ∑ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ)} ≤
      ENNReal.ofReal (r * (C * x ^ (-γ) * (1 + 1 / (1 - γ)) + 1 / x)) := by
  have hx0 : 0 < x := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  set M := ⌊x⌋₊ with hM
  have hT : ∀ (i : ℕ) (t : ℝ), ∃ T : Set Seq, MeasurableSet T ∧ (1 ≤ i → 0 ≤ t →
      {X | t < (fvc_P_Z X i : ℝ)} ⊆ T ∧ mu p T ≤ mu p (fvc_P_SB t)) := by
    intro i t
    by_cases h : 1 ≤ i ∧ 0 ≤ t
    · obtain ⟨T, h1, h2, h3⟩ := fvc_P_Z_tail p h.2 h.1
      exact ⟨T, h1, fun _ _ => ⟨h2, h3⟩⟩
    · exact ⟨∅, MeasurableSet.empty, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose T hTm hTp using hT
  set F : Seq → ℝ≥0∞ := fun X =>
    ∑ i ∈ Finset.Icc 1 r, ∑ t ∈ Finset.range M, (T i (t : ℝ)).indicator 1 X with hFdef
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun t _ => measurable_const.indicator (hTm i t)
  have hsub : {X | x < ∑ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ)} ⊆
      (⋃ i ∈ Finset.Icc 1 r, T i x) ∪ {X | ENNReal.ofReal x ≤ F X} := by
    intro X hX
    by_cases hbig : ∃ i ∈ Finset.Icc 1 r, x < (fvc_P_Z X i : ℝ)
    · obtain ⟨i, hi, hxi⟩ := hbig
      left; simp only [Set.mem_iUnion]
      exact ⟨i, hi, (hTp i x (Finset.mem_Icc.1 hi).1 hx0.le).1 hxi⟩
    · right
      push_neg at hbig
      have key : ∀ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ≥0∞) ≤
          ∑ t ∈ Finset.range M, (T i (t : ℝ)).indicator 1 X := by
        intro i hi
        have hZM : fvc_P_Z X i ≤ M := Nat.le_floor (hbig i hi)
        have e : (fvc_P_Z X i : ℝ≥0∞) =
            ∑ t ∈ Finset.range M, if t < fvc_P_Z X i then (1 : ℝ≥0∞) else 0 := by
          rw [Finset.sum_boole]
          congr 1
          have : (Finset.range M).filter (fun t => t < fvc_P_Z X i) = Finset.range (fvc_P_Z X i) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [this, Finset.card_range]
        rw [e]
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with htz
        · have : X ∈ T i (t : ℝ) := (hTp i t (Finset.mem_Icc.1 hi).1 (Nat.cast_nonneg t)).1
            (by simp only [Set.mem_setOf_eq]; exact_mod_cast htz)
          simp [Set.indicator_of_mem this]
        · exact bot_le
      show ENNReal.ofReal x ≤ F X
      calc ENNReal.ofReal x ≤ ENNReal.ofReal (∑ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ)) :=
            ENNReal.ofReal_le_ofReal hX.le
        _ = ∑ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ≥0∞) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]; simp
        _ ≤ F X := Finset.sum_le_sum key
  have hbig : ∑ i ∈ Finset.Icc 1 r, mu p (T i x) ≤ ENNReal.ofReal (r * (C * x ^ (-γ))) := by
    calc ∑ i ∈ Finset.Icc 1 r, mu p (T i x)
        ≤ ∑ i ∈ Finset.Icc 1 r, ENNReal.ofReal (C * x ^ (-γ)) := Finset.sum_le_sum fun i hi =>
          ((hTp i x (Finset.mem_Icc.1 hi).1 hx0.le).2).trans (fvc_P_SB_le hB hx)
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg r), ENNReal.ofReal_natCast]
  have hint : ∫⁻ X, F X ∂(mu p) ≤ ENNReal.ofReal (r * (1 + C * x ^ (1 - γ) / (1 - γ))) := by
    simp only [hFdef]
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun (t : ℕ) _ =>
      measurable_one.indicator (hTm i (t : ℝ))]
    calc ∑ i ∈ Finset.Icc 1 r, ∫⁻ X, ∑ t ∈ Finset.range M, (T i (t : ℝ)).indicator 1 X ∂(mu p)
        = ∑ i ∈ Finset.Icc 1 r, ∑ t ∈ Finset.range M, mu p (T i (t : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_finsetSum _ fun (t : ℕ) _ => measurable_one.indicator (hTm i (t : ℝ))]
          exact Finset.sum_congr rfl fun t _ => lintegral_indicator_one (hTm i t)
      _ ≤ ∑ i ∈ Finset.Icc 1 r, ENNReal.ofReal (1 + C * x ^ (1 - γ) / (1 - γ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (Finset.sum_le_sum fun (t : ℕ) _ =>
            (hTp i (t : ℝ) (Finset.mem_Icc.1 hi).1 (Nat.cast_nonneg t)).2).trans
            ((fvc_P_sum_SB hγ0 hγ1 hC hB M).trans (ENNReal.ofReal_le_ofReal ?_))
          have : (M : ℝ) ^ (1 - γ) ≤ x ^ (1 - γ) :=
            Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0.le) h1γ.le
          have : C * (M : ℝ) ^ (1 - γ) / (1 - γ) ≤ C * x ^ (1 - γ) / (1 - γ) := by gcongr
          linarith
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg r), ENNReal.ofReal_natCast]
  have hmark : mu p {X | ENNReal.ofReal x ≤ F X} ≤
      ENNReal.ofReal (r * (1 + C * x ^ (1 - γ) / (1 - γ)) / x) := by
    refine (meas_ge_le_lintegral_div hFm.aemeasurable (ENNReal.ofReal_pos.2 hx0).ne'
      ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos hx0]
    exact ENNReal.div_le_div_right hint _
  have halg : r * (C * x ^ (-γ)) + r * (1 + C * x ^ (1 - γ) / (1 - γ)) / x =
      r * (C * x ^ (-γ) * (1 + 1 / (1 - γ)) + 1 / x) := by
    have e3 : x ^ (1 - γ) = x * x ^ (-γ) := by
      rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
    rw [e3]; field_simp; ring
  calc mu p {X | x < ∑ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ)}
      ≤ mu p (⋃ i ∈ Finset.Icc 1 r, T i x) + mu p {X | ENNReal.ofReal x ≤ F X} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (r * (C * x ^ (-γ))) +
          ENNReal.ofReal (r * (1 + C * x ^ (1 - γ) / (1 - γ)) / x) :=
        add_le_add ((measure_biUnion_finset_le _ _).trans hbig) hmark
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), halg]

/-! ## eq. `fp-number-tight` -/

/-- `P[τ_r exists, C_i ≤ y ∀ i ≤ r] ≤ (1 - c y^{-γ})^r ≤ exp(-c r y^{-γ})`. -/
theorem fvc_P_number_bound (p : unitInterval) {c γ : ℝ}
    (hCl : ∀ x : ℝ, 1 ≤ x → c * x ^ (-γ) ≤ (mu p {X | x < (fvc_blkCnt X 1 .C : ℝ)}).toReal)
    (hc : 0 < c) {y : ℝ} (hy : 1 ≤ y) (r : ℕ) :
    mu p (fvc_P_Ev y r) ≤ ENNReal.ofReal (Real.exp (-(c * y ^ (-γ) * r))) := by
  set u := c * y ^ (-γ)
  have hu0 : 0 ≤ u := by positivity
  have hA : ENNReal.ofReal u ≤ mu p {X | y < (fvc_blkCnt X 1 .C : ℝ)} :=
    ENNReal.ofReal_le_of_le_toReal (hCl y hy)
  have hu1 : u ≤ 1 := ENNReal.ofReal_le_one.1 (hA.trans prob_le_one)
  have hE1 : mu p (fvc_P_Ev y 1) ≤ ENNReal.ofReal (1 - u) := by
    have := ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) (fvc_P_mu_Ev_one_add p y)
    refine this.trans ((tsub_le_tsub_left hA 1).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_sub 1 hu0, ENNReal.ofReal_one]
  rw [fvc_P_mu_Ev]
  calc mu p (fvc_P_Ev y 1) ^ r ≤ ENNReal.ofReal (1 - u) ^ r := by gcongr
    _ = ENNReal.ofReal ((1 - u) ^ r) := (ENNReal.ofReal_pow (by linarith) r).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
        calc (1 - u) ^ r ≤ Real.exp (-u) ^ r := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-! ## The deterministic combination -/

lemma fvc_P_inclusion {X : Seq} {N r r0 : ℕ} {R A : ℝ}
    (h1 : fvc_tauOK X r) (h2 : fvc_tau X r ≤ N)
    (h3 : A * Real.sqrt N < ∑ i ∈ Finset.Icc 1 r, ((fvc_blkB X i : ℝ) + fvc_blkQ X i)) :
    (∃ j ≤ N, R * Real.sqrt N ≤ |Sheffield.Proved.Wk j X|) ∨ X ∈ fvc_P_Ev (R * Real.sqrt N) r0 ∨
      (A - R) * Real.sqrt N < ∑ i ∈ Finset.Icc 1 r0, (fvc_P_Z X i : ℝ) := by
  by_cases hG : ∃ j ≤ N, R * Real.sqrt N ≤ |Sheffield.Proved.Wk j X|
  · exact Or.inl hG
  right
  push_neg at hG
  have hW : Sheffield.Proved.Wk (fvc_tau X r) X = -∑ i ∈ Finset.Icc 1 r, (fvc_blkQ X i : ℝ) := by
    unfold Sheffield.Proved.Wk
    rw [fvc_P_walk_identity h1]; push_cast; rfl
  have hQ : ∑ i ∈ Finset.Icc 1 r, (fvc_blkQ X i : ℝ) < R * Real.sqrt N := by
    have := hG _ h2; rw [hW, abs_neg] at this
    exact (le_abs_self _).trans_lt this
  have hQnn : ∀ i, (0 : ℝ) ≤ fvc_blkQ X i := fun i => by
    have := fvc_P_blkQ_pos X i; exact_mod_cast (show (0 : ℤ) ≤ fvc_blkQ X i by omega)
  by_cases hr : r0 ≤ r
  · left
    refine ⟨fvc_P_tauOK_mono hr h1, fun i hi => ?_⟩
    have hi' : i ∈ Finset.Icc 1 r := by simp only [Finset.mem_Icc] at hi ⊢; omega
    have hCQ : (fvc_blkCnt X i .C : ℝ) < fvc_blkQ X i := by exact_mod_cast fvc_P_blkCnt_le_Q X i
    have := Finset.single_le_sum (fun j _ => hQnn j) hi'
    linarith
  · right
    have hBZ : ∑ i ∈ Finset.Icc 1 r, (fvc_blkB X i : ℝ) = ∑ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ) :=
      Finset.sum_congr rfl fun i hi =>
        (fvc_P_Z_eq (fvc_P_tauOK_mono (Finset.mem_Icc.1 hi).2 h1)).symm
    have hsub : ∑ i ∈ Finset.Icc 1 r, (fvc_P_Z X i : ℝ) ≤ ∑ i ∈ Finset.Icc 1 r0, (fvc_P_Z X i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
        fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_add_distrib] at h3
    linarith

/-! ## The main theorem -/

/-- **Prop. 20, probabilistic half** (eqs. `fp-boundary-sum-tight`, `fp-order-sum-tight`):
`N^{-1/2} ∑_{i ≤ K_N^+} (B_i + Q_i)` is tight, uniformly over all completed blocks
`r` with `τ_r ≤ N`. -/
theorem fvc_fp_blocksum_tight {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (hFp : fvc_StmtFpTails p) :
    ∀ ε > 0, ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
      mu p {X | ∃ r : ℕ, fvc_tauOK X r ∧ fvc_tau X r ≤ N ∧
        A * Real.sqrt N < ∑ i ∈ Finset.Icc 1 r, ((fvc_blkB X i : ℝ) + fvc_blkQ X i)} ≤
        ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨C, c, hC, hc, hF⟩ := hFp
  set γ := fvc_gamma p with hγdef
  have hβ1 := fvd_W_beta_gt hp0 hp
  have hβ2 := fvd_W_beta_lt hp0 hp
  have hγ0 : 0 < γ := by
    have : 1 / fvd_beta p < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    simp only [hγdef, fvc_gamma]; linarith
  have hγ1 : γ < 1 := by
    have : 1 < 1 / fvd_beta p := by rw [lt_div_iff₀ (by linarith)]; linarith
    simp only [hγdef, fvc_gamma]; linarith
  have h1γ : 0 < 1 - γ := by linarith
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ 2 * Real.exp (-R + 1 / 2) ≤ ε / 3 := by
    refine ⟨max 1 (1 / 2 - Real.log (ε / 6)), le_max_left _ _, ?_⟩
    have : Real.exp (-(max 1 (1 / 2 - Real.log (ε / 6))) + 1 / 2) ≤ ε / 6 :=
      calc _ ≤ Real.exp (Real.log (ε / 6)) :=
            Real.exp_le_exp.2 (by linarith [le_max_right 1 (1 / 2 - Real.log (ε / 6))])
        _ = ε / 6 := Real.exp_log (by positivity)
    linarith
  have hRγ : 0 < R ^ (-γ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨a, ha1, ha⟩ : ∃ a : ℝ, 1 ≤ a ∧ Real.exp (-(c * a * R ^ (-γ))) ≤ ε / 3 := by
    have hcr : 0 < c * R ^ (-γ) := mul_pos hc hRγ
    refine ⟨max 1 (-Real.log (ε / 3) / (c * R ^ (-γ))), le_max_left _ _, ?_⟩
    have h1 : -Real.log (ε / 3) ≤ c * (max 1 (-Real.log (ε / 3) / (c * R ^ (-γ)))) * R ^ (-γ) := by
      have := le_max_right 1 (-Real.log (ε / 3) / (c * R ^ (-γ)))
      rw [div_le_iff₀ hcr] at this; linarith
    calc _ ≤ Real.exp (Real.log (ε / 3)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / 3 := Real.exp_log (by positivity)
  set K := C * (1 + 1 / (1 - γ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have htend : Tendsto (fun D : ℝ => (a + 1) * (K * D ^ (-γ) + D⁻¹)) atTop
      (𝓝 ((a + 1) * (K * 0 + 0))) :=
    (((tendsto_rpow_neg_atTop hγ0).const_mul K).add tendsto_inv_atTop_zero).const_mul (a + 1)
  rw [mul_zero, zero_add, mul_zero] at htend
  obtain ⟨D, hD, hD1⟩ := ((htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).and
    (eventually_ge_atTop 1)).exists
  refine ⟨R + D, fun N hN => ?_⟩
  set s := Real.sqrt N with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef, Real.one_le_sqrt]; exact_mod_cast hN
  have hs0 : 0 < s := by linarith
  set r0 := ⌈a * s ^ γ⌉₊ with hr0
  have hsub : {X | ∃ r : ℕ, fvc_tauOK X r ∧ fvc_tau X r ≤ N ∧
      (R + D) * s < ∑ i ∈ Finset.Icc 1 r, ((fvc_blkB X i : ℝ) + fvc_blkQ X i)} ⊆
      {X | ∃ j ≤ N, R * s ≤ |Sheffield.Proved.Wk j X|} ∪
        (fvc_P_Ev (R * s) r0 ∪ {X | D * s < ∑ i ∈ Finset.Icc 1 r0, (fvc_P_Z X i : ℝ)}) := by
    rintro X ⟨r, h1, h2, h3⟩
    rcases fvc_P_inclusion (r0 := r0) (R := R) h1 h2 h3 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp only [Set.mem_setOf_eq]; linarith))
  have b1 := Sheffield.Proved.Cbound p R (by linarith) N hN
  have b2 := fvc_P_number_bound p (fun x hx => (hF x hx).2) hc (y := R * s) (by nlinarith) r0
  have b3 := fvc_P_sum_tail p hγ0 hγ1 hC.le (fun x hx => (hF x hx).1) (x := D * s)
    (by nlinarith) r0
  have hsγ : 1 ≤ s ^ γ := Real.one_le_rpow hs1 hγ0.le
  have hsγs : s ^ (-γ) * s ^ γ = 1 := by
    rw [Real.rpow_neg hs0.le, inv_mul_cancel₀ (by positivity)]
  have hr0a : a * s ^ γ ≤ r0 := Nat.le_ceil _
  have hr0b : (r0 : ℝ) ≤ (a + 1) * s ^ γ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ a * s ^ γ by positivity); nlinarith
  have e2 : Real.exp (-(c * (R * s) ^ (-γ) * r0)) ≤ ε / 3 := by
    refine le_trans (Real.exp_le_exp.2 ?_) ha
    rw [Real.mul_rpow (by linarith) hs0.le]
    have : c * a * R ^ (-γ) = c * R ^ (-γ) * s ^ (-γ) * (a * s ^ γ) := by
      rw [show c * R ^ (-γ) * s ^ (-γ) * (a * s ^ γ) = c * a * R ^ (-γ) * (s ^ (-γ) * s ^ γ)
        by ring, hsγs, mul_one]
    rw [this, neg_le_neg_iff]
    have := mul_le_mul_of_nonneg_left hr0a (show 0 ≤ c * R ^ (-γ) * s ^ (-γ) by positivity)
    linarith
  have e3 : (r0 : ℝ) * (C * (D * s) ^ (-γ) * (1 + 1 / (1 - γ)) + 1 / (D * s)) ≤ ε / 3 := by
    have hD0 : 0 < D := by linarith
    have hss : s ^ γ ≤ s := by
      simpa using Real.rpow_le_rpow_of_exponent_le hs1 hγ1.le
    rw [Real.mul_rpow hD0.le hs0.le]
    have eK : C * (D ^ (-γ) * s ^ (-γ)) * (1 + 1 / (1 - γ)) = K * D ^ (-γ) * s ^ (-γ) := by
      rw [hK]; ring
    rw [eK]
    calc (r0 : ℝ) * (K * D ^ (-γ) * s ^ (-γ) + 1 / (D * s))
        ≤ (a + 1) * s ^ γ * (K * D ^ (-γ) * s ^ (-γ) + 1 / (D * s)) := by gcongr
      _ = (a + 1) * (K * D ^ (-γ) * (s ^ (-γ) * s ^ γ) + s ^ γ / s * D⁻¹) := by
          ring
      _ ≤ (a + 1) * (K * D ^ (-γ) + D⁻¹) := by
          rw [hsγs, mul_one]
          gcongr
          calc s ^ γ / s * D⁻¹ ≤ 1 * D⁻¹ := by
                gcongr; rw [div_le_one hs0]; exact hss
            _ = D⁻¹ := one_mul _
      _ ≤ ε / 3 := hD.le
  calc _ ≤ mu p ({X | ∃ j ≤ N, R * s ≤ |Sheffield.Proved.Wk j X|} ∪
        (fvc_P_Ev (R * s) r0 ∪ {X | D * s < ∑ i ∈ Finset.Icc 1 r0, (fvc_P_Z X i : ℝ)})) :=
        measure_mono hsub
    _ ≤ mu p {X | ∃ j ≤ N, R * s ≤ |Sheffield.Proved.Wk j X|} +
        (mu p (fvc_P_Ev (R * s) r0) +
          mu p {X | D * s < ∑ i ∈ Finset.Icc 1 r0, (fvc_P_Z X i : ℝ)}) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := by
        refine add_le_add (b1.trans ?_) (add_le_add (b2.trans (ENNReal.ofReal_le_ofReal e2))
          (b3.trans (ENNReal.ofReal_le_ofReal e3)))
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hR
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end FV
