import FV.BrownianDip3

/-!
# FV §2.4, step (A) of Lemma 7 — the dip, for an abstract pair `(β_U, β_W)`

`fva2d_core`: if `β_U, β_W` are independent standard Brownian motions and `κ > 0`, then a.s. for
all rationals `0 < b₀ < b₁ < q`, with `L = min_{[b₀,b₁]} β_U`, `β_U(q) > L` and `T` the first hit
of `L` after `q`, the process `κ β_U + β_W` takes values below its value at `T` arbitrarily close
to `T` from the left.

Proof: given the `β_U`-path (Fubini over the independent pair, `fva2_null_of_indep`), along the
infinitely many scales where `β_U(T − h_n) − L ≤ 6 e_n` (`fva2d_Uside`), `β_W` dips by more than
`6κ e_n` at the left of the fixed time `T` infinitely often (`fva2d_left_dip`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

/-- A real function with prescribed rational values. -/
def fva2d_ext (x : ℚ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℚ, (r : ℝ) = t then x h.choose else 0

lemma fva2d_ext_rat (x : ℚ → ℝ) : (fun r : ℚ => fva2d_ext x r) = x := by
  funext r
  have h : ∃ s : ℚ, (s : ℝ) = r := ⟨r, rfl⟩
  simp only [fva2d_ext, h, dite_true]
  congr 1
  exact_mod_cast h.choose_spec

lemma fva2d_hitQ_eq_hit (x : ℚ → ℝ) (ℓ q0 M : ℝ) :
    fva2d_hitQ x ℓ q0 M = fva2d_hit (fva2d_ext x) ℓ q0 M := by
  rw [fva2d_hit_eq_hitQ, fva2d_ext_rat]

section core

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The second-component dip event along the good first-passage scales. -/
def fva2d_F2 (y x : ℚ → ℝ) (b0 b1 q : ℚ) (M : ℕ) (κ : ℝ) : Prop :=
  ∃ᶠ n in atTop, fva2d_evQ x (fva2d_Hx x b0 b1 q M - fva2d_h n) - fva2d_lev x b0 b1 ≤
      6 * fva2d_e n ∧
    fva2d_evQ y (fva2d_Hx x b0 b1 q M - fva2d_h n) - fva2d_evQ y (fva2d_Hx x b0 b1 q M) <
      -(6 * κ * fva2d_e n)

/-- The bad event (second path `y` varying, first-passage path `x` fixed). -/
def fva2d_SW (b0 b1 q : ℚ) (M : ℕ) (κ : ℝ) : Set ((ℚ → ℝ) × (ℚ → ℝ)) :=
  {p | (fva2d_lev p.2 b0 b1 < p.2 q ∧ fva2d_Hx p.2 b0 b1 q M < M ∧ fva2d_F1 p.2 b0 b1 q M) ∧
    ¬ fva2d_F2 p.1 p.2 b0 b1 q M κ}

lemma fva2d_measurableSet_SW (b0 b1 q : ℚ) (M : ℕ) (κ : ℝ) :
    MeasurableSet (fva2d_SW b0 b1 q M κ) := by
  have hH : Measurable fun p : (ℚ → ℝ) × (ℚ → ℝ) => fva2d_Hx p.2 b0 b1 q M :=
    (fva2d_measurable_Hx b0 b1 q M).comp measurable_snd
  have hl : Measurable fun p : (ℚ → ℝ) × (ℚ → ℝ) => fva2d_lev p.2 b0 b1 :=
    (fva2d_measurable_lev b0 b1).comp measurable_snd
  have hev1 : ∀ n, Measurable fun p : (ℚ → ℝ) × (ℚ → ℝ) =>
      fva2d_evQ p.2 (fva2d_Hx p.2 b0 b1 q M - fva2d_h n) :=
    fun n => fva2d_measurable_evQ measurable_snd (hH.sub_const _)
  have h1 : MeasurableSet {p : (ℚ → ℝ) × (ℚ → ℝ) | fva2d_F1 p.2 b0 b1 q M} :=
    fva2d_measurableSet_freq fun n => measurableSet_le ((hev1 n).sub hl) measurable_const
  have h2 : MeasurableSet {p : (ℚ → ℝ) × (ℚ → ℝ) | fva2d_F2 p.1 p.2 b0 b1 q M κ} :=
    fva2d_measurableSet_freq fun n =>
      (measurableSet_le ((hev1 n).sub hl) measurable_const).inter
        (measurableSet_lt ((fva2d_measurable_evQ measurable_fst (hH.sub_const _)).sub
          (fva2d_measurable_evQ measurable_fst hH)) measurable_const)
  have : fva2d_SW b0 b1 q M κ =
      (({p : (ℚ → ℝ) × (ℚ → ℝ) | fva2d_lev p.2 b0 b1 < p.2 q} ∩
        {p | fva2d_Hx p.2 b0 b1 q M < M}) ∩ {p | fva2d_F1 p.2 b0 b1 q M}) ∩
      {p : (ℚ → ℝ) × (ℚ → ℝ) | fva2d_F2 p.1 p.2 b0 b1 q M κ}ᶜ := by
    ext p; simp only [fva2d_SW, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, and_assoc]
  rw [this]
  exact (((measurableSet_lt hl ((measurable_pi_apply _).comp measurable_snd)).inter
    (measurableSet_lt hH measurable_const)).inter h1).inter h2.compl

/-- Fibres of the bad event are null (`fva2d_left_dip` at the fixed time `T`). -/
lemma fva2d_SW_fibre {βW : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal βW P) {κ : ℝ} (hκ : 0 < κ)
    {b0 b1 q : ℚ} (hq : 0 < q) {M : ℕ} (hqM : (q : ℝ) < M) (x : ℚ → ℝ) :
    P {ω | (fva2d_pathQ βW ω, x) ∈ fva2d_SW b0 b1 q M κ} = 0 := by
  by_cases hx : fva2d_lev x b0 b1 < x q ∧ fva2d_Hx x b0 b1 q M < M ∧ fva2d_F1 x b0 b1 q M
  swap
  · have : {ω | (fva2d_pathQ βW ω, x) ∈ fva2d_SW b0 b1 q M κ} = ∅ := by
      ext ω; simp only [fva2d_SW, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hx h.1
    rw [this, measure_empty]
  obtain ⟨hx1, hx2, hx3⟩ := hx
  set t := fva2d_Hx x b0 b1 q M with ht
  have hqt : (q : ℝ) ≤ t := by
    rw [ht, fva2d_Hx, fva2d_hitQ_eq_hit]; exact fva2d_le_hit hqM
  have ht0 : 0 < t := lt_of_lt_of_le (by exact_mod_cast hq) hqt
  set N : Set ℕ := {n | fva2d_evQ x (t - fva2d_h n) - fva2d_lev x b0 b1 ≤ 6 * fva2d_e n}
  have hN : N.Infinite := Nat.frequently_atTop_iff_infinite.1 hx3
  have hdip := fva2d_left_dip hW.toIsPreBrownianReal (t := t.toNNReal)
    (Real.toNNReal_pos.2 ht0) hN (c := 6 * κ) (by positivity)
  have hcont : P {ω | ¬ Continuous (βW · ω)} = 0 := ae_iff.1 hW.cont
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null hcont (ae_iff.1 hdip))
  by_cases hc : Continuous (βW · ω)
  swap
  · exact Or.inl hc
  right
  obtain ⟨-, hnot⟩ := hω
  dsimp only at hnot
  intro hfr
  apply hnot
  have hfc : Continuous fun s : ℝ => βW s.toNNReal ω := hc.comp continuous_real_toNNReal
  have hpath : fva2d_pathQ βW ω = fun r : ℚ => (fun s : ℝ => βW s.toNNReal ω) r := rfl
  refine hfr.mono fun n ⟨hn1, hn2⟩ => ⟨hn1, ?_⟩
  rw [hpath, fva2d_evQ_eq hfc, fva2d_evQ_eq hfc]
  simp only [fva2d_toNNReal_max]
  rw [fva2d_toNNReal_sub ht0.le]
  linarith


/-- **The dip, for an independent pair of Brownian motions.** -/
theorem fva2d_core (hWil : Imported.WilliamsReversal) {βU βW : ℝ≥0 → Ω → ℝ}
    (hU : IsBrownianReal βU P) (hWb : IsBrownianReal βW P)
    (hind : IndepFun (fun ω t => βU t ω) (fun ω t => βW t ω) P) {κ : ℝ} (hκ : 0 < κ)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Fin 3 → ℝ≥0 → Ω' → ℝ} (hX : ∀ i, IsBrownianReal (X i) P')
    (hXi : iIndepFun (fun i ω t => X i t ω) P') :
    ∀ᵐ ω ∂P, ∀ b0 b1 q : ℚ, (0 : ℝ) < b0 → b0 < b1 → b1 < q → ∀ L T : ℝ,
      fva_IsMinVal (fun r => βU r.toNNReal ω) b0 b1 L → L < βU (q : ℝ).toNNReal ω →
      fva_FirstHit (fun r => βU r.toNNReal ω) q L T → ∀ ε > 0, ∃ s ∈ Ioo (T - ε) T,
        κ * βU s.toNNReal ω + βW s.toNNReal ω < κ * βU T.toNNReal ω + βW T.toNNReal ω := by
  have hψ : Measurable fun g : ℝ≥0 → ℝ => fun r : ℚ => g (r : ℝ).toNNReal :=
    Measurable.of_eval fun r => measurable_pi_apply _
  have hindQ : IndepFun (fva2d_pathQ βW) (fva2d_pathQ βU) P := hind.symm.comp hψ hψ
  have hWae : ∀ᵐ ω ∂P, ∀ b0 b1 q : ℚ, ∀ M : ℕ, 0 < b0 → b0 < b1 → b1 < q → (q : ℝ) < M →
      (fva2d_pathQ βW ω, fva2d_pathQ βU ω) ∉ fva2d_SW b0 b1 q M κ := by
    refine ae_all_iff.2 fun b0 => ae_all_iff.2 fun b1 => ae_all_iff.2 fun q => ae_all_iff.2 fun M => ?_
    by_cases hcond : 0 < b0 ∧ b0 < b1 ∧ b1 < q ∧ (q : ℝ) < M
    · have hnull := fva2_null_of_indep (fva2d_aemeasurable_pathQ hWb.toIsPreBrownianReal)
        (fva2d_aemeasurable_pathQ hU.toIsPreBrownianReal) hindQ (fva2d_measurableSet_SW b0 b1 q M κ)
        fun x => fva2d_SW_fibre hWb hκ (hcond.1.trans (hcond.2.1.trans hcond.2.2.1)) hcond.2.2.2 x
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω h _ _ _ _
      exact h
    · exact Eventually.of_forall fun ω h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hcond
  filter_upwards [hWae, fva2d_Uside hWil hU hX hXi, hU.cont, hWb.cont] with ω hS hUω hcU hcW
    b0 b1 q hb0 hb01 hb1q L T hmin hLq hFH ε hε
  set fu : ℝ → ℝ := fun t => βU t.toNNReal ω with hfu
  set fw : ℝ → ℝ := fun t => βW t.toNNReal ω with hfw
  have hfuc : Continuous fu := hcU.comp continuous_real_toNNReal
  have hfwc : Continuous fw := hcW.comp continuous_real_toNNReal
  set x := fva2d_pathQ βU ω
  have hL : fva2d_lev x b0 b1 = L := fva2_rinf_eq hfuc hb01 hmin
  have hLq' : L < fu q := hLq
  have hfirst := fva2d_isFirst_of_firstHit hfuc hLq' hFH
  obtain ⟨M, hTM⟩ := exists_nat_gt T
  have hqM : (q : ℝ) < M := hfirst.1.trans_lt hTM
  have hH : fva2d_Hx x b0 b1 q M = T := by
    show fva2d_hit fu (fva2d_lev x b0 b1) q M = T
    rw [hL]; exact fva2d_hit_eq hfuc hTM.le hLq' hfirst
  have hb0' : (0 : ℚ) < b0 := by exact_mod_cast hb0
  have hF1 := hUω b0 b1 q M hb0' hb01 hb1q hqM (by rw [hL]; exact hLq') (by rw [hH]; exact hTM)
  have hF2 : fva2d_F2 (fva2d_pathQ βW ω) x b0 b1 q M κ := by
    by_contra h
    exact hS b0 b1 q M hb0' hb01 hb1q hqM ⟨⟨by rw [hL]; exact hLq', by rw [hH]; exact hTM, hF1⟩, h⟩
  unfold fva2d_F2 at hF2
  rw [hH, hL] at hF2
  have hT0 : 0 < T := lt_of_lt_of_le (by exact_mod_cast hb0'.trans (hb01.trans hb1q)) hfirst.1
  have hev : ∀ᶠ n in atTop, ((fva2d_h n : ℝ≥0) : ℝ) < min ε T :=
    fva2d_tendsto_h.eventually (gt_mem_nhds (lt_min hε hT0))
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (hF2.and_eventually hev).exists
  have hx : x = fun r : ℚ => fu r := rfl
  have hw : fva2d_pathQ βW ω = fun r : ℚ => fw r := rfl
  rw [hx, fva2d_evQ_eq hfuc] at h1
  rw [hw, fva2d_evQ_eq hfwc, fva2d_evQ_eq hfwc] at h2
  have hpos := fva2d_h_pos n
  have hpos' : (0 : ℝ) < fva2d_h n := hpos
  have hn1 : ((fva2d_h n : ℝ≥0) : ℝ) < ε := h3.trans_le (min_le_left _ _)
  have hn2 : ((fva2d_h n : ℝ≥0) : ℝ) < T := h3.trans_le (min_le_right _ _)
  rw [max_eq_left (by linarith), max_eq_left hT0.le] at h2
  rw [max_eq_left (by linarith)] at h1
  refine ⟨T - fva2d_h n, ⟨by linarith, by linarith⟩, ?_⟩
  have hfT : fu T = L := hfirst.2.1
  show κ * fu (T - fva2d_h n) + fw (T - fva2d_h n) < κ * fu T + fw T
  have := mul_le_mul_of_nonneg_left h1 hκ.le
  nlinarith

end core

end FV
