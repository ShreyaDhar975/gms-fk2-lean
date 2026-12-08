import FV.RenewalMaxEnd

/-!
# No atoms of `max V` above `max(0, v)`: the Gaussian shift argument

Write the scalar bridge as `β = Y + h ξ` with `ξ = β(s/2)` Gaussian, `h` the tent function and
`Y` independent of `ξ` (and of the 3D bridge). Then `max V = sup_u (F(u) + c ξ h(u))` with `F`
independent of `ξ`; for fixed `F` the map `x ↦ sup_u (F(u) + c x h(u))` takes each value
`b ≠ max(F(0), F(s)) = max(0, v)` at most once, so `P[max V = b] = 0` by Fubini.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

noncomputable section

namespace FV

/-- Countable dense set of times in `[0,s]`: rationals in `[0,s]` and the endpoint `s`. -/
abbrev fvm_I (s : ℝ) := Option {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ s}

def fvm_pt (s : ℝ) : fvm_I s → ℝ
  | none => s
  | some q => (q.1 : ℝ)

lemma fvm_pt_mem {s : ℝ} (hs : 0 ≤ s) (i : fvm_I s) : fvm_pt s i ∈ Icc 0 s := by
  cases i with
  | none => exact ⟨hs, le_rfl⟩
  | some q => exact q.2

lemma fvm_sup_eq {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : 0 < s) :
    sSup (f '' Icc 0 s) = ⨆ i : fvm_I s, f (fvm_pt s i) := by
  have hbdd : BddAbove (f '' Icc 0 s) := (isCompact_Icc.image hf).bddAbove
  have hbdd' : BddAbove (range fun i : fvm_I s => f (fvm_pt s i)) :=
    hbdd.mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, fvm_pt_mem hs.le i, rfl⟩)
  apply le_antisymm
  · refine csSup_le ((nonempty_Icc.2 hs.le).image f) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact le_ciSup hbdd' (none : fvm_I s)
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.1 hf u ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : u < u + δ) h)
      have hq0 : (0 : ℝ) ≤ q := hu.1.trans hq1.le
      have hqs : (q : ℝ) ≤ s := hq2.le.trans (min_le_right _ _)
      have hd : dist (q : ℝ) u < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left (u + δ) s]
      have h1 := hδf q hd
      rw [Real.dist_eq] at h1
      have h2 : f q ≤ ⨆ i : fvm_I s, f (fvm_pt s i) :=
        le_ciSup hbdd' (some ⟨q, hq0, hqs⟩ : fvm_I s)
      have := (abs_lt.1 h1).1
      linarith
  · exact ciSup_le fun i => le_csSup hbdd ⟨_, fvm_pt_mem hs.le i, rfl⟩

/-- **Deterministic core.** If `g(i₀) = 0`, `g(i_s) = v`, `h ∈ [0,1]` vanishes at `i₀, i_s`, `g` is
bounded above and `g ≤ max(0,v) + ε` where `h` is small, then the map
`x ↦ sup_i (g i + c h i x)` takes the value `b ≠ max(0,v)` at most once. -/
lemma fvm_level_sub {ι : Type*} (g h : ι → ℝ) {c v b : ℝ} (hc : 0 < c) (i0 iS : ι)
    (hg0 : g i0 = 0) (hgS : g iS = v) (hh0 : h i0 = 0) (hhS : h iS = 0)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (hN : ∃ N : ℝ, ∀ i, g i ≤ N)
    (hend : ∀ ε > 0, ∃ δ > 0, ∀ i, h i < δ → g i ≤ max 0 v + ε) (hb : b ≠ max 0 v) :
    {x : ℝ | ⨆ i, (g i + c * h i * x) = b}.Subsingleton := by
  obtain ⟨N, hN⟩ := hN
  haveI : Nonempty ι := ⟨i0⟩
  have hbdd : ∀ x : ℝ, BddAbove (range fun i => g i + c * h i * x) := fun x =>
    ⟨N + c * |x|, by
      rintro _ ⟨i, rfl⟩
      have h1 : h i * x ≤ |x| := by
        calc h i * x ≤ |h i * x| := le_abs_self _
          _ = h i * |x| := by rw [abs_mul, abs_of_nonneg (hh i).1]
          _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right (hh i).2 (abs_nonneg _)
          _ = |x| := one_mul _
      have := mul_le_mul_of_nonneg_left h1 hc.le
      have := hN i
      nlinarith⟩
  have key : ∀ x1 x2 : ℝ, x1 < x2 → ⨆ i, (g i + c * h i * x1) = b →
      ⨆ i, (g i + c * h i * x2) = b → False := by
    intro x1 x2 hx h1 h2
    have hb0 : 0 ≤ b := by
      rw [← h1]; refine le_trans ?_ (le_ciSup (hbdd x1) i0); simp [hg0, hh0]
    have hbv : v ≤ b := by
      rw [← h1]; refine le_trans ?_ (le_ciSup (hbdd x1) iS); simp [hgS, hhS]
    have hd : 0 < b - max 0 v := sub_pos.2 (lt_of_le_of_ne (max_le hb0 hbv) (Ne.symm hb))
    set d := b - max 0 v
    obtain ⟨δ, hδ, hδg⟩ := hend (d / 3) (by positivity)
    set δ' := min δ (d / (3 * c * (|x1| + 1)))
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    set θ := min (d / 3) (c * (x2 - x1) * δ' / 2)
    have hθ : 0 < θ := lt_min (by positivity) (by have := sub_pos.2 hx; positivity)
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show b - θ < ⨆ i, (g i + c * h i * x1) by
      rw [h1]; linarith)
    rcases lt_or_ge (h i) δ' with hlt | hge
    · have hg := hδg i (hlt.trans_le (min_le_left _ _))
      have hx1 : c * h i * x1 ≤ d / 3 := by
        have e1 : h i * x1 ≤ h i * |x1| := mul_le_mul_of_nonneg_left (le_abs_self _) (hh i).1
        have e2 : h i * |x1| ≤ δ' * (|x1| + 1) :=
          mul_le_mul hlt.le (by linarith) (abs_nonneg _) hδ'.le
        have e3 : δ' * (|x1| + 1) ≤ d / (3 * c * (|x1| + 1)) * (|x1| + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        have e4 : d / (3 * c * (|x1| + 1)) * (|x1| + 1) = d / (3 * c) := by
          field_simp
        have e5 : c * (d / (3 * c)) = d / 3 := by field_simp
        have := mul_le_mul_of_nonneg_left (e1.trans (e2.trans (e3.trans e4.le))) hc.le
        rw [e5] at this; linarith
      have : θ ≤ d / 3 := min_le_left _ _
      linarith
    · have hle := le_ciSup (hbdd x2) i
      rw [h2] at hle
      have e : c * (x2 - x1) * δ' ≤ c * h i * x2 - c * h i * x1 := by
        have : c * (x2 - x1) * δ' ≤ c * (x2 - x1) * h i :=
          mul_le_mul_of_nonneg_left hge (by have := sub_pos.2 hx; positivity)
        linarith
      have : θ ≤ c * (x2 - x1) * δ' / 2 := min_le_right _ _
      linarith
  intro x1 hx1 x2 hx2
  rcases lt_trichotomy x1 x2 with h | h | h
  · exact (key x1 x2 h hx1 hx2).elim
  · exact h
  · exact (key x2 x1 h hx2 hx1).elim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma fvm_xi_eq (W : ℝ≥0 → Ω → ℝ) (s : ℝ) : fvm_xi W s =
    fun ω => ∑ j, ![(1:ℝ), -1 / 2, 0] j * W (![(s / 2).toNNReal, s.toNNReal, s.toNNReal] j) ω := by
  funext ω; simp [fvm_xi, Fin.sum_univ_three]; ring

/-- The midpoint value `ξ` has no atoms. -/
lemma fvm_xi_noAtom {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {s : ℝ} (hs : 0 < s)
    (x0 : ℝ) : P.map (fvm_xi W s) {x0} = 0 := by
  have hG : HasGaussianLaw (fvm_xi W s) P := by
    have := (fvm_gauss_lin hW.isGaussianProcess (S := Unit) (fun _ => ![(1:ℝ), -1 / 2, 0])
      (fun _ => ![(s / 2).toNNReal, s.toNNReal, s.toNNReal])).hasGaussianLaw_eval ()
    rw [fvm_xi_eq]; exact this
  have hm : AEMeasurable (fvm_xi W s) P := hG.aemeasurable
  have hvar : Var[fvm_xi W s; P] = s / 4 := by
    rw [← covariance_self hm, fvm_xi_eq, fvm_cov_lin hW]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h2 : (0:ℝ) ≤ s / 2 := by positivity
    rw [fvm_coe_min_toNNReal h2 h2, fvm_coe_min_toNNReal h2 hs.le, fvm_coe_min_toNNReal hs.le h2,
      fvm_coe_min_toNNReal hs.le hs.le, min_self, min_self,
      min_eq_left (by linarith : s / 2 ≤ s), min_eq_right (by linarith : s / 2 ≤ s)]
    ring
  rw [hG.map_eq_gaussianReal, hvar]
  have hv : (s / 4).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  exact gaussianReal_absolutelyContinuous _ hv (Real.volume_singleton)

section Prob

open GMS GMS.FK2

/-- The part of `V` independent of `ξ` at the time `pt i`, as a functional of the 3D bridge
driving values `a` (at the times `pt j`) and of `Y` (at the times `pt j`). -/
def fvm_F (p : unitInterval) (s v : ℝ) (a : Fin 3 → fvm_I s → ℝ) (y : fvm_I s → ℝ)
    (i : fvm_I s) : ℝ :=
  cJL p * (1 - √((1 - fvm_pt s i / s + √(sig2 p) * (a 0 i - fvm_pt s i / s * a 0 none)) ^ 2 +
    (√(sig2 p) * (a 1 i - fvm_pt s i / s * a 1 none)) ^ 2 +
    (√(sig2 p) * (a 2 i - fvm_pt s i / s * a 2 none)) ^ 2)) +
    ((v - cJL p) * (fvm_pt s i / s) + √(sigt2 p) * y i)

/-- The countable supremum. -/
def fvm_M (p : unitInterval) (s v : ℝ) (z : (Fin 3 → fvm_I s → ℝ) × ((fvm_I s → ℝ) × ℝ)) : ℝ :=
  ⨆ i : fvm_I s, (fvm_F p s v z.1 z.2.1 i + √(sigt2 p) * fvm_tent s (fvm_pt s i) * z.2.2)

variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

def fvm_A (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (s : ℝ) (ω : Ω₂) : Fin 3 → fvm_I s → ℝ :=
  ![fun j => W 0 (fvm_pt s j).toNNReal ω, fun j => W 1 (fvm_pt s j).toNNReal ω,
    fun j => W 2 (fvm_pt s j).toNNReal ω]

def fvm_Yp (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (s : ℝ) (ω : Ω₂) : fvm_I s → ℝ :=
  fun j => fvm_Y (W 3) s (fvm_pt s j) ω

omit [MeasurableSpace Ω₂] in
lemma fvm_Q_snd_eq (p : unitInterval) (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) {s : ℝ} (hs : 0 < s) (v : ℝ)
    (ω : Ω₂) (i : fvm_I s) :
    (fvb_Q p W s v ω (fvm_pt s i)).2 = fvm_F p s v (fvm_A W s ω) (fvm_Yp W s ω) i +
      √(sigt2 p) * fvm_tent s (fvm_pt s i) * fvm_xi (W 3) s ω := by
  have hcl : fvb_cl s (fvm_pt s i) = fvm_pt s i := fvb_cl_of_mem (fvm_pt_mem hs.le i)
  have hpn : fvm_pt s none = s := rfl
  simp only [fvb_Q, fvb_R, fvm_F, fvm_A, fvm_Yp, fvm_Y, fvb_br, hcl, hpn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma fvm_measurable_F (p : unitInterval) (s v : ℝ) (i : fvm_I s) :
    Measurable fun z : (Fin 3 → fvm_I s → ℝ) × (fvm_I s → ℝ) => fvm_F p s v z.1 z.2 i := by
  unfold fvm_F
  fun_prop

lemma fvm_measurable_M (p : unitInterval) (s v : ℝ) : Measurable (fvm_M p s v) := by
  unfold fvm_M
  refine Measurable.iSup fun i => ?_
  have := (fvm_measurable_F p s v i).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable fun z : (Fin 3 → fvm_I s → ℝ) × ((fvm_I s → ℝ) × ℝ) => (z.1, z.2.1))
  exact this.add (measurable_const.mul (measurable_snd.comp measurable_snd))

/-- The measurable regularity condition on `F` used by the deterministic core. -/
def fvm_good (p : unitInterval) (s v : ℝ) : Set ((Fin 3 → fvm_I s → ℝ) × (fvm_I s → ℝ)) :=
  {z | (∃ N : ℕ, ∀ i : fvm_I s, fvm_F p s v z.1 z.2 i ≤ N) ∧
    fvm_F p s v z.1 z.2 none = v ∧ (∀ i : fvm_I s, fvm_pt s i = 0 → fvm_F p s v z.1 z.2 i = 0) ∧
    ∀ k : ℕ, ∃ j : ℕ, ∀ i : fvm_I s,
      (fvm_pt s i < 1 / ((j : ℝ) + 1) → fvm_F p s v z.1 z.2 i ≤ 1 / ((k : ℝ) + 1)) ∧
      (s - fvm_pt s i < 1 / ((j : ℝ) + 1) → fvm_F p s v z.1 z.2 i ≤ v + 1 / ((k : ℝ) + 1))}

lemma fvm_measurableSet_good (p : unitInterval) (s v : ℝ) : MeasurableSet (fvm_good p s v) := by
  have hF := fvm_measurable_F p s v
  have hle : ∀ i c, Measurable fun z : (Fin 3 → fvm_I s → ℝ) × (fvm_I s → ℝ) =>
      fvm_F p s v z.1 z.2 i ≤ c :=
    fun i c => measurableSet_setOfPred.1 (measurableSet_le (hF i) measurable_const)
  have heq : ∀ i c, Measurable fun z : (Fin 3 → fvm_I s → ℝ) × (fvm_I s → ℝ) =>
      fvm_F p s v z.1 z.2 i = c :=
    fun i c => measurableSet_setOfPred.1 (measurableSet_eq_fun (hF i) measurable_const)
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and (heq _ _)
    (Measurable.and ?_ ?_)))
  · exact Measurable.exists fun N => Measurable.forall fun i => hle _ _
  · exact Measurable.forall fun i => Measurable.imp measurable_const (heq _ _)
  · exact Measurable.forall fun k => Measurable.exists fun j => Measurable.forall fun i =>
      Measurable.and (Measurable.imp measurable_const (hle _ _))
        (Measurable.imp measurable_const (hle _ _))

lemma fvm_tent_mem {s u : ℝ} (hs : 0 < s) (hu : u ∈ Icc 0 s) :
    0 ≤ fvm_tent s u ∧ fvm_tent s u ≤ 1 := by
  unfold fvm_tent
  have h1 : 0 ≤ min u (s - u) := le_min hu.1 (by linarith [hu.2])
  have h2 : min u (s - u) ≤ s / 2 := by
    rcases le_total u (s - u) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  refine ⟨by positivity, ?_⟩
  calc 2 / s * min u (s - u) ≤ 2 / s * (s / 2) := by gcongr
    _ = 1 := by field_simp

/-- For `F` in the good set, each value `b ≠ max(0,v)` is taken by `x ↦ M(F, x)` at most once. -/
lemma fvm_good_sub {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {s : ℝ}
    (hs : 0 < s) {v b : ℝ} (hb : b ≠ max 0 v) {z : (Fin 3 → fvm_I s → ℝ) × (fvm_I s → ℝ)}
    (hz : z ∈ fvm_good p s v) : {x : ℝ | fvm_M p s v (z.1, (z.2, x)) = b}.Subsingleton := by
  obtain ⟨⟨N, hN⟩, hS, h0, hend⟩ := hz
  have hc : 0 < √(sigt2 p) := Real.sqrt_pos.2 (sigt2_pos hp0 hp1)
  set i0 : fvm_I s := some ⟨0, by simp, by simp [hs.le]⟩
  have key := fvm_level_sub (fun i => fvm_F p s v z.1 z.2 i)
    (fun i => fvm_tent s (fvm_pt s i)) hc i0 none (h0 i0 rfl)
    hS (by simp [i0, fvm_pt, fvm_tent, hs.le]) (by simp [fvm_pt, fvm_tent, hs.le])
    (fun i => fvm_tent_mem hs (fvm_pt_mem hs.le i)) ⟨N, hN⟩ ?_ hb
  · simpa [fvm_M] using key
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, hj⟩ := hend k
    refine ⟨2 / s * (1 / ((j : ℝ) + 1)), by positivity, fun i hi => ?_⟩
    have hmin : min (fvm_pt s i) (s - fvm_pt s i) < 1 / ((j : ℝ) + 1) := by
      simp only [fvm_tent] at hi
      exact lt_of_mul_lt_mul_left hi (by positivity)
    rcases min_lt_iff.1 hmin with h | h
    · have := (hj i).1 h
      have : (0:ℝ) ≤ max 0 v := le_max_left _ _
      linarith
    · have := (hj i).2 h
      have : v ≤ max 0 v := le_max_right _ _
      linarith

lemma fvm_cont_cl (s : ℝ) : Continuous (fvb_cl s) := by unfold fvb_cl; fun_prop

lemma fvm_cont_tent (s : ℝ) : Continuous (fvm_tent s) := by unfold fvm_tent; fun_prop

/-- Pathwise: `max V` is the countable supremum `fvm_M`. -/
lemma fvm_maxV_eq_M (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {s : ℝ} (hs : 0 < s)
    (v : ℝ) : fvb_maxV s (fvb_Q p W s v ω) =
      fvm_M p s v (fvm_A W s ω, (fvm_Yp W s ω, fvm_xi (W 3) s ω)) := by
  have hc := fvb_Q_cont p hω hs.ne' v
  rw [fvb_maxV, fvm_sup_eq (f := fun u => (fvb_Q p W s v ω u).2) (continuous_snd.comp hc) hs,
    fvm_M]
  congr 1; funext i
  rw [fvm_Q_snd_eq p W hs]

/-- Pathwise: on good paths starting at `0`, `F` is in the good set. -/
lemma fvm_mem_good (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) (h0 : ∀ i, W i 0 ω = 0)
    {s : ℝ} (hs : 0 < s) (v : ℝ) : (fvm_A W s ω, fvm_Yp W s ω) ∈ fvm_good p s v := by
  set F : ℝ → ℝ := fun u => (fvb_Q p W s v ω u).2 -
      √(sigt2 p) * fvm_tent s (fvb_cl s u) * fvm_xi (W 3) s ω with hFdef
  have hFi : ∀ i, fvm_F p s v (fvm_A W s ω) (fvm_Yp W s ω) i = F (fvm_pt s i) := by
    intro i
    simp only [hFdef, fvm_Q_snd_eq p W hs, fvb_cl_of_mem (fvm_pt_mem hs.le i)]
    ring
  have hFc : Continuous F :=
    (continuous_snd.comp (fvb_Q_cont p hω hs.ne' v)).sub
      ((continuous_const.mul ((fvm_cont_tent s).comp (fvm_cont_cl s))).mul continuous_const)
  have hss : fvb_cl s s = s := fvb_cl_of_le hs.le le_rfl
  have hs0 : fvb_cl s 0 = 0 := fvb_cl_of_mem ⟨le_rfl, hs.le⟩
  have hFs : F s = v := by
    simp only [hFdef, fvb_Q, fvb_R, fvb_br, fvm_tent, hss, div_self hs.ne']
    simp [hs.le]
  have hF0 : F 0 = 0 := by
    simp only [hFdef, fvb_Q, fvb_R, fvb_br, fvm_tent, hs0, Real.toNNReal_zero, h0]
    simp [hs.le]
  refine ⟨?_, by rw [hFi]; exact hFs, fun i hi => by rw [hFi, hi, hF0], ?_⟩
  · obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s)).image hFc |>.bddAbove
    refine ⟨⌈B⌉₊, fun i => ?_⟩
    rw [hFi]
    exact (hB ⟨_, fvm_pt_mem hs.le i, rfl⟩).trans (Nat.le_ceil B)
  · intro k
    have hε : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ0, hδ0, hc0⟩ := Metric.continuous_iff.1 hFc 0 _ hε
    obtain ⟨δs, hδs, hcs⟩ := Metric.continuous_iff.1 hFc s _ hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hδ0 hδs)
    refine ⟨j, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [hFi]
      have hmem := fvm_pt_mem hs.le i
      have hd : dist (fvm_pt s i) 0 < δ0 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hmem.1]
        exact hi.trans (hj.trans_le (min_le_left _ _))
      have := hc0 _ hd
      rw [Real.dist_eq, hF0, sub_zero] at this
      exact ((le_abs_self _).trans this.le)
    · rw [hFi]
      have hmem := fvm_pt_mem hs.le i
      have hd : dist (fvm_pt s i) s < δs := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hmem.2])]
        exact hi.trans (hj.trans_le (min_le_right _ _))
      have := hcs _ hd
      rw [Real.dist_eq, hFs] at this
      have := (le_abs_self _).trans this.le
      linarith

/-- The countably many times used: `s/2` and the `pt j`. -/
def fvm_tau (s : ℝ) : Option (fvm_I s) → ℝ≥0
  | none => (s / 2).toNNReal
  | some j => (fvm_pt s j).toNNReal

/-- **No atoms off `max(0,v)`** (Gaussian shift argument). -/
theorem fvm_noAtom_off {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hW : ∀ i, IsBrownianReal (W i) P₂) (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {s : ℝ} (hs : 0 < s) (v b : ℝ) (hb : b ≠ max 0 v) :
    P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0 := by
  set A := fvm_A W s
  set Yp := fvm_Yp W s
  set ξ := fvm_xi (W 3) s
  have hm : ∀ i x, AEMeasurable (W i x) P₂ := fun i x => (hW i).aemeasurable x
  have hAm : AEMeasurable A P₂ := by
    refine AEMeasurable.of_eval fun i => ?_
    fin_cases i <;> exact AEMeasurable.of_eval fun t => hm _ _
  have hYm : AEMeasurable Yp P₂ := by
    refine AEMeasurable.of_eval fun t => ?_
    simp only [Yp, fvm_Yp, fvm_Y, fvb_br, fvm_xi]
    fun_prop
  have hξm : AEMeasurable ξ P₂ := by
    simp only [ξ, fvm_xi]
    exact (hm 3 _).sub ((hm 3 _).div_const _)
  -- independence
  set τ := fvm_tau s
  have hWτ : iIndepFun (fun i ω => fun j => W i (τ j) ω) P₂ :=
    hWind.comp (fun _ (f : ℝ≥0 → ℝ) => fun j => f (τ j)) (fun _ => by fun_prop)
  have hS : Disjoint ({0, 1, 2} : Finset (Fin 4)) {3} := by decide
  have h0 := hWτ.indepFun_finset₀ _ _ hS (fun i => AEMeasurable.of_eval fun t => hm i _)
  set φ1 : (({0, 1, 2} : Finset (Fin 4)) → Option (fvm_I s) → ℝ) → (Fin 3 → fvm_I s → ℝ) :=
    fun c => ![fun j => c ⟨0, by decide⟩ (some j), fun j => c ⟨1, by decide⟩ (some j),
      fun j => c ⟨2, by decide⟩ (some j)]
  set w3 : (({3} : Finset (Fin 4)) → Option (fvm_I s) → ℝ) → Option (fvm_I s) → ℝ :=
    fun c => c ⟨3, by decide⟩
  set φ2 : (({3} : Finset (Fin 4)) → Option (fvm_I s) → ℝ) → (fvm_I s → ℝ) × ℝ := fun c =>
    (fun j => w3 c (some j) - fvm_pt s j / s * w3 c (some none) - fvm_tent s (fvm_pt s j) *
      (w3 c none - w3 c (some none) / 2), w3 c none - w3 c (some none) / 2)
  have hφ1 : Measurable φ1 := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i <;> simp only [φ1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      exact Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hw3 : ∀ r, Measurable fun c => w3 c r := fun r =>
    (measurable_pi_apply r).comp (measurable_pi_apply _)
  have hφ2 : Measurable φ2 := by
    refine Measurable.prodMk (Measurable.of_eval fun t => ?_) ?_ <;> fun_prop
  have hind1 : IndepFun A (fun ω => (Yp ω, ξ ω)) P₂ := by
    have := h0.comp hφ1 hφ2
    convert this using 1
    · funext ω; funext i; fin_cases i <;> rfl
    · funext ω
      refine Prod.ext ?_ rfl
      funext j
      simp only [Yp, fvm_Yp, fvm_Y, fvb_br, fvb_cl_of_mem (fvm_pt_mem hs.le j),
        Function.comp_apply, φ2, w3, τ, fvm_tau, ξ, fvm_xi]
      rfl
  have hind2 : IndepFun A Yp P₂ := hind1.comp measurable_id measurable_fst
  have hind3 : IndepFun Yp ξ P₂ :=
    (fvm_Y_indep_xi (hW 3).toIsPreBrownianReal hs).comp
      (Measurable.of_eval fun j => measurable_pi_apply (fvm_pt s j)) measurable_id
  have hmap1 := (indepFun_iff_map_prod_eq_prod_map_map hAm (hYm.prodMk hξm)).1 hind1
  have hmap2 := (indepFun_iff_map_prod_eq_prod_map_map hYm hξm).1 hind3
  have hmap3 := (indepFun_iff_map_prod_eq_prod_map_map hAm hYm).1 hind2
  -- a.e. facts
  have hgood : ∀ᵐ ω ∂P₂, (A ω, Yp ω) ∈ fvm_good p s v := by
    have hz : ∀ᵐ ω ∂P₂, ∀ i, W i 0 ω = 0 :=
      ae_all_iff.2 fun i => (hW i).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [fvb_ae_good hW, hz] with ω hω h0 using fvm_mem_good p hω h0 hs v
  have hgprod : ∀ᵐ z ∂(P₂.map A).prod (P₂.map Yp), z ∈ fvm_good p s v := by
    rw [← hmap3]
    exact (ae_map_iff (hAm.prodMk hYm) (fvm_measurableSet_good p s v)).2 hgood
  have hgg := Measure.ae_ae_of_ae_prod hgprod
  set N := fvm_M p s v ⁻¹' {b}
  have hN : MeasurableSet N := fvm_measurable_M p s v (measurableSet_singleton b)
  have hΦ : AEMeasurable (fun ω => (A ω, (Yp ω, ξ ω))) P₂ := hAm.prodMk (hYm.prodMk hξm)
  have hcongr : {ω | fvb_maxV s (fvb_Q p W s v ω) = b} =ᵐ[P₂]
      (fun ω => (A ω, (Yp ω, ξ ω))) ⁻¹' N := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [fvb_ae_good hW] with ω hω
    simp only [mem_setOf_eq, mem_preimage, N, mem_singleton_iff]
    rw [fvm_maxV_eq_M p hω hs v]
  rw [measure_congr hcongr, ← Measure.map_apply₀ hΦ hN.nullMeasurableSet, hmap1, hmap2,
    Measure.prod_apply hN]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hgg] with a ha
  rw [Measure.prod_apply (measurable_prodMk_left hN)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ha] with y hy
  have hsub := fvm_good_sub hp0 hp1 hs hb hy
  have e : Prod.mk y ⁻¹' (Prod.mk a ⁻¹' N) = {x : ℝ | fvm_M p s v ((a, y).1, ((a, y).2, x)) = b} :=
    rfl
  rw [e]
  rcases hsub.eq_empty_or_singleton with h | ⟨x0, h⟩
  · rw [h, measure_empty]
  · rw [h]; exact fvm_xi_noAtom (hW 3).toIsPreBrownianReal hs x0

end Prob

end FV
