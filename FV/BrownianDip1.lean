import FV.BrownianAS

/-!
# FV §2.4, step (A) of Lemma 7 — deterministic path functionals

Measurable surrogates (computed from rational / dyadic values of a path) for

* the first hitting time of a level after a time `q₀` (`fva2d_hit`), which coincides with the true
  first hitting time for continuous paths (`fva2d_hit_eq`, `fva2d_hit_isFirst`);
* evaluation of a path at a (random) time (`fva2d_ev`), which coincides with the true value for
  continuous paths (`fva2d_ev_eq`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

/-! ## First hitting time -/

/-- Approximate hitting time: `inf{r ∈ ℚ ∩ [q₀, M] : f r < ℓ + 1/(n+1)}` (or `M`). -/
def fva2d_tau (f : ℝ → ℝ) (ℓ q0 M : ℝ) (n : ℕ) : ℝ :=
  ⨅ r : {r : ℚ // q0 ≤ r ∧ (r : ℝ) ≤ M}, if f r < ℓ + 1 / ((n : ℝ) + 1) then (r : ℝ) else M

/-- Surrogate first hitting time of `ℓ` after `q₀`, capped at `M`. -/
def fva2d_hit (f : ℝ → ℝ) (ℓ q0 M : ℝ) : ℝ := ⨆ n : ℕ, fva2d_tau f ℓ q0 M n

/-- `T` is the first time `≥ q₀` at which `f = ℓ`, and `f > ℓ` before. -/
def fva2d_IsFirst (f : ℝ → ℝ) (ℓ q0 T : ℝ) : Prop :=
  q0 ≤ T ∧ f T = ℓ ∧ ∀ r, q0 ≤ r → r < T → ℓ < f r

section hit

variable {f : ℝ → ℝ} {ℓ q0 M : ℝ}

lemma fva2d_idx_nonempty (h : q0 < M) : Nonempty {r : ℚ // q0 ≤ r ∧ (r : ℝ) ≤ M} := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  exact ⟨⟨r, h1.le, h2.le⟩⟩

lemma fva2d_term_ge (h : q0 ≤ M) (n : ℕ) (r : {r : ℚ // q0 ≤ r ∧ (r : ℝ) ≤ M}) :
    q0 ≤ (if f r < ℓ + 1 / ((n : ℝ) + 1) then (r : ℝ) else M) := by
  split_ifs
  · exact r.2.1
  · exact h

lemma fva2d_term_le (n : ℕ) (r : {r : ℚ // q0 ≤ r ∧ (r : ℝ) ≤ M}) :
    (if f r < ℓ + 1 / ((n : ℝ) + 1) then (r : ℝ) else M) ≤ M := by
  split_ifs
  · exact r.2.2
  · exact le_rfl

lemma fva2d_tau_bdd (h : q0 ≤ M) (n : ℕ) :
    BddBelow (range fun r : {r : ℚ // q0 ≤ r ∧ (r : ℝ) ≤ M} =>
      if f r < ℓ + 1 / ((n : ℝ) + 1) then (r : ℝ) else M) :=
  ⟨q0, by rintro _ ⟨r, rfl⟩; exact fva2d_term_ge h n r⟩

lemma fva2d_tau_le (h : q0 < M) (n : ℕ) : fva2d_tau f ℓ q0 M n ≤ M := by
  have := fva2d_idx_nonempty h
  obtain ⟨r⟩ := this
  exact (ciInf_le (fva2d_tau_bdd h.le n) r).trans (fva2d_term_le n r)

lemma fva2d_le_tau (h : q0 < M) (n : ℕ) : q0 ≤ fva2d_tau f ℓ q0 M n := by
  have := fva2d_idx_nonempty h
  exact le_ciInf fun r => fva2d_term_ge h.le n r

lemma fva2d_hit_bdd (h : q0 < M) : BddAbove (range fun n => fva2d_tau f ℓ q0 M n) :=
  ⟨M, by rintro _ ⟨n, rfl⟩; exact fva2d_tau_le h n⟩

lemma fva2d_hit_le (h : q0 < M) : fva2d_hit f ℓ q0 M ≤ M :=
  ciSup_le fun n => fva2d_tau_le h n

lemma fva2d_tau_le_hit (h : q0 < M) (n : ℕ) : fva2d_tau f ℓ q0 M n ≤ fva2d_hit f ℓ q0 M :=
  le_ciSup (fva2d_hit_bdd h) n

lemma fva2d_le_hit (h : q0 < M) : q0 ≤ fva2d_hit f ℓ q0 M :=
  (fva2d_le_tau h 0).trans (fva2d_tau_le_hit h 0)

/-- Upper bound: if `f(T) ≤ ℓ` with `q₀ < T ≤ M`, then `hit ≤ T`. -/
lemma fva2d_hit_le_of (hf : Continuous f) {T : ℝ} (hT : q0 < T) (hTM : T ≤ M) (hfT : f T ≤ ℓ) :
    fva2d_hit f ℓ q0 M ≤ T := by
  have hqM : q0 < M := hT.trans_le hTM
  refine ciSup_le fun n => ?_
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf T _ hε
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max q0 (T - δ) < T from max_lt hT (by linarith))
  have hrq : q0 ≤ r := (le_max_left _ _).trans hr1.le
  have hrT : (r : ℝ) - T < 0 := by linarith
  have hd : dist (r : ℝ) T < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right q0 (T - δ)]
  have h1 := hball r hd
  rw [Real.dist_eq, abs_lt] at h1
  have hlt : f r < ℓ + 1 / ((n : ℝ) + 1) := by linarith [h1.2]
  have := ciInf_le (fva2d_tau_bdd (f := f) (ℓ := ℓ) hqM.le n) ⟨r, hrq, hr2.le.trans hTM⟩
  simp only [hlt, ite_true] at this
  exact this.trans hr2.le

/-- Lower bound: if `f > ℓ` on `[q₀, T)` with `T ≤ M`, then `T ≤ hit`. -/
lemma fva2d_le_hit_of (hf : Continuous f) {T : ℝ} (_hqT : q0 ≤ T) (hTM : T ≤ M) (hq0M : q0 < M)
    (hpos : ∀ r, q0 ≤ r → r < T → ℓ < f r) : T ≤ fva2d_hit f ℓ q0 M := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rcases le_or_gt (T - δ) q0 with h | h
  · linarith [fva2d_le_hit (f := f) (ℓ := ℓ) hq0M]
  · obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h.le) hf.continuousOn
    have hfy : ℓ < f y := hpos y hy.1 (by linarith [hy.2])
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < f y - ℓ by linarith)
    have := fva2d_idx_nonempty hq0M
    have hτ : T - δ ≤ fva2d_tau f ℓ q0 M n := by
      refine le_ciInf fun r => ?_
      split_ifs with hr
      · by_contra hlt
        push Not at hlt
        have := hymin ⟨r.2.1, hlt.le⟩
        simp only [mem_ofPred_eq] at this
        linarith
      · linarith
    linarith [fva2d_tau_le_hit (f := f) (ℓ := ℓ) hq0M n]

/-- **Correctness of the surrogate hitting time.** -/
lemma fva2d_hit_eq (hf : Continuous f) {T : ℝ} (hTM : T ≤ M) (hq : ℓ < f q0)
    (hT : fva2d_IsFirst f ℓ q0 T) : fva2d_hit f ℓ q0 M = T := by
  obtain ⟨hqT, hfT, hpos⟩ := hT
  have hqT' : q0 < T := lt_of_le_of_ne hqT fun h => by rw [← h] at hfT; linarith
  exact le_antisymm (fva2d_hit_le_of hf hqT' hTM hfT.le)
    (fva2d_le_hit_of hf hqT hTM (hqT'.trans_le hTM) hpos)

/-- If the surrogate hitting time is `< M`, it is the true first hitting time. -/
lemma fva2d_hit_isFirst (hf : Continuous f) (hq : ℓ < f q0) (hq0M : q0 < M)
    (h : fva2d_hit f ℓ q0 M < M) : fva2d_IsFirst f ℓ q0 (fva2d_hit f ℓ q0 M) := by
  set H := fva2d_hit f ℓ q0 M with hH
  have hqH : q0 ≤ H := fva2d_le_hit hq0M
  have hpos : ∀ r, q0 ≤ r → r < H → ℓ < f r := by
    intro r hr1 hr2
    by_contra hle
    push Not at hle
    have hr : q0 < r := lt_of_le_of_ne hr1 fun h' => by rw [← h'] at hle; linarith
    have := fva2d_hit_le_of hf hr (hr2.le.trans h.le) hle
    linarith
  refine ⟨hqH, ?_, hpos⟩
  rcases lt_trichotomy (f H) ℓ with hlt | heq | hgt
  · exfalso
    have hqH' : q0 < H := lt_of_le_of_ne hqH fun h' => by rw [← h'] at hlt; linarith
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hqH'.le hf.continuousOn ⟨hlt.le, hq.le⟩
    have hzH : z < H := lt_of_le_of_ne hz.2 fun h' => by rw [h'] at hfz; linarith
    linarith [hpos z hz.1 hzH]
  · exact heq
  · exfalso
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf H _ (show 0 < f H - ℓ by linarith)
    set T' := min (H + δ / 2) M
    have hT' : H < T' := lt_min (by linarith) h
    have := fva2d_le_hit_of hf (hqH.trans hT'.le) (min_le_right _ _) hq0M (T := T') fun r hr1 hr2 => by
      rcases lt_or_ge r H with h1 | h1
      · exact hpos r hr1 h1
      · have hd : dist r H < δ := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [min_le_left (H + δ / 2) M]
        have := hball r hd
        rw [Real.dist_eq, abs_lt] at this
        linarith [this.1]
    linarith

lemma fva2d_measurable_hit {δ : Type*} [MeasurableSpace δ] {F : δ → ℝ → ℝ} {L : δ → ℝ}
    (hF : ∀ r : ℚ, Measurable fun x => F x r) (hL : Measurable L) (q0 M : ℝ) :
    Measurable fun x => fva2d_hit (F x) (L x) q0 M := by
  refine Measurable.iSup fun n => Measurable.iInf fun r => ?_
  exact Measurable.ite (measurableSet_lt (hF r) (hL.add_const _)) measurable_const measurable_const

end hit

/-- The surrogate hitting time as a functional of the rational values `x : ℚ → ℝ` of a path. -/
def fva2d_hitQ (x : ℚ → ℝ) (ℓ q0 M : ℝ) : ℝ :=
  ⨆ n : ℕ, ⨅ r : {r : ℚ // q0 ≤ r ∧ (r : ℝ) ≤ M}, if x r < ℓ + 1 / ((n : ℝ) + 1) then (r : ℝ) else M

lemma fva2d_hit_eq_hitQ (f : ℝ → ℝ) (ℓ q0 M : ℝ) :
    fva2d_hit f ℓ q0 M = fva2d_hitQ (fun r : ℚ => f r) ℓ q0 M := rfl

lemma fva2d_measurable_hitQ {δ : Type*} [MeasurableSpace δ] {X : δ → ℚ → ℝ} {L : δ → ℝ}
    (hX : ∀ r : ℚ, Measurable fun x => X x r) (hL : Measurable L) (q0 M : ℝ) :
    Measurable fun x => fva2d_hitQ (X x) (L x) q0 M := by
  refine Measurable.iSup fun n => Measurable.iInf fun r => ?_
  exact Measurable.ite (measurableSet_lt (hX r) (hL.add_const _)) measurable_const measurable_const

/-- First hit in the sense of `fva_FirstHit`, with `f q₀ > ℓ`, is a first hit in our sense. -/
lemma fva2d_isFirst_of_firstHit {f : ℝ → ℝ} (hf : Continuous f) {q0 ℓ T : ℝ} (hq : ℓ < f q0)
    (h : fva_FirstHit f q0 ℓ T) : fva2d_IsFirst f ℓ q0 T := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun r hr1 hr2 => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hr1 hf.continuousOn ⟨hle, hq.le⟩
  exact h3 z hz.1 (hz.2.trans_lt hr2) hfz

/-! ## Evaluation at a random time -/

/-- Dyadic upper approximation of `t`. -/
def fva2d_dy (t : ℝ) (m : ℕ) : ℝ≥0 := (⌈t * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m

/-- Surrogate for `w(t)`, computed from dyadic values. -/
def fva2d_ev (w : ℝ≥0 → ℝ) (t : ℝ) : ℝ := limsup (fun m : ℕ => w (fva2d_dy t m)) atTop

lemma fva2d_tendsto_dy (t : ℝ) : Tendsto (fva2d_dy t) atTop (𝓝 t.toNNReal) := by
  rcases le_or_gt t 0 with ht | ht
  · have : fva2d_dy t = fun _ => 0 := funext fun m => by
      have : ⌈t * 2 ^ m⌉₊ = 0 := Nat.ceil_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg ht (by positivity))
      simp [fva2d_dy, this]
    rw [this, Real.toNNReal_of_nonpos ht]
    exact tendsto_const_nhds
  · rw [← NNReal.tendsto_coe, Real.coe_toNNReal _ ht.le]
    have hlo : ∀ m : ℕ, t ≤ ((fva2d_dy t m : ℝ≥0) : ℝ) := fun m => by
      simp only [fva2d_dy, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hhi : ∀ m : ℕ, ((fva2d_dy t m : ℝ≥0) : ℝ) ≤ t + 1 / 2 ^ m := fun m => by
      simp only [fva2d_dy, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlo hhi
    have : Tendsto (fun m : ℕ => (1 : ℝ) / 2 ^ m) atTop (𝓝 0) := by
      simp only [one_div, ← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using this.const_add t

lemma fva2d_ev_eq {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ) : fva2d_ev w t = w t.toNNReal :=
  ((hw.tendsto _).comp (fva2d_tendsto_dy t)).limsup_eq

lemma fva2d_measurable_ev {δ : Type*} [MeasurableSpace δ] {W : δ → ℝ≥0 → ℝ} {τ : δ → ℝ}
    (hW : Measurable W) (hτ : Measurable τ) : Measurable fun x => fva2d_ev (W x) (τ x) := by
  refine Measurable.limsup fun m => ?_
  have h1 : Measurable fun p : (ℝ≥0 → ℝ) × ℕ => p.1 ((p.2 : ℝ≥0) / 2 ^ m) :=
    measurable_from_prod_countable_left fun k => by simp only; exact measurable_pi_apply _
  exact h1.comp (hW.prodMk (hτ.mul_const _).nat_ceil)

/-- Surrogate for the value at time `t` of a path known through its rational values. -/
def fva2d_evQ (x : ℚ → ℝ) (t : ℝ) : ℝ :=
  limsup (fun m : ℕ => x ((⌈t * 2 ^ m⌉₊ : ℚ) / 2 ^ m)) atTop

lemma fva2d_evQ_eq {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    fva2d_evQ (fun r : ℚ => f r) t = f (max t 0) := by
  have h1 : Tendsto (fun m : ℕ => (((⌈t * 2 ^ m⌉₊ : ℚ) / 2 ^ m : ℚ) : ℝ)) atTop (𝓝 (max t 0)) := by
    have := (NNReal.continuous_coe.tendsto _).comp (fva2d_tendsto_dy t)
    rw [Function.comp_def] at this
    convert this using 2 with m
    · simp [fva2d_dy]
    · simp [Real.coe_toNNReal']
  exact ((hf.tendsto _).comp h1).limsup_eq

lemma fva2d_measurable_evQ {δ : Type*} [MeasurableSpace δ] {X : δ → ℚ → ℝ} {τ : δ → ℝ}
    (hX : Measurable X) (hτ : Measurable τ) : Measurable fun x => fva2d_evQ (X x) (τ x) := by
  refine Measurable.limsup fun m => ?_
  have h1 : Measurable fun p : (ℚ → ℝ) × ℕ => p.1 ((p.2 : ℚ) / 2 ^ m) :=
    measurable_from_prod_countable_left fun k => by simp only; exact measurable_pi_apply _
  exact h1.comp (hX.prodMk (hτ.mul_const _).nat_ceil)

lemma fva2d_toNNReal_sub {H : ℝ} (hH : 0 ≤ H) (h : ℝ≥0) :
    (H - h).toNNReal = H.toNNReal - h := by
  apply NNReal.eq
  rcases le_total (h : ℝ) H with h1 | h1
  · have h2 : h ≤ H.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hH]; exact h1
    rw [Real.coe_toNNReal _ (by linarith), NNReal.coe_sub h2, Real.coe_toNNReal _ hH]
  · have h2 : H.toNNReal ≤ h := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hH]; exact h1
    rw [Real.toNNReal_of_nonpos (by linarith), tsub_eq_zero_of_le h2]

lemma fva2d_measurableSet_freq {δ : Type*} [MeasurableSpace δ] {p : ℕ → δ → Prop}
    (h : ∀ n, MeasurableSet {x | p n x}) : MeasurableSet {x | ∃ᶠ n in atTop, p n x} := by
  have : {x | ∃ᶠ n in atTop, p n x} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {x | p n x} := by
    ext x; simp [frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => h n

end FV
