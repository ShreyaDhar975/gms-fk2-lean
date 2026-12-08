import FV.BrownianDip2

/-!
# FV §2.4, step (A) of Lemma 7 — the first-passage side (Williams' time reversal)

`fva2d_Uside`: for a standard Brownian motion `β` and rationals `0 < b₀ < b₁ < q`, with
`ℓ = min_{[b₀,b₁]} β` and `T` the first hit of `ℓ` after `q` (if `β(q) > ℓ`), a.s.
`β(T − h_n) − ℓ ≤ 6 e_n` for infinitely many `n`.

Proof: the weak Markov property at the fixed time `q` (`IsPreBrownianReal.indepFun_shift`) makes
the level gap `a = β(q) − ℓ` independent of the post-`q` motion `Y`; for fixed `a > 0`, the
time-reversed `Y` from its first passage at `−a` is a 3-dimensional Bessel process stopped at its
last exit from `a` (Williams; premise `FV.Imported.WilliamsReversal`), whose germ is controlled by
`fva2d_bes3_germ`; Fubini over `a` (`fva2_null_of_indep`) concludes.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace FV

/-- The 3-dimensional Bessel process `R(s) = |X(s)|` of a 3-dimensional process `X`. -/
def fva2d_bes {Ω : Type*} (X : Fin 3 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  √(∑ i, X i s ω ^ 2)

namespace Imported

/-- **Williams' time reversal of Brownian motion at a first passage time** (classical; D. Williams,
*Path decomposition and continuity of local time for one-dimensional diffusions I*, Proc. London
Math. Soc. 28 (1974); Revuz–Yor, *Continuous Martingales and Brownian Motion*, Ch. VII,
Cor. (4.6); Rogers–Williams, *Diffusions, Markov Processes and Martingales* Vol. 1, III.49).
Let `β` be a standard Brownian motion, `a > 0`, and `T_a = inf{t : β(t) = −a}`. Then the
time-reversed path `(β(T_a − h) − β(T_a))_{0 ≤ h ≤ T_a} = (β(T_a − h) + a)_{h ≤ T_a}` has the law
of a 3-dimensional Bessel process `R = |X|` (`X` a 3-dimensional standard Brownian motion) run up
to its last exit time `γ_a = sup{s : R(s) = a}`. Both processes are extended by the constant `a`
after their lifetimes (`ℝ≥0`-truncated subtraction, `min h γ_a`), and equality of laws is stated on
measurable sets of the product σ-algebra of `ℝ≥0 → ℝ` (both maps are a.e.-measurable since the
paths are a.s. continuous; null events such as `T_a = ∞` do not matter). -/
def WilliamsReversal : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (β : ℝ≥0 → Ω → ℝ),
    IsBrownianReal β P →
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : Fin 3 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (X i) P') →
    iIndepFun (fun i ω' t => X i t ω') P' →
  ∀ a : ℝ, 0 < a → ∀ E : Set (ℝ≥0 → ℝ), MeasurableSet E →
    P {ω | (fun h : ℝ≥0 => β (sInf {t | β t ω = -a} - h) ω + a) ∈ E} =
      P' {ω' | (fun h : ℝ≥0 => fva2d_bes X (min h (sSup {s | fva2d_bes X s ω' = a})) ω') ∈ E}

end Imported

/-! ## Path functionals on rational values -/

/-- Rational values of a path. -/
def fva2d_pathQ {Ω : Type*} (β : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℚ → ℝ := fun r => β (r : ℝ).toNNReal ω

/-- `min_{[b₀,b₁]}` over rationals. -/
def fva2d_lev (x : ℚ → ℝ) (b0 b1 : ℚ) : ℝ := ⨅ r : {r : ℚ // b0 ≤ r ∧ r ≤ b1}, x r

/-- First hit of the level after `q` (capped at `M`). -/
def fva2d_Hx (x : ℚ → ℝ) (b0 b1 q : ℚ) (M : ℕ) : ℝ := fva2d_hitQ x (fva2d_lev x b0 b1) q M

/-- The first-passage germ property along `h_n`. -/
def fva2d_F1 (x : ℚ → ℝ) (b0 b1 q : ℚ) (M : ℕ) : Prop :=
  ∃ᶠ n in atTop, fva2d_evQ x (fva2d_Hx x b0 b1 q M - fva2d_h n) - fva2d_lev x b0 b1 ≤
    6 * fva2d_e n

lemma fva2d_measurable_lev (b0 b1 : ℚ) : Measurable fun x : ℚ → ℝ => fva2d_lev x b0 b1 :=
  Measurable.iInf fun _ => measurable_pi_apply _

lemma fva2d_measurable_Hx (b0 b1 q : ℚ) (M : ℕ) : Measurable fun x : ℚ → ℝ => fva2d_Hx x b0 b1 q M :=
  fva2d_measurable_hitQ (X := id) (fun r => measurable_pi_apply r) (fva2d_measurable_lev b0 b1) _ _

lemma fva2d_aemeasurable_pathQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ℝ≥0 → Ω → ℝ} (hβ : IsPreBrownianReal β P) : AEMeasurable (fva2d_pathQ β) P :=
  AEMeasurable.of_eval fun r => hβ.aemeasurable _

lemma fva2d_isFirst_shift {f g : ℝ → ℝ} {ℓ q T : ℝ} (h : fva2d_IsFirst f ℓ q T)
    (hg : ∀ t, 0 ≤ t → g t = f (q + t) - f q) : fva2d_IsFirst g (ℓ - f q) 0 (T - q) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, ?_, fun r hr1 hr2 => ?_⟩
  · rw [hg _ (by linarith), add_sub_cancel, h2]
  · rw [hg r hr1]
    have := h3 (q + r) (by linarith) (by linarith)
    linarith

lemma fva2d_sInf_eq {Y : ℝ≥0 → ℝ} {ℓ H : ℝ} (h : fva2d_IsFirst (fun t => Y t.toNNReal) ℓ 0 H) :
    sInf {t : ℝ≥0 | Y t = ℓ} = H.toNNReal := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmem : H.toNNReal ∈ {t : ℝ≥0 | Y t = ℓ} := h2
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hmem) (le_csInf ⟨_, hmem⟩ fun t ht => ?_)
  by_contra hlt
  push Not at hlt
  have hlt' : (t : ℝ) < H := by
    have := (Real.lt_toNNReal_iff_coe_lt).1 hlt
    exact this
  have := h3 t t.2 hlt'
  simp only [Real.toNNReal_coe] at this
  rw [show Y t = ℓ from ht] at this
  exact lt_irrefl _ this

lemma fva2d_toNNReal_max (x : ℝ) : (max x 0).toNNReal = x.toNNReal := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  · rw [max_eq_left h]

/-! ## The Bessel side -/

section bessel

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The stopped Bessel process has the germ property along `h_n`. -/
lemma fva2d_bes_stopped {X : Fin 3 → ℝ≥0 → Ω' → ℝ} (hX : ∀ i, IsPreBrownianReal (X i) P')
    (hind : iIndepFun (fun i ω t => X i t ω) P') (a : ℝ) :
    ∀ᵐ ω ∂P', ∃ᶠ n in atTop, fva2d_bes X (min (fva2d_h n) (sSup {s | fva2d_bes X s ω = a})) ω ≤
      6 * fva2d_e n := by
  have h0 : ∀ᵐ ω ∂P', ∀ i, X i 0 ω = 0 := ae_all_iff.2 fun i => (hX i).eval_zero_ae_eq_zero
  filter_upwards [fva2d_bes3_germ hX hind, h0] with ω hg h0
  set γ := sSup {s | fva2d_bes X s ω = a}
  by_cases hγ : γ = 0
  · refine Frequently.of_forall fun n => ?_
    rw [hγ, min_eq_right zero_le]
    have : fva2d_bes X 0 ω = 0 := by simp [fva2d_bes, h0]
    rw [this]
    exact mul_nonneg (by norm_num) (fva2d_e_pos n).le
  · have hγ' : (0 : ℝ) < γ := by
      have := pos_iff_ne_zero.2 hγ
      exact_mod_cast this
    have hev : ∀ᶠ n in atTop, ((fva2d_h n : ℝ≥0) : ℝ) < γ :=
      fva2d_tendsto_h.eventually (gt_mem_nhds hγ')
    refine (hg.and_eventually hev).mono fun n ⟨h1, h2⟩ => ?_
    rw [min_eq_left (by exact_mod_cast h2.le)]
    exact h1

end bessel

/-! ## The first-passage germ -/

section Uside

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Williams event for the post-`q` motion (path, level gap). -/
def fva2d_SU (M : ℝ) : Set ((ℚ → ℝ) × ℝ) :=
  {p | 0 < p.2 ∧ fva2d_hitQ p.1 (-p.2) 0 M < M ∧
    ¬ ∃ᶠ n in atTop, fva2d_evQ p.1 (fva2d_hitQ p.1 (-p.2) 0 M - fva2d_h n) + p.2 ≤ 6 * fva2d_e n}

lemma fva2d_measurableSet_SU (M : ℝ) : MeasurableSet (fva2d_SU M) := by
  have hH : Measurable fun p : (ℚ → ℝ) × ℝ => fva2d_hitQ p.1 (-p.2) 0 M :=
    fva2d_measurable_hitQ (X := Prod.fst) (fun r => (measurable_pi_apply r).comp measurable_fst)
      measurable_snd.neg _ _
  have h3 : MeasurableSet {p : (ℚ → ℝ) × ℝ | ∃ᶠ n in atTop,
      fva2d_evQ p.1 (fva2d_hitQ p.1 (-p.2) 0 M - fva2d_h n) + p.2 ≤ 6 * fva2d_e n} :=
    fva2d_measurableSet_freq fun n => measurableSet_le
      ((fva2d_measurable_evQ measurable_fst (hH.sub_const _)).add measurable_snd) measurable_const
  have : fva2d_SU M = {p : (ℚ → ℝ) × ℝ | 0 < p.2} ∩ ({p | fva2d_hitQ p.1 (-p.2) 0 M < M} ∩
      {p : (ℚ → ℝ) × ℝ | ∃ᶠ n in atTop,
        fva2d_evQ p.1 (fva2d_hitQ p.1 (-p.2) 0 M - fva2d_h n) + p.2 ≤ 6 * fva2d_e n}ᶜ) := rfl
  rw [this]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt hH measurable_const).inter h3.compl)

/-- Fibres of the Williams event are null (Williams' reversal + Bessel germ). -/
lemma fva2d_SU_fibre (hW : Imported.WilliamsReversal) {Y : ℝ≥0 → Ω → ℝ} (hY : IsBrownianReal Y P)
    (hY0 : ∀ ω, Y 0 ω = 0)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Fin 3 → ℝ≥0 → Ω' → ℝ} (hX : ∀ i, IsBrownianReal (X i) P')
    (hXi : iIndepFun (fun i ω t => X i t ω) P') {M : ℝ} (hM : 0 < M) (a : ℝ) :
    P {ω | (fva2d_pathQ Y ω, a) ∈ fva2d_SU M} = 0 := by
  by_cases ha : 0 < a
  swap
  · have : {ω | (fva2d_pathQ Y ω, a) ∈ fva2d_SU M} = ∅ := by
      ext ω; simp only [fva2d_SU, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => ha h.1
    rw [this, measure_empty]
  let E : Set (ℝ≥0 → ℝ) := {z | ∃ᶠ n in atTop, z (fva2d_h n) ≤ 6 * fva2d_e n}
  have hE : MeasurableSet E :=
    fva2d_measurableSet_freq fun n => measurableSet_le (measurable_pi_apply _) measurable_const
  have hnull : P {ω | (fun h : ℝ≥0 => Y (sInf {t | Y t ω = -a} - h) ω + a) ∈ Eᶜ} = 0 := by
    rw [hW P Y hY P' X hX hXi a ha Eᶜ hE.compl]
    have := fva2d_bes_stopped (fun i => (hX i).toIsPreBrownianReal) hXi a
    rw [ae_iff] at this
    simpa [E] using this
  have hcont : P {ω | ¬ Continuous (Y · ω)} = 0 := ae_iff.1 hY.cont
  refine measure_mono_null (fun ω hω => ?_) (measure_union_null hcont hnull)
  by_cases hc : Continuous (Y · ω)
  swap
  · exact Or.inl hc
  right
  obtain ⟨-, hH, hnot⟩ := hω
  dsimp only at hH hnot
  set g : ℝ → ℝ := fun t => Y t.toNNReal ω with hg
  have hgc : Continuous g := hc.comp continuous_real_toNNReal
  have hpath : fva2d_pathQ Y ω = fun r : ℚ => g r := rfl
  rw [hpath] at hH hnot
  rw [← fva2d_hit_eq_hitQ] at hH hnot
  have hg0 : -a < g 0 := by simp [hg, hY0, ha]
  have hfirst := fva2d_hit_isFirst hgc hg0 hM hH
  set H := fva2d_hit g (-a) 0 M
  have hsInf := fva2d_sInf_eq (Y := fun t => Y t ω) (ℓ := -a) (H := H) hfirst
  simp only [mem_compl_iff, E, mem_ofPred_eq]
  intro hfr
  apply hnot
  refine hfr.mono fun n hn => ?_
  rw [fva2d_evQ_eq hgc]
  simp only [hg, fva2d_toNNReal_max, fva2d_toNNReal_sub hfirst.1]
  rw [hsInf] at hn
  exact hn

/-- **The first-passage germ** (Williams). -/
theorem fva2d_Uside (hW : Imported.WilliamsReversal) {β : ℝ≥0 → Ω → ℝ} (hβ : IsBrownianReal β P)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Fin 3 → ℝ≥0 → Ω' → ℝ} (hX : ∀ i, IsBrownianReal (X i) P')
    (hXi : iIndepFun (fun i ω t => X i t ω) P') :
    ∀ᵐ ω ∂P, ∀ b0 b1 q : ℚ, ∀ M : ℕ, 0 < b0 → b0 < b1 → b1 < q → (q : ℝ) < M →
      fva2d_lev (fva2d_pathQ β ω) b0 b1 < fva2d_pathQ β ω q →
      fva2d_Hx (fva2d_pathQ β ω) b0 b1 q M < M → fva2d_F1 (fva2d_pathQ β ω) b0 b1 q M := by
  refine ae_all_iff.2 fun b0 => ae_all_iff.2 fun b1 => ae_all_iff.2 fun q => ae_all_iff.2 fun M => ?_
  by_cases hcond : 0 < b0 ∧ b0 < b1 ∧ b1 < q ∧ (q : ℝ) < M
  swap
  · exact Eventually.of_forall fun ω h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hcond
  obtain ⟨hb0, hb01, hb1q, hqM⟩ := hcond
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (hb0.trans (hb01.trans hb1q)).le
  set qn : ℝ≥0 := (q : ℝ).toNNReal
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => β (qn + t) ω - β qn ω
  have hY : IsBrownianReal Y P := hβ.shift qn
  have hle : ∀ r : {r : ℚ // b0 ≤ r ∧ r ≤ b1}, ((r : ℚ) : ℝ).toNNReal ≤ qn := fun r =>
    Real.toNNReal_le_toNNReal (by exact_mod_cast r.2.2.trans hb1q.le)
  let φ : (Iic qn → ℝ) → ℝ := fun z =>
    z ⟨qn, show qn ≤ qn from le_rfl⟩ -
      ⨅ r : {r : ℚ // b0 ≤ r ∧ r ≤ b1}, z ⟨((r : ℚ) : ℝ).toNNReal, show _ ≤ qn from hle r⟩
  have hφ : Measurable φ :=
    (measurable_pi_apply _).sub (Measurable.iInf fun r => measurable_pi_apply _)
  let a : Ω → ℝ := fun ω => φ (fun t => β t ω)
  have ha_eq : ∀ ω, a ω = fva2d_pathQ β ω q - fva2d_lev (fva2d_pathQ β ω) b0 b1 := fun _ => rfl
  have hma : AEMeasurable a P := by
    have : a = (fun x : ℚ → ℝ => x q - fva2d_lev x b0 b1) ∘ fva2d_pathQ β := by
      funext ω; exact ha_eq ω
    rw [this]
    exact ((measurable_pi_apply _).sub (fva2d_measurable_lev b0 b1)).comp_aemeasurable
      (fva2d_aemeasurable_pathQ hβ.toIsPreBrownianReal)
  have hind : IndepFun a (fva2d_pathQ Y) P :=
    (hβ.toIsPreBrownianReal.indepFun_shift qn).symm.comp (φ := φ)
      (ψ := fun g : ℝ≥0 → ℝ => fun r : ℚ => g (r : ℝ).toNNReal) hφ
      (Measurable.of_eval fun r => measurable_pi_apply _)
  have hMq : (0 : ℝ) < M - q := by linarith
  have hnull := fva2_null_of_indep (fva2d_aemeasurable_pathQ hY.toIsPreBrownianReal) hma hind.symm
    (fva2d_measurableSet_SU (M - q)) fun a' =>
      fva2d_SU_fibre hW hY (fun ω => by simp [Y]) hX hXi hMq a'
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, hβ.cont] with ω hS hc _ _ _ _ hℓ hHx
  -- the deterministic translation
  set x := fva2d_pathQ β ω
  set fu : ℝ → ℝ := fun t => β t.toNNReal ω with hfu
  have hfuc : Continuous fu := hc.comp continuous_real_toNNReal
  have hx : x = fun r : ℚ => fu r := rfl
  set ℓ := fva2d_lev x b0 b1
  have hHx' : fva2d_Hx x b0 b1 q M = fva2d_hit fu ℓ q M := rfl
  rw [hHx'] at hHx
  have hℓ' : ℓ < fu q := hℓ
  have hfirst := fva2d_hit_isFirst hfuc hℓ' hqM hHx
  set Hx := fva2d_hit fu ℓ q M
  set g : ℝ → ℝ := fun t => Y t.toNNReal ω with hg
  have hgc : Continuous g := by
    have : Continuous fun t : ℝ≥0 => Y t ω :=
      (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    exact this.comp continuous_real_toNNReal
  have hgfu : ∀ t, 0 ≤ t → g t = fu (q + t) - fu q := fun t ht => by
    simp only [hg, hfu, Y]
    rw [Real.toNNReal_add hq0 ht]
  have hfirstY := fva2d_isFirst_shift hfirst hgfu
  have hpY : fva2d_pathQ Y ω = fun r : ℚ => g r := rfl
  have hY0 : ℓ - fu q < g 0 := by
    have : g 0 = 0 := by simp [hg, Y]
    rw [this]; linarith
  have hHY : fva2d_hit g (ℓ - fu q) 0 (M - q) = Hx - q :=
    fva2d_hit_eq hgc (by linarith [fva2d_hit_le (f := fu) (ℓ := ℓ) hqM]) hY0 hfirstY
  have haω : a ω = fu q - ℓ := ha_eq ω
  have hpos : 0 < a ω := by rw [haω]; linarith
  have hnotS := hS
  simp only [fva2d_SU, mem_ofPred_eq, not_and, not_not] at hnotS
  have hneg : -a ω = ℓ - fu q := by rw [haω]; ring
  rw [hpY, ← fva2d_hit_eq_hitQ, hneg, hHY] at hnotS
  have hfr := hnotS hpos (by linarith)
  -- `Hx > q`
  have hHq : q < Hx := by
    rcases lt_or_eq_of_le hfirst.1 with h | h
    · exact h
    · exfalso; have := hfirst.2.1; rw [← h] at this; linarith
  have hev : ∀ᶠ n in atTop, ((fva2d_h n : ℝ≥0) : ℝ) < Hx - q :=
    fva2d_tendsto_h.eventually (gt_mem_nhds (by linarith))
  refine (hfr.and_eventually hev).mono fun n ⟨h1, h2⟩ => ?_
  show fva2d_evQ (fun r : ℚ => fu r) (Hx - fva2d_h n) - ℓ ≤ _
  rw [fva2d_evQ_eq hfuc]
  rw [fva2d_evQ_eq hgc, hgfu _ (le_max_right _ _)] at h1
  have e1 : max (Hx - q - (fva2d_h n : ℝ)) 0 = Hx - q - fva2d_h n := max_eq_left (by linarith)
  have e2 : max (Hx - (fva2d_h n : ℝ)) 0 = Hx - fva2d_h n := max_eq_left (by linarith)
  rw [e1] at h1
  rw [e2]
  have e3 : (q : ℝ) + (Hx - q - fva2d_h n) = Hx - fva2d_h n := by ring
  rw [e3, haω] at h1
  linarith

end Uside

end FV
