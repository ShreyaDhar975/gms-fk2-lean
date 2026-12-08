import FV.OuterArcDefs
import FV.OuterArcMeas
import FV.OuterArcRec

/-!
# FV Lemma 22 (`lem:outer-forward-exits`, l.2444-2500)

Almost surely, at the right endpoint `t` of every maximal forward cone interval `[s,t] ⊆ [0,∞)`
of the correlated Brownian motion `Z`, both coordinates go below their values at `t` arbitrarily
soon after `t`.

* `fvo_strict_after`: a.s., for every rational `r > 0` and every eligible `a ∈ [0, r)` in the
  definition of `A_r`, the weak inequalities `Z ≥ Z(a)` are strict on `(a, r]` (time-reversed
  Corollary 8 on `(a, r)`, time-reversed records at the fixed time `r`).
* `fvo_maxFwd_eq_T` (deterministic): under this strictness and recurrence of the first coordinate,
  the right endpoint of every maximal forward cone interval is one of the countably many times
  `fvo_T r N w` (`r ∈ ℚ`, `N ∈ ℕ`, `0 < r ≤ N`).
* `fvo_outer_forward_exits`: the lemma, from the strong Markov property at those times.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace FV

open GMS GMS.FK2

/-- **Strictness on `(a, r]`** (proof of Lemma 22, l.2476-2479): a.s., for every rational `r > 0`,
every eligible `a ∈ fvo_Sset r (Z ω)` with `a < r` has `Z(u) > Z(a)` in both coordinates for all
`u ∈ (a, r]`. -/
theorem fvo_strict_after (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → PathL}
    (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, ∀ r : ℚ, 0 < (r : ℝ) → ∀ a ∈ fvo_Sset r (Z ω), a < r →
      ∀ u ∈ Ioc a (r : ℝ), (Z ω a).1 < (Z ω u).1 ∧ (Z ω a).2 < (Z ω u).2 := by
  rw [ae_all_iff]
  intro r
  by_cases hr : 0 < (r : ℝ)
  swap
  · exact Eventually.of_forall fun _ h => absurd h hr
  filter_upwards [fva2d_cone_strict hWil hp0 hp1 (fva2r_isCorrBM_rev hZ hr.le),
    fva2r_records_rev (fva2d_firstPassageDip hWil) CTE Blu hp0 hp1 hZ hr] with ω hC hR _ a ha har
  set R : ℝ := (r : ℝ) with hRdef
  have hRev : ∀ x, 0 ≤ x → x ≤ R → fva2r_revP R (Z ω) x = Z ω (R - x) - Z ω R := by
    intro x hx0 hxR
    rw [fva2r_revP_apply, max_eq_left hx0, min_eq_left hxR, max_eq_right hxR]
    ext <;> simp <;> ring
  have ha0 : 0 ≤ a := ha.1.1
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hur | hur
  · -- `u < r`: reversed Corollary 8 on the window `[r - u', r - a]`, `u' = (u + r)/2`
    set u' := (u + R) / 2 with hu'
    have hC' := hC (R - u') (R - a) (by linarith) (by linarith [hu.1]) (fun x hx => by
      have hx1 : 0 ≤ x := by linarith [hx.1]
      have hx2 : x ≤ R := by linarith [hx.2]
      have hmem : R - x ∈ Icc a R := ⟨by linarith [hx.2], by linarith [hx1]⟩
      have := ha.2 _ hmem
      simp only [InCone]
      rw [hRev x hx1 hx2, hRev (R - a) (by linarith) (by linarith), sub_sub_cancel]
      simp only [Prod.fst_sub, Prod.snd_sub]
      constructor <;> linarith [this.1, this.2]) (R - u) ⟨by linarith, by linarith [hu.1]⟩
    rw [hRev (R - a) (by linarith) (by linarith), hRev (R - u) (by linarith) (by linarith [hu.1]),
      sub_sub_cancel, sub_sub_cancel] at hC'
    simp only [Prod.fst_sub, Prod.snd_sub] at hC'
    constructor <;> linarith [hC'.1, hC'.2]
  · -- `u = r`: a reversed record time `a' ∈ (a, r)` has `Z(a') < Z(r)`
    subst hur
    obtain ⟨a', ha', -, h'⟩ := hR (R - a) (by linarith)
    have h1 := h' R ⟨ha'.2, le_rfl⟩
    have h2 := ha.2 a' ⟨by linarith [ha'.1], ha'.2.le⟩
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Deterministic part of Lemma 22** (l.2486-2496): for a continuous path with the strictness of
`fvo_strict_after` and with `inf_{u ≥ 0} w₁(u) = -∞`, the right endpoint of every maximal forward
cone interval is `fvo_T r N w` for some rational `r > 0` and natural `N ≥ r`. -/
theorem fvo_maxFwd_eq_T {w : ℝ → ℝ × ℝ} (hw : Continuous w)
    (hS : ∀ r : ℚ, 0 < (r : ℝ) → ∀ a ∈ fvo_Sset r w, a < r →
      ∀ u ∈ Ioc a (r : ℝ), (w a).1 < (w u).1 ∧ (w a).2 < (w u).2)
    (hrec : ∀ M : ℝ, ∃ u ≥ 0, (w u).1 < M) {s t : ℝ} (h : fvo_MaxFwd w s t) :
    ∃ r : ℚ, ∃ N : ℕ, 0 < (r : ℝ) ∧ (r : ℝ) ≤ N ∧ fvo_T r N w = t := by
  obtain ⟨hs0, ⟨hst, hin, hle1, hle2, heq⟩, hmax⟩ := h
  obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hst
  obtain ⟨N, hN⟩ := exists_nat_gt t
  set R : ℝ := (r : ℝ) with hRdef
  have hR0 : 0 < R := lt_of_le_of_lt hs0 hsr
  have hRN : R ≤ N := by linarith
  refine ⟨r, N, hR0, hRN, ?_⟩
  -- `s` is eligible
  have hsS : s ∈ fvo_Sset R w := by
    refine ⟨⟨hs0, hsr.le⟩, fun u hu => ?_⟩
    rcases lt_or_eq_of_le hu.1 with h' | h'
    · have := hin u ⟨h', hu.2.trans_lt hrt⟩
      exact ⟨this.1.le, this.2.le⟩
    · subst h'; exact ⟨le_rfl, le_rfl⟩
  set a := fvo_A R w with ha_def
  have haS : a ∈ fvo_Sset R w := fvo_A_mem hR0.le hw
  have has : a ≤ s := csInf_le ⟨0, fun _ hx => hx.1.1⟩ hsS
  have hwas := haS.2 s ⟨has, hsr.le⟩
  have hA : a = s := by
    by_contra hne
    have has' : a < s := lt_of_le_of_ne has hne
    have hS' := hS r hR0 a haS (has'.trans hsr)
    set c := w a
    set C : Set ℝ := {u | R ≤ u ∧ ((w u).1 ≤ c.1 ∨ (w u).2 ≤ c.2)} with hC
    -- `C` is nonempty by recurrence
    obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_isMinOn
      (nonempty_Icc.2 hR0.le) (continuous_fst.comp hw).continuousOn
    obtain ⟨u0, hu0, hu0M⟩ := hrec (min (w m).1 c.1)
    have hu0R : R < u0 := by
      by_contra hle
      push Not at hle
      have := hm ⟨hu0, hle⟩
      simp only [mem_ofPred_eq, Function.comp] at this
      linarith [min_le_left (w m).1 c.1]
    have hCne : C.Nonempty := ⟨u0, hu0R.le, Or.inl (by linarith [min_le_right (w m).1 c.1])⟩
    have hCcl : IsClosed C :=
      isClosed_Ici.inter ((isClosed_le (continuous_fst.comp hw) continuous_const).union
        (isClosed_le (continuous_snd.comp hw) continuous_const))
    have hCbdd : BddBelow C := ⟨R, fun _ hx => hx.1⟩
    set b := sInf C
    have hbC : b ∈ C := hCcl.csInf_mem hCne hCbdd
    have hRb : R < b := by
      rcases lt_or_eq_of_le hbC.1 with h' | h'
      · exact h'
      · exfalso
        have := hS' R ⟨has'.trans hsr, le_rfl⟩
        rcases hbC.2 with h2 | h2 <;> rw [h'] at this <;> linarith [this.1, this.2]
    have hstrict : ∀ u ∈ Ioo a b, c.1 < (w u).1 ∧ c.2 < (w u).2 := by
      intro u hu
      rcases le_or_gt u R with huR | huR
      · exact hS' u ⟨hu.1, huR⟩
      · have hnot : u ∉ C := fun huC => absurd (csInf_le hCbdd huC) (not_le.2 hu.2)
        simp only [hC, mem_ofPred_eq, not_and, not_or, not_le] at hnot
        exact hnot huR.le
    have hlim : c.1 ≤ (w b).1 ∧ c.2 ≤ (w b).2 := by
      have hev : ∀ᶠ u in 𝓝[<] b, u ∈ Ioo a b := Ioo_mem_nhdsLT (has'.trans (hsr.trans hRb))
      constructor
      · refine ge_of_tendsto (((continuous_fst.comp hw).tendsto b).mono_left nhdsWithin_le_nhds)
          (hev.mono fun u hu => (hstrict u hu).1.le)
      · refine ge_of_tendsto (((continuous_snd.comp hw).tendsto b).mono_left nhdsWithin_le_nhds)
          (hev.mono fun u hu => (hstrict u hu).2.le)
    have hFwd : fvo_FwdCone w a b := by
      refine ⟨has'.trans (hsr.trans hRb), hstrict, hlim.1, hlim.2, ?_⟩
      rcases hbC.2 with h2 | h2
      · exact Or.inl (le_antisymm h2 hlim.1)
      · exact Or.inr (le_antisymm h2 hlim.2)
    have htb : t ≤ b := by
      by_contra hbt
      push Not at hbt
      have := hin b ⟨hsr.trans hRb, hbt⟩
      rcases hbC.2 with h2 | h2 <;> linarith [this.1, this.2, hwas.1, hwas.2]
    exact hmax ⟨a, b, haS.1.1, hFwd, has, htb, Or.inl has'⟩
  -- `a = s`: then `fvo_T r N w = t`
  have htTS : t ∈ fvo_TS R N w := by
    refine ⟨⟨hrt.le, hN.le⟩, ?_⟩
    rw [← ha_def, hA]
    rcases heq with h' | h'
    · exact Or.inl h'.le
    · exact Or.inr (Or.inl h'.le)
  have hTt : fvo_T R N w ≤ t := fvo_T_le_of_mem htTS
  have hTmem := fvo_T_mem hRN hw
  refine le_antisymm hTt ?_
  by_contra hlt
  push Not at hlt
  have hlt' : fvo_T R N w < t := hlt
  have := hin (fvo_T R N w) ⟨hsr.trans_le hTmem.1.1, hlt'⟩
  obtain ⟨-, h2⟩ := hTmem
  rw [← ha_def, hA] at h2
  rcases h2 with h2 | h2 | h2
  · linarith [this.1]
  · linarith [this.2]
  · linarith

/-- **Lemma 22** (`lem:outer-forward-exits`): almost surely, at the right endpoint `t` of every
maximal forward cone interval `[s,t] ⊆ [0,∞)` of `Z`, both coordinates go below their values at
`t` arbitrarily soon after `t`. -/
theorem fvo_outer_forward_exits (SM : Imported.StrongMarkovStop) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → PathL} (hZ : IsCorrBM P p Z) :
    ∀ᵐ ω ∂P, fvo_ExitProp (Z ω) := by
  have hrec : ∀ᵐ ω ∂P, ∀ r : ℚ, ∀ N : ℕ, 0 < (r : ℝ) → (r : ℝ) ≤ N →
      ∀ ε > 0, ∃ x ∈ Ioo 0 ε,
        (∀ y ∈ Ico 0 x, (Z ω (fvo_T r N (Z ω) + x)).1 < (Z ω (fvo_T r N (Z ω) + y)).1 ∧
          (Z ω (fvo_T r N (Z ω) + x)).2 < (Z ω (fvo_T r N (Z ω) + y)).2) ∧
        (Z ω (fvo_T r N (Z ω) + x)).1 < (Z ω (fvo_T r N (Z ω))).1 ∧
          (Z ω (fvo_T r N (Z ω) + x)).2 < (Z ω (fvo_T r N (Z ω))).2 := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro N
    by_cases hr : 0 < (r : ℝ) ∧ (r : ℝ) ≤ N
    · have hσ := SM P p Z hp0 hp1 hZ (fun w : PathL => fvo_T r N w) (fvo_T_measurable r N)
        (fvo_T_nonneg hr.1.le hr.2) (fvo_T_galmarino hr.1.le hr.2)
      filter_upwards [fva2r_records_after (fva2d_firstPassageDip hWil) CTE Blu hp0 hp1
        (fun ω => fvo_T r N (Z ω)) hσ] with ω hω _ _
      exact hω
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hr
  filter_upwards [fvo_strict_after hWil CTE Blu hp0 hp1 hZ, fvo_recurrent hWil CTE Blu hp0 hp1 hZ,
    hrec] with ω hS hR hT
  intro s t hst ε hε
  obtain ⟨r, N, hr, hrN, hTt⟩ := fvo_maxFwd_eq_T (Z ω).continuous hS hR.1 hst
  obtain ⟨x, hx, -, hx1, hx2⟩ := hT r N hr hrN ε hε
  rw [hTt] at hx1 hx2
  exact ⟨t + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx1, hx2⟩

end FV
