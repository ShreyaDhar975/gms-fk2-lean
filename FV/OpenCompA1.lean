import FV.OpenComp0
import GMSConeTimes.LoopCont

/-!
# `fvz_detConv`, part 1: the continuum maximal cone interval in a real window

For a cone regular, maximally regular path `Z` and a real window `(α, β)` whose endpoints are
not cone data (`fvz_RealPts`), with a rational marked point `q ∈ (α, β)`, there is a cone time
`T` with `[v_Z(T), T] ⊂ (α, β)`, `q ∈ (v_Z(T), T)`, dominating every cone interval in `(α, β)`
containing `q`, and which is the maximal cone time of some rational outer window
`(α', β') ⊃ [α, β]` (`fvz_a_contMax`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS

variable {Z : ℝ → ℝ × ℝ}

/-- Limits of cone intervals of positive length are cone intervals. -/
lemma fvz_a_limCone (hZ : Continuous Z) (hreg : ConeReg Z) {σ : ℕ → ℝ} {T V : ℝ}
    (hσ : ∀ k, IsConeTime Z (σ k)) (hT : Tendsto σ atTop (𝓝 T))
    (hV : Tendsto (fun k => vZ Z (σ k)) atTop (𝓝 V)) (hVT : V < T) :
    IsConeTime Z T ∧ vZ Z T = V := by
  have hZT : Tendsto (fun k => Z (σ k)) atTop (𝓝 (Z T)) := (hZ.tendsto T).comp hT
  have hin : ∀ r ∈ Icc V T, InCone Z T r := by
    have hA : IsClosed {r | InCone Z T r} :=
      (isClosed_le continuous_const (continuous_fst.comp hZ)).inter
        (isClosed_le continuous_const (continuous_snd.comp hZ))
    have hIoo : Ioo V T ⊆ {r | InCone Z T r} := by
      intro r hr
      have hev : ∀ᶠ k in atTop, vZ Z (σ k) < r ∧ r < σ k :=
        (hV.eventually (gt_mem_nhds hr.1)).and (hT.eventually (lt_mem_nhds hr.2))
      have hc : ∀ᶠ k in atTop, InCone Z (σ k) r := hev.mono fun k hk =>
        inCone_Icc_vZ hZ (hσ k) (LP.bdd_coneSet hreg _) r ⟨hk.1.le, hk.2.le⟩
      exact ⟨le_of_tendsto ((continuous_fst.tendsto _).comp hZT) (hc.mono fun k hk => hk.1),
        le_of_tendsto ((continuous_snd.tendsto _).comp hZT) (hc.mono fun k hk => hk.2)⟩
    intro r hr
    rw [← closure_Ioo hVT.ne] at hr
    exact closure_minimal hIoo hA hr
  have hcone : IsConeTime Z T := ⟨V, hVT, hin⟩
  have hle : vZ Z T ≤ V := csInf_le (LP.bdd_coneSet hreg T) ⟨hVT, hin⟩
  refine ⟨hcone, ?_⟩
  by_contra hne
  have hlt : vZ Z T < V := lt_of_le_of_ne hle hne
  have hstr := hreg.1 T hcone V ⟨hlt, hVT⟩
  have hprod : ∀ k, ((Z (vZ Z (σ k))).1 - (Z (σ k)).1) *
      ((Z (vZ Z (σ k))).2 - (Z (σ k)).2) = 0 := by
    intro k
    rcases vZ_boundary hZ (hσ k) (LP.bdd_coneSet hreg _) with e | e
    · rw [e, sub_self, zero_mul]
    · rw [e, sub_self, mul_zero]
  have h1 := (hZ.tendsto V).comp hV
  have hlim : Tendsto (fun k => ((Z (vZ Z (σ k))).1 - (Z (σ k)).1) *
      ((Z (vZ Z (σ k))).2 - (Z (σ k)).2)) atTop
      (𝓝 (((Z V).1 - (Z T).1) * ((Z V).2 - (Z T).2))) :=
    (((continuous_fst.tendsto _).comp h1).sub ((continuous_fst.tendsto _).comp hZT)).mul
      (((continuous_snd.tendsto _).comp h1).sub ((continuous_snd.tendsto _).comp hZT))
  have h0 := tendsto_nhds_unique hlim (by simp only [hprod]; exact tendsto_const_nhds)
  rcases mul_eq_zero.1 h0 with h | h
  · linarith [hstr.1]
  · linarith [hstr.2]

/-- Laminarity of cone intervals containing a common interior point. -/
lemma fvz_a_lam (hZ : Continuous Z) (hreg : ConeReg Z)
    (hdv : ∀ s s', IsConeTime Z s → IsConeTime Z s' → vZ Z s = vZ Z s' → s = s')
    {s t a : ℝ} (hs : IsConeTime Z s) (ht : IsConeTime Z t) (has : a ∈ Ioo (vZ Z s) s)
    (hat : a ∈ Ioo (vZ Z t) t) :
    s = t ∨ (vZ Z t < vZ Z s ∧ s < t) ∨ (vZ Z s < vZ Z t ∧ t < s) := by
  rcases LP.cone_laminar hZ hreg hs ht with (h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso; linarith [has.2, hat.1]
  · exfalso; linarith [hat.2, has.1]
  · rcases eq_or_lt_of_le h2 with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨lt_of_le_of_ne h1 (fun e' => e.ne (hdv s t hs ht e'.symm)), e⟩)
  · rcases eq_or_lt_of_le h2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr ⟨lt_of_le_of_ne h1 (fun e' => e.ne (hdv t s ht hs e'.symm)), e⟩)

/-- A maximal cone time dominates every cone interval of the window sharing an interior
point. -/
lemma fvz_a_dom (hZ : Continuous Z) (hreg : ConeReg Z)
    (hdv : ∀ s s', IsConeTime Z s → IsConeTime Z s' → vZ Z s = vZ Z s' → s = s')
    {I : Set ℝ} {t σ a : ℝ} (ht : IsMaximalConeTime Z I t) (hat : a ∈ Ioo (vZ Z t) t)
    (hσ : IsConeTime Z σ) (hσI : Icc (vZ Z σ) σ ⊆ I) (haσ : a ∈ Ioo (vZ Z σ) σ) :
    vZ Z t ≤ vZ Z σ ∧ σ ≤ t := by
  rcases fvz_a_lam hZ hreg hdv hσ ht.1 haσ hat with e | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst e; exact ⟨le_rfl, le_rfl⟩
  · exact ⟨h1.le, h2.le⟩
  · exact absurd ⟨σ, hσ, hσI, fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩ ht.2.2

/-- **The continuum maximal cone interval of a real window.** -/
theorem fvz_a_contMax (hZ : Continuous Z) (hreg : ConeReg Z) (hcmr : fvz_CMR Z) {α β : ℝ}
    {q : ℚ} (hαq : α < q) (hqβ : (q : ℝ) < β) (hβ : β < 0) (hrp : fvz_RealPts Z α β) :
    ∃ (α' β' : ℚ) (T : ℝ), (α' : ℝ) < α ∧ β < β' ∧ (β' : ℝ) < 0 ∧
      IsMaximalConeTime Z (Ioo (α' : ℝ) β') T ∧ α < vZ Z T ∧ vZ Z T < q ∧ (q : ℝ) < T ∧
      T < β ∧ ∀ σ, IsConeTime Z σ → α < vZ Z σ → vZ Z σ ≤ q → (q : ℝ) ≤ σ → σ < β →
        vZ Z T ≤ vZ Z σ ∧ σ ≤ T := by
  have hdv := hcmr.2.2
  -- outer rational windows
  have hA : ∀ k : ℕ, ∃ a' : ℚ, α - 1 / ((k : ℝ) + 1) < a' ∧ (a' : ℝ) < α := fun k =>
    exists_rat_btwn (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                        linarith)
  have hB : ∀ k : ℕ, ∃ b' : ℚ, β < b' ∧ (b' : ℝ) < min (β + 1 / ((k : ℝ) + 1)) 0 := fun k =>
    exists_rat_btwn (lt_min (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                                linarith) hβ)
  choose αs hαs using hA
  choose βs hβs using hB
  have hCk : ∀ k, ∃ t, IsMaximalConeTime Z (Ioo (αs k : ℝ) (βs k)) t ∧
      (vZ Z t < q ∧ (q : ℝ) < t) := fun k => by
    obtain ⟨t, h1, h2, -⟩ := hcmr.1 (αs k) q (βs k) (by exact_mod_cast (hαs k).2.trans hαq)
      (by exact_mod_cast hqβ.trans (hβs k).1)
      (by exact_mod_cast (hβs k).2.trans_le (min_le_right _ _))
    exact ⟨t, h1, h2⟩
  choose ts hts using hCk
  -- an inner cone interval
  obtain ⟨α'', h1α, h2α⟩ := exists_rat_btwn hαq
  obtain ⟨β'', h1β, h2β⟩ := exists_rat_btwn hqβ
  obtain ⟨t0, ht0, ht0q, -⟩ := hcmr.1 α'' q β'' (by exact_mod_cast h2α) (by exact_mod_cast h1β)
    (by exact_mod_cast h2β.trans hβ)
  have hsub0 : ∀ k, Icc (vZ Z t0) t0 ⊆ Ioo (αs k : ℝ) (βs k) := fun k r hr => by
    have := ht0.2.1 hr
    exact ⟨by linarith [this.1, (hαs k).2], by linarith [this.2, (hβs k).1]⟩
  have hdom0 : ∀ k, vZ Z (ts k) ≤ vZ Z t0 ∧ t0 ≤ ts k := fun k =>
    fvz_a_dom hZ hreg hdv (hts k).1 (hts k).2 ht0.1 (hsub0 k) ht0q
  have hwin : ∀ k, (αs k : ℝ) < vZ Z (ts k) ∧ ts k < βs k := fun k => by
    have hv := LP.vZ_lt' hreg (hts k).1.1
    exact ⟨((hts k).1.2.1 ⟨le_rfl, hv.le⟩).1, ((hts k).1.2.1 ⟨hv.le, le_rfl⟩).2⟩
  have hβs1 : ∀ k, (βs k : ℝ) < β + 1 / ((k : ℝ) + 1) := fun k =>
    (hβs k).2.trans_le (min_le_left _ _)
  have hk1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  -- Bolzano–Weierstrass
  set x : ℕ → ℝ × ℝ := fun k => (vZ Z (ts k), ts k)
  have hxs : ∀ k, x k ∈ Icc ((α - 1, t0) : ℝ × ℝ) (vZ Z t0, β + 1) := fun k => by
    refine ⟨⟨?_, (hdom0 k).2⟩, ⟨(hdom0 k).1, ?_⟩⟩
    · show α - 1 ≤ vZ Z (ts k)
      linarith [(hwin k).1, (hαs k).1, hk1 k]
    · show ts k ≤ β + 1
      linarith [(hwin k).2, hβs1 k, hk1 k]
  obtain ⟨L, -, φ, hφ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc _ _) hxs
  set V := L.1
  set T := L.2
  have hVl : Tendsto (fun k => vZ Z (ts (φ k))) atTop (𝓝 V) :=
    ((continuous_fst.tendsto L).comp hL)
  have hTl : Tendsto (fun k => ts (φ k)) atTop (𝓝 T) :=
    ((continuous_snd.tendsto L).comp hL)
  have hεl : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hVle : V ≤ vZ Z t0 := le_of_tendsto' hVl fun k => (hdom0 _).1
  have hTge : t0 ≤ T := ge_of_tendsto' hTl fun k => (hdom0 _).2
  have hαV : α ≤ V := by
    have : Tendsto (fun k => α - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (α - 0)) :=
      tendsto_const_nhds.sub hεl
    rw [sub_zero] at this
    exact le_of_tendsto_of_tendsto' this hVl fun k => by
      linarith [(hwin (φ k)).1, (hαs (φ k)).1]
  have hTβ : T ≤ β := by
    have : Tendsto (fun k => β + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (β + 0)) :=
      tendsto_const_nhds.add hεl
    rw [add_zero] at this
    exact le_of_tendsto_of_tendsto' hTl this fun k => by
      linarith [(hwin (φ k)).2, hβs1 (φ k)]
  have hVT : V < T := by linarith [ht0q.1, ht0q.2]
  obtain ⟨hTc, hvT⟩ := fvz_a_limCone hZ hreg (fun k => (hts (φ k)).1.1) hTl hVl hVT
  have hαV' : α < V := lt_of_le_of_ne hαV (fun e => (hrp T hTc).2 (hvT.trans e.symm))
  have hTβ' : T < β := lt_of_le_of_ne hTβ (hrp T hTc).1
  have hqT : (q : ℝ) ∈ Ioo (vZ Z T) T := ⟨by rw [hvT]; linarith [ht0q.1],
    by linarith [ht0q.2]⟩
  -- domination of the window's cone intervals by `T`
  have hdomT : ∀ σ, IsConeTime Z σ → α < vZ Z σ → vZ Z σ ≤ q → (q : ℝ) ≤ σ → σ < β →
      vZ Z T ≤ vZ Z σ ∧ σ ≤ T := by
    intro σ hσ h1 h2 h3 h4
    have hq0 : q < (0 : ℚ) := by exact_mod_cast hqβ.trans hβ
    have hne := hcmr.2.1 σ hσ q hq0
    have hqσ : (q : ℝ) ∈ Ioo (vZ Z σ) σ :=
      ⟨lt_of_le_of_ne h2 hne.2, lt_of_le_of_ne h3 (Ne.symm hne.1)⟩
    have hd : ∀ k, vZ Z (ts k) ≤ vZ Z σ ∧ σ ≤ ts k := fun k =>
      fvz_a_dom hZ hreg hdv (hts k).1 (hts k).2 hσ (fun r hr =>
        ⟨by linarith [hr.1, (hαs k).2], by linarith [hr.2, (hβs k).1]⟩) hqσ
    rw [hvT]
    exact ⟨le_of_tendsto' hVl fun k => (hd _).1, ge_of_tendsto' hTl fun k => (hd _).2⟩
  -- for large `k`, the outer maximal time is `T`
  have hev : ∀ᶠ k in atTop, α < vZ Z (ts (φ k)) ∧ ts (φ k) < β :=
    (hVl.eventually (lt_mem_nhds hαV')).and (hTl.eventually (gt_mem_nhds hTβ'))
  obtain ⟨K, hK⟩ := hev.exists
  set k := φ K
  have hTk : ts k = T := by
    have h1 := hdomT (ts k) (hts k).1.1 hK.1 (hts k).2.1.le (hts k).2.2.le hK.2
    have h2 := fvz_a_dom hZ hreg hdv (hts k).1 (hts k).2 hTc (fun r hr =>
      ⟨by linarith [hr.1, (hαs k).2], by linarith [hr.2, (hβs k).1]⟩) hqT
    linarith [h1.2, h2.2]
  refine ⟨αs k, βs k, T, (hαs k).2, (hβs k).1, (hβs k).2.trans_le (min_le_right _ _),
    hTk ▸ (hts k).1, by rw [hvT]; exact hαV', hqT.1, hqT.2, hTβ', hdomT⟩

end FV
