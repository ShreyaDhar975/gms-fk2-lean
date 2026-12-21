import FV.OpenCompA1

/-!
# `fvz_detConv`, part 2: identification of the continuum mark

If `T` is a cone time of `Z = extUp Zh` with `[v_Z(T), T]` inside the reference window
`(-b₀/θ, -a₀/θ)`, containing `-x/θ` strictly, and dominating every cone interval of the window
containing `-x/θ`, then `fvt_contMark (fvz_U θ δ Zh) (a₀, b₀, x)` is
`(-θ T, -θ v_Z(T), direction)` (`fvz_a_contMark`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS

lemma fvz_a_evU {Zh : ℝ → ℝ × ℝ} (hZh : Continuous Zh) {θ δ : ℝ} (hθ : 0 < θ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huδ : u ≤ 1 - δ) :
    fvx_ev one_pos u (fvz_U θ δ Zh) = √θ • extUp Zh (-u / θ) := by
  have hle : -u / θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le
  rw [extUp_of_nonpos _ hle]
  simp only [fvz_U, dif_pos hZh, fvx_ev, ContinuousMap.coe_mk, projIcc_of_mem _ ⟨hu0, hu1⟩,
    min_eq_left huδ]

lemma fvz_a_smul_le {c : ℝ} (hc : 0 < c) (p p' : ℝ × ℝ) :
    ((c • p).1 ≤ (c • p').1 ↔ p.1 ≤ p'.1) ∧ ((c • p).2 ≤ (c • p').2 ↔ p.2 ≤ p'.2) ∧
    ((c • p).1 = (c • p').1 ↔ p.1 = p'.1) ∧ ((c • p).2 = (c • p').2 ↔ p.2 = p'.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc, mul_right_inj' hc.ne',
    mul_right_inj' hc.ne'⟩

/-- **The continuum mark.** -/
theorem fvz_a_contMark {Zh : ℝ → ℝ × ℝ} (hZh : Continuous Zh) {θ δ : ℝ} {win : ℝ × ℝ × ℝ}
    (hθ : 0 < θ) (hwin : fvt_WinOK win) (hb : win.2.1 < 1 - δ) (hreg : ConeReg (extUp Zh))
    {T : ℝ} (hTc : IsConeTime (extUp Zh) T) (h1 : -win.2.1 / θ < vZ (extUp Zh) T)
    (h2 : vZ (extUp Zh) T < -win.2.2 / θ) (h3 : -win.2.2 / θ < T) (h4 : T < -win.1 / θ)
    (hdom : ∀ σ, IsConeTime (extUp Zh) σ → -win.2.1 / θ < vZ (extUp Zh) σ →
      vZ (extUp Zh) σ ≤ -win.2.2 / θ → -win.2.2 / θ ≤ σ → σ < -win.1 / θ →
      vZ (extUp Zh) T ≤ vZ (extUp Zh) σ ∧ σ ≤ T) :
    fvt_contMark (fvz_U θ δ Zh) win = (-θ * T, -θ * vZ (extUp Zh) T,
      if (extUp Zh (vZ (extUp Zh) T)).1 = (extUp Zh T).1 then 1 else 2) := by
  set Z := extUp Zh with hZdef
  have hZ : Continuous Z := continuous_extUp hZh
  obtain ⟨a0, b0, x⟩ := win
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hwin
  simp only at hw1 hw2 hw3 hw4 hb h1 h2 h3 h4 hdom ⊢
  set w := fvz_U θ δ Zh
  have hsq : 0 < √θ := Real.sqrt_pos.2 hθ
  have hev : ∀ u, 0 ≤ u → u ≤ b0 → fvx_ev one_pos u w = √θ • Z (-u / θ) := fun u hu0 hu1 =>
    fvz_a_evU hZh hθ hu0 (by linarith) (by linarith)
  set C := {c : ℝ × ℝ × ℝ | fvt_inWin (a0, b0, x) c ∧ fvt_FwdCone w c.1 c.2.1 c.2.2}
  set V := vZ Z T
  have hVT : V < T := LP.vZ_lt' hreg hTc
  have hθT : -(-θ * T) / θ = T := by field_simp
  have hθV : -(-θ * V) / θ = V := by field_simp
  -- every candidate is dominated
  have hcand : ∀ c ∈ C, -θ * T ≤ c.1 ∧ c.2.1 ≤ -θ * V := by
    rintro ⟨s, t, d⟩ ⟨⟨c1, c2, c3, c4⟩, hst, hcone, hd⟩
    simp only at c1 c2 c3 c4 hst hcone hd ⊢
    set σ := -s / θ
    set τ := -t / θ
    have hτσ : τ < σ := div_lt_div_of_pos_right (by linarith) hθ
    have hin : ∀ r ∈ Icc τ σ, InCone Z σ r := by
      intro r hr
      have hu1 : s ≤ -θ * r := by
        have := hr.2; simp only [σ] at this; rw [le_div_iff₀ hθ] at this; linarith
      have hu2 : -θ * r ≤ t := by
        have := hr.1; simp only [τ] at this; rw [div_le_iff₀ hθ] at this; linarith
      have hr' : -(-θ * r) / θ = r := by field_simp
      have := hcone (-θ * r) ⟨hu1, hu2⟩
      rw [hev s (by linarith) (by linarith), hev (-θ * r) (by linarith) (by linarith), hr'] at this
      exact ⟨(fvz_a_smul_le hsq _ _).1.1 this.1, (fvz_a_smul_le hsq _ _).2.1.1 this.2⟩
    have hσc : IsConeTime Z σ := ⟨τ, hτσ, hin⟩
    have hvle : vZ Z σ ≤ τ := csInf_le (LP.bdd_coneSet hreg σ) ⟨hτσ, hin⟩
    have hvσ : vZ Z σ = τ := by
      by_contra hne
      have hstr := hreg.1 σ hσc τ ⟨lt_of_le_of_ne hvle hne, hτσ⟩
      rw [hev s (by linarith) (by linarith), hev t (by linarith) c4.le] at hd
      rcases hd with ⟨-, e⟩ | ⟨-, e⟩
      · have := (fvz_a_smul_le hsq _ _).2.2.1.1 e; linarith [hstr.1]
      · have := (fvz_a_smul_le hsq _ _).2.2.2.1 e; linarith [hstr.2]
    have hd' := hdom σ hσc (by rw [hvσ]; exact div_lt_div_of_pos_right (by linarith) hθ)
      (by rw [hvσ]; exact div_le_div_of_nonneg_right (by linarith) hθ.le)
      (div_le_div_of_nonneg_right (by linarith) hθ.le)
      (div_lt_div_of_pos_right (by linarith) hθ)
    rw [hvσ] at hd'
    obtain ⟨e1, e2⟩ := hd'
    simp only [σ, τ] at e1 e2
    rw [le_div_iff₀ hθ] at e1
    rw [div_le_iff₀ hθ] at e2
    constructor <;> linarith
  -- the maximal candidate
  have hθTx : -θ * T < x := by
    have := h3; rw [div_lt_iff₀ hθ] at this; linarith
  have hθVx : x < -θ * V := by
    have := h2; rw [lt_div_iff₀ hθ] at this; linarith
  have hθT0 : a0 < -θ * T := by
    have := h4; rw [lt_div_iff₀ hθ] at this; linarith
  have hθV0 : -θ * V < b0 := by
    have := h1; rw [div_lt_iff₀ hθ] at this; linarith
  have hmem : ∀ d : ℝ, ((d = 1 ∧ (Z V).1 = (Z T).1) ∨ (d = 2 ∧ (Z V).2 = (Z T).2)) →
      ((-θ * T, -θ * V, d) : ℝ × ℝ × ℝ) ∈ C := by
    intro d hd
    refine ⟨⟨hθT0, hθTx.le, hθVx.le, hθV0⟩, by linarith, ?_, ?_⟩
    · intro u hu
      simp only at hu
      have hr1 : V ≤ -u / θ := by rw [le_div_iff₀ hθ]; linarith [hu.2]
      have hr2 : -u / θ ≤ T := by rw [div_le_iff₀ hθ]; linarith [hu.1]
      have := inCone_Icc_vZ hZ hTc (LP.bdd_coneSet hreg T) (-u / θ) ⟨hr1, hr2⟩
      simp only
      rw [hev (-θ * T) (by linarith) (by linarith), hev u (by linarith [hu.1])
        (by linarith [hu.2]), hθT]
      exact ⟨(fvz_a_smul_le hsq _ _).1.2 this.1, (fvz_a_smul_le hsq _ _).2.1.2 this.2⟩
    · simp only
      rw [hev (-θ * T) (by linarith) (by linarith), hev (-θ * V) (by linarith) (by linarith),
        hθT, hθV]
      rcases hd with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1, (fvz_a_smul_le hsq _ _).2.2.1.2 e2.symm⟩
      · exact Or.inr ⟨e1, (fvz_a_smul_le hsq _ _).2.2.2.2 e2.symm⟩
  have hbd := vZ_boundary hZ hTc (LP.bdd_coneSet hreg T)
  set d0 : ℝ := if (Z V).1 = (Z T).1 then 1 else 2
  have hd0 : ((-θ * T, -θ * V, d0) : ℝ × ℝ × ℝ) ∈ C := by
    apply hmem
    by_cases h : (Z V).1 = (Z T).1
    · exact Or.inl ⟨by simp [d0, h], h⟩
    · exact Or.inr ⟨by simp [d0, h], hbd.resolve_left h⟩
  have hne : C.Nonempty := ⟨_, hd0⟩
  have hinf : sInf (Prod.fst '' C) = -θ * T :=
    IsLeast.csInf_eq ⟨⟨_, hd0, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact (hcand c hc).1⟩
  have hsup : sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' C) = -θ * V :=
    IsGreatest.csSup_eq ⟨⟨_, hd0, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact (hcand c hc).2⟩
  show fvt_markOf C = _
  unfold fvt_markOf
  rw [if_pos hne, hinf, hsup]
  congr 2
  simp only [d0]
  by_cases h : (Z V).1 = (Z T).1
  · rw [if_pos h, if_pos (hmem 1 (Or.inl ⟨rfl, h⟩))]
  · rw [if_neg h, if_neg]
    rintro ⟨-, -, -, hd⟩
    simp only at hd
    rw [hev (-θ * T) (by linarith) (by linarith), hev (-θ * V) (by linarith) (by linarith),
      hθT, hθV] at hd
    rcases hd with ⟨-, e⟩ | ⟨e, -⟩
    · exact h ((fvz_a_smul_le hsq _ _).2.2.1.1 e).symm
    · norm_num at e

end FV
