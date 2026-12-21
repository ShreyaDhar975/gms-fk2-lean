import FV.Open52B10

/-!
# FV §14–15 (`fvqb_CAT`), part 11: if the discrete shield event holds infinitely often, the limit
path lies in the limit event (under the non-degeneracy properties of Brownian paths)

`fvqb_conv_neg`: `(∃ᶠ n, fvqb_SH) → fvq_Gb f`, assuming
* `N1`: `U ≥ 2√α` on `[1-t,t]` implies `U > 2√α` there;
* `N2`: `U(t), V(t) ∉ {R⁻¹, R}`, `U(1) ≠ √α`;
* `N3`, `N4`: at a first hitting time `r ≥ t` of `√α` by `U`, `U` crosses below immediately and
  `V(r) ∉ {0, b/2}`;
* `N5`: `V` has no local minimum at level `0` after `1 - t`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-- One frequent index with the environment. -/
lemma fvqb_freq_env {t R b α ν : ℝ} {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq}
    (h : fvqb_DH t ν f N X) (hν : ν < 1 / 2)
    (hfreq : ∃ᶠ n in atTop, fvqb_SH (N n) t R b α ν (X n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, fvqb_SH (N n) t R b α ν (X n) ∧ 1 ≤ N n ∧ 1 / Real.sqrt (N n) ≤ δ ∧
      ∀ j, fvq_j0 (N n) t ≤ j → j ≤ N n → (j : ℕ∞) < fvf_J (X n) →
        ∀ r ∈ Icc (-1 : ℝ) 2, |(j : ℝ) / N n - r| ≤ 1 / N n →
          |(fvf_H (X n) j : ℝ) / Real.sqrt (N n) - (f r).1| ≤ δ ∧
          |(fvf_C (X n) j : ℝ) / Real.sqrt (N n) - (f r).2| ≤ δ := by
  obtain ⟨η, hη, henv⟩ := h.env hν hδ
  obtain ⟨n, hSH, hN1, h1N, h1sq, happ⟩ := (hfreq.and_eventually henv).exists
  exact ⟨n, hSH, hN1, h1sq, fun j a b c r hr hjr => happ j a b c r hr (hjr.trans h1N)⟩

/-- Facts extracted from `fvqb_SH`. -/
lemma fvqb_SH_facts {N : ℕ} {t R b α ν : ℝ} {X : Seq} (ht : t ≤ 1)
    (h : fvqb_SH N t R b α ν X) :
    X ∈ fvf_G N t R b α ν ∧ (fvqb_rho N t α X : ℕ∞) < fvf_J X ∧ fvqb_rho N t α X < N ∧
      fvf_m N t ≤ fvqb_rho N t α X ∧ fvf_H X (fvqb_rho N t α X) ≤ fvf_k N α ∧
      b / 2 * Real.sqrt N ≤ fvf_C X (fvqb_rho N t α X) := by
  obtain ⟨⟨hG, -, hJ, hC, -⟩, hN⟩ := h
  have := fvqb_rho_spec hN hJ
  exact ⟨hG, hJ, hN, this.1, this.2, hC⟩

set_option maxHeartbeats 4000000 in
theorem fvqb_conv_neg {t R b α ν : ℝ} {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq}
    (h : fvqb_DH t ν f N X) (hν : ν < 1 / 2) (ht1 : 1 / 2 < t) (ht2 : t < 1) (hα : 0 < α)
    (hz2 : 0 < (f (1 - t)).2)
    (N1 : (∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α ≤ (f r).1) →
      ∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α < (f r).1)
    (N2 : (f t).1 ≠ R⁻¹ ∧ (f t).1 ≠ R ∧ (f t).2 ≠ R⁻¹ ∧ (f t).2 ≠ R ∧ (f 1).1 ≠ Real.sqrt α)
    (N3 : ∀ r, t ≤ r → (f r).1 = Real.sqrt α → (∀ s ∈ Ico t r, Real.sqrt α < (f s).1) →
      ∀ ε > 0, ∃ s ∈ Ioo r (r + ε), (f s).1 < Real.sqrt α)
    (N4 : ∀ r, t ≤ r → (f r).1 = Real.sqrt α → (∀ s ∈ Ico t r, Real.sqrt α < (f s).1) →
      (f r).2 ≠ 0 ∧ (f r).2 ≠ b / 2)
    (N5 : ∀ r, 1 - t < r → (f r).2 = 0 → ∀ ε > 0, ∃ s ∈ Ioo (r - ε) (r + ε), (f s).2 < 0)
    (hfreq : ∃ᶠ n in atTop, fvqb_SH (N n) t R b α ν (X n)) :
    fvq_Gb t R b α (1 - t) f := by
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hcU : Continuous fun r => (f r).1 := continuous_fst.comp f.continuous
  have hcV : Continuous fun r => (f r).2 := continuous_snd.comp f.continuous
  -- general index facts
  have hidx : ∀ {M : ℕ}, 0 < M → ∀ r, 1 - t ≤ r → r ≤ 1 →
      fvq_j0 M t ≤ ⌊r * M⌋₊ ∧ ⌊r * M⌋₊ ≤ M ∧ |(⌊r * M⌋₊ : ℝ) / M - r| ≤ 1 / M ∧
        (⌊r * M⌋₊ : ℝ) / M ≤ r := fun {M} hM r hr1 hr2 =>
    ⟨Nat.floor_mono (by have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
                        nlinarith), fvqb_floor_le_N hr2 M,
      fvqb_floor_near (by linarith) hM, fvqb_floor_le (by linarith) hM⟩
  -- (c) `U ≥ 2√α` on `[1-t, t]`
  have hU2 : ∀ r ∈ Icc (1 - t) t, 2 * Real.sqrt α < (f r).1 := by
    apply N1
    intro r hr
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hSH, hN1, h1sq, happ⟩ := fvqb_freq_env h hν hfreq hδ
    obtain ⟨hG, -, -, -, -, -⟩ := fvqb_SH_facts ht2.le hSH
    obtain ⟨hmJ, -, -, hH, -, -⟩ := hG
    obtain ⟨i1, i2, i3, i4⟩ := hidx hN1 r hr.1 (by linarith [hr.2])
    have hjm : ⌊r * N n⌋₊ ≤ fvf_m (N n) t := Nat.floor_mono (by
      have : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
      nlinarith [hr.2])
    have hjJ : ((⌊r * N n⌋₊ : ℕ) : ℕ∞) < fvf_J (X n) :=
      lt_of_le_of_lt (by exact_mod_cast hjm) hmJ
    have ha := (happ _ i1 i2 hjJ r ⟨by linarith [hr.1], by linarith [hr.2]⟩ i3).1
    have hHj := hH _ i1 hjm
    obtain ⟨-, hk2⟩ := fvqb_k_bounds hα (N n)
    have hM0 : (0 : ℝ) < N n := by exact_mod_cast hN1
    have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hM0
    have hH' : (2 * Real.sqrt α) * Real.sqrt (N n) ≤ fvf_H (X n) ⌊r * N n⌋₊ := by
      have : ((2 * fvf_k (N n) α + 2 : ℕ) : ℝ) ≤ fvf_H (X n) ⌊r * N n⌋₊ := by exact_mod_cast hHj
      push_cast at this; nlinarith
    rw [← le_div_iff₀ hsq] at hH'
    rw [abs_le] at ha; linarith
  -- (d) the box
  have hbox : f t ∈ Ioo R⁻¹ R ×ˢ Ioo R⁻¹ R := by
    have hb : R⁻¹ ≤ (f t).1 ∧ (f t).1 ≤ R ∧ R⁻¹ ≤ (f t).2 ∧ (f t).2 ≤ R := by
      have key : ∀ δ > 0, R⁻¹ ≤ (f t).1 + δ ∧ (f t).1 ≤ R + δ ∧ R⁻¹ ≤ (f t).2 + δ ∧
          (f t).2 ≤ R + δ := by
        intro δ hδ
        obtain ⟨n, hSH, hN1, h1sq, happ⟩ := fvqb_freq_env h hν hfreq hδ
        obtain ⟨hG, -, -, -, -, -⟩ := fvqb_SH_facts ht2.le hSH
        obtain ⟨hmJ, ⟨hH1, hH2⟩, ⟨hC1, hC2⟩, -, -, -⟩ := hG
        obtain ⟨i1, i2, i3, -⟩ := hidx hN1 t (by linarith) ht2.le
        have ha := happ (fvf_m (N n) t) i1 i2 hmJ t ⟨by linarith, by linarith⟩ i3
        have hM0 : (0 : ℝ) < N n := by exact_mod_cast hN1
        have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hM0
        rw [← le_div_iff₀ hsq] at hH1 hC1
        rw [← div_le_iff₀ hsq] at hH2 hC2
        rw [abs_le, abs_le] at ha
        refine ⟨by linarith [ha.1.1], by linarith [ha.1.2], by linarith [ha.2.1],
          by linarith [ha.2.2]⟩
      exact ⟨le_of_forall_pos_le_add fun δ hδ => (key δ hδ).1,
        le_of_forall_pos_le_add fun δ hδ => (key δ hδ).2.1,
        le_of_forall_pos_le_add fun δ hδ => (key δ hδ).2.2.1,
        le_of_forall_pos_le_add fun δ hδ => (key δ hδ).2.2.2⟩
    obtain ⟨n1, n2, n3, n4, -⟩ := N2
    exact ⟨⟨lt_of_le_of_ne hb.1 (Ne.symm n1), lt_of_le_of_ne hb.2.1 n2⟩,
      ⟨lt_of_le_of_ne hb.2.2.1 (Ne.symm n3), lt_of_le_of_ne hb.2.2.2 n4⟩⟩
  -- (1) a hit of `√α` in `[t, 1)`
  have hex : ∃ r, t ≤ r ∧ r < 1 ∧ (f r).1 ≤ Real.sqrt α := by
    obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := t) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 ht2.le) hcU.continuousOn
    have hU0 : (f r₀).1 ≤ Real.sqrt α := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨n, hSH, hN1, h1sq, happ⟩ := fvqb_freq_env h hν hfreq hδ
      obtain ⟨-, hρJ, hρN, hmρ, hHρ, -⟩ := fvqb_SH_facts ht2.le hSH
      set ρ := fvqb_rho (N n) t α (X n)
      have hM0 : (0 : ℝ) < N n := by exact_mod_cast hN1
      have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hM0
      have hmgt : t - 1 / N n < (ρ : ℝ) / N n :=
        (fvqb_floor_gt hN1).trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hmρ) hM0.le)
      have hρ1 : (ρ : ℝ) / N n ≤ 1 := by
        rw [div_le_one hM0]; exact_mod_cast hρN.le
      set r' := max ((ρ : ℝ) / N n) t
      have hr' : r' ∈ Icc t 1 := ⟨le_max_right _ _, max_le hρ1 ht2.le⟩
      have hj0 : fvq_j0 (N n) t ≤ ρ := (Nat.floor_mono (by
        have : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
        nlinarith)).trans hmρ
      have ha := (happ ρ hj0 hρN.le hρJ r' ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
        (fvqb_max_near hmgt hM0)).1
      obtain ⟨hk1, -⟩ := fvqb_k_bounds hα (N n)
      have : (fvf_H (X n) ρ : ℝ) ≤ Real.sqrt α * Real.sqrt (N n) :=
        le_trans (by exact_mod_cast hHρ) hk1
      rw [← div_le_iff₀ hsq] at this
      rw [abs_le] at ha
      have := hmin hr'
      simp only [mem_setOf_eq] at this
      linarith [ha.1]
    rcases eq_or_lt_of_le hr₀.2 with he | hl
    · rw [he] at hU0
      have hlt : (f 1).1 < Real.sqrt α := lt_of_le_of_ne hU0 N2.2.2.2.2
      obtain ⟨η, hη, hU⟩ := fvqb_unif f ((Real.sqrt α - (f 1).1) / 2) (by linarith)
      set r := max t (1 - η)
      have hr1 : r < 1 := max_lt ht2 (by linarith)
      refine ⟨r, le_max_left _ _, hr1, ?_⟩
      have := fvqb_fst_le (hU r ⟨by linarith [le_max_left t (1 - η)], by linarith⟩ 1
        ⟨by linarith, by linarith⟩ (by
          rw [abs_le]; constructor <;> linarith [le_max_right t (1 - η)]))
      rw [abs_le] at this; linarith
    · exact ⟨r₀, hr₀.1, hl, hU0⟩
  obtain ⟨htT, hT1, hUT, hbelow⟩ := fvqb_T_props hex (by linarith [hU2 t ⟨by linarith, le_rfl⟩])
  set T := fvq_T α t f with hTdef
  have hbelow' : ∀ s ∈ Ico t T, Real.sqrt α < (f s).1 := fun s hs => hbelow s hs.1 hs.2
  -- `ρ/N → T` along frequent indices
  have hρT : ∀ ε > 0, ∀ δ > 0, ∃ n, fvqb_SH (N n) t R b α ν (X n) ∧ 1 ≤ N n ∧
      1 / Real.sqrt (N n) ≤ δ ∧
      (∀ j, fvq_j0 (N n) t ≤ j → j ≤ N n → (j : ℕ∞) < fvf_J (X n) →
        ∀ r ∈ Icc (-1 : ℝ) 2, |(j : ℝ) / N n - r| ≤ 1 / N n →
          |(fvf_H (X n) j : ℝ) / Real.sqrt (N n) - (f r).1| ≤ δ ∧
          |(fvf_C (X n) j : ℝ) / Real.sqrt (N n) - (f r).2| ≤ δ) ∧
      |(fvqb_rho (N n) t α (X n) : ℝ) / N n - T| < ε := by
    intro ε hε δ hδ
    set η' := min ε (T - t) / 2 with hη'def
    have hη' : 0 < η' := by
      simp only [hη'def]; have : 0 < T - t := by linarith
      positivity
    have hη'e : η' ≤ ε / 2 := by simp only [hη'def]; linarith [min_le_left ε (T - t)]
    have hη'T : η' ≤ (T - t) / 2 := by simp only [hη'def]; linarith [min_le_right ε (T - t)]
    obtain ⟨δ', hδ', hm'⟩ := fvqb_pos_margin (g := fun r => (f r).1 - Real.sqrt α)
      (hcU.sub continuous_const) (by linarith : 1 - t ≤ T - η') (fun r hr => by
        show 0 < (f r).1 - Real.sqrt α
        rcases le_or_gt r t with hrt | hrt
        · linarith [hU2 r ⟨hr.1, hrt⟩]
        · linarith [hbelow r hrt.le (by linarith [hr.2])])
    set η₁ := min ε (1 - T) / 2 with hη₁def
    have hη₁ : 0 < η₁ := by
      simp only [hη₁def]; have : 0 < 1 - T := by linarith
      positivity
    have hη₁e : η₁ ≤ ε / 2 := by simp only [hη₁def]; linarith [min_le_left ε (1 - T)]
    have hη₁T : η₁ ≤ (1 - T) / 2 := by simp only [hη₁def]; linarith [min_le_right ε (1 - T)]
    obtain ⟨s₁, ⟨hs₁a, hs₁b⟩, hs₁U⟩ := N3 T htT.le hUT hbelow' η₁ hη₁
    set δ₅ := Real.sqrt α - (f s₁).1 with hδ₅def
    have hδ₅ : 0 < δ₅ := by simp only [hδ₅def]; linarith
    set δ₀ := min δ (min δ' δ₅) / 4 with hδ₀def
    have hδ₀ : 0 < δ₀ := by simp only [hδ₀def]; positivity
    have hδ₀a : δ₀ ≤ δ := by
      simp only [hδ₀def]; linarith [min_le_left δ (min δ' δ₅)]
    have hδ₀b : δ₀ ≤ δ' / 4 := by
      simp only [hδ₀def]; linarith [min_le_right δ (min δ' δ₅), min_le_left δ' δ₅]
    have hδ₀c : δ₀ ≤ δ₅ / 4 := by
      simp only [hδ₀def]; linarith [min_le_right δ (min δ' δ₅), min_le_right δ' δ₅]
    obtain ⟨n, hSH, hN1, h1sq, happ⟩ := fvqb_freq_env h hν hfreq hδ₀
    refine ⟨n, hSH, hN1, h1sq.trans hδ₀a, fun j a b c r hr hjr =>
      ⟨((happ j a b c r hr hjr).1).trans hδ₀a, ((happ j a b c r hr hjr).2).trans hδ₀a⟩, ?_⟩
    obtain ⟨-, hρJ, hρN, hmρ, hHρ, -⟩ := fvqb_SH_facts ht2.le hSH
    set M := N n
    set ρ := fvqb_rho M t α (X n) with hρdef
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hN1
    have hsq : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
    have hδM : 1 ≤ δ₀ * Real.sqrt M := by rw [div_le_iff₀ hsq] at h1sq; linarith
    obtain ⟨hk1, hk2⟩ := fvqb_k_bounds hα M
    have hj₀m : fvq_j0 M t ≤ fvf_m M t := Nat.floor_mono (by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      nlinarith)
    -- upper bound
    set j₁ := ⌊s₁ * M⌋₊ with hj₁def
    have hs₁1 : s₁ < 1 := by linarith
    have hρj₁ : ρ ≤ j₁ := by
      by_contra hc
      push_neg at hc
      have hmj₁ : fvf_m M t ≤ j₁ := Nat.floor_mono (by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        nlinarith)
      have hj₁J : (j₁ : ℕ∞) < fvf_J (X n) := lt_trans (by exact_mod_cast hc) hρJ
      have ha := (happ j₁ (hj₀m.trans hmj₁) (fvqb_floor_le_N hs₁1.le M) hj₁J s₁
        ⟨by linarith, by linarith⟩ (fvqb_floor_near (by linarith) hN1)).1
      rw [abs_le] at ha
      have hHj₁ : fvf_H (X n) j₁ ≤ fvf_k M α := by
        refine fvqb_cast_le_of (u := Real.sqrt α * Real.sqrt M - 3) ?_ (by linarith)
        have := ha.2
        rw [sub_le_iff_le_add, div_le_iff₀ hsq] at this
        nlinarith
      exact absurd (fvqb_rho_le_of (Or.inr (Or.inl ⟨hmj₁, hHj₁⟩))) (not_le.2 hc)
    have hρs : (ρ : ℝ) / M ≤ s₁ :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hρj₁) hM0.le).trans
        (fvqb_floor_le (by linarith) hN1)
    -- lower bound
    have hρlow : T - η' < (ρ : ℝ) / M := by
      by_contra hc
      push_neg at hc
      have hρ0 : fvq_j0 M t ≤ ρ := hj₀m.trans hmρ
      have hjge : 1 - t - 1 / M < (ρ : ℝ) / M :=
        (fvqb_floor_gt hN1).trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hρ0) hM0.le)
      set r := max ((ρ : ℝ) / M) (1 - t)
      have hr : r ∈ Icc (1 - t) (T - η') := ⟨le_max_right _ _, max_le hc (by linarith)⟩
      have ha := (happ ρ hρ0 hρN.le hρJ r ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (fvqb_max_near hjge hM0)).1
      have hmr := hm' r hr
      try dsimp only at hmr
      rw [abs_le] at ha
      have e1 : (fvf_H (X n) ρ : ℝ) ≥ Real.sqrt M * (Real.sqrt α + 3 * δ₀) := by
        have := ha.1
        rw [le_sub_iff_add_le, le_div_iff₀ hsq] at this
        nlinarith
      have : (fvf_H (X n) ρ : ℝ) ≤ fvf_k M α := by exact_mod_cast hHρ
      nlinarith
    rw [abs_lt]; constructor <;> linarith
  -- (2) `V > 0` on `[1-t, T]`
  have hV0 : ∀ r ∈ Ico (1 - t) T, 0 ≤ (f r).2 := by
    intro r hr
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hSH, hN1, -, happ, hρ⟩ := hρT ((T - r) / 2) (by linarith [hr.2]) δ hδ
    obtain ⟨-, hρJ, hρN, -, -, -⟩ := fvqb_SH_facts ht2.le hSH
    obtain ⟨i1, i2, i3, i4⟩ := hidx hN1 r hr.1 (by linarith [hr.2])
    have hM0 : (0 : ℝ) < N n := by exact_mod_cast hN1
    have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hM0
    have hjρ : ⌊r * N n⌋₊ < fvqb_rho (N n) t α (X n) := by
      rw [abs_lt] at hρ
      have : (⌊r * N n⌋₊ : ℝ) / N n < (fvqb_rho (N n) t α (X n) : ℝ) / N n := by linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hM0).1 this
    have hjJ : ((⌊r * N n⌋₊ : ℕ) : ℕ∞) < fvf_J (X n) := lt_trans (by exact_mod_cast hjρ) hρJ
    have ha := (happ _ i1 i2 hjJ r ⟨by linarith [hr.1], by linarith [hr.2]⟩ i3).2
    have : (0 : ℝ) ≤ (fvf_C (X n) ⌊r * N n⌋₊ : ℝ) / Real.sqrt (N n) := by positivity
    rw [abs_le] at ha; linarith
  have hVT0 : 0 ≤ (f T).2 := by
    have hcl : IsClosed {s | 0 ≤ (f s).2} := isClosed_le continuous_const hcV
    have hsub : Ico (1 - t) T ⊆ {s | 0 ≤ (f s).2} := fun s hs => hV0 s hs
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico (by linarith : (1 - t) ≠ T)] at this
    exact this ⟨by linarith, le_rfl⟩
  have hV : ∀ r ∈ Icc (1 - t) T, 0 < (f r).2 := by
    intro r hr
    by_contra hc
    push_neg at hc
    rcases eq_or_lt_of_le hr.2 with he | hl
    · rw [he] at hc
      exact (N4 T htT.le hUT hbelow').1 (le_antisymm hc hVT0)
    · have h0 : (f r).2 = 0 := le_antisymm hc (hV0 r ⟨hr.1, hl⟩)
      rcases eq_or_lt_of_le hr.1 with he1 | hl1
      · rw [← he1] at h0; linarith
      · obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := N5 r hl1 h0 (min (r - (1 - t)) (T - r))
          (lt_min (by linarith) (by linarith))
        have := hV0 s ⟨by linarith [min_le_left (r - (1 - t)) (T - r)],
          by linarith [min_le_right (r - (1 - t)) (T - r)]⟩
        linarith
  -- (5) `V(T) > b/2`
  have hVT : b / 2 < (f T).2 := by
    have hge : b / 2 ≤ (f T).2 := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨ηV, hηV, hUV⟩ := fvqb_unif f (δ / 2) (by linarith)
      obtain ⟨n, hSH, hN1, -, happ, hρ⟩ := hρT ηV hηV (δ / 2) (by linarith)
      obtain ⟨-, hρJ, hρN, hmρ, -, hCρ⟩ := fvqb_SH_facts ht2.le hSH
      set ρ := fvqb_rho (N n) t α (X n)
      have hM0 : (0 : ℝ) < N n := by exact_mod_cast hN1
      have hsq : 0 < Real.sqrt (N n) := Real.sqrt_pos.2 hM0
      have hρ0 : fvq_j0 (N n) t ≤ ρ := (Nat.floor_mono (by
        have : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
        nlinarith)).trans hmρ
      have ha := (happ ρ hρ0 hρN.le hρJ ((ρ : ℝ) / N n) (fvqb_jN_mem hρN.le) (by simp)).2
      have hVd := fvqb_snd_le (hUV _ (fvqb_jN_mem hρN.le) T ⟨by linarith, by linarith⟩ hρ.le)
      rw [← le_div_iff₀ hsq] at hCρ
      rw [abs_le] at ha hVd
      linarith
    exact lt_of_le_of_ne hge (Ne.symm (N4 T htT.le hUT hbelow').2)
  exact ⟨hex, hV, hU2, hbox, hVT⟩

end FV
