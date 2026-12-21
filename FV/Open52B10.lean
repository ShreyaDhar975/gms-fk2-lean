import FV.Open52B9

/-!
# FV §14–15 (`fvqb_CAT`), part 10: on the limit event, the discrete shield event holds eventually

`fvqb_conv_pos`: if the limit path `f` lies in `fvq_Gb` and crosses `√α` immediately after `T`,
then eventually `fvqb_SH` holds, `ρ/N → T` and `C_ρ/√N → V(T)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_max_near {x a : ℝ} {N : ℝ} (h : a - 1 / N < x) (hN : 0 < N) :
    |x - max x a| ≤ 1 / N := by
  rcases le_total a x with hle | hle
  · rw [max_eq_left hle, sub_self, abs_zero]; positivity
  · rw [max_eq_right hle, abs_le]; constructor <;> linarith

lemma fvqb_cast_le_of {a : ℕ} {k : ℕ} {u : ℝ} (h1 : (a : ℝ) ≤ u) (h2 : u < k) : a ≤ k := by
  have : (a : ℝ) < k := lt_of_le_of_lt h1 h2
  exact_mod_cast this.le

set_option maxHeartbeats 4000000 in
theorem fvqb_conv_pos {t R b α ν : ℝ} {f : PathL} {N : ℕ → ℕ} {X : ℕ → Seq}
    (h : fvqb_DH t ν f N X) (hν : ν < 1 / 2) (ht1 : 1 / 2 < t) (ht2 : t < 1) (hα : 0 < α)
    (hσ : ∀ n, (fvf_C (X n) (fvf_sigma (X n) (fvq_j0 (N n) t) (fvf_k (N n) α) - 1) : ℝ) ≤
      (fvf_B (N n) b : ℝ) / 2)
    (hGb : fvq_Gb t R b α (1 - t) f)
    (hcross : ∀ ε > 0, ∃ s ∈ Ioo (fvq_T α t f) (fvq_T α t f + ε), (f s).1 < Real.sqrt α) :
    ∀ ε > 0, ∀ᶠ n in atTop, fvqb_SH (N n) t R b α ν (X n) ∧
      |(fvqb_rho (N n) t α (X n) : ℝ) / N n - fvq_T α t f| < ε ∧
      |(fvf_C (X n) (fvqb_rho (N n) t α (X n)) : ℝ) / Real.sqrt (N n) - (f (fvq_T α t f)).2|
        < ε := by
  intro ε hε
  obtain ⟨hex, hV, hU2, hbox, hVT⟩ := hGb
  set T := fvq_T α t f with hTdef
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hUt : 2 * Real.sqrt α < (f t).1 := hU2 t ⟨by linarith, le_rfl⟩
  obtain ⟨htT, hT1, hUT, hbelow⟩ := fvqb_T_props hex (by linarith)
  have hcU : Continuous fun r => (f r).1 := continuous_fst.comp f.continuous
  have hcV : Continuous fun r => (f r).2 := continuous_snd.comp f.continuous
  -- positivity margin on `[1-t, T]`
  have hposUV : ∀ r ∈ Icc (1 - t) T, 0 < min (f r).1 (f r).2 := by
    intro r hr
    apply lt_min
    · rcases le_or_gt r t with hrt | hrt
      · linarith [hU2 r ⟨hr.1, hrt⟩]
      · rcases eq_or_lt_of_le hr.2 with he | hl
        · rw [he, hUT]; exact hsa
        · linarith [hbelow r hrt.le hl]
    · exact hV r hr
  obtain ⟨c₀, hc₀, hc₀m⟩ := fvqb_pos_margin (hcU.min hcV) (by linarith : 1 - t ≤ T) hposUV
  obtain ⟨ηc, hηc, hUc⟩ := fvqb_unif f (c₀ / 2) (by linarith)
  -- margins
  obtain ⟨δ₂, hδ₂, hm2⟩ := fvqb_pos_margin (g := fun r => (f r).1 - 2 * Real.sqrt α)
    (hcU.sub continuous_const) (by linarith : 1 - t ≤ t)
    (fun r hr => by have := hU2 r hr; show 0 < (f r).1 - 2 * Real.sqrt α; linarith)
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hbox
  set δ₃ := min (min ((f t).1 - R⁻¹) (R - (f t).1)) (min ((f t).2 - R⁻¹) (R - (f t).2))
    with hδ₃def
  have hδ₃ : 0 < δ₃ := by
    simp only [hδ₃def, lt_min_iff, sub_pos]; exact ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩
  have hδ₃a : δ₃ ≤ (f t).1 - R⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₃b : δ₃ ≤ R - (f t).1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃c : δ₃ ≤ (f t).2 - R⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃d : δ₃ ≤ R - (f t).2 := (min_le_right _ _).trans (min_le_right _ _)
  set δ₄ := (f T).2 - b / 2 with hδ₄def
  have hδ₄ : 0 < δ₄ := by simp only [hδ₄def]; linarith
  set ε' := min ε δ₄ / 2 with hε'def
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' ≤ ε / 2 := by simp only [hε'def]; linarith [min_le_left ε δ₄]
  have hε'2 : ε' ≤ δ₄ / 2 := by simp only [hε'def]; linarith [min_le_right ε δ₄]
  obtain ⟨ηV, hηV, hUV⟩ := fvqb_unif f (ε' / 2) (by linarith)
  set η₁ := min (min ηc ηV) (min ε (1 - T)) / 2 with hη₁def
  have hη₁ : 0 < η₁ := by
    simp only [hη₁def]; have : 0 < 1 - T := by linarith
    positivity
  have hη₁c : η₁ ≤ ηc / 2 := by
    simp only [hη₁def]; linarith [min_le_left (min ηc ηV) (min ε (1 - T)), min_le_left ηc ηV]
  have hη₁V : η₁ ≤ ηV / 2 := by
    simp only [hη₁def]; linarith [min_le_left (min ηc ηV) (min ε (1 - T)), min_le_right ηc ηV]
  have hη₁e : η₁ ≤ ε / 2 := by
    simp only [hη₁def]; linarith [min_le_right (min ηc ηV) (min ε (1 - T)), min_le_left ε (1 - T)]
  have hη₁T : η₁ ≤ (1 - T) / 2 := by
    simp only [hη₁def]
    linarith [min_le_right (min ηc ηV) (min ε (1 - T)), min_le_right ε (1 - T)]
  obtain ⟨s₁, ⟨hs₁a, hs₁b⟩, hs₁U⟩ := hcross η₁ hη₁
  set δ₅ := Real.sqrt α - (f s₁).1 with hδ₅def
  have hδ₅ : 0 < δ₅ := by simp only [hδ₅def]; linarith
  set η' := min (min ηV ε) (T - t) / 2 with hη'def
  have hη' : 0 < η' := by
    simp only [hη'def]; have : 0 < T - t := by linarith
    positivity
  have hη'V : η' ≤ ηV / 2 := by
    simp only [hη'def]; linarith [min_le_left (min ηV ε) (T - t), min_le_left ηV ε]
  have hη'e : η' ≤ ε / 2 := by
    simp only [hη'def]; linarith [min_le_left (min ηV ε) (T - t), min_le_right ηV ε]
  have hη'T : η' ≤ (T - t) / 2 := by
    simp only [hη'def]; linarith [min_le_right (min ηV ε) (T - t)]
  obtain ⟨δ', hδ', hm'⟩ := fvqb_pos_margin (g := fun r => (f r).1 - Real.sqrt α)
    (hcU.sub continuous_const)
    (by linarith : 1 - t ≤ T - η') (fun r hr => by
      show 0 < (f r).1 - Real.sqrt α
      rcases le_or_gt r t with hrt | hrt
      · linarith [hU2 r ⟨hr.1, hrt⟩]
      · linarith [hbelow r hrt.le (by linarith [hr.2])])
  set δ := min (min (min δ₂ δ₃) (min ε' δ₅)) (min δ' c₀) / 4 with hδdef
  have hδ : 0 < δ := by simp only [hδdef]; positivity
  have hδ2 : δ ≤ δ₂ / 4 := by
    simp only [hδdef]
    linarith [min_le_left (min (min δ₂ δ₃) (min ε' δ₅)) (min δ' c₀),
      min_le_left (min δ₂ δ₃) (min ε' δ₅), min_le_left δ₂ δ₃]
  have hδ3 : δ ≤ δ₃ / 4 := by
    simp only [hδdef]
    linarith [min_le_left (min (min δ₂ δ₃) (min ε' δ₅)) (min δ' c₀),
      min_le_left (min δ₂ δ₃) (min ε' δ₅), min_le_right δ₂ δ₃]
  have hδe : δ ≤ ε' / 4 := by
    simp only [hδdef]
    linarith [min_le_left (min (min δ₂ δ₃) (min ε' δ₅)) (min δ' c₀),
      min_le_right (min δ₂ δ₃) (min ε' δ₅), min_le_left ε' δ₅]
  have hδ5 : δ ≤ δ₅ / 4 := by
    simp only [hδdef]
    linarith [min_le_left (min (min δ₂ δ₃) (min ε' δ₅)) (min δ' c₀),
      min_le_right (min δ₂ δ₃) (min ε' δ₅), min_le_right ε' δ₅]
  have hδ' : δ ≤ δ' / 4 := by
    simp only [hδdef]
    linarith [min_le_right (min (min δ₂ δ₃) (min ε' δ₅)) (min δ' c₀), min_le_left δ' c₀]
  obtain ⟨η, hη, henv⟩ := h.env hν hδ
  have hJ := h.J_gt (s := T + η₁) (c := c₀ / 2) (by linarith) (by linarith) (fun r hr => by
    rcases le_or_gt r T with hrT | hrT
    · have := hc₀m r ⟨hr.1, hrT⟩
      try dsimp only at this
      exact ⟨by linarith [min_le_left (f r).1 (f r).2], by linarith [min_le_right (f r).1 (f r).2]⟩
    · have hT' := hc₀m T ⟨by linarith, le_rfl⟩
      try dsimp only at hT'
      have hd := hUc r ⟨by linarith [hr.1], by linarith [hr.2]⟩ T ⟨by linarith, by linarith⟩
        (by rw [abs_of_pos (by linarith)]; linarith [hr.2])
      have a1 := fvqb_fst_le hd
      have a2 := fvqb_snd_le hd
      rw [abs_le] at a1 a2
      exact ⟨by linarith [min_le_left (f T).1 (f T).2], by
        linarith [min_le_right (f T).1 (f T).2]⟩)
  filter_upwards [henv, hJ] with n hen hJn
  obtain ⟨hN1, h1N, h1sq, happ⟩ := hen
  set M := N n with hMdef
  set Xn := X n
  set m := fvf_m M t with hmdef
  set k := fvf_k M α with hkdef
  set j₀ := fvq_j0 M t with hj₀def
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hN1
  have hMpos : 0 < M := hN1
  have hsq : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hδM : 1 ≤ δ * Real.sqrt M := by
    rw [div_le_iff₀ hsq] at h1sq; linarith
  obtain ⟨hk1, hk2⟩ := fvqb_k_bounds hα M
  have happ' : ∀ j, j₀ ≤ j → j ≤ M → (j : ℕ∞) < fvf_J Xn → ∀ r ∈ Icc (-1 : ℝ) 2,
      |(j : ℝ) / M - r| ≤ 1 / M →
      |(fvf_H Xn j : ℝ) / Real.sqrt M - (f r).1| ≤ δ ∧
      |(fvf_C Xn j : ℝ) / Real.sqrt M - (f r).2| ≤ δ :=
    fun j a b c r hr hjr => happ j a b c r hr (hjr.trans h1N)
  -- index bookkeeping
  have hj₀m : j₀ ≤ m := Nat.floor_mono (by nlinarith)
  have hmM : m ≤ M := fvqb_floor_le_N ht2.le M
  have hmt : (m : ℝ) / M ≤ t := fvqb_floor_le (by linarith) hMpos
  have hj₀gt : 1 - t - 1 / M < (j₀ : ℝ) / M := fvqb_floor_gt hMpos
  have hjge : ∀ j, j₀ ≤ j → 1 - t - 1 / M < (j : ℝ) / M := fun j hj =>
    hj₀gt.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hj) hM0.le)
  have hjN01 : ∀ j ≤ M, (j : ℝ) / M ∈ Icc (-1 : ℝ) 2 := fun j hj => fvqb_jN_mem hj
  -- (H) on `[j₀, m]`
  have hH : ∀ j, j₀ ≤ j → j ≤ m → 2 * k + 2 ≤ fvf_H Xn j := by
    intro j hj0 hjm
    have hjM : j ≤ M := hjm.trans hmM
    have hjt : (j : ℝ) / M ≤ t :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hjm) hM0.le).trans hmt
    have hjJ := hJn j hjM (by linarith)
    set r := max ((j : ℝ) / M) (1 - t)
    have hr : r ∈ Icc (1 - t) t := ⟨le_max_right _ _, max_le hjt (by linarith)⟩
    have := (happ' j hj0 hjM hjJ r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      (fvqb_max_near (hjge j hj0) hM0)).1
    have hm2r := hm2 r hr
    try dsimp only at hm2r
    rw [abs_le] at this
    have e1 : (fvf_H Xn j : ℝ) ≥ Real.sqrt M * (2 * Real.sqrt α + 3 * δ) := by
      have := this.1
      rw [le_sub_iff_add_le, le_div_iff₀ hsq] at this
      nlinarith
    have : ((2 * k + 2 : ℕ) : ℝ) ≤ fvf_H Xn j := by push_cast; nlinarith
    exact_mod_cast this
  -- the box at `m`
  have hmJ := hJn m hmM (by linarith)
  have hmnear := fvqb_floor_near (r := t) (by linarith) hMpos
  have hbm := happ' m hj₀m hmM hmJ t ⟨by linarith, by linarith⟩ hmnear
  rw [abs_le, abs_le] at hbm
  obtain ⟨⟨hbm1, hbm2⟩, ⟨hbm3, hbm4⟩⟩ := hbm
  have hHm1 : R⁻¹ * Real.sqrt M ≤ fvf_H Xn m := by
    rw [← le_div_iff₀ hsq]; linarith
  have hHm2 : (fvf_H Xn m : ℝ) ≤ R * Real.sqrt M := by
    rw [← div_le_iff₀ hsq]; linarith
  have hCm1 : R⁻¹ * Real.sqrt M ≤ fvf_C Xn m := by
    rw [← le_div_iff₀ hsq]; linarith
  have hCm2 : (fvf_C Xn m : ℝ) ≤ R * Real.sqrt M := by
    rw [← div_le_iff₀ hsq]; linarith
  -- `σ`
  have hsig : fvf_sigma Xn m k = fvf_sigma Xn j₀ k :=
    fvqb_sigma_eq Xn hj₀m fun j hj1 hj2 => by have := hH j hj1.le hj2; omega
  have hG : Xn ∈ fvf_G M t R b α ν := by
    refine ⟨hmJ, ⟨hHm1, hHm2⟩, ⟨hCm1, hCm2⟩, fun j hj1 hj2 => hH j hj1 hj2, ?_, fun j hj =>
      h.hF n j (hj.trans hmM)⟩
    rw [hsig]; exact hσ n
  -- `ρ ≤ j₁`
  set j₁ := ⌊s₁ * M⌋₊ with hj₁def
  have hs₁1 : s₁ < 1 := by linarith
  have hmj₁ : m ≤ j₁ := Nat.floor_mono (by nlinarith)
  have hj₁M : j₁ < M := fvqb_floor_lt_N hs₁1 hMpos
  have hj₁s : (j₁ : ℝ) / M ≤ s₁ := fvqb_floor_le (by linarith) hMpos
  have hj₁J := hJn j₁ hj₁M.le (by linarith)
  have hj₁a := (happ' j₁ (hj₀m.trans hmj₁) hj₁M.le hj₁J s₁ ⟨by linarith, by linarith⟩
    (fvqb_floor_near (by linarith) hMpos)).1
  rw [abs_le] at hj₁a
  have hHj₁ : fvf_H Xn j₁ ≤ k := by
    refine fvqb_cast_le_of (u := Real.sqrt α * Real.sqrt M - 3) ?_ (by linarith)
    have := hj₁a.2
    rw [sub_le_iff_le_add, div_le_iff₀ hsq] at this
    nlinarith
  have hρj₁ : fvqb_rho M t α Xn ≤ j₁ := fvqb_rho_le_of (Or.inr (Or.inl ⟨hmj₁, hHj₁⟩))
  set ρ := fvqb_rho M t α Xn with hρdef
  have hρM : ρ < M := hρj₁.trans_lt hj₁M
  have hρs : (ρ : ℝ) / M ≤ s₁ :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hρj₁) hM0.le).trans hj₁s
  have hρJ := hJn ρ hρM.le (by linarith)
  -- `ρ/N > T - η'`
  have hρlow : T - η' < (ρ : ℝ) / M := by
    by_contra hc
    push_neg at hc
    rcases Nat.find_spec (fvf_rhoP_ex Xn M m k) with h1 | h1 | h1
    · have : (ρ : ℝ) = M := by exact_mod_cast h1
      rw [this, div_self hM0.ne'] at hc
      linarith
    · have hρ0 : j₀ ≤ ρ := hj₀m.trans h1.1
      set r := max ((ρ : ℝ) / M) (1 - t)
      have hr : r ∈ Icc (1 - t) (T - η') := ⟨le_max_right _ _, max_le hc (by linarith)⟩
      have := (happ' ρ hρ0 hρM.le hρJ r ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (fvqb_max_near (hjge ρ hρ0) hM0)).1
      have hmr := hm' r hr
      try dsimp only at hmr
      rw [abs_le] at this
      have e1 : (fvf_H Xn ρ : ℝ) ≥ Real.sqrt M * (Real.sqrt α + 3 * δ) := by
        have := this.1
        rw [le_sub_iff_add_le, le_div_iff₀ hsq] at this
        nlinarith
      have : (fvf_H Xn ρ : ℝ) ≤ k := by exact_mod_cast h1.2
      nlinarith
    · exact h1.2 (fvqb_burgers_nil hρJ)
  have hρT : |(ρ : ℝ) / M - T| < ε := by
    rw [abs_lt]; constructor <;> linarith
  -- `C_ρ`
  have hCρ := (happ' ρ (by
      by_contra hc; push_neg at hc
      have : (ρ : ℝ) / M < (j₀ : ℝ) / M :=
        div_lt_div_of_pos_right (by exact_mod_cast hc) hM0
      have : (j₀ : ℝ) / M ≤ 1 - t := by
        rw [div_le_iff₀ hM0]; exact Nat.floor_le (by nlinarith)
      linarith) hρM.le hρJ ((ρ : ℝ) / M) (hjN01 ρ hρM.le) (by simp)).2
  have hVd := fvqb_snd_le (hUV _ (hjN01 ρ hρM.le) T ⟨by linarith, by linarith⟩
    (by rw [abs_le]; constructor <;> linarith))
  have hCT : |(fvf_C Xn ρ : ℝ) / Real.sqrt M - (f T).2| < ε := by
    rw [abs_le] at hCρ hVd; rw [abs_lt]; constructor <;> linarith
  refine ⟨⟨⟨hG, rfl, hρJ, ?_, ?_⟩, hρM⟩, hρT, hCT⟩
  · rw [← le_div_iff₀ hsq]
    rw [abs_le] at hCρ hVd; linarith
  · have := h.hF n ρ hρM.le
    have : (0 : ℝ) ≤ (M : ℝ) ^ ν := by positivity
    linarith

end FV
