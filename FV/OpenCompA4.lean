import FV.OpenCompA3

/-!
# `fvz_detConv`, part 4: the discrete maximal intervals of a rational window

For a rational window `(α', β')` whose maximal cone time `T` contains the rational point `q`,
the discrete maximal flexible-order times `(mₙ, iₙ)` of `n(α', β')` containing `qn` exist for
large `n`, `iₙ/n → T`, `mₙ/n → v_Z(T)` (items (2), (4) of `fvz_Items`), and the type of the
burger at `mₙ` is eventually the direction of the limit cone (item (1) and the discrete link)
(`fvz_a_disc`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.XA

/-- The `b`-coordinate of `Zⁿ` agrees at the two ends of a flexible-order interval. -/
lemma fvz_a_crd_eq {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m i : ℤ}
    (h : IsMatch X m i) (hF : X i = .flex) {b : Burger} (hb : X m = .burger b) :
    crd b (Zfull n X ((m : ℝ) / n)) = crd b (Zfull n X (((i - 1 : ℤ) : ℝ) / n)) := by
  rw [Zfull_grid hn hX, Zfull_grid hn hX, (walk_match_eq hX h hF hb).1]

/-- **The discrete maximal intervals of a rational window.** -/
theorem fvz_a_disc {Xs : ℕ → Seq} {Zh : ℝ → ℝ × ℝ} (hZh : Continuous Zh)
    (hX : ∀ n, (∀ k, Y (Xs n) k ≠ .flex) ∧
      ∀ i, Xs n i = .flex → ∃ m, phi (Xs n) i = some m ∧ IsMatch (Xs n) m i)
    (hit : fvz_Items Xs Zh) (hreg : ConeReg (extUp Zh)) {α' β' q : ℚ} (hαq : α' < q)
    (hqβ : q < β') (hβ : β' < 0) {T : ℝ}
    (hTmax : IsMaximalConeTime (extUp Zh) (Ioo (α' : ℝ) β') T)
    (hvq : vZ (extUp Zh) T < q) (hqT : (q : ℝ) < T) :
    ∃ pr : ℕ → ℤ × ℤ,
      (∀ᶠ n in atTop, 1 ≤ n ∧ IsMaxFT n (Xs n) α' β' (pr n).1 (pr n).2 ∧
        ((pr n).1 : ℝ) ≤ (q : ℝ) * n ∧ (q : ℝ) * n ≤ (pr n).2 ∧
        (Xs n (pr n).1 = .burger .H ↔
          (extUp Zh (vZ (extUp Zh) T)).1 = (extUp Zh T).1)) ∧
      Tendsto (fun n => ((pr n).2 : ℝ) / n) atTop (𝓝 T) ∧
      Tendsto (fun n => ((pr n).1 : ℝ) / n) atTop (𝓝 (vZ (extUp Zh) T)) := by
  classical
  set Z := extUp Zh with hZdef
  set V := vZ Z T
  have hVT : V < T := LP.vZ_lt' hreg hTmax.1
  have hT0 : T < 0 := by
    have := (hTmax.2.1 ⟨hVT.le, le_rfl⟩).2
    have : (β' : ℝ) < 0 := by exact_mod_cast hβ
    linarith
  have h2 := hit.2.1 α' q β' hαq hqβ hβ T hTmax ⟨hvq.le, hqT.le⟩
  set P : ℕ → Prop := fun n => ∃ p : ℤ × ℤ, IsMaxFT n (Xs n) (α' : ℝ) β' p.1 p.2 ∧
    (p.1 : ℝ) ≤ (q : ℝ) * n ∧ (q : ℝ) * n ≤ p.2
  have hPev : ∀ᶠ n in atTop, P n ∧ 1 ≤ n := by
    filter_upwards [h2.eventually (lt_mem_nhds (show ((q : ℝ) + T) / 2 < T by linarith)),
      eventually_ge_atTop 1] with n hn hn1
    refine ⟨?_, hn1⟩
    by_contra hnP
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    unfold tMax at hn
    rw [dif_neg hnP] at hn
    have : (⌊(q : ℝ) * n⌋ : ℝ) / n ≤ q := by
      rw [div_le_iff₀ hn0]; exact Int.floor_le _
    linarith
  set pr : ℕ → ℤ × ℤ := fun n => if h : P n then h.choose else (0, 0)
  have hpr : ∀ n, P n → IsMaxFT n (Xs n) (α' : ℝ) β' (pr n).1 (pr n).2 ∧
      ((pr n).1 : ℝ) ≤ (q : ℝ) * n ∧ (q : ℝ) * n ≤ (pr n).2 := fun n h => by
    simp only [pr, dif_pos h]; exact h.choose_spec
  have hI : Tendsto (fun n => ((pr n).2 : ℝ) / n) atTop (𝓝 T) := by
    refine h2.congr' ?_
    filter_upwards [hPev] with n hn
    exact tMax_eq (hpr n hn.1).1 (hpr n hn.1).2
  -- left endpoints, by item (4)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hPev
  have hK1 : ∀ k, P (k + K) ∧ 1 ≤ k + K := fun k => hK _ (by omega)
  set δ := (T - q) / 2
  have h4 := hit.2.2 (fun k => k + K) (fun k => (pr (k + K)).2) (fun k => (pr (k + K)).1) T δ
    (fun a b h => by simp only; omega)
    (fun k => by
      have h := (hpr _ (hK1 k).1).1.2.1.2
      have hb : ((β' : ℚ) : ℝ) < 0 := by exact_mod_cast hβ
      have hn : (0 : ℝ) ≤ ((k + K : ℕ) : ℝ) := Nat.cast_nonneg _
      have : ((pr (k + K)).2 : ℝ) < 0 := by nlinarith
      exact_mod_cast this.le)
    (fun k => (hpr _ (hK1 k).1).1.1.1) (fun k => (hpr _ (hK1 k).1).1.1.2)
    (hI.comp (tendsto_add_atTop_nat K)) (by simp only [δ]; linarith) (by
      filter_upwards [(hI.comp (tendsto_add_atTop_nat K)).eventually
        (lt_mem_nhds (show (q : ℝ) + δ < T by simp only [δ]; linarith))] with k hk
      simp only [Function.comp] at hk
      have hn0 : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast (hK1 k).2
      have hm := (hpr _ (hK1 k).1).2.1
      have hmq : ((pr (k + K)).1 : ℝ) / ((k + K : ℕ) : ℝ) ≤ q := by
        rw [div_le_iff₀ hn0]; exact hm
      push_cast
      rw [sub_div]
      push_cast at hk hmq
      linarith)
  have hM : Tendsto (fun n => ((pr n).1 : ℝ) / n) atTop (𝓝 V) :=
    (tendsto_add_atTop_iff_nat K).1 h4.2.1
  -- directions
  set T0 := |V| + |T| + 1
  have hU := hit.1 T0
  have hin : ∀ {g : ℕ → ℝ} {x : ℝ}, Tendsto g atTop (𝓝 x) → -T0 < x → x < 0 →
      Tendsto (fun n => Zfull n (Xs n) (g n)) atTop (𝓝 (Zh x)) := by
    intro g x hg hx1 hx2
    refine hU.tendsto_comp hZh.continuousWithinAt (tendsto_nhdsWithin_iff.2 ⟨hg, ?_⟩)
    filter_upwards [hg.eventually (Ioo_mem_nhds hx1 hx2)] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  have hVlo : -T0 < V := by have := neg_abs_le V; linarith [abs_nonneg T]
  have hTlo : -T0 < T := by have := neg_abs_le T; linarith [abs_nonneg V]
  have hV0 : V < 0 := hVT.trans hT0
  have hZV := hin hM hVlo hV0
  have hI' : Tendsto (fun n => (((pr n).2 - 1 : ℤ) : ℝ) / n) atTop (𝓝 T) := by
    have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := hI.sub h1n
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards with n
    push_cast; rw [sub_div]
  have hZT := hin hI' hTlo hT0
  rw [show Zh V = Z V from (extUp_of_nonpos Zh hV0.le).symm] at hZV
  rw [show Zh T = Z T from (extUp_of_nonpos Zh hT0.le).symm] at hZT
  have hne : Z V ≠ Z T := hreg.2.1 T hTmax.1
  have hd : ∀ b : Burger, crd b (Z V) ≠ crd b (Z T) → ∀ᶠ n in atTop,
      crd b (Zfull n (Xs n) (((pr n).1 : ℝ) / n)) ≠
        crd b (Zfull n (Xs n) ((((pr n).2 - 1 : ℤ) : ℝ) / n)) := by
    intro b hb
    have hc : Continuous (crd b) := by
      cases b
      · exact continuous_snd
      · exact continuous_fst
    have := ((hc.tendsto _).comp hZV).sub ((hc.tendsto _).comp hZT)
    filter_upwards [this.eventually_ne (sub_ne_zero.2 hb)] with n hn
    exact fun e => hn (by simp only [Function.comp, e, sub_self])
  refine ⟨pr, ?_, hI, hM⟩
  have hdir : ∀ᶠ n in atTop, (Xs n (pr n).1 = .burger .H ↔ (Z V).1 = (Z T).1) := by
    by_cases h1 : (Z V).1 = (Z T).1
    · have h2' : (Z V).2 ≠ (Z T).2 := fun e => hne (Prod.ext h1 e)
      filter_upwards [hd .C h2', hPev] with n hn hPn
      simp only [h1, iff_true]
      obtain ⟨-, b, hb, -⟩ := (hpr n hPn.1).1.1.2
      cases b
      · exact absurd (fvz_a_crd_eq hPn.2 (hX n).1 (hpr n hPn.1).1.1.2 (hpr n hPn.1).1.1.1 hb) hn
      · exact hb
    · filter_upwards [hd .H h1, hPev] with n hn hPn
      simp only [h1, iff_false]
      intro hb
      exact hn (fvz_a_crd_eq hPn.2 (hX n).1 (hpr n hPn.1).1.1.2 (hpr n hPn.1).1.1.1 hb)
  filter_upwards [hPev, hdir] with n hn hdn
  exact ⟨hn.2, (hpr n hn.1).1, (hpr n hn.1).2.1, (hpr n hn.1).2.2, hdn⟩

end FV
