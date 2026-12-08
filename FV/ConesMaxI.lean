import FV.ConesMaxD

/-!
# FV §16: assertion 4 of Theorem 1.2 (maximal intervals)

Source: `source/finite_volume_proof_reviewed.tex` l.5868–5935.

* `fvg_mx_core`: for an interior window `0 < b' < a < c' < 2` in `D` and any `(b,c)` with the same
  continuum and (eventually) discrete families, the unique maximal interval exists and
  `fvg_iMax / n` converges to its right end.
* `fvg_mx_red0`, `fvg_mx_red2`: the windows `(0,c)` and `(b,2)` reduce to interior ones (no cone
  interval containing `a` comes close to the boundary point, by positivity of `z` inside and
  `z(0) = z(2) = 0`).
* `fvg_item4`: assertion 4.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

section Aux

variable {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)}

lemma fvg_mx_posmin (hR : fvg_Reg z D S) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 2) :
    ∃ κ > 0, ∀ s ∈ Icc p q, κ ≤ (z s).1 ∧ κ ≤ (z s).2 := by
  have hz := hR.cont
  have hg : Continuous fun s => min (z s).1 (z s).2 := by fun_prop
  obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hpq) hg.continuousOn
  have hpos := hR.pos s0 ⟨by linarith [hs0.1], by linarith [hs0.2]⟩
  refine ⟨min (z s0).1 (z s0).2, lt_min hpos.1 hpos.2, fun s hs => ?_⟩
  have := hmin hs
  simp only [mem_ofPred_eq] at this
  exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩

lemma fvg_mx_small (hz : Continuous z) {t0 : ℝ} (h0 : z t0 = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ s, |s - t0| < δ → (z s).1 < κ ∧ (z s).2 < κ := by
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuous_iff.1 (continuous_fst.comp hz) t0 κ hκ
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.1 (continuous_snd.comp hz) t0 κ hκ
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
  have g1 := h1 s (by rw [Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
  have g2 := h2 s (by rw [Real.dist_eq]; exact hs.trans_le (min_le_right _ _))
  simp only [Function.comp_apply, h0, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at g1 g2
  exact ⟨(le_abs_self _).trans_lt g1, (le_abs_self _).trans_lt g2⟩

end Aux

lemma fvg_mx_sep {y z : ℝ → ℝ × ℝ} {κ s1 s2 : ℝ} (h1 : dist (y s1) (z s1) < κ / 4)
    (h2 : dist (y s2) (z s2) < κ / 4) (hlo : (z s1).1 < κ / 4 ∧ (z s1).2 < κ / 4)
    (hhi : κ ≤ (z s2).1 ∧ κ ≤ (z s2).2) (β : Burger) : crd β (y s1) < crd β (y s2) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1 h2
  have a1 := abs_lt.1 ((le_max_left _ _).trans_lt h1)
  have a2 := abs_lt.1 ((le_max_right _ _).trans_lt h1)
  have b1 := abs_lt.1 ((le_max_left _ _).trans_lt h2)
  have b2 := abs_lt.1 ((le_max_right _ _).trans_lt h2)
  cases β
  · show (y s1).2 < (y s2).2; linarith [a2.2, b2.1, hlo.2, hhi.2]
  · show (y s1).1 < (y s2).1; linarith [a1.2, b1.1, hlo.1, hhi.1]

lemma fvg_mx_sep_self {z : ℝ → ℝ × ℝ} {κ s1 s2 : ℝ} (hκ : 0 < κ)
    (hlo : (z s1).1 < κ / 4 ∧ (z s1).2 < κ / 4) (hhi : κ ≤ (z s2).1 ∧ κ ≤ (z s2).2)
    (β : Burger) : crd β (z s1) < crd β (z s2) :=
  fvg_mx_sep (by rw [dist_self]; positivity) (by rw [dist_self]; positivity) hlo hhi β

section Main

variable {f : fvx_E 2} {D : Set ℝ} {S : Set (ℝ × ℝ)} {Xs : ℕ → Seq}

lemma fvg_mx_core (hR : fvg_Reg (fvg_path f) D S) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w)))
    {b c a b' c' : ℝ} (hb' : b' ∈ D) (hc' : c' ∈ D) (ha : a ∈ D) (hb0 : 0 < b') (hba : b' < a)
    (hac : a < c') (hc2 : c' < 2)
    (hPeq : ∀ t, fvg_mx_P (fvg_path f) b c a t ↔ fvg_mx_P (fvg_path f) b' c' a t)
    (hBeq : ∀ᶠ n in atTop, ∀ m i, fvg_mx_B n (Xs n) b c a m i ↔ fvg_mx_B n (Xs n) b' c' a m i) :
    (∃! t, fvg_MaxCT (fvg_path f) b c a t) ∧
      ∀ t, fvg_MaxCT (fvg_path f) b c a t →
        Tendsto (fun n => fvg_iMax n (Xs n) b c a / n) atTop (𝓝 t) := by
  obtain ⟨T, hP, hmax, hva, haT⟩ := fvg_mx_max hR hb' hc' ha hb0 hba hac hc2
  have hU : ∀ t, fvg_MaxCT (fvg_path f) b c a t ↔ t = T := fun t =>
    (fvg_mx_maxCT_congr hPeq t).trans (fvg_mx_unique hR hb0 hc2 hP hmax hva t)
  refine ⟨⟨T, (hU T).2 rfl, fun t ht => (hU t).1 ht⟩, fun t ht => ?_⟩
  rw [(hU t).1 ht]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [fvg_mx_lb hR hRat Xs hmk hc' hb0 hc2 hP hva haT (half_pos hε),
    fvg_mx_ub hR hW hconv hb' hc' hb0 hba hac hc2 hmax haT (half_pos hε), hBeq] with n hl hu hbe
  obtain ⟨m0, i0, hB0, hi0⟩ := hl
  have hB0' := (hbe m0 i0).2 hB0
  obtain ⟨m, i, hB, heq, hle⟩ := fvg_mx_iMax hB0'
  rw [heq, Real.dist_eq, abs_lt]
  have hu' := hu m i ((hbe m i).1 hB)
  have : (i0 : ℝ) / n ≤ (i : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle m0 i0 hB0') (Nat.cast_nonneg _)
  constructor <;> linarith

lemma fvg_mx_red0 (hR : fvg_Reg (fvg_path f) D S) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    {c a : ℝ} (ha0 : 0 < a) (hac : a < c) (hc2 : c < 2) :
    ∃ b', b' ∈ D ∧ 0 < b' ∧ b' < a ∧
      (∀ t, fvg_mx_P (fvg_path f) 0 c a t ↔ fvg_mx_P (fvg_path f) b' c a t) ∧
      ∀ᶠ n in atTop, ∀ m i, fvg_mx_B n (Xs n) 0 c a m i ↔ fvg_mx_B n (Xs n) b' c a m i := by
  set z := fvg_path f
  obtain ⟨κ, hκ, hκz⟩ := fvg_mx_posmin hR (p := a / 2) (q := c) (by linarith) (by linarith) hc2
  obtain ⟨δ, hδ, hsm⟩ := fvg_mx_small hR.cont hR.zero (κ := κ / 4) (by linarith)
  obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn (lt_min hδ ha0 : (0 : ℝ) < min δ a)
  have hb'δ : (b' : ℝ) < δ := hb'2.trans_le (min_le_left _ _)
  have hb'a : (b' : ℝ) < a := hb'2.trans_le (min_le_right _ _)
  refine ⟨b', hRat b', hb'1, hb'a, fun t => ⟨fun ht => ?_, fun ht => ?_⟩, ?_⟩
  · refine ⟨ht.1, ?_, ht.2.2⟩
    by_contra hle
    push Not at hle
    obtain ⟨β, hβ⟩ := fvg_mx_crd_of_pr (fvg_mx_pr_v hR.cont ht.1 ht.2.1)
    have hs := fvg_mx_sep_self (z := z) hκ (hsm (fvg_v z t) (by rw [abs_lt]; constructor <;> linarith
      [ht.2.1])) (hκz t ⟨by linarith [ht.2.2.2.2], ht.2.2.1.le⟩) β
    exact absurd hβ hs.ne
  · exact ⟨ht.1, lt_trans hb'1 ht.2.1, ht.2.2⟩
  · filter_upwards [hconv (κ / 4) (by linarith), eventually_ge_atTop 1,
      fvg_mx_eventually_mul (δ := a / 2) (by linarith)] with n hcv hn1 hna
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    intro m i
    constructor
    · rintro ⟨hFT, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨hFT, ⟨?_, h2⟩, h3, h4⟩
      by_contra hle
      push Not at hle
      have hm0r : (0 : ℝ) < m := by linarith
      have hm0 : 0 ≤ m := by exact_mod_cast hm0r.le
      obtain ⟨-, -, hle', β, hβ⟩ := fvg_mx_disc hn1 (hW n).2 hm0 hFT
      have hmn : (m : ℝ) / n ≤ b' := (div_le_iff₀ hn0).2 hle
      have hmn0 : 0 ≤ (m : ℝ) / n := div_nonneg hm0r.le hn0.le
      have hi1 : a / 2 ≤ ((i : ℝ) - 1) / n := by rw [le_div_iff₀ hn0]; nlinarith
      have hi2 : ((i : ℝ) - 1) / n ≤ c := by rw [div_le_iff₀ hn0]; nlinarith
      have hs := fvg_mx_sep (hcv _ ⟨hmn0, by linarith⟩) (hcv _ ⟨by linarith, by linarith⟩)
        (hsm _ (by rw [abs_lt]; constructor <;> linarith)) (hκz _ ⟨hi1, hi2⟩) β
      exact absurd hβ hs.ne
    · rintro ⟨hFT, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨hFT, ⟨by nlinarith, h2⟩, h3, h4⟩

lemma fvg_mx_red2 (hR : fvg_Reg (fvg_path f) D S) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    {b a : ℝ} (hb0 : 0 < b) (hba : b < a) (ha2 : a < 2) :
    ∃ c', c' ∈ D ∧ a < c' ∧ c' < 2 ∧
      (∀ t, fvg_mx_P (fvg_path f) b 2 a t ↔ fvg_mx_P (fvg_path f) b c' a t) ∧
      ∀ᶠ n in atTop, ∀ m i, fvg_mx_B n (Xs n) b 2 a m i ↔ fvg_mx_B n (Xs n) b c' a m i := by
  set z := fvg_path f
  obtain ⟨κ, hκ, hκz⟩ := fvg_mx_posmin hR (p := b) (q := a) hb0 hba.le ha2
  obtain ⟨δ, hδ, hsm⟩ := fvg_mx_small hR.cont hR.two (κ := κ / 4) (by linarith)
  obtain ⟨c', hc'1, hc'2⟩ := exists_rat_btwn (max_lt ha2 (by linarith : 2 - δ < 2))
  have hc'a : a < (c' : ℝ) := (le_max_left _ _).trans_lt hc'1
  have hc'δ : 2 - δ < (c' : ℝ) := (le_max_right _ _).trans_lt hc'1
  refine ⟨c', hRat c', hc'a, hc'2, fun t => ⟨fun ht => ?_, fun ht => ?_⟩, ?_⟩
  · refine ⟨ht.1, ht.2.1, ?_, ht.2.2.2⟩
    by_contra hle
    push Not at hle
    obtain ⟨β, hβ⟩ := fvg_mx_crd_of_pr (fvg_mx_pr_v hR.cont ht.1 (by linarith [ht.2.1]))
    have hs := fvg_mx_sep_self (z := z) hκ (hsm t (by rw [abs_lt]; constructor <;> linarith
      [ht.2.2.1])) (hκz _ ⟨ht.2.1.le, ht.2.2.2.1⟩) β
    exact absurd hβ hs.ne'
  · exact ⟨ht.1, ht.2.1, ht.2.2.1.trans hc'2, ht.2.2.2⟩
  · filter_upwards [hconv (κ / 4) (by linarith), eventually_ge_atTop 1,
      fvg_mx_eventually_mul (δ := ((c' : ℝ) - (2 - δ)) / 2) (by linarith)] with n hcv hn1 hna
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    intro m i
    constructor
    · rintro ⟨hFT, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨hFT, ⟨h1, ?_⟩, h3, h4⟩
      by_contra hle
      push Not at hle
      have hm0r : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) h1
      have hm0 : 0 ≤ m := by exact_mod_cast hm0r.le
      obtain ⟨-, -, hle', β, hβ⟩ := fvg_mx_disc hn1 (hW n).2 hm0 hFT
      have hmb : b ≤ (m : ℝ) / n := (le_div_iff₀ hn0).2 h1.le
      have hma : (m : ℝ) / n ≤ a := (div_le_iff₀ hn0).2 h3
      have hi1 : 2 - δ < ((i : ℝ) - 1) / n := by rw [lt_div_iff₀ hn0]; nlinarith
      have hi2 : ((i : ℝ) - 1) / n < 2 := by rw [div_lt_iff₀ hn0]; nlinarith
      have hs := fvg_mx_sep (hcv _ ⟨by linarith, hi2.le⟩) (hcv _ ⟨by linarith, by linarith⟩)
        (hsm _ (by rw [abs_lt]; constructor <;> linarith)) (hκz _ ⟨hmb, hma⟩) β
      exact absurd hβ hs.ne'
    · rintro ⟨hFT, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨hFT, ⟨h1, by nlinarith⟩, h3, h4⟩

/-- **Theorem 1.2, assertion 4** (maximal intervals). -/
theorem fvg_item4 (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)} {Q : Set ℝ}
    (hR : fvg_Reg (fvg_path f) D S) (hQD : Q ⊆ D) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w))) :
    ∀ b c a : ℝ, b ∈ insert 0 Q → c ∈ insert 2 Q → 0 ≤ b → c ≤ 2 → ¬ (b = 0 ∧ c = 2) →
      a ∈ Q → b < a → a < c →
      (∃! t, fvg_MaxCT (fvg_path f) b c a t) ∧
      ∀ t, fvg_MaxCT (fvg_path f) b c a t →
        Tendsto (fun n => fvg_iMax n (Xs n) b c a / n) atTop (𝓝 t) := by
  intro b c a hb hc hb0 hc2 hbc ha hba hac
  have haD := hQD ha
  rcases hb0.lt_or_eq with hb0 | hb0
  · have hbD : b ∈ D := hQD ((mem_insert_iff.1 hb).resolve_left hb0.ne')
    rcases hc2.lt_or_eq with hc2 | hc2
    · have hcD : c ∈ D := hQD ((mem_insert_iff.1 hc).resolve_left hc2.ne)
      exact fvg_mx_core hR hRat hW hconv hmk hbD hcD haD hb0 hba hac hc2
        (fun _ => Iff.rfl) (Eventually.of_forall fun _ _ _ => Iff.rfl)
    · subst hc2
      obtain ⟨c', hc'D, hac', hc'2, hPe, hBe⟩ := fvg_mx_red2 hR hRat hW hconv hb0 hba hac
      exact fvg_mx_core hR hRat hW hconv hmk hbD hc'D haD hb0 hba hac' hc'2 hPe hBe
  · subst hb0
    have hc2' : c < 2 := hc2.lt_of_ne fun h => hbc ⟨rfl, h⟩
    have hcD : c ∈ D := hQD ((mem_insert_iff.1 hc).resolve_left hc2'.ne)
    obtain ⟨b', hb'D, hb'0, hb'a, hPe, hBe⟩ := fvg_mx_red0 hR hRat hW hconv hba hac hc2'
    exact fvg_mx_core hR hRat hW hconv hmk hb'D hcD haD hb'0 hb'a hac hc2' hPe hBe

end Main

end FV
