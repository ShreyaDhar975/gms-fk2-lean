import FV.ConesMaxC

/-!
# FV §16: discrete maximal intervals and marks (proof of Theorem 1.2, assertion 4)

Source: `source/finite_volume_proof_reviewed.tex` l.5868–5935, with the marks of result 48
(`fvt_flexMark`, `fvt_contMark`).

* `fvg_mx_A`: the flexible-order intervals of the mark of the window
  `(1 - c/2, 1 - b/2, 1 - x/2)`; `fvg_mx_B`: the flexible-order intervals of `IsMaxFT`
  containing `na`.
* `fvg_mx_contMark`: the continuum mark is given by the largest cone interval `T*`;
  `fvg_mx_mark`: hence discrete intervals of the mark with right end `> T* - η` exist eventually.
* `fvg_mx_iMax`: `fvg_iMax` is the largest right end of the `fvg_mx_B` family.
* `fvg_mx_ub`, `fvg_mx_lb`: upper and lower bounds for that family.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- Flexible-order intervals `[m-1, i]` of the discrete mark in the window `(b,c)` around `x`. -/
def fvg_mx_A (n : ℕ) (X : Seq) (b c x : ℝ) (m i : ℤ) : Prop :=
  1 ≤ m ∧ m < i ∧ i ≤ 2 * (n : ℤ) ∧ X i = .flex ∧ phi X i = some m ∧
    b * n < (m : ℝ) - 1 ∧ (m : ℝ) - 1 ≤ x * n ∧ x * n ≤ i ∧ (i : ℝ) < c * n

/-- Flexible-order intervals `[m, i] ⊆ nI` containing `na` (the family of `IsMaxFT`). -/
def fvg_mx_B (n : ℕ) (X : Seq) (b c a : ℝ) (m i : ℤ) : Prop :=
  FT X m i ∧ InNI n b c m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i

lemma fvg_mx_pr_of_crd {y : ℝ → ℝ × ℝ} {V T : ℝ} {β : Burger}
    (h : crd β (y V) = crd β (y T)) : fvg_mx_pr y V T = 0 := by
  unfold fvg_mx_pr
  cases β
  · have h' : (y V).2 = (y T).2 := h
    rw [h', sub_self, mul_zero]
  · have h' : (y V).1 = (y T).1 := h
    rw [h', sub_self, zero_mul]

lemma fvg_mx_crd_of_pr {y : ℝ → ℝ × ℝ} {V T : ℝ} (h : fvg_mx_pr y V T = 0) :
    ∃ β, crd β (y V) = crd β (y T) := by
  unfold fvg_mx_pr at h
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨.H, sub_eq_zero.1 h⟩
  · exact ⟨.C, sub_eq_zero.1 h⟩

/-- The discrete link in the form used here. -/
lemma fvg_mx_disc {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m i : ℤ}
    (hm0 : 0 ≤ m) (h : FT X m i) :
    fvg_Cone (fvg_Zn n X) ((m : ℝ) / n) (((i : ℝ) - 1) / n) ∧
      fvg_mx_pr (fvg_Zn n X) ((m : ℝ) / n) (((i : ℝ) - 1) / n) = 0 ∧
      (m : ℝ) / n ≤ ((i : ℝ) - 1) / n ∧
      ∃ β, crd β (fvg_Zn n X ((m : ℝ) / n)) = crd β (fvg_Zn n X (((i : ℝ) - 1) / n)) := by
  obtain ⟨hlt, β, hβ, -⟩ := h.2
  obtain ⟨h1, -, h3⟩ := fvg_disc_link hn hX hm0 h.2 h.1 hβ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨h1, fvg_mx_pr_of_crd h3, div_le_div_of_nonneg_right ?_ hn0.le, β, h3⟩
  have : (m : ℝ) + 1 ≤ i := by exact_mod_cast hlt
  linarith

/-! ## The marks -/

lemma fvg_mx_R_ev (f : fvx_E 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fvx_ev one_pos s (fvg_R f) = (√2)⁻¹ • fvg_path f (2 * (1 - s)) := by
  simp only [fvx_ev, fvg_R, fvg_path, ContinuousMap.coe_mk, projIcc_of_mem _ hs]

lemma fvg_mx_contMark {f : fvx_E 2} {D : Set ℝ} {S : Set (ℝ × ℝ)}
    (hR : fvg_Reg (fvg_path f) D S) {b c x T : ℝ} (hb0 : 0 < b) (hc2 : c < 2)
    (hP : fvg_mx_P (fvg_path f) b c x T) (hmax : ∀ t, fvg_mx_P (fvg_path f) b c x t → t ≤ T) :
    (fvt_contMark (fvg_R f) (1 - c / 2, 1 - b / 2, 1 - x / 2)).1 = 1 - T / 2 := by
  set z := fvg_path f
  set w : ℝ × ℝ × ℝ := (1 - c / 2, 1 - b / 2, 1 - x / 2) with hw
  set C := {c' : ℝ × ℝ × ℝ | fvt_inWin w c' ∧ fvt_FwdCone (fvg_R f) c'.1 c'.2.1 c'.2.2}
  have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
  have ev1 : ∀ s ∈ Icc (0 : ℝ) 1, (fvx_ev one_pos s (fvg_R f)).1 = (√2)⁻¹ * (z (2 * (1 - s))).1 :=
    fun s hs => by rw [fvg_mx_R_ev f hs]; rfl
  have ev2 : ∀ s ∈ Icc (0 : ℝ) 1, (fvx_ev one_pos s (fvg_R f)).2 = (√2)⁻¹ * (z (2 * (1 - s))).2 :=
    fun s hs => by rw [fvg_mx_R_ev f hs]; rfl
  have hc2' : c ≤ 2 := hc2.le
  have hlow : ∀ c' ∈ C, 1 - T / 2 ≤ c'.1 := by
    rintro ⟨s, t, d⟩ ⟨⟨h1, h2, h3, h4⟩, hst, hcone, hd⟩
    simp only [hw] at h1 h2 h3 h4 hst hcone hd ⊢
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc' : fvg_Cone z (2 * (1 - t)) (2 * (1 - s)) := by
      intro r hr
      have hu : 1 - r / 2 ∈ Icc s t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have huI : 1 - r / 2 ∈ Icc (0 : ℝ) 1 := ⟨hsI.1.trans hu.1, hu.2.trans htI.2⟩
      have := hcone _ hu
      rw [ev1 s hsI, ev1 _ huI, ev2 s hsI, ev2 _ huI] at this
      have e : 2 * (1 - (1 - r / 2)) = r := by ring
      rw [e] at this
      exact Prod.le_def.mpr ⟨le_of_mul_le_mul_left this.1 hs, le_of_mul_le_mul_left this.2 hs⟩
    have he' : fvg_mx_pr z (2 * (1 - t)) (2 * (1 - s)) = 0 := by
      unfold fvg_mx_pr
      rcases hd with ⟨-, h⟩ | ⟨-, h⟩
      · rw [ev1 s hsI, ev1 t htI] at h
        rw [mul_left_cancel₀ hs.ne' h, sub_self, zero_mul]
      · rw [ev2 s hsI, ev2 t htI] at h
        rw [mul_left_cancel₀ hs.ne' h, sub_self, mul_zero]
    have hv := fvg_mx_vcand hR (by linarith) (by linarith) (by linarith) hc' he'
    have hP' : fvg_mx_P z b c x (2 * (1 - s)) :=
      ⟨⟨by linarith, _, by linarith, by linarith, hc'⟩, by rw [hv]; linarith, by linarith,
        by rw [hv]; linarith, by linarith⟩
    have := hmax _ hP'
    linarith
  set V := fvg_v z T
  obtain ⟨hvT, hv0⟩ := fvg_mx_v_lt hP.1
  have hcone := fvg_mx_cone_v hR.cont hP.1
  have hpr := fvg_mx_pr_v hR.cont hP.1 (by linarith [hP.2.1])
  have eT : 2 * (1 - (1 - T / 2)) = T := by ring
  have eV : 2 * (1 - (1 - V / 2)) = V := by ring
  have hTI : 1 - T / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hP.2.2.1], by linarith⟩
  have hVI : 1 - V / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hP.2.2.1], by linarith⟩
  have hmem : ((1 - T / 2, 1 - V / 2, if (z V).1 = (z T).1 then 1 else 2) : ℝ × ℝ × ℝ) ∈ C := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [hw]; linarith [hP.2.2.1]
    · simp only [hw]; linarith [hP.2.2.2.2]
    · simp only [hw]; linarith [hP.2.2.2.1]
    · simp only [hw]; linarith [hP.2.1]
    · show 1 - T / 2 < 1 - V / 2; linarith
    · intro u hu
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hTI.1.trans hu.1, hu.2.trans hVI.2⟩
      have hr : 2 * (1 - u) ∈ Icc V T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have := Prod.le_def.mp (hcone _ hr)
      rw [ev1 _ hTI, ev1 _ huI, ev2 _ hTI, ev2 _ huI, eT]
      exact ⟨mul_le_mul_of_nonneg_left this.1 hs.le, mul_le_mul_of_nonneg_left this.2 hs.le⟩
    · show ((if (z V).1 = (z T).1 then (1 : ℝ) else 2) = 1 ∧
          (fvx_ev one_pos (1 - T / 2) (fvg_R f)).1 = (fvx_ev one_pos (1 - V / 2) (fvg_R f)).1) ∨
        ((if (z V).1 = (z T).1 then (1 : ℝ) else 2) = 2 ∧
          (fvx_ev one_pos (1 - T / 2) (fvg_R f)).2 = (fvx_ev one_pos (1 - V / 2) (fvg_R f)).2)
      rw [ev1 _ hTI, ev1 _ hVI, ev2 _ hTI, ev2 _ hVI, eT, eV]
      by_cases h : (z V).1 = (z T).1
      · exact Or.inl ⟨if_pos h, by rw [h]⟩
      · refine Or.inr ⟨if_neg h, ?_⟩
        unfold fvg_mx_pr at hpr
        rcases mul_eq_zero.1 hpr with e | e
        · exact absurd (sub_eq_zero.1 e) h
        · rw [sub_eq_zero.1 e]
  have hne : C.Nonempty := ⟨_, hmem⟩
  show (fvt_markOf C).1 = 1 - T / 2
  unfold fvt_markOf
  rw [if_pos hne]
  exact IsLeast.csInf_eq ⟨⟨_, hmem, rfl⟩, by rintro _ ⟨c', hc', rfl⟩; exact hlow c' hc'⟩

/-- **Mark lemma**: discrete intervals of the mark ending near `T*` exist eventually. -/
lemma fvg_mx_mark {f : fvx_E 2} {D : Set ℝ} {S : Set (ℝ × ℝ)}
    (hR : fvg_Reg (fvg_path f) D S) (Xs : ℕ → Seq)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w)))
    {b c x T : ℝ} (hb : b ∈ D) (hc : c ∈ D) (hx : x ∈ D) (hb0 : 0 < b) (hbx : b < x)
    (hxc : x < c) (hc2 : c < 2)
    (hP : fvg_mx_P (fvg_path f) b c x T) (hmax : ∀ t, fvg_mx_P (fvg_path f) b c x t → t ≤ T)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ m i : ℤ, fvg_mx_A n (Xs n) b c x m i ∧ T - η < (i : ℝ) / n := by
  set w : ℝ × ℝ × ℝ := (1 - c / 2, 1 - b / 2, 1 - x / 2) with hw
  have hwok : fvt_WinOK w := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hw] <;> linarith
  have e1 : 2 * (1 - w.1) = c := by simp only [hw]; ring
  have e2 : 2 * (1 - w.2.1) = b := by simp only [hw]; ring
  have e3 : 2 * (1 - w.2.2) = x := by simp only [hw]; ring
  have ht := hmk w hwok (e1 ▸ hc) (e2 ▸ hb) (e3 ▸ hx)
  have ht1 := (continuous_fst.tendsto _).comp ht
  have hcm := fvg_mx_contMark hR hb0 hc2 hP hmax
  rw [← hw] at hcm
  rw [hcm] at ht1
  have hT2 : T < 2 := by linarith [hP.2.2.1]
  set L := 1 - T / 2
  have hL : 0 < L := by simp only [L]; linarith
  have hev := (Metric.tendsto_nhds.1 ht1) (min L (η / 2)) (lt_min hL (by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp_apply, Real.dist_eq] at hn
  set Cn := {c' | fvt_inWin w c' ∧ c' ∈ fvt_flexCand n (Xs n)}
  have hne : Cn.Nonempty := by
    by_contra hne
    have h0 : (fvt_flexMark n (Xs n) w).1 = 0 := by
      show (fvt_markOf Cn).1 = 0
      unfold fvt_markOf; rw [if_neg hne]; rfl
    rw [h0] at hn
    have := abs_lt.1 hn
    linarith [min_le_left L (η / 2)]
  have h1 : (fvt_flexMark n (Xs n) w).1 = sInf (Prod.fst '' Cn) := by
    show (fvt_markOf Cn).1 = _
    unfold fvt_markOf; rw [if_pos hne]
  have hlt : sInf (Prod.fst '' Cn) < L + η / 2 := by
    rw [← h1]; linarith [(abs_lt.1 hn).2, min_le_right L (η / 2)]
  obtain ⟨_, ⟨c', hc', rfl⟩, hc'lt⟩ := exists_lt_of_csInf_lt (hne.image _) hlt
  obtain ⟨⟨g1, g2, g3, g4⟩, m, i, hm1, hmi, hi2, hF, hphi, rfl⟩ := hc'
  simp only [hw] at g1 g2 g3 g4 hc'lt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have ei : (i : ℝ) / (2 * n) = ((i : ℝ) / n) / 2 := by rw [div_div, mul_comm (n : ℝ)]
  have em : ((m : ℝ) - 1) / (2 * n) = (((m : ℝ) - 1) / n) / 2 := by
    rw [div_div, mul_comm (n : ℝ)]
  rw [ei] at g1 g2 hc'lt
  rw [em] at g3 g4
  refine ⟨m, i, ⟨hm1, hmi, hi2, hF, hphi, ?_, ?_, ?_, ?_⟩, by simp only [L] at hc'lt; linarith⟩
  · have : b < ((m : ℝ) - 1) / n := by linarith
    exact (lt_div_iff₀ hn0).1 this
  · have : ((m : ℝ) - 1) / n ≤ x := by linarith
    exact (div_le_iff₀ hn0).1 this
  · have : x ≤ (i : ℝ) / n := by linarith
    exact (le_div_iff₀ hn0).1 this
  · have : (i : ℝ) / n < c := by linarith
    exact (div_lt_iff₀ hn0).1 this

/-! ## `fvg_iMax` -/

lemma fvg_mx_iMax {n : ℕ} {X : Seq} {b c a : ℝ} {m0 i0 : ℤ} (h0 : fvg_mx_B n X b c a m0 i0) :
    ∃ m i, fvg_mx_B n X b c a m i ∧ fvg_iMax n X b c a = i ∧
      ∀ m' i', fvg_mx_B n X b c a m' i' → i' ≤ i := by
  have hex : ∃ m i : ℤ, IsMaxFT n X b c m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i :=
    maxF_exists h0.1 h0.2.1 ⟨h0.2.2.1, h0.2.2.2⟩
  have hh := hex.choose_spec.choose_spec
  refine ⟨hex.choose, hex.choose_spec.choose, ⟨hh.1.1, hh.1.2.1, hh.2⟩, ?_, ?_⟩
  · unfold fvg_iMax; rw [dif_pos hex]
  · intro m' i' h'
    have hl := excursion_laminar hh.1.1.2 hh.1.1.1 h'.1.2 h'.1.1
    rcases hl with (hd | hd) | ⟨_, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have : (hex.choose_spec.choose : ℝ) < m' := by exact_mod_cast hd
      linarith [hh.2.2, h'.2.2.1]
    · exfalso
      have : (i' : ℝ) < hex.choose := by exact_mod_cast hd
      linarith [hh.2.1, h'.2.2.2]
    · exact h2
    · rcases eq_or_lt_of_le h1 with e1 | e1
      · have hm : IsMatch X hex.choose i' := e1 ▸ h'.1.2
        exact (Sheffield.isMatch_unique X hh.1.1.2 hm).ge
      · rcases eq_or_lt_of_le h2 with e2 | e2
        · exact e2.ge
        · exact absurd ⟨m', i', h'.1, h'.2.1, e1, e2⟩ hh.1.2.2

/-! ## Upper and lower bounds -/

section Bounds

variable {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)} {Xs : ℕ → Seq}

lemma fvg_mx_ub (hR : fvg_Reg z D S) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2, dist (fvg_Zn n (Xs n) t) (z t) < ε)
    {b c a T : ℝ} (hb : b ∈ D) (hc : c ∈ D) (hb0 : 0 < b) (hba : b < a) (hac : a < c)
    (hc2 : c < 2) (hmax : ∀ t, fvg_mx_P z b c a t → t ≤ T) (haT : a < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m i, fvg_mx_B n (Xs n) b c a m i → (i : ℝ) / n < T + ε := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop
    (hne.and_eventually (eventually_ge_atTop 1))
  have hP' : ∀ k, ∃ m i : ℤ, fvg_mx_B (φ k) (Xs (φ k)) b c a m i ∧
      T + ε ≤ (i : ℝ) / (φ k) := fun k => by
    have := (hP k).1; push Not at this; exact this
  choose M I hB hge using hP'
  have hn1 : ∀ k, 1 ≤ φ k := fun k => (hP k).2
  have hn0 : ∀ k, (0 : ℝ) < φ k := fun k => by exact_mod_cast hn1 k
  have hM0 : ∀ k, 0 ≤ M k := fun k => by
    have h1 := (hB k).2.1.1
    have : (0 : ℝ) < M k := lt_of_le_of_lt (by positivity) h1
    exact_mod_cast this.le
  have hD := fun k => fvg_mx_disc (hn1 k) (hW (φ k)).2 (hM0 k) (hB k).1
  set p : ℕ → ℝ × ℝ := fun k => ((M k : ℝ) / φ k, ((I k : ℝ) - 1) / φ k)
  have hpm : ∀ k, p k ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2 := fun k => by
    have h1 := (hB k).2.1.1
    have h2 := (hB k).2.1.2
    have h3 := (hB k).2.2.1
    have hd := (hD k).2.2.1
    have hM : 0 ≤ (M k : ℝ) / φ k := div_nonneg (by exact_mod_cast hM0 k) (hn0 k).le
    have hI : ((I k : ℝ) - 1) / φ k ≤ 2 := by
      rw [div_le_iff₀ (hn0 k)]; nlinarith
    exact ⟨⟨hM, by linarith⟩, ⟨by linarith, hI⟩⟩
  obtain ⟨⟨V', T'⟩, -, ψ, hψ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpm
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hconv' : ∀ ε > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn (φ (ψ k)) (Xs (φ (ψ k))) s) (z s) < ε := fun ε hε =>
    hφψ.tendsto_atTop.eventually (hconv ε hε)
  have hV : Tendsto (fun k => (p (ψ k)).1) atTop (𝓝 V') := hlim.fst_nhds
  have hT : Tendsto (fun k => (p (ψ k)).2) atTop (𝓝 T') := hlim.snd_nhds
  obtain ⟨hcV, heV⟩ := fvg_mx_lim hR.cont hconv' hV hT (fun k => (hD (ψ k)).2.2.1)
    (fun k => (hpm (ψ k)).1.1) (fun k => (hpm (ψ k)).2.2) (fun k => (hD (ψ k)).1)
    (fun k => (hD (ψ k)).2.1)
  have hVb : b ≤ V' := ge_of_tendsto hV (Eventually.of_forall fun k => by
    show b ≤ (M (ψ k) : ℝ) / φ (ψ k)
    rw [le_div_iff₀ (hn0 _)]; exact (hB (ψ k)).2.1.1.le)
  have hVa : V' ≤ a := le_of_tendsto hV (Eventually.of_forall fun k => by
    show (M (ψ k) : ℝ) / φ (ψ k) ≤ a
    rw [div_le_iff₀ (hn0 _)]; exact (hB (ψ k)).2.2.1)
  have hTc : T' ≤ c := le_of_tendsto hT (Eventually.of_forall fun k => by
    show ((I (ψ k) : ℝ) - 1) / φ (ψ k) ≤ c
    rw [div_le_iff₀ (hn0 _)]; linarith [(hB (ψ k)).2.1.2])
  have hTT : T + ε / 2 ≤ T' := by
    have h1n : Tendsto (fun k => (1 : ℝ) / (φ (ψ k) : ℕ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hφψ.tendsto_atTop
    have hev := h1n.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    refine ge_of_tendsto hT (hev.mono fun k hk => ?_)
    have := hge (ψ k)
    have e : ((I (ψ k) : ℝ) - 1) / φ (ψ k) = (I (ψ k) : ℝ) / φ (ψ k) - 1 / φ (ψ k) :=
      sub_div _ _ _
    show T + ε / 2 ≤ ((I (ψ k) : ℝ) - 1) / φ (ψ k)
    rw [e]; linarith
  have hbV : b < V' := by
    rcases hVb.lt_or_eq with h | h
    · exact h
    · exfalso
      exact fvg_mx_recD hR hb hb0 (by linarith) (by linarith) (by rw [h]; exact hcV)
        (by rw [h]; exact heV)
  have hTc' : T' < c := by
    rcases hTc.lt_or_eq with h | h
    · exact h
    · exfalso
      exact fvg_mx_notCT hR hc (V := V') (by linarith) hc2 (by linarith) (by rw [← h]; exact hcV)
  have hvT := fvg_mx_vcand hR (by linarith) (by linarith) (by linarith) hcV heV
  have hP' : fvg_mx_P z b c a T' := ⟨⟨by linarith, V', by linarith, by linarith, hcV⟩,
    by rw [hvT]; exact hbV, hTc', by rw [hvT]; exact hVa, by linarith⟩
  linarith [hmax T' hP']

lemma fvg_mx_eventually_mul {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * δ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / δ))] with n hn
  exact (div_le_iff₀ hδ).1 hn

end Bounds

lemma fvg_mx_lb {f : fvx_E 2} {D : Set ℝ} {S : Set (ℝ × ℝ)}
    (hR : fvg_Reg (fvg_path f) D S) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D) (Xs : ℕ → Seq)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w)))
    {b c a T : ℝ} (hc : c ∈ D) (hb0 : 0 < b) (hc2 : c < 2)
    (hP : fvg_mx_P (fvg_path f) b c a T) (hva : fvg_v (fvg_path f) T < a) (haT : a < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ m i, fvg_mx_B n (Xs n) b c a m i ∧ T - ε < (i : ℝ) / n := by
  set z := fvg_path f
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn hP.2.1
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn hva
  have hP2 : fvg_mx_P z b' c a' T := ⟨hP.1, hb2, hP.2.2.1, ha1.le, by linarith⟩
  obtain ⟨T2, hPT2, hmax2, -, -⟩ := fvg_mx_max hR (hRat b') hc (hRat a') (by linarith)
    (by linarith) (by linarith [hP.2.2.1]) hc2
  have hT2 : T ≤ T2 := hmax2 T hP2
  have hmk' := fvg_mx_mark hR Xs hmk (hRat b') hc (hRat a') (by linarith) (by linarith)
    (by linarith [hP.2.2.1]) hc2 hPT2 hmax2 (η := min ε (T - a)) (lt_min hε (by linarith))
  filter_upwards [hmk', fvg_mx_eventually_mul (sub_pos.2 hb1),
    fvg_mx_eventually_mul (sub_pos.2 ha2), eventually_ge_atTop 1] with n hA h1 h2 h3
  obtain ⟨m, i, ⟨hm1, hmi, hi2, hF, hphi, k1, k2, k3, k4⟩, hi⟩ := hA
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  have hia : a < (i : ℝ) / n := by linarith [min_le_right ε (T - a)]
  refine ⟨m, i, ⟨⟨hF, fve_ep_phi_flex hF hphi⟩, ⟨by nlinarith, k4⟩, by nlinarith,
    ((le_div_iff₀ hn0).1 hia.le)⟩, by linarith [min_le_left ε (T - a)]⟩

end FV
