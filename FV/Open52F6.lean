import FV.Open52F5
import FV.ConesMaxD

/-!
# FV §15 (`fvf_Core52`), part F6: structure of the continuum mark on regular paths

For a duration-two path `f` satisfying the pathwise regularity `fvg_Reg` of §16 (Corollary 8,
Lemmas 9, 10, Proposition 13), and a window `win` whose (forward) coordinates are in the set of
deterministic times `D`, the continuum mark `(s, e, d) = fvt_contMark (fvg_R f) win` is the
maximal forward cone interval: it is itself a candidate (`fvt_FwdCone` with direction `d`), it is
strict (`w(u) > w(s)` on `(s,e)`, `w(e) ≠ w(s)`), and it contains every candidate
(`fvqf_mark_struct`). `fvqf_nearFull` gives candidates of almost full duration.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

variable {f : fvx_E 2}

lemma fvqf_R_Φ (w : fvx_E 1) : fvg_R (fvf_Φ w) = w := by
  ext1 s
  have hs2 : 2 * (1 - (s : ℝ)) ∈ Icc (0 : ℝ) 2 := ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have h := fvf_ev_Φ w hs2
  have e1 : 1 - 2 * (1 - (s : ℝ)) / 2 = s := by ring
  rw [e1] at h
  change (Real.sqrt 2)⁻¹ • fvx_ev two_pos (2 * (1 - (s : ℝ))) (fvf_Φ w) = w s
  rw [h, smul_smul, inv_mul_cancel₀ fvf_sqrt2, one_smul]
  simp only [fvx_ev, projIcc_of_mem _ s.2]

/-- A forward cone candidate of `R f` gives a backward cone interval of `f` with `pr = 0`. -/
lemma fvqf_cone_of_fwd {s t d : ℝ} (hs0 : 0 ≤ s) (ht1 : t ≤ 1)
    (hcf : fvt_FwdCone (fvg_R f) s t d) :
    fvg_Cone (fvg_path f) (2 * (1 - t)) (2 * (1 - s)) ∧
      fvg_mx_pr (fvg_path f) (2 * (1 - t)) (2 * (1 - s)) = 0 := by
  set z := fvg_path f
  obtain ⟨hst, hcone, hd⟩ := hcf
  have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
  have ev1 : ∀ s ∈ Icc (0 : ℝ) 1, (fvx_ev one_pos s (fvg_R f)).1 = (√2)⁻¹ * (z (2 * (1 - s))).1 :=
    fun s hs => by rw [fvg_mx_R_ev f hs]; rfl
  have ev2 : ∀ s ∈ Icc (0 : ℝ) 1, (fvx_ev one_pos s (fvg_R f)).2 = (√2)⁻¹ * (z (2 * (1 - s))).2 :=
    fun s hs => by rw [fvg_mx_R_ev f hs]; rfl
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht1⟩
  refine ⟨?_, ?_⟩
  · intro r hr
    have hu : 1 - r / 2 ∈ Icc s t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have huI : 1 - r / 2 ∈ Icc (0 : ℝ) 1 := ⟨hsI.1.trans hu.1, hu.2.trans htI.2⟩
    have := hcone _ hu
    rw [ev1 s hsI, ev1 _ huI, ev2 s hsI, ev2 _ huI] at this
    have e : 2 * (1 - (1 - r / 2)) = r := by ring
    rw [e] at this
    exact Prod.le_def.mpr ⟨le_of_mul_le_mul_left this.1 hs, le_of_mul_le_mul_left this.2 hs⟩
  · unfold fvg_mx_pr
    rcases hd with ⟨-, h⟩ | ⟨-, h⟩
    · rw [ev1 s hsI, ev1 t htI] at h
      rw [mul_left_cancel₀ hs.ne' h, sub_self, zero_mul]
    · rw [ev2 s hsI, ev2 t htI] at h
      rw [mul_left_cancel₀ hs.ne' h, sub_self, mul_zero]

/-- A backward cone interval of `f` with `pr = 0` gives a forward cone candidate of `R f`. -/
lemma fvqf_fwd_of_cone {V T : ℝ} (hV0 : 0 ≤ V) (hVT : V < T) (hT2 : T ≤ 2)
    (hcone : fvg_Cone (fvg_path f) V T) (hpr : fvg_mx_pr (fvg_path f) V T = 0) :
    fvt_FwdCone (fvg_R f) (1 - T / 2) (1 - V / 2)
      (if (fvg_path f V).1 = (fvg_path f T).1 then 1 else 2) := by
  set z := fvg_path f
  have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
  have ev1 : ∀ s ∈ Icc (0 : ℝ) 1, (fvx_ev one_pos s (fvg_R f)).1 = (√2)⁻¹ * (z (2 * (1 - s))).1 :=
    fun s hs => by rw [fvg_mx_R_ev f hs]; rfl
  have ev2 : ∀ s ∈ Icc (0 : ℝ) 1, (fvx_ev one_pos s (fvg_R f)).2 = (√2)⁻¹ * (z (2 * (1 - s))).2 :=
    fun s hs => by rw [fvg_mx_R_ev f hs]; rfl
  have eT : 2 * (1 - (1 - T / 2)) = T := by ring
  have eV : 2 * (1 - (1 - V / 2)) = V := by ring
  have hTI : 1 - T / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hVI : 1 - V / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨by linarith, ?_, ?_⟩
  · intro u hu
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hTI.1.trans hu.1, hu.2.trans hVI.2⟩
    have hr : 2 * (1 - u) ∈ Icc V T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have := Prod.le_def.mp (hcone _ hr)
    rw [ev1 _ hTI, ev1 _ huI, ev2 _ hTI, ev2 _ huI, eT]
    exact ⟨mul_le_mul_of_nonneg_left this.1 hs.le, mul_le_mul_of_nonneg_left this.2 hs.le⟩
  · rw [ev1 _ hTI, ev1 _ hVI, ev2 _ hTI, ev2 _ hVI, eT, eV]
    by_cases h : (z V).1 = (z T).1
    · exact Or.inl ⟨if_pos h, by rw [h]⟩
    · refine Or.inr ⟨if_neg h, ?_⟩
      unfold fvg_mx_pr at hpr
      rcases mul_eq_zero.1 hpr with e | e
      · exact absurd (sub_eq_zero.1 e) h
      · rw [sub_eq_zero.1 e]

/-- **Structure of the continuum mark on regular paths.** -/
theorem fvqf_mark_struct {D : Set ℝ} {S : Set (ℝ × ℝ)} (hR : fvg_Reg (fvg_path f) D S)
    {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) (hbD : 2 * (1 - win.2.1) ∈ D)
    (hcD : 2 * (1 - win.1) ∈ D) (haD : 2 * (1 - win.2.2) ∈ D)
    {m : ℝ × ℝ × ℝ} (hm : m = fvt_contMark (fvg_R f) win) :
    fvt_inWin win m ∧ (m.2.2 = 1 ∨ m.2.2 = 2) ∧ fvt_FwdCone (fvg_R f) m.1 m.2.1 m.2.2 ∧
      (∀ u ∈ Ioo m.1 m.2.1, (fvx_ev one_pos m.1 (fvg_R f)).1 < (fvx_ev one_pos u (fvg_R f)).1 ∧
        (fvx_ev one_pos m.1 (fvg_R f)).2 < (fvx_ev one_pos u (fvg_R f)).2) ∧
      fvx_ev one_pos m.1 (fvg_R f) ≠ fvx_ev one_pos m.2.1 (fvg_R f) ∧
      ∀ c : ℝ × ℝ × ℝ, fvt_inWin win c → fvt_FwdCone (fvg_R f) c.1 c.2.1 c.2.2 →
        m.1 ≤ c.1 ∧ c.2.1 ≤ m.2.1 := by
  set z := fvg_path f with hz
  obtain ⟨a₀, b₀, x⟩ := win
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
  simp only at hw1 hw2 hw3 hw4 hbD hcD haD
  obtain ⟨T, hP, hmax, hva, haT⟩ := fvg_mx_max hR hbD hcD haD (by linarith) (by linarith)
    (by linarith) (by linarith)
  set V := fvg_v z T with hV
  have hV0 : 0 < V := by linarith [hP.2.1]
  have hVT : V < T := (fvg_mx_v_lt hP.1).1
  have hT2 : T < 2 := by linarith [hP.2.2.1]
  have hcone := fvg_mx_cone_v hR.cont hP.1
  have hpr := fvg_mx_pr_v hR.cont hP.1 hV0
  obtain ⟨hstr, hne⟩ := hR.strict V T hV0 hVT hT2 hcone
  set d₀ : ℝ := if (z V).1 = (z T).1 then 1 else 2 with hd₀
  have hc₀ := fvqf_fwd_of_cone hV0.le hVT hT2.le hcone hpr
  set C := {c' : ℝ × ℝ × ℝ | fvt_inWin (a₀, b₀, x) c' ∧ fvt_FwdCone (fvg_R f) c'.1 c'.2.1 c'.2.2}
    with hC
  have hmem : ((1 - T / 2, 1 - V / 2, d₀) : ℝ × ℝ × ℝ) ∈ C := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hc₀⟩ <;> simp only
    · linarith [hP.2.2.1]
    · linarith [hP.2.2.2.2]
    · linarith [hP.2.2.2.1]
    · linarith [hP.2.1]
  -- every candidate is nested in `[1 - T/2, 1 - V/2]`
  have hbd : ∀ c ∈ C, 1 - T / 2 ≤ c.1 ∧ c.2.1 ≤ 1 - V / 2 := by
    rintro ⟨s, t, d⟩ ⟨⟨h1, h2, h3, h4⟩, hcf⟩
    simp only at h1 h2 h3 h4 hcf ⊢
    have hst := hcf.1
    obtain ⟨hc', he'⟩ := fvqf_cone_of_fwd (by linarith) (by linarith) hcf
    have hv := fvg_mx_vcand hR (by linarith) (by linarith) (by linarith) hc' he'
    have hP' : fvg_mx_P z (2 * (1 - b₀)) (2 * (1 - a₀)) (2 * (1 - x)) (2 * (1 - s)) :=
      ⟨⟨by linarith, _, by linarith, by linarith, hc'⟩, by rw [hv]; linarith, by linarith,
        by rw [hv]; linarith, by linarith⟩
    have hT' := hmax _ hP'
    refine ⟨by linarith, ?_⟩
    by_contra hlt
    push Not at hlt
    have hV' : 2 * (1 - t) < V := by linarith
    rcases hT'.lt_or_eq with hlt' | heq
    · have h1 := hstr (2 * (1 - s)) ⟨by linarith [hP.2.2.2.1], hlt'⟩
      have h2 := Prod.le_def.mp (hc' V ⟨hV'.le, by linarith [hP.2.2.2.1]⟩)
      unfold fvg_mx_pr at hpr
      rcases mul_eq_zero.1 hpr with e | e <;> linarith [h1.1, h1.2, h2.1, h2.2, sub_eq_zero.1 e]
    · rw [heq] at hc'
      have := fvg_mx_v_le (by linarith) (by linarith) hc'
      linarith
  have hCne : C.Nonempty := ⟨_, hmem⟩
  have hinf : sInf (Prod.fst '' C) = 1 - T / 2 :=
    IsLeast.csInf_eq ⟨⟨_, hmem, rfl⟩, by rintro _ ⟨c', hc', rfl⟩; exact (hbd c' hc').1⟩
  have hsup : sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' C) = 1 - V / 2 :=
    IsGreatest.csSup_eq ⟨⟨_, hmem, rfl⟩, by rintro _ ⟨c', hc', rfl⟩; exact (hbd c' hc').2⟩
  have hmeq : m = (1 - T / 2, 1 - V / 2,
      if ((1 - T / 2, 1 - V / 2, (1 : ℝ)) : ℝ × ℝ × ℝ) ∈ C then 1 else 2) := by
    rw [hm, fvt_contMark, fvt_markOf]
    rw [if_pos hCne, hinf, hsup]
    congr
  have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hTI : 1 - T / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hVI : 1 - V / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have eT : 2 * (1 - (1 - T / 2)) = T := by ring
  have eV : 2 * (1 - (1 - V / 2)) = V := by ring
  rw [hmeq]
  simp only
  refine ⟨hmem.1, ?_, ?_, ?_, ?_, fun c hc hcf => hbd c ⟨hc, hcf⟩⟩
  · by_cases h : ((1 - T / 2, 1 - V / 2, (1 : ℝ)) : ℝ × ℝ × ℝ) ∈ C
    · left; rw [if_pos h]
    · right; rw [if_neg h]
  · by_cases h : ((1 - T / 2, 1 - V / 2, (1 : ℝ)) : ℝ × ℝ × ℝ) ∈ C
    · rw [if_pos h]; exact h.2
    · rw [if_neg h]
      have hd2 : d₀ = 2 := by
        rcases eq_or_ne d₀ 1 with h1 | h1
        · exact absurd (h1 ▸ hmem) h
        · rw [hd₀] at h1 ⊢; split_ifs at h1 ⊢ <;> simp_all
      have := hc₀
      rw [← hd₀, hd2] at this
      exact this
  · intro u hu
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hTI.1.trans hu.1.le, hu.2.le.trans hVI.2⟩
    have hr : 2 * (1 - u) ∈ Ioo V T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have := hstr _ hr
    rw [fvg_mx_R_ev f hTI, fvg_mx_R_ev f huI, eT]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨mul_lt_mul_of_pos_left this.1 hs, mul_lt_mul_of_pos_left this.2 hs⟩
  · rw [fvg_mx_R_ev f hTI, fvg_mx_R_ev f hVI, eT, eV]
    intro h
    exact hne (smul_right_injective _ hs.ne' h).symm

/-- **Candidates of almost full duration** (Proposition 13 through `fvg_Reg.nearFull`). -/
lemma fvqf_nearFull {D : Set ℝ} {S : Set (ℝ × ℝ)} (hR : fvg_Reg (fvg_path f) D S) {ε : ℝ}
    (hε : 0 < ε) : ∃ s e d : ℝ, 0 < s ∧ s < ε ∧ 1 - ε < e ∧ e < 1 ∧
      fvt_FwdCone (fvg_R f) s e d := by
  obtain ⟨s', t', hs'0, hs'ε, ht'ε, ht'2, hc⟩ :=
    hR.nearFull (min (2 * ε) 1) (lt_min (by linarith) one_pos)
  have hm1 := min_le_left (2 * ε) 1
  have hm2 := min_le_right (2 * ε) 1
  have hst : s' < t' := by linarith
  have hCT : fvg_IsCT (fvg_path f) t' := ⟨by linarith, s', hs'0.le, hst, hc⟩
  obtain ⟨hvt, hv0⟩ := fvg_mx_v_lt hCT
  have hvle : fvg_v (fvg_path f) t' ≤ s' := fvg_mx_v_le hs'0.le hst.le hc
  have hcone := fvg_mx_cone_v hR.cont hCT
  have hvpos : 0 < fvg_v (fvg_path f) t' := by
    rcases hv0.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := Prod.le_def.mp (hcone 0 ⟨h.symm.le, by linarith⟩)
      rw [hR.zero] at h1
      have := hR.pos t' ⟨by linarith, ht'2⟩
      exact absurd h1.1 (not_le.2 this.1)
  have hpr := fvg_mx_pr_v hR.cont hCT hvpos
  exact ⟨_, _, _, by linarith, by linarith, by linarith, by linarith,
    fvqf_fwd_of_cone hv0 hvt ht'2.le hcone hpr⟩

end FV
