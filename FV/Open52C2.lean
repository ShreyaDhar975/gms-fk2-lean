import FV.Open52CDefs

/-!
# FV §15 (`fvf_Core52`), part C2: (C-I) structure of the selected interval

Source: `source/finite_volume_proof_reviewed.tex` l.5298–5330.

* `fvqc_mark_of_sel`: on `fvqc_sel n win h a b l` (window centre off the lattice), the discrete
  mark of result 48 is `fvt_flexMark n X win = (1 - b/(2n), 1 - (a-1)/(2n), if h then 1 else 2)`,
  `1 ≤ a < b < 2n`, and the colour-normalized interior satisfies `Ĥ E^l` (`HatE`).
* `fvqc_sel_of_nonempty`: if the window candidate set of `fvt_flexMark` is nonempty, some
  selection event holds.
* `fvqc_sel_unique`: the selection data `(h, a, b, l)` is unique.
* `fvqc_sel_inv`: the selection event is invariant under replacing the (colour-normalized)
  interior by any word in `Ĥ E^l` (`fve_sel_inv`, Lemma `lem:er-selected`).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-! ## Colour swap -/

lemma fvqc_sw_sw (h : Bool) (X : Seq) : fvqc_sw h (fvqc_sw h X) = X := by
  cases h <;> simp [fvqc_sw, Var.swapSeq_swapSeq]

lemma fvqc_sw_apply (h : Bool) (X : Seq) (i : ℤ) :
    fvqc_sw h X i = if h then X i else (X i).swap := by
  cases h <;> rfl

lemma fvqc_phi_sw (h : Bool) (X : Seq) : phi (fvqc_sw h X) = phi X := by
  cases h
  · exact Var.phi_swap X
  · rfl

lemma fvqc_isMatch_sw (h : Bool) (X : Seq) (m n : ℤ) : IsMatch (fvqc_sw h X) m n ↔ IsMatch X m n := by
  cases h
  · exact Var.isMatch_swap_iff X m n
  · rfl

lemma fvqc_sw_flex (h : Bool) (X : Seq) (i : ℤ) : fvqc_sw h X i = .flex ↔ X i = .flex := by
  rw [fvqc_sw_apply]
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases X i with b | b | _ <;> simp [Sym.swap]
  · simp

lemma fvqc_flexData_sw (h : Bool) (X : Seq) (j : ℤ) :
    flexData (fvqc_sw h X) j = (flexData X j).map (fun d => (d.1, fvqc_sw h X d.1, d.2.2)) := by
  unfold flexData
  rw [fvqc_phi_sw]
  rcases phi X j with _ | m
  · rfl
  · simp only [Option.map_some]
    cases h
    · simp [fvqc_sw, Var.window_swap, Var.swapR, Reduced.length]
    · rfl

lemma fvqc_cond_sw (n : ℕ) (win : ℝ × ℝ × ℝ) (h : Bool) (X : Seq) (j : ℤ) :
    fvqc_cond n win j (flexData (fvqc_sw h X) j) ↔ fvqc_cond n win j (flexData X j) := by
  rw [fvqc_flexData_sw]
  rcases flexData X j with _ | ⟨m, s, k⟩
  · simp [fvqc_cond]
  · simp only [Option.map_some, fvqc_cond, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨m', s', k', ⟨rfl, -, rfl⟩, h1, h2⟩; exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩
    · rintro ⟨m', s', k', ⟨rfl, -, rfl⟩, h1, h2⟩; exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h1, h2⟩

/-! ## The window condition in word time -/

lemma fvqc_inWin_bounds {n : ℕ} (hn : 1 ≤ n) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) {j m : ℤ}
    {z : ℝ} (hc : fvt_inWin win (1 - (j : ℝ) / (2 * n), 1 - ((m : ℝ) - 1) / (2 * n), z)) :
    (m : ℝ) - 1 ≤ 2 * n * (1 - win.2.2) ∧ 2 * n * (1 - win.2.2) ≤ j ∧ j < 2 * (n : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hn0 : (0 : ℝ) < 2 * n := by positivity
  simp only at h1 h2 h3 h4
  have e1 : (j : ℝ) / (2 * n) * (2 * n) = j := div_mul_cancel₀ _ hn0.ne'
  have e2 : ((m : ℝ) - 1) / (2 * n) * (2 * n) = m - 1 := div_mul_cancel₀ _ hn0.ne'
  obtain ⟨hw1, -, -, -⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : (j : ℝ) < 2 * n := by nlinarith
    exact_mod_cast this

lemma fvqc_inWin_congr {win : ℝ × ℝ × ℝ} {c : ℝ × ℝ × ℝ} (z : ℝ) :
    fvt_inWin win c ↔ fvt_inWin win (c.1, c.2.1, z) := Iff.rfl

/-! ## Selection data -/

section Sel

variable {n : ℕ} {win : ℝ × ℝ × ℝ} {h : Bool} {a b : ℤ} {l : ℕ} {X : Seq}

lemma fvqc_isMatch_of_phi_flex {Y : Seq} {j m : ℤ} (hj : Y j = .flex) (hp : phi Y j = some m) :
    IsMatch Y m j := by
  rcases fve_phi_eq_some.1 hp with h | h
  · obtain ⟨β, hβ⟩ := fve_isMatch_left_burger h
    rw [hj] at hβ; cases hβ
  · exact h

lemma fvqc_cond_flexData {Y : Seq} {j : ℤ} (hc : fvqc_cond n win j (flexData Y j)) :
    ∃ m, phi Y j = some m ∧ 1 ≤ m ∧
      fvt_inWin win (1 - (j : ℝ) / (2 * n), 1 - ((m : ℝ) - 1) / (2 * n), 0) := by
  obtain ⟨m, s, k, hd, h1, h2⟩ := hc
  unfold flexData at hd
  rcases hp : phi Y j with _ | m'
  · rw [hp] at hd; cases hd
  · rw [hp] at hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, -, -⟩ := hd
    exact ⟨m', rfl, h1, h2⟩

lemma fvqc_cond_of_phi {Y : Seq} {j m : ℤ} (hp : phi Y j = some m) (h1 : 1 ≤ m)
    (h2 : fvt_inWin win (1 - (j : ℝ) / (2 * n), 1 - ((m : ℝ) - 1) / (2 * n), 0)) :
    fvqc_cond n win j (flexData Y j) := by
  refine ⟨m, Y m, (window Y m j).length, ?_, h1, h2⟩
  unfold flexData; rw [hp]

/-- Basic properties of the selection event, in the original colours. -/
theorem fvqc_sel_props (hX : X ∈ fvqc_sel n win h a b l) :
    X b = .flex ∧ phi X b = some a ∧ IsMatch X a b ∧
      X a = (if h then .burger .H else .burger .C) ∧ 1 ≤ a ∧
      fvt_inWin win (1 - (b : ℝ) / (2 * n), 1 - ((a : ℝ) - 1) / (2 * n), 0) ∧
      (∀ j, b < j → j ≤ 2 * n → X j = .flex → ¬ fvqc_cond n win j (flexData X j)) ∧
      HatE l (Sheffield.segment (fvqc_sw h X) a (b - 1)) ∧
      (window (fvqc_sw h X) a b).length = l := by
  have hS : fvqc_sw h X ∈ fvqc_selH n win a b l := hX
  have hM := fve_sel_match hS
  have hH := (fve_sel_hatE hS).2
  obtain ⟨hb, hphi, ha, hl, hc, hmax, -⟩ := hS
  have hb' : X b = .flex := (fvqc_sw_flex h X b).1 hb
  rw [fvqc_phi_sw] at hphi
  obtain ⟨m, hm, h1, h2⟩ := fvqc_cond_flexData hc
  rw [fvqc_phi_sw, hphi] at hm
  cases hm
  refine ⟨hb', hphi, (fvqc_isMatch_sw h X a b).1 hM, ?_, h1, h2, ?_, hH, hl⟩
  · rw [fvqc_sw_apply] at ha
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
      rcases hXa : X a with β | β | _
      · rw [hXa] at ha; cases β <;> simp_all [Sym.swap, Burger.swap]
      · rw [hXa] at ha; simp [Sym.swap] at ha
      · rw [hXa] at ha; simp [Sym.swap] at ha
    · simpa using ha
  · intro j h1 h2 hj hc'
    exact hmax j h1 h2 ((fvqc_sw_flex h X j).2 hj) ((fvqc_cond_sw n win h X j).2 hc')

/-- **Uniqueness of the selection data.** -/
theorem fvqc_sel_unique (hn : 1 ≤ n) (hw : fvt_WinOK win) {h' : Bool} {a' b' : ℤ} {l' : ℕ}
    (hX : X ∈ fvqc_sel n win h a b l) (hX' : X ∈ fvqc_sel n win h' a' b' l') :
    h = h' ∧ a = a' ∧ b = b' ∧ l = l' := by
  obtain ⟨hb, hp, -, ha, h1, h2, hmax, -, hl⟩ := fvqc_sel_props hX
  obtain ⟨hb', hp', -, ha', h1', h2', hmax', -, hl'⟩ := fvqc_sel_props hX'
  have hbb : b = b' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hmax b' hlt (fvqc_inWin_bounds hn hw h2').2.2.le hb' (fvqc_cond_of_phi hp' h1' h2')
    · exact hmax' b hlt (fvqc_inWin_bounds hn hw h2).2.2.le hb (fvqc_cond_of_phi hp h1 h2)
  subst hbb
  have haa : a = a' := by rw [hp] at hp'; exact Option.some.inj hp'
  subst haa
  have hhh : h = h' := by
    rw [ha] at ha'
    cases h <;> cases h' <;> simp_all
  subst hhh
  exact ⟨rfl, rfl, rfl, hl.symm.trans hl'⟩

/-- **Invariance of the selection event under interior replacement** (Lemma `lem:er-selected`):
replacing the colour-normalized interior by any word in `Ĥ E^l` keeps the selection. -/
theorem fvqc_sel_inv {X' : Seq} (hX : X ∈ fvqc_sel n win h a b l)
    (hext : ∀ i, (i < a ∨ b ≤ i) → X' i = X i)
    (hv' : HatE l (Sheffield.segment (fvqc_sw h X') a (b - 1))) :
    X' ∈ fvqc_sel n win h a b l := by
  have hS : fvqc_sw h X ∈ fvqc_selH n win a b l := hX
  show fvqc_sw h X' ∈ fvqc_selH n win a b l
  refine fve_sel_inv hS (fun i hi => ?_) hv'
  rw [fvqc_sw_apply, fvqc_sw_apply, hext i hi]

end Sel

/-! ## The mark -/

lemma fvqc_markOf_eq {C : Set (ℝ × ℝ × ℝ)} {s e d : ℝ} (hmem : (s, e, d) ∈ C)
    (hlow : ∀ c ∈ C, s ≤ c.1) (hup : ∀ c ∈ C, c.2.1 ≤ e) :
    fvt_markOf C = (s, e, if (s, e, (1 : ℝ)) ∈ C then 1 else 2) := by
  unfold fvt_markOf
  rw [if_pos ⟨_, hmem⟩]
  have h1 : sInf (Prod.fst '' C) = s :=
    IsLeast.csInf_eq ⟨⟨_, hmem, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hlow c hc⟩
  have h2 : sSup ((fun c : ℝ × ℝ × ℝ => c.2.1) '' C) = e :=
    IsGreatest.csSup_eq ⟨⟨_, hmem, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hup c hc⟩
  rw [h1, h2]

/-- Window candidates of `fvt_flexMark`. -/
lemma fvqc_cand_iff {n : ℕ} (hn : 1 ≤ n) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) {X : Seq}
    {c : ℝ × ℝ × ℝ} :
    (fvt_inWin win c ∧ c ∈ fvt_flexCand n X) ↔
      ∃ a b : ℤ, X b = .flex ∧ phi X b = some a ∧ 1 ≤ a ∧
        fvt_inWin win (1 - (b : ℝ) / (2 * n), 1 - ((a : ℝ) - 1) / (2 * n), 0) ∧
        c = (1 - (b : ℝ) / (2 * n), 1 - ((a : ℝ) - 1) / (2 * n),
          if X a = .burger .H then 1 else 2) := by
  constructor
  · rintro ⟨hc, a, b, h1, -, -, hb, hp, rfl⟩
    exact ⟨a, b, hb, hp, h1, hc, rfl⟩
  · rintro ⟨a, b, hb, hp, h1, hc, rfl⟩
    refine ⟨hc, a, b, h1, (fvqc_isMatch_of_phi_flex hb hp).1, ?_, hb, hp, rfl⟩
    exact (fvqc_inWin_bounds hn hw hc).2.2.le

/-- **(C-I) The discrete mark is realized by the selected interval.** -/
theorem fvqc_mark_of_sel {n : ℕ} (hn : 1 ≤ n) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win)
    (hx : fvqc_offLattice n win.2.2) {h : Bool} {a b : ℤ} {l : ℕ} {X : Seq}
    (hX : X ∈ fvqc_sel n win h a b l) :
    fvt_flexMark n X win = (1 - (b : ℝ) / (2 * n), 1 - ((a : ℝ) - 1) / (2 * n),
      if h then 1 else 2) := by
  obtain ⟨hb, hp, hM, ha, h1, h2, hmax, -, -⟩ := fvqc_sel_props hX
  have hn0 : (0 : ℝ) < 2 * n := by positivity
  have hdir : (if X a = .burger .H then (1 : ℝ) else 2) = if h then 1 else 2 := by
    rw [ha]; cases h <;> simp
  set C := {c | fvt_inWin win c ∧ c ∈ fvt_flexCand n X} with hC
  have hmem : (1 - (b : ℝ) / (2 * n), 1 - ((a : ℝ) - 1) / (2 * n),
      (if h then 1 else 2 : ℝ)) ∈ C := by
    rw [hC, mem_setOf_eq, fvqc_cand_iff hn hw]
    exact ⟨a, b, hb, hp, h1, h2, by rw [hdir]⟩
  -- every candidate is nested inside the selected one
  have hcand : ∀ c ∈ C, ∃ a' b' : ℤ, b' ≤ b ∧ a ≤ a' ∧ X b' = .flex ∧ phi X b' = some a' ∧
      c = (1 - (b' : ℝ) / (2 * n), 1 - ((a' : ℝ) - 1) / (2 * n),
        if X a' = .burger .H then 1 else 2) := by
    intro c hc
    rw [hC, mem_setOf_eq, fvqc_cand_iff hn hw] at hc
    obtain ⟨a', b', hb', hp', h1', h2', rfl⟩ := hc
    have hbb : b' ≤ b := by
      by_contra hlt
      push Not at hlt
      exact hmax b' hlt (fvqc_inWin_bounds hn hw h2').2.2.le hb' (fvqc_cond_of_phi hp' h1' h2')
    have hB := fvqc_inWin_bounds hn hw h2
    have hB' := fvqc_inWin_bounds hn hw h2'
    have haa : a ≤ a' := fvqc_nested (fvqc_isMatch_of_phi_flex hb' hp') hb' hM hb hx
      hB'.1 hB'.2.1 hB.1 hB.2.1 hbb
    exact ⟨a', b', hbb, haa, hb', hp', rfl⟩
  unfold fvt_flexMark
  rw [← hC, fvqc_markOf_eq hmem]
  · congr 2
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff, OfNat.one_ne_ofNat, imp_false]
      intro h1C
      obtain ⟨a', b', -, -, -, -, he⟩ := hcand _ h1C
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2, e3⟩ := he
      have hbb : (b : ℝ) = b' := by
        have := e1; field_simp at this; linarith
      have haa : (a : ℝ) = a' := by
        have := e2; field_simp at this; linarith
      have hb'' : b = b' := by exact_mod_cast hbb
      have ha'' : a = a' := by exact_mod_cast haa
      subst hb'' ha''
      rw [ha] at e3
      simp at e3
    · simp only [if_true]
      rw [if_pos]
      simpa using hmem
  · intro c hc
    obtain ⟨a', b', hbb, -, -, -, rfl⟩ := hcand c hc
    have : (b' : ℝ) ≤ b := by exact_mod_cast hbb
    simp only
    gcongr
  · intro c hc
    obtain ⟨a', b', -, haa, -, -, rfl⟩ := hcand c hc
    have : (a : ℝ) ≤ a' := by exact_mod_cast haa
    simp only
    gcongr

/-- **(C-I) Existence of the selection** when the window candidate set is nonempty. -/
theorem fvqc_sel_of_nonempty {n : ℕ} (hn : 1 ≤ n) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win)
    {X : Seq} (hne : {c | fvt_inWin win c ∧ c ∈ fvt_flexCand n X}.Nonempty) :
    ∃ (h : Bool) (a b : ℤ) (l : ℕ), X ∈ fvqc_sel n win h a b l := by
  set S : Set ℤ := {j | X j = .flex ∧ fvqc_cond n win j (flexData X j)} with hS
  have hSne : S.Nonempty := by
    obtain ⟨c, hc⟩ := hne
    rw [mem_setOf_eq, fvqc_cand_iff hn hw] at hc
    obtain ⟨a, b, hb, hp, h1, h2, -⟩ := hc
    exact ⟨b, hb, fvqc_cond_of_phi hp h1 h2⟩
  have hSbdd : BddAbove S := by
    refine ⟨2 * n, fun j ⟨_, hj⟩ => ?_⟩
    obtain ⟨m, -, -, h2⟩ := fvqc_cond_flexData hj
    exact (fvqc_inWin_bounds hn hw h2).2.2.le
  obtain ⟨b, ⟨hb, hcb⟩, hbmax⟩ := Int.exists_greatest_of_bdd
    (P := fun j => X j = .flex ∧ fvqc_cond n win j (flexData X j))
    (let ⟨B, hB⟩ := hSbdd; ⟨B, fun z hz => hB hz⟩) (let ⟨z, hz⟩ := hSne; ⟨z, hz⟩)
  obtain ⟨a, hp, h1, h2⟩ := fvqc_cond_flexData hcb
  have hM := fvqc_isMatch_of_phi_flex hb hp
  obtain ⟨β, hβ⟩ := fve_isMatch_left_burger hM
  set h : Bool := decide (β = .H) with hh
  refine ⟨h, a, b, (window (fvqc_sw h X) a b).length, ?_⟩
  show fvqc_sw h X ∈ fvqc_selH n win a b _
  refine ⟨(fvqc_sw_flex h X b).2 hb, by rw [fvqc_phi_sw]; exact hp, ?_, rfl,
    (fvqc_cond_sw n win h X b).2 hcb, ?_, fun _ _ _ _ => trivial⟩
  · rw [fvqc_sw_apply, hβ]
    cases β <;> simp [hh, Sym.swap, Burger.swap]
  · intro j h1 h2 hj hc
    have := hbmax j ⟨(fvqc_sw_flex h X j).1 hj, (fvqc_cond_sw n win h X j).1 hc⟩
    omega

end FV
