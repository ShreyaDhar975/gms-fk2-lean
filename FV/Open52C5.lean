import FV.Open52C4
import FV.EndpointCount

/-!
# FV §15 (`fvf_Core52`), part C5: the cells of the regular event

* `fvqc_D_M_hatE`: on `Ê_M^ℓ` (and without unresolved flexible orders) the backwards walk ends at
  `D(M) = (1, -ℓ)`, i.e. `fvq_bp M X 1 = M^{-1/2}(-1, ℓ)`.
* `fvqc_theta_eq_thetaE`: on the regular event (no unresolved flexible order),
  `fvqc_theta = fvqc_thetaE`: the translation `w` is fixed by the exterior and `ℓ`.
* `fvqc_cell_inv`: a cell of the regular event is invariant under replacing the
  colour-normalized interior by any interior whose embedding lies in `A_M^ℓ` and satisfies the
  prefix conditions (Lemmas `lem:er-exterior`, `lem:er-selected`).
* `fvqc_meas_RegCell`: measurability.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- **Terminal value of the backwards walk on `Ê_M^ℓ`.** -/
theorem fvqc_D_M_hatE {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) (hNF : ∀ k, Y X k ≠ .flex) :
    fvb_D X M = (1, -(l : ℝ)) := by
  obtain ⟨hJ, hXM, hWM⟩ := hX
  obtain ⟨h1, -, h3⟩ := (fvf_J_eq_iff X M).1 hJ
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hprev : (fvf_W X M').burgers = [] := by
    rcases Nat.eq_zero_or_pos M' with h0 | hpos
    · subst h0; simp [fvf_W_zero, Reduced.empty]
    · exact h3 M' hpos (by omega)
  have hW' : fvf_W X M' = ⟨List.replicate l (.ord .C), []⟩ := by
    rw [fvf_W_succ, hXM] at hWM
    simp only [Reduced.stepLeft] at hWM
    split at hWM
    · simp only [Reduced.mk.injEq] at hWM
      exact absurd hWM.2 (by rw [hprev]; simp)
    · simp only [Reduced.mk.injEq, List.cons.injEq, true_and] at hWM
      rcases hw : fvf_W X M' with ⟨os, bs⟩
      rw [hw] at hWM
      simp only at hWM
      rw [hWM.1, hWM.2]
  obtain ⟨a1, a2⟩ := fvqb_RW_bounds hNF .H M' hprev
  obtain ⟨c1, c2⟩ := fvqb_RW_bounds hNF .C M' hprev
  have hOH : cO (fvf_W X M') .H = 0 := by rw [hW']; simp [cO, List.count_replicate]
  have hOC : cO (fvf_W X M') .C = l := by rw [hW']; simp [cO, List.count_replicate]
  have hF : cF (fvf_W X M') = 0 := by rw [hW']; simp [cF, List.count_replicate]
  simp only [hOH, hOC, hF] at a1 a2 c1 c2
  have hY : Y X (-((M' + 1 : ℕ) : ℤ)) = .burger .H := fvqb_Y_burger hXM
  push_cast at a1 a2 c1 c2
  have eH : (RW X .H M' : ℝ) = 0 := by linarith
  have eC : (RW X .C M' : ℝ) = -l := by linarith
  simp only [fvb_D, Prod.mk.injEq]
  rw [fvqb_RW_succ, fvqb_RW_succ X .C, hY]
  push_cast
  rw [eH, eC]
  simp [val_burger]

lemma fvqc_NF_sw {h : Bool} {X : Seq} (hNF : ∀ k, Y X k ≠ .flex) : ∀ k, Y (fvqc_sw h X) k ≠ .flex := by
  intro k
  cases h
  · change Y (swapSeq X) k ≠ _
    rw [Var.Y_swap]
    have := hNF k
    rcases hY : Y X k with b | b | _ <;> simp_all [Sym.swap]
  · exact hNF k

lemma fvqc_NF_emb {h : Bool} {b : ℤ} {X : Seq} (hNF : ∀ k, Y X k ≠ .flex) :
    ∀ k, Y (fvqc_emb h b X) k ≠ .flex := by
  intro k
  unfold fvqc_emb
  rw [VC.Y_shiftBy]
  exact fvqc_NF_sw hNF _

lemma fvqc_Dint_dpair (X : Seq) (m : ℤ) :
    GMS.Dint X m = (((fvqc_dpair X m).1 : ℝ), ((fvqc_dpair X m).2 : ℝ)) := rfl

/-- `D(b-1) = D(a-1) + σ_h(1, -ℓ)` on `Ê`. -/
theorem fvqc_Dint_b {h : Bool} {a b : ℤ} {l : ℕ} {X : Seq} (hab : a < b)
    (hX : fvqc_emb h b X ∈ fvf_hatE (b - a).toNat l) (hNF : ∀ k, Y X k ≠ .flex) :
    GMS.Dint X (b - 1) = GMS.Dint X (a - 1) + fvqc_sig h ((1 : ℝ), -(l : ℝ)) := by
  have e1 := fvqc_D_emb h b X (b - a).toNat
  rw [fvqc_D_M_hatE hX (fvqc_NF_emb hNF), show b - 1 - ((b - a).toNat : ℤ) = a - 1 by omega] at e1
  rw [e1, fvqc_sig_sig]
  abel

/-- **On the regular event, `θ` is fixed by the exterior.** -/
theorem fvqc_theta_eq_thetaE {n : ℕ} {h : Bool} {a b : ℤ} {l : ℕ} {X : Seq} (hab : a < b)
    (hX : fvqc_emb h b X ∈ fvf_hatE (b - a).toNat l) (hNF : ∀ k, Y X k ≠ .flex) :
    fvqc_theta n h a b X = fvqc_thetaE n h a b l X := by
  simp only [fvqc_theta, fvqc_thetaE, fvqc_Dint_b hab hX hNF, fvqc_Dint_dpair]

/-- Converse of `fvqc_emb_hatE`. -/
theorem fvqc_hatE_of_emb {h : Bool} {a b : ℤ} {l : ℕ} {X : Seq} (hab : a < b)
    (hX : fvqc_emb h b X ∈ fvf_hatE (b - a).toNat l) :
    HatE l (Sheffield.segment (fvqc_sw h X) a (b - 1)) := by
  set M := (b - a).toNat with hM
  obtain ⟨hJ, -, hWM⟩ := hX
  obtain ⟨-, -, h3⟩ := (fvf_J_eq_iff _ M).1 hJ
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases lt_or_ge k M with hkM | hkM
    · have e := segment_append (fvqc_sw h X) a (a + k - 1) (b - 1) (by omega) (by omega)
      have hlen : (Sheffield.segment (fvqc_sw h X) a (a + k - 1)).length = k := by
        rw [Sheffield.Proved.segment_length]; omega
      rw [e, List.drop_left' hlen, show a + k - 1 + 1 = b - ((M - k : ℕ) : ℤ) by omega]
      have := h3 (M - k) (by omega) (by omega)
      rw [fvqc_W_emb] at this
      exact this
    · rw [List.drop_eq_nil_of_le (by rw [Sheffield.Proved.segment_length]; omega)]
      rfl
  · have := hWM
    change fvf_W _ M = _ at this
    rw [fvqc_W_emb, show b - (M : ℤ) = a by omega] at this
    exact this

lemma fvqc_dpair_congr {X X' : Seq} {c m : ℤ} (h : ∀ i, i ≤ c → X i = X' i) (hm0 : 0 ≤ m)
    (hmc : m ≤ c) : fvqc_dpair X m = fvqc_dpair X' m := by
  have hY : ∀ k, k ≤ c → Y X k = Y X' k := fun k hk => fvqc_Y_congr_left h hk
  simp only [fvqc_dpair, GMS.dWalk, GMS.dStarWalk, walk, if_pos hm0, Prod.mk.injEq]
  constructor <;>
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    rw [hY k (by omega)]

lemma fvqc_empty_sw (n : ℕ) (h : Bool) (X : Seq) :
    fvqc_sw h X ∈ EmptyEvent n ↔ X ∈ EmptyEvent n := by
  cases h
  · simp only [EmptyEvent, fvqc_sw, Bool.false_eq_true, ↓reduceIte, mem_setOf_eq, Var.window_swap,
      Var.swapR, Reduced.empty]
    simp only [Reduced.mk.injEq, List.map_eq_nil_iff]
    rcases window X 1 (2 * n) with ⟨o, b⟩
    simp
  · rfl

/-- **Invariance of a cell under interior replacement.** -/
theorem fvqc_cell_inv {n : ℕ} (hn : 1 ≤ n) {win : ℝ × ℝ × ℝ} (hw : fvt_WinOK win) {t R b α ν : ℝ} {Sθ : Set fvqc_Θ}
    {K₀ : Set (ℝ × ℝ)} {bl : ℝ} {h : Bool} {a b' : ℤ} {l : ℕ} {X X' : Seq}
    (hX : X ∈ fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l)
    (hext : ∀ i, (i < a ∨ b' ≤ i) → X' i = X i)
    (hA : fvqc_emb h b' X' ∈ fvf_A (b' - a).toNat l t R b α ν)
    (hP : fvqc_prefOK (b' - a).toNat t ν K₀ (fvqc_emb h b' X')) :
    X' ∈ fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l := by
  obtain ⟨hS, hE, hθ, -, -, hl1, hl2⟩ := hX
  obtain ⟨-, -, hM, -, ha1, hwin, -, hv, -⟩ := fvqc_sel_props hS
  have hab := hM.1
  have hv' := fvqc_hatE_of_emb hab hA.1.1
  have hb2 : b' ≤ 2 * n := (fvqc_inWin_bounds hn hw hwin).2.2.le
  refine ⟨fvqc_sel_inv hS hext hv', ?_, ?_, hA, hP, hl1, hl2⟩
  · rw [← fvqc_empty_sw n h] at hE ⊢
    refine emptyEvent_invariant ha1 hb2 hab _ _ (fun i hi => ?_) hv hv' hE
    rw [fvqc_sw_apply, fvqc_sw_apply, hext i hi]
  · have hd : fvqc_dpair X' (a - 1) = fvqc_dpair X (a - 1) :=
      fvqc_dpair_congr (c := a - 1) (fun i hi => hext i (Or.inl (by omega))) (by omega) le_rfl
    simp only [fvqc_thetaE, hd] at hθ ⊢
    exact hθ

end FV
