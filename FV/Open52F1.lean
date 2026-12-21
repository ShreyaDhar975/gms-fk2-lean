import FV.Open52C
import FV.Deterministic

/-!
# FV §15 (`fvf_Core52`), part F1: (C-IV-b) discrete dictionary for the selected interval

Source: `source/finite_volume_proof_reviewed.tex` l.5262–5400.

* `fvqf_W_int`: `W_n(1 - m/(2n)) = (2n)^{-1/2} D(m)` at integer times `0 ≤ m ≤ 2n`.
* `fvqf_T_emb`: for the embedded interior `X' = emb h b X ∈ Ê_M^ℓ`, the typed order counts
  `(H_k, C_k)(X')` agree with `σ_h(D(b-1-k) - D(b-1))` up to `F_k(X') + 1`, for all `k ≤ M`.
* `fvqf_H_pred`: on `Ê_M^ℓ`, `X(-(M-1), -1) = c^ℓ` (so `H_{M-1} = 0`).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- `W_n(1 - m/(2n)) = (2n)^{-1/2} D(m)` for integers `0 ≤ m ≤ 2n`. -/
lemma fvqf_W_int {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hNF : ∀ k, Y X k ≠ .flex) {m : ℤ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 2 * n) :
    fvx_ev one_pos (1 - (m : ℝ) / (2 * n)) (fvt_W n X) =
      (Real.sqrt ((2 * n : ℕ) : ℝ))⁻¹ • GMS.Dint X m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have hm1' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm1
  have hq : (m : ℝ) / (2 * n) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm1'
  have hq0 : 0 ≤ (m : ℝ) / (2 * n) := by positivity
  have hmem : 1 - (m : ℝ) / (2 * n) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [fvx_ev, fvt_W, ContinuousMap.comp_apply, projIcc_of_mem _ hmem]
  have hmem2 : (1 : ℝ) + -1 * (1 - (m : ℝ) / (2 * n)) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have e1 : fvt_lin 1 (-1) ⟨1 - (m : ℝ) / (2 * n), hmem⟩ =
      ⟨(m : ℝ) / (2 * n), by constructor <;> linarith⟩ := by
    apply Subtype.ext
    simp only [fvt_lin, ContinuousMap.coe_mk, projIcc_of_mem _ hmem2]
    ring
  rw [e1, GMS.ZnPath_apply (2 * n) (by omega) X hNF 1]
  congr 1
  have : ((2 * n : ℕ) : ℝ) * ((m : ℝ) / (2 * n)) = (m : ℝ) := by push_cast; field_simp
  simp only [this, GMS.XA.linInterp_int]

/-- On `Ê_M^ℓ`, the burger-free part: `X(-(M-1),-1) = c^ℓ`. -/
lemma fvqf_W_pred {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) :
    fvf_W X (M - 1) = ⟨List.replicate l (.ord .C), []⟩ := by
  obtain ⟨hJ, hXM, hWM⟩ := hX
  obtain ⟨h1, -, h3⟩ := (fvf_J_eq_iff X M).1 hJ
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hprev : (fvf_W X M').burgers = [] := by
    rcases Nat.eq_zero_or_pos M' with h0 | hpos
    · subst h0; simp [fvf_W_zero, Reduced.empty]
    · exact h3 M' hpos (by omega)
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

lemma fvqf_H_pred {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) : fvf_H X (M - 1) = 0 := by
  simp [fvf_H, fvqf_W_pred hX, cO, List.count_replicate]

lemma fvqf_HC_M {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) :
    fvf_H X M = 0 ∧ fvf_C X M = l := by
  have h := hX.2.2
  simp [fvf_H, fvf_C, h, cO, List.count_replicate]

/-- Burger-free windows before `M` on `Ê_M^ℓ`. -/
lemma fvqf_burgers_nil {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) {k : ℕ} (hk : k < M) :
    (fvf_W X k).burgers = [] := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp [fvf_W_zero, Reduced.empty]
  · exact ((fvf_J_eq_iff X M).1 hX.1).2.2 k hpos hk

/-- `‖-D_k - (H_k, C_k)‖ ≤ F_k + 1` for all `k ≤ M` on `Ê_M^ℓ`. -/
lemma fvqf_DT_norm {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) (hNF : ∀ k, Y X k ≠ .flex)
    {k : ℕ} (hk : k ≤ M) :
    ‖fvb_D X k + fvqb_T X k‖ ≤ fvf_F X k + 1 := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact (fvqb_DT_norm hNF k (fvqf_burgers_nil hX hlt)).trans (by linarith)
  · rw [fvqc_D_M_hatE hX hNF]
    obtain ⟨h1, h2⟩ := fvqf_HC_M hX
    simp only [fvqb_T, h1, h2, Nat.cast_zero, Prod.mk_add_mk, add_zero, neg_add_cancel,
      Prod.norm_def, norm_one, norm_zero]
    have : (0 : ℝ) ≤ fvf_F X k := Nat.cast_nonneg _
    simp only [max_eq_left zero_le_one]
    linarith

/-- **Dictionary.** `(H_k, C_k)(emb h b X) ≈ σ_h(D(b-1-k) - D(b-1))` up to `F_k + 1`. -/
theorem fvqf_T_emb {h : Bool} {b : ℤ} {M l : ℕ} {X : Seq}
    (hX : fvqc_emb h b X ∈ fvf_hatE M l) (hNF : ∀ k, Y X k ≠ .flex) {k : ℕ} (hk : k ≤ M) :
    ‖fvqb_T (fvqc_emb h b X) k -
        fvqc_sig h (GMS.Dint X (b - 1 - k) - GMS.Dint X (b - 1))‖ ≤
      fvf_F (fvqc_emb h b X) k + 1 := by
  have e := fvqc_D_emb h b X k
  have e2 : fvqc_sig h (GMS.Dint X (b - 1 - k) - GMS.Dint X (b - 1)) =
      -fvb_D (fvqc_emb h b X) k := by
    rw [e, ← fvqc_sig_neg, neg_sub]
  rw [e2, sub_neg_eq_add, add_comm]
  exact fvqf_DT_norm hX (fvqc_NF_emb hNF) hk

end FV
