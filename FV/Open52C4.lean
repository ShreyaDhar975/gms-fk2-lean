import FV.Open52C3

/-!
# FV §15 (`fvf_Core52`), part C4: (C-II) the path identity on the selected interval

Source: `source/finite_volume_proof_reviewed.tex` l.5340–5350 ("The exact relation to the
normalized interior path is ...").

**`fvqc_path_identity`.** For every word with no unresolved flexible order (`μ`-a.s.,
`VC.ae_NF`), every `a < b` and `t ∈ [0,2]` with `(a-1)/n ≤ t ≤ (b-1)/n`:
`Zⁿ(t) = w + √λ • σ_h(bp(r))`, where `(w, λ, κ, h) = fvqc_theta n h a b X`, `r = (κ - t)/λ`,
`bp = fvq_bp (b-a) (fvqc_emb h b X)` and `σ_h = fvqc_sig h`.
No property of the interval is needed (the identity is a reparametrization of the linearly
interpolated walk); on the selected interval the flexible orders of the interior are resolved
inside (`fvqc_bp_congr`), so the right side is a function of the interior word.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

lemma fvqc_sig_sig (h : Bool) (v : ℝ × ℝ) : fvqc_sig h (fvqc_sig h v) = v := by
  cases h <;> simp [fvqc_sig]

lemma fvqc_sig_add (h : Bool) (v w : ℝ × ℝ) : fvqc_sig h (v + w) = fvqc_sig h v + fvqc_sig h w := by
  cases h <;> simp [fvqc_sig]

lemma fvqc_sig_sub (h : Bool) (v w : ℝ × ℝ) : fvqc_sig h (v - w) = fvqc_sig h v - fvqc_sig h w := by
  cases h <;> simp [fvqc_sig]

lemma fvqc_sig_smul (h : Bool) (c : ℝ) (v : ℝ × ℝ) : fvqc_sig h (c • v) = c • fvqc_sig h v := by
  cases h <;> simp [fvqc_sig]

lemma fvqc_sig_neg (h : Bool) (v : ℝ × ℝ) : fvqc_sig h (-v) = -fvqc_sig h v := by
  cases h <;> simp [fvqc_sig]

lemma fvqc_sig_sum {ι : Type*} (h : Bool) (s : Finset ι) (f : ι → ℝ × ℝ) :
    fvqc_sig h (∑ i ∈ s, f i) = ∑ i ∈ s, fvqc_sig h (f i) := by
  cases h
  · simp only [fvqc_sig, Bool.false_eq_true, ↓reduceIte]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  · simp [fvqc_sig]

lemma fvqc_val_swap (s : Sym) : val .H s.swap = val .C s ∧ val .C s.swap = val .H s := by
  rcases s with (_ | _) | (_ | _) | _ <;> simp [val, Sym.swap, Burger.swap, Sym.hVal, Sym.cVal]

lemma fvqc_Y_emb (h : Bool) (b : ℤ) (X : Seq) (i : ℤ) :
    Y (fvqc_emb h b X) i = if h then Y X (i + b) else (Y X (i + b)).swap := by
  unfold fvqc_emb
  rw [VC.Y_shiftBy]
  cases h
  · exact Var.Y_swap X _
  · rfl

/-- The resolved increments of `Dint`. -/
lemma fvqc_Dint_sub (X : Seq) (n : ℤ) :
    GMS.Dint X n - GMS.Dint X (n - 1) = (((Y X n).hVal : ℝ), ((Y X n).cVal : ℝ)) := by
  have h1 := Sheffield.walk_sub_walk (fun k => (Y X k).hVal) n
  have h2 := Sheffield.walk_sub_walk (fun k => (Y X k).cVal) n
  simp only [GMS.Dint, GMS.dWalk, GMS.dStarWalk, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor
  · rw [← Int.cast_sub, h1]
  · rw [← Int.cast_sub, h2]

/-- `D(k)` of the embedded interior in terms of the original walk. -/
theorem fvqc_D_emb (h : Bool) (b : ℤ) (X : Seq) (k : ℕ) :
    fvb_D (fvqc_emb h b X) k = fvqc_sig h (GMS.Dint X (b - 1) - GMS.Dint X (b - 1 - k)) := by
  induction k with
  | zero => simp [fvb_D, RW, fvqc_sig]
  | succ k ih =>
    have e := fvqc_Dint_sub X (b - 1 - k)
    rw [show b - 1 - (k : ℤ) - 1 = b - 1 - ((k + 1 : ℕ) : ℤ) by push_cast; ring] at e
    have hsplit : GMS.Dint X (b - 1) - GMS.Dint X (b - 1 - ((k + 1 : ℕ) : ℤ)) =
        (GMS.Dint X (b - 1) - GMS.Dint X (b - 1 - k)) +
          (((Y X (b - 1 - k)).hVal : ℝ), ((Y X (b - 1 - k)).cVal : ℝ)) := by
      rw [← e]; abel
    rw [hsplit, fvqc_sig_add, ← ih]
    have hY := fvqc_Y_emb h b X (-1 - (k : ℤ))
    rw [show -1 - (k : ℤ) + b = b - 1 - k by ring] at hY
    simp only [fvb_D]
    rw [fvqc_RW_succ, fvqc_RW_succ _ .C, hY]
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte, fvqc_sig, Prod.swap_prod_mk, Prod.mk_add_mk,
        (fvqc_val_swap _).1, (fvqc_val_swap _).2]
      push_cast
      simp [val]
    · simp only [↓reduceIte, fvqc_sig, Prod.mk_add_mk]
      push_cast
      simp [val]

/-- Telescoping of the clamped sum. -/
lemma fvqc_clamp_sum (e : ℤ → ℝ × ℝ) (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    ∑ k ∈ Finset.range M, fvb_clamp (x - k) • (e (k + 1) - e k) = linInterp e x - e 0 := by
  have h := Sheffield.interpSum_eq_linInterp e M x (by rw [abs_of_nonneg hx0]; exact hxM)
  unfold interpSum at h
  have hz : ∑ k ∈ Finset.range M, Sheffield.clamp01 (-x - k) • (e (-(k : ℤ)) - e (-(k : ℤ) - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hc : Sheffield.clamp01 (-x - k) = 0 := by
      unfold Sheffield.clamp01
      exact max_eq_left ((min_le_left _ _).trans (by linarith))
    rw [hc, zero_smul]
  rw [hz, sub_zero] at h
  rw [← h]
  simp only [fvb_clamp, Sheffield.clamp01]
  push_cast
  abel

/-- Reflection of a linear interpolation. -/
lemma fvqc_linInterp_reflect (a : ℤ → ℝ × ℝ) (c : ℤ) (x : ℝ) :
    linInterp (fun k => a (c - k)) x = linInterp a (c - x) := by
  unfold linInterp
  by_cases hf : Int.fract x = 0
  · have hx : x = ⌊x⌋ := by have := Int.floor_add_fract x; rw [hf] at this; linarith
    have h1 : ⌊(c : ℝ) - x⌋ = c - ⌊x⌋ := by
      rw [hx, ← Int.cast_sub, Int.floor_intCast, Int.floor_intCast]
    have h2 : Int.fract ((c : ℝ) - x) = 0 := by
      rw [hx, ← Int.cast_sub, Int.fract_intCast]
    rw [hf, h1, h2]
    simp
  · have hfr : Int.fract ((c : ℝ) - x) = 1 - Int.fract x := by
      rw [sub_eq_add_neg, Int.fract_intCast_add, Int.fract_neg hf]
    have hfl : ⌊(c : ℝ) - x⌋ = c - ⌊x⌋ - 1 := by
      have e1 := Int.floor_add_fract ((c : ℝ) - x)
      have e2 := Int.floor_add_fract x
      rw [hfr] at e1
      have : ((⌊(c : ℝ) - x⌋ : ℤ) : ℝ) = ((c - ⌊x⌋ - 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [hfr, hfl, show c - ⌊x⌋ - 1 + 1 = c - ⌊x⌋ by ring]
    beta_reduce
    rw [show c - (⌊x⌋ + 1) = c - ⌊x⌋ - 1 by ring, show (1 : ℝ) - (1 - Int.fract x) = Int.fract x by ring,
      add_comm]

/-- The backwards path of the embedded interior, for `r ∈ [0,1]`. -/
theorem fvqc_bp_emb (h : Bool) (b : ℤ) (X : Seq) (M : ℕ) (hM : 1 ≤ M) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    fvqc_sig h (fvq_bp M (fvqc_emb h b X) r) =
      (Real.sqrt M)⁻¹ • (linInterp (GMS.Dint X) ((b - 1 : ℤ) - M * r) - GMS.Dint X (b - 1)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set e : ℤ → ℝ × ℝ := fun k => GMS.Dint X (b - 1 - k) with he
  have hD : ∀ k : ℕ, fvb_D (fvqc_emb h b X) k = fvqc_sig h (e 0 - e k) := by
    intro k; rw [fvqc_D_emb]; simp [he]
  simp only [fvq_bp, ContinuousMap.coe_mk]
  have hsum : ∑ k ∈ Finset.range M, fvb_clamp ((M : ℝ) * r - k) •
      (fvb_D (fvqc_emb h b X) (k + 1) - fvb_D (fvqc_emb h b X) k) =
      -fvqc_sig h (linInterp e ((M : ℝ) * r) - e 0) := by
    simp only [hD]
    rw [← fvqc_clamp_sum e M (by positivity) (by nlinarith)]
    rw [← fvqc_sig_neg, ← Finset.sum_neg_distrib, fvqc_sig_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fvqc_sig_neg, fvqc_sig_smul, ← smul_neg]
    congr 1
    push_cast
    rw [fvqc_sig_sub, fvqc_sig_sub, fvqc_sig_sub]
    abel
  rw [hsum, smul_neg, neg_neg, fvqc_sig_smul, fvqc_sig_sig]
  congr 1
  rw [he, fvqc_linInterp_reflect (GMS.Dint X) (b - 1) ((M : ℝ) * r)]
  simp

/-- **(C-II) The path identity on the selected interval.** -/
theorem fvqc_path_identity {n : ℕ} (hn : 1 ≤ n) {X : Seq} (hNF : ∀ k, Y X k ≠ .flex)
    (h : Bool) {a b : ℤ} (hab : a < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (ht1 : ((a : ℝ) - 1) / n ≤ t) (ht2 : t ≤ ((b : ℝ) - 1) / n) :
    fvf_Zn2 n X ⟨t, ht⟩ = (fvqc_theta n h a b X).1 +
      Real.sqrt (fvqc_theta n h a b X).2.1 • fvqc_sig h
        (fvq_bp (b - a).toNat (fvqc_emb h b X)
          (((fvqc_theta n h a b X).2.2.1 - t) / (fvqc_theta n h a b X).2.1)) := by
  set M := (b - a).toNat with hMdef
  have hM : 1 ≤ M := by omega
  have hMr : (M : ℝ) = (b : ℝ) - a := by
    have : ((M : ℤ) : ℝ) = ((b - a : ℤ) : ℝ) := by rw [hMdef]; congr 1; omega
    push_cast at this; exact this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [fvqc_theta]
  set r := (((b : ℝ) - 1) / n - t) / (((b : ℝ) - a) / n) with hr
  have hlam : ((b : ℝ) - a) / n = M / n := by rw [hMr]
  have hr' : (M : ℝ) * r = (b - 1) - n * t := by
    rw [hr, hlam]; field_simp
  have hr0 : 0 ≤ r := by
    have : 0 ≤ (b - 1) - n * t := by
      have := (le_div_iff₀ hn0).1 ht2; linarith
    have := hr'.symm ▸ this
    exact nonneg_of_mul_nonneg_right (by linarith) hM0
  have hr1 : r ≤ 1 := by
    have h1 : (b - 1) - n * t ≤ M := by
      have := (div_le_iff₀ hn0).1 ht1; rw [hMr]; linarith
    rw [← hr'] at h1
    by_contra hc; push Not at hc; nlinarith
  rw [fvqc_bp_emb h b X M hM hr0 hr1, hr']
  -- left side
  have hL : fvf_Zn2 n X ⟨t, ht⟩ = (Real.sqrt n)⁻¹ • linInterp (GMS.Dint X) (n * t) := by
    simp only [fvf_Zn2, ContinuousMap.comp_apply]
    rw [GMS.ZnPath_apply n hn X hNF 2]
    rfl
  rw [hL, show ((b - 1 : ℤ) : ℝ) - ((b : ℝ) - 1 - n * t) = n * t by push_cast; ring, hlam,
    Real.sqrt_div' _ hn0.le, smul_smul]
  have hs : Real.sqrt M / Real.sqrt n * (Real.sqrt M)⁻¹ = (Real.sqrt n)⁻¹ := by
    have : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM0).ne'
    field_simp
  rw [hs, smul_sub]
  abel

end FV
