import FV.CompletionUpperW
import FV.CompletionUpperA
import FV.CompletionUpperL

/-!
# FV result 30: the shells of `S` (eq. `upper-shell`, l.3062-3114)

Objects (for fixed `n`, `l`, initial word `x`, with `π = fvd_R_pi a H`):
* `h_π, c_π, f_π`: the typed / flexible order counts of the word observed at `π`;
* `S = 1 + (h_π + |c_π − l|)/L`;
* `D_0 = {π < J, π < n, X_{-|x|}⋯X_{-1} = x, f_π ≤ (C_F+1)n^ν}` (the few-flexible-orders event
  at `π`, l.3005-3012);
* `T_k = D_0 ∩ {⌊S⌋ = k}`.

`fve_U_T_sub_corner`: on `T_k` the fresh word after `x` lies in the GSII window event
`E_{n',k',r}^{h',c'}` with `n' = T + r²`, `k' = r² + w₀` (l.3090-3101), and `fve_U_shell` is
eq. `upper-shell` (with Potter's bounds, l.3116-3124).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-! ## Objects -/

/-- `π` for `E_n^l`. -/
abbrev fve_U_pi (ξ ε₁ : ℝ) (n : ℕ) (X : Seq) : ℕ := fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X

/-- `h_π`. -/
def fve_U_hp (ξ ε₁ : ℝ) (n : ℕ) (X : Seq) : ℕ := (fvd_R_obs X (fve_U_pi ξ ε₁ n X)).count (.ord .H)
/-- `c_π`. -/
def fve_U_cp (ξ ε₁ : ℝ) (n : ℕ) (X : Seq) : ℕ := (fvd_R_obs X (fve_U_pi ξ ε₁ n X)).count (.ord .C)
/-- `f_π`. -/
def fve_U_fp (ξ ε₁ : ℝ) (n : ℕ) (X : Seq) : ℕ := (fvd_R_obs X (fve_U_pi ξ ε₁ n X)).count .flex

/-- `S = 1 + (h_π + |c_π − l|)/L`. -/
def fve_U_Sv (ξ ε₁ : ℝ) (n l : ℕ) (X : Seq) : ℝ :=
  1 + ((fve_U_hp ξ ε₁ n X : ℝ) + |(fve_U_cp ξ ε₁ n X : ℝ) - l|) / fve_L ξ n

/-- `D_0`. -/
def fve_U_D0 (ν ξ ε₁ CF : ℝ) (n : ℕ) (x : List Sym) : Set Seq :=
  {X | fve_U_pi ξ ε₁ n X < Jtime X ∧ fve_U_pi ξ ε₁ n X < n ∧ X ∈ fve_S x ∧
    (fve_U_fp ξ ε₁ n X : ℝ) ≤ (CF + 1) * (n : ℝ) ^ ν}

/-- The shell `T_k = D_0 ∩ {⌊S⌋ = k}`. -/
def fve_U_T (ν ξ ε₁ CF : ℝ) (n l : ℕ) (x : List Sym) (k : ℕ) : Set Seq :=
  {X | X ∈ fve_U_D0 ν ξ ε₁ CF n x ∧ ⌊fve_U_Sv ξ ε₁ n l X⌋₊ = k}

/-! ## Determination by the word at `π` -/

lemma fve_U_a_gt {ξ ε₁ : ℝ} {n : ℕ} {x : List Sym}
    (hx : (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁) : x.length < fve_a ξ ε₁ n := by
  have := Nat.le_ceil ((n : ℝ) - ((fve_L ξ n : ℝ) ^ 2) / ε₁)
  have : (x.length : ℝ) < fve_a ξ ε₁ n := lt_of_lt_of_le hx this
  exact_mod_cast this

lemma fve_U_pi_ge {ξ ε₁ : ℝ} {n : ℕ} {X : Seq} (h : fve_U_pi ξ ε₁ n X < Jtime X) :
    fve_a ξ ε₁ n ≤ fve_U_pi ξ ε₁ n X := (fvd_R_pi_spec h).1.1

/-- Membership in `T_k` transfers to any `X'` with the same word at `π`. -/
lemma fve_U_T_transfer {ν ξ ε₁ CF : ℝ} {n l : ℕ} {x : List Sym} {k : ℕ}
    (hx : (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁) {X X' : Seq}
    (hX : X ∈ fve_U_T ν ξ ε₁ CF n l x k) (hX' : fve_U_pi ξ ε₁ n X' < Jtime X')
    (hseg : segment X' (-(fve_U_pi ξ ε₁ n X' : ℤ)) (-1) =
      segment X (-(fve_U_pi ξ ε₁ n X : ℤ)) (-1)) : X' ∈ fve_U_T ν ξ ε₁ CF n l x k := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hX
  have hpe : fve_U_pi ξ ε₁ n X' = fve_U_pi ξ ε₁ n X := by
    rw [← fvd_R_segment_length X' (fve_U_pi ξ ε₁ n X'), hseg, fvd_R_segment_length]
  have hobs : fvd_R_obs X' (fve_U_pi ξ ε₁ n X') = fvd_R_obs X (fve_U_pi ξ ε₁ n X) := by
    simp only [fvd_R_obs, window, hseg]
  have hagree : ∀ i ∈ Finset.Icc (-(fve_U_pi ξ ε₁ n X : ℤ)) (-1), X i = X' i := by
    have := (fvd_R_segment_eq_iff (X := X) (X' := X') (fve_U_pi ξ ε₁ n X)).1 (by rw [← hseg, hpe])
    intro i hi; exact (this i hi)
  have hxa := fve_U_a_gt hx
  have hxp := fve_U_pi_ge h1
  refine ⟨⟨hX', by rw [hpe]; exact h2, ?_, ?_⟩, ?_⟩
  · have : segment X' (-(x.length : ℤ)) (-1) = segment X (-(x.length : ℤ)) (-1) :=
      (fvd_R_segment_eq_iff _).2 fun i hi => (hagree i (by
        simp only [Finset.mem_Icc] at hi ⊢; omega)).symm
    show segment X' (-(x.length : ℤ)) (-1) = x
    rw [this]; exact h3
  · simp only [fve_U_fp, hobs]; exact h4
  · simp only [fve_U_Sv, fve_U_hp, fve_U_cp, hobs]; exact h5

lemma fve_U_T_detPi {ν ξ ε₁ CF : ℝ} {n l : ℕ} {x : List Sym} (k : ℕ)
    (hx : (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁) :
    fve_U_DetPi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) (fve_U_T ν ξ ε₁ CF n l x k) :=
  ⟨fun X h => h.1.1, fun X hX X' hX' hseg => fve_U_T_transfer hx hX hX' hseg⟩

/-! ## The shell inclusion -/

/-- The window parameters of the shell `k`: tolerance `r`, wide time `w₀`, cutoff `F`. -/
def fve_U_r (ε₀ : ℝ) (L k : ℕ) : ℕ := ⌈((k : ℝ) + 1 / ε₀ + 1) * L⌉₊
def fve_U_w0 (ε₁ : ℝ) (L : ℕ) : ℕ := ⌈((L : ℝ) ^ 2) / ε₁⌉₊
def fve_U_F (CF ν : ℝ) (n : ℕ) : ℕ := ⌈CF * (n : ℝ) ^ ν⌉₊

set_option maxHeartbeats 800000 in
/-- **The shell inclusion** (l.3068-3101). -/
theorem fve_U_T_sub_corner {ν ξ ε₀ ε₁ CF : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hCF : 0 ≤ CF) {n l k : ℕ}
    {x : List Sym} (hx : (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁)
    (hxb : (reduce x).burgers = []) (hfx : (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν)
    (hlL : (l : ℝ) ≤ fve_L ξ n / ε₀)
    (hLν : (CF + 1) * (n : ℝ) ^ ν + fve_U_F CF ν n ≤ fve_L ξ n) (hL1 : 1 ≤ fve_L ξ n)
    {X : Seq} (hX : X ∈ fve_U_T ν ξ ε₁ CF n l x k) :
    shiftBy (-(x.length : ℤ)) X ∈ cornerE (n - x.length + fve_U_r ε₀ (fve_L ξ n) k ^ 2)
      (fve_U_r ε₀ (fve_L ξ n) k ^ 2 + fve_U_w0 ε₁ (fve_L ξ n)) (fve_U_r ε₀ (fve_L ξ n) k)
      (fve_h x + fve_U_F CF ν n) (fve_c x + fve_U_F CF ν n) := by
  obtain ⟨⟨hJ, hn, hSx, hf⟩, hk⟩ := hX
  set L := fve_L ξ n with hLdef
  set N := x.length with hN
  set j := fve_U_pi ξ ε₁ n X with hj
  set r := fve_U_r ε₀ L k with hr
  set F := fve_U_F CF ν n with hF
  have hNa := fve_U_a_gt hx
  have haj := fve_U_pi_ge hJ
  have hNj : N ≤ j := by omega
  have hZ : (window X (-(j : ℤ)) (-1)).burgers = [] := fvd_R_J_lt hJ
  have hRx : window X (-(N : ℤ)) (-1) = reduce x := by
    simp only [window]; rw [show segment X (-(N : ℤ)) (-1) = x from hSx]
  have hR : (window X (-(N : ℤ)) (-1)).burgers = [] := by rw [hRx]; exact hxb
  obtain ⟨cH1, cH2, cH3, cH4, cH5⟩ := fve_U_split_counts hNj hZ hR .H
  obtain ⟨cC1, cC2, cC3, -, -⟩ := fve_U_split_counts hNj hZ hR .C
  have hV := fvd_R_window_shift X hNj
  rw [hV] at cH1 cH2 cH3 cH4 cC1 cC2 cC3
  rw [hRx] at cH1 cH2 cH5 cC1 cC2
  -- the shell condition
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hnu0 : (0 : ℝ) ≤ (n : ℝ) ^ ν := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hS : ((fve_U_hp ξ ε₁ n X : ℝ) + |(fve_U_cp ξ ε₁ n X : ℝ) - l|) < k * L := by
    have h1 := Nat.lt_floor_add_one (fve_U_Sv ξ ε₁ n l X)
    rw [hk] at h1
    simp only [fve_U_Sv, ← hLdef] at h1
    have : ((fve_U_hp ξ ε₁ n X : ℝ) + |(fve_U_cp ξ ε₁ n X : ℝ) - l|) / L < k := by linarith
    rwa [div_lt_iff₀ hLpos] at this
  have hhp : (fve_U_hp ξ ε₁ n X : ℝ) < k * L := by
    have := abs_nonneg ((fve_U_cp ξ ε₁ n X : ℝ) - l); linarith
  have hcp : (fve_U_cp ξ ε₁ n X : ℝ) < l + k * L := by
    have := le_abs_self ((fve_U_cp ξ ε₁ n X : ℝ) - l)
    have := Nat.cast_nonneg (α := ℝ) (fve_U_hp ξ ε₁ n X); linarith
  have hfF : (fve_f x : ℝ) ≤ F := le_trans hfx (Nat.le_ceil _)
  have hCFn : 0 ≤ (CF + 1) * (n : ℝ) ^ ν := mul_nonneg (by linarith) hnu0
  have hFL : (F : ℝ) ≤ L := by linarith
  have hfpL : (fve_U_fp ξ ε₁ n X : ℝ) ≤ L := by linarith
  have hrr : ((k : ℝ) + 1 / ε₀ + 1) * L ≤ r := Nat.le_ceil _
  have hlL' : (l : ℝ) ≤ 1 / ε₀ * L := by rw [div_mul_eq_mul_div, one_mul]; exact hlL
  have hεL : 0 ≤ 1 / ε₀ * (L : ℝ) := mul_nonneg (one_div_pos.2 hε₀).le hL0
  have hr1 : (k : ℝ) * L + L ≤ r := by linarith
  have hr2 : (l : ℝ) + k * L + L ≤ r := by linarith
  -- the counts, as reals
  set Vb := (window (shiftBy (-(N : ℤ)) X) (-((j - N : ℕ) : ℤ)) (-1)) with hVb
  have e_hp : (fve_U_hp ξ ε₁ n X) = (window X (-(j : ℤ)) (-1)).orders.count (.ord .H) := rfl
  have e_cp : (fve_U_cp ξ ε₁ n X) = (window X (-(j : ℤ)) (-1)).orders.count (.ord .C) := rfl
  have e_fp : (fve_U_fp ξ ε₁ n X) = (window X (-(j : ℤ)) (-1)).orders.count .flex := rfl
  have e_h : fve_h x = (reduce x).orders.count (.ord .H) := rfl
  have e_c : fve_c x = (reduce x).orders.count (.ord .C) := rfl
  have e_f : fve_f x = (reduce x).orders.count .flex := rfl
  -- the time window
  have hw0 : ((L : ℝ) ^ 2) / ε₁ ≤ fve_U_w0 ε₁ L := Nat.le_ceil _
  have ha : (n : ℝ) - ((L : ℝ) ^ 2) / ε₁ ≤ fve_a ξ ε₁ n := Nat.le_ceil _
  have hjw : n ≤ j + fve_U_w0 ε₁ L := by
    have : (n : ℝ) ≤ j + fve_U_w0 ε₁ L := by
      have : (fve_a ξ ε₁ n : ℝ) ≤ j := by exact_mod_cast haj
      linarith
    exact_mod_cast this
  refine ⟨j - N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · -- `h' − r ≤ N_H`
    show fve_h x + F - r ≤ Vb.burgers.count .H
    have : ((fve_h x : ℕ) : ℝ) + F ≤ Vb.burgers.count .H + r := by
      have h2 : ((reduce x).orders.count (.ord .H) : ℝ) ≤ Vb.burgers.count .H +
          (window X (-(j : ℤ)) (-1)).orders.count (.ord .H) := by exact_mod_cast cH2
      rw [e_h]; rw [← e_hp] at h2
      linarith
    have : fve_h x + F ≤ Vb.burgers.count .H + r := by exact_mod_cast this
    omega
  · show Vb.burgers.count .H ≤ fve_h x + F
    have : (Vb.burgers.count .H : ℝ) ≤ fve_h x + F := by
      have h1 : (Vb.burgers.count .H : ℝ) ≤ (reduce x).orders.count (.ord .H) +
          (reduce x).orders.count .flex := by exact_mod_cast cH1
      rw [e_h]; rw [← e_f] at h1; linarith
    exact_mod_cast this
  · show fve_c x + F - r ≤ Vb.burgers.count .C
    have : ((fve_c x : ℕ) : ℝ) + F ≤ Vb.burgers.count .C + r := by
      have h2 : ((reduce x).orders.count (.ord .C) : ℝ) ≤ Vb.burgers.count .C +
          (window X (-(j : ℤ)) (-1)).orders.count (.ord .C) := by exact_mod_cast cC2
      rw [e_c]; rw [← e_cp] at h2
      linarith
    have : fve_c x + F ≤ Vb.burgers.count .C + r := by exact_mod_cast this
    omega
  · show Vb.burgers.count .C ≤ fve_c x + F
    have : (Vb.burgers.count .C : ℝ) ≤ fve_c x + F := by
      have h1 : (Vb.burgers.count .C : ℝ) ≤ (reduce x).orders.count (.ord .C) +
          (reduce x).orders.count .flex := by exact_mod_cast cC1
      rw [e_c]; rw [← e_f] at h1; linarith
    exact_mod_cast this
  · show Vb.orders.count (.ord .H) + Vb.orders.count .flex ≤ r
    have : (Vb.orders.count (.ord .H) : ℝ) + Vb.orders.count .flex ≤ r := by
      have h3 : (Vb.orders.count (.ord .H) : ℝ) ≤ fve_U_hp ξ ε₁ n X := by
        rw [e_hp]; exact_mod_cast cH3
      have h4 : (Vb.orders.count .flex : ℝ) ≤ fve_U_fp ξ ε₁ n X := by
        rw [e_fp]; exact_mod_cast cH4
      linarith
    exact_mod_cast this
  · show Vb.orders.count (.ord .C) + Vb.orders.count .flex ≤ r
    have : (Vb.orders.count (.ord .C) : ℝ) + Vb.orders.count .flex ≤ r := by
      have h3 : (Vb.orders.count (.ord .C) : ℝ) ≤ fve_U_cp ξ ε₁ n X := by
        rw [e_cp]; exact_mod_cast cC3
      have h4 : (Vb.orders.count .flex : ℝ) ≤ fve_U_fp ξ ε₁ n X := by
        rw [e_fp]; exact_mod_cast cH4
      linarith
    exact_mod_cast this

end FV
