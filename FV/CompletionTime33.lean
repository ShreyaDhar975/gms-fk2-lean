import FV.CompletionTime33Blocks

/-!
# FV chunk D2, result 33: Lemma `lc-fast` (l.3416)

`fve_lc_fast`: as in Proposition `lc-time-max`, if moreover `M = h(x) ∨ c(x) ≥ √Δ`, then
`P[E_n^l | x] ≤ C Λ_n(√Δ) e^{−cM²/Δ} + C n^{−A}`.

Route (as in the paper, with blocks of geometric ratio `4` instead of `2`): remaining times
`r_j = ⌊Δ/4^j⌋`, `j ≤ K` (`K` maximal with `Δ/4^K ≥ 2n^{ρ₁}`), block `j+1` between remaining
times `r_j` and `r_{j+1}`, thresholds `a_{j+1} = (M/8)(2/3)^{j+1}`, final block of length
`r_K ≤ 8 n^{ρ₁}` with threshold `M/4`. Completion consumes `≥ M − l ≥ M/2` initial typed orders,
hence (subadditivity of burger counts) some block exceeds its threshold. Block `j+1`:
short-record estimate `exp(−c (M²/Δ) (16/9)^{j+1})` times Proposition `lc-time-max` (exponent
`ρ₀`) at its endpoint, `Λ_n(√r_{j+1}) ≤ C 4^{(2+μ)(j+1)} Λ_n(√Δ)` (Potter), summed by
`fve_T_block_sum`. The final block and the flexible-order exception are `O(n^{−A})`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fve_T_geom23 (K : ℕ) : ∑ j ∈ Finset.range K, ((2 : ℝ) / 3) ^ (j + 1) ≤ 2 := by
  have e : ∑ j ∈ Finset.range K, ((2 : ℝ) / 3) ^ (j + 1) =
      2 / 3 * ∑ j ∈ Finset.range K, ((2 : ℝ) / 3) ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, geom_sum_eq (by norm_num) K]
  have : (0 : ℝ) ≤ (2 / 3) ^ K := by positivity
  have e2 : ((2 / 3 : ℝ) ^ K - 1) / (2 / 3 - 1) = 3 - 3 * (2 / 3) ^ K := by field_simp; ring
  rw [e2]; linarith

/-- Some block exceeds its threshold. -/
lemma fve_T_fast_cover (X : Seq) (b : Burger) (N n l M : ℕ) (u : ℕ → ℕ) (hu0 : u 0 = N)
    (hu : ∀ j, u j ≤ u (j + 1)) (K : ℕ) (huK : u K ≤ n) (α : ℕ → ℝ)
    (hαsum : ∑ j ∈ Finset.range K, α j ≤ (M : ℝ) / 4)
    (hcons : (M : ℝ) ≤ cB (reduce (Sheffield.segment X (-(n : ℤ)) (-(N : ℤ) - 1))) b + l)
    (hl : (l : ℝ) ≤ M / 2) :
    (M : ℝ) / 4 ≤ cB (window X (-(n : ℤ)) (-(u K : ℤ) - 1)) b ∨
      ∃ j ∈ Finset.range K, α j ≤ cB (window X (-(u (j + 1) : ℤ)) (-(u j : ℤ) - 1)) b := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hNK : N ≤ u K := by
    have : ∀ j, N ≤ u j := by
      intro j; induction j with
      | zero => omega
      | succ j ih => exact ih.trans (hu j)
    exact this K
  have hs := Sheffield.Proved.segment_append X (-(n : ℤ)) (-(u K : ℤ) - 1) (-(N : ℤ) - 1)
    (by omega) (by omega)
  rw [show -(u K : ℤ) - 1 + 1 = -(u K : ℤ) by ring] at hs
  have h3 := fve_T_cB_append (Sheffield.segment X (-(n : ℤ)) (-(u K : ℤ) - 1))
    (Sheffield.segment X (-(u K : ℤ)) (-(N : ℤ) - 1)) b
  rw [← hs] at h3
  have h4 := fve_T_blocks_cB X b N u hu0 hu K
  have h5 : (cB (reduce (Sheffield.segment X (-(n : ℤ)) (-(N : ℤ) - 1))) b : ℝ) ≤
      cB (window X (-(n : ℤ)) (-(u K : ℤ) - 1)) b +
        ∑ j ∈ Finset.range K, (cB (window X (-(u (j + 1) : ℤ)) (-(u j : ℤ) - 1)) b : ℝ) := by
    have : cB (reduce (Sheffield.segment X (-(n : ℤ)) (-(N : ℤ) - 1))) b ≤
        cB (window X (-(n : ℤ)) (-(u K : ℤ) - 1)) b +
          ∑ j ∈ Finset.range K, cB (window X (-(u (j + 1) : ℤ)) (-(u j : ℤ) - 1)) b := by
      unfold window at *; omega
    exact_mod_cast this
  have h6 : ∑ j ∈ Finset.range K, (cB (window X (-(u (j + 1) : ℤ)) (-(u j : ℤ) - 1)) b : ℝ) ≤
      ∑ j ∈ Finset.range K, α j := Finset.sum_le_sum fun j hj => (h2 j hj).le
  linarith

/-- One block term: tower property + `lc-time-max` + independence. -/
lemma fve_T_term {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₁ ρ₀ CF C32 α w : ℝ}
    {n l N r A B : ℕ} {x : List Sym} {b : Burger}
    (H32 : ∀ z : List Sym, z.length ≤ n → (n : ℝ) ^ ρ₀ ≤ ((n - z.length : ℕ) : ℝ) →
      (reduce z).burgers = [] → (fve_f z : ℝ) ≤ (CF + 1) * (n : ℝ) ^ ν →
      (mu p (fve_E ξ ε₁ n l ∩ fve_S z)).toReal ≤
        C32 * fve_Lam p ψ₀ ξ n (n - z.length) * (mu p (fve_S z)).toReal)
    (hC32 : 0 < C32) (hΛ0 : 0 ≤ fve_Lam p ψ₀ ξ n r) (hN : x.length = N)
    (hxf : (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν) (hr1 : 1 ≤ r) (hBr : B = n - r) (hrn : N + r ≤ n)
    (hρr : (n : ℝ) ^ ρ₀ ≤ r) (hNA : N ≤ A) (hAB : A ≤ B)
    (hw : (mu p {X | α ≤ cB (window X (-(B : ℤ)) (-(A : ℤ) - 1)) b}).toReal ≤ w) :
    (mu p ((fve_E ξ ε₁ n l ∩ (fve_T_badF ν n N)ᶜ) ∩
      (fve_S x ∩ {X | α ≤ cB (window X (-(B : ℤ)) (-(A : ℤ) - 1)) b}))).toReal ≤
      C32 * fve_Lam p ψ₀ ξ n r * w * (mu p (fve_S x)).toReal := by
  set Bj := {X : Seq | α ≤ cB (window X (-(B : ℤ)) (-(A : ℤ) - 1)) b}
  have hdB : DepOn (Finset.Icc (-(B : ℤ)) (-(A : ℤ) - 1)) Bj :=
    GMS.depOn_window (fun r => α ≤ (cB r b : ℝ))
  have hdx : DepOn (Finset.Icc (-(x.length : ℤ)) (-1)) (fve_S x) := fve_T_depOn_S x
  have hdep : DepOn (Finset.Icc (-(B : ℤ)) (-1)) (fve_S x ∩ Bj) := by
    refine fve_T_depOn_inter (fve_T_depOn_mono ?_ hdx) (fve_T_depOn_mono ?_ hdB)
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hβ : 0 ≤ C32 * fve_Lam p ψ₀ ξ n r := mul_nonneg hC32.le hΛ0
  have h1 := fve_T_hist_bound p hdep (fve_E ξ ε₁ n l ∩ (fve_T_badF ν n N)ᶜ) hβ
    (fun z hz1 hz2 => fve_T_hist_step33 H32 hC32 hΛ0 hN hxf hr1 hrn hρr z (by omega)
      (fun X hX => (hz2 hX).1))
  have hdisj : Disjoint (Finset.Icc (-(x.length : ℤ)) (-1))
      (Finset.Icc (-(B : ℤ)) (-(A : ℤ) - 1)) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'; omega
  rw [fve_T_indep_real p hdisj hdx hdB] at h1
  have hS : 0 ≤ (mu p (fve_S x)).toReal := ENNReal.toReal_nonneg
  calc _ ≤ C32 * fve_Lam p ψ₀ ξ n r * ((mu p (fve_S x)).toReal * (mu p Bj).toReal) := h1
    _ ≤ C32 * fve_Lam p ψ₀ ξ n r * ((mu p (fve_S x)).toReal * w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hS) hβ
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **Lemma `lc-fast`** (result 33). -/
theorem fve_lc_fast (hP : fve_Prem) {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₀ ε₁ : ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν) (h30 : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁) :
    fve_Stmt33 p ψ₀ ν ξ ε₀ ε₁ := by
  have hpar' := hpar
  obtain ⟨hp0, hp1, hμν, hν2, hξν, hξ1, hε₀, hε₁⟩ := hpar'
  obtain ⟨hμ0, hμ1⟩ := fve_T_mu_bounds hp0
  have hξ0 : 0 < ξ := by linarith
  intro ρ hξρ hρ1 A hA CF hCF
  set μ := GMS.coneMu p with hμdef
  set ρ1 := (ξ + ρ) / 2 with hρ1def
  set ρ0 := (ξ + ρ1) / 2 with hρ0def
  have hρ1ρ : ρ1 < ρ := by linarith
  have hρ0ρ1 : ρ0 < ρ1 := by linarith
  obtain ⟨C32, hC32, n32, H32⟩ := fve_lc_time_max hP hpar hψ hPot0 hPot2 hF h30 ρ0
    (by linarith) (by linarith) (CF + 1) (by linarith)
  obtain ⟨h2pos, -⟩ := fve_T_psi2_sv hP hpar hψ
  obtain ⟨CLm, hCLm, tLm, htLm, HLm⟩ := fve_T_lam_cmp hψ.1 hPot0 hμ0 h2pos ξ
  set aP := 2 + μ with haPdef
  have haP : 0 < aP := by linarith
  obtain ⟨aR, haR, hrec⟩ := fve_T_short_record hP hp0 hp1
  set Q := (4 : ℝ) ^ aP with hQdef
  have hQ : 1 ≤ Q := Real.one_le_rpow (by norm_num) haP.le
  obtain ⟨Cs, hCs, Hs⟩ := fve_T_block_sum hQ (show 0 < aR / 256 by positivity)
  obtain ⟨CFA, hCFA⟩ := hF A
  obtain ⟨ne, hne⟩ := fve_T_exp_pow (show 0 < aR / 128 by positivity) (sub_pos.2 hρ1ρ) A
  obtain ⟨m1, hm1⟩ := fve_T_ev_pow hρ1ρ 2
  obtain ⟨m2, hm2⟩ := fve_T_ev_pow_ge (show 0 < ρ1 by linarith) ((tLm : ℝ) + 2)
  obtain ⟨m3, hm3⟩ := fve_T_ev_pow (show ξ / 2 < ρ / 2 by linarith) (2 / ε₀)
  set Cmain := C32 * CLm * (2 : ℝ) ^ aP * Cs with hCmain
  have hCmain0 : 0 ≤ Cmain := by positivity
  refine ⟨max Cmain (max CFA 0 + 1) + 1, aR / 512, by positivity, by positivity,
    max (max (max m1 m2) (max m3 ne)) (max n32 1), fun n hn l hl x hxn hΔ hxb hxf hMΔ => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn32 : n32 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnA : max (max m1 m2) (max m3 ne) ≤ n := le_trans (le_max_left _ _) hn
  have e1 := hm1 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnA))
  have e2 := hm2 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnA))
  have e3 := hm3 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnA))
  have e4 := hne n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnA))
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set N := x.length with hNdef
  set Δ := n - N with hΔdef
  set M := max (fve_h x) (fve_c x) with hMdef
  set T := (n : ℝ) ^ ρ1 with hTdef
  have hT2 : (tLm : ℝ) + 2 ≤ T := e2
  have hT1 : (1 : ℝ) ≤ T := by have : (0 : ℝ) ≤ tLm := Nat.cast_nonneg _; linarith
  have hΔT : 2 * T ≤ Δ := by have : 2 * T ≤ (n : ℝ) ^ ρ := e1; linarith
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  have hΔn : Δ ≤ n := Nat.sub_le n N
  -- the type `b` realizing `M`
  set b : Burger := if fve_c x ≤ fve_h x then .H else .C with hbdef
  have hb : cO (reduce x) b = M := by
    rw [hbdef, hMdef]
    split_ifs with h
    · rw [max_eq_left h]; rfl
    · rw [max_eq_right (by omega)]; rfl
  have hM1 : (1 : ℝ) ≤ M := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by linarith
    by_contra h; push Not at h
    have : (M : ℝ) ^ 2 < 1 := by
      have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      nlinarith
    linarith
  have hM1' : 1 ≤ M := by exact_mod_cast hM1
  -- `l ≤ M/2`
  have hlM : (l : ℝ) ≤ M / 2 := by
    have h1 : (l : ℝ) ≤ (fve_L ξ n : ℝ) / ε₀ := hl.2
    have h2 := fve_T_L_le ξ n
    have h3 : 2 / ε₀ * (n : ℝ) ^ (ξ / 2) ≤ (n : ℝ) ^ (ρ / 2) := e3
    have h4 : (n : ℝ) ^ (ρ / 2) ≤ M := by
      rw [fve_T_rpow_half hn0.le]
      calc √((n : ℝ) ^ ρ) ≤ √((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (hΔ.trans hMΔ)
        _ = M := Real.sqrt_sq (Nat.cast_nonneg _)
    have h5 : (fve_L ξ n : ℝ) / ε₀ ≤ (n : ℝ) ^ (ξ / 2) / ε₀ := div_le_div_of_nonneg_right h2 hε₀.le
    have h6 : (n : ℝ) ^ (ξ / 2) / ε₀ = (2 / ε₀ * (n : ℝ) ^ (ξ / 2)) / 2 := by field_simp
    linarith
  -- the blocks
  have hex : ∃ k : ℕ, (Δ : ℝ) / 4 ^ k < 2 * T := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((Δ : ℝ) / (2 * T)) (show (1 : ℝ) < 4 by norm_num)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  set K := Nat.find hex - 1 with hKdef
  have hk1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have h00 : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h00, pow_zero, div_one] at this
    linarith
  have hKspec : (Δ : ℝ) / 4 ^ (K + 1) < 2 * T := by
    have := Nat.find_spec hex; rwa [show K + 1 = Nat.find hex by omega]
  have hKmin : ∀ j ≤ K, 2 * T ≤ (Δ : ℝ) / 4 ^ j := fun j hj =>
    not_lt.1 (Nat.find_min hex (by omega))
  set r : ℕ → ℕ := fun j => ⌊(Δ : ℝ) / 4 ^ j⌋₊ with hrdef
  set u : ℕ → ℕ := fun j => n - r j with hudef
  have hr0 : r 0 = Δ := by simp [hrdef]
  have hr_anti : ∀ j, r (j + 1) ≤ r j := fun j => Nat.floor_mono
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)))
  have hr_le : ∀ j, r j ≤ Δ := by
    intro j; induction j with
    | zero => rw [hr0]
    | succ j ih => exact (hr_anti j).trans ih
  have hr_low : ∀ j ≤ K, (Δ : ℝ) / 4 ^ j / 2 ≤ r j := fun j hj =>
    fve_T_floor_half (by linarith [hKmin j hj])
  have hr_T : ∀ j ≤ K, T ≤ r j := fun j hj => by linarith [hr_low j hj, hKmin j hj]
  have hu0 : u 0 = N := by simp only [hudef, hr0, hΔdef]; omega
  have hu : ∀ j, u j ≤ u (j + 1) := fun j => by simp only [hudef]; have := hr_anti j; omega
  have huK : u K ≤ n := Nat.sub_le _ _
  have hNu : ∀ j, N ≤ u j := fun j => by simp only [hudef]; have := hr_le j; omega
  set α : ℕ → ℝ := fun j => (M : ℝ) / 8 * (2 / 3) ^ (j + 1) with hαdef
  have hαsum : ∑ j ∈ Finset.range K, α j ≤ (M : ℝ) / 4 := by
    have := fve_T_geom23 K
    simp only [hαdef, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ M / 8 := by positivity
    nlinarith
  set E := fve_E ξ ε₁ n l with hEdef
  set G := (fve_T_badF ν n N)ᶜ with hGdef
  set F := {X : Seq | (M : ℝ) / 4 ≤ cB (window X (-(n : ℤ)) (-(u K : ℤ) - 1)) b} with hFdef
  set Bj : ℕ → Set Seq := fun j =>
    {X : Seq | α j ≤ cB (window X (-(u (j + 1) : ℤ)) (-(u j : ℤ) - 1)) b} with hBjdef
  have hcover : E ∩ fve_S x ⊆ ((Gᶜ ∩ fve_S x) ∪ (F ∩ fve_S x)) ∪
      ⋃ j ∈ Finset.range K, ((E ∩ G) ∩ (fve_S x ∩ Bj j)) := by
    rintro X ⟨hXE, hXx⟩
    by_cases hXG : X ∈ G
    · have hcons := fve_T_consume (x := x) rfl hxn hXE hXx b
      rw [hb] at hcons
      have hcons' : (M : ℝ) ≤ cB (reduce (Sheffield.segment X (-(n : ℤ)) (-(N : ℤ) - 1))) b + l := by
        exact_mod_cast hcons
      rcases fve_T_fast_cover X b N n l M u hu0 hu K huK α hαsum hcons' hlM with h | ⟨j, hj, h⟩
      · exact Or.inl (Or.inr ⟨h, hXx⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hj, ⟨hXE, hXG⟩, hXx, h⟩)
    · exact Or.inl (Or.inl ⟨hXG, hXx⟩)
  set μS := (mu p (fve_S x)).toReal with hμSdef
  have hμS : 0 ≤ μS := ENNReal.toReal_nonneg
  have hnA' : (0 : ℝ) ≤ (n : ℝ) ^ (-A) := by positivity
  -- flexible-order exception
  have hbad : (mu p (Gᶜ ∩ fve_S x)).toReal ≤ max CFA 0 * (n : ℝ) ^ (-A) * μS := by
    rw [hGdef, compl_compl]
    have hdisj : Disjoint (Finset.Icc (-((N + n : ℕ) : ℤ)) (-(N : ℤ) - 1))
        (Finset.Icc (-(x.length : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro k hk hk'
      simp only [Finset.mem_Icc] at hk hk'; omega
    rw [fve_T_indep_real p hdisj (fve_T_badF_depOn ν n N) (fve_T_depOn_S x), fve_T_badF_measure]
    have h2 : CFA * (n : ℝ) ^ (-A) ≤ max CFA 0 * (n : ℝ) ^ (-A) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnA'
    exact mul_le_mul_of_nonneg_right ((hCFA n hn1).trans h2) hμS
  -- the final block
  have hfin : (mu p (F ∩ fve_S x)).toReal ≤ (n : ℝ) ^ (-A) * μS := by
    have hdF : DepOn (Finset.Icc (-(n : ℤ)) (-(u K : ℤ) - 1)) F :=
      GMS.depOn_window (fun r => (M : ℝ) / 4 ≤ (cB r b : ℝ))
    have hdisj : Disjoint (Finset.Icc (-(n : ℤ)) (-(u K : ℤ) - 1))
        (Finset.Icc (-(x.length : ℤ)) (-1)) := by
      have := hNu K
      rw [Finset.disjoint_left]; intro k hk hk'
      simp only [Finset.mem_Icc] at hk hk'; omega
    rw [fve_T_indep_real p hdisj hdF (fve_T_depOn_S x)]
    refine mul_le_mul_of_nonneg_right ?_ hμS
    set m := ⌈(M : ℝ) / 4⌉₊ with hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    have hsub : F ⊆ {X | m ≤ cB (window X (-(n : ℤ)) (-(u K : ℤ) - 1)) b} :=
      fun X hX => Nat.ceil_le.2 hX
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      ((fve_T_block_record hrec b m hm1 (u K) n huK).trans (le_trans ?_ e4))
    apply Real.exp_le_exp.2
    have hrK : ((n - u K : ℕ) : ℝ) = r K := by
      have := hr_le K; simp only [hudef]; rw [show n - (n - r K) = r K by omega]
    rw [hrK]
    have hrKpos : (0 : ℝ) < r K := by linarith [hr_T K le_rfl]
    have hrKup : (r K : ℝ) ≤ 8 * T := by
      have h1 : (r K : ℝ) ≤ (Δ : ℝ) / 4 ^ K := Nat.floor_le (by positivity)
      have h2 : (Δ : ℝ) / 4 ^ K = 4 * ((Δ : ℝ) / 4 ^ (K + 1)) := by rw [pow_succ]; field_simp
      linarith
    have hm2 : (n : ℝ) ^ ρ / 16 ≤ (m : ℝ) ^ 2 := by
      have h1 : (M : ℝ) / 4 ≤ m := Nat.le_ceil _
      have h2 : ((M : ℝ) / 4) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (n : ℝ) ^ ρ ≤ (M : ℝ) ^ 2 := hΔ.trans hMΔ
      nlinarith
    have hsplit : (n : ℝ) ^ (ρ - ρ1) * T = (n : ℝ) ^ ρ := by
      rw [hTdef, ← Real.rpow_add hn0]; ring_nf
    rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hrKpos]
    have hpow0 : 0 ≤ (n : ℝ) ^ (ρ - ρ1) := by positivity
    calc aR / 128 * (n : ℝ) ^ (ρ - ρ1) * (r K : ℝ)
        ≤ aR / 128 * (n : ℝ) ^ (ρ - ρ1) * (8 * T) :=
          mul_le_mul_of_nonneg_left hrKup (by positivity)
      _ = aR * ((n : ℝ) ^ ρ / 16) := by rw [← hsplit]; ring
      _ ≤ aR * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hm2 haR.le
  -- the block terms
  set X0 := (M : ℝ) ^ 2 / (Δ : ℝ) with hX0def
  have hX01 : 1 ≤ X0 := by rw [hX0def, le_div_iff₀ hΔ0]; linarith
  set Λ := fve_Lam p ψ₀ ξ n Δ with hΛdef
  have hΛ0 : 0 ≤ Λ := fve_T_lam_nonneg hψ.1 h2pos ξ n Δ
  have hterm : ∀ j ∈ Finset.range K, (mu p ((E ∩ G) ∩ (fve_S x ∩ Bj j))).toReal ≤
      C32 * CLm * (2 : ℝ) ^ aP * Λ * μS *
        (Q ^ (j + 1) * Real.exp (-(aR / 256) * X0 * (16 / 9) ^ (j + 1))) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.1 hj
    have hrj1 := hr_T (j + 1) (by omega)
    have hr1 : 1 ≤ r (j + 1) := by exact_mod_cast hT1.trans hrj1
    have hρr : (n : ℝ) ^ ρ0 ≤ r (j + 1) :=
      (Real.rpow_le_rpow_of_exponent_le hnr hρ0ρ1.le).trans hrj1
    have hlen0 : (0 : ℝ) < ((u (j + 1) - u j : ℕ) : ℝ) := by
      have e : u (j + 1) - u j = r j - r (j + 1) := by
        simp only [hudef]; have := hr_anti j; have := hr_le j; omega
      rw [e, Nat.cast_sub (hr_anti j)]
      have h1 : (r (j + 1) : ℝ) ≤ (Δ : ℝ) / 4 ^ (j + 1) := Nat.floor_le (by positivity)
      have h2 : (Δ : ℝ) / 4 ^ j - 1 < r j := Nat.sub_one_lt_floor _
      have h3 : (Δ : ℝ) / 4 ^ j = 4 * ((Δ : ℝ) / 4 ^ (j + 1)) := by rw [pow_succ]; field_simp
      have h4 := hKmin (j + 1) (by omega)
      linarith
    have hlen : ((u (j + 1) - u j : ℕ) : ℝ) ≤ (Δ : ℝ) / 4 ^ (j + 1) * 4 := by
      have e : u (j + 1) - u j ≤ r j := by simp only [hudef]; omega
      have h1 : (r j : ℝ) ≤ (Δ : ℝ) / 4 ^ j := Nat.floor_le (by positivity)
      have h3 : (Δ : ℝ) / 4 ^ j = (Δ : ℝ) / 4 ^ (j + 1) * 4 := by rw [pow_succ]; field_simp
      have : ((u (j + 1) - u j : ℕ) : ℝ) ≤ r j := by exact_mod_cast e
      linarith
    have hw := fve_T_Bj_bound haR hrec b M hM1' (Δ : ℝ) hΔ0 j (u j) (u (j + 1)) (hu j) hlen0 hlen
    have hΛj0 := fve_T_lam_nonneg hψ.1 h2pos ξ n (r (j + 1))
    have h1 := fve_T_term (H32 n hn32 l hl) hC32 hΛj0 rfl hxf hr1 rfl
      (by have := hr_le (j + 1); omega) hρr (hNu j) (hu j) hw
    -- Potter
    have hts : tLm ≤ r (j + 1) := by
      have : (tLm : ℝ) ≤ r (j + 1) := by linarith
      exact_mod_cast this
    have HL := HLm n (r (j + 1)) (r (j + 1)) Δ hts le_rfl (hr_le _)
    have hrpos : (0 : ℝ) < r (j + 1) := by linarith
    have hratio : (Δ : ℝ) / r (j + 1) ≤ 2 * 4 ^ (j + 1) := by
      rw [div_le_iff₀ hrpos]
      have := hr_low (j + 1) (by omega)
      have h4 : (0 : ℝ) < 4 ^ (j + 1) := by positivity
      have e : (Δ : ℝ) = 2 * 4 ^ (j + 1) * ((Δ : ℝ) / 4 ^ (j + 1) / 2) := by field_simp
      calc (Δ : ℝ) = 2 * 4 ^ (j + 1) * ((Δ : ℝ) / 4 ^ (j + 1) / 2) := e
        _ ≤ 2 * 4 ^ (j + 1) * r (j + 1) := mul_le_mul_of_nonneg_left this (by positivity)
    have hpow : ((Δ : ℝ) / r (j + 1)) ^ aP ≤ (2 : ℝ) ^ aP * Q ^ (j + 1) := by
      refine (Real.rpow_le_rpow (by positivity) hratio haP.le).trans (le_of_eq ?_)
      have e4 : ((4 : ℝ) ^ (j + 1)) ^ aP = ((4 : ℝ) ^ aP) ^ (j + 1) := by
        rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num), mul_comm]
      rw [Real.mul_rpow (by norm_num) (by positivity), hQdef, e4]
    have hΛj : fve_Lam p ψ₀ ξ n (r (j + 1)) ≤ CLm * ((2 : ℝ) ^ aP * Q ^ (j + 1)) * Λ := by
      refine HL.trans ?_
      have : (r (j + 1) : ℝ) = ((r (j + 1) : ℕ) : ℝ) := rfl
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) hΛ0
    have hexp0 : 0 ≤ Real.exp (-(aR / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1)) :=
      (Real.exp_pos _).le
    calc (mu p ((E ∩ G) ∩ (fve_S x ∩ Bj j))).toReal
        ≤ C32 * fve_Lam p ψ₀ ξ n (r (j + 1)) *
            Real.exp (-(aR / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1)) * μS := h1
      _ ≤ C32 * (CLm * ((2 : ℝ) ^ aP * Q ^ (j + 1)) * Λ) *
            Real.exp (-(aR / 256) * ((M : ℝ) ^ 2 / Δ) * (16 / 9) ^ (j + 1)) * μS := by
          apply mul_le_mul_of_nonneg_right _ hμS
          apply mul_le_mul_of_nonneg_right _ hexp0
          exact mul_le_mul_of_nonneg_left hΛj hC32.le
      _ = _ := by rw [hX0def]; ring
  have hsum : ∑ j ∈ Finset.range K, (mu p ((E ∩ G) ∩ (fve_S x ∩ Bj j))).toReal ≤
      Cmain * Λ * Real.exp (-(aR / 512) * ((M : ℕ) : ℝ) ^ 2 / ((n - x.length : ℕ) : ℝ)) * μS := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have h1 := Hs X0 hX01 K
    have h0 : 0 ≤ C32 * CLm * (2 : ℝ) ^ aP * Λ * μS := by positivity
    have e : Real.exp (-(aR / 256) * X0 / 2) =
        Real.exp (-(aR / 512) * ((M : ℕ) : ℝ) ^ 2 / ((n - x.length : ℕ) : ℝ)) := by
      congr 1; rw [hX0def]; ring
    calc C32 * CLm * (2 : ℝ) ^ aP * Λ * μS *
          ∑ j ∈ Finset.range K, Q ^ (j + 1) * Real.exp (-(aR / 256) * X0 * (16 / 9) ^ (j + 1))
        ≤ C32 * CLm * (2 : ℝ) ^ aP * Λ * μS * (Cs * Real.exp (-(aR / 256) * X0 / 2)) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by rw [e, hCmain]; ring
  -- assembly
  set ex := Real.exp (-(aR / 512) * ((M : ℕ) : ℝ) ^ 2 / ((n - x.length : ℕ) : ℝ)) with hexdef
  have hex0 : 0 ≤ ex := (Real.exp_pos _).le
  have hmain : (mu p (E ∩ fve_S x)).toReal ≤
      max CFA 0 * (n : ℝ) ^ (-A) * μS + (n : ℝ) ^ (-A) * μS + Cmain * Λ * ex * μS := by
    simp only [← measureReal_def] at hbad hfin hsum ⊢
    calc (mu p).real (E ∩ fve_S x)
        ≤ (mu p).real (((Gᶜ ∩ fve_S x) ∪ (F ∩ fve_S x)) ∪
            ⋃ j ∈ Finset.range K, ((E ∩ G) ∩ (fve_S x ∩ Bj j))) := measureReal_mono hcover
      _ ≤ ((mu p).real (Gᶜ ∩ fve_S x) + (mu p).real (F ∩ fve_S x)) +
            ∑ j ∈ Finset.range K, (mu p).real ((E ∩ G) ∩ (fve_S x ∩ Bj j)) :=
          (measureReal_union_le _ _).trans
            (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _))
      _ ≤ _ := add_le_add (add_le_add hbad hfin) hsum
  have hC1 : Cmain ≤ max Cmain (max CFA 0 + 1) + 1 := by
    have := le_max_left Cmain (max CFA 0 + 1); linarith
  have hC2 : max CFA 0 + 1 ≤ max Cmain (max CFA 0 + 1) + 1 := by
    have := le_max_right Cmain (max CFA 0 + 1); linarith
  refine hmain.trans ?_
  have hΛex : 0 ≤ Λ * ex := mul_nonneg hΛ0 hex0
  have k1 : Cmain * Λ * ex ≤ (max Cmain (max CFA 0 + 1) + 1) * Λ * ex := by
    have := mul_le_mul_of_nonneg_right hC1 hΛex; linarith
  have k2 : (max CFA 0 + 1) * (n : ℝ) ^ (-A) ≤ (max Cmain (max CFA 0 + 1) + 1) * (n : ℝ) ^ (-A) :=
    mul_le_mul_of_nonneg_right hC2 hnA'
  have k3 : max CFA 0 * (n : ℝ) ^ (-A) * μS + (n : ℝ) ^ (-A) * μS + Cmain * Λ * ex * μS =
      (Cmain * Λ * ex + (max CFA 0 + 1) * (n : ℝ) ^ (-A)) * μS := by ring
  rw [k3]
  apply mul_le_mul_of_nonneg_right _ hμS
  linarith

end FV
