import FV.CompletionTimeNum

/-!
# FV chunk D2, result 32: Proposition `lc-time-max` (l.3358)

`fve_lc_time_max`: for `ρ ∈ (ξ,1)`, `C_F ≥ 1`, uniformly over histories `x` with
`Δ = n − |x| ≥ n^ρ`, `R(x)` burger-free and `f(x) ≤ C_F n^ν`:
`P[E_n^l | x] ≤ C_ρ Λ_n(√Δ)`.

## Route (deviation from the paper's wording, same idea)
The paper uses dyadic blocks with success probability `≥ 1 − s`, `s` small, via the invariance
principle. We use only a *positive* success probability `c₀ = b δ^μ` (GMSI Lemma `blockA`:
a block of length `L` has `≥ θ√(2L)` typed orders of each type with probability `≥ c₀`)
and compensate by geometric block lengths `ℓ_i = ⌊ε q^{i+1} Δ⌋` with ratio `q = r^γ` close
to `1` (`r = max(1−c₀, 1/2)`), so that the Potter loss `q^{−(2+μ)(i+1)}` is beaten by the
failure probability `r^i`, and the number of trials makes the total failure probability
`O(n^{−5}) = O(Λ_n(√Δ))`. The flexible-order exception uses `fve_FewF` (translated, independent
of `x`); the bulk bound is `fve_Stmt30` applied to *every* history word of the deterministic
length `|x| + o(i+1)` (per-history tower property `fve_T_hist_bound`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- Success of block `i`: at least `θ√(2ℓ_i)` typed orders of each type (event `fA`). -/
def fve_T_succ (θ δ : ℝ) (N : ℕ) (ℓ : ℕ → ℕ) (i : ℕ) : Set Seq :=
  {X | fA θ δ (ℓ i) (window X (-((N + fve_T_off ℓ (i + 1) : ℕ) : ℤ))
    (-((N + fve_T_off ℓ i : ℕ) : ℤ) - 1))}

lemma fve_T_succ_depOn (θ δ : ℝ) (N : ℕ) (ℓ : ℕ → ℕ) (i : ℕ) :
    DepOn (Finset.Icc (-((N + fve_T_off ℓ (i + 1) : ℕ) : ℤ)) (-((N + fve_T_off ℓ i : ℕ) : ℤ) - 1))
      (fve_T_succ θ δ N ℓ i) :=
  GMS.depOn_window _

lemma fve_T_succ_measure (p : unitInterval) (θ δ : ℝ) (N : ℕ) (ℓ : ℕ → ℕ) (i : ℕ) :
    (mu p (fve_T_succ θ δ N ℓ i)).toReal =
      (mu p {X | fA θ δ (ℓ i) (window X (1 - (ℓ i : ℤ)) 0)}).toReal := by
  rw [← fve_T_shift_real p (-((N + fve_T_off ℓ i : ℕ) : ℤ) - 1)
    {X | fA θ δ (ℓ i) (window X (1 - (ℓ i : ℤ)) 0)}]
  congr 2
  ext X
  simp only [fve_T_succ, Set.mem_preimage, Set.mem_ofPred_eq, fve_T_window_shift]
  rw [fve_T_off_succ]
  have e1 : (1 - (ℓ i : ℤ)) + (-((N + fve_T_off ℓ i : ℕ) : ℤ) - 1) =
      -((N + (fve_T_off ℓ i + ℓ i) : ℕ) : ℤ) := by push_cast; ring
  rw [e1, zero_add]

/-- Too many flexible orders in some fresh prefix (of length `≤ n`) behind `X_{−N}`. -/
def fve_T_badF (ν : ℝ) (n N : ℕ) : Set Seq :=
  {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-((N + j : ℕ) : ℤ)) (-(N : ℤ) - 1))}

lemma fve_T_badF_depOn (ν : ℝ) (n N : ℕ) :
    DepOn (Finset.Icc (-((N + n : ℕ) : ℤ)) (-(N : ℤ) - 1)) (fve_T_badF ν n N) := by
  intro X X' h
  have hw : ∀ j : ℕ, j ≤ n → window X (-((N + j : ℕ) : ℤ)) (-(N : ℤ) - 1) =
      window X' (-((N + j : ℕ) : ℤ)) (-(N : ℤ) - 1) := by
    intro j hj
    unfold window
    rw [fve_T_seg_eq_of_agree fun i hi => h i (by
      simp only [Finset.mem_Icc] at hi ⊢; push_cast at hi ⊢; omega)]
  simp only [fve_T_badF, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, h'⟩; exact ⟨j, hj, by rwa [← hw j hj]⟩
  · rintro ⟨j, hj, h'⟩; exact ⟨j, hj, by rwa [hw j hj]⟩

lemma fve_T_badF_measure (p : unitInterval) (ν : ℝ) (n N : ℕ) :
    (mu p (fve_T_badF ν n N)).toReal =
      (mu p {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))}).toReal := by
  rw [← fve_T_shift_real p (-(N : ℤ))
    {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))}]
  congr 2
  ext X
  simp only [fve_T_badF, Set.mem_preimage, Set.mem_ofPred_eq, fve_T_window_shift]
  have e : ∀ j : ℕ, -((N + j : ℕ) : ℤ) = -(j : ℤ) + -(N : ℤ) := fun j => by push_cast; ring
  simp only [e, show -(N : ℤ) - 1 = -1 + -(N : ℤ) by ring]

lemma fve_T_lam_nonneg {p : unitInterval} {ψ₀ : ℝ → ℝ} (hpos : ∀ t, 0 < ψ₀ t)
    (h2pos : ∀ t, 0 < psi2 p t) (ξ : ℝ) (n s : ℕ) : 0 ≤ fve_Lam p ψ₀ ξ n s := by
  unfold fve_Lam
  have := hpos s; have := h2pos ((fve_L ξ n : ℝ) ^ 2)
  positivity

lemma fve_T_sqrt_lower {θ ℓ y : ℝ} (hθ : 0 < θ) (hℓ : 0 ≤ ℓ) (hy : 0 ≤ y)
    (h : y ≤ θ ^ 2 * (2 * ℓ)) : √y ≤ θ * √(2 * ℓ) := by
  rw [← Real.sqrt_sq hθ.le, ← Real.sqrt_mul (sq_nonneg θ)]
  exact Real.sqrt_le_sqrt h

lemma fve_T_rpow_half {n : ℝ} (hn : 0 ≤ n) (a : ℝ) : n ^ (a / 2) = √(n ^ a) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]; ring_nf

/-- Λ comparison at a successful trial (packaged). -/
lemma fve_T_lam_step {p : unitInterval} {ψ₀ : ℝ → ℝ} {ξ : ℝ} {CLm a θ ε q v Bq : ℝ} {tLm n Δ : ℕ}
    {ℓ i : ℕ}
    (HLm : ∀ n s s₀ t : ℕ, tLm ≤ s₀ → s₀ ≤ s → s₀ ≤ t →
      fve_Lam p ψ₀ ξ n s ≤ CLm * ((t : ℝ) / s₀) ^ a * fve_Lam p ψ₀ ξ n t)
    (hCLm : 1 ≤ CLm) (htLm : 1 ≤ tLm) (ha0 : 0 < a) (hθ : 0 < θ) (hθ2 : θ ^ 2 ≤ 1) (hε : 0 < ε)
    (hq0 : 0 < q) (hΛ0 : 0 ≤ fve_Lam p ψ₀ ξ n Δ)
    (hv : v = (q⁻¹) ^ a) (hBq : Bq = (2 / (θ ^ 2 * ε)) ^ a)
    (htL : (tLm : ℝ) ≤ θ ^ 2 * ℓ) (hℓΔ : (ℓ : ℝ) ≤ Δ) (hℓlow : q ^ (i + 1) * (ε * Δ) / 2 ≤ ℓ) :
    ∀ s : ℕ, θ ^ 2 * (2 * (ℓ : ℝ)) ≤ s →
      fve_Lam p ψ₀ ξ n s ≤ CLm * (Bq * v ^ (i + 1)) * fve_Lam p ψ₀ ξ n Δ := by
  intro s hs
  have hθ2p : 0 < θ ^ 2 := by positivity
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  set s₀ := ⌈θ ^ 2 * (ℓ : ℝ)⌉₊ with hs₀def
  have hs₀lo : θ ^ 2 * (ℓ : ℝ) ≤ s₀ := Nat.le_ceil _
  have hts₀ : tLm ≤ s₀ := by exact_mod_cast htL.trans hs₀lo
  have hs₀m : s₀ ≤ s := Nat.ceil_le.2 (by nlinarith)
  have hs₀Δ : s₀ ≤ Δ := Nat.ceil_le.2 (by nlinarith)
  have HL := HLm n s s₀ Δ hts₀ hs₀m hs₀Δ
  have hs₀pos : (0 : ℝ) < s₀ := by
    have : (1 : ℝ) ≤ s₀ := by exact_mod_cast (le_trans htLm hts₀)
    linarith
  have hratio : (Δ : ℝ) / s₀ ≤ 2 / (θ ^ 2 * ε) * (q⁻¹) ^ (i + 1) := by
    have hqi : 0 < q ^ (i + 1) := pow_pos hq0 _
    rw [div_le_iff₀ hs₀pos]
    have h2 : θ ^ 2 * (q ^ (i + 1) * (ε * Δ) / 2) ≤ s₀ :=
      le_trans (mul_le_mul_of_nonneg_left hℓlow hθ2p.le) hs₀lo
    have e : 2 / (θ ^ 2 * ε) * (q⁻¹) ^ (i + 1) * (θ ^ 2 * (q ^ (i + 1) * (ε * Δ) / 2)) = Δ := by
      rw [inv_pow]; field_simp
    have h3 : 0 ≤ 2 / (θ ^ 2 * ε) * (q⁻¹) ^ (i + 1) := by positivity
    calc (Δ : ℝ) = 2 / (θ ^ 2 * ε) * (q⁻¹) ^ (i + 1) *
          (θ ^ 2 * (q ^ (i + 1) * (ε * Δ) / 2)) := e.symm
      _ ≤ 2 / (θ ^ 2 * ε) * (q⁻¹) ^ (i + 1) * s₀ := mul_le_mul_of_nonneg_left h2 h3
  have hpowa : ((Δ : ℝ) / s₀) ^ a ≤ Bq * v ^ (i + 1) := by
    refine (Real.rpow_le_rpow (by positivity) hratio ha0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), hBq, hv]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul
      (by positivity), Real.rpow_natCast]
  refine HL.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowa (by linarith)) hΛ0

/-- The per-history step of Proposition `lc-time-max`: at a successful trial, `fve_Stmt30`
applies to the history. -/
lemma fve_T_hist_step {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₁ ξb CF C30 θ δ β : ℝ}
    {n l N : ℕ} {x : List Sym} {ℓ : ℕ → ℕ} {i : ℕ}
    (H30 : ∀ z : List Sym, (z.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁ →
      (reduce z).burgers = [] → (n : ℝ) ^ (ξb / 2) ≤ (min (fve_h z) (fve_c z) : ℕ) →
      (fve_f z : ℝ) ≤ (CF + 1) * (n : ℝ) ^ ν →
      (mu p (fve_E ξ ε₁ n l ∩ fve_S z)).toReal ≤
        C30 * fve_Lam p ψ₀ ξ n ((min (fve_h z) (fve_c z)) ^ 2) * (mu p (fve_S z)).toReal)
    (hC30 : 0 < C30) (hθ : 0 < θ) (hN : x.length = N) (hxf : (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν)
    (hoffn : fve_T_off ℓ (i + 1) ≤ n) (hMn : N + fve_T_off ℓ (i + 1) < n)
    (hlen : ((N + fve_T_off ℓ (i + 1) : ℕ) : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁)
    (hθmin : (n : ℝ) ^ (ξb / 2) ≤ θ * √(2 * (ℓ i : ℝ)))
    (hlam : ∀ s : ℕ, θ ^ 2 * (2 * (ℓ i : ℝ)) ≤ s → fve_Lam p ψ₀ ξ n s ≤ β) (hβ : 0 ≤ β)
    (z : List Sym) (hzlen : z.length = x.length + fve_T_off ℓ (i + 1))
    (hzsub : fve_S z ⊆ fve_S x ∩ fve_T_succ θ δ N ℓ i) :
    (mu p (fve_E ξ ε₁ n l ∩ (fve_T_badF ν n N)ᶜ ∩ fve_S z)).toReal ≤
      (C30 * β) * (mu p (fve_S z)).toReal := by
  have hSz0 : 0 ≤ (mu p (fve_S z)).toReal := ENNReal.toReal_nonneg
  by_cases hne : fve_E ξ ε₁ n l ∩ (fve_T_badF ν n N)ᶜ ∩ fve_S z = ∅
  · rw [hne, measure_empty, ENNReal.toReal_zero]; positivity
  obtain ⟨X, ⟨hXE, hXG⟩, hXz⟩ := Set.nonempty_iff_ne_empty.2 hne
  rw [hN] at hzlen
  set Mi := N + fve_T_off ℓ (i + 1) with hMidef
  set Ai := N + fve_T_off ℓ i with hAidef
  have hAM : Ai ≤ Mi := Nat.add_le_add_left (fve_T_off_mono ℓ (Nat.le_add_right i 1)) N
  have hNM : N ≤ Mi := Nat.le_add_right _ _
  have hXz' : Sheffield.segment X (-(Mi : ℤ)) (-1) = z := by
    have h := hXz
    simp only [fve_S, Set.mem_ofPred_eq, hzlen] at h
    exact h
  have hXS := (hzsub hXz).2
  have hXx : Sheffield.segment X (-(N : ℤ)) (-1) = x := by
    have h := (hzsub hXz).1
    simp only [fve_S, Set.mem_ofPred_eq, hN] at h
    exact h
  have hJ : Jtime X = n := hXE.1
  have hbur : (reduce z).burgers = [] := by
    rw [← hXz']; exact fve_T_burgers_nil_of_lt_J (by omega)
  have hsplit := fve_T_seg_split X Ai Mi hAM
  have hord : ∀ b, θ * √(2 * (ℓ i : ℝ)) ≤ cO (reduce z) b := by
    intro b
    have h1 := (hXS b).2
    have h2 := cO_le_uv (Sheffield.segment X (-(Mi : ℤ)) (-(Ai : ℤ) - 1))
      (Sheffield.segment X (-(Ai : ℤ)) (-1)) b
    rw [← hsplit, hXz'] at h2
    have h3 : (cO (window X (-(Mi : ℤ)) (-(Ai : ℤ) - 1)) b : ℝ) ≤ cO (reduce z) b := by
      exact_mod_cast h2
    exact h1.trans h3
  set m := min (fve_h z) (fve_c z) with hmdef
  have hm : θ * √(2 * (ℓ i : ℝ)) ≤ (m : ℝ) := by
    rw [hmdef, Nat.cast_min]; exact le_min (hord _) (hord _)
  have hsplit2 := fve_T_seg_split X N Mi hNM
  have hflex : (fve_f z : ℝ) ≤ (CF + 1) * (n : ℝ) ^ ν := by
    have h1 := fve_T_cF_append (Sheffield.segment X (-(Mi : ℤ)) (-(N : ℤ) - 1))
      (Sheffield.segment X (-(N : ℤ)) (-1))
    rw [← hsplit2, hXz', hXx] at h1
    have h2 : (cF (window X (-(Mi : ℤ)) (-(N : ℤ) - 1)) : ℝ) ≤ (n : ℝ) ^ ν := by
      by_contra hc
      push Not at hc
      exact hXG ⟨fve_T_off ℓ (i + 1), hoffn, hc⟩
    have h3 : (fve_f z : ℝ) ≤ cF (window X (-(Mi : ℤ)) (-(N : ℤ) - 1)) + fve_f x := by
      exact_mod_cast h1
    linarith
  have hlen' : (z.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁ := by rw [hzlen]; exact hlen
  have H := H30 z hlen' hbur (hθmin.trans hm) hflex
  have hm2 : θ ^ 2 * (2 * (ℓ i : ℝ)) ≤ ((m ^ 2 : ℕ) : ℝ) := by
    have h1 : (θ * √(2 * (ℓ i : ℝ))) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    push_cast; exact h1
  have hΛm := hlam (m ^ 2) hm2
  calc (mu p (fve_E ξ ε₁ n l ∩ (fve_T_badF ν n N)ᶜ ∩ fve_S z)).toReal
      ≤ (mu p (fve_E ξ ε₁ n l ∩ fve_S z)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (inter_subset_inter_left _ inter_subset_left))
    _ ≤ C30 * fve_Lam p ψ₀ ξ n (m ^ 2) * (mu p (fve_S z)).toReal := H
    _ ≤ C30 * β * (mu p (fve_S z)).toReal :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛm hC30.le) hSz0

set_option maxHeartbeats 4000000 in
/-- **Proposition `lc-time-max`** (result 32). -/
theorem fve_lc_time_max (hP : fve_Prem) {p : unitInterval} {ψ₀ : ℝ → ℝ} {ν ξ ε₀ ε₁ : ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (hPot0 : fve_Potter ψ₀)
    (hPot2 : fve_Potter (psi2 p)) (hF : fve_FewF p ν) (h30 : fve_Stmt30 p ψ₀ ν ξ ε₀ ε₁) :
    fve_Stmt32 p ψ₀ ν ξ ε₀ ε₁ := by
  have hpar' := hpar
  obtain ⟨hp0, hp1, hμν, hν2, hξν, hξ1, hε₀, hε₁⟩ := hpar'
  obtain ⟨hμ0, hμ1⟩ := fve_T_mu_bounds hp0
  have hν0 : 0 < ν := by linarith
  have hξ0 : 0 < ξ := by linarith
  intro ρ hξρ hρ1 CF hCF
  set μ := GMS.coneMu p with hμdef
  set ρ1 := (ξ + ρ) / 2 with hρ1def
  set ξb := (ξ + ρ1) / 2 with hξbdef
  have hρ1ρ : ρ1 < ρ := by linarith
  have hξρ1 : ξ < ρ1 := by linarith
  obtain ⟨C30, hC30, n30, H30⟩ := h30 ξb (by linarith) (by linarith) (CF + 1) (by linarith)
  obtain ⟨Ω, _, P, hPr, Z, -, B, hB, hind, -⟩ := hP.CBE p hp0 hp1
  obtain ⟨θ, hθ, hθ4, bA, hbA, hbA1, δ₀, hδ₀, hblk⟩ := GMS.XA.blockA hP.Shi hP.Shi2 B hB hind p hp0 hp1
  set δ := δ₀ / 2 with hδdef
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hblk δ (by positivity) (by linarith))
  set c₀ := bA * δ ^ μ with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set r := max (1 - c₀) (1 / 2) with hrdef
  have hr12 : 1 / 2 ≤ r := le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := max_lt (by linarith) (by norm_num)
  obtain ⟨h2pos, -⟩ := fve_T_psi2_sv hP hpar hψ
  obtain ⟨CLm, hCLm, tLm, htLm, HLm⟩ := fve_T_lam_cmp hψ.1 hPot0 hμ0 h2pos ξ
  set a := 2 + μ with hadef
  have ha0 : 0 < a := by linarith
  obtain ⟨cLm, hcLm, tl, nl, Hl⟩ := fve_T_lam_lower hψ.1 hPot0 hμ0 hμ1 h2pos hPot2 hξ0 hξ1
  obtain ⟨CF5, hCF5⟩ := hF 5
  set γ := min (1 / (2 * a)) ((ρ - ρ1) / 5) with hγdef
  have hγ : 0 < γ := lt_min (by positivity) (by linarith)
  have hγa : γ * a ≤ 1 / 2 := by
    have := min_le_left (1 / (2 * a)) ((ρ - ρ1) / 5)
    calc γ * a ≤ 1 / (2 * a) * a := mul_le_mul_of_nonneg_right this ha0.le
      _ = 1 / 2 := by field_simp
  have hγρ : (ρ1 - ρ) / γ ≤ -5 := by
    have := min_le_right (1 / (2 * a)) ((ρ - ρ1) / 5)
    rw [div_le_iff₀ hγ]; linarith
  set q := r ^ γ with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr0 _
  have hq1 : q < 1 := Real.rpow_lt_one hr0.le hr1 hγ
  set ε := (1 - q) / 2 with hεdef
  have hε : 0 < ε := by linarith
  set v := (q⁻¹) ^ a with hvdef
  have hv0 : 0 ≤ v := by positivity
  have hvr : v * r ≤ √r := by
    have e1 : q⁻¹ = r ^ (-γ) := by rw [Real.rpow_neg hr0.le]
    have e2 : v = r ^ (-γ * a) := by rw [hvdef, e1, ← Real.rpow_mul hr0.le]
    have h3 : r ^ (-γ * a) ≤ r ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
    have e4 : r ^ (-(1 / 2 : ℝ)) * r = √r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hr0.ne']; norm_num
    rw [e2, ← e4]
    exact mul_le_mul_of_nonneg_right h3 hr0.le
  set Bq := (2 / (θ ^ 2 * ε)) ^ a with hBqdef
  set Cfail := 2 * (2 / ε) ^ (1 / γ) with hCfdef
  have hCfail : 0 ≤ Cfail := by positivity
  set Csum := C30 * CLm * Bq * (v / (1 - √r)) with hCsumdef
  have hsr1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hr1
  have hCsum : 0 ≤ Csum := by
    have : 0 < 1 - √r := by linarith
    positivity
  refine ⟨(max CF5 0 + Cfail) / cLm + Csum + 1, by positivity, ?_⟩
  -- large `n`
  obtain ⟨m1, hm1⟩ := fve_T_ev_pow hρ1ρ (2 / ε)
  obtain ⟨m2, hm2⟩ := fve_T_ev_pow hξρ (4 / ε₁)
  obtain ⟨m3, hm3⟩ := fve_T_ev_pow (show ξb < ρ1 by linarith) (1 / (2 * θ ^ 2))
  obtain ⟨m4, hm4⟩ := fve_T_ev_pow_ge (show 0 < ρ1 by linarith)
    (((tLm : ℝ) + L₀ + tl + 2) / θ ^ 2)
  refine ⟨max (max (max m1 m2) (max m3 m4)) (max (max n30 nl) 1), fun n hn l hl x hxn hΔ hxb hxf => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hnA : max (max m1 m2) (max m3 m4) ≤ n := le_trans (le_max_left _ _) hn
  have hnB : max (max n30 nl) 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn30 : n30 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnB)
  have hnl : nl ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnB)
  have e1 := hm1 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnA))
  have e2 := hm2 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnA))
  have e3 := hm3 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnA))
  have e4 := hm4 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnA))
  set N := x.length with hNdef
  set Δ := n - N with hΔdef
  have hΔr : (Δ : ℝ) = n - N := by rw [hΔdef, Nat.cast_sub hxn]
  have hρ1n : (n : ℝ) ^ ρ1 ≤ (n : ℝ) ^ ρ := Real.rpow_le_rpow_of_exponent_le hnr hρ1ρ.le
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
  have hθ2p : 0 < θ ^ 2 := by positivity
  have hbig : ((tLm : ℝ) + L₀ + tl + 2) ≤ θ ^ 2 * (n : ℝ) ^ ρ1 := by
    rwa [div_le_iff₀' hθ2p] at e4
  have hρ1ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ρ1 := by
    have : (0:ℝ) ≤ tLm := Nat.cast_nonneg _
    have : (0:ℝ) ≤ L₀ := Nat.cast_nonneg _
    have : (0:ℝ) ≤ tl := Nat.cast_nonneg _
    nlinarith
  have hΔpos : (1 : ℝ) ≤ Δ := by linarith [hρ1n]
  have hεΔ : 2 * (n : ℝ) ^ ρ1 ≤ ε * Δ := by
    have : 2 / ε * (n : ℝ) ^ ρ1 ≤ (n : ℝ) ^ ρ := e1
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at this
    nlinarith
  -- the number of trials
  have hex : ∃ k : ℕ, q ^ k * (ε * Δ) < 2 * (n : ℝ) ^ ρ1 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * (n : ℝ) ^ ρ1 / (ε * Δ) by positivity) hq1
    exact ⟨k, by rwa [lt_div_iff₀ (by positivity)] at hk⟩
  set K := Nat.find hex with hKdef
  have hKspec : q ^ K * (ε * Δ) < 2 * (n : ℝ) ^ ρ1 := Nat.find_spec hex
  have hKmin : ∀ k < K, 2 * (n : ℝ) ^ ρ1 ≤ q ^ k * (ε * Δ) := fun k hk =>
    not_lt.1 (Nat.find_min hex hk)
  have hK1 : 1 ≤ K := by
    by_contra h0
    have : K = 0 := by omega
    rw [this, pow_zero, one_mul] at hKspec
    linarith
  set ℓ : ℕ → ℕ := fun i => ⌊(1 - q) / 2 * q ^ (i + 1) * Δ⌋₊ with hℓdef
  have hoff : ∀ m, (fve_T_off ℓ m : ℝ) ≤ Δ / 2 := by
    intro m
    have := fve_T_geom_floor_sum hq0 hq1 (Nat.cast_nonneg Δ) m
    simpa [fve_T_off, hℓdef] using this
  have hoffn : ∀ m, fve_T_off ℓ m < Δ := by
    intro m
    have := hoff m
    have : (fve_T_off ℓ m : ℝ) < Δ := by linarith
    exact_mod_cast this
  have hℓlow : ∀ i, i + 1 < K → (n : ℝ) ^ ρ1 ≤ ℓ i := by
    intro i hi
    have h1 := hKmin (i + 1) hi
    have h2 : 2 ≤ (1 - q) / 2 * q ^ (i + 1) * Δ := by nlinarith
    have h3 := fve_T_floor_half h2
    have e : (1 - q) / 2 * q ^ (i + 1) * Δ = q ^ (i + 1) * (ε * Δ) := by rw [hεdef]; ring
    rw [e] at h3
    simp only [hℓdef]; rw [e]
    linarith
  have hℓlow' : ∀ i, i + 1 < K → q ^ (i + 1) * (ε * Δ) / 2 ≤ ℓ i := by
    intro i hi
    have h1 := hKmin (i + 1) hi
    have e : (1 - q) / 2 * q ^ (i + 1) * Δ = q ^ (i + 1) * (ε * Δ) := by rw [hεdef]; ring
    have h2 : 2 ≤ (1 - q) / 2 * q ^ (i + 1) * Δ := by rw [e]; linarith
    have h3 := fve_T_floor_half h2
    rw [e] at h3
    simpa [hℓdef, e] using h3
  -- events
  set E := fve_E ξ ε₁ n l with hEdef
  set Succ := fve_T_succ θ δ N ℓ with hSuccdef
  set G := (fve_T_badF ν n N)ᶜ with hGdef
  set Λ := fve_Lam p ψ₀ ξ n Δ with hΛdef
  have hΛ0 : 0 ≤ Λ := fve_T_lam_nonneg hψ.1 h2pos ξ n Δ
  set β : ℕ → ℝ := fun i => C30 * CLm * Bq * v ^ (i + 1) * Λ with hβdef
  have hβ : ∀ i, 0 ≤ β i := fun i => by simp only [hβdef]; positivity
  have hfail : ∀ i < K - 1, (mu p (Succ i)ᶜ).toReal ≤ r := by
    intro i hi
    have hmeas := (fve_T_succ_depOn θ δ N ℓ i).measurableSet
    rw [prob_compl_eq_one_sub hmeas, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, fve_T_succ_measure]
    have hL : L₀ ≤ ℓ i := by
      have := hℓlow i (by omega)
      have : (L₀ : ℝ) ≤ ℓ i := by
        have : (0:ℝ) ≤ tLm := Nat.cast_nonneg _
        have : (0:ℝ) ≤ tl := Nat.cast_nonneg _
        nlinarith
      exact_mod_cast this
    have := hL₀ (ℓ i) hL
    have e : ((ℓ i : ℕ) : ℤ) = (ℓ i : ℤ) := rfl
    linarith [le_max_left (1 - c₀) (1 / 2)]
  have hz : ∀ i < K - 1, ∀ z : List Sym, z.length = x.length + fve_T_off ℓ (i + 1) →
      fve_S z ⊆ fve_S x ∩ Succ i →
      (mu p (E ∩ G ∩ fve_S z)).toReal ≤ β i * (mu p (fve_S z)).toReal := by
    intro i hi z hzlen hzsub
    have hℓi := hℓlow i (by omega)
    have hoffi := hoffn (i + 1)
    have hθmin : (n : ℝ) ^ (ξb / 2) ≤ θ * √(2 * (ℓ i : ℝ)) := by
      rw [fve_T_rpow_half hn0.le]
      refine fve_T_sqrt_lower hθ (Nat.cast_nonneg _) (by positivity) ?_
      have : 1 / (2 * θ ^ 2) * (n : ℝ) ^ ξb ≤ (n : ℝ) ^ ρ1 := e3
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at this
      have h4 : θ ^ 2 * (2 * (n : ℝ) ^ ρ1) ≤ θ ^ 2 * (2 * (ℓ i : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hlen : ((N + fve_T_off ℓ (i + 1) : ℕ) : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁ := by
      have h1 : (fve_T_off ℓ (i + 1) : ℝ) ≤ Δ / 2 := hoff _
      have hL2 := fve_T_L_sq_le (ξ := ξ) n
      have h4 : 4 / ε₁ * (n : ℝ) ^ ξ ≤ (n : ℝ) ^ ρ := e2
      have h2 : ((fve_L ξ n : ℝ) ^ 2) / ε₁ ≤ (n : ℝ) ^ ρ / 4 := by
        rw [div_le_iff₀ hε₁]
        rw [div_mul_eq_mul_div, div_le_iff₀ hε₁] at h4
        linarith
      push_cast
      linarith
    have hℓΔ : (ℓ i : ℝ) ≤ Δ := by
      have h1 : ℓ i ≤ fve_T_off ℓ (i + 1) := by rw [fve_T_off_succ]; omega
      exact_mod_cast (h1.trans hoffi.le)
    have htL : (tLm : ℝ) ≤ θ ^ 2 * (ℓ i : ℝ) := by
      have h1 : θ ^ 2 * (n : ℝ) ^ ρ1 ≤ θ ^ 2 * (ℓ i : ℝ) :=
        mul_le_mul_of_nonneg_left hℓi hθ2p.le
      have : (0:ℝ) ≤ L₀ := Nat.cast_nonneg _
      have : (0:ℝ) ≤ tl := Nat.cast_nonneg _
      linarith
    have hlam := fve_T_lam_step (i := i) HLm hCLm htLm ha0 hθ hθ2 hε hq0 hΛ0 hvdef hBqdef htL hℓΔ
      (hℓlow' i (by omega))
    have := fve_T_hist_step (H30 n hn30 l hl) hC30 hθ rfl hxf (by omega) (by omega) hlen hθmin
      hlam (by positivity) z hzlen hzsub
    calc (mu p (E ∩ G ∩ fve_S z)).toReal ≤ (C30 * (CLm * (Bq * v ^ (i + 1)) * Λ)) *
          (mu p (fve_S z)).toReal := this
      _ = β i * (mu p (fve_S z)).toReal := by simp only [hβdef]; ring
  have hT := fve_T_trials p x ℓ Succ (fun i => fve_T_succ_depOn θ δ N ℓ i) hr0.le (K - 1)
    hfail E G β hβ hz
  set μS := (mu p (fve_S x)).toReal with hμSdef
  have hμS : 0 ≤ μS := ENNReal.toReal_nonneg
  -- flexible-order exception
  have hbad : (mu p (Gᶜ ∩ fve_S x)).toReal ≤ max CF5 0 * (n : ℝ) ^ (-5 : ℝ) * μS := by
    rw [hGdef, compl_compl]
    have hdisj : Disjoint (Finset.Icc (-((N + n : ℕ) : ℤ)) (-(N : ℤ) - 1))
        (Finset.Icc (-(x.length : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]; intro k hk hk'
      simp only [Finset.mem_Icc] at hk hk'; omega
    rw [fve_T_indep_real p hdisj (fve_T_badF_depOn ν n N) (fve_T_depOn_S x), fve_T_badF_measure]
    have h1 := hCF5 n hn1
    have h2 : CF5 * (n : ℝ) ^ (-5 : ℝ) ≤ max CF5 0 * (n : ℝ) ^ (-5 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hμS
  -- failure of all trials
  have hfailK : r ^ (K - 1) ≤ Cfail * (n : ℝ) ^ (-5 : ℝ) := by
    have h1 : r ^ (K - 1) ≤ 2 * r ^ K := by
      have : r ^ K = r ^ (K - 1) * r := by rw [← pow_succ]; congr 1; omega
      rw [this]; have := pow_nonneg hr0.le (K - 1); nlinarith
    have h2 : q ^ K ≤ 2 / ε * (n : ℝ) ^ (ρ1 - ρ) := by
      have hΔρ : (n : ℝ) ^ ρ ≤ Δ := hΔ
      have hnρ : 0 < (n : ℝ) ^ ρ := by positivity
      have e : 2 / ε * (n : ℝ) ^ (ρ1 - ρ) = 2 * (n : ℝ) ^ ρ1 / (ε * (n : ℝ) ^ ρ) := by
        rw [Real.rpow_sub hn0]; field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have : q ^ K * (ε * (n : ℝ) ^ ρ) ≤ q ^ K * (ε * Δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔρ hε.le) (pow_nonneg hq0.le _)
      linarith
    have h3 : r ^ K ≤ (2 / ε) ^ (1 / γ) * (n : ℝ) ^ (-5 : ℝ) := by
      rw [fve_T_pow_rpow hr0 hγ K]
      refine (Real.rpow_le_rpow (pow_nonneg hq0.le _) h2 (by positivity)).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnr (by rw [← div_eq_mul_one_div]; exact hγρ))
        (by positivity)
    rw [hCfdef]
    nlinarith
  -- the trial sum
  have hsum : ∑ i ∈ Finset.range (K - 1), β i * r ^ i * μS ≤ Csum * Λ * μS := by
    have e : ∑ i ∈ Finset.range (K - 1), β i * r ^ i * μS =
        (C30 * CLm * Bq * Λ * μS) * ∑ i ∈ Finset.range (K - 1), v ^ (i + 1) * r ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hβdef]; ring
    rw [e]
    have h1 := fve_T_trial_sum hv0 hr0.le hr1 hvr (K - 1)
    have h0 : 0 ≤ C30 * CLm * Bq * Λ * μS := by positivity
    calc (C30 * CLm * Bq * Λ * μS) * ∑ i ∈ Finset.range (K - 1), v ^ (i + 1) * r ^ i
        ≤ (C30 * CLm * Bq * Λ * μS) * (v / (1 - √r)) := mul_le_mul_of_nonneg_left h1 h0
      _ = Csum * Λ * μS := by rw [hCsumdef]; ring
  -- `n^{-5} ≤ Λ / c`
  have hlow : cLm * (n : ℝ) ^ (-5 : ℝ) ≤ Λ := by
    refine Hl n hnl Δ ?_ (Nat.sub_le n N)
    have : (tl : ℝ) ≤ Δ := by
      have : (0:ℝ) ≤ tLm := Nat.cast_nonneg _
      have : (0:ℝ) ≤ L₀ := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  have hn5 : (n : ℝ) ^ (-5 : ℝ) ≤ Λ / cLm := by rw [le_div_iff₀ hcLm]; linarith
  have hn5' : 0 ≤ (n : ℝ) ^ (-5 : ℝ) := by positivity
  have hM : 0 ≤ max CF5 0 := le_max_right _ _
  calc (mu p (E ∩ fve_S x)).toReal
      ≤ (mu p (Gᶜ ∩ fve_S x)).toReal + r ^ (K - 1) * μS +
          ∑ i ∈ Finset.range (K - 1), β i * r ^ i * μS := hT
    _ ≤ max CF5 0 * (n : ℝ) ^ (-5 : ℝ) * μS + Cfail * (n : ℝ) ^ (-5 : ℝ) * μS +
          Csum * Λ * μS :=
        add_le_add (add_le_add hbad (mul_le_mul_of_nonneg_right hfailK hμS)) hsum
    _ = ((max CF5 0 + Cfail) * (n : ℝ) ^ (-5 : ℝ) + Csum * Λ) * μS := by ring
    _ ≤ ((max CF5 0 + Cfail) * (Λ / cLm) + Csum * Λ + Λ) * μS := by
        apply mul_le_mul_of_nonneg_right _ hμS
        have := mul_le_mul_of_nonneg_left hn5 (add_nonneg hM hCfail)
        linarith
    _ = ((max CF5 0 + Cfail) / cLm + Csum + 1) * Λ * μS := by
        field_simp

end FV
