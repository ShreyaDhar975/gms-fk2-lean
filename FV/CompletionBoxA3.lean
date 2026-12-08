import FV.CompletionBoxA2

/-!
# FV result 34, first assertion: the large-endpoint (shell) bound

`μ(E ∩ {f ≤ n^ν, M ≥ R√Δ}) ≤ 2 C Λ (D_R + θ) σ^{2+2μ} μ(J > m) + C n·n^{−8}` with
`D_R = 24(4096 C_d + 1)/(c⁴R⁴)` independent of `δ` (tex l.3543-3565: Lemma `lc-fast`, dyadic
shells, meander small-ball bound; the factor `δ^{1+μ}` is `σ^{2+2μ}`).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2 GMS.FS
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-- The words with few flexible orders and large endpoint `M = h ∨ c ≥ R√Δ`. -/
def fve_B_P2 (ν δ R : ℝ) (n : ℕ) (x : List Sym) : Prop :=
  (reduce x).burgers = [] ∧ (fve_f x : ℝ) ≤ (n : ℝ) ^ ν ∧
    R * √((n - fve_m δ n : ℕ) : ℝ) ≤ max (fve_h x : ℝ) (fve_c x)

def fve_B_V2 (ν δ R : ℝ) (n : ℕ) : Set Seq := {X | fve_B_P2 ν δ R n (fve_B_seg (fve_m δ n) X)}

/-- Shell `k`. -/
def fve_B_Sh (ν δ R : ℝ) (n k : ℕ) : Set Seq :=
  {X | fve_B_P2 ν δ R n (fve_B_seg (fve_m δ n) X) ∧
    2 ^ k * R * √((n - fve_m δ n : ℕ) : ℝ) ≤
      max (fve_h (fve_B_seg (fve_m δ n) X) : ℝ) (fve_c (fve_B_seg (fve_m δ n) X)) ∧
    max (fve_h (fve_B_seg (fve_m δ n) X) : ℝ) (fve_c (fve_B_seg (fve_m δ n) X)) <
      2 ^ (k + 1) * R * √((n - fve_m δ n : ℕ) : ℝ)}

set_option maxHeartbeats 1000000 in
theorem fve_B_shells {p : unitInterval} {ν ξ ε₀ ε₁ : ℝ} {ψ₀ : ℝ → ℝ}
    (hpar : fve_Params p ν ξ ε₀ ε₁) (hψ : fve_Psi0 p ψ₀) (h33 : fve_Stmt33 p ψ₀ ν ξ ε₀ ε₁)
    {Mhat : Measure PathT} (hM : GMS.PS.IsMeanderLaw p Mhat) {Cd : ℝ} (hCd0 : 0 ≤ Cd)
    (hCd : ∀ r ζ : ℝ, 0 < r → 0 ≤ ζ → ζ ≤ 1 →
      (Mhat {γ : PathT | |(γ fve_B_e).1| ≤ r ∧ |(γ fve_B_e).2| ≤ r ∧
          min (γ fve_B_e).1 (γ fve_B_e).2 ≤ ζ * r}).toReal ≤
        Cd * ζ * r ^ (2 + 2 * GMS.coneMu p)) :
    ∃ C33 c33 : ℝ, 0 < C33 ∧ 0 < c33 ∧ ∀ R θ₂ : ℝ, 1 ≤ R → 0 < θ₂ →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, fve_lOK ξ ε₀ n l →
        (mu p (fve_E ξ ε₁ n l ∩ fve_B_V2 ν δ R n)).toReal ≤
          C33 * fve_Lam p ψ₀ ξ n (n - fve_m δ n) *
            (2 * (24 * (4096 * Cd + 1) / (c33 ^ 4 * R ^ 4) + θ₂) *
              fve_B_sig δ ^ (2 + 2 * GMS.coneMu p) * (mu p (fve_B_Jn (fve_m δ n))).toReal) +
          C33 * n * (n : ℝ) ^ (-8 : ℝ) := by
  obtain ⟨hp0, -, hμν, hν2, hνξ, hξ1, -, -⟩ := hpar
  have hμ1 : GMS.coneMu p < 1 := GMS.coneMu_lt_one hp0
  have hμ0 : 0 < GMS.coneMu p := GMS.coneMu_pos hp0
  have hξ0 : 0 < ξ := by linarith
  set ρ' := (ξ + 1) / 2 with hρ'
  obtain ⟨C33, c33, hC33, hc33, n33, h33'⟩ := h33 ρ' (by linarith) (by linarith) 8 (by norm_num)
    1 le_rfl
  refine ⟨C33, c33, hC33, hc33, fun R θ₂ hR hθ₂ δ hδ0 hδ1 => ?_⟩
  set σ := fve_B_sig δ with hσdef
  have hσ : 0 < σ := fve_B_sig_pos hδ0 hδ1
  set a := 2 + 2 * GMS.coneMu p with ha
  have ha0 : 0 ≤ a := by linarith
  have ha4 : a ≤ 4 := by linarith
  set D := 24 * (4096 * Cd + 1) / (c33 ^ 4 * R ^ 4)
  -- the cut-off `K₀`
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < θ₂ * σ ^ a * c33 ^ 4 / 24 by positivity)
    (show (1 / 16 : ℝ) < 1 by norm_num)
  have hK0' : 24 / c33 ^ 4 * (1 / 16 : ℝ) ^ K0 ≤ θ₂ * σ ^ a := by
    have : 24 / c33 ^ 4 * (1 / 16 : ℝ) ^ K0 ≤ 24 / c33 ^ 4 * (θ₂ * σ ^ a * c33 ^ 4 / 24) :=
      mul_le_mul_of_nonneg_left hK0.le (by positivity)
    refine this.trans (le_of_eq ?_); field_simp
  -- meander bounds on the first `K₀` shells
  obtain ⟨Ns, hNs⟩ := fve_B_scale hδ0 hδ1 hν2 (θ := 1 / 10) (by norm_num)
  have hshell : ∀ k ∈ Finset.range K0, ∀ᶠ n in atTop,
      (mu p (fve_B_Jn (fve_m δ n) ∩ fve_B_U ν δ (2 ^ (k + 1) * R * √((n - fve_m δ n : ℕ) : ℝ))
        (2 ^ (k + 1) * R * √((n - fve_m δ n : ℕ) : ℝ)) n)).toReal ≤
      (Cd * (2 ^ (k + 3) * R) ^ a + 1) * σ ^ a * (mu p (fve_B_Jn (fve_m δ n))).toReal := by
    intro k _
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hab : ∀ᶠ n in atTop, 1 ≤ fve_m δ n ∧
        2 ^ (k + 1) * R * √((n - fve_m δ n : ℕ) : ℝ) + (n : ℝ) ^ ν ≤
          (2 ^ (k + 3) * R * σ - σ) * √(fve_m δ n : ℝ) ∧
        2 ^ (k + 1) * R * √((n - fve_m δ n : ℕ) : ℝ) + (n : ℝ) ^ ν ≤
          (2 ^ (k + 3) * R * σ - σ) * √(fve_m δ n : ℝ) := by
      filter_upwards [eventually_ge_atTop Ns] with n hn
      obtain ⟨hm1, -, -, -, hD, hE⟩ := hNs n hn
      set t := √(fve_m δ n : ℝ) * σ
      have ht : 0 ≤ t := by positivity
      have e1 : (2 ^ (k + 3) * R * σ - σ) * √(fve_m δ n : ℝ) = (2 ^ (k + 3) * R - 1) * t := by
        ring
      have hRk : 1 ≤ 2 ^ k * R := by nlinarith
      have k1 := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1) * R)
      have k2 : (1 : ℝ) * t ≤ 2 ^ k * R * t := mul_le_mul_of_nonneg_right hRk ht
      have e2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      have e3 : (2 : ℝ) ^ (k + 3) = 8 * 2 ^ k := by ring
      rw [e2] at k1; rw [e1, e3]
      refine ⟨hm1, ?_, ?_⟩ <;> rw [e2] <;> nlinarith
    have hup := fve_B_meander_up hM hCd (ρ := 2 ^ (k + 3) * R * σ) (κ := 2 ^ (k + 3) * R * σ)
      (w := σ) (by positivity) hσ (by positivity) le_rfl (fun n => fve_m δ n)
      (fve_B_m_tendsto hδ0 hδ1) _ _ hab (fun _ => rfl) (σ ^ a) (by positivity)
    filter_upwards [hup] with n hn
    have e : Cd * (2 ^ (k + 3) * R * σ / (2 ^ (k + 3) * R * σ)) * (2 ^ (k + 3) * R * σ) ^ a +
        σ ^ a = (Cd * (2 ^ (k + 3) * R) ^ a + 1) * σ ^ a := by
      rw [div_self (by positivity), Real.mul_rpow (by positivity) hσ.le]; ring
    rwa [e] at hn
  have hshell' := (Filter.eventually_all_finset (Finset.range K0)).2 hshell
  obtain ⟨Nh, hNh⟩ := eventually_atTop.1 hshell'
  obtain ⟨Nr, hNr⟩ := fve_B_rho_le hδ0 hδ1 (ρ := ρ') (by linarith)
  refine ⟨max (max Nh Nr) (max n33 1), fun n hn l hl => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnh, hnr⟩, hn33, hn1⟩ := hn
  set m := fve_m δ n with hm
  set Δ := ((n - m : ℕ) : ℝ) with hΔ
  set Λ := fve_Lam p ψ₀ ξ n (n - m)
  set μJ := (mu p (fve_B_Jn m)).toReal
  have hΛ : 0 ≤ Λ := fve_B_Lam_nonneg hψ.1 ξ n _
  have hμJ : 0 ≤ μJ := ENNReal.toReal_nonneg
  have hmn : m ≤ n := (fve_B_m_facts hδ0 (by linarith) n).1
  have hρΔ : (n : ℝ) ^ ρ' ≤ Δ := hNr n hnr
  have hΔ1 : 1 ≤ Δ := le_trans (Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)) hρΔ
  have hsΔ : 1 ≤ √Δ := by rw [Real.one_le_sqrt]; exact hΔ1
  have hΔ0 : 0 < Δ := by linarith
  have hRs : 1 ≤ R * √Δ := by nlinarith
  -- cover by shells
  have hcover : fve_E ξ ε₁ n l ∩ fve_B_V2 ν δ R n ⊆
      ⋃ k ∈ Finset.range m, fve_E ξ ε₁ n l ∩ fve_B_Sh ν δ R n k := by
    rintro X ⟨hXE, hXV⟩
    set x := fve_B_seg m X
    set M := max (fve_h x : ℝ) (fve_c x)
    have hM1 : 1 ≤ M / (R * √Δ) := by rw [le_div_iff₀ (by linarith)]; linarith [hXV.2.2]
    obtain ⟨k, hk1, hk2⟩ := fve_B_dyadic hM1
    have hMm : M ≤ m := by
      have h1 := fve_B_cO_le x .H; have h2 := fve_B_cO_le x .C
      rw [fve_B_seg_length] at h1 h2
      exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    have hkm : k < m := by
      have h1 : M / (R * √Δ) ≤ M := div_le_self (by linarith [hXV.2.2]) hRs
      have h2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
      have : (k : ℝ) < m := by linarith
      exact_mod_cast this
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨k, hkm, hXE, hXV, ?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)] at hk1; linarith
    · rw [div_lt_iff₀ (by linarith)] at hk2; linarith
  -- per-shell bound
  have hper : ∀ k : ℕ, (mu p (fve_E ξ ε₁ n l ∩ fve_B_Sh ν δ R n k)).toReal ≤
      (C33 * Λ * Real.exp (-(c33 * (4 ^ k * R ^ 2))) + C33 * (n : ℝ) ^ (-8 : ℝ)) *
        (mu p (fve_B_Sh ν δ R n k)).toReal := by
    intro k
    have hdep : DepOn (Finset.Icc (-(m : ℤ)) (-1)) (fve_B_Sh ν δ R n k) :=
      fve_B_depOn_seg m (fun x => fve_B_P2 ν δ R n x ∧
        2 ^ k * R * √Δ ≤ max (fve_h x : ℝ) (fve_c x) ∧
        max (fve_h x : ℝ) (fve_c x) < 2 ^ (k + 1) * R * √Δ)
    refine (fve_B_sum_real p (E := fve_E ξ ε₁ n l) hdep le_rfl (by positivity) fun X hX => ⟨by
      simp, ?_⟩).2
    obtain ⟨⟨hb, hf, hRM⟩, hk1, -⟩ := hX
    set x := fve_B_seg m X
    have hx := fve_B_seg_length m X
    have hmax : (((max (fve_h x) (fve_c x) : ℕ) : ℝ)) = max (fve_h x : ℝ) (fve_c x) :=
      Nat.cast_max _ _
    have hMΔ : Δ ≤ (((max (fve_h x) (fve_c x) : ℕ) : ℝ)) ^ 2 := by
      rw [hmax]
      have h0 : 0 ≤ √Δ := Real.sqrt_nonneg _
      have : √Δ ≤ max (fve_h x : ℝ) (fve_c x) := by nlinarith
      calc Δ = √Δ ^ 2 := (Real.sq_sqrt hΔ0.le).symm
        _ ≤ _ := pow_le_pow_left₀ h0 this 2
    have hw := h33' n hn33 l hl x (by rw [hx]; exact hmn) (by rw [hx]; exact hρΔ) hb
      (by simpa using hf) (by rw [hx]; exact hMΔ)
    rw [hx] at hw
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    refine Real.exp_le_exp.2 ?_
    rw [hmax, div_le_iff₀ hΔ0]
    have h0 : 0 ≤ 2 ^ k * R * √Δ := by positivity
    have hsq : (2 ^ k * R * √Δ) ^ 2 ≤ (max (fve_h x : ℝ) (fve_c x)) ^ 2 :=
      pow_le_pow_left₀ h0 hk1 2
    have e : (2 ^ k * R * √Δ) ^ 2 = 4 ^ k * R ^ 2 * Δ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hΔ0.le, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [e] at hsq
    have := mul_le_mul_of_nonneg_left hsq hc33.le
    linarith
  -- shells versus the meander sets
  have hsub : ∀ k : ℕ, fve_B_Sh ν δ R n k ⊆ fve_B_Jn m ∩
      fve_B_U ν δ (2 ^ (k + 1) * R * √Δ) (2 ^ (k + 1) * R * √Δ) n := by
    rintro k X ⟨⟨hb, hf, -⟩, -, hk2⟩
    refine ⟨hb, (le_max_left _ _).trans hk2.le, (le_max_right _ _).trans hk2.le,
      (min_le_max).trans hk2.le, hf⟩
  have hak : ∀ k : ℕ, Real.exp (-(c33 * (4 ^ k * R ^ 2))) * (mu p (fve_B_Sh ν δ R n k)).toReal ≤
      (D + θ₂) * σ ^ a * μJ * (1 / 16) ^ k := by
    intro k
    have hE0 : 0 ≤ Real.exp (-(c33 * (4 ^ k * R ^ 2))) := (Real.exp_pos _).le
    have h1 : (mu p (fve_B_Sh ν δ R n k)).toReal ≤ (mu p (fve_B_Jn m ∩
        fve_B_U ν δ (2 ^ (k + 1) * R * √Δ) (2 ^ (k + 1) * R * √Δ) n)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hsub k))
    by_cases hk : k < K0
    · have h2 := hNh n hnh k (Finset.mem_range.2 hk)
      have h3 := fve_B_ak1 hc33 hR hCd0 zero_le_one le_rfl ha0 ha4 k
      calc _ ≤ Real.exp (-(c33 * (4 ^ k * R ^ 2))) *
            ((Cd * (2 ^ (k + 3) * R) ^ a + 1) * σ ^ a * μJ) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hE0
        _ = (Real.exp (-(c33 * (4 ^ k * R ^ 2))) * (Cd * (2 ^ (k + 3) * R) ^ a + 1)) *
            (σ ^ a * μJ) := by ring
        _ ≤ (D * (1 / 16) ^ k) * (σ ^ a * μJ) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ _ := by
            have : D * (1 / 16 : ℝ) ^ k * (σ ^ a * μJ) ≤ (D + θ₂) * (1 / 16) ^ k * (σ ^ a * μJ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
                (by positivity)) (by positivity)
            linarith
    · push Not at hk
      have h2 : (mu p (fve_B_Sh ν δ R n k)).toReal ≤ μJ :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ((hsub k).trans Set.inter_subset_left))
      have h3 := fve_B_ak2 hc33 hR k
      have h4 : (1 / 16 : ℝ) ^ k ≤ (1 / 16) ^ K0 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have h5 : Real.exp (-(c33 * (4 ^ k * R ^ 2))) ≤ θ₂ * σ ^ a * (1 / 16) ^ k := by
        refine h3.trans ?_
        have : 24 / c33 ^ 4 * ((1 / 16) ^ k * (1 / 16) ^ k) ≤
            24 / c33 ^ 4 * ((1 / 16) ^ K0 * (1 / 16) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity))
            (by positivity)
        refine this.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hK0'
          (by positivity)))
      calc _ ≤ Real.exp (-(c33 * (4 ^ k * R ^ 2))) * μJ := mul_le_mul_of_nonneg_left h2 hE0
        _ ≤ θ₂ * σ ^ a * (1 / 16) ^ k * μJ := mul_le_mul_of_nonneg_right h5 hμJ
        _ ≤ _ := by
            have hD0 : 0 ≤ D := by positivity
            have : θ₂ * σ ^ a * (1 / 16 : ℝ) ^ k * μJ ≤ (D + θ₂) * σ ^ a * μJ * (1 / 16) ^ k := by
              have : 0 ≤ D * σ ^ a * μJ * (1 / 16 : ℝ) ^ k := by positivity
              nlinarith
            exact this
  -- sum
  have hgeom : ∑ k ∈ Finset.range m, (1 / 16 : ℝ) ^ k ≤ 2 := by
    have := geom_sum_Ico_le_of_lt_one (x := (1 / 16 : ℝ)) (m := 0) (n := m) (by norm_num)
      (by norm_num)
    rw [← Finset.range_eq_Ico] at this; norm_num at this; linarith
  have hn8 : 0 ≤ (n : ℝ) ^ (-8 : ℝ) := by positivity
  calc (mu p (fve_E ξ ε₁ n l ∩ fve_B_V2 ν δ R n)).toReal
      ≤ ∑ k ∈ Finset.range m, (mu p (fve_E ξ ε₁ n l ∩ fve_B_Sh ν δ R n k)).toReal := by
        refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)).trans ?_
        have := measureReal_biUnion_finset_le (μ := mu p) (Finset.range m)
          (fun k => fve_E ξ ε₁ n l ∩ fve_B_Sh ν δ R n k)
        simpa only [measureReal_def] using this
    _ ≤ ∑ k ∈ Finset.range m, (C33 * Λ * ((D + θ₂) * σ ^ a * μJ * (1 / 16) ^ k) +
          C33 * (n : ℝ) ^ (-8 : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => (hper k).trans ?_
        have h1 : (mu p (fve_B_Sh ν δ R n k)).toReal ≤ 1 := by
          rw [← measureReal_def]; exact measureReal_le_one
        rw [add_mul, mul_assoc (C33 * Λ)]
        refine add_le_add (mul_le_mul_of_nonneg_left (hak k) (by positivity)) ?_
        calc C33 * (n : ℝ) ^ (-8 : ℝ) * (mu p (fve_B_Sh ν δ R n k)).toReal
            ≤ C33 * (n : ℝ) ^ (-8 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := mul_one _
    _ = C33 * Λ * ((D + θ₂) * σ ^ a * μJ) * ∑ k ∈ Finset.range m, (1 / 16 : ℝ) ^ k +
          m * (C33 * (n : ℝ) ^ (-8 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ C33 * Λ * ((D + θ₂) * σ ^ a * μJ) * 2 + n * (C33 * (n : ℝ) ^ (-8 : ℝ)) := by
        have hD0 : 0 ≤ D := by positivity
        refine add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (by positivity))
    _ = _ := by ring

end FV
