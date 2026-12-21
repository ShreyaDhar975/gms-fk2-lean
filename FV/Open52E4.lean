import FV.Open52E3

/-!
# FV §15 (`fvf_Core52`), part E4: the cell estimate, eventually, by compactness

**`fvqe_cell_ev`.** Let `Φ : fvqc_Θ → PathL → ℝ` be jointly continuous, bounded, and depend only
on the path on `(-∞, t]`. Suppose the strict limiting estimate
`|Λ(z, y; Φ_θ)| < ε Λ(z, y; 1)` holds for all `θ ∈ Sθ`, `z ∈ K₀`, `y ∈ [bl, bl⁻¹]`. Then,
along any `n_k → ∞`, eventually every admissible cell `(M, ℓ, x₀, θ)` of the regular event
(`fvqc_Adm`) satisfies the cell estimate
`|∫_{A_M^ℓ ∩ cyl(x₀)} Φ(θ, win(bp)) dμ| ≤ ε μ(A_M^ℓ ∩ cyl(x₀))`.

Proof by contradiction: a sequence of bad cells has (after extraction, compactness of `K₀`,
`[bl, bl⁻¹]`, `Sθ`) convergent data `(z, y, θ)`, with `M = λ n ≥ lmin n → ∞`; by `fvqb_StmtCAT2`
(hypotheses from `fvqc_Adm_props`) applied to `Φ` and to `1`, the normalized numerator and
denominator converge to `Λ(z, y; Φ_θ)` and `Λ(z, y; 1)`, so `|Λ(Φ_θ)| ≥ ε Λ(1)` in the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 Sheffield

set_option maxHeartbeats 1000000 in
/-- **The cell estimate holds eventually** (compactness + `fvqb_StmtCAT2`). -/
theorem fvqe_cell_ev {p : unitInterval} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z : Ω' → PathL} {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
    {W : Fin 4 → NNReal → Ω₂ → ℝ} (hCAT : fvqb_StmtCAT2 p P' Z P₂ W)
    {win : ℝ × ℝ × ℝ} {t R b α ν bl lmin : ℝ} {K₀ : Set (ℝ × ℝ)} {Sθ : Set fvqc_Θ}
    (ht1 : 1 / 2 < t) (ht2 : t < 1) (hR : 1 < R) (hb : 0 < b) (hb1 : b < 1) (hα : 0 < α)
    (hαR : Real.sqrt α < R⁻¹ / 2) (hν1 : 1 - GMS.coneMu p < ν) (hν2 : ν < 1 / 2) (hbl : b < bl)
    (hK₀ : IsCompact K₀) (hK₀D : ∀ z ∈ K₀, 2 * Real.sqrt α < z.1 ∧ 0 < z.2)
    (hSθ : IsCompact Sθ) (hl : 0 < lmin) (hSl : ∀ θ ∈ Sθ, lmin ≤ θ.2.1)
    {Φ : fvqc_Θ → PathL → ℝ} (hΦc : Continuous (fun q : fvqc_Θ × PathL => Φ q.1 q.2))
    (hΦb : ∃ C, ∀ θ f, |Φ θ f| ≤ C) (hΦl : ∀ θ (f f' : PathL), (∀ r ≤ t, f r = f' r) → Φ θ f = Φ θ f')
    {ε : ℝ}
    (hlim : ∀ θ ∈ Sθ, ∀ z ∈ K₀, ∀ y ∈ Icc bl bl⁻¹,
      |fvq_Lam P' Z (fvb_gcut p P₂ W) t R b α z y (fun f => Φ θ (fvq_win (1 - t) f))| <
        ε * fvq_Lam P' Z (fvb_gcut p P₂ W) t R b α z y (fun _ => 1))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∀ᶠ k in atTop, ∀ (M l : ℕ) (x₀ : List Sym) (θ : fvqc_Θ),
      fvqc_Adm (n k) win t R b α ν Sθ K₀ bl M l x₀ θ →
      |∫ X in fvf_A M l t R b α ν ∩ fvf_cyl (fvq_j0 M t) x₀, Φ θ (fvq_win (1 - t) (fvq_bp M X))
          ∂(mu p)| ≤ ε * (mu p (fvf_A M l t R b α ν ∩ fvf_cyl (fvq_j0 M t) x₀)).toReal := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  simp only [not_forall, not_le] at hne
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hne
  choose M l x θ hAdm hgt using hbad
  have hP := fun j => fvqc_Adm_props ht1.le ht2.le (hAdm j)
  have hnφ : Tendsto (fun j => n (φ j)) atTop atTop := hn.comp hφ.tendsto_atTop
  -- `M → ∞`
  have hMlow : ∀ j, lmin * (n (φ j) : ℝ) ≤ M j := by
    intro j
    obtain ⟨-, -, -, -, -, -, -, hθS, hlm, -⟩ := hP j
    have hl' := hSl _ hθS
    rw [hlm] at hl'
    rcases Nat.eq_zero_or_pos (n (φ j)) with h0 | hpos
    · rw [h0] at hl' ⊢; simp at hl'; linarith
    · have : (0 : ℝ) < n (φ j) := by exact_mod_cast hpos
      rw [le_div_iff₀ this] at hl'; linarith
  have hM : Tendsto M atTop atTop := by
    have h1 : Tendsto (fun j => lmin * (n (φ j) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hnφ).const_mul_atTop hl
    exact tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono hMlow h1)
  -- compactness
  set u : ℕ → ((ℝ × ℝ) × ℝ) × fvqc_Θ := fun j =>
    ((((fvq_h (x j) : ℝ) / Real.sqrt (M j), (fvq_c (x j) : ℝ) / Real.sqrt (M j)),
      (l j : ℝ) / Real.sqrt (M j)), θ j) with hu
  have hmem : ∀ j, u j ∈ (K₀ ×ˢ Icc bl bl⁻¹) ×ˢ Sθ := fun j => by
    obtain ⟨-, -, -, hz, hy1, hy2, -, hθS, -⟩ := hP j
    exact ⟨⟨hz, hy1, hy2⟩, hθS⟩
  obtain ⟨⟨⟨z, y⟩, θ₀⟩, ⟨⟨hzK, hyI⟩, hθ₀S⟩, φ₂, hφ₂, hlim₂⟩ :=
    ((hK₀.prod isCompact_Icc).prod hSθ).tendsto_subseq hmem
  have hz : Tendsto (fun k => ((fvq_h (x (φ₂ k)) : ℝ) / Real.sqrt (M (φ₂ k)),
      (fvq_c (x (φ₂ k)) : ℝ) / Real.sqrt (M (φ₂ k)))) atTop (𝓝 z) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hlim₂
  have hy : Tendsto (fun k => (l (φ₂ k) : ℝ) / Real.sqrt (M (φ₂ k))) atTop (𝓝 y) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hlim₂
  have hθ : Tendsto (fun k => θ (φ₂ k)) atTop (𝓝 θ₀) :=
    continuous_snd.continuousAt.tendsto.comp hlim₂
  have hNk : Tendsto (fun k => M (φ₂ k)) atTop atTop := hM.comp hφ₂.tendsto_atTop
  have hby : b < y := hbl.trans_le hyI.1
  have hyb : y < b⁻¹ := hyI.2.trans_lt ((inv_lt_inv₀ (hb.trans hbl) hb).2 hbl)
  obtain ⟨hz1, hz2⟩ := hK₀D z hzK
  -- the two limits
  have hT1 := hCAT t R b α ν ht1 ht2 hR hb hb1 hα hαR hν1 hν2 fvqc_Θ Φ hΦc hΦb hΦl
    (fun k => M (φ₂ k)) (fun k => x (φ₂ k)) (fun k => l (φ₂ k)) (fun k => θ (φ₂ k)) θ₀ z y hNk hθ
    (fun k => (hP (φ₂ k)).1) (fun k => (hP (φ₂ k)).2.1) (fun k => (hP (φ₂ k)).2.2.1) hz hz1 hz2 hy
    hby hyb (fun k => (hP (φ₂ k)).2.2.2.2.2.2.1)
  have hT0 := hCAT t R b α ν ht1 ht2 hR hb hb1 hα hαR hν1 hν2 fvqc_Θ (fun _ _ => (1 : ℝ))
    continuous_const ⟨1, fun _ _ => by norm_num⟩ (fun _ _ _ _ => rfl)
    (fun k => M (φ₂ k)) (fun k => x (φ₂ k)) (fun k => l (φ₂ k)) (fun k => θ (φ₂ k)) θ₀ z y hNk hθ
    (fun k => (hP (φ₂ k)).1) (fun k => (hP (φ₂ k)).2.1) (fun k => (hP (φ₂ k)).2.2.1) hz hz1 hz2 hy
    hby hyb (fun k => (hP (φ₂ k)).2.2.2.2.2.2.1)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hT0
  -- pass to the limit in the bad inequality
  have hle : ∀ k, ε * ((M (φ₂ k) : ℝ) ^ (3 / 2 : ℝ) *
      ((mu p).real (fvf_A (M (φ₂ k)) (l (φ₂ k)) t R b α ν ∩
          fvf_cyl (fvq_j0 (M (φ₂ k)) t) (x (φ₂ k))) /
        (mu p (fvf_cyl (fvq_j0 (M (φ₂ k)) t) (x (φ₂ k)))).toReal)) ≤
      |(M (φ₂ k) : ℝ) ^ (3 / 2 : ℝ) *
        ((∫ X in fvf_A (M (φ₂ k)) (l (φ₂ k)) t R b α ν ∩ fvf_cyl (fvq_j0 (M (φ₂ k)) t) (x (φ₂ k)),
            Φ (θ (φ₂ k)) (fvq_win (1 - t) (fvq_bp (M (φ₂ k)) X)) ∂(mu p)) /
          (mu p (fvf_cyl (fvq_j0 (M (φ₂ k)) t) (x (φ₂ k)))).toReal)| := by
    intro k
    have hg := (hgt (φ₂ k)).le
    set c := (M (φ₂ k) : ℝ) ^ (3 / 2 : ℝ) /
      (mu p (fvf_cyl (fvq_j0 (M (φ₂ k)) t) (x (φ₂ k)))).toReal with hc
    have hc0 : 0 ≤ c := by positivity
    have e1 : ∀ v : ℝ, (M (φ₂ k) : ℝ) ^ (3 / 2 : ℝ) *
        (v / (mu p (fvf_cyl (fvq_j0 (M (φ₂ k)) t) (x (φ₂ k)))).toReal) = c * v := fun v => by
      rw [hc]; ring
    rw [e1, e1, abs_mul, abs_of_nonneg hc0, measureReal_def]
    nlinarith
  have hlimle := le_of_tendsto_of_tendsto' (hT0.const_mul ε) hT1.abs hle
  have := hlim θ₀ hθ₀S z hzK y hyI
  linarith

end FV
