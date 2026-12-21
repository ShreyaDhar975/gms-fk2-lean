import FV.Open52C7

/-!
# FV §15 (`fvf_Core52`), part C8: (C-III) the decomposition theorem

**`fvqc_decomp`.** Let `Ξ` be bounded measurable, and suppose that on each cell of the regular
event, `μ`-a.s., `Ξ X = Φ(θ(X), win(bp(emb X)))` with `θ = fvqc_theta`. If every admissible cell
`(M, ℓ, x₀, θ)` (`fvqc_Adm`) satisfies the cell estimate
`|∫_{A_M^ℓ ∩ cyl(x₀)} Φ(θ, win(bp)) dμ| ≤ ε μ(A_M^ℓ ∩ cyl(x₀))`, then
`|E_{ℚₙ}[Ξ ; Reg_n]| ≤ ε ℚₙ(Reg_n)`.

**`fvqc_Adm_props`.** An admissible cell satisfies all the prefix hypotheses of `fvqb_StmtCAT2`
(`x₀` has length `j₀`; every word of `cyl(x₀)` is in `G_pre` and has `F_j ≤ M^ν/2` for
`j ≤ j₀`), and `(H,C)(x₀)/√M ∈ K₀`, `ℓ/√M ∈ [bl, bl⁻¹]`, `M ≡ ℓ+1 (mod 2)`, `θ ∈ Sθ`,
`θ.λ = M/n`, `A_M^ℓ ∩ cyl(x₀) ≠ ∅`, `1 ≤ M`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

lemma fvqc_Reg_sub_empty {n : ℕ} {win : ℝ × ℝ × ℝ} {t R b α ν : ℝ} {Sθ : Set fvqc_Θ}
    {K₀ : Set (ℝ × ℝ)} {bl : ℝ} : fvqc_Reg n win t R b α ν Sθ K₀ bl ⊆ EmptyEvent n := by
  intro X hX
  simp only [fvqc_Reg, mem_iUnion] at hX
  obtain ⟨_, _, _, _, hX⟩ := hX
  exact hX.2.1

lemma fvqc_meas_Reg {n : ℕ} {win : ℝ × ℝ × ℝ} {t R b α ν : ℝ} (ht : 0 ≤ t) {Sθ : Set fvqc_Θ}
    {K₀ : Set (ℝ × ℝ)} {bl : ℝ} : MeasurableSet (fvqc_Reg n win t R b α ν Sθ K₀ bl) := by
  unfold fvqc_Reg
  exact MeasurableSet.iUnion fun h => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b' =>
    MeasurableSet.iUnion fun l => fvqc_meas_RegCell ht h a b' l

/-- **(C-III) The decomposition theorem.** -/
theorem fvqc_decomp (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) {win : ℝ × ℝ × ℝ}
    (hw : fvt_WinOK win) {t R b α ν : ℝ} (ht0 : 0 ≤ t) {Sθ : Set fvqc_Θ} {K₀ : Set (ℝ × ℝ)}
    {bl : ℝ} (Φ : fvqc_Θ → PathL → ℝ) {C : ℝ} (hΦC : ∀ θ f, |Φ θ f| ≤ C)
    (Ξ : Seq → ℝ) (hΞm : Measurable Ξ) {CΞ : ℝ} (hΞC : ∀ X, |Ξ X| ≤ CΞ)
    (hΞ : ∀ (h : Bool) (a b' : ℤ) (l : ℕ), ∀ᵐ X ∂(mu p),
      X ∈ fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l →
        Ξ X = Φ (fvqc_theta n h a b' X) (fvq_win (1 - t) (fvq_bp (b' - a).toNat (fvqc_emb h b' X))))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcell : ∀ (M l : ℕ) (x₀ : List Sym) (θ : fvqc_Θ),
      fvqc_Adm n win t R b α ν Sθ K₀ bl M l x₀ θ →
      |∫ X in fvf_A M l t R b α ν ∩ fvf_cyl (fvq_j0 M t) x₀, Φ θ (fvq_win (1 - t) (fvq_bp M X))
          ∂(mu p)| ≤ ε * (mu p (fvf_A M l t R b α ν ∩ fvf_cyl (fvq_j0 M t) x₀)).toReal) :
    |∫ X in fvqc_Reg n win t R b α ν Sθ K₀ bl, Ξ X ∂(fvt_Q p n)| ≤
      ε * (fvt_Q p n (fvqc_Reg n win t R b α ν Sθ K₀ bl)).toReal := by
  set Reg := fvqc_Reg n win t R b α ν Sθ K₀ bl with hReg
  set G := fvqc_G n win t R b α ν Sθ K₀ bl with hG
  have hGm : ∀ c, MeasurableSet (G c) := fun c => fvqc_meas_Gc ht0 _ _ _ _ _ _
  have hGd := fvqc_G_disjoint (t := t) (R := R) (b := b) (α := α) (ν := ν) (Sθ := Sθ) (K₀ := K₀)
    (bl := bl) hn hw
  have hU : Reg = ⋃ c, G c := fvqc_Reg_eq_iUnion
  have hint : IntegrableOn Ξ (⋃ c, G c) (mu p) :=
    (Integrable.of_bound hΞm.aestronglyMeasurable CΞ
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hΞC X)).integrableOn
  have hint1 : IntegrableOn (fun _ => (1 : ℝ)) (⋃ c, G c) (mu p) :=
    (integrable_const (1 : ℝ)).integrableOn
  have hS := hasSum_integral_iUnion hGm hGd hint
  have hS1 := (hasSum_integral_iUnion hGm hGd hint1).mul_left ε
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    at hS1
  have hcellb : ∀ c, |∫ X in G c, Ξ X ∂(mu p)| ≤ ε * (mu p (G c)).toReal := fun c =>
    fvqc_cell_bound p hn hw ht0 Φ hΦC Ξ hΞ hε hcell _ _ _ _ _ _
  have hμ : |∫ X in Reg, Ξ X ∂(mu p)| ≤ ε * (mu p Reg).toReal := by
    rw [hU]
    refine abs_le.2 ⟨?_, ?_⟩
    · have := hasSum_le (fun c => (abs_le.1 (hcellb c)).1) hS1.neg hS
      linarith
    · exact hasSum_le (fun c => (abs_le.1 (hcellb c)).2) hS hS1
  -- passage to `ℚₙ`
  have hE := fve_ep_meas_empty n
  have hRm : MeasurableSet Reg := fvqc_meas_Reg ht0
  have hsub : Reg ⊆ EmptyEvent n := fvqc_Reg_sub_empty
  have hQint : ∫ X in Reg, Ξ X ∂(fvt_Q p n) =
      ((mu p (EmptyEvent n))⁻¹).toReal * ∫ X in Reg, Ξ X ∂(mu p) := by
    rw [fvt_Q, ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict hRm, Set.inter_eq_left.2 hsub, smul_eq_mul]
  have hQmeas : fvt_Q p n Reg = (mu p (EmptyEvent n))⁻¹ * mu p Reg := by
    rw [fvt_Q, cond_apply hE, Set.inter_eq_right.2 hsub]
  rw [hQint, hQmeas, ENNReal.toReal_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc ((mu p (EmptyEvent n))⁻¹).toReal * |∫ X in Reg, Ξ X ∂(mu p)|
      ≤ ((mu p (EmptyEvent n))⁻¹).toReal * (ε * (mu p Reg).toReal) :=
        mul_le_mul_of_nonneg_left hμ ENNReal.toReal_nonneg
    _ = ε * (((mu p (EmptyEvent n))⁻¹).toReal * (mu p Reg).toReal) := by ring

/-- **Admissible cells satisfy the prefix hypotheses of `fvqb_StmtCAT2`.** -/
theorem fvqc_Adm_props {n : ℕ} {win : ℝ × ℝ × ℝ} {t R b α ν : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1)
    {Sθ : Set fvqc_Θ} {K₀ : Set (ℝ × ℝ)} {bl : ℝ} {M l : ℕ} {x₀ : List Sym} {θ : fvqc_Θ}
    (hA : fvqc_Adm n win t R b α ν Sθ K₀ bl M l x₀ θ) :
    x₀.length = fvq_j0 M t ∧
      (∀ X ∈ fvf_cyl (fvq_j0 M t) x₀, X ∈ fvq_Gpre M t b α ν) ∧
      (∀ X ∈ fvf_cyl (fvq_j0 M t) x₀, ∀ j ≤ fvq_j0 M t, (fvf_F X j : ℝ) ≤ (M : ℝ) ^ ν / 2) ∧
      ((fvq_h x₀ : ℝ) / Real.sqrt M, (fvq_c x₀ : ℝ) / Real.sqrt M) ∈ K₀ ∧
      bl ≤ (l : ℝ) / Real.sqrt M ∧ (l : ℝ) / Real.sqrt M ≤ bl⁻¹ ∧
      M % 2 = (l + 1) % 2 ∧ θ ∈ Sθ ∧ θ.2.1 = (M : ℝ) / n ∧ 1 ≤ M ∧
      (fvf_A M l t R b α ν ∩ fvf_cyl (fvq_j0 M t) x₀).Nonempty := by
  obtain ⟨h, a, b', X, hX, hNF, rfl, rfl, rfl⟩ := hA
  obtain ⟨hS, -, hθ, hAX, hP, hl1, hl2⟩ := hX
  have hab : a < b' := (fvqc_sel_props hS).2.2.1.1
  set M := (b' - a).toNat with hMdef
  set X' := fvqc_emb h b' X with hX'
  have hcyl : X' ∈ fvf_cyl (fvq_j0 M t) (Sheffield.segment X' (-(fvq_j0 M t : ℤ)) (-1)) := rfl
  have hGp : X' ∈ fvq_Gpre M t b α ν := fvqc_Gpre_of_A ht1 hAX
  refine ⟨?_, fun Z hZ => fvqc_Gpre_congr (hZ.symm ▸ rfl) hGp, fun Z hZ => ?_, hP.1, hl1, hl2,
    fvqc_parity_of_hatE hAX.1.1, ?_, ?_, by omega, ⟨X', hAX, hcyl⟩⟩
  · rw [Sheffield.Proved.segment_length]; omega
  · exact (fvqc_prefOK_congr (by rw [hZ]) hP).2
  · rw [fvqc_theta_eq_thetaE hab hAX.1.1 hNF]; exact hθ
  · simp only [fvqc_theta]
    congr 1
    have : ((M : ℤ) : ℝ) = ((b' - a : ℤ) : ℝ) := by rw [hMdef]; congr 1; omega
    push_cast at this; rw [this]

end FV
