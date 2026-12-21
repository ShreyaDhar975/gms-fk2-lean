import FV.Open52C6

/-!
# FV §15 (`fvf_Core52`), part C7: (C-III) the decomposition over cells

Source: `source/finite_volume_proof_reviewed.tex` l.5395–5420 ("Conditioning on the exterior").

The regular event is the disjoint union of the cells `fvqc_Gc h a b l x₀ d`: fixed direction,
interval, boundary length, embedded prefix `x₀` (the first `j₀ = ⌊(1-t)M⌋` backwards letters of
the colour-normalized interior) and exterior walk value `d = D(a-1)`. On a cell, `θ` is constant
(`fvqc_theta_eq_thetaE`), and the cell is `T ∩ {fvqc_emb h b X ∈ K}` with `T` measurable with
respect to the exterior coordinates and `K = A_M^ℓ ∩ cyl(x₀)` (`fvqc_cell_inv`). Independence of
interior and exterior coordinates and invariance of `μ` under `fvqc_emb` give
`∫_{cell} Ξ dμ = μ(T) ∫_{A_M^ℓ ∩ cyl(x₀)} Φ(θ, win(bp)) dμ`, `μ(cell) = μ(T) μ(A_M^ℓ ∩ cyl(x₀))`.

* `fvqc_cell_bound`: the bound on one cell.
* **`fvqc_decomp`** (C-III).
* `fvqc_Adm_props`: every admissible cell satisfies the hypotheses of `fvqb_StmtCAT2` on the
  prefix (`G_pre`, `F_j ≤ M^ν/2`, `(H,C)(x₀)/√M ∈ K₀`, `ℓ/√M ∈ [bl, bl⁻¹]`, parity,
  `μ(A_M^ℓ ∩ cyl) > 0`, `θ ∈ Sθ`, `M = (b-a)`, ...).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

/-- A cell of the regular event. -/
def fvqc_Gc (n : ℕ) (win : ℝ × ℝ × ℝ) (t R b α ν : ℝ) (Sθ : Set fvqc_Θ) (K₀ : Set (ℝ × ℝ))
    (bl : ℝ) (h : Bool) (a b' : ℤ) (l : ℕ) (x₀ : List Sym) (d : ℤ × ℤ) : Set Seq :=
  fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l ∩
    {X | Sheffield.segment (fvqc_emb h b' X) (-(fvq_j0 (b' - a).toNat t : ℤ)) (-1) = x₀} ∩
    {X | fvqc_dpair X (a - 1) = d}

/-- Index type of the cells. -/
abbrev fvqc_ι : Type := Bool × ℤ × ℤ × ℕ × List Sym × (ℤ × ℤ)

/-- The cells as a family indexed by `fvqc_ι`. -/
def fvqc_G (n : ℕ) (win : ℝ × ℝ × ℝ) (t R b α ν : ℝ) (Sθ : Set fvqc_Θ) (K₀ : Set (ℝ × ℝ))
    (bl : ℝ) (c : fvqc_ι) : Set Seq :=
  fvqc_Gc n win t R b α ν Sθ K₀ bl c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2

section Cells

variable {n : ℕ} {win : ℝ × ℝ × ℝ} {t R b α ν : ℝ} {Sθ : Set fvqc_Θ} {K₀ : Set (ℝ × ℝ)} {bl : ℝ}

lemma fvqc_Reg_eq_iUnion :
    fvqc_Reg n win t R b α ν Sθ K₀ bl = ⋃ c : fvqc_ι, fvqc_G n win t R b α ν Sθ K₀ bl c := by
  ext X
  simp only [fvqc_Reg, fvqc_G, fvqc_Gc, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h, a, b', l, hX⟩
    exact ⟨⟨h, a, b', l, Sheffield.segment (fvqc_emb h b' X) (-(fvq_j0 (b' - a).toNat t : ℤ)) (-1),
      fvqc_dpair X (a - 1)⟩, ⟨hX, rfl⟩, rfl⟩
  · rintro ⟨c, ⟨hX, -⟩, -⟩
    exact ⟨_, _, _, _, hX⟩

lemma fvqc_G_disjoint (hn : 1 ≤ n) (hw : fvt_WinOK win) :
    Pairwise (Function.onFun Disjoint (fvqc_G n win t R b α ν Sθ K₀ bl)) := by
  rintro ⟨h, a, b', l, x₀, d⟩ ⟨h', a', b'', l', x₀', d'⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro X ⟨⟨hX, hx⟩, hd⟩ ⟨⟨hX', hx'⟩, hd'⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := fvqc_sel_unique hn hw hX.1 hX'.1
  simp only [mem_ofPred_eq] at hx hx' hd hd'
  exact hne (by rw [← hx, ← hx', ← hd, ← hd'])

lemma fvqc_meas_Gc (ht : 0 ≤ t) (h : Bool) (a b' : ℤ) (l : ℕ) (x₀ : List Sym) (d : ℤ × ℤ) :
    MeasurableSet (fvqc_Gc n win t R b α ν Sθ K₀ bl h a b' l x₀ d) := by
  refine ((fvqc_meas_RegCell ht h a b' l).inter ?_).inter
    (fvqc_meas_dpair _ (measurableSet_singleton d))
  change MeasurableSet {X | fvqc_emb h b' X ∈
    {X' : Seq | Sheffield.segment X' (-(fvq_j0 (b' - a).toNat t : ℤ)) (-1) = x₀}}
  apply fvqc_meas_embSet (a := a)
  intro X X' hag hX
  have hj := fvqc_j0_le (M := (b' - a).toNat) ht
  simp only [mem_ofPred_eq] at hX ⊢
  rw [← hX]
  exact (fve_segment_congr fun i h1 h2 => hag i (by omega) h2).symm

end Cells

/-- **The bound on one cell.** -/
theorem fvqc_cell_bound (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) {win : ℝ × ℝ × ℝ}
    (hw : fvt_WinOK win) {t R b α ν : ℝ} (ht0 : 0 ≤ t) {Sθ : Set fvqc_Θ} {K₀ : Set (ℝ × ℝ)}
    {bl : ℝ} (Φ : fvqc_Θ → PathL → ℝ) {C : ℝ} (hΦC : ∀ θ f, |Φ θ f| ≤ C)
    (Ξ : Seq → ℝ)
    (hΞ : ∀ (h : Bool) (a b' : ℤ) (l : ℕ), ∀ᵐ X ∂(mu p),
      X ∈ fvqc_RegCell n win t R b α ν Sθ K₀ bl h a b' l →
        Ξ X = Φ (fvqc_theta n h a b' X) (fvq_win (1 - t) (fvq_bp (b' - a).toNat (fvqc_emb h b' X))))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcell : ∀ (M l : ℕ) (x₀ : List Sym) (θ : fvqc_Θ),
      fvqc_Adm n win t R b α ν Sθ K₀ bl M l x₀ θ →
      |∫ X in fvf_A M l t R b α ν ∩ fvf_cyl (fvq_j0 M t) x₀, Φ θ (fvq_win (1 - t) (fvq_bp M X))
          ∂(mu p)| ≤ ε * (mu p (fvf_A M l t R b α ν ∩ fvf_cyl (fvq_j0 M t) x₀)).toReal)
    (h : Bool) (a b' : ℤ) (l : ℕ) (x₀ : List Sym) (d : ℤ × ℤ) :
    |∫ X in fvqc_Gc n win t R b α ν Sθ K₀ bl h a b' l x₀ d, Ξ X ∂(mu p)| ≤
      ε * (mu p (fvqc_Gc n win t R b α ν Sθ K₀ bl h a b' l x₀ d)).toReal := by
  set G := fvqc_Gc n win t R b α ν Sθ K₀ bl h a b' l x₀ d with hGdef
  have hGm : MeasurableSet G := fvqc_meas_Gc ht0 h a b' l x₀ d
  by_cases hex : ∃ X0 ∈ G, ∀ k, Y X0 k ≠ .flex
  swap
  · -- `G` is null
    push Not at hex
    have hnull : mu p {X | ¬ ∀ k, Y X k ≠ .flex} = 0 := ae_iff.1 (VC.ae_NF p)
    have h0 : mu p G = 0 := by
      refine measure_mono_null (fun X hG => ?_) hnull
      intro hNF
      obtain ⟨k, hk⟩ := hex X hG
      exact hNF k hk
    rw [Measure.restrict_eq_zero.2 h0, h0]
    simp
  obtain ⟨X0, hX0G, hX0NF⟩ := hex
  obtain ⟨⟨hX0c, hX0x⟩, hX0d⟩ := hX0G
  simp only [mem_ofPred_eq] at hX0x hX0d
  have hX0c' := hX0c
  obtain ⟨hS0, -, -, hA0, hP0, -, -⟩ := hX0c'
  obtain ⟨-, -, hM0, -, ha1, hwin0, -, -, -⟩ := fvqc_sel_props hS0
  have hab : a < b' := hM0.1
  set M := (b' - a).toNat with hMdef
  set j₀ := fvq_j0 M t with hj₀
  have hj₀M : j₀ ≤ M := fvqc_j0_le ht0
  -- the parameter on the cell
  set θc := fvqc_thetaE n h a b' l X0 with hθc
  have hθ : ∀ X ∈ G, (∀ k, Y X k ≠ .flex) → fvqc_theta n h a b' X = θc := by
    intro X hX hNF
    obtain ⟨⟨hX', -⟩, hXd⟩ := hX
    simp only [mem_ofPred_eq] at hXd
    rw [fvqc_theta_eq_thetaE hab hX'.2.2.2.1.1.1 hNF]
    simp only [fvqc_thetaE, hθc, hXd, hX0d]
  -- the interior set
  set K : Set Seq := fvf_A M l t R b α ν ∩ fvf_cyl j₀ x₀ with hK
  have hKcongr : ∀ X X' : Seq, (∀ i, -(M : ℤ) ≤ i → i ≤ -1 → X i = X' i) → X ∈ K → X' ∈ K := by
    intro X X' hag ⟨hA, hc⟩
    refine ⟨fvqc_A_congr hag hA, ?_⟩
    simp only [fvf_cyl, mem_ofPred_eq] at hc ⊢
    rw [← hc]
    exact (fve_segment_congr fun i h1 h2 => hag i (by omega) h2).symm
  have hKm : MeasurableSet {X | fvqc_emb h b' X ∈ K} := fvqc_meas_embSet hKcongr
  -- the prefix conditions hold on the whole cylinder
  have hPcyl : ∀ X', X' ∈ fvf_cyl j₀ x₀ → fvqc_prefOK M t ν K₀ X' := by
    intro X' hX'
    simp only [fvf_cyl, mem_ofPred_eq] at hX'
    exact fvqc_prefOK_congr (hX0x.trans hX'.symm) hP0
  -- the exterior set
  set I : Set ℤ := ((Finset.Ico a b' : Finset ℤ) : Set ℤ) with hI
  let ρ : Seq → Seq := fun X i => if a ≤ i ∧ i < b' then X0 i else X i
  have hρ : Measurable[fvqb_sig Iᶜ] ρ := by
    refine @measurable_pi_lambda _ _ _ (fvqb_sig Iᶜ) _ _ (fun i => ?_)
    by_cases hi : a ≤ i ∧ i < b'
    · simp only [ρ, hi, and_self, ↓reduceIte]
      exact @measurable_const _ _ _ (fvqb_sig Iᶜ) _
    · simp only [ρ, hi, ↓reduceIte]
      exact fvqb_coord_meas (S := Iᶜ) (by simpa [hI] using hi)
  set T := ρ ⁻¹' G with hT
  have hTm : MeasurableSet[fvqb_sig Iᶜ] T := hρ hGm
  have hρext : ∀ X, ∀ i, (i < a ∨ b' ≤ i) → ρ X i = X i := fun X i hi => by
    simp only [ρ, show ¬(a ≤ i ∧ i < b') by omega, ↓reduceIte]
  have hρemb : ∀ X, ∀ i, -(M : ℤ) ≤ i → i ≤ -1 → fvqc_emb h b' (ρ X) i = fvqc_emb h b' X0 i := by
    intro X i h1 h2
    rw [fvqc_emb_apply, fvqc_emb_apply, fvqc_sw_apply, fvqc_sw_apply]
    simp only [ρ, show a ≤ i + b' ∧ i + b' < b' by omega, and_self, ↓reduceIte]
  -- invariance of the cell
  have hinv : ∀ X X', X ∈ G → (∀ i, (i < a ∨ b' ≤ i) → X' i = X i) →
      fvqc_emb h b' X' ∈ K → X' ∈ G := by
    intro X X' hX hext ⟨hA', hc'⟩
    obtain ⟨⟨hXc, -⟩, hXd⟩ := hX
    simp only [fvf_cyl, mem_ofPred_eq] at hc' hXd
    refine ⟨⟨fvqc_cell_inv hn hw hXc hext hA' (hPcyl _ hc'), hc'⟩, ?_⟩
    simp only [mem_ofPred_eq]
    rw [← hXd]
    exact fvqc_dpair_congr (c := a - 1) (fun i hi => hext i (Or.inl (by omega))) (by omega) le_rfl
  have hX0K : fvqc_emb h b' X0 ∈ K := ⟨hA0, hX0x⟩
  have hGT : G = T ∩ {X | fvqc_emb h b' X ∈ K} := by
    ext X
    constructor
    · intro hX
      refine ⟨hinv X (ρ X) hX (hρext X) (hKcongr _ _ (fun i h1 h2 => (hρemb X i h1 h2).symm) hX0K),
        ?_⟩
      obtain ⟨⟨hXc, hXx⟩, -⟩ := hX
      exact ⟨hXc.2.2.2.1, hXx⟩
    · rintro ⟨hXT, hXK⟩
      exact hinv (ρ X) X hXT (fun i hi => (hρext X i hi).symm) hXK
  have hKmeas : MeasurableSet K := by
    apply IS.DepOn.measurableSet (T := Finset.Icc (-(M : ℤ)) (-1))
    intro X X' hag
    have e : ∀ i, -(M : ℤ) ≤ i → i ≤ -1 → X i = X' i := fun i h1 h2 =>
      hag i (Finset.mem_Icc.2 ⟨h1, h2⟩)
    exact ⟨hKcongr _ _ e, hKcongr _ _ fun i h1 h2 => (e i h1 h2).symm⟩
  -- the key identity
  have key : ∀ (F : Seq → ℝ) (CF : ℝ), (∀ X, |F X| ≤ CF) →
      (∀ X X' : Seq, (∀ i, -(M : ℤ) ≤ i → i ≤ -1 → X i = X' i) → X ∈ K → F X = F X') →
      ∫ X in G, F (fvqc_emb h b' X) ∂(mu p) = (mu p T).toReal * ∫ X in K, F X ∂(mu p) := by
    intro F CF hFC hFdep
    set gF : Seq → ℝ := fun X => K.indicator F (fvqc_emb h b' X) with hgF
    have hKF : ∀ X X' : Seq, (∀ i, -(M : ℤ) ≤ i → i ≤ -1 → X i = X' i) →
        K.indicator F X = K.indicator F X' := by
      intro X X' e
      simp only [Set.indicator]
      by_cases hXK : X ∈ K
      · rw [if_pos hXK, if_pos (hKcongr _ _ e hXK), hFdep X X' e hXK]
      · rw [if_neg hXK, if_neg (fun h' => hXK (hKcongr _ _ (fun i h1 h2 => (e i h1 h2).symm) h'))]
    have hgdep : ∀ X X' : Seq, (∀ i ∈ Finset.Ico a b', X i = X' i) → gF X = gF X' :=
      fun X X' hag => hKF _ _ (fvqc_emb_agree hag)
    have hgm : Measurable[fvqb_sig I] gF := fvqc_measT _ gF hgdep
    have hgC : ∀ X, |gF X| ≤ CF := by
      intro X; simp only [hgF, Set.indicator]; split_ifs
      · exact hFC _
      · simpa using (abs_nonneg _).trans (hFC (fun _ => .flex))
    have hKind : AEStronglyMeasurable (K.indicator F) (mu p) := by
      refine (fvqb_meas_dep (Finset.Icc (-(M : ℤ)) (-1)) (K.indicator F) ?_).aestronglyMeasurable
      intro X X' hag
      exact hKF _ _ fun i h1 h2 => hag i (Finset.mem_Icc.2 ⟨h1, h2⟩)
    rw [hGT, ← setIntegral_indicator hKm]
    have e1 : ∫ X in T, {X | fvqc_emb h b' X ∈ K}.indicator (fun X => F (fvqc_emb h b' X)) X
        ∂(mu p) = ∫ X in T, gF X ∂(mu p) := by
      refine setIntegral_congr_fun (fvqb_sig_le _ _ hTm) fun X _ => ?_
      simp only [hgF, Set.indicator, mem_ofPred_eq]
      split_ifs <;> rfl
    rw [e1, fvqc_indep_integral p hTm gF hgm hgC]
    congr 1
    have hmp := fvqc_mp_emb p h b'
    simp only [hgF]
    rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hKind), hmp.map_eq,
      integral_indicator hKmeas]
  set Ψ : Seq → ℝ := fun X' => Φ θc (fvq_win (1 - t) (fvq_bp M X')) with hΨ
  have hΨdep : ∀ X X' : Seq, (∀ i, -(M : ℤ) ≤ i → i ≤ -1 → X i = X' i) → X ∈ K → Ψ X = Ψ X' := by
    intro X X' e hXK
    simp only [hΨ]; rw [fvqc_bp_congr hXK.1.1.1 e]
  -- `∫_G Ξ = μ(T) ∫_K Ψ`
  have hint : ∫ X in G, Ξ X ∂(mu p) = (mu p T).toReal * ∫ X in K, Ψ X ∂(mu p) := by
    rw [← key Ψ C (fun X => hΦC _ _) hΨdep]
    refine setIntegral_congr_ae hGm ?_
    filter_upwards [hΞ h a b' l, VC.ae_NF p] with X hX hNF hXG
    rw [hX hXG.1.1, hθ X hXG hNF]
  have hmeas : (mu p G).toReal = (mu p T).toReal * (mu p K).toReal := by
    have := key (fun _ => 1) 1 (fun _ => by simp) (fun _ _ _ _ => rfl)
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
      at this
    exact this
  -- the cell estimate
  have hadm : fvqc_Adm n win t R b α ν Sθ K₀ bl M l x₀ θc := by
    refine ⟨h, a, b', X0, hX0c, hX0NF, rfl, hX0x.symm, ?_⟩
    rw [hθc, fvqc_theta_eq_thetaE hab hA0.1.1 hX0NF]
  have hc := hcell M l x₀ θc hadm
  rw [hint, hmeas, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (mu p T).toReal * |∫ X in K, Ψ X ∂(mu p)|
      ≤ (mu p T).toReal * (ε * (mu p K).toReal) :=
        mul_le_mul_of_nonneg_left hc ENNReal.toReal_nonneg
    _ = ε * ((mu p T).toReal * (mu p K).toReal) := by ring

end FV
