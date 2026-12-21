import FV.Open52B5

/-!
# FV §14–15 (`fvqb_CAT`), part 6: the discrete reduction

`fvqb_discrete_bound`: for one `N`, if eq. `bulk-local-weight` holds with error `ε` at `N`, then
`N^{3/2} E_μ[Φ(win bp) ; A_N^ℓ | x]` is within `R + 3Cε` of
`M = E[Φ(wint P2(x·X')) K̂(x·X')]`, where `R = E[osc(...) K̂(x·X')]` and `X'` is a fresh word.
Steps: resolution error (on `A`), tower property at `ρ` (`fvqb_tower`), eq. `bulk-local-weight`
on each history cylinder (`fvqb_fibre`), conditioning on the prefix (`fvqb_cond_integral`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_int_bdd {μ : Measure Seq} [IsFiniteMeasure μ] {f : Seq → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ X, |f X| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs]; exact hC X)

/-- The canonical sequence with a given history. -/
def fvqb_ext (N : ℕ) (b : ℕ × (fvqb_TN N → Sym)) : Seq :=
  Sheffield.Proved.IS.extT (fvqb_TN N) b.2

lemma fvqb_ext_pi {N : ℕ} {t α : ℝ} (X : Seq) {i : ℤ}
    (h1 : -(fvqb_rho N t α X : ℤ) ≤ i) (h2 : i ≤ -1) :
    fvqb_ext N (fvqb_pi N t α X) i = X i := by
  have hT : i ∈ fvqb_TN N := Finset.mem_Icc.2 ⟨by have := fvqb_rho_le N t α X; omega, h2⟩
  simp only [fvqb_ext, Sheffield.Proved.IS.extT, fvqb_pi, dif_pos hT, if_pos h1]

lemma fvqb_P2_ext {N : ℕ} {t α : ℝ} {X : Seq} (h : fvf_m N t + 1 ≤ fvqb_rho N t α X) :
    fvqb_P2 N t (fvqb_ext N (fvqb_pi N t α X)) = fvqb_P2 N t X := by
  apply fvqb_P2_congr
  intro j hj
  exact fvf_W_congr fun i h1 h2 => fvqb_ext_pi X (by omega) h2

set_option maxHeartbeats 1000000 in
theorem fvqb_discrete_bound {p : unitInterval} {G : ℝ → ℝ × ℝ → ℝ} {t R b α ν : ℝ} {N ℓ : ℕ}
    (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) {x : List Sym} (hxm : x.length ≤ fvf_m N t)
    (hmN : fvf_m N t + 1 ≤ N) (hcyl : mu p (fvf_cyl x.length x) ≠ 0)
    {φ : PathL → ℝ} (hφc : Continuous φ) {C : ℝ} (hC : ∀ f, |φ f| ≤ C)
    (hdep : ∀ f f' : PathL, (∀ r ≤ t, f r = f' r) → φ f = φ f')
    {Kmax : ℝ} (hK : ∀ X, |fvqb_Khat G N ℓ t R b α ν X| ≤ Kmax)
    {ε : ℝ} (hε : 0 < ε)
    (hLW : ∀ (r : ℕ) (s : List Sym), r < N →
      (∀ X ∈ fvf_cyl r s, fvf_ShieldHyp N t R b α ν r X) → mu p (fvf_cyl r s) ≠ 0 →
      |(N : ℝ) ^ (3 / 2 : ℝ) * ((mu p (fvf_A N ℓ t R b α ν ∩ fvf_cyl r s)).toReal /
          (mu p (fvf_cyl r s)).toReal) -
        fvf_K G α b (1 - r / N) (((fvf_c s : ℝ) - ℓ) / Real.sqrt N)| < ε) :
    |(N : ℝ) ^ (3 / 2 : ℝ) *
        ((∫ X in fvf_A N ℓ t R b α ν ∩ fvf_cyl x.length x,
            φ (fvq_win (1 - t) (fvq_bp N X)) ∂(mu p)) /
          (mu p (fvf_cyl x.length x)).toReal) -
      ∫ X', φ (fvqb_wint t (fvqb_P2 N t (fvqb_cat x X'))) *
        fvqb_Khat G N ℓ t R b α ν (fvqb_cat x X') ∂(mu p)| ≤
    (∫ X', fvqb_osc φ (((N : ℝ) ^ ν + 1) / Real.sqrt N)
        (fvqb_wint t (fvqb_P2 N t (fvqb_cat x X'))) *
        fvqb_Khat G N ℓ t R b α ν (fvqb_cat x X') ∂(mu p)) + 3 * C * ε := by
  set μ := mu p
  set E := fvf_cyl x.length x with hEdef
  set A := fvf_A N ℓ t R b α ν with hAdef
  set π := fvqb_pi N t α
  set δ : ℝ := ((N : ℝ) ^ ν + 1) / Real.sqrt N with hδdef
  set Ψ : Seq → ℝ := fun X => φ (fvqb_wint t (fvqb_P2 N t X)) with hΨdef
  set Ω : Seq → ℝ := fun X => fvqb_osc φ δ (fvqb_wint t (fvqb_P2 N t X)) with hΩdef
  set K : Seq → ℝ := fvqb_Khat G N ℓ t R b α ν with hKdef
  set gΨ : ℕ × (fvqb_TN N → Sym) → ℝ := fun b => Ψ (fvqb_ext N b)
  set gΩ : ℕ × (fvqb_TN N → Sym) → ℝ := fun b => Ω (fvqb_ext N b)
  set κ : Seq → ℝ := fun X => (μ (A ∩ E ∩ π ⁻¹' {π X})).toReal / (μ (E ∩ π ⁻¹' {π X})).toReal
  set N32 : ℝ := (N : ℝ) ^ (3 / 2 : ℝ)
  set a : ℝ := (μ E).toReal
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hδ0 : 0 ≤ δ := by positivity
  have ha : 0 < a := ENNReal.toReal_pos hcyl (measure_ne_top _ _)
  have hN32 : 0 ≤ N32 := by positivity
  have hEm : MeasurableSet E := fvqb_cyl_measurableSet x
  have hAm : MeasurableSet A := fvqb_A_meas N ℓ R b α ν ht2
  -- measurability and bounds
  have hagreeW : ∀ X X' : Seq, (∀ i ∈ fvqb_TN N, X i = X' i) →
      fvqb_P2 N t X = fvqb_P2 N t X' := fun X X' h =>
    fvqb_P2_congr fun j hj => fvqb_W_of_agree h j (by omega)
  have hΨm : Measurable Ψ := fvqb_meas_dep (fvqb_TN N) Ψ fun X X' h => by
    simp only [hΨdef, hagreeW X X' h]
  have hΩm : Measurable Ω := fvqb_meas_dep (fvqb_TN N) Ω fun X X' h => by
    simp only [hΩdef, hagreeW X X' h]
  have hKm : Measurable K := fvqb_meas_dep (fvqb_TN N) K fun X X' h =>
    (fvqb_Khat_agree G ht2 h).symm
  have hΨb : ∀ X, |Ψ X| ≤ C := fun X => hC _
  have hΩ0 : ∀ X, 0 ≤ Ω X := fun X => fvqb_osc_nonneg hC hδ0 _
  have hΩb : ∀ X, |Ω X| ≤ 2 * C := fun X => by
    rw [abs_of_nonneg (hΩ0 X)]; exact fvqb_osc_le hC hδ0 _
  have hBm : Measurable fun X => φ (fvq_win (1 - t) (fvq_bp N X)) :=
    hφc.measurable.comp ((fvqb_cont_win _).measurable.comp (fvqb_meas_bp N))
  -- (F1) resolution error on `A`
  have F1 : ∀ᵐ X ∂μ, X ∈ A → |φ (fvq_win (1 - t) (fvq_bp N X)) - Ψ X| ≤ Ω X := by
    filter_upwards [GMS.XA.ae_noflex p] with X hX hXA
    obtain ⟨hSH, hρN, hρm, hJ⟩ := fvqb_A_props ht1 ht2 hXA
    have hG := hSH.1
    rw [fvqb_Phi_win hdep ht2]
    apply fvqb_osc_ge hC
    have hJ' : ∀ j ≤ fvf_m N t + 1, (fvf_W X j).burgers = [] := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp [fvf_W_zero, Reduced.empty]
      · have hlt : ((fvf_m N t + 1 : ℕ) : ℕ∞) < fvf_J X := by
          rw [hJ]; exact_mod_cast (show fvf_m N t + 1 < N by omega)
        exact (fvf_J_lt_iff X _).1 hlt j h0 hj
    have hF' : ∀ j ≤ fvf_m N t + 1, (fvf_F X j : ℝ) ≤ (N : ℝ) ^ ν + 1 := by
      intro j hj
      rcases Nat.lt_or_ge j (fvf_m N t + 1) with h | h
      · have := hG.2.2.2.2.2 j (by omega); linarith
      · have hj' : j = fvf_m N t + 1 := by omega
        subst hj'
        have h1 := hG.2.2.2.2.2 (fvf_m N t) le_rfl
        have h2 : (fvf_F X (fvf_m N t + 1) : ℝ) ≤ fvf_F X (fvf_m N t) + 1 := by
          exact_mod_cast fvqb_cF_succ X (fvf_m N t)
        linarith
    exact fvqb_bp_P2 ht1 ht2 hmN hX hJ' hF'
  -- (F2) on `fvqb_SH`, `Ψ` and `Ω` are functions of the history
  have F2 : ∀ X, fvqb_SH N t R b α ν X → gΨ (π X) = Ψ X ∧ gΩ (π X) = Ω X := by
    intro X hX
    have h := fvqb_P2_ext (α := α) (fvqb_SH_m_lt ht1 ht2 hX)
    exact ⟨by simp only [gΨ, hΨdef, π, h], by simp only [gΩ, hΩdef, π, h]⟩
  have F5 : ∀ X, gΨ (π X) * K X = Ψ X * K X ∧ gΩ (π X) * K X = Ω X * K X := by
    intro X
    by_cases hX : fvqb_SH N t R b α ν X
    · rw [(F2 X hX).1, (F2 X hX).2]; exact ⟨rfl, rfl⟩
    · have : K X = 0 := by simp only [hKdef, fvqb_Khat, if_neg hX]
      simp [this]
  -- (F4) the local weight on each fibre
  have F4 : ∀ᵐ X ∂μ, X ∈ E → |N32 * κ X - K X| ≤ ε := by
    filter_upwards [fvqb_fibre_null μ π (fvqb_meas_pi N t α) E] with X hfib hXE
    have hfib' := hfib hXE
    by_cases hX : fvqb_SH N t R b α ν X
    · set r := fvqb_rho N t α X
      have hmr := fvqb_shield_m_le ht2 hX.1
      have hjr : x.length ≤ r := hxm.trans hmr
      have hfe := fvqb_fibre (N := N) (t := t) (α := α) hXE hjr
      have hκ : κ X = (μ (A ∩ fvf_cyl r (segment X (-(r : ℤ)) (-1)))).toReal /
          (μ (fvf_cyl r (segment X (-(r : ℤ)) (-1)))).toReal := by
        simp only [κ]; rw [Set.inter_assoc, hfe]
      have hcyl' : μ (fvf_cyl r (segment X (-(r : ℤ)) (-1))) ≠ 0 := by rw [← hfe]; exact hfib'
      have hall : ∀ X' ∈ fvf_cyl r (segment X (-(r : ℤ)) (-1)),
          fvf_ShieldHyp N t R b α ν r X' := by
        intro X' hX'
        simp only [fvf_cyl, Set.mem_ofPred_eq] at hX'
        exact fvqb_shield_congr ht2 (fvqb_W_of_seg hX'.symm) hX.1
      have hL := hLW r _ hX.2 hall hcyl'
      have hc : (fvf_c (segment X (-(r : ℤ)) (-1)) : ℝ) = fvf_C X r := rfl
      rw [hc] at hL
      have hKX : K X = fvf_K G α b (1 - (r : ℝ) / N) (((fvf_C X r : ℝ) - ℓ) / Real.sqrt N) := by
        simp only [hKdef, fvqb_Khat, if_pos hX]; rfl
      rw [hκ, hKX]; exact hL.le
    · have hempty : A ∩ E ∩ π ⁻¹' {π X} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun X'' hX'' => ?_
        obtain ⟨⟨hA, _⟩, hπ⟩ := hX''
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hπ
        have hSH'' := fvqb_A_SH ht1 ht2 hA
        obtain ⟨hr, hh⟩ := fvqb_pi_eq_iff.1 hπ
        apply hX
        refine ⟨?_, by rw [← hr]; exact hSH''.2⟩
        have hW : ∀ j ≤ fvqb_rho N t α X'', fvf_W X'' j = fvf_W X j := fun j hj =>
          fvf_W_congr fun i h1 h2 => hh i (by omega) h2
        rw [← hr]
        exact fvqb_shield_congr ht2 hW hSH''.1
      have hκ0 : κ X = 0 := by simp only [κ, hempty, measure_empty]; simp
      have hK0 : K X = 0 := by simp only [hKdef, fvqb_Khat, if_neg hX]
      rw [hκ0, hK0]; simp [hε.le]
  -- integrals over `A ∩ E`
  have hAE : MeasurableSet (A ∩ E) := hAm.inter hEm
  have hgΨb : ∀ b, |gΨ b| ≤ C := fun b => hΨb _
  have hgΩb : ∀ b, |gΩ b| ≤ 2 * C := fun b => hΩb _
  have hI2 : ∫ X in A ∩ E, Ψ X ∂μ = ∫ X in E, gΨ (π X) * κ X ∂μ := by
    rw [← fvqb_tower μ π (fvqb_meas_pi N t α) hEm hAm gΨ hgΨb]
    refine setIntegral_congr_fun hAE fun X hX => ?_
    exact ((F2 X (fvqb_A_SH ht1 ht2 hX.1)).1).symm
  have hI3 : ∫ X in A ∩ E, Ω X ∂μ = ∫ X in E, gΩ (π X) * κ X ∂μ := by
    rw [← fvqb_tower μ π (fvqb_meas_pi N t α) hEm hAm gΩ hgΩb]
    refine setIntegral_congr_fun hAE fun X hX => ?_
    exact ((F2 X (fvqb_A_SH ht1 ht2 hX.1)).2).symm
  have hI12 : |(∫ X in A ∩ E, φ (fvq_win (1 - t) (fvq_bp N X)) ∂μ) - ∫ X in A ∩ E, Ψ X ∂μ| ≤
      ∫ X in A ∩ E, Ω X ∂μ := by
    rw [← integral_sub (fvqb_int_bdd hBm (fun X => hC _)) (fvqb_int_bdd hΨm hΨb)]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
    · exact (fvqb_int_bdd (hBm.sub hΨm) (C := 2 * C) (fun X => by
        have h1 := hC (fvq_win (1 - t) (fvq_bp N X)); have h2 := hΨb X
        simp only [Pi.sub_apply]
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])).abs
    · exact fvqb_int_bdd hΩm hΩb
    · filter_upwards [ae_restrict_of_ae F1, ae_restrict_mem hAE] with X h1 h2
      exact h1 h2.1
  -- the `κ`-integrals against `K`
  have hgΨκm : Measurable fun X => gΨ (π X) :=
    (measurable_of_countable gΨ).comp (fvqb_meas_pi N t α)
  have hgΩκm : Measurable fun X => gΩ (π X) :=
    (measurable_of_countable gΩ).comp (fvqb_meas_pi N t α)
  have hκm : Measurable κ := by
    have : κ = (fun b => (μ (A ∩ E ∩ π ⁻¹' {b})).toReal / (μ (E ∩ π ⁻¹' {b})).toReal) ∘ π :=
      rfl
    rw [this]; exact (measurable_of_countable _).comp (fvqb_meas_pi N t α)
  have hκ0 : ∀ X, 0 ≤ κ X := fun X => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hκ1 : ∀ X, κ X ≤ 1 := by
    intro X
    apply div_le_one_of_le₀ _ ENNReal.toReal_nonneg
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_right))
  have hJ2 : |N32 * (∫ X in E, gΨ (π X) * κ X ∂μ) - ∫ X in E, gΨ (π X) * K X ∂μ| ≤
      C * ε * a := by
    rw [← integral_const_mul, ← integral_sub]
    · have hb : ∀ᵐ X ∂(μ.restrict E), |N32 * (gΨ (π X) * κ X) - gΨ (π X) * K X| ≤ C * ε := by
        filter_upwards [ae_restrict_of_ae F4, ae_restrict_mem hEm] with X h1 h2
        have e : N32 * (gΨ (π X) * κ X) - gΨ (π X) * K X = gΨ (π X) * (N32 * κ X - K X) := by
          ring
        rw [e, abs_mul]
        exact mul_le_mul (hgΨb _) (h1 h2) (abs_nonneg _) hC0
      refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono_ae ?_ (integrable_const (C * ε)) ?_).trans ?_
      · exact ((((hgΨκm.mul hκm).const_mul N32).sub (hgΨκm.mul hKm)).abs).aestronglyMeasurable
          |> fun h => Integrable.of_bound h (C * ε) (by
            filter_upwards [hb] with X hX; rw [Real.norm_eq_abs, abs_abs]; exact hX)
      · filter_upwards [hb] with X hX; exact hX
      · rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    · exact (fvqb_int_bdd ((hgΨκm.mul hκm).const_mul N32) (C := N32 * C) (fun X => by
        show |N32 * (gΨ (π X) * κ X)| ≤ _
        rw [abs_mul, abs_of_nonneg hN32, abs_mul, abs_of_nonneg (hκ0 X)]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul (hgΨb _) (hκ1 X) (hκ0 X) hC0).trans
          (by rw [mul_one])) hN32))
    · exact fvqb_int_bdd (hgΨκm.mul hKm) (C := C * Kmax) (fun X => by
        show |gΨ (π X) * K X| ≤ _
        rw [abs_mul]; exact mul_le_mul (hgΨb _) (hK X) (abs_nonneg _) hC0)
  have hJ3 : N32 * (∫ X in E, gΩ (π X) * κ X ∂μ) ≤
      (∫ X in E, gΩ (π X) * K X ∂μ) + 2 * C * ε * a := by
    rw [← integral_const_mul]
    have hint1 : Integrable (fun X => N32 * (gΩ (π X) * κ X)) (μ.restrict E) :=
      fvqb_int_bdd ((hgΩκm.mul hκm).const_mul N32) (C := N32 * (2 * C)) (fun X => by
        show |N32 * (gΩ (π X) * κ X)| ≤ _
        rw [abs_mul, abs_of_nonneg hN32, abs_mul, abs_of_nonneg (hκ0 X)]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul (hgΩb _) (hκ1 X) (hκ0 X)
          (by linarith)).trans (by rw [mul_one])) hN32)
    have hiA : Integrable (fun X => gΩ (π X) * K X) (μ.restrict E) :=
      fvqb_int_bdd (hgΩκm.mul hKm) (C := 2 * C * Kmax) (fun X => by
        show |gΩ (π X) * K X| ≤ _
        rw [abs_mul]; exact mul_le_mul (hgΩb _) (hK X) (abs_nonneg _) (by linarith))
    have hiB : Integrable (fun X => gΩ (π X) * ε) (μ.restrict E) :=
      fvqb_int_bdd (hgΩκm.mul_const ε) (C := 2 * C * ε) (fun X => by
        show |gΩ (π X) * ε| ≤ _
        rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_right (hgΩb _) hε.le)
    have hint2 : Integrable (fun X => gΩ (π X) * K X + gΩ (π X) * ε) (μ.restrict E) :=
      hiA.add hiB
    refine (integral_mono_ae hint1 hint2 ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae F4, ae_restrict_mem hEm] with X h1 h2
      have hg0 : 0 ≤ gΩ (π X) := hΩ0 _
      have := (abs_le.1 (h1 h2)).2
      have e : N32 * (gΩ (π X) * κ X) = gΩ (π X) * (N32 * κ X) := by ring
      rw [e, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hg0
    · rw [integral_add hiA hiB]
      gcongr
      rw [integral_mul_const]
      have : ∫ X in E, gΩ (π X) ∂μ ≤ 2 * C * a := by
        refine (integral_mono_ae (fvqb_int_bdd hgΩκm (fun X => hgΩb (π X))) (integrable_const (2 * C))
          (Eventually.of_forall fun X => (le_abs_self _).trans (hgΩb _))).trans ?_
        rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      nlinarith
  -- conditioning
  have hM : ∫ X in E, gΨ (π X) * K X ∂μ = (∫ X', Ψ (fvqb_cat x X') * K (fvqb_cat x X') ∂μ) * a := by
    rw [fvqb_cond_integral p x (fun X => Ψ X * K X) (hΨm.mul hKm) (C := C * Kmax) (fun X => by
      rw [abs_mul]; exact mul_le_mul (hΨb X) (hK X) (abs_nonneg _) hC0)]
    exact integral_congr_ae (Eventually.of_forall fun X => (F5 X).1)
  have hR : ∫ X in E, gΩ (π X) * K X ∂μ = (∫ X', Ω (fvqb_cat x X') * K (fvqb_cat x X') ∂μ) * a := by
    rw [fvqb_cond_integral p x (fun X => Ω X * K X) (hΩm.mul hKm) (C := 2 * C * Kmax) (fun X => by
      rw [abs_mul]; exact mul_le_mul (hΩb X) (hK X) (abs_nonneg _) (by linarith))]
    exact integral_congr_ae (Eventually.of_forall fun X => (F5 X).2)
  -- assemble
  set I1 := ∫ X in A ∩ E, φ (fvq_win (1 - t) (fvq_bp N X)) ∂μ
  set Mv := ∫ X', Ψ (fvqb_cat x X') * K (fvqb_cat x X') ∂μ
  set Rv := ∫ X', Ω (fvqb_cat x X') * K (fvqb_cat x X') ∂μ
  show |N32 * (I1 / a) - Mv| ≤ Rv + 3 * C * ε
  rw [hI2] at hI12; rw [hI3] at hI12
  rw [hM] at hJ2; rw [hR] at hJ3
  set I2 := ∫ X in E, gΨ (π X) * κ X ∂μ
  set I3 := ∫ X in E, gΩ (π X) * κ X ∂μ
  have key : N32 * (I1 / a) - Mv = (N32 * (I1 - I2) + (N32 * I2 - Mv * a)) / a := by
    field_simp; ring
  rw [key, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  have h1 : |N32 * (I1 - I2)| ≤ N32 * I3 := by
    rw [abs_mul, abs_of_nonneg hN32]; exact mul_le_mul_of_nonneg_left hI12 hN32
  calc |N32 * (I1 - I2) + (N32 * I2 - Mv * a)| ≤ |N32 * (I1 - I2)| + |N32 * I2 - Mv * a| :=
        abs_add_le _ _
    _ ≤ (Rv * a + 2 * C * ε * a) + C * ε * a := by linarith
    _ = (Rv + 3 * C * ε) * a := by ring

end FV
