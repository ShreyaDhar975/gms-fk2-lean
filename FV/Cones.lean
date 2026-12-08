import FV.ConesCap
import FV.ConesParam
import FV.ConesNF
import FV.ConesCoup

/-!
# FV §16–17 (results 53, 55, 56, 58): top file

* **Lemma 53** (`lem:cl-parameter-continuity`): `fvg_lem53` (FV/ConesParam.lean), and
  `fvg_lem53'` below (Prop 13's near-full input discharged by `fvg_nearFull_of13`).
* **Proposition 55** (`prop:cl-first-times`), coupling form: `fvg_prop55`.
* **Theorem 1.2** (`thm:finite-cones`, result 56): `fv_thm_finite_cones`.
* **Corollary 58** (`cor:cl-capped-endpoints`): `fvg_cor58`.

Route (deviation from the paper): the paper proves Prop 55 from Lemma 54 (local marks under the
small-boundary conditioning, via GMSI Cor 6.8 and the endpoint box) and the transfer remark
`rem:fv-local-transfer`. Here the first times are instead read off the maximal-interval marks of
result 48 (`fvt_Stmt48`), using the pathwise regularity of the excursion (records after `τ`,
strictness, deterministic times not cone times). Lemma 54 is therefore not needed and is not
formalized.

Hypotheses of the main results: Theorem 1.1 (`fvf_StmtThm11`), result 48 (`fvt_Stmt48`), the
existence of a duration-one excursion law (`hE1`, needed only to instantiate `fvt_Stmt48`; it
follows from Theorem 1.1's duration-two law by Brownian scaling, not formalized), and the
hypotheses carried by Proposition 13 (`fvg_Hyp13`: a correlated BM and an h-process with the
absolute continuity `hac`, cone regularity `hreg` and reversal invariance `hrev` of the
rescaled excursion). Premises (`FV.Imported`): `SkorokhodTransfer`, `ExcStrongMarkovAC`,
`ExcPathSupport` (new), and existing `WilliamsReversal`, `ConeTimeExists`, `Blumenthal01`,
`WedgeKernelSeries`, `ReflectionSup`, `WedgeKernelCK`, `WedgeKernelPolar`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- The hypotheses carried by Proposition 13 (`fvn_blc_near_full`) for the excursion law `μ`,
transported to unit time by `fvg_E1`. -/
def fvg_Hyp13 (p : unitInterval) (μ : Measure (fvx_E 2)) : Prop :=
  (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Z : Ω' → PathL), IsCorrBM P' p Z ∧
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (Y : Ω₁ → PathL), fvn_IsHProc p P' Z P₁ Y ∧
      μ.map (fun f => fvn_stop (1 / 2) (fvg_E1 f)) ≪ P₁.map (fun ω => fvn_stop (1 / 2) (Y ω))) ∧
  (∀ᵐ f ∂μ, fvn_ConeReg01 (fvg_E1 f)) ∧
  μ.map (fun f => fvn_rev (fvg_E1 f)) = μ.map fvg_E1

lemma fvg_hNF (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar) (hSupp : Imported.ExcPathSupport)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ) (h13 : fvg_Hyp13 p μ) :
    ∀ᵐ f ∂μ, ∀ ε > 0, ∃ s t, 0 < s ∧ s < ε ∧ 2 - ε < t ∧ t < 2 ∧ fvg_Cone (fvg_path f) s t := by
  obtain ⟨⟨Ω', _, P', _, Z, hZ, Ω₁, _, P₁, _, Y, hY, hac⟩, hreg, hrev⟩ := h13
  exact fvg_nearFull_of13 hWil CTE Blu hCK hWKP hSupp hp0 hp1 hZ hY hμ hreg hac hrev

/-- **Lemma 53** (`lem:cl-parameter-continuity`), with Proposition 13's input. -/
theorem fvg_lem53' (hSM : Imported.ExcStrongMarkovAC) (hSupp : Imported.ExcPathSupport)
    (hWil : Imported.WilliamsReversal) (CTE : GMS.Imported.ConeTimeExists)
    (Blu : Imported.Blumenthal01) (hWK : Imported.WedgeKernelSeries)
    (hRS : Imported.ReflectionSup) (hCK : Imported.WedgeKernelCK)
    (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {μ : Measure (fvx_E 2)} [IsProbabilityMeasure μ]
    (hμ : fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ) (h13 : fvg_Hyp13 p μ)
    {S : Set (ℝ × ℝ)} (hS : S.Countable)
    (hS' : ∀ ar ∈ S, ar.1 ∈ Ioo (0:ℝ) 2 ∧ ar.2 ∈ Ioo (0:ℝ) 2) :
    ∀ᵐ f ∂μ, ∀ ar ∈ S, max ar.1 ar.2 < fvg_tau (fvg_path f) 2 ar.1 ar.2 ∧
      fvg_tau (fvg_path f) 2 ar.1 ar.2 < 2 ∧
      ∀ aj rj : ℕ → ℝ, Tendsto aj atTop (𝓝 ar.1) → Tendsto rj atTop (𝓝 ar.2) →
        Tendsto (fun j => fvg_tau (fvg_path f) 2 (aj j) (rj j)) atTop
          (𝓝 (fvg_tau (fvg_path f) 2 ar.1 ar.2)) :=
  fvg_lem53 hSM hSupp hWil CTE Blu hWK hRS hp0 hp1 hμ
    (fvg_hNF hWil CTE Blu hCK hWKP hSupp hp0 hp1 hμ h13) hS hS'

/-- Almost surely the coupled words are closed (`E_n`) and fully matched. -/
lemma fvg_words_ae {p : unitInterval} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Xs : ℕ → Ω → Seq} (hXm : ∀ n, Measurable (Xs n))
    (hX : ∀ n, P.map (Xs n) = (mu p)[|EmptyEvent n]) :
    ∀ᵐ ω ∂P, ∀ n, Xs n ω ∈ EmptyEvent n ∧ ∀ k, Y (Xs n ω) k ≠ .flex := by
  rw [ae_all_iff]
  intro n
  have h1 : ∀ᵐ X ∂(mu p)[|EmptyEvent n], X ∈ EmptyEvent n ∧ ∀ k, Y X k ≠ .flex := by
    filter_upwards [ae_cond_mem (fve_ep_meas_empty n),
      (cond_absolutelyContinuous).ae_le (ae_noflex p)] with X h1 h2 using ⟨h1, h2⟩
  rw [← hX n] at h1
  exact ae_of_ae_map (hXm n).aemeasurable h1

/-- The common core: coupling + regularity + deterministic assertions, for a countable `Q`
containing the needed parameters. -/
theorem fvg_main_core (hSk : Imported.SkorokhodTransfer) (hSM : Imported.ExcStrongMarkovAC)
    (hSupp : Imported.ExcPathSupport) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h11 : fvf_StmtThm11 p hp0 hp1) (h48 : fvt_Stmt48 p hp0 hp1)
    (hE1 : ∃ E, fvt_IsE p hp0 hp1 E)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ)
    {Q : Set ℝ} (hQc : Q.Countable) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (Xs : ℕ → Ω → Seq) (e : Ω → fvx_E 2), (∀ n, Measurable (Xs n)) ∧ Measurable e ∧
        (∀ n, P.map (Xs n) = (mu p)[|EmptyEvent n]) ∧
        fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (P.map e) ∧
        ∀ᵐ ω ∂P, (Dense Q → fvg_Items Q (fun n => Xs n ω) (fvg_path (e ω))) ∧
          (∀ n, Xs n ω ∈ EmptyEvent n ∧ ∀ k, Y (Xs n ω) k ≠ .flex) ∧
          (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
            dist (fvg_Zn n (Xs n ω) t) (fvg_path (e ω) t) < ε) ∧
          ∀ a r : ℝ, a ∈ Q → r ∈ Q → a ∈ Ioo (0 : ℝ) 2 → r ∈ Ioo (0 : ℝ) 2 →
            Tendsto (fun n => tauDisc n a r (Xs n ω)) atTop
              (𝓝 ((fvg_tau (fvg_path (e ω)) 2 a r : ℝ) : EReal)) ∧
            fvg_tau (fvg_path (e ω)) 2 a r < 2 := by
  set D : Set ℝ := Q ∪ range ((↑) : ℚ → ℝ) with hDdef
  have hD : D.Countable := hQc.union (countable_range _)
  set S : Set (ℝ × ℝ) := {ar | ar.1 ∈ D ∧ ar.2 ∈ D ∧ 0 < ar.1 ∧ 0 < ar.2} with hSdef
  have hS : S.Countable :=
    Set.Countable.mono (fun ar (h : ar ∈ S) => (⟨h.1, h.2.1⟩ : ar ∈ D ×ˢ D)) (hD.prod hD)
  have hS' : ∀ ar ∈ S, 0 < ar.1 ∧ 0 < ar.2 := fun ar h => ⟨h.2.2.1, h.2.2.2⟩
  obtain ⟨μ, hμP, hμE, Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he, hae⟩ :=
    fvg_coupling hSk hp0 hp1 h11 h48 hE1 hD
  have hNF := fvg_hNF hWil CTE Blu hCK hWKP hSupp hp0 hp1 hμE (h13 μ hμP hμE)
  have hreg := fvg_reg_ae hSM hSupp hWil CTE Blu hWK hRS hp0 hp1 hμE hNF hD hS hS'
  rw [← he] at hreg
  have hreg' := ae_of_ae_map hem.aemeasurable hreg
  refine ⟨Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he ▸ hμE, ?_⟩
  filter_upwards [hae, hreg', fvg_words_ae hXm hX] with ω hω hR hW
  have hQD : Q ⊆ D := subset_union_left
  have hRat : ∀ q : ℚ, (q : ℝ) ∈ D := fun q => Or.inr ⟨q, rfl⟩
  have hSS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S :=
    fun a ha r hr ha0 _ hr0 _ => ⟨ha, hr, ha0, hr0⟩
  refine ⟨fun hQ => fvg_items_of (e ω) hR hQD hRat hSS hQ (fun n => Xs n ω) hW hω.1 hω.2,
    hW, hω.1, ?_⟩
  exact fvg_item5 (e ω) hR hQD hRat hSS (fun n => Xs n ω) hW hω.1 hω.2

/-- **Theorem 1.2** (`thm:finite-cones`), result 56. -/
theorem fv_thm_finite_cones (hSk : Imported.SkorokhodTransfer) (hSM : Imported.ExcStrongMarkovAC)
    (hSupp : Imported.ExcPathSupport) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h11 : fvf_StmtThm11 p hp0 hp1) (h48 : fvt_Stmt48 p hp0 hp1)
    (hE1 : ∃ E, fvt_IsE p hp0 hp1 E)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ)
    {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    fvg_Thm12 p hp0 hp1 Q := by
  obtain ⟨Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he, hae⟩ :=
    fvg_main_core hSk hSM hSupp hWil CTE Blu hWK hRS hCK hWKP hp0 hp1 h11 h48 hE1 h13 hQc
  exact ⟨Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he, by
    filter_upwards [hae] with ω h using h.1 hQ⟩

/-- **Proposition 55** (`prop:cl-first-times`), coupling form: for any countable set `S` of
pairs in `(0,2)²` there is a coupling of `Xⁿ ~ ℚ_n` and the duration-two excursion with
`Zⁿ → Z` uniformly and `τ_n^{a,r} → τ^{a,r} < 2` almost surely for all `(a,r) ∈ S` (this
implies the joint convergence in law stated in the paper). -/
theorem fvg_prop55 (hSk : Imported.SkorokhodTransfer) (hSM : Imported.ExcStrongMarkovAC)
    (hSupp : Imported.ExcPathSupport) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h11 : fvf_StmtThm11 p hp0 hp1) (h48 : fvt_Stmt48 p hp0 hp1)
    (hE1 : ∃ E, fvt_IsE p hp0 hp1 E)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ)
    {S : Set (ℝ × ℝ)} (hS : S.Countable)
    (hS' : ∀ ar ∈ S, ar.1 ∈ Ioo (0:ℝ) 2 ∧ ar.2 ∈ Ioo (0:ℝ) 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (Xs : ℕ → Ω → Seq) (e : Ω → fvx_E 2), (∀ n, Measurable (Xs n)) ∧ Measurable e ∧
        (∀ n, P.map (Xs n) = (mu p)[|EmptyEvent n]) ∧
        fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (P.map e) ∧
        ∀ᵐ ω ∂P, (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
            dist (fvg_Zn n (Xs n ω) t) (fvg_path (e ω) t) < ε) ∧
          ∀ ar ∈ S, Tendsto (fun n => tauDisc n ar.1 ar.2 (Xs n ω)) atTop
              (𝓝 ((fvg_tau (fvg_path (e ω)) 2 ar.1 ar.2 : ℝ) : EReal)) ∧
            fvg_tau (fvg_path (e ω)) 2 ar.1 ar.2 < 2 := by
  have hQc : (Prod.fst '' S ∪ Prod.snd '' S).Countable := (hS.image _).union (hS.image _)
  obtain ⟨Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he, hae⟩ :=
    fvg_main_core hSk hSM hSupp hWil CTE Blu hWK hRS hCK hWKP hp0 hp1 h11 h48 hE1 h13 hQc
  refine ⟨Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he, ?_⟩
  filter_upwards [hae] with ω h
  exact ⟨h.2.2.1, fun ar har => h.2.2.2 ar.1 ar.2 (Or.inl ⟨ar, har, rfl⟩)
    (Or.inr ⟨ar, har, rfl⟩) (hS' ar har).1 (hS' ar har).2⟩

/-- The discrete first time with the paper's search range `1 ≤ i ≤ 2n` of Corollary 58
(`tauDisc` only imposes `na ≤ i ≤ 2n`; for `n ≥ 1`, `n · max a n⁻¹ ≤ i ↔ na ≤ i ∧ 1 ≤ i`). -/
def fvg_tauDisc1 (n : ℕ) (a r : ℝ) (X : Seq) : EReal := tauDisc n (max a ((n : ℝ)⁻¹)) r X

lemma fvg_tauIdx_congr {n : ℕ} {a r a' r' : ℝ} {X : Seq}
    (h : ∀ i, TauCand n a r X i ↔ TauCand n a' r' X i) : tauDisc n a r X = tauDisc n a' r' X := by
  have : tauIdx n a r X = tauIdx n a' r' X := by
    unfold tauIdx; exact iInf_congr fun i => iInf_congr_Prop (h i) fun _ => rfl
  unfold tauDisc; rw [this]

/-- **Corollary 58** (`cor:cl-capped-endpoints`), pathwise on the coupling of Theorem 1.2. -/
theorem fvg_cor58_det {Q : Set ℝ} (hQ : Dense Q) (Xs : ℕ → Seq) (z : ℝ → ℝ × ℝ)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hI : fvg_Items Q Xs z) :
    (∀ a r : ℝ, a ∈ Q → r ∈ Q → 0 < r →
      Tendsto (fun n => min (2 : EReal) (fvg_tauDisc1 n a r (Xs n))) atTop
        (𝓝 (min (2 : EReal) ((fvg_tau z 2 a r : ℝ) : EReal)))) ∧
    (∀ a ∈ Q, 0 < a → a < 2 →
      (∀ᶠ n in atTop, ∃ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i → (m : ℝ) ≤ a * n →
        a * n ≤ i → (m : ℝ) / n < ε ∧ 2 - ε < (i : ℝ) / n) := by
  obtain ⟨h1, h2⟩ := fvg_cap_endpoints_pos hQ Xs z hW hI
  refine ⟨fun a r ha hr hr0 => ?_, h2⟩
  rcases lt_or_ge 0 a with ha0 | ha0
  · -- eventually `max a n⁻¹ = a`
    refine (h1 a r ha hr ha0 hr0).congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt a⁻¹
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have : (n : ℝ)⁻¹ ≤ a := by
      rw [inv_le_comm₀ hnpos ha0]; exact (le_of_lt hN).trans (by exact_mod_cast hn)
    simp [fvg_tauDisc1, max_eq_left this]
  · -- `a ≤ 0`: the search start `q ∈ Q ∩ (0, min r 1)` gives the same candidates
    obtain ⟨q, hqQ, hq0, hqr⟩ := hQ.exists_between (lt_min hr0 one_pos)
    have hqr' : q < r := hqr.trans_le (min_le_left _ _)
    have htau : fvg_tau z 2 a r = fvg_tau z 2 q r := by
      unfold fvg_tau; rw [max_eq_right (ha0.trans hr0.le), max_eq_right hqr'.le]
    rw [htau]
    refine (h1 q r hqQ hr hq0 hr0).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    unfold fvg_tauDisc1
    congr 1
    refine (fvg_tauIdx_congr fun i => ?_).symm
    constructor
    · intro h
      have hi1 : 1 ≤ i := by
        have := h.1
        have h' : (1 : ℝ) ≤ i := by
          calc (1 : ℝ) = n * (n : ℝ)⁻¹ := by field_simp
            _ ≤ n * max a (n : ℝ)⁻¹ := by gcongr; exact le_max_right _ _
            _ ≤ i := this
        exact_mod_cast h'
      obtain ⟨m, -, -, -, -, hri⟩ := fvg_cc_cand (hW n).1 h hi1
      exact ⟨by nlinarith, h.2⟩
    · intro h
      have hi1 : 1 ≤ i := by
        have : (0 : ℝ) < i := lt_of_lt_of_le (by positivity) h.1
        exact_mod_cast this
      refine ⟨?_, h.2⟩
      rcases le_total a (n : ℝ)⁻¹ with hle | hle
      · rw [max_eq_right hle, mul_inv_cancel₀ hnpos.ne']; exact_mod_cast hi1
      · rw [max_eq_left hle]
        have : (n : ℝ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnpos.le ha0
        exact this.trans (Nat.cast_nonneg _)

/-- **Corollary 58** (`cor:cl-capped-endpoints`) on the coupling of Theorem 1.2. -/
theorem fvg_cor58 (hSk : Imported.SkorokhodTransfer) (hSM : Imported.ExcStrongMarkovAC)
    (hSupp : Imported.ExcPathSupport) (hWil : Imported.WilliamsReversal)
    (CTE : GMS.Imported.ConeTimeExists) (Blu : Imported.Blumenthal01)
    (hWK : Imported.WedgeKernelSeries) (hRS : Imported.ReflectionSup)
    (hCK : Imported.WedgeKernelCK) (hWKP : Imported.WedgeKernelPolar)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (h11 : fvf_StmtThm11 p hp0 hp1) (h48 : fvt_Stmt48 p hp0 hp1)
    (hE1 : ∃ E, fvt_IsE p hp0 hp1 E)
    (h13 : ∀ μ : Measure (fvx_E 2), IsProbabilityMeasure μ →
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ → fvg_Hyp13 p μ)
    {Q : Set ℝ} (hQc : Q.Countable) (hQ : Dense Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (Xs : ℕ → Ω → Seq) (e : Ω → fvx_E 2), (∀ n, Measurable (Xs n)) ∧ Measurable e ∧
        (∀ n, P.map (Xs n) = (mu p)[|EmptyEvent n]) ∧
        fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (P.map e) ∧
        ∀ᵐ ω ∂P, fvg_Items Q (fun n => Xs n ω) (fvg_path (e ω)) ∧
          (∀ a r : ℝ, a ∈ Q → r ∈ Q → 0 < r →
            Tendsto (fun n => min (2 : EReal) (fvg_tauDisc1 n a r (Xs n ω))) atTop
              (𝓝 (min (2 : EReal) ((fvg_tau (fvg_path (e ω)) 2 a r : ℝ) : EReal)))) ∧
          (∀ a ∈ Q, 0 < a → a < 2 →
            (∀ᶠ n in atTop, ∃ m i : ℤ, IsMaxFT n (Xs n ω) 0 2 m i ∧ (m : ℝ) ≤ a * n ∧
              a * n ≤ i) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∀ m i : ℤ, IsMaxFT n (Xs n ω) 0 2 m i →
              (m : ℝ) ≤ a * n → a * n ≤ i → (m : ℝ) / n < ε ∧ 2 - ε < (i : ℝ) / n) := by
  obtain ⟨Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he, hae⟩ :=
    fvg_main_core hSk hSM hSupp hWil CTE Blu hWK hRS hCK hWKP hp0 hp1 h11 h48 hE1 h13 hQc
  refine ⟨Ω, mΩ, P, hP, Xs, e, hXm, hem, hX, he, ?_⟩
  filter_upwards [hae] with ω h
  have hI := h.1 hQ
  exact ⟨hI, fvg_cor58_det hQ _ _ h.2.1 hI⟩

end FV
