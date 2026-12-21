import FV.Open52B3

/-!
# FV §14–15 (`fvqb_CAT`), part 4: the history map `π = (ρ, X_{-ρ} ⋯ X_{-1})` and the
discrete weight `K̂`

* `fvqb_rho`, `fvqb_pi`: the stopping time `ρ` and the history up to `ρ` (as a countably-valued
  map; positions in `[-N, -ρ-1]` are blanked).
* `fvqb_SH`, `fvqb_Khat`: the history hypothesis of Lemma 49 (with `ρ < N`) and the limit
  weight `K_{α,b}(1 - ρ/N, (C_ρ - ℓ)/√N)` on it (`0` off it).
* Dependence on `[-N, -1]` only, measurability of `A_N^ℓ`, boundedness of `K̂`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-- `ρ`. -/
def fvqb_rho (N : ℕ) (t α : ℝ) (X : Seq) : ℕ := fvf_rho X N (fvf_m N t) (fvf_k N α)

/-- The index window `[-N, -1]`. -/
def fvqb_TN (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)

/-- The history map `π X = (ρ, X|[-ρ,-1])`. -/
def fvqb_pi (N : ℕ) (t α : ℝ) (X : Seq) : ℕ × (fvqb_TN N → Sym) :=
  (fvqb_rho N t α X, fun i => if -(fvqb_rho N t α X : ℤ) ≤ (i : ℤ) then X i else .flex)

/-- The history hypothesis of Lemma 49 at `ρ`, with `ρ < N`. -/
def fvqb_SH (N : ℕ) (t R b α ν : ℝ) (X : Seq) : Prop :=
  fvf_ShieldHyp N t R b α ν (fvqb_rho N t α X) X ∧ fvqb_rho N t α X < N

/-- The limit weight `K̂ = K_{α,b}(1 - ρ/N, (C_ρ - ℓ)/√N)` on `fvqb_SH`, `0` off it. -/
def fvqb_Khat (G : ℝ → ℝ × ℝ → ℝ) (N ℓ : ℕ) (t R b α ν : ℝ) (X : Seq) : ℝ :=
  if fvqb_SH N t R b α ν X then
    fvf_K G α b (1 - (fvqb_rho N t α X : ℝ) / N)
      (((fvf_C X (fvqb_rho N t α X) : ℝ) - ℓ) / Real.sqrt N)
  else 0

lemma fvqb_rho_le (N : ℕ) (t α : ℝ) (X : Seq) : fvqb_rho N t α X ≤ N :=
  Nat.find_le (Or.inl rfl)

/-! ## Dependence on `[-N, -1]` -/

lemma fvqb_W_of_agree {N : ℕ} {X X' : Seq} (h : ∀ i ∈ fvqb_TN N, X i = X' i) :
    ∀ j ≤ N, fvf_W X j = fvf_W X' j := fun j hj =>
  fvf_W_congr fun i h1 h2 => h i (Finset.mem_Icc.2 ⟨by omega, h2⟩)

lemma fvqb_rho_agree {N : ℕ} {t α : ℝ} {X X' : Seq} (h : ∀ i ∈ fvqb_TN N, X i = X' i) :
    fvqb_rho N t α X' = fvqb_rho N t α X := by
  have hW := fvqb_W_of_agree h
  exact fvqb_rho_congr (fun j hj => hW j (hj.trans (fvqb_rho_le N t α X))) rfl

lemma fvqb_SH_agree {N : ℕ} {t R b α ν : ℝ} (ht : t ≤ 1) {X X' : Seq}
    (h : ∀ i ∈ fvqb_TN N, X i = X' i) (hX : fvqb_SH N t R b α ν X) :
    fvqb_SH N t R b α ν X' := by
  have hW := fvqb_W_of_agree h
  have hr := fvqb_rho_agree (t := t) (α := α) h
  refine ⟨?_, by rw [hr]; exact hX.2⟩
  rw [hr]
  exact fvqb_shield_congr ht (fun j hj => hW j (hj.trans (fvqb_rho_le N t α X))) hX.1

lemma fvqb_Khat_agree (G : ℝ → ℝ × ℝ → ℝ) {N ℓ : ℕ} {t R b α ν : ℝ} (ht : t ≤ 1) {X X' : Seq}
    (h : ∀ i ∈ fvqb_TN N, X i = X' i) :
    fvqb_Khat G N ℓ t R b α ν X' = fvqb_Khat G N ℓ t R b α ν X := by
  have hW := fvqb_W_of_agree h
  have hr := fvqb_rho_agree (t := t) (α := α) h
  have h' : ∀ i ∈ fvqb_TN N, X' i = X i := fun i hi => (h i hi).symm
  unfold fvqb_Khat
  by_cases hs : fvqb_SH N t R b α ν X
  · rw [if_pos (fvqb_SH_agree ht h hs), if_pos hs, hr]
    simp only [fvf_C, hW _ (fvqb_rho_le N t α X)]
  · rw [if_neg (fun hs' => hs (fvqb_SH_agree ht h' hs')), if_neg hs]

lemma fvqb_P2_congr {N : ℕ} {t : ℝ} {X X' : Seq}
    (h : ∀ j ≤ fvf_m N t + 1, fvf_W X j = fvf_W X' j) : fvqb_P2 N t X = fvqb_P2 N t X' := by
  have hT : ∀ j ≤ fvf_m N t + 1, fvqb_T X j = fvqb_T X' j := fun j hj => by
    simp only [fvqb_T, fvf_H, fvf_C, h j hj]
  apply ContinuousMap.ext
  intro r
  simp only [fvqb_P2, ContinuousMap.coe_mk]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [Finset.mem_range] at hk; simp only [hT k (by omega), hT (k + 1) (by omega)]

lemma fvqb_pi_agree {N : ℕ} {t α : ℝ} {X X' : Seq} (h : ∀ i ∈ fvqb_TN N, X i = X' i) :
    fvqb_pi N t α X' = fvqb_pi N t α X := by
  have hr := fvqb_rho_agree (t := t) (α := α) h
  unfold fvqb_pi
  rw [hr]
  congr 1
  funext i
  split_ifs
  · exact (h i i.2).symm
  · rfl

lemma fvqb_meas_pi (N : ℕ) (t α : ℝ) : Measurable (fvqb_pi N t α) :=
  fvqb_meas_dep (fvqb_TN N) _ fun X X' h => (fvqb_pi_agree h).symm

/-- `A_N^ℓ` depends only on `[-N, -1]`. -/
lemma fvqb_A_agree {N ℓ : ℕ} {t R b α ν : ℝ} (ht : t ≤ 1) {X X' : Seq}
    (h : ∀ i ∈ fvqb_TN N, X i = X' i) (hX : X ∈ fvf_A N ℓ t R b α ν) :
    X' ∈ fvf_A N ℓ t R b α ν := by
  have hW := fvqb_W_of_agree h
  have hmN := fvqb_m_le_N (N := N) ht
  have hWm : ∀ j ≤ fvf_m N t, fvf_W X j = fvf_W X' j := fun j hj => hW j (by omega)
  obtain ⟨⟨⟨hJN, hXN, hWN⟩, ⟨g1, g2, g3, g4, g5, g6⟩⟩, hρJ, hC, hF, hB⟩ := hX
  have hρ : fvf_rho X' N (fvf_m N t) (fvf_k N α) = fvf_rho X N (fvf_m N t) (fvf_k N α) :=
    fvqb_rho_agree (t := t) (α := α) h
  have hρN : fvf_rho X N (fvf_m N t) (fvf_k N α) ≤ N := fvqb_rho_le N t α X
  have hJ' : fvf_J X' = N := by
    rw [fvf_J_eq_iff] at hJN ⊢
    obtain ⟨a1, a2, a3⟩ := hJN
    refine ⟨a1, by rw [← hW N le_rfl]; exact a2, fun j h1 h2 => ?_⟩
    rw [← hW j h2.le]; exact a3 j h1 h2
  have hσ := fvqb_sigma_congr (k := fvf_k N α) hWm
  have hσle := fvqb_sigma_le X (fvf_m N t) (fvf_k N α)
  refine ⟨⟨⟨hJ', ?_, by rw [← hW N le_rfl]; exact hWN⟩,
    ⟨fvqb_J_congr hWm g1, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · rw [← h _ (Finset.mem_Icc.2 ⟨le_rfl, by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; exact absurd ((fvf_J_eq_iff X 0).1 hJN).1 (by omega)
      · omega⟩)]; exact hXN
  · simpa only [fvf_H, hWm _ le_rfl] using g2
  · simpa only [fvf_C, hWm _ le_rfl] using g3
  · intro j hj1 hj2; simpa only [fvf_H, hWm j hj2] using g4 j hj1 hj2
  · rw [← hσ]; simpa only [fvf_C, hWm _ hσle] using g5
  · intro j hj; simpa only [fvf_F, hWm j hj] using g6 j hj
  · rw [hρ, hJ']; rw [hJN] at hρJ; exact hρJ
  · rw [hρ]; simpa only [fvf_C, hW _ hρN] using hC
  · rw [hρ]; simpa only [fvf_F, hW _ hρN] using hF
  · rw [hρ, hJ']; rw [hJN] at hB
    simp only [ENat.toNat_coe] at hB ⊢
    unfold window
    rw [← fve_segment_congr (fun i h1 h2 => h i (Finset.mem_Icc.2 ⟨h1, by omega⟩))]
    exact hB

lemma fvqb_A_meas (N ℓ : ℕ) {t : ℝ} (R b α ν : ℝ) (ht : t ≤ 1) :
    MeasurableSet (fvf_A N ℓ t R b α ν) := by
  have hdep : Sheffield.Proved.IS.DepOn (fvqb_TN N) (fvf_A N ℓ t R b α ν) := fun X X' h =>
    ⟨fvqb_A_agree ht h, fvqb_A_agree ht fun i hi => (h i hi).symm⟩
  exact hdep.measurableSet

/-! ## Boundedness of `K̂` -/

lemma fvqb_K_bound {G : ℝ → ℝ × ℝ → ℝ} {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    {M : ℝ} (hM : ∀ a ∈ Icc (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4),
      ∀ s ∈ Ioc 0 (2 * ((Real.sqrt α)⁻¹) ^ 2),
      ∀ v ∈ Icc (-(2 * (b + b⁻¹) * (Real.sqrt α)⁻¹)) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹),
        |G a (s, v)| ≤ M)
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) {r d : ℝ} (hr : r ≤ 1)
    (hd : -(b + b⁻¹) ≤ d) : |fvf_K G α b r d| ≤ (Real.sqrt α)⁻¹ ^ 3 * |M| := by
  have hq : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hqi : 0 < (Real.sqrt α)⁻¹ := inv_pos.2 hq
  by_cases hr0 : 0 < r
  · rw [fvf_w_K_eq G hα hr0, abs_mul, abs_of_pos (pow_pos hqi 3)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos hqi 3).le
    by_cases hdv : b * (Real.sqrt α)⁻¹ / 8 < d * (Real.sqrt α)⁻¹
    · rw [hvan _ _ _ (by positivity) hdv, abs_zero]; exact abs_nonneg _
    · push_neg at hdv
      refine (hM _ ⟨by nlinarith, by nlinarith⟩ _ ⟨by positivity, by nlinarith⟩ _ ⟨?_, ?_⟩).trans
        (le_abs_self _)
      · have : -(2 * (b + b⁻¹)) ≤ d := by have := inv_pos.2 hb; linarith
        nlinarith
      · have h8 : b / 8 ≤ 2 * (b + b⁻¹) := by have := inv_pos.2 hb; linarith
        nlinarith
  · unfold fvf_K; rw [if_neg hr0, abs_zero]; positivity

end FV
