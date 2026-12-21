import FV.Open52B4

/-!
# FV §14–15 (`fvqb_CAT`), part 5: fibres of the history map and measurability

* `fvqb_pi_eq_iff`: `π X' = π X` iff `ρ X' = ρ X` and the histories agree.
* `fvqb_fibre`: on the prefix cylinder, the fibre of `π` through `X` is the cylinder of the
  history of `X` (when `ρ X ≥ |x|`).
* `fvqb_SH_m_lt`: on `fvqb_SH`, `ρ ≥ m + 1`.
* measurability of the backwards path.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MeasurableSpace
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

lemma fvqb_seg_eq_iff {X X' : Seq} {a b : ℤ} :
    segment X a b = segment X' a b ↔ ∀ i, a ≤ i → i ≤ b → X i = X' i := by
  constructor
  · intro h i h1 h2
    have e := congrArg (fun l : List Sym => l[(i - a).toNat]?) h
    simp only [Sheffield.Proved.IS.segment_eq_range] at e
    have hlt : (i - a).toNat < (b - a + 1).toNat := by omega
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some,
      Option.some.injEq] at e
    rwa [show a + ((i - a).toNat : ℤ) = i by omega] at e
  · exact fun h => fve_segment_congr h

lemma fvqb_pi_eq_iff {N : ℕ} {t α : ℝ} {X X' : Seq} :
    fvqb_pi N t α X' = fvqb_pi N t α X ↔ fvqb_rho N t α X' = fvqb_rho N t α X ∧
      ∀ i, -(fvqb_rho N t α X : ℤ) ≤ i → i ≤ -1 → X' i = X i := by
  have hρN := fvqb_rho_le N t α X
  constructor
  · intro h
    have h1 : fvqb_rho N t α X' = fvqb_rho N t α X := congrArg Prod.fst h
    refine ⟨h1, fun i hi1 hi2 => ?_⟩
    have hT : i ∈ fvqb_TN N := Finset.mem_Icc.2 ⟨by omega, hi2⟩
    have e := congrFun (congrArg Prod.snd h) ⟨i, hT⟩
    simp only [fvqb_pi, h1] at e
    rwa [if_pos hi1, if_pos hi1] at e
  · rintro ⟨h1, h2⟩
    unfold fvqb_pi
    rw [h1]
    congr 1
    funext i
    split_ifs with hi
    · exact h2 i hi (Finset.mem_Icc.1 i.2).2
    · rfl

lemma fvqb_rho_of_hist {N : ℕ} {t α : ℝ} {X X' : Seq}
    (h : ∀ i, -(fvqb_rho N t α X : ℤ) ≤ i → i ≤ -1 → X' i = X i) :
    fvqb_rho N t α X' = fvqb_rho N t α X := by
  have hW : ∀ j ≤ fvqb_rho N t α X, fvf_W X j = fvf_W X' j := fun j hj =>
    fvf_W_congr fun i h1 h2 => (h i (by omega) h2).symm
  exact fvqb_rho_congr hW rfl

lemma fvqb_fibre {N : ℕ} {t α : ℝ} {x : List Sym} {X : Seq} (hX : X ∈ fvf_cyl x.length x)
    (hjr : x.length ≤ fvqb_rho N t α X) :
    fvf_cyl x.length x ∩ fvqb_pi N t α ⁻¹' {fvqb_pi N t α X} =
      fvf_cyl (fvqb_rho N t α X) (segment X (-(fvqb_rho N t α X : ℤ)) (-1)) := by
  ext X'
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, fvf_cyl,
    Set.mem_ofPred_eq]
  rw [fvqb_pi_eq_iff, fvqb_seg_eq_iff]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h
    refine ⟨?_, fvqb_rho_of_hist h, h⟩
    simp only [fvf_cyl, Set.mem_ofPred_eq] at hX
    refine (fvqb_seg_eq_iff.2 ?_).trans hX
    intro i h1 h2; exact h i (by omega) h2

lemma fvqb_SH_m_lt {N : ℕ} {t R b α ν : ℝ} {X : Seq} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1)
    (hX : fvqb_SH N t R b α ν X) : fvf_m N t + 1 ≤ fvqb_rho N t α X := by
  obtain ⟨hSH, hρN⟩ := hX
  have hm := fvqb_shield_m_le ht2 hSH
  obtain ⟨hG, hρ, -, -, -⟩ := hSH
  set ρ := fvqb_rho N t α X
  rcases Nat.lt_or_ge (fvf_m N t) ρ with h | h
  · omega
  · exfalso
    have hρm : ρ = fvf_m N t := le_antisymm h hm
    have hs := Nat.find_spec (fvf_rhoP_ex X N (fvf_m N t) (fvf_k N α))
    have e : Nat.find (fvf_rhoP_ex X N (fvf_m N t) (fvf_k N α)) = ρ := rfl
    rw [e, hρm] at hs
    obtain ⟨g1, -, -, g4, -, -⟩ := hG
    have h0 : ⌊(1 - t) * (N : ℝ)⌋₊ ≤ fvf_m N t := by
      unfold fvf_m; apply Nat.floor_le_floor
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    rcases hs with h1 | h1 | h1
    · omega
    · have := g4 _ h0 le_rfl; omega
    · exact h1.2 ((fvf_J_lt_iff X _).1 g1 _ h1.1 le_rfl)

lemma fvqb_A_SH {N ℓ : ℕ} {t R b α ν : ℝ} {X : Seq} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1)
    (hX : X ∈ fvf_A N ℓ t R b α ν) : fvqb_SH N t R b α ν X := by
  obtain ⟨h1, h2, -, -⟩ := fvqb_A_props ht1 ht2 hX
  exact ⟨h1, h2⟩

/-! ## Measurability -/

lemma fvqb_meas_bp (N : ℕ) : Measurable (fun X => fvq_bp N X) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro r
  simp only [fvq_bp, ContinuousMap.coe_mk]
  have hs : Measurable fun X : Seq => ∑ k ∈ Finset.range N,
      fvb_clamp ((N : ℝ) * r - k) • (fvb_D X (k + 1) - fvb_D X k) :=
    Finset.measurable_sum _ fun k _ =>
      ((fvb_meas_D (k + 1)).sub (fvb_meas_D k)).const_smul (fvb_clamp ((N : ℝ) * r - k))
  exact (hs.const_smul ((Real.sqrt N)⁻¹)).neg

lemma fvqb_cont_win (r₀ : ℝ) : Continuous (fvq_win r₀) := by
  have e : fvq_win r₀ = fun f : PathL =>
      f.comp ⟨fun r => max r₀ (min r 1), by fun_prop⟩ := by
    funext f; rfl
  rw [e]
  exact ContinuousMap.continuous_precomp _

lemma fvqb_cont_wint (t : ℝ) : Continuous (fvqb_wint t) := by
  have e : fvqb_wint t = fun f : PathL =>
      f.comp ⟨fun r => max (1 - t) (min r t), by fun_prop⟩ := by
    funext f; rfl
  rw [e]
  exact ContinuousMap.continuous_precomp _

end FV
