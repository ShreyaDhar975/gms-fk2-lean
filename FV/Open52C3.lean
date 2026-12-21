import FV.Open52C2
import FV.Open52B1

/-!
# FV §15 (`fvf_Core52`), part C3: the embedded interior

* `fvqc_emb_hatE`: if the colour-normalized interior `X_a ⋯ X_{b-1}` satisfies `Ĥ E^l`, the
  embedded word `fvqc_emb h b X` lies in `fvf_hatE (b-a) l` (`Ê_M^ℓ`).
* `fvqc_A_congr`: `A_M^ℓ` (`fvf_A`) only depends on the letters at `[-M, -1]`.
* `fvqc_bp_congr`: on `Ê_M^ℓ`, the backwards path `fvq_bp M` only depends on the letters at
  `[-M,-1]` (every flexible order of the interior is matched inside, `fvqc_flex_match_inside`).
* `fvqc_Gpre_of_A`, `fvqc_prefOK_congr`, `fvqc_Fpre_congr`: the prefix conditions of
  `fvqb_StmtCAT2` are prefix-determined and follow from `A_M^ℓ`.
* `fvqc_parity_of_hatE`: `M ≡ ℓ + 1 (mod 2)` on `Ê_M^ℓ`.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA

lemma fvqc_emb_apply (h : Bool) (b i : ℤ) (X : Seq) : fvqc_emb h b X i = fvqc_sw h X (i + b) := rfl

lemma fvqc_W_emb (h : Bool) (b : ℤ) (X : Seq) (j : ℕ) :
    fvf_W (fvqc_emb h b X) j = window (fvqc_sw h X) (b - j) (b - 1) := by
  unfold fvf_W fvqc_emb
  rw [VC.window_shiftBy]
  congr 1 <;> ring

lemma fvqc_seg_emb (h : Bool) (b : ℤ) (X : Seq) (c d : ℤ) :
    Sheffield.segment (fvqc_emb h b X) c d = Sheffield.segment (fvqc_sw h X) (c + b) (d + b) :=
  VC.segment_shiftBy _ _ _ _

/-- The embedded interior lies in `Ê_M^ℓ`. -/
theorem fvqc_emb_hatE {h : Bool} {a b : ℤ} {l : ℕ} {X : Seq} (hab : a < b)
    (hv : HatE l (Sheffield.segment (fvqc_sw h X) a (b - 1))) :
    fvqc_emb h b X ∈ fvf_hatE (b - a).toNat l := by
  set M := (b - a).toNat with hM
  have hMb : b - (M : ℤ) = a := by omega
  have hWM : fvf_W (fvqc_emb h b X) M = ⟨List.replicate l (.ord .C), [.H]⟩ := by
    rw [fvqc_W_emb, hMb]; exact hv.2
  refine ⟨?_, ?_, hWM⟩
  · rw [fvf_J_eq_iff]
    refine ⟨by omega, by rw [hWM]; simp, fun j hj1 hj2 => ?_⟩
    rw [fvqc_W_emb]
    exact fve_hat_suffix hv (by omega) (by omega)
  · rw [fvqc_emb_apply, show -(M : ℤ) + b = a by omega]
    exact (fve_hat_first hab hv).1

lemma fvqc_hatE_noflex {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) :
    Demand.flex ∉ (window X (-(M : ℤ)) (-1)).orders := by
  have h3 := hX.2.2
  change fvf_W X M = _ at h3
  unfold fvf_W at h3
  rw [h3]
  simp

/-- `A_M^ℓ` only depends on the letters at `[-M,-1]`. -/
theorem fvqc_A_congr {N ℓ : ℕ} {t R b α ν : ℝ} {X X' : Seq}
    (hag : ∀ i, -(N : ℤ) ≤ i → i ≤ -1 → X i = X' i) (hX : X ∈ fvf_A N ℓ t R b α ν) :
    X' ∈ fvf_A N ℓ t R b α ν := by
  have hW : ∀ j ≤ N, fvf_W X j = fvf_W X' j := fun j hj =>
    fvf_W_congr fun i h1 h2 => hag i (by omega) h2
  obtain ⟨⟨⟨hJ, hXN, hWN⟩, hG⟩, hρJ, hC, hF, hcB⟩ := hX
  have hJ' : fvf_J X' = N := by
    rw [fvf_J_eq_iff] at hJ ⊢
    obtain ⟨h1, h2, h3⟩ := hJ
    exact ⟨h1, by rw [← hW N le_rfl]; exact h2, fun j hj1 hj2 => by
      rw [← hW j hj2.le]; exact h3 j hj1 hj2⟩
  have hρle : fvf_rho X N (fvf_m N t) (fvf_k N α) ≤ N :=
    Nat.find_min' (fvf_rhoP_ex X N (fvf_m N t) (fvf_k N α)) (Or.inl rfl)
  have hρ := fvqb_rho_congr (r := fvf_rho X N (fvf_m N t) (fvf_k N α))
    (fun j hj => hW j (hj.trans hρle)) rfl
  -- `G_N`
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hG
  have hmN : fvf_m N t ≤ N := by
    by_contra hlt
    push Not at hlt
    rw [hJ] at g1
    have : (N : ℕ∞) < fvf_m N t := by exact_mod_cast hlt
    exact absurd (g1.trans this) (lt_irrefl _)
  have hWm : ∀ j ≤ fvf_m N t, fvf_W X j = fvf_W X' j := fun j hj => hW j (hj.trans hmN)
  have hσ := fvqb_sigma_congr (k := fvf_k N α) hWm
  have hσle := fvqb_sigma_le X (fvf_m N t) (fvf_k N α)
  refine ⟨⟨⟨hJ', by rw [← hag _ (le_refl _) (by
      have := hJ; rw [fvf_J_eq_iff] at this; omega)]; exact hXN,
      by rw [← hW N le_rfl]; exact hWN⟩,
    ⟨fvqb_J_congr hWm g1, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [fvf_H, hWm _ le_rfl] using g2
  · simpa only [fvf_C, hWm _ le_rfl] using g3
  · intro j hj1 hj2; simpa only [fvf_H, hWm j hj2] using g4 j hj1 hj2
  · rw [← hσ]; simpa only [fvf_C, hWm _ hσle] using g5
  · intro j hj; simpa only [fvf_F, hWm j hj] using g6 j hj
  · rw [hρ, hJ']; rw [hJ] at hρJ; exact hρJ
  · rw [hρ]; simpa only [fvf_C, hW _ hρle] using hC
  · rw [hρ]; simpa only [fvf_F, hW _ hρle] using hF
  · rw [hρ, hJ']; rw [hJ] at hcB
    simp only [ENat.toNat_coe] at hcB ⊢
    rwa [← window_congr (fun i h1 h2 => hag i h1 (by omega)) le_rfl]

/-! ## The backwards path is determined by the interior -/

lemma fvqc_RW_succ (X : Seq) (b : Burger) (k : ℕ) :
    RW X b (k + 1) = RW X b k + val b (Y X (-1 - (k : ℤ))) := by
  have h := Sheffield.walk_sub_walk (fun i => val b (Y X i)) (-1 - (k : ℤ))
  unfold RW dB
  push_cast
  rw [show -1 - ((k : ℤ) + 1) = -1 - (k : ℤ) - 1 by ring]
  linarith

lemma fvqc_D_congr {N : ℕ} {X X' : Seq} (hY : ∀ i, -(N : ℤ) ≤ i → i ≤ -1 → Y X i = Y X' i) :
    ∀ k ≤ N, fvb_D X k = fvb_D X' k := by
  intro k
  induction k with
  | zero => intro _; simp [fvb_D, RW]
  | succ k ih =>
    intro hk
    have e := ih (by omega)
    simp only [fvb_D, Prod.mk.injEq] at e ⊢
    rw [fvqc_RW_succ, fvqc_RW_succ X' .H, fvqc_RW_succ, fvqc_RW_succ X' .C,
      hY _ (by omega) (by omega)]
    push_cast
    exact ⟨by rw [e.1], by rw [e.2]⟩

lemma fvqc_bp_congr_D {N : ℕ} {X X' : Seq} (h : ∀ k ≤ N, fvb_D X k = fvb_D X' k) :
    fvq_bp N X = fvq_bp N X' := by
  apply ContinuousMap.ext
  intro r
  simp only [fvq_bp, ContinuousMap.coe_mk]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [h (k + 1) (by omega), h k (by omega)]

/-- **On `Ê_M^ℓ` the backwards path only depends on the letters at `[-M,-1]`.** -/
theorem fvqc_bp_congr {M l : ℕ} {X X' : Seq} (hX : X ∈ fvf_hatE M l)
    (hag : ∀ i, -(M : ℤ) ≤ i → i ≤ -1 → X i = X' i) : fvq_bp M X = fvq_bp M X' :=
  fvqc_bp_congr_D (fvqc_D_congr fun i h1 h2 =>
    (fvqc_Y_congr_in (fvqc_hatE_noflex hX) hag h1 h2).1)

/-! ## Prefix conditions -/

lemma fvqc_seg_congr_of {X X' : Seq} {r : ℕ}
    (h : Sheffield.segment X (-(r : ℤ)) (-1) = Sheffield.segment X' (-(r : ℤ)) (-1)) :
    ∀ i, -(r : ℤ) ≤ i → i ≤ -1 → X i = X' i := by
  intro i h1 h2
  have e := congrArg (fun l : List Sym => l[(i + r).toNat]?) h
  simp only [Sheffield.Proved.IS.segment_eq_range] at e
  rw [show (-1 - -(r : ℤ) + 1).toNat = r by omega] at e
  have hlt : (i + r).toNat < r := by omega
  simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at e
  rwa [show -(r : ℤ) + ((i + r).toNat : ℤ) = i by omega] at e

lemma fvqc_j0_le_m {N : ℕ} {t : ℝ} (ht : 1 / 2 ≤ t) : fvq_j0 N t ≤ fvf_m N t := by
  unfold fvq_j0 fvf_m; apply Nat.floor_le_floor
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- `G_pre` is prefix-determined. -/
theorem fvqc_Gpre_congr {N : ℕ} {t b α ν : ℝ} {X X' : Seq}
    (h : Sheffield.segment X (-(fvq_j0 N t : ℤ)) (-1) =
      Sheffield.segment X' (-(fvq_j0 N t : ℤ)) (-1)) (hX : X ∈ fvq_Gpre N t b α ν) :
    X' ∈ fvq_Gpre N t b α ν := by
  have hW := fvqb_W_of_seg h
  obtain ⟨h1, h2, h3⟩ := hX
  have hσ := fvqb_sigma_congr (k := fvf_k N α) hW
  have hσle := fvqb_sigma_le X (fvq_j0 N t) (fvf_k N α)
  refine ⟨fvqb_J_congr hW h1, ?_, fun j hj => ?_⟩
  · rw [← hσ]; simpa only [fvf_C, hW _ hσle] using h2
  · simpa only [fvf_F, hW j hj] using h3 j hj

/-- `A_N^ℓ ⊆ G_pre`. -/
theorem fvqc_Gpre_of_A {N ℓ : ℕ} {t R b α ν : ℝ} (ht : 1 / 2 ≤ t) {X : Seq}
    (hX : X ∈ fvf_A N ℓ t R b α ν) : X ∈ fvq_Gpre N t b α ν := by
  obtain ⟨⟨-, g1, -, -, g4, g5, g6⟩, -⟩ := hX
  have hj := fvqc_j0_le_m (N := N) ht
  refine ⟨lt_of_le_of_lt (by exact_mod_cast hj) g1, ?_, fun j hj' => g6 j (hj'.trans hj)⟩
  rw [← fvqb_sigma_eq X hj (fun j h1 h2 => by have := g4 j (by unfold fvq_j0 at h1; omega) h2; omega)]
  exact g5

/-- The prefix conditions are prefix-determined. -/
theorem fvqc_prefOK_congr {M : ℕ} {t ν : ℝ} {K₀ : Set (ℝ × ℝ)} {X X' : Seq}
    (h : Sheffield.segment X (-(fvq_j0 M t : ℤ)) (-1) =
      Sheffield.segment X' (-(fvq_j0 M t : ℤ)) (-1)) (hX : fvqc_prefOK M t ν K₀ X) :
    fvqc_prefOK M t ν K₀ X' := by
  have hW := fvqb_W_of_seg h
  obtain ⟨h1, h2⟩ := hX
  refine ⟨by rw [← h]; exact h1, fun j hj => ?_⟩
  simpa only [fvf_F, hW j hj] using h2 j hj

/-- Parity on `Ê_M^ℓ`. -/
theorem fvqc_parity_of_hatE {M l : ℕ} {X : Seq} (hX : X ∈ fvf_hatE M l) : M % 2 = (l + 1) % 2 := by
  have h := fvf_w_len_par X M
  have h3 := hX.2.2
  change fvf_W X M = _ at h3
  rw [h3] at h
  simp [Reduced.length] at h
  omega

end FV
