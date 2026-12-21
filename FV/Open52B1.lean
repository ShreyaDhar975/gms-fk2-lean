import FV.Open52BDefs

/-!
# FV §14–15 (`fvqb_CAT`), part 1: deterministic word facts

* `fvqb_cat x X'`: the word with prefix `x` at `[-|x|, -1]` and fresh past `X'` (shifted).
* `fvqb_RW_bounds`: for a burger-free window, the resolved count `-D_j` lies between the typed
  order count and typed + flexible counts (`‖-D_j - (H_j, C_j)‖_∞ ≤ F_j`).
* `fvqb_RW_at_J`: at the first burger time `J`, `-D_J` has a negative coordinate.
* `fvqb_cF_cat`: `F_{|x|+i}(x-prefixed word) ≤ F_i(fresh) + F(x)`.
* `fvqb_shield_congr`: Lemma 49's history hypothesis depends only on the history.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

/-! ## Concatenation -/

/-- The word with prefix `x` at positions `[-|x|, -1]` and the fresh past `X'` before it
(`X'` shifted by `|x|`; also used at nonnegative positions). -/
def fvqb_cat (x : List Sym) (X' : Seq) : Seq := fun i =>
  if -(x.length : ℤ) ≤ i ∧ i ≤ -1 then x.getD (i + x.length).toNat .flex else X' (i + x.length)

lemma fvqb_cat_out {x : List Sym} {X' : Seq} {i : ℤ} (h : i < -(x.length : ℤ)) :
    fvqb_cat x X' i = X' (i + x.length) := by
  unfold fvqb_cat; rw [if_neg (by omega)]

lemma fvqb_cat_mem (x : List Sym) (X' : Seq) : fvqb_cat x X' ∈ fvf_cyl x.length x := by
  simp only [fvf_cyl, Set.mem_setOf_eq]
  rw [Sheffield.Proved.IS.segment_eq_range, show (-1 - -(x.length : ℤ) + 1).toNat = x.length by
    omega]
  apply List.ext_getElem (by simp)
  intro q h1 h2
  simp only [List.getElem_map, List.getElem_range, fvqb_cat]
  rw [if_pos (by simp at h1; omega)]
  rw [show (-(x.length : ℤ) + (q : ℤ) + x.length).toNat = q by omega]
  simp [List.getElem?_eq_getElem h2]

lemma fvqb_seg_cat_fresh (x : List Sym) (X' : Seq) (i : ℕ) :
    segment (fvqb_cat x X') (-((x.length + i : ℕ) : ℤ)) (-(x.length : ℤ) - 1) =
      segment X' (-(i : ℤ)) (-1) := by
  rw [Sheffield.Proved.IS.segment_eq_range, Sheffield.Proved.IS.segment_eq_range,
    show (-(x.length : ℤ) - 1 - -((x.length + i : ℕ) : ℤ) + 1).toNat = i by push_cast; omega,
    show (-1 - -(i : ℤ) + 1).toNat = i by omega]
  apply List.map_congr_left
  intro q hq
  rw [List.mem_range] at hq
  rw [fvqb_cat_out (by push_cast; omega)]
  congr 1; push_cast; ring

lemma fvqb_W_cat (x : List Sym) (X' : Seq) (i : ℕ) :
    fvf_W (fvqb_cat x X') (x.length + i) = reduce (segment X' (-(i : ℤ)) (-1) ++ x) := by
  unfold fvf_W window
  rw [Sheffield.Proved.segment_append _ _ (-(x.length : ℤ) - 1) _ (by push_cast; omega)
    (by omega), fvqb_seg_cat_fresh, show -(x.length : ℤ) - 1 + 1 = -(x.length : ℤ) by ring]
  have := fvqb_cat_mem x X'
  simp only [fvf_cyl, Set.mem_setOf_eq] at this
  rw [this]

/-- Agreement of the shifted concatenation with the fresh past at negative positions. -/
lemma fvqb_shift_cat (x : List Sym) (X' : Seq) {i : ℤ} (hi : i ≤ -1) :
    Sheffield.Proved.IS.shiftBy (-(x.length : ℤ)) (fvqb_cat x X') i = X' i := by
  simp only [Sheffield.Proved.IS.shiftBy]
  rw [fvqb_cat_out (by omega)]
  congr 1; ring

/-! ## Flexible orders under concatenation -/

lemma fvqb_foldl_fill_orders (os : List Demand) (r : Reduced) :
    ∃ l, l.Sublist os ∧ (os.foldl Reduced.fill r).orders = r.orders ++ l := by
  induction os generalizing r with
  | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
  | cons o os ih =>
    obtain ⟨l', hl', he⟩ := ih (r.fill o)
    simp only [List.foldl_cons]
    rw [he]
    unfold Reduced.fill
    split
    · exact ⟨l', hl'.cons o, rfl⟩
    · exact ⟨o :: l', hl'.cons₂ o, by simp⟩

lemma fvqb_cF_uv (u v : List Sym) : cF (reduce (u ++ v)) ≤ cF (reduce u) + cF (reduce v) := by
  rw [GMS.XA.reduce_uv]
  obtain ⟨l, hl, he⟩ := fvqb_foldl_fill_orders (reduce v).orders (reduce u)
  simp only [cF]
  rw [he, List.count_append]
  have := hl.count_le Demand.flex
  omega

lemma fvqb_cF_cat (x : List Sym) (X' : Seq) (i : ℕ) :
    fvf_F (fvqb_cat x X') (x.length + i) ≤ fvf_F X' i + cF (reduce x) := by
  unfold fvf_F
  rw [fvqb_W_cat]
  exact fvqb_cF_uv _ _

lemma fvqb_cF_succ (X : Seq) (j : ℕ) : fvf_F X (j + 1) ≤ fvf_F X j + 1 := by
  unfold fvf_F cF
  rw [fvf_W_succ]
  rcases X (-((j + 1 : ℕ) : ℤ)) with b | b | _
  · simp only [Reduced.stepLeft]
    split
    · rename_i x os' h
      obtain ⟨u, v, hu, rfl, -, -⟩ := Sheffield.Proved.extractFirst_spec _ _ x os' h
      rw [hu]; simp [List.count_append, List.count_cons]; omega
    · simp
  · simp [Reduced.stepLeft]
  · simp [Reduced.stepLeft]

/-! ## Resolved versus typed counts -/

/-- `(H_j, C_j)` as a real vector. -/
def fvqb_T (X : Seq) (j : ℕ) : ℝ × ℝ := ((fvf_H X j : ℝ), (fvf_C X j : ℝ))

lemma fvqb_T_zero (X : Seq) : fvqb_T X 0 = 0 := by
  simp [fvqb_T, fvf_H, fvf_C, fvf_W_zero, cO, Reduced.empty]

lemma fvqb_RW_bounds {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (b : Burger) (j : ℕ)
    (hb : (fvf_W X j).burgers = []) :
    (cO (fvf_W X j) b : ℝ) ≤ -(RW X b j : ℝ) ∧
      -(RW X b j : ℝ) ≤ cO (fvf_W X j) b + cF (fvf_W X j) := by
  have h := GMS.AO.walk_net hX b (j := -1 - (j : ℤ)) (k := -1) (by omega)
  rw [show -1 - (j : ℤ) + 1 = -(j : ℤ) by ring] at h
  have hW : window X (-(j : ℤ)) (-1) = fvf_W X j := rfl
  rw [hW] at h
  have hB : (cB (fvf_W X j) b : ℝ) = 0 := by simp [cB, hb]
  rw [hB] at h
  have hR : (RW X b j : ℝ) = (dB X b (-1) : ℝ) - dB X b (-1 - (j : ℤ)) := by
    simp [RW]
  rw [hR]
  constructor <;> linarith [h.1, h.2]

lemma fvqb_RW_succ (X : Seq) (b : Burger) (j : ℕ) :
    RW X b (j + 1) = RW X b j + val b (Y X (-((j + 1 : ℕ) : ℤ))) := by
  have h := Sheffield.walk_sub_walk (fun i => val b (Y X i)) (-1 - (j : ℤ))
  simp only [RW, dB] at h ⊢
  rw [show -1 - (j : ℤ) - 1 = -1 - ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h
  rw [show -((j + 1 : ℕ) : ℤ) = -1 - (j : ℤ) by push_cast; ring]
  linarith

lemma fvqb_Y_burger {X : Seq} {i : ℤ} {b : Burger} (h : X i = .burger b) : Y X i = .burger b := by
  unfold Y; rw [h]

/-- At the first burger time `J = n`, some coordinate of `-D_n` is negative. -/
lemma fvqb_RW_at_J {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {n : ℕ} (hJ : fvf_J X = n) :
    ∃ b, -(RW X b n : ℝ) < 0 := by
  obtain ⟨h1, h2, h3⟩ := (fvf_J_eq_iff X n).1 hJ
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hprev : (fvf_W X n').burgers = [] := by
    rcases Nat.eq_zero_or_pos n' with h0 | hpos
    · subst h0; simp [fvf_W_zero, Reduced.empty]
    · exact h3 n' hpos (by omega)
  rw [fvf_W_succ] at h2
  rcases hXn : X (-((n' + 1 : ℕ) : ℤ)) with b | b | _
  · rw [hXn] at h2
    simp only [Reduced.stepLeft] at h2
    split at h2
    · exact absurd hprev h2
    · rename_i hnone
      have hall := Sheffield.Proved.extractFirst_none _ _ hnone
      have hO : cO (fvf_W X n') b = 0 := by
        unfold cO
        exact List.count_eq_zero.2 fun hm => by
          have := hall _ hm; simp [Demand.fills] at this
      have hF : cF (fvf_W X n') = 0 := by
        unfold cF
        exact List.count_eq_zero.2 fun hm => by
          have := hall _ hm; simp [Demand.fills] at this
      obtain ⟨g1, g2⟩ := fvqb_RW_bounds hX b n' hprev
      rw [hO] at g1; rw [hO, hF] at g2
      simp only [Nat.cast_zero] at g1 g2
      have hY : Y X (-((n' + 1 : ℕ) : ℤ)) = .burger b := fvqb_Y_burger hXn
      refine ⟨b, ?_⟩
      rw [fvqb_RW_succ, hY, val_burger, if_pos rfl]
      push_cast
      linarith
  · rw [hXn] at h2; simp [Reduced.stepLeft] at h2; exact absurd hprev h2
  · rw [hXn] at h2; simp [Reduced.stepLeft] at h2; exact absurd hprev h2

/-- `‖-D_j - (H_j, C_j)‖ ≤ F_j` for a burger-free window. -/
lemma fvqb_DT_norm {X : Seq} (hX : ∀ k, Y X k ≠ .flex) (j : ℕ)
    (hb : (fvf_W X j).burgers = []) :
    ‖fvb_D X j + fvqb_T X j‖ ≤ fvf_F X j := by
  obtain ⟨a1, a2⟩ := fvqb_RW_bounds hX .H j hb
  obtain ⟨c1, c2⟩ := fvqb_RW_bounds hX .C j hb
  simp only [fvb_D, fvqb_T, fvf_H, fvf_C, fvf_F, Prod.norm_def, Prod.fst_add, Prod.snd_add,
    Real.norm_eq_abs]
  refine max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-! ## The history hypothesis of Lemma 49 depends only on the history -/

lemma fvqb_findGreatest_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {m : ℕ}
    (h : ∀ j ≤ m, (P j ↔ Q j)) : Nat.findGreatest P m = Nat.findGreatest Q m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih (fun j hj => h j (by omega))]
    by_cases hp : P (n + 1)
    · rw [if_pos hp, if_pos ((h _ le_rfl).1 hp)]
    · rw [if_neg hp, if_neg (fun hq => hp ((h _ le_rfl).2 hq))]

lemma fvqb_sigma_congr {X X' : Seq} {m k : ℕ} (hW : ∀ j ≤ m, fvf_W X j = fvf_W X' j) :
    fvf_sigma X m k = fvf_sigma X' m k := by
  unfold fvf_sigma
  congr 1
  exact fvqb_findGreatest_congr fun j hj => by simp only [fvf_H, hW j hj]

lemma fvqb_sigma_le (X : Seq) (m k : ℕ) : fvf_sigma X m k - 1 ≤ m := by
  unfold fvf_sigma
  have := Nat.findGreatest_le (P := fun j => fvf_H X j ≤ k) m
  omega

lemma fvqb_rho_congr {X X' : Seq} {N m k r : ℕ} (hW : ∀ j ≤ r, fvf_W X j = fvf_W X' j)
    (h : fvf_rho X N m k = r) : fvf_rho X' N m k = r := by
  have hP : ∀ j ≤ r, (fvf_rhoP X N m k j ↔ fvf_rhoP X' N m k j) := by
    intro j hj
    simp only [fvf_rhoP, fvf_H, hW j hj]
  unfold fvf_rho at h ⊢
  rw [Nat.find_eq_iff] at h ⊢
  exact ⟨(hP r le_rfl).1 h.1, fun n hn hP' => h.2 n hn ((hP n hn.le).2 hP')⟩

lemma fvqb_m_le_N {N : ℕ} {t : ℝ} (ht : t ≤ 1) : fvf_m N t ≤ N := by
  unfold fvf_m
  apply Nat.floor_le_of_le
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

lemma fvqb_shield_m_le {N : ℕ} {t R b α ν : ℝ} {r : ℕ} {X : Seq} (ht : t ≤ 1)
    (h : fvf_ShieldHyp N t R b α ν r X) : fvf_m N t ≤ r := by
  obtain ⟨-, hρ, hJ, -, -⟩ := h
  by_contra hlt
  push_neg at hlt
  have hs := Nat.find_spec (fvf_rhoP_ex X N (fvf_m N t) (fvf_k N α))
  have e : Nat.find (fvf_rhoP_ex X N (fvf_m N t) (fvf_k N α)) = r := hρ
  rw [e] at hs
  rcases hs with h1 | h1 | h1
  · have := fvqb_m_le_N (N := N) ht; omega
  · omega
  · exact h1.2 ((fvf_J_lt_iff X r).1 hJ r h1.1 le_rfl)

lemma fvqb_J_congr {X X' : Seq} {r : ℕ} (hW : ∀ j ≤ r, fvf_W X j = fvf_W X' j)
    (h : (r : ℕ∞) < fvf_J X) : (r : ℕ∞) < fvf_J X' := by
  rw [fvf_J_lt_iff] at h ⊢
  intro j h1 h2
  rw [← hW j h2]; exact h j h1 h2

lemma fvqb_shield_congr {N : ℕ} {t R b α ν : ℝ} {r : ℕ} {X X' : Seq} (ht : t ≤ 1)
    (hW : ∀ j ≤ r, fvf_W X j = fvf_W X' j) (h : fvf_ShieldHyp N t R b α ν r X) :
    fvf_ShieldHyp N t R b α ν r X' := by
  have hm := fvqb_shield_m_le ht h
  obtain ⟨⟨g1, g2, g3, g4, g5, g6⟩, hρ, hJ, hC, hF⟩ := h
  have hWm : ∀ j ≤ fvf_m N t, fvf_W X j = fvf_W X' j := fun j hj => hW j (by omega)
  have hσ := fvqb_sigma_congr (k := fvf_k N α) hWm
  have hσle := fvqb_sigma_le X (fvf_m N t) (fvf_k N α)
  refine ⟨⟨fvqb_J_congr hWm g1, ?_, ?_, ?_, ?_, ?_⟩, fvqb_rho_congr hW hρ, fvqb_J_congr hW hJ,
    ?_, ?_⟩
  · simpa only [fvf_H, hWm _ le_rfl] using g2
  · simpa only [fvf_C, hWm _ le_rfl] using g3
  · intro j hj1 hj2; simpa only [fvf_H, hWm j hj2] using g4 j hj1 hj2
  · rw [← hσ]; simpa only [fvf_C, hWm _ hσle] using g5
  · intro j hj; simpa only [fvf_F, hWm j hj] using g6 j hj
  · simpa only [fvf_C, hW r le_rfl] using hC
  · simpa only [fvf_F, hW r le_rfl] using hF

/-- Agreement of windows from agreement of a segment. -/
lemma fvqb_W_of_seg {X X' : Seq} {r : ℕ}
    (h : segment X (-(r : ℤ)) (-1) = segment X' (-(r : ℤ)) (-1)) :
    ∀ j ≤ r, fvf_W X j = fvf_W X' j := by
  have hi : ∀ i, -(r : ℤ) ≤ i → i ≤ -1 → X i = X' i := by
    intro i h1 h2
    have e := congrArg (fun l : List Sym => l[(i + r).toNat]?) h
    simp only [Sheffield.Proved.IS.segment_eq_range] at e
    rw [show (-1 - -(r : ℤ) + 1).toNat = r by omega] at e
    have hlt : (i + r).toNat < r := by omega
    simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at e
    rwa [show -(r : ℤ) + ((i + r).toNat : ℤ) = i by omega] at e
  intro j hj
  exact fvf_W_congr fun i h1 h2 => hi i (by omega) h2

/-! ## Facts on `A_N^ℓ` -/

lemma fvqb_A_props {N ℓ : ℕ} {t R b α ν : ℝ} {X : Seq} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1)
    (hX : X ∈ fvf_A N ℓ t R b α ν) :
    fvf_ShieldHyp N t R b α ν (fvf_rho X N (fvf_m N t) (fvf_k N α)) X ∧
      fvf_rho X N (fvf_m N t) (fvf_k N α) < N ∧
      fvf_m N t + 1 ≤ fvf_rho X N (fvf_m N t) (fvf_k N α) ∧ fvf_J X = N := by
  obtain ⟨⟨⟨hJN, -, -⟩, hG⟩, hρJ, hC, hF, -⟩ := hX
  set ρ := fvf_rho X N (fvf_m N t) (fvf_k N α) with hρdef
  have hSH : fvf_ShieldHyp N t R b α ν ρ X := ⟨hG, rfl, hρJ, hC, hF⟩
  have hρN : ρ < N := by rw [hJN] at hρJ; exact_mod_cast hρJ
  refine ⟨hSH, hρN, ?_, hJN⟩
  have hm := fvqb_shield_m_le ht2 hSH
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

/-- `σ` computed with `m` equals `σ` computed with `j₀` if `H > k` on `(j₀, m]`. -/
lemma fvqb_sigma_eq (X : Seq) {j₀ m k : ℕ} (hjm : j₀ ≤ m)
    (h : ∀ j, j₀ < j → j ≤ m → k < fvf_H X j) : fvf_sigma X m k = fvf_sigma X j₀ k := by
  unfold fvf_sigma
  congr 1
  induction m, hjm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [Nat.findGreatest_succ, if_neg (by have := h (n + 1) (by omega) le_rfl; omega)]
    exact ih fun j h1 h2 => h j h1 (by omega)

end FV
