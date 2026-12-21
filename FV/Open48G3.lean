import FV.Open48G2
import FV.Open48G1

/-!
# FV result 48, graph property: the joint mixture decomposition

* `fvp_g_piece_obs`: on one piece `(b, M, l)` of the good event `G_{n,q}`, the law of any
  observable of the interior word `shiftBy b X` which depends only on the coordinates
  `-M, …, -1` (on `ℰ_M^l`) is the law of that observable under `ℰ_M^l` (generalizes
  `fvu_piece_law` from the block path to arbitrary local observables, e.g. the pair
  (block path, block mark)).
* `fvp_g_mix_bound`: the joint mixture bound: if every admissible component law of
  `(fvt_B M, blockMark M · win')` (with the piece's transported window `win'`) gives `U` mass
  `≤ c`, then `μ(G ∩ {(V_n, m'_n) ∈ U}) ≤ c μ(G)`, where `m'_n` is the block mark of the interior
  word in the transported window.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open Sheffield.Proved.VC (shiftBy)
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

/-- **The law of a local observable on one piece.** -/
theorem fvp_g_piece_obs (p : unitInterval) {n : ℕ} {ξ a ε a' : ℝ} {b M l : ℕ}
    (hpos : mu p (fvu_piece n ξ a ε a' b M l) ≠ 0) {β : Type*}
    (h : Seq → β)
    (hloc : ∀ Z Z' : Seq, Z ∈ fve_E ξ ε M l →
      (∀ i, -(M : ℤ) ≤ i → i ≤ -1 → Z i = Z' i) → h Z = h Z')
    (S : Set β) :
    mu p (fvu_piece n ξ a ε a' b M l ∩ {X | h (shiftBy (b : ℤ) X) ∈ S}) =
      mu p (fvu_piece n ξ a ε a' b M l) * (mu p)[|fve_E ξ ε M l] (h ⁻¹' S) := by
  set P := fvu_piece n ξ a ε a' b M l with hPdef
  have hPm : MeasurableSet P := fvu_piece_meas n ξ a ε a' b M l
  obtain ⟨X0, hX0⟩ := nonempty_of_measure_ne_zero hpos
  have hM1 : 1 ≤ M := (fvu_piece_hatE hX0).2.2.1
  set E := fve_E ξ ε M l
  let H' : Set (List Sym) := {w | ∃ Z ∈ E, segment Z (-(M : ℤ)) (-1) = w}
  let H : Set (List Sym) := {w | HatE l w} ∩ H'
  have segshift : ∀ X, segment (shiftBy (b : ℤ) X) (-(M : ℤ)) (-1) =
      segment X ((b : ℤ) - M) (b - 1) := by
    intro X
    rw [Sheffield.Proved.VC.segment_shiftBy]
    congr 1; ring
  have hHE : ∀ Z, segment Z (-(M : ℤ)) (-1) ∈ H ↔ Z ∈ E := by
    intro Z
    constructor
    · rintro ⟨-, Z', hZ', heq⟩
      exact (fvu_E_dep ξ ε hM1 l Z' Z (fun i hi => by
        simp only [Finset.mem_Icc] at hi; exact fvu_seg_eq heq hi.1 hi.2)).1 hZ'
    · intro hZ; exact ⟨fvu_E_hatE hZ, Z, hZ, rfl⟩
  have hsub : ∀ X ∈ P, segment X ((b : ℤ) - M) (b - 1) ∈ H := by
    intro X hX
    rw [← segshift, hHE]
    obtain ⟨hG, hb, hM, hl⟩ := hX
    have := (fvu_G_spec (n := n) (by
      obtain ⟨-, ha1, -, hb2, -⟩ := fvu_piece_hatE hX0; omega) hG).2.2.2.1
    rw [hb, hM, hl] at this
    exact this
  have hinv : ∀ X X', X ∈ P → (∀ i, (i < (b : ℤ) - M ∨ (b : ℤ) ≤ i) → X' i = X i) →
      segment X' ((b : ℤ) - M) (b - 1) ∈ H → X' ∈ P := by
    intro X X' hX hext hH
    have hE' : shiftBy (b : ℤ) X' ∈ E := by rw [← hHE, segshift]; exact hH
    exact fvu_piece_inv hX hext hH.1 hE'
  let g : List Sym → β := fun w =>
    if hex : ∃ Z ∈ E, segment Z (-(M : ℤ)) (-1) = w then h hex.choose else h X0
  have hg : ∀ Z ∈ E, g (segment Z (-(M : ℤ)) (-1)) = h Z := by
    intro Z hZ
    have hex : ∃ Z' ∈ E, segment Z' (-(M : ℤ)) (-1) = segment Z (-(M : ℤ)) (-1) := ⟨Z, hZ, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact hloc _ _ hex.choose_spec.1 fun i h1 h2 => fvu_seg_eq hex.choose_spec.2 h1 h2
  have hV : ∀ X ∈ P, h (shiftBy (b : ℤ) X) = g (segment X ((b : ℤ) - M) (b - 1)) := by
    intro X hX
    have hE : shiftBy (b : ℤ) X ∈ E := by rw [← hHE, segshift]; exact hsub X hX
    rw [← segshift, hg _ hE]
  have hshift : ∀ V : Set (List Sym), mu p {X | segment X ((b : ℤ) - M) (b - 1) ∈ V} =
      mu p {Z | segment Z (-(M : ℤ)) (-1) ∈ V} := by
    intro V
    rw [← (Sheffield.Proved.VC.mp_shiftBy p (b : ℤ)).measure_preimage
      (s := {Z : Seq | segment Z (-(M : ℤ)) (-1) ∈ V}) (fvu_meas_seg' _ _ V).nullMeasurableSet]
    congr 1
    ext X
    show segment X ((b : ℤ) - M) (b - 1) ∈ V ↔ segment (shiftBy (b : ℤ) X) (-(M : ℤ)) (-1) ∈ V
    rw [segshift]
  have hEset : {Z : Seq | segment Z (-(M : ℤ)) (-1) ∈ H} = E := by
    ext Z; exact hHE Z
  let W : Set (List Sym) := g ⁻¹' S
  have e1 : P ∩ {X | h (shiftBy (b : ℤ) X) ∈ S} =
      P ∩ {X | segment X ((b : ℤ) - M) (b - 1) ∈ W} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, W, Set.mem_preimage]
    constructor
    · rintro ⟨h2, h1⟩; exact ⟨h2, by rw [← hV X h2]; exact h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h2, by rw [hV X h2]; exact h1⟩
  rw [e1, ← cond_mul_eq_inter hPm, fve_cond_interior p hPm H hsub hinv hpos W, mul_comm]
  congr 1
  rw [cond_apply (fvu_meas_seg' _ _ H), cond_apply (fvu_E_meas ξ ε M l)]
  have e2 : {X : Seq | segment X ((b : ℤ) - M) (b - 1) ∈ H} ∩
      {X | segment X ((b : ℤ) - M) (b - 1) ∈ W} =
      {X : Seq | segment X ((b : ℤ) - M) (b - 1) ∈ H ∩ W} := rfl
  have e3 : {Z : Seq | segment Z (-(M : ℤ)) (-1) ∈ H ∩ W} = E ∩ h ⁻¹' S := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, W]
    rw [hHE]
    constructor
    · rintro ⟨hZ, h'⟩; exact ⟨hZ, by rw [← hg Z hZ]; exact h'⟩
    · rintro ⟨hZ, h'⟩; exact ⟨hZ, by rw [hg Z hZ]; exact h'⟩
  rw [e2, hshift, hshift, e3, hEset]

/-- The joint observable of a component: block path and block mark in the window `w`. -/
def fvp_g_obs (M : ℕ) (w : ℝ × ℝ × ℝ) (Y : Seq) : fvx_E 1 × (ℝ × ℝ × ℝ) :=
  (fvt_B M Y, fvp_g_blockMark M Y w)

lemma fvp_g_obs_meas (M : ℕ) (w : ℝ × ℝ × ℝ) : Measurable (fvp_g_obs M w) :=
  (fvu_B_meas M).prodMk (fvp_g_blockMark_meas M w)

lemma fvp_g_obs_local {ξ ε : ℝ} {M l : ℕ} (hM : 1 ≤ M) (w : ℝ × ℝ × ℝ) (Z Z' : Seq)
    (hZ : Z ∈ fve_E ξ ε M l) (h : ∀ i, -(M : ℤ) ≤ i → i ≤ -1 → Z i = Z' i) :
    fvp_g_obs M w Z = fvp_g_obs M w Z' :=
  Prod.ext (fvu_B_local hM hZ h)
    (fvp_g_blockMark_congr (fun i hi => by
      simp only [Finset.mem_Icc] at hi; exact h i hi.1 hi.2) w)

/-- The interior block mark `m'_n`: block mark of the interior word in the transported window. -/
def fvp_g_mk' (n : ℕ) (ξ a : ℝ) (win : ℝ × ℝ × ℝ) (X : Seq) : ℝ × ℝ × ℝ :=
  fvp_g_blockMark (fvu_M n ξ a X) (shiftBy (fvu_b n ξ a X : ℤ) X)
    (fvp_g_affW (fvp_g_c n (fvu_b n ξ a X)) (fvp_g_d n (fvu_M n ξ a X)) win)

/-- **The joint mixture bound.** -/
theorem fvp_g_mix_bound (p : unitInterval) {n : ℕ} (hn : 1 ≤ n) (ξ a ε a' : ℝ)
    (win : ℝ × ℝ × ℝ) (U : Set (fvx_E 1 × (ℝ × ℝ × ℝ))) (c : ℝ≥0∞)
    (hc : ∀ b M l : ℕ, M + 1 ≤ b → b ≤ 2 * n → 2 * n ≤ M + fvu_r ξ n → 1 ≤ M →
      a' * (M : ℝ) ^ (ξ / 2) ≤ l → (l : ℝ) ≤ (M : ℝ) ^ (ξ / 2) / a' →
      mu p (fve_E ξ ε M l) ≠ 0 →
      (mu p)[|fve_E ξ ε M l]
        (fvp_g_obs M (fvp_g_affW (fvp_g_c n b) (fvp_g_d n M) win) ⁻¹' U) ≤ c) :
    mu p (fvu_G n ξ a ε a' ∩ {X | (fvu_V n ξ a X, fvp_g_mk' n ξ a win X) ∈ U}) ≤
      c * mu p (fvu_G n ξ a ε a') := by
  let P : ℕ × ℕ × ℕ → Set Seq := fun k => fvu_piece n ξ a ε a' k.1 k.2.1 k.2.2
  let T : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)
  let Ob : ℕ × ℕ × ℕ → Seq → fvx_E 1 × (ℝ × ℝ × ℝ) := fun k =>
    fvp_g_obs k.2.1 (fvp_g_affW (fvp_g_c n k.1) (fvp_g_d n k.2.1) win)
  have hU : fvu_G n ξ a ε a' = ⋃ k ∈ T, P k := by
    ext X
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hX
      have hspec := fvu_G_spec hn hX
      refine ⟨(fvu_b n ξ a X, fvu_M n ξ a X, fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X)), ?_,
        hX, rfl, rfl, rfl⟩
      simp only [T, Finset.mem_product, Finset.mem_range]
      have := fvu_ell_le hX
      omega
    · rintro ⟨k, -, hk⟩; exact hk.1
  have hdisj : (T : Set (ℕ × ℕ × ℕ)).Pairwise (Function.onFun Disjoint P) := by
    intro k _ k' _ hne
    refine Set.disjoint_left.2 fun X hX hX' => hne ?_
    obtain ⟨-, h1, h2, h3⟩ := hX
    obtain ⟨-, h1', h2', h3'⟩ := hX'
    have e1 : k.1 = k'.1 := h1.symm.trans h1'
    exact Prod.ext e1 (Prod.ext (h2.symm.trans h2') (by rw [← h3, ← h3', e1]))
  have hPm : ∀ k, MeasurableSet (P k) := fun k => fvu_piece_meas n ξ a ε a' _ _ _
  have hsub : fvu_G n ξ a ε a' ∩ {X | (fvu_V n ξ a X, fvp_g_mk' n ξ a win X) ∈ U} ⊆
      ⋃ k ∈ T, (P k ∩ {X | Ob k (shiftBy (k.1 : ℤ) X) ∈ U}) := by
    rintro X ⟨hX, hXU⟩
    rw [hU] at hX
    simp only [Set.mem_iUnion, exists_prop] at hX ⊢
    obtain ⟨k, hkT, hk⟩ := hX
    refine ⟨k, hkT, hk, ?_⟩
    obtain ⟨-, hb, hM, -⟩ := hk
    simp only [Set.mem_ofPred_eq] at hXU ⊢
    simp only [fvu_V, fvp_g_mk', hb, hM] at hXU
    exact hXU
  have hpiece : ∀ k ∈ T, mu p (P k ∩ {X | Ob k (shiftBy (k.1 : ℤ) X) ∈ U}) ≤ c * mu p (P k) := by
    intro k _
    by_cases hk0 : mu p (P k) = 0
    · rw [hk0, mul_zero]; exact (measure_mono inter_subset_left).trans hk0.le
    obtain ⟨X, hX⟩ := nonempty_of_measure_ne_zero hk0
    have hspec := fvu_G_spec hn hX.1
    have hM1 := (fvu_piece_hatE hX).2.2.1
    obtain ⟨-, hb, hM, hl⟩ := hX
    rw [hb, hM, hl] at hspec
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := hspec
    have hE := (fvu_piece_law p hk0).2
    rw [fvp_g_piece_obs p hk0 (Ob k) (fun Z Z' hZ h => fvp_g_obs_local hM1 _ Z Z' hZ h) U,
      mul_comm]
    gcongr
    exact hc _ _ _ h1 h2 h3 hM1 h5 h6 hE
  calc _ ≤ mu p (⋃ k ∈ T, (P k ∩ {X | Ob k (shiftBy (k.1 : ℤ) X) ∈ U})) := measure_mono hsub
    _ ≤ ∑ k ∈ T, mu p (P k ∩ {X | Ob k (shiftBy (k.1 : ℤ) X) ∈ U}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ T, c * mu p (P k) := Finset.sum_le_sum hpiece
    _ = c * mu p (fvu_G n ξ a ε a') := by
        rw [← Finset.mul_sum, hU, measure_biUnion_finset hdisj (fun k _ => hPm k)]

end FV
