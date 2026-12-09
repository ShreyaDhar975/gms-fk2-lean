import FV.Transfer48Mix2

/-!
# FV result 48 (Prop. `fv-transfer`): the small-boundary mixture decomposition

Proof of Prop. `fv-transfer`, l.4689-4720: "Reveal `a₀, b, l` and the two exterior words ...
the interior has exactly the iid word law conditioned on `ℰ_M^l`". We split `G_{n,q}` into the
finitely many pieces `fvu_piece n ξ a ε a' b M l` (`b = ι_n(a)`, `M = b - a₀`, `l = ℓ(b)`); on a
piece of positive mass the interior word `X_{a₀} ⋯ X_{b-1}` has the iid law conditioned on
`Ĥ E^l ∩ {ℰ_M^l}` (`fve_cond_interior`, using the exterior invariance `fvu_piece_inv`), which by
shift invariance is the law of `X_{-M} ⋯ X_{-1}` under `ℰ_M^l`; since `B_v = fvt_B M` of the
shifted word only reads the interior (`fvu_B_local`), the pushforward of `μ|_piece` under `fvu_V`
is `μ(piece) • fvu_nu p ξ ε M l`.

* `fvu_piece_law`: the law on one piece.
* `fvu_mixture3`: the decomposition indexed by `(b, M, l)`.
* **`fvu_mixture`**: the decomposition indexed by `(M, l)` (as requested).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.IS (DepOn)
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

lemma fvu_meas_seg' (a c : ℤ) (V : Set (List Sym)) : MeasurableSet {X : Seq | segment X a c ∈ V} := by
  have := fve_meas_seg a (c + 1) V
  simpa using this

/-- **The law on one piece.** -/
theorem fvu_piece_law (p : unitInterval) {n : ℕ} {ξ a ε a' : ℝ} {b M l : ℕ}
    (hpos : mu p (fvu_piece n ξ a ε a' b M l) ≠ 0) :
    ((mu p).restrict (fvu_piece n ξ a ε a' b M l)).map (fvu_V n ξ a) =
        mu p (fvu_piece n ξ a ε a' b M l) • fvu_nu p ξ ε M l ∧
      mu p (fve_E ξ ε M l) ≠ 0 := by
  set P := fvu_piece n ξ a ε a' b M l with hPdef
  have hPm : MeasurableSet P := fvu_piece_meas n ξ a ε a' b M l
  obtain ⟨X0, hX0⟩ := nonempty_of_measure_ne_zero hpos
  have hM1 : 1 ≤ M := (fvu_piece_hatE hX0).2.2.1
  set E := fve_E ξ ε M l
  let H' : Set (List Sym) := {w | ∃ Z ∈ E, segment Z (-(M : ℤ)) (-1) = w}
  let H : Set (List Sym) := {w | HatE l w} ∩ H'
  have segshift : ∀ X, segment (shiftBy (b : ℤ) X) (-(M : ℤ)) (-1) = segment X ((b : ℤ) - M) (b - 1) := by
    intro X
    rw [Sheffield.Proved.VC.segment_shiftBy]
    congr 1 <;> ring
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
  -- the function of the interior word
  let g : List Sym → fvx_E 1 := fun w =>
    if h : ∃ Z ∈ E, segment Z (-(M : ℤ)) (-1) = w then fvt_B M h.choose else 0
  have hg : ∀ Z ∈ E, g (segment Z (-(M : ℤ)) (-1)) = fvt_B M Z := by
    intro Z hZ
    have hex : ∃ Z' ∈ E, segment Z' (-(M : ℤ)) (-1) = segment Z (-(M : ℤ)) (-1) := ⟨Z, hZ, rfl⟩
    simp only [g, dif_pos hex]
    exact fvu_B_local hM1 hex.choose_spec.1 fun i h1 h2 => fvu_seg_eq hex.choose_spec.2 h1 h2
  have hV : ∀ X ∈ P, fvu_V n ξ a X = g (segment X ((b : ℤ) - M) (b - 1)) := by
    intro X hX
    have hE : shiftBy (b : ℤ) X ∈ E := by rw [← hHE, segshift]; exact hsub X hX
    obtain ⟨-, hb, hM, -⟩ := hX
    unfold fvu_V
    rw [hb, hM, ← segshift, hg _ hE]
  -- shift invariance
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
  have hEpos : mu p E ≠ 0 := by
    intro h0
    apply hpos
    refine measure_mono_null (t := {X : Seq | segment X ((b : ℤ) - M) (b - 1) ∈ H})
      (fun X hX => hsub X hX) ?_
    rw [hshift, hEset, h0]
  refine ⟨?_, hEpos⟩
  ext S hS
  rw [Measure.map_apply (fvu_V_meas n ξ a) hS, Measure.restrict_apply (fvu_V_meas n ξ a hS),
    Measure.smul_apply, smul_eq_mul, fvu_nu, Measure.map_apply (fvu_B_meas M) hS]
  let W : Set (List Sym) := g ⁻¹' S
  have e1 : fvu_V n ξ a ⁻¹' S ∩ P = P ∩ {X | segment X ((b : ℤ) - M) (b - 1) ∈ W} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, W]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← hV X h2]; exact h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨by rw [hV X h2]; exact h1, h2⟩
  rw [e1, ← cond_mul_eq_inter hPm, fve_cond_interior p hPm H hsub hinv hpos W, mul_comm]
  congr 1
  rw [cond_apply (fvu_meas_seg' _ _ H), cond_apply (fvu_E_meas ξ ε M l)]
  have e2 : {X : Seq | segment X ((b : ℤ) - M) (b - 1) ∈ H} ∩
      {X | segment X ((b : ℤ) - M) (b - 1) ∈ W} =
      {X : Seq | segment X ((b : ℤ) - M) (b - 1) ∈ H ∩ W} := rfl
  have e3 : {Z : Seq | segment Z (-(M : ℤ)) (-1) ∈ H ∩ W} = E ∩ fvt_B M ⁻¹' S := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, W]
    rw [hHE]
    constructor
    · rintro ⟨hZ, h⟩; exact ⟨hZ, by rw [← hg Z hZ]; exact h⟩
    · rintro ⟨hZ, h⟩; exact ⟨hZ, by rw [hg Z hZ]; exact h⟩
  rw [e2, hshift, hshift, e3, hEset]

lemma fvu_ell_le {n : ℕ} {ξ a ε a' : ℝ} {X : Seq} (hX : X ∈ fvu_G n ξ a ε a') :
    fvl_ell (fvl_hat (2 * n) X) (fvu_b n ξ a X) ≤ 2 * n := by
  obtain ⟨hok, h1, h2, -⟩ := fvu_G_data hX
  have hb2 := hok.2.1
  unfold fvl_ell window
  have := Sheffield.Proved.Frac.reduce_length_le (segment (fvl_hat (2 * n) X)
    (mOf (fvl_hat (2 * n) X) (fvu_b n ξ a X)) (fvu_b n ξ a X))
  rw [segment_length] at this
  simp only [Reduced.length] at this
  omega

/-- The mixture decomposition, indexed by `(b, M, l)`. -/
theorem fvu_mixture3 (p : unitInterval) (n : ℕ) (hn : 1 ≤ n) (ξ a ε a' : ℝ) :
    ∃ (s : Finset (ℕ × ℕ × ℕ)) (w : ℕ × ℕ × ℕ → ℝ≥0∞),
      (∀ k ∈ s, 2 * n ≤ k.2.1 + fvu_r ξ n ∧ 1 ≤ k.2.1 ∧ k.2.1 ≤ 2 * n ∧
        a' * (k.2.1 : ℝ) ^ (ξ / 2) ≤ k.2.2 ∧ (k.2.2 : ℝ) ≤ (k.2.1 : ℝ) ^ (ξ / 2) / a' ∧
        mu p (fve_E ξ ε k.2.1 k.2.2) ≠ 0) ∧
      ((mu p).restrict (fvu_G n ξ a ε a')).map (fvu_V n ξ a) =
        ∑ k ∈ s, w k • fvu_nu p ξ ε k.2.1 k.2.2 := by
  let P : ℕ × ℕ × ℕ → Set Seq := fun k => fvu_piece n ξ a ε a' k.1 k.2.1 k.2.2
  let T : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)
  let s := T.filter fun k => mu p (P k) ≠ 0
  refine ⟨s, fun k => mu p (P k), ?_, ?_⟩
  · intro k hk
    have hk0 := (Finset.mem_filter.1 hk).2
    obtain ⟨X, hX⟩ := nonempty_of_measure_ne_zero hk0
    have hspec := fvu_G_spec hn hX.1
    have hM1 := (fvu_piece_hatE hX).2.2.1
    obtain ⟨-, hb, hM, hl⟩ := hX
    rw [hb, hM, hl] at hspec
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := hspec
    exact ⟨h3, by omega, by omega, h5, h6, (fvu_piece_law p hk0).2⟩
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
  ext S hS
  have hVS := fvu_V_meas n ξ a hS
  rw [Measure.map_apply (fvu_V_meas n ξ a) hS, Measure.restrict_apply hVS, hU,
    Set.inter_iUnion₂, measure_biUnion_finset (fun k hk k' hk' hne =>
      (hdisj hk hk' hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun k _ => hVS.inter (hPm k)),
    FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_filter_of_ne (p := fun k => mu p (P k) ≠ 0) (fun k _ hk h0 =>
    hk (measure_mono_null Set.inter_subset_right h0))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := (Finset.mem_filter.1 hk).2
  have := congrArg (fun ν : Measure (fvx_E 1) => ν S) (fvu_piece_law p hk0).1
  rw [Measure.map_apply (fvu_V_meas n ξ a) hS, Measure.restrict_apply hVS] at this
  exact this

/-- **The mixture decomposition** (proof of Prop. `fv-transfer`, l.4689-4720): the pushforward of
`μ_p|_{G_{n,q}}` under the interior block path `fvu_V` is a finite combination of the
small-boundary component laws `fvu_nu p ξ ε M l`, over admissible `(M, l)`. -/
theorem fvu_mixture (p : unitInterval) (n : ℕ) (hn : 1 ≤ n) (ξ a ε a' : ℝ) :
    ∃ (s : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ≥0∞),
      (∀ k ∈ s, 2 * n ≤ k.1 + fvu_r ξ n ∧ 1 ≤ k.1 ∧ k.1 ≤ 2 * n ∧
        a' * (k.1 : ℝ) ^ (ξ / 2) ≤ k.2 ∧ (k.2 : ℝ) ≤ (k.1 : ℝ) ^ (ξ / 2) / a' ∧
        mu p (fve_E ξ ε k.1 k.2) ≠ 0) ∧
      ((mu p).restrict (fvu_G n ξ a ε a')).map (fvu_V n ξ a) =
        ∑ k ∈ s, w k • fvu_nu p ξ ε k.1 k.2 := by
  obtain ⟨s, w, hs, he⟩ := fvu_mixture3 p n hn ξ a ε a'
  refine ⟨s.image Prod.snd, fun m => ∑ k ∈ s with k.2 = m, w k, ?_, ?_⟩
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
    exact hs k hk
  · rw [he, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := s.image Prod.snd)
      (fun k hk => Finset.mem_image_of_mem _ hk)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]

end FV
