import FV.Transfer48Defs
import FV.EndpointCount
import GMSConeTimes.CLMarkov

/-!
# FV result 48, mixture step (part 1): locality of `ℰ_M^l` and of the block path

* `fvu_E_dep`: `ℰ_M^l(ε) = fve_E ξ ε M l` depends only on `X_{-M} ⋯ X_{-1}` (`M ≥ 1`).
* `fvu_E_hatE`: on `ℰ_M^l`, the word `X_{-M} ⋯ X_{-1}` satisfies `Ĥ E^l`.
* `fvu_flex_match`: a flexible order inside a window whose reduction has no flexible order is
  matched inside the window.
* `fvu_B_local`: on `ℰ_M^l`, the block path `fvt_B M` depends only on `X_{-M} ⋯ X_{-1}`.
* `fvu_B_meas`: `fvt_B M` is measurable.
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Set
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## Locality of `fve_E` -/

lemma fvu_cond_iff {a H M : ℕ} {X : Seq} (hJ : Jtime X = M) (j : ℕ) :
    fvd_R_cond a H X j ↔ fvd_R_condFin a H X M j := by
  unfold fvd_R_cond fvd_R_condFin; rw [hJ]

lemma fvu_pi_lt_iff (a H : ℕ) (X : Seq) :
    fvd_R_pi a H X < Jtime X ↔ ∃ j, j < Jtime X ∧ fvd_R_cond a H X j := by
  unfold fvd_R_pi
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (Nat.find_spec h).1⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' h⟩

lemma fvu_Jtime_iff {M : ℕ} (hM : 1 ≤ M) {X X' : Seq}
    (h : ∀ i ∈ Finset.Icc (-(M : ℤ)) (-1), X i = X' i) : Jtime X = M ↔ Jtime X' = M := by
  have hw : ∀ i : ℕ, i ≤ M → window X (-(i : ℤ)) (-1) = window X' (-(i : ℤ)) (-1) :=
    fun i hi => GMS.FK2.window_congr_Icc fun k hk => h k (by
      simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hmem : ∀ i, i ≤ M →
      (i ∈ Sheffield.Proved.Var.Jset X ↔ i ∈ Sheffield.Proved.Var.Jset X') := by
    intro i hi
    simp only [Sheffield.Proved.Var.Jset, Set.mem_ofPred_eq, hw i hi]
  rw [Sheffield.Proved.Var.Jtime_eq_iff, Sheffield.Proved.Var.Jtime_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact Or.inl ⟨(hmem M le_rfl).1 h1, fun i hi hi' => h2 i hi ((hmem i hi.le).2 hi')⟩
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact Or.inl ⟨(hmem M le_rfl).2 h1, fun i hi hi' => h2 i hi ((hmem i hi.le).1 hi')⟩
    · omega

lemma fvu_E_dep_aux {ξ ε : ℝ} {M l : ℕ} (hM : 1 ≤ M) {X X' : Seq}
    (h : ∀ i ∈ Finset.Icc (-(M : ℤ)) (-1), X i = X' i) (hX : X ∈ fve_E ξ ε M l) :
    X' ∈ fve_E ξ ε M l := by
  obtain ⟨hJ, hW, hpi⟩ := hX
  have hJ' : Jtime X' = M := (fvu_Jtime_iff hM h).1 hJ
  refine ⟨hJ', by rw [← GMS.FK2.window_congr_Icc h]; exact hW, ?_⟩
  rw [fvu_pi_lt_iff] at hpi ⊢
  obtain ⟨j, hj, hc⟩ := hpi
  refine ⟨j, by omega, ?_⟩
  rw [fvu_cond_iff hJ'] ; rw [fvu_cond_iff hJ] at hc
  exact (fvd_R_condFin_congr (by omega) h).1 hc

/-- `ℰ_M^l` depends only on `X_{-M} ⋯ X_{-1}`. -/
lemma fvu_E_dep (ξ ε : ℝ) {M : ℕ} (hM : 1 ≤ M) (l : ℕ) :
    DepOn (Finset.Icc (-(M : ℤ)) (-1)) (fve_E ξ ε M l) := fun X X' h =>
  ⟨fvu_E_dep_aux hM h, fvu_E_dep_aux hM fun i hi => (h i hi).symm⟩

lemma fvu_E_meas (ξ ε : ℝ) (M l : ℕ) : MeasurableSet (fve_E ξ ε M l) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have : fve_E ξ ε 0 l = ∅ := by
      ext X
      simp only [fve_E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hW, -⟩
      have : window X (-((0 : ℕ) : ℤ)) (-1) = Reduced.empty := by
        simp [window, Sheffield.segment, reduce, Reduced.empty]
      rw [this] at hW
      simp [fve_target, Reduced.empty] at hW
    rw [this]; exact MeasurableSet.empty
  · exact (fvu_E_dep ξ ε hM l).measurableSet

/-- A segment determines the letters. -/
lemma fvu_seg_eq {Z Z' : Seq} {a c : ℤ} (h : segment Z a c = segment Z' a c) {i : ℤ}
    (hai : a ≤ i) (hic : i ≤ c) : Z i = Z' i := by
  rw [Sheffield.Proved.segment_eq_range, Sheffield.Proved.segment_eq_range] at h
  have hk : (i - a).toNat < (c - a + 1).toNat := by omega
  have := congrArg (fun L => L[(i - a).toNat]?) h
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at this
  rwa [show a + ((i - a).toNat : ℤ) = i by omega] at this

/-- On `ℰ_M^l`, the word `X_{-M} ⋯ X_{-1}` satisfies `Ĥ E^l`. -/
lemma fvu_E_hatE {ξ ε : ℝ} {M l : ℕ} {Z : Seq} (hZ : Z ∈ fve_E ξ ε M l) :
    HatE l (segment Z (-(M : ℤ)) (-1)) := by
  obtain ⟨hJ, hW, -⟩ := hZ
  refine ⟨fun k hk => ?_, hW⟩
  rcases lt_or_ge k M with hkM | hkM
  · have e := segment_append Z (-(M : ℤ)) (-(M : ℤ) + k - 1) (-1) (by omega) (by omega)
    have hlen : (segment Z (-(M : ℤ)) (-(M : ℤ) + k - 1)).length = k := by
      rw [segment_length]; omega
    rw [e, List.drop_left' hlen, show -(M : ℤ) + k - 1 + 1 = -((M - k : ℕ) : ℤ) by omega]
    have hnot : M - k ∉ Sheffield.Proved.Var.Jset Z := by
      apply Nat.notMem_of_lt_sInf
      rw [← Sheffield.Proved.Var.Jtime_def, hJ]; omega
    simp only [Sheffield.Proved.Var.Jset, Set.mem_ofPred_eq, not_and, not_not] at hnot
    exact hnot (by omega)
  · rw [List.drop_eq_nil_of_le (by rw [segment_length]; omega)]
    rfl

/-! ## Flexible orders matched inside a window -/

lemma fvu_flex_match {Z : Seq} {a c : ℤ} (hO : ∀ o ∈ (window Z a c).orders, o ≠ Demand.flex)
    {k : ℤ} (hak : a ≤ k) (hkc : k ≤ c) (hk : Z k = .flex) : ∃ m, a ≤ m ∧ IsMatch Z m k := by
  by_contra hcon
  push Not at hcon
  have hk' : Z k = Demand.flex.toSym := hk
  have hno : ∀ y ∈ (window Z a (k - 1)).burgers, Demand.flex.fills y = false := by
    by_cases hu : ∃ m, IsMatch Z m k
    · obtain ⟨m, hm⟩ := hu
      have hma : m < a := by
        by_contra h; exact hcon m (by omega) hm
      have hmk := hm.1
      have key : ∀ y ∈ (window Z (m + 1) (k - 1)).burgers, Demand.flex.fills y = false := by
        rw [isMatch_iff_cases] at hm
        have hb : ∀ y, y ∈ (window Z (m + 1) (k - 1)).burgers →
            Sym.burger y ∈ (window Z (m + 1) (k - 1)).toWord := fun y hy => by
          simp [Reduced.toWord, hy]
        rcases hm.2 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
        · rw [hk] at h2; cases h2
        · rw [hk] at h2; cases h2
        · exact fun y hy => by cases h3 _ (hb y hy)
        · exact fun y hy => by cases h3 _ (hb y hy)
      have hsuf : (window Z a (k - 1)).burgers <:+ (window Z (m + 1) (k - 1)).burgers := by
        unfold window
        rw [segment_append Z (m + 1) (a - 1) (k - 1) (by omega) (by omega),
          show a - 1 + 1 = a by ring]
        exact burgers_suffix_reduce_append _ _
      exact fun y hy => key y (hsuf.subset hy)
    · have h0 := Sheffield.Proved.AM.bgood_of_unmatched Z k Demand.flex hk' hu (k - a).toNat
      have hw : reduce (segN Z (k - ((k - a).toNat : ℕ)) (k - a).toNat) = window Z a (k - 1) := by
        unfold window
        rw [segment_eq_segN]
        congr 2
        · omega
        · omega
      rw [hw] at h0
      exact h0
  have hfill : window Z a k =
      ⟨(window Z a (k - 1)).orders ++ [Demand.flex], (window Z a (k - 1)).burgers⟩ := by
    rw [fve_ep_window_snoc Z a k hak, hk', step_toSym]
    rcases fill_cases (window Z a (k - 1)) Demand.flex with ⟨h1, -⟩ | ⟨y, l1, l2, hb, -, hf, -⟩
    · exact h1
    · exfalso
      have := hno y (by rw [hb]; simp)
      rw [hf] at this; cases this
  have hpre : (window Z a k).orders <+: (window Z a c).orders := by
    unfold window
    rw [segment_append Z a k c (by omega) hkc]
    exact orders_prefix_reduce_append _ _
  rw [hfill] at hpre
  exact hO Demand.flex (hpre.subset (by simp)) rfl

/-- Locality of the resolved symbol `Y`. -/
lemma fvu_Y_local {Z Z' : Seq} {a c k : ℤ} (h : ∀ i, a ≤ i → i ≤ c → Z i = Z' i)
    (hak : a ≤ k) (hkc : k ≤ c) (hF : Z k = .flex → ∃ m, a ≤ m ∧ IsMatch Z m k) :
    Y Z k = Y Z' k := by
  rw [eq_comm, Sheffield.Proved.Var.Y_eq_iff]
  have hh := (Sheffield.Proved.Var.Y_eq_iff Z k (Y Z k)).1 rfl
  rw [← h k hak hkc]
  rcases hh with hh | ⟨h1, ⟨-, h3⟩ | ⟨m, b, h2, h3, h4⟩⟩
  · exact Or.inl hh
  · obtain ⟨m, -, hm⟩ := hF h1; exact absurd ⟨m, hm⟩ h3
  · refine Or.inr ⟨h1, Or.inr ⟨m, b, h2, ?_, ?_⟩⟩
    · obtain ⟨m', hm', hm'k⟩ := hF h1
      have := Sheffield.Proved.AM.isMatch_inj Z h3 hm'k
      subst this
      exact fve_isMatch_congr (fun i hi1 hi2 => h i (by omega) (by omega)) h3
    · obtain ⟨m', hm', hm'k⟩ := hF h1
      have := Sheffield.Proved.AM.isMatch_inj Z h3 hm'k
      subst this
      rw [← h m hm' (by have := h3.1; omega)]; exact h4

/-! ## Locality of the block path -/

lemma fvu_walk_congr {f f' : ℤ → ℤ} {M : ℕ} (hf : ∀ j, -(M : ℤ) < j → j ≤ 0 → f j = f' j)
    {k : ℤ} (hk1 : -(M : ℤ) ≤ k) (hk2 : k ≤ 0) : walk f k = walk f' k := by
  unfold walk
  split_ifs with h0
  · obtain rfl : k = 0 := by omega
    simp
  · congr 1
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioc] at hj; exact hf j (by omega) hj.2

lemma fvu_linInterp_congr {a a' : ℤ → ℝ × ℝ} {M : ℕ}
    (h : ∀ k : ℤ, -(M : ℤ) ≤ k → k ≤ 0 → a k = a' k) {u : ℝ} (hu1 : -(M : ℝ) ≤ u) (hu2 : u ≤ 0) :
    linInterp a u = linInterp a' u := by
  unfold linInterp
  rcases eq_or_lt_of_le hu2 with rfl | hu
  · simp only [Int.fract_zero, Int.floor_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact h 0 (by omega) le_rfl
  · have h1 : -(M : ℤ) ≤ ⌊u⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h2 : ⌊u⌋ < 0 := Int.floor_lt.2 (by push_cast; linarith)
    rw [h _ h1 h2.le, h _ (by omega) (by omega)]

/-- On `ℰ_M^l`, `fvt_B M` depends only on `X_{-M} ⋯ X_{-1}`. -/
lemma fvu_B_local {ξ ε : ℝ} {M l : ℕ} (hM : 1 ≤ M) {Z Z' : Seq} (hZ : Z ∈ fve_E ξ ε M l)
    (h : ∀ i, -(M : ℤ) ≤ i → i ≤ -1 → Z i = Z' i) : fvt_B M Z = fvt_B M Z' := by
  have hO : ∀ o ∈ (window Z (-(M : ℤ)) (-1)).orders, o ≠ Demand.flex := by
    rw [hZ.2.1]
    intro o ho
    rw [List.eq_of_mem_replicate ho]
    exact fun h => by cases h
  have hY : ∀ j : ℤ, -(M : ℤ) < j → j ≤ 0 →
      Y (Sheffield.Proved.VC.shiftBy (-1) Z) j = Y (Sheffield.Proved.VC.shiftBy (-1) Z') j := by
    intro j hj1 hj2
    rw [Sheffield.Proved.VC.Y_shiftBy, Sheffield.Proved.VC.Y_shiftBy]
    exact fvu_Y_local h (by omega) (by omega)
      (fun hF => fvu_flex_match hO (by omega) (by omega) hF)
  have hA : ∀ k : ℤ, -(M : ℤ) ≤ k → k ≤ 0 →
      Aint (Sheffield.Proved.VC.shiftBy (-1) Z) k = Aint (Sheffield.Proved.VC.shiftBy (-1) Z') k := by
    intro k hk1 hk2
    have hd : ∀ g : Sym → ℤ, walk (fun k => g (Y (Sheffield.Proved.VC.shiftBy (-1) Z) k)) k =
        walk (fun k => g (Y (Sheffield.Proved.VC.shiftBy (-1) Z') k)) k := fun g =>
      fvu_walk_congr (fun j hj1 hj2 => by rw [hY j hj1 hj2]) hk1 hk2
    simp only [Aint, Dwalk, Cwalk]
    rw [hd Sym.disc, hd Sym.cnt]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs : (√(M : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hM0)
  have hsq : ((√(M : ℝ))⁻¹) ^ 2 = (M : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hM0.le]
  ext1 s
  simp only [fvt_B, ContinuousMap.comp_apply, GMS.ZnPath, GMS.LmapC, ContinuousMap.coe_mk]
  rw [rescaledPath_apply _ hs, rescaledPath_apply _ hs, Apath, Apath]
  set t := fvt_lin 0 (-1) s
  have ht1 : (-1 : ℝ) ≤ t := t.2.1
  have ht2 : (t : ℝ) ≤ 0 := by
    simp only [t, fvt_lin, ContinuousMap.coe_mk, Set.coe_projIcc]
    have := s.2.1
    exact max_le (by norm_num) (min_le_of_right_le (by linarith))
  rw [hsq, div_inv_eq_mul]
  rw [fvu_linInterp_congr hA (by nlinarith) (by nlinarith)]

/-- `fvt_B M` is measurable. -/
lemma fvu_B_meas (M : ℕ) : Measurable (fvt_B M) := by
  unfold fvt_B
  exact (ContinuousMap.continuous_precomp _).measurable.comp
    ((GMS.PS.measurable_ZnPath_T M 1).comp
      (measurable_pi_iff.2 fun n => measurable_pi_apply (n + -1)))

end FV
