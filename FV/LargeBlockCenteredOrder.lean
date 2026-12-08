import FV.LargeBlockGood1

/-!
# FV §10, Lemma 39, centered estimate: order theory of the switch chain at `0`

Step (i) of the proof of `fvl_l_Centered` (paper l.4040-4052, l.4087-4124).

* `fvl_c_rootOK`: a switch pair `fvl_sw X 0 ι θ` gives a root-surrounding loop in the sense of
  `fvc_rootOK` (the hypothesis of FV Result 21, `fvc_outer_full_upper`).
* `fvl_c_nxt_iff`, `fvl_c_sw_iff`, `fvl_c_nextD`: for `ι ≥ 1` the chain at `0` (`fvl_ch X 0`) and
  GMS's root chain `RootD` have the same successors and switches.
* `fvl_c_sw_iota`, `fvl_c_iota_sw`, `fvl_c_iota_strictMono`, `fvl_c_sw_le_iota`: the switch pairs with `ι ≥ 1` are
  exactly the pairs `(iotaD X j, thetaD X j)`, `j ≥ 0`, with `iotaD X j ≥ 1` (GMSI §2 indexing).
* `fvl_c_sw_nest`: switch pairs are nested: `ι ≤ ι₁ → θ ≤ θ₁ ∧ φ(θ₁) ≤ φ(θ)`.
-/

open Sheffield Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

variable {X : Seq}

/-- A switch pair at `0` is a loop surrounding the root (`fvc_rootOK`). -/
theorem fvl_c_rootOK {ι θ : ℤ} (hw : fvl_sw X 0 ι θ) : fvc_rootOK X θ := by
  have hT := fvl_g_sw_thetaO hw
  have hM := (fvl_g_sw_max hw).1
  obtain ⟨hι, hn, -⟩ := hw
  refine ⟨hn.1.1, hn.1.2.1, hn.1.2.2, fun i hi ⟨h1, h2⟩ => ?_⟩
  have hiM : IsMaxD X (mOf X θ) θ i := mem_maxSetO.1 (Finset.mem_filter.1 hi).1
  have hic : fvl_ch X 0 i := ⟨hiM.1, h1, h2⟩
  rcases lt_trichotomy i ι with h | h | h
  · have hl := fvl_g_lam hic hι h.le
    rcases hl.lt_or_eq with hl | hl
    · exact hiM.2.2.2 ⟨ι, hι.1, hM.2.1, hM.2.2.1, hl, h⟩
    · have := ft_eq_of_mOf hι.1 hiM.1 hl; omega
  · subst h
    exact (Finset.mem_filter.1 hT).2 (Finset.mem_filter.1 hi).2
  · have hl := fvl_g_lam hι hic h.le
    rcases hl.lt_or_eq with hl | hl
    · exact hM.2.2.2 ⟨i, hiM.1, hiM.2.1, hiM.2.2.1, hl, h⟩
    · have := ft_eq_of_mOf hiM.1 hι.1 hl; omega

lemma fvl_c_ch_root {i : ℤ} (h : fvl_ch X 0 i) : i ∈ RootD X := ⟨h.1, h.2.1, h.2.2.le⟩

lemma fvl_c_root_ch {i : ℤ} (h : i ∈ RootD X) (hi : 1 ≤ i) : fvl_ch X 0 i :=
  ⟨h.1, h.2.1, by omega⟩

/-- Above `0`, the successor in the chain at `0` is the successor in GMS's root chain. -/
lemma fvl_c_nxt_iff {ι θ : ℤ} (hι : 0 ≤ ι) : fvl_nxt X 0 ι θ ↔ IsNextD X ι θ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fvl_c_ch_root h1, h2, fun k hk hlt => h3 k (fvl_c_root_ch hk (by omega)) hlt⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fvl_c_root_ch h1 (by omega), h2, fun k hk hlt => h3 k (fvl_c_ch_root hk) hlt⟩

lemma fvl_c_isNextD_unique {ι θ θ' : ℤ} (h : IsNextD X ι θ) (h' : IsNextD X ι θ') : θ = θ' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

lemma fvl_c_nextD_of {ι θ : ℤ} (h : IsNextD X ι θ) : nextD X ι = θ := by
  have he : ∃ i', IsNextD X ι i' := ⟨θ, h⟩
  rw [nextD, dite_eq_left he]
  exact fvl_c_isNextD_unique he.choose_spec h

/-- For a switch pair at `0`, `θ = nextD X ι`. -/
lemma fvl_c_nextD {ι θ : ℤ} (hw : fvl_sw X 0 ι θ) : nextD X ι = θ :=
  fvl_c_nextD_of ((fvl_c_nxt_iff (by have := hw.1.2.2; omega)).1 hw.2.1)

/-- For `ι ≥ 1`, switches of the chain at `0` are GMS switch times. -/
lemma fvl_c_sw_iff {ι : ℤ} (hι : 1 ≤ ι) : (∃ θ, fvl_sw X 0 ι θ) ↔ IsSwitchD X ι := by
  constructor
  · rintro ⟨θ, h1, h2, h3⟩
    exact ⟨fvl_c_ch_root h1, θ, (fvl_c_nxt_iff (by omega)).1 h2, h3⟩
  · rintro ⟨h1, θ, h2, h3⟩
    exact ⟨θ, fvl_c_root_ch h1 hι, (fvl_c_nxt_iff (by omega)).2 h2, h3⟩

/-- Every switch pair at `0` is `(ι_j, θ_j)` for some `j ≥ 0`. -/
theorem fvl_c_sw_iota {ι θ : ℤ} (hw : fvl_sw X 0 ι θ) :
    ∃ j : ℤ, 0 ≤ j ∧ iotaD X j = ι ∧ thetaD X j = θ := by
  have hι : 1 ≤ ι := by have := hw.1.2.2; omega
  have hs : IsSwitchD X ((ι.toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; exact (fvl_c_sw_iff hι).1 ⟨θ, hw⟩
  obtain ⟨n, -, hn⟩ := Nat.exists_lt_card_nth_eq (p := fun k : ℕ => IsSwitchD X k) hs
  have hio : iotaD X n = ι := by
    rw [iotaD, ite_eq_left (by omega)]; simp only [Int.toNat_natCast, hn]; omega
  exact ⟨n, by omega, hio, by rw [thetaD, hio, fvl_c_nextD hw]⟩

/-- Conversely, for infinitely many switches, `(ι_j, θ_j)` with `j ≥ 0`, `ι_j ≥ 1` is a switch
pair at `0`. -/
theorem fvl_c_iota_sw (hinf : (Set.ofPred fun k : ℕ => IsSwitchD X k).Infinite) {j : ℤ}
    (hj : 0 ≤ j) (h1 : 1 ≤ iotaD X j) : fvl_sw X 0 (iotaD X j) (thetaD X j) := by
  have hs : IsSwitchD X (iotaD X j) := by
    rw [iotaD, ite_eq_left hj]; exact Nat.nth_mem_of_infinite hinf _
  obtain ⟨θ, hw⟩ := (fvl_c_sw_iff h1).2 hs
  rwa [thetaD, fvl_c_nextD hw]

lemma fvl_c_iota_strictMono (hinf : (Set.ofPred fun k : ℕ => IsSwitchD X k).Infinite) {j j' : ℤ}
    (hj : 0 ≤ j) (hjj : j < j') : iotaD X j < iotaD X j' := by
  rw [iotaD, iotaD, ite_eq_left hj, ite_eq_left (by omega)]
  exact_mod_cast Nat.nth_strictMono hinf (by omega)

/-- Nesting of switch pairs at `k`. -/
theorem fvl_c_sw_nest {k ι θ ι₁ θ₁ : ℤ} (hw : fvl_sw X k ι θ) (hw₁ : fvl_sw X k ι₁ θ₁)
    (h : ι ≤ ι₁) : θ ≤ θ₁ ∧ mOf X θ₁ ≤ mOf X θ := by
  rcases h.lt_or_eq with h | h
  · have h1 : θ ≤ ι₁ := hw.2.1.2.2 ι₁ hw₁.1 h
    have h2 : θ ≤ θ₁ := by have := hw₁.2.1.2.1; omega
    exact ⟨h2, fvl_g_lam hw.2.1.1 hw₁.2.1.1 h2⟩
  · subst h
    have := fvl_g_nxt_unique hw.2.1 hw₁.2.1
    subst this; exact ⟨le_rfl, le_rfl⟩

/-- The switch pairs at `0` up to `ι_{j₁}` are the pairs `(ι_j, θ_j)`, `0 ≤ j ≤ j₁`. -/
theorem fvl_c_sw_le_iota (hinf : (Set.ofPred fun k : ℕ => IsSwitchD X k).Infinite) {ι θ j₁ : ℤ}
    (hw : fvl_sw X 0 ι θ) (hle : ι ≤ iotaD X j₁) (hj₁ : 0 ≤ j₁) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ j₁ ∧ iotaD X j = ι ∧ thetaD X j = θ := by
  obtain ⟨j, hj, h1, h2⟩ := fvl_c_sw_iota hw
  refine ⟨j, hj, ?_, h1, h2⟩
  by_contra h
  have := fvl_c_iota_strictMono hinf hj₁ (show j₁ < j by omega)
  omega

end FV
