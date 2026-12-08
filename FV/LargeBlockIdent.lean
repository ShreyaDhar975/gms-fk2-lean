import FV.LargeBlockTransfer1

/-!
# FV §10, Lemma `lem:lb-reroot-identification` (Lemma 42, l.4282-4316), at the root `e = 0`

On the intrinsic event `𝒟_n(0;a,b)` (`fvl_D`), with `Y = fvl_hat (2n) X`:
* the innermost qualifying dual hull is `(L(o), P(i₀))` with `i₀ = ι_n(a)`;
* the adjacent outer small hull is `(L(o₁), P(i₁))` with `fdir i₁ = C`, `i₁` the largest
  `C`-type `F`-time strictly inside `i₀` with at least half its area, and `b √r ≤ ℓ(i₁)`.

Via the dictionary `fvl_t_SH0_iff`, small hulls at `0` are pairs `(L(p), P(j))` with `j` maximal
in `(φ(p), p)`, `fdir j ≠ fdir p` and `|P(j)| ≥ 2n - r`. The order-theoretic core is
`fvl_i_noC`: no `C`-type `F`-time lies strictly between `i₁` and `i₀` (else a `C → H` switch of
the chain of first containing `F`-times gives a small hull strictly between `P(i₁)` and `P(i₀)`).
-/

open Sheffield Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

/-! ### First containing `F`-times (generic) -/

section generic

variable {X : Seq}

lemma fvl_i_maxD_of_firstUp {j p : ℤ} (hj : IsFT X j) (h : fvl_firstUp X j p) :
    IsMaxD X (mOf X p) p j :=
  ⟨hj, h.2.2.1, h.2.1, fun ⟨i', hi', h1, h2, h3, h4⟩ => by
    have := h.2.2.2 i' hi' h4 h3; omega⟩

lemma fvl_i_firstUp_of_maxD {o i : ℤ} (ho : IsFT X o) (hi : IsMaxD X (mOf X o) o i) :
    fvl_firstUp X i o := by
  refine ⟨ho, hi.2.2.1, hi.2.1, fun j' hj' h1 h2 => ?_⟩
  by_contra hlt
  push Not at hlt
  have hil := hi.1.lt
  have hjl := hj'.lt
  have hio := hi.2.1
  have hio' := hi.2.2.1
  rcases ft_laminar hj' ho with (h | h) | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · omega
  · omega
  · omega
  · rcases eq_or_lt_of_le h3 with e | e
    · have := ft_eq_of_mOf ho hj' e; omega
    · exact hi.2.2.2 ⟨j', hj', e, hlt, h2, h1⟩

/-- Existence of the first `F`-time strictly containing `j`, below a given one `i₀`. -/
lemma fvl_i_firstUp_exists {j i0 : ℤ} (hj : IsFT X j) (h0 : IsFT X i0) (h1 : mOf X i0 < mOf X j)
    (h2 : j < i0) : ∃ p, fvl_firstUp X j p ∧ mOf X i0 ≤ mOf X p ∧ p ≤ i0 := by
  obtain ⟨p, hp, hpmin⟩ := Int.exists_least_of_bdd
    (P := fun p => IsFT X p ∧ j < p ∧ mOf X p < mOf X j) ⟨j, fun z hz => hz.2.1.le⟩
    ⟨i0, h0, h2, h1⟩
  have hle : p ≤ i0 := hpmin i0 ⟨h0, h2, h1⟩
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2, fun j' a b c => hpmin j' ⟨a, b, c⟩⟩, ?_, hle⟩
  have := hj.lt
  rcases ft_laminar hp.1 h0 with (h | h) | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · omega
  · omega
  · have : p = i0 := le_antisymm hle h4
    subst this; exact le_rfl
  · exact h3

lemma fvl_i_bub_ssub {a b : ℤ} (ha : IsFT X a) (h1 : mOf X b ≤ mOf X a) (h2 : a < b) :
    bub X a ⊂ bub X b := by
  have := ha.lt
  rw [Set.ssubset_iff_of_subset (show bub X a ⊆ bub X b from
    fun k hk => ⟨by have := hk.1; omega, by have := hk.2; omega⟩)]
  exact ⟨b - 1, ⟨by omega, le_rfl⟩, fun hk => by have := hk.2; omega⟩

lemma fvl_i_of_bub_ssub {a b : ℤ} (ha : IsFT X a) (hb : IsFT X b) (h : bub X a ⊂ bub X b) :
    mOf X b < mOf X a ∧ a < b := by
  have hal := ha.lt
  have h1 := h.1 (show mOf X a ∈ bub X a from ⟨le_rfl, by omega⟩)
  have h2 := h.1 (show a - 1 ∈ bub X a from ⟨by omega, le_rfl⟩)
  have h1' := h1.1
  have h2' := h2.2
  refine ⟨lt_of_le_of_ne h1' fun e => ?_, lt_of_le_of_ne (by omega) fun e => ?_⟩
  · rw [ft_eq_of_mOf hb ha e] at h; exact h.ne rfl
  · rw [e] at h; exact h.ne rfl

end generic

/-! ### Lemma 42 -/

variable {n : ℕ} {X : Seq}

set_option hygiene false in
local notation "𝕐" => fvl_hat (2 * n) X

/-- **Lemma 42** (`lem:lb-reroot-identification`) at the root `e = 0`. -/
theorem fvl_reroot_ident {n r : ℕ} (hn : 1 ≤ n) (hr : 2 * r < 2 * n) {X : Seq}
    (hX : fvl_closed (2 * n) X) {a b : ℝ} (hD : fvl_D (2 * n) X r a b 0) :
    ∃ i0 i1 : ℤ, (fvl_iota (2 * n) r a X : ℤ) = i0 ∧ fvl_iotaOK (2 * n) r a X i0.toNat ∧
      0 < i0 ∧
      IsFT 𝕐 i1 ∧ fdir 𝕐 i1 = .C ∧
      mOf 𝕐 i0 < mOf 𝕐 i1 ∧ i1 < i0 ∧
      ((2 * n : ℕ) : ℤ) ≤ (i1 - mOf 𝕐 i1) + r ∧
      i0 - mOf 𝕐 i0 ≤ ((2 * n : ℕ) : ℤ) ∧
      b * Real.sqrt r ≤ (fvl_ell 𝕐 i1 : ℝ) ∧
      (∀ j, IsFT 𝕐 j → fdir 𝕐 j = .C →
        mOf 𝕐 i0 < mOf 𝕐 j → j < i0 →
        i0 - mOf 𝕐 i0 ≤ 2 * (j - mOf 𝕐 j) → j ≤ i1) := by
  obtain ⟨ℓ, U, ℓ', U', hSH, hnp, hq, hSH', hb, hsub, hinn, hadj⟩ := hD
  obtain ⟨o, i0, ho, hmax0, hne0, hsz0, rfl, rfl⟩ := (fvl_t_SH0_iff hn hX).1 hSH
  obtain ⟨o1, i1, ho1, hmax1, hne1, hsz1, rfl, rfl⟩ := (fvl_t_SH0_iff hn hX).1 hSH'
  have hth0 := fvl_t_thetaO_of hmax0 hne0
  have hth1 := fvl_t_thetaO_of hmax1 hne1
  have hd0 : fdir 𝕐 i0 = .H := by
    rw [fvl_t_primal_bub hX ho hth0] at hnp
    cases h : fdir 𝕐 i0 <;> simp_all
  have hdo : fdir 𝕐 o = .C := by
    rw [hd0] at hne0
    cases h : fdir 𝕐 o <;> simp_all
  rw [fvl_t_bdry_bub hX ho hth0] at hq
  rw [fvl_t_bdry_bub hX ho1 hth1] at hb
  have hi0 := hmax0.1
  have hi1 := hmax1.1
  have hf0 := fvl_t_ft hX hi0
  have hf1 := fvl_t_ft hX hi1
  have hl0 := hi0.lt
  have hl1 := hi1.lt
  have hsz0' := hsz0
  have hsz1' := hsz1
  push_cast at hsz0' hsz1'
  have hnest := fvl_i_of_bub_ssub hi1 hi0 hsub
  have hmk : ∀ p j, IsFT 𝕐 p → IsMaxD 𝕐 (mOf 𝕐 p) p j → fdir 𝕐 j ≠ fdir 𝕐 p →
      2 * (n : ℤ) ≤ (j - mOf 𝕐 j) + r →
      fvl_SH (2 * n) X r 0 (orbit 𝕐 (mOf 𝕐 p)) (bub 𝕐 j) := fun p j hp hm hne hs =>
    (fvl_t_SH0_iff hn hX).2 ⟨p, j, hp, hm, hne, by push_cast; exact hs, rfl, rfl⟩
  -- no `C`-type `F`-time strictly between `i₁` and `i₀`
  have hnoC : ∀ j, IsFT 𝕐 j → fdir 𝕐 j = .C → mOf 𝕐 j < mOf 𝕐 i1 → i1 < j →
      mOf 𝕐 i0 < mOf 𝕐 j → j < i0 → False := by
    intro j hj hdj h1 h2 h3 h4
    obtain ⟨js, hjs, hjsmax⟩ := Int.exists_greatest_of_bdd
      (P := fun z => IsFT 𝕐 z ∧ fdir 𝕐 z = .C ∧ mOf 𝕐 z < mOf 𝕐 i1 ∧ i1 < z ∧
        mOf 𝕐 i0 < mOf 𝕐 z ∧ z < i0)
      ⟨i0, fun z hz => hz.2.2.2.2.2.le⟩ ⟨j, hj, hdj, h1, h2, h3, h4⟩
    obtain ⟨hjs1, hjs2, hjs3, hjs4, hjs5, hjs6⟩ := hjs
    obtain ⟨p, hfu, hp1, hp2⟩ := fvl_i_firstUp_exists hjs1 hi0 hjs5 hjs6
    have hfl := hfu.2.1
    have hfm := hfu.2.2.1
    have hdp : fdir 𝕐 p ≠ .C := by
      intro hdp
      have hpi0 : p ≠ i0 := by intro h; rw [h, hd0] at hdp; cases hdp
      have hpl : p < i0 := lt_of_le_of_ne hp2 hpi0
      have hml : mOf 𝕐 i0 < mOf 𝕐 p :=
        lt_of_le_of_ne hp1 fun h => hpi0 (ft_eq_of_mOf hfu.1 hi0 h.symm)
      have := hjsmax p ⟨hfu.1, hdp, by omega, by omega, hml, hpl⟩
      omega
    have hSHp := hmk p js hfu.1 (fvl_i_maxD_of_firstUp hjs1 hfu)
      (by rw [hjs2]; exact fun h => hdp h.symm) (by omega)
    exact hadj _ _ hSHp ⟨fvl_i_bub_ssub hi1 hjs3.le hjs4, fvl_i_bub_ssub hjs1 hjs5.le hjs6⟩
  -- `i₁` has type `C`
  have hd1 : fdir 𝕐 i1 = .C := by
    by_contra hC
    have hdo1 : fdir 𝕐 o1 = .C := by
      cases h1 : fdir 𝕐 i1 <;> cases h2 : fdir 𝕐 o1 <;> simp_all
    have hm1 := hmax1.2.1
    have hm2 := hmax1.2.2.1
    have hlo1 := ho1.lt
    rcases ft_laminar ho1 hi0 with (h | h) | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · omega
    · have hne : o1 ≠ i0 := by intro e; rw [e, hd0] at hdo1; cases hdo1
      have hlt : i0 < o1 := lt_of_le_of_ne h4 (Ne.symm hne)
      have hml : mOf 𝕐 o1 < mOf 𝕐 i0 :=
        lt_of_le_of_ne h3 fun e => hne (ft_eq_of_mOf ho1 hi0 e)
      exact hmax1.2.2.2 ⟨i0, hi0, hml, hlt, hnest.1, hnest.2⟩
    · have hne : o1 ≠ i0 := by intro e; rw [e, hd0] at hdo1; cases hdo1
      have hlt : o1 < i0 := lt_of_le_of_ne h4 hne
      have hml : mOf 𝕐 i0 < mOf 𝕐 o1 :=
        lt_of_le_of_ne h3 fun e => hne (ft_eq_of_mOf ho1 hi0 e.symm)
      exact hnoC o1 ho1 hdo1 hm1 hm2 hml hlt
  -- maximality of `i₁`
  have hmaxim : ∀ j, IsFT 𝕐 j → fdir 𝕐 j = .C → mOf 𝕐 i0 < mOf 𝕐 j → j < i0 →
      i0 - mOf 𝕐 i0 ≤ 2 * (j - mOf 𝕐 j) → j ≤ i1 := by
    intro j hj hdj h1 h2 h3
    have hlj := hj.lt
    rcases ft_laminar hj hi1 with (h | h) | ⟨h4, h5⟩ | ⟨h4, h5⟩
    · omega
    · omega
    · by_contra hgt
      push Not at hgt
      have hml : mOf 𝕐 j < mOf 𝕐 i1 :=
        lt_of_le_of_ne h4 fun e => by have := ft_eq_of_mOf hj hi1 e; omega
      exact hnoC j hj hdj hml hgt h1 h2
    · exact h5
  -- `i₀` qualifies
  have hc : ((i0.toNat : ℕ) : ℤ) = i0 := Int.toNat_of_nonneg (by omega)
  have hok : fvl_iotaOK (2 * n) r a X i0.toNat := by
    unfold fvl_iotaOK
    rw [hc]
    refine ⟨by omega, by omega, hi0, hd0, by push_cast; omega, hq, o,
      fvl_i_firstUp_of_maxD ho hmax0, hdo⟩
  -- and is the largest such
  have hgreat : IsGreatest {i : ℕ | fvl_iotaOK (2 * n) r a X i} i0.toNat := by
    refine ⟨hok, fun i hi => ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨h1, h2, hft, hdH, hsz, hq', j, hfu, hdj⟩ := hi
    have hgt' : i0 < (i : ℤ) := by omega
    have hmaxj := fvl_i_maxD_of_firstUp hft hfu
    have hne : fdir 𝕐 (i : ℤ) ≠ fdir 𝕐 j := by rw [hdH, hdj]; simp
    have hthj := fvl_t_thetaO_of hmaxj hne
    have hfj := hfu.1
    push_cast at hsz
    have hSHi := hmk j i hfj hmaxj hne hsz
    have hnpi : ¬ fvl_primal (2 * n) X (orbit 𝕐 (mOf 𝕐 j)) (bub 𝕐 i) := by
      rw [fvl_t_primal_bub hX hfj hthj, hdH]; simp
    have hqi : fvl_qual r a (fvl_bdry (2 * n) X (orbit 𝕐 (mOf 𝕐 j)) (bub 𝕐 i)) := by
      rw [fvl_t_bdry_bub hX hfj hthj]; exact hq'
    apply hinn _ _ hSHi hnpi hqi
    have hfi := fvl_t_ft hX hft
    have hli := hft.lt
    rcases ft_laminar hi0 hft with (h | h) | ⟨h4, h5⟩ | ⟨h4, h5⟩
    · omega
    · omega
    · omega
    · exact fvl_i_bub_ssub hi0 h4 hgt'
  have hiota : fvl_iota (2 * n) r a X = i0.toNat := hgreat.csSup_eq
  refine ⟨i0, i1, by rw [hiota, hc], hok, by omega, hi1, hd1, hnest.1, hnest.2, hsz1,
    by omega, ?_, hmaxim⟩
  push_cast at hb
  linarith

end FV
