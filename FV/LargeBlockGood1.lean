import FV.LargeBlockGood0
import FV.LargeBlockTransfer1

/-!
# FV §10: a good edge is intrinsically good (l.4182-4232)

"If the local word event holds at `i` in one of the full blocks, then `𝒟_n(λ(i);a,b)` holds."

`Y = fvl_hat (2n) X` for a closed word `X_1 ⋯ X_{2n}`.

* **Switches and maximal bubbles** (`fvl_g_sw_thetaO`, `fvl_g_sw_of_max`): `(ι, θ)` is a switch
  of the chain at `k` iff `ι` is a maximal bubble of `(φ(θ), θ)` containing `k` with
  `fdir ι ≠ fdir θ`.
* **Dictionary for the marked edge `k`** (`fvl_g_SH_of_sw`, `fvl_g_sw_of_SH`): the small hulls
  containing `k` whose giant component contains the root `0` are exactly
  `(L(θ), comp(L(θ), 0))` for the switches `(ι, θ)` at `k` (with `θ - φ(θ) ≤ r` for the
  converse direction). The boundary length is `fvc_outerLen Y θ` (`fvl_g_bdry`).
* **Nesting** (`fvl_g_nest`, `fvl_g_lt_of_ssub`): for switches `ι₁ < ι₂` the giant components
  are strictly decreasing; conversely strict inclusion of giant components orders the switches.
* `fvl_good_D`: `fvl_A Y k s t r a b` with `t - s + 1 ≤ r` implies `fvl_D (2n) X r a b k`.
  Small hulls containing both `k` and `0` (giant component a bubble, not containing `0`) never
  enter the comparisons, since the giant components of `fvl_A`'s loops contain `0`.
-/

open Sheffield Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

/-! ### Switches and maximal bubbles (any word) -/

section Sw

variable {X : Seq} {k : ℤ}

lemma fvl_g_sw_max {ι θ : ℤ} (hw : fvl_sw X k ι θ) :
    IsMaxD X (mOf X θ) θ ι ∧ k ∈ bub X ι := by
  obtain ⟨hι, hn, hd⟩ := hw
  have hl := fvl_g_lam hι hn.1 hn.2.1.le
  have hne : mOf X θ ≠ mOf X ι := fun e => by
    have := ft_eq_of_mOf hn.1.1 hι.1 e; have := hn.2.1; omega
  refine ⟨⟨hι.1, by omega, hn.2.1, ?_⟩, hι.2.1, by have := hι.2.2; omega⟩
  rintro ⟨i', hi', h1, h2, h3, h4⟩
  have := hn.2.2 i' ⟨hi', by have := hι.2.1; omega, by have := hι.2.2; omega⟩ h4
  omega

lemma fvl_g_sw_thetaO {ι θ : ℤ} (hw : fvl_sw X k ι θ) : ι ∈ thetaO X θ :=
  fvl_t_thetaO_of (fvl_g_sw_max hw).1 (Ne.symm hw.2.2)

lemma fvl_g_sw_of_max {o i : ℤ} (ho : IsFT X o) (hmax : IsMaxD X (mOf X o) o i)
    (hd : fdir X i ≠ fdir X o) (hk : k ∈ bub X i) : fvl_sw X k i o := by
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hi, h1, h2, hno⟩ := hmax
  have hci : fvl_ch X k i := ⟨hi, hk1, by omega⟩
  have hco : fvl_ch X k o := ⟨ho, by omega, by omega⟩
  refine ⟨hci, ⟨hco, h2, fun j hj hij => ?_⟩, Ne.symm hd⟩
  by_contra hjo
  push Not at hjo
  have l1 := fvl_g_lam hj hco hjo.le
  have l2 := fvl_g_lam hci hj hij.le
  have n1 : mOf X o ≠ mOf X j := fun e => by have := ft_eq_of_mOf ho hj.1 e; omega
  have n2 : mOf X j ≠ mOf X i := fun e => by have := ft_eq_of_mOf hj.1 hi e; omega
  exact hno ⟨j, hj.1, by omega, hjo, by omega, hij⟩

end Sw

/-! ### The dictionary in the finite map -/

variable {n : ℕ} {X : Seq}

set_option hygiene false in
local notation "𝕐" => fvl_hat (2 * n) X

lemma fvl_g_zero_mem_comp {N : ℕ} {ℓ : Set ℤ} : (0 : ℤ) ∈ fvl_comp N X ℓ 0 :=
  Relation.EqvGen.refl _

lemma fvl_g_ncard_E : (fvl_E (2 * n)).ncard = 2 * n := by
  unfold fvl_E
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]
  omega

/-- The giant component of `L(θ)` contains every label outside the envelope `[φ(θ), θ)`. -/
lemma fvl_g_area (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {θ : ℤ} (ho : IsFT 𝕐 θ) :
    (2 * n : ℤ) ≤ ((fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) 0).ncard : ℤ) + (θ - mOf 𝕐 θ) := by
  set U := fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) 0
  have hsub : fvl_E (2 * n) \ bub 𝕐 θ ⊆ U := by
    rintro x ⟨hxE, hxB⟩
    refine (fvl_t_mem_comp0 hn hX ho).2 ⟨hxE, fun hxL => hxB ?_, ?_⟩
    · exact fvl_t_L_sub hX ho hxL
    · rintro ⟨i, hi, hxi⟩
      have hmax := (mem_thetaO.1 hi).1
      obtain ⟨h1, h2⟩ := hxi
      have := hmax.2.1; have := hmax.2.2.1
      exact hxB ⟨by omega, by omega⟩
  have hUf : U.Finite := (Set.finite_Ico (0 : ℤ) (2 * n : ℕ)).subset
    (fvl_r_comp_sub X _ (fvl_t_zero_mem hn))
  have hEf : (fvl_E (2 * n)).Finite := Set.finite_Ico _ _
  have h1 : (fvl_E (2 * n)).ncard ≤ (fvl_E (2 * n) \ bub 𝕐 θ ∪ bub 𝕐 θ).ncard :=
    Set.ncard_le_ncard (fun x hx => by
      by_cases h : x ∈ bub 𝕐 θ
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩) ((hEf.sdiff).union (Set.finite_Icc _ _))
  have h2 := Set.ncard_union_le (fvl_E (2 * n) \ bub 𝕐 θ) (bub 𝕐 θ)
  have h3 := Set.ncard_le_ncard hsub hUf
  rw [fvl_g_ncard_E, ncard_bub ho] at *
  have := ho.lt
  have h4 : (((θ - mOf 𝕐 θ).toNat : ℕ) : ℤ) = θ - mOf 𝕐 θ := Int.toNat_of_nonneg (by omega)
  omega

/-- The boundary length of the giant component of `L(θ)` is the outer perimeter. -/
lemma fvl_g_bdry (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {θ : ℤ} (ho : IsFT 𝕐 θ) :
    (fvl_bdry (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) (fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) 0) : ℤ) =
      fvc_outerLen 𝕐 θ := by
  rw [fvl_t_bdry_comp0 hn hX ho, fvl_bdryLen_outer (fvl_t_allM hX) ho]

lemma fvl_g_bdry_nat (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {θ : ℤ} (ho : IsFT 𝕐 θ) :
    fvl_bdry (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) (fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) 0) =
      (fvc_outerLen 𝕐 θ).toNat := by
  rw [← fvl_g_bdry hn hX ho]; simp

lemma fvl_g_bdry_real (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {θ : ℤ} (ho : IsFT 𝕐 θ) :
    (fvl_bdry (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) (fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) 0) : ℝ) =
      (fvc_outerLen 𝕐 θ : ℝ) := by
  rw [← fvl_g_bdry hn hX ho]; simp

/-- **Dictionary, switch ⇒ small hull.** -/
theorem fvl_g_SH_of_sw (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {r : ℕ} {k ι θ : ℤ}
    (hw : fvl_sw 𝕐 k ι θ) (harea : θ - mOf 𝕐 θ ≤ r) :
    fvl_SH (2 * n) X r k (orbit 𝕐 (mOf 𝕐 θ)) (fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) 0) := by
  have ho : IsFT 𝕐 θ := hw.2.1.1.1
  obtain ⟨hmax, hk⟩ := fvl_g_sw_max hw
  have hi := fvl_g_sw_thetaO hw
  refine ⟨fvl_t_isLoop hX ho, fvl_t_bub_E hX hmax.1 hk,
    Set.disjoint_left.1 (bub_disj_L (fvl_t_allM hX) ho hmax) hk,
    ⟨0, fvl_t_zero_mem hn, fvl_t_zero_notin_L hX ho, rfl⟩, ?_, ?_⟩
  · have := fvl_g_area hn hX ho
    omega
  · rw [fvl_t_comp_bub hn hX ho hi hk, fvl_t_primal_bub hX ho hi, fvl_t_primal_comp0 hn hX ho]
    have hd := hw.2.2
    cases h1 : fdir 𝕐 ι <;> cases h2 : fdir 𝕐 θ <;> simp_all

/-- **Dictionary, small hull with `0` in the giant component ⇒ switch.** -/
theorem fvl_g_sw_of_SH (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {r : ℕ} {k : ℤ} {ℓ U : Set ℤ}
    (h : fvl_SH (2 * n) X r k ℓ U) (h0 : (0 : ℤ) ∈ U) :
    ∃ ι θ, fvl_sw 𝕐 k ι θ ∧ ℓ = orbit 𝕐 (mOf 𝕐 θ) ∧
      U = fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ)) 0 := by
  obtain ⟨hL, hkE, hkℓ, ⟨y, hyE, hyℓ, rfl⟩, -, hcol⟩ := h
  have h0ℓ : (0 : ℤ) ∉ ℓ := (fvl_t_eqv_notin (X := X) (N := 2 * n) h0).1 hyℓ
  have hU0 := fvl_t_comp_eq_of h0
  obtain ⟨o, ho, rfl⟩ := fvl_t_loop_eq hX hL h0ℓ
  rw [← hU0] at hcol ⊢
  have hk0 : k ∉ fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 o)) 0 := fun hk => by
    rw [fvl_t_comp_eq_of hk] at hcol
    exact iff_not_self hcol
  obtain ⟨i, hi, hki⟩ : ∃ i ∈ thetaO 𝕐 o, k ∈ bub 𝕐 i := by
    by_contra hno
    exact hk0 ((fvl_t_mem_comp0 hn hX ho).2 ⟨hkE, hkℓ, hno⟩)
  rw [fvl_t_comp_bub hn hX ho hi hki, fvl_t_primal_bub hX ho hi,
    fvl_t_primal_comp0 hn hX ho] at hcol
  have hd : fdir 𝕐 i ≠ fdir 𝕐 o := fun e => by rw [e] at hcol; exact iff_not_self hcol
  exact ⟨i, o, fvl_g_sw_of_max ho (mem_thetaO.1 hi).1 hd hki, rfl, rfl⟩

/-! ### Nesting of the giant components -/

theorem fvl_g_nest (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {k ι₁ θ₁ ι₂ θ₂ : ℤ}
    (h1 : fvl_sw 𝕐 k ι₁ θ₁) (h2 : fvl_sw 𝕐 k ι₂ θ₂) (hlt : ι₁ < ι₂) :
    fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ₂)) 0 ⊂ fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ₁)) 0 := by
  have ho1 : IsFT 𝕐 θ₁ := h1.2.1.1.1
  have ho2 : IsFT 𝕐 θ₂ := h2.2.1.1.1
  have hθι : θ₁ ≤ ι₂ := h1.2.1.2.2 ι₂ h2.1 hlt
  have hl := fvl_g_lam h1.2.1.1 h2.1 hθι
  have hmax2 := (fvl_g_sw_max h2).1
  have hi2 := fvl_g_sw_thetaO h2
  have hinB : ∀ x, mOf 𝕐 θ₁ ≤ x → x ≤ θ₁ - 1 → x ∈ bub 𝕐 ι₂ := fun x a b => ⟨by omega, by omega⟩
  refine LE.le.ssubset_of_not_superset (fun x hx => ?_) (fun hsup => ?_)
  · obtain ⟨hxE, hxL, hxB⟩ := (fvl_t_mem_comp0 hn hX ho2).1 hx
    have hxι : x ∉ bub 𝕐 ι₂ := fun h => hxB ⟨ι₂, hi2, h⟩
    refine (fvl_t_mem_comp0 hn hX ho1).2 ⟨hxE, fun hL => ?_, ?_⟩
    · obtain ⟨a, b⟩ := fvl_t_L_sub hX ho1 hL
      exact hxι (hinB x a b)
    · rintro ⟨i, hi, ⟨a, b⟩⟩
      have hm := (mem_thetaO.1 hi).1
      have := hm.2.1; have := hm.2.2.1
      exact hxι (hinB x (by omega) (by omega))
  · have hm2 : mOf 𝕐 θ₂ ∈ orbit 𝕐 (mOf 𝕐 θ₂) := ⟨0, rfl⟩
    have hlt2 := hmax2.2.1
    have hft := fvl_t_ft hX ho2
    have := ho2.lt
    have hmem : mOf 𝕐 θ₂ ∈ fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ₁)) 0 := by
      refine (fvl_t_mem_comp0 hn hX ho1).2 ⟨by rw [fvl_t_E_iff]; omega,
        notin_L (fvl_t_allM hX) ho1 (Or.inl (by omega)), ?_⟩
      rintro ⟨i, hi, ⟨a, -⟩⟩
      have := (mem_thetaO.1 hi).1.2.1
      omega
    exact ((fvl_t_mem_comp0 hn hX ho2).1 (hsup hmem)).2.1 hm2

theorem fvl_g_lt_of_ssub (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {k ι₁ θ₁ ι₂ θ₂ : ℤ}
    (h1 : fvl_sw 𝕐 k ι₁ θ₁) (h2 : fvl_sw 𝕐 k ι₂ θ₂)
    (hs : fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ₁)) 0 ⊂
      fvl_comp (2 * n) X (orbit 𝕐 (mOf 𝕐 θ₂)) 0) : ι₂ < ι₁ := by
  rcases lt_trichotomy ι₁ ι₂ with h | h | h
  · exact absurd hs (ssubset_asymm (fvl_g_nest hn hX h1 h2 h))
  · subst h
    rw [fvl_g_nxt_unique h1.2.1 h2.2.1] at hs
    exact absurd hs (ssubset_irrefl _)
  · exact h

/-! ### Good edge ⇒ intrinsic event -/

/-- **A good edge is intrinsically good** (l.4182-4232): if the local word event
`𝒜_k([s,t];a,b)` holds in `Y = fvl_hat (2n) X` for a block of length `≤ r`, then
`𝒟_n(λ(k);a,b)` holds. -/
theorem fvl_good_D {n r : ℕ} (hn : 1 ≤ n) (_hr : 2 * r < 2 * n) {X : Seq}
    (hX : fvl_closed (2 * n) X) {s t k : ℤ} (_hs : 1 ≤ s) (_ht : t ≤ 2 * n)
    (htr : t - s + 1 ≤ r) {a b : ℝ} (hgood : fvl_A (fvl_hat (2 * n) X) k s t r a b) :
    fvl_D (2 * n) X r a b k := by
  obtain ⟨ι, θ, ι', θ', hw, hH, hq, hin, hw', hιι', hadj, hs', ht', hb⟩ := hgood
  have ho : IsFT 𝕐 θ := hw.2.1.1.1
  have ho' : IsFT 𝕐 θ' := hw'.2.1.1.1
  have hθι' : θ ≤ ι' := hw.2.1.2.2 ι' hw'.1 hιι'
  have hθθ' : θ < θ' := by have := hw'.2.1.2.1; omega
  have hl := fvl_g_lam hw.2.1.1 hw'.2.1.1 hθθ'.le
  have hSH := fvl_g_SH_of_sw hn hX hw (r := r) (by omega)
  have hSH' := fvl_g_SH_of_sw hn hX hw' (r := r) (by omega)
  refine ⟨_, _, _, _, hSH, ?_, ?_, hSH', ?_, fvl_g_nest hn hX hw hw' hιι', ?_, ?_⟩
  · rw [fvl_t_primal_comp0 hn hX ho, hH]; simp
  · rw [fvl_g_bdry_nat hn hX ho]; exact hq
  · rw [fvl_g_bdry_real hn hX ho']; exact hb
  · intro ℓ'' U'' hSH'' hnp hq'' hsub
    obtain ⟨ι'', θ'', hw'', rfl, rfl⟩ := fvl_g_sw_of_SH hn hX hSH'' (hsub.1 fvl_g_zero_mem_comp)
    have hlt := fvl_g_lt_of_ssub hn hX hw hw'' hsub
    have hH'' : fdir 𝕐 θ'' = .H := by
      rw [fvl_t_primal_comp0 hn hX hw''.2.1.1.1] at hnp
      cases h : fdir 𝕐 θ'' <;> simp_all
    rw [fvl_g_bdry_nat hn hX hw''.2.1.1.1] at hq''
    exact hin ι'' θ'' hw'' hlt hH'' hq''
  · rintro ℓ'' U'' hSH'' ⟨h1, h2⟩
    obtain ⟨ι'', θ'', hw'', rfl, rfl⟩ := fvl_g_sw_of_SH hn hX hSH'' (h1.1 fvl_g_zero_mem_comp)
    have l1 := fvl_g_lt_of_ssub hn hX hw' hw'' h1
    have l2 := fvl_g_lt_of_ssub hn hX hw'' hw h2
    have := hadj ι'' θ'' hw'' l2
    omega

end FV
