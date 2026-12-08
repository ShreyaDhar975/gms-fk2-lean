import FV.LargeBlockTransfer0

/-!
# FV §10: the geometric dictionary between the finite and the infinite map (T2, T3)

`Y = fvl_hat (2n) X` for a closed word `X_1 ⋯ X_{2n}`.
* (T2) The finite loops not containing the root label `0` are exactly the loops
  `L(o) = orbit Y (φ(o))` of the `F`-times `o` of `Y` (`fvl_t_loop_eq`, `fvl_t_orb_L`,
  `fvl_t_isLoop`).
* (T3) For `ℓ = L(o)`: the complementary component of a label in a non-low maximal bubble
  `i ∈ thetaO Y o` is the bubble `P(i)` (`fvl_t_comp_bub`); every other label off `ℓ` lies in the
  component of `0` (`fvl_t_comp_zero`), which is `comp Y ℓ (φ(o)-1) ∩ [0,2n)`
  (`fvl_t_comp0_eq`, `fvl_t_mem_comp0`). Boundary lengths and primality agree
  (`fvl_t_bdry_bub`, `fvl_t_primal_bub`, `fvl_t_bdry_comp0`, `fvl_t_primal_comp0`).
* The small hulls at the root `0` are the pairs `(L(o), P(i))` with `i` maximal in `(φ(o), o)`,
  `fdir i ≠ fdir o` and `|P(i)| ≥ 2n - r` (`fvl_t_SH0_iff`).

The proofs map cover paths of `Y` to the finite map by `ρ(k) = k` on `[0,2n)`, `ρ(k) = 0`
elsewhere (`fvl_t_rho_eqv`).
-/

open Sheffield Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

variable {n : ℕ} {X : Seq}

set_option hygiene false in
local notation "𝕐" => fvl_hat (2 * n) X

/-! ### Elementary facts on `L(o)` and bubbles -/

lemma fvl_t_zero_mem (hn : 1 ≤ n) : (0 : ℤ) ∈ fvl_E (2 * n) := by
  rw [fvl_t_E_iff]; omega

lemma fvl_t_L_sub (hX : fvl_closed (2 * n) X) {o : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o)
    {k : ℤ} (hk : k ∈ orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) :
    mOf (fvl_hat (2 * n) X) o ≤ k ∧ k ≤ o - 1 := by
  rw [orbit_eq_top (fvl_t_allM hX) ho] at hk
  exact ⟨hk.1, hk.2.1⟩

lemma fvl_t_L_E (hX : fvl_closed (2 * n) X) {o : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o) :
    orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o) ⊆ fvl_E (2 * n) := fun k hk => by
  have := fvl_t_L_sub hX ho hk
  have := fvl_t_ft hX ho
  rw [fvl_t_E_iff]; omega

lemma fvl_t_zero_notin_L (hX : fvl_closed (2 * n) X) {o : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o) :
    (0 : ℤ) ∉ orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o) := fun h => by
  have := fvl_t_L_sub hX ho h
  have := fvl_t_ft hX ho
  omega

lemma fvl_t_bub_E (hX : fvl_closed (2 * n) X) {i : ℤ} (hi : IsFT (fvl_hat (2 * n) X) i) :
    bub (fvl_hat (2 * n) X) i ⊆ fvl_E (2 * n) := fun k hk => by
  have := fvl_t_ft hX hi
  obtain ⟨h1, h2⟩ := hk
  rw [fvl_t_E_iff]; omega

lemma fvl_t_zero_notin_bub (hX : fvl_closed (2 * n) X) {i : ℤ} (hi : IsFT (fvl_hat (2 * n) X) i) :
    (0 : ℤ) ∉ bub (fvl_hat (2 * n) X) i := fun h => by
  have := fvl_t_ft hX hi
  have := h.1
  omega

/-! ### (T2) Loops -/

/-- The finite orbit of `φ(o)` is the loop `L(o)` of `Y`. -/
theorem fvl_t_orb_L (hX : fvl_closed (2 * n) X) {o : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o) :
    fvl_orb (2 * n) X (mOf (fvl_hat (2 * n) X) o) =
      orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o) := by
  have hft := fvl_t_ft hX ho
  have key : ∀ j : ℕ, (fvl_nx (2 * n) X)^[j] (mOf 𝕐 o) = (loopNext 𝕐)^[j] (mOf 𝕐 o) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hy : (loopNext 𝕐)^[j] (mOf 𝕐 o) ∈ orbit 𝕐 (mOf 𝕐 o) := ⟨j, rfl⟩
      have hy' : loopNext 𝕐 ((loopNext 𝕐)^[j] (mOf 𝕐 o)) ∈ orbit 𝕐 (mOf 𝕐 o) :=
        ⟨j + 1, Function.iterate_succ_apply' _ _ _⟩
      have := fvl_t_L_sub hX ho hy'
      exact fvl_t_nx_of_ne hX (fvl_t_L_E hX ho hy) (by omega)
  ext y
  simp only [fvl_orb, orbit, Reach, mem_setOf_eq, key]

lemma fvl_t_isLoop (hX : fvl_closed (2 * n) X) {o : ℤ}
    (ho : IsFT (fvl_hat (2 * n) X) o) :
    fvl_IsLoop (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) := by
  refine ⟨_, ?_, (fvl_t_orb_L hX ho).symm⟩
  have := fvl_t_ft hX ho
  have := ho.lt
  rw [fvl_t_E_iff]; omega

/-- **(T2)** A finite loop avoiding `0` is a loop `L(o)` of `Y`. -/
theorem fvl_t_loop_eq (hX : fvl_closed (2 * n) X) {ℓ : Set ℤ} (hℓ : fvl_IsLoop (2 * n) X ℓ)
    (h0 : (0 : ℤ) ∉ ℓ) :
    ∃ o, IsFT (fvl_hat (2 * n) X) o ∧ ℓ = orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o) := by
  obtain ⟨x, hx, rfl⟩ := hℓ
  have key : ∀ j : ℕ, (fvl_nx (2 * n) X)^[j] x = (loopNext 𝕐)^[j] x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      have hyE := fvl_r_orb_sub X hx ⟨j, rfl⟩
      by_cases he : loopNext 𝕐 ((fvl_nx (2 * n) X)^[j] x) = 2 * (n : ℤ)
      · exfalso
        apply h0
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact fvl_t_nx_of_eq hX hyE he
      · exact fvl_t_nx_of_ne hX hyE he
  have heq : fvl_orb (2 * n) X x = orbit 𝕐 x := by
    ext y; simp only [fvl_orb, orbit, Reach, mem_setOf_eq, key]
  have hfin : (orbit 𝕐 x).Finite := by
    rw [← heq]
    exact (Set.finite_Ico (0 : ℤ) ((2 * n : ℕ) : ℤ)).subset (fvl_r_orb_sub X hx)
  obtain ⟨o, ho, he, -⟩ := orbit_finite_iff (fvl_t_allM hX) hfin
  exact ⟨o, ho, heq.trans he⟩

/-! ### Mapping cover paths to the finite map -/

/-- `ρ(k) = k` on `[0, N)`, `0` elsewhere. -/
def fvl_t_rho (N : ℕ) (x : ℤ) : ℤ := if x ∈ fvl_E N then x else 0

lemma fvl_t_rho_of_mem {N : ℕ} {x : ℤ} (hx : x ∈ fvl_E N) : fvl_t_rho N x = x := if_pos hx

lemma fvl_t_rho_step (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {ℓ : Set ℤ} (h0 : (0 : ℤ) ∉ ℓ)
    {a b : ℤ} (h : cAdj (fvl_hat (2 * n) X) ℓ a b) :
    Relation.EqvGen (fvl_cAdj (2 * n) X ℓ) (fvl_t_rho (2 * n) a) (fvl_t_rho (2 * n) b) := by
  obtain ⟨ha, hb, hab⟩ := h
  have hz := fvl_t_zero_mem hn
  by_cases haE : a ∈ fvl_E (2 * n)
  · rw [fvl_t_rho_of_mem haE]
    have haE' := fvl_t_E_iff.1 haE
    by_cases hbE : b ∈ fvl_E (2 * n)
    · rw [fvl_t_rho_of_mem hbE]
      have hbE' := fvl_t_E_iff.1 hbE
      refine .rel _ _ ⟨haE, hbE, ha, hb, ?_⟩
      rcases hab with rfl | rfl
      · exact Or.inl (fvl_t_nx_of_ne hX haE (by omega)).symm
      · exact Or.inr (fvl_t_pt_eq hX haE).symm
    · rw [fvl_t_rho, if_neg hbE]
      rw [fvl_t_E_iff] at hbE
      rcases hab with rfl | rfl
      · have := fvl_t_next_in hX haE'.1 haE'.2
        refine .rel _ _ ⟨haE, hz, ha, h0, Or.inl (fvl_t_nx_of_eq hX haE (by omega)).symm⟩
      · exact absurd (fvl_t_partner_in hX haE'.1 haE'.2) hbE
  · have haE' : a < 0 ∨ 2 * (n : ℤ) ≤ a := by rw [fvl_t_E_iff] at haE; omega
    rw [fvl_t_rho, if_neg haE]
    by_cases hbE : b ∈ fvl_E (2 * n)
    · rw [fvl_t_rho_of_mem hbE]
      have hbE' := fvl_t_E_iff.1 hbE
      rcases hab with rfl | rfl
      · rw [fvl_t_next_out X haE'] at hbE' ⊢
        have : a + 1 = 0 := by omega
        rw [this]; exact .refl _
      · have := fvl_t_partner_out X haE'; omega
    · rw [fvl_t_rho, if_neg hbE]; exact .refl _

/-- **Cover paths project to the finite map.** -/
lemma fvl_t_rho_eqv (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {ℓ : Set ℤ} (h0 : (0 : ℤ) ∉ ℓ)
    {a b : ℤ} (h : Relation.EqvGen (cAdj (fvl_hat (2 * n) X) ℓ) a b) :
    Relation.EqvGen (fvl_cAdj (2 * n) X ℓ) (fvl_t_rho (2 * n) a) (fvl_t_rho (2 * n) b) := by
  induction h with
  | rel x y hxy => exact fvl_t_rho_step hn hX h0 hxy
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

lemma fvl_t_eqv_notin {N : ℕ} {ℓ : Set ℤ} {a b : ℤ}
    (h : Relation.EqvGen (fvl_cAdj N X ℓ) a b) : (a ∉ ℓ ↔ b ∉ ℓ) := by
  induction h with
  | rel x y hxy => exact ⟨fun _ => hxy.2.2.2.1, fun _ => hxy.2.2.1⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### (T3) Components -/

/-- **(T3)** A non-low maximal bubble is a complementary component of the finite map. -/
theorem fvl_t_comp_bub (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {o i : ℤ}
    (ho : IsFT (fvl_hat (2 * n) X) o) (hi : i ∈ thetaO (fvl_hat (2 * n) X) o) {k : ℤ}
    (hk : k ∈ bub (fvl_hat (2 * n) X) i) :
    fvl_comp (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) k =
      bub (fvl_hat (2 * n) X) i := by
  set ℓ := orbit 𝕐 (mOf 𝕐 o)
  have hA := fvl_t_allM hX
  obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
  have hNL : ¬ LowOuter 𝕐 o i := fun h => hnI ((lowOuter_iff hA ho hmax).1 h)
  have hcomp : ∀ a ∈ bub 𝕐 i, comp 𝕐 ℓ a = bub 𝕐 i := fun a ha => comp_bubble hA ho hmax hNL ha
  have hft := fvl_t_ft hX hmax.1
  have hinv : ∀ a b, fvl_cAdj (2 * n) X ℓ a b → (a ∈ bub 𝕐 i ↔ b ∈ bub 𝕐 i) := by
    rintro a b ⟨haE, hbE, ha, hb, hab⟩
    have hinf : cAdj 𝕐 ℓ a b ∨ (b = 0 ∧ loopNext 𝕐 a = 2 * (n : ℤ)) := by
      rcases hab with h | h
      · by_cases he : loopNext 𝕐 a = 2 * (n : ℤ)
        · exact Or.inr ⟨h.trans (fvl_t_nx_of_eq hX haE he), he⟩
        · exact Or.inl ⟨ha, hb, Or.inl (h.trans (fvl_t_nx_of_ne hX haE he))⟩
      · exact Or.inl ⟨ha, hb, Or.inr (h.trans (fvl_t_pt_eq hX haE))⟩
    rcases hinf with hc | ⟨rfl, he⟩
    · constructor
      · intro haB; rw [← hcomp a haB]; exact .rel _ _ hc
      · intro hbB; rw [← hcomp b hbB]; exact .symm _ _ (.rel _ _ hc)
    · have h0 := fvl_t_zero_notin_bub hX hmax.1
      refine ⟨fun haB => ?_, fun h => absurd h h0⟩
      have := next_mem hA hmax.1 haB
      rw [he] at this
      have := this.2
      omega
  have hinv' : ∀ a b, Relation.EqvGen (fvl_cAdj (2 * n) X ℓ) a b →
      (a ∈ bub 𝕐 i ↔ b ∈ bub 𝕐 i) := by
    intro a b h
    induction h with
    | rel a b h => exact hinv a b h
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  ext x
  constructor
  · intro hx; exact (hinv' k x hx).1 hk
  · intro hx
    have h1 : Relation.EqvGen (cAdj 𝕐 ℓ) k x := by
      have : x ∈ comp 𝕐 ℓ k := by rw [hcomp k hk]; exact hx
      exact this
    have := fvl_t_rho_eqv hn hX (fvl_t_zero_notin_L hX ho) h1
    rwa [fvl_t_rho_of_mem (fvl_t_bub_E hX hmax.1 hk),
      fvl_t_rho_of_mem (fvl_t_bub_E hX hmax.1 hx)] at this

/-- Off `L(o)` and outside the non-low maximal bubbles, an index is connected to the outside
(in the infinite map). -/
lemma fvl_t_out_conn {Y : Seq} (hA : AllM Y) {o : ℤ} (ho : IsFT Y o) {k : ℤ}
    (hk : k ∉ orbit Y (mOf Y o)) (hno : ¬ ∃ i ∈ thetaO Y o, k ∈ bub Y i) :
    Relation.EqvGen (cAdj Y (orbit Y (mOf Y o))) (mOf Y o - 1) k := by
  rcases compl_cases hA ho hk with hO | ⟨i', hmax, hkB⟩
  · exact outside_connected hA ho hO
  · by_cases hL : LowOuter Y o i'
    · exact comp_bubble_low hA ho hmax hL hkB
    · exact absurd ⟨i', mem_thetaO.2 ⟨hmax, fun hI => hL ((lowOuter_iff hA ho hmax).2 hI)⟩, hkB⟩
        hno

/-- **(T3)** Every other label off `L(o)` is connected to `0` in the finite map. -/
theorem fvl_t_comp_zero (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {o : ℤ}
    (ho : IsFT (fvl_hat (2 * n) X) o) {k : ℤ} (hkE : k ∈ fvl_E (2 * n))
    (hk : k ∉ orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
    (hno : ¬ ∃ i ∈ thetaO (fvl_hat (2 * n) X) o, k ∈ bub (fvl_hat (2 * n) X) i) :
    k ∈ fvl_comp (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) 0 := by
  have hA := fvl_t_allM hX
  have hft := fvl_t_ft hX ho
  have h0ℓ := fvl_t_zero_notin_L hX ho
  have h1 := fvl_t_rho_eqv hn hX h0ℓ (outside_connected hA ho (k := 0) (Or.inl (by omega)))
  have h2 := fvl_t_rho_eqv hn hX h0ℓ (fvl_t_out_conn hA ho hk hno)
  have hmE : mOf 𝕐 o - 1 ∈ fvl_E (2 * n) := by
    have := ho.lt; rw [fvl_t_E_iff]; omega
  rw [fvl_t_rho_of_mem hmE, fvl_t_rho_of_mem (fvl_t_zero_mem hn)] at h1
  rw [fvl_t_rho_of_mem hmE, fvl_t_rho_of_mem hkE] at h2
  exact eT (eS h1) h2

lemma fvl_t_comp_eq_of {N : ℕ} {ℓ : Set ℤ} {a b : ℤ} (h : b ∈ fvl_comp N X ℓ a) :
    fvl_comp N X ℓ b = fvl_comp N X ℓ a := by
  ext z
  exact ⟨fun hz => eT h hz, fun hz => eT (eS h) hz⟩

/-- Membership in the component of `0`. -/
theorem fvl_t_mem_comp0 (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {o : ℤ}
    (ho : IsFT (fvl_hat (2 * n) X) o) {k : ℤ} :
    k ∈ fvl_comp (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) 0 ↔
      k ∈ fvl_E (2 * n) ∧ k ∉ orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o) ∧
        ¬ ∃ i ∈ thetaO (fvl_hat (2 * n) X) o, k ∈ bub (fvl_hat (2 * n) X) i := by
  constructor
  · intro hk
    refine ⟨(fvl_r_eqv_mem hk).1 (fvl_t_zero_mem hn),
      (fvl_t_eqv_notin hk).1 (fvl_t_zero_notin_L hX ho), ?_⟩
    rintro ⟨i, hi, hkB⟩
    have h := fvl_t_comp_eq_of hk
    rw [fvl_t_comp_bub hn hX ho hi hkB] at h
    have : (0 : ℤ) ∈ bub (fvl_hat (2 * n) X) i := by rw [h]; exact .refl _
    exact fvl_t_zero_notin_bub hX (mem_thetaO.1 hi).1.1 this
  · rintro ⟨h1, h2, h3⟩
    exact fvl_t_comp_zero hn hX ho h1 h2 h3

/-- The component of `0` is the trace on `[0, 2n)` of the unbounded component. -/
theorem fvl_t_comp0_eq (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {o : ℤ}
    (ho : IsFT (fvl_hat (2 * n) X) o) :
    fvl_comp (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) 0 =
      comp (fvl_hat (2 * n) X) (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
        (mOf (fvl_hat (2 * n) X) o - 1) ∩ fvl_E (2 * n) := by
  have hA := fvl_t_allM hX
  ext k
  rw [fvl_t_mem_comp0 hn hX ho]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fvl_t_out_conn hA ho h2 h3, h1⟩
  · rintro ⟨h1, h2⟩
    have h1' : Relation.EqvGen (cAdj 𝕐 (orbit 𝕐 (mOf 𝕐 o))) (mOf 𝕐 o - 1) k := h1
    refine ⟨h2, (fvl_len_eqv_notin h1').1 (notin_L hA ho (Or.inl (by omega))), ?_⟩
    rintro ⟨i, hi, hkB⟩
    obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
    have hNL : ¬ LowOuter 𝕐 o i := fun h => hnI ((lowOuter_iff hA ho hmax).1 h)
    have hinf := comp_outside_infinite hA ho h1'
    rw [comp_bubble hA ho hmax hNL hkB] at hinf
    exact hinf (Set.finite_Icc _ _)

/-! ### Boundary lengths and primality -/

lemma fvl_t_bdry_eq (hX : fvl_closed (2 * n) X) {ℓ U : Set ℤ} (hU : U ⊆ fvl_E (2 * n)) :
    fvl_bdry (2 * n) X ℓ U = bdryLen (fvl_hat (2 * n) X) ℓ U := by
  unfold fvl_bdry bdryLen
  congr 1
  ext y
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [← fvl_t_pt_eq hX (hU h1)]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [fvl_t_pt_eq hX (hU h1)]⟩

lemma fvl_t_primal_eq (hX : fvl_closed (2 * n) X) {ℓ U : Set ℤ} (hU : U ⊆ fvl_E (2 * n)) :
    fvl_primal (2 * n) X ℓ U ↔ IsPrimalComp (fvl_hat (2 * n) X) ℓ U := by
  unfold fvl_primal IsPrimalComp fvl_dS
  refine forall₂_congr fun y hy => ?_
  rw [fvl_t_pt_eq hX (hU hy)]

/-- **(T3)** Boundary length of a bubble component: `ℓ(i) + 1`. -/
theorem fvl_t_bdry_bub (hX : fvl_closed (2 * n) X) {o i : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o)
    (hi : i ∈ thetaO (fvl_hat (2 * n) X) o) :
    fvl_bdry (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
      (bub (fvl_hat (2 * n) X) i) = fvl_ell (fvl_hat (2 * n) X) i + 1 := by
  rw [fvl_t_bdry_eq hX (fvl_t_bub_E hX (mem_thetaO.1 hi).1.1), bdryLen_eq (fvl_t_allM hX) ho hi]
  rfl

/-- **(T3)** A bubble component is primal iff `fdir i = C`. -/
theorem fvl_t_primal_bub (hX : fvl_closed (2 * n) X) {o i : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o)
    (hi : i ∈ thetaO (fvl_hat (2 * n) X) o) :
    fvl_primal (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
      (bub (fvl_hat (2 * n) X) i) ↔ fdir (fvl_hat (2 * n) X) i = .C := by
  rw [fvl_t_primal_eq hX (fvl_t_bub_E hX (mem_thetaO.1 hi).1.1)]
  exact isPrimalComp_iff (fvl_t_allM hX) ho hi

/-- On the unbounded component, a boundary triangle lies in `[0, 2n)`. -/
lemma fvl_t_bdry_mem (hX : fvl_closed (2 * n) X) {o k : ℤ} (ho : IsFT (fvl_hat (2 * n) X) o)
    (hk : partner (fvl_hat (2 * n) X) k ∈ orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) :
    k ∈ fvl_E (2 * n) := by
  by_contra h
  have h' : k < 0 ∨ 2 * (n : ℤ) ≤ k := by rw [fvl_t_E_iff] at h; omega
  have := fvl_t_L_E hX ho hk
  rw [fvl_t_E_iff] at this
  have := fvl_t_partner_out X h'
  omega

/-- **(T3)** The boundary length of the component of `0` is that of the unbounded component
(`= fvc_outerLen` by `fvl_bdryLen_outer`). -/
theorem fvl_t_bdry_comp0 (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {o : ℤ}
    (ho : IsFT (fvl_hat (2 * n) X) o) :
    fvl_bdry (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
      (fvl_comp (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) 0) =
    bdryLen (fvl_hat (2 * n) X) (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
      (comp (fvl_hat (2 * n) X) (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
        (mOf (fvl_hat (2 * n) X) o - 1)) := by
  rw [fvl_t_bdry_eq hX (fvl_r_comp_sub X _ (fvl_t_zero_mem hn)), fvl_t_comp0_eq hn hX ho]
  unfold bdryLen
  congr 1
  ext k
  simp only [mem_setOf_eq, mem_inter_iff]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fvl_t_bdry_mem hX ho h2⟩, h2⟩⟩

lemma fvl_t_burger_ne_H {b : Burger} : b ≠ .H ↔ b = .C := by cases b <;> simp

/-- **(T3)** The component of `0` is primal iff `fdir o = C`. -/
theorem fvl_t_primal_comp0 (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {o : ℤ}
    (ho : IsFT (fvl_hat (2 * n) X) o) :
    fvl_primal (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o))
      (fvl_comp (2 * n) X (orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o)) 0) ↔
      fdir (fvl_hat (2 * n) X) o = .C := by
  have hA := fvl_t_allM hX
  rw [fvl_t_primal_eq hX (fvl_r_comp_sub X _ (fvl_t_zero_mem hn)), fvl_t_comp0_eq hn hX ho,
    ← fvl_t_burger_ne_H, ne_eq, ← surrPrimal_iff hA ho]
  constructor
  · rintro hP ⟨k, hk, hinf, hp, hS⟩
    have hno : ¬ ∃ i ∈ thetaO 𝕐 o, k ∈ bub 𝕐 i := by
      rintro ⟨i, hi, hkB⟩
      obtain ⟨hmax, hnI⟩ := mem_thetaO.1 hi
      have hNL : ¬ LowOuter 𝕐 o i := fun h => hnI ((lowOuter_iff hA ho hmax).1 h)
      rw [comp_bubble hA ho hmax hNL hkB] at hinf
      exact hinf (Set.finite_Icc _ _)
    exact hS (hP k ⟨fvl_t_out_conn hA ho hk hno, fvl_t_bdry_mem hX ho hp⟩ hp)
  · intro hS k ⟨h1, _⟩ hp
    by_contra hk
    have h1' : Relation.EqvGen (cAdj 𝕐 (orbit 𝕐 (mOf 𝕐 o))) (mOf 𝕐 o - 1) k := h1
    exact hS ⟨k, (fvl_len_eqv_notin h1').1 (notin_L hA ho (Or.inl (by omega))),
      comp_outside_infinite hA ho h1', hp, hk⟩

/-! ### Small hulls at the root -/

lemma fvl_t_thetaO_of (hmax : IsMaxD X (mOf X o) o i) (hne : fdir X i ≠ fdir X o) :
    i ∈ thetaO X o := mem_thetaO.2 ⟨hmax, fun h => hne h.1⟩

/-- **The small filled hulls containing the root `0`.** -/
theorem fvl_t_SH0_iff (hn : 1 ≤ n) (hX : fvl_closed (2 * n) X) {r : ℕ} {ℓ U : Set ℤ} :
    fvl_SH (2 * n) X r 0 ℓ U ↔
      ∃ o i, IsFT (fvl_hat (2 * n) X) o ∧
        IsMaxD (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o) o i ∧
        fdir (fvl_hat (2 * n) X) i ≠ fdir (fvl_hat (2 * n) X) o ∧
        ((2 * n : ℕ) : ℤ) ≤ (i - mOf (fvl_hat (2 * n) X) i) + r ∧
        ℓ = orbit (fvl_hat (2 * n) X) (mOf (fvl_hat (2 * n) X) o) ∧ U = bub (fvl_hat (2 * n) X) i := by
  constructor
  · rintro ⟨hL, -, h0ℓ, ⟨y, hyE, hyℓ, rfl⟩, hsize, hcol⟩
    obtain ⟨o, ho, rfl⟩ := fvl_t_loop_eq hX hL h0ℓ
    by_cases hb : ∃ i ∈ thetaO 𝕐 o, y ∈ bub 𝕐 i
    · obtain ⟨i, hi, hyB⟩ := hb
      have hmax := (mem_thetaO.1 hi).1
      rw [fvl_t_comp_bub hn hX ho hi hyB] at hsize hcol ⊢
      rw [fvl_t_primal_bub hX ho hi, fvl_t_primal_comp0 hn hX ho] at hcol
      refine ⟨o, i, ho, hmax, fun h => ?_, ?_, rfl, rfl⟩
      · rw [h] at hcol; tauto
      · rw [ncard_bub hmax.1] at hsize
        have := hmax.1.lt
        omega
    · exfalso
      rw [fvl_t_comp_eq_of (fvl_t_comp_zero hn hX ho hyE hyℓ hb)] at hcol
      exact iff_not_self hcol
  · rintro ⟨o, i, ho, hmax, hne, hsz, rfl, rfl⟩
    have hi := fvl_t_thetaO_of hmax hne
    have hmB : mOf 𝕐 i ∈ bub 𝕐 i := ⟨le_rfl, by have := hmax.1.lt; omega⟩
    refine ⟨fvl_t_isLoop hX ho, fvl_t_zero_mem hn, fvl_t_zero_notin_L hX ho,
      ⟨mOf 𝕐 i, fvl_t_bub_E hX hmax.1 hmB,
        Set.disjoint_left.1 (bub_disj_L (fvl_t_allM hX) ho hmax) hmB,
        (fvl_t_comp_bub hn hX ho hi hmB).symm⟩, ?_, ?_⟩
    · rw [ncard_bub hmax.1]; have := hmax.1.lt; omega
    · rw [fvl_t_primal_bub hX ho hi, fvl_t_primal_comp0 hn hX ho]
      cases h1 : fdir 𝕐 i <;> cases h2 : fdir 𝕐 o <;> simp_all

end FV
