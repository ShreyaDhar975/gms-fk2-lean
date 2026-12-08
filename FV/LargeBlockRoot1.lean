import FV.LargeBlockDefs

/-!
# FV §10, Lemma `lem:lb-uniform-root` (l.4167-4210): isomorphism invariance

Basic facts on isomorphisms `fvl_Iso` of the finite decorated maps (identity, inverse,
composition, dependence on `X_1 ⋯ X_N` only), and the transport of loops, complementary
components, boundary lengths, primality and the small-filled-hull relation along an
isomorphism. Consequence: the intrinsic event `fvl_D` is isomorphism invariant
(`fvl_D_iso`), and is preserved by rerooting (`fvl_D_reroot`).
-/

open Sheffield Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

variable {N : ℕ}

/-! ## Elementary facts -/

lemma fvl_r_pos {x : ℤ} (hx : x ∈ fvl_E N) : 0 < N := by
  obtain ⟨h1, h2⟩ := hx; omega

lemma fvl_r_mod_mem (hN : 0 < N) (z : ℤ) : z % (N : ℤ) ∈ fvl_E N := by
  have : (0 : ℤ) < N := by exact_mod_cast hN
  exact ⟨Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩

lemma fvl_r_nx_mem (X : Seq) {x : ℤ} (hx : x ∈ fvl_E N) : fvl_nx N X x ∈ fvl_E N :=
  fvl_r_mod_mem (fvl_r_pos hx) _

lemma fvl_r_pt_mem (X : Seq) {x : ℤ} (hx : x ∈ fvl_E N) : fvl_pt N X x ∈ fvl_E N :=
  fvl_r_mod_mem (fvl_r_pos hx) _

lemma fvl_r_hat_hat (N : ℕ) (X : Seq) : fvl_hat N (fvl_hat N X) = fvl_hat N X := by
  funext k
  simp only [fvl_hat]
  split_ifs <;> rfl

lemma fvl_r_hat_eq {X Y : Seq} (h : ∀ k : ℤ, 1 ≤ k → k ≤ N → X k = Y k) :
    fvl_hat N X = fvl_hat N Y := by
  funext k
  simp only [fvl_hat]
  split_ifs with hk
  · exact h k hk.1 hk.2
  · rfl

lemma fvl_r_hat_agree (X : Seq) {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ N) : fvl_hat N X k = X k := by
  simp [fvl_hat, h1, h2]

lemma fvl_r_segment_congr {X Y : Seq} (h : ∀ k : ℤ, 1 ≤ k → k ≤ N → X k = Y k) :
    Sheffield.segment X 1 N = Sheffield.segment Y 1 N := by
  unfold Sheffield.segment
  apply List.map_congr_left
  intro i hi
  simp at hi
  obtain ⟨a, ha, rfl⟩ := hi
  exact h _ (by omega) (by omega)

lemma fvl_r_closed_congr {X Y : Seq} (h : ∀ k : ℤ, 1 ≤ k → k ≤ N → X k = Y k) :
    fvl_closed N X ↔ fvl_closed N Y := by
  unfold fvl_closed window
  rw [fvl_r_segment_congr h]

lemma fvl_closed_hat (X : Seq) : fvl_closed N (fvl_hat N X) ↔ fvl_closed N X :=
  fvl_r_closed_congr fun _ h1 h2 => fvl_r_hat_agree X h1 h2

lemma fvl_r_nF_congr {X Y : Seq} (h : ∀ k : ℤ, 1 ≤ k → k ≤ N → X k = Y k) :
    fvl_nF N X = fvl_nF N Y := by
  unfold fvl_nF
  rw [fvl_r_segment_congr h]

/-! ## Isomorphisms: identity, congruence, inverse, composition -/

lemma fvl_r_iso_id (X : Seq) : fvl_Iso N X X id :=
  ⟨bijOn_id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- Isomorphisms only see `fvl_hat`. -/
lemma fvl_r_iso_congr {X Y X' Y' : Seq} {σ : ℤ → ℤ} (h : fvl_Iso N X Y σ)
    (hX : fvl_hat N X = fvl_hat N X') (hY : fvl_hat N Y = fvl_hat N Y') :
    fvl_Iso N X' Y' σ := by
  have e1 : ∀ Z Z' : Seq, fvl_hat N Z = fvl_hat N Z' → fvl_nx N Z = fvl_nx N Z' := by
    intro Z Z' hZ; funext x; simp only [fvl_nx, hZ]
  have e2 : ∀ Z Z' : Seq, fvl_hat N Z = fvl_hat N Z' → fvl_pt N Z = fvl_pt N Z' := by
    intro Z Z' hZ; funext x; simp only [fvl_pt, hZ]
  have e3 : ∀ Z Z' : Seq, fvl_hat N Z = fvl_hat N Z' → fvl_dS N Z = fvl_dS N Z' := by
    intro Z Z' hZ; funext x; simp only [fvl_dS, hZ]
  refine ⟨h.bij, ?_, ?_, ?_⟩
  · intro x hx; rw [← e1 _ _ hX, ← e1 _ _ hY]; exact h.nx x hx
  · intro x hx; rw [← e2 _ _ hX, ← e2 _ _ hY]; exact h.pt x hx
  · intro x hx; rw [← e3 _ _ hX, ← e3 _ _ hY]; exact h.dS x hx

lemma fvl_r_iso_hat (X : Seq) : fvl_Iso N X (fvl_hat N X) id :=
  fvl_r_iso_congr (fvl_r_iso_id X) rfl (fvl_r_hat_hat N X).symm

/-- The inverse of `σ` on `fvl_E N`. -/
def fvl_r_inv (N : ℕ) (σ : ℤ → ℤ) : ℤ → ℤ := Function.invFunOn σ (fvl_E N)

lemma fvl_r_inv_left {X X' : Seq} {σ : ℤ → ℤ} (h : fvl_Iso N X X' σ) {x : ℤ}
    (hx : x ∈ fvl_E N) : fvl_r_inv N σ (σ x) = x :=
  h.bij.invOn_invFunOn.1 hx

lemma fvl_r_inv_right {X X' : Seq} {σ : ℤ → ℤ} (h : fvl_Iso N X X' σ) {x : ℤ}
    (hx : x ∈ fvl_E N) : σ (fvl_r_inv N σ x) = x :=
  h.bij.invOn_invFunOn.2 hx

lemma fvl_r_inv_mem {X X' : Seq} {σ : ℤ → ℤ} (h : fvl_Iso N X X' σ) {x : ℤ}
    (hx : x ∈ fvl_E N) : fvl_r_inv N σ x ∈ fvl_E N :=
  h.bij.surjOn.mapsTo_invFunOn hx

lemma fvl_r_iso_symm {X X' : Seq} {σ : ℤ → ℤ} (h : fvl_Iso N X X' σ) :
    fvl_Iso N X' X (fvl_r_inv N σ) := by
  refine ⟨h.bij.invOn_invFunOn.symm.bijOn (fun _ hx => fvl_r_inv_mem h hx) h.bij.mapsTo,
    ?_, ?_, ?_⟩
  · intro x' hx'
    have hx := fvl_r_inv_mem h hx'
    calc fvl_r_inv N σ (fvl_nx N X' x')
        = fvl_r_inv N σ (fvl_nx N X' (σ (fvl_r_inv N σ x'))) := by rw [fvl_r_inv_right h hx']
      _ = fvl_r_inv N σ (σ (fvl_nx N X (fvl_r_inv N σ x'))) := by rw [h.nx _ hx]
      _ = _ := fvl_r_inv_left h (fvl_r_nx_mem X hx)
  · intro x' hx'
    have hx := fvl_r_inv_mem h hx'
    calc fvl_r_inv N σ (fvl_pt N X' x')
        = fvl_r_inv N σ (fvl_pt N X' (σ (fvl_r_inv N σ x'))) := by rw [fvl_r_inv_right h hx']
      _ = fvl_r_inv N σ (σ (fvl_pt N X (fvl_r_inv N σ x'))) := by rw [h.pt _ hx]
      _ = _ := fvl_r_inv_left h (fvl_r_pt_mem X hx)
  · intro x' hx'
    have := h.dS _ (fvl_r_inv_mem h hx')
    rw [fvl_r_inv_right h hx'] at this
    exact this.symm

lemma fvl_r_iso_comp {X Y Z : Seq} {σ ρ : ℤ → ℤ} (h1 : fvl_Iso N X Y σ)
    (h2 : fvl_Iso N Y Z ρ) : fvl_Iso N X Z (ρ ∘ σ) := by
  refine ⟨h2.bij.comp h1.bij, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Function.comp]
    rw [h1.nx x hx, h2.nx _ (h1.bij.mapsTo hx)]
  · intro x hx
    simp only [Function.comp]
    rw [h1.pt x hx, h2.pt _ (h1.bij.mapsTo hx)]
  · intro x hx
    exact (h2.dS _ (h1.bij.mapsTo hx)).trans (h1.dS x hx)

/-! ## Transport of the map structure -/

section transport

variable {X X' : Seq} {σ : ℤ → ℤ}

lemma fvl_r_image_image_inv (h : fvl_Iso N X X' σ) {T : Set ℤ} (hT : T ⊆ fvl_E N) :
    σ '' (fvl_r_inv N σ '' T) = T := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [fvl_r_inv_right h (hT hz)]; exact hz
  · intro hy
    exact ⟨_, ⟨y, hy, rfl⟩, fvl_r_inv_right h (hT hy)⟩

lemma fvl_r_inv_image_image (h : fvl_Iso N X X' σ) {T : Set ℤ} (hT : T ⊆ fvl_E N) :
    fvl_r_inv N σ '' (σ '' T) = T := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [fvl_r_inv_left h (hT hz)]; exact hz
  · intro hy
    exact ⟨_, ⟨y, hy, rfl⟩, fvl_r_inv_left h (hT hy)⟩

lemma fvl_r_image_sub (h : fvl_Iso N X X' σ) {T : Set ℤ} (hT : T ⊆ fvl_E N) :
    σ '' T ⊆ fvl_E N := by
  rintro _ ⟨z, hz, rfl⟩; exact h.bij.mapsTo (hT hz)

lemma fvl_r_mem_image_iff (h : fvl_Iso N X X' σ) {T : Set ℤ} (hT : T ⊆ fvl_E N) {x : ℤ}
    (hx : x ∈ fvl_E N) : σ x ∈ σ '' T ↔ x ∈ T :=
  h.bij.injOn.mem_image_iff hT hx

lemma fvl_r_ssubset_iff (h : fvl_Iso N X X' σ) {U V : Set ℤ} (hU : U ⊆ fvl_E N)
    (hV : V ⊆ fvl_E N) : σ '' U ⊂ σ '' V ↔ U ⊂ V := by
  rw [ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset,
    h.bij.injOn.image_subset_image_iff hU hV, h.bij.injOn.image_subset_image_iff hV hU]

lemma fvl_r_ncard (h : fvl_Iso N X X' σ) {U : Set ℤ} (hU : U ⊆ fvl_E N) :
    (σ '' U).ncard = U.ncard :=
  (h.bij.injOn.mono hU).ncard_image

lemma fvl_r_iter (h : fvl_Iso N X X' σ) {x : ℤ} (hx : x ∈ fvl_E N) :
    ∀ j : ℕ, (fvl_nx N X)^[j] x ∈ fvl_E N ∧ σ ((fvl_nx N X)^[j] x) = (fvl_nx N X')^[j] (σ x)
  | 0 => ⟨hx, rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := fvl_r_iter h hx j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨fvl_r_nx_mem X h1, by rw [h.nx _ h1, h2]⟩

lemma fvl_r_orb_sub (X : Seq) {x : ℤ} (hx : x ∈ fvl_E N) : fvl_orb N X x ⊆ fvl_E N := by
  rintro _ ⟨j, rfl⟩
  exact (fvl_r_iter (fvl_r_iso_id X) hx j).1

lemma fvl_r_orb_image (h : fvl_Iso N X X' σ) {x : ℤ} (hx : x ∈ fvl_E N) :
    σ '' fvl_orb N X x = fvl_orb N X' (σ x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, ((fvl_r_iter h hx j).2).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, (fvl_r_iter h hx j).2⟩

lemma fvl_r_loop_sub {ℓ : Set ℤ} (hℓ : fvl_IsLoop N X ℓ) : ℓ ⊆ fvl_E N := by
  obtain ⟨x, hx, rfl⟩ := hℓ
  exact fvl_r_orb_sub X hx

lemma fvl_r_loop_image (h : fvl_Iso N X X' σ) {ℓ : Set ℤ} (hℓ : fvl_IsLoop N X ℓ) :
    fvl_IsLoop N X' (σ '' ℓ) := by
  obtain ⟨x, hx, rfl⟩ := hℓ
  exact ⟨σ x, h.bij.mapsTo hx, fvl_r_orb_image h hx⟩

lemma fvl_r_eqv_map {r r' : ℤ → ℤ → Prop} (f : ℤ → ℤ) (hf : ∀ a b, r a b → r' (f a) (f b))
    {a b : ℤ} (hab : Relation.EqvGen r a b) : Relation.EqvGen r' (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact .rel _ _ (hf x y hxy)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

lemma fvl_r_eqv_mem {ℓ : Set ℤ} {a b : ℤ} (hab : Relation.EqvGen (fvl_cAdj N X ℓ) a b) :
    (a ∈ fvl_E N ↔ b ∈ fvl_E N) := by
  induction hab with
  | rel x y hxy => exact ⟨fun _ => hxy.2.1, fun _ => hxy.1⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma fvl_r_comp_sub (X : Seq) (ℓ : Set ℤ) {y : ℤ} (hy : y ∈ fvl_E N) :
    fvl_comp N X ℓ y ⊆ fvl_E N := fun _ hz => (fvl_r_eqv_mem hz).1 hy

lemma fvl_r_cAdj_map (h : fvl_Iso N X X' σ) {ℓ : Set ℤ} (hℓ : ℓ ⊆ fvl_E N) (a b : ℤ)
    (hab : fvl_cAdj N X ℓ a b) : fvl_cAdj N X' (σ '' ℓ) (σ a) (σ b) := by
  obtain ⟨ha, hb, haℓ, hbℓ, hr⟩ := hab
  refine ⟨h.bij.mapsTo ha, h.bij.mapsTo hb, fun hm => haℓ ((fvl_r_mem_image_iff h hℓ ha).1 hm),
    fun hm => hbℓ ((fvl_r_mem_image_iff h hℓ hb).1 hm), ?_⟩
  rcases hr with rfl | rfl
  · exact Or.inl (h.nx a ha)
  · exact Or.inr (h.pt a ha)

lemma fvl_r_comp_image_sub (h : fvl_Iso N X X' σ) {ℓ : Set ℤ} (hℓ : ℓ ⊆ fvl_E N) (y : ℤ) :
    σ '' fvl_comp N X ℓ y ⊆ fvl_comp N X' (σ '' ℓ) (σ y) := by
  rintro _ ⟨z, hz, rfl⟩
  exact fvl_r_eqv_map σ (fvl_r_cAdj_map h hℓ) hz

lemma fvl_r_comp_image (h : fvl_Iso N X X' σ) {ℓ : Set ℤ} (hℓ : ℓ ⊆ fvl_E N) {y : ℤ}
    (hy : y ∈ fvl_E N) : σ '' fvl_comp N X ℓ y = fvl_comp N X' (σ '' ℓ) (σ y) := by
  refine (fvl_r_comp_image_sub h hℓ y).antisymm ?_
  have hs := fvl_r_comp_image_sub (fvl_r_iso_symm h) (fvl_r_image_sub h hℓ) (σ y)
  rw [fvl_r_inv_image_image h hℓ, fvl_r_inv_left h hy] at hs
  have hsub := fvl_r_comp_sub X' (σ '' ℓ) (h.bij.mapsTo hy)
  intro z hz
  have := hs ⟨z, hz, rfl⟩
  rw [← fvl_r_inv_right h (hsub hz)]
  exact ⟨_, this, rfl⟩

lemma fvl_r_bdry (h : fvl_Iso N X X' σ) {ℓ U : Set ℤ} (hℓ : ℓ ⊆ fvl_E N) (hU : U ⊆ fvl_E N) :
    fvl_bdry N X' (σ '' ℓ) (σ '' U) = fvl_bdry N X ℓ U := by
  unfold fvl_bdry
  have e : {y ∈ σ '' U | fvl_pt N X' y ∈ σ '' ℓ} = σ '' {y ∈ U | fvl_pt N X y ∈ ℓ} := by
    ext y
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hp⟩
      rw [← h.pt u (hU hu), fvl_r_mem_image_iff h hℓ (fvl_r_pt_mem X (hU hu))] at hp
      exact ⟨u, ⟨hu, hp⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      rw [← h.pt u (hU hu), fvl_r_mem_image_iff h hℓ (fvl_r_pt_mem X (hU hu))]
      exact hp
  rw [e, fvl_r_ncard h ((sep_subset U _).trans hU)]

lemma fvl_r_primal (h : fvl_Iso N X X' σ) {ℓ U : Set ℤ} (hℓ : ℓ ⊆ fvl_E N)
    (hU : U ⊆ fvl_E N) : fvl_primal N X' (σ '' ℓ) (σ '' U) ↔ fvl_primal N X ℓ U := by
  unfold fvl_primal
  rw [forall_mem_image]
  refine forall₂_congr fun u hu => ?_
  rw [← h.pt u (hU hu), fvl_r_mem_image_iff h hℓ (fvl_r_pt_mem X (hU hu)), h.dS u (hU hu)]

lemma fvl_r_SH_sub {r : ℕ} {e : ℤ} {ℓ U : Set ℤ} (hS : fvl_SH N X r e ℓ U) :
    ℓ ⊆ fvl_E N ∧ U ⊆ fvl_E N := by
  obtain ⟨hℓ, -, -, ⟨y, hy, -, rfl⟩, -⟩ := hS
  exact ⟨fvl_r_loop_sub hℓ, fvl_r_comp_sub X _ hy⟩

lemma fvl_r_SH_image (h : fvl_Iso N X X' σ) {r : ℕ} {e : ℤ} {ℓ U : Set ℤ}
    (hS : fvl_SH N X r e ℓ U) : fvl_SH N X' r (σ e) (σ '' ℓ) (σ '' U) := by
  obtain ⟨hℓsub, hUsub⟩ := fvl_r_SH_sub hS
  obtain ⟨hℓ, he, heℓ, ⟨y, hy, hyℓ, rfl⟩, hcard, hpr⟩ := hS
  refine ⟨fvl_r_loop_image h hℓ, h.bij.mapsTo he,
    fun hm => heℓ ((fvl_r_mem_image_iff h hℓsub he).1 hm),
    ⟨σ y, h.bij.mapsTo hy, fun hm => hyℓ ((fvl_r_mem_image_iff h hℓsub hy).1 hm),
      fvl_r_comp_image h hℓsub hy⟩, ?_, ?_⟩
  · rw [fvl_r_ncard h hUsub]; exact hcard
  · rw [← fvl_r_comp_image h hℓsub he, fvl_r_primal h hℓsub hUsub,
      fvl_r_primal h hℓsub (fvl_r_comp_sub X ℓ he)]
    exact hpr

/-- One direction of the isomorphism invariance of `𝒟_n(e;a,b)`. -/
lemma fvl_r_D_image (h : fvl_Iso N X X' σ) {r : ℕ} {a b : ℝ} {e : ℤ} (he : e ∈ fvl_E N)
    (hD : fvl_D N X r a b e) : fvl_D N X' r a b (σ e) := by
  obtain ⟨ℓ, U, ℓ', U', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hD
  obtain ⟨hℓ, hU⟩ := fvl_r_SH_sub h1
  obtain ⟨hℓ', hU'⟩ := fvl_r_SH_sub h4
  have hτ := fvl_r_iso_symm h
  have hτe : fvl_r_inv N σ (σ e) = e := fvl_r_inv_left h he
  refine ⟨σ '' ℓ, σ '' U, σ '' ℓ', σ '' U', fvl_r_SH_image h h1, ?_, ?_,
    fvl_r_SH_image h h4, ?_, (fvl_r_ssubset_iff h hU' hU).2 h6, ?_, ?_⟩
  · rw [fvl_r_primal h hℓ hU]; exact h2
  · rw [fvl_r_bdry h hℓ hU]; exact h3
  · rw [fvl_r_bdry h hℓ' hU']; exact h5
  · intro ℓ'' U'' hS hnp hq hsub
    obtain ⟨hℓ'', hU''⟩ := fvl_r_SH_sub hS
    have hS' := fvl_r_SH_image hτ hS
    rw [hτe] at hS'
    have hτℓ := fvl_r_image_sub hτ hℓ''
    have hτU := fvl_r_image_sub hτ hU''
    refine h7 _ _ hS' ?_ ?_ ?_
    · rw [fvl_r_primal hτ hℓ'' hU'']; exact hnp
    · rw [fvl_r_bdry hτ hℓ'' hU'']; exact hq
    · rw [← fvl_r_ssubset_iff h hU hτU, fvl_r_image_image_inv h hU'']; exact hsub
  · rintro ℓ'' U'' hS ⟨hs1, hs2⟩
    obtain ⟨hℓ'', hU''⟩ := fvl_r_SH_sub hS
    have hS' := fvl_r_SH_image hτ hS
    rw [hτe] at hS'
    have hτU := fvl_r_image_sub hτ hU''
    refine h8 _ _ hS' ⟨?_, ?_⟩
    · rw [← fvl_r_ssubset_iff h hU' hτU, fvl_r_image_image_inv h hU'']; exact hs1
    · rw [← fvl_r_ssubset_iff h hτU hU, fvl_r_image_image_inv h hU'']; exact hs2

end transport

/-- **Isomorphism invariance of the intrinsic event `𝒟_n(e;a,b)`.** -/
theorem fvl_D_iso {X X' : Seq} {σ : ℤ → ℤ} (h : fvl_Iso N X X' σ) {r : ℕ} {a b : ℝ} {e : ℤ}
    (he : e ∈ fvl_E N) : fvl_D N X r a b e ↔ fvl_D N X' r a b (σ e) := by
  refine ⟨fvl_r_D_image h he, fun hD => ?_⟩
  have := fvl_r_D_image (fvl_r_iso_symm h) (h.bij.mapsTo he) hD
  rwa [fvl_r_inv_left h he] at this

/-- The decorated map of `fvl_hat N X` is that of `X`. -/
theorem fvl_D_hat (X : Seq) {r : ℕ} {a b : ℝ} {e : ℤ} (he : e ∈ fvl_E N) :
    fvl_D N (fvl_hat N X) r a b e ↔ fvl_D N X r a b e :=
  (fvl_D_iso (fvl_r_iso_hat X) he).symm

/-! ## Rerooting -/

/-- Rerooting only depends on `fvl_hat N X`. -/
lemma fvl_r_reroot_congr {X Y : Seq} (hXY : fvl_hat N X = fvl_hat N Y) (e : ℤ) :
    fvl_reroot N X e = fvl_reroot N Y e := by
  have key : ∀ X' σ, fvl_Iso N X X' σ ↔ fvl_Iso N Y X' σ := fun X' σ =>
    ⟨fun h => fvl_r_iso_congr h hXY rfl, fun h => fvl_r_iso_congr h hXY.symm rfl⟩
  have hfun : (fun X' => fvl_closed N X' ∧ ∃ σ, fvl_Iso N X X' σ ∧ σ e = 0) =
      (fun X' => fvl_closed N X' ∧ ∃ σ, fvl_Iso N Y X' σ ∧ σ e = 0) := by
    funext X'; simp only [key]
  unfold fvl_reroot
  rw [hfun, hXY]

/-- The rerooted word: closed, and isomorphic with `e ↦ 0`. -/
theorem fvl_r_reroot_spec (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {X : Seq}
    (hX : fvl_closed (2 * n) X) {e : ℤ} (he : e ∈ fvl_E (2 * n)) :
    fvl_closed (2 * n) (fvl_reroot (2 * n) X e) ∧
      fvl_hat (2 * n) (fvl_reroot (2 * n) X e) = fvl_reroot (2 * n) X e ∧
      fvl_nF (2 * n) (fvl_reroot (2 * n) X e) = fvl_nF (2 * n) X ∧
      ∃ σ, fvl_Iso (2 * n) X (fvl_reroot (2 * n) X e) σ ∧ σ e = 0 := by
  obtain ⟨⟨X₀, hX₀, hnF, σ₀, hσ₀, hσ₀e⟩, huniq⟩ := hR n hn X hX e he
  have hex : ∃ X', fvl_closed (2 * n) X' ∧ ∃ σ, fvl_Iso (2 * n) X X' σ ∧ σ e = 0 :=
    ⟨X₀, hX₀, σ₀, hσ₀, hσ₀e⟩
  have hdef : fvl_reroot (2 * n) X e = fvl_hat (2 * n) hex.choose := by
    unfold fvl_reroot; rw [dite_eq_left hex]
  obtain ⟨hc, σ, hσ, hσe⟩ := hex.choose_spec
  have hagree := huniq _ _ _ _ hc hX₀ hσ hσe hσ₀ hσ₀e
  rw [hdef]
  refine ⟨(fvl_closed_hat _).2 hc, fvl_r_hat_hat _ _, ?_, σ,
    fvl_r_iso_congr hσ rfl (fvl_r_hat_hat _ _).symm, hσe⟩
  rw [← hnF]
  exact fvl_r_nF_congr fun k h1 h2 => (fvl_r_hat_agree _ h1 (by exact_mod_cast h2)).trans
    (hagree k h1 (by exact_mod_cast h2))

/-- Characterization of the rerooted word by the uniqueness clause. -/
theorem fvl_r_reroot_eq (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {X Y : Seq}
    (hX : fvl_closed (2 * n) X) (hY : fvl_closed (2 * n) Y) {σ : ℤ → ℤ}
    (hσ : fvl_Iso (2 * n) X Y σ) {e : ℤ} (he : e ∈ fvl_E (2 * n)) (hσe : σ e = 0) :
    fvl_reroot (2 * n) X e = fvl_hat (2 * n) Y := by
  obtain ⟨hc, hh, -, ρ, hρ, hρe⟩ := fvl_r_reroot_spec hR hn hX he
  have hag := (hR n hn X hX e he).2 _ _ _ _ hc hY hρ hρe hσ hσe
  rw [← hh]
  exact fvl_r_hat_eq fun k h1 h2 => hag k h1 (by exact_mod_cast h2)

/-- **The intrinsic event is preserved by rerooting** at the marked triangle. -/
theorem fvl_D_reroot (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {X : Seq}
    (hX : fvl_closed (2 * n) X) {e : ℤ} (he : e ∈ fvl_E (2 * n)) {r : ℕ} {a b : ℝ} :
    fvl_closed (2 * n) (fvl_reroot (2 * n) X e) ∧
      (fvl_D (2 * n) X r a b e → fvl_D (2 * n) (fvl_reroot (2 * n) X e) r a b 0) := by
  obtain ⟨hc, -, -, σ, hσ, hσe⟩ := fvl_r_reroot_spec hR hn hX he
  refine ⟨hc, fun hD => ?_⟩
  rw [← hσe]
  exact (fvl_D_iso hσ he).1 hD

end FV
