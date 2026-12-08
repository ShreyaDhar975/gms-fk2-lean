import FV.LargeBlockRoot2
import GMSFK2.Intro

/-!
# FV §10, Lemma `lem:lb-uniform-root` (l.4167-4210): the uniform root

* (A) `fvl_D_iso`, `fvl_D_hat`, `fvl_closed_hat`, `fvl_D_reroot` (in `FV.LargeBlockRoot1`):
  the intrinsic event `𝒟_n(e;a,b)` is invariant under isomorphisms of decorated maps, and is
  carried by rerooting at `e` to the event at the root `0`.
* (B) `fvl_uniform_root`: rerooting a word of `E_n = {X(1,2n) = ∅}` at a uniform label
  `e ∈ [0,2n)` preserves the law: for every event `A` depending on `X_1 ⋯ X_{2n}`,
  `Σ_{e < 2n} P(E_n, reroot(X,e) ∈ A) = 2n · P(E_n ∩ A)`.

Proof of (B): `P(X_1 ⋯ X_{2n} = w)` for a closed word `w` only depends on the number of `F`'s
(`Sheffield.prob_segment_eq`), which rerooting preserves; and for each closed word `y` the
pairs `(e, w)` with `reroot(w, e) = y` are in bijection with the labels `e' < 2n` via
`e' ↦ (σ_{e'}(0), reroot(y, e'))` (`fvl_r_fiber_card`), by the uniqueness clause of
`Imported.SheffieldReroot` and rigidity of rooted maps (`fvl_r_rigid`).
-/

open Sheffield Sheffield.Proved MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS.FK2

/-! ## Words and segments -/

lemma fvl_r_cast (n : ℕ) : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring

lemma fvl_r_seg_eq (X : Seq) (n : ℕ) : segment X 1 (2 * (n : ℤ)) = segN X 1 (2 * n) := by
  rw [segment_eq_segN]; congr 1; omega

lemma fvl_r_segN_get (X : Seq) (a : ℤ) {k i : ℕ} (hi : i < k) :
    (segN X a k)[i]? = some (X (a + i)) :=
  segN_getElem X a k i hi

lemma fvl_r_agree_of_seg {n : ℕ} {X Y : Seq}
    (h : segment X 1 (2 * (n : ℤ)) = segment Y 1 (2 * (n : ℤ))) :
    ∀ k : ℤ, 1 ≤ k → k ≤ ((2 * n : ℕ) : ℤ) → X k = Y k := by
  intro k h1 h2
  rw [fvl_r_cast] at h2
  rw [fvl_r_seg_eq, fvl_r_seg_eq] at h
  have := congrArg (fun l => l[(k - 1).toNat]?) h
  rw [fvl_r_segN_get _ _ (by omega), fvl_r_segN_get _ _ (by omega)] at this
  have hk : (1 : ℤ) + ((k - 1).toNat : ℤ) = k := by omega
  rw [hk] at this
  exact Option.some_injective _ this

lemma fvl_r_seg_of_agree {n : ℕ} {X Y : Seq}
    (h : ∀ k : ℤ, 1 ≤ k → k ≤ ((2 * n : ℕ) : ℤ) → X k = Y k) :
    segment X 1 (2 * (n : ℤ)) = segment Y 1 (2 * (n : ℤ)) := by
  rw [← fvl_r_cast]; exact fvl_r_segment_congr h

/-- A representative bi-infinite word of a finite word (`X_k = w_{k-1}`). -/
def fvl_r_rep (w : List Sym) : Seq := fun k => w.getD (k - 1).toNat .flex

lemma fvl_r_seg_rep {n : ℕ} {w : List Sym} (hw : w.length = 2 * n) :
    segment (fvl_r_rep w) 1 (2 * (n : ℤ)) = w := by
  rw [fvl_r_seg_eq]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * n
  · rw [fvl_r_segN_get _ _ hi]
    simp only [fvl_r_rep]
    rw [show ((1 : ℤ) + (i : ℤ) - 1).toNat = i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by rw [segN_length]; omega), List.getElem?_eq_none (by omega)]

lemma fvl_r_closed_iff {n : ℕ} (X : Seq) :
    fvl_closed (2 * n) X ↔ reduce (segment X 1 (2 * (n : ℤ))) = Reduced.empty := by
  unfold fvl_closed window; rw [fvl_r_cast]

lemma fvl_r_empty_iff {n : ℕ} (X : Seq) : X ∈ EmptyEvent n ↔ fvl_closed (2 * n) X := by
  unfold fvl_closed; rw [fvl_r_cast]; rfl

lemma fvl_r_mem_C {n : ℕ} (X : Seq) :
    segment X 1 (2 * (n : ℤ)) ∈ emptyWords n ↔ fvl_closed (2 * n) X := by
  rw [mem_emptyWords, fvl_r_closed_iff]
  exact ⟨fun h => h.2, fun h => ⟨length_segment X n, h⟩⟩

lemma fvl_r_rep_closed {n : ℕ} {w : List Sym} (hw : w ∈ emptyWords n) :
    fvl_closed (2 * n) (fvl_r_rep w) := by
  obtain ⟨hl, hr⟩ := mem_emptyWords.1 hw
  rw [fvl_r_closed_iff, fvl_r_seg_rep hl]; exact hr

lemma fvl_r_agree_rep {n : ℕ} (X : Seq) :
    ∀ k : ℤ, 1 ≤ k → k ≤ ((2 * n : ℕ) : ℤ) →
      X k = fvl_r_rep (segment X 1 (2 * (n : ℤ))) k :=
  fvl_r_agree_of_seg (fvl_r_seg_rep (length_segment X n)).symm

lemma fvl_r_hat_rep {n : ℕ} (X : Seq) :
    fvl_hat (2 * n) X = fvl_hat (2 * n) (fvl_r_rep (segment X 1 (2 * (n : ℤ)))) :=
  fvl_r_hat_eq (fvl_r_agree_rep X)

lemma fvl_r_seg_hat {n : ℕ} (X : Seq) :
    segment (fvl_hat (2 * n) X) 1 (2 * (n : ℤ)) = segment X 1 (2 * (n : ℤ)) :=
  fvl_r_seg_of_agree fun _ h1 h2 => fvl_r_hat_agree X h1 h2

lemma fvl_r_mem_E {n : ℕ} {e : ℕ} (he : e < 2 * n) : (e : ℤ) ∈ fvl_E (2 * n) :=
  ⟨by omega, by push_cast; omega⟩

/-! ## The chosen rerooting isomorphism -/

/-- An isomorphism from `X` to its rerooting at `e`, sending `e` to `0`. -/
def fvl_r_sig (N : ℕ) (X : Seq) (e : ℤ) : ℤ → ℤ :=
  if h : ∃ σ, fvl_Iso N X (fvl_reroot N X e) σ ∧ σ e = 0 then h.choose else id

lemma fvl_r_sig_spec (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {X : Seq}
    (hX : fvl_closed (2 * n) X) {e : ℤ} (he : e ∈ fvl_E (2 * n)) :
    fvl_Iso (2 * n) X (fvl_reroot (2 * n) X e) (fvl_r_sig (2 * n) X e) ∧
      fvl_r_sig (2 * n) X e e = 0 := by
  obtain ⟨-, -, -, hex⟩ := fvl_r_reroot_spec hR hn hX he
  unfold fvl_r_sig
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-! ## The rerooting map on closed words -/

/-- `(e, w) ↦` the word of `w` rerooted at `e`. -/
def fvl_r_Phi (n : ℕ) (x : ℕ × List Sym) : List Sym :=
  segment (fvl_reroot (2 * n) (fvl_r_rep x.2) x.1) 1 (2 * (n : ℤ))

lemma fvl_r_Phi_mem (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {e : ℕ} {w : List Sym}
    (he : e < 2 * n) (hw : w ∈ emptyWords n) : fvl_r_Phi n (e, w) ∈ emptyWords n :=
  (fvl_r_mem_C _).2 (fvl_r_reroot_spec hR hn (fvl_r_rep_closed hw) (fvl_r_mem_E he)).1

lemma fvl_r_Phi_count (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {e : ℕ}
    {w : List Sym} (he : e < 2 * n) (hw : w ∈ emptyWords n) :
    (fvl_r_Phi n (e, w)).count .flex = w.count .flex := by
  obtain ⟨-, -, hnF, -⟩ := fvl_r_reroot_spec hR hn (fvl_r_rep_closed hw) (fvl_r_mem_E he)
  unfold fvl_nF at hnF
  rw [fvl_r_cast, fvl_r_seg_rep (mem_emptyWords.1 hw).1] at hnF
  exact hnF

lemma fvl_r_Phi_A {n : ℕ} (A : Set Seq)
    (hA : ∀ X Y : Seq, (∀ k : ℤ, 1 ≤ k → k ≤ 2 * (n : ℤ) → X k = Y k) → (X ∈ A ↔ Y ∈ A))
    (X : Seq) : X ∈ A ↔ fvl_r_rep (segment X 1 (2 * (n : ℤ))) ∈ A :=
  hA _ _ fun k h1 h2 => fvl_r_agree_rep X k h1 (by rw [fvl_r_cast]; exact h2)

lemma fvl_r_Phi_iff (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {e : ℕ}
    {w y : List Sym} (he : e < 2 * n) (hw : w ∈ emptyWords n) (hy : y ∈ emptyWords n) :
    fvl_r_Phi n (e, w) = y ↔
      ∃ σ, fvl_Iso (2 * n) (fvl_r_rep w) (fvl_r_rep y) σ ∧ σ e = 0 := by
  have hyl := (mem_emptyWords.1 hy).1
  constructor
  · intro h
    obtain ⟨-, -, -, σ, hσ, hσe⟩ :=
      fvl_r_reroot_spec hR hn (fvl_r_rep_closed hw) (fvl_r_mem_E he)
    refine ⟨σ, fvl_r_iso_congr hσ rfl ?_, hσe⟩
    refine fvl_r_hat_eq (fvl_r_agree_of_seg ?_)
    rw [fvl_r_seg_rep hyl]; exact h
  · rintro ⟨σ, hσ, hσe⟩
    unfold fvl_r_Phi
    simp only
    rw [fvl_r_reroot_eq hR hn (fvl_r_rep_closed hw) (fvl_r_rep_closed hy) hσ (fvl_r_mem_E he) hσe,
      fvl_r_seg_hat, fvl_r_seg_rep hyl]

/-- **The fibres of rerooting have exactly `2n` elements.** -/
theorem fvl_r_fiber_card (hR : Imported.SheffieldReroot) {n : ℕ} (hn : 1 ≤ n) {y : List Sym}
    (hy : y ∈ emptyWords n) :
    ((Finset.range (2 * n) ×ˢ emptyWords n).filter (fun x => fvl_r_Phi n x = y)).card =
      2 * n := by
  have hyc := fvl_r_rep_closed hy
  have h0 : (0 : ℤ) ∈ fvl_E (2 * n) := ⟨le_refl _, by push_cast; omega⟩
  set Y := fvl_r_rep y
  -- the data attached to a label `e'` of `y`
  let R : ℕ → Seq := fun e' => fvl_reroot (2 * n) Y e'
  let sg : ℕ → ℤ → ℤ := fun e' => fvl_r_sig (2 * n) Y e'
  have hspec : ∀ e' : ℕ, e' < 2 * n → fvl_closed (2 * n) (R e') ∧
      fvl_hat (2 * n) (R e') = R e' ∧ fvl_Iso (2 * n) Y (R e') (sg e') ∧ sg e' e' = 0 := by
    intro e' he'
    obtain ⟨hc, hh, -, -⟩ := fvl_r_reroot_spec hR hn hyc (fvl_r_mem_E he')
    obtain ⟨hi, hie⟩ := fvl_r_sig_spec hR hn hyc (fvl_r_mem_E he')
    exact ⟨hc, hh, hi, hie⟩
  have hsg0 : ∀ e' : ℕ, e' < 2 * n → sg e' 0 ∈ fvl_E (2 * n) := fun e' he' =>
    (hspec e' he').2.2.1.bij.mapsTo h0
  have hrepR : ∀ e' : ℕ, e' < 2 * n →
      fvl_hat (2 * n) (fvl_r_rep (segment (R e') 1 (2 * (n : ℤ)))) = fvl_hat (2 * n) (R e') :=
    fun e' _ => (fvl_r_hat_rep (R e')).symm
  suffices hcard : (Finset.range (2 * n)).card =
      ((Finset.range (2 * n) ×ˢ emptyWords n).filter (fun x => fvl_r_Phi n x = y)).card by
    rw [← hcard, Finset.card_range]
  refine Finset.card_bij (fun e' _ => ((sg e' 0).toNat, segment (R e') 1 (2 * (n : ℤ))))
    ?_ ?_ ?_
  · -- maps to the fibre
    intro e' he'
    rw [Finset.mem_range] at he'
    obtain ⟨hc, -, hi, hie⟩ := hspec e' he'
    have hm := hsg0 e' he'
    have hwC : segment (R e') 1 (2 * (n : ℤ)) ∈ emptyWords n := (fvl_r_mem_C _).2 hc
    have hlt : (sg e' 0).toNat < 2 * n := by
      obtain ⟨h1, h2⟩ := hm; push_cast at h2; omega
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨hlt, hwC⟩, (fvl_r_Phi_iff hR hn hlt hwC hy).2 ⟨fvl_r_inv (2 * n) (sg e'), ?_, ?_⟩⟩
    · exact fvl_r_iso_congr (fvl_r_iso_symm hi) (hrepR e' he').symm rfl
    · rw [Int.toNat_of_nonneg hm.1]; exact fvl_r_inv_left hi h0
  · -- injective
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_range] at he₁ he₂
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h01, hseg⟩ := heq
    have h0eq : sg e₁ 0 = sg e₂ 0 := by
      have := congrArg (fun z : ℕ => (z : ℤ)) h01
      rwa [Int.toNat_of_nonneg (hsg0 e₁ he₁).1, Int.toNat_of_nonneg (hsg0 e₂ he₂).1] at this
    obtain ⟨-, hh1, hi1, hie1⟩ := hspec e₁ he₁
    obtain ⟨-, hh2, hi2, hie2⟩ := hspec e₂ he₂
    have hR12 : fvl_hat (2 * n) (R e₁) = fvl_hat (2 * n) (R e₂) := by
      rw [← hrepR e₁ he₁, ← hrepR e₂ he₂, hseg]
    have hα := fvl_r_iso_comp hi1 (fvl_r_iso_congr (fvl_r_iso_symm hi2) hR12.symm rfl)
    have hα0 : (fvl_r_inv (2 * n) (sg e₂) ∘ sg e₁) 0 = 0 := by
      simp only [Function.comp, h0eq]; exact fvl_r_inv_left hi2 h0
    have := fvl_r_rigid hyc hα hα0 _ (fvl_r_mem_E he₁)
    simp only [Function.comp, hie1] at this
    rw [← hie2, fvl_r_inv_left hi2 (fvl_r_mem_E he₂)] at this
    exact_mod_cast this.symm
  · -- surjective
    rintro ⟨e, w⟩ hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨he, hw⟩, hΦ⟩ := hx
    obtain ⟨ρ, hρ, hρe⟩ := (fvl_r_Phi_iff hR hn he hw hy).1 hΦ
    have hwc := fvl_r_rep_closed hw
    have hm : ρ 0 ∈ fvl_E (2 * n) := hρ.bij.mapsTo h0
    have hlt : (ρ 0).toNat < 2 * n := by obtain ⟨h1, h2⟩ := hm; push_cast at h2; omega
    refine ⟨(ρ 0).toNat, Finset.mem_range.2 hlt, ?_⟩
    obtain ⟨-, hh, hi, hie⟩ := hspec _ hlt
    have hcast : (((ρ 0).toNat : ℕ) : ℤ) = ρ 0 := Int.toNat_of_nonneg hm.1
    have hRw : R (ρ 0).toNat = fvl_hat (2 * n) (fvl_r_rep w) := by
      simp only [R, hcast]
      exact fvl_r_reroot_eq hR hn hyc hwc (fvl_r_iso_symm hρ) hm (fvl_r_inv_left hρ h0)
    have hγ := fvl_r_iso_comp hρ hi
    rw [hRw] at hγ
    have hγ' := fvl_r_iso_congr hγ rfl (fvl_r_hat_hat _ _)
    have hγ0 : (sg (ρ 0).toNat ∘ ρ) 0 = 0 := by
      simp only [Function.comp]
      have := hie; rw [hcast] at this; exact this
    have hfix := fvl_r_rigid hwc hγ' hγ0 _ (fvl_r_mem_E he)
    simp only [Function.comp, hρe] at hfix
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hfix]; simp
    · rw [hRw, fvl_r_seg_hat, fvl_r_seg_rep (mem_emptyWords.1 hw).1]

/-! ## Lemma 41 -/

lemma fvl_r_mu_sum (p : unitInterval) (n : ℕ) (T : Finset (List Sym)) :
    mu p {X | segment X 1 (2 * (n : ℤ)) ∈ T} =
      ∑ w ∈ T, mu p {X | segment X 1 (2 * (n : ℤ)) = w} := by
  have : {X : Seq | segment X 1 (2 * (n : ℤ)) ∈ T} =
      ⋃ w ∈ T, {X | segment X 1 (2 * (n : ℤ)) = w} := by
    ext X; simp
  rw [this, measure_biUnion_finset]
  · intro w _ w' _ hww'
    exact Set.disjoint_left.2 fun X h h' => hww' (h.symm.trans h')
  · exact fun w _ => measurableSet_segment_eq n w

/-- **Lemma `lem:lb-uniform-root` (uniform root), counting form.** Rerooting a closed word of
length `2n` at a uniformly chosen triangle label `e ∈ [0,2n)` preserves the (unnormalized)
law `P(· ∩ E_n)`: for every event `A` depending only on `X_1 ⋯ X_{2n}`,
`Σ_{e < 2n} P(X ∈ E_n, reroot(X, e) ∈ A) = 2n · P(E_n ∩ A)`. -/
theorem fvl_uniform_root (hR : Imported.SheffieldReroot) (p : unitInterval) {n : ℕ}
    (hn : 1 ≤ n) (A : Set Seq)
    (hA : ∀ X Y : Seq, (∀ k : ℤ, 1 ≤ k → k ≤ 2 * (n : ℤ) → X k = Y k) → (X ∈ A ↔ Y ∈ A)) :
    ∑ e ∈ Finset.range (2 * n),
        mu p {X | X ∈ GMS.FK2.EmptyEvent n ∧ fvl_reroot (2 * n) X (e : ℤ) ∈ A}
      = (2 * n : ℝ≥0∞) * mu p (GMS.FK2.EmptyEvent n ∩ A) := by
  set C := emptyWords n
  let wt : List Sym → ℝ≥0∞ := fun w => mu p {X | segment X 1 (2 * (n : ℤ)) = w}
  let g : List Sym → ℝ≥0∞ := fun y => if fvl_r_rep y ∈ A then wt y else 0
  have hwt : ∀ e : ℕ, e < 2 * n → ∀ w ∈ C, wt (fvl_r_Phi n (e, w)) = wt w := by
    intro e he w hw
    have hΦ := fvl_r_Phi_mem hR hn he hw
    obtain ⟨hl, hr⟩ := mem_emptyWords.1 hw
    obtain ⟨hl', hr'⟩ := mem_emptyWords.1 hΦ
    simp only [wt]
    rw [Sheffield.prob_segment_eq p n _ hl hr, Sheffield.prob_segment_eq p n _ hl' hr',
      fvl_r_Phi_count hR hn he hw]
  have hL : ∀ e ∈ Finset.range (2 * n),
      mu p {X | X ∈ EmptyEvent n ∧ fvl_reroot (2 * n) X (e : ℤ) ∈ A} =
        ∑ w ∈ C, g (fvl_r_Phi n (e, w)) := by
    intro e he
    rw [Finset.mem_range] at he
    have hset : {X | X ∈ EmptyEvent n ∧ fvl_reroot (2 * n) X (e : ℤ) ∈ A} =
        {X | segment X 1 (2 * (n : ℤ)) ∈
          C.filter (fun w => fvl_reroot (2 * n) (fvl_r_rep w) e ∈ A)} := by
      ext X
      simp only [mem_ofPred_eq, Finset.mem_filter, C]
      rw [fvl_r_mem_C, fvl_r_empty_iff, fvl_r_reroot_congr (fvl_r_hat_rep X)]
    rw [hset, fvl_r_mu_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [g]
    have hAeq : fvl_reroot (2 * n) (fvl_r_rep w) e ∈ A ↔ fvl_r_rep (fvl_r_Phi n (e, w)) ∈ A :=
      fvl_r_Phi_A A hA _
    rw [hwt e he w hw]
    by_cases h : fvl_reroot (2 * n) (fvl_r_rep w) e ∈ A
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hAeq.1 h))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hAeq.2 h')))]
  have hRHS : mu p (EmptyEvent n ∩ A) = ∑ y ∈ C, g y := by
    have hset : EmptyEvent n ∩ A =
        {X | segment X 1 (2 * (n : ℤ)) ∈ C.filter (fun w => fvl_r_rep w ∈ A)} := by
      ext X
      simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_filter, C]
      rw [fvl_r_mem_C, fvl_r_empty_iff, ← fvl_r_Phi_A A hA X]
    rw [hset, fvl_r_mu_sum, Finset.sum_filter]
  have hmaps : ∀ x ∈ Finset.range (2 * n) ×ˢ C, fvl_r_Phi n x ∈ C := by
    rintro ⟨e, w⟩ hx
    rw [Finset.mem_product, Finset.mem_range] at hx
    exact fvl_r_Phi_mem hR hn hx.1 hx.2
  rw [Finset.sum_congr rfl hL, hRHS, ← Finset.sum_product (f := fun x => g (fvl_r_Phi n x)),
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g y) (fun x hx => by
      rw [(Finset.mem_filter.1 hx).2]),
    Finset.sum_const, fvl_r_fiber_card hR hn hy, nsmul_eq_mul]
  push_cast
  ring

end FV
