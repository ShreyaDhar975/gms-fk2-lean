import FV.OuterDefs
import FV.ShieldWalkW1

/-!
# FV Lemma 19 (`lem:fp-tails`), part 1: deterministic lemmas

Source: `source/finite_volume_proof_reviewed.tex`, l.2128-2199 (forward blocks), l.1546-1636
(backward atoms).

* `fvc_F_cF_step`, `fvc_F_tau1_iff`: `τ_1 = L + 1` iff `R(X_1 ⋯ X_L)` has typed orders only
  (no `F`, no burger) and `X_{L+1} = F` (l.2140-2150, the word-level half of eq. `fp-word-law`).
* `fvc_F_core_good`: at an atom boundary `t_n` of the backward decomposition, `X(-t_n,-1)` has no
  burger iff both atom walks stay `≥ 0` up to `n` (from `fvd_A_core`); then the number of
  cheeseburger orders is `S^C_n` (eq. `fp-C-endpoint`).
* `fvc_F_walkB_comp`: the functional `B` is invariant under the time change by a nondecreasing
  unit-step clock (zero steps of the other colour do not change `B`, l.2203).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP
open scoped Classical ENNReal
open Sheffield.Proved.VC (shiftBy)

noncomputable section

namespace FV

/-! ## The prefix reduction `R(X_1 ⋯ X_j)` -/

lemma fvc_F_extractLast_true {α : Type*} (l : List α) :
    extractLast (fun _ => true) l = none ↔ l = [] := by
  cases l with
  | nil => simp [extractLast]
  | cons a l =>
    simp only [extractLast, reduceCtorEq, iff_false]
    split <;> simp

/-- `cF` after one step of the reduction. -/
lemma fvc_F_cF_step (r : Reduced) (s : Sym) :
    cF (r.step s) = cF r + if s = .flex ∧ r.burgers = [] then 1 else 0 := by
  rcases s with b | b | _
  · simp [Reduced.step, cF]
  · simp only [Reduced.step, Reduced.fill, reduceCtorEq, false_and, if_false, add_zero]
    split <;> simp [cF]
  · simp only [Reduced.step, Reduced.fill, true_and]
    by_cases hb : r.burgers = []
    · have : extractLast (Demand.fills .flex) r.burgers = none := by
        rw [hb]; rfl
      rw [this, if_pos hb]; simp [cF]
    · have : extractLast (Demand.fills .flex) r.burgers ≠ none := by
        intro h; exact hb ((fvc_F_extractLast_true _).1 h)
      obtain ⟨⟨x, l⟩, hx⟩ := Option.ne_none_iff_exists'.1 this
      rw [hx, if_neg hb]; simp [cF]

lemma fvc_F_window_succ (X : Seq) (j : ℕ) :
    window X 1 ((j + 1 : ℕ) : ℤ) = (window X 1 (j : ℤ)).step (X ((j : ℤ) + 1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_one, Nat.cast_zero, zero_add]
    rw [fvd_A_window_single]
    have : window X 1 0 = Reduced.empty := by
      simp [window, Sheffield.segment, reduce]
    rw [this]; rfl
  · push_cast
    exact fvd_A_window_snoc X (by omega)

lemma fvc_F_cF_succ (X : Seq) (j : ℕ) :
    cF (window X 1 ((j + 1 : ℕ) : ℤ)) = cF (window X 1 (j : ℤ)) +
      if X ((j : ℤ) + 1) = .flex ∧ (window X 1 (j : ℤ)).burgers = [] then 1 else 0 := by
  rw [fvc_F_window_succ, fvc_F_cF_step]

lemma fvc_F_cF_mono (X : Seq) {j j' : ℕ} (h : j ≤ j') :
    cF (window X 1 (j : ℤ)) ≤ cF (window X 1 (j' : ℤ)) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [fvc_F_cF_succ]; omega

lemma fvc_F_cF_zero (X : Seq) : cF (window X 1 ((0 : ℕ) : ℤ)) = 0 := by
  simp [window, Sheffield.segment, reduce, Reduced.empty, cF]

lemma fvc_F_tau0 (X : Seq) : fvc_tau X 0 = 0 := by
  have h : fvc_tauOK X 0 := ⟨0, fvc_F_cF_zero X⟩
  unfold fvc_tau; rw [dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (fvc_F_cF_zero X))

/-- **`τ_1 = L + 1`** iff `R(X_1 ⋯ X_L)` consists of typed orders only and `X_{L+1} = F`
(l.2140-2150). -/
theorem fvc_F_tau1_iff (X : Seq) (L : ℕ) :
    (fvc_tauOK X 1 ∧ fvc_tau X 1 = L + 1) ↔
      (cF (window X 1 (L : ℤ)) = 0 ∧ (window X 1 (L : ℤ)).burgers = [] ∧
        X ((L : ℤ) + 1) = .flex) := by
  constructor
  · rintro ⟨hok, hτ⟩
    unfold fvc_tau at hτ; rw [dif_pos hok] at hτ
    have hs := Nat.find_spec hok
    rw [hτ] at hs
    have hmin := Nat.find_min hok (show L < Nat.find hok by omega)
    have hmono := fvc_F_cF_mono X (Nat.le_succ L)
    have hsucc := fvc_F_cF_succ X L
    have h0 : cF (window X 1 (L : ℤ)) = 0 := by omega
    rw [h0, hs] at hsucc
    split_ifs at hsucc with hc
    · exact ⟨h0, hc.2, hc.1⟩
    · omega
  · rintro ⟨h0, hb, hF⟩
    have hsucc := fvc_F_cF_succ X L
    rw [if_pos ⟨hF, hb⟩, h0] at hsucc
    have hok : fvc_tauOK X 1 := ⟨L + 1, hsucc⟩
    refine ⟨hok, ?_⟩
    unfold fvc_tau; rw [dif_pos hok]
    apply le_antisymm (Nat.find_min' hok hsucc)
    by_contra hlt
    push Not at hlt
    have := Nat.find_spec hok
    have hm := fvc_F_cF_mono X (show Nat.find hok ≤ L by omega)
    omega

lemma fvc_F_tau1_pos {X : Seq} (h : fvc_tauOK X 1) : 1 ≤ fvc_tau X 1 := by
  unfold fvc_tau; rw [dif_pos h]
  by_contra h0
  have hs := Nat.find_spec h
  rw [show Nat.find h = 0 by omega, fvc_F_cF_zero] at hs
  omega

/-- The prefix reduction seen from the shifted word. -/
lemma fvc_F_window_shift (X : Seq) (L : ℕ) :
    window X 1 (L : ℤ) = window (shiftBy ((L : ℤ) + 1) X) (-(L : ℤ)) (-1) := by
  rw [Sheffield.Proved.VC.window_shiftBy]; congr 1 <;> ring

/-! ## Atom boundaries -/

/-- Both atom walks stay `≥ 0` during the first `n` atoms. -/
def fvc_F_good (n : ℕ) (a : ℕ → Bool × ℤ) : Prop :=
  ∀ i ≤ n, 0 ≤ fvd_SH a i ∧ 0 ≤ fvd_SC a i

lemma fvc_F_M_eq_zero_iff (f : ℕ → ℤ) (hf : f 0 = 0) (n : ℕ) :
    fvd_A_M f n = 0 ↔ ∀ i ≤ n, 0 ≤ f i := by
  constructor
  · intro h i hi; have := fvd_A_M_le f hi; omega
  · intro h
    obtain ⟨i, hi, he⟩ := fvd_A_M_exists f n
    have := fvd_A_M_le f (Nat.zero_le n)
    have := h i hi
    omega

lemma fvc_F_burgers_nil_iff (r : Reduced) : r.burgers = [] ↔ cB r .H = 0 ∧ cB r .C = 0 := by
  constructor
  · intro h; simp [cB, h]
  · rintro ⟨h1, h2⟩
    rw [List.eq_nil_iff_forall_not_mem]
    intro b hb
    cases b
    · exact (List.count_eq_zero.1 h2) hb
    · exact (List.count_eq_zero.1 h1) hb

/-- **Atom boundaries** (from `fvd_A_core`): `X(-t_n,-1)` has no flexible order; it has no
burger iff both atom walks stay `≥ 0` up to `n`; in that case it has exactly `S^C_n`
cheeseburger orders (eq. `fp-C-endpoint`) and `S^H_n` hamburger orders. -/
theorem fvc_F_core_good (X : Seq) (hOK : ∀ n, fvd_A_OKn n X) (n : ℕ) :
    cF (window X (-(fvd_A_time n X : ℤ)) (-1)) = 0 ∧
      ((window X (-(fvd_A_time n X : ℤ)) (-1)).burgers = [] ↔ fvc_F_good n (fvd_A_atoms X)) ∧
      (fvc_F_good n (fvd_A_atoms X) →
        (cO (window X (-(fvd_A_time n X : ℤ)) (-1)) .C : ℤ) = fvd_SC (fvd_A_atoms X) n ∧
        (cO (window X (-(fvd_A_time n X : ℤ)) (-1)) .H : ℤ) = fvd_SH (fvd_A_atoms X) n) := by
  obtain ⟨hF, hb⟩ := fvd_A_core X hOK n
  obtain ⟨hBH, hOH⟩ := hb .H
  obtain ⟨hBC, hOC⟩ := hb .C
  change cF (fvd_A_W X n) = 0 at hF
  simp only [fvd_A_bool] at hBH hOH hBC hOC
  have eH := fvc_F_M_eq_zero_iff (fvd_Swalk (fvd_A_atoms X) true) (fvd_A_Swalk_zero _ _) n
  have eC := fvc_F_M_eq_zero_iff (fvd_Swalk (fvd_A_atoms X) false) (fvd_A_Swalk_zero _ _) n
  refine ⟨hF, ?_, ?_⟩
  · change (fvd_A_W X n).burgers = [] ↔ _
    rw [fvc_F_burgers_nil_iff]
    unfold fvc_F_good fvd_SH fvd_SC
    constructor
    · rintro ⟨h1, h2⟩ i hi
      have a1 : fvd_A_M (fvd_Swalk (fvd_A_atoms X) true) n = 0 := by
        have : (cB (fvd_A_W X n) .H : ℤ) = 0 := by rw [h1]; rfl
        omega
      have a2 : fvd_A_M (fvd_Swalk (fvd_A_atoms X) false) n = 0 := by
        have : (cB (fvd_A_W X n) .C : ℤ) = 0 := by rw [h2]; rfl
        omega
      exact ⟨eH.1 a1 i hi, eC.1 a2 i hi⟩
    · intro h
      have a1 := eH.2 fun i hi => (h i hi).1
      have a2 := eC.2 fun i hi => (h i hi).2
      constructor <;> omega
  · intro h
    have a1 := eH.2 fun i hi => (h i hi).1
    have a2 := eC.2 fun i hi => (h i hi).2
    change (cO (fvd_A_W X n) .C : ℤ) = _ ∧ (cO (fvd_A_W X n) .H : ℤ) = _
    unfold fvd_SC fvd_SH
    constructor <;> omega

/-! ## Time change of the functional `B` -/

section TimeChange

variable (s : ℕ → ℤ) (φ : ℕ → ℕ)

lemma fvc_F_phi_mono (hφ : ∀ j, φ (j + 1) = φ j ∨ φ (j + 1) = φ j + 1) {j j' : ℕ} (h : j ≤ j') :
    φ j ≤ φ j' := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    show φ j ≤ φ (m + 1)
    rcases hφ m with e | e <;> omega

lemma fvc_F_phi_ivt (hφ : ∀ j, φ (j + 1) = φ j ∨ φ (j + 1) = φ j + 1) {j j' : ℕ} (h : j ≤ j') :
    ∀ i, φ j ≤ i → i ≤ φ j' → ∃ r, j ≤ r ∧ r ≤ j' ∧ φ r = i := by
  induction h with
  | refl => intro i h1 h2; exact ⟨j, le_rfl, le_rfl, by omega⟩
  | @step m hm ih =>
    intro i h1 h2
    change i ≤ φ (m + 1) at h2
    show ∃ r, j ≤ r ∧ r ≤ m + 1 ∧ φ r = i
    by_cases hi : i ≤ φ m
    · obtain ⟨r, hr1, hr2, hr⟩ := ih i h1 hi
      exact ⟨r, hr1, Nat.le_succ_of_le hr2, hr⟩
    · refine ⟨m + 1, Nat.le_succ_of_le hm, le_rfl, ?_⟩
      rcases hφ m with e | e <;> omega

lemma fvc_F_sufMin_comp (hφ : ∀ j, φ (j + 1) = φ j ∨ φ (j + 1) = φ j + 1) {n j : ℕ}
    (hj : j ≤ n) :
    fvc_sufMin (fun r => s (φ r)) n j = fvc_sufMin s (φ n) (φ j) := by
  have hmn := fvc_F_phi_mono φ hφ hj
  obtain ⟨a1, r1, hr1, hr1', e1⟩ := fvc_sufMin_spec (fun r => s (φ r)) hj
  obtain ⟨a2, i2, hi2, hi2', e2⟩ := fvc_sufMin_spec s hmn
  obtain ⟨r2, hr2, hr2', e3⟩ := fvc_F_phi_ivt φ hφ hj i2 hi2 hi2'
  apply le_antisymm
  · have := a1 r2 hr2 hr2'
    rw [e3, e2] at this; exact this
  · have := a2 (φ r1) (fvc_F_phi_mono φ hφ hr1) (fvc_F_phi_mono φ hφ hr1')
    rw [e1] at this; exact this

/-- **Time change**: if `φ 0 = 0` and `φ` has steps `0` or `1`, then
`B(s_{φ(0)},…,s_{φ(n)}) = B(s_0,…,s_{φ(n)})`. -/
theorem fvc_F_walkB_comp (h0 : φ 0 = 0) (hφ : ∀ j, φ (j + 1) = φ j ∨ φ (j + 1) = φ j + 1)
    (n : ℕ) : fvc_walkB (fun j => s (φ j)) n = fvc_walkB s (φ n) := by
  unfold fvc_walkB
  -- the `k`-values
  have hk_up : ∀ j, 1 ≤ j → j ≤ n → φ j = φ (j - 1) + 1 →
      fvc_k (fun r => s (φ r)) n j = fvc_k s (φ n) (φ j) := by
    intro j h1 hj hup
    unfold fvc_k
    rw [fvc_F_sufMin_comp s φ hφ hj]
    rw [show φ j - 1 = φ (j - 1) by omega]
  have hk_flat : ∀ j, 1 ≤ j → j ≤ n → φ j = φ (j - 1) →
      fvc_k (fun r => s (φ r)) n j ≤ 0 := by
    intro j h1 hj hfl
    unfold fvc_k
    rw [fvc_F_sufMin_comp s φ hφ hj]
    have := (fvc_sufMin_spec s (fvc_F_phi_mono φ hφ hj)).1 (φ j) le_rfl
      (fvc_F_phi_mono φ hφ hj)
    simp only; rw [← hfl]; omega
  have hstep : ∀ j, 1 ≤ j → φ j = φ (j - 1) ∨ φ j = φ (j - 1) + 1 := by
    intro j hj
    have := hφ (j - 1); rwa [show j - 1 + 1 = j by omega] at this
  apply Finset.sum_nbij φ
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    obtain ⟨⟨h1, hjn⟩, hk⟩ := hj
    rcases hstep j h1 with e | e
    · exact absurd (hk_flat j h1 hjn e) (not_le.2 hk)
    · refine ⟨⟨by omega, fvc_F_phi_mono φ hφ hjn⟩, ?_⟩
      rw [← hk_up j h1 hjn e]; exact hk
  · intro j hj j' hj' he
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hj hj'
    have up : ∀ j, 1 ≤ j → j ≤ n → 0 < fvc_k (fun r => s (φ r)) n j →
        φ j = φ (j - 1) + 1 := by
      intro j h1 hjn hk
      rcases hstep j h1 with e | e
      · exact absurd (hk_flat j h1 hjn e) (not_le.2 hk)
      · exact e
    have u1 := up j hj.1.1 hj.1.2 hj.2
    have u2 := up j' hj'.1.1 hj'.1.2 hj'.2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := fvc_F_phi_mono φ hφ (show j ≤ j' - 1 by omega); omega
    · have := fvc_F_phi_mono φ hφ (show j' ≤ j - 1 by omega); omega
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at hi
    obtain ⟨⟨h1, hin⟩, hk⟩ := hi
    have hex : ∃ j, i ≤ φ j := ⟨n, hin⟩
    set j := Nat.find hex with hjdef
    have hjs : i ≤ φ j := Nat.find_spec hex
    have hjn : j ≤ n := Nat.find_min' hex hin
    have hj1 : 1 ≤ j := by
      by_contra h; rw [show j = 0 by omega, h0] at hjs; omega
    have hprev : ¬ i ≤ φ (j - 1) := Nat.find_min hex (show j - 1 < j by omega)
    have he : φ j = i := by rcases hstep j hj1 with e | e <;> omega
    refine ⟨j, ?_, he⟩
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    refine ⟨⟨hj1, hjn⟩, ?_⟩
    rw [hk_up j hj1 hjn (by rcases hstep j hj1 with e | e <;> omega), he]; exact hk
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨h1, hjn⟩, hk⟩ := hj
    rcases hstep j h1 with e | e
    · exact absurd (hk_flat j h1 hjn e) (not_le.2 hk)
    · rw [hk_up j h1 hjn e]
      simp only
      rw [show φ (j - 1) = φ j - 1 by omega]

end TimeChange

/-- `B(s_0,…,s_n)` only depends on `s_0,…,s_n`. -/
lemma fvc_F_walkB_local' (s s' : ℕ → ℤ) (n : ℕ) (hS : ∀ i ≤ n, s i = s' i) :
    fvc_walkB s n = fvc_walkB s' n := by
  have hsm : ∀ j m, j + m ≤ n → fvc_sm s j m = fvc_sm s' j m := by
    intro j m
    induction m generalizing j with
    | zero => intro h; simp only [fvc_sm]; exact hS j (by omega)
    | succ m ih =>
      intro h; simp only [fvc_sm]; rw [hS j (by omega), ih (j + 1) (by omega)]
  unfold fvc_walkB
  have hk : ∀ j ∈ Finset.Icc 1 n, fvc_k s n j = fvc_k s' n j := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    unfold fvc_k fvc_sufMin
    rw [hsm j (n - j) (by omega), hS (j - 1) (by omega)]
  rw [Finset.filter_congr (fun j hj => by rw [hk j hj])]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  rw [hk j (Finset.mem_Icc.2 hj.1), hS j hj.1.2, hS (j - 1) (by omega)]

end FV
