import GMSFK2.TimeReg

/-!
# Section 3.1 ("Setup"): Lemmas `prop-J^H-D-equiv`, `prop-J^H-D-law`, `prop-J^H-D-formulas`

## Objects (Definition `def-frk` and the text after it)

* `frkh x`, `frkc x`: `𝔥(x) = N_H(R(x))`, `𝔠(x) = N_C(R(x))` for a finite word `x : List Sym`.
* `Itime X : ℕ∞`: `I = inf {i ≥ 1 : X(1, i) contains an order}` (eqn `eqn-I-def`), `⊤` if there is
  no such `i`. `lt_Itime_iff`: `k < I` iff `X(1, k)` has no orders.
* `HSurv X i n`: "`X_{i+1}` is a hamburger which is not consumed before time `n`". We use the
  standard reduced-word characterization: `X_{i+1} = H` and the reduced word `X(i+2, n)` has no
  hamburger orders and no flexible orders (the burger `X_{i+1}` is consumed in `[i+2, n]` iff the
  first unmatched `h`/`F` of `X_{i+2} … X_n` exists, because an order eats the most recent burger
  it can).
* `KH X n m`: `K_{n,m}^H`, the largest `i ∈ [1, n−1]` with `N_H(X(1, i)) = m` and `HSurv X i n`,
  else `0` (`Nat.findGreatest`, whose junk value is exactly the paper's `0`).
  `QH X n m = N_C(X(1, K_{n,m}^H))`.
* `NHb X n j = N_H(X(n−j, n))`; `JHn X n r` is `J_{n,r}^H`, the least `j ≥ 0` with
  `N_H(X(n−j, n)) = r` (junk `0` when there is none; every statement carries the existence
  hypothesis `∃ j, NHb X n j = r` explicitly); `LHn X n r = d^*(X(n − J_{n,r}^H, n))`.
* `Cyl x = {X_1 … X_{|x|} = x}`, `AK n m x = {X_1 … X_{K_{n,m}^H} = x}`
  `= {K_{n,m}^H = |x|} ∩ Cyl x`, and `Rn n x` is the event `R_n(x)` of `eqn-J^H-hit-event`.

## Main results

* `DEquiv` (Lemma `prop-J^H-D-equiv`): for `1 ≤ m < h`, `E_n^{h,c}` is *equal* (as a set) to the
  event `{0 < K < I, J_{n,h−m}^H = n−1−K, L_{n,h−m}^H = c − Q, N_c(X(n−J, n)) ≤ Q}`.
* `DLaw_marginal`, `mu_EJLn` (first half of Lemma `prop-J^H-D-law`): the whole sequence
  `(J_{n,r}^H + 1, L_{n,r}^H)_{r ≥ 1}` has the law of `(J_r^H, L_r^H)_{r ≥ 1}`. This is an
  equality of the probabilities of *all* (not only measurable) sets of sequences, so it needs
  no measurability of the process. Pairs are `Option`-valued (`none` = the time does not exist).
* `DLaw_cond`, `DLaw_cond'` (second half): for every event `B` of `X_{|x|+1} … X_n`,
  `P(X_1…X_K = x, B) · P(R_n(x)) = P(X_1…X_K = x) · P(R_n(x), B)`, and, when
  `P(X_1…X_K = x) > 0`, `P(B | X_1…X_K = x) = P(B | R_n(x))`.
* `DFormula1`, `DFormula2` (Lemma `prop-J^H-D-formulas`): the two ratio identities, with
  Mathlib's conditional measure `μ[·|·]` and `ℝ≥0∞`-division.

## Deviations from the paper

* **Off-by-one in `prop-J^H-D-law`.** The paper defines `J_{n,r}^H` via `X(n−j, n)`, a word of
  `j + 1` symbols, while `J_r^H` uses `X(−j, −1)`, `j` symbols. Translation invariance therefore
  gives `J_{n,r}^H + 1 =_d J_r^H`, not `J_{n,r}^H =_d J_r^H`. We keep the paper's `X(n−j, n)`
  convention (it is the one used in `prop-J^H-D-equiv` and `prop-J^H-D-formulas`, where
  `J_{n,h−m}^H = n−1−K` needs `j = 0` when `K = n−1`, so `j` ranges over `{0, 1, …}`) and state
  the law identity with the `+1` (`DLaw_marginal`, `mu_EJLn`).
* Conditioning on a realization `x` is conditioning on the event `AK n m x`. In
  `DFormula1/2` and `DLaw_cond'` we assume `P(AK n m x) ≠ 0` ("`x` is a realization"; with
  probability-zero realizations the conditional probabilities are not defined). "`0 < K < I`
  on the realization" is the hypotheses `0 < |x|` and `R(x)` has no orders.
* `DLaw_cond` holds without the hypothesis `K < I` (only `0 < |x|` is needed), and with no
  positivity hypothesis in its product form.
* In `DFormula2` the paper's `N_c(X(|x|+1, n))` is `cO (window X (|x|+1) n) .C`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### Concatenation of reduced words -/

/-- The reduced word of `uv` from `r = R(u)` and `t = R(v)`: the orders of `t` act on the burgers
of `r` (in order), then the burgers of `t` are put on top. -/
def concatR (r t : Reduced) : Reduced :=
  ⟨(t.orders.foldl Reduced.fill r).orders, (t.orders.foldl Reduced.fill r).burgers ++ t.burgers⟩

lemma fill_concatR (r t : Reduced) (o : Demand) :
    (concatR r t).fill o = concatR r (t.fill o) := by
  rcases ht : extractLast o.fills t.burgers with _ | ⟨y, t'⟩
  · have e1 : t.fill o = ⟨t.orders ++ [o], t.burgers⟩ := by simp only [Reduced.fill, ht]
    rw [e1]
    unfold concatR
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize t.orders.foldl Reduced.fill r = r'
    unfold Reduced.fill
    rw [Sheffield.Proved.extractLast_append_none _ _ _ ht]
    rcases extractLast o.fills r'.burgers with _ | ⟨y, s⟩ <;> rfl
  · have e1 : t.fill o = ⟨t.orders, t'⟩ := by simp only [Reduced.fill, ht]
    rw [e1]
    unfold concatR
    unfold Reduced.fill
    rw [Sheffield.Proved.extractLast_append_some _ _ _ _ _ ht]

lemma step_concatR (r t : Reduced) (x : Sym) :
    Reduced.step (concatR r t) x = concatR r (Reduced.step t x) := by
  cases x with
  | burger b => simp [Reduced.step, concatR]
  | order b => exact fill_concatR r t _
  | flex => exact fill_concatR r t _

lemma foldl_concatR (r t : Reduced) (v : List Sym) :
    v.foldl Reduced.step (concatR r t) = concatR r (v.foldl Reduced.step t) := by
  induction v generalizing t with
  | nil => rfl
  | cons x v ih => simp only [List.foldl_cons]; rw [step_concatR, ih]

lemma concatR_empty (r : Reduced) : concatR r Reduced.empty = r := by
  simp [concatR, Reduced.empty]

lemma reduce_append_concatR (u v : List Sym) :
    reduce (u ++ v) = concatR (reduce u) (reduce v) := by
  have h := foldl_concatR (reduce u) Reduced.empty v
  rw [concatR_empty] at h
  unfold reduce at h ⊢
  rw [List.foldl_append, h]

lemma window_concatR (X : Seq) {a c t : ℤ} (h1 : a ≤ c + 1) (h2 : c ≤ t) :
    window X a t = concatR (window X a c) (window X (c + 1) t) := by
  rw [FS.window_split X h1 h2, reduce_append_concatR]; rfl

/-- A run of `c`-orders acting on a reduced word. -/
lemma foldl_fill_C (l : List Demand) (hl : ∀ o ∈ l, o = .ord .C) : ∀ r : Reduced,
    cB (l.foldl Reduced.fill r) .H = cB r .H ∧
    cB (l.foldl Reduced.fill r) .C = cB r .C - l.length ∧
    cO (l.foldl Reduced.fill r) .C = cO r .C + (l.length - cB r .C) ∧
    cO (l.foldl Reduced.fill r) .H = cO r .H ∧ cF (l.foldl Reduced.fill r) = cF r := by
  induction l with
  | nil => intro r; simp
  | cons o l ih =>
    intro r
    have ho : o = .ord .C := hl o (by simp)
    subst ho
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (fun o h => hl o (by simp [h])) (r.fill (.ord .C))
    simp only [List.foldl_cons, List.length_cons]
    rw [h1, h2, h3, h4, h5]
    rcases XA.fill_cases r (.ord .C) with ⟨y, hy, hord, hcnt⟩ | ⟨hcb, hord, hbur⟩
    · have hyC : y = .C := (fills_ord .C y).1 hy
      subst hyC
      have eH := hcnt .H
      have eC := hcnt .C
      simp at eH eC
      have oC : cO (r.fill (.ord .C)) .C = cO r .C := by simp only [cO, hord]
      have oH : cO (r.fill (.ord .C)) .H = cO r .H := by simp only [cO, hord]
      have oF : cF (r.fill (.ord .C)) = cF r := by simp only [cF, hord]
      refine ⟨by omega, by omega, by omega, oH, oF⟩
    · have h0 : cB r .C = 0 := hcb .C (by simp [Demand.fills])
      have bH : cB (r.fill (.ord .C)) .H = cB r .H := by simp only [cB, hbur]
      have bC : cB (r.fill (.ord .C)) .C = cB r .C := by simp only [cB, hbur]
      have oC : cO (r.fill (.ord .C)) .C = cO r .C + 1 := by simp [cO, hord]
      have oH : cO (r.fill (.ord .C)) .H = cO r .H := by simp [cO, hord]
      have oF : cF (r.fill (.ord .C)) = cF r := by simp [cF, hord]
      refine ⟨bH, by omega, by omega, oH, oF⟩

lemma all_C_of_clean {t : Reduced} (hH : cO t .H = 0) (hF : cF t = 0) :
    ∀ o ∈ t.orders, o = .ord .C := by
  intro o ho
  match o, ho with
  | .ord .C, _ => rfl
  | .ord .H, ho => exact absurd ho (List.count_eq_zero.1 hH)
  | .flex, ho => exact absurd ho (List.count_eq_zero.1 hF)

/-- Counts in `R(uv)` when `R(v)` has no `h`- and no `F`-orders. -/
lemma concat_counts (r t : Reduced) (hH : cO t .H = 0) (hF : cF t = 0) :
    cB (concatR r t) .H = cB r .H + cB t .H ∧
    cB (concatR r t) .C = (cB r .C - cO t .C) + cB t .C ∧
    cO (concatR r t) .C = cO r .C + (cO t .C - cB r .C) ∧
    cO (concatR r t) .H = cO r .H ∧ cF (concatR r t) = cF r := by
  have hall := all_C_of_clean hH hF
  have hlen : t.orders.length = cO t .C := by
    unfold cO; exact (List.count_eq_length.2 (fun o ho => (hall o ho).symm)).symm
  obtain ⟨h1, h2, h3, h4, h5⟩ := foldl_fill_C t.orders hall r
  have eB : ∀ b, cB (concatR r t) b = cB (t.orders.foldl Reduced.fill r) b + cB t b := by
    intro b; simp only [cB, concatR, List.count_append]
  have eO : ∀ b, cO (concatR r t) b = cO (t.orders.foldl Reduced.fill r) b := fun b => rfl
  have eF : cF (concatR r t) = cF (t.orders.foldl Reduced.fill r) := rfl
  rw [eB, eB, eO, eO, eF, h1, h2, h3, h4, h5, hlen]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma orders_nil_iff (r : Reduced) : r.orders = [] ↔ cO r .C = 0 ∧ cO r .H = 0 ∧ cF r = 0 := by
  constructor
  · intro h; simp [cO, cF, h]
  · rintro ⟨h1, h2, h3⟩
    apply List.eq_nil_iff_forall_not_mem.2
    intro o ho
    match o, ho with
    | .ord .C, ho => exact List.count_eq_zero.1 h1 ho
    | .ord .H, ho => exact List.count_eq_zero.1 h2 ho
    | .flex, ho => exact List.count_eq_zero.1 h3 ho

/-- Prepending a hamburger to a word with no `h`/`F` orders. -/
lemma surv_window {X : Seq} {a t : ℤ} (hat : a ≤ t) (hX : X a = .burger .H)
    (hO : cO (window X (a + 1) t) .H = 0) (hF : cF (window X (a + 1) t) = 0) :
    window X a t = ⟨(window X (a + 1) t).orders, .H :: (window X (a + 1) t).burgers⟩ := by
  rw [FS.window_cons X hat, hX]
  simp only [Reduced.stepLeft]
  rw [(FS.extractFirst_none_iff_counts _ .H).2 ⟨hO, hF⟩]

lemma clean_mono {X : Seq} {a c t : ℤ} (hac : a ≤ c + 1) (hct : c ≤ t)
    (hO : cO (window X a t) .H = 0) (hF : cF (window X a t) = 0) :
    cO (window X a c) .H = 0 ∧ cF (window X a c) = 0 := by
  have hp := orders_prefix_gen X hac (t - c).toNat
  rw [show c + ((t - c).toNat : ℤ) = t by omega] at hp
  exact ⟨Nat.eq_zero_of_le_zero (le_trans (hp.sublist.count_le _) (le_of_eq hO)),
    Nat.eq_zero_of_le_zero (le_trans (hp.sublist.count_le _) (le_of_eq hF))⟩

/-! ### Definitions -/

/-- `𝔥(x) = N_H(R(x))` (Definition `def-frk`). -/
def frkh (x : List Sym) : ℕ := cB (reduce x) .H

/-- `𝔠(x) = N_C(R(x))` (Definition `def-frk`). -/
def frkc (x : List Sym) : ℕ := cB (reduce x) .C

/-- `I = inf {i ≥ 1 : X(1, i) contains an order}` (`eqn-I-def`), `⊤` if there is none. -/
def Itime (X : Seq) : ℕ∞ :=
  if h : ∃ i : ℕ, 1 ≤ i ∧ (window X 1 i).orders ≠ [] then (Nat.find h : ℕ∞) else ⊤

/-- `X_{i+1}` is a hamburger which is not consumed before time `n`. -/
def HSurv (X : Seq) (i n : ℕ) : Prop :=
  X ((i : ℤ) + 1) = .burger .H ∧ cO (window X ((i : ℤ) + 2) n) .H = 0 ∧
    cF (window X ((i : ℤ) + 2) n) = 0

/-- The defining property of the candidates for `K_{n,m}^H`. -/
def KPred (X : Seq) (n m i : ℕ) : Prop :=
  1 ≤ i ∧ cB (window X 1 i) .H = m ∧ HSurv X i n

/-- `K_{n,m}^H`: the largest `i ∈ [1, n−1]` with `N_H(X(1,i)) = m` and `X_{i+1}` a hamburger not
consumed before time `n`; `0` if there is none. -/
def KH (X : Seq) (n m : ℕ) : ℕ := Nat.findGreatest (KPred X n m) (n - 1)

/-- `Q_{n,m}^H = N_C(X(1, K_{n,m}^H))`. -/
def QH (X : Seq) (n m : ℕ) : ℕ := cB (window X 1 (KH X n m)) .C

/-- `N_H(X(n−j, n))`. -/
def NHb (X : Seq) (n j : ℕ) : ℕ := cB (window X ((n : ℤ) - j) n) .H

/-- `J_{n,r}^H`: the least `j ≥ 0` with `N_H(X(n−j, n)) = r` (junk value `0`). -/
def JHn (X : Seq) (n r : ℕ) : ℕ := if h : ∃ j, NHb X n j = r then Nat.find h else 0

/-- `L_{n,r}^H = d^*(X(n − J_{n,r}^H, n))`. -/
def LHn (X : Seq) (n r : ℕ) : ℤ :=
  (cB (window X ((n : ℤ) - JHn X n r) n) .C : ℤ) - cO (window X ((n : ℤ) - JHn X n r) n) .C

/-- `{X_1 … X_{|x|} = x}`. -/
def Cyl (x : List Sym) : Set Seq := {X | ∀ (i : ℕ) (hi : i < x.length), X ((i : ℤ) + 1) = x[i]}

/-- `{X_1 … X_{K_{n,m}^H} = x}`. -/
def AK (n m : ℕ) (x : List Sym) : Set Seq := {X | KH X n m = x.length ∧ X ∈ Cyl x}

/-- `R_n(x) = {n − 1 − |x| = J_{n,r}^H for some r ∈ ℕ}` (`eqn-J^H-hit-event`). -/
def Rn (n : ℕ) (x : List Sym) : Set Seq :=
  {X | ∃ r, 1 ≤ r ∧ (∃ j, NHb X n j = r) ∧ JHn X n r = n - 1 - x.length}

/-! ### `I` -/

lemma noOrd_mono (X : Seq) {i k : ℕ} (hik : i ≤ k) (h : (window X 1 k).orders = []) :
    (window X 1 i).orders = [] := by
  have hp := orders_prefix_gen X (a := 1) (c := i) (by omega) (k - i)
  rw [show (i : ℤ) + ((k - i : ℕ) : ℤ) = k by omega, h] at hp
  exact List.eq_nil_of_prefix_nil hp

lemma lt_Itime_iff (X : Seq) (k : ℕ) : (k : ℕ∞) < Itime X ↔ (window X 1 k).orders = [] := by
  have h0 : (window X 1 ((0 : ℕ) : ℤ)).orders = [] := by
    rw [window_empty X (by norm_num)]; rfl
  unfold Itime
  split_ifs with h
  · rw [Nat.cast_lt]
    constructor
    · intro hk
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; exact h0
      · by_contra hne
        exact absurd (Nat.find_min' h ⟨hk0, hne⟩) (by omega)
    · intro hk
      by_contra hle
      push Not at hle
      exact (Nat.find_spec h).2 (noOrd_mono X hle hk)
  · simp only [ENat.natCast_lt_top, true_iff]
    push Not at h
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; exact h0
    · exact h k hk0

/-! ### `K_{n,m}^H` -/

/-- Splitting `X(1, t)` at a surviving hamburger `X_{i+1}`. -/
lemma split_surv {X : Seq} {i t n : ℕ} (hit : i < t) (hS : HSurv X i n) (htn : t ≤ n) :
    window X 1 t = concatR (window X 1 i) (window X ((i : ℤ) + 1) t) ∧
      cO (window X ((i : ℤ) + 1) t) .H = 0 ∧ cF (window X ((i : ℤ) + 1) t) = 0 ∧
      cB (window X ((i : ℤ) + 1) t) .H = cB (window X ((i : ℤ) + 2) t) .H + 1 := by
  obtain ⟨hX, hO, hF⟩ := hS
  obtain ⟨hO', hF'⟩ := clean_mono (X := X) (a := (i : ℤ) + 2) (c := t) (t := n) (by omega)
    (by omega) hO hF
  have hw := surv_window (X := X) (a := (i : ℤ) + 1) (t := t) (by omega) hX
    (by rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]; exact hO')
    (by rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]; exact hF')
  rw [show (i : ℤ) + 1 + 1 = i + 2 by ring] at hw
  refine ⟨window_concatR X (by omega) (by omega), ?_, ?_, ?_⟩
  · rw [hw]; exact hO'
  · rw [hw]; exact hF'
  · rw [hw]; simp [cB]

lemma KPred_unique {X : Seq} {n m i i' : ℕ} (h : KPred X n m i) (h' : KPred X n m i')
    (hi' : i' ≤ n) : ¬ i < i' := by
  intro hlt
  obtain ⟨-, hNH, hS⟩ := h
  obtain ⟨-, hNH', -⟩ := h'
  obtain ⟨hw, hO, hF, hBH⟩ := split_surv hlt hS hi'
  have := (concat_counts (window X 1 i) _ hO hF).1
  rw [← hw] at this
  omega

lemma KH_eq_iff {X : Seq} {n m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n - 1) :
    KH X n m = k ↔ KPred X n m k := by
  unfold KH
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨-, h, -⟩; exact h (by omega)
  · intro h
    exact ⟨hk, fun _ => h, fun i hki hin hi => KPred_unique h hi (by omega) hki⟩

lemma KH_spec {X : Seq} {n m : ℕ} (h : 0 < KH X n m) :
    KPred X n m (KH X n m) ∧ KH X n m ≤ n - 1 := by
  obtain ⟨h1, h2, -⟩ := Nat.findGreatest_eq_iff.1 (rfl : KH X n m = KH X n m)
  exact ⟨h2 (by omega), h1⟩

/-! ### `J_{n,r}^H` versus `J_r^H` of the shifted word -/

lemma NHb_eq (X : Seq) (n j : ℕ) :
    NHb X n j = NH (shiftBy ((n : ℤ) + 1) X) (j + 1) := by
  unfold NHb NH
  rw [window_shiftBy]
  congr 2 <;> push_cast <;> ring

lemma JHn_spec {X : Seq} {n r : ℕ} (hex : ∃ j, NHb X n j = r) :
    NHb X n (JHn X n r) = r ∧ ∀ j < JHn X n r, NHb X n j ≠ r := by
  have e : JHn X n r = Nat.find hex := dite_eq_left hex
  rw [e]
  exact ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

lemma JHn_eq_iff (X : Seq) (n r J : ℕ) :
    ((∃ j, NHb X n j = r) ∧ JHn X n r = J) ↔ (NHb X n J = r ∧ ∀ j < J, NHb X n j ≠ r) := by
  constructor
  · rintro ⟨hex, rfl⟩; exact JHn_spec hex
  · rintro ⟨h1, h2⟩
    have hex : ∃ j, NHb X n j = r := ⟨J, h1⟩
    refine ⟨hex, ?_⟩
    rw [JHn, dite_eq_left hex, Nat.find_eq_iff]
    exact ⟨h1, fun j hj => h2 j hj⟩

lemma JHn_JH {X : Seq} {n r : ℕ} (hex : ∃ j, NHb X n j = r) :
    JH (shiftBy ((n : ℤ) + 1) X) r = JHn X n r + 1 := by
  obtain ⟨h1, h2⟩ := JHn_spec hex
  refine (JH_eq_iff _ r _).2 (Or.inr ⟨by omega, by rw [← NHb_eq]; exact h1, fun j hj1 hj2 => ?_⟩)
  rw [show j = (j - 1) + 1 by omega, ← NHb_eq]
  exact h2 _ (by omega)

lemma ex_iff (X : Seq) (n r : ℕ) :
    (∃ j, NHb X n j = r) ↔ 1 ≤ JH (shiftBy ((n : ℤ) + 1) X) r := by
  constructor
  · intro hex; rw [JHn_JH hex]; omega
  · intro h
    by_cases hex : ∃ j, 1 ≤ j ∧ NH (shiftBy ((n : ℤ) + 1) X) j = r
    · obtain ⟨j, hj, hjr⟩ := hex
      exact ⟨j - 1, by rw [NHb_eq, show j - 1 + 1 = j by omega]; exact hjr⟩
    · exfalso
      have : JH (shiftBy ((n : ℤ) + 1) X) r = 0 := by unfold JH; rw [dite_eq_right hex]
      omega

lemma LHn_LH {X : Seq} {n r : ℕ} (hex : ∃ j, NHb X n j = r) :
    LHn X n r = LH (shiftBy ((n : ℤ) + 1) X) r := by
  unfold LHn LH
  rw [JHn_JH hex, window_shiftBy,
    show -(((JHn X n r + 1 : ℕ) : ℤ)) + ((n : ℤ) + 1) = (n : ℤ) - JHn X n r by push_cast; ring,
    show (-1 : ℤ) + ((n : ℤ) + 1) = n by ring]

/-- `R_n`: `n − 1 − k` is a `J_{n,·}^H`-time iff `X_{k+1}` is a hamburger not consumed before
time `n`. -/
lemma R_iff (X : Seq) {n k : ℕ} (hk : k < n) :
    (∃ r, 1 ≤ r ∧ (∃ j, NHb X n j = r) ∧ JHn X n r = n - 1 - k) ↔ HSurv X k n := by
  have key : (∃ r, 1 ≤ r ∧ (∃ j, NHb X n j = r) ∧ JHn X n r = n - 1 - k) ↔
      ∃ r, 1 ≤ r ∧ JH (shiftBy ((n : ℤ) + 1) X) r = n - k := by
    constructor
    · rintro ⟨r, hr, hex, hJ⟩; exact ⟨r, hr, by rw [JHn_JH hex]; omega⟩
    · rintro ⟨r, hr, hJ⟩
      have hex := (ex_iff X n r).2 (by omega)
      refine ⟨r, hr, hex, ?_⟩
      have := JHn_JH hex
      omega
  rw [key, JT_iff _ (by omega : 1 ≤ n - k), window_shiftBy]
  unfold HSurv
  simp only [shiftBy]
  rw [show -(((n - k : ℕ) : ℤ)) + ((n : ℤ) + 1) = (k : ℤ) + 1 by omega,
    show -(((n - k : ℕ) : ℤ)) + 1 + ((n : ℤ) + 1) = (k : ℤ) + 2 by omega,
    show (-1 : ℤ) + ((n : ℤ) + 1) = n by ring]

/-! ### Lemma `prop-J^H-D-equiv` -/

/-- **Lemma `prop-J^H-D-equiv`.** For `m ∈ [1, h−1]`, `E_n^{h,c}` is the event
`0 < K_{n,m}^H < I`, `J_{n,h−m}^H = n − 1 − K_{n,m}^H`, `L_{n,h−m}^H = c − Q_{n,m}^H` and
`N_c(X(n − J_{n,h−m}^H, n)) ≤ Q_{n,m}^H`. -/
theorem DEquiv {n h c m : ℕ} (hm : 1 ≤ m) (hmh : m < h) :
    LocalEvent n h c = {X | 0 < KH X n m ∧ (KH X n m : ℕ∞) < Itime X ∧
      ((∃ j, NHb X n j = h - m) ∧ JHn X n (h - m) = n - 1 - KH X n m) ∧
      LHn X n (h - m) = (c : ℤ) - QH X n m ∧
      cO (window X ((n : ℤ) - JHn X n (h - m)) n) .C ≤ QH X n m} := by
  ext X
  simp only [LocalEvent, Set.mem_ofPred_eq]
  unfold QH
  constructor
  · rintro ⟨hord, hH, hC⟩
    have hn : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      rw [window_empty X (by norm_num)] at hH
      simp [cB, Reduced.empty] at hH
      omega
    obtain ⟨j0, hj0n, hj0⟩ : ∃ j ≤ n - 1, NHb X n j = h - m := by
      have hf : ∀ k, |((NH (shiftBy ((n : ℤ) + 1) X) (k + 1) : ℕ) : ℤ) -
          (NH (shiftBy ((n : ℤ) + 1) X) k : ℤ)| ≤ 1 := fun k => by
        rw [NH_succ]; split_ifs <;> simp
      have hNn : NH (shiftBy ((n : ℤ) + 1) X) n = h := by
        rw [← hH]; unfold NH; rw [window_shiftBy]; congr 2 <;> ring
      obtain ⟨i, hin, hi⟩ := exists_eq_of_unit_steps
        (fun k => (NH (shiftBy ((n : ℤ) + 1) X) k : ℤ)) hf (m := ((h - m : ℕ) : ℤ)) n
        (by simp [NH_zero]) (by simp only [hNn]; omega)
      have hi' : NH (shiftBy ((n : ℤ) + 1) X) i = h - m := by exact_mod_cast hi
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · rw [h0, NH_zero] at hi'; omega
        · exact h0
      exact ⟨i - 1, by omega, by rw [NHb_eq, show i - 1 + 1 = i by omega]; exact hi'⟩
    have hex : ∃ j, NHb X n j = h - m := ⟨j0, hj0⟩
    obtain ⟨hJ1, hJ2⟩ := JHn_spec hex
    have hJn : JHn X n (h - m) ≤ n - 1 := by
      by_contra hc
      exact hJ2 j0 (by omega) hj0
    have hin : n - 1 - JHn X n (h - m) < n := by omega
    have hS : HSurv X (n - 1 - JHn X n (h - m)) n :=
      (R_iff X hin).1 ⟨h - m, by omega, hex, by omega⟩
    obtain ⟨hw, hO, hF, -⟩ := split_surv hin hS le_rfl
    have hwJ : window X ((n : ℤ) - JHn X n (h - m)) n =
        window X (((n - 1 - JHn X n (h - m) : ℕ) : ℤ) + 1) n := by congr 1; omega
    have hB : cB (window X (((n - 1 - JHn X n (h - m) : ℕ) : ℤ) + 1) n) .H = h - m := by
      rw [← hwJ]; exact hJ1
    obtain ⟨c1, c2, c3, c4, c5⟩ := concat_counts _ _ hO hF
    rw [← hw] at c1 c2 c3 c4 c5
    have hA : cB (window X 1 (n - 1 - JHn X n (h - m) : ℕ)) .H = m := by omega
    have hi1 : 1 ≤ n - 1 - JHn X n (h - m) := by
      rcases Nat.eq_zero_or_pos (n - 1 - JHn X n (h - m)) with h0 | h0
      · rw [h0, window_empty X (by norm_num)] at hA
        simp [cB, Reduced.empty] at hA; omega
      · exact h0
    have hK : KH X n m = n - 1 - JHn X n (h - m) :=
      (KH_eq_iff hi1 (by omega)).2 ⟨hi1, hA, hS⟩
    have hordA := noOrd_mono X (show n - 1 - JHn X n (h - m) ≤ n by omega) hord
    obtain ⟨o1, o2, o3⟩ := (orders_nil_iff _).1 hord
    rw [hK]
    refine ⟨by omega, (lt_Itime_iff X _).2 hordA, ⟨hex, by omega⟩, ?_, ?_⟩
    · unfold LHn; rw [hwJ]; omega
    · rw [hwJ]; omega
  · rintro ⟨hK0, hKI, ⟨hex, hJ⟩, hL, hle⟩
    obtain ⟨⟨hk1, hA, hS⟩, hkn⟩ := KH_spec hK0
    have hkn' : KH X n m < n := by omega
    have hordA := (lt_Itime_iff X _).1 hKI
    obtain ⟨hw, hO, hF, -⟩ := split_surv hkn' hS le_rfl
    obtain ⟨c1, c2, c3, c4, c5⟩ := concat_counts _ _ hO hF
    rw [← hw] at c1 c2 c3 c4 c5
    have hwJ : window X ((n : ℤ) - JHn X n (h - m)) n = window X ((KH X n m : ℤ) + 1) n := by
      rw [hJ]; congr 1; omega
    have hB : cB (window X ((KH X n m : ℤ) + 1) n) .H = h - m := by
      rw [← hwJ]; exact (JHn_spec hex).1
    obtain ⟨a1, a2, a3⟩ := (orders_nil_iff _).1 hordA
    unfold LHn at hL
    rw [hwJ] at hL hle
    refine ⟨(orders_nil_iff _).2 ⟨by omega, by omega, by omega⟩, by omega, by omega⟩

/-! ### Lemma `prop-J^H-D-law` -/

/-- The pair `(J_{n,r}^H + 1, L_{n,r}^H)`, `none` if `J_{n,r}^H` does not exist (or `r = 0`). -/
def pairN (n : ℕ) (X : Seq) (r : ℕ) : Option (ℕ × ℤ) :=
  if 1 ≤ r ∧ ∃ j, NHb X n j = r then some (JHn X n r + 1, LHn X n r) else none

/-- The pair `(J_r^H, L_r^H)`, `none` if `J_r^H` does not exist (or `r = 0`). -/
def pair0 (X : Seq) (r : ℕ) : Option (ℕ × ℤ) :=
  if 1 ≤ r ∧ 1 ≤ JH X r then some (JH X r, LH X r) else none

lemma pairN_eq (n : ℕ) (X : Seq) : pairN n X = pair0 (shiftBy ((n : ℤ) + 1) X) := by
  funext r
  unfold pairN pair0
  have hc : (1 ≤ r ∧ ∃ j, NHb X n j = r) ↔ (1 ≤ r ∧ 1 ≤ JH (shiftBy ((n : ℤ) + 1) X) r) :=
    and_congr_right' (ex_iff X n r)
  by_cases h : 1 ≤ r ∧ ∃ j, NHb X n j = r
  · rw [ite_eq_left h, ite_eq_left (hc.1 h), JHn_JH h.2, LHn_LH h.2]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.2 h'))]

/-- The shift as a measurable equivalence. -/
def shiftEquiv (s : ℤ) : Seq ≃ᵐ Seq where
  toFun := shiftBy s
  invFun := shiftBy (-s)
  left_inv X := by funext i; simp [shiftBy]
  right_inv X := by funext i; simp [shiftBy]
  measurable_toFun := measurable_pi_iff.2 fun i => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun i => measurable_pi_apply _

/-- **Lemma `prop-J^H-D-law`, first statement.** The sequence `(J_{n,r}^H + 1, L_{n,r}^H)_{r ≥ 1}`
has the same law as `(J_r^H, L_r^H)_{r ≥ 1}` (equality of the probabilities of all sets of
sequences). The `+1` corrects the paper's off-by-one (see the module docstring). -/
theorem DLaw_marginal (p : unitInterval) (n : ℕ) (S : Set (ℕ → Option (ℕ × ℤ))) :
    mu p {X | pairN n X ∈ S} = mu p {X | pair0 X ∈ S} := by
  have hmp : MeasurePreserving (shiftEquiv ((n : ℤ) + 1)) (mu p) (mu p) :=
    Sheffield.Proved.VC.mp_shiftBy p _
  have e : {X | pairN n X ∈ S} = (shiftEquiv ((n : ℤ) + 1)) ⁻¹' {X | pair0 X ∈ S} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, pairN_eq]
    rfl
  rw [e, hmp.measure_preimage_equiv]

/-- `{J_{n,r}^H = j, L_{n,r}^H = l}`. -/
def EJLn (n r j : ℕ) (l : ℤ) : Set Seq :=
  {X | (∃ j', NHb X n j' = r) ∧ JHn X n r = j ∧ LHn X n r = l}

/-- One-pair form: `P(J_{n,r}^H = j, L_{n,r}^H = l) = P(J_r^H = j + 1, L_r^H = l)`. -/
theorem mu_EJLn (p : unitInterval) (n r j : ℕ) (l : ℤ) :
    mu p (EJLn n r j l) = qJL p r (j + 1) l := by
  have e : EJLn n r j l = shiftBy ((n : ℤ) + 1) ⁻¹' EJL r (j + 1) l := by
    ext X
    simp only [EJLn, EJL, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hex, hJ, hL⟩
      rw [JHn_JH hex, ← LHn_LH hex]
      exact ⟨by omega, by omega, hL⟩
    · rintro ⟨h1, h2, h3⟩
      have hex := (ex_iff X n r).2 h1
      refine ⟨hex, ?_, by rw [LHn_LH hex]; exact h3⟩
      rw [JHn_JH hex] at h2
      omega
  rw [e]
  exact (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage
    (depOn_EJL r (j + 1) l).measurableSet.nullMeasurableSet

lemma depOn_Cyl (x : List Sym) : DepOn (Finset.Icc 1 (x.length : ℤ)) (Cyl x) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc 1 (x.length : ℤ), X i = X' i) →
      X ∈ Cyl x → X' ∈ Cyl x := by
    intro X X' h hX i hi
    rw [← h _ (by simp only [Finset.mem_Icc]; omega)]
    exact hX i hi
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma window_Cyl {X : Seq} {x : List Sym} (h : X ∈ Cyl x) :
    window X 1 x.length = reduce x := by
  unfold window
  congr 1
  rw [Sheffield.Proved.segment_eq_range]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [show (1 : ℤ) + i = i + 1 by ring]
    exact h i h2

lemma depOn_HSurv {n k : ℕ} (hk : k < n) :
    DepOn (Finset.Icc ((k : ℤ) + 1) n) {X | HSurv X k n} := by
  intro X X' h
  have hw : window X ((k : ℤ) + 2) n = window X' ((k : ℤ) + 2) n :=
    window_congr_Icc (fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega))
  have hx : X ((k : ℤ) + 1) = X' ((k : ℤ) + 1) := h _ (by simp only [Finset.mem_Icc]; omega)
  show HSurv X k n ↔ HSurv X' k n
  unfold HSurv
  rw [hw, hx]

lemma depOn_Rn {n : ℕ} {x : List Sym} (hk : x.length < n) :
    DepOn (Finset.Icc ((x.length : ℤ) + 1) n) (Rn n x) := by
  intro X X' h
  show (∃ r, _) ↔ (∃ r, _)
  rw [R_iff X hk, R_iff X' hk]
  exact depOn_HSurv hk X X' h

lemma disj_cyl (k n : ℕ) :
    Disjoint (Finset.Icc 1 (k : ℤ)) (Finset.Icc ((k : ℤ) + 1) n) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [Finset.mem_Icc] at h1 h2; omega

lemma AK_eq {n m : ℕ} {x : List Sym} (hx0 : 0 < x.length) (hxn : x.length < n)
    (hm : frkh x = m) : AK n m x = Cyl x ∩ Rn n x := by
  ext X
  simp only [AK, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hK, hC⟩
    exact ⟨hC, (R_iff X hxn).2 ((KH_eq_iff hx0 (by omega)).1 hK).2.2⟩
  · rintro ⟨hC, hR⟩
    refine ⟨(KH_eq_iff hx0 (by omega)).2 ⟨hx0, ?_, (R_iff X hxn).1 hR⟩, hC⟩
    rw [window_Cyl hC]; exact hm

lemma AK_cases {n m : ℕ} {x : List Sym} {X : Seq} (hX : X ∈ AK n m x) (hx0 : 0 < x.length) :
    frkh x = m ∧ x.length < n := by
  obtain ⟨hK, hC⟩ := hX
  obtain ⟨⟨-, hA, -⟩, hkn⟩ := KH_spec (show 0 < KH X n m by omega)
  rw [hK, window_Cyl hC] at hA
  exact ⟨hA, by omega⟩

lemma AK_good {p : unitInterval} {n m : ℕ} {x : List Sym} (hx0 : 0 < x.length)
    (hpos : mu p (AK n m x) ≠ 0) : frkh x = m ∧ x.length < n := by
  obtain ⟨X, hX⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos
  exact AK_cases hX hx0

/-- **Lemma `prop-J^H-D-law`, second statement (product form).** For every event `B` of
`X_{|x|+1} … X_n`: `P(X_1…X_K = x, B) · P(R_n(x)) = P(X_1…X_K = x) · P(R_n(x), B)`. -/
theorem DLaw_cond (p : unitInterval) (n m : ℕ) (x : List Sym) (hx0 : 0 < x.length)
    (B : Set Seq) (hB : DepOn (Finset.Icc ((x.length : ℤ) + 1) n) B) :
    mu p (AK n m x ∩ B) * mu p (Rn n x) = mu p (AK n m x) * mu p (Rn n x ∩ B) := by
  by_cases hc : frkh x = m ∧ x.length < n
  · rw [AK_eq hx0 hc.2 hc.1, Set.inter_assoc,
      indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_inter' (depOn_Rn hc.2) hB),
      indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_Rn hc.2)]
    ring
  · have : AK n m x = ∅ := by
      ext X
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hX => hc (AK_cases hX hx0)
    simp [this]

lemma inv_mul_mul_cancel' {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    (a * b)⁻¹ * (a * c) = b⁻¹ * c := by
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  calc a⁻¹ * b⁻¹ * (a * c) = (a⁻¹ * a) * (b⁻¹ * c) := by ring
    _ = b⁻¹ * c := by rw [ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- **Lemma `prop-J^H-D-law`, second statement (conditional form).** If `x` is a realization of
`X_1 … X_{K_{n,m}^H}` with positive probability and `|x| > 0`, then the conditional law of
`X_{|x|+1} … X_n` given `{X_1 … X_K = x}` equals its conditional law given `R_n(x)`. -/
theorem DLaw_cond' (p : unitInterval) (n m : ℕ) (x : List Sym) (hx0 : 0 < x.length)
    (hpos : mu p (AK n m x) ≠ 0)
    (B : Set Seq) (hB : DepOn (Finset.Icc ((x.length : ℤ) + 1) n) B) :
    (mu p)[B | AK n m x] = (mu p)[B | Rn n x] := by
  obtain ⟨hfm, hxn⟩ := AK_good hx0 hpos
  have hAK := AK_eq hx0 hxn hfm
  have hAKm : MeasurableSet (AK n m x) := by
    rw [hAK]; exact (depOn_Cyl x).measurableSet.inter (depOn_Rn hxn).measurableSet
  rw [cond_apply hAKm, cond_apply (depOn_Rn hxn).measurableSet, hAK, Set.inter_assoc,
    indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_inter' (depOn_Rn hxn) hB),
    indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_Rn hxn)]
  have hC0 : mu p (Cyl x) ≠ 0 := by
    intro h0; apply hpos
    rw [hAK, indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_Rn hxn), h0, zero_mul]
  exact inv_mul_mul_cancel' hC0 (measure_ne_top _ _)

/-! ### Lemma `prop-J^H-D-formulas` -/

/-- The numerator event of `eqn-x-h-c-prob`:
`(J_{n,h−m}^H, L_{n,h−m}^H) = (n − |x| − 1, c − 𝔠(x))` and `N_c(X(n − J_{n,h−m}^H, n)) ≤ 𝔠(x)`. -/
def NumEv (n h m c : ℕ) (x : List Sym) : Set Seq :=
  {X | ((∃ j, NHb X n j = h - m) ∧ JHn X n (h - m) = n - x.length - 1) ∧
    LHn X n (h - m) = (c : ℤ) - frkc x ∧
    cO (window X ((n : ℤ) - JHn X n (h - m)) n) .C ≤ frkc x}

lemma mem_NumEv_iff (X : Seq) {n h m c : ℕ} {x : List Sym} (hk : x.length < n) :
    X ∈ NumEv n h m c x ↔
      (NHb X n (n - x.length - 1) = h - m ∧ ∀ j < n - x.length - 1, NHb X n j ≠ h - m) ∧
      (cB (window X ((x.length : ℤ) + 1) n) .C : ℤ) - cO (window X ((x.length : ℤ) + 1) n) .C =
        (c : ℤ) - frkc x ∧
      cO (window X ((x.length : ℤ) + 1) n) .C ≤ frkc x := by
  simp only [NumEv, Set.mem_ofPred_eq]
  rw [← JHn_eq_iff]
  constructor
  · rintro ⟨⟨hex, hJ⟩, hL, hle⟩
    have hw : window X ((n : ℤ) - JHn X n (h - m)) n = window X ((x.length : ℤ) + 1) n := by
      rw [hJ]; congr 1; omega
    unfold LHn at hL; rw [hw] at hL hle
    exact ⟨⟨hex, hJ⟩, hL, hle⟩
  · rintro ⟨⟨hex, hJ⟩, hL, hle⟩
    have hw : window X ((n : ℤ) - JHn X n (h - m)) n = window X ((x.length : ℤ) + 1) n := by
      rw [hJ]; congr 1; omega
    unfold LHn; rw [hw]
    exact ⟨⟨hex, hJ⟩, hL, hle⟩

lemma depOn_NumEv {n h m c : ℕ} {x : List Sym} (hk : x.length < n) :
    DepOn (Finset.Icc ((x.length : ℤ) + 1) n) (NumEv n h m c x) := by
  intro X X' hXX
  rw [mem_NumEv_iff X hk, mem_NumEv_iff X' hk]
  have hN : ∀ j ≤ n - x.length - 1, NHb X n j = NHb X' n j := by
    intro j hj
    unfold NHb
    rw [window_congr_Icc (fun i hi => hXX i (by simp only [Finset.mem_Icc] at hi ⊢; omega))]
  have hW : window X ((x.length : ℤ) + 1) n = window X' ((x.length : ℤ) + 1) n :=
    window_congr_Icc (fun i hi => hXX i (by simp only [Finset.mem_Icc] at hi ⊢; omega))
  have e : (NHb X n (n - x.length - 1) = h - m ∧ ∀ j < n - x.length - 1, NHb X n j ≠ h - m) ↔
      (NHb X' n (n - x.length - 1) = h - m ∧ ∀ j < n - x.length - 1, NHb X' n j ≠ h - m) := by
    rw [hN _ le_rfl]
    exact and_congr_right' (forall_congr' fun j => imp_congr_right fun hj => by
      rw [hN j hj.le])
  rw [e, hW]

lemma AK_inter_E {n h c m : ℕ} (hm : 1 ≤ m) (hmh : m < h) {x : List Sym}
    (hx0 : 0 < x.length) (hxn : x.length < n) (hfm : frkh x = m) (hxI : (reduce x).orders = []) :
    AK n m x ∩ LocalEvent n h c = Cyl x ∩ NumEv n h m c x := by
  have hAK := AK_eq hx0 hxn hfm
  ext X
  constructor
  · rintro ⟨hAKX, hE⟩
    obtain ⟨hK, hC⟩ := hAKX
    rw [DEquiv hm hmh] at hE
    obtain ⟨-, -, ⟨hex, hJ⟩, hL, hle⟩ := hE
    have hQ : QH X n m = frkc x := by unfold QH frkc; rw [hK, window_Cyl hC]
    rw [hQ] at hL hle
    rw [hK] at hJ
    exact ⟨hC, ⟨hex, by omega⟩, hL, hle⟩
  · rintro ⟨hC, ⟨hex, hJ⟩, hL, hle⟩
    have hR : X ∈ Rn n x := ⟨h - m, by omega, hex, by omega⟩
    have hAKX : X ∈ AK n m x := by rw [hAK]; exact ⟨hC, hR⟩
    refine ⟨hAKX, ?_⟩
    rw [DEquiv hm hmh]
    have hK := hAKX.1
    have hQ : QH X n m = frkc x := by unfold QH frkc; rw [hK, window_Cyl hC]
    refine ⟨by omega, ?_, ⟨hex, by omega⟩, by rw [hQ]; exact hL, by rw [hQ]; exact hle⟩
    rw [hK, lt_Itime_iff, window_Cyl hC]; exact hxI

/-- **Lemma `prop-J^H-D-formulas`, `eqn-x-h-c-prob`.** -/
theorem DFormula1 (p : unitInterval) {n h c m : ℕ} (hm : 1 ≤ m) (hmh : m < h) (x : List Sym)
    (hx0 : 0 < x.length) (hxI : (reduce x).orders = []) (hpos : mu p (AK n m x) ≠ 0) :
    (mu p)[LocalEvent n h c | AK n m x] = mu p (NumEv n h m c x) / mu p (Rn n x) := by
  obtain ⟨hfm, hxn⟩ := AK_good hx0 hpos
  have hAK := AK_eq hx0 hxn hfm
  have hAKm : MeasurableSet (AK n m x) := by
    rw [hAK]; exact (depOn_Cyl x).measurableSet.inter (depOn_Rn hxn).measurableSet
  rw [cond_apply hAKm, AK_inter_E hm hmh hx0 hxn hfm hxI, hAK,
    indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_NumEv hxn),
    indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_Rn hxn)]
  have hC0 : mu p (Cyl x) ≠ 0 := by
    intro h0; apply hpos
    rw [hAK, indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_Rn hxn), h0, zero_mul]
  rw [inv_mul_mul_cancel' hC0 (measure_ne_top _ _), ENNReal.div_eq_inv_mul]

/-- On `{X_1 … X_K = x}`, `I > n` iff `N_c(X(|x|+1, n)) ≤ 𝔠(x)`. -/
lemma AK_inter_I {n m : ℕ} {x : List Sym} (hx0 : 0 < x.length) (hxn : x.length < n)
    (hfm : frkh x = m) (hxI : (reduce x).orders = []) :
    AK n m x ∩ {X | (n : ℕ∞) < Itime X} =
      Cyl x ∩ (Rn n x ∩ {X | cO (window X ((x.length : ℤ) + 1) n) .C ≤ frkc x}) := by
  rw [AK_eq hx0 hxn hfm]
  ext X
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hC, hR⟩, hI⟩
    refine ⟨hC, hR, ?_⟩
    have hS := (R_iff X hxn).1 hR
    obtain ⟨hw, hO, hF, -⟩ := split_surv hxn hS le_rfl
    obtain ⟨c1, c2, c3, c4, c5⟩ := concat_counts _ _ hO hF
    rw [← hw, window_Cyl hC] at c3
    obtain ⟨o1, o2, o3⟩ := (orders_nil_iff _).1 ((lt_Itime_iff X n).1 hI)
    unfold frkc
    omega
  · rintro ⟨hC, hR, hle⟩
    refine ⟨⟨hC, hR⟩, ?_⟩
    have hS := (R_iff X hxn).1 hR
    obtain ⟨hw, hO, hF, -⟩ := split_surv hxn hS le_rfl
    obtain ⟨c1, c2, c3, c4, c5⟩ := concat_counts _ _ hO hF
    rw [← hw, window_Cyl hC] at c3 c4 c5
    obtain ⟨a1, a2, a3⟩ := (orders_nil_iff _).1 hxI
    unfold frkc at hle
    exact (lt_Itime_iff X n).2 ((orders_nil_iff _).2 ⟨by omega, by omega, by omega⟩)

/-- **Lemma `prop-J^H-D-formulas`, `eqn-x-h-c-prob-I`.** -/
theorem DFormula2 (p : unitInterval) {n h c m : ℕ} (hm : 1 ≤ m) (hmh : m < h) (x : List Sym)
    (hx0 : 0 < x.length) (hxI : (reduce x).orders = []) (hpos : mu p (AK n m x) ≠ 0) :
    (mu p)[LocalEvent n h c | AK n m x ∩ {X | (n : ℕ∞) < Itime X}] =
      mu p (NumEv n h m c x) /
        mu p (Rn n x ∩ {X | cO (window X ((x.length : ℤ) + 1) n) .C ≤ frkc x}) := by
  obtain ⟨hfm, hxn⟩ := AK_good hx0 hpos
  have hAK := AK_eq hx0 hxn hfm
  have hR2 : DepOn (Finset.Icc ((x.length : ℤ) + 1) n)
      (Rn n x ∩ {X | cO (window X ((x.length : ℤ) + 1) n) .C ≤ frkc x}) :=
    depOn_inter' (depOn_Rn hxn) (depOn_window (fun r => cO r .C ≤ frkc x))
  have hI := AK_inter_I hx0 hxn hfm hxI
  have hm2 : MeasurableSet (AK n m x ∩ {X | (n : ℕ∞) < Itime X}) := by
    rw [hI]; exact (depOn_Cyl x).measurableSet.inter hR2.measurableSet
  have hE : AK n m x ∩ {X | (n : ℕ∞) < Itime X} ∩ LocalEvent n h c =
      AK n m x ∩ LocalEvent n h c := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, (lt_Itime_iff X n).2 h3.1⟩, h3⟩
  rw [cond_apply hm2, hE, AK_inter_E hm hmh hx0 hxn hfm hxI, hI,
    indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_NumEv hxn),
    indep_inter p (disj_cyl _ _) (depOn_Cyl x) hR2]
  have hC0 : mu p (Cyl x) ≠ 0 := by
    intro h0; apply hpos
    rw [hAK, indep_inter p (disj_cyl _ _) (depOn_Cyl x) (depOn_Rn hxn), h0, zero_mul]
  rw [inv_mul_mul_cancel' hC0 (measure_ne_top _ _), ENNReal.div_eq_inv_mul]

end FK2
end GMS
