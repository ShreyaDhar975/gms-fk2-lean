import GMSFK2.NoOrderBounds
import GMSFK2.JHLocalReg
import GMSFK2.TimeReg

/-!
# Sections 3.3–3.4: regularity and continuity estimates

Lemmas `prop-no-order-reg`, `prop-no-order-cont` and `prop-no-order-abs-cont`
(`prop-no-order-endpoint` is proved later, in §3.6, and is not used here).

## Notation
* `mh δ h = m_h^δ = ⌊(1−δ)h⌋`; `InU n δ A h c k l` is `(k, l) ∈ U_n^δ(A, h, c)` (`eqn-h-c-nghd`).
* A realization `x` of `X_1 … X_K`, `K = K_{n,m}^H`, is the event `AK n m x`; on it
  `(K, Q) = (|x|, 𝔠(x))`. "`I > n`" is `{X | (n : ℕ∞) < Itime X}`.
* `FSupEv n K R = {sup_{i ∈ [K+1,n]} |X(K+1,i)| ≤ R}`; `BSupEv k R` is the backward sup event
  `{sup_{j ≤ k} |X(−j,−1)| ≤ R}` of `prop-J^H-local-reg` / `prop-J^H-time-reg`.
* `PEv n m k l ζ` is `𝒫_{n,m}^{k,l}(ζ)` (`eqn-P-event`); `PSet` is the set of its realizations.

## Main results
* `no_order_reg` (`prop-no-order-reg`): `∃ δ_* > 0, ∃ B > 0, ∀ n ≥ 1, δ ∈ (0, δ_*]`,
  `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²`, `x` with `(|x|, 𝔠(x)) ∈ U_n^δ(A,h,c)` and
  `P(X_1…X_K = x, E_n^{h,c}) ≠ 0`:
  `1 − q ≤ P(FSupEv n |x| (B δ √n) | X_1…X_K = x, E_n^{h,c})`.
  Route as in the paper: `DFormula`-type factorization (`AK_inter_E`, independence of the two
  blocks), then `prop-J^H-local-reg` for the reversed block. The extra conditioning on
  `N_c(X(n−J, n)) ≤ 𝔠(x)` is harmless because, for `δ` small, the sup event forces it
  (`NumEv_sup`). Backward windows are converted to forward ones by
  `|X(K+1,i)| ≤ |X(K+1,n)| + |X(i+1,n)|` (`window_len_split`); this costs the factor 2 in `B`.
  If `r = h − m_h^δ` is below the `m_*` of `prop-J^H-local-reg`, the sup event is sure, because
  `|X(K+1,i)| ≤ n − K ≤ A²δ²h²`.
* `no_order_cont` (`prop-no-order-cont`): quantifiers `∀ q C A, ∃ δ_*, ∀ δ ≤ δ_*, ∃ ζ_*, ∀ ζ ≤ ζ_*,
  ∃ n_*, ∀ n ≥ n_*, …`. Conclusion: the denominator is positive and
  `1 − q ≤ a/a' ≤ 1/(1−q)`, where `a = P(E_n^{h,c} | X_1…X_{K_{n,m_h^δ}} = x, I > n)` and `a'`
  is the same with `(h', c', x')` and `K_{n,m_{h'}^δ}`. Route as in the paper:
  - `DFormula2` (`cont_side`);
  - numerator within `(1−α)` of `P((J_r,L_r) = (k,l))` (`prop-J^H-local-reg`), denominator within
    `(1−α)` of `P(E_k)` (`prop-J^H-time-reg`);
  - `P(E_k) √k → b₁` (`prop-J^H-time`);
  - `r³ P((J_r,L_r) = (k,l)) ≈ 2 g(k/r², l/r)` (`prop-J^H-local`), with `g` bounded below
    (`gJL_lower`) and uniformly continuous on a compact box.
  Everything is compared on a log scale (`cont_core`).
* `no_order_abs_cont` (`prop-no-order-abs-cont`): same quantifier structure, with `(k, l) ∈ U_n^δ(A,h,c)`.
  Conclusion, for every word `x`:
  `(1−q) P(X_1…X_K = x | 𝒫 ∩ {I>n}) ≤ P(X_1…X_K = x | 𝒫 ∩ E_n^{h,c}) ≤ (1−q)^{−1} P(X_1…X_K = x | 𝒫 ∩ {I>n})`.
  The law of `X_1…X_K` is discrete, so this pointwise bound on atoms is the Radon–Nikodym
  statement, and mutual absolute continuity follows. The proof is the paper's Bayes argument,
  summing `no_order_cont` (applied with `(h',c') = (h,c)` and `2ζ`) over the realizations in
  `𝒫` (`PEv_eq`).

## Premises
`no_order_reg`: `SheffieldCoupling`, `LevelCross`, `HitJointLaw`, `NormalAttraction`, `DoneyLLT`
(through `JH_local_reg`). `no_order_cont`, `no_order_abs_cont`: these plus `Shimura43`,
`Shimura2` (through `JH_time_reg`, `JH_time`). No new `Imported.*` premise, and `KQPos` is not
used. Axioms: standard only.

## Deviations from the paper
* **Parity.** `no_order_cont` assumes `Even (n + h + c)` and `Even (n + h' + c')`;
  `no_order_abs_cont` assumes `Even (n + h + c)`. Otherwise `E_n^{h,c} = ∅`, the conditional
  probabilities vanish, and the ratio bounds are false. This is the same parity issue as in
  `prop-J^H-local` and `prop-no-order-lower`. Given a realization, the parity of `k + l + r` equals
  that of `n + h + c` (`parity_krl`). `no_order_reg` needs no parity hypothesis, since it
  conditions on `E_n^{h,c}` itself, whose positive probability is assumed.
* **Realizations.** Conditioning on "`x` is a realization" is made explicit as positivity of
  the conditioning event:
  - `P(X_1…X_K = x, E_n^{h,c}) ≠ 0` in `no_order_reg`;
  - `P(X_1…X_K = x, I > n) ≠ 0` in `no_order_cont`.
  From these, and `δ` small, the proofs derive `0 < K < I`, `|x| < n` and `𝔥(x) = m`.
* `n ∈ ℕ = {1, 2, …}` in `no_order_reg` (hypothesis `1 ≤ n`).
* `no_order_cont`: `|(h,c) − (h',c')| ≤ ζ n^{1/2}` is weakened to the two coordinate bounds, which
  only strengthens the statement. The paper's denominator `X_1 … X_{K_{n,m_h^δ}} = x'` is a typo
  for `K_{n,m_{h'}^δ}`, which is used.
* `no_order_abs_cont`: the paper shrinks `ζ_*` so that `𝒫`-realizations stay in `U(A)`. In fact
  they only stay in `U(2A)` (`InU_of_P`), which is what `prop-no-order-cont` requires.
* Paper typo in the proof of `prop-no-order-reg`: "realization `x` of `X_{K+1} … X_n`" should be
  "of `X_1 … X_K`".
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ### Notation -/

/-- `m_h^δ = ⌊(1 − δ) h⌋`. -/
def mh (δ : ℝ) (h : ℕ) : ℕ := ⌊(1 - δ) * h⌋₊

/-- `(k, l) ∈ U_n^δ(A, h, c) = [n − A²δ²h², n − A^{−2}δ²h²] × [c − Aδh, c + Aδh]`
(`eqn-h-c-nghd`). -/
def InU (n : ℕ) (δ A : ℝ) (h c k l : ℕ) : Prop :=
  (n : ℝ) - A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ k ∧ (k : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2 ∧
    (c : ℝ) - A * δ * h ≤ l ∧ (l : ℝ) ≤ c + A * δ * h

/-! ### Reduced-word lengths -/

lemma fill_length_ge (r : Reduced) (o : Demand) : r.length ≤ (r.fill o).length + 1 := by
  unfold Reduced.fill Reduced.length
  rcases h : extractLast o.fills r.burgers with _ | ⟨y, s'⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · have := GMS.extractLast_length o.fills r.burgers h
    simp only; omega

lemma foldl_fill_length_ge (l : List Demand) : ∀ r : Reduced,
    r.length ≤ (l.foldl Reduced.fill r).length + l.length := by
  induction l with
  | nil => intro r; simp
  | cons o l ih =>
    intro r
    simp only [List.foldl_cons, List.length_cons]
    have := ih (r.fill o)
    have := fill_length_ge r o
    omega

lemma length_le_concatR (r t : Reduced) : r.length ≤ (concatR r t).length + t.length := by
  have h := foldl_fill_length_ge t.orders r
  unfold concatR Reduced.length at *
  simp only [List.length_append] at *
  omega

/-- `|X(a, b)| ≤ |X(a, c)| + |X(b+1, c)|`. -/
lemma window_len_split (X : Seq) {a b c : ℤ} (h1 : a ≤ b + 1) (h2 : b ≤ c) :
    (window X a b).length ≤ (window X a c).length + (window X (b + 1) c).length := by
  rw [window_concatR X h1 h2]
  exact length_le_concatR _ _

/-- The backward sup event `{sup_{j ≤ k} |X(−j, −1)| ≤ R}` of `prop-J^H-local-reg`/`-time-reg`. -/
def BSupEv (k : ℕ) (R : ℝ) : Set Seq :=
  {X | ∀ j ∈ Finset.Icc 1 k, ((window X (-(j : ℤ)) (-1)).length : ℝ) ≤ R}

lemma shift_BSupEv_iff (X : Seq) (n k : ℕ) (R : ℝ) :
    shiftBy ((n : ℤ) + 1) X ∈ BSupEv k R ↔
      ∀ j ∈ Finset.Icc 1 k, ((window X ((n : ℤ) + 1 - j) n).length : ℝ) ≤ R := by
  have e1 : ∀ j : ℕ, -(j : ℤ) + ((n : ℤ) + 1) = (n : ℤ) + 1 - j := fun j => by ring
  have e2 : (-1 : ℤ) + ((n : ℤ) + 1) = n := by ring
  simp only [BSupEv, Set.mem_ofPred_eq, window_shiftBy, e1, e2]

/-- From the backward windows `X(n+1−j, n)` to the forward windows `X(K+1, i)`. -/
lemma fwd_of_bwd {X : Seq} {n K : ℕ} (hK : K < n) {R : ℝ}
    (h : ∀ j ∈ Finset.Icc 1 (n - K), ((window X ((n : ℤ) + 1 - j) n).length : ℝ) ≤ R) :
    ∀ i ∈ Finset.Icc (K + 1) n, ((window X ((K : ℤ) + 1) i).length : ℝ) ≤ 2 * R := by
  have hw : window X ((n : ℤ) + 1 - ((n - K : ℕ) : ℤ)) n = window X ((K : ℤ) + 1) n := by
    congr 1; push_cast [Nat.cast_sub hK.le]; ring
  have hfull := h (n - K) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  rw [hw] at hfull
  have hR0 : 0 ≤ R := le_trans (Nat.cast_nonneg _) hfull
  intro i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  rcases eq_or_lt_of_le hi2 with rfl | hlt
  · linarith
  · have hs := window_len_split X (a := (K : ℤ) + 1) (b := (i : ℤ)) (c := (n : ℤ))
      (by omega) (by omega)
    have hj := h (n - i) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hw' : window X ((n : ℤ) + 1 - ((n - i : ℕ) : ℤ)) n = window X ((i : ℤ) + 1) n := by
      congr 1; push_cast [Nat.cast_sub hlt.le]; ring
    rw [hw'] at hj
    have : ((window X ((K : ℤ) + 1) i).length : ℝ) ≤
        (window X ((K : ℤ) + 1) n).length + (window X ((i : ℤ) + 1) n).length := by
      exact_mod_cast hs
    linarith

/-- The forward sup event of `eqn-no-order-reg`. -/
def FSupEv (n K : ℕ) (R : ℝ) : Set Seq :=
  {X | ∀ i ∈ Finset.Icc (K + 1) n, ((window X ((K : ℤ) + 1) i).length : ℝ) ≤ R}

lemma depOn_FSupEv (n K : ℕ) (R : ℝ) : DepOn (Finset.Icc ((K : ℤ) + 1) n) (FSupEv n K R) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc ((K : ℤ) + 1) n, X i = X' i) →
      X ∈ FSupEv n K R → X' ∈ FSupEv n K R := by
    intro X X' hXX hX i hi
    have hi' := Finset.mem_Icc.1 hi
    rw [← window_congr_Icc (fun j hj => hXX j (by
      simp only [Finset.mem_Icc] at hj ⊢; omega))]
    exact hX i hi
  exact fun X X' h => ⟨key X X' h, key X' X fun i hi => (h i hi).symm⟩

lemma FSupEv_trivial {n K : ℕ} {R : ℝ} (hR : ((n - K : ℕ) : ℝ) ≤ R) (X : Seq) :
    X ∈ FSupEv n K R := by
  intro i hi
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  have h1 := window_len_le X ((K : ℤ) + 1) i
  have h2 : ((i : ℤ) - ((K : ℤ) + 1) + 1).toNat ≤ n - K := by omega
  have : (window X ((K : ℤ) + 1) i).length ≤ n - K := h1.trans h2
  exact le_trans (by exact_mod_cast this) hR

/-! ### Conditional probabilities -/

lemma cond_ge_of {p : unitInterval} {B S : Set Seq} (hB : MeasurableSet B) {q : ℝ}
    (h0 : mu p B ≠ 0) (h : (1 - q) * (mu p B).toReal ≤ (mu p (B ∩ S)).toReal) :
    1 - q ≤ ((mu p)[S | B]).toReal := by
  rw [cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hb : 0 < (mu p B).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  rw [inv_mul_eq_div, le_div_iff₀ hb]
  linarith

/-- Positive realizations: the event `{X_1 … X_K = x} ∩ E_n^{h,c}` is `Cyl x ∩ NumEv`, and the
basic facts about `x`. -/
lemma real_of_pos {p : unitInterval} {n h c m : ℕ} (hm : 1 ≤ m) (hmh : m < h) {x : List Sym}
    (hpos : mu p (AK n m x ∩ LocalEvent n h c) ≠ 0) :
    0 < x.length ∧ (reduce x).orders = [] ∧ frkh x = m ∧ x.length < n := by
  obtain ⟨X, hXA, hXE⟩ := nonempty_of_measure_ne_zero hpos
  have hE := hXE
  rw [DEquiv hm hmh] at hE
  obtain ⟨hK0, hKI, -⟩ := hE
  rw [hXA.1] at hK0 hKI
  have hxI : (reduce x).orders = [] := by
    rw [← window_Cyl hXA.2]; exact (lt_Itime_iff X _).1 hKI
  obtain ⟨hfm, hxn⟩ := AK_cases hXA hK0
  exact ⟨hK0, hxI, hfm, hxn⟩


/-! ### Scale facts -/

/-- Basic consequences of `(|x|, ·) ∈ U_n^δ(A, h, c)` for `h ≥ √n/C`, `n ≥ 1`, `δ(2A+2) ≤ 1`:
`|x| < n`, `1 ≤ Aδh`, `2 ≤ h`, and `r = h − m_h^δ ∈ [δh, (1+A)δh]` with `1 ≤ m_h^δ < h`. -/
lemma scale_facts {n h K : ℕ} {δ A C : ℝ} (hn : 1 ≤ n) (hC : 1 < C) (hA : 0 < A) (hδ0 : 0 < δ)
    (hδA : δ * (2 * A + 2) ≤ 1) (hh1 : √(n : ℝ) / C ≤ h)
    (hU1 : (n : ℝ) - A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 ≤ K) (hU2 : (K : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2) :
    K < n ∧ ((n - K : ℕ) : ℝ) = n - K ∧ 1 ≤ A * δ * h ∧ (2 : ℝ) ≤ h ∧
      1 ≤ mh δ h ∧ mh δ h < h ∧ ((h - mh δ h : ℕ) : ℝ) = h - mh δ h ∧
      δ * h ≤ ((h - mh δ h : ℕ) : ℝ) ∧ ((h - mh δ h : ℕ) : ℝ) < δ * h + 1 ∧
      ((h - mh δ h : ℕ) : ℝ) ≤ (1 + A) * (δ * h) := by
  have hC0 : 0 < C := by linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
  have hpos : 0 < δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2 := by positivity
  have hKn : K < n := by
    have : (K : ℝ) < n := by linarith
    exact_mod_cast this
  have hkR : ((n - K : ℕ) : ℝ) = n - K := by push_cast [Nat.cast_sub hKn.le]; ring
  have hk1 : (1 : ℝ) ≤ n - K := by
    have : 1 ≤ n - K := by omega
    rw [← hkR]; exact_mod_cast this
  have hAdh : 1 ≤ A * δ * h := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ A * δ * h := by positivity
    have : (A * δ * h) ^ 2 < 1 := by nlinarith
    have e : (A * δ * h) ^ 2 = A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by ring
    linarith
  have h2Ad : 2 * A * δ ≤ 1 := by nlinarith
  have hh2 : (2 : ℝ) ≤ h := by
    have : 2 * A * δ * h ≤ h := by nlinarith
    linarith
  have hδ2 : δ ≤ 1 / 2 := by nlinarith
  have e1δ : (1 - δ) * h = h - δ * h := by ring
  have hm1 : (mh δ h : ℝ) ≤ (1 - δ) * h := Nat.floor_le (by nlinarith)
  have hm2 : (1 - δ) * h - 1 < mh δ h := by
    have := Nat.lt_floor_add_one ((1 - δ) * h); unfold mh; linarith
  rw [e1δ] at hm1 hm2
  have hdh : 0 < δ * h := by positivity
  have hmh : mh δ h < h := by
    have : (mh δ h : ℝ) < h := by linarith
    exact_mod_cast this
  have hm1' : 1 ≤ mh δ h := by
    have : (1 : ℝ) ≤ (1 - δ) * h := by nlinarith
    exact Nat.le_floor (by push_cast; linarith)
  have hrR : ((h - mh δ h : ℕ) : ℝ) = h - mh δ h := by push_cast [Nat.cast_sub hmh.le]; ring
  refine ⟨hKn, hkR, hAdh, hh2, hm1', hmh, hrR, by rw [hrR]; linarith, by rw [hrR]; linarith, ?_⟩
  have e : (1 + A) * (δ * h) = δ * h + A * δ * h := by ring
  rw [hrR, e]; linarith

/-- Parity: `Even (n + h + c)` and a realization `x` (no orders, `𝔥(x) = m`) give
`Even (k + l + r)` with `k = n − |x|`, `l = c − 𝔠(x)`, `r = h − m`. -/
lemma parity_krl {n h c m : ℕ} {x : List Sym} (hxI : (reduce x).orders = []) (hfm : frkh x = m)
    (hxn : x.length < n) (hmh : m ≤ h) (hpar : Even (n + h + c)) :
    Even (((n - x.length : ℕ) : ℤ) + ((c : ℤ) - frkc x) + ((h - m : ℕ) : ℤ)) := by
  have hp1 := Sheffield.Proved.SE.parity_reduce x
  rw [hxI, burgers_length] at hp1
  have e1 : (reduce x).burgers.count .H = m := hfm
  have e2 : (reduce x).burgers.count .C = frkc x := rfl
  rw [e1, e2] at hp1
  obtain ⟨a, ha⟩ := hp1
  obtain ⟨b, hb⟩ := hpar
  refine ⟨(b : ℤ) - a, ?_⟩
  push_cast [Nat.cast_sub hxn.le, Nat.cast_sub hmh]
  simp only [List.length_nil] at ha
  omega

/-- `P(NumEv) ≤ P((J_r, L_r) = (k, l))`. -/
lemma mu_NumEv_le (p : unitInterval) {n h m c : ℕ} {x : List Sym} (hxn : x.length < n) :
    mu p (NumEv n h m c x) ≤ mu p (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x)) := by
  refine (measure_mono NumEv_sub).trans (le_of_eq ?_)
  rw [mu_EJLn, show n - x.length - 1 + 1 = n - x.length by omega]
  rfl

/-- The measure of the translate of `EJL ∩ BSupEv`. -/
lemma mu_shift (p : unitInterval) (n : ℕ) (T : Set Seq) :
    mu p (shiftBy ((n : ℤ) + 1) ⁻¹' T) = mu p T := by
  have hmp : MeasurePreserving (shiftEquiv ((n : ℤ) + 1)) (mu p) (mu p) :=
    Sheffield.Proved.VC.mp_shiftBy p _
  exact hmp.measure_preimage_equiv T

/-! ### Arithmetic helpers -/

lemma ar_box {A dh r k l C' : ℝ} (hA : 0 < A) (hdh : 0 < dh) (hr1 : dh ≤ r)
    (hr3 : r ≤ (1 + A) * dh) (hk_lo : dh ^ 2 / A ^ 2 ≤ k) (hk_hi : k ≤ A ^ 2 * dh ^ 2)
    (hl : |l| ≤ A * dh) (hC' : C' = A ^ 2 * (1 + A) ^ 2 + A + 2) :
    r ^ 2 / C' ≤ k ∧ k ≤ C' * r ^ 2 ∧ |l| ≤ C' * r := by
  have hr0 : 0 ≤ r := hdh.le.trans hr1
  have hrsq : r ^ 2 ≤ (1 + A) ^ 2 * dh ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hr0 hr3 2
  have hrsq' : dh ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hdh.le hr1 2
  have h1A : 1 ≤ (1 + A) ^ 2 := by nlinarith
  have hA2 : A ^ 2 ≤ A ^ 2 * (1 + A) ^ 2 := le_mul_of_one_le_right (by positivity) h1A
  have hC'A : A ^ 2 * (1 + A) ^ 2 ≤ C' := by rw [hC']; linarith
  have hAC' : A ≤ C' := by
    rw [hC']; have : 0 ≤ A ^ 2 * (1 + A) ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : r ^ 2 / C' ≤ r ^ 2 / (A ^ 2 * (1 + A) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hC'A
    have h2 : r ^ 2 / (A ^ 2 * (1 + A) ^ 2) ≤ dh ^ 2 / A ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hrsq (show 0 ≤ A ^ 2 by positivity)
      have e : dh ^ 2 * (A ^ 2 * (1 + A) ^ 2) = A ^ 2 * ((1 + A) ^ 2 * dh ^ 2) := by ring
      rw [e]; linarith
    linarith
  · have h1 : A ^ 2 * dh ^ 2 ≤ A ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hrsq' (by positivity)
    have h2 : A ^ 2 * r ^ 2 ≤ C' * r ^ 2 :=
      mul_le_mul_of_nonneg_right (hA2.trans hC'A) (by positivity)
    linarith
  · have h1 : A * dh ≤ A * r := mul_le_mul_of_nonneg_left hr1 hA.le
    have h2 : A * r ≤ C' * r := mul_le_mul_of_nonneg_right hAC' hr0
    linarith

/-- `G r ≤ Q` from `r ≤ (1+A)δh`, `Q ≥ c − Aδh`, `c ≥ √n/C`, `h ≤ C√n` and `(G(1+A) + A)δC² ≤ 1`. -/
lemma ar_GQ {G A δ h r Q c C sn : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hC : 0 < C)
    (hsn : 0 ≤ sn) (hr3 : r ≤ (1 + A) * (δ * h)) (hh : h ≤ C * sn) (hc : sn / C ≤ c)
    (hQ : c - A * δ * h ≤ Q) (hD : (G * (1 + A) + A) * δ * C ^ 2 ≤ 1) : G * r ≤ Q := by
  have h1 : G * r ≤ G * ((1 + A) * (δ * h)) := mul_le_mul_of_nonneg_left hr3 hG
  have hdh : δ * h ≤ δ * (C * sn) := mul_le_mul_of_nonneg_left hh hδ
  have h2 : (G * (1 + A) + A) * (δ * h) ≤ (G * (1 + A) + A) * (δ * (C * sn)) :=
    mul_le_mul_of_nonneg_left hdh (by positivity)
  have e : (G * (1 + A) + A) * (δ * (C * sn)) = ((G * (1 + A) + A) * δ * C ^ 2) * (sn / C) := by
    field_simp
  have h3 : ((G * (1 + A) + A) * δ * C ^ 2) * (sn / C) ≤ sn / C := by
    have : 0 ≤ sn / C := by positivity
    calc ((G * (1 + A) + A) * δ * C ^ 2) * (sn / C) ≤ 1 * (sn / C) :=
          mul_le_mul_of_nonneg_right hD this
      _ = sn / C := one_mul _
  have e2 : G * ((1 + A) * (δ * h)) + A * δ * h = (G * (1 + A) + A) * (δ * h) := by ring
  linarith

lemma ar_small {A dh r m0 k δ C sn B : ℝ} (hdh : 0 ≤ dh) (hr1 : dh ≤ r) (hrm : r ≤ m0)
    (hk : k ≤ A ^ 2 * dh ^ 2) (hhC : dh ≤ δ * C * sn) (hδ : 0 ≤ δ) (hsn : 0 ≤ sn)
    (hB : A ^ 2 * (m0 + 1) * C ≤ B) : k ≤ B * δ * sn := by
  have hdm : dh ≤ m0 := hr1.trans hrm
  have h2 : A ^ 2 * dh ^ 2 ≤ A ^ 2 * ((m0 + 1) * dh) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hdh
  have h3 : A ^ 2 * ((m0 + 1) * dh) ≤ A ^ 2 * ((m0 + 1) * (δ * C * sn)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hhC (by linarith)
  have e : A ^ 2 * ((m0 + 1) * (δ * C * sn)) = (A ^ 2 * (m0 + 1) * C) * (δ * sn) := by ring
  have h4 : (A ^ 2 * (m0 + 1) * C) * (δ * sn) ≤ B * (δ * sn) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have e2 : B * (δ * sn) = B * δ * sn := by ring
  linarith

lemma ar_2Gr {G A δ h r C sn B : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hsn : 0 ≤ sn)
    (hr3 : r ≤ (1 + A) * (δ * h)) (hh : h ≤ C * sn) (hB : 2 * G * (1 + A) * C ≤ B) :
    2 * (G * r) ≤ B * δ * sn := by
  have h1 : G * r ≤ G * ((1 + A) * (δ * h)) := mul_le_mul_of_nonneg_left hr3 hG
  have h2 : G * ((1 + A) * (δ * h)) ≤ G * ((1 + A) * (δ * (C * sn))) := by
    apply mul_le_mul_of_nonneg_left _ hG
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact mul_le_mul_of_nonneg_left hh hδ
  have e : 2 * (G * ((1 + A) * (δ * (C * sn)))) = (2 * G * (1 + A) * C) * (δ * sn) := by ring
  have h4 : (2 * G * (1 + A) * C) * (δ * sn) ≤ B * (δ * sn) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have e2 : B * (δ * sn) = B * δ * sn := by ring
  linarith

/-! ### Lemma `prop-no-order-reg` -/

section main
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 1600000 in
include hSC hLC hHJ hNA hDoney hp0 hp1 in
/-- **Lemma `prop-no-order-reg`.** For `C > 1`, `A > 0`, `q ∈ (0,1)` there are `δ_* > 0` and
`B > 0` such that for every `n ≥ 1`, `δ ∈ (0, δ_*]`, `(h, c) ∈ [n^{1/2}/C, C n^{1/2}]²` and every
realization `x` of `X_1 … X_K` (`K = K_{n,m_h^δ}^H`) with `(K, Q) = (|x|, 𝔠(x)) ∈ U_n^δ(A,h,c)`
and `P(X_1 … X_K = x, E_n^{h,c}) > 0`:
`P(sup_{i ∈ [K+1, n]} |X(K+1, i)| ≤ B δ n^{1/2} | X_1 … X_K = x, E_n^{h,c}) ≥ 1 − q`. -/
theorem no_order_reg (C : ℝ) (hC : 1 < C) (A : ℝ) (hA : 0 < A) (q : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ δs : ℝ, 0 < δs ∧ ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∀ h c : ℕ,
      √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
      ∀ x : List Sym, InU n δ A h c x.length (frkc x) →
      mu p (AK n (mh δ h) x ∩ LocalEvent n h c) ≠ 0 →
      1 - q ≤ ((mu p)[FSupEv n x.length (B * δ * √(n : ℝ)) |
        AK n (mh δ h) x ∩ LocalEvent n h c]).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = A ^ 2 * (1 + A) ^ 2 + A + 2 := ⟨_, rfl⟩
  have hC'1 : 1 < C' := by
    have : 0 ≤ A ^ 2 * (1 + A) ^ 2 := by positivity
    rw [hC']; linarith
  obtain ⟨AL, hAL, m0, hreg⟩ := JH_local_reg hSC hLC hHJ hNA hDoney hp0 hp1 C' hC'1 q hq0 hq1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (AL * (1 + A) + A) * C ^ 2 + 2 * A + 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * AL * (1 + A) * C + A ^ 2 * ((m0 : ℝ) + 1) * C + 1 :=
    ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hB1 : 2 * AL * (1 + A) * C ≤ B := by
    have : 0 ≤ A ^ 2 * ((m0 : ℝ) + 1) * C := by positivity
    rw [hB]; linarith
  have hB2 : A ^ 2 * ((m0 : ℝ) + 1) * C ≤ B := by
    have : 0 ≤ 2 * AL * (1 + A) * C := by positivity
    rw [hB]; linarith
  refine ⟨1 / D, by positivity, B, hB0, ?_⟩
  intro n hn δ hδ0 hδs h c hh1 hh2 hc1 hc2 x hU hpos
  have hδD : δ * D ≤ 1 := by rwa [le_div_iff₀ hD0] at hδs
  obtain ⟨hU1, hU2, hU3, hU4⟩ := hU
  have hδA : δ * (2 * A + 2) ≤ 1 := by
    have : 2 * A + 2 ≤ D := by
      have : 0 ≤ (AL * (1 + A) + A) * C ^ 2 := by positivity
      rw [hD]; linarith
    calc δ * (2 * A + 2) ≤ δ * D := mul_le_mul_of_nonneg_left this hδ0.le
      _ ≤ 1 := hδD
  have hGD : (AL * (1 + A) + A) * δ * C ^ 2 ≤ 1 := by
    have : (AL * (1 + A) + A) * C ^ 2 ≤ D := by rw [hD]; linarith
    calc (AL * (1 + A) + A) * δ * C ^ 2 = δ * ((AL * (1 + A) + A) * C ^ 2) := by ring
      _ ≤ δ * D := mul_le_mul_of_nonneg_left this hδ0.le
      _ ≤ 1 := hδD
  obtain ⟨hxn, hkR, -, -, hm1, hmh, -, hr1, -, hr3⟩ :=
    scale_facts hn hC hA hδ0 hδA hh1 hU1 hU2
  obtain ⟨m, hm⟩ : ∃ m, m = mh δ h := ⟨_, rfl⟩
  rw [← hm] at hm1 hmh hr1 hr3 hpos ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = h - m := ⟨_, rfl⟩
  rw [← hr] at hr1 hr3
  obtain ⟨k, hk⟩ : ∃ k, k = n - x.length := ⟨_, rfl⟩
  rw [← hk] at hkR
  obtain ⟨hx0, hxI, hfm, -⟩ := real_of_pos hm1 hmh hpos
  have hAKE := AK_inter_E (c := c) hm1 hmh hx0 hxn hfm hxI
  rw [hAKE] at hpos ⊢
  have hCN := indep_inter p (disj_cyl x.length n) (depOn_Cyl x)
    (depOn_NumEv (h := h) (m := m) (c := c) hxn)
  have hNum0 : mu p (NumEv n h m c x) ≠ 0 := by
    intro h0; apply hpos; rw [hCN, h0, mul_zero]
  have hSd := depOn_FSupEv n x.length (B * δ * √(n : ℝ))
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
  have hdh : 0 < δ * h := by positivity
  have hhC : δ * h ≤ δ * C * √(n : ℝ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh2 hδ0.le
  have hk_hi : (k : ℝ) ≤ A ^ 2 * (δ * h) ^ 2 := by
    rw [hkR]; have : A ^ 2 * (δ * h) ^ 2 = A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by ring
    rw [this]; linarith
  -- the key estimate on the right block
  have key : (1 - q) * (mu p (NumEv n h m c x)).toReal ≤
      (mu p (NumEv n h m c x ∩ FSupEv n x.length (B * δ * √(n : ℝ)))).toReal := by
    by_cases hrm : m0 ≤ r
    · obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (c : ℤ) - frkc x := ⟨_, rfl⟩
      have hlR : |(l : ℝ)| ≤ A * (δ * h) := by
        rw [hl]; push_cast; rw [abs_le]
        have e : A * (δ * h) = A * δ * h := by ring
        rw [e]; constructor <;> linarith
      have hk_lo : (δ * h) ^ 2 / A ^ 2 ≤ k := by
        rw [hkR]; have : (δ * h) ^ 2 = δ ^ 2 * (h : ℝ) ^ 2 := by ring
        rw [this]; linarith
      obtain ⟨hk1, hk2, hl'⟩ := ar_box hA hdh hr1 hr3 hk_lo hk_hi hlR hC'
      have hr1' : 1 ≤ r := by
        have : (0 : ℝ) < r := lt_of_lt_of_le hdh hr1
        exact_mod_cast this
      have hle := mu_NumEv_le p (h := h) (m := m) (c := c) hxn
      rw [← hr, ← hk, ← hl] at hle
      have hpar : Even ((k : ℤ) + l + r) := by
        by_contra hpar
        have := qJL_parity p hr1' k l hpar
        exact hNum0 (le_antisymm (hle.trans (le_of_eq this)) bot_le)
      have hR := hreg r hrm k l hk1 hk2 hl' hpar
      have hAr : AL * r ≤ (frkc x : ℝ) :=
        ar_GQ hAL.le hA.le hδ0.le hC0 hsn.le hr3 hh2 hc1 hU3 hGD
      have hsub : shiftBy ((n : ℤ) + 1) ⁻¹' (EJL r k l ∩ BSupEv k (AL * r)) ⊆
          NumEv n h m c x ∩ FSupEv n x.length (B * δ * √(n : ℝ)) := by
        intro X hX
        refine ⟨?_, ?_⟩
        · have := NumEv_sup (h := h) (m := m) (c := c) hxn hAr
          rw [← hr, ← hk, ← hl] at this
          exact this hX
        · have hb0 := (shift_BSupEv_iff X n k (AL * r)).1 hX.2
          rw [hk] at hb0
          have hb := fwd_of_bwd hxn hb0
          intro i hi
          exact (hb i hi).trans (ar_2Gr hAL.le hA.le hδ0.le hsn.le hr3 hh2 hB1)
      calc (1 - q) * (mu p (NumEv n h m c x)).toReal
          ≤ (1 - q) * (mu p (EJL r k l)).toReal :=
            mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) hle)
              (by linarith)
        _ ≤ (mu p (EJL r k l ∩ BSupEv k (AL * r))).toReal := hR
        _ = (mu p (shiftBy ((n : ℤ) + 1) ⁻¹' (EJL r k l ∩ BSupEv k (AL * r)))).toReal := by
            rw [mu_shift]
        _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    · -- small `r`: the sup event is sure
      have hrm' : (r : ℝ) ≤ m0 := by exact_mod_cast (Nat.lt_of_not_le hrm).le
      have hkle : ((n - x.length : ℕ) : ℝ) ≤ B * δ * √(n : ℝ) := by
        rw [← hk]
        exact ar_small hdh.le hr1 hrm' hk_hi hhC hδ0.le hsn.le hB2
      have : NumEv n h m c x ∩ FSupEv n x.length (B * δ * √(n : ℝ)) = NumEv n h m c x :=
        Set.inter_eq_left.2 fun X _ => FSupEv_trivial hkle X
      rw [this]
      have : 0 ≤ (mu p (NumEv n h m c x)).toReal := ENNReal.toReal_nonneg
      nlinarith
  apply cond_ge_of ((depOn_Cyl x).measurableSet.inter (depOn_NumEv hxn).measurableSet) hpos
  rw [Set.inter_assoc, hCN, indep_inter p (disj_cyl x.length n) (depOn_Cyl x)
    (depOn_inter' (depOn_NumEv hxn) hSd), ENNReal.toReal_mul, ENNReal.toReal_mul]
  have : 0 ≤ (mu p (Cyl x)).toReal := ENNReal.toReal_nonneg
  calc (1 - q) * ((mu p (Cyl x)).toReal * (mu p (NumEv n h m c x)).toReal)
      = (mu p (Cyl x)).toReal * ((1 - q) * (mu p (NumEv n h m c x)).toReal) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key this

end main

/-! ### Logarithmic comparison -/

lemma abs_log_sub_le' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ |a - b| / min a b := by
  have hm : 0 < min a b := lt_min ha hb
  rw [abs_le]
  constructor
  · have h1 : log b - log a ≤ b / a - 1 := by
      rw [← Real.log_div hb.ne' ha.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
    have h2 : b / a - 1 = (b - a) / a := by field_simp
    have h3 : (b - a) / a ≤ |a - b| / min a b := by
      rw [abs_sub_comm]
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hm (min_le_left _ _)
    linarith
  · have h1 : log a - log b ≤ a / b - 1 := by
      rw [← Real.log_div ha.ne' hb.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    have h3 : (a - b) / b ≤ |a - b| / min a b :=
      div_le_div₀ (abs_nonneg _) (le_abs_self _) hm (min_le_right _ _)
    linarith

lemma log_close_of {a b κ d : ℝ} (hκ : 0 < κ) (ha : κ ≤ a) (hb : κ ≤ b) (hd : |a - b| ≤ d) :
    |log a - log b| ≤ d / κ := by
  refine (abs_log_sub_le' (hκ.trans_le ha) (hκ.trans_le hb)).trans ?_
  exact div_le_div₀ ((abs_nonneg _).trans hd) hd hκ (le_min ha hb)

lemma abs_sub_le_max_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ max a b * |log a - log b| := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by
      have := Real.log_le_log hb hab; linarith), max_eq_left hab]
    have h1 : log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 : a * (b / a - 1) = b - a := by field_simp
    have := mul_le_mul_of_nonneg_left h1 ha.le
    nlinarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by
      have := Real.log_le_log ha hab; linarith), max_eq_right hab]
    have h1 : log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : b * (a / b - 1) = a - b := by field_simp
    have := mul_le_mul_of_nonneg_left h1 hb.le
    nlinarith

lemma abs_log_le_of_bounds {a b α : ℝ} (hb : 0 < b) (hα : α < 1)
    (h1 : (1 - α) * b ≤ a) (h2 : a ≤ b) : |log a - log b| ≤ -log (1 - α) := by
  have hα' : 0 < 1 - α := by linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h1
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hα'.ne' hb.ne'] at this
    linarith
  · have := Real.log_le_log ha h2
    have h3 : 1 - α ≤ 1 := by
      by_contra hc; push Not at hc
      have : b < (1 - α) * b := by nlinarith
      linarith
    have : log (1 - α) ≤ 0 := Real.log_nonpos hα'.le h3
    linarith

lemma ratio_of_log {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |log a - log b| ≤ L) :
    exp (-L) ≤ a / b ∧ a / b ≤ exp L := by
  have e : a / b = exp (log a - log b) := by
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  rw [e]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩

/-! ### The denominator of `eqn-x-h-c-prob-I` -/

/-- `R_n(x) ∩ {N_c(X(|x|+1, n)) ≤ 𝔠(x)}`. -/
def DenEv (n : ℕ) (x : List Sym) : Set Seq :=
  Rn n x ∩ {X | cO (window X ((x.length : ℤ) + 1) n) .C ≤ frkc x}

lemma Rn_of_shift {n : ℕ} {x : List Sym} (hxn : x.length < n) {X : Seq}
    (hX : shiftBy ((n : ℤ) + 1) X ∈ ET (n - x.length)) : X ∈ Rn n x := by
  obtain ⟨r, hr, hJ⟩ := hX
  have hex := (ex_iff X n r).2 (by omega)
  refine ⟨r, hr, hex, ?_⟩
  have := JHn_JH hex
  omega

lemma DenEv_sup {n : ℕ} {x : List Sym} (hxn : x.length < n) {R : ℝ} (hR : R ≤ (frkc x : ℝ)) :
    shiftBy ((n : ℤ) + 1) ⁻¹' (ET (n - x.length) ∩ BSupEv (n - x.length) R) ⊆ DenEv n x := by
  intro X hX
  refine ⟨Rn_of_shift hxn hX.1, ?_⟩
  have hb := (shift_BSupEv_iff X n _ R).1 hX.2 (n - x.length) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  have hw : window X ((n : ℤ) + 1 - ((n - x.length : ℕ) : ℤ)) n =
      window X ((x.length : ℤ) + 1) n := by
    congr 1; push_cast [Nat.cast_sub hxn.le]; ring
  rw [hw] at hb
  have hc : cO (window X ((x.length : ℤ) + 1) n) .C ≤ (window X ((x.length : ℤ) + 1) n).length := by
    unfold cO Reduced.length
    exact (List.count_le_length).trans (Nat.le_add_right _ _)
  show cO (window X ((x.length : ℤ) + 1) n) .C ≤ frkc x
  have : ((cO (window X ((x.length : ℤ) + 1) n) .C : ℕ) : ℝ) ≤ frkc x := by
    have := (Nat.cast_le (α := ℝ)).2 hc
    linarith
  exact_mod_cast this

lemma mu_DenEv_le (p : unitInterval) {n : ℕ} {x : List Sym} (hxn : x.length < n) :
    mu p (DenEv n x) ≤ mu p (ET (n - x.length)) := by
  rw [← mu_Rn p hxn]; exact measure_mono Set.inter_subset_left

/-- `P(NumEv) ≥ (1 − α) P((J_r, L_r) = (k, l))` given the `prop-J^H-local-reg` estimate. -/
lemma num_lower (p : unitInterval) {n h m c : ℕ} {x : List Sym} (hxn : x.length < n) {G α : ℝ}
    (hAr : G * ((h - m : ℕ) : ℝ) ≤ (frkc x : ℝ))
    (hreg : (1 - α) * (mu p (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x))).toReal ≤
      (mu p (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x) ∩
        BSupEv (n - x.length) (G * ((h - m : ℕ) : ℝ)))).toReal) :
    (1 - α) * (mu p (EJL (h - m) (n - x.length) ((c : ℤ) - frkc x))).toReal ≤
      (mu p (NumEv n h m c x)).toReal := by
  refine hreg.trans ?_
  rw [← mu_shift p n]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (NumEv_sup hxn hAr))

/-- `P(DenEv) ≥ (1 − α) P(E_k)` given the `prop-J^H-time-reg` estimate. -/
lemma den_lower (p : unitInterval) {n : ℕ} {x : List Sym} (hxn : x.length < n) {R α : ℝ}
    (hR : R ≤ (frkc x : ℝ))
    (hreg : (1 - α) * (mu p (ET (n - x.length))).toReal ≤
      (mu p (ET (n - x.length) ∩ BSupEv (n - x.length) R)).toReal) :
    (1 - α) * (mu p (ET (n - x.length))).toReal ≤ (mu p (DenEv n x)).toReal := by
  refine hreg.trans ?_
  rw [← mu_shift p n]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (DenEv_sup hxn hR))

lemma real_of_pos_I {p : unitInterval} {n m : ℕ} {x : List Sym} (hx0 : 0 < x.length)
    (hxn : x.length ≤ n) (hpos : mu p (AK n m x ∩ {X | (n : ℕ∞) < Itime X}) ≠ 0) :
    (reduce x).orders = [] ∧ frkh x = m ∧ mu p (AK n m x) ≠ 0 := by
  obtain ⟨X, hXA, hXI⟩ := nonempty_of_measure_ne_zero hpos
  have hxI : (reduce x).orders = [] := by
    rw [← window_Cyl hXA.2]
    exact noOrd_mono X hxn ((lt_Itime_iff X n).1 hXI)
  exact ⟨hxI, (AK_cases hXA hx0).1, fun h0 => hpos (measure_mono_null Set.inter_subset_left h0)⟩

lemma ar_x0 {n K A δ h C : ℝ} (hn : 1 ≤ n) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hh0 : 0 ≤ h)
    (hU : n - (2 * A) ^ 2 * δ ^ 2 * h ^ 2 ≤ K) (hh : h ≤ C * √n) (hδ4 : 2 * A * δ * C ≤ 1 / 2) :
    0 < K := by
  have hsq : (√n) ^ 2 = n := Real.sq_sqrt (by linarith)
  have h1 : (2 * A * δ * h) ≤ 2 * A * δ * (C * √n) :=
    mul_le_mul_of_nonneg_left hh (by positivity)
  have h2 : 0 ≤ 2 * A * δ * h := by positivity
  have h3 : 2 * A * δ * (C * √n) ≤ √n / 2 := by
    have e : 2 * A * δ * (C * √n) = (2 * A * δ * C) * √n := by ring
    rw [e]; have := Real.sqrt_nonneg n; nlinarith
  have h4 : (2 * A * δ * h) ^ 2 ≤ (√n / 2) ^ 2 := pow_le_pow_left₀ h2 (h1.trans h3) 2
  have e2 : (2 * A * δ * h) ^ 2 = (2 * A) ^ 2 * δ ^ 2 * h ^ 2 := by ring
  have e3 : (√n / 2) ^ 2 = n / 4 := by rw [div_pow, hsq]; ring
  linarith

/-- `√k ≤ 2Aδh` from `k ≤ (2A)²δ²h²`. -/
lemma ar_sqrtk {k A δ h : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hh : 0 ≤ h)
    (hk : k ≤ (2 * A) ^ 2 * δ ^ 2 * h ^ 2) : √k ≤ (1 + 2 * A) * (δ * h) := by
  have : √k ≤ 2 * A * δ * h := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (2 * A * δ * h) ^ 2 = (2 * A) ^ 2 * δ ^ 2 * h ^ 2 := by ring
    linarith
  have : 0 ≤ δ * h := by positivity
  nlinarith

lemma ar_lower_r {r δ h sn C M : ℝ} (hC : 0 < C) (hδ : 0 ≤ δ) (hr : δ * h ≤ r)
    (hh : sn / C ≤ h) (hM : M ≤ δ * sn / C) : M ≤ r := by
  have : δ * (sn / C) ≤ δ * h := mul_le_mul_of_nonneg_left hh hδ
  have e : δ * (sn / C) = δ * sn / C := by ring
  linarith

lemma ar_lower_k {k δ h sn C A NE : ℝ} (hC : 0 < C) (hA : 0 < A) (hsn : 0 ≤ sn)
    (hk : δ ^ 2 * h ^ 2 / (2 * A) ^ 2 ≤ k) (hh : sn / C ≤ h)
    (hNE : NE ≤ δ ^ 2 * sn ^ 2 / (4 * A ^ 2 * C ^ 2)) : NE ≤ k := by
  have h1 : (sn / C) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
  have h2 : δ ^ 2 * (sn / C) ^ 2 / (2 * A) ^ 2 ≤ δ ^ 2 * h ^ 2 / (2 * A) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : δ ^ 2 * (sn / C) ^ 2 / (2 * A) ^ 2 = δ ^ 2 * sn ^ 2 / (4 * A ^ 2 * C ^ 2) := by
    field_simp; ring
  linarith

/-- One side of the comparison in `prop-no-order-cont`. -/
lemma cont_side {p : unitInterval} {C A C₁ α AL AT ε₀ g0 b₁ L δ : ℝ} {m0 R0 NE : ℕ}
    (hC : 1 < C) (hA : 0 < A) (hα1 : α < 1) (hAL : 0 < AL) (hAT : 0 < AT)
    (hC₁ : C₁ = (2 * A) ^ 2 * (1 + 2 * A) ^ 2 + 2 * A + 2)
    (hreg : ∀ m : ℕ, m0 ≤ m → ∀ (k : ℕ) (l : ℤ), (m : ℝ) ^ 2 / C₁ ≤ k → (k : ℝ) ≤ C₁ * (m : ℝ) ^ 2 →
      |(l : ℝ)| ≤ C₁ * m → Even ((k : ℤ) + l + m) →
        (1 - α) * (mu p (EJL m k l)).toReal ≤ (mu p (EJL m k l ∩ BSupEv k (AL * m))).toReal)
    (htreg : ∀ n : ℕ, 1 ≤ n →
      (1 - α) * (mu p (ET n)).toReal ≤ (mu p (ET n ∩ BSupEv n (AT * √(n : ℝ)))).toReal)
    (hloc : ∀ m : ℕ, R0 ≤ m → ∀ (k : ℕ) (l : ℤ),
      |(m : ℝ) ^ 3 * (mu p (EJL m k l)).toReal -
        (if Even ((k : ℤ) + l + m) then 2 else 0) * gJL p ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m)| < ε₀)
    (hET : ∀ k : ℕ, NE ≤ k → 0 < √(k : ℝ) * (mu p (ET k)).toReal ∧
      |log (√(k : ℝ) * (mu p (ET k)).toReal) - log b₁| ≤ L / 32)
    (hg : ∀ t v : ℝ, 1 / C₁ ≤ t → t ≤ C₁ → |v| ≤ C₁ → g0 ≤ gJL p (t, v))
    (hε₀ : ε₀ ≤ g0) (hg0 : 0 < g0)
    (hδ0 : 0 < δ) (hδ1 : δ * (2 * (2 * A) + 2) ≤ 1)
    (hδ2 : (AL * (1 + 2 * A) + 2 * A) * δ * C ^ 2 ≤ 1)
    (hδ3 : (AT * (1 + 2 * A) + 2 * A) * δ * C ^ 2 ≤ 1)
    (hδ4 : 2 * A * δ * C ≤ 1 / 2)
    {n h c : ℕ} (hn : 1 ≤ n) (hM : ((max m0 R0 : ℕ) : ℝ) ≤ δ * √(n : ℝ) / C)
    (hNE : (NE : ℝ) ≤ δ ^ 2 * (√(n : ℝ)) ^ 2 / (4 * A ^ 2 * C ^ 2))
    (hh1 : √(n : ℝ) / C ≤ h) (hh2 : (h : ℝ) ≤ C * √(n : ℝ))
    (hc1 : √(n : ℝ) / C ≤ c) (hpar : Even (n + h + c))
    {x : List Sym} (hU : InU n δ (2 * A) h c x.length (frkc x))
    (hpos : mu p (AK n (mh δ h) x ∩ {X | (n : ℕ∞) < Itime X}) ≠ 0) :
    ∃ a q₀ e : ℝ, a = ((mu p)[LocalEvent n h c | AK n (mh δ h) x ∩ {X | (n : ℕ∞) < Itime X}]).toReal ∧
      q₀ = (mu p (EJL (h - mh δ h) (n - x.length) ((c : ℤ) - frkc x))).toReal ∧
      e = (mu p (ET (n - x.length))).toReal ∧
      0 < a ∧ 0 < q₀ ∧ 0 < e ∧ |log a - (log q₀ - log e)| ≤ 2 * (-log (1 - α)) ∧
      |((h - mh δ h : ℕ) : ℝ) ^ 3 * q₀ - 2 * gJL p (((n - x.length : ℕ) : ℝ) /
        ((h - mh δ h : ℕ) : ℝ) ^ 2, (((c : ℤ) - frkc x : ℤ) : ℝ) / ((h - mh δ h : ℕ) : ℝ))| < ε₀ ∧
      g0 ≤ gJL p (((n - x.length : ℕ) : ℝ) / ((h - mh δ h : ℕ) : ℝ) ^ 2,
        (((c : ℤ) - frkc x : ℤ) : ℝ) / ((h - mh δ h : ℕ) : ℝ)) ∧
      (((n - x.length : ℕ) : ℝ) / ((h - mh δ h : ℕ) : ℝ) ^ 2,
        (((c : ℤ) - frkc x : ℤ) : ℝ) / ((h - mh δ h : ℕ) : ℝ)) ∈
          Icc (1 / C₁) C₁ ×ˢ Icc (-C₁) C₁ ∧
      |log (√((n - x.length : ℕ) : ℝ) * e) - log b₁| ≤ L / 32 := by
  have hC0 : 0 < C := by linarith
  have hA2 : (0 : ℝ) < 2 * A := by linarith
  obtain ⟨hU1, hU2, hU3, hU4⟩ := hU
  have hU2' : (x.length : ℝ) ≤ n - δ ^ 2 * (h : ℝ) ^ 2 / (2 * A) ^ 2 := hU2
  obtain ⟨hxn, hkR, -, -, hm1, hmh, -, hr1, -, hr3⟩ :=
    scale_facts hn hC hA2 hδ0 hδ1 hh1 hU1 hU2
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hx0 : 0 < x.length := by
    have : (0 : ℝ) < x.length :=
      ar_x0 (by exact_mod_cast hn) hA.le hδ0.le hh0 hU1 hh2 hδ4
    exact_mod_cast this
  obtain ⟨hxI, hfm, hAK0⟩ := real_of_pos_I hx0 hxn.le hpos
  obtain ⟨m, hm⟩ : ∃ m, m = mh δ h := ⟨_, rfl⟩
  rw [← hm] at hm1 hmh hr1 hr3 hfm hAK0 ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = h - m := ⟨_, rfl⟩
  rw [← hr] at hr1 hr3 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = n - x.length := ⟨_, rfl⟩
  rw [← hk] at hkR ⊢
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (c : ℤ) - frkc x := ⟨_, rfl⟩
  rw [← hl]
  have hdh : 0 < δ * h := lt_of_lt_of_le (by positivity) (mul_le_mul_of_nonneg_left hh1 hδ0.le)
  have hlR : |(l : ℝ)| ≤ 2 * A * (δ * h) := by
    rw [hl]; push_cast; rw [abs_le]
    have e : 2 * A * (δ * h) = 2 * A * δ * h := by ring
    rw [e]; constructor <;> linarith
  have hk_lo : (δ * h) ^ 2 / (2 * A) ^ 2 ≤ k := by
    rw [hkR]; have : (δ * h) ^ 2 = δ ^ 2 * (h : ℝ) ^ 2 := by ring
    rw [this]; linarith
  have hk_hi : (k : ℝ) ≤ (2 * A) ^ 2 * (δ * h) ^ 2 := by
    rw [hkR]; have : (2 * A) ^ 2 * (δ * h) ^ 2 = (2 * A) ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by ring
    rw [this]; linarith
  obtain ⟨hk1, hk2, hl'⟩ := ar_box hA2 hdh hr1 hr3 hk_lo hk_hi hlR hC₁
  have hrM : ((max m0 R0 : ℕ) : ℝ) ≤ r := ar_lower_r hC0 hδ0.le hr1 hh1 hM
  have hrM' : max m0 R0 ≤ r := by exact_mod_cast hrM
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le hdh hr1
  have hkNE : NE ≤ k := by
    have : (NE : ℝ) ≤ k := ar_lower_k hC0 hA hsn.le (by
      have e : δ ^ 2 * (h : ℝ) ^ 2 / (2 * A) ^ 2 = (δ * h) ^ 2 / (2 * A) ^ 2 := by ring
      rw [e]; exact hk_lo) hh1 hNE
    exact_mod_cast this
  have hk1' : 1 ≤ k := by omega
  have hpar' : Even ((k : ℤ) + l + r) := by
    rw [hk, hl, hr]; exact parity_krl hxI hfm hxn hmh.le hpar
  -- numerator
  have hNle := mu_NumEv_le p (h := h) (m := m) (c := c) hxn
  rw [← hr, ← hk, ← hl] at hNle
  have hAr : AL * r ≤ (frkc x : ℝ) := ar_GQ hAL.le hA2.le hδ0.le hC0 hsn.le hr3 hh2 hc1
    (by have e : 2 * A * δ * (h : ℝ) = 2 * A * δ * h := rfl; linarith) hδ2
  have hNlo := num_lower p (h := h) (m := m) (c := c) hxn (G := AL) (α := α)
    (by rw [← hr]; exact hAr)
    (by rw [← hr, ← hk, ← hl]; exact hreg r (le_trans (le_max_left _ _) hrM') k l hk1 hk2 hl' hpar')
  rw [← hr, ← hk, ← hl] at hNlo
  -- denominator
  have hDle := mu_DenEv_le p hxn (x := x)
  rw [← hk] at hDle
  have hsk : √(k : ℝ) ≤ (1 + 2 * A) * (δ * h) := ar_sqrtk hA.le hδ0.le hh0 (by
    have e : (2 * A) ^ 2 * (δ * h) ^ 2 = (2 * A) ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by ring
    rw [← e]; exact hk_hi)
  have hATk : AT * √(k : ℝ) ≤ (frkc x : ℝ) := ar_GQ hAT.le hA2.le hδ0.le hC0 hsn.le hsk hh2 hc1
    (by linarith) hδ3
  have hDlo := den_lower p hxn (x := x) (R := AT * √(k : ℝ)) (α := α) hATk
    (by rw [← hk]; exact htreg k hk1')
  rw [← hk] at hDlo
  -- the local limit theorem
  have hloc' := hloc r ((le_max_right _ _).trans hrM') k l
  rw [ite_eq_left hpar'] at hloc'
  have hT : ((k : ℝ) / (r : ℝ) ^ 2, (l : ℝ) / r) ∈ Icc (1 / C₁) C₁ ×ˢ Icc (-C₁) C₁ := by
    have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hr2, one_div, ← div_eq_inv_mul]; exact hk1
    · rw [div_le_iff₀ hr2]; exact hk2
    · rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; exact hl'
  have hgl := hg _ _ hT.1.1 hT.1.2 (abs_le.2 hT.2)
  have hq0 : 0 < (mu p (EJL r k l)).toReal := by
    have h1 : 0 < (r : ℝ) ^ 3 * (mu p (EJL r k l)).toReal := by
      have := (abs_lt.1 hloc').1; linarith
    exact pos_of_mul_pos_right h1 (by positivity)
  obtain ⟨hf0, hfl⟩ := hET k hkNE
  have he0 : 0 < (mu p (ET k)).toReal := pos_of_mul_pos_right hf0 (Real.sqrt_nonneg _)
  have hα' : 0 < 1 - α := by linarith
  have hNum0 : 0 < (mu p (NumEv n h m c x)).toReal := lt_of_lt_of_le (by positivity) hNlo
  have hDen0 : 0 < (mu p (DenEv n x)).toReal := lt_of_lt_of_le (by positivity) hDlo
  have hD := DFormula2 p (n := n) (h := h) (c := c) hm1 hmh x hx0 hxI hAK0
  have ha : ((mu p)[LocalEvent n h c | AK n m x ∩ {X | (n : ℕ∞) < Itime X}]).toReal =
      (mu p (NumEv n h m c x)).toReal / (mu p (DenEv n x)).toReal := by
    rw [hD, ENNReal.toReal_div]; rfl
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  rw [ha]
  refine ⟨div_pos hNum0 hDen0, hq0, he0, ?_, hloc', hgl, hT, hfl⟩
  rw [Real.log_div hNum0.ne' hDen0.ne']
  have h1 := abs_log_le_of_bounds hq0 hα1 hNlo (ENNReal.toReal_mono (measure_ne_top _ _) hNle)
  have h2 := abs_log_le_of_bounds he0 hα1 hDlo (ENNReal.toReal_mono (measure_ne_top _ _) hDle)
  calc |log (mu p (NumEv n h m c x)).toReal - log (mu p (DenEv n x)).toReal -
        (log (mu p (EJL r k l)).toReal - log (mu p (ET k)).toReal)|
      = |(log (mu p (NumEv n h m c x)).toReal - log (mu p (EJL r k l)).toReal) -
          (log (mu p (DenEv n x)).toReal - log (mu p (ET k)).toReal)| := by ring_nf
    _ ≤ |log (mu p (NumEv n h m c x)).toReal - log (mu p (EJL r k l)).toReal| +
          |log (mu p (DenEv n x)).toReal - log (mu p (ET k)).toReal| := abs_sub _ _
    _ ≤ 2 * (-log (1 - α)) := by linarith

/-! ### Real-analysis helpers for `prop-no-order-cont` -/

lemma cont_core {a a' q q' e e' r r' k k' G G' b L α ε₀ η g0 ρ : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (he : 0 < e) (he' : 0 < e') (hr : 0 < r) (hr' : 0 < r')
    (hk : 0 < k) (hk' : 0 < k') (hg0 : 0 < g0)
    (h1 : |log a - (log q - log e)| ≤ 2 * (-log (1 - α)))
    (h1' : |log a' - (log q' - log e')| ≤ 2 * (-log (1 - α)))
    (h2 : |r ^ 3 * q - 2 * G| < ε₀) (h2' : |r' ^ 3 * q' - 2 * G'| < ε₀)
    (hG : g0 ≤ G) (hG' : g0 ≤ G') (hε₀ : ε₀ ≤ g0) (h3 : |G - G'| < η)
    (h4 : |log (√k * e) - log b| ≤ L / 32) (h4' : |log (√k' * e') - log b| ≤ L / 32)
    (h5 : |log k - log k'| ≤ ρ) (h6 : |log r - log r'| ≤ ρ) :
    |log a - log a'| ≤ 4 * (-log (1 - α)) + 2 * (ε₀ / g0) + η / g0 + L / 16 + 4 * ρ := by
  have hA : |log (r ^ 3 * q) - log (2 * G)| ≤ ε₀ / g0 := by
    have hlo : g0 ≤ r ^ 3 * q := by have := (abs_lt.1 h2).1; linarith
    exact log_close_of hg0 hlo (by linarith) h2.le
  have hA' : |log (r' ^ 3 * q') - log (2 * G')| ≤ ε₀ / g0 := by
    have hlo : g0 ≤ r' ^ 3 * q' := by have := (abs_lt.1 h2').1; linarith
    exact log_close_of hg0 hlo (by linarith) h2'.le
  have hB : |log (2 * G) - log (2 * G')| ≤ η / g0 := by
    have := log_close_of (show 0 < 2 * g0 by linarith) (show 2 * g0 ≤ 2 * G by linarith)
      (show 2 * g0 ≤ 2 * G' by linarith) (d := 2 * η)
      (by rw [← mul_sub, abs_mul, abs_two]; linarith)
    rwa [mul_div_mul_left _ _ (two_ne_zero)] at this
  rw [Real.log_mul (by positivity) hq.ne', Real.log_pow] at hA
  rw [Real.log_mul (by positivity) hq'.ne', Real.log_pow] at hA'
  rw [Real.log_mul (Real.sqrt_pos.2 hk).ne' he.ne', Real.log_sqrt hk.le] at h4
  rw [Real.log_mul (Real.sqrt_pos.2 hk').ne' he'.ne', Real.log_sqrt hk'.le] at h4'
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans h5
  rw [abs_le] at *
  constructor <;> push_cast at * <;> linarith [hA.1, hA.2, hA'.1, hA'.2, hB.1, hB.2, h1.1, h1.2,
    h1'.1, h1'.2, h4.1, h4.2, h4'.1, h4'.2, h5.1, h5.2, h6.1, h6.2]

lemma geo_k {k k' δ h h' sn C A ζ : ℝ} (hC : 0 < C) (hA : 0 < A) (hδ : 0 < δ) (hsn : 0 < sn)
    (hk : δ ^ 2 * h ^ 2 / (2 * A) ^ 2 ≤ k) (hk' : δ ^ 2 * h' ^ 2 / (2 * A) ^ 2 ≤ k')
    (hh : sn / C ≤ h) (hh' : sn / C ≤ h') (hkk : |k - k'| ≤ ζ * sn ^ 2) :
    |log k - log k'| ≤ 4 * A ^ 2 * C ^ 2 * ζ / δ ^ 2 := by
  have hκ : 0 < δ ^ 2 * sn ^ 2 / (4 * A ^ 2 * C ^ 2) := by positivity
  have h1 := log_close_of hκ (ar_lower_k hC hA hsn.le hk hh le_rfl)
    (ar_lower_k hC hA hsn.le hk' hh' le_rfl) hkk
  have e : ζ * sn ^ 2 / (δ ^ 2 * sn ^ 2 / (4 * A ^ 2 * C ^ 2)) = 4 * A ^ 2 * C ^ 2 * ζ / δ ^ 2 := by
    field_simp
  rwa [e] at h1

lemma geo_rr {r r' δ h h' sn ζ : ℝ} (hδ : 0 < δ) (hr1 : δ * h ≤ r) (hr2 : r < δ * h + 1)
    (hr1' : δ * h' ≤ r') (hr2' : r' < δ * h' + 1) (hhh : |h - h'| ≤ ζ * sn) :
    |r - r'| ≤ δ * ζ * sn + 1 := by
  have := abs_le.1 hhh
  rw [abs_le]
  constructor <;> nlinarith

lemma geo_r {r r' δ h h' sn C ζ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hsn : 0 < sn)
    (hr1 : δ * h ≤ r) (hr1' : δ * h' ≤ r') (hh : sn / C ≤ h) (hh' : sn / C ≤ h')
    (hrr : |r - r'| ≤ δ * ζ * sn + 1) :
    |log r - log r'| ≤ C * ζ + C / (δ * sn) := by
  have hκ : 0 < δ * sn / C := by positivity
  have h1 := log_close_of hκ (ar_lower_r hC hδ.le hr1 hh le_rfl)
    (ar_lower_r hC hδ.le hr1' hh' le_rfl) hrr
  have e : (δ * ζ * sn + 1) / (δ * sn / C) = C * ζ + C / (δ * sn) := by
    field_simp
  rwa [e] at h1

lemma geo_v {l l' r r' δ sn C C₁ ζ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hsn : 0 < sn)
    (hr : δ * sn / C ≤ r) (hr' : 0 < r') (hll : |l - l'| ≤ 2 * ζ * sn) (hl' : |l' / r'| ≤ C₁)
    (hrr : |r - r'| ≤ δ * ζ * sn + 1) :
    |l / r - l' / r'| ≤ 2 * C * ζ / δ + C₁ * (C * ζ + C / (δ * sn)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have e : l / r - l' / r' = (l - l') / r + (l' / r') * ((r' - r) / r) := by
    field_simp; ring
  rw [e]
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans hl'
  have h1 : |(l - l') / r| ≤ 2 * ζ * sn / (δ * sn / C) := by
    rw [abs_div, abs_of_pos hr0]
    exact div_le_div₀ ((abs_nonneg _).trans hll) hll (by positivity) hr
  have h2 : |(r' - r) / r| ≤ (δ * ζ * sn + 1) / (δ * sn / C) := by
    rw [abs_div, abs_of_pos hr0, abs_sub_comm]
    exact div_le_div₀ ((abs_nonneg _).trans hrr) hrr (by positivity) hr
  have e1 : 2 * ζ * sn / (δ * sn / C) = 2 * C * ζ / δ := by field_simp
  have e2 : (δ * ζ * sn + 1) / (δ * sn / C) = C * ζ + C / (δ * sn) := by field_simp
  rw [e1] at h1; rw [e2] at h2
  calc |(l - l') / r + l' / r' * ((r' - r) / r)| ≤ |(l - l') / r| + |l' / r' * ((r' - r) / r)| :=
        abs_add_le _ _
    _ = |(l - l') / r| + |l' / r'| * |(r' - r) / r| := by rw [abs_mul]
    _ ≤ 2 * C * ζ / δ + C₁ * (C * ζ + C / (δ * sn)) := by
        gcongr

lemma geo_t {k k' r r' C₁ : ℝ} (hk : 0 < k) (hk' : 0 < k') (hr : 0 < r) (hr' : 0 < r')
    (ht : k / r ^ 2 ≤ C₁) (ht' : k' / r' ^ 2 ≤ C₁) :
    |k / r ^ 2 - k' / r' ^ 2| ≤ C₁ * (|log k - log k'| + 2 * |log r - log r'|) := by
  have h1 := abs_sub_le_max_log (a := k / r ^ 2) (b := k' / r' ^ 2) (by positivity) (by positivity)
  have h2 : max (k / r ^ 2) (k' / r' ^ 2) ≤ C₁ := max_le ht ht'
  have e : log (k / r ^ 2) - log (k' / r' ^ 2) = (log k - log k') - 2 * (log r - log r') := by
    rw [Real.log_div hk.ne' (by positivity), Real.log_div hk'.ne' (by positivity), Real.log_pow,
      Real.log_pow]
    push_cast; ring
  rw [e] at h1
  have h3 : |(log k - log k') - 2 * (log r - log r')| ≤ |log k - log k'| + 2 * |log r - log r'| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
  calc |k / r ^ 2 - k' / r' ^ 2| ≤ max (k / r ^ 2) (k' / r' ^ 2) *
        |(log k - log k') - 2 * (log r - log r')| := h1
    _ ≤ C₁ * (|log k - log k'| + 2 * |log r - log r'|) :=
        mul_le_mul h2 h3 (abs_nonneg _) ((le_max_left _ _).trans h2 |>.trans' (by positivity))

lemma ar_delta {AL AT A C δ : ℝ} (hAL : 0 ≤ AL) (hAT : 0 ≤ AT) (hA : 0 < A) (hC : 1 < C)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / ((AL * (1 + 2 * A) + AT * (1 + 2 * A) + 8 * A + 2) * C ^ 2)) :
    δ * (2 * (2 * A) + 2) ≤ 1 ∧ (AL * (1 + 2 * A) + 2 * A) * δ * C ^ 2 ≤ 1 ∧
      (AT * (1 + 2 * A) + 2 * A) * δ * C ^ 2 ≤ 1 ∧ 2 * A * δ * C ≤ 1 / 2 := by
  set D := AL * (1 + 2 * A) + AT * (1 + 2 * A) + 8 * A + 2 with hD
  have hD0 : 0 < D := by positivity
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hδD : δ * (D * C ^ 2) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hδ; linarith
  have h1 : 0 ≤ AL * (1 + 2 * A) := by positivity
  have h2 : 0 ≤ AT * (1 + 2 * A) := by positivity
  have hδC : δ ≤ δ * C ^ 2 := le_mul_of_one_le_right hδ0.le hC2
  have hCC : C ≤ C ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : δ * (2 * (2 * A) + 2) ≤ δ * (D * C ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hδ0.le
      have : 2 * (2 * A) + 2 ≤ D := by rw [hD]; linarith
      nlinarith
    linarith
  · have : (AL * (1 + 2 * A) + 2 * A) * δ * C ^ 2 ≤ δ * (D * C ^ 2) := by
      have : AL * (1 + 2 * A) + 2 * A ≤ D := by rw [hD]; linarith
      have e : (AL * (1 + 2 * A) + 2 * A) * δ * C ^ 2 = δ * ((AL * (1 + 2 * A) + 2 * A) * C ^ 2) := by
        ring
      rw [e]; apply mul_le_mul_of_nonneg_left _ hδ0.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  · have : (AT * (1 + 2 * A) + 2 * A) * δ * C ^ 2 ≤ δ * (D * C ^ 2) := by
      have : AT * (1 + 2 * A) + 2 * A ≤ D := by rw [hD]; linarith
      have e : (AT * (1 + 2 * A) + 2 * A) * δ * C ^ 2 = δ * ((AT * (1 + 2 * A) + 2 * A) * C ^ 2) := by
        ring
      rw [e]; apply mul_le_mul_of_nonneg_left _ hδ0.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  · have : 2 * (2 * A * δ * C) ≤ δ * (D * C ^ 2) := by
      have e : 2 * (2 * A * δ * C) = δ * (4 * A * C) := by ring
      rw [e]; apply mul_le_mul_of_nonneg_left _ hδ0.le
      have : 4 * A ≤ D := by rw [hD]; linarith
      have : 4 * A * C ≤ D * C := mul_le_mul_of_nonneg_right this (by linarith)
      have : D * C ≤ D * C ^ 2 := mul_le_mul_of_nonneg_left hCC hD0.le
      linarith
    linarith

lemma ar_n0 {sn C M δ A NE Φ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hA : 0 < A) (hNE : 0 ≤ NE)
    (hΦ : 0 < Φ) (hM : 0 ≤ M)
    (hsn : C * M / δ + 2 * A * C * √NE / δ + 2 * C / (δ * Φ) + 1 ≤ sn) :
    M ≤ δ * sn / C ∧ NE ≤ δ ^ 2 * sn ^ 2 / (4 * A ^ 2 * C ^ 2) ∧ C / (δ * sn) ≤ Φ / 2 := by
  have h1 : 0 ≤ C * M / δ := by positivity
  have h2 : 0 ≤ 2 * A * C * √NE / δ := by positivity
  have h3 : 0 ≤ 2 * C / (δ * Φ) := by positivity
  have hsn0 : 0 < sn := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hC]
    have : C * M / δ ≤ sn := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  · have h4 : 2 * A * C * √NE / δ ≤ sn := by linarith
    rw [div_le_iff₀ hδ] at h4
    have h5 : √NE ≤ δ * sn / (2 * A * C) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h6 : NE ≤ (δ * sn / (2 * A * C)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
      rwa [Real.sq_sqrt hNE] at this
    have e : (δ * sn / (2 * A * C)) ^ 2 = δ ^ 2 * sn ^ 2 / (4 * A ^ 2 * C ^ 2) := by
      field_simp; ring
    linarith
  · have h4 : 2 * C / (δ * Φ) ≤ sn := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    rw [div_le_iff₀ (by positivity)]
    nlinarith

lemma ar_zeta {Φ θ δ A C ζ : ℝ} (hΦ : 0 < Φ) (hθ : 0 < θ) (hδ : 0 < δ) (hA : 0 < A)
    (hC : 0 < C) (hζ0 : 0 < ζ)
    (hζ : ζ ≤ min (Φ * δ ^ 2 / (4 * A ^ 2 * C ^ 2)) (min (Φ / (2 * C)) (θ * δ / (16 * C)))) :
    4 * A ^ 2 * C ^ 2 * ζ / δ ^ 2 ≤ Φ ∧ C * ζ ≤ Φ / 2 ∧ 2 * C * ζ / δ ≤ θ / 8 := by
  have h1 := hζ.trans (min_le_left _ _)
  have h2 := (hζ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 := (hζ.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  · rw [le_div_iff₀ (by positivity)] at h2; linarith
  · rw [div_le_iff₀ hδ]
    rw [le_div_iff₀ (by positivity)] at h3; linarith

/-! ### Lemma `prop-no-order-cont` -/

section cont
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- **Lemma `prop-no-order-cont`** (with the parity conditions `Even (n + h + c)`,
`Even (n + h' + c')`; see the module docstring). -/
theorem no_order_cont (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (C : ℝ) (hC : 1 < C) (A : ℝ)
    (hA : 0 < A) :
    ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∃ ζs : ℝ, 0 < ζs ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζs →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ h c h' c' : ℕ,
        √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
        √(n : ℝ) / C ≤ h' → (h' : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c' →
        (c' : ℝ) ≤ C * √(n : ℝ) →
        |(h : ℝ) - h'| ≤ ζ * √(n : ℝ) → |(c : ℝ) - c'| ≤ ζ * √(n : ℝ) →
        Even (n + h + c) → Even (n + h' + c') →
        ∀ x x' : List Sym, InU n δ (2 * A) h c x.length (frkc x) →
          InU n δ (2 * A) h' c' x'.length (frkc x') →
          |(x.length : ℝ) - x'.length| ≤ ζ * n → |(frkc x : ℝ) - frkc x'| ≤ ζ * √(n : ℝ) →
          mu p (AK n (mh δ h) x ∩ {X | (n : ℕ∞) < Itime X}) ≠ 0 →
          mu p (AK n (mh δ h') x' ∩ {X | (n : ℕ∞) < Itime X}) ≠ 0 →
          0 < ((mu p)[LocalEvent n h' c' | AK n (mh δ h') x' ∩ {X | (n : ℕ∞) < Itime X}]).toReal ∧
          1 - q ≤ ((mu p)[LocalEvent n h c | AK n (mh δ h) x ∩ {X | (n : ℕ∞) < Itime X}]).toReal /
            ((mu p)[LocalEvent n h' c' | AK n (mh δ h') x' ∩ {X | (n : ℕ∞) < Itime X}]).toReal ∧
          ((mu p)[LocalEvent n h c | AK n (mh δ h) x ∩ {X | (n : ℕ∞) < Itime X}]).toReal /
            ((mu p)[LocalEvent n h' c' | AK n (mh δ h') x' ∩ {X | (n : ℕ∞) < Itime X}]).toReal ≤
            1 / (1 - q) := by
  have hC0 : 0 < C := by linarith
  -- the target `L = −log(1 − q)` and `α` with `−log(1 − α) = L/8`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = -log (1 - q) := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]; have := Real.log_neg (by linarith : (0 : ℝ) < 1 - q) (by linarith); linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 - exp (-(L / 8)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(L / 8) < 0)]
  have hα1 : α < 1 := by rw [hα]; linarith [Real.exp_pos (-(L / 8))]
  have hαL : -log (1 - α) = L / 8 := by rw [hα, sub_sub_cancel, Real.log_exp]; ring
  -- constants
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (2 * A) ^ 2 * (1 + 2 * A) ^ 2 + 2 * A + 2 := ⟨_, rfl⟩
  have hC₁1 : 1 < C₁ := by
    have : 0 ≤ (2 * A) ^ 2 * (1 + 2 * A) ^ 2 := by positivity
    rw [hC₁]; linarith
  obtain ⟨AL, hAL, m0, hreg⟩ := JH_local_reg hSC hLC hHJ hNA hDoney hp0 hp1 C₁ hC₁1 α hα0 hα1
  obtain ⟨AT, hAT, htreg⟩ := JH_time_reg hSC hLC hHJ hNA hDoney hp0 hp1 Shi Shi2 α hα0 hα1
  obtain ⟨g0, hg0d⟩ : ∃ g0 : ℝ,
      g0 = AJL p / C₁ ^ 2 * exp (-(a1JL p + a2JL p * (C₁ + cJL p) ^ 2) * C₁) := ⟨_, rfl⟩
  have hg0 : 0 < g0 := by rw [hg0d]; have := A_pos hp0 hp1; positivity
  have hg : ∀ t v : ℝ, 1 / C₁ ≤ t → t ≤ C₁ → |v| ≤ C₁ → g0 ≤ gJL p (t, v) := by
    intro t v h1 h2 h3; rw [hg0d]; exact gJL_lower hp0 hp1 hC₁1.le h1 h2 h3
  obtain ⟨ε₀, hε₀d⟩ : ∃ ε₀ : ℝ, ε₀ = g0 * min 1 (L / 32) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by
    have := lt_min one_pos (by positivity : 0 < L / 32)
    rw [hε₀d]; positivity
  have hε₀g : ε₀ ≤ g0 := by rw [hε₀d]; nlinarith [min_le_left 1 (L / 32)]
  have hε₀L : ε₀ / g0 ≤ L / 32 := by
    rw [hε₀d, mul_div_cancel_left₀ _ hg0.ne']; exact min_le_right _ _
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (JH_local hSC hLC hHJ hDoney hp0 hp1 ε₀ hε₀)
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = g0 * L / 32 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; positivity
  have hηL : η / g0 = L / 32 := by rw [hηd]; field_simp
  have hUC : UniformContinuousOn (gJL p) (Icc (1 / C₁) C₁ ×ˢ Icc (-C₁) C₁) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_gJL hp0 hp1).continuousOn
  obtain ⟨θ, hθ, hθUC⟩ := Metric.uniformContinuousOn_iff.1 hUC η hη
  -- `√k P(E_k) → b₁`
  obtain ⟨hb₁, htime⟩ := JH_time hSC hLC hHJ hNA Shi Shi2 hp0 hp1
  set b₁ := (1 - (p : ℝ)) / 4 * (2 * Ktau p) with hb₁d
  have hlog := ((Real.continuousAt_log hb₁.ne').tendsto).comp htime
  obtain ⟨NE, hNE⟩ := eventually_atTop.1
    ((htime.eventually (lt_mem_nhds (half_lt_self hb₁))).and
      (hlog.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < L / 32))))
  have hET : ∀ k : ℕ, NE ≤ k → 0 < √(k : ℝ) * (mu p (ET k)).toReal ∧
      |log (√(k : ℝ) * (mu p (ET k)).toReal) - log b₁| ≤ L / 32 := by
    intro k hk
    obtain ⟨h1, h2⟩ := hNE k hk
    simp only [Function.comp, Real.dist_eq] at h2
    rw [← Real.sqrt_eq_rpow] at h1 h2
    exact ⟨lt_trans (half_pos hb₁) h1, h2.le⟩
  -- `δ_*`
  refine ⟨1 / ((AL * (1 + 2 * A) + AT * (1 + 2 * A) + 8 * A + 2) * C ^ 2), by positivity, ?_⟩
  intro δ hδ0 hδs
  obtain ⟨hδ1, hδ2, hδ3, hδ4⟩ := ar_delta hAL.le hAT.le hA hC hδ0 hδs
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : ℝ, Φ = min (L / 64) (θ / (4 * C₁)) := ⟨_, rfl⟩
  have hΦ : 0 < Φ := by rw [hΦd]; exact lt_min (by positivity) (by positivity)
  refine ⟨min (Φ * δ ^ 2 / (4 * A ^ 2 * C ^ 2)) (min (Φ / (2 * C)) (θ * δ / (16 * C))),
    by positivity, ?_⟩
  intro ζ hζ0 hζs
  obtain ⟨hζ1, hζ2, hζ3⟩ := ar_zeta hΦ hθ hδ0 hA hC0 hζ0 hζs
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = C * ((max m0 R0 : ℕ) : ℝ) / δ + 2 * A * C * √(NE : ℝ) / δ +
      2 * C / (δ * Φ) + 1 := ⟨_, rfl⟩
  refine ⟨⌈S ^ 2⌉₊ + 1, ?_⟩
  intro n hn h c h' c' hh1 hh2 hc1 hc2 hh1' hh2' hc1' hc2' hhh hcc hpar hpar' x x' hU hU'
    hxx hfc hpos hpos'
  have hn1 : 1 ≤ n := by omega
  have hS0 : 0 ≤ S := by rw [hSd]; positivity
  have hsnS : S ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le
    ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn))
  obtain ⟨hnM, hnNE, hnΦ⟩ := ar_n0 (sn := √(n : ℝ)) hC0 hδ0 hA (Nat.cast_nonneg NE) hΦ
    (Nat.cast_nonneg _) (by rw [← hSd]; exact hsnS)
  obtain ⟨a, q₀, e, ha, -, -, ha0, hq0, he0, hlog1, hloc1, hg1, hT1, hf1⟩ :=
    cont_side (p := p) hC hA hα1 hAL hAT hC₁ hreg htreg hR0 hET hg hε₀g hg0 hδ0 hδ1 hδ2 hδ3 hδ4
      hn1 hnM hnNE hh1 hh2 hc1 hpar hU hpos
  obtain ⟨a', q₀', e', ha', -, -, ha0', hq0', he0', hlog1', hloc1', hg1', hT1', hf1'⟩ :=
    cont_side (p := p) hC hA hα1 hAL hAT hC₁ hreg htreg hR0 hET hg hε₀g hg0 hδ0 hδ1 hδ2 hδ3 hδ4
      hn1 hnM hnNE hh1' hh2' hc1' hpar' hU' hpos'
  rw [← ha, ← ha']
  have hA2 : (0 : ℝ) < 2 * A := by linarith
  obtain ⟨hU1, hU2, hU3, hU4⟩ := hU
  obtain ⟨hU1', hU2', hU3', hU4'⟩ := hU'
  obtain ⟨hxn, hkR, -, -, -, -, -, hr1, hr2, -⟩ := scale_facts hn1 hC hA2 hδ0 hδ1 hh1 hU1 hU2
  obtain ⟨hxn', hkR', -, -, -, -, -, hr1', hr2', -⟩ :=
    scale_facts hn1 hC hA2 hδ0 hδ1 hh1' hU1' hU2'
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hsq : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  set k : ℝ := ((n - x.length : ℕ) : ℝ) with hkd
  set k' : ℝ := ((n - x'.length : ℕ) : ℝ) with hkd'
  set r : ℝ := ((h - mh δ h : ℕ) : ℝ) with hrd
  set r' : ℝ := ((h' - mh δ h' : ℕ) : ℝ) with hrd'
  set l : ℝ := (((c : ℤ) - frkc x : ℤ) : ℝ) with hld
  set l' : ℝ := (((c' : ℤ) - frkc x' : ℤ) : ℝ) with hld'
  have hk_lo : δ ^ 2 * (h : ℝ) ^ 2 / (2 * A) ^ 2 ≤ k := by rw [hkR]; linarith
  have hk_lo' : δ ^ 2 * (h' : ℝ) ^ 2 / (2 * A) ^ 2 ≤ k' := by rw [hkR']; linarith
  have hkk : |k - k'| ≤ ζ * (√(n : ℝ)) ^ 2 := by
    rw [hkR, hkR', hsq, show (n : ℝ) - x.length - (n - x'.length) = x'.length - x.length by ring,
      abs_sub_comm]
    exact hxx
  have hu := geo_k hC0 hA hδ0 hsn hk_lo hk_lo' hh1 hh1' hkk
  have hrr := geo_rr hδ0 hr1 hr2 hr1' hr2' hhh
  have hw := geo_r hC0 hδ0 hsn hr1 hr1' hh1 hh1' hrr
  have hll : |l - l'| ≤ 2 * ζ * √(n : ℝ) := by
    rw [hld, hld']; push_cast
    rw [show (c : ℝ) - frkc x - (c' - frkc x') = (c - c') - (frkc x - frkc x') by ring]
    refine (abs_sub _ _).trans ?_
    linarith
  have hrlo : δ * √(n : ℝ) / C ≤ r := ar_lower_r hC0 hδ0.le hr1 hh1 le_rfl
  have hrlo' : δ * √(n : ℝ) / C ≤ r' := ar_lower_r hC0 hδ0.le hr1' hh1' le_rfl
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hrlo
  have hr0' : 0 < r' := lt_of_lt_of_le (by positivity) hrlo'
  have hl'C : |l' / r'| ≤ C₁ := abs_le.2 hT1'.2
  have hv := geo_v hC0 hδ0 hsn hrlo hr0' hll hl'C hrr
  have hhpos : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
  have hhpos' : (0 : ℝ) < h' := lt_of_lt_of_le (by positivity) hh1'
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk_lo
  have hk0' : 0 < k' := lt_of_lt_of_le (by positivity) hk_lo'
  have ht := geo_t hk0 hk0' hr0 hr0' hT1.1.2 hT1'.1.2
  -- the errors
  have hΦL : Φ ≤ L / 64 := by rw [hΦd]; exact min_le_left _ _
  have hΦθ : C₁ * Φ ≤ θ / 4 := by
    have : Φ ≤ θ / (4 * C₁) := by rw [hΦd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hu' : |log k - log k'| ≤ Φ := hu.trans hζ1
  have hw' : |log r - log r'| ≤ Φ := by linarith
  have hdist : dist ((k / r ^ 2, l / r) : ℝ × ℝ) (k' / r' ^ 2, l' / r') < θ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    have hC₁0 : 0 ≤ C₁ := by linarith
    constructor
    · have : C₁ * (|log k - log k'| + 2 * |log r - log r'|) ≤ C₁ * (3 * Φ) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₁0
      linarith
    · have : C₁ * (C * ζ + C / (δ * √(n : ℝ))) ≤ C₁ * Φ :=
        mul_le_mul_of_nonneg_left (by linarith) hC₁0
      linarith
  have hG := hθUC _ hT1 _ hT1' hdist
  rw [Real.dist_eq] at hG
  have hcore := cont_core hq0 hq0' he0 he0' hr0 hr0' hk0 hk0' hg0 hlog1 hlog1' hloc1 hloc1'
    hg1 hg1' hε₀g hG hf1 hf1' hu' hw'
  rw [hαL, hηL] at hcore
  have hLb : |log a - log a'| ≤ L := by linarith
  obtain ⟨hr1q, hr2q⟩ := ratio_of_log ha0 ha0' hLb
  have hq' : 0 < 1 - q := by linarith
  have e1 : exp (-L) = 1 - q := by rw [hL, neg_neg, Real.exp_log hq']
  have e2 : exp L = 1 / (1 - q) := by rw [hL, Real.exp_neg, Real.exp_log hq', one_div]
  rw [e1] at hr1q; rw [e2] at hr2q
  exact ⟨ha0', hr1q, hr2q⟩

end cont

/-! ### Lemma `prop-no-order-abs-cont`: helpers -/

/-- The event `𝒫_{n,m}^{k,l}(ζ)` of `eqn-P-event`. -/
def PEv (n m k l : ℕ) (ζ : ℝ) : Set Seq :=
  {X | 0 < KH X n m ∧ (KH X n m : ℕ∞) < Itime X ∧ |(KH X n m : ℝ) - k| ≤ ζ * n ∧
    |(QH X n m : ℝ) - l| ≤ ζ * √(n : ℝ)}

/-- The realizations `x` of `X_1 … X_K` making `𝒫_{n,m}^{k,l}(ζ)` occur. -/
def PSet (n k l : ℕ) (ζ : ℝ) : Set (List Sym) :=
  {y | 0 < y.length ∧ (reduce y).orders = [] ∧ |(y.length : ℝ) - k| ≤ ζ * n ∧
    |(frkc y : ℝ) - l| ≤ ζ * √(n : ℝ)}

lemma PEv_eq (n m k l : ℕ) (ζ : ℝ) : PEv n m k l ζ = ⋃ y ∈ PSet n k l ζ, AK n m y := by
  ext X
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hK0, hKI, hK1, hK2⟩
    set K := KH X n m
    have hw : window X 1 K = reduce (pref X K) := by
      have := window_Cyl (mem_Cyl_pref X K); rwa [pref_length] at this
    refine ⟨pref X K, ⟨by rw [pref_length]; exact hK0, ?_, ?_, ?_⟩,
      (pref_length X K).symm, mem_Cyl_pref X K⟩
    · rw [← hw]; exact (lt_Itime_iff X K).1 hKI
    · rw [pref_length]; exact hK1
    · unfold frkc; rw [← hw]; exact hK2
  · rintro ⟨y, ⟨hy0, hyI, hy1, hy2⟩, hK, hC⟩
    have hw : window X 1 (KH X n m) = reduce y := by rw [hK]; exact window_Cyl hC
    refine ⟨by omega, ?_, by rw [hK]; exact hy1, ?_⟩
    · rw [lt_Itime_iff, hw]; exact hyI
    · unfold QH; rw [hw]; exact hy2

lemma measurableSet_Iev (n : ℕ) : MeasurableSet {X : Seq | (n : ℕ∞) < Itime X} := by
  have e : {X : Seq | (n : ℕ∞) < Itime X} = {X | (window X 1 n).orders = []} := by
    ext X; exact lt_Itime_iff X n
  rw [e]; exact (depOn_window (a := 1) (b := n) (fun r => r.orders = [])).measurableSet

lemma LocalEvent_sub_Iev (n h c : ℕ) : LocalEvent n h c ⊆ {X : Seq | (n : ℕ∞) < Itime X} :=
  fun X hX => (lt_Itime_iff X n).2 hX.1

lemma measurableSet_PEv (n m k l : ℕ) (ζ : ℝ) : MeasurableSet (PEv n m k l ζ) := by
  rw [PEv_eq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun y hy => measurableSet_AK hy.1

lemma ar_abs {S W w a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hw : 0 < w) (hwW : w ≤ W)
    (ha : 0 < a) (h1 : (1 - q) * a * W ≤ S) (h2 : S ≤ a * W / (1 - q)) :
    (1 - q) * (W⁻¹ * w) ≤ S⁻¹ * (a * w) ∧ S⁻¹ * (a * w) ≤ 1 / (1 - q) * (W⁻¹ * w) := by
  have hq : 0 < 1 - q := by linarith
  have hW : 0 < W := lt_of_lt_of_le hw hwW
  have hS : 0 < S := lt_of_lt_of_le (by positivity) h1
  constructor
  · rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← mul_div_assoc, div_le_div_iff₀ hW hS]
    rw [le_div_iff₀ hq] at h2
    have := mul_le_mul_of_nonneg_left h2 hw.le
    nlinarith
  · rw [← div_eq_inv_mul, ← div_eq_inv_mul, one_div_mul_eq_div, div_div,
      div_le_div_iff₀ hS (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hw.le
    nlinarith

lemma InU_of_P {n h c k l K Q : ℕ} {δ A C ζ : ℝ} (hA : 0 < A) (hC : 0 < C) (hδ : 0 < δ)
    (hh1 : √(n : ℝ) / C ≤ h) (hU : InU n δ A h c k l)
    (hK : |(K : ℝ) - k| ≤ ζ * n) (hQ : |(Q : ℝ) - l| ≤ ζ * √(n : ℝ))
    (hζ1 : ζ ≤ 3 * A ^ 2 * δ ^ 2 / C ^ 2) (hζ2 : ζ ≤ 3 * δ ^ 2 / (4 * A ^ 2 * C ^ 2))
    (hζ3 : ζ ≤ A * δ / C) (hζ0 : 0 ≤ ζ) :
    InU n δ (2 * A) h c K Q := by
  obtain ⟨hU1, hU2, hU3, hU4⟩ := hU
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hsq : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have hh2 : (n : ℝ) / C ^ 2 ≤ (h : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hh1 2
    rwa [div_pow, hsq] at this
  have hK' := abs_le.1 hK
  have hQ' := abs_le.1 hQ
  -- `ζ n ≤ 3 A² δ² h²` and `ζ n ≤ (3/4) δ² h² / A²`
  have e1 : ζ * n ≤ 3 * A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by
    have : ζ * n ≤ 3 * A ^ 2 * δ ^ 2 / C ^ 2 * n := mul_le_mul_of_nonneg_right hζ1 hn
    have e : 3 * A ^ 2 * δ ^ 2 / C ^ 2 * n = 3 * A ^ 2 * δ ^ 2 * (n / C ^ 2) := by ring
    have : 3 * A ^ 2 * δ ^ 2 * (n / C ^ 2) ≤ 3 * A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hh2 (by positivity)
    linarith
  have e2 : ζ * n ≤ 3 * δ ^ 2 * (h : ℝ) ^ 2 / (4 * A ^ 2) := by
    have : ζ * n ≤ 3 * δ ^ 2 / (4 * A ^ 2 * C ^ 2) * n := mul_le_mul_of_nonneg_right hζ2 hn
    have e : 3 * δ ^ 2 / (4 * A ^ 2 * C ^ 2) * n = 3 * δ ^ 2 / (4 * A ^ 2) * (n / C ^ 2) := by
      field_simp
    have : 3 * δ ^ 2 / (4 * A ^ 2) * (n / C ^ 2) ≤ 3 * δ ^ 2 / (4 * A ^ 2) * (h : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hh2 (by positivity)
    have e' : 3 * δ ^ 2 / (4 * A ^ 2) * (h : ℝ) ^ 2 = 3 * δ ^ 2 * (h : ℝ) ^ 2 / (4 * A ^ 2) := by
      ring
    linarith
  have e3 : ζ * √(n : ℝ) ≤ A * δ * h := by
    have : ζ * √(n : ℝ) ≤ A * δ / C * √(n : ℝ) := mul_le_mul_of_nonneg_right hζ3 hsn
    have e : A * δ / C * √(n : ℝ) = A * δ * (√(n : ℝ) / C) := by ring
    have : A * δ * (√(n : ℝ) / C) ≤ A * δ * h := mul_le_mul_of_nonneg_left hh1 (by positivity)
    linarith
  have f1 : (2 * A) ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 = A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 + 3 * A ^ 2 * δ ^ 2 * (h : ℝ) ^ 2 := by ring
  have f2 : δ ^ 2 * (h : ℝ) ^ 2 / (2 * A) ^ 2 = δ ^ 2 * (h : ℝ) ^ 2 / A ^ 2 - 3 * δ ^ 2 * (h : ℝ) ^ 2 / (4 * A ^ 2) := by
    field_simp; ring
  have f3 : 2 * A * δ * (h : ℝ) = A * δ * h + A * δ * h := by ring
  refine ⟨by rw [f1]; linarith, by rw [f2]; linarith, by rw [f3]; linarith, by rw [f3]; linarith⟩

section abscont
variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

set_option maxHeartbeats 4000000 in
include hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 in
/-- **Lemma `prop-no-order-abs-cont`** (with the parity condition `Even (n + h + c)`). The law of
`X_1 … X_K` (`K = K_{n,m_h^δ}^H`) is discrete, so the Radon–Nikodym statement is the two-sided
bound at every atom `x`:
`(1 − q) P(X_1…X_K = x | 𝒫 ∩ {I > n}) ≤ P(X_1…X_K = x | 𝒫 ∩ E_n^{h,c}) ≤ (1 − q)^{−1} P(X_1…X_K = x | 𝒫 ∩ {I > n})`
with `𝒫 = 𝒫_{n,m_h^δ}^{k,l}(ζ)`. (Mutual absolute continuity follows.) -/
theorem no_order_abs_cont (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (C : ℝ) (hC : 1 < C) (A : ℝ)
    (hA : 0 < A) :
    ∃ δs : ℝ, 0 < δs ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∃ ζs : ℝ, 0 < ζs ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζs →
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ h c : ℕ,
        √(n : ℝ) / C ≤ h → (h : ℝ) ≤ C * √(n : ℝ) → √(n : ℝ) / C ≤ c → (c : ℝ) ≤ C * √(n : ℝ) →
        Even (n + h + c) → ∀ k l : ℕ, InU n δ A h c k l → ∀ x : List Sym,
          (1 - q) * ((mu p)[AK n (mh δ h) x |
              PEv n (mh δ h) k l ζ ∩ {X | (n : ℕ∞) < Itime X}]).toReal ≤
            ((mu p)[AK n (mh δ h) x | PEv n (mh δ h) k l ζ ∩ LocalEvent n h c]).toReal ∧
          ((mu p)[AK n (mh δ h) x | PEv n (mh δ h) k l ζ ∩ LocalEvent n h c]).toReal ≤
            1 / (1 - q) * ((mu p)[AK n (mh δ h) x |
              PEv n (mh δ h) k l ζ ∩ {X | (n : ℕ∞) < Itime X}]).toReal := by
  have hC0 : 0 < C := by linarith
  obtain ⟨δs, hδs, hcont⟩ := no_order_cont hSC hLC hHJ hNA hDoney Shi Shi2 hp0 hp1 q hq0 hq1 C hC A hA
  refine ⟨δs, hδs, fun δ hδ0 hδ => ?_⟩
  obtain ⟨ζc, hζc, hcont2⟩ := hcont δ hδ0 hδ
  refine ⟨min (ζc / 2) (min (3 * A ^ 2 * δ ^ 2 / C ^ 2)
    (min (3 * δ ^ 2 / (4 * A ^ 2 * C ^ 2)) (A * δ / C))), by positivity, fun ζ hζ0 hζ => ?_⟩
  have hζa : ζ ≤ ζc / 2 := hζ.trans (min_le_left _ _)
  have hζb : ζ ≤ 3 * A ^ 2 * δ ^ 2 / C ^ 2 := (hζ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hζc' : ζ ≤ 3 * δ ^ 2 / (4 * A ^ 2 * C ^ 2) :=
    ((hζ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hζd : ζ ≤ A * δ / C :=
    ((hζ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨n₀, hn₀⟩ := hcont2 (2 * ζ) (by positivity) (by linarith)
  refine ⟨n₀, fun n hn h c hh1 hh2 hc1 hc2 hpar k l hU x => ?_⟩
  set m := mh δ h with hm
  set P := PEv n m k l ζ with hP
  set Iv := {X : Seq | (n : ℕ∞) < Itime X} with hIv
  set E := LocalEvent n h c with hE
  set S := PSet n k l ζ with hS
  have hPm : MeasurableSet P := measurableSet_PEv n m k l ζ
  have hIm : MeasurableSet Iv := measurableSet_Iev n
  have hEm : MeasurableSet E := measurableSet_LocalEvent n h c
  have hEI : E ⊆ Iv := LocalEvent_sub_Iev n h c
  have hPeq : P = ⋃ y ∈ S, AK n m y := PEv_eq n m k l ζ
  have hAKP : ∀ y ∈ S, AK n m y ⊆ P := fun y hy X hX => by
    rw [hPeq]; exact Set.mem_biUnion hy hX
  have hdisj : ∀ B : Set Seq, S.PairwiseDisjoint (fun y => AK n m y ∩ B) := by
    intro B y _ z _ hyz
    exact Set.disjoint_left.2 fun X hx hy => hyz (AK_disj hx.1 hy.1)
  have hSc : S.Countable := Set.to_countable _
  -- the conditional laws vanish together outside the main case
  by_cases hmain : x ∈ S ∧ mu p (AK n m x ∩ Iv) ≠ 0
  swap
  · have h0 : ∀ B : Set Seq, B ⊆ Iv → mu p (P ∩ B ∩ AK n m x) = 0 := by
      intro B hB
      by_cases hx : x ∈ S
      · have hw : mu p (AK n m x ∩ Iv) = 0 := by tauto
        refine measure_mono_null (fun X (hX : X ∈ P ∩ B ∩ AK n m x) =>
          (⟨hX.2, hB hX.1.2⟩ : X ∈ AK n m x ∩ Iv)) hw
      · refine measure_mono_null (fun X hX => ?_) (measure_empty (μ := mu p))
        exfalso; apply hx
        have hXP := hX.1.1
        rw [hPeq] at hXP
        simp only [Set.mem_iUnion] at hXP
        obtain ⟨y, hy, hXy⟩ := hXP
        rwa [AK_disj hX.2 hXy]
    rw [cond_apply (hPm.inter hIm), cond_apply (hPm.inter hEm), h0 Iv le_rfl, h0 E hEI]
    simp
  obtain ⟨hxS, hwx⟩ := hmain
  -- the cont lemma, for two realizations in `S`
  have hxU : ∀ y ∈ S, InU n δ (2 * A) h c y.length (frkc y) := fun y hy =>
    InU_of_P hA hC0 hδ0 hh1 hU hy.2.2.1 hy.2.2.2 hζb hζc' hζd hζ0.le
  have hcmp : ∀ y ∈ S, mu p (AK n m y ∩ Iv) ≠ 0 →
      0 < ((mu p)[E | AK n m x ∩ Iv]).toReal ∧
      1 - q ≤ ((mu p)[E | AK n m y ∩ Iv]).toReal / ((mu p)[E | AK n m x ∩ Iv]).toReal ∧
      ((mu p)[E | AK n m y ∩ Iv]).toReal / ((mu p)[E | AK n m x ∩ Iv]).toReal ≤ 1 / (1 - q) := by
    intro y hy hwy
    have h1 := abs_le.1 hy.2.2.1
    have h2 := abs_le.1 hxS.2.2.1
    have h3 := abs_le.1 hy.2.2.2
    have h4 := abs_le.1 hxS.2.2.2
    exact hn₀ n hn h c h c hh1 hh2 hc1 hc2 hh1 hh2 hc1 hc2 (by simp; positivity)
      (by simp; positivity) hpar hpar y x (hxU y hy) (hxU x hxS)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) hwy hwx
  set ax := ((mu p)[E | AK n m x ∩ Iv]).toReal with hax
  have hax0 : 0 < ax := (hcmp x hxS hwx).1
  have hq' : 0 < 1 - q := by linarith
  -- termwise bounds
  have hterm : ∀ y ∈ S, ENNReal.ofReal ((1 - q) * ax) * mu p (AK n m y ∩ Iv) ≤
        mu p (AK n m y ∩ E) ∧
      mu p (AK n m y ∩ E) ≤ ENNReal.ofReal (ax / (1 - q)) * mu p (AK n m y ∩ Iv) := by
    intro y hy
    have hAm : MeasurableSet (AK n m y ∩ Iv) := (measurableSet_AK hy.1).inter hIm
    have hEq : mu p (AK n m y ∩ E) = (mu p)[E | AK n m y ∩ Iv] * mu p (AK n m y ∩ Iv) := by
      rw [cond_mul_eq_inter hAm]
      congr 1; ext X; simp only [Set.mem_inter_iff]
      exact ⟨fun h => ⟨⟨h.1, hEI h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    by_cases hwy : mu p (AK n m y ∩ Iv) = 0
    · rw [hEq, hwy]; simp
    obtain ⟨-, hlo, hhi⟩ := hcmp y hy hwy
    have hay : (mu p)[E | AK n m y ∩ Iv] = ENNReal.ofReal ((mu p)[E | AK n m y ∩ Iv]).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hEq, hay]
    rw [le_div_iff₀ hax0] at hlo
    rw [div_le_iff₀ hax0] at hhi
    constructor
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [le_div_iff₀ hq']
      have : 1 / (1 - q) * ax * (1 - q) = ax := by field_simp
      nlinarith
  -- sums
  have hPI : mu p (P ∩ Iv) = ∑' y : S, mu p (AK n m y ∩ Iv) := by
    rw [hPeq, Set.iUnion₂_inter, measure_biUnion hSc (hdisj Iv)
      (fun y hy => (measurableSet_AK hy.1).inter hIm)]
  have hPE : mu p (P ∩ E) = ∑' y : S, mu p (AK n m y ∩ E) := by
    rw [hPeq, Set.iUnion₂_inter, measure_biUnion hSc (hdisj E)
      (fun y hy => (measurableSet_AK hy.1).inter hEm)]
  have hlo : ENNReal.ofReal ((1 - q) * ax) * mu p (P ∩ Iv) ≤ mu p (P ∩ E) := by
    rw [hPI, hPE, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => (hterm y y.2).1
  have hhi : mu p (P ∩ E) ≤ ENNReal.ofReal (ax / (1 - q)) * mu p (P ∩ Iv) := by
    rw [hPI, hPE, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => (hterm y y.2).2
  have hlo' := ENNReal.toReal_mono (measure_ne_top _ _) hlo
  have hhi' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) hhi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hlo' hhi'
  -- the two conditional laws at `x`
  have hxE : P ∩ E ∩ AK n m x = AK n m x ∩ E := by
    ext X; simp only [Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hAKP x hxS h.1, h.2⟩, h.1⟩⟩
  have hxI : P ∩ Iv ∩ AK n m x = AK n m x ∩ Iv := by
    ext X; simp only [Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hAKP x hxS h.1, h.2⟩, h.1⟩⟩
  have hAxm : MeasurableSet (AK n m x ∩ Iv) := (measurableSet_AK hxS.1).inter hIm
  have hxEq : mu p (AK n m x ∩ E) = (mu p)[E | AK n m x ∩ Iv] * mu p (AK n m x ∩ Iv) := by
    rw [cond_mul_eq_inter hAxm]
    congr 1; ext X; simp only [Set.mem_inter_iff]
    exact ⟨fun h => ⟨⟨h.1, hEI h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [cond_apply (hPm.inter hIm), cond_apply (hPm.inter hEm), hxE, hxI, hxEq,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ← hax]
  have hw0 : 0 < (mu p (AK n m x ∩ Iv)).toReal := ENNReal.toReal_pos hwx (measure_ne_top _ _)
  have hwW : (mu p (AK n m x ∩ Iv)).toReal ≤ (mu p (P ∩ Iv)).toReal := by
    rw [← hxI]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
  have h2 : (mu p (P ∩ E)).toReal ≤ ax * (mu p (P ∩ Iv)).toReal / (1 - q) := by
    rw [mul_div_right_comm]; exact hhi'
  exact ar_abs hq0 hq1 hw0 hwW hax0 hlo' h2

end abscont

end FK2
end GMS
