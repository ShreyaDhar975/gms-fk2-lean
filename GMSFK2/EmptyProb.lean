import GMSFK2.FewF
import GMSFK2.CornerLocal
import GMSFK2.BMLemmas2
import GMSFK2.WordBack
import GMSFK2.Intro
import GMSConeTimes.RVMain
import GMSConeTimes.XAsympReg
import GMSConeTimes.FewFCond

/-!
# §5: the empty reduced word exponent (`thm-empty-prob`)

Gwynne–Sun (arXiv 1505.03375), tex l.2099–2500, and Theorem `thm-empty-prob` (tex l.323).

## Main results
* `thm_empty_prob`: for every `ε > 0`, `n^{−1−2μ−ε} ≤ P(X(1,2n) = ∅) ≤ n^{−1−2μ+ε}` for all large
  `n` (`n^{o(1)}` made explicit).
* `ep5_lower : ep5_LowerStmt p` (§5.1, lower bound; section `ep5PartLower`).
* `ep5_reduced : ep5R_ReducedStmt' p` (Lemma `prop-reduced-empty-event-prob`, corrected scales;
  section `ep5PartReduced`).
* `ep5U_cap_bound_half` (eqn-reduced-event-cap, corrected scales), `ep5U_E0_bound`
  (eqn-empty-E0-prob, GMS Lemma 6.1 via `J_reg_var`), `ep5U_upper_half`, and `ep5_upper`
  (upper bound; section `ep5PartUpper`).

## PAPER ERROR: the scales of the stopping times `N_n^k`, `K_n^k` (k ≥ 1)
The definitions below (`ep5_N`, `ep5_cap`, `ep5_K`, `ep5_Ek`) are the paper's, literally.
They are degenerate: `μ' ∈ (1/3,1/2)`, so `ξ > 2ν > 2μ' > 2/3`, so `n^{2ξ} > 2n` for large `n`,
and `E_n^1 = ∅` eventually (`ep5U_E1_empty`, `ep5R_Ek_one_empty`). Hence the printed
`prop-reduced-empty-event-prob` (`ep5_ReducedStmt`) is FALSE: it contradicts the lower bound
(`ep5R_not_orig`, `ep5U_reduced_false`). The consistent reading, matching `E_n^0` at `k = 0`, is
`ξ^k ↦ ξ^k/2` (words of length `≈ n^{ξ^k}` with `≈ n^{ξ^k/2}` orders and `F`-bound `n^{νξ^k}`).
With it every step of the paper works and the cap estimate becomes
`n^{−1−2μ+(1+μ)ξ^𝕜+o(1)}`, still `→ n^{−1−2μ}` as `𝕜 → ∞`. The corrected events are
`ep5R_E'` = `ep5U_E (ep5U_eh ξ)` (`ep5_E'_eq`). `ep5U_cap_bound_skel` and `ep5U_upper_skel` are the
skeleton-level (degenerate/vacuous) versions, kept only for the record. `ep5R_reduced_orig` proves
the printed lemma at every level where it can hold (`k = 0` or `2ξ^k < 1`).

## Other deviations (details in the section docstrings)
* Lower bound: read forward (`X(1,n)·X(n+1,2n)`, equivalent by translation); first half from GMS
  `X_asymp_RStar` (GMS Lemma 3.3), then a recursive stack-clearing bound `ep5L_rec` with blocks
  from `bm_point_asymp` + Sheffield's Thm 2.5 (`block_of_limit`); `F`'s via Sheffield's
  `flex_count_small` instead of GMS Cor. 6.2; final bounded scale by an explicit cylinder.
* Reduced-event lemma: union bounds only (no conditioning), `no_tube` (with its constant `C₀`),
  `few_F_H'`, `wordlength_back`; the paper's `K̃` argument is replaced by `ep5R_core`.
* Upper bound: realized `h = N_{H-ord} + N_F`, `r` enlarged by `⌊n^{2νe_m}⌋`, `k̃ = 2r²`;
  `o_ζ(1) = 6(1+μ)𝕜ζ` explicit.

## Premises
Existing `Imported` premises only: SheffieldCoupling, LevelCross, HitJointLaw, NormalAttraction,
DoneyLLT, Shimura43, Shimura2, BMSupport, MeanderUniform, MinCDFCont, MeanderLimit,
RenewalTauberian (through `corner_local_upper`, `P_interval_reg_var`, `I_reg_var_repr`, §5.2),
ZMarkovHeatKernel (through `bm_point_asymp`), and GMS's BMNotAtMin (through `PS.J_reg_var`; new to
the FK2 library, already accepted in GMS). No paper lemma is imported; prop-no-order-endpoint,
thm-local-conv and the regularity items of interval/corner-local are not used.
Axioms: standard only.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA AO

/-! ### Shared definitions (backward reading, `x(j) = X(−j,−1)`) -/

/-- `X(−j,−1)`. -/
abbrev ep5_w (X : Seq) (j : ℕ) : Reduced := window X (-(j : ℤ)) (-1)

/-- `{X(−2n,−1) = ∅}`. -/
def ep5_Emp (n : ℕ) : Set Seq := {X | ep5_w X (2 * n) = Reduced.empty}

/-- The total number of orders of a reduced word. -/
def ep5_nord (w : Reduced) : ℕ := w.orders.length

/-- `K_n^0`: the minimum of `n+1` and the smallest `j ≥ N_n^0 = ⌊n/2⌋` such that `X(−j,−1)` has at
least `n^{1/2−ζ}` hamburger orders and at least `n^{1/2−ζ}` cheeseburger orders. -/
def ep5_K0 (ζ : ℝ) (n : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j, n / 2 ≤ j ∧ j ≤ n ∧ (n : ℝ) ^ (1 / 2 - ζ) ≤ cO (ep5_w X j) .H ∧
      (n : ℝ) ^ (1 / 2 - ζ) ≤ cO (ep5_w X j) .C then Nat.find h else n + 1

/-- `N_n^k`: the smallest `j ≥ 2n − 2n^{2(ξ^k+ζ)}` such that `X(−j,−1)` has at most `n^{ξ^k+ζ}`
orders. The search is restricted to `j ≤ 2n` with default `2n+1`; this changes neither `K_n^k`
nor the events `E_n^k` (both only see whether `N_n^k ≤ ⌊2n − n^{2ξ^k}⌋`). -/
def ep5_N (ξ ζ : ℝ) (k n : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j : ℕ, (2 * n : ℝ) - 2 * (n : ℝ) ^ (2 * (ξ ^ k + ζ)) ≤ (j : ℝ) ∧ j ≤ 2 * n ∧
      (ep5_nord (ep5_w X j) : ℝ) ≤ (n : ℝ) ^ (ξ ^ k + ζ) then Nat.find h else 2 * n + 1

/-- The cap `⌊2n − n^{2ξ^k}⌋`. -/
def ep5_cap (ξ : ℝ) (k n : ℕ) : ℕ := ⌊(2 * n : ℝ) - (n : ℝ) ^ (2 * ξ ^ k)⌋₊

/-- `K_n^k`: the minimum of `⌊2n − n^{2ξ^k}⌋` and the smallest `j ≥ N_n^k` such that `X(−j,−1)`
has at least `n^{ξ^k−ζ}` hamburger orders and at least `n^{ξ^k−ζ}` cheeseburger orders. -/
def ep5_K (ξ ζ : ℝ) (k n : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j, ep5_N ξ ζ k n X ≤ j ∧ j ≤ ep5_cap ξ k n ∧
      (n : ℝ) ^ (ξ ^ k - ζ) ≤ cO (ep5_w X j) .H ∧ (n : ℝ) ^ (ξ ^ k - ζ) ≤ cO (ep5_w X j) .C
    then Nat.find h else ep5_cap ξ k n

/-- `E_n^0`. -/
def ep5_E0 (ν ζ : ℝ) (n : ℕ) : Set Seq :=
  {X | ep5_K0 ζ n X ≤ n ∧ (ep5_w X (ep5_K0 ζ n X)).burgers = [] ∧
    (cF (ep5_w X (ep5_K0 ζ n X)) : ℝ) ≤ (n : ℝ) ^ ν}

/-- `E_n^k`, `k ≥ 1` (conditions 1–4 of the paper). -/
def ep5_Ek (ν ξ ζ : ℝ) (k n : ℕ) : Set Seq :=
  {X | (ep5_N ξ ζ k n X : ℝ) ≤ 2 * n - 2 * (n : ℝ) ^ (2 * ξ ^ k) ∧
    ep5_K ξ ζ k n X < ep5_cap ξ k n ∧
    (ep5_nord (ep5_w X (ep5_K ξ ζ k n X)) : ℝ) ≤ (n : ℝ) ^ (ξ ^ k + 2 * ζ) ∧
    (ep5_w X (ep5_K ξ ζ k n X)).burgers = [] ∧
    (cF (ep5_w X (ep5_K ξ ζ k n X)) : ℝ) ≤ (n : ℝ) ^ (2 * ν * ξ ^ k)}

/-- `E_n^k` for all `k ≥ 0`. -/
def ep5_E (ν ξ ζ : ℝ) (k n : ℕ) : Set Seq := if k = 0 then ep5_E0 ν ζ n else ep5_Ek ν ξ ζ k n

/-! ### Target statements -/

/-- Lower bound of `thm-empty-prob`: `P(X(1,2n) = ∅) ≥ n^{−1−2μ−ε}` for large `n`. -/
def ep5_LowerStmt (p : unitInterval) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (-1 - 2 * coneMu p - ε) ≤ (mu p (EmptyEvent n)).toReal

/-- Upper bound of `thm-empty-prob`: `P(X(1,2n) = ∅) ≤ n^{−1−2μ+ε}` for large `n`. -/
def ep5_UpperStmt (p : unitInterval) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (mu p (EmptyEvent n)).toReal ≤ (n : ℝ) ^ (-1 - 2 * coneMu p + ε)

/-- Lemma `prop-reduced-empty-event-prob` (`o^∞_n(n)` as `∀ m ∃ C ∀ n ≥ 1, ≤ C n^{−m}`), for the
parameters `ν ∈ (μ',1/2)`, `ξ ∈ (2ν,1)`, `𝕜`, `ζ ∈ (0, (ν−μ')ν^𝕜/100)`. -/
def ep5_ReducedStmt (p : unitInterval) : Prop :=
  ∀ ν ξ ζ : ℝ, ∀ kk : ℕ, coneMu' p < ν → ν < 1 / 2 → 2 * ν < ξ → ξ < 1 → 0 < ζ →
    ζ < (ν - coneMu' p) / 100 * ν ^ kk →
    ∀ k ≤ kk, ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p ((ep5_E ν ξ ζ k n)ᶜ ∩ ep5_Emp n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(m : ℝ)))

-- BEGIN PARTS

section ep5PartLower

/-! ## Lower bound of `thm-empty-prob` (§5.1)

ROUTE (a restructuring of the paper's §5.1 argument, same ingredients).
Read forward: `X(1,2n) = X(1,n) X(n+1,2n)`.
* `X(1,n)` is the order-free event `R_n^*(C)` of GMS Lemma 3.3 (`X_asymp_RStar`), with
  `P ≥ n^{−μ−o(1)}`, leaving a burger stack `s` with `C⁻¹√n ≤ #H, #C ≤ C√n`.
* For a stack `s` of size `≍ √N`, `F(N,s) = P(s · X(1,N) reduces to ∅)` is bounded below by a
  recursion `N ↦ M = ⌊δN⌋`, `L = N − M`: on the first `L` letters the walk (read backward from the
  end of the block, i.e. the negative-time half of the Brownian limit) stays in the quadrant and
  brings the stack from `≍ √N` to `≍ √(δN)` (`ep5L_block`). This is the paper's event `G_{n,k}`;
  its probability is `≥ b δ^{μ+1}` uniformly over the starting counts (Lemma
  `prop-bm-point-asymp` = `bm_point_asymp`, Sheffield's Theorem 2.5 via `block_of_limit`, a finite
  net of starting points; the `F`'s of the block are `o(√L)` by Sheffield's `flex_count_small`,
  which replaces the paper's appeal to GMS Cor. 6.2). The `F`'s eat from the stack, so only the
  counts are tracked, with the error `≤ #F`.
* At bounded scale, any stack of size `≤ N` with the right parity is cleared by an explicit word
  (positive-probability cylinder).
* Iterating, `F(N,s) ≥ q N^{−(μ+1)−o_δ(1)}`, and `P(X(1,2n)=∅) ≥ P(R_n^*) · min_s F(n,s)`.
-/

section ep5Lower

/-! ### Deterministic part: a burger stack followed by a word -/

/-- The reduced word of `s · w` (burger stack `s`, then a word with reduced form `r`). -/
def ep5L_ap (s : List Burger) (r : Reduced) : Reduced :=
  ⟨(r.orders.foldl Reduced.fill ⟨[], s⟩).orders,
    (r.orders.foldl Reduced.fill ⟨[], s⟩).burgers ++ r.burgers⟩

lemma ep5L_ap_eq (s : List Burger) (w : List Sym) :
    reduce (s.map Sym.burger ++ w) = ep5L_ap s (reduce w) := by
  rw [reduce_uv, reduce_burgersW]; rfl

lemma ep5L_ap_nil (r : Reduced) : ep5L_ap [] r = r := by
  have h := ep5L_ap_eq [] r.toWord
  simp only [List.map_nil, List.nil_append] at h
  rw [Sheffield.reduce_toWord] at h
  exact h.symm


/-- Splitting: if `s · X(1,L)` reduces to the stack `s'`, then `s · X(1,L+M)` reduces like
`s' · X(L+1, L+M)`. -/
lemma ep5L_split (X : Seq) (s s' : List Burger) (L M : ℕ)
    (h : ep5L_ap s (window X 1 L) = ⟨[], s'⟩) :
    ep5L_ap s (window X 1 (L + M)) = ep5L_ap s' (window X ((L : ℤ) + 1) (L + M)) := by
  have hseg := seg_split X (show L ≤ L + M by omega)
  push_cast at hseg
  unfold window at h ⊢
  rw [← ep5L_ap_eq, ← ep5L_ap_eq, hseg, ← List.append_assoc]
  rw [← ep5L_ap_eq] at h
  have e1 : ∀ u v : List Sym, reduce (u ++ v) = v.foldl Reduced.step (reduce u) := by
    intro u v; simp [reduce, List.foldl_append]
  rw [e1, h, e1 (s'.map Sym.burger), reduce_burgersW]

/-- Composition: the orders of `r` act on the stack `s`; if every type has enough burgers (orders
of that type plus all `F`'s), no order survives, and the new counts are within `#F` of
`s + #burgers − #orders`. -/
lemma ep5L_comp (s : List Burger) (r : Reduced)
    (hH : cO r .H + cF r ≤ s.count .H) (hC : cO r .C + cF r ≤ s.count .C) :
    (ep5L_ap s r).orders = [] ∧ ∀ b : Burger,
      s.count b + cB r b ≤ (ep5L_ap s r).burgers.count b + cO r b + cF r ∧
      (ep5L_ap s r).burgers.count b + cO r b ≤ s.count b + cB r b := by
  refine ⟨?_, fun b => ?_⟩
  · show (r.orders.foldl Reduced.fill ⟨[], s⟩).orders = []
    exact foldB r.orders ⟨[], s⟩ hH hC
  · have hA := foldA b r.orders ⟨[], s⟩
    have hCc := foldC b r.orders ⟨[], s⟩
    have hle : cO r b ≤ s.count b := by
      rcases burger_cases b with rfl | rfl <;> omega
    simp only [ep5L_ap, List.count_append]
    simp only [cB, cO, cF] at hA hCc hle ⊢
    constructor <;> omega

/-- Parity: `|s · w|` reduced has the parity of `|s| + |w|`. -/
lemma ep5L_parity (s : List Burger) (w : List Sym) :
    Even (s.length + w.length + (ep5L_ap s (reduce w)).orders.length +
      (ep5L_ap s (reduce w)).burgers.length) := by
  have h := Sheffield.Proved.SE.parity_reduce (s.map Sym.burger ++ w)
  rw [ep5L_ap_eq] at h
  simpa [List.length_append, List.length_map] using h

/-- `s` followed by the reversed orders of `s` reduces to `∅`. -/
lemma ep5L_clear (l : List Burger) :
    (l.map Sym.order).foldl Reduced.step ⟨[], l.reverse⟩ = Reduced.empty := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.foldl_cons, List.reverse_cons]
    have : Reduced.step ⟨[], l.reverse ++ [b]⟩ (Sym.order b) = ⟨[], l.reverse⟩ := by
      simp only [Reduced.step, Reduced.fill]
      rw [extractLast_append_last _ _ _ (by cases b <;> rfl)]
    rw [this, ih]

/-- The clearing word: the orders of `s` from the top, then cancelling pairs `H h`. -/
def ep5L_cw (s : List Burger) (N : ℕ) : List Sym :=
  s.reverse.map Sym.order ++ pairsH ((N - s.length) / 2)

lemma ep5L_cw_length {s : List Burger} {N : ℕ} (hs : s.length ≤ N) (hpar : Even (N + s.length)) :
    (ep5L_cw s N).length = N := by
  obtain ⟨k, hk⟩ := hpar
  simp only [ep5L_cw, List.length_append, List.length_map, List.length_reverse, pairsH_length]
  omega

lemma ep5L_cw_flex (s : List Burger) (N : ℕ) : Sym.flex ∉ ep5L_cw s N := by
  simp only [ep5L_cw, List.mem_append, not_or]
  exact ⟨by simp, flex_not_mem_pairsH _⟩

lemma ep5L_cw_clear (s : List Burger) (N : ℕ) :
    ep5L_ap s (reduce (ep5L_cw s N)) = Reduced.empty := by
  rw [← ep5L_ap_eq]
  have e1 : ∀ u v : List Sym, reduce (u ++ v) = v.foldl Reduced.step (reduce u) := by
    intro u v; simp [reduce, List.foldl_append]
  rw [ep5L_cw, ← List.append_assoc, e1, e1, reduce_burgersW]
  have := ep5L_clear s.reverse
  rw [List.reverse_reverse] at this
  rw [this]
  exact foldl_pairsH [] _


/-! ### Measure part: splitting and the base cylinder -/

/-- `F(N,s) = P(s · X(1,N) reduces to ∅)`. -/
def ep5L_F (p : unitInterval) (N : ℕ) (s : List Burger) : ℝ≥0∞ :=
  mu p {X | ep5L_ap s (window X 1 N) = Reduced.empty}

/-- The event that `s · X(1,L)` reduces to the stack `s'`. -/
def ep5L_E1 (s : List Burger) (L : ℕ) (s' : List Burger) : Set Seq :=
  {X | ep5L_ap s (window X 1 L) = ⟨[], s'⟩}

lemma ep5L_E1_meas (s : List Burger) (L : ℕ) (s' : List Burger) :
    MeasurableSet (ep5L_E1 s L s') :=
  (depOn_window (a := 1) (b := (L : ℤ)) (fun r => ep5L_ap s r = ⟨[], s'⟩)).measurableSet

/-- One step of the recursion: by independence of `X(1,L)` and `X(L+1,L+M)`,
`F(L+M,s) ≥ U · P(s · X(1,L) reduces to a stack in S)` if `F(M,·) ≥ U` on `S`. -/
lemma ep5L_step (p : unitInterval) (s : List Burger) (L M : ℕ) (S : Set (List Burger))
    (U : ℝ≥0∞) (hU : ∀ s' ∈ S, U ≤ ep5L_F p M s') :
    U * mu p (⋃ s' ∈ S, ep5L_E1 s L s') ≤ ep5L_F p (L + M) s := by
  have hcount : S.Countable := Set.to_countable S
  set E2 : List Burger → Set Seq := fun s' =>
    {X | (fun n => X (n + (L : ℤ))) ∈ {Y : Seq | ep5L_ap s' (window Y 1 M) = Reduced.empty}}
  have hE2 : ∀ s', MeasurableSet (E2 s') := fun s' =>
    (XA.depOn_translate (c := (L : ℤ)) (depOn_window (a := 1) (b := (M : ℤ))
      (fun r => ep5L_ap s' r = Reduced.empty))).measurableSet
  have hsub : (⋃ s' ∈ S, ep5L_E1 s L s' ∩ E2 s') ⊆
      {X | ep5L_ap s (window X 1 (L + M)) = Reduced.empty} := by
    intro X hX
    simp only [Set.mem_iUnion] at hX
    obtain ⟨s', -, h1, h2⟩ := hX
    simp only [Set.mem_ofPred_eq, ep5L_E1, E2] at h1 h2 ⊢
    rw [ep5L_split X s s' L M h1]
    rw [window_translate] at h2
    have e : window X ((L : ℤ) + 1) ((L : ℤ) + (M : ℤ)) = window X (1 + L) (M + L) := by
      congr 1 <;> ring
    rw [e]; exact h2
  have hind : ∀ s', mu p (ep5L_E1 s L s' ∩ E2 s') = mu p (ep5L_E1 s L s') * ep5L_F p M s' := by
    intro s'
    have h := measure_block_inter p (c := L) (m := M)
      (depOn_window (a := 1) (b := (L : ℤ)) (fun r => ep5L_ap s r = ⟨[], s'⟩))
      (depOn_window (a := 1) (b := (M : ℤ)) (fun r => ep5L_ap s' r = Reduced.empty))
    rw [← ENNReal.toReal_mul] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h
  have hdisj1 : S.PairwiseDisjoint (ep5L_E1 s L) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun X h1 h2 => hab ?_
    have := (show ep5L_ap s (window X 1 L) = ⟨[], a⟩ from h1).symm.trans h2
    simpa using this
  have hdisj : S.PairwiseDisjoint (fun s' => ep5L_E1 s L s' ∩ E2 s') :=
    hdisj1.mono fun _ => Set.inter_subset_left
  calc U * mu p (⋃ s' ∈ S, ep5L_E1 s L s')
      = U * ∑' s' : S, mu p (ep5L_E1 s L s') := by
        rw [measure_biUnion hcount hdisj1 (fun _ _ => ep5L_E1_meas _ _ _)]
    _ = ∑' s' : S, mu p (ep5L_E1 s L s') * U := by
        rw [← ENNReal.tsum_mul_left]; congr 1; ext; ring
    _ ≤ ∑' s' : S, mu p (ep5L_E1 s L s' ∩ E2 s') := tsum_le_tsum fun s' => by
        rw [hind]; gcongr; exact hU s' s'.2
    _ = mu p (⋃ s' ∈ S, ep5L_E1 s L s' ∩ E2 s') :=
        (measure_biUnion hcount hdisj (fun _ _ => (ep5L_E1_meas _ _ _).inter (hE2 _))).symm
    _ ≤ _ := measure_mono hsub

/-- Base: a stack of size `≤ N` with the right parity is cleared by the explicit word. -/
lemma ep5L_base (p : unitInterval) (s : List Burger) (N : ℕ) (hs : s.length ≤ N)
    (hpar : Even (N + s.length)) :
    ENNReal.ofReal (((1 - (p : ℝ)) / 4) ^ N) ≤ ep5L_F p N s := by
  have h := measure_word_ge p (ep5L_cw s N) (ep5L_cw_flex s N)
  rw [ep5L_cw_length hs hpar] at h
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine measure_mono fun X hX => ?_
  simp only [Set.mem_ofPred_eq] at hX ⊢
  rw [window, hX, ep5L_cw_clear]


/-! ### The block event (the paper's `G_{n,k}`) -/

/-- The block predicate for a stack with counts `s` and a block with reduced word `w` of length
`L`: every type has enough burgers in the stack for the block's orders and `F`'s, and the new
count of each type (which lies between `s + #burgers − #orders − #F` and `s + #burgers − #orders`)
is in `[13/16, 19/16]·(δL)^{1/2}`. -/
def ep5L_T (δ : ℝ) (L : ℕ) (s : Burger → ℕ) (w : Reduced) : Prop :=
  ∀ b : Burger, (cO w b : ℝ) + cF w ≤ s b ∧
    13 / 16 * √δ * √(L : ℝ) ≤ (s b : ℝ) + cB w b - cO w b - cF w ∧
    (s b : ℝ) + cB w b - cO w b ≤ 19 / 16 * √δ * √(L : ℝ)

/-- Test functional: the negative part of the path on `[−1,0]` and the distance of `γ(−1)`
to `z`. -/
def ep5L_Nf (z : ℝ × ℝ) (γ : PathT) : ℝ := max (NP rhoN γ) ‖γ tNeg - z‖

lemma ep5L_Nf_cont (z : ℝ × ℝ) : Continuous (ep5L_Nf z) :=
  (continuous_NP rhoN).max (((continuous_eval_const tNeg).sub continuous_const).norm)

lemma ep5L_crd_sub (b : Burger) (x y : ℝ × ℝ) : crd b (x - y) = crd b x - crd b y := by
  cases b <;> rfl

lemma ep5L_abs_crd (b : Burger) (x : ℝ × ℝ) : |crd b x| ≤ ‖x‖ := by
  cases b
  · have := norm_snd_le x; rwa [Real.norm_eq_abs] at this
  · have := norm_fst_le x; rwa [Real.norm_eq_abs] at this

lemma ep5L_crd_diag (b : Burger) (d : ℝ) : crd b (d, d) = d := by cases b <;> rfl

lemma ep5L_crd_pair (b : Burger) (u : Burger → ℝ) : crd b (u .H, u .C) = u b := by
  cases b <;> rfl

/-- Deterministic inclusion: a walk event (read backward from the end of the block) gives the
block predicate, up to `#F`. -/
lemma ep5L_incl {δ : ℝ} (z : ℝ × ℝ) (hz : ∀ b, √δ ≤ crd b z) {L : ℕ} (hL : 1 ≤ L)
    {X : Seq} (hX : ∀ k, Y X k ≠ .flex)
    (hN : ep5L_Nf (z - (√δ, √δ)) (ZnPath L X 1) < √δ / 16)
    (hF : ¬ (√δ / 16 * √(L : ℝ) ≤ (cF (window X (1 - L) (1 - L + L - 1)) : ℝ)))
    (s : Burger → ℕ) (hs : ∀ b, crd b z * √(L : ℝ) ≤ s b ∧ (s b : ℝ) ≤ (crd b z + √δ / 16) * √(L : ℝ)) :
    ep5L_T δ L s (window X (1 - L) 0) := by
  set γ := ZnPath L X 1
  set d := √δ
  set x := √(L : ℝ)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hNP : NP rhoN γ < d / 16 := lt_of_le_of_lt (le_max_left _ _) hN
  have hend : ‖γ tNeg - (z - (d, d))‖ < d / 16 := lt_of_le_of_lt (le_max_right _ _) hN
  rw [win_back] at hF
  push Not at hF
  intro b
  have hg : |crd b (γ tNeg) - (crd b z - d)| < d / 16 := by
    have := (ep5L_abs_crd b _).trans_lt hend
    rwa [ep5L_crd_sub, ep5L_crd_sub, ep5L_crd_diag] at this
  rw [abs_lt] at hg
  have hLL : |(-(L : ℤ))| ≤ L := by simp
  have hdL : (dB X b (-(L : ℤ)) : ℝ) = x * crd b (γ tNeg) := by
    rw [dB_Zn hL hX hLL b, pt_neg hL hLL]
  have hzb := hz b
  obtain ⟨hs1, hs2⟩ := hs b
  -- orders bound
  have hO := cO_le_of_walk hX b (1 - L) L (x * (crd b z - d + 2 * (d / 16)))
    (mul_nonneg hx (by linarith)) (fun k hk => by
      rw [show (1 - L : ℤ) + k - 1 = k - L by ring, show (1 - L : ℤ) - 1 = -L by ring]
      push_cast
      rw [hdL, dB_Zn hL hX (int_pt_neg k L hk) b]
      have h1 := NP_lt_crd hNP ⟨(((k : ℤ) - L : ℤ) : ℝ) / L, mem_Icc_div hL (int_pt_neg k L hk)⟩ b
      rw [rhoN_of_nonpos _ (by
        simp only; push_cast
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [(by exact_mod_cast hk : (k : ℝ) ≤ L)])
          hL0.le)] at h1
      have e1 := mul_le_mul_of_nonneg_left h1.le hx
      have e2 := mul_le_mul_of_nonneg_left hg.2.le hx
      nlinarith)
  rw [win_back] at hO
  have h1 := cO_le_cB_add hX b (1 - L) L
  have h2 := cB_le_cO_add hX b (1 - L) L
  rw [win_back, show (1 - L : ℤ) - 1 = -L by ring, show (1 - L : ℤ) + L - 1 = 0 by ring,
    dB_zero] at h1 h2
  push_cast at h1 h2
  rw [hdL] at h1 h2
  have e2 := mul_le_mul_of_nonneg_left hg.2.le hx
  have e3 := mul_le_mul_of_nonneg_left hg.1.le hx
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith


lemma ep5L_sqrt1024 {δ : ℝ} (hδ : 0 ≤ δ) : √(δ / 1024) = √δ / 32 := by
  rw [Real.sqrt_div hδ, show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

section blockSec

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The Brownian lower bound at one target point, as an integral of the test function. -/
lemma ep5L_bm_pt (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P') (p : unitInterval)
    {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (z' : ℝ × ℝ) (hz' : ∀ b, a ≤ crd b z') (hda : √δ / 32 ≤ a / 2) :
    (P' (Edelta (Bs B) p (δ / 1024) ∩
        {ω | ‖Zlimit (Bs B) p 1 ω one11 - z'‖ ≤ √(δ / 1024)})).toReal ≤
      ∫ ω, Phi (ep5L_Nf_cont z') tNeg (√δ / 16) (a / 8) (Zlimit B p 1 ω) ∂P' := by
  have hd : 0 < √δ := Real.sqrt_pos.2 hδ
  have ha : 0 < a := by linarith
  refine integral_Phi_ge _ tNeg (by positivity) (by positivity) B hB p _
    ((Zlimit_neg B hB p).mono fun ω hneg hω => ?_)
  obtain ⟨hE, hZ⟩ := hω
  simp only [Edelta, Set.mem_ofPred_eq] at hE hZ
  rw [ep5L_sqrt1024 hδ.le] at hE hZ
  have hrep : ∀ t : Set.Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 →
      Zlimit B p 1 ω t = Zlimit (Bs B) p 1 ω ⟨-(t : ℝ), neg_mem⟩ := by
    intro t ht
    rw [← hneg _ (by simp only; linarith)]
    congr 1; apply Subtype.ext; simp only [neg_neg]
  have hone : Zlimit B p 1 ω tNeg = Zlimit (Bs B) p 1 ω one11 := by
    rw [hrep tNeg (by simp [tNeg])]; congr 1
  have hcrd : ∀ b, |crd b (Zlimit B p 1 ω tNeg) - crd b z'| ≤ √δ / 32 := by
    intro b
    rw [← ep5L_crd_sub, hone]
    exact (ep5L_abs_crd b _).trans hZ
  refine ⟨max_le ?_ ?_, ?_, ?_⟩
  · refine (NP_le (c := √δ / 32) (by positivity) fun t => ?_).trans (by linarith)
    have hle : ((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ) ≤ 0 := min_le_right _ _
    rw [hrep _ hle]
    exact hE ⟨-((rhoN t : Set.Icc (-1 : ℝ) 1) : ℝ), neg_mem⟩ (by simp only; linarith)
  · rw [hone]; linarith
  · have := abs_le.1 (hcrd .H); have := hz' .H; simp only [crd] at *; linarith
  · have := abs_le.1 (hcrd .C); have := hz' .C; simp only [crd] at *; linarith


/-- The block set for one net point `z`: the block predicate holds for every starting count
`s` with `z ≤ s/√L ≤ z + √δ/16` coordinatewise. -/
def ep5L_S (δ : ℝ) (z : ℝ × ℝ) (L : ℕ) : Set Seq :=
  {X | (fun r => ∀ s : Burger → ℕ, (∀ b, crd b z * √(L : ℝ) ≤ s b ∧
      (s b : ℝ) ≤ (crd b z + √δ / 16) * √(L : ℝ)) → ep5L_T δ L s r) (window X (1 - L) 0)}

/-- One net point. -/
lemma ep5L_block_pt (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval)
    (hp : (p : ℝ) < 1 / 2) {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (z : ℝ × ℝ)
    (hz' : ∀ b, a ≤ crd b z - √δ) (hda : √δ / 32 ≤ a / 2) {v : ℝ} (hv : 0 < v)
    (hP : v ≤ (P' (Edelta (Bs B) p (δ / 1024) ∩
        {ω | ‖Zlimit (Bs B) p 1 ω one11 - (z - (√δ, √δ))‖ ≤ √(δ / 1024)})).toReal) :
    ∀ᶠ L in atTop, v / 2 ≤ (mu p (ep5L_S δ z L)).toReal := by
  have hd : 0 < √δ := Real.sqrt_pos.2 hδ
  have ha : 0 < a := by linarith
  have hz'' : ∀ b, a ≤ crd b (z - (√δ, √δ)) := fun b => by
    rw [ep5L_crd_sub, ep5L_crd_diag]; exact hz' b
  refine block_of_limit p hp B hB hind (ep5L_Nf_cont (z - (√δ, √δ))) tNeg (η := √δ / 16)
    (κ := a / 8) (by positivity) (by positivity) (ep5L_S δ z)
    (fun L => (depOn_window (a := 1 - L) (b := 0) (fun r => ∀ s : Burger → ℕ,
      (∀ b, crd b z * √(L : ℝ) ≤ s b ∧ (s b : ℝ) ≤ (crd b z + √δ / 16) * √(L : ℝ)) →
        ep5L_T δ L s r)).measurableSet) (fun L => 1 - L) ?_ hv
    (hP.trans (ep5L_bm_pt B hB p hδ _ hz'' hda))
  filter_upwards [eventually_ge_atTop 1] with L hL
  filter_upwards [ae_noflex p] with X hX hΦ hbad
  rw [Phi_apply] at hΦ
  obtain ⟨hNf, -⟩ := PhiF_pos_crd (by positivity) (by positivity) hΦ
  intro s hs
  exact ep5L_incl z (fun b => by linarith [hz' b]) hL hX hNf hbad s hs


/-- **Block estimate** (the paper's `P(G_{n,k} | past) ≥ q δ^{μ+1}`), uniformly over the starting
counts `s ∈ [C⁻¹√L, 2C√L]²`: from Lemma `prop-bm-point-asymp` (`bm_point_asymp`, applied to the
backward-read block, i.e. to `B ∘ σ`), Sheffield's Theorem 2.5 (`block_of_limit`) and a finite net
of starting points. The constant `b` does not depend on `δ`. -/
theorem ep5L_block (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (hM : Imported.ZMarkovHeatKernel)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P') (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp : (p : ℝ) < 1 / 2) {C : ℝ} (hC : 2 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ L : ℕ in atTop,
      ∀ s : Burger → ℕ, (∀ b', C⁻¹ * √(L : ℝ) ≤ s b' ∧ (s b' : ℝ) ≤ 2 * C * √(L : ℝ)) →
        b * δ ^ (coneMu p + 1) ≤ (mu p {X | ep5L_T δ L s (window X (1 - L) 0)}).toReal := by
  obtain ⟨c, δ₁, hc, hδ₁, hpt⟩ := bm_point_asymp Shi Shi2 hM P' (Bs B) (hB_s hB) (hind_s hind)
    p hp0 hp (C := 2 * C) (by linarith)
  set μ := coneMu p
  have hC0 : 0 < C := by linarith
  refine ⟨min 1 (c * (1 / 1024) ^ (μ + 1) / 2), lt_min one_pos (by positivity), min_le_left _ _,
    min (1024 * δ₁) (1 / (4 * C ^ 2)), lt_min (by positivity) (by positivity),
    fun δ hδ hlt => ?_⟩
  have hδ1 : δ / 1024 < δ₁ := by have := lt_of_lt_of_le hlt (min_le_left _ _); linarith
  have hδC : δ < 1 / (4 * C ^ 2) := lt_of_lt_of_le hlt (min_le_right _ _)
  set d := √δ with hd_def
  have hd : 0 < d := Real.sqrt_pos.2 hδ
  have hdC : d ≤ 1 / (2 * C) := by
    rw [show 1 / (2 * C) = √((1 / (2 * C)) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [show (1 / (2 * C)) ^ 2 = 1 / (4 * C ^ 2) by field_simp; ring]
    exact hδC.le
  set ρ := d / 16 with hρ_def
  have hρ : 0 < ρ := by positivity
  set a := C⁻¹ with ha_def
  have ha : 0 < a := by positivity
  have ha2 : a = 2 * (1 / (2 * C)) := by rw [ha_def]; field_simp
  set K := ⌈2 * C / ρ⌉₊
  set zz : ℕ × ℕ → ℝ × ℝ := fun ij => (a + ij.1 * ρ, a + ij.2 * ρ) with hzz
  set v := c * (δ / 1024) ^ (μ + 1) with hv_def
  have hv : 0 < v := by positivity
  have hall : ∀ᶠ L in atTop, ∀ ij ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
      (zz ij - (d, d) ∈ boxC (2 * C)) → v / 2 ≤ (mu p (ep5L_S δ (zz ij) L)).toReal := by
    rw [Filter.eventually_all_finset]
    intro ij _
    by_cases hbox : zz ij - (d, d) ∈ boxC (2 * C)
    · have hz' : ∀ b, 1 / (2 * C) ≤ crd b (zz ij) - d := by
        intro b
        rw [← ep5L_crd_diag b d, ← ep5L_crd_sub]
        cases b
        · exact hbox.2.1
        · exact hbox.1.1
      filter_upwards [ep5L_block_pt B hB hind p hp hδ (zz ij) hz' (by linarith) hv
        (hpt (δ / 1024) (by positivity) hδ1 _ hbox)] with L hL _ using hL
    · exact Filter.Eventually.of_forall fun L h => absurd h hbox
  filter_upwards [hall, eventually_ge_atTop 1] with L hL hL1 s hs
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  set x := √(L : ℝ)
  have hx : 0 < x := Real.sqrt_pos.2 hL0
  set idx : Burger → ℕ := fun b => ⌊((s b : ℝ) / x - a) / ρ⌋₊ with hidx_def
  have hidx : ∀ b, a + idx b * ρ ≤ (s b : ℝ) / x ∧ (s b : ℝ) / x ≤ a + idx b * ρ + ρ ∧
      idx b ≤ K := by
    intro b
    obtain ⟨hs1, hs2⟩ := hs b
    have h1 : a ≤ (s b : ℝ) / x := by rw [le_div_iff₀ hx]; linarith
    have h2 : (s b : ℝ) / x ≤ 2 * C := by rw [div_le_iff₀ hx]; linarith
    have ht : 0 ≤ ((s b : ℝ) / x - a) / ρ := div_nonneg (by linarith) hρ.le
    have hf1 := Nat.floor_le ht
    have hf2 := Nat.lt_floor_add_one (((s b : ℝ) / x - a) / ρ)
    rw [le_div_iff₀ hρ] at hf1
    rw [div_lt_iff₀ hρ] at hf2
    refine ⟨by simp only [idx]; linarith, by simp only [idx]; linarith, ?_⟩
    have : (idx b : ℝ) ≤ K := by
      refine le_trans ?_ (Nat.le_ceil _)
      refine (Nat.floor_le ht).trans ?_
      exact div_le_div_of_nonneg_right (by linarith) hρ.le
    exact_mod_cast this
  set ij : ℕ × ℕ := (idx .H, idx .C)
  have hcrd : ∀ b, crd b (zz ij) = a + idx b * ρ := fun b =>
    ep5L_crd_pair b (fun b => a + idx b * ρ)
  have hmem : ij ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1) := by
    simp only [Finset.mem_product, Finset.mem_range, ij]
    exact ⟨Nat.lt_succ_of_le (hidx .H).2.2, Nat.lt_succ_of_le (hidx .C).2.2⟩
  have hbox : zz ij - (d, d) ∈ boxC (2 * C) := by
    have hb : ∀ b, 1 / (2 * C) ≤ crd b (zz ij - (d, d)) ∧ crd b (zz ij - (d, d)) ≤ 2 * C := by
      intro b
      rw [ep5L_crd_sub, ep5L_crd_diag, hcrd]
      have h2 : (s b : ℝ) / x ≤ 2 * C := by rw [div_le_iff₀ hx]; linarith [(hs b).2]
      have := hidx b
      have : (0 : ℝ) ≤ idx b * ρ := by positivity
      constructor <;> nlinarith
    exact ⟨⟨(hb .H).1, (hb .H).2⟩, ⟨(hb .C).1, (hb .C).2⟩⟩
  have hS := hL ij hmem hbox
  have hsub : ep5L_S δ (zz ij) L ⊆ {X | ep5L_T δ L s (window X (1 - L) 0)} := by
    intro X hX
    refine hX s fun b => ?_
    rw [hcrd]
    obtain ⟨h1, h2, -⟩ := hidx b
    exact ⟨by rw [← le_div_iff₀ hx]; exact h1, by rw [← div_le_iff₀ hx]; linarith⟩
  have hvb : min 1 (c * (1 / 1024) ^ (μ + 1) / 2) * δ ^ (μ + 1) ≤ v / 2 := by
    rw [hv_def, show δ / 1024 = (1 / 1024) * δ by ring, Real.mul_rpow (by norm_num) hδ.le]
    have := min_le_right 1 (c * (1 / 1024) ^ (μ + 1) / 2)
    have hpos : 0 ≤ δ ^ (μ + 1) := by positivity
    nlinarith
  exact hvb.trans (hS.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)))

end blockSec


/-! ### The recursion -/

/-- Stacks with `C⁻¹√N ≤ #H, #C ≤ C√N` and the parity of `N`. -/
def ep5L_box (C : ℝ) (N : ℕ) : Set (List Burger) :=
  {s | (∀ b, C⁻¹ * √(N : ℝ) ≤ s.count b ∧ (s.count b : ℝ) ≤ C * √(N : ℝ)) ∧ Even (N + s.length)}

lemma ep5L_len (s : List Burger) : s.length = s.count .H + s.count .C :=
  burgers_length_eq ⟨[], s⟩

lemma ep5L_seg_len (X : Seq) (L : ℕ) : (Sheffield.segment X 1 L).length = L := by
  simp [Sheffield.segment]

lemma ep5L_sq_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v :=
  le_of_sq_le' hu hv h

/-- The deterministic content of one recursion step: the block predicate leads to a stack in
`box C M`. -/
lemma ep5L_T_box {C δ : ℝ} (hC : 2 ≤ C) (hδ : 0 < δ) {N M L : ℕ} (hNLM : N = L + M)
    (hM1 : δ * L / 2 ≤ M) (hM2 : (M : ℝ) ≤ 2 * δ * L) (s : List Burger) (hpar : Even (N + s.length))
    (X : Seq) (hT : ep5L_T δ L (fun b => s.count b) (window X 1 L)) :
    X ∈ ⋃ s' ∈ ep5L_box C M, ep5L_E1 s L s' := by
  set r := window X 1 L
  have hH := hT .H
  have hC' := hT .C
  obtain ⟨hord, hcnt⟩ := ep5L_comp s r (by exact_mod_cast hH.1) (by exact_mod_cast hC'.1)
  set s' := (ep5L_ap s r).burgers
  have hE : ep5L_ap s r = ⟨[], s'⟩ := by
    rw [← hord]
  simp only [Set.mem_iUnion]
  refine ⟨s', ⟨fun b => ?_, ?_⟩, hE⟩
  · obtain ⟨-, h2, h3⟩ := hT b
    obtain ⟨k1, k2⟩ := hcnt b
    have k1' : ((s.count b : ℕ) : ℝ) + cB r b ≤ s'.count b + cO r b + cF r := by exact_mod_cast k1
    have k2' : (s'.count b : ℝ) + cO r b ≤ s.count b + cB r b := by exact_mod_cast k2
    have hC0 : 0 < C := by linarith
    have hsL := Real.sqrt_nonneg (L : ℝ)
    have hsd := Real.sqrt_nonneg δ
    have hsM := Real.sqrt_nonneg (M : ℝ)
    constructor
    · have : C⁻¹ * √(M : ℝ) ≤ 13 / 16 * √δ * √(L : ℝ) := by
        refine ep5L_sq_le (by positivity) (by positivity) ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ.le,
          Real.sq_sqrt (by positivity), inv_pow]
        have hC2 : (C ^ 2)⁻¹ ≤ 1 / 4 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
        have hM0 : (0 : ℝ) ≤ M := by positivity
        have h1 := mul_le_mul_of_nonneg_left hC2 hM0
        linarith
      linarith
    · have : 19 / 16 * √δ * √(L : ℝ) ≤ C * √(M : ℝ) := by
        refine ep5L_sq_le (by positivity) (by positivity) ?_
        simp only [mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hC2 : 4 ≤ C ^ 2 := by nlinarith
        have h1 := mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
        linarith
      linarith
  · have h := ep5L_parity s (Sheffield.segment X 1 L)
    rw [ep5L_seg_len] at h
    change Even (s.length + L + (ep5L_ap s r).orders.length + s'.length) at h
    rw [hord, List.length_nil, add_zero] at h
    rw [Nat.even_iff] at h hpar ⊢
    omega


/-- `δ^λ M^{−λ} ≥ N^{−λ}` for `0 < M ≤ δN`. -/
lemma ep5L_key {δ lam : ℝ} (hδ0 : 0 < δ) (hlam : 0 ≤ lam) {N M : ℕ} (hM0 : (0 : ℝ) < M)
    (hN0 : (0 : ℝ) < N) (hMle : (M : ℝ) ≤ δ * N) :
    (N : ℝ) ^ (-lam) ≤ δ ^ lam * (M : ℝ) ^ (-lam) := by
  rw [Real.rpow_neg hN0.le, Real.rpow_neg hM0.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hM0 _), ← div_eq_inv_mul,
    div_le_iff₀ (Real.rpow_pos_of_pos hN0 _), ← Real.mul_rpow hδ0.le hN0.le]
  exact Real.rpow_le_rpow hM0.le hMle hlam

/-- **The recursion.** From the block estimate `P(G) ≥ b δ^{μ+1} = δ^λ` (for blocks of length
`≥ L₀`), `F(N,s) ≥ q N^{−λ}` for every stack `s ∈ box C N`, `N ≥ N₀`. -/
theorem ep5L_rec (p : unitInterval) (hp : (p : ℝ) < 1 / 2) {C δ b lam : ℝ} (hC : 2 ≤ C)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hlam : 0 ≤ lam) (hpow : δ ^ lam = b * δ ^ (coneMu p + 1))
    (L₀ : ℕ)
    (hblk : ∀ L, L₀ ≤ L → ∀ s : Burger → ℕ,
      (∀ b', C⁻¹ * √(L : ℝ) ≤ s b' ∧ (s b' : ℝ) ≤ 2 * C * √(L : ℝ)) →
        b * δ ^ (coneMu p + 1) ≤ (mu p {X | ep5L_T δ L s (window X (1 - L) 0)}).toReal) :
    ∃ q : ℝ, 0 < q ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ s ∈ ep5L_box C N,
      ENNReal.ofReal (q * (N : ℝ) ^ (-lam)) ≤ ep5L_F p N s := by
  set N₀ := ⌈4 * C ^ 2⌉₊ + 1 with hN₀
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((N₀ + 2) / δ + 2 * L₀)
  have hq0 : 0 < (1 - (p : ℝ)) / 4 := by linarith
  have hq1 : (1 - (p : ℝ)) / 4 ≤ 1 := by linarith [p.2.1]
  set q := ((1 - (p : ℝ)) / 4) ^ N₂
  have hq : 0 < q := by positivity
  have hC0 : 0 < C := by linarith
  refine ⟨q, hq, N₀, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN s hs
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  by_cases hNN : N < N₂
  · have hlen : s.length ≤ N := by
      have h4 : 4 * C ^ 2 ≤ N :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 * C ^ 2⌉₊ ≤ N by omega))
      have hsN := Real.sqrt_nonneg (N : ℝ)
      have hsq : 2 * C ≤ √(N : ℝ) := by
        refine ep5L_sq_le (by positivity) hsN ?_
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith
      have hl : (s.length : ℝ) ≤ N := by
        rw [ep5L_len]; push_cast
        have e1 := (hs.1 .H).2
        have e2 := (hs.1 .C).2
        have e3 := mul_le_mul_of_nonneg_right hsq hsN
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at e3
        linarith
      exact_mod_cast hl
    refine le_trans ?_ (ep5L_base p s N hlen hs.2)
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ (-lam) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
    have h2 : q ≤ ((1 - (p : ℝ)) / 4) ^ N := pow_le_pow_of_le_one hq0.le hq1 hNN.le
    have h3 := mul_le_mul_of_nonneg_left h1 hq.le
    linarith
  · push Not at hNN
    set M := ⌊δ * N⌋₊ with hM_def
    have hN' : (N₂ : ℝ) ≤ N := by exact_mod_cast hNN
    have hpos1 : (0 : ℝ) ≤ (N₀ + 2) / δ := by positivity
    have hpos2 : (0 : ℝ) ≤ 2 * L₀ := by positivity
    have hδN : (N₀ : ℝ) + 2 ≤ δ * N := by
      have : (N₀ + 2) / δ < N := by linarith
      rw [div_lt_iff₀ hδ] at this; linarith
    have h2 : 2 ≤ δ * N := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    obtain ⟨hM1, hMN, hML, hNL, hLN⟩ := floor_facts hδ hδ2 h2
    have hMle : (M : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have hMlt : M < N := by
      have : (M : ℝ) < N := by nlinarith
      exact_mod_cast this
    have hMN0 : N₀ ≤ M := Nat.le_floor (by linarith)
    set L := N - M with hL_def
    have hNLM : N = L + M := by omega
    have hL₀ : L₀ ≤ L := by
      have : (L₀ : ℝ) ≤ L := by linarith
      exact_mod_cast this
    have hM2 : (M : ℝ) ≤ 2 * δ * L := by nlinarith
    have IH := ih M hMlt hMN0
    have hstep := ep5L_step p s L M (ep5L_box C M) _ IH
    rw [← hNLM] at hstep
    have hsub : {X | ep5L_T δ L (fun b => s.count b) (window X 1 L)} ⊆
        ⋃ s' ∈ ep5L_box C M, ep5L_E1 s L s' :=
      fun X hX => ep5L_T_box hC hδ hNLM hML hM2 s hs.2 X hX
    have hT : ENNReal.ofReal (δ ^ lam) ≤
        mu p {X | ep5L_T δ L (fun b => s.count b) (window X 1 L)} := by
      have hsh := measure_window_shift (p := p) (ep5L_T δ L (fun b => s.count b)) (1 - L) 0 L
      rw [show (1 - L : ℤ) + L = 1 by ring, show (0 : ℤ) + L = L by ring] at hsh
      rw [hsh, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), hpow]
      refine hblk L hL₀ _ fun b' => ?_
      obtain ⟨e1, e2⟩ := hs.1 b'
      have hsL := Real.sqrt_nonneg (L : ℝ)
      have hLN' : √(L : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ N by omega))
      have hNL' : √(N : ℝ) ≤ 2 * √(L : ℝ) := by
        refine ep5L_sq_le (Real.sqrt_nonneg _) (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
        linarith
      have hCi : 0 ≤ C⁻¹ := by positivity
      constructor
      · exact (mul_le_mul_of_nonneg_left hLN' hCi).trans e1
      · have := mul_le_mul_of_nonneg_left hNL' hC0.le
        linarith
    calc ENNReal.ofReal (q * (N : ℝ) ^ (-lam))
        ≤ ENNReal.ofReal (q * (M : ℝ) ^ (-lam)) * ENNReal.ofReal (δ ^ lam) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (ep5L_key hδ hlam hM0 hN0 hMle) hq.le
          linarith
      _ ≤ ENNReal.ofReal (q * (M : ℝ) ^ (-lam)) * mu p (⋃ s' ∈ ep5L_box C M, ep5L_E1 s L s') := by
          gcongr; exact hT.trans (measure_mono hsub)
      _ ≤ _ := hstep


/-! ### Assembly -/

/-- `R_n^*(C)` leaves a stack in `box C n`. -/
lemma ep5L_RB_sub (C : ℝ) (n : ℕ) : RB C n ⊆ ⋃ s' ∈ ep5L_box C n, ep5L_E1 [] n s' := by
  intro X hX
  obtain ⟨hord, hlow, hlen⟩ := hX
  set r := window X 1 n
  simp only [Set.mem_iUnion]
  refine ⟨r.burgers, ⟨fun b => ⟨hlow b, ?_⟩, ?_⟩, ?_⟩
  · exact le_trans (by exact_mod_cast List.count_le_length) hlen
  · have h := Sheffield.Proved.SE.parity_reduce (Sheffield.segment X 1 n)
    rw [ep5L_seg_len] at h
    change Even (n + r.orders.length + r.burgers.length) at h
    rwa [hord, List.length_nil, add_zero] at h
  · show ep5L_ap [] r = ⟨[], r.burgers⟩
    rw [ep5L_ap_nil, ← hord]

/-- **Theorem `thm-empty-prob`, lower bound**: `P(X(1,2n) = ∅) ≥ n^{−1−2μ−ε}` for all large `n`.

Premises: Sheffield's Theorem 2.5 with Skorokhod coupling (`SheffieldCoupling`, used only to
obtain the Brownian motions), Shimura's cone estimates (`Shimura43`, `Shimura2`, through GMS
Lemma 3.3 = `X_asymp_RStar` and `bm_point_asymp`) and `ZMarkovHeatKernel` (through
`bm_point_asymp`). -/
theorem ep5_lower (hSC : Imported.SheffieldCoupling) (Shi : Imported.Shimura43)
    (Shi2 : Imported.Shimura2) (hM : Imported.ZMarkovHeatKernel) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) : ep5_LowerStmt p := by
  obtain ⟨Cp⟩ := hSC p hp0 hp
  set μ := coneMu p
  have hμ : 0 ≤ μ := coneMu_nonneg
  obtain ⟨C₀, -, hR⟩ := X_asymp_RStar Shi Shi2 Cp.B Cp.hB Cp.hind p hp0 hp
  set C := max C₀ 2
  have hC : 2 ≤ C := le_max_right _ _
  obtain ⟨b, hb, hb1, δ₀, hδ₀, hblk⟩ := ep5L_block Shi Shi2 hM Cp.B Cp.hB Cp.hind p hp0 hp hC
  intro ε hε
  set ε' := ε / 3
  have hε' : 0 < ε' := by positivity
  set δ := min (δ₀ / 2) (min (1 / 2) (b ^ (1 / ε')))
  have hbe : 0 < b ^ (1 / ε') := Real.rpow_pos_of_pos hb _
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) hbe)
  have hδlt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b ^ (1 / ε') := (min_le_right _ _).trans (min_le_right _ _)
  have hδ1 : δ < 1 := by linarith
  obtain ⟨hpow, hlam0, hlamε⟩ := exponent (μ := μ + 1) hb hb1 hδ0 hδ1 hε' hδb
  set lam := μ + 1 + Real.log b / Real.log δ
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hblk δ hδ0 hδlt)
  obtain ⟨q, hq, N₀, hrec⟩ :=
    ep5L_rec p hp hC hδ0 hδ2 (by linarith) hpow L₀ (fun L hL s hs => hL₀ L hL s hs)
  obtain ⟨c, hc, hRc⟩ := hR C (le_max_left _ _) ε' hε'
  -- `n^{−ε'} ≤ q c` eventually
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ε') ≤ q * c := by
    have h := (tendsto_rpow_neg_atTop hε').comp tendsto_natCast_atTop_atTop
    exact h.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall.and (hRc.and (eventually_ge_atTop (max N₀ 1))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  -- the measure bound
  have hstep := ep5L_step p [] n n (ep5L_box C n) _ (hrec n ((le_max_left _ _).trans h3))
  have hE : ep5L_F p (n + n) [] = mu p (EmptyEvent n) := by
    unfold ep5L_F EmptyEvent
    congr 1; ext X
    simp only [Set.mem_ofPred_eq, ep5L_ap_nil]
    rw [show ((n + n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring]
  rw [hE] at hstep
  have hRB : ENNReal.ofReal (c * (n : ℝ) ^ (-μ - ε')) ≤
      mu p (⋃ s' ∈ ep5L_box C n, ep5L_E1 [] n s') :=
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 h2).trans
      (measure_mono (ep5L_RB_sub C n))
  have hfin : ENNReal.ofReal (q * (n : ℝ) ^ (-lam) * (c * (n : ℝ) ^ (-μ - ε'))) ≤
      mu p (EmptyEvent n) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (by gcongr : ENNReal.ofReal (q * (n : ℝ) ^ (-lam)) * ENNReal.ofReal (c * (n : ℝ) ^ (-μ - ε'))
      ≤ ENNReal.ofReal (q * (n : ℝ) ^ (-lam)) * mu p (⋃ s' ∈ ep5L_box C n, ep5L_E1 [] n s')).trans
      hstep
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hfin
  have e1 : (n : ℝ) ^ (-1 - 2 * μ - ε) = (n : ℝ) ^ (-ε') * (n : ℝ) ^ (-1 - 2 * μ - 2 * ε') := by
    rw [← Real.rpow_add hn0]; congr 1; simp only [ε']; ring
  have e2 : (n : ℝ) ^ (-1 - 2 * μ - 2 * ε') ≤ (n : ℝ) ^ (-lam) * (n : ℝ) ^ (-μ - ε') := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hpos : 0 ≤ (n : ℝ) ^ (-1 - 2 * μ - 2 * ε') := by positivity
  calc (n : ℝ) ^ (-1 - 2 * coneMu p - ε) = (n : ℝ) ^ (-ε') * (n : ℝ) ^ (-1 - 2 * μ - 2 * ε') := e1
    _ ≤ (q * c) * ((n : ℝ) ^ (-lam) * (n : ℝ) ^ (-μ - ε')) := by
        gcongr
    _ = q * (n : ℝ) ^ (-lam) * (c * (n : ℝ) ^ (-μ - ε')) := by ring
    _ ≤ _ := hreal

end ep5Lower

end ep5PartLower

section ep5PartReduced
/-! ## Lemma `prop-reduced-empty-event-prob` — proof (declarations prefixed `ep5R_`)

### Main results
* `ep5_reduced` : `ep5R_ReducedStmt' p`, the lemma with the **corrected** level exponents
  (`ep5R_E'`, see below).
* `ep5R_reduced_orig` : the skeleton statement `ep5_ReducedStmt` at every level `k` with
  `k = 0` or `2ξ^k < 1`.
* `ep5R_Ek_one_empty`, `ep5R_not_orig` : the skeleton statement itself is false. For every
  admissible parameter choice the skeleton's `E_n^1` is empty for `n ≥ 2`, so
  `ep5_ReducedStmt p ∧ ep5_LowerStmt p → False`.
* `ep5R_level` (levels `k ≥ 1`, general exponent `a`) and `ep5R_zero` (`k = 0`), in eventual
  `o^∞` form (`ep5R_Neg`).

Premises: only `Imported.Shimura43`, `Imported.Shimura2`, `Imported.BMSupport` and
`Imported.SheffieldCoupling`, all through `FewFH.few_F_H'` and `NoTube.no_tube`. Sheffield's
Lemma 3.13 enters through `wordlength_back`. No new `Imported` premise.

### PAPER ERROR: the level exponents for `k ≥ 1`
`μ' = π/(2(π+θ))` with `θ = arctan(·) ∈ (−π/2, π/2)`, so `μ' > 1/3` (`ep5R_coneMu'_gt_third`).
Hence `ξ > 2ν > 2μ' > 2/3`, and `n^{2ξ} > n`. So condition 1 of `E_n^1` (`N_n^1 ≤ 2n − 2n^{2ξ}`)
is impossible. More generally it is impossible at every level with `2ξ^k > 1`. The windows of length
`n^{2ξ^k}` do not fit in `[0, 2n]`, and the upper-bound telescoping
(`P(E^1 | E^0) ≤ n^{−2(1+μ)(1/2 − ξ)}`) would not decay either. The consistent reading is that
level `k` has orders of size `n^{ξ^k/2}`, matching `n^{1/2} = n^{ξ^0/2}` at `k = 0`. The time window
is then `n^{ξ^k}` and the `F`-bound `n^{νξ^k} = (n^{ξ^k/2})^{2ν}`. With this reading every
paper step goes through: `νξ^{k−1} < ξ^k/2` iff `2ν < ξ`, and the telescoping gives
`n^{−1−2μ+(1+μ)ξ^𝕜}`.
**Fix:** `ep5R_E'` uses the level-generic `ep5R_Ekl ν a ζ n` (`ep5_Ek ν ξ ζ k n =
ep5R_Ekl ν (ξ^k) ζ n` by `rfl`) at `a = ξ^k/2`. The skeleton definitions are not modified.

### Route (all union bounds; no conditioning)
Throughout, `X(−2n,−1) = ∅` gives the following for `j ≤ 2n` (`ep5R_emp_*`):
* `X(−j,−1)` has no burgers;
* `#orders(X(−j,−1)) ≤ |X(−2n,−j−1)|`;
* `d_b(X(−j,−1)) = −N_{b-ord}`;
* `|d_b(X(−j,−i−1))| ≤ N_{b-ord}(X(−j,−1)) + N_{b-ord}(X(−i,−1)) + N_F(X(−i,−1))`
  (`ep5R_concat_d`).

The bad events are:
* `ep5R_Bw β δ`: some block `X(−2n,−i−1)` of length `≤ 3n^{2β}` is longer than `n^{β+δ}`
  (Lemma 3.13 plus a union bound over `i`);
* `ep5R_BF ν' η`: the `eqn-few-F-H'` event at horizon `2n`;
* `ep5R_BT β ζ`: the word read backward from some `−i−1`, `i ≤ 2n`, stays in the tube
  `G_ℓ(4n^{β−ζ})` with `ℓ = ⌊n^{2β}/8⌋`. This uses `no_tube` and a union bound over `i`. Here
  `ℓ/r² ≍ n^{2ζ}`.

The case split on `K` (cond. 1 for `K`, the paper's `K̃` argument) is the deterministic
`ep5R_core`. Suppose `N_{H-ord} < R` or `N_{C-ord} < R` throughout `[j0, j0+2ℓ]`, and `F ≤ Φ`
there. Then from some `i ∈ [j0, j0+ℓ]` the word stays in the tube of radius `2R+1+Φ`. Either one
coordinate stays below `R`, or at the first time the other one drops below `R` both are
`≤ R+1` (one-step bound `ep5R_step`). This replaces the paper's `K̃_n^k` and its second tube
step. For `k = 0`, `no_tube` and `few_F_H'` replace GMS Cor. 6.2, with
`N_{H-ord} ≤ |X(−2n,−j−1)| ≤ n^{1/2+ζ}`.
Parameters: `ν₁ = (a−ζ)/(2(a+2ζ))` and `ν₂ = νa/(a+2ζ)` (the paper's `ν_ζ`), both `> μ'`
because `10ζ ≤ (ν−μ')a`. This follows from the paper's `ζ < (ν−μ')ν^𝕜/100`.
-/


/-! ### Deterministic facts on reduced words -/

lemma ep5R_blen (l : List Burger) : l.length = l.count .H + l.count .C := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp [ih] <;> omega

/-- Invariants of folding orders `os` over a reduced word `s` with `fill`. -/
lemma ep5R_fold (b : Burger) (os : List Demand) : ∀ s : Reduced,
    (os.foldl Reduced.fill s).orders.length + s.burgers.length =
        s.orders.length + (os.foldl Reduced.fill s).burgers.length + os.length ∧
    cO (os.foldl Reduced.fill s) b ≤ cO s b + os.count (.ord b) ∧
    ((cB (os.foldl Reduced.fill s) b : ℤ) - cO (os.foldl Reduced.fill s) b ≤
        (cB s b : ℤ) - cO s b - os.count (.ord b)) ∧
    ((cB s b : ℤ) - cO s b - os.count (.ord b) - os.count .flex ≤
        (cB (os.foldl Reduced.fill s) b : ℤ) - cO (os.foldl Reduced.fill s) b) := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    obtain ⟨h1, h2, h3, h4⟩ := ih (s.fill o)
    simp only [List.foldl_cons, List.length_cons, List.count_cons, beq_iff_eq]
    rcases XA.fill_cases s o with ⟨y, hy, hord, hc⟩ | ⟨h0, hord, hbur⟩
    · have hlen : s.burgers.length = (s.fill o).burgers.length + 1 := by
        rw [ep5R_blen s.burgers, ep5R_blen (s.fill o).burgers]
        have e1 := hc .H; have e2 := hc .C
        simp only [cB] at e1 e2
        cases y <;> simp at e1 e2 <;> omega
      have hcO : cO (s.fill o) b = cO s b := by simp [cO, hord]
      have hb := hc b
      have hl : (s.fill o).orders.length = s.orders.length := by rw [hord]
      rcases o with b' | _
      · rw [(XA.fills_ord b' y).1 hy] at hb
        by_cases hbb : b' = b
        · subst hbb
          simp only [ite_true] at hb ⊢
          refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> omega
        · simp only [hbb, ite_false, add_zero] at hb ⊢
          have : (Demand.ord b' = Demand.ord b) ↔ False := by simp [hbb]
          simp only [this, ite_false, add_zero]
          refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> omega
      · have : (Demand.flex = Demand.ord b) ↔ False := by simp
        simp only [this, ite_false, ite_true, add_zero]
        refine ⟨by omega, by omega, ?_, ?_⟩ <;> split_ifs at hb <;> push_cast <;> omega
    · have hl : (s.fill o).orders.length = s.orders.length + 1 := by rw [hord]; simp
      have hbl : (s.fill o).burgers.length = s.burgers.length := by rw [hbur]
      have hcB : cB (s.fill o) b = cB s b := by simp [cB, hbur]
      have hcO : cO (s.fill o) b = cO s b + (if o = .ord b then 1 else 0) := by
        simp only [cO, hord, List.count_append, List.count_singleton]
        split_ifs with h1 h2 h2 <;> simp_all
      rcases o with b' | _
      · by_cases hbb : b' = b
        · subst hbb
          simp only [ite_true] at hcO ⊢
          refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> omega
        · have : (Demand.ord b' = Demand.ord b) ↔ False := by simp [hbb]
          simp only [this, ite_false, add_zero] at hcO ⊢
          refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> omega
      · have : (Demand.flex = Demand.ord b) ↔ False := by simp
        simp only [this, ite_false, ite_true, add_zero] at hcO ⊢
        refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> omega

lemma ep5R_concat_burgers {r t : Reduced} (h : (concatR r t).burgers = []) : t.burgers = [] := by
  unfold concatR at h
  simp only [List.append_eq_nil_iff] at h
  exact h.2

lemma ep5R_concat_nord (r t : Reduced) :
    t.orders.length ≤ r.burgers.length + (concatR r t).orders.length := by
  have h := (ep5R_fold .H t.orders r).1
  unfold concatR
  simp only
  omega

lemma ep5R_concat_cO (r t : Reduced) (b : Burger) : cO (concatR r t) b ≤ cO r b + cO t b := by
  have h := (ep5R_fold b t.orders r).2.1
  unfold concatR
  simp only [cO] at h ⊢
  exact h

lemma ep5R_concat_d (r t : Reduced) (b : Burger) :
    NoTube.dX (concatR r t) b ≤ NoTube.dX r b + NoTube.dX t b ∧
      NoTube.dX r b + NoTube.dX t b - cF t ≤ NoTube.dX (concatR r t) b := by
  obtain ⟨-, -, h3, h4⟩ := ep5R_fold b t.orders r
  have e1 : cB (concatR r t) b = cB (t.orders.foldl Reduced.fill r) b + cB t b := by
    simp [concatR, cB, List.count_append]
  have e2 : cO (concatR r t) b = cO (t.orders.foldl Reduced.fill r) b := rfl
  have e3 : cO t b = t.orders.count (.ord b) := rfl
  have e4 : cF t = t.orders.count .flex := rfl
  unfold NoTube.dX
  rw [e1, e2, e3, e4]
  constructor
  · have : ((cB (t.orders.foldl Reduced.fill r) b + cB t b : ℕ) : ℤ) -
        cO (t.orders.foldl Reduced.fill r) b ≤
        (cB r b : ℤ) - cO r b + ((cB t b : ℤ) - t.orders.count (.ord b)) := by
      push_cast; linarith
    exact_mod_cast this
  · have : (cB r b : ℤ) - cO r b + ((cB t b : ℤ) - t.orders.count (.ord b)) -
        t.orders.count .flex ≤
        ((cB (t.orders.foldl Reduced.fill r) b + cB t b : ℕ) : ℤ) -
          cO (t.orders.foldl Reduced.fill r) b := by
      push_cast; linarith
    exact_mod_cast this

/-- The block `X(−j, −i−1)`. -/
abbrev ep5R_blk (X : Seq) (i j : ℕ) : Reduced := window X (-(j : ℤ)) (-(i : ℤ) - 1)

lemma ep5R_split (X : Seq) {i j : ℕ} (hij : i ≤ j) :
    ep5_w X j = concatR (ep5R_blk X i j) (ep5_w X i) := by
  have h := window_concatR X (a := -(j : ℤ)) (c := -(i : ℤ) - 1) (t := -1) (by omega) (by omega)
  rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at h
  exact h

/-- The shift reading the word backward from position `−i−1`. -/
def ep5R_sh (i : ℕ) (X : Seq) : Seq := fun m : ℤ => X (m + (-(i : ℤ)))

lemma ep5R_w_sh (X : Seq) (i t : ℕ) : ep5_w (ep5R_sh i X) t = ep5R_blk X i (i + t) := by
  unfold ep5_w ep5R_sh ep5R_blk
  rw [NoTube.window_shift_neg]
  congr 1 <;> push_cast <;> ring

lemma ep5R_cO_le_len (r : Reduced) (b : Burger) : cO r b ≤ r.length := by
  unfold cO Reduced.length
  exact (List.count_le_length).trans (Nat.le_add_right _ _)

lemma ep5R_cF_le_len (r : Reduced) : cF r ≤ r.length := by
  unfold cF Reduced.length
  exact (List.count_le_length).trans (Nat.le_add_right _ _)

lemma ep5R_step (X : Seq) (j : ℕ) (b : Burger) :
    cO (ep5_w X (j + 1)) b ≤ cO (ep5_w X j) b + 1 := by
  rw [ep5R_split X (Nat.le_add_right j 1)]
  refine (ep5R_concat_cO _ _ b).trans ?_
  have h1 := ep5R_cO_le_len (ep5R_blk X j (j + 1)) b
  have h2 := window_len_le X (-((j + 1 : ℕ) : ℤ)) (-(j : ℤ) - 1)
  have e : (-(j : ℤ) - 1 - -((j + 1 : ℕ) : ℤ) + 1).toNat = 1 := by push_cast; omega
  rw [e] at h2
  have : (ep5R_blk X j (j + 1)).length ≤ 1 := h2
  omega

/-! ### Consequences of `X(−J,−1) = ∅` -/

section emp
variable {X : Seq} {J : ℕ} (hE : ep5_w X J = Reduced.empty)
include hE

lemma ep5R_emp_burgers {j : ℕ} (hj : j ≤ J) : (ep5_w X j).burgers = [] := by
  have h := ep5R_split X hj
  rw [hE] at h
  exact ep5R_concat_burgers (by rw [← h]; rfl)

lemma ep5R_emp_nord {j : ℕ} (hj : j ≤ J) : ep5_nord (ep5_w X j) ≤ (ep5R_blk X j J).length := by
  have h := ep5R_split X hj
  rw [hE] at h
  have := ep5R_concat_nord (ep5R_blk X j J) (ep5_w X j)
  rw [← h] at this
  unfold ep5_nord Reduced.length
  simp [Reduced.empty] at this
  omega

lemma ep5R_emp_d {j : ℕ} (hj : j ≤ J) (b : Burger) :
    NoTube.dX (ep5_w X j) b = -(cO (ep5_w X j) b : ℝ) := by
  have h := ep5R_emp_burgers hE hj
  simp [NoTube.dX, cB, h]

lemma ep5R_emp_cO_le {j : ℕ} (hj : j ≤ J) (b : Burger) :
    cO (ep5_w X j) b ≤ (ep5R_blk X j J).length :=
  (List.count_le_length).trans (ep5R_emp_nord hE hj)

lemma ep5R_blk_d {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) (b : Burger) :
    |NoTube.dX (ep5R_blk X i j) b| ≤
      (cO (ep5_w X j) b : ℝ) + cO (ep5_w X i) b + cF (ep5_w X i) := by
  have hs := ep5R_split X hij
  obtain ⟨d1, d2⟩ := ep5R_concat_d (ep5R_blk X i j) (ep5_w X i) b
  rw [← hs, ep5R_emp_d hE hj, ep5R_emp_d hE (hij.trans hj)] at d1 d2
  have h0 : (0 : ℝ) ≤ cO (ep5_w X j) b := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ cO (ep5_w X i) b := Nat.cast_nonneg _
  have h0'' : (0 : ℝ) ≤ cF (ep5_w X i) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end emp

/-! ### The core deterministic exit lemma -/

/-- The other burger type. -/
def ep5R_oth : Burger → Burger
  | .H => .C
  | .C => .H

lemma ep5R_bad_oth {o : Burger → ℝ} {R : ℝ} (b : Burger) (h : o .H < R ∨ o .C < R) :
    o b < R ∨ o (ep5R_oth b) < R := by
  cases b
  · exact h.symm
  · exact h

lemma ep5R_min_le (d : Burger → ℝ) (b : Burger) : min |d .H| |d .C| ≤ |d b| := by
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- **Core exit lemma.** If `X(−J,−1) = ∅` and on `[j0, j0+2ℓ]` the word `X(−j,−1)` always has
fewer than `R` hamburger orders or fewer than `R` cheeseburger orders, and at most `Φ` flexible
orders, then for some `i ∈ [j0, j0+ℓ]` the word read backward from `−i−1` stays in the tube
`G_ℓ(2R+1+Φ)` of `prop-no-tube`. -/
theorem ep5R_core {X : Seq} {J j0 ℓ : ℕ} {R Φ : ℝ} (hJ : j0 + 2 * ℓ ≤ J)
    (hE : ep5_w X J = Reduced.empty)
    (hbad : ∀ j, j0 ≤ j → j ≤ j0 + 2 * ℓ →
      ((cO (ep5_w X j) .H : ℝ) < R ∨ (cO (ep5_w X j) .C : ℝ) < R))
    (hF : ∀ j, j0 ≤ j → j ≤ j0 + 2 * ℓ → (cF (ep5_w X j) : ℝ) ≤ Φ) :
    ∃ i, j0 ≤ i ∧ i ≤ j0 + ℓ ∧ ep5R_sh i X ∈ NoTube.Tube ℓ (2 * R + 1 + Φ) := by
  set o : ℕ → Burger → ℝ := fun j b => (cO (ep5_w X j) b : ℝ) with ho
  have hbad' : ∀ b, ∀ j, j0 ≤ j → j ≤ j0 + 2 * ℓ → o j b < R ∨ o j (ep5R_oth b) < R :=
    fun b j h1 h2 => ep5R_bad_oth (o := o j) b (hbad j h1 h2)
  -- the tube conclusion from a good start point
  have htube : ∀ i, j0 ≤ i → i ≤ j0 + ℓ → (∀ b, o i b < R + 1) →
      (∀ t, 1 ≤ t → t ≤ ℓ → ∃ b, o (i + t) b < R) →
      ep5R_sh i X ∈ NoTube.Tube ℓ (2 * R + 1 + Φ) := by
    intro i hi1 hi2 hoi hgood t ht
    simp only [Finset.mem_Icc] at ht
    obtain ⟨b, hb⟩ := hgood t ht.1 ht.2
    change min |NoTube.dX (ep5_w (ep5R_sh i X) t) .H| |NoTube.dX (ep5_w (ep5R_sh i X) t) .C| ≤ _
    rw [ep5R_w_sh]
    refine (ep5R_min_le (fun b => NoTube.dX (ep5R_blk X i (i + t)) b) b).trans ?_
    have h := ep5R_blk_d hE (Nat.le_add_right i t) (by omega) b
    have hf := hF i hi1 (by omega)
    have := hoi b
    simp only [ho] at hb this
    linarith
  obtain ⟨b, hb⟩ : ∃ b, o j0 b < R := by
    rcases hbad j0 le_rfl (by omega) with h | h
    · exact ⟨.H, h⟩
    · exact ⟨.C, h⟩
  by_cases hcase : ∀ j, j0 ≤ j → j ≤ j0 + ℓ → R ≤ o j (ep5R_oth b)
  · -- the `b`-coordinate stays small
    refine ⟨j0, le_rfl, by omega, ?_⟩
    intro t ht
    simp only [Finset.mem_Icc] at ht
    have hj := hcase (j0 + t) (by omega) (by omega)
    have hbj : o (j0 + t) b < R := by
      rcases hbad' b (j0 + t) (by omega) (by omega) with h | h
      · exact h
      · linarith
    change min |NoTube.dX (ep5_w (ep5R_sh j0 X) t) .H| |NoTube.dX (ep5_w (ep5R_sh j0 X) t) .C| ≤ _
    rw [ep5R_w_sh]
    refine (ep5R_min_le (fun b => NoTube.dX (ep5R_blk X j0 (j0 + t)) b) b).trans ?_
    have h := ep5R_blk_d hE (Nat.le_add_right j0 t) (by omega) b
    have hf := hF j0 le_rfl (by omega)
    simp only [ho] at hbj hb
    linarith
  · push Not at hcase
    have hex : ∃ j, j0 ≤ j ∧ j ≤ j0 + ℓ ∧ o j (ep5R_oth b) < R := hcase
    set j1 := Nat.find hex with hj1
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    rw [← hj1] at h1 h2 h3
    have hb1 : o j1 b < R + 1 := by
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h]; linarith
      · have hmin := Nat.find_min hex (show j1 - 1 < Nat.find hex by omega)
        have hnot : R ≤ o (j1 - 1) (ep5R_oth b) := by
          by_contra hc
          exact hmin ⟨by omega, by omega, lt_of_not_ge hc⟩
        have hbj : o (j1 - 1) b < R := by
          rcases hbad' b (j1 - 1) (by omega) (by omega) with h' | h'
          · exact h'
          · linarith
        have hs := ep5R_step X (j1 - 1) b
        rw [show j1 - 1 + 1 = j1 by omega] at hs
        have : (cO (ep5_w X j1) b : ℝ) ≤ cO (ep5_w X (j1 - 1)) b + 1 := by exact_mod_cast hs
        simp only [ho] at hbj ⊢
        linarith
    refine ⟨j1, h1, h2, htube j1 h1 h2 ?_ ?_⟩
    · intro b'
      cases b <;> cases b' <;> simp only [ep5R_oth] at h3 <;> linarith
    · intro t ht1 ht2
      rcases hbad (j1 + t) (by omega) (by omega) with h | h
      · exact ⟨.H, h⟩
      · exact ⟨.C, h⟩

/-! ### `o^∞` bookkeeping -/

/-- `P(A n) = o^∞_n(n)`, eventual form: `∀ m, ∃ C n₀, ∀ n ≥ n₀, P(A n) ≤ C n^{−m}`. -/
def ep5R_Neg (p : unitInterval) (A : ℕ → Set Seq) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    mu p (A n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(m : ℝ)))

/-- Per-index version, uniformly over `i ≤ 2n`. -/
def ep5R_NegI (p : unitInterval) (A : ℕ → ℕ → Set Seq) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ i ≤ 2 * n,
    mu p (A n i) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(m : ℝ)))

lemma ep5R_ofReal_max (C x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (C * x) ≤ ENNReal.ofReal (max C 0 * x) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)

lemma ep5R_Neg.union {p : unitInterval} {A B : ℕ → Set Seq} (hA : ep5R_Neg p A)
    (hB : ep5R_Neg p B) : ep5R_Neg p (fun n => A n ∪ B n) := by
  intro m
  obtain ⟨C1, n1, h1⟩ := hA m
  obtain ⟨C2, n2, h2⟩ := hB m
  refine ⟨max C1 0 + max C2 0, max n1 n2, fun n hn => ?_⟩
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ (-(m : ℝ)) := by positivity
  calc mu p (A n ∪ B n) ≤ mu p (A n) + mu p (B n) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (max C1 0 * (n : ℝ) ^ (-(m : ℝ))) +
          ENNReal.ofReal (max C2 0 * (n : ℝ) ^ (-(m : ℝ))) :=
        add_le_add ((h1 n (le_of_max_le_left hn)).trans (ep5R_ofReal_max _ _ hx))
          ((h2 n (le_of_max_le_right hn)).trans (ep5R_ofReal_max _ _ hx))
    _ = ENNReal.ofReal ((max C1 0 + max C2 0) * (n : ℝ) ^ (-(m : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

lemma ep5R_Neg.mono {p : unitInterval} {A B : ℕ → Set Seq} (hB : ep5R_Neg p B) (n₁ : ℕ)
    (h : ∀ n, n₁ ≤ n → A n ⊆ B n) : ep5R_Neg p A := by
  intro m
  obtain ⟨C, n₀, h0⟩ := hB m
  exact ⟨C, max n₀ n₁, fun n hn =>
    (measure_mono (h n (le_of_max_le_right hn))).trans (h0 n (le_of_max_le_left hn))⟩

/-- From the eventual form to `∀ n ≥ 1` (small `n` are absorbed into the constant). -/
lemma ep5R_Neg.final {p : unitInterval} {A : ℕ → Set Seq} (hA : ep5R_Neg p A) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → mu p (A n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(m : ℝ))) := by
  obtain ⟨C, n₀, h0⟩ := hA m
  refine ⟨max C 0 + (n₀ : ℝ) ^ (m : ℝ), fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ (-(m : ℝ)) := by positivity
  have hmono : ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-(m : ℝ))) ≤
      ENNReal.ofReal ((max C 0 + (n₀ : ℝ) ^ (m : ℝ)) * (n : ℝ) ^ (-(m : ℝ))) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hx)
    have : (0 : ℝ) ≤ (n₀ : ℝ) ^ (m : ℝ) := by positivity
    linarith
  rcases le_or_gt n₀ n with h | h
  · exact (h0 n h).trans ((ep5R_ofReal_max _ _ hx).trans hmono)
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (n : ℝ) ^ (m : ℝ) ≤ (n₀ : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow hn0.le (by exact_mod_cast h.le) (Nat.cast_nonneg _)
    have h2 : (n : ℝ) ^ (m : ℝ) * (n : ℝ) ^ (-(m : ℝ)) = 1 := by
      rw [← Real.rpow_add hn0]; simp
    have h3 : (0 : ℝ) ≤ max C 0 * (n : ℝ) ^ (-(m : ℝ)) := by positivity
    nlinarith

lemma ep5R_NegI.iUnion {p : unitInterval} {A : ℕ → ℕ → Set Seq} (hA : ep5R_NegI p A) :
    ep5R_Neg p (fun n => {X | ∃ i ≤ 2 * n, X ∈ A n i}) := by
  intro m
  obtain ⟨C, n₀, h0⟩ := hA (m + 1)
  refine ⟨3 * max C 0, max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) := by positivity
  have hsub : {X | ∃ i ≤ 2 * n, X ∈ A n i} ⊆ ⋃ i ∈ Finset.range (2 * n + 1), A n i := by
    rintro X ⟨i, hi, hX⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (by omega)) hX
  calc mu p {X | ∃ i ≤ 2 * n, X ∈ A n i} ≤ mu p (⋃ i ∈ Finset.range (2 * n + 1), A n i) :=
        measure_mono hsub
    _ ≤ ∑ i ∈ Finset.range (2 * n + 1), mu p (A n i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range (2 * n + 1),
          ENNReal.ofReal (max C 0 * (n : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact (h0 n (le_of_max_le_left hn) i (by simp at hi; omega)).trans
          (ep5R_ofReal_max _ _ hx)
    _ = ENNReal.ofReal (((2 * n + 1 : ℕ) : ℝ) *
          (max C 0 * (n : ℝ) ^ (-((m + 1 : ℕ) : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (3 * max C 0 * (n : ℝ) ^ (-(m : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (n : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) = (n : ℝ) ^ (-(m : ℝ)) * (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; push_cast; ring_nf
        rw [e]
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hy : (0 : ℝ) ≤ (n : ℝ) ^ (-(m : ℝ)) := by positivity
        have hc : (0 : ℝ) ≤ max C 0 := le_max_right _ _
        have h2 : ((2 * n + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ≤ 3 := by
          push_cast
          rw [add_mul, mul_assoc, mul_inv_cancel₀ hn0.ne']
          have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1'
          linarith
        calc ((2 * n + 1 : ℕ) : ℝ) * (max C 0 * ((n : ℝ) ^ (-(m : ℝ)) * (n : ℝ)⁻¹))
            = (((2 * n + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) * (max C 0 * (n : ℝ) ^ (-(m : ℝ))) := by ring
          _ ≤ 3 * (max C 0 * (n : ℝ) ^ (-(m : ℝ))) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring

lemma ep5R_NegI_exp {p : unitInterval} {A : ℕ → ℕ → Set Seq} {c δ C₁ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → ∀ i ≤ 2 * n, mu p (A n i) ≤ ENNReal.ofReal (C₁ * exp (-(c * (n : ℝ) ^ δ)))) :
    ep5R_NegI p A := by
  intro m
  obtain ⟨C, hC0, hC⟩ := FewFH.exp_rpow_le c δ hc hδ m
  refine ⟨max C₁ 0 * C, max n₀ 1, fun n hn i hi => ?_⟩
  refine (h n (le_of_max_le_left hn) i hi).trans ?_
  refine (ep5R_ofReal_max _ _ (exp_pos _).le).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n (le_of_max_le_right hn)) (le_max_right _ _)

lemma ep5R_Neg_of_I {p : unitInterval} {A : ℕ → Set Seq}
    (h : ep5R_NegI p (fun n _ => A n)) : ep5R_Neg p A :=
  (ep5R_NegI.iUnion h).mono 0 fun _ _ _ hX => ⟨0, Nat.zero_le _, hX⟩

lemma ep5R_ev_rpow {c : ℝ} (hc : 0 < c) (B : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → B ≤ (n : ℝ) ^ c := by
  have h := (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h.eventually_ge_atTop B)
  exact ⟨n₀, hn₀⟩

/-! ### Probabilistic inputs -/

lemma ep5R_sh_le (p : unitInterval) (i : ℕ) (S : Set Seq) :
    mu p (ep5R_sh i ⁻¹' S) ≤ mu p S := by
  have hmp := RW.mp_translate p (-(i : ℤ))
  calc mu p (ep5R_sh i ⁻¹' S) ≤ (mu p).map (ep5R_sh i) S :=
        Measure.le_map_apply hmp.measurable.aemeasurable S
    _ = mu p S := by rw [show ep5R_sh i = (fun (X : Seq) (m : ℤ) => X (m + (-(i : ℤ)))) from rfl,
          hmp.map_eq]

/-- Sheffield Lemma 3.13 for a single block `X(−J, −i−1)` of length `ℓ = J − i ≥ 1`. -/
lemma ep5R_blk_tail (p : unitInterval) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ i J : ℕ, i < J → ∀ T : ℝ, 0 < T →
      mu p {X | T < ((ep5R_blk X i J).length : ℝ)} ≤
        ENNReal.ofReal (C₁ * exp (-(C₂ * (T / (2 * Real.sqrt ((J - i : ℕ) : ℝ)))))) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hw⟩ := wordlength_back p
  refine ⟨C₁, C₂, hC₁, hC₂, fun i J hiJ T hT => ?_⟩
  set ℓ := J - i with hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have hs : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hℓ1)
  have hsub : {X | T < ((ep5R_blk X i J).length : ℝ)} ⊆
      ep5R_sh i ⁻¹' {Y | ∃ j ∈ Finset.Icc 1 ℓ, 2 * (T / (2 * Real.sqrt (ℓ : ℝ))) *
        Real.sqrt (ℓ : ℝ) < ((window Y (-(j : ℤ)) (-1)).length : ℝ)} := by
    intro X hX
    refine ⟨ℓ, Finset.mem_Icc.2 ⟨hℓ1, le_rfl⟩, ?_⟩
    have e : window (ep5R_sh i X) (-(ℓ : ℤ)) (-1) = ep5R_blk X i J := by
      rw [show window (ep5R_sh i X) (-(ℓ : ℤ)) (-1) = ep5_w (ep5R_sh i X) ℓ from rfl, ep5R_w_sh,
        show i + ℓ = J by omega]
    rw [e]
    have : 2 * (T / (2 * Real.sqrt (ℓ : ℝ))) * Real.sqrt (ℓ : ℝ) = T := by field_simp
    rw [this]; exact hX
  refine (measure_mono hsub).trans ((ep5R_sh_le p i _).trans ?_)
  refine (hw _ (by positivity) ℓ hℓ1).trans (le_of_eq ?_)
  rw [neg_mul]

/-! ### The three families of bad events -/

lemma ep5R_blk_len (X : Seq) {i J : ℕ} (h : i ≤ J) : (ep5R_blk X i J).length ≤ J - i := by
  have h2 := window_len_le X (-(J : ℤ)) (-(i : ℤ) - 1)
  have e : (-(i : ℤ) - 1 - -(J : ℤ) + 1).toNat = J - i := by omega
  rw [e] at h2
  exact h2

/-- A block `X(−2n, −i−1)` of length at most `3n^{2β}` has reduced length above `n^{β+δ}`. -/
def ep5R_Bw (β δ : ℝ) (n : ℕ) : Set Seq :=
  {X | ∃ i ≤ 2 * n, (((2 * n - i : ℕ)) : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) ∧
    (n : ℝ) ^ (β + δ) < ((ep5R_blk X i (2 * n)).length : ℝ)}

lemma ep5R_Bw_neg (p : unitInterval) {β δ : ℝ} (hδ : 0 < δ) : ep5R_Neg p (ep5R_Bw β δ) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, ht⟩ := ep5R_blk_tail p
  have hI : ep5R_NegI p (fun n i => {X | (((2 * n - i : ℕ)) : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) ∧
      (n : ℝ) ^ (β + δ) < ((ep5R_blk X i (2 * n)).length : ℝ)}) := by
    refine ep5R_NegI_exp (c := C₂ / 4) (δ := δ) (C₁ := C₁) (by positivity) hδ 1
      fun n hn i hi => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hc : (((2 * n - i : ℕ)) : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β)
    · rcases Nat.lt_or_ge i (2 * n) with hlt | hge
      · refine (measure_mono (show {X : Seq | (((2 * n - i : ℕ)) : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) ∧
            (n : ℝ) ^ (β + δ) < ((ep5R_blk X i (2 * n)).length : ℝ)} ⊆
            {X : Seq | (n : ℝ) ^ (β + δ) < ((ep5R_blk X i (2 * n)).length : ℝ)} from
            fun X hX => hX.2)).trans
          ((ht i (2 * n) hlt ((n : ℝ) ^ (β + δ)) (by positivity)).trans ?_)
        refine ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC₁.le)
        set ℓ : ℝ := ((2 * n - i : ℕ) : ℝ)
        have hℓ1 : (1 : ℝ) ≤ ℓ := by
          have : 1 ≤ 2 * n - i := by omega
          have h' : ((1 : ℕ) : ℝ) ≤ ((2 * n - i : ℕ) : ℝ) := Nat.cast_le.2 this
          rw [Nat.cast_one] at h'; exact h'
        have hb : 0 < (n : ℝ) ^ β := by positivity
        have hsq : (n : ℝ) ^ (2 * β) = ((n : ℝ) ^ β) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf
        have hsl : Real.sqrt ℓ ≤ 2 * (n : ℝ) ^ β := by
          rw [show 2 * (n : ℝ) ^ β = Real.sqrt ((2 * (n : ℝ) ^ β) ^ 2) from
            (Real.sqrt_sq (by positivity)).symm]
          refine Real.sqrt_le_sqrt ?_
          rw [hsq] at hc; nlinarith
        have hs0 : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by linarith)
        have hadd : (n : ℝ) ^ (β + δ) = (n : ℝ) ^ β * (n : ℝ) ^ δ := Real.rpow_add hn0 _ _
        have hd : (n : ℝ) ^ δ / 4 ≤ (n : ℝ) ^ (β + δ) / (2 * Real.sqrt ℓ) := by
          rw [hadd, div_le_div_iff₀ (by norm_num) (by positivity)]
          have : 0 < (n : ℝ) ^ δ := by positivity
          nlinarith
        calc C₂ / 4 * (n : ℝ) ^ δ = C₂ * ((n : ℝ) ^ δ / 4) := by ring
          _ ≤ C₂ * ((n : ℝ) ^ (β + δ) / (2 * Real.sqrt ℓ)) :=
              mul_le_mul_of_nonneg_left hd hC₂.le
      · have hemp : {X : Seq | (((2 * n - i : ℕ)) : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) ∧
            (n : ℝ) ^ (β + δ) < ((ep5R_blk X i (2 * n)).length : ℝ)} = ∅ := by
          ext X
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          intro _
          have h1 := ep5R_blk_len X hi
          rw [show 2 * n - i = 0 by omega] at h1
          have : ((ep5R_blk X i (2 * n)).length : ℝ) = 0 := by
            exact_mod_cast Nat.le_zero.1 h1
          rw [this]; positivity
        rw [hemp, measure_empty]; exact bot_le
    · have hemp : {X : Seq | (((2 * n - i : ℕ)) : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) ∧
          (n : ℝ) ^ (β + δ) < ((ep5R_blk X i (2 * n)).length : ℝ)} = ∅ := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hc
      rw [hemp, measure_empty]; exact bot_le
  refine (ep5R_NegI.iUnion hI).mono 0 ?_
  rintro n - X ⟨i, hi, h1, h2⟩
  exact ⟨i, hi, h1, h2⟩

/-- The few-`F` bad event (`eqn-few-F-H'` at horizon `2n`). -/
def ep5R_BF (ν' η : ℝ) (n : ℕ) : Set Seq :=
  {X | ∃ j ∈ Finset.Icc 1 (2 * n),
    max (((cO (ep5_w X j) .H : ℕ) : ℝ) ^ (2 * ν')) (((2 * n : ℕ) : ℝ) ^ η) ≤ cF (ep5_w X j)}

section premises
variable {p : unitInterval} (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
include Shi Shi2 Sup hSC hp0 hp

lemma ep5R_BF_neg {ν' η : ℝ} (hν' : coneMu' p < ν') (hη : 0 < η) : ep5R_Neg p (ep5R_BF ν' η) := by
  intro m
  obtain ⟨C, hC⟩ := FewFH.few_F_H' Shi Shi2 Sup hSC hp0 hp ν' hν' η hη m
  refine ⟨max C 0, 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (hC (2 * n) (by omega)).trans ((ep5R_ofReal_max _ _ (by positivity)).trans ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  refine Real.rpow_le_rpow_of_nonpos hn0 ?_ (by simp)
  push_cast; linarith

/-- Window length for the tube estimates. -/
def ep5R_ℓ (β : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 * β) / 8⌋₊

/-- The tube event read backward from some `−i−1`, `i ≤ 2n`. -/
def ep5R_BT (β ζ : ℝ) (n : ℕ) : Set Seq :=
  {X | ∃ i ≤ 2 * n, ep5R_sh i X ∈ NoTube.Tube (ep5R_ℓ β n) (4 * (n : ℝ) ^ (β - ζ))}

lemma ep5R_BT_neg {β ζ : ℝ} (hβ : 0 < β) (hζ : 0 < ζ) : ep5R_Neg p (ep5R_BT β ζ) := by
  obtain ⟨a₀, ha₀, C₀, hC₀, hT⟩ := NoTube.no_tube Shi Shi2 Sup hSC hp0 hp
  have hI : ep5R_NegI p (fun n i => ep5R_sh i ⁻¹' NoTube.Tube (ep5R_ℓ β n)
      (4 * (n : ℝ) ^ (β - ζ))) := by
    intro m
    set k' : ℕ := ⌈(m : ℝ) / (2 * β)⌉₊ with hk'
    obtain ⟨C, hC⟩ := hT k'
    obtain ⟨Ce, hCe0, hCe⟩ := FewFH.exp_rpow_le (a₀ / 256) (2 * ζ) (by positivity)
      (by positivity) m
    obtain ⟨n₀, hn₀⟩ := ep5R_ev_rpow (show 0 < 2 * β by positivity) 16
    refine ⟨C₀ * Ce + max C 0 * (16 : ℝ) ^ (k' : ℝ), max n₀ 1, fun n hn i _ => ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    set P := (n : ℝ) ^ (2 * β) with hP
    have hP16 : 16 ≤ P := hn₀ n (le_of_max_le_left hn)
    set ℓ := ep5R_ℓ β n with hℓ
    have hℓlow : P / 16 ≤ (ℓ : ℝ) := by
      have h8 := Nat.lt_floor_add_one (P / 8)
      have : P / 8 < (ℓ : ℝ) + 1 := h8
      linarith
    have hℓ1 : 1 ≤ ℓ := by
      have : (1 : ℝ) ≤ ℓ := by linarith
      exact_mod_cast this
    set r := 4 * (n : ℝ) ^ (β - ζ) with hr
    have hr0 : 0 < r := by positivity
    refine (ep5R_sh_le p i _).trans ((hC ℓ hℓ1 r hr0).trans (ENNReal.ofReal_le_ofReal ?_))
    -- the exponential term
    have hr2 : r ^ 2 = 16 * (n : ℝ) ^ (2 * β - 2 * ζ) := by
      rw [hr, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (β - ζ)) 2, ← Real.rpow_mul hn0.le]
      norm_num; ring_nf
    have hsplit : P = (n : ℝ) ^ (2 * β - 2 * ζ) * (n : ℝ) ^ (2 * ζ) := by
      rw [hP, ← Real.rpow_add hn0]; ring_nf
    have hq0 : 0 < (n : ℝ) ^ (2 * β - 2 * ζ) := by positivity
    have hexp : a₀ / 256 * (n : ℝ) ^ (2 * ζ) ≤ a₀ * ℓ / r ^ 2 := by
      rw [hr2, le_div_iff₀ (by positivity)]
      have : a₀ / 256 * (n : ℝ) ^ (2 * ζ) * (16 * (n : ℝ) ^ (2 * β - 2 * ζ)) = a₀ * (P / 16) := by
        rw [hsplit]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hℓlow ha₀.le
    have hE : C₀ * exp (-(a₀ * ℓ / r ^ 2)) ≤ C₀ * Ce * (n : ℝ) ^ (-(m : ℝ)) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₀.le
      exact (Real.exp_le_exp.2 (neg_le_neg hexp)).trans (hCe n hn1)
    -- the polynomial term
    have hpow1 : (ℓ : ℝ) ^ (-(k' : ℝ)) ≤ (P / 16) ^ (-(k' : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hℓlow (by simp)
    have hpow2 : (P / 16) ^ (-(k' : ℝ)) = (16 : ℝ) ^ (k' : ℝ) * P ^ (-(k' : ℝ)) := by
      have hP0 : 0 ≤ P := by linarith
      rw [div_eq_mul_inv, Real.mul_rpow hP0 (by norm_num), Real.inv_rpow (by norm_num : (0:ℝ) ≤ 16),
        ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16), neg_neg, mul_comm]
    have hpow3 : P ^ (-(k' : ℝ)) ≤ (n : ℝ) ^ (-(m : ℝ)) := by
      rw [hP, ← Real.rpow_mul hn0.le]
      refine Real.rpow_le_rpow_of_exponent_le hn1' ?_
      have hk : (m : ℝ) / (2 * β) ≤ k' := Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)] at hk
      nlinarith
    have hP' : C * (ℓ : ℝ) ^ (-(k' : ℝ)) ≤ max C 0 * (16 : ℝ) ^ (k' : ℝ) * (n : ℝ) ^ (-(m : ℝ)) := by
      have h0 : 0 ≤ (ℓ : ℝ) ^ (-(k' : ℝ)) := by positivity
      calc C * (ℓ : ℝ) ^ (-(k' : ℝ)) ≤ max C 0 * (ℓ : ℝ) ^ (-(k' : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) h0
        _ ≤ max C 0 * ((16 : ℝ) ^ (k' : ℝ) * (n : ℝ) ^ (-(m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
            rw [hpow2] at hpow1
            exact hpow1.trans (mul_le_mul_of_nonneg_left hpow3 (by positivity))
        _ = _ := by ring
    linarith
  refine (ep5R_NegI.iUnion hI).mono 0 ?_
  rintro n - X ⟨i, hi, h⟩
  exact ⟨i, hi, h⟩

end premises

/-! ### Level-generic definitions (an exponent `a` in place of `ξ^k`) -/

/-- `N_n^k` with the level exponent `a` in place of `ξ^k`. -/
def ep5R_Nl (a ζ : ℝ) (n : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j : ℕ, (2 * n : ℝ) - 2 * (n : ℝ) ^ (2 * (a + ζ)) ≤ (j : ℝ) ∧ j ≤ 2 * n ∧
      (ep5_nord (ep5_w X j) : ℝ) ≤ (n : ℝ) ^ (a + ζ) then Nat.find h else 2 * n + 1

/-- The cap `⌊2n − n^{2a}⌋`. -/
def ep5R_capl (a : ℝ) (n : ℕ) : ℕ := ⌊(2 * n : ℝ) - (n : ℝ) ^ (2 * a)⌋₊

/-- `K_n^k` with the level exponent `a` in place of `ξ^k`. -/
def ep5R_Kl (a ζ : ℝ) (n : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j, ep5R_Nl a ζ n X ≤ j ∧ j ≤ ep5R_capl a n ∧
      (n : ℝ) ^ (a - ζ) ≤ cO (ep5_w X j) .H ∧ (n : ℝ) ^ (a - ζ) ≤ cO (ep5_w X j) .C
    then Nat.find h else ep5R_capl a n

/-- `E_n^k` (conditions 1–4) with the level exponent `a` in place of `ξ^k`. -/
def ep5R_Ekl (ν a ζ : ℝ) (n : ℕ) : Set Seq :=
  {X | (ep5R_Nl a ζ n X : ℝ) ≤ 2 * n - 2 * (n : ℝ) ^ (2 * a) ∧
    ep5R_Kl a ζ n X < ep5R_capl a n ∧
    (ep5_nord (ep5_w X (ep5R_Kl a ζ n X)) : ℝ) ≤ (n : ℝ) ^ (a + 2 * ζ) ∧
    (ep5_w X (ep5R_Kl a ζ n X)).burgers = [] ∧
    (cF (ep5_w X (ep5R_Kl a ζ n X)) : ℝ) ≤ (n : ℝ) ^ (2 * ν * a)}

/-- The skeleton's `E_n^k` is the level-generic event at `a = ξ^k`. -/
lemma ep5R_Ek_eq (ν ξ ζ : ℝ) (k n : ℕ) : ep5_Ek ν ξ ζ k n = ep5R_Ekl ν (ξ ^ k) ζ n := rfl

/-! ### Small real-analysis helpers -/

lemma ep5R_rpow_rpow {n : ℕ} (x y : ℝ) : ((n : ℝ) ^ x) ^ y = (n : ℝ) ^ (x * y) :=
  (Real.rpow_mul (Nat.cast_nonneg n) x y).symm

lemma ep5R_two_n_rpow {n : ℕ} (hn : 2 ≤ n) {η : ℝ} (hη : 0 ≤ η) :
    ((2 * n : ℕ) : ℝ) ^ η ≤ (n : ℝ) ^ (2 * η) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((2 * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; push_cast; nlinarith
  calc ((2 * n : ℕ) : ℝ) ^ η ≤ ((n : ℝ) ^ (2 : ℝ)) ^ η :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hη
    _ = (n : ℝ) ^ (2 * η) := ep5R_rpow_rpow _ _

lemma ep5R_tube_mono {n : ℕ} {r r' : ℝ} (h : r ≤ r') : NoTube.Tube n r ⊆ NoTube.Tube n r' :=
  fun _ hX j hj => (hX j hj).trans h

lemma ep5R_w_zero (X : Seq) : ep5_w X 0 = Reduced.empty := by
  unfold ep5_w; exact window_empty X (by norm_num)

/-- `F`-bound from the complement of the few-`F` event. -/
lemma ep5R_F_bound {ν' η : ℝ} {n : ℕ} {X : Seq} (hF : X ∉ ep5R_BF ν' η n) {j : ℕ}
    (hj : j ≤ 2 * n) {B Φ : ℝ} (hν' : 0 ≤ ν') (hB : (cO (ep5_w X j) .H : ℝ) ≤ B)
    (hBΦ : B ^ (2 * ν') ≤ Φ) (hnΦ : ((2 * n : ℕ) : ℝ) ^ η ≤ Φ) (hΦ : 0 ≤ Φ) :
    (cF (ep5_w X j) : ℝ) ≤ Φ := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; rw [ep5R_w_zero]; simpa [cF, Reduced.empty] using hΦ
  · have hnot : ¬ max (((cO (ep5_w X j) .H : ℕ) : ℝ) ^ (2 * ν')) (((2 * n : ℕ) : ℝ) ^ η) ≤
        cF (ep5_w X j) := fun h => hF ⟨j, Finset.mem_Icc.2 ⟨hpos, hj⟩, h⟩
    push Not at hnot
    refine hnot.le.trans (max_le ?_ hnΦ)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hB (by linarith)).trans hBΦ

/-- Length bound from the complement of the long-block event. -/
lemma ep5R_W_bound {β δ : ℝ} {n : ℕ} {X : Seq} (hW : X ∉ ep5R_Bw β δ n) {i : ℕ}
    (hi : i ≤ 2 * n) (hl : (((2 * n - i : ℕ)) : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β)) :
    ((ep5R_blk X i (2 * n)).length : ℝ) ≤ (n : ℝ) ^ (β + δ) := by
  by_contra h
  exact hW ⟨i, hi, hl, lt_of_not_ge h⟩

/-! ### The deterministic implications -/

/-- **Levels `k ≥ 1`** (exponent `a`): outside the bad events, `X(−2n,−1) = ∅` forces `E_n^k`. -/
theorem ep5R_level_det {ν a ζ : ℝ} (ha2 : 2 * a < 1) (hζ : 0 < ζ) (haζ : ζ < a)
    {ν₁ η₁ ν₂ η₂ : ℝ} (e1 : (a + 2 * ζ) * (2 * ν₁) = a - ζ) (e2 : 2 * η₁ = a - ζ)
    (hη₁ : 0 ≤ η₁) (e3 : (a + 2 * ζ) * (2 * ν₂) = 2 * ν * a) (e4 : 2 * η₂ = 2 * ν * a)
    (hη₂ : 0 ≤ η₂) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    {n : ℕ} (hn2 : 2 ≤ n) (hP16 : 16 ≤ (n : ℝ) ^ (2 * a)) (hZ : 2 ≤ (n : ℝ) ^ (2 * ζ))
    {X : Seq} (hE : X ∈ ep5_Emp n) (hW1 : X ∉ ep5R_Bw a ζ n) (hW2 : X ∉ ep5R_Bw (a + ζ) ζ n)
    (hF1 : X ∉ ep5R_BF ν₁ η₁ n) (hF2 : X ∉ ep5R_BF ν₂ η₂ n) (hT : X ∉ ep5R_BT a ζ n) :
    X ∈ ep5R_Ekl ν a ζ n := by
  have hE' : ep5_w X (2 * n) = Reduced.empty := hE
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  set P := (n : ℝ) ^ (2 * a) with hP
  set R := (n : ℝ) ^ (a - ζ) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hn1 (by linarith)
  have hPn : P ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 ha2.le
    rwa [Real.rpow_one] at this
  set Q := (n : ℝ) ^ (2 * (a + ζ)) with hQ
  have hQP : Q = P * (n : ℝ) ^ (2 * ζ) := by
    rw [hQ, hP, ← Real.rpow_add hn0]; ring_nf
  have hQ2 : 2 * P ≤ Q := by rw [hQP]; nlinarith
  set t := (2 * n : ℝ) - 2 * P with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  set j1 := ⌊t⌋₊ with hj1
  have hj1t : (j1 : ℝ) ≤ t := Nat.floor_le ht0
  have hj1t' : t < j1 + 1 := Nat.lt_floor_add_one t
  have hj1n : j1 ≤ 2 * n := by
    have : (j1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- condition 1: `N ≤ 2n − 2n^{2a}`
  have hlen1 : ((ep5R_blk X j1 (2 * n)).length : ℝ) ≤ (n : ℝ) ^ (a + ζ) := by
    refine ep5R_W_bound hW1 hj1n ?_
    rw [Nat.cast_sub hj1n]; push_cast; linarith
  have hNex : ∃ j : ℕ, (2 * n : ℝ) - 2 * (n : ℝ) ^ (2 * (a + ζ)) ≤ (j : ℝ) ∧ j ≤ 2 * n ∧
      (ep5_nord (ep5_w X j) : ℝ) ≤ (n : ℝ) ^ (a + ζ) := by
    refine ⟨j1, ?_, hj1n, ?_⟩
    · rw [← hQ]; linarith
    · have := ep5R_emp_nord hE' hj1n
      exact (Nat.cast_le.2 this).trans hlen1
  have hNdef : ep5R_Nl a ζ n X = Nat.find hNex := dite_eq_left hNex
  set N := Nat.find hNex with hN
  have hNj1 : N ≤ j1 := Nat.find_min' hNex ⟨by rw [← hQ]; linarith, hj1n,
    (Nat.cast_le.2 (ep5R_emp_nord hE' hj1n)).trans hlen1⟩
  obtain ⟨hNL, hN2n, -⟩ := Nat.find_spec hNex
  rw [← hN, ← hQ] at hNL
  set cap := ep5R_capl a n with hcap
  have hcapR : (cap : ℝ) ≤ 2 * n - P := Nat.floor_le (by linarith)
  have hcapR' : (2 * n : ℝ) - P < cap + 1 := Nat.lt_floor_add_one _
  have hj1cap : j1 ≤ cap := Nat.floor_le_floor (by linarith)
  have hcap2n : cap ≤ 2 * n := by
    have : (cap : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- orders bound on `[N, 2n]`
  have hord : ∀ j, N ≤ j → j ≤ 2 * n →
      (ep5_nord (ep5_w X j) : ℝ) ≤ (n : ℝ) ^ (a + 2 * ζ) := by
    intro j hj1 hj2
    have hb := ep5R_W_bound (β := a + ζ) (δ := ζ) hW2 hj2 (by
      rw [Nat.cast_sub hj2]; push_cast
      have : (N : ℝ) ≤ j := by exact_mod_cast hj1
      rw [← hQ]; linarith)
    rw [show a + ζ + ζ = a + 2 * ζ by ring] at hb
    exact (Nat.cast_le.2 (ep5R_emp_nord hE' hj2)).trans hb
  have hoH : ∀ j, N ≤ j → j ≤ 2 * n → (cO (ep5_w X j) .H : ℝ) ≤ (n : ℝ) ^ (a + 2 * ζ) :=
    fun j hj1 hj2 => (Nat.cast_le.2 (List.count_le_length)).trans (hord j hj1 hj2)
  -- condition 2: some good `j ∈ [N, cap)`
  have hgood : ∃ j, N ≤ j ∧ j < cap ∧ R ≤ cO (ep5_w X j) .H ∧ R ≤ cO (ep5_w X j) .C := by
    by_contra hng
    push Not at hng
    set ℓ := ep5R_ℓ a n with hℓ
    have hℓP : (ℓ : ℝ) ≤ P / 8 := Nat.floor_le (by positivity)
    have hwin : N + 2 * ℓ < cap := by
      have h1 : (N : ℝ) ≤ j1 := by exact_mod_cast hNj1
      have : ((N + 2 * ℓ : ℕ) : ℝ) < cap := by push_cast; linarith
      exact_mod_cast this
    have hbad : ∀ j, N ≤ j → j ≤ N + 2 * ℓ →
        ((cO (ep5_w X j) .H : ℝ) < R ∨ (cO (ep5_w X j) .C : ℝ) < R) := by
      intro j hj1 hj2
      by_cases h : (cO (ep5_w X j) .H : ℝ) < R
      · exact Or.inl h
      · exact Or.inr (hng j hj1 (by omega) (le_of_not_gt h))
    have hFb : ∀ j, N ≤ j → j ≤ N + 2 * ℓ → (cF (ep5_w X j) : ℝ) ≤ R := by
      intro j hj1 hj2
      refine ep5R_F_bound hF1 (by omega) hν₁ (hoH j hj1 (by omega)) ?_ ?_ (by positivity)
      · rw [ep5R_rpow_rpow, e1]
      · exact (ep5R_two_n_rpow hn2 hη₁).trans (by rw [e2])
    obtain ⟨i, hi1, hi2, hi⟩ := ep5R_core (J := 2 * n) (by omega) hE' hbad hFb
    exact hT ⟨i, by omega, ep5R_tube_mono (by linarith) hi⟩
  obtain ⟨jg, hjg1, hjg2, hjg3, hjg4⟩ := hgood
  have hKex : ∃ j, ep5R_Nl a ζ n X ≤ j ∧ j ≤ ep5R_capl a n ∧
      (n : ℝ) ^ (a - ζ) ≤ cO (ep5_w X j) .H ∧ (n : ℝ) ^ (a - ζ) ≤ cO (ep5_w X j) .C :=
    ⟨jg, by rw [hNdef]; exact hjg1, hjg2.le, hjg3, hjg4⟩
  have hKdef : ep5R_Kl a ζ n X = Nat.find hKex := dite_eq_left hKex
  have hKjg : Nat.find hKex ≤ jg := Nat.find_min' hKex ⟨by rw [hNdef]; exact hjg1, hjg2.le, hjg3, hjg4⟩
  obtain ⟨hKN0, hKcap0, -⟩ := Nat.find_spec hKex
  have hKN : N ≤ ep5R_Kl a ζ n X := by rw [hKdef]; exact (le_of_eq hNdef.symm).trans hKN0
  have hKcap : ep5R_Kl a ζ n X ≤ cap := by rw [hKdef]; exact hKcap0
  have hKjg' : ep5R_Kl a ζ n X ≤ jg := by rw [hKdef]; exact hKjg
  set K := ep5R_Kl a ζ n X with hK
  have hK2n : K ≤ 2 * n := hKcap.trans hcap2n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hNdef]
    have : (N : ℝ) ≤ j1 := by exact_mod_cast hNj1
    linarith
  · exact lt_of_le_of_lt hKjg' hjg2
  · exact hord K hKN hK2n
  · exact ep5R_emp_burgers hE' hK2n
  · refine ep5R_F_bound hF2 hK2n hν₂ (hoH K hKN hK2n) ?_ ?_ (by positivity)
    · rw [ep5R_rpow_rpow, e3]
    · exact (ep5R_two_n_rpow hn2 hη₂).trans (by rw [e4])

/-- **Level `k = 0`**: outside the bad events, `X(−2n,−1) = ∅` forces `E_n^0`. -/
theorem ep5R_zero_det {ν ζ : ℝ} (hζ : 0 < ζ) (hζ2 : ζ < 1 / 2)
    {ν₁ η₁ ν₂ η₂ : ℝ} (e1 : (1 / 2 + ζ) * (2 * ν₁) = 1 / 2 - ζ) (e2 : 2 * η₁ = 1 / 2 - ζ)
    (hη₁ : 0 ≤ η₁) (e3 : (1 / 2 + ζ) * (2 * ν₂) = ν) (e4 : 2 * η₂ = ν)
    (hη₂ : 0 ≤ η₂) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    {n : ℕ} (hn : 16 ≤ n) {X : Seq} (hE : X ∈ ep5_Emp n) (hW : X ∉ ep5R_Bw (1 / 2) ζ n)
    (hF1 : X ∉ ep5R_BF ν₁ η₁ n) (hF2 : X ∉ ep5R_BF ν₂ η₂ n) (hT : X ∉ ep5R_BT (1 / 2) ζ n) :
    X ∈ ep5_E0 ν ζ n := by
  have hE' : ep5_w X (2 * n) = Reduced.empty := hE
  have hn2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set R := (n : ℝ) ^ (1 / 2 - ζ) with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hn1 (by linarith)
  have hn2a : (n : ℝ) ^ (2 * (1 / 2 : ℝ)) = n := by norm_num
  have hoH : ∀ j, j ≤ n → (cO (ep5_w X j) .H : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ζ) := by
    intro j hj
    have hb := ep5R_W_bound (β := 1 / 2) (δ := ζ) (i := j) hW (by omega) (by
      rw [hn2a, Nat.cast_sub (by omega)]; push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith)
    exact (Nat.cast_le.2 ((List.count_le_length).trans (ep5R_emp_nord hE' (by omega)))).trans hb
  have hgood : ∃ j, n / 2 ≤ j ∧ j ≤ n ∧ (n : ℝ) ^ (1 / 2 - ζ) ≤ cO (ep5_w X j) .H ∧
      (n : ℝ) ^ (1 / 2 - ζ) ≤ cO (ep5_w X j) .C := by
    by_contra hng
    push Not at hng
    set ℓ := ep5R_ℓ (1 / 2) n with hℓ
    have hℓP : (ℓ : ℝ) ≤ (n : ℝ) / 8 := by
      have h8 := Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) ^ (2 * (1 / 2 : ℝ)) / 8 by positivity)
      have h8' : (ℓ : ℝ) ≤ (n : ℝ) ^ (2 * (1 / 2 : ℝ)) / 8 := h8
      rw [hn2a] at h8'; exact h8'
    have hwin : n / 2 + 2 * ℓ ≤ n := by
      have h1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
      have : ((n / 2 + 2 * ℓ : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    have hbad : ∀ j, n / 2 ≤ j → j ≤ n / 2 + 2 * ℓ →
        ((cO (ep5_w X j) .H : ℝ) < R ∨ (cO (ep5_w X j) .C : ℝ) < R) := by
      intro j hj1 hj2
      by_cases h : (cO (ep5_w X j) .H : ℝ) < R
      · exact Or.inl h
      · exact Or.inr (hng j hj1 (by omega) (le_of_not_gt h))
    have hFb : ∀ j, n / 2 ≤ j → j ≤ n / 2 + 2 * ℓ → (cF (ep5_w X j) : ℝ) ≤ R := by
      intro j hj1 hj2
      refine ep5R_F_bound hF1 (by omega) hν₁ (hoH j (by omega)) ?_ ?_ (by positivity)
      · rw [ep5R_rpow_rpow, e1]
      · exact (ep5R_two_n_rpow hn2 hη₁).trans (by rw [e2])
    obtain ⟨i, hi1, hi2, hi⟩ := ep5R_core (J := 2 * n) (by omega) hE' hbad hFb
    exact hT ⟨i, by omega, ep5R_tube_mono (by linarith) hi⟩
  have hKdef : ep5_K0 ζ n X = Nat.find hgood := dite_eq_left hgood
  obtain ⟨-, hKn, -⟩ := Nat.find_spec hgood
  rw [← hKdef] at hKn
  refine ⟨hKn, ep5R_emp_burgers hE' (by omega), ?_⟩
  refine ep5R_F_bound hF2 (by omega) hν₂ (hoH _ hKn) ?_ ?_ (by positivity)
  · rw [ep5R_rpow_rpow, e3]
  · exact (ep5R_two_n_rpow hn2 hη₂).trans (by rw [e4])

/-! ### The probability estimates -/

section premises2
variable {p : unitInterval} (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
include Shi Shi2 Sup hSC hp0 hp

/-- Lemma `prop-reduced-empty-event-prob` at a level `k ≥ 1`, for a general level exponent `a`
(the paper's `ξ^k`; see the module docstring for the corrected value `ξ^k/2`). -/
theorem ep5R_level {ν a ζ : ℝ} (hν : coneMu' p < ν) (hν2 : ν < 1 / 2) (ha : 0 < a)
    (ha2 : 2 * a < 1) (hζ : 0 < ζ) (hζa : 10 * ζ ≤ (ν - coneMu' p) * a) :
    ep5R_Neg p (fun n => (ep5R_Ekl ν a ζ n)ᶜ ∩ ep5_Emp n) := by
  have hμ := KR.coneMu'_lt_half hp0 hp
  have hμ0 : 0 ≤ coneMu' p := coneMu'_nonneg
  have h1 : 0 < a * (1 - 2 * ν) := mul_pos ha (by linarith)
  have h2 : ζ * coneMu' p ≤ ζ * (1 / 2) := mul_le_mul_of_nonneg_left hμ.le hζ.le
  have h3 : 0 < a * (1 / 2 - (ν - coneMu' p)) := mul_pos ha (by linarith)
  have hζa' : ζ < a := by nlinarith
  have hpos : 0 < a + 2 * ζ := by linarith
  have hνa : 0 < ν * a := mul_pos (by linarith) ha
  have hμν₁ : coneMu' p < (a - ζ) / (2 * (a + 2 * ζ)) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hμν₂ : coneMu' p < ν * a / (a + 2 * ζ) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  have e1 : (a + 2 * ζ) * (2 * ((a - ζ) / (2 * (a + 2 * ζ)))) = a - ζ := by field_simp
  have e3 : (a + 2 * ζ) * (2 * (ν * a / (a + 2 * ζ))) = 2 * ν * a := by field_simp
  have hU := ((((ep5R_Bw_neg p (β := a) hζ).union (ep5R_Bw_neg p (β := a + ζ) hζ)).union
    (ep5R_BF_neg Shi Shi2 Sup hSC hp0 hp hμν₁ (show 0 < (a - ζ) / 2 by linarith))).union
    (ep5R_BF_neg Shi Shi2 Sup hSC hp0 hp hμν₂ hνa)).union
    (ep5R_BT_neg Shi Shi2 Sup hSC hp0 hp ha hζ)
  obtain ⟨n₁, hn₁⟩ := ep5R_ev_rpow (show 0 < 2 * a by positivity) 16
  obtain ⟨n₂, hn₂⟩ := ep5R_ev_rpow (show 0 < 2 * ζ by positivity) 2
  refine hU.mono (max (max n₁ n₂) 2) fun n hn X ⟨hX, hE⟩ => ?_
  by_contra hc
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨⟨⟨hW1, hW2⟩, hF1⟩, hF2⟩, hT⟩ := hc
  have hν₁0 : 0 ≤ (a - ζ) / (2 * (a + 2 * ζ)) := div_nonneg (by linarith) (by positivity)
  have hν₂0 : 0 ≤ ν * a / (a + 2 * ζ) := div_nonneg hνa.le hpos.le
  exact hX (ep5R_level_det ha2 hζ hζa' e1 (by ring) (by linarith) e3 (by ring) hνa.le hν₁0 hν₂0
    (by omega) (hn₁ n (by omega)) (hn₂ n (by omega)) hE hW1 hW2 hF1 hF2 hT)

/-- Lemma `prop-reduced-empty-event-prob` for `k = 0`. -/
theorem ep5R_zero {ν ζ : ℝ} (hν2 : ν < 1 / 2) (hζ : 0 < ζ)
    (hζν : 20 * ζ ≤ ν - coneMu' p) :
    ep5R_Neg p (fun n => (ep5_E0 ν ζ n)ᶜ ∩ ep5_Emp n) := by
  have hμ := KR.coneMu'_lt_half hp0 hp
  have hμ0 : 0 ≤ coneMu' p := coneMu'_nonneg
  have h2 : ζ * coneMu' p ≤ ζ * (1 / 2) := mul_le_mul_of_nonneg_left hμ.le hζ.le
  have hζ2 : ζ < 1 / 2 := by linarith
  have hpos : 0 < 1 + 2 * ζ := by linarith
  have hμν₁ : coneMu' p < (1 / 2 - ζ) / (1 + 2 * ζ) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  have hμν₂ : coneMu' p < ν / (1 + 2 * ζ) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  have e1 : (1 / 2 + ζ) * (2 * ((1 / 2 - ζ) / (1 + 2 * ζ))) = 1 / 2 - ζ := by
    field_simp
  have e3 : (1 / 2 + ζ) * (2 * (ν / (1 + 2 * ζ))) = ν := by field_simp
  have hU := (((ep5R_Bw_neg p (β := 1 / 2) hζ).union
    (ep5R_BF_neg Shi Shi2 Sup hSC hp0 hp hμν₁ (show 0 < (1 / 2 - ζ) / 2 by linarith))).union
    (ep5R_BF_neg Shi Shi2 Sup hSC hp0 hp hμν₂ (show 0 < ν / 2 by linarith))).union
    (ep5R_BT_neg Shi Shi2 Sup hSC hp0 hp (show (0 : ℝ) < 1 / 2 by norm_num) hζ)
  refine hU.mono 16 fun n hn X ⟨hX, hE⟩ => ?_
  by_contra hc
  simp only [Set.mem_union, not_or] at hc
  obtain ⟨⟨⟨hW, hF1⟩, hF2⟩, hT⟩ := hc
  have hν₁0 : 0 ≤ (1 / 2 - ζ) / (1 + 2 * ζ) := div_nonneg (by linarith) hpos.le
  have hν₂0 : 0 ≤ ν / (1 + 2 * ζ) := div_nonneg (by linarith) hpos.le
  exact hX (ep5R_zero_det hζ hζ2 e1 (by ring) (by linarith) e3 (by ring) (by linarith) hν₁0 hν₂0
    hn hE hW hF1 hF2 hT)

end premises2

/-! ### The skeleton statement is degenerate at `k = 1` -/

lemma ep5R_coneMu'_gt_third (q : ℝ) : 1 / 3 < coneMu' q := by
  unfold coneMu' coneAngle
  have h1 := Real.arctan_lt_pi_div_two (√(1 - 2 * q) / q)
  have h2 := Real.neg_pi_div_two_lt_arctan (√(1 - 2 * q) / q)
  have hπ := Real.pi_pos
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **The skeleton's `E_n^1` is empty** for all admissible parameters and `n ≥ 2`: since
`μ' > 1/3`, `ξ > 2ν > 2μ' > 2/3`, so `n^{2ξ} > n` and condition 1 (`N_n^1 ≤ 2n − 2n^{2ξ} < 0`)
is impossible. Hence `ep5_ReducedStmt` would force `P(X(−2n,−1) = ∅) = o^∞_n(n)`. -/
theorem ep5R_Ek_one_empty {p : unitInterval} {ν ξ ζ : ℝ} (hν : coneMu' p < ν) (hξ : 2 * ν < ξ)
    {n : ℕ} (hn : 2 ≤ n) : ep5_Ek ν ξ ζ 1 n = ∅ := by
  have h3 := ep5R_coneMu'_gt_third (p : ℝ)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < (n : ℝ) ^ (2 * ξ ^ 1) := by
    have := Real.rpow_lt_rpow_of_exponent_lt hn1 (show (1 : ℝ) < 2 * ξ ^ 1 by rw [pow_one]; linarith)
    rwa [Real.rpow_one] at this
  ext X
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hX
  have h0 : (0 : ℝ) ≤ (ep5_N ξ ζ 1 n X : ℝ) := Nat.cast_nonneg _
  have h1 := hX.1
  linarith

/-! ### Corrected statement and main theorem -/

/-- Corrected `E_n^k`: for `k ≥ 1` the level exponent `ξ^k` of the skeleton is replaced by
`ξ^k/2` (orders `n^{ξ^k/2 ± ζ}`, time window `n^{ξ^k}`, `F`-bound `n^{νξ^k}`); `E_n^0` is
unchanged. -/
def ep5R_E' (ν ξ ζ : ℝ) (k n : ℕ) : Set Seq :=
  if k = 0 then ep5_E0 ν ζ n else ep5R_Ekl ν (ξ ^ k / 2) ζ n

/-- Corrected Lemma `prop-reduced-empty-event-prob` (`ep5_ReducedStmt` with `ep5R_E'`). -/
def ep5R_ReducedStmt' (p : unitInterval) : Prop :=
  ∀ ν ξ ζ : ℝ, ∀ kk : ℕ, coneMu' p < ν → ν < 1 / 2 → 2 * ν < ξ → ξ < 1 → 0 < ζ →
    ζ < (ν - coneMu' p) / 100 * ν ^ kk →
    ∀ k ≤ kk, ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p ((ep5R_E' ν ξ ζ k n)ᶜ ∩ ep5_Emp n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(m : ℝ)))

section premises3
variable {p : unitInterval} (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (hSC : Imported.SheffieldCoupling)
    (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
include Shi Shi2 Sup hSC hp0 hp

/-- **Lemma `prop-reduced-empty-event-prob`** (corrected levels `ξ^k/2`, see `ep5R_E'`). -/
theorem ep5_reduced : ep5R_ReducedStmt' p := by
  intro ν ξ ζ kk hν hν2 hξ hξ1 hζ hζk k hk m
  have hμ0 : 0 ≤ coneMu' p := coneMu'_nonneg
  have hν0 : 0 < ν := lt_of_le_of_lt hμ0 hν
  have hνμ : 0 < ν - coneMu' p := by linarith
  have hνk : ν ^ kk ≤ 1 := pow_le_one₀ hν0.le (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hz : 20 * ζ ≤ ν - coneMu' p := by
      have : (ν - coneMu' p) / 100 * ν ^ kk ≤ (ν - coneMu' p) / 100 :=
        mul_le_of_le_one_right (by positivity) hνk
      linarith
    obtain ⟨C, hC⟩ := (ep5R_zero Shi Shi2 Sup hSC hp0 hp hν2 hζ hz).final m
    exact ⟨C, fun n hn => by simpa [ep5R_E'] using hC n hn⟩
  · have hξ0 : 0 < ξ := by linarith
    have hξk : ξ ^ k < 1 := pow_lt_one₀ hξ0.le hξ1 (by omega)
    have hνξ : ν ^ kk ≤ ξ ^ k :=
      (pow_le_pow_of_le_one hν0.le (by linarith) hk).trans
        (pow_le_pow_left₀ hν0.le (by linarith) k)
    have hl : 10 * ζ ≤ (ν - coneMu' p) * (ξ ^ k / 2) := by
      have h1 : (ν - coneMu' p) / 100 * ν ^ kk ≤ (ν - coneMu' p) / 100 * ξ ^ k :=
        mul_le_mul_of_nonneg_left hνξ (by positivity)
      have h2 : 0 ≤ (ν - coneMu' p) * ξ ^ k := by positivity
      nlinarith
    obtain ⟨C, hC⟩ := (ep5R_level Shi Shi2 Sup hSC hp0 hp (a := ξ ^ k / 2) hν hν2
      (by positivity) (by linarith) hζ hl).final m
    exact ⟨C, fun n hn => by simpa [ep5R_E', show k ≠ 0 by omega] using hC n hn⟩

/-- The skeleton statement `ep5_ReducedStmt` itself holds at every level `k` with `2ξ^k < 1`
(and at `k = 0`); it fails at the other levels (`ep5R_Ek_one_empty`). -/
theorem ep5R_reduced_orig :
    ∀ ν ξ ζ : ℝ, ∀ kk : ℕ, coneMu' p < ν → ν < 1 / 2 → 2 * ν < ξ → ξ < 1 → 0 < ζ →
      ζ < (ν - coneMu' p) / 100 * ν ^ kk →
      ∀ k ≤ kk, (k = 0 ∨ 2 * ξ ^ k < 1) → ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        mu p ((ep5_E ν ξ ζ k n)ᶜ ∩ ep5_Emp n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(m : ℝ))) := by
  intro ν ξ ζ kk hν hν2 hξ hξ1 hζ hζk k hk hk2 m
  have hμ0 : 0 ≤ coneMu' p := coneMu'_nonneg
  have hν0 : 0 < ν := lt_of_le_of_lt hμ0 hν
  have hνμ : 0 < ν - coneMu' p := by linarith
  have hνk : ν ^ kk ≤ 1 := pow_le_one₀ hν0.le (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hz : 20 * ζ ≤ ν - coneMu' p := by
      have : (ν - coneMu' p) / 100 * ν ^ kk ≤ (ν - coneMu' p) / 100 :=
        mul_le_of_le_one_right (by positivity) hνk
      linarith
    obtain ⟨C, hC⟩ := (ep5R_zero Shi Shi2 Sup hSC hp0 hp hν2 hζ hz).final m
    exact ⟨C, fun n hn => by simpa [ep5_E] using hC n hn⟩
  · have hk0 : k ≠ 0 := by omega
    have h2k : 2 * ξ ^ k < 1 := hk2.resolve_left hk0
    have hξ0 : 0 < ξ := by linarith
    have hνξ : ν ^ kk ≤ ξ ^ k :=
      (pow_le_pow_of_le_one hν0.le (by linarith) hk).trans
        (pow_le_pow_left₀ hν0.le (by linarith) k)
    have hl : 10 * ζ ≤ (ν - coneMu' p) * ξ ^ k := by
      have h1 : (ν - coneMu' p) / 100 * ν ^ kk ≤ (ν - coneMu' p) / 100 * ξ ^ k :=
        mul_le_mul_of_nonneg_left hνξ (by positivity)
      have h2 : 0 ≤ (ν - coneMu' p) * ξ ^ k := by positivity
      nlinarith
    obtain ⟨C, hC⟩ := (ep5R_level Shi Shi2 Sup hSC hp0 hp (a := ξ ^ k) hν hν2
      (by positivity) h2k hζ hl).final m
    refine ⟨C, fun n hn => ?_⟩
    have e : ep5_E ν ξ ζ k n = ep5R_Ekl ν (ξ ^ k) ζ n := by
      simp only [ep5_E, hk0, ite_false]; rfl
    rw [e]; exact hC n hn

end premises3

/-! ### The skeleton statement contradicts the lower bound of `thm-empty-prob` -/

lemma ep5R_emp_eq (p : unitInterval) (n : ℕ) : mu p (EmptyEvent n) = mu p (ep5_Emp n) := by
  have h := measure_window_back p (fun r => r = Reduced.empty) (2 * n)
  unfold EmptyEvent ep5_Emp ep5_w
  push_cast at h ⊢
  exact h.symm

/-- **`ep5_ReducedStmt` is not provable** (given the lower bound of `thm-empty-prob`): at
`k = 1` the event `E_n^1` of the skeleton is empty (`ep5R_Ek_one_empty`), so the statement would
give `P(X(−2n,−1) = ∅) = o^∞_n(n)`. -/
theorem ep5R_not_orig (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (hR : ep5_ReducedStmt p) (hL : ep5_LowerStmt p) : False := by
  have hμ := KR.coneMu'_lt_half hp0 hp
  have hμ0 : 0 ≤ coneMu' p := coneMu'_nonneg
  set ν := (coneMu' p + 1 / 2) / 2 with hν
  have hν1 : coneMu' p < ν := by rw [hν]; linarith
  have hν2 : ν < 1 / 2 := by rw [hν]; linarith
  have hν0 : 0 < ν := by rw [hν]; linarith
  have hξ1 : 2 * ν < (2 * ν + 1) / 2 := by linarith
  have hξ2 : (2 * ν + 1) / 2 < 1 := by linarith
  have hd : 0 < (ν - coneMu' p) * ν := mul_pos (by linarith) hν0
  set M : ℕ := ⌈2 + 2 * coneMu p⌉₊ + 1 with hM
  obtain ⟨C, hC⟩ := hR ν ((2 * ν + 1) / 2) ((ν - coneMu' p) * ν / 200) 1 hν1 hν2 hξ1 hξ2
    (by positivity) (by rw [pow_one]; nlinarith) 1 le_rfl M
  obtain ⟨N, hN⟩ := hL 1 one_pos
  set C' := max C 0
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, max N 2 ≤ n ∧ C' < n :=
    ⟨max (max N 2) (⌈C'⌉₊ + 1), le_max_left _ _, by
      have := Nat.le_ceil C'
      have h : ((⌈C'⌉₊ + 1 : ℕ) : ℝ) ≤ ((max (max N 2) (⌈C'⌉₊ + 1) : ℕ) : ℝ) :=
        Nat.cast_le.2 (le_max_right _ _)
      rw [Nat.cast_add, Nat.cast_one] at h; linarith⟩
  have hn2' : 2 ≤ n := le_of_max_le_right hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hset : (ep5_E ν ((2 * ν + 1) / 2) ((ν - coneMu' p) * ν / 200) 1 n)ᶜ ∩ ep5_Emp n =
      ep5_Emp n := by
    simp only [ep5_E, one_ne_zero, ite_false]
    rw [ep5R_Ek_one_empty hν1 hξ1 hn2', Set.compl_empty, Set.univ_inter]
  have hup := hC n (by omega)
  rw [hset, ← ep5R_emp_eq] at hup
  have hup' : (mu p (EmptyEvent n)).toReal ≤ C' * (n : ℝ) ^ (-(M : ℝ)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rw [ENNReal.toReal_ofReal'] at this
    refine this.trans (max_le ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hlow := hN n (le_of_max_le_left hn1)
  have hM3 : 3 + 2 * coneMu p ≤ (M : ℝ) := by
    have := Nat.le_ceil (2 + 2 * coneMu p); rw [hM]; push_cast; linarith
  have hpow : (n : ℝ) * (n : ℝ) ^ (-(M : ℝ)) ≤ (n : ℝ) ^ (-1 - 2 * coneMu p - 1) := by
    rw [show (n : ℝ) * (n : ℝ) ^ (-(M : ℝ)) = (n : ℝ) ^ (1 + -(M : ℝ)) by
      rw [Real.rpow_add hn0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have hpos : 0 < (n : ℝ) ^ (-(M : ℝ)) := by positivity
  have : (n : ℝ) * (n : ℝ) ^ (-(M : ℝ)) ≤ C' * (n : ℝ) ^ (-(M : ℝ)) := by linarith
  have := le_of_mul_le_mul_right this hpos
  linarith


end ep5PartReduced

section ep5PartUpper

open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ## Upper bound of `thm-empty-prob` (paper §5.3, tex l.2308–2500)

### A slip in the paper's parameters (and hence in the skeleton)
`μ' = κ/(4(κ−2)) ∈ (1/3, 1/2)` (`ep5U_coneMu'_gt_third`), so `ν ∈ (μ',1/2)` and `ξ ∈ (2ν,1)` force
`ξ > 2/3 > 1/2`. Then `n^{2ξ} > 2n` for large `n`, the cap `⌊2n − n^{2ξ}⌋` is `0`, and
**`E_n^1 = ∅`** for large `n` (`ep5U_E1_empty`). Consequently:
* `ep5_ReducedStmt p` (Lemma `prop-reduced-empty-event-prob` for `k = 1`) would make
  `P(X(−2n,−1) = ∅)` superpolynomially small; it is **false** given the lower bound
  (`ep5U_reduced_false : ep5_LowerStmt p → ¬ ep5_ReducedStmt p`);
* the skeleton-level `ep5U_cap_bound_skel` and `ep5U_upper_skel` hold for degenerate reasons.
The scales are consistent if `ξ^k` is replaced by `ξ^k/2` (`k ≥ 1`) in the definitions of
`N_n^k`, `K_n^k`, `E_n^k`: words of length `≈ n^{ξ^k}` with `≈ n^{ξ^k/2}` orders, `F`-bound
`n^{2ν·ξ^k/2} = n^{νξ^k}` (for `k = 0`: length `n`, orders `n^{1/2}`, `F`-bound `n^ν`, exactly
`E_n^0`). Every step of the paper's argument then works, the result being
`P(⋂_{k ≤ 𝕜} E_n^k) ≤ n^{−1−2μ+(1+μ)ξ^𝕜+o_ζ(1)+o_n(1)}`.

### What is proved
All definitions are redone for an arbitrary exponent sequence `e : ℕ → ℝ` (`ξ^k` ↦ `e k`; the
skeleton is `e k = ξ^k`, by `rfl`: `ep5U_E_skel`). For every `e` with `e 0 = 1/2`,
`e_{m+1} + 2ζ < e_m`, `2ν e_m ≤ e_{m+1}`, `0 ≤ e_{m+1}` (`m < 𝕜`):
* `ep5U_cap_gen`: `P(⋂_{k ≤ 𝕜} E_n^k) ≤ n^{−1−2μ+2(1+μ)e_𝕜+6(1+μ)𝕜ζ+η}` eventually, every `η > 0`;
* `ep5U_cap_bound_half` (`e_k = ξ^k/2`): the paper's `(eqn-reduced-event-cap)` with `ξ^𝕜/2`;
* `ep5U_upper_half`: `ep5_UpperStmt p` from the corrected Lemma `ep5U_ReducedHalfStmt p`;
* `ep5U_cap_bound_skel`, `ep5U_upper_skel`: the skeleton-level statements (degenerate, see above).
Main steps: `ep5U_contain` (the containment in `E_{ñ,2r²,r}^{h,c}`), `ep5U_step` (conditioning on
`K_n^m = j₀` and the realized `(h,c)`; independence of the blocks `[−j₀,−1]` and
`[−2n,−j₀−1]`), `ep5U_step_bound` (`corner_local_upper` plus Potter bounds for `P(I > n)`, `W(k)`),
`ep5U_E0_bound` (`E_n^0 ⊆ {X(−⌊n/2⌋,−1)` has no burgers`}` and `J_reg_var`).

### Minor deviations
* The containment uses `h = N_{H-ord}(X(−K,−1)) + N_F(X(−K,−1))` (realized, `K = K_n^m`) and
  `r = ⌈n^{e_{m+1}+2ζ}⌉ + ⌊n^{2ν e_m}⌋`, `k̃ = 2r²` (the paper's `h = N_H + n^{2νξ^{k−1}}` would
  not give `N_H(u) ≤ h` exactly; its `h` is an upper bound only). The time window
  `K_n^{m+1} ≥ 2n − 2n^{2(e_{m+1}+ζ)} ≥ 2n − 2r²` is used directly.
* `o_n(1)`, `o_ζ(1)`: explicit (`∀ η > 0`, eventually in `n`; `6(1+μ)𝕜ζ`). -/

section Gen

variable (e : ℕ → ℝ)

/-- `N_n^k` with exponent `e k` in place of `ξ^k`. -/
def ep5U_N (ζ : ℝ) (k n : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j : ℕ, (2 * n : ℝ) - 2 * (n : ℝ) ^ (2 * (e k + ζ)) ≤ (j : ℝ) ∧ j ≤ 2 * n ∧
      (ep5_nord (ep5_w X j) : ℝ) ≤ (n : ℝ) ^ (e k + ζ) then Nat.find h else 2 * n + 1

/-- The cap `⌊2n − n^{2 e k}⌋`. -/
def ep5U_cap (k n : ℕ) : ℕ := ⌊(2 * n : ℝ) - (n : ℝ) ^ (2 * e k)⌋₊

/-- `K_n^k` with exponent `e k`. -/
def ep5U_K (ζ : ℝ) (k n : ℕ) (X : Seq) : ℕ :=
  if h : ∃ j, ep5U_N e ζ k n X ≤ j ∧ j ≤ ep5U_cap e k n ∧
      (n : ℝ) ^ (e k - ζ) ≤ cO (ep5_w X j) .H ∧ (n : ℝ) ^ (e k - ζ) ≤ cO (ep5_w X j) .C
    then Nat.find h else ep5U_cap e k n

/-- `E_n^k` (`k ≥ 1`) with exponent `e k`. -/
def ep5U_Ek (ν ζ : ℝ) (k n : ℕ) : Set Seq :=
  {X | (ep5U_N e ζ k n X : ℝ) ≤ 2 * n - 2 * (n : ℝ) ^ (2 * e k) ∧
    ep5U_K e ζ k n X < ep5U_cap e k n ∧
    (ep5_nord (ep5_w X (ep5U_K e ζ k n X)) : ℝ) ≤ (n : ℝ) ^ (e k + 2 * ζ) ∧
    (ep5_w X (ep5U_K e ζ k n X)).burgers = [] ∧
    (cF (ep5_w X (ep5U_K e ζ k n X)) : ℝ) ≤ (n : ℝ) ^ (2 * ν * e k)}

/-- `E_n^k` for all `k ≥ 0`. -/
def ep5U_E (ν ζ : ℝ) (k n : ℕ) : Set Seq := if k = 0 then ep5_E0 ν ζ n else ep5U_Ek e ν ζ k n

/-- `⋂_{j ≤ m} E_n^j`, recursively. -/
def ep5U_D (ν ζ : ℝ) : ℕ → ℕ → Set Seq
  | 0, n => ep5_E0 ν ζ n
  | m + 1, n => ep5U_D ν ζ m n ∩ ep5U_Ek e ν ζ (m + 1) n

/-- The stopping time `K_n^m` of stage `m` (`K_n^0` for `m = 0`). -/
def ep5U_Kst (ζ : ℝ) (m n : ℕ) (X : Seq) : ℕ :=
  if m = 0 then ep5_K0 ζ n X else ep5U_K e ζ m n X

lemma ep5U_N_skel (ξ ζ : ℝ) (k n : ℕ) (X : Seq) :
    ep5_N ξ ζ k n X = ep5U_N (fun k => ξ ^ k) ζ k n X := rfl

lemma ep5U_K_skel (ξ ζ : ℝ) (k n : ℕ) (X : Seq) :
    ep5_K ξ ζ k n X = ep5U_K (fun k => ξ ^ k) ζ k n X := rfl

lemma ep5U_Ek_skel (ν ξ ζ : ℝ) (k n : ℕ) :
    ep5_Ek ν ξ ζ k n = ep5U_Ek (fun k => ξ ^ k) ν ζ k n := rfl

lemma ep5U_E_skel (ν ξ ζ : ℝ) (k n : ℕ) :
    ep5_E ν ξ ζ k n = ep5U_E (fun k => ξ ^ k) ν ζ k n := rfl

lemma ep5U_D_eq (ν ζ : ℝ) (m n : ℕ) :
    ep5U_D e ν ζ m n = ⋂ k ∈ Finset.range (m + 1), ep5U_E e ν ζ k n := by
  induction m with
  | zero => ext X; simp [ep5U_D, ep5U_E]
  | succ m ih =>
    ext X
    simp only [ep5U_D, ih, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h1 k hk
      · simpa [ep5U_E] using h2
    · intro h
      exact ⟨fun k hk => h k (by omega), by simpa [ep5U_E] using h (m + 1) (by omega)⟩

end Gen

/-! ### `Nat.find` with a default -/

lemma ep5U_dfind_eq_iff {P : ℕ → Prop} [DecidablePred P] {d j : ℕ} (hj : j ≠ d) :
    (if h : ∃ i, P i then Nat.find h else d) = j ↔ P j ∧ ∀ i < j, ¬ P i := by
  split_ifs with h
  · rw [Nat.find_eq_iff]
  · push Not at h
    exact ⟨fun h' => absurd h'.symm hj, fun h' => absurd h'.1 (h j)⟩

lemma ep5U_dfind_spec {P : ℕ → Prop} [DecidablePred P] {d : ℕ}
    (hj : (if h : ∃ i, P i then Nat.find h else d) ≠ d) :
    P (if h : ∃ i, P i then Nat.find h else d) ∧
      ∀ i < (if h : ∃ i, P i then Nat.find h else d), ¬ P i :=
  (ep5U_dfind_eq_iff hj).1 rfl

lemma ep5U_spec_congr {P Q : ℕ → Prop} {j : ℕ} (h : ∀ i ≤ j, P i ↔ Q i) :
    (P j ∧ ∀ i < j, ¬ P i) ↔ (Q j ∧ ∀ i < j, ¬ Q i) := by
  rw [h j le_rfl]
  exact and_congr_right' (forall₂_congr fun i hi => by rw [h i hi.le])

/-! ### Words: concatenation facts -/

lemma ep5U_fills_eq {o : Demand} {b : Burger} (h : o.fills b = true) :
    o = .ord b ∨ o = .flex := by
  cases o with
  | ord b' => left; cases b' <;> cases b <;> simp_all [Demand.fills]
  | flex => right; rfl

/-- Burgers of `s` are eaten only by `b`-orders and `F`'s. -/
lemma ep5U_foldl_cB (b : Burger) (os : List Demand) : ∀ s : Reduced,
    cB s b ≤ cB (os.foldl Reduced.fill s) b + os.count (.ord b) + os.count .flex := by
  induction os with
  | nil => intro s; simp
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons, List.count_cons, beq_iff_eq]
    have h := ih (s.fill o)
    rcases XA.fill_cases s o with ⟨y, hy, -, hc⟩ | ⟨-, -, hbur⟩
    · have hcb := hc b
      by_cases hyb : y = b
      · subst hyb
        rcases ep5U_fills_eq hy with rfl | rfl
        · simp only [ite_true] at hcb ⊢
          simp only [reduceCtorEq, ite_false]; omega
        · simp only [ite_true] at hcb ⊢
          simp only [reduceCtorEq, ite_false]; omega
      · simp only [hyb, ite_false] at hcb
        split_ifs <;> omega
    · have : cB (s.fill o) b = cB s b := by simp only [cB, hbur]
      split_ifs <;> omega

/-- Orders already present survive. -/
lemma ep5U_foldl_orders (os : List Demand) : ∀ s : Reduced,
    ∃ t, (os.foldl Reduced.fill s).orders = s.orders ++ t := by
  induction os with
  | nil => intro s; exact ⟨[], by simp⟩
  | cons o os ih =>
    intro s
    simp only [List.foldl_cons]
    obtain ⟨t, ht⟩ := ih (s.fill o)
    rcases XA.fill_cases s o with ⟨y, -, ho, -⟩ | ⟨-, ho, -⟩
    · exact ⟨t, by rw [ht, ho]⟩
    · exact ⟨[o] ++ t, by rw [ht, ho, List.append_assoc]⟩

/-- The facts used for `(eqn-burger-count-lower)`, `(eqn-burger-count-upper)`,
`(eqn-order-upper)`: for `u` (left) and `w` (right) with `R(uw)` burger-free. -/
lemma ep5U_concat_facts (u w : Reduced) (hb : (concatR u w).burgers = []) (b : Burger) :
    cB u b ≤ cO w b + cF w ∧ cO w b ≤ cO (concatR u w) b + cB u b ∧
      cO u b + cF u ≤ cO (concatR u w) b + cF (concatR u w) := by
  have hf : (w.orders.foldl Reduced.fill u).burgers = [] := by
    simp only [concatR] at hb; exact (List.append_eq_nil_iff.1 hb).1
  refine ⟨?_, ?_, ?_⟩
  · have := ep5U_foldl_cB b w.orders u
    have h0 : cB (w.orders.foldl Reduced.fill u) b = 0 := by simp [cB, hf]
    simp only [cO, cF]; omega
  · have := XA.foldl_fill_cO b w.orders u
    simp only [concatR, cO] at this ⊢; omega
  · obtain ⟨t, ht⟩ := ep5U_foldl_orders w.orders u
    simp only [concatR, cO, cF, ht, List.count_append]; omega

lemma ep5U_nord_ge (r : Reduced) (b : Burger) : cO r b + cF r ≤ ep5_nord r :=
  cO_cF_le_length r b

lemma ep5U_burgers_suffix (X : Seq) {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m')
    (hb : (ep5_w X m').burgers = []) : (ep5_w X m).burgers = [] := by
  have e := cl_win_concat X hm (m' - m)
  rw [show m + (m' - m) = m' by omega] at e
  unfold ep5_w at hb
  rw [e] at hb
  simp only [concatR] at hb
  exact (List.append_eq_nil_iff.1 hb).2

lemma ep5U_Jn_anti : Antitone Jn := by
  intro m m' h X hX
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · show (window X (-((0 : ℕ) : ℤ)) (-1)).burgers = []
    rw [PS.window_empty X (by norm_num)]; rfl
  · exact ep5U_burgers_suffix X hm h hX

/-! ### Stopping-time specifications and stage facts -/

section Stage

variable (e : ℕ → ℝ)

/-- The predicate whose first instance is `K_n^0`. -/
def ep5U_P0 (ζ : ℝ) (n : ℕ) (X : Seq) (j : ℕ) : Prop :=
  n / 2 ≤ j ∧ j ≤ n ∧ (n : ℝ) ^ (1 / 2 - ζ) ≤ cO (ep5_w X j) .H ∧
    (n : ℝ) ^ (1 / 2 - ζ) ≤ cO (ep5_w X j) .C

/-- The predicate whose first instance is `N_n^k`. -/
def ep5U_PN (ζ : ℝ) (k n : ℕ) (X : Seq) (j : ℕ) : Prop :=
  (2 * n : ℝ) - 2 * (n : ℝ) ^ (2 * (e k + ζ)) ≤ (j : ℝ) ∧ j ≤ 2 * n ∧
    (ep5_nord (ep5_w X j) : ℝ) ≤ (n : ℝ) ^ (e k + ζ)

/-- The predicate whose first instance is `K_n^k`. -/
def ep5U_PK (ζ : ℝ) (k n : ℕ) (X : Seq) (j : ℕ) : Prop :=
  ep5U_N e ζ k n X ≤ j ∧ j ≤ ep5U_cap e k n ∧
    (n : ℝ) ^ (e k - ζ) ≤ cO (ep5_w X j) .H ∧ (n : ℝ) ^ (e k - ζ) ≤ cO (ep5_w X j) .C

lemma ep5U_K0_def (ζ : ℝ) (n : ℕ) (X : Seq) :
    ep5_K0 ζ n X = if h : ∃ j, ep5U_P0 ζ n X j then Nat.find h else n + 1 := by
  unfold ep5_K0 ep5U_P0; congr; funext h; congr

lemma ep5U_N_def (ζ : ℝ) (k n : ℕ) (X : Seq) :
    ep5U_N e ζ k n X = if h : ∃ j, ep5U_PN e ζ k n X j then Nat.find h else 2 * n + 1 := by
  unfold ep5U_N ep5U_PN; congr; funext h; congr

lemma ep5U_K_def (ζ : ℝ) (k n : ℕ) (X : Seq) :
    ep5U_K e ζ k n X = if h : ∃ j, ep5U_PK e ζ k n X j then Nat.find h else ep5U_cap e k n := by
  unfold ep5U_K ep5U_PK; congr; funext h; congr

variable {e}

lemma ep5U_E0_spec {ν ζ : ℝ} {n : ℕ} {X : Seq} (hX : X ∈ ep5_E0 ν ζ n) :
    ep5U_P0 ζ n X (ep5_K0 ζ n X) ∧ ∀ i < ep5_K0 ζ n X, ¬ ep5U_P0 ζ n X i := by
  have h1 : ep5_K0 ζ n X ≠ n + 1 := by have := hX.1; omega
  rw [ep5U_K0_def] at h1 ⊢
  exact ep5U_dfind_spec h1

lemma ep5U_Ek_specN {ν ζ : ℝ} {k n : ℕ} {X : Seq} (hX : X ∈ ep5U_Ek e ν ζ k n) :
    ep5U_PN e ζ k n X (ep5U_N e ζ k n X) ∧ ∀ i < ep5U_N e ζ k n X, ¬ ep5U_PN e ζ k n X i := by
  have h1 : ep5U_N e ζ k n X ≠ 2 * n + 1 := by
    intro h
    have h2 := hX.1
    rw [h] at h2
    have : (0 : ℝ) ≤ (n : ℝ) ^ (2 * e k) := by positivity
    push_cast at h2; linarith
  rw [ep5U_N_def] at h1 ⊢
  exact ep5U_dfind_spec h1

lemma ep5U_Ek_specK {ν ζ : ℝ} {k n : ℕ} {X : Seq} (hX : X ∈ ep5U_Ek e ν ζ k n) :
    ep5U_PK e ζ k n X (ep5U_K e ζ k n X) ∧ ∀ i < ep5U_K e ζ k n X, ¬ ep5U_PK e ζ k n X i := by
  have h1 : ep5U_K e ζ k n X ≠ ep5U_cap e k n := hX.2.1.ne
  rw [ep5U_K_def] at h1 ⊢
  exact ep5U_dfind_spec h1

lemma ep5U_cap_le {k n : ℕ} {K : ℕ} (h : K < ep5U_cap e k n) :
    (K : ℝ) + 1 ≤ 2 * n - (n : ℝ) ^ (2 * e k) := by
  have h1 : ((K + 1 : ℕ) : ℝ) ≤ ep5U_cap e k n := by exact_mod_cast h
  unfold ep5U_cap at h1 h
  by_cases h0 : 0 ≤ (2 * n : ℝ) - (n : ℝ) ^ (2 * e k)
  · push_cast at h1; exact h1.trans (Nat.floor_le h0)
  · push Not at h0
    rw [Nat.floor_eq_zero.2 (by linarith)] at h
    omega

/-- The facts of a stage `k ≥ 1`. -/
lemma ep5U_Ek_facts {ν ζ : ℝ} {k n : ℕ} {X : Seq} (hX : X ∈ ep5U_Ek e ν ζ k n) :
    (2 * n : ℝ) - 2 * (n : ℝ) ^ (2 * (e k + ζ)) ≤ (ep5U_K e ζ k n X : ℝ) ∧
    (ep5U_K e ζ k n X : ℝ) + 1 ≤ 2 * n - (n : ℝ) ^ (2 * e k) ∧
    (n : ℝ) ^ (e k - ζ) ≤ cO (ep5_w X (ep5U_K e ζ k n X)) .H ∧
    (n : ℝ) ^ (e k - ζ) ≤ cO (ep5_w X (ep5U_K e ζ k n X)) .C := by
  obtain ⟨⟨hN1, -, -⟩, -⟩ := ep5U_Ek_specN hX
  obtain ⟨⟨hK1, -, hK3, hK4⟩, -⟩ := ep5U_Ek_specK hX
  refine ⟨hN1.trans (by exact_mod_cast hK1), ep5U_cap_le hX.2.1, hK3, hK4⟩

/-- Agreement of two words on `[−L, −1]`. -/
def ep5U_Agr (L : ℕ) (X X' : Seq) : Prop := ∀ i ∈ Finset.Icc (-(L : ℤ)) (-1), X i = X' i

lemma ep5U_Agr_symm {L : ℕ} {X X' : Seq} (h : ep5U_Agr L X X') : ep5U_Agr L X' X :=
  fun i hi => (h i hi).symm

lemma ep5U_w_congr {L : ℕ} {X X' : Seq} (h : ep5U_Agr L X X') {i : ℕ} (hi : i ≤ L) :
    ep5_w X i = ep5_w X' i := cl_win_congr h hi

/-- Transfer of stage `0`. -/
lemma ep5U_E0_transfer {ν ζ : ℝ} {n L : ℕ} {X X' : Seq} (hX : X ∈ ep5_E0 ν ζ n)
    (hL : ep5_K0 ζ n X ≤ L) (hA : ep5U_Agr L X X') :
    X' ∈ ep5_E0 ν ζ n ∧ ep5_K0 ζ n X' = ep5_K0 ζ n X := by
  have hspec := ep5U_E0_spec hX
  have hK : ep5_K0 ζ n X' = ep5_K0 ζ n X := by
    rw [ep5U_K0_def ζ n X', ep5U_dfind_eq_iff (by have := hX.1; omega)]
    refine (ep5U_spec_congr fun i hi => ?_).1 hspec
    unfold ep5U_P0; rw [ep5U_w_congr hA (hi.trans hL)]
  refine ⟨?_, hK⟩
  have hw := ep5U_w_congr hA hL
  obtain ⟨h1, h2, h3⟩ := hX
  refine ⟨by rw [hK]; exact h1, by rw [hK, ← hw]; exact h2, by rw [hK, ← hw]; exact h3⟩

/-- Transfer of a stage `k ≥ 1`. -/
lemma ep5U_Ek_transfer {ν ζ : ℝ} {k n L : ℕ} {X X' : Seq} (hX : X ∈ ep5U_Ek e ν ζ k n)
    (hL : ep5U_K e ζ k n X ≤ L) (hA : ep5U_Agr L X X') :
    X' ∈ ep5U_Ek e ν ζ k n ∧ ep5U_K e ζ k n X' = ep5U_K e ζ k n X := by
  have hsN := ep5U_Ek_specN hX
  have hsK := ep5U_Ek_specK hX
  have hNK : ep5U_N e ζ k n X ≤ ep5U_K e ζ k n X := hsK.1.1
  have hN : ep5U_N e ζ k n X' = ep5U_N e ζ k n X := by
    have hne : ep5U_N e ζ k n X ≠ 2 * n + 1 := by
      have := hsN.1.2.1; omega
    rw [ep5U_N_def e ζ k n X', ep5U_dfind_eq_iff hne]
    refine (ep5U_spec_congr fun i hi => ?_).1 hsN
    unfold ep5U_PN; rw [ep5U_w_congr hA (hi.trans (hNK.trans hL))]
  have hK : ep5U_K e ζ k n X' = ep5U_K e ζ k n X := by
    rw [ep5U_K_def e ζ k n X', ep5U_dfind_eq_iff hX.2.1.ne]
    refine (ep5U_spec_congr fun i hi => ?_).1 hsK
    unfold ep5U_PK; rw [ep5U_w_congr hA (hi.trans hL), hN]
  refine ⟨?_, hK⟩
  have hw := ep5U_w_congr hA hL
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX
  exact ⟨by rw [hN]; exact h1, by rw [hK]; exact h2, by rw [hK, ← hw]; exact h3,
    by rw [hK, ← hw]; exact h4, by rw [hK, ← hw]; exact h5⟩

end Stage

/-! ### Stages, transfer of `⋂_{j ≤ m} E_n^j`, and the containment in `E_{ñ,k̃,r}^{h,c}` -/

section Contain

variable {e : ℕ → ℝ}

lemma ep5U_D_last {ν ζ : ℝ} {m n : ℕ} {X : Seq} (hX : X ∈ ep5U_D e ν ζ m n) :
    X ∈ ep5U_E e ν ζ m n := by
  cases m with
  | zero => simpa [ep5U_E, ep5U_D] using hX
  | succ m => simpa [ep5U_E, ep5U_D] using hX.2

/-- Uniform stage facts (`e 0 = 1/2`). -/
lemma ep5U_E_facts (he0 : e 0 = 1 / 2) {ν ζ : ℝ} {m n : ℕ} {X : Seq}
    (hX : X ∈ ep5U_E e ν ζ m n) :
    (ep5U_Kst e ζ m n X : ℝ) ≤ 2 * n - (n : ℝ) ^ (2 * e m) ∧
    (n : ℝ) ^ (e m - ζ) ≤ cO (ep5_w X (ep5U_Kst e ζ m n X)) .H ∧
    (n : ℝ) ^ (e m - ζ) ≤ cO (ep5_w X (ep5U_Kst e ζ m n X)) .C ∧
    (ep5_w X (ep5U_Kst e ζ m n X)).burgers = [] ∧
    (cF (ep5_w X (ep5U_Kst e ζ m n X)) : ℝ) ≤ (n : ℝ) ^ (2 * ν * e m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [ep5U_E, ep5U_Kst, ite_true] at hX ⊢
    obtain ⟨⟨-, -, h3, h4⟩, -⟩ := ep5U_E0_spec hX
    obtain ⟨h1, h2, h5⟩ := hX
    rw [he0]
    refine ⟨?_, h3, h4, h2, ?_⟩
    · rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have : ((ep5_K0 ζ n X : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
      linarith
    · rwa [show 2 * ν * (1 / 2 : ℝ) = ν by ring]
  · have hm0 : m ≠ 0 := by omega
    simp only [ep5U_E, ep5U_Kst, hm0, ite_false] at hX ⊢
    obtain ⟨-, h2, h3, h4⟩ := ep5U_Ek_facts hX
    exact ⟨by linarith, h3, h4, hX.2.2.2.1, hX.2.2.2.2⟩

/-- Consecutive stopping times are ordered (for large `n`). -/
lemma ep5U_Kst_lt (he0 : e 0 = 1 / 2) {ν ζ : ℝ} {m n : ℕ} {X : Seq}
    (hX : X ∈ ep5U_E e ν ζ m n) (hX' : X ∈ ep5U_Ek e ν ζ (m + 1) n)
    (hbig : 2 * (n : ℝ) ^ (2 * (e (m + 1) + ζ)) < (n : ℝ) ^ (2 * e m)) :
    ep5U_Kst e ζ m n X < ep5U_K e ζ (m + 1) n X := by
  have h1 := (ep5U_E_facts he0 hX).1
  have h2 := (ep5U_Ek_facts hX').1
  have : (ep5U_Kst e ζ m n X : ℝ) < ep5U_K e ζ (m + 1) n X := by linarith
  exact_mod_cast this

/-- **Transfer** of `⋂_{j ≤ m} E_n^j` and of `K_n^m` to words agreeing on `[−L,−1]`,
`L ≥ K_n^m`. -/
lemma ep5U_D_transfer (he0 : e 0 = 1 / 2) {ν ζ : ℝ} {n : ℕ} :
    ∀ m : ℕ, (∀ j < m, 2 * (n : ℝ) ^ (2 * (e (j + 1) + ζ)) < (n : ℝ) ^ (2 * e j)) →
      ∀ {L : ℕ} {X X' : Seq}, X ∈ ep5U_D e ν ζ m n → ep5U_Kst e ζ m n X ≤ L →
        ep5U_Agr L X X' → X' ∈ ep5U_D e ν ζ m n ∧ ep5U_Kst e ζ m n X' = ep5U_Kst e ζ m n X := by
  intro m
  induction m with
  | zero =>
    intro _ L X X' hX hL hA
    simp only [ep5U_D, ep5U_Kst, ite_true] at hX hL ⊢
    exact ep5U_E0_transfer hX hL hA
  | succ m ih =>
    intro hbig L X X' hX hL hA
    simp only [ep5U_Kst, Nat.succ_ne_zero, ite_false] at hL ⊢
    have hlt := ep5U_Kst_lt he0 (ep5U_D_last hX.1) hX.2 (hbig m (by omega))
    obtain ⟨h1, -⟩ := ih (fun j hj => hbig j (by omega)) hX.1 (hlt.le.trans hL) hA
    obtain ⟨h2, h3⟩ := ep5U_Ek_transfer hX.2 hL hA
    exact ⟨⟨h1, h2⟩, h3⟩

/-- The conditioning events: `⋂_{j ≤ m} E_n^j`, `K_n^m = j₀`, and the realized values
`h = N_{H-ord} + N_F`, `c = N_{C-ord} + N_F` of `X(−K_n^m,−1)`. -/
def ep5U_A (e : ℕ → ℝ) (ν ζ : ℝ) (m n j₀ h c : ℕ) : Set Seq :=
  {X | X ∈ ep5U_D e ν ζ m n ∧ ep5U_Kst e ζ m n X = j₀ ∧
    cO (ep5_w X j₀) .H + cF (ep5_w X j₀) = h ∧ cO (ep5_w X j₀) .C + cF (ep5_w X j₀) = c}

lemma ep5U_depOn_A (he0 : e 0 = 1 / 2) {ν ζ : ℝ} {m n : ℕ}
    (hbig : ∀ j < m, 2 * (n : ℝ) ^ (2 * (e (j + 1) + ζ)) < (n : ℝ) ^ (2 * e j)) (j₀ h c : ℕ) :
    DepOn (Finset.Icc (-(j₀ : ℤ)) (-1)) (ep5U_A e ν ζ m n j₀ h c) := by
  have key : ∀ X X' : Seq, ep5U_Agr j₀ X X' → X ∈ ep5U_A e ν ζ m n j₀ h c →
      X' ∈ ep5U_A e ν ζ m n j₀ h c := by
    rintro X X' hA ⟨h1, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := ep5U_D_transfer he0 m hbig h1 h2.le hA
    have hw := ep5U_w_congr hA (le_refl j₀)
    exact ⟨h5, h6.trans h2, by rw [← hw]; exact h3, by rw [← hw]; exact h4⟩
  intro X X' hXX
  exact ⟨key X X' hXX, key X' X (ep5U_Agr_symm hXX)⟩

lemma ep5U_A_disj {ν ζ : ℝ} {m n : ℕ} :
    Pairwise (Function.onFun Disjoint fun t : ℕ × ℕ × ℕ => ep5U_A e ν ζ m n t.1 t.2.1 t.2.2) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ hne
  refine Set.disjoint_left.2 fun X h1 h2 => hne ?_
  obtain ⟨-, h1a, h1b, h1c⟩ := h1
  obtain ⟨-, h2a, h2b, h2c⟩ := h2
  dsimp only at h1a h1b h1c h2a h2b h2c
  have : a = a' := h1a.symm.trans h2a
  subst this
  rw [← h1b, ← h2b, ← h1c, ← h2c]

lemma ep5U_A_sub {ν ζ : ℝ} {m n j₀ h c : ℕ} : ep5U_A e ν ζ m n j₀ h c ⊆ ep5U_D e ν ζ m n :=
  fun _ hX => hX.1

/-- The radius `r = ⌈n^{e_{m+1}+2ζ}⌉ + ⌊n^{2ν e_m}⌋`. -/
def ep5U_r (e : ℕ → ℝ) (ν ζ : ℝ) (m n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (e (m + 1) + 2 * ζ)⌉₊ + ⌊(n : ℝ) ^ (2 * ν * e m)⌋₊

lemma ep5U_r_ge {ν ζ : ℝ} (hζ : 0 ≤ ζ) {m n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (2 * (e (m + 1) + ζ)) ≤ (ep5U_r e ν ζ m n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (e (m + 1) + ζ) ≤ (n : ℝ) ^ (e (m + 1) + 2 * ζ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : (n : ℝ) ^ (e (m + 1) + 2 * ζ) ≤ (ep5U_r e ν ζ m n : ℝ) := by
    unfold ep5U_r; push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h3 : (n : ℝ) ^ (2 * (e (m + 1) + ζ)) = ((n : ℝ) ^ (e (m + 1) + ζ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  rw [h3]
  have : 0 ≤ (n : ℝ) ^ (e (m + 1) + ζ) := by positivity
  nlinarith

lemma ep5U_w_zero (X : Seq) : ep5_w X 0 = Reduced.empty := PS.window_empty X (by norm_num)

/-- **The containment** `⋂_{j ≤ m+1} E_n^j ⊆ ⋃ (conditioning event) ∩ θ^{−j₀}E_{ñ,2r²,r}^{h,c}`. -/
lemma ep5U_contain (he0 : e 0 = 1 / 2) {ν ζ : ℝ} (hζ : 0 ≤ ζ) {m n : ℕ} (hn : 1 ≤ n)
    (hbig : 2 * (n : ℝ) ^ (2 * (e (m + 1) + ζ)) < (n : ℝ) ^ (2 * e m))
    (hr : 2 * (ep5U_r e ν ζ m n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * e m))
    {X : Seq} (hX : X ∈ ep5U_D e ν ζ (m + 1) n) :
    let j₀ := ep5U_Kst e ζ m n X
    let h := cO (ep5_w X j₀) .H + cF (ep5_w X j₀)
    let c := cO (ep5_w X j₀) .C + cF (ep5_w X j₀)
    let r := ep5U_r e ν ζ m n
    X ∈ ep5U_A e ν ζ m n j₀ h c ∧ (n : ℝ) ^ (e m - ζ) ≤ ((min h c : ℕ) : ℝ) ∧
      2 * r ^ 2 ≤ 2 * n - j₀ ∧ shiftBy (-(j₀ : ℤ)) X ∈ cornerE (2 * n - j₀) (2 * r ^ 2) r h c := by
  intro j₀ h c r
  obtain ⟨hXm, hXk⟩ := hX
  obtain ⟨f1, f2, f3, -, f5⟩ := ep5U_E_facts he0 (ep5U_D_last hXm)
  obtain ⟨g1, g2, -, -⟩ := ep5U_Ek_facts hXk
  have hlt : j₀ < ep5U_K e ζ (m + 1) n X := ep5U_Kst_lt he0 (ep5U_D_last hXm) hXk hbig
  obtain ⟨-, -, g3, g4, -⟩ := hXk
  set K := ep5U_K e ζ (m + 1) n X with hK
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ a : ℝ, 0 < (n : ℝ) ^ a := fun a => Real.rpow_pos_of_pos (by linarith) a
  have hj₀ : 1 ≤ j₀ := by
    rcases Nat.eq_zero_or_pos j₀ with h0 | h0
    · exfalso
      have := f2
      simp only [j₀] at h0
      rw [h0, ep5U_w_zero] at this
      have := hpos (e m - ζ)
      simp [cO, Reduced.empty] at *; linarith
    · exact h0
  have hr2 := ep5U_r_ge (e := e) (ν := ν) hζ (m := m) hn
  -- nat versions of the bounds
  have hK2n : K ≤ 2 * n := by
    have : (K : ℝ) ≤ 2 * n := by linarith [hpos (2 * e (m + 1))]
    exact_mod_cast this
  have hKlow : 2 * n ≤ K + 2 * r ^ 2 := by
    have : (2 * n : ℝ) ≤ K + 2 * (r : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  have hrn : 2 * r ^ 2 + j₀ ≤ 2 * n := by
    have : 2 * (r : ℝ) ^ 2 + j₀ ≤ 2 * n := by linarith
    exact_mod_cast this
  have hnord : ep5_nord (ep5_w X K) ≤ ⌈(n : ℝ) ^ (e (m + 1) + 2 * ζ)⌉₊ := by
    have := g3.trans (Nat.le_ceil _); exact_mod_cast this
  have hFn : cF (ep5_w X j₀) ≤ ⌊(n : ℝ) ^ (2 * ν * e m)⌋₊ := Nat.le_floor f5
  have hcH : (n : ℝ) ^ (e m - ζ) ≤ (h : ℝ) := by
    simp only [h]; push_cast; linarith [(Nat.cast_nonneg (cF (ep5_w X j₀)) : (0 : ℝ) ≤ _)]
  have hcC : (n : ℝ) ^ (e m - ζ) ≤ (c : ℝ) := by
    simp only [c]; push_cast; linarith [(Nat.cast_nonneg (cF (ep5_w X j₀)) : (0 : ℝ) ≤ _)]
  refine ⟨⟨hXm, rfl, rfl, rfl⟩, ?_, by omega, ?_⟩
  · rcases min_choice h c with hm | hm <;> rw [hm] <;> assumption
  -- the word identity
  set i := K - j₀ with hi
  set Y := shiftBy (-(j₀ : ℤ)) X with hY
  have hwin : ep5_w X K = concatR (window Y (-(i : ℤ)) (-1)) (ep5_w X j₀) := by
    have := cl_win_concat X hj₀ i
    rw [show j₀ + i = K by omega] at this
    exact this
  set u := window Y (-(i : ℤ)) (-1) with hudef
  set w := ep5_w X j₀ with hwdef
  have hb : (concatR u w).burgers = [] := by rw [← hwin]; exact g4
  obtain ⟨aH, bH, cH⟩ := ep5U_concat_facts u w hb .H
  obtain ⟨aC, bC, cC⟩ := ep5U_concat_facts u w hb .C
  have nH := ep5U_nord_ge (concatR u w) .H
  have nC := ep5U_nord_ge (concatR u w) .C
  rw [← hwin] at nH nC cH cC bH bC
  have hr' : r = ⌈(n : ℝ) ^ (e (m + 1) + 2 * ζ)⌉₊ + ⌊(n : ℝ) ^ (2 * ν * e m)⌋₊ := rfl
  refine ⟨i, ?_⟩
  unfold cEv NH NC
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [h, c]) <;> (simp only [← hwdef, ← hudef]) <;> omega

end Contain

/-! ### The conditional step: `P(⋂_{j ≤ m+1} E^j) ≤ P(⋂_{j ≤ m} E^j) · sup P(E_{ñ,2r²,r}^{h,c})` -/

section Step

variable {e : ℕ → ℝ} (p : unitInterval)

lemma ep5U_depOn_cornerE (n k r h c : ℕ) :
    DepOn (Finset.Icc (-(n : ℤ)) (-1)) (cornerE n k r h c) := by
  have key : ∀ X X' : Seq, (∀ i ∈ Finset.Icc (-(n : ℤ)) (-1), X i = X' i) →
      X ∈ cornerE n k r h c → X' ∈ cornerE n k r h c := by
    rintro X X' hXX ⟨j, hj⟩
    exact ⟨j, (cl_cEv_congr hXX hj.2.2.1).1 hj⟩
  intro X X' hXX
  exact ⟨key X X' hXX, key X' X fun i hi => (hXX i hi).symm⟩

/-- **The conditional step** (paper: "we estimate the conditional probability of `E_n^k` given
`⋂_{j<k} E_n^j` by applying assertion 1 of `prop-corner-local` to `X_{−2n} … X_{−K_n^{k−1}−1}`").
The decomposition is over `K_n^m = j₀` and the realized `(h, c)`; the block `X_{−j₀} … X_{−1}`
is independent of the shifted block. -/
theorem ep5U_step (he0 : e 0 = 1 / 2) {ν ζ : ℝ} (hζ : 0 ≤ ζ) {m n : ℕ} (hn : 1 ≤ n)
    (hbig : ∀ j ≤ m, 2 * (n : ℝ) ^ (2 * (e (j + 1) + ζ)) < (n : ℝ) ^ (2 * e j))
    (hr : 2 * (ep5U_r e ν ζ m n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * e m)) (G : ℝ)
    (hG : ∀ n' h c : ℕ, (n : ℝ) ^ (e m - ζ) ≤ ((min h c : ℕ) : ℝ) →
      2 * ep5U_r e ν ζ m n ^ 2 ≤ n' →
      (mu p (cornerE n' (2 * ep5U_r e ν ζ m n ^ 2) (ep5U_r e ν ζ m n) h c)).toReal ≤ G) :
    mu p (ep5U_D e ν ζ (m + 1) n) ≤ mu p (ep5U_D e ν ζ m n) * ENNReal.ofReal G := by
  set r := ep5U_r e ν ζ m n with hrdef
  have hbig' : ∀ j < m, 2 * (n : ℝ) ^ (2 * (e (j + 1) + ζ)) < (n : ℝ) ^ (2 * e j) :=
    fun j hj => hbig j hj.le
  set A : ℕ × ℕ × ℕ → Set Seq := fun t => ep5U_A e ν ζ m n t.1 t.2.1 t.2.2 with hAdef
  set C : ℕ × ℕ × ℕ → Set Seq := fun t =>
    shiftBy (-(t.1 : ℤ)) ⁻¹' cornerE (2 * n - t.1) (2 * r ^ 2) r t.2.1 t.2.2 with hCdef
  have hsub : ep5U_D e ν ζ (m + 1) n ⊆ ⋃ t, A t ∩ C t := by
    intro X hX
    obtain ⟨h1, -, -, h4⟩ := ep5U_contain he0 hζ hn (hbig m le_rfl) hr hX
    exact Set.mem_iUnion.2 ⟨⟨_, _, _⟩, h1, h4⟩
  have hAm : ∀ t, MeasurableSet (A t) := fun t =>
    (ep5U_depOn_A he0 hbig' t.1 t.2.1 t.2.2).measurableSet
  have hprod : ∀ t, mu p (A t ∩ C t) = mu p (A t) * mu p
      (cornerE (2 * n - t.1) (2 * r ^ 2) r t.2.1 t.2.2) := fun t => by
    rw [indep_inter p (disjoint_blocks t.1 (2 * n - t.1))
      (ep5U_depOn_A he0 hbig' t.1 t.2.1 t.2.2)
      (depOn_shift_pre t.1 (2 * n - t.1) (ep5U_depOn_cornerE _ _ _ _ _)),
      mu_shift_pre p t.1 (ep5U_depOn_cornerE _ _ _ _ _)]
  have hle : ∀ t, mu p (A t ∩ C t) ≤ mu p (A t) * ENNReal.ofReal G := fun t => by
    rw [hprod t]
    rcases Set.eq_empty_or_nonempty (A t) with h0 | ⟨X, hX⟩
    · rw [h0]; simp
    · gcongr
      obtain ⟨hXD, hK, hh, hc⟩ := hX
      obtain ⟨f1, f2, f3, -, -⟩ := ep5U_E_facts he0 (ep5U_D_last hXD)
      rw [hK] at f1 f2 f3
      have hmin : (n : ℝ) ^ (e m - ζ) ≤ ((min t.2.1 t.2.2 : ℕ) : ℝ) := by
        rw [← hh, ← hc]
        rcases min_choice (cO (ep5_w X t.1) .H + cF (ep5_w X t.1))
          (cO (ep5_w X t.1) .C + cF (ep5_w X t.1)) with hm | hm <;> rw [hm] <;> push_cast <;>
          linarith [(Nat.cast_nonneg (cF (ep5_w X t.1)) : (0 : ℝ) ≤ _)]
      have hn' : 2 * r ^ 2 ≤ 2 * n - t.1 := by
        have : 2 * (r : ℝ) ^ 2 + t.1 ≤ 2 * n := by linarith
        have : 2 * r ^ 2 + t.1 ≤ 2 * n := by exact_mod_cast this
        omega
      have hb := hG (2 * n - t.1) t.2.1 t.2.2 hmin hn'
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (ENNReal.toReal_nonneg.trans hb)]
      exact hb
  calc mu p (ep5U_D e ν ζ (m + 1) n) ≤ mu p (⋃ t, A t ∩ C t) := measure_mono hsub
    _ ≤ ∑' t, mu p (A t ∩ C t) := measure_iUnion_le _
    _ ≤ ∑' t, mu p (A t) * ENNReal.ofReal G := CompleteLattice.summable.tsum_le_tsum hle CompleteLattice.summable
    _ = (∑' t, mu p (A t)) * ENNReal.ofReal G := ENNReal.tsum_mul_right
    _ ≤ mu p (⋃ t, A t) * ENNReal.ofReal G := by
        gcongr
        exact tsum_meas_le_meas_iUnion_of_disjoint _ hAm ep5U_A_disj
    _ ≤ mu p (ep5U_D e ν ζ m n) * ENNReal.ofReal G := by
        gcongr
        exact Set.iUnion_subset fun t => ep5U_A_sub

end Step

/-! ### Potter-type bounds (slowly varying factors become `n^{o(1)}`) -/

section Potter

/-- `potter` of GMS (`FewFOpt.lean`) with `0 ≤ w` instead of `0 < w`. -/
lemma ep5U_potter {w : ℕ → ℝ} (hw : Antitone w) (h0 : ∀ k, 0 ≤ w k) {s : ℝ} (hs : 0 < s)
    {M0 : ℕ} (hM0 : 1 ≤ M0) (h : ∀ m, M0 ≤ m → w (2 * m) ≤ (2 : ℝ) ^ (-s) * w m) :
    ∀ m : ℕ, M0 ≤ m → w m ≤ 2 ^ s * ((M0 : ℝ) / m) ^ s * w M0 := by
  have hiter : ∀ (i : ℕ), w (2 ^ i * M0) ≤ ((2 : ℝ) ^ (-s)) ^ i * w M0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, show 2 ^ i * 2 * M0 = 2 * (2 ^ i * M0) by ring, pow_succ]
      have h1 := h (2 ^ i * M0) (Nat.le_mul_of_pos_left _ (by positivity))
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-s) := by positivity
      calc w (2 * (2 ^ i * M0)) ≤ 2 ^ (-s) * w (2 ^ i * M0) := h1
        _ ≤ 2 ^ (-s) * (((2 : ℝ) ^ (-s)) ^ i * w M0) := mul_le_mul_of_nonneg_left ih h2
        _ = _ := by ring
  intro m hjm
  set j := M0
  have hj1 : 1 ≤ j := hM0
  set q := m / j
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).2 hjm
  set i := Nat.log 2 q
  have hi1 : 2 ^ i ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hi2 : q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hm1 : 2 ^ i * j ≤ m := le_trans (Nat.mul_le_mul_right j hi1) (Nat.div_mul_le_self m j)
  have hm2 : m < 2 ^ (i + 1) * j := by
    have := Nat.lt_mul_div_succ m (show 0 < j by omega)
    calc m < j * (m / j + 1) := this
      _ ≤ j * 2 ^ (i + 1) := Nat.mul_le_mul_left j hi2
      _ = 2 ^ (i + 1) * j := mul_comm _ _
  have hw1 := (hw hm1).trans (hiter i)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hm0 : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hj1.trans hjm
    linarith
  have hkey : ((2 : ℝ) ^ (-s)) ^ i ≤ 2 ^ s * ((j : ℝ) / m) ^ s := by
    set a : ℝ := (2 : ℝ) ^ s
    have ha : 0 < a := by positivity
    have hpc : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ s = a ^ k := fun k => by
      simp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have hm2' : (m : ℝ) < 2 ^ (i + 1) * j := by exact_mod_cast hm2
    have hlt1 : (1 : ℝ) / 2 ^ (i + 1) < (j : ℝ) / m := by
      rw [div_lt_div_iff₀ (by positivity) hm0]; linarith
    have h2 : ((1 : ℝ) / 2 ^ (i + 1)) ^ s ≤ ((j : ℝ) / m) ^ s :=
      Real.rpow_le_rpow (by positivity) hlt1.le hs.le
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, hpc] at h2
    have e1 : ((2 : ℝ) ^ (-s)) ^ i = (a ^ i)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), inv_pow]
    rw [e1]
    have hai : 0 < a ^ i := by positivity
    calc (a ^ i)⁻¹ = a * (1 / a ^ (i + 1)) := by rw [pow_succ]; field_simp
      _ ≤ a * ((j : ℝ) / m) ^ s := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc w m ≤ ((2 : ℝ) ^ (-s)) ^ i * w j := hw1
    _ ≤ 2 ^ s * ((j : ℝ) / m) ^ s * w j := mul_le_mul_of_nonneg_right hkey (h0 j)

/-- Decay `w m ≤ C m^{−s}` for all `m ≥ 1`. -/
lemma ep5U_decay {w : ℕ → ℝ} (hw : Antitone w) (h0 : ∀ k, 0 ≤ w k) {s : ℝ} (hs : 0 < s)
    {M0 : ℕ} (hM0 : 1 ≤ M0) (h : ∀ m, M0 ≤ m → w (2 * m) ≤ (2 : ℝ) ^ (-s) * w m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → w m ≤ C * (m : ℝ) ^ (-s) := by
  have hP := ep5U_potter hw h0 hs hM0 h
  refine ⟨2 ^ s * (M0 : ℝ) ^ s * w M0 + w 0 * (M0 : ℝ) ^ s,
    add_nonneg (mul_nonneg (by positivity) (h0 _)) (mul_nonneg (h0 _) (by positivity)),
    fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hms : 0 < (m : ℝ) ^ (-s) := Real.rpow_pos_of_pos hm0 _
  rcases le_or_gt M0 m with hle | hlt
  · have := hP m hle
    rw [Real.div_rpow (Nat.cast_nonneg _) hm0.le, div_eq_mul_inv, ← Real.rpow_neg hm0.le] at this
    have h1 : 0 ≤ w 0 * (M0 : ℝ) ^ s * (m : ℝ) ^ (-s) := by
      have := h0 0; positivity
    nlinarith
  · have h1 : w m ≤ w 0 := hw (Nat.zero_le _)
    have h2 : 1 ≤ (M0 : ℝ) ^ s * (m : ℝ) ^ (-s) := by
      rw [Real.rpow_neg hm0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hm0 _),
        one_mul]
      exact Real.rpow_le_rpow hm0.le (by exact_mod_cast hlt.le) hs.le
    have h3 : 0 ≤ 2 ^ s * (M0 : ℝ) ^ s * w M0 * (m : ℝ) ^ (-s) := by
      have := h0 M0; positivity
    have h4 : w 0 ≤ w 0 * ((M0 : ℝ) ^ s * (m : ℝ) ^ (-s)) := le_mul_of_one_le_right (h0 0) h2
    nlinarith

/-- Growth `f m ≤ C m^{s}` for all `m ≥ 1`, for nondecreasing `f`. -/
lemma ep5U_growth {f : ℕ → ℝ} (hf : Monotone f) (h0 : ∀ k, 0 ≤ f k) {s : ℝ} (hs : 0 < s)
    {M0 : ℕ} (hM0 : 1 ≤ M0) (h : ∀ m, M0 ≤ m → f (2 * m) ≤ (2 : ℝ) ^ s * f m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → f m ≤ C * (m : ℝ) ^ s := by
  have hiter : ∀ (i : ℕ), f (2 ^ i * M0) ≤ ((2 : ℝ) ^ s) ^ i * f M0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, show 2 ^ i * 2 * M0 = 2 * (2 ^ i * M0) by ring, pow_succ]
      have h1 := h (2 ^ i * M0) (Nat.le_mul_of_pos_left _ (by positivity))
      calc f (2 * (2 ^ i * M0)) ≤ 2 ^ s * f (2 ^ i * M0) := h1
        _ ≤ 2 ^ s * (((2 : ℝ) ^ s) ^ i * f M0) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
  refine ⟨2 ^ s * f M0 + f M0, add_nonneg (mul_nonneg (by positivity) (h0 _)) (h0 _),
    fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ s := Real.one_le_rpow (by exact_mod_cast hm) hs.le
  rcases le_or_gt M0 m with hjm | hlt
  · set q := m / M0
    have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).2 hjm
    set i := Nat.log 2 q
    have hi1 : 2 ^ i ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hi2 : q < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hm1' : 2 ^ i * M0 ≤ m := le_trans (Nat.mul_le_mul_right M0 hi1) (Nat.div_mul_le_self m M0)
    have hm2 : m ≤ 2 ^ (i + 1) * M0 := by
      have := Nat.lt_mul_div_succ m (show 0 < M0 by omega)
      have : m < M0 * 2 ^ (i + 1) := lt_of_lt_of_le this (Nat.mul_le_mul_left M0 hi2)
      linarith
    have hw1 := (hf hm2).trans (hiter (i + 1))
    -- `(2^s)^i ≤ m^s`
    have hpc : ((2 : ℝ) ^ s) ^ i = ((2 : ℝ) ^ i) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have h2i : ((2 : ℝ) ^ i) ≤ m := by
      have : 2 ^ i ≤ m := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hm1'
      exact_mod_cast this
    have hk : ((2 : ℝ) ^ s) ^ i ≤ (m : ℝ) ^ s := by
      rw [hpc]; exact Real.rpow_le_rpow (by positivity) h2i hs.le
    have h3 : ((2 : ℝ) ^ s) ^ (i + 1) * f M0 ≤ 2 ^ s * f M0 * (m : ℝ) ^ s := by
      rw [pow_succ]
      have := h0 M0
      have : 0 ≤ 2 ^ s * f M0 := by positivity
      nlinarith
    have : 0 ≤ f M0 * (m : ℝ) ^ s := by have := h0 M0; positivity
    nlinarith
  · have h1 : f m ≤ f M0 := hf hlt.le
    have : 0 ≤ 2 ^ s * f M0 * (m : ℝ) ^ s := by have := h0 M0; positivity
    have h4 : f M0 ≤ f M0 * (m : ℝ) ^ s := le_mul_of_one_le_right (h0 M0) hm1
    nlinarith

/-- `C n^a < n^b` eventually, for `a < b`. -/
lemma ep5U_ev_lt (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a < (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < b - a)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop C, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Function.comp] at hn
  have : (n : ℝ) ^ b = (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by
    rw [← Real.rpow_add hn0]; ring_nf
  rw [this]
  exact mul_lt_mul_of_pos_right hn (Real.rpow_pos_of_pos hn0 _)

end Potter

/-! ### Power bounds for `P(I > n)`, `W(k) = ∑_{j ≤ k} P(P > j)`, `P(J > n)` and `P(E_{n,k,r}^{h,c})` -/

section Powers

lemma ep5U_rpow_two_mul {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ 2) ^ a = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `P(I > N) ≤ C N^{−s}` for `s < μ` (from `P(I > n) = ψ₀(n) n^{−μ}`). -/
lemma ep5U_Vt_decay {p : unitInterval} {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t)
    (hψsv : IsSlowlyVarying ψ₀)
    (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))
    {s : ℝ} (hs0 : 0 < s) (hsμ : s < coneMu p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → Vt p N ≤ C * (N : ℝ) ^ (-s) := by
  have hlim := (hψsv 2 two_pos).comp tendsto_natCast_atTop_atTop
  have h1 : (1 : ℝ) < 2 ^ (coneMu p - s) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds h1))
  refine ep5U_decay (M0 := max M1 1) (fun i j h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Igt_anti h))) (fun _ => ENNReal.toReal_nonneg) hs0 (le_max_right _ _)
    fun m hm => ?_
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hr := hM1 m ((le_max_left _ _).trans hm)
  simp only [Function.comp] at hr
  rw [div_lt_iff₀ (hψpos _)] at hr
  rw [hψ _ (by omega), hψ m hm1]
  push_cast
  rw [Real.mul_rpow (by norm_num) hm0.le]
  have e2 : (2 : ℝ) ^ (-s) = 2 ^ (coneMu p - s) * 2 ^ (-coneMu p) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e2]
  have hp1 : 0 < (2 : ℝ) ^ (-coneMu p) := by positivity
  have hp2 : 0 < (m : ℝ) ^ (-coneMu p) := Real.rpow_pos_of_pos hm0 _
  have := mul_le_mul_of_nonneg_right hr.le (mul_pos hp1 hp2).le
  nlinarith

/-- `W(k) ≤ C k^{s}` for `s > μ` (from `ψ₂(k) k^μ = W(k)` with `ψ₂` slowly varying). -/
lemma ep5U_clW_growth {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hpos : ∀ t, 0 < psi2 p t)
    (hsv : IsSlowlyVarying (psi2 p)) {s : ℝ} (hs : coneMu p < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → clW p k ≤ C * (k : ℝ) ^ s := by
  have hμ0 := coneMu_pos hp0
  have heq : ∀ k : ℕ, 1 ≤ k → clW p k = psi2 p k * (k : ℝ) ^ coneMu p := fun k hk => by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [cl_psi2_eq p hk, mul_assoc, ← Real.rpow_add hk0]; simp
  have hlim := (hsv 2 two_pos).comp tendsto_natCast_atTop_atTop
  have h1 : (1 : ℝ) < 2 ^ (s - coneMu p) := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds h1))
  refine ep5U_growth (M0 := max M1 1) (fun _ _ h => clW_mono p h) (fun k => (clW_pos p k).le) (by linarith)
    (le_max_right _ _) fun m hm => ?_
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hr := hM1 m ((le_max_left _ _).trans hm)
  simp only [Function.comp] at hr
  rw [div_lt_iff₀ (hpos _)] at hr
  rw [heq _ (by omega), heq m hm1]
  push_cast
  rw [Real.mul_rpow (by norm_num) hm0.le]
  have e2 : (2 : ℝ) ^ s = 2 ^ (s - coneMu p) * 2 ^ coneMu p := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e2]
  have hp1 : 0 < (2 : ℝ) ^ coneMu p := by positivity
  have hp2 : 0 < (m : ℝ) ^ coneMu p := Real.rpow_pos_of_pos hm0 _
  have := mul_le_mul_of_nonneg_right hr.le (mul_pos hp1 hp2).le
  nlinarith

/-- `P(J > N) ≤ C N^{−s}` for `s < μ` (GMS `prop-J-reg-var` plus a Potter bound). Here
`Jn N = {X(−N,−1)` has no burgers`}`. -/
lemma ep5U_J_decay (hSC : Imported.SheffieldCoupling) (Shi : Imported.Shimura43)
    (Shi2 : Imported.Shimura2) (Sup : Imported.BMSupport) (NotMin : Imported.BMNotAtMin)
    (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    {s : ℝ} (hs0 : 0 < s) (hsμ : s < coneMu p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → (mu p (Jn N)).toReal ≤ C * (N : ℝ) ^ (-s) := by
  obtain ⟨Cc⟩ := hSC p hp0 hp
  have hRV := PS.J_reg_var Shi Shi2 Sup NotMin MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp 2 one_lt_two
  have hlt : (2 : ℝ) ^ (-coneMu p) < 2 ^ (-s) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 ((hRV.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds hlt))
  set u : ℕ → ℝ := fun N => (mu p (Jn N)).toReal with hu
  have hanti : Antitone u := fun i j h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (ep5U_Jn_anti h))
  refine ep5U_decay (M0 := max M1 1) hanti (fun _ => ENNReal.toReal_nonneg) hs0
    (le_max_right _ _) fun m hm => ?_
  have h1 := hM1 m ((le_max_left _ _).trans hm)
  simp only [Function.comp_apply, Nat.floor_natCast] at h1
  rw [show ⌊(2 : ℝ) * m⌋₊ = 2 * m by exact_mod_cast Nat.floor_natCast (2 * m)] at h1
  change u (2 * m) / u m < _ at h1
  rcases (ENNReal.toReal_nonneg : 0 ≤ u m).lt_or_eq with hpos | h0
  · rw [div_lt_iff₀ hpos] at h1; exact h1.le
  · have : u (2 * m) ≤ u m := hanti (by omega)
    have h0' : u m = 0 := h0.symm
    rw [h0'] at this ⊢
    simp only [mul_zero]; exact this

end Powers

/-! ### The corner estimate as a power of `n`, and the cap bound -/

section Cap

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
  (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian) (NotMin : Imported.BMNotAtMin)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT hp0 hp1 in
/-- Assertion 1 of `prop-corner-local` with `k = 2r²`, the slowly varying factors absorbed:
`P(E_{n',2r²,r}^{h,c}) ≤ K' (h∧c)^{−2−2μ+δ} r^{2+2μ+δ}`. -/
lemma ep5U_corner_pow {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t) (hψsv : IsSlowlyVarying ψ₀)
    (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 2 * coneMu p) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ n' r h c : ℕ, 1 ≤ r → 1 ≤ h → 1 ≤ c → 2 * r ^ 2 ≤ n' →
      (mu p (cornerE n' (2 * r ^ 2) r h c)).toReal ≤
        K' * ((min h c : ℕ) : ℝ) ^ (-(2 + 2 * coneMu p) + δ) * (r : ℝ) ^ (2 + 2 * coneMu p + δ) := by
  set μ := coneMu p with hμ
  have hμ0 : 0 < μ := coneMu_pos hp0
  obtain ⟨K, hK, hup⟩ := corner_local_upper hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT
    hp0 hp1 hψpos hψsv hψ 2 one_lt_two
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  obtain ⟨hp2pos, hp2sv, -⟩ := P_interval_reg_var p Shi Shi2 Sup MU MC ML RT Cc.B Cc.hB Cc.hind
    hp0 hp1 ψ₀ hψ
  obtain ⟨Cv, hCv0, hCv⟩ := ep5U_Vt_decay hψpos hψsv hψ (s := μ - δ / 2) (by linarith)
    (by linarith)
  obtain ⟨Cw, hCw0, hCw⟩ := ep5U_clW_growth hp0 hp2pos hp2sv (s := μ + δ / 2) (by linarith)
  refine ⟨K * (Cv * Cw * 2 ^ (1 + μ)), by positivity, fun n' r h c hr hh hc hk => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hb := hup n' (2 * r ^ 2) r h c hr hh hc hk (by push_cast; linarith)
    (by push_cast; nlinarith)
  set s := min h c with hsdef
  have hs1 : 1 ≤ s := le_min hh hc
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  -- `ψ₀((h∧c)²) ≤ Cv (h∧c)^δ`
  have hA : ψ₀ ((s : ℝ) ^ 2) ≤ Cv * (s : ℝ) ^ δ := by
    have e1 := hψ (s ^ 2) (Nat.one_le_pow _ _ hs1)
    have e2 := hCv (s ^ 2) (Nat.one_le_pow _ _ hs1)
    unfold Vt at e2
    rw [e1] at e2
    push_cast at e2
    have hx : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
    have e3 : ((s : ℝ) ^ 2) ^ (-(μ - δ / 2)) = ((s : ℝ) ^ 2) ^ (δ / 2) * ((s : ℝ) ^ 2) ^ (-μ) := by
      rw [← Real.rpow_add hx]; ring_nf
    rw [e3, ← mul_assoc] at e2
    have h4 := le_of_mul_le_mul_right e2 (Real.rpow_pos_of_pos hx _)
    rw [ep5U_rpow_two_mul hs0.le, show 2 * (δ / 2) = δ by ring] at h4
    exact h4
  -- `ψ₂(r²) ≤ Cw r^δ`
  have hB : psi2 p ((r : ℝ) ^ 2) ≤ Cw * (r : ℝ) ^ δ := by
    have e1 := cl_psi2_eq p (Nat.one_le_pow 2 r hr)
    have e2 := hCw (r ^ 2) (Nat.one_le_pow _ _ hr)
    push_cast at e1 e2
    rw [e1]
    have hx : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right e2 (Real.rpow_pos_of_pos hx (-μ)).le
    rw [mul_assoc, ← Real.rpow_add hx, show μ + δ / 2 + -μ = δ / 2 by ring,
      ep5U_rpow_two_mul hr0.le (δ / 2), show 2 * (δ / 2) = δ by ring] at this
    exact this
  have hC : ((2 * r ^ 2 : ℕ) : ℝ) ^ (1 + μ) = 2 ^ (1 + μ) * (r : ℝ) ^ (2 + 2 * μ) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity), ep5U_rpow_two_mul hr0.le]
    ring_nf
  rw [hC] at hb
  have hψ0 : 0 ≤ ψ₀ ((s : ℝ) ^ 2) := (hψpos _).le
  have hp20 : 0 ≤ psi2 p ((r : ℝ) ^ 2) := (hp2pos _).le
  refine hb.trans ?_
  have hsμ : 0 ≤ (s : ℝ) ^ (-2 - 2 * μ) := by positivity
  calc K * (ψ₀ ((s : ℝ) ^ 2) * psi2 p ((r : ℝ) ^ 2) * (s : ℝ) ^ (-2 - 2 * μ) *
        (2 ^ (1 + μ) * (r : ℝ) ^ (2 + 2 * μ)))
      ≤ K * (Cv * (s : ℝ) ^ δ * (Cw * (r : ℝ) ^ δ) * (s : ℝ) ^ (-2 - 2 * μ) *
        (2 ^ (1 + μ) * (r : ℝ) ^ (2 + 2 * μ))) := by gcongr
    _ = K * (Cv * Cw * 2 ^ (1 + μ)) * ((s : ℝ) ^ δ * (s : ℝ) ^ (-2 - 2 * μ)) *
        ((r : ℝ) ^ δ * (r : ℝ) ^ (2 + 2 * μ)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hr0]; ring_nf

lemma ep5U_r_le {e : ℕ → ℝ} {ν ζ : ℝ} (hζ : 0 ≤ ζ) {m n : ℕ} (hn : 1 ≤ n)
    (he1 : 0 ≤ e (m + 1)) (hF : 2 * ν * e m ≤ e (m + 1)) :
    (ep5U_r e ν ζ m n : ℝ) ≤ 3 * (n : ℝ) ^ (e (m + 1) + 2 * ζ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (e (m + 1) + 2 * ζ) := Real.one_le_rpow hn1 (by linarith)
  have h2 : (n : ℝ) ^ (2 * ν * e m) ≤ (n : ℝ) ^ (e (m + 1) + 2 * ζ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  unfold ep5U_r; push_cast
  have h3 := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) (e (m + 1) + 2 * ζ))).le
  have h4 := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (2 * ν * e m))
  linarith

/-- The large-`n` requirements of the step `m → m+1`. -/
lemma ep5U_ev_big {e : ℕ → ℝ} {ν ζ : ℝ} (hζ : 0 ≤ ζ) {m : ℕ}
    (hdec : e (m + 1) + 2 * ζ < e m) (he1 : 0 ≤ e (m + 1)) (hF : 2 * ν * e m ≤ e (m + 1)) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ (2 * (e (m + 1) + ζ)) < (n : ℝ) ^ (2 * e m) ∧
      2 * (ep5U_r e ν ζ m n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * e m) := by
  filter_upwards [ep5U_ev_lt 2 (show 2 * (e (m + 1) + ζ) < 2 * e m by linarith),
    ep5U_ev_lt 18 (show 2 * (e (m + 1) + 2 * ζ) < 2 * e m by linarith),
    eventually_ge_atTop 1] with n h1 h2 hn
  refine ⟨h1, ?_⟩
  have h3 := ep5U_r_le (ν := ν) hζ hn he1 hF
  have h4 : 0 ≤ (ep5U_r e ν ζ m n : ℝ) := Nat.cast_nonneg _
  have h5 : (n : ℝ) ^ (2 * (e (m + 1) + 2 * ζ)) = ((n : ℝ) ^ (e (m + 1) + 2 * ζ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf
  rw [h5] at h2
  nlinarith

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT hp0 hp1 in
/-- **The per-step bound**: on `⋂_{j ≤ m} E_n^j`, the conditional probability of `E_n^{m+1}` is at
most `n^{−2(1+μ)(e_m − e_{m+1}) + 6(1+μ)ζ + η}`. -/
lemma ep5U_step_bound {ψ₀ : ℝ → ℝ} (hψpos : ∀ t, 0 < ψ₀ t) (hψsv : IsSlowlyVarying ψ₀)
    (hψ : ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p))
    {e : ℕ → ℝ} {ν ζ : ℝ} (hζ : 0 ≤ ζ) {m : ℕ} (he1 : 0 ≤ e (m + 1))
    (hF : 2 * ν * e m ≤ e (m + 1)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ n' h c : ℕ, (n : ℝ) ^ (e m - ζ) ≤ ((min h c : ℕ) : ℝ) →
      2 * ep5U_r e ν ζ m n ^ 2 ≤ n' →
      (mu p (cornerE n' (2 * ep5U_r e ν ζ m n ^ 2) (ep5U_r e ν ζ m n) h c)).toReal ≤
        (n : ℝ) ^ ((2 + 2 * coneMu p) * (e (m + 1) - e m) + 6 * (1 + coneMu p) * ζ + η) := by
  set μ := coneMu p with hμ
  have hμ0 : 0 < μ := coneMu_pos hp0
  have hμ1 : μ < 1 := coneMu_lt_one hp0
  set Λ := |e m| + |e (m + 1)| + |ζ| + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set δ := min μ (η / (2 * Λ)) with hδ
  have hδ0 : 0 < δ := lt_min hμ0 (by positivity)
  have hδμ : δ < 2 * μ := (min_le_left _ _).trans_lt (by linarith)
  have hδΛ : δ * Λ ≤ η / 2 := by
    have := min_le_right μ (η / (2 * Λ))
    calc δ * Λ ≤ η / (2 * Λ) * Λ := mul_le_mul_of_nonneg_right this hΛ0.le
      _ = η / 2 := by field_simp
  obtain ⟨K', hK'0, hK'⟩ := ep5U_corner_pow hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT
    hp0 hp1 hψpos hψsv hψ hδ0 hδμ
  set b := 2 + 2 * μ + δ with hb
  have hb0 : 0 < b := by positivity
  filter_upwards [ep5U_ev_lt (K' * 3 ^ b) (show (0 : ℝ) < η / 2 by positivity),
    eventually_ge_atTop 1] with n hnK hn n' h c hmin hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set r := ep5U_r e ν ζ m n with hr
  have hrle := ep5U_r_le (ν := ν) hζ hn he1 hF
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by
      have := Real.one_le_rpow hn1 (show 0 ≤ e (m + 1) + 2 * ζ by linarith)
      have h2 : (n : ℝ) ^ (e (m + 1) + 2 * ζ) ≤ ⌈(n : ℝ) ^ (e (m + 1) + 2 * ζ)⌉₊ := Nat.le_ceil _
      simp only [r, ep5U_r]; push_cast; linarith [(Nat.cast_nonneg ⌊(n : ℝ) ^ (2 * ν * e m)⌋₊ :
        (0 : ℝ) ≤ _)]
    exact_mod_cast this
  have hpos : 0 < (n : ℝ) ^ (e m - ζ) := Real.rpow_pos_of_pos hn0 _
  have hmin1 : 1 ≤ min h c := by
    have : (0 : ℝ) < ((min h c : ℕ) : ℝ) := lt_of_lt_of_le hpos hmin
    exact_mod_cast this
  have hh1 : 1 ≤ h := hmin1.trans (min_le_left _ _)
  have hc1 : 1 ≤ c := hmin1.trans (min_le_right _ _)
  refine (hK' n' r h c hr1 hh1 hc1 hk).trans ?_
  -- the two power bounds
  have hs : ((min h c : ℕ) : ℝ) ^ (-(2 + 2 * μ) + δ) ≤
      (n : ℝ) ^ ((e m - ζ) * (-(2 + 2 * μ) + δ)) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos hpos hmin (by linarith)
  have hrb : (r : ℝ) ^ b ≤ 3 ^ b * (n : ℝ) ^ ((e (m + 1) + 2 * ζ) * b) := by
    rw [Real.rpow_mul hn0.le, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrle hb0.le
  have hK3 : K' * 3 ^ b ≤ (n : ℝ) ^ (η / 2) := by
    have := hnK; rw [Real.rpow_zero, mul_one] at this; exact this.le
  -- the exponent
  set E := (e m - ζ) * (-(2 + 2 * μ) + δ) + (e (m + 1) + 2 * ζ) * b with hE
  have hEle : E + η / 2 ≤ (2 + 2 * μ) * (e (m + 1) - e m) + 6 * (1 + μ) * ζ + η := by
    have h1 : δ * (e m - ζ + (e (m + 1) + 2 * ζ)) ≤ δ * Λ := by
      apply mul_le_mul_of_nonneg_left _ hδ0.le
      have := le_abs_self (e m); have := le_abs_self (e (m + 1)); have := le_abs_self ζ
      have := neg_abs_le ζ
      linarith
    have : E = (2 + 2 * μ) * (e (m + 1) - e m) + 6 * (1 + μ) * ζ +
        δ * (e m - ζ + (e (m + 1) + 2 * ζ)) := by rw [hE, hb]; ring
    linarith
  have hsn : 0 ≤ ((min h c : ℕ) : ℝ) ^ (-(2 + 2 * μ) + δ) := by positivity
  calc K' * ((min h c : ℕ) : ℝ) ^ (-(2 + 2 * μ) + δ) * (r : ℝ) ^ b
      ≤ K' * (n : ℝ) ^ ((e m - ζ) * (-(2 + 2 * μ) + δ)) *
          (3 ^ b * (n : ℝ) ^ ((e (m + 1) + 2 * ζ) * b)) := by gcongr
    _ = (K' * 3 ^ b) * (n : ℝ) ^ E := by rw [hE, Real.rpow_add hn0]; ring
    _ ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ E := by gcongr
    _ = (n : ℝ) ^ (E + η / 2) := by rw [← Real.rpow_add hn0]; ring_nf
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hEle

/-- `E_n^0 ⊆ {X(−⌊n/2⌋,−1)` has no burgers`}` (GMS Lemma 6.1). -/
lemma ep5U_E0_sub_Jn {ν ζ : ℝ} {n : ℕ} (hn : 2 ≤ n) : ep5_E0 ν ζ n ⊆ Jn (n / 2) := by
  intro X hX
  obtain ⟨⟨h1, -⟩, -⟩ := ep5U_E0_spec hX
  exact ep5U_burgers_suffix X (by omega) h1 hX.2.1

include hSC Shi Shi2 Sup NotMin MU MC ML hp0 hp1 in
/-- **`(eqn-empty-E0-prob)`**: `P(E_n^0) ≤ n^{−μ+η}` for large `n`. -/
lemma ep5U_E0_bound {ν ζ η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (mu p (ep5_E0 ν ζ n)).toReal ≤ (n : ℝ) ^ (-coneMu p + η) := by
  set μ := coneMu p with hμ
  have hμ0 : 0 < μ := coneMu_pos hp0
  set s := μ - min (η / 2) (μ / 2) with hs
  have hs0 : 0 < s := by have := min_le_right (η / 2) (μ / 2); linarith
  have hsη : -s ≤ -μ + η / 2 := by have := min_le_left (η / 2) (μ / 2); linarith
  obtain ⟨C, hC0, hC⟩ := ep5U_J_decay hSC Shi Shi2 Sup NotMin MU MC ML hp0 hp1 hs0
    (by have : 0 < min (η / 2) (μ / 2) := lt_min (by positivity) (by positivity); linarith)
  filter_upwards [ep5U_ev_lt (C * 4 ^ s) (show (0 : ℝ) < η / 2 by positivity),
    eventually_ge_atTop 2] with n hnC hn
  have hn1 : (1 : ℝ) ≤ n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (mu p (ep5_E0 ν ζ n)).toReal ≤ (mu p (Jn (n / 2))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (ep5U_E0_sub_Jn hn))
  have h2 := hC (n / 2) (by omega)
  have h3 : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 4 * (n / 2) := by omega
    have : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h4 : ((n / 2 : ℕ) : ℝ) ^ (-s) ≤ ((n : ℝ) / 4) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
  rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
    div_inv_eq_mul] at h4
  have h5 : (n : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-μ + η / 2) := Real.rpow_le_rpow_of_exponent_le hn1 hsη
  have h6 : C * 4 ^ s ≤ (n : ℝ) ^ (η / 2) := by
    have := hnC; rw [Real.rpow_zero, mul_one] at this; exact this.le
  calc (mu p (ep5_E0 ν ζ n)).toReal ≤ C * ((n : ℝ) ^ (-s) * 4 ^ s) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h4 hC0))
    _ = (C * 4 ^ s) * (n : ℝ) ^ (-s) := by ring
    _ ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (-μ + η / 2) := by gcongr
    _ = (n : ℝ) ^ (-μ + η) := by rw [← Real.rpow_add hn0]; ring_nf

end Cap

/-! ### The cap bound `(eqn-reduced-event-cap)` for general exponents -/

section CapGen

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
  (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian) (NotMin : Imported.BMNotAtMin)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

/-- The exponent `−1 − 2μ + 2(1+μ) e_m + 6(1+μ) m ζ` after `m` steps. -/
def ep5U_expo (μ : ℝ) (e : ℕ → ℝ) (ζ : ℝ) (m : ℕ) : ℝ :=
  -1 - 2 * μ + 2 * (1 + μ) * e m + 6 * (1 + μ) * m * ζ

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT NotMin hp0 hp1 in
/-- **`(eqn-reduced-event-cap)` for a general exponent sequence.** Let `e 0 = 1/2`, `ζ ≥ 0`, and
for `m < 𝕜`: `e_{m+1} + 2ζ < e_m`, `2ν e_m ≤ e_{m+1}`, `0 ≤ e_{m+1}`. Then for every `η > 0`,
eventually in `n`,
`P(⋂_{k ≤ 𝕜} E_n^k) ≤ n^{−1−2μ+2(1+μ)e_𝕜 + 6(1+μ)𝕜ζ + η}`. -/
theorem ep5U_cap_gen (e : ℕ → ℝ) (he0 : e 0 = 1 / 2) {ν ζ : ℝ} (hζ : 0 ≤ ζ) (kk : ℕ)
    (hdec : ∀ m < kk, e (m + 1) + 2 * ζ < e m) (hF : ∀ m < kk, 2 * ν * e m ≤ e (m + 1))
    (hpos : ∀ m < kk, 0 ≤ e (m + 1)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (mu p (ep5U_D e ν ζ kk n)).toReal ≤
      (n : ℝ) ^ (ep5U_expo (coneMu p) e ζ kk + η) := by
  set μ := coneMu p with hμ
  obtain ⟨Cc⟩ := hSC p hp0 hp1
  obtain ⟨ψ₀, hψpos, hψsv, hψ⟩ := I_reg_var_repr Shi Shi2 Sup MU MC ML Cc.B Cc.hB Cc.hind p hp0 hp1
  have hbigAll : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range kk,
      2 * (n : ℝ) ^ (2 * (e (j + 1) + ζ)) < (n : ℝ) ^ (2 * e j) ∧
        2 * (ep5U_r e ν ζ j n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * e j) :=
    (Filter.eventually_all_finset _).2 fun j hj => by
      have hj' := Finset.mem_range.1 hj
      exact ep5U_ev_big hζ (hdec j hj') (hpos j hj') (hF j hj')
  suffices H : ∀ m, m ≤ kk → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      (mu p (ep5U_D e ν ζ m n)).toReal ≤ (n : ℝ) ^ (ep5U_expo μ e ζ m + η) from H kk le_rfl η hη
  intro m
  induction m with
  | zero =>
    intro _ η hη
    have h := ep5U_E0_bound hSC Shi Shi2 Sup MU MC ML NotMin hp0 hp1 (ν := ν) (ζ := ζ) hη
    have he : ep5U_expo μ e ζ 0 = -μ := by simp only [ep5U_expo, he0]; push_cast; ring
    simpa only [ep5U_D, he] using h
  | succ m ih =>
    intro hm η hη
    filter_upwards [ih (by omega) (η / 2) (by positivity),
      ep5U_step_bound hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT hp0 hp1 hψpos hψsv hψ
        (e := e) (ν := ν) hζ (m := m) (hpos m (by omega)) (hF m (by omega))
        (show 0 < η / 2 by positivity),
      hbigAll, eventually_ge_atTop 1] with n h1 h2 h3 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set G := (n : ℝ) ^ ((2 + 2 * μ) * (e (m + 1) - e m) + 6 * (1 + μ) * ζ + η / 2) with hG
    have hstep := ep5U_step p he0 hζ hn (m := m) (ν := ν)
      (fun j hj => (h3 j (Finset.mem_range.2 (by omega))).1)
      (h3 m (Finset.mem_range.2 (by omega))).2 G h2
    have hfin : mu p (ep5U_D e ν ζ m n) * ENNReal.ofReal G ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
    have hG0 : 0 ≤ G := by positivity
    calc (mu p (ep5U_D e ν ζ (m + 1) n)).toReal
        ≤ (mu p (ep5U_D e ν ζ m n) * ENNReal.ofReal G).toReal := ENNReal.toReal_mono hfin hstep
      _ = (mu p (ep5U_D e ν ζ m n)).toReal * G := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hG0]
      _ ≤ (n : ℝ) ^ (ep5U_expo μ e ζ m + η / 2) * G := by gcongr
      _ = (n : ℝ) ^ (ep5U_expo μ e ζ (m + 1) + η) := by
          rw [hG, ← Real.rpow_add hn0]; congr 1; simp only [ep5U_expo]; push_cast; ring

end CapGen

/-! ### Specializations -/

lemma ep5U_coneMu'_gt_third (p : ℝ) : 1 / 3 < coneMu' p := by
  unfold coneMu' coneAngle
  have h1 := Real.arctan_lt_pi_div_two (√(1 - 2 * p) / p)
  have h2 := Real.neg_pi_div_two_lt_arctan (√(1 - 2 * p) / p)
  rw [lt_div_iff₀ (by linarith [Real.pi_pos])]
  linarith [Real.pi_pos]

/-- With the skeleton's parameters (`ξ > 2ν > 2μ' > 2/3`), `2n − n^{2ξ} < 0` for large `n`, so the
cap `⌊2n − n^{2ξ}⌋` is `0` and **`E_n^1 = ∅`**. -/
lemma ep5U_E1_empty {ν ξ ζ : ℝ} (hξ : 1 / 2 < ξ) :
    ∀ᶠ n : ℕ in atTop, ep5_Ek ν ξ ζ 1 n = ∅ := by
  filter_upwards [ep5U_ev_lt 2 (show (1 : ℝ) < 2 * ξ ^ 1 by rw [pow_one]; linarith)] with n hn
  rw [Real.rpow_one] at hn
  ext X
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hX
  have h := hX.2.1
  rw [ep5U_K_skel, ep5U_Ek_skel] at *
  have : ep5_cap ξ 1 n = 0 := Nat.floor_eq_zero.2 (by linarith)
  change _ < ep5_cap ξ 1 n at h
  omega

lemma ep5U_xi_gt_half {p : unitInterval} {ν ξ : ℝ} (hν : coneMu' p < ν) (hξ : 2 * ν < ξ) :
    1 / 2 < ξ := by
  have := ep5U_coneMu'_gt_third p; linarith

/-- **`(eqn-reduced-event-cap)`, for the skeleton's events** (`e k = ξ^k`), in the form: for fixed
`ν ∈ (μ',1/2)`, `ξ ∈ (2ν,1)`, `𝕜`, and every `ε > 0`, there is `ζ₀ > 0` such that for
`ζ ∈ (0,ζ₀)` there is `N` with `P(⋂_{k ≤ 𝕜} E_n^k) ≤ n^{−1−2μ+2(1+μ)ξ^𝕜+ε}` for `n ≥ N`.
**Degenerate**: for `𝕜 ≥ 1` the left side is `0` for large `n` (`ep5U_E1_empty`), and for `𝕜 = 0`
the right side is `n^{1+ε} ≥ 1`. The meaningful version is `ep5U_cap_bound_half`. -/
theorem ep5U_cap_bound_skel (p : unitInterval) (ν ξ : ℝ) (kk : ℕ)
    (hν : coneMu' p < ν) (_hν2 : ν < 1 / 2) (hξ : 2 * ν < ξ) (_hξ1 : ξ < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, 0 < ζ → ζ < ζ₀ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (mu p (⋂ k ∈ Finset.range (kk + 1), ep5_E ν ξ ζ k n)).toReal ≤
        (n : ℝ) ^ (-1 - 2 * coneMu p + 2 * (1 + coneMu p) * ξ ^ kk + ε) := by
  intro ε hε
  refine ⟨1, one_pos, fun ζ _ _ => ?_⟩
  rcases Nat.eq_zero_or_pos kk with rfl | hkk
  · refine ⟨1, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (mu p (⋂ k ∈ Finset.range (0 + 1), ep5_E ν ξ ζ k n)).toReal ≤ 1 := measureReal_le_one
    refine h1.trans (Real.one_le_rpow hn1 ?_)
    simp only [pow_zero, mul_one]; linarith
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (ep5U_E1_empty (ν := ν) (ζ := ζ)
      (ep5U_xi_gt_half hν hξ))
    refine ⟨N, fun n hn => ?_⟩
    have hsub : (⋂ k ∈ Finset.range (kk + 1), ep5_E ν ξ ζ k n) ⊆ ∅ := by
      intro X hX
      have := Set.mem_iInter₂.1 hX 1 (Finset.mem_range.2 (by omega))
      simp only [ep5_E, one_ne_zero, ite_false] at this
      rw [hN n hn] at this; exact this
    rw [Set.subset_empty_iff.1 hsub, measure_empty, ENNReal.toReal_zero]
    positivity

section Final

variable (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
  (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
  (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
  (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
  (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian) (NotMin : Imported.BMNotAtMin)
  {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)

/-- The corrected exponents `e_k = ξ^k/2` (so `e_0 = 1/2`). -/
def ep5U_eh (ξ : ℝ) (k : ℕ) : ℝ := ξ ^ k / 2

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT NotMin hp0 hp1 in
/-- **`(eqn-reduced-event-cap)` for the corrected events** (`ξ^k` replaced by `ξ^k/2` in the
definitions of `N_n^k`, `K_n^k`, `E_n^k`, `k ≥ 1`): for fixed `ν ∈ (μ',1/2)`, `ξ ∈ (2ν,1)`, `𝕜` and
every `ε > 0` there is `ζ₀ > 0` such that for `ζ ∈ (0,ζ₀)` there is `N` with
`P(⋂_{k ≤ 𝕜} E_n^k) ≤ n^{−1−2μ+(1+μ)ξ^𝕜+ε}` for `n ≥ N`. -/
theorem ep5U_cap_bound_half (ν ξ : ℝ) (kk : ℕ) (hν : coneMu' p < ν) (hξ : 2 * ν < ξ)
    (hξ1 : ξ < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ : ℝ, 0 < ζ → ζ < ζ₀ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (mu p (⋂ k ∈ Finset.range (kk + 1), ep5U_E (ep5U_eh ξ) ν ζ k n)).toReal ≤
        (n : ℝ) ^ (-1 - 2 * coneMu p + (1 + coneMu p) * ξ ^ kk + ε) := by
  intro ε hε
  set μ := coneMu p with hμ
  have hμ0 : 0 < μ := coneMu_pos hp0
  have hν0 : 0 < ν := lt_of_le_of_lt coneMu'_nonneg hν
  have hξ0 : 0 < ξ := by linarith
  have hξk : 0 < ξ ^ kk := pow_pos hξ0 kk
  set ζ₀ := min (ξ ^ kk * (1 - ξ) / 8) (ε / (12 * (1 + μ) * (kk + 1))) with hζ₀
  have hζ₀0 : 0 < ζ₀ := lt_min (by nlinarith) (by positivity)
  refine ⟨ζ₀, hζ₀0, fun ζ hζ hζζ => ?_⟩
  have hdec : ∀ m < kk, ep5U_eh ξ (m + 1) + 2 * ζ < ep5U_eh ξ m := fun m hm => by
    have h1 : ξ ^ kk ≤ ξ ^ m := pow_le_pow_of_le_one hξ0.le hξ1.le hm.le
    have h2 : ζ < ξ ^ kk * (1 - ξ) / 8 := hζζ.trans_le (min_le_left _ _)
    simp only [ep5U_eh, pow_succ]
    nlinarith
  have hF : ∀ m < kk, 2 * ν * ep5U_eh ξ m ≤ ep5U_eh ξ (m + 1) := fun m _ => by
    simp only [ep5U_eh, pow_succ]
    have := pow_pos hξ0 m
    nlinarith
  have hpos : ∀ m < kk, 0 ≤ ep5U_eh ξ (m + 1) := fun m _ => by
    simp only [ep5U_eh]; positivity
  have he0 : ep5U_eh ξ 0 = 1 / 2 := by simp [ep5U_eh]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ep5U_cap_gen hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC
    ML RT NotMin hp0 hp1 (ep5U_eh ξ) he0 (ν := ν) hζ.le kk hdec hF hpos
    (show 0 < ε / 2 by positivity))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  rw [← ep5U_D_eq]
  refine (hN n ((le_max_left _ _).trans hn)).trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
  have h3 : 6 * (1 + μ) * (kk : ℝ) * ζ ≤ ε / 2 := by
    have h2 : ζ < ε / (12 * (1 + μ) * (kk + 1)) := hζζ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    have : 6 * (1 + μ) * (kk : ℝ) * ζ ≤ 6 * (1 + μ) * ((kk : ℝ) + 1) * ζ := by
      have : 0 ≤ 6 * (1 + μ) * ζ := by positivity
      nlinarith
    nlinarith
  simp only [ep5U_expo, ep5U_eh]
  linarith

/-- **Translation invariance**: `P(X(1,2n) = ∅) = P(X(−2n,−1) = ∅)`. -/
lemma ep5U_empty_shift (p : unitInterval) (n : ℕ) : mu p (EmptyEvent n) = mu p (ep5_Emp n) := by
  have hE : EmptyEvent n = shiftBy ((2 * n + 1 : ℕ) : ℤ) ⁻¹' ep5_Emp n := by
    ext X
    simp only [EmptyEvent, ep5_Emp, ep5_w, Set.mem_ofPred_eq, Set.mem_preimage, window_shiftBy]
    rw [show -((2 * n : ℕ) : ℤ) + ((2 * n + 1 : ℕ) : ℤ) = 1 by push_cast; ring,
      show (-1 : ℤ) + ((2 * n + 1 : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring]
    push_cast; rfl
  have hm : MeasurableSet (ep5_Emp n) :=
    (depOn_window (a := -((2 * n : ℕ) : ℤ)) (b := -1) (fun r => r = Reduced.empty)).measurableSet
  rw [hE]
  exact (Sheffield.Proved.VC.mp_shiftBy p _).measure_preimage hm.nullMeasurableSet

/-- A bound `μ ≤ ofReal (C n^{−m})` gives `μ.toReal ≤ |C| n^{−m}`. -/
lemma ep5U_toReal_le {a : ℝ≥0∞} {C x : ℝ} (hx : 0 ≤ x) (h : a ≤ ENNReal.ofReal (C * x)) :
    a.toReal ≤ |C| * x := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal'] at h1
  refine h1.trans (max_le ?_ (by positivity))
  exact mul_le_mul_of_nonneg_right (le_abs_self C) hx

/-- With the skeleton's events, `ep5_ReducedStmt p` alone forces `P(X(−2n,−1) = ∅)` to decay
faster than every power (because `E_n^1 = ∅` for large `n`). -/
lemma ep5U_red_superpoly (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hRed : ep5_ReducedStmt p)
    (m : ℕ) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (mu p (EmptyEvent n)).toReal ≤ C * (n : ℝ) ^ (-(m : ℝ)) := by
  set μ' := coneMu' p
  have hμ'0 : 0 ≤ μ' := coneMu'_nonneg
  have hμ'1 : μ' < 1 / 2 := by
    unfold μ' coneMu' coneAngle
    have h1 : 0 < √(1 - 2 * (p : ℝ)) / p := div_pos (Real.sqrt_pos.2 (by linarith)) hp0
    have h2 : 0 < Real.arctan (√(1 - 2 * (p : ℝ)) / p) := Real.arctan_pos.2 h1
    rw [div_lt_iff₀ (by linarith [Real.pi_pos])]
    nlinarith [Real.pi_pos]
  set ν := (μ' + 1 / 2) / 2
  set ξ := ν + 1 / 2
  set ζ := (ν - μ') / 100 * ν ^ 1 / 2
  have hν1 : μ' < ν := by simp only [ν]; linarith
  have hν2 : ν < 1 / 2 := by simp only [ν]; linarith
  have hν0 : 0 < ν := by linarith
  have hνμ : 0 < ν - μ' := by linarith
  have hζ0 : 0 < ζ := by simp only [ζ]; positivity
  have hζ1 : ζ < (ν - μ') / 100 * ν ^ 1 := by
    have : 0 < (ν - μ') / 100 * ν ^ 1 := by positivity
    simp only [ζ]; linarith
  obtain ⟨C, hC⟩ := hRed ν ξ ζ 1 hν1 hν2 (by simp only [ξ]; linarith) (by simp only [ξ]; linarith)
    hζ0 hζ1 1 le_rfl m
  refine ⟨|C|, ?_⟩
  filter_upwards [ep5U_E1_empty (ν := ν) (ζ := ζ) (show 1 / 2 < ξ by simp only [ξ]; linarith),
    eventually_ge_atTop 1] with n hn hn1
  rw [ep5U_empty_shift]
  have hsub : ep5_Emp n ⊆ (ep5_E ν ξ ζ 1 n)ᶜ ∩ ep5_Emp n := by
    intro X hX
    refine ⟨?_, hX⟩
    simp only [ep5_E, one_ne_zero, ite_false, hn, Set.compl_empty, Set.mem_univ]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (ep5U_toReal_le (by positivity) (hC n hn1))

/-- **The skeleton's `ep5_ReducedStmt` is false** (given the lower bound of `thm-empty-prob`):
with `ξ > 2ν > 2μ' > 2/3` the event `E_n^1` is empty for large `n`. -/
theorem ep5U_reduced_false (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hL : ep5_LowerStmt p) : ¬ ep5_ReducedStmt p := by
  intro hRed
  have hμ1 : coneMu p < 1 := coneMu_lt_one hp0
  obtain ⟨C, hC⟩ := ep5U_red_superpoly hp0 hp1 hRed 4
  obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := ((hC.and (ep5U_ev_lt C (show -((4 : ℕ) : ℝ) < -1 - 2 * coneMu p - 1 / 2 by
    push_cast; linarith))).and (eventually_ge_atTop N)).exists
  exact absurd (hN n hn.2) (not_le.2 (lt_of_le_of_lt hn.1.1 hn.1.2))

/-- **Upper bound of `thm-empty-prob`, for the skeleton's statement** (`hRed = ep5_ReducedStmt p`).
**Degenerate**: since `E_n^1 = ∅` for large `n`, `hRed` alone gives the bound (and `hRed` is
refutable, `ep5U_reduced_false`). The meaningful version is `ep5U_upper_half`. -/
theorem ep5U_upper_skel (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) (hRed : ep5_ReducedStmt p) :
    ep5_UpperStmt p := by
  intro ε hε
  have hμ1 : coneMu p < 1 := coneMu_lt_one hp0
  obtain ⟨C, hC⟩ := ep5U_red_superpoly hp0 hp hRed 3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hC.and (ep5U_ev_lt C
    (show -((3 : ℕ) : ℝ) < -1 - 2 * coneMu p + ε by push_cast; linarith)))
  exact ⟨N, fun n hn => (hN n hn).1.trans (hN n hn).2.le⟩

/-- `prop-reduced-empty-event-prob` for the corrected events (`ξ^k/2` in place of `ξ^k`). -/
def ep5U_ReducedHalfStmt (p : unitInterval) : Prop :=
  ∀ ν ξ ζ : ℝ, ∀ kk : ℕ, coneMu' p < ν → ν < 1 / 2 → 2 * ν < ξ → ξ < 1 → 0 < ζ →
    ζ < (ν - coneMu' p) / 100 * ν ^ kk →
    ∀ k ≤ kk, ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      mu p ((ep5U_E (ep5U_eh ξ) ν ζ k n)ᶜ ∩ ep5_Emp n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(m : ℝ)))

include hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT NotMin hp0 hp1 in
/-- **Upper bound of `thm-empty-prob`** (corrected events): `P(X(1,2n) = ∅) ≤ n^{−1−2μ+ε}` for
large `n`, from `(eqn-reduced-event-cap)` and Lemma `prop-reduced-empty-event-prob` (hypothesis). -/
theorem ep5U_upper_half (hRed : ep5U_ReducedHalfStmt p) : ep5_UpperStmt p := by
  intro ε hε
  set μ := coneMu p with hμ
  have hμ0 : 0 < μ := coneMu_pos hp0
  have hμ1 : μ < 1 := coneMu_lt_one hp0
  set μ' := coneMu' p
  have hμ'0 : 0 ≤ μ' := coneMu'_nonneg
  have hμ'1 : μ' < 1 / 2 := by
    unfold μ' coneMu' coneAngle
    have h1 : 0 < √(1 - 2 * (p : ℝ)) / p := div_pos (Real.sqrt_pos.2 (by linarith)) hp0
    have h2 : 0 < Real.arctan (√(1 - 2 * (p : ℝ)) / p) := Real.arctan_pos.2 h1
    rw [div_lt_iff₀ (by linarith [Real.pi_pos])]
    nlinarith [Real.pi_pos]
  set ν := (μ' + 1 / 2) / 2
  set ξ := ν + 1 / 2
  have hν1 : μ' < ν := by simp only [ν]; linarith
  have hν2 : ν < 1 / 2 := by simp only [ν]; linarith
  have hν0 : 0 < ν := by linarith
  have hξ : 2 * ν < ξ := by simp only [ξ]; linarith
  have hξ1 : ξ < 1 := by simp only [ξ]; linarith
  obtain ⟨kk, hkk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (3 * (1 + μ)) by positivity) hξ1
  obtain ⟨ζ₀, hζ₀, hcap⟩ := ep5U_cap_bound_half hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT
    NotMin hp0 hp1 ν ξ kk hν1 hξ hξ1 (ε / 3) (by positivity)
  set ζ := min (ζ₀ / 2) ((ν - μ') / 100 * ν ^ kk / 2) with hζdef
  have hb : 0 < (ν - μ') / 100 * ν ^ kk := by
    have : 0 < ν - μ' := by linarith
    positivity
  have hζ0 : 0 < ζ := lt_min (by positivity) (by positivity)
  have hζ1 : ζ < ζ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hζ2 : ζ < (ν - μ') / 100 * ν ^ kk := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨N1, hN1⟩ := hcap ζ hζ0 hζ1
  have hR := hRed ν ξ ζ kk hν1 hν2 hξ hξ1 hζ0 hζ2
  have hC : ∀ k, ∃ C : ℝ, k ≤ kk → ∀ n : ℕ, 1 ≤ n →
      mu p ((ep5U_E (ep5U_eh ξ) ν ζ k n)ᶜ ∩ ep5_Emp n) ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-((3 : ℕ) : ℝ))) := fun k => by
    by_cases hk : k ≤ kk
    · obtain ⟨C, hC⟩ := hR k hk 3; exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose C hC using hC
  set S := ∑ k ∈ Finset.range (kk + 1), |C k| with hS
  set a := -1 - 2 * μ + 2 * ε / 3 with ha
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (((ep5U_ev_lt S (show -((3 : ℕ) : ℝ) < a by
    simp only [ha]; push_cast; linarith)).and (ep5U_ev_lt 2 (show a < -1 - 2 * μ + ε by
    simp only [ha]; linarith))).and (eventually_ge_atTop 1))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, hn1⟩ := hN2 n ((le_max_right _ _).trans hn)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set F := ⋂ k ∈ Finset.range (kk + 1), ep5U_E (ep5U_eh ξ) ν ζ k n
  set G : ℕ → Set Seq := fun k => (ep5U_E (ep5U_eh ξ) ν ζ k n)ᶜ ∩ ep5_Emp n
  have hsub : ep5_Emp n ⊆ F ∪ ⋃ k ∈ Finset.range (kk + 1), G k := by
    intro X hX
    by_cases hall : ∀ k ∈ Finset.range (kk + 1), X ∈ ep5U_E (ep5U_eh ξ) ν ζ k n
    · exact Or.inl (Set.mem_iInter₂.2 hall)
    · push Not at hall
      obtain ⟨k, hk, hXk⟩ := hall
      exact Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, hXk, hX⟩)
  have hF : (mu p F).toReal ≤ (n : ℝ) ^ (-1 - 2 * μ + (1 + μ) * ξ ^ kk + ε / 3) :=
    hN1 n ((le_max_left _ _).trans hn)
  have hFa : (n : ℝ) ^ (-1 - 2 * μ + (1 + μ) * ξ ^ kk + ε / 3) ≤ (n : ℝ) ^ a := by
    refine Real.rpow_le_rpow_of_exponent_le hn1' ?_
    have : (1 + μ) * ξ ^ kk ≤ ε / 3 := by
      rw [lt_div_iff₀ (by positivity)] at hkk; linarith
    simp only [ha]; linarith
  have hG : ∀ k ∈ Finset.range (kk + 1), (mu p (G k)).toReal ≤
      |C k| * (n : ℝ) ^ (-((3 : ℕ) : ℝ)) := fun k hk =>
    ep5U_toReal_le (by positivity) (hC k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) n hn1)
  rw [ep5U_empty_shift]
  have hU : (mu p (ep5_Emp n)).toReal ≤
      (mu p F).toReal + ∑ k ∈ Finset.range (kk + 1), (mu p (G k)).toReal := by
    simp only [← measureReal_def]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    gcongr
    exact measureReal_biUnion_finset_le _ _
  have hsum : ∑ k ∈ Finset.range (kk + 1), (mu p (G k)).toReal ≤ S * (n : ℝ) ^ (-((3 : ℕ) : ℝ)) := by
    rw [hS, Finset.sum_mul]; exact Finset.sum_le_sum hG
  have h1' : S * (n : ℝ) ^ (-((3 : ℕ) : ℝ)) ≤ (n : ℝ) ^ a := h1.le
  have h2' : 2 * (n : ℝ) ^ a ≤ (n : ℝ) ^ (-1 - 2 * μ + ε) := h2.le
  linarith

end Final

end ep5PartUpper

/-! ## Assembly: `thm-empty-prob` -/

section ep5Main

/-- The two corrected forms of `prop-reduced-empty-event-prob` (`ep5R_E'` and
`ep5U_E (ep5U_eh ξ)`) concern the same events. -/
lemma ep5_E'_eq (ν ξ ζ : ℝ) (k n : ℕ) : ep5U_E (ep5U_eh ξ) ν ζ k n = ep5R_E' ν ξ ζ k n := by
  unfold ep5U_E ep5R_E'
  split_ifs <;> rfl

lemma ep5_reduced_half {p : unitInterval} (h : ep5R_ReducedStmt' p) : ep5U_ReducedHalfStmt p := by
  intro ν ξ ζ kk h1 h2 h3 h4 h5 h6 k hk m
  obtain ⟨C, hC⟩ := h ν ξ ζ kk h1 h2 h3 h4 h5 h6 k hk m
  exact ⟨C, fun n hn => by rw [ep5_E'_eq]; exact hC n hn⟩

/-- **Upper bound of `thm-empty-prob`**: `P(X(1,2n) = ∅) ≤ n^{−1−2μ+ε}` for large `n`
(with the corrected stopping-time scales `ξ^k/2`, see `ep5R_E'`). -/
theorem ep5_upper (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
    (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian) (NotMin : Imported.BMNotAtMin)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : ep5_UpperStmt p :=
  ep5U_upper_half hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT NotMin hp0 hp1
    (ep5_reduced_half (ep5_reduced Shi Shi2 Sup hSC hp0 hp1))

/-- **Theorem `thm-empty-prob`**: `P(X(1,2n) = ∅) = n^{−1−2μ+o_n(1)}`, i.e. for every `ε > 0`,
`n^{−1−2μ−ε} ≤ P(X(1,2n) = ∅) ≤ n^{−1−2μ+ε}` for all large `n`. -/
theorem thm_empty_prob (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hNA : Imported.NormalAttraction) (hDoney : Imported.DoneyLLT)
    (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform) (MC : Imported.MinCDFCont)
    (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian) (NotMin : Imported.BMNotAtMin)
    (hM : Imported.ZMarkovHeatKernel)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (-1 - 2 * coneMu p - ε) ≤ (mu p (EmptyEvent n)).toReal ∧
        (mu p (EmptyEvent n)).toReal ≤ (n : ℝ) ^ (-1 - 2 * coneMu p + ε) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ep5_lower hSC Shi Shi2 hM p hp0 hp1 ε hε
  obtain ⟨N₂, h₂⟩ := ep5_upper hSC hLC hHJ hNA hDoney Shi Shi2 Sup MU MC ML RT NotMin hp0 hp1 ε hε
  exact ⟨max N₁ N₂, fun n hn =>
    ⟨h₁ n ((le_max_left _ _).trans hn), h₂ n ((le_max_right _ _).trans hn)⟩⟩

end ep5Main

-- END PARTS

end FK2
end GMS
