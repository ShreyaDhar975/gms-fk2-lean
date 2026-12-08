import FV.LargeBlockLen
import FV.ShieldRegTime
import GMSConeTimes.MapSurr2
import GMSConeTimes.MapRank

/-!
# FV §10 (l.3805-4381): definitions for the large-block statement (FV_PLAN U4, 38-43)

## The finite closed word and its map

A closed word is `X_1 ⋯ X_N` (`N = 2n`) with `X(1,N) = ∅` (`fvl_closed`). To use the
infinite-volume map layer of `gms-cone-times-lean` we embed it in the bi-infinite word
`fvl_hat N X`, equal to `X` on `[1,N]` and to the filler `⋯ h H h H ⋯` (`fvl_fill`) elsewhere.
On `[0,N)` the triangle data `loopNext`, `partner`, `InS ∘ quadB` of `fvl_hat N X` only read
`X_1 ⋯ X_N`; reduced mod `N` they are the finite FK-decorated map of Sheffield's bijection with
the cyclic convention `λ(N) = λ(0)` (FV l.3829): `fvl_nx` (the loop permutation `π`),
`fvl_pt` (the partner across the diagonal), `fvl_dS` (the diagonal of the quadrilateral lies in
`S`). Triangles are labelled by `[0,N)` (`t(k)` has Q-edges `λ(k)`, `λ(π k)`).

The finite map is used intrinsically: loops are `π`-orbits (`fvl_orb`), complementary
components are connected components of the triangle adjacency off the loop (`fvl_comp`),
`Area(U) = #U`, `Len(∂U)` is the number of diagonals shared by `U` and the loop (`fvl_bdry`),
and a component is primal if its boundary diagonals are in `S` (`fvl_primal`). These are the
finite analogues of `GMS.FK.comp`, `bdryLen`, `IsPrimalComp`.

`fvl_Iso N X X' σ`: `σ` is an isomorphism of the decorated maps (bijection of triangle labels
commuting with `π`, the partner map and the `S`-flag).

## The intrinsic good-edge event `𝒟_n(e;a,b)` (l.4182-4207)

`fvl_SH N X r e ℓ U`: the loop `ℓ` has a *small filled hull containing `e`*: `e ∉ ℓ`, `U` is a
complementary component of `ℓ` with `|U| ≥ N - r`, and `U` and the component of `e` have
opposite boundary colours. The hull is `Q ∖ U`. `fvl_D` selects an innermost (smallest hull)
qualifying dual loop and requires an adjacent outer small hull with excess perimeter
`≥ b √r`. "Innermost" and "adjacent" are expressed by maximality/non-betweenness of the giant
components `U` (equivalently minimality of hulls), which is what the paper uses.

## Word-level objects

* `fvl_ell X i = |R(X_{φ(i)} ⋯ X_i)|` (`ℓ(i)`), the number of orders of the `F`-excursion.
* `fvl_iota N r a X` = `ι_n(a)` (l.3836-3845), computed in `fvl_hat N X`.
* `fvl_LB`: the event of Prop 38.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open Sheffield.Proved.VC (shiftBy)
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## Embedding the closed word -/

/-- Filler symbols: a hamburger at odd positions, a hamburger order at even positions. -/
def fvl_fill (k : ℤ) : Sym := if Odd k then .burger .H else .order .H

/-- The bi-infinite word equal to `X` on `[1,N]` and to the filler elsewhere. -/
def fvl_hat (N : ℕ) (X : Seq) : Seq := fun k => if 1 ≤ k ∧ k ≤ N then X k else fvl_fill k

/-- `X_1 ⋯ X_N` reduces to the empty word. For `N = 2n` this is `GMS.FK2.EmptyEvent n`. -/
def fvl_closed (N : ℕ) (X : Seq) : Prop := window X 1 N = Reduced.empty

/-- Number of flexible orders of `X_1 ⋯ X_N`. -/
def fvl_nF (N : ℕ) (X : Seq) : ℕ := (segment X 1 N).count .flex

/-! ## The finite decorated map -/

/-- Triangle labels `[0,N)`. -/
def fvl_E (N : ℕ) : Set ℤ := Ico 0 (N : ℤ)

/-- The loop permutation `π` of the finite map. -/
def fvl_nx (N : ℕ) (X : Seq) (x : ℤ) : ℤ := loopNext (fvl_hat N X) x % (N : ℤ)

/-- The partner of a triangle across the diagonal of its quadrilateral. -/
def fvl_pt (N : ℕ) (X : Seq) (x : ℤ) : ℤ := partner (fvl_hat N X) x % (N : ℤ)

/-- The diagonal of the quadrilateral of the triangle `x` lies in `S`. -/
def fvl_dS (N : ℕ) (X : Seq) (x : ℤ) : Prop := InS (fvl_hat N X) (quadB (fvl_hat N X) x)

/-- Isomorphism of decorated finite maps. -/
structure fvl_Iso (N : ℕ) (X X' : Seq) (σ : ℤ → ℤ) : Prop where
  bij : BijOn σ (fvl_E N) (fvl_E N)
  nx : ∀ x ∈ fvl_E N, σ (fvl_nx N X x) = fvl_nx N X' (σ x)
  pt : ∀ x ∈ fvl_E N, σ (fvl_pt N X x) = fvl_pt N X' (σ x)
  dS : ∀ x ∈ fvl_E N, (fvl_dS N X' (σ x) ↔ fvl_dS N X x)

/-- The `π`-orbit of `x`. -/
def fvl_orb (N : ℕ) (X : Seq) (x : ℤ) : Set ℤ := {y | ∃ j : ℕ, (fvl_nx N X)^[j] x = y}

/-- An FK loop of the finite map. -/
def fvl_IsLoop (N : ℕ) (X : Seq) (ℓ : Set ℤ) : Prop := ∃ x ∈ fvl_E N, ℓ = fvl_orb N X x

/-- Adjacency of triangles off `ℓ` (shared Q-edge or shared diagonal). -/
def fvl_cAdj (N : ℕ) (X : Seq) (ℓ : Set ℤ) (x y : ℤ) : Prop :=
  x ∈ fvl_E N ∧ y ∈ fvl_E N ∧ x ∉ ℓ ∧ y ∉ ℓ ∧ (y = fvl_nx N X x ∨ y = fvl_pt N X x)

/-- The complementary connected component of `x ∉ ℓ`. -/
def fvl_comp (N : ℕ) (X : Seq) (ℓ : Set ℤ) (x : ℤ) : Set ℤ :=
  {y | Relation.EqvGen (fvl_cAdj N X ℓ) x y}

/-- `Len(∂U)`: diagonals shared by `U` and `ℓ`. -/
def fvl_bdry (N : ℕ) (X : Seq) (ℓ U : Set ℤ) : ℕ := {y ∈ U | fvl_pt N X y ∈ ℓ}.ncard

/-- `U` has a primal cluster boundary. -/
def fvl_primal (N : ℕ) (X : Seq) (ℓ U : Set ℤ) : Prop := ∀ y ∈ U, fvl_pt N X y ∈ ℓ → fvl_dS N X y

/-- The loop `ℓ` has a small filled hull `Q ∖ U` containing the marked triangle `e`. -/
def fvl_SH (N : ℕ) (X : Seq) (r : ℕ) (e : ℤ) (ℓ U : Set ℤ) : Prop :=
  fvl_IsLoop N X ℓ ∧ e ∈ fvl_E N ∧ e ∉ ℓ ∧ (∃ y ∈ fvl_E N, y ∉ ℓ ∧ U = fvl_comp N X ℓ y) ∧
    N ≤ U.ncard + r ∧ (fvl_primal N X ℓ U ↔ ¬ fvl_primal N X ℓ (fvl_comp N X ℓ e))

/-- The qualifying perimeter window `a √r ≤ len - 1 ≤ a⁻¹ √r` (eq. `lb-qualifying`). -/
def fvl_qual (r : ℕ) (a : ℝ) (len : ℕ) : Prop :=
  a * Real.sqrt r ≤ (len : ℝ) - 1 ∧ (len : ℝ) - 1 ≤ Real.sqrt r / a

/-- **The intrinsic event `𝒟_n(e;a,b)`** (l.4182-4207). -/
def fvl_D (N : ℕ) (X : Seq) (r : ℕ) (a b : ℝ) (e : ℤ) : Prop :=
  ∃ ℓ U ℓ' U', fvl_SH N X r e ℓ U ∧ ¬ fvl_primal N X ℓ U ∧ fvl_qual r a (fvl_bdry N X ℓ U) ∧
    fvl_SH N X r e ℓ' U' ∧ b * Real.sqrt r ≤ (fvl_bdry N X ℓ' U' : ℝ) - 1 ∧ U' ⊂ U ∧
    (∀ ℓ'' U'', fvl_SH N X r e ℓ'' U'' → ¬ fvl_primal N X ℓ'' U'' →
      fvl_qual r a (fvl_bdry N X ℓ'' U'') → ¬ U ⊂ U'') ∧
    (∀ ℓ'' U'', fvl_SH N X r e ℓ'' U'' → ¬ (U' ⊂ U'' ∧ U'' ⊂ U))

namespace Imported

/-- **Sheffield's bijection for finite maps, rerooted** (Sheffield, *Quantum gravity and
inventory accumulation*, Ann. Probab. 2016, §4.1; FV l.4171-4181).
Sheffield's bijection is a bijection between closed words `X_1 ⋯ X_{2n}` and FK-decorated
planar maps with `n` edges rooted at an (oriented) edge, equivalently at one of the `2n` edges of
the associated quadrangulation; the triangle data `(π, partner, S)` on `[0,2n)` of
`fvl_nx`, `fvl_pt`, `fvl_dS` is the decorated triangulated quadrangulation with the exploration
labels, and the number of loops is `#F + 1`. Consequently, for every closed word and every
triangle label `e`:
* (existence) there is a closed word `X'` (the word of the same decorated map rooted at the
  quadrangulation edge `λ(e)`), with the same number of flexible orders, and an isomorphism of
  decorated maps sending `e` to `0`;
* (uniqueness) the word of a rooted decorated map is unique: two such `X'` agree on `[1,2n]`. -/
def SheffieldReroot : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ X : Seq, fvl_closed (2 * n) X → ∀ e ∈ fvl_E (2 * n),
    (∃ X', fvl_closed (2 * n) X' ∧ fvl_nF (2 * n) X' = fvl_nF (2 * n) X ∧
      ∃ σ, fvl_Iso (2 * n) X X' σ ∧ σ e = 0) ∧
    ∀ X' X'' σ' σ'', fvl_closed (2 * n) X' → fvl_closed (2 * n) X'' →
      fvl_Iso (2 * n) X X' σ' → σ' e = 0 → fvl_Iso (2 * n) X X'' σ'' → σ'' e = 0 →
      ∀ k, 1 ≤ k → k ≤ 2 * (n : ℤ) → X' k = X'' k

end Imported

/-- The word rerooted at the triangle label `e` (the filler outside `[1,N]`; junk value
`fvl_hat N X` if no rerooting exists). -/
def fvl_reroot (N : ℕ) (X : Seq) (e : ℤ) : Seq :=
  if h : ∃ X', fvl_closed N X' ∧ ∃ σ, fvl_Iso N X X' σ ∧ σ e = 0 then fvl_hat N h.choose
  else fvl_hat N X

/-! ## Word-level objects of §10 -/

/-- `ℓ(i) = |R(X_{φ(i)} ⋯ X_i)|`: the orders of the `F`-excursion of `i`. -/
def fvl_ell (X : Seq) (i : ℤ) : ℕ := (window X (mOf X i) i).orders.length

/-- `j` is the first later `F`-time whose interval strictly contains `[φ(i), i]`. -/
def fvl_firstUp (X : Seq) (i j : ℤ) : Prop :=
  IsFT X j ∧ i < j ∧ mOf X j < mOf X i ∧
    ∀ j', IsFT X j' → i < j' → mOf X j' < mOf X i → j ≤ j'

/-- The four defining properties of `ι_n(a)` (l.3836-3845), in `fvl_hat N X`. -/
def fvl_iotaOK (N r : ℕ) (a : ℝ) (X : Seq) (i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ N ∧ IsFT (fvl_hat N X) i ∧ fdir (fvl_hat N X) i = .H ∧
    (N : ℤ) ≤ ((i : ℤ) - mOf (fvl_hat N X) i) + r ∧
    fvl_qual r a (fvl_ell (fvl_hat N X) i + 1) ∧
    ∃ j, fvl_firstUp (fvl_hat N X) i j ∧ fdir (fvl_hat N X) j = .C

/-- `ι_n(a)`: the largest `i` satisfying `fvl_iotaOK` (`0` if none). -/
def fvl_iota (N r : ℕ) (a : ℝ) (X : Seq) : ℕ := sSup {i : ℕ | fvl_iotaOK N r a X i}

/-- `ℰ_m^l(ε)` (l.2952-2955, l.3145-3152; with `L = ⌊m^{ξ/2}⌋₊`, earliest shielding time
`⌈m − ε⁻¹L²⌉₊`, threshold `⌈εL⌉₊`). This is literally the body of `FV.fve_E ξ ε m l`
(`FV/CompletionDefs.lean`), restated here so that this file does not depend on the
`Completion*` files under development. -/
def fvl_Eml (ξ ε : ℝ) (m l : ℕ) : Set Seq :=
  {Z | Jtime Z = m ∧ window Z (-(m : ℤ)) (-1) = ⟨List.replicate l (.ord .C), [.H]⟩ ∧
    fvd_R_pi ⌈(m : ℝ) - ((⌊(m : ℝ) ^ (ξ / 2)⌋₊ : ℕ) : ℝ) ^ 2 / ε⌉₊
      ⌈ε * ((⌊(m : ℝ) ^ (ξ / 2)⌋₊ : ℕ) : ℝ)⌉₊ Z < Jtime Z}

/-- `m(i) = i − φ(i)` in `fvl_hat N X`, as a natural number. -/
def fvl_m (N : ℕ) (X : Seq) (i : ℕ) : ℕ := ((i : ℤ) - mOf (fvl_hat N X) i).toNat

/-- **The event of Prop 38** (l.3846-3862) for `N = 2n`, `r = r_n`: `i = ι_n(a) > 0`, and with
`a₀ = φ(i)`, `m = i - a₀`, `l = ℓ(i)`, the shifted word `X_{a₀} ⋯ X_{i-1}` (placed at
`-m, …, -1`, i.e. `shiftBy i`) satisfies `ℰ_m^l(ε)`, and `a' m^{ξ/2} ≤ l ≤ a'^{-1} m^{ξ/2}`.
(`ℰ_m^l` only reads positions `-m, …, -1`, i.e. `X_{a₀}, …, X_{i-1}` with `1 ≤ a₀ < i ≤ N`, so
using `fvl_hat N X` instead of `X` is immaterial.) -/
def fvl_LB (N r : ℕ) (a ε ξ a' : ℝ) (X : Seq) : Prop :=
  0 < fvl_iota N r a X ∧
    shiftBy (fvl_iota N r a X) (fvl_hat N X) ∈
      fvl_Eml ξ ε (fvl_m N X (fvl_iota N r a X)) (fvl_ell (fvl_hat N X) (fvl_iota N r a X)) ∧
    a' * (fvl_m N X (fvl_iota N r a X) : ℝ) ^ (ξ / 2) ≤
      (fvl_ell (fvl_hat N X) (fvl_iota N r a X) : ℝ) ∧
    (fvl_ell (fvl_hat N X) (fvl_iota N r a X) : ℝ) ≤
      (fvl_m N X (fvl_iota N r a X) : ℝ) ^ (ξ / 2) / a'

end FV
