import FV.LargeBlockDefs

/-!
# FV §10: the local loop event `𝒜_i(I;a,b)` (l.4000-4018)

All objects are in the infinite-volume map of a bi-infinite word `X` (GMS map layer), at the
marked triangle `k` (the Q-edge `λ(k)`).

* `fvl_ch X k i`: the `F`-interval of `i` contains the marked edge strictly inside its bubble
  `P(i) = λ([φ(i), i-1])`: `φ(i) ≤ k < i` (the loop does not contain `λ(k)`, FV l.3880).
* `fvl_nxt X k i i'`: `i'` is the next element of this nested chain after `i`.
* `fvl_sw X k ι θ`: `ι` is the end of a run (`θ`, the next chain element, has the opposite type).
  By the geometric dictionary (GMSI Lemmas 2.6, 2.7; `GMS.FK.switch_surr`, `surr_classify`)
  the loops separating `λ(k)` from `∞` are exactly the loops `L(θ)` for such pairs, `P(ι)` is the
  complementary component containing `λ(k)`, and the loop's full envelope is `[φ(θ), θ]`.
  The filled hull of `L(θ)` (on the side of `λ(k)`) is `M^∞(L(θ))`; its boundary is dual iff
  `θ` has hamburger type (`GMS.FK.surrPrimal_iff`), and its length is `fvc_outerLen X θ`
  (`fvl_bdryLen_outer`, GMSI Lemma 2.7), so `b(L) = fvc_outerLen X θ - 1`.
* `fvl_A X k s t r a b` = `𝒜_k([s,t];a,b)` with thresholds based on `r`: the innermost dual
  qualifying loop `L(θ)` exists, the next outer separating loop `L(θ')` has its envelope in
  `[s,t]` and `b(L(θ')) ≥ b √r`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical ENNReal

noncomputable section

namespace FV

/-- The bubble of the `F`-time `i` contains the marked triangle `k`. -/
def fvl_ch (X : Seq) (k i : ℤ) : Prop := IsFT X i ∧ mOf X i ≤ k ∧ k < i

/-- `i'` is the successor of `i` in the chain at `k`. -/
def fvl_nxt (X : Seq) (k i i' : ℤ) : Prop :=
  fvl_ch X k i' ∧ i < i' ∧ ∀ j, fvl_ch X k j → i < j → i' ≤ j

/-- `ι` ends a run of the chain at `k`; `L(θ)` is a loop separating `λ(k)` from `∞`. -/
def fvl_sw (X : Seq) (k ι θ : ℤ) : Prop :=
  fvl_ch X k ι ∧ fvl_nxt X k ι θ ∧ fdir X θ ≠ fdir X ι

/-- **The local loop event `𝒜_k([s,t];a,b)`** (l.4004-4016), thresholds based on `r`. -/
def fvl_A (X : Seq) (k s t : ℤ) (r : ℕ) (a b : ℝ) : Prop :=
  ∃ ι θ ι' θ', fvl_sw X k ι θ ∧ fdir X θ = .H ∧ fvl_qual r a (fvc_outerLen X θ).toNat ∧
    (∀ ι'' θ'', fvl_sw X k ι'' θ'' → ι'' < ι → fdir X θ'' = .H →
      ¬ fvl_qual r a (fvc_outerLen X θ'').toNat) ∧
    fvl_sw X k ι' θ' ∧ ι < ι' ∧ (∀ ι'' θ'', fvl_sw X k ι'' θ'' → ι < ι'' → ι' ≤ ι'') ∧
    s ≤ mOf X θ' ∧ θ' ≤ t ∧ b * Real.sqrt r ≤ (fvc_outerLen X θ' : ℝ) - 1

/-- The number of good positions of the block `[s, s+r-1]`. -/
def fvl_nGood (X : Seq) (s : ℤ) (r : ℕ) (a b : ℝ) : ℕ :=
  ((Finset.Ico s (s + r)).filter (fun k => fvl_A X k s (s + r - 1) r a b)).card

end FV
