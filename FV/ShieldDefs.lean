import GMSFK2

/-!
# FV chunk D1: shared definitions for §5 (reduced walks) and §7 (shielding)

Source: `source/finite_volume_proof_reviewed.tex`, §5 (l.1518-1827) and §7 (l.2651-2943).
See `source/FV_PLAN.md`, results U2, 25-29.

Contents.
* `fvd_beta p = 1/(2μ)` (l.1522), with `μ = GMS.coneMu p`.
* The **reduced-walk step law** `fvd_stepLaw p` (eq. `rw-step`, l.1580): mass `1/2` at `-1`,
  `(1-p)/2` at `1`, and `p/2` times the law of `Ξ = |R(X_{φ(0)} ⋯ X_0)|` given `X_0 = F`.
* `fvd_survive m`: the event `{T > m}` for `m` iid steps, `T` = hitting time of `-1`.
* The premises `FV.Imported.ReducedWalkTail` (Berestycki–Da Silva) and
  `FV.Imported.HarrisProduct` (Harris' inequality for product measures).
* The **abstract atom model** (l.1546-1636): atoms `a : ℕ → Bool × ℤ`; `true` = type `H`.
  The `H`-walk `fvd_SH` and `C`-walk `fvd_SC` add the increments of atoms of their own type
  (orders `+1`, burgers `-1`, so a hamburger record is a new minimum of `fvd_SH`).
  `fvd_race a h c` is the atom-level form of `{J_h^H < J_c^C}` and `fvd_gapO a h` that of `O_h`.
* Word-level objects of §5: `fvd_JC` (`J_c^C`), `fvd_raceW h c = {J_h^H < J_c^C}`,
  `fvd_OW X h = O_h` (cheeseburger orders in `X(-J_h^H,-1)`).
* §7 objects: `fvd_hf`, `fvd_cf`, `fvd_o` and the shielding check `fvd_shieldOK`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA
open scoped Classical ENNReal

noncomputable section

namespace FV

/-! ## Exponent -/

/-- `β = 1 − π⁻¹ arccos ρ = 1/(2μ)` (l.1522), where `μ = GMS.coneMu p`. -/
def fvd_beta (p : ℝ) : ℝ := 1 / (2 * GMS.coneMu p)

/-! ## The step law (eq. `rw-step`) -/

/-- `P[X_0 = F, X_m X_{m+1} ⋯ X_0` is the `F`-excursion of `X_0` (i.e. `X_m` is matched to
`X_0`), and its reduced length is `k]`. -/
def fvd_xiEvent (k : ℕ) : Set Seq :=
  {X | X 0 = .flex ∧ ∃ m : ℤ, IsMatch X m 0 ∧ (window X m 0).length = k}

/-- `P[Ξ = k] = P[X_0 = F, |R(X_{φ(0)} ⋯ X_0)| = k] / P[X_0 = F]`. -/
def fvd_xiProb (p : unitInterval) (k : ℕ) : ℝ :=
  (mu p (fvd_xiEvent k)).toReal / (mu p {X : Seq | X 0 = .flex}).toReal

/-- The step law (eq. `rw-step`, l.1580) of the reduced walks: `ξ = -1` w.p. `1/2`,
`ξ = 1` w.p. `(1-p)/2`, and `ξ ~ Ξ` w.p. `p/2`. -/
def fvd_stepLaw (p : unitInterval) : Measure ℤ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (-1) +
  ENNReal.ofReal ((1 - p) / 2) • Measure.dirac 1 +
  Measure.sum (fun k : ℕ => ENNReal.ofReal (p / 2 * fvd_xiProb p k) • Measure.dirac (k : ℤ))

/-- `{T > m}` for `m` steps `s`: the partial sums `s_0 + ⋯ + s_{k-1}`, `k ≤ m`, stay `≥ 0`,
i.e. the walk has not hit `-1` by time `m` (it is downward skip-free). -/
def fvd_survive (m : ℕ) : Set (Fin m → ℤ) :=
  {s | ∀ k : ℕ, k ≤ m → 0 ≤ ∑ i : Fin m, if i.val < k then s i else 0}

namespace Imported

/-- **Berestycki–Da Silva tail of the reduced walk** (arXiv:2512.05867v3, Corollary 1.2 and
Propositions 3.5-3.6; FV l.1600-1620, eq. `rw-T-tail`).
Let `T` be the first time the walk with iid steps of law `fvd_stepLaw p` hits `-1`. For
`p ∈ (0,1/2)`, `P[T > m] ≍ (m+1)^{-β}`, `β = 1/(2μ)`:
there are `0 < c ≤ C` with `c (m+1)^{-β} ≤ P[T > m] ≤ C (m+1)^{-β}` for all `m ≥ 0`.
(`P[T > m]` is computed as the product measure of `fvd_survive m`.)
In BDS this comes from `P[T = m] = C (2x_c)^m F_{m-1}`, `F_ℓ ∼ C' γ_+^ℓ ℓ^{-2+θ}`,
`θ = 1 − β`; the identification of their loop weight `2p/(1-p)` with `θ = π⁻¹ arccos ρ` is
the FV paper's (FV_PLAN issue 4, not checked here). -/
def ReducedWalkTail : Prop :=
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ,
      c * ((m : ℝ) + 1) ^ (-fvd_beta p) ≤
          (Measure.pi (fun _ : Fin m => fvd_stepLaw p) (fvd_survive m)).toReal ∧
        (Measure.pi (fun _ : Fin m => fvd_stepLaw p) (fvd_survive m)).toReal ≤
          C * ((m : ℝ) + 1) ^ (-fvd_beta p)

/-- **Harris' inequality** for product probability measures on `ℤⁿ` (Harris 1960; e.g.
Grimmett, *Percolation*, Thm 2.4, or Liggett, *Interacting particle systems*, Cor. II.2.12):
if `ν` is a probability measure on `ℤ`, `A` is an increasing and `B` a decreasing subset of
`Fin n → ℤ` (coordinatewise order), then `ν^{⊗n}(A ∩ B) ≤ ν^{⊗n}(A) ν^{⊗n}(B)`. -/
def HarrisProduct : Prop :=
  ∀ (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) (A B : Set (Fin n → ℤ)),
    (∀ s t, s ≤ t → s ∈ A → t ∈ A) → (∀ s t, s ≤ t → t ∈ B → s ∈ B) →
      Measure.pi (fun _ : Fin n => ν) (A ∩ B) ≤
        Measure.pi (fun _ : Fin n => ν) A * Measure.pi (fun _ : Fin n => ν) B

end Imported

/-! ## The abstract atom model (l.1546-1636) -/

/-- Partial sums of the increments of the atoms of type `b` (`true` = `H`, `false` = `C`)
among the first `n` atoms. -/
def fvd_Swalk (a : ℕ → Bool × ℤ) (b : Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if (a i).1 = b then (a i).2 else 0

/-- `S^H` read in atom time. -/
def fvd_SH (a : ℕ → Bool × ℤ) (n : ℕ) : ℤ := fvd_Swalk a true n

/-- `S^C` read in atom time. -/
def fvd_SC (a : ℕ → Bool × ℤ) (n : ℕ) : ℤ := fvd_Swalk a false n

/-- `{J_h^H < J_c^C}` at the atom level (eq. `rw-survival`): at the first atom time `n` with
`S^H_n = -h`, the `C`-walk has stayed `> -c`. -/
def fvd_race (a : ℕ → Bool × ℤ) (h c : ℕ) : Prop :=
  ∃ n, (∀ j < n, -(h : ℤ) < fvd_SH a j) ∧ fvd_SH a n = -(h : ℤ) ∧
    ∀ j ≤ n, -(c : ℤ) < fvd_SC a j

/-- First atom time at which `S^H = -h` (junk value `0`). -/
def fvd_hitH (a : ℕ → Bool × ℤ) (h : ℕ) : ℕ :=
  if hx : ∃ n, fvd_SH a n = -(h : ℤ) then Nat.find hx else 0

/-- `O_h` at the atom level (eq. `rw-reflection`): `S^C_N − min_{j ≤ N} S^C_j`, `N` the first
atom time with `S^H = -h`. -/
def fvd_gapO (a : ℕ → Bool × ℤ) (h : ℕ) : ℤ :=
  fvd_SC a (fvd_hitH a h) -
    (Finset.range (fvd_hitH a h + 1)).inf' Finset.nonempty_range_add_one (fvd_SC a)

/-- The atom law: a fair type coin times the step law. -/
def fvd_atomLaw (p : unitInterval) : Measure (Bool × ℤ) :=
  ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)).prod (fvd_stepLaw p)

/-! ## Word-level objects of §5 -/

/-- `J_c^C`: the least `j ≥ 1` with `N_C(X(−j,−1)) = c` (junk value `0`). -/
def fvd_JC (X : Seq) (c : ℕ) : ℕ :=
  if h : ∃ j, 1 ≤ j ∧ GMS.FK2.NC X j = c then Nat.find h else 0

/-- `{J_h^H < J_c^C}` (eq. `rw-race`), both times existing. -/
def fvd_raceW (h c : ℕ) : Set Seq :=
  {X | 1 ≤ GMS.FK2.JH X h ∧ 1 ≤ fvd_JC X c ∧ GMS.FK2.JH X h < fvd_JC X c}

/-- `O_h`: the number of cheeseburger orders in `X(−J_h^H,−1)`. -/
def fvd_OW (X : Seq) (h : ℕ) : ℕ := cO (window X (-(GMS.FK2.JH X h : ℤ)) (-1)) .C

/-! ## §7: order words, `h_f`, `c_f`, `o`, and the shielding check -/

/-- The part of an order word before its first flexible order. -/
def fvd_pre (x : List Demand) : List Demand := x.takeWhile (· ≠ .flex)

/-- `h_f(x)`: hamburger orders before the first flexible order (all of them if none). -/
def fvd_hf (x : List Demand) : ℕ := (fvd_pre x).count (.ord .H)

/-- `c_f(x)`: cheeseburger orders before the first flexible order (all of them if none). -/
def fvd_cf (x : List Demand) : ℕ := (fvd_pre x).count (.ord .C)

/-- `o(x) = N_{H-order}(x) + N_F(x) + 1`. -/
def fvd_o (x : List Demand) : ℕ := x.count (.ord .H) + x.count .flex + 1

/-- Feed the orders `x` (left to right) to the burger stack `s` (bottom to top); each order
consumes the topmost burger it can fill (Sheffield's `Reduced.fill`). Returns `true` iff every
cheeseburger of `s` is consumed by a typed cheeseburger order: no flexible order consumes a
cheeseburger and no cheeseburger is left over. -/
def fvd_shieldOK : List Burger → List Demand → Bool
  | s, [] => decide (Burger.C ∉ s)
  | s, o :: os =>
    match extractLast o.fills s with
    | some (b, s') => if o = .flex ∧ b = .C then false else fvd_shieldOK s' os
    | none => fvd_shieldOK s os

/-- The fresh word stopped at its `m`-th hamburger record: `W_m = W(−J_m^H, −1)`
(`W_0 = ∅`). -/
def fvd_Wm (W : Seq) (m : ℕ) : Reduced :=
  if m = 0 then Reduced.empty else window W (-(GMS.FK2.JH W m : ℤ)) (-1)

/-- The event `F_m(x)` (l.2662): `J_m^H(W)` exists and every cheeseburger of the reduction of
`W_m` is matched to a typed cheeseburger order of `x` upon reducing `W_m x`. -/
def fvd_Fm (m : ℕ) (x : List Demand) : Set Seq :=
  {W | (m = 0 ∨ 1 ≤ GMS.FK2.JH W m) ∧ fvd_shieldOK (fvd_Wm W m).burgers x = true}


/-! ## Statements of the §5 estimates and of Lemma `shield-tilt`

These are *statements* (results of this paper, proved in `FV/Shield*.lean`), recorded here so
that the files of the chunk can refer to them. They are never assumed as premises of final
results. -/

/-- eq. `rw-race` (l.1533): `P[J_h^H < J_c^C] ≍ min{1, c/h}` for `h, c ≥ 1`. -/
def fvd_RaceBound (p : unitInterval) : Prop :=
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ h c : ℕ, 1 ≤ h → 1 ≤ c →
    c₁ * min 1 ((c : ℝ) / h) ≤ (mu p (fvd_raceW h c)).toReal ∧
      (mu p (fvd_raceW h c)).toReal ≤ C₁ * min 1 ((c : ℝ) / h)

/-- eq. `rw-gap` (l.1538), in cross-multiplied form:
for every `ε > 0` there are `δ > 0`, `h₀` with
`P[O_h < δh, J_h^H < J_c^C] ≤ ε P[J_h^H < J_c^C]` for `h ≥ h₀`, `c ≥ 1`. -/
def fvd_GapBound (p : unitInterval) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ h₀ : ℕ, ∀ h c : ℕ, h₀ ≤ h → 1 ≤ c →
    (mu p (fvd_raceW h c ∩ {X | (fvd_OW X h : ℝ) < δ * h})).toReal ≤
      ε * (mu p (fvd_raceW h c)).toReal

/-- The unconditioned gap estimate behind eq. `rw-unconditioned-gap` (l.1772):
`O_m/m` has no mass near `0` asymptotically. It follows from `O_m/m → G` in law and
`P[G > 0] = 1`. -/
def fvd_UncondGap (p : unitInterval) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    (mu p {X | (fvd_OW X m : ℝ) ≤ δ * m}).toReal ≤ ε

/-- Lemma `shield-tilt` (l.2705), cross-multiplied: for `1 ≤ m ≤ h_f(x)`, `m ≤ m'`, and all `u`,
`P[L_m ≤ u, F_{m'}(x)] P[A] ≥ P[L_m ≤ u, A] P[F_{m'}(x)]`, `A = {J_m^H < J_{c_f(x)+1}^C}`. -/
def fvd_TiltStatement (p : unitInterval) : Prop :=
  ∀ (x : List Demand) (m m' : ℕ), 1 ≤ m → m ≤ fvd_hf x → m ≤ m' → ∀ u : ℤ,
    (mu p ({W | GMS.FK2.LH W m ≤ u} ∩ fvd_raceW m (fvd_cf x + 1))).toReal *
        (mu p (fvd_Fm m' x)).toReal ≤
      (mu p ({W | GMS.FK2.LH W m ≤ u} ∩ fvd_Fm m' x)).toReal *
        (mu p (fvd_raceW m (fvd_cf x + 1))).toReal

end FV
