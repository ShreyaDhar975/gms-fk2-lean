import FV.ShieldReg

/-!
# FV chunk D2: shared definitions and statements for §8–§9 (results 30–37)

Source: `source/finite_volume_proof_reviewed.tex`, §8 (l.2944-3139) and §9 (l.3140-3804).
See `source/FV_PLAN.md`, results 30–37.

This file fixes the objects of §8–§9 and records the *statements* of results 30–37 (and of a
few shared utilities) as `Prop`s, so that the files `FV/Completion*.lean` can be developed in
parallel against statements. They are **never** assumed as premises of the final results in
`FV/Completion.lean`: every statement is proved there.

## Conventions (deviations of notation, all harmless)

* `L = fve_L ξ n = ⌊n^{ξ/2}⌋₊` is an integer (the paper's `L = n^{ξ/2}`; "integer parts may be
  changed by bounded amounts", l.3157). This matches the integer `L` of
  `fvd_shield_regularize` (Prop 27).
* The shielding witness of `E_n^l` is `π = fvd_R_pi a H` with earliest time
  `a = ⌈n − ε₁⁻¹L²⌉₊` and threshold `H = ⌈ε₁L⌉₊` (l.2952-2955, l.3149-3152).
* `E_n^l` (§9 form, l.3145-3152): `J = n`, `X(−n,−1)` reduces to one hamburger and `l`
  cheeseburger orders and nothing else, and `π < J`.
* A history `x` at a backwards stopping time `N` is a finite word `x = X_{−N}⋯X_{−1}`. Because
  the event `{N = |x|, X_{−|x|}⋯X_{−1} = x}` equals `{X_{−|x|}⋯X_{−1} = x}` for every
  realization of a stopping time, conditioning on the realization `x` of a stopping time is
  conditioning on `fve_S x = {X | segment X (−|x|) (−1) = x}`. All statements are therefore made
  for *every* finite word `x` (stronger than the paper's, which is for stopping-time
  realizations), and cross-multiplied: `P[E | x] ≤ b` is `μ(E ∩ S_x) ≤ b μ(S_x)`.
* `Λ_n(r) = ψ₀(r²) ψ₂(L²) r^{−2−2μ} L^{2μ−1}` (eq. `lc-scale`) is written as a function of
  `s = r² ∈ ℕ`: `fve_Lam p ψ₀ ξ n s = ψ₀(s) ψ₂(L²) s^{−1−μ} L^{2μ−1}`. In Prop 31 and later the
  paper's `Λ_n(√(δn))` is replaced by the comparable `Λ_n(√Δ)`, `Δ = n − ⌊(1−δ)n⌋`.
* `ψ₀` is any function with `P[I > n] = ψ₀(n) n^{−μ}` (`n ≥ 1`), positive and slowly varying
  (as in `GMS.FK2.corner_local_upper`); `ψ₂ = GMS.FK2.psi2 p`.
* Parity: lower bounds are stated on the admissible lattice `n ≡ l + 1 (mod 2)`, i.e.
  `Odd (n + l)` (l.3145).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.PS GMS.XA GMS.FK2
open Sheffield.Proved.IS (DepOn)
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

/-! ## The premise bundle -/

/-- All imported premises (`Imported.*` `Prop`s of the GMS, GMSFK2 and FV libraries) on which
results 30–37 may rest, plus the FV statement `fvd_BrownianGapPos` (proved in another chunk;
carried as a hypothesis). Bundled only to shorten statements. Does **not** contain
`Imported.QuadBridgeKernel` or `GMS.Imported.ConeRegular`. -/
structure fve_Prem : Prop where
  SC : GMS.Imported.SheffieldCoupling
  LC : GMS.Imported.LevelCross
  HJ : GMS.Imported.HitJointLaw
  NA : GMS.Imported.NormalAttraction
  Doney : GMS.Imported.DoneyLLT
  Shi : GMS.Imported.Shimura43
  Shi2 : GMS.Imported.Shimura2
  Sup : GMS.Imported.BMSupport
  MU : GMS.Imported.MeanderUniform
  MC : GMS.Imported.MinCDFCont
  ML : GMS.Imported.MeanderLimit
  MS : GMS.FK2.Imported.MeanderSupport
  MMA : GMS.FK2.Imported.MeanderMinNoAtom
  MQ : GMS.FK2.Imported.MeanderQuadSM
  CBE : GMS.FK2.Imported.CorrBMExists
  RM : GMS.FK2.Imported.ReflectionMarkov
  CBD : GMS.FK2.Imported.CorrBMDecomp
  ITE : GMS.FK2.Imported.IndepTimeEval
  SMH : GMS.FK2.Imported.StrongMarkovHit
  GR : GMS.FK2.Imported.GamblersRuin
  WE : GMS.FK2.Imported.WedgeExit
  QSL : GMS.FK2.Imported.QuadSurvivalLower
  RT : GMS.Imported.RenewalTauberian
  NotMin : GMS.Imported.BMNotAtMin
  RWT : Imported.ReducedWalkTail
  Harris : Imported.HarrisProduct
  Gap : fvd_BrownianGapPos

/-! ## Parameters -/

/-- The standing parameter constraints of §8–§9: `p ∈ (0,1/2)`, `1−μ < ν < 1/2`,
`2ν < ξ < 1`, `ε₀ > 0`, `ε₁ > 0` (l.2946-2951, l.3142). -/
def fve_Params (p : unitInterval) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  0 < (p : ℝ) ∧ (p : ℝ) < 1 / 2 ∧ 1 - GMS.coneMu p < ν ∧ ν < 1 / 2 ∧ 2 * ν < ξ ∧ ξ < 1 ∧
    0 < ε₀ ∧ 0 < ε₁

/-- The hypotheses on `ψ₀` (`GSII` Lemma `prop-I-reg-var`): positive, slowly varying,
`P[I > n] = ψ₀(n) n^{−μ}` for `n ≥ 1`. -/
def fve_Psi0 (p : unitInterval) (ψ₀ : ℝ → ℝ) : Prop :=
  (∀ t, 0 < ψ₀ t) ∧ IsSlowlyVarying ψ₀ ∧
    ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-GMS.coneMu p)

/-! ## The objects of §8–§9 -/

/-- `L = ⌊n^{ξ/2}⌋₊`. -/
def fve_L (ξ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (ξ / 2)⌋₊

/-- Earliest shielding time `a = ⌈n − ε₁⁻¹ L²⌉₊`. -/
def fve_a (ξ ε₁ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) - ((fve_L ξ n : ℝ) ^ 2) / ε₁⌉₊

/-- Shielding threshold `H = ⌈ε₁ L⌉₊`. -/
def fve_H (ξ ε₁ : ℝ) (n : ℕ) : ℕ := ⌈ε₁ * (fve_L ξ n : ℝ)⌉₊

/-- The reduced word `h c^l`: one hamburger, `l` cheeseburger orders. -/
def fve_target (l : ℕ) : Reduced := ⟨List.replicate l (.ord .C), [.H]⟩

/-- **The event `E_n^l`** (l.2952-2955 and l.3145-3152): `J = n`, `X(−n,−1) = h c^l`, and the
shielding witness `π` (earliest time `a`, threshold `H`) exists: `π < J`. -/
def fve_E (ξ ε₁ : ℝ) (n l : ℕ) : Set Seq :=
  {X | Jtime X = n ∧ window X (-(n : ℤ)) (-1) = fve_target l ∧
    fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X}

/-- The admissible range `ε₀ L ≤ l ≤ ε₀⁻¹ L`. -/
def fve_lOK (ξ ε₀ : ℝ) (n l : ℕ) : Prop :=
  ε₀ * (fve_L ξ n : ℝ) ≤ l ∧ (l : ℝ) ≤ (fve_L ξ n : ℝ) / ε₀

/-- The history event `{X_{−|x|}⋯X_{−1} = x}`. -/
def fve_S (x : List Sym) : Set Seq := {X | segment X (-(x.length : ℤ)) (-1) = x}

/-- `h(x)`: typed hamburger orders of `R(x)`. -/
def fve_h (x : List Sym) : ℕ := cO (reduce x) .H

/-- `c(x)`: typed cheeseburger orders of `R(x)`. -/
def fve_c (x : List Sym) : ℕ := cO (reduce x) .C

/-- `f(x)`: flexible orders of `R(x)`. -/
def fve_f (x : List Sym) : ℕ := cF (reduce x)

/-- `Λ_n(√s) = ψ₀(s) ψ₂(L²) s^{−1−μ} L^{2μ−1}` (eq. `lc-scale`). -/
def fve_Lam (p : unitInterval) (ψ₀ : ℝ → ℝ) (ξ : ℝ) (n s : ℕ) : ℝ :=
  ψ₀ s * psi2 p ((fve_L ξ n : ℝ) ^ 2) * (s : ℝ) ^ (-1 - GMS.coneMu p) *
    (fve_L ξ n : ℝ) ^ (2 * GMS.coneMu p - 1)

/-- The initial-history box of Proposition `lc-lower` (l.3241-3246), for `m = |x|`:
`R(x)` has no burgers, `C⁻¹√(δn) ≤ h(x), c(x) ≤ C√(δn)`, `f(x) ≤ C n^ν`. -/
def fve_histBox (ν : ℝ) (C δ : ℝ) (n : ℕ) (x : List Sym) : Prop :=
  (reduce x).burgers = [] ∧
    √(δ * n) / C ≤ fve_h x ∧ (fve_h x : ℝ) ≤ C * √(δ * n) ∧
    √(δ * n) / C ≤ fve_c x ∧ (fve_c x : ℝ) ≤ C * √(δ * n) ∧
    (fve_f x : ℝ) ≤ C * (n : ℝ) ^ ν

/-- `m = ⌊(1−δ)n⌋₊`. -/
def fve_m (δ : ℝ) (n : ℕ) : ℕ := ⌊(1 - δ) * n⌋₊

/-- The endpoint box `B_n^δ(C)` (l.3497-3502): `J > m`, `f(X(−m,−1)) ≤ C n^ν`, and both typed
order counts of `X(−m,−1)` in `[C⁻¹√(δn), C√(δn)]`. -/
def fve_Box (ν : ℝ) (C δ : ℝ) (n : ℕ) : Set Seq :=
  {X | fve_m δ n < Jtime X ∧ fve_histBox ν C δ n (segment X (-(fve_m δ n : ℤ)) (-1))}

/-- The box `H_n(B)` condition on the observed regularized history `z`, `w` the observed word
(eqs. `lc-buffer-box`, `lc-buffer-time`); `C` is the initial-history constant. -/
def fve_Hbox (ν ξ ε₁ : ℝ) (C B : ℝ) (n : ℕ) (w : List Sym) : Prop :=
  (reduce w).burgers = [] ∧
    (fve_L ξ n : ℝ) / B ≤ fve_h w ∧ (fve_h w : ℝ) ≤ B * fve_L ξ n ∧
    (fve_L ξ n : ℝ) / B ≤ fve_c w ∧ (fve_c w : ℝ) ≤ B * fve_L ξ n ∧
    (fve_L ξ n : ℝ) / B ≤ (fvd_cf (reduce w).orders : ℝ) + 1 ∧
    (fve_f w : ℝ) ≤ (C + 2) * (n : ℝ) ^ ν ∧
    ((fve_L ξ n : ℝ) ^ 2) / B ≤ (n : ℝ) - w.length ∧ (n : ℝ) - w.length ≤ (fve_L ξ n : ℝ) ^ 2 / ε₁

/-- The event `H_n(B)` for a regularized time `πt`: `π < J`, `πt < n` and the observed
regularized history satisfies `fve_Hbox`. -/
def fve_HB (ν ξ ε₁ : ℝ) (C B : ℝ) (n : ℕ) (πt : Seq → ℕ) : Set Seq :=
  {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X ∧ πt X < n ∧
    fve_Hbox ν ξ ε₁ C B n (segment X (-(πt X : ℤ)) (-1))}

/-! ## Shared utilities (statements) -/

/-- **Potter-type bound on naturals** for a positive function: for every `κ > 0` there are
`C ≥ 1`, `t₀` with `ψ(t) ≤ C (t/s)^κ ψ(s)` and `ψ(s) ≤ C (t/s)^κ ψ(t)` for `t₀ ≤ s ≤ t`. -/
def fve_Potter (ψ : ℝ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 1 ≤ C ∧ ∃ t₀ : ℕ, ∀ s t : ℕ, t₀ ≤ s → s ≤ t →
    ψ t ≤ C * ((t : ℝ) / s) ^ κ * ψ s ∧ ψ s ≤ C * ((t : ℝ) / s) ^ κ * ψ t

/-- **Few flexible orders in backward prefixes** (l.2995-3003, l.3215-3220; from GMSI
Cor 6.2 `few_F_optimal`): for every `A`, `P[∃ j ≤ n, f(X(−j,−1)) > n^ν] ≤ C n^{−A}`. -/
def fve_FewF (p : unitInterval) (ν : ℝ) : Prop :=
  ∀ A : ℝ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (mu p {X | ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ ν < cF (window X (-(j : ℤ)) (-1))}).toReal ≤
      C * (n : ℝ) ^ (-A)

/-! ## Statements of results 30–37 -/

/-- **Proposition `completion-upper`** (result 30, l.2987), with the generalizations used in
§9 (eq. `lc-bulk-input`, l.3349-3356): any `ξ̄ ∈ (ξ,1)` and any flexible-order cutoff
`C_F n^ν`. For every word `x` with `|x| < n − ε₁⁻¹L²`, `R(x)` burger-free,
`m = h(x) ∧ c(x) ≥ n^{ξ̄/2}`, `f(x) ≤ C_F n^ν`, and every admissible `l`:
`P[E_n^l | x] ≤ C ψ₀(m²) ψ₂(L²) m^{−2−2μ} L^{2μ−1} = C Λ_n(m)`. -/
def fve_Stmt30 (p : unitInterval) (ψ₀ : ℝ → ℝ) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ ξb : ℝ, ξ < ξb → ξb < 1 → ∀ CF : ℝ, 1 ≤ CF → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ l : ℕ, fve_lOK ξ ε₀ n l → ∀ x : List Sym,
      (x.length : ℝ) < n - ((fve_L ξ n : ℝ) ^ 2) / ε₁ → (reduce x).burgers = [] →
      (n : ℝ) ^ (ξb / 2) ≤ (min (fve_h x) (fve_c x) : ℕ) → (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν →
      (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ≤
        C * fve_Lam p ψ₀ ξ n ((min (fve_h x) (fve_c x)) ^ 2) * (mu p (fve_S x)).toReal

/-- **Proposition `lc-lower`** (result 31, l.3240): for `C > 1` there is `c > 0` (independent
of `δ`) such that for `δ ∈ (0,1/2)`, large `n` (depending on `δ`), admissible `l` on the
parity lattice, and every history `x` of length `m = ⌊(1−δ)n⌋` in the box:
`P[E_n^l | x] ≥ c Λ_n(√Δ)`, `Δ = n − m`. -/
def fve_Stmt31 (p : unitInterval) (ψ₀ : ℝ → ℝ) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ C : ℝ, 1 < C → ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) → ∀ x : List Sym, x.length = fve_m δ n →
      fve_histBox ν C δ n x →
      c * fve_Lam p ψ₀ ξ n (n - fve_m δ n) * (mu p (fve_S x)).toReal ≤
        (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal

/-- **Proposition `lc-time-max`** (result 32, l.3358): for `ρ ∈ (ξ,1)`, `C_F ≥ 1`, uniformly
over histories `x` with `Δ = n − |x| ≥ n^ρ`, `R(x)` burger-free, `f(x) ≤ C_F n^ν`:
`P[E_n^l | x] ≤ C_ρ Λ_n(√Δ)`. -/
def fve_Stmt32 (p : unitInterval) (ψ₀ : ℝ → ℝ) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ ρ : ℝ, ξ < ρ → ρ < 1 → ∀ CF : ℝ, 1 ≤ CF → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ l : ℕ, fve_lOK ξ ε₀ n l → ∀ x : List Sym, x.length ≤ n →
      (n : ℝ) ^ ρ ≤ ((n - x.length : ℕ) : ℝ) → (reduce x).burgers = [] →
      (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν →
      (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ≤
        C * fve_Lam p ψ₀ ξ n (n - x.length) * (mu p (fve_S x)).toReal

/-- **Lemma `lc-fast`** (result 33, l.3416): as in result 32, if moreover
`M = h(x) ∨ c(x) ≥ √Δ`, then `P[E_n^l | x] ≤ C Λ_n(√Δ) e^{−cM²/Δ} + C n^{−A}`. -/
def fve_Stmt33 (p : unitInterval) (ψ₀ : ℝ → ℝ) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ ρ : ℝ, ξ < ρ → ρ < 1 → ∀ A : ℝ, 0 < A → ∀ CF : ℝ, 1 ≤ CF →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ l : ℕ, fve_lOK ξ ε₀ n l → ∀ x : List Sym, x.length ≤ n →
      (n : ℝ) ^ ρ ≤ ((n - x.length : ℕ) : ℝ) → (reduce x).burgers = [] →
      (fve_f x : ℝ) ≤ CF * (n : ℝ) ^ ν →
      ((n - x.length : ℕ) : ℝ) ≤ ((max (fve_h x) (fve_c x) : ℕ) : ℝ) ^ 2 →
      (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ≤
        (C * fve_Lam p ψ₀ ξ n (n - x.length) *
            Real.exp (-c * ((max (fve_h x) (fve_c x) : ℕ) : ℝ) ^ 2 / ((n - x.length : ℕ) : ℝ)) +
          C * (n : ℝ) ^ (-A)) * (mu p (fve_S x)).toReal

/-- **Proposition `lc-endpoint-box`, first assertion** (result 34, eq. `lc-endpoint-box`,
l.3503): for `q > 0` there is `C > 1` (independent of `δ`) such that for `δ ∈ (0,1/2)` and
large `n`: `P[B_n^δ(C) | E_n^l] ≥ 1 − q`. -/
def fve_Stmt34a (p : unitInterval) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 1 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ l : ℕ, fve_lOK ξ ε₀ n l →
      (1 - q) * (mu p (fve_E ξ ε₁ n l)).toReal ≤
        (mu p (fve_E ξ ε₁ n l ∩ fve_Box ν C δ n)).toReal

/-- **Proposition `lc-endpoint-box`, second assertion** (result 34, l.3511-3515): for `C > 1`
there is `K ≥ 1` (depending only on `C` and the fixed parameters) such that for `δ ∈ (0,1/2)`,
large `n`, admissible `l` on the parity lattice, and every event `A` of `X_{−m}⋯X_{−1}`, the
laws given `E_n^l ∩ B` and given `B = B_n^δ(C)` have densities in `[K⁻¹, K]`:
`μ(A∩B∩E) μ(B) ≤ K μ(A∩B) μ(E∩B)` and `μ(A∩B) μ(E∩B) ≤ K μ(A∩B∩E) μ(B)`. -/
def fve_Stmt34b (p : unitInterval) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ C : ℝ, 1 < C → ∃ K : ℝ, 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) → ∀ A : Set Seq,
      DepOn (Finset.Icc (-(fve_m δ n : ℤ)) (-1)) A →
      (mu p (A ∩ fve_Box ν C δ n ∩ fve_E ξ ε₁ n l)).toReal * (mu p (fve_Box ν C δ n)).toReal ≤
          K * (mu p (A ∩ fve_Box ν C δ n)).toReal *
            (mu p (fve_E ξ ε₁ n l ∩ fve_Box ν C δ n)).toReal ∧
        (mu p (A ∩ fve_Box ν C δ n)).toReal * (mu p (fve_E ξ ε₁ n l ∩ fve_Box ν C δ n)).toReal ≤
          K * (mu p (A ∩ fve_Box ν C δ n ∩ fve_E ξ ε₁ n l)).toReal *
            (mu p (fve_Box ν C δ n)).toReal

/-- **Lemma `lc-compact-buffer`** (result 35, l.3619), for the regularization `π̃` of
Proposition `shield-regularize` with buffer exponent `M = 3 > 2` and any `ε₂ ∈ (0,ε₁)` and
regularization constant `C_reg` (any `πt` with `fvd_R_IsRegularized … C_reg 3 πt`):
for `C > 1`, `q > 0` there are `B > 1`, `C_B` such that for `δ ∈ (0,1/2)`, large `n`,
admissible `l` on the parity lattice and every history `x` in the box of Proposition
`lc-lower`:
(a) `P[H_n(B) | x, E_n^l] ≥ 1 − q`;
(b) for every observed regularized word `w` satisfying the `H_n(B)` conditions,
`P[E_n^l | π < J, X_{−π̃}⋯X_{−1} = w] ≤ C_B L^{−3}`. -/
def fve_Stmt35 (p : unitInterval) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ < ε₁ → ∀ Creg : ℝ, ∀ C : ℝ, 1 < C → ∀ q : ℝ, 0 < q →
    ∃ B : ℝ, 1 < B ∧ ∃ CB : ℝ, 0 < CB ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → ∀ πt : Seq → ℕ,
        fvd_R_IsRegularized p (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) ε₂ (fve_L ξ n) Creg 3 πt →
        ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) →
        (∀ x : List Sym, x.length = fve_m δ n → fve_histBox ν C δ n x →
          (1 - q) * (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ≤
            (mu p (fve_E ξ ε₁ n l ∩ fve_S x ∩ fve_HB ν ξ ε₁ C B n πt)).toReal) ∧
        (∀ w : List Sym, fve_Hbox ν ξ ε₁ C B n w →
          (mu p (fve_E ξ ε₁ n l ∩
              fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X} πt w)).toReal ≤
            CB * (fve_L ξ n : ℝ) ^ (-3 : ℝ) *
              (mu p (fvd_R_Ew {X | fvd_R_pi (fve_a ξ ε₁ n) (fve_H ξ ε₁ n) X < Jtime X}
                πt w)).toReal)

/-- **Proposition `lc-final-diameter`** (result 36, l.3702): for `C > 1`, `q > 0` there is
`A > 0` (independent of `δ`) such that for `δ ∈ (0,1/2)`, large `n`, admissible `l` on the
parity lattice and every history `x` (`|x| = m`) in the box of Proposition `lc-lower`:
`P[max_{m ≤ j ≤ n} |X(−j,−m−1)| ≤ A√(δn) | x, E_n^l] ≥ 1 − q`. -/
def fve_Stmt36 (p : unitInterval) (ν ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ C : ℝ, 1 < C → ∀ q : ℝ, 0 < q → ∃ A : ℝ, 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, fve_lOK ξ ε₀ n l → Odd (n + l) →
    ∀ x : List Sym, x.length = fve_m δ n → fve_histBox ν C δ n x →
      (1 - q) * (mu p (fve_E ξ ε₁ n l ∩ fve_S x)).toReal ≤
        (mu p (fve_E ξ ε₁ n l ∩ fve_S x ∩
          {X | ∀ j : ℕ, fve_m δ n ≤ j → j ≤ n →
            ((window X (-(j : ℤ)) (-(fve_m δ n : ℤ) - 1)).length : ℝ) ≤ A * √(δ * n)})).toReal

/-- **Proposition `lc-conditioned-tightness`** (result 37, l.3778), in modulus-of-continuity
form (Arzelà–Ascoli; the canonical path `t ↦ n^{−1/2}(h, c)(X(−⌊nt⌋,−1))`, l.3758-3770):
for `q, ε > 0` there are `η > 0`, `n₀` such that for `n ≥ n₀` and admissible `l`,
(a) `P[∃ i, j ≤ n, |i−j| ≤ ηn, |h_i − h_j| + |c_i − c_j| > ε√n | E_n^l] ≤ q`, where
`h_j, c_j` are the typed order counts of `X(−j,−1)`; and
(b) `P[∃ j ≤ n, f(X(−j,−1)) > ε√n | E_n^l] ≤ q` (the flexible-order correction transferring
(a) to the inventory path, l.3762-3769). -/
def fve_Stmt37 (p : unitInterval) (ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ l : ℕ, fve_lOK ξ ε₀ n l →
      (mu p (fve_E ξ ε₁ n l ∩ {X | ∃ i j : ℕ, i ≤ n ∧ j ≤ n ∧ ((i : ℝ) - j) ≤ η * n ∧
          ((j : ℝ) - i) ≤ η * n ∧
          ε * √(n : ℝ) < |(cO (window X (-(i : ℤ)) (-1)) .H : ℝ) - cO (window X (-(j : ℤ)) (-1)) .H| +
            |(cO (window X (-(i : ℤ)) (-1)) .C : ℝ) - cO (window X (-(j : ℤ)) (-1)) .C|})).toReal ≤
        q * (mu p (fve_E ξ ε₁ n l)).toReal ∧
      (mu p (fve_E ξ ε₁ n l ∩ {X | ∃ j : ℕ, j ≤ n ∧
          ε * √(n : ℝ) < (cF (window X (-(j : ℤ)) (-1)) : ℝ)})).toReal ≤
        q * (mu p (fve_E ξ ε₁ n l)).toReal

end FV
