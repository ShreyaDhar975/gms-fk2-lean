# Progress log: Gwynne–Sun, FK planar maps II (arXiv 1505.03375)

Lean 4 / Mathlib formalization. It builds on `gms-cone-times-lean` (GMS I: `thm_cone_limit`,
Appendix A, `I_reg_var`, `P_reg_var`, and the `few_F` estimates) and through it on the Sheffield
hamburger formalization.

Standing rules, carried over from GMS:
- Results that the paper cites but does not prove become explicit `Imported.*` hypotheses,
  never axioms.
- Route decisions are made autonomously and logged here.
- Commits stay local until the user asks to push.

## Main results
- `thm-local-conv`: Fix `C > 1`. Uniformly over `(h, c) ∈ [C⁻¹√n, C√n]²`, the conditional law
  of `Zⁿ` given `E_n^{h,c}` is Prokhorov-close, in the uniform metric, to that of the correlated
  Brownian motion conditioned to stay in the first quadrant up to time 1 with
  `Z(1) = n^{−1/2}(h, c)`. Here `E_n^{h,c}` is the event that `X(1, n)` has no orders, `h`
  hamburgers and `c` cheeseburgers.
- `thm-empty-prob`: `P(X(1, 2n) = ∅) = n^{−1−2μ+o(1)}`.

## Structure of the paper
- §2: local estimates for `(J_m^H, L_m^H)`.
  - Lemma `prop-J^H-law`: convergence to `(τ, V(−τ))`, plus the stable tails of `J` and `L`.
  - Prop `prop-J^H-local`: a local limit theorem, using Doney's bivariate local limit theorem
    for stable laws.
  - Lemma `prop-g-form`: the formula for the limit density `g`.
  - Lemmas `prop-subsequence-law`, `prop-I^H-law`, `prop-J^H-time`.
  - §2.2: regularity and large-deviation estimates.
- §3: local estimates with no orders.
  - Bounds on `P(E_n^{h,c})`.
  - Regularity estimates.
  - Proof of `thm-local-conv`.
  - Prop `prop-no-order-endpoint`.
- §4: local estimates with few orders (Prop `prop-corner-local`).
- §5: the empty reduced word exponent (lower bound, preliminary estimates, upper bound).

## Expected external inputs (to be `Imported.*`)
- Doney, local limit theorem for bivariate stable laws [doney-bivariate, Thm 1].
- Facts from the elementary theory of stable laws: tails in the normal domain of attraction.
- The density of the hitting time and position of correlated Brownian motion. This may be
  derivable.
- The Brownian motion conditioned to stay in the first quadrant with a fixed endpoint, and its
  characterization [sphere-constructions, Lemma 3.4]. Shimura's cone densities, as used in GMS.
- Skorokhod coupling and Sheffield's Theorem 2.5, already available as imports in GMS.

## Log
- 2026-12-03: project set up (`GMSFK2`, depending on `GMSConeTimes` by local path).
- 2026-12-03: **Lemma `prop-subsequence-law`** (`SubseqLaw.lean`, `subsequence_law`), standard
  axioms only.
  - Convergence in law is stated through tails at continuity points (`TailConv`).
  - FAITHFULNESS: the paper assumes iid `ξⱼ`. The proof uses only that the partial sums are
    nonnegative and monotone in `m`, so those are the hypotheses. `N_n` is required to be
    measurable, with `N_n / n → q` a.s.
- 2026-12-05: resumed after closing every GMS gap (the user: "formalize everything"). Plan for
  Lemma `prop-J^H-law`:
  1. Deterministic. `N_H(X(−j,−1))` is the running maximum of the reversed `d`-walk
     (Lindley on the `Y`-window, `cB_window_Y`). So `J_m^H` is the hitting time of level `m` by
     that walk, and `L_m^H = d^*`-value at that time (no `F` in `X(−J_m^H,−1)`).
  2. Convergence in law `(m^{−2}J_m^H, m^{−1}L_m^H) → (τ, V(−τ))`. Use the GMS Skorokhod coupling
     (`Coupling p`, `ConeLimit13.lean`) and continuity of the hitting time at paths that cross
     the level immediately. That crossing property of `U` becomes an `Imported.*` premise
     (a.s. fact for Brownian motion), unless an existing GMS import already gives it.
  3. Tails `(eqn-J^H-tail)`, `(eqn-d-J^H-tail)`: "elementary theory of stable laws" (normal
     domain of attraction ⇒ tail asymptotics). This becomes an `Imported.*` premise stated for
     iid nonnegative/real summands.
  Then `prop-J^H-local` from Doney's bivariate local limit theorem (`Imported.DoneyLLT`).
- 2026-12-05: `JHWalk.lean`, step 1 of the `prop-J^H-law` plan, deterministic, standard axioms.
  - `RW X b k = d_b(−1) − d_b(−1−k)` is the walk read backward. `N_H(X(−j,−1))` is its running
    maximum (`RW_le_cB`, `cB_le_of_RW`, Lindley).
  - `JH_eq_hit`: for `m ≥ 1`, `J_m^H` is the first hitting time of `m` by `RW X .H`.
  - Note for step 2: `L_m^H = d^*(X(−J_m^H,−1)) = RW X .C (J_m^H)` once
    `X(−J_m^H,−1)` has no `F`. With GMS's sign convention (`D(−n) = −d(X(−n,−1))`),
    `m^{−1}L_m^H → −V(−τ)`, with `τ = inf{t : U(−t) = −1}`. The paper writes `V(−τ)`, a sign slip
    (its own proof writes `L_m^H` with `−d`).
