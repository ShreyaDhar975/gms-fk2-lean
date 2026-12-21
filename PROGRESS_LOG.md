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
- 2026-12-05: **Lemma `prop-J^H-law`, eq. `(eqn-J^H-law)`** (`HitConv.lean`, `JHNoF.lean`, `JHLaw.lean`).
  - `cF_JH_window`: `X(−J_m^H,−1)` has no `F`. `LH_eq_RW`: `L_m^H = RW_C(J_m^H)`.
  - `hitT_tendsto`, `val_at_hitT` (deterministic): discrete first-passage times converge when the
    limit path crosses the level immediately.
  - `unifApprox_RW`: on the GMS coupling, `m^{−1}RW_b(k) ≈ −Z_b(−k/m²)` uniformly on `k ≤ T m²`.
  - `JH_law_ae` (a.s. on any `Coupling p`) and `JH_law` (in law: `E f(m^{−2}J, m^{−1}L) →
    E f(τ, −V(−τ))` for bounded continuous `f`).
  - New premise `Imported.LevelCross`: a.s. `−U(−t)` hits `1` at some `τ > 0`, stays below before
    `τ`, and exceeds `1` in every right neighbourhood of `τ`. This is a standard Brownian fact
    (recurrence, strong Markov, Blumenthal 0–1).
  - SIGN: the limit is `(τ, −V(−τ))`; the paper's `V(−τ)` is a sign slip (see `JHLaw.lean`).
- 2026-12-05: **Regeneration and iid structure** (`Regen.lean`, `JLConv.lean`, `JHFinite.lean`).
  - `JH_succ_iff`, `LH_succ`: at `J = J_m^H` the walk restarts on `θ^{−J}X`.
  - `qJL_succ`: `P(J_{m+1}=K, L_{m+1}=L) = ∑_{j<K} ∑_{l'} P(J_m=j, L_m=l') P(J_1=K−j, L_1=L−l')`.
    So the law of `(J_m^H, L_m^H)` is the `m`-th convolution power of that of `(J_1^H, L_1^H)`.
    Proved from independence of disjoint blocks (`indep_inter`) and shift invariance.
  - `mu_HJ_pow`: `P(J_m^H < ∞) = P(J_1^H < ∞)^m`. `mu_HJ_one`: `P(J_1^H < ∞) = 1`, derived from
    `JH_law` and `τ > 0`, with no separate recurrence argument.
- FINDING (`prop-J^H-local`). `J_1^H + L_1^H` is always odd. Each non-`F` symbol changes
  `RW_H + RW_C` by `±1`, and `RW_H(J) = 1`. So `(J_m^H, L_m^H)` is supported on
  `{k + l ≡ m (mod 2)}`, a coset of an index-2 lattice. The paper's
  `sup_{(k,l)} |m³P((J_m,L_m)=(k,l)) − g(k/m², l/m)| → 0` is false as written: the probability is 0
  off the coset, while `g` is bounded below there. The correct statement, from the periodic form of
  Doney's local limit theorem, is `sup |m³P(…) − 2·1{k+l≡m} g(k/m², l/m)| → 0`. It is formalized in
  that form. Downstream uses only need upper bounds and constant factors, so the error is harmless
  there.
- 2026-12-05: **Lemma `prop-J^H-law` complete** (`ConvPow.lean`, `TailImports.lean`,
  `TailAnalysis.lean`, `Marginals.lean`, `JHTails.lean`), standard axioms only.
  - `JH_tail`: `n^{1/2} P(J_1^H > n) → a₀ = 2A√(π/a₂) > 0`.
  - `LH_tail`: `n P(L_1^H > n) → A/a₂` and `n P(L_1^H ≤ −n) → A/a₂`.
  - New premise `Imported.HitJointLaw`: the joint law of `(τ, −V(−τ))` has density
    `gJL(t,v) = A t^{−2} exp(−(a₁ + a₂(v − c)²)/t)`. The constants are explicit from
    `α = 1 − 2p`: `σ² = (1+α)/4`, `σ̃² = α/(1+α)`, `c = (1−α)/(1+α)`.
    This comes from the reflection principle and Gaussian conditioning. It is the content the
    paper's `prop-g-form` proof uses.
  - New premise `Imported.NormalAttraction`: the summand tails in the normal domain of attraction
    (Gnedenko–Kolmogorov). It is stated for iid sums via `convPow`.
  - Computed: the marginal of `−V(−τ)` is Cauchy, `A/(a₁ + a₂(v−c)²)`. So the paper's `a₁, a₂` are
    equal. The marginal of `τ` is `Kτ t^{−3/2} e^{−a₁/t}`.
- 2026-12-05: **Lemma `prop-g-form`** (`GForm.lean`). `gJL` has the stated form, with the paper's
  `a₃ = c` once the sign convention is fixed. It is bounded (`gJL_le_bound`: `≤ 2A/a₁²`) and
  continuous (`continuous_gJL`).
- 2026-12-05: **Proposition `prop-J^H-local`, corrected** (`JHLocal.lean`, `JH_local`).
  `sup_{k,l} |m³P(J_m=k, L_m=l) − 2·1{k+l+m even} g(k/m², l/m)| → 0`.
  - New premise `Imported.DoneyLLT`: Doney's lattice local limit theorem, for summands with
    minimal lattice `{a ≡ b mod 2}` (index 2) and support in the odd coset.
  - Its hypotheses are verified: parity (`qJL_parity`), and the support points `(1,0)`, `(2,1)`,
    `(2,−1)` of `(J_1^H, L_1^H)`, each with positive probability (`nuJL_pos_*`, explicit
    two-letter words). Convergence in law with density `gJL` comes from `JH_law` and
    `Imported.HitJointLaw`.
- 2026-12-05: plan for **Lemma `prop-I^H-law`**, then `prop-J^H-time`.
  - Definitions:
    - `NHf X i = N_H(X(1,i))`;
    - `It X m`: the `m`-th smallest `i ≥ 1` with `NHf X i = 0`;
    - `IH X m`: the least `i` with `N_{H-order}(X(1,i)) ≥ m`.
  1. Forward renewal (like `Regen.lean`). Burgers of the right factor survive concatenation,
     so `N_H(X(1, I+j)) = N_H(X(I+1, I+j))` when `N_H(X(1,I)) = 0`. So the increments of `It`
     are iid via `shiftBy`, and `It` laws are convolution powers (reuse `convPow` with second
     coordinate 0).
  2. `E_m = {X_{It_{m−1}+1} = H-order}` are iid Bernoulli((1−p)/4) (strong Markov at `It`).
     `N_m/m → (1−p)/4` a.s. by Mathlib's `strong_law_ae`. Also `It_{N_m} = IH_m`.
  3. `m^{−2} IH_m → τ_f` in probability on the coupling, using `(eqn-I^H-count)`.
     - `τ_f = inf{t : U(t) = −1}` is the forward analogue: apply `LevelCross`/`HitJointLaw` to
       `B` with the pairs `(B⁰,B¹)` and `(B²,B³)` swapped.
     - The F-correction uses the GMS few-`F` estimate (GMS Lemma 3.7; look for `few_F_*` in
       `gms-cone-times-lean`).
  4. `subsequence_law` gives `m^{−2} It_m → (4/(1−p))² τ_f`.
  5. The tail `(eqn-I^H-tail)` follows from `Imported.NormalAttraction`, with
     `Q = law((4/(1−p))² τ_f)` and the tail computed from `Marginals.lean` by scaling.
  - `prop-J^H-time`: `{n = J_m^H for some m}` equals
    `{X(−n+1,−1)` has no H- or F-orders, `X_{−n} = H}`. By translation and reversal this has the
    probability of `{It_1 > n}`.
- 2026-12-05: `ItRenew.lean`, step 1 of the `prop-I^H-law` plan, deterministic.
  - Defines `NHf` and `It`, with a guard so that `It X (m+1) = 0` once some `It X m` fails.
  - Proves `NHf_shift` (renewal), `It_succ_eq_iff`, `It_succ_spec`, and `It_succ_iff`:
    `It(m+1) = It m + k ↔ It(θ^{It m}X) 1 = k`.
  - Next: the measure part, copying `JLConv.lean`. `{It_m = j ≥ 1}` depends on `Icc 1 j`, and the
    shifted event on `Icc (j+1) (j+a)`. Then `P(It_{m+1}=K) = ∑_{j<K} P(It_m=j)P(It_1=K−j)`.
- 2026-12-05: `ItConv.lean`. `qI_succ` gives `P(Ĩ_{m+1}=K) = ∑_{1≤j<K} P(Ĩ_m=j)P(Ĩ_1=K−j)`, and
  `qI_eq_convPow` writes the law of `(Ĩ_m, 0)` as `convPow (nuI p) m`.
  - Next, step 2: the events `E_m` and `N_m/m → (1−p)/4`.
  - Then step 3: `m^{−2} IH_m → τ_f` on the coupling, with the F-correction from GMS
    `few_F_of_shimura`.
- FINDING (`prop-I^H-law`): the constant `(4/(1−p))²` in `(eqn-I^H-law)` is inverted.
  - An H order is added to `X(1,·)` exactly at renewal times `Ĩ_k` with `X_{Ĩ_k} = H-order`,
    which is the event `E_k = {X_{Ĩ_{k−1}+1} = H-order}`. These events are iid with probability
    `q = (1−p)/4`.
  - So `I_n^H = Ĩ_{T_n}`, where `T_n` is the index of the `n`-th success, and `T_n/n → 1/q`. The
    paper writes `Ĩ_{N_m} = I_m^H` with `N_m = #{k ≤ m : E_k}`. That cannot hold, since
    `Ĩ_{N_m} ≤ Ĩ_m ≤ I_m^H`, and equality fails in general.
  - `prop-subsequence-law` with `N = T` therefore gives `m^{−2} Ĩ_m → q² τ = ((1−p)/4)² τ`.
  - Only the value of `b₀` changes. `(eqn-I^H-tail)` and `prop-J^H-time` are unaffected, since
    they use only `b₀ > 0`. The statement is formalized with `((1−p)/4)²`.
- Route note for step 3: use `Y`, not `X`. `cB_window_Y` says burger counts of `X(1,i)` and
  `reduce Y(1,i)` agree. That gives `N_H(X(1,i)) = d_H(i) − min_{j≤i} d_H(j)` (forward Lindley).
  `I_n^H` counts H orders of `X(1,i)`, which differ from `Y`'s by at most `N_F(X(1,i))`. This is
  the paper's `(eqn-I^H-count)`, where GMS `few_F_of_shimura` makes the difference negligible.
- 2026-12-05: `ItWalk.lean`. `NHf_zero_of_min` (forward Lindley), `first_hit_renewal`, and
  `It_le_of_hit`: `Ĩ_m^H ≤ H_{−m}`, the first time the forward `d_H` reaches `−m`.
  - Next: the forward coupling.
    - `crd b (Zfull (m²) X (k/m²)) = dB X b k / m` (`Zfull_lattice`).
    - Forward `LevelCross`: apply it to `B` with indices `0↔2, 1↔3` swapped.
    - Then `P(H_{−m} ≤ T m²) → P(τ_f ≤ T)`, which gives `P(Ĩ_1 < ∞) = 1` as in `mu_HJ_one`.
- 2026-12-05: `ItFinite.lean`. `mu_HI_pow` (`P(Ĩ_m<∞) = ρ^m`), forward coupling
  (`unifApprox_fwd`, `fwd_cross` = `Imported.LevelCross` for the reflected family `Bs B` via
  `AO.ae_ZB_Bs`), `ae_eventually_HI`, and `mu_HI_one`/`mu_HI_all`: `Ĩ_m^H < ∞` a.s. Axioms standard.
- 2026-12-05: `IHCount.lean` (deterministic). `NOH_succ`: the H-order count of `X(1,i)` grows
  exactly when `X(1,i)` has no hamburger and `X_{i+1}` is an H-order. Hence
  `NOH(Ĩ_k) = ∑_{j<k} ξ_j` with `ξ_j = 1{X_{Ĩ_j+1} = H-order}` and `I_n^H = Ĩ_{T_n}` (`It_Tn`),
  `T_n` = index of the `n`-th success. Sandwich with the `Y`-walk: `NOH_lt_of_walk`,
  `NOH_ge_of_walk` (`NOH ≥ −d_H − N_F`).
  - Next: ξ iid Bernoulli((1−p)/4) (strong Markov at `Ĩ_k`) + SLLN ⇒ `T_n/n → 4/(1−p)`;
    `I_n^H/n² → τ_f` a.s. on the coupling (lower: `NOH_lt_of_walk`; upper: Borel–Cantelli on
    `few_F_of_shimura` with `k = 2`); `subsequence_law` on `Seq × C.Ω`; TailConv ⇒ weak
    convergence via Mathlib `IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem`
    (π-system of `Ioc a b` with non-atom endpoints); tail via `NormalAttraction`.
- 2026-12-05: `IHProb.lean`, `IHConv.lean`, `IHLaw.lean`: **`prop-I^H-law` (eqn-I^H-law) done**
  (`IH_law`, standard axioms; premises LevelCross, Shimura43, Shimura2 and a coupling).
  - `IHProb`: strong Markov at `Ĩ_k` (`mu_inter_Exi`), ξ pairwise independent, identically
    distributed, SLLN (`strong_law_ae_real`), `T_n/n → 4/(1−p)` (`ae_Tn_tendsto`).
  - `IHConv`: `ae_fewF` (Borel–Cantelli on `few_F_of_shimura` with `k = 2`, `ν` between
    `coneMu'` and `1/2`), `ae_IH_tendsto`: `n^{−2} I_n^H → τ_f` **a.s.** on the coupling (the paper
    only claims in probability).
  - `IHLaw`: `tailConv_of_ae`, `subsequence_law` on `Seq × Ω_C`; limit `((1−p)/4)² τ_f` (corrected
    constant, see FINDING above).
  - Next: weak (bounded-continuous) form via Mathlib π-system criterion, then
    `(eqn-I^H-tail)` via `NormalAttraction`, then `prop-J^H-time`.
- 2026-12-05: `IHTail.lean`: **`prop-I^H-law` complete.** `tendsto_integral_of_tail` (tails at
  non-atoms ⇒ weak convergence, via Mathlib's π-system criterion), `IH_weak`, and `IH_tail`:
  `√n·P(Ĩ_1^H > n) → b₀ = ((1−p)/4)·2K_τ > 0`. The law of `τ_f` is the first marginal of
  `HitJointLaw` for `Bs B` (`QI_apply`); AE-measurability of `JLlimit (Bs B)` follows because
  Mathlib maps a non-AE-measurable function to a Dirac mass, and `muG` has no atoms.
- 2026-12-05: `JTime.lean`: **`prop-J^H-time` done** (`JH_time`): `√n·P(∃m, J_m^H = n) → b₁ = b₀`.
  Deterministic: `JT_iff` (via `NH_succ`, prepending with `stepLeft`), `noZero_iff`
  (X(1,i) has a hamburger ∀ i ≤ n ⟺ X_1 = H and X(2,n) has no H/F orders), translation by
  `shiftBy (−(n+1))`. Standard axioms.

## IIDSum / IIDBounds / JHSup — `prop-J^H-sup` (big, small)
- `IIDSum`: iid model `iidP ν = infinitePi (pmfMeasure ν)`; `law_Ssum`: `P(S_m = z) = convPow ν m z`.
- `IIDBounds`: `iid_big` (truncate at N, Markov, `∑ k^{-1/2} ≤ 2√N`) and `iid_small` (Chernoff with
  `E e^{-λξ} ≤ 1 - (1-e^{-1})P(ξ ≥ 1/λ)`, `√λ = m b/(2T)`).
- `JHSup`: `mu_JHLH_iid` transfers events of `(J_m,L_m)` to the iid model; tail inputs from `JH_tail`.
  `JH_sup_big`: `P(J_m ≥ R) ≤ C m R^{-1/2}`. `JH_sup_small`: `P(J_m ≤ T) ≤ exp(-a m²/T)`.
- Paper notes: (i) `eqn-J^H-sup-small` as printed (`P(J_m ≤ R^{-1}) ≤ e^{-aRm²}`) is consistent with
  our form at `T = R^{-1}`; the proof text has typos (`J_m ≤ R`). (ii) `a` depends on `p` (via the
  lower-tail constant of `J_1`), not universal as claimed. Route avoids stable couplings entirely.

## LBounds / LHSup — `prop-J^H-sup` (length) — DONE, no new premises
- Paper's proof is flawed: it uses `m^{-1} S̃_m =d Ỹ` for a *skewed* 1-stable `Ỹ` with zero
  centering, but skewed 1-stable laws are not strictly stable (there is a `m log m` drift term).
- Replacement (`LBounds`): (1) `μtr_bdd`: the truncated means `E[ξ; |ξ| ≤ K]` are bounded uniformly in
  `K`, via tightness of `S_m/m`, truncation at `K m` and Chebyshev (a good event of positive
  probability pins `m μ_{Km}`), then interpolation in `K`. (2) `iid_length`: truncation at `R` plus
  Chebyshev with `E[ξ²;|ξ|≤R] ≤ 2C₁R`.
- `LHSup`: tails from `LH_tail`; tightness from `conv_marginal` with a continuous cutoff `clip`.
  `LH_sup`: `P(|L_m^H| ≥ R) ≤ C m / R`.

## IIDSplit / JHLong — `prop-J^H-long-exact`, pointwise bound (`eqn-J^H-long-exact`) — DONE
- `IIDSplit`: block sums `Fsum s` have law `convPow ν |s|` (`law_Fsum`); disjoint blocks are
  independent; `split_le`: `P(Σ_s+Σ_t = z, Σ_s ∈ A) ≤ P(Σ_s ∈ A)·sup convPow |t|`.
- `conv_upper` (`eqn-J^H-upper-basic`): `P((J_j,L_j)=w) ≤ C₀ (j+1)^{-3}` from `JH_local` (ε = 1)
  and `gJL_le_bound`.
- `JH_long_exact`: all four bounds `m^{-3}`, `k^{-1/2}m^{-2}`, `|l|^{-1}m^{-2}`, `e^{-a₀m²/k}m^{-3}`.
  Premises: SheffieldCoupling, LevelCross, HitJointLaw, NormalAttraction, DoneyLLT.
  Note: `a₀` depends on `p` (as in `JH_sup_small`). Case `m = 1` is handled separately (`⌊m/2⌋ = 0`).
- Not yet: `eqn-J^H-long-exact-sup` (needs `|X(-j,-1)|` sup bound, [shef-burger, Lemma 3.13]).

## WordBack / BlockSplit / LongSup — `eqn-J^H-long-exact-sup` — DONE
- `wordlength_back`: backward Sheffield Lemma 3.13 (`P(sup_{j≤n}|X(-j,-1)| > 2a√n) ≤ C₁e^{-C₂a}`) from
  the proved `Sheffield.wordlength` via translation and `reverse_length` (GMSConeTimes).
- `EJL_add_iff`: block regeneration `{J_{m+n}=K, L_{m+n}=L}` ↔ split at `J_m = j` + shifted block.
- `mu_EJL_split`: measure bound with extra events on either block (independence of disjoint blocks).
- `JH_long_exact_sup`: `P(J_m=k, L_m=l, sup_{j≤k}|X(-j,-1)| ≥ R) ≤ C e^{-a₁m²/k - a₁R/√k} m^{-3}`.
  Constants depend on `p` (paper: "universal" `a₁`; again its `a₀` depends on `p`).

## JHLocalReg — `prop-J^H-local-reg` — DONE (corrected: parity restriction)
- `gJL_lower`: explicit lower bound of `g` on `[1/C, C] × [-C, C]`.
- `JH_local_reg`: for `m ≥ m₀`, `(k,l)` in the box with `k + l + m` even,
  `P(sup_{j≤k}|X(-j,-1)| ≤ A m, (J_m,L_m)=(k,l)) ≥ (1-q) P((J_m,L_m)=(k,l))`.
  Parity is needed: otherwise the conditioning event is null (the conditional statement is vacuous
  or undefined), and the local lower bound `≽ m^{-3}` used by the paper is false.

## PLAN (next): `prop-J^H-time-reg`, `-time-lower`, `-corner-lower`
- The paper's time-reg needs a J-only version of long-exact-sup, hence a **marginal** bound
  `s(n) := sup_a P(J_n = a) ≤ K n^{-2}`. Joint bounds summed over `l` lose a log factor.
  Elementary route (no new premise): `P(J_n=a) ≤ Σ_{|l|≤Mn} P(J=a,L=l) + P(J_n=a, |L_n|>Mn)`
  ≤ `(2Mn+1)C₀/n³ + (s(⌊n/2⌋)+s(⌈n/2⌉))·C_L/(M n/2)·n`... i.e. `s(n) ≤ C M/n² + (C'/M)(s(n/2)+s(n-n/2))`;
  take `C'/M ≤ 1/36` and use strong induction (`⌊n/2⌋ ≥ n/3`). Needs a set-valued variant of
  `split_le`: `P(Σ_s+Σ_t ∈ Z, Σ_s ∈ A) ≤ P(Σ_s ∈ A)·sup_w P(Σ_t ∈ {v | w+v ∈ Z})`.
- Then the J-only sup bound: `P(J_m = k, Hsup k R) ≤ C e^{-a m²/k}·e^{-aR/√k}·m^{-2}`, summed over `m`
  using `JH_time` (`P(E_n) ≍ n^{-1/2}`).

## JMarg — marginal local bound `P(J_n^H = a) ≤ K n^{-2}` — DONE (no new premise)
- `split_le_set` (set-valued split), `iid_marg` (strong induction as planned), `JH_marg`.

## FINDING: `prop-J^H-time-reg` proof gap
- The paper asserts `P(sup_{j≤n}|X(-j,-1)| > A√n, J_m = n) ≼ e^{-a₀A√n/m} m^{-2}` "by the same
  argument" as `eqn-J^H-long-exact-sup`. That argument gives `e^{-a₁R/√k}` with `k = n`, i.e.
  `e^{-a₁A}`, with no `√n/m` gain. The paper's displayed integral also has a typo (`e^{-a₀As}` for
  `e^{-a₀A/s}`). For `m ≪ √n` the event `J_m = n` is a big-jump event (`P ≈ m n^{-3/2}`), so the
  `m^{-2}` factor is not the right size either.
- Planned route: split `Σ_m` at `m = C√n`. Tail `Σ_{m>C√n} P(J_m=n) ≤ K/(C√n)` (`JH_marg`). For
  `m ≤ C√n`, use a big-jump decomposition, or (cleaner) bound `P(E_n ∩ {sup > A√n})` through the
  reversed-word representation `E_n = θ^{-(n+1)}FT n` (`JT_eq_preimage`). Then use regeneration at
  the last time the reduced word length crosses... TBD. Possibly import as a premise if no clean route.

## TimeReg — `prop-J^H-time-reg` — DONE (no new premise; paper's proof gap repaired)
- `JH_time_reg`: ∀ q ∈ (0,1), ∃ A > 0, ∀ n ≥ 1,
  `(1-q) P(E_n) ≤ P(E_n ∩ {∀ j ≤ n, |X(-j,-1)| ≤ A√n})`, with `E_n = ET n = {∃ m ≥ 1, J_m^H = n}`.
  Extra premises: Shimura43, Shimura2 (only through `JH_time`'s `P(E_n) ≍ n^{-1/2}`).
- Route (replaces the paper's flawed `e^{-aA√n/m}` claim):
  * split by `m = N_H(X(-n,-1))` at `M = ⌊ε√n⌋`;
  * `m > M`: `JH_sup_only`, `P(J_m = k, sup ≥ R) ≤ K' e^{-cR/√k} m^{-2}`. This is a J-only block split
    (`mu_EJ_split`) with `wordlength_back` and `JH_marg`. Summing `m^{-2}` over `m > M` gives `2/(M+1)`
    (`sum_Ioo_inv_sq_le`);
  * `m ≤ M`: `small_m`. `E_{a+b}` forces `E_a` on the left block (`ET_subset_shift`, orders of a left
    factor survive), and `N_H` is monotone, so `N_H(b) ≤ M` on the right block. The blocks are
    independent: `P ≤ P(E_a)·P(J_{M+1} ≥ b+1) ≤ (CE/√a)(CJ(M+1)/√(b+1))`;
  * small `n`: trivial, since `|X(-j,-1)| ≤ j ≤ n ≤ A√n` when `A ≥ N`.

## 2026-12-07: Intro and D-setup
- `GMSFK2/Intro.lean`:
  - `prop-partition-function-equiv` (word identity fully proved; map side via `FKMapModel` + `Imported.SheffieldBijection`);
  - `prop-I-reg-var` and `prop-P-reg-var` (from GMS `I_reg_var` and `P_reg_var`);
  - `prop-bm-tip` (`Imported.BMTip`; condition 1 is stated for t ∈ (0,1], since the paper's t = 0 case is false; the start at 0 is made explicit).
- `GMSFK2/DSetup.lean`:
  - `lem-D-equiv`, `lem-D-law`, `lem-D-formulas`, with no imports;
  - the paper's off-by-one is corrected: J_{n,r}+1 =_d J_r.

## 2026-12-07: `prop-J^H-corner-lower` DONE (`GMSFK2/CornerLower.lean`, `JH_corner_lower`)
- Statement: parity condition Even(k+l+m) added, since it is necessary (`qJL_parity`). Otherwise the box is the paper's, [m²/C, Cm²] × [-Cm, εm/2].
- Route: differs from the paper at its "δ small" step, which does not follow from `prop-J^H-local-reg`'s constants. See the module docstring.
  - Right block (m₁ = m - ⌊δm⌋ hamburgers): Brownian-scale event from the support theorem along a linear target path (`point_good`), made uniform by a compactness cover (`finite_good`).
  - Left block: own natural scale; `JH_local_lower` plus `JH_local_reg` (C=2, q=1/2).
  - Cheeseburger subadditivity (`cB_total_le`), then the block-independence sum (`comb_lower`).
- Imports used: SheffieldCoupling, BMSupport, plus those of JH_local and JH_local_reg. No new premise. Axioms: standard only.

## 2026-12-07: `prop-J^H-time-lower` DONE (`GMSFK2/TimeLower.lean`, `JH_time_lower`)
- Result: for all n ≥ 1, c/√n ≤ P(E_n, N_c(X(-n,-1)) ≤ ε√n). Uses the paper's route.
- Large n: corner-lower (box 4, ε/2) is summed over m ∈ [s, 2s], s = ⌊√n⌋, with s parity-matched values l ≤ 0. The events are disjoint (`JH_inj`).
- Small n: the all-hamburger cylinder (`allH_pos`, `allH_sub`).
- No new premise. Axioms: standard only.

## 2026-12-07: `prop-bm-last-hit` DONE (`GMSFK2/BMLemmas.lean`, `bm_last_hit`)
- Derived from a new premise `Imported.ReflectionMarkov`, which combines the Markov property at a fixed time with the reflection principle (Mörters–Peres Thm 2.21/2.5).
- PAPER ERROR: the density constant should be e^{-u²/2t}/(2π√(t(1-t))), not 1/π. The paper's own proof gives 1/(2π). Downstream only the constant a₀ changes.
- Stated for u > 0 (all uses), in CDF form.
- Remaining Brownian lemmas:
  - Z-last-hit (pending; constants recorded in docstring);
  - last-unconditioned: needs the strong Markov property at hitting times;
  - bm-last-cond and bm-uniform: need conditioned-BM Markov / regular conditional laws;
  - bm-point-asymp.

## 2026-12-07: §4.1 DONE (`GMSFK2/IntervalRegVar.lean`): `sum_reg_var`, `interval_reg_var`, `P_interval_reg_var`
- (1+o_{k/n}(1)) is read as: ∀ε ∃δ,N, ∀ n ≥ N, 1 ≤ k ≤ δn, |ratio − 1| ≤ ε. This is uniform in k ≥ 1.
- New premise: `Imported.UniformConvergenceSV` (BGT Thm 1.2.1). Only `interval_reg_var` uses it. `P_interval_reg_var` uses monotonicity instead.
- Deviations:
  - `Measurable g` is assumed in sum-reg-var.
  - In interval-reg-var, Y is ℕ-valued with Y ≥ 1. This is implicit in the paper and a WLOG.
  - P-interval-reg-var runs the paper's argument directly on the word: the last-order-free-time decomposition `IntEv_prob`.
- Internal `Ssum` was renamed `rvSsum` (name clash with IIDSum).

## 2026-12-07: §5.2 DONE (`GMSFK2/FewF.lean`): `few_F_H`, `few_F_H'`, `few_F_orders`, `no_tube`
- No new premises.
- PAPER ERROR: `prop-no-tube` is false as printed when n/r² is small (Sheffield Lemma 3.13 gives a counterexample). We prove the bound with a constant prefactor C₀, which is what the paper's proof gives. Both downstream regimes are unaffected.
- PAPER GAP REPAIRED: the exit argument in no-tube controls only one coordinate. The fix uses blocks reaching all four quadrants (`Blk0`, `not_Blk`), with positivity from the support theorem.
- few-F-H and few-F-orders: statements are faithful; the proof goes through a renewal-in-count lemma (`measure_Qs_le`, `few_Q`).

## 2026-12-07: §3.2 (`GMSFK2/NoOrderBounds.lean`): `I_burger_sup` DONE, `no_order_upper` DONE, `no_order_lower(_cond)` CONDITIONAL
- I-burger-sup uses a simpler route than the paper's dyadic sum: the first both-counts-≥-m time plus Sheffield Lemma 3.13.
- no-order-upper requires h, c ≥ 1.
- Lower bound:
  - parity Even(n+h+c) added;
  - n ≥ C² replaced by n ≥ n₀(C), since the paper's version fails for small n;
  - proved assuming `KQPos p`, the paper's step eqn-KQ-pos ("by GMS Thm A.1"). This is a hypothesis, NOT an Imported premise. OPEN: prove KQPos.

## 2026-12-07: `prop-Z-last-hit` (T=1, u>0) and `prop-bm-point-asymp` DONE (`GMSFK2/BMLemmas2.lean`)
- New premises:
  - `CorrBMDecomp`: Cholesky decomposition with a continuous version (Karatzas–Shreve §3.4).
  - `IndepTimeEval`: evaluation of an independent BM at a random time (Kallenberg Lemma 3.11).
  - `ZMarkovHeatKernel`: Markov property at t=1/2 plus a Dirichlet heat-kernel lower bound (Mörters–Peres, Chung–Zhao). NOTE: this merges two classical facts and is close in content to the paper's own one-line step; a candidate for splitting later.
- Z-last-hit: the paper's range (0,1) should read (0,T). Only T=1 is done; general T needs Brownian scaling.
- REMAINING: last-unconditioned, bm-last-cond, bm-uniform. Notes for these:
  - the window should be [T-ε₁², T);
  - H_b^ζ should read H_u^ζ.

## 2026-12-07: eqn-KQ-pos and `prop-no-order-lower` now UNCONDITIONAL (`GMSFK2/KQPos.lean`)
- `KQPos` as stated in NoOrderBounds is FALSE (`not_KQPos`: for δC large the box lies at negative times). So `no_order_lower(_cond)` with hKQ are vacuous. Superseded.
- Corrected statement `KQPos'` adds δC ≤ 1/2; the paper only uses δC ≤ 1/8. It is proved as `KQPos_holds`.
- Unconditional results `no_order_lower_cond'` and `no_order_lower'`.
- New premise `Imported.MeanderSupport`: the GMS meander law charges every open tube around a path in the open quadrant (Shimura 1985, Garbit 2009).
- Proof: meander positivity, then locating K as the last visit (`KH_last`), then a compactness cover.

## 2026-12-07: §3.3–3.4 DONE (`GMSFK2/NoOrderReg.lean`): `no_order_reg`, `no_order_cont`, `no_order_abs_cont`
- No new premises.
- Deviations:
  - parity is added in cont and abs-cont;
  - "realization" is read as positivity of the conditioning event;
  - cont uses coordinatewise closeness, which is stronger;
  - abs-cont uses U(2A), which is what the paper's argument actually yields.
- Paper typos noted: K_{n,m_h} should be K_{n,m_{h'}} in cont; "realization of X_{K+1}…X_n" should be "X_1…X_K" in reg.

## 2026-12-07: `prop-last-unconditioned`, `prop-bm-last-cond` (both displays) DONE (`GMSFK2/BMLemmas3.lean`)
- Also proved: `E_bound` for general T, via Brownian scaling.
- New premises: StrongMarkovHit, GamblersRuin, WedgeExit (Burkholder/Bañuelos–Smits), QuadSurvivalLower (cone survival ≥ c·min(1,z); Bañuelos–Smits/Shimura).
  - NOTE: QuadSurvivalLower is the paper's display eqn-last-markov0'. It is a classical cone fact, but a candidate for derivation later.
- The quadrant-conditioned Ẑ enters as the hypothesis `IsQuadSM` (strong Markov disintegration; GMS Lemma 3.1).
- Deviations:
  - window [T−ε₁², T);
  - H_u^ζ;
  - v ∈ ℝ, ε, ζ > 0 (generalizations);
  - paper typo Ê ⊆ {τ̂_u > σ}.
- OPEN: `prop-bm-uniform`. It needs a last-exit decomposition of Ẑ at τ̂ (not a stopping time): grid discretization plus continuity of P_t^{u,v}.

## 2026-12-07: `prop-last-conv` DONE (`GMSFK2/LastConv.lean`, `last_conv`)
- Uses Mathlib's `levyProkhorovDist`, uniformly in m ∈ [√n/C, C√n].
- New premise `Imported.MeanderMinNoAtom`: the meander's min of Û over [a,1] has no atom (Shimura/Garbit, Mörters–Peres 2.21/2.11). The paper's uniform conditions 2 and 3 are derived from it by compactness.
- Paper slip: {τ̂_u = 0} = {Û(1) < u}, not {sup Û < u}.
- τ̂ convention `lcTau` agrees with the paper a.s.; `lcTau_eq_lastHit` relates it to the project's `lastHit`.
- The discrete triple equals lcPsi exactly (`lc_triple_eq`), so no rounding error term is needed.

## 2026-12-07: `prop-bm-uniform` DONE in averaged/disintegration form (`GMSFK2/BMUniform.lean`)
- The last-exit identification is PROVED (`bu_last_exit`) by grid discretization, the fixed-time Markov property and dominated convergence.
- Hypotheses on the objects:
  - `IsQuadMarkov`: simple Markov at fixed times;
  - `IsBridgeKernel κ`: regular conditional law given Ẑ(t), weakly continuous.
- `bm_uniform` gives (i) kernel continuity and (ii) the averaged conditional law, both in Lévy–Prokhorov distance; `bm_uniform_restrict` is the version actually used in thm-local-conv.
- Item 2 (Ẑ^{u,v} conditioned on its own last exit) is unused in the paper and not formalized.
- CAUTION: premise `Imported.QuadBridgeKernel` (used only by `bm_uniform_of_quad`) quantifies over every ρ with IsQuadSM ∧ IsQuadMarkov. It is true only if those characterize Shimura's law. Prefer the κ-hypothesis versions; revisit.
- Note for thm-local-conv: the restriction time s must be ≤ the left end of the time window.

## 2026-12-07: §4.2 mostly DONE (`GMSFK2/CornerLocal.lean`)
- Done:
  - `interval_local_upper` (corrected) and `interval_local_lower`;
  - `corner_to_interval` and its realization form;
  - `corner_local_upper`, `corner_local_lower`.
- No new premises.
- PAPER ERROR: interval item 1 is false as printed (h=c=r=n, k=n/2). Fixed by adding the hypothesis (2r ≤ h∧c ∨ (h∧c)² ≤ Cn).
- PAPER GAP REPAIRED:
  - corner item 2: the stopping time P̲* fails, replaced by the first order-free time in [n−k/2, n−k/4] with a shifted count box;
  - corner-to-interval: the window for the sup bound is extended.
- Unused hypotheses dropped, including "h,c ≥ n^{ξ/2}" (ξ is undefined).
- BLOCKED on thm-local-conv:
  - interval item 3, which needs: ∀C,q ∃A,n*: P(sup_{j≤m}|X(1,j)| ≤ A√m | E_m^{h,c}) ≥ 1−q;
  - corner item 3, which needs interval item 3.

## 2026-12-07: §5 and `thm-empty-prob` DONE (`GMSFK2/EmptyProb.lean`, `thm_empty_prob`)
- Statement: ∀ε ∃N, ∀ n ≥ N, n^{−1−2μ−ε} ≤ P(X(1,2n)=∅) ≤ n^{−1−2μ+ε}.
- PAPER ERROR: `prop-reduced-empty-event-prob` is false as printed. Since ξ > 2/3, E_n^1 = ∅, which would contradict the lower bound (proved: `ep5R_not_orig`). Fixed by replacing ξ^k with ξ^k/2 in N_n^k, K_n^k, E_n^k (k=0 unchanged). The exponent becomes −1−2μ+(1+μ)ξ^𝕜, which still tends to −1−2μ.
- Proof reworkings:
  - lower bound: recursive stack-clearing plus a finite net;
  - reduced lemma: union bounds with no_tube, few_F_H' and wordlength_back;
  - upper-bound containment uses the realized h.
- No new premises. BMNotAtMin (from GMS, through J_reg_var) is used in FK2 for the first time.
- Not needed: no-order-endpoint, thm-local-conv, interval/corner item 3.

## 2026-12-07: §3.6 DONE (`GMSFK2/Endpoint.lean`): `prop_K_uniform`(+zeta), `prop_endpoint_realization`, `prop_bdy_regularity`, `prop_no_order_endpoint`
- New premises:
  - `CorrBMExists`;
  - `MeanderQuadSM`: the meander satisfies the IsQuadSM strong-Markov disintegration (GMS I Lemma 3.1, Shimura §3). REVIEW: IsQuadSM bundles law, start and Markov properties.
- PAPER GAPS REPAIRED:
  - eqn-R_n(x)-lower needs orders, not burgers (`ep_time_lower_ord`);
  - the cell cover leaves a band uncovered (fixed in `ep_cover`);
  - the unbounded top band is not covered by K-uniform, handled separately (`ep_top`).
- Typo: F^H_{n,m_c^δ} should read F^H_{n,b}.

## 2026-12-07: FV result 16 (`lem:outer-depth`) DONE (`FV/OuterBoundaryTree.lean`)
- Covers the critical GW height tail and B-tail, with no variance assumption (FV_PLAN issue 12 confirmed). No premises.
- Results 17–21 are not yet done. Their blockers are listed in the agent report: word-level decorated-forest construction, the Lukasiewicz link, results 19 → §5 eq:rw-survival-bound (chunk D1), and A2's results 8, 9.

## 2026-12-07: FV results 1, 5, 6 DONE; 7, 8 pathwise layer only (`FV/Brownian*.lean`)
- Result 1: wedge-kernel corner asymptotics, from the eigenfunction-series definition. The link to the killed-BM density is still to be imported (`WedgeKernelSeries`).
- Result 5: bi-domination.
- Result 6: bi-mixtures (Mathlib Prokhorov).
- Results 7–8: deterministic reduction (`fva_avoid_of_ABC`, `fva_cone_strict_of_avoid`). The a.s. part is OPEN. Lemma 7(A) needs Williams time reversal and Blumenthal 0-1.
- Not done: 2, 3, 4, 9, 10.
- **FINDING (affects the GMS cone-times repo, already pushed):** `GMS.Imported.ConeRegular` is FALSE as stated. Its H4 quantifies over all t, and fails at the first return to a local-min level (`fva_H4_fails_at_local_min`, deterministic half). Consequently `thm_cone_limit` items 2 and 4 are vacuous. Fix: restrict H4 to cone times (`fva_ConeRegCone`; `fva_uZ_tendsto_left/right` re-derive what is needed). TODO: repair in gms-cone-times-lean and push.

## 2026-12-07: FV results 44, 45, 51, 57 DONE (`FV/Resample.lean`, `FV/Deterministic.lean`, `FV/EndpointCount.lean`)
- No premises.
- Results 44, 45 (resampling): `er_exterior`, `er_selected`. The factorization uses interior/exterior independence instead of the paper's letter-weight argument.
- Result 51 (deterministic bulk cone analysis): `bulk_cone_limits`, `_strict`, `_perturb`, `_strict_persist`. The perturbation holds outside a countable exceptional set of q.
- Result 57 (Prop 15.1): exact computations.
  - Q_n[X_{2n}=F] = 2p/(1+p).
  - Q_n[τ^{1,2}=2] = (p/4)u_{n−1}/u_n.
  - τ is uncapped; the threshold is i−φ(i) ≥ nr−1.

## FV chunk B: results 14, 15 (FV/RecordLLT.lean)
- `renewal_bridge` (result 14): conditional path functional given J_m=k, L_m=l converges to the explicit Q_{s,v} (built from 4 independent BMs), uniformly on boxes S₀≤k/m²≤S₁, |l/m|≤V₀, for 1-Lipschitz bounded F on C([0,T],ℝ²).
- `renewal_cutoff_LLT` (result 15): m³ P(J_m=k, L_m=l, NC ≤ a) → g_b(s,v) = 2 gJL(s,v) Q_{s,v}[M ≤ b].
- New premise `FV.Imported.FirstPassageBridgePrefix` (Williams path decomposition / first-passage bridge prefix density; Revuz–Yor VI§3, XI§3; Fitzsimmons–Pitman–Yor 1993). Non-hitting of the 3D bridge is derived from it.
- Deviations: parity-corrected LLT (factor 2, Even(k+l+m)); compact sets as boxes.
- OPEN: `renewal_cutoff_LLT` takes the paper's no-atom claim for max V (l.1437-1470) as explicit hypothesis `hNoAtom`; to be discharged.
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk D1 (part): §5 U2 estimates, Lemmas 25, 26 (FV/Shield*.lean)
- `fvd_rw_race` (eq:rw-race), `fvd_rw_gap` (eq:rw-gap, cross-multiplied, c ≥ 1), `fvd_shield_monotone` / `fvd_shieldOK_mono` (Lemma 25, deterministic for every stack), `fvd_shield_tilt` (Lemma 26).
- New premises: `FV.Imported.ReducedWalkTail` (Berestycki–Da Silva arXiv:2512.05867 Cor 1.2, Props 3.5–3.6; θ ↔ π⁻¹ arccos ρ identification unchecked, FV_PLAN issue 4), `FV.Imported.HarrisProduct` (Harris inequality on product measures on ℤⁿ).
- Deviations: Laplace/Gamma steps replaced by summation by parts + Chernoff; unconditioned O_m transfer needs m ≥ 1 (false at m = 0); only liminf O_m/m ≥ G proved/needed. Paper leaves implicit that reduced W_m has only cheeseburger orders (proved).
- OPEN: `fvd_rw_gap` takes `fvd_BrownianGapPos` (P[G>0]=1, FV l.1814–1827) as hypothesis; it rests on sec:renewal-maximum (l.1437–1470), the same claim as RecordLLT's `hNoAtom`.
- Results 27–29 (ShieldReg*) still in progress.
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk D1 (rest): §7 R0–R4, Prop 27, Cor 28, Cor 29 (FV/ShieldReg*.lean)
- `fvd_shield_probability` (eq:shield-probability), `fvd_shield_recognition`, `fvd_shield_condLaw`, `fvd_shield_condLaw_stop` (U3 + conditional law), `fvd_shield_regularize` (Prop 27), `fvd_shield_RN` (Cor 28), `fvd_shield_inverse` (Cor 29, M = s+1). Each has an `_of` form taking RaceBound/GapBound/Tilt.
- No new premises. Prop 27 / Cor 29 inherit `fvd_BrownianGapPos` via the gap estimate.
- Deviations: events B of the unread word must be NegDep (identity false otherwise); cross-multiplied conditional laws; constants b = min(ε₂/2,1/2), δ = min(1/4, ηb/4), q = 2^{-⌈2M⌉}; Cor 29 integral as lintegral of indicator.
- Axioms: propext, Classical.choice, Quot.sound.

## FK II: thm-local-conv (GMSFK2/LocalConv.lean), item-interval-reg / item-corner-reg (GMSFK2/CornerReg.lean)
- `local_conv`: existence of Mhat (prob. measure) with (i) weak convergence of the conditioned empty-word path, (ii) uniform LP-closeness of lcLaw to rescaled Mhat, (iii) Mhat∘ep_fwd is a quad SM for a correlated BM, (iv) LP convergence of the LocalEvent-conditioned law to κ(1,(h/√n,c/√n)) for any Markov κ satisfying IsQuadMarkov/IsBridgeKernel (explicit hypotheses; `QuadBridgeKernel` NOT used). Parity Even(n+h+c) required (LocalEvent empty otherwise).
- Route deviation: weighted transfer (Lipschitz weight bounded via prop_endpoint_realization + no_order_lower_cond') in place of the paper's cell conditioning; avoids continuum boundary-thinness.
- `cr_tight` (eqn-olP-reg, product form), `interval_local_reg`, `corner_local_reg` (+ RenewalTauberian).
- Paper gap repaired: eqn-olP-reg is applied near the axes (h' ∈ [h−r,h+r], r ≤ C(h∧c)) where it fails; fixed for r > √n/(2C) with meander tightness + cl_Q_ge. Interval lemma generalized to n ≤ D(n−k). Interval-reg drops hypotheses k ≥ 1, r ≤ C(h∧c), h,c ≥ n^{ξ/2}.
- No new premises (22 existing premises inherited wholesale, not minimized). Axioms: propext, Classical.choice, Quot.sound.
- FK II is now fully formalized modulo the listed Imported premises.

## FV chunk A: results 7, 8, 9, 10 (a.s.), 2–4 (fdd level) (FV/Brownian{AS,Dip*,NonReturn,Records,Entrance,Bridge,Ident*}.lean, top FV/BrownianA2.lean)
- Lemma 7 `fva2d_levelAvoid`, Cor 8 `fva2d_cone_strict`, Lemma 9 `fva9_nonReturn`, Lemma 10 `fva_records` (+ `fva2r_records_after` with shifted-IsCorrBM hypothesis, `fva2r_records_rev`).
- Step (A) of Lemma 7 (paper's own step) derived from Williams reversal + weak Markov + Borel–Cantelli on fast scales; steps (B), (C) need no premise (Gaussian increments + Fubini; no strong Markov).
- Lemma 10 route: purely Brownian (cone-time existence, scaling, proved time-reversal invariance, Blumenthal, Cor 8); does not use late_F / discrete coupling.
- Lemma 2: radial Bessel integral, normalization, entrance law, Scheffé (new), TV convergence j = 1, 2 (+ general j assuming limit mass 1). Lemmas 3, 4: one/two-time marginals; weak continuity of killed-bridge kernel proved. NOT done: excursion path measure existence, Lemma 3 for j ≥ 3, Lemma 4 for j = 2, path-space/monotone-class closure, D→W whitening in 2–4.
- New premises: `FV.Imported.WilliamsReversal` (Williams 1974; Revuz–Yor VII 4.6), `WedgeKernelSeries` (inequality form; Carslaw–Jaeger §14, Bañuelos–Smits 1997), `ReflectionSup`, `Blumenthal01`, `WedgeKernelCK` (positivity + Chapman–Kolmogorov). Reused `GMS.Imported.ConeTimeExists`.
- Deviations: one-sided motion on windows in (0,∞) (IsCorrBM is 0 for t ≤ 0); two-sided/time-reversed/locally-a.c. transfers and `fva_ConeRegCone` derivation not formalized. No false statements found.
- Axioms: propext, Classical.choice, Quot.sound.

## FV sec:renewal-maximum (FV/RenewalMax*.lean, FV/RenewalGap*.lean)
- `fvb_noAtom`: max V under Q_{s,v} has no atoms (discharges `hNoAtom`); `renewal_cutoff_LLT'` (result 15, unconditional modulo premises).
- `fvm_gapPos : fvd_BrownianGapPos`; unconditional `fvd_rw_gap'`, `fvd_shield_regularize'` (Prop 27), `fvd_shield_inverse'` (Cor 29).
- New premise `FV.Imported.Blumenthal01Fin4` (Blumenthal 0-1 for 4 independent BMs, rational-time germ events; Mörters–Peres 2.7, Karatzas–Shreve 2.7.17). Reused LevelCross, HitJointLaw, FirstPassageBridgePrefix.
- Route deviations: endpoint atoms via Blumenthal on the explicit bridge + time reversal (proved Brownian); atoms at b ≠ max(0,v) via an independent Gaussian "tent" shift + Fubini instead of strong Markov at the first hit; gap positivity by integrating the prefix-density premise over (s,v) and letting a → 1⁻.
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk C: results 17–21 (FV/Outer*.lean, top FV/OuterUpper.lean)
- 17 `fvc_raw_overshoot`, 18 `fvc_one_anchor` / `fvc_one_anchor_endpoint`, 19 `fvc_fp_tails` (γ = 2 − 2μ), 20 `fvc_fp_right_upper` (+ `fvc_fp_blocksum_tight`), 21 `fvc_outer_full_upper` (any root shift). Helpers: `fvc_treeMax` (GW per-tree max tail, no variance assumption), `fvc_xiMean` (E Ξ = 1), deterministic `fvc_outer_split`, `fvc_left_le`, `fvc_right_le`.
- No new premises (SheffieldCoupling, LevelCross, HitJointLaw, NormalAttraction via JH_tail; ReducedWalkTail).
- GAP (open): outer perimeter is the word formula (GMSI eqn-nu-discrete); its identification with map-level Len(∂M^∞(ℓ)) needs GMSI Lemma 2.7 (length part), not in gms-cone-times-lean (only `card_Minf`).
- Deviations: sup over all F-times with `fvc_rootOK` (covers every root-surrounding loop in the M^in reading; stronger); hamburger colour + swapSeq; Wald-type per-tree bound replaces mirroring/invariance argument in 18; Chernoff on coin interleaving in 19; sub-probability "iid blocks" in 20; K_reg_var and FV results 8, 9 not needed.
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk A: Lemmas 2–4 at path level (FV/BrownianExc*.lean, top FV/BrownianExc.lean)
- Lemma 2 for every j: `fvx_chain` (iterated entrance law / Chapman–Kolmogorov), `fvx_exc_mass`, `fvx_brj_mass`, `fvx_tv_times` (L¹ convergence of bridge densities to the excursion density).
- Lemma 3: `fvx_identification(_law)` for all fdds; `fvx_IsExc_unique` (path-space uniqueness via Mathlib's evaluation-generated Borel σ-algebra on C(X,Y) + finite cylinders); `fvx_identification_path(_eq)`.
- Lemma 4: `fvx_Kp_continuousAt` (strong Feller for the j-time bridge kernel), `fvx_integrated` (tightness + integrated criterion ⇒ convergence to an excursion law; Prokhorov from Mathlib), quadrant version `fvx_integrated_quadrant` via whitening homeomorphism (`fvx_white_cov`, `fvx_white_image`, ω = arccos(−p/(1−p))).
- No new premises (only WedgeKernelCK).
- Deviations: bridge/integrated conditions required only for fdd functionals (weaker hypothesis); quadrant excursion and Σ-killed bridge kernel defined by whitening transport (identification with the Σ-killed bridge not proved).
- OPEN: independent existence of the excursion from the GMSI meander (l.546–561); downstream uses must take `∃ μ, fvx_IsExc …` or get it from Lemma 4's conclusion.
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk C3: results 22–24 (FV/OuterArc*.lean, top FV/OuterArc.lean)
- 22 `fvo_outer_forward_exits` (a.s. both coordinates go below W(t) right after every maximal forward cone interval; single common time u, stronger than paper). Recurrence `fvo_recurrent` proved.
- 23 `fv_outer_positive_arc` (positive arc for every maximal proper child, both coordinates; stronger). 24 `fv_outer_liminf` (liminf n^{-1/2} outerLen > 0 for the root loop family).
- New premise `FV.Imported.StrongMarkovStop` (strong Markov for IsCorrBM at Galmarino stopping functionals; Mörters–Peres 2.16, Karatzas–Shreve 2.6.15, Revuz–Yor III.3.7).
- Hypotheses (not premises): h2a/h2b (reversed/shifted increments from rational times are correlated BMs — true for GMSI's two-sided ZB, link not formalized); 24 also takes `fvo_LoopBubbleConv` = conclusion of GMSI Lemmas 2.10/2.11/2.13 (GMSI's Lean proof goes through the false H4 `ConeRegular`, so it is NOT reused).
- OPEN: ZB link for h2a/h2b; re-derive GMSI 2.10/2.11/2.13 under corrected `fva_ConeRegCone`; marked (non-root) families in 24; Len = word formula (same gap as 21).
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk A3: results 11–13 (FV/NearFull*.lean, top FV/NearFull.lean)
- 11 `fvn_blc_h_transform` (existence via premise; scaling and germ triviality PROVED for every Y satisfying the characterization `fvn_IsHProc`), 12 `fvn_blc_entrance_cones`, 13 `fvn_blc_near_full`.
- New premises: `FV.Imported.WedgeKernelPolar` (killed heat kernel of correlated BM in the quadrant, whitened polar form, equality; Carslaw–Jaeger §14.10, Bañuelos–Smits 1997 (2.6)), `FV.Imported.DoobHTransform` (existence of the Doob h-transform conditioned to stay in the cone; Doob, Garbit 2009, Denisov–Wachtel 2015).
- Deviations: Y given by explicit characterization; harmonicity of 𝔥 from kernel series + entrance identity; germ triviality via Scheffé TV convergence; a_j → 0 not monotone; rational discretization instead of measurable selection.
- OPEN (hypotheses of 13 because the excursion is not independently constructed): `hac` (abs. continuity of the stopped excursion w.r.t. Y), `hreg` (cone regularity of the excursion on (0,1)), `hrev` (reversal invariance).
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk D2: results 30–37 (FV/Completion*.lean, 61 files, top FV/Completion.lean)
- `fve_result30` … `fve_result37` (statements `fve_Stmt30` … `fve_Stmt37` in FV/CompletionDefs.lean). History conditioning stated for every finite word x, cross-multiplied (stronger than stopping-time realizations). 37 in Arzelà–Ascoli modulus form. Utilities `fve_potter_psi0/psi2`, `fve_fewF`.
- `fve_Prem.ofGapPremises` uses `fvm_gapPos`, so no BrownianGapPos hypothesis.
- New premise `FV.Imported.MeanderEndpointDensity` (34a, 37): two consequences of the meander endpoint density c𝔥(z)e^{−Q/2} (Shimura 1985, Garbit 2009, Denisov–Wachtel 2015; tex lc-meander-density). CAUTION: stated for `GMS.PS.IsMeanderLaw` (weak limit of discrete conditioned paths), so implicitly includes the identification of that limit with the Brownian meander (GMSI Thm 5.1).
- Deviations: Λ_n(√(δn)) → comparable Λ_n(√Δ); integer L; 30 sums the full shell series (no truncation); 31 support fact via summed `JH_corner_lower` instead of Brownian functional limit; 32 positive success prob from GMSI `blockA` instead of invariance principle; 33 blocks shrink by 4; 34 δ^{1+μ} as (δ/(1−δ))^{1+μ}, thin-strip ζ instead of ζ²; 36 final-strip threshold √(δn). Parity Odd(n+l).
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk E1: U4, results 38–43 (FV/LargeBlock*.lean, top FV/LargeBlock.lean)
- 38 `fvl_large_block` / `fvl_large_block'` (hE from `thm_empty_prob`), CONDITIONAL on `hC : fvl_l_Centered p` (Lemma 39's centered estimate eq. lb-centered-local).
- 39: locality `fvl_A_local`, `fvl_g_a_Local`; Markov/translation step `fvl_l_local`. `fvl_c_centered` derives `fvl_l_Centered` from 21/24 premises + `fvl_c_Coupling13` (GMSI Thm 1.13 coupling + 24's hypotheses; GMSI's Lean proof used false ConeRegular) + OPEN `fvl_c_Remaining` (paper's own argument l.4053–4119: envelope shrinking, right-endpoint convergence, b n → ∞, constant choice).
- 40 `fvl_a_amp*` (Mathlib Hoeffding, no premise). 41 `fvl_uniform_root` (counting form; rigidity of rooted maps proved). 42 `fvl_reroot_ident`. 43 `fvl_witness_core`, `fvl_witness`. U4 dictionary in LargeBlockTransfer0/1, `fvl_good_D`.
- GAP CLOSED: `fvl_bdryLen_outer` proves map-level bdryLen = `fvc_outerLen` (GMSI Lemma 2.7 length part), so results 21, 24 hold for the map-level perimeter.
- New premise `FV.Imported.SheffieldReroot` (Sheffield 2016 §4.1 bijection, existence + uniqueness of the rerooted word in this encoding; hand-checked n = 1 only — REVIEW).
- `fvl_Eml` is a verbatim copy of `fve_E`'s body.
- Axioms: propext, Classical.choice, Quot.sound.

## FV chunk E3 (partial): results 46–48 (FV/Transfer*.lean, top FV/Transfer.lean)
- Statements (FV/TransferDefs.lean): `fvt_Stmt46`, `fvt_Stmt47` (StrictMono φ added — false without it; drops the paper's "A_n tight under Q_n" hypothesis, stronger), `fvt_Stmt48` (tightness of W_n under Q_n, limits ≪ excursion, joint mark convergence), `fvt_StmtEndErr`.
- PROVED: 47 `fvt_result47`; eq:fv-end-errors `fvt_end_errors` (every A); abstract core of 46 (`fvt_ac_close` diagonal argument via dominated convergence t → 1, `fvt_sub_limit`, `fvt_le_of_tendsto`).
- OPEN: concrete 46 (per-δ domination l.4532–4542 needs eq:ed-density — excursion entrance density vs meander law — unavailable since the excursion is not constructed); 48 (mixture decomposition via 38/45, path tightness from 37, coupling eq:fv-path-coupling, mark transfer); U5. Agent stopped on usage budget.
- No new premises. Axioms: propext, Classical.choice, Quot.sound.

## FV chunk F (partial): U6, 49, eq:bulk-local-weight, Theorem 1.1 from explicit core (FV/Bulk*.lean, top FV/Bulk.lean)
- Statement `fvf_StmtThm11` (FV/BulkDefs.lean): Z^n|[0,2] under Q_n converges weakly to a quadrant excursion law of duration 2 (`fvx_IsExcD` via whitening).
- `fv_thm_finite_path (hCK) p hp0 hp1 (h48 : fvt_Stmt48) (hE : ∃ E, excursion law of duration 1) (hcore : fvf_Core52)` : `fvf_StmtThm11`. PROVED: Z^n = √2 W_n(1 − t/2), tightness from 48, interior positivity and endpoints → 0 from P ≪ E, subsequence principle + Lemma 4 (`fvx_integrated_quadrant`).
- OPEN hypothesis `fvf_Core52` = the integrated bridge criterion along convergent subsequences (the real content of §14–15: Lemma 50, U7 convergence and prefix comparison, U8 barrier bridge, §15 exterior-conditioning argument). Also open: `hE` (excursion existence), result 48.
- PROVED: 49 `fvf_bulk_shield` (+ event identity, ρ = N case), eq:bulk-local-weight `fvf_bulk_local_weight` (with hypothesis `hgcont`: boundedness/uniform continuity of the marked kernel g_b, asserted by the paper), eq:bulk-fresh-F `fvf_bulk_fresh_F`.
- Deviations: history hypothesis required on the whole cylinder; t ≥ 1/2; Core52 in forward coordinates on [0,2] (so the paper's final reversal/scaling step is not needed).
- No new premises. Axioms: propext, Classical.choice, Quot.sound.

## FV chunk G: results 53, 55, 56 (Theorem 1.2), 58 (FV/Cones*.lean, top FV/Cones.lean)
- `fv_thm_finite_cones (h11 : fvf_StmtThm11) (h48 : fvt_Stmt48) (hE1 : ∃ E, duration-1 excursion) (h13 : fvg_Hyp13 for every duration-2 excursion law) (hQc hQ) : fvg_Thm12 p hp0 hp1 Q` — all five items (coupling with X^n ~ Q_n and excursion e; uniform convergence; cone times = limits of admissible sequences incl. 2; v, u, direction convergence; maximal intervals; first times τ_n^{a,r} → τ^{a,r} < 2).
- 53 `fvg_lem53(')` (T = 2), 55 `fvg_prop55` (a.s. coupling form, stronger), 58 `fvg_cor58`.
- New premises: `FV.Imported.ExcStrongMarkovAC` (strong Markov + local abs. continuity of the excursion w.r.t. correlated BM at stopping times), `FV.Imported.SkorokhodTransfer` (Skorokhod representation with word transfer; marks as graph-carried law), `FV.Imported.ExcPathSupport` (excursion in the open quadrant at all interior times).
- Route: 55 read off result 48's maximal-interval marks (Lemma 54, 46, 47 bypassed). Item 4 allows b = 0, c = 2 not in Q (stronger).
- FINDING: `tauDisc` (FV/EndpointCount.lean) lacks 1 ≤ i, which makes Cor 58 false as written for a ≤ 0; used `fvg_tauDisc1 n a r = tauDisc n (max a n⁻¹) r` (paper's range 1 ≤ i ≤ 2n). Item 5 unaffected (a > 0).
- Hypotheses carried: Theorem 1.1 and 48 (themselves conditional, see above), hE1, Prop 13's hac/hreg/hrev.
- Axioms: propext, Classical.choice, Quot.sound.

## FV: existence of the Brownian quadrant excursion (FV/ExcExist*.lean, top FV/ExcExist.lean)
- `fvy_exc_exists` (wedge, every T > 0, reversal-invariant), `fvy_IsExc_rev` (every wedge excursion law is reversal-invariant), `fvy_excD_exists` (quadrant), `fvy_hE`.
- Route deviation: space-time inversion of the h-process Y of Lemma 11, X(t) = (1 − t/T)·A·Y(t/(1 − t/T)); fdds of X equal the excursion fdds exactly (`fvy_X_fdd`, Markov induction + telescoping kernel identity); continuity at T from reversal symmetry of the fdds (`fvy_excLaw_rev`). Not the paper's meander gluing (l.546–561), no Kolmogorov extension.
- Corollaries: `fv_thm_finite_path'` (Theorem 1.1 without hE), `fv_thm_finite_cones'` (Theorem 1.2 without hE1).
- No new premises (WedgeKernelCK, GMS.FK2.Imported.CorrBMExists, DoobHTransform).
- Still open: Prop 13's hac, hreg (and transport of the proved reversal invariance to `fvg_Hyp13`'s hrev form).
- Axioms: propext, Classical.choice, Quot.sound.

## FV result 48, item (1) tightness (FV/Transfer48*.lean, top FV/Transfer48.lean)
- `fvt_result48_tight` (from h37, `fvu_Hyp38` = conclusion of `fvl_large_block'`, P(E_n) poly lower bound) and `fvt_result48_tight'` (discharged via `fve_result37`, `fvl_large_block'`, `thm_empty_prob`; remaining paper-internal input `fvl_l_Centered`). Conclusion: `fvt_TightAlong (fvt_Q p) fvt_W`.
- Proved ingredients: Arzelà–Ascoli compacts `fvu_isCompact_osc`, `fvu_tight_of_osc`, block modulus from 37 `fvu_blockOsc_of_37`, mixture decomposition `fvu_mixture` (via 44/45, invariance of ι_n(a) under interior resampling), path coupling eq:fv-path-coupling `fvu_coupling` / `fvu_cpl_det`.
- OPEN: item (2) P ≪ E (route documented: fva_bi_mixtures + fvt_Stmt46 + closed-set Slutsky + fvt_sub_limit) and item (3) marks. So `fvt_Stmt48` remains a hypothesis of Theorems 1.1/1.2.
- No new premises. Axioms: propext, Classical.choice, Quot.sound.

## FV open items: results 23–24 for GMSI's ZB (FV/OpenArc*.lean, top FV/OpenArc.lean)
- h2a/h2b discharged for the two-sided ZB: `fvw_ZB_version` (measurable continuous version), `fvw_isCorrBM_shift`, `fvw_isCorrBM_rev` (every real q; explicit driving motions, joint Gaussian, two-sided covariance (|x|+|y|−|x−y|)/2, Mathlib `isPreBrownianReal_of_covariance`, `iIndepFun_of_covariance_eq_zero`).
- `fv_outer_positive_arc_ZB` (23 unconditional for ZB), `fv_outer_liminf_ZB` (24 for ZB given hX), `fv_outer_liminf_coupling` (24 for the GMSI Thm 1.13 coupling C, given only `fvo_LoopBubbleConv`; AllM/no-flex/convergence from GMSI `ae_allM`, `ae_noflex_all`, `C.hconv`).
- Marked families: `fvw_outer_liminf_marked`, `fv_outer_liminf_marked_ZB` (abstract: recentred word sequences supplied with their own hX).
- No new premises. Axioms: propext, Classical.choice, Quot.sound.

## FV open items: Prop 13's excursion hypotheses (FV/Open13*.lean, top FV/Open13.lean)
- `fvr_hrev` (reversal invariance, transported from `fvy_IsExc_rev`), `fvr_hac` (exact density of the excursion on [0,1] w.r.t. the h-process Y, bounded weight ρ_b; `fvr_core`, `fvr_density`, path-level extension `fvr_ext1`; then scaling), `fvr_hreg` (cone regularity on (0,1) via Cor 8 / Lemma 9 on rational windows, forward part via time-reversed windows, transferred with ExcStrongMarkovAC).
- `fvg_hyp13_holds`, `fv_prop13` (Prop 13 for every duration-2 excursion law, unconditional modulo premises), `fv_thm_finite_cones''` (Theorem 1.2 without h13; still assumes Theorem 1.1 and result 48).
- No new premises. Axioms: propext, Classical.choice, Quot.sound.

## FV open items: Lemma 39 centred estimate, result 38 unconditional (FV/Open39*.lean, tops FV/Open39.lean, FV/Open39H2.lean)
- `fvl_l_centered_holds'` : `fvl_l_Centered p`; `fvl_large_block_holds'` (result 38 without hC); `fvl_c_coupling13_holds` (GMSI Thm 1.13 coupling + 24's hypotheses).
- `fvs_loopBubbleConv (G : Good Z Xs) : fvo_LoopBubbleConv Z Xs` — GMSI Lemmas 2.10/2.11/2.13 derived from GMSI's (now non-vacuous, after the ConeRegular fix) `Good` structure.
- Root cone times at small/large scales a.s. (`fvs_rootTypes_ae`: MaximalRegular + Blumenthal01Fin4 + sign-flip symmetry; Brownian scaling at large scales), start enumeration `fvs_startEnum`, core event, constants, union bound with result 21 at two scales.
- Deviation: `fvl_c_Remaining` as stated (arbitrary coupling with only 24's hypotheses) is NOT proved; bypassed by a direct route on GMSI's coupling.
- No new premises (uses GMS thm_cone_limit premises incl. corrected ConeRegular, MaximalRegular, LoopRegular; FV premises of 21/24; Blumenthal01Fin4). Axioms: propext, Classical.choice, Quot.sound.

## FV open items: result 46 concrete, result 48 items (2)–(3) (FV/Open48*.lean, top FV/Open48.lean)
- `fvp_meander_dom` (eq:ed-density + eq:ed-meander-comparison, path-level density depending only on the endpoint; proves λ = 2μ), `fvp_result46 : fvt_Stmt46` (concrete 46), `fvp_item2(')` (48 item 2: limits ≪ E, closed-set route, E need not be finite), `fvp_item3` (48 item 3 from hG), `fvt_result48 … (hG) : fvt_Stmt48`, corollaries `fv_thm_finite_path_48`, `fv_thm_finite_cones_48`, `fv_thm_finite_both_48`.
- `fvp_k_graph_unique` (graph-carried measures with equal marginals are equal, non-measurable maps via Lusin–Souslin).
- New premise `FV.Imported.MeanderFdd` (fdd density of the quadrant meander; Shimura 1985 Thm 2 / (3.2), Garbit 2009, Denisov–Wachtel 2015; like MeanderEndpointDensity, implicitly includes the identification of the IsMeanderLaw limit with the cone meander).
- OPEN hypothesis `fvp_k_OpenGraph1` (single-window mark transfer, paper l.4600–4661, 4785–4813). Files FV/Open48G*.lean are an unfinished, uncommitted attempt at it (not imported).
- Axioms: propext, Classical.choice, Quot.sound.

## FV: reduction of the mark-transfer hypothesis (FV/Open48G*.lean, top FV/Open48G.lean)
- `fvp_g_graph1(_of_comp)`: `fvp_k_OpenGraph1` from the smaller component-level Prop `fvp_g_OpenComp` (limits of block path + block mark under ℰ_M^l, with varying windows, are carried by the graph of the continuum mark). Primed corollaries `fvt_result48'`, `fv_thm_finite_path_48'`, `fv_thm_finite_cones_48'`, `fv_thm_finite_both_48'` take hComp instead of hG.
- Proved: Borel measurability of the continuum mark `fvp_g_contMark_meas`, discrete-mark/affine-block identity `fvp_g_flexMark_eq`, piece law and joint mixture bound, component limits ≪ E, uniform thickening bound, closed-set + inner-regularity argument.
- OPEN: `fvp_g_OpenComp` (paper: GMSI Cor 6.8 as reference via `cone_limit_no_burger`, transfer by 47 with 34a/34b, affine-window stability).
- No new premises. Axioms: propext, Classical.choice, Quot.sound.

## 2026-12-20 — FV/OpenComp*: component mark transfer (fvp_g_OpenComp) proved

- `fvz_openComp : fvp_g_OpenComp p hp0 hp1 (fvp_g_xi p)`; corollaries `fvt_result48''`,
  `fv_thm_finite_path_48''`, `fv_thm_finite_cones_48''`, `fv_thm_finite_both_48''` (hComp discharged).
- New premises used in FV (already existing GMS premises): `GMS.Imported.CondSkorokhod`, `CondRecouple`,
  `CondConeRegular`, `CondMaximalRegular` (needed by `GMS.PS.cone_limit_no_burger`). No new FV.Imported premise.
- Deviations from paper route: (i) no excursion comparison / result 47 — direct domination by a reference law
  carried by the graph of the continuum mark; (ii) conditioning on a shorter burger-free suffix ⌊θN⌋ (θ < a₀) so the
  window lies in the two-sided-BM part; regular variation of J controls the change of conditioning event;
  (iii) θ chosen so the marked point is rational (CondMaximalRegular covers rationals only). The hypothesis
  "first marginal ≪ E" in `fvp_g_OpenComp` is unused.
- `#print axioms`: [propext, Classical.choice, Quot.sound] for all five.
- Remaining open hypothesis of Theorem 1.1: `fvf_Core52` (§14–15 core).

## 2026-12-21 — FV/Open52*: §14–15 core (fvf_Core52) proved; FV/Final: Theorems 1.1 and 1.2 with no open hypotheses

- `fvq_core52 : fvf_Core52` and `fvq_thm_finite_path : fvf_StmtThm11` from library premises, result 48 and Prop 13.
  `hgcont` proved (`fvqd_gcont`, marked kernel jointly continuous on ℝ³). Newly used existing premise:
  `GMS.FK2.Imported.ZMarkovHeatKernel` (via `thm_empty_prob`). No new Imported premise; `QuadBridgeKernel` unused.
- Deviations: no weighted meander Q_{α,y} / meander Markov-bridge property — the exterior conditioning also reveals the
  first ⌊(1−t)M⌋ backwards letters, and the continuation converges to BM from (H,C)/√M weighted by the completion
  kernel (`fvqb_CAT`); bridge identity from the simple Markov property of correlated BM (`fvqa_bridge`); eq.
  bulk-barrier-small replaced by translation continuity of the killed-bridge kernel (`fvqa_KDShift`); Fubini choice of
  continuity levels replaced by a robust-margin argument.
- Statement corrections: the CAT interface needs the test functional to depend only on the path on (−∞, t] and a bound
  F_j ≤ N^ν/2 on the prefix (`fvqb_StmtCAT2`); the window centre must avoid lattice points (two flexible intervals can
  touch at the exact middle), so `fvqf_HypReg` uses an irrational centre near the middle.
- `FV/Final.lean`: `fv_theorem_1_1` (Theorem 1.1) and `fv_theorem_1_2` (Theorem 1.2) assuming only `Imported.*`
  premises (result 48 = `fvt_result48''`, Prop 13 = `fvg_hyp13_holds`).
- Full `lake build` OK (19501 jobs). `#print axioms`: [propext, Classical.choice, Quot.sound].
