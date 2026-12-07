# FV_PLAN: formalization plan for `finite_volume_proof_reviewed.tex`

Paper: "Finite-volume inventory paths: a proof and endpoint corrections" (6182 lines, reviewed rev. 1 Nov 2026).
Notation in the paper: GSII = Gwynne-Sun FK II (arXiv 1505.03375, Lean: `GMSFK2/`); GMSI = FK I (1502.00546, Lean: `~/claude lean compilation/gms-cone-times-lean`, `GMSConeTimes/`); GSIII = the original finite-volume paper (NOT used as input); Sheffield = 1108.2241 (Lean: `~/Downloads/sheffield-hamburger-lean-main`); BDS = Berestycki-Da Silva arXiv:2512.05867v3; Doney 1991.
All tex line numbers refer to `source/finite_volume_proof_reviewed.tex`. `sec:` = section labels. "Lean" names for FK II refer to `GMSFK2/*.lean`, for FK I to `GMSConeTimes/*.lean`.

Numbering caveat: the paper's GSII/GMSI statement numbers match the arXiv sources in `source/arxiv` (GSII) and `gms-cone-times-lean/source/arxiv/x` (GMSI) except possibly GSII "Lemma 1.12" (line 3162): in our GSII source, 1.12 is `prop-bm-tip` and the slowly varying psi_0 (`P[I>r]=psi_0(r) r^{-mu}`) is `prop-I-reg-var` = 1.13. Treat the FV citation as meaning `prop-I-reg-var`.

---------------------------------------------------------------------
## 1. Main theorems

Model: p in (0,1/2); iid letters P(h)=P(c)=1/4, P(H)=P(C)=(1-p)/4, P(F)=p/2 (l.100). Reduction R as in Sheffield (l.88-95). phi = match map, Y = flexible orders replaced by typed orders, D = net burger count path of Y, Z^n(t)=n^{-1/2}D(nt) linearly interpolated. E_n = {X(1,2n)=empty}, Q_n = P(.|E_n). Sigma = (1/2)[[1-p,p],[p,1-p]], rho=p/(1-p), omega=arccos(-rho) in (pi/2,pi), mu=pi/(2 omega) in (1/2,1), lambda=pi/omega=2mu.

**Theorem 1.1 (thm:finite-path, l.149).** Under Q_n, Z^n|[0,2] converges in law in the uniform topology on C([0,2],R^2) to the correlated quadrant excursion Z_dot of duration 2, covariance Sigma (Brownian excursion from vertex to vertex in the wedge of angle omega, transported back to the quadrant; defined by densities (eq:bi-excursion-density) l.480-585).

**Theorem 1.2 (thm:finite-cones, l.187).** Fix a countable dense Q in R. There is a coupling of words X^n ~ Q_n and an excursion Z_dot of duration 2, such that a.s. (T = cone times of Z_dot incl. 2; T_n = {(i-1)/n : X_i=F}):
1. Z^n -> Z_dot uniformly.
2. T = exactly the set of limits of t_{n_j} in T_{n_j}, n_j increasing to infinity, with liminf (t_{n_j} - v_{Z^{n_j}}(t_{n_j})) > 0.
3. For every such sequence with limit t: v(t_n)->v_{Z_dot}(t), u(t_n)->u_{Z_dot}(t); if t<2 the continuum direction equals the discrete direction (type of burger at phi(i)) eventually; if t=2 either discrete direction agrees with one of the two terminal directions.
4. For I=(b,c), 0<=b<c<=2, b,c in Q, I != (0,2), a in I cap Q: the maximal cone interval in I containing a exists, is unique; if its right endpoint is t and i_n is the right endpoint of the maximal flexible-order interval in nI containing na (i_n=floor(na) if none) then i_n/n -> t.
5. For a,r in Q cap (0,2): tau^{a,r} := first cone time t>=a with t-v(t)>=r; tau_n^{a,r}:= (smallest i>=na, i<=2n, X_i=F, i-phi(i)>=nr-1)/n (inf of empty = +infinity). Then tau_n^{a,r} -> tau^{a,r} < 2.
Cone-time conventions: weak backward quadrant cone time t (exists s<t with z>=z(t) on [s,t]); v_z(t)=inf of such s; u_z(t)=sup({s<t : inf_[s,t]u<u(t), inf_[s,t]v<v(t)} u {0}); terminal time 2 has both directions, v(2)=u(2)=0. Adjacent hF/cF pairs are degenerate intervals of duration 0.
Obstruction results (sec:printed-endpoints): Prop 15.1 (l.5951) and Cor 15.2 (l.6020), see list. These show printed GSIII Thm 1.11 clause 5 fails at r=2 or a=2 and clause on maximal intervals fails for I=(0,2).

---------------------------------------------------------------------
## 2. Numbered list of labelled results

Format: `#. [label] (type, line) statement. Deps: (a) earlier FV results; (b) GSII; (c) GMSI/Sheffield; (d) external/classical.`
Unlabelled but important material is listed as `U#` in order of position. Section numbers are the tex sections (1 = Introduction ... 16 = endpoint quantifiers).

### Section 2: Brownian bridges and identification of the excursion (l.405-750)
1. [lem:bi-corner] (Lemma, 431) Killed heat kernel in wedge W (angle omega) at the vertex: q_t(x,y)=c_omega t^{-1-lambda} e^{-(|x|^2+|y|^2)/2t} h(x)h(y)(1+O((|x||y|/t)^{min(2,lambda)})) uniformly in angles, h=r^lambda sin(lambda theta), c_omega=2^{1-lambda}/(omega Gamma(lambda+1)). Deps: (a) none; (d) Dirichlet eigenfunction series of the wedge heat kernel with Bessel I_{k lambda}; power series of I_a. IMPORT candidate: the eigenfunction expansion (bi-kernel-series, l.438) as `Imported.WedgeKernelSeries`. Constant c_omega and the algebra checked by hand: OK.
2. [lem:bi-corner-bridge] (Lemma, 480) Fixed-time marginals of killed bridges B^T_{x,y} converge in total variation, as x,y->0, to the excursion density (eq:bi-excursion-density); entrance-law identity int g_s(z) q_t(z,w) dz = g_{s+t}(w). Deps: (a) 1. (c) -; (d) Scheffe, integral int r^{lambda+1}e^{-ar^2}I_lambda(br)dr formula. Also uses the meander of GMSI Thm 5.1 for existence (l.546).
3. [prop:bi-identification] (Prop, 585) A continuous path in closure(W) with zero endpoints, Z(s) in W a.s. for each deterministic s, and conditional law of Z|[s,t] given endpoints = killed bridge for rational s<t, is the excursion of duration T. Deps: (a) 2.
4. [lem:bi-integrated] (Lemma, 629) Integrated bridge criterion: tight Z_n with endpoints->0, interior marginals in D, and E[(f(Z_n|[a,c]) - K_{a,c}f(Z_n(a),Z_n(c))) g(Z_n(a),Z_n(c))]->0 for all rational a<c, bounded continuous f, compactly supported g, then Z_n converges to the excursion. Deps: (a) 3; (d) weak continuity of killed-bridge kernel (l.617-627, sketch), monotone class.
5. [lem:bi-domination] (Lemma, 662) If for each eps there exist M_n^eps <= P_n, mass >= 1-eps, M_n^eps <= C_eps Q_n^eps, Q_n^eps tight, then P_n tight and subsequential limits satisfy P(A)<=eps for Q^eps-null A. Deps: pure measure theory (Prokhorov).
6. [lem:bi-mixtures] (Lemma, 715) Mixtures of a uniformly tight family: absolute continuity w.r.t. fixed R, or full mass on a Borel set G, of all component limits passes to mixture limits. Deps: pure measure theory.
7. [lem:cl-level-avoidance] (Lemma, 757) A.s. a coordinate of correlated BM never has the same value at a local minimum and at a strictly later weak cone time (also on compact interior intervals for locally a.c. laws). Deps: (c)/(d) first-passage bridge representation (sec 4.2, l.1298-1340: Bessel-3 bridge), Blumenthal 0-1, immediate oscillation. Note: this is exactly the non-touching hypothesis H4 that FK I's `uZ_tendsto_left/right` (gms-cone-times-lean `ConeTime.lean`) needs added to GMSI Lemma 6.6.
8. [cor:bi-cone-strict] (Cor, 838) Every nondegenerate weak cone interval [s,t] has B_i(u)>B_i(t) for s<u<t. Deps: (a) 7.
9. [lem:bi-cone-nonreturn] (Lemma, 859) A.s. there are no s<t with B(s)=B(t), B>=B(t) on [s,t]; so every Brownian cone interval has exactly one direction. Deps: (a) 1 (via bound int_{[0,4a]^2} q_r(2a1,y)dy <= C a^{2+2 lambda}, uses lambda=2mu>1); (d) reflection bound, union bound over grid.
10. [lem:blc-records] (Lemma, 945) A.s. arbitrarily small t>0 with B_i(s)>B_i(t) for s<t and B_i(t)<0 (simultaneous strict records at both coordinates); also stopping-time version and reversed version. Deps: (a) 8 (strictness); (c) GMSI Prop 1.9 (`late_F`) and Thm 1.8 (`thm_cone_limit`) via a discrete argument at l.950-980; (d) time reversal, 0-1.

### Section 3: Cone intervals of almost full duration (l.984-1194)
11. [lem:blc-h-transform] (Lemma, 1004) Existence of the process Y conditioned to stay in quadrant forever (Doob transform with harmonic function frak h of degree lambda): Markov, continuous, scale invariant, trivial germ sigma field. Deps: (a) 1; (c) GMSI Thm 5.1 (meander) for existence; (d) Doob h-transform, entrance law.
12. [lem:blc-entrance-cones] (Lemma, 1088) A.s. for every T>0 times a_j->0 with Y(s)>=Y(a_j) on [a_j,T]. Deps: (a) 10, 11; (d) scaling + zero-one law.
13. [prop:blc-near-full] (Prop, 1145) For the excursion of duration 1, a.s. for every eps there are a<eps, b>1-eps with [a,b] a strict forward cone interval (Z(b)-Z(a) in boundary of D minus 0, interior strictly positive); similarly backward. Deps: (a) 12, 8, 9; (b) GSII Prop 2.2 (`JH_local`) is cited at l.~1180 (Doney); (d) absolute continuity of the excursion w.r.t. Y, time reversal.

### Section 4: Local limit theorem with the entire record path (l.1195-1515)
U1. (l.1195-1297) Setup: iid record segments (T_i,Y_i); (J_m^H,L_m^H)=sum; J_m^H = first hitting of m by D^H; max-cheeseburger identity (eq:renewal-C-max): N_{C-burger}(X(-J_m^H,-1)) = max_{j<=J} D^C(j); density g_0(s,v)=c_0 s^{-2}exp(-c_1/s-c_2(v-rho)^2/s); LLT (eq:renewal-LLT): sup_{k>=1,l, k-l=m mod 2}|m^3 P[J=k,L=l] - g(k/m^2,l/m)|->0 with g=2g_0. Deps: (b) GSII Prop 2.2 `JH_local` (parity corrected, Even(k+l+m), factor 2: COMPATIBLE: FV states the parity lattice and covolume 2 explicitly, l.1279-1289); GSII `JH_law` (Lemma 2.1); (c) Sheffield invariance principle (T1); (d) Doney LLT (already `Imported.DoneyLLT`).
14. [prop:renewal-bridge] (Prop, 1354) Conditional on (J_m^H,L_m^H)=(k_m,l_m) (parity k-l=m mod 2, k/m^2->s, l/m->v), the rescaled marked path P_m converges weakly to Q_{s,v} (Bessel-3 bridge U=1-|B^(3)|, V=rho U+W), uniformly on compacts of (s,v). Deps: (a) U1; (c) Sheffield; (d) Bessel bridge/first passage bridge (l.1298-1352, derived from killed heat kernel).
15. [cor:renewal-cutoff-LLT] (Cor, 1480) m^3 P[J=k,L=l,N_{C-burger}<=a] - g_{a/m}(k/m^2,l/m)->0 uniformly, g_b(s,v)=g(s,v) Q_{s,v}[max V<=b]. Deps: (a) 14, U1; no-atom property of max V (l.1437-1470).

### Section 5: Short regularity argument from the reduced walks (l.1518-1827; unlabelled results)
U2. (eq:rw-race, eq:rw-gap, l.1522-1540) P[J_h^H<J_c^C] ~ min(1,c/h); for each eps exists delta,h_0: P[O_h>=delta h | J_h^H<J_c^C]>=1-eps. Atom representation of two independent downward skip-free walks S^H, S^C with step law (eq:rw-step) interleaved by fair coins (l.1546-1636), clock N_h=G_1+...+G_h, reflection identities (eq:rw-reflection),(eq:rw-survival). Deps: (d) **BDS** (Berestycki-Da Silva 2026 preprint): P[T=m]~a m^{-1-beta}, P[T>m]~(m+1)^{-beta}, beta=1/(2mu) (l.1600-1620). This is a NEW external input not in the Lean projects: make it `Imported.ReducedWalkTail`. Identification of BDS parameter theta=arccos(rho)/pi is plausible (loop weight 2rho = sqrt q) but unchecked. Also (c) Sheffield E Xi=1 (Lemma 3.1), (d) Harris/FKG for product measures (subsection l.1739), Chernoff.
 Sub-parts: random clock estimates l.1636-1739; Harris order gap l.1739-1814; "Brownian gap positive" l.1814 (uses Sheffield invariance principle l.1779).

### Section 6: Outer boundary estimates (l.1828-2650)
16. [lem:outer-depth] (Lemma, 1965) GW tree height P[H>=h]<=C/(h+1) (critical nondegenerate; true without variance assumption: from 1-f(1-q)>=q-q^2 c) and P[max_v B(v)>x]<=C/(x+1). Deps: (d) classical; (b) GSII Lemma 2.1 (stable tail m^{-1/2} of J_1, `JH_law`/`JHTails`) used l.2007.
17. [lem:outer-raw-overshoot] (Lemma, 2013) T_N/N tight (renewal overshoot, tail m^{-1/2}). Deps: (b) GSII Lemma 2.1.
18. [prop:outer-one-anchor] (Prop, 2039) N^{-1/2} max over first K_N complete trees of B(v) tight, uniformly for left endpoints at distance <=N from the anchor t, may depend on the whole word. Deps: (a) 16,17; (c) GMSI Cor 6.3 (`K_reg_var`) only for finiteness; Sheffield Lemma 3.1 (E Xi=1); setup l.1917-1964 (decorated forest, B(v)<=L(v)+|v|).
19. [lem:fp-tails] (Lemma, 2229) Forward blocks: P[B_i>x]<=C x^{-gamma}, P[C_i>x]>=c x^{-gamma}. Deps: (a) 16; (c) GMSI Lemmas 2.7-2.8 (outer-boundary formula: B=1+#U+sum(Xi+1-k), eq:outer-positive-sum l.1871); iid forward blocks l.2105-2228 (finiteness by GMSI Cor 6.3).
20. [prop:fp-right-upper] (Prop, 2404) sup over root-surrounding loops with envelope end <=N of right-hand boundary contributions /sqrt N tight. Deps: (a) 19 (+ unlabelled block-count argument l.2260-2400, simple random walk bounds on number of completed blocks).
21. [prop:outer-full-upper] (Prop, 2417) In the infinite iid word, sup over loops surrounding the root with envelope in [-N,N] of Len(partial M^infty(l)) / sqrt N tight; same for any deterministic root shift. Deps: (a) 18, 20, 8, 9 (cone regularity used l.2430-2443); (c) GMSI Sec 2 geometry (Lemma 2.7). NOTE: reading of "surrounding" (see Issue 6).
22. [lem:outer-forward-exits] (Lemma, 2458) A.s. at the right endpoint t of every maximal forward cone interval, both coordinates of W go below W(t) arbitrarily soon after t. Deps: (c) GMSI (cone-time structure); (d) strong Markov, oscillation.
23. [lem:outer-positive-arc] (Lemma, 2509) A.s. every loop envelope [a,b] in the countable family of GMSI Thm 1.13 contains an outward maximal proper cone interval [v,i] with V(v)-min_{[a,v]}V>0 (hamburger parent). Deps: (a) 22, 10; (c) GMSI Thm 1.13 (`thm_loop_limit`), Lemma 2.11.
24. [prop:outer-liminf] (Prop, 2601) For each fixed limiting loop (coupled as in GMSI), liminf n^{-1/2} Len(partial M_n^infty)>0 a.s., simultaneously for countably many loop families. Deps: (a) 23; (c) GMSI Thm 1.13, Lemma 2.13 (`prop-all-bubble-conv` family), 2.11.

### Section 7: Regularizing a shielding time (l.2651-2943)
(setup: shielding witness pi, F_m(x) events, l.2651-2672)
25. [lem:shield-monotone] (Lemma, 2672) F_m(x) subset F_m(x') for x,x' same suffix from first flexible order, same h_f, c_f(x')>=c_f(x). Deps: none (deterministic word combinatorics).
26. [lem:shield-tilt] (Lemma, 2705) Conditional law of L_m given F_{m'}(x) is stochastically dominated by its law given J_m^H<J_{c_f(x)+1}^C. Deps: (a) 25; (c) FKG/Harris (l.2711-2740).
U3. (l.2745-2803) Deterministic recognition property of the (non-stopping) shielding time pi.
27. [prop:shield-regularize] (Prop, 2805) Regularized time tilde pi >= pi with (1) no flexible orders in R(X(-tilde pi,-pi-1)), (2) bounded decrease of order counts, (3) continuation is fresh word conditioned on F_{o(x)}(x), (4) P[c_f(X(-tilde pi,-1))<=zeta L | history]<=C zeta^M uniformly in zeta>=1/L. Deps: (a) 26, U2 (race/gap estimates, BDS tail), U3.
28. [cor:shield-RN] (Cor, 2903) Conditional law of unread word through J has density <= C max{1,o(x)/(c_f(x)+1)} w.r.t. an iid continuation of suffix x. Deps: (a) 27 (indirectly).
29. [cor:shield-inverse] (Cor, 2924) E[(L/(c_f(X(-tilde pi,-1))+1))^s | history]<=C_s. Deps: (a) 27.

### Section 8: Bulk completion upper bound (l.2944-3139)
Parameters: 1-mu<nu<1/2, 2 nu<xi<xibar<1, L=n^{xi/2}. E_n^l: first unmatched backwards burger at J=n, hamburger, exactly l cheeseburger orders left, shielding witness pi<J (threshold ceil(eps_1 L), earliest ceil(n-eps_1^{-1}L^2)).
30. [prop:completion-upper] (Prop, 2987) Uniformly in l in [eps_0 L,eps_0^{-1} L] and backwards stopping time N with histories x (no burgers, h(x)^c(x)>=n^{xibar/2}, N_F(R(x))<=n^nu, N<n-eps_1^{-1}L^2): P[E_n^l | x]<=C psi_0(m^2)psi_2(L^2) m^{-2-2mu} L^{2mu-1}, m=h^c. Deps: (a) 29; (b) GSII Prop 4.4 item 1 (`corner_local_upper`), GSII Lemma 2.8 eq (2.13) (`JH_long_exact_sup`), psi_0,psi_2 (`I_reg_var_repr`, `P_interval_reg_var`); (c) GMSI Cor 6.2 (`few_F_optimal`), Lemma 3.7 (`few_F`), Sheffield Thm 2.5, Lemmas 3.12-3.13.

### Section 9: Completion estimates near the terminal time (l.3140-3804)
Inputs restated l.3173-3225 (Prop 4.4, Lemmas 2.7-2.8, 2.10, Sheffield). Lambda_n(r)=psi_0(r^2)psi_2(L^2) r^{-2-2mu}L^{2mu-1}.
31. [prop:lc-lower] (Prop, 3240) For m=floor((1-delta)n), history x with no burgers, h,c in [C^{-1}sqrt(delta n),C sqrt(delta n)], f(x)<=C n^nu: P[E_n^l | x]>=c_C Lambda_n(sqrt(delta n)), c_C independent of delta, n large. Deps: (a) 30 (and its regularized machinery); (b) GSII Prop 4.4 item 2 (`corner_local_lower`), Lemma 2.10 (`JH_corner_lower`, parity Even(k+l+m): compatible, FV line 3198/6109 says "admissible parity lattice"); GSII Lemmas 2.7-2.8; (c) GMSI Cor 6.2.
32. [prop:lc-time-max] (Prop, 3358) For Delta=n-N>=n^rho, rho in (xi,1): P[E_n^l | x]<=C_rho Lambda_n(sqrt Delta) uniformly over histories. Deps: (a) 30 (similar machinery).
33. [lem:lc-fast] (Lemma, 3416) If M=h^c>=sqrt Delta then P[E_n^l|x]<=C Lambda_n(sqrt Delta)e^{-cM^2/Delta}+O(n^{-A}). Deps: (a) 32; (b) GSII Lemma 2.8 (`JH_long_exact`).
34. [prop:lc-endpoint-box] (Prop, 3503) For each q exists C (indep. of delta) with P[B_n^delta(C) | E_n^l]>=1-q and conditional law of X_{-m}...X_{-1} given E_n^l cap B_n^delta(C) mutually a.c. w.r.t. law given B_n^delta(C) with density bounds depending only on C. Deps: (a) 31, 33; (c) GMSI Prop 6.1 (`J_reg_var`), Thm 5.1 (`no_burger_conv`).
35. [lem:lc-compact-buffer] (Lemma, 3619) High conditional probability of H_n(B) (regularized history in a compact box), on which completion probability <= C_B L^{-3}. Deps: (a) 31, 29; (b) GSII Prop 4.4 item 1.
36. [prop:lc-final-diameter] (Prop, 3702) max_{m<=j<=n}|X(-j,-m-1)|<=A sqrt(delta n) with prob >=1-q given x and E_n^l. Deps: (a) 31, 35; (b) **GSII Prop 4.4 item 3 (regularity, sup over j<=J_{n,k,r}^{h,c})** -- NOT in Lean (see section 4 and issue 1).
37. [prop:lc-conditioned-tightness] (Prop, 3778) Backwards paths conditional on E_n^l are tight uniformly over eps_0 n^{xi/2}<=l<=eps_0^{-1}n^{xi/2} (parity lattice). Deps: (a) 34, 36.

### Section 10: A large word with a shielded endpoint (l.3805-4381)
Defines iota_n(a): the largest F-time i in [1,2n] with hamburger-type interval, length >=2n-r_n (r_n=floor(n^xi)), reduced length l(i) in [a sqrt r_n,a^{-1}sqrt r_n], first later strictly containing F-interval of cheeseburger type.
38. [prop:large-block] (Prop, 3846) For every q there are a,eps,n_0: with Q_n-probability >=1-q, iota_n(a)>0 and X_{a_0}...X_{i-1} satisfies E_m^l(eps) with a' m^{xi/2}<=l<=(a')^{-1}m^{xi/2}, omitted word <=r_n symbols. Deps: (a) 39,40,41,42,43 (proof of this statement is the rest of the section). (c) GMSI Def 1.12, Lemmas 2.1,2.4,2.6,2.7,2.9 (map/loop dictionary).
U4. (l.3867-4000) Geometric dictionary: quadrangulation edge exploration lambda, hulls, F-intervals as loops (GMSI Lemmas 2.1, 2.4, 2.6, 2.7, 2.9). Needs the map-level layer of gms-cone-times-lean (`MapDefs`, `MapSurr`, `MapLen`, `MapArea`, `MapComp*`, `LoopWord`).
39. [lem:lb-local] (Lemma, 4020) A_i(I;a,b) (existence of two small surrounding loops in an iid block I of length r) is measurable w.r.t. symbols in I and #{i in I: A_i}>=(1-eta)r with prob >=1-eta. Deps: (a) 24 (outer-liminf), 21 (outer-full-upper); (c) GMSI Thm 1.13, Lemmas 2.7, 2.10-2.14.
40. [lem:lb-amplification] (Lemma, 4138) #S_n>=(1-q)2n with prob >=1-exp(-c n^{1-xi}); under Q_n with superpolynomially small error. Deps: (a) 39; (b) GSII Thm 1.9 (`thm_empty_prob`) only as polynomial lower bound for P[E_n]; Hoeffding.
41. [lem:lb-uniform-root] (Lemma, 4171) Rerooting at a uniform quadrangulation edge preserves Q_n. Deps: (a) 40 (context), U4; (c) Sheffield bijection.
42. [lem:lb-reroot-identification] (Lemma, 4255) After rerooting at good e, innermost qualifying loop L (small hull H) and adjacent outer loop L^+ give complementary components U_0,U_1 with areas in [2n-r_n,2n-1], boundary lengths a sqrt r_n<=|dU_0|-1<=a^{-1} sqrt r_n, |dU_1|-1>=b sqrt r_n; F-times i_0 (hamburger), i_1 (cheeseburger), i_0=iota_n(a), i_1 largest cheeseburger-type F-time inside I(i_0) of duration >=|U_0|/2. Deps: (c) GMSI Lemma 2.6; U4.
43. [lem:lb-witness] (Lemma, 4317) Purely word-based witness: X_{a_0}...X_{i_0-1} satisfies E_m^l(eps), eps depending on b,xi. Deps: (a) 42, 38, 40.

### Section 11: Resampling the interior of a flexible-order interval (l.4382-4478)
44. [lem:er-exterior] (Lemma, 4406) Replacing the interior v of an F-interval by any word of the same length with the same reduction type (hat E_m^l) keeps the reduction of the full word and the matching data of all flexible orders outside (a,b). Deps: none (deterministic word combinatorics).
45. [lem:er-selected] (Lemma, 4440) Exact conditional law of the interior of the selected (largest-index) F-interval is the iid law conditioned on hat E_{b-a}^l (and extra interior event A). Deps: (a) 44.

### Section 12: Comparison with the entire Brownian excursion (l.4479-4661)
46. [prop:ed-full-ac] (Prop, 4524) Subsequential limits of rescaled backwards paths under E_N^l are a.c. w.r.t. the duration-one excursion law E, with M<=P, mass>=1-q, M<=C_q E uniformly in boundary lengths. Deps: (a) 34, 37; (c) GMSI Cor 6.8; (d) corner kernel (lem 1 / 2), cone meander (GMSI Thm 5.1).
47. [lem:ed-mark-transfer] (Lemma, 4570) Transfer of marks under domination: if (A_n,B_n)=>(A,F(A)) under P_n, A_n tight under Q_n, and sub-measures of mass >=1-eps dominated by Q_n and C_eps P_n, then Q_n-joint limits are supported on graph of F. Deps: (a) 5, 34; (c) GMSI Cor 6.8; measure theory.

### Section 13: Transferring compactness and local marks to the empty-word law (l.4662-4823)
48. [prop:fv-transfer] (Prop, 4675) Laws of W_n (normalized positive backwards path) under Q_n are tight on C([0,1],R^2), every subsequential limit P << E; maximal flexible-order interval endpoints and directions in compact subintervals converge jointly to those of maximal forward cone intervals of a P-path. Deps: (a) 38, 45, 37, 46, 6, 5, 47; (b) GSII Thm 1.9 (poly bound); (c) Sheffield reduced-word concentration; error (eq:fv-end-errors) l.4745.
U5. [rem:fv-local-transfer] (Remark, 4808) Transfer of other local word observables.

### Section 14: Continuous completion weight and bulk resampling (l.4824-5252)
U6. (l.4824-4868) Definitions of event A_N^l (G_N, bulk-terminal-shield conditions), barrier alpha.
49. [lem:bulk-shield] (Lemma, 4869) Shielding identity: P[A_N^l | word through rho]=P[J_o^H=N-rho, L_o^H=c-l, N_{C-burger}<=B] for an independent iid word (o=H_rho+F_rho+1, c=C_rho); zero if rho=N. Deps: (a) 15 (context, this is where the cutoff LLT is used); deterministic word identity.
U7. (l.4964-5028) Uniform continuation from an arbitrary prefix; flexible-order count bound (eq:bulk-fresh-F) from GMSI Cor 6.2 + Lemma 3.7; Sheffield invariance; convergence of exit functionals.
50. [lem:bulk-weight] (Lemma, 5056) For small alpha, uniformly over histories in G_N and admissible l: P[A_N^l|x]=N^{-3/2} W_{alpha,l/sqrt N}(H_m/sqrt N,C_m/sqrt N)(1+o(1)), W continuous completion weight. Deps: (a) 49, 15; (c) GMSI Thm 5.1, Cor 6.2, Lemma 3.7; Sheffield invariance principle.
U8. (l.5127-5175) Integrated resampling identity, barrier-killed bridge (eq:bulk-barrier-small).
51. [lem:bulk-cone-continuity] (Lemma, 5182) Continuity at a strict cone endpoint: for z in C([0,1]) with z(0)=0,z(1)=(0,y),y>0, interior strictly positive, s_q,r_q->0,1, v(s_q)->0, v(r_q)->y, drawdown after r_q->0; passage functionals continuous except for countably many q. Deps: (a) 13 (usage), deterministic analysis.

### Section 15: Identification of the empty-word limit (l.5253-5461)
52. [Proof of thm:finite-path] (l.5262-5456) Deps: (a) 48, 4, 13, 45, 44, 50, 51, 5, 49. Gives Theorem 1.1 via integrated bridge criterion applied to a long cone interval chosen by Prop 13 + absolute continuity (48). Uses GSII Thm 1.9 (poly lower bound) and GMSI Thm 1.8, Lemma 6.6 (local Brownian facts).

### Section 16: Convergence of the flexible-order times (l.5462-5935)
53. [lem:cl-parameter-continuity] (Lemma, 5504) For deterministic a,r in (0,T): max{a,r}<tau^{a,r}(e)<T a.s. and a_j->a, r_j->r gives tau^{a_j,r_j}->tau^{a,r} a.s., simultaneously on countable collections. Deps: (a) 13, 10, 46.
54. [lem:cl-small-marks] (Lemma, 5606) Under E_N^{l_N}, joint laws of hat Z_N and countably many local first-time marks sigma^{a,r,b} are tight; limits are (Z,(sigma(Z))) with Law(Z) << E. Deps: (a) 34, 53, 47; (c) GMSI Cor 6.8.
55. [prop:cl-first-times] (Prop, 5687) For countably many (a,r) in (0,2)^2, (Z^n, (tau_n^{a,r})) converges jointly to (excursion, tau^{a,r}); limit < 2. Deps: (a) U5, 48, 54, 6, 52, 53, 7, 10; (c) GMSI Lemma 6.6 (`vZ_tendsto`, `uZ_tendsto_*`, with extra hypothesis H4 = Lemma 7 here); GSIII Lemma 6.17 only for comparison.
56. [Proof of thm:finite-cones] (l.5766-5935) Deps: (a) 55, 52, 7, 8, 9, 10; (c) GMSI Lemma 6.6; deterministic stability of v, u under uniform convergence plus 'no local extrema at cone levels' (Lemma 7).

### Section 17: Endpoint quantifiers (l.5936-6070)
57. [prop:cl-terminal-obstruction] (Prop, 5951) Q_n[X_{2n}=F]=2p/(1+p); with +infinity for absent candidate, Q_n[tau_n^{1,2}=2]=(p/4)u_{n-1}/u_n <= 2p/(1+p) < 1, so the uncapped first-time claim fails at a=1,r=2. Deps: (a) 13 (continuum counterpart), thm:finite-cones; exact computation (checked by hand: P(F)=2p/(1+p), P(tau=2)=(p/4)u_{n-1}/u_n correct); u_n=P(E_n). Elementary and independent of all other chunks (needs only exact word counting).
58. [cor:cl-capped-endpoints] (Cor, 6020) Capped first times 2^tau_n^{a,r} converge; maximal discrete interval containing na eventually exists and (j_n/n,i_n/n)->(0,2). Deps: (a) 56 (Thm 1.2 coupling), 15 (? l.6040 uses cutoff LLT only in citing), 13; (b) GSII Lemma 2.10 (`JH_corner_lower`, l.6109 comment in change log).

Section 18 (changelog l.6071-6135): no results.

---------------------------------------------------------------------
## 3. FK II / FK I dependency table and compatibility of corrected statements

FK II (GSII) results used by FV (all as black-box inputs; FV's "Independent inputs" list, l.348-375):
| GSII | label | Lean | status/correction | compatible with FV use? |
|---|---|---|---|---|
| Thm 1.9 | thm-empty-prob | `thm_empty_prob` (EmptyProb.lean): forall eps exists N forall n>=N, n^{-1-2mu-eps}<=P(X(1,2n)=empty)<=n^{-1-2mu+eps} | proved (internally the lemma `prop-reduced-empty-event-prob` was false as printed; theorem unaffected) | yes; FV uses only polynomial bounds (l.4161, 4754, 5119, 5382) |
| Prop 2.2 | prop-J^H-local | `JH_local` (JHLocal.lean) | PARITY CORRECTED: P=0 off the coset J+L+m even; correct form m^3 P - 2 gJL(k/m^2,l/m)1_{even} -> 0 | yes; FV (eq:renewal-LLT l.1279-1289) states the lattice k-l=m mod 2 and g=2g_0 (covolume 2) |
| Lemma 2.1 | prop-J^H-law | `JH_law` (JHLaw.lean), tails `JHTails`, `Marginals`, `GForm` | SIGN: limit is (tau,-V(-tau)) (paper had V(-tau)); constants explicit | yes: FV uses its own forward convention D(j) (positive backwards path) and only the m^{-1/2} tail of J_1 (l.2007) |
| Lemma 1.12/1.13 | prop-I-reg-var | `I_reg_var_repr` (Intro.lean), from FK I `I_reg_var` (RVMain/AppRVMain) | ok | yes (psi_0) |
| Lemma 4.1 | prop-P-interval-reg-var | `P_interval_reg_var` (IntervalRegVar.lean) | ok | yes (psi_2) |
| Lemmas 2.7, 2.8 | prop-J^H-sup, prop-J^H-long-exact | `JH_sup_big`/`JH_sup_small` (JHSup), `JH_long_exact` (JHLong), `JH_long_exact_sup` (LongSup) | constants a_0,a_1 depend on p (not universal) | yes; FV only uses generic c,C depending on p |
| Lemma 2.10 | prop-J^H-corner-lower | `JH_corner_lower` (CornerLower.lean) | parity Even(k+l+m) ADDED (necessary) | yes; FV l.3196-3206 and l.6109 restrict to admissible lattice t=m+r mod 2 |
| Prop 4.4 item 1 (upper) | prop-corner-local | `corner_local_upper` (CornerLocal.lean) | holds as printed; hypothesis "h,c>=n^{xi/2}" dropped (xi undefined in GSII); `r<=C(h^c)` not needed | yes (FV: r<=C_0 (h^c), k~r^2; l.2970-2985, 3173-3185) |
| Prop 4.4 item 2 (lower, tilde E) | prop-corner-local | `corner_local_lower` | proof gap repaired (stopping time P* replaced); statement as printed | yes |
| Prop 4.4 item 3 (regularity, P[sup_{j<=J}|X(-j,-1)|<=A n^{1/2} | E_{n,k,r}^{h,c}]>=1-q) | prop-corner-local item 3 / prop-interval-local item 3 | **NOT FORMALIZED** (blocked on `thm-local-conv`, GSII Thm 1.7 = conditional law of Z^n given E_n^{h,c}, §3.5 of GSII) | FV uses it at prop:lc-final-diameter (l.3724) and the statement at l.3187 |
| Thm 1.7 | thm-local-conv | not formalized (components `no_order_reg`, `no_order_cont`, `no_order_abs_cont`, `last_conv`, `bm_uniform`, `bm_uniform_restrict` exist) | -- | only indirectly via Prop 4.4 item 3 |
Also: GSII `interval_local` item 1 was false as printed (h=c=r=n,k=n/2); fixed in Lean by hypothesis (2r<=h^c or (h^c)^2<=Cn). FV does not use interval-local directly; since corner item 1 in Lean has no extra hypothesis, FV's use (r~L<<h^c) is fine either way.
Other GSII corrections (not used by FV): `prop-bm-last-hit` constant 1/(2pi) not 1/pi; `prop-I^H-law` constant inverted (b_0 ((1-p)/4)^2); `prop-no-tube` needs prefactor C_0; `KQPos` false for large delta C (replaced by KQPos'); `prop-reduced-empty-event-prob` xi^k -> xi^k/2.
Lean imports GSII proofs rely on (relevant if FV chunks reuse): `Imported.DoneyLLT`, `SheffieldCoupling`, `LevelCross`, `HitJointLaw`, `BMSupport`, `MeanderUniform`, `MeanderLimit`, `MinCDFCont`, `Shimura43`, `Shimura2`, `UniformConvergenceSV`, `CorrBMExists`, `MeanderQuadSM`, `QuadBridgeKernel`, `ReflectionMarkov`, `BMTip`.

FK I (GMSI) results used (Lean, `gms-cone-times-lean`):
| GMSI | label | Lean |
|---|---|---|
| Thm 1.8 | thm-cone-limit | `thm_cone_limit` (ConeLimit.lean), `thm_cone_limit_forward` (AppConeFwd) |
| Prop 1.9 | prop-late-F | `late_F` (LateF.lean) |
| Thm 1.13 | thm-loop-limit | `thm_loop_limit`, `thm_loop_limit'` (MapThm.lean), uses `Imported.ConeRegular`,`MaximalRegular`; "surround" := 0 in M^in(l) (interior), area ties by greatest Q-edge, Sigma^in = opposite direction (GMSI sec 1.3 says "same direction": paper typo) |
| Thm 5.1 | thm-no-burger-conv | `no_burger_conv` (NBThm.lean), `no_burger_conv_cont` (RVBasic) |
| Prop 6.1 | prop-J-reg-var | `J_reg_var` (RVMain.lean) |
| Lemma 3.7 | prop-few-F | `few_F` (FewF.lean), `few_F_cond` (FewFCond) |
| Cor 6.2 / 6.3 | prop-few-F-optimal / prop-K-reg-var | `few_F_optimal` (FewFOpt), `K_reg_var` (KRegVar) |
| Cor 6.8 | prop-cone-limit-no-burger | `cone_limit_no_burger` (CondConeLimit.lean) |
| Lemma 6.6 | prop-cone-conv | `vZ_tendsto`, `uZ_tendsto_left/right` (ConeTime.lean); PAPER GAP: u_Z convergence needs extra hypothesis H4 (no touching without crossing); FV Lemma 7 (cl-level-avoidance, l.757) supplies H4 a.s. for the excursion |
| Lemmas 2.1-2.14 | map dictionary | Layer A/B of sec 2: `LoopWord`, `LoopDefs`, `LoopInner`, `LoopShift`, `LoopBubble`, `Map*`; Lemma `prop-cond-law-conv` (5.10) is FALSE as stated (`CondLawCounterexample.lean`) -- FV does not cite it |
Sheffield (Lean `sheffield-hamburger-lean-main`): bijection (Maps.lean, MapsInvariance), invariance principle T1 (`brownianlimit`, FinalT1 / GlobalT1), Lemma 3.1 (E Xi = 1 = chi/... via `chi_eq_two_iff`), concentration Lemmas 3.12-3.13 (check `L12` in PaperErrors: Sheffield L12 had a wrong constant: `not_L12Literal`; FV l.3210 cites Lemmas 3.12-3.13 for reduced-word concentration, so use the corrected `e^{-C_2 a}` form).

New external (not in any Lean project): BDS tail (Issue 4), Doney (already imported), classical wedge heat kernel expansion, Doob h-transform, Blumenthal 0-1, reflection principle, Harris/FKG, Hoeffding, Skorokhod/Prokhorov/Scheffe, Lukasiewicz/GW height tail (provable).

---------------------------------------------------------------------
## 4. Mathematical issues noticed

1. **GSII Prop 4.4 item 3 is an unformalized input.** FV prop:lc-final-diameter (l.3724-3740) and the list at l.3178-3190 rely on the "regularity assertion" (item 3: conditional tightness of the max reduced length before the window witness, at scale n^{1/2}). In our Lean this is "BLOCKED on thm-local-conv" (PROGRESS_LOG l.417-419). Either formalize GSII Thm 1.7 + interval item 3 + corner item 3, or import `Imported.CornerRegularity`. Also note FV applies it with window n'=Delta+r^2, k'=r^2+kappa L^2 and (h',c') shifted by ceil(C n^nu) (l.3697): hypotheses (k~r^2, r<=C(h^c), h,c in [C^{-1}sqrt n',C sqrt n']) hold.
2. **Check of GSII statement vs FV usage in prop:completion-upper (l.2970-2985):** FV says the Prop 4.4 upper bound is "independent of the location of the time window". In GSII the window is [n-k,n] with free n>=k and the bound has no n-dependence, so this is correct for `corner_local_upper` (stated for all n>=k).
3. **Constants/lattice in Prop 14/LLT (l.1279-1289).** FV derives the covolume-2 lattice from the one-record outcomes (1,0),(2,1),(2,-1) (checked: words h, ch, Ch), differences (1,1),(1,-1) generate the index-2 lattice. FV also says J_m^H - L_m^H = m mod 2, same as GSII corrected parity J+L+m even. OK.
4. **BDS dependence (l.1600-1625; abstract/outline "Berestycki-Da Silva").** The tail P[T>m] ~ (m+1)^{-beta}, beta=1/(2mu), of the first hitting of -1 by the reduced walk is cited to a 2026 preprint (arXiv:2512.05867v3, Cor 1.2, Props 3.5-3.6) via partition-function identities P[T=m]=C(2x_c)^m F_{m-1}, F_l ~ C' gamma_+^l l^{-2+theta}, theta=1-beta. Not verifiable here; import as premise. The identification "loop weight 2p/(1-p) = sqrt q, theta = arccos(rho)/pi" is consistent with O(n) loop-model parametrization n=2cos(pi theta). It is only used to build the shield regularization (Props 27-29).
5. **Q must contain 0 and 2** (Thm 1.2 clause 4, l.209-215): clause 4 takes b,c in Q with 0<=b<c<=2, so b=0 or c=2 are only available if 0,2 in Q; same for I=(0,c) etc. Fix: assume 0,2 in Q or replace by Q cup {0,2}. Cosmetic but must be reflected in the Lean statement.
6. **"Surround" convention (l.1849-1862, 2417):** FV says a loop surrounds the root if "its complementary connected component contains the root edge". Our FK I formalization found that Lemma 2.7 (outer perimeter, `prop-discrete-outer`) fails if "surround" is read via M^infty (finite components of both primal/dual type); the correct reading is 0 in M^in(l) (counterexample word H C H c F F, gms-cone-times-lean PROGRESS_LOG l.1022). FV needs the interior reading; Prop 21 (outer-full-upper) and Lemmas 39,42 should be formalized with the `M^in` convention of `thm_loop_limit`.
7. **xi range inconsistent (l.3808 vs 2946, 3143):** sec 10 says "Fix xi in (0,1)", but E_m^l(eps) requires 1-mu<nu<1/2 and 2 nu<xi<1, i.e. xi in (2(1-mu),1); Prop 38 and Lemma 43 must carry this restriction (and xibar in (xi,1) in Sec 8).
8. **Cap convention mismatch (l.5495 vs l.187):** the definition of tau_n^{a,r} in Sec 16 is capped (T ^ n^{-1} inf ...) while Thm 1.2(5) uses the uncapped one (inf empty = +infinity). Prop 55 is stated for the capped version and then argued to coincide a.s. for large n since tau<2. Make the Lean statement of Prop 55 use the uncapped definition, with the cap handled in the proof.
9. **Prop 57 is a correct, elementary exact computation**; sanity-checked: P(X_{2n}=F|E_n)=2p/(1+p) (P(E_n,X_{2n}=F)=p b, P(E_n)=b(1+p)/2 with b=P(R(X_1..X_{2n-1})=h)), tau_n^{1,2}=2 iff X_1 is a burger, X_2..X_{2n-1} empty, X_{2n}=F with prob (p/4)u_{n-1}. Also remarks that the discrete threshold is i-phi(i)>=nr-1 not >=nr.
10. **GMSI Lemma 6.6 gap** (FK I Lean log): the u_Z convergence step needs H4; FV's argument "we give the stability argument in the form of Lemma 6.6 including the step concerning u" (l.5794) relies on Lemma 7 for the excursion; confirm in Lean that H4 is derived for a.e. path of the excursion from Lemma 7 + local absolute continuity (excursion interior is locally a.c. w.r.t. BM; proved in FV l.838, transfers at l.760 "any path law locally a.c. w.r.t. BM").
11. **Lemma 1/2 (wedge heat kernel)**: statement and constants verified by hand (normalization of g_s: integral of T^{1+lambda} g_{T/2}^2/c_omega = 1). The uniformity claim "error uniform in angular coordinates" uses |sin(k u)|<=k sin u with u=lambda theta in (0,pi): valid. Needs omega<pi (lambda>1); p in (0,1/2) gives omega in (pi/2,pi), good.
12. **Lemma 16 height tail (l.1965):** valid for all critical nondegenerate offspring laws (no variance needed) by 1-f(1-q)>=q-cq^2 with inf over (0,1] of (f(1-q)-(1-q))/q^2>0. FV's proof should be checked to not assume finite variance (offspring d=zeta+1 includes Xi with infinite variance). I did not read the proof body.
13. **Imprecision in statement of Prop 34 (l.3503)**: "for all sufficiently large n depending on delta" but C independent of delta; Prop 36 likewise; these uniformity quantifiers are fine but must be formalized as "exists C, forall delta, exists n_0(delta)".
14. **Prop 38 "a,eps depend on q"** but a' depends "only on a and xi": the interplay of l with parity (n=l+1 mod 2, l.3145) requires restricting E_m^l to the admissible parity; the proposition's conclusion (shifted word satisfies E_m^l(eps)) implicitly includes it.
15. **Unlabelled results.** The longest proofs (Sections 5, 6, 7, 8, 9) have many internal unlabelled claims (displayed estimates (eq:rw-*), (eq:lc-*), (eq:fp-*)). For Lean, each must be promoted to a named lemma; see chunk plan.
16. Not found: any false main statement. Review "claims" in changelog (l.6071+) is non-mathematical. I read statements, intros, and Sections 2-4, 10, 15, 16-17 in detail; Sections 5-9 and 12-14 only at the level of statements, imports and proof outlines.

---------------------------------------------------------------------
## 5. Proposed formalization chunks

Strategy: first write one `FV/Statements.lean` that states all 58 results (with the `Imported.*` hypotheses as explicit hypotheses) so chunks can depend on statements, not proofs. Chunks then run in parallel against the statement file.

**Chunk A: Brownian continuum (results 1-13, + Prop 3 chain).**
 A1 (wedge): 1, 2, 3, 4 (bridges, identification, integrated criterion). A2 (cone regularity): 7, 8, 9, 10 (needs 1 for 9). A3 (near-full intervals): 11, 12, 13 (needs 10, 8, 9, GMSI Thm 5.1).
 Imports: `WedgeKernelSeries`, Doob transform, Blumenthal 0-1, GMSI `late_F`, `thm_cone_limit`, `no_burger_conv`. Also 5, 6 (pure measure theory) belong here as a small independent chunk A0.
 No dependency on any discrete chunk except 10 (needs the discrete records argument, GMSI Prop 1.9).

**Chunk B: local limit with record path (4, results 14, 15).**
 Depends on FK II `JH_local`, Sheffield T1, Brownian first passage bridge (Bessel-3). Independent of all others. Produces `renewal_bridge`, `renewal_cutoff_LLT`.

**Chunk C: outer boundary (6, results 16-24).**
 Depends on A2 (8, 9, 10) as statements only, FK II `JH_law` tails, GMSI Thm 1.13 (`thm_loop_limit`), Lemmas 2.7/2.8/2.11/2.13, K_reg_var. Heavy on discrete decorated-forest / ladder-height combinatorics; sub-split C1 (16-18, forest, one-anchor), C2 (19-21, forward blocks and full upper bound), C3 (22-24, positive arc, liminf; needs A2/A3 + loop limit).

**Chunk D: shielding and completion estimates (5, 7, 8, 9: U2, results 25-37).**
 D1: reduced walks + shield regularization (U2, 25-29): needs `Imported.ReducedWalkTail` (BDS), Harris. D2: completion estimates (30-37): needs D1, GSII Prop 4.4 items 1-3 (item 3 not yet in Lean: decide formalize thm-local-conv or import `Imported.CornerRegular`), `JH_corner_lower`, `JH_long_exact*`, GMSI `few_F_optimal`, `J_reg_var`, `no_burger_conv`, Sheffield concentration. Largest and most technical chunk; D1 and D2's first half (30, 32, 33) can be parallel.

**Chunk E: word-level resampling and absolute continuity (10-13: results 38-48 and U4).**
 E1: map dictionary and rerooting (U4, 41, 42, 39, 40, 43, 38): needs C (21, 24), D (34? only via definition of E_m^l), GMSI Lemmas 2.x and map layer of FK I Lean, `thm_empty_prob` (polynomial bound). E2: deterministic resampling (44, 45): short, fully independent. E3: absolute continuity and transfer (46, 47, 48): needs D2 (34, 37), A0 (5, 6), E1 (38), E2 (45), GMSI Cor 6.8.

**Chunk F: bulk resampling and identification of path limit (14: 49-52).**
 Needs B (15), A (4, 13), E2, E3 (48), 51 (deterministic analysis, independent). Ends with Theorem 1.1 (result 52).

**Chunk G: cone-time convergence and endpoint obstruction (16-17: 53-58).**
 53, 54, 55 need F (52), E3 (48), A (7, 10, 13). 56 needs 55 plus GMSI `vZ_tendsto`/`uZ_tendsto_*`. 57 is elementary exact counting and can be done immediately and independently (needs only u_n=P(E_n) and word symmetry). 58 follows from 56 and 57.

Dependency order: A0, B, E2, 51, 57, D1, A1 can all start at once (independent). Then A2 -> A3; C needs A2 statements (can start with statements); D2 needs D1; E1 needs C, D statements; E3 needs D2, E1, E2, A0; F needs B, A1/A3, E3, 51; G needs F, E3, A2, A3.
Critical path: D1 -> D2 -> E3 -> F -> G (plus C -> E1 -> E3). Suggested parallel waves:
 Wave 1: A0+A1, A2, B, C1, C2, D1, E2, 51, 57.
 Wave 2: A3, C3, D2 (decide item 3), E1.
 Wave 3: E3, F.
 Wave 4: G.

Risk register for Lean: (i) GSII Prop 4.4 item 3 and thm-local-conv; (ii) BDS import; (iii) map-level objects for Section 10 (hulls, areas, rerooting uniformity: reuse FK I `MapDefs/MapSurr/MapArea`, plus Sheffield bijection `MapsInvariance`); (iv) Brownian objects: killed bridge kernel and quadrant excursion as a measure on C([0,2],R^2) (GMSFK2 has `bm_uniform`, `IsQuadMarkov`, `QuadBridgeKernel`, `CorrBMExists` that can be reused); (v) heavy measure-theoretic bookkeeping in Props 46-48, 52, 55, 56 (graph-support transfer, Skorokhod coupling).
