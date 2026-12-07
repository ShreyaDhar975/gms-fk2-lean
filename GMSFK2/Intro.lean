import GMSFK2.Basic

/-!
# Gwynne–Sun, FK planar maps II (arXiv 1505.03375), §1.3–1.4: four introductory lemmas

This file formalizes Lemma `prop-partition-function-equiv`, Lemma `prop-bm-tip`,
Lemma `prop-I-reg-var` and Lemma `prop-P-reg-var`.

## Regular variation (`prop-I-reg-var`, `prop-P-reg-var`)
`IsSlowlyVarying ψ` is the paper's definition: `ψ(λt)/ψ(t) → 1` as `t → ∞` for every `λ > 0`.
The paper says that both lemmas are proven in [GMS, §A.2]. GMS (arXiv 1502.00546) is formalized
in `GMSConeTimes`, where the ratio-limit forms are proved:
* `GMS.AO.I_reg_var`: `P(I > ⌊ca⌋)/P(I > ⌊a⌋) → c^{−μ}` for every `c > 1`;
* `GMS.AO.P_reg_var`: `P(P > ⌊ca⌋)/P(P > ⌊a⌋) → c^{μ−1}` for every `c > 1`.
`exists_slowly_varying_of_ratio` turns such a ratio limit for a nonnegative, nonincreasing
sequence into the paper's representation. It shows the sequence is positive and sets
`ψ(t) = V(⌊t⌋) · max(t,1)^α`. So `V(n) = ψ(n) n^{−α}` for `n ≥ 1`, with `ψ > 0` slowly varying.
* `I_reg_var_repr`: `P(I > n) = ψ₀(n) n^{−μ}` for every `n ≥ 1`. Here `Igt n` is the event
  `{I > n}` = "`X(1,i)` contains no order for any `i ∈ [1,n]`". `Igt_eq` proves that this equals
  GMS's `JnO n` = "`X(1,n)` contains no orders".
* `P_reg_var_repr`: `P(P > n) = ψ₁(n) n^{−(1−μ)}` for every `n ≥ 1`. Here `PS.Pgt n` is `{P > n}`.
Both carry over the imported premises of the GMS theorems. These are `Shimura43`, `Shimura2`,
`BMSupport`, `MeanderUniform`, `MinCDFCont` and `MeanderLimit`, plus `RenewalTauberian` for `P`.
They also need the four independent standard Brownian motions `B` that GMS uses to build the
correlated Brownian motion. The exponent `μ` is GMS's `coneMu p`. This equals the paper's
`μ = π/(2(π − arctan(√(1−2p)/p)))`.

## Partition function (`prop-partition-function-equiv`)
* `emptyWords n`: the finite set of words of length `2n` in `Θ` that reduce to `∅`.
  `NF w` is the number of `F` symbols.
* **`empty_prob_eq_word_sum`** (the word-level identity, fully proved):
  `P(X(1,2n) = ∅) = ((1−p)/16)^n · Σ_{w ∈ emptyWords n} (2p/(1−p))^{N_F(w)}`, for `p < 1`.
* **`wordPartition_eq`**: with `p = √q/(2+√q)` (`pOfQ q`), so that `2p/(1−p) = √q`
  (`two_p_div_pOfQ`), the word partition function `Σ_w q^{N_F(w)/2}` equals
  `8^n (2+√q)^n P(X(1,2n) = ∅)`. This is also fully proved.
* **`partition_function_equiv`**: `𝒵ₙ = ½ 8^n (2+√q)^n n^{−1} P(X(1,2n) = ∅)`.
  Planar maps are not formalized. Following the paper's proof, they enter through a black-box
  interface `FKMapModel`: finite types `M n` (pairs `(M,S)` with `n` edges) and `Mr n` (rooted
  triples `(M,e₀,S)`), the statistic `K`, and the root-forgetting map `forget`. The model
  property that forgetting the root is `2n`-to-1 is a field `forget_card`. This is exactly the
  property the paper uses. Strictly, it holds when maps with nontrivial automorphisms are
  counted with the usual weights; the paper ignores this point and so do we. Sheffield's
  bijection is the premise **`Imported.SheffieldBijection D`**: for `n ≥ 1` there is a bijection
  `Mr n ≃ emptyWords n` that carries `K(S)` to the number of `F` symbols. This is cited from
  [Sheffield, *Quantum gravity and inventory accumulation*], and the paper does not prove it.

## Brownian motion conditioned to stay in the quadrant with a fixed endpoint (`prop-bm-tip`)
The paper cites this lemma from [sphere-constructions, Lemma 3.4]. In the paper, the law of `Ẑ` is
given by a construction: a Shimura cone density weighting of the conditioned Brownian motion,
concatenated with a conditioned bridge. That construction needs Shimura's densities and a
continuity argument for bridges, and none of this exists in the libraries. So the lemma is a
premise, **`Imported.BMTip`**, stated through the following formal objects.
* `PathU = C([0,1], ℝ²)`, with the Borel σ-algebra of the uniform topology.
* The correlated Brownian motion of `eqn-bm-cov` is GMS's `Zlimit B p 1`, restricted to `[0,1]`.
  Here `Var U(t) = Var V(t) = (1−p)t/2` and `Cov(U(t),V(t)) = pt/2`. Write `ν` for its law on
  `PathT = C([−1,1], ℝ²)`.
* `bridgeMap z w s γ (r) = z + √s (γ(r) − r γ(1)) + r (w − z)`. Its pushforward
  `bridgeLaw ν z w s` is the Brownian bridge from `z` to `w` in time `s`, with covariances as in
  `eqn-bm-cov`, reparametrized to `[0,1]` (Brownian scaling: `√s W(r) =ᵈ W(sr)`).
  `continuous_bridgeMap` shows that the pushforward is meaningful.
  `condBridgeLaw` conditions it on staying in the closed quadrant `quadC`.
* `stopAt t f = f(· ∧ t)` encodes `f|_{[0,t]}`. `shiftFrom t f = f(t + ·(1−t))` is `f|_{[t,1]}`,
  reparametrized to `[0,1]`.
* `IsTipLaw ν u v ρ` says the following. `ρ` is a probability law of paths with values in
  `[0,∞)²` and `f(0) = 0`. Condition 1: for each fixed `t ∈ (0,1]`, `f(t) ∈ (0,∞)²` a.s.
  Condition 2: for `t ∈ (0,1)`, the regular conditional law of `shiftFrom t f` given `stopAt t f`
  is `condBridgeLaw ν (f t) (u,v) (1−t)`. This is stated through the defining identity
  `ρ(stopAt t ∈ A, shiftFrom t ∈ B) = ∫_{stopAt t ∈ A} condBridgeLaw … (B) dρ`.
* `Imported.BMTip`: for `p ∈ (0,1/2)` and `(u,v) ∈ (0,∞)²`, there is exactly one `ρ` with
  `IsTipLaw ν u v ρ`. Existence is the paper's construction. Uniqueness is the lemma's last
  claim.
* **`bm_tip`**: `tipLaw` (the conditioned law) satisfies conditions 1 and 2. Every random
  continuous path `Z̃` whose law satisfies them has the law `tipLaw`.

**Deviations in `prop-bm-tip`.**
1. The paper's condition 1 is stated "for each fixed `t ∈ [0,1]`". At `t = 0` it is false, since
   `Ẑ(0) = 0`. We state it for `t ∈ (0,1]`.
2. The paper leaves implicit that `Z̃` starts at the origin. We require `f(0) = 0` explicitly.
   Without it uniqueness fails: a conditioned bridge started at `(1,1)` satisfies both conditions.
3. The paper writes `Z̃ : [0,1] → [0,∞)²`. We keep this as "`f(r) ∈ [0,∞)²` for all `r`, a.s.".
4. The law `tipLaw` is defined by its characterization (`Classical.choose`), not by the paper's
   construction.

No `sorry`, no `axiom`. Every result that is cited and not proved is an explicit `Imported.*`
hypothesis.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical NNReal ENNReal

noncomputable section

namespace GMS
namespace FK2

open PS XA

/-! ## Regular variation -/

/-- `ψ` is slowly varying: `ψ(λt)/ψ(t) → 1` as `t → ∞` for every `λ > 0`. -/
def IsSlowlyVarying (ψ : ℝ → ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → Tendsto (fun t => ψ (lam * t) / ψ t) atTop (𝓝 1)

/-- A nonnegative, nonincreasing sequence `V` with `V(⌊ca⌋)/V(⌊a⌋) → c^{−α}` for every `c > 1`
has the form `V(n) = ψ(n) n^{−α}` for `n ≥ 1`, where `ψ > 0` is slowly varying. -/
theorem exists_slowly_varying_of_ratio {V : ℕ → ℝ} {α : ℝ} (hV0 : ∀ n, 0 ≤ V n)
    (hVa : Antitone V)
    (hlim : ∀ c : ℝ, 1 < c → Tendsto (fun a : ℝ => V ⌊c * a⌋₊ / V ⌊a⌋₊) atTop (𝓝 (c ^ (-α)))) :
    ∃ ψ : ℝ → ℝ, (∀ t, 0 < ψ t) ∧ IsSlowlyVarying ψ ∧
      ∀ n : ℕ, 1 ≤ n → V n = ψ n * (n : ℝ) ^ (-α) := by
  have hpos : ∀ n, 0 < V n := by
    intro n
    by_contra h
    have hz : ∀ m, n ≤ m → V m = 0 := fun m hm =>
      le_antisymm ((hVa hm).trans (not_lt.1 h)) (hV0 m)
    have h2 := hlim 2 one_lt_two
    have h0 : Tendsto (fun a : ℝ => V ⌊2 * a⌋₊ / V ⌊a⌋₊) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n : ℝ)] with a ha
      rw [hz _ (Nat.le_floor ha), div_zero]
    have := tendsto_nhds_unique h2 h0
    have : (0 : ℝ) < 2 ^ (-α) := Real.rpow_pos_of_pos two_pos _
    linarith
  set ψ : ℝ → ℝ := fun t => V ⌊t⌋₊ * (max t 1) ^ α with hψ
  have hψpos : ∀ t, 0 < ψ t := fun t =>
    mul_pos (hpos _) (Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _)
  have hgt : ∀ c, 1 < c → Tendsto (fun t => ψ (c * t) / ψ t) atTop (𝓝 1) := by
    intro c hc
    have hc0 : 0 < c := by linarith
    have h := (hlim c hc).mul_const (c ^ α)
    rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hct : 1 ≤ c * t := by nlinarith
    simp only [ψ, max_eq_left ht, max_eq_left hct]
    rw [Real.mul_rpow hc0.le (by linarith)]
    have h1 := hpos ⌊t⌋₊
    have h2 : 0 < t ^ α := Real.rpow_pos_of_pos (by linarith) _
    field_simp
  refine ⟨ψ, hψpos, fun lam hlam => ?_, fun n hn => ?_⟩
  · rcases lt_trichotomy lam 1 with hl | rfl | hl
    · have h := (hgt lam⁻¹ ((one_lt_inv₀ hlam).2 hl)).comp
        (tendsto_id.const_mul_atTop hlam)
      have h' := h.inv₀ one_ne_zero
      rw [inv_one] at h'
      refine h'.congr' (Eventually.of_forall fun t => ?_)
      simp only [Function.comp, id]
      rw [inv_mul_cancel_left₀ hlam.ne', inv_div]
    · simp only [one_mul]
      exact tendsto_const_nhds.congr (fun t => (div_self (hψpos t).ne').symm)
    · exact hgt lam hl
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [ψ, Nat.floor_natCast, max_eq_left hn1]
    rw [mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, mul_one]

/-- The event `{I > n}` (`eqn-I-def`): `X(1,i)` contains no order for every `i ∈ [1,n]`. -/
def Igt (n : ℕ) : Set Seq := {X | ∀ i : ℕ, 1 ≤ i → i ≤ n → (window X 1 i).orders = []}

lemma Igt_anti : Antitone Igt := fun _ _ h _ hX i hi hin => hX i hi (hin.trans h)

/-- `{I > n} = {X(1,n)` contains no orders`}`. -/
lemma Igt_eq (n : ℕ) : Igt n = AO.JnO n := by
  ext X
  simp only [Igt, AO.JnO, mem_ofPred_eq]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PS.window_empty X (by norm_num)]; rfl
    · exact h n hn le_rfl
  · intro h i hi hin
    have := AO.orders_prefix_gen X (a := 1) (k := (i : ℤ)) (k' := (n : ℤ)) (by omega)
      (by exact_mod_cast hin)
    rw [h] at this
    exact List.eq_nil_of_prefix_nil this

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-I-reg-var`** (conditional on the GMS imported results). The law of `I` is
regularly varying with exponent `μ`: `P(I > n) = ψ₀(n) n^{−μ}` for all `n ≥ 1`, with `ψ₀ > 0`
slowly varying. -/
theorem I_reg_var_repr (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ ψ₀ : ℝ → ℝ, (∀ t, 0 < ψ₀ t) ∧ IsSlowlyVarying ψ₀ ∧
      ∀ n : ℕ, 1 ≤ n → (mu p (Igt n)).toReal = ψ₀ n * (n : ℝ) ^ (-coneMu p) := by
  refine exists_slowly_varying_of_ratio (V := fun n => (mu p (Igt n)).toReal)
    (fun _ => ENNReal.toReal_nonneg)
    (fun i j h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Igt_anti h)))
    (fun c hc => ?_)
  simp only [Igt_eq]
  exact AO.I_reg_var Shi Shi2 Sup MU MC ML B hB hind p hp0 hp c hc

/-- **Lemma `prop-P-reg-var`** (conditional on the GMS imported results). With `P` the smallest
`j ≥ 1` such that `X(−j,−1)` contains no orders, `P(P > n) = ψ₁(n) n^{−(1−μ)}` for all `n ≥ 1`,
with `ψ₁ > 0` slowly varying. -/
theorem P_reg_var_repr (Shi : Imported.Shimura43) (Shi2 : Imported.Shimura2)
    (Sup : Imported.BMSupport) (MU : Imported.MeanderUniform)
    (MC : Imported.MinCDFCont) (ML : Imported.MeanderLimit) (RT : Imported.RenewalTauberian)
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (hB : ∀ i, IsBrownianReal (B i) P')
    (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ∃ ψ₁ : ℝ → ℝ, (∀ t, 0 < ψ₁ t) ∧ IsSlowlyVarying ψ₁ ∧
      ∀ n : ℕ, 1 ≤ n → (mu p (Pgt n)).toReal = ψ₁ n * (n : ℝ) ^ (-(1 - coneMu p)) := by
  refine exists_slowly_varying_of_ratio (V := fun n => (mu p (Pgt n)).toReal)
    (fun _ => ENNReal.toReal_nonneg)
    (fun i j h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Pgt_anti h)))
    (fun c hc => ?_)
  rw [neg_sub]
  exact AO.P_reg_var Shi Shi2 Sup MU MC ML RT B hB hind p hp0 hp c hc

/-! ## The word-level partition function identity -/

/-- The number `N_F(w)` of flexible orders `F` in a word. -/
def NF (w : List Sym) : ℕ := w.count .flex

/-- The words of length `2n` in `Θ` which reduce to the empty word. -/
def emptyWords (n : ℕ) : Finset (List Sym) :=
  ((Finset.univ : Finset (Fin (2 * n) → Sym)).image List.ofFn).filter
    (fun w => reduce w = Reduced.empty)

lemma mem_emptyWords {n : ℕ} {w : List Sym} :
    w ∈ emptyWords n ↔ w.length = 2 * n ∧ reduce w = Reduced.empty := by
  simp only [emptyWords, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨List.length_ofFn, h⟩
  · rintro ⟨hl, h⟩
    refine ⟨⟨fun i => w[i.val]'(by omega), ?_⟩, h⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp

lemma length_segment (X : Seq) (n : ℕ) : (segment X 1 (2 * (n : ℤ))).length = 2 * n := by
  rw [Sheffield.Proved.segment_length]
  omega

lemma measurableSet_segment_eq (n : ℕ) (w : List Sym) :
    MeasurableSet {X : Seq | segment X 1 (2 * (n : ℤ)) = w} := by
  have h := Sheffield.Proved.Gen.meas_seg (fun l => if l = w then (1 : ℝ) else 0) (2 * n)
  have e : {X : Seq | segment X 1 (2 * (n : ℤ)) = w} =
      (fun X : Seq => if segment X 1 ((2 * n : ℕ) : ℤ) = w then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext X
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Nat.cast_mul, Nat.cast_ofNat]
    split_ifs with hw <;> simp [hw]
  rw [e]
  exact h (measurableSet_singleton 1)

/-- `{X(1,2n) = ∅}` is the disjoint union, over `w ∈ emptyWords n`, of `{X_1 ⋯ X_{2n} = w}`. -/
lemma emptyEvent_eq (n : ℕ) :
    EmptyEvent n = ⋃ w ∈ emptyWords n, {X : Seq | segment X 1 (2 * (n : ℤ)) = w} := by
  ext X
  simp only [EmptyEvent, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro h
    exact ⟨_, mem_emptyWords.2 ⟨length_segment X n, h⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_emptyWords.1 hw).2

/-- **The word-level identity in the proof of Lemma `prop-partition-function-equiv`**:
`P(X(1,2n) = ∅) = ((1−p)/16)^n Σ_{w : |w| = 2n, R(w) = ∅} (2p/(1−p))^{N_F(w)}`. -/
theorem empty_prob_eq_word_sum (p : unitInterval) (hp : (p : ℝ) < 1) (n : ℕ) :
    (mu p (EmptyEvent n)).toReal =
      ((1 - (p : ℝ)) / 16) ^ n * ∑ w ∈ emptyWords n, (2 * (p : ℝ) / (1 - (p : ℝ))) ^ NF w := by
  rw [emptyEvent_eq, measure_biUnion_finset]
  rotate_left
  · intro w _ w' _ hww'
    exact Set.disjoint_left.2 fun X h h' => hww' (h.symm.trans h')
  · exact fun w _ => measurableSet_segment_eq n w
  rw [ENNReal.toReal_sum (fun w _ => measure_ne_top _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hl, hr⟩ := mem_emptyWords.1 hw
  rw [Sheffield.prob_segment_eq p n w hl hr]
  have h0 : (0 : ℝ) ≤ p := p.2.1
  have hq : 0 < (1 - (p : ℝ)) := by linarith
  rw [ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨-, -, hle⟩ := Sheffield.Proved.word_counts w n hl hr
  unfold NF
  generalize w.count Sym.flex = ℓ at hle ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  have e1 : ((1 - (p : ℝ)) / 16) * (2 * p / (1 - p)) = (1 / 4) * (p / 2) := by
    field_simp; ring
  have e2 : (1 / 4 : ℝ) * ((1 - p) / 4) = (1 - p) / 16 := by ring
  calc (1 / 4 : ℝ) ^ (ℓ + k) * ((1 - p) / 4) ^ k * (p / 2) ^ ℓ
      = ((1 / 4) * (p / 2)) ^ ℓ * ((1 / 4) * ((1 - p) / 4)) ^ k := by
        rw [mul_pow, mul_pow, pow_add]; ring
    _ = ((1 - p) / 16) ^ (ℓ + k) * (2 * p / (1 - p)) ^ ℓ := by
        rw [← e1, e2, mul_pow, pow_add]; ring

/-- `p(q) = √q/(2+√q)`, the parameter for which `2p/(1−p) = √q`. -/
def pOfQ (q : ℝ) : unitInterval :=
  ⟨√q / (2 + √q), div_nonneg (Real.sqrt_nonneg q) (by positivity),
    (div_le_one (by positivity)).2 (by linarith)⟩

lemma pOfQ_pos {q : ℝ} (hq : 0 < q) : 0 < ((pOfQ q : unitInterval) : ℝ) :=
  div_pos (Real.sqrt_pos.2 hq) (by positivity)

lemma pOfQ_lt_half {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q < 4) : ((pOfQ q : unitInterval) : ℝ) < 1 / 2 := by
  have hs : √q < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hq0 hq4
  show √q / (2 + √q) < 1 / 2
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma one_sub_pOfQ (q : ℝ) : 1 - ((pOfQ q : unitInterval) : ℝ) = 2 / (2 + √q) := by
  show 1 - √q / (2 + √q) = 2 / (2 + √q)
  field_simp
  ring

lemma two_p_div_pOfQ (q : ℝ) :
    2 * ((pOfQ q : unitInterval) : ℝ) / (1 - ((pOfQ q : unitInterval) : ℝ)) = √q := by
  rw [one_sub_pOfQ]
  show 2 * (√q / (2 + √q)) / (2 / (2 + √q)) = √q
  field_simp

/-- The word partition function `Σ_{w ∈ emptyWords n} q^{N_F(w)/2}`. -/
def wordPartition (q : ℝ) (n : ℕ) : ℝ := ∑ w ∈ emptyWords n, q ^ ((NF w : ℝ) / 2)

lemma intro_rpow_half_mul {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : q ^ ((k : ℝ) / 2) = √q ^ k := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
  congr 1
  ring

/-- **Word form of Lemma `prop-partition-function-equiv`**: for `q ∈ (0,4)` and
`p = √q/(2+√q)`, `Σ_{w : |w| = 2n, R(w) = ∅} q^{N_F(w)/2} = 8^n (2+√q)^n P(X(1,2n) = ∅)`. -/
theorem wordPartition_eq {q : ℝ} (hq0 : 0 < q) (n : ℕ) :
    wordPartition q n = 8 ^ n * (2 + √q) ^ n * (mu (pOfQ q) (EmptyEvent n)).toReal := by
  have hp1 : ((pOfQ q : unitInterval) : ℝ) < 1 := by
    have := one_sub_pOfQ q
    have : 0 < 2 / (2 + √q) := by positivity
    linarith
  rw [empty_prob_eq_word_sum _ hp1, two_p_div_pOfQ, one_sub_pOfQ, wordPartition]
  simp only [intro_rpow_half_mul hq0.le]
  rw [← mul_assoc, ← mul_pow, ← mul_pow]
  have : 8 * (2 + √q) * (2 / (2 + √q) / 16) = 1 := by field_simp; norm_num
  rw [this, one_pow, one_mul]

/-! ## FK planar maps through Sheffield's bijection -/

/-- A black-box interface for critical FK planar maps, which are not formalized here.
* `M n`: pairs `(M,S)` of a planar map with `n` edges and an edge subset `S`;
* `Mr n`: triples `(M,e₀,S)` with an oriented root edge `e₀`;
* `K m`: the number of clusters plus dual clusters of `S`;
* `forget`: forget the root. The model property `forget_card` says that this map is `2n`-to-1.
  This is the property the paper uses. -/
structure FKMapModel where
  M : ℕ → Type
  Mr : ℕ → Type
  finM : ∀ n, Fintype (M n)
  finMr : ∀ n, Fintype (Mr n)
  K : ∀ {n}, M n → ℕ
  forget : ∀ {n}, Mr n → M n
  forget_card : ∀ n, 1 ≤ n → ∀ m : M n, Fintype.card {r : Mr n // forget r = m} = 2 * n

attribute [instance] FKMapModel.finM FKMapModel.finMr

/-- The critical FK planar map partition function `𝒵ₙ = Σ_{(M,S) ∈ 𝓜ₙ} q^{K(S)/2}`
(`eqn-partition-function`). -/
def FKMapModel.Z (D : FKMapModel) (q : ℝ) (n : ℕ) : ℝ := ∑ m : D.M n, q ^ ((D.K m : ℝ) / 2)

end FK2

namespace Imported

/-- **Sheffield's bijection** [Sheffield, *Quantum gravity and inventory accumulation*, §4.1].
For `n ≥ 1`, rooted triples `(M,e₀,S)` with `n` edges are in bijection with words of length `2n`
reducing to `∅`. Under this bijection `K(S)` (the number of loops separating clusters from dual
clusters) equals the number of `F` symbols. -/
def SheffieldBijection (D : FK2.FKMapModel) : Prop :=
  ∀ n, 1 ≤ n → ∃ e : D.Mr n ≃ FK2.emptyWords n, ∀ r, D.K (D.forget r) = FK2.NF (e r).1

end Imported

namespace FK2

open PS XA

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Lemma `prop-partition-function-equiv`** (conditional on Sheffield's bijection). For
`q ∈ (0,4)` and `p = √q/(2+√q) ∈ (0,1/2)`,
`𝒵ₙ = ½ 8^n (2+√q)^n n^{−1} P(X(1,2n) = ∅)`. -/
theorem partition_function_equiv (D : FKMapModel) (hD : Imported.SheffieldBijection D)
    {q : ℝ} (hq0 : 0 < q) (n : ℕ) (hn : 1 ≤ n) :
    D.Z q n = 1 / 2 * 8 ^ n * (2 + √q) ^ n * (n : ℝ)⁻¹ * (mu (pOfQ q) (EmptyEvent n)).toReal := by
  obtain ⟨e, he⟩ := hD n hn
  have h1 : ∑ r : D.Mr n, q ^ ((D.K (D.forget r) : ℝ) / 2) = 2 * n * D.Z q n := by
    rw [← Fintype.sum_fiberwise' D.forget (fun m => q ^ ((D.K m : ℝ) / 2)), FKMapModel.Z,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_univ, D.forget_card n hn m, nsmul_eq_mul]
    push_cast; ring
  have h2 : ∑ r : D.Mr n, q ^ ((D.K (D.forget r) : ℝ) / 2) = wordPartition q n := by
    simp only [he]
    rw [Fintype.sum_equiv e (fun r => q ^ ((NF (e r).1 : ℝ) / 2))
      (fun w => q ^ ((NF w.1 : ℝ) / 2)) (fun _ => rfl), wordPartition,
      Finset.sum_coe_sort (emptyWords n) (fun w => q ^ ((NF w : ℝ) / 2))]
  rw [h2, wordPartition_eq hq0] at h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith

/-! ## Brownian motion conditioned to stay in the quadrant with a fixed endpoint -/

/-- Paths on `[0,1]`, with the Borel σ-algebra of the uniform topology. -/
abbrev PathU := C(Set.Icc (0 : ℝ) 1, ℝ × ℝ)

/-- The inclusion `[0,1] ⊆ [−1,1]`. -/
def incl01 : C(Set.Icc (0 : ℝ) 1, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun r => ⟨r, by linarith [r.2.1], r.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The point `1 ∈ [−1,1]`. -/
def one11 : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩

/-- `bridgeMap z w s γ (r) = z + √s (γ(r) − r γ(1)) + r (w − z)`. When `γ|_{[0,1]}` is the
correlated Brownian motion of `eqn-bm-cov`, this is the Brownian bridge from `z` to `w` in time
`s`, reparametrized to `[0,1]`. -/
def bridgeMap (z w : ℝ × ℝ) (s : ℝ) (γ : PathT) : PathU :=
  ⟨fun r => z + √s • (γ (incl01 r) - (r : ℝ) • γ one11) + (r : ℝ) • (w - z), by
    have h1 : Continuous fun r : Set.Icc (0 : ℝ) 1 => γ (incl01 r) :=
      γ.continuous.comp incl01.continuous
    fun_prop⟩

lemma continuous_bridgeMap (z w : ℝ × ℝ) (s : ℝ) : Continuous (bridgeMap z w s) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun x : PathT × Set.Icc (0 : ℝ) 1 => x.1 (incl01 x.2) :=
    continuous_eval.comp (continuous_fst.prodMk (incl01.continuous.comp continuous_snd))
  have h2 : Continuous fun x : PathT × Set.Icc (0 : ℝ) 1 => x.1 one11 :=
    (continuous_eval_const one11).comp continuous_fst
  show Continuous fun x : PathT × Set.Icc (0 : ℝ) 1 =>
    z + √s • (x.1 (incl01 x.2) - (x.2 : ℝ) • x.1 one11) + (x.2 : ℝ) • (w - z)
  fun_prop

/-- The closed first quadrant, as a set of paths. -/
def quadC : Set PathU := {f | ∀ r, 0 ≤ (f r).1 ∧ 0 ≤ (f r).2}

/-- The law of the Brownian bridge from `z` to `w` in time `s` (reparametrized to `[0,1]`),
built from the law `ν` of the correlated Brownian motion on `[−1,1]`. -/
def bridgeLaw (ν : Measure PathT) (z w : ℝ × ℝ) (s : ℝ) : Measure PathU := ν.map (bridgeMap z w s)

/-- The bridge law conditioned on the event that the bridge stays in the first quadrant. -/
def condBridgeLaw (ν : Measure PathT) (z w : ℝ × ℝ) (s : ℝ) : Measure PathU :=
  (bridgeLaw ν z w s)[|quadC]

/-- `t ↦ projIcc 0 1 t` as a point of `[0,1]`. -/
def at01 (t : ℝ) : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one t

/-- The path stopped at time `t`, `f(· ∧ t)`, which encodes `f|_{[0,t]}`. -/
def stopAt (t : ℝ) (f : PathU) : PathU :=
  f.comp ⟨fun r => at01 (min (r : ℝ) t),
    continuous_projIcc.comp (continuous_subtype_val.min continuous_const)⟩

/-- The path after time `t`, `r ↦ f(t + r(1−t))`, which is `f|_{[t,1]}` reparametrized to
`[0,1]`. -/
def shiftFrom (t : ℝ) (f : PathU) : PathU :=
  f.comp ⟨fun r => at01 (t + (r : ℝ) * (1 - t)),
    continuous_projIcc.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩

/-- `ρ` is a law of a correlated Brownian motion (of law `ν`) conditioned to stay in the first
quadrant up to time `1` and end at `(u,v)`, as characterized in Lemma `prop-bm-tip`.
* It is a probability law of continuous paths `[0,1] → [0,∞)²` started from `0`.
* Condition 1: for each fixed `t ∈ (0,1]`, a.s. `f(t) ∈ (0,∞)²`.
* Condition 2: for `t ∈ (0,1)`, the regular conditional law of `f|_{[t,1]}` given `f|_{[0,t]}`
  is the law of a Brownian bridge from `f(t)` to `(u,v)` in time `1−t`, conditioned to stay in
  the first quadrant. -/
def IsTipLaw (ν : Measure PathT) (u v : ℝ) (ρ : Measure PathU) : Prop :=
  IsProbabilityMeasure ρ ∧
  (∀ᵐ f ∂ρ, f (at01 0) = 0 ∧ f ∈ quadC) ∧
  (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ᵐ f ∂ρ, 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2) ∧
  (∀ t : ℝ, 0 < t → t < 1 → ∀ A C : Set PathU, MeasurableSet A → MeasurableSet C →
    ρ (stopAt t ⁻¹' A ∩ shiftFrom t ⁻¹' C) =
      ∫⁻ f in stopAt t ⁻¹' A, condBridgeLaw ν (f (at01 t)) (u, v) (1 - t) C ∂ρ)

end FK2

namespace Imported

/-- **[sphere-constructions, Lemma 3.4]** (as used for Lemma `prop-bm-tip`). For `p ∈ (0,1/2)`
and `(u,v) ∈ (0,∞)²`, there is exactly one law `ρ` with `IsTipLaw ν u v ρ`. Here `ν` is the law
of the correlated Brownian motion `Zlimit B p 1` of `eqn-bm-cov`. Existence is the construction of
§1.4.1 of the paper (Shimura's density weighting plus a conditioned bridge). Uniqueness is the
last claim of the lemma. -/
def BMTip : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (B : Fin 4 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (B i) P') →
    iIndepFun (fun i ω => fun t => B i t ω) P' → ∀ p : unitInterval, 0 < (p : ℝ) →
    (p : ℝ) < 1 / 2 → ∀ u v : ℝ, 0 < u → 0 < v →
      ∃! ρ : Measure FK2.PathU, FK2.IsTipLaw (P'.map (Zlimit B p 1)) u v ρ

end Imported

namespace FK2

open PS XA

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The law of the correlated Brownian motion `ν` conditioned to stay in the first quadrant up to
time `1` and end at `(u,v)` (`0` if there is no such law). -/
def tipLaw (ν : Measure PathT) (u v : ℝ) : Measure PathU :=
  if h : ∃ ρ, IsTipLaw ν u v ρ then h.choose else 0

/-- **Lemma `prop-bm-tip`** (conditional on `Imported.BMTip`). Fix `(u,v) ∈ (0,∞)²`. Let `Ẑ` have
the law `tipLaw ν u v` of a correlated Brownian motion as in `eqn-bm-cov`, conditioned to stay in
the first quadrant for one unit of time and end at `(u,v)`. Then:
1. for each fixed `t ∈ (0,1]`, a.s. `Ẑ(t) ∈ (0,∞)²`;
2. for each `t ∈ (0,1)`, the regular conditional law of `Ẑ|_{[t,1]}` given `Ẑ|_{[0,t]}` is that
   of a Brownian bridge from `Ẑ(t)` to `(u,v)` in time `1−t`, conditioned to stay in the first
   quadrant.
Any random continuous path `Z̃ : [0,1] → [0,∞)²` from `0` with these two properties satisfies
`Z̃ =ᵈ Ẑ`. -/
theorem bm_tip (hT : Imported.BMTip) (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) :
    let ν := P'.map (Zlimit B p 1)
    -- `Ẑ` has paths in `[0,∞)²` from `0`
    (IsProbabilityMeasure (tipLaw ν u v) ∧
      (∀ᵐ f ∂(tipLaw ν u v), f (at01 0) = 0 ∧ f ∈ quadC)) ∧
    -- condition 1
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᵐ f ∂(tipLaw ν u v), 0 < (f (at01 t)).1 ∧ 0 < (f (at01 t)).2) ∧
    -- condition 2
    (∀ t : ℝ, 0 < t → t < 1 → ∀ A C : Set PathU, MeasurableSet A → MeasurableSet C →
      tipLaw ν u v (stopAt t ⁻¹' A ∩ shiftFrom t ⁻¹' C) =
        ∫⁻ f in stopAt t ⁻¹' A, condBridgeLaw ν (f (at01 t)) (u, v) (1 - t) C ∂(tipLaw ν u v)) ∧
    -- uniqueness in law
    (∀ {Ω'' : Type} [MeasurableSpace Ω''] (Q : Measure Ω'') (Zt : Ω'' → PathU),
      IsTipLaw ν u v (Q.map Zt) → Q.map Zt = tipLaw ν u v) := by
  intro ν
  obtain ⟨ρ, hρ, huniq⟩ := hT P' B hB hind p hp0 hp u v hu hv
  have hex : ∃ ρ, IsTipLaw ν u v ρ := ⟨ρ, hρ⟩
  have htip : IsTipLaw ν u v (tipLaw ν u v) := by
    rw [tipLaw, dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  obtain ⟨h1, h2, h3, h4⟩ := htip
  refine ⟨⟨h1, h2⟩, h3, h4, fun Q Zt hZ => ?_⟩
  rw [huniq _ hZ, huniq _ ⟨h1, h2, h3, h4⟩]

end FK2
end GMS
